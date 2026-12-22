"""One changed rule at a time. Each replacement must elaborate before its proof fails."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
import os
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from collateral import render_collateral
from coverage import check
from equations import render
from fees import render_fees
from native import render_native
from addresses import render_addresses
from value import render_value
from scripts import render_scripts
from entry import render_entry
from generated import render_generated
from combined import render_combined
from resources import render_resources
from inputs import render_inputs
from treasury import render_treasury
from preflight import render_preflight
from outputs import render_outputs
from mincoin import render_mincoin
from witnesses import render_witnesses
from stake import render_stake
from upstream import report


def reject(label, *args):
    try:
        check(*args)
    except ValueError as exc:
        if label not in str(exc):
            raise
        return
    raise RuntimeError(f"accepted invalid {label}")


def tracking():
    pin = json.loads(Path("pins/conway.json").read_text())
    root = Path(os.environ["LEDGER_SPEC"])
    inventory = Path(os.environ["INVENTORY"]).read_text().splitlines()
    check(pin, root, inventory)
    reject("declarations", pin, root, inventory + ["Other unmapped"])
    stale = deepcopy(pin)
    stale["revision"] = "0" * 40
    reject("revision", stale, root, inventory)
    stale = deepcopy(pin)
    source = pin["rules"]["interval"]["file"]
    stale["files"][source] = "0" * 64
    reject("changed specification", stale, root, inventory)
    with redirect_stdout(StringIO()):
        local = pin["files"]
        for remote, expected in [(local, 0), (dict(local, **{source: "different"}), 1),
                                 ({k: v for k, v in local.items() if k != source}, 1),
                                 (dict(local, **{"src/New.agda": "new"}), 1)]:
            if report(pin, local, "1" * 40, remote) != expected:
                raise RuntimeError("incorrect upstream verdict")
    print("Drift and theorem inventory controls passed")


def mutation(name, before, after):
    stake = name in ("registration", "retirement", "delegation")
    if stake:
        module, generate = "StakeGuards", render_stake
    elif name == "witnesses":
        module, generate = "WitnessGuard", render_witnesses
    elif name == "minCoin":
        module, generate = "MinCoinGuard", render_mincoin
    elif name == "outputSize":
        module, generate = "OutputGuard", render_outputs
    elif name == "preflight":
        module, generate = "PreflightGuard", render_preflight
    elif name == "treasury":
        module, generate = "TreasuryGuard", render_treasury
    elif name == "inputs":
        module, generate = "InputsGuard", render_inputs
    elif name == "resources":
        module, generate = "ResourceGuard", render_resources
    elif name == "combined":
        module, generate = "CombinedGuard", render_combined
    elif name == "addresses":
        module, generate = "AddressGuard", render_addresses
    elif name == "value":
        module, generate = "ValueGuard", render_value
    elif name == "scripts":
        module, generate = "ScriptsGuard", render_scripts
    elif name == "entry":
        module, generate = "MapGuard", render_entry
    elif name == "generated":
        module, generate = "GeneratedGuard", render_generated
    elif name == "native":
        module, generate = "Native", render_native
    elif name in ("fees", "linearFee"):
        module, generate = "FeeGuard", render_fees
    elif name in ("collateral", "settlement"):
        module, generate = "Collateral", render_collateral
    else:
        module, generate = "Bounds", render
    original = Path(f"agda/{module}.agda").read_text()
    if original.count(before) != 1:
        raise ValueError(f"stale control: {name}")
    changed = original.replace(before, after)
    with TemporaryDirectory() as temp:
        path = Path(temp)
        (path / f"{module}.lean").write_text(generate(changed))
        (path / "Correspondence.lean").write_bytes(Path("lean/Correspondence.lean").read_bytes())
        env = dict(os.environ, LEAN_PATH=temp + os.pathsep + os.environ["LEAN_PATH"])
        subprocess.run(["lean", "-o", f"{module}.olean", f"{module}.lean"], cwd=path, env=env, check=True)
        proof = subprocess.run(["lean", "Correspondence.lean"], cwd=path, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        reason = "unsolved goals" if stake or name in ("interval", "collateral", "settlement", "fees", "linearFee", "native", "witnesses", "minCoin", "outputSize", "preflight", "treasury", "inputs", "resources", "combined", "addresses", "value", "scripts", "entry", "generated") else "type mismatch"
        # A syntax/import error or a failure in a different theorem is no evidence.
        source = (path / "Correspondence.lean").read_text().splitlines()
        errors = re.findall(r"Correspondence.lean:(\d+):\d+: error", proof.stdout)
        def theorem(line):
            return next(row.split()[1] for row in reversed(source[:int(line)])
                        if row.startswith("theorem "))
        if (proof.returncode != 1 or reason not in proof.stdout.lower() or
                not errors or any(theorem(line) != name for line in errors)):
            raise RuntimeError(f"{name} control did not fail as expected\n{proof.stdout}")
        (path / "agda").mkdir()
        for file in Path("agda").glob("*.agda"):
            (path / file).write_text(changed if file.stem == module else file.read_text())
        agda = subprocess.run(["check-conway"], cwd=path, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        # Agda can reduce the guard in its diagnostic. Check the proof location.
        failure = re.search(r"Correspondence[.]agda:(\d+)[.].*error: "
                            r"\[(UnequalTerms|MismatchedProjectionsError)\]", agda.stdout)
        lemma = json.loads(Path("pins/conway.json").read_text())["rules"][name]["agda"][0]
        clause = lemma.split(".")[1]
        proof_lines = Path("agda/Correspondence.agda").read_text().splitlines()
        if (agda.returncode == 0 or not failure or
                not proof_lines[int(failure[1]) - 1].strip().startswith(clause + " ")):
            raise RuntimeError(f"unexpected Agda result for {name}\n{agda.stdout}")
        print(f"Lean and Agda rejected changed {name} equations")


def cases(submit, run):
    from funding_control import funding_mutation

    def mutation(*args):
        submit(run, *args)

    mutation("interval", " = s < r", " = s ≤ r")
    mutation("start", "s ≤ l", "l ≤ s")
    mutation("expire", "expire s _ (some r) = r ≤ s\nexpire s _ none = False",
             "expire s (some l) _ = l ≤ s\nexpire s none _ = False")
    mutation("registration", "⊎ d ≡ 0", "⊎ d ≡ p")
    mutation("retirement", "empty × recorded", "empty ⊎ recorded")
    mutation("delegation", "present → d ≡ 0", "present → d ≡ p")
    mutation("collateral", "charge * 100", "charge * 99")
    mutation("settlement", "declared ≡ just charge", "declared ≡ just refund")
    mutation("fees", "(active → nonempty", "(nonempty → nonempty")
    mutation("linearFee", "bytes + fixed", "bytes + slope")
    mutation("native", "⌊ m ≤? hits xs ⌋", "⌊ suc m ≤? hits xs ⌋")
    mutation("native", "RequireAllOf xs) = every xs", "RequireAllOf xs) = one xs")
    mutation("witnesses", "need (key s)", "refs (key s)")
    mutation("witnesses", "¬ refs k", "¬ need k")
    mutation("minCoin", "160 + bytes", "159 + bytes")
    mutation("outputSize", "valueSize ≤ limit", "valueSize < limit")
    mutation("preflight", "bytes ≤ limit", "bytes < limit")
    mutation("preflight", "absent ⊎ matching", "matching ⊎ matching")
    mutation("treasury", "just localAmount", "just 0")
    mutation("inputs", "count ≤ limit", "count < limit")
    mutation("resources", "bytes ≤ cap", "bytes < cap")
    mutation("resources", "steps ≤ maxSteps", "steps ≤ maxMemory")
    mutation("combined", "× treasury ×", "× resources ×")
    mutation("addresses", "n ≤ 64", "n < 64")
    mutation("value", "coin mint ≡ 0", "coin mint ≡ 1")
    mutation("scripts", "post ≡ collateral", "post ≡ ordinary")
    mutation("entry", "kept × present", "kept × prior")
    mutation("generated", "key i × indexed i", "key (suc i) × indexed i")
    submit(funding_mutation)
    from funding_control import capital_mutation
    submit(capital_mutation)
    from funding_control import deposit_mutation
    submit(deposit_mutation)


def run_controls(jobs, run=mutation):
    if jobs == 1:
        cases(lambda job, *args: job(*args), run)
        return
    # Each control compiles its own changed sources in a fresh directory.
    # Limit concurrent Agda processes even on hosts with many cores.
    pending = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        cases(lambda *args: pending.append(pool.submit(*args)), run)
        try:
            for task in as_completed(pending):
                task.result()
        finally:
            for task in pending:
                task.cancel()


if __name__ == "__main__":
    tracking()
    run_controls(max(1, min(2, int(os.getenv("NIX_BUILD_CORES", "1")))))
