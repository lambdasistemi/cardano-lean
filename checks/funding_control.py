"""Check changed input and state equations in both proof systems."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from capital import render_capital
from funding import render_funding
from deposit import render_deposit


def funding_mutation():
    mutation("funding", render_funding, "selected × prior", "prior × prior")


def capital_mutation():
    mutation("capital", render_capital, "deposits + donations", "deposits + fees")


def deposit_mutation():
    mutation("deposit", render_deposit, "(pool n) (just m) = just m",
             "(pool n) (just m) = just (m + n)")


def mutation(name, render, before, after):
    module = name.title() + "Guard"
    guard = Path(f"agda/{module}.agda").read_text()
    if guard.count(before) != 1:
        raise ValueError(f"stale {name} control")
    changed = guard.replace(before, after)
    with TemporaryDirectory() as temp:
        path = Path(temp)
        (path / f"{module}.lean").write_text(render(changed))
        env = dict(os.environ, LEAN_PATH=temp + os.pathsep + os.environ["LEAN_PATH"])
        subprocess.run(["lean", "-o", f"{module}.olean", f"{module}.lean"],
                       cwd=path, env=env, check=True)
        proof = Path("lean/Correspondence.lean").read_text()
        (path / "Correspondence.lean").write_text(proof)
        lean = subprocess.run(["lean", "Correspondence.lean"], cwd=path, env=env,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        lines = proof.splitlines()
        errors = re.findall(r"Correspondence.lean:(\d+):\d+: error: (.*)", lean.stdout)
        if lean.returncode != 1 or len(errors) != 1 or errors[0][1] != "unsolved goals":
            raise RuntimeError(lean.stdout)
        theorem = next(s for s in reversed(lines[:int(errors[0][0])]) if s.startswith("theorem "))
        if not theorem.startswith(f"theorem {name} "):
            raise RuntimeError(lean.stdout)
        (path / "agda").mkdir()
        for file in Path("agda").glob("*.agda"):
            (path / file).write_text(changed if file.stem == module else file.read_text())
        if name == "deposit":
            # The arbitrary-key pool proof lives in its own safe module.
            (path / "agda/Correspondence.agda").write_text(
                "{-# OPTIONS --safe #-}\nmodule Correspondence where\nimport DepositEvidence\n")
        agda = subprocess.run(["check-conway"], cwd=path, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        reason = "MismatchedProjectionsError" if name == "capital" else "UnequalTerms"
        source = "DepositEvidence" if name == "deposit" else "Correspondence"
        error = re.search(rf"{source}\.agda:(\d+)\..*error: \[{reason}\]", agda.stdout)
        lines = Path(f"agda/{source}.agda").read_text().splitlines()
        if not agda.returncode or not error:
            raise RuntimeError(agda.stdout)
        line = int(error[1])
        owner = next(s for s in reversed(lines[:line]) if s.startswith("module "))
        if name == "deposit":
            if lines[line-1].strip() != "... | yes _ = to ∈-∪ (inj₁ p)":
                raise RuntimeError(agda.stdout)
        elif not owner.startswith(f"module {name.title()} ") or not lines[line-1].strip().startswith("sound "):
            raise RuntimeError(agda.stdout)
        print(f"Lean and Agda rejected changed {name} equations")
