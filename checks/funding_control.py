"""A restriction that accepts every old entry must fail both proofs."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from funding import render_funding


def funding_mutation():
    guard = Path("agda/FundingGuard.agda").read_text()
    if guard.count("selected × prior") != 1:
        raise ValueError("stale funding control")
    changed = guard.replace("selected × prior", "prior × prior")
    with TemporaryDirectory() as temp:
        path = Path(temp)
        (path / "FundingGuard.lean").write_text(render_funding(changed))
        env = dict(os.environ, LEAN_PATH=temp + os.pathsep + os.environ["LEAN_PATH"])
        subprocess.run(["lean", "-o", "FundingGuard.olean", "FundingGuard.lean"],
                       cwd=path, env=env, check=True)
        proof = Path("lean/Correspondence.lean").read_text()
        (path / "Correspondence.lean").write_text(proof)
        lean = subprocess.run(["lean", "Correspondence.lean"], cwd=path, env=env,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        line = proof[:proof.index("theorem funding ")].count("\n") + 1
        errors = re.findall(r"Correspondence.lean:(\d+):\d+: error: (.*)", lean.stdout)
        if lean.returncode != 1 or errors != [(str(line + 1), "unsolved goals")]:
            raise RuntimeError(lean.stdout)
        (path / "agda").mkdir()
        for file in Path("agda").glob("*.agda"):
            (path / file).write_text(changed if file.stem == "FundingGuard" else file.read_text())
        agda = subprocess.run(["check-conway"], cwd=path, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        error = re.search(r"Correspondence\.agda:(\d+)\..*error: \[UnequalTerms\]", agda.stdout)
        lines = Path("agda/Correspondence.agda").read_text().splitlines()
        if not agda.returncode or not error or "sound h = from ∈-filter h" not in lines[int(error[1])-1]:
            raise RuntimeError(agda.stdout)
        print("Lean and Agda rejected unrestricted funding")
