"""Check the reviewed upstream pin, anchors, compiler inventory and proof pairs."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check(pin, ledger, inventory):
    lock = json.loads(Path("flake.lock").read_text())
    source = lock["nodes"][lock["nodes"]["root"]["inputs"]["ledger"]]["locked"]
    require((source["owner"], source["repo"], source["rev"]) ==
            ("IntersectMBO", "formal-ledger-specifications", pin["revision"]),
            "ledger revision needs semantic review")
    for path, digest in pin["files"].items():
        require(sha256((ledger / path).read_bytes()).hexdigest() == digest,
                f"review changed specification: {path}")
    evidence = Path("agda/Correspondence.agda").read_text()
    expected = []
    for name, rule in pin["rules"].items():
        require(rule["file"] in pin["files"] and rule["review"].strip(), name)
        for anchor in [rule, *rule.get("related", [])]:
            require(anchor["file"] in pin["files"], name)
            lines = (ledger / anchor["file"]).read_text().splitlines()
            require(lines[anchor["line"] - 1].strip().startswith(anchor["declaration"] + " "),
                    f"stale source anchor: {name}")
        require(len(set(rule["agda"])) == 2, f"need both directions: {name}")
        for theorem in rule["agda"]:
            module, lemma = theorem.split(".")
            body = evidence.split(f"module {module} ", 1)[1].split("\nmodule ", 1)[0]
            signature = re.search(rf"^ +{re.escape(lemma)} : (.+)$", body, re.M)
            require(signature and f"B.{name} " in signature[1], f"missing {theorem}")
        require(rule["bridge"] == f"Correspondence Conway.{name}", name)
        expected.extend([rule["model"], rule["bridge"], *rule.get("also", [])])
    require(sorted(expected) == sorted(inventory), "Lean declarations differ from the rule map")
    axioms = re.findall(r"^#print axioms (\S+)$", Path("lean/Axioms.lean").read_text(), re.M)
    require(sorted(axioms) == sorted(x.split()[1] for x in expected), "axiom inventory mismatch")


if __name__ == "__main__":
    check(json.loads(Path("pins/conway.json").read_text()), Path(sys.argv[1]),
          sys.stdin.read().splitlines())
