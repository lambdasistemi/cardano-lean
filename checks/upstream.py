"""Read the upstream default branch as Git objects. Never check it out or run it."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

URL = "https://github.com/IntersectMBO/formal-ledger-specifications"


def relevant(path):
    return (path.startswith(("src/", "src-lib-exts/", "build-tools/nix/")) or
            path in {"flake.lock", "flake.nix", "formal-ledger.agda-lib"})


def snapshot(root):
    result = {}
    for file in root.rglob("*"):
        path = file.relative_to(root).as_posix()
        if relevant(path) and file.is_file():
            data = file.read_bytes()
            # Git object IDs are used only to compare the two trees.
            result[path] = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    return result


def upstream():
    with tempfile.TemporaryDirectory() as tmp:
        def git(*args):
            return subprocess.check_output(["git", "-C", tmp, *args], timeout=120)
        git("init", "--quiet", "--bare")
        git("fetch", "--quiet", "--depth=1", "--no-tags", URL + ".git", "HEAD")
        rev = git("rev-parse", "FETCH_HEAD").decode().strip()
        entries = git("ls-tree", "-r", "-z", rev).decode().split("\0")
        tree = {}
        for record in filter(None, entries):
            fields, path = record.split("\t", 1)
            if relevant(path):
                tree[path] = fields.split()[2]
        return rev, tree


def report(pin, local, rev, remote):
    base = pin["revision"]
    print(f"Reviewed [`{base[:12]}`]({URL}/tree/{base}) · upstream [`{rev[:12]}`]({URL}/tree/{rev})")
    if rev != base:
        print(f"\n[Compare revisions]({URL}/compare/{base}...{rev})")
    if not remote or not set(pin["files"]).issubset(local):
        raise ValueError("incomplete source tree")
    changed = {p for p in local.keys() | remote.keys() if local.get(p) != remote.get(p)}
    if not changed:
        print("\nNo changes in the monitored ledger sources or build inputs.")
        return 0
    print(f"\nSemantic review required for {len(changed)} changed path(s). The pin stays fixed.")
    for name, row in pin["rules"].items():
        if any(a["file"] in changed for a in [row, *row.get("related", [])]):
            print(f"\n- {name} · `{row['model']}` · `{row['bridge']}`")
    if changed - {r["file"] for r in pin["rules"].values()}:
        print("\nCheck all rules for indirect changes in imports or build inputs.")
    return 1


if __name__ == "__main__":
    pin = json.loads(Path(sys.argv[1]).read_text())
    raise SystemExit(report(pin, snapshot(Path(sys.argv[2])), *upstream()))
