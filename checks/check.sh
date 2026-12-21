#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean -DwarningAsError=true lean/Axioms.lean | diff -u checks/axioms.txt -
cat checks/axioms.txt
