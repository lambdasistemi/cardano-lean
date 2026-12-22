#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 checks/equations.py | diff -u lean/Bounds.lean -
python3 checks/stake.py | diff -u lean/StakeGuards.lean -
python3 checks/collateral.py | diff -u lean/Collateral.lean -
python3 checks/fees.py | diff -u lean/FeeGuard.lean -
python3 checks/native.py | diff -u lean/Native.lean -
python3 checks/witnesses.py | diff -u lean/WitnessGuard.lean -
python3 checks/mincoin.py | diff -u lean/MinCoinGuard.lean -
python3 checks/outputs.py | diff -u lean/OutputGuard.lean -
python3 checks/preflight.py | diff -u lean/PreflightGuard.lean -
python3 checks/treasury.py | diff -u lean/TreasuryGuard.lean -
python3 checks/inputs.py | diff -u lean/InputsGuard.lean -
python3 checks/resources.py | diff -u lean/ResourceGuard.lean -
python3 checks/combined.py | diff -u lean/CombinedGuard.lean -
python3 checks/addresses.py | diff -u lean/AddressGuard.lean -
python3 checks/value.py | diff -u lean/ValueGuard.lean -
python3 checks/scripts.py | diff -u lean/ScriptsGuard.lean -
python3 checks/entry.py | diff -u lean/MapGuard.lean -
python3 checks/generated.py | diff -u lean/GeneratedGuard.lean -
python3 checks/funding.py | diff -u lean/FundingGuard.lean -
python3 checks/deposit.py | diff -u lean/DepositGuard.lean -
python3 checks/capital.py | diff -u lean/CapitalGuard.lean -
lake build
lake env lean -DwarningAsError=true checks/FundingExamples.lean
lake env lean -DwarningAsError=true checks/DepositExamples.lean
lake env lean -DwarningAsError=true checks/BatchExamples.lean
lake env lean -DwarningAsError=true checks/DepositTotalExamples.lean
lake env lean -DwarningAsError=true lean/Axioms.lean | diff -u checks/axioms.txt -
export INVENTORY
INVENTORY=$(mktemp)
trap 'rm -f "$INVENTORY"' EXIT
lake env lean -DwarningAsError=true checks/Inventory.lean > "$INVENTORY"
check-conway
lake env python3 -B checks/controls.py
cat checks/axioms.txt
