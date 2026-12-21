# Cardano ledger rules in Lean

This library formalizes transaction interval membership and the two time
conditions in native scripts. It works on decoded slots represented by
natural numbers. Each endpoint can be absent, even when the other is present.

| Rule | True exactly when | Lean theorem |
| --- | --- | --- |
| [Slot membership](lean/CardanoInterval.lean) | The slot meets every present bound, inclusive below and exclusive above | `NodeSpec.Payment.interval_iff` |
| [Start lock](lean/CardanoTimelock.lean) | A lower bound exists and is at least the lock | `NodeSpec.Timelock.start_iff` |
| [Expiry lock](lean/CardanoTimelock.lean) | An upper bound exists and is at most the lock | `NodeSpec.Timelock.expire_iff` |

For the interval [20, 42), a start lock of 20 and an expiry lock of 42
both pass. Slot 42 itself falls outside the interval. With both endpoints
absent every slot is in the interval and both time locks fail.

## Check the model

On x86-64 Linux, enable Nix flakes and nix-command and run `nix run .`.
Nix builds the two Lean modules and checks [their axiom reports](checks/axioms.txt).
Use `nix develop` for Lean 4.35.0 and `bash checks/check.sh` while editing.

Import `CardanoInterval` or `CardanoTimelock` from the `cardanoLean` Lake
package. The recursive script syntax, evaluator and validity relation
provide context for the two time cases. The theorems here cover those
cases and interval membership. They make no claim about decoding,
transaction acceptance or equivalence to a running node.

## Haskell reference

The [reference manifest](pins/reference.json) identifies the
[cardano-node 11.1.3 project](https://github.com/IntersectMBO/cardano-node/blob/938cba990357ae7c4b7f95c8f75dd9d31174bbeb/cabal.project)
and the Allegra package selected in a GHC 9.12.2 Cabal solution.
Run `nix build .#reference` to check the project and source archive hashes
and compare the packaged [Scripts.hs](https://github.com/IntersectMBO/cardano-ledger/blob/0372ead6df89a7bf52eb8fc4ea9f6633366f91c7/eras/allegra/impl/src/Cardano/Ledger/Allegra/Scripts.hs#L483-L524)
with the ledger commit byte for byte. This separate check covers source
identity. It does not rerun the solver or execute Haskell.

[Contribute a theorem](AGENTS.md). Implementation-specific translations and
observations belong in downstream repositories such as
[amaru-rattle](https://github.com/lambdasistemi/amaru-rattle).
