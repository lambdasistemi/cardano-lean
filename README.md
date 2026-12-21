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

## Correspondence with the Conway specification

The [rule map](pins/conway.json) pins the formal ledger to
[15b60af624de](https://github.com/IntersectMBO/formal-ledger-specifications/tree/15b60af624de190ad6c27841377a31dd227d0ec6).
Both proof assistants check both directions for every choice of slot and endpoints.
The interval can even be empty or reversed.

| Upstream rule | [Agda proofs](agda/Correspondence.agda) | [Lean equivalence](lean/Correspondence.lean) |
| --- | --- | --- |
| [inInterval](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L403-L407) | `Membership.sound`, `complete` | `Conway.interval` |
| [evalTSt](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Timelock.lagda.md#L82) | `Locks.start-sound`, `start-complete` | `Conway.start` |
| [evalTEx](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Timelock.lagda.md#L83) | `Locks.expire-sound`, `expire-complete` | `Conway.expire` |

Agda imports the pinned relations directly. In safe mode it proves that
each relation holds exactly when the corresponding [bounds equation](agda/Bounds.agda)
holds. It also checks that the [natural slot instance](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Core/Specification/Epoch.lagda.md#L111-L115)
uses the standard natural-number comparisons. Keys are arbitrary and unused in
both time cases.

A [small renderer](checks/equations.py) copies the eight right-hand sides
verbatim into [Lean equations](lean/Bounds.lean). Lean proves the equivalences
using the original three theorems. The remaining trust boundary is the renderer
and the interpretation of natural numbers, optional values and propositions
in the two languages. Neither kernel checks the other kernel's proof terms.

The [daily comparison](https://github.com/lambdasistemi/cardano-lean/actions/workflows/upstream.yml)
runs at 05:23 UTC. Reproduce it with `nix run .#upstream`. It reads Git objects
from upstream HEAD, reports the revisions and fails on changes to the specification
tree, library extensions or monitored build inputs. This includes possible
indirect dependencies. It never advances the pin. A failure requests review,
even if only explanatory text in a literate module changed.

## Check the model

On x86-64 Linux, enable Nix flakes and nix-command and run `nix run .`.
The first build checks the imported Agda libraries and caches them separately.
Subsequent builds check the Agda proofs, regenerated equations, Lean proofs,
[axiom reports](checks/axioms.txt), theorem inventory and negative controls.
The controls change one boundary at a time and require both kernels to reject the
corresponding proofs after the changed equations compile.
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
