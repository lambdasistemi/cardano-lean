# Cardano ledger rules in Lean

This library formalizes transaction interval membership, native-script time
conditions and two stake account edits. Slots and coin amounts are natural
numbers. Interval endpoints are independently optional.

| Rule | True exactly when | Lean theorem |
| --- | --- | --- |
| [Slot membership](lean/CardanoInterval.lean) | The slot meets every present bound, inclusive below and exclusive above | `NodeSpec.Payment.interval_iff` |
| [Start lock](lean/CardanoTimelock.lean) | A lower bound exists and is at least the lock | `NodeSpec.Timelock.start_iff` |
| [Expiry lock](lean/CardanoTimelock.lean) | An upper bound exists and is at most the lock | `NodeSpec.Timelock.expire_iff` |
| [Explicit stake registration](lean/CardanoStake.lean) | The credential is absent and the offered deposit equals the price | `NodeSpec.Stake.register_iff` |
| [Explicit stake deregistration](lean/CardanoStake.lean) | The account exists, rewards are zero and the refund equals its recorded deposit | `NodeSpec.Stake.retire_iff`, `edit_price` |

For the interval [20, 42), a start lock of 20 and an expiry lock of 42
both pass. Slot 42 itself falls outside the interval. With both endpoints
absent every slot is in the interval and both time locks fail.

## Correspondence with the Conway specification

The [rule map](pins/conway.json) pins the formal ledger to
[15b60af624de](https://github.com/IntersectMBO/formal-ledger-specifications/tree/15b60af624de190ad6c27841377a31dd227d0ec6).
Both proof assistants check both directions for each guard. Slots and endpoints are arbitrary.
The interval can even be empty or reversed.

| Upstream rule | [Agda proofs](agda/Correspondence.agda) | [Lean equivalence](lean/Correspondence.lean) |
| --- | --- | --- |
| [inInterval](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L403-L407) | `Membership.sound`, `complete` | `Conway.interval` |
| [evalTSt](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Timelock.lagda.md#L82) | `Locks.start-sound`, `start-complete` | `Conway.start` |
| [evalTEx](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Timelock.lagda.md#L83) | `Locks.expire-sound`, `expire-complete` | `Conway.expire` |
| [DELEG-reg](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Certs.lagda.md#L461-L465) | `Stake.reg-sound`, `reg-complete` | `Conway.registration`, `registration_image`, `explicit_agreement` |
| [DELEG-dereg](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Certs.lagda.md#L456-L459) and [ValidCertDeposits](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L284-L288) | `Stake.retire-sound`, `retire-complete` | `Conway.retirement` |

Agda imports the pinned relations directly. In safe mode it proves that
each relation holds exactly when its [bounds equation](agda/Bounds.agda) or
[stake guard](agda/StakeGuards.agda) holds. It also checks that the [natural slot instance](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Core/Specification/Epoch.lagda.md#L111-L115)
uses the standard natural-number comparisons. Keys are arbitrary and unused in
both time cases.

A [small renderer](checks/equations.py) copies the eight right-hand sides
verbatim into [Lean equations](lean/Bounds.lean). The [stake renderer](checks/stake.py)
maps Agda product, sum and equality to conjunction, disjunction and equality
in [Lean](lean/StakeGuards.lean). The remaining trust boundary is the renderer
and the interpretation of natural numbers, optional values and propositions
in the two languages. Neither kernel checks the other kernel's proof terms.

## Stake accounts

For one credential, read the effective state just before its certificate.
A missing rewards entry represents an absent account. For an existing account
the rewards and credential deposit maps must describe the same account.
We assume an absent credential has no stale delegations. Agda checks the
post-state of the maps. Lean keeps the deposit, rewards and optional special
DRep vote. Pool bindings, credential identifiers and pointers are projected out.
Outer `none` means rejection, `some none` means successful removal.

**A missing amount and an explicit zero differ.** With price 2, registering
a fresh credential without an amount succeeds and costs 2. Offering 0
explicitly fails. The [Haskell conformance adapter](https://github.com/IntersectMBO/cardano-ledger/blob/0372ead6df89a7bf52eb8fc4ea9f6633366f91c7/libs/cardano-ledger-conformance/src/Test/Cardano/Ledger/Conformance/SpecTranslate/Conway/Deleg.hs#L57-L63)
maps both inputs to Agda amount 0. `registration_image` proves that Agda
accepts exactly when some accepted offer maps to that amount.
`explicit_agreement` identifies the only disagreement with a purely explicit
reading, namely a fresh credential, zero amount and nonzero price. Successful
registration records the protocol price, sets rewards to zero and preserves
the delegation maps.

**The refund uses the recorded deposit.** If the price changes from 2 to 3,
an account with zero rewards and deposit 2 can still be removed for 2.
Agda checks the reward entry in DELEG and the refund separately in
`ValidCertDeposits` for a singleton explicit deregistration. Lean proves
independence from the current price for every account and refund.
These results concern one certificate at a time. They exclude transaction
sequencing, error priority, witnesses and rollback.

## Tracking upstream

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

Import `CardanoInterval`, `CardanoTimelock`, `CardanoStake` or
`Correspondence` from the `cardanoLean` Lake package. The other script and
stake action constructors provide context. Decoding, delegation, whole
transaction acceptance and node equivalence are outside the proved scope.

## Haskell reference

The [reference manifest](pins/reference.json) identifies the
[cardano-node 11.1.3 project](https://github.com/IntersectMBO/cardano-node/blob/938cba990357ae7c4b7f95c8f75dd9d31174bbeb/cabal.project)
and the Allegra package selected in a GHC 9.12.2 Cabal solution.
Run `nix build .#reference` to check the project and source archive hashes
and compare the packaged [Scripts.hs](https://github.com/IntersectMBO/cardano-ledger/blob/0372ead6df89a7bf52eb8fc4ea9f6633366f91c7/eras/allegra/impl/src/Cardano/Ledger/Allegra/Scripts.hs#L483-L524)
with the ledger commit byte for byte. It also checks the source hashes for
[Conway DELEG](https://github.com/IntersectMBO/cardano-ledger/blob/0372ead6df89a7bf52eb8fc4ea9f6633366f91c7/eras/conway/impl/src/Cardano/Ledger/Conway/Rules/Deleg.hs#L233-L269)
and its conformance adapter at the same ledger revision. This separate
check covers source identity. It does not rerun the solver or execute Haskell.

[Contribute a theorem](AGENTS.md). Implementation-specific translations and
observations belong in downstream repositories such as
[amaru-rattle](https://github.com/lambdasistemi/amaru-rattle).
