# Cardano ledger rules in Lean

This library formalizes input resolution, transaction interval, size,
network, address and treasury checks, all six native script constructors, script
witnesses, four stake account edits, output minimums, resource and size limits, fees
and collateral. Slots and coin amounts are natural numbers. Interval
endpoints are independently optional.

| Rule | True exactly when | Lean theorem |
| --- | --- | --- |
| [Slot membership](lean/CardanoInterval.lean) | The slot meets every present bound, inclusive below and exclusive above | `NodeSpec.Payment.interval_iff` |
| [Transaction preflight](lean/CardanoPreflight.lean) | The slot is in bounds, transaction size fits and any declared network ID matches | `NodeSpec.Preflight.sizeOK_iff`, `networkOK_iff`, `check_iff` |
| [Current treasury](lean/CardanoTreasury.lean) | The amount is absent or equals the local treasury | `NodeSpec.Treasury.check_iff`, `omitted`, `zero_iff` |
| [Input resolution](lean/CardanoInputs.lean) | Spending is nonempty, every input resolves and distinct collateral count fits | `NodeSpec.Inputs.check_iff`, `distinctCount_eq`, `distinctCount_congr` |
| [Transaction resources](lean/CardanoResources.lean) | Reference size, memory and steps each fit the corresponding transaction limit | `NodeSpec.Resources.refOK_iff`, `unitsOK_iff`, `check_iff`, `at_limit`, `relax` |
| [Combined UTXO checks](lean/CardanoUTXO.lean) | All six groups of covered premises hold on the supplied data | `NodeSpec.UTXO.check_iff` |
| [Output and withdrawal addresses](lean/CardanoAddresses.lean) | All output and withdrawal networks match and bootstrap attributes fit | `NodeSpec.Addresses.valid_iff`, `check_iff`, `combined_iff` |
| [Start lock](lean/CardanoTimelock.lean) | A lower bound exists and is at least the lock | `NodeSpec.Timelock.start_iff` |
| [Expiry lock](lean/CardanoTimelock.lean) | An upper bound exists and is at most the lock | `NodeSpec.Timelock.expire_iff` |
| [Native script](lean/CardanoTimelock.lean) | The recursive Boolean evaluator accepts exactly the valid scripts | `NodeSpec.Timelock.eval_iff`, `sig_iff`, `every_iff`, `one_iff`, `threshold_iff`, `count_iff` |
| [Script witnesses](lean/CardanoWitnesses.lean) | Every needed native script present passes and witness hashes equal needed hashes minus references | `NodeSpec.Timelock.checkScripts_iff`, `authorize_iff`, `authorize_specialization` |
| [Explicit stake registration](lean/CardanoStake.lean) | The credential is absent and the offered deposit equals the price | `NodeSpec.Stake.register_iff` |
| [Explicit stake deregistration](lean/CardanoStake.lean) | The account exists, rewards are zero and the refund equals its recorded deposit | `NodeSpec.Stake.retire_iff`, `edit_price` |
| [Special vote](lean/CardanoStake.lean) | The account exists | `NodeSpec.Stake.delegate_iff` |
| [Registration with special vote](lean/CardanoStake.lean) | The credential is absent and the amount equals the price | `NodeSpec.Stake.join_vote_iff` |
| [Collateral minimum](lean/CardanoCollateral.lean) | The charge covers the fee percentage rounded up to whole lovelace | `NodeSpec.Collateral.minimum_iff`, `minimum_tight` |
| [Net collateral](lean/CardanoCollateral.lean) | The input coin equals the return plus the charge and any declared amount matches the charge | `NodeSpec.Collateral.charge_iff` |
| [Fee and conditional collateral](lean/CardanoFees.lean) | The fee reaches its minimum and a nonempty redeemer map implies the collateral checks | `NodeSpec.Fees.check_iff`, `empty_iff`, `nonempty_iff` |
| [Linear fee](lean/CardanoFees.lean) | Under the zero-cost conditions below, the paid fee reaches `a * bytes + b` | `NodeSpec.Fees.linear_iff` |
| [Minimum output coin](lean/CardanoMinCoin.lean) | Under the order law below, the output holds at least `(160 + bytes) * price` coin | `NodeSpec.MinCoin.check_iff`, `coin_iff`, `tight`, `below`, `zero_price`, `minimum_size_mono`, `minimum_price_mono` |
| [Output checks](lean/CardanoOutputs.lean) | Each ordinary output and any collateral return meets its minimum and fits the value size limit | `NodeSpec.Outputs.check_iff`, `checkAll_iff` |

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
| [UTXO preflight](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L584-L604) | `Preflight.sound`, `complete`, `decompose`, `assemble` | `Conway.preflight` |
| [Current treasury premise](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L605) | `TreasuryMatch.sound`, `complete`, `decompose`, `assemble` | `Conway.treasury` |
| [UTXO inputs](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L582-L587) | `Inputs.sound`, `complete`, `inhabited`, `enumeration`, `decompose`, `assemble`, `Resolution.exact`, `resolve` | `Conway.inputs`, `NodeSpec.Resolution.agrees` |
| [UTXO resources](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L594-L595) | `Resources.sound`, `complete`, `Projected.scalar`, `decompose`, `assemble` | `Conway.resources` |
| [UTXO composition](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L565-L608) | `Combined.sound`, `complete`, `exact` | `Conway.combined` |
| [UTXO addresses](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L600-L603) | `Addresses.sound`, `complete`, `decompose`, `assemble`, `exact` | `Conway.addresses` |
| [UTXO value](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L588-L592) | `Accounting.sound`, `complete`, `decompose`, `assemble`, `exact` | `Conway.value` |
| [UTXOS](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L507-L540) | `PhaseTwo.sound`, `complete`, `exact`, `Determinism.utxos`, `utxo` | `Conway.scripts`, `NodeSpec.Transition.step_iff`, `deterministic` |
| [UTXOS maps](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L525-L540) | `MapUpdate.sound`, `complete`, `ordinary`, `collateral` | `Conway.entry` |
| [Generated outputs](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L169-L196) | `Generated.sound`, `complete`, `ordinary`, `collateral` | `Conway.generated` |
| [evalTEx](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Timelock.lagda.md#L83) | `Locks.expire-sound`, `expire-complete` | `Conway.expire` |
| [evalTimelock](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Timelock.lagda.md#L77-L83) | `Scripts.sound`, `complete` | `Conway.native` |
| [UTXOW-inductive](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxow.lagda.md#L232-L259) | `Witnesses.sound`, `complete`, `decompose`, `assemble` | `Conway.witnesses` |
| [DELEG-reg](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Certs.lagda.md#L461-L465) | `Stake.reg-sound`, `reg-complete` | `Conway.registration`, `registration_image`, `explicit_agreement` |
| [DELEG-dereg](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Certs.lagda.md#L456-L459) and [ValidCertDeposits](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L284-L288) | `Stake.retire-sound`, `retire-complete` | `Conway.retirement` |
| [DELEG-delegate](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Certs.lagda.md#L447-L454) | `Stake.delegate-sound`, `delegate-complete` | `Conway.delegation` |
| [collateralCheck](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L436-L445) | `Minimum.minimum-sound`, `minimum-complete` | `Conway.collateral` |
| [collateralBalance and totalCollateral](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L436-L445) | `Minimum.settlement-sound`, `settlement-complete` | `Conway.settlement` |
| [UTXO-inductive](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L565-L615) | `Fees.fees-sound`, `fees-complete`, `decompose`, `assemble` | `Conway.fees` |
| [Indexed output minimum](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L578-L599) | `OutputMinimum.sound`, `complete`, `decompose`, `assemble` | `Conway.minCoin` |
| [Output minimum and size](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L596-L599) | `Outputs.sound`, `complete`, `unindex`, `decompose`, `assemble` | `Conway.outputSize` |
| [minfee](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L181-L187) | `Linear.linear-sound`, `linear-complete` | `Conway.linearFee` |

Agda imports the pinned relations directly. In safe mode it proves that
both directions for the [bounds](agda/Bounds.agda), [stake guards](agda/StakeGuards.agda)
and [collateral equations](agda/Collateral.agda) with its other premises. It also checks that the [natural slot instance](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Core/Specification/Epoch.lagda.md#L111-L115)
uses the standard natural-number comparisons. Keys are arbitrary and unused in
both time cases.

A [small renderer](checks/equations.py) copies the eight right-hand sides
verbatim into [Lean equations](lean/Bounds.lean). The [stake renderer](checks/stake.py)
maps Agda products and sums to conjunction and disjunction in
[Lean](lean/StakeGuards.lean), preserving implication and equality.
The [collateral renderer](checks/collateral.py) copies the inequality verbatim
and translates the optional declaration and coin equation. The
[fee renderer](checks/fees.py) maps products in the [fee rule](agda/FeeGuard.agda)
to conjunctions, preserving the conditional.
The remaining trust boundary includes the renderers
and the interpretation of natural numbers, optional values and propositions
in the two languages. Neither kernel checks the other kernel's proof terms.

## Combined UTXO checks

`NodeSpec.UTXO.check ops r` decides 13 of the 19 premises before the
[UTXOS transition](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L582-L608). `check_iff` is universal
over the supplied data, with decidable equality on values. It characterizes
the Boolean result by `Conditions ops r`. For example, spending input 1
with collateral labels `[3,3]` and collateral limit 1 passes the count
check. With a nonempty redeemer map, removing both copies fails the
conditional collateral check even though the count is now below the limit.

| Group | UTXO premises | What to supply from the same environment, state and transaction |
| --- | --- | --- |
| [Inputs](#input-resolution-and-collateral-count) | 1, 2, 6 | All three input memberships and the UTXO domain with faithful labels, plus the collateral count limit |
| [Fees](#fee-and-conditional-collateral) | 4, 5 | Ledger minimum fee, paid fee, percentage, redeemer count, collateral key checks, both full balances and optional total collateral |
| [Preflight](#transaction-preflight) | 3, 10, 18 | Slot and optional bounds with their order, transaction size and limit, expected network and optional declaration with faithful labels |
| [Treasury](#current-treasury) | 19 | Environment amount and optional current treasury |
| [Resources](#transaction-resource-limits) | 11, 12 | Ledger reference size and total declared execution units, protocol limits and the componentwise comparison law |
| [Outputs](#checking-the-value-size-as-well) | 13, 14 | Each indexed output's serialized size, value size and coin under the injected order law, optional return last, byte price and value size limit |

The fee inputs reuse the distinct collateral count from the input list.
The caller supplies the value operations with faithful equality, coin
projection, injection and addition. `inputs` is the balance restricted to
collateral inputs and `outputs` is the empty or singleton return balance.
The return must agree with the optional output used for output checks.
Preserve every optional field and the distinction between an empty and
a nonempty redeemer map. No linear fee specialization is required.

Agda's `Combined.exact` proves, for each fixed environment, pre-state,
transaction and post-state, that UTXO is equivalent to the six groups,
the following six remaining premises and the UTXOS step to that post-state.

* Premises 7 and 8 require conservation and zero coin in the mint.
* Premise 9 checks outer presence after mapping the upper slot when
  the redeemer map is nonempty and an upper bound exists. See the
  [conversion boundary](#upper-slot-conversion) below.
* Premise 15 limits bootstrap address attribute size to 64.
* Premises 16 and 17 check the networks of outputs and withdrawal accounts.

The [composition](agda/CombinedGuard.agda) and [renderer](checks/combined.py)
preserve the six-way conjunction. `Conway.combined` relates the executable
check to the rendered component equations, using coin order for the output
projection. The Agda result keeps abstract value and execution unit orders.
The table's projection requirements connect the two interpretations.
Neither kernel checks that a caller derived consistent measurements from
a serialized transaction. Passing this check alone gives no UTXO or
UTXOW transition.

### Output and withdrawal addresses

`NodeSpec.Addresses.check expected ordinary collateralReturn withdrawals`
checks all output addresses, including a return if present, and every
network in the withdrawal map's domain. Project each
[address](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Core/Specification/Address.lagda.md#L90-L108) to its network
and an optional bootstrap attribute size. A base address has `none`.
A bootstrap address has `some n`, including `some 0`. Use labels preserving
and reflecting network equality. With expected network 1, `⟨1,some 64⟩`
passes and `⟨1,some 65⟩` fails. A wrong network on the return alone or a
single withdrawal account also fails. The transaction's optional network
declaration has no effect on these three checks.

`Addresses.combined ops r ordinary collateralReturn withdrawals` uses
`r.expected` and adds the [address predicate](agda/AddressGuard.agda)
to the previous check. Supply one address per ordinary output in the
same order as `r.ordinary`, the address of the very same optional return
as `r.collateralReturn`, and the networks of all withdrawal accounts.
These are caller obligations. No address decoding, alignment check or
derivation from credentials is performed. `combined_iff` is universal
over the supplied data. The [renderer](checks/addresses.py) preserves
the universal output test and the withdrawal predicate.

For any fixed UTXO transition, Agda's `Addresses.exact` combines these
three premises with the previous 13. Reconstruction still requires
conservation, zero coin mint, the literal upper-slot premise and the
UTXOS transition to the same final state.

### Conservation and the complete list of UTXO premises

[CardanoValue](lean/CardanoValue.lean) adds premises 7 and 8.
For any value type with decidable equality, `NodeSpec.Value.check ops fee f`
tests equality of the two [full values](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L464-L481)
and separately requires zero coin in the mint. `check_iff` characterizes
this test. The [equation](agda/ValueGuard.agda) and [renderer](checks/value.py)
preserve left association and inject each coin amount separately.

* Consumed value adds mint, net refund and withdrawals to the spending balance.
* Produced value adds fee, net new deposits and donation to the payment balance.

Use the coin totals of the pre-state deposit map and the result of
[updateDeposits](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L383-L401)
with that map, body and protocol parameters, including proposals and
certificates. A decrease refunds the difference. An increase charges the
difference. Equal totals contribute zero on both sides. Agda proves these
natural subtractions agree with the negative and positive parts of the
signed change. For example, spending 440 and withdrawing 10 pays for
outputs of 340, a fee of 100, a deposit increase from 10 to 15 and a
donation of 5. A decrease from 20 to 15 instead needs only 430 spent.
Minting one coin while spending one less still fails. Minting two tokens
with zero coin requires accounting for both tokens in the output balance.

`NodeSpec.Value.all ops r ordinary collateralReturn withdrawals f` combines
these checks with `Addresses.combined` using the same `r.fee`. Its
`all_iff` theorem holds for arbitrary supplied projections. The 16 earlier
premises and these two tests suffice because `upper_mapped` proves
premise 9 universally. `failed_conversion` exhibits the [outer option
distinction](#upper-slot-conversion). This check cannot establish UTC
conversion success.

To interpret this result for one ledger transaction the resolver must
supply all the [six groups](#combined-utxo-checks) and [address
data](#output-and-withdrawal-addresses) above, consistently with the same
environment and pre-state. In particular,

* Use membership-preserving input labels with equality reflected across
  all three sets and the UTXO domain. Supply the actual minimum fee,
  redeemer count, collateral key checks and declared total. Keep all
  protocol limits, measured sizes, execution aggregates, slot bounds,
  network labels, treasury amount and optional declarations as specified
  above, including the componentwise and injected coin order laws.
* `f.spent` is the full balance restricted to spending inputs. Compute
  `r.inputs` separately by restricting to collateral inputs. Use each
  restriction as a map, regardless of repeated input labels.
* `f.paid` is the balance of `outs` on ordinary outputs alone. Use those
  exact output occurrences in order, including repeats, for both
  `r.ordinary` and the address list. Use the same optional return for
  its measurements, its address and `r.outputs`, the balance of the
  empty or singleton return map.
* Take `withdrawals` from every account in the withdrawal map's domain
  and `f.withdrawals` from the coin total of that same map. Take `f.mint`
  and `f.donation` directly from the body and both deposit totals as above.
  The same value representation must preserve addition, injection and
  coin projection and preserve and reflect full ledger value equality.

Lean does not validate the resolver or cross-check the lists. In Agda,
`Accounting.exact` proves for each environment, pre-state, transaction
and post-state that the pinned UTXO step is equivalent to the projected
guards together with the UTXOS transition to that very post-state.
The Boolean test alone establishes neither that transition nor UTXOW.

### Upper slot conversion

The pinned [prose](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L553-L558)
describes successful translation to UTC. The [constructor](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L590-L592)
uses [functor map](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Prelude.lagda.md#L64-L65) with a
[partial conversion](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Abstract.lagda.md#L54).
For example, if the upper bound is `just s` and conversion of `s` returns
`nothing`, mapping gives `just nothing`. It differs from outer `nothing`.
An absent upper bound makes the antecedent false. Agda's
`UpperMapping.failed`, `present` and `literal` establish this distinction
and prove the pinned premise for every input. Successful UTC translation
cannot be inferred. The composition retains the literal premise unchanged.

## UTXOS state transition

For any pre-state, projected effects and three Booleans,
[`NodeSpec.Scripts.step`](lean/CardanoScripts.lean) returns an optional
post-state. `step_iff` characterizes every returned state and `unique`
shows that two results for the same arguments agree. Use the same
transaction, environment and pre-state throughout.

* `evaluated` is the [evaluation of the collected phase-two scripts](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Validation.lagda.md#L114-L123)
  using those parameters, transaction and UTXO. `declared` is the
  transaction's `isValid`. A mismatch returns `none`.
* With both true, `certOK` must reflect [ValidCertDeposits](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L258-L300)
  on the protocol parameters, pre-state deposits and ordered certificates.
  False rejects this branch. True selects `ordinaryUTxO`, adds the paid
  fee, replaces deposits with the full `updateDeposits` result and adds
  the transaction donation.
* With both false, either value of `certOK` selects `collateralUTxO`,
  adds [collateralFees](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L194-L200)
  as `charge` and leaves deposits and donations unchanged.

Supply both exact maps. For the ordinary branch remove spending inputs
and take the left-biased union with `outs`. For collateral remove
collateral inputs and take the left-biased union with `collateralOuts`.
Surviving old entries take precedence. With initial fees 7, fee 100 and
charge 150, the two successful transitions yield 107 and 157 respectively.

Agda's `PhaseTwo.sound` and `complete` relate both constructors to the
[branch predicate](agda/ScriptsGuard.agda) with these exact post-states.
`PhaseTwo.exact` combines it with `Accounting.Covered` for the same UTXO
step. The [renderer](checks/scripts.py) carries both alternatives and
post-state equalities to Lean. The state and effect projections must
preserve the maps and scalar operations. Lean does not run the scripts,
check the certificate sequence or compute these maps. The other UTXO
conditions and the UTXOW witness rules remain separate checks.

### Removing inputs and adding outputs

[`NodeSpec.Map.update old spent generated`](lean/CardanoMap.lean) implements
the two restricted unions above for arbitrary keys and outputs. A map
is observed by its lookup function `K → Option O`. Use a key predicate
returning true exactly for spent inputs. Remove those inputs first.
For each key, keep any surviving old value. Otherwise use the generated
lookup, including absence. No disjointness assumption is needed.

For example, if old key 3 carries 30 and generated key 3 carries 99,
leaving key 3 unspent returns 30 and blocks 99. Spending it returns 99.
Spending it with no generated entry returns `none`. Key presence is
independent of which output is being queried. `entry_iff` and `none_iff`
characterize both lookup results. `preserved`, `removed` and `absent`
give the three cases directly.

`NodeSpec.Map.step pre changes evaluated declared certOK` computes both
UTXO maps for `Scripts.step`. Use spending inputs with [ordinary outputs](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L169-L173)
and collateral inputs with the [optional return](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L194-L196).
Supply the exact generated maps, preserving transaction ID and index.
Ordinary indices start at zero. The return is absent or at the index
equal to the number of ordinary outputs. Preserve key identity, output
identity and membership in the pre-state and both generated maps.
Other UTXOS inputs retain their previous obligations.

Agda's `MapUpdate.ordinary` and `collateral` characterize membership in
each actual post-state. The [predicate](agda/MapGuard.agda) and
[renderer](checks/entry.py) distinguish a matching pair from any entry
at that key. The Lean correspondence is pointwise. It does not derive
propositional equality of Agda maps from agreement on all lookups.

## Deterministic UTXO transition

[`NodeSpec.Transition.step ops pre p`](lean/CardanoTransition.lean)
returns the optional post-state of the combined projection. It first
requires [all UTXO guards](#conservation-and-the-complete-list-of-utxo-premises),
even on the collateral branch. It then uses [the map transition](#removing-inputs-and-adding-outputs).
`step_iff` characterizes each returned state by this conjunction.
`Map.step_iff` expands its second part into the two branch equations.

Use the same faithful natural labels for input keys everywhere, including
the pre-state lookup and generated maps. The function takes the spending
and collateral membership tests directly from `p.resolved`. It reuses the
paid fee and the donation in `p.flows` and computes the collateral charge
from the same full collateral balances as the guards. For example, with
initial fees 7, fee 100 and collateral balances 500 and 350, agreement
on true yields fees 107 and agreement on false yields 157, provided the
corresponding premises hold. A failed conservation check rejects both.

All earlier resolver obligations still apply. In particular,

* `resolved.resolved` must describe the domain of `pre.utxo`. Derive the
  restricted balances and key-lock results from that same map.
* The generated maps must encode the exact ordered outputs, transaction
  ID and optional return used for the payment balance, collateral return
  balance, measurements and addresses.
* The pre-state and updated deposit maps must give the two totals in
  `flows`. Use the same transaction, parameters and pre-state for the
  updated map, certificate predicate, validity flag, script evaluation,
  redeemer map, all measurements and the environment fields.

These are obligations on supplied projections. For example, changing a
supplied balance can change the charge without changing the lookup map.
The function does not reconstruct or validate those projections.

For fixed transaction structure, abstract functions, environment, initial
state and transaction, Agda's `Determinism.utxos` and `Determinism.utxo`
prove equality of any two resulting states in the pinned relations.
The common flag excludes opposite branches. In the same branch both
states equal the same constructor target. This reasoning needs no map
extensionality or uniqueness of proof terms. In Lean, `Map.target` and
`Map.deterministic` fix the result from the pre-state, changes and
declared flag whenever a transition exists. `Transition.deterministic`
lifts uniqueness to the combined check. None of these theorems requires
a transition to exist or proves UTXOW acceptance.

### Resolving inputs from the pre-state

[`NodeSpec.Resolution.step ops pre p`](lean/CardanoResolution.lean)
uses the same arguments as `Transition.step`. It ignores the supplied
domain list and queries `pre.utxo` for spending, reference and collateral
keys. `found_iff` says a key is in the resulting list exactly when it is
required and has an output. Repeated keys are allowed. The collateral
count still uses distinct keys.

`step_iff` requires an output for every required key in addition to
the transition with domain membership already satisfied. Agda's
`Resolution.exact` proves that this existence condition is equivalent to
[domain inclusion](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L583),
and `resolve` extracts it from every UTXO step. The Lean theorem
`agrees` recovers the same optional post-state as `Transition.step` if
the supplied list and lookup agree on the required keys alone.

For example, listing reference key 2 as resolved while omitting it from
the pre-state can satisfy the supplied-domain test. The lookup version
rejects this input on both branches. A present output with zero coin
counts as present. This version still requires faithful key labels,
correct restricted balances and locks, and the other projections above.
It needs no enumeration of the whole pre-state.

### Shared output and withdrawal records

[`NodeSpec.Aligned.step ops pre p b`](lean/CardanoAligned.lean) runs
`Resolution.step` after projecting a bundle of records. In `b`, supply
one record for each ordinary output in order, the optional return,
one withdrawal record per distinct reward account, and a function
`key i` labeling the transaction ID paired with index `i`. Each output
record holds the raw output, full value, serialized byte count at that
index, value size and address. Withdrawal records hold network and amount.
Repeated network labels and zero amounts must be retained.

`project` replaces the following fields in the supplied projection.
The earlier values of these fields have no effect on the result.

| Common source | Derived fields |
| --- | --- |
| Ordinary records | Ordered output measurements, addresses, payment balance and ordinary output map |
| Optional return | Optional measurements and address, collateral return balance and return map |
| Withdrawal records | Network list and total amount |

`ordinary_at` ties the measurement, address and generated lookup to each
occurrence. `return_alignment` uses the ordinary list length for the return.
`withdrawal_at` and `totals` relate network and amount projections to the
same list. `step_iff` retains actual input resolution and the combined
transition for this projection.

For example, with `key i = i + 4`, two identical ordinary payments of 340
appear at 4 and 5 and contribute 680 together. A return of 350 appears
only in the collateral map at 6. With no ordinary outputs the return
takes index zero. With no return its map is empty. Withdrawals of 4 and
6 on one network contribute 10. Changing the network of either account
can fail the network check while leaving that total unchanged.

Agda's `Generated.indexed` proves that deduplication in
[`fromListᵐ` on indexed outputs](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L169-L176)
retains every position because the indices are unique. `ordinary` and
`collateral` characterize membership in the two generated maps. The
[equation](agda/GeneratedGuard.agda) and [renderer](checks/generated.py)
share the existential index and key equality. Interpret membership in
the zero-based zip as lookup at that position in Lean. `generated_iff`
requires injective key labels. `returned_iff` characterizes the optional
singleton directly.

The caller must supply faithful labels across old and new keys, coherent
raw outputs, values, measurements and addresses, and exactly the entries
of the withdrawal map. A network label alone does not identify an account.
The value fold uses addition with injected zero. Its interpretation as
ledger balance requires the ledger's commutative monoid laws, faithful
projection of full values and the same summands as the indexed map sum.
The Lean proofs establish the fold and the withdrawal list sum. They do
not verify decoding, account uniqueness, or transport an arbitrary Agda
indexed sum into Lean. The other input, deposit, fee, resource and script
projection obligations still apply.

### Funding from the input map

[`NodeSpec.Funding.step ops value keyLock pre p b`](lean/CardanoFunding.lean)
overwrites spent value, collateral input value and collateral key checks
before running `Aligned.step`. For every key and raw output, `entries_iff`
requires both selection and a matching pre-state lookup. The
[Agda proof](agda/Correspondence.agda) specializes this
[equation](agda/FundingGuard.agda) to both
[spending](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L470-L475)
and [collateral](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L436-L445).
`distinct` proves uniqueness of projected keys. `balance_eq` compares the
fold with any exact enumeration with distinct keys when the addition
steps commute. `locks_iff` checks all found collateral outputs. `totals`
ties both balances and the net charge to the projection. `step_iff`
requires every requested key to resolve, including references.

For example, let keys 1 and 2 each hold 7 and key 3 hold 90. Spending
[1, 1, 2], collateral [2, 2] and references [3] yield 14 spent, 7 in
collateral and only the lock of 2. A missing 3 rejects either branch.
An empty group contributes injected zero. The enumeration visits only
requested keys. Ledger interpretation requires faithful keys, a value
observer agreeing with the ledger's hashed output projection, a lock
observer agreeing with verification-key addresses, and the same value
monoid as for generated outputs. The bridge proves restriction membership.
Agreement of the cross-language value representations remains assumed.

### Candidate deposits and successive projections

[`NodeSpec.Deposits.step ops value keyLock total pre p b`](lean/CardanoDeposits.lean)
takes `total : D → Nat` and overwrites both deposit amounts before funding.
Use the ledger's deposit coin total and supply the
[candidate update](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L383-L401)
as `p.updated`. The `Accounting` and `PhaseTwo` proofs in
[Agda](agda/Correspondence.agda) use this same update in the two value
equations and the ordinary post-state. For any successful step, `committed`
identifies the resulting deposit state. `accounting` expands both sides
of the value equation, and `step_iff` ties the checks to execution.
From 5 to 7, charge 2. From 5 to 3, refund 2. At equality both amounts
are zero. A failed script still checks the candidate change but leaves
the deposit state untouched.

[`NodeSpec.Sequence.run ops value keyLock total pre items`](lean/CardanoSequence.lean)
threads successful states through an ordered list of projection and bundle
pairs. The empty list returns the initial state. The first rejection
returns `none`. For any split, `append` and `split_iff` characterize
composition. `resolves` ties every required lookup to the actual prefix
result. A second item can spend the first item's generated output, or
its collateral return on a failed script. A removed input without a
replacement fails even with a stale supplied domain.
[Examples](checks/FundingExamples.lean) exercise both branches.
Supply each item's environment, update, script evidence and other
unresolved fields relative to its actual input state. This is iteration
of the projected UTXO rule only. Block checks remain outside its scope.

### Coin conservation

[`NodeSpec.Conservation`](lean/CardanoConservation.lean) counts
[UTxO coin, fees, deposits and donations](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L427-L431)
over a finite list covering all live and generated keys. Repetitions
in that list count once. `covered` proves that this also covers the
result. Assume commuting value fold steps, additive coin projection and
coin-preserving injection. Supply faithful raw output values, injective
ordinary key labels and the same deposit interpretation as above.
`generated_balance` and `return_balance` identify the two map folds with
the aligned values. `update` proves that new coin plus removed coin equals
old coin plus generated coin when generated keys avoid surviving entries.
A removed key can be reused. A surviving key holding 7 would hide a
generated 12 at that key, so freshness matters.

For every successful `Deposits.step` satisfying those hypotheses,
`ordinary` proves that capital increases by exactly the withdrawal sum.
`collateral` proves unchanged capital on the failed-script branch when
there is at least one redeemer. Without that assumption, the projected
fee guard can skip collateral balance. For example, a return of 2 with
no collateral inputs would add 2 and charge zero. These are coin
identities for the projected transition. They do not establish native
asset conservation, certificate validity or block acceptance.

The [capital equation](agda/CapitalGuard.agda) and its
[renderer](checks/capital.py) compare a claimed total with the four
state components. In [Agda](agda/Correspondence.agda), `Capital.sound`
and `Capital.complete` identify this comparison with the pinned
`HasCoin-UTxOState` observation. `Capital.branches` computes it for
[both UTXOS constructors](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L510-L540).
Lean's `Conway.capital` and `Conservation.branches` give the corresponding
finite observation and branch calculations. They still describe the
result when a generated key collides. The map and deposit observations
must agree with the ledger to interpret that result.

### Accounting across a sequence

[`NodeSpec.Accounting.receipt ops value keyLock total pre items`](lean/CardanoAccounting.lean)
returns one amount per executed step in order. `fee_step` and `fees`
identify the increase in state fees with their sum for every successful
run. The receipt is empty on an empty run. `rejected` proves that a
rejected run returns no receipt. These facts require no freshness or
value algebra assumptions. Each amount is the ordinary fee or the net
collateral charge measured at that step's own input state.

For fixed exhaustive keys, `Grounds` requires `Ready` at each reachable
prefix, with the branch-specific coverage, freshness, fidelity and
collateral activity hypotheses above. Under those grounds and `Laws`,
`conserved` sums ordinary withdrawals over any successful projected run.
For example, withdrawing 3 and paying 15 creates a new key. Using that
key twice in the next collateral list with a return of 2 charges 13 once.
Spending the return with fee 2 gives the receipt [2, 13, 2] and raises
capital from 109 to 112. Trying to spend the removed collateral instead
rejects the run and its receipt.

### Deposit map updates

[`NodeSpec.DepositUpdate.step ops value keyLock total pp body pre p b`](lean/CardanoDepositUpdate.lean)
takes a deposit book indexed by purpose. It replaces `p.updated` with
`update pp body pre.deposits` before calling `Deposits.step`. Supply
the same body's transaction ID, proposal count and certificate list,
faithful identifiers within each purpose, the applicable prices and
an exact deposit coin total. Keep absent entries distinct from zero.

| [Projected certificate](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L242-L252) | Change at the selected purpose |
| --- | --- |
| Registration | Add the protocol key deposit to the credential |
| Delegation or DRep registration | Add the certificate amount to the credential or DRep |
| Pool registration | Insert the pool price only if the pool key is absent |
| Credential or DRep deregistration | Remove the corresponding key |
| Pool retirement or committee hot key registration | Leave the book unchanged |

[Apply proposals first](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L349-L385).
Process the tail before adding the proposal price at the index equal
to the tail length. `proposal_at` identifies exactly indices below the
count for that transaction ID. Then process certificates left to right.
`proposal_update` proves certificates preserve these proposal entries.
`pool_charge` adds the protocol price once exactly when a pool is absent
and occurs in the certificate list.
`certs_append` composes consecutive lists, `pool_update` handles a pool
anywhere in the list and `committed` gives the resulting lookup for
each executed branch. For example, two registrations at price 5 produce
5 from absence and retain an existing zero. Removing a credential then
delegating with 0 creates a present zero. Reversing the edits removes it.
See the [executable examples](checks/DepositExamples.lean).

[Safe Agda](agda/DepositEvidence.agda) proves the arbitrary-key observation
through both folds. `Deposit.update-at` in the [correspondence](agda/Correspondence.agda)
relates that observation in both directions to the pinned update.
The [edit equations](agda/DepositGuard.agda) generate the Lean comparison.
The constructor projection and fold correspondence require review across
languages. The separate [ValidCertDeposits premise](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L269-L292)
uses additive pool accumulation internally. Its evidence is still supplied.
This model computes the deposit candidate only and establishes no certificate
or delegation validity.

### Deposit updates across a batch

[`Batch.run`](lean/CardanoBatch.lean) processes a list of projected
transactions. Each item carries the prices and body used to compute its
candidate deposit book. Each step reads the state left by the preceding
one and overwrites any caller-supplied candidate. A rejected step stops
the run and leaves no receipt.

For every list, `prepared` equates this computation with the earlier
`Sequence.run` on a list prepared in advance. The preparation uses the
declared branch to predict the next book. The transition still checks
that declaration. The equality covers the entire optional state, even
when a declaration is wrong. The `final_book` theorem identifies the
book at the end of every successful run.

The [deposit fold](#deposit-map-updates) and `pool_at` fix the price at
each pool key. A prior entry, even zero, persists. Otherwise the first
ordinary settlement containing its registration supplies the amount.
For example, if the transaction at price 5 settles collateral and the
transaction at price 9 succeeds ordinarily, the recorded amount is 9.
If both settle ordinarily, it is 5. The [examples](checks/BatchExamples.lean)
also cover a collateral return and a rejected suffix.

The fee totals and coin conservation results carry over from
[sequence accounting](#accounting-across-a-sequence). Conservation still
requires its value laws and observations at every intermediate state.
This composes the projected UTxO rules. Prices, certificate validity and
the transaction context still come from the caller. There are no epoch
transitions or delayed pool deposit refunds inside this computation.

## Transaction preflight

`NodeSpec.Preflight.check slot lo hi txsize maxTxSize expected declared`
combines three [UTXO premises](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L584-L604) for every slot,
pair of optional endpoints, transaction size, maximum size, expected
network and optional transaction network ID.

* `Payment.validAt` includes the lower bound and excludes the upper bound.
  Each absent endpoint removes its own constraint.
* `sizeOK` compares the supplied [transaction size](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Transaction.lagda.md#L234)
  with the protocol maximum. Equality passes. The field is independent
  of the output and value sizes.
* `networkOK` accepts an absent [transaction network ID](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Transaction.lagda.md#L182)
  or one equal to the expected network. Use natural labels preserving and
  reflecting network equality. An explicit zero remains present.

At slot 8 with bounds 8 and 9, size 40 and limit 40, omission passes for
expected network 1. Declaring 0 fails, as does moving the slot to 9.
The [Agda test](agda/PreflightGuard.agda) and [renderer](checks/preflight.py)
preserve the three conditions. Reconstructing UTXO also needs the remaining
premises, including the output and withdrawal network checks, and the UTXOS
step. No serialization or error priority is specified.

## Current treasury

For any natural amount in the [UTXO environment](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L89)
and optional [transaction declaration](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Transaction.lagda.md#L183),
`NodeSpec.Treasury.check localAmount declared` accepts omission or exact
equality. With a local amount of 7, both `none` and `some 7` pass and
`some 0` fails. With a local amount of zero, `some 0` passes as well.
The [Agda equation](agda/TreasuryGuard.agda) and [renderer](checks/treasury.py)
keep omission distinct from a declaration. This premise compares supplied
amounts. It does not derive the treasury balance or validate withdrawals.
The other UTXO premises and the UTXOS step are required for reconstruction.

## Input resolution and collateral count

`NodeSpec.Inputs.check spending references collateral resolved maxCollateral`
requires a spending input, membership of every input from all three groups
in the UTXO domain, and at most `maxCollateral` distinct collateral inputs.
For each [input](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Transaction.lagda.md#L147) use a natural label preserving
and reflecting equality of both transaction ID and index. Preserve membership
in each group and the resolved domain. The test allows overlap among groups.
It checks neither the associated output values nor other UTXO premises.

At limit 1, spending `[1]`, references `[2]` and collateral `[3,3]` pass
with domain `[1,2,3]`. Adding a resolved fourth input to collateral breaks
the limit. Dropping 2 from the domain fails reference resolution. With no
spending inputs, references and collateral cannot satisfy nonemptiness.

Agda's `Inputs.inhabited` proves that inequality with the empty set gives
a member in the pinned list model and conversely. `Inputs.enumeration`
exhibits a duplicate-free list with the same membership and length equal
to `lengthˢ`. Lean's `distinctCount_eq` gives that length for every such
enumeration. `distinctCount_congr` permits reordering and repetitions.
The [guard](agda/InputsGuard.agda) and [renderer](checks/inputs.py)
separate each domain inclusion. Reconstructing UTXO also needs the other
premises and the UTXOS step.

## Transaction resource limits

`NodeSpec.Resources.check bytes maxBytes used limit` takes natural
reference script sizes and pairs of natural numbers for execution memory
and steps, in that order. Use the aggregates for the same transaction and
UTXO state, with both limits from its protocol parameters.

* `bytes` is [refScriptsSize](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L181-L182).
  Agda's `Resources.measured` checks the sum of the supplied
  [scriptSize](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Abstract.lagda.md#L51) over the ledger's
  list of reference scripts. Preserve this traversal and its multiplicities.
  `maxBytes` is `maxRefScriptSizePerTx`.
* `used` is the projection of [totExUnits](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L59-L60),
  the monoid sum of declared execution units in the redeemer map.
  `limit` is the corresponding projection of `maxTxExUnits`. The proof
  does not measure script execution or calculate serialization sizes.

The [ledger interface](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Base.lagda.md#L39-L51)
leaves the execution unit type and comparison abstract. `Resources.decompose`
and `assemble` retain that relation, the other UTXO premises and the UTXOS
step. `Projected.scalar` additionally requires a projection preserving and
reflecting the comparison as componentwise order. `Concrete` instantiates
the projection with the identity on pairs. Its comparison follows the
[pinned foreign instance](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Foreign/Script/Structure.agda#L58-L73).
This file is tracked as a source reference. The safe proof does not import
the foreign backend. The [Agda equation](agda/ResourceGuard.agda) and
[renderer](checks/resources.py) use the three scalar inequalities.

With limits 4 bytes, 5 memory and 8 steps, usage `4 (5,8)` passes.
Usage `4 (4,9)` fails despite spare memory. Raising any limits while
holding usage fixed preserves acceptance.

## Native scripts

The proof covers arbitrary finite nesting. Supply key membership and the
two optional interval endpoints. Represent key hashes in Lean by natural
identifiers that preserve membership. The signature leaf checks membership
only. Deriving or verifying the keys is outside this rule. Start and expiry
each need their respective endpoint and allow equality.

All requires every child and accepts the empty list. Any requires a passing
child and rejects the empty list. [MOf](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src-lib-exts/stdlib/Data/List/Relation/Unary/MOf.agda#L28-L33)
requires an ordered sublist of exactly `m` passing occurrences. With key 7
present, two copies of `sig 7` meet a threshold of two. A single copy fails
even if the supplied key list repeats 7. A threshold of zero always passes.

The [Agda evaluator](agda/Native.agda) recursively counts passing positions.
Its proofs build the upstream sublist witness and recover the count bound
from any such witness. The [renderer](checks/native.py) checks the equations
and maps the recursive list operations to Lean map, all, any and filtered
length. Lean proves equality with the [public evaluator](lean/CardanoTimelock.lean)
by structural induction. The independent `eval_iff` proof relates that
evaluator to `Valid` and uses `count_iff` for arbitrary Boolean predicates.

### Computing the deposit total

[`DepositTotal.total keys`](lean/CardanoDepositTotal.lean) supplies the
deposit observation to the [projected batch](lean/CardanoBatch.lean).
The opening key list must include every present purpose, even one
holding zero. Extra and repeated keys are allowed. The active list
drops absent keys and retains each live key exactly once. Every two
covering lists give the same total, regardless of order. An omitted
opening key violates coverage.

[Conway depositsChange](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L397-L401)
uses the coin totals before and after the candidate update.
`scope` extends the opening keys with the purposes of all certificate
edits and proposal indices in a batch. It covers every reached prefix
and the candidate for the next step, including an uncommitted candidate
on a collateral branch. This is a finite representation theorem for
the projected map. Representing the imported deposit map faithfully
and matching each transaction body and price remain assumptions.

`run_invariant` proves equality of the entire optional final state for
any two covering opening lists. Both executions therefore also agree
on rejection.

For example, a pool holding 0 keeps that amount at a price of 5.
Two proposals at price 7 and an existing stake deposit of 3 yield 17.
Listing the pool twice affects neither the total nor its membership.
See the [examples](checks/DepositTotalExamples.lean).

### Stronger contexts

`Stronger c d` requires every supplied key in `c` to remain in `d`.
Each existing lower bound must stay present and can increase. Each
existing upper bound must stay present and can decrease. A missing
endpoint can be supplied. Equality is allowed throughout.

Agda's `Scripts.stronger` and Lean's `valid_stronger` preserve a passing
script, including the same sublist of selected threshold occurrences.
`eval_stronger` gives the executable result. For example, changing bounds
from 4 and 9 to 8 and 7 preserves successful time locks even though no slot
lies in the new interval. This property concerns script satisfaction only.

`threshold_cap` rules out a threshold above the list length,
`threshold_zero` accepts every list and `threshold_duplicate` shows that
two out of two identical children has exactly the child's result.
Agda proves these directly on the relation as `Scripts.cap`,
`Scripts.zero-threshold` and `Scripts.duplicate`.

## Script witnesses

For any UTXOW environment, state and transaction, `Witnesses.decompose`
extracts two premises of the constructor. `assemble` needs the remaining
premises and the UTXO step to the same final state. The [equations](agda/WitnessGuard.agda)
and [renderer](checks/witnesses.py) keep the two tests independent.

* `NativeValid` checks each phase-one script in the [union of witnesses
  and references](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Transaction.lagda.md#L296-L303) whose native hash is
  needed. References can come from ordinary inputs or reference inputs.
* `Coverage` requires exactly the needed hashes minus the reference hashes
  as witness hashes. All three hash sets include both phases. Project
  needed hashes from the script credentials of [credsNeeded](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Validation.lagda.md#L71-L79).

For example, if hash 1 is needed and the only script is a failing native
reference with hash 1, coverage passes and validity fails. With no scripts
at all, validity passes and coverage fails. A passing reference suffices
for both checks, but adding a witness with the same hash breaks coverage.
An unneeded failing reference alone is harmless when nothing is needed.

`checkScripts c need refs supplied scripts` assumes lists preserve these
memberships, including every native script paired with its own native hash.
Natural labels must preserve and reflect hash equality. Duplicate labels
do not select a single script. Supply the hashes of verification keys in
the witness map and both optional transaction bounds unchanged in `c`.
Interpret [validP1Script](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Base.lagda.md#L30-L35) as timelock
satisfaction under this projection. The ledger parameter is abstract.
The check neither derives these inputs nor verifies signatures or phase two.

With no reference scripts and only native witnesses, assume the
[tagged script hash](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Script/Base.lagda.md#L73-L90) agrees with the
native hash on these witnesses. Agda's `Witnesses.NativeOnly.specialize`
proves the resulting pair of requirements. Every needed hash occurs, and
every witness is needed and valid. Lean's `authorize_specialization`
instantiates `checkScripts` with no references, the first components of
the witness list as supplied hashes and the entire list as native scripts.
`authorize_iff` characterizes this case by `Policies`.

## Stake accounts

For one credential, read the effective state just before its certificate.
A missing rewards entry represents an absent account. For an existing account
the rewards and credential deposit maps must describe the same account.
We assume an absent credential has no deposit entry or stale delegations.
Agda checks the post-state of the maps. Lean keeps the deposit, rewards
and optional special DRep vote. Pool bindings, credential identifiers and pointers are projected out.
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

**Special votes depend on the pre-state.** For either Abstain or NoConfidence,
use a present vote target and an absent pool target. Both votes are allowed
even with no registered DReps. The Agda certificate carries a single coin
amount. For a registered credential it must be zero. This projects to
`delegate`, which takes no amount and replaces the vote while keeping the
recorded deposit and rewards, including positive rewards. For a fresh
credential the amount must equal the price. This projects to `joinVote`,
which records that price and starts rewards at zero. Both keep pool bindings.
The [singleton deposit update](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L356-L363)
adds the certificate amount at the credential key. Agda proves the resulting
entry in `Stake.deposit-written`, including insertion at price zero.

At price zero the same Agda amount admits both pre-states. An absent account
still rejects `delegate` and an existing account with zero rewards still
rejects `joinVote 0`. At price 2 a fresh account rejects `joinVote 0`.
An old credential DRep vote can be forgotten in the projection because the
new vote overwrites it.

These results concern one certificate at a time. They exclude transaction
sequencing, error priority, witnesses and rollback.

## Collateral minimum

For any natural fee and percentage, `minimumCharge` computes
`(fee * percent + 99) / 100` using natural division. At 150%, a fee of 2
requires 3 lovelace and a fee of 3 requires 5. A zero fee or percentage
gives zero. Lean proves that every charge at or above the minimum satisfies
the inequality and every smaller charge fails. The tight bound is
`fee * percent ≤ minimumCharge fee percent * 100 < fee * percent + 100`.

Agda takes the [net charge](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L194-L211)
from the transaction body and UTxO. It keeps the key-address, balance,
total-collateral and nonempty-input conditions alongside the inequality.
The Lean arithmetic result alone establishes none of these conditions.

### Net charge and optional declaration

For every transaction body and UTxO, take the coin balance of the UTxO
restricted to the collateral input keys. The [return](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L175-L211)
is either an empty map or one output at the transaction ID and the index
immediately after the ordinary outputs. Agda proves the corresponding
coin amounts are zero and the output's coin value. The charge is the input
coin minus the returned coin, with natural subtraction truncated at zero.

Full balance requires equality of the input **value** and the returned
**value** plus the injected coin charge. Agda derives coin conservation
from that equation and retains the full equation in both directions.
Lean's `validCharge` checks the coin projection only. For example, an
input of 7 and return of 8 give a truncated difference of zero but fail
coin conservation. Equal coin balances alone cannot establish that every
native token was returned.

The [optional declaration](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Prelude.lagda.md#L95-L99)
may be absent. When present it must equal the charge. With input 7 and
return 2, omission and an explicit 5 both pass this test. An explicit zero
fails. Returning all 7 makes an explicit zero valid. These statements
concern the balance and declaration premises. Input availability, the
other collateral checks and transaction acceptance remain separate.

## Fee and conditional collateral

`NodeSpec.Fees.check ops resolved minimum` decides [two UTXO premises](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L582-L587).
Supply the result of `minfee pp utxo tx`. Equality passes. The fee check
always applies. Collateral is required here precisely when the
[redeemer map](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Transaction.lagda.md#L220-L225)
has an entry. An encoded empty map and an omitted field that decodes to an
empty map both give count zero. The proof starts after decoding.

For the projection, supply the paid fee, percentage, number of redeemer
entries, number of collateral input keys and optional declared total.
Zero counts must correspond exactly to the empty sets in the Agda premises.
Give one key-lock result per output in the range of the restricted UTxO.
Use the full input and return balances described above, together with the
value model's coin projection, injection, addition and equality. Lean
computes the net charge and checks full value equality, the rounded
minimum, coin conservation and the declaration. The caller must resolve
these data consistently with the ledger.

For example, with fee and minimum both 3, 150% collateral and one redeemer,
an input of 7 and return of 2 meet the threshold exactly. Losing a token
in the return fails the full balance check even if the coin amounts match.
With no redeemers these two premises check only the fee.

Agda extracts the pair from `UTXO-inductive` and reconstructs the transition
given the checked pair, all remaining generated premises and the same
UTXOS step. The pair alone says nothing about input availability, the
maximum number of collateral inputs, script evaluation or validity of the
whole transaction.

### When the minimum is linear

For arbitrary natural coefficients `a` and `b` and transaction size `bytes`,
`linearMinimum a b bytes` computes `a * bytes + b`. With coefficients 2
and 5 and size 3, 11 passes and 10 fails. At size zero the minimum is 5.

Agda derives this specialization of `minfee` and the conditional collateral
premise under three conditions.

1. The redeemer map is empty. Agda proves the sum of execution units is
   equivalent to the identity of their commutative monoid.
2. At the selected prices, [the abstract execution fee](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Abstract.lagda.md#L45-L51)
   is zero on every unit value equivalent to that identity. The interface
   permits a constant fee of 1, so emptiness alone cannot establish this.
3. Either the reference script size is zero or the reference base price
   per byte is zero. In the latter case Agda proves zero cost for all sizes
   by induction on the [pricing tiers](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Fees.lagda.md#L65-L91).
   A safe reflection macro names the local recursive function. `tier-start`
   checks its connection to the public function by definitional equality.

Lean checks the empty-redeemer decision with this supplied linear minimum.
The coefficients, transaction size and cost assumptions must come from the
same ledger context. This result does not compute general script pricing.

## Minimum output coin

For every transaction the ledger [indexes](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L169-L170)
the [ordinary outputs followed by any collateral return](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Utxo.lagda.md#L230-L237).
For each index, supply the result of [serSizeTxOut tx ix](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/Abstract.lagda.md#L49)
as `bytes` and the protocol parameter `coinsPerUTxOByte` as `price`.
This function of transaction and index is abstract. The proof assumes no
particular serialization, framing or encoding of the coin amount.
If changing an amount changes the size, recompute the minimum for that size.
The separate maximum value size check uses the token algebra's `size`.

The [Agda test](agda/MinCoinGuard.agda) and its [Lean rendering](checks/mincoin.py)
apply a supplied predicate to the calculated amount. `OutputMinimum.decompose`
extracts the test at every index from UTXO. Its converse also requires
the other premises and the UTXOS step. `Enough` compares the injected
amount with the complete value using the [token algebra](https://github.com/IntersectMBO/formal-ledger-specifications/blob/15b60af624de190ad6c27841377a31dd227d0ec6/src/Ledger/Conway/Specification/TokenAlgebra/Base.lagda.md#L57-L71).
For the executable `NodeSpec.MinCoin.check bytes price coin`, require
that for this value and every natural amount `n`, the injected `n` is
below or equal to the value exactly when `n ≤ coin`. The abstract algebra
does not impose this order law. `coin_iff` and `OutputMinimum.coin-test`
take it explicitly.

For all natural sizes and prices, `minimum` is monotone in each argument.
Equality passes, one coin less fails at positive price, and price zero
permits zero coin. At 10 bytes and price 2, the minimum is 340. At 11
bytes the same 340 fails. These bounds concern the supplied size alone.

### Checking the value size as well

`NodeSpec.Outputs.checkAll price maxValSize ordinary collateralReturn`
checks every ordinary output followed by the optional collateral return.
For each occurrence provide `Output` fields in this order.

* `bytes` is the serialized output size at that index, excluding overhead.
* `valueSize` is the token algebra's size of that output's value.
* `coin` is its coin amount under the order law above.

Keep both size measures independent. With price 2 and limit 3, the output
`⟨10,3,340⟩` meets both bounds at equality. Changing only 3 to 4 breaks
the size bound. Changing only 10 to 11 breaks the minimum. An empty list
passes when the return is absent. A failing return alone causes rejection.

The ledger checks the minimum on indexed entries and value size on plain
outputs. `Outputs.unindex` proves that erasing indices restores the full
list, including repeats. `forget` and `locate` transport membership both
ways. The [paired test](agda/OutputGuard.agda) and its [renderer](checks/outputs.py)
therefore keep both checks on the same output. Agda still requires every
other UTXO premise and the UTXOS step for reconstruction.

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
Each change runs in a separate directory. On multi-core Nix builds the
checker runs up to two controls at once. Set `NIX_BUILD_CORES=1` when
running the development script to use one Agda process at a time.
Use `nix develop` for Lean 4.35.0 and `bash checks/check.sh` while editing.

Import `CardanoDepositUpdate`, `CardanoAccounting`, `CardanoConservation`, `CardanoSequence`, `CardanoDeposits`, `CardanoFunding`, `CardanoAligned`, `CardanoResolution`, `CardanoTransition`, `CardanoMap`, `CardanoScripts`, `CardanoValue`, `CardanoAddresses`, `CardanoUTXO`, `CardanoResources`, `CardanoInputs`, `CardanoTreasury`, `CardanoPreflight`,
`CardanoOutputs`, `CardanoMinCoin`, `CardanoInterval`, `CardanoTimelock`,
`CardanoWitnesses`, `CardanoStake`, `CardanoCollateral`, `CardanoFees` or
`Correspondence` from the `cardanoLean` Lake package. Decoding, pool and
credential DRep delegation, whole transaction acceptance and node
equivalence are outside the proved scope.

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
