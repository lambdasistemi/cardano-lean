import CardanoDepositTotal
import CardanoBatch
import DepositGuard
import CapitalGuard
import CardanoDeposits
import CardanoSequence
import CardanoConservation
import CardanoAccounting
import CardanoDepositUpdate
import CardanoFunding
import FundingGuard
import CardanoAligned
import GeneratedGuard
import CardanoResolution
import CardanoTransition
import CardanoMap
import MapGuard
import CardanoScripts
import ScriptsGuard
import CardanoValue
import ValueGuard
import CardanoAddresses
import AddressGuard
import CardanoUTXO
import CombinedGuard
import CardanoResources
import ResourceGuard
import CardanoInputs
import InputsGuard
import CardanoTreasury
import TreasuryGuard
import CardanoPreflight
import PreflightGuard
import CardanoOutputs
import OutputGuard
import CardanoMinCoin
import MinCoinGuard
import CardanoWitnesses
import WitnessGuard
import Native
import CardanoFees
import FeeGuard
import CardanoCollateral
import Collateral
import CardanoStake
import StakeGuards
import Bounds
import CardanoInterval
import CardanoTimelock

namespace Conway

open NodeSpec.Payment NodeSpec.Timelock

theorem interval (s : Nat) (lo hi : Option Nat) :
    InInterval s lo hi ↔ Bounds.interval s lo hi := by
  rw [← interval_iff]
  cases lo <;> cases hi <;> simp [validAt, Bounds.interval]

theorem start (c : Context) (n : Nat) :
    Valid c (.start n) ↔ Bounds.start n c.lower c.upper := by
  refine start_iff.trans ⟨?_, ?_⟩
  · rintro ⟨x, bound, ok⟩
    rw [bound]
    exact ok
  · cases h : c.lower with
    | none => exact fun impossible => False.elim impossible
    | some x => exact fun ok => ⟨x, rfl, ok⟩

theorem expire (c : Context) (n : Nat) :
    Valid c (.expire n) ↔ Bounds.expire n c.lower c.upper := by
  refine expire_iff.trans ⟨?_, ?_⟩
  · rintro ⟨x, bound, ok⟩
    rw [bound]
    exact ok
  · cases h : c.upper with
    | none => exact fun impossible => False.elim impossible
    | some x => exact fun ok => ⟨x, rfl, ok⟩

open NodeSpec.Stake

-- Agda has one untagged amount. Explicit registration only takes the exact price.
theorem registration (p d : Nat) (a : Option Account) :
    StakeGuards.registration (a = none) p d ↔
      edit p a (.register d) = some (some ⟨p, 0, none⟩) ∨ (a = none ∧ d = 0) := by
  rw [register_iff]
  simp [StakeGuards.registration, and_or_left]

-- Haskell erases a missing deposit to zero. A legacy registration pays p.
theorem registration_image (p d : Nat) (a : Option Account) :
    StakeGuards.registration (a = none) p d ↔
      ∃ offer : Option Nat, offer.getD 0 = d ∧
        edit p a (.register (offer.getD p)) = some (some ⟨p, 0, none⟩) := by
  rw [registration]
  constructor
  · rintro (ok | ⟨fresh, rfl⟩)
    · exact ⟨some d, rfl, ok⟩
    · exact ⟨none, rfl, register_iff.mpr ⟨fresh, rfl, rfl⟩⟩
  · rintro ⟨_ | n, rfl, ok⟩
    · exact .inr ⟨(register_iff.mp ok).1, rfl⟩
    · exact .inl ok

-- Exact criterion for dropping the extra zero alternative at a given input.
theorem explicit_agreement (p d : Nat) (a : Option Account) :
    (StakeGuards.registration (a = none) p d ↔
      edit p a (.register d) = some (some ⟨p, 0, none⟩)) ↔
      (a = none → d = 0 → p = 0) := by
  rw [registration, register_iff]
  simp only [and_true]
  constructor
  · intro h fresh zero
    exact (h.mp (.inr ⟨fresh, zero⟩)).2.symm.trans zero
  · intro h
    exact ⟨fun | .inl ok => ok
               | .inr ⟨fresh, zero⟩ => ⟨fresh, zero.trans (h fresh zero).symm⟩, Or.inl⟩

-- The two Agda maps refer to one and the same effective account.
theorem retirement (p d : Nat) (a : Option Account) :
    StakeGuards.retirement (∃ x, a = some x ∧ x.rewards = 0)
      (∃ x, a = some x ∧ d = x.deposit) ↔ edit p a (.retire d) = some none := by
  rw [retire_iff]
  cases a <;> simp [StakeGuards.retirement]

-- A single untagged DELEG amount represents two actions. The pre-state
-- distinguishes them even when the protocol price is zero.
theorem delegation (p d : Nat) (a : Option Account) (v : Vote) :
    StakeGuards.delegation (a = none) (∃ old, a = some old) p d ↔
      (d = 0 ∧ edit p a (.delegate v) =
        some (a.map fun old => {old with vote := some v})) ∨
      edit p a (.joinVote d v) = some (some ⟨p, 0, some v⟩) := by
  rw [delegate_iff, join_vote_iff]
  cases a <;> simp [StakeGuards.delegation]

theorem collateral (fee percent charge : Nat) :
    NodeSpec.Collateral.minimumCharge fee percent ≤ charge ↔
      collateralBound fee percent charge := by
  simp [NodeSpec.Collateral.minimum_iff, collateralBound]

theorem settlement (inputs : Nat) (returned declared : Option Nat) (charge : Nat) :
    NodeSpec.Collateral.validCharge inputs returned declared charge ↔
      settlementGuard inputs (returned.getD 0) charge declared := by
  simp [NodeSpec.Collateral.charge_iff, settlementGuard]

open NodeSpec.Fees

theorem fees {V : Type} [DecidableEq V] (ops : Operations V) (r : Resolved V) (minimum : Nat) :
    check ops r minimum = true ↔
      feeGuard minimum r.fee (r.redeemerCount ≠ 0) (r.collateralCount ≠ 0)
        (∀ k ∈ r.keyLocks, k = true) (balanced ops r)
        (collateralBound r.fee r.percent (charge ops r))
        (settlementGuard (ops.coin r.inputs) (ops.coin r.outputs) (charge ops r) r.declared) := by
  simp only [check_iff, conditions, feeGuard, collateral, settlement, Option.getD_some]

theorem linearFee {V : Type} [DecidableEq V] (ops : Operations V) (r : Resolved V)
    (slope fixed bytes : Nat) (empty : r.redeemerCount = 0) :
    check ops r (linearMinimum slope fixed bytes) = true ↔
      linearGuard slope fixed bytes r.fee := by
  simp only [linear_iff ops r slope fixed bytes empty, linearGuard]

theorem native (c : Context) (t : Script) :
    Valid c t ↔ nativeEval c t = true := by
  have same : eval c t = nativeEval c t := by
    induction t using Script.rec
        (motive_2 := fun xs => xs.map (eval c) = xs.map (nativeEval c)) with
    | sig | start | expire => simp only [eval, nativeEval]
    | every _ ih | one _ ih | threshold _ _ ih => simp only [eval, nativeEval, ih]
    | nil => rfl
    | cons _ _ ih rest => simp only [List.map_cons, ih, rest]
  rw [← same, eval_iff]

theorem witnesses (c : Context) (need refs supplied : List Nat) (scripts : Witnesses) :
    checkScripts c need refs supplied scripts = true ↔
      witnessGuard (· ∈ need) (· ∈ refs) (· ∈ supplied) (· ∈ scripts) Prod.fst
        (fun w => Valid c w.2) := by
  simp only [checkScripts_iff, NativeValid, Coverage, witnessGuard]

theorem minCoin {V : Type} (inject : Nat → V) (le : V → V → Prop)
    (bytes price : Nat) (value : V) :
    NodeSpec.MinCoin.Enough inject le bytes price value ↔
      outputGuard bytes price (fun n => le (inject n) value) := by
  simp only [NodeSpec.MinCoin.Enough, NodeSpec.MinCoin.minimum, outputGuard]

theorem outputSize {V : Type} (inject : Nat → V) (le : V → V → Prop)
    (price limit : Nat) (o : NodeSpec.Outputs.Output) (v : V)
    (order : ∀ n, le (inject n) v ↔ n ≤ o.coin) :
    NodeSpec.Outputs.check price limit o = true ↔
      outputSizeGuard (outputGuard o.bytes price (fun n => le (inject n) v)) o.valueSize limit := by
  simp only [NodeSpec.Outputs.check, Bool.and_eq_true, decide_eq_true_eq,
    ← NodeSpec.MinCoin.coin_iff inject le o.bytes price o.coin v order,
    minCoin, outputSizeGuard]

theorem preflight (slot : Nat) (lo hi : Option Nat) (txsize maxTxSize expected : Nat)
    (declared : Option Nat) :
    NodeSpec.Preflight.check slot lo hi txsize maxTxSize expected declared = true ↔
      preflightGuard (Bounds.interval slot lo hi) txsize maxTxSize
        (declared = none) (declared = some expected) := by
  simp only [NodeSpec.Preflight.check_iff, interval, preflightGuard]

theorem treasury (localAmount : Nat) (declared : Option Nat) :
    NodeSpec.Treasury.check localAmount declared = true ↔ treasuryGuard localAmount declared := by
  simp only [NodeSpec.Treasury.check_iff, treasuryGuard]

theorem inputs (spending references collateral resolved : List Nat) (maxCollateral : Nat) :
    NodeSpec.Inputs.check spending references collateral resolved maxCollateral = true ↔
      inputsGuard (∃ k, k ∈ spending) (∀ k ∈ spending, k ∈ resolved)
        (∀ k ∈ references, k ∈ resolved) (∀ k ∈ collateral, k ∈ resolved)
        (NodeSpec.Inputs.distinctCount collateral) maxCollateral := by
  simp only [NodeSpec.Inputs.check_iff, inputsGuard, List.mem_append, or_imp, forall_and]
  have present : spending ≠ [] ↔ ∃ k, k ∈ spending := by cases spending <;> simp
  simp only [present, and_assoc]

theorem resources (bytes cap : Nat) (used limit : NodeSpec.Resources.ExUnits) :
    NodeSpec.Resources.check bytes cap used limit = true ↔
      resourceGuard bytes cap used.1 used.2 limit.1 limit.2 := by
  simp only [NodeSpec.Resources.check_iff, resourceGuard]

theorem combined {V : Type} [DecidableEq V] (ops : Operations V) (r : NodeSpec.UTXO.Resolved V) :
    NodeSpec.UTXO.check ops r = true ↔
      combinedGuard
        (inputsGuard (∃ k, k ∈ r.spending) (∀ k ∈ r.spending, k ∈ r.resolved)
          (∀ k ∈ r.references, k ∈ r.resolved) (∀ k ∈ r.collateral, k ∈ r.resolved)
          (NodeSpec.Inputs.distinctCount r.collateral) r.maxCollateral)
        (feeGuard r.minimumFee r.fee (r.redeemerCount ≠ 0)
          (NodeSpec.Inputs.distinctCount r.collateral ≠ 0) (∀ k ∈ r.keyLocks, k = true)
          (balanced ops r.feeInputs)
          (collateralBound r.fee r.percent (charge ops r.feeInputs))
          (settlementGuard (ops.coin r.inputs) (ops.coin r.outputs)
            (charge ops r.feeInputs) r.declared))
        (preflightGuard (Bounds.interval r.slot r.lo r.hi) r.txsize r.maxTxSize
          (r.network = none) (r.network = some r.expected))
        (treasuryGuard r.localAmount r.treasury)
        (resourceGuard r.bytes r.maxBytes r.used.1 r.used.2 r.limit.1 r.limit.2)
        (∀ o ∈ r.ordinary ++ r.collateralReturn.toList,
          outputSizeGuard (outputGuard o.bytes r.price (fun n => n ≤ o.coin))
            o.valueSize r.maxValSize) := by
  have one (o : NodeSpec.Outputs.Output) :=
    outputSize id (fun a b : Nat => a ≤ b) r.price r.maxValSize o o.coin (fun _ => Iff.rfl)
  simp only [NodeSpec.UTXO.check, Bool.and_eq_true, combinedGuard, inputs, fees, preflight,
    treasury, resources, NodeSpec.Outputs.checkAll, List.all_eq_true, one, id_eq, and_assoc,
    NodeSpec.UTXO.Resolved.feeInputs]

theorem addresses (expected : Nat) (ordinary : List NodeSpec.Addresses.Address)
    (collateralReturn : Option NodeSpec.Addresses.Address) (withdrawals : List Nat) :
    NodeSpec.Addresses.check expected ordinary collateralReturn withdrawals = true ↔
      addressGuard (· ∈ ordinary ++ collateralReturn.toList) (fun a => a.network = expected)
        NodeSpec.Addresses.Address.bootstrapAttrs (∀ n ∈ withdrawals, n = expected) := by
  simp only [NodeSpec.Addresses.check_iff, NodeSpec.Addresses.Conditions, addressGuard]

theorem value {V : Type} [DecidableEq V] (ops : NodeSpec.Fees.Operations V) (fee : Nat)
    (f : NodeSpec.Value.Flows V) :
    NodeSpec.Value.check ops fee f = true ↔
      valueGuard ops.add ops.inject ops.coin f.spent f.mint f.paid f.withdrawals fee
        f.donation f.depositsBefore f.depositsAfter := by
  simp only [NodeSpec.Value.check_iff, NodeSpec.Value.consumed, NodeSpec.Value.produced, valueGuard]

open NodeSpec.Scripts in
theorem scripts {U D : Type} (pre : State U D) (e : Effects U D)
    (evaluated declared certOK : Bool) (post : State U D) :
    step pre e evaluated declared certOK = some post ↔
      scriptsGuard evaluated declared (certOK = true) (ordinary pre e) (NodeSpec.Scripts.collateral pre e) post := by
  simp only [step_iff, scriptsGuard]

theorem entry {K O : Type} (old : NodeSpec.Map.Lookup K O) (spent : K → Bool)
    (generated : NodeSpec.Map.Lookup K O) (k : K) (o : O) :
    NodeSpec.Map.update old spent generated k = some o ↔
      entryGuard (spent k = false) (old k = some o) (old k ≠ none) (generated k = some o) := by
  simp only [NodeSpec.Map.entry_iff, entryGuard]

theorem generated {V O : Type} (key : Nat → Nat) (inj : Function.Injective key)
    (xs : List (NodeSpec.Aligned.Output V O)) (k : Nat) (o : O) :
    NodeSpec.Aligned.generated key xs k = some o ↔
      generatedGuard key k (fun i => ∃ x, xs[i]? = some x ∧ x.raw = o) := by
  have indexed : NodeSpec.Aligned.generated key xs k = some o ↔
      ∃ i, k = key i ∧ ∃ x, xs[i]? = some x ∧ x.raw = o := by
    rw [NodeSpec.Aligned.generated_iff key inj]
    constructor
    · rintro ⟨i, x, atIndex, label, raw⟩
      exact ⟨i, label.symm, x, atIndex, raw⟩
    · rintro ⟨i, label, x, atIndex, raw⟩
      exact ⟨i, x, atIndex, label.symm, raw⟩
  simp only [indexed, generatedGuard]

theorem funding {O : Type} (old : NodeSpec.Map.Lookup Nat O) (keys : List Nat) (k : Nat) (o : O) :
    (k, o) ∈ NodeSpec.Funding.entries old keys ↔ fundingGuard (k ∈ keys) (old k = some o) := by
  simp only [NodeSpec.Funding.entries_iff, fundingGuard]

theorem capital {V O D : Type} (ops : NodeSpec.Fees.Operations V) (value : O → V)
    (total : D → Nat) (keys : List Nat) (s : NodeSpec.Transition.State O D) (amount : Nat) :
    NodeSpec.Conservation.capital ops value total keys s = amount ↔
      capitalGuard (NodeSpec.Conservation.coins ops value s.utxo keys)
        s.fees (total s.deposits) s.donations amount := by
  simp only [NodeSpec.Conservation.capital, capitalGuard]

theorem deposit (e : NodeSpec.DepositUpdate.Edit) (prior result : Option Nat) :
    NodeSpec.DepositUpdate.applyEdit e prior = result ↔ depositGuard e prior result := by
  cases e <;> cases prior <;>
    simp [NodeSpec.DepositUpdate.applyEdit, depositGuard, depositEdit]

end Conway
