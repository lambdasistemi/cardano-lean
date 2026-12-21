import CardanoMap
import CardanoValue

namespace NodeSpec.Transition

abbrev State (O D : Type) := Scripts.State (Map.Lookup Nat O) D

structure Projection (V O D : Type) where
  resolved : UTXO.Resolved V
  ordinary : List Addresses.Address
  collateralReturn : Option Addresses.Address
  withdrawals : List Nat
  flows : Value.Flows V
  outs : Map.Lookup Nat O
  collateralOuts : Map.Lookup Nat O
  updated : D
  evaluated : Bool
  declared : Bool
  certOK : Bool

variable {V O D : Type}

def changes (ops : Fees.Operations V) (p : Projection V O D) : Map.Changes Nat O D :=
  ⟨p.resolved.spending.contains, p.resolved.collateral.contains, p.outs, p.collateralOuts,
    p.updated, p.resolved.fee, Fees.charge ops p.resolved.feeInputs, p.flows.donation⟩

variable [DecidableEq V]

def step (ops : Fees.Operations V) (pre : State O D) (p : Projection V O D) :
    Option (State O D) :=
  if Value.all ops p.resolved p.ordinary p.collateralReturn p.withdrawals p.flows then
    Map.step pre (changes ops p) p.evaluated p.declared p.certOK
  else none

theorem step_iff (ops : Fees.Operations V) (pre : State O D)
    (p : Projection V O D) (post : State O D) :
    step ops pre p = some post ↔
      (UTXO.Conditions ops p.resolved ∧
       Addresses.Conditions p.resolved.expected p.ordinary p.collateralReturn p.withdrawals ∧
       Value.consumed ops p.flows = Value.produced ops p.resolved.fee p.flows ∧
       ops.coin p.flows.mint = 0) ∧
      Map.step pre (changes ops p) p.evaluated p.declared p.certOK = some post := by
  rw [← Value.all_iff]
  unfold step
  split <;> simp_all

theorem deterministic {ops : Fees.Operations V} {pre : State O D}
    {p : Projection V O D} {a b : State O D}
    (ha : step ops pre p = some a) (hb : step ops pre p = some b) : a = b :=
  Map.deterministic ((step_iff ..).mp ha).2 ((step_iff ..).mp hb).2

end NodeSpec.Transition
