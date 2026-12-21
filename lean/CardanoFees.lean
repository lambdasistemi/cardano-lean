import CardanoCollateral

namespace NodeSpec.Fees

/-- Operations of the value model used to resolve the two balances. -/
structure Operations (V : Type) where
  coin : V → Nat
  inject : Nat → V
  add : V → V → V

/-- Counts refer to entries, not field presence. The return balance comes
from the empty or singleton collateral output map. -/
structure Resolved (V : Type) where
  fee : Nat
  percent : Nat
  redeemerCount : Nat
  collateralCount : Nat
  keyLocks : List Bool
  inputs : V
  outputs : V
  declared : Option Nat

variable {V : Type} (ops : Operations V) (r : Resolved V)

def charge : Nat := ops.coin r.inputs - ops.coin r.outputs

def balanced : Prop :=
  r.inputs = ops.add r.outputs (ops.inject (charge ops r))

def conditions (minimum : Nat) : Prop :=
  minimum ≤ r.fee ∧ (r.redeemerCount ≠ 0 →
    r.collateralCount ≠ 0 ∧
    (∀ k ∈ r.keyLocks, k = true) ∧
    balanced ops r ∧
    NodeSpec.Collateral.minimumCharge r.fee r.percent ≤ charge ops r ∧
    NodeSpec.Collateral.validCharge (ops.coin r.inputs) (some (ops.coin r.outputs))
      r.declared (charge ops r))

variable [DecidableEq V]

def check (minimum : Nat) : Bool :=
  decide (minimum ≤ r.fee) &&
    (r.redeemerCount == 0 ||
      (r.collateralCount != 0 &&
       r.keyLocks.all id &&
       decide (r.inputs = ops.add r.outputs (ops.inject (charge ops r))) &&
       decide (NodeSpec.Collateral.minimumCharge r.fee r.percent ≤ charge ops r) &&
       decide (ops.coin r.outputs ≤ ops.coin r.inputs) &&
       r.declared.all (· == charge ops r)))

theorem check_iff (minimum : Nat) :
    check ops r minimum = true ↔ conditions ops r minimum := by
  unfold check
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  simp only [beq_iff_eq, bne_iff_ne, List.all_eq_true, id_eq, and_assoc,
    conditions, balanced, NodeSpec.Collateral.validCharge, NodeSpec.Collateral.netCharge]
  apply and_congr_right
  intro _
  by_cases h : r.redeemerCount = 0
  · exact ⟨fun _ ne => False.elim (ne h), fun _ => Or.inl h⟩
  rw [or_iff_right h, imp_iff_right h]
  have declared : (r.declared.all (· == charge ops r)) = true ↔
      ∀ d, r.declared = some d → d = charge ops r := by
    cases r.declared <;> simp [Option.all]
  rw [declared]
  simp only [charge, Option.getD_some, true_and]

theorem empty_iff (minimum : Nat) (empty : r.redeemerCount = 0) :
    check ops r minimum = true ↔ minimum ≤ r.fee := by
  rw [check_iff]
  exact ⟨And.left, fun fee => ⟨fee, fun h => False.elim (h empty)⟩⟩

theorem nonempty_iff (minimum : Nat) (active : r.redeemerCount ≠ 0) :
    check ops r minimum = true ↔
      minimum ≤ r.fee ∧ r.collateralCount ≠ 0 ∧ (∀ k ∈ r.keyLocks, k = true) ∧
      balanced ops r ∧ r.fee * r.percent ≤ charge ops r * 100 ∧
      ops.coin r.inputs = ops.coin r.outputs + charge ops r ∧
      (r.declared = none ∨ r.declared = some (charge ops r)) := by
  simp only [check_iff, conditions, imp_iff_right active, NodeSpec.Collateral.minimum_iff,
    NodeSpec.Collateral.charge_iff, Option.getD_some]

def linearMinimum (slope fixed bytes : Nat) := slope * bytes + fixed

theorem linear_iff (slope fixed bytes : Nat) (empty : r.redeemerCount = 0) :
    check ops r (linearMinimum slope fixed bytes) = true ↔
      slope * bytes + fixed ≤ r.fee :=
  empty_iff ops r _ empty

end NodeSpec.Fees
