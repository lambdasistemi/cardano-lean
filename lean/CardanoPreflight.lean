import CardanoInterval

namespace NodeSpec.Preflight

def sizeOK (txsize maxTxSize : Nat) : Bool := decide (txsize ≤ maxTxSize)

def networkOK (expected : Nat) (declared : Option Nat) : Bool :=
  declared.all (· == expected)

def check (slot : Nat) (lo hi : Option Nat) (txsize maxTxSize expected : Nat)
    (declared : Option Nat) : Bool :=
  Payment.validAt slot lo hi && sizeOK txsize maxTxSize && networkOK expected declared

theorem sizeOK_iff (txsize maxTxSize : Nat) :
    sizeOK txsize maxTxSize = true ↔ txsize ≤ maxTxSize := by
  simp only [sizeOK, decide_eq_true_eq]

theorem networkOK_iff (expected : Nat) (declared : Option Nat) :
    networkOK expected declared = true ↔ declared = none ∨ declared = some expected := by
  cases declared <;> simp [networkOK]

theorem check_iff (slot : Nat) (lo hi : Option Nat) (txsize maxTxSize expected : Nat)
    (declared : Option Nat) :
    check slot lo hi txsize maxTxSize expected declared = true ↔
      Payment.InInterval slot lo hi ∧ txsize ≤ maxTxSize ∧
        (declared = none ∨ declared = some expected) := by
  simp only [check, Bool.and_eq_true, Payment.interval_iff, sizeOK_iff, networkOK_iff, and_assoc]

end NodeSpec.Preflight
