import Std

namespace NodeSpec.Treasury

def check (localAmount : Nat) (declared : Option Nat) : Bool :=
  declared.all (· == localAmount)

theorem check_iff (localAmount : Nat) (declared : Option Nat) :
    check localAmount declared = true ↔ declared = none ∨ declared = some localAmount := by
  cases declared <;> simp [check]

theorem omitted (localAmount : Nat) : check localAmount none = true := rfl

theorem zero_iff (localAmount : Nat) :
    check localAmount (some 0) = true ↔ localAmount = 0 := by
  simp [check_iff]
  exact eq_comm

end NodeSpec.Treasury
