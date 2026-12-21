namespace NodeSpec.Collateral

/-- Least charge covering the given percentage of the fee in whole lovelace. -/
def minimumCharge (fee percent : Nat) : Nat :=
  (fee * percent + 99) / 100

theorem minimum_iff (fee percent charge : Nat) :
    minimumCharge fee percent ≤ charge ↔ fee * percent ≤ charge * 100 := by
  unfold minimumCharge
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by decide), Nat.succ_mul]
  exact Nat.lt_succ_iff.trans (Nat.add_le_add_iff_right (n := 99))

theorem minimum_tight (fee percent : Nat) :
    fee * percent ≤ minimumCharge fee percent * 100 ∧
      minimumCharge fee percent * 100 < fee * percent + 100 := by
  refine ⟨(minimum_iff fee percent _).mp (Nat.le_refl _), ?_⟩
  cases h : minimumCharge fee percent with
  | zero => simp
  | succ n =>
    rw [Nat.succ_mul, Nat.add_lt_add_iff_right]
    apply Nat.lt_of_not_ge
    intro bound
    have le := (minimum_iff fee percent n).mpr bound
    rw [h] at le
    exact Nat.not_succ_le_self n le

def netCharge (inputs : Nat) (returned : Option Nat) : Nat :=
  inputs - returned.getD 0

def validCharge (inputs : Nat) (returned declared : Option Nat) (charge : Nat) : Prop :=
  returned.getD 0 ≤ inputs ∧ charge = netCharge inputs returned ∧
    ∀ d, declared = some d → d = charge

theorem charge_iff (inputs : Nat) (returned declared : Option Nat) (charge : Nat) :
    validCharge inputs returned declared charge ↔
      inputs = returned.getD 0 + charge ∧ (declared = none ∨ declared = some charge) := by
  unfold validCharge netCharge
  have arithmetic : returned.getD 0 ≤ inputs ∧ charge = inputs - returned.getD 0 ↔
      inputs = returned.getD 0 + charge := by
    constructor
    · rintro ⟨le, rfl⟩
      exact (Nat.add_sub_of_le le).symm
    · intro h
      rw [h]
      exact ⟨Nat.le_add_right _ _, (Nat.add_sub_cancel_left _ _).symm⟩
  rw [← arithmetic, and_assoc]
  cases declared <;> simp

end NodeSpec.Collateral
