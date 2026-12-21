import Std

namespace NodeSpec.Resources

/-- Total execution memory and steps, in that order. -/
abbrev ExUnits := Nat × Nat

def refOK (bytes maxBytes : Nat) : Bool := decide (bytes ≤ maxBytes)

def unitsOK (used limit : ExUnits) : Bool :=
  decide (used.1 ≤ limit.1) && decide (used.2 ≤ limit.2)

def check (bytes maxBytes : Nat) (used limit : ExUnits) : Bool :=
  refOK bytes maxBytes && unitsOK used limit

theorem refOK_iff (bytes maxBytes : Nat) :
    refOK bytes maxBytes = true ↔ bytes ≤ maxBytes := by
  simp only [refOK, decide_eq_true_eq]

theorem unitsOK_iff (used limit : ExUnits) :
    unitsOK used limit = true ↔ used.1 ≤ limit.1 ∧ used.2 ≤ limit.2 := by
  simp only [unitsOK, Bool.and_eq_true, decide_eq_true_eq]

theorem check_iff (bytes maxBytes : Nat) (used limit : ExUnits) :
    check bytes maxBytes used limit = true ↔
      bytes ≤ maxBytes ∧ used.1 ≤ limit.1 ∧ used.2 ≤ limit.2 := by
  simp only [check, Bool.and_eq_true, refOK_iff, unitsOK_iff]

theorem at_limit (bytes : Nat) (used : ExUnits) :
    check bytes bytes used used = true :=
  (check_iff ..).mpr ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem relax {bytes maxBytes maxBytes' : Nat} {used limit limit' : ExUnits}
    (pass : check bytes maxBytes used limit = true)
    (refs : maxBytes ≤ maxBytes') (mem : limit.1 ≤ limit'.1) (steps : limit.2 ≤ limit'.2) :
    check bytes maxBytes' used limit' = true := by
  obtain ⟨r,m,s⟩ := (check_iff ..).mp pass
  exact (check_iff ..).mpr ⟨Nat.le_trans r refs, Nat.le_trans m mem, Nat.le_trans s steps⟩

end NodeSpec.Resources
