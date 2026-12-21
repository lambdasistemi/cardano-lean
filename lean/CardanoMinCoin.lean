import Std

namespace NodeSpec.MinCoin

/-- Serialized output bytes exclude the ledger's fixed overhead. -/
def minimum (bytes price : Nat) : Nat := (160 + bytes) * price

/-- Keep the token algebra's comparison until an order law is available. -/
def Enough {V : Type} (inject : Nat → V) (le : V → V → Prop)
    (bytes price : Nat) (value : V) : Prop :=
  le (inject (minimum bytes price)) value

def check (bytes price coin : Nat) : Bool := decide (minimum bytes price ≤ coin)

theorem check_iff (bytes price coin : Nat) :
    check bytes price coin = true ↔ minimum bytes price ≤ coin := by
  simp only [check, decide_eq_true_eq]

theorem coin_iff {V : Type} (inject : Nat → V) (le : V → V → Prop)
    (bytes price coin : Nat) (value : V)
    (order : ∀ n, le (inject n) value ↔ n ≤ coin) :
    Enough inject le bytes price value ↔ check bytes price coin = true :=
  (order _).trans (check_iff ..).symm

theorem tight (bytes price : Nat) : check bytes price (minimum bytes price) = true :=
  (check_iff ..).mpr (Nat.le_refl _)

theorem below (bytes price : Nat) (positive : 0 < price) :
    check bytes price (minimum bytes price - 1) = false := by
  have h : 0 < minimum bytes price := Nat.mul_pos (by omega) positive
  rw [Bool.eq_false_iff, ne_eq, check_iff]
  omega

theorem zero_price (bytes coin : Nat) : check bytes 0 coin = true := by
  simp [check_iff, minimum]

theorem minimum_size_mono {a b : Nat} (price : Nat) (h : a ≤ b) :
    minimum a price ≤ minimum b price :=
  Nat.mul_le_mul_right price (Nat.add_le_add_left h 160)

theorem minimum_price_mono (bytes : Nat) {a b : Nat} (h : a ≤ b) :
    minimum bytes a ≤ minimum bytes b :=
  Nat.mul_le_mul_left _ h

end NodeSpec.MinCoin
