import CardanoUTXO

namespace NodeSpec.Addresses

/-- Base addresses have no bootstrap attribute field. A bootstrap address
always supplies its size, even if it is zero. -/
structure Address where
  network : Nat
  bootstrapAttrs : Option Nat

def valid (expected : Nat) (a : Address) : Bool :=
  a.network == expected && a.bootstrapAttrs.all (· ≤ 64)

theorem valid_iff (expected : Nat) (a : Address) :
    valid expected a = true ↔ a.network = expected ∧
      ∀ n, a.bootstrapAttrs = some n → n ≤ 64 := by
  obtain ⟨net, attrs⟩ := a
  cases attrs <;> simp [valid]

def check (expected : Nat) (ordinary : List Address) (collateralReturn : Option Address)
    (withdrawals : List Nat) : Bool :=
  (ordinary ++ collateralReturn.toList).all (valid expected) &&
  withdrawals.all (· == expected)

def Conditions (expected : Nat) (ordinary : List Address) (collateralReturn : Option Address)
    (withdrawals : List Nat) : Prop :=
  (∀ a ∈ ordinary ++ collateralReturn.toList, a.network = expected ∧
    ∀ n, a.bootstrapAttrs = some n → n ≤ 64) ∧
  (∀ net ∈ withdrawals, net = expected)

theorem check_iff (expected : Nat) (ordinary : List Address) (collateralReturn : Option Address)
    (withdrawals : List Nat) :
    check expected ordinary collateralReturn withdrawals = true ↔
      Conditions expected ordinary collateralReturn withdrawals := by
  simp only [check, Conditions, Bool.and_eq_true, List.all_eq_true, valid_iff, beq_iff_eq]

variable {V : Type} [DecidableEq V]

/-- Supply addresses in the same order as the resolved outputs and with
the same collateral return presence. Both checks use the environment network. -/
def combined (ops : Fees.Operations V) (r : UTXO.Resolved V) (ordinary : List Address)
    (collateralReturn : Option Address) (withdrawals : List Nat) : Bool :=
  UTXO.check ops r && check r.expected ordinary collateralReturn withdrawals

theorem combined_iff (ops : Fees.Operations V) (r : UTXO.Resolved V) (ordinary : List Address)
    (collateralReturn : Option Address) (withdrawals : List Nat) :
    combined ops r ordinary collateralReturn withdrawals = true ↔
      UTXO.Conditions ops r ∧ Conditions r.expected ordinary collateralReturn withdrawals := by
  simp only [combined, Bool.and_eq_true, UTXO.check_iff, check_iff]

end NodeSpec.Addresses
