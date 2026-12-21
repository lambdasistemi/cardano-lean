import CardanoAddresses

namespace NodeSpec.Value

/-- Spending and payment balances exclude collateral. The two deposit
totals bracket the transaction's deposit update. -/
structure Flows (V : Type) where
  spent : V
  mint : V
  paid : V
  withdrawals : Nat
  donation : Nat
  depositsBefore : Nat
  depositsAfter : Nat

variable {V : Type}

def consumed (ops : Fees.Operations V) (f : Flows V) : V :=
  ops.add (ops.add (ops.add f.spent f.mint)
    (ops.inject (f.depositsBefore - f.depositsAfter))) (ops.inject f.withdrawals)

def produced (ops : Fees.Operations V) (fee : Nat) (f : Flows V) : V :=
  ops.add (ops.add (ops.add f.paid (ops.inject fee))
    (ops.inject (f.depositsAfter - f.depositsBefore))) (ops.inject f.donation)

/-- Literal UTXO premise 9 checks only whether the outer option is present. -/
def UpperMapped {T : Type} (active : Prop) (hi : Option Nat) (convert : Nat → Option T) : Prop :=
  active ∧ none ≠ hi → hi.map convert ≠ none

theorem upper_mapped {T : Type} (active : Prop) (hi : Option Nat) (convert : Nat → Option T) :
    UpperMapped active hi convert := by
  intro h
  cases hi with
  | none => exact False.elim (h.2 rfl)
  | some _ => exact Option.some_ne_none _

theorem failed_conversion {T : Type} (slot : Nat) (convert : Nat → Option T)
    (failed : convert slot = none) : (some slot).map convert = some none := by
  rw [Option.map_some, failed]

variable [DecidableEq V]

def check (ops : Fees.Operations V) (fee : Nat) (f : Flows V) : Bool :=
  decide (consumed ops f = produced ops fee f) && decide (ops.coin f.mint = 0)

theorem check_iff (ops : Fees.Operations V) (fee : Nat) (f : Flows V) :
    check ops fee f = true ↔ consumed ops f = produced ops fee f ∧ ops.coin f.mint = 0 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]

/-- All UTXO premises before the UTXOS transition, on supplied projections. -/
def all (ops : Fees.Operations V) (r : UTXO.Resolved V)
    (ordinary : List Addresses.Address) (collateralReturn : Option Addresses.Address)
    (withdrawals : List Nat) (f : Flows V) : Bool :=
  Addresses.combined ops r ordinary collateralReturn withdrawals && check ops r.fee f

theorem all_iff (ops : Fees.Operations V) (r : UTXO.Resolved V)
    (ordinary : List Addresses.Address) (collateralReturn : Option Addresses.Address)
    (withdrawals : List Nat) (f : Flows V) :
    all ops r ordinary collateralReturn withdrawals f = true ↔
      UTXO.Conditions ops r ∧ Addresses.Conditions r.expected ordinary collateralReturn withdrawals ∧
      consumed ops f = produced ops r.fee f ∧ ops.coin f.mint = 0 := by
  simp only [all, Bool.and_eq_true, Addresses.combined_iff, check_iff, and_assoc]

end NodeSpec.Value
