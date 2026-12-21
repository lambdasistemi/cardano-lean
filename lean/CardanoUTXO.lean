import CardanoInputs
import CardanoFees
import CardanoPreflight
import CardanoTreasury
import CardanoResources
import CardanoOutputs

namespace NodeSpec.UTXO

/-- Projections of one environment, pre-state and transaction. The caller
supplies ledger measurements, including minimum fee and both balances. -/
structure Resolved (V : Type) where
  spending : List Nat
  references : List Nat
  collateral : List Nat
  resolved : List Nat
  maxCollateral : Nat
  fee : Nat
  percent : Nat
  redeemerCount : Nat
  keyLocks : List Bool
  inputs : V
  outputs : V
  declared : Option Nat
  minimumFee : Nat
  slot : Nat
  lo : Option Nat
  hi : Option Nat
  txsize : Nat
  maxTxSize : Nat
  expected : Nat
  network : Option Nat
  localAmount : Nat
  treasury : Option Nat
  bytes : Nat
  maxBytes : Nat
  used : Resources.ExUnits
  limit : Resources.ExUnits
  price : Nat
  maxValSize : Nat
  ordinary : List Outputs.Output
  collateralReturn : Option Outputs.Output

variable {V : Type}

/-- Share collateral membership between input resolution and the fee guard. -/
def Resolved.feeInputs (r : Resolved V) : Fees.Resolved V :=
  ⟨r.fee, r.percent, r.redeemerCount, Inputs.distinctCount r.collateral,
    r.keyLocks, r.inputs, r.outputs, r.declared⟩

def Conditions (ops : Fees.Operations V) (r : Resolved V) : Prop :=
  (r.spending ≠ [] ∧
    (∀ k ∈ r.spending ++ r.references ++ r.collateral, k ∈ r.resolved) ∧
    Inputs.distinctCount r.collateral ≤ r.maxCollateral) ∧
  Fees.conditions ops r.feeInputs r.minimumFee ∧
  (Payment.InInterval r.slot r.lo r.hi ∧ r.txsize ≤ r.maxTxSize ∧
    (r.network = none ∨ r.network = some r.expected)) ∧
  (r.treasury = none ∨ r.treasury = some r.localAmount) ∧
  (r.bytes ≤ r.maxBytes ∧ r.used.1 ≤ r.limit.1 ∧ r.used.2 ≤ r.limit.2) ∧
  ((∀ o ∈ r.ordinary, Outputs.Meets r.price r.maxValSize o) ∧
    (∀ o, r.collateralReturn = some o → Outputs.Meets r.price r.maxValSize o))

variable [DecidableEq V]

def check (ops : Fees.Operations V) (r : Resolved V) : Bool :=
  Inputs.check r.spending r.references r.collateral r.resolved r.maxCollateral &&
  Fees.check ops r.feeInputs r.minimumFee &&
  Preflight.check r.slot r.lo r.hi r.txsize r.maxTxSize r.expected r.network &&
  Treasury.check r.localAmount r.treasury &&
  Resources.check r.bytes r.maxBytes r.used r.limit &&
  Outputs.checkAll r.price r.maxValSize r.ordinary r.collateralReturn

theorem check_iff (ops : Fees.Operations V) (r : Resolved V) :
    check ops r = true ↔ Conditions ops r := by
  simp only [check, Conditions, Bool.and_eq_true, Inputs.check_iff, Fees.check_iff,
    Preflight.check_iff, Treasury.check_iff, Resources.check_iff, Outputs.checkAll_iff, and_assoc]

end NodeSpec.UTXO
