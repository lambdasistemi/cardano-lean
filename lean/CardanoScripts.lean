namespace NodeSpec.Scripts

structure State (U D : Type) where
  utxo : U
  fees : Nat
  deposits : D
  donations : Nat
  deriving DecidableEq

structure Effects (U D : Type) where
  ordinaryUTxO : U
  collateralUTxO : U
  updated : D
  fee : Nat
  charge : Nat
  donation : Nat

variable {U D : Type}

def ordinary (pre : State U D) (e : Effects U D) : State U D :=
  ⟨e.ordinaryUTxO, pre.fees + e.fee, e.updated, pre.donations + e.donation⟩

def collateral (pre : State U D) (e : Effects U D) : State U D :=
  ⟨e.collateralUTxO, pre.fees + e.charge, pre.deposits, pre.donations⟩

def step (pre : State U D) (e : Effects U D) (evaluated declared certOK : Bool) :
    Option (State U D) :=
  if evaluated != declared then none
  else if declared then if certOK then some (ordinary pre e) else none
  else some (collateral pre e)

theorem step_iff (pre : State U D) (e : Effects U D) (evaluated declared certOK : Bool)
    (post : State U D) :
    step pre e evaluated declared certOK = some post ↔
      (certOK = true ∧ evaluated = declared ∧ declared = true ∧ post = ordinary pre e) ∨
      (evaluated = declared ∧ declared = false ∧ post = collateral pre e) := by
  cases evaluated <;> cases declared <;> cases certOK <;> simp [step, eq_comm]

theorem unique {pre : State U D} {e : Effects U D} {evaluated declared certOK : Bool}
    {a b : State U D} (ha : step pre e evaluated declared certOK = some a)
    (hb : step pre e evaluated declared certOK = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

end NodeSpec.Scripts
