import CardanoSequence
import CardanoConservation

open NodeSpec

private def ops : Fees.Operations Nat := ⟨id, id, Nat.add⟩

private def pre : Transition.State Nat Nat :=
  ⟨fun k => if k == 1 || k == 2 then some 7 else if k == 3 then some 90 else none, 0, 5, 0⟩

-- Deliberately stale domain, balances, key checks and generated maps.
private def tx (valid : Bool) : Transition.Projection Nat Nat Nat :=
  { resolved := ⟨[1,1,2], [3], [2,2], [4], 1, 2, 100, 1, [false], 999, 999, some 5,
      2, 0, none, none, 0, 0, 0, none, 0, none, 0, 0, (0,0), (0,0), 0, 0, [], none⟩
    ordinary := [], collateralReturn := none, withdrawals := []
    flows := ⟨999, 0, 999, 999, 0, 0, 0⟩
    outs := fun _ => some 999
    collateralOuts := fun _ => some 999
    updated := 5, evaluated := valid, declared := valid, certOK := valid }

private def out (n : Nat) : Aligned.Output Nat Nat := ⟨n, n, 0, 0, ⟨0, none⟩⟩
private def bundle : Aligned.Bundle Nat Nat := ⟨[out 12], some (out 2), [], (· + 4)⟩

private def runTx (valid : Bool) (ref : Nat) (lock : Nat → Bool) :=
  Funding.step ops id lock pre
    { tx valid with resolved := { (tx valid).resolved with references := [ref] } } bundle

private def observe (s : Transition.State Nat Nat) :=
  (s.fees, s.utxo 1, s.utxo 2, s.utxo 3, s.utxo 4, s.utxo 5)

example : (runTx true 3 (· == 7)).map observe =
    some (2, none, none, some 90, some 12, none) := rfl
example : (runTx false 3 (· == 7)).map observe =
    some (5, some 7, none, some 90, none, some 2) := rfl
example : (runTx true 4 (· == 7)).isNone := by decide
example : (runTx false 4 (· == 7)).isNone := by decide
example : (runTx true 3 (fun _ => false)).isNone := by decide

-- Even a failed script must satisfy the candidate deposit change in accounting.
private def withDeposit (valid : Bool) (after paid : Nat) : Sequence.Item Nat Nat Nat :=
  ⟨{ tx valid with updated := after }, { bundle with ordinary := [out paid] }⟩

private def runItems := Sequence.run ops id (fun _ => true) id pre

example : (runItems [withDeposit true 7 10]).map (·.deposits) = some 7 := rfl
example : (runItems [withDeposit true 3 14]).map (·.deposits) = some 3 := rfl
example : (runItems [withDeposit false 7 10]).map (·.deposits) = some 5 := rfl
example : (runItems [withDeposit false 7 12]).isNone := by decide

private def spendNext (k amount after : Nat) : Sequence.Item Nat Nat Nat :=
  let p := tx true
  ⟨{ p with updated := after
            resolved := { p.resolved with
              spending := [k], collateral := [],
              redeemerCount := 0, resolved := [k,3] } },
   ⟨[out amount], none, [], (· + 6)⟩⟩

-- The second step sees the actual first result and its deposit state.
example : (runItems [withDeposit true 7 10, spendNext 4 8 7]).map
    (fun s => (s.fees, s.deposits, s.utxo 4, s.utxo 6)) = some (4, 7, none, some 8) := rfl
example : (runItems [withDeposit false 7 10, spendNext 5 0 5]).map
    (fun s => (s.fees, s.deposits, s.utxo 5, s.utxo 6)) = some (7, 5, none, some 0) := rfl
example : (runItems [withDeposit true 7 10, spendNext 1 5 7]).isNone := by decide
example : (runItems [withDeposit false 7 10, spendNext 4 8 5]).isNone := by decide

private def observedKeys := [1, 2, 2, 3, 4, 5]
private def capital := Conservation.capital ops id id observedKeys

example : capital pre = 109 := rfl
example : (runItems [withDeposit true 7 10]).map capital = some 109 := rfl
example : (runItems [withDeposit false 7 10]).map capital = some 109 := rfl

-- Withdrawals cross the UTXO boundary.
private def withdrawing : Sequence.Item Nat Nat Nat :=
  let x := withDeposit true 5 15
  { x with bundle := { x.bundle with withdrawals := [⟨0, 3⟩] } }

example : (runItems [withdrawing]).map capital = some 112 := rfl

-- The old 90 at key 3 shadows a new payment of 12.
private def collision : Sequence.Item Nat Nat Nat :=
  let x := withDeposit true 5 12
  { x with bundle := { x.bundle with key := (· + 3) } }

example : (runItems [collision]).map capital = some 97 := rfl

-- No redeemers disables the collateral check in the projected guard.
private def inactive : Sequence.Item Nat Nat Nat :=
  let p := tx false
  ⟨{ p with resolved := { p.resolved with collateral := [], redeemerCount := 0 } }, bundle⟩

example : (runItems [inactive]).map capital = some 111 := rfl
