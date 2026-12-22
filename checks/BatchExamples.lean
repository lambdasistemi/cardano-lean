import CardanoBatch

open NodeSpec NodeSpec.DepositUpdate

private def ops : Fees.Operations Nat := ⟨id, id, Nat.add⟩
private def seed : Transition.State Nat Book :=
  ⟨fun k => if k == 1 then some 20 else if k == 2 then some 7 else none, 0, fun _ => none, 0⟩
private def total (b : Book) := (b (.pool 1)).getD 0

private def item (valid : Bool) (price input out paid : Nat) : Batch.Item Nat Nat :=
  let tx : Transition.Projection Nat Nat Book :=
    { resolved := ⟨[input], [], [2], [], 1, 1, 100, 1, [], 0, 0, some 5,
        1, 0, none, none, 0, 0, 0, none, 0, none, 0, 0, (0,0), (0,0), 0, 0, [], none⟩
      ordinary := [], collateralReturn := none, withdrawals := []
      flows := ⟨0, 0, 0, 0, 0, 99, 99⟩
      outs := fun _ => none
      collateralOuts := fun _ => none
      updated := fun _ => some 999
      evaluated := valid, declared := valid, certOK := valid }
  ⟨⟨2, price, 3⟩, ⟨out, 0, [.regPool 1, .regPool 1]⟩, tx,
    ⟨[⟨paid, paid, 0, 0, ⟨0, none⟩⟩], some ⟨2, 2, 0, 0, ⟨0, none⟩⟩, [], (out + ·)⟩⟩

private def plain (price input out paid : Nat) : Batch.Item Nat Nat :=
  let x := item true price input out paid
  { x with
    projection := { x.projection with resolved := { x.projection.resolved with
      collateral := [], redeemerCount := 0, declared := none } }
    bundle := { x.bundle with collateralReturn := none } }

private def run := Batch.run ops id (fun _ => true) total seed
private def fees := Batch.receipt ops id (fun _ => true) total seed
private def observe (s : Transition.State Nat Book) := (s.deposits (.pool 1), s.fees, s.utxo 6)

-- The first ordinary settlement chooses the retained price.
private def validPair := [plain 5 1 4 14, plain 9 4 6 13]
example : (run validPair).map observe = some (some 5, 2, some 13) := rfl
example : fees validPair = some [1, 1] := rfl
example : (run [plain 0 1 4 19, plain 9 4 6 18]).map observe = some (some 0, 2, some 18) := rfl

-- The collateral step pays 5, leaves the input in place and commits no registration.
private def mixed := [item false 5 1 4 14, plain 9 1 6 10]
example : (run mixed).map observe = some (some 9, 6, some 10) := rfl
example : fees mixed = some [5, 1] := rfl
example : (run mixed).map (fun s => s.utxo 5) = some (some 2) := rfl

-- No receipt survives a rejected suffix.
example : fees [plain 5 1 4 14, plain 9 1 6 13] = none := rfl
example : fees [plain 5 1 4 14, plain 9 4 6 4] = none := rfl
