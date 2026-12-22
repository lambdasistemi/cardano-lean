import CardanoDepositUpdate

open NodeSpec NodeSpec.DepositUpdate

private def prices : Prices := ⟨2, 5, 3⟩
private def prior : Book
  | .credential 1 => some 7
  | .pool 1 => some 0
  | .drep 1 => some 9
  | .proposal 4 0 => some 1
  | _ => none

private def body : Body :=
  ⟨4, 2, [.reg 1, .delegate 1 4, .regPool 1, .regPool 2, .regPool 2,
    .deregDRep 1, .regDRep 1 6, .retirePool, .ccRegHot]⟩

private def result := update prices body prior

example : result (.credential 1) = some 13 := rfl
example : result (.pool 1) = some 0 := rfl
example : result (.pool 2) = some 5 := rfl
example : result (.drep 1) = some 6 := rfl
example : result (.proposal 4 0) = some 4 := rfl
example : result (.proposal 4 1) = some 3 := rfl
example : result (.proposal 4 2) = none := rfl
example : result (.proposal 5 0) = none := rfl
example : certs prices (.credential 1) [.dereg 1] (some 0) = none := rfl
example : certs prices (.credential 1) [.delegate 1 0] none = some 0 := rfl
example : certs prices (.drep 1) [.regDRep 1 4] (some 7) = some 11 := rfl

private def ops : Fees.Operations Nat := ⟨id, id, Nat.add⟩
private def pre : Transition.State Nat Book := ⟨fun _ => some 10, 0, prior, 0⟩
private def total (d : Book) : Nat :=
  ([Purpose.credential 1, .pool 1, .drep 1, .proposal 4 0].map fun k => (d k).getD 0).sum

private def execute (valid : Bool) (paid : Nat) :=
  let tx : Transition.Projection Nat Nat Book :=
    { resolved := ⟨[1], [], [], [], 0, 1, 0, 0, [], 0, 0, none,
        1, 0, none, none, 0, 0, 0, none, 0, none, 0, 0, (0,0), (0,0), 0, 0, [], none⟩
      ordinary := [], collateralReturn := none, withdrawals := []
      flows := ⟨0, 0, 0, 0, 0, 99, 99⟩
      outs := fun _ => none
      collateralOuts := fun _ => none
      updated := fun _ => some 999
      evaluated := valid, declared := valid, certOK := valid }
  DepositUpdate.step ops id (fun _ => true) total prices ⟨4, 0, [.reg 1]⟩ pre tx
    ⟨[⟨paid, paid, 0, 0, ⟨0, none⟩⟩], none, [], (· + 4)⟩

example : (execute true 7).map (fun s => s.deposits (.credential 1)) = some (some 9) := rfl
example : (execute false 7).map (fun s => s.deposits (.credential 1)) = some (some 7) := rfl
example : (execute true 9).isNone := rfl
