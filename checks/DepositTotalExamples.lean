import CardanoDepositTotal

open NodeSpec NodeSpec.DepositUpdate NodeSpec.DepositTotal

private def book : Book
  | .pool 1 => some 0
  | .credential 1 => some 3
  | _ => none

private def seed : List Purpose := [.pool 1, .credential 1, .pool 1, .drep 1]
private def edits : Body := ⟨7, 2, [.regPool 1, .regPool 1, .retirePool]⟩
private def prices : Prices := ⟨2, 5, 7⟩
private def next := update prices edits book
private def keys := seed ++ touched edits

example : active book seed = [.credential 1, .pool 1] := by decide
example : active book [.credential 1] = [.credential 1] := by decide
example : ¬ Covers [.credential 1] book := by
  intro cover
  have h := cover (.pool 1) (by decide)
  contradiction

example : total seed book = 3 := by decide
example : total seed next = 3 := by decide
example : total keys next = 17 := by decide
example : total keys.reverse next = 17 := by decide
example : total keys (update prices edits (fun _ => none)) = 19 := by decide
example : total keys (update prices ⟨7, 0, [.dereg 1]⟩ next) = 14 := by decide
example : total keys (update prices ⟨7, 2, []⟩ next) = 31 := by decide
