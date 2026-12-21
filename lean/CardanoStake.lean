namespace NodeSpec.Stake

inductive Vote where
  | abstain
  | noConfidence

structure Account where
  deposit : Nat
  rewards : Nat
  vote : Option Vote

inductive Action where
  | register : Nat → Action
  | joinVote : Nat → Vote → Action
  | delegate : Vote → Action
  | retire : Nat → Action

def edit (price : Nat) : Option Account → Action → Option (Option Account)
  | none, .register d =>
    if d = price then some (some ⟨price,0,none⟩) else none
  | none, .joinVote d v =>
    if d = price then some (some ⟨price,0,some v⟩) else none
  | some a, .delegate v => some (some {a with vote := some v})
  | some a, .retire r =>
    if a.rewards = 0 ∧ r = a.deposit then some none else none
  | _, _ => none

variable {p d : Nat} {a x : Option Account}
theorem register_iff : edit p a (.register d) = some x ↔
    a = none ∧ d = p ∧ x = some ⟨p,0,none⟩ := by
  cases a <;> simp [edit, eq_comm (a := x)]

theorem delegate_iff {v : Vote} : edit p a (.delegate v) = some x ↔
    ∃ old, a = some old ∧ x = some {old with vote := some v} := by
  cases a <;> simp [edit, eq_comm (a := x)]

theorem join_vote_iff {v : Vote} : edit p a (.joinVote d v) = some x ↔
    a = none ∧ d = p ∧ x = some ⟨p,0,some v⟩ := by
  cases a <;> simp [edit, eq_comm (a := x)]

theorem retire_iff : edit p a (.retire d) = some x ↔
    ∃ old, a = some old ∧ old.rewards = 0 ∧ d = old.deposit ∧ x = none := by
  cases a <;> simp [edit, eq_comm (a := x), and_assoc]

theorem edit_price (q : Nat) :
    edit p a (.retire d) = edit q a (.retire d) := by
  cases a <;> rfl

end NodeSpec.Stake
