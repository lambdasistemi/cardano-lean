import CardanoDeposits

namespace NodeSpec.Sequence

structure Item (V O D : Type) where
  projection : Transition.Projection V O D
  bundle : Aligned.Bundle V O

variable {V O D : Type} [DecidableEq V]
variable (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool) (total : D → Nat)

def run (pre : Transition.State O D) : List (Item V O D) → Option (Transition.State O D)
  | [] => some pre
  | x :: xs => (Deposits.step ops value keyLock total pre x.projection x.bundle).bind
      fun mid => run mid xs

theorem append (pre : Transition.State O D) (xs ys : List (Item V O D)) :
    run ops value keyLock total pre (xs ++ ys) =
      (run ops value keyLock total pre xs).bind fun mid => run ops value keyLock total mid ys := by
  induction xs generalizing pre with
  | nil => simp [run]
  | cons x xs ih => simp only [List.cons_append, run, Option.bind_assoc, ih]

theorem split_iff (pre post : Transition.State O D) (xs ys : List (Item V O D)) :
    run ops value keyLock total pre (xs ++ ys) = some post ↔
      ∃ mid, run ops value keyLock total pre xs = some mid ∧
        run ops value keyLock total mid ys = some post := by
  rw [append, Option.bind_eq_some_iff]

theorem resolves (pre post : Transition.State O D) (xs ys : List (Item V O D)) (x : Item V O D)
    (ok : run ops value keyLock total pre (xs ++ x :: ys) = some post) :
    ∃ mid, run ops value keyLock total pre xs = some mid ∧
      (∀ k ∈ Resolution.required x.projection.resolved, ∃ o, mid.utxo k = some o) ∧
      ∃ next, Deposits.step ops value keyLock total mid x.projection x.bundle = some next ∧
        run ops value keyLock total next ys = some post := by
  obtain ⟨mid, before, after⟩ := (split_iff ..).mp ok
  rw [run, Option.bind_eq_some_iff] at after
  obtain ⟨next, success, rest⟩ := after
  exact ⟨mid, before, ((Deposits.step_iff ..).mp success).1, next, success, rest⟩

end NodeSpec.Sequence
