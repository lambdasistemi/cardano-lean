import Std

namespace NodeSpec.Timelock

structure Context where
  keys : List Nat
  lower : Option Nat
  upper : Option Nat

inductive Script where
  | sig : Nat → Script
  | start : Nat → Script
  | expire : Nat → Script
  | every : List Script → Script
  | one : List Script → Script
  | threshold : Nat → List Script → Script

def eval (c : Context) : Script → Bool
  | .sig k => c.keys.contains k
  | .start n => c.lower.any (n ≤ ·)
  | .expire n => c.upper.any (· ≤ n)
  | .every xs => (xs.map (eval c)).all id
  | .one xs => (xs.map (eval c)).any id
  | .threshold m xs => decide (m ≤ ((xs.map (eval c)).filter id).length)

inductive Valid (c : Context) : Script → Prop where
  | sig {k} : k ∈ c.keys → Valid c (.sig k)
  | start {n l} : c.lower = some l → n ≤ l → Valid c (.start n)
  | expire {n u} : c.upper = some u → u ≤ n → Valid c (.expire n)
  | every {xs} : (∀ x ∈ xs, Valid c x) → Valid c (.every xs)
  | one {xs x} : x ∈ xs → Valid c x → Valid c (.one xs)
  | threshold {m xs} (ys : List Script) :
      ys.length = m → ys.Sublist xs → (∀ y ∈ ys, Valid c y) → Valid c (.threshold m xs)

variable {c : Context} {n : Nat}

theorem start_iff : Valid c (.start n) ↔ ∃ l, c.lower = some l ∧ n ≤ l := by
  constructor
  · intro h
    cases h with | start bound ok => exact ⟨_,bound,ok⟩
  · rintro ⟨_,bound,ok⟩
    exact .start bound ok

theorem expire_iff : Valid c (.expire n) ↔ ∃ u, c.upper = some u ∧ u ≤ n := by
  constructor
  · intro h
    cases h with | expire bound ok => exact ⟨_,bound,ok⟩
  · rintro ⟨_,bound,ok⟩
    exact .expire bound ok

end NodeSpec.Timelock
