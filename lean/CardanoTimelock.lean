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

variable {k m : Nat} {xs : List Script}

theorem sig_iff : Valid c (.sig k) ↔ k ∈ c.keys := by
  constructor
  · intro h
    cases h with | sig key => exact key
  · exact .sig

theorem every_iff : Valid c (.every xs) ↔ ∀ x ∈ xs, Valid c x := by
  constructor
  · intro h
    cases h with | every all => exact all
  · exact .every

theorem one_iff : Valid c (.one xs) ↔ ∃ x ∈ xs, Valid c x := by
  constructor
  · intro h
    cases h with | one mem ok => exact ⟨_, mem, ok⟩
  · rintro ⟨_, mem, ok⟩
    exact .one mem ok

theorem threshold_iff : Valid c (.threshold m xs) ↔
    ∃ ys : List Script, ys.length = m ∧ ys.Sublist xs ∧ ∀ y ∈ ys, Valid c y := by
  constructor
  · intro h
    cases h with | threshold ys len sub ok => exact ⟨ys, len, sub, ok⟩
  · rintro ⟨ys, len, sub, ok⟩
    exact .threshold ys len sub ok

theorem count_iff (p : Script → Bool) :
    m ≤ (xs.filter p).length ↔
      ∃ ys : List Script, ys.length = m ∧ ys.Sublist xs ∧ ∀ y ∈ ys, p y = true := by
  constructor
  · intro enough
    have sub := List.take_sublist m (xs.filter p)
    refine ⟨_, (List.length_take.trans (Nat.min_eq_left enough)),
      sub.trans List.filter_sublist, ?_⟩
    exact fun _ mem => (List.mem_filter.mp (sub.subset mem)).2
  · rintro ⟨ys, rfl, sub, ok⟩
    have le := (sub.filter p).length_le
    rwa [List.filter_eq_self.mpr ok] at le

theorem eval_iff (c : Context) (t : Script) : eval c t = true ↔ Valid c t := by
  induction t using Script.rec
      (motive_2 := fun xs => ∀ x ∈ xs, eval c x = true ↔ Valid c x) with
  | sig k => rw [eval, sig_iff, List.contains_iff_mem]
  | start n => cases h : c.lower <;> simp [eval, start_iff, h]
  | expire n => cases h : c.upper <;> simp [eval, expire_iff, h]
  | every xs ih =>
    rw [eval, every_iff, List.all_map, List.all_eq_true]
    exact forall_congr' fun x => forall_congr' fun mem => ih x mem
  | one xs ih =>
    rw [eval, one_iff, List.any_map, List.any_eq_true]
    exact exists_congr fun x => and_congr_right (ih x)
  | threshold m xs ih =>
    rw [eval, threshold_iff, decide_eq_true_eq, List.filter_map, List.length_map, count_iff]
    exact exists_congr fun ys => and_congr_right fun _ => and_congr_right fun sub =>
      forall_congr' fun y => forall_congr' fun mem => ih y (sub.subset mem)
  | nil _ mem => cases mem
  | cons x xs hx ih y mem =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact hx
    · exact ih y rest

theorem threshold_cap (over : xs.length < m) : eval c (.threshold m xs) = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq, eval_iff, threshold_iff]
  rintro ⟨ys, rfl, sub, _⟩
  exact Nat.not_le_of_lt over sub.length_le

theorem threshold_zero (c : Context) (xs : List Script) :
    eval c (.threshold 0 xs) = true := by
  simp [eval]

theorem threshold_duplicate (c : Context) (t : Script) :
    eval c (.threshold 2 [t,t]) = eval c t := by
  cases h : eval c t <;> simp [eval, h]

def Stronger (c d : Context) : Prop :=
  (∀ k ∈ c.keys, k ∈ d.keys) ∧
  (∀ l, c.lower = some l → ∃ l', d.lower = some l' ∧ l ≤ l') ∧
  (∀ u, c.upper = some u → ∃ u', d.upper = some u' ∧ u' ≤ u)

variable {d : Context} {t : Script}

theorem valid_stronger (h : Stronger c d) (pass : Valid c t) : Valid d t := by
  induction pass with
  | sig mem => exact .sig (h.1 _ mem)
  | start present ok =>
    obtain ⟨_, bound, le⟩ := h.2.1 _ present
    exact .start bound (Nat.le_trans ok le)
  | expire present ok =>
    obtain ⟨_, bound, le⟩ := h.2.2 _ present
    exact .expire bound (Nat.le_trans le ok)
  | every _ ih => exact .every ih
  | one mem _ ih => exact .one mem ih
  | threshold ys len sub _ ih => exact .threshold ys len sub ih

theorem eval_stronger (h : Stronger c d) (pass : eval c t = true) : eval d t = true :=
  (eval_iff d t).mpr (valid_stronger h ((eval_iff c t).mp pass))

end NodeSpec.Timelock
