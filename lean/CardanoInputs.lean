import Std

namespace NodeSpec.Inputs

def distinctCount (xs : List Nat) : Nat := xs.eraseDups.length

private theorem uniqueLoop (xs acc : List Nat) (h : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    rw [List.eraseDupsBy.loop]
    exact (List.reverse_perm acc).nodup_iff.mpr h
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop]
    cases test : acc.any (x == ·) with
    | true => exact ih acc h
    | false =>
      apply ih
      exact List.nodup_cons.mpr ⟨fun hx => List.any_eq_false.mp test x hx (Nat.beq_refl x), h⟩

theorem distinctKeys (xs : List Nat) : xs.eraseDups.Nodup := uniqueLoop xs [] (by simp)

private theorem count_le {α : Type} {xs ys : List α} (unique : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨left, right, rfl⟩ := List.append_of_mem (sub (List.mem_cons_self (a := x) (l := xs)))
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    have incl : xs ⊆ left ++ right := by
      intro k hk
      rcases List.mem_append.mp (sub (List.mem_cons_of_mem x hk)) with h | h
      · exact List.mem_append.mpr (.inl h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact False.elim (fresh hk)
        · exact List.mem_append.mpr (.inr h)
    simpa only [List.length_cons, List.length_append, ← Nat.add_assoc] using
      Nat.succ_le_succ (ih rest incl)

theorem distinctCount_eq {xs ys : List Nat} (unique : ys.Nodup)
    (same : ∀ k, k ∈ xs ↔ k ∈ ys) : distinctCount xs = ys.length := by
  have nodup : xs.eraseDups.Nodup := uniqueLoop xs [] (by simp)
  exact Nat.le_antisymm
    (count_le nodup fun {k} h => (same k).mp (List.mem_eraseDups.mp h))
    (count_le unique fun {k} h => List.mem_eraseDups.mpr ((same k).mpr h))

theorem distinctCount_congr {xs ys : List Nat} (same : ∀ k, k ∈ xs ↔ k ∈ ys) :
    distinctCount xs = distinctCount ys :=
  distinctCount_eq (ys := ys.eraseDups) (uniqueLoop ys [] (by simp))
    (fun k => (same k).trans List.mem_eraseDups.symm)

def check (spending references collateral resolved : List Nat) (maxCollateral : Nat) : Bool :=
  !spending.isEmpty &&
  (spending ++ references ++ collateral).all (fun k => resolved.contains k) &&
  decide (distinctCount collateral ≤ maxCollateral)

theorem check_iff (spending references collateral resolved : List Nat) (maxCollateral : Nat) :
    check spending references collateral resolved maxCollateral = true ↔
      spending ≠ [] ∧ (∀ k ∈ spending ++ references ++ collateral, k ∈ resolved) ∧
        distinctCount collateral ≤ maxCollateral := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.isEmpty_iff, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq, and_assoc]

end NodeSpec.Inputs
