import CardanoAligned

namespace NodeSpec.Funding

variable {V O D : Type}

/-- Retain a key with each successful lookup, even for equal outputs. -/
def entries (old : Map.Lookup Nat O) (keys : List Nat) : List (Nat × O) :=
  keys.eraseDups.filterMap fun k => (old k).map (fun o => (k, o))

theorem entries_iff (old : Map.Lookup Nat O) (keys : List Nat) (k : Nat) (o : O) :
    (k, o) ∈ entries old keys ↔ k ∈ keys ∧ old k = some o := by
  simp [entries, List.mem_filterMap, Option.map_eq_some_iff]

theorem distinct (old : Map.Lookup Nat O) (keys : List Nat) :
    ((entries old keys).map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply List.Pairwise.filterMap _ _ (Inputs.distinctKeys keys)
  intro k j ne x hx y hy
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hy
  exact ne

def balance (ops : Fees.Operations V) (value : O → V) (rows : List (Nat × O)) : V :=
  (rows.map (fun x => value x.2)).foldr ops.add (ops.inject 0)

-- Move the matching head to the front without deciding equality on raw outputs.
theorem reorder {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (same : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons a ys => exact False.elim (List.not_mem_nil ((same a).mpr List.mem_cons_self))
  | cons a xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem ((same a).mp List.mem_cons_self)
    have move : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hx
    obtain ⟨other, rest⟩ := List.nodup_cons.mp (move.nodup_iff.mp hy)
    refine (List.Perm.cons a (ih tail rest ?_)).trans move.symm
    intro b
    have mem := (same b).trans move.mem_iff
    constructor
    · intro h
      rcases List.mem_cons.mp (mem.mp (List.mem_cons_of_mem a h)) with rfl | m
      · exact False.elim (fresh h)
      · exact m
    · intro h
      rcases List.mem_cons.mp (mem.mpr (List.mem_cons_of_mem a h)) with rfl | m
      · exact False.elim (other h)
      · exact m

/-- Compare with any enumeration of the same restriction, in any order. -/
theorem balance_eq (ops : Fees.Operations V) (value : O → V)
    (commute : ∀ a b c, ops.add a (ops.add b c) = ops.add b (ops.add a c))
    (old : Map.Lookup Nat O) (keys : List Nat) (rows : List (Nat × O))
    (unique : (rows.map Prod.fst).Nodup)
    (exactRows : ∀ k o, (k, o) ∈ rows ↔ k ∈ keys ∧ old k = some o) :
    balance ops value (entries old keys) = balance ops value rows := by
  have pairs {xs : List (Nat × O)} (h : (xs.map Prod.fst).Nodup) : xs.Nodup := by
    rw [List.Nodup, List.pairwise_map] at h
    exact h.imp fun ne eq => ne (congrArg Prod.fst eq)
  have perm : (entries old keys).Perm rows := by
    apply reorder (pairs (distinct old keys)) (pairs unique)
    rintro ⟨k, o⟩
    exact (entries_iff ..).trans (exactRows k o).symm
  exact (perm.map (fun x => value x.2)).foldr_eq' (fun a _ b _ c => commute b a c) _

def project (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool)
    (pre : Transition.State O D) (p : Transition.Projection V O D) : Transition.Projection V O D :=
  let spent := entries pre.utxo p.resolved.spending
  let collateral := entries pre.utxo p.resolved.collateral
  { p with
    flows := { p.flows with spent := balance ops value spent }
    resolved := { p.resolved with
      inputs := balance ops value collateral
      keyLocks := collateral.map (fun x => keyLock x.2) } }

theorem locks_iff (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool)
    (pre : Transition.State O D) (p : Transition.Projection V O D) :
    (∀ l ∈ (project ops value keyLock pre p).resolved.keyLocks, l = true) ↔
      ∀ k ∈ p.resolved.collateral, ∀ o, pre.utxo k = some o → keyLock o = true := by
  simp only [project, List.forall_mem_map, Prod.forall, entries_iff]
  exact ⟨fun h k hk o ho => h k o ⟨hk, ho⟩, fun h k o hm => h k hm.1 o hm.2⟩

theorem totals (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool)
    (pre : Transition.State O D) (p : Transition.Projection V O D) (b : Aligned.Bundle V O) :
    let actual := Aligned.project ops (project ops value keyLock pre p) b
    actual.flows.spent = balance ops value (entries pre.utxo p.resolved.spending) ∧
    actual.resolved.feeInputs.inputs = balance ops value (entries pre.utxo p.resolved.collateral) ∧
    actual.resolved.feeInputs.keyLocks =
      (entries pre.utxo p.resolved.collateral).map (fun x => keyLock x.2) ∧
    (Transition.changes ops actual).charge =
      ops.coin (balance ops value (entries pre.utxo p.resolved.collateral)) -
        ops.coin (Aligned.balance ops b.collateralReturn.toList) :=
  ⟨rfl, rfl, rfl, rfl⟩

variable [DecidableEq V]

def step (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool)
    (pre : Transition.State O D) (p : Transition.Projection V O D) (b : Aligned.Bundle V O) :
    Option (Transition.State O D) :=
  Aligned.step ops pre (project ops value keyLock pre p) b

theorem step_iff (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool)
    (pre : Transition.State O D) (p : Transition.Projection V O D) (b : Aligned.Bundle V O)
    (post : Transition.State O D) :
    step ops value keyLock pre p b = some post ↔
      (∀ k ∈ Resolution.required p.resolved, ∃ o, pre.utxo k = some o) ∧
      Transition.step ops pre (Aligned.project ops
        (project ops value keyLock pre { p with resolved :=
          { p.resolved with resolved := Resolution.required p.resolved } }) b) = some post :=
  Aligned.step_iff ops pre (project ops value keyLock pre p) b post

end NodeSpec.Funding
