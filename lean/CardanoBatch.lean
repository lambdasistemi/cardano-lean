import CardanoAccounting
import CardanoDepositUpdate

namespace NodeSpec.Batch
open DepositUpdate

/-- All projections share one book. A caller-supplied candidate in a projection is ignored. -/
structure Item (V O : Type) where
  prices : Prices
  body : Body
  projection : Transition.Projection V O Book
  bundle : Aligned.Bundle V O

variable {V O : Type}

def proposed (book : Book) (x : Item V O) := update x.prices x.body book

def advance (book : Book) (x : Item V O) : Book :=
  if x.projection.declared then proposed book x else book

/-- Compute deposit candidates in order, retaining the current book on collateral paths.
The projected transaction guards must still be checked. -/
def prepare (book : Book) : List (Item V O) → List (Sequence.Item V O Book)
  | [] => []
  | x :: xs =>
    ⟨{ x.projection with updated := proposed book x }, x.bundle⟩ :: prepare (advance book x) xs

theorem length (book : Book) (xs : List (Item V O)) :
    (prepare book xs).length = xs.length := by
  induction xs generalizing book <;> simp_all [prepare]

def withdrawn (x : Item V O) : Nat :=
  if x.projection.declared then (x.bundle.withdrawals.map Aligned.Withdrawal.amount).sum else 0

theorem withdrawals (book : Book) (xs : List (Item V O)) :
    (prepare book xs).map Accounting.withdrawn = xs.map withdrawn := by
  induction xs generalizing book with
  | nil => rfl
  | cons x xs ih =>
    rw [prepare, List.map_cons, List.map_cons, ih]
    rfl

/-- Only ordinary settlements can introduce the first deposit for a pool. -/
def firstPool (j : Nat) : List (Item V O) → Option Nat
  | [] => none
  | x :: xs =>
    if x.projection.declared = true ∧ .regPool j ∈ x.body.certs then some x.prices.pool
    else firstPool j xs

theorem pool_fold (j : Nat) (book : Book) (xs : List (Item V O)) :
    xs.foldl advance book (.pool j) = (book (.pool j)).or (firstPool j xs) := by
  induction xs generalizing book with
  | nil => cases h : book (.pool j) <;> simp [firstPool, h]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, firstPool]
    cases h : x.projection.declared <;> by_cases reg : Certificate.regPool j ∈ x.body.certs <;>
      simp [advance, proposed, pool_update, h, reg]

variable [DecidableEq V] (ops : Fees.Operations V) (value : O → V) (key : O → Bool)
  (total : Book → Nat)

def run (pre : Transition.State O Book) : List (Item V O) → Option (Transition.State O Book)
  | [] => some pre
  | x :: xs =>
    (DepositUpdate.step ops value key total x.prices x.body pre x.projection x.bundle).bind
      fun mid => run mid xs

theorem next_book (x : Item V O) {pre mid : Transition.State O Book}
    (ok : DepositUpdate.step ops value key total x.prices x.body pre x.projection x.bundle = some mid) :
    mid.deposits = advance pre.deposits x := by
  funext k
  rw [DepositUpdate.committed ops value key total x.prices x.body ok]
  unfold advance
  cases x.projection.declared <;> rfl

/-- Equality of the entire optional state, including failure at any position. -/
theorem prepared (pre : Transition.State O Book) (xs : List (Item V O)) :
    run ops value key total pre xs =
      Sequence.run ops value key total pre (prepare pre.deposits xs) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [run, prepare, Sequence.run]
    let f := DepositUpdate.step ops value key total x.prices x.body pre x.projection x.bundle
    change f.bind _ = f.bind _
    cases h : f with
    | none => rfl
    | some mid =>
      rw [Option.bind_some, Option.bind_some, ih, next_book ops value key total x h]

theorem append (pre : Transition.State O Book) (xs ys : List (Item V O)) :
    run ops value key total pre (xs ++ ys) =
      (run ops value key total pre xs).bind fun mid => run ops value key total mid ys := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, run, Option.bind_assoc, ih]

theorem final_book {pre post : Transition.State O Book} {xs : List (Item V O)}
    (ok : run ops value key total pre xs = some post) :
    post.deposits = xs.foldl advance pre.deposits := by
  induction xs generalizing pre with
  | nil =>
    simp [run] at ok
    rw [ok]
    rfl
  | cons x xs ih =>
    rw [run, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, stepOk, rest⟩ := ok
    rw [ih rest, next_book ops value key total x stepOk]
    rfl

theorem pool_at (j : Nat) {pre post : Transition.State O Book} {xs : List (Item V O)}
    (ok : run ops value key total pre xs = some post) :
    post.deposits (.pool j) = (pre.deposits (.pool j)).or (firstPool j xs) := by
  rw [final_book ops value key total ok, pool_fold]

def receipt (pre : Transition.State O Book) (xs : List (Item V O)) :=
  Accounting.receipt ops value key total pre (prepare pre.deposits xs)

theorem fees {pre post : Transition.State O Book} {xs : List (Item V O)}
    (ok : run ops value key total pre xs = some post) :
    ∃ amounts, receipt ops value key total pre xs = some amounts ∧
      amounts.length = xs.length ∧ post.fees = pre.fees + amounts.sum := by
  rw [prepared] at ok
  obtain ⟨amounts, h, n, fees⟩ := Accounting.fees ops value key total ok
  exact ⟨amounts, h, n.trans (length ..), fees⟩

theorem rejected (pre : Transition.State O Book) (xs : List (Item V O)) :
    receipt ops value key total pre xs = none ↔ run ops value key total pre xs = none := by
  rw [prepared, receipt, Accounting.rejected]

theorem conserved (laws : Conservation.Laws ops) (keys : List Nat)
    {pre post : Transition.State O Book} {xs : List (Item V O)}
    (grounds : Accounting.Grounds ops value key total keys pre (prepare pre.deposits xs))
    (ok : run ops value key total pre xs = some post) :
    Conservation.capital ops value total keys post =
      Conservation.capital ops value total keys pre +
        (xs.map withdrawn).sum := by
  rw [prepared] at ok
  rw [← withdrawals pre.deposits xs]
  exact Accounting.conserved ops value key total laws keys grounds ok

end NodeSpec.Batch
