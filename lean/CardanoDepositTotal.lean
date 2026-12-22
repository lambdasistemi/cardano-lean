import CardanoBatch

namespace NodeSpec.DepositTotal
open DepositUpdate

/-- Absence and a live zero must remain distinguishable. -/
def Covers (keys : List Purpose) (book : Book) : Prop :=
  ∀ k, book k ≠ none → k ∈ keys

def active (book : Book) : List Purpose → List Purpose
  | [] => []
  | k :: ks =>
    if k ∈ ks ∨ book k = none then active book ks else k :: active book ks

theorem member (book : Book) (keys : List Purpose) (k : Purpose) :
    k ∈ active book keys ↔ k ∈ keys ∧ book k ≠ none := by
  induction keys with
  | nil => simp [active]
  | cons j ks ih =>
    rw [active, List.mem_cons]
    by_cases h : k = j
    · subst k
      by_cases m : j ∈ ks <;> by_cases n : book j = none <;> simp [m, n, ih]
    · split <;> simp [h, ih]

theorem unique (book : Book) (keys : List Purpose) : (active book keys).Nodup := by
  induction keys with
  | nil => exact .nil
  | cons k ks ih =>
    rw [active]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun m => h (.inl ((member ..).mp m).1), ih⟩

def amounts (keys : List Purpose) (book : Book) :=
  (active book keys).map (fun k => (book k).getD 0)

def total (keys : List Purpose) (book : Book) := (amounts keys book).foldr Nat.add 0

theorem invariant {book : Book} {xs ys : List Purpose} (a : Covers xs book) (b : Covers ys book) :
    total xs book = total ys book := by
  have perm : (active book xs).Perm (active book ys) := by
    apply Funding.reorder (unique ..) (unique ..)
    intro k
    rw [member, member]
    exact ⟨fun h => ⟨b k h.2, h.2⟩, fun h => ⟨a k h.2, h.2⟩⟩
  exact (perm.map (fun k => (book k).getD 0)).foldr_eq'
    (fun x _ y _ z => Nat.add_left_comm y x z) _

def target : Certificate → Option Purpose
  | .reg c | .delegate c _ | .dereg c => some (.credential c)
  | .regDRep c _ | .deregDRep c => some (.drep c)
  | .regPool j => some (.pool j)
  | .retirePool | .ccRegHot => none

def touched (body : Body) : List Purpose :=
  body.certs.filterMap target ++ (List.range body.proposalCount).map (.proposal body.txId)

theorem cert_frame (pp : Prices) (k : Purpose) (cs : List Certificate) (old : Option Nat)
    (miss : k ∉ cs.filterMap target) : certs pp k cs old = old := by
  induction cs generalizing old with
  | nil => rfl
  | cons c cs ih =>
    have off : target c ≠ some k := fun h =>
      miss (List.mem_filterMap.mpr ⟨c, List.mem_cons_self, h⟩)
    have rest : k ∉ cs.filterMap target := by
      intro m
      obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp m
      exact miss (List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ hx, eq⟩)
    change certs pp k cs (applyEdit (edit pp k c) old) = _
    rw [ih _ rest]
    cases c <;> simp [target, eq_comm] at off <;> simp [edit, onKey, applyEdit, off]

theorem unchanged (pp : Prices) (body : Body) (book : Book) (k : Purpose)
    (miss : k ∉ touched body) : update pp body book k = book k := by
  have skip : k ∉ body.certs.filterMap target := fun h => miss (List.mem_append_left _ h)
  rw [update, cert_frame pp k _ _ skip]
  suffices ∀ n ≤ body.proposalCount, proposals pp k body.txId (book k) n = book k from
    this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro bound
    have neq : k ≠ .proposal body.txId n := fun h =>
      miss (List.mem_append_right _ (List.mem_map.mpr ⟨n, List.mem_range.mpr bound, h.symm⟩))
    simp [proposals, onKey, neq, applyEdit, ih (Nat.le_of_succ_le bound)]

theorem candidate {keys : List Purpose} {book : Book} (pp : Prices) (body : Body)
    (start : Covers keys book) (all : ∀ k ∈ touched body, k ∈ keys) :
    Covers keys (update pp body book) := by
  intro k live
  by_cases hit : k ∈ touched body
  · exact all k hit
  · rw [unchanged pp body book k hit] at live
    exact start k live

variable {V O : Type}

def scope (seed : List Purpose) (xs : List (Batch.Item V O)) :=
  seed ++ xs.flatMap (fun x => touched x.body)

def Includes (keys : List Purpose) (xs : List (Batch.Item V O)) : Prop :=
  ∀ x ∈ xs, ∀ k ∈ touched x.body, k ∈ keys

theorem sufficient {seed : List Purpose} {book : Book} (xs : List (Batch.Item V O))
    (start : Covers seed book) : Covers (scope seed xs) book ∧ Includes (scope seed xs) xs := by
  constructor
  · exact fun k live => List.mem_append_left _ (start k live)
  · intro x hx k hk
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx, hk⟩)

theorem fold {keys : List Purpose} {book : Book} {xs : List (Batch.Item V O)}
    (start : Covers keys book) (all : Includes keys xs) :
    Covers keys (xs.foldl Batch.advance book) := by
  induction xs generalizing book with
  | nil => exact start
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih _ (fun y hy => all y (List.mem_cons_of_mem _ hy))
    rw [Batch.advance]
    split
    · exact candidate x.prices x.body start (all x List.mem_cons_self)
    · exact start

variable [DecidableEq V] (ops : Fees.Operations V) (value : O → V) (key : O → Bool)

/-- One scope covers the state reached by a successful prefix, even when the suffix fails. -/
theorem after_prefix (observe : Book → Nat) {seed : List Purpose} {pre mid : Transition.State O Book}
    {xs : List (Batch.Item V O)} (ys : List (Batch.Item V O))
    (start : Covers seed pre.deposits) (ok : Batch.run ops value key observe pre xs = some mid) :
    Covers (scope seed (xs ++ ys)) mid.deposits := by
  obtain ⟨init, all⟩ := sufficient (xs ++ ys) start
  rw [Batch.final_book ops value key observe ok]
  exact fold init (fun x hx => all x (List.mem_append_left _ hx))

/-- The two coin observations used by depositsChange are independent of extra keys. -/
theorem exact_totals (observe : Book → Nat) {seed : List Purpose} {pre mid : Transition.State O Book}
    {xs : List (Batch.Item V O)} (x : Batch.Item V O) (ys : List (Batch.Item V O))
    (start : Covers seed pre.deposits) (ok : Batch.run ops value key observe pre xs = some mid)
    {before after : List Purpose} (a : Covers before mid.deposits)
    (b : Covers after (Batch.proposed mid.deposits x)) :
    let keys := scope seed (xs ++ x :: ys)
    total keys mid.deposits = total before mid.deposits ∧
      total keys (Batch.proposed mid.deposits x) = total after (Batch.proposed mid.deposits x) := by
  have reached := after_prefix ops value key observe (x :: ys) start ok
  have all := (sufficient (xs ++ x :: ys) start).2 x (List.mem_append_right _ List.mem_cons_self)
  exact ⟨invariant reached a, invariant (candidate x.prices x.body reached all) b⟩

theorem same_step (x : Batch.Item V O) (pre : Transition.State O Book) {a b : List Purpose}
    (ha : Covers a pre.deposits) (hb : Covers b pre.deposits)
    (pa : ∀ k ∈ touched x.body, k ∈ a) (pb : ∀ k ∈ touched x.body, k ∈ b) :
    DepositUpdate.step ops value key (total a) x.prices x.body pre x.projection x.bundle =
      DepositUpdate.step ops value key (total b) x.prices x.body pre x.projection x.bundle := by
  have h := invariant (candidate x.prices x.body ha pa) (candidate x.prices x.body hb pb)
  simp only [DepositUpdate.step, DepositUpdate.project, Deposits.step, Deposits.project,
    invariant ha hb, h]

/-- Equality of the complete result, including the first rejection. -/
theorem same_run (xs : List (Batch.Item V O)) (pre : Transition.State O Book) {a b : List Purpose}
    (ha : Covers a pre.deposits) (hb : Covers b pre.deposits)
    (pa : Includes a xs) (pb : Includes b xs) :
    Batch.run ops value key (total a) pre xs = Batch.run ops value key (total b) pre xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    rw [Batch.run, Batch.run, same_step ops value key x pre ha hb
      (pa x List.mem_cons_self) (pb x List.mem_cons_self)]
    cases ok : DepositUpdate.step ops value key (total b) x.prices x.body pre x.projection x.bundle with
    | none => rfl
    | some mid =>
      rw [Option.bind_some, Option.bind_some]
      refine ih mid ?_ ?_ (fun y h => pa y (List.mem_cons_of_mem _ h))
        (fun y h => pb y (List.mem_cons_of_mem _ h))
      · rw [Batch.next_book ops value key (total b) x ok]
        exact fold (xs := [x]) ha (by simpa [Includes] using pa x List.mem_cons_self)
      · rw [Batch.next_book ops value key (total b) x ok]
        exact fold (xs := [x]) hb (by simpa [Includes] using pb x List.mem_cons_self)

theorem run_invariant (xs : List (Batch.Item V O)) (pre : Transition.State O Book)
    {a b : List Purpose} (ha : Covers a pre.deposits) (hb : Covers b pre.deposits) :
    Batch.run ops value key (total (scope a xs)) pre xs =
      Batch.run ops value key (total (scope b xs)) pre xs :=
  same_run ops value key xs pre (sufficient xs ha).1 (sufficient xs hb).1
    (sufficient xs ha).2 (sufficient xs hb).2

end NodeSpec.DepositTotal
