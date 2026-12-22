import CardanoDeposits

namespace NodeSpec.DepositUpdate

inductive Purpose where
  | credential (id : Nat)
  | pool (id : Nat)
  | drep (id : Nat)
  | proposal (txId index : Nat)
  deriving DecidableEq

abbrev Book := Map.Lookup Purpose Nat

structure Prices where
  key : Nat
  pool : Nat
  proposal : Nat

/-- Only fields observed by updateCertDeposits. -/
inductive Certificate where
  | reg (credential : Nat)
  | delegate (credential amount : Nat)
  | regPool (pool : Nat)
  | regDRep (drep amount : Nat)
  | dereg (credential : Nat)
  | deregDRep (drep : Nat)
  | retirePool
  | ccRegHot
  deriving DecidableEq

structure Body where
  txId : Nat
  proposalCount : Nat
  certs : List Certificate

inductive Edit where
  | keep
  | remove
  | add (amount : Nat)
  | pool (amount : Nat)

def applyEdit : Edit → Option Nat → Option Nat
  | .keep, old => old
  | .remove, _ => none
  | .add n, old => some (old.getD 0 + n)
  | .pool n, old => old.or (some n)

def onKey (k j : Purpose) (e : Edit) : Edit := if k = j then e else .keep

def edit (pp : Prices) (k : Purpose) : Certificate → Edit
  | .reg c => onKey k (.credential c) (.add pp.key)
  | .delegate c n => onKey k (.credential c) (.add n)
  | .regPool j => onKey k (.pool j) (.pool pp.pool)
  | .regDRep c n => onKey k (.drep c) (.add n)
  | .dereg c => onKey k (.credential c) .remove
  | .deregDRep c => onKey k (.drep c) .remove
  | .retirePool | .ccRegHot => .keep

def certs (pp : Prices) (k : Purpose) (cs : List Certificate) (old : Option Nat) : Option Nat :=
  cs.foldl (fun x c => applyEdit (edit pp k c) x) old

def proposals (pp : Prices) (k : Purpose) (tid : Nat) (old : Option Nat) : Nat → Option Nat
  | 0 => old
  | n + 1 => applyEdit (onKey k (.proposal tid n) (.add pp.proposal)) (proposals pp k tid old n)

def update (pp : Prices) (body : Body) (old : Book) : Book :=
  fun k => certs pp k body.certs (proposals pp k body.txId (old k) body.proposalCount)

theorem certs_append (pp : Prices) (k : Purpose) (xs ys : List Certificate) (old : Option Nat) :
    certs pp k (xs ++ ys) old = certs pp k ys (certs pp k xs old) := by
  simp [certs]

theorem proposal_at (pp : Prices) (k : Purpose) (tid : Nat) (old : Option Nat) (count : Nat) :
    proposals pp k tid old count =
      if ∃ i < count, k = .proposal tid i then some (old.getD 0 + pp.proposal) else old := by
  induction count with
  | zero => simp [proposals]
  | succ n ih =>
    rw [proposals, ih]
    by_cases h : k = .proposal tid n
    · subst k
      simp [onKey, applyEdit]
    · have eq : (∃ i < n + 1, k = .proposal tid i) ↔ ∃ i < n, k = .proposal tid i := by
        constructor
        · rintro ⟨i, lt, rfl⟩
          exact ⟨i, by have : i ≠ n := fun e => h (by rw [e]); omega, rfl⟩
        · rintro ⟨i, lt, rfl⟩
          exact ⟨i, by omega, rfl⟩
      simp [onKey, h, applyEdit, eq]

theorem pool_at (pp : Prices) (j : Nat) (old : Option Nat) :
    certs pp (.pool j) [.regPool j, .regPool j] old = old.or (some pp.pool) := by
  cases old <;> simp [certs, edit, onKey, applyEdit]

theorem pool_certs (pp : Prices) (j : Nat) (cs : List Certificate) (old : Option Nat) :
    certs pp (.pool j) cs old =
      if .regPool j ∈ cs then old.or (some pp.pool) else old := by
  induction cs generalizing old with
  | nil => simp [certs]
  | cons c cs ih =>
    change certs pp (.pool j) cs (applyEdit (edit pp (.pool j) c) old) = _
    simp only [ih, List.mem_cons]
    cases c with
    | regPool i =>
      by_cases h : j = i
      · subst i
        cases old <;> simp [edit, onKey, applyEdit]
      · simp [edit, onKey, h, applyEdit]
    | _ => simp [edit, onKey, applyEdit]

theorem pool_update (pp : Prices) (body : Body) (old : Book) (j : Nat) :
    update pp body old (.pool j) =
      if .regPool j ∈ body.certs then (old (.pool j)).or (some pp.pool) else old (.pool j) := by
  rw [update, pool_certs, proposal_at]
  simp

theorem pool_retained (pp : Prices) (body : Body) (old : Book) (j amount : Nat)
    (present : old (.pool j) = some amount) :
    update pp body old (.pool j) = some amount := by
  simp [pool_update, present]

/-- A present zero is registered and incurs no further pool charge. -/
theorem pool_charge (pp : Prices) (body : Body) (old : Book) (j : Nat) :
    (update pp body old (.pool j)).getD 0 =
      (old (.pool j)).getD 0 +
        (if .regPool j ∈ body.certs ∧ old (.pool j) = none then pp.pool else 0) := by
  rw [pool_update]
  by_cases h : Certificate.regPool j ∈ body.certs <;>
    cases old (.pool j) <;> simp [h]

theorem proposal_update (pp : Prices) (body : Body) (old : Book) (tid i : Nat) :
    update pp body old (.proposal tid i) =
      if tid = body.txId ∧ i < body.proposalCount then
        some ((old (.proposal tid i)).getD 0 + pp.proposal)
      else old (.proposal tid i) := by
  have preserve (cs : List Certificate) (x : Option Nat) :
      certs pp (.proposal tid i) cs x = x := by
    induction cs generalizing x with
    | nil => rfl
    | cons c cs ih =>
      change certs pp (.proposal tid i) cs (applyEdit (edit pp (.proposal tid i) c) x) = _
      rw [ih]
      cases c <;> rfl
  rw [update, preserve, proposal_at]
  have hit : (∃ j < body.proposalCount, Purpose.proposal tid i = .proposal body.txId j) ↔
      tid = body.txId ∧ i < body.proposalCount := by
    constructor
    · rintro ⟨j, lt, eq⟩
      obtain ⟨eqId, eqIndex⟩ := Purpose.proposal.inj eq
      exact ⟨eqId, eqIndex.symm ▸ lt⟩
    · rintro ⟨rfl, lt⟩
      exact ⟨i, lt, rfl⟩
  simp only [hit]

theorem remove_add (pp : Prices) (c n : Nat) (old : Option Nat) :
    certs pp (.credential c) [.dereg c, .delegate c n] old = some n ∧
    certs pp (.credential c) [.delegate c n, .dereg c] old = none := by
  simp [certs, edit, onKey, applyEdit]

variable {V O : Type}

def project (pp : Prices) (body : Body) (pre : Transition.State O Book)
    (p : Transition.Projection V O Book) : Transition.Projection V O Book :=
  { p with updated := update pp body pre.deposits }

variable [DecidableEq V] (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool)
  (total : Book → Nat)

def step (pp : Prices) (body : Body) (pre : Transition.State O Book)
    (p : Transition.Projection V O Book) (b : Aligned.Bundle V O) :=
  Deposits.step ops value keyLock total pre (project pp body pre p) b

theorem step_iff (pp : Prices) (body : Body) (pre : Transition.State O Book)
    (p : Transition.Projection V O Book) (b : Aligned.Bundle V O) (post : Transition.State O Book) :
    step ops value keyLock total pp body pre p b = some post ↔
      (∀ k ∈ Resolution.required p.resolved, ∃ o, pre.utxo k = some o) ∧
      Transition.step ops pre (Deposits.prepare ops value keyLock total pre
        { p with updated := update pp body pre.deposits
                 resolved := { p.resolved with resolved := Resolution.required p.resolved } } b)
        = some post :=
  Deposits.step_iff ops value keyLock total pre (project pp body pre p) b post

theorem committed (pp : Prices) (body : Body) {pre post : Transition.State O Book}
    {p : Transition.Projection V O Book} {b : Aligned.Bundle V O}
    (ok : step ops value keyLock total pp body pre p b = some post) (k : Purpose) :
    post.deposits k = if p.declared then
      certs pp k body.certs (proposals pp k body.txId (pre.deposits k) body.proposalCount)
      else pre.deposits k := by
  rw [Deposits.committed ops value keyLock total ok]
  cases h : p.declared <;> simp [project, update, h]

end NodeSpec.DepositUpdate
