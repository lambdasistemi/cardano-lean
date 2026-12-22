import CardanoFunding

namespace NodeSpec.Deposits

variable {V O D : Type}

/-- The candidate update supplies the after total even on the failed-script branch. -/
def project (total : D → Nat) (pre : Transition.State O D) (p : Transition.Projection V O D) :
    Transition.Projection V O D :=
  { p with flows := { p.flows with
      depositsBefore := total pre.deposits
      depositsAfter := total p.updated } }

def prepare (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool) (total : D → Nat)
    (pre : Transition.State O D) (p : Transition.Projection V O D) (b : Aligned.Bundle V O) :=
  Aligned.project ops (Funding.project ops value keyLock pre (project total pre p)) b

theorem accounting (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool) (total : D → Nat)
    (pre : Transition.State O D) (p : Transition.Projection V O D) (b : Aligned.Bundle V O) :
    let actual := prepare ops value keyLock total pre p b
    Value.consumed ops actual.flows =
      ops.add (ops.add (ops.add
        (Funding.balance ops value (Funding.entries pre.utxo p.resolved.spending)) p.flows.mint)
        (ops.inject (total pre.deposits - total p.updated)))
        (ops.inject (b.withdrawals.map Aligned.Withdrawal.amount).sum) ∧
    Value.produced ops actual.resolved.fee actual.flows =
      ops.add (ops.add (ops.add (Aligned.balance ops b.ordinary) (ops.inject p.resolved.fee))
        (ops.inject (total p.updated - total pre.deposits))) (ops.inject p.flows.donation) :=
  ⟨rfl, rfl⟩

variable [DecidableEq V]

def step (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool) (total : D → Nat)
    (pre : Transition.State O D) (p : Transition.Projection V O D) (b : Aligned.Bundle V O) :
    Option (Transition.State O D) :=
  Funding.step ops value keyLock pre (project total pre p) b

theorem step_iff (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool) (total : D → Nat)
    (pre : Transition.State O D) (p : Transition.Projection V O D) (b : Aligned.Bundle V O)
    (post : Transition.State O D) :
    step ops value keyLock total pre p b = some post ↔
      (∀ k ∈ Resolution.required p.resolved, ∃ o, pre.utxo k = some o) ∧
      Transition.step ops pre (prepare ops value keyLock total pre
        { p with resolved := { p.resolved with resolved := Resolution.required p.resolved } } b)
          = some post :=
  Funding.step_iff ops value keyLock pre (project total pre p) b post

theorem committed (ops : Fees.Operations V) (value : O → V) (keyLock : O → Bool) (total : D → Nat)
    {pre : Transition.State O D} {p : Transition.Projection V O D} {b : Aligned.Bundle V O}
    {post : Transition.State O D} (ok : step ops value keyLock total pre p b = some post) :
    post.deposits = if p.declared then p.updated else pre.deposits := by
  have branch := (Transition.step_iff ..).mp ((step_iff ..).mp ok).2
  rcases (Map.step_iff ..).mp branch.2 with ⟨_, _, h, rfl⟩ | ⟨_, h, rfl⟩
  · change p.declared = true at h
    rw [h]
    rfl
  · change p.declared = false at h
    rw [h]
    rfl

end NodeSpec.Deposits
