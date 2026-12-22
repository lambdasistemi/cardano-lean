import CardanoConservation
import CardanoSequence

namespace NodeSpec.Accounting

open Conservation

variable {V O D : Type} (ops : Fees.Operations V) (value : O → V)

/-- Only the executed branch contributes withdrawals or fees. -/
def withdrawn (x : Sequence.Item V O D) : Nat :=
  if x.projection.declared then (x.bundle.withdrawals.map Aligned.Withdrawal.amount).sum else 0

def fee (pre : Transition.State O D) (x : Sequence.Item V O D) : Nat :=
  if x.projection.declared then x.projection.resolved.fee
  else coins ops value pre.utxo x.projection.resolved.collateral -
    ops.coin (Aligned.balance ops x.bundle.collateralReturn.toList)

def Ready (keys : List Nat) (pre : Transition.State O D) (x : Sequence.Item V O D) : Prop :=
  if x.projection.declared then
    Represents pre.utxo keys x.projection.resolved.spending
      (Aligned.generated x.bundle.key x.bundle.ordinary) ∧
    Function.Injective x.bundle.key ∧
    ∀ o ∈ x.bundle.ordinary, value o.raw = o.value
  else
    Represents pre.utxo keys x.projection.resolved.collateral (Aligned.returned x.bundle) ∧
    x.projection.resolved.redeemerCount ≠ 0 ∧
    ∀ o, x.bundle.collateralReturn = some o → value o.raw = o.value

variable [DecidableEq V] (keyLock : O → Bool) (total : D → Nat)

/-- Each premise concerns the state reached by this particular prefix. -/
def Grounds (keys : List Nat) (pre : Transition.State O D) (items : List (Sequence.Item V O D)) :
    Prop :=
  ∀ xs x ys mid, items = xs ++ x :: ys →
    Sequence.run ops value keyLock total pre xs = some mid → Ready value keys mid x

/-- Fail without a partial receipt if any projected step rejects. -/
def receipt (pre : Transition.State O D) : List (Sequence.Item V O D) → Option (List Nat)
  | [] => some []
  | x :: xs => (Deposits.step ops value keyLock total pre x.projection x.bundle).bind
      fun mid => (receipt mid xs).map (fee ops value pre x :: ·)

theorem fee_step {pre post : Transition.State O D} (x : Sequence.Item V O D)
    (ok : Deposits.step ops value keyLock total pre x.projection x.bundle = some post) :
    post.fees = pre.fees + fee ops value pre x := by
  have branch := ((Transition.step_iff ..).mp ((Deposits.step_iff ..).mp ok).2).2
  rcases (Map.step_iff ..).mp branch with ⟨_, _, h, rfl⟩ | ⟨_, h, rfl⟩
  · change x.projection.declared = true at h
    rw [fee, h]
    rfl
  · change x.projection.declared = false at h
    rw [fee, h]
    rfl

theorem fees {pre post : Transition.State O D} {items : List (Sequence.Item V O D)}
    (ok : Sequence.run ops value keyLock total pre items = some post) :
    ∃ amounts, receipt ops value keyLock total pre items = some amounts ∧
      amounts.length = items.length ∧ post.fees = pre.fees + amounts.sum := by
  induction items generalizing pre with
  | nil =>
    simp [Sequence.run] at ok
    subst post
    exact ⟨[], rfl, rfl, rfl⟩
  | cons x xs ih =>
    rw [Sequence.run, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, step, rest⟩ := ok
    obtain ⟨amounts, recpt, len, sum⟩ := ih rest
    refine ⟨fee ops value pre x :: amounts, ?_, by simp [len], ?_⟩
    · simp [receipt, step, recpt]
    · rw [sum, fee_step ops value keyLock total x step, List.sum_cons, Nat.add_assoc]

theorem rejected (pre : Transition.State O D) (items : List (Sequence.Item V O D)) :
    receipt ops value keyLock total pre items = none ↔
      Sequence.run ops value keyLock total pre items = none := by
  induction items generalizing pre with
  | nil => simp [receipt, Sequence.run]
  | cons x xs ih =>
    cases h : Deposits.step ops value keyLock total pre x.projection x.bundle <;>
      simp [receipt, Sequence.run, h, ih]

theorem conserved (laws : Laws ops) (keys : List Nat)
    {pre post : Transition.State O D} {items : List (Sequence.Item V O D)}
    (grounds : Grounds ops value keyLock total keys pre items)
    (ok : Sequence.run ops value keyLock total pre items = some post) :
    capital ops value total keys post =
      capital ops value total keys pre + (items.map withdrawn).sum := by
  induction items generalizing pre with
  | nil =>
    simp [Sequence.run] at ok
    simp [ok]
  | cons x xs ih =>
    rw [Sequence.run, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, step, rest⟩ := ok
    have ready := grounds [] x xs pre rfl rfl
    have tail : Grounds ops value keyLock total keys mid xs := by
      intro left y right reached split run
      apply grounds (x :: left) y right reached (by simp [split])
      simp [Sequence.run, step, run]
    have one : capital ops value total keys mid =
        capital ops value total keys pre + withdrawn x := by
      cases h : x.projection.declared <;> simp only [Ready, withdrawn, h, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero] at ready ⊢
      · exact collateral ops value laws keyLock total step h ready.2.1 keys ready.1 ready.2.2
      · exact ordinary ops value laws keyLock total step h keys ready.1 ready.2.1 ready.2.2
    rw [ih tail rest, one, List.map_cons, List.sum_cons, Nat.add_assoc]

end NodeSpec.Accounting
