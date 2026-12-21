import CardanoResolution

namespace NodeSpec.Aligned

structure Output (V O : Type) where
  raw : O
  value : V
  bytes : Nat
  valueSize : Nat
  address : Addresses.Address

structure Withdrawal where
  network : Nat
  amount : Nat

structure Bundle (V O : Type) where
  ordinary : List (Output V O)
  collateralReturn : Option (Output V O)
  withdrawals : List Withdrawal
  key : Nat → Nat

variable {V O D : Type}

def measure (ops : Fees.Operations V) (x : Output V O) : Outputs.Output :=
  ⟨x.bytes, x.valueSize, ops.coin x.value⟩

def generated (key : Nat → Nat) (xs : List (Output V O)) (k : Nat) : Option O :=
  match xs with
  | [] => none
  | x :: tail => if key 0 = k then some x.raw else generated (fun i => key (i+1)) tail k

theorem generated_iff (key : Nat → Nat) (inj : Function.Injective key)
    (xs : List (Output V O)) (k : Nat) (o : O) :
    generated key xs k = some o ↔
      ∃ i x, xs[i]? = some x ∧ key i = k ∧ x.raw = o := by
  induction xs generalizing key with
  | nil => simp [generated]
  | cons x xs ih =>
    have tailInj : Function.Injective (fun i => key (i+1)) :=
      fun _ _ h => Nat.succ.inj (inj h)
    rw [generated]
    constructor
    · split
      · intro h
        exact ⟨0, x, rfl, by assumption, Option.some.inj h⟩
      · intro h
        obtain ⟨i, y, hy, hk, ho⟩ := (ih _ tailInj).mp h
        exact ⟨i+1, y, by simpa using hy, hk, ho⟩
    · rintro ⟨i, y, hy, hk, ho⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst y
        simp [hk, ho]
      | succ i =>
        have ne : key 0 ≠ k := fun he => Nat.zero_ne_add_one i (inj (he.trans hk.symm))
        rw [ite_eq_right ne]
        exact (ih _ tailInj).mpr ⟨i, y, by simpa using hy, hk, ho⟩

def returned (b : Bundle V O) (k : Nat) : Option O :=
  if b.key b.ordinary.length = k then b.collateralReturn.map Output.raw else none

theorem returned_iff (b : Bundle V O) (k : Nat) (o : O) :
    returned b k = some o ↔ b.key b.ordinary.length = k ∧
      ∃ x, b.collateralReturn = some x ∧ x.raw = o := by
  unfold returned
  split <;> simp_all [Option.map_eq_some_iff]

def balance (ops : Fees.Operations V) (xs : List (Output V O)) : V :=
  xs.foldr (fun x acc => ops.add x.value acc) (ops.inject 0)

def project (ops : Fees.Operations V) (p : Transition.Projection V O D) (b : Bundle V O) :
    Transition.Projection V O D :=
  { p with
    resolved := { p.resolved with
      ordinary := b.ordinary.map (measure ops)
      collateralReturn := b.collateralReturn.map (measure ops)
      outputs := balance ops b.collateralReturn.toList }
    ordinary := b.ordinary.map Output.address
    collateralReturn := b.collateralReturn.map Output.address
    withdrawals := b.withdrawals.map Withdrawal.network
    flows := { p.flows with
      paid := balance ops b.ordinary
      withdrawals := (b.withdrawals.map Withdrawal.amount).sum }
    outs := generated b.key b.ordinary
    collateralOuts := returned b }

theorem ordinary_at (ops : Fees.Operations V) (p : Transition.Projection V O D) (b : Bundle V O)
    (inj : Function.Injective b.key) {i : Nat} {x : Output V O} (h : b.ordinary[i]? = some x) :
    (project ops p b).resolved.ordinary[i]? = some (measure ops x) ∧
    (project ops p b).ordinary[i]? = some x.address ∧
    (project ops p b).outs (b.key i) = some x.raw := by
  refine ⟨?_, ?_, (generated_iff _ inj ..).mpr ⟨i, x, h, rfl, rfl⟩⟩ <;> simp [project, h]

theorem return_alignment (ops : Fees.Operations V) (p : Transition.Projection V O D) (b : Bundle V O) :
    (project ops p b).resolved.collateralReturn = b.collateralReturn.map (measure ops) ∧
    (project ops p b).collateralReturn = b.collateralReturn.map Output.address ∧
    (project ops p b).collateralOuts (b.key b.ordinary.length) = b.collateralReturn.map Output.raw ∧
    (project ops p b).resolved.outputs = balance ops b.collateralReturn.toList := by
  simp [project, returned]

theorem withdrawal_at (ops : Fees.Operations V) (p : Transition.Projection V O D) (b : Bundle V O)
    {i : Nat} {w : Withdrawal} (h : b.withdrawals[i]? = some w) :
    (project ops p b).withdrawals[i]? = some w.network ∧
    (b.withdrawals.map Withdrawal.amount)[i]? = some w.amount := by
  simp [project, h]

theorem totals (ops : Fees.Operations V) (p : Transition.Projection V O D) (b : Bundle V O) :
    (project ops p b).flows.paid = (b.ordinary.map Output.value).foldr ops.add (ops.inject 0) ∧
    (project ops p b).flows.withdrawals = (b.withdrawals.map Withdrawal.amount).sum := by
  simp [project, balance, List.foldr_map]

variable [DecidableEq V]

def step (ops : Fees.Operations V) (pre : Transition.State O D)
    (p : Transition.Projection V O D) (b : Bundle V O) : Option (Transition.State O D) :=
  Resolution.step ops pre (project ops p b)

theorem step_iff (ops : Fees.Operations V) (pre : Transition.State O D)
    (p : Transition.Projection V O D) (b : Bundle V O) (post : Transition.State O D) :
    step ops pre p b = some post ↔
      (∀ k ∈ Resolution.required p.resolved, ∃ o, pre.utxo k = some o) ∧
      Transition.step ops pre
        (project ops { p with resolved :=
          { p.resolved with resolved := Resolution.required p.resolved } } b) = some post :=
  Resolution.step_iff ops pre (project ops p b) post

end NodeSpec.Aligned
