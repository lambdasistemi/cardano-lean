import CardanoDeposits

namespace NodeSpec.Conservation

variable {V O D : Type} (ops : Fees.Operations V) (value : O → V)

private theorem indices {α : Type} (xs : List α) (start : Nat) :
    ((xs.zipIdx start).map Prod.snd).Nodup := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro h
    obtain ⟨y, mem, eq⟩ := List.mem_map.mp h
    have := List.le_snd_of_mem_zipIdx mem
    change y.2 = start at eq
    omega

theorem generated_balance (commute : ∀ a b c, ops.add a (ops.add b c) = ops.add b (ops.add a c))
    (key : Nat → Nat) (inj : Function.Injective key) (xs : List (Aligned.Output V O))
    (keys : List Nat) (cover : ∀ k, Aligned.generated key xs k ≠ none → k ∈ keys)
    (faithful : ∀ x ∈ xs, value x.raw = x.value) :
    Funding.balance ops value (Funding.entries (Aligned.generated key xs) keys) =
      Aligned.balance ops xs := by
  let rows := xs.zipIdx.map fun x => (key x.2, x.1.raw)
  have unique : (rows.map Prod.fst).Nodup := by
    change (xs.zipIdx.map (fun x => (key x.2, x.1.raw)) |>.map Prod.fst).Nodup
    rw [List.map_map]
    have h := indices xs 0
    rw [List.Nodup, List.pairwise_map] at h ⊢
    exact h.imp fun ne eq => ne (inj eq)
  have membership : ∀ k o, (k, o) ∈ rows ↔ k ∈ keys ∧ Aligned.generated key xs k = some o := by
    intro k o
    rw [and_iff_right_of_imp (fun h => cover k (by rw [h]; simp)), Aligned.generated_iff key inj]
    constructor
    · intro h
      obtain ⟨⟨x, i⟩, h, eq⟩ := List.mem_map.mp h
      exact ⟨i, x, List.mk_mem_zipIdx_iff_getElem?.mp h, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2⟩
    · rintro ⟨i, x, h, rfl, rfl⟩
      exact List.mem_map.mpr ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.mpr h, rfl⟩
  rw [Funding.balance_eq ops value commute _ _ rows unique membership]
  have values : rows.map (fun x => value x.2) = xs.map Aligned.Output.value := by
    unfold rows
    rw [List.map_map]
    calc
      _ = (xs.zipIdx.map Prod.fst).map Aligned.Output.value := by
        rw [List.map_map]
        exact List.map_congr_left fun x h => faithful _ (List.fst_mem_of_mem_zipIdx h)
      _ = _ := by rw [List.zipIdx_map_fst]
  rw [Funding.balance, values, List.foldr_map]
  rfl

theorem return_balance (commute : ∀ a b c, ops.add a (ops.add b c) = ops.add b (ops.add a c))
    (b : Aligned.Bundle V O) (keys : List Nat)
    (cover : ∀ k, Aligned.returned b k ≠ none → k ∈ keys)
    (faithful : ∀ x, b.collateralReturn = some x → value x.raw = x.value) :
    Funding.balance ops value (Funding.entries (Aligned.returned b) keys) =
      Aligned.balance ops b.collateralReturn.toList := by
  let rows := b.collateralReturn.toList.map fun x => (b.key b.ordinary.length, x.raw)
  have unique : (rows.map Prod.fst).Nodup := by
    cases h : b.collateralReturn <;> simp [rows, h]
  have membership : ∀ k o, (k, o) ∈ rows ↔ k ∈ keys ∧ Aligned.returned b k = some o := by
    intro k o
    rw [and_iff_right_of_imp (fun h => cover k (by rw [h]; simp)), Aligned.returned_iff]
    cases h : b.collateralReturn <;> simp [rows, h, eq_comm]
  rw [Funding.balance_eq ops value commute _ _ rows unique membership]
  cases h : b.collateralReturn with
  | none => simp [rows, h, Funding.balance, Aligned.balance]
  | some x => simp [rows, h, Funding.balance, Aligned.balance, faithful x h]

structure Laws (ops : Fees.Operations V) : Prop where
  commute : ∀ a b c, ops.add a (ops.add b c) = ops.add b (ops.add a c)
  plus : ∀ a b, ops.coin (ops.add a b) = ops.coin a + ops.coin b
  inject : ∀ n, ops.coin (ops.inject n) = n

/-- Coin on a finite observation domain, counting each key once. -/
def coins (old : Map.Lookup Nat O) (keys : List Nat) : Nat :=
  ops.coin (Funding.balance ops value (Funding.entries old keys))

def capital (total : D → Nat) (keys : List Nat) (s : Transition.State O D) : Nat :=
  coins ops value s.utxo keys + s.fees + total s.deposits + s.donations

private def sumAt (old : Map.Lookup Nat O) (keys : List Nat) : Nat :=
  (keys.map fun k => ((old k).map fun o => ops.coin (value o)).getD 0).sum

private theorem sum_eq (laws : Laws ops) (old : Map.Lookup Nat O) (keys : List Nat) :
    coins ops value old keys = sumAt ops value old keys.eraseDups := by
  unfold coins Funding.entries sumAt
  induction keys.eraseDups with
  | nil => simp [Funding.balance, laws.inject]
  | cons k ks ih =>
    cases h : old k <;> simp [h, Funding.balance, laws.plus] at ih ⊢ <;> exact ih

private theorem partition (old generated : Map.Lookup Nat O) (spent keys : List Nat)
    (fresh : ∀ k, k ∉ spent → old k ≠ none → generated k = none) :
    sumAt ops value (Map.update old spent.contains generated) keys +
      sumAt ops value old (keys.filter spent.contains) =
    sumAt ops value old keys + sumAt ops value generated keys := by
  unfold sumAt
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : k ∈ spent
    · simp [Map.update, h] at ih ⊢
      omega
    · cases e : old k with
      | none =>
        simp [Map.update, h, e] at ih ⊢
        omega
      | some o =>
        have g := fresh k h (by simp [e])
        simp [Map.update, h, e, g] at ih ⊢
        omega

theorem update (laws : Laws ops) (old generated : Map.Lookup Nat O) (spent keys : List Nat)
    (cover : spent ⊆ keys)
    (fresh : ∀ k, k ∉ spent → old k ≠ none → generated k = none) :
    coins ops value (Map.update old spent.contains generated) keys + coins ops value old spent =
      coins ops value old keys + coins ops value generated keys := by
  let selected := keys.eraseDups.filter spent.contains
  have unique : selected.Nodup := (Inputs.distinctKeys keys).filter _
  have mem : ∀ k, k ∈ selected ↔ k ∈ spent := by
    intro k
    simp [selected, and_iff_right_of_imp (fun h => cover h)]
  have perm : spent.eraseDups.Perm selected := by
    apply Funding.reorder (Inputs.distinctKeys spent) unique
    intro k
    rw [List.mem_eraseDups, mem]
  have eq : sumAt ops value old spent.eraseDups = sumAt ops value old selected := by
    unfold sumAt
    rw [List.sum_eq_foldr, List.sum_eq_foldr]
    exact (perm.map _).foldr_eq' (fun a _ b _ c => by omega) _
  simp only [sum_eq ops value laws, eq]
  exact partition ops value old generated spent _ fresh

/-- Coverage and freshness for the selected branch. Generated keys may reuse a removed key. -/
structure Represents (old : Map.Lookup Nat O) (keys spent : List Nat)
    (generated : Map.Lookup Nat O) : Prop where
  oldKeys : ∀ k, old k ≠ none → k ∈ keys
  newKeys : ∀ k, generated k ≠ none → k ∈ keys
  fresh : ∀ k, k ∉ spent → old k ≠ none → generated k = none

theorem covered {old generated : Map.Lookup Nat O} {keys spent : List Nat}
    (repr : Represents old keys spent generated) (k : Nat)
    (live : Map.update old spent.contains generated k ≠ none) : k ∈ keys := by
  cases h : old k with
  | none => exact repr.newKeys k (by rwa [Map.absent _ _ h] at live)
  | some _ => exact repr.oldKeys k (by simp [h])

variable [DecidableEq V]

theorem ordinary (laws : Laws ops) (keyLock : O → Bool) (total : D → Nat)
    {pre post : Transition.State O D} {p : Transition.Projection V O D} {b : Aligned.Bundle V O}
    (ok : Deposits.step ops value keyLock total pre p b = some post)
    (valid : p.declared = true) (keys : List Nat)
    (repr : Represents pre.utxo keys p.resolved.spending
      (Aligned.generated b.key b.ordinary))
    (inj : Function.Injective b.key) (faithful : ∀ x ∈ b.ordinary, value x.raw = x.value) :
    capital ops value total keys post =
      capital ops value total keys pre + (b.withdrawals.map Aligned.Withdrawal.amount).sum := by
  obtain ⟨⟨_, _, eq, mint⟩, branch⟩ :=
    (Transition.step_iff ..).mp ((Deposits.step_iff ..).mp ok).2
  have cover : p.resolved.spending ⊆ keys := by
    intro k h
    obtain ⟨o, ho⟩ := ((Deposits.step_iff ..).mp ok).1 k (by simp [Resolution.required, h])
    exact repr.oldKeys k (by simp [ho])
  have move := update ops value laws _ _ _ _ cover repr.fresh
  have generated := congrArg ops.coin
    (generated_balance ops value laws.commute b.key inj b.ordinary keys repr.newKeys faithful)
  change coins ops value _ keys = _ at generated
  rw [generated] at move
  have projected := congrArg ops.coin eq
  simp only [Value.consumed, Value.produced, laws.plus, laws.inject, mint] at projected
  change coins ops value pre.utxo p.resolved.spending + 0 +
      (total pre.deposits - total p.updated) + (b.withdrawals.map Aligned.Withdrawal.amount).sum =
    ops.coin (Aligned.balance ops b.ordinary) + p.resolved.fee +
      (total p.updated - total pre.deposits) + p.flows.donation at projected
  rcases (Map.step_iff ..).mp branch with ⟨_, _, _, rfl⟩ | ⟨_, h, _⟩
  · change coins ops value (Map.update pre.utxo p.resolved.spending.contains
        (Aligned.generated b.key b.ordinary)) keys + (pre.fees + p.resolved.fee) +
        total p.updated + (pre.donations + p.flows.donation) = _
    unfold capital
    omega
  · exact False.elim (Bool.noConfusion (valid.symm.trans h))

theorem collateral (laws : Laws ops) (keyLock : O → Bool) (total : D → Nat)
    {pre post : Transition.State O D} {p : Transition.Projection V O D} {b : Aligned.Bundle V O}
    (ok : Deposits.step ops value keyLock total pre p b = some post)
    (invalid : p.declared = false) (active : p.resolved.redeemerCount ≠ 0) (keys : List Nat)
    (repr : Represents pre.utxo keys p.resolved.collateral
      (Aligned.returned b))
    (faithful : ∀ x, b.collateralReturn = some x → value x.raw = x.value) :
    capital ops value total keys post = capital ops value total keys pre := by
  obtain ⟨⟨⟨_, fee, _⟩, _⟩, branch⟩ :=
    (Transition.step_iff ..).mp ((Deposits.step_iff ..).mp ok).2
  have cover : p.resolved.collateral ⊆ keys := by
    intro k h
    obtain ⟨o, ho⟩ := ((Deposits.step_iff ..).mp ok).1 k (by simp [Resolution.required, h])
    exact repr.oldKeys k (by simp [ho])
  have move := update ops value laws _ _ _ _ cover repr.fresh
  have generated := congrArg ops.coin
    (return_balance ops value laws.commute b keys repr.newKeys faithful)
  change coins ops value _ keys = _ at generated
  rw [generated] at move
  have balanced := (fee.2 active).2.2.1
  unfold Fees.balanced at balanced
  have projected := congrArg ops.coin balanced
  rw [laws.plus, laws.inject] at projected
  let charge := coins ops value pre.utxo p.resolved.collateral -
    ops.coin (Aligned.balance ops b.collateralReturn.toList)
  change coins ops value pre.utxo p.resolved.collateral =
    ops.coin (Aligned.balance ops b.collateralReturn.toList) + charge at projected
  rcases (Map.step_iff ..).mp branch with ⟨_, _, h, _⟩ | ⟨_, _, rfl⟩
  · exact False.elim (Bool.noConfusion (invalid.symm.trans h))
  · change coins ops value (Map.update pre.utxo p.resolved.collateral.contains
        (Aligned.returned b)) keys + (pre.fees + charge) + total pre.deposits + pre.donations = _
    unfold capital
    omega

/-- Exact pot decomposition, including collisions, without balance or coverage hypotheses. -/
theorem branches (keyLock : O → Bool) (total : D → Nat)
    {pre post : Transition.State O D} {p : Transition.Projection V O D} {b : Aligned.Bundle V O}
    (ok : Deposits.step ops value keyLock total pre p b = some post) (keys : List Nat) :
    (p.declared = true ∧
      coins ops value (Map.update pre.utxo p.resolved.spending.contains
        (Aligned.generated b.key b.ordinary)) keys + (pre.fees + p.resolved.fee) +
        total p.updated + (pre.donations + p.flows.donation) = capital ops value total keys post) ∨
    (p.declared = false ∧
      coins ops value (Map.update pre.utxo p.resolved.collateral.contains
        (Aligned.returned b)) keys + (pre.fees +
          (coins ops value pre.utxo p.resolved.collateral -
            ops.coin (Aligned.balance ops b.collateralReturn.toList))) +
        total pre.deposits + pre.donations = capital ops value total keys post) := by
  have branch := ((Transition.step_iff ..).mp ((Deposits.step_iff ..).mp ok).2).2
  rcases (Map.step_iff ..).mp branch with ⟨_, _, h, rfl⟩ | ⟨_, h, rfl⟩
  · exact .inl ⟨h, rfl⟩
  · exact .inr ⟨h, rfl⟩

end NodeSpec.Conservation
