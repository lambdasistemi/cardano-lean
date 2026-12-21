import CardanoTransition

namespace NodeSpec.Resolution

variable {V O D : Type}

def required (r : UTXO.Resolved V) : List Nat :=
  r.spending ++ r.references ++ r.collateral

def found (old : Map.Lookup Nat O) (r : UTXO.Resolved V) : List Nat :=
  (required r).filter fun k => (old k).isSome

theorem found_iff (old : Map.Lookup Nat O) (r : UTXO.Resolved V) (k : Nat) :
    k ∈ found old r ↔ k ∈ required r ∧ ∃ o, old k = some o := by
  simp only [found, List.mem_filter, Option.isSome_iff_exists]

def resolve (pre : Transition.State O D) (p : Transition.Projection V O D) :
    Transition.Projection V O D :=
  { p with resolved := { p.resolved with resolved := found pre.utxo p.resolved } }

variable [DecidableEq V]

def step (ops : Fees.Operations V) (pre : Transition.State O D)
    (p : Transition.Projection V O D) : Option (Transition.State O D) :=
  Transition.step ops pre (resolve pre p)

theorem step_iff (ops : Fees.Operations V) (pre : Transition.State O D)
    (p : Transition.Projection V O D) (post : Transition.State O D) :
    step ops pre p = some post ↔
      (∀ k ∈ required p.resolved, ∃ o, pre.utxo k = some o) ∧
        Transition.step ops pre
          { p with resolved := { p.resolved with resolved := required p.resolved } } = some post := by
  have membership : (∀ k ∈ required p.resolved, k ∈ found pre.utxo p.resolved) ↔
      (∀ k ∈ required p.resolved, ∃ o, pre.utxo k = some o) :=
    ⟨fun h k hk => ((found_iff ..).mp (h k hk)).2, fun h k hk => (found_iff ..).mpr ⟨hk, h k hk⟩⟩
  rw [← membership, step, Transition.step_iff, Transition.step_iff]
  constructor
  · rintro ⟨⟨⟨⟨ne, mem, card⟩, rest⟩, other⟩, branch⟩
    exact ⟨mem, ⟨⟨⟨ne, fun _ h => h, card⟩, rest⟩, other⟩, branch⟩
  · rintro ⟨mem, ⟨⟨⟨ne, _, card⟩, rest⟩, other⟩, branch⟩
    exact ⟨⟨⟨⟨ne, mem, card⟩, rest⟩, other⟩, branch⟩

theorem agrees (ops : Fees.Operations V) (pre : Transition.State O D)
    (p : Transition.Projection V O D)
    (aligned : ∀ k ∈ required p.resolved, k ∈ p.resolved.resolved ↔ ∃ o, pre.utxo k = some o) :
    step ops pre p = Transition.step ops pre p := by
  have membership : (∀ k ∈ required p.resolved, k ∈ found pre.utxo p.resolved) ↔
      (∀ k ∈ required p.resolved, k ∈ p.resolved.resolved) :=
    ⟨fun h k hk => (aligned k hk).mpr ((found_iff ..).mp (h k hk)).2,
     fun h k hk => (found_iff ..).mpr ⟨hk, (aligned k hk).mp (h k hk)⟩⟩
  unfold required at membership
  apply Option.ext
  intro post
  simp only [step, resolve, Transition.step_iff, UTXO.Conditions, membership,
    Transition.changes, UTXO.Resolved.feeInputs]

end NodeSpec.Resolution
