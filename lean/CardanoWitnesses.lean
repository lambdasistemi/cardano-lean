import CardanoTimelock

namespace NodeSpec.Timelock

abbrev Witnesses := List (Nat × Script)

/-- All phase-one scripts in the union of witnesses and references. -/
def NativeValid (c : Context) (need : List Nat) (scripts : Witnesses) : Prop :=
  ∀ w ∈ scripts, w.1 ∈ need → Valid c w.2

/-- Hash sets include both phases. References discharge only coverage. -/
def Coverage (need refs supplied : List Nat) : Prop :=
  ∀ k, k ∈ supplied ↔ k ∈ need ∧ k ∉ refs

def checkScripts (c : Context) (need refs supplied : List Nat) (scripts : Witnesses) : Bool :=
  scripts.all (fun w => !need.contains w.1 || eval c w.2) &&
  need.all (fun k => refs.contains k || supplied.contains k) &&
  supplied.all (fun k => need.contains k && !refs.contains k)

theorem checkScripts_iff (c : Context) (need refs supplied : List Nat) (scripts : Witnesses) :
    checkScripts c need refs supplied scripts = true ↔
      NativeValid c need scripts ∧ Coverage need refs supplied := by
  simp only [checkScripts, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, eval_iff]
  constructor
  · rintro ⟨⟨ok, cover⟩, exactKeys⟩
    exact ⟨fun w hw hn => (ok w hw).resolve_left (fun h => h hn),
      fun k => ⟨exactKeys k, fun h => (cover k h.1).resolve_left h.2⟩⟩
  · rintro ⟨ok, cov⟩
    refine ⟨⟨?_, ?_⟩, fun k => (cov k).mp⟩
    · intro w hw
      by_cases h : w.1 ∈ need
      · exact .inr (ok w hw h)
      · exact .inl h
    · intro k hk
      by_cases h : k ∈ refs
      · exact .inl h
      · exact .inr ((cov k).mpr ⟨hk, h⟩)

/-- No references and every witness is native with its projected hash. -/
def authorize (c : Context) (need : List Nat) (ws : Witnesses) : Bool :=
  need.all (fun k => (ws.map Prod.fst).contains k) &&
  ws.all (fun w => need.contains w.1 && eval c w.2)

def Policies (c : Context) (need : List Nat) (ws : Witnesses) : Prop :=
  (∀ k ∈ need, ∃ t, (k,t) ∈ ws) ∧ (∀ w ∈ ws, w.1 ∈ need ∧ Valid c w.2)

private theorem projected {k : Nat} {ws : Witnesses} :
    k ∈ ws.map Prod.fst ↔ ∃ t, (k,t) ∈ ws := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨j,t⟩, h, rfl⟩
    exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    exact ⟨(k,t),h,rfl⟩

theorem authorize_iff {c : Context} {need : List Nat} {ws : Witnesses} :
    authorize c need ws = true ↔ Policies c need ws := by
  simp only [authorize, Policies, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, projected, eval_iff]

theorem authorize_specialization (c : Context) (need : List Nat) (ws : Witnesses) :
    authorize c need ws = true ↔ checkScripts c need [] (ws.map Prod.fst) ws = true := by
  rw [authorize_iff, checkScripts_iff]
  constructor
  · rintro ⟨cover, ok⟩
    refine ⟨fun w hw _ => (ok w hw).2, fun k => ⟨?_, fun h => projected.mpr (cover k h.1)⟩⟩
    intro hk
    obtain ⟨t, ht⟩ := projected.mp hk
    exact ⟨(ok (k,t) ht).1, List.not_mem_nil⟩
  · rintro ⟨ok, cov⟩
    refine ⟨fun k hk => projected.mp ((cov k).mpr ⟨hk, List.not_mem_nil⟩), ?_⟩
    intro w hw
    have h := ((cov w.1).mp (List.mem_map_of_mem hw)).1
    exact ⟨h, ok w hw h⟩

end NodeSpec.Timelock
