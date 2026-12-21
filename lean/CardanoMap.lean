import CardanoScripts

namespace NodeSpec.Map

abbrev Lookup (K O : Type) := K → Option O

variable {K O D : Type}

/-- Remove spent keys first. Prefer each surviving entry on a collision. -/
def update (old : Lookup K O) (spent : K → Bool) (generated : Lookup K O) : Lookup K O :=
  fun k => if spent k then generated k else (old k).or (generated k)

theorem entry_iff (old : Lookup K O) (spent : K → Bool) (generated : Lookup K O)
    (k : K) (o : O) :
    update old spent generated k = some o ↔
      (spent k = false ∧ old k = some o) ∨
      (¬ (spent k = false ∧ old k ≠ none) ∧ generated k = some o) := by
  cases h : spent k <;> cases p : old k <;> simp [update, h, p]

theorem preserved {old : Lookup K O} {spent : K → Bool} (generated : Lookup K O)
    {k : K} {o : O} (keep : spent k = false) (prior : old k = some o) :
    update old spent generated k = some o :=
  (entry_iff ..).2 (.inl ⟨keep, prior⟩)

theorem removed (old : Lookup K O) {spent : K → Bool} (generated : Lookup K O)
    {k : K} (remove : spent k = true) :
    update old spent generated k = generated k := by
  simp [update, remove]

theorem absent {old : Lookup K O} (spent : K → Bool) (generated : Lookup K O)
    {k : K} (missing : old k = none) :
    update old spent generated k = generated k := by
  simp [update, missing]

theorem none_iff (old : Lookup K O) (spent : K → Bool) (generated : Lookup K O) (k : K) :
    update old spent generated k = none ↔
      (spent k = true ∨ old k = none) ∧ generated k = none := by
  cases h : spent k <;> cases p : old k <;> simp [update, h, p]

structure Changes (K O D : Type) where
  spending : K → Bool
  collateral : K → Bool
  outs : Lookup K O
  collateralOuts : Lookup K O
  updated : D
  fee : Nat
  charge : Nat
  donation : Nat

def effects (old : Lookup K O) (c : Changes K O D) : Scripts.Effects (Lookup K O) D :=
  ⟨update old c.spending c.outs, update old c.collateral c.collateralOuts,
    c.updated, c.fee, c.charge, c.donation⟩

def step (pre : Scripts.State (Lookup K O) D) (c : Changes K O D)
    (evaluated declared certOK : Bool) : Option (Scripts.State (Lookup K O) D) :=
  Scripts.step pre (effects pre.utxo c) evaluated declared certOK

theorem step_iff (pre : Scripts.State (Lookup K O) D) (c : Changes K O D)
    (evaluated declared certOK : Bool) (post : Scripts.State (Lookup K O) D) :
    step pre c evaluated declared certOK = some post ↔
      (certOK = true ∧ evaluated = declared ∧ declared = true ∧
        post = ⟨update pre.utxo c.spending c.outs, pre.fees + c.fee, c.updated,
          pre.donations + c.donation⟩) ∨
      (evaluated = declared ∧ declared = false ∧
        post = ⟨update pre.utxo c.collateral c.collateralOuts, pre.fees + c.charge,
          pre.deposits, pre.donations⟩) :=
  Scripts.step_iff pre (effects pre.utxo c) evaluated declared certOK post


/-- The declared branch fixes the post-state whenever the transition exists. -/
theorem target {pre : Scripts.State (Lookup K O) D} {c : Changes K O D}
    {evaluated declared certOK : Bool} {post : Scripts.State (Lookup K O) D}
    (h : step pre c evaluated declared certOK = some post) :
    post = if declared then Scripts.ordinary pre (effects pre.utxo c)
      else Scripts.collateral pre (effects pre.utxo c) := by
  rcases (step_iff ..).mp h with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rfl

theorem deterministic {pre : Scripts.State (Lookup K O) D} {c : Changes K O D}
    {declared evaluated₁ evaluated₂ certOK₁ certOK₂ : Bool}
    {a b : Scripts.State (Lookup K O) D}
    (ha : step pre c evaluated₁ declared certOK₁ = some a)
    (hb : step pre c evaluated₂ declared certOK₂ = some b) : a = b :=
  (target ha).trans (target hb).symm

end NodeSpec.Map
