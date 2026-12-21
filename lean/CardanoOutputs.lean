import CardanoMinCoin

namespace NodeSpec.Outputs

/-- Two independent size measures, with the amount of coin at this index. -/
structure Output where
  bytes : Nat
  valueSize : Nat
  coin : Nat

def check (price maxValSize : Nat) (o : Output) : Bool :=
  MinCoin.check o.bytes price o.coin && decide (o.valueSize ≤ maxValSize)

def Meets (price maxValSize : Nat) (o : Output) : Prop :=
  MinCoin.minimum o.bytes price ≤ o.coin ∧ o.valueSize ≤ maxValSize

theorem check_iff (price maxValSize : Nat) (o : Output) :
    check price maxValSize o = true ↔ Meets price maxValSize o := by
  simp only [check, Meets, Bool.and_eq_true, MinCoin.check_iff, decide_eq_true_eq]

def checkAll (price maxValSize : Nat) (ordinary : List Output)
    (collateralReturn : Option Output) : Bool :=
  (ordinary ++ collateralReturn.toList).all (check price maxValSize)

theorem checkAll_iff (price maxValSize : Nat) (ordinary : List Output)
    (collateralReturn : Option Output) :
    checkAll price maxValSize ordinary collateralReturn = true ↔
      (∀ o ∈ ordinary, Meets price maxValSize o) ∧
      (∀ o, collateralReturn = some o → Meets price maxValSize o) := by
  simp only [checkAll, List.all_eq_true, List.mem_append, Option.mem_toList, check_iff]
  constructor
  · intro h
    exact ⟨fun o ho => h o (.inl ho), fun o ho => h o (.inr ho)⟩
  · rintro ⟨left, right⟩ o (ho | ho)
    · exact left o ho
    · exact right o ho

end NodeSpec.Outputs
