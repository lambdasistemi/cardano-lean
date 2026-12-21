namespace NodeSpec.Payment

def validAt (slot : Nat) (lo hi : Option Nat) : Bool :=
  (lo.all (· ≤ slot)) && (hi.all (slot < ·))

inductive InInterval (slot : Nat) : Option Nat → Option Nat → Prop where
  | both {l r} : l ≤ slot → slot < r → InInterval slot (some l) (some r)
  | lower {l} : l ≤ slot → InInterval slot (some l) none
  | upper {r} : slot < r → InInterval slot none (some r)
  | unbounded : InInterval slot none none

theorem interval_iff (slot : Nat) (lo hi : Option Nat) :
    validAt slot lo hi = true ↔ InInterval slot lo hi := by
  cases lo <;> cases hi <;> simp [validAt] <;> constructor
  all_goals first
    | exact fun _ => .unbounded
    | exact fun h => .lower h
    | exact fun h => .upper h
    | exact fun h => .both h.1 h.2
    | intro h; cases h <;> simp_all

end NodeSpec.Payment
