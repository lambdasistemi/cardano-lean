import CardanoStake
import StakeGuards
import Bounds
import CardanoInterval
import CardanoTimelock

namespace Conway

open NodeSpec.Payment NodeSpec.Timelock

theorem interval (s : Nat) (lo hi : Option Nat) :
    InInterval s lo hi ↔ Bounds.interval s lo hi := by
  rw [← interval_iff]
  cases lo <;> cases hi <;> simp [validAt, Bounds.interval]

theorem start (c : Context) (n : Nat) :
    Valid c (.start n) ↔ Bounds.start n c.lower c.upper := by
  refine start_iff.trans ⟨?_, ?_⟩
  · rintro ⟨x, bound, ok⟩
    rw [bound]
    exact ok
  · cases h : c.lower with
    | none => exact fun impossible => False.elim impossible
    | some x => exact fun ok => ⟨x, rfl, ok⟩

theorem expire (c : Context) (n : Nat) :
    Valid c (.expire n) ↔ Bounds.expire n c.lower c.upper := by
  refine expire_iff.trans ⟨?_, ?_⟩
  · rintro ⟨x, bound, ok⟩
    rw [bound]
    exact ok
  · cases h : c.upper with
    | none => exact fun impossible => False.elim impossible
    | some x => exact fun ok => ⟨x, rfl, ok⟩

open NodeSpec.Stake

-- Agda has one untagged amount. Explicit registration only takes the exact price.
theorem registration (p d : Nat) (a : Option Account) :
    StakeGuards.registration (a = none) p d ↔
      edit p a (.register d) = some (some ⟨p, 0, none⟩) ∨ (a = none ∧ d = 0) := by
  rw [register_iff]
  simp [StakeGuards.registration, and_or_left]

-- Haskell erases a missing deposit to zero. A legacy registration pays p.
theorem registration_image (p d : Nat) (a : Option Account) :
    StakeGuards.registration (a = none) p d ↔
      ∃ offer : Option Nat, offer.getD 0 = d ∧
        edit p a (.register (offer.getD p)) = some (some ⟨p, 0, none⟩) := by
  rw [registration]
  constructor
  · rintro (ok | ⟨fresh, rfl⟩)
    · exact ⟨some d, rfl, ok⟩
    · exact ⟨none, rfl, register_iff.mpr ⟨fresh, rfl, rfl⟩⟩
  · rintro ⟨_ | n, rfl, ok⟩
    · exact .inr ⟨(register_iff.mp ok).1, rfl⟩
    · exact .inl ok

-- Exact criterion for dropping the extra zero alternative at a given input.
theorem explicit_agreement (p d : Nat) (a : Option Account) :
    (StakeGuards.registration (a = none) p d ↔
      edit p a (.register d) = some (some ⟨p, 0, none⟩)) ↔
      (a = none → d = 0 → p = 0) := by
  rw [registration, register_iff]
  simp only [and_true]
  constructor
  · intro h fresh zero
    exact (h.mp (.inr ⟨fresh, zero⟩)).2.symm.trans zero
  · intro h
    exact ⟨fun | .inl ok => ok
               | .inr ⟨fresh, zero⟩ => ⟨fresh, zero.trans (h fresh zero).symm⟩, Or.inl⟩

-- The two Agda maps refer to one and the same effective account.
theorem retirement (p d : Nat) (a : Option Account) :
    StakeGuards.retirement (∃ x, a = some x ∧ x.rewards = 0)
      (∃ x, a = some x ∧ d = x.deposit) ↔ edit p a (.retire d) = some none := by
  rw [retire_iff]
  cases a <;> simp [StakeGuards.retirement]

end Conway
