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

end Conway
