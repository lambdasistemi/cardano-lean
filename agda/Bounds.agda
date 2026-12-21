{-# OPTIONS --safe #-}
module Bounds (Slot : Set) (le lt : Slot → Slot → Set) where

open import Data.Maybe using (Maybe) renaming (just to some; nothing to none)
open import Data.Product using () renaming (_×_ to _∧_)
open import Data.Unit using () renaming (⊤ to True)
open import Data.Empty using () renaming (⊥ to False)

infix 4 _≤_ _<_
_≤_ = le
_<_ = lt

-- The equations below are also the source of lean/Bounds.lean.
interval : Slot → Maybe Slot → Maybe Slot → Set
interval s (some l) (some r) = (l ≤ s) ∧ (s < r)
interval s (some l) none = l ≤ s
interval s none (some r) = s < r
interval s none none = True

start : Slot → Maybe Slot → Maybe Slot → Set
start s (some l) _ = s ≤ l
start s none _ = False

expire : Slot → Maybe Slot → Maybe Slot → Set
expire s _ (some r) = r ≤ s
expire s _ none = False
