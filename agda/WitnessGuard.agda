{-# OPTIONS --safe #-}
module WitnessGuard where

open import Ledger.Prelude

witnesses : {H S : Set} → (H → Set) → (H → Set) → (H → Set) → (S → Set) → (S → H) → (S → Set) → Set
witnesses need refs supplied native key valid =
  (∀ s → native s → need (key s) → valid s) ×
  (∀ k → supplied k ⇔ (need k × ¬ refs k))
