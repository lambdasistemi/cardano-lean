{-# OPTIONS --safe #-}
module ValueGuard where

open import Data.Nat using (ℕ; _∸_)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

value : {V : Set} → (V → V → V) → (ℕ → V) → (V → ℕ) →
  V → V → V → ℕ → ℕ → ℕ → ℕ → ℕ → Set
value add inject coin spent mint paid withdrawals fee donation before after =
  add (add (add spent mint) (inject (before ∸ after))) (inject withdrawals) ≡
  add (add (add paid (inject fee)) (inject (after ∸ before))) (inject donation) ×
  coin mint ≡ 0
