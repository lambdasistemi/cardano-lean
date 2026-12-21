{-# OPTIONS --safe #-}
module GeneratedGuard where

open import Data.Nat using (ℕ; suc)
open import Data.Product using (∃; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

generated : {K : Set} → (ℕ → K) → K → (ℕ → Set) → Set
generated key k indexed = ∃ λ i → k ≡ key i × indexed i
