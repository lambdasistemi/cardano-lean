{-# OPTIONS --safe #-}
module StakeGuards where

open import Data.Nat using (ℕ)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

registration : Set → ℕ → ℕ → Set
registration fresh p d = fresh × (d ≡ p ⊎ d ≡ 0)

retirement : Set → Set → Set
retirement empty recorded = empty × recorded

delegation : Set → Set → ℕ → ℕ → Set
delegation fresh present p d = (fresh → d ≡ p) × (present → d ≡ 0)
