{-# OPTIONS --safe #-}
module CapitalGuard where

open import Data.Nat using (ℕ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_)

capital : ℕ → ℕ → ℕ → ℕ → ℕ → Set
capital outputs fees deposits donations amount = outputs + fees + deposits + donations ≡ amount
