{-# OPTIONS --safe #-}
module DepositGuard where

open import Data.Nat using (ℕ; _+_)
open import Data.Maybe using (Maybe; nothing; just)
open import Relation.Binary.PropositionalEquality using (_≡_)

data Edit : Set where
  keep remove : Edit
  add pool : ℕ → Edit

apply : Edit → Maybe ℕ → Maybe ℕ
apply keep old = old
apply remove old = nothing
apply (add n) nothing = just n
apply (add n) (just m) = just (m + n)
apply (pool n) nothing = just n
apply (pool n) (just m) = just m

deposit : Edit → Maybe ℕ → Maybe ℕ → Set
deposit e prior result = apply e prior ≡ result
