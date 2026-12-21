{-# OPTIONS --safe #-}
module AddressGuard where

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Product using (_×_)
open import Data.Maybe using (Maybe; just)
open import Relation.Binary.PropositionalEquality using (_≡_)

addresses : {O : Set} → (O → Set) → (O → Set) → (O → Maybe ℕ) → Set → Set
addresses present matches attrs withdrawals =
  (∀ o → present o → matches o × (∀ n → attrs o ≡ just n → n ≤ 64)) × withdrawals
