{-# OPTIONS --safe #-}
module TreasuryGuard where

open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

treasury : ℕ → Maybe ℕ → Set
treasury localAmount declared = declared ≡ nothing ⊎ declared ≡ just localAmount
