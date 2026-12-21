{-# OPTIONS --safe #-}
module ScriptsGuard where

open import Data.Bool using (Bool; true; false)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

scripts : {S : Set} → Bool → Bool → Set → S → S → S → Set
scripts evaluated declared certOK ordinary collateral post =
  (certOK × evaluated ≡ declared × declared ≡ true × post ≡ ordinary) ⊎
  (evaluated ≡ declared × declared ≡ false × post ≡ collateral)
