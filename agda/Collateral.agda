{-# OPTIONS --safe #-}
module Collateral where

open import Data.Nat using (ℕ; _+_; _*_; _≤_)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)

collateral : ℕ → ℕ → ℕ → Set
collateral fee percent charge = fee * percent ≤ charge * 100

settlement : ℕ → ℕ → ℕ → Maybe ℕ → Set
settlement inputs refund charge declared = inputs ≡ refund + charge × (declared ≡ nothing ⊎ declared ≡ just charge)
