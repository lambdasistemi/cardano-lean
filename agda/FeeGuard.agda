{-# OPTIONS --safe #-}
module FeeGuard where

open import Data.Nat using (ℕ; _≤_; _+_; _*_)
open import Data.Product using (_×_)

fees : ℕ → ℕ → Set → Set → Set → Set → Set → Set → Set
fees minimum paid active nonempty keys balanced threshold accounted = minimum ≤ paid × (active → nonempty × keys × balanced × threshold × accounted)

linearFee : ℕ → ℕ → ℕ → ℕ → Set
linearFee slope fixed bytes paid = slope * bytes + fixed ≤ paid
