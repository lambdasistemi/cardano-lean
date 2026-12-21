{-# OPTIONS --safe #-}
module OutputGuard where

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Product using (_×_)

outputSize : Set → ℕ → ℕ → Set
outputSize enough valueSize limit = enough × valueSize ≤ limit
