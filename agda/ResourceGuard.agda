{-# OPTIONS --safe #-}
module ResourceGuard where

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Product using (_×_)

resources : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Set
resources bytes cap memory steps maxMemory maxSteps = bytes ≤ cap × memory ≤ maxMemory × steps ≤ maxSteps
