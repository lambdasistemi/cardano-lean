{-# OPTIONS --safe #-}
module PreflightGuard where

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)

preflight : Set → ℕ → ℕ → Set → Set → Set
preflight interval bytes limit absent matching = interval × bytes ≤ limit × (absent ⊎ matching)
