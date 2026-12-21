{-# OPTIONS --safe #-}
module InputsGuard where

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Product using (_×_)

inputs : Set → Set → Set → Set → ℕ → ℕ → Set
inputs nonempty spending references collateral count limit = nonempty × spending × references × collateral × count ≤ limit
