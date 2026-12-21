{-# OPTIONS --safe #-}
module MinCoinGuard where

open import Data.Nat using (ℕ; _+_; _*_)

minCoin : ℕ → ℕ → (ℕ → Set) → Set
minCoin bytes price accepts = accepts ((160 + bytes) * price)
