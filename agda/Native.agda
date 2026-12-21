{-# OPTIONS --safe #-}
open import Ledger.Prelude
open import Ledger.Core.Specification.Crypto
open import Ledger.Core.Specification.Epoch
import Ledger.Conway.Specification.Script.Timelock as T

module Native (cs : CryptoStructure) (es : EpochStructure) where

open CryptoStructure cs
open EpochStructure es
open T cs es using (Timelock; RequireSig; RequireTimeStart; RequireTimeExpire;
  RequireAllOf; RequireAnyOf; RequireMOf)

start expire : Slot → Maybe Slot → Bool
start n nothing = false
start n (just l) = ⌊ n ≤? l ⌋
expire n nothing = false
expire n (just r) = ⌊ r ≤? n ⌋

module _ (keys : ℙ KeyHash) (l r : Maybe Slot) where
  mutual
    native : Timelock → Bool
    native (RequireSig k) = ⌊ k ∈? keys ⌋
    native (RequireTimeStart n) = start n l
    native (RequireTimeExpire n) = expire n r
    native (RequireAllOf xs) = every xs
    native (RequireAnyOf xs) = one xs
    native (RequireMOf m xs) = ⌊ m ≤? hits xs ⌋

    every one : List Timelock → Bool
    every [] = true
    every (x ∷ xs) = native x ∧ every xs
    one [] = false
    one (x ∷ xs) = native x ∨ one xs

    hits : List Timelock → ℕ
    hits [] = 0
    hits (x ∷ xs) = if native x then suc (hits xs) else hits xs
