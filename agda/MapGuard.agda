{-# OPTIONS --safe #-}
module MapGuard where

open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Nullary using (¬_)

entry : Set → Set → Set → Set → Set
entry kept prior present fresh = (kept × prior) ⊎ (¬ (kept × present) × fresh)
