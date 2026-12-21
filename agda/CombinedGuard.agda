{-# OPTIONS --safe #-}
module CombinedGuard where

open import Data.Product using (_×_)

combined : Set → Set → Set → Set → Set → Set → Set
combined inputs fees preflight treasury resources outputs = inputs × fees × preflight × treasury × resources × outputs
