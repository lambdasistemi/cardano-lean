{-# OPTIONS --safe #-}
module FundingGuard where

open import Data.Product using (_×_)

funding : Set → Set → Set
funding selected prior = selected × prior
