{-# OPTIONS --safe #-}
module Correspondence where

open import Ledger.Prelude
open import Ledger.Core.Specification.Crypto
open import Ledger.Core.Specification.Epoch
open import Ledger.Conway.Specification.Abstract
open import Ledger.Conway.Specification.Transaction
import Ledger.Conway.Specification.Utxo as U
import Ledger.Conway.Specification.Script.Timelock as T
import Data.Maybe.Relation.Unary.Any as M
import Bounds
import Data.Nat as Nat

-- Resolve the slot order abstractly, then check the concrete ledger instance.
module Slots (es : EpochStructure) where
  open EpochStructure es
  le lt : Slot → Slot → Set
  le = _≤_
  lt = _<_
  module Rules = Bounds Slot le lt

module Natural (g : GlobalConstants) where
  module S = Slots (GlobalConstants.ℕEpochStructure g)

  inclusive : S.le ≡ Nat._≤_
  inclusive = refl

  strict : S.lt ≡ Nat._<_
  strict = refl

module Membership (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open U txs abs using (inInterval; both; lower; upper; none)
  module B = Slots.Rules epochStructure

  sound : ∀ {s l r} → inInterval s (l , r) → B.interval s l r
  sound (both p) = p
  sound (lower p) = p
  sound (upper p) = p
  sound none = tt

  complete : ∀ {s l r} → B.interval s l r → inInterval s (l , r)
  complete {l = just _}  {just _}  p = both p
  complete {l = just _}  {nothing} p = lower p
  complete {l = nothing} {just _}  p = upper p
  complete {l = nothing} {nothing} _ = none

module Locks (cs : CryptoStructure) (es : EpochStructure) where
  open CryptoStructure cs
  open EpochStructure es
  open T cs es
  module B = Slots.Rules es

  start-sound : ∀ {k s l r} → evalTimelock k (l , r) (RequireTimeStart s) → B.start s l r
  start-sound (evalTSt (M.just p)) = p

  start-complete : ∀ {k s l r} → B.start s l r → evalTimelock k (l , r) (RequireTimeStart s)
  start-complete {l = just _} p = evalTSt (M.just p)
  start-complete {l = nothing} ()

  expire-sound : ∀ {k s l r} → evalTimelock k (l , r) (RequireTimeExpire s) → B.expire s l r
  expire-sound (evalTEx (M.just p)) = p

  expire-complete : ∀ {k s l r} → B.expire s l r → evalTimelock k (l , r) (RequireTimeExpire s)
  expire-complete {r = just _} p = evalTEx (M.just p)
  expire-complete {r = nothing} ()
