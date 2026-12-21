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

import Ledger.Conway.Specification.Certs as Certs
import StakeGuards

module Stake (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Certs govStructure
  module B = StakeGuards
  module V = U txs abs
  open DelegEnv
  open DState

  -- Quantify over all environments and pre-states. No freshness assumption.
  module _ (env : DelegEnv) (st : DState) (c : Credential) (d : Coin) where
    Fresh = c ∉ dom (rewards st)
    Price = PParams.keyDeposit (pparams env)
    Register = ∃ λ after → env ⊢ st ⇀⦇ reg c d ,DELEG⦈ after

    reg-sound : Register → B.registration Fresh Price d
    reg-sound (_ , DELEG-reg p) = p

    reg-complete : B.registration Fresh Price d → Register
    reg-complete p = -, DELEG-reg p

    -- The transition sets zero rewards and preserves both delegation maps.
    reg-state : ∀ {after} → env ⊢ st ⇀⦇ reg c d ,DELEG⦈ after →
      after ≡ ⟦ voteDelegs st , stakeDelegs st , rewards st ∪ˡ ❴ c , 0 ❵ ⟧ᵈ
    reg-state (DELEG-reg _) = refl

    reg-price : V.certDeposit (reg c d) (pparams env) ≡ ❴ CredentialDeposit c , Price ❵
    reg-price = refl

    -- DELEG checks the rewards. The explicit refund check lives in UTXO.
    module _ (deps : Deposits) where
      Empty = (c , 0) ∈ rewards st
      Recorded = (CredentialDeposit c , d) ∈ deps
      Remove = (∃ λ after → env ⊢ st ⇀⦇ dereg c (just d) ,DELEG⦈ after) ×
               V.ValidCertDeposits (pparams env) deps (dereg c (just d) ∷ [])

      retire-state : ∀ {after} → env ⊢ st ⇀⦇ dereg c (just d) ,DELEG⦈ after →
        after ≡ ⟦ voteDelegs st ∣ ❴ c ❵ ᶜ , stakeDelegs st ∣ ❴ c ❵ ᶜ , rewards st ∣ ❴ c ❵ ᶜ ⟧ᵈ
      retire-state (DELEG-dereg _) = refl

      retire-sound : Remove → B.retirement Empty Recorded
      retire-sound ((_ , DELEG-dereg p) , V.dereg q (inj₂ refl) _) = p , q

      retire-complete : B.retirement Empty Recorded → Remove
      retire-complete (p , q) = (-, DELEG-dereg p) , V.dereg q (inj₂ refl) V.[]
