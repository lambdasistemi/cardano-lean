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

  open import Data.List.Relation.Unary.Any using (here; there)

  data Special : Set where
    abstain noConfidence : Special

  target : Special → VDeleg
  target abstain = vDelegAbstain
  target noConfidence = vDelegNoConfidence

  module _ (env : DelegEnv) (st : DState) (c : Credential) (d : Coin) (v : Special) where
    cert = delegate c (just (target v)) nothing d
    Present = c ∈ dom (rewards st)
    Step = ∃ λ after → env ⊢ st ⇀⦇ cert ,DELEG⦈ after

    delegate-sound : Step → B.delegation (c ∉ dom (rewards st)) Present (PParams.keyDeposit (pparams env)) d
    delegate-sound (_ , DELEG-delegate (f , p , _)) = f , p

    allowed : (w : Special) → just (target w) ∈ mapˢ (just ∘ vDelegCredential) (delegatees env) ∪
      fromList (nothing ∷ just vDelegAbstain ∷ just vDelegNoConfidence ∷ [])
    allowed abstain = Equivalence.to ∈-∪ (inj₂ (Equivalence.to ∈-fromList (there (here refl))))
    allowed noConfidence = Equivalence.to ∈-∪ (inj₂ (Equivalence.to ∈-fromList (there (there (here refl)))))

    delegate-complete : B.delegation (c ∉ dom (rewards st)) Present (PParams.keyDeposit (pparams env)) d → Step
    delegate-complete (f , p) = -, DELEG-delegate
      (f , p , allowed v , Equivalence.to ∈-∪ (inj₂ (Equivalence.to ∈-singleton refl)))

    delegate-state : ∀ {after} → env ⊢ st ⇀⦇ cert ,DELEG⦈ after →
      after ≡ ⟦ insert (voteDelegs st) c (target v) , stakeDelegs st , rewards st ∪ˡ ❴ c , 0 ❵ ⟧ᵈ
    delegate-state (DELEG-delegate _) = refl

    delegate-deposits : ∀ deps → V.updateCertDeposits (pparams env) (cert ∷ []) deps ≡
      deps ∪⁺ ❴ CredentialDeposit c , d ❵
    delegate-deposits _ = refl

    delegate-valid : ∀ deps → V.ValidCertDeposits (pparams env) deps (cert ∷ [])
    delegate-valid _ = V.delegate V.[]

    vote-written : ∀ {after} → env ⊢ st ⇀⦇ cert ,DELEG⦈ after →
      (c , target v) ∈ voteDelegs after
    vote-written (DELEG-delegate _) =
      Equivalence.to ∈-∪ (inj₁ (Equivalence.to ∈-singleton refl))

    rewards-kept : ∀ {after} {r : Coin} → env ⊢ st ⇀⦇ cert ,DELEG⦈ after →
      (c , r) ∈ rewards st → (c , r) ∈ rewards after
    rewards-kept (DELEG-delegate _) h = Equivalence.to ∈-∪ (inj₁ h)

    rewards-created : ∀ {after} → env ⊢ st ⇀⦇ cert ,DELEG⦈ after →
      c ∉ dom (rewards st) → (c , 0) ∈ rewards after
    rewards-created (DELEG-delegate _) h = Equivalence.to ∈-∪
      (inj₂ (Equivalence.to ∈-filter (h , Equivalence.to ∈-singleton refl)))

    module _ (deps : Deposits) where
      key = CredentialDeposit c
      delta : Deposits
      delta = ❴ key , d ❵
      added : (key , d) ∈ delta
      added = Equivalence.to ∈-singleton refl

      -- The lookup argument comes from the union of the two domains.
      value : ∀ {old : Coin} → ((key , old) ∈ deps ⊎ (key ∉ dom deps × old ≡ 0)) →
        (h : key ∈ dom deps ∪ dom delta) → ∥ deps ∪⁺ delta ∥ h ≡ old +ℕ d
      value prior h with key ∈? dom deps | key ∈? dom delta
      ... | _ | no missing = ⊥-elim (missing (Equivalence.to dom∈ (d , added)))
      ... | yes l | yes r with prior
      ...   | inj₁ m = cong₂ _+ℕ_ (∈-lookup deps key l m) (∈-lookup delta key r added)
      ...   | inj₂ (absent , _) = ⊥-elim (absent l)
      value prior h | no l | yes r with prior
      ...   | inj₁ m = ⊥-elim (l (Equivalence.to dom∈ (_ , m)))
      ...   | inj₂ (_ , refl) = ∈-lookup delta key r added

      deposit-written : ∀ {old : Coin} → ((key , old) ∈ deps ⊎ (key ∉ dom deps × old ≡ 0)) →
        (key , old +ℕ d) ∈ V.updateCertDeposits (pparams env) (cert ∷ []) deps
      deposit-written prior with Equivalence.from ∈-map
        (incl-set-proj₁⊇ {X = dom deps ∪ dom delta}
          (Equivalence.to ∈-∪ (inj₂ (Equivalence.to dom∈ (d , added)))))
      ... | (_ , h) , refl , mem = Equivalence.to ∈-map
        ((_ , h) , cong (key ,_) (sym (value prior h)) , mem)

import Collateral

module Minimum (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  module V = U txs abs
  module B = Collateral

  module _ (pp : PParams) (tx : Tx) (utxo : UTxO) where
    open Tx tx
    open TxBody body
    charge = V.collateralFees body utxo
    percent = PParams.collateralPercentage pp

    Other = All (λ (addr , _) → isVKeyAddr addr) (range (utxo ∣ collateralInputs))
          × V.collateralBalance body utxo
          × totalCollateral ~ just charge
          × collateralInputs ≢ ∅

    minimum-sound : V.collateralCheck pp tx utxo → Other × B.collateral txFee percent charge
    minimum-sound (k , b , bound , t , i) = (k , b , t , i) , bound

    minimum-complete : Other × B.collateral txFee percent charge → V.collateralCheck pp tx utxo
    minimum-complete ((k , b , t , i) , bound) = k , b , bound , t , i

  open import Algebra.Morphism using (module MonoidMorphisms)
  open MonoidMorphisms.IsMonoidHomomorphism
  import Data.Maybe.Relation.Binary.Connected as C

  returned : Maybe TxOut → Coin
  returned nothing = 0
  returned (just out) = coin (getValue out)

  open Properties using (map-∅; ∅-finite; singleton-finite)
  open Equivalence using (to; from)

  single : ∀ (ix : TxIn) (out : TxOut) →
    (mapValues txOutHash (singletonᵐ ix out)) ˢ ≡ᵉ ❴ ix , txOutHash out ❵
  single ix out .proj₁ h with from ∈-map h
  ... | x , refl , mem with from ∈-singleton mem
  ... | refl = to ∈-singleton refl
  single ix out .proj₂ h = to ∈-map ((ix , out) , from ∈-singleton h , to ∈-singleton refl)

  opaque
    unfolding V.balance V.cbalance

    outputs : ∀ (ix : TxIn) r →
      V.cbalance (maybe′ (singletonᵐ ix) ∅ᵐ r) ≡ returned r
    outputs ix nothing = trans (⟦⟧-cong coinIsMonoidHomomorphism
      (indexedSum-cong {M = Value} {f = getValueʰ ∘ proj₂}
        {x = (mapValues txOutHash (∅ᵐ {A = TxIn})) ˢ ᶠˢ} {y = ∅ , ∅-finite}
        (map-∅ {X = ∅}))) (ε-homo coinIsMonoidHomomorphism)
    outputs ix (just out) = trans (⟦⟧-cong coinIsMonoidHomomorphism
      (indexedSum-cong {M = Value} {f = getValueʰ ∘ proj₂}
        {x = (mapValues txOutHash (singletonᵐ ix out)) ˢ ᶠˢ}
        {y = ❴ ix , txOutHash out ❵ , singleton-finite} (single ix out)))
      (⟦⟧-cong coinIsMonoidHomomorphism
        (indexedSum-singleton {M = Value} {f = getValueʰ ∘ proj₂} {x = ix , txOutHash out}))

  module _ (b : TxBody) (u : UTxO) where
    open TxBody b
    inputs = V.cbalance (u ∣ collateralInputs)
    refund = returned collateralReturn

    opaque
      unfolding V.collateralOuts V.collateralFees V.collateralBalance V.cbalance
      return-coin : V.cbalance (V.collateralOuts b) ≡ refund
      return-coin = outputs (txId , length txOuts) collateralReturn

      net : V.collateralFees b u ≡ inputs ∸ refund
      net = cong (inputs ∸_) return-coin

      conserved : V.collateralBalance b u → inputs ≡ refund +ℕ V.collateralFees b u
      conserved eq = trans (cong coin eq)
        (trans (coin-inject-lemma {val = V.balance (V.collateralOuts b)} {c = V.collateralFees b u})
          (cong (_+ℕ V.collateralFees b u) return-coin))

    declared-sound : ∀ {m} {n : Coin} → m ~ just n → m ≡ nothing ⊎ m ≡ just n
    declared-sound C.nothing-just = inj₁ refl
    declared-sound (C.just refl) = inj₂ refl

    declared-complete : ∀ {m} {n : Coin} → m ≡ nothing ⊎ m ≡ just n → m ~ just n
    declared-complete (inj₁ refl) = C.nothing-just
    declared-complete (inj₂ refl) = C.just refl

    -- The numerical guard is complete only with the full asset equation.
    Balanced = V.collateralBalance b u
    Charged = Balanced × totalCollateral ~ just (V.collateralFees b u)

    settlement-sound : Charged → Balanced × B.settlement inputs refund (V.collateralFees b u) totalCollateral
    settlement-sound (bal , dec) = bal , conserved bal , declared-sound dec

    settlement-complete : Balanced × B.settlement inputs refund (V.collateralFees b u) totalCollateral → Charged
    settlement-complete (bal , _ , dec) = bal , declared-complete dec
