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

import FeeGuard

module Fees (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  module V = U txs abs
  module Net = Minimum txs abs
  module B = FeeGuard

  -- Infer the product shape from the identity on the generated premises.
  -- Keep the first three and all premises after the conditional.
  withoutFees : ∀ {A B C D E F : Set} →
    (A × B × C × D × E × F → A × B × C × D × E × F) → Set
  withoutFees {A} {B} {C} {F = F} _ = A × B × C × F

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open Tx tx
    open TxBody body
    open TxWitnesses wits
    pp = V.UTxOEnv.pparams env
    u = V.UTxOState.utxo st
    minimum = V.minfee pp u tx
    active = txrdmrs ˢ ≢ ∅
    nonempty = collateralInputs ≢ ∅
    keys = All (λ (addr , _) → isVKeyAddr addr) (range (u ∣ collateralInputs))
    balanced = V.collateralBalance body u
    charge = V.collateralFees body u
    threshold = Collateral.collateral txFee (PParams.collateralPercentage pp) charge
    accounted = Collateral.settlement (Net.inputs body u) (Net.refund body u) charge totalCollateral
    Pair = minimum ≤ txFee × (active → V.collateralCheck pp tx u)

    Checks = nonempty × keys × balanced × threshold × accounted

    unpack : V.collateralCheck pp tx u → Checks
    unpack (k , b , bound , total , i) =
      i , k , b , bound , proj₂ (Net.settlement-sound body u (b , total))

    pack : Checks → V.collateralCheck pp tx u
    pack (i , k , b , bound , amount) =
      k , b , bound , proj₂ (Net.settlement-complete body u (b , amount)) , i

    fees-sound : Pair → B.fees minimum txFee active nonempty keys balanced threshold accounted
    fees-sound (fee , test) = fee , λ h → unpack (test h)

    fees-complete : B.fees minimum txFee active nonempty keys balanced threshold accounted → Pair
    fees-complete (fee , test) = fee , λ h → pack (test h)

    Guard = B.fees minimum txFee active nonempty keys balanced threshold accounted
    H = proj₁ (V.UTXO-premises {Γ = env} {s = st} {tx = tx})
    Rest = withoutFees (λ (h : H) → h)

    decompose : ∀ {after} → env V.⊢ st ⇀⦇ tx ,UTXO⦈ after →
      Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after
    decompose (V.UTXO-inductive (a , b , c , fee , test , d , e , f , g , h , i , j , k , l , m , n , o , p , q , step)) =
      fees-sound (fee , test) , (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q) , step

    assemble : ∀ {after} → Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after →
      env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
    assemble (guard , (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q) , step)
      with fees-complete guard
    ... | fee , test = V.UTXO-inductive
      (a , b , c , fee , test , d , e , f , g , h , i , j , k , l , m , n , o , p , q , step)

    opaque
      unfolding V.collateralBalance
      value-equation : balanced ≡
        (V.balance (u ∣ collateralInputs) ≡ V.balance (V.collateralOuts body) +ᵛ inject charge)
      value-equation = refl

    net-equation : charge ≡ V.cbalance (u ∣ collateralInputs) ∸ V.cbalance (V.collateralOuts body)
    net-equation = trans (Net.net body u)
      (cong (Net.inputs body u ∸_) (sym (Net.return-coin body u)))

import Ledger.Conway.Specification.Fees as Pricing
open import Data.Rational using (0ℚ)
import Data.Rational.Properties as Q
import Data.Nat.Properties as N
import Data.Nat.Induction as Ind
open import Ledger.Prelude.Numeric using (fromℕ⁺)

import Algebra
import Agda.Builtin.Reflection as R
open import Data.Rational using (ℚ)
open import Induction.WellFounded using (Acc; acc)

-- Expose the local worker of the pinned scriptsCost definition. This
-- macro only names a function. Its application is checked by refl below.
macro
  worker : R.Term → R.Term → R.TC ⊤
  worker (R.def f args) hole = R.bindTC (R.getDefinition f) λ where
    (R.function (R.clause _ _ (R.def helper _) ∷ [])) → R.unify hole (R.def helper args)
    _ → R.typeError (R.strErr "review scriptsCost equation" ∷ [])
  worker _ _ = R.typeError (R.strErr "expected scriptsCost application" ∷ [])

module Linear (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open AbstractFunctions abs
  module V = U txs abs
  open Properties using (∅-finite)
  module _ (pp : PParams) (u : UTxO) (tx : Tx) where
    open Tx tx
    open TxWitnesses wits
    open PParams pp
    module Units = Algebra.CommutativeMonoid (Conversion.toBundle ExUnit-CommutativeMonoid)
    zero-units = Units.ε
    empty-units : txrdmrs ˢ ≡ ∅ →
      Units._≈_ (V.totExUnits tx) zero-units
    empty-units empty = indexedSum-cong {M = ExUnits} {f = proj₂ ∘ proj₂}
      {x = (txrdmrs ˢ) ᶠˢ} {y = ∅ , ∅-finite}
      (subst (λ X → X ≡ᵉ ∅) (sym empty) (id , id))

    opaque
      unfolding V.minfee
      linear : txscriptfee prices (V.totExUnits tx) ≡ 0 →
        Pricing.scriptsCost pp (V.refScriptsSize u tx) ≡ 0 →
        V.minfee pp u tx ≡ a * txsize +ℕ b
      linear noExec noRef rewrite noExec | noRef | N.+-identityʳ (a * txsize +ℕ b) = N.+-identityʳ _

    zero-bytes : Pricing.scriptsCost pp 0 ≡ 0
    zero-bytes rewrite Q.*-zeroˡ minFeeRefScriptCoinsPerByte = refl

    tier : ℕ → ℚ → ℚ → (n : ℕ) → Acc _<′_ n → Coin
    tier size = worker (Pricing.scriptsCost pp size)

    tier-start : ∀ n → Pricing.scriptsCost pp n ≡
      tier n 0ℚ minFeeRefScriptCoinsPerByte n (Ind.<′-wellFounded n)
    tier-start _ = refl

    open import Agda.Builtin.FromNat using (Number)
    import Data.Rational.Literals as Lit
    open Number Lit.number renaming (fromNat to fromℕ)

    free-tier : ∀ size n (wf : Acc _<′_ n) → tier size 0ℚ 0ℚ n wf ≡ 0
    free-tier size n (acc rs) with n ≤? fromℕ⁺ refScriptCostStride
    ... | yes _ rewrite Q.*-zeroʳ (fromℕ n) = refl
    ... | no p rewrite Q.*-zeroʳ (fromℕ (fromℕ⁺ refScriptCostStride))
                     | Q.*-zeroʳ refScriptCostMultiplier = free-tier size _ (rs _)

    zero-price : ∀ n → minFeeRefScriptCoinsPerByte ≡ 0ℚ → Pricing.scriptsCost pp n ≡ 0
    zero-price n free rewrite tier-start n | free = free-tier n n (Ind.<′-wellFounded n)

    module B = FeeGuard
    open TxBody body using (txFee)
    Empty = txrdmrs ˢ ≡ ∅
    ZeroExecution = ∀ units → Units._≈_ units zero-units → txscriptfee prices units ≡ 0
    FreeReferences = V.refScriptsSize u tx ≡ 0 ⊎ minFeeRefScriptCoinsPerByte ≡ 0ℚ
    Pair = V.minfee pp u tx ≤ txFee × (txrdmrs ˢ ≢ ∅ → V.collateralCheck pp tx u)

    module _ (empty : Empty) (price : ZeroExecution) (refs : FreeReferences) where
      specialized : V.minfee pp u tx ≡ a * txsize +ℕ b
      specialized = linear (price _ (empty-units empty)) (free refs)
        where
        free : FreeReferences → Pricing.scriptsCost pp (V.refScriptsSize u tx) ≡ 0
        free (inj₁ small) = trans (cong (Pricing.scriptsCost pp) small) zero-bytes
        free (inj₂ cheap) = zero-price (V.refScriptsSize u tx) cheap

      linear-sound : Pair → B.linearFee a b txsize txFee
      linear-sound (paid , _) = subst (_≤ txFee) specialized paid

      linear-complete : B.linearFee a b txsize txFee → Pair
      linear-complete paid = subst (_≤ txFee) (sym specialized) paid , λ active → ⊥-elim (active empty)
