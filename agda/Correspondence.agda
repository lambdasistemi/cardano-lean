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

import CapitalGuard

module Capital (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Certs govStructure using (DecEq-DepositPurpose)
  module B = CapitalGuard
  module V = U txs abs

  amount : V.UTxOState → Coin
  amount = V.HasCoin-UTxOState .getCoin

  module _ (st : V.UTxOState) (n : Coin) where
    open V.UTxOState st
    outputs = V.cbalance utxo
    held = getCoin deposits

    sound : amount st ≡ n → B.capital outputs fees held donations n
    sound h = h

    complete : B.capital outputs fees held donations n → amount st ≡ n
    complete h = h

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open Tx tx
    open TxBody body
    open V.UTxOState st
    pp = V.UTxOEnv.pparams env
    validCoin = V.cbalance ((utxo ∣ txIns ᶜ) ∪ˡ V.outs body)
    failedCoin = V.cbalance ((utxo ∣ collateralInputs ᶜ) ∪ˡ V.collateralOuts body)
    updated = getCoin (V.updateDeposits pp body deposits)

    branches : ∀ {post} → env V.⊢ st ⇀⦇ tx ,UTXOS⦈ post →
      (isValid ≡ true × B.capital validCoin (fees Nat.+ txFee) updated
        (donations Nat.+ txDonation) (amount post)) ⊎
      (isValid ≡ false × B.capital failedCoin (fees Nat.+ V.collateralFees body utxo)
        (getCoin deposits) donations (amount post))
    branches (V.Scripts-Yes (_ , _ , ok)) = inj₁ (ok , refl)
    branches (V.Scripts-No (_ , bad)) = inj₂ (bad , refl)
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

import Native
import Data.List.Relation.Unary.All as L
import Data.List.Relation.Unary.Any as A
import Data.List.Relation.Binary.Sublist.Propositional as S
open import Data.List.Relation.Binary.Sublist.Propositional.Properties using ([]⊆-universal)
open import stdlib.Data.List.Relation.Unary.MOf using (MOf; mOf)
open import Data.Bool.Properties using (T-∧; T-∨; T-≡)

module Scripts (cs : CryptoStructure) (es : EpochStructure) where
  open CryptoStructure cs
  open EpochStructure es
  open T cs es
  module B = Native cs es
  open Equivalence using (to; from)

  start-proof : ∀ {n l} → T (B.start n l) → M.Any (n ≤_) l
  start-proof {l = just _} p = M.just (toWitness p)
  start-proof {l = nothing} ()

  expire-proof : ∀ {n r} → T (B.expire n r) → M.Any (_≤ n) r
  expire-proof {r = just _} p = M.just (toWitness p)
  expire-proof {r = nothing} ()

  module _ (keys : ℙ KeyHash) (l r : Maybe Slot) where
    Accept = evalTimelock keys (l , r)
    every = B.every keys l r
    one = B.one keys l r
    hits = B.hits keys l r

    mutual
      sound : ∀ {t} → Accept t → T (B.native keys l r t)
      sound (evalSig p) = fromWitness p
      sound (evalTSt (M.just p)) = fromWitness p
      sound (evalTEx (M.just p)) = fromWitness p
      sound (evalAll p) = all-sound p
      sound (evalAny p) = any-sound p
      sound (evalMOf (mOf ys refl sub ps)) = fromWitness (count-sound sub ps)

      all-sound : ∀ {xs} → L.All Accept xs → T (every xs)
      all-sound L.[] = tt
      all-sound (p L.∷ ps) = from T-∧ (sound p , all-sound ps)

      any-sound : ∀ {xs} → A.Any Accept xs → T (one xs)
      any-sound (A.here p) = from T-∨ (inj₁ (sound p))
      any-sound (A.there p) = from T-∨ (inj₂ (any-sound p))

      count-sound : ∀ {ys xs} → ys S.⊆ xs → L.All Accept ys → length ys Nat.≤ hits xs
      count-sound S.[] L.[] = z≤n
      count-sound (refl S.∷ sub) (p L.∷ ps) rewrite to T-≡ (sound p) = s≤s (count-sound sub ps)
      count-sound (x S.∷ʳ sub) ps with B.native keys l r x
      ... | true = N.m≤n⇒m≤1+n (count-sound sub ps)
      ... | false = count-sound sub ps

    mutual
      complete : ∀ t → T (B.native keys l r t) → Accept t
      complete (RequireSig _) p = evalSig (toWitness p)
      complete (RequireTimeStart _) p = evalTSt (start-proof p)
      complete (RequireTimeExpire _) p = evalTEx (expire-proof p)
      complete (RequireAllOf xs) p = evalAll (all-complete xs p)
      complete (RequireAnyOf xs) p = evalAny (any-complete xs p)
      complete (RequireMOf m xs) p = evalMOf (count-complete m xs (toWitness p))

      all-complete : ∀ xs → T (every xs) → L.All Accept xs
      all-complete [] _ = L.[]
      all-complete (x ∷ xs) p =
        complete x (proj₁ (to T-∧ p)) L.∷ all-complete xs (proj₂ (to T-∧ p))

      any-complete : ∀ xs → T (one xs) → A.Any Accept xs
      any-complete [] ()
      any-complete (x ∷ xs) p with to T-∨ p
      ... | inj₁ ok = A.here (complete x ok)
      ... | inj₂ ok = A.there (any-complete xs ok)

      count-complete : ∀ m xs → m Nat.≤ hits xs → MOf m Accept xs
      count-complete zero xs _ = mOf [] refl ([]⊆-universal _) L.[]
      count-complete (suc m) [] ()
      count-complete (suc m) (x ∷ xs) p with B.native keys l r x in eq
      ... | true with mOf ys refl sub ps ← count-complete m xs (N.≤-pred p) =
        mOf (x ∷ ys) refl (refl S.∷ sub) (complete x (from T-≡ eq) L.∷ ps)
      ... | false with mOf ys len sub ps ← count-complete (suc m) xs p =
        mOf ys len (x S.∷ʳ sub) ps

  -- The same sublist of occurrences witnesses every preserved threshold.
  Stronger : ℙ KeyHash → Maybe Slot → Maybe Slot → ℙ KeyHash → Maybe Slot → Maybe Slot → Set
  Stronger k l r k′ l′ r′ =
    (∀ (x : KeyHash) → x ∈ k → x ∈ k′) ×
    (∀ a → l ≡ just a → ∃ λ b → l′ ≡ just b × a ≤ b) ×
    (∀ a → r ≡ just a → ∃ λ b → r′ ≡ just b × b ≤ a)

  raise-start : ∀ {l l′ : Maybe Slot} {n : Slot} →
    (∀ a → l ≡ just a → ∃ λ b → l′ ≡ just b × a ≤ b) →
    M.Any (n ≤_) l → M.Any (n ≤_) l′
  raise-start h (M.just p) with h _ refl
  ... | _ , refl , q = M.just (≤-trans {A = Slot} p q)

  lower-expire : ∀ {r r′ : Maybe Slot} {n : Slot} →
    (∀ a → r ≡ just a → ∃ λ b → r′ ≡ just b × b ≤ a) →
    M.Any (_≤ n) r → M.Any (_≤ n) r′
  lower-expire h (M.just p) with h _ refl
  ... | _ , refl , q = M.just (≤-trans {A = Slot} q p)

  module _ {k l r k′ l′ r′} (h : Stronger k l r k′ l′ r′) where
    Before = evalTimelock k (l , r)
    After = evalTimelock k′ (l′ , r′)

    mutual
      stronger : ∀ {t} → Before t → After t
      stronger (evalSig p) = evalSig (proj₁ h _ p)
      stronger (evalTSt p) = evalTSt (raise-start (proj₁ (proj₂ h)) p)
      stronger (evalTEx p) = evalTEx (lower-expire (proj₂ (proj₂ h)) p)
      stronger (evalAll p) = evalAll (all-stronger p)
      stronger (evalAny p) = evalAny (any-stronger p)
      stronger (evalMOf (mOf ys len sub ps)) = evalMOf (mOf ys len sub (all-stronger ps))

      all-stronger : ∀ {xs} → L.All Before xs → L.All After xs
      all-stronger L.[] = L.[]
      all-stronger (p L.∷ ps) = stronger p L.∷ all-stronger ps

      any-stronger : ∀ {xs} → A.Any Before xs → A.Any After xs
      any-stronger (A.here p) = A.here (stronger p)
      any-stronger (A.there ps) = A.there (any-stronger ps)

  open import Data.List.Relation.Binary.Sublist.Propositional.Properties using (length-mono-≤)

  module _ (k : ℙ KeyHash) (I : Maybe Slot × Maybe Slot) where
    Pass = evalTimelock k I

    cap : ∀ {m xs} → length xs Nat.< m → ¬ Pass (RequireMOf m xs)
    cap over (evalMOf (mOf ys refl sub ps)) = N.<⇒≱ over (length-mono-≤ sub)

    zero-threshold : ∀ xs → Pass (RequireMOf 0 xs)
    zero-threshold xs = evalMOf (mOf [] refl ([]⊆-universal xs) L.[])

    duplicate : ∀ t → Pass t ⇔ Pass (RequireMOf 2 (t ∷ t ∷ []))
    duplicate t = mk⇔ (λ p → evalMOf (mOf _ refl S.⊆-refl (p L.∷ p L.∷ L.[]))) back
      where
      back : Pass (RequireMOf 2 (t ∷ t ∷ [])) → Pass t
      back (evalMOf (mOf (_ ∷ _) _ (refl S.∷ _) (p L.∷ _))) = p
      back (evalMOf (mOf ys len (_ S.∷ʳ sub) _)) =
        ⊥-elim (N.<⇒≱ (s≤s (s≤s z≤n)) (subst (Nat._≤ 1) (sym len) (length-mono-≤ sub)))

import Ledger.Conway.Specification.Utxow as W
import Ledger.Conway.Specification.Script.Validation as SV
import WitnessGuard

module Witnesses (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open SV txs abs using (credsNeeded)
  open Equivalence using (to; from)
  module V = U txs abs
  module Rule = W txs abs
  module B = WitnessGuard

  withoutScripts : ∀ {A B C D E : Set} →
    (A × B × C × D × E → A × B × C × D × E) → Set
  withoutScripts {A} {C = C} {E = E} _ = A × C × E

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open Tx tx
    open TxBody body
    open TxWitnesses wits
    u = V.UTxOState.utxo st
    need = mapPartial (isScriptObj ∘ proj₂) (credsNeeded u body)
    refs = mapˢ hash (refScripts tx u)
    supplied = mapˢ hash scripts
    native = mapPartial toP1Script (txscripts tx u)
    valid = validP1Script (mapˢ hash (dom vkSigs)) txVldt
    Pair = All (λ s → hash s ∈ need → valid s) native × (need - refs ≡ᵉ supplied)

    cover : need - refs ≡ᵉ supplied → ∀ k → k ∈ supplied ⇔ (k ∈ need × k ∉ refs)
    cover (f , g) k = mk⇔ (λ h → swap (from ∈-filter (g h))) (λ h → f (to ∈-filter (swap h)))
      where open import Data.Product using (swap)

    sound : Pair → B.witnesses (_∈ need) (_∈ refs) (_∈ supplied) (_∈ native) hash valid
    sound (ok , eq) = (λ s → ok {s}) , cover eq

    complete : B.witnesses (_∈ need) (_∈ refs) (_∈ supplied) (_∈ native) hash valid → Pair
    complete (ok , eq) = (λ {s} → ok s) ,
      (λ h → from (eq _) (swap (from ∈-filter h))) , (λ h → to ∈-filter (swap (to (eq _) h)))
      where open import Data.Product using (swap)

    Guard = B.witnesses (_∈ need) (_∈ refs) (_∈ supplied) (_∈ native) hash valid
    H = proj₁ (Rule.UTXOW-inductive-premises {tx = tx} {s = st} {Γ = env})
    Rest = withoutScripts (λ (h : H) → h)

    decompose : ∀ {after} → env Rule.⊢ st ⇀⦇ tx ,UTXOW⦈ after →
      Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
    decompose (Rule.UTXOW-inductive (a , b , c , d , e , f , g , h , i , j , k , l , step)) =
      sound (b , d) , (a , c , e , f , g , h , i , j , k , l) , step

    assemble : ∀ {after} → Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXO⦈ after →
      env Rule.⊢ st ⇀⦇ tx ,UTXOW⦈ after
    assemble (guard , (a , c , e , f , g , h , i , j , k , l) , step) with complete guard
    ... | b , d = Rule.UTXOW-inductive (a , b , c , d , e , f , g , h , i , j , k , l , step)

    -- The abstract hashRespectsUnion field gives a hash function but no
    -- equation for inj₁. Require agreement only on actual native witnesses.
    module NativeOnly
      (empty : ∀ {s : Script} → s ∈ refScripts tx u → ⊥)
      (only : ∀ {x : Script} → x ∈ scripts → ∃ λ (s : P1Script) → x ≡ inj₁ s)
      (coherent : ∀ (s : P1Script) → inj₁ s ∈ scripts → hash (inj₁ {B = P2Script} s) ≡ hash s) where

      missing : ∀ {k : ScriptHash} → k ∈ refs → ⊥
      missing h with from ∈-map h
      ... | _ , _ , p = empty p

      member : ∀ {s : P1Script} → s ∈ native → inj₁ s ∈ scripts
      member h with from (∈-mapPartial {f = toP1Script}) h
      ... | inj₁ s , p , refl with from ∈-∪ p
      ...   | inj₁ q = q
      ...   | inj₂ q = ⊥-elim (empty q)

      represented : ∀ {k : ScriptHash} → k ∈ supplied ⇔ (∃ λ (s : P1Script) → s ∈ native × k ≡ hash s)
      represented = mk⇔ forward backward
        where
        forward : ∀ {k : ScriptHash} → k ∈ supplied → ∃ λ (s : P1Script) → s ∈ native × k ≡ hash s
        forward h with from ∈-map h
        ... | x , refl , p with only p
        ...   | s , refl = s , to (∈-mapPartial {f = toP1Script})
          (inj₁ s , to ∈-∪ (inj₁ p) , refl) , coherent s p

        backward : ∀ {k : ScriptHash} → (∃ λ (s : P1Script) → s ∈ native × k ≡ hash s) → k ∈ supplied
        backward (s , p , refl) = to ∈-map (inj₁ s , sym (coherent s (member p)) , member p)

      Policies = (∀ (k : ScriptHash) → k ∈ need → ∃ λ (s : P1Script) → s ∈ native × k ≡ hash s) ×
                 (∀ (s : P1Script) → s ∈ native → hash s ∈ need × valid s)

      specialize : Guard ⇔ Policies
      specialize = mk⇔ forward backward
        where
        forward : Guard → Policies
        forward (ok , eq) = (λ k h → to represented (from (eq k) (h , missing))) ,
          λ s p → let h = proj₁ (to (eq _) (from represented (s , p , refl)))
                  in h , ok s p h

        backward : Policies → Guard
        backward (all , ok) = (λ s p _ → proj₂ (ok s p)) , λ k →
          mk⇔ (λ h → needed h , missing) (λ h → from represented (all k (proj₁ h)))
          where
          needed : ∀ {k : ScriptHash} → k ∈ supplied → k ∈ need
          needed {k} h with to (represented {k}) h
          ... | s , p , refl = proj₁ (ok s p)

import MinCoinGuard

module OutputMinimum (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open AbstractFunctions abs
  open Equivalence using (to; from)
  module V = U txs abs
  module B = MinCoinGuard

  -- Keep the actual value order. The coin projection requires an extra law.
  module _ (bytes price : ℕ) (v : Value) where
    Accept : ℕ → Set
    Accept n = inject n ≤ᵗ v

    sound : inject ((160 + bytes) * price) ≤ᵗ v → B.minCoin bytes price Accept
    sound h = h

    complete : B.minCoin bytes price Accept → inject ((160 + bytes) * price) ≤ᵗ v
    complete h = h

    coin-test : (∀ n → Accept n ⇔ n Nat.≤ coin v) →
      B.minCoin bytes price Accept ⇔ (160 + bytes) * price Nat.≤ coin v
    coin-test order = order _

  withoutMinimum : ∀ {A B C D E F G H I J K L M N : Set} →
    (A × B × C × D × E × F × G × H × I × J × K × L × M × N →
     A × B × C × D × E × F × G × H × I × J × K × L × M × N) → Set
  withoutMinimum {A} {B} {C} {D} {E} {F} {G} {H} {I} {J} {K} {L} {N = N} _ =
    A × B × C × D × E × F × G × H × I × J × K × L × N

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    price = PParams.coinsPerUTxOByte (V.UTxOEnv.pparams env)
    bytes = serSizeTxOut tx
    entries = fromList (V.ixTxOuts (V.allOuts (Tx.body tx)))
    Guard = All (λ (ix , out) → B.minCoin (bytes ix) price (Accept (bytes ix) price (getValue out))) entries
    H = proj₁ (V.UTXO-premises {Γ = env} {s = st} {tx = tx})
    Rest = withoutMinimum (λ (h : H) → h)

    decompose : ∀ {after} → env V.⊢ st ⇀⦇ tx ,UTXO⦈ after →
      Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after
    decompose (V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)) =
      (λ {(ix , out)} mem → sound (bytes ix) price (getValue out) (m mem)) ,
      (a , b , c , d , e , f , g , h , i , j , k , l , n , o , p , q , r , t) , step

    assemble : ∀ {after} → Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after →
      env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
    assemble (guard , (a , b , c , d , e , f , g , h , i , j , k , l , n , o , p , q , r , t) , step) =
      V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l ,
        (λ {(ix , out)} mem → complete (bytes ix) price (getValue out) (guard mem)) ,
        n , o , p , q , r , t , step)

module CoinBounds where
  open import Data.Nat using (pred)
  minimum : ℕ → ℕ → ℕ
  minimum b p = (160 + b) * p

  tight : ∀ b p → MinCoinGuard.minCoin b p (Nat._≤ minimum b p)
  tight b p = N.≤-refl

  below : ∀ b p → 0 Nat.< p → ¬ MinCoinGuard.minCoin b p (Nat._≤ pred (minimum b p))
  below b (suc p) _ = N.<⇒≱ N.≤-refl

  size-mono : ∀ {a b} p → a Nat.≤ b → minimum a p Nat.≤ minimum b p
  size-mono p h = N.*-monoˡ-≤ p (N.+-monoʳ-≤ 160 h)

  price-mono : ∀ b {p q} → p Nat.≤ q → minimum b p Nat.≤ minimum b q
  price-mono b h = N.*-monoʳ-≤ (160 + b) h

  zero-price : ∀ b c → MinCoinGuard.minCoin b 0 (Nat._≤ c)
  zero-price b c = subst (Nat._≤ c) (sym (N.*-zeroʳ (160 + b))) z≤n

import OutputGuard
import Data.List as ListOps
import Data.List.Properties as ListProps
import Data.List.Membership.Propositional.Properties as Mem

module Outputs (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Equivalence using (to; from)
  module V = U txs abs
  module Min = OutputMinimum txs abs
  module B = OutputGuard

  -- A length-matched zip retains every output, including repetitions.
  erase : ∀ (is : List ℕ) (xs : List TxOut) → length is ≡ length xs →
    ListOps.map proj₂ (ListOps.zip is xs) ≡ xs
  erase [] [] _ = refl
  erase (i ∷ is) (x ∷ xs) eq = cong (x ∷_) (erase is xs (N.suc-injective eq))

  opaque
    unfolding V.ixTxOuts
    unindex : ∀ xs → ListOps.map proj₂ (V.ixTxOuts xs) ≡ xs
    unindex xs = erase (ListOps.upTo (length xs)) xs (ListProps.length-upTo _)

  forget : ∀ {xs ix out} → (ix , out) ∈ fromList (V.ixTxOuts xs) → out ∈ fromList xs
  forget {xs} h = to ∈-fromList
    (subst (λ ys → A.Any (_ ≡_) ys) (unindex xs) (Mem.∈-map⁺ proj₂ (from ∈-fromList h)))

  locate : ∀ {xs out} → out ∈ fromList xs → ∃ λ ix → (ix , out) ∈ fromList (V.ixTxOuts xs)
  locate {xs} {out} h with Mem.∈-map⁻ proj₂
    (subst (λ ys → A.Any (out ≡_) ys) (sym (unindex xs)) (from ∈-fromList h))
  ... | (ix , _) , p , refl = ix , to ∈-fromList p

  module _ (bytes price limit : ℕ) (v : Value) where
    Enough = MinCoinGuard.minCoin bytes price (Min.Accept bytes price v)
    Pair = (inject ((160 + bytes) * price) ≤ᵗ v) × size v Nat.≤ limit

    sound : Pair → B.outputSize Enough (size v) limit
    sound (h , bound) = Min.sound bytes price v h , bound

    complete : B.outputSize Enough (size v) limit → Pair
    complete (h , bound) = Min.complete bytes price v h , bound

  withoutPair : ∀ {A B C D E F G H I J K L M N O : Set} →
    (A × B × C × D × E × F × G × H × I × J × K × L × M × N × O →
     A × B × C × D × E × F × G × H × I × J × K × L × M × N × O) → Set
  withoutPair {A} {B} {C} {D} {E} {F} {G} {H} {I} {J} {K} {L} {O = O} _ =
    A × B × C × D × E × F × G × H × I × J × K × L × O

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    price = Min.price env st tx
    bytes = Min.bytes env st tx
    limit = PParams.maxValSize (V.UTxOEnv.pparams env)
    xs = V.allOuts (Tx.body tx)
    Guard = All (λ (ix , out) → B.outputSize (Enough (bytes ix) price limit (getValue out))
      (size (getValue out)) limit) (fromList (V.ixTxOuts xs))
    Rest = withoutPair (λ (h : Min.H env st tx) → h)

    decompose : ∀ {after} → env V.⊢ st ⇀⦇ tx ,UTXO⦈ after →
      Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after
    decompose (V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)) =
      (λ {(ix , out)} mem → sound (bytes ix) price limit (getValue out) (m mem , n (forget {xs} mem))) ,
      (a , b , c , d , e , f , g , h , i , j , k , l , o , p , q , r , t) , step

    assemble : ∀ {after} → Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after →
      env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
    assemble (guard , (a , b , c , d , e , f , g , h , i , j , k , l , o , p , q , r , t) , step) =
      V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l ,
        (λ {(ix , out)} mem → proj₁ (complete (bytes ix) price limit (getValue out) (guard mem))) ,
        bounded , o , p , q , r , t , step)
      where
      bounded : All (λ out → size (getValue out) Nat.≤ limit) (fromList xs)
      bounded {out} mem with locate {xs} mem
      ... | ix , found = proj₂ (complete (bytes ix) price limit (getValue out) (guard found))

import PreflightGuard

module Preflight (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  import Data.Maybe.Relation.Binary.Connected as C
  module V = U txs abs
  module I = Membership txs abs
  module B = PreflightGuard

  network : ∀ {m} {n : Network} → m ~ just n → m ≡ nothing ⊎ m ≡ just n
  network C.nothing-just = inj₁ refl
  network (C.just refl) = inj₂ refl

  connected : ∀ {m} {n : Network} → m ≡ nothing ⊎ m ≡ just n → m ~ just n
  connected (inj₁ refl) = C.nothing-just
  connected (inj₂ refl) = C.just refl

  module _ (slot : Slot) (lo hi : Maybe Slot) (bytes limit : ℕ)
           (expected : Network) (declared : Maybe Network) where
    Triple = V.inInterval slot (lo , hi) × bytes Nat.≤ limit × declared ~ just expected
    Time = I.B.interval slot lo hi
    Absent = declared ≡ nothing
    Matches = declared ≡ just expected

    sound : Triple → B.preflight Time bytes limit Absent Matches
    sound (t , s , n) = I.sound t , s , network n

    complete : B.preflight Time bytes limit Absent Matches → Triple
    complete (t , s , n) = I.complete t , s , connected n

  -- Remove just premises 3, 10 and 18 of UTXO.
  withoutTriple : ∀ {A B C D E F G H I J K L M N O P Q R S : Set} →
    (A × B × C × D × E × F × G × H × I × J × K × L × M × N × O × P × Q × R × S →
     A × B × C × D × E × F × G × H × I × J × K × L × M × N × O × P × Q × R × S) → Set
  withoutTriple {A} {B} {_} {D} {E} {F} {G} {H} {I} {_} {K} {L} {M} {N} {O} {P} {Q} {_} {S} _ =
    A × B × D × E × F × G × H × I × K × L × M × N × O × P × Q × S

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open Tx tx
    open TxBody body
    now = V.UTxOEnv.slot env
    lo = proj₁ txVldt
    hi = proj₂ txVldt
    limit = PParams.maxTxSize (V.UTxOEnv.pparams env)
    Guard = B.preflight (I.B.interval now lo hi) txsize limit
      (txNetworkId ≡ nothing) (txNetworkId ≡ just NetworkId)
    H = proj₁ (V.UTXO-premises {Γ = env} {s = st} {tx = tx})
    Rest = withoutTriple (λ (h : H) → h)

    decompose : ∀ {after} → env V.⊢ st ⇀⦇ tx ,UTXO⦈ after →
      Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after
    decompose (V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)) =
      sound now lo hi txsize limit NetworkId txNetworkId (c , j , r) ,
      (a , b , d , e , f , g , h , i , k , l , m , n , o , p , q , t) , step

    assemble : ∀ {after} → Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after →
      env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
    assemble (guard , (a , b , d , e , f , g , h , i , k , l , m , n , o , p , q , t) , step)
      with complete now lo hi txsize limit NetworkId txNetworkId guard
    ... | c , j , r = V.UTXO-inductive
      (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)

import TreasuryGuard

module TreasuryMatch (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  import Data.Maybe.Relation.Binary.Connected as C
  module V = U txs abs
  module B = TreasuryGuard

  sound : ∀ {a : Treasury} {m} → m ~ just a → B.treasury a m
  sound C.nothing-just = inj₁ refl
  sound (C.just refl) = inj₂ refl

  complete : ∀ {a : Treasury} {m} → B.treasury a m → m ~ just a
  complete (inj₁ refl) = C.nothing-just
  complete (inj₂ refl) = C.just refl

  withoutTreasury : ∀ {A B C D E F G H I J K L M N O P Q R S : Set} →
    (A × B × C × D × E × F × G × H × I × J × K × L × M × N × O × P × Q × R × S →
     A × B × C × D × E × F × G × H × I × J × K × L × M × N × O × P × Q × R × S) → Set
  withoutTreasury {A} {B} {C} {D} {E} {F} {G} {H} {I} {J} {K} {L} {M} {N} {O} {P} {Q} {R} _ =
    A × B × C × D × E × F × G × H × I × J × K × L × M × N × O × P × Q × R

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    Guard = B.treasury (V.UTxOEnv.treasury env) (TxBody.currentTreasury (Tx.body tx))
    H = proj₁ (V.UTXO-premises {Γ = env} {s = st} {tx = tx})
    Rest = withoutTreasury (λ (h : H) → h)

    decompose : ∀ {after} → env V.⊢ st ⇀⦇ tx ,UTXO⦈ after →
      Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after
    decompose (V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)) =
      sound t , (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r) , step

    assemble : ∀ {after} → Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after →
      env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
    assemble (guard , (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r) , step) =
      V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , complete guard , step)

import InputsGuard
import Axiom.Set as SetTheory
import Data.List.Relation.Unary.Unique.Propositional as Unique

module Inputs (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Equivalence using (to; from)
  module V = U txs abs
  module B = InputsGuard

  -- Nonempty in UTXO is intensional inequality with ∅. Use the actual
  -- list model to recover a member, not an extensionality postulate.
  opaque
    unfolding List-Modelᵈ List-Model
    inhabited : ∀ (xs : ℙ TxIn) → xs ≢ ∅ ⇔ (∃ λ (k : TxIn) → k ∈ xs)
    inhabited [] = mk⇔ (λ h → ⊥-elim (h refl)) λ where (_ , ())
    inhabited (x ∷ xs) = mk⇔ (λ _ → x , A.here refl) (λ _ ())

  -- The cardinality witness enumerates the set exactly once.
  opaque
    unfolding lengthˢ
    enumeration : ∀ (xs : ℙ TxIn) → ∃ λ (ys : List TxIn) →
      Unique.Unique ys × (∀ k → k ∈ xs ⇔ A.Any (k ≡_) ys) × lengthˢ xs ≡ length ys
    enumeration xs = let e = SetTheory.Theoryᶠ.DecEq⇒strongly-finite List-Modelᶠ xs
                     in proj₁ e , proj₁ (proj₂ e) , (λ k → proj₂ (proj₂ e)) , refl

  module _ (spend refs cols domain : ℙ TxIn) (limit : ℕ) where
    Nonempty = ∃ λ (k : TxIn) → k ∈ spend
    S = spend ⊆ domain
    Refs = refs ⊆ domain
    Cols = cols ⊆ domain
    count = lengthˢ cols
    Triple = spend ≢ ∅ × spend ∪ refs ∪ cols ⊆ domain × count Nat.≤ limit

    split : spend ∪ refs ∪ cols ⊆ domain → S × Refs × Cols
    split h = (λ p → h (to ∈-∪ (inj₁ p))) ,
              (λ p → h (to ∈-∪ (inj₂ (to ∈-∪ (inj₁ p))))) ,
              (λ p → h (to ∈-∪ (inj₂ (to ∈-∪ (inj₂ p)))))

    merge-domain : S → Refs → Cols → spend ∪ refs ∪ cols ⊆ domain
    merge-domain s r c h with from ∈-∪ h
    ... | inj₁ p = s p
    ... | inj₂ p with from ∈-∪ p
    ...   | inj₁ q = r q
    ...   | inj₂ q = c q

    sound : Triple → B.inputs Nonempty S Refs Cols count limit
    sound (h , cover , cap) = to (inhabited spend) h , proj₁ (split cover) , proj₁ (proj₂ (split cover)) , proj₂ (proj₂ (split cover)) , cap

    complete : B.inputs Nonempty S Refs Cols count limit → Triple
    complete (h , s , r , c , cap) = from (inhabited spend) h , merge-domain s r c , cap

  withoutInputs : ∀ {A B C D E F G : Set} →
    (A × B × C × D × E × F × G → A × B × C × D × E × F × G) → Set
  withoutInputs {C = C} {D} {E} {G = G} _ = C × D × E × G

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open TxBody (Tx.body tx)
    domain = dom (V.UTxOState.utxo st)
    limit = PParams.maxCollateralInputs (V.UTxOEnv.pparams env)
    Guard = B.inputs (∃ λ (k : TxIn) → k ∈ txIns) (txIns ⊆ domain) (refInputs ⊆ domain)
      (collateralInputs ⊆ domain) (lengthˢ collateralInputs) limit
    H = proj₁ (V.UTXO-premises {Γ = env} {s = st} {tx = tx})
    Rest = withoutInputs (λ (h : H) → h)

    decompose : ∀ {after} → env V.⊢ st ⇀⦇ tx ,UTXO⦈ after →
      Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after
    decompose (V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)) =
      sound txIns refInputs collateralInputs domain limit (a , b , f) ,
      (c , d , e , g , h , i , j , k , l , m , n , o , p , q , r , t) , step

    assemble : ∀ {after} → Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after →
      env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
    assemble (guard , (c , d , e , g , h , i , j , k , l , m , n , o , p , q , r , t) , step)
      with complete txIns refInputs collateralInputs domain limit guard
    ... | a , b , f = V.UTXO-inductive
      (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)

import ResourceGuard

module Resources (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open AbstractFunctions abs
  open Equivalence using (to; from)
  module V = U txs abs
  module B = ResourceGuard

  -- This law is explicit because PlutusStructure only requires a decidable relation.
  module Projection {E : Set} (le : E → E → Set) (measure : E → ℕ × ℕ)
    (order : ∀ x y → le x y ⇔
      (proj₁ (measure x) Nat.≤ proj₁ (measure y) × proj₂ (measure x) Nat.≤ proj₂ (measure y)))
    (bytes cap : ℕ) (used limit : E) where
    m = proj₁ (measure used)
    s = proj₂ (measure used)
    maxM = proj₁ (measure limit)
    maxS = proj₂ (measure limit)
    Pair = bytes Nat.≤ cap × le used limit

    sound : Pair → B.resources bytes cap m s maxM maxS
    sound (r , u) = r , to (order used limit) u

    complete : B.resources bytes cap m s maxM maxS → Pair
    complete (r , u) = r , from (order used limit) u

  open Projection public using (sound; complete)

  -- Componentwise order as in the pinned Conway foreign instance.
  pointwise : ℕ × ℕ → ℕ × ℕ → Set
  pointwise (m , s) (m′ , s′) = m Nat.≤ m′ × s Nat.≤ s′
  module Concrete = Projection pointwise id (λ _ _ → mk⇔ id id)

  relax : ∀ {b m s r u v r′ u′ v′} → B.resources b r m s u v →
    r Nat.≤ r′ → u Nat.≤ u′ → v Nat.≤ v′ → B.resources b r′ m s u′ v′
  relax (x , y , z) p q t = N.≤-trans x p , N.≤-trans y q , N.≤-trans z t

  at-limit : ∀ b m s → B.resources b b m s m s
  at-limit b m s = N.≤-refl , N.≤-refl , N.≤-refl

  withoutPair : ∀ {A B C D E F G H I J K L M : Set} →
    (A × B × C × D × E × F × G × H × I × J × K × L × M →
     A × B × C × D × E × F × G × H × I × J × K × L × M) → Set
  withoutPair {A} {B} {C} {D} {E} {F} {G} {H} {I} {J} {M = M} _ =
    A × B × C × D × E × F × G × H × I × J × M

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    pp = V.UTxOEnv.pparams env
    u = V.UTxOState.utxo st
    bytes = V.refScriptsSize u tx
    cap = PParams.maxRefScriptSizePerTx pp
    used = V.totExUnits tx
    limit = PParams.maxTxExUnits pp
    Guard = bytes Nat.≤ cap × used ≤ᵉᵘ limit
    H = proj₁ (V.UTXO-premises {Γ = env} {s = st} {tx = tx})
    Rest = withoutPair (λ (h : H) → h)

    opaque
      unfolding V.refScriptsSize
      measured : bytes ≡ sum (ListOps.map scriptSize (setToList (refScripts tx u)))
      measured = refl

    decompose : ∀ {after} → env V.⊢ st ⇀⦇ tx ,UTXO⦈ after →
      Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after
    decompose (V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)) =
      (k , l) , (a , b , c , d , e , f , g , h , i , j , m , n , o , p , q , r , t) , step

    assemble : ∀ {after} → Guard × Rest × env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after →
      env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
    assemble ((k , l) , (a , b , c , d , e , f , g , h , i , j , m , n , o , p , q , r , t) , step) =
      V.UTXO-inductive (a , b , c , d , e , f , g , h , i , j , k , l , m , n , o , p , q , r , t , step)

    module Projected (measure : ExUnits → ℕ × ℕ)
      (order : ∀ x y → x ≤ᵉᵘ y ⇔
        (proj₁ (measure x) Nat.≤ proj₁ (measure y) × proj₂ (measure x) Nat.≤ proj₂ (measure y))) where
      module P = Projection _≤ᵉᵘ_ measure order bytes cap used limit
      scalar : Guard ⇔ B.resources bytes cap P.m P.s P.maxM P.maxS
      scalar = mk⇔ P.sound P.complete

import CombinedGuard
import Data.Sum.Relation.Unary.All as SumAll

module Combined (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open AbstractFunctions abs
  module V = U txs abs
  module I = Inputs txs abs
  module F = Fees txs abs
  module P = Preflight txs abs
  module Tm = TreasuryMatch txs abs
  module Res = Resources txs abs
  module O = Outputs txs abs
  module B = CombinedGuard

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open Tx tx
    open TxBody body
    open TxWitnesses wits
    pp = V.UTxOEnv.pparams env
    outs = fromList (V.allOuts body)
    InputsOK = I.Guard env st tx
    FeesOK = F.Guard env st tx
    PreflightOK = P.Guard env st tx
    TreasuryOK = Tm.Guard env st tx
    ResourcesOK = Res.Guard env st tx
    OutputsOK = O.Guard env st tx

    Covered = B.combined InputsOK FeesOK PreflightOK TreasuryOK ResourcesOK OutputsOK

    Conservation = V.consumed pp st body ≡ V.produced pp st body
    NoCoinMint = coin mint ≡ 0
    TimeConversion = ∅ᵐ ≢ᵐ txrdmrs × nothing ≢ proj₂ txVldt →
      map epochInfoSlotToUTCTime (proj₂ txVldt) ≢ nothing
    BootstrapLimit = All (λ (a , _) → SumAll.All (const ⊤)
      (λ addr → BootstrapAddr.attrsSize addr Nat.≤ 64) a) outs
    OutputNetwork = All (λ (a , _) → netId a ≡ NetworkId) outs
    WithdrawalNetwork = All (λ a → NetworkIdOf a ≡ NetworkId) (dom txWithdrawals)
    Remaining = Conservation × NoCoinMint × TimeConversion × BootstrapLimit × OutputNetwork × WithdrawalNetwork

    module _ {after : V.UTxOState} where
      Step = env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
      Next = env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after

      rest : Step → Remaining × Next
      rest (V.UTXO-inductive (_ , _ , _ , _ , _ , _ , g , h , i , _ , _ , _ , _ , _ , o , p , q , _ , _ , step)) =
        (g , h , i , o , p , q) , step

      sound : Step → B.combined InputsOK FeesOK PreflightOK TreasuryOK ResourcesOK OutputsOK × Remaining × Next
      sound h = (ins , fee , pre , tr , res , out) , rest h
        where
        ins = proj₁ (I.decompose env st tx h)
        fee = proj₁ (F.decompose env st tx h)
        pre = proj₁ (P.decompose env st tx h)
        tr = proj₁ (Tm.decompose env st tx h)
        res = proj₁ (Res.decompose env st tx h)
        out = proj₁ (O.decompose env st tx h)

      complete : B.combined InputsOK FeesOK PreflightOK TreasuryOK ResourcesOK OutputsOK × Remaining × Next → Step
      complete ((ins , fee , pre , tr , (k , l) , out) , (g , h , i , o , p , q) , step)
        with I.complete txIns refInputs collateralInputs (dom (V.UTxOState.utxo st))
               (PParams.maxCollateralInputs pp) ins
           | F.fees-complete env st tx fee
           | P.complete (V.UTxOEnv.slot env) (proj₁ txVldt) (proj₂ txVldt)
               txsize (PParams.maxTxSize pp) NetworkId txNetworkId pre
      ... | a , b , f | d , e | c , j , r =
        O.assemble env st tx (out ,
          (a , b , c , d , e , f , g , h , i , j , k , l , o , p , q , r , Tm.complete tr) , step)

      exact : Step ⇔ (Covered × Remaining × Next)
      exact = mk⇔ sound complete

import AddressGuard

module Addresses (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Equivalence using (to; from)
  module B = AddressGuard
  module V = U txs abs
  module C = Combined txs abs

  attrs : Addr → Maybe ℕ
  attrs (inj₁ _) = nothing
  attrs (inj₂ a) = just (BootstrapAddr.attrsSize a)

  Small : Addr → Set
  Small = SumAll.All (const ⊤) (λ a → BootstrapAddr.attrsSize a Nat.≤ 64)
  bound : ∀ {a : Addr} → Small a → ∀ n → attrs a ≡ just n → n Nat.≤ 64
  bound (SumAll.inj₁ _) n ()
  bound (SumAll.inj₂ h) _ refl = h

  rebuild : ∀ (a : Addr) → (∀ n → attrs a ≡ just n → n Nat.≤ 64) → Small a
  rebuild (inj₁ _) _ = SumAll.inj₁ tt
  rebuild (inj₂ a) h = SumAll.inj₂ (h _ refl)

  reward : ∀ (a : RewardAddress) → NetworkIdOf a ≡ RewardAddress.net a
  reward _ = refl

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    Present : TxOut → Set
    Present o = o ∈ C.outs env st tx
    Matches : TxOut → Set
    Matches o = netId (proj₁ o) ≡ NetworkId
    Attributes : TxOut → Maybe ℕ
    Attributes o = attrs (proj₁ o)
    WithdrawalsOK = C.WithdrawalNetwork env st tx
    Triple = C.BootstrapLimit env st tx × C.OutputNetwork env st tx × WithdrawalsOK

    sound : Triple → B.addresses Present Matches Attributes WithdrawalsOK
    sound (b , m , w) = (λ o h → m h , bound (b h)) , w

    complete : B.addresses Present Matches Attributes WithdrawalsOK → Triple
    complete (out , w) =
      (λ {o} h → rebuild (proj₁ o) (proj₂ (out o h))) , (λ {o} h → proj₁ (out o h)) , w

    Guard = B.addresses Present Matches Attributes WithdrawalsOK
    Remaining = C.Conservation env st tx × C.NoCoinMint env st tx × C.TimeConversion env st tx
    Covered = C.Covered env st tx × Guard

    module _ {after : V.UTxOState} where
      Step = env V.⊢ st ⇀⦇ tx ,UTXO⦈ after
      Next = env V.⊢ st ⇀⦇ tx ,UTXOS⦈ after

      decompose : Step → Covered × Remaining × Next
      decompose h with C.sound env st tx h
      ... | prev , (g , m , t , addr) , step = (prev , sound addr) , (g , m , t) , step

      assemble : Covered × Remaining × Next → Step
      assemble ((prev , guard) , (g , m , t) , step) =
        C.complete env st tx (prev , (g , m , t , complete guard) , step)

      exact : Step ⇔ (Covered × Remaining × Next)
      exact = mk⇔ decompose assemble

-- UTXO 590–591 uses functor map. Its outer presence does not imply
-- success of the partial conversion stored inside.
module UpperMapping (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open AbstractFunctions abs
  module C = Combined txs abs
  module V = U txs abs

  failed : ∀ (s : Slot) → epochInfoSlotToUTCTime s ≡ nothing →
    map epochInfoSlotToUTCTime (just s) ≡ just nothing
  failed s h = cong just h

  present : ∀ {u : Maybe Slot} → nothing ≢ u → map epochInfoSlotToUTCTime u ≢ nothing
  present {nothing} h = ⊥-elim (h refl)
  present {just _} _ = λ ()

  literal : ∀ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) → C.TimeConversion env st tx
  literal env st tx (_ , h) = present {proj₂ (TxBody.txVldt (Tx.body tx))} h

import ValueGuard
import Data.Integer as Int
import Data.Integer.Properties as IntProps

module Accounting (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Certs govStructure using (DecEq-DepositPurpose)
  open import Data.Nat using (_∸_; zero; suc)
  module V = U txs abs
  module AddrChecks = Addresses txs abs
  module C = Combined txs abs
  module B = ValueGuard

  refund-part : ∀ m n → (n ∸ m) ≡ negPart (m Int.⊖ n)
  refund-part zero zero = refl
  refund-part zero (suc n) = refl
  refund-part (suc m) zero = refl
  refund-part (suc m) (suc n) =
    trans (refund-part m n) (sym (cong negPart (IntProps.[1+m]⊖[1+n]≡m⊖n m n)))

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open Tx tx
    open TxBody body
    pp = V.UTxOEnv.pparams env
    deps = V.UTxOState.deposits st
    before = getCoin deps
    after = getCoin (V.updateDeposits pp body deps)
    spent = V.balance (V.UTxOState.utxo st ∣ txIns)
    paid = V.balance (V.outs body)
    withdrawals = getCoin txWithdrawals

    consumed-eq : V.consumed pp st body ≡
      ((spent +ᵛ mint) +ᵛ inject (before ∸ after)) +ᵛ inject withdrawals
    consumed-eq = cong (λ n → ((spent +ᵛ mint) +ᵛ inject n) +ᵛ inject withdrawals)
      (sym (refund-part after before))

    produced-eq : V.produced pp st body ≡
      ((paid +ᵛ inject txFee) +ᵛ inject (after ∸ before)) +ᵛ inject txDonation
    produced-eq = cong (λ n → ((paid +ᵛ inject txFee) +ᵛ inject n) +ᵛ inject txDonation)
      (sym (∸≡posPart⊖ {after} {before}))

    Pair = C.Conservation env st tx × C.NoCoinMint env st tx
    Guard = B.value _+ᵛ_ inject coin spent mint paid withdrawals txFee txDonation before after

    sound : Pair → B.value _+ᵛ_ inject coin spent mint paid withdrawals txFee txDonation before after
    sound (eq , z) = trans (sym consumed-eq) (trans eq produced-eq) , z

    complete : B.value _+ᵛ_ inject coin spent mint paid withdrawals txFee txDonation before after → Pair
    complete (eq , z) = trans consumed-eq (trans eq (sym produced-eq)) , z

    Covered = AddrChecks.Covered env st tx × Guard

    module _ {post : V.UTxOState} where
      Step = env V.⊢ st ⇀⦇ tx ,UTXO⦈ post
      Next = env V.⊢ st ⇀⦇ tx ,UTXOS⦈ post

      decompose : Step → Covered × Next
      decompose h with AddrChecks.decompose env st tx h
      ... | prev , (g , m , _) , step = (prev , sound (g , m)) , step

      assemble : Covered × Next → Step
      assemble ((prev , guard) , step) with complete guard
      ... | g , m = AddrChecks.assemble env st tx
        (prev , (g , m , UpperMapping.literal txs abs env st tx) , step)

      exact : Step ⇔ (Covered × Next)
      exact = mk⇔ decompose assemble

import ScriptsGuard

module PhaseTwo (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open SV txs abs using (collectP2ScriptsWithContext; evalP2Scripts)
  open Certs govStructure using (DecEq-DepositPurpose)
  module B = ScriptsGuard
  module V = U txs abs
  module Previous = Accounting txs abs

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open Tx tx
    open TxBody body
    open V.UTxOState st
    pp = V.UTxOEnv.pparams env
    evaluated = evalP2Scripts (collectP2ScriptsWithContext pp tx utxo)
    certOK = V.ValidCertDeposits pp deposits txCerts
    ordinary = V.⟦ (utxo ∣ txIns ᶜ) ∪ˡ V.outs body , fees Nat.+ txFee ,
      V.updateDeposits pp body deposits , donations Nat.+ txDonation ⟧ᵘ
    collateral = V.⟦ (utxo ∣ collateralInputs ᶜ) ∪ˡ V.collateralOuts body ,
      fees Nat.+ V.collateralFees body utxo , deposits , donations ⟧ᵘ

    module _ {post : V.UTxOState} where
      Step = env V.⊢ st ⇀⦇ tx ,UTXOS⦈ post
      Guard = B.scripts evaluated isValid certOK ordinary collateral post

      sound : Step → B.scripts evaluated isValid certOK ordinary collateral post
      sound (V.Scripts-Yes (c , e , ok)) = inj₁ (c , e , ok , refl)
      sound (V.Scripts-No (e , bad)) = inj₂ (e , bad , refl)

      complete : B.scripts evaluated isValid certOK ordinary collateral post → Step
      complete (inj₁ (c , e , ok , refl)) = V.Scripts-Yes (c , e , ok)
      complete (inj₂ (e , bad , refl)) = V.Scripts-No (e , bad)

      StepUTXO = env V.⊢ st ⇀⦇ tx ,UTXO⦈ post
      exact : StepUTXO ⇔ (Previous.Covered env st tx × Guard)
      exact = mk⇔
        (λ h → let g , s = Previous.decompose env st tx h in g , sound s)
        (λ where (g , s) → Previous.assemble env st tx (g , complete s))

import MapGuard

module MapUpdate (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Equivalence using (to; from)
  module B = MapGuard
  module V = U txs abs
  module P2 = PhaseTwo txs abs

  module _ (old : UTxO) (spent : ℙ TxIn) (generated : UTxO) (k : TxIn) (o : TxOut) where
    left = old ∣ spent ᶜ
    updated = left ∪ˡ generated
    kept = k ∉ spent
    prior = (k , o) ∈ old ˢ
    present = k ∈ dom old
    fresh = (k , o) ∈ generated ˢ
    Member = (k , o) ∈ updated ˢ

    survives : k ∈ dom left ⇔ (kept × present)
    survives = mk⇔ forward backward
      where
        forward : k ∈ dom left → kept × present
        forward h with from dom∈ h
        ... | v , p with from ∈-filter p
        ... | keep , q = keep , to dom∈ (v , q)

        backward : kept × present → k ∈ dom left
        backward (keep , h) with from dom∈ h
        ... | v , p = to dom∈ (v , to ∈-filter (keep , p))

    split : Member → (kept × prior) ⊎ (¬ (kept × present) × fresh)
    split h with from ∈-∪ h
    ... | inj₁ p = inj₁ (from ∈-filter p)
    ... | inj₂ p with from ∈-filter p
    ... | absent , q = inj₂ ((absent ∘ from survives) , q)

    sound : Member → B.entry kept prior present fresh
    sound = split

    complete : B.entry kept prior present fresh → Member
    complete (inj₁ p) = to ∈-∪ (inj₁ (to ∈-filter p))
    complete (inj₂ (absent , q)) = to ∈-∪ (inj₂ (to ∈-filter ((absent ∘ to survives) , q)))

    exact : Member ⇔ B.entry kept prior present fresh
    exact = mk⇔ sound complete

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) (k : TxIn) (o : TxOut) where
    open Tx tx
    open TxBody body
    u = V.UTxOState.utxo st
    Has : V.UTxOState → Set
    Has post = (k , o) ∈ V.UTxOState.utxo post ˢ

    ordinary : Has (P2.ordinary env st tx) ⇔ B.entry (k ∉ txIns) ((k , o) ∈ u ˢ)
      (k ∈ dom u) ((k , o) ∈ V.outs body ˢ)
    ordinary = exact u txIns (V.outs body) k o

    collateral : Has (P2.collateral env st tx) ⇔ B.entry (k ∉ collateralInputs) ((k , o) ∈ u ˢ)
      (k ∈ dom u) ((k , o) ∈ V.collateralOuts body ˢ)
    collateral = exact u collateralInputs (V.collateralOuts body) k o

module Determinism (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  module V = U txs abs
  module P2 = PhaseTwo txs abs
  module Val = Accounting txs abs
  open TransactionStructure txs

  conflict : ∀ {b : Bool} → b ≡ true → b ≡ false → ⊥
  conflict refl ()

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx)
           {a b : V.UTxOState} where
    utxos : env V.⊢ st ⇀⦇ tx ,UTXOS⦈ a → env V.⊢ st ⇀⦇ tx ,UTXOS⦈ b → a ≡ b
    utxos s t with P2.sound env st tx s | P2.sound env st tx t
    ... | inj₁ (_ , _ , _ , x) | inj₁ (_ , _ , _ , y) = trans x (sym y)
    ... | inj₂ (_ , _ , x) | inj₂ (_ , _ , y) = trans x (sym y)
    ... | inj₁ (_ , _ , yesFlag , _) | inj₂ (_ , noFlag , _) = ⊥-elim (conflict yesFlag noFlag)
    ... | inj₂ (_ , noFlag , _) | inj₁ (_ , _ , yesFlag , _) = ⊥-elim (conflict yesFlag noFlag)

    utxo : env V.⊢ st ⇀⦇ tx ,UTXO⦈ a → env V.⊢ st ⇀⦇ tx ,UTXO⦈ b → a ≡ b
    utxo s t = utxos (proj₂ (Val.decompose env st tx s)) (proj₂ (Val.decompose env st tx t))

module Resolution (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Equivalence using (to; from)
  module V = U txs abs

  module _ (env : V.UTxOEnv) (st : V.UTxOState) (tx : Tx) where
    open TxBody (Tx.body tx)
    u = V.UTxOState.utxo st
    required = txIns ∪ refInputs ∪ collateralInputs
    Found = ∀ (k : TxIn) → k ∈ required → ∃ λ (o : TxOut) → (k , o) ∈ u ˢ

    exact : (required ⊆ dom u) ⇔ Found
    exact = mk⇔ (λ h k p → from dom∈ (h p)) (λ h {k} p → to dom∈ (h k p))

    resolve : ∀ {post} → env V.⊢ st ⇀⦇ tx ,UTXO⦈ post → Found
    resolve (V.UTXO-inductive (_ , cover , _)) = to exact cover

import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueProps
import Relation.Nullary as Nullary
import GeneratedGuard

module Generated (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Equivalence using (to; from)
  module V = U txs abs
  module B = GeneratedGuard

  distinct : ∀ {i : ℕ} {is : List ℕ} (xs : List TxOut) → L.All (i ≢_) is →
    L.All (λ p → i ≢ proj₁ p) (ListOps.zip is xs)
  distinct {is = []} [] _ = L.[]
  distinct {is = _ ∷ _} [] _ = L.[]
  distinct (_ ∷ _) L.[] = L.[]
  distinct (_ ∷ xs) (p L.∷ ps) = p L.∷ distinct xs ps

  retain : (same : ∀ (x y : ℕ × TxOut) → Dec (proj₁ x ≡ proj₁ y)) →
    ∀ {is} (xs : List TxOut) → Unique.Unique is →
    ListOps.deduplicate same (ListOps.zip is xs) ≡ ListOps.zip is xs
  retain same {[]} [] _ = refl
  retain same {_ ∷ _} [] _ = refl
  retain same (_ ∷ _) Unique.[] = refl
  retain same {i ∷ is} (x ∷ xs) (p Unique.∷ ps)
    rewrite retain same xs ps =
      cong ((i , x) ∷_) (ListProps.filter-all (Nullary.¬? ∘ same (i , x)) (distinct xs p))

  opaque
    unfolding V.ixTxOuts

    indexed : ∀ (xs : List TxOut) →
      (fromListᵐ (V.ixTxOuts xs)) ˢ ≡ fromList (V.ixTxOuts xs)
    indexed xs = cong fromList (retain (λ x y → proj₁ x ≟ proj₁ y) xs
      (UniqueProps.upTo⁺ (length xs)))

  module _ (b : TxBody) (k : TxIn) (o : TxOut) where
    open TxBody b

    Occurs = ∃ λ (i : ℕ) → k ≡ (txId , i) × (i , o) ∈ fromList (V.ixTxOuts txOuts)

    opaque
      unfolding V.outs V.collateralOuts

      ordinary : (k , o) ∈ V.outs b ˢ ⇔ Occurs
      ordinary = mk⇔ forward backward
        where
          forward : (k , o) ∈ V.outs b ˢ → Occurs
          forward h with from ∈-map h
          ... | (i , x) , eq , p = i , cong proj₁ eq ,
            subst (λ y → (i , y) ∈ fromList (V.ixTxOuts txOuts)) (sym (cong proj₂ eq))
              (subst ((i , x) ∈_) (indexed txOuts) p)

          backward : Occurs → (k , o) ∈ V.outs b ˢ
          backward (i , eq , p) = to ∈-map ((i , o) , cong (_, o) eq ,
            subst ((i , o) ∈_) (sym (indexed txOuts)) p)

      optional : ∀ r → (k , o) ∈ (maybe′ (singletonᵐ (txId , length txOuts)) ∅ᵐ r) ˢ ⇔
        (k ≡ (txId , length txOuts) × r ≡ just o)
      optional nothing = mk⇔ (λ h → ⊥-elim (Properties.∉-∅ h)) λ where (_ , ())
      optional (just x) = mk⇔
        (λ h → let eq = from ∈-singleton h in cong proj₁ eq , cong just (sym (cong proj₂ eq)))
        (λ where (eq , refl) → to ∈-singleton (cong (_, o) eq))

      collateral : (k , o) ∈ V.collateralOuts b ˢ ⇔
        (k ≡ (txId , length txOuts) × collateralReturn ≡ just o)
      collateral = optional collateralReturn

    At : ℕ → Set
    At i = (i , o) ∈ fromList (V.ixTxOuts txOuts)

    sound : (k , o) ∈ V.outs b ˢ → B.generated (txId ,_) k At
    sound = to ordinary

    complete : B.generated (txId ,_) k At → (k , o) ∈ V.outs b ˢ
    complete = from ordinary

import FundingGuard

module Funding (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Equivalence using (to; from)
  module B = FundingGuard
  module V = U txs abs

  module _ (old : UTxO) (wanted : ℙ TxIn) (k : TxIn) (o : TxOut) where
    selected = k ∈ wanted
    prior = (k , o) ∈ old ˢ
    Member = (k , o) ∈ (old ∣ wanted) ˢ

    sound : Member → B.funding selected prior
    sound h = from ∈-filter h

    complete : B.funding selected prior → Member
    complete h = to ∈-filter h

  module _ (st : V.UTxOState) (b : TxBody) (k : TxIn) (o : TxOut) where
    open TxBody b
    u = V.UTxOState.utxo st

    spending : (k , o) ∈ (u ∣ txIns) ˢ ⇔ B.funding (k ∈ txIns) ((k , o) ∈ u ˢ)
    spending = mk⇔ (sound u txIns k o) (complete u txIns k o)

    collateral : (k , o) ∈ (u ∣ collateralInputs) ˢ ⇔ B.funding (k ∈ collateralInputs) ((k , o) ∈ u ˢ)
    collateral = mk⇔ (sound u collateralInputs k o) (complete u collateralInputs k o)

import DepositEvidence
import DepositGuard

module Deposit (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  module B = DepositGuard
  module V = U txs abs
  open TransactionStructure txs
  open Certs govStructure
  open DepositEvidence.Proof txs abs using (At; change; unique; edited; result; exact)

  module _ (d : Deposits)
           (k : DepositPurpose)
           (e : B.Edit) (x y : Maybe Coin) (prior : At d k x) where
    sound : At (change d k e) k y → B.deposit e x y
    sound = unique (change d k e) k (B.apply e x) y (edited d k e x prior)

    complete : B.deposit e x y → At (change d k e) k y
    complete eq = subst (At (change d k e) k) eq (edited d k e x prior)

  module _ (pp : PParams) (b : TxBody) (d : Deposits) (k : DepositPurpose)
           (x y : Maybe Coin) (prior : At d k x) where
    update-at : At (V.updateDeposits pp b d) k y ⇔ (result pp k b x ≡ y)
    update-at = mk⇔ (unique (V.updateDeposits pp b d) k _ y (exact pp k b d x prior))
      (λ eq → subst (At (V.updateDeposits pp b d) k) eq (exact pp k b d x prior))
