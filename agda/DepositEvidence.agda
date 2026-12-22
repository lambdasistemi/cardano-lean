{-# OPTIONS --safe #-}
module DepositEvidence where

open import Ledger.Prelude
open import Ledger.Core.Specification.Crypto
open import Ledger.Core.Specification.Epoch
open import Ledger.Conway.Specification.Abstract
open import Ledger.Conway.Specification.Transaction
import Ledger.Conway.Specification.Utxo as U
import Ledger.Conway.Specification.Certs as Certs
import DepositGuard as B

module Proof (txs : TransactionStructure) (abs : AbstractFunctions txs) where
  open TransactionStructure txs
  open Certs govStructure
  open Equivalence using (to; from)
  module V = U txs abs

  At : Deposits → DepositPurpose → Maybe Coin → Set
  At d k nothing = k ∉ dom d
  At d k (just v) = (k , v) ∈ d ˢ

  unique : ∀ (d : Deposits) k x y → At d k x → At d k y → x ≡ y
  unique d k nothing nothing p q = refl
  unique d k nothing (just v) p q = ⊥-elim (p (to dom∈ (v , q)))
  unique d k (just v) nothing p q = ⊥-elim (q (to dom∈ (v , p)))
  unique d k (just v) (just w) p q = cong just (d .proj₂ p q)

  onKey : DepositPurpose → DepositPurpose → B.Edit → B.Edit
  onKey k j e with k ≟ j
  ... | yes _ = e
  ... | no _ = B.keep

  module _ (d : Deposits) (k j : DepositPurpose) (n : Coin) where
    delta : Deposits
    delta = ❴ j , n ❵

    absent : k ≢ j → k ∉ dom delta
    absent ne h with from dom∈ h
    ... | _ , p = ne (cong proj₁ (from ∈-singleton p))

    plusVal : ∀ x → At d k x → (h : k ∈ dom d ∪ dom delta) →
      just (∥ d ∪⁺ delta ∥ h) ≡ B.apply (onKey k j (B.add n)) x
    plusVal x p h with k ∈? dom d | k ∈? dom delta | k ≟ j
    ... | _ | yes r | no ne = ⊥-elim (absent ne r)
    ... | _ | no r | yes eq = ⊥-elim (r (to dom∈ (n , to ∈-singleton (cong (_, n) eq))))
    ... | yes l | yes r | yes eq with x
    ...   | nothing = ⊥-elim (p l)
    ...   | just m = cong just (cong₂ _+ℕ_ (∈-lookup d k l p)
        (∈-lookup delta k r (to ∈-singleton (cong (_, n) eq))))
    plusVal x p h | no l | yes r | yes eq with x
    ...   | nothing = cong just (∈-lookup delta k r (to ∈-singleton (cong (_, n) eq)))
    ...   | just m = ⊥-elim (l (to dom∈ (m , p)))
    plusVal x p h | yes l | no r | no ne with x
    ...   | nothing = ⊥-elim (p l)
    ...   | just m = cong just (∈-lookup d k l p)
    plusVal x p h | no l | no r | _ with from ∈-∪ h
    ...   | inj₁ m = ⊥-elim (l m)
    ...   | inj₂ m = ⊥-elim (r m)

    plus : ∀ x → At d k x → At (d ∪⁺ delta) k (B.apply (onKey k j (B.add n)) x)
    plus x p with k ∈? (dom d ∪ dom delta)
    ... | yes u with from ∈-map (incl-set-proj₁⊇ {X = dom d ∪ dom delta} u)
    ...   | (_ , h) , refl , mem =
      subst (At (d ∪⁺ delta) k) (plusVal x p h) (to ∈-map ((_ , h) , refl , mem))
    plus x p | no u with k ≟ j
    ... | yes eq = ⊥-elim (u (to ∈-∪ (inj₂ (to dom∈ (n , to ∈-singleton (cong (_, n) eq))))))
    ... | no ne with x
    ...   | just m = ⊥-elim (u (to ∈-∪ (inj₁ (to dom∈ (m , p)))))
    ...   | nothing = missing
      where
        missing : k ∉ dom (d ∪⁺ delta)
        missing h with from dom∈ h
        ... | _ , q with from ∈-map q
        ... | (_ , mem) , refl , _ = u mem

    pool : ∀ x → At d k x → At (d ∪ˡ delta) k (B.apply (onKey k j (B.pool n)) x)
    pool (just m) p with k ≟ j
    ... | yes _ = to ∈-∪ (inj₁ p)
    ... | no _ = to ∈-∪ (inj₁ p)
    pool nothing p with k ≟ j
    ... | yes eq = to ∈-∪ (inj₂ (to ∈-filter (p , to ∈-singleton (cong (_, n) eq))))
    ... | no ne = missing
      where
        missing : k ∉ dom (d ∪ˡ delta)
        missing h with from dom∈ h
        ... | m , q with from ∈-∪ q
        ...   | inj₁ l = p (to dom∈ (m , l))
        ...   | inj₂ r = absent ne (to dom∈ (m , proj₂ (from ∈-filter r)))

  dropKey : ∀ (d : Deposits) k j x → At d k x →
    At (d ∣ ❴ j ❵ ᶜ) k (B.apply (onKey k j B.remove) x)
  dropKey d k j x p with k ≟ j
  ... | yes eq = missing
    where
      missing : k ∉ dom (d ∣ ❴ j ❵ ᶜ)
      missing h with from dom∈ h
      ... | m , q = proj₁ (from ∈-filter q) (to ∈-singleton eq)
  ... | no ne with x
  ...   | just m = to ∈-filter ((ne ∘ from ∈-singleton) , p)
  ...   | nothing = missing
    where
      missing : k ∉ dom (d ∣ ❴ j ❵ ᶜ)
      missing h with from dom∈ h
      ... | m , q = p (to dom∈ (m , proj₂ (from ∈-filter q)))

  module _ (pp : PParams) (k : DepositPurpose) where
    edit : DCert → B.Edit
    edit (reg c _) = onKey k (CredentialDeposit c) (B.add (PParams.keyDeposit pp))
    edit (delegate c _ _ n) = onKey k (CredentialDeposit c) (B.add n)
    edit (regpool kh _) = onKey k (PoolDeposit kh) (B.pool (PParams.poolDeposit pp))
    edit (regdrep c n _) = onKey k (DRepDeposit c) (B.add n)
    edit (dereg c _) = onKey k (CredentialDeposit c) B.remove
    edit (deregdrep c _) = onKey k (DRepDeposit c) B.remove
    edit (retirepool _ _) = B.keep
    edit (ccreghot _ _) = B.keep

    certs : List DCert → Maybe Coin → Maybe Coin
    certs [] x = x
    certs (c ∷ cs) x = certs cs (B.apply (edit c) x)

    foldCerts : ∀ cs d x → At d k x → At (V.updateCertDeposits pp cs d) k (certs cs x)
    foldCerts [] d x h = h
    foldCerts (reg c v ∷ cs) d x h = foldCerts cs _ _ (plus d k (CredentialDeposit c) (PParams.keyDeposit pp) x h)
    foldCerts (delegate c _ _ n ∷ cs) d x h = foldCerts cs _ _ (plus d k (CredentialDeposit c) n x h)
    foldCerts (regpool kh _ ∷ cs) d x h = foldCerts cs _ _ (pool d k (PoolDeposit kh) (PParams.poolDeposit pp) x h)
    foldCerts (regdrep c n _ ∷ cs) d x h = foldCerts cs _ _ (plus d k (DRepDeposit c) n x h)
    foldCerts (dereg c _ ∷ cs) d x h = foldCerts cs _ _ (dropKey d k (CredentialDeposit c) x h)
    foldCerts (deregdrep c _ ∷ cs) d x h = foldCerts cs _ _ (dropKey d k (DRepDeposit c) x h)
    foldCerts (retirepool _ _ ∷ cs) d x h = foldCerts cs d x h
    foldCerts (ccreghot _ _ ∷ cs) d x h = foldCerts cs d x h

    module _ (tid : TxId) where
      price = PParams.govActionDeposit pp
      proposal : List GovProposal → B.Edit
      proposal ps = onKey k (GovActionDeposit (tid , length ps)) (B.add price)

      proposals : List GovProposal → Maybe Coin → Maybe Coin
      proposals [] x = x
      proposals (_ ∷ ps) x = B.apply (proposal ps) (proposals ps x)

      foldProposals : ∀ ps d x → At d k x →
        At (V.updateProposalDeposits ps tid price d) k (proposals ps x)
      foldProposals [] d x h = h
      foldProposals (_ ∷ ps) d x h = plus (V.updateProposalDeposits ps tid price d) k
        (GovActionDeposit (tid , length ps)) price (proposals ps x) (foldProposals ps d x h)

    module _ (b : TxBody) where
      open TxBody b
      result : Maybe Coin → Maybe Coin
      result x = certs txCerts (proposals txId txGovProposals x)

      exact : ∀ d x → At d k x → At (V.updateDeposits pp b d) k (result x)
      exact d x h = foldCerts txCerts (V.updateProposalDeposits txGovProposals txId
        (PParams.govActionDeposit pp) d) (proposals txId txGovProposals x)
        (foldProposals txId txGovProposals d x h)

  change : Deposits → DepositPurpose → B.Edit → Deposits
  change d k B.keep = d
  change d k B.remove = d ∣ ❴ k ❵ ᶜ
  change d k (B.add n) = d ∪⁺ ❴ k , n ❵
  change d k (B.pool n) = d ∪ˡ ❴ k , n ❵

  same : ∀ k e → onKey k k e ≡ e
  same k e with k ≟ k
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  edited : ∀ d k e x → At d k x → At (change d k e) k (B.apply e x)
  edited d k B.keep x h = h
  edited d k B.remove x h = subst (λ e → At (change d k B.remove) k (B.apply e x))
    (same k B.remove) (dropKey d k k x h)
  edited d k (B.add n) x h = subst (λ e → At (change d k (B.add n)) k (B.apply e x))
    (same k (B.add n)) (plus d k k n x h)
  edited d k (B.pool n) x h = subst (λ e → At (change d k (B.pool n)) k (B.apply e x))
    (same k (B.pool n)) (pool d k k n x h)
