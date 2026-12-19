/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Paillier.Algebra
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lindell '17 Two-Party ECDSA: Algebraic Core and Fixed-Instance Steps

Algebraic execution, correctness, fixed-instance ideal-sampling simulation steps, and an active
selective-failure counterexample toward Yehuda Lindell's Paillier-assisted two-party ECDSA signing
protocol ([Lindell2017ECDSA]; [Lindell2021ECDSA]) over an abstract prime-order group `G`
represented additively as a `ZMod q`-module (`[Fact q.Prime]`).

## Protocol overview

1. **Abstract Prime-Order Group ECDSA**: over `[AddCommGroup G] [Module (ZMod q) G]` with generator
   `g : G` and projection `rx : G → ZMod q` (representing the curve-point `x`-coordinate map modulo
   `q`, [JohnsonMenezesVanstone2001]), signing computes `R = k • g`, `r = rx R`,
   `s = k⁻¹ * (m' + r * x)`; verification checks `r ≠ 0`, `s ≠ 0`, and
   `rx ((s⁻¹ * m') • g + (s⁻¹ * r) • Q) = r`.
2. **Multiplicative Key Shares & Paillier-Assisted 2P Signing**: Parties 1 and 2 hold
   multiplicative key shares `x₁, x₂ ∈ (ZMod q)ˣ` with joint public key `Q = (x₁ * x₂) • g` and
   Paillier encryption `c_key = Enc_N(x₁)`. In signing with multiplicative nonces
   `k₁, k₂ ∈ (ZMod q)ˣ`, `R = (k₁ * k₂) • g`, and `r = rx R`, Party 2 draws blinding
   `ρ ← U([0, B_ρ))` and homomorphically computes
   `c₃ = Enc_N(ρ * q + m̃ + ṽ * x₁)` via `Paillier.oneAddPowHom` and rerandomization, where
   `m̃ = (k₂⁻¹ * m').val` and `ṽ = (k₂⁻¹ * r * x₂).val`. Under the no-wraparound guard
   `B_ρ * q + q ^ 2 ≤ N`, Party 1 decrypts `s' = Dec_sk(c₃)` without wraparound modulo `N` and
   finishes `s = k₁⁻¹ * (s' : ZMod q)`.
3. **Fixed-Instance Simulation Steps & Active Selective-Failure Counterexample**:
   - *Corrupt Party 1* (`lindell_party1_stat_sim_le`, `lindell_party1_c3_stat_sim_le`,
     `lindell_party1_session_view_stat_sim_le`): simulating `s'_sim = ρ_sim * q + (k₁ * s).val`
     without `(x₂, k₂)` achieves statistical distance `≤ (q : ℝ) / B_ρ`, which combined with
     `B_ρ * q + q ^ 2 ≤ N` gives `q ^ 2 * 2 ^ σ + q ^ 2 ≤ N` (`lindell_modulus_sizing_bound`).
   - *Semi-Honest Corrupt Party 2* (`eval_lindellParty2RealView_eq_hybrid`): for a passive
     (honest-`c₃`, non-aborting) Party 2, a zero-loss hybrid replaces Party 1's genuine Schnorr
     proofs of knowledge (`SigmaProtocol.schnorr`) with special-HVZK simulated transcripts on
     `ecdsaSignSession`. Remaining ciphertext hybridization replacing `c_key = Enc_N(x₁)` by
     `Enc_N(0)` and word-level Paillier IND-CPA/DCR reductions belong in #13744 alongside uniform
     `IsPPT` realization.
   - *Active Selective-Failure Counterexample* (`lindell_malformed_c3_leakage`,
     `lindell_malformed_c3_verify_eq_decide`): omitting ZK well-formedness proofs of `c_key`/`c₃`
     lets a malicious Party 2 craft `lindellMaliciousC3` exploiting Paillier's additive homomorphism
     so that `c₃` wraps around `N` iff `x₁.val ≥ τ`, turning Party 1's verification output (under
     the elliptic-curve 2-to-1 condition `rx (a • g) = rx (b • g) → a = b ∨ a = -b` and
     `2 * k₁ * s ≠ N mod q`) into `decide (x₁.val < τ)` (1 bit of `x₁` per query).

## Scope and limitations

* **Fixed-instance exact-`PMF` ideal sampling (tracked in
  [#13744](https://github.com/cslib-community/cslib-frontier/issues/13744))**: Every definition and
  security bound here fixes a concrete `(q, G, N, B_ρ, m')` with exact `ProbComp.uniform` sampling
  on `(ZMod q)ˣ`, `Fin B_ρ`, and `(ZMod N)ˣ` (`paillierEncrypt`). Section 3B models only a
  semi-honest (honest-`c₃`, non-aborting) Party 2 whose `lindellParty2RealView` sets `sig`
  directly to `ecdsaSign` rather than decrypting via `lindellParty2Msg`/`lindellParty1Finish`;
  `lindellParty1RealView` computes `sig.2` via `lindellParty1Finish` from `lindellParty1RealC3`
  (agreeing with `ecdsaSign` under `N.Coprime N.totient` and `B_ρ * q + q ^ 2 ≤ N` in
  `lindell_party1_session_view_stat_sim_le`); and `lindellParty1SimView` and
  `lindellParty2HybridView` read `sess.noncePoint` directly from `ecdsaSignSession` (matching
  `ecdsaRecoverNoncePoint g sess.pk m' sess.sig` on `sess.sig.2 ≠ 0` by
  `ecdsaRecoverNoncePoint_ecdsaSign`, while carrying strictly more information on `sess.sig.2 = 0`).
  Interactive commitments/coin-tossing, Paillier key/range ZK proofs, rewinding extraction,
  word-level PPT realization over `PrimeOrderGroupFamily` and `BalancedModulus.Desc`, bridging
  `Paillier.encrypt`'s dyadic sampler via `Paillier.closeTo_encrypt_paillierEncrypt` and
  `Paillier.closeTo_addCiphertexts`, semi-honest `c_key` hybridization and asymptotic reduction to
  `Paillier.DCR.indcpaOn_paillier`, and multi-session composition remain open in #13744.
* **Bibliography provenance**: Bibliographic metadata for [Lindell2017ECDSA], [Lindell2021ECDSA],
  [JohnsonMenezesVanstone2001], and [Paillier1999] was checked via Crossref; the primary PDFs were
  not inspected locally, so internal section, protocol, and theorem locators are omitted. Concrete
  Paillier arithmetic builds on `Cslib.Crypto.Paillier` ([KatzLindell2020]) and Schnorr PoK
  simulations build on `Cslib.Crypto.Protocols.SigmaProtocol` ([Schnorr1991]).

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.ECDSASignSession`, `ecdsaPublicKey`, `ecdsaSign`,
  `ecdsaRecoverNoncePoint`, `ecdsaVerify`, `ecdsaSignSession`: abstract prime-order group ECDSA.
* `Cslib.Crypto.Protocols.Threshold.lindellJointPublicKey`, `lindellMtilde`, `lindellVtilde`,
  `lindellEvalC3`, `lindellParty2Msg`, `lindellParty1Finish`, `lindell2PSign`: two-party ECDSA
  signing step and helper arithmetic.
* `Cslib.Crypto.Protocols.Threshold.LindellParty1View`, `lindellParty1RealSPrime`,
  `lindellParty1SimSPrime`, `lindellParty1RealC3`, `lindellParty1SimC3`,
  `lindellParty1RealView`, `lindellParty1SimView`: Corrupt-Party-1 real and simulated views.
* `Cslib.Crypto.Protocols.Threshold.LindellParty2State`, `LindellParty2View`,
  `lindellParty2RealView`, `lindellParty2HybridView`: semi-honest Corrupt-Party-2 real and
  Schnorr-HVZK hybrid views.
* `Cslib.Crypto.Protocols.Threshold.lindellMaliciousOffset`, `lindellMaliciousC3`: active
  selective-failure ciphertext when ZK checks are omitted.

## Main results

* `Cslib.Crypto.Protocols.Threshold.ecdsaVerify_ecdsaSign`, `ecdsaRecoverNoncePoint_ecdsaSign`:
  ECDSA correctness and nonce recovery.
* `Cslib.Crypto.Protocols.Threshold.lindell_mta_no_wraparound`, `lindell2PSign_eq_ecdsaSign`,
  `lindell2PSign_correct`: exact signing correctness under `B_ρ * q + q ^ 2 ≤ N`.
* `Cslib.Crypto.Protocols.Threshold.lindell_party1_stat_sim_le`,
  `lindell_party1_c3_stat_sim_le`, `lindell_party1_session_view_stat_sim_le`,
  `lindell_modulus_sizing_bound`: Corrupt-Party-1 statistical simulation steps (`≤ q / B_ρ`) and
  modulus sizing.
* `Cslib.Crypto.Protocols.Threshold.eval_lindellParty2RealView_eq_hybrid`: semi-honest
  Corrupt-Party-2 Schnorr HVZK hybrid equivalence.
* `Cslib.Crypto.Protocols.Threshold.lindell_malformed_c3_leakage`,
  `lindell_malformed_c3_verify_eq_decide`: active 1-bit selective-failure counterexample.

## References

* [Y. Lindell, *Fast Secure Two-Party ECDSA Signing* (CRYPTO 2017)][Lindell2017ECDSA];
  journal version [*Journal of Cryptology* 34(4) (2021)][Lindell2021ECDSA].
* [D. Johnson, A. Menezes, S. Vanstone, *The Elliptic Curve Digital Signature Algorithm
  (ECDSA)*][JohnsonMenezesVanstone2001].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Chapter 15;
  original cryptosystem [P. Paillier, EUROCRYPT '99][Paillier1999].
* [C.-P. Schnorr, *Efficient Signature Generation by Smart Cards*][Schnorr1991].
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Abstract Prime-Order Group ECDSA -/

section AbstractECDSA

/-- Transcript bundle of an abstract single-party ECDSA key-generation and signing session: secret
key `x`, ephemeral nonce `k`, public key `pk`, nonce point `noncePoint`, and signature `sig`. -/
@[ext] structure ECDSASignSession (q : ℕ) (G : Type) where
  /-- Secret signing key in `(ZMod q)ˣ`. -/
  x : (ZMod q)ˣ
  /-- Ephemeral nonce in `(ZMod q)ˣ`. -/
  k : (ZMod q)ˣ
  /-- Public verification key `Q = x • g`. -/
  pk : G
  /-- Nonce commitment `R = k • g`. -/
  noncePoint : G
  /-- ECDSA signature pair `(r, s)`. -/
  sig : ZMod q × ZMod q

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Public verification key `Q = x • g` corresponding to secret key `x ∈ (ZMod q)ˣ`. -/
@[expose] def ecdsaPublicKey (g : G) (x : (ZMod q)ˣ) : G :=
  (x : ZMod q) • g

/-- Abstract prime-order group ECDSA signing ([JohnsonMenezesVanstone2001]): from secret key
`x ∈ (ZMod q)ˣ`, ephemeral nonce `k ∈ (ZMod q)ˣ`, and hashed message `m' : ZMod q`, returns `(r, s)`
with `r = rx (k • g)` and `s = k⁻¹ * (m' + r * x)`. -/
@[expose] def ecdsaSign (g : G) (rx : G → ZMod q) (x k : (ZMod q)ˣ) (m' : ZMod q) :
    ZMod q × ZMod q :=
  let r := rx ((k : ZMod q) • g)
  (r, (k : ZMod q)⁻¹ * (m' + r * (x : ZMod q)))

/-- Nonce-point reconstruction `(s⁻¹ * m') • g + (s⁻¹ * r) • Q` performed by ECDSA verification
(recovering `k • g` when `s ≠ 0` by `ecdsaRecoverNoncePoint_ecdsaSign`). -/
@[expose] def ecdsaRecoverNoncePoint (g : G) (Q : G) (m' : ZMod q) (sig : ZMod q × ZMod q) : G :=
  (sig.2⁻¹ * m') • g + (sig.2⁻¹ * sig.1) • Q

/-- Abstract prime-order group ECDSA verification: accepts `(r, s)` iff `r ≠ 0`, `s ≠ 0`, and
`rx ((s⁻¹ * m') • g + (s⁻¹ * r) • Q) = r`. -/
@[expose] def ecdsaVerify (g : G) (rx : G → ZMod q) (Q : G) (m' : ZMod q)
    (sig : ZMod q × ZMod q) : Bool :=
  decide (sig.1 ≠ 0 ∧ sig.2 ≠ 0 ∧ rx (ecdsaRecoverNoncePoint g Q m' sig) = sig.1)

omit [Fact q.Prime] in
/-- Characterization of `ecdsaVerify = true`. -/
theorem ecdsaVerify_eq_true_iff (g : G) (rx : G → ZMod q) (Q : G) (m' : ZMod q)
    (sig : ZMod q × ZMod q) :
    ecdsaVerify g rx Q m' sig = true ↔
      sig.1 ≠ 0 ∧ sig.2 ≠ 0 ∧ rx (ecdsaRecoverNoncePoint g Q m' sig) = sig.1 := by
  simp [ecdsaVerify]

private theorem ecdsaRecoverNoncePoint_ecdsaSign_cand (g : G) (rx : G → ZMod q)
    (x k : (ZMod q)ˣ) (m' s' : ZMod q) :
    let sig := ecdsaSign g rx x k m'
    ecdsaRecoverNoncePoint g (ecdsaPublicKey g x) m' (sig.1, s') =
      (s'⁻¹ * ((k : ZMod q) * sig.2)) • g := by
  intro sig
  have hk0 : (k : ZMod q) ≠ 0 := Units.ne_zero k
  have hks : (k : ZMod q) * sig.2 = m' + sig.1 * (x : ZMod q) := by
    simp only [sig, ecdsaSign, mul_inv_cancel_left₀ hk0]
  calc ecdsaRecoverNoncePoint g (ecdsaPublicKey g x) m' (sig.1, s')
      = (s'⁻¹ * m' + s'⁻¹ * sig.1 * (x : ZMod q)) • g := by
          rw [ecdsaRecoverNoncePoint, ecdsaPublicKey, smul_smul, ← add_smul, mul_assoc]
    _ = (s'⁻¹ * (m' + sig.1 * (x : ZMod q))) • g := by congr 1; ring
    _ = (s'⁻¹ * ((k : ZMod q) * sig.2)) • g := by rw [hks]

/-- Whenever `s ≠ 0`, `ecdsaRecoverNoncePoint` recovers the exact nonce point `R = k • g` from
`(Q, m', r, s)`. -/
theorem ecdsaRecoverNoncePoint_ecdsaSign (g : G) (rx : G → ZMod q) (x k : (ZMod q)ˣ)
    (m' : ZMod q) (hs : (ecdsaSign g rx x k m').2 ≠ 0) :
    ecdsaRecoverNoncePoint g (ecdsaPublicKey g x) m' (ecdsaSign g rx x k m') =
      (k : ZMod q) • g := by
  rw [ecdsaRecoverNoncePoint_ecdsaSign_cand g rx x k m' (ecdsaSign g rx x k m').2]
  congr 1
  field_simp [hs]

/-- **ECDSA correctness**: every signature `(r, s) = ecdsaSign g rx x k m'` with `r ≠ 0` and
`s ≠ 0` verifies under `Q = x • g`. -/
theorem ecdsaVerify_ecdsaSign (g : G) (rx : G → ZMod q) (x k : (ZMod q)ˣ) (m' : ZMod q)
    (hr : (ecdsaSign g rx x k m').1 ≠ 0) (hs : (ecdsaSign g rx x k m').2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g x) m' (ecdsaSign g rx x k m') = true := by
  rw [ecdsaVerify_eq_true_iff]
  refine ⟨hr, hs, ?_⟩
  rw [ecdsaRecoverNoncePoint_ecdsaSign g rx x k m' hs]
  rfl

/-- Unified single-party ECDSA key-and-signing session sampling uniform `x, k ∈ (ZMod q)ˣ` and
returning `ECDSASignSession`. Both fixed-instance simulation steps align their ideal worlds with
this exact distribution. -/
@[expose] noncomputable def ecdsaSignSession (g : G) (rx : G → ZMod q) (m' : ZMod q) :
    ProbComp (ECDSASignSession q G) := do
  let x ← ProbComp.uniform (ZMod q)ˣ
  let k ← ProbComp.uniform (ZMod q)ˣ
  return ⟨x, k, ecdsaPublicKey g x, (k : ZMod q) • g, ecdsaSign g rx x k m'⟩

end AbstractECDSA

/-! ### 2. Multiplicative Key Shares & Paillier-Assisted 2P Signing -/

section LindellProtocol

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Joint ECDSA public key `Q = (x₁ * x₂) • g` from multiplicative shares `x₁, x₂ ∈ (ZMod q)ˣ`. -/
@[expose] def lindellJointPublicKey (g : G) (x₁ x₂ : (ZMod q)ˣ) : G :=
  ecdsaPublicKey g (x₁ * x₂)

/-- Party 2's lifted message term `m̃ = (k₂⁻¹ * m').val < q`. -/
@[expose] def lindellMtilde (k₂ : (ZMod q)ˣ) (m' : ZMod q) : ℕ :=
  ((k₂ : ZMod q)⁻¹ * m').val

/-- Party 2's lifted key-share multiplier `ṽ = (k₂⁻¹ * r * x₂).val < q`. -/
@[expose] def lindellVtilde (k₂ x₂ : (ZMod q)ˣ) (r : ZMod q) : ℕ :=
  ((k₂ : ZMod q)⁻¹ * r * (x₂ : ZMod q)).val

/-- Party 2's homomorphic ciphertext computation
`c₃ = (1 + N)^(ρ * q + m̃) * c_key ^ ṽ * r₃ ^ N` in `(ZMod (N ^ 2))ˣ`. -/
@[expose] def lindellEvalC3 (N : ℕ) [NeZero N] (q : ℕ) (c_key : (ZMod (N ^ 2))ˣ)
    (mTilde vTilde ρ : ℕ) (r₃ : (ZMod N)ˣ) : (ZMod (N ^ 2))ˣ :=
  oneAddPowHom N (.ofAdd ((ρ * q + mTilde : ℕ) : ZMod N)) * c_key ^ vTilde * powSelfHom N r₃

/-- Party 2's signing message `c₃` computed solely from `c_key`, its private shares `(x₂, k₂)`,
the nonce x-coordinate `r`, message hash `m'`, blinding `ρ : Fin B_ρ`, and rerandomization
unit `r₃ : (ZMod N)ˣ`. -/
@[expose] def lindellParty2Msg (N : ℕ) [NeZero N] (q B_ρ : ℕ)
    (c_key : (ZMod (N ^ 2))ˣ) (x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q)
    (ρ : Fin B_ρ) (r₃ : (ZMod N)ˣ) : (ZMod (N ^ 2))ˣ :=
  lindellEvalC3 N q c_key (lindellMtilde k₂ m') (lindellVtilde k₂ x₂ r) ρ.val r₃

/-- Party 1's signing finalization: decrypt `c₃` modulo `N`, reduce the recovered integer modulo
`q`, and multiply by `k₁⁻¹`. -/
@[expose] def lindellParty1Finish (N q : ℕ) (t : ℕ) (k₁ : (ZMod q)ˣ)
    (c₃ : (ZMod (N ^ 2))ˣ) : ZMod q :=
  (k₁ : ZMod q)⁻¹ * ((paillierDecrypt N t c₃).val : ZMod q)

/-- Single-execution algebraic 2P ECDSA signing producing `(r, s)` from key ciphertext `c_key`,
shares `x₂, k₁, k₂`, message `m'`, blinding `ρ : Fin B_ρ`, and Paillier rerandomizer `r₃`. -/
@[expose] def lindell2PSign (N : ℕ) [NeZero N] {B_ρ : ℕ} (g : G) (rx : G → ZMod q)
    (c_key : (ZMod (N ^ 2))ˣ) (x₂ k₁ k₂ : (ZMod q)ˣ) (m' : ZMod q)
    (ρ : Fin B_ρ) (r₃ : (ZMod N)ˣ) : ZMod q × ZMod q :=
  let r := rx (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g)
  let c₃ := lindellParty2Msg N q B_ρ c_key x₂ k₂ r m' ρ r₃
  (r, lindellParty1Finish N q N.totient k₁ c₃)

/-- Algebraic homomorphism identity for `lindellEvalC3`: when `c_key` encrypts `x₁_nat` with
randomness `r_key`, `lindellEvalC3` equals the fresh encryption of `ρ * q + m̃ + ṽ * x₁_nat`
with combined randomness `r_key ^ ṽ * r₃`. -/
theorem lindellEvalC3_eq_paillier (N : ℕ) [NeZero N] (q : ℕ) (x₁_nat : ℕ) (r_key : (ZMod N)ˣ)
    (mTilde vTilde ρ : ℕ) (r₃ : (ZMod N)ˣ) :
    lindellEvalC3 N q
        (oneAddPowHom N (.ofAdd (x₁_nat : ZMod N)) * powSelfHom N r_key) mTilde vTilde ρ r₃ =
      oneAddPowHom N (.ofAdd ((ρ * q + mTilde + vTilde * x₁_nat : ℕ) : ZMod N)) *
        powSelfHom N (r_key ^ vTilde * r₃) := by
  unfold lindellEvalC3
  rw [mul_pow, oneAddPowHom_pow, ← map_pow (powSelfHom N),
    ← mul_assoc (oneAddPowHom N (.ofAdd ((ρ * q + mTilde : ℕ) : ZMod N)))
      (oneAddPowHom N (.ofAdd ((vTilde : ZMod N) * (x₁_nat : ZMod N))))
      (powSelfHom N (r_key ^ vTilde)),
    mul_assoc (oneAddPowHom N (.ofAdd ((ρ * q + mTilde : ℕ) : ZMod N)) *
      oneAddPowHom N (.ofAdd ((vTilde : ZMod N) * (x₁_nat : ZMod N)))),
    ← map_mul (oneAddPowHom N), ← map_mul (powSelfHom N)]
  congr 2
  change Multiplicative.ofAdd
    (((ρ * q + mTilde : ℕ) : ZMod N) + (vTilde : ZMod N) * (x₁_nat : ZMod N)) = _
  push_cast
  rfl

/-- Decryption of `lindellEvalC3` yields `ρ * q + m̃ + ṽ * x₁_nat` modulo `N`. -/
theorem paillierDecrypt_lindellEvalC3 {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (q x₁_nat mTilde vTilde ρ : ℕ) {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N (x₁_nat : ZMod N))).support)
    (r₃ : (ZMod N)ˣ) :
    paillierDecrypt N N.totient (lindellEvalC3 N q c_key mTilde vTilde ρ r₃) =
      ((ρ * q + mTilde + vTilde * x₁_nat : ℕ) : ZMod N) := by
  obtain ⟨r_key, rfl⟩ := mem_support_paillierEncrypt.1 hc_key
  rw [lindellEvalC3_eq_paillier, paillierDecrypt_oneAddPowHom_mul hcop]
  rfl

private theorem lindell_mta_unblinded_lt_sq {mTilde vTilde x₁_val : ℕ}
    (hm : mTilde < q) (hv : vTilde < q) (hx : x₁_val < q) :
    mTilde + vTilde * x₁_val < q ^ 2 := by
  have h1 : vTilde ≤ q - 1 := Nat.le_sub_one_of_lt hv
  have h2 : x₁_val ≤ q - 1 := Nat.le_sub_one_of_lt hx
  have hq : 1 ≤ q := Nat.Prime.one_le Fact.out
  have hmul : vTilde * x₁_val ≤ (q - 1) * (q - 1) := Nat.mul_le_mul h1 h2
  nlinarith [sq q]

/-- **No-wraparound guard**: when `B_ρ * q + q ^ 2 ≤ N`, the integer plaintext
`ρ * q + m̃ + ṽ * x₁` stays strictly below `N` and therefore never wraps around modulo `N`. -/
theorem lindell_mta_no_wraparound {N B_ρ mTilde vTilde x₁_val : ℕ} (ρ : Fin B_ρ)
    (hm : mTilde < q) (hv : vTilde < q) (hx : x₁_val < q) (hguard : B_ρ * q + q ^ 2 ≤ N) :
    ρ.val * q + mTilde + vTilde * x₁_val < N := by
  have hunblind : mTilde + vTilde * x₁_val < q ^ 2 := lindell_mta_unblinded_lt_sq hm hv hx
  have hρ : ρ.val * q < B_ρ * q :=
    Nat.mul_lt_mul_of_pos_right ρ.isLt (Nat.Prime.pos Fact.out)
  omega

private theorem lindell_sPrime_nat_eq {N B_ρ : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (hguard : B_ρ * q + q ^ 2 ≤ N) {x₁ : (ZMod q)ˣ} {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) (ρ : Fin B_ρ) (r₃ : (ZMod N)ˣ) :
    (paillierDecrypt N N.totient (lindellParty2Msg N q B_ρ c_key x₂ k₂ r m' ρ r₃)).val =
      ρ.val * q + lindellMtilde k₂ m' + lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val := by
  rw [lindellParty2Msg, paillierDecrypt_lindellEvalC3 hcop q _ _ _ _ hc_key r₃, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (lindell_mta_no_wraparound ρ
    (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) hguard)

/-- **Exact algebraic equivalence**: under `B_ρ * q + q ^ 2 ≤ N`, `lindell2PSign` outputs the
exact same `(r, s)` pair as single-party `ecdsaSign` with joint key `x₁ * x₂` and joint nonce
`k₁ * k₂`. -/
theorem lindell2PSign_eq_ecdsaSign {N B_ρ : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (hguard : B_ρ * q + q ^ 2 ≤ N) (g : G) (rx : G → ZMod q) {x₁ : (ZMod q)ˣ}
    {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (x₂ k₁ k₂ : (ZMod q)ˣ) (m' : ZMod q) (ρ : Fin B_ρ) (r₃ : (ZMod N)ˣ) :
    lindell2PSign N g rx c_key x₂ k₁ k₂ m' ρ r₃ =
      ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m' := by
  unfold lindell2PSign lindellParty1Finish ecdsaSign
  dsimp only
  refine Prod.ext rfl ?_
  rw [lindell_sPrime_nat_eq hcop hguard hc_key]
  simp only [lindellMtilde, lindellVtilde, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, zero_add, ZMod.natCast_zmod_val, Units.val_mul, mul_inv]
  ring

/-- **Two-party ECDSA correctness**: under the no-wraparound guard `B_ρ * q + q ^ 2 ≤ N`, any
non-degenerate signature `(r, s)` (`r ≠ 0, s ≠ 0`) produced by `lindell2PSign` verifies under the
joint public key `Q = (x₁ * x₂) • g`. -/
theorem lindell2PSign_correct {N B_ρ : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (hguard : B_ρ * q + q ^ 2 ≤ N) (g : G) (rx : G → ZMod q) {x₁ : (ZMod q)ˣ}
    {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (x₂ k₁ k₂ : (ZMod q)ˣ) (m' : ZMod q) (ρ : Fin B_ρ) (r₃ : (ZMod N)ˣ)
    (hr : (lindell2PSign N g rx c_key x₂ k₁ k₂ m' ρ r₃).1 ≠ 0)
    (hs : (lindell2PSign N g rx c_key x₂ k₁ k₂ m' ρ r₃).2 ≠ 0) :
    ecdsaVerify g rx (lindellJointPublicKey g x₁ x₂) m'
      (lindell2PSign N g rx c_key x₂ k₁ k₂ m' ρ r₃) = true := by
  rw [lindell2PSign_eq_ecdsaSign hcop hguard g rx hc_key] at hr hs ⊢
  exact ecdsaVerify_ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m' hr hs

/-- Rerandomizing `lindellEvalC3` with a uniform unit `r₃ : (ZMod N)ˣ` yields the exact
distribution of a fresh Paillier encryption of `ρ * q + m̃ + ṽ * x₁_nat` modulo `N`. -/
theorem eval_lindellEvalC3_uniform_eq_paillierEncrypt {N : ℕ} [NeZero N]
    (q x₁_nat mTilde vTilde ρ : ℕ) {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N (x₁_nat : ZMod N))).support) :
    (PMF.uniformOfFintype (ZMod N)ˣ).map (lindellEvalC3 N q c_key mTilde vTilde ρ) =
      ProbComp.eval (paillierEncrypt N ((ρ * q + mTilde + vTilde * x₁_nat : ℕ) : ZMod N)) := by
  obtain ⟨r_key, rfl⟩ := mem_support_paillierEncrypt.1 hc_key
  simp only [paillierEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (Equiv.mulLeft (r_key ^ vTilde)) with r₃
  exact congrArg PMF.pure (lindellEvalC3_eq_paillier N q x₁_nat r_key mTilde vTilde ρ r₃)

end LindellProtocol

/-! ### 3A. Fixed-Instance Corrupt-Party-1 Statistical Simulation Step -/

section CorruptParty1

/-- Full Corrupt-Party-1 session view `(Q, Q₂, R, R₂, (r, s), c₃)` for fixed `(x₁, k₁, c_key)`. -/
@[ext] structure LindellParty1View (N q : ℕ) (G : Type) where
  /-- Joint public key `Q = (x₁ * x₂) • g`. -/
  pk : G
  /-- Honest Party 2's public key share `Q₂ = x₂ • g`. -/
  pk2 : G
  /-- Joint nonce point `R = (k₁ * k₂) • g`. -/
  noncePoint : G
  /-- Honest Party 2's nonce commitment `R₂ = k₂ • g`. -/
  noncePoint2 : G
  /-- Resulting ECDSA signature `(r, s)`. -/
  sig : ZMod q × ZMod q
  /-- Party 2's Paillier-encrypted blinding response `c₃`. -/
  c3 : (ZMod (N ^ 2))ˣ

instance {N q : ℕ} {G : Type} [Fintype G] [NeZero q] [NeZero N] :
    Fintype (LindellParty1View N q G) :=
  Fintype.ofEquiv (G × G × G × G × (ZMod q × ZMod q) × (ZMod (N ^ 2))ˣ)
    { toFun := fun | (pk, pk2, R, R2, sig, c3) => ⟨pk, pk2, R, R2, sig, c3⟩
      invFun := fun v => (v.pk, v.pk2, v.noncePoint, v.noncePoint2, v.sig, v.c3)
      left_inv := fun | (_, _, _, _, _, _) => rfl
      right_inv := fun _ => rfl }

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Real distribution of Party 1's decrypted plaintext `s' = ρ * q + m̃ + ṽ * x₁ (mod N)` for
`ρ ← U([0, B_ρ))`. -/
@[expose] noncomputable def lindellParty1RealSPrime (N q B_ρ : ℕ)
    [NeZero B_ρ] (x₁ x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) : PMF (ZMod N) :=
  (PMF.uniformOfFintype (Fin B_ρ)).map fun ρ =>
    ((ρ.val * q + lindellMtilde k₂ m' + lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val : ℕ) : ZMod N)

/-- Corrupt-Party-1 simulator's plaintext distribution `s'_sim = ρ_sim * q + (k₁ * s).val (mod N)`
for `ρ_sim ← U([0, B_ρ))`, computed without knowing `(x₂, k₂)`. -/
@[expose] noncomputable def lindellParty1SimSPrime (N q B_ρ : ℕ)
    [NeZero B_ρ] (k₁ : (ZMod q)ˣ) (s : ZMod q) : PMF (ZMod N) :=
  (PMF.uniformOfFintype (Fin B_ρ)).map fun ρ =>
    ((ρ.val * q + ((k₁ : ZMod q) * s).val : ℕ) : ZMod N)

/-- Real distribution of Party 2's ciphertext `c₃` with `ρ ← U([0, B_ρ))` and uniform
rerandomizer `r₃ ← U((ZMod N)ˣ)`. -/
@[expose] noncomputable def lindellParty1RealC3 (N q B_ρ : ℕ) [NeZero N]
    [NeZero B_ρ] (c_key : (ZMod (N ^ 2))ˣ) (x₂ k₂ : (ZMod q)ˣ) (r m' : ZMod q) :
    PMF (ZMod (N ^ 2))ˣ :=
  (PMF.uniformOfFintype (Fin B_ρ)).bind fun ρ =>
    (PMF.uniformOfFintype (ZMod N)ˣ).map (lindellParty2Msg N q B_ρ c_key x₂ k₂ r m' ρ)

/-- Simulated distribution of `c₃` for Corrupt Party 1: sample `s'_sim ← lindellParty1SimSPrime`
and output a fresh Paillier encryption of `s'_sim`, requiring no knowledge of `(x₂, k₂)`. -/
@[expose] noncomputable def lindellParty1SimC3 (N q B_ρ : ℕ) [NeZero N]
    [NeZero B_ρ] (k₁ : (ZMod q)ˣ) (s : ZMod q) : PMF (ZMod (N ^ 2))ˣ :=
  (lindellParty1SimSPrime N q B_ρ k₁ s).bind fun s' => ProbComp.eval (paillierEncrypt N s')

/-- Intermediate step toward Corrupt-Party-1 statistical simulation ([Lindell2017ECDSA];
[Lindell2021ECDSA], tracked in #13744): for fixed shares `(x₁, x₂, k₁, k₂)` and message `m'`
with `s = (k₁ * k₂)⁻¹ * (m' + r * (x₁ * x₂))`, the decrypted plaintext `s'_real` is within
statistical distance `q / B_ρ` of `s'_sim = ρ_sim * q + (k₁ * s).val`. -/
theorem lindell_party1_stat_sim_le (N B_ρ : ℕ) [NeZero N] [NeZero B_ρ]
    (x₁ x₂ k₁ k₂ : (ZMod q)ˣ) (r m' : ZMod q) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    dist (lindellParty1RealSPrime N q B_ρ x₁ x₂ k₂ r m')
      (lindellParty1SimSPrime N q B_ρ k₁ s) ≤ (q : ℝ) / B_ρ := by
  intro s
  set α : ℕ := lindellMtilde k₂ m' + lindellVtilde k₂ x₂ r * (x₁ : ZMod q).val
  set d : ℕ := α / q
  have hα_mod : α % q = ((k₁ : ZMod q) * s).val := by
    rw [← ZMod.val_natCast (n := q) α]
    refine congrArg ZMod.val ?_
    simp only [α, s, lindellMtilde, lindellVtilde, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, Units.val_mul, mul_inv]
    field_simp [Units.ne_zero k₁]
  have hd_lt : d < q := (Nat.div_lt_iff_lt_mul (Nat.Prime.pos Fact.out)).2 <|
    (lindell_mta_unblinded_lt_sq (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _)).trans_eq (sq q)
  have hreal : lindellParty1RealSPrime N q B_ρ x₁ x₂ k₂ r m' =
      (PMF.uniformOfFintype (Fin B_ρ)).map fun ρ =>
        (((ρ.val + d) * q + ((k₁ : ZMod q) * s).val : ℕ) : ZMod N) := by
    refine congrArg (PMF.map · _) (funext fun ρ => congrArg (Nat.cast : ℕ → ZMod N) ?_)
    have hdiv : q * d + ((k₁ : ZMod q) * s).val = α := hα_mod ▸ Nat.div_add_mod α q
    rw [Nat.add_assoc (ρ.val * q)]
    change ρ.val * q + α = (ρ.val + d) * q + ((k₁ : ZMod q) * s).val
    nlinarith
  rw [hreal, lindellParty1SimSPrime]
  refine (dist_uniformOfFintype_fin_map_add_le B_ρ d
    (fun n => ((n * q + ((k₁ : ZMod q) * s).val : ℕ) : ZMod N))).trans ?_
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 hd_lt.le) (Nat.cast_nonneg _)

/-- Fixed-instance ciphertext statistical simulation step (tracked in #13744): for fixed shares
and a supported `c_key`, Party 2's rerandomized `c₃` is within statistical distance `q / B_ρ` of
fresh `paillierEncrypt N` of `s'_sim`. -/
theorem lindell_party1_c3_stat_sim_le (N B_ρ : ℕ) [NeZero N] [NeZero B_ρ]
    {x₁ : (ZMod q)ˣ} {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (x₂ k₁ k₂ : (ZMod q)ˣ) (r m' : ZMod q) :
    let s : ZMod q :=
      ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q)⁻¹ * (m' + r * ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q))
    dist (lindellParty1RealC3 N q B_ρ c_key x₂ k₂ r m')
      (lindellParty1SimC3 N q B_ρ k₁ s) ≤ (q : ℝ) / B_ρ := by
  intro s
  have hreal : lindellParty1RealC3 N q B_ρ c_key x₂ k₂ r m' =
      (lindellParty1RealSPrime N q B_ρ x₁ x₂ k₂ r m').bind fun m =>
        ProbComp.eval (paillierEncrypt N m) := by
    rw [lindellParty1RealC3, lindellParty1RealSPrime, PMF.bind_map]
    congr 1
    funext ρ
    unfold lindellParty2Msg
    exact eval_lindellEvalC3_uniform_eq_paillierEncrypt q _ _ _ _ hc_key
  rw [hreal, lindellParty1SimC3]
  exact (dist_bind_le _ _ _).trans (lindell_party1_stat_sim_le N B_ρ x₁ x₂ k₁ k₂ r m')

/-- Real Corrupt-Party-1 session view when honest Party 2 draws uniform `(x₂, k₂)` against
fixed `(x₁, k₁, c_key)` and Party 1 finishes `s` by decrypting `c₃` via `lindellParty1Finish`. -/
@[expose] noncomputable def lindellParty1RealView (N B_ρ : ℕ) [NeZero N] [NeZero B_ρ]
    (g : G) (rx : G → ZMod q) (c_key : (ZMod (N ^ 2))ˣ) (x₁ k₁ : (ZMod q)ˣ) (m' : ZMod q) :
    PMF (LindellParty1View N q G) :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x₂ =>
    (PMF.uniformOfFintype (ZMod q)ˣ).bind fun k₂ =>
      let Q := lindellJointPublicKey g x₁ x₂
      let Q₂ := ecdsaPublicKey g x₂
      let R := ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g
      let R₂ := (k₂ : ZMod q) • g
      let r := rx R
      (lindellParty1RealC3 N q B_ρ c_key x₂ k₂ r m').map fun c₃ =>
        ⟨Q, Q₂, R, R₂, (r, lindellParty1Finish N q N.totient k₁ c₃), c₃⟩

/-- Ideal Corrupt-Party-1 simulator view receiving `sess ← ecdsaSignSession g rx m'` (reading
`sess.noncePoint` directly, which agrees with `ecdsaRecoverNoncePoint g sess.pk m' sess.sig` on
`sess.sig.2 ≠ 0` and gives strictly more information on `sess.sig.2 = 0`), computing
`Q₂ = x₁⁻¹ • sess.pk` and `R₂ = k₁⁻¹ • sess.noncePoint`, and sampling
`c₃ ← lindellParty1SimC3 N q B_ρ k₁ sess.sig.2` without `(x₂, k₂)`. -/
@[expose] noncomputable def lindellParty1SimView (N B_ρ : ℕ) [NeZero N] [NeZero B_ρ]
    (g : G) (rx : G → ZMod q) (x₁ k₁ : (ZMod q)ˣ) (m' : ZMod q) :
    PMF (LindellParty1View N q G) :=
  (ProbComp.eval (ecdsaSignSession g rx m')).bind fun sess =>
    let Q₂ := (x₁ : ZMod q)⁻¹ • sess.pk
    let R₂ := (k₁ : ZMod q)⁻¹ • sess.noncePoint
    (lindellParty1SimC3 N q B_ρ k₁ sess.sig.2).map fun c₃ =>
      ⟨sess.pk, Q₂, sess.noncePoint, R₂, sess.sig, c₃⟩

/-- Fixed-instance Corrupt-Party-1 session simulation step ([Lindell2017ECDSA];
[Lindell2021ECDSA], tracked in #13744): with idealized uniform shares `(x₂, k₂)`, fixed
`(x₁, k₁, c_key)`, coprime `N`, no-wraparound `B_ρ * q + q ^ 2 ≤ N` (so `lindellParty1Finish`
agrees with `ecdsaSign`), and `sess.noncePoint` given directly in `lindellParty1SimView`, the
joint view `LindellParty1View` is within statistical distance `q / B_ρ` of `lindellParty1SimView`.
-/
theorem lindell_party1_session_view_stat_sim_le [Fintype G] (N B_ρ : ℕ) [NeZero N] [NeZero B_ρ]
    (g : G) (rx : G → ZMod q) (hcop : N.Coprime N.totient) (hguard : B_ρ * q + q ^ 2 ≤ N)
    {x₁ : (ZMod q)ˣ} {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (k₁ : (ZMod q)ˣ) (m' : ZMod q) :
    dist (lindellParty1RealView N B_ρ g rx c_key x₁ k₁ m')
      (lindellParty1SimView N B_ρ g rx x₁ k₁ m') ≤ (q : ℝ) / B_ρ := by
  have hsim_reparam : lindellParty1SimView N B_ρ g rx x₁ k₁ m' =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x₂ =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun k₂ =>
          let Q := lindellJointPublicKey g x₁ x₂
          let Q₂ := ecdsaPublicKey g x₂
          let R := ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g
          let R₂ := (k₂ : ZMod q) • g
          let sig := ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m'
          (lindellParty1SimC3 N q B_ρ k₁ sig.2).map fun c₃ =>
            ⟨Q, Q₂, R, R₂, sig, c₃⟩ := by
    simp only [lindellParty1SimView, ecdsaSignSession, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    relabel_uniform ← (Equiv.mulLeft x₁) with x₂
    relabel_uniform ← (Equiv.mulLeft k₁) with k₂
    have hQ2 : (x₁ : ZMod q)⁻¹ • ecdsaPublicKey g (x₁ * x₂) = ecdsaPublicKey g x₂ := by
      rw [ecdsaPublicKey, ecdsaPublicKey, Units.val_mul, smul_smul,
        inv_mul_cancel_left₀ (Units.ne_zero x₁)]
    have hR2 : (k₁ : ZMod q)⁻¹ • ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g = (k₂ : ZMod q) • g := by
      rw [Units.val_mul, smul_smul, inv_mul_cancel_left₀ (Units.ne_zero k₁)]
    dsimp only [Equiv.coe_mulLeft]
    rw [hQ2, hR2]
    rfl
  rw [lindellParty1RealView, hsim_reparam, ← closeTo_ofReal_iff_dist_le (by positivity)]
  peel_binds x₂ k₂
  have hmap_real :
      (lindellParty1RealC3 N q B_ρ c_key x₂ k₂ (rx (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g))
          m').map (fun c₃ => (⟨lindellJointPublicKey g x₁ x₂, ecdsaPublicKey g x₂,
            ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g, (k₂ : ZMod q) • g,
            (rx (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g),
              lindellParty1Finish N q N.totient k₁ c₃), c₃⟩ : LindellParty1View N q G)) =
        (lindellParty1RealC3 N q B_ρ c_key x₂ k₂ (rx (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g))
          m').map fun c₃ => ⟨lindellJointPublicKey g x₁ x₂, ecdsaPublicKey g x₂,
            ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g, (k₂ : ZMod q) • g,
            ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m', c₃⟩ := by
    simp only [lindellParty1RealC3, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin B_ρ))) (funext fun ρ =>
      congrArg (PMF.map · (PMF.uniformOfFintype (ZMod N)ˣ)) (funext fun r₃ => ?_))
    exact congrArg (LindellParty1View.mk (lindellJointPublicKey g x₁ x₂) (ecdsaPublicKey g x₂)
      (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g) ((k₂ : ZMod q) • g) · _)
      (lindell2PSign_eq_ecdsaSign hcop hguard g rx hc_key x₂ k₁ k₂ m' ρ r₃)
  rw [hmap_real, closeTo_ofReal_iff_dist_le (by positivity)]
  exact (dist_map_le _ _ _).trans (lindell_party1_c3_stat_sim_le N B_ρ hc_key x₂ k₁ k₂ _ m')

end CorruptParty1

/-- Modulus sizing corollary: combining the no-wraparound guard `B_ρ * q + q ^ 2 ≤ N` with
`(q : ℝ) / B_ρ ≤ 1 / 2 ^ σ` forces `q ^ 2 * 2 ^ σ + q ^ 2 ≤ N`. -/
theorem lindell_modulus_sizing_bound {q N B_ρ σ : ℕ} [NeZero B_ρ]
    (hguard : B_ρ * q + q ^ 2 ≤ N) (hstat : (q : ℝ) / B_ρ ≤ 1 / (2 ^ σ : ℝ)) :
    q ^ 2 * 2 ^ σ + q ^ 2 ≤ N := by
  have hBpos : (0 : ℝ) < B_ρ := Nat.cast_pos.mpr (NeZero.pos B_ρ)
  have h2pos : (0 : ℝ) < (2 ^ σ : ℝ) := by positivity
  have hBge : (q : ℝ) * (2 ^ σ : ℝ) ≤ (B_ρ : ℝ) := by
    rw [div_le_div_iff₀ hBpos h2pos] at hstat
    linarith
  have hBnat : q * 2 ^ σ ≤ B_ρ := by exact_mod_cast hBge
  have hmul : q ^ 2 * 2 ^ σ ≤ B_ρ * q := by
    calc q ^ 2 * 2 ^ σ = (q * 2 ^ σ) * q := by ring
      _ ≤ B_ρ * q := Nat.mul_le_mul_right q hBnat
  omega

/-! ### 3B. Semi-Honest Corrupt-Party-2 Hybrid Step -/

section CorruptParty2

variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G]
  [Fintype C] [Nonempty C]

private theorem schnorr_eval_eq_sim {α : Type*} (ι : C ↪ ZMod q) (g : G) (x : ZMod q)
    (f : G × C × ZMod q → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype C).bind fun c => f (r • g, c, r + ι c * x)) =
      ((PMF.uniformOfFintype C).bind fun c =>
        (PMF.uniformOfFintype (ZMod q)).bind fun z => f (z • g - ι c • (x • g), c, z)) := by
  classical
  have hconv : ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype C).map fun c => (r • g, c, r + ι c * x)) =
      ((PMF.uniformOfFintype C).bind fun c =>
        (PMF.uniformOfFintype (ZMod q)).map fun z => (z • g - ι c • (x • g), c, z)) := by
    have hlhs : ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype C).map fun c => (r • g, c, r + ι c * x)) =
        (SigmaProtocol.schnorr ι g).conversation x (x • g) := by
      simp only [SigmaProtocol.conversation, SigmaProtocol.schnorr, SigmaProtocol.linear,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, LinearMap.toSpanSingleton_apply,
        smul_eq_mul, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    rw [hlhs, (schnorr_specialHVZK (ι := ι) (g := g)).conversation_eq rfl]
    simp only [linearSimulate, LinearMap.toSpanSingleton_apply, id_eq, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  calc _ = (((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype C).map fun c => (r • g, c, r + ι c * x)).bind f) := by
        simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    _ = (((PMF.uniformOfFintype C).bind fun c =>
      (PMF.uniformOfFintype (ZMod q)).map fun z => (z • g - ι c • (x • g), c, z)).bind f) :=
        congrArg (·.bind f) hconv
    _ = _ := by simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_bind, PMF.pure_bind]

/-- Non-ciphertext ECDSA and Schnorr portion of a semi-honest Corrupt-Party-2 view. -/
@[ext] structure LindellParty2State (q : ℕ) (G C : Type) where
  /-- Joint public key `Q = (x₁ * x₂) • g`. -/
  pk : G
  /-- Honest Party 1's key share `Q₁ = x₁ • g`. -/
  pk1 : G
  /-- Schnorr PoK transcript ([Schnorr1991]) for `Q₁`. -/
  pokKey1 : G × C × ZMod q
  /-- Honest Party 1's nonce share `R₁ = k₁ • g`. -/
  noncePoint1 : G
  /-- Schnorr PoK transcript ([Schnorr1991]) for `R₁`. -/
  pokNonce1 : G × C × ZMod q
  /-- Resulting ECDSA signature `(r, s)`. -/
  sig : ZMod q × ZMod q

/-- Complete fixed-instance **semi-honest** (honest-`c₃`, non-aborting) Corrupt-Party-2 view
pairing `LindellParty2State` with Party 1's Paillier key ciphertext `c_key`. Does not include a
Party-2-chosen `c₃` or Party 1's verification/abort bit (see Section 3C for malicious `c₃`). -/
@[ext] structure LindellParty2View (N q : ℕ) (G C : Type) where
  /-- Joint key, Party 1's shares/Schnorr transcripts, and ECDSA signature. -/
  state : LindellParty2State q G C
  /-- Party 1's Paillier encryption `c_key` of `x₁`. -/
  cKey : (ZMod (N ^ 2))ˣ

/-- Real semi-honest (honest-`c₃`, non-aborting) Corrupt-Party-2 view generated by honest Party 1
sampling uniform `x₁, k₁ ∈ (ZMod q)ˣ`, producing genuine Schnorr PoKs for `Q₁ = x₁ • g` and
`R₁ = k₁ • g`, setting `sig` directly to `ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m'` (without running
`lindellParty2Msg`/`lindellParty1Finish`, deferred to #13744), and encrypting
`c_key ← paillierEncrypt N x₁.val`. -/
@[expose] noncomputable def lindellParty2RealView (N : ℕ) [NeZero N] (ι : C ↪ ZMod q)
    (g : G) (rx : G → ZMod q) (x₂ k₂ : (ZMod q)ˣ) (m' : ZMod q) :
    ProbComp (LindellParty2View N q G C) := do
  let x₁ ← ProbComp.uniform (ZMod q)ˣ
  let k₁ ← ProbComp.uniform (ZMod q)ˣ
  let rQ ← ProbComp.uniform (ZMod q)
  let cQ₁ ← ProbComp.uniform C
  let rR ← ProbComp.uniform (ZMod q)
  let cR₁ ← ProbComp.uniform C
  let c_key ← paillierEncrypt N ((x₁ : ZMod q).val : ZMod N)
  return ⟨⟨lindellJointPublicKey g x₁ x₂, ecdsaPublicKey g x₁,
    (rQ • g, cQ₁, rQ + ι cQ₁ * (x₁ : ZMod q)),
    (k₁ : ZMod q) • g, (rR • g, cR₁, rR + ι cR₁ * (k₁ : ZMod q)),
    ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m'⟩, c_key⟩

/-- Hybrid semi-honest Corrupt-Party-2 view on `ecdsaSignSession`: computes `Q₁ = x₂⁻¹ • sess.pk`
and `R₁ = k₂⁻¹ • sess.noncePoint` (reading `sess.noncePoint` directly, which matches
`k₂⁻¹ • ecdsaRecoverNoncePoint g sess.pk m' sess.sig` on `sess.sig.2 ≠ 0`), simulates both Schnorr
PoKs via HVZK, and still encrypts `c_key` of `x₁ = sess.x * x₂⁻¹` (replacing `c_key` by
`paillierEncrypt N 0` via word-level Paillier IND-CPA/DCR is tracked in #13744). -/
@[expose] noncomputable def lindellParty2HybridView (N : ℕ) [NeZero N] (ι : C ↪ ZMod q)
    (g : G) (rx : G → ZMod q) (x₂ k₂ : (ZMod q)ˣ) (m' : ZMod q) :
    ProbComp (LindellParty2View N q G C) := do
  let sess ← ecdsaSignSession g rx m'
  let Q₁ := (x₂ : ZMod q)⁻¹ • sess.pk
  let R₁ := (k₂ : ZMod q)⁻¹ • sess.noncePoint
  let cQ₁ ← ProbComp.uniform C
  let zQ₁ ← ProbComp.uniform (ZMod q)
  let cR₁ ← ProbComp.uniform C
  let zR₁ ← ProbComp.uniform (ZMod q)
  let c_key ← paillierEncrypt N (((sess.x * x₂⁻¹ : (ZMod q)ˣ) : ZMod q).val : ZMod N)
  return ⟨⟨sess.pk, Q₁, (zQ₁ • g - ι cQ₁ • Q₁, cQ₁, zQ₁),
    R₁, (zR₁ • g - ι cR₁ • R₁, cR₁, zR₁), sess.sig⟩, c_key⟩

/-- **Zero-loss hybrid equivalence** (semi-honest Corrupt-Party-2 step, tracked in #13744):
reparametrizing `(x₁, k₁)` onto `ecdsaSignSession` and replacing honest Schnorr PoKs with HVZK
simulated transcripts leaves `lindellParty2RealView` identically distributed to
`lindellParty2HybridView`. -/
theorem eval_lindellParty2RealView_eq_hybrid (N : ℕ) [NeZero N] (ι : C ↪ ZMod q)
    (g : G) (rx : G → ZMod q) (x₂ k₂ : (ZMod q)ˣ) (m' : ZMod q) :
    ProbComp.eval (lindellParty2RealView N ι g rx x₂ k₂ m') =
      ProbComp.eval (lindellParty2HybridView N ι g rx x₂ k₂ m') := by
  classical
  simp only [lindellParty2RealView, lindellParty2HybridView, ecdsaSignSession,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (Equiv.mulRight x₂) with x₁
  relabel_uniform (Equiv.mulRight k₂) with k₁
  have hQ₁ : (x₂ : ZMod q)⁻¹ • ecdsaPublicKey g (x₁ * x₂) = (x₁ : ZMod q) • g := by
    rw [ecdsaPublicKey, Units.val_mul, smul_smul, mul_comm (x₁ : ZMod q),
      inv_mul_cancel_left₀ (Units.ne_zero x₂)]
  have hR₁ : (k₂ : ZMod q)⁻¹ • ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g = (k₁ : ZMod q) • g := by
    rw [Units.val_mul, smul_smul, mul_comm (k₁ : ZMod q), inv_mul_cancel_left₀ (Units.ne_zero k₂)]
  dsimp only [Equiv.coe_mulRight]
  rw [mul_inv_cancel_right, hQ₁, hR₁]
  simp only [lindellJointPublicKey, ecdsaPublicKey]
  let tail : (G × C × ZMod q) → (G × C × ZMod q) → PMF (LindellParty2View N q G C) :=
    fun πQ₁ πR₁ =>
      (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).bind fun a_4 =>
        PMF.pure ({
          state :=
            { pk := ((x₁ * x₂ : (ZMod q)ˣ) : ZMod q) • g, pk1 := (x₁ : ZMod q) • g,
              pokKey1 := πQ₁, noncePoint1 := (k₁ : ZMod q) • g, pokNonce1 := πR₁,
              sig := ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m' },
          cKey := a_4 } : LindellParty2View N q G C)
  have h1 := schnorr_eval_eq_sim ι g (x₁ : ZMod q) fun πQ₁ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun a_2 =>
      (PMF.uniformOfFintype C).bind fun a_3 =>
        tail πQ₁ (a_2 • g, a_3, a_2 + ι a_3 * (k₁ : ZMod q))
  have h2 (a : C) (a_1 : ZMod q) := schnorr_eval_eq_sim ι g (k₁ : ZMod q)
    (tail (a_1 • g - ι a • (x₁ : ZMod q) • g, a, a_1))
  refine h1.trans ?_
  congr 1; funext a; congr 1; funext a_1
  exact h2 a a_1

end CorruptParty2

/-! ### 3C. Active Selective-Failure Counterexample (Omitting ZK Verification) -/

section SelectiveFailureAttack

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Malicious Party 2's crafted plaintext offset `Δ` targeting threshold `τ ∈ [1, q)`: using
multiplier `v_mal = ṽ + q` (which agrees with `ṽ` modulo `q` but steps by at least `q`),
`Δ = (N - v_mal * τ) + ((m̃ + q - (N - v_mal * τ) % q) % q)` satisfies `Δ ≡ m̃ (mod q)` while
triggering wraparound modulo `N` in `Δ + v_mal * x₁` iff `x₁ ≥ τ`. -/
@[expose] def lindellMaliciousOffset (N q mTilde vTilde τ : ℕ) : ℕ :=
  let v_mal := vTilde + q
  let L := N - v_mal * τ
  L + (mTilde + q - L % q) % q

/-- Malicious Party 2's forged ciphertext `c₃_mal` built from `c_key` using Paillier's additive
homomorphism (`lindellEvalC3` with offset `Δ`, multiplier `ṽ + q`, and `ρ = 0`), possible when ZK
well-formedness checks on `c_key` and `c₃` are omitted. -/
@[expose] def lindellMaliciousC3 (N q : ℕ) [NeZero N] (c_key : (ZMod (N ^ 2))ˣ)
    (mTilde vTilde τ : ℕ) (r₃ : (ZMod N)ˣ) : (ZMod (N ^ 2))ˣ :=
  lindellEvalC3 N q c_key (lindellMaliciousOffset N q mTilde vTilde τ) (vTilde + q) 0 r₃

private theorem lindellMalicious_bounds {N mTilde vTilde τ x₁_val : ℕ}
    (hv : vTilde < q) (hτ1 : 1 ≤ τ) (hτq : τ < q) (hx : x₁_val < q) (hN : 2 * q ^ 2 ≤ N) :
    let v_mal := vTilde + q
    let Δ := lindellMaliciousOffset N q mTilde vTilde τ
    (x₁_val < τ → Δ + v_mal * x₁_val < N) ∧
    (τ ≤ x₁_val → N ≤ Δ + v_mal * x₁_val ∧ Δ + v_mal * x₁_val < 2 * N) := by
  intro v_mal Δ
  have hv_lt : v_mal < 2 * q := by omega
  have hvτ_lt : v_mal * τ < 2 * q ^ 2 := by simpa [sq, mul_assoc] using Nat.mul_lt_mul'' hv_lt hτq
  have hshift : (mTilde + q - (N - v_mal * τ) % q) % q < q := Nat.mod_lt _ (Nat.Prime.pos Fact.out)
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hmul : v_mal * x₁_val ≤ v_mal * (τ - 1) := Nat.mul_le_mul_left v_mal (by omega)
    have hstep : v_mal * (τ - 1) + v_mal = v_mal * τ := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hτ1]
    change N - v_mal * τ + (mTilde + q - (N - v_mal * τ) % q) % q + v_mal * x₁_val < N; omega
  · have hlo := Nat.mul_le_mul_left v_mal hge
    have hhi : v_mal * x₁_val < 2 * q ^ 2 := by
      simpa [sq, mul_assoc] using Nat.mul_lt_mul'' hv_lt hx
    have hv_le := Nat.le_mul_of_pos_right v_mal hτ1
    change N ≤ N - v_mal * τ + (mTilde + q - (N - v_mal * τ) % q) % q + v_mal * x₁_val ∧
      N - v_mal * τ + (mTilde + q - (N - v_mal * τ) % q) % q + v_mal * x₁_val < 2 * N
    omega

/-- **Active Selective-Failure Counterexample (Omitting ZK Verification)**: when a malicious
Party 2 omits ZK well-formedness proofs and submits `lindellMaliciousC3` for threshold
`1 ≤ τ < q`, Party 1's finished signature `s_mal` equals the honest signature `s_honest` iff
`(x₁ : ZMod q).val < τ`; when `τ ≤ (x₁ : ZMod q).val`, wraparound modulo `N` shifts `s_mal` by
`-k₁⁻¹ * N ≠ 0` (whenever `¬ q ∣ N`). -/
theorem lindell_malformed_c3_leakage {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (hndvd : ¬ q ∣ N) (hN : 2 * q ^ 2 ≤ N) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτq : τ < q)
    (g : G) (rx : G → ZMod q) {x₁ : (ZMod q)ˣ} {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (x₂ k₁ k₂ : (ZMod q)ˣ) (m' : ZMod q) (r₃ : (ZMod N)ˣ) :
    let r := rx (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g)
    let s_honest := (ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m').2
    let c₃_mal := lindellMaliciousC3 N q c_key (lindellMtilde k₂ m') (lindellVtilde k₂ x₂ r) τ r₃
    let s_mal := lindellParty1Finish N q N.totient k₁ c₃_mal
    ((x₁ : ZMod q).val < τ → s_mal = s_honest) ∧
    (τ ≤ (x₁ : ZMod q).val →
      s_mal = s_honest - (k₁ : ZMod q)⁻¹ * (N : ZMod q) ∧ s_mal ≠ s_honest) := by
  intro r s_honest c₃_mal s_mal
  set mTilde := lindellMtilde k₂ m'
  set vTilde := lindellVtilde k₂ x₂ r
  set Δ := lindellMaliciousOffset N q mTilde vTilde τ
  set raw := Δ + (vTilde + q) * (x₁ : ZMod q).val
  have hdec : (paillierDecrypt N N.totient c₃_mal).val = raw % N := by
    have h := paillierDecrypt_lindellEvalC3 hcop q (x₁ : ZMod q).val Δ (vTilde + q) 0 hc_key r₃
    simp only [zero_mul, zero_add] at h
    change (paillierDecrypt N N.totient (lindellEvalC3 N q c_key Δ (vTilde + q) 0 r₃)).val = raw % N
    rw [h, ZMod.val_natCast]
  have hΔq : (Δ : ZMod q) = (mTilde : ZMod q) := by
    have hq : 0 < q := Nat.Prime.pos Fact.out
    set L := N - (vTilde + q) * τ
    have hL : L % q < q := Nat.mod_lt L hq
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 <| by
      calc (L + (mTilde + q - L % q) % q) % q
          = (L % q + (mTilde + q - L % q) % q) % q := by rw [Nat.add_mod, Nat.mod_mod]
        _ = (L % q + (mTilde + q - L % q)) % q := Nat.add_mod_mod _ _ _
        _ = mTilde % q := by rw [show L % q + (mTilde + q - L % q) = mTilde + q by omega,
            Nat.add_mod_right]
  have hk1 : (k₁ : ZMod q) ≠ 0 := Units.ne_zero k₁
  have hraw_q : (raw : ZMod q) = (k₁ : ZMod q) * s_honest := by
    simp only [raw, Nat.cast_add, Nat.cast_mul, hΔq, ZMod.natCast_self, add_zero, mTilde, vTilde,
      lindellMtilde, lindellVtilde, ZMod.natCast_zmod_val, s_honest, ecdsaSign, r, Units.val_mul,
      mul_inv]
    field_simp [hk1]
  have hbounds := lindellMalicious_bounds (N := N) (mTilde := mTilde) (vTilde := vTilde) (τ := τ)
    (x₁_val := (x₁ : ZMod q).val) (ZMod.val_lt _) hτ1 hτq (ZMod.val_lt _) hN
  constructor
  · intro hlt
    have hmod : raw % N = raw := Nat.mod_eq_of_lt (hbounds.1 hlt)
    rw [show s_mal = (k₁ : ZMod q)⁻¹ * ((paillierDecrypt N N.totient c₃_mal).val : ZMod q)
      from rfl, hdec, hmod, hraw_q, inv_mul_cancel_left₀ hk1]
  · intro hge
    obtain ⟨hlo, hhi⟩ := hbounds.2 hge
    have hmod : raw % N = raw - N := by
      rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)]
    have hs_eq : s_mal = s_honest - (k₁ : ZMod q)⁻¹ * (N : ZMod q) := by
      rw [show s_mal = (k₁ : ZMod q)⁻¹ * ((paillierDecrypt N N.totient c₃_mal).val : ZMod q)
        from rfl, hdec, hmod, Nat.cast_sub hlo, hraw_q, mul_sub, inv_mul_cancel_left₀ hk1]
    refine ⟨hs_eq, fun heq => hndvd ((ZMod.natCast_eq_zero_iff N q).mp ?_)⟩
    exact (mul_eq_zero.mp (sub_eq_self.mp (hs_eq ▸ heq))).resolve_left (inv_ne_zero hk1)

/-- **Exact 1-Bit Selective-Failure Oracle**: under the elliptic-curve 2-to-1 `x`-coordinate
symmetry condition `∀ a b, rx (a • g) = rx (b • g) → a = b ∨ a = -b` (which holds both for
elliptic-curve `x`-coordinates and injective maps) and `2 * k₁ * s_honest ≠ (N : ZMod q)` (excluding
the ECDSA `-s_honest` negation collision), Party 1's verification bit on `lindellMaliciousC3` equals
`decide ((x₁ : ZMod q).val < τ)`, leaking one exact bit of `x₁` via accept/abort. -/
theorem lindell_malformed_c3_verify_eq_decide {N : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (hndvd : ¬ q ∣ N) (hN : 2 * q ^ 2 ≤ N) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτq : τ < q)
    (g : G) (rx : G → ZMod q)
    (hrx_sym : ∀ a b : ZMod q, rx (a • g) = rx (b • g) → a = b ∨ a = -b)
    {x₁ : (ZMod q)ˣ} {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (x₂ k₁ k₂ : (ZMod q)ˣ) (m' : ZMod q) (r₃ : (ZMod N)ˣ)
    (hr : (ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m').1 ≠ 0)
    (hs : (ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m').2 ≠ 0)
    (hne_neg : 2 * (k₁ : ZMod q) * (ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m').2 ≠ (N : ZMod q)) :
    let r := rx (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g)
    let c₃_mal := lindellMaliciousC3 N q c_key (lindellMtilde k₂ m') (lindellVtilde k₂ x₂ r) τ r₃
    let s_mal := lindellParty1Finish N q N.totient k₁ c₃_mal
    ecdsaVerify g rx (lindellJointPublicKey g x₁ x₂) m' (r, s_mal) =
      decide ((x₁ : ZMod q).val < τ) := by
  intro r c₃_mal s_mal
  have hleak := lindell_malformed_c3_leakage hcop hndvd hN hτ1 hτq g rx hc_key x₂ k₁ k₂ m' r₃
  dsimp only at hleak
  by_cases hlt : (x₁ : ZMod q).val < τ
  · have hsm : s_mal = (ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m').2 := hleak.1 hlt
    rw [decide_eq_true hlt, hsm]
    exact ecdsaVerify_ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m' hr hs
  · rw [decide_eq_false hlt, Bool.eq_false_iff]
    intro hver
    rw [ecdsaVerify_eq_true_iff] at hver
    obtain ⟨_, hsmal0, hrx⟩ := hver
    obtain ⟨hshift, hne⟩ := hleak.2 (Nat.le_of_not_lt hlt)
    set k : (ZMod q)ˣ := k₁ * k₂
    set s_hon : ZMod q := (ecdsaSign g rx (x₁ * x₂) k m').2
    change rx (ecdsaRecoverNoncePoint g (ecdsaPublicKey g (x₁ * x₂)) m'
      ((ecdsaSign g rx (x₁ * x₂) k m').1, s_mal)) = rx ((k : ZMod q) • g) at hrx
    rw [ecdsaRecoverNoncePoint_ecdsaSign_cand] at hrx
    have hk0 : (k : ZMod q) ≠ 0 := Units.ne_zero k
    rcases hrx_sym _ _ hrx with heq_a | hneg_a
    · apply hne
      have hmul : s_mal⁻¹ * s_hon = 1 := mul_left_cancel₀ hk0 (by
        simpa [mul_comm, mul_left_comm, mul_assoc] using heq_a)
      have := congrArg (s_mal * ·) hmul
      simpa [mul_inv_cancel_left₀ hsmal0] using this.symm
    · have hmul : s_mal⁻¹ * s_hon = -1 := mul_left_cancel₀ hk0 (by
        calc (k : ZMod q) * (s_mal⁻¹ * s_hon) = s_mal⁻¹ * ((k : ZMod q) * s_hon) := by ring
          _ = -(k : ZMod q) := hneg_a
          _ = (k : ZMod q) * (-1) := by ring)
      have hs_neg : s_hon = -s_mal := by
        have := congrArg (s_mal * ·) hmul
        simpa [mul_inv_cancel_left₀ hsmal0] using this
      apply hne_neg
      have h2s : 2 * s_hon = (k₁ : ZMod q)⁻¹ * (N : ZMod q) := by
        have hs_eq : s_mal = s_hon - (k₁ : ZMod q)⁻¹ * (N : ZMod q) := hshift
        rw [hs_eq] at hs_neg
        linear_combination hs_neg
      calc 2 * (k₁ : ZMod q) * s_hon = (k₁ : ZMod q) * (2 * s_hon) := by ring
        _ = (N : ZMod q) := by rw [h2s, mul_inv_cancel_left₀ (Units.ne_zero k₁)]

end SelectiveFailureAttack

end Cslib.Crypto.Protocols.Threshold
