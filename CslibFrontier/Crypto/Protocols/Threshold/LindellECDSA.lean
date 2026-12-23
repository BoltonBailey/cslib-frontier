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

import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod

/-!
# Lindell '17 Two-Party ECDSA: Algebraic Core and Fixed-Instance Steps

Algebraic execution, correctness, fixed-instance ideal-sampling simulation steps, and an active
selective-failure counterexample toward Yehuda Lindell's Paillier-assisted two-party ECDSA signing
protocol ([Lindell2017ECDSA]; [Lindell2021ECDSA]) over an abstract prime-order group `G`
represented additively as a `ZMod q`-module (`[Fact q.Prime]`).

## Protocol overview

1. **Abstract Prime-Order Group ECDSA**: over `[AddCommGroup G] [Module (ZMod q) G]` with generator
   `g : G` (`g ≠ 0`) and projection `rx : G → ZMod q` (representing the curve-point `x`-coordinate
   map modulo `q`, [JohnsonMenezesVanstone2001]), signing computes `R = k • g`, `r = rx R`,
   `s = k⁻¹ * (m' + r * x)`; verification checks `Q ≠ 0`, `r ≠ 0`, `s ≠ 0`, the recovered nonce
   point `X = (s⁻¹ * m') • g + (s⁻¹ * r) • Q ≠ 0` (rejecting the point at infinity before reading
   `rx`), and `rx X = r`.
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
     the pointwise nonzero-scalar 2-to-1 fiber condition at `k = k₁ * k₂`,
     `∀ a ≠ 0, rx (a • g) = rx (k • g) → a = k ∨ a = -k`, which holds on prime-order curves
     `E(𝔽_p)` whenever `q > p` or `r.val ≥ p - q` without assuming a global `x mod q` 2-to-1
     property or `rx 0` behavior, together with `2 * k₁ * s ≠ N mod q`) into `decide (x₁.val < τ)`
     (1 bit of `x₁` per query).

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

/-- Abstract prime-order group ECDSA verification ([JohnsonMenezesVanstone2001]): accepts `(r, s)`
iff `Q ≠ 0`, `r ≠ 0`, `s ≠ 0`, the recovered nonce point `X = (s⁻¹ * m') • g + (s⁻¹ * r) • Q` is
nonzero (`X ≠ 0`, rejecting the point at infinity without reading the totalized junk value `rx 0`),
and `rx X = r`. -/
@[expose] def ecdsaVerify [DecidableEq G] (g : G) (rx : G → ZMod q) (Q : G) (m' : ZMod q)
    (sig : ZMod q × ZMod q) : Bool :=
  let X := ecdsaRecoverNoncePoint g Q m' sig
  decide (Q ≠ 0 ∧ sig.1 ≠ 0 ∧ sig.2 ≠ 0 ∧ X ≠ 0 ∧ rx X = sig.1)

omit [Fact q.Prime] in
/-- Characterization of `ecdsaVerify = true`. -/
theorem ecdsaVerify_eq_true_iff [DecidableEq G] (g : G) (rx : G → ZMod q) (Q : G) (m' : ZMod q)
    (sig : ZMod q × ZMod q) :
    ecdsaVerify g rx Q m' sig = true ↔
      Q ≠ 0 ∧ sig.1 ≠ 0 ∧ sig.2 ≠ 0 ∧ ecdsaRecoverNoncePoint g Q m' sig ≠ 0 ∧
        rx (ecdsaRecoverNoncePoint g Q m' sig) = sig.1 := by
  simp [ecdsaVerify]

private theorem ecdsaRecoverNoncePoint_ecdsaSign_cand (g : G) (rx : G → ZMod q)
    (x k : (ZMod q)ˣ) (m' s' : ZMod q) :
    let sig := ecdsaSign g rx x k m'
    ecdsaRecoverNoncePoint g (ecdsaPublicKey g x) m' (sig.1, s') =
      (s'⁻¹ * ((k : ZMod q) * sig.2)) • g := by
  simp only [ecdsaRecoverNoncePoint, ecdsaPublicKey, ecdsaSign, smul_smul, ← add_smul,
    mul_inv_cancel_left₀ (Units.ne_zero k), mul_assoc, ← mul_add]

/-- Whenever `s ≠ 0`, `ecdsaRecoverNoncePoint` recovers the exact nonce point `R = k • g` from
`(Q, m', r, s)`. -/
theorem ecdsaRecoverNoncePoint_ecdsaSign (g : G) (rx : G → ZMod q) (x k : (ZMod q)ˣ)
    (m' : ZMod q) (hs : (ecdsaSign g rx x k m').2 ≠ 0) :
    ecdsaRecoverNoncePoint g (ecdsaPublicKey g x) m' (ecdsaSign g rx x k m') =
      (k : ZMod q) • g := by
  rw [ecdsaRecoverNoncePoint_ecdsaSign_cand g rx x k m' _, mul_left_comm, inv_mul_cancel₀ hs,
    mul_one]

/-- **ECDSA correctness**: for a nonzero generator `g ≠ 0`, every signature
`(r, s) = ecdsaSign g rx x k m'` with `r ≠ 0` and `s ≠ 0` verifies under `Q = x • g`. -/
theorem ecdsaVerify_ecdsaSign [DecidableEq G] (g : G) (hg : g ≠ 0) (rx : G → ZMod q)
    (x k : (ZMod q)ˣ) (m' : ZMod q)
    (hr : (ecdsaSign g rx x k m').1 ≠ 0) (hs : (ecdsaSign g rx x k m').2 ≠ 0) :
    ecdsaVerify g rx (ecdsaPublicKey g x) m' (ecdsaSign g rx x k m') = true := by
  rw [ecdsaVerify_eq_true_iff, ecdsaRecoverNoncePoint_ecdsaSign g rx x k m' hs]
  exact ⟨fun h => (smul_eq_zero.mp h).elim (Units.ne_zero x) hg, hr, hs,
    fun h => (smul_eq_zero.mp h).elim (Units.ne_zero k) hg, rfl⟩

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
  simp only [lindellEvalC3, mul_pow, oneAddPowHom_pow, map_mul, map_pow, Nat.cast_add,
    Nat.cast_mul, ofAdd_add, mul_assoc]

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

/-- **No-wraparound guard**: when `B_ρ * q + q ^ 2 ≤ N`, the integer plaintext
`ρ * q + m̃ + ṽ * x₁` stays strictly below `N` and therefore never wraps around modulo `N`. -/
theorem lindell_mta_no_wraparound {N B_ρ mTilde vTilde x₁_val : ℕ} (ρ : Fin B_ρ)
    (hm : mTilde < q) (hv : vTilde < q) (hx : x₁_val < q) (hguard : B_ρ * q + q ^ 2 ≤ N) :
    ρ.val * q + mTilde + vTilde * x₁_val < N := by
  have hρ := Nat.mul_lt_mul_of_pos_right ρ.isLt (Nat.Prime.pos (Fact.out : q.Prime))
  nlinarith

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
  refine Prod.ext rfl ?_
  dsimp only [lindell2PSign, lindellParty1Finish, lindellParty2Msg, ecdsaSign]
  rw [paillierDecrypt_lindellEvalC3 hcop q _ _ _ _ hc_key, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lindell_mta_no_wraparound (mTilde := lindellMtilde k₂ m')
      (vTilde := lindellVtilde k₂ x₂ _) ρ (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) hguard)]
  simp only [lindellMtilde, lindellVtilde, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
    zero_add, ZMod.natCast_zmod_val, Units.val_mul, mul_inv]
  ring

/-- **Two-party ECDSA correctness**: for `g ≠ 0` and under the no-wraparound guard
`B_ρ * q + q ^ 2 ≤ N`, any non-degenerate signature `(r, s)` (`r ≠ 0, s ≠ 0`) produced by
`lindell2PSign` verifies under the joint public key `Q = (x₁ * x₂) • g`. -/
theorem lindell2PSign_correct [DecidableEq G] {N B_ρ : ℕ} [NeZero N] (hcop : N.Coprime N.totient)
    (hguard : B_ρ * q + q ^ 2 ≤ N) (g : G) (hg : g ≠ 0) (rx : G → ZMod q) {x₁ : (ZMod q)ˣ}
    {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (x₂ k₁ k₂ : (ZMod q)ˣ) (m' : ZMod q) (ρ : Fin B_ρ) (r₃ : (ZMod N)ˣ)
    (hr : (lindell2PSign N g rx c_key x₂ k₁ k₂ m' ρ r₃).1 ≠ 0)
    (hs : (lindell2PSign N g rx c_key x₂ k₁ k₂ m' ρ r₃).2 ≠ 0) :
    ecdsaVerify g rx (lindellJointPublicKey g x₁ x₂) m'
      (lindell2PSign N g rx c_key x₂ k₁ k₂ m' ρ r₃) = true := by
  rw [lindell2PSign_eq_ecdsaSign hcop hguard g rx hc_key] at hr hs ⊢
  exact ecdsaVerify_ecdsaSign g hg rx (x₁ * x₂) (k₁ * k₂) m' hr hs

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
  have hα_mod : α % q = ((k₁ : ZMod q) * s).val := by
    refine (ZMod.val_natCast (n := q) α).symm.trans (congrArg ZMod.val ?_)
    simp only [α, s, lindellMtilde, lindellVtilde, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, Units.val_mul, mul_inv]
    field_simp [Units.ne_zero k₁]
  have hd_lt : α / q < q := Nat.div_lt_of_lt_mul (by
    dsimp only [α, lindellMtilde, lindellVtilde]
    nlinarith [ZMod.val_lt ((k₂ : ZMod q)⁻¹ * m'),
      ZMod.val_lt ((k₂ : ZMod q)⁻¹ * r * (x₂ : ZMod q)), ZMod.val_lt (x₁ : ZMod q)])
  rw [lindellParty1RealSPrime, lindellParty1SimSPrime]
  convert (dist_uniformOfFintype_fin_map_add_le B_ρ (α / q)
      (fun n : ℕ => ((n * q + ((k₁ : ZMod q) * s).val : ℕ) : ZMod N))).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hd_lt.le) (Nat.cast_nonneg _)) using 3
  funext ρ
  have hα_eq := hα_mod ▸ Nat.div_add_mod α q
  refine congrArg Nat.cast ?_
  dsimp only [α] at hα_eq ⊢
  nlinarith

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
  rw [lindellParty1SimC3]
  refine (le_of_eq (congrArg (dist · _) ?_)).trans
    ((dist_bind_le _ _ _).trans (lindell_party1_stat_sim_le N B_ρ x₁ x₂ k₁ k₂ r m'))
  rw [lindellParty1RealC3, lindellParty1RealSPrime, PMF.bind_map]
  exact congrArg _ (funext fun ρ => eval_lindellEvalC3_uniform_eq_paillierEncrypt q _ _ _ _ hc_key)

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
  rw [← closeTo_ofReal_iff_dist_le (by positivity)]
  simp only [lindellParty1RealView, lindellParty1SimView, ecdsaSignSession, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  conv =>
    arg 2
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft x₁)]
    enter [2, x₂]
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft k₁)]
  peel_binds x₂ k₂
  simp only [Equiv.coe_mulLeft, lindellJointPublicKey, ecdsaPublicKey, Units.val_mul, smul_smul,
    inv_mul_cancel_left₀ (Units.ne_zero x₁), inv_mul_cancel_left₀ (Units.ne_zero k₁)]
  rw [closeTo_ofReal_iff_dist_le (by positivity)]
  refine (le_of_eq (congrArg (dist · _) ?_)).trans
    ((dist_map_le _ _ _).trans (lindell_party1_c3_stat_sim_le N B_ρ hc_key x₂ k₁ k₂ _ m'))
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun c₃ hc₃ => ?_
  simp only [lindellParty1RealC3, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hc₃
  obtain ⟨ρ, _, r₃, _, rfl⟩ := hc₃
  exact congrArg (fun s => PMF.pure (LindellParty1View.mk _ _ _ _ s _))
    (lindell2PSign_eq_ecdsaSign hcop hguard g rx hc_key x₂ k₁ k₂ m' ρ r₃)

end CorruptParty1

/-- Modulus sizing corollary: combining the no-wraparound guard `B_ρ * q + q ^ 2 ≤ N` with
`(q : ℝ) / B_ρ ≤ 1 / 2 ^ σ` forces `q ^ 2 * 2 ^ σ + q ^ 2 ≤ N`. -/
theorem lindell_modulus_sizing_bound {q N B_ρ σ : ℕ} [NeZero B_ρ]
    (hguard : B_ρ * q + q ^ 2 ≤ N) (hstat : (q : ℝ) / B_ρ ≤ 1 / (2 ^ σ : ℝ)) :
    q ^ 2 * 2 ^ σ + q ^ 2 ≤ N := by
  have hBnat : q * 2 ^ σ ≤ B_ρ := by
    have := (div_le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos B_ρ)) (by positivity)).1 hstat
    exact_mod_cast (by linarith : (q : ℝ) * 2 ^ σ ≤ B_ρ)
  nlinarith

/-! ### 3B. Semi-Honest Corrupt-Party-2 Hybrid Step -/

section CorruptParty2

variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G]
  [Fintype C] [Nonempty C]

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
  simp only [lindellParty2RealView, lindellParty2HybridView, ecdsaSignSession,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  relabel_uniform (Equiv.mulRight x₂) with x₁
  relabel_uniform (Equiv.mulRight k₂) with k₁
  simp only [Equiv.coe_mulRight, lindellJointPublicKey, ecdsaPublicKey, Units.val_mul, smul_smul,
    mul_inv_cancel_right, mul_comm (x₁ : ZMod q), mul_comm (k₁ : ZMod q),
    inv_mul_cancel_left₀ (Units.ne_zero x₂), inv_mul_cancel_left₀ (Units.ne_zero k₂)]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
  peel_binds cQ₁
  relabel_uniform (Equiv.addRight (ι cQ₁ * (x₁ : ZMod q))) with rQ
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q))]
  peel_binds cR₁
  relabel_uniform (Equiv.addRight (ι cR₁ * (k₁ : ZMod q))) with rR
  simp only [Equiv.coe_addRight, add_smul, add_sub_cancel_right]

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
    simpa only [c₃_mal, lindellMaliciousC3, zero_mul, zero_add, ZMod.val_natCast] using
      congrArg ZMod.val (paillierDecrypt_lindellEvalC3 hcop q _ Δ (vTilde + q) 0 hc_key r₃)
  have hΔq : (Δ : ZMod q) = (mTilde : ZMod q) := by
    have hle := (Nat.mod_lt (N - (vTilde + q) * τ) (Nat.Prime.pos (Fact.out : q.Prime))).le.trans
      (Nat.le_add_left q mTilde)
    simp [Δ, lindellMaliciousOffset, Nat.cast_sub hle]
  have hk1 : (k₁ : ZMod q) ≠ 0 := Units.ne_zero k₁
  have hraw_q : (raw : ZMod q) = (k₁ : ZMod q) * s_honest := by
    simp only [raw, Nat.cast_add, Nat.cast_mul, hΔq, ZMod.natCast_self, add_zero, mTilde, vTilde,
      lindellMtilde, lindellVtilde, ZMod.natCast_zmod_val, s_honest, ecdsaSign, r, Units.val_mul,
      mul_inv]
    field_simp [hk1]
  have hv_lt : vTilde < q := ZMod.val_lt _
  have hbounds : (vTilde + q) * τ < 2 * q ^ 2 ∧ (vTilde + q) * (x₁ : ZMod q).val < 2 * q ^ 2 ∧
      vTilde + q ≤ (vTilde + q) * τ :=
    ⟨by nlinarith, by nlinarith [ZMod.val_lt (x₁ : ZMod q)], Nat.le_mul_of_pos_right _ hτ1⟩
  have hshift := Nat.mod_lt (mTilde + q - (N - (vTilde + q) * τ) % q)
    (Nat.Prime.pos (Fact.out : q.Prime))
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have : (vTilde + q) * (x₁ : ZMod q).val + (vTilde + q) ≤ (vTilde + q) * τ := by nlinarith
    simp only [s_mal, lindellParty1Finish, hdec, Nat.mod_eq_of_lt (show raw < N by
      dsimp only [raw, Δ, lindellMaliciousOffset]
      omega), hraw_q, inv_mul_cancel_left₀ hk1]
  · have ⟨hlo, hhi⟩ : N ≤ raw ∧ raw - N < N := by
      have : (vTilde + q) * τ ≤ (vTilde + q) * (x₁ : ZMod q).val := Nat.mul_le_mul_left _ hge
      dsimp only [raw, Δ, lindellMaliciousOffset]
      omega
    have hs_eq : s_mal = s_honest - (k₁ : ZMod q)⁻¹ * (N : ZMod q) := by
      simp only [s_mal, lindellParty1Finish, hdec, Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt hhi,
        Nat.cast_sub hlo, hraw_q, mul_sub, inv_mul_cancel_left₀ hk1]
    exact ⟨hs_eq, fun heq => hndvd ((ZMod.natCast_eq_zero_iff N q).mp
      ((mul_eq_zero.mp (sub_eq_self.mp (hs_eq ▸ heq))).resolve_left (inv_ne_zero hk1)))⟩

/-- **Exact 1-Bit Selective-Failure Oracle**: for `g ≠ 0`, under the pointwise nonzero-scalar
2-to-1 fiber condition at `k = k₁ * k₂` (`∀ a ≠ 0, rx (a • g) = rx (k • g) → a = k ∨ a = -k`) and
`2 * k₁ * s_honest ≠ (N : ZMod q)` (excluding the ECDSA `-s_honest` negation collision), Party 1's
verification bit on `lindellMaliciousC3` equals `decide ((x₁ : ZMod q).val < τ)`, leaking one exact
bit of `x₁` via accept/abort.

Unlike a global `∀ a b, rx (a • g) = rx (b • g) → a = b ∨ a = -b` premise (which holds for
unreduced affine `x`-coordinates in `𝔽_p`, but fails for `x mod q` on `p > q` curves such as
secp256k1 and NIST P-256 at `r.val < p - q` and on `q > p` curves with `(0, ±y)` when `rx 0 = 0`),
this pointwise nonzero-scalar premise holds on all `q > p` prime-order curves regardless of `rx 0`
and on `p > q` curves whenever `r.val ≥ p - q`. -/
theorem lindell_malformed_c3_verify_eq_decide [DecidableEq G] {N : ℕ} [NeZero N]
    (hcop : N.Coprime N.totient) (hndvd : ¬ q ∣ N) (hN : 2 * q ^ 2 ≤ N)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτq : τ < q) (g : G) (hg : g ≠ 0) (rx : G → ZMod q)
    {x₁ : (ZMod q)ˣ} {c_key : (ZMod (N ^ 2))ˣ}
    (hc_key : c_key ∈ (ProbComp.eval (paillierEncrypt N ((x₁ : ZMod q).val : ZMod N))).support)
    (x₂ k₁ k₂ : (ZMod q)ˣ) (m' : ZMod q) (r₃ : (ZMod N)ˣ)
    (hrx_sym : ∀ a : ZMod q, a ≠ 0 →
      rx (a • g) = rx (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) • g) →
        a = ((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) ∨ a = -((k₁ * k₂ : (ZMod q)ˣ) : ZMod q))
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
  · rw [decide_eq_true hlt, show s_mal = _ from hleak.1 hlt]
    exact ecdsaVerify_ecdsaSign g hg rx (x₁ * x₂) (k₁ * k₂) m' hr hs
  · rw [decide_eq_false hlt, Bool.eq_false_iff, Ne, ecdsaVerify_eq_true_iff]
    rintro ⟨_, _, hsmal0, _, hrx⟩
    obtain ⟨hshift, hne⟩ := hleak.2 (Nat.le_of_not_lt hlt)
    rw [lindellJointPublicKey, show (r, s_mal) = ((ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m').1, s_mal)
      from rfl, ecdsaRecoverNoncePoint_ecdsaSign_cand] at hrx
    have ha0 : s_mal⁻¹ * (((k₁ * k₂ : (ZMod q)ˣ) : ZMod q) *
        (ecdsaSign g rx (x₁ * x₂) (k₁ * k₂) m').2) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hsmal0) (mul_ne_zero (Units.ne_zero (k₁ * k₂)) hs)
    rcases hrx_sym _ ha0 hrx with h | h <;> field_simp [hsmal0] at h
    · exact hne h.symm
    · rw [show s_mal = _ from hshift] at h
      field_simp [Units.ne_zero k₁] at h
      exact hne_neg (by linear_combination h)

end SelectiveFailureAttack

end Cslib.Crypto.Protocols.Threshold
