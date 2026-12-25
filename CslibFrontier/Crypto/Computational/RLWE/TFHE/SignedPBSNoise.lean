/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedPBS
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decoding-Error Game and Sub-Gaussian Tails for Approximate-Signed TFHE PBS

Probabilistic decoding-error bounds for the approximate-signed programmable bootstrapping
`approxSignedPBS` of `CslibFrontier.Crypto.Computational.RLWE.TFHE.SignedPBS` (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013], [MicciancioPeikert2012],
[Vershynin2018]):

1. **Decoding-error game (`approxSignedPBSDecodeErrorGame`)**: samples a binary LWE secret `s_in`,
   an integer RLWE secret `S : Negacyclic ℤ d`, a uniform input mask `a_in`, an integer input error
   `e_in`, a `2 ^ shift`-scaled bootstrapping key `bk` via `rgswVecLaw`, and an LWE key-switching
   key `ksk` via `lweKskLaw`; encrypts `m` at scale `⌊q / (2 * d)⌋` with error `e_in`; runs
   `approxSignedPBS b_g shift b_ks bk ksk f ct_in`; and outputs whether `ZMod.modulusSwitch p`
   fails to recover `outMsg`.
2. **Five-tail union bound (`succProbability_approxSignedPBSDecodeErrorGame_le`)**: whenever the
   gadget divisibility/range conditions, lookup-table flatness on radius
   `2 * d / q * B_in + m.val * (q % (2 * d)) / q + (1 + W) / 2`, and strict decoding budget
   `2 * p * approxSignedPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q` hold, decoding fails with
   probability at most `(if n = 0 ∨ shift = 0 then 0 else δ_S) + δ_s + δ_in + δ_bk + δ_ksk`.
3. **Sub-Gaussian specialization
   (`succProbability_approxSignedPBSDecodeErrorGame_le_of_subgaussian`)**:
   specializes `S` and the `bk`/`ksk` errors to independent finite-support coordinate laws
   satisfying `ProbabilityTheory.HasSubgaussianMGF` with variance proxies `σ_S ^ 2`, `σ_bk ^ 2`,
   and `σ_ksk ^ 2` (background: [Hoeffding1963], [Vershynin2018]), reusing
   `RLWE.toOuterMeasure_polyOfCoeffLaw_le`, `bkErrLawOfCoeff_tail_subgaussian_le`, and
   `kskErrLaw_tail_subgaussian_le`.
4. **Half-modulus overflow sharpness
   (`succProbability_approxSignedPBSDecodeErrorGame_halfModulus_eq_one`)**:
   when `2 * d ∣ q`, `outMsg ≠ -outMsg`, and `inErrLaw` is `PMF.pure (q / 2 : ℤ)`, the negacyclic
   lookup table shifts `m` to `m + d` and decodes to `-outMsg ≠ outMsg` (without requiring
   `p ∣ q`), forcing decoding failure with probability exactly `1`.

## Scope

* **Boundary regimes (`n = 0` and `shift = 0`)**: `approxSignedPBSNoiseBound` adds the truncation
  term `(d * B_S + 1) * (2 ^ shift / 2)` inside the `n`-step blind-rotation factor, so `B_S`
  drops out whenever `shift = 0` (`approxSignedPBSNoiseBound_zero`) or `n = 0` (zero CMux steps;
  `lweKeySwitch` reads only `(castPoly S).coeffs`). All three theorems guard their `S`-norm
  hypothesis with `n ≠ 0 ∧ shift ≠ 0 →` and omit `δ_S` when `n = 0 ∨ shift = 0` (bounding `S`
  internally by its finite pointwise maximum coefficient). At `n = 0`, the gadget divisibility
  hypothesis `hq_g : q ∣ 2 ^ (shift + ℓ * b_g)` is inherited from `approxSignedPBS_correct`.
* **Modulus and output-modulus assumptions**: `approxSignedPBSDecodeErrorGame` omits `[NeZero p]`.
  All three theorems derive `NeZero q` internally from the strict budget `hbudget`. The two
  upper-bound theorems keep essential `[NeZero d] [NeZero p]`; the half-modulus sharpness theorem
  omits `[NeZero p]` (handling `p = 0` directly since `ZMod.modulusSwitch 0` is identically `0` and
  `outMsg ≠ -outMsg` forces `outMsg ≠ 0`) and derives `NeZero d` from `hdq : 2 * d ∣ q` and
  `NeZero q` (without requiring `p ∣ q`).
* **Zero-proxy convention**: `σ_S`, `σ_bk`, `σ_ksk : ℝ≥0` carry no positivity guard; when a proxy
  is `0`, division by `0` in `ℝ` yields `-((B + 1) ^ 2) / 0 = 0`, giving the trivial tail `2` per
  coordinate. Sharp zero-tail behavior at `σ = 0` follows from
  `ProbabilityTheory.HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero`.
* **Worst-case key tails**: the union bound is stated in terms of the deterministic
  `approxSignedPBSNoiseBound` budget and per-coordinate `ℓ_∞` tails (not adaptive variance along
  the blind rotation, which `TFHE.SubGaussian` handles for unsigned gadgets). Computational or
  circular security reductions and signed scalar LWE key-switching are out of scope. Contrast with
  `CslibFrontier/Crypto/Computational/RLWE/TFHE/Noise.lean` (unsigned gadgets, `tfheEvalKeyLaw`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.approxSignedPBSDecodeErrorGame`: probabilistic decoding-error game for
  `approxSignedPBS` over arbitrary secret, input-error, and key-error distributions.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_approxSignedPBSDecodeErrorGame_le`: five-tail union
  bound on `approxSignedPBSDecodeErrorGame` (four tails when `n = 0 ∨ shift = 0`).
* `Cslib.Crypto.RLWE.TFHE.succProbability_approxSignedPBSDecodeErrorGame_le_of_subgaussian`:
  exponential tail specialization for independent coordinate laws for `S` and the `bk`/`ksk`
  errors.
* `Cslib.Crypto.RLWE.TFHE.succProbability_approxSignedPBSDecodeErrorGame_halfModulus_eq_one`:
  exact `= 1` failure probability under the half-modulus `q / 2` input-noise shift at the true
  `outMsg` when `outMsg ≠ -outMsg`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, LNCS 10031, Springer, 2016, pp. 3–33.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, LNCS 8042, Springer, 2013, pp. 75–92.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Advances in Cryptology -- EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 700–718.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Negacyclic
  Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Decoding-Error Game -/

/-- Probabilistic decoding-error game for approximate-signed TFHE programmable bootstrapping:
samples a binary LWE secret `s_in`, an integer RLWE secret `S`, a uniform input mask `a_in`, an
integer input error `e_in`, a `2 ^ shift`-scaled bootstrapping key `bk` via `rgswVecLaw`, and an
LWE key-switching key `ksk` via `lweKskLaw`; encrypts `m` at scale `⌊q / (2 * d)⌋` with error
`e_in`; runs `approxSignedPBS`; and outputs whether `ZMod.modulusSwitch p` disagrees with
`outMsg`. -/
@[expose] noncomputable def approxSignedPBSDecodeErrorGame {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] (b_g shift b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let bk ← rgswVecLaw b_g (castPoly (q := q) S)
    (fun i => (2 ^ shift : ZMod q) • (if s_in i then 1 else 0)) bkErrLaw
  let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly (q := q) S).coeffs kskErrLaw
  let ct_in := lweEncrypt (binarySecret q s_in) a_in
    (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
  let ct_out := approxSignedPBS b_g shift b_ks bk ksk f ct_in
  pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

/-! ### 2. Tail Union Bound and Sub-Gaussian Specialization -/

/-- `approxSignedPBSNoiseBound` is independent of `B_S` whenever `n = 0` or `shift = 0`. -/
private theorem approxSignedPBSNoiseBound_congr_secret
    (n d b_g ℓ shift B_rgsw B_S B_S' b_ks ℓ_ks B_lweks : ℕ)
    (h : n ≠ 0 ∧ shift ≠ 0 → B_S' = B_S) :
    approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S' b_ks ℓ_ks B_lweks =
      approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S b_ks ℓ_ks B_lweks := by
  by_cases h0 : n = 0 ∨ shift = 0
  · rcases h0 with rfl | rfl
    · simp only [approxSignedPBSNoiseBound, zero_mul]
    · simp only [approxSignedPBSNoiseBound_zero]
  · rw [h (not_or.mp h0)]

/-- Shared outer-measure peel for `approxSignedPBSDecodeErrorGame`, dropping the RLWE secret tail
when `n = 0 ∨ shift = 0` by supplying `S`'s finite pointwise maximum coefficient as `B_S'`. -/
private theorem toOuterMeasure_approxSignedPBSGame_le {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero q]
    (b_g shift b_ks W B_S B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (f : ZMod (2 * d) → ZMod q) (m : ZMod (2 * d)) (outMsg : ZMod p)
    (badIn : Set ℤ) (δ_S δ_s δ_in δ_bk δ_ksk : ℝ≥0) (ev : Set Bool)
    (hS : n ≠ 0 ∧ shift ≠ 0 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ)} ≤ δ_S)
    (hs : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure badIn ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ (B_rgsw : ℤ) ∧ |(err.2 k j).coeffs i| ≤ (B_rgsw : ℤ)} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk)
    (hgood : ∀ (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (B_S' : ℕ)
        (a_in : Fin n → ZMod q) (e_in : ℤ)
        (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
        (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d) (e_ksk : Fin d → Fin ℓ_ks → ℤ),
      BitString.weight s_in ≤ W → (∀ i : Fin d, |S.coeffs i| ≤ (B_S' : ℤ)) →
      (n ≠ 0 ∧ shift ≠ 0 → B_S' = B_S) → e_in ∉ badIn →
      IsApproxSignedBootKey b_g shift (castPoly (q := q) S) s_in bk e₀ e₁ →
      (∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ)) →
      (∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ)) →
      IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly (q := q) S).coeffs ksk e_ksk →
      (∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ)) →
      let ct_in := lweEncrypt (binarySecret q s_in) a_in
        (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
      let ct_out := approxSignedPBS b_g shift b_ks bk ksk f ct_in
      decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg) ∉ ev) :
    (approxSignedPBSDecodeErrorGame b_g shift b_ks sInLaw sRLWELaw inErrLaw bkErrLaw kskErrLaw
      f m outMsg).toOuterMeasure ev ≤
      (((if n = 0 ∨ shift = 0 then 0 else δ_S) + δ_s + δ_in + δ_bk + δ_ksk : ℝ≥0) : ℝ≥0∞) := by
  have hinner (s_in : Fin n → Bool) (hs_in : BitString.weight s_in ≤ W)
      (S : Negacyclic ℤ d) (B_S' : ℕ) (hSB : ∀ i : Fin d, |S.coeffs i| ≤ (B_S' : ℤ))
      (hBeq : n ≠ 0 ∧ shift ≠ 0 → B_S' = B_S) :
      ((do
        let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
        let e_in ← inErrLaw
        let bk ← rgswVecLaw b_g (castPoly (q := q) S)
          (fun i => (2 ^ shift : ZMod q) • (if s_in i then 1 else 0)) bkErrLaw
        let ksk ← lweKskLaw b_ks (binarySecret q s_in) (castPoly (q := q) S).coeffs kskErrLaw
        let ct_in := lweEncrypt (binarySecret q s_in) a_in
          (((m.val : ℤ) * (q / (2 * d) : ℕ) + e_in : ℤ) : ZMod q)
        let ct_out := approxSignedPBS b_g shift b_ks bk ksk f ct_in
        pure (decide (ZMod.modulusSwitch p (ct_out.phase (binarySecret q s_in)) ≠ outMsg)) :
          PMF Bool).toOuterMeasure ev) ≤ (δ_in : ℝ≥0∞) + δ_bk + δ_ksk := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun a_in =>
      (PMF.toOuterMeasure_bind_le_add inErrLaw _ badIn ev ((δ_bk : ℝ≥0∞) + δ_ksk)
        fun e_in _ he_in =>
        (toOuterMeasure_rgswVec_bind_le b_g B_rgsw (castPoly (q := q) S)
          (fun i => (2 ^ shift : ZMod q) • (if s_in i then 1 else 0)) bkErrLaw δ_bk δ_ksk ev _
          hbk fun bk ⟨e₀, e₁, hbk_ok, he₀, he₁⟩ =>
          toOuterMeasure_lweKskLaw_bind_le b_ks B_lweks (binarySecret q s_in)
            (castPoly (q := q) S).coeffs kskErrLaw δ_ksk ev _ hksk
            fun ksk ⟨e_ksk, hksk_ok, he_ksk⟩ => by
              change (PMF.pure _).toOuterMeasure ev ≤ 0
              rw [PMF.toOuterMeasure_pure_apply,
                ite_eq_right (hgood s_in S B_S' a_in e_in bk ksk e₀ e₁ e_ksk hs_in hSB hBeq he_in
                  hbk_ok he₀ he₁ hksk_ok he_ksk)]).trans_eq (ENNReal.coe_add _ _)).trans
      ((add_le_add hin le_rfl).trans_eq (by ring))
  simp only [approxSignedPBSDecodeErrorGame, ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add sInLaw _ _ ev
    ((((if n = 0 ∨ shift = 0 then 0 else δ_S) : ℝ≥0) : ℝ≥0∞) + δ_in + δ_bk + δ_ksk)
    fun s_in _ hs_in => ?_).trans ((add_le_add hs le_rfl).trans_eq (by ring))
  by_cases h0 : n = 0 ∨ shift = 0
  · rw [ite_eq_left h0, ENNReal.coe_zero, zero_add]
    refine PMF.toOuterMeasure_bind_le sRLWELaw _ _ fun S =>
      hinner s_in (not_not.mp hs_in) S (Finset.univ.sup fun i => (S.coeffs i).natAbs)
        (fun i => by
          rw [← Int.natCast_natAbs (S.coeffs i)]
          exact Int.ofNat_le.mpr
            (Finset.le_sup (f := fun j : Fin d => (S.coeffs j).natAbs) (Finset.mem_univ i)))
        (fun h => (not_or.mpr h h0).elim)
  · rw [ite_eq_right h0]
    refine (PMF.toOuterMeasure_bind_le_add sRLWELaw _ _ ev ((δ_in : ℝ≥0∞) + δ_bk + δ_ksk)
      fun S _ hS_in => hinner s_in (not_not.mp hs_in) S B_S (not_not.mp hS_in)
        fun _ => rfl).trans ((add_le_add (hS (not_or.mp h0)) le_rfl).trans_eq (by ring))

/-- Five-tail union bound for `approxSignedPBSDecodeErrorGame`: under gadget divisibility `hq_g`,
key-switching range `hq_ks`, a negacyclic lookup table `f` encoding `outMsg` at `m` and flat on
radius `2 * d / q * B_in + m.val * (q % (2 * d)) / q + (1 + W) / 2`, and the strict worst-case
budget `hbudget`, decoding fails with probability at most
`(if n = 0 ∨ shift = 0 then 0 else δ_S) + δ_s + δ_in + δ_bk + δ_ksk`. When `n = 0` or `shift = 0`,
`B_S` drops out of `approxSignedPBSNoiseBound`, so `hS` is vacuous and `δ_S` is not charged. -/
theorem succProbability_approxSignedPBSDecodeErrorGame_le {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero p] (b_g shift b_ks W B_S B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hq_g : q ∣ 2 ^ (shift + ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget :
      2 * p * approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (δ_S δ_s δ_in δ_bk δ_ksk : ℝ≥0)
    (hS : n ≠ 0 ∧ shift ≠ 0 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ)} ≤ δ_S)
    (hs : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : bkErrLaw.toOuterMeasure
      {err | ¬ ∀ k j i,
        |(err.1 k j).coeffs i| ≤ (B_rgsw : ℤ) ∧ |(err.2 k j).coeffs i| ≤ (B_rgsw : ℤ)} ≤ δ_bk)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (approxSignedPBSDecodeErrorGame (q := q) b_g shift b_ks sInLaw sRLWELaw inErrLaw bkErrLaw
      kskErrLaw f m outMsg).succProbability ≤
      (if n = 0 ∨ shift = 0 then 0 else δ_S) + δ_s + δ_in + δ_bk + δ_ksk := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  refine Game.succProbability_le_of_toOuterMeasure_true_le <|
    toOuterMeasure_approxSignedPBSGame_le b_g shift b_ks W B_S B_rgsw B_lweks sInLaw sRLWELaw
      inErrLaw bkErrLaw kskErrLaw f m outMsg _ δ_S δ_s δ_in δ_bk δ_ksk {true} hS hs hin hbk hksk
      fun s_in S B_S' a_in e_in bk ksk e₀ e₁ e_ksk hs_in hSB hBeq he_in hbk_ok he₀ he₁ hksk_ok
        he_ksk => ?_
  have hwt : (BitString.weight s_in : ℚ) ≤ W := by exact_mod_cast hs_in
  have hE : |(e_in : ℚ)| ≤ B_in := by exact_mod_cast not_not.mp he_in
  have hbudget' :
      2 * p * approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S' b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q :=
    approxSignedPBSNoiseBound_congr_secret n d b_g ℓ shift B_rgsw B_S B_S' b_ks ℓ_ks B_lweks hBeq ▸
      hbudget
  have hdec := approxSignedPBS_decode_correct b_g shift b_ks B_rgsw B_S' B_lweks hq_g hq_ks S hSB
    s_in bk e₀ e₁ hbk_ok he₀ he₁ ksk e_ksk hksk_ok he_ksk f hf _ m _ _ outMsg
    (phase_lweEncrypt (binarySecret q s_in) a_in _) (exists_abs_scaled_div_sub_le m hE)
    (fun δ hδ => htol δ (by linarith)) hfout hbudget'
  dsimp only
  simp only [Set.mem_singleton_iff, decide_eq_true_eq, ne_eq, not_not, hdec]

/-- Sub-Gaussian specialization of `succProbability_approxSignedPBSDecodeErrorGame_le`: the integer
RLWE secret `S`, bootstrapping-key error `bkErrLaw`, and LWE key-switching error `kskErrLaw` are
drawn from independent finite-support coordinate laws with `HasSubgaussianMGF` variance proxies
`σ_S ^ 2`, `σ_bk ^ 2`, and `σ_ksk ^ 2`. No positivity guard is imposed on `σ_S`, `σ_bk`, `σ_ksk`
(at `σ = 0`, Lean's division by `0` gives the trivial per-coordinate tail `2`), and `hsub_S` is
vacuous with `0` secret tail when `n = 0 ∨ shift = 0`. -/
theorem succProbability_approxSignedPBSDecodeErrorGame_le_of_subgaussian
    {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    {Ω_S Ω_bk Ω_ksk : Type*}
    [Finite Ω_S] [MeasurableSpace Ω_S] [MeasurableSingletonClass Ω_S]
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (b_g shift b_ks W B_S B_in B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool))
    (val_S : Ω_S → ℤ) (μ_S : Fin d → PMF Ω_S)
    (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ → PMF Ω_bk)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin d × Fin ℓ_ks → PMF Ω_ksk)
    (σ_S σ_bk σ_ksk : ℝ≥0)
    (hsub_S : n ≠ 0 ∧ shift ≠ 0 → ∀ i : Fin d,
      HasSubgaussianMGF (fun x => (val_S x : ℝ)) (σ_S ^ 2) (μ_S i).toMeasure)
    (hsub_bk : ∀ k idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk k idx).toMeasure)
    (hsub_ksk : ∀ jr,
      HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk jr).toMeasure)
    (hq_g : q ∣ 2 ^ (shift + ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * (d : ℚ) / q * B_in + (m.val : ℚ) * ((q % (2 * d) : ℕ) : ℚ) / q +
        (1 + (W : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget :
      2 * p * approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q)
    (δ_s δ_in : ℝ≥0)
    (hs : sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_s)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    (approxSignedPBSDecodeErrorGame (q := q) b_g shift b_ks sInLaw
      ((Probability.PMF.pi μ_S).map fun ω => Negacyclic.ofCoeffs fun i => val_S (ω i))
      inErrLaw (bkErrLawOfCoeff val_bk μ_bk)
      ((Probability.PMF.pi μ_ksk).map fun ω j r => val_ksk (ω (j, r)))
      f m outMsg).succProbability ≤
      (if n = 0 ∨ shift = 0 then 0 else
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_S + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_S : ℝ) ^ 2))))) +
      δ_s + δ_in +
      Real.toNNReal ((2 * n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
      Real.toNNReal ((d * ℓ_ks : ℝ) *
        (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) :=
  succProbability_approxSignedPBSDecodeErrorGame_le b_g shift b_ks W B_S B_in B_rgsw B_lweks
    sInLaw _ inErrLaw _ _ hq_g hq_ks f hf m outMsg hfout htol hbudget _ δ_s δ_in _ _
    (fun hsh => toOuterMeasure_polyOfCoeffLaw_le μ_S val_S σ_S B_S (hsub_S hsh)) hs hin
    (bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_rgsw hsub_bk)
    (kskErrLaw_tail_subgaussian_le val_ksk μ_ksk σ_ksk B_lweks hsub_ksk)

/-! ### 3. Half-Modulus Input-Overflow Sharpness -/

/-- Exact `= 1` decoding failure under a half-modulus `q / 2` input-noise shift: when `2 * d ∣ q`,
`f` is negacyclic with `f m` encoding the true `outMsg`, `outMsg ≠ -outMsg` (equivalently
`2 * outMsg ≠ 0`), `f` is flat on radius `(1 + W) / 2` around `m`, and the secret and key-error
supports satisfy the strict noise budget `hbudget`, injecting `e_in = q / 2` moves `m` to `m + d`,
where `f (m + d) = -f m` decodes to `-outMsg ≠ outMsg` via `modulusSwitch_neg_scaled_add_eq`
(without requiring `p ∣ q`). When `n = 0` or `shift = 0`, `hS_supp` is vacuous. -/
theorem succProbability_approxSignedPBSDecodeErrorGame_halfModulus_eq_one
    {d q ℓ ℓ_ks n p : ℕ} (b_g shift b_ks W B_S B_rgsw B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (bkErrLaw : PMF ((Fin n → Fin ℓ → Negacyclic ℤ d) × (Fin n → Fin ℓ → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hdq : 2 * d ∣ q) (hq_g : q ∣ 2 ^ (shift + ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hS_supp : n ≠ 0 ∧ shift ≠ 0 →
      ∀ S ∈ sRLWELaw.support, ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (hs_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ k j i, |(err.1 k j).coeffs i| ≤ (B_rgsw : ℤ) ∧ |(err.2 k j).coeffs i| ≤ (B_rgsw : ℤ))
    (hksk_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hne : outMsg ≠ -outMsg)
    (htol : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 + (W : ℚ)) / 2 → f (m + (δ : ZMod (2 * d))) = f m)
    (hbudget :
      2 * p * approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
    let _ : NeZero d :=
      ⟨right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (Nat.zero_lt_of_lt hbudget).ne' hdq)⟩
    (approxSignedPBSDecodeErrorGame (d := d) (q := q) b_g shift b_ks sInLaw sRLWELaw
      (PMF.pure ((q / 2 : ℕ) : ℤ)) bkErrLaw kskErrLaw f m outMsg).succProbability = 1 := by
  let _ : NeZero q := ⟨(Nat.zero_lt_of_lt hbudget).ne'⟩
  let _ : NeZero d :=
    ⟨right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (Nat.zero_lt_of_lt hbudget).ne' hdq)⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero <|
    (toOuterMeasure_approxSignedPBSGame_le b_g shift b_ks W B_S B_rgsw B_lweks sInLaw sRLWELaw _
      bkErrLaw kskErrLaw f m outMsg {e | e ≠ ((q / 2 : ℕ) : ℤ)} 0 0 0 0 0 {false}
      (fun hsh => (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hS_supp hsh _ h)).le)
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hs_supp _ h)).le
      (by simp)
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hbk_supp _ h)).le
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun _ h => not_not.mpr (hksk_supp _ h)).le
      fun s_in S B_S' a_in e_in bk ksk e₀ e₁ e_ksk hs_in hSB hBeq he_in hbk_ok he₀ he₁ hksk_ok
        he_ksk => ?_).trans (by simp)
  obtain rfl := not_ne_iff.mp he_in
  have hwt : (BitString.weight s_in : ℚ) ≤ W := by exact_mod_cast hs_in
  have hbudget' :
      2 * p * approxSignedPBSNoiseBound n d b_g ℓ shift B_rgsw B_S' b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q :=
    approxSignedPBSNoiseBound_congr_secret n d b_g ℓ shift B_rgsw B_S B_S' b_ks ℓ_ks B_lweks hBeq ▸
      hbudget
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ 0 + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (d : ZMod (2 * d)) + (δ : ZMod (2 * d))) = f (m + (d : ZMod (2 * d))) := fun δ hδ => by
    rw [add_right_comm, hf, hf, htol δ (by linarith)]
  obtain ⟨e_out, hph, hbd⟩ := approxSignedPBS_correct b_g shift b_ks B_rgsw B_S' B_lweks hq_g hq_ks
    S hSB s_in bk e₀ e₁ hbk_ok he₀ he₁ ksk e_ksk hksk_ok he_ksk f hf _ (m + (d : ZMod (2 * d))) _ 0
    (phase_lweEncrypt (binarySecret q s_in) a_in _) (exists_halfModulus_scaled_eq hdq m) hflat
  dsimp only
  rcases eq_or_ne p 0 with rfl | hp
  · have hout : (0 : ZMod 0) ≠ outMsg := fun h => hne (by rw [← h, neg_zero])
    simp only [ZMod.modulusSwitch, Nat.cast_zero, zero_div, zero_mul, round_zero, Int.cast_zero,
      Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hout, not_false_eq_true]
  · have : NeZero p := ⟨hp⟩
    rw [hph, hf, hfout, modulusSwitch_neg_scaled_add_eq outMsg hbd hbudget']
    simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, ne_eq, not_not, hne.symm,
      not_false_eq_true]

/-! ### 4. Joint-Satisfiability and Noise-Overflow Witnesses -/

/-- Fair `±1` coin coordinate map. -/
private def coinVal (x : Bool) : ℤ := if x then 1 else -1

/-- Non-constant negacyclic lookup table on `ZMod 8` into `ZMod 65536`: encodes `outMsg = 2` in
`ZMod 3` (where `3 ∤ 65536`) on `[4, 7]` and its negation on `[0, 3]`. -/
private def witLUT (x : ZMod (2 * 4)) : ZMod 65536 :=
  if x.val < 4 then -((2 * (65536 / 3) : ℕ) : ZMod 65536) else ((2 * (65536 / 3) : ℕ) : ZMod 65536)

private theorem isNegacyclicLUT_witLUT : IsNegacyclicLUT 4 65536 witLUT := by
  intro x
  fin_cases x <;> decide

private theorem witLUT_flat (δ : ℤ) (hδ : |(δ : ℚ)| < 2) :
    witLUT (6 + (δ : ZMod (2 * 4))) = witLUT 6 := by
  have h : |δ| < 2 := by exact_mod_cast hδ
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  interval_cases δ <;> decide

private theorem abs_coinVal_le_one (x : Bool) : |coinVal x| ≤ (1 : ℤ) := by
  cases x <;> decide

-- Witness 1: Closed sub-Gaussian instantiation at `d = 4`, `n = 2`, `p = 3`, `shift = 2 > 0`,
-- `q = 2 ^ 16 = 65536` (`3 ∤ 65536`), `b_g = 1`, `ℓ = 14` (`65536 ∣ 2 ^ 16`), `b_ks = 1`,
-- `ℓ_ks = 16`, uniform binary secret `s_in`, and randomized fair `±1` coin `S`, `e_in`, and
-- `bk`/`ksk` errors (`σ = 1`, thresholds `35`): the sub-Gaussian union bound is strictly below `1`
-- at the non-zero output `outMsg = 2 : ZMod 3`.
private example :
    (approxSignedPBSDecodeErrorGame 1 2 1
      (PMF.uniformOfFintype (Fin 2 → Bool))
      ((Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => coinVal (ω i))
      ((PMF.uniformOfFintype Bool).map coinVal)
      (bkErrLawOfCoeff coinVal fun (_ : Fin 2) (_ : RGSWCoeffIdx 4 14) =>
        PMF.uniformOfFintype Bool)
      ((Probability.PMF.pi fun _ : Fin 4 × Fin 16 => PMF.uniformOfFintype Bool).map
        fun ω j r => coinVal (ω (j, r)))
      witLUT 6 (2 : ZMod 3)).succProbability < 1 := by
  refine lt_of_le_of_lt (succProbability_approxSignedPBSDecodeErrorGame_le_of_subgaussian
    1 2 1 2 35 1 35 35 _ coinVal _ _ coinVal _ coinVal _ 1 1 1
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) (by norm_num) (by norm_num)
    witLUT isNegacyclicLUT_witLUT 6 (2 : ZMod 3) (by decide)
    (fun δ hδ => witLUT_flat δ (hδ.trans_lt (by norm_num)))
    (by norm_num [approxSignedPBSNoiseBound]) 0 0
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun s _ => not_not.mpr (BitString.weight_le_length s)).le
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ he =>
      not_not.mpr <| by
        obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
        exact abs_coinVal_le_one b).le) ?_
  have hexp : (649 : ℝ) < Real.exp 648 := by
    linarith [Real.add_one_lt_exp (x := 648) (by norm_num)]
  rw [← NNReal.coe_lt_coe]
  push_cast
  simp only [or_self, ↓reduceIte]
  rw [Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  rw [show -(36 : ℝ) ^ 2 / (2 * 1 ^ 2) = -648 by norm_num, Real.exp_neg, ← div_eq_mul_inv]
  have hpos := Real.exp_pos 648
  field_simp
  nlinarith

-- Witness 2: Closed genuine noise-overflow witness at the same `d = 4`, `n = 2`, `p = 3`,
-- `shift = 2 > 0`, `q = 65536` (`3 ∤ 65536`), `b_g = 1`, `ℓ = 14`, `b_ks = 1`, `ℓ_ks = 16`, with
-- uniform binary `s_in` and randomized fair `±1` coin `S` and `bk`/`ksk` errors: injecting the
-- half-modulus input shift `q / 2 = 32768` forces exact decoding failure probability `1` at the
-- true expected output `outMsg = 2 : ZMod 3` (since `witLUT 6` maps to `2` while `witLUT 2`
-- decodes to `-2 = 1 ≠ 2`).
private example :
    (approxSignedPBSDecodeErrorGame 1 2 1
      (PMF.uniformOfFintype (Fin 2 → Bool))
      ((Probability.PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map
        fun ω => Negacyclic.ofCoeffs fun i => coinVal (ω i))
      (PMF.pure ((65536 / 2 : ℕ) : ℤ))
      (bkErrLawOfCoeff coinVal fun (_ : Fin 2) (_ : RGSWCoeffIdx 4 14) =>
        PMF.uniformOfFintype Bool)
      ((Probability.PMF.pi fun _ : Fin 4 × Fin 16 => PMF.uniformOfFintype Bool).map
        fun ω j r => coinVal (ω (j, r)))
      witLUT 6 (2 : ZMod 3)).succProbability = 1 := by
  refine succProbability_approxSignedPBSDecodeErrorGame_halfModulus_eq_one 1 2 1 2 1 1 1 _ _ _ _
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ hS i => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hS
      simpa only [Negacyclic.coeffs_ofCoeffs, Nat.cast_one] using abs_coinVal_le_one (ω i))
    (fun s _ => BitString.weight_le_length s)
    (fun _ hbk k j i => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbk
      exact ⟨abs_coinVal_le_one _, abs_coinVal_le_one _⟩)
    (fun _ hksk j r => by
      obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hksk
      exact abs_coinVal_le_one _)
    witLUT isNegacyclicLUT_witLUT 6 (2 : ZMod 3) (by decide) (by decide)
    (fun δ hδ => witLUT_flat δ (hδ.trans_lt (by norm_num)))
    (by norm_num [approxSignedPBSNoiseBound])

end Cslib.Crypto.RLWE.TFHE
