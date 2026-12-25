/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Probability.SubGaussian
import Mathlib.Tactic.Linarith

/-!
# Sub-Gaussian Tails for TFHE Blind Rotation, Key Switching, and PBS Decoding

`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.TFHEVariance` bounds the variance of the
blind-rotation noise of TFHE programmable bootstrapping (background:
[ChillottiGamaGeorgievaIzabachene2016]) by the budget `V = blindRotateVarianceBound n d b_g ℓ σ`
and derives Chebyshev tails of order `V / t²`. When the coefficient errors are drawn independently
from finite laws that are sub-Gaussian with variance proxy `σ ^ 2` (Mathlib's
`ProbabilityTheory.HasSubgaussianMGF`), this file shows that the same budget is a sub-Gaussian
variance proxy of the noise, which gives the exponential tails `2 * exp (-t² / (2 * V))`
(background: [Vershynin2018]). Bounded errors, for example ternary ones, satisfy the hypothesis by
Hoeffding's lemma `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`
(background: [Hoeffding1963]), and their proxy can be smaller than the squared half-range that the
lemma gives.

The key step is adaptive additivity along `Fin.snoc`
(`Cslib.Probability.PMF.hasSubgaussianMGF_pi_snoc`): the input of the last CMux step's external
product (background: [GentrySahaiWaters2013]) depends on the earlier bootstrapping-key errors, but
for every fixed prefix the last step's noise is a signed sum of `2 * ℓ * d` independent errors
with gadget weights in `[0, 2 ^ b - 1]`. Induction along `blindRotateNoiseOfSample_snoc` then
gives the additive proxy, which feeds `succProbability_pbsDecodeErrorGame_le_of_brTail`.

## Scope

* Probabilistic bounds for the deterministic `TFHE.blindRotate`, `TFHE.lweKSNoise`, and
  `TFHE.pbsDecodeErrorGame`, under independent finite-support coefficient error laws with
  `HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2)`; this implies mean `0` and variance at most
  `σ ^ 2`, the hypotheses of `TFHEVariance`. Gadget digits are the unsigned base-`2 ^ b` digits of
  `RLWE.TFHE` (`polyDecomp`, `Radix.digit`).
* In `succProbability_pbsDecodeErrorGame_le_of_subgaussian`, input-error, modulus-switching, and
  key-switching-key failures enter through `δ_in`, the deterministic hypothesis `htol`, and
  `δ_ksk`, since the game samples key-switching errors from an arbitrary law on `ℤ`;
  `lweKSNoise_subgaussian_tail_le` bounds the key-switching noise separately.
* **Zero-proxy convention.** Tail bounds take `0 ≤ t` and no positivity hypothesis on the proxy.
  When the proxy is `0`, Lean's division gives `-t ^ 2 / 0 = 0`, so the stated bound is the trivial
  `2 * exp 0 = 2`. A sharp zero tail at proxy `0` and `t > 0` follows instead from
  `ProbabilityTheory.HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero`.
* No computational hardness assumptions, concrete parameter sets, or runtime certificates are
  involved. No theorem of a cited paper is claimed.

## Main results

* `Cslib.Crypto.RLWE.TFHE.hasSubgaussianMGF_rgswExtNoise`: the external-product noise has variance
  proxy `rgswExtVarianceBound d b ℓ σ`.
* `Cslib.Crypto.RLWE.TFHE.hasSubgaussianMGF_blindRotateNoise`,
  `Cslib.Crypto.RLWE.TFHE.blindRotateNoise_subgaussian_coeff_le`,
  `Cslib.Crypto.RLWE.TFHE.blindRotateNoise_subgaussian_linf_le`: the adaptive blind-rotation noise
  has variance proxy `blindRotateVarianceBound n d b_g ℓ σ`, with its exponential tails.
* `Cslib.Crypto.RLWE.TFHE.hasSubgaussianMGF_lweKSNoise`,
  `Cslib.Crypto.RLWE.TFHE.lweKSNoise_subgaussian_tail_le`: key-switching proxy and tail.
* `Cslib.Crypto.RLWE.TFHE.bkErrLawOfCoeff_tail_subgaussian_le`,
  `Cslib.Crypto.RLWE.TFHE.kskErrLaw_tail_subgaussian_le`: exponential `ℓ_∞` tail bounds for
  `bkErrLawOfCoeff` and independent key-switching error laws under sub-Gaussian coordinate errors.
* `Cslib.Crypto.RLWE.TFHE.succProbability_pbsDecodeErrorGame_le_of_subgaussian`: exponential
  bound on the PBS decoding-error probability.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016:
  the TFHE blind rotation and programmable bootstrapping analyzed here.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013: the gadget-decomposed GSW external product.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 1963: sub-Gaussian bounds for bounded errors.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge University Press 2018: sub-Gaussian proxies of weighted sums
  and their tails.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open MeasureTheory ProbabilityTheory
open Cslib.Negacyclic Cslib.Crypto.RLWE.CKKSAndTFHE
open scoped NNReal

/-! ### External product and blind rotation -/

/-- Monomial rotation preserves sub-Gaussian coefficients: coefficient `i` of
`negacyclicMonomial e * X` is `± (X.coeffs (rotIdx e i))`, so it has the same proxy. -/
private theorem hasSubgaussianMGF_negacyclicMonomial_mul {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {d : ℕ} {X : β → Negacyclic ℤ d} {c : ℝ≥0} (e : ℕ) (i : Fin d)
    (h : HasSubgaussianMGF (fun x => ((X x).coeffs (rotIdx e i) : ℝ)) c ν) :
    HasSubgaussianMGF (fun x => ((negacyclicMonomial e * X x).coeffs i : ℝ)) c ν := by
  convert h.const_mul (rotSign e i : ℝ) using 1
  · funext x
    rw [coeffs_negacyclicMonomial_mul, Int.cast_mul]
  · ext1
    change (c : ℝ) = (rotSign e i : ℝ) ^ 2 * c
    rw [rotSign_real_sq, one_mul]

/-- **External-product sub-Gaussian proxy**: under independent RGSW error coefficients that are
sub-Gaussian with variance proxy `σ ^ 2`, every coefficient of `rgswExtNoise` is sub-Gaussian
with variance proxy `rgswExtVarianceBound d b ℓ σ` under the product law: it is a signed sum of
`2 * ℓ * d` independent errors with gadget digit weights in `[0, 2 ^ b - 1]`. -/
theorem hasSubgaussianMGF_rgswExtNoise {d q : ℕ} {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (b ℓ : ℕ) (ct : Ciphertext d q) (val : Ω → ℤ)
    (μ : RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ idx).toMeasure)
    (i : Fin d) :
    HasSubgaussianMGF
      (fun ω => ((rgswExtNoise b ℓ ct (rgswErrPoly₀ val ω) (rgswErrPoly₁ val ω)).coeffs i : ℝ))
      (rgswExtVarianceBound d b ℓ σ).toNNReal (Probability.PMF.pi μ).toMeasure := by
  have h := Probability.PMF.hasSubgaussianMGF_pi_sum_mul μ hsub
    (fun idx => (rgswExtCoeff b ℓ ct i idx : ℝ)) (W := ((2 ^ b - 1 : ℕ) : ℝ≥0)) fun idx => by
      rw [NNReal.coe_natCast]
      exact_mod_cast abs_rgswExtCoeff_le b ℓ ct i idx
  have hc : (Fintype.card (RGSWCoeffIdx d ℓ) : ℝ≥0) * ((2 ^ b - 1 : ℕ) : ℝ≥0) ^ 2 * σ ^ 2 =
      (rgswExtVarianceBound d b ℓ σ).toNNReal := by
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (rgswExtVarianceBound_nonneg d b ℓ σ), card_rgswCoeffIdx,
      rgswExtVarianceBound]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
      Nat.cast_ofNat]
  rw [hc] at h
  simpa only [rgswExtNoise_coeffs_eq_sum, Int.cast_sum, Int.cast_mul] using h

/-- **Adaptive blind-rotation sub-Gaussian proxy**: under independent bootstrapping-key error
coefficients that are sub-Gaussian with variance proxy `σ ^ 2`, every coefficient of the
blind-rotation noise of the adaptive `TFHE.blindRotate` is sub-Gaussian with variance proxy
`blindRotateVarianceBound n d b_g ℓ σ`. -/
theorem hasSubgaussianMGF_blindRotateNoise {d q ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (b_g : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ k idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ k idx).toMeasure)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) (i : Fin d) :
    HasSubgaussianMGF
      (fun ω => ((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ))
      (blindRotateVarianceBound n d b_g ℓ σ).toNNReal (bkCoeffProductLaw μ).toMeasure := by
  induction n generalizing i with
  | zero => simp [blindRotateNoiseOfSample, blindRotateVarianceBound]
  | succ k ih =>
    let E (pref : Fin k → RGSWCoeffIdx d ℓ → Ω) : Negacyclic ℤ d :=
      blindRotateNoiseOfSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val
        (Fin.init a) b tv pref
    let diff (pref : Fin k → RGSWCoeffIdx d ℓ → Ω) : Ciphertext d q :=
      let acc := TFHE.blindRotate b_g
        (bkOfCoeffSample b_g S (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) val pref)
        (Fin.init a) b tv
      acc.mulConst (negacyclicMonomial (a (Fin.last k)).val) - acc
    have hX : HasSubgaussianMGF (fun pref => ((if s_in (Fin.last k) then
          negacyclicMonomial (a (Fin.last k)).val * E pref else E pref).coeffs i : ℝ))
        (blindRotateVarianceBound k d b_g ℓ σ).toNNReal
        (bkCoeffProductLaw (Fin.init μ)).toMeasure := by
      have ih' := ih (Fin.init s_in) (Fin.init a₀) (Fin.init a₁) (Fin.init μ)
        (fun r => hsub r.castSucc) (Fin.init a)
      rcases Bool.eq_false_or_eq_true (s_in (Fin.last k)) with hbit | hbit
      · simp only [hbit, ↓reduceIte]
        exact hasSubgaussianMGF_negacyclicMonomial_mul _ i (ih' _)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        exact ih' i
    have hproxy : (blindRotateVarianceBound k d b_g ℓ σ).toNNReal +
        (rgswExtVarianceBound d b_g ℓ σ).toNNReal =
        (blindRotateVarianceBound (k + 1) d b_g ℓ σ).toNNReal := by
      rw [← Real.toNNReal_add (blindRotateVarianceBound_nonneg k d b_g ℓ σ)
        (rgswExtVarianceBound_nonneg d b_g ℓ σ)]
      congr 1
      simp only [blindRotateVarianceBound, Nat.cast_add, Nat.cast_one]
      ring
    rw [← hproxy]
    refine Probability.PMF.hasSubgaussianMGF_pi_snoc (fun r => Probability.PMF.pi (μ r))
      (fun pref last => ?_) hX fun pref =>
        hasSubgaussianMGF_rgswExtNoise b_g ℓ (diff pref) val (μ (Fin.last k)) σ (hsub _) i
    have hsnoc := blindRotateNoiseOfSample_snoc b_g S s_in a₀ a₁ val a b tv pref last
    simp only at hsnoc
    rw [hsnoc, Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]

/-- **Per-coefficient exponential blind-rotation tail**: for `0 ≤ t`,
`Pr[t ≤ |e_br.coeffs i|] ≤ 2 * exp (-t² / (2 * blindRotateVarianceBound n d b_g ℓ σ))`. -/
theorem blindRotateNoise_subgaussian_coeff_le {d q ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (b_g : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ k idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ k idx).toMeasure)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin d) :
    ((bkCoeffProductLaw μ).toOuterMeasure
        {ω | t ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|}).toReal
      ≤ 2 * Real.exp (-t ^ 2 / (2 * blindRotateVarianceBound n d b_g ℓ σ)) := by
  simpa only [Real.coe_toNNReal _ (blindRotateVarianceBound_nonneg n d b_g ℓ σ)] using
    Probability.PMF.toOuterMeasure_abs_ge_toReal_le (bkCoeffProductLaw μ)
      (fun ω => ((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)) _ ht
      (hasSubgaussianMGF_blindRotateNoise b_g S s_in a₀ a₁ val μ σ hsub a b tv i)

/-- **All-coefficient (`ℓ_∞`) exponential blind-rotation tail**: for `0 ≤ t`, a union bound over
`i : Fin d` gives `Pr[∃ i, t ≤ |e_br.coeffs i|] ≤ d * (2 * exp (-t² / (2 * V)))` with
`V = blindRotateVarianceBound n d b_g ℓ σ`. -/
theorem blindRotateNoise_subgaussian_linf_le {d q ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (b_g : ℕ) (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (a₀ a₁ : Fin n → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ k idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ k idx).toMeasure)
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d)
    (t : ℝ) (ht : 0 ≤ t) :
    ((bkCoeffProductLaw μ).toOuterMeasure
        {ω | ∃ i : Fin d,
          t ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|}).toReal ≤
      (d : ℝ) * (2 * Real.exp (-t ^ 2 / (2 * blindRotateVarianceBound n d b_g ℓ σ))) := by
  have hunion := Probability.PMF.toOuterMeasure_toReal_le_card_mul (bkCoeffProductLaw μ)
    (Finset.univ : Finset (Fin d))
    (fun i => {ω | t ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|})
    (E := {ω | ∃ i : Fin d,
      t ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|})
    (fun _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩)
    (fun i _ => blindRotateNoise_subgaussian_coeff_le b_g S s_in a₀ a₁ val μ σ hsub a b tv t ht i)
  simpa only [Finset.card_univ, Fintype.card_fin] using hunion

/-! ### LWE key switching -/

/-- **Key-switching sub-Gaussian proxy**: if the key-switching-key errors `val (ω (j, r))` are
independent and sub-Gaussian with variance proxy `σ ^ 2`, then `TFHE.lweKSNoise b_ks a_in` is
sub-Gaussian with variance proxy `d * ℓ_ks * (2 ^ b_ks - 1) ^ 2 * σ ^ 2` for every input mask
`a_in`: it is a sum of `d * ℓ_ks` independent errors with digit weights in `[0, 2 ^ b_ks - 1]`. -/
theorem hasSubgaussianMGF_lweKSNoise {d q ℓ_ks : ℕ} {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (b_ks : ℕ) (a_in : Fin d → ZMod q) (val : Ω → ℤ)
    (ν : Fin d × Fin ℓ_ks → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ jr, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (ν jr).toMeasure) :
    HasSubgaussianMGF (fun ω => (lweKSNoise b_ks a_in (fun j r => val (ω (j, r))) : ℝ))
      (d * ℓ_ks * ((2 ^ b_ks - 1 : ℕ) : ℝ≥0) ^ 2 * σ ^ 2) (Probability.PMF.pi ν).toMeasure := by
  have h := Probability.PMF.hasSubgaussianMGF_pi_sum_mul ν hsub
    (fun jr => (Radix.digit (2 ^ b_ks) (a_in jr.1).val jr.2.val : ℝ))
    (W := ((2 ^ b_ks - 1 : ℕ) : ℝ≥0)) fun jr => by
      rw [abs_of_nonneg (Nat.cast_nonneg _), NNReal.coe_natCast]
      exact_mod_cast Nat.le_sub_one_of_lt (Radix.digit_lt (Nat.two_pow_pos b_ks) _ _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [lweKSNoise, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Fintype.sum_prod_type]

/-- **Exponential key-switching tail**: for `0 ≤ t` and independent key-switching-key errors that
are sub-Gaussian with variance proxy `σ ^ 2`,
`Pr[t ≤ |lweKSNoise b_ks a_in e_ksk|] ≤ 2 * exp (-t² / (2 * (d * ℓ_ks * (2 ^ b_ks - 1)² * σ²)))`. -/
theorem lweKSNoise_subgaussian_tail_le {d q ℓ_ks : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (b_ks : ℕ) (a_in : Fin d → ZMod q)
    (val : Ω → ℤ) (ν : Fin d × Fin ℓ_ks → PMF Ω) (σ : ℝ≥0)
    (hsub : ∀ jr, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (ν jr).toMeasure)
    (t : ℝ) (ht : 0 ≤ t) :
    ((Probability.PMF.pi ν).toOuterMeasure
        {ω | t ≤ |(lweKSNoise b_ks a_in (fun j r => val (ω (j, r))) : ℝ)|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * (d * ℓ_ks * ((2 ^ b_ks - 1 : ℕ) : ℝ) ^ 2 * σ ^ 2))) := by
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using
    Probability.PMF.toOuterMeasure_abs_ge_toReal_le (Probability.PMF.pi ν)
      (fun ω => (lweKSNoise b_ks a_in (fun j r => val (ω (j, r))) : ℝ)) _ ht
      (hasSubgaussianMGF_lweKSNoise b_ks a_in val ν σ hsub)

/-! ### PBS decoding error -/

/-- Sub-Gaussian `ℓ_∞` union bound for `bkErrLawOfCoeff`: under independent coordinate error laws
that are sub-Gaussian with variance proxy `σ ^ 2`, any coordinate exceeds `B_rgsw` with
probability at most `2 * n * ℓ * d * (2 * exp (-(B_rgsw + 1)² / (2 * σ²)))`. -/
theorem bkErrLawOfCoeff_tail_subgaussian_le {d ℓ n : ℕ} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0) (B_rgsw : ℕ)
    (hsub : ∀ k idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ k idx).toMeasure) :
    (bkErrLawOfCoeff val μ).toOuterMeasure
        {err | ¬ ∀ k j i,
          |(err.1 k j).coeffs i| ≤ B_rgsw ∧ |(err.2 k j).coeffs i| ≤ B_rgsw} ≤
      Real.toNNReal ((2 * n * ℓ * d : ℝ) *
        (2 * Real.exp (-((B_rgsw + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) :=
  bkErrLawOfCoeff_tail_le val μ B_rgsw _ fun k idx => by
    simpa only [NNReal.coe_pow] using
      Probability.PMF.toOuterMeasure_abs_ge_toReal_le (μ k idx) (fun x => (val x : ℝ)) (σ ^ 2)
        (Nat.cast_nonneg (B_rgsw + 1)) (hsub k idx)

/-- Sub-Gaussian `ℓ_∞` union bound for an independent coordinate-product key-switching error law
on `Fin d × Fin ℓ_ks`: any coordinate exceeds `B_lweks` with probability at most
`d * ℓ_ks * (2 * exp (-(B_lweks + 1)² / (2 * σ²)))`. -/
theorem kskErrLaw_tail_subgaussian_le {d ℓ_ks : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (val : Ω → ℤ) (μ : Fin d × Fin ℓ_ks → PMF Ω) (σ : ℝ≥0) (B_lweks : ℕ)
    (hsub : ∀ jr, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ jr).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω j r => val (ω (j, r))).toOuterMeasure
        {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤
      Real.toNNReal ((d * ℓ_ks : ℝ) *
        (2 * Real.exp (-((B_lweks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  refine (Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B_lweks hsub _ _
    fun ω hω hall => absurd (fun j r => hall (j, r)) hω).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]

/-- **Exponential PBS decoding-error bound**: under independent bootstrapping-key error
coefficients that are sub-Gaussian with variance proxy `σ ^ 2`, and the decoding margin
`2 * p * (B_br + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks) + 2 * (p - 1) * (q % p) < q`, the PBS
decoding-error probability (success probability of `TFHE.pbsDecodeErrorGame`) is at most
`δ_in + 2 * exp (-(B_br + 1)² / (2 * blindRotateVarianceBound n d b_g ℓ σ)) + δ_ksk`. -/
theorem succProbability_pbsDecodeErrorGame_le_of_subgaussian {d q ℓ ℓ_ks n p : ℕ}
    [NeZero d] [NeZero q] [NeZero p] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (b_g b_ks B_in B_br B_lweks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic (ZMod q) d))
    (inErrLaw : PMF ℤ) (val : Ω → ℤ) (μ : Fin n → RGSWCoeffIdx d ℓ → PMF Ω) (σ : ℝ≥0)
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hsub : ∀ k idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ k idx).toMeasure)
    (hq_bg : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f) (m : ZMod (2 * d))
    (outMsg : ZMod p) (hfout : f m = (↑(↑outMsg.val * ↑(q / p) : ℤ) : ZMod q))
    (hmargin : 2 * p * (B_br + d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks) + 2 * (p - 1) * (q % p) < q)
    (htol : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 2 * ↑d / ↑q * ↑B_in + ↑m.val * ↑(q % (2 * d)) / ↑q + (1 + ↑n) / 2 →
      f (m + ↑δ) = f m)
    (δ_in δ_ksk : ℝ≥0)
    (hin : inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hksk : kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_lweks : ℤ)} ≤ δ_ksk) :
    (pbsDecodeErrorGame b_g b_ks sInLaw sRLWELaw inErrLaw (bkErrLawOfCoeff val μ) kskErrLaw f m
        outMsg).succProbability ≤
      δ_in + Real.toNNReal (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 /
        (2 * blindRotateVarianceBound n d b_g ℓ σ))) + δ_ksk :=
  succProbability_pbsDecodeErrorGame_le_of_brTail b_g b_ks B_in B_br B_lweks sInLaw sRLWELaw
    inErrLaw val μ kskErrLaw hq_bg hq_ks f hf m outMsg hfout hmargin htol δ_in _ δ_ksk hin
    (fun S s_in a_bk₀ a_bk₁ a b => by
      rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (blindRotateNoise_subgaussian_coeff_le b_g S s_in a_bk₀
        a_bk₁ val μ σ hsub a b (testPoly f) _ (Nat.cast_nonneg _) 0))
    hksk

/-- A fair `±1` coin is sub-Gaussian with variance proxy `1 ^ 2`, so the hypotheses are
satisfiable; with `d = 2`, `b = ℓ = 1`, `σ = 1` the external-product budget is `4`, and its tail
bound at `t = 4` is below `1`. -/
private example :
    HasSubgaussianMGF (fun x : Bool => ((if x then 1 else -1 : ℤ) : ℝ)) (1 ^ 2)
        (Probability.PMF.uniformOfFintype Bool).toMeasure ∧
      rgswExtVarianceBound 2 1 1 (1 : ℝ≥0) = 4 ∧ 2 * Real.exp (-(4 : ℝ) ^ 2 / (2 * 4)) < 1 := by
  refine ⟨Probability.PMF.hasSubgaussianMGF_fairBoolCoin, by norm_num [rgswExtVarianceBound], ?_⟩
  · have h3 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    rw [show -(4 : ℝ) ^ 2 / (2 * 4) = -2 by norm_num, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos 2)]
    linarith

/-- Zero-step boundary: the budget is `0`, and the noise vanishes, so every positive-threshold
tail has probability exactly `0` (sharper than the generic zero-proxy bound `2`). -/
private example {d q ℓ : ℕ} {Ω : Type*} [Fintype Ω] (b_g : ℕ) (S : Negacyclic (ZMod q) d)
    (s_in : Fin 0 → Bool) (a₀ a₁ : Fin 0 → Fin ℓ → Negacyclic (ZMod q) d) (val : Ω → ℤ)
    (μ : Fin 0 → RGSWCoeffIdx d ℓ → PMF Ω) (a : Fin 0 → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) (σ : ℝ) {t : ℝ} (ht : 0 < t) (i : Fin d) :
    blindRotateVarianceBound 0 d b_g ℓ σ = 0 ∧
      (bkCoeffProductLaw μ).toOuterMeasure
        {ω | t ≤ |((blindRotateNoiseOfSample b_g S s_in a₀ a₁ val a b tv ω).coeffs i : ℝ)|} =
        0 := by
  refine ⟨by simp [blindRotateVarianceBound], measure_mono_null (fun ω hω => ?_)
    (measure_empty (μ := (bkCoeffProductLaw μ).toOuterMeasure))⟩
  exact (not_le.2 ht (by simpa [blindRotateNoiseOfSample] using hω)).elim

end Cslib.Crypto.RLWE.TFHE
