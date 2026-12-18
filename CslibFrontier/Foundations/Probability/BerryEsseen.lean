/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# The 1D Berry–Esseen inequality for independent random variables

This module proves the one-dimensional Berry–Esseen inequality [Berry1941, Stein1972, Ross2011] for
a finite collection of mutually independent, mean-zero real random variables `X : ι → Ω → ℝ` with
finite third absolute moments (`MemLp (X i) 3 P`).

* In the normalized case `∑ i, E[X i ^ 2] = 1` (`berryEsseen_sum`), for every `z : ℝ`,
  `|P(∑ i, X i ≤ z) - Φ(z)| ≤ 30 * ∑ i, E[|X i| ^ 3]`, where `Φ = cdf (gaussianReal 0 1)`.
* For arbitrary positive total variance `V = ∑ i, E[X i ^ 2] > 0` (`berryEsseen_sum_of_pos`),
  `|P(∑ i, X i ≤ z * √V) - Φ(z)| ≤ 30 * (∑ i, E[|X i| ^ 3]) / V ^ (3 / 2)`.

This improves the `O(γ^(1/4))` rate in `CslibFrontier.Foundations.Probability.InvarianceSums`
(`ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_le`) to the linear Lyapunov rate `O(γ)` for
general distributions, and extends the finite-Rademacher bound
`Cslib.BitString.rademacher_berryEsseen` in
`CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen` to arbitrary `L³` summands on
any probability space. The explicit constant `30` is non-optimal. In [Berry1941] (§1, Theorem 1,
printed p. 124; notation in eqs. (1), (3), (5)–(10), pp. 122–123), the error is bounded by
`1.88 * Λ / σ` where `Λ = max_k μ_3(X_k) / μ_2(X_k)` and `σ = (∑ μ_2(X_k))^(1/2)`, while Theorem 5
(p. 136) gives `3.6 * η^(1/(m+1))` for `η = (1/σ^m) ∑ μ_m(X_k)` (`m > 2`). Because
`(∑ μ_3(X_k)) / σ^3 ≤ Λ / σ` (with equality for identically distributed summands), the summed
Lyapunov-ratio bound proved here implies the `Λ / σ` rate for non-identically distributed summands
while replacing `1.88` with `30`.

## Proof outline

The proof uses Stein's method [Stein1972, Ross2011] without truncating the summands `X i`:

1. For `z ≥ 0`, define the continuous Stein solution
   `f_z(u) = Φ(min u z) (1 - Φ(max u z)) / φ(u)` of `f_z'(u) - u f_z(u) = 1_{u ≤ z} - Φ(z)`
   ([Stein1972], §2, Lemma 2.1, eqs. (2.8)–(2.9), (2.12), pp. 585–586; explicit form eq. (2.63) and
   Lemma 2.5, eqs. (2.64)–(2.68), pp. 594–595; [Ross2011], §2, Lemma 2.2–Corollary 2.3, pp. 6–7).
   Mills's-ratio bounds give `0 ≤ f_z(u) ≤ 2`, `|u f_z(u)| ≤ 1`, `|f_z'(u)| ≤ 2`, and the
   increment bound `|(w + t) f_z(w + t) - w f_z(w)| ≤ |t| (7 + 2 |w|)` (cf. [Ross2011], §3.6,
   Theorem 3.24 and Lemma 3.25, p. 33).
2. For each leave-one-out sum `W_i = ∑ j ≠ i, X j`, establish an interval anti-concentration bound
   `P(a ≤ W_i ≤ b) ≤ (b - a) + 15 γ` (when `γ ≤ 1 / 30`) by testing a clipped linear ramp against
   `W_i` (cf. the bounded-pair concentration lemma in [Ross2011], §3.6.2, Lemma 3.29, p. 36) and
   controlling the truncated quadratic variation `∑_{j ≠ i} X_j^2 1_{|X_j| ≤ 5 γ}` via its mean
   and variance.
3. Combine the leave-one-out identity `E[X_i f_z(W)] = E[X_i (f_z(W) - f_z(W_i))]` (cf. [Ross2011],
   §3.1, Lemma 3.3, eq. (3.4), p. 11) with the scaled fundamental theorem of calculus
   `x (f_z(w + x) - f_z(w)) = x^2 ∫_{Ioc 0 1} f_z'(w + s x) ds`, Fubini's theorem on the product
   law of `(X_i, W_i)`, and Lyapunov's inequality `E[X_i^2] E|X_i| ≤ E|X_i|³`.
4. Extend `z ≥ 0` to `z < 0` by applying the bound to `-X` at `-z - (k + 1)⁻¹` and letting `k → ∞`,
   and deduce the general-variance corollary by rescaling `X i` by `(√V)⁻¹`.

## Main results

* `Cslib.ForMathlib.Probability.berryEsseen_sum`: normalized 1D Berry–Esseen inequality with
  explicit constant `30`.
* `Cslib.ForMathlib.Probability.berryEsseen_sum_of_pos`: general-variance (`V > 0`) 1D
  Berry–Esseen inequality with explicit constant `30`.

## References

* [Berry1941] A. C. Berry, *The Accuracy of the Gaussian Approximation to the Sum of Independent
  Variates*, Trans. Amer. Math. Soc. 49(1), 122–136, 1941 (§1, Theorem 1, p. 124; notation in
  eqs. (1)–(10), pp. 122–123; reduction to unit variance in eqs. (13)–(15), p. 125; Theorem 5,
  p. 136).
* [Ross2011] N. Ross, *Fundamentals of Stein's Method*, Probab. Surv. 8, 210–293, 2011
  (arXiv:1109.1880v1: §1, Theorem 1.1, p. 2; §2, Lemma 2.2–Corollary 2.3, pp. 6–7; §3.1, Lemma 3.3,
  eq. (3.4), p. 11; §3.6, Theorem 3.24–Corollary 3.26, p. 33; §3.6.2, pp. 35–36).
* [Stein1972] C. Stein, *A Bound for the Error in the Normal Approximation to the Distribution of
  a Sum of Dependent Random Variables*, Proc. Sixth Berkeley Symp. Math. Statist. Probab., Vol. 2,
  583–602, 1972 (§2, Lemma 2.1, eqs. (2.8)–(2.13), pp. 585–586; eq. (2.63) and Lemma 2.5,
  eqs. (2.64)–(2.68), pp. 594–595).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Cslib.ForMathlib.Probability

/-! ### Standard Gaussian Mills's ratio and Stein solution -/

/-- Standard Gaussian Mills's ratio `R(t) = (1 - Φ(t)) / φ(t)`. -/
private noncomputable def millsRatio (t : ℝ) : ℝ :=
  (1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t

private theorem hasDerivAt_stdPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  simpa only [sub_zero, NNReal.coe_one, div_one] using hasDerivAt_gaussianPDFReal 0 1 x

private theorem stdPDF_neg (t : ℝ) : gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := by
  simp only [gaussianPDFReal_def, sub_zero, neg_sq]

/-- For every `t : ℝ`, `t * R(t) ≤ 1`, from `0 ≤ E[(Z - t)₊] = φ(t) - t (1 - Φ(t))`. -/
private theorem mul_millsRatio_le_one (t : ℝ) : t * millsRatio t ≤ 1 := by
  have hnn : 0 ≤ ∫ z, max (z - t) 0 ∂gaussianReal 0 1 := integral_nonneg fun z => le_max_right _ _
  rw [integral_max_sub_gaussianReal, ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real] at hnn
  rw [millsRatio, mul_div_assoc', div_le_one (gaussianPDFReal_pos 0 1 t one_ne_zero)]
  linarith

/-- For `t ≥ 0`, Mills's ratio satisfies `R(t) ≤ 2`. -/
private theorem millsRatio_le_two {t : ℝ} (ht : 0 ≤ t) : millsRatio t ≤ 2 := by
  rcases le_or_gt (1 / 2 : ℝ) t with h | h
  · rcases le_or_gt (millsRatio t) 0 with hR | hR
    · linarith
    · nlinarith [mul_millsRatio_le_one t]
  rw [millsRatio, div_le_iff₀ (gaussianPDFReal_pos 0 1 t one_ne_zero), gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hcdf : (2 : ℝ)⁻¹ ≤ cdf (gaussianReal 0 1) t := by
    simpa only [cdf_gaussianReal_zero_zero one_ne_zero] using monotone_cdf (gaussianReal 0 1) ht
  have hexp : (7 / 8 : ℝ) ≤ exp (-t ^ 2 / 2) := by
    nlinarith [add_one_le_exp (-t ^ 2 / 2)]
  have hsq : √(2 * π) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith [Real.pi_lt_four])
  have hφ : (7 / 24 : ℝ) ≤ (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
    linarith
  linarith

private theorem tendsto_add_inv_mul_stdPDF :
    Tendsto (fun x : ℝ => (x + 1 / x) * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ => 8 * exp (-(1 / 4 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num))).const_mul 8
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1 : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <|
      (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith [Real.pi_gt_three])
    have h2 : x + 1 / x ≤ 8 * exp (x ^ 2 / 4) := by
      have hdiv : 1 / x ≤ 1 := (div_le_one (by linarith)).2 hx
      nlinarith [Real.add_one_le_exp (x ^ 2 / 4), sq_nonneg (x - 1)]
    have h3 : exp (x ^ 2 / 4) * exp (-x ^ 2 / 2) = exp (-(1 / 4 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h4 : (x + 1 / x) * exp (-x ^ 2 / 2) ≤ 8 * exp (-(1 / 4 : ℝ) * x ^ 2) := by
      rw [← h3, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    nlinarith [mul_nonneg (show 0 ≤ x + 1 / x by positivity) (exp_pos (-x ^ 2 / 2)).le]

/-- For `t ≥ 0`, `0 ≤ (1 + t ^ 2) * R(t) - t ≤ 4`. -/
private theorem millsRatio_aux_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 + t ^ 2) * millsRatio t - t ∧ (1 + t ^ 2) * millsRatio t - t ≤ 4 := by
  constructor
  · let h : ℝ → ℝ := fun x =>
      (1 + x ^ 2) * (1 - cdf (gaussianReal 0 1) x) - x * gaussianPDFReal 0 1 x
    have hderiv (x : ℝ) :
        HasDerivAt h (2 * (x * (1 - cdf (gaussianReal 0 1) x) - gaussianPDFReal 0 1 x)) x := by
      have hp : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * x) x :=
        ((hasDerivAt_pow 2 x).const_add (1 : ℝ)).congr_deriv (by norm_num)
      refine ((hp.mul ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub 1)).sub
        ((hasDerivAt_id' x).mul (hasDerivAt_stdPDF x))).congr_deriv ?_
      ring
    have hle_φ (x : ℝ) : x * (1 - cdf (gaussianReal 0 1) x) ≤ gaussianPDFReal 0 1 x := by
      have := mul_millsRatio_le_one x
      rwa [millsRatio, mul_div_assoc', div_le_one (gaussianPDFReal_pos 0 1 x one_ne_zero)] at this
    have hanti : Antitone h :=
      antitone_of_deriv_nonpos (fun x => (hderiv x).differentiableAt) fun x => by
        rw [(hderiv x).deriv]
        linarith [hle_φ x]
    have hlim : Tendsto h atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_add_inv_mul_stdPDF
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have hx0 : 0 < x := by linarith
      have hφ0 : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
      have hbd : (1 + x ^ 2) * (1 - cdf (gaussianReal 0 1) x) ≤
          (x + 1 / x) * gaussianPDFReal 0 1 x := by
        rw [show (1 + x ^ 2) * (1 - cdf (gaussianReal 0 1) x) =
            (x + 1 / x) * (x * (1 - cdf (gaussianReal 0 1) x)) by
          field_simp [hx0.ne']
          ring]
        exact mul_le_mul_of_nonneg_left (hle_φ x) (by positivity)
      have hterm0 : 0 ≤ (1 + x ^ 2) * (1 - cdf (gaussianReal 0 1) x) :=
        mul_nonneg (by positivity) (sub_nonneg.2 (cdf_le_one _ _))
      dsimp only [h]
      constructor
      · nlinarith [show (0 : ℝ) ≤ 1 / x by positivity]
      · nlinarith
    have h0 : 0 ≤ h t := le_of_tendsto hlim ((eventually_ge_atTop t).mono fun _ hs => hanti hs)
    have hφ : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
    rw [millsRatio, ← mul_div_assoc, sub_nonneg, le_div_iff₀ hφ]
    dsimp only [h] at h0
    linarith
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hinv : millsRatio t ≤ t⁻¹ := by
        rw [← one_div, le_div_iff₀' (by linarith)]
        exact mul_millsRatio_le_one t
      have h1 : (1 + t ^ 2) * millsRatio t ≤ (1 + t ^ 2) * t⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      have h2 : (1 + t ^ 2) * t⁻¹ - t = t⁻¹ := by
        field_simp [(by linarith : t ≠ 0)]
        ring
      linarith [inv_le_one_of_one_le₀ ht1]
    · nlinarith [millsRatio_le_two ht]

/-- Continuous Stein solution `f_z(u) = Φ(min u z) (1 - Φ(max u z)) / φ(u)` for `1_{u ≤ z}`. -/
private noncomputable def steinSol (z u : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (min u z) * (1 - cdf (gaussianReal 0 1) (max u z)) /
    gaussianPDFReal 0 1 u

/-- Right-hand side `f_z'(u) = u f_z(u) + 1_{u ≤ z} - Φ(z)` of the Stein equation. -/
private noncomputable def steinDeriv (z u : ℝ) : ℝ :=
  u * steinSol z u + (if u ≤ z then 1 else 0) - cdf (gaussianReal 0 1) z

private theorem continuous_steinSol (z : ℝ) : Continuous (steinSol z) :=
  (((continuous_cdf_gaussianReal 0 one_ne_zero).comp (continuous_id.min continuous_const)).mul
    (continuous_const.sub ((continuous_cdf_gaussianReal 0 one_ne_zero).comp
      (continuous_id.max continuous_const)))).div
    (continuous_gaussianPDFReal 0 1) fun u => (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'

private theorem measurable_steinDeriv (z : ℝ) : Measurable (steinDeriv z) :=
  ((measurable_id.mul (continuous_steinSol z).measurable).add
    (measurable_const.ite measurableSet_Iic measurable_const)).sub measurable_const

/-- Pointwise bounds on `f_z`, `u f_z(u)`, and `f_z'(u)` for `z ≥ 0`. -/
private theorem steinSol_bounds {z : ℝ} (hz : 0 ≤ z) (u : ℝ) :
    0 ≤ steinSol z u ∧ steinSol z u ≤ 2 ∧ |u * steinSol z u| ≤ 1 ∧ |steinDeriv z u| ≤ 2 := by
  have hΦ0 (x : ℝ) : 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _ _
  have hΦ1 (x : ℝ) : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
  have hφ : 0 < gaussianPDFReal 0 1 u := gaussianPDFReal_pos 0 1 u one_ne_zero
  have hnn : 0 ≤ steinSol z u :=
    div_nonneg (mul_nonneg (hΦ0 _) (sub_nonneg.2 (hΦ1 _))) hφ.le
  have hcore : steinSol z u ≤ 2 ∧ |u * steinSol z u| ≤ 1 := by
    rcases le_total u 0 with hu | hu
    · have huz : u ≤ z := hu.trans hz
      have hsol : steinSol z u = (1 - cdf (gaussianReal 0 1) z) * millsRatio (-u) := by
        rw [steinSol, min_eq_left huz, max_eq_right huz, mul_comm, mul_div_assoc, millsRatio,
          show u = -(-u) by ring, cdf_gaussianReal_neg one_ne_zero (-u), stdPDF_neg (-u), neg_neg]
      have hR0 : 0 ≤ millsRatio (-u) :=
        div_nonneg (sub_nonneg.2 (hΦ1 _)) (gaussianPDFReal_nonneg _ _ _)
      have hR2 : millsRatio (-u) ≤ 2 := millsRatio_le_two (by linarith)
      have huR : (-u) * millsRatio (-u) ≤ 1 := mul_millsRatio_le_one (-u)
      refine ⟨?_, ?_⟩
      · rw [hsol]
        nlinarith [hΦ0 z, hΦ1 z]
      rw [abs_mul, abs_of_nonpos hu, abs_of_nonneg hnn, hsol]
      nlinarith [hΦ0 z, hΦ1 z, mul_nonneg (show 0 ≤ -u by linarith) hR0]
    · have hleR : steinSol z u ≤ millsRatio u := by
        rw [steinSol, millsRatio]
        refine div_le_div_of_nonneg_right ?_ hφ.le
        have htail : 1 - cdf (gaussianReal 0 1) (max u z) ≤ 1 - cdf (gaussianReal 0 1) u :=
          sub_le_sub_left (monotone_cdf _ (le_max_left u z)) 1
        nlinarith [hΦ0 (min u z), hΦ1 (min u z), hΦ1 (max u z)]
      refine ⟨hleR.trans (millsRatio_le_two hu), ?_⟩
      rw [abs_mul, abs_of_nonneg hu, abs_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_left hleR hu).trans (mul_millsRatio_le_one u)
  refine ⟨hnn, hcore.1, hcore.2, ?_⟩
  rw [steinDeriv, add_sub_assoc]
  have hind : |(if u ≤ z then (1 : ℝ) else 0) - cdf (gaussianReal 0 1) z| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hΦ0 z, hΦ1 z]
  exact (abs_add_le _ _).trans (by linarith [hcore.2])

private theorem hasDerivAt_steinLeft (z u : ℝ) :
    HasDerivAt
      (fun t => cdf (gaussianReal 0 1) t * (1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 t)
      (u * (cdf (gaussianReal 0 1) u * (1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 u) +
        1 - cdf (gaussianReal 0 1) z) u := by
  have hφ : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  refine (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).mul_const _).div
    (hasDerivAt_stdPDF u) hφ).congr_deriv ?_
  field_simp [hφ]
  ring

private theorem hasDerivAt_steinRight (z u : ℝ) :
    HasDerivAt
      (fun t => cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t)
      (u * (cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) u) / gaussianPDFReal 0 1 u) -
        cdf (gaussianReal 0 1) z) u := by
  have hφ : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  refine ((((hasDerivAt_cdf_gaussianReal 0 one_ne_zero u).const_sub 1).const_mul _).div
    (hasDerivAt_stdPDF u) hφ).congr_deriv ?_
  field_simp [hφ]
  ring

private theorem integral_steinDeriv_of_le (z : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (steinDeriv z) volume a b ∧
      ∫ u in a..b, steinDeriv z u = steinSol z b - steinSol z a := by
  have hbranch (F F' : ℝ → ℝ) {x y : ℝ} (hF : Continuous F') (hd : ∀ u, HasDerivAt F (F' u) u)
      (heq : EqOn (steinDeriv z) F' (uIoc x y)) (hx : steinSol z x = F x)
      (hy : steinSol z y = F y) :
      IntervalIntegrable (steinDeriv z) volume x y ∧
        ∫ u in x..y, steinDeriv z u = steinSol z y - steinSol z x := by
    refine ⟨(hF.intervalIntegrable x y).congr fun _ hu => (heq hu).symm, ?_⟩
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun _ hu => heq hu),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hF.intervalIntegrable x y),
      hx, hy]
  have hφc := continuous_gaussianPDFReal 0 1
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  have hφne (u : ℝ) : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  have hleft {x y : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :=
    hbranch _ _
      (((continuous_id.mul ((hΦc.mul continuous_const).div hφc hφne)).add continuous_const).sub
        continuous_const)
      (hasDerivAt_steinLeft z) (x := x) (y := y)
      (fun u hu => by
        rw [uIoc_of_le hxy] at hu
        have huz : u ≤ z := hu.2.trans hyz
        simp only [steinDeriv, steinSol, min_eq_left huz, max_eq_right huz, huz, ↓reduceIte]
        rfl)
      (by simp only [steinSol, min_eq_left (hxy.trans hyz), max_eq_right (hxy.trans hyz)])
      (by simp only [steinSol, min_eq_left hyz, max_eq_right hyz])
  have hright {x y : ℝ} (hxy : x ≤ y) (hzx : z ≤ x) :=
    hbranch _ _
      ((continuous_id.mul ((continuous_const.mul (continuous_const.sub hΦc)).div hφc hφne)).sub
        continuous_const)
      (hasDerivAt_steinRight z) (x := x) (y := y)
      (fun u hu => by
        rw [uIoc_of_le hxy] at hu
        have hzu : z ≤ u := hzx.trans hu.1.le
        have hlt : ¬ u ≤ z := not_le.2 (hzx.trans_lt hu.1)
        simp only [steinDeriv, steinSol, min_eq_right hzu, max_eq_left hzu, hlt, ↓reduceIte,
          add_zero]
        rfl)
      (by simp only [steinSol, min_eq_right hzx, max_eq_left hzx])
      (by simp only [steinSol, min_eq_right (hzx.trans hxy), max_eq_left (hzx.trans hxy)])
  rcases le_total b z with hbz | hzb
  · exact hleft hab hbz
  rcases le_total z a with hza | haz
  · exact hright hab hza
  have h1 := hleft haz le_rfl
  have h2 := hright hzb le_rfl
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2]
  ring

/-- Scaled FTC for the Stein solution: holds for every sign of `x`, including `x = 0`. -/
private theorem mul_steinSol_sub_eq_integral (z w x : ℝ) :
    x * (steinSol z (w + x) - steinSol z w) =
      x ^ 2 * ∫ s in Ioc (0 : ℝ) 1, steinDeriv z (w + s * x) := by
  have hint (a b : ℝ) : ∫ u in a..b, steinDeriv z u = steinSol z b - steinSol z a := by
    rcases le_total a b with hab | hba
    · exact (integral_steinDeriv_of_le z hab).2
    · rw [intervalIntegral.integral_symm, (integral_steinDeriv_of_le z hba).2]
      ring
  rw [← intervalIntegral.integral_of_le zero_le_one, sq, mul_assoc,
    show x * ∫ s in (0 : ℝ)..1, steinDeriv z (w + s * x) =
      ∫ u in (0 * x)..(1 * x), steinDeriv z (w + u) from by
      simpa only [smul_eq_mul] using
        intervalIntegral.smul_integral_comp_mul_right (fun u => steinDeriv z (w + u)) x (a := 0)
          (b := 1),
    zero_mul, one_mul, intervalIntegral.integral_comp_add_left (steinDeriv z) w, add_zero, hint]

private theorem steinGLeftDeriv_bound {z u : ℝ} (huz : u ≤ z) :
    0 ≤ (1 - cdf (gaussianReal 0 1) z) *
        (u + (1 + u ^ 2) * cdf (gaussianReal 0 1) u / gaussianPDFReal 0 1 u) ∧
      (1 - cdf (gaussianReal 0 1) z) *
        (u + (1 + u ^ 2) * cdf (gaussianReal 0 1) u / gaussianPDFReal 0 1 u) ≤ 5 + 2 * |u| := by
  have hΦz0 : 0 ≤ 1 - cdf (gaussianReal 0 1) z := sub_nonneg.2 (cdf_le_one _ _)
  have hΦz1 : 1 - cdf (gaussianReal 0 1) z ≤ 1 := by linarith [cdf_nonneg (gaussianReal 0 1) z]
  rcases lt_or_ge u 0 with hu0 | hu0
  · have hΦu : cdf (gaussianReal 0 1) u = 1 - cdf (gaussianReal 0 1) (-u) := by
      simpa only [neg_neg] using cdf_gaussianReal_neg one_ne_zero (-u)
    have hmb := millsRatio_aux_bounds (show 0 ≤ -u by linarith)
    rw [show u + (1 + u ^ 2) * cdf (gaussianReal 0 1) u / gaussianPDFReal 0 1 u =
        (1 + (-u) ^ 2) * millsRatio (-u) - (-u) by
      rw [hΦu, ← stdPDF_neg u, millsRatio]
      ring]
    exact ⟨mul_nonneg hΦz0 hmb.1, by nlinarith [abs_nonneg u]⟩
  · have hφ : 0 < gaussianPDFReal 0 1 u := gaussianPDFReal_pos 0 1 u one_ne_zero
    have hmb := millsRatio_aux_bounds hu0
    have htail : 1 - cdf (gaussianReal 0 1) z ≤ 1 - cdf (gaussianReal 0 1) u :=
      sub_le_sub_left (monotone_cdf _ huz) 1
    refine ⟨mul_nonneg hΦz0 (add_nonneg hu0 (div_nonneg
      (mul_nonneg (by positivity) (cdf_nonneg _ _)) hφ.le)), ?_⟩
    have ht2 : (1 - cdf (gaussianReal 0 1) z) *
        ((1 + u ^ 2) * cdf (gaussianReal 0 1) u / gaussianPDFReal 0 1 u) ≤
        (1 + u ^ 2) * millsRatio u := by
      rw [millsRatio, show (1 - cdf (gaussianReal 0 1) z) *
          ((1 + u ^ 2) * cdf (gaussianReal 0 1) u / gaussianPDFReal 0 1 u) =
          (1 + u ^ 2) * (cdf (gaussianReal 0 1) u *
            ((1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 u)) by ring]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (div_nonneg hΦz0 hφ.le) (cdf_le_one _ _)).trans
          (div_le_div_of_nonneg_right htail hφ.le)) (by positivity)
    rw [abs_of_nonneg hu0, mul_add]
    nlinarith

/-- Increment bound on `u ↦ u * f_z(u)` over `[a, b]` lying on one side of `z`. -/
private theorem abs_mul_steinSol_sub_branch {z : ℝ} (hz : 0 ≤ z) {a b : ℝ} (hab : a ≤ b)
    (hside : b ≤ z ∨ z ≤ a) :
    |b * steinSol z b - a * steinSol z a| ≤ (b - a) * (5 + 2 * max |a| |b|) := by
  have hmvt (F F' : ℝ → ℝ) (hF : Continuous F) (hd : ∀ u, HasDerivAt F (F' u) u)
      (hbd : ∀ u ∈ Ioo a b, 0 ≤ F' u ∧ F' u ≤ 5 + 2 * |u|) :
      |F b - F a| ≤ (b - a) * (5 + 2 * max |a| |b|) := by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope F F' hlt hF.continuousOn fun u _ => hd u
    have hcb := hbd c hcI
    have hcabs : |c| ≤ max |a| |b| :=
      abs_le.2 ⟨by linarith [hcI.1, neg_abs_le a, le_max_left |a| |b|],
        by linarith [hcI.2, le_abs_self b, le_max_right |a| |b|]⟩
    have hdiff : F b - F a = (b - a) * F' c := by
      rw [hc]
      field_simp [(sub_pos.2 hlt).ne']
    rw [hdiff, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hab) hcb.1)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hab)
  have hφc := continuous_gaussianPDFReal 0 1
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  have hφne (u : ℝ) : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 1 u one_ne_zero).ne'
  rcases hside with hbz | hza
  · let FL (t : ℝ) :=
      t * (cdf (gaussianReal 0 1) t * (1 - cdf (gaussianReal 0 1) z) / gaussianPDFReal 0 1 t)
    rw [show b * steinSol z b - a * steinSol z a = FL b - FL a by
      simp only [FL, steinSol, min_eq_left hbz, max_eq_right hbz, min_eq_left (hab.trans hbz),
        max_eq_right (hab.trans hbz)]]
    refine hmvt FL _ (continuous_id.mul ((hΦc.mul continuous_const).div hφc hφne)) (fun u => by
      refine ((hasDerivAt_id u).mul (hasDerivAt_steinLeft z u)).congr_deriv ?_
      have hne := hφne u
      simp only [id]
      field_simp [hne]
      ring) fun u hu => steinGLeftDeriv_bound (hu.2.le.trans hbz)
  · let FR (t : ℝ) :=
      t * (cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t)
    rw [show b * steinSol z b - a * steinSol z a = FR b - FR a by
      simp only [FR, steinSol, min_eq_right hza, max_eq_left hza, min_eq_right (hza.trans hab),
        max_eq_left (hza.trans hab)]]
    refine hmvt FR (fun u => cdf (gaussianReal 0 1) z * ((1 + u ^ 2) * millsRatio u - u))
      (continuous_id.mul ((continuous_const.mul (continuous_const.sub hΦc)).div hφc hφne))
      (fun u => by
        refine ((hasDerivAt_id u).mul (hasDerivAt_steinRight z u)).congr_deriv ?_
        have hne := hφne u
        simp only [id, millsRatio]
        field_simp [hne]
        ring) fun u hu => by
      have hmb := millsRatio_aux_bounds (hz.trans (hza.trans hu.1.le))
      exact ⟨mul_nonneg (cdf_nonneg _ _) hmb.1, by
        nlinarith [cdf_nonneg (gaussianReal 0 1) z, cdf_le_one (gaussianReal 0 1) z, abs_nonneg u]⟩

/-- Uniform linear-growth increment bound on `u ↦ u * f_z(u)` for `z ≥ 0`. -/
private theorem abs_mul_steinSol_add_sub_le {z : ℝ} (hz : 0 ≤ z) (w t : ℝ) :
    |(w + t) * steinSol z (w + t) - w * steinSol z w| ≤ |t| * (7 + 2 * |w|) := by
  have hle {a b : ℝ} (hab : a ≤ b) :
      |b * steinSol z b - a * steinSol z a| ≤ (b - a) * (5 + 2 * max |a| |b|) := by
    rcases le_total b z with hbz | hzb
    · exact abs_mul_steinSol_sub_branch hz hab (Or.inl hbz)
    rcases le_total z a with hza | haz
    · exact abs_mul_steinSol_sub_branch hz hab (Or.inr hza)
    have hza' : |z| ≤ max |a| |b| :=
      abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    have hm1 : 5 + 2 * max |a| |z| ≤ 5 + 2 * max |a| |b| := by
      linarith [max_le (le_max_left |a| |b|) hza']
    have hm2 : 5 + 2 * max |z| |b| ≤ 5 + 2 * max |a| |b| := by
      linarith [max_le hza' (le_max_right |a| |b|)]
    have h1 := (abs_mul_steinSol_sub_branch hz haz (Or.inl le_rfl)).trans
      (mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 haz))
    have h2 := (abs_mul_steinSol_sub_branch hz hzb (Or.inr le_rfl)).trans
      (mul_le_mul_of_nonneg_left hm2 (sub_nonneg.2 hzb))
    linarith [abs_sub_le (b * steinSol z b) (z * steinSol z z) (a * steinSol z a)]
  rcases le_or_gt |t| 1 with ht1 | ht1
  · have hsym : |(w + t) * steinSol z (w + t) - w * steinSol z w| ≤
        |t| * (5 + 2 * max |w + t| |w|) := by
      rcases le_total 0 t with ht | ht
      · have h := hle (a := w) (b := w + t) (by linarith)
        rw [add_sub_cancel_left, max_comm] at h
        rwa [abs_of_nonneg ht]
      · have h := hle (a := w + t) (b := w) (by linarith)
        rw [abs_sub_comm, sub_add_cancel_left] at h
        rwa [abs_of_nonpos ht]
    have hmax : max |w + t| |w| ≤ |w| + 1 := max_le (by linarith [abs_add_le w t]) (by linarith)
    exact hsym.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t))
  · have hb1 := (steinSol_bounds hz (w + t)).2.2.1
    have hb2 := (steinSol_bounds hz w).2.2.1
    nlinarith [abs_sub ((w + t) * steinSol z (w + t)) (w * steinSol z w), abs_nonneg w]

/-! ### Measure, integrability, and moment helpers -/

private theorem integrable_mul_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → ℝ} {C : ℝ} (hU : Integrable U P) (hV : AEStronglyMeasurable V P)
    (hbd : ∀ ω, |V ω| ≤ C) : Integrable (fun ω => U ω * V ω) P :=
  (hU.norm.const_mul C).mono' (hU.aestronglyMeasurable.mul hV) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbd ω) (abs_nonneg _))

private theorem integrable_ite_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : AEMeasurable f P) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] (hg : Integrable g P) :
    Integrable (fun ω => if f ω ∈ s then g ω else 0) P := by
  classical
  have heq : (hf.mk f ⁻¹' s).indicator g =ᵐ[P] fun ω => if f ω ∈ s then g ω else 0 :=
    hf.ae_eq_mk.mono fun ω hω => by simp [Set.indicator, hω]
  exact (hg.indicator (hs.preimage hf.measurable_mk)).congr heq

private theorem integral_ite_set_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f P) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    ∫ ω, (if f ω ∈ s then (1 : ℝ) else 0) ∂P = P.real (f ⁻¹' s) := by
  classical
  have hmk : (fun ω => if f ω ∈ s then (1 : ℝ) else 0) =ᵐ[P]
      (hf.mk f ⁻¹' s).indicator fun _ => (1 : ℝ) :=
    hf.ae_eq_mk.mono fun ω hω => by simp [Set.indicator, hω]
  have hset : (hf.mk f ⁻¹' s : Set Ω) =ᵐ[P] f ⁻¹' s := by
    have hnull : P {ω | f ω ≠ hf.mk f ω} = 0 := hf.ae_eq_mk
    refine ae_eq_set.2 ⟨measure_mono_null ?_ hnull, measure_mono_null ?_ hnull⟩
    · rintro ω ⟨h1, h2⟩ heq
      exact h2 (by simpa [heq] using h1)
    · rintro ω ⟨h1, h2⟩ heq
      exact h2 (by simpa [← heq] using h1)
  rw [integral_congr_ae hmk, integral_indicator_const (1 : ℝ) (hs.preimage hf.measurable_mk),
    smul_eq_mul, mul_one, measureReal_congr hset]

private theorem integral_abs_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    ∫ ω, |Y ω| ∂P ≤ √(∫ ω, Y ω ^ 2 ∂P) := by
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, smul_eq_mul] using
    sq_integral_mul_le (P := P) (f := fun ω => |Y ω|) (g := fun _ => (1 : ℝ))
      (by simpa only [sq_abs] using hY.integrable_sq) (integrable_const _)
      (by simpa using (hY.integrable one_le_two).abs)

private theorem lyapunov_sq_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 3 P) :
    √(∫ ω, Y ω ^ 2 ∂P) ^ 3 ≤ ∫ ω, |Y ω| ^ 3 ∂P ∧
      (∫ ω, Y ω ^ 2 ∂P) * (∫ ω, |Y ω| ∂P) ≤ ∫ ω, |Y ω| ^ 3 ∂P := by
  have hm : AEMeasurable Y P := hY.aemeasurable
  have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  have hmap : MemLp id 3 (P.map Y) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm).2 hY
  have h2 : ∫ s, s ^ 2 ∂P.map Y = ∫ ω, Y ω ^ 2 ∂P :=
    integral_map hm (continuous_pow 2).aestronglyMeasurable
  have h3 : ∫ s, |s| ^ 3 ∂P.map Y = ∫ ω, |Y ω| ^ 3 ∂P :=
    integral_map hm (continuous_abs.pow 3).aestronglyMeasurable
  have hlyap : √(∫ ω, Y ω ^ 2 ∂P) ^ 3 ≤ ∫ ω, |Y ω| ^ 3 ∂P := by
    simpa only [h2, h3] using sqrt_integral_sq_pow_three_le hmap
  have hcs := integral_abs_le_sqrt_sq (hY.mono_exponent (by norm_num))
  have hsq_nn : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  refine ⟨hlyap, ?_⟩
  calc (∫ ω, Y ω ^ 2 ∂P) * (∫ ω, |Y ω| ∂P)
      ≤ (∫ ω, Y ω ^ 2 ∂P) * √(∫ ω, Y ω ^ 2 ∂P) := mul_le_mul_of_nonneg_left hcs hsq_nn
    _ = √(∫ ω, Y ω ^ 2 ∂P) ^ 3 := by rw [pow_succ, Real.sq_sqrt hsq_nn]
    _ ≤ ∫ ω, |Y ω| ^ 3 ∂P := hlyap

private theorem integral_sum_sq_eq {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hL2 : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (s : Finset ι) :
    ∫ ω, (∑ j ∈ s, X j ω) ^ 2 ∂P = ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P := by
  have hvar := IndepFun.variance_sum (μ := P) (s := s) (fun i _ => hL2 i)
    (fun i _ j _ hij => hind.indepFun hij)
  have hsum_mean : ∫ ω, (∑ j ∈ s, X j) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum s fun j _ => (hL2 j).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ => hmean j
  rw [variance_of_integral_eq_zero (memLp_finsetSum' s fun j _ => hL2 j).aemeasurable
    hsum_mean] at hvar
  simp only [Finset.sum_apply] at hvar
  rw [hvar]
  exact Finset.sum_congr rfl fun j _ => variance_of_integral_eq_zero (hL2 j).aemeasurable (hmean j)

/-! ### Leave-one-out Stein anti-concentration -/

/-- Clipped linear ramp centered at `(a + b) / 2` with slope `1` on `[a - δ, b + δ]`. -/
private noncomputable def clippedRamp (a b δ x : ℝ) : ℝ :=
  max (-((b - a) / 2 + δ)) (min ((b - a) / 2 + δ) (x - (a + b) / 2))

private theorem ramp_pointwise_le {a b δ w x : ℝ} :
    (if w + x ∈ Icc a b then (if |x| ≤ δ then x ^ 2 else 0) else 0) ≤
      x * (clippedRamp a b δ (w + x) - clippedRamp a b δ w) := by
  have hnn : 0 ≤ x * (clippedRamp a b δ (w + x) - clippedRamp a b δ w) := by
    have hmono : Monotone (clippedRamp a b δ) :=
      fun _ _ h => max_le_max_left _ (min_le_min_left _ (sub_le_sub_right h _))
    rcases le_total 0 x with hx0 | hx0
    · exact mul_nonneg hx0 (sub_nonneg.2 (hmono (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos hx0 (sub_nonpos.2 (hmono (by linarith)))
  split_ifs with hmem hx
  · have hlin {u : ℝ} (h1 : a - δ ≤ u) (h2 : u ≤ b + δ) :
        clippedRamp a b δ u = u - (a + b) / 2 := by
      simp only [clippedRamp, min_eq_right (show u - (a + b) / 2 ≤ (b - a) / 2 + δ by linarith),
        max_eq_right (show -((b - a) / 2 + δ) ≤ u - (a + b) / 2 by linarith)]
    have hxa := abs_le.1 hx
    rw [hlin (by linarith [hmem.1]) (by linarith [hmem.2]),
      hlin (by linarith [hmem.1]) (by linarith [hmem.2])]
    linarith
  · exact hnn
  · exact hnn

private theorem ramp_expect_bounds {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hL2 : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (s : Finset ι)
    (hVs : ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P ≤ 1) {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) :
    ∫ ω, (if ∑ j ∈ s, X j ω ∈ Icc a b then
        ∑ j ∈ s, (if |X j ω| ≤ δ then X j ω ^ 2 else 0) else 0) ∂P ≤ (b - a) / 2 + δ := by
  classical
  set W : Ω → ℝ := fun ω => ∑ j ∈ s, X j ω
  have hr_cont : Continuous (clippedRamp a b δ) := by
    unfold clippedRamp
    fun_prop
  have hr_abs (x : ℝ) : |clippedRamp a b δ x| ≤ (b - a) / 2 + δ :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hW2 : MemLp W 2 P := memLp_finsetSum s fun j _ => hL2 j
  have hpi {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : AEMeasurable V P) :=
    integrable_mul_of_bound (hU.integrable one_le_two)
      (hr_cont.comp_aestronglyMeasurable hV.aestronglyMeasurable) fun ω => hr_abs (V ω)
  have hUi (j : ι) : Integrable (fun ω =>
      if W ω ∈ Icc a b then (if |X j ω| ≤ δ then X j ω ^ 2 else 0) else 0) P :=
    integrable_ite_mem hW2.aemeasurable measurableSet_Icc <|
      integrable_ite_mem ((hL2 j).aemeasurable)
        (measurableSet_le continuous_abs.measurable measurable_const) (hL2 j).integrable_sq
  have hcoord (j : ι) (hj : j ∈ s) :
      ∫ ω, X j ω * clippedRamp a b δ (∑ k ∈ s.erase j, X k ω) ∂P = 0 := by
    have hWj_m : AEMeasurable (fun ω => ∑ k ∈ s.erase j, X k ω) P :=
      (memLp_finsetSum (s.erase j) fun k _ => hL2 k).aemeasurable
    have hdep0 : IndepFun (X j) (fun ω => ∑ k ∈ s.erase j, X k ω) P := by
      simpa only [Finset.sum_fn] using
        (hind.indepFun_finsetSum_of_notMem₀ (fun i => (hL2 i).aemeasurable)
          (Finset.notMem_erase j s)).symm
    have hdep := hdep0.comp measurable_id hr_cont.measurable
    have hm := hdep.integral_fun_mul_eq_mul_integral (hL2 j).aestronglyMeasurable
      (hr_cont.comp_aestronglyMeasurable hWj_m.aestronglyMeasurable)
    simpa only [Function.comp_apply, id, hmean j, zero_mul] using hm
  have hlower : ∫ ω, (if W ω ∈ Icc a b then
        ∑ j ∈ s, (if |X j ω| ≤ δ then X j ω ^ 2 else 0) else 0) ∂P ≤
      ∫ ω, W ω * clippedRamp a b δ (W ω) ∂P := by
    rw [show (fun ω => if W ω ∈ Icc a b then
            ∑ j ∈ s, (if |X j ω| ≤ δ then X j ω ^ 2 else 0) else 0) =
          fun ω => ∑ j ∈ s, if W ω ∈ Icc a b then (if |X j ω| ≤ δ then X j ω ^ 2 else 0) else 0 by
        ext ω
        split_ifs <;> simp,
      show (fun ω => W ω * clippedRamp a b δ (W ω)) =
          fun ω => ∑ j ∈ s, X j ω * clippedRamp a b δ (W ω) from funext fun _ => Finset.sum_mul ..,
      integral_finsetSum s fun j _ => hUi j,
      integral_finsetSum s fun j _ => hpi (hL2 j) hW2.aemeasurable]
    refine Finset.sum_le_sum fun j hj => ?_
    have hWj_m := (memLp_finsetSum (s.erase j) fun k _ => hL2 k).aemeasurable
    have hsub_i : Integrable (fun ω => X j ω * clippedRamp a b δ (W ω) -
        X j ω * clippedRamp a b δ (∑ k ∈ s.erase j, X k ω)) P :=
      (hpi (hL2 j) hW2.aemeasurable).sub (hpi (hL2 j) hWj_m)
    have hmono := integral_mono (hUi j) hsub_i fun ω => by
        dsimp only
        rw [← mul_sub, show W ω = (∑ k ∈ s.erase j, X k ω) + X j ω by
          dsimp only [W]
          rw [← Finset.add_sum_erase s (fun k => X k ω) hj, add_comm]]
        exact ramp_pointwise_le
    rw [integral_sub (hpi (hL2 j) hW2.aemeasurable) (hpi (hL2 j) hWj_m), hcoord j hj,
      sub_zero] at hmono
    exact hmono
  have hW_abs : ∫ ω, |W ω| ∂P ≤ 1 := (integral_abs_le_sqrt_sq hW2).trans
    (Real.sqrt_le_one.2 ((integral_sum_sq_eq hind hL2 hmean s).trans_le hVs))
  have hW_mul : ∫ ω, W ω * clippedRamp a b δ (W ω) ∂P ≤
      ∫ ω, ((b - a) / 2 + δ) * |W ω| ∂P :=
    integral_mono (hpi hW2 hW2.aemeasurable) ((hW2.integrable one_le_two).abs.const_mul _)
      fun ω => by
        nlinarith [le_abs_self (W ω * clippedRamp a b δ (W ω)),
          abs_mul (W ω) (clippedRamp a b δ (W ω)), hr_abs (W ω), abs_nonneg (W ω)]
  rw [integral_const_mul] at hW_mul
  nlinarith

private theorem truncatedSq_moment_bounds {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hind : iIndepFun X P)
    (hL3 : ∀ i, MemLp (X i) 3 P) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ) :
    let S : Ω → ℝ := fun ω => ∑ j ∈ s, if |X j ω| ≤ δ then X j ω ^ 2 else 0
    MemLp S 2 P ∧
      (∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P) - (∑ j, ∫ ω, |X j ω| ^ 3 ∂P) / δ ≤ ∫ ω, S ω ∂P ∧
      ∫ ω, (S ω - ∫ ω', S ω' ∂P) ^ 2 ∂P ≤ δ * ∑ j, ∫ ω, |X j ω| ^ 3 ∂P := by
  intro S
  have hL2 (i : ι) : MemLp (X i) 2 P := (hL3 i).mono_exponent (by norm_num)
  have hL3i (i : ι) : Integrable (fun ω => |X i ω| ^ 3) P := by
    simpa only [Real.norm_eq_abs] using (hL3 i).integrable_norm_pow (by norm_num)
  let φ : ℝ → ℝ := fun x => if |x| ≤ δ then x ^ 2 else 0
  have hφ_m : Measurable φ := (measurable_id.pow_const 2).ite
    (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
  let U (j : ι) (ω : Ω) : ℝ := φ (X j ω)
  have hU2 (j : ι) : MemLp (U j) 2 P :=
    MemLp.of_bound (hφ_m.comp_aemeasurable (hL2 j).aemeasurable).aestronglyMeasurable (δ ^ 2)
      (ae_of_all _ fun ω => by
        dsimp only [U, φ]
        rw [Real.norm_eq_abs]
        split_ifs with hx
        · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        · rw [abs_zero]
          positivity)
  have hS2 : MemLp S 2 P := memLp_finsetSum s fun j _ => hU2 j
  have hγ_sub : ∑ j ∈ s, ∫ ω, |X j ω| ^ 3 ∂P ≤ ∑ j, ∫ ω, |X j ω| ^ 3 ∂P :=
    Finset.sum_le_univ_sum_of_nonneg fun j => integral_nonneg fun _ => by positivity
  refine ⟨hS2, ?_, ?_⟩
  · rw [show ∫ ω, S ω ∂P = ∑ j ∈ s, ∫ ω, U j ω ∂P from
      integral_finsetSum s fun j _ => (hU2 j).integrable one_le_two]
    have hdiff : ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P - ∑ j ∈ s, ∫ ω, U j ω ∂P ≤
        (∑ j ∈ s, ∫ ω, |X j ω| ^ 3 ∂P) / δ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← integral_sub (hL2 j).integrable_sq ((hU2 j).integrable one_le_two), ← integral_div]
      refine integral_mono ((hL2 j).integrable_sq.sub ((hU2 j).integrable one_le_two))
        ((hL3i j).div_const δ) fun ω => ?_
      dsimp only [U, φ]
      split_ifs with hx
      · rw [sub_self]
        positivity
      · rw [sub_zero, le_div_iff₀ hδ, ← sq_abs (X j ω)]
        nlinarith [sq_nonneg |X j ω|, not_le.1 hx]
    linarith [div_le_div_of_nonneg_right hγ_sub hδ.le]
  · have hvar : variance S P = ∑ j ∈ s, variance (U j) P := by
      simpa only [Finset.sum_fn] using IndepFun.variance_sum (μ := P) (s := s) (fun j _ => hU2 j)
        (fun i _ j _ hij => (hind.comp (fun _ => φ) (fun _ => hφ_m)).indepFun hij)
    rw [variance_eq_integral hS2.aemeasurable] at hvar
    rw [hvar]
    calc ∑ j ∈ s, variance (U j) P
        ≤ ∑ j ∈ s, δ * ∫ ω, |X j ω| ^ 3 ∂P := Finset.sum_le_sum fun j _ => by
          rw [variance_eq_sub (hU2 j), ← integral_const_mul]
          refine (sub_le_self _ (sq_nonneg _)).trans <|
            integral_mono (hU2 j).integrable_sq ((hL3i j).const_mul δ) fun ω => ?_
          dsimp only [Pi.pow_apply, U, φ]
          split_ifs with hx
          · rw [← sq_abs (X j ω)]
            nlinarith [pow_nonneg (abs_nonneg (X j ω)) 3, sq_nonneg |X j ω|]
          · rw [zero_pow two_ne_zero]
            positivity
      _ ≤ δ * ∑ j, ∫ ω, |X j ω| ^ 3 ∂P := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hγ_sub hδ.le

/-- Anti-concentration of a partial sum of independent mean-zero `L³` random variables whose
variance lies in `[8 / 9, 1]`. -/
private theorem measureReal_sum_Icc_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hL3 : ∀ i, MemLp (X i) 3 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (s : Finset ι) (hVs_lo : 8 / 9 ≤ ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P)
    (hVs_hi : ∑ j ∈ s, ∫ ω, X j ω ^ 2 ∂P ≤ 1)
    (hγ_pos : 0 < ∑ j, ∫ ω, |X j ω| ^ 3 ∂P) (hγ_le : ∑ j, ∫ ω, |X j ω| ^ 3 ∂P ≤ 1 / 30)
    {a b : ℝ} (hab : a ≤ b) :
    P.real ((fun ω => ∑ j ∈ s, X j ω) ⁻¹' Icc a b) ≤ (b - a) + 15 * ∑ j, ∫ ω, |X j ω| ^ 3 ∂P := by
  classical
  set γ : ℝ := ∑ j, ∫ ω, |X j ω| ^ 3 ∂P
  set δ : ℝ := 5 * γ
  have hδ : 0 < δ := by positivity
  have hL2 (i : ι) : MemLp (X i) 2 P := (hL3 i).mono_exponent (by norm_num)
  obtain ⟨hS2, hSm, hSv⟩ := truncatedSq_moment_bounds hind hL3 s hδ
  set S : Ω → ℝ := fun ω => ∑ j ∈ s, if |X j ω| ≤ δ then X j ω ^ 2 else 0
  have hrat : γ / δ = 1 / 5 := by
    dsimp only [δ]
    field_simp [hγ_pos.ne']
  have hS_mean : 31 / 45 ≤ ∫ ω, S ω ∂P := by linarith
  set W : Ω → ℝ := fun ω => ∑ j ∈ s, X j ω
  have hW_m : AEMeasurable W P := (memLp_finsetSum s fun j _ => hL2 j).aemeasurable
  have hSW_int :=
    integrable_ite_mem hW_m (s := Icc a b) measurableSet_Icc (hS2.integrable one_le_two)
  have hvar_int : Integrable (fun ω => (S ω - ∫ ω', S ω' ∂P) ^ 2) P :=
    (hS2.sub (memLp_const _)).integrable_sq
  have hramp := ramp_expect_bounds hind hL2 hmean s hVs_hi hab hδ.le
  rw [← integral_ite_set_eq_measureReal hW_m measurableSet_Icc]
  have hpt : ∫ ω, (if W ω ∈ Icc a b then (1 : ℝ) else 0) ∂P ≤
      ∫ ω, (2 * (if W ω ∈ Icc a b then S ω else 0) +
        (90 / 17 : ℝ) ^ 2 * (S ω - ∫ ω', S ω' ∂P) ^ 2) ∂P := by
    refine integral_mono (integrable_ite_mem hW_m measurableSet_Icc (integrable_const 1))
      ((hSW_int.const_mul 2).add (hvar_int.const_mul _)) fun ω => ?_
    have hSnn : 0 ≤ S ω := Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    split_ifs
    · rcases le_or_gt (1 / 2 : ℝ) (S ω) with h | h
      · nlinarith [sq_nonneg (S ω - ∫ ω', S ω' ∂P)]
      · nlinarith [sq_nonneg ((90 / 17 : ℝ) * (∫ ω', S ω' ∂P - S ω) - 1)]
    · positivity
  rw [integral_add (hSW_int.const_mul 2) (hvar_int.const_mul _),
    integral_const_mul, integral_const_mul] at hpt
  nlinarith

/-! ### Coordinate Stein-error estimate and Berry–Esseen theorems -/

private theorem integrable_steinDeriv_shift {ρ : Measure ℝ} [IsFiniteMeasure ρ] {z : ℝ}
    (hz : 0 ≤ z) (u : ℝ) : Integrable (fun w : ℝ => steinDeriv z (w + u)) ρ :=
  Integrable.of_bound
    ((measurable_steinDeriv z).comp (measurable_id.add measurable_const)).aestronglyMeasurable 2
    (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using (steinSol_bounds hz (w + u)).2.2.2)

private theorem shifted_steinDeriv_props {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {z : ℝ}
    (hz : 0 ≤ z) :
    StronglyMeasurable (fun t : ℝ => ∫ w, steinDeriv z (w + t) ∂ρ) ∧
      ∀ t : ℝ, |∫ w, steinDeriv z (w + t) ∂ρ| ≤ 2 := by
  refine ⟨((measurable_steinDeriv z).comp
    (measurable_snd.add measurable_fst)).stronglyMeasurable.integral_prod_right', fun t => ?_⟩
  calc |∫ w, steinDeriv z (w + t) ∂ρ|
      ≤ ∫ _w, (2 : ℝ) ∂ρ := abs_integral_le_integral_abs.trans <|
        integral_mono (integrable_steinDeriv_shift hz t).abs (integrable_const 2) fun w =>
          (steinSol_bounds hz (w + t)).2.2.2
    _ = 2 := by simp

private theorem abs_shifted_steinDeriv_sub_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {z γ : ℝ}
    (hz : 0 ≤ z) (habs : Integrable (fun w : ℝ => |w|) ρ) (habs1 : ∫ w, |w| ∂ρ ≤ 1)
    (hanti : ∀ {a b : ℝ}, a ≤ b → ρ.real (Icc a b) ≤ (b - a) + 15 * γ) (x t : ℝ) :
    |(∫ w, steinDeriv z (w + x) ∂ρ) - ∫ w, steinDeriv z (w + t) ∂ρ| ≤
      10 * (|x| + |t|) + 15 * γ := by
  have hgi (u : ℝ) : Integrable (fun w : ℝ => (w + u) * steinSol z (w + u)) ρ :=
    Integrable.of_bound ((continuous_id.add continuous_const).mul
      ((continuous_steinSol z).comp (continuous_id.add continuous_const))).aestronglyMeasurable
      1 (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using (steinSol_bounds hz _).2.2.1)
  have hii (u : ℝ) : Integrable (fun w : ℝ => if w + u ≤ z then (1 : ℝ) else 0) ρ :=
    integrable_ite_mem (P := ρ) (f := fun w : ℝ => w + u) (by fun_prop) (s := Iic z)
      measurableSet_Iic (integrable_const 1)
  have hgd : Integrable (fun w : ℝ =>
      (w + x) * steinSol z (w + x) - (w + t) * steinSol z (w + t)) ρ := (hgi x).sub (hgi t)
  have hid : Integrable (fun w : ℝ =>
      (if w + x ≤ z then (1 : ℝ) else 0) - (if w + t ≤ z then (1 : ℝ) else 0)) ρ :=
    (hii x).sub (hii t)
  rw [← integral_sub (integrable_steinDeriv_shift hz x) (integrable_steinDeriv_shift hz t),
    show (fun w : ℝ => steinDeriv z (w + x) - steinDeriv z (w + t)) =
      fun w => ((w + x) * steinSol z (w + x) - (w + t) * steinSol z (w + t)) +
        ((if w + x ≤ z then (1 : ℝ) else 0) - (if w + t ≤ z then (1 : ℝ) else 0)) by
      ext w
      simp only [steinDeriv]
      ring,
    integral_add hgd hid]
  refine (abs_add_le _ _).trans ?_
  have hsmooth : |∫ w, ((w + x) * steinSol z (w + x) - (w + t) * steinSol z (w + t)) ∂ρ| ≤
      9 * (|x| + |t|) := by
    calc _ ≤ ∫ w, (|x| + |t|) * (7 + 2 * |w|) ∂ρ :=
          abs_integral_le_integral_abs.trans <| integral_mono hgd.abs
            (((integrable_const (7 : ℝ)).add (habs.const_mul 2)).const_mul (|x| + |t|)) fun w => by
              have h3 := abs_sub_le ((w + x) * steinSol z (w + x)) (w * steinSol z w)
                ((w + t) * steinSol z (w + t))
              rw [abs_sub_comm (w * steinSol z w)] at h3
              linarith [abs_mul_steinSol_add_sub_le hz w x, abs_mul_steinSol_add_sub_le hz w t]
      _ ≤ 9 * (|x| + |t|) := by
          rw [integral_const_mul, integral_add (integrable_const 7) (habs.const_mul 2),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
          nlinarith [abs_nonneg x, abs_nonneg t]
  have hind_eq (u : ℝ) :
      ∫ w, (if w + u ≤ z then (1 : ℝ) else 0) ∂ρ = ρ.real (Iic (z - u)) := by
    rw [show (fun w : ℝ => if w + u ≤ z then (1 : ℝ) else 0) =
        fun w => if w + u ∈ Iic z then (1 : ℝ) else 0 from rfl,
      integral_ite_set_eq_measureReal (P := ρ) (f := fun w : ℝ => w + u) (by fun_prop)
        measurableSet_Iic,
      show (fun w : ℝ => w + u) ⁻¹' Iic z = Iic (z - u) by
        ext w
        simp [le_sub_iff_add_le]]
  have hind : |∫ w, ((if w + x ≤ z then (1 : ℝ) else 0) -
      (if w + t ≤ z then (1 : ℝ) else 0)) ∂ρ| ≤ |x| + |t| + 15 * γ := by
    rw [integral_sub (hii x) (hii t), hind_eq x, hind_eq t]
    have hIic {p q : ℝ} (hpq : p ≤ q) : ρ.real (Iic q) - ρ.real (Iic p) ≤ (q - p) + 15 * γ := by
      rw [← measureReal_sdiff (Iic_subset_Iic.2 hpq) measurableSet_Iic, Iic_sdiff_Iic]
      exact (measureReal_mono Ioc_subset_Icc_self).trans (hanti hpq)
    rcases le_total (z - x) (z - t) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (measureReal_mono (Iic_subset_Iic.2 h)))]
      linarith [hIic h, le_abs_self x, neg_abs_le t]
    · rw [abs_of_nonneg (sub_nonneg.2 (measureReal_mono (Iic_subset_Iic.2 h)))]
      linarith [hIic h, neg_abs_le x, le_abs_self t]
  linarith

private theorem integral_mul_steinSol_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y W' : Ω → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hdep : IndepFun Y W' P) (hY : MemLp Y 3 P) (hW' : AEMeasurable W' P)
    (hYmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, Y ω * steinSol z (W' ω + Y ω) ∂P =
      ∫ y, y ^ 2 * (∫ s in Ioc (0 : ℝ) 1, ∫ w, steinDeriv z (w + s * y) ∂P.map W') ∂P.map Y := by
  have hYm := hY.aemeasurable
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hYm).2 inferInstance
  have : IsProbabilityMeasure (P.map W') :=
    (Measure.isProbabilityMeasure_map_iff hW').2 inferInstance
  have hprod := hdep.map_prod_eq_prod_map_map hYm hW'
  have hY1 : Integrable Y P := hY.integrable (by norm_num)
  have hY_m1 : Integrable (fun x : ℝ => x) (P.map Y) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hY).integrable (by norm_num)
  have hzero : ∫ ω, Y ω * steinSol z (W' ω) ∂P = 0 := by
    have hm := (hdep.comp measurable_id
      (continuous_steinSol z).measurable).integral_fun_mul_eq_mul_integral
      hY.aestronglyMeasurable ((continuous_steinSol z).comp_aestronglyMeasurable
        hW'.aestronglyMeasurable)
    simpa only [Function.comp_apply, id, hYmean, zero_mul] using hm
  have hfi {V : Ω → ℝ} (hV : AEMeasurable V P) :=
    integrable_mul_of_bound hY1 ((continuous_steinSol z).comp_aestronglyMeasurable
      hV.aestronglyMeasurable) fun ω => by
      rw [abs_of_nonneg (steinSol_bounds hz _).1]
      exact (steinSol_bounds hz _).2.1
  let G : ℝ × ℝ → ℝ := fun p => p.1 * (steinSol z (p.2 + p.1) - steinSol z p.2)
  have hGm : Continuous G := by
    have := continuous_steinSol z
    fun_prop
  have hGi : Integrable G ((P.map Y).prod (P.map W')) :=
    (hY_m1.norm.const_mul 4 |>.comp_fst (P.map W')).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm 4]
        have ha := steinSol_bounds hz (p.2 + p.1)
        have hb := steinSol_bounds hz p.2
        have hdiff : |steinSol z (p.2 + p.1) - steinSol z p.2| ≤ 4 := by
          have := abs_sub (steinSol z (p.2 + p.1)) (steinSol z p.2)
          rw [abs_of_nonneg ha.1, abs_of_nonneg hb.1] at this
          linarith
        exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
  calc ∫ ω, Y ω * steinSol z (W' ω + Y ω) ∂P
      = ∫ ω, G (Y ω, W' ω) ∂P := by
        rw [show ∫ ω, Y ω * steinSol z (W' ω + Y ω) ∂P =
            ∫ ω, (Y ω * steinSol z (W' ω + Y ω) - Y ω * steinSol z (W' ω)) ∂P by
          rw [integral_sub (hfi (V := fun ω => W' ω + Y ω) (hW'.add hYm)) (hfi hW'), hzero,
            sub_zero]]
        congr 1 with ω
        dsimp only [G]
        ring
    _ = ∫ y, ∫ w, G (y, w) ∂P.map W' ∂P.map Y := by
        have h := integral_map (hYm.prodMk hW') hGm.aestronglyMeasurable
        rw [hprod, integral_prod _ hGi] at h
        exact h.symm
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp_rw [G, mul_steinSol_sub_eq_integral z _ y, integral_const_mul]
        congr 1
        have hsm : StronglyMeasurable
            (Function.uncurry fun (w s : ℝ) => steinDeriv z (w + s * y)) := by
          have : (Function.uncurry fun (w s : ℝ) => steinDeriv z (w + s * y)) =
              fun p : ℝ × ℝ => steinDeriv z (p.1 + p.2 * y) := by
            ext p
            rfl
          rw [this]
          exact ((measurable_steinDeriv z).comp
            (measurable_fst.add (measurable_snd.mul measurable_const))).stronglyMeasurable
        refine integral_integral_swap (Integrable.of_bound hsm.aestronglyMeasurable 2
          (ae_of_all _ fun ⟨w, s⟩ => by
            simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using
              (steinSol_bounds hz (w + s * y)).2.2.2))

private theorem coord_stein_error_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y W' : Ω → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hdep : IndepFun Y W' P) (hY : MemLp Y 3 P) (hW' : AEMeasurable W' P)
    (hYmean : ∫ ω, Y ω ∂P = 0) :
    let ν := P.map Y
    let Ψ : ℝ → ℝ := fun t => ∫ w, steinDeriv z (w + t) ∂P.map W'
    (∫ ω, Y ω ^ 2 ∂P) * (∫ ω, steinDeriv z (W' ω + Y ω) ∂P) -
        ∫ ω, Y ω * steinSol z (W' ω + Y ω) ∂P =
      ∫ y, y ^ 2 * (∫ s in Ioc (0 : ℝ) 1, ((∫ x, Ψ x ∂ν) - Ψ (s * y))) ∂ν := by
  intro ν Ψ
  have hYm := hY.aemeasurable
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hYm).2 inferInstance
  have : IsProbabilityMeasure (P.map W') :=
    (Measure.isProbabilityMeasure_map_iff hW').2 inferInstance
  have hY_m2 : Integrable (fun x : ℝ => x ^ 2) ν :=
    (((memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hY).mono_exponent
      (by norm_num)).integrable_sq
  obtain ⟨hΨ_m, hΨ_bd⟩ := shifted_steinDeriv_props (ρ := P.map W') hz
  have h1 : ∫ ω, steinDeriv z (W' ω + Y ω) ∂P = ∫ x, Ψ x ∂ν := by
    have hd_m : Measurable (fun p : ℝ × ℝ => steinDeriv z (p.2 + p.1)) :=
      (measurable_steinDeriv z).comp (measurable_snd.add measurable_fst)
    have hd_i : Integrable (fun p : ℝ × ℝ => steinDeriv z (p.2 + p.1)) (ν.prod (P.map W')) :=
      Integrable.of_bound hd_m.aestronglyMeasurable 2
        (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using (steinSol_bounds hz _).2.2.2)
    have h := integral_map (hYm.prodMk hW') hd_m.aestronglyMeasurable
    rw [hdep.map_prod_eq_prod_map_map hYm hW', integral_prod _ hd_i] at h
    exact h.symm
  have hsi (y : ℝ) : Integrable (fun s : ℝ => Ψ (s * y)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Integrable.of_bound
      (hΨ_m.comp_measurable (measurable_id.mul measurable_const)).aestronglyMeasurable 2
      (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs] using hΨ_bd (s * y))
  have hvol : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by simp [Measure.real, volume_Ioc]
  have houter_sm : StronglyMeasurable (fun y : ℝ => ∫ s in Ioc (0 : ℝ) 1, Ψ (s * y)) :=
    (hΨ_m.comp_measurable (measurable_snd.mul measurable_fst)).integral_prod_right'
  have houter_i : Integrable (fun y : ℝ => y ^ 2 * ∫ s in Ioc (0 : ℝ) 1, Ψ (s * y)) ν :=
    integrable_mul_of_bound hY_m2 houter_sm.aestronglyMeasurable
      fun y => (abs_integral_le_integral_abs.trans
        (integral_mono (hsi y).abs (integrable_const 2) fun s => hΨ_bd (s * y))).trans_eq
        (by rw [integral_const, hvol, smul_eq_mul, one_mul])
  rw [show ∫ ω, Y ω ^ 2 ∂P = ∫ y, y ^ 2 ∂ν from
      (integral_map hYm (continuous_pow 2).aestronglyMeasurable).symm,
    h1, integral_mul_steinSol_eq hz hdep hY hW' hYmean, ← integral_mul_const,
    ← integral_sub (hY_m2.mul_const _) houter_i]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← mul_sub, integral_sub (integrable_const _) (hsi y), integral_const, hvol, smul_eq_mul,
    one_mul]

private theorem abs_integral_Ioc_sub_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {Ψ : ℝ → ℝ} {γ : ℝ}
    (hΨ_m : StronglyMeasurable Ψ) (hΨ_bd : ∀ t, |Ψ t| ≤ 2) (hν1 : Integrable (fun x : ℝ => |x|) ν)
    (hdiff : ∀ x t, |Ψ x - Ψ t| ≤ 10 * (|x| + |t|) + 15 * γ) (y : ℝ) :
    |∫ s in Ioc (0 : ℝ) 1, ((∫ x, Ψ x ∂ν) - Ψ (s * y))| ≤
      10 * (∫ x, |x| ∂ν) + 5 * |y| + 15 * γ := by
  have hΨ_i : Integrable Ψ ν := Integrable.of_bound hΨ_m.aestronglyMeasurable 2
    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hΨ_bd t)
  have hsi : Integrable (fun s : ℝ => (∫ x, Ψ x ∂ν) - Ψ (s * y))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (integrable_const _).sub (Integrable.of_bound
      (hΨ_m.comp_measurable (measurable_id.mul measurable_const)).aestronglyMeasurable 2
      (ae_of_all _ fun s => by simpa only [Real.norm_eq_abs] using hΨ_bd (s * y)))
  have hbd (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      |(∫ x, Ψ x ∂ν) - Ψ (s * y)| ≤ 10 * (∫ x, |x| ∂ν) + 10 * |y| * s + 15 * γ := by
    rw [show (∫ x, Ψ x ∂ν) - Ψ (s * y) = ∫ x, (Ψ x - Ψ (s * y)) ∂ν by
      rw [integral_sub hΨ_i (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul]]
    calc |∫ x, (Ψ x - Ψ (s * y)) ∂ν|
        ≤ ∫ x, (10 * |x| + (10 * |s * y| + 15 * γ)) ∂ν :=
          abs_integral_le_integral_abs.trans <| integral_mono (hΨ_i.sub (integrable_const _)).abs
            ((hν1.const_mul 10).add (integrable_const _)) fun x => by linarith [hdiff x (s * y)]
      _ = 10 * (∫ x, |x| ∂ν) + 10 * |y| * s + 15 * γ := by
          rw [integral_add (hν1.const_mul 10) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul, abs_mul, abs_of_pos hs.1]
          ring
  refine abs_integral_le_integral_abs.trans ?_
  have hid_i : IntervalIntegrable (fun s : ℝ => 10 * |y| * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  calc ∫ s in Ioc (0 : ℝ) 1, |(∫ x, Ψ x ∂ν) - Ψ (s * y)|
      ≤ ∫ s in Ioc (0 : ℝ) 1, (10 * (∫ x, |x| ∂ν) + 10 * |y| * s + 15 * γ) :=
        setIntegral_mono_on hsi.abs
          (((intervalIntegrable_const.add hid_i).add intervalIntegrable_const).1)
          measurableSet_Ioc hbd
    _ = 10 * (∫ x, |x| ∂ν) + 5 * |y| + 15 * γ := by
        rw [← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_add (intervalIntegrable_const.add hid_i)
            intervalIntegrable_const,
          intervalIntegral.integral_add intervalIntegrable_const hid_i,
          intervalIntegral.integral_const (c := 10 * ∫ x, |x| ∂ν),
          intervalIntegral.integral_const_mul (10 * |y|) (fun s : ℝ => s),
          intervalIntegral.integral_const (c := 15 * γ), integral_id]
        simp only [smul_eq_mul]
        ring

private theorem coord_stein_error_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hL3 : ∀ i, MemLp (X i) 3 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (hγ_pos : 0 < ∑ j, ∫ ω, |X j ω| ^ 3 ∂P) (hγ_le : ∑ j, ∫ ω, |X j ω| ^ 3 ∂P ≤ 1 / 30)
    {z : ℝ} (hz : 0 ≤ z) (i : ι) :
    |(∫ ω, X i ω ^ 2 ∂P) * (∫ ω, steinDeriv z (∑ j, X j ω) ∂P) -
        ∫ ω, X i ω * steinSol z (∑ j, X j ω) ∂P| ≤
      15 * ∫ ω, |X i ω| ^ 3 ∂P + 15 * (∑ j, ∫ ω, |X j ω| ^ 3 ∂P) * ∫ ω, X i ω ^ 2 ∂P := by
  classical
  set γ : ℝ := ∑ j, ∫ ω, |X j ω| ^ 3 ∂P
  set W' : Ω → ℝ := fun ω => ∑ j ∈ Finset.univ.erase i, X j ω
  have hL2 (j : ι) : MemLp (X j) 2 P := (hL3 j).mono_exponent (by norm_num)
  have hW'2 : MemLp W' 2 P := memLp_finsetSum _ fun j _ => hL2 j
  have hdep : IndepFun (X i) W' P := by
    simpa only [W', Finset.sum_fn] using
      (hind.indepFun_finsetSum_of_notMem₀ (fun j => (hL2 j).aemeasurable)
        (Finset.notMem_erase i Finset.univ)).symm
  simp_rw [show ∀ ω, ∑ j, X j ω = W' ω + X i ω from fun ω => by
    rw [← Finset.add_sum_erase Finset.univ (fun j => X j ω) (Finset.mem_univ i), add_comm]]
  rw [coord_stein_error_eq hz hdep (hL3 i) hW'2.aemeasurable (hmean i)]
  set ν := P.map (X i)
  set Ψ : ℝ → ℝ := fun t => ∫ w, steinDeriv z (w + t) ∂P.map W'
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hL3 i).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map W') :=
    (Measure.isProbabilityMeasure_map_iff hW'2.aemeasurable).2 inferInstance
  have hYm : MemLp id 3 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hL3 i).aemeasurable).2 (hL3 i)
  have hν1 : Integrable (fun x : ℝ => |x|) ν := (hYm.integrable (by norm_num)).abs
  have hν2 : Integrable (fun x : ℝ => x ^ 2) ν := (hYm.mono_exponent (by norm_num)).integrable_sq
  have hν3 : Integrable (fun x : ℝ => |x| ^ 3) ν := by
    simpa only [id, Real.norm_eq_abs] using hYm.integrable_norm_pow (by norm_num)
  have hvi_le : ∫ ω, X i ω ^ 2 ∂P ≤ 1 / 9 := by
    have hle : √(∫ ω, X i ω ^ 2 ∂P) ^ 3 ≤ 1 / 30 := (lyapunov_sq_cube (hL3 i)).1.trans
      ((Finset.single_le_sum (fun j _ => integral_nonneg fun _ => by positivity)
        (Finset.mem_univ i)).trans hγ_le)
    have hnn : 0 ≤ ∫ ω, X i ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have hsq3 : (∫ ω, X i ω ^ 2 ∂P) ^ 3 = (√(∫ ω, X i ω ^ 2 ∂P) ^ 3) ^ 2 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hnn]
    nlinarith [pow_nonneg (Real.sqrt_nonneg (∫ ω, X i ω ^ 2 ∂P)) 3,
      sq_nonneg ((∫ ω, X i ω ^ 2 ∂P) - 1 / 9)]
  have hVs_eq : ∑ j ∈ Finset.univ.erase i, ∫ ω, X j ω ^ 2 ∂P = 1 - ∫ ω, X i ω ^ 2 ∂P := by
    linarith [Finset.add_sum_erase Finset.univ (fun j => ∫ ω, X j ω ^ 2 ∂P) (Finset.mem_univ i)]
  have hW'abs_i : Integrable (fun w : ℝ => |w|) (P.map W') :=
    (((memLp_map_measure_iff aestronglyMeasurable_id hW'2.aemeasurable).2 hW'2).integrable
      one_le_two).abs
  have hW'abs1 : ∫ w, |w| ∂P.map W' ≤ 1 := by
    rw [integral_map hW'2.aemeasurable continuous_abs.aestronglyMeasurable]
    exact (integral_abs_le_sqrt_sq hW'2).trans (Real.sqrt_le_one.2
      ((integral_sum_sq_eq hind hL2 hmean _).trans_le
        (by linarith [integral_nonneg (μ := P) fun ω => sq_nonneg (X i ω)])))
  obtain ⟨hΨ_m, hΨ_bd⟩ := shifted_steinDeriv_props (ρ := P.map W') hz
  have hinner := abs_integral_Ioc_sub_le hΨ_m hΨ_bd hν1 fun x t =>
    abs_shifted_steinDeriv_sub_le hz hW'abs_i hW'abs1 (fun {a b} hab => by
      rw [Measure.real, Measure.map_apply_of_aemeasurable hW'2.aemeasurable measurableSet_Icc]
      exact measureReal_sum_Icc_le hind hL3 hmean _ (by linarith)
        (by linarith [integral_nonneg (μ := P) fun ω => sq_nonneg (X i ω)]) hγ_pos hγ_le hab) x t
  have hrhs_i : Integrable
      (fun y : ℝ => (10 * (∫ x, |x| ∂ν) + 15 * γ) * y ^ 2 + 5 * |y| ^ 3) ν :=
    (hν2.const_mul _).add (hν3.const_mul 5)
  have hpt (y : ℝ) : |y ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ((∫ x, Ψ x ∂ν) - Ψ (s * y))| ≤
      (10 * (∫ x, |x| ∂ν) + 15 * γ) * y ^ 2 + 5 * |y| ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
    have hc : y ^ 2 * |y| = |y| ^ 3 := by
      rw [← sq_abs y]
      ring
    nlinarith [hinner y, sq_nonneg y, hc]
  have houter_i : Integrable
      (fun y : ℝ => y ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ((∫ x, Ψ x ∂ν) - Ψ (s * y))) ν :=
    hrhs_i.mono' ((continuous_pow 2).stronglyMeasurable.mul
      (stronglyMeasurable_const.sub (hΨ_m.comp_measurable
        (measurable_snd.mul measurable_fst))).integral_prod_right').aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hpt y)
  calc |∫ y, y ^ 2 * (∫ s in Ioc (0 : ℝ) 1, ((∫ x, Ψ x ∂ν) - Ψ (s * y))) ∂ν|
      ≤ 10 * ((∫ y, y ^ 2 ∂ν) * (∫ x, |x| ∂ν)) + 5 * (∫ y, |y| ^ 3 ∂ν) +
          15 * γ * (∫ y, y ^ 2 ∂ν) := by
        refine (abs_integral_le_integral_abs.trans
          (integral_mono houter_i.abs hrhs_i hpt)).trans_eq ?_
        rw [integral_add (hν2.const_mul _) (hν3.const_mul 5), integral_const_mul,
          integral_const_mul]
        ring
    _ ≤ 15 * ∫ ω, |X i ω| ^ 3 ∂P + 15 * γ * ∫ ω, X i ω ^ 2 ∂P := by
        rw [integral_map (hL3 i).aemeasurable continuous_abs.aestronglyMeasurable,
          integral_map (hL3 i).aemeasurable (continuous_pow 2).aestronglyMeasurable,
          integral_map (hL3 i).aemeasurable (f := fun x : ℝ => |x| ^ 3)
            (continuous_abs.pow 3).aestronglyMeasurable]
        linarith [(lyapunov_sq_cube (hL3 i)).2]

private theorem stein_identity_sum {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hL3 : ∀ i, MemLp (X i) 3 P)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) {z : ℝ} (hz : 0 ≤ z) :
    P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) z =
      ∑ i, ((∫ ω, X i ω ^ 2 ∂P) * (∫ ω, steinDeriv z (∑ j, X j ω) ∂P) -
        ∫ ω, X i ω * steinSol z (∑ j, X j ω) ∂P) := by
  set W : Ω → ℝ := fun ω => ∑ i, X i ω
  have hW_m : AEMeasurable W P :=
    (memLp_finsetSum Finset.univ fun i _ => hL3 i).aemeasurable
  have hgi : Integrable (fun ω => W ω * steinSol z (W ω)) P :=
    Integrable.of_bound (hW_m.aestronglyMeasurable.mul
      ((continuous_steinSol z).comp_aestronglyMeasurable hW_m.aestronglyMeasurable)) 1
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using (steinSol_bounds hz (W ω)).2.2.1)
  have hdi : Integrable (fun ω => steinDeriv z (W ω)) P :=
    Integrable.of_bound ((measurable_steinDeriv z).comp_aemeasurable hW_m).aestronglyMeasurable 2
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using (steinSol_bounds hz (W ω)).2.2.2)
  have hxi (i : ι) := integrable_mul_of_bound ((hL3 i).integrable (by norm_num))
    ((continuous_steinSol z).comp_aestronglyMeasurable hW_m.aestronglyMeasurable) fun ω => by
      rw [abs_of_nonneg (steinSol_bounds hz (W ω)).1]
      exact (steinSol_bounds hz (W ω)).2.1
  have h1 : P.real {ω | W ω ≤ z} - cdf (gaussianReal 0 1) z =
      (∫ ω, steinDeriv z (W ω) ∂P) - ∫ ω, W ω * steinSol z (W ω) ∂P := by
    rw [show {ω | W ω ≤ z} = W ⁻¹' Iic z from rfl,
      ← integral_ite_set_eq_measureReal hW_m measurableSet_Iic, ← integral_sub hdi hgi,
      show cdf (gaussianReal 0 1) z = ∫ _ω, cdf (gaussianReal 0 1) z ∂P by simp,
      ← integral_sub (integrable_ite_mem hW_m measurableSet_Iic (integrable_const 1))
        (integrable_const _)]
    congr 1 with ω
    simp only [mem_Iic, steinDeriv]
    ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hvar, one_mul,
    ← integral_finsetSum Finset.univ fun i _ => hxi i]
  congr 2 with ω
  exact Finset.sum_mul Finset.univ (fun i => X i ω) (steinSol z (W ω))

private theorem berryEsseen_sum_nonneg {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hL3 : ∀ i, MemLp (X i) 3 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    {z : ℝ} (hz : 0 ≤ z) :
    |P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      30 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  set γ : ℝ := ∑ i, ∫ ω, |X i ω| ^ 3 ∂P
  rcases le_or_gt (1 / 30 : ℝ) γ with hbig | hsmall
  · have hp0 : 0 ≤ P.real {ω | ∑ i, X i ω ≤ z} := measureReal_nonneg
    have hp1 : P.real {ω | ∑ i, X i ω ≤ z} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    rw [abs_le]
    constructor <;> linarith [cdf_nonneg (gaussianReal 0 1) z, cdf_le_one (gaussianReal 0 1) z]
  have hγ_pos : 0 < γ := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < ∫ ω, X i ω ^ 2 ∂P := by
      by_contra hall
      push Not at hall
      linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i]
    exact Finset.sum_pos' (fun i _ => integral_nonneg fun _ => by positivity)
      ⟨i₀, Finset.mem_univ i₀,
        (pow_pos (Real.sqrt_pos.2 hi₀) 3).trans_le (lyapunov_sq_cube (hL3 i₀)).1⟩
  rw [stein_identity_sum hL3 hvar hz]
  calc _ ≤ ∑ i, |(∫ ω, X i ω ^ 2 ∂P) * (∫ ω, steinDeriv z (∑ j, X j ω) ∂P) -
          ∫ ω, X i ω * steinSol z (∑ j, X j ω) ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (15 * ∫ ω, |X i ω| ^ 3 ∂P + 15 * γ * ∫ ω, X i ω ^ 2 ∂P) :=
        Finset.sum_le_sum fun i _ =>
          coord_stein_error_le hind hL3 hmean hvar hγ_pos hsmall.le hz i
    _ = 30 * γ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hvar]
        ring

/-- **1D Berry–Esseen inequality** (normalized variance) [Berry1941, Stein1972, Ross2011]:
if `X : ι → Ω → ℝ` is a finite family of mutually independent real random variables in `L³(P)` on a
probability space with `∫ ω, X i ω ∂P = 0` for all `i` and `∑ i, ∫ ω, X i ω ^ 2 ∂P = 1`, then for
every `z : ℝ`,
`|P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) z| ≤ 30 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P`.

The explicit constant `30` is non-optimal, and the bound is proved via Stein's method
[Stein1972, Ross2011]. -/
theorem berryEsseen_sum {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hL3 : ∀ i, MemLp (X i) 3 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∑ i, ∫ ω, X i ω ^ 2 ∂P = 1) (z : ℝ) :
    |P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      30 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  rcases le_or_gt 0 z with hz | hz
  · exact berryEsseen_sum_nonneg hind hL3 hmean hvar hz
  let Y : ι → Ω → ℝ := fun i ω => -X i ω
  let A : ℕ → Set Ω := fun k => {ω | ∑ i, Y i ω ≤ -z - ((k : ℝ) + 1)⁻¹}
  have hA_mono : Monotone A := fun k m hkm ω hω => by
    change ∑ i, Y i ω ≤ -z - ((m : ℝ) + 1)⁻¹
    change ∑ i, Y i ω ≤ -z - ((k : ℝ) + 1)⁻¹ at hω
    have hinv : ((m : ℝ) + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
    linarith
  have hA_union : (⋃ k, A k) = {ω | ∑ i, X i ω ≤ z}ᶜ := by
    ext ω
    simp only [A, Y, Finset.sum_neg_distrib, mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_le]
    refine ⟨fun ⟨k, hk⟩ => by
      linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity], fun hlt => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    rw [one_div] at hk
    exact ⟨k, by linarith⟩
  have hP_tend : Tendsto (fun k => P.real (A k)) atTop (𝓝 (P.real {ω | ∑ i, X i ω ≤ z}ᶜ)) := by
    rw [← hA_union]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hA_mono)
  have hW_m : AEMeasurable (fun ω => ∑ i, X i ω) P :=
    (memLp_finsetSum Finset.univ fun i _ => hL3 i).aemeasurable
  have hcompl : P.real {ω | ∑ i, X i ω ≤ z}ᶜ = 1 - P.real {ω | ∑ i, X i ω ≤ z} :=
    probReal_compl_eq_one_sub₀ (hW_m.nullMeasurable measurableSet_Iic)
  have hinv_tend : Tendsto (fun k : ℕ => -z - ((k : ℝ) + 1)⁻¹) atTop (𝓝 (-z)) := by
    simpa only [one_div, sub_zero] using
      (tendsto_const_nhds (x := -z)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hΦ_tend : Tendsto (fun k : ℕ => cdf (gaussianReal 0 1) (-z - ((k : ℝ) + 1)⁻¹)) atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) z)) := by
    rw [← cdf_gaussianReal_neg one_ne_zero z]
    exact ((continuous_cdf_gaussianReal 0 one_ne_zero).tendsto (-z)).comp hinv_tend
  have hdiff_tend : Tendsto
      (fun k : ℕ => |P.real (A k) - cdf (gaussianReal 0 1) (-z - ((k : ℝ) + 1)⁻¹)|) atTop
      (𝓝 |P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) z|) := by
    rw [show |P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) z| =
        |(1 - P.real {ω | ∑ i, X i ω ≤ z}) - (1 - cdf (gaussianReal 0 1) z)| by
      rw [show (1 - P.real {ω | ∑ i, X i ω ≤ z}) - (1 - cdf (gaussianReal 0 1) z) =
        -(P.real {ω | ∑ i, X i ω ≤ z} - cdf (gaussianReal 0 1) z) by ring, abs_neg], ← hcompl]
    exact (hP_tend.sub hΦ_tend).abs
  refine le_of_tendsto hdiff_tend ?_
  have hY_ind : iIndepFun Y P := hind.comp (fun _ => Neg.neg) (fun _ => measurable_neg)
  filter_upwards [hinv_tend.eventually (le_mem_nhds (neg_pos.2 hz))] with k hk
  simpa only [Y, abs_neg] using berryEsseen_sum_nonneg hY_ind (fun i => (hL3 i).neg)
    (fun i => by simp [Y, integral_neg, hmean i]) (by simpa only [Y, neg_sq] using hvar) hk

/-- **1D Berry–Esseen inequality** (general positive variance) [Berry1941, Stein1972, Ross2011]:
if `X : ι → Ω → ℝ` is a finite family of mutually independent mean-zero real random variables in
`L³(P)` with positive total variance `V = ∑ i, ∫ ω, X i ω ^ 2 ∂P > 0`, then for every `z : ℝ`,
`|P.real {ω | ∑ i, X i ω ≤ z * √V} - cdf (gaussianReal 0 1) z| ≤
  30 * (∑ i, ∫ ω, |X i ω| ^ 3 ∂P) / V ^ (3 / 2 : ℝ)`. -/
theorem berryEsseen_sum_of_pos {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hL3 : ∀ i, MemLp (X i) 3 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : 0 < ∑ i, ∫ ω, X i ω ^ 2 ∂P) (z : ℝ) :
    |P.real {ω | ∑ i, X i ω ≤ z * √(∑ i, ∫ ω, X i ω ^ 2 ∂P)} - cdf (gaussianReal 0 1) z| ≤
      30 * (∑ i, ∫ ω, |X i ω| ^ 3 ∂P) / (∑ i, ∫ ω, X i ω ^ 2 ∂P) ^ (3 / 2 : ℝ) := by
  set V : ℝ := ∑ i, ∫ ω, X i ω ^ 2 ∂P
  set σ : ℝ := √V
  have hσ : 0 < σ := Real.sqrt_pos.2 hvar
  let Y : ι → Ω → ℝ := fun i ω => σ⁻¹ * X i ω
  have hY_ind : iIndepFun Y P := hind.comp (fun _ => (σ⁻¹ * ·)) (fun _ => measurable_const_mul _)
  have hbe := berryEsseen_sum hY_ind (fun i => (hL3 i).const_mul σ⁻¹)
    (fun i => by simp [Y, integral_const_mul, hmean i])
    (by
      simp_rw [Y, mul_pow, integral_const_mul, ← Finset.mul_sum, inv_pow, σ, Real.sq_sqrt hvar.le]
      exact inv_mul_cancel₀ hvar.ne') z
  have hset : {ω | ∑ i, Y i ω ≤ z} = {ω | ∑ i, X i ω ≤ z * σ} := by
    ext ω
    simp only [mem_ofPred_eq, Y, ← Finset.mul_sum]
    rw [inv_mul_eq_div, div_le_iff₀ hσ]
  have hpow : σ ^ 3 = V ^ (3 / 2 : ℝ) := by
    rw [show σ = V ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow V,
      ← Real.rpow_natCast, ← Real.rpow_mul hvar.le]
    norm_num
  rw [hset] at hbe
  refine hbe.trans_eq ?_
  simp_rw [Y, abs_mul, abs_of_pos (inv_pos.2 hσ), mul_pow, integral_const_mul, ← Finset.mul_sum,
    inv_pow, hpow]
  ring

/-! ### Non-vacuity and concrete-regime witnesses -/

/-- Non-vacuity witness on an asymmetric, non-Rademacher 2-point distribution (`-1` with probability
`2 / 3`, `2` with probability `1 / 3`): summing `20000` independent copies gives `V = 40000`,
`√V = 200`, and Kolmogorov error at most `1 / 4 < 1` from both `berryEsseen_sum_of_pos` and
`berryEsseen_sum`. -/
private example (z : ℝ) :
    let μ₀ : Measure ℝ := (2 / 3 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 3 : ℝ≥0∞) • Measure.dirac 2
    let P : Measure (Fin 20000 → ℝ) := Measure.pi fun _ => μ₀
    |P.real {ω | ∑ i : Fin 20000, ω i ≤ z * 200} - cdf (gaussianReal 0 1) z| ≤ 1 / 4 ∧
      |P.real {ω | ∑ i : Fin 20000, (200 : ℝ)⁻¹ * ω i ≤ z} - cdf (gaussianReal 0 1) z| ≤ 1 / 4 := by
  intro μ₀ P
  have : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, ← ENNReal.add_div]
    rw [show (2 : ℝ≥0∞) + 1 = 3 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hint (i : Fin 20000) (g : ℝ → ℝ) (hg : Measurable g) :
      ∫ ω, g (ω i) ∂P = (2 / 3 : ℝ) * g (-1) + (1 / 3 : ℝ) * g 2 := by
    rw [(integral_map (μ := P) (measurable_pi_apply i).aemeasurable
        hg.aestronglyMeasurable).symm, (measurePreserving_eval _ i).map_eq]
    dsimp only [μ₀]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hg.stronglyMeasurable, integral_dirac' _ _ hg.stronglyMeasurable]
    simp [ENNReal.toReal_div]
  have hmem0 : MemLp id 3 μ₀ := MemLp.of_bound aestronglyMeasurable_id 2 <| by
    dsimp only [μ₀]
    rw [ae_iff, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, id, Real.norm_eq_abs, not_le,
      Measure.dirac_apply' _ (measurableSet_lt measurable_const continuous_abs.measurable)]
    simp [Set.indicator]
  have hind : iIndepFun (fun (i : Fin 20000) (ω : Fin 20000 → ℝ) => ω i) P :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hL3 (i : Fin 20000) : MemLp (fun ω : Fin 20000 → ℝ => ω i) 3 P :=
    hmem0.comp_measurePreserving (measurePreserving_eval _ i)
  have hmean (i : Fin 20000) : ∫ ω, ω i ∂P = 0 := by
    simp [hint i (fun x => x) measurable_id]
    norm_num
  have hsq (i : Fin 20000) : ∫ ω, ω i ^ 2 ∂P = 2 := by
    simp [hint i (fun x => x ^ 2) (continuous_pow 2).measurable]
    norm_num
  have hcube (i : Fin 20000) : ∫ ω, |ω i| ^ 3 ∂P = 10 / 3 := by
    simp [hint i (fun x => |x| ^ 3) (continuous_abs.pow 3).measurable]
    norm_num
  constructor
  · have h := berryEsseen_sum_of_pos hind hL3 hmean (by simp [hsq]) z
    simp only [hsq, hcube, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    norm_num at h
    rw [show √(40000 : ℝ) = 200 from (Real.sqrt_eq_iff_eq_sq (by norm_num)
        (by norm_num)).2 (by norm_num)] at h
    exact h
  · have hY_ind : iIndepFun (fun (i : Fin 20000) (ω : Fin 20000 → ℝ) => (200 : ℝ)⁻¹ * ω i) P :=
      hind.comp (fun _ => ((200 : ℝ)⁻¹ * ·)) (fun _ => measurable_const_mul _)
    refine (berryEsseen_sum hY_ind (fun i => (hL3 i).const_mul (200 : ℝ)⁻¹)
      (fun i => by simp [integral_const_mul, hmean i])
      (by
        simp [mul_pow, integral_const_mul, hsq]
        norm_num) z).trans_eq ?_
    simp only [abs_mul, abs_of_pos (show (0 : ℝ) < (200 : ℝ)⁻¹ by norm_num), mul_pow,
      integral_const_mul, hcube, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

end Cslib.ForMathlib.Probability
