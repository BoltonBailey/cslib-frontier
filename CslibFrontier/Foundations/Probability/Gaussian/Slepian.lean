/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Probability/Distributions/Gaussian/`
-- `Slepian.lean`)

public import CslibFrontier.Foundations.Probability.Gaussian.CDF
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.QuadrantDeriv
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Slepian's orthant inequality and equicorrelated Gaussian straddling bounds

Let `u₁, …, u_k` and `v₁, …, v_k` be families of unit vectors in Euclidean spaces such that
`⟪v_i, v_j⟫ ≤ ⟪u_i, u_j⟫` for all `i ≠ j`. **Slepian's orthant inequality** [LedouxTalagrand1991,
Corollary 3.12] [Vershynin2018, Section 7.2] states that standard Gaussian projections onto the
more positively correlated family are at least as likely to lie simultaneously in any lower
orthant `{x | ∀ i, x_i ≤ t_i}` (`le_measureReal_forall_inner_le_of_le_inner`), and by negation
also in any upper orthant `{x | ∀ i, t_i ≤ x_i}`. Consequently, `u₁, …, u_k` straddle a scalar
threshold `t` with probability at most that of `v₁, …, v_k`.

Comparing a family whose pairwise inner products are all at least `ρ ∈ (0, 1)` against `k`
equicorrelated unit vectors `Z_i = √ρ W_0 + √(1 - ρ) W_i`, and differentiating the conditional
non-straddling integral in `t` via bivariate Gaussian density symmetry
(`ProbabilityTheory.gaussianPDFReal_mul_gaussianPDFReal_comm`), shows that the equicorrelated
straddling probability is maximized at threshold `t = 0` (`measureReal_straddlesOn_le_equicorr`):

`equicorrStraddle k ρ = 1 - ∫ z, φ(z) (Φ(-√ρ z / √(1 - ρ)) ^ k + (1 - Φ(-√ρ z / √(1 - ρ))) ^ k)`.

For `k = 3`, a non-zero triple straddles `0` if and only if `4` of its `6` ordered pairs differ in
sign, so Sheppard's formula [Sheppard1899] gives `equicorrStraddle 3 ρ = (3 / (2π)) arccos ρ`
(`equicorrStraddle_three`), which in turn evaluates the quadratic centered-cdf moment
`∫_{z > 0} φ(z) (Φ(γ z) - 1/2) ^ 2` in closed form (`two_mul_integral_Ioi_cdf_sub_half_sq`).
Together with alternating Taylor bounds for `exp (-u)` and Gordon's rational Mill's-ratio tail
lower bound `(B / (B² + 1)) φ(B) ≤ 1 - Φ(B)` (`div_sq_add_one_mul_gaussianPDFReal_le`, proved
self-contained here; cf. [Vershynin2018, Proposition 2.1.2], which records the weaker
`(1 / B - 1 / B³) φ(B)` bound for `B > 1`), this yields rational upper bounds on
`equicorrStraddle k ρ` for `k ∈ {4, 5, 6, 7}` (`equicorrStraddle_le_of_poly`).

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.equicorrStraddle`: the threshold-`0` straddling probability of
  `k` equicorrelated standard Gaussians with pairwise correlation `ρ`.
* `Cslib.ForMathlib.ProbabilityTheory.qPolyMul`, `Cslib.ForMathlib.ProbabilityTheory.qPolyPow`,
  `Cslib.ForMathlib.ProbabilityTheory.qIntOdd`,
  `Cslib.ForMathlib.ProbabilityTheory.qEquicorrUpperCert`: rational polynomial arithmetic for
  certifying even-power Gaussian cdf integrals.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.le_measureReal_forall_inner_le_of_le_inner`: Slepian's
  orthant comparison.
* `Cslib.ForMathlib.ProbabilityTheory.measureReal_straddlesOn_le_equicorr`: straddling probability
  bound by `equicorrStraddle s.card ρ` uniformly over all thresholds `t : ℝ`.
* `Cslib.ForMathlib.ProbabilityTheory.continuousAt_equicorrStraddle`: continuity of
  `equicorrStraddle k` on `(0, 1)`.
* `Cslib.ForMathlib.ProbabilityTheory.equicorrStraddle_three`:
  `equicorrStraddle 3 ρ = 3 / (2 * π) * arccos ρ`.
* `Cslib.ForMathlib.ProbabilityTheory.equicorrStraddle_le_of_poly`: rational polynomial + tail
  upper bound on `equicorrStraddle k ρ` for `k ∈ {4, 5, 6, 7}`.

## References

* [M. Ledoux, M. Talagrand, *Probability in Banach Spaces*][LedouxTalagrand1991]
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018]
* [W. F. Sheppard, *On the application of the theory of error to cases of normal distribution
  and normal correlation*][Sheppard1899]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

open MeasureTheory Real Set Filter ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace Interval

namespace Cslib.ForMathlib.ProbabilityTheory

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1

/-! ### Multivariate Gaussian integration by parts and Slepian's orthant inequality -/

section OrthantComparison

/-- Coordinatewise Stein integration by parts under the standard product Gaussian measure:
`E[z_i g(z)] = E[∂_i g(z)]`. -/
private theorem integral_mul_pi_gaussianReal {α : Type*} [Fintype α] [DecidableEq α] (i : α)
    {g g' : (α → ℝ) → ℝ}
    (hg : ∀ z, HasDerivAt (fun x => g (Function.update z i x)) (g' z) (z i))
    (hgi : Integrable g (Measure.pi fun _ : α => gaussianReal 0 1))
    (hzg : Integrable (fun z => z i * g z) (Measure.pi fun _ : α => gaussianReal 0 1))
    (hg' : Integrable g' (Measure.pi fun _ : α => gaussianReal 0 1)) :
    ∫ z, z i * g z ∂Measure.pi (fun _ : α => gaussianReal 0 1) =
      ∫ z, g' z ∂Measure.pi (fun _ : α => gaussianReal 0 1) := by
  rw [← integral_integral_update _ hzg i, ← integral_integral_update _ hg' i]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_update _ hgi i, ae_integrable_update _ hzg i,
    ae_integrable_update _ hg' i] with z h₁ h₂ h₃
  simpa only [Function.update_self, sub_zero, NNReal.coe_one, one_mul] using
    integral_sub_mul_gaussianReal (μ := 0) (v := 1)
      (fun x => by
        simpa only [Function.update_idem, Function.update_self] using hg (Function.update z i x))
      h₁ (h₂.congr (ae_of_all _ fun _ => by simp)) h₃

private theorem abs_gaussianPDFReal_le_one (x : ℝ) : |φ x| ≤ 1 := by
  rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  refine (gaussianPDFReal_le 0 1 x).trans ?_
  simpa only [NNReal.coe_one, mul_one] using
    inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [two_le_pi]))

private theorem gaussianPDFReal_zero_neg (x : ℝ) : φ (-x) = φ x := by
  simp [gaussianPDFReal_def]

private theorem abs_cdf_le_one (x : ℝ) : |Φ x| ≤ 1 :=
  (abs_of_nonneg (cdf_nonneg _ x)).trans_le (cdf_le_one _ x)

private theorem prod_cdf_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ ∏ i ∈ s, Φ (f i) :=
  Finset.prod_nonneg fun i _ => cdf_nonneg (gaussianReal 0 1) (f i)

private theorem prod_cdf_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, Φ (f i) ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => cdf_nonneg _ (f i)) fun i _ => cdf_le_one _ (f i)

private theorem abs_prod_cdf_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∏ i ∈ s, Φ (f i)| ≤ 1 :=
  (abs_of_nonneg (prod_cdf_nonneg s f)).trans_le (prod_cdf_le_one s f)

/-- Powers of the standard Gaussian cdf and of its complement lie in `[0, 1]`. -/
private theorem cdf_pow_mem_Icc (x : ℝ) (k : ℕ) :
    Φ x ^ k ∈ Icc 0 1 ∧ (1 - Φ x) ^ k ∈ Icc 0 1 :=
  ⟨⟨pow_nonneg (cdf_nonneg _ x) k, pow_le_one₀ (cdf_nonneg _ x) (cdf_le_one _ x)⟩,
    ⟨pow_nonneg (sub_nonneg.2 (cdf_le_one _ x)) k,
      pow_le_one₀ (sub_nonneg.2 (cdf_le_one _ x)) (sub_le_self _ (cdf_nonneg _ x))⟩⟩

private theorem abs_add_sub_le_two {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    |a + b| ≤ 2 ∧ |a - b| ≤ 2 :=
  ⟨abs_le.2 ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩,
    abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩⟩

private theorem integrable_abs_coord {α : Type*} [Fintype α] (γ : α) :
    Integrable (fun ω : α → ℝ => |ω γ|) (Measure.pi fun _ : α => gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : α => gaussianReal 0 1) γ).integrable_comp_of_integrable
    ((memLp_id_gaussianReal 1).integrable le_rfl).norm

private theorem ae_inner_ne {V : Type*} [Fintype V] {u : EuclideanSpace ℝ V} (hu : u ≠ 0)
    (c : ℝ) : ∀ᵐ ω ∂Measure.pi (fun _ : V => gaussianReal 0 1),
      ⟪u, WithLp.toLp 2 ω⟫ ≠ c := by
  rw [ae_iff]
  simp only [not_ne_iff]
  change (Measure.pi fun _ : V => gaussianReal 0 1)
    (WithLp.toLp 2 ⁻¹' ((fun x : EuclideanSpace ℝ V => ⟪u, x⟫) ⁻¹' {c})) = 0
  rw [(measurePreserving_toLp_pi_gaussianReal V).measure_preimage
    ((by fun_prop : Measurable fun x : EuclideanSpace ℝ V => ⟪u, x⟫)
      (measurableSet_singleton c)).nullMeasurableSet]
  exact nonpos_iff_eq_zero.1
    ((stdGaussian_inner_mem_le hu (measurableSet_singleton c)).trans (by simp))

/-- A linear form with coefficients in `[-1, 1]` is bounded by the `ℓ¹` norm. -/
private theorem abs_sum_mul_le_sum_abs {α : Type*} [Fintype α] {c : α → ℝ}
    (hc : ∀ γ, |c γ| ≤ 1) (ω : α → ℝ) : |∑ γ, c γ * ω γ| ≤ ∑ γ, |ω γ| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc γ))

/-- Stein's lemma for a linear form under the standard product Gaussian:
`E[(∑ γ, a γ z γ) g(z)] = E[∑ γ, a γ ∂_γ g(z)]`. -/
private theorem integral_sum_mul_mul_pi_gaussianReal {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℝ) {g : (α → ℝ) → ℝ} {g' : α → (α → ℝ) → ℝ}
    (hg : ∀ γ z, HasDerivAt (fun x => g (Function.update z γ x)) (g' γ z) (z γ))
    (hgi : Integrable g (Measure.pi fun _ : α => gaussianReal 0 1))
    (hzg : ∀ γ, Integrable (fun z => z γ * g z) (Measure.pi fun _ : α => gaussianReal 0 1))
    (hg' : ∀ γ, Integrable (g' γ) (Measure.pi fun _ : α => gaussianReal 0 1)) :
    ∫ z, (∑ γ, a γ * z γ) * g z ∂Measure.pi (fun _ : α => gaussianReal 0 1) =
      ∫ z, ∑ γ, a γ * g' γ z ∂Measure.pi (fun _ : α => gaussianReal 0 1) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun γ _ => (hzg γ).const_mul _,
    integral_finsetSum _ fun γ _ => (hg' γ).const_mul _]
  simp_rw [integral_const_mul, integral_mul_pi_gaussianReal _ (hg _) hgi (hzg _) (hg' _)]

/-- Derivative of a product of profiles `h j (s * (t j - x r j))` along a curve `x`. -/
private theorem hasDerivAt_prod_profile {κ : Type*} [Fintype κ] [DecidableEq κ]
    {h h' : κ → ℝ → ℝ} (hh : ∀ j y, HasDerivAt (h j) (h' j y) y) (s : ℝ) (t : κ → ℝ)
    {x : ℝ → κ → ℝ} {c : κ → ℝ} {r : ℝ} (hx : ∀ j, HasDerivAt (fun r => x r j) (c j) r) :
    HasDerivAt (fun r => ∏ j, h j (s * (t j - x r j)))
      (∑ j, -s * c j * h' j (s * (t j - x r j)) *
        ∏ l ∈ Finset.univ.erase j, h l (s * (t l - x r l))) r :=
  (HasDerivAt.fun_finsetProd fun j _ =>
    (hh j _).comp r (((hasDerivAt_const r (t j)).sub (hx j)).const_mul s)).congr_deriv <|
    Finset.sum_congr rfl fun _ _ => by
      simp only [smul_eq_mul, Function.comp_apply, Pi.sub_apply]
      ring

/-- The derivative from `hasDerivAt_prod_profile` is bounded by `∑ j, s |c j| |h' j|` when every
profile is bounded by `1`. -/
private theorem abs_sum_profile_deriv_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {h : κ → ℝ → ℝ} (hh : ∀ j y, |h j y| ≤ 1) {s : ℝ} (hs : 0 ≤ s) (c d y : κ → ℝ) :
    |∑ j, -s * c j * d j * ∏ l ∈ Finset.univ.erase j, h l (y l)| ≤ ∑ j, s * |c j| * |d j| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hs, Finset.abs_prod]
    exact mul_le_of_le_one_right (by positivity)
      (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => hh l _))

/-- Multivariate Stein / Kahane integration-by-parts identity for a linear form times a product of
smooth bounded profiles of linear forms under the standard product Gaussian:
`E[(∑ γ, a γ ω γ) ∏ j, ψ j (s * (t j - ∑ δ, b j δ ω δ))] =
  E[∑ j, -s * (∑ γ, a γ * b j γ) * ψ' j (...) * ∏ l ≠ j, ψ l (...)]`. -/
private theorem integral_linear_mul_prod_profile {α κ : Type*} [Fintype α]
    [Fintype κ] [DecidableEq κ] (a : α → ℝ) (b : κ → α → ℝ)
    (hb : ∀ j γ, |b j γ| ≤ 1) {ψ ψ' : κ → ℝ → ℝ}
    (hψ : ∀ j y, HasDerivAt (ψ j) (ψ' j y) y) (hψ'c : ∀ j, Continuous (ψ' j))
    (hψ_le : ∀ j y, |ψ j y| ≤ 1) (hψ'_le : ∀ j y, |ψ' j y| ≤ 1 + |y|)
    {s : ℝ} (hs : 0 ≤ s) (t : κ → ℝ) :
    ∫ ω, (∑ γ, a γ * ω γ) * ∏ j, ψ j (s * (t j - ∑ δ, b j δ * ω δ))
        ∂Measure.pi (fun _ : α => gaussianReal 0 1) =
      ∫ ω, ∑ j, -s * (∑ γ, a γ * b j γ) * ψ' j (s * (t j - ∑ δ, b j δ * ω δ)) *
        ∏ l ∈ Finset.univ.erase j, ψ l (s * (t l - ∑ δ, b l δ * ω δ))
        ∂Measure.pi (fun _ : α => gaussianReal 0 1) := by
  classical
  set P := Measure.pi fun _ : α => gaussianReal 0 1
  have hψc (j : κ) : Continuous (ψ j) :=
    continuous_iff_continuousAt.2 fun y => (hψ j y).continuousAt
  let G : (α → ℝ) → ℝ := fun ω => ∏ j, ψ j (s * (t j - ∑ δ, b j δ * ω δ))
  let dG : α → (α → ℝ) → ℝ := fun γ ω =>
    ∑ j, -s * b j γ * ψ' j (s * (t j - ∑ δ, b j δ * ω δ)) *
      ∏ l ∈ Finset.univ.erase j, ψ l (s * (t l - ∑ δ, b l δ * ω δ))
  have hdG (γ : α) (ω : α → ℝ) :
      HasDerivAt (fun x => G (Function.update ω γ x)) (dG γ ω) (ω γ) := by
    have hlin (k : κ) :
        HasDerivAt (fun x => ∑ δ, b k δ * Function.update ω γ x δ) (b k γ) (ω γ) := by
      simp only [Finset.sum_apply_update_of_mem (Finset.mem_univ γ) (fun δ y => b k δ * y) ω]
      exact (((hasDerivAt_id' (ω γ)).const_mul (b k γ)).add_const _).congr_deriv (mul_one _)
    simpa only [Function.update_eq_self] using hasDerivAt_prod_profile hψ s t hlin
  have hG_le (ω : α → ℝ) : |G ω| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hψ_le j _
  have hdG_int (γ : α) : Integrable (dG γ) P := by
    refine ((integrable_const (Fintype.card κ * s + s * (s * ∑ j, |t j|))).add
      ((integrable_finsetSum Finset.univ fun δ _ => integrable_abs_coord δ).const_mul
        (Fintype.card κ * (s * s)))).mono' (by fun_prop : Continuous (dG γ)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        refine (abs_sum_profile_deriv_le hψ_le hs _ _ _).trans ?_
        calc _ ≤ ∑ j, s * 1 * (1 + s * (|t j| + ∑ δ, |ω δ|)) := Finset.sum_le_sum fun j _ => by
              gcongr
              · exact hb j γ
              · refine (hψ'_le j _).trans ?_
                rw [abs_mul, abs_of_nonneg hs]
                gcongr
                exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_mul_le_sum_abs (hb j) ω))
          _ = _ := by sum_ring [Pi.add_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [integral_sum_mul_mul_pi_gaussianReal a hdG
    (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ hG_le))
    (fun γ => (integrable_abs_coord γ).mono' (by fun_prop) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hG_le ω)))
    hdG_int]
  exact integral_congr_ae (ae_of_all _ fun ω => by sum_ring [dG])

/-- **Kahane–Stein nonnegativity of the mollified orthant derivative**: if linear Gaussian forms
`W_i = ∑_γ b_{i,γ} ω_γ` and `W'_i = ∑_γ a_{i,γ} ω_γ` (`|a_{i,γ}|, |b_{i,γ}| ≤ 1`) satisfy
`Cov(W'_i, W_i) = 0` and `0 ≤ Cov(W'_i, W_j)` for all `i ≠ j`, then the expected directional
derivative of `∏_i Φ(s(t_i - W_i))` is nonnegative. -/
private theorem integral_mollified_orthant_deriv_nonneg {α κ : Type*} [Fintype α] [Fintype κ]
    [DecidableEq κ] (a b : κ → α → ℝ)
    (ha : ∀ i γ, |a i γ| ≤ 1) (hb : ∀ i γ, |b i γ| ≤ 1)
    (hdiag : ∀ i, ∑ γ, a i γ * b i γ = 0)
    (hoff : ∀ i j, i ≠ j → 0 ≤ ∑ γ, a i γ * b j γ)
    (t : κ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ ∫ ω, ∑ i, -s * (∑ γ, a i γ * ω γ) * φ (s * (t i - ∑ γ, b i γ * ω γ)) *
        ∏ j ∈ Finset.univ.erase i, Φ (s * (t j - ∑ γ, b j γ * ω γ))
      ∂Measure.pi (fun _ : α => gaussianReal 0 1) := by
  set P := Measure.pi fun _ : α => gaussianReal 0 1
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  let ψ (i : κ) : κ → ℝ → ℝ := Function.update (fun _ => Φ) i φ
  let ψ' (i : κ) : κ → ℝ → ℝ := Function.update (fun _ => φ) i fun y => -y * φ y
  have hψ (i j : κ) (y : ℝ) : HasDerivAt (ψ i j) (ψ' i j y) y := by
    rcases eq_or_ne j i with rfl | h
    · simpa [ψ, ψ'] using hasDerivAt_gaussianPDFReal 0 1 y
    · simpa [ψ, ψ', h] using hasDerivAt_cdf_gaussianReal 0 one_ne_zero y
  have hψ_mem (i j : κ) (y : ℝ) : 0 ≤ ψ i j y ∧ |ψ i j y| ≤ 1 := by
    simp only [ψ, Function.update_apply]
    split_ifs
    exacts [⟨gaussianPDFReal_nonneg 0 1 y, abs_gaussianPDFReal_le_one y⟩,
      ⟨cdf_nonneg _ y, abs_cdf_le_one y⟩]
  have hψ'_le (i j : κ) (y : ℝ) : |ψ' i j y| ≤ 1 + |y| := by
    have := abs_gaussianPDFReal_le_one y
    simp only [ψ', Function.update_apply]
    split_ifs
    · rw [abs_mul, abs_neg]
      nlinarith [abs_nonneg y, abs_nonneg (φ y)]
    · linarith [abs_nonneg y]
  have hψ'c (i j : κ) : Continuous (ψ' i j) := by
    simp only [ψ', Function.update_apply]
    split_ifs <;> fun_prop
  have hψc (i j : κ) : Continuous (ψ i j) :=
    continuous_iff_continuousAt.2 fun y => (hψ i j y).continuousAt
  have hrew (ω : α → ℝ) :
      (∑ i, -s * (∑ γ, a i γ * ω γ) * φ (s * (t i - ∑ γ, b i γ * ω γ)) *
          ∏ j ∈ Finset.univ.erase i, Φ (s * (t j - ∑ γ, b j γ * ω γ))) =
        ∑ i, -s * ((∑ γ, a i γ * ω γ) * ∏ j, ψ i j (s * (t j - ∑ γ, b j γ * ω γ))) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.prod_apply_update_of_mem (Finset.mem_univ i)
        (fun j (h : ℝ → ℝ) => h (s * (t j - ∑ γ, b j γ * ω γ))) (fun _ => Φ) φ]
      ring
  rw [integral_congr_ae (ae_of_all _ hrew), integral_finsetSum _ fun i _ =>
    ((integrable_finsetSum _ fun γ _ => integrable_abs_coord γ).mono' (by fun_prop)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => (hψ_mem i j _).2)).trans
          (abs_sum_mul_le_sum_abs (ha i) ω))).const_mul _]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [integral_const_mul,
    integral_linear_mul_prod_profile (a i) b hb (hψ i) (hψ'c i)
      (fun j y => (hψ_mem i j y).2) (hψ'_le i) hs t, ← integral_const_mul]
  refine integral_nonneg fun ω => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag j]
  have hcov := hoff i j (Ne.symm hji)
  have hφj := gaussianPDFReal_nonneg 0 1 (s * (t j - ∑ γ, b j γ * ω γ))
  have hpr := Finset.prod_nonneg (s := Finset.univ.erase j) fun l _ =>
    (hψ_mem i l (s * (t l - ∑ γ, b l γ * ω γ))).1
  simp only [ψ', Function.update_of_ne hji, neg_mul, mul_neg, neg_neg]
  positivity

/-- Smooth mollified orthant comparison at smoothing scale `s > 0` via Kahane's interpolation
`W i τ = cos τ ⟪v i, ω_V'⟫ + sin τ ⟪u i, ω_V⟫`: by Gaussian integration by parts the derivative
of the mollified orthant probability along `τ ∈ [0, π / 2]` is a sum over `i ≠ j` of
`sin τ cos τ (⟪u i, u j⟫ - ⟪v i, v j⟫)` times nonnegative mixed partials. -/
private theorem mollified_orthant_le {V V' κ : Type*} [Fintype V] [Fintype V'] [Fintype κ]
    {u : κ → EuclideanSpace ℝ V} {v : κ → EuclideanSpace ℝ V'}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (huv : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ ⟪u i, u j⟫) (t : κ → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ ω, ∏ i, Φ (s * (t i - ⟪v i, WithLp.toLp 2 (ω ∘ Sum.inl)⟫))
        ∂Measure.pi (fun _ : V' ⊕ V => gaussianReal 0 1) ≤
      ∫ ω, ∏ i, Φ (s * (t i - ⟪u i, WithLp.toLp 2 (ω ∘ Sum.inr)⟫))
        ∂Measure.pi (fun _ : V' ⊕ V => gaussianReal 0 1) := by
  classical
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  set α := V' ⊕ V
  set P := Measure.pi fun _ : α => gaussianReal 0 1
  let bCoeff (i : κ) (τ : ℝ) : α → ℝ :=
    Sum.elim (fun x => cos τ * v i x) (fun x => sin τ * u i x)
  let aCoeff (i : κ) (τ : ℝ) : α → ℝ :=
    Sum.elim (fun x => -sin τ * v i x) (fun x => cos τ * u i x)
  let W (i : κ) (τ : ℝ) (ω : α → ℝ) : ℝ := ∑ γ, bCoeff i τ γ * ω γ
  let W' (i : κ) (τ : ℝ) (ω : α → ℝ) : ℝ := ∑ γ, aCoeff i τ γ * ω γ
  have hW0 (i : κ) (ω : α → ℝ) : W i 0 ω = ⟪v i, WithLp.toLp 2 (ω ∘ Sum.inl)⟫ := by
    simp [W, α, Fintype.sum_sum_type, bCoeff, PiLp.inner_apply, mul_comm]
  have hWpi (i : κ) (ω : α → ℝ) : W i (π / 2) ω = ⟪u i, WithLp.toLp 2 (ω ∘ Sum.inr)⟫ := by
    simp [W, α, Fintype.sum_sum_type, bCoeff, PiLp.inner_apply, mul_comm]
  have hdot_off (i j : κ) (τ : ℝ) :
      ∑ γ, aCoeff i τ γ * bCoeff j τ γ = sin τ * cos τ * (⟪u i, u j⟫ - ⟪v i, v j⟫) := by
    sum_ring [α, Fintype.sum_sum_type, aCoeff, bCoeff, Sum.elim_inl, Sum.elim_inr,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hb_abs (i : κ) (τ : ℝ) (γ : α) : |bCoeff i τ γ| ≤ 1 := by
    rcases γ with x | x
    · exact (abs_mul _ _).trans_le <|
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one τ)).trans
          ((PiLp.norm_apply_le (v i) x).trans_eq (hv i))
    · exact (abs_mul _ _).trans_le <|
        (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one τ)).trans
          ((PiLp.norm_apply_le (u i) x).trans_eq (hu i))
  have ha_abs (i : κ) (τ : ℝ) (γ : α) : |aCoeff i τ γ| ≤ 1 :=
    (by rcases γ with x | x <;> simp [aCoeff, bCoeff, cos_add_pi_div_two, sin_add_pi_div_two] :
      aCoeff i τ γ = bCoeff i (τ + π / 2) γ) ▸ hb_abs i (τ + π / 2) γ
  let F (τ : ℝ) (ω : α → ℝ) : ℝ := ∏ i, Φ (s * (t i - W i τ ω))
  let F' (τ : ℝ) (ω : α → ℝ) : ℝ :=
    ∑ i, -s * W' i τ ω * φ (s * (t i - W i τ ω)) *
      ∏ j ∈ Finset.univ.erase i, Φ (s * (t j - W j τ ω))
  let Ψ (τ : ℝ) : ℝ := ∫ ω, F τ ω ∂P
  have hΨ_deriv (τ : ℝ) : HasDerivAt Ψ (∫ ω, F' τ ω ∂P) τ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds τ one_pos)
      (Eventually.of_forall fun τ => (by fun_prop : Continuous (F τ)).aestronglyMeasurable)
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ => abs_prod_cdf_le_one _ _))
      (by fun_prop : Continuous (F' τ)).aestronglyMeasurable
      (ae_of_all _ fun ω r _ => by
        rw [Real.norm_eq_abs]
        refine (abs_sum_profile_deriv_le (fun _ => abs_cdf_le_one) hs.le _ _ _).trans ?_
        calc _ ≤ ∑ _i : κ, s * (∑ γ, |ω γ|) * 1 := Finset.sum_le_sum fun i _ => by
              gcongr
              exacts [abs_sum_mul_le_sum_abs (ha_abs i r) ω, abs_gaussianPDFReal_le_one _]
          _ = (Fintype.card κ * s) * ∑ γ, |ω γ| := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      ((integrable_finsetSum Finset.univ fun γ _ => integrable_abs_coord γ).const_mul
        (Fintype.card κ * s))
      (ae_of_all _ fun ω r _ => hasDerivAt_prod_profile
        (fun _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero) s t fun i =>
        HasDerivAt.fun_sum fun γ _ => by
          rcases γ with x | x
          · simpa [aCoeff, bCoeff] using ((hasDerivAt_cos r).mul_const _).mul_const _
          · simpa [aCoeff, bCoeff] using ((hasDerivAt_sin r).mul_const _).mul_const _)).2
  suffices Ψ 0 ≤ Ψ (π / 2) by simpa only [Ψ, F, hW0, hWpi] using this
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (π / 2))
    (fun τ _ => (hΨ_deriv τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hΨ_deriv τ).hasDerivWithinAt) (fun τ hτ => ?_)
    ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  rw [interior_Icc] at hτ
  have hsin : 0 ≤ sin τ := sin_nonneg_of_nonneg_of_le_pi hτ.1.le (by linarith [hτ.2, pi_pos])
  have hcos : 0 ≤ cos τ := cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1, pi_pos], hτ.2.le⟩
  exact integral_mollified_orthant_deriv_nonneg (fun i => aCoeff i τ) (fun i => bCoeff i τ)
    (fun i => ha_abs i τ) (fun i => hb_abs i τ)
    (fun i => by
      rw [hdot_off, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv]
      ring)
    (fun i j hij => by
      rw [hdot_off]
      have := sub_nonneg.2 (huv i j hij)
      positivity)
    t hs.le

/-- Pointwise convergence of the smooth orthant mollifier outside hyperplanes `{⟪u i, ω⟫ = t i}`. -/
private theorem tendsto_mollified_orthant {V κ : Type*} [Fintype V] [Fintype κ]
    (u : κ → EuclideanSpace ℝ V) (hu : ∀ i, u i ≠ 0) (t : κ → ℝ) :
    Tendsto (fun m : ℕ => ∫ ω, ∏ i, Φ (((m : ℝ) + 1) * (t i - ⟪u i, WithLp.toLp 2 ω⟫))
        ∂Measure.pi (fun _ : V => gaussianReal 0 1))
      atTop
      (nhds ((Measure.pi fun _ : V => gaussianReal 0 1).real
        {ω | ∀ i, ⟪u i, WithLp.toLp 2 ω⟫ ≤ t i})) := by
  set P := Measure.pi fun _ : V => gaussianReal 0 1
  set S : Set (V → ℝ) := {ω | ∀ i, ⟪u i, WithLp.toLp 2 ω⟫ ≤ t i}
  have hSm : MeasurableSet S := by
    rw [show S = ⋂ i : κ, {ω | ⟪u i, WithLp.toLp 2 ω⟫ ≤ t i} from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator_one hSm]
  have hae : ∀ᵐ ω ∂P, ∀ i : κ, ⟪u i, WithLp.toLp 2 ω⟫ ≠ t i :=
    eventually_all.mpr fun i => ae_inner_ne (hu i) (t i)
  have := continuous_cdf_gaussianReal 0 one_ne_zero
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun _ => (by fun_prop : Continuous _).aestronglyMeasurable) (integrable_const 1)
    (fun _ => ae_of_all _ fun _ => abs_prod_cdf_le_one _ _) (hae.mono fun ω hne => ?_)
  by_cases hω : ω ∈ S
  · rw [indicator_of_mem hω, Pi.one_apply]
    simpa using tendsto_finsetProd Finset.univ fun i _ =>
      (tendsto_cdf_atTop (gaussianReal 0 1)).comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (sub_pos.mpr (lt_of_le_of_ne (hω i) (hne i))))
  · rw [indicator_of_notMem hω]
    obtain ⟨i₀, hi₀⟩ : ∃ i, t i < ⟪u i, WithLp.toLp 2 ω⟫ := by simpa [S] using hω
    refine squeeze_zero (fun _ => prod_cdf_nonneg _ _) (fun _ => ?_)
      ((tendsto_cdf_atBot (gaussianReal 0 1)).comp
        ((tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const_of_neg (sub_neg.mpr hi₀)))
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    exact mul_le_of_le_one_right (cdf_nonneg _ _) (prod_cdf_le_one _ _)

/-- **Slepian's orthant inequality** [LedouxTalagrand1991, Corollary 3.12]
[Vershynin2018, Section 7.2]: if `u` and `v` are finite families of unit vectors with
`⟪v i, v j⟫ ≤ ⟪u i, u j⟫` for all `i ≠ j`, then standard Gaussian projections onto `u` are at
least as likely to lie simultaneously in any lower orthant `{x | ∀ i, x i ≤ t i}`. -/
theorem le_measureReal_forall_inner_le_of_le_inner {V V' κ : Type*} [Fintype V] [Fintype V']
    [Finite κ] {u : κ → EuclideanSpace ℝ V} {v : κ → EuclideanSpace ℝ V'}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (huv : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ ⟪u i, u j⟫) (t : κ → ℝ) :
    (Measure.pi fun _ : V' => gaussianReal 0 1).real {ω' | ∀ i, ⟪v i, WithLp.toLp 2 ω'⟫ ≤ t i} ≤
      (Measure.pi fun _ : V => gaussianReal 0 1).real {ω | ∀ i, ⟪u i, WithLp.toLp 2 ω⟫ ≤ t i} := by
  let _ := Fintype.ofFinite κ
  have := continuous_cdf_gaussianReal 0 one_ne_zero
  have hmp_l : MeasurePreserving (fun ω : V' ⊕ V → ℝ => ω ∘ Sum.inl)
      (Measure.pi fun _ : V' ⊕ V => gaussianReal 0 1)
      (Measure.pi fun _ : V' => gaussianReal 0 1) :=
    measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi _)
  have hmp_r : MeasurePreserving (fun ω : V' ⊕ V → ℝ => ω ∘ Sum.inr)
      (Measure.pi fun _ : V' ⊕ V => gaussianReal 0 1)
      (Measure.pi fun _ : V => gaussianReal 0 1) :=
    measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi _)
  exact le_of_tendsto_of_tendsto
    (tendsto_mollified_orthant v (fun i h => by simpa [h] using hv i) t)
    (tendsto_mollified_orthant u (fun i h => by simpa [h] using hu i) t)
    (Eventually.of_forall fun m => by
      dsimp only
      rw [← hmp_l.map_eq, ← hmp_r.map_eq,
        integral_map hmp_l.measurable.aemeasurable
          (hmp_l.map_eq.symm ▸ (by fun_prop : Continuous _).aestronglyMeasurable),
        integral_map hmp_r.measurable.aemeasurable
          (hmp_r.map_eq.symm ▸ (by fun_prop : Continuous _).aestronglyMeasurable)]
      exact mollified_orthant_le hu hv huv t (by positivity))

/-- Upper-orthant form of Slepian's inequality (`{∀ i, t i ≤ ⟪u i, ω⟫}`), deduced from
`le_measureReal_forall_inner_le_of_le_inner` by negating both families of unit vectors. -/
theorem le_measureReal_forall_le_inner_of_le_inner {V V' κ : Type*} [Fintype V] [Fintype V']
    [Finite κ] {u : κ → EuclideanSpace ℝ V} {v : κ → EuclideanSpace ℝ V'}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (huv : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ ⟪u i, u j⟫) (t : κ → ℝ) :
    (Measure.pi fun _ : V' => gaussianReal 0 1).real {ω' | ∀ i, t i ≤ ⟪v i, WithLp.toLp 2 ω'⟫} ≤
      (Measure.pi fun _ : V => gaussianReal 0 1).real {ω | ∀ i, t i ≤ ⟪u i, WithLp.toLp 2 ω⟫} := by
  simpa only [inner_neg_left, neg_le_neg_iff] using
    le_measureReal_forall_inner_le_of_le_inner (u := fun i => -u i) (v := fun i => -v i)
      (fun i => by rw [norm_neg, hu i]) (fun i => by rw [norm_neg, hv i])
      (fun i j hij => by simpa only [inner_neg_neg] using huv i j hij) (fun i => -t i)

end OrthantComparison

/-! ### Equicorrelated Gaussian straddling and threshold-`0` maximization -/

section Equicorrelated

/-- Conditional non-straddling probability integral for `k` equicorrelated standard Gaussians with
pairwise correlation `ρ` at threshold `t`. -/
private noncomputable def equicorrNonStraddle (k : ℕ) (ρ t : ℝ) : ℝ :=
  ∫ z, φ z * (Φ ((t - √ρ * z) / √(1 - ρ)) ^ k + (1 - Φ ((t - √ρ * z) / √(1 - ρ))) ^ k)

/-- The probability that `k` equicorrelated standard Gaussians with pairwise correlation `ρ`
straddle threshold `0` (their maximum straddling probability across all thresholds `t : ℝ`). -/
noncomputable def equicorrStraddle (k : ℕ) (ρ : ℝ) : ℝ :=
  if k ≤ 1 then 0 else 1 - equicorrNonStraddle k ρ 0

/-- Equicorrelated unit vectors in `EuclideanSpace ℝ (Unit ⊕ α)` realizing pairwise inner product
`ρ ∈ [0, 1]`. -/
private noncomputable def equicorrVec {α : Type*} [DecidableEq α] (ρ : ℝ) (i : α) :
    EuclideanSpace ℝ (Unit ⊕ α) :=
  WithLp.toLp 2 fun
    | .inl () => √ρ
    | .inr j => if i = j then √(1 - ρ) else 0

private theorem norm_equicorrVec {α : Type*} [Fintype α] [DecidableEq α] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (i : α) : ‖equicorrVec ρ i‖ = 1 := by
  simp [EuclideanSpace.norm_eq, equicorrVec, Fintype.sum_sum_type, ite_pow, sq_sqrt hρ0,
    sq_sqrt (sub_nonneg.2 hρ1)]

private theorem inner_equicorrVec_of_ne {α : Type*} [Fintype α] [DecidableEq α] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) {i j : α} (hij : i ≠ j) :
    ⟪equicorrVec ρ i, equicorrVec ρ j⟫ = ρ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, equicorrVec, ite_mul, hij.symm, mul_self_sqrt hρ0]

private theorem measurableSet_straddlesOn {V κ : Type*} [Fintype V] (s : Finset κ)
    (u : κ → EuclideanSpace ℝ V) (t : ℝ) :
    MeasurableSet {ω : V → ℝ | (∃ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ < t) ∧
      (∃ i ∈ s, t ≤ ⟪u i, WithLp.toLp 2 ω⟫)} := by
  rw [show {ω : V → ℝ | (∃ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ < t) ∧
        (∃ i ∈ s, t ≤ ⟪u i, WithLp.toLp 2 ω⟫)} =
      (⋃ i ∈ s, {ω | ⟪u i, WithLp.toLp 2 ω⟫ < t}) ∩
      (⋃ i ∈ s, {ω | t ≤ ⟪u i, WithLp.toLp 2 ω⟫}) by
    ext ω
    simp]
  exact (s.measurableSet_biUnion fun _ _ => measurableSet_lt (by fun_prop) measurable_const).inter
    (s.measurableSet_biUnion fun _ _ => measurableSet_le measurable_const (by fun_prop))

/-- Straddling complement identity for a nonempty finite family of unit projections. -/
private theorem measureReal_straddlesOn_eq_one_sub {V κ : Type*} [Fintype V] {s : Finset κ}
    (hs : s.Nonempty) (u : κ → EuclideanSpace ℝ V) (hu : ∀ i ∈ s, ‖u i‖ = 1) (t : ℝ) :
    (Measure.pi fun _ : V => gaussianReal 0 1).real
        {ω | (∃ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ < t) ∧ (∃ i ∈ s, t ≤ ⟪u i, WithLp.toLp 2 ω⟫)} =
      1 - (Measure.pi fun _ : V => gaussianReal 0 1).real
            {ω | ∀ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ ≤ t} -
          (Measure.pi fun _ : V => gaussianReal 0 1).real
            {ω | ∀ i ∈ s, t ≤ ⟪u i, WithLp.toLp 2 ω⟫} := by
  set P := Measure.pi fun _ : V => gaussianReal 0 1
  set A := {ω : V → ℝ | (∃ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ < t) ∧
    (∃ i ∈ s, t ≤ ⟪u i, WithLp.toLp 2 ω⟫)}
  set B := {ω : V → ℝ | ∀ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ < t}
  set B' := {ω : V → ℝ | ∀ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ ≤ t}
  set C := {ω : V → ℝ | ∀ i ∈ s, t ≤ ⟪u i, WithLp.toLp 2 ω⟫}
  have hCm : MeasurableSet C := by
    rw [show C = ⋂ i ∈ s, {ω | t ≤ ⟪u i, WithLp.toLp 2 ω⟫} by
      ext ω
      simp [C] ]
    exact s.measurableSet_biInter fun _ _ => measurableSet_le measurable_const (by fun_prop)
  have hcompl : Aᶜ = B ∪ C := by
    ext ω
    simp only [A, B, C, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_exists, not_lt,
      not_le, ← imp_iff_not_or, or_comm]
  obtain ⟨i₀, hi₀⟩ := hs
  have hdisj : Disjoint B C := Set.disjoint_left.mpr fun _ h1 h2 => (h1 i₀ hi₀).not_ge (h2 i₀ hi₀)
  have hBB' : P.real B = P.real B' := by
    have hae : ∀ᵐ ω ∂P, ∀ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ ≠ t :=
      (ae_ball_iff s.countable_toSet).mpr fun i hi =>
        ae_inner_ne (fun h0 => by simpa [h0] using hu i hi) t
    refine measureReal_congr (eventuallyEqSet_iff.2 (hae.mono fun ω hne => ?_))
    simp only [B, B', mem_ofPred_eq]
    exact forall₂_congr fun i hi => lt_iff_le_and_ne.trans (and_iff_left (hne i hi))
  have hprob := probReal_compl_eq_one_sub (μ := P) (measurableSet_straddlesOn s u t)
  rw [hcompl, measureReal_union hdisj hCm, hBB'] at hprob
  linarith

/-- Exact conditioning identity for the equicorrelated lower and upper orthants. -/
private theorem equicorr_orthants_eq {α : Type*} [Fintype α] [DecidableEq α] {ρ : ℝ}
    (hρ1 : ρ < 1) (t : ℝ) :
    (Measure.pi fun _ : Unit ⊕ α => gaussianReal 0 1).real
        {ω | ∀ i : α, ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫ ≤ t} +
      (Measure.pi fun _ : Unit ⊕ α => gaussianReal 0 1).real
        {ω | ∀ i : α, t ≤ ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫} =
      equicorrNonStraddle (Fintype.card α) ρ t := by
  set P := Measure.pi fun _ : Unit ⊕ α => gaussianReal 0 1
  set s := √(1 - ρ)
  have hs : 0 < s := sqrt_pos.mpr (sub_pos.mpr hρ1)
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  let proj : (Unit ⊕ α → ℝ) → ℝ × (α → ℝ) :=
    Prod.map (Function.eval ()) id ∘ MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ α => ℝ)
  have hmp : MeasurePreserving proj P
      ((gaussianReal 0 1).prod (Measure.pi fun _ : α => gaussianReal 0 1)) :=
    ((measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).prod
      (MeasurePreserving.id _)).comp
      (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ α => gaussianReal 0 1))
  have hproj (ω : Unit ⊕ α → ℝ) : proj ω = (ω (.inl ()), ω ∘ Sum.inr) := rfl
  have hinner (ω : Unit ⊕ α → ℝ) (i : α) :
      ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫ = √ρ * ω (.inl ()) + s * ω (.inr i) := by
    simp [PiLp.inner_apply, Fintype.sum_sum_type, equicorrVec, s, mul_comm]
  have hlower (t₀ : ℝ) :
      P.real {ω | ∀ i : α, ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫ ≤ t₀} =
        ∫ z, φ z * Φ ((t₀ - √ρ * z) / s) ^ Fintype.card α := by
    let S : Set (ℝ × (α → ℝ)) := {p | ∀ i : α, p.2 i ≤ (t₀ - √ρ * p.1) / s}
    have hSm : MeasurableSet S := by
      rw [show S = ⋂ i : α, {p : ℝ × (α → ℝ) | p.2 i ≤ (t₀ - √ρ * p.1) / s} from
        Set.ofPred_forall _]
      exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) (by fun_prop)
    have hpre : {ω : Unit ⊕ α → ℝ | ∀ i : α, ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫ ≤ t₀} =
        proj ⁻¹' S := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, hproj, S, Function.comp_apply, hinner,
        le_div_iff₀ hs, mul_comm _ s]
      exact forall_congr' fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    have hslice (z : ℝ) : (Measure.pi fun _ : α => gaussianReal 0 1) (Prod.mk z ⁻¹' S) =
        ENNReal.ofReal (Φ ((t₀ - √ρ * z) / s) ^ Fintype.card α) := by
      rw [show Prod.mk z ⁻¹' S = Set.pi Set.univ fun _ : α => Iic ((t₀ - √ρ * z) / s) by
          ext w
          simp [S, Pi.le_def],
        Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, ← ofReal_cdf,
        ENNReal.ofReal_pow (cdf_nonneg _ _)]
    rw [hpre, hmp.measureReal_preimage hSm.nullMeasurableSet, measureReal_def,
      Measure.prod_apply hSm]
    simp_rw [hslice]
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => pow_nonneg (cdf_nonneg _ _) _)
        (by fun_prop : Continuous _).aestronglyMeasurable,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
  have hupper :
      P.real {ω | ∀ i : α, t ≤ ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫} =
        ∫ z, φ z * (1 - Φ ((t - √ρ * z) / s)) ^ Fintype.card α := by
    have hmp_neg : MeasurePreserving (fun ω : Unit ⊕ α → ℝ => -ω) P P :=
      measurePreserving_pi _ _ fun _ => ⟨measurable_neg, gaussianReal_zero_map_neg 1⟩
    have hmeas_up : MeasurableSet
        {ω : Unit ⊕ α → ℝ | ∀ i : α, t ≤ ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop)
    rw [← hmp_neg.measureReal_preimage hmeas_up.nullMeasurableSet,
      show (fun ω : Unit ⊕ α → ℝ => -ω) ⁻¹'
          {ω | ∀ i : α, t ≤ ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫} =
          {ω | ∀ i : α, ⟪equicorrVec ρ i, WithLp.toLp 2 ω⟫ ≤ -t} by
        ext ω
        simp only [mem_preimage, mem_ofPred_eq, WithLp.toLp_neg, inner_neg_right, le_neg],
      hlower (-t), ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [gaussianPDFReal_zero_neg, show (-t - √ρ * -z) / s = -((t - √ρ * z) / s) by ring,
      cdf_gaussianReal_neg one_ne_zero]
  rw [hlower t, hupper, equicorrNonStraddle, ← integral_add]
  · exact integral_congr_ae (ae_of_all _ fun _ => by simp only [s, mul_add])
  all_goals
    refine (integrable_gaussianPDFReal 0 1).mul_bdd
      (by fun_prop : Continuous _).aestronglyMeasurable (c := 1) (ae_of_all _ fun z => ?_)
    have ⟨hlo, hhi⟩ := cdf_pow_mem_Icc ((t - √ρ * z) / s) (Fintype.card α)
    rw [Real.norm_eq_abs]
  exacts [(abs_of_nonneg hlo.1).trans_le hlo.2, (abs_of_nonneg hhi.1).trans_le hhi.2]

/-- Derivative of `equicorrNonStraddle k ρ` with respect to the threshold `u`, obtained by
differentiating under the Gaussian integral. -/
private theorem hasDerivAt_equicorrNonStraddle (k : ℕ) {ρ : ℝ} (hρ1 : ρ < 1) (u : ℝ) :
    HasDerivAt (equicorrNonStraddle k ρ)
      (∫ z, φ z * ((k : ℝ) / √(1 - ρ) * φ ((u - √ρ * z) / √(1 - ρ)) *
        (Φ ((u - √ρ * z) / √(1 - ρ)) ^ (k - 1) -
          (1 - Φ ((u - √ρ * z) / √(1 - ρ))) ^ (k - 1)))) u := by
  set c := √ρ
  set s := √(1 - ρ)
  have hs : 0 < s := sqrt_pos.mpr (sub_pos.mpr hρ1)
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  let g (v z : ℝ) : ℝ := φ z * (Φ ((v - c * z) / s) ^ k + (1 - Φ ((v - c * z) / s)) ^ k)
  let g' (v z : ℝ) : ℝ := φ z * ((k : ℝ) / s * φ ((v - c * z) / s) *
    (Φ ((v - c * z) / s) ^ (k - 1) - (1 - Φ ((v - c * z) / s)) ^ (k - 1)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u one_pos)
    (Eventually.of_forall fun v => (by fun_prop : Continuous (g v)).aestronglyMeasurable)
    ((integrable_gaussianPDFReal 0 1).mul_bdd (by fun_prop : Continuous _).aestronglyMeasurable
      (c := 2) (ae_of_all _ fun _ =>
        (abs_add_sub_le_two (cdf_pow_mem_Icc _ k).1 (cdf_pow_mem_Icc _ k).2).1))
    (by fun_prop : Continuous (g' u)).aestronglyMeasurable
    (ae_of_all _ fun z v _ => by
      have hm := cdf_pow_mem_Icc ((v - c * z) / s) (k - 1)
      have hφz := gaussianPDFReal_nonneg 0 1 z
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hφz,
        abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / s)]
      calc φ z * ((k : ℝ) / s * |φ ((v - c * z) / s)| *
            |Φ ((v - c * z) / s) ^ (k - 1) - (1 - Φ ((v - c * z) / s)) ^ (k - 1)|)
          ≤ φ z * ((k : ℝ) / s * 1 * 2) := by
            gcongr
            exacts [abs_gaussianPDFReal_le_one _, (abs_add_sub_le_two hm.1 hm.2).2]
        _ = (2 * (k : ℝ) / s) * φ z := by ring)
    ((integrable_gaussianPDFReal 0 1).const_mul _)
    (ae_of_all _ fun z v _ => by
      have hΦ : HasDerivAt (fun w => Φ ((w - c * z) / s)) (φ ((v - c * z) / s) * (1 / s)) v :=
        (hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp v
          (((hasDerivAt_id' v).sub_const (c * z)).div_const s)
      exact (((hΦ.pow k).add ((hΦ.const_sub (1 : ℝ)).pow k)).const_mul (φ z)).congr_deriv <| by
        simp only [g']
        ring)).2

/-- Threshold `t = 0` minimizes `equicorrNonStraddle k ρ t` over all `t : ℝ` for `0 ≤ ρ < 1`. -/
private theorem equicorrNonStraddle_zero_le {k : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    equicorrNonStraddle k ρ 0 ≤ equicorrNonStraddle k ρ t := by
  set c := √ρ
  set s := √(1 - ρ)
  have hs : 0 < s := sqrt_pos.mpr (sub_pos.mpr hρ1)
  have heven (u : ℝ) : equicorrNonStraddle k ρ (-u) = equicorrNonStraddle k ρ u := by
    rw [equicorrNonStraddle, equicorrNonStraddle, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [gaussianPDFReal_zero_neg,
      show (-u - √ρ * -z) / √(1 - ρ) = -((u - √ρ * z) / √(1 - ρ)) by ring,
      cdf_gaussianReal_neg one_ne_zero]
    ring
  wlog ht : 0 ≤ t generalizing t
  · rw [← heven t]
    exact this (-t) (by linarith)
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  have hG_deriv (u : ℝ) := hasDerivAt_equicorrNonStraddle k hρ1 u
  have hc_abs : |c| < 1 := by
    rw [abs_of_nonneg (sqrt_nonneg ρ)]
    simpa using sqrt_lt_sqrt hρ0 hρ1
  have hc2 : c ^ 2 + s ^ 2 = 1 := by simp [c, s, sq_sqrt hρ0, sq_sqrt (sub_nonneg.mpr hρ1.le)]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    (fun u _ => (hG_deriv u).continuousAt.continuousWithinAt)
    (fun u _ => (hG_deriv u).hasDerivWithinAt) (fun u hu => ?_) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rw [interior_Icc] at hu
  let H (y : ℝ) : ℝ := φ y * (Φ (s * u - c * y) ^ (k - 1) - Φ (-s * u + c * y) ^ (k - 1))
  have hrew (z : ℝ) :
      φ z * ((k : ℝ) / s * φ ((u - c * z) / s) *
        (Φ ((u - c * z) / s) ^ (k - 1) - (1 - Φ ((u - c * z) / s)) ^ (k - 1))) =
        (k : ℝ) / s * φ u * H ((z - c * u) / s) := by
    have hsym := gaussianPDFReal_mul_gaussianPDFReal_comm hc_abs z u
    rw [show √(1 - c ^ 2) = s by simp [c, s, sq_sqrt hρ0] ] at hsym
    have harg1 : (u - c * z) / s = s * u - c * ((z - c * u) / s) := by
      field_simp [hs.ne']
      linear_combination -u * hc2
    have harg2 : 1 - Φ ((u - c * z) / s) = Φ (-s * u + c * ((z - c * u) / s)) := by
      rw [← cdf_gaussianReal_neg one_ne_zero]
      exact congrArg Φ (by linarith)
    simp only [H, ← harg2, ← harg1]
    linear_combination ((k : ℝ) / s *
      (Φ ((u - c * z) / s) ^ (k - 1) - (1 - Φ ((u - c * z) / s)) ^ (k - 1))) * hsym
  have hH_int : Integrable H volume :=
    (integrable_gaussianPDFReal 0 1).mul_bdd (by fun_prop : Continuous _).aestronglyMeasurable
      (c := 2) (ae_of_all _ fun _ =>
        (abs_add_sub_le_two (cdf_pow_mem_Icc _ _).1 (cdf_pow_mem_Icc _ _).1).2)
  have hchg : ∫ z, H ((z - c * u) / s) = s * ∫ y, H y := by
    rw [integral_sub_right_eq_self (fun z => H (z / s)) (c * u),
      Measure.integral_comp_div H s, abs_of_pos hs, smul_eq_mul]
  have hsym_int : 2 * ∫ y, H y = ∫ y, (H y + H (-y)) := by
    rw [two_mul, integral_add hH_int hH_int.comp_neg, integral_neg_eq_self H]
  have hsum_nonneg : 0 ≤ ∫ y, (H y + H (-y)) := integral_nonneg fun y => by
    have hm (a : ℝ) : Φ (-s * u + a) ^ (k - 1) ≤ Φ (s * u + a) ^ (k - 1) :=
      pow_le_pow_left₀ (cdf_nonneg _ _)
        ((strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (by nlinarith [hs, hu.1])) (k - 1)
    have h1 := hm (c * y)
    have h2 := hm (-c * y)
    have hφy := gaussianPDFReal_nonneg 0 1 y
    simp only [H, gaussianPDFReal_zero_neg, mul_neg, neg_mul, sub_neg_eq_add,
      ← sub_eq_add_neg, Pi.zero_apply] at h1 h2 ⊢
    nlinarith
  have hHint : 0 ≤ ∫ y, H y := by linarith
  rw [integral_congr_ae (ae_of_all _ hrew), integral_const_mul, hchg]
  have hφu := gaussianPDFReal_nonneg 0 1 u
  positivity

/-- **Slepian straddling bound across all thresholds.** Let `s` be a finite index set with
`2 ≤ s.card`, and let `u : κ → EuclideanSpace ℝ V` be unit vectors on `s` whose distinct pairwise
inner products are all at least `ρ ∈ [0, 1)`. Then for every threshold `t : ℝ`, the projections
`⟪u i, ω⟫` (`i ∈ s`) straddle `t` with probability at most `equicorrStraddle s.card ρ`. -/
theorem measureReal_straddlesOn_le_equicorr {V κ : Type*} [Fintype V] {s : Finset κ}
    (hs : 2 ≤ s.card) {u : κ → EuclideanSpace ℝ V} (hu : ∀ i ∈ s, ‖u i‖ = 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ ≤ ⟪u i, u j⟫) (t : ℝ) :
    (Measure.pi fun _ : V => gaussianReal 0 1).real
        {ω | (∃ i ∈ s, ⟪u i, WithLp.toLp 2 ω⟫ < t) ∧
          (∃ i ∈ s, t ≤ ⟪u i, WithLp.toLp 2 ω⟫)} ≤
      equicorrStraddle s.card ρ := by
  classical
  have hpSub (i j : s) (hij : i ≠ j) : ⟪equicorrVec ρ i, equicorrVec ρ j⟫ ≤ ⟪u i, u j⟫ := by
    rw [inner_equicorrVec_of_ne hρ0 hij]
    exact hpair i.val i.property j.val j.property (Subtype.coe_ne_coe.mpr hij)
  have hlow := le_measureReal_forall_inner_le_of_le_inner (u := fun i : s => u i)
    (fun i => hu i.val i.property) (norm_equicorrVec hρ0 hρ1.le) hpSub (fun _ => t)
  have hhigh := le_measureReal_forall_le_inner_of_le_inner (u := fun i : s => u i)
    (fun i => hu i.val i.property) (norm_equicorrVec hρ0 hρ1.le) hpSub (fun _ => t)
  have heq := equicorr_orthants_eq (α := s) hρ1 t
  rw [Fintype.card_coe] at heq
  simp only [Subtype.forall] at hlow hhigh heq
  rw [measureReal_straddlesOn_eq_one_sub (Finset.card_pos.mp (by omega)) u hu t]
  have hzero := equicorrNonStraddle_zero_le (k := s.card) hρ0 hρ1 t
  have hdef : equicorrStraddle s.card ρ = 1 - equicorrNonStraddle s.card ρ 0 := by
    simp [equicorrStraddle, show ¬ s.card ≤ 1 by omega]
  linarith

/-- Continuity of `equicorrStraddle k` at every correlation `ρ₀ ∈ (0, 1)`. -/
theorem continuousAt_equicorrStraddle (k : ℕ) {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) :
    ContinuousAt (equicorrStraddle k) ρ₀ := by
  have _ := hρ0 -- unused: `√` is continuous on all of `ℝ`
  by_cases hk : k ≤ 1
  · rw [show equicorrStraddle k = fun _ => 0 from funext fun _ => by simp [equicorrStraddle, hk] ]
    exact continuousAt_const
  rw [show equicorrStraddle k = fun ρ => 1 - equicorrNonStraddle k ρ 0 from
    funext fun _ => by simp [equicorrStraddle, hk] ]
  have hΦc := continuous_cdf_gaussianReal 0 one_ne_zero
  refine continuousAt_const.sub (continuousAt_of_dominated (bound := fun z => 2 * φ z)
    (Eventually.of_forall fun _ => (by fun_prop : Continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun z => by
      have hφz := gaussianPDFReal_nonneg 0 1 z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφz, mul_comm 2]
      exact mul_le_mul_of_nonneg_left
        (abs_add_sub_le_two (cdf_pow_mem_Icc _ k).1 (cdf_pow_mem_Icc _ k).2).1 hφz)
    ((integrable_gaussianPDFReal 0 1).const_mul 2)
    (ae_of_all _ fun _ => by fun_prop (disch := exact (sqrt_pos.mpr (sub_pos.mpr hρ1)).ne')))

end Equicorrelated

/-! ### Exact `k = 3` identity and rational Taylor–Gordon upper bounds -/

section Bounds

open Classical in
/-- Pure real identity for three nonzero numbers: `4` times the indicator that they straddle `0`
equals the number of ordered distinct pairs separated by `0`. -/
private theorem four_mul_straddlesOn_fin_three {x : Fin 3 → ℝ} (hx : ∀ i, x i ≠ 0) :
    (4 : ℝ) * (if (∃ i, x i < 0) ∧ (∃ i, 0 ≤ x i) then 1 else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin 3)).offDiag,
        if (0 : ℝ) ∈ Ι (x p.1) (x p.2) then 1 else 0 := by
  let b (i : Fin 3) : Bool := decide (x i < 0)
  have hlt (i : Fin 3) : x i < 0 ↔ b i = true := by simp [b]
  have hge (i : Fin 3) : 0 ≤ x i ↔ b i = false := by simp [b, not_lt]
  have huIoc {i j : Fin 3} : ((0 : ℝ) ∈ Ι (x i) (x j)) ↔ b i ≠ b j := by
    simp only [b, ne_eq, decide_eq_decide]
    rcases lt_or_gt_of_ne (hx i) with hi | hi <;> rcases lt_or_gt_of_ne (hx j) with hj | hj <;>
      simp [mem_uIoc, hi, hj, hi.le, hj.le, not_lt.2 hi.le, not_lt.2 hj.le]
  have hbool : ∀ b0 b1 b2 : Bool,
      4 * (if (∃ i : Fin 3, ![b0, b1, b2] i = true) ∧ (∃ i : Fin 3, ![b0, b1, b2] i = false)
        then (1 : ℕ) else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin 3)).offDiag,
          if ![b0, b1, b2] p.1 ≠ ![b0, b1, b2] p.2 then 1 else 0 := by decide
  have hb_eq : b = ![b 0, b 1, b 2] := by
    ext i
    fin_cases i <;> rfl
  simp only [hlt, hge, huIoc]
  rw [hb_eq]
  exact_mod_cast hbool (b 0) (b 1) (b 2)

/-- Exact `k = 3` identity: `equicorrStraddle 3 ρ = (3 / (2π)) arccos ρ` for `ρ ∈ [0, 1)`. -/
theorem equicorrStraddle_three {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    equicorrStraddle 3 ρ = 3 / (2 * π) * arccos ρ := by
  set P := Measure.pi fun _ : Unit ⊕ Fin 3 => gaussianReal 0 1
  set s : Finset (Fin 3) := Finset.univ
  let v : Fin 3 → EuclideanSpace ℝ (Unit ⊕ Fin 3) := equicorrVec ρ
  have hv (i : Fin 3) : ‖v i‖ = 1 := norm_equicorrVec hρ0 hρ1.le i
  set A := {ω : Unit ⊕ Fin 3 → ℝ | (∃ i ∈ s, ⟪v i, WithLp.toLp 2 ω⟫ < 0) ∧
    (∃ i ∈ s, 0 ≤ ⟪v i, WithLp.toLp 2 ω⟫)}
  let B (p : Fin 3 × Fin 3) : Set (Unit ⊕ Fin 3 → ℝ) :=
    {ω | (0 : ℝ) ∈ Ι ⟪v p.1, WithLp.toLp 2 ω⟫ ⟪v p.2, WithLp.toLp 2 ω⟫}
  have hstrad : P.real A = equicorrStraddle 3 ρ := by
    have hcomp := measureReal_straddlesOn_eq_one_sub (Finset.univ_nonempty (α := Fin 3))
      v (fun i _ => hv i) 0
    have heq := equicorr_orthants_eq (α := Fin 3) hρ1 0
    rw [Fintype.card_fin] at heq
    simp only [A, s, Finset.mem_univ, true_and, forall_true_left, equicorrStraddle,
      show ¬ (3 : ℕ) ≤ 1 by decide, ↓reduceIte] at hcomp ⊢
    linarith
  have hBm (p : Fin 3 × Fin 3) : MeasurableSet (B p) :=
    measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0
  have hae : ∀ᵐ ω ∂P, ∀ i : Fin 3, ⟪v i, WithLp.toLp 2 ω⟫ ≠ 0 :=
    eventually_all.mpr fun i => ae_inner_ne (fun h0 => by simpa [h0] using hv i) 0
  have hint_eq : 4 * P.real A = ∑ p ∈ s.offDiag, P.real (B p) := by
    classical
    have hpt : ∀ᵐ ω ∂P, 4 * A.indicator (1 : (Unit ⊕ Fin 3 → ℝ) → ℝ) ω =
        ∑ p ∈ s.offDiag, (B p).indicator (1 : (Unit ⊕ Fin 3 → ℝ) → ℝ) ω :=
      hae.mono fun ω hne => by
        simpa only [indicator_apply, Pi.one_apply, A, B, s, Finset.mem_univ, true_and,
          mem_ofPred_eq] using
          four_mul_straddlesOn_fin_three (x := fun i => ⟪v i, WithLp.toLp 2 ω⟫) hne
    rw [← integral_indicator_one (measurableSet_straddlesOn s v 0), ← integral_const_mul,
      integral_congr_ae hpt,
      integral_finsetSum s.offDiag (f := fun p ω => (B p).indicator (1 : (Unit ⊕ Fin 3 → ℝ) → ℝ) ω)
        fun p _ => (integrable_const (1 : ℝ)).indicator (hBm p)]
    exact Finset.sum_congr rfl fun p _ => integral_indicator_one (hBm p)
  have hsum : ∑ p ∈ s.offDiag, P.real (B p) = 6 * (arccos ρ / π) := by
    have hpair (p : Fin 3 × Fin 3) (hp : p ∈ s.offDiag) : P.real (B p) = arccos ρ / π :=
      (measureReal_pi_gaussianReal_eq
        (s := {x : EuclideanSpace ℝ (Unit ⊕ Fin 3) | (0 : ℝ) ∈ Ι ⟪v p.1, x⟫ ⟪v p.2, x⟫})
        (measurableSet_setOf_mem_uIoc (by fun_prop) (by fun_prop) 0)).trans
        ((measureReal_stdGaussian_zero_mem_uIoc_eq_arccos (hv p.1) (hv p.2)).trans
          (by rw [inner_equicorrVec_of_ne hρ0 (Finset.mem_offDiag.mp hp).2.2]))
    rw [Finset.sum_congr rfl hpair, Finset.sum_const,
      show s.offDiag.card = 6 by decide, nsmul_eq_mul]
    norm_num
  rw [← hstrad]
  linarith [show 6 * (arccos ρ / π) = 4 * (3 / (2 * π) * arccos ρ) by ring]

private theorem integrable_gaussianPDFReal_mul_cdf_sub_half_pow (γ : ℝ) (d : ℕ) :
    Integrable (fun z => φ z * (Φ (γ * z) - 1 / 2) ^ d) volume := by
  have := continuous_cdf_gaussianReal 0 one_ne_zero
  refine (integrable_gaussianPDFReal 0 1).mul_bdd (by fun_prop : Continuous _).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [cdf_nonneg (gaussianReal 0 1) (γ * z)],
    by linarith [cdf_le_one (gaussianReal 0 1) (γ * z)]⟩)

private theorem integral_gaussianPDFReal_mul_cdf_sub_half_pow_even (γ : ℝ) {d : ℕ}
    (hd : Even d) :
    ∫ z, φ z * (Φ (γ * z) - 1 / 2) ^ d =
      2 * ∫ z in Ioi (0 : ℝ), φ z * (Φ (γ * z) - 1 / 2) ^ d := by
  have hψ (z : ℝ) : φ (-z) * (Φ (γ * -z) - 1 / 2) ^ d = φ z * (Φ (γ * z) - 1 / 2) ^ d := by
    rw [gaussianPDFReal_zero_neg, mul_neg, cdf_gaussianReal_neg one_ne_zero,
      show 1 - Φ (γ * z) - 1 / 2 = -(Φ (γ * z) - 1 / 2) by ring, hd.neg_pow]
  have h := integral_comp_neg_Ioi 0 fun z => φ z * (Φ (γ * z) - 1 / 2) ^ d
  simp only [hψ, neg_zero] at h
  rw [← integral_add_compl measurableSet_Ioi (integrable_gaussianPDFReal_mul_cdf_sub_half_pow γ d),
    compl_Ioi, ← h, two_mul]

/-- Closed-form quadratic moment of the centered Gaussian cdf from `equicorrStraddle_three`:
`2 * ∫_{z > 0} φ(z) (Φ(γ z) - 1/2) ^ 2 = 1/4 - arccos ρ / (2π)` where `γ = √ρ / √(1 - ρ)`. -/
private theorem two_mul_integral_Ioi_cdf_sub_half_sq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    2 * ∫ z in Ioi (0 : ℝ), φ z * (Φ (√ρ / √(1 - ρ) * z) - 1 / 2) ^ 2 =
      1 / 4 - arccos ρ / (2 * π) := by
  have h3 := equicorrStraddle_three hρ0 hρ1
  simp only [equicorrStraddle, show ¬ (3 : ℕ) ≤ 1 by decide, ↓reduceIte,
    equicorrNonStraddle] at h3
  have hpt (z : ℝ) :
      φ z * (Φ ((0 - √ρ * z) / √(1 - ρ)) ^ 3 + (1 - Φ ((0 - √ρ * z) / √(1 - ρ))) ^ 3) =
        1 / 4 * φ z + 3 * (φ z * (Φ (√ρ / √(1 - ρ) * z) - 1 / 2) ^ 2) := by
    rw [show (0 - √ρ * z) / √(1 - ρ) = -(√ρ / √(1 - ρ) * z) by ring,
      cdf_gaussianReal_neg one_ne_zero]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_add ((integrable_gaussianPDFReal 0 1).const_mul _)
      ((integrable_gaussianPDFReal_mul_cdf_sub_half_pow _ 2).const_mul 3),
    integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    mul_one, integral_gaussianPDFReal_mul_cdf_sub_half_pow_even _ (d := 2) ⟨1, rfl⟩] at h3
  linarith [show 3 / (2 * π) * arccos ρ = 3 * (arccos ρ / (2 * π)) by ring]

/-- Derivative of the degree-`n + 1` alternating Taylor polynomial of `exp (-u)`. -/
private theorem hasDerivAt_expNegTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑ j ∈ Finset.range (n + 2), (-y) ^ j / (j.factorial : ℝ))
      (-∑ j ∈ Finset.range (n + 1), (-x) ^ j / (j.factorial : ℝ)) x := by
  rw [show (fun y : ℝ => ∑ j ∈ Finset.range (n + 2), (-y) ^ j / (j.factorial : ℝ)) =
      fun y => (∑ j ∈ Finset.range (n + 1), (-y) ^ (j + 1) / ((j + 1).factorial : ℝ)) + 1 from
      funext fun y => by
        rw [Finset.sum_range_succ']
        simp]
  refine ((HasDerivAt.fun_sum
      (A := fun j y => (-y) ^ (j + 1) / ((j + 1).factorial : ℝ))
      (A' := fun j => -((-x) ^ j / (j.factorial : ℝ))) fun j _ =>
        (((hasDerivAt_neg x).pow (j + 1)).div_const ((j + 1).factorial : ℝ)).congr_deriv <| by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          push_cast
          field_simp [show ((j : ℝ) + 1) ≠ 0 by positivity]).add_const 1).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]

/-- Alternating Taylor bounds for `exp (-u)` on `u ≥ 0`: even truncations overestimate `exp (-u)`
and odd truncations underestimate `exp (-u)`. -/
private theorem exp_neg_taylor_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ n * (∑ j ∈ Finset.range (n + 1), (-u) ^ j / (j.factorial : ℝ) - exp (-u)) := by
  induction n generalizing u with
  | zero =>
    simpa using sub_nonneg.2 (exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  | succ n ih =>
    let E (m : ℕ) (x : ℝ) : ℝ :=
      (-1 : ℝ) ^ m * (∑ j ∈ Finset.range (m + 1), (-x) ^ j / (j.factorial : ℝ) - exp (-x))
    have hE_deriv (x : ℝ) : HasDerivAt (E (n + 1)) (E n x) x :=
      (((hasDerivAt_expNegTaylor n x).sub
        (by simpa using (hasDerivAt_neg x).exp :
          HasDerivAt (fun y => exp (-y)) (-exp (-x)) x)).const_mul
            ((-1 : ℝ) ^ (n + 1))).congr_deriv <| by
        simp only [E, pow_succ]
        ring
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun x _ => (hE_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hE_deriv x).hasDerivWithinAt)
      (fun x hx => ih (interior_subset hx).1) ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    simpa [E, Finset.sum_range_succ'] using hmono

/-- Odd Taylor lower bound for `exp (-u)` on `u ≥ 0`. -/
theorem sum_odd_taylor_le_exp_neg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ j ∈ Finset.range (2 * m + 2), (-u) ^ j / (j.factorial : ℝ) ≤ exp (-u) := by
  have h := exp_neg_taylor_nonneg (2 * m + 1) hu
  rw [Odd.neg_one_pow ⟨m, rfl⟩] at h
  linarith

/-- Gordon's rational Mill's-ratio lower bound for the standard Gaussian tail: for every `B : ℝ`,
`(B / (B² + 1)) φ(B) ≤ 1 - Φ(B)` (proved self-contained by monotonicity; cf.
[Vershynin2018, Proposition 2.1.2], which records the weaker `(1 / B - 1 / B³) φ(B)` lower bound
for `B > 1`). -/
theorem div_sq_add_one_mul_gaussianPDFReal_le (B : ℝ) :
    B / (B ^ 2 + 1) * φ B ≤ 1 - Φ B := by
  let g : ℝ → ℝ := fun x => (1 - Φ x) - x / (x ^ 2 + 1) * φ x
  have hg_deriv (x : ℝ) : HasDerivAt g (-(2 / (x ^ 2 + 1) ^ 2 * φ x)) x := by
    have hden : x ^ 2 + 1 ≠ 0 := by positivity
    refine (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).const_sub (1 : ℝ)).sub
      (((hasDerivAt_id' x).div ((hasDerivAt_pow 2 x).add_const 1) hden).mul
        (by simpa [sub_zero, NNReal.coe_one, div_one] using
          hasDerivAt_gaussianPDFReal 0 1 x))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.div_apply]
    field_simp [hden]
    ring
  have hanti : AntitoneOn g (Ici B) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici B)
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hg_deriv x).hasDerivWithinAt)
      (fun x _ => neg_nonpos.2 <| mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 x))
  have hlim : Tendsto g atTop (nhds 0) := by
    have h2 : Tendsto (fun x => x / (x ^ 2 + 1) * φ x) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := φ) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hφx := gaussianPDFReal_nonneg 0 1 x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hφx]
        exact mul_le_of_le_one_left hφx
          ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (x - 1)]))
      · simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
        simpa using tendsto_const_nhds.mul
          (tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atBot_div_const two_pos))
    simpa [g] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_cdf_atTop (gaussianReal 0 1))).sub h2
  exact sub_nonneg.1 (le_of_tendsto hlim
    ((eventually_ge_atTop B).mono fun x hx => hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx))

/-! ### Rational polynomial arithmetic for certifying `equicorrStraddle` -/

/-- Coefficientwise addition of `ℚ` polynomial lists. -/
@[expose] def qPolyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: qPolyAdd p q

/-- Scalar multiplication of a `ℚ` polynomial list. -/
@[expose] def qPolyScale (c : ℚ) : List ℚ → List ℚ :=
  List.map (c * ·)

/-- Convolution product of `ℚ` polynomial lists. -/
@[expose] def qPolyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: cs, q => qPolyAdd (qPolyScale c q) (0 :: qPolyMul cs q)

/-- Iterated power of a `ℚ` polynomial list. -/
@[expose] def qPolyPow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => qPolyMul p (qPolyPow p n)

/-- Evaluate a `ℚ` polynomial list at `u : ℚ`. -/
@[expose] def qEval (p : List ℚ) (u : ℚ) : ℚ :=
  match p with
  | [] => 0
  | c :: cs => c + u * qEval cs u

/-- Evaluate a `ℚ` polynomial list in `x ^ 2` over `ℝ`. -/
private def rEvalEven : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x ^ 2 * rEvalEven cs x

/-- Exact rational value of `∫_0^B z ^ d * rEvalEven p z dz`. -/
@[expose] def qIntOdd : List ℚ → ℕ → ℚ → ℚ
  | [], _, _ => 0
  | c :: cs, d, B => c * B ^ (d + 1) / (d + 1) + qIntOdd cs (d + 2) B

/-- Odd Taylor polynomial of `exp (-u)` of degree `2 * m + 1` scaled at `u = a * x ^ 2`:
coefficient `j` is `(-a) ^ j / j!`. -/
@[expose] def qExpOddPoly (m : ℕ) (a : ℚ) : List ℚ :=
  (List.range (2 * m + 2)).map fun j : ℕ => (-a) ^ j / (j.factorial : ℚ)

/-- Inner polynomial `Q(x^2)` such that `x * rEvalEven (qInnerPoly m γ) x` underestimates
`∫_0^{γ x} exp(-t^2/2) dt`: coefficient `j` is `γ * (-γ^2 / 2)^j / (j! * (2j + 1))`. -/
@[expose] def qInnerPoly (m : ℕ) (γ : ℚ) : List ℚ :=
  (List.range (2 * m + 2)).map fun j : ℕ =>
    γ * (-(γ ^ 2 / 2)) ^ j / ((j.factorial : ℚ) * (2 * j + 1))

private theorem rEvalEven_qEval (p : List ℚ) (x : ℚ) :
    rEvalEven p (x : ℝ) = (qEval p (x ^ 2) : ℝ) := by
  induction p with
  | nil => simp [rEvalEven, qEval]
  | cons c cs ih =>
    simp only [rEvalEven, qEval, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, ih]

private theorem rEvalEven_add (p q : List ℚ) (x : ℝ) :
    rEvalEven (qPolyAdd p q) x = rEvalEven p x + rEvalEven q x := by
  induction p generalizing q with
  | nil => simp [qPolyAdd, rEvalEven]
  | cons a p ih =>
    cases q with
    | nil => simp [qPolyAdd, rEvalEven]
    | cons b q =>
      simp only [qPolyAdd, rEvalEven, Rat.cast_add, ih]
      ring

private theorem rEvalEven_scale (c : ℚ) (p : List ℚ) (x : ℝ) :
    rEvalEven (qPolyScale c p) x = (c : ℝ) * rEvalEven p x := by
  induction p with
  | nil => simp [qPolyScale, rEvalEven]
  | cons a p ih =>
    simp only [qPolyScale, List.map_cons, rEvalEven, Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem rEvalEven_mul (p q : List ℚ) (x : ℝ) :
    rEvalEven (qPolyMul p q) x = rEvalEven p x * rEvalEven q x := by
  induction p with
  | nil => simp [qPolyMul, rEvalEven]
  | cons c cs ih =>
    simp only [qPolyMul, rEvalEven_add, rEvalEven_scale, rEvalEven, Rat.cast_zero, zero_add, ih]
    ring

private theorem rEvalEven_pow (p : List ℚ) (n : ℕ) (x : ℝ) :
    rEvalEven (qPolyPow p n) x = rEvalEven p x ^ n := by
  induction n with
  | zero => simp [qPolyPow, rEvalEven]
  | succ n ih => simp [qPolyPow, rEvalEven_mul, ih, pow_succ']

@[local fun_prop]
private theorem continuous_rEvalEven (p : List ℚ) : Continuous (rEvalEven p) := by
  induction p with
  | nil => exact continuous_const
  | cons c cs ih =>
    change Continuous fun x => (c : ℝ) + x ^ 2 * rEvalEven cs x
    fun_prop

private theorem intervalIntegral_pow_mul_rEvalEven (p : List ℚ) (d : ℕ) (B : ℚ) :
    ∫ z in (0 : ℝ)..(B : ℝ), z ^ d * rEvalEven p z = (qIntOdd p d B : ℝ) := by
  induction p generalizing d with
  | nil => simp [rEvalEven, qIntOdd]
  | cons c cs ih =>
    simp_rw [show ∀ z : ℝ, z ^ d * rEvalEven (c :: cs) z =
      (c : ℝ) * z ^ d + z ^ (d + 2) * rEvalEven cs z from fun _ => by
        simp only [rEvalEven]
        ring]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, ih (d + 2)]
    simp only [qIntOdd, zero_pow (Nat.succ_ne_zero d), sub_zero, Rat.cast_add, Rat.cast_div,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    ring

private theorem rEvalEven_list_map_range (n : ℕ) (f : ℕ → ℚ) (x : ℝ) :
    rEvalEven ((List.range n).map f) x = ∑ j ∈ Finset.range n, (f j : ℝ) * x ^ (2 * j) := by
  induction n generalizing f with
  | zero => simp [rEvalEven]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, rEvalEven,
      ih (f ∘ Nat.succ), Finset.sum_range_succ', add_comm, Finset.mul_sum]
    simp only [Function.comp_apply, mul_zero, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]
      ring

private theorem rEvalEven_qExpOddPoly (m : ℕ) (a : ℚ) (x : ℝ) :
    rEvalEven (qExpOddPoly m a) x =
      ∑ j ∈ Finset.range (2 * m + 2), (-((a : ℝ) * x ^ 2)) ^ j / (j.factorial : ℝ) := by
  rw [qExpOddPoly, rEvalEven_list_map_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [show -((a : ℝ) * x ^ 2) = (-(a : ℝ)) * x ^ 2 by ring, mul_pow, ← pow_mul]
  ring

private theorem rEvalEven_qExpOddPoly_le_exp (m : ℕ) {a : ℚ} (ha : 0 ≤ a) (x : ℝ) :
    rEvalEven (qExpOddPoly m a) x ≤ exp (-(a : ℝ) * x ^ 2) := by
  rw [rEvalEven_qExpOddPoly, neg_mul]
  exact sum_odd_taylor_le_exp_neg m (by positivity)

private theorem antitoneOn_rEvalEven_qExpOddPoly (m : ℕ) {a : ℚ} (ha : 0 ≤ a) :
    AntitoneOn (rEvalEven (qExpOddPoly m a)) (Ici 0) := by
  let T (u : ℝ) : ℝ := ∑ j ∈ Finset.range (2 * m + 2), (-u) ^ j / (j.factorial : ℝ)
  have hT_anti : AntitoneOn T (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ => (hasDerivAt_expNegTaylor (2 * m) u).continuousAt.continuousWithinAt)
      (fun u _ => (hasDerivAt_expNegTaylor (2 * m) u).hasDerivWithinAt)
      (fun u hu => by
        have h := exp_neg_taylor_nonneg (2 * m) (interior_subset hu : 0 ≤ u)
        rw [Even.neg_one_pow ⟨m, two_mul m⟩] at h
        linarith [exp_pos (-u)])
  intro x hx y hy hxy
  rw [rEvalEven_qExpOddPoly, rEvalEven_qExpOddPoly]
  exact hT_anti (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) (by gcongr)

private theorem inner_poly_eq_intervalIntegral (m : ℕ) (γ : ℚ) (z : ℝ) :
    z * rEvalEven (qInnerPoly m γ) z =
      ∫ t in (0 : ℝ)..((γ : ℝ) * z),
        ∑ j ∈ Finset.range (2 * m + 2), (-(t ^ 2 / 2)) ^ j / (j.factorial : ℝ) := by
  rw [intervalIntegral.integral_finsetSum fun j _ =>
      (by fun_prop : Continuous fun t : ℝ =>
        (-(t ^ 2 / 2)) ^ j / (j.factorial : ℝ)).intervalIntegrable _ _,
    qInnerPoly, rEvalEven_list_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun t : ℝ => (-(t ^ 2 / 2)) ^ j / (j.factorial : ℝ)) =
      fun t => ((-((1 : ℝ) / 2)) ^ j / (j.factorial : ℝ)) * t ^ (2 * j) from
      funext fun t => by
        rw [show -(t ^ 2 / 2) = -((1 : ℝ) / 2) * t ^ 2 by ring, mul_pow, ← pow_mul]
        ring,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero (2 * j)),
    sub_zero]
  push_cast
  rw [show 2 * j + 1 = 1 + 2 * j by omega, pow_add ((γ : ℝ) * z) 1 (2 * j), pow_one, mul_pow,
    pow_mul ((γ : ℝ)) 2 j]
  field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero, show (2 * (j : ℝ) + 1) ≠ 0 by positivity]
  ring

private theorem inner_poly_le_sqrt_two_pi_mul_psi (m : ℕ) {γ : ℚ} (hγ : 0 ≤ γ) {z : ℝ}
    (hz : 0 ≤ z) :
    z * rEvalEven (qInnerPoly m γ) z ≤ √(2 * π) * (Φ ((γ : ℝ) * z) - 1 / 2) := by
  have hgz : 0 ≤ (γ : ℝ) * z := by positivity
  have hpsi : √(2 * π) * (Φ ((γ : ℝ) * z) - 1 / 2) =
      ∫ t in (0 : ℝ)..((γ : ℝ) * z), exp (-t ^ 2 / 2) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (γ : ℝ) * z)
      (fun t _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable _ _)
    rw [cdf_gaussianReal_zero_zero one_ne_zero, ← one_div] at hftc
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one,
      mul_inv_cancel_left₀ (sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne']
  rw [hpsi, inner_poly_eq_intervalIntegral]
  exact intervalIntegral.integral_mono_on hgz
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    fun t _ => by simpa [neg_div] using sum_odd_taylor_le_exp_neg m (by positivity : 0 ≤ t ^ 2 / 2)

private theorem nonneg_inner_poly {m : ℕ} {γ B : ℚ} (hγ : 0 ≤ γ) (hB : 0 ≤ B)
    (hpos : 0 ≤ qEval (qExpOddPoly m (γ ^ 2 / 2)) (B ^ 2))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) B) : 0 ≤ z * rEvalEven (qInnerPoly m γ) z := by
  have hγR : 0 ≤ (γ : ℝ) := Rat.cast_nonneg.mpr hγ
  have hrew (a : ℚ) (u v : ℝ) (h : (a : ℝ) * u ^ 2 = v) :
      rEvalEven (qExpOddPoly m a) u =
        ∑ j ∈ Finset.range (2 * m + 2), (-v) ^ j / (j.factorial : ℝ) := by
    rw [rEvalEven_qExpOddPoly, h]
  rw [inner_poly_eq_intervalIntegral]
  refine intervalIntegral.integral_nonneg (by positivity [hz.1]) fun t ht => ?_
  have hanti := antitoneOn_rEvalEven_qExpOddPoly m (a := 1 / 2) (by norm_num)
    (mem_Ici.mpr ht.1) (mem_Ici.mpr (by positivity))
    (ht.2.trans (mul_le_mul_of_nonneg_left hz.2 hγR))
  rw [← hrew (1 / 2) t (t ^ 2 / 2) (by simp [div_eq_mul_inv, mul_comm])]
  refine (Rat.cast_nonneg.mpr hpos).trans (le_trans (le_of_eq ?_) hanti)
  rw [← rEvalEven_qEval, hrew (γ ^ 2 / 2) (B : ℝ) ((γ : ℝ) ^ 2 / 2 * (B : ℝ) ^ 2) (by
      push_cast
      ring),
    ← hrew (1 / 2) ((γ : ℝ) * B) _ (by
      push_cast
      ring)]

private theorem rEvalEven_qExpOddPoly_pow_le_exp (m : ℕ) {S : ℕ} (hS : 1 ≤ S) {x : ℝ}
    (h0 : 0 ≤ rEvalEven (qExpOddPoly m (1 / (2 * (S : ℚ)))) x) :
    rEvalEven (qExpOddPoly m (1 / (2 * (S : ℚ)))) x ^ S ≤ exp (-x ^ 2 / 2) := by
  calc _ ≤ exp (-x ^ 2 / (2 * S)) ^ S := pow_le_pow_left₀ h0 ((rEvalEven_qExpOddPoly_le_exp m
        (by positivity) x).trans_eq (congrArg exp <| by
          push_cast
          ring)) S
    _ = exp (-x ^ 2 / 2) := by
        rw [← exp_natCast_mul]
        congr 1
        field_simp [show (S : ℝ) ≠ 0 by positivity]

/-- Rational lower bound on the even centered-cdf moment
`2 * ∫_{z > 0} φ(z) (Φ(γ z) - 1/2) ^ d`. -/
@[expose] def qMomentLower (d m_in m_out S_out : ℕ) (γ_lo B s_hi : ℚ) : ℚ :=
  let p_out := qPolyPow (qExpOddPoly m_out (1 / (2 * (S_out : ℚ)))) S_out
  let q_in := qInnerPoly m_in γ_lo
  let QB := B * qEval q_in (B ^ 2)
  let pB := qEval (qExpOddPoly m_out (1 / (2 * (S_out : ℚ)))) (B ^ 2) ^ S_out
  2 * (qIntOdd (qPolyMul p_out (qPolyPow q_in d)) d B / s_hi ^ (d + 1) +
    (QB ^ d / s_hi ^ d) * ((B / (B ^ 2 + 1)) * (pB / s_hi)))

/-- Lower bound on `2 * ∫_{z > 0} φ(z) (Φ(γ_real * z) - 1/2) ^ d` via rational polynomial
integration on `[0, B]` plus Mill's / Gordon's tail bound on `[B, ∞)`. -/
private theorem le_two_mul_integral_Ioi_cdf_sub_half_pow {d m_in m_out S_out : ℕ}
    (hS : 1 ≤ S_out)
    {γ_lo B s_hi : ℚ} {γ_real : ℝ}
    (hγ0 : 0 ≤ γ_lo) (hγ : (γ_lo : ℝ) ≤ γ_real) (hB : 0 < B)
    (hs_hi : √(2 * π) ≤ (s_hi : ℝ))
    (hin_pos : 0 ≤ qEval (qExpOddPoly m_in (γ_lo ^ 2 / 2)) (B ^ 2))
    (hout_pos : 0 ≤ qEval (qExpOddPoly m_out (1 / (2 * (S_out : ℚ)))) (B ^ 2)) :
    (qMomentLower d m_in m_out S_out γ_lo B s_hi : ℝ) ≤
      2 * ∫ z in Ioi (0 : ℝ), φ z * (Φ (γ_real * z) - 1 / 2) ^ d := by
  unfold qMomentLower
  dsimp only
  set p_out := qPolyPow (qExpOddPoly m_out (1 / (2 * (S_out : ℚ)))) S_out
  set q_in := qInnerPoly m_in γ_lo
  set QB := B * qEval q_in (B ^ 2)
  set pB := qEval (qExpOddPoly m_out (1 / (2 * (S_out : ℚ)))) (B ^ 2) ^ S_out
  have hBR : 0 < (B : ℝ) := Rat.cast_pos.mpr hB
  have hs_pos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hs_hi_pos : 0 < (s_hi : ℝ) := hs_pos.trans_le hs_hi
  let ψ (z : ℝ) : ℝ := Φ (γ_real * z) - 1 / 2
  have h_int : Integrable (fun z => φ z * ψ z ^ d) volume :=
    integrable_gaussianPDFReal_mul_cdf_sub_half_pow γ_real d
  have hout (z : ℝ) (hz : z ∈ Icc (0 : ℝ) B) :
      0 ≤ rEvalEven p_out z / (s_hi : ℝ) ∧ rEvalEven p_out z / (s_hi : ℝ) ≤ φ z := by
    have hbase : 0 ≤ rEvalEven (qExpOddPoly m_out (1 / (2 * (S_out : ℚ)))) z :=
      (Rat.cast_nonneg.mpr hout_pos).trans (rEvalEven_qEval .. ▸
        antitoneOn_rEvalEven_qExpOddPoly m_out (by positivity) hz.1 hBR.le hz.2)
    refine ⟨div_nonneg (rEvalEven_pow .. ▸ pow_nonneg hbase _) hs_hi_pos.le,
      (div_le_div₀ (by positivity)
        (rEvalEven_pow .. ▸ rEvalEven_qExpOddPoly_pow_le_exp m_out hS hbase)
        hs_pos hs_hi).trans_eq ?_⟩
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, div_eq_inv_mul]
  have hin (z : ℝ) (hz : z ∈ Icc (0 : ℝ) B) :
      0 ≤ z * rEvalEven q_in z / (s_hi : ℝ) ∧ z * rEvalEven q_in z / (s_hi : ℝ) ≤ ψ z :=
    ⟨div_nonneg (nonneg_inner_poly hγ0 hB.le hin_pos hz) hs_hi_pos.le,
      (div_le_div_of_nonneg_left (nonneg_inner_poly hγ0 hB.le hin_pos hz) hs_pos hs_hi).trans <|
        ((div_le_iff₀ hs_pos).mpr <| by
          simpa only [mul_comm √(2 * π)] using
            inner_poly_le_sqrt_two_pi_mul_psi m_in hγ0 hz.1).trans <|
          sub_le_sub_right ((strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
            (mul_le_mul_of_nonneg_right hγ hz.1)) _⟩
  rw [← Ioc_union_Ioi_eq_Ioi hBR.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    h_int.integrableOn h_int.integrableOn]
  have hmain : ((qIntOdd (qPolyMul p_out (qPolyPow q_in d)) d B / s_hi ^ (d + 1) : ℚ) : ℝ) ≤
      ∫ z in Ioc (0 : ℝ) (B : ℝ), φ z * ψ z ^ d := by
    rw [← intervalIntegral.integral_of_le hBR.le, Rat.cast_div, Rat.cast_pow,
      ← intervalIntegral_pow_mul_rEvalEven, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on hBR.le
      ((by fun_prop : Continuous _).intervalIntegrable _ _) h_int.intervalIntegrable fun z hz => ?_
    rw [show z ^ d * rEvalEven (qPolyMul p_out (qPolyPow q_in d)) z / (s_hi : ℝ) ^ (d + 1) =
        rEvalEven p_out z / (s_hi : ℝ) * (z * rEvalEven q_in z / (s_hi : ℝ)) ^ d by
      rw [rEvalEven_mul, rEvalEven_pow q_in, div_pow, mul_pow, pow_succ']
      ring]
    have ⟨_, _⟩ := hin z hz
    have := (hout z hz).2
    have := gaussianPDFReal_nonneg 0 1 z
    gcongr
  have htail : (((QB ^ d / s_hi ^ d) * ((B / (B ^ 2 + 1)) * (pB / s_hi)) : ℚ) : ℝ) ≤
      ∫ z in Ioi (B : ℝ), φ z * ψ z ^ d := by
    have ⟨hQB_nn, hQB_le⟩ : 0 ≤ (QB : ℝ) / (s_hi : ℝ) ∧ (QB : ℝ) / (s_hi : ℝ) ≤ ψ (B : ℝ) := by
      simpa only [QB, rEvalEven_qEval, Rat.cast_mul] using hin (B : ℝ) ⟨hBR.le, le_rfl⟩
    have hpB_le : (pB : ℝ) / (s_hi : ℝ) ≤ φ (B : ℝ) := by
      have h := (hout (B : ℝ) ⟨hBR.le, le_rfl⟩).2
      dsimp only [p_out] at h
      rw [rEvalEven_pow, rEvalEven_qEval] at h
      simpa only [pB, Rat.cast_pow] using h
    have htail_φ : 1 - Φ (B : ℝ) = ∫ z in Ioi (B : ℝ), φ z := by
      rw [← integral_gaussianPDFReal_eq_one 0 one_ne_zero,
        ← integral_add_compl measurableSet_Iic (integrable_gaussianPDFReal 0 1), compl_Iic,
        cdf_gaussianReal_eq_integral 0 one_ne_zero]
      ring
    calc (((QB ^ d / s_hi ^ d) * ((B / (B ^ 2 + 1)) * (pB / s_hi)) : ℚ) : ℝ)
        = ((QB : ℝ) / (s_hi : ℝ)) ^ d *
            ((B : ℝ) / ((B : ℝ) ^ 2 + 1) * ((pB : ℝ) / (s_hi : ℝ))) := by
            push_cast
            rw [div_pow]
      _ ≤ ((QB : ℝ) / (s_hi : ℝ)) ^ d * ((B : ℝ) / ((B : ℝ) ^ 2 + 1) * φ (B : ℝ)) := by gcongr
      _ ≤ ((QB : ℝ) / (s_hi : ℝ)) ^ d * ∫ z in Ioi (B : ℝ), φ z := by
            rw [← htail_φ]
            exact mul_le_mul_of_nonneg_left
              (div_sq_add_one_mul_gaussianPDFReal_le _) (by positivity)
      _ = ∫ z in Ioi (B : ℝ), ((QB : ℝ) / (s_hi : ℝ)) ^ d * φ z := (integral_const_mul _ _).symm
      _ ≤ ∫ z in Ioi (B : ℝ), φ z * ψ z ^ d := setIntegral_mono_on
            (((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn) h_int.integrableOn
            measurableSet_Ioi fun z hz => by
              rw [mul_comm _ (φ z)]
              have := gaussianPDFReal_nonneg 0 1 z
              gcongr
              exact hQB_le.trans (sub_le_sub_right
                ((strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
                  (mul_le_mul_of_nonneg_left (mem_Ioi.mp hz).le
                    ((Rat.cast_nonneg.mpr hγ0).trans hγ))) _)
  push_cast at hmain htail ⊢
  linarith

/-- Rational upper-bound certificate for `equicorrStraddle k ρ` (`k ∈ {4, 5, 6, 7}`). -/
@[expose] def qEquicorrUpperCert (k m_in m_out S_out : ℕ) (arc_ub γ_lo B s_hi : ℚ) : ℚ :=
  let I2 := 1 / 4 - arc_ub / 2
  let I4 := qMomentLower 4 m_in m_out S_out γ_lo B s_hi
  let I6 := if 6 ≤ k then qMomentLower 6 m_in m_out S_out γ_lo B s_hi else 0
  1 - (1 / 2 ^ (k - 1) +
    2 * (k.choose 2 : ℚ) / 2 ^ (k - 2) * I2 +
    2 * (k.choose 4 : ℚ) / 2 ^ (k - 4) * I4 +
    (if 6 ≤ k then 2 * (k.choose 6 : ℚ) / 2 ^ (k - 6) * I6 else 0))

/-- **Master rational upper bound on `equicorrStraddle k ρ` for `k ∈ {4, 5, 6, 7}`.** -/
theorem equicorrStraddle_le_of_poly {k m_in m_out S_out : ℕ}
    (hk4 : 4 ≤ k) (hk7 : k ≤ 7) (hS : 1 ≤ S_out)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {arc_ub γ_lo B s_hi : ℚ}
    (harc : arccos ρ / π ≤ (arc_ub : ℝ))
    (hγ0 : 0 ≤ γ_lo) (hγ : (γ_lo : ℝ) ^ 2 * (1 - ρ) ≤ ρ)
    (hB : 0 < B)
    (hs_hi0 : 0 ≤ s_hi) (hs_hi : 2 * π ≤ (s_hi : ℝ) ^ 2)
    (hin_pos : 0 ≤ qEval (qExpOddPoly m_in (γ_lo ^ 2 / 2)) (B ^ 2))
    (hout_pos : 0 ≤ qEval (qExpOddPoly m_out (1 / (2 * (S_out : ℚ)))) (B ^ 2)) :
    equicorrStraddle k ρ ≤ (qEquicorrUpperCert k m_in m_out S_out arc_ub γ_lo B s_hi : ℝ) := by
  have hγ_le : (γ_lo : ℝ) ≤ √ρ / √(1 - ρ) := by
    rw [le_div_iff₀ (sqrt_pos.mpr (sub_pos.mpr hρ1)), le_sqrt (by positivity) hρ0.le, mul_pow,
      sq_sqrt (sub_nonneg.mpr hρ1.le)]
    exact hγ
  have hs_le : √(2 * π) ≤ (s_hi : ℝ) :=
    (sqrt_le_sqrt hs_hi).trans_eq (sqrt_sq (Rat.cast_nonneg.mpr hs_hi0))
  let ψ : ℝ → ℝ := fun z => Φ (√ρ / √(1 - ρ) * z) - 1 / 2
  have hψ_int (d : ℕ) : Integrable (fun z => φ z * ψ z ^ d) volume :=
    integrable_gaussianPDFReal_mul_cdf_sub_half_pow _ d
  have hI2 : (1 / 4 - (arc_ub : ℝ) / 2) ≤ ∫ z, φ z * ψ z ^ 2 := by
    rw [integral_gaussianPDFReal_mul_cdf_sub_half_pow_even _ (d := 2) ⟨1, rfl⟩,
      two_mul_integral_Ioi_cdf_sub_half_sq hρ0.le hρ1]
    linarith [show arccos ρ / (2 * π) = (arccos ρ / π) / 2 by ring]
  have hI (d : ℕ) (hd : Even d) :
      (qMomentLower d m_in m_out S_out γ_lo B s_hi : ℝ) ≤ ∫ z, φ z * ψ z ^ d :=
    (le_two_mul_integral_Ioi_cdf_sub_half_pow hS hγ0 hγ_le hB hs_le hin_pos hout_pos).trans_eq
      (integral_gaussianPDFReal_mul_cdf_sub_half_pow_even _ hd).symm
  have hI4 := hI 4 ⟨2, rfl⟩
  have hI6 := hI 6 ⟨3, rfl⟩
  set c0 : ℚ := 1 / 2 ^ (k - 1)
  set c2 : ℚ := 2 * (k.choose 2 : ℚ) / 2 ^ (k - 2)
  set c4 : ℚ := 2 * (k.choose 4 : ℚ) / 2 ^ (k - 4)
  set c6 : ℚ := if 6 ≤ k then 2 * (k.choose 6 : ℚ) / 2 ^ (k - 6) else 0
  have hpoly (x : ℝ) : (1 / 2 - x) ^ k + (1 / 2 + x) ^ k =
      (c0 : ℝ) + (c2 : ℝ) * x ^ 2 + (c4 : ℝ) * x ^ 4 + (c6 : ℝ) * x ^ 6 := by
    simp only [c0, c2, c4, c6]
    interval_cases k <;> norm_num [Nat.choose] <;> ring
  have hpt (z : ℝ) :
      φ z * (Φ ((0 - √ρ * z) / √(1 - ρ)) ^ k + (1 - Φ ((0 - √ρ * z) / √(1 - ρ))) ^ k) =
        (c0 : ℝ) * φ z + (c2 : ℝ) * (φ z * ψ z ^ 2) + (c4 : ℝ) * (φ z * ψ z ^ 4) +
          (c6 : ℝ) * (φ z * ψ z ^ 6) := by
    rw [show (0 - √ρ * z) / √(1 - ρ) = -(√ρ / √(1 - ρ) * z) by ring,
      cdf_gaussianReal_neg one_ne_zero, sub_sub_cancel,
      show 1 - Φ (√ρ / √(1 - ρ) * z) = 1 / 2 - ψ z by ring,
      show Φ (√ρ / √(1 - ρ) * z) = 1 / 2 + ψ z by ring, hpoly]
    ring
  have hcert : (qEquicorrUpperCert k m_in m_out S_out arc_ub γ_lo B s_hi : ℝ) =
      1 - ((c0 : ℝ) + (c2 : ℝ) * (1 / 4 - (arc_ub : ℝ) / 2) +
        (c4 : ℝ) * (qMomentLower 4 m_in m_out S_out γ_lo B s_hi : ℝ) +
        (c6 : ℝ) * (qMomentLower 6 m_in m_out S_out γ_lo B s_hi : ℝ)) := by
    simp only [qEquicorrUpperCert, c0, c2, c4, c6]
    split_ifs <;> push_cast <;> ring
  have hc2 : 0 ≤ (c2 : ℝ) := by positivity
  have hc4 : 0 ≤ (c4 : ℝ) := by positivity
  have hc6 : 0 ≤ (c6 : ℝ) := by
    simp only [c6]
    split_ifs <;> positivity
  have h0 := (integrable_gaussianPDFReal 0 1).const_mul (c0 : ℝ)
  have h2 := (hψ_int 2).const_mul (c2 : ℝ)
  have h4 := (hψ_int 4).const_mul (c4 : ℝ)
  have h6 := (hψ_int 6).const_mul (c6 : ℝ)
  rw [equicorrStraddle, ite_eq_right_iff.mpr fun h => absurd h (by omega), equicorrNonStraddle,
    hcert, integral_congr_ae (ae_of_all _ hpt), integral_add ((h0.fun_add h2).fun_add h4) h6,
    integral_add (h0.fun_add h2) h4, integral_add h0 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  gcongr

end Bounds

end Cslib.ForMathlib.ProbabilityTheory
