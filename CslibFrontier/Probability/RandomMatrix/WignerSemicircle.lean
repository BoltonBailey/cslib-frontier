/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.Complex.CauchyKernel
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Wigner semicircle distribution, Stieltjes transform, and classical quantiles

This module develops the analytic theory of the standard Wigner semicircle distribution supported
on `[-2, 2]` with density `ρ_sc(x) = √(4 - x²) / (2π)` [Wigner][Wigner1955], [Wigner][Wigner1958],
[Anderson, Guionnet, and Zeitouni, Sections 2.1.1 and 2.4][AndersonGuionnetZeitouni2010],
[Tao, Section 2.4][Tao2012]:

1. **Density and Catalan moments**: `wignerSemicircleDensity` is continuous, even, nonnegative,
   supported on `[-2, 2]`, bounded by `π⁻¹`, integrates to `1`, has vanishing odd moments, and has
   even moments `∫ x, x ^ (2 * k) * ρ_sc(x) = catalan k` for every `k : ℕ`.
2. **Stieltjes transform**: for `z : ℂ` in the open upper half-plane (`0 < z.im`),
   `semicircleStieltjes z = ∫ x, (x - z)⁻¹ * ρ_sc(x)` maps into the upper half-plane, satisfies
   `‖semicircleStieltjes z‖ ≤ z.im⁻¹`, and is the unique root with positive imaginary part of the
   quadratic equation `m ^ 2 + z * m + 1 = 0` (`semicircleStieltjes_quadratic`,
   `eq_semicircleStieltjes_of_quadratic`).
3. **Cumulative distribution function and classical quantiles**:
   `semicircleCDF x = ∫_{(-∞, x]} ρ_sc`
   is continuous, monotone, strictly increasing on `[-2, 2]`, equals `0` on `(-∞, -2]` and `1` on
   `[2, ∞)`, satisfies a quantitative linear lower bound in the bulk `[-2 + κ, 2 - κ]` (`0 ≤ κ`),
   and defines unique classical semicircle quantiles `semicircleQuantile m k ∈ (-2, 2)` at level
   `(k + 1 / 2) / m` for every `k : Fin m` [Erdős, Yau, and Yin, Section 2][ErdosYauYin2012].

## Main definitions

* `Cslib.Probability.RandomMatrix.wignerSemicircleDensity`: the semicircle density on `[-2, 2]`.
* `Cslib.Probability.RandomMatrix.semicircleStieltjes`: Stieltjes transform of `ρ_sc`.
* `Cslib.Probability.RandomMatrix.semicircleCDF`: cumulative distribution function of `ρ_sc`.
* `Cslib.Probability.RandomMatrix.semicircleQuantile`: classical eigenvalue locations `γ_{m, k}`.

## Main results

* `Cslib.Probability.RandomMatrix.integral_wignerSemicircleDensity`,
  `Cslib.Probability.RandomMatrix.integral_pow_odd_mul_wignerSemicircleDensity`,
  `Cslib.Probability.RandomMatrix.integral_pow_even_mul_wignerSemicircleDensity`: normalization and
  Catalan moments of the semicircle law.
* `Cslib.Probability.RandomMatrix.semicircleStieltjes_im_pos`,
  `Cslib.Probability.RandomMatrix.norm_semicircleStieltjes_le`,
  `Cslib.Probability.RandomMatrix.semicircleStieltjes_quadratic`,
  `Cslib.Probability.RandomMatrix.eq_semicircleStieltjes_of_quadratic`: upper-half-plane properties
  and characterizing quadratic equation of the semicircle Stieltjes transform.
* `Cslib.Probability.RandomMatrix.continuous_semicircleCDF`,
  `Cslib.Probability.RandomMatrix.strictMonoOn_semicircleCDF`,
  `Cslib.Probability.RandomMatrix.semicircleCDF_sub_ge_bulk`,
  `Cslib.Probability.RandomMatrix.existsUnique_semicircleQuantile`,
  `Cslib.Probability.RandomMatrix.semicircleCDF_semicircleQuantile`: properties of `semicircleCDF`
  and classical bulk quantiles.

## References

* [E. P. Wigner, *Characteristic vectors of bordered matrices with infinite
  dimensions*][Wigner1955]
* [E. P. Wigner, *On the distribution of the roots of certain symmetric matrices*][Wigner1958]
* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random
  Matrices*][AndersonGuionnetZeitouni2010], Sections 2.1.1 and 2.4
* [T. Tao, *Topics in Random Matrix Theory*][Tao2012], Section 2.4
* [L. Erdős, H.-T. Yau, J. Yin, *Rigidity of eigenvalues of generalized Wigner
  matrices*][ErdosYauYin2012], Section 2
-/

public section

namespace Cslib.Probability.RandomMatrix

open MeasureTheory Real Set
open Cslib.ForMathlib.Complex (ofReal_sub_ne_zero_of_im_pos norm_inv_ofReal_sub_le
  im_inv_ofReal_sub)

/-! ### Part 1: The Wigner semicircle density and its Catalan moments -/

/-- The standard Wigner semicircle probability density on `ℝ`, supported on `[-2, 2]`:
`ρ_sc(x) = √(4 - x²) / (2π)` for `|x| ≤ 2` and `0` otherwise. -/
@[expose] noncomputable def wignerSemicircleDensity (x : ℝ) : ℝ :=
  if |x| ≤ 2 then √(4 - x ^ 2) / (2 * π) else 0

private theorem wignerSemicircleDensity_eq_div (x : ℝ) :
    wignerSemicircleDensity x = √(4 - x ^ 2) / (2 * π) := by
  unfold wignerSemicircleDensity
  split_ifs with h
  · rfl
  · rw [sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs x, lt_of_not_ge h]), zero_div]

/-- `wignerSemicircleDensity` is nonnegative everywhere. -/
theorem wignerSemicircleDensity_nonneg (x : ℝ) : 0 ≤ wignerSemicircleDensity x := by
  rw [wignerSemicircleDensity_eq_div]
  positivity

/-- `wignerSemicircleDensity` is strictly positive on the open support `(-2, 2)`. -/
theorem wignerSemicircleDensity_pos {x : ℝ} (hx : |x| < 2) :
    0 < wignerSemicircleDensity x := by
  rw [wignerSemicircleDensity_eq_div]
  have : 0 < 4 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  positivity

/-- `wignerSemicircleDensity` is an even function. -/
@[simp] theorem wignerSemicircleDensity_neg (x : ℝ) :
    wignerSemicircleDensity (-x) = wignerSemicircleDensity x := by
  simp [wignerSemicircleDensity]

/-- `wignerSemicircleDensity` vanishes for `|x| ≥ 2` (including at the boundary `x = ±2`). -/
theorem wignerSemicircleDensity_eq_zero {x : ℝ} (hx : 2 ≤ |x|) :
    wignerSemicircleDensity x = 0 := by
  rw [wignerSemicircleDensity_eq_div, sqrt_eq_zero_of_nonpos (by nlinarith [sq_abs x]), zero_div]

/-- `wignerSemicircleDensity` is continuous on `ℝ`. -/
@[local fun_prop]
theorem continuous_wignerSemicircleDensity : Continuous wignerSemicircleDensity := by
  have h : wignerSemicircleDensity = fun x => √(4 - x ^ 2) / (2 * π) :=
    funext wignerSemicircleDensity_eq_div
  rw [h]
  fun_prop

/-- `wignerSemicircleDensity` is globally bounded above by `π⁻¹`. -/
theorem wignerSemicircleDensity_le_inv_pi (x : ℝ) :
    wignerSemicircleDensity x ≤ π⁻¹ := by
  rw [wignerSemicircleDensity_eq_div]
  have hsqrt : √(4 - x ^ 2) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg x]⟩
  calc √(4 - x ^ 2) / (2 * π) ≤ 2 / (2 * π) := by gcongr
    _ = π⁻¹ := by field_simp

private theorem two_le_abs_of_not_mem_Icc {x : ℝ} (hx : x ∉ Icc (-2 : ℝ) 2) : 2 ≤ |x| :=
  le_of_not_gt fun h => hx (abs_le.mp h.le)

/-- Every polynomial moment integrand `x ↦ x ^ r * wignerSemicircleDensity x` is integrable. -/
theorem integrable_pow_mul_wignerSemicircleDensity (r : ℕ) :
    Integrable (fun x : ℝ => x ^ r * wignerSemicircleDensity x) := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
      fun x hx => ?_)
  by_contra hmem
  exact hx (by simp [wignerSemicircleDensity_eq_zero (two_le_abs_of_not_mem_Icc hmem)])

/-- `wignerSemicircleDensity` is integrable on `ℝ`. -/
theorem integrable_wignerSemicircleDensity : Integrable wignerSemicircleDensity := by
  simpa using integrable_pow_mul_wignerSemicircleDensity 0

/-- Restricting a full-line integral whose integrand vanishes outside `[-2, 2]` to an interval
integral on `[-2, 2]`. -/
private theorem integral_eq_intervalIntegral_neg_two_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (hcompl : ∀ x ∉ Icc (-2 : ℝ) 2, f x = 0)
    (heq : ∀ x, f x = g x) :
    (∫ x : ℝ, f x) = ∫ x in (-2 : ℝ)..2, g x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  exact intervalIntegral.integral_congr fun x _ => heq x

/-- Trigonometric substitution `x = 2 sin θ` on `[-π / 2, π / 2]` for moments of
`wignerSemicircleDensity`. -/
private theorem integral_pow_mul_wignerSemicircleDensity_eq_trig (r : ℕ) :
    (∫ x : ℝ, x ^ r * wignerSemicircleDensity x) =
      (2 ^ (r + 1) / π) * ∫ θ in (-(π / 2))..(π / 2), sin θ ^ r * cos θ ^ 2 := by
  let g : ℝ → ℝ := fun x => x ^ r * (√(4 - x ^ 2) / (2 * π))
  have hsupp : (∫ x : ℝ, x ^ r * wignerSemicircleDensity x) = ∫ x in (-2 : ℝ)..2, g x :=
    integral_eq_intervalIntegral_neg_two_two
      (fun x hx => by
        rw [wignerSemicircleDensity_eq_zero (two_le_abs_of_not_mem_Icc hx), mul_zero])
      (fun x => by simp [g, wignerSemicircleDensity_eq_div])
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := -(π / 2)) (b := π / 2) (f := fun θ => 2 * sin θ) (f' := fun θ => 2 * cos θ) (g := g)
    (fun θ _ => (hasDerivAt_sin θ).const_mul 2) (by fun_prop)
    (by
      dsimp only [g]
      fun_prop)
  simp only [sin_neg, sin_pi_div_two, mul_neg, mul_one] at hsub
  rw [hsupp, ← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le (by linarith [pi_pos])] at hθ
  have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc hθ
  have hsq : √(4 - (2 * sin θ) ^ 2) = 2 * cos θ := by
    rw [show 4 - (2 * sin θ) ^ 2 = (2 * cos θ) ^ 2 by nlinarith [sin_sq_add_cos_sq θ],
      sqrt_sq (by positivity)]
  dsimp only [Function.comp_apply, g]
  rw [hsq, mul_pow, pow_succ]
  field_simp [pi_ne_zero]

/-- Odd moments of the standard Wigner semicircle distribution vanish. -/
theorem integral_pow_odd_mul_wignerSemicircleDensity (k : ℕ) :
    (∫ x : ℝ, x ^ (2 * k + 1) * wignerSemicircleDensity x) = 0 := by
  rw [integral_pow_mul_wignerSemicircleDensity_eq_trig, integral_sin_pow_odd_mul_cos_pow]
  simp

private theorem centralBinom_succ_real (m : ℕ) :
    ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
  have hnat := Nat.succ_mul_centralBinom_succ m
  simp only [Nat.centralBinom_eq_two_mul_choose] at hnat
  rw [mul_comm]
  exact_mod_cast hnat

private theorem prod_odd_div_even_eq_choose (k : ℕ) :
    (∏ i ∈ Finset.range k, ((2 * (i : ℝ) + 1) / (2 * i + 2))) =
      ((2 * k).choose k : ℝ) / 4 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, pow_succ]
    have hcb := centralBinom_succ_real m
    field_simp
    linarith

/-- Shifting `sin θ ^ (2 * k)` from `[-π / 2, π / 2]` to `[0, π]` by `π`-periodicity matches
`integral_sin_pow_even`. -/
private theorem integral_sin_pow_even_symm (k : ℕ) :
    (∫ θ in (-(π / 2))..(π / 2), sin θ ^ (2 * k)) =
      π * ((2 * k).choose k : ℝ) / 4 ^ k := by
  have hper : Function.Periodic (fun θ : ℝ => sin θ ^ (2 * k)) π := fun θ => by
    simp [sin_add_pi, (even_two_mul k).neg_pow]
  have heq := hper.intervalIntegral_add_eq (-(π / 2)) 0
  rw [show -(π / 2) + π = π / 2 by ring, zero_add] at heq
  rw [heq, integral_sin_pow_even, prod_odd_div_even_eq_choose]
  ring

/-- **Catalan moments of the Wigner semicircle distribution**
[Anderson, Guionnet, and Zeitouni, Section 2.1.1][AndersonGuionnetZeitouni2010],
[Tao, Section 2.4.2][Tao2012]: for every `k : ℕ`,
`∫ x, x ^ (2 * k) * wignerSemicircleDensity x = catalan k`. -/
theorem integral_pow_even_mul_wignerSemicircleDensity (k : ℕ) :
    (∫ x : ℝ, x ^ (2 * k) * wignerSemicircleDensity x) = (catalan k : ℝ) := by
  rw [integral_pow_mul_wignerSemicircleDensity_eq_trig (2 * k)]
  have hsplit : (∫ θ in (-(π / 2))..(π / 2), sin θ ^ (2 * k) * cos θ ^ 2) =
      (∫ θ in (-(π / 2))..(π / 2), sin θ ^ (2 * k)) -
        ∫ θ in (-(π / 2))..(π / 2), sin θ ^ (2 * (k + 1)) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [cos_sq', show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    ring
  rw [hsplit, integral_sin_pow_even_symm k, integral_sin_pow_even_symm (k + 1)]
  have hcat : ((k : ℝ) + 1) * (catalan k : ℝ) = ((2 * k).choose k : ℝ) := by
    have hnat := succ_mul_catalan_eq_centralBinom k
    rw [Nat.centralBinom_eq_two_mul_choose] at hnat
    exact_mod_cast hnat
  have hcb := centralBinom_succ_real k
  have hpow : (2 : ℝ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ', pow_mul]
    norm_num
  rw [hpow, pow_succ (4 : ℝ) k]
  apply mul_right_cancel₀ (by positivity : ((k : ℝ) + 1) ≠ 0)
  field_simp [pi_ne_zero]
  nlinarith

/-- The Wigner semicircle density integrates to `1` over `ℝ`. -/
@[simp] theorem integral_wignerSemicircleDensity :
    (∫ x : ℝ, wignerSemicircleDensity x) = 1 := by
  simpa [catalan_zero] using integral_pow_even_mul_wignerSemicircleDensity 0

/-! ### Part 2: Stieltjes transform and characterizing quadratic equation -/

/-- Stieltjes transform of the Wigner semicircle distribution at `z ∈ ℂ`:
`m_sc(z) = ∫ x, (x - z)⁻¹ * ρ_sc(x)`. -/
@[expose] noncomputable def semicircleStieltjes (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)

private theorem integrable_semicircleStieltjes {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun x : ℝ => ((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)) := by
  refine (integrable_wignerSemicircleDensity.const_mul z.im⁻¹).mono'
    (by fun_prop (disch := exact fun _ => ofReal_sub_ne_zero_of_im_pos hz _))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerSemicircleDensity_nonneg x)]
  exact mul_le_mul_of_nonneg_right (norm_inv_ofReal_sub_le hz)
    (wignerSemicircleDensity_nonneg x)

/-- `semicircleStieltjes` maps the open upper half-plane into itself. -/
theorem semicircleStieltjes_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (semicircleStieltjes z).im := by
  have hpt : ∀ x : ℝ, (((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)).im =
      (z.im / ((x - z.re) ^ 2 + z.im ^ 2)) * wignerSemicircleDensity x := fun x => by
    rw [mul_comm, Complex.im_ofReal_mul, im_inv_ofReal_sub, mul_comm]
  have hre : (semicircleStieltjes z).im =
      ∫ x : ℝ, (z.im / ((x - z.re) ^ 2 + z.im ^ 2)) * wignerSemicircleDensity x :=
    (Complex.imCLM.integral_comp_comm (integrable_semicircleStieltjes hz)).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall hpt))
  rw [hre]
  have hf_int : Integrable
      (fun x : ℝ => (z.im / ((x - z.re) ^ 2 + z.im ^ 2)) * wignerSemicircleDensity x) :=
    (Complex.imCLM.integrable_comp (integrable_semicircleStieltjes hz)).congr
      (Filter.Eventually.of_forall hpt)
  refine integral_pos_of_integrable_nonneg_ne_zero
    (by fun_prop (disch := exact fun _ => by positivity)) hf_int
    (fun x => mul_nonneg (by positivity) (wignerSemicircleDensity_nonneg x))
    (ne_of_gt (mul_pos (by positivity) (wignerSemicircleDensity_pos (x := 0) (by norm_num))))

/-- Upper-half-plane norm bound `‖semicircleStieltjes z‖ ≤ (Im z)⁻¹`. -/
theorem norm_semicircleStieltjes_le {z : ℂ} (hz : 0 < z.im) :
    ‖semicircleStieltjes z‖ ≤ z.im⁻¹ := by
  calc ‖semicircleStieltjes z‖
      ≤ ∫ x : ℝ, ‖((x : ℂ) - z)⁻¹ * (wignerSemicircleDensity x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, z.im⁻¹ * wignerSemicircleDensity x := by
        refine integral_mono (integrable_semicircleStieltjes hz).norm
          (integrable_wignerSemicircleDensity.const_mul _) fun x => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerSemicircleDensity_nonneg x)]
        exact mul_le_mul_of_nonneg_right (norm_inv_ofReal_sub_le hz)
          (wignerSemicircleDensity_nonneg x)
    _ = z.im⁻¹ := by rw [integral_const_mul, integral_wignerSemicircleDensity, mul_one]

/-- For `z` in the open upper half-plane, `w ^ 2 + z * w + 1 = 0` has a root with `‖w‖ < 1`. -/
private theorem exists_quadratic_root_norm_lt_one {z : ℂ} (hz : 0 < z.im) :
    ∃ w : ℂ, w ^ 2 + z * w + 1 = 0 ∧ ‖w‖ < 1 ∧ w ≠ 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) (by norm_num : 0 < 2)
  let w₁ : ℂ := (-z + d) / 2
  let w₂ : ℂ := (-z - d) / 2
  have hsum : w₁ + w₂ = -z := by
    dsimp only [w₁, w₂]
    ring
  have hprod : w₁ * w₂ = 1 := by
    dsimp only [w₁, w₂]
    field_simp
    linear_combination -hd
  have hroot₁ : w₁ ^ 2 + z * w₁ + 1 = 0 := by linear_combination w₁ * hsum - hprod
  have hroot₂ : w₂ ^ 2 + z * w₂ + 1 = 0 := by linear_combination w₂ * hsum - hprod
  have hnot_unit : ‖w₁‖ ≠ 1 := by
    intro h1
    have hinv : w₂ = starRingEnd ℂ w₁ := by
      rw [eq_inv_of_mul_eq_one_right hprod, Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
      simp
    have him := congrArg Complex.im (by linear_combination -hsum : z = -(w₁ + w₂))
    rw [hinv] at him
    simp at him
    linarith
  rcases lt_or_gt_of_ne hnot_unit with hlt | hgt
  · exact ⟨w₁, hroot₁, hlt, left_ne_zero_of_mul_eq_one hprod⟩
  · refine ⟨w₂, hroot₂, ?_, right_ne_zero_of_mul_eq_one hprod⟩
    have hnm : ‖w₁‖ * ‖w₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
    rw [eq_inv_of_mul_eq_one_right hnm]
    exact inv_lt_one_of_one_lt₀ hgt

private theorem one_add_mul_exp_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    1 + w * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 : ‖w * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
    rw [show w * Complex.exp ((θ : ℂ) * Complex.I) = -1 by linear_combination h, norm_neg,
      norm_one]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
  linarith

private theorem one_add_mul_exp_neg_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    1 + w * Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 0 := by
  simpa [neg_mul] using one_add_mul_exp_ne_zero hw (-θ)

private theorem exp_mul_I_mul_exp_neg (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem integral_exp_mul_I_pow_succ (w : ℂ) (k : ℕ) :
    (∫ θ in (-π)..π, (w * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + 1)) = 0 := by
  simp_rw [mul_pow, intervalIntegral.integral_const_mul, ← Complex.exp_natCast_mul,
    show ∀ θ : ℝ, ((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
      (((k + 1 : ℕ) : ℂ) * Complex.I) * (θ : ℂ) from fun _ => by ring]
  rw [integral_exp_mul_complex
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) Complex.I_ne_zero)]
  have hper : Complex.exp ((((k + 1 : ℕ) : ℂ) * Complex.I) * (π : ℂ)) =
      Complex.exp ((((k + 1 : ℕ) : ℂ) * Complex.I) * ((-π : ℝ) : ℂ)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(k + 1 : ℕ), ?_⟩
    push_cast
    ring
  rw [hper, sub_self, zero_div, mul_zero]

private theorem integral_geom_sum_exp (w : ℂ) (K : ℕ) :
    (∫ θ in (-π)..π, ∑ j ∈ Finset.range (K + 1), (-w * Complex.exp ((θ : ℂ) * Complex.I)) ^ j) =
      2 * (π : ℂ) := by
  rw [intervalIntegral.integral_finsetSum
      fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _,
    Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range K,
      (∫ θ in (-π)..π, (-w * Complex.exp ((θ : ℂ) * Complex.I)) ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => integral_exp_mul_I_pow_succ (-w) k
  simp only [htail, zero_add, pow_zero, intervalIntegral.integral_const, sub_neg_eq_add,
    Complex.real_smul, mul_one, Complex.ofReal_add]
  ring

/-- Mean-value integral `∫_{-π}^π (1 + w e^{iθ})⁻¹ dθ = 2π` for `‖w‖ < 1`, proved via uniform
geometric-series truncation `∑_{j=0}^K (-w e^{iθ})^j`. -/
private theorem integral_inv_one_add_mul_exp {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ θ in (-π)..π, (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) = 2 * (π : ℂ) := by
  have hgap : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw).eventually
    (gt_mem_nhds (show 0 < ε * (1 - ‖w‖) / (2 * π) by positivity))).exists
  have hK' : 2 * π * (‖w‖ ^ (K + 1) / (1 - ‖w‖)) ≤ ε := by
    have hpow : ‖w‖ ^ (K + 1) ≤ ‖w‖ ^ K :=
      pow_le_pow_of_le_one (norm_nonneg w) hw.le (Nat.le_succ K)
    rw [lt_div_iff₀ (by positivity), mul_comm] at hK
    rw [mul_div_assoc', div_le_iff₀ hgap]
    nlinarith [pi_pos]
  rw [dist_eq_norm, ← integral_geom_sum_exp w K, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable
      (by fun_prop (disch := exact fun _ => one_add_mul_exp_ne_zero hw _)) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  calc ‖∫ θ in (-π)..π, ((1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ -
          ∑ j ∈ Finset.range (K + 1), (-w * Complex.exp ((θ : ℂ) * Complex.I)) ^ j)‖
      ≤ (‖w‖ ^ (K + 1) / (1 - ‖w‖)) * |π - (-π)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        set u : ℂ := -w * Complex.exp ((θ : ℂ) * Complex.I)
        have hu1 : 1 - u ≠ 0 := by
          simpa [u, sub_eq_add_neg] using one_add_mul_exp_ne_zero hw θ
        have hrem : (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ -
            ∑ j ∈ Finset.range (K + 1), u ^ j = u ^ (K + 1) / (1 - u) := by
          have hgs := geom_sum_mul_neg u (K + 1)
          rw [show 1 + w * Complex.exp ((θ : ℂ) * Complex.I) = 1 - u by simp [u]]
          field_simp [hu1]
          linear_combination -hgs
        have hun : ‖u‖ = ‖w‖ := by simp [u, Complex.norm_exp_ofReal_mul_I]
        have hden : 1 - ‖w‖ ≤ ‖1 - u‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) u
          rw [norm_one, hun] at htri
          linarith
        rw [hrem, norm_div, norm_pow, hun]
        gcongr
    _ = 2 * π * (‖w‖ ^ (K + 1) / (1 - ‖w‖)) := by
        rw [show π - (-π) = 2 * π by ring, abs_of_pos (by positivity), mul_comm]
    _ ≤ ε := hK'

/-- Half-period Poisson integral `∫_0^π (1 - w²) / ((1 + w e^{iθ})(1 + w e^{-iθ})) dθ = π`. -/
private theorem integral_poisson_half {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ θ in (0 : ℝ)..π,
      (1 - w ^ 2) / ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
        (1 + w * Complex.exp (-((θ : ℂ) * Complex.I))))) = (π : ℂ) := by
  have hpt (θ : ℝ) :
      (1 - w ^ 2) / ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
        (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))) =
      (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ +
        (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹ - 1 := by
    have h1 := one_add_mul_exp_ne_zero hw θ
    have h2 := one_add_mul_exp_neg_ne_zero hw θ
    field_simp [h1, h2]
    linear_combination w ^ 2 * exp_mul_I_mul_exp_neg θ
  simp_rw [hpt]
  have hc1 : Continuous (fun θ : ℝ => (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by
    fun_prop (disch := exact fun _ => one_add_mul_exp_ne_zero hw _)
  have hc2 : Continuous (fun θ : ℝ => (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹) := by
    fun_prop (disch := exact fun _ => one_add_mul_exp_neg_ne_zero hw _)
  rw [intervalIntegral.integral_sub ((hc1.intervalIntegrable 0 π).add (hc2.intervalIntegrable 0 π))
      intervalIntegrable_const,
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 π) (hc2.intervalIntegrable 0 π)]
  have hcomp : (∫ θ in (0 : ℝ)..π, (1 + w * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹) =
      ∫ θ in (-π)..(0 : ℝ), (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    simpa [neg_zero, neg_mul] using intervalIntegral.integral_comp_neg
      (fun θ : ℝ => (1 + w * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) (a := 0) (b := π)
  rw [hcomp, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (-π) 0) (hc1.intervalIntegrable 0 π),
    integral_inv_one_add_mul_exp hw, intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul, mul_one]
  ring

private theorem intervalIntegral_comp_two_cos_complex {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..π, g (2 * cos θ) * ((-2 * sin θ : ℝ) : ℂ)) =
      ∫ x in (2 : ℝ)..(-2), g x := by
  have hf : ∀ θ ∈ uIcc (0 : ℝ) π, HasDerivAt (fun t => 2 * cos t) (-2 * sin θ) θ := fun θ _ => by
    simpa [neg_mul] using (hasDerivAt_cos θ).const_mul 2
  have hL : IntervalIntegrable (fun θ => g (2 * cos θ) * ((-2 * sin θ : ℝ) : ℂ)) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hR : IntervalIntegrable g volume 2 (-2) := hg.intervalIntegrable _ _
  have hcomp (L : ℂ →L[ℝ] ℝ) :
      L (∫ θ in (0 : ℝ)..π, g (2 * cos θ) * ((-2 * sin θ : ℝ) : ℂ)) =
        L (∫ x in (2 : ℝ)..(-2), g x) := by
    rw [← L.intervalIntegral_comp_comm hL, ← L.intervalIntegral_comp_comm hR]
    have hmul : ∀ θ : ℝ, L (g (2 * cos θ) * ((-2 * sin θ : ℝ) : ℂ)) =
        L (g (2 * cos θ)) * (-2 * sin θ) := fun θ => by
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hmul]
    simpa only [Function.comp_apply, cos_zero, cos_pi, mul_one, mul_neg] using
      intervalIntegral.integral_comp_mul_deriv hf (by fun_prop) (L.continuous.comp hg)
  exact Complex.ext (hcomp Complex.reCLM) (hcomp Complex.imCLM)

/-- Trigonometric form of `semicircleStieltjes z` under `x = 2 cos θ`, `θ ∈ [0, π]`. -/
private theorem semicircleStieltjes_eq_trig_integral {z : ℂ} (hz : 0 < z.im) :
    semicircleStieltjes z =
      ∫ θ in (0 : ℝ)..π, (2 / (π : ℂ)) * ((sin θ : ℂ) ^ 2 / (2 * (cos θ : ℂ) - z)) := by
  let g : ℝ → ℂ := fun x => ((x : ℂ) - z)⁻¹ * ((√(4 - x ^ 2) / (2 * π) : ℝ) : ℂ)
  have hg : Continuous g :=
    (Continuous.inv₀ (by fun_prop) (ofReal_sub_ne_zero_of_im_pos hz)).mul (by fun_prop)
  have hsupp : semicircleStieltjes z = ∫ x in (-2 : ℝ)..2, g x :=
    integral_eq_intervalIntegral_neg_two_two
      (fun x hx => by simp [wignerSemicircleDensity_eq_zero (two_le_abs_of_not_mem_Icc hx)])
      (fun x => by simp [g, wignerSemicircleDensity_eq_div])
  rw [hsupp, ← neg_inj, ← intervalIntegral.integral_symm,
    ← intervalIntegral_comp_two_cos_complex hg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le pi_pos.le] at hθ
  have hsq : √(4 - (2 * cos θ) ^ 2) = 2 * sin θ := by
    rw [show 4 - (2 * cos θ) ^ 2 = (2 * sin θ) ^ 2 by nlinarith [sin_sq_add_cos_sq θ],
      sqrt_sq (mul_nonneg (by norm_num) (sin_nonneg_of_mem_Icc hθ))]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hd : (2 * (cos θ : ℂ) - z) ≠ 0 := by
    simpa using ofReal_sub_ne_zero_of_im_pos hz (2 * cos θ)
  simp only [g, hsq]
  push_cast
  field_simp [hpi, hd]

/-- Joukowsky partial-fraction decomposition of the trigonometric semicircle Stieltjes integrand
when `z = -(w + w⁻¹)` with `‖w‖ < 1`, `w ≠ 0`. -/
private theorem joukowsky_partial_fraction {z w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0)
    (hz_eq : z = -(w + w⁻¹)) (θ : ℝ) :
    (2 / (π : ℂ)) * ((sin θ : ℂ) ^ 2 / (2 * (cos θ : ℂ) - z)) =
      ((w - w⁻¹) / (2 * (π : ℂ))) *
        ((1 - w ^ 2) / ((1 + w * Complex.exp ((θ : ℂ) * Complex.I)) *
          (1 + w * Complex.exp (-((θ : ℂ) * Complex.I))))) -
      ((1 / (π : ℂ)) * (cos θ : ℂ) - (w + w⁻¹) / (2 * (π : ℂ))) := by
  set e₁ := Complex.exp ((θ : ℂ) * Complex.I)
  set e₂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have he : e₁ * e₂ = 1 := exp_mul_I_mul_exp_neg θ
  have he2 : e₂ = e₁⁻¹ := eq_inv_of_mul_eq_one_right he
  have he1 : e₁ ≠ 0 := Complex.exp_ne_zero _
  have h1 : 1 + w * e₁ ≠ 0 := one_add_mul_exp_ne_zero hw θ
  have h2 : 1 + w * e₁⁻¹ ≠ 0 := he2 ▸ one_add_mul_exp_neg_ne_zero hw θ
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hcos : (cos θ : ℂ) = (e₁ + e₁⁻¹) / 2 := by
    rw [← he2, Complex.ofReal_cos, Complex.cos, neg_mul]
  have hsin2 : (sin θ : ℂ) ^ 2 = 1 - ((e₁ + e₁⁻¹) / 2) ^ 2 := by
    have hsc : (sin θ : ℂ) ^ 2 + (cos θ : ℂ) ^ 2 = 1 := by exact_mod_cast sin_sq_add_cos_sq θ
    rw [← hcos]
    linear_combination hsc
  have hdiv : 1 + w * e₁⁻¹ = (e₁ + w) / e₁ := by field_simp [he1]
  have h1' : 1 + e₁ * w ≠ 0 := by simpa only [mul_comm] using h1
  have h2' : e₁ + w ≠ 0 := fun h => h2 (by rw [hdiv, h, zero_div])
  have hfac : 2 * (cos θ : ℂ) - z = w⁻¹ * ((1 + w * e₁) * ((e₁ + w) / e₁)) := by
    rw [hz_eq, hcos]
    field_simp [hw0, he1]
    ring
  rw [hfac, hsin2, hcos, he2, hdiv]
  field_simp [hw0, he1, h1, h1', h2', hpi]
  ring

/-- **Semicircle Stieltjes quadratic equation**
[Anderson, Guionnet, and Zeitouni, Section 2.4][AndersonGuionnetZeitouni2010],
[Tao, Section 2.4.3][Tao2012]: for every `z : ℂ` with `0 < z.im`,
`semicircleStieltjes z ^ 2 + z * semicircleStieltjes z + 1 = 0`. -/
theorem semicircleStieltjes_quadratic {z : ℂ} (hz : 0 < z.im) :
    semicircleStieltjes z ^ 2 + z * semicircleStieltjes z + 1 = 0 := by
  obtain ⟨w, hw_root, hw, hw0⟩ := exists_quadratic_root_norm_lt_one hz
  have hz_eq : z = -(w + w⁻¹) := by
    have hsum : w + z + w⁻¹ = 0 := by
      field_simp [hw0]
      linear_combination hw_root
    linear_combination hsum
  suffices semicircleStieltjes z = w from this ▸ hw_root
  rw [semicircleStieltjes_eq_trig_integral hz]
  simp_rw [joukowsky_partial_fraction hw hw0 hz_eq]
  have hne (θ : ℝ) :=
    mul_ne_zero (one_add_mul_exp_ne_zero hw θ) (one_add_mul_exp_neg_ne_zero hw θ)
  rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop (disch := exact hne)) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_poisson_half hw,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul]
  have hcos : (∫ θ in (0 : ℝ)..π, (cos θ : ℂ)) = 0 := by
    have h := Complex.ofRealCLM.intervalIntegral_comp_comm
      (continuous_cos.intervalIntegrable (μ := volume) 0 π)
    simpa [Complex.ofRealCLM_apply] using h
  rw [hcos, mul_zero, zero_sub, intervalIntegral.integral_const, Complex.real_smul, sub_zero]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp [hpi, hw0]
  ring

/-- `semicircleStieltjes z` is the **unique** root of `w ^ 2 + z * w + 1 = 0` in the open upper
half-plane when `0 < z.im`. -/
theorem eq_semicircleStieltjes_of_quadratic {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hq : w ^ 2 + z * w + 1 = 0) : w = semicircleStieltjes z := by
  set m := semicircleStieltjes z
  have hfac : (w - m) * (w + m + z) = 0 := by
    linear_combination hq - semicircleStieltjes_quadratic hz
  rcases mul_eq_zero.mp hfac with hsub | hsum
  · exact sub_eq_zero.mp hsub
  · exfalso
    have him := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.zero_im] at him
    linarith [semicircleStieltjes_im_pos hz]

/-! ### Part 3: Semicircle CDF, bulk density lower bound, and classical quantiles -/

/-- Cumulative distribution function of the standard Wigner semicircle distribution:
`F_sc(x) = ∫ t in (-∞, x], wignerSemicircleDensity t`. -/
@[expose] noncomputable def semicircleCDF (x : ℝ) : ℝ :=
  ∫ t in Iic x, wignerSemicircleDensity t

/-- `semicircleCDF` is monotone nondecreasing on `ℝ`. -/
theorem semicircleCDF_mono : Monotone semicircleCDF := fun _ _ hxy =>
  setIntegral_mono_set integrable_wignerSemicircleDensity.integrableOn
    (Filter.Eventually.of_forall wignerSemicircleDensity_nonneg)
    (Filter.Eventually.of_forall fun _ ht => le_trans ht hxy)

/-- `semicircleCDF` vanishes on `(-∞, -2]`. -/
theorem semicircleCDF_eq_zero_of_le {x : ℝ} (hx : x ≤ -2) : semicircleCDF x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
    wignerSemicircleDensity_eq_zero (by
      rw [abs_of_nonpos (by linarith [mem_Iic.mp ht])]
      linarith [mem_Iic.mp ht])

/-- `semicircleCDF` equals `1` on `[2, ∞)`. -/
theorem semicircleCDF_eq_one_of_ge {x : ℝ} (hx : 2 ≤ x) : semicircleCDF x = 1 := by
  unfold semicircleCDF
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    wignerSemicircleDensity_eq_zero (by
      have hxt : x < t := not_le.mp ht
      rw [abs_of_pos (by linarith)]
      linarith),
    integral_wignerSemicircleDensity]

/-- `semicircleCDF` takes values in `[0, 1]`. -/
theorem semicircleCDF_mem_Icc (x : ℝ) : semicircleCDF x ∈ Icc 0 1 := by
  refine ⟨setIntegral_nonneg measurableSet_Iic fun t _ => wignerSemicircleDensity_nonneg t, ?_⟩
  rcases le_total x 2 with hx | hx
  · exact (semicircleCDF_mono hx).trans_eq (semicircleCDF_eq_one_of_ge le_rfl)
  · exact (semicircleCDF_eq_one_of_ge hx).le

/-- Increments of `semicircleCDF` equal the integral of `wignerSemicircleDensity` over `(a, b]`. -/
theorem semicircleCDF_sub_eq_setIntegral {a b : ℝ} (hab : a ≤ b) :
    semicircleCDF b - semicircleCDF a = ∫ t in Ioc a b, wignerSemicircleDensity t := by
  have hsplit : semicircleCDF b = semicircleCDF a + ∫ t in Ioc a b, wignerSemicircleDensity t := by
    unfold semicircleCDF
    rw [show Iic b = Iic a ∪ Ioc a b from (Iic_union_Ioc_eq_Iic hab).symm,
      setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ≤ a) (h2 : _ ∈ Ioc a b) =>
        not_lt_of_ge h1 h2.1)
        measurableSet_Ioc integrable_wignerSemicircleDensity.integrableOn
        integrable_wignerSemicircleDensity.integrableOn]
  linarith

/-- By even symmetry of `wignerSemicircleDensity`, the semicircle median is `0`:
`semicircleCDF 0 = 1 / 2`. -/
@[simp] theorem semicircleCDF_zero : semicircleCDF 0 = 1 / 2 := by
  have hL := semicircleCDF_sub_eq_setIntegral (by norm_num : (-2 : ℝ) ≤ 0)
  have hR := semicircleCDF_sub_eq_setIntegral (by norm_num : (0 : ℝ) ≤ 2)
  rw [semicircleCDF_eq_zero_of_le le_rfl, sub_zero,
    ← intervalIntegral.integral_of_le (by norm_num)] at hL
  rw [semicircleCDF_eq_one_of_ge le_rfl,
    ← intervalIntegral.integral_of_le (by norm_num)] at hR
  have hsym := intervalIntegral.integral_comp_neg wignerSemicircleDensity (a := 0) (b := 2)
  simp only [wignerSemicircleDensity_neg, neg_zero] at hsym
  linarith

/-- `semicircleCDF` is globally `π⁻¹`-Lipschitz. -/
theorem abs_semicircleCDF_sub_le (x y : ℝ) :
    |semicircleCDF x - semicircleCDF y| ≤ π⁻¹ * |x - y| := by
  wlog hle : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr (semicircleCDF_mono hle)),
    abs_of_nonneg (sub_nonneg.mpr hle), semicircleCDF_sub_eq_setIntegral hle]
  calc (∫ t in Ioc y x, wignerSemicircleDensity t)
      ≤ ∫ _ in Ioc y x, π⁻¹ :=
        setIntegral_mono_on integrable_wignerSemicircleDensity.integrableOn
          (integrableOn_const (by simp)) measurableSet_Ioc
          fun t _ => wignerSemicircleDensity_le_inv_pi t
    _ = π⁻¹ * (x - y) := by simp [Real.volume_real_Ioc_of_le hle, mul_comm]

/-- `semicircleCDF` is continuous on `ℝ`. -/
theorem continuous_semicircleCDF : Continuous semicircleCDF :=
  (LipschitzWith.of_dist_le_mul (K := ⟨π⁻¹, by positivity⟩) fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_semicircleCDF_sub_le x y).continuous

/-- `semicircleCDF` is strictly increasing on the support `[-2, 2]`. -/
theorem strictMonoOn_semicircleCDF : StrictMonoOn semicircleCDF (Icc (-2) 2) := by
  intro a ha b hb hab
  rw [← sub_pos, semicircleCDF_sub_eq_setIntegral hab.le, ← intervalIntegral.integral_of_le hab.le]
  refine intervalIntegral.integral_pos hab continuous_wignerSemicircleDensity.continuousOn
    (fun t _ => wignerSemicircleDensity_nonneg t)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
      wignerSemicircleDensity_pos (abs_lt.mpr ⟨by linarith [ha.1], by linarith [hb.2]⟩)⟩

/-- Bulk lower bound on `wignerSemicircleDensity`: whenever `0 ≤ κ` and `|x| ≤ 2 - κ`,
`√(κ * (4 - κ)) / (2π) ≤ wignerSemicircleDensity x`. -/
theorem wignerSemicircleDensity_bulk_lower_bound {κ x : ℝ} (hκ : 0 ≤ κ) (hx : |x| ≤ 2 - κ) :
    √(κ * (4 - κ)) / (2 * π) ≤ wignerSemicircleDensity x := by
  have _ := hκ
  rw [wignerSemicircleDensity_eq_div]
  gcongr
  nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2, sq_abs x]

/-- Quantitative linear growth of `semicircleCDF` across a bulk interval `[a, b] ⊆ [-2 + κ, 2 - κ]`
(`0 ≤ κ`). -/
theorem semicircleCDF_sub_ge_bulk {κ a b : ℝ} (hκ : 0 ≤ κ)
    (ha : |a| ≤ 2 - κ) (hb : |b| ≤ 2 - κ) (hab : a ≤ b) :
    (√(κ * (4 - κ)) / (2 * π)) * (b - a) ≤ semicircleCDF b - semicircleCDF a := by
  rw [semicircleCDF_sub_eq_setIntegral hab]
  calc (√(κ * (4 - κ)) / (2 * π)) * (b - a)
      = ∫ _ in Ioc a b, √(κ * (4 - κ)) / (2 * π) := by
        simp [Real.volume_real_Ioc_of_le hab, mul_comm]
    _ ≤ ∫ t in Ioc a b, wignerSemicircleDensity t := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          integrable_wignerSemicircleDensity.integrableOn measurableSet_Ioc fun t ht => ?_
        have hta := abs_le.mp ha
        have htb := abs_le.mp hb
        exact wignerSemicircleDensity_bulk_lower_bound hκ
          (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Every classical quantile level `(k + 1 / 2) / m` (`k : Fin m`) is attained at a unique point
`γ ∈ (-2, 2)` by `semicircleCDF`. -/
theorem existsUnique_semicircleQuantile {m : ℕ} (k : Fin m) :
    ∃! γ : ℝ, γ ∈ Ioo (-2) 2 ∧ semicircleCDF γ = ((k.val : ℝ) + 1 / 2) / (m : ℝ) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr k.pos
  set q : ℝ := ((k.val : ℝ) + 1 / 2) / (m : ℝ)
  have hq0 : 0 < q := div_pos (by positivity) hm
  have hq1 : q < 1 := by
    rw [div_lt_one hm]
    cast_linarith [k.isLt]
  have hivt : q ∈ semicircleCDF '' Icc (-2) 2 :=
    intermediate_value_Icc (by norm_num) continuous_semicircleCDF.continuousOn
      ⟨(semicircleCDF_eq_zero_of_le le_rfl).trans_le hq0.le,
       hq1.le.trans_eq (semicircleCDF_eq_one_of_ge le_rfl).symm⟩
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := hivt
  have hγ_ioo : γ ∈ Ioo (-2) 2 := by
    refine ⟨lt_of_le_of_ne hγ_mem.1 fun h => ?_, lt_of_le_of_ne hγ_mem.2 fun h => ?_⟩
    · rw [← h, semicircleCDF_eq_zero_of_le le_rfl] at hγ_eq
      linarith
    · rw [h, semicircleCDF_eq_one_of_ge le_rfl] at hγ_eq
      linarith
  refine ⟨γ, ⟨hγ_ioo, hγ_eq⟩, fun γ' ⟨hγ'_ioo, hγ'_eq⟩ => ?_⟩
  exact strictMonoOn_semicircleCDF.injOn (Ioo_subset_Icc_self hγ'_ioo) hγ_mem
    (hγ'_eq.trans hγ_eq.symm)

/-- Classical Wigner semicircle eigenvalue location `γ_{m, k} ∈ (-2, 2)` in symmetric midpoint
normalization `semicircleCDF (semicircleQuantile m k) = (k + 1 / 2) / m` for `k : Fin m`
(compare the `1`-indexed `(k + 1) / m` convention of
[Erdős, Yau, and Yin, Section 2][ErdosYauYin2012]). -/
noncomputable def semicircleQuantile (m : ℕ) (k : Fin m) : ℝ :=
  (existsUnique_semicircleQuantile k).choose

/-- Every classical quantile `semicircleQuantile m k` lies strictly inside `(-2, 2)`. -/
theorem semicircleQuantile_mem_Ioo {m : ℕ} (k : Fin m) :
    semicircleQuantile m k ∈ Ioo (-2) 2 :=
  (existsUnique_semicircleQuantile k).choose_spec.1.1

/-- Defining equation of the classical semicircle quantile:
`semicircleCDF (semicircleQuantile m k) = (k + 1 / 2) / m`. -/
@[simp] theorem semicircleCDF_semicircleQuantile {m : ℕ} (k : Fin m) :
    semicircleCDF (semicircleQuantile m k) = ((k.val : ℝ) + 1 / 2) / (m : ℝ) :=
  (existsUnique_semicircleQuantile k).choose_spec.1.2

/-- Uniqueness characterization of `semicircleQuantile m k` from its CDF value. -/
theorem eq_semicircleQuantile_of_semicircleCDF_eq {m : ℕ} {k : Fin m} {γ : ℝ}
    (hγ : semicircleCDF γ = ((k.val : ℝ) + 1 / 2) / (m : ℝ)) :
    γ = semicircleQuantile m k := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr k.pos
  have hioo : γ ∈ Ioo (-2) 2 := by
    refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
    · rw [semicircleCDF_eq_zero_of_le h] at hγ
      linarith [div_pos (by positivity : (0 : ℝ) < k.val + 1 / 2) hm]
    · rw [semicircleCDF_eq_one_of_ge h] at hγ
      have hlt : ((k.val : ℝ) + 1 / 2) / (m : ℝ) < 1 :=
        (div_lt_one hm).mpr (by cast_linarith [k.isLt])
      linarith
  exact (existsUnique_semicircleQuantile k).unique ⟨hioo, hγ⟩
    (existsUnique_semicircleQuantile k).choose_spec.1

/-- Classical semicircle quantiles are strictly increasing in `k : Fin m`. -/
theorem strictMono_semicircleQuantile (m : ℕ) : StrictMono (semicircleQuantile m) := by
  intro j k hjk
  by_contra hge
  have hle := semicircleCDF_mono (le_of_not_gt hge)
  rw [semicircleCDF_semicircleQuantile, semicircleCDF_semicircleQuantile] at hle
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr j.pos
  rw [div_le_div_iff_of_pos_right hm] at hle
  cast_linarith [Fin.lt_def.mp hjk]

end Cslib.Probability.RandomMatrix
