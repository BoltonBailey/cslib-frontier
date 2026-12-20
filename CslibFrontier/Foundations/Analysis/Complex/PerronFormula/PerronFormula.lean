/-
Copyright (c) 2026 PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.PerronFormula.RectangleResidues
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothed Perron vertical integral formula for `x ^ s / (s * (s + 1))`

Unregistered `Cslib.ForMathlib` library infrastructure evaluating the smoothed Cesàro / Riesz
vertical contour integral for `Perron.kernel x s = x ^ s / (s * (s + 1))`:

* For `0 < x ≤ 1` and `σ > 0`, pulling the contour right gives
  `(2 * π * I)⁻¹ • ∫_{(σ)} x ^ s / (s * (s + 1)) ds = 0` (`Perron.formulaLeOne`).
* For `1 < x` and `σ > 0`, pulling the contour left past the simple poles at `s = 0` (residue `1`)
  and `s = -1` (residue `-x⁻¹`) gives
  `(2 * π * I)⁻¹ • ∫_{(σ)} x ^ s / (s * (s + 1)) ds = 1 - 1 / x` (`Perron.formulaGtOne`).

Adapted from `PerronFormula.lean` in `PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0). Pointwise `r ^ 2 + t ^ 2` denominator
bounds and `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` replace `Uniformly.lean`,
duplicate right/left vertical bound proofs, and `Square`-shrinking residue helpers, giving explicit
constants `(π / r) * x ^ σ` (away from `0, -1`) and `x ^ σ` (left, `σ ≤ -3 / 2`) and extending
the zero-value regime to `x = 1`. These declarations are library infrastructure and are not
registered as formalizations of `[Perron1908]`.

## Main definitions

* `Cslib.ForMathlib.Complex.Perron.kernel`: the smoothed Perron integrand
  `fun s : ℂ => (x : ℂ) ^ s / (s * (s + 1))`.

## Main results

* `Cslib.ForMathlib.Complex.Perron.differentiableOn_kernel`: holomorphicity on `{0, -1}ᶜ`.
* `Cslib.ForMathlib.Complex.Perron.integrable_kernel_vertical`: vertical-line integrability away
  from `σ = 0, -1`.
* `Cslib.ForMathlib.Complex.Perron.norm_verticalIntegral_kernel_le_of_dist`,
  `Cslib.ForMathlib.Complex.Perron.norm_verticalIntegral'_kernel_le_left`: explicit vertical
  integral bounds for `r ≤ |σ|, |σ + 1|` and `σ ≤ -3 / 2`.
* `Cslib.ForMathlib.Complex.Perron.contourPull`: contour-pull invariance away from `0` and `-1`.
* `Cslib.ForMathlib.Complex.Perron.formulaLeOne`: smoothed Perron formula for `0 < x ≤ 1`.
* `Cslib.ForMathlib.Complex.Perron.formulaGtOne`: smoothed Perron formula for `1 < x`.

## References

* Adapted from `PrimeNumberTheoremAnd` (commit
  `471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0).
* `[Perron1908]`, §4 (pp. 114–116, Hilfssatz eqs. (19) and (22)) and §5 (pp. 122–124,
  eqs. (32)–(33), (36), (38) for the unsmoothed kernel; p. 131 remark on `∫ f(z) / z^μ dz` for
  `μ ≥ 1`), cited as historical background only; neither the smoothed kernel
  `x ^ s / (s * (s + 1))` nor its value `1 - 1 / x` appears in `[Perron1908]`.
-/

public section

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open scoped Interval

namespace Cslib.ForMathlib.Complex.Perron

/-- The smoothed Perron kernel `x ^ s / (s * (s + 1))`. -/
@[expose] noncomputable def kernel (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ s / (s * (s + 1))

/-- For `x > 0`, `kernel x` is complex-differentiable away from `0` and `-1`. -/
theorem differentiableOn_kernel {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (kernel x) {0, -1}ᶜ := by
  unfold kernel
  simp_rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
  refine (DifferentiableOn.cexp (differentiableOn_id.const_mul _)).div
    (differentiableOn_id.mul (differentiableOn_id.add_const 1)) fun s hs => ?_
  obtain ⟨h0, h1⟩ := not_or.mp hs
  exact mul_ne_zero h0 fun heq => h1 (add_eq_zero_iff_eq_neg.mp heq)

private theorem norm_kernel_le_of_dist {x σ r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (h0 : r ≤ |σ|) (h1 : r ≤ |σ + 1|) (t : ℝ) :
    ‖kernel x (σ + t * I)‖ ≤ x ^ σ * (r ^ 2 + t ^ 2)⁻¹ := by
  have hr0 : r ^ 2 ≤ σ ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) h0
  have hr1 : r ^ 2 ≤ (σ + 1) ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith) h1
  have hs0 : (r ^ 2 + t ^ 2).sqrt ≤ ‖(σ : ℂ) + t * I‖ := by
    rw [Complex.norm_def, normSq_add_mul_I]
    exact sqrt_le_sqrt (by linarith)
  have hs1 : (r ^ 2 + t ^ 2).sqrt ≤ ‖(σ : ℂ) + t * I + 1‖ := by
    rw [show (σ : ℂ) + t * I + 1 = ((σ + 1 : ℝ) : ℂ) + t * I by push_cast; ring,
      Complex.norm_def, normSq_add_mul_I]
    exact sqrt_le_sqrt (by linarith)
  have hprod : r ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ := by
    calc
      r ^ 2 + t ^ 2 = (r ^ 2 + t ^ 2).sqrt * (r ^ 2 + t ^ 2).sqrt :=
        (mul_self_sqrt (by positivity)).symm
      _ ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ :=
        mul_le_mul hs0 hs1 (by positivity) (norm_nonneg _)
  rw [kernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_mul, div_eq_mul_inv]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hprod) (rpow_nonneg hx.le _)

private theorem integrable_inv_sq_add_sq {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => (r ^ 2 + t ^ 2)⁻¹) := by
  have heq (t : ℝ) : (r ^ 2 + t ^ 2)⁻¹ = r⁻¹ ^ 2 * (1 + (r⁻¹ * t) ^ 2)⁻¹ := by
    field_simp [hr.ne']
  simp_rw [heq]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero hr.ne')).const_mul _

private theorem integral_inv_sq_add_sq {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, (r ^ 2 + t ^ 2)⁻¹ = Real.pi / r := by
  have heq (t : ℝ) : (r ^ 2 + t ^ 2)⁻¹ = r⁻¹ ^ 2 * (1 + (r⁻¹ * t) ^ 2)⁻¹ := by
    field_simp [hr.ne']
  simp_rw [heq, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hr)]
  field_simp [hr.ne']

/-- For `x > 0` and `σ ∉ {0, -1}`, `t ↦ kernel x (σ + t * I)` is integrable on `ℝ`. -/
theorem integrable_kernel_vertical {x σ : ℝ} (hx : 0 < x) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ -1) :
    Integrable (fun t : ℝ => kernel x (σ + t * I)) := by
  let r := min |σ| |σ + 1|
  have hr : 0 < r := lt_min (abs_pos.mpr hσ0) (abs_pos.mpr fun h => hσ1 (by linarith))
  have hcont : Continuous fun t : ℝ => kernel x (σ + t * I) :=
    (differentiableOn_kernel hx).continuousOn.comp_continuous (by fun_prop) fun t =>
      not_or.mpr ⟨fun h => hσ0 (by simpa using congrArg Complex.re h),
        fun h => hσ1 (by simpa using congrArg Complex.re h)⟩
  refine ((integrable_inv_sq_add_sq hr).const_mul (x ^ σ)).mono
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_of_nonneg (by positivity)]
  exact norm_kernel_le_of_dist hx hr (min_le_left _ _) (min_le_right _ _) t

/-- Explicit vertical integral bound whenever `σ` stays at distance at least `r > 0` from both
`0` and `-1`. -/
theorem norm_verticalIntegral_kernel_le_of_dist {x σ r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (h0 : r ≤ |σ|) (h1 : r ≤ |σ + 1|) :
    ‖VerticalIntegral (kernel x) σ‖ ≤ Real.pi / r * x ^ σ := by
  have hint : Integrable (fun t : ℝ => kernel x (σ + t * I)) :=
    integrable_kernel_vertical hx (fun h => by simp [h] at h0; linarith)
      (fun h => by simp [h] at h1; linarith)
  calc
    ‖VerticalIntegral (kernel x) σ‖ = ‖∫ t : ℝ, kernel x (σ + t * I)‖ := by
      simp [VerticalIntegral]
    _ ≤ ∫ t : ℝ, ‖kernel x (σ + t * I)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, x ^ σ * (r ^ 2 + t ^ 2)⁻¹ :=
        integral_mono hint.norm ((integrable_inv_sq_add_sq hr).const_mul _)
          (norm_kernel_le_of_dist hx hr h0 h1)
    _ = Real.pi / r * x ^ σ := by
        rw [integral_const_mul, integral_inv_sq_add_sq hr, mul_comm]

/-- Left-half-plane normalized vertical integral bound for `σ ≤ -3 / 2`. -/
theorem norm_verticalIntegral'_kernel_le_left {x σ : ℝ} (hx : 0 < x) (hσ : σ ≤ -3 / 2) :
    ‖VerticalIntegral' (kernel x) σ‖ ≤ x ^ σ := by
  have hbase := norm_verticalIntegral_kernel_le_of_dist hx (by norm_num : (0 : ℝ) < 1 / 2)
    (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  rw [VerticalIntegral', norm_smul]
  have hc : ‖(1 / (2 * Real.pi * I) : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    simp [abs_of_pos Real.pi_pos]
  rw [hc]
  calc
    (2 * Real.pi)⁻¹ * ‖VerticalIntegral (kernel x) σ‖
        ≤ (2 * Real.pi)⁻¹ * (Real.pi / (1 / 2) * x ^ σ) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = x ^ σ := by field_simp [Real.pi_ne_zero]

private theorem tendsto_horizontal_kernel_zero {x : ℝ} (hx : 0 < x) (σ' σ'' : ℝ) :
    Tendsto (fun y : ℝ => ∫ σ in σ'..σ'', kernel x (σ + y * I)) (atBot ⊔ atTop) (𝓝 0) := by
  let M := max (x ^ σ') (x ^ σ'')
  have hM : ∀ σ ∈ [[σ', σ'']], x ^ σ ≤ M := fun σ hσ => by
    rcases le_total x 1 with hx1 | hx1
    · exact (rpow_le_rpow_of_exponent_ge hx hx1 hσ.1).trans (by
        rcases min_cases σ' σ'' with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [M, hm])
    · exact (rpow_le_rpow_of_exponent_le hx1 hσ.2).trans (by
        rcases max_cases σ' σ'' with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [M, hm])
  have hbound : ∀ y : ℝ, y ≠ 0 →
      ‖∫ σ in σ'..σ'', kernel x (σ + y * I)‖ ≤ M * |σ'' - σ'| / y ^ 2 := fun y hy => by
    have hpt : ∀ σ ∈ [[σ', σ'']], ‖kernel x (σ + y * I)‖ ≤ M / y ^ 2 := fun σ hσ => by
      have hs0 : |y| ≤ ‖(σ : ℂ) + y * I‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + y * I)
      have hs1 : |y| ≤ ‖(σ : ℂ) + y * I + 1‖ := by
        simpa using Complex.abs_im_le_norm ((σ : ℂ) + y * I + 1)
      have hden : y ^ 2 ≤ ‖(σ : ℂ) + y * I‖ * ‖(σ : ℂ) + y * I + 1‖ := by
        simpa [sq, sq_abs] using mul_le_mul hs0 hs1 (abs_nonneg y) (norm_nonneg _)
      rw [kernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_mul]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact div_le_div₀ (le_trans (rpow_nonneg hx.le _) (hM σ hσ)) (hM σ hσ)
        (sq_pos_iff.mpr hy) hden
    calc
      ‖∫ σ in σ'..σ'', kernel x (σ + y * I)‖ ≤ (M / y ^ 2) * |σ'' - σ'| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => hpt σ (uIoc_subset_uIcc hσ)
      _ = M * |σ'' - σ'| / y ^ 2 := by ring
  have hlim : Tendsto (fun y : ℝ => M * |σ'' - σ'| / y ^ 2) (atBot ⊔ atTop) (𝓝 0) := by
    have hsq : Tendsto (fun y : ℝ => y ^ 2) (atBot ⊔ atTop) atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_sup.mpr ⟨tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop⟩)).congr fun y =>
          sq_abs y
    simpa using tendsto_const_nhds.div_atTop hsq
  refine squeeze_zero_norm' ?_ hlim
  have hne : ∀ᶠ y : ℝ in atBot ⊔ atTop, y ≠ 0 :=
    mem_sup.mpr ⟨(eventually_lt_atBot (0 : ℝ)).mono fun _ h => h.ne,
      (eventually_gt_atTop (0 : ℝ)).mono fun _ h => h.ne'⟩
  exact hne.mono hbound

/-- Contour-pull invariance for `kernel x`: two vertical integrals agree when `0` and `-1` lie
outside `[[σ', σ'']]`. -/
theorem contourPull {x σ' σ'' : ℝ} (hx : 0 < x) (h0 : 0 ∉ [[σ', σ'']]) (h1 : -1 ∉ [[σ', σ'']]) :
    VerticalIntegral (kernel x) σ' = VerticalIntegral (kernel x) σ'' := by
  refine verticalIntegral_eq_verticalIntegral ((differentiableOn_kernel hx).mono ?_)
    ((tendsto_horizontal_kernel_zero hx σ' σ'').mono_left le_sup_left)
    ((tendsto_horizontal_kernel_zero hx σ' σ'').mono_left le_sup_right)
    (integrable_kernel_vertical hx (fun h => h0 (h ▸ left_mem_uIcc))
      (fun h => h1 (h ▸ left_mem_uIcc)))
    (integrable_kernel_vertical hx (fun h => h0 (h ▸ right_mem_uIcc))
      (fun h => h1 (h ▸ right_mem_uIcc)))
  rintro s ⟨hs, _⟩ (rfl | rfl)
  · exact h0 (by simpa using hs)
  · exact h1 (by simpa using hs)

/-- Perron's smoothed vertical integral formula for `0 < x ≤ 1`: for any `σ > 0`,
`(2 * π * I)⁻¹ • ∫_{(σ)} x ^ s / (s * (s + 1)) ds = 0`. -/
theorem formulaLeOne {x σ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hσ : 0 < σ) :
    VerticalIntegral' (kernel x) σ = 0 := by
  have hconst : ∀ᶠ σ' : ℝ in atTop,
      VerticalIntegral (kernel x) σ' = VerticalIntegral (kernel x) σ :=
    (eventually_gt_atTop 0).mono fun σ' hσ' =>
      contourPull hx (notMem_uIcc_of_lt hσ' hσ) (notMem_uIcc_of_lt (by linarith) (by linarith))
  have hbound : ∀ᶠ σ' : ℝ in atTop, ‖VerticalIntegral (kernel x) σ'‖ ≤ Real.pi / σ' :=
    (eventually_gt_atTop 1).mono fun σ' hσ' => by
      have h1 : Real.pi / σ' * x ^ σ' ≤ Real.pi / σ' * 1 :=
        mul_le_mul_of_nonneg_left (rpow_le_one hx.le hx1 (by linarith)) (by positivity)
      have hnorm := norm_verticalIntegral_kernel_le_of_dist (r := σ') hx (by linarith)
        (by rw [abs_of_pos (zero_lt_one.trans hσ')])
        (by rw [abs_of_pos (by linarith : (0 : ℝ) < σ' + 1)]; linarith)
      linarith
  have htend : Tendsto (VerticalIntegral (kernel x)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound (by simpa using tendsto_const_nhds.div_atTop tendsto_id)
  have hzero : VerticalIntegral (kernel x) σ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) htend
  simp [VerticalIntegral', hzero]

private theorem kernel_sub_inv_isBigO_zero {x : ℝ} (hx : 0 < x) :
    ((kernel x) - fun s => (1 : ℂ) / s) =O[𝓝[≠] 0] (1 : ℂ → ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hlim : Tendsto (fun s : ℂ => ((x : ℂ) ^ s - 1) / s - (x : ℂ) ^ s / (s + 1)) (𝓝[≠] 0)
      (𝓝 (deriv (fun s : ℂ => (x : ℂ) ^ s) 0 - (x : ℂ) ^ (0 : ℂ) / (0 + 1))) := by
    refine Tendsto.sub ?_ (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    · have hd : HasDerivAt (fun s : ℂ => (x : ℂ) ^ s) (deriv (fun s : ℂ => (x : ℂ) ^ s) 0) 0 :=
        (differentiableAt_id.const_cpow (.inl hx0) :
          DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) 0).hasDerivAt
      exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s => by simp [slope_def_field]
    · exact ((continuous_id.const_cpow (.inl hx0)).tendsto 0).div
        (tendsto_id.add tendsto_const_nhds) (by norm_num)
  have hbig : (fun s : ℂ => ((x : ℂ) ^ s - 1) / s - (x : ℂ) ^ s / (s + 1)) =O[𝓝[≠] 0]
      (1 : ℂ → ℂ) :=
    hlim.norm.isBoundedUnder_le.isBigO_one ℂ
  refine hbig.congr' ?_ .rfl
  filter_upwards [sdiff_mem_nhdsWithin_compl
    (isOpen_compl_singleton.mem_nhds (by norm_num : (0 : ℂ) ≠ -1)) {0}] with s ⟨hs1, hs0⟩
  have hs0' : s ≠ 0 := hs0
  have hs1' : s + 1 ≠ 0 := fun h => hs1 (add_eq_zero_iff_eq_neg.mp h)
  simp only [Pi.sub_apply, kernel]
  field_simp [hs0', hs1']
  ring

private theorem kernel_sub_neg_inv_isBigO_neg_one {x : ℝ} (hx : 0 < x) :
    ((kernel x) - fun s => -(x : ℂ)⁻¹ / (s + 1)) =O[𝓝[≠] (-1)] (1 : ℂ → ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hlim : Tendsto
      (fun s : ℂ => (x : ℂ) ^ s / s - ((x : ℂ) ^ s - (x : ℂ) ^ (-1 : ℂ)) / (s - -1))
      (𝓝[≠] (-1))
      (𝓝 ((x : ℂ) ^ (-1 : ℂ) / -1 - deriv (fun s : ℂ => (x : ℂ) ^ s) (-1))) := by
    refine Tendsto.sub (tendsto_nhdsWithin_of_tendsto_nhds ?_) ?_
    · exact ((continuous_id.const_cpow (.inl hx0)).tendsto (-1)).div tendsto_id (by norm_num)
    · have hd : HasDerivAt (fun s : ℂ => (x : ℂ) ^ s)
          (deriv (fun s : ℂ => (x : ℂ) ^ s) (-1)) (-1) :=
        (differentiableAt_id.const_cpow (.inl hx0) :
          DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) (-1)).hasDerivAt
      exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s => by
        simp [slope_def_field, sub_neg_eq_add]
  have hbig : (fun s : ℂ => (x : ℂ) ^ s / s - ((x : ℂ) ^ s - (x : ℂ) ^ (-1 : ℂ)) / (s - -1))
      =O[𝓝[≠] (-1)] (1 : ℂ → ℂ) :=
    hlim.norm.isBoundedUnder_le.isBigO_one ℂ
  refine hbig.congr' ?_ .rfl
  filter_upwards [sdiff_mem_nhdsWithin_compl
    (isOpen_compl_singleton.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0)) {-1}] with s ⟨hs0, hs1⟩
  have hs0' : s ≠ 0 := hs0
  have hs1' : s + 1 ≠ 0 := fun h => hs1 (add_eq_zero_iff_eq_neg.mp h)
  simp only [Pi.sub_apply, kernel, cpow_neg_one]
  field_simp [hs0', hs1']
  ring

private theorem residuePull1 {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    VerticalIntegral' (kernel x) σ = 1 + VerticalIntegral' (kernel x) (-1 / 2) := by
  refine verticalIntegral'_sub_eq_of_simple_pole (p := 0) ⟨by norm_num, hσ⟩
    ((differentiableOn_kernel hx).mono fun s ⟨hs, hs0⟩ hc => hc.elim (fun h => hs0 h) fun h => by
      rw [Set.mem_singleton_iff] at h
      have hre : s.re = -1 := by simp [h]
      linarith [hs.1.1, hre])
    (by simpa [sub_zero] using kernel_sub_inv_isBigO_zero hx)
    ((tendsto_horizontal_kernel_zero hx (-1 / 2) σ).mono_left le_sup_left)
    ((tendsto_horizontal_kernel_zero hx (-1 / 2) σ).mono_left le_sup_right)
    (integrable_kernel_vertical hx (by norm_num) (by norm_num))
    (integrable_kernel_vertical hx hσ.ne' (by linarith))

private theorem residuePull2 {x : ℝ} (hx : 0 < x) :
    VerticalIntegral' (kernel x) (-1 / 2) =
      -(x : ℂ)⁻¹ + VerticalIntegral' (kernel x) (-3 / 2) := by
  refine verticalIntegral'_sub_eq_of_simple_pole (p := -1) ⟨by norm_num, by norm_num⟩
    ((differentiableOn_kernel hx).mono fun s ⟨hs, hs1⟩ hc => hc.elim (fun h => by
      have hre : s.re = 0 := by simp [h]
      linarith [hs.1.2, hre]) fun h => hs1 h)
    (by simpa [sub_neg_eq_add] using kernel_sub_neg_inv_isBigO_neg_one hx)
    ((tendsto_horizontal_kernel_zero hx (-3 / 2) (-1 / 2)).mono_left le_sup_left)
    ((tendsto_horizontal_kernel_zero hx (-3 / 2) (-1 / 2)).mono_left le_sup_right)
    (integrable_kernel_vertical hx (by norm_num) (by norm_num))
    (integrable_kernel_vertical hx (by norm_num) (by norm_num))

/-- Perron's smoothed vertical integral formula for `1 < x`: for any `σ > 0`,
`(2 * π * I)⁻¹ • ∫_{(σ)} x ^ s / (s * (s + 1)) ds = 1 - 1 / x`. -/
theorem formulaGtOne {x σ : ℝ} (hx1 : 1 < x) (hσ : 0 < σ) :
    VerticalIntegral' (kernel x) σ = 1 - 1 / (x : ℂ) := by
  have hx : 0 < x := zero_lt_one.trans hx1
  have hconst : ∀ᶠ σ' : ℝ in atBot,
      VerticalIntegral' (kernel x) σ' = VerticalIntegral' (kernel x) (-3 / 2) :=
    (eventually_le_atBot (-3 / 2)).mono fun σ' hσ' => by
      simp only [VerticalIntegral']
      congr 1
      exact contourPull hx (notMem_uIcc_of_gt (by linarith) (by norm_num))
        (notMem_uIcc_of_gt (by linarith) (by norm_num))
  have htend : Tendsto (VerticalIntegral' (kernel x)) atBot (𝓝 0) :=
    squeeze_zero_norm'
      ((eventually_le_atBot (-3 / 2)).mono fun σ' hσ' =>
        norm_verticalIntegral'_kernel_le_left hx hσ')
      (tendsto_rpow_atBot_of_base_gt_one x hx1)
  have hzero : VerticalIntegral' (kernel x) (-3 / 2) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) htend
  rw [residuePull1 hx hσ, residuePull2 hx, hzero, add_zero, one_div]
  ring

end Cslib.ForMathlib.Complex.Perron
