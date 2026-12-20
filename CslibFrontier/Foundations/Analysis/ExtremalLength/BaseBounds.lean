/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.ExtremalLength.Capacity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.SmoothSwitch
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Base bounds for the capacity of a two-slit ring

The two-slit ring `T(κ)` is the condenser with plates `[0, κ ^ 2]` and `[1, ∞]` on the real axis.
Its capacity is `2 K(κ) / K'(κ)` ([Dubinin2014], Exercises 5.5(1)–(2), p. 154, stated as an
exercise). This file proves two elementary bounds on it, with no elliptic integrals, in the
normalizations of #10482, milestone 6:

* the **semicircle lower bound** `(2 / π) * log ((1 + κ²) / (1 - κ²)) ≤ condenserCap`
  (`Cslib.ForMathlib.Complex.ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit`, with `s = κ ^ 2`);
* the **annulus upper bound** `condenserCap ≤ 2 * π / log (1 / t)` for `κ ^ 2 = 4 t / (1 + t) ^ 2`,
  i.e. `2 * π / log ((1 + κ') / (1 - κ'))` (`Cslib.ForMathlib.Complex.condenserCap_twoSlit_le`).

Both are far from sharp for small `κ`; the Landen steps of the next stage (degree-2 maps, through
the pull-back lemma `Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational`) sharpen them.

## Main results

* `Cslib.ForMathlib.Complex.ofReal_two_div_pi_mul_log_le_lintegral`: a `C¹` function that is `0` at
  `c - r` and `1` at `c + r` for `r ∈ (a, b)` has Dirichlet energy at least
  `(2 / π) * log (b / a)`. Each semicircle of radius `r` about `c` joins the two points; the
  fundamental theorem of calculus, the Cauchy–Schwarz inequality on the circle and polar
  coordinates give the bound.
* `Cslib.ForMathlib.Complex.condenserCap_closedBall_le`: the condenser with plates the closed disc
  of radius `ρ₁` and `{ρ₂ ≤ ‖z‖}` has capacity at most `2 * π / log (ρ₂ / ρ₁)`, the upper half of
  the classical annulus value ([Ahlfors2010], p. 53; [Dubinin2014], Exercise 1.2(6), p. 12, and
  the computation in the proof of Theorem 1.7, p. 5). The test functions are radial `C¹` ramps
  whose derivative is `∝ 1 / r` on a plateau `[a, b]`; their energies tend to the bound as the
  plateau fills the annulus.
* `Cslib.ForMathlib.Complex.ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit` and
  `Cslib.ForMathlib.Complex.condenserCap_twoSlit_le`: the two bounds for the two-slit ring. The
  upper bound pulls the annulus back by the Möbius map
  `m_t(z) = (-(1 + t) z + 2 t) / ((1 + t) z - 2)`, which sends `[0, 4 t / (1 + t) ^ 2]` onto
  `[-t, t]`, `[1, ∞]` into `{|y| ≥ 1} ∪ {∞}` and `∞` to `-1`.

## Implementation notes

Both bounds are proved here. The semicircle bound is not stated in either text cited above; it is
an assembly of the rectangle and annulus values, the parallel law and comparison ([Ahlfors2010],
§4-2, pp. 52–53, (4-5), p. 56, and Theorem 4-1, p. 54). The radial ramps of the annulus bound are
built from `Cslib.smoothSwitch`. Polar coordinates come from Mathlib's
`Complex.lintegral_comp_polarCoord_symm`; Tau Ceti's circle-integral library was not needed.
-/

public section

open MeasureTheory Set Filter Topology Real
open scoped Polynomial
open scoped ENNReal

namespace Cslib.ForMathlib.Complex

open _root_.Complex

variable {v : ℂ → ℝ}

/-- **Polar coordinates about `c`.** The Lebesgue integral of a measurable function `G : ℂ → ℝ≥0∞`
is the iterated integral over `r ∈ (0, ∞)` and `θ ∈ (-π, π)` with Jacobian `r`. -/
private theorem lintegral_eq_setLIntegral_polar {G : ℂ → ℝ≥0∞} (hG : Measurable G) (c : ℂ) :
    ∫⁻ z, G z = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
      ENNReal.ofReal r * G (c + r * exp (θ * I)) := by
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (c + p.1 * exp (p.2 * I)) := by
    fun_prop
  rw [← lintegral_add_left_eq_self G c, ← Complex.lintegral_comp_polarCoord_symm,
    ← setLIntegral_prod _ hmeas.aemeasurable, ← Measure.volume_eq_prod]
  refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p _ => ?_
  simp [Complex.polarCoord_symm_apply, exp_mul_I, ← ofReal_cos, ← ofReal_sin, smul_eq_mul]

/-- **The circle lower bound for capacity.** If a `C¹` function `v` is `0` at `c - r` and `1` at
`c + r` for every `r ∈ (a, b)`, then its Dirichlet energy is at least `(2 / π) * log (b / a)`:
on each circle about `c` of radius `r ∈ (a, b)` its squared gradient integrates to at least
`2 / (π * r ^ 2)` (`div_le_integral_norm_fderiv_sq_circle`), and polar coordinates sum these. -/
theorem ofReal_two_div_pi_mul_log_le_lintegral (hv : ContDiff ℝ 1 v) (c : ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (h0 : ∀ r ∈ Ioo a b, v (c - r) = 0)
    (h1 : ∀ r ∈ Ioo a b, v (c + r) = 1) :
    ENNReal.ofReal (2 / π * Real.log (b / a)) ≤ ∫⁻ z, ‖fderiv ℝ v z‖ₑ ^ 2 := by
  rw [lintegral_eq_setLIntegral_polar
    ((hv.continuous_fderiv one_ne_zero).eNorm.measurable.pow_const 2) c]
  refine le_trans ?_ (lintegral_mono_set (s := Ioo a b) fun _ hr => ha.trans hr.1)
  rw [← integral_inv_of_pos ha (ha.trans_le hab), ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal (f := fun r : ℝ => 2 / π * r⁻¹)
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun _ (hr : _ ∈ Icc a b) =>
        (ha.trans_le hr.1).ne')).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun _ hr =>
        mul_nonneg (by positivity) (inv_nonneg.mpr (ha.trans hr.1).le))]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  have hr0 : 0 < r := ha.trans hr.1
  set N : ℝ → ℝ := fun θ => ‖fderiv ℝ v (c + r * exp (θ * I))‖
  have hD : Continuous fun θ => fderiv ℝ v (circleMap c r θ) :=
    (hv.continuous_fderiv one_ne_zero).comp (continuous_circleMap c r)
  have hN : Continuous N := hD.norm
  have hN2 : Continuous fun θ => N θ ^ 2 := hN.pow 2
  have harc {α β : ℝ} (hαβ : α ≤ β) :
      |v (circleMap c r β) - v (circleMap c r α)| ≤ r * ∫ θ in α..β, N θ := by
    have hc : Continuous fun θ => fderiv ℝ v (circleMap c r θ) (circleMap 0 r θ * I) :=
      hD.clm_apply ((continuous_circleMap 0 r).mul continuous_const)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => v (circleMap c r θ))
        (fun θ _ => ((hv.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt θ
          (hasDerivAt_circleMap c r θ)) (hc.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs hαβ).trans <|
      intervalIntegral.integral_mono_on hαβ (hc.abs.intervalIntegrable _ _)
        ((continuous_const.mul hN).intervalIntegrable _ _) fun θ _ => by
          simpa [N, circleMap, norm_exp_ofReal_mul_I, abs_of_nonneg hr0.le, mul_comm] using
            (fderiv ℝ v (circleMap c r θ)).le_opNorm (circleMap 0 r θ * I)
  have hup := harc pi_pos.le
  have hlo := harc (α := -π) (β := 0) (by linarith [pi_pos])
  simp only [circleMap, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, exp_pi_mul_I,
    ofReal_neg, neg_mul, exp_neg_pi_mul_I, mul_neg_one, ← sub_eq_add_neg, h0 r hr, h1 r hr,
    zero_sub, sub_zero, abs_neg, abs_one] at hup hlo
  have hcs : ∫ θ in (-π)..π, 2 * (1 / (π * r)) * N θ ≤
      ∫ θ in (-π)..π, (N θ ^ 2 + (1 / (π * r)) ^ 2) :=
    intervalIntegral.integral_mono (by linarith [pi_pos])
      ((continuous_const.mul hN).intervalIntegrable _ _)
      ((hN2.add continuous_const).intervalIntegrable _ _)
      fun θ => by nlinarith [sq_nonneg (N θ - 1 / (π * r))]
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hN.intervalIntegrable _ _) (hN.intervalIntegrable _ _),
    intervalIntegral.integral_add (hN2.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hcs
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (hN2.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun _ => sq_nonneg _), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos]), ← ENNReal.ofReal_mul hr0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hm : 2 / π * r⁻¹ = 2 * (1 / (π * r)) * 2 - r * ((π - -π) * (1 / (π * r)) ^ 2) := by
    field_simp [pi_pos.ne']
    ring
  nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ r * ((∫ θ in (-π)..0, N θ) + ∫ θ in 0..π, N θ) by
    linarith) (by positivity : 0 ≤ 2 * (1 / (π * r))), mul_le_mul_of_nonneg_left hcs hr0.le]

/-! ### The annulus upper bound -/

/-- **The annulus upper bound.** For `0 < ρ₁ < ρ₂`, the condenser with plates the closed disc of
radius `ρ₁` and the exterior `{ρ₂ ≤ ‖z‖}` has capacity at most `2 * π / log (ρ₂ / ρ₁)`. Only this
upper half of the classical value of the round annulus is proved ([Ahlfors2010], p. 53;
[Dubinin2014], Exercise 1.2(6), p. 12). The smoothing loss of the plateau ramps disappears in the
limit. -/
theorem condenserCap_closedBall_le {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂) :
    condenserCap (Metric.closedBall 0 ρ₁) {z | ρ₂ ≤ ‖z‖} ≤
      ENNReal.ofReal (2 * π / Real.log (ρ₂ / ρ₁)) := by
  have hK : 1 < ρ₂ / ρ₁ := (one_lt_div h1).mpr h12
  have hcont : ContinuousAt (fun s : ℝ => ENNReal.ofReal (2 * π / Real.log (ρ₂ / ρ₁ / s ^ 2))) 1 :=
    ENNReal.continuous_ofReal.continuousAt.comp <| by
      fun_prop (disch := simp [h1.ne', (h1.trans h12).ne', (Real.log_pos hK).ne'])
  refine ge_of_tendsto (by simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds <|
    (continuousAt_id.pow 2).eventually_lt continuousAt_const (by simpa using hK)]
    with s (hs : 1 < s) hsK
  have hab : ρ₁ * s < ρ₂ / s := (lt_div_iff₀ (by linarith)).2 <| by
    nlinarith [(lt_div_iff₀' h1).1 (show s ^ 2 < ρ₂ / ρ₁ from hsK)]
  obtain ⟨a₀, hρ₁a₀, h1'⟩ := exists_between (lt_mul_of_one_lt_right h1 hs)
  obtain ⟨b₀, h3, hb₀ρ₂⟩ := exists_between (div_lt_self (h1.trans h12) hs)
  have h0 : 0 < a₀ := h1.trans hρ₁a₀
  let χ (r : ℝ) : ℝ :=
    Cslib.smoothSwitch a₀ (ρ₁ * s) r * (1 - Cslib.smoothSwitch (ρ₂ / s) b₀ r) / max r a₀
  let J : ℝ := ∫ r in a₀..b₀, χ r
  let g (x : ℝ) : ℝ := (∫ r in a₀..x, χ r) / J
  have hχ_cont : Continuous χ := ((Cslib.continuous_smoothSwitch a₀ _).mul
    (continuous_const.sub (Cslib.continuous_smoothSwitch _ b₀))).div
    (continuous_id.max continuous_const) fun r => (h0.trans_le (le_max_right r a₀)).ne'
  have hχ_nn (r : ℝ) : 0 ≤ χ r := div_nonneg (mul_nonneg (Cslib.smoothSwitch_nonneg _ _ _)
    (sub_nonneg.mpr (Cslib.smoothSwitch_le_one _ _ _))) (h0.le.trans (le_max_right r a₀))
  have hχ_zero {r : ℝ} (hr : r ≤ a₀ ∨ b₀ ≤ r) : χ r = 0 := by
    rcases hr with hr | hr <;>
      simp [χ, Cslib.smoothSwitch_of_le, Cslib.smoothSwitch_of_ge, h1', h3, hr]
  have hint0 {c d : ℝ} (h : ∀ r ∈ uIcc c d, χ r = 0) : ∫ r in c..d, χ r = 0 :=
    (intervalIntegral.integral_congr h).trans intervalIntegral.integral_zero
  have hlogJ : Real.log (ρ₂ / s / (ρ₁ * s)) ≤ J := by
    rw [← integral_inv_of_pos (h0.trans h1') (h0.trans (h1'.trans hab))]
    refine (intervalIntegral.integral_congr fun r hr => ?_).trans_le
      (intervalIntegral.integral_mono_interval h1'.le hab.le h3.le (ae_of_all _ hχ_nn)
        (hχ_cont.intervalIntegrable _ _))
    have hr' := uIcc_of_le hab.le ▸ hr
    simp [χ, Cslib.smoothSwitch_of_ge h1' hr'.1, Cslib.smoothSwitch_of_le h3 hr'.2,
      max_eq_left (h1'.le.trans hr'.1), one_div]
  have hJ : 0 < J := (Real.log_pos ((one_lt_div (h0.trans h1')).mpr hab)).trans_le hlogJ
  have hg_deriv (x : ℝ) : HasDerivAt g (χ x / J) x :=
    (hχ_cont.integral_hasStrictDerivAt a₀ x).hasDerivAt.div_const J
  have hu_zero : ∀ᶠ w in 𝓝ˢ (Metric.closedBall (0 : ℂ) ρ₁), g ‖w‖ = 0 :=
    Filter.Eventually.mono
      (Metric.isOpen_ball.mem_nhdsSet.mpr (Metric.closedBall_subset_ball hρ₁a₀)) fun w hw => by
      simp [g, hint0 fun _ hr => hχ_zero (Or.inl (uIcc_of_ge (mem_ball_zero_iff.mp hw).le ▸ hr).2)]
  have hu0 : g ∘ (norm : ℂ → ℝ) =ᶠ[𝓝 0] 0 := hu_zero.filter_mono (nhds_le_nhdsSet (by simp [h1.le]))
  calc condenserCap (Metric.closedBall 0 ρ₁) {z | ρ₂ ≤ ‖z‖}
      ≤ ∫⁻ z, ‖fderiv ℝ (g ∘ (norm : ℂ → ℝ)) z‖ₑ ^ 2 := condenserCap_le_lintegral ⟨
        contDiff_iff_contDiffAt.mpr fun z => (em (z = 0)).elim
          (fun hz => hz ▸ contDiffAt_const.congr_of_eventuallyEq hu0)
          (fun hz => (contDiff_one_iff_deriv.mpr ⟨fun x => (hg_deriv x).differentiableAt,
            (funext fun x => (hg_deriv x).deriv) ▸ hχ_cont.div_const J⟩).contDiffAt.comp z
            (contDiffAt_norm ℝ hz)),
        hu_zero,
        Filter.Eventually.mono (eventually_sup.mpr ⟨
            (isOpen_lt continuous_const continuous_norm).mem_nhdsSet.mpr fun _ => hb₀ρ₂.trans_le,
            tendsto_norm_cocompact_atTop.eventually_gt_atTop b₀⟩) fun w hw => by
          rw [Function.comp_apply, show g ‖w‖ = (∫ r in a₀..‖w‖, χ r) / J from rfl,
            ← intervalIntegral.integral_add_adjacent_intervals (b := b₀)
              (hχ_cont.intervalIntegrable _ _) (hχ_cont.intervalIntegrable _ _),
            hint0 (c := b₀) fun _ hr => hχ_zero (Or.inr (uIcc_of_le hw.le ▸ hr).1), add_zero,
            div_self hJ.ne']⟩
    _ ≤ ENNReal.ofReal (J⁻¹ ^ 2) * ∫⁻ z, ENNReal.ofReal (χ ‖z‖ ^ 2) := by
      refine (lintegral_mono fun z => ?_).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      have hnn : 0 ≤ J⁻¹ * χ ‖z‖ := mul_nonneg (inv_nonneg.mpr hJ.le) (hχ_nn _)
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ENNReal.ofReal_pow hnn, ← ofReal_norm]
      gcongr
      rcases eq_or_ne z 0 with rfl | hz
      · simpa [hu0.fderiv_eq] using hnn
      · rw [((hg_deriv ‖z‖).comp_hasFDerivAt z
          ((contDiffAt_norm ℝ hz).differentiableAt one_ne_zero).hasFDerivAt).fderiv,
          norm_smul, div_eq_inv_mul, Real.norm_of_nonneg hnn]
        exact mul_le_of_le_one_right hnn
          (NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ lipschitzWith_one_norm)
    _ ≤ ENNReal.ofReal (J⁻¹ ^ 2) * (ENNReal.ofReal (2 * π) * ENNReal.ofReal J) := by
        gcongr
        rw [lintegral_eq_setLIntegral_polar (G := fun z => ENNReal.ofReal (χ ‖z‖ ^ 2)) (by fun_prop)
            0, show J = ∫ r in a₀..b₀, χ r from rfl, intervalIntegral.integral_of_le (by linarith),
          integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
            (hχ_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (ae_of_all _ hχ_nn),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun r => ?_
        by_cases hr : r ∈ Ioo a₀ b₀
        · have hr0 : 0 < r := h0.trans hr.1
          simp only [indicator_of_mem (mem_Ioi.mpr hr0), indicator_of_mem hr, zero_add, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one,
            setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
            ← ENNReal.ofReal_mul hr0.le, mul_comm (ENNReal.ofReal (2 * π))]
          gcongr
          nlinarith [hχ_nn r, show r * χ r ≤ 1 from by
            simp only [χ, max_eq_left hr.1.le, mul_div_cancel₀ _ hr0.ne']
            exact (mul_le_of_le_one_right (Cslib.smoothSwitch_nonneg _ _ _)
              (sub_le_self 1 (Cslib.smoothSwitch_nonneg _ _ _))).trans
              (Cslib.smoothSwitch_le_one _ _ _)]
        · simp +contextual [indicator_of_notMem hr, indicator_apply, abs_of_pos,
            hχ_zero ((not_and_or.mp hr).imp not_lt.mp not_lt.mp)]
    _ ≤ ENNReal.ofReal (2 * π / Real.log (ρ₂ / ρ₁ / s ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
          show J⁻¹ ^ 2 * (2 * π * J) = 2 * π / J by field_simp,
          show ρ₂ / ρ₁ / s ^ 2 = ρ₂ / s / (ρ₁ * s) by field_simp]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
          (Real.log_pos ((one_lt_div (h0.trans h1')).mpr hab)) hlogJ)

/-! ### The two-slit ring -/

/-- **The semicircle lower bound for the two-slit ring.** For `0 ≤ s < 1`, the condenser with
plates `[0, s]` and `[1, ∞]` on the real axis has capacity at least
`(2 / π) * log ((1 + s) / (1 - s))`. The circles about the gap midpoint `(1 + s) / 2` with radii in
`((1 - s) / 2, (1 + s) / 2)` meet `[0, s]` and `[1, ∞)` at the two ends of a horizontal diameter.
With `s = κ ^ 2` this is the bound `semi(κ)` of #10482, milestone 6. -/
theorem ofReal_two_div_pi_mul_log_le_condenserCap_twoSlit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ENNReal.ofReal (2 / π * Real.log ((1 + s) / (1 - s))) ≤
      condenserCap (((↑) : ℝ → ℂ) '' Icc 0 s) (((↑) : ℝ → ℂ) '' Ici 1) := by
  refine le_iInf₂ fun v hv => ?_
  have h := ofReal_two_div_pi_mul_log_le_lintegral hv.contDiff (((1 + s) / 2 : ℝ) : ℂ)
    (a := (1 - s) / 2) (b := (1 + s) / 2) (by linarith) (by linarith)
    (fun r hr => hv.eq_zero ⟨(1 + s) / 2 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩,
      ofReal_sub _ r⟩)
    (fun r hr => hv.eq_one ⟨(1 + s) / 2 + r, show 1 ≤ _ by linarith [hr.1], ofReal_add _ r⟩)
  convert h using 4
  field_simp

/-- The numerator `-(1 + t) X + 2 t` of the Möbius map
`m_t(z) = (-(1 + t) z + 2 t) / ((1 + t) z - 2)`, which sends the two-slit ring with inner plate
`[0, 4 t / (1 + t) ^ 2]` into the annulus condenser with plates the closed disc of radius `t` and
`{1 ≤ ‖z‖}`. -/
noncomputable def mobiusNum (t : ℝ) : ℂ[X] := Polynomial.C (-(1 + t : ℂ)) * Polynomial.X +
  Polynomial.C (2 * t : ℂ)

/-- The denominator `(1 + t) X - 2` of the Möbius map `m_t`. -/
noncomputable def mobiusDen (t : ℝ) : ℂ[X] := Polynomial.C (1 + t : ℂ) * Polynomial.X +
  Polynomial.C (-2 : ℂ)

/-- The numerator of `m_t`, evaluated. -/
@[simp] theorem eval_mobiusNum (t : ℝ) (z : ℂ) :
    (mobiusNum t).eval z = -(1 + t) * z + 2 * t := by
  simp [mobiusNum]

/-- The denominator of `m_t`, evaluated. -/
@[simp] theorem eval_mobiusDen (t : ℝ) (z : ℂ) : (mobiusDen t).eval z = (1 + t) * z - 2 := by
  simp [mobiusDen, sub_eq_add_neg]

/-- The numerator of `m_t` has degree at most one. -/
theorem natDegree_mobiusNum_le (t : ℝ) : (mobiusNum t).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

/-- The denominator of `m_t` has degree at most one. -/
theorem natDegree_mobiusDen_le (t : ℝ) : (mobiusDen t).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

/-- For `t ≠ 1`, the numerator and denominator of `m_t` have no common zero: at the pole
`z = 2 / (1 + t)` the numerator is `2 t - 2`. -/
theorem eval_mobiusNum_ne_zero {t : ℝ} (ht : t ≠ 1) {z : ℂ} (hz : (mobiusDen t).eval z = 0) :
    (mobiusNum t).eval z ≠ 0 := by
  rw [eval_mobiusDen] at hz
  rw [eval_mobiusNum, show -(1 + (t : ℂ)) * z = -((1 + t) * z) by ring, sub_eq_zero.mp hz]
  exact_mod_cast (show -2 + 2 * t ≠ (0 : ℝ) from fun h => ht (by linarith))

/-- On the real axis, `m_t` is the real Möbius map `x ↦ (-(1 + t) x + 2 t) / ((1 + t) x - 2)`. -/
theorem eval_mobius_ofReal (t x : ℝ) :
    (mobiusNum t).eval (x : ℂ) / (mobiusDen t).eval (x : ℂ) =
      ((-(1 + t) * x + 2 * t) / ((1 + t) * x - 2) : ℝ) := by
  simp

/-- For `0 ≤ t < 1`, `m_t` maps `[0, 4 t / (1 + t) ^ 2]` into `[-t, t]`, with no pole there. -/
theorem abs_mobius_le {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hx0 : 0 ≤ x)
    (hx : x ≤ 4 * t / (1 + t) ^ 2) :
    (1 + t) * x - 2 < 0 ∧ |(-(1 + t) * x + 2 * t) / ((1 + t) * x - 2)| ≤ t := by
  have hx' : (1 + t) ^ 2 * x ≤ 4 * t := by rwa [le_div_iff₀ (by positivity), mul_comm] at hx
  have hden : (1 + t) * x - 2 < 0 := by nlinarith
  refine ⟨hden, ?_⟩
  rw [abs_div, abs_of_neg hden, div_le_iff₀ (by linarith), abs_le]
  constructor <;>
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + t) hx0) (by linarith : 0 ≤ 1 - t)]

/-- For `-1 ≤ t ≤ 1`, `m_t` maps `[1, ∞)` into `{|y| ≥ 1}`, apart from its pole: the squares of
the numerator and denominator differ by `4 (1 - t ^ 2) (x - 1)`. -/
theorem one_le_abs_mobius {t x : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) (hx : 1 ≤ x)
    (hden : (1 + t) * x - 2 ≠ 0) :
    1 ≤ |(-(1 + t) * x + 2 * t) / ((1 + t) * x - 2)| := by
  rw [abs_div, one_le_div (abs_pos.mpr hden), ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs,
    sq_abs]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (neg_le_iff_add_nonneg.mp ht0))
    (sub_nonneg.mpr hx)]

/-- For `t ≠ -1`, `m_t z → -1` as `z → ∞`: `m_t(z) = -1 + (2 t - 2) / ((1 + t) z - 2)` and the
denominator, a polynomial of degree one, tends to `∞`. -/
theorem tendsto_mobius_cocompact {t : ℝ} (ht : t ≠ -1) :
    Tendsto (fun z => (mobiusNum t).eval z / (mobiusDen t).eval z) (cocompact ℂ) (𝓝 (-1)) := by
  have h1t : (1 + t : ℂ) ≠ 0 := by exact_mod_cast show 1 + t ≠ 0 from fun h => ht (by linarith)
  have hden : Tendsto (fun z => ‖(mobiusDen t).eval z‖) (cocompact ℂ) atTop :=
    (mobiusDen t).tendsto_norm_atTop (by
      rw [mobiusDen, Polynomial.degree_linear h1t]
      exact zero_lt_one) tendsto_norm_cocompact_atTop
  have hlim := ((tendsto_inv₀_cobounded.comp
    (tendsto_norm_atTop_iff_cobounded.mp hden)).const_mul ((2 * t - 2 : ℝ) : ℂ)).const_add (-1)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hden.eventually_gt_atTop 0] with z hz
  have hz0 : (mobiusDen t).eval z ≠ 0 := norm_pos_iff.mp hz
  dsimp only [Function.comp_apply]
  field_simp
  simp only [eval_mobiusNum, eval_mobiusDen] at hz0 ⊢
  push_cast
  ring

/-- **The annulus upper bound for the two-slit ring.** For `0 < t < 1`, the condenser with plates
`[0, 4 t / (1 + t) ^ 2]` and `[1, ∞]` on the real axis has capacity at most `2 * π / log (1 / t)`.
The Möbius map `m_t(z) = (-(1 + t) z + 2 t) / ((1 + t) z - 2)` sends its plates into the closed
disc of radius `t` and the exterior of the unit circle
(`Cslib.ForMathlib.Complex.condenserCap_le_mul_of_rational` with `d = 1`), whose capacity is at
most `2 * π / log (1 / t)` (`Cslib.ForMathlib.Complex.condenserCap_closedBall_le`). With
`κ ^ 2 = 4 t / (1 + t) ^ 2`, i.e. `t = (1 - κ') / (1 + κ')`, this is the bound
`circ(κ) = 2 * π / log ((1 + κ') / (1 - κ'))` of #10482, milestone 6. -/
theorem condenserCap_twoSlit_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    condenserCap (((↑) : ℝ → ℂ) '' Icc 0 (4 * t / (1 + t) ^ 2)) (((↑) : ℝ → ℂ) '' Ici 1) ≤
      ENNReal.ofReal (2 * π / Real.log (1 / t)) := by
  refine (condenserCap_le_mul_of_rational (E := Metric.closedBall 0 t) (F := {z | 1 ≤ ‖z‖})
    one_ne_zero (natDegree_mobiusNum_le t) (natDegree_mobiusDen_le t)
    (fun _ hz => eval_mobiusNum_ne_zero ht1.ne hz) ?_ ?_ ?_).trans ?_
  · rintro _ ⟨x, ⟨hx0, hx⟩, rfl⟩
    obtain ⟨hd, hab⟩ := abs_mobius_le ht0.le ht1 hx0 hx
    refine ⟨?_, ?_⟩
    · rw [eval_mobiusDen]
      exact_mod_cast hd.ne
    · simpa only [eval_mobius_ofReal, Metric.mem_closedBall, dist_zero_right, norm_real,
        Real.norm_eq_abs] using hab
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hd : (1 + t) * x - 2 = 0
    · left
      rw [eval_mobiusDen]
      exact_mod_cast hd
    · exact Or.inr <| by
        simpa only [eval_mobius_ofReal, mem_ofPred_eq, norm_real, Real.norm_eq_abs] using
          one_le_abs_mobius (by linarith) ht1.le hx hd
  · exact (tendsto_mobius_cocompact (by linarith)).mono_right <|
      (nhds_le_nhdsSet (by simp : (-1 : ℂ) ∈ {z : ℂ | 1 ≤ ‖z‖})).trans le_sup_left
  · simpa using condenserCap_closedBall_le ht0 ht1

end Cslib.ForMathlib.Complex
