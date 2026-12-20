/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import CslibFrontier.Foundations.Analysis.Calculus.FDeriv.SecondOrder
import CslibFrontier.Foundations.Analysis.Normed.Coercive
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The learning coefficient of a regular minimum

In a finite-dimensional real normed space whose volume is an additive Haar measure, the local
learning coefficient of `w ↦ ‖w - w₀‖ ^ 2` at `w₀` is half the dimension
(`learningCoeff_norm_sub_sq`). The norm is arbitrary: only the scaling of the volumes of balls
enters. By comparison, the same value holds for every function that lies near `w₀` between two
positive multiples of the squared distance (`learningCoeff_eq_of_sq_le_of_le_sq`). A function that
is twice differentiable at a zero critical point with positive definite second derivative there is
such a function (`exists_eventually_sq_le_of_hasFDerivAt`), so it too has local learning
coefficient half the dimension (`learningCoeff_eq_of_hasFDerivAt`).

These statements are about `learningCoeff`, the local exponent of the volume of the sublevel sets,
taken without a prior. In the regular case of singular learning theory [Watanabe2009], where the
minimum is unique and the Hessian there is positive definite [Watanabe2024, Section 3.1], the
volume of the sublevel sets scales as `ε ^ (d / 2)` [LauFurmanWangMurfetWei2025, Section 3.1], and
the learning coefficient defined through the poles of the zeta function, with a prior positive at
the minimizer, is half the number of parameters [Watanabe2024, Section 3.2], [Levine2026,
Section 5.1]. The value proved here is the same, `d / 2`. That `learningCoeff` agrees with the
zeta-function definition is not proved here, in this case or in general; it is recorded as later
work in cslib-frontier issue #8727.

## Deviations from the source

* The statements are local: they do not assume that `w₀` is the unique global minimizer.
* `K` is any real function, not a Kullback-Leibler divergence, and its second derivative is not
  identified with a Fisher information matrix.
* Volumes are taken with an additive Haar measure, without a prior density.
* `learningCoeff` is the volume-exponent definition of `LearningCoefficient.lean`, so these are
  values of that definition, not statements about the real log canonical threshold.

## Main results

* `Cslib.MachineLearning.learningCoeff_norm_sub_sq`: the squared distance to `w₀` has local
  learning coefficient `finrank ℝ E / 2` at `w₀`.
* `Cslib.MachineLearning.learningCoeff_eq_of_sq_le_of_le_sq`: a function between two positive
  multiples of the squared distance near `w₀` has local learning coefficient `finrank ℝ E / 2` at
  `w₀`.
* `Cslib.MachineLearning.exists_eventually_sq_le_of_hasFDerivAt`: a twice differentiable function
  with a zero critical point and positive definite second derivative at `w₀` lies near `w₀`
  between two positive multiples of the squared distance.
* `Cslib.MachineLearning.learningCoeff_eq_of_hasFDerivAt`: such a function has local learning
  coefficient `finrank ℝ E / 2` at `w₀`.

## References

* [S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*][Watanabe2009]
* [L. Levine, *Math for AI safety: an invitation for mathematicians*, Section 5.1][Levine2026]
* [E. Lau, Z. Furman, G. Wang, D. Murfet, S. Wei, *The local learning coefficient: a
  singularity-aware complexity measure*, Section 3.1][LauFurmanWangMurfetWei2025]
* [S. Watanabe, *Review and prospect of algebraic research in equivalent framework between
  statistical mechanics and machine learning theory*, Sections 3.1 and 3.2][Watanabe2024]
-/
public section

namespace Cslib.MachineLearning

open MeasureTheory Filter Topology Module Metric
open Cslib.ForMathlib (isLittleO_sub_sub_half_apply_of_hasFDerivAt)
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- For `0 < ε < r ^ 2` the part of the ball of radius `r` about `w₀` where the squared distance
is at most `ε` is the closed ball of radius `√ε`, of volume `ε ^ (n / 2)` times that of the
closed unit ball. -/
private theorem sublevelVolume_norm_sub_sq (w₀ : E) {r ε : ℝ} (hε : 0 < ε) (hεr : ε < r ^ 2)
    (hr : 0 < r) :
    sublevelVolume (fun w => ‖w - w₀‖ ^ 2) w₀ r ε =
      ENNReal.ofReal (ε ^ ((finrank ℝ E : ℝ) / 2)) * volume (closedBall (0 : E) 1) := by
  have hset : ball w₀ r ∩ {x | ‖x - w₀‖ ^ 2 ≤ ε} = closedBall w₀ (Real.sqrt ε) := by
    ext x
    simp only [Set.mem_inter_iff, mem_ball, Set.mem_ofPred_eq, mem_closedBall, dist_eq_norm]
    have hsq : ‖x - w₀‖ ^ 2 ≤ ε ↔ ‖x - w₀‖ ≤ Real.sqrt ε :=
      (Real.le_sqrt (norm_nonneg _) hε.le).symm
    rw [hsq]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨lt_of_le_of_lt h ?_, h⟩
      rw [Real.sqrt_lt' hr]
      exact hεr
  rw [sublevelVolume, hset, Measure.addHaar_closedBall' volume w₀ (Real.sqrt_nonneg ε),
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  congr 3
  ring

omit [BorelSpace E] in
private theorem volume_closedBall_one_pos_ne_top :
    0 < (volume (closedBall (0 : E) 1)).toReal := by
  rw [ENNReal.toReal_pos_iff]
  exact ⟨measure_closedBall_pos volume 0 one_pos, measure_closedBall_lt_top⟩

/-- **The squared distance.** For any norm on a finite-dimensional real vector space whose volume
is an additive Haar measure, `w ↦ ‖w - w₀‖ ^ 2` has local learning coefficient `finrank ℝ E / 2`
at `w₀`: for small `ε` its sublevel set is the closed ball of radius `√ε`, whose volume is a
constant times `ε ^ (finrank ℝ E / 2)`. -/
theorem learningCoeff_norm_sub_sq (w₀ : E) :
    learningCoeff (fun w => ‖w - w₀‖ ^ 2) w₀ = (((finrank ℝ E : ℝ) / 2 : ℝ) : EReal) := by
  set n : ℝ := (finrank ℝ E : ℝ) / 2 with hn
  set c := (volume (closedBall (0 : E) 1)).toReal with hc
  have hc0 : 0 < c := volume_closedBall_one_pos_ne_top
  have hcne : volume (closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hvol (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (hεr : ε < r ^ 2) :
      sublevelVolume (fun w => ‖w - w₀‖ ^ 2) w₀ r ε = ENNReal.ofReal (ε ^ n * c) := by
    rw [sublevelVolume_norm_sub_sq w₀ hε hεr hr, ENNReal.ofReal_mul (by positivity), hc,
      ENNReal.ofReal_toReal hcne]
  -- Small `ε` lie in `(0, r ^ 2)`.
  have hsmall (r : ℝ) (hr : 0 < r) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < r ^ 2))] with ε h1 h2
    exact ⟨h1, h2⟩
  -- `ε ^ p → 0` as `ε → 0` from above, for `p > 0`.
  have hpow {p : ℝ} (hp : 0 < p) : Tendsto (fun ε : ℝ => ε ^ p) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  apply le_antisymm
  · rw [learningCoeff_le_iff]
    intro r hr
    by_contra h
    rw [not_le] at h
    obtain ⟨b, hnb, hev⟩ := lt_volumeExponent_iff.1 h
    -- Eventually `ε ^ (b - n) < c`, so `ε ^ b < ε ^ n * c`, against the bound `vol < ε ^ b`.
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ (b - n) < c :=
      (hpow (by linarith)).eventually (gt_mem_nhds hc0)
    obtain ⟨ε, ⟨hε, hεr⟩, hvb, hbn⟩ := ((hsmall r hr).and (hev.and hlt)).exists
    rw [hvol r ε hr hε hεr, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hvb
    have : ε ^ b < ε ^ n * c := by real_log [hbn]
    exact absurd (hvb.trans this) (lt_irrefl _)
  · refine le_of_forall_lt fun a ha => ?_
    obtain ⟨b, hab, hbn⟩ := EReal.lt_iff_exists_real_btwn.1 ha
    refine hab.trans_le (le_trans ?_ (volumeExponent_le_learningCoeff _ w₀ one_pos))
    refine le_volumeExponent_of_eventually_le ?_
    -- Eventually `ε ^ (n - b) * c ≤ 1`, so `ε ^ n * c ≤ ε ^ b`.
    have hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ (n - b) * c ≤ 1 := by
      have := (hpow (p := n - b) (by exact_mod_cast sub_pos.2 (EReal.coe_lt_coe_iff.1 hbn))).mul
        (tendsto_const_nhds (x := c))
      rw [zero_mul] at this
      exact this.eventually (ge_mem_nhds one_pos)
    filter_upwards [hsmall 1 one_pos, hle] with ε ⟨hε, hε1⟩ hle'
    rw [hvol 1 ε one_pos hε hε1]
    refine ENNReal.ofReal_le_ofReal ?_
    real_log [hle']

/-- **A regular minimum.** If near `w₀` a function lies between `c ‖w - w₀‖ ^ 2` and
`C ‖w - w₀‖ ^ 2`, with `0 < c` and any `C`, then its local learning coefficient at `w₀` is
`finrank ℝ E / 2`, half the number of parameters, as in the regular case of singular learning
theory [Watanabe2009]. The norm is arbitrary. A twice differentiable function with a zero critical
point and positive definite second derivative at `w₀` satisfies the hypothesis
(`exists_eventually_sq_le_of_hasFDerivAt`). -/
theorem learningCoeff_eq_of_sq_le_of_le_sq {K : E → ℝ} {w₀ : E} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ w in 𝓝 w₀, c * ‖w - w₀‖ ^ 2 ≤ K w ∧ K w ≤ C * ‖w - w₀‖ ^ 2) :
    learningCoeff K w₀ = (((finrank ℝ E : ℝ) / 2 : ℝ) : EReal) := by
  rw [← learningCoeff_norm_sub_sq w₀]
  apply le_antisymm
  · refine learningCoeff_le_of_le (C := max C 1) (lt_max_of_lt_right one_pos) ?_
    filter_upwards [h] with w hw
    exact hw.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine learningCoeff_le_of_le (C := c⁻¹) (inv_pos.2 hc) ?_
    filter_upwards [h] with w hw
    rw [le_inv_mul_iff₀ hc]
    exact hw.1

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- **A nondegenerate zero critical point is locally quadratic.** If `K` is differentiable near `w₀`
with derivative `K'`, `K'` is differentiable at `w₀` with derivative `H`, `K w₀ = 0`, `K' w₀ = 0`
(as at a minimum), and `H` is positive definite, then near `w₀` the function `K` lies between two
positive multiples of `‖w - w₀‖ ^ 2`: the hypothesis of `learningCoeff_eq_of_sq_le_of_le_sq`. In
particular a zero minimum at `w₀` with positive definite Hessian is such a point. -/
theorem exists_eventually_sq_le_of_hasFDerivAt {K : E → ℝ} {K' : E → E →L[ℝ] ℝ}
    {H : E →L[ℝ] E →L[ℝ] ℝ} {w₀ : E}
    (hK : ∀ᶠ w in 𝓝 w₀, HasFDerivAt K (K' w) w) (hK' : HasFDerivAt K' H w₀)
    (h0 : K w₀ = 0) (hcrit : K' w₀ = 0) (hH : ∀ v, v ≠ 0 → 0 < H v v) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ w in 𝓝 w₀, c * ‖w - w₀‖ ^ 2 ≤ K w ∧ K w ≤ C * ‖w - w₀‖ ^ 2 := by
  obtain ⟨c₀, hc₀, hcoer⟩ := isCoercive_of_forall_pos hH
  have ho := (isLittleO_sub_sub_half_apply_of_hasFDerivAt hK hK').bound
    (show 0 < c₀ / 4 by positivity)
  refine ⟨c₀ / 4, ‖H‖ / 2 + c₀ / 4, by positivity, ?_⟩
  filter_upwards [ho] with w hw
  rw [h0, hcrit, zero_apply, sub_zero, sub_zero, norm_pow, norm_norm,
    Real.norm_eq_abs, abs_le] at hw
  have hlow := hcoer (w - w₀)
  have hup : H (w - w₀) (w - w₀) ≤ ‖H‖ * ‖w - w₀‖ * ‖w - w₀‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using H.le_opNorm₂ (w - w₀) (w - w₀))
  have hsq : ‖w - w₀‖ ^ 2 = ‖w - w₀‖ * ‖w - w₀‖ := sq _
  constructor <;> nlinarith [hw.1, hw.2]

/-- **The local volume exponent at a nondegenerate zero critical point.** If `K` is differentiable
near `w₀` with derivative `K'`, `K'` is differentiable at `w₀` with derivative `H`, `K w₀ = 0`,
`K' w₀ = 0` (in particular at a zero minimum), and `H` is positive definite, then
`learningCoeff K w₀`, the exponent of the volume of the sublevel sets of `K` near `w₀`, is
`finrank ℝ E / 2`.

This is not the statement of [Watanabe2024, Section 3.2]. There, in the regular case of
[Watanabe2024, Section 3.1], the value `d / 2` is that of the real log canonical threshold, defined
through the poles of a zeta function with a prior that is positive at the minimizer. Here there is
no prior and no zeta function, and that the two exponents agree is not proved in this library
(cslib-frontier issue #8727). This theorem supplies the step from the second derivative to the
volume. The other deviations are in the module docstring. -/
theorem learningCoeff_eq_of_hasFDerivAt {K : E → ℝ} {K' : E → E →L[ℝ] ℝ}
    {H : E →L[ℝ] E →L[ℝ] ℝ} {w₀ : E}
    (hK : ∀ᶠ w in 𝓝 w₀, HasFDerivAt K (K' w) w) (hK' : HasFDerivAt K' H w₀)
    (h0 : K w₀ = 0) (hcrit : K' w₀ = 0) (hH : ∀ v, v ≠ 0 → 0 < H v v) :
    learningCoeff K w₀ = (((finrank ℝ E : ℝ) / 2 : ℝ) : EReal) := by
  obtain ⟨_, _, hc, h⟩ := exists_eventually_sq_le_of_hasFDerivAt hK hK' h0 hcrit hH
  exact learningCoeff_eq_of_sq_le_of_le_sq hc h

end Cslib.MachineLearning
