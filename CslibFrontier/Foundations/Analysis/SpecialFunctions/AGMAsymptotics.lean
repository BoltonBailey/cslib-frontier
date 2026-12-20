/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.AGMIntegral
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArithmeticGeometricMean
import CslibFrontier.Tactic.RealLog

/-!
# Asymptotics of `agm 1 y` as `y → 0`

Gauss's integral (`Real.agmIntegral_eq_pi_div_agm`) and its elementary bounds for small `y`
(`Real.log_one_div_sub_log_two_le`, `Real.pi_div_two_agm_le`) give

  `agm 1 y * log (4 / y) → pi / 2`   as `y → 0 from above`,

a limit about the AGM alone. The elliptic-integral reading is separate and not formalized: under
Gauss's formula `K(κ) = pi / (2 agm 1 κ')` [DLMF, eq. 19.8.5][DLMF] it becomes
`K(κ) / log (4 / κ') → 1` as `κ' → 0`. In the expansion [DLMF, eq. 19.12.1][DLMF] of `K(κ)` in
powers of `κ'`, `log (4 / κ')` is the `m = 0` term (`d(0) = 2 log 2`). Only this ratio limit is
proved, not `K(κ) - log (4 / κ') → 0`: the bounds identify `pi / (2 agm 1 y)` with `log (1 / y)`
up to a bounded error, so the constant `4` could be any positive constant here.

For the ratio `agmModulus κ = 2 agm 1 κ / agm 1 κ'` this gives the two limits used to identify
the capacity of the two-slit ring with `agmModulus` (#10482, milestone 6). They are stated in
the closed forms that the Landen chains of the extremal-length development produce:

* at the end of a descending chain, the ring with inner plate `[0, 4 t / (1 + t) ^ 2]`
  (modulus `κ = 2 sqrt t / (1 + t)`) has capacity at most `2 pi / log (1 / t)`, and
  `(2 pi / log (1 / t)) / agmModulus κ → 1` as `t → 0 from above`;
* at the end of an ascending chain, the ring with inner plate `[0, e]` (modulus `sqrt e`) has
  capacity at least `(2 / pi) log ((1 + e) / (1 - e))`, and
  `((2 / pi) log ((1 + e) / (1 - e))) / agmModulus (sqrt e) → 1` as `e → 1 from below`.

## Main results

* `Cslib.ForMathlib.NNReal.tendsto_agm_one_mul_log`: `agm 1 y * log (4 / y) → pi / 2` as
  `y → 0 from above`.
* `Cslib.ForMathlib.NNReal.tendsto_annulus_div_agmModulus`,
  `Cslib.ForMathlib.NNReal.tendsto_semicircle_div_agmModulus`: the two ratio limits above.

## References

* [DLMF, sections 19.8 and 19.12][DLMF]
-/

public section

open Filter Topology NNReal
open Real hiding sqrt continuous_sqrt sqrt_pos sq_sqrt

namespace Cslib.ForMathlib.NNReal

/-- `log (1 / y) → ∞` as `y → 0 from above` in `ℝ≥0`. -/
private lemma tendsto_log_one_div :
    Tendsto (fun y : ℝ≥0 => Real.log (1 / y)) (𝓝[>] 0) atTop := by
  have hcoe : Tendsto (fun y : ℝ≥0 => (y : ℝ)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_coe.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun y hy => coe_pos.mpr hy⟩
  refine (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hcoe)).congr fun y => ?_
  simp [one_div, Real.log_inv]

/-- `(x + p) / (x + q) → 1` as `x → ∞`. -/
private lemma tendsto_add_div_add (p q : ℝ) :
    Tendsto (fun x : ℝ => (x + p) / (x + q)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := p - q)).div_atTop
    (tendsto_atTop_add_const_right _ q tendsto_id)
  rw [← add_zero (1 : ℝ)]
  refine (tendsto_const_nhds.add h).congr' ?_
  filter_upwards [eventually_gt_atTop (-q)] with x hx
  have : x + q ≠ 0 := by linarith
  change 1 + (p - q) / (x + q) = (x + p) / (x + q)
  field_simp
  ring

/-- `agm 1 y * (log (1 / y) + c) → pi / 2` as `y → 0 from above`, for every constant `c`. -/
theorem tendsto_agm_one_mul_log_add (c : ℝ) :
    Tendsto (fun y : ℝ≥0 => (agm 1 y : ℝ) * (Real.log (1 / y) + c)) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have hL := tendsto_log_one_div
  have hlo := ((tendsto_add_div_add c (Real.log 3 + 2 * π)).comp hL).const_mul (π / 2)
  have hhi := ((tendsto_add_div_add c (-Real.log 2)).comp hL).const_mul (π / 2)
  rw [mul_one] at hlo hhi
  have hev : ∀ᶠ y : ℝ≥0 in 𝓝[>] 0, 0 < y ∧ y < 1 ∧ 0 ≤ Real.log (1 / y) + c ∧
      Real.log 2 < Real.log (1 / y) := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one), hL.eventually_ge_atTop (-c),
      hL.eventually_gt_atTop (Real.log 2)] with y h0 h1 h2 h3
    exact ⟨h0, h1, by linarith, h3⟩
  have e : ∀ y : ℝ≥0, 0 < y → (agm 1 y : ℝ) * (Real.log (1 / y) + c) =
      π / 2 * ((Real.log (1 / y) + c) / (π / (2 * agm 1 y))) := fun y h0 => by
    have hA : (0 : ℝ) < agm 1 y := coe_pos.mpr (agm_pos one_pos h0)
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with y hy
    obtain ⟨h0, h1, h2, -⟩ := hy
    have hH : (0 : ℝ) < π / (2 * agm 1 y) := by
      have : (0 : ℝ) < agm 1 y := coe_pos.mpr (agm_pos one_pos h0)
      positivity
    rw [Function.comp_apply, e y h0]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h2 hH
      (by rw [← add_assoc]; exact Real.pi_div_two_agm_le h0 h1.le)) (by positivity)
  · filter_upwards [hev] with y hy
    obtain ⟨h0, -, h2, h3⟩ := hy
    rw [Function.comp_apply, e y h0]
    have := Real.log_one_div_sub_log_two_le h0
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h2 (by linarith) (by linarith))
      (by positivity)

/-- **The AGM limit:** `agm 1 y * log (4 / y) → pi / 2` as `y → 0` from above.

This is a statement about the AGM only. Read through Gauss's formula
`K(κ) = pi / (2 agm 1 κ')` [DLMF, eq. 19.8.5][DLMF], which is not formalized here, it is the ratio
limit `K(κ) / log (4 / κ') → 1` suggested by the leading term of [DLMF, eq. 19.12.1][DLMF]. -/
theorem tendsto_agm_one_mul_log :
    Tendsto (fun y : ℝ≥0 => (agm 1 y : ℝ) * Real.log (4 / y)) (𝓝[>] 0) (𝓝 (π / 2)) := by
  refine (tendsto_agm_one_mul_log_add (Real.log 4)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [← Real.log_mul (by positivity) (by norm_num), one_div_mul_eq_div]

/-- `agm 1 y → 0` as `y → 0 from above`. -/
private lemma tendsto_agm_one_zero :
    Tendsto (fun y : ℝ≥0 => (agm 1 y : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_agm_one_mul_log_add 0).mul (tendsto_inv_atTop_zero.comp tendsto_log_one_div)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_one_div.eventually_gt_atTop 0] with y hy
  simp only [add_zero, Function.comp_apply]
  field_simp

/-- `agm 1 z → 1` as `z → 1`. -/
private lemma tendsto_agm_one_one : Tendsto (fun z : ℝ≥0 => (agm 1 z : ℝ)) (𝓝 1) (𝓝 1) := by
  refine tendsto_coe.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((continuous_const.min continuous_id).tendsto' 1 1 (by simp))
    ((continuous_const.max continuous_id).tendsto' 1 1 (by simp)) (fun _ => min_le_agm)
    fun _ => agm_le_max)

/-- **The annulus bound is asymptotically sharp.** For `t → 0 from above` the upper bound
`2 pi / log (1 / t)` for the capacity of the two-slit ring with inner plate
`[0, 4 t / (1 + t) ^ 2]` is asymptotic to `agmModulus (2 sqrt t / (1 + t))`. -/
theorem tendsto_annulus_div_agmModulus :
    Tendsto (fun t : ℝ≥0 => 2 * π / Real.log (1 / t) / agmModulus (2 * sqrt t / (1 + t)))
      (𝓝[>] 0) (𝓝 1) := by
  have hB : Tendsto (fun t : ℝ≥0 => (agm 1 (sqrt (1 - t ^ 2)) : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_agm_one_one.comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    exact (continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).tendsto' 0 1
      (by simp)
  have h := (hB.const_mul π).div ((tendsto_agm_one_mul_log_add 0).const_mul 2)
    (by positivity)
  rw [mul_one, mul_div_cancel₀ _ two_ne_zero, div_self Real.pi_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds zero_lt_one)] with t (h0 : 0 < t) h1
  have hA : (0 : ℝ) < agm 1 t := coe_pos.mpr (agm_pos one_pos h0)
  have hB0 : (0 : ℝ) < agm 1 (sqrt (1 - t ^ 2)) :=
    coe_pos.mpr (agm_pos one_pos (sqrt_pos.mpr (tsub_pos_of_lt (pow_lt_one₀ zero_le h1
      two_ne_zero))))
  have hL : 0 < Real.log (1 / t) :=
    Real.log_pos (by rw [lt_div_iff₀ (coe_pos.mpr h0)]; exact_mod_cast (by simpa using h1))
  rw [agmModulus_landen_up h1.le, agmModulus]
  simp only [Pi.div_apply, add_zero]
  push_cast
  field_simp

/-- **The semicircle bound is asymptotically sharp.** For `e → 1 from below` the lower bound
`(2 / pi) log ((1 + e) / (1 - e))` for the capacity of the two-slit ring with inner plate `[0, e]`
is asymptotic to `agmModulus (sqrt e)`. -/
theorem tendsto_semicircle_div_agmModulus :
    Tendsto (fun e : ℝ≥0 => 2 / π * Real.log ((1 + e) / (1 - e)) / agmModulus (sqrt e))
      (𝓝[<] 1) (𝓝 1) := by
  have hc : Continuous fun e : ℝ≥0 => sqrt (1 - e) :=
    continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hy : Tendsto (fun e : ℝ≥0 => sqrt (1 - e)) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hc.tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun e (he : e < 1) => sqrt_pos.mpr (tsub_pos_of_lt he)⟩
  have hA : Tendsto (fun e : ℝ≥0 => (agm 1 (sqrt e) : ℝ)) (𝓝[<] 1) (𝓝 1) :=
    tendsto_agm_one_one.comp ((continuous_sqrt.tendsto' 1 1 (by simp)).mono_left
      nhdsWithin_le_nhds)
  have hlog : Tendsto (fun e : ℝ≥0 => Real.log (1 + e) / 2) (𝓝[<] 1) (𝓝 (Real.log 2 / 2)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun e : ℝ≥0 => Real.log (1 + e) / 2 :=
      (Real.continuousOn_log.comp_continuous (continuous_const.add continuous_coe)
        fun e => (by positivity : (0 : ℝ) < 1 + e).ne').div_const 2
    exact this.tendsto' 1 _ (by norm_num)
  have h := ((((tendsto_agm_one_mul_log_add 0).comp hy).add
    ((tendsto_agm_one_zero.comp hy).mul hlog)).div hA one_ne_zero).const_mul (2 / π)
  rw [zero_mul, add_zero, div_one, div_mul_div_cancel₀ Real.pi_ne_zero, div_self two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds zero_lt_one)] with e (he : e < 1) he0
  have hy0 : 0 < sqrt (1 - e) := sqrt_pos.mpr (tsub_pos_of_lt he)
  have hsq : ((sqrt (1 - e) : ℝ≥0) : ℝ) ^ 2 = 1 - e := by
    rw [← coe_pow, sq_sqrt, NNReal.coe_sub he.le, coe_one]
  have hA0 : (0 : ℝ) < agm 1 (sqrt e) := coe_pos.mpr (agm_pos one_pos (sqrt_pos.mpr he0))
  have hY : (0 : ℝ) < agm 1 (sqrt (1 - e)) := coe_pos.mpr (agm_pos one_pos hy0)
  have hlog1 : Real.log ((1 + e) / (1 - e)) =
      Real.log (1 + e) + 2 * Real.log (1 / sqrt (1 - e)) := by
    rw [← hsq]
    real_log
  simp only [Function.comp_apply, add_zero, Pi.div_apply, agmModulus, sq_sqrt]
  rw [hlog1]
  generalize Real.log (1 / ((sqrt (1 - e) : ℝ≥0) : ℝ)) = L
  push_cast
  field_simp
  ring

end Cslib.ForMathlib.NNReal
