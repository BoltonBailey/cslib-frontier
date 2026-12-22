/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Monomial
public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Partition
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.PowerLog
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.VolumeOrder

/-!
# The leading term of the partition integral

For positive `n` and a loss almost everywhere measurable and nonnegative on a ball of finite
volume, `partitionIntegral K w r n` is the integral over `u ≥ 0` of
`exp (-u)` times the volume of `{x | K x ≤ u / n}`.

## Main results

For `l ≥ 0`, if the sublevel volume at `t`, divided by
`t ^ l * (-log t) ^ k`, converges to `D` as `t` decreases to zero, then
`n ^ l * partitionIntegral K w r n / (log n) ^ k` converges to `D * Γ (l + 1)`
(`tendsto_partitionIntegral_of_sublevelVolume`). For a monomial this gives the limit explicitly
(`tendsto_absMonomial_partitionIntegral`).

`K` is a population loss and the integral is not normalized by the volume of the ball. Nothing
is said about the empirical loss.
-/

public section

namespace Cslib.MachineLearning

open Filter MeasureTheory Metric Set Real
open scoped Topology ENNReal

variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
variable {K : E → ℝ} {w : E} {r l D : ℝ} {k : ℕ}

private theorem sublevel_ne_top (hv : volume (ball w r) ≠ ⊤) (t : ℝ) :
    sublevelVolume K w r t ≠ ⊤ :=
  ne_top_of_le_ne_top hv (measure_mono inter_subset_left)

private theorem real_sublevel_mono (hv : volume (ball w r) ≠ ⊤) :
    Monotone fun t => (sublevelVolume K w r t).toReal := by
  intro t u htu
  exact ENNReal.toReal_mono (sublevel_ne_top hv u)
    (measure_mono fun _ hx => ⟨hx.1, le_trans hx.2 htu⟩)

private theorem exp_tail {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (exp (-a)) = ∫⁻ u in Ici (0 : ℝ),
      (Ici a).indicator (fun t => ENNReal.ofReal (exp (-t))) u := by
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_self_of_subset_left (Ici_subset_Ici.mpr ha),
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ← integral_exp_neg_Ioi a]
  exact ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
    (Eventually.of_forall fun _ => (exp_pos _).le)

private theorem partition_layers (hv : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hs : 0 ≤ᵐ[volume.restrict (ball w r)] K) {n : ℝ} (hn : 0 < n) :
    (partitionIntegral K w r n).toReal =
      ∫ u in Ioi 0, exp (-u) * (sublevelVolume K w r (u / n)).toReal := by
  let μ := volume.restrict (ball w r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hv
  let f (x : E) := (Ici (n * K x)).indicator (fun u => ENNReal.ofReal (exp (-u)))
  have hf : AEMeasurable (Function.uncurry f) (μ.prod (volume.restrict (Ici (0 : ℝ)))) := by
    have he : Function.uncurry f =
        {p : E × ℝ | n * K p.1 ≤ p.2}.indicator (fun p => ENNReal.ofReal (exp (-p.2))) := by
      ext p
      simp [Function.uncurry, f, Set.indicator]
    rw [he]
    exact AEMeasurable.indicator₀ (by fun_prop)
      (nullMeasurableSet_le (aemeasurable_const.mul hK.comp_fst) measurable_snd.aemeasurable)
  have he : partitionIntegral K w r n = ∫⁻ x, ∫⁻ u in Ici (0 : ℝ), f x u ∂volume ∂μ := by
    rw [partitionIntegral_eq]
    refine lintegral_congr_ae ?_
    filter_upwards [hs] with x hx
    exact exp_tail (mul_nonneg hn.le hx)
  rw [he, lintegral_lintegral_swap hf, ← integral_Ici_eq_integral_Ioi,
    integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    apply lintegral_congr
    intro u
    have hset : NullMeasurableSet {x | K x ≤ u / n} μ :=
      nullMeasurableSet_le hK aemeasurable_const
    have heq : (fun x => f x u) =
        {x | K x ≤ u / n}.indicator (fun _ => ENNReal.ofReal (exp (-u))) := by
      ext x
      simp [f, Set.indicator, le_div_iff₀ hn, mul_comm n]
    rw [heq, lintegral_indicator_const₀ hset, Measure.restrict_apply₀ hset,
      inter_comm, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_toReal (sublevel_ne_top hv _)]
    rfl
  · exact Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg
  · exact ((measurable_id.neg.exp).mul
      ((real_sublevel_mono (K := K) hv).measurable.comp
        (measurable_id.div_const n))).aestronglyMeasurable

private theorem ae_sign (hv : volume (ball w r) ≠ ⊤)
    (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hl : 0 < l) (h : Tendsto (fun t : ℝ => (sublevelVolume K w r t).toReal /
      (t ^ l * (-log t) ^ k)) (𝓝[>] 0) (𝓝 D)) :
    0 ≤ᵐ[volume.restrict (ball w r)] K := by
  have hp : Tendsto (fun t : ℝ => t ^ l * (-log t) ^ k) (𝓝[>] 0) (𝓝 0) := by
    refine (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ)
      (neg_neg_of_pos hl)).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht, ht'⟩
    have ht0 : 0 < t := ht
    rw [abs_of_neg (log_neg ht0 ht'), Real.rpow_natCast, Real.rpow_neg ht0.le,
      div_inv_eq_mul, mul_comm]
  have hzero : Tendsto (fun t => (sublevelVolume K w r t).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hm := h.mul hp
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht, ht'⟩
    have ht0 : 0 < t := ht
    have : 0 < -log t := neg_pos.mpr (log_neg ht0 ht')
    exact div_mul_cancel₀ _ (by positivity)
  have he : (sublevelVolume K w r 0).toReal ≤ 0 :=
    ge_of_tendsto hzero (Eventually.mono self_mem_nhdsWithin fun _ ht =>
      real_sublevel_mono hv (le_of_lt ht))
  have he' := (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm he ENNReal.toReal_nonneg)
  have hnull := he'.resolve_right (sublevel_ne_top hv _)
  change ∀ᵐ x ∂volume.restrict (ball w r), 0 ≤ K x
  rw [ae_iff]
  apply le_antisymm _ bot_le
  refine (measure_mono (show {x | ¬ (0 : E → ℝ) x ≤ K x} ⊆ {x | K x ≤ 0} from
    fun _ hx => (lt_of_not_ge hx).le)).trans ?_
  rw [Measure.restrict_apply₀ (nullMeasurableSet_le hK aemeasurable_const), inter_comm]
  exact hnull.le

/-- If the sublevel volume on a ball of finite volume has leading term `D * t ^ l * (-log t) ^
k`, the partition integral has leading term `D * Γ (l + 1) * n ^ (-l) * (log n) ^ k`. The loss
`K` is almost everywhere measurable on the ball. For `l > 0` no sign condition is needed, since
the volume hypothesis already makes `K` positive almost everywhere. For `l = 0` we assume almost
everywhere nonnegativity. -/
theorem tendsto_partitionIntegral_of_sublevelVolume
    (hv : volume (ball w r) ≠ ⊤) (hK : AEMeasurable K (volume.restrict (ball w r)))
    (hl : 0 ≤ l) (hs : l = 0 → 0 ≤ᵐ[volume.restrict (ball w r)] K)
    (h : Tendsto (fun t : ℝ => (sublevelVolume K w r t).toReal /
      (t ^ l * (-log t) ^ k)) (𝓝[>] 0) (𝓝 D)) :
    Tendsto (fun n : ℝ => n ^ l * (partitionIntegral K w r n).toReal / log n ^ k)
      atTop (𝓝 (D * Gamma (l + 1))) := by
  have hs' : 0 ≤ᵐ[volume.restrict (ball w r)] K := by
    rcases hl.eq_or_lt with h0 | hp
    · exact hs h0.symm
    · exact ae_sign hv hK hp h
  let V (t : ℝ) := (sublevelVolume K w r t).toReal
  have hm : Monotone V := real_sublevel_mono hv
  have hV (t : ℝ) : V t ≤ (volume (ball w r)).toReal :=
    ENNReal.toReal_mono hv (measure_mono inter_subset_left)
  have ht := PowerLog.tendsto_integral_exp_neg_mul
    (V := V) (fun _ => ENNReal.toReal_nonneg) hV hm hl h
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [partition_layers hv hK hs' hn]

open Finset in
/-- The leading term on a positive-radius ball for a monomial with positive exponents. -/
theorem tendsto_absMonomial_partitionIntegral {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) (hr : 0 < r) :
    let k := #{i | (a i)⁻¹ = l} - 1
    Tendsto (fun n : ℝ => n ^ l * (partitionIntegral (absMonomial a) 0 r n).toReal / log n ^ k)
      atTop (𝓝 ((2 * r) ^ Fintype.card ι * r ^ (-(∑ i, a i) * l) *
        (l ^ k / (k.factorial : ℝ)) * (∏ i with (a i)⁻¹ ≠ l, (1 - l * a i)⁻¹) *
          Gamma (l + 1))) := by
  intro k
  have hp : 0 < l := by
    obtain ⟨i, hi⟩ := hl.1
    rw [← hi]
    exact inv_pos.mpr (ha i)
  have hm : Measurable (absMonomial a) := by
    simp_rw [show absMonomial a = fun x => ∏ i, |x i| ^ a i from funext (absMonomial_eq a)]
    fun_prop
  exact tendsto_partitionIntegral_of_sublevelVolume measure_ball_lt_top.ne
    hm.aemeasurable hp.le (fun h0 => (hp.ne' h0).elim) (tendsto_absMonomial_volume ha hl hr)

end Cslib.MachineLearning
