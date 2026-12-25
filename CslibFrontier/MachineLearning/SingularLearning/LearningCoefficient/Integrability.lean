/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The learning coefficient as a threshold of integrability

For `K : E → ℝ`, a ball and a real `s`, `negPowerIntegral K w r s` is the integral of `K ^ (-s)`
over the ball, as a lower integral with values in `ℝ≥0∞`; where `K x ≤ 0` and `s > 0` the
integrand is `⊤`. For `K ≥ 0` this is the zeta integral `∫ K ^ z` of singular learning theory
[Watanabe2009] at `z = -s`, without a prior.

In a ball of finite volume, the volume exponent of an almost everywhere measurable `K` is the
supremum of the `s ≥ 0` at which this integral is finite. One half is Markov's inequality: a
finite integral at `s` bounds the volume of `{K ≤ ε}` by a multiple of `ε ^ s`. The other half
holds for every function, measurable or not: below the exponent the sublevel volumes decay like
a power of `ε`, and the integral is at most a geometric series over them. When the volume is
locally finite and `K` is almost everywhere measurable on one ball of positive radius about `w`,
`a < learningCoeff K w` exactly when the integral is finite on some ball about `w` at some `s > a`.

Nothing is claimed at the supremum itself, where the integral may be finite or infinite. No
continuation of the integral in `s` is considered, so nothing is said about poles.

## Main definitions

* `Cslib.MachineLearning.negPowerIntegral`: the integral of `K ^ (-s)` over a ball.

## Main results

* `tendsto_rpow_neg_mul_sublevelVolume`: at a finite moment of positive order `s` the sublevel
  volume is `o(ε ^ s)`.
* `Cslib.MachineLearning.le_volumeExponent_of_negPowerIntegral_ne_top`: a finite integral at `s
  ≥ 0` gives `s ≤ volumeExponent`.
* `Cslib.MachineLearning.negPowerIntegral_ne_top_of_lt_volumeExponent`: at `0 ≤ s` below the
  exponent the integral is finite, for every function.
* `Cslib.MachineLearning.volumeExponent_eq_sSup_negPowerIntegral`: the exponent is the supremum
  of the `s ≥ 0` with a finite integral.
* `Cslib.MachineLearning.lt_learningCoeff_iff_negPowerIntegral`: the local form.

## References

* [S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*][Watanabe2009]
-/

public section

namespace Cslib.MachineLearning

open Filter MeasureTheory
open scoped ENNReal Topology

variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]

/-- The integral of `K ^ (-s)` over the ball of radius `r` about `w`: the zeta integral of `K`
at `-s`. Where `K x ≤ 0` the integrand is `⊤` for `s > 0` and `1` for `s = 0`. -/
noncomputable def negPowerIntegral (K : E → ℝ) (w : E) (r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball w r, ENNReal.ofReal (K x) ^ (-s)

/-- Evaluate the negative moment as a lower integral on the ball. -/
theorem negPowerIntegral_eq (K : E → ℝ) (w : E) (r s : ℝ) :
    negPowerIntegral K w r s = ∫⁻ x in Metric.ball w r, ENNReal.ofReal (K x) ^ (-s) :=
  by rfl

/-- A finite negative moment of positive order `s` makes the sublevel volume `o(ε ^ s)`. -/
theorem tendsto_rpow_neg_mul_sublevelVolume {K : E → ℝ} {w : E} {r s : ℝ}
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r))) (hs : 0 < s)
    (h : negPowerIntegral K w r s ≠ ⊤) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal ε ^ (-s) * sublevelVolume K w r ε) (𝓝[>] 0) (𝓝 0) := by
  rw [negPowerIntegral_eq] at h
  let μ := volume.restrict (Metric.ball w r)
  let A (ε : ℝ) := {x | K x ≤ ε}
  let f (ε : ℝ) := (A ε).indicator (fun _ => ENNReal.ofReal ε ^ (-s))
  have hm (ε : ℝ) : NullMeasurableSet (A ε) μ :=
    nullMeasurableSet_le hK aemeasurable_const
  have ht : Tendsto (fun ε => ∫⁻ x, f ε x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_filter_of_dominated_convergence' _ (Eventually.of_forall fun ε =>
      aemeasurable_const.indicator₀ (hm ε)) ?_ h ?_
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ A ε
      · rw [show f ε x = _ from Set.indicator_of_mem hx _, ENNReal.rpow_neg, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hs.le)
      · exact (Set.indicator_of_notMem hx _).le.trans bot_le
    · filter_upwards [ae_lt_top' (hK.ennreal_ofReal.pow_const (-s)) h] with x hx
      have hp : 0 < K x := by
        by_contra! h0
        simp [ENNReal.ofReal_eq_zero.mpr h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)] at hx
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with ε he
      exact (Set.indicator_of_notMem (show x ∉ A ε from not_le.mpr he) _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro ε
  dsimp only [f]
  rw [lintegral_indicator₀ (hm ε), setLIntegral_const, sublevelVolume, Set.inter_comm]
  exact mul_le_mul_right (Measure.le_restrict_apply _ _) _

/-- A finite negative moment of order `s ≥ 0` bounds the exponent below by `s`. -/
theorem le_volumeExponent_of_negPowerIntegral_ne_top {K : E → ℝ} {w : E} {r s : ℝ}
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r))) (hs : 0 ≤ s)
    (h : negPowerIntegral K w r s ≠ ⊤) :
    (s : EReal) ≤ volumeExponent K w r := by
  set I := negPowerIntegral K w r s
  refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha => ?_
  have hpos : 0 < s - a := sub_pos.2 (EReal.coe_lt_coe_iff.1 ha)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), I.toReal * ε ^ (s - a) ≤ 1 := by
    have hl := ((Real.continuousAt_rpow_const 0 (s - a) (Or.inr hpos.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul I.toReal
    rw [Real.zero_rpow hpos.ne', mul_zero] at hl
    exact hl.eventually (Iic_mem_nhds zero_lt_one)
  refine le_volumeExponent_of_eventually_le ?_
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε h0
  have he : 0 < ε := h0
  have hbound : ENNReal.ofReal ε ^ (-s) * sublevelVolume K w r ε ≤ I := by
    refine le_trans (mul_le_mul_right ?_ _)
      (mul_meas_ge_le_lintegral₀ (hK.ennreal_ofReal.pow_const (-s)) _)
    rw [sublevelVolume, Set.inter_comm]
    refine (Measure.le_restrict_apply _ _).trans (measure_mono ?_)
    intro x hx
    change ENNReal.ofReal ε ^ (-s) ≤ ENNReal.ofReal (K x) ^ (-s)
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hs)
  rw [ENNReal.rpow_neg, mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_rpow_of_pos he] at hbound
  refine ((ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).1 hbound).trans ?_
  rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = I.toReal * ε ^ (s - a) * ε ^ a := by
      rw [mul_assoc, ← Real.rpow_add he, sub_add_cancel]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hε

-- Either the value lies below some cutoff, or every layer contributes at least one.
omit [PseudoMetricSpace E] [MeasureSpace E] in
private theorem negPower_le_series (ψ : E → ℝ≥0∞) {q s : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hs : 0 ≤ s) (x : E) :
    ψ x ≤ ENNReal.ofReal q ^ (-s) +
      ∑' n : ℕ, {y | ENNReal.ofReal (q ^ (n + 1)) ^ (-s) < ψ y}.indicator
        (fun _ => ENNReal.ofReal (q ^ (n + 2)) ^ (-s)) x := by
  by_cases h : ∃ n : ℕ, ψ x ≤ ENNReal.ofReal (q ^ (n + 1)) ^ (-s)
  · obtain ⟨n, hn⟩ := h
    induction n with
    | zero => exact le_add_right (by simpa using hn)
    | succ n ih =>
      rcases le_or_gt (ψ x) (ENNReal.ofReal (q ^ (n + 1)) ^ (-s)) with he | he
      · exact ih he
      refine le_add_left (le_trans ?_ (le_tsum _ n))
      rw [Set.indicator_of_mem he]
      exact hn
  · push Not at h
    refine le_add_left (le_trans (b := ∑' _ : ℕ, (1 : ℝ≥0∞)) (by simp) ?_)
    refine tsum_le_tsum fun n => ?_
    rw [Set.indicator_of_mem (h n), ENNReal.rpow_neg]
    exact ENNReal.one_le_inv.2 (ENNReal.rpow_le_one
      (ENNReal.ofReal_le_one.mpr (pow_le_one₀ hq.le hq'.le)) hs)

-- Adjacent cutoffs yield a geometric bound with ratio q ^ (b - s).
private theorem negPower_mul_bound {q s b : ℝ} (hq : 0 < q) (n : ℕ) :
    ENNReal.ofReal (q ^ (n + 2)) ^ (-s) * ENNReal.ofReal ((q ^ (n + 1)) ^ b) =
      ENNReal.ofReal q ^ (-s) * (ENNReal.ofReal q ^ (b - s)) ^ (n + 1) := by
  have hne := (ENNReal.ofReal_pos.2 hq).ne'
  rw [← ENNReal.ofReal_rpow_of_pos (pow_pos hq (n + 1)), ENNReal.ofReal_pow hq.le,
    ENNReal.ofReal_pow hq.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hne ENNReal.ofReal_ne_top,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hne ENNReal.ofReal_ne_top]
  congr 1
  push_cast
  ring

/-- Below the exponent the lower integral is finite for nonnegative orders on a ball
of finite volume. -/
theorem negPowerIntegral_ne_top_of_lt_volumeExponent {K : E → ℝ} {w : E} {r s : ℝ}
    (hvol : volume (Metric.ball w r) ≠ ⊤) (hs : 0 ≤ s)
    (h : (s : EReal) < volumeExponent K w r) :
    negPowerIntegral K w r s ≠ ⊤ := by
  obtain ⟨b, hb, hb'⟩ := lt_volumeExponent_iff.1 h
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb'
  obtain ⟨q, hq, hqδ⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨hqd, hq'⟩ := lt_min_iff.1 hqδ
  let μ := volume.restrict (Metric.ball w r)
  obtain ⟨ψ, hmψ, hψ, heq⟩ := exists_measurable_le_lintegral_eq (μ := μ)
    (fun x => ENNReal.ofReal (K x) ^ (-s))
  let S (n : ℕ) := {y | ENNReal.ofReal (q ^ (n + 1)) ^ (-s) < ψ y}
  let F (n : ℕ) := (S n).indicator (fun _ => ENNReal.ofReal (q ^ (n + 2)) ^ (-s))
  have hm (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_const hmψ
  have hF (n : ℕ) : AEMeasurable (F n) μ := (measurable_const.indicator (hm n)).aemeasurable
  have hi (n : ℕ) : ∫⁻ x, F n x ∂μ ≤
      ENNReal.ofReal q ^ (-s) * (ENNReal.ofReal q ^ (b - s)) ^ (n + 1) := by
    have hpow : q ^ (n + 1) ≤ q := pow_le_of_le_one hq.le hq'.le (by omega)
    have hv : sublevelVolume K w r (q ^ (n + 1)) < ENNReal.ofReal ((q ^ (n + 1)) ^ b) :=
      hsmall ⟨pow_pos hq _, hpow.trans_lt hqd⟩
    unfold F
    rw [lintegral_indicator (hm n), setLIntegral_const, ← negPower_mul_bound hq n]
    apply mul_le_mul_right
    rw [Measure.restrict_apply (hm n), Set.inter_comm]
    refine le_trans (measure_mono (Set.inter_subset_inter_right _ ?_)) hv.le
    intro x hx
    by_contra hgt
    have hle : q ^ (n + 1) ≤ K x := le_of_not_ge hgt
    apply (lt_of_lt_of_le hx (hψ x)).not_ge
    simp only [ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hs)
  have hfin : ENNReal.ofReal q ^ (-s) ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos hq]
    exact ENNReal.ofReal_ne_top
  unfold negPowerIntegral
  rw [heq]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (μ := μ) (negPower_le_series ψ hq hq' hs))
  rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
    lintegral_tsum hF]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hfin hvol, ?_⟩
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hi)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
  have hlt := ENNReal.rpow_lt_one (ENNReal.ofReal_lt_one.mpr hq') (sub_pos.2 hb)
  exact ENNReal.mul_ne_top hfin (ENNReal.mul_ne_top (hlt.trans_le le_top).ne
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hlt).ne'))

/-- The volume exponent is the supremum of nonnegative orders with finite negative moment. -/
theorem volumeExponent_eq_sSup_negPowerIntegral {K : E → ℝ} {w : E} {r : ℝ}
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r)))
    (hvol : volume (Metric.ball w r) ≠ ⊤) :
    volumeExponent K w r =
      sSup ((fun s : ℝ => (s : EReal)) '' {s | 0 ≤ s ∧ negPowerIntegral K w r s ≠ ⊤}) := by
  apply le_antisymm
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha => ?_
    have hmax : ((max a 0 : ℝ) : EReal) ≤
        sSup ((fun s : ℝ => (s : EReal)) '' {s | 0 ≤ s ∧ negPowerIntegral K w r s ≠ ⊤}) := by
      refine le_sSup ⟨max a 0, ⟨le_max_right _ _, ?_⟩, rfl⟩
      rcases le_total 0 a with h | h
      · rw [max_eq_left h]
        exact negPowerIntegral_ne_top_of_lt_volumeExponent hvol h ha
      · rw [max_eq_right h]
        simpa [negPowerIntegral] using hvol
    exact (EReal.coe_le_coe_iff.2 (le_max_left _ _)).trans hmax
  · refine sSup_le ?_
    rintro _ ⟨s, ⟨hs, h⟩, rfl⟩
    exact le_volumeExponent_of_negPowerIntegral_ne_top hK hs h

/-- For locally finite volume, `a` is below the local learning coefficient exactly when the
extended negative moment of `K` is finite near `w` for some `s > a`. Almost everywhere
measurability of `K` on one ball about `w` suffices. -/
theorem lt_learningCoeff_iff_negPowerIntegral [IsLocallyFiniteMeasure (volume : Measure E)]
    {K : E → ℝ} {w : E} {δ : ℝ} (hδ : 0 < δ)
    (hK : AEMeasurable K (volume.restrict (Metric.ball w δ))) {a : ℝ} :
    (a : EReal) < learningCoeff K w ↔
      ∃ s : ℝ, a < s ∧ ∃ r : ℝ, 0 < r ∧ negPowerIntegral K w r s ≠ ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := (volume.finiteAt_nhds w).exists_mem_basis Metric.nhds_basis_ball
  have hm {u : ℝ} (hu : u ≤ δ) : AEMeasurable K (volume.restrict (Metric.ball w u)) :=
    hK.mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hu) le_rfl)
  constructor
  · intro h
    rw [← not_le, learningCoeff_le_iff] at h
    push Not at h
    obtain ⟨r, hr, hlt⟩ := h
    let t := min (min r ρ) δ
    have ht : 0 < t := lt_min (lt_min hr hρ) hδ
    have htr : t ≤ r := (min_le_left _ δ).trans (min_le_left _ _)
    have htρ : t ≤ ρ := (min_le_left _ δ).trans (min_le_right _ _)
    have hf := (measure_mono (Metric.ball_subset_ball htρ (x := w))).trans_lt hfin
    have hlt' := hlt.trans_le (volumeExponent_anti K w htr)
    rw [volumeExponent_eq_sSup_negPowerIntegral (hm (min_le_right _ _)) hf.ne] at hlt'
    obtain ⟨_, ⟨s, ⟨_, hs⟩, rfl⟩, has⟩ := lt_sSup_iff.1 hlt'
    exact ⟨s, EReal.coe_lt_coe_iff.1 has, t, ht, hs⟩
  · rintro ⟨s, has, r, hr, hs⟩
    rcases le_total 0 s with h | h
    · have hf : negPowerIntegral K w (min r δ) s ≠ ⊤ :=
        ne_top_of_le_ne_top hs (lintegral_mono_set (Metric.ball_subset_ball (min_le_left r δ)))
      exact (EReal.coe_lt_coe_iff.2 has).trans_le
        ((le_volumeExponent_of_negPowerIntegral_ne_top (hm (min_le_right _ _)) h hf).trans
          (volumeExponent_le_learningCoeff K w (lt_min hr hδ)))
    · refine (EReal.coe_lt_coe_iff.2 (has.trans_le h)).trans_le
        (le_trans ?_ (volumeExponent_le_learningCoeff K w (lt_min hρ hδ)))
      apply le_volumeExponent_of_negPowerIntegral_ne_top (hm (min_le_right _ _)) le_rfl
      have hf := (measure_mono (Metric.ball_subset_ball (min_le_left ρ δ) (x := w))).trans_lt hfin
      simpa [negPowerIntegral_eq] using hf.ne

end Cslib.MachineLearning
