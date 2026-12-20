/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank
import CslibFrontier.Foundations.Analysis.Convex.RightDerivIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Supplier ranks as upper tails

Suppose the rank of a supplier list at each threshold is the upper tail of a real
random variable. The unit slope at high bias forces the target to have dimension one.
The two limits of the rooted value control the two tails separately.
This yields integrability even when the distribution has atoms.

## Main results

* `SupplierValue.integrable_and_val_eq_integral_of_rank_tail` identifies the supplier
  value with the expectation under the two root limits.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Equation (10.1)][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Filter Topology
open Cslib.ForMathlib.ConvexOn (integral_sub_rightDeriv)

namespace Cslib.SubspaceExpr.SupplierValue

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem positive_part_of_tail {f : Ω → ℝ} (hf : AEMeasurable f μ) {L : ℝ}
    (h : Tendsto (fun t => ∫ s in (0 : ℝ)..t, μ.real {x | s ≤ f x}) atTop (𝓝 L)) :
    Integrable (fun x => max 0 (f x)) μ ∧ ∫ x, max 0 (f x) ∂μ = L := by
  let tail (s : ℝ) := μ.real {x | s ≤ f x}
  have ha : Antitone tail := fun _ _ hab => measureReal_mono fun x hx => hab.trans hx
  have hi : IntegrableOn tail (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto L 0
      (fun t => (ha.intervalIntegrable (a := 0) (b := t)).1) tendsto_id (by
        simpa only [id_eq, Real.norm_eq_abs, tail, abs_of_nonneg measureReal_nonneg] using h)
  have he (s : ℝ) (hs : 0 < s) : {x | s ≤ max 0 (f x)} = {x | s ≤ f x} := by
    ext x
    simp [le_max_iff, hs.not_ge]
  have hn : 0 ≤ᵐ[μ] fun x => max 0 (f x) := .of_forall fun _ => le_max_left ..
  have hm : AEMeasurable (fun x => max 0 (f x)) μ := aemeasurable_const.max hf
  have hint : Integrable (fun x => max 0 (f x)) μ := by
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    rw [lintegral_eq_lintegral_meas_le μ hn hm]
    convert hi.lintegral_lt_top using 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [he s hs]
    exact (ofReal_measureReal (measure_ne_top μ _)).symm
  refine ⟨hint, ?_⟩
  rw [hint.integral_eq_integral_meas_le hn]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi (g := tail) ?_) ?_
  · exact fun s hs => congrArg μ.real (he s hs)
  · exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) h

private theorem finrank_eq_one_of_root_limit {K Y : Type*} [Field K] [TopologicalSpace Y]
    {C : SiteCone Y} (V : SupplierValue K C) {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {σ : Type*} [Fintype σ] (A : σ → Submodule K E) (lab : σ → Y × ℝ)
    (hhi : Tendsto (fun s => V.rootVal A lab s - s) atTop (𝓝 0)) :
    Module.finrank K E = 1 := by
  obtain ⟨s, hs, hs', h₁, h₂⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((eventually_gt_atTop (V.rootVal A lab 0 + 1)).and
      (hhi.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)))).exists
  have hlo : s * (Module.finrank K E : ℝ) ≤ V.rootVal A lab s := by
    rw [rootVal, ← V.val_root s]
    refine V.val_mono _ _ _ _ iSup_const fun l => ?_
    rw [labSum_sumElim]
    exact le_sup_right
  have hup : V.rootVal A lab s ≤ V.rootVal A lab 0 + s * Module.finrank K E := by
    have he := V.rootVal_add A lab 0 s
    rw [zero_add] at he
    rw [he]
    refine add_le_add_left (V.val_mono_bias _ _ _ (iSup_root A) ?_) _
    rintro (i | i)
    · exact ⟨rfl, sub_le_self _ (by linarith)⟩
    · exact ⟨rfl, le_rfl⟩
  rcases lt_trichotomy (Module.finrank K E) 1 with h | h | h
  · rw [show Module.finrank K E = 0 by omega, Nat.cast_zero] at hup
    linarith
  · exact h
  · have hd : (2 : ℝ) ≤ Module.finrank K E := by
      exact_mod_cast (show 2 ≤ Module.finrank K E by omega)
    linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ s by linarith)]

/-- If the threshold ranks are strict upper tails, the two root limits give finite
first moments and identify the value with the mean. -/
theorem integrable_and_val_eq_integral_of_rank_tail {K Y : Type*} [Field K] [TopologicalSpace Y]
    {C : SiteCone Y} (V : SupplierValue K C) {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {σ : Type*} [Fintype σ]
    (A : σ → Submodule K E) (lab : σ → Y × ℝ) {f : Ω → ℝ} (hf : AEMeasurable f μ)
    (htail : ∀ s, V.rank A (lower lab s) = μ.real {x | s < f x})
    (hhi : Tendsto (fun s => V.rootVal A lab s - s) atTop (𝓝 0))
    (hlo : Tendsto (V.rootVal A lab) atBot (𝓝 (V.val A lab))) :
    Integrable f μ ∧ V.val A lab = ∫ x, f x ∂μ := by
  have hd := finrank_eq_one_of_root_limit V A lab hhi
  have hrec (a b : ℝ) :
      (∫ s in (0 : ℝ)..b, μ.real {x | s < f x}) -
      (∫ s in a..0, (1 - μ.real {x | s < f x})) =
        b - V.rootVal A lab b + V.rootVal A lab a := by
    simp only [← htail, V.rank_lower, hd, Nat.cast_one, sub_sub_cancel,
      integral_sub_rightDeriv (V.convexOn_rootVal A lab), one_mul]
  obtain ⟨hp, hep⟩ := positive_part_of_tail hf (L := V.rootVal A lab 0) (by
    have h := hhi.neg.add_const (V.rootVal A lab 0)
    rw [neg_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have he := hrec 0 t
    rw [intervalIntegral.integral_same, sub_zero] at he
    rw [neg_sub, ← he, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    apply integral_congr_ae
    filter_upwards [meas_le_ae_eq_meas_lt μ (volume.restrict (Ioc 0 t)) f] with s hs
    exact congrArg ENNReal.toReal hs.symm)
  obtain ⟨hn, hen⟩ := positive_part_of_tail hf.neg (L := V.rootVal A lab 0 - V.val A lab) (by
    refine (hlo.comp tendsto_neg_atTop_atBot).const_sub (V.rootVal A lab 0) |>.congr fun t => ?_
    have he (s : ℝ) : μ.real {x | s ≤ -f x} = 1 - μ.real {x | -s < f x} := by
      have hs : NullMeasurableSet {x | -s < f x} μ :=
        hf.nullMeasurableSet_preimage (show MeasurableSet (Ioi (-s)) from measurableSet_Ioi)
      rw [← probReal_compl_eq_one_sub₀ hs]
      congr 1
      ext x
      simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
      constructor <;> intro <;> linarith
    simp only [Pi.neg_apply, he]
    rw [intervalIntegral.integral_comp_neg (fun s => 1 - μ.real {x | s < f x}), neg_zero]
    have h := hrec (-t) 0
    rw [intervalIntegral.integral_same] at h
    simp only [Function.comp_apply]
    linarith)
  have he : f = (fun x => max 0 (f x)) - fun x => max 0 ((-f) x) := by
    ext x
    simp only [Pi.sub_apply, Pi.neg_apply]
    grind
  rw [he]
  refine ⟨hp.sub hn, ?_⟩
  simp only [Pi.sub_apply, integral_sub hp hn, hep, hen]
  ring

end Cslib.SubspaceExpr.SupplierValue
