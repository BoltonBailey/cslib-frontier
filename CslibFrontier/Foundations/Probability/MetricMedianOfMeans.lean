/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.Probability.IndependentSumNorm
import Mathlib.Data.Fintype.Fin
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hilbert-space geometric median-of-means

This module formalizes the geometric median-of-means estimator in a real Hilbert space from
Section 21 (Definition 21.4 and Lemma 21.5) of the second paper of
`anthropics/formal-math/lattices` (*Approximate search SVP reduces to SIS and SIVP and, quantumly,
to LWE and GapSVP*).

Given `a` independent batches of `N` samples in a separable real Hilbert space `E`, each batch is
averaged to form a sample mean and `Cslib.ForMathlib.ProbabilityTheory.metricMedian` selects the
first mean that lies within distance `2 e` of strictly more than half of the batch means. Combining
the second-moment bound `ProbabilityTheory.integral_norm_sum_smul_sq_le_of_iIndepFun` with Markov's
inequality, Hoeffding's inequality for bounded independent indicators (`HasSubgaussianMGF`), and
total-variation contraction (`Cslib.ForMathlib.MeasureTheory.abs_measureReal_sub_le_tvDist_div_two`)
yields sub-exponential concentration around `∫ z, z ∂ζ` even when each batch law is perturbed by up
to `1 / 4` in full-`L¹` `MeasureTheory.tvDist` (half-`L¹` distance `1 / 8`).

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.metricMedian`: geometric median selector picking the first
  list entry `near` strictly more than half of the list, or `0` if none exists.
* `Cslib.ForMathlib.ProbabilityTheory.metricMedianOfMeans`: geometric median of `a` batch averages
  of `N` samples.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.dist_metricMedian_le`: deterministic majority-ball guarantee
  showing that if strictly more than half of the list maps within `e` of `z`, then the geometric
  median lies in the list and maps within `3 e` of `z`.
* `Cslib.ForMathlib.ProbabilityTheory.batch_mean_far_le`: Hilbert-space batch-mean Chebyshev bound
  (`≤ 1 / 4` probability of missing `∫ z, z ∂ζ` by more than `0.9 e` once `5 v / e² ≤ N`).
* `Cslib.ForMathlib.ProbabilityTheory.prob_metricMedian_far_le`: Hoeffding amplification for
  `a ≥ 32 log (1 / p)` independent batches each failing with probability at most `3 / 8`.
* `Cslib.ForMathlib.ProbabilityTheory.prob_metricMedian_far_le_of_tvDist`: TV-approximate
  Hilbert-space geometric median-of-means concentration under `tvDist ≤ 1 / 4` per batch.

## References

* Anthropic, *Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP*
  (`anthropics/formal-math`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, Paper 2, Section 21,
  Definition 21.4 and Lemma 21.5).
-/

public section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Real Set

namespace Cslib.ForMathlib.ProbabilityTheory

/-- Geometric median selector (Paper 2, Definition 21.4): picks the first list entry that is `near`
strictly more than half of the list, or `0` if none exists. -/
@[expose] def metricMedian {W : Type*} [Zero W] (near : W → W → Prop) [DecidableRel near]
    (l : List W) : W :=
  (l.find? fun x => decide (l.length < 2 * l.countP fun y => decide (near x y))).getD 0

/-- Geometric median of `a` batch means of size `N` in a real normed space (Paper 2,
Definition 21.4). -/
@[expose] noncomputable def metricMedianOfMeans {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : ℝ) {a N : ℕ} (x : Fin a → Fin N → E) : E :=
  letI : DecidableRel (fun y z : E => dist y z ≤ 2 * e) := Classical.decRel _
  metricMedian (fun y z : E => dist y z ≤ 2 * e) (List.ofFn fun i => (N : ℝ)⁻¹ • ∑ j, x i j)

private theorem exists_of_majorities {W : Type*} {l : List W} {f g : W → Bool}
    (hf : l.length < 2 * l.countP f) (hg : l.length < 2 * l.countP g) :
    ∃ y ∈ l, f y = true ∧ g y = true := by
  by_contra hapart
  push Not at hapart
  have hle : l.countP f ≤ l.countP fun y => !g y :=
    List.countP_mono_left fun y hy hfy => by
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (hapart y hy hfy)
  have htot : l.length = l.countP g + l.countP fun y => !g y := by
    simpa using List.length_eq_countP_add_countP g (l := l)
  omega

/-- Deterministic majority-ball guarantee for `metricMedian` (Paper 2, Lemma 21.5): if strictly
more than half of `l` maps within `e` of `z`, then `metricMedian near l ∈ l` and its image lies
within `3 e` of `z`. -/
theorem dist_metricMedian_le {W E : Type*} [Zero W] [PseudoMetricSpace E]
    {near : W → W → Prop} [DecidableRel near] {f : W → E} {e : ℝ}
    (hnear : ∀ x y, near x y ↔ dist (f x) (f y) ≤ 2 * e)
    {l : List W} {z : E} {good : W → Bool}
    (hgood : ∀ x, good x = true → dist (f x) z ≤ e)
    (hmost : l.length < 2 * l.countP good) :
    dist (f (metricMedian near l)) z ≤ 3 * e ∧ metricMedian near l ∈ l := by
  obtain ⟨x₀, hmem₀, hgood₀⟩ : ∃ x ∈ l, good x = true := List.countP_pos_iff.mp (by omega)
  have hcentral : l.length < 2 * l.countP fun y => decide (near x₀ y) := by
    refine hmost.trans_le (Nat.mul_le_mul_left 2 (List.countP_mono_left fun y _ hgy => ?_))
    rw [decide_eq_true_eq, hnear]
    linarith [dist_triangle_right (f x₀) (f y) z, hgood _ hgood₀, hgood _ hgy]
  obtain ⟨x, hfound⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun x =>
      decide (l.length < 2 * l.countP fun y => decide (near x y)))).mpr
      ⟨x₀, hmem₀, decide_eq_true hcentral⟩)
  have hcx : l.length < 2 * l.countP fun y => decide (near x y) := by
    simpa using List.find?_some hfound
  obtain ⟨y, -, hny, hgy⟩ := exists_of_majorities hcx hmost
  rw [metricMedian, hfound, Option.getD_some]
  refine ⟨?_, List.mem_of_find?_eq_some hfound⟩
  linarith [dist_triangle (f x) (f y) z, (hnear x y).mp (of_decide_eq_true hny), hgood y hgy]

private theorem integral_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ζ : Measure E} [IsProbabilityMeasure ζ]
    (hint : Integrable (fun z => ‖z‖ ^ 2) ζ) :
    ∫ z, ‖z - ∫ w, w ∂ζ‖ ^ 2 ∂ζ ≤ ∫ z, ‖z‖ ^ 2 ∂ζ := by
  set μ := ∫ w, w ∂ζ
  have hid : Integrable (fun z : E => z) ζ :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hint).integrable one_le_two
  have hinner_int : Integrable (fun z => ⟪μ, z⟫) ζ := (innerSL ℝ μ).integrable_comp hid
  have hsub_int : Integrable (fun z => ‖z‖ ^ 2 - 2 * ⟪μ, z⟫) ζ := hint.sub (hinner_int.const_mul 2)
  have hexp : (fun z => ‖z - μ‖ ^ 2) = fun z => ‖z‖ ^ 2 - 2 * ⟪μ, z⟫ + ‖μ‖ ^ 2 := by
    funext z
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner_eq : ∫ z, ⟪μ, z⟫ ∂ζ = ‖μ‖ ^ 2 :=
    ((innerSL ℝ μ).integral_comp_comm hid).trans (real_inner_self_eq_norm_sq μ)
  rw [hexp, integral_add hsub_int (integrable_const _), integral_sub hint (hinner_int.const_mul 2),
    integral_const_mul, hinner_eq, integral_const, probReal_univ, one_smul]
  linarith [sq_nonneg ‖μ‖]

/-- Hilbert-space batch-mean Chebyshev inequality (Step 1 of Paper 2, Lemma 21.5): for a
probability measure `ζ` on a separable real Hilbert space `E` with second moment `∫ ‖z‖² ≤ v`, the
average of `N ≥ 5 v / e²` i.i.d. draws misses `∫ z ∂ζ` by more than `0.9 e` with probability at
most `1 / 4`. -/
theorem batch_mean_far_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ζ : Measure E} [IsProbabilityMeasure ζ] {v e : ℝ} {N : ℕ}
    (hint : Integrable (fun z => ‖z‖ ^ 2) ζ) (hle : ∫ z, ‖z‖ ^ 2 ∂ζ ≤ v)
    (hv : 0 < v) (he : 0 < e) (hN : 5 * v / e ^ 2 ≤ N) :
    (Measure.pi fun _ : Fin N => ζ).real
        {x | 0.9 * e < dist ((N : ℝ)⁻¹ • ∑ j, x j) (∫ z, z ∂ζ)} ≤ 1 / 4 := by
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  set μ := ∫ z, z ∂ζ
  set P := Measure.pi fun _ : Fin N => ζ
  have hL2 : MemLp (fun z : E => z) 2 ζ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hint
  have hid : Integrable (fun z : E => z) ζ := hL2.integrable one_le_two
  have hmp (j : Fin N) : P.map (Function.eval j) = ζ :=
    (measurePreserving_eval (fun _ : Fin N => ζ) j).map_eq
  have hsub_L2 : MemLp (fun z : E => z - μ) 2 ζ := hL2.sub (memLp_const μ)
  let X (j : Fin N) (x : Fin N → E) : E := x j - μ
  have hX_L2 (j : Fin N) : MemLp (X j) 2 P :=
    hsub_L2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => ζ) j)
  have hX_ind : iIndepFun X P :=
    iIndepFun_pi (X := fun (_ : Fin N) z => z - μ) fun _ => (by fun_prop)
  have hX_sq (j : Fin N) : ∫ x, ‖X j x‖ ^ 2 ∂P ≤ v := by
    have heq : (∫ x, ‖X j x‖ ^ 2 ∂P) = ∫ z, ‖z - μ‖ ^ 2 ∂ζ := by
      rw [← hmp j, integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
    exact heq.le.trans ((integral_norm_sub_sq_le hint).trans hle)
  have hX_mean (j : Fin N) : ‖∫ x, X j x ∂P‖ ^ 2 ≤ 0 := by
    have heq : (∫ x, X j x ∂P) = ∫ z, (z - μ) ∂ζ := by
      rw [← hmp j, integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
    rw [heq, integral_sub hid (integrable_const μ), integral_const, probReal_univ, one_smul,
      sub_self, norm_zero, zero_pow two_ne_zero]
  have havg_eq (x : Fin N → E) :
      ∑ j : Fin N, (N : ℝ)⁻¹ • X j x = (N : ℝ)⁻¹ • (∑ j, x j) - μ := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_pos.ne',
      one_smul]
  have hvar : ∫ x, ‖(N : ℝ)⁻¹ • (∑ j, x j) - μ‖ ^ 2 ∂P ≤ v / N := by
    have h := integral_norm_sum_smul_sq_le_of_iIndepFun hX_ind hX_L2 hX_sq hX_mean
      (fun _ => (N : ℝ)⁻¹)
    simp_rw [havg_eq] at h
    refine h.trans_eq ?_
    simp only [zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have havg_int : Integrable (fun x : Fin N → E => ‖(N : ℝ)⁻¹ • (∑ j, x j) - μ‖ ^ 2) P := by
    have hsum_L2 : MemLp (fun x : Fin N → E => ∑ j : Fin N, (N : ℝ)⁻¹ • X j x) 2 P :=
      memLp_finsetSum Finset.univ fun j _ => (hX_L2 j).const_smul ((N : ℝ)⁻¹)
    simpa only [havg_eq] using
      (memLp_two_iff_integrable_sq_norm hsum_L2.aestronglyMeasurable).mp hsum_L2
  have hreal : (0.9 * e) ^ 2 *
      P.real {x : Fin N → E | (0.9 * e) ^ 2 ≤ ‖(N : ℝ)⁻¹ • (∑ j, x j) - μ‖ ^ 2} ≤ v / N :=
    (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x : Fin N → E => sq_nonneg ‖(N : ℝ)⁻¹ • (∑ j, x j) - μ‖)
      havg_int ((0.9 * e) ^ 2)).trans hvar
  refine (measureReal_mono (s₂ := {x | (0.9 * e) ^ 2 ≤ ‖(N : ℝ)⁻¹ • (∑ j, x j) - μ‖ ^ 2})
    fun x hx => pow_le_pow_left₀ (by positivity)
      (dist_eq_norm ((N : ℝ)⁻¹ • ∑ j, x j) μ ▸ mem_ofPred_eq.mp hx).le 2).trans ?_
  have hNv : 5 * v ≤ N * e ^ 2 := (div_le_iff₀ (by positivity)).mp hN
  rw [← le_div_iff₀' (by positivity)] at hreal
  refine hreal.trans ?_
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private theorem le_two_mul_card_far_of_metricMedianOfMeans {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a N : ℕ} {e : ℝ} {x : Fin a → Fin N → E} {μ : E}
    (hx : 3 * e < dist (metricMedianOfMeans e x) μ) :
    a ≤ 2 * (Finset.univ.filter fun i : Fin a => e < dist ((N : ℝ)⁻¹ • ∑ j, x i j) μ).card := by
  let _ : DecidableRel (fun y z : E => dist y z ≤ 2 * e) := Classical.decRel _
  set f : Fin a → E := fun i => (N : ℝ)⁻¹ • ∑ j, x i j
  have hnot : ¬ a < 2 * (Finset.univ.filter fun i : Fin a => dist (f i) μ ≤ e).card := fun h =>
    hx.not_ge (dist_metricMedian_le (f := id) (fun _ _ => Iff.rfl) (l := List.ofFn f)
      (good := fun v => decide (dist v μ ≤ e)) (fun _ hv => of_decide_eq_true hv)
      (by simpa only [List.length_ofFn, List.countP_ofFn, decide_eq_true_eq] using h)).1
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a)))
    (fun i => dist (f i) μ ≤ e)
  rw [Finset.card_univ, Fintype.card_fin,
    show (Finset.univ.filter fun i : Fin a => ¬dist (f i) μ ≤ e) =
      Finset.univ.filter fun i : Fin a => e < dist ((N : ℝ)⁻¹ • ∑ j, x i j) μ from
        Finset.filter_congr fun _ _ => not_le] at hpart
  omega

/-- Hoeffding amplification of geometric median-of-means (Paper 2, Lemma 21.5): given `a`
independent batch distributions `β i` each missing `μ` by more than `e` with probability at most
`3 / 8`, and `32 · log (1 / p) ≤ a` (`0 < p`), the geometric median-of-means misses `μ` by more
than `3 e` with probability at most `p`. -/
theorem prob_metricMedian_far_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {a N : ℕ} (β : Fin a → Measure (Fin N → E)) [∀ i, IsProbabilityMeasure (β i)]
    (μ : E) {e p : ℝ} (hp : 0 < p) (ha : 32 * Real.log (1 / p) ≤ a)
    (hbatch : ∀ i, (β i).real {y | e < dist ((N : ℝ)⁻¹ • ∑ j, y j) μ} ≤ 3 / 8) :
    (Measure.pi β).real {x | 3 * e < dist (metricMedianOfMeans e x) μ} ≤ p := by
  rcases le_or_gt 1 p with hp1 | hp1
  · exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans hp1
  have ha_pos : (0 : ℝ) < a :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos ((one_lt_div hp).mpr hp1))) ha
  set P := Measure.pi β
  let B : Set (Fin N → E) := {y | e < dist ((N : ℝ)⁻¹ • ∑ j, y j) μ}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const (by fun_prop)
  let ind (y : Fin N → E) : ℝ := B.indicator 1 y
  have hind_meas : Measurable ind := measurable_const.indicator hB_meas
  let X (i : Fin a) (x : Fin a → Fin N → E) : ℝ := ind (x i) - (β i).real B
  have hX_sg (i : Fin a) : HasSubgaussianMGF (X i) ((1 / 2 : ℝ≥0) ^ 2) P := by
    have hmean_i : ∫ x, ind (x i) ∂P = (β i).real B := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable hind_meas.aestronglyMeasurable,
        (measurePreserving_eval β i).map_eq]
      simp [ind, integral_indicator_one hB_meas]
    simpa only [Function.comp_apply, hmean_i, sub_zero, nnNorm_one] using
      hasSubgaussianMGF_of_mem_Icc (μ := P) (a := (0 : ℝ)) (b := 1)
        (hind_meas.comp (measurable_pi_apply i)).aemeasurable
        (Filter.Eventually.of_forall fun x => by by_cases hx : x i ∈ B <;> simp [ind, hx])
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (iIndepFun_pi (X := fun i y => ind y - (β i).real B) fun _ =>
      (hind_meas.sub measurable_const).aemeasurable)
    (s := Finset.univ) (c := fun _ => (1 / 2 : ℝ≥0) ^ 2) (fun i _ => hX_sg i)
    (ε := (a : ℝ) / 8) (by positivity)
  have hsub : {x : Fin a → Fin N → E | 3 * e < dist (metricMedianOfMeans e x) μ} ⊆
      {x : Fin a → Fin N → E | (a : ℝ) / 8 ≤ ∑ i : Fin a, X i x} := fun x hx => by
    have hbad_cnt := le_two_mul_card_far_of_metricMedianOfMeans (mem_ofPred_eq.mp hx)
    have hsum_ind : ((Finset.univ.filter fun i : Fin a => x i ∈ B).card : ℝ) =
        ∑ i : Fin a, ind (x i) := by
      simp only [ind, Set.indicator_apply, Pi.one_apply, Finset.card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp only [mem_ofPred_eq, X, Finset.sum_sub_distrib]
    linarith [hsum_ind,
      show (a : ℝ) ≤ 2 * ((Finset.univ.filter fun i : Fin a => x i ∈ B).card : ℝ) by
        exact_mod_cast hbad_cnt,
      show ∑ i : Fin a, (β i).real B ≤ a * (3 / 8) by
        simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          Finset.sum_le_card_nsmul Finset.univ _ (3 / 8) fun i _ => hbatch i]
  calc P.real {x | 3 * e < dist (metricMedianOfMeans e x) μ}
      ≤ P.real {x | (a : ℝ) / 8 ≤ ∑ i : Fin a, X i x} := measureReal_mono hsub
    _ ≤ Real.exp (-((a : ℝ) / 8) ^ 2 / (2 * ↑(∑ _i : Fin a, ((1 / 2 : ℝ≥0) ^ 2)))) := htail
    _ = Real.exp (-(a : ℝ) / 32) := by
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp [ha_pos.ne']
        ring
    _ ≤ p := (Real.exp_log hp) ▸ Real.exp_le_exp.mpr (by
        rw [one_div, Real.log_inv] at ha
        linarith)

/-- TV-approximate Hilbert-space geometric median-of-means (Paper 2, Lemma 21.5): if each batch
distribution `β i` lies within full-`L¹` total variation `tvDist ≤ 1 / 4` (half-`L¹` distance
`≤ 1 / 8`) of `N ≥ 5 v / e²` i.i.d. draws from `ζ`, then `a ≥ 32 · log (1 / p)` batches achieve
error `≤ 3 e` around `∫ z, z ∂ζ` except with probability `≤ p`. -/
theorem prob_metricMedian_far_le_of_tvDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {ζ : Measure E} [IsProbabilityMeasure ζ] {v e p : ℝ} {a N : ℕ}
    (hint : Integrable (fun z => ‖z‖ ^ 2) ζ) (hle : ∫ z, ‖z‖ ^ 2 ∂ζ ≤ v)
    (hv : 0 < v) (he : 0 < e) (hN : 5 * v / e ^ 2 ≤ N)
    (hp : 0 < p) (ha : 32 * Real.log (1 / p) ≤ a)
    (β : Fin a → Measure (Fin N → E)) [∀ i, IsProbabilityMeasure (β i)]
    (htv : ∀ i, tvDist (β i) (Measure.pi fun _ : Fin N => ζ) ≤ 1 / 4) :
    (Measure.pi β).real {x | 3 * e < dist (metricMedianOfMeans e x) (∫ z, z ∂ζ)} ≤ p := by
  refine prob_metricMedian_far_le β (∫ z, z ∂ζ) hp ha fun i => ?_
  have hmono : (Measure.pi fun _ : Fin N => ζ).real
        {y | e < dist ((N : ℝ)⁻¹ • ∑ j, y j) (∫ z, z ∂ζ)} ≤
      (Measure.pi fun _ : Fin N => ζ).real
        {y | 0.9 * e < dist ((N : ℝ)⁻¹ • ∑ j, y j) (∫ z, z ∂ζ)} :=
    measureReal_mono fun y hy => lt_trans (by linarith) (mem_ofPred_eq.mp hy)
  have hdiff := Cslib.ForMathlib.MeasureTheory.abs_measureReal_sub_le_tvDist_div_two
    (μ := β i) (ν := Measure.pi fun _ : Fin N => ζ)
    (s := {y | e < dist ((N : ℝ)⁻¹ • ∑ j, y j) (∫ z, z ∂ζ)})
  linarith [(abs_le.mp hdiff).2, hmono.trans (batch_mean_far_le hint hle hv he hN), htv i]

/-- Concrete non-vacuity witness of `dist_metricMedian_le` on `[0, 1, 10] ⊂ ℝ` (`e = 1`, `z = 0`).
-/
private example : dist (metricMedian (fun x y : ℝ => dist x y ≤ 2) [0, 1, 10]) 0 ≤ 3 := by
  have h := dist_metricMedian_le (W := ℝ) (E := ℝ) (near := fun x y => dist x y ≤ 2)
    (f := id) (e := 1) (fun _ _ => by norm_num) (l := [0, 1, 10]) (z := 0)
    (good := fun x => decide (dist x 0 ≤ 1)) (fun _ hx => of_decide_eq_true hx)
    (by norm_num [Real.dist_eq])
  simpa using h.1

end Cslib.ForMathlib.ProbabilityTheory
