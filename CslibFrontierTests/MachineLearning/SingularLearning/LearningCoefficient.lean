/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.MonomialZeta
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.PartitionLimit
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Regular
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Rules
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Submersion
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.VolumeOrder
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Weighted
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Zeta
import CslibFrontier.MachineLearning.SingularLearning.ModularAddition.Problem
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Tests for the local learning coefficient and regular minima

Boundary witnesses for `LearningCoefficient`, `LearningCoefficient.Regular`,
`LearningCoefficient.Submersion`, `LearningCoefficient.VolumeOrder`,
`LearningCoefficient.MonomialZeta` and `LearningCoefficient.PartitionLimit`:
* tied and distinct monomial exponents give different multiplicities, pole orders and
  partition constants;
* the fixed-ball theorem locates the monomial pole from the endpoint moment;
* a function bounded below by a positive constant has coefficient `⊤`;
* the zero function on `ℝ` has volume exponent at most `0` in the unit ball;
* `x ^ 2 + x ^ 3` has coefficient `1 / 2` at its zero critical point `0`;
* `(x + y) ^ 2` on the plane has coefficient `1 / 2` at `0`, a zero that is not isolated.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LearningCoefficient

open Cslib.MachineLearning Filter MeasureTheory Module
open scoped Topology

example {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] (K : E → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ x, δ ≤ K x) (w : E) : learningCoeff K w = ⊤ := by
  refine top_le_iff.1 (le_trans ?_ (volumeExponent_le_learningCoeff K w one_pos))
  refine top_le_iff.2 ((EReal.eq_top_iff_forall_lt _).2 fun a => ?_)
  refine (EReal.coe_lt_coe_iff.2 (lt_add_one a)).trans_le (le_volumeExponent_of_eventually_le ?_)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε
  have hempty : Metric.ball w 1 ∩ {x | K x ≤ ε} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => absurd (hK x) (not_le.2 (lt_of_le_of_lt hx.2 hε))
  rw [sublevelVolume, hempty, measure_empty]
  exact zero_le

example : volumeExponent (fun _ : ℝ => (0 : ℝ)) 0 1 ≤ 0 := by
  refine not_lt.1 fun h => ?_
  obtain ⟨b, hb, hev⟩ := lt_volumeExponent_iff.1 (by exact_mod_cast h)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ b < 2 := by
    have h0 := ((Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Real.zero_rpow hb.ne'] at h0
    exact h0.eventually (Iio_mem_nhds zero_lt_two)
  obtain ⟨ε, hε, hε2, hpos⟩ := (hev.and (hsmall.and self_mem_nhdsWithin)).exists
  have hball : Metric.ball (0 : ℝ) 1 ∩ {x | (0 : ℝ) ≤ ε} = Metric.ball 0 1 :=
    Set.inter_eq_left.2 fun _ _ => le_of_lt hpos
  rw [sublevelVolume, hball, Real.volume_ball] at hε
  have : ENNReal.ofReal (2 * 1) < ENNReal.ofReal 2 := hε.trans ((ENNReal.ofReal_lt_ofReal_iff
    zero_lt_two).2 hε2)
  simp at this

example : learningCoeff (fun x : ℝ => x ^ 2 + x ^ 3) 0 = ((1 / 2 : ℝ) : EReal) := by
  have hK (x : ℝ) : HasFDerivAt (fun x : ℝ => x ^ 2 + x ^ 3)
      ((2 * x + 3 * x ^ 2) • (1 : ℝ →L[ℝ] ℝ)) x := by
    have h : HasDerivAt (fun x : ℝ => x ^ 2 + x ^ 3) (2 * x + 3 * x ^ 2) x := by
      convert HasDerivAt.add (hasDerivAt_pow 2 x) (hasDerivAt_pow 3 x) using 1
      norm_num
    refine HasFDerivAt.congr_fderiv h ?_
    ext
    simp
  have hg : HasDerivAt (fun x : ℝ => 2 * x + 3 * x ^ 2) 2 0 := by
    convert HasDerivAt.add (HasDerivAt.const_mul 2 (hasDerivAt_id' (0 : ℝ)))
      (HasDerivAt.const_mul 3 (hasDerivAt_pow 2 (0 : ℝ))) using 1
    norm_num
  rw [learningCoeff_eq_of_hasFDerivAt (Eventually.of_forall hK)
    (HasDerivAt.smul_const hg (1 : ℝ →L[ℝ] ℝ))
    (by norm_num) (by simp) ?_, finrank_self]
  · norm_num
  · intro v hv
    have hv2 := mul_self_pos.2 hv
    simp
    nlinarith

example : learningCoeff (fun v : EuclideanSpace ℝ (Fin 2) => (v 0 + v 1) ^ 2) 0 =
    ((1 / 2 : ℝ) : EReal) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  have hL : Function.Surjective L := fun t => ⟨EuclideanSpace.single 0 t, by simp [L]⟩
  simpa [L] using learningCoeff_norm_sub_sq_of_hasStrictFDerivAt (L.hasStrictFDerivAt (x := 0)) hL

example {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] (K : E → ℝ) (w : E) (r : ℝ) :
    negPowerIntegral K w r 0 = volume (Metric.ball w r) := by
  simp [negPowerIntegral_eq]

example (s : ℝ) (hs : 0 < s) : ENNReal.ofReal (-1 : ℝ) ^ (-s) = ⊤ := by
  simp [hs]

example (s : ℝ) : negPowerIntegral (fun _ : ℝ => -1) 0 0 s = 0 := by
  simp [negPowerIntegral_eq]

example {E : Type*} [PseudoMetricSpace E] [MeasureSpace E] (w : E) (r : ℝ)
    (hvol : volume (Metric.ball w r) ≠ ⊤) :
    volumeExponent (fun _ => 1) w r = ⊤ := by
  apply top_unique
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s _ => ?_
  refine (EReal.coe_le_coe_iff.2 (le_max_left s 0)).trans ?_
  apply le_volumeExponent_of_negPowerIntegral_ne_top aemeasurable_const (le_max_right _ _)
  simpa [negPowerIntegral_eq] using hvol

example (s : ℝ) (hs : 0 < s) : negPowerIntegral (fun _ : ℝ => -1) 0 1 s = ⊤ := by
  have ht : ENNReal.ofReal (-1 : ℝ) ^ (-s) = ⊤ := by simp [hs]
  simp [negPowerIntegral_eq, Real.volume_ball, ht]

example (w : ℝ) : volumeExponent (fun _ => -1) w 0 = ⊤ := by
  rw [volumeExponent_eq_sSup_negPowerIntegral aemeasurable_const (by simp)]
  apply top_unique
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s _ => ?_
  refine (EReal.coe_le_coe_iff.2 (le_max_left s 0)).trans (le_sSup ?_)
  exact ⟨max s 0, ⟨le_max_right _ _, by simp [negPowerIntegral_eq]⟩, rfl⟩

example : absMonomial (fun _ : Fin 0 => 0) 0 = 1 := by
  simp [absMonomial_eq]

example : absMonomial (fun _ : Fin 1 => 0) 0 = 1 := by
  simp [absMonomial_eq]

example {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ))
    (f' : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (w : ι → ℝ) (a : ι → ℝ)
    (hf : HasStrictFDerivAt f (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) w) :
    learningCoeff (absMonomial a ∘ f) w = learningCoeff (absMonomial a) (f w) :=
  learningCoeff_comp_of_hasStrictFDerivAt hf _

example :
    learningCoeff (absMonomial (fun _ : Fin 1 => 2)) 0 = (((1 : ℝ) / 2) : EReal) ∧
    learningCoeff (fun x : Fin 1 → ℝ => ‖x - 0‖ ^ 2) 0 = (((1 : ℝ) / 2) : EReal) := by
  constructor
  · rw [learningCoeff_absMonomial]
    simp [one_div, EReal.coe_inv]
    rfl
  · rw [learningCoeff_norm_sub_sq]
    simp [EReal.coe_inv]
    rfl

example (w : Fin 1 → ℝ) :
    learningCoeff (absMonomial (fun _ : Fin 1 => -2)) w = ⊤ := by
  rw [learningCoeff_absMonomial]
  simp

example :
    learningCoeff (absMonomial (fun i : Fin 2 => if i = 0 then 2 else -1)) 0 =
      (((2 : ℝ)⁻¹) : EReal) := by
  rw [learningCoeff_absMonomial]
  apply le_antisymm
  · exact iInf₂_le (0 : Fin 2) ⟨rfl, by simp⟩
  · refine le_iInf fun i => le_iInf fun hi => ?_
    by_cases h : i = 0
    · simp [h, EReal.coe_inv]
    · have hp := hi.2
      norm_num [h] at hp

-- Unequal weights are essential here. Equal quadratic weights would give 1.
example : learningCoeff (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 4) 0 =
    ((3 / 4 : ℝ) : EReal) := by
  have hp (x : Fin 2 → ℝ) (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 4 := by
    by_cases h : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun he => hx (by ext i; fin_cases i <;> assumption)
      positivity
    · positivity
  rw [learningCoeff_of_weightedHomogeneous (wt := ![2, 1]) (D := 4)
    (by norm_num) (by fun_prop) hp]
  · norm_num [Fin.sum_univ_two]
  · intro t ht x
    norm_num [Real.rpow_ofNat]
    ring

private theorem norm_sq_dilation {ι : Type*} [Fintype ι] (t : ℝ) (ht : 0 < t) (x : ι → ℝ) :
    ‖fun i => t ^ (1 : ℝ) * x i‖ ^ 2 = t ^ (2 : ℝ) * ‖x‖ ^ 2 := by
  simp only [Real.rpow_one, Real.rpow_ofNat]
  change ‖t • x‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]

private theorem coeff_norm_sq (ι : Type*) [Fintype ι] :
    learningCoeff (fun x : ι → ℝ => ‖x‖ ^ 2) 0 = ((Fintype.card ι / 2 : ℝ) : EReal) := by
  simpa using learningCoeff_of_weightedHomogeneous (f := fun x : ι → ℝ => ‖x‖ ^ 2)
    (wt := fun _ => 1) zero_lt_two (by fun_prop)
    (fun x hx => by positivity) norm_sq_dilation

example : learningCoeff (fun x : Fin 0 → ℝ => ‖x‖ ^ 2) 0 = 0 := by
  rw [coeff_norm_sq]
  simp

example : learningCoeff (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)
    (0, 0) = ((1 / 2 : ℝ) : EReal) := by
  rw [learningCoeff_mul_separate (K := fun x : Fin 1 → ℝ => ‖x‖ ^ 2)
    (L := fun y : Fin 1 → ℝ => ‖y‖ ^ 2) (fun _ h => Metric.measure_ball_pos _ _ h)
    (fun _ h => Metric.measure_ball_pos _ _ h) zero_lt_one
    (Eventually.of_forall fun _ => sq_nonneg _), coeff_norm_sq, min_self]
  simp

example {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) :
    liminf (fun n : ℝ => (partitionIntegral (fun x : ι → ℝ => ‖x‖ ^ 2) 0 r n).log /
      (Real.log n⁻¹ : EReal)) atTop = ((Fintype.card ι / 2 : ℝ) : EReal) := by
  have hm : Measurable (fun x : ι → ℝ => ‖x‖ ^ 2) := by fun_prop
  rw [liminf_log_partitionIntegral_eq_volumeExponent hm.aemeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) measure_ball_lt_top.ne, volumeExponent_eq]
  simpa using (tendsto_log_sublevelVolume_of_weightedHomogeneous
    (f := fun x : ι → ℝ => ‖x‖ ^ 2) (wt := fun _ => 1) zero_lt_two (by fun_prop)
    (fun x hx => by positivity) norm_sq_dilation hr).liminf_eq

-- The regular first factor gives equality for a second loss with no limit assumption.
example {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] [SFinite (volume : Measure E)]
    {L : E → ℝ} {v : E} (hL : ∀ᶠ y in 𝓝 v, 0 ≤ L y) :
    learningCoeff (fun p : (Fin 2 → ℝ) × E => ‖p.1‖ ^ 2 + L p.2) (0, v) =
      1 + learningCoeff L v := by
  rw [learningCoeff_add_separate (K := fun x : Fin 2 → ℝ => ‖x‖ ^ 2)
    (Eventually.of_forall fun _ => sq_nonneg _) hL, coeff_norm_sq]
  · norm_num
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht := tendsto_log_sublevelVolume_of_weightedHomogeneous
    (f := fun x : Fin 2 → ℝ => ‖x‖ ^ 2) (wt := fun _ => 1)
    zero_lt_two (by fun_prop) (fun x hx => by positivity)
    norm_sq_dilation hr
  rw [volumeExponent_eq, ht.liminf_eq]
  exact ht

private theorem tied_order : HasVolumeOrder (absMonomial (fun _ : Fin 2 => 2)) 0 (2⁻¹) 2 := by
  have h := hasVolumeOrder_absMonomial (a := fun _ : Fin 2 => 2)
    (fun _ => by norm_num) (l := 2⁻¹) ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
  simpa using h

example : HasVolumeOrder (absMonomial ![(2 : ℝ), 1]) 0 (2⁻¹) 1 := by
  have h := hasVolumeOrder_absMonomial (a := ![(2 : ℝ), 1])
    (by intro i; fin_cases i <;> norm_num) (l := 2⁻¹)
    ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num⟩
  have he : ({i : Fin 2 | (![(2 : ℝ), 1] i)⁻¹ = (2 : ℝ)⁻¹} : Finset (Fin 2)) =
      ({0} : Finset (Fin 2)) := by
    ext i
    fin_cases i <;> norm_num
  rw [he] at h
  exact h

example {l : ℝ} {m : ℕ} (h : HasVolumeOrder (absMonomial (fun _ : Fin 2 => 2)) 0 l m) :
    l = 2⁻¹ ∧ m = 2 :=
  h.unique tied_order

/-! ### Poles of the zeta integral on the same cubes -/

example {ι : Type*} [Fintype ι] {a : ι → ℝ} {r : ℝ} {z : ℂ} (hr : 0 < r)
    (hz : ∀ i, -1 < a i * z.re) :
    (∫ x in Metric.ball (0 : ι → ℝ) r, (absMonomial a x : ℂ) ^ z) =
      ∏ i, (2 * (r : ℂ) ^ (1 + (a i : ℂ) * z)) / (1 + (a i : ℂ) * z) := by
  rw [(integral_absMonomial_cpow hr hz).2, absMonomialZeta_eq]

example : meromorphicOrderAt (absMonomialZeta (fun _ : Fin 2 => 2) 1)
    (-(2 : ℂ)⁻¹) = -2 := by
  rw [meromorphicOrderAt_absMonomialZeta _ one_ne_zero]
  norm_num

example : meromorphicOrderAt (absMonomialZeta ![(2 : ℝ), 1] 1)
    (-(2 : ℂ)⁻¹) = -1 := by
  rw [meromorphicOrderAt_absMonomialZeta _ one_ne_zero]
  have he : ({i : Fin 2 | 1 + ((![(2 : ℝ), 1] i : ℝ) : ℂ) * (-(2 : ℂ)⁻¹) = 0} :
      Finset (Fin 2)) = {0} := by
    ext i
    fin_cases i <;> norm_num
  rw [he]
  norm_num

open Finset in
example {ι : Type*} [Fintype ι] {a : ι → ℝ} {r l : ℝ}
    (ha : ∀ i, 0 < a i) (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) (hr : 0 < r) :
    learningCoeff (absMonomial a) 0 = l ∧
    meromorphicOrderAt (absMonomialZeta a r) (-(l : ℂ)) < 0 := by
  have hv := hasVolumeOrder_absMonomial ha hl
  refine ⟨hv.learningCoeff_eq, ?_⟩
  rw [(absMonomialZeta_rightmost ha hl hr).2.1]
  have hpos := hv.2.1
  exact_mod_cast neg_lt_zero.mpr (show (0 : ℤ) < ↑(#{i | (a i)⁻¹ = l}) by exact_mod_cast hpos)

open Metric in
-- The real integral and the monomial volume bounds locate the pole without its order formula.
example {ι : Type} [Fintype ι] {a : ι → ℝ} {l r : ℝ} (ha : ∀ i, 0 < a i)
    (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) (hr : 0 < r) :
    meromorphicOrderAt (absMonomialZeta a r) (-(l : ℂ)) < 0 := by
  have hv := volumeBounds_absMonomial ha hl hr
  obtain ⟨i, hi⟩ := hl.1
  have hl' := (inv_pos.mpr (ha i)).trans_eq hi
  have hm : AEMeasurable (absMonomial a) (volume.restrict (ball (0 : ι → ℝ) r)) := by
    rw [funext (absMonomial_eq a)]
    exact (Finset.measurable_prod Finset.univ fun j _ =>
      (continuous_abs.measurable.comp (measurable_pi_apply j)).pow_const (a j)).aemeasurable
  have hb : ∀ᵐ x ∂volume.restrict (ball (0 : ι → ℝ) r), absMonomial a x ≤ ∏ j, r ^ a j := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have h : ∀ j, |x j| < r := by simpa [ball_pi _ hr, Set.mem_pi] using hx
    rw [absMonomial_eq]
    exact Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
      fun j _ => Real.rpow_le_rpow (abs_nonneg _) (h j).le (ha j).le
  exact (zeta_rightmost_of_negPowerIntegral_eq_top measure_ball_lt_top.ne hm ⟨_, hb⟩ hl'
    hv.volumeExponent_eq.ge (hv.negPowerIntegral_eq_top hm hl')
    (meromorphic_absMonomialZeta a r _) (fun z hz =>
      ((absMonomialZeta_rightmost ha hl hr).1 z hz).2.symm)).1

open scoped Real

example :
    Tendsto (fun n : ℝ => n ^ (2⁻¹ : ℝ) *
      (partitionIntegral (absMonomial (fun _ : Fin 2 => 2)) 0 1 n).toReal / Real.log n)
      atTop (𝓝 (Real.sqrt π)) := by
  have h := tendsto_absMonomial_partitionIntegral (a := fun _ : Fin 2 => 2)
    (fun _ => by norm_num) (l := 2⁻¹) ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact le_rfl⟩
    (r := 1) (by norm_num)
  have hg := Real.Gamma_add_one (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hg
  norm_num at h hg ⊢
  rw [hg] at h
  convert h using 2
  ring

example :
    Tendsto (fun n : ℝ => n ^ (2⁻¹ : ℝ) *
      (partitionIntegral (absMonomial ![(2 : ℝ), 1]) 0 1 n).toReal)
      atTop (𝓝 (4 * Real.sqrt π)) := by
  have h := tendsto_absMonomial_partitionIntegral (a := ![(2 : ℝ), 1])
    (by intro i; fin_cases i <;> norm_num) (l := 2⁻¹)
    ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num⟩ (r := 1) (by norm_num)
  have he : ({i : Fin 2 | (![(2 : ℝ), 1] i)⁻¹ = (2 : ℝ)⁻¹} : Finset (Fin 2)) = {0} := by
    ext i
    fin_cases i <;> norm_num
  have hg := Real.Gamma_add_one (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hg
  rw [he] at h
  norm_num [Fin.prod_univ_two, Finset.prod_filter] at h hg ⊢
  rw [hg] at h
  convert h using 2
  ring

end CslibFrontierTests.LearningCoefficient

/-! ## ModularAddition.lean (non-vacuity and active-neuron witnesses) -/

namespace CslibFrontierTests.ModularAddition

open Cslib.MachineLearning Cslib.MachineLearning.ModularAddition

example : ∃ w ∈ exactFitsInBall 5 9 (fourierRadius 5),
    IsMinOn (learningCoeff loss) (exactFitsInBall 5 9 (fourierRadius 5)) w :=
  exists_isMinOn_exactFitsInBall (by decide) (by norm_num)

example (l r : Fin 2 → ZMod 5 → ℝ) (j : Fin 2) : ¬ IsActive (Params.mk l r 0) j :=
  (not_isActive_iff _ j).2 (Or.inl rfl)

example : IsActive (Params.mk (fun (_ : Fin 1) (_ : ZMod 5) => (1 : ℝ)) (fun _ _ => 1)
    (fun _ _ => 1)) 0 :=
  ⟨0, 0, 0, by norm_num [contribution]⟩

end CslibFrontierTests.ModularAddition
