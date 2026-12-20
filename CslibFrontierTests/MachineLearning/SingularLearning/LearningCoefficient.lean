/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Monomial
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Regular
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Submersion
import CslibFrontier.MachineLearning.SingularLearning.ModularAddition.Problem
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for the local learning coefficient and regular minima

Boundary witnesses for `LearningCoefficient`, `LearningCoefficient.Regular` and
`LearningCoefficient.Submersion`:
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
