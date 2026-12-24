/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.SignApproximation
import CslibFrontier.MachineLearning.UniformLearning.MembershipQuery

/-!
# Negative Nonvacuity Witnesses for Fourier Uniform Learning

Boundary and negative `¬ Learns` / `¬ QueryLearner.Learns` witnesses for
`CslibFrontier.MachineLearning.UniformLearning`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.FourierLearning

open Cslib Cslib.MachineLearning Cslib.MachineLearning.UniformLearning Cslib.BitString
  Cslib.Probability
open Finset

private theorem uniformError_false_coord0 :
    uniformError (fun x : Fin 1 → Bool => x 0) (fun _ => false) = 1 / 2 := by
  have : hammingDist (fun _ : Fin 1 → Bool => false) (fun x : Fin 1 → Bool => x 0) = 1 := by
    decide
  simp [uniformError, this]

/-- Negative witnesses showing `Learns` and `QueryLearner.Learns` reject a constant-`false`
predictor on `x ↦ x 0` for any `ε < 1/2`, `δ < 1`, plus boundary checks on `signRound`. -/
example (m : ℕ) {εNeg δNeg : ℝ} (hεNeg : εNeg < 1 / 2) (hδNeg : δNeg < 1) :
    signRound (fun _ : Fin 1 → Bool => (-1 / 2 : ℝ)) 0 = true ∧
    signRound (fun _ : Fin 1 → Bool => (0 : ℝ)) 0 = false ∧
    ¬ Learns (fun _ : PACLearning.LabeledSample (Fin 1 → Bool) Bool m => fun _ => false)
      {fun x : Fin 1 → Bool => x 0} εNeg δNeg ∧
    ¬ QueryLearner.Learns (fun _ : Unit => DecisionTree.leaf fun _ : Fin 1 → Bool => false)
      (PMF.pure ()) {fun x : Fin 1 → Bool => x 0} εNeg δNeg := by
  refine ⟨by norm_num [signRound], by simp [signRound], ?_, ?_⟩
  · intro h
    have h1 := h _ rfl
    have huniv : {S : PACLearning.LabeledSample (Fin 1 → Bool) Bool m |
        εNeg < uniformError (fun x : Fin 1 → Bool => x 0) (fun _ => false)} = Set.univ :=
      Set.eq_univ_of_forall fun _ => by
        rw [Set.mem_ofPred_eq, uniformError_false_coord0]
        exact hεNeg
    rw [huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)] at h1
    simp only [ENNReal.toReal_one] at h1
    linarith
  · intro h
    have h1 := QueryLearner.learns_iff.1 h _ rfl
    have huniv : {ω : Unit | εNeg < uniformError (fun x : Fin 1 → Bool => x 0)
        ((DecisionTree.leaf fun _ : Fin 1 → Bool => false).eval fun x : Fin 1 → Bool => x 0)} =
        Set.univ :=
      Set.eq_univ_of_forall fun _ => by
        rw [Set.mem_ofPred_eq, DecisionTree.eval_leaf, uniformError_false_coord0]
        exact hεNeg
    rw [huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)] at h1
    simp only [ENNReal.toReal_one] at h1
    linarith

/-- Negative-`δ` refutation and `δ = 0` boundary witnesses: even a zero-error learner on a
nonempty concept class fails `Learns` and `QueryLearner.Learns` at negative `δ` (no clamping of
`δ < 0` to `0`), while succeeding at `δ = 0`. -/
example (m : ℕ) (f : (Fin 1 → Bool) → Bool) :
    ¬ Learns (fun _ : PACLearning.LabeledSample (Fin 1 → Bool) Bool m => f) {f} 0 (-1) ∧
    ¬ QueryLearner.Learns
        (QueryLearner.ofNonadaptive (fun _ : Unit => (Finset.univ : Finset (Fin 1 → Bool)).toList)
          fun g _ => g) (PMF.pure ()) Set.univ 0 (-1) ∧
    Learns (fun _ : PACLearning.LabeledSample (Fin 1 → Bool) Bool m => f) {f} 0 0 ∧
    QueryLearner.Learns (fun _ : Unit => DecisionTree.leaf f) (PMF.pure ()) {f} 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := h f rfl
    linarith [ENNReal.toReal_nonneg (a := (uniformExamples f m).toOuterMeasure
      {S | (0 : ℝ) < uniformError f f})]
  · intro h
    have h0 := QueryLearner.learns_iff.1 h f (Set.mem_univ f)
    linarith [ENNReal.toReal_nonneg (a := (PMF.pure ()).toOuterMeasure
      {ω | (0 : ℝ) < uniformError f
        ((QueryLearner.ofNonadaptive (fun _ : Unit => (Finset.univ : Finset (Fin 1 → Bool)).toList)
          fun g _ => g) ω |>.eval f)})]
  · rintro _ rfl
    simp
  · rw [QueryLearner.learns_iff]
    rintro _ rfl
    simp

end CslibFrontierTests.FourierLearning
