/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import CslibFrontier.Foundations.Analysis.Normed.FiniteNet
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Measure-theoretic finite-net operator-norm union bounds

Measures and finite outer measures convert uniform quadratic-form tail bounds on a finite sphere
`ε`-net (`ε < 1 / 2`) into operator-norm tail bounds via
`Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_quadratic_sphere_net` and a finite union bound.

## Main results

* `Cslib.ForMathlib.MeasureTheory.OuterMeasure.toReal_opNorm_gt_le_of_quadratic_sphere_net`:
  outer-measure quadratic-form finite-net union bound.
* `Cslib.ForMathlib.MeasureTheory.measureReal_opNorm_gt_le_of_quadratic_sphere_net`:
  corresponding bound for `μ.real` on any finite measure space.
-/

public section

open Finset MeasureTheory

namespace Cslib.ForMathlib.MeasureTheory

/-- Outer-measure finite-net union bound: if `m Set.univ ≠ ⊤`, `T ω` is symmetric for every `ω`,
and `s` is a sphere `ε`-net (`ε < 1 / 2`) on which every quadratic-form tail
`(m {ω | t ≤ |⟪T ω y, y⟫|}).toReal ≤ b` (`t ≥ 0`), then
`(m {ω | t / (1 - 2 * ε) < ‖T ω‖}).toReal ≤ s.card * b`. -/
theorem OuterMeasure.toReal_opNorm_gt_le_of_quadratic_sphere_net
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : OuterMeasure Ω) (hm : m Set.univ ≠ ⊤)
    (T : Ω → E →L[ℝ] E) (hT : ∀ ω, (T ω).IsSymmetric)
    (s : Finset E) {ε t b : ℝ} (hε : ε < 1 / 2) (ht : 0 ≤ t)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (htail : ∀ y ∈ s, (m {ω | t ≤ |inner ℝ (T ω y) y|}).toReal ≤ b) :
    (m {ω | t / (1 - 2 * ε) < ‖T ω‖}).toReal ≤ (s.card : ℝ) * b := by
  let D : E → Set Ω := fun y => {ω | t ≤ |inner ℝ (T ω y) y|}
  let B : Set Ω := ⋃ y ∈ s, D y
  have hsub : {ω | t / (1 - 2 * ε) < ‖T ω‖} ⊆ B := by
    intro ω hω
    by_contra hnot
    have hall : ∀ y ∈ s, |inner ℝ (T ω y) y| ≤ t := fun y hy => by
      by_contra hgt
      exact hnot (Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, le_of_not_ge hgt⟩⟩)
    have hnorm := Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_quadratic_sphere_net
      (T ω) (hT ω) s hε ht hnet hall
    exact (not_lt_of_ge hnorm) hω
  have hmE : m {ω | t / (1 - 2 * ε) < ‖T ω‖} ≠ ⊤ :=
    ne_top_of_le_ne_top hm (measure_mono (Set.subset_univ _))
  have hmD : ∀ y ∈ s, m (D y) ≠ ⊤ := fun y _ =>
    ne_top_of_le_ne_top hm (measure_mono (Set.subset_univ (D y)))
  have hunion : (m {ω | t / (1 - 2 * ε) < ‖T ω‖}).toReal ≤ ∑ y ∈ s, (m (D y)).toReal := by
    ennreal_to_real using
      (measure_mono (μ := m) hsub).trans (measure_biUnion_finset_le (μ := m) s D)
  calc
    (m {ω | t / (1 - 2 * ε) < ‖T ω‖}).toReal ≤ ∑ y ∈ s, (m (D y)).toReal := hunion
    _ ≤ ∑ _y ∈ s, b := sum_le_sum htail
    _ = (s.card : ℝ) * b := by simp

/-- Finite-measure `μ.real` finite-net union bound for quadratic forms on a sphere `ε`-net. -/
theorem measureReal_opNorm_gt_le_of_quadratic_sphere_net
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → E →L[ℝ] E) (hT : ∀ ω, (T ω).IsSymmetric)
    (s : Finset E) {ε t b : ℝ} (hε : ε < 1 / 2) (ht : 0 ≤ t)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (htail : ∀ y ∈ s, μ.real {ω | t ≤ |inner ℝ (T ω y) y|} ≤ b) :
    μ.real {ω | t / (1 - 2 * ε) < ‖T ω‖} ≤ (s.card : ℝ) * b := by
  simpa only [measureReal_def, Measure.coe_toOuterMeasure] using
    OuterMeasure.toReal_opNorm_gt_le_of_quadratic_sphere_net μ.toOuterMeasure
      (measure_lt_top μ Set.univ).ne T hT s hε ht hnet fun y hy => by
        simpa only [measureReal_def, Measure.coe_toOuterMeasure] using htail y hy

end Cslib.ForMathlib.MeasureTheory
