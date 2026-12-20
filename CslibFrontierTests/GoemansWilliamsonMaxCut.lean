/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module

import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamsonCutWeight
import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamsonCurve
import CslibFrontier.Algorithms.Lean.MaxDicut.GoemansWilliamson
import CslibFrontier.Algorithms.Lean.MaxTwoSAT.GoemansWilliamsonMaxTwoSAT
import CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamsonDicut
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Tests for Goemans–Williamson rounding

The constant's numerical bounds and its edge cases, the Section 3.1 cutoff bridge to
`Real.thetaGW`, the triangle `K₃` (three unit vectors at `120°` are optimal for its relaxation,
with objective `9 / 4`, and the rounded cut has expected weight `2`, which is the maximum cut),
a positive-weight single edge with antipodal unit vectors exercising the `θ = π` endpoint of the
Section 3.1 tradeoff curve (where `sin θ = 0`), an interior `3π / 4` instance, and the bridge to
`Cslib.Complexity.MaxCut.cutWeight`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.GoemansWilliamsonMaxCut

open MeasureTheory ProbabilityTheory Real Cslib.Algorithms.Lean.MaxCut
open scoped RealInnerProductSpace

/-! ### The triangle -/

/-- The plane. -/
local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- Three unit vectors at `120°`. -/
noncomputable def tri : Fin 3 → P :=
  ![!₂[1, 0], !₂[-1 / 2, √3 / 2], !₂[-1 / 2, -(√3 / 2)]]

/-- The edges of the triangle. -/
def triEnds : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)]

/-- Unit weights. -/
def triW : Fin 3 → ℝ := fun _ => 1

private theorem sqrt3_sq : √3 ^ 2 = 3 := sq_sqrt (by norm_num)

theorem norm_tri (i : Fin 3) : ‖tri i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sqrt_eq_one]
  fin_cases i <;> simp only [tri, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    norm_eq_abs, sq_abs, Fin.sum_univ_two, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, even_two, Even.neg_pow]
  all_goals nlinarith [sqrt3_sq]

theorem inner_tri (e : Fin 3) : ⟪tri (triEnds e).1, tri (triEnds e).2⟫ = -1 / 2 := by
  fin_cases e <;> simp only [tri, triEnds, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, one_mul, mul_one,
    mul_zero, zero_mul, neg_mul, mul_neg, neg_zero, add_zero]
  nlinarith [sqrt3_sq]

theorem sdpValue_tri : sdpValue triEnds triW tri = 9 / 4 := by
  simp only [sdpValue, inner_tri, triW, Fin.sum_univ_three]
  norm_num

/-- `tri` is optimal: for unit vectors `a`, `b`, `c`, `0 ≤ ‖a + b + c‖²` gives
`⟪a, b⟫ + ⟪b, c⟫ + ⟪c, a⟫ ≥ -3 / 2`. -/
theorem isMaxOn_tri : IsMaxOn (sdpValue triEnds triW) {v' | ∀ i, ‖v' i‖ = 1} tri := by
  intro v (hv : ∀ i, ‖v i‖ = 1)
  simp only [Set.mem_ofPred_eq, sdpValue_tri]
  have h := real_inner_self_nonneg (x := v 0 + v 1 + v 2)
  simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hv,
    real_inner_comm (v 0) (v 1), real_inner_comm (v 0) (v 2), real_inner_comm (v 1) (v 2)] at h
  simp only [sdpValue, triW, Fin.sum_univ_three, triEnds, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    real_inner_comm (v 0) (v 2)]
  linarith

private theorem arccos_neg_half : arccos (-1 / 2) = 2 * π / 3 := by
  rw [neg_div, arccos_neg, ← cos_pi_div_three,
    arccos_cos (by positivity) (by linarith [pi_pos])]
  ring

/-- The rounded cut of the triangle has expected weight `2` (Theorem 3.1). -/
theorem integral_tri :
    ∫ r, cutValue triEnds triW (hyperplaneSide tri r) ∂stdGaussian P = 2 := by
  rw [integral_cutValue_hyperplaneSide triEnds triW norm_tri]
  simp only [inner_tri, arccos_neg_half, triW, Fin.sum_univ_three]
  field_simp
  norm_num

/-- Every cut of the triangle has weight at most `2`. -/
theorem cutValue_tri_le (side : Fin 3 → Bool) : cutValue triEnds triW side ≤ 2 := by
  have key : ∀ a b c : Bool,
      ((if a ≠ b then (1 : ℝ) else 0) + if b ≠ c then 1 else 0) + (if c ≠ a then 1 else 0) ≤ 2 := by
    intro a b c
    cases a <;> cases b <;> cases c <;> norm_num
  simp only [cutValue, triW, Fin.sum_univ_three, triEnds, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact key _ _ _

/-- The headline guarantee applies to the triangle: its hypotheses are satisfiable. -/
example (side : Fin 3 → Bool) :
    goemansWilliamsonConstant * cutValue triEnds triW side ≤
      ∫ r, cutValue triEnds triW (hyperplaneSide tri r) ∂stdGaussian P :=
  goemansWilliamsonConstant_mul_cutValue_le_integral triEnds (fun _ => zero_le_one) norm_tri
    isMaxOn_tri side

/-- The rounding of the triangle achieves the maximum cut exactly in expectation, so the
guarantee `α · 2 ≤ 2` holds strictly. -/
example : goemansWilliamsonConstant * cutValue triEnds triW ![true, false, false] <
    ∫ r, cutValue triEnds triW (hyperplaneSide tri r) ∂stdGaussian P := by
  rw [integral_tri]
  have h : cutValue triEnds triW ![true, false, false] = 2 := by
    simp only [cutValue, triW, Fin.sum_univ_three, triEnds]
    norm_num
  rw [h]
  nlinarith [goemansWilliamsonConstant_lt]

/-- Some hyperplane cut of the triangle has weight at least `α · 2`. -/
example : ∃ r : P, ∀ side : Fin 3 → Bool,
    goemansWilliamsonConstant * (cutValue triEnds triW side - 0) ≤
      cutValue triEnds triW (hyperplaneSide tri r) :=
  exists_forall_goemansWilliamsonConstant_mul_sub_le triEnds (fun _ => zero_le_one) norm_tri
    fun v' hv' => by rw [add_zero]; exact isMaxOn_iff.1 isMaxOn_tri v' hv'

/-- An optimal solution exists in the plane. -/
example : ∃ v : Fin 3 → P, (∀ i, ‖v i‖ = 1) ∧
    IsMaxOn (sdpValue triEnds triW) {v' | ∀ i, ‖v' i‖ = 1} v :=
  exists_isMaxOn_sdpValue triEnds triW

/-! ### The bridge to `MaxCut.cutWeight` -/

/-- A weighted path `0 - 1 - 2` with weights `3` and `5`, and a self-loop of weight `7`. -/
def pathL : List Cslib.Complexity.MaxCut.WeightedEdge := [⟨0, 1, 3⟩, ⟨1, 2, 5⟩, ⟨2, 2, 7⟩]

/-- Cutting off vertex `1` cuts both path edges but never the self-loop. -/
example : cutValue (fun i : Fin pathL.length => (pathL[i].u, pathL[i].v))
    (fun i => (pathL[i].weight : ℝ)) (fun n => decide (n = 1)) = 8 := by
  rw [cutValue_eq_cutWeight,
    show Cslib.Complexity.MaxCut.cutWeight pathL (fun n => decide (n = 1)) = 8 by decide]
  norm_num

end CslibFrontierTests.GoemansWilliamsonMaxCut

/-! ### Tradeoff curve: positive-weight single edge at `θ = π` and interior `3π / 4` -/

namespace CslibFrontierTests.GoemansWilliamsonMaxCut

open MeasureTheory ProbabilityTheory Real Cslib.Algorithms.Lean.MaxCut
open scoped RealInnerProductSpace

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- A single edge connecting vertices `0` and `1`. -/
private def singleEdgeEnds : Fin 1 → Fin 2 × Fin 2 := fun _ => (0, 1)

/-- Positive edge weight `5`. -/
private def singleEdgeW : Fin 1 → ℝ := fun _ => 5

/-- Antipodal unit vectors in the plane (`⟪u, v⟫ = -1`, angle `θ = π`). -/
private noncomputable def antipodal : Fin 2 → P := ![!₂[1, 0], !₂[-1, 0]]

private theorem norm_antipodal (i : Fin 2) : ‖antipodal i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sqrt_eq_one]
  fin_cases i <;> simp [antipodal, Fin.sum_univ_two]

private theorem inner_antipodal : ⟪antipodal 0, antipodal 1⟫ = -1 := by
  simp [antipodal, PiLp.inner_apply, Fin.sum_univ_two]

private theorem sdpFraction_antipodal : sdpFraction singleEdgeEnds singleEdgeW antipodal = 1 := by
  simp only [sdpFraction, sdpValue, singleEdgeEnds, singleEdgeW, Fin.sum_univ_one, inner_antipodal]
  norm_num

private theorem isMaxOn_antipodal :
    IsMaxOn (sdpValue singleEdgeEnds singleEdgeW) {v' | ∀ i, ‖v' i‖ = 1} antipodal := by
  intro v (hv : ∀ i, ‖v i‖ = 1)
  simp only [Set.mem_ofPred_eq, sdpValue, singleEdgeEnds, singleEdgeW, Fin.sum_univ_one,
    inner_antipodal]
  have h := abs_real_inner_le_norm (v 0) (v 1)
  rw [hv 0, hv 1, mul_one, abs_le] at h
  linarith [h.1]

private theorem maxCutOpt_singleEdge : maxCutOpt singleEdgeEnds singleEdgeW = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨cutFraction singleEdgeEnds singleEdgeW ![true, false], ⟨_, rfl⟩⟩ ?_
    rintro _ ⟨s, rfl⟩
    exact cutFraction_le_one singleEdgeEnds (fun _ => by norm_num [singleEdgeW])
      (by norm_num [singleEdgeW]) s
  · have h1 : cutFraction singleEdgeEnds singleEdgeW ![true, false] = 1 :=
      cutFraction_eq_one_of_forall_ne singleEdgeEnds (by norm_num [singleEdgeW])
        (by intro e; simp [singleEdgeEnds])
    exact h1 ▸ cutFraction_le_maxCutOpt singleEdgeEnds (by norm_num [singleEdgeW])
      ![true, false]

/-- At the endpoint `θ = π` (where `sin θ = 0` and the tangent formula's denominator vanishes),
the antipodal single-edge instance satisfies the SDP threshold and exercises
`goemansWilliamson_curve_guarantee` directly through ordinary imports. -/
example :
    π / π ≤
      ∫ r, cutFraction singleEdgeEnds singleEdgeW (hyperplaneSide antipodal r) ∂stdGaussian P :=
  goemansWilliamson_curve_guarantee singleEdgeEnds
    (fun _ => by norm_num [singleEdgeW]) (by norm_num [singleEdgeW]) norm_antipodal
    (by linarith [thetaGW_mem_Ioo_pi_div_two.2, pi_pos]) le_rfl
    (by rw [cos_pi, sdpFraction_antipodal]; norm_num)

/-- Theorem 3.1.1 (`goemansWilliamson_large_cut_guarantee`) on the antipodal single-edge
instance (`A = 1 ≥ γ`). -/
example :
    (arccos (1 - 2 * sdpFraction singleEdgeEnds singleEdgeW antipodal) / π /
        sdpFraction singleEdgeEnds singleEdgeW antipodal) *
      sdpValue singleEdgeEnds singleEdgeW antipodal ≤
      ∫ r, cutValue singleEdgeEnds singleEdgeW (hyperplaneSide antipodal r) ∂stdGaussian P :=
  goemansWilliamson_large_cut_guarantee singleEdgeEnds
    (fun _ => by norm_num [singleEdgeW]) (by norm_num [singleEdgeW]) norm_antipodal
    (by rw [sdpFraction_antipodal]; exact one_sub_cos_thetaGW_div_two_mem_Ioo.2.le)

/-- Exact-SDP-optimal corollaries (`goemansWilliamson_curve_of_maxCutOpt`,
`goemansWilliamson_three_fourths`, `goemansWilliamson_four_fifths`, and
`goemansWilliamson_near_bipartite` at `ε = 0`) all instantiate on the antipodal single edge. -/
example :
    (3 / 4 : ℝ) ≤
      ∫ r, cutFraction singleEdgeEnds singleEdgeW (hyperplaneSide antipodal r) ∂stdGaussian P ∧
    (4 / 5 : ℝ) ≤
      ∫ r, cutFraction singleEdgeEnds singleEdgeW (hyperplaneSide antipodal r) ∂stdGaussian P ∧
    1 - 2 / π * arcsin √0 ≤
      ∫ r, cutFraction singleEdgeEnds singleEdgeW (hyperplaneSide antipodal r) ∂stdGaussian P := by
  have hw : ∀ e, 0 ≤ singleEdgeW e := fun _ => by norm_num [singleEdgeW]
  have hsum : 0 < ∑ e, singleEdgeW e := by norm_num [singleEdgeW]
  refine ⟨?_, ?_, ?_⟩
  · exact goemansWilliamson_three_fourths singleEdgeEnds hw hsum norm_antipodal isMaxOn_antipodal
      (by
        rw [maxCutOpt_singleEdge]
        have hsqrt : (1 : ℝ) ≤ √2 := by
          rw [← sqrt_one]
          exact sqrt_le_sqrt (by norm_num)
        have hdiv : 1 / (2 * √2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith)
  · exact goemansWilliamson_four_fifths singleEdgeEnds hw hsum norm_antipodal isMaxOn_antipodal
      (by
        rw [maxCutOpt_singleEdge]
        have : √5 ≤ 3 := by
          rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact sqrt_le_sqrt (by norm_num)
        linarith)
  · exact goemansWilliamson_near_bipartite singleEdgeEnds hw hsum norm_antipodal isMaxOn_antipodal
      le_rfl (by linarith [one_sub_cos_thetaGW_div_two_mem_Ioo.2])
      (by rw [maxCutOpt_singleEdge]; norm_num)

/-- Two unit vectors at angle `3π / 4 ∈ (thetaGW, π)`, exercising the interior tangent branch
of `goemansWilliamson_curve_guarantee` and Theorem 3.1.1. -/
private noncomputable def angleThreeFourths : Fin 2 → P :=
  ![!₂[1, 0], !₂[-(√2 / 2), √2 / 2]]

private theorem norm_angleThreeFourths (i : Fin 2) : ‖angleThreeFourths i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, sqrt_eq_one]
  have hsq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  fin_cases i
  · simp [angleThreeFourths, Fin.sum_univ_two]
  · simp only [angleThreeFourths, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_eq_abs, sq_abs, Fin.sum_univ_two, Matrix.cons_val_zero,
      even_two, Even.neg_pow]
    nlinarith [hsq]

private theorem inner_angleThreeFourths :
    ⟪angleThreeFourths 0, angleThreeFourths 1⟫ = -(√2 / 2) := by
  simp [angleThreeFourths, PiLp.inner_apply, Fin.sum_univ_two]

example :
    3 * π / 4 / π ≤
      ∫ r, cutFraction singleEdgeEnds singleEdgeW
        (hyperplaneSide angleThreeFourths r) ∂stdGaussian P := by
  refine goemansWilliamson_curve_guarantee singleEdgeEnds
    (fun _ => by norm_num [singleEdgeW]) (by norm_num [singleEdgeW]) norm_angleThreeFourths
    thetaGW_mem_Ioo_pi_div_two.2.le (by linarith [pi_pos]) ?_
  simp only [sdpFraction, sdpValue, singleEdgeEnds, singleEdgeW, Fin.sum_univ_one,
    inner_angleThreeFourths]
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  linarith

end CslibFrontierTests.GoemansWilliamsonMaxCut

/-! ### MAX-2SAT and MAX-DICUT rounding extensions -/

namespace CslibFrontierTests.GoemansWilliamsonExtensions

open MeasureTheory ProbabilityTheory Real Cslib.Logic.PL
open Cslib.Algorithms.Lean.MaxCut
open Cslib.Algorithms.Lean.MaxTwoSAT
open Cslib.Algorithms.Lean.MaxDicut
open Cslib.ForMathlib.Real (DicutAngleSet mem_dicutAngleSet_iff goemansWilliamsonDicutConstant
  goemansWilliamsonDicutConstant_lt lt_goemansWilliamsonDicutConstant
  goemansWilliamsonDicutConstant_mul_add_cos_le)
open scoped RealInnerProductSpace

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e0 : Vec2 := !₂[1, 0]

private theorem norm_e0 : ‖e0‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, PiLp.inner_apply]
  simp [e0]

private theorem norm_neg_e0 : ‖-e0‖ = 1 := by
  rw [norm_neg, norm_e0]

private theorem inner_e0_e0 : ⟪e0, e0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0, one_pow]

example : (2 * π / 3, 2 * π / 3, 2 * π / 3) ∈ DicutAngleSet ∧
    goemansWilliamsonDicutConstant / 4 *
      (1 + cos (2 * π / 3) + cos (2 * π / 3) + cos (2 * π / 3)) ≤
      1 - (2 * π / 3 + 2 * π / 3 + 2 * π / 3) / (2 * π) := by
  have hpi : 0 < π := pi_pos
  have hmem : (2 * π / 3, 2 * π / 3, 2 * π / 3) ∈ DicutAngleSet :=
    mem_dicutAngleSet_iff.2 ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨hmem, goemansWilliamsonDicutConstant_mul_add_cos_le hmem⟩

private def sample2CNF : CNF ℕ :=
  [[(0, true)], [(0, false)], [(0, true), (1, true)], [(0, false), (1, false)]]

private theorem sample2CNF_le2 : ∀ c ∈ sample2CNF, c.length ≤ 2 := by
  intro c hc
  simp only [sample2CNF, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

private theorem sample2CNF_mem_maxTwoSAT :
    (⟨sample2CNF, 3⟩ : Cslib.Complexity.MaxTwoSATInstance) ∈ Cslib.Complexity.MaxTwoSAT := by
  refine Cslib.Complexity.mem_MaxTwoSAT_iff.2 ⟨sample2CNF_le2, fun n => n == 0, ?_⟩
  decide

private theorem sample2CNF_countP_le_three (σ : ℕ → Bool) :
    sample2CNF.countP (Clause.eval σ) ≤ 3 := by
  change (sample2CNF.map (Clause.eval σ)).count true ≤ 3
  have h01 : ∀ b0 b1 : Bool,
      ((sample2CNF.map (Clause.eval (fun n => if n = 0 then b0 else b1))).count true) ≤ 3 := by
    decide
  simpa [sample2CNF, Clause.eval, Literal.eval] using h01 (σ 0) (σ 1)

example : (⟨sample2CNF, 4⟩ : Cslib.Complexity.MaxTwoSATInstance) ∉ Cslib.Complexity.MaxTwoSAT := by
  intro hmem
  obtain ⟨_, σ, h4⟩ := Cslib.Complexity.mem_MaxTwoSAT_iff.1 hmem
  have h3 := sample2CNF_countP_le_three σ
  omega

private noncomputable def satOptVec : Option ℕ → Vec2
  | none => e0
  | some 0 => e0
  | some _ => -e0

private theorem norm_satOptVec (o : Option ℕ) : ‖satOptVec o‖ = 1 := by
  rcases o with _ | n
  · exact norm_e0
  · cases n with
    | zero => exact norm_e0
    | succ _ => exact norm_neg_e0

private theorem satSdpValue_sample2CNF_eq (v : Option ℕ → Vec2) :
    satSdpValue (fun i : Fin sample2CNF.length => sample2CNF[i]) (fun _ => 1) v =
      2 + (1 - ⟪v (some 0), v (some 1)⟫) / 2 := by
  unfold satSdpValue
  change (∑ j : Fin 4, (1 : ℝ) * satSdpClause v sample2CNF[j]) = _
  rw [Fin.sum_univ_four]
  simp only [one_mul]
  change satSdpClause v [(0, true)] + satSdpClause v [(0, false)] +
      satSdpClause v [(0, true), (1, true)] + satSdpClause v [(0, false), (1, false)] = _
  simp only [satSdpClause, litVector, ↓reduceIte, Bool.false_eq_true, inner_neg_left,
    inner_neg_right, neg_neg]
  ring

private theorem isMaxOn_satOptVec :
    IsMaxOn (satSdpValue (fun i : Fin sample2CNF.length => sample2CNF[i]) (fun _ => 1))
      {v' | ∀ o, ‖v' o‖ = 1} satOptVec := by
  rw [isMaxOn_iff]
  intro v' hv'
  rw [satSdpValue_sample2CNF_eq, satSdpValue_sample2CNF_eq]
  have hopt_val : ⟪satOptVec (some 0), satOptVec (some 1)⟫ = -1 := by
    simp only [satOptVec, inner_neg_right, inner_e0_e0]
  have hbound : -1 ≤ ⟪v' (some 0), v' (some 1)⟫ := by
    have h := abs_real_inner_le_norm (v' (some 0)) (v' (some 1))
    rw [hv' (some 0), hv' (some 1), mul_one, abs_le] at h
    exact h.1
  linarith

example :
    (0.87856 : ℝ) * 3 <
      ∫ r : Vec2, (sample2CNF.countP (Clause.eval (satHyperplaneAssignment satOptVec r)) : ℝ)
        ∂stdGaussian Vec2 ∧
    (∃ r : Vec2, ∀ σ : ℕ → Bool,
      goemansWilliamsonConstant * satValue (fun i : Fin sample2CNF.length => sample2CNF[i])
          (fun _ => 1) σ ≤
        satValue (fun i : Fin sample2CNF.length => sample2CNF[i]) (fun _ => 1)
          (satHyperplaneAssignment satOptVec r)) := by
  have hint := goemansWilliamsonConstant_mul_target_le_integral_of_mem
    sample2CNF_mem_maxTwoSAT norm_satOptVec (ε := 0)
    (fun v' hv' => by simpa only [add_zero] using isMaxOn_iff.1 isMaxOn_satOptVec v' hv')
  rw [sub_zero] at hint
  have hlt : (0.87856 : ℝ) * 3 < goemansWilliamsonConstant * ((3 : ℕ) : ℝ) := by
    have h := lt_goemansWilliamsonConstant
    norm_num at h ⊢
    linarith
  have hforall := exists_forall_goemansWilliamsonConstant_mul_sub_le
    (fun i : Fin sample2CNF.length => sample2CNF[i])
    (fun i => sample2CNF_le2 _ (List.getElem_mem i.isLt)) (fun _ => zero_le_one)
    norm_satOptVec (ε := 0)
    (fun v' hv' => by simpa only [add_zero] using isMaxOn_iff.1 isMaxOn_satOptVec v' hv')
  simp only [sub_zero] at hforall
  exact ⟨hlt.trans_le hint, hforall⟩

private def asymEnds : Fin 2 → Fin 2 × Fin 2 := ![(0, 1), (1, 0)]
private noncomputable def asymWeights : Fin 2 → ℝ := ![2, 1]

private theorem asymWeights_nonneg (e : Fin 2) : 0 ≤ asymWeights e := by
  fin_cases e <;> simp [asymWeights]

private noncomputable def asymOptVec : Option (Fin 2) → Vec2
  | none => e0
  | some 0 => e0
  | some 1 => -e0

private theorem norm_asymOptVec (o : Option (Fin 2)) : ‖asymOptVec o‖ = 1 := by
  rcases o with _ | x
  · exact norm_e0
  · fin_cases x <;> [exact norm_e0; exact norm_neg_e0]

private theorem isMaxOn_asymOptVec :
    IsMaxOn (dicutSdpValue asymEnds asymWeights) {v' | ∀ o, ‖v' o‖ = 1} asymOptVec := by
  rw [isMaxOn_iff]
  intro v' hv'
  have hmax : dicutSdpValue asymEnds asymWeights v' ≤ 2 := by
    unfold dicutSdpValue asymEnds asymWeights
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : -1 ≤ ⟪v' (some 0), v' none⟫ ∧ ⟪v' (some 0), v' none⟫ ≤ 1 := by
      have h := abs_real_inner_le_norm (v' (some 0)) (v' none)
      rwa [hv' _, hv' _, mul_one, abs_le] at h
    have h1 : -1 ≤ ⟪v' (some 1), v' none⟫ ∧ ⟪v' (some 1), v' none⟫ ≤ 1 := by
      have h := abs_real_inner_le_norm (v' (some 1)) (v' none)
      rwa [hv' _, hv' _, mul_one, abs_le] at h
    have h01 : -1 ≤ ⟪v' (some 0), v' (some 1)⟫ ∧ ⟪v' (some 0), v' (some 1)⟫ ≤ 1 := by
      have h := abs_real_inner_le_norm (v' (some 0)) (v' (some 1))
      rwa [hv' _, hv' _, mul_one, abs_le] at h
    have h10 : ⟪v' (some 1), v' (some 0)⟫ = ⟪v' (some 0), v' (some 1)⟫ := real_inner_comm _ _
    linarith
  have hval : dicutSdpValue asymEnds asymWeights asymOptVec = 2 := by
    unfold dicutSdpValue asymEnds asymWeights asymOptVec
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_left,
      inner_neg_right, inner_e0_e0]
    norm_num
  exact hmax.trans_eq hval.symm

example :
    (0.79607 : ℝ) * 2 <
      ∫ r : Vec2, dicutValue asymEnds asymWeights (dicutHyperplaneSet asymOptVec r)
        ∂stdGaussian Vec2 ∧
    (∃ r : Vec2, ∀ S : Fin 2 → Bool,
      goemansWilliamsonDicutConstant * dicutValue asymEnds asymWeights S ≤
        dicutValue asymEnds asymWeights (dicutHyperplaneSet asymOptVec r)) := by
  have hint := goemansWilliamsonDicutConstant_mul_dicutValue_le_integral asymEnds
    asymWeights_nonneg norm_asymOptVec isMaxOn_asymOptVec (fun i => i == 0)
  have hval : dicutValue asymEnds asymWeights (fun i : Fin 2 => i == 0) = 2 := by
    simp [dicutValue, asymEnds, asymWeights]
  rw [hval] at hint
  have hlt : (0.79607 : ℝ) * 2 < goemansWilliamsonDicutConstant * 2 := by
    linarith [lt_goemansWilliamsonDicutConstant]
  have hforall := exists_forall_goemansWilliamsonDicutConstant_mul_sub_le asymEnds
    asymWeights_nonneg norm_asymOptVec (ε := 0)
    (fun v' hv' => by simpa only [add_zero] using isMaxOn_iff.1 isMaxOn_asymOptVec v' hv')
  simp only [sub_zero] at hforall
  exact ⟨hlt.trans_le hint, hforall⟩

section BalancedTriangle

open GoemansWilliamsonMaxCut (tri triEnds triW norm_tri isMaxOn_tri)

private noncomputable def cycle3OptVec : Option (Fin 3) → Vec2
  | none => e0
  | some i => tri i

private theorem norm_cycle3OptVec (o : Option (Fin 3)) : ‖cycle3OptVec o‖ = 1 := by
  rcases o with _ | i
  · exact norm_e0
  · exact norm_tri i

private theorem isBalancedDigraph_cycle3 : IsBalancedDigraph triEnds triW := by
  refine isBalancedDigraph_of_outdeg_eq_indeg fun x => ?_
  fin_cases x <;> simp [triEnds, triW, Fin.sum_univ_three]

private theorem isMaxOn_cycle3OptVec :
    IsMaxOn (dicutSdpValue triEnds triW) {v' | ∀ o, ‖v' o‖ = 1} cycle3OptVec := by
  rw [isMaxOn_iff]
  intro v' hv'
  have h1 : 2 * dicutSdpValue triEnds triW v' = sdpValue triEnds triW (fun x => v' (some x)) :=
    two_mul_dicutSdpValue_eq_sdpValue_of_isBalancedDigraph isBalancedDigraph_cycle3 v'
  have h2 : 2 * dicutSdpValue triEnds triW cycle3OptVec = sdpValue triEnds triW tri :=
    two_mul_dicutSdpValue_eq_sdpValue_of_isBalancedDigraph isBalancedDigraph_cycle3 cycle3OptVec
  have hmax : sdpValue triEnds triW (fun x => v' (some x)) ≤ sdpValue triEnds triW tri :=
    isMaxOn_iff.1 isMaxOn_tri (fun x => v' (some x)) fun x => hv' (some x)
  linarith

example :
    (0.87856 : ℝ) <
      ∫ r : Vec2, dicutValue triEnds triW (dicutHyperplaneSet cycle3OptVec r) ∂stdGaussian Vec2 ∧
    goemansWilliamsonDicutConstant < 0.79608 := by
  have hint := goemansWilliamsonConstant_mul_sub_le_integral_of_isBalancedDigraph triEnds
    (fun _ => zero_le_one) (w := triW) isBalancedDigraph_cycle3 norm_cycle3OptVec (ε := 0)
    (fun v' hv' => by simpa only [add_zero] using isMaxOn_iff.1 isMaxOn_cycle3OptVec v' hv')
    (fun x => x == 0)
  have hval : dicutValue triEnds triW (fun x : Fin 3 => x == 0) = 1 := by
    unfold dicutValue triEnds triW
    rw [Fin.sum_univ_three]
    norm_num
  rw [hval, sub_zero, mul_one] at hint
  exact ⟨lt_goemansWilliamsonConstant.trans_le hint, goemansWilliamsonDicutConstant_lt⟩

end BalancedTriangle

end CslibFrontierTests.GoemansWilliamsonExtensions
