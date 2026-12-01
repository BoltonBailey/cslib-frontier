/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module

public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamsonCutWeight
import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamsonCurve

/-! # Tests for Goemans–Williamson rounding

The constant's numerical bounds and its edge cases, the Section 3.1 cutoff bridge to
`Real.thetaGW`, the triangle `K₃` (three unit vectors at `120°` are optimal for its relaxation,
with objective `9 / 4`, and the rounded cut has expected weight `2`, which is the maximum cut),
a positive-weight single edge with antipodal unit vectors exercising the `θ = π` endpoint of the
Section 3.1 tradeoff curve (where `sin θ = 0`), an interior `3π / 4` instance, and the bridge to
`Cslib.Complexity.MaxCut.cutWeight`. -/

public section

namespace CslibFrontierTests.GoemansWilliamsonMaxCut

open MeasureTheory ProbabilityTheory Real Cslib.Algorithms.Lean.MaxCut
open scoped RealInnerProductSpace

/-! ### The constant -/

example : (0.87856 : ℝ) < goemansWilliamsonConstant ∧ goemansWilliamsonConstant < 0.87857 :=
  ⟨lt_goemansWilliamsonConstant, goemansWilliamsonConstant_lt⟩

/-- The constant is strictly below `1`: random-hyperplane rounding is not exact. -/
example : goemansWilliamsonConstant < 1 := goemansWilliamsonConstant_lt.trans (by norm_num)

/-- At `y = -1` (antipodal vectors) the inequality of Lemma 3.4 reads `α ≤ 1`. -/
example : goemansWilliamsonConstant * ((1 - -1) / 2) ≤ arccos (-1) / π :=
  goemansWilliamsonConstant_mul_le_arccos le_rfl (by norm_num)

/-- At `y = 1` (equal vectors) both sides of Lemma 3.4 vanish. -/
example : goemansWilliamsonConstant * ((1 - 1) / 2) = 0 ∧ arccos 1 / π = 0 := by
  simp

/-- Section 3.1 bridge: `thetaGW` attains `α`, and `γ = (1 - cos thetaGW) / 2` minimizes
`h(x) / x` on `(0, 1]` with value `α`. -/
example :
    goemansWilliamsonConstant = 2 / π * thetaGW / (1 - cos thetaGW) ∧
    arccos (1 - 2 * ((1 - cos thetaGW) / 2)) / π / ((1 - cos thetaGW) / 2) =
      goemansWilliamsonConstant ∧
    IsMinOn (fun x => arccos (1 - 2 * x) / π / x) (Set.Ioc 0 1) ((1 - cos thetaGW) / 2) :=
  ⟨goemansWilliamsonConstant_eq, arccos_one_sub_two_mul_div_eq_goemansWilliamsonConstant,
    isMinOn_arccos_one_sub_two_mul_div⟩

/-! ### The triangle -/

/-- The plane. -/
local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- Three unit vectors at `120°`. -/
@[expose] noncomputable def tri : Fin 3 → P :=
  ![!₂[1, 0], !₂[-1 / 2, √3 / 2], !₂[-1 / 2, -(√3 / 2)]]

/-- The edges of the triangle. -/
@[expose] def triEnds : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)]

/-- Unit weights. -/
@[expose] def triW : Fin 3 → ℝ := fun _ => 1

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

end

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
    exact cutFraction_le_one singleEdgeEnds (fun _ => by norm_num [singleEdgeW]) s
  · have h1 : cutFraction singleEdgeEnds singleEdgeW ![true, false] = 1 :=
      cutFraction_eq_one_of_forall_ne singleEdgeEnds (by norm_num [singleEdgeW])
        (by intro e; simp [singleEdgeEnds])
    exact h1 ▸ cutFraction_le_maxCutOpt singleEdgeEnds (fun _ => by norm_num [singleEdgeW])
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
