/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphCutCurve
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.BoundedRationalRelations
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.ChartEquation
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphAvoidance
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.RingTheory.MvPolynomial.HypersurfaceImage
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ProjectiveChartJacobian
import CslibFrontier.Tactic.TotalDegree
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# Nonsingular displacements for compressed cuts on the parse-table graph

On a standard chart of the compactified parse-table graph, one compressed cut is stored as a
short row over a small advice field: a compression base, a weighted output offset, and a
linear form in the chart coordinates. Deforming the cuts linearly in a time variable `t`, as
`Dᵢ + t (zᵢ - vᵢ)` with chart coordinates `zᵢ` and a constant displacement `v`, gives the curves
through the chosen graph point used in Section 17 of [OpenAI2026HamiltonianPermanent]. This file
shows that one displacement from a finite advice field above an explicit size budget makes the
cleared equations, in time and the original parameters, nonsingular at the generic point of
every time-dominant component.

The proof multiplies the boundary coordinate of the chart by the cleared quotient-rule
Jacobian of the deformed equations. This product does not depend on the displacement, and its
top coefficient in `t` is the determinant of the chart change times a unit, so it is nonzero
in every characteristic. A relation of bounded degree between time, the original parameters
and the product then leaves fewer bad displacements than the advice field has elements.

## Main definitions

* `GraphCutAdvice`: one compressed cut row over an advice field.
* `GraphCutAdvice.equation`: the cleared equation of a row and its displacement, in time and
  the original parameters, with its evaluation (`GraphCutAdvice.eval_equation`), degree bound
  (`GraphCutAdvice.totalDegree_equation_le`) and change of coefficients
  (`GraphCutAdvice.map_equation`).
* `GraphCutAdvice.graphCut`: the cut that a row defines on a graph chart.
* `GraphCutAdvice.ofWeightedHyperplanes`: the row compressing output targets and a family of
  chart hyperplanes.
* `HasNonsingularGraphDisplacement`: the cleared equations are nonsingular at the generic point
  of every time-dominant component of the displaced cuts.
* `graphRationalDegreeBudget`, `graphDisplacementFieldBudget`: the explicit degree and field-size
  budgets.

## Main results

* `GraphCutAdvice.graphCut_ofWeightedHyperplanes`: the compressed row gives the weighted cut of
  its targets and hyperplanes.
* `exists_graph_advice_displacement_nonsingular_of_card`: an advice field above the budget
  contains a displacement making the cleared equations nonsingular.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 17.2, proof of
  Proposition 17.2, p. 70][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Ideal MvPolynomial Cslib.ForMathlib.MvPolynomial
open scoped Matrix

universe u v

variable {k : Type u} [Field k] {m s n : ℕ}

private abbrev ChartRing (k : Type*) [Field k] {m s n : ℕ} (j : Option (Param m s n)) :=
  ↥(graphChartEval k m s n j).range

private abbrev OverlapRing (k : Type*) [Field k] {m s n : ℕ} (j : Option (Param m s n)) :=
  Localization.Away (graphChartBoundary (k := k) j)

private noncomputable def parameterRatio (j : Option (Param m s n)) (i : Param m s n) :
    ChartRing k j := (graphChartEval k m s n j).rangeRestrict (X (.inl (some i)))

private noncomputable def overlapParameters (j : Option (Param m s n)) (i : Param m s n) :
    OverlapRing k j :=
  algebraMap (ChartRing k j) _ (parameterRatio j i) *
    IsLocalization.Away.invSelf (graphChartBoundary (k := k) j)

private noncomputable def overlapToAmbient (j : Option (Param m s n)) :
    OverlapRing k j →ₐ[k] FractionRing (MvPolynomial (Param m s n) k) :=
  IsLocalization.Away.liftAlgHom (graphChartBoundary (k := k) j)
    (f := (graphChartEval k m s n j).range.val)
    (isUnit_iff_ne_zero.mpr (Subtype.val_injective.ne (graphChartBoundary_ne_zero j)))

private theorem overlapToAmbient_algebraMap (j : Option (Param m s n)) (r : ChartRing k j) :
    overlapToAmbient (k := k) j (algebraMap (ChartRing k j) (OverlapRing k j) r) = r.val := by
  simp [overlapToAmbient, IsLocalization.Away.liftAlgHom_apply]

private theorem overlapToAmbient_injective (j : Option (Param m s n)) :
    Function.Injective (overlapToAmbient (k := k) j) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (graphChartBoundary (k := k) j))
    (overlapToAmbient (k := k) j).toRingHom).mpr
  intro r r'
  change _ ↔ overlapToAmbient (k := k) j (algebraMap (ChartRing k j) (OverlapRing k j) r) =
    overlapToAmbient (k := k) j (algebraMap (ChartRing k j) (OverlapRing k j) r')
  rw [overlapToAmbient_algebraMap, overlapToAmbient_algebraMap]
  exact ⟨fun h => (overlapToAmbient_algebraMap j r).symm.trans
      ((congrArg (overlapToAmbient (k := k) j) h).trans (overlapToAmbient_algebraMap j r')),
    fun h => congrArg (algebraMap (ChartRing k j) (OverlapRing k j)) (Subtype.ext h)⟩

private theorem overlapToAmbient_overlapParameters (j : Option (Param m s n)) (i : Param m s n) :
    overlapToAmbient (k := k) j (overlapParameters j i) =
      algebraMap (MvPolynomial (Param m s n) k) _ (X i) := by
  let F := FractionRing (MvPolynomial (Param m s n) k)
  let x (i : Param m s n) := algebraMap (MvPolynomial (Param m s n) k) F (X i)
  let b := graphChartBoundary (k := k) j
  have hratio : (parameterRatio (k := k) j i).val = x i * b.val := by
    change graphChartEval k m s n j (X (.inl (some i))) =
      x i * graphChartEval k m s n j (X (.inl none))
    simp [graphChartEval, x, F, div_eq_mul_inv]
  have hinv : b.val * overlapToAmbient (k := k) j (IsLocalization.Away.invSelf b) = 1 := by
    simpa only [map_mul, overlapToAmbient_algebraMap, map_one] using
      congrArg (overlapToAmbient (k := k) j)
        (IsLocalization.Away.mul_invSelf (S := OverlapRing k j) b)
  change overlapToAmbient (k := k) j (overlapParameters j i) = x i
  rw [overlapParameters, map_mul, overlapToAmbient_algebraMap, hratio, mul_assoc, hinv, mul_one]

private theorem overlap_denominator (j : Option (Param m s n)) :
    aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartBoundary (k := k) j) = 1 := by
  classical
  apply overlapToAmbient_injective (k := k) j
  rw [map_mul, map_one, overlapToAmbient_algebraMap, comp_aeval_apply]
  change aeval _ (chartDenominator (k := k) j) *
    graphChartEval k m s n j (X (.inl none)) = 1
  cases j with
  | none => simp [graphChartEval, chartDenominator]
  | some a =>
    let F := FractionRing (MvPolynomial (Param m s n) k)
    have ha : algebraMap (MvPolynomial (Param m s n) k) F (X a) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero a)
    simp [graphChartEval, chartDenominator, overlapToAmbient_overlapParameters, ha, F]

private theorem overlap_chartCoord (j : Option (Param m s n)) (i : Param m s n) :
    aeval (overlapParameters (k := k) j) (chartNumerator (k := k) j i) *
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartBoundary (k := k) j) =
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartCoord k m s n j i) := by
  classical
  apply overlapToAmbient_injective (k := k) j
  rw [map_mul, overlapToAmbient_algebraMap, overlapToAmbient_algebraMap, comp_aeval_apply]
  change aeval _ (chartNumerator (k := k) j i) * graphChartEval k m s n j (X (.inl none)) = _
  cases j with
  | none =>
    change _ = graphChartEval k m s n none (X (.inl (some i)))
    simp [chartNumerator, graphChartEval, overlapToAmbient_overlapParameters]
  | some a =>
    by_cases h : i = a
    · subst i
      simp [chartNumerator, graphChartCoord]
    · have hz : (graphChartCoord k m s n (some a) i).val =
          graphChartEval k m s n (some a) (X (.inl (some i))) := by
        simp [graphChartCoord, h]
      rw [hz]
      simp [chartNumerator, graphChartEval, overlapToAmbient_overlapParameters, Ne.symm h,
        div_eq_mul_inv]

private theorem overlap_graphOutput (j : Option (Param m s n)) (i : DegreeIndex m n) :
    aeval (overlapParameters (k := k) j)
      (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)) =
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartOutput k m s n j i) := by
  apply overlapToAmbient_injective (k := k) j
  rw [overlapToAmbient_algebraMap, comp_aeval_apply]
  simp only [overlapToAmbient_overlapParameters]
  have he : aeval (fun i : Param m s n => algebraMap (MvPolynomial (Param m s n) k)
      (FractionRing _) (X i)) = IsScalarTower.toAlgHom k (MvPolynomial (Param m s n) k)
        (FractionRing (MvPolynomial (Param m s n) k)) := by
    apply algHom_ext
    intro i
    simp
  rw [he]
  change _ = graphChartEval k m s n j (X (.inr i))
  simp [graphChartEval]

private theorem overlap_coord_scaled (j : Option (Param m s n)) (i : Param m s n) :
    aeval (overlapParameters (k := k) j) (chartNumerator (k := k) j i) =
      aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
        algebraMap (ChartRing k j) (OverlapRing k j) (graphChartCoord k m s n j i) := by
  rw [← overlap_chartCoord j i, mul_left_comm, overlap_denominator, mul_one]

/-- One compressed cut on a graph chart, stored over an advice field `E`: the compression
base and weighted output offset, together with the coefficients of a linear form in the chart
coordinates indexed by `I`. The constant term of the cut is carried by the offset. -/
structure GraphCutAdvice (I E : Type*) where
  /-- Base for the powers encoding multivariate output indices. -/
  base : E
  /-- Weighted target output at the chosen base. -/
  offset : E
  /-- Coefficients of the weighted linear form in the chart coordinates. -/
  linear : I → E

/-- Extend the scalars of a stored cut row. -/
def GraphCutAdvice.map {E I : Type*} [Field E]
    (r : GraphCutAdvice I E) (φ : E →+* k) : GraphCutAdvice I k where
  base := φ r.base
  offset := φ r.offset
  linear := φ ∘ r.linear

/-- The numerator of the linear form after clearing the standard chart denominator. -/
private noncomputable def GraphCutAdvice.numerator
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n)) :
    MvPolynomial (Param m s n) k :=
  ∑ i, C (r.linear i) * chartNumerator j i

private theorem map_chartDenominator {E : Type*} [Field E] (φ : E →+* k)
    (j : Option (Param m s n)) :
    map φ (chartDenominator (k := E) j) = chartDenominator (k := k) j := by
  cases j <;> simp [chartDenominator]

private theorem map_chartNumerator {E : Type*} [Field E] (φ : E →+* k)
    (j : Option (Param m s n)) (i : Param m s n) :
    map φ (chartNumerator (k := E) j i) = chartNumerator (k := k) j i := by
  by_cases h : j = some i <;> simp [chartNumerator, h]

private theorem totalDegree_chartDenominator_le (j : Option (Param m s n)) :
    (chartDenominator (k := k) j).totalDegree ≤ 1 := by
  cases j <;> simp [chartDenominator]

private theorem totalDegree_chartNumerator_le (j : Option (Param m s n)) (i : Param m s n) :
    (chartNumerator (k := k) j i).totalDegree ≤ 1 := by
  total_degree [chartNumerator]

section Rows

open Finset

variable [Fintype (DegreeIndex m n)]

/-- The cleared equation of a cut row with displacement `v`, deforming the chart coordinate
`i`, in time `none` and the original parameters `some l`. With `δ = chartDenominator j`,
`u l = chartNumerator j l` and the table outputs `Y`, it is
`δ * (∑ a, base ^ curveCode a * Y a - offset) + ∑ l, linear l * u l + t * (u i - v * δ)`. -/
noncomputable def GraphCutAdvice.equation
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n))
    (i : Param m s n) (v : k) : MvPolynomial (Option (Param m s n)) k :=
  chartEquation r.base r.offset v (chartDenominator j) (r.numerator j) (chartNumerator j i)

/-- Extending the coefficients of the cleared polynomial is equivalent to extending
the cut data and the displacement. -/
theorem GraphCutAdvice.map_equation {E : Type*} [Field E]
    (r : GraphCutAdvice (Param m s n) E) (φ : E →+* k)
    (j : Option (Param m s n)) (i : Param m s n) (v : E) :
    MvPolynomial.map φ (r.equation j i v) = (r.map φ).equation j i (φ v) := by
  simp [GraphCutAdvice.equation, map_chartEquation, map_chartDenominator, map_chartNumerator,
    GraphCutAdvice.numerator, GraphCutAdvice.map]

/-- The equation of a stored cut row has degree at most twice the table output
degree, including the time variable. -/
theorem GraphCutAdvice.totalDegree_equation_le (hn : 1 ≤ n)
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n))
    (i : Param m s n) (v : k) : (r.equation j i v).totalDegree ≤ 2 * n := by
  have hd := totalDegree_chartDenominator_le (k := k) j
  have hu := totalDegree_chartNumerator_le (k := k) j
  refine totalDegree_chartEquation_le hn _ _ _ _ _ _ hd ?_ (hu i)
  total_degree [GraphCutAdvice.numerator]

/-- One specialization of the parse table and one linear sum evaluate a stored cut
row over its advice field. The chart numerators are variables or one, and the
denominator is a variable or one. -/
theorem GraphCutAdvice.eval_equation (r : GraphCutAdvice (Param m s n) k)
    (j : Option (Param m s n)) (i : Param m s n) (v t : k) (x : Param m s n → k) :
    let δ := j.elim 1 x
    let u := fun l => if j = some l then 1 else x l
    eval (fun o => o.elim t x) (r.equation j i v) =
      δ * (eval₂Hom (spec x) (fun l : Fin m => r.base ^ ((n + 1) ^ (l : ℕ)))
        (table m s n n (Fin.last s)) - r.offset) +
      ∑ l, r.linear l * u l + t * (u i - v * δ) := by
  have hd : eval x (chartDenominator (k := k) j) = j.elim 1 x := by
    cases j <;> simp [chartDenominator]
  have hu (l : Param m s n) : eval x (chartNumerator (k := k) j l) =
      if j = some l then 1 else x l := by
    by_cases hl : j = some l <;> simp [chartNumerator, hl]
  rw [GraphCutAdvice.equation, eval_chartEquation]
  simp only [GraphCutAdvice.numerator, hd, hu, map_mul, map_sum, eval_C]

/-- The cut of a row on a graph chart: a weighted sum of the output coordinates minus the
offset, plus the linear form in the chart coordinates. -/
noncomputable def GraphCutAdvice.graphCut
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n)) :
    (graphChartEval k m s n j).range :=
  let R := ↥(graphChartEval k m s n j).range
  (∑ l : DegreeIndex m n,
    graphChartOutput k m s n j l * algebraMap k R r.base ^ curveCode l) -
      algebraMap k R r.offset +
      ∑ l, algebraMap k R (r.linear l) * graphChartCoord k m s n j l

/-- Compress target output differences and an arbitrary family of linear chart
hyperplanes into a single cut row, entirely over the field of the supplied data. -/
noncomputable def GraphCutAdvice.ofWeightedHyperplanes {b : ℕ}
    (c : DegreeIndex m n → k) (w : Fin b → Param m s n → k) (a : k) :
    GraphCutAdvice (Param m s n) k where
  base := a
  offset := ∑ l : DegreeIndex m n, c l * a ^ curveCode l
  linear i := ∑ l : Fin b, w l i * a ^ cutExponent (m := m) (n := n) (.inr l)

/-- The compact row represents the exact weighted cut for the supplied chart
hyperplanes after extending coefficients to the geometric field. -/
theorem GraphCutAdvice.graphCut_ofWeightedHyperplanes {E : Type*} [Field E] {b : ℕ}
    (φ : E →+* k) (j : Option (Param m s n))
    (c : DegreeIndex m n → E) (w : Fin b → Param m s n → E) (a : E) :
    (((GraphCutAdvice.ofWeightedHyperplanes c w a).map φ).graphCut j) =
      weightedCut (Sum.elim
        (fun l => graphChartOutput k m s n j l - algebraMap k _ (φ (c l)))
        (fun l => ∑ i, algebraMap k _ (φ (w l i)) * graphChartCoord k m s n j i))
        cutExponent (φ a) := by
  rw [weightedCut, Fintype.sum_sum_type, GraphCutAdvice.graphCut]
  simp only [GraphCutAdvice.map, GraphCutAdvice.ofWeightedHyperplanes, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr, map_sum, map_mul, map_pow, cutExponent]
  congr 1
  · rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    rw [sub_mul]
  · conv_rhs => simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro l _
    ring

end Rows

/-- A square system on the graph together with its common-denominator numerator
on the overlap with the original parameter chart. -/
private structure GraphCutSystem (k : Type*) [Field k] (j : Option (Param m s n)) where
  cut : Param m s n → ChartRing k j
  numerator : Param m s n → MvPolynomial (Param m s n) k
  overlap : ∀ i, aeval (overlapParameters (k := k) j) (numerator i) =
    aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
      algebraMap (ChartRing k j) (OverlapRing k j) (cut i)

private noncomputable def clearedGraphCut (j : Option (Param m s n))
    (N : MvPolynomial (Param m s n) k) (i : Param m s n) (v : k) :
    MvPolynomial (Option (Param m s n)) k :=
  rename some N + X none * rename some (chartNumerator j i - C v * chartDenominator j)

private noncomputable def graphCorrectedJacobian (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    MvPolynomial (Option (Param m s n)) k :=
  clearedDeformationJacobian (chartDenominator (k := k) j)
    (g.numerator) (chartNumerator (k := k) j)

private theorem totalDegree_graphCorrectedJacobian_le (hn : 1 ≤ n)
    (j : Option (Param m s n)) (g : GraphCutSystem k j)
    (hdegree : ∀ i, (g.numerator i).totalDegree ≤ 2 * n) :
    (graphCorrectedJacobian j g).totalDegree ≤ Fintype.card (Param m s n) * (2 * n + 1) := by
  have he := totalDegree_clearedDeformationJacobian_le (chartDenominator (k := k) j)
    (g.numerator) (chartNumerator (k := k) j) 1 (2 * n) 1 (totalDegree_chartDenominator_le j)
    hdegree (totalDegree_chartNumerator_le j)
  simpa [graphCorrectedJacobian, max_eq_left (show 2 ≤ 2 * n by omega), add_comm] using he

section ClearDenominator

open Finset

variable {σ A : Type*} [CommSemiring A] [Algebra k A]

/-- Evaluate at numerators with a shared denominator, supplying a power of the
denominator to make each monomial have the prescribed degree. -/
private noncomputable def clearDenominatorEval (F : MvPolynomial σ k) (N : ℕ) (b : A)
    (u : σ → A) : A :=
  ∑ a ∈ F.support, b ^ (N - a.degree) * aeval u (monomial a (F.coeff a))

/-- Clearing denominators commutes with maps of evaluation algebras. -/
private theorem map_clearDenominatorEval {S : Type*} [CommSemiring S] [Algebra k S]
    (φ : A →ₐ[k] S) (F : MvPolynomial σ k) (N : ℕ) (b : A) (u : σ → A) :
    φ (clearDenominatorEval F N b u) = clearDenominatorEval F N (φ b) (φ ∘ u) := by
  simp [clearDenominatorEval, map_sum, comp_aeval_apply, Function.comp_def]

/-- If the supplied numerators are the denominator times the coordinates, the
cleared value is the original evaluation times the corresponding power. -/
private theorem clearDenominatorEval_mul (F : MvPolynomial σ k) (N : ℕ) (hN : F.totalDegree ≤ N)
    (b : A) (x : σ → A) :
    clearDenominatorEval F N b (fun i => b * x i) = b ^ N * aeval x F := by
  rw [clearDenominatorEval]
  conv_rhs => rw [F.as_sum, map_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [aeval_mul_left_monomial, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel ((Finset.le_sup ha : a.degree ≤ F.totalDegree).trans hN)]

end ClearDenominator

/-- A graph-ring polynomial cutting out the boundary and the critical points of
the generic fiber. It uses the unshifted weighted cuts and does not depend on
the displacement. -/
private noncomputable def systemExceptionalPolynomial (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    Polynomial (graphChartEval k m s n j).range :=
  let W := graphCorrectedJacobian j g
  let B := Polynomial.C (graphChartBoundary (k := k) j)
  B * clearDenominatorEval W W.totalDegree B (fun o => o.elim (B * Polynomial.X)
    (Polynomial.C ∘ parameterRatio (k := k) j))

private noncomputable def polynomialOverlap (j : Option (Param m s n)) :
    Polynomial (ChartRing k j) →ₐ[k] Polynomial (OverlapRing k j) :=
  Polynomial.mapAlgHom (IsScalarTower.toAlgHom k (ChartRing k j) (OverlapRing k j))

private theorem polynomialOverlap_C (j : Option (Param m s n)) (r : ChartRing k j) :
    polynomialOverlap j (Polynomial.C r) = Polynomial.C (algebraMap (ChartRing k j) _ r) := by
  change Polynomial.map (algebraMap (ChartRing k j) (OverlapRing k j)) (Polynomial.C r) = _
  exact Polynomial.map_C _

private theorem overlap_ratio_mul_boundary (j : Option (Param m s n)) (i : Param m s n) :
    algebraMap (ChartRing k j) (OverlapRing k j) (parameterRatio j i) =
      algebraMap (ChartRing k j) (OverlapRing k j) (graphChartBoundary (k := k) j) *
        overlapParameters j i := by
  rw [overlapParameters, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

private theorem polynomialOverlap_systemExceptionalPolynomial (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    let W := graphCorrectedJacobian j g
    let B := Polynomial.C (algebraMap (ChartRing k j) (OverlapRing k j) (graphChartBoundary j))
    polynomialOverlap j (systemExceptionalPolynomial j g) = B ^ (W.totalDegree + 1) *
      aeval (fun o => o.elim Polynomial.X (Polynomial.C ∘ overlapParameters (k := k) j)) W := by
  dsimp only
  let π := polynomialOverlap (k := k) j
  let W := graphCorrectedJacobian j g
  let B : Polynomial (ChartRing k j) := Polynomial.C (graphChartBoundary (k := k) j)
  let u (o : Option (Param m s n)) : Polynomial (ChartRing k j) :=
    o.elim (B * Polynomial.X) (Polynomial.C ∘ parameterRatio (k := k) j)
  let x (o : Option (Param m s n)) : Polynomial (OverlapRing k j) :=
    o.elim Polynomial.X (Polynomial.C ∘ overlapParameters (k := k) j)
  have hB := polynomialOverlap_C j (graphChartBoundary (k := k) j)
  have harg : (fun o => π (u o)) = fun o => π B * x o := by
    funext i
    cases i with
    | none =>
      have hX : π Polynomial.X = Polynomial.X := Polynomial.map_X _
      simp only [Option.elim_none, map_mul, hX, x, u]
    | some i =>
      simp only [Option.elim_some, Function.comp_apply, x, u, π, B, polynomialOverlap_C]
      rw [overlap_ratio_mul_boundary, map_mul]
  rw [← hB]
  change π (B * clearDenominatorEval W W.totalDegree B u) =
    (π B) ^ (W.totalDegree + 1) * aeval x W
  rw [map_mul]
  have hm := map_clearDenominatorEval (A := Polynomial (ChartRing k j))
    (S := Polynomial (OverlapRing k j)) π W W.totalDegree B u
  rw [hm]
  change π B * clearDenominatorEval W W.totalDegree (π B) (fun o => π (u o)) = _
  rw [harg, clearDenominatorEval_mul _ _ le_rfl, ← mul_assoc, ← pow_succ']

private noncomputable def graphOverlapEvaluation {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n)) (φ : OverlapRing k j →ₐ[k] L) (t : L) :
    Polynomial (ChartRing k j) →ₐ[k] L :=
  (Polynomial.aevalTower φ t).comp (polynomialOverlap j)

private theorem graphOverlapEvaluation_C {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n)) (φ : OverlapRing k j →ₐ[k] L) (t : L) (r : ChartRing k j) :
    graphOverlapEvaluation j φ t (Polynomial.C r) =
      φ (algebraMap (ChartRing k j) (OverlapRing k j) r) := by
  change Polynomial.aevalTower φ t (polynomialOverlap j (Polynomial.C r)) = _
  rw [polynomialOverlap_C, Polynomial.aevalTower_C]

private theorem graphOverlapEvaluation_X {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n)) (φ : OverlapRing k j →ₐ[k] L) (t : L) :
    graphOverlapEvaluation j φ t Polynomial.X = t := by
  change Polynomial.aevalTower φ t (Polynomial.map (algebraMap (ChartRing k j) (OverlapRing k j))
    Polynomial.X) = t
  rw [Polynomial.map_X, Polynomial.aevalTower_X]

private theorem graphOverlapEvaluation_exceptional {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n)) (g : GraphCutSystem k j) (φ : OverlapRing k j →ₐ[k] L) (t : L) :
    let W := graphCorrectedJacobian j g
    let B := graphOverlapEvaluation j φ t (Polynomial.C (graphChartBoundary j))
    graphOverlapEvaluation j φ t (systemExceptionalPolynomial j g) =
      B ^ (W.totalDegree + 1) * aeval (fun o => o.elim t (φ ∘ overlapParameters j)) W := by
  let ψ := Polynomial.aevalTower φ t
  have hr (o : Option (Param m s n)) :
      ψ (o.elim Polynomial.X (Polynomial.C ∘ overlapParameters (k := k) j)) =
        o.elim t (φ ∘ overlapParameters j) := by
    cases o <;> simp [ψ]
  have he := congrArg ψ (polynomialOverlap_systemExceptionalPolynomial j g)
  simp only [map_mul, map_pow, comp_aeval_apply, hr] at he
  simpa only [ψ, Polynomial.aevalTower_C, graphOverlapEvaluation, AlgHom.comp_apply,
    polynomialOverlap_C] using he

private noncomputable def graphRationalDenominator (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    MvPolynomial (Option (Param m s n)) k :=
  rename some (chartDenominator (k := k) j) ^ ((graphCorrectedJacobian j g).totalDegree + 1)

private noncomputable def graphRationalNumerator (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    Option (Option (Param m s n)) → MvPolynomial (Option (Param m s n)) k
  | none => graphCorrectedJacobian j g
  | some none => X none * graphRationalDenominator j g
  | some (some i) =>
    (rename some (g.numerator i) +
      X none * rename some (chartNumerator (k := k) j i)) *
        rename some (chartDenominator (k := k) j) ^ (graphCorrectedJacobian j g).totalDegree

/-- A total degree budget for the graph's common denominator and the numerators
of time, the unshifted functions and the exceptional function. -/
@[expose] def graphRationalDegreeBudget (m s n : ℕ) : ℕ :=
  Fintype.card (Param m s n) * (2 * n + 1) + 2 * n + 2

/-- A sufficient size for the finite field of displacements. It bounds the degree of a
rational relation in time and the original parameters. -/
@[expose] def graphDisplacementFieldBudget (m s n : ℕ) : ℕ :=
  let h := Fintype.card (Param m s n)
  rationalRelationDegreeBound (h + 1) (h + 2) (graphRationalDegreeBudget m s n) + 1

private theorem graphRational_degrees_le (hn : 1 ≤ n) (j : Option (Param m s n))
    (g : GraphCutSystem k j)
    (hdegree : ∀ i, (g.numerator i).totalDegree ≤ 2 * n) :
    (graphRationalDenominator j g).totalDegree ≤ graphRationalDegreeBudget m s n ∧
    ∀ o, (graphRationalNumerator j g o).totalDegree ≤ graphRationalDegreeBudget m s n := by
  let W := graphCorrectedJacobian j g
  let δ : MvPolynomial (Option (Param m s n)) k := rename some (chartDenominator (k := k) j)
  have hδ : δ.totalDegree ≤ 1 :=
    (totalDegree_rename_le ..).trans (totalDegree_chartDenominator_le j)
  have hu (i : Param m s n) : (rename some (chartNumerator (k := k) j i)).totalDegree ≤ 1 :=
    (totalDegree_rename_le ..).trans (totalDegree_chartNumerator_le j i)
  have hW : W.totalDegree ≤ Fintype.card (Param m s n) * (2 * n + 1) :=
    totalDegree_graphCorrectedJacobian_le hn j g hdegree
  have hp (r : ℕ) : (δ ^ r).totalDegree ≤ r := by
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hδ).trans_eq (mul_one _))
  have hX : (X none : MvPolynomial (Option (Param m s n)) k).totalDegree ≤ 1 := by simp
  have hdenom : (graphRationalDenominator j g).totalDegree ≤ W.totalDegree + 1 :=
    hp _
  refine ⟨hdenom.trans (by unfold graphRationalDegreeBudget; omega), ?_⟩
  rintro (_ | (_ | i))
  · exact hW.trans (by unfold graphRationalDegreeBudget; omega)
  · change (X none * graphRationalDenominator j g).totalDegree ≤ _
    exact ((totalDegree_mul _ _).trans (Nat.add_le_add hX hdenom)).trans
      (by unfold graphRationalDegreeBudget; omega)
  · change ((rename some (g.numerator i) +
      X none * rename some (chartNumerator (k := k) j i)) * δ ^ W.totalDegree).totalDegree ≤ _
    have hN := (totalDegree_rename_le some (g.numerator i)).trans
      (hdegree i)
    have ht := (totalDegree_mul _ _).trans (Nat.add_le_add hX (hu i))
    have hlin := (totalDegree_add _ _).trans (max_le hN (ht.trans (by omega : 1 + 1 ≤ 2 * n)))
    exact ((totalDegree_mul _ _).trans (Nat.add_le_add hlin (hp _))).trans
      (by unfold graphRationalDegreeBudget; omega)

private theorem graphRational_values {L : Type*} [Field L] [Algebra k L]
    (j : Option (Param m s n)) (g : GraphCutSystem k j) (φ : OverlapRing k j →ₐ[k] L) (t : L) :
    let e := aeval (fun o : Option (Param m s n) => o.elim t (φ ∘ overlapParameters j))
    let ρ := graphOverlapEvaluation j φ t
    let D := g.cut
    let f (i : Param m s n) := Polynomial.C (D i) +
      Polynomial.X * Polynomial.C (graphChartCoord k m s n j i)
    let Q := graphRationalDenominator j g
    e Q ≠ 0 ∧ ∀ o : Option (Option (Param m s n)),
      ρ (o.elim (systemExceptionalPolynomial j g) (fun v => v.elim Polynomial.X f)) =
        e (graphRationalNumerator j g o) / e Q := by
  intro e ρ D f Q
  let W := graphCorrectedJacobian j g
  let δ := chartDenominator (k := k) j
  let δ' : MvPolynomial (Option (Param m s n)) k := rename some δ
  let B := Polynomial.C (graphChartBoundary (k := k) j)
  let d := e δ'
  let z := overlapParameters (k := k) j
  have hr (q : MvPolynomial (Param m s n) k) : e (rename some q) = φ (aeval z q) := by
    rw [comp_aeval_apply (f := z) φ]
    simp [e, aeval_rename, Function.comp_def, z]
  have hB : d * ρ B = 1 := by
    change e (rename some δ) * ρ (Polynomial.C _) = 1
    rw [hr, graphOverlapEvaluation_C j φ]
    exact ((map_mul φ ..).symm.trans
      (congrArg φ (overlap_denominator (k := k) j))).trans (map_one φ)
  have hd : d ≠ 0 := fun hz => zero_ne_one (by simpa only [hz, zero_mul] using hB)
  have heQ : e Q = d ^ (W.totalDegree + 1) := by
    change e (δ' ^ (W.totalDegree + 1)) = _
    rw [map_pow]
  have hQ : e Q ≠ 0 := heQ ▸ pow_ne_zero _ hd
  have hfc (i : Param m s n) : e (rename some (g.numerator i)) =
      d * ρ (Polynomial.C (D i)) := by
    rw [hr]
    change φ (aeval z (g.numerator i)) = e (rename some δ) * _
    rw [hr, graphOverlapEvaluation_C j φ, ← map_mul]
    exact congrArg φ (g.overlap i)
  have huc (i : Param m s n) : e (rename some (chartNumerator (k := k) j i)) =
      d * ρ (Polynomial.C (graphChartCoord k m s n j i)) := by
    rw [hr]
    change φ (aeval z (chartNumerator (k := k) j i)) = e (rename some δ) * _
    rw [hr, graphOverlapEvaluation_C j φ, ← map_mul]
    exact congrArg φ (overlap_coord_scaled j i)
  have hx : e (X none) = t := aeval_X _ _
  refine ⟨hQ, ?_⟩
  rintro (_ | (_ | i))
  · apply (eq_div_iff hQ).mpr
    change ρ (systemExceptionalPolynomial j g) * e Q = e W
    rw [graphOverlapEvaluation_exceptional, heQ]
    have hunit : (ρ B * d) ^ (W.totalDegree + 1) = 1 := by
      rw [mul_comm, hB, one_pow]
    rw [mul_pow] at hunit
    calc ρ B ^ (W.totalDegree + 1) * e W * d ^ (W.totalDegree + 1) =
        (ρ B ^ (W.totalDegree + 1) * d ^ (W.totalDegree + 1)) * e W := by ring
      _ = e W := by rw [hunit, one_mul]
  · change ρ Polynomial.X = e (X none * Q) / e Q
    rw [map_mul, hx, mul_div_cancel_right₀ _ hQ, graphOverlapEvaluation_X]
  · apply (eq_div_iff hQ).mpr
    change ρ (f i) * e Q =
      e ((rename some (g.numerator i) +
        X none * rename some (chartNumerator (k := k) j i)) * δ' ^ W.totalDegree)
    have ht : ρ Polynomial.X = t := graphOverlapEvaluation_X j φ t
    simp only [map_add, map_mul, map_pow, hfc, huc, hx, heQ, f, ht, pow_succ]
    change _ = _ * d ^ W.totalDegree
    ring

private theorem graphOverlapEvaluation_eq_ambient {L : Type*} [CommSemiring L] [Algebra k L]
    (j : Option (Param m s n))
    (η : Polynomial (FractionRing (MvPolynomial (Param m s n) k)) →ₐ[k] L) :
    graphOverlapEvaluation j
      ((η.comp Polynomial.CAlgHom).comp (overlapToAmbient (k := k) j)) (η Polynomial.X) =
      η.comp (Polynomial.mapAlgHom (graphChartEval k m s n j).range.val) := by
  apply Polynomial.algHom_ext'
  · ext r
    simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, graphOverlapEvaluation_C,
      overlapToAmbient_algebraMap]
    change η (Polynomial.C r.val) =
      η (Polynomial.map (graphChartEval k m s n j).range.val.toRingHom (Polynomial.C r))
    rw [Polynomial.map_C]
    rfl
  · rw [graphOverlapEvaluation_X]
    change η Polynomial.X =
      η (Polynomial.map (graphChartEval k m s n j).range.val.toRingHom Polynomial.X)
    rw [Polynomial.map_X]

private theorem exists_graphExceptional_relation (hn : 1 ≤ n) (j : Option (Param m s n))
    (g : GraphCutSystem k j)
    (hdegree : ∀ i, (g.numerator i).totalDegree ≤ 2 * n)
    (hb : systemExceptionalPolynomial j g ≠ 0) :
    let D := g.cut
    let f (i : Param m s n) := Polynomial.C (D i) +
      Polynomial.X * Polynomial.C (graphChartCoord k m s n j i)
    ∃ q : MvPolynomial (Option (Param m s n)) k, q ≠ 0 ∧
      q.totalDegree + 1 ≤ graphDisplacementFieldBudget m s n ∧
      aeval (fun i => i.elim Polynomial.X f) q ∈ Ideal.span {systemExceptionalPolynomial j g} := by
  intro D f
  let I := Param m s n
  let R := ChartRing k j
  let F := FractionRing (MvPolynomial I k)
  let K := FractionRing (Polynomial F)
  let η := IsScalarTower.toAlgHom k (Polynomial F) K
  let φ : OverlapRing k j →ₐ[k] K :=
    (η.comp Polynomial.CAlgHom).comp (overlapToAmbient (k := k) j)
  let t := η Polynomial.X
  let ρ := graphOverlapEvaluation j φ t
  let e : MvPolynomial (Option I) k →ₐ[k] K :=
    aeval (fun o : Option I => o.elim t (φ ∘ overlapParameters (k := k) j))
  have hρ : Function.Injective ρ := by
    have hr : ρ = η.comp (Polynomial.mapAlgHom (graphChartEval k m s n j).range.val) :=
      graphOverlapEvaluation_eq_ambient j η
    rw [hr]
    exact (IsFractionRing.injective (Polynomial F) K).comp
      (Polynomial.map_injective _ Subtype.val_injective)
  obtain ⟨hQ, hvalues⟩ := graphRational_values j g φ t
  obtain ⟨hqd, hpd⟩ := graphRational_degrees_le hn j g hdegree
  obtain ⟨q, hq, hd, ha⟩ := exists_bounded_relation_mod_span_singleton
    (R := Polynomial R) e ρ hρ (fun i : Option I => i.elim Polynomial.X f) hb
    (graphRationalNumerator j g) (graphRationalDenominator j g)
    (graphRationalDegreeBudget m s n) hQ le_rfl hpd hqd hvalues
  refine ⟨q, hq, ?_, ha⟩
  simpa only [graphDisplacementFieldBudget, graphRationalDegreeBudget, Fintype.card_option,
    I, Nat.add_assoc] using Nat.add_le_add_right hd 1

/-- The chosen exceptional polynomial is nonzero, even in positive
characteristic. The highest time coefficient comes from the chart transition. -/
private theorem systemExceptionalPolynomial_ne_zero (j : Option (Param m s n))
    (g : GraphCutSystem k j) :
    systemExceptionalPolynomial j g ≠ 0 := by
  classical
  let R := ChartRing k j
  let S := OverlapRing k j
  let : CommRing S := inferInstance
  let b := graphChartBoundary (k := k) j
  let z := overlapParameters (k := k) j
  let δ := chartDenominator (k := k) j
  let u := chartNumerator (k := k) j
  let N := g.numerator
  let A := quotientJacobianNumerator z δ N
  let B := quotientJacobianNumerator z δ u
  let J := ((Polynomial.X : Polynomial S) • B.map Polynomial.C + A.map Polynomial.C).det
  have hB : B.det ≠ 0 := by
    have habs : aeval (overlapToAmbient (k := k) j ∘ z) δ ≠ 0 := by
      intro h
      have hz : aeval z δ * algebraMap R S b = 1 := overlap_denominator (k := k) j
      have he : aeval (overlapToAmbient (k := k) j ∘ z) δ *
          overlapToAmbient (k := k) j (algebraMap R S b) = 1 := by
        simpa only [map_mul, comp_aeval_apply, map_one, Function.comp_def] using
          congrArg (overlapToAmbient (k := k) j) hz
      rw [h, zero_mul] at he
      exact zero_ne_one he
    have h := det_quotientJacobianNumerator_chart_ne_zero (overlapToAmbient (k := k) j ∘ z) j habs
    change (quotientJacobianNumerator (overlapToAmbient (k := k) j ∘ z) δ u).det ≠ 0 at h
    rw [← quotientJacobianNumerator_map (overlapToAmbient (k := k) j) z δ u] at h
    change ((overlapToAmbient (k := k) j).mapMatrix B).det ≠ 0 at h
    rw [← (overlapToAmbient (k := k) j).map_det B] at h
    exact fun hz => h (by rw [hz, map_zero])
  have hJ : J ≠ 0 := by
    have he : J.coeff (Fintype.card (Param m s n)) = B.det :=
      Polynomial.coeff_det_X_add_C_card B A
    exact fun h0 => hB (by rw [← he, h0]; rfl)
  have hEval : aeval (fun o : Option (Param m s n) =>
      o.elim Polynomial.X (Polynomial.C ∘ z)) (graphCorrectedJacobian j g) = J := by
    rw [graphCorrectedJacobian, aeval_clearedDeformationJacobian]
    change ((Polynomial.X : Polynomial S) • quotientJacobianNumerator
      (Polynomial.CAlgHom (R := k) (A := S) ∘ z) δ u +
        quotientJacobianNumerator (Polynomial.CAlgHom (R := k) (A := S) ∘ z) δ N).det = J
    rw [← quotientJacobianNumerator_map (Polynomial.CAlgHom (R := k) (A := S)) z δ u,
      ← quotientJacobianNumerator_map (Polynomial.CAlgHom (R := k) (A := S)) z δ N]
    rfl
  intro hz
  have hm := polynomialOverlap_systemExceptionalPolynomial j g
  rw [hz, map_zero] at hm
  change 0 = Polynomial.C (algebraMap R S b) ^ ((graphCorrectedJacobian j g).totalDegree + 1) *
    aeval (fun o : Option (Param m s n) =>
      o.elim Polynomial.X (Polynomial.C ∘ z)) (graphCorrectedJacobian j g) at hm
  rw [hEval] at hm
  have hb : IsUnit (Polynomial.C (algebraMap R S b)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := S) b).map Polynomial.C
  exact hJ ((hb.pow _).mul_right_eq_zero.mp hm.symm)

/-- The displacement `v` makes the cleared equations `G` nonsingular on the displaced cuts
`D`: every point `ρ` of the deformed cuts `D i + t (z i - v i)` at which time `t` is
transcendental has original parameters `x` with the same table outputs as the output
coordinates of `ρ`, at which the equations `G` vanish and their Jacobian in the parameters is
invertible. -/
abbrev HasNonsingularGraphDisplacement (j : Option (Param m s n))
    (D : Param m s n → (graphChartEval k m s n j).range)
    (G : Param m s n → MvPolynomial (Option (Param m s n)) k) (v : Param m s n → k) : Prop :=
    ∀ (L : Type v) [Field L] [Algebra k L]
      (ρ : Polynomial (graphChartEval k m s n j).range →ₐ[k] L),
      let t := ρ Polynomial.X
      Transcendental k t →
      (∀ i, ρ (Polynomial.C (D i) +
        Polynomial.X * Polynomial.C (graphChartCoord k m s n j i - algebraMap k _ (v i))) = 0) →
      ∃ x : Param m s n → L,
        (∀ i, aeval (fun o => o.elim t x) (G i) = 0) ∧
        (Matrix.of fun i l => aeval (fun o => o.elim t x)
          (pderiv (some l) (G i))).det ≠ 0 ∧
        ∀ i, aeval x (MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)) =
          ρ (Polynomial.C (graphChartOutput k m s n j i))

private abbrev AvoidsGraphExceptional (j : Option (Param m s n))
    (g : GraphCutSystem k j) (v : Param m s n → k) : Prop :=
  ∀ p : Ideal (Polynomial (graphChartEval k m s n j).range),
    p.IsPrime → Transcendental k (Ideal.Quotient.mk p
      (Polynomial.X : Polynomial (graphChartEval k m s n j).range)) →
    (∀ i, Polynomial.C (g.cut i) +
      Polynomial.X * Polynomial.C (graphChartCoord k m s n j i - algebraMap k _ (v i)) ∈ p) →
    systemExceptionalPolynomial j g ∉ p

private theorem nonsingular_of_avoids_graphExceptional (j : Option (Param m s n))
    (g : GraphCutSystem k j) (v : Param m s n → k)
    (hv : AvoidsGraphExceptional j g v) : HasNonsingularGraphDisplacement.{u, v} j g.cut
      (fun i => clearedGraphCut j (g.numerator i) i (v i)) v := by
  intro L _ _ ρ t ht hg
  let R := ChartRing k j
  let S := OverlapRing k j
  let b := graphChartBoundary (k := k) j
  let z := overlapParameters (k := k) j
  let δ := chartDenominator (k := k) j
  let u := chartNumerator (k := k) j
  let N := g.numerator
  let p := RingHom.ker ρ.toRingHom
  have hpker (q : Polynomial R) (hq : q ∈ p) : ρ q = 0 :=
    (RingHom.mem_ker (f := ρ.toRingHom)).mp hq
  let π := Ideal.Quotient.liftₐ (R₁ := k) (A := Polynomial R) (B := L) p ρ hpker
  have ht' : Transcendental k (Ideal.Quotient.mk p (Polynomial.X : Polynomial R)) :=
    fun h => ht (h.algHom π)
  have hgood : ρ (systemExceptionalPolynomial j g) ≠ 0 :=
    hv p (RingHom.ker_isPrime _) ht' hg
  have hboundary : ρ (Polynomial.C b) ≠ 0 := by
    unfold systemExceptionalPolynomial at hgood
    rw [map_mul, mul_ne_zero_iff] at hgood
    exact hgood.1
  let ρC : R →ₐ[k] L := ρ.comp Polynomial.CAlgHom
  have hunit : IsUnit (ρC b) := isUnit_iff_ne_zero.mpr hboundary
  let φ : S →ₐ[k] L := IsLocalization.Away.liftAlgHom b (f := ρC) hunit
  have hφ (r : R) : φ (algebraMap R S r) = ρ (Polynomial.C r) :=
    IsLocalization.Away.lift_eq (S := S) b hunit r
  have hρ : graphOverlapEvaluation j φ t = ρ := by
    apply Polynomial.algHom_ext'
    · ext r
      exact (graphOverlapEvaluation_C j φ t r).trans (hφ r)
    · exact graphOverlapEvaluation_X j φ t
  have hcrit : aeval (fun o => o.elim t (φ ∘ z)) (graphCorrectedJacobian j g) ≠ 0 := by
    rw [← hρ, graphOverlapEvaluation_exceptional] at hgood
    exact (mul_ne_zero_iff.mp hgood).2
  let x := φ ∘ z
  have hEval (q : MvPolynomial (Param m s n) k) : φ (aeval z q) = aeval x q :=
    comp_aeval_apply (f := z) φ q
  have hN (i : Param m s n) : aeval x (N i) = aeval x δ * ρ (Polynomial.C (g.cut i)) := by
    rw [← hEval, ← hEval, ← hφ, ← map_mul]
    exact congrArg φ (g.overlap i)
  have hu (i : Param m s n) : aeval x (u i) =
      aeval x δ * ρ (Polynomial.C (graphChartCoord k m s n j i)) := by
    rw [← hEval, ← hEval, ← hφ, ← map_mul]
    exact congrArg φ (overlap_coord_scaled j i)
  have hh (i : Param m s n) :
      aeval x (N i) + t * (aeval x (u i) - algebraMap k L (v i) * aeval x δ) = 0 := by
    have hi := hg i
    simp only [map_add, map_mul, map_sub, ← Polynomial.algebraMap_apply, AlgHom.commutes] at hi
    rw [hN, hu]
    linear_combination (aeval x δ) * hi
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    simpa [clearedGraphCut, N, δ, u, aeval_rename, Function.comp_def] using hh i
  · rw [graphCorrectedJacobian, aeval_clearedDeformationJacobian,
      quotientJacobianNumerator_deformation_at_zero x t δ N u v hh, Matrix.det_smul] at hcrit
    exact (mul_ne_zero_iff.mp hcrit).2
  · intro i
    rw [← hEval, ← hφ]
    exact congrArg φ (overlap_graphOutput j i)

/-- An advice field larger than the explicit rational-relation budget supplies a
displacement avoiding the boundary and critical locus of the graph. -/
private theorem exists_graph_system_displacement_nonsingular_of_card
    {E : Type*} [Field E] (φ : E →+* k) (hn : 1 ≤ n)
    (j : Option (Param m s n)) (g : GraphCutSystem k j)
    (hdegree : ∀ i, (g.numerator i).totalDegree ≤ 2 * n)
    (hcard : graphDisplacementFieldBudget m s n ≤ Nat.card E) :
    ∃ v : Param m s n → E, HasNonsingularGraphDisplacement.{u, v} j g.cut
      (fun i => clearedGraphCut j (g.numerator i) i (φ (v i))) (φ ∘ v) := by
  obtain ⟨q, hq, hdeg, hrel⟩ := exists_graphExceptional_relation hn j g hdegree
    (systemExceptionalPolynomial_ne_zero j g)
  let R := ChartRing k j
  let D := g.cut
  let f (i : Param m s n) := Polynomial.C (D i) +
    Polynomial.X * Polynomial.C (graphChartCoord k m s n j i)
  obtain ⟨v, hv⟩ := exists_displacement_avoiding_of_card (R := Polynomial R)
    ⟨φ, φ.injective⟩ Polynomial.X f q hq (Nat.lt_of_succ_le (hdeg.trans hcard))
      (le_radical hrel)
  refine ⟨v, nonsingular_of_avoids_graphExceptional j g (φ ∘ v) fun p hp ht hg => ?_⟩
  apply hv p hp ht
  intro i
  have he : f i - Polynomial.X * algebraMap k (Polynomial R) (φ (v i)) =
      Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (φ (v i))) := by
    dsimp only [f]
    rw [Polynomial.algebraMap_apply, map_sub]
    ring
  exact he.symm ▸ hg i

section Rows

open Finset

variable [Fintype (DegreeIndex m n)]

private noncomputable def adviceUnshiftedNumerator
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n)) :
    MvPolynomial (Param m s n) k :=
  chartDenominator j * (weightedCoordinates r.base - C r.offset) + r.numerator j

private theorem overlap_graphCutAdvice (r : GraphCutAdvice (Param m s n) k)
    (j : Option (Param m s n)) :
    aeval (overlapParameters (k := k) j) (adviceUnshiftedNumerator r j) =
      aeval (overlapParameters (k := k) j) (chartDenominator (k := k) j) *
        algebraMap (ChartRing k j) (OverlapRing k j) (r.graphCut j) := by
  let R := ChartRing k j
  let S := OverlapRing k j
  let : CommRing R := inferInstance
  let : CommRing S := inferInstance
  let e : MvPolynomial (Param m s n) k →ₐ[k] S := aeval (overlapParameters (k := k) j)
  let ι := IsScalarTower.toAlgHom k R S
  let δ := e (chartDenominator (k := k) j)
  have eC (c : k) : e (C c) = algebraMap k S c := e.commutes c
  have hout (l : DegreeIndex m n) :
      e (MvPolynomial.map (Int.castRingHom k) (coord m s n l.val)) =
        ι (graphChartOutput k m s n j l) := overlap_graphOutput j l
  have hcoord (l : Param m s n) :
      e (chartNumerator (k := k) j l) = δ * ι (graphChartCoord k m s n j l) :=
    overlap_coord_scaled j l
  change e (adviceUnshiftedNumerator r j) = δ * ι (r.graphCut j)
  simp only [adviceUnshiftedNumerator, GraphCutAdvice.numerator, GraphCutAdvice.graphCut,
    weightedCoordinates, map_add, map_sub, map_mul, map_sum, map_pow, eC, hout, hcoord]
  change δ * _ + ∑ l, _ * (δ * _) = δ * _
  rw [mul_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [mul_left_comm]
  exact congrArg (fun c => δ * (c * ι (graphChartCoord k m s n j l))) (ι.commutes _).symm

private theorem totalDegree_adviceUnshiftedNumerator_le (hn : 1 ≤ n)
    (r : GraphCutAdvice (Param m s n) k) (j : Option (Param m s n)) (i : Param m s n) :
    (adviceUnshiftedNumerator r j).totalDegree ≤ 2 * n := by
  let y (o : Option (Param m s n)) : MvPolynomial (Param m s n) k := o.elim 0 X
  have hy (o : Option (Param m s n)) : (y o).totalDegree ≤ 1 := by
    cases o <;> simp [y]
  have he : aeval y (r.equation j i 0) = adviceUnshiftedNumerator r j := by
    simp [GraphCutAdvice.equation, chartEquation, adviceUnshiftedNumerator, aeval_rename,
      Function.comp_def, y, aeval_X_left_apply]
  rw [← he]
  exact (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hy _).trans
    (r.totalDegree_equation_le hn j i 0)

private noncomputable def graphAdviceCutSystem (j : Option (Param m s n))
    (r : Param m s n → GraphCutAdvice (Param m s n) k) : GraphCutSystem k j where
  cut i := (r i).graphCut j
  numerator i := adviceUnshiftedNumerator (r i) j
  overlap i := overlap_graphCutAdvice (r i) j

/-- If the advice field `E` has at least `graphDisplacementFieldBudget m s n` elements (so it
is finite), then for any cut rows over `E` some displacement with values in `E` makes their
cleared equations nonsingular on the displaced cuts. This is the choice of displacement in a
step of the proof of [OpenAI2026HamiltonianPermanent, Proposition 17.2]. -/
theorem exists_graph_advice_displacement_nonsingular_of_card
    {E : Type*} [Field E] (φ : E →+* k) (hn : 1 ≤ n)
    (j : Option (Param m s n)) (r : Param m s n → GraphCutAdvice (Param m s n) E)
    (hcard : graphDisplacementFieldBudget m s n ≤ Nat.card E) :
    ∃ v : Param m s n → E, HasNonsingularGraphDisplacement.{u, v} j
      (fun i => ((r i).map φ).graphCut j)
      (fun i => ((r i).map φ).equation j i (φ (v i))) (φ ∘ v) :=
  exists_graph_system_displacement_nonsingular_of_card φ hn j
    (graphAdviceCutSystem j (fun i => (r i).map φ))
    (fun i => totalDegree_adviceUnshiftedNumerator_le hn ((r i).map φ) j i) hcard

end Rows

end Cslib.Circuits.Arithmetic.ParseTable
