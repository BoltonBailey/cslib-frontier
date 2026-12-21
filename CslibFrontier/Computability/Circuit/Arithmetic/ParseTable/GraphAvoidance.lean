/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphCutCurve
import CslibFrontier.Foundations.RingTheory.AffinePointHeight
import CslibFrontier.Foundations.RingTheory.MvPolynomial.HypersurfaceImage
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Generic avoidance on a compactified parse-table graph

On a standard chart of the compactified parse-table graph, the original finite-parameter
chart is the complement of one boundary coordinate. Deform a square system of chart
equations linearly in a time variable. One constant displacement then keeps a prescribed
nonzero hypersurface, such as this boundary, away from every prime of the deformed
system on which time is transcendental. The weighted cuts of the point forms at a rational
chart point vanish at that point, so they deform into such time-dominant curves through the
point, and the generic point of the curve can be kept off the boundary even when the point
itself is at infinity.

## Main definitions

* `graphChartBoundary`: the finite-chart homogenizing coordinate divided by the chart pivot;
  its zero locus is the boundary of the finite-parameter chart.

## Main results

* `graphChartBoundary_ne_zero`: the boundary coordinate is nonzero on every chart.
* `exists_graph_displacement_avoiding`: over an infinite field, one constant displacement
  avoids a prescribed nonzero hypersurface on every time-dominant prime of the deformed cuts.
* `graphPointForms_weightedCut_eq_zero`: every weighted cut of the point forms at a rational
  chart point vanishes at that point.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Ideal
open Cslib.ForMathlib.MvPolynomial (exists_displacement_avoiding)

variable {k : Type*} [Field k] {m s n : ℕ}

/-- The ratio of the finite-chart homogenizing coordinate to the chosen pivot.
Its zero locus is the boundary of the original finite-parameter chart. -/
@[expose] noncomputable def graphChartBoundary (j : Option (Param m s n)) :
    (graphChartEval k m s n j).range :=
  (graphChartEval k m s n j).rangeRestrict (MvPolynomial.X (.inl none))

/-- The boundary coordinate of a standard graph chart is nonzero. -/
theorem graphChartBoundary_ne_zero (j : Option (Param m s n)) :
    graphChartBoundary (k := k) j ≠ 0 := by
  intro h
  have hh := congrArg Subtype.val h
  change graphChartEval k m s n j (MvPolynomial.X (.inl none)) = 0 at hh
  cases j <;> simp [graphChartEval] at hh

/-- Over an infinite constant field, some displacement avoids a prescribed nonzero
hypersurface on every time-dominant prime of the deformed graph cuts. -/
theorem exists_graph_displacement_avoiding [Infinite k]
    (j : Option (Param m s n)) (D : Param m s n → (graphChartEval k m s n j).range)
    {b : Polynomial (graphChartEval k m s n j).range} (hb : b ≠ 0) :
    let R := ↥(graphChartEval k m s n j).range
    ∃ v : Param m s n → k, ∀ p : Ideal (Polynomial R), p.IsPrime →
      Transcendental k (Ideal.Quotient.mk p (Polynomial.X : Polynomial R)) →
      (∀ i, Polynomial.C (D i) + Polynomial.X *
        Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i)) ∈ p) → b ∉ p := by
  intro R
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hR : Ring.KrullDimLE (Fintype.card (Param m s n)) R :=
    Cslib.ForMathlib.Algebra.krullDimLE_of_trdeg_le (trdeg_graphChart_eq k m s n j).le
  have hdim : ringKrullDim (Polynomial R) ≤ Fintype.card (Option (Param m s n)) := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, Fintype.card_option,
      Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Ring.krullDimLE_iff.mp hR) _
  obtain ⟨v, hv⟩ := exists_displacement_avoiding (k := k) hdim Polynomial.X
    (fun i => Polynomial.C (D i) + Polynomial.X * Polynomial.C (graphChartCoord k m s n j i)) hb
  refine ⟨v, fun p hp ht hg => hv p hp ht fun i => ?_⟩
  have he : Polynomial.C (D i) + Polynomial.X *
      Polynomial.C (graphChartCoord k m s n j i - algebraMap k R (v i)) =
      Polynomial.C (D i) + Polynomial.X * Polynomial.C (graphChartCoord k m s n j i) -
        Polynomial.X * algebraMap k (Polynomial R) (v i) := by
    rw [Polynomial.algebraMap_apply, map_sub]
    ring
  exact he ▸ hg i

/-- Every weighted cut of the point forms at a rational chart point vanishes at that point. -/
theorem graphPointForms_weightedCut_eq_zero [Fintype (DegreeIndex m n)]
    (j : Option (Param m s n)) (P : (graphChartEval k m s n j).range →ₐ[k] k)
    (e : DegreeIndex m n ⊕ Fin (Fintype.card (Param m s n)) → ℕ) (c : k) :
    P (weightedCut (graphPointForms k m s n j P) e c) = 0 := by
  simp [weightedCut, graphPointForms, chartPointForms]

end Cslib.Circuits.Arithmetic.ParseTable
