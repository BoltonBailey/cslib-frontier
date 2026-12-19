/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Excess
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.FiniteScale

/-!
# Superpolynomial graph diameter of simple polytopes

Unconditional disproof of the polynomial Hirsch conjecture ([OpenAI2026Hirsch, Theorems 1.1 and
1.2]) on top of `Cslib.Polyhedra`.

Theorem 1.1 (`Cslib.Polyhedra.Hirsch.main`, `Cslib.Polyhedra.Hirsch.theorem_1_1`) gives one family
of bounded simple rational polytopes for each prescribed subpolynomial face-move allowance.
Specializing to edges gives `Cslib.Polyhedra.Hirsch.superpolynomial_graph_diameter`,
`Cslib.Polyhedra.Hirsch.graph_diameter_beats_polynomials` (where one single family beats every
real polynomial), and `Cslib.Polyhedra.Hirsch.not_polynomialHirsch`. Theorem 1.2
(`Cslib.Polyhedra.Hirsch.theorem_1_2`) instead prescribes dimension and facet excess.

## Main results

* `Cslib.Polyhedra.Hirsch.main_regular`: unconditional regular-presentation form of
  [OpenAI2026Hirsch, Theorem 1.1].
* `Cslib.Polyhedra.Hirsch.main`: unconditional [OpenAI2026Hirsch, Theorem 1.1] (`MainTheorem`).
* `Cslib.Polyhedra.Hirsch.theorem_1_1`: [OpenAI2026Hirsch, Theorem 1.1] with Mathlib's undirected
  graph diameter `(faceGraph poly.body (moves n)).diam`.
* `Cslib.Polyhedra.Hirsch.superpolynomial_graph_diameter`: superpolynomial edge diameter at every
  sufficiently large facet count.
* `Cslib.Polyhedra.Hirsch.graph_diameter_beats_polynomials`: a single family of simple rational
  polytopes whose edge diameter eventually beats every real polynomial.
* `Cslib.Polyhedra.Hirsch.not_polynomialHirsch`: unconditional disproof `¬ PolynomialHirsch`.
* `Cslib.Polyhedra.Hirsch.theorem_1_2`: unconditional [OpenAI2026Hirsch, Theorem 1.2]
  (`ExcessTheorem`).

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Main` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Filter

namespace Cslib.Polyhedra.Hirsch

/-- Regular-presentation form of [OpenAI2026Hirsch, Theorem 1.1]: for every positive subpolynomial
face-move allowance, there is a family of bounded rational polytopes with eventually regular
presentations (`IsRegular`), connected edge graphs, exact facet count `n`, subpolynomial dimension,
and superpolynomial distances between vertices separated by at least `n ^ (-alpha)` of the objective
range. -/
theorem main_regular :
    ∀ moves : ℕ → ℕ, (∀ n, 0 < moves n) → Subpolynomial moves →
      ∃ family : ℕ → Example,
        (∀ᶠ n in atTop, let poly := (family n).poly
          poly.sys.IsRegular ∧ (faceGraph poly.body 1).Connected ∧ poly.facetCount = n) ∧
        Subpolynomial (fun n => (family n).poly.dimension) ∧
        Superpolynomial (fun n => (family n).poly.dist (moves n)
          (family n).obj.high (family n).obj.low) ∧
        ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
          ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
            (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last :=
  main_regular_of_cap capped

/-- [OpenAI2026Hirsch, Theorem 1.1] with explicit vertices attaining the extreme objective
values. -/
theorem main : MainTheorem :=
  main_of_cap capped

/-- [OpenAI2026Hirsch, Theorem 1.1] with Mathlib's undirected graph diameter. The objective and
both asymptotic bounds refer to the same family, chosen before the separation exponent. -/
theorem theorem_1_1 (moves : ℕ → ℕ) (positive : ∀ n, 0 < moves n) (sub : Subpolynomial moves) :
    ∃ family : ℕ → Example,
      (∀ᶠ n in atTop, let poly := (family n).poly
        IsSimple poly.body ∧ (faceGraph poly.body 1).Connected ∧ poly.facetCount = n) ∧
      Subpolynomial (fun n => (family n).poly.dimension) ∧
      Superpolynomial (fun n => (faceGraph (family n).poly.body (moves n)).diam) ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ first last : (family n).poly.V, (n : ℝ) ^ (-alpha) ≤ (family n).obj.gap first last →
          (n : ℝ) ^ exponent ≤ (family n).poly.dist (moves n) first last := by
  obtain ⟨F, hF, hd, hh, hs⟩ := main moves positive sub
  refine ⟨F, hF, hd, fun exponent => ?_, hs⟩
  filter_upwards [hF, hh exponent] with n hn hl
  have conn := hn.2.1.mono (faceGraph_mono (F n).poly.body (positive n))
  exact hl.trans (Nat.cast_le.mpr
    (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp conn)))

/-- Ordinary undirected edge diameter is superpolynomial at every sufficiently large facet count. -/
theorem superpolynomial_graph_diameter :
    ∃ family : ℕ → RationalHPolytope,
      (∀ᶠ n in atTop, IsSimple (family n).body ∧ (faceGraph (family n).body 1).Connected ∧
        (family n).facetCount = n) ∧
      Subpolynomial (fun n => (family n).dimension) ∧
      Superpolynomial (fun n => (faceGraph (family n).body 1).diam) := by
  obtain ⟨F, hF, hd, hh, _⟩ := theorem_1_1 _ (fun _ => Nat.zero_lt_one) subpolynomial_one
  exact ⟨fun n => (F n).poly, hF, hd, hh⟩

/-- A single family of bounded simple rational polytopes with connected edge graphs and
subpolynomial dimension whose edge diameter eventually beats every real polynomial. -/
theorem graph_diameter_beats_polynomials :
    ∃ family : ℕ → RationalHPolytope,
      (∀ᶠ n in atTop, IsSimple (family n).body ∧ (faceGraph (family n).body 1).Connected ∧
        (family n).facetCount = n) ∧
      Subpolynomial (fun n => (family n).dimension) ∧
      ∀ p : Polynomial ℝ, ∀ᶠ n : ℕ in atTop,
        p.eval (n : ℝ) < (faceGraph (family n).body 1).diam := by
  obtain ⟨F, hF, hd, hg⟩ := superpolynomial_graph_diameter
  refine ⟨F, hF, hd, fun p => ?_⟩
  let C := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|
  obtain ⟨m, hm⟩ := exists_nat_gt C
  filter_upwards [hg (p.natDegree + 1 : ℕ), eventually_gt_atTop m] with n hn hlarge
  have hpos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hC : C < (n : ℝ) := hm.trans (Nat.cast_lt.mpr hlarge)
  rw [Real.rpow_natCast, pow_succ'] at hn
  calc
    p.eval (n : ℝ) ≤ C * (n : ℝ) ^ p.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      unfold C
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (le_abs_self _)
        (pow_le_pow_right₀ hpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (by positivity) (abs_nonneg _)
    _ < (n : ℝ) * (n : ℝ) ^ p.natDegree := mul_lt_mul_of_pos_right hC (by positivity)
    _ ≤ _ := hn

/-- Disproof of the polynomial Hirsch conjecture: no polynomial in the facet count bounds all
vertex–edge distances, even on bounded simple rational polytopes with connected graphs. -/
theorem not_polynomialHirsch : ¬ PolynomialHirsch :=
  not_polynomialHirsch_of_main main

/-- [OpenAI2026Hirsch, Theorem 1.2] for prescribed dimension and facet excess. -/
theorem theorem_1_2 : ExcessTheorem :=
  excess_of_cap capped

end Cslib.Polyhedra.Hirsch
