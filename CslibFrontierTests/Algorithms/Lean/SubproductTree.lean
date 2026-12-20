/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Algorithms.Lean.SubproductTree
import CslibFrontier.Foundations.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic

/-!
# Tests for Subproduct Trees and Monic Remainder-Tree Evaluation

Ordinary-import (`module`, no `import all`) client checks for
`CslibFrontier.Foundations.Algebra.Polynomial.Div` and
`CslibFrontier.Algorithms.Lean.SubproductTree`:

* `ZMod 6` (explicitly verified not to be an integral domain): multipoint evaluation, nonzero
  bivariate difference product, and vanishing difference product on **disjoint** point lists
  (showing the `[IsDomain R]` hypothesis of `fastBivariateDiffProd_eq_zero_iff` is necessary);
* iterated monic remainder reduction
  `Cslib.ForMathlib.Polynomial.modByMonic_modByMonic_of_dvd` over `ZMod 6`;
* integral-domain (`ℤ`) vanishing characterization via `fastBivariateDiffProd_eq_zero_iff` and
  ring-homomorphism naturality via `map_fastMultipointEval`;
* exact power-of-two depth and internal degree-weight identities (`length = 4 = 2 ^ 2`) plus
  empty-list and singleton boundary cases.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Lean.SubproductTree

open Cslib.Algorithms.Lean Polynomial
open Cslib.ForMathlib.Polynomial (modByMonic_modByMonic_of_dvd)

/-! ### Non-domain `ZMod 6` checks -/

/-- `ZMod 6` has zero divisors `2 * 3 = 0`, so it is not an integral domain. -/
example : ¬ IsDomain (ZMod 6) := by
  intro hDom
  have hzero : ((2 : ZMod 6) * 3) = 0 := by decide
  rcases mul_eq_zero.mp hzero with h2 | h3
  · revert h2; decide
  · revert h3; decide

/-- Ordered multipoint evaluation over the non-domain `ZMod 6`. -/
example :
    fastMultipointEval ([0, 1, 2, 3] : List (ZMod 6))
      (X ^ 3 + C 2 * X ^ 2 + C 3 * X + C 1) = [1, 1, 5, 1] := by
  rw [fastMultipointEval_eq_map_eval]
  simp only [List.map_cons, List.map_nil, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  decide

/-- Nonzero bivariate difference product over `ZMod 6`. -/
example : fastBivariateDiffProd ([0, 2, 4] : List (ZMod 6)) [1, 3, 5] = 3 := by
  rw [fastBivariateDiffProd_eq_prod]
  decide

/-- Disjoint lists over `ZMod 6` can still have zero difference product, showing that `[IsDomain R]`
in `fastBivariateDiffProd_eq_zero_iff` cannot be dropped. -/
example :
    List.Disjoint ([0, 1, 2] : List (ZMod 6)) [3, 4, 5] ∧
      fastBivariateDiffProd ([0, 1, 2] : List (ZMod 6)) [3, 4, 5] = 0 := by
  refine ⟨fun x hx₁ hx₂ ↦ ?_, ?_⟩
  · revert x hx₁ hx₂; decide
  · rw [fastBivariateDiffProd_eq_prod]
    decide

/-- Iterated monic remainder reduction
`Cslib.ForMathlib.Polynomial.modByMonic_modByMonic_of_dvd` over `ZMod 6`. -/
example (p : (ZMod 6)[X]) :
    (p %ₘ ((X - C 1) * (X - C 4))) %ₘ (X - C 1) = C (p.eval 1) := by
  rw [modByMonic_modByMonic_of_dvd p (monic_X_sub_C 1) (dvd_mul_right _ _),
    modByMonic_X_sub_C_eq_C_eval]

/-! ### Integral-domain (`ℤ`) checks and naturality -/

/-- Over the integral domain `ℤ`, disjoint lists have nonzero difference product and overlapping
lists have zero difference product via `fastBivariateDiffProd_eq_zero_iff`. -/
example :
    fastBivariateDiffProd ([0, 1, 2] : List ℤ) [3, 4, 5] ≠ 0 ∧
      fastBivariateDiffProd ([0, 2, 4] : List ℤ) [2, 5] = 0 := by
  constructor
  · rw [ne_eq, fastBivariateDiffProd_eq_zero_iff]
    rintro ⟨x, hx₁, hx₂⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    omega
  · exact (fastBivariateDiffProd_eq_zero_iff _ _).mpr ⟨2, by decide, by decide⟩

/-- Naturality of `fastMultipointEval` under the canonical ring homomorphism `ℤ →+* ZMod 6`. -/
example :
    (fastMultipointEval ([0, 1, 2, 3] : List ℤ) (X ^ 2 + C 1)).map (Int.castRingHom (ZMod 6)) =
      fastMultipointEval ([0, 1, 2, 3] : List (ZMod 6)) (X ^ 2 + C 1) := by
  rw [map_fastMultipointEval]
  simp only [List.map_cons, List.map_nil, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, map_one, map_ofNat, map_zero]

/-! ### Exact power-of-two bounds and small-list boundaries -/

/-- For `length = 4 = 2 ^ 2`, tree depth is `3` and internal degree-weight sum equals `8`. -/
example :
    (buildSubproductTree ([0, 1, 2, 3] : List (ZMod 6))).depth = 3 ∧
      (buildSubproductTree ([0, 1, 2, 3] : List (ZMod 6))).degSum = 8 := by
  have hlen : ([0, 1, 2, 3] : List (ZMod 6)).length = 2 ^ 2 := by decide
  refine ⟨depth_buildSubproductTree_eq_of_length_eq_pow hlen, ?_⟩
  simpa using degSum_buildSubproductTree_eq_of_length_eq_pow hlen

/-- Empty and singleton boundary cases for depth, degree sum, evaluation, and difference product. -/
example (p : (ZMod 6)[X]) (a : ZMod 6) :
    (buildSubproductTree ([] : List (ZMod 6))).depth = 0 ∧
      (buildSubproductTree ([] : List (ZMod 6))).degSum = 0 ∧
      fastMultipointEval ([] : List (ZMod 6)) p = [] ∧
      fastMultipointEval [a] p = [p.eval a] ∧
      fastBivariateDiffProd ([] : List (ZMod 6)) [a] = 1 := by
  simp

end CslibFrontierTests.Algorithms.Lean.SubproductTree
