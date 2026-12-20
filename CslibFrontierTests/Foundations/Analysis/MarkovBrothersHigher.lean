/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.DiscreteChebyshev.GridsAndRodrigues
import CslibFrontier.Foundations.Analysis.MarkovBrothersHigher
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Higher-order Markov brothers' and Duffin–Schaeffer inequalities: boundary witnesses

An ordinary `module` client exercising `CslibFrontier.Foundations.Analysis.MarkovBrothersHigher`
on the quadratic `p = 1 - X - X ^ 2` (`d = 2`), which satisfies `|p| ≤ 1` at the Chebyshev extrema
`1, 0, -1` (`p(1) = -1`, `p(0) = 1`, `p(-1) = 1`) while `|p(-1 / 2)| = 5 / 4 > 1`:

* This witnesses that `1 ≤ k` cannot be dropped from
  `Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le_of_forall_node` (`k = 0` fails at
  `x = -1 / 2`).
* For `k ≥ 1`, `Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le_of_forall_node` still
  applies with `M = 1` even though `sup_{[-1, 1]} |p| > 1`.
-/

namespace CslibFrontierTests.MarkovBrothersHigher

open Polynomial Real
open Cslib.ForMathlib.Polynomial (abs_eval_iterate_derivative_le_of_forall_node)

/-- Witness polynomial `1 - X - X ^ 2` of degree `2` bounded by `1` at the Chebyshev extrema
`1, 0, -1` but attaining `5 / 4 > 1` at `-1 / 2`. -/
noncomputable abbrev witnessPoly : ℝ[X] := 1 - X - X ^ 2

private theorem witnessPoly_natDegree : witnessPoly.natDegree ≤ 2 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_X_pow (R := ℝ)]))
  exact (natDegree_sub_le _ _).trans (by simp [natDegree_one, natDegree_X])

private theorem witnessPoly_node_bound :
    ∀ i ≤ 2, |witnessPoly.eval (Chebyshev.node 2 i)| ≤ 1 := by
  intro i hi
  have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hcase with rfl | rfl | rfl
  · simp [witnessPoly, Chebyshev.node]
  · have hnode : Chebyshev.node 2 1 = 0 := by simp [Chebyshev.node]
    simp [witnessPoly, hnode]
  · have hnode : Chebyshev.node 2 2 = -1 := by simp [Chebyshev.node]
    rw [hnode]
    norm_num [witnessPoly]

/-- The hypothesis `1 ≤ k` in
`Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le_of_forall_node` is necessary:
`1 - X - X ^ 2` is bounded by `1` at all three Chebyshev extrema of degree `2`, yet exceeds
`T_2(1) = 1` at `x = -1 / 2 ∈ [-1, 1]`. -/
theorem duffin_schaeffer_fails_at_zero :
    ¬ (|witnessPoly.eval (-1 / 2 : ℝ)| ≤ (Chebyshev.T ℝ 2).eval 1 * 1) := by
  rw [Chebyshev.T_eval_one]
  norm_num [witnessPoly]

/-- `Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le_of_forall_node` applies to
`1 - X - X ^ 2` with `M = 1` for `k ≥ 1`, strictly beyond the uniform hypothesis of
`Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le`. -/
theorem duffin_schaeffer_beyond_uniform {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] witnessPoly).eval x| ≤
      (derivative^[k] (Chebyshev.T ℝ 2)).eval 1 * 1 :=
  abs_eval_iterate_derivative_le_of_forall_node hk witnessPoly_natDegree
    witnessPoly_node_bound hx

end CslibFrontierTests.MarkovBrothersHigher

/-! ## Consolidated tests from `DiscreteChebyshev.lean` -/

/-! Checked grid boundary examples distinguishing the inner grid `dinSet` and outer grid `doutSet`
for `Cslib.DiscreteChebyshev`. -/

namespace CslibFrontierTests.Foundations.DiscreteChebyshev

open Cslib.DiscreteChebyshev

/-- At `n = 2`, the outer grid `doutSet 2` has cardinality `3` while the inner grid `dinSet 2`
has cardinality `2`. -/
example : (doutSet 2).card = 3 ∧ (dinSet 2).card = 2 :=
  ⟨card_doutSet (by decide), card_dinSet (by decide)⟩

/-- At `n = 2`, `0` is an outer-grid point (`doutPoint 2 1 = 0`) while no inner-grid point
`dinPoint 2 i` equals `0` (`dinSet 2 = {-1/2, 1/2}`). -/
example : doutPoint 2 ⟨1, by decide⟩ = 0 ∧ ∀ i : Fin 2, dinPoint 2 i ≠ 0 := by
  refine ⟨by norm_num [doutPoint], fun i ↦ ?_⟩
  fin_cases i <;> norm_num [dinPoint]

end CslibFrontierTests.Foundations.DiscreteChebyshev
