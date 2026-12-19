/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.DerivRank
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Generator
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Hardness
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.OneSparse
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.WhiteBox

/-!
# Black-box hitting sets and structural zero test for read-once arithmetic formulas

Public barrel re-exporting the Shpilka–Volkovich [ShpilkaVolkovich2015] formalization for
read-once arithmetic formulas (`Formula (arithSignature F) n` satisfying `Formula.IsReadOnce`),
with no characteristic restrictions on the coefficient ring or field:

* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Defs`:
  `Formula.IsReadOnce`, Horton–Strahler rank `Formula.svRank`, syntactic partial derivative
  `Formula.deriv`, syntactic `0`-justification `Formula.IsZeroJustified`, and bottom-up structural
  constant evaluator `Formula.simplifyConst` / `Formula.isZero` with constructor unfolding lemmas.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.DerivRank`:
  Horton–Strahler lower bound `Formula.two_pow_sub_one_le_card_varSupport`, logarithmic upper bound
  `Formula.svRank_le_log_add_one`, and support, read-once preservation, rank monotonicity, and
  semantic soundness of `Formula.deriv`.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.WhiteBox`:
  soundness and completeness (`Formula.simplifyConst_eq_some_iff`, `Formula.isZero_eq_true_iff`) of
  the single-formula decidable structural zero test over any integral domain.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Generator`:
  `2k`-variable normalized-Lagrange Shpilka–Volkovich generator `svGenerator`, non-vanishing
  theorem `aeval_svGenerator_ne_zero`, explicit product grid `svGrid`, and bounded-rank / general
  black-box hitting sets (`isHittingSet_svGrid_boundedRank`, `isHittingSet_svGrid`).
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.OneSparse`:
  all-field `(n + 1)`-point `1`-sparse hitting set `oneSparseSet` and
  `isHittingSet_oneSparseSet_zeroJustified` for syntactically `0`-justified read-once formulas.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Hardness`:
  all-domain `(n = 3, k = 2)` hardness-of-representation base case
  `monomial_three_not_sum_two_zeroJustified` showing `X 0 * X 1 * X 2` is not a sum of two
  `0`-justified read-once formulas.

## References

* [A. Shpilka, I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
-/
