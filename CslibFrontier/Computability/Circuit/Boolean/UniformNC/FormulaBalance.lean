/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.PrefixBalance
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.HeavyPath
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatDefs
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatSyntax
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatEval

/-!
# Heavy-path dyadic formula balancing and flat Boolean specification for `FormulaValue`

This module formalizes an **intermediate combinatorial and flat-specification step** toward
Boolean formula balancing and evaluation (after [Buss][Buss1987Formula], [Buss][Buss1993],
[Lynch][Lynch1977], and [Spira][Spira1971]); it does **not** prove an `ALOGTIME` or `NC¹`
circuit or complexity bound (the circuit/complexity endpoints remain open). Concretely, this
module re-exports the five focused submodules building the combinatorial heavy-path dyadic
balancing and flat Boolean specification for evaluating prefix-encoded De Morgan formulas (and
monotone formulas) directly on raw `n`-bit words:

* `FormulaBalance.PrefixBalance`: sizing helpers, prefix-arity balance weights (`tokBalWt`,
  `listBalSum`), and the exact prefix-arity balance characterization of De Morgan formula token
  streams (`formula_tokens_balance`, `exists_formula_of_balance`).
* `FormulaBalance.HeavyPath`: the unary Boolean function monoid `T₂`, heavy-path decomposition
  (`ChainItem`, `heavyChain`), dyadic interval embedding (`recEmbed`), and `O(log |F|)`-depth
  complete-binary-tree evaluation (`evalTreeB`, `evalTreeB_recEmbed_eq_eval`).
* `FormulaBalance.FlatDefs`: exposed flat Boolean predicates (`validSyntax`, `evalSpec`,
  `nodeEvalB`, and token/ancestry/path-encoding helpers) operating directly on raw `n`-bit words.
* `FormulaBalance.FlatSyntax`: syntax-validity and monotonicity equivalence proofs
  (`validSyntax_eq_true_iff`, `noNotTok_eq_true_iff_isMonotone`).
* `FormulaBalance.FlatEval`: flat heavy-path embedding equivalence and main `FormulaValue` /
  `MonotoneFormulaValue` decision theorems (`evalSpec_eq_true_iff`,
  `evalSpec_monotone_eq_true_iff`).

## References

* [S. R. Buss, *The Boolean formula value problem is in ALOGTIME*][Buss1987Formula]
* [S. R. Buss, *Algorithms for Boolean formula evaluation and for tree-contraction*][Buss1993]
* [N. Lynch, *Log space recognition and translation of parenthesis languages*][Lynch1977]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/
