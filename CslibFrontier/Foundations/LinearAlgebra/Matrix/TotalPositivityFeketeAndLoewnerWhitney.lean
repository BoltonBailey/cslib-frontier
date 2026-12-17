/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Families
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Fekete
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.LoewnerWhitney
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.VariationDiminishing

/-!
# Ordered-field total positivity, Fekete, Gasca–Peña, and Loewner–Whitney

Umbrella module re-exporting the purely algebraic, strictly zero-`Real` theory of rectangular
ordered minors, totally positive and totally nonnegative matrices over arbitrary linearly ordered
fields, contiguous and initial-minor positivity criteria, unique elementary bidiagonal
factorizations, sign-variation diminishing theorems, and canonical totally positive matrix
families:

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Basic`: square ordered minors
  (`orderedMinor`), all-`CommRing` Cauchy–Binet (`orderedMinor_mul`) and Desnanot–Jacobi
  (`desnanot_jacobi_det`), `IsTotallyPositive` / `IsTotallyNonnegative`, product and symmetry
  closure laws, sharpness of `min m n ≤ p`, and checkerboard-signed inverse preservation.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Fekete`: contiguous and initial
  index finsets (`IsContiguousFinset`, `IsInitialFinset`, `blockFinset`), exact `m * n` count of
  initial-contiguous pairs (`card_initialContiguousPairs`), Fekete's contiguous-minor criterion
  (`isTotallyPositive_iff_contiguous`), Gasca–Peña's initial-minor criterion
  (`isTotallyPositive_iff_initialContiguous`), and `3 × 3` weak total-nonnegativity
  counterexamples (`exists_contiguous_nonneg_not_isTotallyNonnegative`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.LoewnerWhitney`: elementary
  Jacobi bidiagonal shears (`lowerJacobiShear`, `upperJacobiShear`), `LoewnerWhitneyData` with
  structured positivity/nonnegativity predicates (`IsPositive`, `IsNonnegative`), bidiagonal
  characterization (`isTotallyPositive_iff_loewnerWhitney`), parameter uniqueness
  (`LoewnerWhitneyData.eq_of_toMatrix_eq`), and total nonnegativity for nonnegative parameters.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.VariationDiminishing`:
  sign-variation counts (`boolSignFlips`, `strictSignChanges`, `maxSignChanges`) and the
  Schoenberg–Gantmacher–Krein strong (`IsTotallyPositive.maxSignChanges_mulVec_le`) and weak
  (`IsTotallyNonnegative.strictSignChanges_mulVec_le`) variation-diminishing theorems.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Families`: strict total
  positivity of Vandermonde, generalized `ℕ`-exponent alternant, rectangular additive Cauchy, and
  rectangular symmetric Pascal matrices (`isTotallyPositive_vandermonde`,
  `det_alternantMatrix_pos`, `isTotallyPositive_alternantMatrix`, `det_ordCauchyMatrix_div`,
  `det_ordCauchyMatrix`, `isTotallyPositive_ordCauchyMatrix`, `orderedMinor_pascalMatrix_initial`,
  `det_pascalMatrix`, `isTotallyPositive_pascalMatrix`).

## Relationship to Mathlib and sibling modules

* Mathlib's `Matrix.IsTotallyNonneg` (`Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg`)
  applies only to square matrices `Matrix ι ι R`, whereas `IsTotallyNonnegative` and
  `IsTotallyPositive` here cover rectangular `m × n` matrices (`Matrix (Fin m) (Fin n) R`) needed
  for rectangular Cauchy–Binet product closure and rectangular Schoenberg–Gantmacher–Krein
  variation-diminishing.
* In `CslibFrontier/Foundations/Data/Matrix/TotallyRegular.lean`, `Matrix.cauchy` uses the
  subtraction convention `(x i - y j)⁻¹` for superregularity (`Matrix.det_cauchy_ne_zero`), while
  `ordCauchyMatrix` packages the additive `(x i + y j)⁻¹` convention on `Fin m × Fin n` with its
  explicit double-alternant formulas `det_ordCauchyMatrix_div` and `det_ordCauchyMatrix`.
* Internally, the submodules reuse `Matrix.det_mul_eq_sum_powersetCard` from `CauchyBinet.lean`;
  `Cslib.ForMathlib.Matrix.desnanot_jacobi_succAbove`,
  `Cslib.ForMathlib.Matrix.dodgson_condensation`, and
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv_fin` from `JacobiMinors.lean`; and
  `Matrix.exists_submatrix_det_ne_zero` / `Matrix.rank_eq_zero_iff` from `Rank.lean` via private
  imports. Symmetric `pascalMatrix` (`C(i + j, i)`, strictly TP with unit initial minors)
  complements the binomial determinant nonnegativity in `JacobiTrudiAndMacMahon.lean` (under
  `CslibFrontier/Foundations/Combinatorics/SymmetricFunctions/`).

## Implementation notes

* Every submodule carries `assert_not_exists Real` to guard the strictly ordered-field scope.
* This file contains only `public import` re-exports so existing callers of
  `TotalPositivityFeketeAndLoewnerWhitney` continue to import the complete theory unchanged while
  new callers can import individual submodules directly.
-/

assert_not_exists Real
