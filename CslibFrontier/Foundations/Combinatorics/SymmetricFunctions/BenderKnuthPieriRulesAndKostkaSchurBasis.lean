/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.BenderKnuthPieriRulesAndKostkaSchurBasis.BenderKnuth
public import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.BenderKnuthPieriRulesAndKostkaSchurBasis.Pieri
public import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.BenderKnuthPieriRulesAndKostkaSchurBasis.KostkaSchurBasis

/-!
# Bender–Knuth Involution, All-CommRing Pieri Rules, Kostka Numbers, and the Integral Schur Basis

Umbrella module re-exporting the strictly zero-`Real` and zero-`Complex` combinatorial module
theory of Schur polynomials over arbitrary commutative rings (including `ℤ`, `ZMod 1`, `ZMod 2`,
and `ZMod 4`) directly on the unified `YoungTableaux.Basic` / `YoungTableaux.Schensted` stack and
Mathlib's `YoungDiagram`, `SemistandardYoungTableau`, `Nat.Partition`, `MvPolynomial.hsymm`,
`MvPolynomial.esymm`, and `MvPolynomial.symmetricSubalgebra`:

* `BenderKnuthPieriRulesAndKostkaSchurBasis.BenderKnuth`: Bender–Knuth (1972) computable
  adjacent-letter involution (`benderKnuthSwap`) on `SemistandardYoungTableau lam` preserving
  non-`{r, r + 1}` and vertically paired entries while swapping multiplicities of `r` and `r + 1`,
  yielding `S_m`-symmetry (`isSymmetric_schurPoly`) of `YoungTableaux.schurPoly`.
* `BenderKnuthPieriRulesAndKostkaSchurBasis.Pieri`: horizontal and vertical skew-strip predicates
  (`IsHorizStrip`, `IsVertStrip`) and unified `horiz : Bool` bijective Schensted row-bumping proofs
  of Pieri's (1893) rules (`pieri_horizontal_schur`, `pieri_vertical_schur`) against Mathlib's
  `MvPolynomial.hsymm` and `MvPolynomial.esymm`.
* `BenderKnuthPieriRulesAndKostkaSchurBasis.KostkaSchurBasis`: dominance partial order
  (`DominatedBy`), computable Kostka numbers (`kostkaNum`), unitriangularity (`kostkaNum_self`,
  `dominatedBy_of_kostkaNum_ne_zero`), and the free `R`-module Schur basis
  (`BoundedYoungDiagram`, `schurBasisSymmetricSubalgebra`, `schurBasisSymmetricSubalgebra_apply`)
  of `MvPolynomial.symmetricSubalgebra (Fin m) R`.

Complements `CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon`
(Cauchy bialternant, Jacobi–Trudi, and Weyl dimension formulas) and
`CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK` (Robinson–Schensted–Knuth and Cauchy
identities), all sharing the single canonical `YoungTableaux.schurPoly`.
-/

assert_not_exists Real
assert_not_exists Complex
