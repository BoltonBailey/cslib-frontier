/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon.DiagonalGridAndSecondJT
public import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon.FirstJTAndBialternant
public import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon.CatalanAndMacMahon

/-!
# Jacobi–Trudi Identities, Cauchy Bialternant, Weyl Dimension, and MacMahon Box Formula

Umbrella module re-exporting characteristic-free, strictly zero-`Real` and zero-`Complex`
lattice-path and determinantal applications of
`CslibFrontier.Foundations.Combinatorics.LindstromGesselViennot` directly on the unified
`YoungTableaux.Basic` (`YoungDiagram`, `FinSSYT`, `boundedSSYTFinset`, `schurPoly`) stack:

* `JacobiTrudiAndMacMahon.DiagonalGridAndSecondJT`: Second (Nägelsbach–Kostka) Jacobi–Trudi
  identity (`schurPoly_eq_det_esymm`) on `MvPolynomial.esymm` and Gessel–Viennot binomial minor
  total nonnegativity (`det_choose_nonneg`) on a shared north/northeast diagonal grid.
* `JacobiTrudiAndMacMahon.FirstJTAndBialternant`: symmetric-function alternating convolution
  (`sum_alt_esymm_mul_hsymm`), First Jacobi–Trudi identity (`schurPoly_eq_det_hsymm`) via Jacobi's
  complementary minor theorem on inverse triangular Toeplitz matrices, single-row/column Schur
  specializations (`schurPoly_singleRow_and_singleCol`), Cauchy's bialternant identity
  (`det_alternant_eq_schurPoly_mul_det_vandermonde`), and Weyl's `GL_n` dimension formula
  (`card_boundedSSYTFinset_mul_prod_diff`).
* `JacobiTrudiAndMacMahon.CatalanAndMacMahon`: unshifted and shifted Catalan Hankel determinants
  (`det_catalan_hankel`, `det_catalan_shifted_hankel`) and MacMahon's plane-partition box formula
  (`planePartitions`, `card_planePartitions_macmahon`).

## References

* C. G. J. Jacobi (1841), N. Trudi (1864), A.-L. Cauchy (1815), H. Weyl, and P. A. MacMahon,
  *Combinatory Analysis* (1915–1916); see [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2,
  Ch. 7][Stanley1999].
-/

assert_not_exists Real
assert_not_exists Complex
