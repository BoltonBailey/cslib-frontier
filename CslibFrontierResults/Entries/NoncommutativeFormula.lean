/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula

/-!
# Collected results: non-commutative formulas versus algebraic branching programs
-/

register_result "nisan-noncommutative-formula-abp" where
  title := "Nisan: a non-commutative formula gives an ABP of size at most d (F + 1), and the \
    palindrome needs exponentially many leaves"
  topic := "algebraic complexity"
  sources := [
    { paper := Nisan1991NonCommutative,
      theorem := "Lemma 1.1, and the lower-bound half of Theorem 4 (3)",
      locator := "open copy of the extended abstract (pages 1–9, not the ACM pagination), §2 \
        (p. 4) and §4.2 (p. 6)" }
  ]
  theorems := [
    Cslib.Circuits.Formula.exists_noncommABP_size_le,
    Cslib.Circuits.Formula.pow_le_two_mul_leafCount_of_eq_palindrome
  ]
  corollaries := [
    Cslib.Circuits.Formula.pow_le_two_mul_leafCount_of_eq_doubled,
    Cslib.Circuits.Formula.ratLe_coeff_noncommPolynomial,
    Cslib.Circuits.Formula.rank_nisanMatrix_le_two_mul_leafCount,
    Cslib.Circuits.Formula.sum_rank_nisanMatrix_le_two_mul_leafCount
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by codex-edemaine-source-10776 \
    at a649cd825a against the open copy of Nisan 1991 (STOC, DOI 10.1145/103418.103462; \
    nine-page extended abstract, SHA-256 bde81f32), Lemma 1(1) and Theorem 4 (3), §2 (p. 4) and \
    §4.2 (p. 6), opening the formula, leafCount, noncommPolynomial, homogeneous ABP and \
    palindrome definitions; it supersedes the earlier check at 093ac8d522, made before #11752 \
    changed: \
    https://github.com/cslib-community/cslib-frontier/issues/10776#issuecomment-7925462269. \
    Agent review is not human review."
  scope := "An arithmetic formula over the arithmetic basis (addition, multiplication, constants \
    from a field K) with inputs the variables Fin n, evaluated in the free algebra with \
    multiplication gates keeping the order of their arguments. With ℓ its number of leaves, input \
    leaves and constants alike (not operation nodes, for which the bound fails on a single \
    variable): the coefficients of its polynomial are the series of a linear representation of \
    dimension 2ℓ, so every Nisan matrix has rank at most 2ℓ and, for a polynomial homogeneous of \
    degree d, the ranks of M_0, …, M_d add up to at most 2ℓ. Hence a homogeneous \
    polynomial of degree d ≥ 1 computed by a formula with ℓ leaves is computed by a homogeneous \
    layered ABP with at most d (ℓ + 1) vertices (Lemma 1.1, over every field instead of the \
    reals, and with the least ABP size from Theorem 1; the zero polynomial is included), and a \
    formula computing the palindrome of degree 2m over n variables has n^m ≤ 2ℓ. The same bound \
    for the double Doub_{2m} of Saptharishi's survey (Section 11.1.2) is a corollary; Nisan's \
    Theorem 4 does not mention the double. Not covered: the upper bound of \
    Theorem 4 (3), the linear-size circuit and the depth statements, and Lemma 1.2–1.4; the \
    formula bounds for the determinant and the permanent (Theorem 2) are in the entry \
    nisan-noncommutative-determinant-permanent. Subtraction gates are written x + (-1) y, with \
    one more leaf."
