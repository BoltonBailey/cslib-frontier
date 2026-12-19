/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.DicksonGrevlex
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.Buchberger
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.ReducedElimination
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.MacaulayHilbert
public import CslibFrontier.Foundations.RingTheory.DicksonLemmaBuchbergerGroebnerAndHilbertPolynomial.TwistedCubic

/-!
# Dickson's Monomial Lemma, Buchberger's Gröbner Bases, Macaulay Bases, and Hilbert Polynomials

Umbrella re-export module for the pure-algebraic (`assert_not_exists Real`,
`assert_not_exists Complex`) development over arbitrary fields, organized into five submodules:
`DicksonGrevlex`, `Buchberger`, `ReducedElimination`, `MacaulayHilbert`, and `TwistedCubic`.

## Main definitions

* `Cslib.RingTheory.BuchbergerGroebner.grevlex` (with `@[simp]` lemmas
  `Cslib.RingTheory.BuchbergerGroebner.grevlex_lt_iff` and
  `Cslib.RingTheory.BuchbergerGroebner.grevlex_le_iff`),
  `Cslib.RingTheory.BuchbergerGroebner.IsNormalRem`,
  `Cslib.RingTheory.BuchbergerGroebner.leadMonoideal`,
  `Cslib.RingTheory.BuchbergerGroebner.IsGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalFormLinearMap`,
  `Cslib.RingTheory.BuchbergerGroebner.HasZeroRem`,
  `Cslib.RingTheory.BuchbergerGroebner.IsReducedGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.stdMonoms`,
  `Cslib.RingTheory.BuchbergerGroebner.macaulayQuotientBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertBasisFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.homogQuotPiece`.

## Main results

* `Cslib.RingTheory.BuchbergerGroebner.dickson_existsUnique_minimal_basis`,
  `Cslib.RingTheory.BuchbergerGroebner.dickson_monoideal_acc`,
  `Cslib.RingTheory.BuchbergerGroebner.degLex_separates_grevlex_fin3`,
  `Cslib.RingTheory.BuchbergerGroebner.isUpperSet_leadMonoideal`,
  `Cslib.RingTheory.BuchbergerGroebner.exists_isGroebnerBasis_and_span`,
  `Cslib.RingTheory.BuchbergerGroebner.existsUnique_groebnerNormalForm`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm_spec`,
  `Cslib.RingTheory.BuchbergerGroebner.groebnerNormalForm_congr`,
  `Cslib.RingTheory.BuchbergerGroebner.mem_ideal_iff_groebnerNormalForm_eq_zero`,
  `Cslib.RingTheory.BuchbergerGroebner.buchberger_sPoly_criterion_iff`,
  `Cslib.RingTheory.BuchbergerGroebner.buchberger_completion_correct`,
  `Cslib.RingTheory.BuchbergerGroebner.existsUnique_reducedGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.lex_elimination_groebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.stdMonoms_eq_of_isGroebnerBasis`,
  `Cslib.RingTheory.BuchbergerGroebner.macaulay_basis_and_finiteDimensional_iff`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc_upperClosure_eq_hilbertBasisFunc`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbertMonoFunc_empty`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbert_monoideal_polynomial_existsUnique`,
  `Cslib.RingTheory.BuchbergerGroebner.hilbert_homogeneous_ideal_polynomial`,
  `Cslib.RingTheory.BuchbergerGroebner.finrank_homogQuotPiece_twistedCubic`.

## References

* P. Gordan, *Neuer Beweis des Hilbertschen Satzes über homogene Funktionen*, Nachr. Königl.
  Ges. Wiss. Göttingen, Math.-Phys. Kl. (1899), 240–242; L. E. Dickson, *Finiteness of the odd
  perfect and primitive abundant numbers with n distinct prime factors*, Amer. J. Math. 35
  (1913), no. 4, 413–422 (Lemma A, p. 413).
* B. Buchberger, *Ein Algorithmus zum Auffinden der Basiselemente des Restklassenringes nach
  einem nulldimensionalen Polynomideal* (PhD thesis, Univ. Innsbruck, 1965; English transl. J.
  Symbolic Comput. 41 (2006), 475–511), *Ein algorithmisches Kriterium für die Lösbarkeit eines
  algebraischen Gleichungssystems*, Aequationes Math. 4 (1970), 374–383, and *A theoretical
  basis for the reduction of polynomials to canonical forms*, ACM SIGSAM Bull. 10 (1976), no. 3,
  19–29; W. Trinks, *Über B. Buchbergers Verfahren, Systeme algebraischer Gleichungen zu lösen*,
  J. Number Theory 10 (1978), 475–488.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer,
  2015 (Ch. 2 §§2–7; Ch. 3 §1; Ch. 5 §3; Ch. 9 §§2–3).
* F. S. Macaulay, *Some properties of enumeration in the theory of modular systems*, Proc.
  London Math. Soc. (2) 26 (1927), 531–555.
* D. Hilbert, *Ueber die Theorie der algebraischen Formen*, Math. Ann. 36 (1890), no. 4,
  473–534 (§IV, pp. 493–507).
-/

public section

assert_not_exists Real
assert_not_exists Complex
