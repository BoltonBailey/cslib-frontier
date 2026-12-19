/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init  -- shake: keep
public import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.ArtinSchreierOrderings
public import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.ArtinSchreierRealClosure
public import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.NullstellensatzAndAxGrothendieck
public import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.RealClosedPolynomialCalculus
public import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.RealClosedQuadraticClosure

/-!
# Hilbert Nullstellensatz Complements, Ax–Grothendieck Sharpness, and Artin–Schreier Theory

Umbrella module re-exporting the strictly zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) pure-algebraic formalization under
`CslibFrontier/Foundations/FieldTheory/NullstellensatzAndArtinSchreier/`:

* `NullstellensatzAndArtinSchreier.NullstellensatzAndAxGrothendieck`: explicit point-ideal
  generators (`span_X_sub_C_eq_ker_eval`, `isMaximal_iff_existsUnique_span_X_sub_C`), Bézout weak
  Nullstellensatz (`hilbert_weak_nullstellensatz_bezout_iff`), elimination ideal closure and
  hypersurface lifting (`elimination_ideal_closure`, `exists_snoc_root_of_leadingCoeff_ne_zero`),
  and Ax–Grothendieck sharpness counterexamples (`ax_grothendieck_sharpness_counterexamples`).
* `NullstellensatzAndArtinSchreier.ArtinSchreierOrderings`: `isFormallyReal_iff_isSemireal`,
  Zorn extension of field preorderings (`exists_le_isOrdering_of_isPreordering`), Artin–Schreier
  ordering criterion (`artin_schreier_exists_isOrdering_iff`), preordering intersection and
  Artin's total-positivity theorem (`mem_isPreordering_iff_forall_isOrdering`,
  `artin_totally_positive_iff_isSumSq`), and concrete orderings on `ℚ` and `RatFunc ℚ`
  (`rat_and_ratFunc_artin_positivity`).
* `NullstellensatzAndArtinSchreier.RealClosedQuadraticClosure`: unique ordering and canonical
  strictly ordered ring structure on every real-closed field (`isRealClosed_unique_isOrdering`,
  `isRealClosed_exists_linearOrder`) and the Euler–Lagrange–Artin–Schreier closure theorem
  (`isAlgClosed_quadraticAlgebra_neg_one`).
* `NullstellensatzAndArtinSchreier.RealClosedPolynomialCalculus`: linear/odd-degree polynomial
  factoring helpers (`exists_isRoot_mul_of_monic_natDegree_one`,
  `exists_monic_irreducible_odd_dvd`) and purely algebraic polynomial IVT and Rolle's theorem
  (`isRealClosed_polynomial_ivt_and_rolle`).
* `NullstellensatzAndArtinSchreier.ArtinSchreierRealClosure`: algebraic simple-adjoin evaluation
  characterization (`adjoin_singleton_subset_range_aeval`) and existence of a codimension-`2`
  algebraic real closure inside `AlgebraicClosure K` (`artin_schreier_exists_realClosure`).

## References

* D. Hilbert (1893), *Über die vollen Invariantensysteme*, *Math. Ann.* 42;
  A. Grothendieck (1966), *ÉGA IV*; J. Ax (1968), *The elementary theory of finite fields*,
  *Ann. of Math.* 88.
* E. Artin and O. Schreier (1926/1927), *Algebraische Konstruktion reeller Körper* /
  *Eine Kennzeichnung der reell abgeschlossenen Körper*, *Abh. Math. Sem. Univ. Hamburg* 5;
  E. Artin (1927), *Über die Zerlegung definiter Funktionen in Quadrate*,
  *Abh. Math. Sem. Univ. Hamburg* 5; T. Y. Lam, *Introduction to Quadratic Forms over Fields*.
-/
