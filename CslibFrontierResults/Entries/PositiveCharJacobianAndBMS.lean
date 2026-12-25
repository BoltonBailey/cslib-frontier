/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.PositiveCharJacobianAndBMS

/-!
# Collected results: positive-char Jacobian criterion, BMS faithful maps, and Mason–Stothers
-/

register_result "bms-positive-char-jacobian-criterion" where
  title := "Beecken–Mittmann–Saxena positive-characteristic Jacobian criterion"
  topic := "algebraic complexity"
  sources := [
    { paper := BeeckenMittmannSaxena2013,
      theorem := "Section 2.2 Theorem 6 and Lemma 7",
      locator := "arXiv:1102.2789v1, pp. 5–6 (proof in Appendix A.2, pp. 20–22)" }
  ]
  theorems := [
    Cslib.ForMathlib.MvPolynomial.algebraicIndependent_of_exists_jacobian_minor_ne_zero,
    Cslib.ForMathlib.MvPolynomial.algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked both Jacobian theorems and jacobianMatrix \
    definitions for faithfulness and non-vacuity. Verified BeeckenMittmannSaxena2013 \
    (arXiv:1102.2789v1, https://arxiv.org/pdf/1102.2789v1.pdf, SHA-256 6d119f1161aaae48) at \
    §2.1 Thm. 4 (p. 5) and §2.2 Thm. 6 & Lemma 7 (pp. 5–6; App. A.2 pp. 20–22). Information and \
    Computation 222 journal pagination and Perron1927 were not checked."
  scope := "Over any field F (including imperfect fields of positive characteristic), proves \
    universal separable Jacobi soundness (algebraicIndependent_of_exists_jacobian_minor_ne_zero, \
    matching BMS §2.2 Lemma 7) and the sharp Perron–BMS large-characteristic Jacobian criterion \
    (algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP: for p = 0 or \
    ∏ i, max 1 (f i).totalDegree < p, AlgebraicIndependent F f iff jacobianMatrix f has a nonzero \
    m × m minor, matching BMS §2.2 Theorem 6 with Perron's §2.1 Theorem 4 annihilator degree bound \
    proved inline; Perron1927 uninspected locally)."

register_result "bms-grid-faithful-variable-reductions" where
  title := "Large-characteristic coordinate-freezing and affine-grid Vandermonde faithful \
    variable reductions (after Beecken–Mittmann–Saxena)"
  topic := "algebraic complexity"
  original := true
  sources := []
  theorems := [
    Cslib.ForMathlib.MvPolynomial.exists_coordFreezeHom_aeval_eq_zero_iff,
    Cslib.ForMathlib.MvPolynomial.exists_bmsVandermondeHom_aeval_eq_zero_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked both reduction theorems and \
    bmsVandermondeHom for soundness and non-vacuity; split out as an independent formulation \
    (`original := true`) so full BeeckenMittmannSaxena2013 §3.1 Lemma 14 and §3.2 Lemma 16 remain \
    open."
  scope := "Existential n → #B degree-nonincreasing faithful variable reductions over explicit \
    Schwartz–Zippel grids Sc, Sv preserving all polynomial relations on f (counterparts after \
    BeeckenMittmannSaxena2013, arXiv:1102.2789v1, §3.1 Lemma 14 p. 8 and §3.2 Lemma 16 p. 10, \
    without claiming either cited endpoint). Given a maximum-size algebraically independent subset \
    B (hB, hBmax) under the large-characteristic bound p = 0 ∨ ∏ i ∈ B, max 1 (f i).totalDegree \
    < p: (1) exists_coordFreezeHom_aeval_eq_zero_iff builds a coordinate-freezing homomorphism Φ \
    over Sc with ∑ i ∈ B, ((f i).totalDegree - 1) < #Sc (unlike BMS §3.1 Lemma 14, which holds in \
    arbitrary characteristic over infinite fields); (2) exists_bmsVandermondeHom_aeval_eq_zero_iff \
    builds c ∈ Sc ^ n and v ∈ Sv ^ n (2n grid parameters, #B * (#B + 1) / 2 < #Sv) for \
    bmsVandermondeHom sending X j ↦ c j + ∑ l, v j ^ (l + 1) * X l, an affine-grid counterpart \
    rather than the univariate mod-(t^p - 1) blackbox hitting-set construction Ψ_{D,p,c} of BMS \
    §3.2 Lemma 16 for PIT Theorems 1–3. Both full arbitrary-characteristic Lemma 14 and univariate \
    Ψ_{D,p,c} Lemma 16 remain open."

register_result "multivariate-mason-stothers-radical-degree-bound" where
  title := "Multivariate positive-characteristic Mason–Stothers radical-degree bound"
  topic := "algebraic complexity"
  sources := [
    { paper := Snyder2000,
      theorem := "Lemma and Theorem (Mason's Theorem, generalized to multivariate polynomials)",
      locator := "Elem. Math. 55(3), pp. 93–94 (EMS Press open PDF)" }
  ]
  theorems := [
    Cslib.ForMathlib.MvPolynomial.max_totalDegree_lt_sum_prime_totalDegree_of_three_term
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked \
    max_totalDegree_lt_sum_prime_totalDegree_of_three_term for faithfulness and non-vacuity. \
    Verified Snyder2000 against open EMS Press PDF \
    (https://www.ems-ph.org/journals/show_pdf.php?issn=0013-6018&vol=55&iss=3&rank=1, SHA-256 \
    012e63dbe3d95a8c): Lemma (pp. 93–94) and Theorem (Mason's Theorem, p. 94). Paywalled \
    historical origins Stothers1981 and Mason1984 remain credited in scope."
  scope := "Over any field F of characteristic p with p = 0 or max_i deg(T_i) < p, if \
    T₁, T₂, T₃ ∈ MvPolynomial (Fin n) F are nonzero with T₁ + T₂ + T₃ = 0, IsRelPrime T₁ T₂, and \
    0 < max_i deg(T_i), then any finite set S containing an associate of every prime factor of \
    T₁ * T₂ * T₃ satisfies max_i deg(T_i) + 1 ≤ ∑_{Q ∈ S} deg(Q). Generalizes Noah Snyder's \
    radical-quotient Wronskian proof of Mason's theorem (Snyder2000, pp. 93–94; historically \
    crediting Stothers1981 and Mason1984, paywalled/uninspected) to multivariate polynomials over \
    arbitrary fields. Uses the clean degree threshold p = 0 ∨ max_i deg(T_i) < p (ensuring \
    nonvanishing partial derivatives whenever 0 < max_i deg(T_i)) rather than the weaker \
    non-p-th-power hypothesis ∃ j, pderiv j T_i ≠ 0."
