/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.VanDerWaerdenSchrijver
import CslibFrontier.Foundations.Combinatorics.GurvitsMixedDiscriminant

/-!
# Gurvits capacity, Schrijver permanent bounds, mixed discriminants, and Alexandrov–Fenchel
-/

register_result "gurvits-capacity-and-schrijver-permanent-bound" where
  title := "Gurvits's H-stable polynomial capacity inequality and Schrijver's permanent bound"
  topic := "combinatorics"
  sources := [
    { paper := Gurvits2008,
      theorem := "Theorem 2.4, Corollary 2.7 (k-regular nonnegative-integer specialization, \
        displays (17)–(18)), and Theorem 4.10",
      locator := "Electronic Journal of Combinatorics 15(1) #R66 (2008), §2 pp. 7–8 and \
        §4 p. 16 (SHA-256 67d3cd18)" },
    { paper := LaurentSchrijver2010,
      theorem := "Theorem 1, Corollary 1a (k-regular nonnegative-integer specialization), \
        and Corollary 1c",
      locator := "CWI author PDF perma5.pdf, §2 p. 4 and §4 pp. 7–8 (SHA-256 1b28b1c3; \
        published Amer. Math. Monthly 117(10):903–911, 2010)" },
    { paper := Schrijver1998,
      theorem := "Corollaries 1a and 1b",
      locator := "CWI author preprint countpms2.ps, §3 pp. 7–8 (statement p. 7) and §4 p. 8 \
        (SHA-256 df6b52af; published J. Combin. Theory Ser. B 72(1):122–135, 1998)" }
  ]
  theorems := [
    Cslib.VanDerWaerden.gurvits_capacity_lower_bound,
    Matrix.gurvits_regular_permanent_lower_bound,
    Matrix.schrijver_permanent_lower_bound,
    Equiv.schrijver_card_filter_forall_rel_ge
  ]
  corollaries := [
    Cslib.VanDerWaerden.gurvits_step,
    Cslib.VanDerWaerden.sliceDeriv_isHStable
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 5196a940a3 (post-#14049, dropping derived hcard in schrijver_card_filter_forall_rel_ge) \
    against Gurvits2008 EJC PDF (SHA-256 67d3cd18, §2 pp. 7–8, §4 p. 16), \
    LaurentSchrijver2010 perma5.pdf (SHA-256 1b28b1c3, §2 p. 4, §4 pp. 7–8), and \
    Schrijver1998 countpms2.ps (SHA-256 df6b52af, §3 pp. 7–8, §4 p. 8). Opened IsNonnegPoly, \
    IsHStable, gurvitsFactor, MvPolynomial.capacity, and all 4 primary + 2 corollary theorems."
  scope := "Proves Gurvits's degree-refined capacity lower bound p.capacity * ∏ i, gurvitsFactor \
    (min (D i) (n - i)) ≤ p.coeff (1, …, 1) for every homogeneous degree-n H-stable polynomial p \
    with nonnegative real coefficients and coordinate degrees at most D i (with gurvits_step \
    proved for arbitrary homogeneous degree d). Deduces Schrijver's permanent lower bound \
    ((k - 1)^(k - 1) / k^(k - 2))^n ≤ A.permanent for every k-regular nonnegative integer matrix \
    (2 ≤ k), covering k-regular bipartite multigraphs (`Matrix.schrijver_permanent_lower_bound`, \
    Schrijver1998 Corollary 1a) and simple k-regular bipartite graphs \
    (`Equiv.schrijver_card_filter_forall_rel_ge`). Arbitrary nonnegative-real / per-column-support \
    forms of Gurvits2008 Corollary 2.7 and LaurentSchrijver2010 Corollary 1a, and uniqueness of \
    extremal polynomials (Gurvits2008 §5), are outside this entry."

register_result "gurvits-bapat-mixed-discriminant-and-alexandrov-fenchel" where
  title := "Bapat's mixed discriminant theorem, operator Schrijver bounds, and Alexandrov–Fenchel"
  topic := "matrix analysis"
  sources := [
    { paper := Gurvits2006,
      theorem := "Section 2 Fact 5 and Section 4 Theorem 4.1(1) (with Alexandrov–Fenchel \
        inequality)",
      locator := "arXiv:math/0406420v1, §2 pp. 3–4 and §4 pp. 9–11 (SHA-256 583042de; full proof \
        ends p. 12; published Adv. Math. 200(2):435–454, 2006)" },
    { paper := Gurvits2008,
      theorem := "Remark 1.1 eq. (5), Example 2.3(3), Theorem 2.4 (mixed-discriminant \
        specialization), Example 2.6(2), Corollary 2.7 (k-regular / trace-k specialization), \
        and Section 6 Comment 2",
      locator := "Electronic Journal of Combinatorics 15(1) #R66 (2008), §1 pp. 3–4 (eq. (5) \
        p. 3), §2 pp. 6–8, and §6 p. 22 (SHA-256 67d3cd18)" },
    { paper := BorceaBranden2008,
      theorem := "Proposition 2.4 (homogeneous B = 0, real-symmetric, positive-definite-sum \
        specialization)",
      locator := "arXiv:math/0607755v5, §2 p. 4, display (2.1) (SHA-256 f8806277; published \
        Duke Math. J. 143(2):205–223, 2008)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.factorial_div_pow_le_mixedDiscriminant,
    Cslib.ForMathlib.Matrix.mixedDiscriminant_pos_iff_exists_linearIndependent,
    Cslib.ForMathlib.Matrix.operator_schrijver_mixedDiscriminant_lower_bound,
    Cslib.ForMathlib.Matrix.voorhoeve_gurvits_permanent_lower_bound_nat,
    Cslib.ForMathlib.Matrix.mixedDiscriminant_alexandrov_fenchel,
    Cslib.ForMathlib.Matrix.permanent_alexandrov_fenchel
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.detLinearForm_isHStable,
    Cslib.ForMathlib.Matrix.gurvits_rank_mixedDiscriminant_lower_bound,
    Cslib.ForMathlib.Matrix.exp_neg_lt_mixedDiscriminant,
    Cslib.ForMathlib.Matrix.exp_neg_lt_permanent,
    Cslib.ForMathlib.Matrix.sharp_operator_schrijver_mixedDiscriminant_lower_bound,
    Cslib.ForMathlib.Matrix.schrijver_permanent_lower_bound_real_of_card_support_le,
    Cslib.ForMathlib.Matrix.sharp_schrijver_permanent_lower_bound_real,
    Cslib.ForMathlib.Matrix.schrijver_bregman_permanent_pincer,
    Cslib.ForMathlib.Matrix.cubic_bipartite_permanent_pincer,
    Cslib.ForMathlib.Matrix.mixedDiscriminant_pair_logConcave
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against Gurvits2006 (arXiv:math/0406420v1, SHA-256 583042de, §2 Fact 5 \
    pp. 3–4 & §4 Thm 4.1(1) / Alexandrov–Fenchel pp. 9–11), Gurvits2008 EJC PDF (SHA-256 \
    67d3cd18, §1 pp. 3–4, §2 pp. 6–8, §6 p. 22), and BorceaBranden2008 (arXiv:math/0607755v5, \
    SHA-256 f8806277, §2 Prop. 2.4 p. 4). Opened detLinearForm, mixedDiscriminant, \
    IsDoublyStochasticPSD, and all 6 primary + 10 corollary theorems."
  scope := "Real symmetric positive semidefinite formalization of Bapat's conjecture \
    n! / n^n ≤ mixedDiscriminant Q (with exact attainment at n⁻¹ • 1; uniqueness of the \
    minimizer, Gurvits2006 Theorem 4.1(2) pp. 11–12, and complex Hermitian matrices are outside \
    this entry), the Panov–Bapat linear independence positivity criterion (equivalent via Rado's \
    theorem to Gurvits2006 §2 Fact 5's rank condition), determinantal H-stability \
    (`detLinearForm_isHStable`, proved for the homogeneous `B = 0`, real-symmetric, \
    positive-definite-sum `(∑ j, Q j).PosDef` specialization of BorceaBranden2008 Proposition 2.4 \
    matching Gurvits2008 Example 2.3(3) over ℝ; non-homogeneous `B ≠ 0` and general \
    arbitrary-capacity / varying-support forms of Gurvits2008 Corollary 2.7 are outside this \
    entry), Friedland's strict exp (-n) lower bounds (1 ≤ n), operator and real-sparse Schrijver \
    bounds (k-regular / trace-k specialization) with K_{k, k}-exact tail refinements, the \
    division-free Voorhoeve–Gurvits cubic bound \
    9 * 4^(n-2) ≤ 2 * 3^(n-2) * A.permanent (2 ≤ n), Schrijver–Brégman two-sided pincers, \
    Alexandrov's mixed discriminant inequality for arbitrary real symmetric A and PSD B, Q_r, \
    Egorychev's signed permanent Alexandrov–Fenchel inequality, and two-matrix mixed discriminant \
    log-concavity. Paywalled or Russian originals Bapat1989, Panov1985, Friedland1979, \
    Voorhoeve1979, Alexandrov1938, Egorychev1981, and Bregman1973 (as well as BorceaBranden2009 \
    on stability preservers) are credited historically here."
