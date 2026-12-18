/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.ExpPoly
import CslibFrontier.Foundations.Analysis.Complex.ExpPolyGrowth

/-!
# Collected results: exponential radial-power growth forces entire exponent polynomials
-/

register_result "exp-poly-exp-rpow-growth" where
  title := "Exponential radial-power growth forces entire exponent polynomials"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "§12 eq. (17), §13, and §14 eq. (18)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), §12, eq. (17), pp. 186–187 (PDF pp. 17–18), \
        §13 p. 187 (PDF p. 18), §14 eq. (18) pp. 187–188 (PDF pp. 18–19), and Part II §52 \
        pp. 208–209 (PDF pp. 39–40)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.zero_free_exp_rpow_growth_is_exp_poly,
    Cslib.ForMathlib.Complex.natDegree_le_floor_of_re_eval_le
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.zero_free_exp_pow_growth_is_exp_poly,
    Cslib.ForMathlib.Complex.exists_eq_polynomial_eval_of_re_le,
    Cslib.ForMathlib.Complex.natDegree_le_floor_of_exp_eval_norm_bound
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by reviewer-codex-edemaine-18142 at commit \
    2bf29b3d957404eec143fdf2adc181ebd16ed9e7 on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18142#pullrequestreview-6409985760) \
    and follow-up at commit 6b0959364d4211f737c25e488d55568e1ca21cee \
    (https://github.com/cslib-community/cslib-frontier/pull/18142#pullrequestreview-6411383713); \
    not human review. Checked Hadamard1893 NUMDAM scan (J. Math. Pures Appl. (4) 9, 1893, \
    SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312, pp. 186–188 and \
    208–209 / PDF pp. 17–19 and 39–40): real-part polynomial theorem and eq. (17) begin in §12 \
    (pp. 186–187), §13 weakens to a sequence of circles (p. 187), §14 eq. (18) applies to \
    zero-free e^{G(x)} (pp. 187–188), and Part II §52 applies to the canonical-product quotient \
    F / Phi (pp. 208–209). Accepted the entire-logarithm construction, global \
    C * (1 + ‖z‖)^ρ bound on (k z).re (equivalently exp (C * (1 + ‖z‖)^ρ) on ‖H z‖, covering \
    eventual bounds when 0 < ρ by enlarging C on a compact disk), and integer floor cutoff ⌊ρ⌋; \
    follow-up review 6411383713 verified the revised locators and strict sublinear constancy \
    wording and requested the explicit exp theorem/key renames and manual/sources.md bound \
    clarification applied after 6b0959364d4211f737c25e488d55568e1ca21cee."
  scope := "Any zero-free entire function H : ℂ → ℂ of finite-order exponential radial-power \
    growth ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ) for ρ ≥ 0 equals Complex.exp (Polynomial.eval z \
    P) for a polynomial P : Polynomial ℂ with P.natDegree ≤ Nat.floor ρ \
    (zero_free_exp_rpow_growth_is_exp_poly, with integer-order form \
    zero_free_exp_pow_growth_is_exp_poly). Also proves the real-part polynomial theorem \
    exists_eq_polynomial_eval_of_re_le (§12 eq. (17)) and real-exponent degree bounds \
    natDegree_le_floor_of_re_eval_le and natDegree_le_floor_of_exp_eval_norm_bound via \
    Borel–Carathéodory closed-ball estimates and Mathlib's polynomial Liouville theorem. For \
    0 < ρ, the global bound with multiplicative constant C and factor (1 + ‖z‖) ^ ρ accommodates \
    an eventual bound by enlarging C on a compact disk while retaining the ⌊ρ⌋ degree cutoff. \
    Covers the exp(P) and degree-bound step (Layer 1A) of Hadamard factorization; canonical \
    products (§1 eq. (1), PR #18138) and applying Part II §52 to the canonical-product quotient \
    are separate steps in separate modules."
