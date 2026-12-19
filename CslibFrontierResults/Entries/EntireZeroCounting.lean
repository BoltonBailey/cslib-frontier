/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.EntireZeroCounting

/-!
# Collected results: zero-counting bounds and convergence-exponent summability
-/

register_result "entire-zero-counting" where
  title := "Zero-counting bounds and convergence-exponent summability for finite-order entire \
    functions"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part II, §§26–28 (root-modulus growth and convergent exponent of zeros)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), Part II, §§26–28, pp. 198–204 \
        (PDF pp. 29–35)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.logCounting_divisor_le_of_log_growth,
    Cslib.ForMathlib.Complex.massClosedBall₀_divisor_le_of_growth,
    Cslib.ForMathlib.Complex.tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth,
    Cslib.ForMathlib.Complex.summable_norm_inv_rpow_of_exp_growth
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.massClosedBall₀_nonneg,
    Cslib.ForMathlib.Complex.massClosedBall₀_mono,
    Cslib.ForMathlib.Complex.finite_nonzero_support_norm_le,
    Cslib.ForMathlib.Complex.ncard_nonzero_support_norm_le_massClosedBall₀,
    Cslib.ForMathlib.Complex.summable_norm_inv_rpow_support_of_exp_growth,
    Cslib.ForMathlib.Complex.summable_norm_inv_pow_of_exp_growth
  ]
  review := .agentReviewed
  reviewNote := "Primary source Hadamard1893 (NUMDAM PDF Hadamard1893.pdf, 46 pp., \
    2,163,207 bytes, SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312) \
    inspected directly via rendered pages 29–35 (printed pp. 198–204): Part II §26 \
    (pp. 198–199, eqs. (2), (31), (32), reciprocal-series determinants E_{m,p} and \
    l_p = 1/(ρ_1 ⋯ ρ_{p+1})), §27 (pp. 199–202, eqs. (33)–(34) and Théorème on p. 202, \
    dividing out origin zeros on p. 201 to get ρ_p > (1 - ε) φ(p)), and §28 (pp. 202–204, \
    eq. (35), χ(m) = (m!)^α with λ = 1/α, convergence of ∑ ρ_p^{-(E+1)} for the integer \
    E + 1 > λ, Poincaré's divergent integer-λ counterexample on p. 203, and canonical product \
    Φ(x) over nonzero roots x_1, x_2, ... repeated with multiplicity). \
    Independent non-author agent source check (not human review) passed at commit \
    a348a1b7b5e7dde4fc6e338197b1a88817919531 by frontier-source-18148 (@SamuelSchlesinger) on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18148#issuecomment-7861031556): \
    checked the 1893 NUMDAM scan (https://www.numdam.org/item/JMPA_1893_4_9__171_0.pdf#page=29, \
    SHA-256 matching this entry), Part II §§26–28, pp. 198–204, against the Lean statements, \
    definitions (divisor f Set.univ, massClosedBall₀), and entry; verified the nonzero \
    entire-function domain and multiplicity weighting (no machine/sampling/resource bound \
    applies; §22 p. 195 pole multiplicity, §26 reciprocal, §27 p. 201 origin-zero factoring, \
    massClosedBall₀ restricting to |R| and excluding 0), the mathematical translation from \
    §28 eventual coefficient decay with exponent 1/λ (λ > 0) to the Lean radial bound at \
    ρ = λ (absorbing finitely many exceptions into |aₘ| ≤ K/(m!)^(1/λ) to bound each term at \
    radius r by K·2^(-m)·exp((2r)^λ/λ), outside the Lean proof), the strict integer-exponent \
    match on pp. 202–203 in summable_norm_inv_pow_of_exp_growth (no endpoint claim), and that \
    the real τ > ρ (τ > λ), ρ = 0, unweighted support, and Jensen/counting and dyadic \
    estimates are extensions or supporting work as identified in scope (with the determinant \
    argument and factorization outside this result). \
    Separate independent whole-PR review (APPROVED, not human review) at commit \
    a348a1b7b5e7dde4fc6e338197b1a88817919531 by schoppmp-rev-18148-r2 (@schoppmp) on \
    2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18148#pullrequestreview-6419106747). \
    Existing hold HOLD owner=schoppmp-rev-18148-r2 \
    (https://github.com/cslib-community/cslib-frontier/pull/18148#issuecomment-7860517137) \
    remains with its owner; EntireZeroCounting.lean remains byte-identical to commit \
    a348a1b7b5e7dde4fc6e338197b1a88817919531."
  scope := "For an entire function f : ℂ → ℂ with f ≠ 0 satisfying \
    ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ) (0 ≤ ρ, C : ℝ), maps Hadamard1893 Part II \
    §§26–28 (pp. 198–204 / PDF pp. 29–35) as follows. Hadamard's sequence of nonzero roots \
    x_1, x_2, ... ordered by modulus ρ_p = |x_p| repeated with multiplicity (§27 p. 201, §28 \
    pp. 203–204) is modeled by MeromorphicOn.divisor f Set.univ restricted to {z : ℂ // z ≠ 0} \
    (weighting each nonzero a by (divisor f Set.univ a : ℝ)), with massClosedBall₀ counting \
    nonzero divisor multiplicities in closedBall 0 |R| (alongside massClosedBall₀_nonneg, \
    massClosedBall₀_mono, finite_nonzero_support_norm_le, and \
    ncard_nonzero_support_norm_le_massClosedBall₀). Hadamard's §28 integer exponent convergence \
    threshold ∑ ρ_p ^ (-(E + 1)) < ∞ for integers E + 1 > λ maps to \
    summable_norm_inv_pow_of_exp_growth for every natural n : ℕ with (n : ℝ) > ρ (covering \
    n = ⌊ρ⌋₊ + 1). Derived here (beyond Hadamard §§26–28): logCounting_divisor_le_of_log_growth \
    and massClosedBall₀_divisor_le_of_growth are proved via Mathlib's ValueDistribution / \
    Jensen machinery (supporting lemmas \
    jensen_formula_logCounting_eq_circleAverage_sub_log_trailingCoeff and \
    log_two_mul_massClosedBall₀_le_logCounting, not registered under Hadamard1893) instead of \
    Hadamard's §26–§27 determinant bounds on reciprocal Taylor coefficients (eqs. (31)–(34)); \
    the explicit geometric dyadic-shell bound \
    tsum_dyadicShell_divisor_norm_inv_rpow_le_geometric_of_exp_growth, the stronger real-exponent \
    extension summable_norm_inv_rpow_of_exp_growth for every real τ > ρ, and unweighted support \
    summability summable_norm_inv_rpow_support_of_exp_growth (τ > ρ) are likewise derived here \
    (adapted from PrimeNumberTheoremAnd) without depending on Hadamard factorization."
