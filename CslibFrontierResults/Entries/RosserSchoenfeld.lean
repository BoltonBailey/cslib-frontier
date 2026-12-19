/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.RosserSchoenfeld

/-!
# Collected results: Rosser–Schoenfeld explicit dyadic prime-counting bounds
-/

register_result "rosser-schoenfeld-dyadic-prime-bounds" where
  title := "Rosser–Schoenfeld explicit dyadic prime-counting bounds"
  topic := "combinatorics"
  sources := [
    { paper := RosserSchoenfeld1962,
      theorem := "Theorem 2, Corollary 3, eqs. (3.8)–(3.9); Theorem 25, eq. (5.3)",
      locator := "Illinois J. Math. 6(1) (1962), Section 3 p. 69 (PDF p. 6) and Section 5 p. 77 \
        (PDF p. 14), DOI 10.1215/ijm/1255631807 (SHA-256 d0ab909c)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.three_fifths_div_log_lt_primeCounting_two_mul_sub,
    Cslib.ForMathlib.NumberTheory.primeCounting_two_mul_sub_pos,
    Cslib.ForMathlib.NumberTheory.primeCounting_two_mul_sub_lt_seven_fifths_div_log,
    Cslib.ForMathlib.NumberTheory.chebyshevPsi_le_chebyshev30
  ]
  review := .agentReviewed
  reviewNote := "Primary PDF RosserSchoenfeld1962 (Project Euclid open access, \
    SHA-256 d0ab909c9cf6b0a93a231080ba48ceb8a6cfaf2aa020dbec8280c934bc45b803, journal p. 69 / \
    PDF p. 6 and journal p. 77 / PDF p. 14) inspected firsthand by the author/fix worker \
    confirming eqs. (3.8)–(3.9) and Theorem 25 eq. (5.3) (3 log x + 5)(log x + 1). \
    Independent non-author agent source check (not human review) passed at commit \
    28d5a934b94c06071dac3cb7d591057178f4dbb3 by frontier-source-18137 (@SamuelSchlesinger) on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18137#issuecomment-7862168587): \
    checked Rosser and Schoenfeld (1962) (https://doi.org/10.1215/ijm/1255631807) in the \
    Denise Vella-Chemla scan \
    (https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=1, \
    SHA-256 8e37b06f82e09421bceb2502578c47b61469141f0287e6acedb70e01765ab556, noting cited \
    journal pagination matches while file digest differs from the author's Project Euclid \
    download); verified real input with no machine, adversary, sampling, or security game and \
    counted-object agreement (Nat.primeCounting n counts primes through n inclusive; flooring \
    endpoints and subtracting over ℝ counts primes in (x, 2x]); confirmed Corollary 3 p. 69 \
    (PDF p. 6) eq. (3.8) at x ≥ 20½ (count 13 - 8 = 5 at endpoint) and strict eq. (3.9) \
    inequalities at x > 1 match three_fifths_div_log_lt_primeCounting_two_mul_sub (:1359), \
    primeCounting_two_mul_sub_pos (:1380), and \
    primeCounting_two_mul_sub_lt_seven_fifths_div_log (:1424) with no added hypotheses on \
    primes or zero tables; and confirmed Theorem 25 p. 77 (PDF p. 14) eq. (5.3) for x ≥ 1 \
    against chebyshevPsi_le_chebyshev30 (:1105), verifying psi_eq_psi_coe_floor / \
    psi_eq_log_lcmUpto / theta_le_psi, exact 1.2 * a linear coefficient, and remainder \
    difference 9L^2/4 + 11L/2 + 2 > 0 for L = log x ≥ 0 so the stronger Lean estimate implies \
    the strict printed bound (as distinguished in scope), with the finite prime tree / \
    Bertrand / 30-identity proof route disclosed and statement mapping and proof splits \
    checked without rerunning the build. \
    Separate independent whole-PR review (round 2, commit \
    1d3eac10397ef8d275ed8f04ab2cb2b2aeccb331, \
    https://github.com/cslib-community/cslib-frontier/pull/18137#pullrequestreview-6418953428) \
    and delta APPROVED review (not human review, commit \
    28d5a934b94c06071dac3cb7d591057178f4dbb3, \
    https://github.com/cslib-community/cslib-frontier/pull/18137#pullrequestreview-6420487485) \
    by schoppmp-rev-18137-r2 / schoppmp-rev-18137-d1 (@schoppmp) on 2026-12-18 / 2026-12-19. \
    Existing hold HOLD owner=schoppmp-rev-18137-d1 \
    (https://github.com/cslib-community/cslib-frontier/pull/18137#issuecomment-7857906431 and \
    https://github.com/cslib-community/cslib-frontier/pull/18137#issuecomment-7860512972) \
    remains with its owner; RosserSchoenfeld.lean remains byte-identical to commit \
    28d5a934b94c06071dac3cb7d591057178f4dbb3."
  scope := "Unconditional, elementary formalization of Rosser and Schoenfeld (1962) Theorem 2, \
    Corollary 3, eqs. (3.8)–(3.9) (p. 69 / PDF p. 6): `3 * x / (5 * log x) < π(⌊2x⌋) - π(⌊x⌋)` \
    for all real `x ≥ 41 / 2`, and `0 < π(⌊2x⌋) - π(⌊x⌋) < 7 * x / (5 * log x)` for all real \
    `x > 1` (the left inequality uses Bertrand's postulate `Nat.exists_prime_lt_and_le_two_mul`), \
    plus Chebyshev's 30-identity upper bound `chebyshevPsi_le_chebyshev30` on `Chebyshev.psi x` \
    for `x ≥ 1` with `A = 7/15 * log 2 + 3/10 * log 3 + 1/6 * log 5`: it proves \
    `ψ(x) ≤ 6/5 * A * x + 3/4 * (log x)^2 + 5/2 * log x + 3`, matching Theorem 25, eq. (5.3)'s \
    main term `1.2 a x` (p. 77 / PDF p. 14) with remainder coefficients `(3/4, 5/2, 3)` obtained \
    by rounding up conservatively from `(5/(4 log 6), 5/4 + 2/log 6, 5/16 log 6 + 2)` in our \
    6-adic 30-identity proof, strictly below eq. (5.3)'s `(3 log x + 5)(log x + 1) = \
    3 (log x)^2 + 8 log x + 5` (hence implying eq. (5.3)'s `<` inequality alongside Mathlib's \
    `Chebyshev.theta_le_psi`). Instead of Lehmer's tables and Riemann zeta-zero computations used \
    in the source paper, large `x` (`x ≥ 3200` for eq. (3.8), `x ≥ 1000` for eq. (3.9)) uses the \
    30-identity and smaller intervals use a kernel-verified prime-counting tree up to `6400`."
