/-
Copyright (c) 2026 Matteo Cipollina, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder

/-! # Collected results: Order-one growth bounds for Riemann zeta -/

register_result "zeta-finite-order" where
  title := "Order-one exponential growth bounds for completed and pole-cleared Riemann zeta"
  topic := "number theory"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part III, §§34–38 (citing Part II, §33; order-≤ 1 growth-bound intermediate \
        step, without the genus-0 product factorization of §38)",
      locator := "J. Math. Pures Appl. (4e série) 9 (1893), pp. 210–215 \
        (PDF pp. 41–46; Part II §33 on p. 209 / PDF p. 40)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_order_one,
    Cslib.ForMathlib.NumberTheory.zeta_minus_pole_entire_growth
  ]
  review := .recorded
  reviewNote := "Locators and Hadamard (1893) Part II §33 (p. 209 / PDF p. 40) and Part III \
    §§34–38 (pp. 210–215 / PDF pp. 41–46) inspected visually against the NUMDAM scan (46-page \
    PDF, SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312; in the \
    1893 JMPA typeface 3 has a flat top, confirming §§33–38 and eqs. (45)–(53)); awaits \
    outside-authoring-fleet six-point source comparison against Hadamard §§34–38 (PR #18152)."
  scope := "Intermediate order-≤ 1 growth-bound step only, WITHOUT constructing the genus-0 \
    primary-factor product factorization of Hadamard (1893) Part III §38 (divisor summability and \
    general finite-order Hadamard factorization are covered separately in EntireZeroCounting.lean \
    and follow-up modules #18523 / #18686). Hadamard (1893, Part III §34 eqs. (45)–(46), p. 210 \
    / PDF p. 41) defines ξ(x) = 1 / 2 - (x ^ 2 + 1 / 4) * ∫_1^∞ Ψ(t) t ^ (-3 / 4) cos \
    ((x / 2) log t) dt with Ψ(t) = ∑_{n ≥ 1} exp (-n ^ 2 π t). Under s = 1 / 2 + i x (so \
    x ^ 2 + 1 / 4 = s (1 - s)), Hadamard's ξ(x) equals (1 + s * (s - 1) * completedRiemannZeta₀ \
    s) / 2 everywhere on ℂ, where completedRiemannZeta₀ s = completedRiemannZeta s + 1 / s + \
    1 / (1 - s) is Mathlib's additive pole-removal of completedRiemannZeta s = π ^ (-s / 2) * \
    Γ(s / 2) * riemannZeta s (so ξ(x) = (1 / 2) * s * (s - 1) * completedRiemannZeta s for \
    s ≠ 0, 1). Relative to Mathlib's multiplicative pole-removal \
    DirichletCharacter.LFunctionTrivChar₁ 1 (the entire extension of (s - 1) * riemannZeta s, \
    taking value 1 at s = 1), ξ(x) equals π ^ (-s / 2) * Complex.Gamma (s / 2 + 1) * \
    DirichletCharacter.LFunctionTrivChar₁ 1 s away from negative even integers -2 * (n + 1). In \
    Hadamard §§34–38 (citing §33 on p. 209, recalled as n° 33 in §38 on p. 215), Taylor \
    coefficient and root-modulus estimates (§§35–37, eqs. (47)–(53)) show ξ(x) as a function of \
    x ^ 2 has genus zero (order ≤ 1 / 2 in x ^ 2, hence order ≤ 1 in s) and factors without an \
    exponential factor (§38). Here completedRiemannZeta₀_order_one and \
    zeta_minus_pole_entire_growth prove only the global order-≤ 1 bound \
    ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) for every ε > 0 directly via functional equations, \
    first-order Euler–Maclaurin continuation, and right-half-plane Stirling bounds. Unregistered \
    supporting bound in ZetaFiniteOrder.lean (not in Hadamard §§33–38 and not registered under \
    Hadamard1893): norm_riemannZeta_le_of_re_pos proves \
    ‖riemannZeta s‖ ≤ 1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re for 0 < s.re and s ≠ 1 from the N = 1 \
    Euler–Maclaurin continuation."
