/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.CompletedXi
import CslibFrontier.Foundations.NumberTheory.RiemannZetaHadamard

/-!
# Collected results: Hadamard factorization for completed Riemann zeta and xi
-/

register_result "riemann-zeta-hadamard" where
  title := "Genus-one Hadamard canonical-product factorization for Riemann's ξ (riemannXi)"
  topic := "number theory"
  sources := [
    { paper := Hadamard1893,
      theorem := "Part III, §38 (canonical-product factorization of ξ, citing Part II, §33) and \
        Part III, §36, eq. (51) (root-modulus lower bound implying inverse-square zero \
        summability), in context Part III, §§34–38 (noting §37, eq. (53) only records Riemann's \
        approximate counting formula, whose coefficient p. 215 leaves undecided)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), Part III, §38, p. 215 (PDF p. 46) and §36, \
        eq. (51), p. 213 (PDF p. 44); context Part III, §§34–38, pp. 210–215 (PDF pp. 41–46) \
        and Part II, §33, p. 209 (PDF p. 40)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.riemannXi_hadamard_factorization,
    Cslib.ForMathlib.NumberTheory.summable_riemannXi_divisorZeroIndex₀_norm_inv_sq
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_hadamard_factorization,
    Cslib.ForMathlib.NumberTheory.riemannXi_entireOfOrderAtMost_one,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_entireOfOrderAtMost_one,
    Cslib.ForMathlib.NumberTheory.logDeriv_riemannXi_eq_tsum,
    Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_zero_ne_zero,
    Cslib.ForMathlib.NumberTheory.riemannXi_eq_mul_completedRiemannZeta,
    Cslib.ForMathlib.NumberTheory.riemannXi_one_sub,
    Cslib.ForMathlib.NumberTheory.logDeriv_riemannXi_zero
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source checks (agent review, not human \
    review) against Hadamard1893 (NUMDAM scan JMPA_1893_4_9__171_0, 46 pp., 2,163,207 bytes, \
    SHA-256 572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312; visually \
    inspected Part II §33 on printed p. 209 / PDF p. 40 and Part III §34 eqs. (45)–(46) p. 210 \
    / PDF p. 41, §35 eqs. (47)–(49) p. 211 / PDF p. 42, §36 eqs. (50)–(52) pp. 211–213 / PDF \
    pp. 42–44, §37 eq. (53) pp. 213–215 / PDF pp. 44–46, and §38 p. 215 / PDF p. 46): initial \
    check by external-agent-hadamard-19120 (@edemaine) at commit \
    b8d4b23ada7d8a8dbd3bea603b3d51d4296bdb62 on 2026-12-20 \
    (https://github.com/cslib-community/cslib-frontier/pull/19120#pullrequestreview-6428636149), \
    whose requested source-locator, title, scope, and corollaries updates were applied at commit \
    bcf989a5eb with identical Lean statements and proofs; follow-up 6-point check (Gemini) by \
    src-comm-19120 (@SamuelSchlesinger) passed at commit \
    be3e105763922298f8bc9b74d87de49d82c49469 on 2026-12-20 \
    (https://github.com/cslib-community/cslib-frontier/pull/19120#issuecomment-7883940153) and \
    was confirmed by @edemaine on 2026-12-20 \
    (https://github.com/cslib-community/cslib-frontier/pull/19120#issuecomment-7883991000), with \
    Lean statements and opened definitions unchanged thereafter. Adapted from \
    AlexKontorovich/PrimeNumberTheoremAnd revision 471f10c8164d59ed782680c5cd5d884e632e43c9 \
    (Apache-2.0, Copyright 2026 Matteo Cipollina)."
  scope := "Historical attribution in Hadamard (1893): Part III §§34–38 (pp. 210–215 / PDF \
    pp. 41–46, citing Part II §33 on p. 209 / PDF p. 40) gives the context: §34 eqs. (45)–(46) \
    (p. 210) defines Riemann's entire ξ(x) = 1 / 2 - (x ^ 2 + 1 / 4) * ∫_1^∞ Ψ(t) t ^ (-3 / 4) \
    cos ((x / 2) log t) dt, §35 eqs. (47)–(49) (p. 211) gives its even Taylor series in x ^ 2, \
    §36 eq. (51) (p. 213) proves the eventual root-modulus lower bound ρ_p > k * p / log p \
    implying inverse-square zero summability (also under the affine change s = 1 / 2 + I * x), \
    §37 eq. (53) (pp. 214–215) only records Riemann's approximate counting formula with its \
    1 / (2 * π) coefficient explicitly left undecided on p. 215, and §38 (p. 215 / PDF p. 46) \
    applies the §33 coefficient-decay criterion directly to ξ as a function of x ^ 2 (with \
    α = 2 - ε, λ = 1 / 2 + ε) to conclude genus zero in x ^ 2 without an exponential factor. \
    Here riemannXi s = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 agrees with ξ(x) on all \
    of ℂ under s = 1 / 2 + I * x (and with s * (s - 1) * completedRiemannZeta s / 2 away from \
    {0, 1} by riemannXi_eq_mul_completedRiemannZeta, with symmetry riemannXi_one_sub : \
    riemannXi (1 - s) = riemannXi s), and is formalized directly in the s-variable via \
    completedRiemannZeta₀_order_one (ZetaFiniteOrder.lean) and hadamard_factorization_of_order \
    (HadamardFactorization.lean) at ρ = 1 (genus ⌊1⌋₊ = 1): riemannXi_entireOfOrderAtMost_one \
    proves EntireOfOrderAtMost 1 riemannXi; summable_riemannXi_divisorZeroIndex₀_norm_inv_sq \
    proves Summable (fun p : DivisorZeroIndex₀ riemannXi Set.univ => ‖p.val‖⁻¹ ^ 2) (citing \
    §36 eq. (51), p. 213); riemannXi_hadamard_factorization proves ∀ z : ℂ, riemannXi z = \
    (1 / 2 : ℂ) * Complex.exp (-completedRiemannZeta₀ 0 * z) * divisorCanonicalProduct 1 \
    riemannXi Set.univ z (citing §38, p. 215); and logDeriv_riemannXi_eq_tsum derives logDeriv \
    riemannXi z = -completedRiemannZeta₀ 0 + ∑' p : DivisorZeroIndex₀ riemannXi Set.univ, \
    (1 / (z - p.val) + 1 / p.val) for riemannXi z ≠ 0. Unlike Hadamard's own §38 genus-zero \
    proof (which uses the §33 Taylor-coefficient decay criterion directly in x ^ 2), connecting \
    the s-variable genus-1 product here back to Hadamard's x ^ 2 product proceeds by pairing \
    symmetric zeros ρ and 1 - ρ into factors in x ^ 2, where inverse-square summability makes \
    the pair exponential correction coefficients sum absolutely and ξ-symmetry (ξ(1 - s) = ξ(s)) \
    forces cancellation of the residual linear exponential (while in Lean the exponential \
    coefficient is pinned directly via riemannXi_zero = 1 / 2 and logDeriv_riemannXi_zero = \
    -completedRiemannZeta₀ 0). Corollary completedRiemannZeta₀_hadamard_factorization (proving \
    ∀ z : ℂ, completedRiemannZeta₀ z = completedRiemannZeta₀ 0 * Complex.exp (logDeriv \
    completedRiemannZeta₀ 0 * z) * divisorCanonicalProduct 1 completedRiemannZeta₀ Set.univ z \
    using completedRiemannZeta₀_entireOfOrderAtMost_one and completedRiemannZeta₀_zero_ne_zero) \
    is a companion result for Mathlib's additive pole-removal Λ₀ from the general finite-order \
    Hadamard factorization method and the modern Lean development \
    AlexKontorovich/PrimeNumberTheoremAnd (commit 471f10c8164d59ed782680c5cd5d884e632e43c9, \
    which gives existential polynomial prefactors whereas this formalization supplies explicit \
    prefactors), not a standalone theorem in Hadamard §§34–38."
