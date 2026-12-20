/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.HadamardGrowth
import CslibFrontier.Foundations.Analysis.Complex.HadamardFactorization

/-!
# Collected results: finite-order Hadamard factorization
-/

register_result "hadamard-factorization" where
  title := "Hadamard factorization theorem for finite-order entire functions"
  topic := "complex analysis"
  sources := [
    { paper := Hadamard1893,
      theorem := "§1 eq. (1), §14 eq. (18), and Part II §§27–28, §§32–33 (finite-order \
        canonical-product factorization with genus ⌊ρ⌋ and polynomial exponent degree at most ⌊ρ⌋)",
      locator := "J. Math. Pures Appl. (4) 9 (1893), §1 eq. (1) p. 171 (PDF p. 2), §14 eq. (18) \
        pp. 187–188 (PDF pp. 18–19), Part II §27 p. 201 (PDF p. 32), §28 eq. (35) pp. 202–204 \
        (PDF pp. 33–35), §32 pp. 208–209 (PDF pp. 39–40), and §33 p. 209 (PDF p. 40)" }
  ]
  theorems := [
    Cslib.ForMathlib.Complex.hadamard_factorization_of_order
  ]
  corollaries := [
    Cslib.ForMathlib.Complex.hadamard_factorization_of_growth
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent source check (Gemini, not human review) passed on \
    the headline hadamard_factorization_of_order and EntireOfOrderAtMost by rev-comm-18686-r2 \
    (@SamuelSchlesinger) at commit a037f3d349e5f77f20223da60761f748b34c2faf on 2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18686#issuecomment-7874189995), and \
    a fresh outside-authoring-fleet independent agent source check (Gemini, not human review) by \
    rev-comm-18686-r3 (@SamuelSchlesinger) at commit cc11bac67795f5f343ae6876d0b7b6eae59439d5 \
    on 2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18686#issuecomment-7875615652) \
    confirmed that all Lean statements, definitions, and proofs in HadamardGrowth.lean and \
    HadamardFactorization.lean, sources[0].locator, and the theorems/corollaries placement pass \
    whole review (with Lean source files unchanged thereafter). Checked Hadamard1893 (NUMDAM \
    scan JMPA_1893_4_9__171_0, 46 pp., 2,163,207 bytes, SHA-256 \
    572bc10ad6861735733f3ab13c50e9321d584660088d49d0017b0a1d42c64312): §1 eq. (1) p. 171 (PDF \
    p. 2), §7 eq. (8) pp. 179–180 (PDF pp. 10–11), §§12–14 eqs. (17)–(18) pp. 186–188 (PDF \
    pp. 17–19), §27 p. 201 (PDF p. 32), §28 eq. (35) pp. 202–204 (PDF pp. 33–35), and §§31–33 \
    pp. 207–210 (PDF pp. 38–41). Verified nontrivial entire-function domain, unordered \
    DivisorZeroIndex₀ canonical product, origin-zero factor z ^ analyticOrderNatAt f 0, chosen \
    canonical-product genus Nat.floor ρ and polynomial degree bound P.degree ≤ Nat.floor ρ, \
    classification of hρ, hnot, and horder as (i)/(ii) assumptions, and accepted deviations \
    (ε-family and single-exponent growth bounds instead of Taylor decay, uniform ρ = 0, \
    unordered tprod, dyadic Cartan circle lower bound, and uniform chosen genus ⌊ρ⌋). Adapted \
    from AlexKontorovich/PrimeNumberTheoremAnd revision \
    471f10c8164d59ed782680c5cd5d884e632e43c9 (Apache-2.0, Copyright 2026 Matteo Cipollina)."
  scope := "For any nontrivial entire function f : ℂ → ℂ (∃ z, f z ≠ 0) satisfying \
    EntireOfOrderAtMost ρ f with 0 ≤ ρ (meaning Differentiable ℂ f and for every ε > 0 there \
    exists C > 0 with ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) for all z : ℂ), \
    hadamard_factorization_of_order establishes the existence of a polynomial P : Polynomial ℂ \
    with P.degree ≤ Nat.floor ρ such that f z = Complex.exp (P.eval z) * z ^ analyticOrderNatAt \
    f 0 * divisorCanonicalProduct (Nat.floor ρ) f Set.univ z for all z : ℂ. This uses the \
    midpoint exponent τ ∈ (ρ, ⌊ρ⌋₊ + 1) with Nat.floor τ = Nat.floor ρ. On printed p. 203 \
    (PDF p. 34, §28), Hadamard defines E + 1 via 'nous désignerons par E + 1 l'entier \
    immédiatement supérieur (et non égal) à λ' (whence E = ⌊λ⌋), ensuring convergence of \
    ∑ 1/ρ_p^{E+1} while noting that at integer λ the borderline reciprocal-power series \
    ∑ 1/ρ_p^λ requires direct study. Here three distinct quantities are kept separate: (1) the \
    chosen canonical-product genus m = ⌊ρ⌋ in divisorCanonicalProduct (Nat.floor ρ), fixed \
    uniformly; (2) the minimal genus of the zero product (smallest p : ℕ with ∑ ‖a_n‖⁻¹ ^ \
    (p + 1) < ∞), which can be < ⌊ρ⌋ (at integer λ = k, §28 p. 203 discusses convergence of \
    this borderline reciprocal-power sum); and (3) deg P, bounded separately by P.degree ≤ \
    Nat.floor ρ (for instance, Complex.exp at order ρ = 1 has an empty zero product with \
    minimal zero-product genus 0 and deg P = 1). By contrast, §33 (printed p. 209, PDF p. 40) \
    states the k - 1 or k (E or E + 1 for integer λ = E + 1 = k) alternatives for the genus of \
    the entire function, whose definition in §1 (printed p. 171, PDF p. 2) combines both the \
    primary factors and the degree of the exponential polynomial. The unordered product over \
    DivisorZeroIndex₀ f Set.univ is unconditional and replaces Hadamard's root-gap circle bound \
    in §§29–31 by 1D dyadic radial Cartan averaging in HadamardGrowth. Growth-bound form \
    hadamard_factorization_of_growth takes a fixed exponential radial-power bound \
    ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ); hadamard_factorization_of_order covers both finite \
    and countably infinite zero sets uniformly (callers may reindex via \
    divisorCanonicalProduct_eq_tprod_of_equiv or \
    divisorCanonicalProduct_eq_canonicalProduct_of_equiv, or shift center via \
    EntireOfOrderAtMost.comp_add_const)."
