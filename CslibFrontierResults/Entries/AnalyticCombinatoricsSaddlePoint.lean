/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Analytic.SaddlePoint
import CslibFrontier.Foundations.Combinatorics.Analytic.SaddlePointApplications

/-!
# Collected results: Saddle-point bounds, Hayman admissibility, and applications

Checked registry entries for the Chapter IV and Chapter VIII saddle-point bounds, Hayman
admissibility theorem, and classical entire-function applications from Flajolet & Sedgewick,
*Analytic Combinatorics* (Cambridge University Press, 2009).
-/

register_result "saddle-point-bound" where
  title := "Saddle-point upper bounds for nonnegative generating functions"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Proposition IV.1 Eq. (19) (Nonnegative saddle-point bounds)",
      locator := "Section IV.3, Proposition IV.1 Eq. (19), printed p. 246" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.saddlePoint_bound,
    Cslib.Combinatorics.Analytic.saddlePoint_bound_sInf
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) passed in \
    https://github.com/cslib-community/cslib-frontier/pull/18201#issuecomment-7865794470 \
    (Flajolet & Sedgewick, CUP 2009, Section IV.3, Proposition IV.1 Eq. (19), p. 246)."
  scope := "For any nonnegative real sequence `a : ℕ → ℝ` (`∀ k, 0 ≤ a k`) whose complex scalar \
    power series represents `f` on `Metric.eball 0 R` (`0 < R ≤ ∞`), `saddlePoint_bound` proves \
    `a n ≤ (f r).re / r ^ n` for every `0 < r` with `ENNReal.ofReal r < R`, and \
    `saddlePoint_bound_sInf` takes the infimum over all such `r` (Eq. (19), p. 246). This covers \
    the nonnegative specialization of Proposition IV.1 and the inequality of Corollary VIII.1 \
    Eq. (10) (p. 549); the general complex-modulus bound Eq. (18) (p. 246) and existence of the \
    exact minimizer for arbitrary non-polynomial functions with `G(R⁻) = +∞` are not part of \
    this entry."

register_result "hayman-saddle-point-theorem" where
  title := "Hayman's saddle-point asymptotic theorem for H-admissible functions"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Definition VIII.1 (Hayman-admissibility) and Theorem VIII.4 (Coefficients of \
        admissible functions)",
      locator := "Section VIII.5.1, Eq. (47)–(48) (p. 564), Definition VIII.1 & Theorem VIII.4 \
        Eq. (49)–(51), printed pp. 565–566" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.hayman_isEquivalent,
    Cslib.Combinatorics.Analytic.HaymanAdmissible.exists_saddlePoint_seq
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.inv_factorial_isEquivalent
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) passed in \
    https://github.com/cslib-community/cslib-frontier/pull/18201#issuecomment-7865794470 \
    (Flajolet & Sedgewick, CUP 2009, Section VIII.5.1 pp. 564–566 and Section VIII.3 \
    pp. 555–557)."
  scope := "Formalizes Hayman admissibility (`IsHaymanAdmissibleWith` / `HaymanAdmissible`) for \
    complex functions analytic on `Metric.eball 0 ρ` (`0 < ρ ≤ ∞`), real and strictly positive \
    on `(R₀, ρ)`, satisfying the capture (`H1`), uniform locality (`H2`), and uniform decay \
    (`H3`, closed to `|θ| ≤ π`) conditions of Definition VIII.1 (p. 565) with auxiliary functions \
    `haymanA` and `haymanB` (Eq. (47)–(48), p. 564). `exists_saddlePoint_seq` proves eventual \
    existence, uniqueness on `(R₁, ρ)`, and convergence `ζ n → ρ⁻` of the root of `a(ζ) = n` \
    (Eq. (49)), and `hayman_isEquivalent` proves `p.coeff n ~ f (ζ n) / ((ζ n)^n √(2π b(ζ n)))` \
    (Eq. (50)) via the Cauchy polar integral split (`coeff_eq_polar_integral`, Eq. (51)). The \
    corollary `inv_factorial_isEquivalent` proves `HaymanAdmissible Complex.exp ⊤` and derives \
    the leading-term Stirling inverse-factorial asymptotic `(1 / n! : ℝ) ~ e^n / (n^n √(2πn))` \
    (Example VIII.3, pp. 555–557; Proposition VIII.1 leading term, p. 557, omitting the higher \
    `1 / n` expansion terms). Boltzmann local Gaussian estimates (Proposition VIII.5, p. 567) \
    and closure theorems (Theorem VIII.5, p. 568) are not part of this entry."

register_result "involution-saddle-point-asymptotics" where
  title := "Saddle-point asymptotics for involutions via Hayman admissibility"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Example II.13 Eq. (40), Figure VIII.6, Section VIII.5.1, and Proposition VIII.2 \
        Eq. (38) leading term (Involutions)",
      locator := "Section II.4.1, Example II.13 Eq. (40) (p. 122); Section VIII.4, Figure VIII.6 \
        (p. 559) & Proposition VIII.2 Eq. (38) leading term (pp. 558–560); Section VIII.5.1 \
        (p. 565)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.involution_div_factorial_isEquivalent
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_involutionEGF,
    Cslib.Combinatorics.Analytic.involutionCount_isEquivalent
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) passed in \
    https://github.com/cslib-community/cslib-frontier/pull/18201#issuecomment-7865794470 \
    (Flajolet & Sedgewick, CUP 2009, Section II.4.1 p. 122, Section VIII.4 pp. 558–560, and \
    Section VIII.5.1 p. 565)."
  scope := "Defines `involutionCount n` as the cardinality of `{σ : Equiv.Perm (Fin n) // \
    σ * σ = 1}`, proves the combinatorial recurrence `I_{n+2} = I_{n+1} + (n + 1) I_n` and \
    derives the exact Taylor expansion `exp (z + z^2 / 2) = ∑ (I_n / n!) z^n` \
    (`hasFPowerSeriesOnBall_involutionEGF`, Example II.13 Eq. (40), p. 122), proves \
    `HaymanAdmissible involutionEGF ⊤` (Section VIII.5.1, p. 565), and derives from \
    `hayman_isEquivalent` the leading-term asymptotic equivalence \
    `I_n / n! ~ (e^{-1/4} / (2 √(π n))) n^{-n/2} e^{n/2 + √n}` \
    (`involution_div_factorial_isEquivalent`, Figure VIII.6 p. 559, Section VIII.5.1 p. 565, \
    and Proposition VIII.2 Eq. (38) leading term p. 560). Combining \
    that with `inv_factorial_isEquivalent` (Proposition VIII.1 leading term, p. 557) yields \
    the classical Chowla–Herstein–Moore count asymptotic \
    `I_n ~ (e^{-1/4} / √2) n^{n/2} e^{-n/2 + √n}` (`involutionCount_isEquivalent`). The \
    explicit `O(n^{-1/5})` relative error rate stated in Eq. (38) is not formalized here."
