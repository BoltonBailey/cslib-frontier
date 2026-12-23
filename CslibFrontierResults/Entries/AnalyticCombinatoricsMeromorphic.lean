/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Analytic.Pringsheim
import CslibFrontier.Foundations.Combinatorics.Analytic.MeromorphicTransfer
import CslibFrontier.Foundations.Combinatorics.Analytic.MeromorphicApplications

/-!
# Collected results: Pringsheim's theorem, exponential growth, and supercritical sequences

Checked registry entries for the Chapter IV–V complex-analytic foundations and supercritical
sequence asymptotics from Flajolet & Sedgewick, *Analytic Combinatorics* (Cambridge University
Press, 2009). Full `MeromorphicOn` Theorem IV.10 remains open under `#18163`.
-/

register_result "pringsheim" where
  title := "Pringsheim's theorem for nonnegative power series"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem IV.6 (Pringsheim's Theorem)",
      locator := "Section IV.3, printed p. 240 / AC.pdf PDF p. 254 (proof in Note IV.13, \
        printed pp. 240, 242 / PDF pp. 254, 256)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.pringsheim_no_analytic_continuation,
    Cslib.Combinatorics.Analytic.pringsheim_not_analyticAt
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against \
    FlajoletSedgewick2009 (https://ac.cs.princeton.edu/home/AC.pdf, 824 PDF pp., SHA-256 \
    0ea919997c052b567fad61407092f79d6ce9dd17934c7e9f124dcde3390d5584, offset +14: Section IV.3 \
    Theorem IV.6 printed p. 240 / PDF p. 254, Note IV.13 proof printed pp. 240, 242 / PDF pp. 254, \
    256). Checked pringsheim_no_analytic_continuation and pringsheim_not_analyticAt in \
    CslibFrontier.Foundations.Combinatorics.Analytic.Pringsheim: nonnegative real coefficients and \
    finite positive radius R match Theorem IV.6."
  scope := "For a nonnegative real sequence `a : ℕ → ℝ` (`∀ n, 0 ≤ a n`) whose complex scalar \
    power series `p = FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))` represents `f` on \
    `Metric.ball 0 R` with finite positive radius of convergence `p.radius = ENNReal.ofReal R` \
    (`0 < R` implied by `HasFPowerSeriesOnBall.r_pos`), `pringsheim_no_analytic_continuation` \
    proves that `f` admits no analytic continuation to any open disk `Metric.ball (R : ℂ) δ` \
    (`δ > 0`), and `pringsheim_not_analyticAt` specializes this to `¬ AnalyticAt ℂ f (R : ℂ)` \
    (using the shared recentered-coefficient lower bound `le_norm_changeOrigin_ofScalars` \
    documented in `Pringsheim.lean`)."

register_result "exponential-growth-formula" where
  title := "Exponential growth formula for analytic generating functions"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem IV.7 (Exponential Growth Formula)",
      locator := "Section IV.3, printed p. 244 / AC.pdf PDF p. 258 (Eq. (17) & Note IV.14, \
        printed p. 244 / PDF p. 258; Cauchy bound: Proposition IV.1 Eq. (18), printed p. 246 / \
        PDF p. 260)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.exponential_growth_formula,
    Cslib.Combinatorics.Analytic.exponential_growth_formula_of_nonneg
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.limsup_norm_coeff_rpow_eq_inv_radius,
    Cslib.Combinatorics.Analytic.norm_coeff_le_div_pow,
    Cslib.Combinatorics.Analytic.isBigO_coeff_inv_pow
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against \
    FlajoletSedgewick2009 (https://ac.cs.princeton.edu/home/AC.pdf, 824 PDF pp., SHA-256 \
    0ea919997c052b567fad61407092f79d6ce9dd17934c7e9f124dcde3390d5584, offset +14: Section IV.3 \
    Theorem IV.7, Eq. (17), and Note IV.14 printed p. 244 / PDF p. 258; Proposition IV.1 Eq. (18) \
    printed p. 246 / PDF p. 260). Checked exponential_growth_formula, \
    exponential_growth_formula_of_nonneg, and Cauchy coefficient corollaries in \
    CslibFrontier.Foundations.Combinatorics.Analytic.Pringsheim."
  scope := "`exponential_growth_formula` formalizes Theorem IV.7 for any function `f : ℂ → ℂ` \
    with Taylor series `p` at `0`: equating `p.radius` to the supremum radius `R > 0` of open \
    disks `Metric.eball 0 r` on which `f` admits an analytic continuation `g =ᶠ[𝓝 0] f`, it \
    proves `limsup (fun n => ‖p.coeff n‖ ^ (1 / (n : ℝ))) atTop = R⁻¹`. \
    `exponential_growth_formula_of_nonneg` combines this with Pringsheim's Theorem IV.6 for \
    nonnegative real Taylor coefficients `a n ≥ 0`: equating `p.radius` to the supremum radius \
    `R > 0` of positive-real analytic continuations (`∀ x ≥ 0, ENNReal.ofReal x < r → \
    AnalyticAt ℂ g (x : ℂ)`), it proves `limsup (fun n => a n ^ (1 / (n : ℝ))) atTop = R⁻¹`. \
    Both call `limsup_norm_coeff_rpow_eq_inv_radius` (real-valued Cauchy–Hadamard formula, \
    Eq. (17) & Note IV.14 on p. 244, proved over any `NontriviallyNormedField 𝕜` and \
    `NormedSpace 𝕜 E`). The remaining corollaries are derived complex-analytic coefficient \
    estimates: `norm_coeff_le_div_pow` proves the fixed-circle inequality \
    `‖p.coeff n‖ ≤ M / r ^ n` from `DiffContOnCl ℂ f (Metric.ball 0 r)` and a uniform bound `M` \
    on `Metric.sphere 0 r` (first bound of Proposition IV.1 Eq. (18), p. 246, omitting the \
    infimum over `r` and Eq. (19)), and `isBigO_coeff_inv_pow` deduces `p.coeff n = O(r⁻¹ ^ n)` \
    by compactness of `Metric.sphere 0 r`."

register_result "supercritical-sequence-asymptotics" where
  title := "Univariate coefficient asymptotics of the supercritical sequence schema"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009,
      theorem := "Theorem V.1 (Asymptotics of supercritical sequence), univariate coefficient part",
      locator := "Section V.2.2, Definition V.1 & Theorem V.1, printed pp. 294–295 / AC.pdf PDF \
        pp. 308–309 (contrast Daffodil Lemma: Section IV.6, Definition IV.5 & Lemma IV.1, \
        printed pp. 266–267 / PDF pp. 280–281; surjections application: Example IV.7 Eq. (32), \
        printed pp. 259–260 / PDF pp. 273–274 & Section V.2.3 Example V.1, printed p. 296 / \
        PDF p. 310)" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.supercritical_seq_isBigO,
    Cslib.Combinatorics.Analytic.supercritical_seq_isEquivalent
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.supercritical_seq_isBigO_of_ne_one,
    Cslib.Combinatorics.Analytic.orderedBell_div_factorial_isBigO,
    Cslib.Combinatorics.Analytic.orderedBell_div_factorial_isEquivalent
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against \
    FlajoletSedgewick2009 (https://ac.cs.princeton.edu/home/AC.pdf, 824 PDF pp., SHA-256 \
    0ea919997c052b567fad61407092f79d6ce9dd17934c7e9f124dcde3390d5584, offset +14: Section V.2.2 \
    Definition V.1 & Theorem V.1 printed pp. 294–295 / PDF pp. 308–309; Section IV.6 Definition \
    IV.5 & Lemma IV.1 printed pp. 266–267 / PDF pp. 280–281; Example IV.7 printed pp. 259–260 / \
    PDF pp. 273–274; Section V.2.3 Example V.1 printed p. 296 / PDF p. 310). Checked \
    supercritical_seq_isBigO and supercritical_seq_isEquivalent; scope discloses omitted bivariate \
    mean/variance and positive-root hypothesis."
  scope := "`supercritical_seq_isBigO` and `supercritical_seq_isEquivalent` formalize the \
    univariate coefficient expansion of Theorem V.1 (p. 294): for a power series `G` with \
    nonnegative real coefficients `g n ≥ 0` on `Metric.ball 0 R'`, a positive root `0 < ρ < R'` \
    with `G (ρ : ℂ) = 1`, and Definition V.1 aperiodicity `∀ ζ, ‖ζ‖ = 1 → (∀ n, g n ≠ 0 → \
    ζ ^ n = 1) → ζ = 1` (`gcd (Supp G) = 1`), the Taylor coefficients of `(1 - G(z))⁻¹` satisfy \
    `∃ r ∈ Ioo ρ R', p.coeff n - (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n = O(r⁻¹ ^ n)` and the `r`-free \
    asymptotic equivalence `p.coeff n ~ (ρ * deriv G ρ)⁻¹ * ρ⁻¹ ^ n`. Scope differences from \
    Theorem V.1: the positive root `ρ ∈ (0, R')` is taken as hypothesis rather than derived from \
    `G(ρ_G) > 1`, the combinatorial condition `G(0) = 0` of Definition V.1 is not needed and \
    omitted, and the bivariate mean `E_n(X)` and variance `V_n(X)` of the number of `G`-components \
    (pp. 294–295) are not formalized. Because `gcd (Supp G) ∣ gcd (Supp G - Supp G)`, the \
    support-gcd premise `gcd (Supp G) = 1` of Definition V.1 (p. 294) is strictly weaker than \
    shift-aperiodicity `gcd (Supp - Supp) = 1` of Definition IV.5 and Lemma IV.1 (\"Daffodil \
    Lemma\", pp. 266–267), and yields the correspondingly weaker internal conclusion `G z ≠ 1` on \
    `Metric.closedBall 0 ρ \\ {ρ}` rather than Lemma IV.1's strict modulus bound `‖G z‖ < G ‖z‖`. \
    Derived estimates and applications: `supercritical_seq_isBigO_of_ne_one` gives an `O(r⁻¹ ^ n)` \
    bound for any explicit zero-free radius `0 < r < R'`; in `MeromorphicApplications`, \
    `orderedBell_div_factorial_isBigO` and `orderedBell_div_factorial_isEquivalent` establish the \
    `O(r⁻¹ ^ n)` error for every `0 < r < √((log 2)² + (2π)²)` and `r`-free asymptotic equivalence \
    of the ordered Bell / surjection numbers (Example IV.7 Eq. (32), pp. 259–260; Example V.1, \
    p. 296)."
