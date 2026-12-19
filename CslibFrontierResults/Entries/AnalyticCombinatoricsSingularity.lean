/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Analytic.SingularityAnalysis
import CslibFrontier.Foundations.Combinatorics.Analytic.SingularityApplications

/-! # Singularity analysis and Flajolet–Odlyzko transfer theorems -/

register_result "flajolet-sedgewick-standard-scale" where
  title := "Standard algebraic singularity scale asymptotics"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009, theorem := "Theorem VI.1",
      locator := "Chapter VI, Section VI.2, Theorem VI.1, p. 381" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.standardScale_isEquivalent
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check by \
    reviewer-codex-edemaine-18188-source at commit 30bc1ab27304cd4ceb32ff4f4fa5426a3b6744a7 on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18188#pullrequestreview-6420014614), \
    alongside non-author review by schoppmp-rev-18188-r2 on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18188#pullrequestreview-6419932949); \
    not human review. Verified against the authors' CUP 2009 PDF (page header \
    `book — 2008/10/3 — 16:05`, https://ac.cs.princeton.edu/home/AC.pdf#page=395, printed \
    p. 381): checked `standardScale_isEquivalent` and the Taylor coefficient identification of \
    `Ring.choose` for `(1 - z) ^ (-α)` against the leading term of Theorem VI.1 for complex \
    `α` outside the nonpositive integers."
  scope := "Formalizes the leading-term asymptotic equivalence for the standard algebraic scale \
    (1 - z) ^ (-α): for every α ∈ ℂ \\ {0, -1, -2, …}, the n-th Taylor coefficient \
    Ring.choose (α + n - 1) n satisfies Ring.choose (α + n - 1) n ~ n ^ (α - 1) / Γ(α) as \
    n → ∞. The full descending standard-scale expansion in powers of 1 / n, the logarithmic \
    standard scale (Theorem VI.2), logarithmic transfer, and multiple-singularity results remain \
    open in #18163."

register_result "flajolet-odlyzko-transfer" where
  title := "Flajolet–Odlyzko Big-O and little-o transfer theorems"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009, theorem := "Theorem VI.3 (i)-(ii)",
      locator := "Chapter VI, Section VI.3, Theorem VI.3, p. 390" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.singularity_transfer_isBigO,
    Cslib.Combinatorics.Analytic.singularity_transfer_isLittleO
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check by \
    reviewer-codex-edemaine-18188-source at commit 30bc1ab27304cd4ceb32ff4f4fa5426a3b6744a7 on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18188#pullrequestreview-6420014614), \
    alongside non-author review by schoppmp-rev-18188-r2 on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18188#pullrequestreview-6419932949); \
    not human review. Verified against the authors' CUP 2009 PDF (page header \
    `book — 2008/10/3 — 16:05`, https://ac.cs.princeton.edu/home/AC.pdf#page=395, printed \
    pp. 389–390): checked `deltaDomain`, `singularity_transfer_isBigO`, and \
    `singularity_transfer_isLittleO` against Definition VI.1 (p. 389) and the `β = 0` algebraic \
    restriction of Theorem VI.3 (i)–(ii) (p. 390), including the real-power norm bound for real \
    `α` and passing to a narrower positive-angle Δ-domain."
  scope := "Formalizes the Big-O and little-o Flajolet–Odlyzko transfer theorems on the \
    algebraic scale (β = 0, without logarithmic factors) for functions holomorphic on a Δ-domain \
    deltaDomain R φ (Section VI.3, Definition VI.1, p. 389) with 1 < R and φ < π / 2: if \
    f z = O(‖1 - z‖ ^ (-α)) (respectively o(‖1 - z‖ ^ (-α))) as z → 1 within deltaDomain R φ, \
    then its Taylor coefficients at 0 satisfy p.coeff n = O(n ^ (α - 1)) (respectively \
    o(n ^ (α - 1))) as n → ∞. The lower-angle bound 0 < φ from Definition VI.1 is relaxed to \
    φ < π / 2 since deltaDomain R (max φ (π / 4)) ⊆ deltaDomain R φ. The logarithmic scale \
    (log (1 / (1 - z))) ^ β (β ≠ 0), iterated logarithms, full standard-scale expansion, and \
    multiple-singularity results remain open in #18163."

register_result "flajolet-odlyzko-dominant-singularity-transfer" where
  title := "Flajolet–Odlyzko dominant-singularity transfer theorem"
  topic := "combinatorics"
  sources := [
    { paper := FlajoletSedgewick2009, theorem := "Corollary VI.1",
      locator := "Chapter VI, Section VI.3, Corollary VI.1, p. 392" }
  ]
  theorems := [
    Cslib.Combinatorics.Analytic.singularity_transfer_isEquivalent
  ]
  corollaries := [
    Cslib.Combinatorics.Analytic.centralBinom_isEquivalent,
    Cslib.Combinatorics.Analytic.catalan_isEquivalent
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet primary-source check by \
    reviewer-codex-edemaine-18188-source at commit 30bc1ab27304cd4ceb32ff4f4fa5426a3b6744a7 on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18188#pullrequestreview-6420014614), \
    alongside non-author review by schoppmp-rev-18188-r2 on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18188#pullrequestreview-6419932949); \
    not human review. Verified against the authors' CUP 2009 PDF (page header \
    `book — 2008/10/3 — 16:05`, https://ac.cs.princeton.edu/home/AC.pdf#page=395, printed \
    pp. 67, 377, 384, 388, 392–393): confirmed `singularity_transfer_isEquivalent` matches \
    Corollary VI.1 (p. 392) scaled to `ρ ≠ 0` and multiplied by `c` (handling `c = 0` via \
    eventual vanishing and analytic continuation), and verified the central binomial \
    (`ρ = 1/4`, `α = 1/2`; p. 377 Eq. (1), p. 388 Fig. VI.5) and Catalan \
    (`catalanGF z - 2`, `α = -1/2`, `c = -2`; p. 67 Ex. I.13, p. 384 Fig. VI.3, p. 388 \
    Fig. VI.5) applications."
  scope := "Formalizes the exact equivalence endpoint Corollary VI.1 (Section VI.3, p. 392) \
    scaled to ρ ≠ 0 and multiplied by an arbitrary c ∈ ℂ: if f is holomorphic on the scaled \
    Δ-domain (ρ * ·) '' deltaDomain R φ (1 < R, φ < π / 2) and f z ~ c * (1 - z / ρ) ^ (-α) as \
    z → ρ within that domain with α ∈ ℂ \\ {0, -1, -2, …}, then its Taylor coefficients at 0 \
    satisfy p.coeff n ~ c * ρ⁻¹ ^ n * (n ^ (α - 1) / Γ(α)) as n → ∞. As context for the wider \
    single-singularity objective, Theorem VI.4 (Section VI.4, p. 393) treats finite singular \
    linear combinations σ with O-remainders; this entry covers only the single algebraic \
    equivalence case and explicitly leaves multi-term linear combinations σ and O-remainders \
    out. Corollaries apply this theorem to central binomial coefficients ((2 * n).choose n ~ \
    4 ^ n / √(π * n), Section VI.1, Eq. (1), p. 377 and Section VI.2, Figure VI.5, p. 388) and \
    Catalan numbers (catalan n ~ 4 ^ n / (√π * n ^ (3 / 2)), OGF in Section I.5, Example I.13, \
    p. 67; asymptotics in Section VI.2, Figure VI.3, p. 384 and Figure VI.5, p. 388). Full \
    standard-scale expansions, logarithmic transfer, and multiple-singularity results \
    (Theorem VI.5) remain open in #18163."
