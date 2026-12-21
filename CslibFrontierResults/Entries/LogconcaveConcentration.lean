/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Convex.LogconcaveMoments
import CslibFrontier.Foundations.Analysis.Convex.LogconcaveConcentration

/-!
# Collected results: moment inequalities and level-set concentration for log-concave functions
-/

register_result "lovasz-vempala-logconcave-moments" where
  title := "Halfline moment log-convexity and 1D isotropic bounds for log-concave functions"
  topic := "probability"
  sources := [
    { paper := LovaszVempala2007,
      theorem := "Lemmas 5.3 and 5.5",
      locator := "Author-hosted March 2005 full-version PDF (logcon.pdf, SHA-256 8431f0d9), \
        §5.2 pp. 14–17" }
  ]
  theorems := [
    Cslib.ForMathlib.Convex.moment_sq_le,
    Cslib.ForMathlib.Convex.moment_antitone_sq_le,
    Cslib.ForMathlib.Convex.moment_factorial_logconcave,
    Cslib.ForMathlib.Convex.zero_mul_moment_one_le,
    Cslib.ForMathlib.Convex.le_one_of_isotropic,
    Cslib.ForMathlib.Convex.one_div_eight_le_of_isotropic
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (agent review, not human review) by \
    codex-edemaine-source-19010 (@edemaine) at 15bcf23dbc74ad325678a9518b4630a811686b8d \
    (unchanged statements carried forward to 3d878d37827dfe1f43099c20a798ca469df55e17 per \
    codex-edemaine-logconcave-19010 and unchanged across upstream/main merge dfa9d856a69f) \
    against LovaszVempala2007 (author-hosted March 2005 full version PDF, logcon.pdf, SHA-256 \
    8431f0d965c2c63b320caab6532a177826b6e1c26fceafd0287debcc48e18a4f, §5.2 pp. 14–17); \
    https://github.com/cslib-community/cslib-frontier/pull/19010#pullrequestreview-6428561934."
  scope := "Halfline moment inequalities and 1D isotropic pointwise bounds building on \
    IsLogconcave in CslibFrontier/Foundations/Analysis/Convex/Logconcave.lean. \
    Cslib.ForMathlib.Convex.moment g n = ∫ t in Set.Ioi 0, t ^ n * g t (§5.2, p. 14). \
    moment_sq_le proves moment g (n + 1) ^ 2 ≤ moment g n * moment g (n + 2) for nonnegative g \
    on (0, ∞) assuming weighted integrability IntegrableOn (fun t => t ^ n * g t) (Set.Ioi 0) \
    and IntegrableOn (fun t => t ^ (n + 2) * g t) (Set.Ioi 0) (generalizing the rapid-decay \
    assumption of Lemma 5.3(a), pp. 14–15). \
    moment_antitone_sq_le proves log-convexity of the shifted sequence M'_0 = g 0, \
    M'_{j + 1} = (j + 1) * moment g j for antitone g on [0, ∞) assuming \
    IntegrableOn (fun t => t ^ (n + 1) * g t) (Set.Ioi 0), deriving nonnegativity on [0, ∞) \
    internally without differentiability (generalizing rapid decay in Lemma 5.3(b), pp. 14–15). \
    moment_factorial_logconcave proves (n + 1) * moment g n * moment g (n + 2) ≤ \
    (n + 2) * moment g (n + 1) ^ 2 assuming only IsLogconcave ((Set.Ioi 0).indicator g) and \
    IntegrableOn g (Set.Ioi 0) (Lemma 5.3(c), pp. 15–16). \
    zero_mul_moment_one_le proves g 0 * moment g 1 ≤ moment g 0 ^ 2 assuming \
    IsLogconcave ((Set.Ici 0).indicator g) and IntegrableOn g (Set.Ioi 0) (Lemma 5.3(d), \
    pp. 15–16). \
    For mean-zero 1D integrable log-concave densities (∫ g = 1, ∫ x * g x = 0), \
    le_one_of_isotropic proves g x ≤ 1 under the weakened second-moment hypothesis \
    1 ≤ ∫ x, x ^ 2 * g x (Lemma 5.5(a), p. 17) and one_div_eight_le_of_isotropic proves \
    1 / 8 ≤ g 0 under ∫ x, x ^ 2 * g x ≤ 1 (Lemma 5.5(b), p. 17)."

register_result "lovasz-vempala-logconcave-concentration" where
  title := "Superlevel volume scaling and sublevel measure concentration for log-concave functions"
  topic := "probability"
  sources := [
    { paper := LovaszVempala2007,
      theorem := "Lemmas 5.6(a), 5.16, and 5.19",
      locator := "Author-hosted March 2005 full-version PDF (logcon.pdf, SHA-256 8431f0d9), \
        §5.2 pp. 18–19 and §5.4 pp. 27–28, 30" }
  ]
  theorems := [
    Cslib.ForMathlib.Convex.setIntegral_le_div_sSup_mul,
    Cslib.ForMathlib.Convex.measure_superlevel_le,
    Cslib.ForMathlib.Convex.setIntegral_sublevel_exp_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (agent review, not human review) by \
    codex-edemaine-source-19010 (@edemaine) at 15bcf23dbc74ad325678a9518b4630a811686b8d \
    (unchanged statements carried forward to 3d878d37827dfe1f43099c20a798ca469df55e17 per \
    codex-edemaine-logconcave-19010 and unchanged across upstream/main merge dfa9d856a69f) \
    against LovaszVempala2007 (author-hosted March 2005 full version PDF, logcon.pdf, SHA-256 \
    8431f0d965c2c63b320caab6532a177826b6e1c26fceafd0287debcc48e18a4f, §5.2 pp. 18–19 and \
    §5.4 pp. 27–28, 30); \
    https://github.com/cslib-community/cslib-frontier/pull/19010#pullrequestreview-6428561934."
  scope := "1D sublevel tail bound and finite-dimensional superlevel volume and measure \
    concentration building on IsLogconcave in \
    CslibFrontier/Foundations/Analysis/Convex/Logconcave.lean. \
    setIntegral_le_div_sSup_mul proves ∫ x in {x | g x ≤ c}, g x ≤ c / sSup (Set.range g) * \
    ∫ x, g x for integrable log-concave g : ℝ → ℝ and c ≥ 0 (Lemma 5.6(a), pp. 18–19; Lemma 5.6(b) \
    is not formalized here). \
    On an arbitrary finite-dimensional real normed space E with additive Haar measure μ, \
    measure_superlevel_le proves μ {x | s ≤ f x} ≤ ENNReal.ofReal \
    ((Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E) * μ {x | t ≤ f x} for \
    0 < s < t < M := sSup (Set.range f) when BddAbove (Set.range f) (Lemma 5.19, p. 30), and \
    assuming [Nontrivial E], Integrable f μ, ∫ f ∂μ = 1, and β ≥ 2, setIntegral_sublevel_exp_le \
    proves ∫ x in {x | f x ≤ Real.exp (-β * ((n : ℝ) - 1)) * M}, f x ∂μ ≤ \
    (Real.exp (1 - β) * β) ^ (n - 1) with n = Module.finrank ℝ E (Lemma 5.16, pp. 27–28)."
