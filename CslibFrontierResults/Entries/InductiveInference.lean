/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.InductiveInference.Basic

/-! # Language identification in the limit -/

register_result "gold-superfinite-not-identifiable" where
  title := "Gold's theorem: no class with all finite languages and an infinite one is \
    identifiable from text"
  topic := "inductive inference"
  sources := [
    { paper := Gold1967,
      theorem := unverified,
      locator := "§8, \"Language identifiability\" (arbitrary text), Information and Control 10 \
        (1967), printed p. 460; construction in §9, pp. 460–461" }
  ]
  theorems := [Cslib.MachineLearning.InductiveInference.not_identifiable_of_finite_subsets]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent reviewer-codex-edemaine checked Gold1967 (§2, §3/Table I, \
    §8 p. 460, §9 pp. 460–461, Appendix I Theorem I.8 pp. 470–471) against \
    not_identifiable_of_finite_subsets, Identifiable, Identifies and Text.content in \
    https://github.com/cslib-community/cslib-frontier/pull/9108#pullrequestreview-6097542623."
  scope := "In §8 (\"Language identifiability\", p. 460), Gold states in unnumbered prose that \
    from arbitrary text the class of finite languages is ineffectively identifiable \"but every \
    proper superclass is not\". Ineffective learners, as in Gold's §8: any function from finite \
    sequences of presentations to conjectured languages rather than names. Texts may contain \
    pauses, which Gold's (§2, p. 450) do not. Strings form an arbitrary countable type rather than \
    words over a finite alphabet; the corollaries for regular and context-free languages are in \
    `CslibFrontier.MachineLearning.InductiveInference.FormalLanguages`. The general statement \
    assumes the class contains one infinite language and all of its finite subsets."
