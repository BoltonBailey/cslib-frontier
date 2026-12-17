/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.InductiveInference.Basic
import CslibFrontier.MachineLearning.InductiveInference.Informant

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

register_result "gold-informant-identifiable" where
  title := "Every countable class of languages is identifiable in the limit from informant"
  topic := "inductive inference"
  sources := [
    { paper := Gold1967,
      theorem := unverified,
      locator := "§8, \"Language identifiability\" (informant), Information and Control 10 \
        (1967), printed p. 460" }
  ]
  theorems := [Cslib.MachineLearning.InductiveInference.identifiableFromInformant_of_countable]
  review := .agentReviewed
  reviewNote := "Non-author agent reviewer-pro-6a8b-pr9111 checked Gold1967 (§2 pp. 448–451, \
    §8 p. 460; scan of Information and Control 10 (1967), 447–474, SHA-256 379f7a9e…78239) \
    against identifiableFromInformant_of_countable, Informant, Informant.IsFor, \
    InformantLearner, IdentifiesFromInformant, and IdentifiableFromInformant in \
    https://github.com/cslib-community/cslib-frontier/pull/9111 (at d0d3d1229c). An outside-\
    authoring-fleet delta source check at pullrequestreview-6385509949 compared Gold's arbitrary \
    informants and the nonempty-countable domain with head 29a33b894f64."
  scope := "In §8 (\"Language identifiability\", p. 460), Gold states in unnumbered prose that \
    from informant any countable class of languages is ineffectively identifiable in the limit \
    using identification by enumeration. Ineffective learners conjecturing languages rather than \
    names; arbitrary informant (§2, p. 450) over a nonempty countable type of strings. \
    Every target has an informant by Informant.exists_isFor. No effective \
    enumeration of the class or effective learner is required."
