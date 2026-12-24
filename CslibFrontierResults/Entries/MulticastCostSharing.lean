/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Cooperative.MulticastCostSharing.SingleLink

/-!
# Collected results: multicast cost sharing (NRTV Ch. 14, Exercise 14.4)
-/

register_result "multicast-sh-group-strategyproof" where
  title := "Group-strategyproofness of the Shapley multicast cost-sharing mechanism (SH)"
  topic := "mechanism design"
  sources := [
    { paper := FeigenbaumSchapiraShenker2007,
      theorem := "Exercise 14.4 (SH half)",
      locator := "Cambridge University Press 2007, Ch. 14, Exercises, printed p. 384 \
        (PDF p. 405)" },
    { paper := FeigenbaumPapadimitriouShenker2001,
      theorem := "Multicast tree model and SH mechanism definition",
      locator := "JCSS 63(1) (2001), §§2.1–2.2, pp. 24–26" }
  ]
  theorems := [
    Cslib.GameTheory.MulticastInstance.shMechanism_isGroupStrategyproof
  ]
  review := .recorded
  scope := "SH half of NRTV 2007 Exercise 14.4 (paired with multicast-mc-gsp-counterexample for \
    the MC half). For any finite rooted multicast tree MulticastInstance V A with nonnegative \
    edge costs (edgeCost_root = 0, 0 ≤ edgeCost v) and finite receiver type [Fintype A] \
    [DecidableEq A], shMechanism is the Moulin iterative-pruning mechanism of the closed-form \
    equal per-link Shapley scheme shShare (proved equal to toCostSharingGame.shapleyScheme in \
    shapleyScheme_share_eq_shShare and cross-monotone via submodularity of multicast tree costs \
    in toCostSharingGame_isSubmodular). shMechanism_isGroupStrategyproof establishes \
    CostSharingMechanism.IsGroupStrategyproof over all real valuation and misreport profiles \
    u, z : A → ℝ, which strictly implies no beneficial coalition deviation on the nonnegative \
    domain 0 ≤ u, 0 ≤ z. Feigenbaum–Papadimitriou–Shenker (JCSS 2001), §§2.1–2.2, pp. 24–26, \
    supplies the rooted-tree multicast model and SH/MC definitions. No communication or \
    running-time claim is made in this entry."

register_result "multicast-mc-gsp-counterexample" where
  title := "Nonnegative-domain coalition deviation refuting group-strategyproofness for Marginal \
    Cost multicast (MC)"
  topic := "mechanism design"
  sources := [
    { paper := FeigenbaumSchapiraShenker2007,
      theorem := "Exercise 14.4 (MC half)",
      locator := "Cambridge University Press 2007, Ch. 14, Exercises, printed p. 384 \
        (PDF p. 405)" },
    { paper := FeigenbaumPapadimitriouShenker2001,
      theorem := "Multicast tree model and MC mechanism definition",
      locator := "JCSS 63(1) (2001), §§2.1–2.2, pp. 24–26" }
  ]
  theorems := [
    Cslib.GameTheory.exists_beneficial_deviation_mcMechanism_singleLink
  ]
  corollaries := [
    Cslib.GameTheory.not_mcMechanism_isGroupStrategyproof_singleLink
  ]
  review := .recorded
  scope := "MC half of NRTV 2007 Exercise 14.4 (paired with multicast-sh-group-strategyproof for \
    the SH half). Exercise 14.4 asks for a counterexample showing that the Marginal Cost (Clarke \
    VCG) multicast mechanism MC is not group-strategyproof; Feigenbaum–Papadimitriou–Shenker \
    (JCSS 2001), §§2.1–2.2, pp. 24–26, supplies the rooted-tree multicast model and MC/SH \
    definitions, while the explicit single-link witness with equal valuations C / 3 and joint \
    bids 2 * C is a constructed solution in Lean. For any finite receiver type [Fintype A] \
    [DecidableEq A] with 2 ≤ Fintype.card A and positive link cost 0 < C on singleLinkMulticast \
    A C hC.le, exists_beneficial_deviation_mcMechanism_singleLink states the existence of \
    nonnegative true valuations u (∀ i, 0 ≤ u i), nonnegative misreports z (∀ i, 0 ≤ z i), and \
    a coalition S : Finset A such that under S.piecewise z u every member of S is weakly better \
    off and at least one member is strictly better off. The proof constructs a two-receiver \
    coalition S = {i₀, i₁} with true valuations C / 3 (0 outside S) jointly bidding 2 * C, where \
    both deviators receive truthful utility 0 and deviating utility C / 3 > 0 at VCG payment 0. \
    Corollary not_mcMechanism_isGroupStrategyproof_singleLink deduces the all-real negation \
    ¬ (singleLinkMulticast A C hC.le).mcMechanism.IsGroupStrategyproof via \
    CostSharingMechanism.isGroupStrategyproof_iff_not_beneficial. Boundary cases |A| ≤ 1 \
    (unilateral strategyproofness) and C = 0 (all nonnegative profiles served at payment 0) admit \
    no beneficial deviation. No communication or running-time claim is made in this entry."
