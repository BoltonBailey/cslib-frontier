/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.PrivateSQ

/-!
# Collected results: information-theoretic private statistical query simulation
-/

register_result "private-sq-simulation" where
  title := "Information-theoretic pure-DP statistical query simulation on disjoint blocks"
  topic := "differential privacy"
  original := true
  sources := []
  theorems := [
    Cslib.Privacy.privateSimulateLearner_dp_and_accuracy,
    Cslib.Privacy.privateSimulateLearner_dp_and_accuracy_of_sampleSize,
    Cslib.Privacy.privateSimulateLearner_dp_and_accuracy_realizable,
    Cslib.Privacy.privateSimulateLearner_dp_and_accuracy_realizable_of_sampleSize
  ]
  corollaries := [
    Cslib.Privacy.differentiallyPrivate_privateSimulateLearner,
    Cslib.Privacy.differentiallyPrivateWithValidBudget_privateSimulateLearner,
    Cslib.Privacy.toOuterMeasure_lt_disagreement_privateSimulate_le,
    Cslib.Privacy.privateSimulateLearner_error_bound,
    Cslib.Privacy.privateSimulateLearner_error_bound_realizable
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author separate-context agent 6-point check (not human review) \
    by up-src-20936 on 2026-12-22 at commit ea6eb81ec1baf645d135b9577662bd2c2331046e against \
    Vadhan2016 (August 9, 2016 tutorial manuscript PDF, SHA-256 \
    f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692; §8.1 Defs. 8.1–8.2 printed \
    p. 67 / PDF p. 68 and §8.2 Thm. 8.4 printed p. 68 / PDF p. 69), verifying independent \
    formulation framing (original := true, sources := [], Thm. 8.4 computational efficiency left \
    open), worst-case HammingAdjacent pure DP, exact PMF.iid (discreteLaplace (1 / ε_dp) _) \
    sampling, same-mechanism coupling across all 4 registered theorems and 5 corollaries \
    (including fixed-D and distribution-free IsRPACLearnerFor witnesses), Bool and (Fin 3 → Bool) \
    non-vacuity witnesses, standard axioms only, and manual/sources.md (#vadhan2016) (6-point \
    check PASS; https://github.com/cslib-community/cslib-frontier/pull/20936)."
  scope := "Independent finite-sample, information-theoretic formulation (original := true, \
    sources := []) inspired by Vadhan (2016) §8.2 (August 9, 2016 tutorial manuscript, printed \
    p. 68 / PDF p. 69, SHA-256 f5faee4d46634b9b9ca6c7c655f773ce428fc393ed485d53e4dabfd96da5b692) \
    and Blum–Dwork–McSherry–Nissim (2005; paywalled/not inspected directly). Does NOT formalize \
    Vadhan Theorem 8.4, which asserts polynomial-time computational efficiency; running time and \
    exact discrete-Laplace sampling cost are not modelled and Theorem 8.4 remains open. For any \
    adaptive SQ learner A : StatisticalQuery.Algorithm X making at most q queries of range [-1, 1] \
    and tolerance τ ≥ 0 on a finite measurable domain X with measurable singletons, the single \
    named mechanism privateSimulateLearner A q m hε_dp (answering each query on a fresh disjoint \
    m-example block via quantized sum ⌊(∑ φ) / 2⌋ plus discreteLaplace (1 / ε_dp)) is proved \
    simultaneously pure (ε_dp, 0)-DP (DifferentiallyPrivateWithValidBudget over all worst-case \
    HammingAdjacent samples, with zero q-factor composition loss) and (ε_err, δ_conf)-accurate \
    both over realizable D C (for fixed-D SQ learners) and distribution-freely over all of \
    realizableDistributions C (for distribution-free SQ learners ∀ D : PMF X, \
    Learns A D C τ ε_err), with explicit Fubini bridge to the IsRPACLearnerFor witness \
    (PMF.iid (discreteLaplace (1 / ε_dp) _) q, privateSimulateLearnerDet) in both settings."
