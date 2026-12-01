/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Reputation.SequentialPeerPrediction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked tests for general-scoring-rule and sequential peer prediction

Module-client checks exercising `CslibFrontier.GameTheory.Reputation.SequentialPeerPrediction`:

1. General strictly proper scoring-rule Proposition 1 instantiated on `asymmetricBinaryModel` for
   `quadraticScore`, `brierScore`, `sphericalScore`, and `logScore`, plus exact ex-post budget
   balance and strict Bayes–Nash truthfulness on `Fin 3` (`r i = i + 1`, `b = Equiv.addRight 1`)
   and effort elicitation (`c = 1 / 10`).
2. Exercise 27.6 (`j ≠ r(i)`) concrete 3-rater witnesses on `Fin 3` (`i = 1`, observed predecessor
   `j = 0`, unobserved reference `r 1 = 2 ≠ 0`) confirming that:
   - in the simultaneous game, truthful reporting is a strict Bayes–Nash equilibrium on
     `asymmetricBinaryModel`;
   - once rater `1` observes rater `0`'s report `0` (`h`), static `logPeerTransfer` (Eq. 27.2)
     and static `quadraticScore` both strictly reward lying (`0` over truthful `1`)!
3. §27.4.2 history-conditioned sequential peer prediction on the *exact same* 3-rater instance
   and history (`obs 1 = {0}`, `r 1 = 2`, `h 0 = 0`, private signal `1`):
   `sequentialScoringTransfer` with both `logScore` and `quadraticScore` restores strict optimality
   of truthful reporting `1` over `0` (and likewise for every history and signal, via
   `updateByObs_stochasticallyRelevant_of_fin2`).
4. Budget-balanced sequential peer prediction on `Fin 4` (with `obs i = Finset.Iio i` for early
   raters or disjoint independent balancing partner `b i` with `b i ≠ i`, `r (b i) ≠ i`,
   `i ∉ obs (b i)`): exact ex-post budget sum `0` and strict sequential truthfulness.
5. Empty-history boundary check (`updateByObs_empty_peerPosterior`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.SequentialPeerPrediction

open Cslib.GameTheory.Reputation Cslib.GameTheory.PredictionMarket Finset

/-! ### 1. General strictly proper scoring rules (Proposition 1, effort, budget balance) -/

example :
    let r : Fin 3 → Fin 3 := fun i => i + 1
    let b : Fin 3 ≃ Fin 3 := Equiv.addRight 1
    asymmetricBinaryModel.IsStrictBayesNashReporting
      (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
      (PeerPredictionModel.truthfulStrategy (Fin 3)) ∧
    asymmetricBinaryModel.IsStrictBayesNashReporting
      (asymmetricBinaryModel.scoringPeerTransfer (brierScore (Fin 2)) r)
      (PeerPredictionModel.truthfulStrategy (Fin 3)) ∧
    asymmetricBinaryModel.IsStrictBayesNashReporting
      (asymmetricBinaryModel.scoringPeerTransfer (sphericalScore (Fin 2)) r)
      (PeerPredictionModel.truthfulStrategy (Fin 3)) ∧
    asymmetricBinaryModel.IsStrictBayesNashReporting
      (asymmetricBinaryModel.scoringPeerTransfer (logScore (Fin 2)) r)
      (PeerPredictionModel.truthfulStrategy (Fin 3)) ∧
    (∀ x : Fin 3 → Fin 2,
      ∑ i : Fin 3,
        asymmetricBinaryModel.balancedScoringPeerTransfer (quadraticScore (Fin 2)) r b x i = 0) ∧
    asymmetricBinaryModel.IsStrictBayesNashReporting
      (asymmetricBinaryModel.balancedScoringPeerTransfer (quadraticScore (Fin 2)) r b)
      (PeerPredictionModel.truthfulStrategy (Fin 3)) := by
  have hsub : openProbSimplex (Fin 2) ⊆ probSimplex (Fin 2) := fun _ hp => hp.1
  have hr : ∀ i : Fin 3, i + 1 ≠ i := fun i => by fin_cases i <;> decide
  have hb : ∀ i : Fin 3, (Equiv.addRight (1 : Fin 3)) i ≠ i := fun i => by fin_cases i <;> decide
  have hrb : ∀ i : Fin 3, ((Equiv.addRight (1 : Fin 3)) i) + 1 ≠ i :=
    fun i => by fin_cases i <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact asymmetricBinaryModel.truthful_isStrictBayesNash_scoringPeerTransfer
      (isStrictlyProper_quadraticScore.mono hsub) hr asymmetricBinaryModel_stochasticallyRelevant
  · exact asymmetricBinaryModel.truthful_isStrictBayesNash_scoringPeerTransfer
      (isStrictlyProper_brierScore.mono hsub) hr asymmetricBinaryModel_stochasticallyRelevant
  · exact asymmetricBinaryModel.truthful_isStrictBayesNash_scoringPeerTransfer
      (isStrictlyProper_sphericalScore.mono hsub) hr asymmetricBinaryModel_stochasticallyRelevant
  · exact asymmetricBinaryModel.truthful_isStrictBayesNash_scoringPeerTransfer
      isStrictlyProperOn_logScore hr asymmetricBinaryModel_stochasticallyRelevant
  · exact fun x => asymmetricBinaryModel.sum_balancedScoringPeerTransfer_eq_zero _ _ _ x
  · exact asymmetricBinaryModel.truthful_isStrictBayesNash_balancedScoringPeerTransfer
      (isStrictlyProper_quadraticScore.mono hsub) hr hb hrb
      asymmetricBinaryModel_stochasticallyRelevant

/-- Effort elicitation + ex-post nonnegativity instantiated for `quadraticScore` (`c = 1 / 10`). -/
example :
    ∃ α β : ℝ, 0 < α ∧
      (∀ s₀ : Fin 2,
        ∑ s : Fin 2, asymmetricBinaryModel.signalProb s *
          ((quadraticScore (Fin 2)).affine α fun _ => β).expectedScore
            (asymmetricBinaryModel.peerPosterior s) (asymmetricBinaryModel.peerPosterior s₀) <
        (∑ s : Fin 2, asymmetricBinaryModel.signalProb s *
          ((quadraticScore (Fin 2)).affine α fun _ => β).expectedScore
            (asymmetricBinaryModel.peerPosterior s)
            (asymmetricBinaryModel.peerPosterior s)) - 1 / 10) ∧
      ∀ (r : Fin 3 → Fin 3) (x : Fin 3 → Fin 2) (i : Fin 3),
        0 ≤ asymmetricBinaryModel.scoringPeerTransfer
          ((quadraticScore (Fin 2)).affine α fun _ => β) r x i := by
  have hsub : openProbSimplex (Fin 2) ⊆ probSimplex (Fin 2) := fun _ hp => hp.1
  obtain ⟨α, β, hα, heff, hexp⟩ := asymmetricBinaryModel.exists_affine_effort_incentive_scoring
    (isStrictlyProper_quadraticScore.mono hsub) asymmetricBinaryModel_stochasticallyRelevant
    (c := 1 / 10) (by norm_num)
  exact ⟨α, β, hα, heff, fun r x i => hexp r x i⟩

/-! ### 2. Exercise 27.6 (`j ≠ r(i)`) vs. §27.4.2 history-conditioned restoration -/

/-- On `Fin 3` with rater `i = 1`, observed earlier rater `j = 0`, and unobserved reference rater
`r 1 = 2` (so `j ≠ r 1`), when `h 0 = 0` (`h`) and rater `1`'s private signal is `1` (`l`):
1. Under the static Eq. `(27.2)` logarithmic transfer (`α = 1, β = 0`), misreporting `0` strictly
   beats honest reporting `1` (Exercise 27.6).
2. Under the static quadratic scoring rule, misreporting `0` likewise strictly beats honest
   reporting `1`.
3. Under the history-conditioned sequential scoring transfer (§27.4.2, p. 688) with *either*
   `logScore` or `quadraticScore`, honest reporting `1` strictly beats misreporting `0`. -/
example :
    let r : Fin 3 → Fin 3 := fun k => k + 1
    let obs : Fin 3 → Finset (Fin 3) := fun k => if k = 1 then {0} else ∅
    let h : Fin 3 → Fin 2 := ![0, 1, 0]
    asymmetricBinaryModel.sequentialInterimTransfer (asymmetricBinaryModel.logPeerTransfer r 1 0)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 1 <
      asymmetricBinaryModel.sequentialInterimTransfer (asymmetricBinaryModel.logPeerTransfer r 1 0)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 0 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 1 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 0 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (logScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 0 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (logScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 1 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (quadraticScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 0 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (quadraticScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 1 := by
  let r : Fin 3 → Fin 3 := fun k => k + 1
  let obs : Fin 3 → Finset (Fin 3) := fun k => if k = 1 then {0} else ∅
  let h : Fin 3 → Fin 2 := ![0, 1, 0]
  have hj : h 0 = 0 := rfl
  have hsub : openProbSimplex (Fin 2) ⊆ probSimplex (Fin 2) := fun _ hp => hp.1
  have hrel_upd : (asymmetricBinaryModel.updateByObs (obs 1) h).StochasticallyRelevant :=
    asymmetricBinaryModel.updateByObs_stochasticallyRelevant_of_fin2
      asymmetricBinaryModel_stochasticallyRelevant (obs 1) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact asymmetricBinaryModel_log_misreport_strict_gain (r := r) (i := 1) (j := 0)
      (by decide) (by decide) (by decide) zero_lt_one 0 h hj
  · exact asymmetricBinaryModel_quadratic_misreport_strict_gain (r := r) (i := 1) (j := 0)
      (by decide) (by decide) (by decide) h hj
  · exact asymmetricBinaryModel.truthful_isStrictBestResponse_sequentialScoringTransfer
      isStrictlyProperOn_logScore (by simp [obs]) (by decide) (by simp [obs])
      h hrel_upd 1 0 (by decide)
  · exact asymmetricBinaryModel.truthful_isStrictBestResponse_sequentialScoringTransfer
      (isStrictlyProper_quadraticScore.mono hsub) (by simp [obs]) (by decide) (by simp [obs])
      h hrel_upd 1 0 (by decide)

/-! ### 3. Budget-balanced sequential peer prediction on `Fin 4` and empty-history boundary -/

/-- On `Fin 4` with rater `1` observing `{0}` (reference `2`), rater `2` observing `{0}` (reference
`3`), and balancing bijection `b i = i + 2`: ex-post sequential transfers sum to `0` and rater `1`
has strict incentive to report truthfully after observing `h 0 = 0`. -/
example :
    let r : Fin 4 → Fin 4 := fun k => k + 1
    let obs : Fin 4 → Finset (Fin 4) := fun k => if k = 1 ∨ k = 2 then {0} else ∅
    let b : Fin 4 ≃ Fin 4 := Equiv.addRight 2
    let h : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    (∀ x : Fin 4 → Fin 2,
      ∑ i : Fin 4,
        asymmetricBinaryModel.balancedSequentialScoringTransfer
          (quadraticScore (Fin 2)) obs r b x i = 0) ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.balancedSequentialScoringTransfer (quadraticScore (Fin 2)) obs r b)
        (PeerPredictionModel.truthfulStrategy (Fin 4)) (obs 1) 1 1 h 0 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.balancedSequentialScoringTransfer (quadraticScore (Fin 2)) obs r b)
        (PeerPredictionModel.truthfulStrategy (Fin 4)) (obs 1) 1 1 h 1 := by
  let r : Fin 4 → Fin 4 := fun k => k + 1
  let obs : Fin 4 → Finset (Fin 4) := fun k => if k = 1 ∨ k = 2 then {0} else ∅
  let b : Fin 4 ≃ Fin 4 := Equiv.addRight 2
  let h : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  have hsub : openProbSimplex (Fin 2) ⊆ probSimplex (Fin 2) := fun _ hp => hp.1
  have hrel_upd : (asymmetricBinaryModel.updateByObs (obs 1) h).StochasticallyRelevant :=
    asymmetricBinaryModel.updateByObs_stochasticallyRelevant_of_fin2
      asymmetricBinaryModel_stochasticallyRelevant (obs 1) h
  refine ⟨fun x =>
      asymmetricBinaryModel.sum_balancedSequentialScoringTransfer_eq_zero _ _ _ _ x, ?_⟩
  exact asymmetricBinaryModel.truthful_isStrictBestResponse_balancedSequentialScoringTransfer
    (isStrictlyProper_quadraticScore.mono hsub)
    (by simp [obs]) (by decide) (by simp [obs])
    (by decide) (by decide) (by simp [obs])
    h hrel_upd 1 0 (by decide)

/-- Boundary check: updating by the empty observation set leaves `peerPosterior` unchanged. -/
example (h : Fin 3 → Fin 2) :
    (asymmetricBinaryModel.updateByObs (∅ : Finset (Fin 3)) h).peerPosterior =
      asymmetricBinaryModel.peerPosterior :=
  asymmetricBinaryModel.updateByObs_empty_peerPosterior h

end CslibFrontierTests.GameTheory.SequentialPeerPrediction
