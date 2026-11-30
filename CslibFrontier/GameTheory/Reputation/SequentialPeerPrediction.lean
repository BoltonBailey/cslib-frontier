/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.PredictionMarket.ScoringRules
public import CslibFrontier.GameTheory.Reputation.PeerPrediction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Scoring-Rule and Sequential Peer Prediction

This module extends `CslibFrontier.GameTheory.Reputation.PeerPrediction` using the general scoring
rule API of `CslibFrontier.GameTheory.PredictionMarket.ScoringRules`, formalizing three results
from [FriedmanResnickSami2007], §27.4.2 (pp. 686–688) and Exercise 27.6 (p. 697):

1. **General strictly proper scoring-rule peer prediction (§27.4.2, Proposition 1 & extensions,
   pp. 686–688):** for *any* scoring rule `T : ScoringRule S` that is strictly proper on
   `openProbSimplex S` (including `logScore`, `quadraticScore`, `brierScore`, and
   `sphericalScore`), scoring rater `i` via
   `scoringPeerTransfer T r x i = T.score (peerPosterior (x i)) (x (r i))`
   makes truthful reporting a strict Bayes–Nash equilibrium
   (`truthful_isStrictBayesNash_scoringPeerTransfer`), admits affine effort-elicitation scaling
   with ex-post nonnegative transfers (`exists_affine_effort_incentive_scoring`), and admits exact
   ex-post budget-balanced net transfers (`sum_balancedScoringPeerTransfer_eq_zero`,
   `truthful_isStrictBayesNash_balancedScoringPeerTransfer`).
2. **Exercise 27.6 — non-optimality of static transfers after observing a non-reference rater
   `j ≠ r(i)` (p. 697):** formalizes the full-profile conditional distribution
   `condSignalProbGiven obs i s_i h` and history-updated Bayesian model `updateByObs obs h` when
   rater `i` observes earlier raters `obs` (`i ∉ obs`) before reporting while scored against an
   unobserved reference rater `r i` (`r i ≠ i`, `r i ∉ obs`). Proves the exact marginalization
   identity `sum_condSignalProbGiven_mul_ref` and constructs an explicit stochastically relevant
   binary model `asymmetricBinaryModel` (`prior = (1/2, 1/2)`, `f(h|H) = 4/5`, `f(h|L) = 1/10`)
   in which, upon observing a single earlier rater `j ≠ r(i)` report `h` (`0`) and receiving
   private signal `l` (`1`), misreporting `h` strictly beats truthful reporting `l` under both the
   static logarithmic transfer of Equation `(27.2)`
   (`asymmetricBinaryModel_log_misreport_strict_gain`) and the static quadratic scoring rule
   (`asymmetricBinaryModel_quadratic_misreport_strict_gain`).
3. **Sequential history-conditioned peer prediction (§27.4.2, p. 688):** re-conditioning the
   inferred distribution on both rater `i`'s report and the observed history `obs i`
   (`sequentialScoringTransfer`) restores strict optimality of truthful reporting for every
   strictly proper scoring rule on `openProbSimplex S`
   (`truthful_isStrictBestResponse_sequentialScoringTransfer`), with stochastic relevance preserved
   automatically across every history for every binary-type model
   (`updateByObs_stochasticallyRelevant_of_fin2`), and admits exact ex-post budget-balanced
   sequential transfers (`sum_balancedSequentialScoringTransfer_eq_zero`,
   `truthful_isStrictBestResponse_balancedSequentialScoringTransfer`).

## Main definitions

* `Cslib.GameTheory.Reputation.PeerPredictionModel.scoringPeerTransfer`: general scoring-rule
  peer-prediction transfer `T.score (M.peerPosterior (x i)) (x (r i))`.
* `Cslib.GameTheory.Reputation.PeerPredictionModel.balancedScoringPeerTransfer`: ex-post
  budget-balanced general scoring-rule transfer subtracting rater `b i`'s score.
* `Cslib.GameTheory.Reputation.PeerPredictionModel.subsetLikelihood`: product likelihood of an
  observed subset of raters `obs`.
* `Cslib.GameTheory.Reputation.PeerPredictionModel.subsetProb`: marginal probability of the
  observed reports on `obs`.
* `Cslib.GameTheory.Reputation.PeerPredictionModel.updateByObs`: common-prior model updated via
  Bayes' rule on observed truthful reports `obs`.
* `Cslib.GameTheory.Reputation.PeerPredictionModel.condSignalProbGiven`: conditional probability
  of a full signal profile given `S^i = s_i` and `S^j = h j` for all `j ∈ obs`.
* `Cslib.GameTheory.Reputation.PeerPredictionModel.sequentialInterimTransfer`: rater `i`'s
  conditional expected transfer given private signal `s_i` and observed prior reports on `obs`.
* `Cslib.GameTheory.Reputation.PeerPredictionModel.sequentialScoringTransfer`: history-conditioned
  sequential peer-prediction transfer (§27.4.2, p. 688).
* `Cslib.GameTheory.Reputation.PeerPredictionModel.balancedSequentialScoringTransfer`: ex-post
  budget-balanced sequential peer-prediction transfer.
* `Cslib.GameTheory.Reputation.asymmetricBinaryModel`: explicit binary Bayesian model witnessing
  Exercise 27.6 (`j ≠ r(i)`).

## Main results

* `PeerPredictionModel.truthful_isStrictBayesNash_scoringPeerTransfer`: Proposition 1 generalized
  to any scoring rule strictly proper on `openProbSimplex S`.
* `PeerPredictionModel.exists_affine_effort_incentive_scoring`: effort elicitation and ex-post
  nonnegativity for any strictly proper scoring rule.
* `PeerPredictionModel.sum_balancedScoringPeerTransfer_eq_zero`: exact ex-post budget balance
  for general scoring-rule peer prediction.
* `PeerPredictionModel.truthful_isStrictBayesNash_balancedScoringPeerTransfer`: strict Bayes–Nash
  truthfulness of budget-balanced general scoring-rule peer prediction.
* `PeerPredictionModel.sum_condSignalProbGiven_mul_ref`: exact marginalization of
  `condSignalProbGiven` onto any unobserved reference rater `r ∉ insert i obs`.
* `PeerPredictionModel.updateByObs_stochasticallyRelevant_of_fin2`: for binary-type models
  (`Θ = Fin 2`), stochastic relevance is invariant under every history.
* `Cslib.GameTheory.Reputation.asymmetricBinaryModel_log_misreport_strict_gain`: **Exercise 27.6**
  ([FriedmanResnickSami2007, p. 697]) for the static logarithmic transfer of Eq. `(27.2)` with
  observed non-reference rater `j ≠ r(i)`.
* `Cslib.GameTheory.Reputation.asymmetricBinaryModel_quadratic_misreport_strict_gain`:
  Exercise 27.6 witness for the static quadratic scoring rule with `j ≠ r(i)`.
* `PeerPredictionModel.truthful_isStrictBestResponse_sequentialScoringTransfer`: **§27.4.2
  sequential peer prediction** ([FriedmanResnickSami2007, p. 688]): conditioning on observed prior
  reports restores strict truthfulness.
* `PeerPredictionModel.sum_balancedSequentialScoringTransfer_eq_zero`: exact ex-post budget
  balance for sequential history-conditioned transfers.
* `PeerPredictionModel.truthful_isStrictBestResponse_balancedSequentialScoringTransfer`: strict
  sequential truthfulness of budget-balanced sequential peer prediction.

## References

* [E. Friedman, P. Resnick, and R. Sami, *Manipulation-Resistant Reputation
  Systems*][FriedmanResnickSami2007]
* [N. Miller, P. Resnick, and R. Zeckhauser, *Eliciting Informative Feedback: The Peer-Prediction
  Method*][MillerResnickZeckhauser2005]
-/

public section

open Finset

namespace Cslib.GameTheory.Reputation

open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

namespace PeerPredictionModel

variable {Θ S : Type*} [Fintype Θ] [Fintype S] (M : PeerPredictionModel Θ S)

/-! ### General strictly proper scoring-rule peer prediction (§27.4.2, pp. 686–688) -/

/-- Every peer posterior `M.peerPosterior s` lies in the open probability simplex
`openProbSimplex S`. -/
theorem peerPosterior_mem_openProbSimplex (s : S) : M.peerPosterior s ∈ openProbSimplex S :=
  ⟨M.isMixedStrategy_peerPosterior s, M.peerPosterior_pos s⟩

/-- General peer-prediction transfer induced by an arbitrary scoring rule `T : ScoringRule S` and
reference rater map `r : I → I`: rater `i` is scored by evaluating `T` on the inferred reference
posterior `M.peerPosterior (x i)` and reference report `x (r i)`
[FriedmanResnickSami2007, §27.4.2, pp. 686–688]. -/
@[expose] noncomputable def scoringPeerTransfer {I : Type*} (T : ScoringRule S) (r : I → I)
    (x : I → S) (i : I) : ℝ :=
  T.score (M.peerPosterior (x i)) (x (r i))

/-- `logPeerTransfer r α β` is the affine-logarithmic special case of `scoringPeerTransfer`. -/
theorem scoringPeerTransfer_affine_logScore_eq {I : Type*} (r : I → I) (α β : ℝ) :
    M.scoringPeerTransfer ((logScore S).affine α (fun _ => β)) r = M.logPeerTransfer r α β := by
  funext x i
  simp [scoringPeerTransfer, logPeerTransfer, ScoringRule.affine_score, logScore_score]

/-- Interim expected transfer of `scoringPeerTransfer T r` under strategy profile `σ`. -/
theorem interimTransfer_scoringPeerTransfer [DecidableEq S] {I : Type*} [Fintype I] [DecidableEq I]
    (T : ScoringRule S) {r : I → I} (hr : ∀ i, r i ≠ i) (σ : I → S → S) (i : I) (s_i report : S) :
    M.interimTransfer (M.scoringPeerTransfer T r) σ i s_i report =
      ∑ s_r : S, M.peerPosterior s_i s_r * T.score (M.peerPosterior report) (σ (r i) s_r) := by
  simp only [interimTransfer, scoringPeerTransfer, Function.update_self,
    Function.update_of_ne (hr i)]
  exact M.sum_condSignalProb_mul_ref (hr i) s_i fun s_r =>
    T.score (M.peerPosterior report) (σ (r i) s_r)

/-- Under truthful reporting by peers, rater `i`'s interim transfer under `scoringPeerTransfer T r`
equals `T.expectedScore (M.peerPosterior s_i) (M.peerPosterior report)`. -/
theorem interimTransfer_scoringPeerTransfer_truthful [DecidableEq S] {I : Type*} [Fintype I]
    [DecidableEq I] (T : ScoringRule S) {r : I → I} (hr : ∀ i, r i ≠ i) (i : I) (s_i report : S) :
    M.interimTransfer (M.scoringPeerTransfer T r) (truthfulStrategy I) i s_i report =
      T.expectedScore (M.peerPosterior s_i) (M.peerPosterior report) := by
  rw [M.interimTransfer_scoringPeerTransfer T hr (truthfulStrategy I) i s_i report,
    ScoringRule.expectedScore_apply]
  rfl

/-- **Proposition 1 for arbitrary strictly proper scoring rules**
([FriedmanResnickSami2007, §27.4.2, Proposition 1 & extensions, pp. 686–688];
[MillerResnickZeckhauser2005, Proposition 1]): for any scoring rule `T` that is strictly proper on
`openProbSimplex S` (including `logScore`, `quadraticScore`, `brierScore`, and `sphericalScore`),
stochastic relevance and `∀ i, r i ≠ i` make truthful reporting a **strict Bayes–Nash
equilibrium** of the simultaneous reporting game. -/
theorem truthful_isStrictBayesNash_scoringPeerTransfer [DecidableEq S] {I : Type*} [Fintype I]
    [DecidableEq I] {T : ScoringRule S} (hT : T.IsStrictlyProperOn (openProbSimplex S))
    {r : I → I} (hr : ∀ i, r i ≠ i) (hrel : M.StochasticallyRelevant) :
    M.IsStrictBayesNashReporting (M.scoringPeerTransfer T r) (truthfulStrategy I) := by
  intro i s_i report hne
  rw [M.interimTransfer_scoringPeerTransfer_truthful T hr i s_i report,
    M.interimTransfer_scoringPeerTransfer_truthful T hr i s_i (truthfulStrategy I i s_i)]
  exact hT.expectedScore_lt (M.peerPosterior_mem_openProbSimplex s_i)
    (M.peerPosterior_mem_openProbSimplex report) fun heq => hne (hrel heq)

/-- **Effort elicitation and ex-post nonnegativity for arbitrary strictly proper scoring rules**
([FriedmanResnickSami2007, §27.4.2, p. 688]; [MillerResnickZeckhauser2005, Proposition 2]): when
`S` has at least two signals, `M` is stochastically relevant, and `T` is strictly proper on
`openProbSimplex S`, for every positive signal-acquisition cost `c > 0` some positive affine
rescaling `T.affine α (fun _ => β)` strictly incentivizes acquiring and honestly reporting one's
signal over every uninformed constant report `s₀ : S`, while keeping every ex-post transfer
nonnegative. -/
theorem exists_affine_effort_incentive_scoring [Nontrivial S] {T : ScoringRule S}
    (hT : T.IsStrictlyProperOn (openProbSimplex S)) (hrel : M.StochasticallyRelevant)
    {c : ℝ} (hc : 0 < c) :
    ∃ α β : ℝ, 0 < α ∧
      (∀ s₀ : S,
        ∑ s : S, M.signalProb s *
          (T.affine α fun _ => β).expectedScore (M.peerPosterior s) (M.peerPosterior s₀) <
        (∑ s : S, M.signalProb s *
          (T.affine α fun _ => β).expectedScore (M.peerPosterior s) (M.peerPosterior s)) - c) ∧
      ∀ {I : Type*} (r : I → I) (x : I → S) (i : I),
        0 ≤ M.scoringPeerTransfer (T.affine α fun _ => β) r x i := by
  let informed : ℝ :=
    ∑ s : S, M.signalProb s * T.expectedScore (M.peerPosterior s) (M.peerPosterior s)
  let uninformed : S → ℝ := fun s₀ =>
    ∑ s : S, M.signalProb s * T.expectedScore (M.peerPosterior s) (M.peerPosterior s₀)
  have hgap_pos (s₀ : S) : 0 < informed - uninformed s₀ := by
    obtain ⟨s₁, hs₁⟩ := exists_ne s₀
    have hterm (s : S) (hne : s₀ ≠ s) :
        0 < M.signalProb s * (T.expectedScore (M.peerPosterior s) (M.peerPosterior s) -
          T.expectedScore (M.peerPosterior s) (M.peerPosterior s₀)) :=
      mul_pos (M.signalProb_pos s) (sub_pos.mpr <| hT.expectedScore_lt
        (M.peerPosterior_mem_openProbSimplex s) (M.peerPosterior_mem_openProbSimplex s₀)
        fun heq => hne (hrel heq))
    rw [← sum_sub_distrib]
    refine sum_pos' (fun s _ => ?_)
      ⟨s₁, mem_univ s₁, (mul_sub (M.signalProb s₁) _ _).symm ▸ hterm s₁ hs₁.symm⟩
    rw [← mul_sub]
    exact (eq_or_ne s₀ s).elim (fun e => by simp [e]) fun hs => (hterm s hs).le
  let minGap : ℝ := univ.inf' univ_nonempty fun s₀ => informed - uninformed s₀
  have hminGap : 0 < minGap := (lt_inf'_iff _).mpr fun s₀ _ => hgap_pos s₀
  let α : ℝ := (c + 1) / minGap
  have hα : 0 < α := div_pos (by linarith) hminGap
  let minScore : ℝ := (univ ×ˢ univ).inf' (univ_nonempty.product univ_nonempty) fun p : S × S =>
    T.score (M.peerPosterior p.1) p.2
  let β : ℝ := -α * minScore
  have hsum_aff (f : S → S) :
      ∑ s : S, M.signalProb s *
        (T.affine α fun _ => β).expectedScore (M.peerPosterior s) (M.peerPosterior (f s)) =
      α * (∑ s : S, M.signalProb s *
        T.expectedScore (M.peerPosterior s) (M.peerPosterior (f s))) + β := by
    have heach (s : S) :
        (T.affine α fun _ => β).expectedScore (M.peerPosterior s) (M.peerPosterior (f s)) =
          α * T.expectedScore (M.peerPosterior s) (M.peerPosterior (f s)) + β := by
      rw [ScoringRule.expectedScore_affine]
      have hdot : M.peerPosterior s ⬝ᵥ (fun _ : S => β) = β := by
        simp only [dotProduct, ← sum_mul, (M.isMixedStrategy_peerPosterior s).sum_eq_one, one_mul]
      rw [hdot]
    simp_rw [heach, mul_add, sum_add_distrib, ← sum_mul, M.isMixedStrategy_signalProb.sum_eq_one,
      one_mul, mul_left_comm _ α, ← mul_sum]
  refine ⟨α, β, hα, fun s₀ => ?_, fun {I} r x i => ?_⟩
  · rw [hsum_aff (fun _ => s₀), hsum_aff (fun s => s)]
    have hle : minGap ≤ informed - uninformed s₀ := inf'_le _ (mem_univ s₀)
    have hmul : c + 1 ≤ α * (informed - uninformed s₀) := by
      calc c + 1 = α * minGap := (div_mul_cancel₀ (c + 1) hminGap.ne').symm
        _ ≤ α * (informed - uninformed s₀) := mul_le_mul_of_nonneg_left hle hα.le
    change α * uninformed s₀ + β < α * informed + β - c
    linarith
  · simp only [scoringPeerTransfer, ScoringRule.affine_score, β]
    have hle : minScore ≤ T.score (M.peerPosterior (x i)) (x (r i)) :=
      inf'_le (b := (x i, x (r i))) _ (mem_product.mpr ⟨mem_univ _, mem_univ _⟩)
    linarith [mul_le_mul_of_nonneg_left hle hα.le]

/-- **Budget-balanced general scoring-rule peer-prediction transfer**
([FriedmanResnickSami2007, §27.4.2, p. 688]; [MillerResnickZeckhauser2005, §2.3, Eq. `(4)`]):
rater `i` receives her own `T`-score minus rater `b i`'s `T`-score under a balancing bijection
`b : I ≃ I`. -/
@[expose] noncomputable def balancedScoringPeerTransfer {I : Type*} (T : ScoringRule S)
    (r : I → I) (b : I ≃ I) (x : I → S) (i : I) : ℝ :=
  M.scoringPeerTransfer T r x i - M.scoringPeerTransfer T r x (b i)

/-- Exact ex-post budget balance: for every announcement vector `x`, the sum of
`balancedScoringPeerTransfer` across all raters is `0`. -/
theorem sum_balancedScoringPeerTransfer_eq_zero {I : Type*} [Fintype I] (T : ScoringRule S)
    (r : I → I) (b : I ≃ I) (x : I → S) :
    ∑ i : I, M.balancedScoringPeerTransfer T r b x i = 0 := by
  simp [balancedScoringPeerTransfer, sum_sub_distrib, Equiv.sum_comp]

/-- **Strict Bayes–Nash truthfulness of budget-balanced general peer prediction**: when `r i ≠ i`,
`b i ≠ i`, and `r (b i) ≠ i` for all `i`, and `T` is strictly proper on `openProbSimplex S`,
`truthfulStrategy` is a strict Bayes–Nash equilibrium of `balancedScoringPeerTransfer T r b`. -/
theorem truthful_isStrictBayesNash_balancedScoringPeerTransfer [DecidableEq S] {I : Type*}
    [Fintype I] [DecidableEq I] {T : ScoringRule S} (hT : T.IsStrictlyProperOn (openProbSimplex S))
    {r : I → I} {b : I ≃ I} (hr : ∀ i, r i ≠ i) (hb : ∀ i, b i ≠ i) (hrb : ∀ i, r (b i) ≠ i)
    (hrel : M.StochasticallyRelevant) :
    M.IsStrictBayesNashReporting (M.balancedScoringPeerTransfer T r b) (truthfulStrategy I) := by
  intro i s_i report hne
  have hlt := M.truthful_isStrictBayesNash_scoringPeerTransfer hT hr hrel i s_i report hne
  simp only [interimTransfer, balancedScoringPeerTransfer, mul_sub, sum_sub_distrib,
    scoringPeerTransfer, Function.update_of_ne (hb i), Function.update_of_ne (hrb i)] at hlt ⊢
  linarith

/-! ### History-conditioned Bayesian updating and marginalization -/

/-- Conditional product likelihood `∏ j ∈ obs, f(h j | θ)` of observing reports `h` on a subset
`obs : Finset I` of earlier raters under product quality type `θ`. -/
@[expose] def subsetLikelihood {I : Type*} (θ : Θ) (obs : Finset I) (h : I → S) : ℝ :=
  ∏ j ∈ obs, M.likelihood θ (h j)

theorem subsetLikelihood_pos {I : Type*} (θ : Θ) (obs : Finset I) (h : I → S) :
    0 < M.subsetLikelihood θ obs h :=
  prod_pos fun j _ => M.likelihood_pos θ (h j)

/-- Marginal probability `Pr(∀ j ∈ obs, S^j = h j) = ∑ θ, prior θ * ∏ j ∈ obs, f(h j | θ)` of
observing reports `h` on `obs`. -/
@[expose] def subsetProb {I : Type*} (obs : Finset I) (h : I → S) : ℝ :=
  ∑ θ, M.prior θ * M.subsetLikelihood θ obs h

theorem subsetProb_pos {I : Type*} (obs : Finset I) (h : I → S) :
    0 < M.subsetProb obs h :=
  M.isMixedStrategy_prior.dotProduct_pos fun θ => M.subsetLikelihood_pos θ obs h

/-- Posterior distribution over product types `Θ` conditioned on observing truthful reports `h`
from the raters in `obs`. -/
@[expose] noncomputable def historyTypePosterior {I : Type*} (obs : Finset I) (h : I → S)
    (θ : Θ) : ℝ :=
  M.prior θ * M.subsetLikelihood θ obs h / M.subsetProb obs h

theorem historyTypePosterior_pos {I : Type*} (obs : Finset I) (h : I → S) (θ : Θ) :
    0 < M.historyTypePosterior obs h θ :=
  div_pos (mul_pos (M.prior_pos θ) (M.subsetLikelihood_pos θ obs h)) (M.subsetProb_pos obs h)

theorem isMixedStrategy_historyTypePosterior {I : Type*} (obs : Finset I) (h : I → S) :
    IsMixedStrategy (M.historyTypePosterior obs h) := by
  refine isMixedStrategy_iff.mpr ⟨fun θ => (M.historyTypePosterior_pos obs h θ).le, ?_⟩
  simp only [historyTypePosterior, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (M.subsetProb_pos obs h).ne'

/-- Common-prior peer-prediction model updated via Bayes' rule on observed truthful reports `h`
from the raters in `obs` ([FriedmanResnickSami2007, §27.4.2, p. 688]). Its `peerPosterior s s'`
equals `Pr(S^r = s' | S^i = s, ∀ j ∈ obs, S^j = h j)`. -/
@[expose] noncomputable def updateByObs {I : Type*} (obs : Finset I) (h : I → S) :
    PeerPredictionModel Θ S where
  prior := M.historyTypePosterior obs h
  isMixedStrategy_prior := M.isMixedStrategy_historyTypePosterior obs h
  prior_pos := M.historyTypePosterior_pos obs h
  likelihood := M.likelihood
  isMixedStrategy_likelihood := M.isMixedStrategy_likelihood
  likelihood_pos := M.likelihood_pos

/-- Updating by the empty observation set leaves `peerPosterior` unchanged. -/
theorem updateByObs_empty_peerPosterior {I : Type*} (h : I → S) :
    (M.updateByObs (∅ : Finset I) h).peerPosterior = M.peerPosterior := by
  have hprior : M.historyTypePosterior (∅ : Finset I) h = M.prior := by
    funext θ
    simp only [historyTypePosterior, subsetProb, subsetLikelihood, prod_empty, mul_one,
      M.isMixedStrategy_prior.sum_eq_one, div_one]
  funext s s'
  simp only [peerPosterior, typePosterior, signalProb, updateByObs, hprior]

/-- `updateByObs obs h` depends only on the values of `h` on `obs`. -/
theorem updateByObs_congr {I : Type*} {obs : Finset I} {h₁ h₂ : I → S}
    (heq : ∀ j ∈ obs, h₁ j = h₂ j) :
    M.updateByObs obs h₁ = M.updateByObs obs h₂ := by
  have hlik (θ : Θ) : M.subsetLikelihood θ obs h₁ = M.subsetLikelihood θ obs h₂ :=
    prod_congr rfl fun j hj => by rw [heq j hj]
  have hprob : M.subsetProb obs h₁ = M.subsetProb obs h₂ :=
    sum_congr rfl fun θ _ => by rw [hlik θ]
  have hpost : M.historyTypePosterior obs h₁ = M.historyTypePosterior obs h₂ := funext fun θ => by
    simp only [historyTypePosterior, hlik θ, hprob]
  cases M
  simp only [updateByObs, hpost]

/-- Conditional probability `Pr(S = s_prof | S^i = s_i, ∀ j ∈ obs, S^j = h j)` of the full signal
profile `s_prof : I → S` given rater `i`'s private signal `s_i` and truthful reports `h` on `obs`
(`i ∉ obs`). -/
@[expose] noncomputable def condSignalProbGiven [DecidableEq S] {I : Type*} [Fintype I]
    [DecidableEq I] (obs : Finset I) (i : I) (s_i : S) (h : I → S) (s_prof : I → S) : ℝ :=
  if s_prof i = s_i ∧ ∀ j ∈ obs, s_prof j = h j then
    M.jointSignalProb s_prof / M.subsetProb (insert i obs) (Function.update h i s_i)
  else 0

/-- **Exact marginalization under public history**: for any observed set `obs : Finset I`, rater
`i ∉ obs`, and unobserved reference rater `r` (`r ≠ i`, `r ∉ obs`), marginalizing
`condSignalProbGiven obs i s_i h` onto `s_prof r` recovers
`(M.updateByObs obs h).peerPosterior s_i`. -/
theorem sum_condSignalProbGiven_mul_ref [DecidableEq S] {I : Type*} [Fintype I] [DecidableEq I]
    {obs : Finset I} {i r : I} (hi : i ∉ obs) (hri : r ≠ i) (hr : r ∉ obs)
    (s_i : S) (h : I → S) (g : S → ℝ) :
    ∑ s_prof : I → S, M.condSignalProbGiven obs i s_i h s_prof * g (s_prof r) =
      ∑ s_r : S, (M.updateByObs obs h).peerPosterior s_i s_r * g s_r := by
  let Fixed : Finset I := insert i obs
  have hrFixed : r ∉ Fixed := by simp [Fixed, hri, hr]
  let Rest := {j : I // j ∉ insert r Fixed}
  let equiv : (I → S) ≃ (({j : I // j ∈ Fixed} → S) × S × (Rest → S)) :=
    { toFun := fun f => (fun j => f j.val, f r, fun j => f j.val)
      invFun := fun ⟨f_fix, sr, f_rest⟩ j =>
        if h1 : j ∈ Fixed then f_fix ⟨j, h1⟩
        else if h2 : j = r then sr
        else f_rest ⟨j, by simp [h1, h2]⟩
      left_inv := fun f => by
        ext j; dsimp only; split_ifs <;> subst_vars <;> rfl
      right_inv := fun ⟨f_fix, sr, f_rest⟩ => by
        refine Prod.ext (funext fun ⟨j, hj⟩ => by simp [hj])
          (Prod.ext (by simp [hrFixed]) (funext fun ⟨j, hj⟩ => ?_))
        have h1 : j ∉ Fixed := fun hmem => hj (mem_insert_of_mem hmem)
        have h2 : j ≠ r := fun heq => hj (heq ▸ mem_insert_self r Fixed)
        simp [h1, h2] }
  let targetFix : {j : I // j ∈ Fixed} → S := fun j => Function.update h i s_i j.val
  rw [← equiv.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hcond_iff : ∀ (f_fix : {j : I // j ∈ Fixed} → S) (sr : S) (f_rest : Rest → S),
      ((equiv.symm (f_fix, sr, f_rest)) i = s_i ∧
        ∀ j ∈ obs, (equiv.symm (f_fix, sr, f_rest)) j = h j) ↔ f_fix = targetFix := by
    intro f_fix sr f_rest
    constructor
    · rintro ⟨hsi, hobs⟩
      funext ⟨j, hj⟩
      rcases mem_insert.mp hj with rfl | hj_obs
      · simpa [equiv, Fixed, targetFix] using hsi
      · have hji : j ≠ i := fun heq => hi (heq ▸ hj_obs)
        have hobs' := hobs j hj_obs
        simp only [equiv, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte] at hobs'
        simpa only [targetFix, Function.update_of_ne hji] using hobs'
    · rintro rfl
      refine ⟨by simp [equiv, Fixed, targetFix], fun j hj => ?_⟩
      have hji : j ≠ i := fun heq => hi (heq ▸ hj)
      have hjF : j ∈ Fixed := mem_insert_of_mem hj
      simp [equiv, hjF, targetFix, Function.update_of_ne hji]
  have hsr : ∀ (f_fix : {j : I // j ∈ Fixed} → S) (sr : S) (f_rest : Rest → S),
      (equiv.symm (f_fix, sr, f_rest)) r = sr := fun _ _ _ => by simp [equiv, hrFixed]
  have hcollapse :
      ∑ f_fix : {j : I // j ∈ Fixed} → S, ∑ sr : S, ∑ f_rest : Rest → S,
        M.condSignalProbGiven obs i s_i h (equiv.symm (f_fix, sr, f_rest)) *
          g ((equiv.symm (f_fix, sr, f_rest)) r) =
      ∑ sr : S, ∑ f_rest : Rest → S,
        (M.jointSignalProb (equiv.symm (targetFix, sr, f_rest)) /
          M.subsetProb Fixed (Function.update h i s_i)) * g sr := by
    rw [sum_eq_single targetFix]
    · refine sum_congr rfl fun sr _ => sum_congr rfl fun f_rest _ => ?_
      rw [condSignalProbGiven, ite_eq_left ((hcond_iff targetFix sr f_rest).mpr rfl), hsr]
    · intro f_fix _ hne
      refine sum_eq_zero fun sr _ => sum_eq_zero fun f_rest _ => ?_
      rw [condSignalProbGiven,
        ite_eq_right (fun hc => hne ((hcond_iff f_fix sr f_rest).mp hc)), zero_mul]
    · intro hmem; exact absurd (mem_univ targetFix) hmem
  rw [hcollapse]
  refine sum_congr rfl fun sr _ => ?_
  rw [← sum_mul]
  congr 1
  have hprod_split (θ : Θ) (f_rest : Rest → S) :
      ∏ j : I, M.likelihood θ ((equiv.symm (targetFix, sr, f_rest)) j) =
        M.subsetLikelihood θ Fixed (Function.update h i s_i) * M.likelihood θ sr *
          ∏ j : Rest, M.likelihood θ (f_rest j) := by
    let f := equiv.symm (targetFix, sr, f_rest)
    have hdisj : Disjoint (insert r Fixed) (univ \ insert r Fixed) := disjoint_sdiff_self_right
    have hunion : (insert r Fixed) ∪ (univ \ insert r Fixed) = univ :=
      union_sdiff_of_subset (subset_univ _)
    have hrest_map : univ \ insert r Fixed =
        (univ : Finset Rest).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.ext fun j => by simp [Rest]
    calc ∏ j : I, M.likelihood θ (f j)
        = (∏ j ∈ insert r Fixed, M.likelihood θ (f j)) *
            ∏ j ∈ univ \ insert r Fixed, M.likelihood θ (f j) := by
          rw [← prod_union hdisj, hunion]
      _ = (M.likelihood θ (f r) * ∏ j ∈ Fixed, M.likelihood θ (f j)) *
            ∏ j : Rest, M.likelihood θ (f_rest j) := by
          rw [prod_insert hrFixed, hrest_map, prod_map]
          congr 1
          refine prod_congr rfl fun ⟨j, hj⟩ _ => ?_
          have h1 : j ∉ Fixed := fun hmem => hj (mem_insert_of_mem hmem)
          have h2 : j ≠ r := fun heq => hj (heq ▸ mem_insert_self r Fixed)
          simp [f, equiv, h1, h2]
      _ = M.subsetLikelihood θ Fixed (Function.update h i s_i) * M.likelihood θ sr *
            ∏ j : Rest, M.likelihood θ (f_rest j) := by
          have hfr : f r = sr := hsr targetFix sr f_rest
          have hfix : ∏ j ∈ Fixed, M.likelihood θ (f j) =
              M.subsetLikelihood θ Fixed (Function.update h i s_i) :=
            prod_congr rfl fun j hj => by simp [f, equiv, hj, targetFix]
          rw [hfr, hfix, mul_comm (M.likelihood θ sr)]
  have hsum_joint :
      ∑ f_rest : Rest → S, M.jointSignalProb (equiv.symm (targetFix, sr, f_rest)) =
        ∑ θ, M.prior θ * M.subsetLikelihood θ Fixed (Function.update h i s_i) *
          M.likelihood θ sr := by
    simp only [jointSignalProb, hprod_split]
    rw [sum_comm]
    refine sum_congr rfl fun θ _ => ?_
    calc ∑ x : Rest → S, M.prior θ * (M.subsetLikelihood θ Fixed (Function.update h i s_i) *
            M.likelihood θ sr * ∏ j : Rest, M.likelihood θ (x j))
        = (M.prior θ * M.subsetLikelihood θ Fixed (Function.update h i s_i) * M.likelihood θ sr) *
            ∑ x : Rest → S, ∏ j : Rest, M.likelihood θ (x j) := by
          simp only [← mul_assoc, ← mul_sum]
      _ = M.prior θ * M.subsetLikelihood θ Fixed (Function.update h i s_i) * M.likelihood θ sr := by
          rw [M.sum_prod_likelihood_sub (fun j => j ∉ insert r Fixed) θ, mul_one]
  have hlik_Fixed (θ : Θ) :
      M.subsetLikelihood θ Fixed (Function.update h i s_i) =
        M.likelihood θ s_i * M.subsetLikelihood θ obs h := by
    simp only [subsetLikelihood, Fixed, prod_insert hi, Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (fun heq : j = i => hi (heq ▸ hj))]
  have hsig_upd :
      (M.updateByObs obs h).signalProb s_i =
        M.subsetProb Fixed (Function.update h i s_i) / M.subsetProb obs h := by
    simp only [signalProb, updateByObs, historyTypePosterior, subsetProb, hlik_Fixed]
    rw [sum_div]
    refine sum_congr rfl fun θ _ => ?_
    field_simp [(M.subsetProb_pos obs h).ne']
  have htype_upd (θ : Θ) :
      (M.updateByObs obs h).typePosterior s_i θ =
        M.prior θ * M.subsetLikelihood θ Fixed (Function.update h i s_i) /
          M.subsetProb Fixed (Function.update h i s_i) := by
    rw [typePosterior, hsig_upd]
    simp only [updateByObs, historyTypePosterior, hlik_Fixed]
    have hp1 := (M.subsetProb_pos obs h).ne'
    have hp2 := (M.subsetProb_pos Fixed (Function.update h i s_i)).ne'
    field_simp [hp1, hp2]
  simp_rw [div_eq_mul_inv, ← sum_mul, hsum_joint, peerPosterior, htype_upd, div_eq_mul_inv,
    sum_mul]
  refine sum_congr rfl fun θ _ => ?_
  simp only [updateByObs]
  ring

/-- **Binary-type invariance of stochastic relevance**: when `Θ = Fin 2` (two product quality
types), replacing the prior with any strictly positive history-updated posterior `updateByObs obs h`
preserves stochastic relevance (`StochasticallyRelevant`). -/
theorem updateByObs_stochasticallyRelevant_of_fin2 {S : Type*} [Fintype S]
    (M : PeerPredictionModel (Fin 2) S) (hrel : M.StochasticallyRelevant)
    {I : Type*} (obs : Finset I) (h : I → S) :
    (M.updateByObs obs h).StochasticallyRelevant := by
  rw [stochasticallyRelevant_iff] at hrel ⊢
  intro s₁ s₂ hne
  obtain ⟨s', hs'⟩ := hrel s₁ s₂ hne
  refine ⟨s', fun heq => hs' ?_⟩
  have hlin (N : PeerPredictionModel (Fin 2) S) (s : S) :
      N.peerPosterior s s' =
        N.typePosterior s 0 * (N.likelihood 0 s' - N.likelihood 1 s') + N.likelihood 1 s' := by
    have hsum : N.typePosterior s 0 + N.typePosterior s 1 = 1 := by
      simpa only [Fin.sum_univ_two] using (N.isMixedStrategy_typePosterior s).sum_eq_one
    have h1 : N.typePosterior s 1 = 1 - N.typePosterior s 0 := by linarith
    simp only [peerPosterior, Fin.sum_univ_two, h1]
    ring
  have hcross (N : PeerPredictionModel (Fin 2) S) :
      N.typePosterior s₁ 0 = N.typePosterior s₂ 0 ↔
        N.likelihood 0 s₁ * N.likelihood 1 s₂ = N.likelihood 0 s₂ * N.likelihood 1 s₁ := by
    simp only [typePosterior, signalProb, Fin.sum_univ_two]
    have hd1 : 0 < N.prior 0 * N.likelihood 0 s₁ + N.prior 1 * N.likelihood 1 s₁ := by
      simpa only [signalProb, Fin.sum_univ_two] using N.signalProb_pos s₁
    have hd2 : 0 < N.prior 0 * N.likelihood 0 s₂ + N.prior 1 * N.likelihood 1 s₂ := by
      simpa only [signalProb, Fin.sum_univ_two] using N.signalProb_pos s₂
    rw [div_eq_div_iff hd1.ne' hd2.ne']
    have hp01 : N.prior 0 * N.prior 1 ≠ 0 :=
      mul_ne_zero (N.prior_pos 0).ne' (N.prior_pos 1).ne'
    constructor
    · intro he
      have hmul : (N.prior 0 * N.prior 1) *
          (N.likelihood 0 s₁ * N.likelihood 1 s₂ - N.likelihood 0 s₂ * N.likelihood 1 s₁) = 0 := by
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hp01)
    · intro hdet
      linear_combination N.prior 0 * N.prior 1 * hdet
  rw [hlin (M.updateByObs obs h) s₁, hlin (M.updateByObs obs h) s₂] at heq
  change (M.updateByObs obs h).typePosterior s₁ 0 * (M.likelihood 0 s' - M.likelihood 1 s') +
      M.likelihood 1 s' =
    (M.updateByObs obs h).typePosterior s₂ 0 * (M.likelihood 0 s' - M.likelihood 1 s') +
      M.likelihood 1 s' at heq
  rw [hlin M s₁, hlin M s₂]
  by_cases hdiff : M.likelihood 0 s' - M.likelihood 1 s' = 0
  · simp [hdiff]
  · have htp_upd : (M.updateByObs obs h).typePosterior s₁ 0 =
        (M.updateByObs obs h).typePosterior s₂ 0 :=
      mul_right_cancel₀ hdiff (by linarith)
    have hdet : M.likelihood 0 s₁ * M.likelihood 1 s₂ = M.likelihood 0 s₂ * M.likelihood 1 s₁ :=
      (hcross (M.updateByObs obs h)).mp htp_upd
    rw [(hcross M).mpr hdet]

/-! ### Sequential interim transfer and §27.4.2 history-conditioned scoring (p. 688) -/

/-- Rater `i`'s conditional expected transfer
`E[τ_i(report, σ_{-i}(S^{-i})) | S^i = s_i, S|_{obs} = h|_{obs}]`
after observing earlier truthful reports `h` on `obs` (`i ∉ obs`) and private signal `s_i`. -/
@[expose] noncomputable def sequentialInterimTransfer [DecidableEq S] {I : Type*} [Fintype I]
    [DecidableEq I] (τ : (I → S) → I → ℝ) (σ : I → S → S) (obs : Finset I) (i : I)
    (s_i : S) (h : I → S) (report : S) : ℝ :=
  ∑ s_prof : I → S, M.condSignalProbGiven obs i s_i h s_prof *
    τ (Function.update (fun j => σ j (s_prof j)) i report) i

/-- **History-conditioned sequential peer-prediction transfer** ([FriedmanResnickSami2007, §27.4.2,
p. 688]): rater `i`, having observed reports from `obs i`, is scored under `T` using the reference
posterior inferred from the common prior, her observed predecessors' reports `x|_{obs i}`, and her
own report `x i`. -/
@[expose] noncomputable def sequentialScoringTransfer {I : Type*} (T : ScoringRule S)
    (obs : I → Finset I) (r : I → I) (x : I → S) (i : I) : ℝ :=
  T.score ((M.updateByObs (obs i) x).peerPosterior (x i)) (x (r i))

/-- Under truthful reporting by predecessors `obs i` and reference rater `r i` (`i ∉ obs i`,
`r i ≠ i`, `r i ∉ obs i`), rater `i`'s conditional expected static `scoringPeerTransfer` after
observing `h` on `obs i` equals
`T.expectedScore ((M.updateByObs (obs i) h).peerPosterior s_i) (M.peerPosterior report)`. -/
theorem sequentialInterimTransfer_scoringPeerTransfer_truthful [DecidableEq S] {I : Type*}
    [Fintype I] [DecidableEq I] (T : ScoringRule S) {obs : Finset I} {r : I → I} {i : I}
    (hi : i ∉ obs) (hri : r i ≠ i) (hr : r i ∉ obs) (s_i : S) (h : I → S) (report : S) :
    M.sequentialInterimTransfer (M.scoringPeerTransfer T r) (truthfulStrategy I) obs i s_i h
        report =
      T.expectedScore ((M.updateByObs obs h).peerPosterior s_i) (M.peerPosterior report) := by
  simp only [sequentialInterimTransfer, scoringPeerTransfer, truthfulStrategy,
    Function.update_self, Function.update_of_ne hri, ScoringRule.expectedScore_apply]
  exact M.sum_condSignalProbGiven_mul_ref hi hri hr s_i h fun s_r =>
    T.score (M.peerPosterior report) s_r

/-- Under truthful reporting by predecessors `obs i` and reference rater `r i`, rater `i`'s
conditional expected sequential transfer under `sequentialScoringTransfer T obs r` equals the
expected score of `(M.updateByObs (obs i) h).peerPosterior report` under
`(M.updateByObs (obs i) h).peerPosterior s_i`. -/
theorem sequentialInterimTransfer_sequentialScoringTransfer_truthful [DecidableEq S] {I : Type*}
    [Fintype I] [DecidableEq I] (T : ScoringRule S) {obs : I → Finset I} {r : I → I} {i : I}
    (hi : i ∉ obs i) (hri : r i ≠ i) (hr : r i ∉ obs i) (s_i : S) (h : I → S) (report : S) :
    M.sequentialInterimTransfer (M.sequentialScoringTransfer T obs r) (truthfulStrategy I)
        (obs i) i s_i h report =
      T.expectedScore ((M.updateByObs (obs i) h).peerPosterior s_i)
        ((M.updateByObs (obs i) h).peerPosterior report) := by
  have hcongr : ∀ s_prof : I → S,
      M.condSignalProbGiven (obs i) i s_i h s_prof *
        M.sequentialScoringTransfer T obs r (Function.update s_prof i report) i =
      M.condSignalProbGiven (obs i) i s_i h s_prof *
        T.score ((M.updateByObs (obs i) h).peerPosterior report) (s_prof (r i)) := by
    intro s_prof
    unfold condSignalProbGiven
    split_ifs with hc
    · congr 1
      simp only [sequentialScoringTransfer, Function.update_self, Function.update_of_ne hri]
      have hupd : M.updateByObs (obs i) (Function.update s_prof i report) =
          M.updateByObs (obs i) h :=
        M.updateByObs_congr fun j hj => by
          rw [Function.update_of_ne (fun heq : j = i => hi (heq ▸ hj)), hc.2 j hj]
      rw [hupd]
    · simp only [zero_mul]
  calc M.sequentialInterimTransfer (M.sequentialScoringTransfer T obs r) (truthfulStrategy I)
          (obs i) i s_i h report
      = ∑ s_prof : I → S, M.condSignalProbGiven (obs i) i s_i h s_prof *
          M.sequentialScoringTransfer T obs r (Function.update s_prof i report) i := by
        simp only [sequentialInterimTransfer, truthfulStrategy]
    _ = ∑ s_prof : I → S, M.condSignalProbGiven (obs i) i s_i h s_prof *
          T.score ((M.updateByObs (obs i) h).peerPosterior report) (s_prof (r i)) :=
        sum_congr rfl fun s_prof _ => hcongr s_prof
    _ = T.expectedScore ((M.updateByObs (obs i) h).peerPosterior s_i)
          ((M.updateByObs (obs i) h).peerPosterior report) := by
        rw [ScoringRule.expectedScore_apply]
        exact M.sum_condSignalProbGiven_mul_ref hi hri hr s_i h fun s_r =>
          T.score ((M.updateByObs (obs i) h).peerPosterior report) s_r

/-- **Sequential history-conditioned peer prediction restores strict truthfulness**
([FriedmanResnickSami2007, §27.4.2, p. 688]): when rater `i` observes earlier truthful reports
`h` on `obs i` (`i ∉ obs i`) and is scored against an unobserved reference rater `r i` (`r i ≠ i`,
`r i ∉ obs i`) using `sequentialScoringTransfer T obs r` for any scoring rule `T` strictly proper
on `openProbSimplex S`, if `(M.updateByObs (obs i) h).StochasticallyRelevant` holds (automatic for
every binary-type model by `updateByObs_stochasticallyRelevant_of_fin2`), then truthfully reporting
her private signal `s_i` is the **unique strict best response** for every `report ≠ s_i`. -/
theorem truthful_isStrictBestResponse_sequentialScoringTransfer [DecidableEq S] {I : Type*}
    [Fintype I] [DecidableEq I] {T : ScoringRule S} (hT : T.IsStrictlyProperOn (openProbSimplex S))
    {obs : I → Finset I} {r : I → I} {i : I} (hi : i ∉ obs i) (hri : r i ≠ i) (hr : r i ∉ obs i)
    (h : I → S) (hrel : (M.updateByObs (obs i) h).StochasticallyRelevant)
    (s_i report : S) (hne : report ≠ s_i) :
    M.sequentialInterimTransfer (M.sequentialScoringTransfer T obs r) (truthfulStrategy I)
        (obs i) i s_i h report <
      M.sequentialInterimTransfer (M.sequentialScoringTransfer T obs r) (truthfulStrategy I)
        (obs i) i s_i h s_i := by
  rw [M.sequentialInterimTransfer_sequentialScoringTransfer_truthful T hi hri hr s_i h report,
    M.sequentialInterimTransfer_sequentialScoringTransfer_truthful T hi hri hr s_i h s_i]
  exact hT.expectedScore_lt ((M.updateByObs (obs i) h).peerPosterior_mem_openProbSimplex s_i)
    ((M.updateByObs (obs i) h).peerPosterior_mem_openProbSimplex report)
    fun heq => hne (hrel heq)

/-- **Ex-post budget-balanced sequential peer-prediction transfer**: rater `i` receives her own
history-conditioned sequential score minus rater `b i`'s sequential score under a bijection
`b : I ≃ I`. -/
@[expose] noncomputable def balancedSequentialScoringTransfer {I : Type*} (T : ScoringRule S)
    (obs : I → Finset I) (r : I → I) (b : I ≃ I) (x : I → S) (i : I) : ℝ :=
  M.sequentialScoringTransfer T obs r x i - M.sequentialScoringTransfer T obs r x (b i)

/-- Exact ex-post budget balance for sequential history-conditioned transfers. -/
theorem sum_balancedSequentialScoringTransfer_eq_zero {I : Type*} [Fintype I] (T : ScoringRule S)
    (obs : I → Finset I) (r : I → I) (b : I ≃ I) (x : I → S) :
    ∑ i : I, M.balancedSequentialScoringTransfer T obs r b x i = 0 := by
  simp [balancedSequentialScoringTransfer, sum_sub_distrib, Equiv.sum_comp]

/-- **Strict sequential truthfulness of budget-balanced sequential peer prediction**: when `b i`'s
transfer does not depend on `x i` (`b i ≠ i`, `r (b i) ≠ i`, `i ∉ obs (b i)`), subtracting
`b i`'s sequential score preserves strict optimality of truthful reporting for rater `i`. -/
theorem truthful_isStrictBestResponse_balancedSequentialScoringTransfer [DecidableEq S]
    {I : Type*} [Fintype I] [DecidableEq I] {T : ScoringRule S}
    (hT : T.IsStrictlyProperOn (openProbSimplex S)) {obs : I → Finset I} {r : I → I} {b : I ≃ I}
    {i : I} (hi : i ∉ obs i) (hri : r i ≠ i) (hr : r i ∉ obs i)
    (hbi : b i ≠ i) (hrbi : r (b i) ≠ i) (hobi : i ∉ obs (b i))
    (h : I → S) (hrel : (M.updateByObs (obs i) h).StochasticallyRelevant)
    (s_i report : S) (hne : report ≠ s_i) :
    M.sequentialInterimTransfer (M.balancedSequentialScoringTransfer T obs r b)
        (truthfulStrategy I) (obs i) i s_i h report <
      M.sequentialInterimTransfer (M.balancedSequentialScoringTransfer T obs r b)
        (truthfulStrategy I) (obs i) i s_i h s_i := by
  have hlt := M.truthful_isStrictBestResponse_sequentialScoringTransfer hT hi hri hr h hrel s_i
    report hne
  have hindep (rep : S) (s_prof : I → S) :
      M.sequentialScoringTransfer T obs r (Function.update s_prof i rep) (b i) =
        M.sequentialScoringTransfer T obs r s_prof (b i) := by
    simp only [sequentialScoringTransfer, Function.update_of_ne hbi, Function.update_of_ne hrbi]
    congr 2
    exact M.updateByObs_congr fun j hj =>
      Function.update_of_ne (fun heq : j = i => hobi (heq ▸ hj)) _ _
  simp only [sequentialInterimTransfer, truthfulStrategy, balancedSequentialScoringTransfer,
    mul_sub, sum_sub_distrib, hindep] at hlt ⊢
  linarith

end PeerPredictionModel

/-! ### Exercise 27.6: Explicit `j ≠ r(i)` counterexample to static transfers (p. 697) -/

/-- Explicit asymmetric binary peer-prediction model witnessing **Exercise 27.6**
([FriedmanResnickSami2007, p. 697]): two product types (`0 = H`, `1 = L`) with uniform prior
`Pr₀(H) = Pr₀(L) = 1 / 2` and two signals (`0 = h`, `1 = l`) with `f(h | H) = 4 / 5`,
`f(l | H) = 1 / 5`, `f(h | L) = 1 / 10`, `f(l | L) = 9 / 10`. -/
noncomputable def asymmetricBinaryModel : PeerPredictionModel (Fin 2) (Fin 2) where
  prior _ := 1 / 2
  isMixedStrategy_prior := isMixedStrategy_iff.mpr ⟨fun _ => by norm_num, by simp⟩
  prior_pos _ := by norm_num
  likelihood
    | 0, 0 => 4 / 5
    | 0, 1 => 1 / 5
    | 1, 0 => 1 / 10
    | 1, 1 => 9 / 10
  isMixedStrategy_likelihood θ := isMixedStrategy_iff.mpr
    ⟨fun s => by fin_cases θ <;> fin_cases s <;> norm_num,
     by fin_cases θ <;> simp [Fin.sum_univ_two] <;> norm_num⟩
  likelihood_pos θ s := by fin_cases θ <;> fin_cases s <;> norm_num

/-- Exact static posteriors of `asymmetricBinaryModel`:
`Pr(S^r = h | S^i = h) = 13 / 18`, `Pr(S^r = l | S^i = h) = 5 / 18`,
`Pr(S^r = h | S^i = l) = 5 / 22`, `Pr(S^r = l | S^i = l) = 17 / 22`. -/
theorem asymmetricBinaryModel_peerPosterior :
    asymmetricBinaryModel.peerPosterior 0 0 = 13 / 18 ∧
    asymmetricBinaryModel.peerPosterior 0 1 = 5 / 18 ∧
    asymmetricBinaryModel.peerPosterior 1 0 = 5 / 22 ∧
    asymmetricBinaryModel.peerPosterior 1 1 = 17 / 22 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [PeerPredictionModel.peerPosterior, PeerPredictionModel.typePosterior,
      PeerPredictionModel.signalProb, asymmetricBinaryModel, Fin.sum_univ_two] <;> norm_num

/-- `asymmetricBinaryModel` is stochastically relevant, so static peer prediction *is* a strict
Bayes–Nash equilibrium in the simultaneous reporting game. -/
theorem asymmetricBinaryModel_stochasticallyRelevant :
    asymmetricBinaryModel.StochasticallyRelevant := by
  rw [PeerPredictionModel.stochasticallyRelevant_iff]
  intro s₁ s₂ hne
  obtain ⟨h00, _, h10, _⟩ := asymmetricBinaryModel_peerPosterior
  refine ⟨0, ?_⟩
  fin_cases s₁ <;> fin_cases s₂
  · exact absurd rfl hne
  · change asymmetricBinaryModel.peerPosterior 0 0 ≠ asymmetricBinaryModel.peerPosterior 1 0
    linarith
  · change asymmetricBinaryModel.peerPosterior 1 0 ≠ asymmetricBinaryModel.peerPosterior 0 0
    linarith
  · exact absurd rfl hne

/-- Exact history-updated posteriors of `asymmetricBinaryModel` when rater `i` receives private
signal `1` (`l`) after observing a single earlier rater `j` report `0` (`h`):
`Pr(S^r = h | S^j = h, S^i = l) = 137 / 250` and `Pr(S^r = l | S^j = h, S^i = l) = 113 / 250`. -/
theorem asymmetricBinaryModel_updated_peerPosterior {I : Type*} (j : I) (h : I → Fin 2)
    (hj : h j = 0) :
    (asymmetricBinaryModel.updateByObs {j} h).peerPosterior 1 0 = 137 / 250 ∧
    (asymmetricBinaryModel.updateByObs {j} h).peerPosterior 1 1 = 113 / 250 := by
  refine ⟨?_, ?_⟩ <;>
    simp [PeerPredictionModel.peerPosterior, PeerPredictionModel.typePosterior,
      PeerPredictionModel.signalProb, PeerPredictionModel.updateByObs,
      PeerPredictionModel.historyTypePosterior, PeerPredictionModel.subsetProb,
      PeerPredictionModel.subsetLikelihood, hj, asymmetricBinaryModel, Fin.sum_univ_two] <;>
    norm_num

/-- **Exercise 27.6 — logarithmic scoring rule** ([FriedmanResnickSami2007, p. 697]): for *any*
finite rater set `I` with pairwise distinct raters `i`, `j`, and `r i` (`j ≠ i`, `r i ≠ i`, and
**`j ≠ r i`**), suppose rater `i` observes rater `j`'s honest report `h j = 0` (`h`) before
submitting her own rating, receives private signal `1` (`l`), and is still paid according to the
static logarithmic transfer `logPeerTransfer r α β` (`0 < α`, Equation `(27.2)`). Then lying
(`report = 0`) yields a **strictly higher** conditional expected payoff than honest reporting
(`report = 1`). -/
theorem asymmetricBinaryModel_log_misreport_strict_gain {I : Type*} [Fintype I] [DecidableEq I]
    {r : I → I} {i j : I} (hji : j ≠ i) (hri : r i ≠ i) (hjr : j ≠ r i)
    {α : ℝ} (hα : 0 < α) (β : ℝ) (h : I → Fin 2) (hj : h j = 0) :
    asymmetricBinaryModel.sequentialInterimTransfer (asymmetricBinaryModel.logPeerTransfer r α β)
        (PeerPredictionModel.truthfulStrategy I) {j} i 1 h 1 <
      asymmetricBinaryModel.sequentialInterimTransfer (asymmetricBinaryModel.logPeerTransfer r α β)
        (PeerPredictionModel.truthfulStrategy I) {j} i 1 h 0 := by
  have hi : i ∉ ({j} : Finset I) := by simp [hji.symm]
  have hr : r i ∉ ({j} : Finset I) := by simp [hjr.symm]
  rw [← asymmetricBinaryModel.scoringPeerTransfer_affine_logScore_eq r α β,
    asymmetricBinaryModel.sequentialInterimTransfer_scoringPeerTransfer_truthful _ hi hri hr 1 h 1,
    asymmetricBinaryModel.sequentialInterimTransfer_scoringPeerTransfer_truthful _ hi hri hr 1 h 0]
  obtain ⟨h00, h01, h10, h11⟩ := asymmetricBinaryModel_peerPosterior
  obtain ⟨hq0, hq1⟩ := asymmetricBinaryModel_updated_peerPosterior j h hj
  simp only [ScoringRule.expectedScore_apply, ScoringRule.affine_score, logScore_score,
    Fin.sum_univ_two, hq0, hq1, h00, h01, h10, h11]
  have hlog_a : 0 < Real.log ((13 / 18 : ℝ) / (5 / 22)) := Real.log_pos (by norm_num)
  have hlog_ab : 0 < Real.log (((13 / 18 : ℝ) * (5 / 18)) / ((5 / 22) * (17 / 22))) :=
    Real.log_pos (by norm_num)
  have hsplit_a : Real.log ((13 / 18 : ℝ) / (5 / 22)) =
      Real.log (13 / 18) - Real.log (5 / 22) := Real.log_div (by norm_num) (by norm_num)
  have hsplit_ab : Real.log (((13 / 18 : ℝ) * (5 / 18)) / ((5 / 22) * (17 / 22))) =
      (Real.log (13 / 18) - Real.log (5 / 22)) + (Real.log (5 / 18) - Real.log (17 / 22)) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hbase_pos :
      (137 / 250 : ℝ) * Real.log (5 / 22) + (113 / 250 : ℝ) * Real.log (17 / 22) <
      (137 / 250 : ℝ) * Real.log (13 / 18) + (113 / 250 : ℝ) * Real.log (5 / 18) := by
    have hcomb :
        ((137 / 250 : ℝ) * Real.log (13 / 18) + (113 / 250 : ℝ) * Real.log (5 / 18)) -
        ((137 / 250 : ℝ) * Real.log (5 / 22) + (113 / 250 : ℝ) * Real.log (17 / 22)) =
        (24 / 250 : ℝ) * Real.log ((13 / 18 : ℝ) / (5 / 22)) +
        (113 / 250 : ℝ) * Real.log (((13 / 18 : ℝ) * (5 / 18)) / ((5 / 22) * (17 / 22))) := by
      rw [hsplit_a, hsplit_ab]; ring
    linarith [mul_pos (show (0 : ℝ) < 24 / 250 by norm_num) hlog_a,
      mul_pos (show (0 : ℝ) < 113 / 250 by norm_num) hlog_ab]
  have hscaled := mul_lt_mul_of_pos_left hbase_pos hα
  linarith

/-- **Exercise 27.6 — quadratic scoring rule** ([FriedmanResnickSami2007, p. 697]): on the exact
same model `asymmetricBinaryModel` and observed non-reference rater `j ≠ r i`, misreporting `0`
(`h`) upon observing `h j = 0` and private signal `1` (`l`) also strictly outperforms honest
reporting under the static quadratic scoring rule `quadraticScore (Fin 2)`. -/
theorem asymmetricBinaryModel_quadratic_misreport_strict_gain {I : Type*} [Fintype I]
    [DecidableEq I] {r : I → I} {i j : I} (hji : j ≠ i) (hri : r i ≠ i) (hjr : j ≠ r i)
    (h : I → Fin 2) (hj : h j = 0) :
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
        (PeerPredictionModel.truthfulStrategy I) {j} i 1 h 1 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
        (PeerPredictionModel.truthfulStrategy I) {j} i 1 h 0 := by
  have hi : i ∉ ({j} : Finset I) := by simp [hji.symm]
  have hr : r i ∉ ({j} : Finset I) := by simp [hjr.symm]
  rw [asymmetricBinaryModel.sequentialInterimTransfer_scoringPeerTransfer_truthful
      _ hi hri hr 1 h 1,
    asymmetricBinaryModel.sequentialInterimTransfer_scoringPeerTransfer_truthful
      _ hi hri hr 1 h 0]
  obtain ⟨h00, h01, h10, h11⟩ := asymmetricBinaryModel_peerPosterior
  obtain ⟨hq0, hq1⟩ := asymmetricBinaryModel_updated_peerPosterior j h hj
  simp only [ScoringRule.expectedScore_apply, quadraticScore_score, Fin.sum_univ_two, hq0, hq1,
    h00, h01, h10, h11]
  norm_num

end Cslib.GameTheory.Reputation
