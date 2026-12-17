/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF

/-!
# Multi-armed bandit transcripts, policies, and per-arm statistics

In a `K`-armed bandit problem (`ι` a finite type of arms), a learner interacts with an environment
over `T` rounds under *partial-information (bandit) feedback*: in each round the learner selects a
single arm `a : ι` and observes **only** the scalar feedback `value : ℝ` (loss or reward) of that
pulled arm (`BanditStep`), never the counterfactual values of the unpulled arms
([AuerCesaBianchiFischer2002, §2]; [AuerCesaBianchiFreundSchapire2002, §2];
[BubeckCesaBianchi2012, §1.1]).

Because both `DeterministicPolicy` (`List (BanditStep ι) → ι`) and `RandomizedPolicy`
(`List (BanditStep ι) → PMF ι`) take only the `List (BanditStep ι)` transcript of earlier rounds,
causality and single-arm bandit feedback are enforced directly by the type signature.

Protocol-specific models build on this core in sibling modules:

* `CslibFrontier.MachineLearning.OnlineLearning.Bandits.Oblivious`: oblivious-adversarial `[0, 1]`-
  loss bandit trajectories (`trajectoryPMF`, `expectedTotal`), `ObliviousBandit` (loss-convention
  `ObliviousBandit.pseudoRegret`), and loss-to-reward duality (`ObliviousBandit.toReward`,
  `obliviousRewardRegret`).
* `CslibFrontier.MachineLearning.OnlineLearning.Bandits.Stochastic`: Borel-measurable policies,
  `StochasticBandit` (reward-convention `StochasticBandit.pseudoRegret` and
  `StochasticBandit.ofLossLaw`), `runStochastic`, and Wald's regret decomposition.
* `CslibFrontier.MachineLearning.OnlineLearning.Bandits.BlockReduction`: partial-information
  block-exploration reduction bridging full-information online learners to `RandomizedPolicy` and
  `ObliviousBandit.pseudoRegret`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.BanditStep`: one round's single-arm observation
  (`arm` and `value`), with `[0, 1]` loss/reward polarity flip `BanditStep.flipFeedback`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.DeterministicPolicy`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.RandomizedPolicy`: causal partial-information
  bandit policies, with deterministic-to-randomized coercion `DeterministicPolicy.toRandomized`,
  feedback-polarity adapters (`flipFeedback`), and Kuhn behavioral mixing `RandomizedPolicy.mix`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.pullCount`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.feedbackSum`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.empiricalMean`: per-arm statistics of a bandit
  transcript.

## References

* [P. Auer, N. Cesa-Bianchi, P. Fischer, *Finite-Time Analysis of the Multiarmed Bandit
  Problem*][AuerCesaBianchiFischer2002]
* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset
open scoped BigOperators ENNReal

/-! ### Bandit transcripts, policies, and per-arm statistics -/

/-- One round's bandit observation: the arm `arm` pulled by the learner and the scalar feedback
`value` (loss or reward) observed on that arm alone. -/
structure BanditStep (ι : Type*) where
  /-- The arm pulled in that round. -/
  arm : ι
  /-- The scalar feedback (loss or reward) observed on `arm` in that round. -/
  value : ℝ

/-- Flip a `[0, 1]`-valued bandit observation between loss and reward conventions via
`v ↦ 1 - v`. -/
def BanditStep.flipFeedback {ι : Type*} (step : BanditStep ι) : BanditStep ι :=
  ⟨step.arm, 1 - step.value⟩

@[simp, scoped grind =]
theorem BanditStep.flipFeedback_mk {ι : Type*} (a : ι) (v : ℝ) :
    BanditStep.flipFeedback ⟨a, v⟩ = ⟨a, 1 - v⟩ := by
  rw [flipFeedback]

@[simp, scoped grind =]
theorem BanditStep.flipFeedback_arm {ι : Type*} (step : BanditStep ι) :
    step.flipFeedback.arm = step.arm := by
  rw [flipFeedback]

@[simp, scoped grind =]
theorem BanditStep.flipFeedback_value {ι : Type*} (step : BanditStep ι) :
    step.flipFeedback.value = 1 - step.value := by
  rw [flipFeedback]

@[simp, scoped grind =]
theorem BanditStep.flipFeedback_flipFeedback {ι : Type*} (step : BanditStep ι) :
    step.flipFeedback.flipFeedback = step := by
  cases step
  simp only [flipFeedback, sub_sub_cancel]

/-- A deterministic partial-information bandit policy: chooses the next arm solely as a function of
the list of `(arm, value)` observations from previous rounds. -/
structure DeterministicPolicy (ι : Type*) where
  /-- Next arm chosen after observing `hist`. -/
  choose : List (BanditStep ι) → ι

/-- A randomized partial-information bandit policy: maps the list of `(arm, value)` observations
from previous rounds to a discrete probability distribution over arms. -/
structure RandomizedPolicy (ι : Type*) where
  /-- Distribution over the next arm after observing `hist`. -/
  play : List (BanditStep ι) → PMF ι

/-- View a deterministic bandit policy as a randomized policy placing unit probability mass on its
chosen arm. -/
noncomputable def DeterministicPolicy.toRandomized {ι : Type*} (pol : DeterministicPolicy ι) :
    RandomizedPolicy ι :=
  ⟨fun hist => PMF.pure (pol.choose hist)⟩

@[simp, scoped grind =]
theorem DeterministicPolicy.toRandomized_play {ι : Type*} (pol : DeterministicPolicy ι)
    (hist : List (BanditStep ι)) :
    pol.toRandomized.play hist = PMF.pure (pol.choose hist) := by
  rw [toRandomized]

/-- Adapt a deterministic bandit policy between `[0, 1]`-loss and `[0, 1]`-reward feedback
conventions by transforming each observed scalar `v ↦ 1 - v`. -/
def DeterministicPolicy.flipFeedback {ι : Type*} (pol : DeterministicPolicy ι) :
    DeterministicPolicy ι :=
  ⟨fun hist => pol.choose (hist.map BanditStep.flipFeedback)⟩

@[simp, scoped grind =]
theorem DeterministicPolicy.flipFeedback_choose {ι : Type*} (pol : DeterministicPolicy ι)
    (hist : List (BanditStep ι)) :
    pol.flipFeedback.choose hist = pol.choose (hist.map BanditStep.flipFeedback) := by
  rw [flipFeedback]

@[simp, scoped grind =]
theorem DeterministicPolicy.flipFeedback_flipFeedback {ι : Type*} (pol : DeterministicPolicy ι) :
    pol.flipFeedback.flipFeedback = pol := by
  cases pol
  simp only [flipFeedback, List.map_map]
  congr 1
  funext hist
  simp only [Function.comp_def, BanditStep.flipFeedback_flipFeedback, List.map_id']

/-- Adapt a randomized bandit policy between `[0, 1]`-loss and `[0, 1]`-reward feedback conventions
by transforming each observed scalar `v ↦ 1 - v`. -/
def RandomizedPolicy.flipFeedback {ι : Type*} (pol : RandomizedPolicy ι) :
    RandomizedPolicy ι :=
  ⟨fun hist => pol.play (hist.map BanditStep.flipFeedback)⟩

@[simp, scoped grind =]
theorem RandomizedPolicy.flipFeedback_play {ι : Type*} (pol : RandomizedPolicy ι)
    (hist : List (BanditStep ι)) :
    pol.flipFeedback.play hist = pol.play (hist.map BanditStep.flipFeedback) := by
  rw [flipFeedback]

@[simp, scoped grind =]
theorem RandomizedPolicy.flipFeedback_flipFeedback {ι : Type*} (pol : RandomizedPolicy ι) :
    pol.flipFeedback.flipFeedback = pol := by
  cases pol
  simp only [flipFeedback, List.map_map]
  congr 1
  funext hist
  simp only [Function.comp_def, BanditStep.flipFeedback_flipFeedback, List.map_id']

@[simp, scoped grind =]
theorem DeterministicPolicy.toRandomized_flipFeedback {ι : Type*} (pol : DeterministicPolicy ι) :
    pol.flipFeedback.toRandomized = pol.toRandomized.flipFeedback := by
  simp only [toRandomized, DeterministicPolicy.flipFeedback, RandomizedPolicy.flipFeedback]

/-- Product of arm-selection probabilities assigned by `pol` along transcript `hist` given the
observed scalar feedback values recorded in `hist`. -/
noncomputable def RandomizedPolicy.historyLikelihood {ι : Type*} (pol : RandomizedPolicy ι)
    (hist : List (BanditStep ι)) : ℝ≥0∞ :=
  ∏ r : Fin hist.length, pol.play (hist.take r.val) (hist[r.val]).arm

@[simp, scoped grind =]
theorem RandomizedPolicy.historyLikelihood_nil {ι : Type*} (pol : RandomizedPolicy ι) :
    pol.historyLikelihood [] = 1 := by
  simp [historyLikelihood]

theorem RandomizedPolicy.historyLikelihood_append_singleton {ι : Type*} (pol : RandomizedPolicy ι)
    (hist : List (BanditStep ι)) (step : BanditStep ι) :
    pol.historyLikelihood (hist ++ [step]) =
      pol.historyLikelihood hist * pol.play hist step.arm := by
  unfold historyLikelihood
  have hlen : (hist ++ [step]).length = hist.length + 1 := by simp
  rw [Fintype.prod_equiv (finCongr hlen)
      (fun r : Fin (hist ++ [step]).length =>
        pol.play ((hist ++ [step]).take r.val) ((hist ++ [step])[r.val]).arm)
      (fun r : Fin (hist.length + 1) =>
        pol.play ((hist ++ [step]).take r.val)
          ((hist ++ [step])[r.val]'(by omega)).arm)
      (fun _ => rfl),
    Fin.prod_univ_castSucc]
  congr 1
  · refine prod_congr rfl fun r _ => ?_
    simp only [Fin.val_castSucc, List.take_append_of_le_length r.isLt.le,
      List.getElem_append_left r.isLt]
  · simp

theorem RandomizedPolicy.historyLikelihood_le_one {ι : Type*} (pol : RandomizedPolicy ι)
    (hist : List (BanditStep ι)) :
    pol.historyLikelihood hist ≤ 1 :=
  prod_le_one fun _ _ => PMF.coe_le_one _ _

/-- Posterior arm-selection `PMF` at transcript `hist` when the marginal likelihood is nonzero. -/
private noncomputable def RandomizedPolicy.mixPosterior {ι Ω : Type*} (μ : PMF Ω)
    (pol : Ω → RandomizedPolicy ι) (hist : List (BanditStep ι))
    (hZ : (∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist) ≠ 0) : PMF ι :=
  let Z : ℝ≥0∞ := ∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist
  have hZ_top : Z ≠ ⊤ := by
    have hle : Z ≤ ∑' ω : Ω, μ ω := tsum_le_tsum fun ω =>
      mul_le_of_le_one_right' ((pol ω).historyLikelihood_le_one hist)
    exact ne_top_of_le_ne_top (by simp [μ.tsum_coe]) hle
  ⟨fun a => (∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist * (pol ω).play hist a) / Z,
    by
      have hsum :
          (∑' a : ι,
            (∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist * (pol ω).play hist a) / Z) = 1 := by
        simp_rw [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, tsum_comm]
        simp_rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
        exact ENNReal.mul_inv_cancel hZ hZ_top
      exact hsum ▸ CompleteLattice.summable.hasSum⟩

/-- Behavioral mixture of a family of randomized policies `pol : Ω → RandomizedPolicy ι` under
prior `μ : PMF Ω`: at each transcript `hist`, weights `(pol ω).play hist` by the posterior weight
`μ ω * (pol ω).historyLikelihood hist`, falling back to `μ.bind fun ω => (pol ω).play hist` on
zero-likelihood transcripts. -/
noncomputable def RandomizedPolicy.mix {ι Ω : Type*} (μ : PMF Ω)
    (pol : Ω → RandomizedPolicy ι) : RandomizedPolicy ι where
  play hist :=
    open Classical in
    if hZ : (∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist) = 0 then
      μ.bind fun ω => (pol ω).play hist
    else
      RandomizedPolicy.mixPosterior μ pol hist hZ

/-- Posterior-weight identity for `RandomizedPolicy.mix`: multiplying `(mix μ pol).play hist a` by
the marginal transcript likelihood recovers the mixture's joint one-step likelihood unconditionally
(including when the marginal likelihood is `0`). -/
theorem RandomizedPolicy.mul_mix_play {ι Ω : Type*} (μ : PMF Ω) (pol : Ω → RandomizedPolicy ι)
    (hist : List (BanditStep ι)) (a : ι) :
    (∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist) *
        (RandomizedPolicy.mix μ pol).play hist a =
      ∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist * (pol ω).play hist a := by
  classical
  set Z : ℝ≥0∞ := ∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist
  by_cases hZ : Z = 0
  · rw [hZ, zero_mul]
    have hzero : ∀ ω : Ω, μ ω * (pol ω).historyLikelihood hist = 0 := tsum_eq_zero_iff.mp hZ
    symm
    exact tsum_eq_zero_iff.mpr fun ω => by rw [hzero ω, zero_mul]
  · have hZ_top : Z ≠ ⊤ := by
      have hle : Z ≤ ∑' ω : Ω, μ ω := tsum_le_tsum fun ω =>
        mul_le_of_le_one_right' ((pol ω).historyLikelihood_le_one hist)
      exact ne_top_of_le_ne_top (by simp [μ.tsum_coe]) hle
    have hplay : (RandomizedPolicy.mix μ pol).play hist =
        RandomizedPolicy.mixPosterior μ pol hist hZ := by
      unfold mix
      exact dite_eq_right hZ
    rw [hplay]
    change Z * ((∑' ω : Ω, μ ω * (pol ω).historyLikelihood hist * (pol ω).play hist a) / Z) = _
    exact ENNReal.mul_div_cancel hZ hZ_top

section Stats

variable {ι : Type*} [DecidableEq ι]

/-- Number of times arm `i` was pulled in `hist`. -/
def pullCount (hist : List (BanditStep ι)) (i : ι) : ℕ :=
  hist.countP (fun s => decide (s.arm = i))

/-- Cumulative scalar feedback observed on arm `i` in `hist`. -/
def feedbackSum (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  (hist.map fun s => if s.arm = i then s.value else 0).sum

/-- Empirical mean feedback observed on arm `i` in `hist` (`0` when `pullCount hist i = 0`). -/
noncomputable def empiricalMean (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  feedbackSum hist i / pullCount hist i

theorem empiricalMean_def (hist : List (BanditStep ι)) (i : ι) :
    empiricalMean hist i = feedbackSum hist i / pullCount hist i := by
  rw [empiricalMean]

@[simp]
theorem pullCount_nil (i : ι) : pullCount ([] : List (BanditStep ι)) i = 0 := by
  simp [pullCount]

@[simp]
theorem pullCount_cons (s : BanditStep ι) (hist : List (BanditStep ι)) (i : ι) :
    pullCount (s :: hist) i = pullCount hist i + if s.arm = i then 1 else 0 := by
  simp [pullCount, List.countP_cons]

@[simp]
theorem pullCount_append (h₁ h₂ : List (BanditStep ι)) (i : ι) :
    pullCount (h₁ ++ h₂) i = pullCount h₁ i + pullCount h₂ i := by
  simp [pullCount, List.countP_append]

theorem pullCount_singleton (s : BanditStep ι) (i : ι) :
    pullCount [s] i = if s.arm = i then 1 else 0 := by
  simp [pullCount]

theorem pullCount_le_length (hist : List (BanditStep ι)) (i : ι) :
    pullCount hist i ≤ hist.length :=
  List.countP_le_length

@[simp]
theorem feedbackSum_nil (i : ι) : feedbackSum ([] : List (BanditStep ι)) i = 0 := by
  simp [feedbackSum]

@[simp]
theorem feedbackSum_cons (s : BanditStep ι) (hist : List (BanditStep ι)) (i : ι) :
    feedbackSum (s :: hist) i = (if s.arm = i then s.value else 0) + feedbackSum hist i := by
  simp [feedbackSum]

@[simp]
theorem feedbackSum_append (h₁ h₂ : List (BanditStep ι)) (i : ι) :
    feedbackSum (h₁ ++ h₂) i = feedbackSum h₁ i + feedbackSum h₂ i := by
  simp [feedbackSum, List.map_append, List.sum_append]

theorem feedbackSum_singleton (s : BanditStep ι) (i : ι) :
    feedbackSum [s] i = if s.arm = i then s.value else 0 := by
  simp [feedbackSum]

@[simp]
theorem empiricalMean_nil (i : ι) : empiricalMean ([] : List (BanditStep ι)) i = 0 := by
  simp [empiricalMean]

/-- Across all arms, pull counts partition the transcript length. -/
theorem sum_pullCount_eq_length [Fintype ι] (hist : List (BanditStep ι)) :
    ∑ i : ι, pullCount hist i = hist.length := by
  induction hist with
  | nil => simp
  | cons _ _ ih => simp [pullCount_cons, sum_add_distrib, ih]

/-- Across all arms, per-arm feedback sums partition the total observed feedback. -/
theorem sum_feedbackSum_eq [Fintype ι] (hist : List (BanditStep ι)) :
    ∑ i : ι, feedbackSum hist i = (hist.map BanditStep.value).sum := by
  induction hist with
  | nil => simp
  | cons _ _ ih => simp [feedbackSum_cons, sum_add_distrib, ih]

theorem pullCount_ofFn {n : ℕ} (f : Fin n → BanditStep ι) (i : ι) :
    pullCount (List.ofFn f) i = (univ.filter fun r : Fin n => (f r).arm = i).card := by
  simp [pullCount, List.countP_ofFn]

theorem feedbackSum_ofFn {n : ℕ} (f : Fin n → BanditStep ι) (i : ι) :
    feedbackSum (List.ofFn f) i = ∑ r : Fin n, if (f r).arm = i then (f r).value else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, feedbackSum_cons, ih, Fin.sum_univ_succ]

end Stats

end Cslib.MachineLearning.OnlineLearning.Bandits
