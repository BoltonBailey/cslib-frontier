/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.Basic
import CslibFrontier.Probability.Azuma
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith

/-!
# Oblivious-adversarial multi-armed bandit protocol

An oblivious adversary fixes a feedback table `env : ℕ → ι → ℝ` (losses or rewards, typically in
`[0, 1]`) before interaction begins. Running a `RandomizedPolicy ι` for `T` rounds induces the
sequential arm-trajectory distribution `trajectoryPMF pol env T : PMF (Fin T → ι)` and expected
cumulative feedback `expectedTotal pol env T` ([AuerCesaBianchiFreundSchapire2002, §2];
[BubeckCesaBianchi2012, §1.1, §3]). Deterministic policies embed via
`DeterministicPolicy.toRandomized` (`trajectoryPMF_toRandomized`, `expectedTotal_toRandomized`),
and arbitrary mixtures of randomized policies realize as single causal policies via
`RandomizedPolicy.mix` (`trajectoryPMF_mix`, `expectedTotal_mix`).

**Loss vs. reward convention:** `ObliviousBandit` uses `[0, 1]`-bounded **losses**, so
`ObliviousBandit.pseudoRegret` measures excess expected loss `𝔼[∑ ℓ_t(I_t)] - min_i ∑ ℓ_t(i)`
(contrast `StochasticBandit.pseudoRegret` in `Bandits.Stochastic`, which uses `[0, 1]`-bounded
**rewards**). `ObliviousBandit.toReward` and `ObliviousBandit.ofReward` convert between `[0, 1]`
losses and `[0, 1]` rewards via `v ↦ 1 - v`, and
`ObliviousBandit.pseudoRegret_flipFeedback_eq_obliviousRewardRegret` identifies loss-convention
`ObliviousBandit.pseudoRegret` with reward-convention `obliviousRewardRegret` under
`RandomizedPolicy.flipFeedback`.

Since the best single-arm comparator is deterministic against an oblivious environment, expected
regret coincides with pseudo-regret (`ObliviousBandit.pseudoRegret_eq_expectedRegret`,
`ObliviousBandit.pseudoRegret_eq_sup_regretAt`). This module also provides the trajectory prefix
helper `prefixHistory` and reward-table regret definitions `bestCumReward` /
`obliviousRewardRegret` used by loss-based and reward-based `EXP3`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.historyOfArms`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.prefixHistory`: transcript reconstruction along an
  oblivious feedback table.
* `Cslib.MachineLearning.OnlineLearning.Bandits.DeterministicPolicy.runOblivious`: deterministic
  execution against an oblivious feedback table.
* `Cslib.MachineLearning.OnlineLearning.Bandits.trajectoryPMF`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.expectedTotal`: sequential arm-trajectory `PMF` and
  expected cumulative feedback on an oblivious table.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ObliviousBandit`: `[0, 1]`-loss oblivious
  adversarial bandit environment, its loss-convention regret / pseudo-regret, and loss-to-reward
  conversions (`ObliviousBandit.toReward`, `ObliviousBandit.ofReward`).
* `Cslib.MachineLearning.OnlineLearning.Bandits.bestCumReward`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.obliviousRewardRegret`: hindsight maximum cumulative
  reward and expected weak regret on oblivious reward tables.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.trajectoryPMF_toRandomized`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.expectedTotal_toRandomized`: deterministic-policy
  collapse of `trajectoryPMF` and `expectedTotal`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.trajectoryPMF_mix`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.expectedTotal_mix`: Kuhn behavioral-mixture
  equivalence for `RandomizedPolicy.mix`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.expectedTotal_succ`: one-step conditional
  expectation recursion for `expectedTotal`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.expectedTotal_eq_sum_of_subsingleton`: single-arm
  boundary identity.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ObliviousBandit.pseudoRegret_eq_expectedRegret`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.ObliviousBandit.pseudoRegret_eq_sup_regretAt`:
  equivalence of oblivious expected regret, pseudo-regret, and worst-comparator regret.
* `ObliviousBandit.pseudoRegret_flipFeedback_eq_obliviousRewardRegret`: exact loss-vs-reward
  duality between `ObliviousBandit.pseudoRegret` and `obliviousRewardRegret`.

## References

* [P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*][AuerCesaBianchiFreundSchapire2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset
open scoped BigOperators

/-! ### Oblivious-adversarial bandit protocol -/

section Oblivious

/-- Reconstruct the bandit transcript observed along arm sequence `traj : Fin T → ι` against an
oblivious feedback table `env : ℕ → ι → ℝ`. Only `env t (traj t)` is recorded at round `t`. -/
def historyOfArms {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) :
    List (BanditStep ι) :=
  List.ofFn fun t => ⟨traj t, env t (traj t)⟩

theorem historyOfArms_def {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) :
    historyOfArms env traj = List.ofFn fun t => ⟨traj t, env t (traj t)⟩ := by
  rw [historyOfArms]

@[simp]
theorem historyOfArms_zero {ι : Type*} (env : ℕ → ι → ℝ) (traj : Fin 0 → ι) :
    historyOfArms env traj = [] := by
  simp [historyOfArms]

theorem historyOfArms_snoc {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (a : ι) :
    historyOfArms env (Fin.snoc (α := fun _ => ι) traj a) =
      historyOfArms env traj ++ [⟨a, env T a⟩] := by
  rw [historyOfArms, List.ofFn_succ']
  simp [historyOfArms, Fin.snoc_castSucc, Fin.snoc_last]

@[simp]
theorem length_historyOfArms {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) :
    (historyOfArms env traj).length = T := by
  simp [historyOfArms]

/-- Prefix of a finite trajectory `traj : Fin T → ι` of length `s ≤ T` against oblivious feedback
table `env : ℕ → ι → ℝ`. -/
def prefixHistory {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (s : ℕ) (hs : s ≤ T) :
    List (BanditStep ι) :=
  List.ofFn fun r : Fin s => ⟨traj ⟨r.val, r.isLt.trans_le hs⟩,
    env r.val (traj ⟨r.val, r.isLt.trans_le hs⟩)⟩

theorem prefixHistory_def {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (s : ℕ)
    (hs : s ≤ T) :
    prefixHistory env traj s hs =
      List.ofFn fun r : Fin s => ⟨traj ⟨r.val, r.isLt.trans_le hs⟩,
        env r.val (traj ⟨r.val, r.isLt.trans_le hs⟩)⟩ := by
  rw [prefixHistory]

@[simp]
theorem prefixHistory_zero {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι)
    (h0 : 0 ≤ T) :
    prefixHistory env traj 0 h0 = [] := by
  simp [prefixHistory]

theorem prefixHistory_succ {ι : Type*} (env : ℕ → ι → ℝ) {T s : ℕ} (traj : Fin T → ι)
    (hs : s + 1 ≤ T) :
    prefixHistory env traj (s + 1) hs =
      prefixHistory env traj s (Nat.le_of_succ_le hs) ++
        [⟨traj ⟨s, hs⟩, env s (traj ⟨s, hs⟩)⟩] :=
  List.ofFn_succ_last

theorem prefixHistory_snoc_of_le {ι : Type*} (env : ℕ → ι → ℝ) {T s : ℕ} (traj : Fin T → ι)
    (a : ι) {hs : s ≤ T} (hs' : s ≤ T + 1) :
    prefixHistory env (Fin.snoc (α := fun _ => ι) traj a) s hs' = prefixHistory env traj s hs := by
  unfold prefixHistory
  congr 1
  funext r
  have hcast : (⟨r.val, r.isLt.trans_le hs'⟩ : Fin (T + 1)) =
      (⟨r.val, r.isLt.trans_le hs⟩ : Fin T).castSucc := rfl
  rw [hcast, Fin.snoc_castSucc]

theorem prefixHistory_snoc_last {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) (a : ι)
    (hT : T ≤ T + 1) :
    prefixHistory env (Fin.snoc (α := fun _ => ι) traj a) T hT = historyOfArms env traj := by
  rw [prefixHistory, historyOfArms_def]
  congr 1
  funext r
  have hcast : (⟨r.val, r.isLt.trans_le hT⟩ : Fin (T + 1)) = r.castSucc := rfl
  rw [hcast, Fin.snoc_castSucc]

/-- Sequential arm-trajectory distribution induced by `pol : RandomizedPolicy ι` over `T` rounds
against an oblivious feedback table `env : ℕ → ι → ℝ`, defined via
`Cslib.Probability.PMF.seqProcess`. -/
noncomputable def trajectoryPMF {ι : Type*} (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ)
    (T : ℕ) : PMF (Fin T → ι) :=
  Cslib.Probability.PMF.seqProcess (fun _ prev => pol.play (historyOfArms env prev)) T

@[simp]
theorem trajectoryPMF_zero {ι : Type*} (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ) :
    trajectoryPMF pol env 0 = PMF.pure Fin.elim0 := by
  rw [trajectoryPMF, Cslib.Probability.PMF.seqProcess]

theorem trajectoryPMF_succ {ι : Type*} (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ) (T : ℕ) :
    trajectoryPMF pol env (T + 1) =
      (trajectoryPMF pol env T).bind fun prev =>
        (pol.play (historyOfArms env prev)).map (Fin.snoc (α := fun _ => ι) prev) := by
  rw [trajectoryPMF, Cslib.Probability.PMF.seqProcess]
  rfl

/-- Expected cumulative feedback collected by `pol` over `T` rounds on `env`. -/
noncomputable def expectedTotal {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  ∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal * ∑ t : Fin T, env t (traj t)

theorem expectedTotal_def {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    expectedTotal pol env T =
      ∑ traj : Fin T → ι, (trajectoryPMF pol env T traj).toReal * ∑ t : Fin T, env t (traj t) := by
  rw [expectedTotal]

@[simp]
theorem expectedTotal_zero {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ) :
    expectedTotal pol env 0 = 0 := by
  simp [expectedTotal]

/-- One-step tower property for `expectedTotal`: round `T`'s expected contribution conditions on the
earlier `T`-round trajectory `prev`. -/
theorem expectedTotal_succ {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    expectedTotal pol env (T + 1) =
      expectedTotal pol env T +
        ∑ prev : Fin T → ι, (trajectoryPMF pol env T prev).toReal *
          ∑ a : ι, (pol.play (historyOfArms env prev) a).toReal * env T a := by
  unfold expectedTotal
  rw [trajectoryPMF_succ, Cslib.Probability.PMF.sum_bind_mul]
  have hstep (prev : Fin T → ι) :
      (∑ b : Fin (T + 1) → ι,
          (((pol.play (historyOfArms env prev)).map (Fin.snoc (α := fun _ => ι) prev)) b).toReal *
            ∑ t : Fin (T + 1), env t (b t)) =
        (∑ t : Fin T, env t (prev t)) +
          ∑ a : ι, (pol.play (historyOfArms env prev) a).toReal * env T a := by
    rw [Cslib.Probability.PMF.sum_map_mul]
    simp_rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, mul_add,
      sum_add_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  simp only [hstep, mul_add, sum_add_distrib]

theorem expectedTotal_nonneg {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    {env : ℕ → ι → ℝ} {T : ℕ} (h0 : ∀ t < T, ∀ i, 0 ≤ env t i) :
    0 ≤ expectedTotal pol env T :=
  sum_nonneg fun traj _ => mul_nonneg ENNReal.toReal_nonneg
    (sum_nonneg fun t _ => h0 t t.isLt (traj t))

/-- With a single arm (`Subsingleton ι`), every trajectory picks that arm, so `expectedTotal`
equals the arm's cumulative feedback. -/
theorem expectedTotal_eq_sum_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι]
    (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    expectedTotal pol env T = ∑ t ∈ range T, env t i := by
  have htraj : ∀ traj : Fin T → ι,
      (∑ t : Fin T, env t (traj t)) = ∑ t ∈ range T, env t i := fun traj => by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ => by rw [Subsingleton.elim (traj t) i]
  simp only [expectedTotal_def, htraj, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Execute deterministic policy `pol` for `T` rounds against an oblivious feedback table
`env : ℕ → ι → ℝ`, returning the resulting `T`-round arm sequence. -/
def DeterministicPolicy.runOblivious {ι : Type*} (pol : DeterministicPolicy ι)
    (env : ℕ → ι → ℝ) : (T : ℕ) → Fin T → ι
  | 0 => Fin.elim0
  | T + 1 =>
      let prev := pol.runOblivious env T
      Fin.snoc (α := fun _ => ι) prev (pol.choose (historyOfArms env prev))

@[simp, scoped grind =]
theorem DeterministicPolicy.runOblivious_zero {ι : Type*} (pol : DeterministicPolicy ι)
    (env : ℕ → ι → ℝ) :
    pol.runOblivious env 0 = Fin.elim0 := by
  rw [runOblivious]

theorem DeterministicPolicy.runOblivious_succ {ι : Type*} (pol : DeterministicPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    pol.runOblivious env (T + 1) =
      Fin.snoc (α := fun _ => ι) (pol.runOblivious env T)
        (pol.choose (historyOfArms env (pol.runOblivious env T))) := by
  rw [runOblivious]

@[simp, scoped grind =]
theorem DeterministicPolicy.runOblivious_castSucc {ι : Type*} (pol : DeterministicPolicy ι)
    (env : ℕ → ι → ℝ) {T : ℕ} (t : Fin T) :
    pol.runOblivious env (T + 1) t.castSucc = pol.runOblivious env T t := by
  simp only [runOblivious_succ, Fin.snoc_castSucc]

@[simp, scoped grind =]
theorem DeterministicPolicy.runOblivious_last {ι : Type*} (pol : DeterministicPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    pol.runOblivious env (T + 1) (Fin.last T) =
      pol.choose (historyOfArms env (pol.runOblivious env T)) := by
  simp only [runOblivious_succ, Fin.snoc_last]

@[simp, scoped grind =]
theorem trajectoryPMF_toRandomized {ι : Type*} (pol : DeterministicPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    trajectoryPMF pol.toRandomized env T = PMF.pure (pol.runOblivious env T) := by
  induction T with
  | zero => simp only [trajectoryPMF_zero, DeterministicPolicy.runOblivious_zero]
  | succ T ih =>
    simp only [trajectoryPMF_succ, ih, DeterministicPolicy.toRandomized_play,
      DeterministicPolicy.runOblivious_succ, PMF.pure_bind, PMF.pure_map]

@[simp, scoped grind =]
theorem expectedTotal_toRandomized {ι : Type*} [Fintype ι] (pol : DeterministicPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    expectedTotal pol.toRandomized env T = ∑ t : Fin T, env t (pol.runOblivious env T t) := by
  rw [expectedTotal_def, trajectoryPMF_toRandomized]
  exact Cslib.Probability.PMF.sum_pure_toReal_mul (mem_univ _) _

/-- One-step factorization of `trajectoryPMF` at an extended trajectory `Fin.snoc prev a`. -/
theorem trajectoryPMF_apply_snoc {ι : Type*} (pol : RandomizedPolicy ι) (env : ℕ → ι → ℝ)
    {T : ℕ} (prev : Fin T → ι) (a : ι) :
    trajectoryPMF pol env (T + 1) (Fin.snoc (α := fun _ => ι) prev a) =
      trajectoryPMF pol env T prev * pol.play (historyOfArms env prev) a := by
  rw [trajectoryPMF_succ, PMF.bind_apply, tsum_eq_single prev]
  · rw [PMF.map_apply, tsum_eq_single a]
    · simp only [↓reduceIte]
    · intro a' ha'
      have hne : Fin.snoc (α := fun _ => ι) prev a ≠ Fin.snoc (α := fun _ => ι) prev a' := by
        intro h
        have hlast := congrFun h (Fin.last T)
        simp only [Fin.snoc_last] at hlast
        exact ha' hlast.symm
      simp only [hne, ↓reduceIte]
  · intro prev' hprev'
    have hzero :
        ((pol.play (historyOfArms env prev')).map (Fin.snoc (α := fun _ => ι) prev'))
          (Fin.snoc (α := fun _ => ι) prev a) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun a' => ?_
      have hne : Fin.snoc (α := fun _ => ι) prev a ≠ Fin.snoc (α := fun _ => ι) prev' a' := by
        intro h
        apply hprev'
        funext t
        have ht := congrFun h t.castSucc
        simp only [Fin.snoc_castSucc] at ht
        exact ht.symm
      simp only [hne, ↓reduceIte]
    rw [hzero, mul_zero]

/-- Along any oblivious feedback table `env`, the probability mass of trajectory `traj` equals
`pol.historyLikelihood (historyOfArms env traj)`. -/
theorem trajectoryPMF_apply_eq_historyLikelihood {ι : Type*} (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) :
    trajectoryPMF pol env T traj = pol.historyLikelihood (historyOfArms env traj) := by
  induction T with
  | zero =>
    have htraj : traj = Fin.elim0 := Subsingleton.elim _ _
    subst htraj
    simp only [trajectoryPMF_zero, PMF.pure_apply_self, historyOfArms_zero,
      RandomizedPolicy.historyLikelihood_nil]
  | succ T ih =>
    have hsnoc : Fin.snoc (α := fun _ => ι) (Fin.init traj) (traj (Fin.last T)) = traj :=
      Fin.snoc_init_self traj
    rw [← hsnoc, trajectoryPMF_apply_snoc, ih, historyOfArms_snoc,
      RandomizedPolicy.historyLikelihood_append_singleton]

/-- **Kuhn behavioral-mixture equivalence for oblivious bandits**: running the behavioral mixture
`RandomizedPolicy.mix μ pol` induces the exact mixture trajectory distribution
`μ.bind fun ω => trajectoryPMF (pol ω) env T`. -/
theorem trajectoryPMF_mix {ι Ω : Type*} (μ : PMF Ω) (pol : Ω → RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    trajectoryPMF (RandomizedPolicy.mix μ pol) env T =
      μ.bind fun ω => trajectoryPMF (pol ω) env T := by
  induction T with
  | zero =>
    ext traj
    have htraj : traj = Fin.elim0 := Subsingleton.elim _ _
    subst htraj
    simp only [trajectoryPMF_zero, PMF.bind_const]
  | succ T ih =>
    ext traj
    have hsnoc : Fin.snoc (α := fun _ => ι) (Fin.init traj) (traj (Fin.last T)) = traj :=
      Fin.snoc_init_self traj
    rw [← hsnoc, trajectoryPMF_apply_snoc, ih, PMF.bind_apply, PMF.bind_apply]
    simp_rw [trajectoryPMF_apply_eq_historyLikelihood]
    rw [RandomizedPolicy.mul_mix_play]
    refine tsum_congr fun ω => ?_
    rw [historyOfArms_snoc, RandomizedPolicy.historyLikelihood_append_singleton, mul_assoc]

/-- Expected cumulative feedback of `RandomizedPolicy.mix μ pol` equals the `μ`-average of the
component policies' expected cumulative feedbacks. -/
theorem expectedTotal_mix {ι Ω : Type*} [Fintype ι] [Fintype Ω] (μ : PMF Ω)
    (pol : Ω → RandomizedPolicy ι) (env : ℕ → ι → ℝ) (T : ℕ) :
    expectedTotal (RandomizedPolicy.mix μ pol) env T =
      ∑ ω : Ω, (μ ω).toReal * expectedTotal (pol ω) env T := by
  simp only [expectedTotal_def, trajectoryPMF_mix, Cslib.Probability.PMF.sum_bind_mul]

theorem historyOfArms_one_sub {ι : Type*} (env : ℕ → ι → ℝ) {T : ℕ} (traj : Fin T → ι) :
    historyOfArms (fun t i => 1 - env t i) traj =
      (historyOfArms env traj).map BanditStep.flipFeedback := by
  simp only [historyOfArms, List.map_ofFn]
  congr 1
  funext t
  simp only [Function.comp_apply, BanditStep.flipFeedback_mk]

theorem trajectoryPMF_flipFeedback {ι : Type*} (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    trajectoryPMF pol.flipFeedback env T = trajectoryPMF pol (fun t i => 1 - env t i) T := by
  induction T with
  | zero => simp only [trajectoryPMF_zero]
  | succ T ih =>
    simp only [trajectoryPMF_succ, ih, RandomizedPolicy.flipFeedback_play, historyOfArms_one_sub]

theorem expectedTotal_flipFeedback {ι : Type*} [Fintype ι] (pol : RandomizedPolicy ι)
    (env : ℕ → ι → ℝ) (T : ℕ) :
    expectedTotal pol.flipFeedback env T =
      (T : ℝ) - expectedTotal pol (fun t i => 1 - env t i) T := by
  simp only [expectedTotal_def, trajectoryPMF_flipFeedback]
  have hpt (traj : Fin T → ι) :
      (∑ t : Fin T, env t (traj t)) = (T : ℝ) - ∑ t : Fin T, (1 - env t (traj t)) := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sub_sub_cancel]
  simp_rw [hpt]
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- An oblivious adversarial `K`-armed bandit environment with `[0, 1]`-bounded **losses**
([BubeckCesaBianchi2012, §1.1, §3], locator not re-verified against primary PDF). Use
`ObliviousBandit.toReward` and `ObliviousBandit.ofReward` to convert between `[0, 1]`-loss and
`[0, 1]`-reward conventions. -/
structure ObliviousBandit (ι : Type*) where
  /-- Round-by-round loss assignment fixed before interaction begins. -/
  loss : ℕ → ι → ℝ
  /-- Every arm's loss in every round lies in `[0, 1]`. -/
  mem_unitInterval : ∀ t i, loss t i ∈ Set.Icc (0 : ℝ) 1

namespace ObliviousBandit

variable {ι : Type*} (E : ObliviousBandit ι)

/-- Dual `[0, 1]`-valued reward table `g_t(i) = 1 - E.loss t i` associated with a `[0, 1]`-loss
oblivious bandit `E`. -/
def toReward (t : ℕ) (i : ι) : ℝ :=
  1 - E.loss t i

@[simp, scoped grind =]
theorem toReward_apply (t : ℕ) (i : ι) : E.toReward t i = 1 - E.loss t i := by
  rw [toReward]

theorem toReward_mem_unitInterval (t : ℕ) (i : ι) : E.toReward t i ∈ Set.Icc (0 : ℝ) 1 := by
  have h01 := E.mem_unitInterval t i
  exact ⟨by rw [toReward_apply]; linarith [h01.2], by rw [toReward_apply]; linarith [h01.1]⟩

/-- Construct a `[0, 1]`-loss `ObliviousBandit` from a `[0, 1]`-valued reward table
`g : ℕ → ι → ℝ` via `loss t i = 1 - g t i`. -/
def ofReward (g : ℕ → ι → ℝ) (hg : ∀ t i, g t i ∈ Set.Icc (0 : ℝ) 1) : ObliviousBandit ι where
  loss t i := 1 - g t i
  mem_unitInterval t i := ⟨by linarith [(hg t i).2], by linarith [(hg t i).1]⟩

@[simp, scoped grind =]
theorem ofReward_loss (g : ℕ → ι → ℝ) (hg : ∀ t i, g t i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : ι) :
    (ofReward g hg).loss t i = 1 - g t i := by
  rw [ofReward]

@[simp, scoped grind =]
theorem toReward_ofReward (g : ℕ → ι → ℝ) (hg : ∀ t i, g t i ∈ Set.Icc (0 : ℝ) 1) :
    (ofReward g hg).toReward = g := by
  funext t i
  simp only [toReward_apply, ofReward_loss, sub_sub_cancel]

@[simp, scoped grind =]
theorem ofReward_toReward : ofReward E.toReward E.toReward_mem_unitInterval = E := by
  cases E
  simp only [ofReward, toReward, sub_sub_cancel]

/-- Cumulative loss of fixed arm `i` over the first `T` rounds. -/
def cumLoss (T : ℕ) (i : ι) : ℝ :=
  ∑ t ∈ range T, E.loss t i

theorem cumLoss_def (T : ℕ) (i : ι) : E.cumLoss T i = ∑ t ∈ range T, E.loss t i := by
  rw [cumLoss]

/-- Minimum cumulative loss of any single fixed arm in hindsight over `T` rounds. -/
noncomputable def bestCumLoss [Fintype ι] [Nonempty ι] (T : ℕ) : ℝ :=
  univ.inf' univ_nonempty (E.cumLoss T)

theorem bestCumLoss_def [Fintype ι] [Nonempty ι] (T : ℕ) :
    E.bestCumLoss T = univ.inf' univ_nonempty (E.cumLoss T) := by
  rw [bestCumLoss]

/-- Expected cumulative loss of policy `pol` on `E` over `T` rounds. -/
noncomputable def expectedLoss [Fintype ι] (pol : RandomizedPolicy ι) (T : ℕ) : ℝ :=
  expectedTotal pol E.loss T

theorem expectedLoss_def [Fintype ι] (pol : RandomizedPolicy ι) (T : ℕ) :
    E.expectedLoss pol T = expectedTotal pol E.loss T := by
  rw [expectedLoss]

/-- Expected regret of `pol` against comparator arm `i` over `T` rounds. -/
noncomputable def regretAt [Fintype ι] (pol : RandomizedPolicy ι) (T : ℕ) (i : ι) : ℝ :=
  E.expectedLoss pol T - E.cumLoss T i

theorem regretAt_def [Fintype ι] (pol : RandomizedPolicy ι) (T : ℕ) (i : ι) :
    E.regretAt pol T i = expectedTotal pol E.loss T - ∑ t ∈ range T, E.loss t i := by
  rw [regretAt, expectedLoss, cumLoss]

/-- **Loss-convention** pseudo-regret `𝔼[∑_{t < T} ℓ_t(I_t)] - min_{i} ∑_{t < T} ℓ_t(i)` of `pol`
over `T` rounds on the `[0, 1]`-loss environment `E` ([BubeckCesaBianchi2012, (1.1), §3], locator
not re-verified against primary PDF).

Contrast `StochasticBandit.pseudoRegret` (which uses `[0, 1]`-bounded **rewards**); see
`ObliviousBandit.pseudoRegret_flipFeedback_eq_obliviousRewardRegret` for the exact correspondence
with reward-convention `obliviousRewardRegret`. -/
noncomputable def pseudoRegret [Fintype ι] [Nonempty ι] (pol : RandomizedPolicy ι) (T : ℕ) : ℝ :=
  E.expectedLoss pol T - E.bestCumLoss T

theorem pseudoRegret_def [Fintype ι] [Nonempty ι] (pol : RandomizedPolicy ι) (T : ℕ) :
    E.pseudoRegret pol T = E.expectedLoss pol T - E.bestCumLoss T := by
  rw [pseudoRegret]

/-- Pseudo-regret of a behavioral mixture `RandomizedPolicy.mix μ pol` equals the `μ`-average of
its component pseudo-regrets. -/
theorem pseudoRegret_mix [Fintype ι] [Nonempty ι] {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (pol : Ω → RandomizedPolicy ι) (T : ℕ) :
    E.pseudoRegret (RandomizedPolicy.mix μ pol) T =
      ∑ ω : Ω, (μ ω).toReal * E.pseudoRegret (pol ω) T := by
  simp only [pseudoRegret, expectedLoss, expectedTotal_mix, mul_sub, sum_sub_distrib, ← sum_mul,
    Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Expected regret `𝔼[∑_{t < T} ℓ_t(I_t) - min_i ∑_{t < T} ℓ_t(i)]` against an oblivious
environment equals `pseudoRegret` because the hindsight comparator `bestCumLoss` is
deterministic. -/
theorem pseudoRegret_eq_expectedRegret [Fintype ι] [Nonempty ι] (pol : RandomizedPolicy ι)
    (T : ℕ) :
    E.pseudoRegret pol T =
      ∑ traj : Fin T → ι, (trajectoryPMF pol E.loss T traj).toReal *
        ((∑ t : Fin T, E.loss t (traj t)) - E.bestCumLoss T) := by
  simp only [pseudoRegret, expectedLoss, expectedTotal, mul_sub, sum_sub_distrib, ← sum_mul,
    Cslib.Probability.PMF.sum_toReal, one_mul]

/-- `pseudoRegret` equals the maximum of `regretAt pol T i` across all comparator arms `i : ι`. -/
theorem pseudoRegret_eq_sup_regretAt [Fintype ι] [Nonempty ι] (pol : RandomizedPolicy ι)
    (T : ℕ) :
    E.pseudoRegret pol T = univ.sup' univ_nonempty (E.regretAt pol T) := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (E.cumLoss T)
    have hle := le_sup' (E.regretAt pol T) (mem_univ i)
    unfold pseudoRegret bestCumLoss regretAt at *
    linarith
  · refine (Finset.sup'_le_iff _ _).mpr fun i _ => ?_
    have hle := inf'_le (E.cumLoss T) (mem_univ i)
    unfold pseudoRegret bestCumLoss regretAt at *
    linarith

/-- Bounding `regretAt` uniformly by `B` against every arm `i` bounds `pseudoRegret` by `B`. -/
theorem pseudoRegret_le_of_forall [Fintype ι] [Nonempty ι] {pol : RandomizedPolicy ι} {T : ℕ}
    {B : ℝ} (h : ∀ i : ι, E.regretAt pol T i ≤ B) :
    E.pseudoRegret pol T ≤ B := by
  rw [E.pseudoRegret_eq_sup_regretAt]
  exact (Finset.sup'_le_iff _ _).mpr fun i _ => h i

end ObliviousBandit

/-- Maximum single-arm cumulative reward `G_max = max_i ∑_{t < T} g t i`. -/
noncomputable def bestCumReward {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun i => ∑ t ∈ range T, g t i

theorem bestCumReward_def {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ι → ℝ) (T : ℕ) :
    bestCumReward g T = univ.sup' univ_nonempty fun i => ∑ t ∈ range T, g t i := by
  rw [bestCumReward]

theorem bestCumReward_zero {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ι → ℝ) :
    bestCumReward g 0 = 0 := by
  simp [bestCumReward]

theorem le_bestCumReward {ι : Type*} [Fintype ι] [Nonempty ι] (g : ℕ → ι → ℝ) (T : ℕ) (i : ι) :
    ∑ t ∈ range T, g t i ≤ bestCumReward g T :=
  le_sup' (fun j => ∑ t ∈ range T, g t j) (mem_univ i)

/-- Expected weak regret `G_max - 𝔼[∑_{t < T} g_t(I_t)]` on oblivious rewards `g`. -/
noncomputable def obliviousRewardRegret {ι : Type*} [Fintype ι] [Nonempty ι]
    (pol : RandomizedPolicy ι) (g : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  bestCumReward g T - expectedTotal pol g T

theorem obliviousRewardRegret_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (pol : RandomizedPolicy ι) (g : ℕ → ι → ℝ) (T : ℕ) :
    obliviousRewardRegret pol g T = bestCumReward g T - expectedTotal pol g T := by
  rw [obliviousRewardRegret]

theorem obliviousRewardRegret_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (pol : RandomizedPolicy ι) (g : ℕ → ι → ℝ) :
    obliviousRewardRegret pol g 0 = 0 := by
  simp [obliviousRewardRegret, bestCumReward_zero]

/-- Maximum cumulative reward on `E.toReward` equals `T - E.bestCumLoss T`. -/
theorem ObliviousBandit.bestCumReward_toReward {ι : Type*} [Fintype ι] [Nonempty ι]
    (E : ObliviousBandit ι) (T : ℕ) :
    bestCumReward E.toReward T = (T : ℝ) - E.bestCumLoss T := by
  have hcum (i : ι) : ∑ t ∈ range T, E.toReward t i = (T : ℝ) - E.cumLoss T i := by
    simp only [ObliviousBandit.toReward_apply, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, mul_one, ObliviousBandit.cumLoss]
  apply le_antisymm
  · rw [bestCumReward_def, Finset.sup'_le_iff]
    intro i _
    rw [hcum i]
    have hle : E.bestCumLoss T ≤ E.cumLoss T i := inf'_le (E.cumLoss T) (mem_univ i)
    linarith
  · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_inf' univ_nonempty (E.cumLoss T)
    have hle := le_bestCumReward E.toReward T i₀
    rw [hcum i₀, ← hi₀] at hle
    exact hle

/-- **Loss-vs-reward duality for oblivious bandits**: running a reward-convention policy `pol` on
`E.toReward` incurs the exact same regret as running `pol.flipFeedback` on `E`'s `[0, 1]`-loss
table. -/
theorem ObliviousBandit.pseudoRegret_flipFeedback_eq_obliviousRewardRegret {ι : Type*}
    [Fintype ι] [Nonempty ι] (E : ObliviousBandit ι) (pol : RandomizedPolicy ι) (T : ℕ) :
    E.pseudoRegret pol.flipFeedback T = obliviousRewardRegret pol E.toReward T := by
  rw [ObliviousBandit.pseudoRegret, ObliviousBandit.expectedLoss, obliviousRewardRegret_def,
    E.bestCumReward_toReward, expectedTotal_flipFeedback]
  have hrew : (fun t i => 1 - E.loss t i) = E.toReward := funext fun _ => funext fun _ => rfl
  rw [hrew]
  linarith

/-- Dual form of loss-vs-reward duality: running a loss-convention policy `pol` on `E` incurs the
exact same regret as running `pol.flipFeedback` on `E.toReward`. -/
theorem ObliviousBandit.obliviousRewardRegret_flipFeedback_eq_pseudoRegret {ι : Type*}
    [Fintype ι] [Nonempty ι] (E : ObliviousBandit ι) (pol : RandomizedPolicy ι) (T : ℕ) :
    obliviousRewardRegret pol.flipFeedback E.toReward T = E.pseudoRegret pol T := by
  rw [← E.pseudoRegret_flipFeedback_eq_obliviousRewardRegret,
    RandomizedPolicy.flipFeedback_flipFeedback]

end Oblivious

end Cslib.MachineLearning.OnlineLearning.Bandits
