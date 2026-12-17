/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.BlockSchedule
public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.Oblivious
public import CslibFrontier.MachineLearning.OnlineLearning.LowerBounds
public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Probability.PMF.Simplex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-information (multi-armed bandit) block-exploration reduction

This module formalizes the partial-information (multi-armed bandit, MAB) block-exploration
algorithm `mabPlay`, its `O(T^{2/3} N^{1/3} ln N)` reduction of
[BlumMansour2007AGT, §4.6, Theorem 4.17, pp. 94–96], and its packaging into the unified
`Cslib.MachineLearning.OnlineLearning.Bandits` interface (`RandomizedPolicy`,
`ObliviousBandit.pseudoRegret`), building on and re-exporting the block-average and
exploration-schedule machinery in
`CslibFrontier.MachineLearning.OnlineLearning.Bandits.BlockSchedule`.

Given `N = Fintype.card ι` actions, a horizon `T`, `K` blocks of length `m` (`K * m ≤ T`, `N ≤ m`),
and a causal full-information algorithm `H` (`IsOnlineAlgorithm H`) with external regret bound `R`
over `K` rounds on `[0, 1]` loss vectors:

* At exploration step `t = τ * m + time (ω τ) i`, `mabPlay` plays action `i` deterministically
  (`mabPlay_apply_explore`), observes *only* the loss `ℓ t i` of the played arm, and records
  `ĉ_i^τ := ℓ t i` (`exploredLoss`).
* At the remaining `m - N` exploitation steps of block `τ`, `mabPlay` plays
  `H (exploredLoss sched ω ℓ) τ` (`mabPlay_apply_exploit`), depending solely on earlier blocks'
  single-arm exploration observations (`mabPlay_bandit_congr`).
* On any leftover tail rounds `t ∈ [K * m, T)`, `mabPlay` plays the uniform distribution on `ι`.

Setting `K = ⌊(T / N)^{2/3}⌋` (`mabBlockCount`) and `m = ⌊T / K⌋` (`mabBlockLen`) for `T ≥ N`
converts any `C * √(K * ln N)` full-information learner into a bandit learner with expected regret
at most `(3 + 2 * C) * T^{2/3} * N^{1/3} * ln N` (`mabPlay_expected_loss_le_two_thirds`), and
instantiating with capped Polynomial Weights yields `7 * T^{2/3} * N^{1/3} * ln N`
(`mabMW_expected_loss_le`).

In `Cslib.MachineLearning.OnlineLearning.Bandits`, `mabPolicyOfSeed` extracts earlier blocks'
explored losses directly from `List (BanditStep ι)` (`exploredLossOfHistory`), and Kuhn behavioral
mixing (`RandomizedPolicy.mix`) over uniform exploration seeds produces standalone single policies
`mabPolicy`, `mabBlockPolicy`, and `mabMWPolicy : RandomizedPolicy ι` whose
`ObliviousBandit.pseudoRegret` satisfies the same `O(T^{2/3} N^{1/3} ln N)` bounds
(`mabPolicy_pseudoRegret_le`, `mabBlockPolicy_pseudoRegret_le`, `mabMWPolicy_pseudoRegret_le`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.mabPlay`: partial-information block-exploration
  learner (`MAB`).
* `Cslib.MachineLearning.OnlineLearning.Experts.mabBlockCount`,
  `Cslib.MachineLearning.OnlineLearning.Experts.mabBlockLen`: block count `⌊(T / N)^{2/3}⌋` and
  block length `⌊T / K⌋` of [BlumMansour2007AGT, p. 96].
* `Cslib.MachineLearning.OnlineLearning.Bandits.mabPolicyOfSeed`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.mabPolicy`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.mabBlockPolicy`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.mabMWPolicy`: block-exploration algorithms packaged
  as `Bandits.RandomizedPolicy`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.mabPlay_bandit_congr`: bandit-feedback causality of
  `mabPlay`.
* `Cslib.MachineLearning.OnlineLearning.Experts.mabPlay_expected_loss_le`: generic `(K, m)`
  block-reduction expected-loss bound ([BlumMansour2007AGT, §4.6, p. 95]).
* `Cslib.MachineLearning.OnlineLearning.Experts.mabPlay_expected_loss_le_two_thirds`: black-box
  `O(T^{2/3} N^{1/3} log N)` bandit reduction ([BlumMansour2007AGT, Theorem 4.17, pp. 94–96]).
* `Cslib.MachineLearning.OnlineLearning.Experts.mabMW_expected_loss_le`: explicit Polynomial Weights
  (`mwFactor`) instantiation achieving `7 * T^{2/3} * N^{1/3} * ln N` expected regret for `T ≥ N`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.mabPolicy_pseudoRegret_le`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.mabBlockPolicy_pseudoRegret_le`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.mabMWPolicy_pseudoRegret_le`: Theorem 4.17 stated
  directly on `ObliviousBandit.pseudoRegret` for standalone `Bandits.RandomizedPolicy` instances.

## References

* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-! ### The partial-information block-exploration learner (`mabPlay`) -/

/-- The partial-information (multi-armed bandit) block-exploration algorithm of
[BlumMansour2007AGT, §4.6, pp. 94–96].

Inside each full block `τ = t / m < K` of length `m > 0`:
* if the in-block offset `r = t % m` equals `sched.time (ω τ) i` for some (unique) action `i : ι`,
  `mabPlay` explores by placing probability `1` on `i`;
* otherwise (`r` is not an exploration time in block `τ`), `mabPlay` exploits by playing
  `H (exploredLoss sched ω ℓ) τ`.

On any leftover tail round `t ≥ K * m`, `mabPlay` plays the uniform distribution on `ι`. -/
noncomputable def mabPlay [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ω : Fin K → Ω) (ℓ : ℕ → ι → ℝ) (t : ℕ) (j : ι) : ℝ :=
  if hτ : t / m < K then
    if h : ∃ i : ι, sched.time (ω ⟨t / m, hτ⟩) i = ⟨t % m, Nat.mod_lt t hm⟩ then
      if j = h.choose then 1 else 0
    else
      H (exploredLoss sched ω ℓ) (t / m) j
  else
    1 / Fintype.card ι

theorem mabPlay_nonneg [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ : ℕ → ι → ℝ} {t : ℕ} (hℓ : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) (j : ι) :
    0 ≤ mabPlay hm sched H ω ℓ t j := by
  unfold mabPlay
  split_ifs with hτ h
  · exact zero_le_one
  · exact le_rfl
  · exact hH.nonneg
      (exploredLoss_mem_Icc_of_obs sched ω fun _ hσ i =>
        hℓ _ ((blockIdx_lt hσ _).trans_le (Nat.div_mul_le_self _ _)) i) j
  · positivity

theorem sum_mabPlay_eq_one [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ : ℕ → ι → ℝ} {t : ℕ} (hℓ : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : ι, mabPlay hm sched H ω ℓ t j = 1 := by
  unfold mabPlay
  split_ifs with hτ h
  · simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  · exact hH.sum_eq_one
      (exploredLoss_mem_Icc_of_obs sched ω fun _ hσ i =>
        hℓ _ ((blockIdx_lt hσ _).trans_le (Nat.div_mul_le_self _ _)) i)
  · have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hN]

/-- **Partial-information (bandit) feedback causality**: in round `t`, `mabPlay` depends *only* on
the single-arm losses observed during the earlier blocks' exploration rounds
`(σ * m + time (ω σ) i, i)` for `σ < min (t / m) K` (at each of which `mabPlay` deterministically
played action `i`, by `mabPlay_apply_explore`). Changing losses of any unplayed action, any
exploitation round, or any current/future round leaves `mabPlay`'s output unchanged. -/
theorem mabPlay_bandit_congr [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ ℓ' : ℕ → ι → ℝ} {t : ℕ}
    (hobs : ∀ σ : Fin K, σ.val < t / m → ∀ i : ι,
      ℓ (σ.val * m + (sched.time (ω σ) i).val) i ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ σ : Fin K, σ.val < t / m → ∀ i : ι,
      ℓ (σ.val * m + (sched.time (ω σ) i).val) i =
        ℓ' (σ.val * m + (sched.time (ω σ) i).val) i) :
    mabPlay hm sched H ω ℓ t = mabPlay hm sched H ω ℓ' t := by
  funext j
  unfold mabPlay
  split_ifs with hτ _ _ <;> try rfl
  exact congrFun (hH.congr (exploredLoss_mem_Icc_of_obs sched ω hobs) fun σ hσ =>
    funext fun i => by
      simp only [exploredLoss_of_lt sched ω _ (hσ.trans hτ) i, h ⟨σ, hσ.trans hτ⟩ hσ i]) j

/-- For every fixed exploration seed sequence `ω : Fin K → Ω`, `mabPlay` is a causal online
algorithm (`IsOnlineAlgorithm`). -/
theorem isOnlineAlgorithm_mabPlay [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω) :
    IsOnlineAlgorithm (mabPlay hm sched H ω) where
  nonneg hℓ := mabPlay_nonneg hm sched hH ω hℓ
  sum_eq_one hℓ := sum_mabPlay_eq_one hm sched hH ω hℓ
  congr {_ _ _} hℓ h := mabPlay_bandit_congr hm sched hH ω
    (fun _ hσ i => hℓ _ ((blockIdx_lt hσ _).trans_le (Nat.div_mul_le_self _ _)) i)
    (fun _ hσ i => congrFun (h _ ((blockIdx_lt hσ _).trans_le (Nat.div_mul_le_self _ _))) i)

/-- At the unique exploration offset assigned to action `i` in block `τ`, `mabPlay` puts mass `1`
on `i` and `0` on every other action. -/
theorem mabPlay_apply_explore [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ω : Fin K → Ω) (ℓ : ℕ → ι → ℝ)
    (τ : Fin K) (i j : ι) :
    mabPlay hm sched H ω ℓ (τ.val * m + (sched.time (ω τ) i).val) j =
      if j = i then 1 else 0 := by
  have hdiv : (τ.val * m + (sched.time (ω τ) i).val) / m = τ.val := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (sched.time (ω τ) i).isLt, add_zero]
  simp only [mabPlay, hdiv, Nat.mul_add_mod_of_lt (sched.time (ω τ) i).isLt, τ.isLt,
    ↓reduceDIte, Fin.eta]
  have hex : ∃ i' : ι, sched.time (ω τ) i' = sched.time (ω τ) i := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte, (sched.time (ω τ)).injective hex.choose_spec]

/-- On any non-exploration offset `r` in block `τ`, `mabPlay` plays the base algorithm's
distribution `H (exploredLoss sched ω ℓ) τ`. -/
theorem mabPlay_apply_exploit [DecidableEq ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ω : Fin K → Ω) (ℓ : ℕ → ι → ℝ)
    (τ : Fin K) {r : Fin m} (hr : ∀ i : ι, sched.time (ω τ) i ≠ r) (j : ι) :
    mabPlay hm sched H ω ℓ (τ.val * m + r.val) j = H (exploredLoss sched ω ℓ) τ.val j := by
  have hdiv : (τ.val * m + r.val) / m = τ.val := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero]
  simp only [mabPlay, hdiv, Nat.mul_add_mod_of_lt r.isLt, τ.isLt, ↓reduceDIte,
    Fin.eta, hr, exists_false]

private theorem mabPlay_round_loss_le_one [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ : ℕ → ι → ℝ} {t : ℕ} (hℓ : ∀ s ≤ t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j ≤ 1 := by
  have hprev : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1 := fun s hs => hℓ s hs.le
  calc
    ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j
      ≤ ∑ j, mabPlay hm sched H ω ℓ t j * 1 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hℓ t le_rfl j).2
          (mabPlay_nonneg hm sched hH ω hprev j)
    _ = 1 := by simp [sum_mabPlay_eq_one hm sched hH ω hprev]

/-- Per-block loss bound: for every fixed `ω` and block `τ`, `mabPlay` pays at most `N` on its `N`
exploration rounds plus the total block loss `m * ⟨p^τ, c^τ⟩` of `p^τ`. -/
private theorem mabPlay_block_loss_le [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H) (ω : Fin K → Ω)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (τ : Fin K) :
    ∑ r : Fin m, ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j ≤
      (Fintype.card ι : ℝ) +
        (m : ℝ) * ∑ j, H (exploredLoss sched ω ℓ) τ.val j * blockAvgLoss m ℓ τ.val j := by
  classical
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set E : Finset (Fin m) := univ.image (sched.time (ω τ))
  have hE_le : ∑ r ∈ E,
      ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j ≤
      (Fintype.card ι : ℝ) :=
    (sum_le_sum fun r _ => mabPlay_round_loss_le_one hm sched hH ω
      fun s hs => hℓ s (hs.trans_lt (blockIdx_lt τ.isLt r))).trans_eq
      (by simp [E, card_image_of_injective _ (sched.time (ω τ)).injective])
  have hEc_le : ∑ r ∈ univ \ E,
      ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j ≤
      (m : ℝ) * ∑ j, H (exploredLoss sched ω ℓ) τ.val j * blockAvgLoss m ℓ τ.val j := by
    have hrew : ∀ r ∈ univ \ E, ∀ j,
        mabPlay hm sched H ω ℓ (τ.val * m + r.val) j = H (exploredLoss sched ω ℓ) τ.val j :=
      fun r hr => mabPlay_apply_exploit hm sched H ω ℓ τ fun i hi =>
        (mem_sdiff.mp hr).2 (mem_image.mpr ⟨i, mem_univ i, hi⟩)
    have hH_nn : ∀ j, 0 ≤ H (exploredLoss sched ω ℓ) τ.val j :=
      hH.nonneg fun _ hσ i => exploredLoss_mem_Icc sched ω hℓ (lt_trans hσ τ.isLt) i
    calc ∑ r ∈ univ \ E,
          ∑ j, mabPlay hm sched H ω ℓ (τ.val * m + r.val) j * ℓ (τ.val * m + r.val) j
        = ∑ r ∈ univ \ E, ∑ j, H (exploredLoss sched ω ℓ) τ.val j * ℓ (τ.val * m + r.val) j :=
          sum_congr rfl fun r hr => sum_congr rfl fun j _ => by rw [hrew r hr j]
      _ ≤ ∑ r : Fin m, ∑ j, H (exploredLoss sched ω ℓ) τ.val j * ℓ (τ.val * m + r.val) j :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun r _ _ =>
            sum_nonneg fun j _ => mul_nonneg (hH_nn j) (hℓ _ (blockIdx_lt τ.isLt r) j).1
      _ = (m : ℝ) * ∑ j, H (exploredLoss sched ω ℓ) τ.val j * blockAvgLoss m ℓ τ.val j := by
          rw [sum_comm, mul_sum]
          exact sum_congr rfl fun j _ => by
            rw [← mul_sum, blockAvgLoss_apply, mul_left_comm, mul_div_cancel₀ _ hm_ne]
  rw [← sum_sdiff (subset_univ E)]
  linarith

private theorem mabPlay_expected_loss_le_mul [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] (hm : 0 < m) (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {R : ℝ}
    (hreg : ∀ c : ℕ → ι → ℝ, (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H c τ i * c τ i ≤ ∑ τ ∈ range K, c τ k + R) :
    (𝔼 ω : Fin K → Ω,
        ∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ (K * m) + (Fintype.card ι : ℝ) * K + (m : ℝ) * R := by
  have hpt : ∀ ω : Fin K → Ω,
      ∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j ≤
        (Fintype.card ι : ℝ) * K +
          (m : ℝ) * ∑ τ ∈ range K,
            ∑ j, H (exploredLoss sched ω ℓ) τ j * blockAvgLoss m ℓ τ j := fun ω => by
    rw [Finset.sum_range_mul_blocks _ K m, ← Fin.sum_univ_eq_sum_range]
    refine (sum_le_sum fun τ _ => mabPlay_block_loss_le hm sched hH ω hℓ τ).trans_eq ?_
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun τ =>
      ∑ j, H (exploredLoss sched ω ℓ) τ j * blockAvgLoss m ℓ τ j) K, mul_comm (K : ℝ)]
  have hexp := expect_sum_online_mul_blockAvgLoss_le sched hH hℓ hreg
  calc (𝔼 ω : Fin K → Ω,
          ∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j)
      ≤ 𝔼 ω : Fin K → Ω, ((Fintype.card ι : ℝ) * K +
          (m : ℝ) * ∑ τ ∈ range K,
            ∑ j, H (exploredLoss sched ω ℓ) τ j * blockAvgLoss m ℓ τ j) :=
        expect_le_expect fun ω _ => hpt ω
    _ = (Fintype.card ι : ℝ) * K + (m : ℝ) * 𝔼 ω : Fin K → Ω,
          ∑ τ ∈ range K, ∑ j, H (exploredLoss sched ω ℓ) τ j * blockAvgLoss m ℓ τ j := by
        rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
    _ ≤ (Fintype.card ι : ℝ) * K + (m : ℝ) * (minCumLoss (blockAvgLoss m ℓ) K + R) := by gcongr
    _ = minCumLoss ℓ (K * m) + (Fintype.card ι : ℝ) * K + (m : ℝ) * R := by
        rw [mul_add, mul_minCumLoss_blockAvgLoss hm ℓ K]; ring

/-- **Generic block-reduction regret bound** [BlumMansour2007AGT, §4.6, p. 95]:
for any block length `m > 0`, block count `K` with `K * m ≤ T`, collision-free schedule
`sched : ExplorationSchedule ι m Ω`, and causal full-information algorithm `H` achieving external
regret at most `R` over `K` rounds on `[0, 1]` losses, `mabPlay` has expected total loss at most
`minCumLoss ℓ T + N * K + (T - K * m) + m * R` (removing the divisibility hypothesis `K ∣ T`). -/
theorem mabPlay_expected_loss_le [DecidableEq ι] [Nonempty ι] {m K T : ℕ} {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] (hm : 0 < m) (hKm : K * m ≤ T)
    (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {R : ℝ}
    (hreg : ∀ c : ℕ → ι → ℝ, (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H c τ i * c τ i ≤ ∑ τ ∈ range K, c τ k + R) :
    (𝔼 ω : Fin K → Ω,
        ∑ t ∈ range T, ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ T + (Fintype.card ι : ℝ) * K + ((T - K * m : ℕ) : ℝ) + (m : ℝ) * R := by
  have hhead_ℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1 := fun t ht i =>
    hℓ t (lt_of_lt_of_le ht hKm) i
  have htail : ∀ ω : Fin K → Ω,
      ∑ r ∈ range (T - K * m),
        ∑ j, mabPlay hm sched H ω ℓ (K * m + r) j * ℓ (K * m + r) j ≤
        ((T - K * m : ℕ) : ℝ) := fun ω =>
    (sum_le_sum fun r hr => mabPlay_round_loss_le_one hm sched hH ω fun s hs => hℓ s <|
      hs.trans_lt ((Nat.add_lt_add_left (mem_range.mp hr) _).trans_eq
        (Nat.add_sub_of_le hKm))).trans_eq (by simp)
  have hmin_mono : minCumLoss ℓ (K * m) ≤ minCumLoss ℓ T := by
    obtain ⟨k₀, hk₀⟩ := exists_sum_eq_minCumLoss ℓ T
    exact hk₀ ▸ (minCumLoss_le ℓ (K * m) k₀).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hKm) fun t ht _ => (hℓ t (mem_range.mp ht) k₀).1)
  have hmain := mabPlay_expected_loss_le_mul hm sched hH hhead_ℓ hreg
  have hsplit : ∀ ω : Fin K → Ω,
      ∑ t ∈ range T, ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j =
        (∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j) +
        (∑ r ∈ range (T - K * m),
          ∑ j, mabPlay hm sched H ω ℓ (K * m + r) j * ℓ (K * m + r) j) := fun ω => by
    conv_lhs => rw [← Nat.add_sub_of_le hKm]
    exact sum_range_add _ _ _
  calc
    (𝔼 ω : Fin K → Ω, ∑ t ∈ range T, ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j)
      = (𝔼 ω : Fin K → Ω,
          ∑ t ∈ range (K * m), ∑ j, mabPlay hm sched H ω ℓ t j * ℓ t j) +
        (𝔼 ω : Fin K → Ω, ∑ r ∈ range (T - K * m),
          ∑ j, mabPlay hm sched H ω ℓ (K * m + r) j * ℓ (K * m + r) j) := by
        rw [expect_congr rfl fun ω _ => hsplit ω, expect_add_distrib]
    _ ≤ (minCumLoss ℓ (K * m) + (Fintype.card ι : ℝ) * K + (m : ℝ) * R) +
        ((T - K * m : ℕ) : ℝ) :=
        add_le_add hmain ((expect_le_expect fun ω _ => htail ω).trans_eq (Fintype.expect_const _))
    _ ≤ minCumLoss ℓ T + (Fintype.card ι : ℝ) * K + ((T - K * m : ℕ) : ℝ) + (m : ℝ) * R := by
        linarith

/-! ### Block-count choice and Theorem 4.17 -/

/-- Block count `K = ⌊(T / N)^{2/3}⌋` of [BlumMansour2007AGT, §4.6, p. 96]. -/
noncomputable def mabBlockCount (N T : ℕ) : ℕ :=
  ⌊((T : ℝ) / N) ^ ((2 : ℝ) / 3)⌋₊

theorem mabBlockCount_def (N T : ℕ) :
    mabBlockCount N T = ⌊((T : ℝ) / N) ^ ((2 : ℝ) / 3)⌋₊ := by
  rw [mabBlockCount]

/-- Block length `m = T / mabBlockCount N T` paired with `mabBlockCount N T`. -/
noncomputable def mabBlockLen (N T : ℕ) : ℕ :=
  T / mabBlockCount N T

theorem mabBlockLen_def (N T : ℕ) : mabBlockLen N T = T / mabBlockCount N T := by
  rw [mabBlockLen]

theorem mabBlockCount_pos {N T : ℕ} (hN : 0 < N) (hT : N ≤ T) : 0 < mabBlockCount N T :=
  Nat.floor_pos.mpr <| one_le_rpow
    ((one_le_div (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hT)) (by norm_num)

theorem mabBlockCount_mul_mabBlockLen_le (N T : ℕ) :
    mabBlockCount N T * mabBlockLen N T ≤ T :=
  Nat.mul_div_le T (mabBlockCount N T)

private theorem mul_div_rpow_two_thirds {N T : ℝ} (hN : 0 < N) (hT : 0 ≤ T) :
    N * (T / N) ^ ((2 : ℝ) / 3) = T ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3) := by
  rw [div_rpow hT hN.le, mul_div_left_comm]
  congr 1
  rw [div_eq_iff (rpow_pos_of_pos hN _).ne', ← rpow_add hN]
  norm_num

private theorem div_sqrt_div_rpow_two_thirds {N T : ℝ} (hN : 0 < N) (hT : 0 < T) :
    T / √((T / N) ^ ((2 : ℝ) / 3)) = T ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 3) := by
  rw [sqrt_eq_rpow, ← rpow_mul (div_nonneg hT.le hN.le),
    show (2 : ℝ) / 3 * (1 / 2) = 1 / 3 by norm_num, div_rpow hT.le hN.le,
    div_div_eq_mul_div, mul_div_right_comm]
  congr 1
  rw [div_eq_iff (rpow_pos_of_pos hT _).ne', ← rpow_add hT]
  norm_num

theorem le_mabBlockLen {N T : ℕ} (hN : 0 < N) (hT : N ≤ T) : N ≤ mabBlockLen N T := by
  rw [mabBlockLen_def, Nat.le_div_iff_mul_le (mabBlockCount_pos hN hT)]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hTr : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hK_le : (mabBlockCount N T : ℝ) ≤ ((T : ℝ) / N) ^ ((2 : ℝ) / 3) :=
    Nat.floor_le (by positivity)
  have hNx_le : (N : ℝ) * ((T : ℝ) / N) ^ ((2 : ℝ) / 3) ≤ T := by
    rw [mul_div_rpow_two_thirds hNr hTr]
    calc (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)
        ≤ (T : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by gcongr
      _ = T := by
          rcases hTr.eq_or_lt with h0 | hpos
          · simp [← h0]
          · rw [← rpow_add hpos]
            norm_num
  exact_mod_cast (mul_le_mul_of_nonneg_left hK_le hNr.le).trans hNx_le

theorem mabBlockLen_pos {N T : ℕ} (hN : 0 < N) (hT : N ≤ T) : 0 < mabBlockLen N T :=
  lt_of_lt_of_le hN (le_mabBlockLen hN hT)

/-- Algebraic combination of the three block-reduction error terms for `2 ≤ N ≤ T`:
`N * K + (T - K * m) + m * (C * √(K * log N)) ≤ (3 + 2 * C) * T^{2/3} * N^{1/3} * log N`. -/
private theorem mabBlock_two_thirds_error_le {N T : ℕ} (hN : 2 ≤ N) (hT : N ≤ T)
    {C : ℝ} (hC : 0 ≤ C) :
    let K := mabBlockCount N T
    let m := mabBlockLen N T
    (N : ℝ) * K + ((T - K * m : ℕ) : ℝ) + (m : ℝ) * (C * √((K : ℝ) * log N)) ≤
      (3 + 2 * C) * (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * log N := by
  intro K m
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hK_pos : 0 < K := mabBlockCount_pos (by omega) hT
  have hKr_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  set x : ℝ := ((T : ℝ) / N) ^ ((2 : ℝ) / 3)
  set B : ℝ := (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)
  have hK_le_x : (K : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hx_half_le_K : x / 2 ≤ (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos
    have hlt : x < (K : ℝ) + 1 := Nat.lt_floor_add_one x
    rcases lt_or_ge x 2 with hx2 | hx2 <;> linarith
  have hNx_eq_B : (N : ℝ) * x = B := mul_div_rpow_two_thirds hNpos hTpos.le
  have hterm1 : (N : ℝ) * K ≤ B :=
    (mul_le_mul_of_nonneg_left hK_le_x hNpos.le).trans_eq hNx_eq_B
  have hterm2 : ((T - K * m : ℕ) : ℝ) ≤ (1 / 2) * B := by
    calc ((T - K * m : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr ((Nat.mod_def T K).symm ▸ Nat.mod_lt T hK_pos).le).trans hK_le_x
      _ = (1 / N) * B := by
          rw [← hNx_eq_B]
          field_simp
      _ ≤ (1 / 2) * B := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hNr)
          (by positivity)
  have hterm3 : (m : ℝ) * (C * √((K : ℝ) * log N)) ≤ C * √2 * √(log N) * B := by
    have hm_le : (m : ℝ) ≤ (T : ℝ) / K := (le_div_iff₀ hKr_pos).mpr <| by
      exact_mod_cast mul_comm K m ▸ mabBlockCount_mul_mabBlockLen_le N T
    have hinv : 1 / √(K : ℝ) ≤ √2 / √x := by
      have hx2 : √x = √2 * √(x / 2) := by
        rw [← sqrt_mul (by norm_num)]
        congr 1
        ring
      rw [div_le_div_iff₀ (sqrt_pos.mpr hKr_pos) (sqrt_pos.mpr (by positivity)), one_mul, hx2]
      gcongr
    have hcore : (m : ℝ) * √((K : ℝ) * log N) ≤ √2 * √(log N) * B := calc
      (m : ℝ) * √((K : ℝ) * log N) ≤ ((T : ℝ) / K) * (√(K : ℝ) * √(log N)) := by
        rw [← sqrt_mul hKr_pos.le]
        gcongr
      _ = (T : ℝ) * √(log N) * (1 / √(K : ℝ)) := by
        have hsqrtK : (0 : ℝ) < √(K : ℝ) := sqrt_pos.mpr hKr_pos
        field_simp [hsqrtK.ne']
        rw [sq_sqrt hKr_pos.le]
      _ ≤ (T : ℝ) * √(log N) * (√2 / √x) := by gcongr
      _ = √2 * √(log N) * B := by
        rw [show B = (T : ℝ) / √x from (div_sqrt_div_rpow_two_thirds hNpos hTpos).symm]
        ring
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hcore hC).trans_eq (by ring)
  have hL_gt : (1 / 2 : ℝ) ≤ log (N : ℝ) := by
    linarith [log_two_gt_d9, log_le_log zero_lt_two hNr]
  have hcoef2 : √2 * √(log (N : ℝ)) ≤ 2 * log (N : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (by linarith)]
    nlinarith only [hL_gt]
  have hfactor : 3 / 2 + C * √2 * √(log (N : ℝ)) ≤ (3 + 2 * C) * log (N : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hcoef2 hC, mul_assoc C √2 (√(log (N : ℝ)))]
  have hmul := mul_le_mul_of_nonneg_right hfactor (show (0 : ℝ) ≤ B by positivity)
  dsimp only [B] at hterm1 hterm2 hterm3 hmul
  rw [mul_right_comm, ← mul_assoc] at hmul
  linarith

/-- **Partial-information block-exploration reduction** [BlumMansour2007AGT, Theorem 4.17,
pp. 94–96]: for `N = Fintype.card ι ≥ 1` actions, any horizon `T ≥ N`, and any family `H K` of
causal full-information algorithms achieving external regret at most `C * √(K * ln N)` over `K`
rounds on `[0, 1]` losses (`C ≥ 0`), running `mabPlay` over `K = mabBlockCount N T =
⌊(T / N)^{2/3}⌋` blocks of length `m = mabBlockLen N T = ⌊T / K⌋` under the uniform collision-free
schedule `uniformInjExplorationSchedule` achieves expected cumulative loss at most
`minCumLoss ℓ T + (3 + 2 * C) * T^{2/3} * N^{1/3} * ln N` on every `[0, 1]`-valued loss sequence. -/
theorem mabPlay_expected_loss_le_two_thirds [DecidableEq ι] [Nonempty ι] {T : ℕ}
    (hT : Fintype.card ι ≤ T)
    {H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : ∀ K, IsOnlineAlgorithm (H K))
    {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ K (c : ℕ → ι → ℝ), (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H K c τ i * c τ i ≤
        ∑ τ ∈ range K, c τ k + C * √((K : ℝ) * log (Fintype.card ι)))
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    let N := Fintype.card ι
    let K := mabBlockCount N T
    let m := mabBlockLen N T
    let sched := uniformInjExplorationSchedule (ι := ι)
      (mabBlockLen_pos Fintype.card_pos hT) (le_mabBlockLen Fintype.card_pos hT)
    (𝔼 ω : Fin K → (ι ↪ Fin m),
        ∑ t ∈ range T, ∑ j, mabPlay (mabBlockLen_pos Fintype.card_pos hT) sched (H K)
          ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ T +
        (3 + 2 * C) * (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * log N := by
  intro N K m sched
  have hN_pos : 0 < N := Fintype.card_pos
  have hm_pos : 0 < m := mabBlockLen_pos hN_pos hT
  have : Nonempty (ι ↪ Fin m) :=
    ⟨(Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb (le_mabBlockLen hN_pos hT))⟩
  by_cases hn : 2 ≤ N
  · have hbase := mabPlay_expected_loss_le hm_pos (mabBlockCount_mul_mabBlockLen_le N T)
      sched (hH K) hℓ (hreg K)
    linarith [mabBlock_two_thirds_error_le hn hT hC]
  · have hN1 : N = 1 := le_antisymm (by omega) hN_pos
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hN1.le
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    simp only [hN1, Nat.cast_one, log_one, mul_zero, add_zero]
    have hpt (ω : Fin K → (ι ↪ Fin m)) :
        ∑ t ∈ range T, ∑ j, mabPlay hm_pos sched (H K) ω ℓ t j * ℓ t j = ∑ t ∈ range T, ℓ t i₀ :=
      sum_congr rfl fun t ht => by
        have hs := sum_mabPlay_eq_one hm_pos sched (hH K) ω
          fun s hs i => hℓ s (lt_trans hs (mem_range.mp ht)) i
        rw [Fintype.sum_subsingleton _ i₀] at hs ⊢
        rw [hs, one_mul]
    have hmin_eq : minCumLoss ℓ T = ∑ t ∈ range T, ℓ t i₀ :=
      le_antisymm (minCumLoss_le ℓ T i₀)
        (le_minCumLoss_iff.mpr fun j => by rw [Subsingleton.elim j i₀])
    rw [hmin_eq, expect_congr rfl fun ω _ => hpt ω, Fintype.expect_const]

/-- **Explicit Polynomial Weights instantiation of Theorem 4.17** [BlumMansour2007AGT, Theorem 4.17,
pp. 94–96]: instantiating `mabPlay_expected_loss_le_two_thirds` with capped Polynomial Weights
`prob (mwFactor (min √(ln N / K) (1 / 2)))` (`C = 2` via `mw_regret_le_sqrt_of_mem_Icc` and
`isOnlineAlgorithm_prob`) achieves expected cumulative loss at most
`minCumLoss ℓ T + 7 * T^{2/3} * N^{1/3} * ln N` for every `T ≥ N` and every `[0, 1]` loss
sequence. -/
theorem mabMW_expected_loss_le [DecidableEq ι] [Nonempty ι] {T : ℕ}
    (hT : Fintype.card ι ≤ T)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) :
    let N := Fintype.card ι
    let K := mabBlockCount N T
    let m := mabBlockLen N T
    let sched := uniformInjExplorationSchedule (ι := ι)
      (mabBlockLen_pos Fintype.card_pos hT) (le_mabBlockLen Fintype.card_pos hT)
    let H := prob (mwFactor (min √(log N / K) (1 / 2)))
    (𝔼 ω : Fin K → (ι ↪ Fin m),
        ∑ t ∈ range T, ∑ j, mabPlay (mabBlockLen_pos Fintype.card_pos hT) sched H
          ω ℓ t j * ℓ t j) ≤
      minCumLoss ℓ T +
        7 * (T : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) * log N := by
  let Hfam : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ := fun K' =>
    prob (mwFactor (min √(log (Fintype.card ι) / K') (1 / 2)))
  have halg : ∀ K', IsOnlineAlgorithm (Hfam K') := fun K' =>
    isOnlineAlgorithm_prob fun x hx => by
      have hmul := mul_le_mul (min_le_right √(log (Fintype.card ι) / K') (1 / 2))
        hx.2 hx.1 (by positivity)
      rw [mwFactor_apply]
      linarith
  have h7 : (3 : ℝ) + 2 * 2 = 7 := by norm_num
  simpa only [Hfam, h7] using mabPlay_expected_loss_le_two_thirds hT halg zero_le_two
    (fun _ _ hc => mw_regret_le_sqrt_of_mem_Icc hc) hℓ

end Cslib.MachineLearning.OnlineLearning.Experts

/-! ### Unified `Bandits.RandomizedPolicy` / `ObliviousBandit.pseudoRegret` bridge -/

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- `ObliviousBandit.bestCumLoss` coincides with `Experts.minCumLoss` on `E.loss`. -/
theorem ObliviousBandit.bestCumLoss_eq_minCumLoss [Nonempty ι] (E : ObliviousBandit ι) (T : ℕ) :
    E.bestCumLoss T = Experts.minCumLoss E.loss T := by
  rw [E.bestCumLoss_def]
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := Experts.exists_sum_eq_minCumLoss E.loss T
    rw [← hi₀, ← E.cumLoss_def T i₀]
    exact inf'_le (E.cumLoss T) (mem_univ i₀)
  · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_inf' univ_nonempty (E.cumLoss T)
    rw [hi₀, E.cumLoss_def]
    exact Experts.minCumLoss_le E.loss T i₀

/-- Extract clamped `[0, 1]` single-arm exploration losses observed in earlier blocks from a bandit
transcript `hist : List (BanditStep ι)` under exploration schedule `(sched, ω)`. -/
def exploredLossOfHistory {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (sched : Experts.ExplorationSchedule ι m Ω) (ω : Fin K → Ω)
    (hist : List (BanditStep ι)) (σ : ℕ) (i : ι) : ℝ :=
  if hσ : σ < K then
    match hist[σ * m + (sched.time (ω ⟨σ, hσ⟩) i).val]? with
    | some step => max 0 (min 1 step.value)
    | none => 0
  else 0

omit [Fintype ι] in
private theorem exploredLossOfHistory_mem_Icc {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (sched : Experts.ExplorationSchedule ι m Ω) (ω : Fin K → Ω)
    (hist : List (BanditStep ι)) (σ : ℕ) (i : ι) :
    exploredLossOfHistory sched ω hist σ i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold exploredLossOfHistory
  split_ifs with hσ
  · cases hist[σ * m + (sched.time (ω ⟨σ, hσ⟩) i).val]? with
    | none => norm_num
    | some step => exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · norm_num

/-- Single-seed partial-information block-exploration algorithm packaged as a causal
`Bandits.RandomizedPolicy`: at exploration rounds in block `τ = hist.length / m < K`, plays the
assigned arm deterministically; at exploitation rounds, plays `H` on the transcript-extracted
explored losses `exploredLossOfHistory`; and on leftover tail rounds `τ ≥ K`, plays uniformly over
`ι`. -/
noncomputable def mabPolicyOfSeed [Nonempty ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : Experts.ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : Experts.IsOnlineAlgorithm H) (ω : Fin K → Ω) :
    RandomizedPolicy ι where
  play hist :=
    open Classical in
    let t := hist.length
    if hτ : t / m < K then
      if h : ∃ i : ι, sched.time (ω ⟨t / m, hτ⟩) i = ⟨t % m, Nat.mod_lt t hm⟩ then
        PMF.pure h.choose
      else
        Cslib.Probability.PMF.ofRealWeights (w := H (exploredLossOfHistory sched ω hist) (t / m))
          ⟨hH.nonneg (fun σ _ i => exploredLossOfHistory_mem_Icc sched ω hist σ i),
           hH.sum_eq_one (fun σ _ i => exploredLossOfHistory_mem_Icc sched ω hist σ i)⟩
    else
      Cslib.Probability.PMF.uniformOfFintype ι

/-- Support invariant for `mabPolicyOfSeed`: every trajectory with nonzero probability under
`mabPolicyOfSeed hm sched hH ω` pulls arm `i` at every exploration round
`σ * m + sched.time (ω σ) i`. -/
private theorem mabPolicyOfSeed_support_explore [Nonempty ι] {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (hm : 0 < m) (sched : Experts.ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : Experts.IsOnlineAlgorithm H) (ω : Fin K → Ω)
    (env : ℕ → ι → ℝ) :
    ∀ (T : ℕ) (traj : Fin T → ι),
      trajectoryPMF (mabPolicyOfSeed hm sched hH ω) env T traj ≠ 0 →
      ∀ (σ : Fin K) (i : ι) (hs : σ.val * m + (sched.time (ω σ) i).val < T),
        traj ⟨σ.val * m + (sched.time (ω σ) i).val, hs⟩ = i := by
  intro T
  induction T with
  | zero =>
    intro _ _ _ _ hs
    exact absurd hs (Nat.not_lt_zero _)
  | succ T ih =>
    intro traj hne σ i hs
    have hsnoc : Fin.snoc (α := fun _ => ι) (Fin.init traj) (traj (Fin.last T)) = traj :=
      Fin.snoc_init_self traj
    rw [← hsnoc, trajectoryPMF_apply_snoc] at hne
    have hprev_ne : trajectoryPMF (mabPolicyOfSeed hm sched hH ω) env T (Fin.init traj) ≠ 0 :=
      left_ne_zero_of_mul hne
    have hlast_ne :
        (mabPolicyOfSeed hm sched hH ω).play (historyOfArms env (Fin.init traj))
          (traj (Fin.last T)) ≠ 0 :=
      right_ne_zero_of_mul hne
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have hinit := ih (Fin.init traj) hprev_ne σ i hlt
      simpa only [Fin.init_def, Fin.castSucc_mk] using hinit
    · have hdiv : T / m = σ.val := by
        rw [← heq, mul_comm, Nat.mul_add_div hm,
          Nat.div_eq_of_lt (sched.time (ω σ) i).isLt, add_zero]
      have hmod : T % m = (sched.time (ω σ) i).val := by
        rw [← heq, Nat.mul_add_mod_of_lt (sched.time (ω σ) i).isLt]
      have hplay :
          (mabPolicyOfSeed hm sched hH ω).play (historyOfArms env (Fin.init traj)) =
            PMF.pure i := by
        classical
        simp only [mabPolicyOfSeed, length_historyOfArms, hdiv, σ.isLt, ↓reduceDIte, Fin.eta]
        have hfin : (⟨T % m, Nat.mod_lt T hm⟩ : Fin m) = sched.time (ω σ) i := Fin.ext hmod
        have hex : ∃ i' : ι, sched.time (ω σ) i' = ⟨T % m, Nat.mod_lt T hm⟩ :=
          ⟨i, hfin.symm⟩
        simp only [hex, ↓reduceDIte]
        congr 1
        exact (sched.time (ω σ)).injective (hex.choose_spec.trans hfin)
      rw [hplay, PMF.pure_apply] at hlast_ne
      have hval : traj (Fin.last T) = i := by
        by_contra hne_i
        exact hlast_ne (ite_eq_right hne_i)
      have hidx : (⟨σ.val * m + (sched.time (ω σ) i).val, hs⟩ : Fin (T + 1)) = Fin.last T :=
        Fin.ext heq
      rw [hidx, hval]

private theorem toReal_mabPolicyOfSeed_play_eq_mabPlay [DecidableEq ι] [Nonempty ι]
    {m K : ℕ} {Ω : Type*} [Fintype Ω] (hm : 0 < m)
    (sched : Experts.ExplorationSchedule ι m Ω) {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hH : Experts.IsOnlineAlgorithm H) (ω : Fin K → Ω) (E : ObliviousBandit ι)
    {t : ℕ} {prev : Fin t → ι}
    (hne : trajectoryPMF (mabPolicyOfSeed hm sched hH ω) E.loss t prev ≠ 0) (j : ι) :
    ((mabPolicyOfSeed hm sched hH ω).play (historyOfArms E.loss prev) j).toReal =
      Experts.mabPlay hm sched H ω E.loss t j := by
  classical
  dsimp only [mabPolicyOfSeed]
  simp only [length_historyOfArms]
  unfold Experts.mabPlay
  by_cases hτ : t / m < K
  · simp only [hτ, ↓reduceDIte]
    by_cases hex : ∃ i : ι, sched.time (ω ⟨t / m, hτ⟩) i = ⟨t % m, Nat.mod_lt t hm⟩
    · simp only [hex, ↓reduceDIte, PMF.pure_apply]
      split_ifs <;> simp
    · simp only [hex, ↓reduceDIte, Cslib.Probability.PMF.ofRealWeights_toReal]
      refine congrFun (hH.congr
        (fun σ _ i => exploredLossOfHistory_mem_Icc sched ω _ σ i)
        fun σ hσ => funext fun i => ?_) j
      have hσK : σ < K := hσ.trans hτ
      have hs : σ * m + (sched.time (ω ⟨σ, hσK⟩) i).val < t :=
        (Experts.blockIdx_lt hσ _).trans_le (Nat.div_mul_le_self t m)
      have hget :
          (historyOfArms E.loss prev)[σ * m + (sched.time (ω ⟨σ, hσK⟩) i).val]? =
            some ⟨prev ⟨σ * m + (sched.time (ω ⟨σ, hσK⟩) i).val, hs⟩,
              E.loss (σ * m + (sched.time (ω ⟨σ, hσK⟩) i).val)
                (prev ⟨σ * m + (sched.time (ω ⟨σ, hσK⟩) i).val, hs⟩)⟩ := by
        rw [historyOfArms_def, List.getElem?_ofFn]
        simp only [hs, ↓reduceDIte]
      have harm : prev ⟨σ * m + (sched.time (ω ⟨σ, hσK⟩) i).val, hs⟩ = i :=
        mabPolicyOfSeed_support_explore hm sched hH ω E.loss t prev hne ⟨σ, hσK⟩ i hs
      have h01 := E.mem_unitInterval (σ * m + (sched.time (ω ⟨σ, hσK⟩) i).val) i
      simp only [exploredLossOfHistory, hσK, ↓reduceDIte, hget, harm,
        min_eq_right h01.2, max_eq_right h01.1, Experts.exploredLoss_of_lt]
  · simp only [hτ, ↓reduceDIte, Cslib.Probability.PMF.uniformOfFintype,
      Cslib.Probability.PMF.uniformOfFinset_apply, mem_univ, ↓reduceIte, card_univ,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- On any `[0, 1]`-loss `ObliviousBandit E`, the expected cumulative loss of the causal policy
`mabPolicyOfSeed hm sched hH ω` equals the cumulative expected loss of `Experts.mabPlay`. -/
theorem expectedLoss_mabPolicyOfSeed [DecidableEq ι] [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] (hm : 0 < m) (sched : Experts.ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : Experts.IsOnlineAlgorithm H) (ω : Fin K → Ω)
    (E : ObliviousBandit ι) (T : ℕ) :
    E.expectedLoss (mabPolicyOfSeed hm sched hH ω) T =
      ∑ t ∈ range T, ∑ j, Experts.mabPlay hm sched H ω E.loss t j * E.loss t j := by
  induction T with
  | zero =>
    simp only [E.expectedLoss_def, expectedTotal_zero, range_zero, sum_empty]
  | succ T ih =>
    rw [E.expectedLoss_def, expectedTotal_succ, sum_range_succ, ← E.expectedLoss_def, ih]
    congr 1
    have hterm (prev : Fin T → ι) :
        (trajectoryPMF (mabPolicyOfSeed hm sched hH ω) E.loss T prev).toReal *
            ∑ a : ι,
              ((mabPolicyOfSeed hm sched hH ω).play (historyOfArms E.loss prev) a).toReal *
                E.loss T a =
          (trajectoryPMF (mabPolicyOfSeed hm sched hH ω) E.loss T prev).toReal *
            ∑ a : ι, Experts.mabPlay hm sched H ω E.loss T a * E.loss T a := by
      by_cases h0 : trajectoryPMF (mabPolicyOfSeed hm sched hH ω) E.loss T prev = 0
      · simp only [h0, ENNReal.toReal_zero, zero_mul]
      · congr 1
        exact sum_congr rfl fun a _ => by
          rw [toReal_mabPolicyOfSeed_play_eq_mabPlay hm sched hH ω E h0 a]
    simp_rw [hterm]
    rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Partial-information block-exploration learner packaged as a standalone causal
`Bandits.RandomizedPolicy`, obtained by Kuhn behavioral mixing (`RandomizedPolicy.mix`) of
`mabPolicyOfSeed` over the uniform distribution on exploration seeds `Fin K → Ω`. -/
noncomputable def mabPolicy [Nonempty ι] {m : ℕ} (K : ℕ) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (hm : 0 < m) (sched : Experts.ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : Experts.IsOnlineAlgorithm H) :
    RandomizedPolicy ι :=
  RandomizedPolicy.mix (Cslib.Probability.PMF.uniformOfFintype (Fin K → Ω))
    (mabPolicyOfSeed hm sched hH)

/-- On any `[0, 1]`-loss `ObliviousBandit E`, `mabPolicy`'s expected cumulative loss equals the
uniform average over exploration seeds `ω : Fin K → Ω` of `Experts.mabPlay`'s expected cumulative
loss. -/
theorem expectedLoss_mabPolicy [DecidableEq ι] [Nonempty ι] {m : ℕ} (K : ℕ) {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] (hm : 0 < m) (sched : Experts.ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : Experts.IsOnlineAlgorithm H)
    (E : ObliviousBandit ι) (T : ℕ) :
    E.expectedLoss (mabPolicy K hm sched hH) T =
      𝔼 ω : Fin K → Ω,
        ∑ t ∈ range T, ∑ j, Experts.mabPlay hm sched H ω E.loss t j * E.loss t j := by
  rw [E.expectedLoss_def, mabPolicy, expectedTotal_mix]
  simp_rw [← E.expectedLoss_def, expectedLoss_mabPolicyOfSeed hm sched hH _ E T]
  simp only [Cslib.Probability.PMF.uniformOfFintype, Cslib.Probability.PMF.uniformOfFinset_apply,
    mem_univ, ↓reduceIte, card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, inv_mul_eq_div, sum_div]

/-- **Generic block-reduction pseudo-regret bound in the `Bandits` interface**
([BlumMansour2007AGT, §4.6, p. 95]): for any `K * m ≤ T`, `m > 0`, collision-free schedule
`sched`, and causal full-information algorithm `H` with `K`-round external regret at most `R`,
the standalone randomized policy `mabPolicy K hm sched hH` satisfies
`E.pseudoRegret (mabPolicy K hm sched hH) T ≤ N * K + (T - K * m) + m * R`. -/
theorem mabPolicy_pseudoRegret_le [Nonempty ι] {m K T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (hm : 0 < m) (hKm : K * m ≤ T) (sched : Experts.ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : Experts.IsOnlineAlgorithm H)
    (E : ObliviousBandit ι) {R : ℝ}
    (hreg : ∀ c : ℕ → ι → ℝ, (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H c τ i * c τ i ≤ ∑ τ ∈ range K, c τ k + R) :
    E.pseudoRegret (mabPolicy K hm sched hH) T ≤
      (Fintype.card ι : ℝ) * K + ((T - K * m : ℕ) : ℝ) + (m : ℝ) * R := by
  classical
  rw [E.pseudoRegret_def, expectedLoss_mabPolicy, E.bestCumLoss_eq_minCumLoss]
  have h := Experts.mabPlay_expected_loss_le hm hKm sched hH
    (fun t _ i => E.mem_unitInterval t i) hreg
  linarith

/-- Horizon-`T` block-exploration `RandomizedPolicy` instantiating `mabPolicy` with block count
`K = ⌊(T / N)^{2/3}⌋`, block length `m = ⌊T / K⌋`, and the canonical uniform injection schedule
`uniformInjExplorationSchedule` ([BlumMansour2007AGT, §4.6, p. 96]). -/
noncomputable def mabBlockPolicy [Nonempty ι] {T : ℕ} (hT : Fintype.card ι ≤ T)
    {H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : ∀ K, Experts.IsOnlineAlgorithm (H K)) :
    RandomizedPolicy ι :=
  let N := Fintype.card ι
  let K := Experts.mabBlockCount N T
  let m := Experts.mabBlockLen N T
  have hm : 0 < m := Experts.mabBlockLen_pos Fintype.card_pos hT
  have hNm : N ≤ m := Experts.le_mabBlockLen Fintype.card_pos hT
  have : Nonempty (ι ↪ Fin m) :=
    ⟨(Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hNm)⟩
  mabPolicy K hm (Experts.uniformInjExplorationSchedule hm hNm) (hH K)

/-- **Partial-information block-exploration reduction in the unified `Bandits` interface**
([BlumMansour2007AGT, Theorem 4.17, pp. 94–96]): for any `N`-armed `[0, 1]`-loss oblivious bandit
`E`, horizon `T ≥ N`, and causal full-information algorithm family `H K` with `K`-round external
regret at most `C * √(K * ln N)` (`C ≥ 0`), the standalone `RandomizedPolicy`
`mabBlockPolicy hT hH` satisfies
`E.pseudoRegret (mabBlockPolicy hT hH) T ≤ (3 + 2 * C) * T^{2/3} * N^{1/3} * ln N`. -/
theorem mabBlockPolicy_pseudoRegret_le [Nonempty ι] (E : ObliviousBandit ι) {T : ℕ}
    (hT : Fintype.card ι ≤ T) {H : ℕ → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hH : ∀ K, Experts.IsOnlineAlgorithm (H K)) {C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ K (c : ℕ → ι → ℝ), (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H K c τ i * c τ i ≤
        ∑ τ ∈ range K, c τ k + C * √((K : ℝ) * log (Fintype.card ι))) :
    E.pseudoRegret (mabBlockPolicy hT hH) T ≤
      (3 + 2 * C) * (T : ℝ) ^ ((2 : ℝ) / 3) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) *
        log (Fintype.card ι) := by
  classical
  have hm : 0 < Experts.mabBlockLen (Fintype.card ι) T :=
    Experts.mabBlockLen_pos Fintype.card_pos hT
  have hNm : Fintype.card ι ≤ Experts.mabBlockLen (Fintype.card ι) T :=
    Experts.le_mabBlockLen Fintype.card_pos hT
  have : Nonempty (ι ↪ Fin (Experts.mabBlockLen (Fintype.card ι) T)) :=
    ⟨(Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hNm)⟩
  rw [E.pseudoRegret_def, mabBlockPolicy, expectedLoss_mabPolicy, E.bestCumLoss_eq_minCumLoss]
  have h := Experts.mabPlay_expected_loss_le_two_thirds hT hH hC hreg
    (fun t _ i => E.mem_unitInterval t i)
  dsimp only at h
  linarith

/-- Explicit Polynomial Weights block-exploration `RandomizedPolicy` for horizon `T ≥ N`,
instantiating `mabBlockPolicy` with capped Polynomial Weights
`prob (mwFactor (min √(ln N / K) (1 / 2)))`. -/
noncomputable def mabMWPolicy [Nonempty ι] {T : ℕ} (hT : Fintype.card ι ≤ T) :
    RandomizedPolicy ι :=
  mabBlockPolicy hT (H := fun K =>
    Experts.prob (Experts.mwFactor (min √(log (Fintype.card ι) / K) (1 / 2))))
    (fun K => Experts.isOnlineAlgorithm_prob fun x hx => by
      have hmul := mul_le_mul (min_le_right √(log (Fintype.card ι) / K) (1 / 2))
        hx.2 hx.1 (by positivity)
      rw [Experts.mwFactor_apply]
      linarith)

/-- **Explicit Polynomial Weights instantiation of Theorem 4.17 in the unified `Bandits`
interface** ([BlumMansour2007AGT, Theorem 4.17, pp. 94–96]): for any `[0, 1]`-loss
`ObliviousBandit E` and horizon `T ≥ N = Fintype.card ι`, the standalone `RandomizedPolicy`
`mabMWPolicy hT` satisfies
`E.pseudoRegret (mabMWPolicy hT) T ≤ 7 * T^{2/3} * N^{1/3} * ln N`. -/
theorem mabMWPolicy_pseudoRegret_le [Nonempty ι] (E : ObliviousBandit ι) {T : ℕ}
    (hT : Fintype.card ι ≤ T) :
    E.pseudoRegret (mabMWPolicy hT) T ≤
      7 * (T : ℝ) ^ ((2 : ℝ) / 3) * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 3) *
        log (Fintype.card ι) := by
  have h7 : (3 : ℝ) + 2 * 2 = 7 := by norm_num
  simpa only [mabMWPolicy, h7] using mabBlockPolicy_pseudoRegret_le E hT _ zero_le_two
    (fun _ _ hc => Experts.mw_regret_le_sqrt_of_mem_Icc hc)

end Cslib.MachineLearning.OnlineLearning.Bandits
