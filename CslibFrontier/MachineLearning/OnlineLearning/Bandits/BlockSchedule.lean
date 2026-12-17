/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Greedy
public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeUpdate
public import Mathlib.Data.Fintype.CardEmbedding
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith

/-!
# Block averages, collision-free exploration schedules, and causal decoupling

This module provides the block-level full-information and exploration-schedule machinery behind the
adversarial multi-armed bandit reduction of [BlumMansour2007AGT, §4.6, pp. 94–95]:

* **Full-information block learner (`FIB`)** (`blockAvgLoss`, `blockFullInfo`,
  `blockFullInfo_loss_le`): over `K` blocks of length `m`, playing `p^τ = H (blockAvgLoss m ℓ) τ`
  throughout block `τ` incurs cumulative loss at most `minCumLoss ℓ (K * m) + m * R`.
* **Collision-free exploration schedules** (`ExplorationSchedule`, `uniformInjExplorationSchedule`):
  each outcome `ω : Ω` maps the actions injectively to distinct in-block offsets `ι ↪ Fin m` whose
  marginal distribution under uniform averaging is uniform on `Fin m`.
* **Unbiased exploration feedback and causal decoupling** (`exploredLoss`, `expect_exploredLoss_eq`,
  `expect_online_mul_exploredLoss_eq`, `expect_minCumLoss_exploredLoss_le` —
  [BlumMansour2007AGT, §4.6, eq. (4.2), p. 95]): for any causal `IsOnlineAlgorithm H`,
  `𝔼_ω[⟨p^τ(ω), ĉ^τ(ω)⟩] = 𝔼_ω[⟨p^τ(ω), c^τ⟩]` and `𝔼_ω[min_i Ĉ_i^K] ≤ min_i C_i^K`.

The partial-information bandit learner `mabPlay`, its `Bandits.RandomizedPolicy` bridge, and the
`O(T^{2/3} N^{1/3} ln N)` reduction build on this module in
`CslibFrontier.MachineLearning.OnlineLearning.Bandits.BlockReduction`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.blockAvgLoss`: block-average loss vector `c^τ`.
* `Cslib.MachineLearning.OnlineLearning.Experts.blockFullInfo`: full-information learner playing
  constant distributions across blocks (`FIB`).
* `Cslib.MachineLearning.OnlineLearning.Experts.ExplorationSchedule`: collision-free block
  exploration schedule with uniform marginal exploration times.
* `Cslib.MachineLearning.OnlineLearning.Experts.uniformInjExplorationSchedule`: canonical uniform
  schedule over all injections `ι ↪ Fin m`.
* `Cslib.MachineLearning.OnlineLearning.Experts.exploredLoss`: single-arm bandit estimate `ĉ^τ`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.blockFullInfo_loss_le`: full-information block
  regret bound `L_FIB^{K m} ≤ minCumLoss ℓ (K * m) + m * R` ([BlumMansour2007AGT, §4.6, p. 94]).
* `Cslib.MachineLearning.OnlineLearning.Experts.expect_exploredLoss_eq`,
  `Cslib.MachineLearning.OnlineLearning.Experts.expect_online_mul_exploredLoss_eq`,
  `Cslib.MachineLearning.OnlineLearning.Experts.expect_minCumLoss_exploredLoss_le`: unbiasedness,
  causal decoupling ([BlumMansour2007AGT, eq. (4.2), p. 95]), and expected-minimum inequality.

## References

* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-! ### Block indexing helpers -/

theorem blockIdx_lt {σ B m : ℕ} (hσ : σ < B) (r : Fin m) : σ * m + r.val < B * m :=
  calc σ * m + r.val < (σ + 1) * m := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left r.isLt _
    _ ≤ B * m := Nat.mul_le_mul_right m hσ

private theorem blockIdx_lt_of_lt_div {σ t m : ℕ} (hσ : σ < t / m) (r : Fin m) :
    σ * m + r.val < t :=
  (blockIdx_lt hσ r).trans_le (Nat.div_mul_le_self t m)

/-! ### Block averages and the full-information block learner (`FIB`) -/

/-- Block-average loss vector `c^τ` of block `τ` of length `m` [BlumMansour2007AGT, §4.6, p. 94]:
`c^τ_i = (∑_{r < m} ℓ(τ * m + r, i)) / m`. -/
noncomputable def blockAvgLoss (m : ℕ) (ℓ : ℕ → ι → ℝ) (τ : ℕ) (i : ι) : ℝ :=
  (∑ r : Fin m, ℓ (τ * m + r.val) i) / m

omit [Fintype ι] in
theorem blockAvgLoss_apply (m : ℕ) (ℓ : ℕ → ι → ℝ) (τ : ℕ) (i : ι) :
    blockAvgLoss m ℓ τ i = (∑ r : Fin m, ℓ (τ * m + r.val) i) / m := by rw [blockAvgLoss]

omit [Fintype ι] in
/-- Block-average losses remain in `[0, 1]` when the underlying per-round losses are in `[0, 1]`. -/
theorem blockAvgLoss_mem_Icc {m : ℕ} (hm : 0 < m) {ℓ : ℕ → ι → ℝ} {τ : ℕ} {i : ι}
    (hℓ : ∀ r : Fin m, ℓ (τ * m + r.val) i ∈ Set.Icc (0 : ℝ) 1) :
    blockAvgLoss m ℓ τ i ∈ Set.Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold blockAvgLoss
  constructor
  · exact div_nonneg (sum_nonneg fun r _ => (hℓ r).1) hm_pos.le
  · rw [div_le_one hm_pos]
    calc ∑ r : Fin m, ℓ (τ * m + r.val) i
        ≤ ∑ _r : Fin m, (1 : ℝ) := sum_le_sum fun r _ => (hℓ r).2
      _ = m := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

omit [Fintype ι] in
/-- Multiplying the cumulative block-average loss by block length `m` recovers the cumulative loss
over `K * m` rounds. -/
theorem mul_sum_blockAvgLoss {m : ℕ} (hm : 0 < m) (ℓ : ℕ → ι → ℝ) (K : ℕ) (i : ι) :
    (m : ℝ) * ∑ τ ∈ range K, blockAvgLoss m ℓ τ i = ∑ t ∈ range (K * m), ℓ t i := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [blockAvgLoss, mul_sum]
  rw [Finset.sum_range_mul_blocks (fun t => ℓ t i) K m]
  exact sum_congr rfl fun τ _ => mul_div_cancel₀ _ hm_ne

omit [Fintype ι] in
private theorem blockAvgLoss_congr {m : ℕ} {ℓ ℓ' : ℕ → ι → ℝ} {τ : ℕ}
    (h : ∀ r : Fin m, ℓ (τ * m + r.val) = ℓ' (τ * m + r.val)) :
    blockAvgLoss m ℓ τ = blockAvgLoss m ℓ' τ := by
  funext i
  simp only [blockAvgLoss]
  congr 1
  exact sum_congr rfl fun r _ => congrFun (h r) i

omit [Fintype ι] in
/-- Multiplying the minimum cumulative block-average loss by `m` recovers `minCumLoss ℓ (K * m)`. -/
theorem mul_minCumLoss_blockAvgLoss [Finite ι] [Nonempty ι] {m : ℕ} (hm : 0 < m)
    (ℓ : ℕ → ι → ℝ) (K : ℕ) :
    (m : ℝ) * minCumLoss (blockAvgLoss m ℓ) K = minCumLoss ℓ (K * m) := by
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := exists_sum_eq_minCumLoss ℓ (K * m)
    rw [← hi₀, ← mul_sum_blockAvgLoss hm ℓ K i₀]
    exact mul_le_mul_of_nonneg_left (minCumLoss_le (blockAvgLoss m ℓ) K i₀) hm_nn
  · obtain ⟨i₀, hi₀⟩ := exists_sum_eq_minCumLoss (blockAvgLoss m ℓ) K
    rw [← hi₀, mul_sum_blockAvgLoss hm ℓ K i₀]
    exact minCumLoss_le ℓ (K * m) i₀

/-- The full-information block learner `FIB` [BlumMansour2007AGT, §4.6, p. 94]: throughout block
`τ = t / m`, it plays the constant distribution `H (blockAvgLoss m ℓ) τ`. -/
noncomputable def blockFullInfo (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (m : ℕ) (ℓ : ℕ → ι → ℝ)
    (t : ℕ) : ι → ℝ :=
  H (blockAvgLoss m ℓ) (t / m)

omit [Fintype ι] in
theorem blockFullInfo_apply (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) (m : ℕ) (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    blockFullInfo H m ℓ t = H (blockAvgLoss m ℓ) (t / m) := by
  rw [blockFullInfo]

omit [Fintype ι] in
private theorem blockAvgLoss_history_mem_Icc {m t : ℕ} {ℓ : ℕ → ι → ℝ}
    (hℓ : ∀ s < t / m * m, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ σ < t / m, ∀ i, blockAvgLoss m ℓ σ i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro σ hσ
    simp at hσ
  · exact fun σ hσ i => blockAvgLoss_mem_Icc hm fun r => hℓ _ (blockIdx_lt hσ r) i

/-- If `H` is an online algorithm then `blockFullInfo H m` is an online algorithm. -/
theorem isOnlineAlgorithm_blockFullInfo {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H)
    (m : ℕ) : IsOnlineAlgorithm (blockFullInfo H m) where
  nonneg hℓ i := hH.nonneg
    (blockAvgLoss_history_mem_Icc fun s hs => hℓ s (hs.trans_le (Nat.div_mul_le_self _ m))) i
  sum_eq_one hℓ := hH.sum_eq_one
    (blockAvgLoss_history_mem_Icc fun s hs => hℓ s (hs.trans_le (Nat.div_mul_le_self _ m)))
  congr hℓ h := hH.congr
    (blockAvgLoss_history_mem_Icc fun s hs => hℓ s (hs.trans_le (Nat.div_mul_le_self _ m)))
    fun _ hσ => blockAvgLoss_congr fun r => h _ (blockIdx_lt_of_lt_div hσ r)

/-- Exact total loss of `blockFullInfo H m` over `K` blocks of length `m`
[BlumMansour2007AGT, §4.6, p. 94]: `L_FIB^{K m} = m * ∑ τ < K, ⟨p^τ, c^τ⟩`. -/
theorem blockFullInfo_loss_eq (H : (ℕ → ι → ℝ) → ℕ → ι → ℝ) {K m : ℕ} (hm : 0 < m)
    (ℓ : ℕ → ι → ℝ) :
    ∑ t ∈ range (K * m), ∑ i, blockFullInfo H m ℓ t i * ℓ t i =
      (m : ℝ) * ∑ τ ∈ range K, ∑ i, H (blockAvgLoss m ℓ) τ i * blockAvgLoss m ℓ τ i := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Finset.sum_range_mul_blocks _ K m, mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  calc ∑ r : Fin m, ∑ i, blockFullInfo H m ℓ (τ * m + r.val) i * ℓ (τ * m + r.val) i
      = ∑ i, H (blockAvgLoss m ℓ) τ i * ∑ r : Fin m, ℓ (τ * m + r.val) i := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by
            rw [blockFullInfo, mul_comm τ m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero]
    _ = (m : ℝ) * ∑ i, H (blockAvgLoss m ℓ) τ i * blockAvgLoss m ℓ τ i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [blockAvgLoss, mul_left_comm, mul_div_cancel₀ _ hm_ne]

/-- Full-information block regret bound [BlumMansour2007AGT, §4.6, p. 94]:
if `H` achieves external regret at most `R` on `blockAvgLoss m ℓ` over `K` blocks, then
`L_FIB^{K m} ≤ minCumLoss ℓ (K * m) + m * R`. -/
theorem blockFullInfo_loss_le [Nonempty ι] {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} {K m : ℕ}
    (hm : 0 < m) {ℓ : ℕ → ι → ℝ} {R : ℝ}
    (hreg : ∀ k : ι,
      ∑ τ ∈ range K, ∑ i, H (blockAvgLoss m ℓ) τ i * blockAvgLoss m ℓ τ i ≤
        ∑ τ ∈ range K, blockAvgLoss m ℓ τ k + R) :
    ∑ t ∈ range (K * m), ∑ i, blockFullInfo H m ℓ t i * ℓ t i ≤
      minCumLoss ℓ (K * m) + (m : ℝ) * R := by
  obtain ⟨k₀, hk₀⟩ := exists_sum_eq_minCumLoss (blockAvgLoss m ℓ) K
  rw [blockFullInfo_loss_eq H hm ℓ, ← mul_minCumLoss_blockAvgLoss hm ℓ K]
  calc (m : ℝ) * ∑ τ ∈ range K, ∑ i, H (blockAvgLoss m ℓ) τ i * blockAvgLoss m ℓ τ i
      ≤ (m : ℝ) * (minCumLoss (blockAvgLoss m ℓ) K + R) :=
        mul_le_mul_of_nonneg_left (hk₀ ▸ hreg k₀) (Nat.cast_nonneg m)
    _ = (m : ℝ) * minCumLoss (blockAvgLoss m ℓ) K + (m : ℝ) * R := mul_add _ _ _

/-! ### Collision-free exploration schedules -/

/-- A collision-free exploration schedule for a finite action space `ι` inside a block of length
`m` [BlumMansour2007AGT, §4.6, p. 95]. Each outcome `ω : Ω` maps the actions injectively to
distinct offsets `time ω : ι ↪ Fin m`, and the marginal distribution of `time ω i` under a uniform
draw `ω : Ω` is uniform on `Fin m`. -/
structure ExplorationSchedule (ι : Type*) (m : ℕ) (Ω : Type*) [Fintype Ω] where
  /-- Pairwise distinct in-block exploration offsets assigned by outcome `ω`. -/
  time : Ω → ι ↪ Fin m
  /-- Uniform marginal: for each action `i`, `time ω i` is uniformly distributed on `Fin m`. -/
  expect_apply : ∀ (i : ι) (f : Fin m → ℝ),
    (𝔼 ω : Ω, f (time ω i)) = (∑ r : Fin m, f r) / m

/-- Right-shift permutation of `ι ↪ Fin m` adding `s : Fin m` to every offset. -/
private def shiftEmbEquiv {m : ℕ} [NeZero m] (s : Fin m) : (ι ↪ Fin m) ≃ (ι ↪ Fin m) where
  toFun ω :=
    { toFun := fun i => ω i + s
      inj' := fun _ _ h => ω.injective (add_right_cancel h) }
  invFun ω :=
    { toFun := fun i => ω i - s
      inj' := fun _ _ h => ω.injective (sub_left_inj.mp h) }
  left_inv ω := by
    ext i
    exact congrArg Fin.val (add_sub_cancel_right (ω i) s)
  right_inv ω := by
    ext i
    exact congrArg Fin.val (sub_add_cancel (ω i) s)

/-- Canonical uniform exploration schedule over all collision-free injections `ι ↪ Fin m`
(`|ι| ≤ m`, `0 < m`), matching [BlumMansour2007AGT, §4.6, p. 95]. -/
noncomputable def uniformInjExplorationSchedule {m : ℕ}
    (hm : 0 < m) (hcard : Fintype.card ι ≤ m) :
    ExplorationSchedule ι m (ι ↪ Fin m) where
  time := id
  expect_apply i f := by
    have : NeZero m := ⟨hm.ne'⟩
    have : Nonempty (ι ↪ Fin m) :=
      ⟨(Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)⟩
    have hshift : ∀ s : Fin m,
        (𝔼 ω : ι ↪ Fin m, f (ω i)) = 𝔼 ω : ι ↪ Fin m, f (ω i + s) := fun s =>
      (Fintype.expect_equiv (shiftEmbEquiv s) (fun ω => f (ω i + s)) (fun ω => f (ω i))
        fun _ => rfl).symm
    calc (𝔼 ω : ι ↪ Fin m, f (ω i))
        = 𝔼 _s : Fin m, 𝔼 ω : ι ↪ Fin m, f (ω i) := (Fintype.expect_const _).symm
      _ = 𝔼 s : Fin m, 𝔼 ω : ι ↪ Fin m, f (ω i + s) := expect_congr rfl fun s _ => hshift s
      _ = 𝔼 ω : ι ↪ Fin m, 𝔼 s : Fin m, f (ω i + s) := expect_comm _ _ _
      _ = 𝔼 _ω : ι ↪ Fin m, (∑ r : Fin m, f r) / m := expect_congr rfl fun ω _ => by
            rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
            congr 1
            exact Fintype.sum_equiv (Equiv.addLeft (ω i)) _ _ fun _ => rfl
      _ = (∑ r : Fin m, f r) / m := Fintype.expect_const _

@[simp] theorem uniformInjExplorationSchedule_time {m : ℕ}
    (hm : 0 < m) (hcard : Fintype.card ι ≤ m) (ω : ι ↪ Fin m) (i : ι) :
    (uniformInjExplorationSchedule hm hcard).time ω i = ω i := by
  simp only [uniformInjExplorationSchedule, id_eq]

/-! ### Unbiased exploration feedback `ĉ` and causal decoupling -/

/-- The single-arm exploration loss estimate `ĉ^τ` fed to the full-information base algorithm
[BlumMansour2007AGT, §4.6, p. 95]: for each block `τ < K` and action `i`,
`exploredLoss sched ω ℓ τ i = ℓ (τ * m + time (ω τ) i) i`, reading only the loss of action `i` at
the single round where action `i` is deterministically played. -/
def exploredLoss {m K : ℕ} {Ω : Type*} [Fintype Ω] (sched : ExplorationSchedule ι m Ω)
    (ω : Fin K → Ω) (ℓ : ℕ → ι → ℝ) (τ : ℕ) (i : ι) : ℝ :=
  if hτ : τ < K then ℓ (τ * m + (sched.time (ω ⟨τ, hτ⟩) i).val) i else 0

omit [Fintype ι] in
theorem exploredLoss_of_lt {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (sched : ExplorationSchedule ι m Ω) (ω : Fin K → Ω) (ℓ : ℕ → ι → ℝ)
    {τ : ℕ} (hτ : τ < K) (i : ι) :
    exploredLoss sched ω ℓ τ i = ℓ (τ * m + (sched.time (ω ⟨τ, hτ⟩) i).val) i := by
  simp only [exploredLoss, hτ, ↓reduceDIte]

omit [Fintype ι] in
theorem exploredLoss_mem_Icc_of_obs {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (sched : ExplorationSchedule ι m Ω) (ω : Fin K → Ω) {ℓ : ℕ → ι → ℝ} {τ : ℕ}
    (hobs : ∀ σ : Fin K, σ.val < τ → ∀ i : ι,
      ℓ (σ.val * m + (sched.time (ω σ) i).val) i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ σ < τ, ∀ i : ι, exploredLoss sched ω ℓ σ i ∈ Set.Icc (0 : ℝ) 1 := by
  intro σ hσ i
  by_cases hσK : σ < K
  · rw [exploredLoss_of_lt sched ω ℓ hσK i]
    exact hobs ⟨σ, hσK⟩ hσ i
  · simp only [exploredLoss, hσK, ↓reduceDIte, Set.mem_Icc, le_refl, zero_le_one, and_self]

omit [Fintype ι] in
theorem exploredLoss_mem_Icc {m K : ℕ} {Ω : Type*} [Fintype Ω]
    (sched : ExplorationSchedule ι m Ω) (ω : Fin K → Ω) {ℓ : ℕ → ι → ℝ}
    (hℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {τ : ℕ} (hτ : τ < K) (i : ι) :
    exploredLoss sched ω ℓ τ i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [exploredLoss_of_lt sched ω ℓ hτ i]
  exact hℓ _ (blockIdx_lt hτ _) i

omit [Fintype ι] in
/-- Unbiasedness of `exploredLoss` [BlumMansour2007AGT, §4.6, p. 95]:
for every block `τ < K` and action `i`, `𝔼_ω[ĉ^τ_i] = c^τ_i`. -/
theorem expect_exploredLoss_eq {m K : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (sched : ExplorationSchedule ι m Ω) (ℓ : ℕ → ι → ℝ) {τ : ℕ} (hτ : τ < K) (i : ι) :
    (𝔼 ω : Fin K → Ω, exploredLoss sched ω ℓ τ i) = blockAvgLoss m ℓ τ i := by
  rw [← Fintype.expect_expect_update (fun ω : Fin K → Ω => exploredLoss sched ω ℓ τ i) ⟨τ, hτ⟩]
  simp only [exploredLoss_of_lt _ _ ℓ hτ i, Function.update_self, Fintype.expect_const]
  exact sched.expect_apply i fun r => ℓ (τ * m + r.val) i

/-- **Causal decoupling identity** [BlumMansour2007AGT, §4.6, eq. (4.2), p. 95]: because `H` is
causal on `[0, 1]` histories, its round-`τ` distribution depends only on blocks `< τ` and is
independent of `ω τ`, so `𝔼_ω[⟨p^τ(ω), ĉ^τ(ω)⟩] = 𝔼_ω[⟨p^τ(ω), c^τ⟩]`. -/
theorem expect_online_mul_exploredLoss_eq {m K : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (sched : ExplorationSchedule ι m Ω) {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {τ : ℕ} (hτ : τ < K) :
    (𝔼 ω : Fin K → Ω,
        ∑ i, H (exploredLoss sched ω ℓ) τ i * exploredLoss sched ω ℓ τ i) =
      𝔼 ω : Fin K → Ω,
        ∑ i, H (exploredLoss sched ω ℓ) τ i * blockAvgLoss m ℓ τ i := by
  rw [← Fintype.expect_expect_update
    (fun ω : Fin K → Ω => ∑ i, H (exploredLoss sched ω ℓ) τ i * exploredLoss sched ω ℓ τ i)
    ⟨τ, hτ⟩]
  have hinner : ∀ ω : Fin K → Ω,
      (𝔼 x : Ω, ∑ i, H (exploredLoss sched (Function.update ω ⟨τ, hτ⟩ x) ℓ) τ i *
          exploredLoss sched (Function.update ω ⟨τ, hτ⟩ x) ℓ τ i) =
        ∑ i, H (exploredLoss sched ω ℓ) τ i * blockAvgLoss m ℓ τ i := fun ω => by
    have hindep : ∀ x : Ω,
        H (exploredLoss sched (Function.update ω ⟨τ, hτ⟩ x) ℓ) τ =
          H (exploredLoss sched ω ℓ) τ := fun x =>
      hH.congr
        (fun σ hσ j => exploredLoss_mem_Icc sched _ hℓ (lt_trans hσ hτ) j)
        fun σ hσ => by
          funext j
          have hσK : σ < K := lt_trans hσ hτ
          have hne : (⟨σ, hσK⟩ : Fin K) ≠ ⟨τ, hτ⟩ := fun h => hσ.ne (congrArg Fin.val h)
          simp only [exploredLoss_of_lt sched _ ℓ hσK j, Function.update_of_ne hne]
    calc (𝔼 x : Ω, ∑ i, H (exploredLoss sched (Function.update ω ⟨τ, hτ⟩ x) ℓ) τ i *
            exploredLoss sched (Function.update ω ⟨τ, hτ⟩ x) ℓ τ i)
        = 𝔼 x : Ω, ∑ i, H (exploredLoss sched ω ℓ) τ i *
            ℓ (τ * m + (sched.time x i).val) i := by
          refine expect_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
          rw [hindep x, exploredLoss_of_lt sched _ ℓ hτ i, Function.update_self]
      _ = ∑ i, 𝔼 x : Ω, H (exploredLoss sched ω ℓ) τ i *
            ℓ (τ * m + (sched.time x i).val) i := expect_sum_comm _ _ _
      _ = ∑ i, H (exploredLoss sched ω ℓ) τ i * blockAvgLoss m ℓ τ i :=
          sum_congr rfl fun i _ => by
            rw [← mul_expect]
            congr 1
            exact sched.expect_apply i (fun r => ℓ (τ * m + r.val) i)
  exact expect_congr rfl fun ω _ => hinner ω

omit [Fintype ι] in
/-- Expected minimum of cumulative explored losses is at most the minimum cumulative true block
average (`𝔼[min_i Ĉ_i^K] ≤ min_i C_i^K`) [BlumMansour2007AGT, §4.6, p. 95]. -/
theorem expect_minCumLoss_exploredLoss_le [Finite ι] [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] (sched : ExplorationSchedule ι m Ω) (ℓ : ℕ → ι → ℝ) :
    (𝔼 ω : Fin K → Ω, minCumLoss (exploredLoss sched ω ℓ) K) ≤
      minCumLoss (blockAvgLoss m ℓ) K := by
  refine le_minCumLoss_iff.mpr fun i => ?_
  calc (𝔼 ω : Fin K → Ω, minCumLoss (exploredLoss sched ω ℓ) K)
      ≤ 𝔼 ω : Fin K → Ω, ∑ τ ∈ range K, exploredLoss sched ω ℓ τ i :=
        expect_le_expect fun ω _ => minCumLoss_le (exploredLoss sched ω ℓ) K i
    _ = ∑ τ ∈ range K, 𝔼 ω : Fin K → Ω, exploredLoss sched ω ℓ τ i := expect_sum_comm _ _ _
    _ = ∑ τ ∈ range K, blockAvgLoss m ℓ τ i :=
        sum_congr rfl fun τ hτ => expect_exploredLoss_eq sched ℓ (mem_range.mp hτ) i

/-- Expected cumulative block-average loss of a causal online learner fed `exploredLoss` is at most
`minCumLoss (blockAvgLoss m ℓ) K + R`. -/
theorem expect_sum_online_mul_blockAvgLoss_le [Nonempty ι] {m K : ℕ} {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] (sched : ExplorationSchedule ι m Ω)
    {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ} (hH : IsOnlineAlgorithm H)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ t < K * m, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {R : ℝ}
    (hreg : ∀ c : ℕ → ι → ℝ, (∀ τ < K, ∀ i, c τ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ τ ∈ range K, ∑ i, H c τ i * c τ i ≤ ∑ τ ∈ range K, c τ k + R) :
    (𝔼 ω : Fin K → Ω,
        ∑ τ ∈ range K, ∑ i, H (exploredLoss sched ω ℓ) τ i * blockAvgLoss m ℓ τ i) ≤
      minCumLoss (blockAvgLoss m ℓ) K + R := by
  have hdec : (𝔼 ω : Fin K → Ω,
      ∑ τ ∈ range K, ∑ i, H (exploredLoss sched ω ℓ) τ i * blockAvgLoss m ℓ τ i) =
      𝔼 ω : Fin K → Ω,
        ∑ τ ∈ range K, ∑ i, H (exploredLoss sched ω ℓ) τ i * exploredLoss sched ω ℓ τ i := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun τ hτ =>
      (expect_online_mul_exploredLoss_eq sched hH hℓ (mem_range.mp hτ)).symm
  rw [hdec]
  have hpt : ∀ ω : Fin K → Ω,
      ∑ τ ∈ range K, ∑ i, H (exploredLoss sched ω ℓ) τ i * exploredLoss sched ω ℓ τ i ≤
        minCumLoss (exploredLoss sched ω ℓ) K + R := fun ω => by
    obtain ⟨k₀, hk₀⟩ := exists_sum_eq_minCumLoss (exploredLoss sched ω ℓ) K
    rw [← hk₀]
    exact hreg (exploredLoss sched ω ℓ)
      (fun τ hτ i => exploredLoss_mem_Icc sched ω hℓ hτ i) k₀
  calc (𝔼 ω : Fin K → Ω, ∑ τ ∈ range K,
          ∑ i, H (exploredLoss sched ω ℓ) τ i * exploredLoss sched ω ℓ τ i)
      ≤ 𝔼 ω : Fin K → Ω, (minCumLoss (exploredLoss sched ω ℓ) K + R) :=
        expect_le_expect fun ω _ => hpt ω
    _ = (𝔼 ω : Fin K → Ω, minCumLoss (exploredLoss sched ω ℓ) K) + R := by
        rw [expect_add_distrib, Fintype.expect_const]
    _ ≤ minCumLoss (blockAvgLoss m ℓ) K + R := by
        linarith [expect_minCumLoss_exploredLoss_le (K := K) sched ℓ]

end Cslib.MachineLearning.OnlineLearning.Experts
