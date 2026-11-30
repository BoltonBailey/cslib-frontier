/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.InternalRegret
public import CslibFrontier.MachineLearning.OnlineLearning.LowerBounds
public import CslibFrontier.MachineLearning.OnlineLearning.SwapRegret
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-box external-to-swap regret reduction

This module formalizes the generic black-box reduction from any external-regret online algorithm
(`IsOnlineAlgorithm`) to a swap-regret online algorithm of [BlumMansour2007AGT, §4.5, Definition
4.14, Theorem 4.15, Corollary 4.16, and Exercise 4.6, pp. 92–94, 101], reusing
`swap_regret_le_sum_regret` from `SwapRegret.lean` and `Matrix.stationaryVec` from
`Stochastic.lean`.

While `SwapRegret.lean` constructs the coupled Hedge instantiation (`blumMansourProb`) directly,
this module constructs the black-box master learner `swapMasterProb A` for *any* family
`A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ` of causal online algorithms (`IsOnlineAlgorithm (A j)`):

* **Black-box master construction** (`swapMasterProb`, `swapMasterLoss`, `swapMasterMatrix`,
  `swapMasterProb_eq_stationaryVec`, `swapMasterProb_vecMul`, `isOnlineAlgorithm_swapMasterProb`):
  by well-founded recursion on the round index `t`, copy `j` receives the scaled losses
  `p s j * ℓ s` from rounds `s < t`, outputs row `j` of a row-stochastic matrix `Q t`, and the
  master outputs `p t = Matrix.stationaryVec (Q t)`. On `[0, 1]` histories, `swapMasterProb A` is
  itself a causal `IsOnlineAlgorithm`.
* **Theorem 4.15 — Black-box external-to-swap reduction** (`swapMasterProb_swap_regret_le_sum`,
  `swapMasterProb_swap_regret_le_card_mul` — [BlumMansour2007AGT, §4.5, Theorem 4.15, p. 93]):
  if each copy `A j` has external regret at most `R j` on `[0, 1]` losses, then `swapMasterProb A`
  has swap regret (`modRegret Set.univ`) at most `∑ j, R j`; in particular, `N` copies of any
  `R`-external-regret procedure (Definition 4.14) achieve swap regret at most `N * R`.
* **Corollary 4.16 and Exercise 4.6 via Polynomial Weights** (`swapMasterMW_swap_regret_le`,
  `swapMasterMW_swap_regret_le_sqrt` — [BlumMansour2007AGT, Corollary 4.16, p. 94, and Exercise 4.6,
  p. 101]): instantiating `swapMasterProb` with Polynomial Weights (`prob (mwFactor η)`) uses the
  second-order bound `mw_regret_le_sq` and `∑ j, ∑ t < T, (p t j * ℓ t (δ j))^2 ≤ T` to achieve
  swap regret `η * T + N * ln N / η` for `0 < η ≤ 1 / 2`, and with the capped rate
  `η = min √(N * ln N / T) (1 / 2)` achieves `2 * √(T * (N * ln N))` for *every* horizon `T : ℕ`
  and every `N ≥ 1` on `[0, 1]` losses (removing the `T ≥ N ln N` floor of `SwapRegret.lean`).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterProb`: black-box Blum–Mansour master
  distribution for arbitrary external-regret copies `A`.
* `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterLoss`: scaled loss sequence
  `p t j * ℓ t` fed to copy `j`.
* `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterMatrix`: row-stochastic matrix whose
  row `j` is copy `j`'s distribution.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterProb_eq_stationaryVec`,
  `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterProb_vecMul`,
  `Cslib.MachineLearning.OnlineLearning.Experts.isOnlineAlgorithm_swapMasterProb`: well-definedness,
  stationarity, and causality of `swapMasterProb A`.
* `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterProb_swap_regret_le_sum`,
  `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterProb_swap_regret_le_card_mul`:
  [BlumMansour2007AGT, Theorem 4.15].
* `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterMW_swap_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.Experts.swapMasterMW_swap_regret_le_sqrt`:
  [BlumMansour2007AGT, Corollary 4.16 and Exercise 4.6] via Polynomial Weights for every horizon
  `T : ℕ`.

## References

* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
* [A. Blum and Y. Mansour, *From External to Internal Regret*][BlumMansour2007]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Matrix Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Black-box Blum–Mansour master learner -/

/-- One-step recursion for `swapMasterProb`: given previous master distributions `prev` on rounds
`< t`, feed each copy `A j` the prefix scaled losses `prev s j * ℓ s` and return a stationary
vector of the resulting row-stochastic matrix. -/
private noncomputable def swapMasterStep (A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ℓ : ℕ → ι → ℝ)
    (t : ℕ) (prev : ∀ s < t, ι → ℝ) : ι → ℝ :=
  stationaryVec <| Matrix.of fun j i =>
    A j (fun s k => if hs : s < t then prev s hs j * ℓ s k else 0) t i

/-- **Black-box Blum–Mansour master learner** [BlumMansour2007AGT, §4.5, pp. 92–93]: combines any
family `A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ` of external-regret copies into a single master
distribution sequence via stationary vectors `p^t = p^t Q^t`. -/
noncomputable def swapMasterProb (A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ℓ : ℕ → ι → ℝ) :
    ℕ → ι → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf (swapMasterStep A ℓ)

/-- The scaled loss sequence `p^t_j * ℓ^t` fed to copy `j` in `swapMasterProb`. -/
noncomputable def swapMasterLoss (A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ℓ : ℕ → ι → ℝ)
    (j : ι) (t : ℕ) (i : ι) : ℝ :=
  swapMasterProb A ℓ t j * ℓ t i

/-- Row-stochastic matrix `Q^t` whose row `j` is copy `j`'s distribution on `swapMasterLoss`. -/
noncomputable def swapMasterMatrix (A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ℓ : ℕ → ι → ℝ) (t : ℕ) :
    Matrix ι ι ℝ :=
  Matrix.of fun j i => A j (swapMasterLoss A ℓ j) t i

theorem swapMasterLoss_apply (A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ℓ : ℕ → ι → ℝ)
    (j : ι) (t : ℕ) (i : ι) :
    swapMasterLoss A ℓ j t i = swapMasterProb A ℓ t j * ℓ t i := by
  rw [swapMasterLoss]

theorem swapMasterMatrix_apply (A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ) (ℓ : ℕ → ι → ℝ)
    (t : ℕ) (j i : ι) :
    swapMasterMatrix A ℓ t j i = A j (swapMasterLoss A ℓ j) t i := by
  rw [swapMasterMatrix, Matrix.of_apply]

/-- Joint strong induction on `t`: after any `[0, 1]`-valued history `ℓ 0, …, ℓ (t - 1)`,
`swapMasterProb A ℓ t` is a stationary distribution of the row-stochastic matrix
`swapMasterMatrix A ℓ t`. -/
private theorem swapMaster_inv [Nonempty ι] {A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hA : ∀ j, IsOnlineAlgorithm (A j)) {ℓ : ℕ → ι → ℝ} :
    ∀ t : ℕ, (∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ s < t, ∀ j i, swapMasterLoss A ℓ j s i ∈ Set.Icc (0 : ℝ) 1) ∧
      swapMasterMatrix A ℓ t ∈ rowStochastic ℝ ι ∧
      swapMasterProb A ℓ t = stationaryVec (swapMasterMatrix A ℓ t) ∧
      (∀ i, 0 ≤ swapMasterProb A ℓ t i) ∧
      ∑ i, swapMasterProb A ℓ t i = 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro hℓ
    have hloss : ∀ s < t, ∀ j i, swapMasterLoss A ℓ j s i ∈ Set.Icc (0 : ℝ) 1 := by
      intro s hs j i
      have ihs := ih s hs fun u hu => hℓ u (lt_trans hu hs)
      have hp0 : 0 ≤ swapMasterProb A ℓ s j := ihs.2.2.2.1 j
      have hp1 : swapMasterProb A ℓ s j ≤ 1 :=
        (single_le_sum (fun k _ => ihs.2.2.2.1 k) (mem_univ j)).trans_eq ihs.2.2.2.2
      rw [swapMasterLoss_apply]
      exact ⟨mul_nonneg hp0 (hℓ s hs i).1,
        (mul_le_mul hp1 (hℓ s hs i).2 (hℓ s hs i).1 zero_le_one).trans_eq (one_mul 1)⟩
    have hmat : swapMasterMatrix A ℓ t ∈ rowStochastic ℝ ι := by
      refine mem_rowStochastic_iff_sum.2 ⟨fun j i => ?_, fun j => ?_⟩
      · exact (hA j).nonneg (fun s hs i => hloss s hs j i) i
      · exact (hA j).sum_eq_one (fun s hs i => hloss s hs j i)
    have hprob_eq : swapMasterProb A ℓ t = stationaryVec (swapMasterMatrix A ℓ t) := by
      have hfix : swapMasterProb A ℓ t =
          swapMasterStep A ℓ t (fun s _ => swapMasterProb A ℓ s) :=
        WellFounded.fix_eq Nat.lt_wfRel.wf (swapMasterStep A ℓ) t
      rw [hfix]
      unfold swapMasterStep
      congr 1
      ext j i
      simp only [swapMasterMatrix, Matrix.of_apply]
      refine congrFun ((hA j).congr (fun s hs k => ?_) (fun s hs => ?_)) i
      · simp only [hs, ↓reduceDIte]
        exact hloss s hs j k
      · funext k
        simp only [hs, ↓reduceDIte, swapMasterLoss_apply]
    refine ⟨hloss, hmat, hprob_eq, ?_, ?_⟩
    · intro i
      rw [hprob_eq]
      exact stationaryVec_nonneg hmat i
    · rw [hprob_eq]
      exact sum_stationaryVec hmat

/-- On `[0, 1]` histories, `swapMasterMatrix A ℓ t` is row-stochastic. -/
theorem swapMasterMatrix_mem_rowStochastic [Nonempty ι] {A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hA : ∀ j, IsOnlineAlgorithm (A j)) {ℓ : ℕ → ι → ℝ} {t : ℕ}
    (hℓ : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    swapMasterMatrix A ℓ t ∈ rowStochastic ℝ ι :=
  (swapMaster_inv hA t hℓ).2.1

/-- On `[0, 1]` histories, `swapMasterProb A ℓ t` equals `stationaryVec (swapMasterMatrix A ℓ t)`.
-/
theorem swapMasterProb_eq_stationaryVec [Nonempty ι] {A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hA : ∀ j, IsOnlineAlgorithm (A j)) {ℓ : ℕ → ι → ℝ} {t : ℕ}
    (hℓ : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    swapMasterProb A ℓ t = stationaryVec (swapMasterMatrix A ℓ t) :=
  (swapMaster_inv hA t hℓ).2.2.1

/-- On `[0, 1]` histories, `swapMasterProb A ℓ t` is stationary for `swapMasterMatrix A ℓ t`. -/
theorem swapMasterProb_vecMul [Nonempty ι] {A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hA : ∀ j, IsOnlineAlgorithm (A j)) {ℓ : ℕ → ι → ℝ} {t : ℕ}
    (hℓ : ∀ s < t, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    swapMasterProb A ℓ t ᵥ* swapMasterMatrix A ℓ t = swapMasterProb A ℓ t := by
  rw [swapMasterProb_eq_stationaryVec hA hℓ]
  exact stationaryVec_vecMul (swapMasterMatrix_mem_rowStochastic hA hℓ)

/-- On `[0, 1]` histories, the scaled losses `swapMasterLoss A ℓ j s i` remain in `[0, 1]`. -/
theorem swapMasterLoss_mem_Icc [Nonempty ι] {A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hA : ∀ j, IsOnlineAlgorithm (A j)) {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) {s : ℕ} (hs : s < T) (j i : ι) :
    swapMasterLoss A ℓ j s i ∈ Set.Icc (0 : ℝ) 1 :=
  (swapMaster_inv hA T hℓ).1 s hs j i

/-- **Causality of `swapMasterProb`**: combining any family of causal online algorithms produces
a causal online algorithm (`IsOnlineAlgorithm`). -/
theorem isOnlineAlgorithm_swapMasterProb [Nonempty ι] {A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hA : ∀ j, IsOnlineAlgorithm (A j)) :
    IsOnlineAlgorithm (swapMasterProb A) where
  nonneg hℓ := (swapMaster_inv hA _ hℓ).2.2.2.1
  sum_eq_one hℓ := (swapMaster_inv hA _ hℓ).2.2.2.2
  congr {ℓ ℓ' t} hℓ h := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have hℓ' : ∀ s < t, ∀ i, ℓ' s i ∈ Set.Icc (0 : ℝ) 1 := fun s hs i => by
        rw [← congrFun (h s hs) i]
        exact hℓ s hs i
      rw [swapMasterProb_eq_stationaryVec hA hℓ, swapMasterProb_eq_stationaryVec hA hℓ']
      congr 1
      ext j i
      simp only [swapMasterMatrix, Matrix.of_apply]
      refine congrFun ((hA j).congr (fun s hs k => swapMasterLoss_mem_Icc hA hℓ hs j k)
        fun s hs => ?_) i
      funext k
      have hp := ih s hs (fun u hu => hℓ u (lt_trans hu hs)) (fun u hu => h u (lt_trans hu hs))
      simp only [swapMasterLoss_apply, hp, congrFun (h s hs) k]

/-! ### Theorem 4.15: Black-box external-to-swap regret reduction -/

/-- **Black-box Blum–Mansour reduction (per-copy form)** [BlumMansour2007AGT, §4.5, Theorem 4.15,
p. 93]: if each copy `A j` is a causal online algorithm achieving external regret at most `R j` on
its realized `[0, 1]` scaled losses `swapMasterLoss A ℓ j`, then `swapMasterProb A` has swap regret
at most `∑ j, R j`. -/
theorem swapMasterProb_swap_regret_le_sum [Nonempty ι] {A : ι → (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hA : ∀ j, IsOnlineAlgorithm (A j)) {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) {R : ι → ℝ}
    (hR : ∀ j k,
      ∑ t ∈ range T, ∑ i, A j (swapMasterLoss A ℓ j) t i * swapMasterLoss A ℓ j t i ≤
        ∑ t ∈ range T, swapMasterLoss A ℓ j t k + R j) :
    modRegret Set.univ (swapMasterProb A ℓ) ℓ T ≤ ∑ j, R j := by
  let ℓ' : ℕ → ι → ℝ := fun s i => if s < T then ℓ s i else 0
  have hℓ'_mem : ∀ s i, ℓ' s i ∈ Set.Icc (0 : ℝ) 1 := fun s i => by
    dsimp only [ℓ']
    split_ifs with hs
    · exact hℓ s hs i
    · exact ⟨le_rfl, zero_le_one⟩
  have hprob_eq : ∀ t < T, swapMasterProb A ℓ t = swapMasterProb A ℓ' t := fun t ht =>
    (isOnlineAlgorithm_swapMasterProb hA).congr (fun s hs => hℓ s (lt_trans hs ht)) fun s hs => by
      funext i
      simp only [ℓ', lt_trans hs ht, ↓reduceIte]
  have hmat_eq : ∀ t < T, swapMasterMatrix A ℓ t = swapMasterMatrix A ℓ' t := fun t ht => by
    ext j i
    simp only [swapMasterMatrix, Matrix.of_apply]
    exact congrFun ((hA j).congr (fun s hs k => swapMasterLoss_mem_Icc hA hℓ (lt_trans hs ht) j k)
      fun s hs => by
        funext k
        simp only [swapMasterLoss_apply, hprob_eq s (lt_trans hs ht), ℓ', lt_trans hs ht,
          ↓reduceIte]) i
  rw [modRegret_univ_le_iff]
  intro δ
  have hbase := swap_regret_le_sum_regret
    (p := swapMasterProb A ℓ') (q := swapMasterMatrix A ℓ') (ℓ := ℓ') (T := T) (R := R)
    (fun t => swapMasterProb_vecMul hA fun s _ i => hℓ'_mem s i)
    (fun j k => by
      have h := hR j k
      have hlhs : ∑ t ∈ range T, ∑ i,
          swapMasterMatrix A ℓ' t j i * (swapMasterProb A ℓ' t j * ℓ' t i) =
          ∑ t ∈ range T, ∑ i, A j (swapMasterLoss A ℓ j) t i * swapMasterLoss A ℓ j t i :=
        sum_congr rfl fun t ht => sum_congr rfl fun i _ => by
          have ht' := mem_range.mp ht
          rw [← hmat_eq t ht', ← hprob_eq t ht']
          simp only [swapMasterMatrix, Matrix.of_apply, swapMasterLoss_apply, ℓ', ht', ↓reduceIte]
      have hrhs : ∑ t ∈ range T, swapMasterProb A ℓ' t j * ℓ' t k =
          ∑ t ∈ range T, swapMasterLoss A ℓ j t k :=
        sum_congr rfl fun t ht => by
          have ht' := mem_range.mp ht
          rw [← hprob_eq t ht']
          simp only [swapMasterLoss_apply, ℓ', ht', ↓reduceIte]
      rwa [hlhs, hrhs])
    δ
  have hlhs_tot : ∑ t ∈ range T, ∑ i, swapMasterProb A ℓ t i * ℓ t i =
      ∑ t ∈ range T, ∑ i, swapMasterProb A ℓ' t i * ℓ' t i :=
    sum_congr rfl fun t ht => sum_congr rfl fun i _ => by
      have ht' := mem_range.mp ht
      simp only [hprob_eq t ht', ℓ', ht', ↓reduceIte]
  have hrhs_tot : ∑ t ∈ range T, ∑ i, swapMasterProb A ℓ t i * ℓ t (δ i) =
      ∑ t ∈ range T, ∑ i, swapMasterProb A ℓ' t i * ℓ' t (δ i) :=
    sum_congr rfl fun t ht => sum_congr rfl fun i _ => by
      have ht' := mem_range.mp ht
      simp only [hprob_eq t ht', ℓ', ht', ↓reduceIte]
  rwa [hlhs_tot, hrhs_tot]

/-- **Theorem 4.15 (uniform black-box external-to-swap reduction)** [BlumMansour2007AGT, §4.5,
Definition 4.14 and Theorem 4.15, p. 93]: given *any* causal online algorithm `H` achieving
external regret at most `R` over `T` rounds on all `[0, 1]` loss sequences, running `N` copies of
`H` inside `swapMasterProb (fun _ => H)` yields a causal online algorithm with swap regret at most
`N * R`. -/
theorem swapMasterProb_swap_regret_le_card_mul [Nonempty ι] {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hH : IsOnlineAlgorithm H) {T : ℕ} {R : ℝ}
    (hR : ∀ c : ℕ → ι → ℝ, (∀ s < T, ∀ i, c s i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : ι, ∑ t ∈ range T, ∑ i, H c t i * c t i ≤ ∑ t ∈ range T, c t k + R)
    {ℓ : ℕ → ι → ℝ} (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    modRegret Set.univ (swapMasterProb (fun _ => H) ℓ) ℓ T ≤ Fintype.card ι * R := by
  have h := swapMasterProb_swap_regret_le_sum (A := fun _ => H) (fun _ => hH) hℓ (R := fun _ => R)
    fun j k => hR (swapMasterLoss (fun _ => H) ℓ j)
      (fun s hs i => swapMasterLoss_mem_Icc (A := fun _ => H) (fun _ => hH) hℓ hs j i) k
  simpa only [sum_const, card_univ, nsmul_eq_mul] using h

/-! ### Corollary 4.16 and Exercise 4.6 via Polynomial Weights -/

omit [DecidableEq ι] in
private theorem isOnlineAlgorithm_mw_of_le_half [Nonempty ι] {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 2) :
    IsOnlineAlgorithm (prob (mwFactor η) : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :=
  isOnlineAlgorithm_prob fun x hx => by
    rw [mwFactor_apply]
    nlinarith [hx.1, hx.2]

/-- **Polynomial Weights instantiation of Theorem 4.15 / Exercise 4.6** [BlumMansour2007AGT, §4.5,
p. 94, and Exercise 4.6, p. 101]: running `N` Polynomial Weights copies (`prob (mwFactor η)`,
`0 < η ≤ 1 / 2`) inside `swapMasterProb` achieves swap regret at most `η * T + N * ln N / η` on
every `[0, 1]`-valued loss sequence (using `∑ j, ∑ t < T, (p t j * ℓ t (δ j)) ^ 2 ≤ T`). -/
theorem swapMasterMW_swap_regret_le [Nonempty ι] {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2)
    {ℓ : ℕ → ι → ℝ} {T : ℕ} (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ) ℓ T ≤
      η * T + Fintype.card ι * log (Fintype.card ι) / η := by
  have hA : ∀ _j : ι, IsOnlineAlgorithm (prob (mwFactor η) : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :=
    fun _ => isOnlineAlgorithm_mw_of_le_half hη.le hη'
  have hsum_bd := swapMasterProb_swap_regret_le_sum hA hℓ
    (R := fun j => η * ∑ t ∈ range T, swapMasterProb (fun _ => prob (mwFactor η)) ℓ t j +
      log (Fintype.card ι) / η) fun j k => by
      have hloss_mem : ∀ s < T, ∀ i,
          swapMasterLoss (fun _ => prob (mwFactor η)) ℓ j s i ∈ Set.Icc (0 : ℝ) 1 :=
        fun s hs i => swapMasterLoss_mem_Icc hA hℓ hs j i
      have hmw := mw_regret_le_sq (ℓ := swapMasterLoss (fun _ => prob (mwFactor η)) ℓ j) (T := T)
        hη (fun s hs i => by nlinarith [(hloss_mem s hs i).2]) k
      have hsq : ∑ t ∈ range T, swapMasterLoss (fun _ => prob (mwFactor η)) ℓ j t k ^ 2 ≤
          ∑ t ∈ range T, swapMasterProb (fun _ => prob (mwFactor η)) ℓ t j :=
        sum_le_sum fun t ht => by
          have ht' := mem_range.mp ht
          have hinv := swapMaster_inv hA t fun s hs => hℓ s (lt_trans hs ht')
          have hp0 : 0 ≤ swapMasterProb (fun _ => prob (mwFactor η)) ℓ t j := hinv.2.2.2.1 j
          have hp1 : swapMasterProb (fun _ => prob (mwFactor η)) ℓ t j ≤ 1 :=
            (single_le_sum (fun m _ => hinv.2.2.2.1 m) (mem_univ j)).trans_eq hinv.2.2.2.2
          rw [swapMasterLoss_apply]
          have h1 : (swapMasterProb (fun _ => prob (mwFactor η)) ℓ t j * ℓ t k) ^ 2 ≤
              swapMasterProb (fun _ => prob (mwFactor η)) ℓ t j ^ 2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_right (sq_nonneg _)
              (by nlinarith [(hℓ t ht' k).1, (hℓ t ht' k).2])
          nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq hη.le]
  have htot : ∑ j : ι, ∑ t ∈ range T, swapMasterProb (fun _ => prob (mwFactor η)) ℓ t j = T := by
    rw [sum_comm]
    calc ∑ t ∈ range T, ∑ j : ι, swapMasterProb (fun _ => prob (mwFactor η)) ℓ t j
        = ∑ _t ∈ range T, (1 : ℝ) := sum_congr rfl fun t ht =>
            (swapMaster_inv hA t fun s hs => hℓ s (lt_trans hs (mem_range.mp ht))).2.2.2.2
      _ = T := by simp
  refine hsum_bd.trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, htot, sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]

/-- **All-horizon `2 √(T N ln N)` swap regret via Polynomial Weights** [BlumMansour2007AGT,
Corollary 4.16, p. 94, and Exercise 4.6, p. 101]: for every nonempty finite action space of size
`N`, *every* horizon `T : ℕ` (no `T ≥ N ln N` floor), and every `[0, 1]`-valued loss sequence `ℓ`,
running `swapMasterProb` with capped Polynomial Weights rate `η = min √(N * ln N / T) (1 / 2)`
achieves swap regret at most `2 * √(T * (N * ln N))`. -/
theorem swapMasterMW_swap_regret_le_sqrt [Nonempty ι] {ℓ : ℕ → ι → ℝ} {T : ℕ}
    (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    let η := min √((Fintype.card ι : ℝ) * log (Fintype.card ι) / T) (1 / 2)
    modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ) ℓ T ≤
      2 * √(T * (Fintype.card ι * log (Fintype.card ι))) := by
  intro η
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · rw [modRegret_univ_le_iff]
    simp
  by_cases hn : 2 ≤ Fintype.card ι
  · set M : ℝ := Fintype.card ι * log (Fintype.card ι)
    have hM : 0 < M := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (log_pos (by exact_mod_cast hn))
    have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
    by_cases h4 : 4 * M ≤ T
    · have hdiv : M / T ≤ (1 / 2) ^ 2 := by rw [div_le_iff₀ hT0]; linarith
      have hη_le : √(M / T) ≤ 1 / 2 := sqrt_le_iff.mpr ⟨by norm_num, hdiv⟩
      have hη_pos : 0 < √(M / T) := sqrt_pos.mpr (div_pos hM hT0)
      have hη_eq : η = √(M / T) := min_eq_left hη_le
      rw [hη_eq]
      exact (swapMasterMW_swap_regret_le hη_pos hη_le hℓ).trans_eq
        (sqrt_div_mul_add_div_sqrt_div hM hT0)
    · have hη_eq : η = 1 / 2 :=
        min_eq_right (le_sqrt_of_sq_le (by rw [le_div_iff₀ hT0]; linarith))
      have hA : ∀ _j : ι, IsOnlineAlgorithm (prob (mwFactor (1 / 2)) : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :=
        fun _ => isOnlineAlgorithm_mw_of_le_half (by norm_num) le_rfl
      rw [hη_eq, modRegret_univ_le_iff]
      intro δ
      have hloss_le : ∑ t ∈ range T, ∑ i, swapMasterProb (fun _ => prob (mwFactor (1 / 2))) ℓ t i *
          ℓ t i ≤ T := by
        refine (sum_le_card_nsmul _ _ 1 fun t ht => ?_).trans_eq (by simp)
        have hinv := swapMaster_inv hA t fun s hs => hℓ s (lt_trans hs (mem_range.mp ht))
        calc ∑ i, swapMasterProb (fun _ => prob (mwFactor (1 / 2))) ℓ t i * ℓ t i
            ≤ ∑ i, swapMasterProb (fun _ => prob (mwFactor (1 / 2))) ℓ t i * 1 :=
              sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hℓ t (mem_range.mp ht) i).2
                (hinv.2.2.2.1 i)
          _ = 1 := by simp only [mul_one]; exact hinv.2.2.2.2
      have hδ_nn : 0 ≤ ∑ t ∈ range T, ∑ i,
          swapMasterProb (fun _ => prob (mwFactor (1 / 2))) ℓ t i * ℓ t (δ i) :=
        sum_nonneg fun t ht => sum_nonneg fun i _ =>
          mul_nonneg
            ((swapMaster_inv hA t fun s hs => hℓ s (lt_trans hs (mem_range.mp ht))).2.2.2.1 i)
            (hℓ t (mem_range.mp ht) (δ i)).1
      have hT_le : (T : ℝ) ≤ 2 * √(T * M) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, sq_sqrt (by positivity)]
        nlinarith
      linarith
  · have hcard : Fintype.card ι = 1 := le_antisymm (by omega) Fintype.card_pos
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have hlog : log (Fintype.card ι) = 0 := by simp [hcard]
    rw [hlog, mul_zero, mul_zero, sqrt_zero, mul_zero, modRegret_univ_le_iff]
    intro δ
    rw [add_zero]
    refine (sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_).le
    rw [Subsingleton.elim (δ i) i]

end Cslib.MachineLearning.OnlineLearning.Experts
