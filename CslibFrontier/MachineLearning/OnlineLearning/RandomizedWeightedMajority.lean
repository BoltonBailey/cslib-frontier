/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Hedge
public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Randomized Weighted Majority on `[0, 1]` losses

This module formalizes the `[0, 1]`-loss generalization of *Randomized Weighted Majority* (RWM)
with multiplicative update rule `w_i^{t+1} = w_i^t * (1 - η) ^ (ℓ_i^t)` (`rwmFactor`), from
[BlumMansour2007AGT, §4.3.2, p. 85, and Exercise 4.3, p. 101].

## Summary of results

* **Factor identities** (`rwmFactor_eq_mwFactor_of_binary`, `rwmFactor_eq_hedgeFactor`,
  `rwmFactor_le_mwFactor`): for `η < 1`, `(1 - η) ^ x` coincides with `mwFactor η x = 1 - η * x`
  on `{0, 1}`, equals `hedgeFactor (-log (1 - η)) x` everywhere on `ℝ`, and by convexity of `exp`
  satisfies `(1 - η) ^ x ≤ 1 - η * x` for `0 ≤ η < 1` and `x ∈ [0, 1]`.
* **First-order and `2 √(T ln N)` external regret bounds** (`rwm_regret_le`,
  `rwm_regret_le_sqrt_of_mem_Icc`, `rwm_regret_le_sq_learner` — [BlumMansour2007AGT, §4.3.2,
  p. 85, and Exercise 4.3, p. 101]): for `0 < η ≤ 1 / 2` and `[0, 1]` losses, generalized RWM
  achieves `L_RWM^T ≤ (1 + η) * L_k^T + ln N / η` (extending Theorem 4.5 to `[0, 1]`), the
  learner-side quadratic bound via `hedge_regret_le_of_nonneg`, and—with the capped rate
  `η = min √(ln N / T) (1 / 2)`—the exact `2 √(T ln N)` external regret bound of Theorem 4.6 for
  every horizon `T : ℕ`.
* **Boundary separation from Theorem 4.6's expert-side `Q_k^T` display**
  (`exists_rwm_gt_add_mul_sq_add_log`): unlike Polynomial Weights (`mw_regret_le_sq`), generalized
  RWM does *not* satisfy `L_RWM^T ≤ L_k^T + η * Q_k^T + ln N / η` with `Q_k^T = ∑ t, (ℓ t k) ^ 2`
  on `[0, 1]` losses. Indeed, for every `c : ℝ` there exist a horizon `T` and `[0, 1]`-valued
  losses on `Fin 2` where `prob (rwmFactor (1 / 2))` strictly exceeds
  `L_0^T + c * Q_0^T + ln 2 / (1 / 2)`, constructed from periodic blocks of `2 b` fractional-loss
  steps `(1 / (2 b), 0)` followed by one balancing step `(0, 1)`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.rwmFactor`: the `[0, 1]` RWM update factor
  `(1 - η) ^ x`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.rwmFactor_eq_mwFactor_of_binary`,
  `Cslib.MachineLearning.OnlineLearning.Experts.rwmFactor_eq_hedgeFactor`,
  `Cslib.MachineLearning.OnlineLearning.Experts.rwmFactor_le_mwFactor`: structural identities and
  Bernoulli convexity bound for `rwmFactor`.
* `Cslib.MachineLearning.OnlineLearning.Experts.isOnlineAlgorithm_rwm`: generalized RWM is a
  causal online algorithm.
* `Cslib.MachineLearning.OnlineLearning.Experts.rwm_regret_le`,
  `Cslib.MachineLearning.OnlineLearning.Experts.rwm_regret_le_sqrt_of_mem_Icc`,
  `Cslib.MachineLearning.OnlineLearning.Experts.rwm_regret_le_sq_learner`: `[0, 1]`-loss regret
  bounds for generalized RWM ([BlumMansour2007AGT, §4.3.2, p. 85, and Exercise 4.3, p. 101]).
* `Cslib.MachineLearning.OnlineLearning.Experts.exists_rwm_gt_add_mul_sq_add_log`: boundary
  refutation of the expert-side `Q_k^T` display of Theorem 4.6 for `rwmFactor`.

## References

* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
-/

public section

open Cslib.ForMathlib.Real (neg_sub_sq_le_log_one_sub)

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Real

variable {ι : Type*} [Fintype ι] {ℓ : ℕ → ι → ℝ} {T : ℕ}

/-! ### Update factor `(1 - η) ^ x` and structural identities -/

/-- The `[0, 1]`-loss Randomized Weighted Majority update factor `(1 - η) ^ x`
[BlumMansour2007AGT, §4.3.2, p. 85, and Exercise 4.3, p. 101]. -/
noncomputable def rwmFactor (η x : ℝ) : ℝ := (1 - η) ^ x

@[simp] theorem rwmFactor_apply (η x : ℝ) : rwmFactor η x = (1 - η) ^ x := by rw [rwmFactor]

theorem rwmFactor_pos {η : ℝ} (hη : η < 1) (x : ℝ) : 0 < rwmFactor η x := by
  rw [rwmFactor_apply]
  exact rpow_pos_of_pos (sub_pos.mpr hη) x

/-- On binary `{0, 1}` losses, `rwmFactor` coincides with Polynomial Weights `mwFactor`. -/
theorem rwmFactor_eq_mwFactor_of_binary {η x : ℝ} (hx : x = 0 ∨ x = 1) :
    rwmFactor η x = mwFactor η x := by
  rcases hx with rfl | rfl <;> simp [rwmFactor_apply, mwFactor_apply]

/-- For `η < 1`, `rwmFactor η` equals `hedgeFactor (-log (1 - η))`. -/
theorem rwmFactor_eq_hedgeFactor {η : ℝ} (hη : η < 1) (x : ℝ) :
    rwmFactor η x = hedgeFactor (-log (1 - η)) x := by
  rw [rwmFactor_apply, hedgeFactor_apply, rpow_def_of_pos (sub_pos.mpr hη)]
  ring_nf

/-- Convexity (Bernoulli) bound: `(1 - η) ^ x ≤ 1 - η * x` for `η < 1` and `x ∈ [0, 1]`. -/
theorem rwmFactor_le_mwFactor {η x : ℝ} (hη : η < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rwmFactor η x ≤ mwFactor η x := by
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (log (1 - η)))
    (sub_nonneg.mpr hx.2) hx.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one, exp_log hpos] at hconv
  rw [rwmFactor_apply, mwFactor_apply, rpow_def_of_pos hpos, mul_comm (log (1 - η)) x]
  linarith

/-- For `η < 1`, generalized Randomized Weighted Majority is a causal online algorithm. -/
theorem isOnlineAlgorithm_rwm [Nonempty ι] {η : ℝ} (hη : η < 1) :
    IsOnlineAlgorithm (prob (rwmFactor η) : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :=
  isOnlineAlgorithm_prob fun x _ => rwmFactor_pos hη x

/-! ### `[0, 1]`-loss regret bounds for generalized RWM (Exercise 4.3) -/

/-- **First-order regret of generalized RWM on `[0, 1]` losses** [BlumMansour2007AGT, §4.3.2, p. 85,
and Exercise 4.3, p. 101]: for `0 < η ≤ 1 / 2`, losses in `[0, 1]`, and every expert `i`,
`∑ t, ⟨p t, ℓ t⟩ ≤ (1 + η) * ∑ t, ℓ t i + ln n / η`. -/
theorem rwm_regret_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (rwmFactor η) ℓ t j * ℓ t j ≤
      (1 + η) * ∑ t ∈ range T, ℓ t i + log (Fintype.card ι) / η := by
  have : Nonempty ι := ⟨i⟩
  have hη1 : η < 1 := by linarith
  have hφ : ∀ s < T, ∀ j, 0 < rwmFactor η (ℓ s j) := fun _ _ _ => rwmFactor_pos hη1 _
  have hmaster := sum_log_le_log_card_add hφ i
  have hlow : -((η + η ^ 2) * ∑ t ∈ range T, ℓ t i) ≤
      ∑ t ∈ range T, log (rwmFactor η (ℓ t i)) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.mp ht
    rw [rwmFactor_apply, log_rpow (sub_pos.mpr hη1)]
    have hlog := neg_sub_sq_le_log_one_sub hη'
    nlinarith [(hℓ t ht' i).1]
  have hup := sum_log_prob_mul_le_neg_mul hφ fun t ht => by
    have hφt : ∀ s < t, ∀ j, 0 < rwmFactor η (ℓ s j) := fun s hs => hφ s (lt_trans hs ht)
    calc ∑ j, prob (rwmFactor η) ℓ t j * rwmFactor η (ℓ t j)
        ≤ ∑ j, prob (rwmFactor η) ℓ t j * mwFactor η (ℓ t j) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (rwmFactor_le_mwFactor hη1 (hℓ t ht j)) (prob_nonneg hφt j)
      _ = 1 - η * ∑ j, prob (rwmFactor η) ℓ t j * ℓ t j := by
          simp only [mwFactor_apply, mul_sub, mul_one, sum_sub_distrib, sum_prob hφt, mul_sum,
            mul_left_comm]
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_add, mul_div_cancel₀ _ hη.ne']
  nlinarith

/-- **Tuned `2 √(T ln n)` external regret of generalized RWM on `[0, 1]` losses for every horizon**
[BlumMansour2007AGT, Exercise 4.3, p. 101]: with the capped learning rate
`η = min √(ln n / T) (1 / 2)`, generalized RWM achieves `L_RWM^T ≤ L_i^T + 2 √(T ln n)` for every
`T : ℕ`, matching the external regret bound of Theorem 4.6 for Polynomial Weights. -/
theorem rwm_regret_le_sqrt_of_mem_Icc
    (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j,
        prob (rwmFactor (min √(log (Fintype.card ι) / T) (1 / 2))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + 2 * √(T * log (Fintype.card ι)) :=
  prob_regret_le_sqrt_of_mem_Icc i
    (fun _ _ => rwmFactor_pos zero_lt_one _)
    (fun _ _ => rwmFactor_pos (by norm_num) _)
    (fun hη hη' => rwm_regret_le hη hη' hℓ i)
    hℓ

/-- **Learner-side second-order bound for generalized RWM**: via `rwmFactor_eq_hedgeFactor` and
`hedge_regret_le_of_nonneg`, for `0 < η < 1` and nonnegative losses, generalized RWM satisfies the
Hedge variance bound with effective rate `-log (1 - η)`. -/
theorem rwm_regret_le_sq_learner {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hℓ : ∀ s < T, ∀ i, 0 ≤ ℓ s i) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (rwmFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i +
        (-log (1 - η) / 2) * ∑ t ∈ range T, ∑ j, prob (rwmFactor η) ℓ t j * ℓ t j ^ 2 +
        log (Fintype.card ι) / (-log (1 - η)) := by
  have hrate : 0 < -log (1 - η) := neg_pos.mpr (log_neg (sub_pos.mpr hη1) (by linarith))
  have hfun : rwmFactor η = hedgeFactor (-log (1 - η)) :=
    funext fun x => rwmFactor_eq_hedgeFactor hη1 x
  rw [hfun]
  exact hedge_regret_le_of_nonneg hrate hℓ i

/-! ### Boundary refutation: generalized RWM fails Theorem 4.6's expert-side `Q_k^T` display -/

/-- Periodic `(2 b + 1)`-round `[0, 1]` loss sequence on `Fin 2`: in the first `2 b` rounds of
each block, expert `0` incurs fractional loss `1 / (2 b)` and expert `1` incurs `0`; on the final
round of each block, expert `0` incurs `0` and expert `1` incurs `1`. -/
private noncomputable def rwmSepLoss (b : ℕ) (t : ℕ) (i : Fin 2) : ℝ :=
  if t % (2 * b + 1) < 2 * b then
    if i = 0 then 1 / (2 * (b : ℝ)) else 0
  else
    if i = 0 then 0 else 1

private theorem rwmSepLoss_mem_Icc {b : ℕ} (hb : 0 < b) (t : ℕ) (i : Fin 2) :
    rwmSepLoss b t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold rwmSepLoss
  split_ifs
  · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by cast_linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩

omit [Fintype ι] in
private theorem weight_rwmFactor_eq_rpow_sum {η : ℝ} (hη : η < 1) (ℓ : ℕ → ι → ℝ) (t : ℕ)
    (i : ι) :
    weight (rwmFactor η) ℓ t i = (1 - η) ^ (∑ s ∈ range t, ℓ s i) := by
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  induction t with
  | zero => simp [weight_zero]
  | succ t ih => rw [weight_succ, ih, sum_range_succ, rwmFactor_apply, rpow_add hpos]

private theorem rwmSepLoss_block_lt {b k r : ℕ} (hr : r < 2 * b) (i : Fin 2) :
    rwmSepLoss b (k * (2 * b + 1) + r) i = if i = 0 then 1 / (2 * (b : ℝ)) else 0 := by
  rw [rwmSepLoss, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  simp only [hr, ↓reduceIte]

private theorem rwmSepLoss_block_last (b k : ℕ) (i : Fin 2) :
    rwmSepLoss b (k * (2 * b + 1) + 2 * b) i = if i = 0 then 0 else 1 := by
  rw [rwmSepLoss, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  simp only [lt_self_iff_false, ↓reduceIte]

private theorem rwmSepLoss_block_cum {b : ℕ} (hb : 0 < b) (m : ℕ) (i : Fin 2) :
    ∑ t ∈ range (m * (2 * b + 1)), rwmSepLoss b t i = m := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [Finset.sum_range_mul_blocks]
  have hblock (k : ℕ) : ∑ r : Fin (2 * b + 1), rwmSepLoss b (k * (2 * b + 1) + r.val) i = 1 := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, rwmSepLoss_block_last]
    have hinit : ∑ r : Fin (2 * b), rwmSepLoss b (k * (2 * b + 1) + r.castSucc.val) i =
        if i = 0 then 1 else 0 := by
      rw [sum_congr rfl fun r _ => rwmSepLoss_block_lt r.isLt i,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      split_ifs
      · push_cast; field_simp
      · ring
    rw [hinit]
    split_ifs <;> norm_num
  rw [sum_congr rfl fun k _ => hblock k, sum_const, card_range, nsmul_eq_mul, mul_one]

private theorem rwmSepLoss_block_sq_zero {b : ℕ} (hb : 0 < b) (m : ℕ) :
    ∑ t ∈ range (m * (2 * b + 1)), rwmSepLoss b t 0 ^ 2 = (m : ℝ) / (2 * (b : ℝ)) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [Finset.sum_range_mul_blocks]
  have hblock (k : ℕ) :
      ∑ r : Fin (2 * b + 1), rwmSepLoss b (k * (2 * b + 1) + r.val) 0 ^ 2 =
        1 / (2 * (b : ℝ)) := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, rwmSepLoss_block_last]
    simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hinit : ∑ r : Fin (2 * b), rwmSepLoss b (k * (2 * b + 1) + r.castSucc.val) 0 ^ 2 =
        ∑ _r : Fin (2 * b), (1 / (2 * (b : ℝ))) ^ 2 :=
      sum_congr rfl fun r _ => by
        rw [Fin.val_castSucc, rwmSepLoss_block_lt r.isLt 0]
        simp only [↓reduceIte]
    rw [hinit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [sum_congr rfl fun k _ => hblock k, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem half_rpow_half_ge : (7 / 10 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
  have hsqrt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = √(1 / 2 : ℝ) := (sqrt_eq_rpow (1 / 2 : ℝ)).symm
  rw [hsqrt]
  refine le_sqrt_of_sq_le ?_
  norm_num

private theorem div_add_one_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (x + 1) ≤ y / (y + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Closed form for expert `0`'s RWM probability at in-block offset `r ≤ 2 * b`. -/
private theorem rwmSepProb0_eq {b : ℕ} (hb : 0 < b) (k : ℕ) {r : ℕ} (hr : r ≤ 2 * b) :
    prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + r) 0 =
      (1 / 2 : ℝ) ^ ((r : ℝ) / (2 * (b : ℝ))) /
        ((1 / 2 : ℝ) ^ ((r : ℝ) / (2 * (b : ℝ))) + 1) := by
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h0 : ∑ t ∈ range (k * (2 * b + 1) + r), rwmSepLoss b t 0 =
      (k : ℝ) + (r : ℝ) / (2 * (b : ℝ)) := by
    have hrem : ∑ s ∈ range r, rwmSepLoss b (k * (2 * b + 1) + s) 0 =
        ∑ _s ∈ range r, (1 : ℝ) / (2 * (b : ℝ)) :=
      sum_congr rfl fun s hs => by
        rw [rwmSepLoss_block_lt (lt_of_lt_of_le (mem_range.mp hs) hr) 0]
        simp only [↓reduceIte]
    rw [sum_range_add, rwmSepLoss_block_cum hb k 0, hrem, sum_const, card_range, nsmul_eq_mul]
    ring
  have h1 : ∑ t ∈ range (k * (2 * b + 1) + r), rwmSepLoss b t 1 = (k : ℝ) := by
    rw [sum_range_add, rwmSepLoss_block_cum hb k 1,
      sum_eq_zero fun s hs => by
        rw [rwmSepLoss_block_lt (lt_of_lt_of_le (mem_range.mp hs) hr) 1]; simp,
      add_zero]
  rw [prob, potential, Fin.sum_univ_two,
    weight_rwmFactor_eq_rpow_sum (by norm_num), weight_rwmFactor_eq_rpow_sum (by norm_num),
    h0, h1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, rpow_add hhalf_pos]
  have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k : ℝ) := rpow_pos_of_pos hhalf_pos _
  field_simp [hk_pos.ne']

/-- Lower bound on expert `0`'s RWM probability from a lower bound `c ≤ (1/2) ^ (r / (2 b))`. -/
private theorem rwmSepProb0_ge_of_rpow {b : ℕ} (hb : 0 < b) (k : ℕ) {r : ℕ} (hr : r ≤ 2 * b)
    {c q : ℝ} (hc0 : 0 ≤ c) (hcq : c / (c + 1) = q)
    (hpow : c ≤ (1 / 2 : ℝ) ^ ((r : ℝ) / (2 * (b : ℝ)))) :
    q ≤ prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + r) 0 := by
  rw [rwmSepProb0_eq hb k hr, ← hcq]
  exact div_add_one_mono hc0 hpow

/-- On the balancing round `r = 2 * b`, expert `1` has RWM probability `2 / 3`. -/
private theorem rwmSepProb1_last {b : ℕ} (hb : 0 < b) (k : ℕ) :
    prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + 2 * b) 1 = 2 / 3 := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hsum := sum_prob (φ := rwmFactor (1 / 2)) (ℓ := rwmSepLoss b)
    (t := k * (2 * b + 1) + 2 * b) (fun _ _ _ => rwmFactor_pos (by norm_num) _)
  have hp0 := rwmSepProb0_eq hb k le_rfl
  rw [show ((2 * b : ℕ) : ℝ) / (2 * (b : ℝ)) = 1 by push_cast; field_simp, rpow_one] at hp0
  rw [Fin.sum_univ_two] at hsum
  linarith

private theorem rwm_sep_block_loss_ge {b : ℕ} (hb : 0 < b) (k : ℕ) :
    (53 / 51 : ℝ) ≤
      ∑ r : Fin (2 * b + 1), ∑ j : Fin 2,
        prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + r.val) j *
          rwmSepLoss b (k * (2 * b + 1) + r.val) j := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  rw [Fin.sum_univ_castSucc, Fin.val_last]
  have hlast_term :
      ∑ j : Fin 2, prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + 2 * b) j *
          rwmSepLoss b (k * (2 * b + 1) + 2 * b) j = 2 / 3 := by
    rw [Fin.sum_univ_two, rwmSepLoss_block_last, rwmSepLoss_block_last]
    simp only [↓reduceIte, mul_zero, zero_add, show ¬ (1 : Fin 2) = 0 by decide, mul_one,
      rwmSepProb1_last hb k]
  have hinit_eq :
      ∑ r : Fin (2 * b), ∑ j : Fin 2,
          prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + r.castSucc.val) j *
            rwmSepLoss b (k * (2 * b + 1) + r.castSucc.val) j =
        ((∑ r ∈ range b, prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + r) 0) +
          ∑ r ∈ range b, prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + (b + r)) 0) *
          (1 / (2 * (b : ℝ))) := by
    rw [← sum_range_add, ← two_mul, ← Fin.sum_univ_eq_sum_range, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [Fin.val_castSucc, Fin.sum_univ_two, rwmSepLoss_block_lt r.isLt 0,
      rwmSepLoss_block_lt r.isLt 1]
    simp
  have hfirst_half : (b : ℝ) * (7 / 17) ≤
      ∑ r ∈ range b, prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + r) 0 := by
    refine (by rw [sum_const, card_range, nsmul_eq_mul] :
      (b : ℝ) * (7 / 17) = ∑ _r ∈ range b, (7 / 17 : ℝ)).trans_le (sum_le_sum fun r hr => ?_)
    have hr' := mem_range.mp hr
    refine rwmSepProb0_ge_of_rpow hb k (by omega) (c := 7 / 10) (by norm_num) (by norm_num)
      (half_rpow_half_ge.trans (rpow_le_rpow_of_exponent_ge hhalf_pos (by norm_num) ?_))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_linarith
  have hsecond_half : (b : ℝ) * (1 / 3) ≤
      ∑ r ∈ range b, prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + (b + r)) 0 := by
    refine (by rw [sum_const, card_range, nsmul_eq_mul] :
      (b : ℝ) * (1 / 3) = ∑ _r ∈ range b, (1 / 3 : ℝ)).trans_le (sum_le_sum fun r hr => ?_)
    have hr' := mem_range.mp hr
    refine rwmSepProb0_ge_of_rpow hb k (by omega) (c := 1 / 2) (by norm_num) (by norm_num) ?_
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hhalf_pos (by norm_num)
      ((div_le_one (by positivity)).mpr (by cast_linarith : ((b + r : ℕ) : ℝ) ≤ 2 * (b : ℝ)))
  have hinit_ge : (19 / 51 : ℝ) ≤
      ((∑ r ∈ range b, prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + r) 0) +
        ∑ r ∈ range b, prob (rwmFactor (1 / 2)) (rwmSepLoss b) (k * (2 * b + 1) + (b + r)) 0) *
        (1 / (2 * (b : ℝ))) :=
    calc (19 / 51 : ℝ) = ((b : ℝ) * (7 / 17) + (b : ℝ) * (1 / 3)) * (1 / (2 * (b : ℝ))) := by
          field_simp [hb_pos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add hfirst_half hsecond_half) (by positivity)
  rw [hlast_term, hinit_eq]
  linarith

/-- **Boundary refutation for Exercise 4.3**: generalized RWM (`rwmFactor (1 / 2)`) does *not*
satisfy the expert-side quadratic bound `L_RWM^T ≤ L_k^T + η * Q_k^T + ln N / η` of Theorem 4.6
on `[0, 1]` losses—in fact, for *every* real `c` (in particular `c = 1 / 2`), there exist a
horizon `T` and `[0, 1]`-valued losses on `Fin 2` whose RWM loss strictly exceeds
`L_0^T + c * Q_0^T + ln 2 / (1 / 2)`. -/
theorem exists_rwm_gt_add_mul_sq_add_log (c : ℝ) :
    ∃ (T : ℕ) (ℓ : ℕ → Fin 2 → ℝ),
      (∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ t ∈ range T, ℓ t 0 + c * ∑ t ∈ range T, ℓ t 0 ^ 2 +
          log (Fintype.card (Fin 2)) / (1 / 2) <
        ∑ t ∈ range T, ∑ j, prob (rwmFactor (1 / 2)) ℓ t j * ℓ t j := by
  obtain ⟨b, hb_gt⟩ := exists_nat_gt (max (51 * c) 0)
  have hb_pos : 0 < b := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hb_gt)
  have hb_c : 51 * c < (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hb_gt
  set m : ℕ := 100
  set T : ℕ := m * (2 * b + 1)
  refine ⟨T, rwmSepLoss b, fun t _ i => rwmSepLoss_mem_Icc hb_pos t i, ?_⟩
  have hloss_ge : (m : ℝ) * (53 / 51) ≤
      ∑ t ∈ range T, ∑ j, prob (rwmFactor (1 / 2)) (rwmSepLoss b) t j * rwmSepLoss b t j := by
    rw [Finset.sum_range_mul_blocks]
    calc (m : ℝ) * (53 / 51) = ∑ _k ∈ range m, (53 / 51 : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun k _ => rwm_sep_block_loss_ge hb_pos k
  have hL0 := rwmSepLoss_block_cum hb_pos m 0
  have hQ0 := rwmSepLoss_block_sq_zero hb_pos m
  have hcQ : c * ((m : ℝ) / (2 * (b : ℝ))) < (m : ℝ) / 102 := by
    have h2b : (0 : ℝ) < 2 * (b : ℝ) := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ h2b (by norm_num : (0 : ℝ) < 102)]
    have hm_pos : (0 : ℝ) < m := by norm_num [m]
    nlinarith
  have hlog2 : log (Fintype.card (Fin 2)) / (1 / 2) < 2 := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    linarith [log_two_lt_d9]
  rw [hL0, hQ0]
  have hm100 : (m : ℝ) = 100 := by norm_num [m]
  linarith

end Cslib.MachineLearning.OnlineLearning.Experts
