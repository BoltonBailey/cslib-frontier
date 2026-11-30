/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeUpdate
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# The multiplicative weights algorithm

The *multiplicative weights* (MW) algorithm with learning rate `η` multiplies the weight of an
expert with loss `x` by `1 - η x` (`mwFactor`) [AroraHazanKale2012, §2, Figure 1]; this is the
*prod* algorithm of Cesa-Bianchi, Mansour and Stoltz [CesaBianchiMansourStoltz2007] and the
*Polynomial Weights* (PW) algorithm of Blum and Mansour [BlumMansour2007AGT, §4.3.3] (which
coincides with *Randomized Weighted Majority* on `{0, 1}` losses [BlumMansour2007AGT, §4.3.2]).
For losses in `[-1, 1]` and `0 < η ≤ 1 / 2`, its total expected loss exceeds the total loss of
every expert `i` by at most `η ∑ t, |ℓ t i| + ln n / η` (`mw_regret_le`,
[AroraHazanKale2012, Theorem 2.1]). Averaging over a distribution on the experts gives the same
bound against mixed strategies (`mw_regret_le_stdSimplex`, [AroraHazanKale2012, Corollary 2.2]),
with `η = √(ln n / T)` and `T ≥ 4 ln n` the regret is at most `2 √(T ln n)` (`mw_regret_le_sqrt`),
and on `[0, 1]` losses the capped rate `η = min √(ln n / T) (1 / 2)` achieves `2 √(T ln n)` for
every horizon `T` (`mw_regret_le_sqrt_of_mem_Icc`, [BlumMansour2007AGT, Theorems 4.5 and 4.6]).

The proof combines the potential inequality `sum_log_le_log_card_add` with two estimates. The
expected update factor is `1 - η` times the expected loss, and `log (1 - x) ≤ -x`. For the factor of
expert `i`, `log (1 - y) ≥ -y - y ^ 2` for `y ≤ 1 / 2` (`Real.neg_sub_sq_le_log_one_sub`); this
gives the second-order bound `η ∑ t, ℓ t i ^ 2` in place of `η ∑ t, |ℓ t i|` under the one-sided
hypothesis `η ℓ ≤ 1 / 2` alone (`mw_regret_le_sq`). [AroraHazanKale2012, proof of Theorem 2.1] uses
the two convexity bounds `(1 - η) ^ x ≤ 1 - η x` on `[0, 1]` and `(1 + η) ^ (-x) ≤ 1 - η x` on
`[-1, 0]` instead, followed by the same logarithm estimates at `x = ±1`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.mwFactor`: the update factor `1 - η x`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.mw_regret_le_sq`: the second-order regret bound.
* `Cslib.MachineLearning.OnlineLearning.Experts.mw_regret_le`: [AroraHazanKale2012, Theorem 2.1].
* `Cslib.MachineLearning.OnlineLearning.Experts.mw_regret_le_stdSimplex`:
  [AroraHazanKale2012, Corollary 2.2].
* `Cslib.MachineLearning.OnlineLearning.Experts.mw_regret_le_sqrt`: regret `2 √(T ln n)` with the
  tuned learning rate for `T ≥ 4 ln n`.
* `Cslib.MachineLearning.OnlineLearning.Experts.prob_regret_le_sqrt_of_mem_Icc`,
  `Cslib.MachineLearning.OnlineLearning.Experts.mw_regret_le_sqrt_of_mem_Icc`: generic
  capped-rate `2 √(T ln n)` wrapper on `[0, 1]` losses and its Polynomial Weights instantiation
  with `η = min √(ln n / T) (1 / 2)` [BlumMansour2007AGT, Theorems 4.5 and 4.6].
* `Cslib.MachineLearning.OnlineLearning.Experts.mw_regret_le_sq_tuned`,
  `Cslib.MachineLearning.OnlineLearning.Experts.mw_regret_le_sqrt_loss_add_log`: second-order
  and first-order tuned regret `2 √(Q ln n) + 2 ln n` for any upper bound `Q` on `∑ t, (ℓ t i)^2`
  or `∑ t, ℓ t i` [BlumMansour2007AGT, §4.3.2 note, p. 85].
* `Cslib.MachineLearning.OnlineLearning.Experts.mw_gain_regret_le_sq`,
  `Cslib.MachineLearning.OnlineLearning.Experts.mw_gain_regret_le_sqrt_add_log`: payoff-maximizing
  Polynomial Weights (`1 + η g = mwFactor (-η) g`) on `[-1, 1]` payoffs achieving
  `2 √(Q ln n) + 2 ln n` regret [BlumMansour2007AGT, Exercise 4.4, p. 101].

## References

* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012]
* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
* [N. Cesa-Bianchi, Y. Mansour, G. Stoltz, *Improved second-order bounds for prediction with expert
  advice*][CesaBianchiMansourStoltz2007]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Real

variable {ι : Type*} [Fintype ι] {ℓ : ℕ → ι → ℝ} {t T : ℕ}

/-- The update factor `1 - η x` of the multiplicative weights algorithm with learning rate `η`
[AroraHazanKale2012, (2.1)]. -/
def mwFactor (η x : ℝ) : ℝ := 1 - η * x

@[simp] theorem mwFactor_apply (η x : ℝ) : mwFactor η x = 1 - η * x := by rw [mwFactor]

/-- The expected MW update factor is `1 - η` times the expected loss. -/
theorem sum_prob_mul_mwFactor [Nonempty ι] {η : ℝ} (hφ : ∀ s < t, ∀ i, 0 < mwFactor η (ℓ s i)) :
    ∑ i, prob (mwFactor η) ℓ t i * mwFactor η (ℓ t i) =
      1 - η * ∑ i, prob (mwFactor η) ℓ t i * ℓ t i := by
  simp only [mwFactor_apply, mul_sub, mul_one, sum_sub_distrib, sum_prob hφ, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- **Second-order regret of multiplicative weights**: if `0 < η` and `η ℓ ≤ 1 / 2` for all
losses, then for every expert `i` the total expected loss is at most
`∑ t, ℓ t i + η ∑ t, ℓ t i ^ 2 + ln n / η`. Compare [CesaBianchiMansourStoltz2007] and
[AroraHazanKale2012, Theorem 2.1]. -/
theorem mw_regret_le_sq {η : ℝ} (hη : 0 < η) (hℓ : ∀ s < T, ∀ i, η * ℓ s i ≤ 1 / 2) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, ℓ t i ^ 2 + log (Fintype.card ι) / η := by
  have : Nonempty ι := ⟨i⟩
  have hφ (s : ℕ) (hs : s < T) (j : ι) : 0 < mwFactor η (ℓ s j) := by
    rw [mwFactor_apply]; linarith [hℓ s hs j]
  have hmaster := sum_log_le_log_card_add hφ i
  have hlow : -(η * ∑ t ∈ range T, ℓ t i) - η ^ 2 * ∑ t ∈ range T, ℓ t i ^ 2 ≤
      ∑ t ∈ range T, log (mwFactor η (ℓ t i)) := by
    calc -(η * ∑ t ∈ range T, ℓ t i) - η ^ 2 * ∑ t ∈ range T, ℓ t i ^ 2
        = ∑ t ∈ range T, (-(η * ℓ t i) - (η * ℓ t i) ^ 2) := by
          simp only [sum_sub_distrib, sum_neg_distrib, mul_sum, mul_pow]
      _ ≤ ∑ t ∈ range T, log (mwFactor η (ℓ t i)) := sum_le_sum fun t ht => by
          rw [mwFactor_apply]
          exact neg_sub_sq_le_log_one_sub (hℓ t (mem_range.mp ht) i)
  have hup : ∑ t ∈ range T, log (∑ j, prob (mwFactor η) ℓ t j * mwFactor η (ℓ t j)) ≤
      -(η * ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun t ht => ?_
    have hpos := sum_prob_mul_pos (φ := mwFactor η) (ℓ := ℓ) (t := t)
      fun s hs => hφ s ((Nat.lt_succ_iff.mp hs).trans_lt (mem_range.mp ht))
    rw [sum_prob_mul_mwFactor fun s hs => hφ s (lt_trans hs (mem_range.mp ht))] at hpos ⊢
    linarith [log_le_sub_one_of_pos hpos]
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
  nlinarith

/-- **Regret of multiplicative weights** [AroraHazanKale2012, Theorem 2.1]: for losses in
`[-1, 1]` and `0 < η ≤ 1 / 2`, for every expert `i`,
`∑ t, ⟨p t, ℓ t⟩ ≤ ∑ t, ℓ t i + η ∑ t, |ℓ t i| + ln n / η`. -/
theorem mw_regret_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (hℓ : ∀ s < T, ∀ i, |ℓ s i| ≤ 1)
    (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, |ℓ t i| + log (Fintype.card ι) / η := by
  refine (mw_regret_le_sq hη (fun s hs j => by nlinarith [(abs_le.mp (hℓ s hs j)).2]) i).trans ?_
  gcongr with t ht
  rw [← sq_abs]
  nlinarith [hℓ t (mem_range.mp ht) i, abs_nonneg (ℓ t i)]

/-- **Regret against mixed strategies** [AroraHazanKale2012, Corollary 2.2]: for losses in
`[-1, 1]`, `0 < η ≤ 1 / 2` and every distribution `q` on the experts,
`∑ t, ⟨p t, ℓ t⟩ ≤ ∑ t, ⟨q, ℓ t + η |ℓ t|⟩ + ln n / η`. -/
theorem mw_regret_le_stdSimplex {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hℓ : ∀ s < T, ∀ i, |ℓ s i| ≤ 1) (q : Convexity.StdSimplex ℝ ι) :
    ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ∑ j, q.weights j * (ℓ t j + η * |ℓ t j|) + log (Fintype.card ι) / η := by
  have hq := q.total_of_fintype
  calc ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j
      = ∑ i, q.weights i * ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j := by
        rw [← sum_mul, hq, one_mul]
    _ ≤ ∑ i, q.weights i * (∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, |ℓ t i| +
          log (Fintype.card ι) / η) :=
        sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (mw_regret_le hη hη' hℓ i) (q.weights_nonneg i)
    _ = _ := by
        simp only [mul_add, mul_sum, sum_add_distrib, ← sum_mul, hq, one_mul]
        rw [sum_comm (s := univ), sum_comm (s := univ)]

/-- **Tuned regret of multiplicative weights**: for `n ≥ 2` experts, losses in `[-1, 1]` and
`T ≥ 4 ln n` rounds, MW with learning rate `η = √(ln n / T)` has regret at most `2 √(T ln n)`
against every expert. The condition `T ≥ 4 ln n` is `η ≤ 1 / 2`. -/
theorem mw_regret_le_sqrt (hn : 2 ≤ Fintype.card ι) (hT : 4 * log (Fintype.card ι) ≤ T)
    (hℓ : ∀ s < T, ∀ i, |ℓ s i| ≤ 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (mwFactor √(log (Fintype.card ι) / T)) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + 2 * √(T * log (Fintype.card ι)) := by
  set L := log (Fintype.card ι)
  have hL : 0 < L := log_pos (by exact_mod_cast hn)
  have hT0 : (0 : ℝ) < T := by linarith
  have hη : 0 < √(L / T) := sqrt_pos.mpr (div_pos hL hT0)
  have hdiv : L / T ≤ (1 / 2) ^ 2 := by rw [div_le_iff₀ hT0]; linarith
  have hη' : √(L / T) ≤ 1 / 2 := sqrt_le_iff.mpr ⟨by norm_num, hdiv⟩
  refine (mw_regret_le hη hη' hℓ i).trans ?_
  have habs : ∑ t ∈ range T, |ℓ t i| ≤ T := by
    calc ∑ t ∈ range T, |ℓ t i| ≤ ∑ _t ∈ range T, (1 : ℝ) :=
          sum_le_sum fun t ht => hℓ t (mem_range.mp ht) i
      _ = T := by simp
  rw [← sqrt_div_mul_add_div_sqrt_div hL hT0]
  nlinarith [mul_le_mul_of_nonneg_left habs hη.le]

/-- On a single-expert space (`Fintype.card ι = 1`), any multiplicative update with positive
factors incurs the expert's exact cumulative loss. -/
private theorem sum_prob_mul_eq_of_card_le_one {φ : ℝ → ℝ}
    (hcard : Fintype.card ι ≤ 1) (hφ : ∀ s < T, ∀ j, 0 < φ (ℓ s j)) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob φ ℓ t j * ℓ t j = ∑ t ∈ range T, ℓ t i := by
  have : Nonempty ι := ⟨i⟩
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  refine sum_congr rfl fun t ht => ?_
  have h1 := sum_prob (ℓ := ℓ) (t := t) fun s hs => hφ s (lt_trans hs (mem_range.mp ht))
  rw [Fintype.sum_subsingleton _ i] at h1 ⊢
  rw [h1, one_mul]

/-- Generic capped-rate `2 √(T ln n)` external regret wrapper on `[0, 1]` losses for any
multiplicative update family `φ η` satisfying `(1 + η) L_i^T + ln n / η` for `0 < η ≤ 1 / 2`. -/
theorem prob_regret_le_sqrt_of_mem_Icc {φ : ℝ → ℝ → ℝ} (i : ι)
    (hpos0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < φ 0 x)
    (hpos_half : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < φ (1 / 2) x)
    (hreg : ∀ {η : ℝ}, 0 < η → η ≤ 1 / 2 →
      ∑ t ∈ range T, ∑ j, prob (φ η) ℓ t j * ℓ t j ≤
        (1 + η) * ∑ t ∈ range T, ℓ t i + log (Fintype.card ι) / η)
    (hℓ : ∀ s < T, ∀ j, ℓ s j ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t ∈ range T, ∑ j,
        prob (φ (min √(log (Fintype.card ι) / T) (1 / 2))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + 2 * √(T * log (Fintype.card ι)) := by
  have : Nonempty ι := ⟨i⟩
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  by_cases hn : 2 ≤ Fintype.card ι
  · set L := log (Fintype.card ι)
    have hL : 0 < L := log_pos (by exact_mod_cast hn)
    have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
    by_cases h4 : 4 * L ≤ T
    · have hdiv : L / T ≤ (1 / 2) ^ 2 := by rw [div_le_iff₀ hT0]; linarith
      have hη_le : √(L / T) ≤ 1 / 2 := sqrt_le_iff.mpr ⟨by norm_num, hdiv⟩
      have hη_pos : 0 < √(L / T) := sqrt_pos.mpr (div_pos hL hT0)
      rw [min_eq_left hη_le]
      refine (hreg hη_pos hη_le).trans ?_
      have hsum_le : ∑ t ∈ range T, ℓ t i ≤ T :=
        (sum_le_sum fun t ht => (hℓ t (mem_range.mp ht) i).2).trans_eq (by simp)
      rw [← sqrt_div_mul_add_div_sqrt_div hL hT0]
      nlinarith [mul_le_mul_of_nonneg_left hsum_le hη_pos.le]
    · rw [min_eq_right (le_sqrt_of_sq_le (by rw [le_div_iff₀ hT0]; linarith))]
      have hφ : ∀ s < T, ∀ j, 0 < φ (1 / 2) (ℓ s j) := fun s hs j => hpos_half _ (hℓ s hs j)
      have hloss : ∑ t ∈ range T, ∑ j, prob (φ (1 / 2)) ℓ t j * ℓ t j ≤ T := by
        refine (sum_le_card_nsmul _ _ 1 fun t ht => ?_).trans_eq (by simp)
        calc ∑ j, prob (φ (1 / 2)) ℓ t j * ℓ t j
            ≤ ∑ j, prob (φ (1 / 2)) ℓ t j * 1 := sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hℓ t (mem_range.mp ht) j).2
                (prob_nonneg (fun s hs => hφ s (lt_trans hs (mem_range.mp ht))) j)
          _ = 1 := by
              simp only [mul_one]
              exact sum_prob fun s hs => hφ s (lt_trans hs (mem_range.mp ht))
      have hi_nn : 0 ≤ ∑ t ∈ range T, ℓ t i := sum_nonneg fun t ht => (hℓ t (mem_range.mp ht) i).1
      have hT_le : (T : ℝ) ≤ 2 * √(T * L) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, sq_sqrt (by positivity)]; nlinarith
      linarith
  · have hcard : Fintype.card ι = 1 := le_antisymm (by omega) Fintype.card_pos
    have hlog : log (Fintype.card ι) = 0 := by simp [hcard]
    rw [hlog, zero_div, sqrt_zero, min_eq_left (by norm_num), mul_zero, sqrt_zero, mul_zero,
      add_zero]
    exact (sum_prob_mul_eq_of_card_le_one hcard.le (fun s hs j => hpos0 _ (hℓ s hs j)) i).le

/-- **Tuned regret of multiplicative weights on `[0, 1]` losses for every horizon**
[BlumMansour2007AGT, Theorems 4.5 and 4.6, pp. 85–87]: for losses in `[0, 1]` and every horizon
`T : ℕ`, MW with the capped learning rate `η = min √(ln n / T) (1 / 2)` has regret at most
`2 √(T ln n)` against every expert `i`. On `{0, 1}` losses `mwFactor` coincides with Randomized
Weighted Majority (`(1 - η) ^ ℓ = 1 - η ℓ`), so together with `mw_regret_le` (for binary losses)
and `mw_regret_le_sq` (for `[0, 1]` losses) this covers the tuned bounds of Theorems 4.5 and 4.6
without the horizon floor `T ≥ 4 ln n` of `mw_regret_le_sqrt`. -/
theorem mw_regret_le_sqrt_of_mem_Icc
    (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j,
        prob (mwFactor (min √(log (Fintype.card ι) / T) (1 / 2))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + 2 * √(T * log (Fintype.card ι)) :=
  prob_regret_le_sqrt_of_mem_Icc i
    (fun _ _ => by simp [mwFactor_apply])
    (fun _ hx => by rw [mwFactor_apply]; linarith [hx.2])
    (fun hη hη' => by
      have h := mw_regret_le hη hη'
        (fun s hs j => abs_le.mpr ⟨by linarith [(hℓ s hs j).1], (hℓ s hs j).2⟩) i
      have habs : ∑ t ∈ range T, |ℓ t i| = ∑ t ∈ range T, ℓ t i :=
        sum_congr rfl fun t ht => abs_of_nonneg (hℓ t (mem_range.mp ht) i).1
      rw [habs] at h
      linarith)
    hℓ

/-- **Second-order tuned regret of multiplicative weights** (`O(√(Q ln n) + ln n)`):
for losses in `[-1, 1]` and any upper bound `Q ≥ 0` on `∑ t < T, (ℓ t i) ^ 2`, choosing the
capped learning rate `η = if 4 * ln n < Q then √(ln n / Q) else 1 / 2` (which depends only on `n`
and `Q`, not on `i` or `T`) gives
`∑ t, ⟨p t, ℓ t⟩ ≤ ∑ t, ℓ t i + 2 √(Q ln n) + 2 ln n` for every `n ≥ 1` and every `Q ≥ 0`. -/
theorem mw_regret_le_sq_tuned {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hℓ : ∀ s < T, ∀ i, |ℓ s i| ≤ 1) (i : ι) (hQ : ∑ t ∈ range T, ℓ t i ^ 2 ≤ Q) :
    let η := if 4 * log (Fintype.card ι) < Q then √(log (Fintype.card ι) / Q) else 1 / 2
    ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + 2 * √(Q * log (Fintype.card ι)) + 2 * log (Fintype.card ι) := by
  intro η
  have : Nonempty ι := ⟨i⟩
  by_cases hn : 2 ≤ Fintype.card ι
  · set L := log (Fintype.card ι)
    have hL : 0 < L := log_pos (by exact_mod_cast hn)
    by_cases h4 : 4 * L < Q
    · have hη_eq : η = √(L / Q) := by simp only [η, L, h4, ↓reduceIte]
      have hQpos : 0 < Q := by linarith
      have hη_pos : 0 < √(L / Q) := sqrt_pos.mpr (div_pos hL hQpos)
      have hη_le : √(L / Q) ≤ 1 / 2 :=
        sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hQpos).mpr (by linarith)⟩
      have hbd := mw_regret_le_sq (ℓ := ℓ) (T := T) hη_pos
        (fun s hs j => by nlinarith [(abs_le.mp (hℓ s hs j)).2]) i
      rw [hη_eq]
      have hbal := sqrt_div_mul_add_div_sqrt_div hL hQpos
      nlinarith [mul_le_mul_of_nonneg_left hQ hη_pos.le]
    · have hη_eq : η = 1 / 2 := by simp only [η, L, h4, ↓reduceIte]
      have hQle : Q ≤ 4 * L := not_lt.mp h4
      have hbd := mw_regret_le_sq (ℓ := ℓ) (T := T) (η := 1 / 2) (by norm_num)
        (fun s hs j => by nlinarith [(abs_le.mp (hℓ s hs j)).2]) i
      have hQsqrt : Q ≤ 2 * √(Q * L) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, sq_sqrt (mul_nonneg hQ0 hL.le)]
        nlinarith
      rw [hη_eq]
      linarith
  · have hcard : Fintype.card ι = 1 := le_antisymm (by omega) Fintype.card_pos
    have hlog : log (Fintype.card ι) = 0 := by simp [hcard]
    have hφ : ∀ s < T, ∀ j, 0 < mwFactor η (ℓ s j) := fun s hs j => by
      rw [mwFactor_apply]
      have hj : ℓ s j ≤ 1 := (abs_le.mp (hℓ s hs j)).2
      dsimp only [η]
      split_ifs
      · simp [hlog]
      · linarith
    rw [hlog, mul_zero, sqrt_zero, mul_zero, add_zero, add_zero]
    exact (sum_prob_mul_eq_of_card_le_one hcard.le hφ i).le

/-- **First-order (`L_min`-tuned) regret bound on `[0, 1]` losses**
[BlumMansour2007AGT, §4.3.2 note after Theorem 4.5, p. 85]: for losses in `[0, 1]` and any upper
bound `L ≥ 0` on `∑ t < T, ℓ t i` (in particular `L = minCumLoss ℓ T`), tuning
`η = if 4 * ln n < L then √(ln n / L) else 1 / 2` achieves
`∑ t, ⟨p t, ℓ t⟩ ≤ ∑ t, ℓ t i + 2 √(L ln n) + 2 ln n`.
The additive `2 ln n` term is necessary when `L < 4 ln n` (for instance `L = 0`), correcting the
omitted `+ 2 ln N` in the parenthetical remark on p. 85. -/
theorem mw_regret_le_sqrt_loss_add_log {L : ℝ} (hL0 : 0 ≤ L)
    (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) (i : ι) (hL : ∑ t ∈ range T, ℓ t i ≤ L) :
    let η := if 4 * log (Fintype.card ι) < L then √(log (Fintype.card ι) / L) else 1 / 2
    ∑ t ∈ range T, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + 2 * √(L * log (Fintype.card ι)) + 2 * log (Fintype.card ι) := by
  have hsq : ∑ t ∈ range T, ℓ t i ^ 2 ≤ L := by
    calc ∑ t ∈ range T, ℓ t i ^ 2 ≤ ∑ t ∈ range T, ℓ t i :=
          sum_le_sum fun t ht => by
            have h := hℓ t (mem_range.mp ht) i
            nlinarith [h.1, h.2]
      _ ≤ L := hL
  exact mw_regret_le_sq_tuned hL0
    (fun s hs j => abs_le.mpr ⟨by linarith [(hℓ s hs j).1], (hℓ s hs j).2⟩) i hsq

/-! ### Payoff-maximizing Polynomial Weights on `[-1, 1]` payoffs (NRTV Exercise 4.4) -/

private theorem prob_mwFactor_neg (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    prob (mwFactor (-η)) g t = prob (mwFactor η) (fun s j => -g s j) t := by
  funext j
  have hw : ∀ k, weight (mwFactor (-η)) g t k = weight (mwFactor η) (fun s j => -g s j) t k :=
    fun k => prod_congr rfl fun s _ => by simp only [mwFactor_apply]; ring
  simp only [prob, potential, hw]

/-- **Second-order external regret for payoff-maximizing Polynomial Weights**
[BlumMansour2007AGT, Exercise 4.4, p. 101]: when payoffs `g t i` lie in `[-1, 1]` and the learner
multiplies weights by `1 + η * g t i = mwFactor (-η) (g t i)` with `0 < η ≤ 1 / 2`, for every
expert `i` the shortfall below expert `i`'s total payoff is at most
`η * ∑ t < T, (g t i) ^ 2 + ln n / η`. -/
theorem mw_gain_regret_le_sq {g : ℕ → ι → ℝ} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hg : ∀ s < T, ∀ i, |g s i| ≤ 1) (i : ι) :
    (∑ t ∈ range T, g t i) - ∑ t ∈ range T, ∑ j, prob (mwFactor (-η)) g t j * g t j ≤
      η * ∑ t ∈ range T, g t i ^ 2 + log (Fintype.card ι) / η := by
  have hloss := mw_regret_le_sq (ℓ := fun s j => -g s j) (T := T) hη
    (fun s hs j => by nlinarith [(abs_le.mp (hg s hs j)).1]) i
  simp only [mul_neg, sum_neg_distrib, neg_sq, ← prob_mwFactor_neg η g] at hloss
  linarith

/-- **Tuned `O(√(Q_max ln n) + ln n)` regret for payoff-maximizing Polynomial Weights**
[BlumMansour2007AGT, Exercise 4.4, p. 101]: for payoffs `g t i ∈ [-1, 1]` and any upper bound
`Q ≥ 0` with `∑ t < T, (g t i) ^ 2 ≤ Q` (e.g. `Q = Q_max^T ≥ Q_k^T` for all `k`), running
Polynomial Weights with weight factor `1 + η * g = mwFactor (-η) g` and capped rate
`η = if 4 * ln n < Q then √(ln n / Q) else 1 / 2` guarantees
`∑ t < T, g t i - ∑ t < T, ⟨p t, g t⟩ ≤ 2 √(Q ln n) + 2 ln n`. -/
theorem mw_gain_regret_le_sqrt_add_log {g : ℕ → ι → ℝ} {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hg : ∀ s < T, ∀ i, |g s i| ≤ 1) (i : ι) (hQ : ∑ t ∈ range T, g t i ^ 2 ≤ Q) :
    let η := if 4 * log (Fintype.card ι) < Q then √(log (Fintype.card ι) / Q) else 1 / 2
    (∑ t ∈ range T, g t i) - ∑ t ∈ range T, ∑ j, prob (mwFactor (-η)) g t j * g t j ≤
      2 * √(Q * log (Fintype.card ι)) + 2 * log (Fintype.card ι) := by
  intro η
  have hloss : ∑ t ∈ range T, ∑ j, prob (mwFactor η) (fun s k => -g s k) t j * (-g t j) ≤
      ∑ t ∈ range T, (-g t i) + 2 * √(Q * log (Fintype.card ι)) + 2 * log (Fintype.card ι) :=
    mw_regret_le_sq_tuned (ℓ := fun s j => -g s j) (T := T) hQ0
      (fun s hs j => by simpa only [abs_neg] using hg s hs j) i
      (by simpa only [neg_sq] using hQ)
  simp only [mul_neg, sum_neg_distrib, ← prob_mwFactor_neg η g] at hloss
  linarith

end Cslib.MachineLearning.OnlineLearning.Experts
