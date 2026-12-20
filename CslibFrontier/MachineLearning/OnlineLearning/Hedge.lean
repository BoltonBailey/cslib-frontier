/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MultiplicativeUpdate
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.HoeffdingStep
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Hedge algorithm

The *Hedge* algorithm of Freund and Schapire [FreundSchapire1997] with learning rate `η`
multiplies the weight of an expert with loss `x` by `exp (-η x)` (`hedgeFactor`)
[AroraHazanKale2012, §2.1, (2.6)]. For losses in `[-1, 1]` and `0 < η ≤ 1`, its total expected
loss exceeds the total loss of every expert `i` by at most `η ∑ t, ⟨p t, ℓ t ^ 2⟩ + ln n / η`
(`hedge_regret_le`, [AroraHazanKale2012, Theorem 2.3]). Here the second-order term is the
learner's expected squared loss, not the expert's.

[AroraHazanKale2012] states Theorem 2.3 without proof, indicating only that the analysis follows
that of Theorem 2.1 with the estimate `exp (-η x) ≤ 1 - η x + η ^ 2 x ^ 2` for `|η x| ≤ 1`. The
proof here is that argument, carried out from the potential inequality `sum_log_le_log_card_add`.
The factor of expert `i` contributes exactly `-η ℓ t i` to the logarithm. The expected update
factor is at most `1 - η ⟨p t, ℓ t⟩ + η ^ 2 ⟨p t, ℓ t ^ 2⟩` by
`Cslib.ForMathlib.Real.exp_neg_le_one_sub_add_sq` (which needs only `η x ≥ -1`), and
`log (1 + x) ≤ x`. The hypothesis is thus one-sided (`hedge_regret_le_of_neg_one_le`).

Since the learner's expected squared loss is at most `1` for losses in `[-1, 1]`, the learning
rate `η = √(ln n / T)` gives regret at most `2 √(T ln n)` once `T ≥ ln n`
(`hedge_regret_le_sqrt`), by the balancing identity `Real.sqrt_div_mul_add_div_sqrt_div`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Experts.hedgeFactor`: the update factor `exp (-η x)`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le_of_nonneg`: the sharper `η / 2`
  second-order regret bound for nonnegative losses.
* `Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le_of_neg_one_le`: the regret bound
  for losses with `η ℓ ≥ -1`.
* `Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le`:
  [AroraHazanKale2012, Theorem 2.3].
* `Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le_sqrt`: regret `2 √(T ln n)` with
  the tuned learning rate.
* `Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le_hoeffding`,
  `Cslib.MachineLearning.OnlineLearning.Experts.hedge_regret_le_hoeffding_sqrt`: Hoeffding-sharpened
  `η T / 8 + ln n / η` and `√(T ln n / 2)` regret bounds for `[0, 1]`-valued losses
  [Hoeffding1963][BenDavidPalShalevShwartz2009, Theorem 11][MohriRostamizadehTalwalkar2018,
  Theorem 8.6].
* `Cslib.MachineLearning.OnlineLearning.Experts.hedge_convex_regret_le_hoeffding`,
  `Cslib.MachineLearning.OnlineLearning.Experts.hedge_convex_regret_le_hoeffding_sqrt`: convex-loss
  Exponential Weighted Average / Hedge regret bounds [MohriRostamizadehTalwalkar2018, Theorem 8.6].

## References

* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012]
* [S. Ben-David, D. Pál, S. Shalev-Shwartz, *Agnostic online
  learning*][BenDavidPalShalevShwartz2009]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
* [Y. Freund, R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*][FreundSchapire1997]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd
  ed.][MohriRostamizadehTalwalkar2018], Theorem 8.6
-/

public section

open Cslib.ForMathlib.Real (exp_neg_le_one_sub_add_sq)

namespace Cslib.MachineLearning.OnlineLearning.Experts

open Finset Real

variable {ι : Type*} [Fintype ι] {ℓ : ℕ → ι → ℝ} {T : ℕ}

/-- The update factor `exp (-η x)` of the Hedge algorithm with learning rate `η`
[AroraHazanKale2012, (2.6)]. -/
noncomputable def hedgeFactor (η x : ℝ) : ℝ := exp (-(η * x))

@[simp] theorem hedgeFactor_apply (η x : ℝ) : hedgeFactor η x = exp (-(η * x)) := by
  rw [hedgeFactor]

/-- Shared log-potential reduction for `hedgeFactor`: any per-round upper bound
`exp (-(η * ℓ t j)) ≤ 1 - η * ℓ t j + (c * η) * ℓ t j ^ 2` implies regret at most
`c * ∑ t, ⟨p t, ℓ t ^ 2⟩ + ln n / η`. -/
private theorem hedge_regret_le_of_exp_bound {η c : ℝ} (hη : 0 < η)
    (hexp : ∀ s < T, ∀ j, exp (-(η * ℓ s j)) ≤ 1 - η * ℓ s j + (c * η) * ℓ s j ^ 2) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + c * ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ^ 2 +
        log (Fintype.card ι) / η := by
  have : Nonempty ι := ⟨i⟩
  have hφ : ∀ s < T, ∀ j, 0 < hedgeFactor η (ℓ s j) := fun _ _ _ => exp_pos _
  have hmaster := sum_log_le_log_card_add hφ i
  simp only [hedgeFactor_apply, log_exp] at hmaster
  have hup : ∀ t ∈ range T, log (∑ j, prob (hedgeFactor η) ℓ t j * exp (-(η * ℓ t j))) ≤
      -(η * ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j) +
        (c * η) * ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ^ 2 := by
    intro t ht
    have ht' := mem_range.mp ht
    have hφt : ∀ s < t, ∀ j, 0 < hedgeFactor η (ℓ s j) := fun _ _ _ => exp_pos _
    have hpos : 0 < ∑ j, prob (hedgeFactor η) ℓ t j * exp (-(η * ℓ t j)) :=
      sum_prob_mul_pos (φ := hedgeFactor η) fun _ _ _ => exp_pos _
    have hle : ∑ j, prob (hedgeFactor η) ℓ t j * exp (-(η * ℓ t j)) ≤
        ∑ j, prob (hedgeFactor η) ℓ t j * (1 - η * ℓ t j + (c * η) * ℓ t j ^ 2) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hexp t ht' j) (prob_nonneg hφt j)
    have heq : ∑ j, prob (hedgeFactor η) ℓ t j * (1 - η * ℓ t j + (c * η) * ℓ t j ^ 2) =
        1 - η * ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j +
          (c * η) * ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ^ 2 := by
      simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, sum_prob hφt,
        mul_sum, mul_left_comm]
    linarith [log_le_sub_one_of_pos hpos]
  have hup' := sum_le_sum hup
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum] at hup'
  rw [sum_neg_distrib, ← mul_sum] at hmaster
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
  nlinarith

/-- **Regret of Hedge for nonnegative losses**: for `0 < η`, losses `ℓ ≥ 0`, and every expert `i`,
`∑ t, ⟨p t, ℓ t⟩ ≤ ∑ t, ℓ t i + (η / 2) ∑ t, ⟨p t, ℓ t ^ 2⟩ + ln n / η`. Using
`exp (-x) ≤ 1 - x + x ^ 2 / 2` for `x ≥ 0` (`Real.exp_neg_le_one_sub_add_sq_div_two`) saves a
factor of `2` on the variance term without upper-bounding `η ℓ` (compare the potential step of
[BubeckCesaBianchi2012, Theorem 3.1], locator not re-verified against primary PDF). -/
theorem hedge_regret_le_of_nonneg {η : ℝ} (hη : 0 < η)
    (hℓ : ∀ s < T, ∀ i, 0 ≤ ℓ s i) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + (η / 2) * ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ^ 2 +
        log (Fintype.card ι) / η :=
  hedge_regret_le_of_exp_bound hη (fun s hs j => by
    have h := exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hη.le (hℓ s hs j))
    linarith [show (η * ℓ s j) ^ 2 / 2 = (η / 2 * η) * ℓ s j ^ 2 by ring]) i

/-- **Regret of Hedge** for losses with `η ℓ ≥ -1`: for `0 < η` and every expert `i`,
`∑ t, ⟨p t, ℓ t⟩ ≤ ∑ t, ℓ t i + η ∑ t, ⟨p t, ℓ t ^ 2⟩ + ln n / η`. -/
theorem hedge_regret_le_of_neg_one_le {η : ℝ} (hη : 0 < η)
    (hℓ : ∀ s < T, ∀ i, -1 ≤ η * ℓ s i) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ^ 2 +
        log (Fintype.card ι) / η :=
  hedge_regret_le_of_exp_bound hη (fun s hs j => by
    have h := exp_neg_le_one_sub_add_sq (hℓ s hs j)
    linarith [show (η * ℓ s j) ^ 2 = (η * η) * ℓ s j ^ 2 by ring]) i

/-- **Regret of Hedge** [AroraHazanKale2012, Theorem 2.3]: for losses in `[-1, 1]` and
`0 < η ≤ 1`, for every expert `i`,
`∑ t, ⟨p t, ℓ t⟩ ≤ ∑ t, ℓ t i + η ∑ t, ⟨p t, ℓ t ^ 2⟩ + ln n / η`. -/
theorem hedge_regret_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hℓ : ∀ s < T, ∀ i, |ℓ s i| ≤ 1)
    (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + η * ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ^ 2 +
        log (Fintype.card ι) / η :=
  hedge_regret_le_of_neg_one_le hη (fun s hs j => by
    have h := (abs_le.mp (hℓ s hs j)).1
    nlinarith) i

/-- **Tuned regret of Hedge**: for `n ≥ 2` experts, losses in `[-1, 1]` and `T ≥ ln n` rounds,
Hedge with learning rate `η = √(ln n / T)` has regret at most `2 √(T ln n)` against every expert.
The condition `T ≥ ln n` is `η ≤ 1`, and the learner's expected squared loss is at most `1` in
every round. -/
theorem hedge_regret_le_sqrt (hn : 2 ≤ Fintype.card ι) (hT : log (Fintype.card ι) ≤ T)
    (hℓ : ∀ s < T, ∀ i, |ℓ s i| ≤ 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (hedgeFactor √(log (Fintype.card ι) / T)) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + 2 * √(T * log (Fintype.card ι)) := by
  have : Nonempty ι := ⟨i⟩
  set L := log (Fintype.card ι) with hLdef
  have hL : 0 < L := log_pos (by exact_mod_cast hn)
  have hT0 : (0 : ℝ) < T := by linarith
  have hη : 0 < √(L / T) := sqrt_pos.mpr (div_pos hL hT0)
  have hη' : √(L / T) ≤ 1 :=
    calc √(L / T) ≤ √1 := sqrt_le_sqrt (by rw [div_le_one hT0]; exact hT)
      _ = 1 := sqrt_one
  refine (hedge_regret_le hη hη' hℓ i).trans ?_
  have hsq : ∑ t ∈ range T, ∑ j, prob (hedgeFactor √(L / T)) ℓ t j * ℓ t j ^ 2 ≤ T := by
    calc ∑ t ∈ range T, ∑ j, prob (hedgeFactor √(L / T)) ℓ t j * ℓ t j ^ 2
        ≤ ∑ t ∈ range T, (1 : ℝ) := sum_le_sum fun t ht => by
          have hφ : ∀ s < t, ∀ j, 0 < hedgeFactor √(L / T) (ℓ s j) := fun _ _ _ => exp_pos _
          calc ∑ j, prob (hedgeFactor √(L / T)) ℓ t j * ℓ t j ^ 2
              ≤ ∑ j, prob (hedgeFactor √(L / T)) ℓ t j := sum_le_sum fun j _ => by
                have h := hℓ t (mem_range.mp ht) j
                have h2 : ℓ t j ^ 2 ≤ 1 := by
                  rw [← sq_abs]
                  nlinarith [abs_nonneg (ℓ t j)]
                exact mul_le_of_le_one_right (prob_nonneg hφ j) h2
            _ = 1 := sum_prob hφ
      _ = T := by simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← sqrt_div_mul_add_div_sqrt_div hL hT0]
  nlinarith [mul_le_mul_of_nonneg_left hsq hη.le]

/-- **Hoeffding–Hedge regret bound** [FreundSchapire1997][Hoeffding1963]
[MohriRostamizadehTalwalkar2018, Theorem 8.6]: for `[0, 1]`-valued losses and any learning rate
`η > 0`, for every expert `i`,
`∑ t < T, ⟨p t, ℓ t⟩ ≤ ∑ t < T, ℓ t i + η * T / 8 + log n / η`. -/
theorem hedge_regret_le_hoeffding {η : ℝ} (hη : 0 < η)
    (hℓ : ∀ s < T, ∀ j, ℓ s j ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + η * (T : ℝ) / 8 + log (Fintype.card ι) / η := by
  have : Nonempty ι := ⟨i⟩
  have hφ : ∀ s < T, ∀ j, 0 < hedgeFactor η (ℓ s j) := fun _ _ _ => exp_pos _
  have hmaster := sum_log_le_log_card_add hφ i
  simp only [hedgeFactor_apply, log_exp] at hmaster
  have hstep : ∀ t ∈ range T,
      log (∑ j, prob (hedgeFactor η) ℓ t j * exp (-(η * ℓ t j))) ≤
        -(η * ∑ j, prob (hedgeFactor η) ℓ t j * ℓ t j) + η ^ 2 / 8 := by
    intro t ht
    have ht' : t < T := mem_range.mp ht
    have hφt : ∀ s < t, ∀ j, 0 < hedgeFactor η (ℓ s j) := fun _ _ _ => exp_pos _
    let p : ι → ℝ := fun j => prob (hedgeFactor η) ℓ t j
    have hsum : ∑ j, ENNReal.ofReal (p j) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => prob_nonneg hφt j),
        sum_prob hφt, ENNReal.ofReal_one]
    let q : PMF ι := PMF.ofFintype (fun j => ENNReal.ofReal (p j)) hsum
    have hq : ∀ j, (q j).toReal = p j := fun j => by
      simp only [q, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (prob_nonneg hφt j)
    have hhoeff := Probability.PMF.log_sum_mul_exp_le q (ℓ t) (a := 0) (b := 1)
      (fun j _ => hℓ t ht' j) (-η)
    simp only [hq, neg_mul, sub_zero, one_pow, mul_one, neg_sq] at hhoeff
    exact hhoeff
  have hsum_step := sum_le_sum hstep
  rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum_step
  rw [sum_neg_distrib, ← mul_sum] at hmaster
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
  nlinarith

private theorem sqrt_eight_div_mul_add_div {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    √(8 * L / T) * T / 8 + L / √(8 * L / T) = √(T * L / 2) := by
  have h := sqrt_div_mul_add_div_sqrt_div hL (by positivity : (0 : ℝ) < T / 8)
  rw [show L / (T / 8) = 8 * L / T by ring, ← sqrt_sq zero_le_two,
    ← sqrt_mul (sq_nonneg 2),
    show (2 : ℝ) ^ 2 * (T / 8 * L) = T * L / 2 by ring] at h
  linarith

/-- **Tuned Hoeffding–Hedge regret bound** [BenDavidPalShalevShwartz2009, Theorem 11]
[MohriRostamizadehTalwalkar2018, Theorem 8.6]: for `[0, 1]`-valued losses over any nonempty finite
expert set and any horizon `T : ℕ`, Hedge with learning rate `η = √(8 * log n / T)` has regret at
most `√(T * log n / 2)` against every expert `i`, with no `log n ≤ T` side condition. -/
theorem hedge_regret_le_hoeffding_sqrt (hℓ : ∀ s < T, ∀ j, ℓ s j ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, ∑ j, prob (hedgeFactor √(8 * log (Fintype.card ι) / T)) ℓ t j * ℓ t j ≤
      ∑ t ∈ range T, ℓ t i + √((T : ℝ) * log (Fintype.card ι) / 2) := by
  have : Nonempty ι := ⟨i⟩
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  rcases Nat.lt_or_eq_of_le (Fintype.card_pos (α := ι)) with h2 | h1
  · have hL : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast h2)
    have hT : (0 : ℝ) < T := by exact_mod_cast hTpos
    have hη : 0 < √(8 * log (Fintype.card ι) / T) := sqrt_pos.mpr (by positivity)
    have hreg := hedge_regret_le_hoeffding hη hℓ i
    rwa [add_assoc, sqrt_eight_div_mul_add_div hL hT] at hreg
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hlog : log (Fintype.card ι) = 0 := by rw [← h1, Nat.cast_one, log_one]
    simp only [hlog, mul_zero, zero_div, sqrt_zero, add_zero]
    refine le_of_eq (sum_congr rfl fun t _ => ?_)
    have hφt : ∀ s < t, ∀ k, 0 < hedgeFactor 0 (ℓ s k) := fun _ _ _ => exp_pos _
    have hp := sum_prob (ι := ι) (φ := hedgeFactor 0) (ℓ := ℓ) hφt
    rw [Fintype.sum_subsingleton _ i] at hp ⊢
    rw [hp, one_mul]

private theorem sum_apply_sum_prob_smul_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {L : ℕ → E → ℝ} {f : ℕ → ι → E} {η : ℝ} [Nonempty ι]
    (hL : ∀ s < T, ConvexOn ℝ K (L s)) (hf : ∀ s < T, ∀ j, f s j ∈ K) :
    ∑ t ∈ range T, L t (∑ j, prob (hedgeFactor η) (fun s k => L s (f s k)) t j • f t j) ≤
      ∑ t ∈ range T, ∑ j, prob (hedgeFactor η) (fun s k => L s (f s k)) t j * L t (f t j) := by
  refine sum_le_sum fun t ht => ?_
  have ht' := mem_range.mp ht
  have hφt : ∀ s < t, ∀ k, 0 < hedgeFactor η (L s (f s k)) := fun _ _ _ => exp_pos _
  simpa only [smul_eq_mul] using (hL t ht').map_sum_le
    (fun j _ => prob_nonneg hφt j) (sum_prob hφt) (fun j _ => hf t ht' j)

/-- **Exponential Weighted Average (Hedge) regret bound for convex losses**
[MohriRostamizadehTalwalkar2018, Theorem 8.6]: if each round's loss `L t` is convex on `K`, each
expert predicts `f t j ∈ K` with loss `L t (f t j) ∈ [0, 1]`, and `η > 0`, then the convex
combination of expert predictions weighted by `prob (hedgeFactor η)` has total loss at most
`∑ t < T, L t (f t i) + η * T / 8 + log n / η` for every expert `i`. -/
theorem hedge_convex_regret_le_hoeffding {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {L : ℕ → E → ℝ} {f : ℕ → ι → E} {η : ℝ} (hη : 0 < η)
    (hL : ∀ s < T, ConvexOn ℝ K (L s)) (hf : ∀ s < T, ∀ j, f s j ∈ K)
    (hℓ : ∀ s < T, ∀ j, L s (f s j) ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T, L t (∑ j, prob (hedgeFactor η) (fun s k => L s (f s k)) t j • f t j) ≤
      ∑ t ∈ range T, L t (f t i) + η * (T : ℝ) / 8 + log (Fintype.card ι) / η :=
  have : Nonempty ι := ⟨i⟩
  (sum_apply_sum_prob_smul_le hL hf).trans (hedge_regret_le_hoeffding hη hℓ i)

/-- **Tuned Exponential Weighted Average (Hedge) regret bound for convex losses**
[MohriRostamizadehTalwalkar2018, Theorem 8.6]: with `η = √(8 * log n / T)`, the convex-loss regret
of Hedge is at most `√(T * log n / 2)` for every horizon `T : ℕ` and every expert `i`. -/
theorem hedge_convex_regret_le_hoeffding_sqrt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {L : ℕ → E → ℝ} {f : ℕ → ι → E}
    (hL : ∀ s < T, ConvexOn ℝ K (L s)) (hf : ∀ s < T, ∀ j, f s j ∈ K)
    (hℓ : ∀ s < T, ∀ j, L s (f s j) ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    ∑ t ∈ range T,
        L t (∑ j, prob (hedgeFactor √(8 * log (Fintype.card ι) / T))
          (fun s k => L s (f s k)) t j • f t j) ≤
      ∑ t ∈ range T, L t (f t i) + √((T : ℝ) * log (Fintype.card ι) / 2) :=
  have : Nonempty ι := ⟨i⟩
  (sum_apply_sum_prob_smul_le hL hf).trans (hedge_regret_le_hoeffding_sqrt hℓ i)

-- Non-vacuity check: nonlinear squared loss `(x - y t) ^ 2` on `[0, 1]` with two opposing experts.
private example (y : ℕ → ℝ) (hy : ∀ s < 4, y s ∈ Set.Icc (0 : ℝ) 1) (i : Bool) :
    let L : ℕ → ℝ → ℝ := fun t x => (x - y t) ^ 2
    let f : ℕ → Bool → ℝ := fun _ b => if b then 1 else 0
    ∑ t ∈ range 4, L t (∑ j, prob (hedgeFactor 1) (fun s k => L s (f s k)) t j • f t j) ≤
      ∑ t ∈ range 4, L t (f t i) + (1 : ℝ) * (4 : ℕ) / 8 + log (Fintype.card Bool) / 1 := by
  intro L f
  refine hedge_convex_regret_le_hoeffding (K := Set.Icc (0 : ℝ) 1) (L := L) (f := f) one_pos
    (fun s _ => ?_) (fun _ _ j => by cases j <;> simp [f]) (fun s hs j => ?_) i
  · refine ⟨convex_Icc 0 1, fun x _ z _ a b ha hb hab => ?_⟩
    simp only [L, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hident :
        a * (x - y s) ^ 2 + (1 - a) * (z - y s) ^ 2 - (a * x + (1 - a) * z - y s) ^ 2 =
          a * (1 - a) * (x - z) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - z))]
  · obtain ⟨hy0, hy1⟩ := hy s hs
    cases j <;> simp only [L, f, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_sq]
    · exact ⟨sq_nonneg _, by nlinarith⟩
    · exact ⟨sq_nonneg _, by nlinarith⟩

end Cslib.MachineLearning.OnlineLearning.Experts
