/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.LearningGeometry
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Moment
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGameModel
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Dedup
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Fixed-Share Outer Weights, Adaptive Trial Schedule, and Public Expert Pool

This module develops the outer fixed-share weighting, final majority vote, executable trial
schedule, append-only expert catalogue, compact skeleton coordinate packing, public expert pool,
and polynomial catalogue-size and trial-count degree bounds for Section 7 of
[OpenAI2026StronglyPolynomialLP].

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `priceMajority`, `trialGap`:
  strict positive-anchor majority vote and computable trial-exponent gap.
* `scaledWeight`, `fixedShare`, `rootUpdate`, `initialWeight`, `rootWeights`, `outerDenominator`,
  `rootTotal`:
  exact rational outer fixed-share weight updates and denominator recurrences.
* `Population`, `RoundResult`, `Population.start`, `Population.advance`, `trialLoop`, `ValidRun`,
  `trialStrategy`, `replay`, `seenProbes`, `expectedEntries`:
  executable outer fixed-share schedule and transcript replay.
* `Learning.Catalog.entries`, `Learning.Catalog.freshId`:
  append-only expert list indexing with persistent identifiers across trials.
* `Learning.Compact.Coord`, `Learning.Compact.index`, `Learning.Compact.pack`,
  `Learning.Compact.unpack`, `Learning.Compact.endpoints`, `Learning.Compact.Supported`,
  `Learning.Compact.thresholds`:
  compact deterministic coordinate packing for a skeleton's at most 65 source coordinates.
* `Learning.Pool.forSkeleton`, `Learning.Pool.batch`, `Learning.Pool.selectedCompact`,
  `Learning.Pool.selectedExpert`, `Learning.Pool.exceptionExponent`, `Learning.Pool.probeBudget`,
  `Learning.Pool.catalogueExponent`:
  public per-trial expert batch generation, hidden-cell representatives, and fixed polynomial
  exponents.

## Main results

* `interval_score_bound`, `charged_interval_bound`, `majority_of_few_failures`,
  `source_gamma_bound`, `total_failures_bound`, `polynomial_trials_vote`:
  fixed-share interval score bounds, failure charging, and majority soundness.
* `sum_fixedShare`, `rootWeights_den_dvd`, `outerDenominator_le_two_pow`, `sum_rootUpdate`,
  `rootWeights_interval_score_bound`, `rootWeights_encoding_bounds`:
  mass conservation, denominator divisibility, interval score caps, and reduced-fraction bit
  bounds for outer weights.
* `reaches_trialLoop_iff`, `trialStrategy_height`, `trialStrategy_correct_of_runs`,
  `validRun_iff_steps`, `replay_weight_eq`, `replay_entries`:
  exact correspondence between the executable schedule and the abstract fixed-share replay.
* `Learning.Catalog.stable_lookup`, `Learning.Catalog.fresh_lookup`,
  `Learning.Pool.selected_mem_batch`, `Learning.Pool.selected_history_agrees`,
  `Learning.Pool.selected_has_persistent_id`, `Learning.Pool.exception_size_power`,
  `Learning.Pool.catalogue_size_power`, `Learning.Pool.trial_exponent_adequate`:
  persistent representative lookup, historical comparison agreement, and fixed-degree polynomial
  bounds for the Section 7 catalogue and trial count.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 7
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.{Majority,FixedShare,FixedShareScore}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{Schedule,LearningCatalog,LearningSkeleton}`, and
  `OAI.Optimization.LinearProgramming.PriceGame.{LearningPool,LearningPolynomial}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

/-! ## Fixed-share weights and final majority argument -/

section Majority

open Finset

/-- Introducing new experts with zero old weight preserves the total under the fixed-share rule. -/
theorem fixedShare_total {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (α : ℝ) :
    ∑ i ∈ s, ((1 - α) * w i + (α / s.card) * ∑ e ∈ s, w e) = ∑ i ∈ s, w i := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- Each fixed-share update dominates both the retained weight and the uniform floor share. -/
theorem fixedShare_lower_bounds {α m w total : ℝ} (ha : 0 ≤ α) (ha₁ : α ≤ 1)
    (hm : 0 < m) (hw : 0 ≤ w) (hT : 0 ≤ total) :
    (1 - α) * w ≤ (1 - α) * w + α / m * total ∧
    α / m * total ≤ (1 - α) * w + α / m * total :=
  ⟨le_add_of_nonneg_right (mul_nonneg (div_nonneg ha hm.le) hT),
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ha₁) hw)⟩

/-- A persistent expert's cumulative score on an interval. The old weight is retained through
fixed sharing, and the total grows at most by the moment factor at each trial. -/
theorem interval_score_bound
    (n : ℕ) (score : ℕ → ℕ) (w total : ℕ → ℝ) {α m τ : ℝ}
    (ha : 0 < α) (ha₁ : α < 1) (hm : 0 < m)
    (hw : ∀ i, 0 < w i) (ht : ∀ i, 0 < total i)
    (hstart : α / m * total 0 ≤ w 0) (hend : w n ≤ total n)
    (hkeep : ∀ i < n, (1 - α) * (w i * 2 ^ score i) ≤ w (i + 1))
    (hgrow : ∀ i < n, total (i + 1) ≤ (2 : ℝ) ^ τ * total i) :
    ∑ i ∈ range n, (score i : ℝ) ≤
      (τ + Real.logb 2 (1 / (1 - α))) * n + Real.logb 2 (m / α) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hr : 0 < 1 - α := sub_pos.mpr ha₁
  let φ i := Real.logb 2 (w i) - Real.logb 2 (total i)
  have step (i : ℕ) (hi : i < n) :
      (score i : ℝ) ≤ φ (i + 1) - φ i + (τ - Real.logb 2 (1 - α)) := by
    have hwstep := Real.logb_le_logb_of_le h2
      (mul_pos hr (mul_pos (hw i) (pow_pos (by norm_num : (0 : ℝ) < 2) _))) (hkeep i hi)
    have htstep := Real.logb_le_logb_of_le h2 (ht (i + 1)) (hgrow i hi)
    rw [Real.logb_mul hr.ne' (mul_pos (hw i) (pow_pos (by norm_num : (0 : ℝ) < 2) _)).ne',
      Real.logb_mul (hw i).ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one h2,
      mul_one] at hwstep
    rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) τ).ne' (ht i).ne',
      Real.logb_rpow (by norm_num) (by norm_num)] at htstep
    dsimp only [φ]
    linarith
  have partial_bound (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range k, (score i : ℝ) ≤ φ k - φ 0 + (τ - Real.logb 2 (1 - α)) * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ]
      linarith [ih (by omega), step k (by omega)]
  have hs := Real.logb_le_logb_of_le h2 (mul_pos (div_pos ha hm) (ht 0)) hstart
  rw [Real.logb_mul (div_pos ha hm).ne' (ht 0).ne', Real.logb_div ha.ne' hm.ne'] at hs
  have he := Real.logb_le_logb_of_le h2 (hw n) hend
  have hb := partial_bound n le_rfl
  dsimp only [φ] at hb
  rw [one_div, Real.logb_inv, Real.logb_div hm.ne' ha.ne']
  linarith

/-- On a good interval the same distribution of selected experts charges every failed trial. -/
theorem charged_interval_bound {ι κ : Type*} (trials : Finset ι) (experts : Finset κ)
    (failed : ι → Bool) (score : ι → κ → ℝ) (weight : κ → ℝ) {budget : ℝ}
    (hb : 0 ≤ budget) (hw : ∀ e ∈ experts, 0 ≤ weight e)
    (hmass : ∑ e ∈ experts, weight e ≤ 1)
    (hcharge : ∀ t ∈ trials, (if failed t then (1 : ℝ) else 0) ≤
      ∑ e ∈ experts, weight e * score t e)
    (hcaps : ∀ e ∈ experts, ∑ t ∈ trials, score t e ≤ budget) :
    ∑ t ∈ trials, (if failed t then (1 : ℝ) else 0) ≤ budget := by
  calc
    _ ≤ ∑ t ∈ trials, ∑ e ∈ experts, weight e * score t e := sum_le_sum hcharge
    _ = ∑ e ∈ experts, weight e * ∑ t ∈ trials, score t e := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ e ∈ experts, weight e * budget :=
      sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hcaps e he) (hw e he)
    _ = (∑ e ∈ experts, weight e) * budget := (sum_mul ..).symm
    _ ≤ budget := by simpa using mul_le_mul_of_nonneg_right hmass hb

/-- A successful root separator votes correctly at the known active anchor. -/
theorem anchor_vote {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor) (x : Fin N → ℚ)
    (succeeds : ∀ i ∈ h.active, (R + 1 : ℚ) - (h.cost i : ℕ) ≤ h.signedPrice (x i)) :
    decide (0 < x anchor) = h.positive := by
  have hc := (h.cost anchor).isLt
  have hc' : ((h.cost anchor : ℕ) : ℚ) ≤ R := by exact_mod_cast Nat.le_of_lt_succ hc
  have hx := succeeds anchor h.anchor_mem
  cases p : h.positive
  · simp only [Hidden.signedPrice, p, Bool.false_eq_true, ite_false] at hx
    simp [show ¬ 0 < x anchor by linarith]
  · simp only [Hidden.signedPrice, p, ite_true] at hx
    simp [show 0 < x anchor by linarith]

/-- The strict positive-anchor majority used at the end of the algorithm. -/
@[expose] def priceMajority {T : ℕ} (price : Fin T → ℚ) : Bool :=
  decide (T < 2 * (univ.filter fun t => 0 < price t).card)

/-- If strictly fewer than half of the trials fail, `priceMajority` recovers `h.positive`. -/
theorem majority_of_few_failures {T N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (x : Fin T → Fin N → ℚ) (failed : Finset (Fin T))
    (hsucceeds : ∀ t ∉ failed, ∀ i ∈ h.active,
      (R + 1 : ℚ) - (h.cost i : ℕ) ≤ h.signedPrice (x t i))
    (hsmall : 2 * failed.card < T) :
    priceMajority (fun t => x t anchor) = h.positive := by
  classical
  let yes := univ.filter fun t : Fin T => 0 < x t anchor
  let no := univ.filter fun t : Fin T => ¬ 0 < x t anchor
  have hp : yes.card + no.card = T := by
    simpa [yes, no] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) (fun t => 0 < x t anchor)
  have vote (t : Fin T) (ht : t ∉ failed) := anchor_vote h (x t) (hsucceeds t ht)
  cases p : h.positive with
  | false =>
    have hsub : yes ⊆ failed := by
      intro t hty
      by_contra hf
      have := vote t hf
      simp [p, (mem_filter.mp hty).2] at this
    have := card_le_card hsub
    change decide (T < 2 * yes.card) = false
    simp [show ¬ T < 2 * yes.card by omega]
  | true =>
    have hsub : no ⊆ failed := by
      intro t htn
      by_contra hf
      have := vote t hf
      simp [p, (mem_filter.mp htn).2] at this
    have := card_le_card hsub
    change decide (T < 2 * yes.card) = true
    simp [show T < 2 * yes.card by omega]

/-- A register-computable exponent gap for the trial count. It depends only on the
two fixed dimension exponents in the catalogue and exception estimates. -/
@[expose] def trialGap (e c : ℕ) : ℕ :=
  let L := 4 * (13 + 2 * c * (e + 2)) + 16 * c + 1
  L + L

/-- `trialGap e c` satisfies the exponential separation required by `trial_overhead_bound`. -/
theorem trialGap_spec (e c : ℕ) :
    4 * (13 + 2 * c * (e + 1 + trialGap e c + 1)) < 2 ^ trialGap e c := by
  let A := 4 * (13 + 2 * c * (e + 2))
  let L := A + 16 * c + 1
  have hA : A ≤ L := by
    dsimp only [L]
    omega
  have hB : 16 * c ≤ L := by
    dsimp only [L]
    omega
  have hp : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self (n := L)
  change 4 * (13 + 2 * c * (e + 1 + (L + L) + 1)) < 2 ^ (L + L)
  calc
    4 * (13 + 2 * c * (e + 1 + (L + L) + 1)) = A + (16 * c) * L := by
      dsimp only [A]
      ring
    _ ≤ L + L * L := Nat.add_le_add hA (Nat.mul_le_mul_right L hB)
    _ < (L + 1) * (L + 1) := by nlinarith
    _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hp hp
    _ = 2 ^ (L + L) := (pow_add _ _ _).symm

/-- Existence of a trial-exponent gap witnessing the exponential separation for `(e, c)`. -/
theorem exists_trial_exponent (e c : ℕ) :
    ∃ j : ℕ, 4 * (13 + 2 * c * (e + 1 + j + 1)) < 2 ^ j :=
  ⟨trialGap e c, trialGap_spec e c⟩

/-- The total exception plus logarithmic fixed-share overhead is strictly less than a quarter of
the trial count `X ^ (e + 1 + j)`. -/
theorem trial_overhead_bound {X e c j E m : ℕ} (hX : 2 ≤ X) (hm : 1 ≤ m)
    (hE : E ≤ X ^ e) (hsize : m ≤ (X * X ^ (e + 1 + j)) ^ c)
    (hexp : 4 * (13 + 2 * c * (e + 1 + j + 1)) < 2 ^ j) :
    (E : ℝ) + (E + 1 : ℝ) * Real.logb 2 (64 * (m : ℝ)) <
      (X : ℝ) ^ (e + 1 + j) / 4 := by
  let k := e + 1 + j
  let C := c * (k + 1)
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ : 0 < (X : ℝ) := by linarith
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hl : Real.logb 2 X ≤ (X : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hx₀).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := X)).le
  have hsize' : (m : ℝ) ≤ ((X : ℝ) * X ^ k) ^ c := by exact_mod_cast hsize
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm₀ hsize'
  rw [Real.logb_pow, Real.logb_mul hx₀.ne' (pow_pos hx₀ k).ne', Real.logb_pow] at hlog
  have hlog' : Real.logb 2 (64 * (m : ℝ)) ≤ 6 + C * (X : ℝ) := by
    have h64 : Real.logb 2 64 = 6 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [Real.logb_mul (by norm_num) hm₀.ne', h64]
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ (C : ℝ) by positivity)
    dsimp only [C] at hh ⊢
    cast_nlinarith [hh]
  have hE' : (E : ℝ) ≤ (X : ℝ) ^ e := by exact_mod_cast hE
  have hU : 1 ≤ (X : ℝ) ^ e := one_le_pow₀ hx
  have hconst : (4 : ℝ) * (13 + 2 * (C : ℝ)) < (X : ℝ) ^ j := by
    have h' : 4 * (13 + 2 * C) < X ^ j :=
      lt_of_lt_of_le (by simpa [C, k, Nat.mul_assoc] using hexp) (Nat.pow_le_pow_left hX j)
    exact_mod_cast h'
  have hE₁ : (E : ℝ) + 1 ≤ 2 * (X : ℝ) ^ e := by linarith
  have hbudget : (E : ℝ) + (E + 1 : ℝ) * Real.logb 2 (64 * (m : ℝ)) ≤
      (13 + 2 * (C : ℝ)) * ((X : ℝ) ^ e * X) := by
    calc
      _ ≤ (X : ℝ) ^ e + (E + 1 : ℝ) * (6 + C * (X : ℝ)) :=
        add_le_add hE' (mul_le_mul_of_nonneg_left hlog' (by positivity))
      _ ≤ (X : ℝ) ^ e + (2 * (X : ℝ) ^ e) * (6 + C * (X : ℝ)) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hE₁ (by positivity))
      _ ≤ (13 + 2 * (C : ℝ)) * ((X : ℝ) ^ e * X) := by
        nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (X : ℝ) ^ e by positivity)]
  have hstrict := mul_lt_mul_of_pos_right hconst (show 0 < (X : ℝ) ^ e * X by positivity)
  rw [pow_add, pow_succ]
  nlinarith

/-- Fixed share costs less than one eighth of a unit of average score. -/
theorem source_gamma_bound :
    1 / (2 : ℝ) ^ 275 + Real.logb 2 (1 / (1 - (1 / 64 : ℝ))) < 1 / 8 := by
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (64 / 63 : ℝ) ^ (16 : ℕ))
    (by norm_num : (64 / 63 : ℝ) ^ (16 : ℕ) < 2)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  rw [show 1 / (1 - (1 / 64 : ℝ)) = 64 / 63 by norm_num]
  have small : 1 / (2 : ℝ) ^ 275 ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      _ ≤ 2 ^ (275 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc
    _ ≤ 1 / 16 + Real.logb 2 (64 / 63) := add_le_add small le_rfl
    _ < 1 / 8 := by linarith only [h]

/-- Summing the interval caps, including the exceptional trials. A tag of `none` denotes
an exceptional trial; there are at most `E + 1` good intervals, including empty ones. -/
theorem total_failures_bound {T E : ℕ} (failed : Finset (Fin T))
    (tag : Fin T → Option (Fin (E + 1))) {γ overhead : ℝ} (hγ : 0 ≤ γ)
    (hexceptions : (univ.filter fun t => tag t = none).card ≤ E)
    (hblock : ∀ b : Fin (E + 1),
      ∑ t ∈ univ.filter (fun t => tag t = some b), (if t ∈ failed then (1 : ℝ) else 0) ≤
      γ * (univ.filter (fun t => tag t = some b)).card + overhead) :
    (failed.card : ℝ) ≤ E + γ * T + (E + 1 : ℕ) * overhead := by
  classical
  let count (a : Option (Fin (E + 1))) : ℝ :=
    ∑ t ∈ univ.filter (fun t => tag t = a), if t ∈ failed then (1 : ℝ) else 0
  let size (a : Option (Fin (E + 1))) : ℝ := (univ.filter (fun t => tag t = a)).card
  have hcount : ∑ a, count a = failed.card := by
    dsimp only [count]
    rw [sum_fiberwise]
    simp
  have hsize : ∑ a, size a = T := by
    have hs := sum_fiberwise (univ : Finset (Fin T)) tag (fun _ => (1 : ℝ))
    simpa [size] using hs
  rw [Fintype.sum_option] at hcount hsize
  have hbad : count none ≤ E := by
    calc
      _ ≤ ∑ _t ∈ univ.filter (fun t => tag t = none), (1 : ℝ) := by
        apply sum_le_sum
        intro _ _
        split_ifs <;> norm_num
      _ ≤ E := by
        have hcast : ((univ.filter (fun t => tag t = none)).card : ℝ) ≤ E := by
          exact_mod_cast hexceptions
        simpa using hcast
  have hgood : ∑ j : Fin (E + 1), count (some j) ≤
      γ * (∑ j : Fin (E + 1), size (some j)) + (E + 1 : ℕ) * overhead := by
    calc
      _ ≤ ∑ j : Fin (E + 1), (γ * size (some j) + overhead) :=
        sum_le_sum fun j _ => hblock j
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum]
        simp
  have hno : 0 ≤ size none := by
    dsimp only [size]
    positivity
  have hgoodsize : ∑ j : Fin (E + 1), size (some j) ≤ T := by linarith
  linarith [mul_le_mul_of_nonneg_left hgoodsize hγ]

/-- The polynomial trial choice turns the exceptional and charging estimate into a correct vote. -/
theorem polynomial_trials_vote {X e c j E m N R : ℕ} {anchor : Fin N}
    (h : Hidden N R anchor) (hX : 2 ≤ X) (hm : 1 ≤ m)
    (hE : E ≤ X ^ e) (hsize : m ≤ (X * X ^ (e + 1 + j)) ^ c)
    (hexp : 4 * (13 + 2 * c * (e + 1 + j + 1)) < 2 ^ j)
    (x : Fin (X ^ (e + 1 + j)) → Fin N → ℚ) (failed : Finset (Fin (X ^ (e + 1 + j))))
    (tag : Fin (X ^ (e + 1 + j)) → Option (Fin (E + 1)))
    (hexceptions : (univ.filter fun t => tag t = none).card ≤ E)
    (hsucceeds : ∀ t ∉ failed, ∀ i ∈ h.active,
      (R + 1 : ℚ) - (h.cost i : ℕ) ≤ h.signedPrice (x t i))
    (hblock : ∀ b : Fin (E + 1),
      ∑ t ∈ univ.filter (fun t => tag t = some b), (if t ∈ failed then (1 : ℝ) else 0) ≤
      (1 / 8 : ℝ) * (univ.filter (fun t => tag t = some b)).card +
        Real.logb 2 (64 * (m : ℝ))) :
    priceMajority (fun t => x t anchor) = h.positive := by
  apply majority_of_few_failures h x failed hsucceeds
  have htot := total_failures_bound failed tag (by norm_num) hexceptions hblock
  have hover := trial_overhead_bound hX hm hE hsize hexp
  push_cast at htot
  have hpos : 0 < (X : ℝ) ^ (e + 1 + j) :=
    pow_pos (by exact_mod_cast (show 0 < X by omega)) _
  exact_mod_cast (show 2 * (failed.card : ℝ) < (X : ℝ) ^ (e + 1 + j) by linarith)

end Majority

/-! ## Rational outer weights and fixed-share denominator tracking -/

section FixedShare

open Finset

variable {E : Type*} [DecidableEq E]

/-- Score the incoming experts. Fresh experts receive scaled weight zero. -/
@[expose] def scaledWeight (old : Finset E) (w : E → ℚ) (score : E → ℕ) (e : E) : ℚ :=
  if e ∈ old then 2 ^ score e * w e else 0

/-- Redistribute one sixty-fourth of the scaled weight over the current list. -/
@[expose] def fixedShare (current : Finset E) (scaled : E → ℚ) (e : E) : ℚ :=
  if e ∈ current then
    (1 - 1 / 64) * scaled e + ((1 / 64) / current.card) * ∑ j ∈ current, scaled j
  else 0

/-- Complete outer weight update combining score multiplication and fixed sharing. -/
@[expose] def rootUpdate (old current : Finset E) (w : E → ℚ) (score : E → ℕ) : E → ℚ :=
  fixedShare current (scaledWeight old w score)

/-- Evaluation of `scaledWeight` on a member of `old`. -/
@[simp, scoped grind =]
theorem scaledWeight_of_mem {old : Finset E} {e : E} (he : e ∈ old)
    (w : E → ℚ) (score : E → ℕ) : scaledWeight old w score e = 2 ^ score e * w e :=
  ite_eq_left he

/-- Evaluation of `scaledWeight` outside `old`. -/
@[simp, scoped grind =]
theorem scaledWeight_of_notMem {old : Finset E} {e : E} (he : e ∉ old)
    (w : E → ℚ) (score : E → ℕ) : scaledWeight old w score e = 0 :=
  ite_eq_right he

/-- Evaluation of `fixedShare` on a member of `current`. -/
@[simp, scoped grind =]
theorem fixedShare_of_mem {current : Finset E} {e : E} (he : e ∈ current) (w : E → ℚ) :
    fixedShare current w e =
      (1 - 1 / 64) * w e + ((1 / 64) / current.card) * ∑ j ∈ current, w j :=
  ite_eq_left he

/-- Evaluation of `fixedShare` outside `current`. -/
@[simp, scoped grind =]
theorem fixedShare_of_notMem {current : Finset E} {e : E} (he : e ∉ current) (w : E → ℚ) :
    fixedShare current w e = 0 :=
  ite_eq_right he

/-- Fixed sharing preserves the total rational weight over `current`. -/
theorem sum_fixedShare (current : Finset E) (w : E → ℚ) :
    ∑ e ∈ current, fixedShare current w e = ∑ e ∈ current, w e := by
  by_cases hc : current.Nonempty
  · have hcard : (current.card : ℚ) ≠ 0 := by exact_mod_cast hc.card_pos.ne'
    calc
      _ = ∑ e ∈ current,
            ((1 - 1 / 64) * w e + ((1 / 64) / current.card) * ∑ j ∈ current, w j) :=
        sum_congr rfl fun _ he => fixedShare_of_mem he w
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        field_simp
        ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hc]

/-- Every member of `current` receives strictly positive fixed-share weight when the total is
positive and its own scaled weight is nonnegative. -/
theorem fixedShare_pos {current : Finset E} {w : E → ℚ} {e : E} (he : e ∈ current)
    (hwe : 0 ≤ w e) (hW : 0 < ∑ j ∈ current, w j) : 0 < fixedShare current w e := by
  have hcard : (0 : ℚ) < current.card := by exact_mod_cast card_pos.mpr ⟨e, he⟩
  rw [fixedShare_of_mem he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hwe)
    (mul_pos (div_pos (by norm_num) hcard) hW)

/-- Multiplying by integer powers of two preserves any common denominator `Q`. -/
theorem scaledWeight_den_dvd (old : Finset E) (w : E → ℚ) (score : E → ℕ) (Q : ℕ)
    (hQ : ∀ e ∈ old, (w e).den ∣ Q) (e : E) : (scaledWeight old w score e).den ∣ Q := by
  by_cases he : e ∈ old
  · rw [scaledWeight_of_mem he]
    have hden : ((2 : ℚ) ^ score e).den = 1 := by
      have hcast : (2 : ℚ) ^ score e = ((2 ^ score e : ℕ) : ℚ) := by
        push_cast
        rfl
      rw [hcast, Rat.den_natCast]
    exact (Rat.mul_den_dvd _ _).trans (by simpa [hden] using hQ _ he)
  · simp [he]

/-- The updated common denominator includes just one factor of the enlarged list size. -/
theorem fixedShare_den_dvd (current : Finset E) (w : E → ℚ) (Q : ℕ)
    (hQ : ∀ e ∈ current, (w e).den ∣ Q) (e : E) :
    (fixedShare current w e).den ∣ Q * 64 * current.card := by
  by_cases he : e ∈ current
  · rw [fixedShare_of_mem he]
    have hcard : 0 < current.card := card_pos.mpr ⟨e, he⟩
    have hα : (1 / 64 : ℚ).den = 64 := by
      simpa only [one_div, Nat.cast_ofNat] using Rat.inv_natCast_den_of_pos (a := 64) (by decide)
    have hl : (1 - 1 / 64 : ℚ).den ∣ 64 :=
      (Rat.sub_den_dvd _ _).trans (by simp)
    have hs := Cslib.ForMathlib.Rat.sum_den_dvd current w Q hQ
    apply (Rat.add_den_dvd_lcm _ _).trans
    apply Nat.lcm_dvd
    · apply (Rat.mul_den_dvd _ _).trans
      exact (Nat.mul_dvd_mul hl (hQ _ he)).trans (by
        rw [Nat.mul_comm 64]
        exact dvd_mul_right ..)
    · rw [div_eq_mul_inv (1 / 64 : ℚ)]
      apply (Rat.mul_den_dvd _ _).trans
      have hcoef : ((1 / 64 : ℚ) * (current.card : ℚ)⁻¹).den ∣ 64 * current.card := by
        simpa [hα, Rat.inv_natCast_den_of_pos hcard] using
          Rat.mul_den_dvd (1 / 64 : ℚ) (current.card : ℚ)⁻¹
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_dvd_mul hcoef hs
  · simp [he]

/-- One outer update multiplies the common denominator by `64 * current.card`. -/
theorem rootUpdate_den_dvd (old current : Finset E) (w : E → ℚ) (score : E → ℕ) (Q : ℕ)
    (hQ : ∀ e ∈ old, (w e).den ∣ Q) (e : E) :
    (rootUpdate old current w score e).den ∣ Q * 64 * current.card :=
  fixedShare_den_dvd _ _ _ (fun j _ => scaledWeight_den_dvd _ _ _ _ hQ j) e

/-- The first trial splits one unit uniformly. -/
@[expose] def initialWeight (experts : Finset E) (e : E) : ℚ :=
  if e ∈ experts then (experts.card : ℚ)⁻¹ else 0

/-- Sequence of outer fixed-share weights across trials given growing expert sets and scores. -/
@[expose] def rootWeights (experts : ℕ → Finset E) (scores : ℕ → E → ℕ) : ℕ → E → ℚ
  | 0 => initialWeight (experts 0)
  | t + 1 => rootUpdate (experts t) (experts (t + 1)) (rootWeights experts scores t) (scores t)

/-- Common-denominator recurrence tracking outer fixed-share weights over `t` rounds. -/
@[expose] def outerDenominator (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => m 0
  | t + 1 => outerDenominator m t * 64 * m (t + 1)

/-- Every outer weight at round `t` has reduced denominator dividing `outerDenominator`. -/
theorem rootWeights_den_dvd (experts : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ) (e : E) :
    (rootWeights experts scores t e).den ∣ outerDenominator (fun k => (experts k).card) t := by
  induction t generalizing e with
  | zero =>
    simp only [rootWeights, initialWeight, outerDenominator]
    split_ifs with he
    · rw [Rat.inv_natCast_den_of_pos (card_pos.mpr ⟨_, he⟩)]
    · simp
  | succ t ih =>
    exact rootUpdate_den_dvd _ _ _ _ _ (fun j _ => ih j) e

/-- Multiplicative upper bound on `outerDenominator m t` when list sizes are at most `M`. -/
theorem outerDenominator_le (m : ℕ → ℕ) (M t : ℕ) (hm : ∀ i ≤ t, m i ≤ M) :
    outerDenominator m t ≤ M * (64 * M) ^ t := by
  induction t with
  | zero => simpa [outerDenominator] using hm 0 le_rfl
  | succ t ih =>
    have h := ih fun i hi => hm i (Nat.le_succ_of_le hi)
    calc
      _ ≤ (M * (64 * M) ^ t * 64) * M :=
        Nat.mul_le_mul (Nat.mul_le_mul_right 64 h) (hm _ le_rfl)
      _ = _ := by
        rw [pow_succ]
        ring

/-- The denominator requires at most `b + (6 + b) * t + 1` binary digits. -/
theorem outerDenominator_le_two_pow (m : ℕ → ℕ) (b t : ℕ)
    (hm : ∀ i ≤ t, m i ≤ 2 ^ b) : outerDenominator m t ≤ 2 ^ (b + (6 + b) * t) := by
  calc
    _ ≤ 2 ^ b * (64 * 2 ^ b) ^ t := outerDenominator_le _ _ _ hm
    _ = _ := by
      rw [pow_add, pow_mul, pow_add]
      rfl

/-- Adding zero-weight experts before sharing cannot change the rescaled total. -/
theorem sum_rootUpdate (old current : Finset E) (ho : old ⊆ current)
    (w : E → ℚ) (s : E → ℕ) :
    ∑ e ∈ current, rootUpdate old current w s e = ∑ e ∈ old, (2 : ℚ) ^ s e * w e := by
  change ∑ e ∈ current, fixedShare current (scaledWeight old w s) e = _
  rw [sum_fixedShare, ← Finset.sum_subset ho (fun _ _ hi => scaledWeight_of_notMem hi w s)]
  exact Finset.sum_congr rfl fun _ he => scaledWeight_of_mem he w s

/-- The uniform first trial has unit mass. -/
theorem sum_initialWeight (s : Finset E) (hs : s.Nonempty) : ∑ e ∈ s, initialWeight s e = 1 := by
  calc
    _ = ∑ _e ∈ s, (s.card : ℚ)⁻¹ := Finset.sum_congr rfl fun _ h => ite_eq_left h
    _ = _ := by
      have hn : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
      simp [sum_const, nsmul_eq_mul, hn]

/-- Scaling nonnegative weights preserves nonnegativity everywhere. -/
theorem scaledWeight_nonneg {old : Finset E} {w : E → ℚ} (s : E → ℕ)
    (hw : ∀ e ∈ old, 0 ≤ w e) (e : E) : 0 ≤ scaledWeight old w s e := by
  by_cases he : e ∈ old
  · rw [scaledWeight_of_mem he]
    exact mul_nonneg (by positivity) (hw _ he)
  · simp [he]

/-- Fixed sharing guarantees at least a `(1 / 64) / current.card` fraction of total weight. -/
theorem fixedShare_floor {current : Finset E} {w : E → ℚ} {e : E} (he : e ∈ current)
    (hw : 0 ≤ w e) :
    ((1 / 64 : ℚ) / current.card) * ∑ j ∈ current, w j ≤ fixedShare current w e := by
  rw [fixedShare_of_mem he]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) hw)

/-- Fixed sharing retains at least a `63 / 64` fraction of each expert's scaled weight. -/
theorem fixedShare_retained {current : Finset E} {w : E → ℚ} {e : E} (he : e ∈ current)
    (hw : ∀ j ∈ current, 0 ≤ w j) :
    (1 - (1 / 64 : ℚ)) * w e ≤ fixedShare current w e := by
  rw [fixedShare_of_mem he]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg hw))

/-- Every listed expert has positive weight, including the first time it appears. -/
theorem rootWeights_pos (lists : ℕ → Finset E) (scores : ℕ → E → ℕ)
    (hlists : ∀ t, (lists t).Nonempty) (hgrow : ∀ t, lists t ⊆ lists (t + 1)) (t : ℕ)
    {e : E} (he : e ∈ lists t) : 0 < rootWeights lists scores t e := by
  induction t generalizing e with
  | zero =>
    rw [rootWeights, initialWeight, ite_eq_left he]
    exact inv_pos.mpr (by exact_mod_cast (hlists 0).card_pos)
  | succ t ih =>
    let w := rootWeights lists scores t
    let v := scaledWeight (lists t) w (scores t)
    have hv : ∀ j, 0 ≤ v j := scaledWeight_nonneg _ fun j hj => (ih hj).le
    obtain ⟨i, hi⟩ := hlists t
    have hi' : 0 < v i := by
      dsimp only [v]
      rw [scaledWeight_of_mem hi]
      exact mul_pos (by positivity) (ih hi)
    exact fixedShare_pos he (hv e) (sum_pos' (fun j _ => hv j) ⟨i, hgrow t hi, hi'⟩)

end FixedShare

/-! ## Interval score estimates and bit-size bounds for outer weights -/

section FixedShareScore

open Finset

variable {E : Type*} [DecidableEq E]

/-- Total rational outer weight across the active expert list at trial `t`. -/
@[expose] def rootTotal (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ) : ℚ :=
  ∑ e ∈ lists t, rootWeights lists scores t e

/-- Every outer weight is nonnegative at every trial. -/
theorem rootWeights_nonneg (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ) (e : E) :
    0 ≤ rootWeights lists scores t e := by
  induction t generalizing e with
  | zero =>
    simp only [rootWeights, initialWeight]
    split <;> positivity
  | succ t ih =>
    let v := scaledWeight (lists t) (rootWeights lists scores t) (scores t)
    have hv : ∀ j, 0 ≤ v j := scaledWeight_nonneg _ fun j _ => ih j
    change 0 ≤ fixedShare (lists (t + 1)) v e
    by_cases he : e ∈ lists (t + 1)
    · exact (mul_nonneg (by positivity) (sum_nonneg fun j _ => hv j)).trans
        (fixedShare_floor he (hv e))
    · simp [he]

/-- Positivity of outer weights through round `t` requires nonemptiness and monotonicity only up
to round `t`. -/
theorem rootWeights_pos_through (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ)
    (hn : ∀ k ≤ t, (lists k).Nonempty) (hg : ∀ k < t, lists k ⊆ lists (k + 1))
    {e : E} (he : e ∈ lists t) : 0 < rootWeights lists scores t e := by
  induction t generalizing e with
  | zero =>
    rw [rootWeights, initialWeight, ite_eq_left he]
    exact inv_pos.mpr (by exact_mod_cast (hn 0 le_rfl).card_pos)
  | succ t ih =>
    let w := rootWeights lists scores t
    let v := scaledWeight (lists t) w (scores t)
    have hv : ∀ j, 0 ≤ v j := scaledWeight_nonneg _ fun j _ => rootWeights_nonneg _ _ _ j
    obtain ⟨i, hi⟩ := hn t (Nat.le_succ _)
    have hi' : 0 < v i := by
      dsimp only [v]
      rw [scaledWeight_of_mem hi]
      exact mul_pos (by positivity)
        (ih (fun k hk => hn _ (by omega)) (fun k hk => hg _ (by omega)) hi)
    exact fixedShare_pos he (hv e)
      (sum_pos' (fun j _ => hv j) ⟨i, hg t (Nat.lt_succ_self t) hi, hi'⟩)

/-- The total outer weight is strictly positive through round `t`. -/
theorem rootTotal_pos_through (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ)
    (hn : ∀ k ≤ t, (lists k).Nonempty) (hg : ∀ k < t, lists k ⊆ lists (k + 1)) :
    0 < rootTotal lists scores t :=
  sum_pos (fun _ he => rootWeights_pos_through _ _ t hn hg he) (hn t le_rfl)

/-- The total outer weight at round `t + 1` equals the score-scaled total from round `t`. -/
theorem rootTotal_succ_scaled (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ)
    (hg : lists t ⊆ lists (t + 1)) :
    rootTotal lists scores (t + 1) =
      ∑ e ∈ lists t, (2 : ℚ) ^ scores t e * rootWeights lists scores t e :=
  sum_rootUpdate _ _ hg _ _

/-- Each listed expert's weight is at most the total outer weight. -/
theorem rootWeights_le_total (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ)
    {e : E} (he : e ∈ lists t) : rootWeights lists scores t e ≤ rootTotal lists scores t :=
  single_le_sum (fun j _ => rootWeights_nonneg _ _ _ j) he

/-- The entrant's share bound also holds for the initial uniform trial. -/
theorem rootWeights_starting_share (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t M : ℕ)
    {e : E} (he : e ∈ lists t) (hM : (lists t).card ≤ M) :
    ((1 / 64 : ℚ) / M) * rootTotal lists scores t ≤ rootWeights lists scores t e := by
  have hc : 0 < (lists t).card := card_pos.mpr ⟨e, he⟩
  have hcq : (0 : ℚ) < (lists t).card := by exact_mod_cast hc
  have hMq : ((lists t).card : ℚ) ≤ M := by exact_mod_cast hM
  have hfrac : (1 / 64 : ℚ) / M ≤ (1 / 64 : ℚ) / (lists t).card :=
    div_le_div_of_nonneg_left (by norm_num) hcq hMq
  cases t with
  | zero =>
    rw [rootTotal,
      show (∑ i ∈ lists 0, rootWeights lists scores 0 i) = 1 from sum_initialWeight _ ⟨_, he⟩,
      mul_one, rootWeights, initialWeight, ite_eq_left he, ← one_div]
    exact hfrac.trans (div_le_div_of_nonneg_right (by norm_num) hcq.le)
  | succ t =>
    let v := scaledWeight (lists t) (rootWeights lists scores t) (scores t)
    have hv : ∀ j, 0 ≤ v j := scaledWeight_nonneg _ fun j _ => rootWeights_nonneg _ _ _ j
    have hT : rootTotal lists scores (t + 1) = ∑ j ∈ lists (t + 1), v j := sum_fixedShare _ _
    rw [hT]
    exact (mul_le_mul_of_nonneg_right hfrac (sum_nonneg fun j _ => hv j)).trans
      (fixedShare_floor he (hv e))

/-- A persistent expert retains at least `63 / 64` of its score-multiplied weight at round
`t + 1`. -/
theorem rootWeights_keep (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ) {e : E}
    (he : e ∈ lists t) (he' : e ∈ lists (t + 1)) :
    (1 - 1 / 64) * (rootWeights lists scores t e * (2 : ℚ) ^ scores t e) ≤
      rootWeights lists scores (t + 1) e := by
  let v := scaledWeight (lists t) (rootWeights lists scores t) (scores t)
  have hv : ∀ j, 0 ≤ v j := scaledWeight_nonneg _ fun j _ => rootWeights_nonneg _ _ _ j
  have h := fixedShare_retained he' fun j _ => hv j
  change (1 - 1 / 64) * v e ≤ rootWeights lists scores (t + 1) e at h
  simpa only [v, scaledWeight_of_mem he, mul_comm (rootWeights lists scores t e)] using h

/-- Charges to a persistent expert on an arbitrary contiguous interval. Nonemptiness
and persistence of the lists are needed only through the last update under consideration. -/
theorem rootWeights_interval_score_bound (lists : ℕ → Finset E) (scores : ℕ → E → ℕ)
    (a n M : ℕ) (e : E) {τ : ℝ}
    (hn : ∀ k ≤ a + n, (lists k).Nonempty) (hg : ∀ k < a + n, lists k ⊆ lists (k + 1))
    (he : e ∈ lists a) (hM : (lists a).card ≤ M)
    (hmoment : ∀ i < n,
      (∑ j ∈ lists (a + i), (rootWeights lists scores (a + i) j : ℝ) * (2 : ℝ) ^ scores (a + i) j)
        ≤ (2 : ℝ) ^ τ * (rootTotal lists scores (a + i) : ℝ)) :
    ∑ i ∈ range n, (scores (a + i) e : ℝ) ≤
      (τ + Real.logb 2 (1 / (1 - (1 / 64 : ℝ)))) * n + Real.logb 2 ((M : ℝ) / (1 / 64 : ℝ)) := by
  have hmem (i : ℕ) (hi : i ≤ n) : e ∈ lists (a + i) := by
    induction i with
    | zero => simpa using he
    | succ i ih => exact hg (a + i) (by omega) (ih (by omega))
  let time (i : ℕ) := a + min i n
  have htime (i : ℕ) : time i ≤ a + n := Nat.add_le_add_left (min_le_right _ _) _
  have hMe : 0 < M := lt_of_lt_of_le (card_pos.mpr ⟨_, he⟩) hM
  apply interval_score_bound n (fun i => scores (a + i) e)
    (fun i => (rootWeights lists scores (time i) e : ℝ))
    (fun i => (rootTotal lists scores (time i) : ℝ)) (by norm_num) (by norm_num)
    (by exact_mod_cast hMe)
  · intro i
    exact_mod_cast rootWeights_pos_through lists scores (time i)
      (fun k hk => hn _ (hk.trans (htime _))) (fun k hk => hg _ (hk.trans_le (htime _)))
      (hmem (min i n) (min_le_right ..))
  · intro i
    exact_mod_cast rootTotal_pos_through lists scores (time i)
      (fun k hk => hn _ (hk.trans (htime _))) (fun k hk => hg _ (hk.trans_le (htime _)))
  · have h := (Rat.cast_le (K := ℝ)).mpr (rootWeights_starting_share lists scores a M he hM)
    push_cast at h
    simpa only [time, Nat.zero_min, Nat.add_zero] using h
  · simpa only [time, min_self] using
      (Rat.cast_le (K := ℝ)).mpr (rootWeights_le_total lists scores (a + n) (hmem n le_rfl))
  · intro i hi
    have h := (Rat.cast_le (K := ℝ)).mpr
      (rootWeights_keep lists scores (a + i) (hmem i hi.le) (hmem (i + 1) hi))
    push_cast at h
    simpa only [time, min_eq_left (Nat.le_of_lt hi), min_eq_left (Nat.succ_le_of_lt hi),
      Nat.add_assoc] using h
  · intro i hi
    simp only [time, min_eq_left (Nat.le_of_lt hi), min_eq_left (Nat.succ_le_of_lt hi)]
    rw [show a + (i + 1) = a + i + 1 by omega,
      rootTotal_succ_scaled lists scores (a + i) (hg _ (by omega))]
    push_cast
    simpa only [mul_comm (rootWeights lists scores (a + i) _ : ℝ)] using hmoment i hi

/-- Per-round moment bounds compose to an exponential upper bound `(2 : ℝ) ^ (τ * t)` on the
total outer weight at round `t`. -/
theorem rootTotal_le_rpow (lists : ℕ → Finset E) (scores : ℕ → E → ℕ) (t : ℕ) {τ : ℝ}
    (h0 : (lists 0).Nonempty) (hg : ∀ i < t, lists i ⊆ lists (i + 1))
    (hmoment : ∀ i < t, (∑ e ∈ lists i, (rootWeights lists scores i e : ℝ) * (2 : ℝ) ^ scores i e)
      ≤ (2 : ℝ) ^ τ * (rootTotal lists scores i : ℝ)) :
    (rootTotal lists scores t : ℝ) ≤ (2 : ℝ) ^ (τ * t) := by
  induction t with
  | zero =>
    rw [show rootTotal lists scores 0 = 1 from sum_initialWeight _ h0]
    simp
  | succ t ih =>
    have hprev := ih (fun i hi => hg _ (by omega)) (fun i hi => hmoment _ (by omega))
    calc
      _ ≤ (2 : ℝ) ^ τ * (rootTotal lists scores t : ℝ) := by
        rw [rootTotal_succ_scaled lists scores t (hg _ (by omega))]
        push_cast
        simpa only [mul_comm (rootWeights lists scores t _ : ℝ)] using
          hmoment t (Nat.lt_succ_self _)
      _ ≤ (2 : ℝ) ^ τ * 2 ^ (τ * t) := mul_le_mul_of_nonneg_left hprev (by positivity)
      _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring

/-- `outerDenominator m t` is strictly positive whenever all list sizes through round `t` are
positive. -/
theorem outerDenominator_pos (m : ℕ → ℕ) (t : ℕ) (hm : ∀ i ≤ t, 0 < m i) :
    0 < outerDenominator m t := by
  induction t with
  | zero => exact hm _ le_rfl
  | succ t ih =>
    exact Nat.mul_pos (Nat.mul_pos (ih fun i hi => hm _ (by omega)) (by decide)) (hm _ le_rfl)

/-- Bounds for both integers in the reduced encoding of an actual incoming expert weight. -/
theorem rootWeights_encoding_bounds (lists : ℕ → Finset E) (scores : ℕ → E → ℕ)
    (b t : ℕ) (e : E) {τ : ℝ} (hτ : τ ≤ 1)
    (hn : ∀ i ≤ t, (lists i).Nonempty) (hg : ∀ i < t, lists i ⊆ lists (i + 1))
    (hcap : ∀ i ≤ t, (lists i).card ≤ 2 ^ b) (he : e ∈ lists t)
    (hmoment : ∀ i < t, (∑ j ∈ lists i, (rootWeights lists scores i j : ℝ) * (2 : ℝ) ^ scores i j)
      ≤ (2 : ℝ) ^ τ * (rootTotal lists scores i : ℝ)) :
    (rootWeights lists scores t e).den ≤ 2 ^ (b + (6 + b) * t) ∧
    (rootWeights lists scores t e).num.natAbs ≤ 2 ^ (t + b + (6 + b) * t) := by
  let D := outerDenominator (fun i => (lists i).card) t
  have hD : 0 < D := outerDenominator_pos _ _ fun i hi => (hn _ hi).card_pos
  have hDb : D ≤ 2 ^ (b + (6 + b) * t) := outerDenominator_le_two_pow _ _ _ hcap
  have hDd := rootWeights_den_dvd lists scores t e
  have hT := rootTotal_le_rpow lists scores t (hn _ (Nat.zero_le _)) hg hmoment
  have hpow : (2 : ℝ) ^ (τ * t) ≤ 2 ^ (t : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa using mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg t : (0 : ℝ) ≤ t))
  rw [Real.rpow_natCast] at hpow
  have hq : (rootWeights lists scores t e : ℝ) ≤ (2 : ℝ) ^ t :=
    ((Rat.cast_le (K := ℝ)).mpr (rootWeights_le_total lists scores t he)).trans (hT.trans hpow)
  have hq' : |rootWeights lists scores t e| ≤ ((2 ^ t : ℕ) : ℚ) := by
    rw [abs_of_nonneg (rootWeights_nonneg ..)]
    exact_mod_cast hq
  have hnum := Moment.rat_num_abs_le_of_den_dvd _ (2 ^ t) D hD hq' hDd
  refine ⟨(Nat.le_of_dvd hD hDd).trans hDb, hnum.trans ?_⟩
  rw [Nat.add_assoc, pow_add]
  exact Nat.mul_le_mul_left _ hDb

end FixedShareScore

/-! ## Executable outer fixed-share schedule -/

/-- Persistent outer state of the expert population, materialized weights, and probe log. -/
structure Population (N : ℕ) where
  /-- Public list of experts accumulated in stable append-only identifier order. -/
  experts : List (Expert N)
  /-- Materialized rational outer weights indexed by expert position. -/
  weights : Vector ℚ experts.length
  /-- Every materialized expert weight is nonnegative. -/
  nonnegative : ∀ i : Fin experts.length, 0 ≤ weights[i]
  /-- Chronological history of recorded probe observations. -/
  probes : List (Probe N)

/-- Public output of one outer trial: root prices, integer expert scores, and new probes. -/
structure RoundResult (N : ℕ) where
  /-- Root price vector returned by the trial. -/
  prices : Fin N → ℚ
  /-- Nonnegative integer scores indexed by permanent expert identifier. -/
  scores : ℕ → ℕ
  /-- Probe observations recorded during this trial. -/
  observations : List (Probe N)

namespace Population

open Finset

variable {N : ℕ}

/-- Finite set of valid permanent expert identifiers currently in the population. -/
@[expose] def ids (p : Population N) : Finset ℕ := range p.experts.length

/-- Numeric IDs outside a materialized weight vector have weight zero. -/
@[expose] def lookup {n : ℕ} (v : Vector ℚ n) (j : ℕ) : ℚ :=
  if h : j < n then v[j] else 0

/-- Total-domain rational weight function backed by `p.weights`. -/
@[expose] def weight (p : Population N) : ℕ → ℚ := lookup p.weights

/-- Initialize the population with uniform weights on the empty-history candidate list. -/
@[expose] def start (candidates : List (Probe N) → List (Expert N)) : Population N :=
  let first := candidates []
  ⟨first, Vector.replicate first.length (first.length : ℚ)⁻¹,
    fun _ => by simp [inv_nonneg], []⟩

/-- The initial population weight function agrees with `initialWeight`. -/
theorem start_weight (candidates : List (Probe N) → List (Expert N)) :
    (start candidates).weight = initialWeight (start candidates).ids := by
  funext j
  simp [weight, lookup, start, ids, initialWeight]

/-- Materialize the score-multiplied weight vector of the current generation. -/
@[expose] def scaled (p : Population N) (out : RoundResult N) : Vector ℚ p.experts.length :=
  Vector.ofFn fun e : Fin p.experts.length => 2 ^ out.scores e * p.weights[e]

/-- Looking up in `p.scaled out` coincides with `scaledWeight`. -/
theorem lookup_scaled (p : Population N) (out : RoundResult N) (j : ℕ) :
    lookup (p.scaled out) j = scaledWeight p.ids p.weight out.scores j := by
  by_cases h : j < p.experts.length <;> simp [lookup, scaledWeight, ids, scaled, weight, h]

/-- Materialize the scaled weight vector and its total once, then build all next weights.
The preceding generation is never recomputed when a later trial looks up an expert. -/
@[expose] def advanceVector (p : Population N) (out : RoundResult N) (size : ℕ) : Vector ℚ size :=
  let v := p.scaled out
  let total := ∑ j ∈ range size, lookup v j
  let share := ((1 / 64 : ℚ) / size) * total
  Vector.ofFn fun i : Fin size => (1 - 1 / 64) * lookup v i + share

/-- Looking up in `p.advanceVector out size` coincides with `rootUpdate`. -/
theorem advanceVector_eq (p : Population N) (out : RoundResult N) (size i : ℕ) :
    lookup (p.advanceVector out size) i = rootUpdate p.ids (range size) p.weight out.scores i := by
  by_cases hi : i < size
  · simp [lookup, advanceVector, rootUpdate, fixedShare, hi, ← lookup_scaled]
  · simp [lookup, rootUpdate, fixedShare, hi]

/-- Every entry of `p.advanceVector out size` is nonnegative. -/
theorem advanceVector_nonneg (p : Population N) (out : RoundResult N) (size : ℕ)
    (i : Fin size) : 0 ≤ (p.advanceVector out size)[i] := by
  have hs (j : ℕ) : 0 ≤ lookup (p.scaled out) j := by
    by_cases h : j < p.experts.length
    · simp only [lookup, h, dite_true, scaled, Vector.getElem_ofFn]
      exact mul_nonneg (by positivity) (p.nonnegative ⟨j, h⟩)
    · simp [lookup, h]
  have hval : (p.advanceVector out size)[i] =
      rootUpdate p.ids (range size) p.weight out.scores i := by
    simpa [lookup, i.isLt] using p.advanceVector_eq out size i.val
  rw [hval, rootUpdate, fixedShare, ite_eq_left (mem_range.mpr i.isLt)]
  have hz (j : ℕ) : 0 ≤ scaledWeight p.ids p.weight out.scores j := by
    rw [← p.lookup_scaled out j]
    exact hs j
  exact add_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 1 - 1 / 64) (hz i))
    (mul_nonneg (by positivity) (sum_nonneg fun j _ => hz j))

/-- The new expert IDs are appended without reusing the identifiers of old experts. -/
@[expose] def advance (candidates : List (Probe N) → List (Expert N)) (p : Population N)
    (result : RoundResult N) : Population N :=
  let history := p.probes ++ result.observations
  let experts := p.experts ++ candidates history
  ⟨experts, p.advanceVector result experts.length,
    p.advanceVector_nonneg result experts.length, history⟩

/-- Advancing a population updates its total weight function by `rootUpdate`. -/
theorem advance_weight (candidates : List (Probe N) → List (Expert N))
    (p : Population N) (out : RoundResult N) :
    (advance candidates p out).weight =
      rootUpdate p.ids (advance candidates p out).ids p.weight out.scores :=
  funext (p.advanceVector_eq out _)

/-- Advancing a population monotonically enlarges its identifier set. -/
theorem ids_advance (candidates : List (Probe N) → List (Expert N)) (p : Population N)
    (out : RoundResult N) : p.ids ⊆ (advance candidates p out).ids := by
  intro i hi
  simpa [ids, advance] using Nat.lt_of_lt_of_le (Finset.mem_range.mp hi)
    (Nat.le_add_right p.experts.length (candidates (p.probes ++ out.observations)).length)

/-- Total mass after advancing equals the score-scaled total mass before advancing. -/
theorem advance_preserves_weight (candidates : List (Probe N) → List (Expert N))
    (p : Population N) (out : RoundResult N) :
    ∑ i ∈ (advance candidates p out).ids, (advance candidates p out).weight i =
      ∑ i ∈ p.ids, 2 ^ out.scores i * p.weight i := by
  rw [advance_weight]
  exact sum_rootUpdate _ _ (ids_advance candidates p out) _ _

/-- When the initial candidate list is nonempty, the starting population has total mass `1`. -/
theorem start_weight_total (candidates : List (Probe N) → List (Expert N))
    (h : (candidates []).length ≠ 0) :
    ∑ e ∈ (start candidates).ids, (start candidates).weight e = 1 := by
  rw [start_weight]
  exact sum_initialWeight _ ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero h)⟩

end Population

section Schedule

variable {N R : ℕ} {anchor : Fin N}
variable (candidates : List (Probe N) → List (Expert N))
variable (trial : Population N → Computation N (RoundResult N))

/-- The entire sequence, as rational trial outputs. The result type carries its exact length. -/
@[expose] def trialLoop : (T : ℕ) → Population N → Computation N (Fin T → RoundResult N)
  | 0, _ => .pure Fin.elim0
  | t + 1, p => (trial p).bind fun out =>
      (trialLoop t (p.advance candidates out)).map
        fun tail => Fin.cons (α := fun _ : Fin (t + 1) => RoundResult N) out tail

/-- Each logged trial was actually executed with the predecessor's own history and weights. -/
@[expose] def ValidRun (h : Hidden N R anchor) :
    (T : ℕ) → Population N → (Fin T → RoundResult N) → Prop
  | 0, _, _ => True
  | t + 1, p, out =>
    Computation.Reaches h (trial p) (out 0) ∧
      ValidRun h t (p.advance candidates (out 0)) (Fin.tail out)

/-- Reachable transcripts of `trialLoop` are precisely those satisfying `ValidRun`. -/
theorem reaches_trialLoop_iff (h : Hidden N R anchor) (T : ℕ) (p : Population N)
    (out : Fin T → RoundResult N) :
    Computation.Reaches h (trialLoop candidates trial T p) out ↔
      ValidRun candidates trial h T p out := by
  induction T generalizing p with
  | zero =>
    constructor
    · exact fun _ => True.intro
    · intro _
      have h0 : out = Fin.elim0 := funext fun i => i.elim0
      rw [h0]
      exact .pure _
  | succ t ih =>
    rw [trialLoop, Computation.reaches_bind_iff]
    constructor
    · rintro ⟨a, ha, rest⟩
      obtain ⟨tail, htail, rfl⟩ := (Computation.reaches_map_iff ..).mp rest
      simp only [ValidRun, Fin.cons_zero, Fin.tail_cons]
      exact ⟨ha, (ih _ _).mp htail⟩
    · rintro ⟨hhead, htail⟩
      refine ⟨out 0, hhead, (Computation.reaches_map_iff ..).mpr ?_⟩
      exact ⟨Fin.tail out, (ih _ _).mpr htail, Fin.cons_self_tail out⟩

/-- Query height of `trialLoop` across `T` rounds is at most `T * K` when each trial costs at
most `K`. -/
theorem trialLoop_height (K : ℕ) (hcost : ∀ p, (trial p).height ≤ K)
    (T : ℕ) (p : Population N) : (trialLoop candidates trial T p).height ≤ T * K := by
  induction T generalizing p with
  | zero => simp [trialLoop, Computation.height]
  | succ t ih =>
    simp only [trialLoop]
    apply le_trans (Computation.height_bind_le _ _ (t * K) (fun _ => by
      rw [Computation.height_map]
      exact ih _))
    rw [Nat.succ_mul]
    have := hcost p
    omega

/-- Return the strict majority of signs of actual root prices at the supplied anchor. -/
@[expose] def trialStrategy (T : ℕ) (anchor : Fin N) : Tree N :=
  ((trialLoop candidates trial T (Population.start candidates)).map
    fun out => priceMajority fun i => (out i).prices anchor).toTree

/-- Worst-case query height of `trialStrategy` across `T` rounds. -/
theorem trialStrategy_height (T : ℕ) (K : ℕ) (hcost : ∀ p, (trial p).height ≤ K)
    (anchor : Fin N) : (trialStrategy candidates trial T anchor).height ≤ T * K := by
  simpa [trialStrategy] using
    trialLoop_height candidates trial K hcost T (Population.start candidates)

/-- `trialStrategy` is correct whenever every valid run produces the true majority vote. -/
theorem trialStrategy_correct_of_runs (T : ℕ) (h : Hidden N R anchor)
    (hcorrect : ∀ out, ValidRun candidates trial h T (Population.start candidates) out →
      priceMajority (fun i => (out i).prices anchor) = h.positive) :
    Tree.Correct h (trialStrategy candidates trial T anchor) := by
  intro answer ha
  obtain ⟨out, hrun, rfl⟩ := (Computation.reaches_map_iff ..).mp
    ((Computation.reaches_toTree_iff ..).mp ha)
  exact hcorrect out ((reaches_trialLoop_iff ..).mp hrun)

/-- The exact population before the `t`-th trial of a fixed transcript. This function
also permits extending a finite transcript arbitrarily after its actual end. -/
@[expose] def replay (p : Population N) (out : ℕ → RoundResult N) : ℕ → Population N
  | 0 => p
  | t + 1 => (replay p out t).advance candidates (out t)

/-- Shifting `replay` by one step advances the starting population and shifts the transcript. -/
theorem replay_succ_first (p : Population N) (out : ℕ → RoundResult N) (t : ℕ) :
    replay candidates p out (t + 1) =
      replay candidates (p.advance candidates (out 0)) (fun k => out (k + 1)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [replay]
    rw [← ih]
    rfl

/-- `ValidRun` on a prefix of length `T` is equivalent to stepwise reachability along `replay`. -/
theorem validRun_iff_steps (h : Hidden N R anchor) (T : ℕ) (p : Population N)
    (out : ℕ → RoundResult N) :
    ValidRun candidates trial h T p (fun i => out i.val) ↔
      ∀ t < T, Computation.Reaches h (trial (replay candidates p out t)) (out t) := by
  induction T generalizing p out with
  | zero => simp [ValidRun]
  | succ T ih =>
    constructor
    · rintro ⟨head, tail⟩ t ht
      cases t with
      | zero => exact head
      | succ t =>
        rw [replay_succ_first]
        exact (ih _ (fun j => out (j + 1))).mp tail t (by omega)
    · intro hh
      refine ⟨hh 0 (by omega), (ih _ (fun j => out (j + 1))).mpr ?_⟩
      intro t ht
      exact replay_succ_first candidates p out t ▸ hh (t + 1) (by omega)

/-- The replayed population weights match the abstract `rootWeights` sequence at every round. -/
theorem replay_weight_eq (out : ℕ → RoundResult N) (t : ℕ) :
    (replay candidates (Population.start candidates) out t).weight =
      rootWeights (fun j => (replay candidates (Population.start candidates) out j).ids)
        (fun j => (out j).scores) t := by
  induction t with
  | zero => exact Population.start_weight _
  | succ t ih =>
    rw [rootWeights, ← ih, replay, Population.advance_weight]

/-- Replayed identifier sets grow monotonically at every round. -/
theorem replay_ids_grow (p : Population N) (out : ℕ → RoundResult N) (t : ℕ) :
    (replay candidates p out t).ids ⊆ (replay candidates p out (t + 1)).ids :=
  Population.ids_advance candidates _ _

/-- All component leaf logs are retained, in the chronological order of the trials. -/
@[expose] def seenProbes (out : ℕ → RoundResult N) : ℕ → List (Probe N)
  | 0 => []
  | t + 1 => seenProbes out t ++ (out t).observations

/-- The replayed probe log at round `t` equals `seenProbes out t`. -/
theorem replay_probes (out : ℕ → RoundResult N) (t : ℕ) :
    (replay candidates (Population.start candidates) out t).probes = seenProbes out t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [replay, Population.advance, seenProbes, ih]

/-- The list includes exactly the candidate batches generated at times `0, ..., t`. -/
@[expose] def expectedEntries (out : ℕ → RoundResult N) : ℕ → List (Expert N)
  | 0 => candidates []
  | t + 1 => expectedEntries out t ++ candidates (seenProbes out (t + 1))

/-- The replayed expert list at round `t` equals `expectedEntries candidates out t`. -/
theorem replay_entries (out : ℕ → RoundResult N) (t : ℕ) :
    (replay candidates (Population.start candidates) out t).experts =
      expectedEntries candidates out t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [replay, Population.advance, expectedEntries, ih, replay_probes, seenProbes]

end Schedule

/-! ## Persistent identifiers, compact skeleton packing, and public expert pool -/

namespace Learning

/-! ### Append-only expert catalogue -/

namespace Catalog

/-- All additions in the first `t` trials, in their generation order. -/
@[expose] def entries {α : Type*} (batch : ℕ → List α) : ℕ → List α
  | 0 => []
  | t + 1 => entries batch t ++ batch t

/-- The catalogue length after `t` rounds equals the sum of batch lengths. -/
theorem length_entries {α : Type*} (batch : ℕ → List α) (t : ℕ) :
    (entries batch t).length = ∑ i ∈ Finset.range t, (batch i).length := by
  induction t with
  | zero => simp [entries]
  | succ t ih => simp [entries, Finset.sum_range_succ, ih]

/-- Catalogue length grows monotonically with the trial count. -/
theorem length_mono {α : Type*} (batch : ℕ → List α) :
    Monotone fun n => (entries batch n).length := by
  apply monotone_nat_of_le_succ
  intro n
  simp [entries]

/-- The actual natural-number index that the newly appended entry receives. -/
@[expose] def freshId {α : Type*} (batch : ℕ → List α) (t : ℕ) (j : Fin (batch t).length) : ℕ :=
  (entries batch t).length + j.val

/-- Every fresh identifier from round `t` lies within the length after round `t + 1`. -/
theorem fresh_lt_length {α : Type*} (batch : ℕ → List α) (t : ℕ) (j : Fin (batch t).length) :
    freshId batch t j < (entries batch (t + 1)).length := by
  simp [freshId, entries]

/-- Appending later batches never alters earlier catalogue lookups. -/
theorem stable_lookup {α : Type*} (batch : ℕ → List α) {s t i : ℕ} (hst : s ≤ t)
    (hi : i < (entries batch s).length) : (entries batch t)[i]? = (entries batch s)[i]? := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    rw [entries, List.getElem?_append_left (hi.trans_le (length_mono _ hst)), ih]

/-- Looking up `freshId batch s j` at any later round `t > s` returns `some (batch s)[j.val]`. -/
theorem fresh_lookup {α : Type*} (batch : ℕ → List α) {s t : ℕ} (hst : s < t)
    (j : Fin (batch s).length) : (entries batch t)[freshId batch s j]? = some (batch s)[j.val] := by
  rw [stable_lookup batch hst (fresh_lt_length batch s j), entries, freshId,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem j.isLt]

/-- Fresh identifiers within a single batch are distinct. -/
theorem freshId_injective {α : Type*} (batch : ℕ → List α) (s : ℕ) :
    Function.Injective (freshId batch s) := by
  intro i j hij
  exact Fin.ext <| Nat.add_left_cancel hij

/-- Fresh identifiers from strictly earlier batches are strictly smaller than later ones. -/
theorem freshId_order {α : Type*} (batch : ℕ → List α) {s t : ℕ} (hst : s < t)
    (i : Fin (batch s).length) (j : Fin (batch t).length) :
    freshId batch s i < freshId batch t j :=
  (fresh_lt_length batch s i).trans_le ((length_mono batch hst).trans (Nat.le_add_right ..))

/-- Uniform upper bound on `(entries batch t).length` when each batch has size at most `bound`. -/
theorem entries_size_bound {α : Type*} (batch : ℕ → List α) (t bound : ℕ)
    (hb : ∀ i < t, (batch i).length ≤ bound) : (entries batch t).length ≤ t * bound := by
  rw [length_entries]
  calc
    _ ≤ ∑ _ ∈ Finset.range t, bound :=
      Finset.sum_le_sum fun i hi => hb i (Finset.mem_range.mp hi)
    _ = _ := by simp

end Catalog

/-! ### Compact coordinate packing for skeleton sources -/

namespace Compact

variable {N : ℕ}

/-- Compact coordinate index for skeleton `s`, with `0` reserved for the dummy variable. -/
abbrev Coord (s : Skeleton N) := Fin (s.sources.card + 1)

/-- Map a root coordinate `i : Fin N` to its compact source index, or `0` if outside `s.sources`. -/
@[expose] def index (s : Skeleton N) (i : Fin N) : Coord s :=
  if hi : i ∈ s.sources then ((s.sources.orderIsoOfFin rfl).symm ⟨i, hi⟩).succ else 0

/-- Restrict a full vector `Fin N → K` onto `Coord s` with `0` at the dummy coordinate. -/
@[expose] def pack {K : Type*} [Zero K] (s : Skeleton N) (raw : Fin N → K) : Coord s → K :=
  Fin.cases 0 fun i => raw (s.sources.orderIsoOfFin rfl i)

/-- Expand a compact vector `Coord s → K` back to `Fin N → K`, filling non-sources with `1`. -/
@[expose] def unpack {K : Type*} [One K] (s : Skeleton N) (v : Coord s → K) (i : Fin N) : K :=
  if i ∈ s.sources then v (index s i) else 1

/-- `pack` places zero at the dummy coordinate `0`. -/
@[simp, scoped grind =]
theorem pack_zero {K : Type*} [Zero K] (s : Skeleton N) (raw : Fin N → K) :
    pack s raw 0 = 0 := rfl

/-- Every coordinate in `s.sources` maps to a nonzero compact index. -/
theorem index_ne_zero (s : Skeleton N) {i : Fin N} (hi : i ∈ s.sources) :
    index s i ≠ 0 := by simp [index, hi]

/-- Reading a packed vector at `index s i` recovers `raw i` on `s.sources`. -/
theorem pack_index {K : Type*} [Zero K] (s : Skeleton N) (raw : Fin N → K)
    {i : Fin N} (hi : i ∈ s.sources) : pack s raw (index s i) = raw i := by
  rw [index, dite_eq_left hi]
  change raw ((s.sources.orderIsoOfFin rfl) ((s.sources.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val = _
  rw [OrderIso.apply_symm_apply]

/-- Reading an unpacked vector on `s.sources` looks up `index s i`. -/
theorem unpack_index {K : Type*} [One K] (s : Skeleton N) (v : Coord s → K)
    {i : Fin N} (hi : i ∈ s.sources) : unpack s v i = v (index s i) := by simp [unpack, hi]

/-- Unpacking after packing agrees with `raw` on every source coordinate of `s`. -/
theorem unpack_pack {K : Type*} [Zero K] [One K] (s : Skeleton N) (raw : Fin N → K)
    {i : Fin N} (hi : i ∈ s.sources) : unpack s (pack s raw) i = raw i := by
  rw [unpack_index s _ hi, pack_index s _ hi]

/-- Packing after unpacking is the identity on dummy-normalized compact vectors. -/
theorem pack_unpack {K : Type*} [Zero K] [One K] (s : Skeleton N) (v : Coord s → K)
    (hz : v 0 = 0) : pack s (unpack s v) = v := by
  funext i
  refine Fin.cases (by simpa only [pack_zero] using hz.symm) (fun j => ?_) i
  let e := s.sources.orderIsoOfFin rfl
  change unpack s v (e j).val = v j.succ
  rw [unpack_index s _ (e j).property, index, dite_eq_left (e j).property]
  change v (e.symm (e j)).succ = v j.succ
  rw [e.symm_apply_apply]

/-- Packing an integer priority vector in `[1, R + 1]` satisfies the compact anchored box. -/
theorem pack_int_box (s : Skeleton N) (R : ℕ) (P : Fin N → ℤ)
    (hP : ∀ i, 1 ≤ P i ∧ P i ≤ (R : ℤ) + 1) (i : Coord s) :
    boxLower 0 i ≤ pack s P i ∧ pack s P i ≤ boxUpper R 0 i := by
  refine Fin.cases (by simp [boxLower, boxUpper]) (fun j => ?_) i
  simpa [boxLower, boxUpper, pack] using hP (s.sources.orderIsoOfFin rfl j)

/-- Unpacking a rational vector in the compact anchored box stays in `[1, R + 1]`. -/
theorem unpack_box (s : Skeleton N) (R : ℕ) (v : Coord s → ℚ)
    (hv : ∀ i, (boxLower 0 i : ℚ) ≤ v i ∧ v i ≤ (boxUpper R 0 i : ℚ)) (i : Fin N) :
    1 ≤ unpack s v i ∧ unpack s v i ≤ (R : ℚ) + 1 := by
  by_cases hi : i ∈ s.sources
  · rw [unpack_index s _ hi]
    simpa [boxLower, boxUpper, index_ne_zero s hi] using hv (index s i)
  · simp [unpack, hi]

/-- Every skeleton has at most `66` compact coordinates (dummy plus at most `65` sources). -/
theorem coord_card_le (s : Skeleton N) : Fintype.card (Coord s) ≤ 66 := by
  simpa only [Fintype.card_fin] using Nat.succ_le_succ s.card_sources_le

/-- Compact coordinate indices fit in at most `7` bits. -/
theorem coordinate_bits (s : Skeleton N) (i : Coord s) : i.val.size ≤ 7 := by
  apply Nat.size_le.mpr
  have hc := s.card_sources_le
  have hi := i.isLt
  change i.val < s.sources.card + 1 at hi
  omega

/-- Original root coordinates fit in at most `N.size` bits. -/
theorem original_bits (i : Fin N) : i.val.size ≤ N.size := Nat.size_le_size i.isLt.le

/-- Two compact variables encode an observed feature, using the dummy for a unary feature. -/
@[expose] def endpoints (s : Skeleton N) (f : Feature N) : Coord s × Coord s :=
  (index s f.1, (f.2.map (index s)).getD 0)

/-- Predicate stating that every coordinate referenced by feature `f` belongs to `s.sources`. -/
@[expose] def Supported (s : Skeleton N) (f : Feature N) : Prop :=
  f.1 ∈ s.sources ∧ ∀ i, f.2 = some i → i ∈ s.sources

private theorem origin_supported (s : Skeleton N) (j : Fin 64) : s.origin j ∈ s.sources :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private theorem pivot_supported (s : Skeleton N) {p : (k : Fin s.level) × States.Mass.Vertex N k}
    (hp : s.pivot = some p) : rootVertex N p.1 p.2 ∈ s.sources :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [hp]))

private theorem outside_supported (s : Skeleton N) (history : History N)
    (y : States.Mass.Vertex N s.level → ℚ) (j : Fin 64) :
    Supported s (s.outsideTest history y j).feature := by
  cases hp : s.pivot with
  | none => simp [Skeleton.outsideTest, hp, Supported, origin_supported]
  | some p =>
    rcases p with ⟨_, _⟩
    simp [Skeleton.outsideTest, hp, Supported, origin_supported, pivot_supported s hp]

private theorem pair_supported (s : Skeleton N) (y : States.Mass.Vertex N s.level → ℚ)
    (j j' : Fin 64) : Supported s (s.pairTest y j j').feature := by
  simp [Skeleton.pairTest, Supported, origin_supported]

/-- Every comparison test emitted by `s.testsAt` is supported on `s.sources`. -/
theorem test_supported (s : Skeleton N) (probes : List (Probe N)) (t : Test N)
    (ht : t ∈ probes.flatMap s.testsAt) : Supported s t.feature := by
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp ht
  unfold Skeleton.testsAt at hp
  split at hp
  · obtain ⟨xs, hxs, ht'⟩ := List.mem_flatten.mp hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hxs
    rcases List.mem_cons.mp ht' with rfl | hm
    · exact outside_supported _ _ _ _
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hm
      exact pair_supported _ _ _ _
  · simp at hp

/-- Evaluating a supported test feature on `unpack s v` equals the compact coordinate difference. -/
theorem featureValue_unpack (s : Skeleton N) (probes : List (Probe N)) (t : Test N)
    (ht : t ∈ probes.flatMap s.testsAt) (v : Coord s → ℚ) (hz : v 0 = 0) :
    featureValue (unpack s v) t.feature =
      v (endpoints s t.feature).1 - v (endpoints s t.feature).2 := by
  obtain ⟨hi, hj⟩ := test_supported s probes t ht
  cases ho : t.feature.2 with
  | none => simp [featureValue, endpoints, ho, unpack_index s v hi, hz]
  | some j =>
    simp [featureValue, endpoints, ho, unpack_index s v hi, unpack_index s v (hj j ho)]

/-- Evaluating a supported test feature on `P` equals the compact difference of `pack s P`. -/
theorem featureValue_pack (s : Skeleton N) (probes : List (Probe N)) (t : Test N)
    (ht : t ∈ probes.flatMap s.testsAt) (P : Fin N → ℚ) :
    featureValue P t.feature =
      pack s P (endpoints s t.feature).1 - pack s P (endpoints s t.feature).2 := by
  obtain ⟨hi, hj⟩ := test_supported s probes t ht
  cases ho : t.feature.2 with
  | none => simp [featureValue, endpoints, ho, pack_index s P hi]
  | some j => simp [featureValue, endpoints, ho, pack_index s P hi, pack_index s P (hj j ho)]

/-- Group the actual probe thresholds by the pair of compact variables tested. -/
@[expose] def thresholds (s : Skeleton N) (probes : List (Probe N))
    (ij : Coord s × Coord s) : Finset ℚ :=
  (((probes.flatMap s.testsAt).toFinset).filter fun t => endpoints s t.feature = ij).image
    Test.threshold

/-- Every recorded test threshold appears in `thresholds` at its compact endpoint pair. -/
theorem threshold_mem (s : Skeleton N) (probes : List (Probe N)) (t : Test N)
    (ht : t ∈ probes.flatMap s.testsAt) :
    t.threshold ∈ thresholds s probes (endpoints s t.feature) :=
  Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, rfl⟩, rfl⟩

/-- Casting a packed integer vector to `ℚ` commutes with `pack`. -/
theorem pack_intCast (s : Skeleton N) (v : Fin N → ℤ) :
    (fun i => ((pack (K := ℤ) s v i : ℤ) : ℚ)) = pack s (fun j => (v j : ℚ)) := by
  funext i
  exact Fin.cases (by simp) (fun _ => rfl) i

/-- Membership characterization for `thresholds s probes ij`. -/
theorem threshold_mem_iff (s : Skeleton N) (probes : List (Probe N))
    (ij : Coord s × Coord s) (θ : ℚ) :
    θ ∈ thresholds s probes ij ↔
    ∃ t ∈ probes.flatMap s.testsAt, endpoints s t.feature = ij ∧ t.threshold = θ := by
  simp only [thresholds, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun ⟨t, ⟨ht, he⟩, hθ⟩ => ⟨t, ht, he, hθ⟩, fun ⟨t, ht, he, hθ⟩ => ⟨t, ⟨ht, he⟩, hθ⟩⟩

/-- Extending the probe list monotonically enlarges each compact threshold set. -/
theorem thresholds_mono (s : Skeleton N) {ps qs : List (Probe N)} (h : ps ⊆ qs)
    (ij : Coord s × Coord s) : thresholds s ps ij ⊆ thresholds s qs ij := by
  intro θ hθ
  obtain ⟨t, ht, he, hval⟩ := (threshold_mem_iff s ps ij θ).mp hθ
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
  exact (threshold_mem_iff s qs ij θ).mpr
    ⟨t, List.mem_flatMap.mpr ⟨p, h hp, ht⟩, he, hval⟩

/-- Each probe generates at most `4160 = 64 * 65` comparison tests on a skeleton. -/
theorem testsAt_length_le (s : Skeleton N) (p : Probe N) : (s.testsAt p).length ≤ 4160 := by
  unfold Skeleton.testsAt
  split
  · rw [← List.flatMap_id]
    refine (List.length_flatMap_le (k := 65) ?_).trans (by simp)
    intro ys hys
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hys
    simp
  · simp

/-- Total number of tests emitted across a probe list `ps` is at most `ps.length * 4160`. -/
theorem recorded_length_le (s : Skeleton N) (ps : List (Probe N)) :
    (ps.flatMap s.testsAt).length ≤ ps.length * 4160 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simpa [Nat.add_mul, Nat.add_comm, Nat.add_left_comm] using
      Nat.add_le_add (testsAt_length_le s p) ih

/-- Each compact feature pair collects at most `ps.length * 4160` distinct thresholds. -/
theorem thresholds_card_le (s : Skeleton N) (ps : List (Probe N)) (ij : Coord s × Coord s) :
    (thresholds s ps ij).card ≤ ps.length * 4160 := by
  apply Finset.card_image_le.trans
  apply (Finset.card_filter_le _ _).trans
  exact (List.toFinset_card_le _).trans (recorded_length_le s ps)

end Compact

/-! ### Public per-trial expert pool and fixed polynomial degree bounds -/

namespace Pool

open Finset States.Mass

/-- All feasible comparison cells of the historical probes on one actual skeleton. -/
@[expose] def forSkeleton {N} (R : ℕ) (s : Skeleton N) (probes : List (Probe N)) :
    List (Expert N) :=
  (Experts.generate R 0 (Compact.thresholds s probes)).map fun v => ⟨s, Compact.unpack s v⟩

/-- The public list of new expert entries at the start of a trial. -/
@[expose] def batch (N R : ℕ) (probes : List (Probe N)) : List (Expert N) :=
  (Skeleton.enumerate N).flatMap fun s => forSkeleton R s probes

/-- The representative picked for the hidden integer assignment in the proof. -/
@[expose] def selectedCompact {N} (R : ℕ) (s : Skeleton N) (probes : List (Probe N))
    (P : Fin N → ℤ) : Compact.Coord s → ℚ :=
  Selections.selected R 0 (Compact.thresholds s probes) (Compact.pack s P)

/-- Unpacked expert representative corresponding to `selectedCompact`. -/
@[expose] def selectedExpert {N} (R : ℕ) (s : Skeleton N) (probes : List (Probe N))
    (P : Fin N → ℤ) : Expert N :=
  ⟨s, Compact.unpack s (selectedCompact R s probes P)⟩

/-- `selectedCompact` vanishes at the dummy coordinate `0`. -/
theorem selectedCompact_zero {N} (R : ℕ) (s : Skeleton N) (probes : List (Probe N))
    (P : Fin N → ℤ) : selectedCompact R s probes P 0 = 0 := representative_anchor _

/-- For any integer priorities in `[1, R + 1]`, `selectedExpert` appears in `forSkeleton`. -/
theorem selected_mem_forSkeleton {N} (R : ℕ) (s : Skeleton N) (probes : List (Probe N))
    (P : Fin N → ℤ) (hP : ∀ i, 1 ≤ P i ∧ P i ≤ (R : ℤ) + 1) :
    selectedExpert R s probes P ∈ forSkeleton R s probes :=
  List.mem_map.mpr ⟨selectedCompact R s probes P,
    Selections.selected_mem _ (Compact.pack_zero _ _) (Compact.pack_int_box s R P hP), rfl⟩

/-- For any integer priorities in `[1, R + 1]`, `selectedExpert` appears in `batch N R probes`. -/
theorem selected_mem_batch {N} (R : ℕ) (s : Skeleton N) (probes : List (Probe N))
    (P : Fin N → ℤ) (hP : ∀ i, 1 ≤ P i ∧ P i ≤ (R : ℤ) + 1) :
    selectedExpert R s probes P ∈ batch N R probes :=
  List.mem_flatMap.mpr ⟨s, Skeleton.mem_enumerate _, selected_mem_forSkeleton _ _ _ _ hP⟩

/-- The selected representative has the same order and ties as the hidden data in every
comparison made on its skeleton in the available transcript. -/
theorem selected_history_agrees {N} (R : ℕ) (s : Skeleton N) (ps : List (Probe N))
    (P : Fin N → ℤ) (hP : ∀ i, 1 ≤ P i ∧ P i ≤ (R : ℤ) + 1) (t : Test N)
    (ht : t ∈ ps.flatMap s.testsAt) :
    compare (featureValue (selectedExpert R s ps P).raw t.feature) t.threshold =
      compare (featureValue (fun i => (P i : ℚ)) t.feature) t.threshold := by
  let ij := Compact.endpoints s t.feature
  have h := Selections.selected_agrees (Compact.thresholds s ps) (Compact.pack_zero s P)
    (Compact.pack_int_box s R P hP) ij t.threshold (Compact.threshold_mem s ps t ht)
  change compare (featureValue (Compact.unpack s (selectedCompact R s ps P)) t.feature) _ = _
  rw [Compact.featureValue_unpack s ps t ht _ (selectedCompact_zero _ _ _ _),
    Compact.featureValue_pack s ps t ht, ← Compact.pack_intCast]
  exact h

/-- Every generated expert in `batch N R ps` has raw priorities lying in `[1, R + 1]`. -/
theorem entry_box {N R : ℕ} {ps : List (Probe N)} {e : Expert N} (h : e ∈ batch N R ps)
    (i : Fin N) : 1 ≤ e.raw i ∧ e.raw i ≤ (R : ℚ) + 1 := by
  obtain ⟨s, _, he⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
  exact Compact.unpack_box s R v (Experts.generated_sound hv).2.1 i

/-- Number of possible expert entries for a skeleton, including inactive copied goods.
Only the fixed `66 ^ 2` compact feature pairs contribute to the exponent. -/
theorem length_forSkeleton_le {N} (R : ℕ) (s : Skeleton N) (ps : List (Probe N)) :
    (forSkeleton R s ps).length ≤ (2 * (ps.length * 4160) + 1) ^ (66 ^ 2 : ℕ) := by
  rw [forSkeleton, List.length_map]
  refine (Experts.length_generate_le R 0 _ _ (Compact.thresholds_card_le s ps)).trans ?_
  apply Nat.pow_le_pow_right (by positivity)
  have hc : s.sources.card + 1 ≤ 66 := by
    have := Skeleton.card_sources_le s
    omega
  exact Nat.mul_le_mul hc hc

/-- Upper bound on the number of experts emitted in one trial batch. -/
theorem length_batch_le (N R : ℕ) (ps : List (Probe N)) :
    (batch N R ps).length ≤
      (Skeleton.enumerate N).length * (2 * (ps.length * 4160) + 1) ^ (66 ^ 2 : ℕ) :=
  List.length_flatMap_le fun s _ => length_forSkeleton_le R s ps

/-- The total list size includes all previous entries as distinct permanent IDs. -/
theorem catalogue_size (N R T probesPerTrial : ℕ) (hist : ℕ → List (Probe N))
    (hh : ∀ t < T, (hist t).length ≤ T * probesPerTrial) :
    (Catalog.entries (fun t => batch N R (hist t)) T).length ≤
      T * ((Skeleton.enumerate N).length *
        (2 * (T * probesPerTrial * 4160) + 1) ^ (66 ^ 2 : ℕ)) := by
  apply Catalog.entries_size_bound
  intro t ht
  refine (length_batch_le N R _).trans (Nat.mul_le_mul_left _ ?_)
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right 4160 (hh t ht))) 1

/-- The numerical ID returned here can still be read at every later trial, with the same
raw values and the same skeleton. No equality test on experts is required. -/
theorem selected_has_persistent_id {N} (R : ℕ) (s : Skeleton N) (hist : ℕ → List (Probe N))
    (P : Fin N → ℤ) (hP : ∀ i, 1 ≤ P i ∧ P i ≤ (R : ℤ) + 1) (first : ℕ) :
    ∃ id : ℕ, ∀ t, first < t → (Catalog.entries (fun t => batch N R (hist t)) t)[id]? =
      some (selectedExpert R s (hist first) P) := by
  have hm := selected_mem_batch R s (hist first) P hP
  obtain ⟨i, hi, hj⟩ := List.mem_iff_getElem.mp hm
  refine ⟨Catalog.freshId (fun t => batch N R (hist t)) first ⟨i, hi⟩, ?_⟩
  intro t ht
  exact (Catalog.fresh_lookup (fun t => batch N R (hist t)) ht ⟨i, hi⟩).trans (congrArg some hj)

private theorem mul_le_power {B x y k j : ℕ} (hx : x ≤ B ^ k) (hy : y ≤ B ^ j) :
    x * y ≤ B ^ (k + j) :=
  (Nat.mul_le_mul hx hy).trans_eq (pow_add B k j).symm

private theorem pow_le_power {B x k : ℕ} (j : ℕ) (hx : x ≤ B ^ k) :
    x ^ j ≤ B ^ (k * j) :=
  (Nat.pow_le_pow_left hx j).trans_eq (pow_mul B k j).symm

private theorem le_first_power {B x : ℕ} (hx : x ≤ B) : x ≤ B ^ 1 := by simpa using hx

private theorem succ_le_power {B x k : ℕ} (hB : 2 ≤ B) (hx : x ≤ B ^ k) :
    1 + x ≤ B ^ (k + 1) := by
  have hpow : 1 ≤ B ^ k := Nat.one_le_pow k _ (by omega)
  calc
    1 + x ≤ B ^ k + B ^ k := Nat.add_le_add hpow hx
    _ = B ^ k * 2 := (mul_two _).symm
    _ ≤ B ^ k * B := Nat.mul_le_mul_left _ hB
    _ = _ := (pow_succ B k).symm

private theorem const_le_power {B a k : ℕ} (hB : 2 ≤ B) (ha : a ≤ 2 ^ k) : a ≤ B ^ k :=
  ha.trans (Nat.pow_le_pow_left hB k)

private theorem two_pow_succ_le_power {B : ℕ} (hB : 2 ≤ B) (k : ℕ) :
    1 + 2 ^ k ≤ B ^ (k + 1) :=
  succ_le_power (B := B) (x := 2 ^ k) (k := k) hB (Nat.pow_le_pow_left hB k)

private theorem pool_le_power {B T sk cell : ℕ} (a b f : ℕ)
    (hT : T ≤ B ^ 1) (hsk : sk ≤ B ^ a) (hcell : cell ≤ B ^ b) :
    T * (sk * cell ^ f) ≤ B ^ (1 + (a + b * f)) :=
  mul_le_power hT (mul_le_power hsk (pow_le_power f hcell))

/-- The complete list includes both signs, all depths, all pivots and every ordered tuple
with its repetitions. -/
theorem skeleton_size_power (N B : ℕ) (hN : 0 < N) (hNB : N ≤ B) (hB : 2 ≤ B) :
    (Skeleton.enumerate N).length ≤ B ^ 201 := by
  have hn := le_first_power hNB
  have htwo := le_first_power hB
  have hD : depth N ≤ B ^ 2 := by
    apply le_trans _ (succ_le_power hB hn)
    unfold depth
    have h := Nat.log2_le_self N
    omega
  have hV : 2 * N ^ 2 ≤ B ^ 3 := mul_le_power htwo (pow_le_power 2 hn)
  have hP : 1 + depth N * (2 * N ^ 2) ≤ B ^ 6 := succ_le_power hB (mul_le_power hD hV)
  exact (Skeleton.length_enumerate_le N hN).trans
    (mul_le_power hD (mul_le_power htwo (mul_le_power (pow_le_power 64 hV) hP)))

/-- All raw costs are integral. This accounts for the per-feature shrinkages and all skeletons. -/
@[expose] def exceptionExponent : ℕ := 225

/-- Polynomial bound `X ^ exceptionExponent` on the total adaptive exception budget. -/
theorem exception_size_power (N R X : ℕ) (hN : 0 < N) (hNX : N ≤ X)
    (hR : R.size ≤ X) (hX : 2 ≤ X) :
    (Skeleton.enumerate N).length * 66 ^ 2 * (1 + 66 * (1 + R.size)) ≤ X ^ exceptionExponent := by
  have h66 : 66 ≤ X ^ 7 := const_le_power hX (by decide)
  have hr : 1 + R.size ≤ X ^ 2 := succ_le_power hX (le_first_power hR)
  have hmult : 1 + 66 * (1 + R.size) ≤ X ^ 10 := succ_le_power hX (mul_le_power h66 hr)
  exact mul_le_power
    (mul_le_power (skeleton_size_power N X hN hNX hX) (pow_le_power 2 h66)) hmult

/-- One trial contains at most this many probe-price events. -/
@[expose] def probeBudget (N : ℕ) : ℕ := Moment.probes * (2 * N) ^ 602

private theorem probeBudget_power (N B : ℕ) (hNB : N ≤ B) (hB : 2 ≤ B) :
    probeBudget N ≤ B ^ 1805 := by
  have hprobes : Moment.probes ≤ B ^ 601 := by
    unfold Moment.probes
    rw [Nat.add_comm]
    have h := two_pow_succ_le_power hB 600
    exact h.trans_eq (congrArg (fun q : ℕ => B ^ q) (show 600 + 1 = 601 by rfl))
  have h := mul_le_power hprobes
    (pow_le_power 602 (mul_le_power (le_first_power hB) (le_first_power hNB)))
  exact h.trans_eq (congrArg (fun q : ℕ => B ^ q) (show 601 + (1 + 1) * 602 = 1805 by rfl))

/-- Joint fixed degree in the dimension and log-cost parameter and the number of trials. -/
@[expose] def catalogueExponent : ℕ := 1 + (201 + 1821 * 66 ^ 2)

/-- Polynomial bound `(X * T) ^ catalogueExponent` on the cumulative expert catalogue size. -/
theorem catalogue_size_power (N R X T : ℕ) (hN : 0 < N) (hNX : N ≤ X)
    (hX : 2 ≤ X) (hT : 0 < T) (hist : ℕ → List (Probe N))
    (hh : ∀ t < T, (hist t).length ≤ T * probeBudget N) :
    (Catalog.entries (fun t => batch N R (hist t)) T).length ≤ (X * T) ^ catalogueExponent := by
  let B := X * T
  have hXB : X ≤ B := by
    have := Nat.mul_le_mul_left X (show 1 ≤ T by omega)
    simpa [B] using this
  have hTB : T ≤ B := by
    have := Nat.mul_le_mul_right T (show 1 ≤ X by omega)
    simpa [B] using this
  have hB : 2 ≤ B := hX.trans hXB
  have hNB := hNX.trans hXB
  have ht := le_first_power hTB
  have h4160 : 4160 ≤ B ^ 13 := const_le_power hB (by decide)
  have hhist := mul_le_power ht (probeBudget_power N B hNB hB)
  have hc : 2 * (T * probeBudget N * 4160) + 1 ≤ B ^ 1821 := by
    rw [Nat.add_comm]
    have h := succ_le_power hB (mul_le_power (le_first_power hB) (mul_le_power hhist h4160))
    exact h.trans_eq (congrArg (fun q : ℕ => B ^ q) (show (1 + (1 + 1805 + 13)) + 1 = 1821 by rfl))
  exact (catalogue_size N R T _ hist hh).trans
    (pool_le_power (B := B) 201 1821 (66 ^ 2) ht (skeleton_size_power N B hN hNB hB) hc)

/-- A single fixed trial exponent `225 + 1 + 74 = 300` suffices for these catalogue bounds. -/
theorem trial_exponent_adequate :
    4 * (13 + 2 * catalogueExponent * (exceptionExponent + 1 + 74 + 1)) < 2 ^ 74 := by
  norm_num [catalogueExponent, exceptionExponent]

end Pool

end Learning

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
