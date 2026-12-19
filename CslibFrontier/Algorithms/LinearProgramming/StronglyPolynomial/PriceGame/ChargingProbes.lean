/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States
public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Price-Game Trial Charging, Quantile Pivots, Probe Sampling, and Inductive Scores

This module formalizes the charging analysis for failed recursive trials in Section 6 of
[OpenAI2026StronglyPolynomialLP]: unnormalized expectations and rounded charge scores, odd-sample
median price tests, weighted quantile pivot distributions, independent 64-tuple sampling and
local-expert probe gain, low- and high-surplus probe tests, tie-aware child feedback transfer,
actual child-state tests, and the inductive trial-tree charging step.

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Charging`:

* `weighted`, `roundCharge`, `oddMedian`, `childWeights`: unnormalized expectations, rounded
  integer scores, odd-length medians, and symmetric probe-and-final child weights.
* `Calls`, `uniform`, `misses`, `violatedMass`: odd call indices, uniform weights, sign-adjusted
  misses, and positive-surplus mass.
* `massBefore`, `clip`, `bandMass`, `pivotProbability`, `feedbackSet`: interval-subdivision
  masses, normalized pivot probabilities, and the shared feedback band.
* `drawWeight`, `missTuples`, `ProbeAllocation`, `positiveMass`, `tupleDistribution`, `probeGain`,
  `admissibleTest`, `ProbeTest`: 64-tuple sampling, local-expert allocations, and probe tests.
* `probeSurplus`, `pivotShift`, `childPass`, `probeFeedback`, `labelAgreement`, `trialShift`,
  `actualSuccess`, `inheritDensity`: shortfalls, child success, tie feedback, and shift densities.

## Main results

* `failed_node_charge`, `failed_price_trial`: failed-node charging step of Lemma 6.2 separating
  deep child failures from local probe gain.
* `quantile_pivots`, `exists_quantile_pivots`, `positive_surplus_pivots`: bounded-density quantile
  pivot distributions with a shared high-surplus feedback band.
* `passing_probe_expected_gain`, `high_probe_pivots`, `exists_probe_test`: local-expert expected
  gain lower bounds and construction of low- and high-surplus probe tests.
* `inherited_feedback`, `pivot_feedback`, `actual_probe_test`, `failed_actual_child`,
  `supported_child_mass`, `trial_charge_of_child_states`: tie-aware feedback soundness, child
  duplication admissibility, and the inductive trial-tree charging bound.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Section 6 (Lemmas 6.1 and 6.2)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.{Charging,ChargingTrial,ChargingQuantile}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{ChargingSampling,ChargingSamplingBand}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{ChargingProbe,ChargingFeedback}`, and
  `OAI.Optimization.LinearProgramming.PriceGame.{ChargingActualProbe,ChargingInduction}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

namespace Charging

open Finset

/-! ## Charging a failed price-game trial -/

/-- Finite expectation with possibly unnormalized weights. -/
@[expose] def weighted {I : Type*} [Fintype I] (w f : I → ℚ) : ℚ := ∑ i, w i * f i

private theorem weighted_mono {I : Type*} [Fintype I] {w f g : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) (hfg : ∀ i, f i ≤ g i) : weighted w f ≤ weighted w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hw i)

private theorem weighted_const {I : Type*} [Fintype I] (w : I → ℚ) (c : ℚ) :
    weighted w (fun _ => c) = (∑ i, w i) * c := by
  simp [weighted, sum_mul]

private theorem weighted_add {I : Type*} [Fintype I] (w f g : I → ℚ) :
    weighted w (fun i => f i + g i) = weighted w f + weighted w g := by
  simp [weighted, mul_add, sum_add_distrib]

private theorem weighted_sub {I : Type*} [Fintype I] (w f g : I → ℚ) :
    weighted w (fun i => f i - g i) = weighted w f - weighted w g := by
  simp [weighted, mul_sub, sum_sub_distrib]

private theorem weighted_smul {I : Type*} [Fintype I] (w f : I → ℚ) (c : ℚ) :
    weighted w (fun i => c * f i) = c * weighted w f := by
  simp [weighted, mul_sum, mul_left_comm]

private theorem weighted_indicator_nonneg {I : Type*} [Fintype I] {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i) (f : I → Bool) :
    0 ≤ weighted p (fun i => if f i then 1 else 0) := by
  apply sum_nonneg
  intro i _
  dsimp only
  exact mul_nonneg (hp i) (by split_ifs <;> norm_num)

/-- Average over probes and then experts, or over experts and then probes. -/
theorem weighted_swap {I J : Type*} [Fintype I] [Fintype J] (w : I → ℚ) (v : J → ℚ)
    (f : I → J → ℚ) :
    weighted w (fun i => weighted v (f i)) =
      weighted v (fun j => weighted w (fun i => f i j)) := by
  simp only [weighted, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The score formula, with `C = 2 / σ`. The output is a nonnegative integer. -/
@[expose] def roundCharge (σ v : ℚ) : ℕ := ⌈(2 / σ) * max 0 (v - σ / 2)⌉₊

/-- The rounding step turns mean gain `σ` into at least one unit of score,
including when the total weight of the expert group is less than one. -/
theorem roundCharge_weighted {I : Type*} [Fintype I] {σ : ℚ} (hσ : 0 < σ)
    (w H : I → ℚ) (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i ≤ 1)
    (hgain : σ ≤ weighted w H) : 1 ≤ weighted w (fun i => (roundCharge σ (H i) : ℚ)) := by
  have hp (i : I) : H i ≤ σ / 2 + σ / 2 * (roundCharge σ (H i) : ℚ) := by
    have hceil := Nat.le_ceil ((2 / σ) * max 0 (H i - σ / 2))
    have h : (2 / σ) * (H i - σ / 2) ≤ (roundCharge σ (H i) : ℚ) :=
      (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity)).trans hceil
    have hs := mul_le_mul_of_nonneg_left h hσ.le
    field_simp [ne_of_gt hσ] at hs
    linarith
  have hsum := hgain.trans (weighted_mono hw hp)
  rw [weighted_add, weighted_const, weighted_smul] at hsum
  have hmass' := mul_le_mul_of_nonneg_right hmass (show 0 ≤ σ / 2 by positivity)
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h (show 0 < σ / 2 by positivity)
  linarith

/-- Transfer the child induction hypothesis to the parent's fixed weights. -/
theorem charge_transfer {I : Type*} [Fintype I] {C : ℚ} (hC : 0 < C)
    (w w' s : I → ℚ) (hs : ∀ i, 0 ≤ s i) (hle : ∀ i, w' i ≤ C * w i)
    (hc : 1 ≤ weighted w' s) : 1 / C ≤ weighted w s := by
  apply (div_le_iff₀ hC).2
  calc
    (1 : ℚ) ≤ weighted w' s := hc
    _ ≤ ∑ i, (C * w i) * s i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (hs i)
    _ = weighted w s * C := by
      simp only [weighted, sum_mul]
      exact sum_congr rfl fun i _ => by ring

/-- Local probes may fail, in which case the only available gain bound is `-1`.
The loss relative to `v / 2` is at most `3 / 2` per failed probe. -/
theorem expected_probe_gain {I : Type*} [Fintype I] (δ : ℚ)
    (p v g : I → ℚ) (fails : I → Bool) (hp : ∀ i, 0 ≤ p i)
    (hv : ∀ i, v i ≤ 1) (hpass : ∀ i, fails i = false → v i / 2 ≤ g i)
    (hfail : ∀ i, fails i = true → -1 ≤ g i)
    (hmass : δ / 2 ≤ weighted p v)
    (hcount : weighted p (fun i => if fails i then 1 else 0) ≤ δ / 16) :
    δ / 8 ≤ weighted p g := by
  have h : ∀ i, (1 / 2 : ℚ) * v i - (3 / 2 : ℚ) * (if fails i then 1 else 0) ≤ g i := by
    intro i
    cases hi : fails i with
    | false =>
      simp only [Bool.false_eq_true, ite_false, mul_zero, sub_zero]
      linarith [hpass i hi]
    | true =>
      simp only [ite_true, mul_one]
      linarith [hfail i hi, hv i]
  have h' := weighted_mono hp h
  rw [weighted_sub, weighted_smul, weighted_smul] at h'
  have hnon := weighted_indicator_nonneg hp fails
  linarith

/-- Local expert weights multiply the tuple distribution by `M ^ d / 4`.
The paper fixes `σ = δ / (32 * (8 / δ ^ (d + 1)))`. -/
theorem local_charge_threshold {δ M g : ℚ} (d : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hM : δ ≤ M) (hg : δ / 8 ≤ g) :
    δ / (32 * (8 / δ ^ (d + 1))) ≤ M ^ d / 4 * g := by
  have hp := pow_le_pow_left₀ hδ.le hM d
  have hfirst : δ / (32 * (8 / δ ^ (d + 1))) ≤ δ ^ (d + 1) / 32 := by
    have hd : 0 < δ ^ (d + 1) := pow_pos hδ _
    field_simp [ne_of_gt hd]
    nlinarith [mul_le_mul_of_nonneg_right hδ1 hd.le]
  calc
    _ ≤ δ ^ (d + 1) / 32 := hfirst
    _ = δ ^ d / 4 * (δ / 8) := by
      rw [pow_succ]
      ring
    _ ≤ M ^ d / 4 * g := by
      have hM0 : 0 ≤ M := hδ.le.trans hM
      exact mul_le_mul (by linarith) hg (by positivity) (by positivity)

/-- Finite averaging of the induction hypothesis when a child has several
possible states. A state of weight zero imposes no constraint. -/
theorem charge_mixture {I J : Type*} [Fintype I] [Fintype J]
    (p : J → ℚ) (wc : J → I → ℚ) (s : I → ℚ) (hp : ∀ j, 0 ≤ p j)
    (hnorm : ∑ j, p j = 1) (hchild : ∀ j, 0 < p j → 1 ≤ weighted (wc j) s) :
    1 ≤ weighted (fun i => weighted p (fun j => wc j i)) s := by
  have hswap : weighted (fun i => weighted p (fun j => wc j i)) s =
      weighted p (fun j => weighted (wc j) s) := by
    simp only [weighted, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [hswap]
  calc
    1 = ∑ j, p j := hnorm.symm
    _ ≤ weighted p (fun j => weighted (wc j) s) := by
      apply sum_le_sum
      intro j _
      rcases (hp j).eq_or_lt with hj | hj
      · simp [← hj]
      · simpa using mul_le_mul_of_nonneg_left (hchild j hj) (hp j)

/-- If a `δ / 32` fraction of all calls fail in every state in their mixture,
then the deep experts reach the group threshold `δ / (32 * C)`. The `wc` parent
comparison and child charge can use different mixtures for each call. -/
theorem deeper_charge_threshold {E B : Type*} [Fintype E] [Fintype B]
    (C δ : ℚ) (hC : 0 < C) (w : E → ℚ) (p : B → ℚ) (wc s : B → E → ℚ)
    (failed : B → Bool) (hp : ∀ b, 0 ≤ p b) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ b e, 0 ≤ s b e)
    (hle : ∀ b, failed b = true → ∀ e, wc b e ≤ C * w e)
    (hchild : ∀ b, failed b = true → 1 ≤ weighted (wc b) (s b))
    (hmany : δ / 32 ≤ weighted p (fun b => if failed b then 1 else 0)) :
    δ / (32 * C) ≤ weighted w (fun e => weighted p (fun b => s b e)) := by
  have hpoint (b : B) : (1 / C) * (if failed b then 1 else 0) ≤ weighted w (s b) := by
    cases hb : failed b with
    | false =>
      simpa [weighted] using
        (sum_nonneg fun e (_ : e ∈ (univ : Finset E)) => mul_nonneg (hw e) (hs b e))
    | true =>
      simpa using charge_transfer hC w (wc b) (s b) (hs b) (hle b hb) (hchild b hb)
  have h := weighted_mono hp hpoint
  rw [weighted_smul, weighted_swap p w s] at h
  calc
    _ = (1 / C) * (δ / 32) := by ring
    _ ≤ (1 / C) * weighted p (fun b => if failed b then 1 else 0) :=
      mul_le_mul_of_nonneg_left hmany (by positivity)
    _ ≤ _ := h

/-- The fixed distribution of local tuple experts is used in every probe. -/
theorem local_charge_from_probes {E B : Type*} [Fintype E] [Fintype B]
    (d : ℕ) (δ M : ℚ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : δ ≤ M)
    (q : E → ℚ) (p v : B → ℚ) (g : B → E → ℚ) (fails : B → Bool)
    (hp : ∀ b, 0 ≤ p b) (hv : ∀ b, v b ≤ 1)
    (hpass : ∀ b, fails b = false → v b / 2 ≤ weighted q (g b))
    (hfail : ∀ b, fails b = true → -1 ≤ weighted q (g b))
    (hmass : δ / 2 ≤ weighted p v)
    (hcount : weighted p (fun b => if fails b then 1 else 0) ≤ δ / 16) :
    δ / (32 * (8 / δ ^ (d + 1))) ≤
      weighted (fun e => (M ^ d / 4) * q e) (fun e => weighted p (fun b => g b e)) := by
  have h := local_charge_threshold d hδ hδ1 hM
    (expected_probe_gain δ p v (fun b => weighted q (g b)) fails hp hv hpass hfail hmass hcount)
  rw [weighted_swap p q g] at h
  convert h using 1
  simp [weighted, mul_sum, mul_assoc]

/-- Positive surplus at the coordinatewise median forces at least half as much
positive-surplus mass on average across the probes. -/
theorem median_surplus {I B : Type*} [Fintype I] [Fintype B]
    (w : I → ℚ) (p : B → ℚ) (probe : B → I → Bool) (median : I → Bool)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ b, 0 ≤ p b)
    (hmedian : ∀ i, median i = true → 1 / 2 ≤ weighted p (fun b => if probe b i then 1 else 0)) :
    (1 / 2) * weighted w (fun i => if median i then 1 else 0) ≤
      weighted p (fun b => weighted w (fun i => if probe b i then 1 else 0)) := by
  rw [weighted_swap p w (fun b i => if probe b i then 1 else 0), ← weighted_smul]
  apply weighted_mono hw
  intro i
  cases hi : median i with
  | true => simpa using hmedian i hi
  | false => simpa using weighted_indicator_nonneg hp (fun b => probe b i)

/-- The middle price, with ties retained, of an odd list of prices. -/
@[expose] def oddMedian {α : Type*} [LinearOrder α] {k : ℕ} (f : Fin (2 * k + 1) → α) : α :=
  f (Tuple.sort f ⟨k, by omega⟩)

/-- More than half of the original entries lie weakly below the median. -/
theorem card_le_oddMedian {α : Type*} [LinearOrder α] {k : ℕ} (f : Fin (2 * k + 1) → α) :
    k + 1 ≤ (univ.filter fun i => f i ≤ oddMedian f).card := by
  let middle : Fin (2 * k + 1) := ⟨k, by omega⟩
  calc
    k + 1 = (Iic middle).card := by simp [Fin.card_Iic, middle]
    _ = ((Iic middle).map (Tuple.sort f).toEmbedding).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _, Tuple.monotone_sort f (mem_Iic.mp hj)⟩

/-- More than half of the original entries lie weakly above the median. -/
theorem card_oddMedian_le {α : Type*} [LinearOrder α] {k : ℕ} (f : Fin (2 * k + 1) → α) :
    k + 1 ≤ (univ.filter fun i => oddMedian f ≤ f i).card := by
  let middle : Fin (2 * k + 1) := ⟨k, by omega⟩
  calc
    k + 1 = (Ici middle).card := by
      rw [Fin.card_Ici]
      change k + 1 = 2 * k + 1 - k
      omega
    _ = ((Ici middle).map (Tuple.sort f).toEmbedding).card := by simp
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _, Tuple.monotone_sort f (mem_Ici.mp hj)⟩

/-- With an odd number of equally weighted calls, a set containing at least
`k + 1` indices has weight at least one half. -/
theorem half_uniform {k : ℕ} (test : Fin (2 * k + 1) → Bool)
    (h : k + 1 ≤ (univ.filter fun i => test i = true).card) :
    1 / 2 ≤ weighted (fun _ : Fin (2 * k + 1) => (1 : ℚ) / (2 * k + 1))
      (fun i => if test i then 1 else 0) := by
  have h' : (k : ℚ) + 1 ≤ ((univ.filter fun i => test i = true).card : ℚ) := by exact_mod_cast h
  simp only [weighted, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  have hden : 0 < (2 * (k : ℚ) + 1) := by positivity
  rw [mul_one_div, le_div_iff₀ hden]
  linarith

/-- Each of the two groups of equally many child calls receives half the
mass. The left group represents probe calls and the right group final calls. -/
@[expose] def childWeights {J : Type*} (p : J → ℚ) : Sum J J → ℚ :=
  Sum.elim (fun j => p j / 2) (fun j => p j / 2)

/-- Expectation under `childWeights p` is the average of the left and right expectations. -/
theorem weighted_children {J : Type*} [Fintype J] (p : J → ℚ) (f : Sum J J → ℚ) :
    weighted (childWeights p) f =
      (weighted p (fun j => f (.inl j)) + weighted p (fun j => f (.inr j))) / 2 := by
  simp only [weighted, Fintype.sum_sum_type, childWeights, Sum.elim_inl, Sum.elim_inr]
  simp only [div_eq_mul_inv, add_mul, sum_mul]
  congr 1 <;> exact sum_congr rfl fun j _ => by ring

private theorem small_failure_fraction {a b δ : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : δ ≤ 1) (h : (a + b) / 2 < δ / 32) : a ≤ δ / 16 ∧ b < 1 / 2 := by
  constructor <;> linarith

/-- The failed-node step of Lemma 6.2. `probeFail` and `finalFail` flag calls failing all child
states used at that call (`wc` may come from `charge_mixture`), separating probe and final medians
from the fixed local tuple population. -/
theorem failed_node_charge {E F B : Type*} [Fintype E] [Fintype F] [Fintype B]
    (d : ℕ) (δ M med : ℚ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hmedM : med ≤ M)
    (p v : B → ℚ) (q : E → ℚ) (w : F → ℚ) (g : B → E → ℚ) (wc s : Sum B B → F → ℚ)
    (probeFail finalFail : B → Bool)
    (hp : ∀ b, 0 ≤ p b) (hq : ∀ e, 0 ≤ q e) (hw : ∀ e, 0 ≤ w e)
    (hM : 0 ≤ M) (hmLocal : ∑ e, M ^ d / 4 * q e ≤ 1) (hmDeep : ∑ e, w e ≤ 1)
    (hv : ∀ b, v b ≤ 1)
    (hmedLarge : δ < med → δ / 2 ≤ weighted p v)
    (hmedSmall : med ≤ δ → 1 / 2 ≤ weighted p (fun b => if finalFail b then 1 else 0))
    (hpass : ∀ b, probeFail b = false → v b / 2 ≤ weighted q (g b))
    (hfail : ∀ b, probeFail b = true → -1 ≤ weighted q (g b))
    (hs : ∀ b e, 0 ≤ s b e)
    (hle : ∀ b, (Sum.elim probeFail finalFail) b = true → ∀ e, wc b e ≤ (8 / δ ^ (d + 1)) * w e)
    (hchild : ∀ b, (Sum.elim probeFail finalFail) b = true → 1 ≤ weighted (wc b) (s b)) :
    let σ := δ / (32 * (8 / δ ^ (d + 1)))
    1 ≤ weighted (fun e => M ^ d / 4 * q e)
        (fun e => (roundCharge σ (weighted p (fun b => g b e)) : ℚ)) +
      weighted w (fun e => (roundCharge σ (weighted (childWeights p) (fun b => s b e)) : ℚ)) := by
  dsimp only
  let σ := δ / (32 * (8 / δ ^ (d + 1)))
  have hσ : 0 < σ := by
    dsimp only [σ]
    positivity
  have wloc (e : E) : 0 ≤ M ^ d / 4 * q e := mul_nonneg (by positivity) (hq e)
  have wl0 : 0 ≤ weighted (fun e => M ^ d / 4 * q e)
      (fun e => (roundCharge σ (weighted p (fun b => g b e)) : ℚ)) :=
    sum_nonneg fun e _ => mul_nonneg (wloc e) (by positivity)
  have wd0 : 0 ≤ weighted w
      (fun e => (roundCharge σ (weighted (childWeights p) (fun b => s b e)) : ℚ)) :=
    sum_nonneg fun e _ => mul_nonneg (hw e) (by positivity)
  by_cases hmany : δ / 32 ≤
      weighted (childWeights p) (fun b => if Sum.elim probeFail finalFail b then 1 else 0)
  · have hc (b : Sum B B) : 0 ≤ childWeights p b := by
      cases b <;> exact div_nonneg (hp _) (by norm_num)
    have hgate := deeper_charge_threshold (8 / δ ^ (d + 1)) δ (by positivity) w (childWeights p)
      wc s (Sum.elim probeFail finalFail) hc hw hs hle hchild hmany
    exact le_add_of_nonneg_of_le wl0 (roundCharge_weighted hσ _ _ hw hmDeep hgate)
  · have hboth := lt_of_not_ge hmany
    rw [weighted_children] at hboth
    simp only [Sum.elim_inl, Sum.elim_inr] at hboth
    obtain ⟨hcount, hfew⟩ := small_failure_fraction
      (weighted_indicator_nonneg hp probeFail) (weighted_indicator_nonneg hp finalFail) hδ1 hboth
    have hlarge : δ < med :=
      lt_of_not_ge fun hsmall => (not_le_of_gt hfew) (hmedSmall hsmall)
    have hgate := local_charge_from_probes d δ M hδ hδ1 (hlarge.le.trans hmedM) q p v g probeFail
      hp hv hpass hfail (hmedLarge hlarge) hcount
    exact le_add_of_le_of_nonneg (roundCharge_weighted hσ _ _ wloc hmLocal hgate) wd0

/-! ## Median price tests in a failed trial -/

/-- The number of calls in each group is odd. -/
abbrev Calls (k : ℕ) := Fin (2 * k + 1)

/-- Equal weights on the calls in a group. -/
@[expose] def uniform (k : ℕ) (_ : Calls k) : ℚ := 1 / (2 * k + 1)

/-- Every uniform call weight is nonnegative. -/
theorem uniform_nonneg {k : ℕ} (b : Calls k) : 0 ≤ uniform k b := by
  unfold uniform
  positivity

/-- The uniform weights over `Calls k` sum to `1`. -/
theorem uniform_sum (k : ℕ) : ∑ b : Calls k, uniform k b = 1 := by
  simp only [uniform, Calls, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_one_div, div_self (by positivity)]

/-- For the positive sign, a price fails below the threshold. For the negative
sign, it fails above the sign-adjusted threshold. Exact equality succeeds. -/
@[expose] def misses (h : Bool) (threshold price : ℚ) : Bool :=
  if h then decide (price < threshold) else decide (threshold < price)

/-- A strict price failure at the median occurs on more than half the calls. -/
theorem median_miss_majority {k : ℕ} (h : Bool) (t : ℚ) (price : Calls k → ℚ)
    (hm : misses h t (oddMedian price) = true) :
    1 / 2 ≤ weighted (uniform k) (fun b => if misses h t (price b) then 1 else 0) := by
  apply half_uniform
  cases h with
  | false =>
    have hlt : t < oddMedian price := by simpa [misses] using hm
    apply (card_oddMedian_le price).trans
    apply card_le_card
    intro b hb
    exact mem_filter.mpr
      ⟨mem_univ _, by simpa [misses] using hlt.trans_le (mem_filter.mp hb).2⟩
  | true =>
    have hlt : oddMedian price < t := by simpa [misses] using hm
    apply (card_le_oddMedian price).trans
    apply card_le_card
    intro b hb
    exact mem_filter.mpr
      ⟨mem_univ _, by simpa [misses] using ((mem_filter.mp hb).2.trans_lt hlt)⟩

/-- The probe median case of Lemma 6.2 with its actual ordered prices and
positive-surplus vertex masses. -/
theorem median_probe_mass {I : Type*} [Fintype I] {k : ℕ}
    (h : Bool) (t w : I → ℚ) (prices : Calls k → I → ℚ) (hw : ∀ i, 0 ≤ w i) :
    (1 / 2) * weighted w (fun i => if misses h (t i) (oddMedian fun b => prices b i) then 1 else 0)
      ≤ weighted (uniform k)
          (fun b => weighted w (fun i => if misses h (t i) (prices b i) then 1 else 0)) :=
  median_surplus w (uniform k) (fun b i => misses h (t i) (prices b i))
    (fun i => misses h (t i) (oddMedian fun b => prices b i)) hw uniform_nonneg
    (fun i => median_miss_majority h (t i) (fun b => prices b i))

/-- Failure of the returned coordinatewise median means that at least half the
final calls fail a single parent coordinate. If successful children satisfy all
parent price constraints, at least half the final children must have failed. -/
theorem median_final_failures {I : Type*} {k : ℕ} (h : Bool) (t : I → ℚ)
    (prices : Calls k → I → ℚ) (failed : Calls k → Bool)
    (hret : ∃ i, misses h (t i) (oddMedian fun b => prices b i) = true)
    (hsuccess : ∀ b, failed b = false → ∀ i, misses h (t i) (prices b i) = false) :
    1 / 2 ≤ weighted (uniform k) (fun b => if failed b then 1 else 0) := by
  obtain ⟨i, hi⟩ := hret
  apply (median_miss_majority h (t i) (fun b => prices b i) hi).trans
  apply sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (uniform_nonneg b)
  dsimp only
  cases hb : failed b with
  | false => simp [hsuccess b hb i]
  | true => cases hm : misses h (t i) (prices b i) <;> norm_num

/-- Total mass of the coordinates with positive surplus. The type `I` indexes
active vertices only; the sign is absorbed in the choice of `misses`. -/
@[expose] def violatedMass {I : Type*} [Fintype I] (m : I → ℚ) (h : Bool) (t y : I → ℚ) : ℚ :=
  weighted m (fun i => if misses h (t i) (y i) then 1 else 0)

/-- The violated mass never exceeds the total active mass. -/
theorem violatedMass_le_total {I : Type*} [Fintype I] (m : I → ℚ) (hm : ∀ i, 0 ≤ m i)
    (h : Bool) (t y : I → ℚ) : violatedMass m h t y ≤ ∑ i, m i := by
  apply sum_le_sum
  intro i _
  dsimp only
  split <;> simp [hm]

/-- Section 6 charge step specialized to the actual probe and final price arrays. Failed final
calls cover any parent constraint missed by the returned median, while probe gains come from local
experts and deep scores from child calls. -/
theorem failed_price_trial {I E F : Type*} [Fintype I] [Fintype E] [Fintype F]
    {k : ℕ} (d : ℕ) (δ : ℚ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : Bool)
    (mass t : I → ℚ) (probe final : Calls k → I → ℚ)
    (q : E → ℚ) (w : F → ℚ) (g : Calls k → E → ℚ)
    (wc s : Sum (Calls k) (Calls k) → F → ℚ) (pf ff : Calls k → Bool)
    (hm : ∀ i, 0 ≤ mass i) (hM : ∑ i, mass i ≤ 1) (hq : ∀ e, 0 ≤ q e) (hw : ∀ e, 0 ≤ w e)
    (hmLocal : ∑ e, (∑ i, mass i) ^ d / 4 * q e ≤ 1) (hmDeep : ∑ e, w e ≤ 1)
    (hret : ∃ i, misses h (t i) (oddMedian fun b => final b i) = true)
    (hfinal : violatedMass mass h t (fun i => oddMedian fun b => probe b i) ≤ δ →
      ∀ b, ff b = false → ∀ i, misses h (t i) (final b i) = false)
    (hpass : ∀ b, pf b = false → violatedMass mass h t (probe b) / 2 ≤ weighted q (g b))
    (hbad : ∀ b, pf b = true → -1 ≤ weighted q (g b))
    (hs : ∀ b e, 0 ≤ s b e)
    (hle : ∀ b, Sum.elim pf ff b = true → ∀ e, wc b e ≤ (8 / δ ^ (d + 1)) * w e)
    (hchild : ∀ b, Sum.elim pf ff b = true → 1 ≤ weighted (wc b) (s b)) :
    let σ := δ / (32 * (8 / δ ^ (d + 1)))
    1 ≤ weighted (fun e => (∑ i, mass i) ^ d / 4 * q e)
        (fun e => (roundCharge σ (weighted (uniform k) (fun b => g b e)) : ℚ)) +
      weighted w
        (fun e => (roundCharge σ (weighted (childWeights (uniform k)) (fun b => s b e)) : ℚ)) := by
  apply failed_node_charge d δ (∑ i, mass i)
    (violatedMass mass h t (fun i => oddMedian fun b => probe b i))
    hδ hδ1 (violatedMass_le_total mass hm h t _) (uniform k)
    (fun b => violatedMass mass h t (probe b)) q w g wc s pf ff uniform_nonneg hq hw
    (sum_nonneg fun i _ => hm i) hmLocal hmDeep
    (fun b => (violatedMass_le_total mass hm h t (probe b)).trans hM)
    _ _ hpass hbad hs hle hchild
  · intro hlarge
    have hmed := median_probe_mass h t mass probe hm
    calc
      δ / 2 ≤ (1 / 2) * violatedMass mass h t (fun i => oddMedian fun b => probe b i) := by
        linarith only [hlarge]
      _ ≤ _ := hmed
  · intro hsmall
    exact median_final_failures h t final ff hret (hfinal hsmall)

/-! ## Weighted quantiles for charging a failed price trial -/

section Quantile

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The left endpoint of the interval belonging to entry `i`. -/
@[expose] def massBefore (w : ℕ → K) (i : ℕ) : K := ∑ j ∈ range i, w j

/-- Projection of a point onto the interval from `a` to `b`. -/
@[expose] def clip (a b x : K) : K := min (max x a) b

/-- Length of the intersection of the interval belonging to `i` with `[a, b]`. -/
@[expose] def bandMass (w : ℕ → K) (a b : K) (i : ℕ) : K :=
  clip a b (massBefore w (i + 1)) - clip a b (massBefore w i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem massBefore_succ (w : ℕ → K) (i : ℕ) :
    massBefore w (i + 1) = massBefore w i + w i := sum_range_succ _ _

private theorem massBefore_mono {w : ℕ → K} {n i j : ℕ} (hw : ∀ k < n, 0 ≤ w k)
    (hij : i ≤ j) (hjn : j ≤ n) : massBefore w i ≤ massBefore w j := by
  apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hij)
  intro k hk _
  exact hw k ((mem_range.mp hk).trans_le hjn)

private theorem clip_incr {a b x y : K} (hxy : x ≤ y) :
    0 ≤ clip a b y - clip a b x ∧ clip a b y - clip a b x ≤ y - x := by
  simp only [clip, min_def, max_def]
  split_ifs <;> constructor <;> linarith

private theorem bandMass_bounds {w : ℕ → K} (a b : K) {i : ℕ} (hw : 0 ≤ w i) :
    0 ≤ bandMass w a b i ∧ bandMass w a b i ≤ w i := by
  simpa only [bandMass, massBefore_succ, add_sub_cancel_left] using
    (clip_incr (a := a) (b := b) (x := massBefore w i) (le_add_of_nonneg_right hw))

private theorem bandMass_pos {w : ℕ → K} {a b : K} {i : ℕ} (hab : a ≤ b)
    (h : 0 < bandMass w a b i) : massBefore w i < b ∧ a < massBefore w (i + 1) := by
  simp only [bandMass, clip, min_def, max_def] at h
  split_ifs at h <;> constructor <;> linarith

omit [IsStrictOrderedRing K] in
private theorem sum_bandMass {w : ℕ → K} {a b : K} {n : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ massBefore w n) :
    ∑ i ∈ range n, bandMass w a b i = b - a := by
  unfold bandMass
  rw [sum_range_sub (fun i => clip a b (massBefore w i)) n]
  have hzero : massBefore w 0 = 0 := by simp [massBefore]
  simp only [clip, hzero, max_eq_right ha, min_eq_left hab,
    min_eq_right (hb.trans (le_max_left _ a))]

/-- Normalized intersection length with the band `(δ / 2, δ)`. -/
@[expose] def pivotProbability (w : ℕ → K) (δ : K) (i : ℕ) : K :=
  bandMass w (δ / 2) δ i / (δ / 2)

/-- Positive-surplus vertices whose intervals meet `(0, δ / 2)` in positive length. -/
@[expose] def feedbackSet (w : ℕ → K) (δ : K) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => 0 < bandMass w 0 (δ / 2) i)

/-- For every pivot in the probability support, mass strictly above its surplus is
less than `δ`. The same top set, of mass at least `δ / 2`, is at least as good as
*every* such pivot, even if equal surpluses were ordered arbitrarily. -/
theorem quantile_pivots {n : ℕ} {w surplus : ℕ → K} {δ : K}
    (hw : ∀ i < n, 0 ≤ w i) (hs : ∀ i < n, ∀ j < n, i ≤ j → surplus j ≤ surplus i)
    (hδ : 0 < δ) (hm : δ ≤ massBefore w n) :
    (∑ i ∈ range n, pivotProbability w δ i) = 1 ∧
    (∀ i < n, 0 ≤ pivotProbability w δ i ∧ pivotProbability w δ i ≤ 2 * w i / δ) ∧
    δ / 2 ≤ ∑ i ∈ feedbackSet w δ n, w i ∧
    ∀ i < n, 0 < pivotProbability w δ i →
      (∑ j ∈ (range n).filter (fun j => surplus i < surplus j), w j) < δ ∧
      ∀ j ∈ feedbackSet w δ n, surplus i ≤ surplus j := by
  have hd : 0 < δ / 2 := by positivity
  have hle : δ / 2 ≤ δ := by linarith
  have htop := sum_bandMass (w := w) (a := 0) (n := n) (b := δ / 2)
    le_rfl hd.le (hle.trans hm)
  have hmid := sum_bandMass (w := w) hd.le hle hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pivotProbability, ← sum_div, hmid]
    field_simp
    ring
  · intro i hi
    obtain ⟨hn, hu⟩ := bandMass_bounds (δ / 2) δ (hw i hi)
    refine ⟨div_nonneg hn hd.le, ?_⟩
    calc
      pivotProbability w δ i ≤ w i / (δ / 2) := div_le_div_of_nonneg_right hu hd.le
      _ = 2 * w i / δ := by ring
  · rw [sub_zero] at htop
    calc
      δ / 2 = ∑ i ∈ range n, bandMass w 0 (δ / 2) i := htop.symm
      _ = ∑ i ∈ feedbackSet w δ n, bandMass w 0 (δ / 2) i := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi hnot
        have hnonneg := (bandMass_bounds 0 (δ / 2) (hw i (mem_range.mp hi))).1
        have hnonpos : ¬ 0 < bandMass w 0 (δ / 2) i := fun hp => hnot (mem_filter.mpr ⟨hi, hp⟩)
        exact le_antisymm (le_of_not_gt hnonpos) hnonneg
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        exact (bandMass_bounds 0 (δ / 2) (hw i (mem_range.mp (mem_filter.mp hi).1))).2
  · intro i hi hp
    have hband : 0 < bandMass w (δ / 2) δ i :=
      (div_pos_iff_of_pos_right hd).mp hp
    obtain ⟨hstart, hend⟩ := bandMass_pos hle hband
    constructor
    · apply lt_of_le_of_lt _ hstart
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨hjn, hsur⟩ := mem_filter.mp hj
        exact mem_range.mpr
          (lt_of_not_ge (fun hij => (not_lt_of_ge (hs i hi j (mem_range.mp hjn) hij)) hsur))
      · intro j hj _
        exact hw j ((mem_range.mp hj).trans hi)
    · intro j hj
      obtain ⟨hjn, hbandj⟩ := mem_filter.mp hj
      have hbefore := (bandMass_pos hd.le hbandj).1
      apply hs j (mem_range.mp hjn) i hi
      by_contra! hlt
      have := massBefore_mono hw (show i + 1 ≤ j from hlt) (mem_range.mp hjn).le
      linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sum_reindex {V : Type*} [Fintype V] {n : ℕ} (e : Fin n ≃ V)
    {f : ℕ → K} {g : V → K} (h : ∀ i : Fin n, f i = g (e i)) :
    ∑ i ∈ range n, f i = ∑ v, g v := by
  calc
    _ = ∑ i : Fin n, f i := (Fin.sum_univ_eq_sum_range f n).symm
    _ = ∑ i : Fin n, g (e i) := sum_congr rfl (fun i _ => h i)
    _ = ∑ v, g v := e.sum_comp g

/-- The pivot distribution and its common feedback set on an unordered finite
type. Use the type of active positive-surplus vertices to apply the construction
at a probe; `score` is the surplus. -/
theorem exists_quantile_pivots {V : Type*} [Fintype V]
    (w score : V → K) {δ : K} (hw : ∀ v, 0 ≤ w v) (hδ : 0 < δ)
    (hm : δ ≤ ∑ v, w v) :
    ∃ (p : V → K) (top : Finset V),
      ∑ v, p v = 1 ∧ (∀ v, 0 ≤ p v ∧ p v ≤ 2 * w v / δ) ∧
      δ / 2 ≤ ∑ v ∈ top, w v ∧
      ∀ v, 0 < p v →
        (∑ j ∈ univ.filter (fun j => score v < score j), w j) < δ ∧
        ∀ j ∈ top, score v ≤ score j := by
  classical
  let n := Fintype.card V
  let h : Fin n ≃ V := (Fintype.equivFin V).symm
  let f (i : Fin n) : Kᵒᵈ := OrderDual.toDual (score (h i))
  let e : Fin n ≃ V := (Tuple.sort f).trans h
  have horder : Antitone (score ∘ e) := Tuple.monotone_sort f
  let W (k : ℕ) := if hk : k < n then w (e ⟨k, hk⟩) else 0
  let S (k : ℕ) := if hk : k < n then score (e ⟨k, hk⟩) else 0
  have hW (i : Fin n) : W i = w (e i) := by simp [W]
  have hS (i : Fin n) : S i = score (e i) := by simp [S]
  have data := quantile_pivots (w := W) (surplus := S) (n := n)
    (fun i hi => (hW ⟨i, hi⟩).symm ▸ hw _) (fun i hi j hj hij => by
      rw [hS ⟨i, hi⟩, hS ⟨j, hj⟩]
      exact horder (show (⟨i, hi⟩ : Fin n) ≤ ⟨j, hj⟩ from hij))
    hδ (hm.trans_eq (sum_reindex e hW).symm)
  obtain ⟨hnorm, hbound, hcommon, hgood⟩ := data
  let p (v : V) := pivotProbability W δ (e.symm v)
  let top := univ.filter (fun v : V => (e.symm v).val ∈ feedbackSet W δ n)
  refine ⟨p, top, ?_, ?_, ?_, ?_⟩
  · rw [← hnorm]
    exact (sum_reindex e (fun i => by simp only [p, Equiv.symm_apply_apply])).symm
  · intro v
    simpa only [hW (e.symm v), Equiv.apply_symm_apply] using hbound _ (e.symm v).isLt
  · apply hcommon.trans_eq
    calc
      ∑ i ∈ feedbackSet W δ n, W i =
          ∑ i ∈ range n, if i ∈ feedbackSet W δ n then W i else 0 := by
        rw [← sum_filter]
        congr 1
        ext i
        simp only [feedbackSet, mem_filter, mem_range]
        exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
      _ = ∑ v ∈ top, w v := by
        rw [sum_filter]
        apply sum_reindex e
        intro i
        simp only [hW, Equiv.symm_apply_apply]
  · intro v hp
    obtain ⟨ha, hb⟩ := hgood _ (e.symm v).isLt hp
    constructor
    · rw [sum_filter] at ha ⊢
      apply lt_of_eq_of_lt _ ha
      symm
      apply sum_reindex e
      intro i
      simp only [hS, hW, Equiv.apply_symm_apply]
    · intro j hj
      have hmj : (e.symm j).val ∈ feedbackSet W δ n := (mem_filter.mp hj).2
      simpa only [hS, Equiv.apply_symm_apply] using hb _ hmj

/-- Quantile pivot distribution on all the active vertices. Only positive surpluses
can be chosen or enter the common feedback band; both statements hold at ties. -/
theorem positive_surplus_pivots {V : Type*} [Fintype V]
    (w score : V → K) {δ : K} (hw : ∀ v, 0 ≤ w v) (hδ : 0 < δ)
    (hm : δ ≤ ∑ v ∈ univ.filter (fun v => 0 < score v), w v) :
    ∃ (p : V → K) (top : Finset V),
      ∑ v, p v = 1 ∧ (∀ v, 0 ≤ p v ∧ p v ≤ 2 * w v / δ) ∧
      δ / 2 ≤ ∑ v ∈ top, w v ∧ (∀ j ∈ top, 0 < score j) ∧
      ∀ v, 0 < p v → 0 < score v ∧
        (∑ j ∈ univ.filter (fun j => score v < score j), w j) < δ ∧
        ∀ j ∈ top, score v ≤ score j := by
  classical
  let u (v : V) := if 0 < score v then w v else 0
  have hu (v : V) : 0 ≤ u v := by
    change 0 ≤ if 0 < score v then w v else 0
    split_ifs <;> simp [hw v]
  have hle (v : V) : u v ≤ w v := by
    change (if 0 < score v then w v else 0) ≤ w v
    split_ifs <;> simp [hw v]
  rw [sum_filter] at hm
  obtain ⟨p, top, hp, hb, hmass, ht⟩ := exists_quantile_pivots u score hu hδ hm
  refine ⟨p, top.filter (fun j => 0 < score j), hp, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hb i).1, (hb i).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hle i) (by norm_num)) hδ.le)⟩
  · rwa [sum_filter]
  · intro j hj
    exact (mem_filter.mp hj).2
  · intro i hpi
    have hi : 0 < score i := by
      by_contra! hn
      have hupper := (hb i).2
      simp only [u, not_lt_of_ge hn, ite_false, mul_zero, zero_div] at hupper
      exact (not_le_of_gt hpi) hupper
    obtain ⟨hadm, htop⟩ := ht i hpi
    refine ⟨hi, ?_, fun j hj => htop _ (mem_filter.mp hj).1⟩
    apply lt_of_eq_of_lt _ hadm
    apply sum_congr rfl
    intro j hj
    simp [u, hi.trans (mem_filter.mp hj).2]

end Quantile

/-! ## Tuple sampling and local-expert probe gain -/

section Sampling

variable {V : Type*}

/-- Weight of an ordered tuple of independent draws from the vertex distribution. -/
@[expose] def drawWeight {n : ℕ} (p : V → ℚ) (x : Fin n → V) : ℚ := ∏ j, p (x j)

/-- Product draw weights are nonnegative when `p` is nonnegative. -/
theorem drawWeight_nonneg {n : ℕ} {p : V → ℚ} (hp : ∀ v, 0 ≤ p v) (x : Fin n → V) :
    0 ≤ drawWeight p x :=
  Finset.prod_nonneg fun j _ => hp (x j)

variable [Fintype V]

/-- Independent product draw weights sum to `1` when `p` sums to `1`. -/
theorem sum_drawWeight {n : ℕ} {p : V → ℚ} (hp : ∑ v, p v = 1) :
    ∑ x : Fin n → V, drawWeight p x = 1 := by
  simpa [drawWeight, hp] using
    (Fintype.prod_sum (κ := fun _ : Fin n => V) (fun _ v => p v)).symm

section MissTuples

variable [DecidableEq V]

/-- Tuples with no member of the specified set in any coordinate. -/
@[expose] def missTuples (n : ℕ) (good : Finset V) : Finset (Fin n → V) :=
  Fintype.piFinset fun _ => goodᶜ

/-- Membership in `missTuples n good` holds iff no coordinate lies in `good`. -/
@[simp]
theorem mem_missTuples {n : ℕ} (good : Finset V) (x : Fin n → V) :
    x ∈ missTuples n good ↔ ∀ j, x j ∉ good := by
  simp [missTuples, Fintype.mem_piFinset]

/-- Membership in `(missTuples n good)ᶜ` holds iff some coordinate lies in `good`. -/
theorem mem_hitTuples {n : ℕ} (good : Finset V) (x : Fin n → V) :
    x ∈ (missTuples n good)ᶜ ↔ ∃ j, x j ∈ good := by
  classical
  simp

/-- Probability that `n` independent draws all miss `good`. -/
theorem tuple_miss_mass {p : V → ℚ} (hp : ∑ v, p v = 1) (good : Finset V) (n : ℕ) :
    ∑ x ∈ missTuples n good, drawWeight p x = (1 - ∑ v ∈ good, p v) ^ n := by
  have hm := Finset.sum_add_sum_compl good p
  rw [hp] at hm
  have hc : ∑ v ∈ goodᶜ, p v = 1 - ∑ v ∈ good, p v := by linarith
  simpa only [drawWeight, missTuples, ← hc] using (Finset.sum_pow' goodᶜ p n).symm

/-- Probability that at least one of `n` independent draws hits `good`. -/
theorem tuple_hit_mass {p : V → ℚ} (hp : ∑ v, p v = 1) (good : Finset V) (n : ℕ) :
    ∑ x ∈ (missTuples n good)ᶜ, drawWeight p x = 1 - (1 - ∑ v ∈ good, p v) ^ n := by
  have hm := Finset.sum_add_sum_compl (missTuples n good) (drawWeight p)
  rw [sum_drawWeight hp, tuple_miss_mass hp] at hm
  linarith

end MissTuples

/-- Expected probe gain when a hit pays at least one and all missed tuples pay at least `b`. -/
theorem expected_gain_of_hit {n : ℕ} (p : V → ℚ) (hp₀ : ∀ v, 0 ≤ p v)
    (hp : ∑ v, p v = 1) (good : Finset V) (gain : (Fin n → V) → ℚ) (b : ℚ)
    (hit : ∀ x, (∃ j, x j ∈ good) → 1 ≤ gain x)
    (miss : ∀ x, (∀ j, x j ∉ good) → b ≤ gain x) :
    1 - (1 - b) * (1 - ∑ v ∈ good, p v) ^ n ≤
      ∑ x, drawWeight p x * gain x := by
  classical
  let S := missTuples n good
  have hb : ∑ x ∈ S, drawWeight p x * b ≤ ∑ x ∈ S, drawWeight p x * gain x :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (miss x ((mem_missTuples good x).mp hx)) (drawWeight_nonneg hp₀ x)
  have ht : ∑ x ∈ Sᶜ, drawWeight p x ≤ ∑ x ∈ Sᶜ, drawWeight p x * gain x := by
    apply Finset.sum_le_sum
    intro x hx
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (hit x ((mem_hitTuples good x).mp hx)) (drawWeight_nonneg hp₀ x)
  have hsum := add_le_add hb ht
  rw [← Finset.sum_mul, Finset.sum_add_sum_compl] at hsum
  change (∑ x ∈ missTuples n good, drawWeight p x) * b +
      (∑ x ∈ (missTuples n good)ᶜ, drawWeight p x) ≤ _ at hsum
  rw [tuple_miss_mass hp, tuple_hit_mass hp] at hsum
  linarith

/-- In the high-surplus case the top band has probability at least `δ / 2 = 1 / 32`. -/
theorem high_surplus_expected_gain (p : V → ℚ) (hp₀ : ∀ v, 0 ≤ p v)
    (hp : ∑ v, p v = 1) (good : Finset V) (mass : 1 / 32 ≤ ∑ v ∈ good, p v)
    (gain : (Fin 64 → V) → ℚ) (hit : ∀ x, (∃ j, x j ∈ good) → 1 ≤ gain x)
    (lb : ∀ x, -1 ≤ gain x) : 1 / 2 ≤ ∑ x, drawWeight p x * gain x := by
  classical
  have hc := Finset.sum_add_sum_compl good p
  rw [hp] at hc
  have h₀ : 0 ≤ 1 - ∑ v ∈ good, p v := by
    have hn : 0 ≤ ∑ v ∈ goodᶜ, p v := Finset.sum_nonneg fun v _ => hp₀ v
    linarith
  have hw : 1 - ∑ v ∈ good, p v ≤ 31 / 32 := by linarith
  have hd := pow_le_pow_left₀ h₀ hw 64
  have he := expected_gain_of_hit p hp₀ hp good gain (-1) hit (fun x _ => lb x)
  have h64 : (31 / 32 : ℚ) ^ 64 ≤ 1 / 4 := by norm_num
  linarith

/-- A low-surplus passing probe never loses; all tuples with a positive-surplus draw win. -/
theorem low_surplus_expected_gain (k : ℕ) (p : V → ℚ) (hp₀ : ∀ v, 0 ≤ p v)
    (hp : ∑ v, p v = 1) (good : Finset V) (gain : (Fin (k + 1) → V) → ℚ)
    (hit : ∀ x, (∃ j, x j ∈ good) → 1 ≤ gain x) (lb : ∀ x, 0 ≤ gain x) :
    ∑ v ∈ good, p v ≤ ∑ x, drawWeight p x * gain x := by
  classical
  have hc := Finset.sum_add_sum_compl good p
  rw [hp] at hc
  have hg : 0 ≤ ∑ v ∈ good, p v := Finset.sum_nonneg fun v _ => hp₀ v
  have hm : 0 ≤ ∑ v ∈ goodᶜ, p v := Finset.sum_nonneg fun v _ => hp₀ v
  have h₀ : 0 ≤ 1 - ∑ v ∈ good, p v := by linarith
  have h₁ : 1 - ∑ v ∈ good, p v ≤ 1 := by linarith
  have hw := pow_le_one₀ h₀ h₁ (n := k)
  have hz := mul_le_mul_of_nonneg_right hw h₀
  have he := expected_gain_of_hit p hp₀ hp good gain 0 hit (fun x _ => lb x)
  rw [pow_succ] at he
  linarith

/-- With positive total active mass, normalizing gives the distribution used in every probe. -/
theorem active_distribution {m : V → ℚ} (hm : ∀ v, 0 ≤ m v) (hM : 0 < ∑ v, m v) :
    (∀ v, 0 ≤ m v / ∑ i, m i) ∧ ∑ v, (m v / ∑ i, m i) = 1 := by
  constructor
  · exact fun v => div_nonneg (hm v) hM.le
  · rw [← Finset.sum_div, div_self hM.ne']

/-- Normalizing active mass at most one increases the probability of each subset. -/
theorem active_subset_mass {m : V → ℚ} (hm : ∀ v, 0 ≤ m v) (hM : 0 < ∑ v, m v)
    (hM₁ : ∑ v, m v ≤ 1) (good : Finset V) :
    ∑ v ∈ good, m v ≤ ∑ v ∈ good, m v / ∑ i, m i := by
  rw [← Finset.sum_div, le_div_iff₀ hM]
  have h := mul_le_mul_of_nonneg_left hM₁
    (Finset.sum_nonneg (s := good) (fun v _ => hm v))
  simpa only [mul_one] using h

/-- A positive-surplus hit excludes the outside option. All allocated goods then
dominate the hit, so equality of their feedback signs makes the gain one. -/
theorem gain_eq_one_of_pivot_hit {n : ℕ} (x : Fin n → V) (surplus label f : V → ℚ)
    (out pivot : ℚ) (f₀ : ∀ i, 0 ≤ f i) (out₀ : 0 ≤ out)
    (mass : (∑ i, f i) + out = 1)
    (outMax : 0 < out → ∀ j, surplus (x j) ≤ 0)
    (maximal : ∀ i, 0 < f i → ∀ j, surplus (x j) ≤ surplus i)
    (correct : ∀ i, 0 < f i → pivot ≤ surplus i → label i = 1)
    (hit : ∃ j, pivot ≤ surplus (x j) ∧ 0 < surplus (x j)) :
    ∑ i, f i * label i = 1 := by
  obtain ⟨j, hj, hpos⟩ := hit
  have ho : out = 0 := le_antisymm (le_of_not_gt (fun h => hpos.not_ge (outMax h j))) out₀
  calc
    ∑ i, f i * label i = ∑ i, f i := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (f₀ i).eq_or_lt with h | h
      · simp [← h]
      · rw [correct i h (hj.trans (maximal i h j)), mul_one]
    _ = 1 := by simpa [ho] using mass

/-- If all eligible maximizing goods have correct feedback, the gain is nonnegative
even when the zero-surplus outside option receives positive mass. -/
theorem gain_nonneg_of_correct_maxima (surplus label f : V → ℚ) (f₀ : ∀ i, 0 ≤ f i)
    (beatsOutside : ∀ i, 0 < f i → 0 ≤ surplus i)
    (correct : ∀ i, 0 < f i → 0 ≤ surplus i → label i = 1) :
    0 ≤ ∑ i, f i * label i := by
  apply Finset.sum_nonneg
  intro i _
  rcases (f₀ i).eq_or_lt with h | h
  · simp [← h]
  · simpa [correct i h (beatsOutside i h)] using h.le

/-- Even without feedback guarantees, a subprobability allocation with signs in `[-1, 1]`
has gain at least `-1`. -/
theorem gain_ge_neg_one (label f : V → ℚ) (f₀ : ∀ i, 0 ≤ f i)
    (mass : ∑ i, f i ≤ 1) (sign : ∀ i, -1 ≤ label i) :
    -1 ≤ ∑ i, f i * label i := by
  have h : ∑ i, f i * (-1) ≤ ∑ i, f i * label i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sign i) (f₀ i)
  rw [← Finset.sum_mul] at h
  linarith

/-- Local expert allocations give mass only to the goods maximizing the tuple surplus and the
outside option, whose surplus is zero. The goods in a tuple may repeat. -/
structure ProbeAllocation (n : ℕ) (surplus : V → ℚ) where
  /-- Allocation weight placed on each active good `i` for a given `n`-tuple `x`. -/
  weight : (Fin n → V) → V → ℚ
  /-- Allocation weight placed on the zero-surplus outside option for tuple `x`. -/
  outside : (Fin n → V) → ℚ
  /-- Inside allocation weights are nonnegative. -/
  nonneg : ∀ x i, 0 ≤ weight x i
  /-- Outside-option allocation weight is nonnegative. -/
  outside_nonneg : ∀ x, 0 ≤ outside x
  /-- Inside and outside allocation weights sum to `1`. -/
  total : ∀ x, (∑ i, weight x i) + outside x = 1
  /-- Positive inside weight is supported exclusively on coordinates appearing in `x`. -/
  supported : ∀ x i, 0 < weight x i → ∃ j, x j = i
  /-- Positive outside-option weight implies every tuple coordinate has nonpositive surplus. -/
  outside_max : ∀ x, 0 < outside x → ∀ j, surplus (x j) ≤ 0
  /-- Every good receiving positive weight maximizes surplus across the tuple `x`. -/
  inside_max : ∀ x i, 0 < weight x i → ∀ j, surplus (x j) ≤ surplus i
  /-- Every good receiving positive weight has nonnegative surplus. -/
  beats_outside : ∀ x i, 0 < weight x i → 0 ≤ surplus i

/-- The local-expert estimate for either kind of passing probe. The high-surplus branch
uses the common top band of the quantile construction; its raw mass is at least `1 / 32`.
The labels are multiplied by the hidden sign, so correct feedback is represented by one. -/
theorem passing_probe_expected_gain (m surplus label : V → ℚ)
    (A : ProbeAllocation 64 surplus) (hm : ∀ i, 0 ≤ m i) (hm₀ : 0 < ∑ i, m i)
    (hm₁ : ∑ i, m i ≤ 1) (hsign : ∀ i, -1 ≤ label i)
    (pos : Finset V) (hpos : ∀ i, i ∈ pos ↔ 0 < surplus i)
    (low : (∑ i ∈ pos, m i) ≤ 1 / 16 → ∀ i, 0 ≤ surplus i → label i = 1)
    (high : 1 / 16 < ∑ i ∈ pos, m i → ∃ (band : Finset V) (pivot : ℚ),
      1 / 32 ≤ ∑ i ∈ band, m i ∧
      (∀ i ∈ band, pivot ≤ surplus i ∧ 0 < surplus i) ∧
      (∀ i, pivot ≤ surplus i → label i = 1)) :
    (∑ i ∈ pos, m i) / 2 ≤
      ∑ x : Fin 64 → V, drawWeight (fun i => m i / ∑ j, m j) x *
        ∑ i, A.weight x i * label i := by
  let p (i : V) := m i / ∑ j, m j
  let gain (x : Fin 64 → V) := ∑ i, A.weight x i * label i
  have ⟨hp₀, hp⟩ := active_distribution hm hm₀
  have hraw : ∑ i ∈ pos, m i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ pos)
      (fun i _ _ => hm i)).trans hm₁
  by_cases hlo : (∑ i ∈ pos, m i) ≤ 1 / 16
  · have hl := low hlo
    have uniform : ∀ x, 0 ≤ gain x := fun x =>
      gain_nonneg_of_correct_maxima surplus label (A.weight x) (A.nonneg x)
        (A.beats_outside x) (fun i _ hs => hl i hs)
    have wins : ∀ x : Fin 64 → V, (∃ j, x j ∈ pos) → 1 ≤ gain x := by
      rintro x ⟨j, hj⟩
      have hpos' := (hpos (x j)).mp hj
      exact (gain_eq_one_of_pivot_hit x surplus label (A.weight x) (A.outside x) 0
        (A.nonneg x) (A.outside_nonneg x) (A.total x) (A.outside_max x)
        (A.inside_max x) (fun i _ h => hl i h) ⟨j, hpos'.le, hpos'⟩).ge
    have bound := low_surplus_expected_gain 63 p hp₀ hp pos gain wins uniform
    have half : (∑ i ∈ pos, m i) / 2 ≤ ∑ i ∈ pos, m i := by
      have hn := Finset.sum_nonneg (s := pos) (fun i _ => hm i)
      linarith
    exact (half.trans (active_subset_mass hm hm₀ hm₁ pos)).trans bound
  · obtain ⟨band, pivot, hband, hhit, hlabel⟩ := high (lt_of_not_ge hlo)
    have wins : ∀ x : Fin 64 → V, (∃ j, x j ∈ band) → 1 ≤ gain x := by
      rintro x ⟨j, hj⟩
      exact (gain_eq_one_of_pivot_hit x surplus label (A.weight x) (A.outside x) pivot
        (A.nonneg x) (A.outside_nonneg x) (A.total x) (A.outside_max x)
        (A.inside_max x) (fun i _ h => hlabel i h) ⟨j, hhit (x j) hj⟩).ge
    have uniform : ∀ x, -1 ≤ gain x := by
      intro x
      apply gain_ge_neg_one label (A.weight x) (A.nonneg x) _ hsign
      linarith [A.total x, A.outside_nonneg x]
    have bound := high_surplus_expected_gain p hp₀ hp band
      (hband.trans (active_subset_mass hm hm₀ hm₁ band)) gain wins uniform
    change (∑ i ∈ pos, m i) / 2 ≤ ∑ x, drawWeight p x * gain x
    exact (by linarith : (∑ i ∈ pos, m i) / 2 ≤ 1 / 2).trans bound

end Sampling

/-! ## High-surplus probe pivots -/

/-- For a high-surplus probe, choose the pivot distribution before checking any successor.
Every pivot of positive probability is admissible. Success at any such pivot makes the
common upper band correctly labelled and forces the expected gain to be at least `1 / 2`. -/
theorem high_probe_pivots {V : Type*} [Fintype V]
    (m surplus label : V → ℚ) (A : ProbeAllocation 64 surplus) (hm : ∀ i, 0 ≤ m i)
    (hm₀ : 0 < ∑ i, m i) (hm₁ : ∑ i, m i ≤ 1) (hsign : ∀ i, -1 ≤ label i)
    (large : 1 / 16 < ∑ i ∈ Finset.univ.filter (fun i => 0 < surplus i), m i)
    (succeeds : V → Prop)
    (feedback : ∀ v, succeeds v → ∀ i, surplus v ≤ surplus i → label i = 1) :
    ∃ p : V → ℚ, (∑ i, p i) = 1 ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ 2 * m i / (1 / 16)) ∧
      (∀ i, 0 < p i → 0 < surplus i ∧
        (∑ j ∈ Finset.univ.filter (fun j => surplus i < surplus j), m j) < 1 / 16) ∧
      ((∃ i, 0 < p i ∧ succeeds i) →
        1 / 2 ≤ ∑ x : Fin 64 → V, drawWeight (fun i => m i / ∑ j, m j) x *
          ∑ i, A.weight x i * label i) := by
  obtain ⟨p, band, hp, hcap, hmass, hpos, habove⟩ :=
    positive_surplus_pivots m surplus hm (by norm_num : (0 : ℚ) < 1 / 16) large.le
  refine ⟨p, hp, hcap, fun i hi => ⟨(habove i hi).1, (habove i hi).2.1⟩, ?_⟩
  rintro ⟨v, hv, hwin⟩
  let prob (i : V) := m i / ∑ j, m j
  let gain (x : Fin 64 → V) := ∑ i, A.weight x i * label i
  have ⟨hprob₀, hprob⟩ := active_distribution hm hm₀
  have hband : 1 / 32 ≤ ∑ i ∈ band, prob i := by
    have hraw : 1 / 32 ≤ ∑ i ∈ band, m i := by linarith
    exact hraw.trans (active_subset_mass hm hm₀ hm₁ band)
  have wins : ∀ x : Fin 64 → V, (∃ j, x j ∈ band) → 1 ≤ gain x := by
    rintro x ⟨j, hj⟩
    exact (gain_eq_one_of_pivot_hit x surplus label (A.weight x) (A.outside x) (surplus v)
      (A.nonneg x) (A.outside_nonneg x) (A.total x) (A.outside_max x) (A.inside_max x)
      (fun i _ hi => feedback v hwin i hi)
      ⟨j, (habove v hv).2.2 (x j) hj, hpos (x j) hj⟩).ge
  have bounds : ∀ x, -1 ≤ gain x := by
    intro x
    apply gain_ge_neg_one label (A.weight x) (A.nonneg x) _ hsign
    linarith [A.total x, A.outside_nonneg x]
  exact high_surplus_expected_gain prob hprob₀ hprob band hband gain wins bounds

/-! ## Probe tests for low- and high-surplus regimes -/

section Probe

variable {V : Type*} [Fintype V]

/-- The positive-surplus mass of a probe. -/
@[expose] def positiveMass (m surplus : V → ℚ) : ℚ := ∑ i ∈ univ.filter (0 < surplus ·), m i

/-- The fixed normalized tuple distribution used at all probes in a state. -/
@[expose] def tupleDistribution (m : V → ℚ) (x : Fin 64 → V) : ℚ :=
  drawWeight (fun i => m i / ∑ j, m j) x

/-- Signed gain of an expert, with its outside-option allocation excluded. -/
@[expose] def probeGain {surplus : V → ℚ} (A : ProbeAllocation 64 surplus)
    (label : V → ℚ) (x : Fin 64 → V) : ℚ := ∑ i, A.weight x i * label i

/-- Expected signed probe gain is always at least `-1` whenever labels lie above `-1`. -/
theorem probeGain_lower {m surplus label : V → ℚ} (A : ProbeAllocation 64 surplus)
    (hm : ∀ i, 0 ≤ m i) (hM : 0 < ∑ i, m i) (hl : ∀ i, -1 ≤ label i) :
    -1 ≤ weighted (tupleDistribution m) (probeGain A label) := by
  obtain ⟨hp0, hp1⟩ := active_distribution hm hM
  have hq : ∑ x : Fin 64 → V, tupleDistribution m x = 1 := sum_drawWeight hp1
  calc
    (-1 : ℚ) = ∑ x, tupleDistribution m x * (-1) := by rw [← sum_mul, hq, one_mul]
    _ ≤ weighted (tupleDistribution m) (probeGain A label) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (drawWeight_nonneg hp0 x)
      apply gain_ge_neg_one label (A.weight x) (A.nonneg x) _ hl
      linarith [A.total x, A.outside_nonneg x]

/-- A supported transition is inherited (`none`) or chooses a positive-surplus
pivot whose strictly higher-surplus vertices fit the duplication budget. -/
@[expose] def admissibleTest (m surplus : V → ℚ) : Option V → Prop
  | none => positiveMass m surplus ≤ 1 / 16
  | some j =>
      0 < surplus j ∧ (∑ i ∈ univ.filter (fun i => surplus j < surplus i), m i) ≤ 1 / 16

/-- Proof-only selection for testing one shared child call. The distribution is
fixed before choosing a successful pivot. The algorithm observes neither this
selection nor its Boolean classification. -/
structure ProbeTest (m surplus : V → ℚ) (success : Option V → Prop) (G : ℚ) where
  /-- Probability distribution over the inherited state (`none`) and pivot candidates (`some i`). -/
  density : Option V → ℚ
  /-- Boolean flag indicating whether every supported transition failed. -/
  failed : Bool
  /-- Density weights are nonnegative. -/
  nonneg : ∀ j, 0 ≤ density j
  /-- Density weights sum to `1`. -/
  normalized : ∑ j, density j = 1
  /-- Each pivot candidate receives probability at most `32 * m i`. -/
  cap : ∀ i, density (some i) ≤ 32 * m i
  /-- Every positively weighted transition is admissible for the duplication budget. -/
  allowed : ∀ j, 0 < density j → admissibleTest m surplus j
  /-- When `failed = true`, no positively weighted transition succeeds. -/
  all_fail : failed = true → ∀ j, 0 < density j → ¬ success j
  /-- When `failed = false`, the expected gain `G` is at least half the positive-surplus mass. -/
  pass_gain : failed = false → positiveMass m surplus / 2 ≤ G

/-- Construction of both kinds of probe tests from extremal feedback and an
allocation on actual maximizing choices. The high test calls `high_probe_pivots`
so all its pivots and their admissibility follow from the input masses. -/
theorem exists_probe_test (m surplus label : V → ℚ) (A : ProbeAllocation 64 surplus)
    (hm : ∀ i, 0 ≤ m i) (hM0 : 0 < ∑ i, m i) (hM1 : ∑ i, m i ≤ 1)
    (hlabel : ∀ i, -1 ≤ label i) (success : Option V → Prop)
    (inherit : success none → ∀ i, 0 ≤ surplus i → label i = 1)
    (pivot : ∀ j, success (some j) → ∀ i, surplus j ≤ surplus i → label i = 1) :
    Nonempty
      (ProbeTest m surplus success (weighted (tupleDistribution m) (probeGain A label))) := by
  classical
  by_cases hlow : positiveMass m surplus ≤ 1 / 16
  · refine ⟨{ density := fun j => j.elim 1 (fun _ => 0), failed := decide (¬success none)
              nonneg := fun j => by cases j <;> norm_num
              normalized := by simp [Fintype.sum_option]
              cap := fun i => mul_nonneg (by norm_num) (hm i)
              allowed := ?_, all_fail := ?_, pass_gain := ?_ }⟩
    · rintro (_ | i) hj
      · exact hlow
      · exact (lt_irrefl 0 hj).elim
    · rintro hf (_ | i) hj
      · simpa using hf
      · exact (lt_irrefl 0 hj).elim
    · intro hf
      have hw : success none := by simpa using hf
      exact passing_probe_expected_gain m surplus label A hm hM0 hM1 hlabel
        (univ.filter (fun i => 0 < surplus i)) (by simp) (fun _ => inherit hw)
        (fun hh => (not_lt_of_ge hlow hh).elim)
  · have hlarge := lt_of_not_ge hlow
    obtain ⟨p, htotal, hbound, hvalid, hpass⟩ := high_probe_pivots m surplus label A hm hM0 hM1
      hlabel hlarge (fun j => success (some j)) pivot
    let good : Prop := ∃ j, 0 < p j ∧ success (some j)
    let μ : Option V → ℚ := fun j => j.elim 0 p
    refine ⟨{ density := μ, failed := decide (¬good), nonneg := ?_, normalized := ?_
              cap := ?_, allowed := ?_, all_fail := ?_, pass_gain := ?_ }⟩
    · rintro (_ | j)
      · exact le_rfl
      · exact (hbound j).1
    · simpa [μ, Fintype.sum_option] using htotal
    · intro i
      exact (hbound i).2.trans_eq (by ring)
    · rintro (_ | j) hj
      · exact (lt_irrefl 0 hj).elim
      · exact ⟨(hvalid j hj).1, (hvalid j hj).2.le⟩
    · intro hf
      have hn : ¬good := by simpa using hf
      rintro (_ | j) hj hs
      · exact (lt_irrefl 0 hj).elim
      · exact hn ⟨j, hj, hs⟩
    · intro hf
      have hg : good := by simpa using hf
      have hv : positiveMass m surplus ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hm i)).trans hM1
      have hhalf : positiveMass m surplus / 2 ≤ 1 / 2 := by linarith
      exact hhalf.trans (hpass hg)

end Probe

/-! ## Feedback from a successful child at a trial probe -/

section Feedback

open States

/-- Signed baseline shortfall before changing the shift. -/
@[expose] def probeSurplus {I : Type*} (P y : I → ℚ) (h : Bool) (t : ℚ) (i : I) : ℚ :=
  P i - t - signed h (y i)

/-- The new shift depends on the selected pivot and the actual probe prices. -/
@[expose] def pivotShift {I : Type*} (P y : I → ℚ) (h : Bool) (i : I) : ℚ := P i - signed h (y i)

/-- Trial misses use the price threshold expressed in the price's original sign. -/
theorem misses_iff_positive_surplus {I : Type*} (P y : I → ℚ) (h : Bool) (t : ℚ) (i : I) :
    misses h (signed h (P i - t)) (y i) = true ↔ 0 < probeSurplus P y h t i := by
  cases h with
  | false =>
    simp only [misses, probeSurplus, signed, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    constructor <;> intro hlt <;> linarith
  | true =>
    simp only [misses, probeSurplus, signed, ite_true, decide_eq_true_eq]
    constructor <;> intro hlt <;> linarith

/-- An active child state's description in the charging proof, with public
baseline `y`. There are no extra obligations on inactive parent coordinates. -/
@[expose] def childPass {I : Type*} (S : I → Prop) (P y : I → ℚ) (h : Bool)
    (shift : ℚ) (x : I × Bool → ℚ) : Prop :=
  Succeeds (childActive S P y h shift) (fun q => P q.1) x h shift

/-- The feedback labels actually supplied by the two comparisons and any designated tie answer. -/
@[expose] def probeFeedback {I : Type*} (y : I → ℚ) (x : I × Bool → ℚ) (answer : I → Bool)
    (i : I) : Bool := feedback (y i) (parentPrices y x i) (answer i)

private theorem eligible_feedback {I : Type*} {S : I → Prop} {P y : I → ℚ} {h : Bool}
    {t t' : ℚ} {x : I × Bool → ℚ} {answer : I → Bool}
    (hs : t ≤ t') (win : childPass S P y h t' x)
    (valid : ∀ i, y i = parentPrices y x i →
      Extreme S P (parentPrices y x) h t i → answer i = h)
    {i : I} (hi : S i) (good : signed h (y i) ≤ P i - t') : probeFeedback y x answer i = h := by
  let a (j : I) := if y j = parentPrices y x j then answer j else h
  have hc := (succeeds_feedback hs win a (fun j hext => by
    by_cases heq : y j = parentPrices y x j
    · simpa [a, heq] using valid j heq hext
    · simp [a, heq])).2 i hi good
  rcases lt_trichotomy (y i) (parentPrices y x i) with hlt | heq | hgt
  · simpa [probeFeedback, feedback, hlt] using hc
  · simpa [probeFeedback, a, heq] using hc
  · simpa [probeFeedback, feedback, hgt, not_lt_of_gt hgt] using hc

/-- Success with the inherited shift passes all mapped prices at their original
thresholds and supplies the true label at every nonnegative baseline surplus. -/
theorem inherited_feedback {I : Type*} {S : I → Prop} {P y : I → ℚ} {h : Bool}
    {t : ℚ} {x : I × Bool → ℚ} {answer : I → Bool}
    (win : childPass S P y h t x)
    (valid : ∀ i, y i = parentPrices y x i →
      Extreme S P (parentPrices y x) h t i → answer i = h) :
    Succeeds S P (parentPrices y x) h t ∧
      ∀ i, S i → 0 ≤ probeSurplus P y h t i → probeFeedback y x answer i = h := by
  refine ⟨succeeds_parent win, ?_⟩
  intro i hi hsur
  exact eligible_feedback le_rfl win valid hi (sub_nonneg.mp hsur)

/-- Success for a sampled pivot gives correct feedback on the entire upper
surplus set, including ties with the pivot. -/
theorem pivot_feedback {I : Type*} {S : I → Prop} {P y : I → ℚ} {h : Bool}
    {t : ℚ} {x : I × Bool → ℚ} {answer : I → Bool} {k : I}
    (hk : 0 ≤ probeSurplus P y h t k) (win : childPass S P y h (pivotShift P y h k) x)
    (valid : ∀ i, y i = parentPrices y x i →
      Extreme S P (parentPrices y x) h t i → answer i = h) :
    Succeeds S P (parentPrices y x) h (pivotShift P y h k) ∧
      ∀ i, S i → probeSurplus P y h t k ≤ probeSurplus P y h t i →
        probeFeedback y x answer i = h := by
  have hs : t ≤ pivotShift P y h k := by
    dsimp only [pivotShift, probeSurplus] at hk ⊢
    linarith
  refine ⟨succeeds_parent win, ?_⟩
  intro i hi hsur
  apply eligible_feedback hs win valid hi
  dsimp only [pivotShift, probeSurplus] at *
  linarith

/-- The inherited success condition in the Boolean form used by the final-call
median count, with the threshold sign reversed at a negative hidden sign. -/
theorem inherited_mapped_prices_do_not_miss {I : Type*} {S : I → Prop} {P y : I → ℚ}
    {h : Bool} {t : ℚ} {x : I × Bool → ℚ} (win : childPass S P y h t x)
    {i : I} (hi : S i) : misses h (signed h (P i - t)) (parentPrices y x i) = false := by
  have hm := succeeds_parent win i hi
  cases h with
  | false =>
    simp only [signed, Bool.false_eq_true, ite_false] at hm
    simp only [misses, signed, Bool.false_eq_true, ite_false]
    exact decide_eq_false (not_lt_of_ge (by linarith))
  | true =>
    simp only [signed, ite_true] at hm
    simp only [misses, signed, ite_true]
    exact decide_eq_false (not_lt_of_ge hm)

/-- A transcript of the public one-designation queries yields the exact tie
premise used by `inherited_feedback` and `pivot_feedback`. -/
theorem designated_tie_valid {N R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    {I : Type} {p : Path (Fin N) I} {S : I → Prop} {P y : I → ℚ} {t : ℚ}
    (reach : Reachable hidden.positive (priority hidden) (· ∈ hidden.active) p P S t)
    (x : I × Bool → ℚ) (a : I → Bool)
    (run : ∀ i, y i = parentPrices y x i →
      Tree.Reaches hidden (readDesignated p (parentPrices y x) i) (a i)) :
    ∀ i, y i = parentPrices y x i → Extreme S P (parentPrices y x) hidden.positive t i →
      a i = hidden.positive := by
  intro i heq hext
  exact readDesignated_correct hidden reach _ _ hext _ (run i heq)

/-! ## Testing a probe against its actual child states -/

section ActualProbe

variable {V I : Type*}

/-- A correct Boolean feedback label has signed gain one; a disagreement has gain minus one. -/
@[expose] def labelAgreement (h b : Bool) : ℚ := if b = h then 1 else -1

/-- Signed label agreement is always at least `-1`. -/
theorem labelAgreement_lower (h b : Bool) : -1 ≤ labelAgreement h b := by
  simp only [labelAgreement]
  split_ifs <;> norm_num

/-- The inherited or pivot shift, on a finite list of active vertices inside the ambient
price space. The returned child price vector is shared across all choices. -/
@[expose] def trialShift (vertex : V → I) (P y : I → ℚ) (h : Bool) (t : ℚ) : Option V → ℚ
  | none => t
  | some k => pivotShift P y h (vertex k)

/-- The test requires both a legal increase of the shift and the success of the returned
price vector in the indicated child state. On every supported pivot the increase is strict. -/
@[expose] def actualSuccess (vertex : V → I) (S : I → Prop) (P y : I → ℚ) (h : Bool)
    (t : ℚ) (x : I × Bool → ℚ) (j : Option V) : Prop :=
  t ≤ trialShift vertex P y h t j ∧ childPass S P y h (trialShift vertex P y h t j) x

/-- The two definitions of violated mass in the trial coincide after expressing the
threshold in the original price coordinates. -/
theorem positiveMass_eq_violatedMass [Fintype V] (vertex : V → I) (m : V → ℚ)
    (P y : I → ℚ) (h : Bool) (t : ℚ) :
    positiveMass m (fun v => probeSurplus P y h t (vertex v)) =
      violatedMass m h (fun v => signed h (P (vertex v) - t)) (fun v => y (vertex v)) := by
  classical
  rw [positiveMass, sum_filter, violatedMass, weighted]
  apply sum_congr rfl
  intro v _
  have eq := misses_iff_positive_surplus P y h t (vertex v)
  by_cases hit : 0 < probeSurplus P y h t (vertex v)
  · simp [hit, eq.mpr hit]
  · have hm : misses h (signed h (P (vertex v) - t)) (y (vertex v)) = false := by
      cases hm : misses h (signed h (P (vertex v) - t)) (y (vertex v)) with
      | false => rfl
      | true => exact (hit (eq.mp hm)).elim
    simp [hit, hm]

/-- Build the test from the actual shared child prices, baseline, designated tie replies,
and allocations maximizing corrected comparisons. The parameters `vertex` and `live`
let the tuple distribution range over just the active type. -/
theorem actual_probe_test [Fintype V] (vertex : V → I) {S : I → Prop}
    (live : ∀ v, S (vertex v)) (m : V → ℚ) (P y : I → ℚ) (h : Bool) (t : ℚ)
    (x : I × Bool → ℚ) (answer : I → Bool)
    (valid : ∀ i, y i = parentPrices y x i →
      Extreme S P (parentPrices y x) h t i → answer i = h)
    (A : ProbeAllocation 64 (fun v => probeSurplus P y h t (vertex v)))
    (hm : ∀ v, 0 ≤ m v) (hM0 : 0 < ∑ v, m v) (hM1 : ∑ v, m v ≤ 1) :
    Nonempty (ProbeTest m (fun v => probeSurplus P y h t (vertex v))
      (actualSuccess vertex S P y h t x) (weighted (tupleDistribution m)
        (probeGain A (fun v => labelAgreement h (probeFeedback y x answer (vertex v)))))) := by
  apply exists_probe_test m _ _ A hm hM0 hM1 (fun _ => labelAgreement_lower _ _) _
  · intro hs v hv
    have win := (inherited_feedback hs.2 valid).2 (vertex v) (live v) hv
    simp [labelAgreement, win]
  · intro k hs v hv
    have hshift : t ≤ pivotShift P y h (vertex k) := hs.1
    have hk : 0 ≤ probeSurplus P y h t (vertex k) := by
      dsimp only [pivotShift, probeSurplus] at *
      linarith
    have win := (pivot_feedback hk hs.2 valid).2 (vertex v) (live v) hv
    simp [labelAgreement, win]

/-- Supported transitions advance the shift, so a failed test certifies failure of
the actual child prices for each transition of positive probability. -/
theorem failed_actual_child [Fintype V] {vertex : V → I} {S : I → Prop}
    {m : V → ℚ} {P y : I → ℚ} {h : Bool} {t G : ℚ} {x : I × Bool → ℚ}
    (test : ProbeTest m (fun v => probeSurplus P y h t (vertex v))
      (actualSuccess vertex S P y h t x) G)
    (failed : test.failed = true) {j : Option V} (hp : 0 < test.density j) :
    ¬ childPass S P y h (trialShift vertex P y h t j) x := by
  intro win
  apply test.all_fail failed j hp
  refine ⟨?_, win⟩
  cases j with
  | none => exact le_rfl
  | some v =>
    have hs : 0 < probeSurplus P y h t (vertex v) := (test.allowed (some v) hp).1
    dsimp only [probeSurplus, trialShift, pivotShift] at hs ⊢
    linarith

/-- When the finite type indexes the active parent vertices, every supported test state
really fits the child duplication budget. This uses the weights of its cheap and expensive
copies, with strict surplus ties counted only once. -/
theorem supported_child_mass [Fintype V] [DecidableEq V] {m P y : V → ℚ}
    {h : Bool} {t G : ℚ} {success : Option V → Prop}
    (test : ProbeTest m (probeSurplus P y h t) success G)
    (hM : ∑ i, m i ≤ 1) {j : Option V} (hp : 0 < test.density j) :
    ∑ q ∈ Mass.childActive h univ
      (Mass.violators univ (fun i => P i - signed h (y i)) (trialShift id P y h t j)),
        Mass.factor h q.2 * m q.1 ≤ 1 := by
  apply Mass.transition_admissible m h univ _ _ hM
  have ha := test.allowed j hp
  cases j with
  | none =>
    change ∑ i ∈ univ.filter (fun i => t < P i - signed h (y i)), m i ≤ 1 / 16
    change positiveMass m (probeSurplus P y h t) ≤ 1 / 16 at ha
    have same : (univ.filter fun i => t < P i - signed h (y i)) =
        univ.filter (fun i => 0 < probeSurplus P y h t i) := by
      apply filter_congr
      intro i _
      change (t < P i - States.signed h (y i)) ↔ 0 < P i - t - States.signed h (y i)
      constructor <;> intro hlt <;> linarith
    rw [same]
    exact ha
  | some v =>
    change ∑ i ∈ univ.filter (fun i => P v - signed h (y v) < P i - signed h (y i)), m i ≤ 1 / 16
    have same : (univ.filter fun i => P v - signed h (y v) < P i - signed h (y i)) =
        univ.filter (fun i => probeSurplus P y h t v < probeSurplus P y h t i) := by
      apply filter_congr
      intro i _
      change (P v - States.signed h (y v) < P i - States.signed h (y i)) ↔
        P v - t - States.signed h (y v) < P i - t - States.signed h (y i)
      constructor <;> intro hlt <;> linarith
    rw [same]
    exact ha.2

end ActualProbe

end Feedback

/-! ## Charging under induction on the trial tree -/

/-- A deterministic choice of the inherited shift. -/
@[expose] def inheritDensity {V : Type*} (j : Option V) : ℚ := j.elim 1 (fun _ => 0)

/-- The group charge using the child induction hypothesis for each tested state. `transfer` is the
one-step transfer of Lemma 6.1 over admissible pivot distributions capped by `32 * m i`. -/
theorem trial_charge_of_child_states {V F : Type*} [Fintype V] [Fintype F]
    {k : ℕ} (h : Bool) (m t : V → ℚ) (probe out : Calls k → V → ℚ)
    (surplus : Sum (Calls k) (Calls k) → V → ℚ) (label : Calls k → V → ℚ)
    (alloc : ∀ b, ProbeAllocation 64 (surplus (.inl b)))
    (success : Sum (Calls k) (Calls k) → Option V → Prop)
    (w : F → ℚ) (wc : Sum (Calls k) (Calls k) → Option V → F → ℚ)
    (s : Sum (Calls k) (Calls k) → F → ℚ)
    (hm : ∀ i, 0 ≤ m i) (hM : ∑ i, m i ≤ 1) (hMpos : 0 < ∑ i, m i)
    (hw : ∀ e, 0 ≤ w e) (hwSum : ∑ e, w e ≤ 1) (hs : ∀ b e, 0 ≤ s b e)
    (hl : ∀ b i, -1 ≤ label b i)
    (hpMass : ∀ b, positiveMass m (surplus (.inl b)) = violatedMass m h t (probe b))
    (hfMass : ∀ b, positiveMass m (surplus (.inr b)) =
      violatedMass m h t (fun i => oddMedian fun a => probe a i))
    (tested : ∀ b, Nonempty (ProbeTest m (surplus (.inl b)) (success (.inl b))
      (weighted (tupleDistribution m) (probeGain (alloc b) (label b)))))
    (returned : ∃ i, misses h (t i) (oddMedian fun b => out b i) = true)
    (inheritPass : ∀ b, success (.inr b) none → ∀ i, misses h (t i) (out b i) = false)
    (transfer : ∀ b (μ : Option V → ℚ), (∀ o, 0 ≤ μ o) → (∑ o, μ o) = 1 →
      (∀ i, μ (some i) ≤ 32 * m i) → (∀ o, 0 < μ o → admissibleTest m (surplus b) o) →
      ∀ e, weighted μ (fun o => wc b o e) ≤ (8 / (1 / 16 : ℚ) ^ 65) * w e)
    (childIH : ∀ b o, admissibleTest m (surplus b) o →
      ¬ success b o → 1 ≤ weighted (wc b o) (s b)) :
    let σ := (1 / 16 : ℚ) / (32 * (8 / (1 / 16 : ℚ) ^ 65))
    1 ≤ weighted (fun x => (∑ i, m i) ^ 64 / 4 * tupleDistribution m x)
        (fun x => (roundCharge σ
          (weighted (uniform k) (fun b => probeGain (alloc b) (label b) x)) : ℚ)) +
      weighted w (fun e => (roundCharge σ
        (weighted (childWeights (uniform k)) (fun b => s b e)) : ℚ)) := by
  classical
  let T b := Classical.choice (tested b)
  let med := violatedMass m h t (fun i => oddMedian fun b => probe b i)
  let ff (b : Calls k) := decide (med ≤ (1 / 16 : ℚ) ∧ ¬success (.inr b) none)
  let mu : Sum (Calls k) (Calls k) → Option V → ℚ :=
    Sum.elim (fun b => (T b).density) (fun _ => inheritDensity)
  let failed := Sum.elim (fun b => (T b).failed) ff
  have hμ (b) : ∀ o, 0 ≤ mu b o := by
    cases b with
    | inl b => exact (T b).nonneg
    | inr b => rintro (_ | i) <;> norm_num [mu, inheritDensity]
  have hμsum (b) : (∑ o, mu b o) = 1 := by
    cases b with
    | inl b => exact (T b).normalized
    | inr b => simp [mu, inheritDensity, Fintype.sum_option]
  have hμcap (b) (i : V) : mu b (some i) ≤ 32 * m i := by
    cases b with
    | inl b => exact (T b).cap i
    | inr b =>
      change 0 ≤ 32 * m i
      exact mul_nonneg (by norm_num) (hm i)
  have eligible (b) (hb : failed b = true) (o : Option V) (ho : 0 < mu b o) :
      admissibleTest m (surplus b) o ∧ ¬success b o := by
    cases b with
    | inl b => exact ⟨(T b).allowed o ho, (T b).all_fail hb o ho⟩
    | inr b =>
      have hn : med ≤ (1 / 16 : ℚ) ∧ ¬success (.inr b) none := by
        simpa [failed, ff] using hb
      cases o with
      | none => exact ⟨(hfMass b).trans_le hn.1, hn.2⟩
      | some i => simp [mu, inheritDensity] at ho
  let q := tupleDistribution m
  obtain ⟨hp0, hp1⟩ := active_distribution hm hMpos
  have hq (x : Fin 64 → V) : 0 ≤ q x := drawWeight_nonneg hp0 x
  have hqsum : ∑ x, q x = 1 := sum_drawWeight hp1
  have hloc : ∑ x, (∑ i, m i) ^ 64 / 4 * q x ≤ 1 := by
    rw [← mul_sum, hqsum, mul_one]
    have hp := pow_le_one₀ hMpos.le hM (n := 64)
    linarith
  apply failed_price_trial 64 (1 / 16) (by norm_num) (by norm_num) h m t probe out q w
    (fun b => probeGain (alloc b) (label b)) (fun b e => weighted (mu b) (fun o => wc b o e)) s
    (fun b => (T b).failed) ff hm hM hq hw hloc hwSum returned _ _ _ hs _ _
  · intro hsmall b hb
    have hwin : success (.inr b) none := by
      by_contra hn
      have hf : ff b = true := decide_eq_true ⟨hsmall, hn⟩
      simp [hf] at hb
    exact inheritPass b hwin
  · intro b hb
    rw [← hpMass b]
    exact (T b).pass_gain hb
  · exact fun b _ => probeGain_lower (alloc b) hm hMpos (hl b)
  · intro b hb
    exact transfer b (mu b) (hμ b) (hμsum b) (hμcap b) (fun o ho => (eligible b hb o ho).1)
  · intro b hb
    apply charge_mixture (mu b) (wc b) (s b) (hμ b) (hμsum b)
    exact fun o ho => childIH b o (eligible b hb o ho).1 (eligible b hb o ho).2

end Charging

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
