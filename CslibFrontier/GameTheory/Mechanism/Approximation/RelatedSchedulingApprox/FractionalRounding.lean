/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox.LowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional Allocation, Coupled Randomized Rounding, and Greedy Rounding (NRTV Ch. 12)

Formalizes Definitions 12.4 and 12.7, Lemmas 12.5–12.6, Theorem 12.8, and Exercise 12.3 of
[Lavi2007] (pp. 306–308 and p. 328):

* Sequential fractional schedule `fracJobWork` / `fracLoadSorted` / `fracWork`: completeness,
  feasibility, two-machine splitting, unit-cost antitonicity (correcting the printed speed-direction
  typo on p. 307), and compactly supported integrable tails.
* Coupled uniform-threshold randomized rounding `coupledRoundSorted` / `coupledRoundAlloc` /
  `coupledRoundMechanism` / `coupledRoundExPostPayment`: ex-post `2`-approximation, unbiased
  expected work `fracWork`, truthfulness in expectation, and individual rationality in expectation
  under the deterministic payment `(coupledRoundMechanism w).payment` (which is not ex-post
  individually rational), together with truthfulness in expectation and ex-post individual
  rationality under the realized-cost randomized variant `coupledRoundExPostPayment` of
  `archerTardosPayment` (matching the expected payment of [Lavi2007], Theorem 12.2 /
  [ArcherTardos2001]).
* Natural deterministic greedy rounding `greedyRoundAlloc`: deterministic `2`-approximation yet
  non-monotone (`not_isAntitoneWork_greedyRoundWork`).

## Main definitions

* `Cslib.GameTheory.Mechanism.RelatedScheduling.fracJobWork`, `fracLoadSorted`, `fracWork`:
  fractional job-to-machine work overlap and sorted/unsorted fractional machine loads.
* `Cslib.GameTheory.Mechanism.RelatedScheduling.firstFracMachine`, `firstFracRatio`,
  `coupledRoundSorted`, `coupledRoundAlloc`, `coupledRoundMechanism`,
  `coupledRoundExPostPayment`, `greedyRoundAlloc`:
  coupled randomized rounding (with both deterministic expected-load payments and the realized-cost
  randomized ex-post individually rational variant) and deterministic greedy rounding.

## Main results

* `sum_fracJobWork_jobs`, `sum_fracJobWork_eq`, `job_div_speed_le_makespanLB_of_fracJobWork_pos`,
  `fracJobWork_support_adjacent`, `fracWork_isAntitoneWork`, `fracWork_eq_zero_of_large_cost`,
  `fracWork_hasIntegrableTail`: **Lemmas 12.5–12.6** ([Lavi2007], p. 307).
* `relatedMakespan_coupledRoundAlloc_le`, `optRelatedMakespan_le_two_mul_makespanLBOf`,
  `integrableOn_work_coupledRoundAlloc`, `integral_work_coupledRoundAlloc`,
  `integral_utility_coupledRoundAlloc`, `integral_coupledRoundExPostPayment`,
  `integral_exPostUtility_coupledRoundAlloc`, `coupledRoundMechanism_isDSIC`,
  `coupledRoundMechanism_isIR`, `expectedUtility_coupledRoundAlloc_le`,
  `expectedUtility_coupledRoundAlloc_nonneg`, `exPostUtility_coupledRoundAlloc_nonneg`,
  `expectedExPostUtility_coupledRoundAlloc_le`, `coupledRoundAlloc_approx_and_expectedIncentives`:
  **Theorem 12.8** ([Lavi2007], pp. 307–308; the polynomial-time clause is omitted and tracked
  under `#7789`), together with the realized-cost randomized ex-post individually rational variant
  of `archerTardosPayment` matching the expected payment of [Lavi2007], Theorem 12.2 /
  [ArcherTardos2001].
* `relatedMakespan_greedyRoundAlloc_le`, `not_isAntitoneWork_greedyRoundWork`: **Exercise 12.3**
  ([Lavi2007], p. 328).
-/

open MeasureTheory Finset

public section

namespace Cslib.GameTheory.Mechanism.RelatedScheduling

/-! ### Fractional Allocation (Definition 12.4, Lemmas 12.5–12.6) -/

section SortedFractional

variable {m n : ℕ}

private def intervalOverlap (a b c d : ℝ) : ℝ :=
  max 0 (min b d - max a c)

private theorem intervalOverlap_eq_clamp_sub {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    intervalOverlap a b c d = min b (max a d) - min b (max a c) := by
  simp only [intervalOverlap, min_def, max_def]
  split_ifs <;> linarith

private theorem sum_intervalOverlap_fin {k : ℕ} (L R : ℝ) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin k, intervalOverlap L R (∑ r : Fin k with r < i, f r)
        (∑ r : Fin k with r ≤ i, f r) =
      intervalOverlap L R 0 (∑ r : Fin k, f r) := by
  rcases le_total L R with hLR | hRL
  · let F (j : ℕ) : ℝ := min R (max L (∑ r : Fin k with r.val < j, f r))
    have hterm (i : Fin k) :
        intervalOverlap L R (∑ r : Fin k with r < i, f r) (∑ r : Fin k with r ≤ i, f r) =
          F (i.val + 1) - F i.val := by
      have hle_eq : (∑ r : Fin k with r ≤ i, f r) = ∑ r : Fin k with r.val < i.val + 1, f r :=
        Finset.sum_congr (by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.lt_succ_iff.symm) fun _ _ => rfl
      rw [hle_eq]
      exact intervalOverlap_eq_clamp_sub hLR (Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr => Finset.mem_filter.mpr
          ⟨Finset.mem_univ r, Nat.lt_succ_of_lt (Finset.mem_filter.mp hr).2⟩)
        fun r _ _ => hf r)
    rw [Finset.sum_congr rfl fun i _ => hterm i,
      Fin.sum_univ_eq_sum_range (fun j => F (j + 1) - F j), Finset.sum_range_sub F k,
      show F k = min R (max L (∑ r : Fin k, f r)) by simp [F],
      show F 0 = min R (max L 0) by simp [F],
      intervalOverlap_eq_clamp_sub hLR (Finset.sum_nonneg fun r _ => hf r)]
  · have h0 (a b : ℝ) : intervalOverlap L R a b = 0 :=
      max_eq_left (sub_nonpos.mpr ((min_le_left R b).trans (hRL.trans (le_max_left L a))))
    simp [h0]

/-- Work of sorted job `j` fractionally assigned to sorted machine `i` ([Lavi2007], Definition
12.4, p. 306): the overlap length of job `j`'s interval `[jobBefore p j, jobPrefix p j]` with
machine `i`'s capacity interval `[T_LB * speedBefore s i, T_LB * speedPrefix s i]`. -/
@[expose] noncomputable def fracJobWork [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) (i : Fin m) : ℝ :=
  let T := makespanLB p s
  max 0 (min (jobPrefix p j) (T * speedPrefix s i) - max (jobBefore p j) (T * speedBefore s i))

/-- Fractional job work is nonnegative. -/
theorem fracJobWork_nonneg [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) (i : Fin m) :
    0 ≤ fracJobWork p s j i :=
  le_max_left 0 _

/-- Fractional work of sorted job `j` on any single machine cannot exceed `p j`. -/
theorem fracJobWork_le [NeZero m] {p : Fin n → ℝ} {j : Fin n} (hpj : 0 ≤ p j)
    (s : Fin m → ℝ) (i : Fin m) : fracJobWork p s j i ≤ p j := by
  refine max_le hpj ?_
  linarith [jobPrefix_eq_jobBefore_add p j,
    min_le_left (jobPrefix p j) (makespanLB p s * speedPrefix s i),
    le_max_left (jobBefore p j) (makespanLB p s * speedBefore s i)]

private theorem lt_of_fracJobWork_pos [NeZero m] {p : Fin n → ℝ} {s : Fin m → ℝ} {j : Fin n}
    {i : Fin m} (h : 0 < fracJobWork p s j i) :
    jobBefore p j < makespanLB p s * speedPrefix s i ∧
      makespanLB p s * speedBefore s i < jobPrefix p j := by
  simp only [fracJobWork, lt_max_iff, lt_self_iff_false, false_or, sub_pos,
    max_lt_iff, lt_min_iff] at h
  exact ⟨h.2.1, h.1.2⟩

/-- Closed-form total fractional load of sorted machine `i` ([Lavi2007], Definition 12.4, p. 306):
`min (T_LB * s i) (max 0 (P - T_LB * speedBefore s i))`. -/
@[expose] noncomputable def fracLoadSorted [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  let T := makespanLB p s
  let P := ∑ j : Fin n, p j
  min (T * s i) (max 0 (P - T * speedBefore s i))

/-- Sum of `fracJobWork` over all jobs equals the closed-form `fracLoadSorted`. -/
theorem sum_fracJobWork_jobs [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (i : Fin m) :
    ∑ j : Fin n, fracJobWork p s j i = fracLoadSorted p s i := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  have hrew : ∑ j : Fin n, fracJobWork p s j i =
      ∑ j : Fin n, intervalOverlap (T * speedBefore s i) (T * speedPrefix s i)
        (∑ k : Fin n with k < j, p k) (∑ k : Fin n with k ≤ j, p k) :=
    Finset.sum_congr rfl fun j _ => by
      simp only [fracJobWork, intervalOverlap, jobPrefix, jobBefore, T]
      rw [min_comm (∑ k with k ≤ j, p k), max_comm (∑ k with k < j, p k)]
  rw [hrew, sum_intervalOverlap_fin _ _ p hp]
  have hC : 0 ≤ T * speedBefore s i := mul_nonneg hT (speedBefore_nonneg (fun l => (hs l).le) i)
  have hcap : 0 ≤ T * s i := mul_nonneg hT (hs i).le
  have hCD : T * speedPrefix s i = T * speedBefore s i + T * s i := by
    rw [speedPrefix_eq_speedBefore_add, mul_add]
  simp only [intervalOverlap, fracLoadSorted, T, max_eq_left hC, hCD, min_def, max_def]
  split_ifs <;> linarith

/-- **Lemma 12.5 (part 1, per-job completeness)** ([Lavi2007], §12.2.1, p. 307):
for every sorted job `j`, the fractional work assigned across machines sums to `p j`. -/
theorem sum_fracJobWork_eq [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (j : Fin n) :
    ∑ i : Fin m, fracJobWork p s j i = p j := by
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  have hrew : ∑ i : Fin m, fracJobWork p s j i =
      ∑ i : Fin m, intervalOverlap (jobBefore p j) (jobPrefix p j)
        (∑ l : Fin m with l < i, T * s l) (∑ l : Fin m with l ≤ i, T * s l) :=
    Finset.sum_congr rfl fun _ _ => by
      simp only [fracJobWork, intervalOverlap, speedBefore, speedPrefix, Finset.mul_sum, T]
  rw [hrew, sum_intervalOverlap_fin _ _ (fun l => T * s l) (fun l => mul_nonneg hT (hs l).le)]
  simp only [intervalOverlap, ← Finset.mul_sum]
  have hB_le : jobPrefix p j ≤ T * ∑ l : Fin m, s l :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hp k).trans
      (sum_jobs_le_makespanLB_mul_sum_speeds hp hs)
  rw [min_eq_left hB_le, max_eq_left (jobBefore_nonneg hp j), jobPrefix_eq_jobBefore_add,
    add_sub_cancel_left, max_eq_right (hp j)]

/-- **Lemma 12.5 (part 2: per-job makespan feasibility)** ([Lavi2007], §12.2.1, p. 307):
if sorted job `j` receives positive fractional work on sorted machine `i`, then
`p j / s i ≤ makespanLB p s`. -/
theorem job_div_speed_le_makespanLB_of_fracJobWork_pos [NeZero m] {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} {i : Fin m} (hpos : 0 < fracJobWork p s j i) :
    p j / s i ≤ makespanLB p s := by
  obtain ⟨ij, hij_p, hij_pref⟩ := exists_jobLB_minimizer p s j
  have hi_le : i ≤ ij := not_lt.mp fun hlt => by
    linarith [(lt_of_fracJobWork_pos hpos).2, (div_le_iff₀ (speedPrefix_pos hs ij)).mp hij_pref,
      mul_le_mul_of_nonneg_left (speedPrefix_le_speedBefore_of_lt (fun l => (hs l).le) hlt)
        (makespanLB_nonneg hp hs)]
  exact (div_le_div_of_nonneg_left (hp j) (hs ij) (hs_anti hi_le)).trans hij_p

/-- Each job receives positive fractional work on at most two consecutive sorted machines:
if `fracJobWork p s j i₁ > 0` and `fracJobWork p s j i₂ > 0`, then `i₂.val ≤ i₁.val + 1`. -/
theorem fracJobWork_support_adjacent [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} {i₁ i₂ : Fin m} (h₁ : 0 < fracJobWork p s j i₁)
    (h₂ : 0 < fracJobWork p s j i₂) :
    i₂.val ≤ i₁.val + 1 := by
  by_contra hgt
  push Not at hgt
  set T := makespanLB p s
  have hT : 0 ≤ T := makespanLB_nonneg hp hs
  let iMid : Fin m := ⟨i₁.val + 1, by omega⟩
  have h1mid : i₁ < iMid := Fin.lt_def.mpr (by simp [iMid])
  have hmid2 : iMid < i₂ := Fin.lt_def.mpr hgt
  have hp_le_mid : p j ≤ T * s iMid := (div_le_iff₀ (hs iMid)).mp <|
    (div_le_div_of_nonneg_left (hp j) (hs i₂) (hs_anti hmid2.le)).trans
      (job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti h₂)
  have hchain : T * speedPrefix s i₁ + T * s iMid ≤ T * speedBefore s i₂ := by
    have h1 := mul_le_mul_of_nonneg_left
      (speedPrefix_le_speedBefore_of_lt (fun l => (hs l).le) h1mid) hT
    have h2 := mul_le_mul_of_nonneg_left
      (speedPrefix_le_speedBefore_of_lt (fun l => (hs l).le) hmid2) hT
    rw [speedPrefix_eq_speedBefore_add, mul_add] at h2
    linarith
  linarith [(lt_of_fracJobWork_pos h₁).1, (lt_of_fracJobWork_pos h₂).2,
    jobPrefix_eq_jobBefore_add p j]

/-! ### Coupled Uniform-Threshold Rounding (Definition 12.7, Theorem 12.8) -/

/-- The earliest sorted machine receiving positive fractional work from job `j` (or machine `0` if
`p j = 0` or no such machine exists). -/
@[expose] noncomputable def firstFracMachine [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) : Fin m :=
  open Classical in
  if h : (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).Nonempty then
    (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).min' h
  else ⟨0, NeZero.pos m⟩

/-- When `0 < p j`, `firstFracMachine p s j` receives positive fractional work and precedes every
other sorted machine receiving positive fractional work from job `j`. -/
theorem firstFracMachine_spec [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) {j : Fin n} (hpj : 0 < p j) :
    0 < fracJobWork p s j (firstFracMachine p s j) ∧
      ∀ i : Fin m, 0 < fracJobWork p s j i → firstFracMachine p s j ≤ i := by
  classical
  have hne : (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fracJobWork p s j)
      (by simpa only [Finset.sum_const_zero, sum_fracJobWork_eq hp hs j] using hpj)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  simp only [firstFracMachine, hne, ↓reduceDIte]
  exact ⟨(Finset.mem_filter.mp (Finset.min'_mem _ hne)).2,
    fun i hi => Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- If sorted machine `i₀` is the earliest machine receiving positive fractional work from job `j`,
then `firstFracMachine p s j = i₀`. -/
theorem firstFracMachine_eq_of_pos [NeZero m] {p : Fin n → ℝ} {s : Fin m → ℝ} {j : Fin n}
    {i₀ : Fin m} (hpos : 0 < fracJobWork p s j i₀)
    (hprev : ∀ k : Fin m, k < i₀ → fracJobWork p s j k = 0) :
    firstFracMachine p s j = i₀ := by
  classical
  have hne : (Finset.univ.filter fun i : Fin m => 0 < fracJobWork p s j i).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hpos⟩⟩
  simp only [firstFracMachine, hne, ↓reduceDIte]
  refine le_antisymm
    (Finset.min'_le _ i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hpos⟩))
    (not_lt.mp fun hlt => ?_)
  have hk := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  rw [hprev _ hlt] at hk
  exact lt_irrefl 0 hk

/-- Fraction of job `j` placed on its first machine `firstFracMachine p s j` (`1` if `p j = 0`). -/
@[expose] noncomputable def firstFracRatio [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (j : Fin n) : ℝ :=
  if p j = 0 then 1 else fracJobWork p s j (firstFracMachine p s j) / p j

/-- Coupled threshold rounding on sorted jobs and machines ([Lavi2007], Definition 12.7, p. 307):
for threshold `α ∈ [0, 1]`, job `j` goes to `i₀ = firstFracMachine p s j` if `α ≤ firstFracRatio`,
and otherwise to `i₀ + 1` (which exists whenever `firstFracRatio < 1`). -/
@[expose] noncomputable def coupledRoundSorted [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ)
    (α : ℝ) (j : Fin n) : Fin m :=
  let i₀ := firstFracMachine p s j
  if α ≤ firstFracRatio p s j then i₀
  else if h : i₀.val + 1 < m then ⟨i₀.val + 1, h⟩ else i₀

private theorem fracJobWork_eq_zero_of_ne_pair [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s) {j : Fin n} (hpj : 0 < p j)
    {i : Fin m} (h1 : i ≠ firstFracMachine p s j)
    (h2 : i.val ≠ (firstFracMachine p s j).val + 1) :
    fracJobWork p s j i = 0 := by
  by_contra hne0
  have hpos : 0 < fracJobWork p s j i := (fracJobWork_nonneg p s j i).lt_of_ne' hne0
  obtain ⟨hfirst_pos, hfirst_min⟩ := firstFracMachine_spec hp hs hpj
  have hle_val : (firstFracMachine p s j).val ≤ i.val := hfirst_min i hpos
  have hadj := fracJobWork_support_adjacent hp hs hs_anti hfirst_pos hpos
  have hval_ne : i.val ≠ (firstFracMachine p s j).val := fun hv => h1 (Fin.ext hv)
  omega

private theorem firstFracRatio_of_pos [NeZero m] {p : Fin n → ℝ} (s : Fin m → ℝ) {j : Fin n}
    (hpj : 0 < p j) :
    firstFracRatio p s j = fracJobWork p s j (firstFracMachine p s j) / p j := by
  simp only [firstFracRatio, hpj.ne', ↓reduceIte]

/-- For nonnegative job weights, `firstFracRatio p s j` lies in `(0, 1]`. -/
theorem firstFracRatio_mem_Ioc [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (j : Fin n) :
    0 < firstFracRatio p s j ∧ firstFracRatio p s j ≤ 1 := by
  rcases (hp j).eq_or_lt with h0 | hpj
  · simp [firstFracRatio, ← h0]
  · rw [firstFracRatio_of_pos s hpj]
    exact ⟨div_pos (firstFracMachine_spec hp hs hpj).1 hpj,
      (div_le_one hpj).mpr (fracJobWork_le (hp j) s _)⟩

/-- At threshold `α = 0` (`greedyRoundAlloc`), every job `j` is assigned to
`firstFracMachine p s j`. -/
theorem coupledRoundSorted_zero_eq_firstFracMachine [NeZero m] (p : Fin n → ℝ)
    (s : Fin m → ℝ) (j : Fin n) :
    coupledRoundSorted p s 0 j = firstFracMachine p s j := by
  have hratio : 0 ≤ firstFracRatio p s j := by
    rcases lt_trichotomy (p j) 0 with hneg | h0 | hpos
    · have hw0 : fracJobWork p s j (firstFracMachine p s j) = 0 :=
        le_antisymm (max_le le_rfl (by
          linarith [jobPrefix_eq_jobBefore_add p j,
            min_le_left (jobPrefix p j) (makespanLB p s * speedPrefix s (firstFracMachine p s j)),
            le_max_left (jobBefore p j) (makespanLB p s * speedBefore s (firstFracMachine p s j))]))
          (fracJobWork_nonneg p s j (firstFracMachine p s j))
      simp only [firstFracRatio, hneg.ne, ↓reduceIte, hw0, zero_div, le_rfl]
    · simp [firstFracRatio, h0]
    · rw [firstFracRatio_of_pos s hpos]
      exact div_nonneg (fracJobWork_nonneg _ _ _ _) hpos.le
  simp only [coupledRoundSorted, hratio, ↓reduceIte]

/-- A job split between its first machine `i₀` and the next machine `i₁ = i₀ + 1` (which carries
the rest of the job) goes to `i₀` exactly when the threshold is at most the first fraction. -/
theorem coupledRoundSorted_eq_ite_of_split [NeZero m] {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {j : Fin n} (hsplit : fracJobWork p s j (firstFracMachine p s j) < p j) :
    ∃ i₁ : Fin m, i₁.val = (firstFracMachine p s j).val + 1 ∧
      fracJobWork p s j i₁ = p j - fracJobWork p s j (firstFracMachine p s j) ∧
      ∀ α, coupledRoundSorted p s α j =
        if α ≤ firstFracRatio p s j then firstFracMachine p s j else i₁ := by
  set i₀ := firstFracMachine p s j
  have hpj : 0 < p j := (fracJobWork_nonneg p s j i₀).trans_lt hsplit
  have hsum := sum_fracJobWork_eq hp hs j
  have hzero (i : Fin m) (h1 : i ≠ i₀) (h2 : i.val ≠ i₀.val + 1) : fracJobWork p s j i = 0 :=
    fracJobWork_eq_zero_of_ne_pair hp hs hs_anti hpj h1 h2
  by_cases hlt_m : i₀.val + 1 < m
  · let i₁ : Fin m := ⟨i₀.val + 1, hlt_m⟩
    rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i hi.1 fun h => hi.2 (Fin.ext h),
      Finset.sum_pair (Fin.ne_of_val_ne (by simp [i₁]))] at hsum
    exact ⟨i₁, rfl, by linarith, fun α => by
      simp only [coupledRoundSorted, hlt_m, ↓reduceDIte, i₀, i₁]⟩
  · rw [Finset.sum_eq_single i₀ (fun i _ hi => hzero i hi fun h => hlt_m (h ▸ i.isLt)) (by simp)]
      at hsum
    linarith

private noncomputable def straddleJobs (p : Fin n → ℝ) (x : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j => jobBefore p j < x ∧ x < jobPrefix p j

private theorem card_straddleJobs_le_one {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (x : ℝ) :
    (straddleJobs p x).card ≤ 1 :=
  Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => by
    simp only [straddleJobs, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · have : jobPrefix p j₁ ≤ jobBefore p j₂ := jobPrefix_le_jobBefore_of_lt hp h
      linarith
    · exact h
    · have : jobPrefix p j₂ ≤ jobBefore p j₁ := jobPrefix_le_jobBefore_of_lt hp h
      linarith

private theorem coupledRoundSorted_excess_pointwise [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : Fin m) (j : Fin n) :
    let T := makespanLB p s
    (if coupledRoundSorted p s α j = i then p j - fracJobWork p s j i else 0) ≤
      (if j ∈ straddleJobs p (T * speedBefore s i) then α * (T * s i) else 0) +
        (if j ∈ straddleJobs p (T * speedPrefix s i) then (1 - α) * (T * s i) else 0) := by
  intro T
  have hTs : 0 ≤ T * s i := mul_nonneg (makespanLB_nonneg hp hs) (hs i).le
  by_cases hj : coupledRoundSorted p s α j = i
  swap
  · simp only [hj, ↓reduceIte]
    split_ifs <;> nlinarith
  simp only [hj, ↓reduceIte]
  rcases (hp j).eq_or_lt with h0p | hpj
  · split_ifs <;> nlinarith [fracJobWork_nonneg p s j i]
  have hfirst := (firstFracMachine_spec hp hs hpj).1
  have hr := firstFracRatio_of_pos s hpj
  rcases (fracJobWork_le (hp j) s (firstFracMachine p s j)).eq_or_lt with hfull | hsplit
  · obtain rfl : firstFracMachine p s j = i := by
      have hα : α ≤ firstFracRatio p s j := by rwa [hr, hfull, div_self hpj.ne']
      rw [← hj, coupledRoundSorted]
      simp only [hα, ↓reduceIte]
    split_ifs <;> nlinarith
  obtain ⟨i₁, hval, hwork₁, hcs⟩ := coupledRoundSorted_eq_ite_of_split hp hs hs_anti hsplit
  have hpos₁ : 0 < fracJobWork p s j i₁ := by linarith
  have hSB : speedBefore s i₁ = speedPrefix s (firstFracMachine p s j) :=
    Finset.sum_congr (by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
      omega) fun _ _ => rfl
  have hmid : jobBefore p j < T * speedBefore s i₁ ∧ T * speedBefore s i₁ < jobPrefix p j :=
    ⟨hSB ▸ (lt_of_fracJobWork_pos hfirst).1, (lt_of_fracJobWork_pos hpos₁).2⟩
  rw [hcs α, hr] at hj
  split_ifs at hj with hα
  · subst hj
    rw [le_div_iff₀ hpj] at hα
    have hpT := (div_le_iff₀ (hs _)).mp
      (job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti hfirst)
    rw [← hSB]
    simp only [straddleJobs, Finset.mem_filter, Finset.mem_univ, true_and, hmid, and_self,
      ↓reduceIte]
    split_ifs <;> nlinarith
  · subst hj
    rw [not_le, div_lt_iff₀ hpj] at hα
    have hpT := (div_le_iff₀ (hs _)).mp
      (job_div_speed_le_makespanLB_of_fracJobWork_pos hp hs hs_anti hpos₁)
    simp only [straddleJobs, Finset.mem_filter, Finset.mem_univ, true_and, hmid, and_self,
      ↓reduceIte, hwork₁]
    split_ifs <;> nlinarith

/-- Key ex-post bound of **Theorem 12.8** ([Lavi2007], pp. 307–308): for every threshold
`α ∈ [0, 1]` and every sorted machine `i`, the rounded work on `i` is at most
`2 * makespanLB p s * s i`. -/
theorem coupledRoundSorted_work_le [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : Fin m) :
    (∑ j : Fin n with coupledRoundSorted p s α j = i, p j) ≤ 2 * makespanLB p s * s i := by
  set T := makespanLB p s
  have hTs : 0 ≤ T * s i := mul_nonneg (makespanLB_nonneg hp hs) (hs i).le
  have hfrac : ∑ j : Fin n with coupledRoundSorted p s α j = i, fracJobWork p s j i ≤ T * s i :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
      fracJobWork_nonneg p s j i).trans ((sum_fracJobWork_jobs hp hs i).trans_le (min_le_left _ _))
  have hexcess :
      ∑ j : Fin n with coupledRoundSorted p s α j = i, (p j - fracJobWork p s j i) ≤ T * s i :=
    calc _ ≤ ∑ j : Fin n,
            ((if j ∈ straddleJobs p (T * speedBefore s i) then α * (T * s i) else 0) +
              (if j ∈ straddleJobs p (T * speedPrefix s i) then (1 - α) * (T * s i) else 0)) := by
          rw [Finset.sum_filter]
          exact Finset.sum_le_sum fun j _ =>
            coupledRoundSorted_excess_pointwise hp hs hs_anti hα0 hα1 i j
      _ = (straddleJobs p (T * speedBefore s i)).card * (α * (T * s i)) +
            (straddleJobs p (T * speedPrefix s i)).card * ((1 - α) * (T * s i)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (α * (T * s i)) + 1 * ((1 - α) * (T * s i)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (by exact_mod_cast card_straddleJobs_le_one hp _)
              (mul_nonneg hα0 hTs))
            (mul_le_mul_of_nonneg_right (by exact_mod_cast card_straddleJobs_le_one hp _)
              (mul_nonneg (sub_nonneg.mpr hα1) hTs))
      _ = T * s i := by ring
  rw [Finset.sum_sub_distrib] at hexcess
  linarith

private theorem integrableOn_and_setIntegral_Icc_piecewise {f : ℝ} (a b : ℝ)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    {g : ℝ → ℝ} (hg1 : ∀ α ∈ Set.Icc (0 : ℝ) f, g α = a)
    (hg2 : ∀ α ∈ Set.Ioc f 1, g α = b) :
    IntegrableOn g (Set.Icc 0 1) volume ∧
      ∫ α in Set.Icc (0 : ℝ) 1, g α = f * a + (1 - f) * b := by
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 f ∪ Set.Ioc f 1 :=
    (Set.Icc_union_Ioc_eq_Icc hf0 hf1).symm
  have hdisj : Disjoint (Set.Icc (0 : ℝ) f) (Set.Ioc f 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
  have hint1 : IntegrableOn g (Set.Icc 0 f) volume :=
    (integrableOn_const (C := a) (hs := by simp [Real.volume_Icc])).congr_fun
      (fun α hα => (hg1 α hα).symm) measurableSet_Icc
  have hint2 : IntegrableOn g (Set.Ioc f 1) volume :=
    (integrableOn_const (C := b) (hs := by simp)).congr_fun
      (fun α hα => (hg2 α hα).symm) measurableSet_Ioc
  refine ⟨hunion ▸ hint1.union hint2, ?_⟩
  rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint1 hint2,
    setIntegral_congr_fun measurableSet_Icc hg1, setIntegral_const,
    setIntegral_congr_fun measurableSet_Ioc hg2, setIntegral_const,
    Measure.real, Measure.real, Real.volume_Icc, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hf0, ENNReal.toReal_ofReal (sub_nonneg.mpr hf1),
    smul_eq_mul, smul_eq_mul]

private theorem integral_coupledRoundSorted_job [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (hs_anti : Antitone s) (r : Fin m) (j : Fin n) :
    IntegrableOn (fun α : ℝ => if coupledRoundSorted p s α j = r then p j else 0)
      (Set.Icc 0 1) volume ∧
      (∫ α in Set.Icc (0 : ℝ) 1, if coupledRoundSorted p s α j = r then p j else 0) =
        fracJobWork p s j r := by
  rcases (hp j).eq_or_lt with hp0 | hpj
  · rw [show (fun α : ℝ => if coupledRoundSorted p s α j = r then p j else 0) = fun _ => 0 from
      funext fun _ => by simp [← hp0],
      le_antisymm ((fracJobWork_le (hp j) s r).trans hp0.ge) (fracJobWork_nonneg p s j r)]
    exact ⟨integrableOn_zero, integral_zero _ _⟩
  set i₀ := firstFracMachine p s j with hi₀
  obtain ⟨hf0, hf1⟩ := firstFracRatio_mem_Ioc hp hs j
  rcases (fracJobWork_le (hp j) s i₀).eq_or_lt with hfull | hsplit
  · have hf : firstFracRatio p s j = 1 := by
      rw [firstFracRatio_of_pos _ hpj, hfull, div_self hpj.ne']
    obtain ⟨hint, heq⟩ := integrableOn_and_setIntegral_Icc_piecewise
      (if i₀ = r then p j else 0) 0 zero_le_one le_rfl
      (g := fun α => if coupledRoundSorted p s α j = r then p j else 0)
      (fun α hα => by simp only [coupledRoundSorted, hf ▸ hα.2, ↓reduceIte, i₀])
      (fun _ hα => absurd hα.2 (not_le.mpr hα.1))
    refine ⟨hint, heq.trans ?_⟩
    rw [one_mul, sub_self, zero_mul, add_zero]
    split_ifs with hir
    · rw [← hir, hfull]
    · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i₀, r})
        fun k _ _ => fracJobWork_nonneg p s j k
      rw [Finset.sum_pair hir, sum_fracJobWork_eq hp hs j, hfull] at this
      linarith [fracJobWork_nonneg p s j r]
  obtain ⟨iNext, hval, hnext_work, hcs⟩ := coupledRoundSorted_eq_ite_of_split hp hs hs_anti hsplit
  rw [← hi₀] at hval hnext_work hcs
  obtain ⟨hint, heq⟩ := integrableOn_and_setIntegral_Icc_piecewise
    (if i₀ = r then p j else 0) (if iNext = r then p j else 0) hf0.le hf1
    (g := fun α => if coupledRoundSorted p s α j = r then p j else 0)
    (fun α hα => by simp only [hcs α, hα.2, ↓reduceIte])
    (fun α hα => by simp only [hcs α, not_le.mpr hα.1, ↓reduceIte])
  refine ⟨hint, heq.trans ?_⟩
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) (Fin.ne_of_val_ne (by omega))
  · rw [← h1, mul_zero, add_zero, firstFracRatio_of_pos _ hpj, div_mul_cancel₀ _ hpj.ne']
  · rw [← h2, mul_zero, zero_add, hnext_work, firstFracRatio_of_pos _ hpj, ← hi₀]
    field_simp
  · rw [mul_zero, mul_zero, add_zero]
    exact (fracJobWork_eq_zero_of_ne_pair hp hs hs_anti hpj (Ne.symm h1)
      fun hv => h2 (Fin.ext (hval.trans hv.symm))).symm

end SortedFractional

section UnsortedFractionalRounding

variable {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M] [Fintype J] [LinearOrder J]

/-- Fractional work assigned to unsorted machine `i : M` on unit-cost profile `c : M → ℝ`
([Lavi2007], Definition 12.4, p. 306). -/
@[expose] noncomputable def fracWork (w : J → ℝ) (c : M → ℝ) (i : M) : ℝ :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let s : M → ℝ := fun k => (c k)⁻¹
  let eM := descOrderEquiv s
  fracLoadSorted (w ∘ descOrderEquiv w) (s ∘ eM) (eM.symm i)

/-- Fractional machine load `fracWork` is nonnegative for nonnegative job weights and positive
costs. -/
theorem fracWork_nonneg {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) : 0 ≤ fracWork w c i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  have hs : ∀ k : Fin (Fintype.card M), 0 < (c (descOrderEquiv (fun r => (c r)⁻¹) k))⁻¹ :=
    fun k => inv_pos.mpr (hc _)
  exact le_min (mul_nonneg (makespanLB_nonneg (fun j => hw _) hs) (hs _).le) (le_max_left 0 _)

/-- **Lemma 12.6** ([Lavi2007], §12.2.1, p. 307, correcting the printed speed-direction typo):
the fractional load `fracWork w` is antitone in each machine's unit cost `c i` (equivalently,
monotone nondecreasing in its speed `s i = 1 / c i`). -/
theorem fracWork_isAntitoneWork {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    IsAntitoneWork (fracWork (M := M) (J := J) w) := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  refine isAntitoneWork_of_inv_mono (g := fun s i =>
    fracLoadSorted (w ∘ descOrderEquiv w) (s ∘ descOrderEquiv s) ((descOrderEquiv s).symm i))
    fun sa hsa i x hx hlt_s => ?_
  set sb := Function.update sa i x
  have hsb : ∀ k, 0 < sb k := update_mem_posCosts hsa i hx
  set α : ℝ := x / sa i
  have hα_pos : 0 < α := div_pos hx (hsa i)
  set p := w ∘ descOrderEquiv w
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  set ea := descOrderEquiv sa
  set eb := descOrderEquiv sb
  set Ta := makespanLB p (sa ∘ ea)
  set Tb := makespanLB p (sb ∘ eb)
  have hTa_le_Tb : Ta ≤ Tb := makespanLB_anti_of_le hp (fun k => hsb (eb k))
    (descOrderEquiv_mono_of_le fun k => by
      rcases eq_or_ne k i with rfl | hne <;> simp [sb, Function.update_of_ne, *, hlt_s.le])
  have hTb_le : Tb ≤ Ta / α := makespanLB_le_div_of_mul_le hp hsa hα_pos fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simp [sb, α, div_mul_cancel₀ _ (hsa k).ne']
    · simpa only [sb, Function.update_of_ne hne] using
        mul_le_of_le_one_left (hsa k).le ((div_lt_one (hsa i)).mpr hlt_s).le
  have hcap_le : Tb * (sb ∘ eb) (eb.symm i) ≤ Ta * (sa ∘ ea) (ea.symm i) := by
    simp only [Function.comp_apply, Equiv.apply_symm_apply, sb, Function.update_self]
    calc Tb * x = Tb * (α * sa i) := by simp [α, div_mul_cancel₀ _ (hsa i).ne']
      _ ≤ (Ta / α) * (α * sa i) := mul_le_mul_of_nonneg_right hTb_le (mul_pos hα_pos (hsa i)).le
      _ = Ta * sa i := by field_simp [hα_pos.ne']
  have hsum_le : speedBefore (sa ∘ ea) (ea.symm i) ≤ speedBefore (sb ∘ eb) (eb.symm i) :=
    (Finset.sum_congr rfl fun l hl =>
      (descOrderEquiv_update_prefix_apply hlt_s (Finset.mem_filter.mp hl).2).symm).trans_le <|
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ l,
          lt_of_lt_of_le (Finset.mem_filter.mp hl).2 (descOrderEquiv_update_prefix_eq hlt_s).2⟩)
        fun l _ _ => (hsb (eb l)).le
  exact min_le_min hcap_le (max_le_max_left 0 (sub_le_sub_left
    ((mul_le_mul_of_nonneg_right hTa_le_Tb
        (speedBefore_nonneg (fun k => (hsa (ea k)).le) _)).trans
      (mul_le_mul_of_nonneg_left hsum_le (makespanLB_nonneg hp fun k => hsb (eb k)))) _))

/-- Coupled uniform-threshold randomized rounding allocation on arbitrary finite linearly ordered
machines `M` and jobs `J` ([Lavi2007], Definition 12.7, p. 307). -/
@[expose] noncomputable def coupledRoundAlloc (w : J → ℝ) (c : M → ℝ) (α : ℝ) (j : J) : M :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let s : M → ℝ := fun k => (c k)⁻¹
  let eM := descOrderEquiv s
  let eJ := descOrderEquiv w
  eM (coupledRoundSorted (w ∘ eJ) (s ∘ eM) α (eJ.symm j))

/-- **Theorem 12.8 (ex-post `2`-approximation)** ([Lavi2007], §12.2.1, pp. 307–308): for every
threshold `α ∈ [0, 1]`, `coupledRoundAlloc w c α` achieves makespan at most
`2 * makespanLBOf w c` (hence at most `2 * optRelatedMakespan w c` by
`makespanLBOf_le_optRelatedMakespan`). -/
theorem relatedMakespan_coupledRoundAlloc_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    relatedMakespan w c (coupledRoundAlloc w c α) ≤ 2 * makespanLBOf w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  rw [relatedMakespan_le_iff]
  intro i
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  have hle := coupledRoundSorted_work_le (fun j => hw (eJ j)) (fun k => inv_pos.mpr (hc (eM k)))
    (antitone_comp_descOrderEquiv s) hα0 hα1 (eM.symm i)
  have hci : c i * (s ∘ eM) (eM.symm i) = 1 := by
    simp only [Function.comp_apply, Equiv.apply_symm_apply, s]
    exact mul_inv_cancel₀ (hc i).ne'
  rw [show work w (coupledRoundAlloc w c α) i =
      ∑ j : Fin (Fintype.card J) with coupledRoundSorted (w ∘ eJ) (s ∘ eM) α j = eM.symm i,
        (w ∘ eJ) j from work_comp_equiv w eJ eM _ i]
  calc c i * _
    _ ≤ c i * (2 * makespanLB (w ∘ eJ) (s ∘ eM) * (s ∘ eM) (eM.symm i)) :=
        mul_le_mul_of_nonneg_left hle (hc i).le
    _ = 2 * makespanLBOf w c := by
        rw [show makespanLB (w ∘ eJ) (s ∘ eM) = makespanLBOf w c from rfl]
        linear_combination 2 * makespanLBOf w c * hci

/-- The makespan lower bound `makespanLBOf w c` is within a factor of `2` of `optRelatedMakespan`:
`makespanLBOf w c ≤ optRelatedMakespan w c ≤ 2 * makespanLBOf w c`. -/
theorem optRelatedMakespan_le_two_mul_makespanLBOf {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) :
    optRelatedMakespan w c ≤ 2 * makespanLBOf w c :=
  (optRelatedMakespan_le w c (coupledRoundAlloc w c 0)).trans
    (relatedMakespan_coupledRoundAlloc_le hw hc le_rfl zero_le_one)

/-- The rounded machine load `α ↦ work w (coupledRoundAlloc w c α) i` is integrable on
`Set.Icc 0 1`. -/
theorem integrableOn_work_coupledRoundAlloc (w : J → ℝ) (c : M → ℝ) (i : M) :
    IntegrableOn (fun α : ℝ => work w (coupledRoundAlloc w c α) i) (Set.Icc 0 1) volume := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  have hwork : (fun α : ℝ => work w (coupledRoundAlloc w c α) i) =
      fun α => ∑ j : J, if coupledRoundAlloc w c α j = i then w j else 0 :=
    funext fun α => by rw [work, Finset.sum_filter]
  rw [hwork]
  refine integrable_finsetSum Finset.univ fun j _ => ?_
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  set i₀ := firstFracMachine (w ∘ eJ) (s ∘ eM) (eJ.symm j)
  set i₁ := if h : i₀.val + 1 < Fintype.card M then ⟨i₀.val + 1, h⟩ else i₀
  have hterm : (fun α : ℝ => if coupledRoundAlloc w c α j = i then w j else 0) =
      Set.piecewise (Set.Iic (firstFracRatio (w ∘ eJ) (s ∘ eM) (eJ.symm j)))
        (fun _ => if eM i₀ = i then w j else 0)
        (fun _ => if eM i₁ = i then w j else 0) :=
    funext fun α => by
      simp only [coupledRoundAlloc, coupledRoundSorted, Set.piecewise, Set.mem_Iic, s, eM, eJ, i₀,
        i₁]
      split_ifs <;> rfl
  rw [hterm]
  exact Integrable.piecewise measurableSet_Iic.nullMeasurableSet
    (integrableOn_const (hs := by simp [Real.volume_Icc])).integrableOn
    (integrableOn_const (hs := by simp [Real.volume_Icc])).integrableOn

/-- **Theorem 12.8 (unbiased expected load)** ([Lavi2007], §12.2.1, pp. 307–308): under uniform
`α ∼ U[0, 1]`, the expected work assigned to every machine `i` by `coupledRoundAlloc` equals its
exact fractional load `fracWork w c i`. -/
theorem integral_work_coupledRoundAlloc {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) :
    ∫ α in Set.Icc (0 : ℝ) 1, work w (coupledRoundAlloc w c α) i = fracWork w c i := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set s : M → ℝ := fun k => (c k)⁻¹
  set eM := descOrderEquiv s
  set eJ := descOrderEquiv w
  have hp : ∀ j, 0 ≤ (w ∘ eJ) j := fun j => hw (eJ j)
  have hs : ∀ k, 0 < (s ∘ eM) k := fun k => inv_pos.mpr (hc (eM k))
  have hwork_fn (α : ℝ) : work w (coupledRoundAlloc w c α) i =
      ∑ j : Fin (Fintype.card J),
        if coupledRoundSorted (w ∘ eJ) (s ∘ eM) α j = eM.symm i then (w ∘ eJ) j else 0 := by
    rw [show work w (coupledRoundAlloc w c α) i =
        ∑ j : Fin (Fintype.card J) with coupledRoundSorted (w ∘ eJ) (s ∘ eM) α j = eM.symm i,
          (w ∘ eJ) j from work_comp_equiv w eJ eM _ i, Finset.sum_filter]
  have hterm := integral_coupledRoundSorted_job hp hs (antitone_comp_descOrderEquiv s) (eM.symm i)
  simp_rw [hwork_fn]
  rw [integral_finsetSum Finset.univ fun j _ => (hterm j).1,
    Finset.sum_congr rfl fun j _ => (hterm j).2]
  exact sum_fracJobWork_jobs hp hs (eM.symm i)

/-- The **coupled randomized rounding mechanism** with deterministic expected-load payments
([Lavi2007], Definition 12.7 & Theorem 12.8, pp. 307–308): pairs expected load `fracWork w`
(realized in expectation by `coupledRoundAlloc w c α` for `α ∼ U[0, 1]`) with deterministic
Archer–Tardos payments `archerTardosPayment (fracWork w)`. Under `coupledRoundAlloc`, this
deterministic payment gives truthfulness and individual rationality in expectation, not ex-post
individual rationality (see `coupledRoundExPostPayment` for the randomized ex-post individually
rational Archer–Tardos payment). -/
@[expose] noncomputable def coupledRoundMechanism (w : J → ℝ) : CostMechanism M :=
  archerTardosMechanism (fracWork w)

/-- Under uniform `α ∼ U[0, 1]`, machine `i`'s expected quasilinear utility from
`coupledRoundAlloc w c α` and deterministic payment `(coupledRoundMechanism w).payment c i` at
true unit cost `v` equals `(coupledRoundMechanism w).utility i v c`. -/
theorem integral_utility_coupledRoundAlloc {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) (v : ℝ) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      ((coupledRoundMechanism w).payment c i - v * work w (coupledRoundAlloc w c α) i)) =
      (coupledRoundMechanism w).utility i v c := by
  rw [integral_sub (integrableOn_const (hs := by simp [Real.volume_Icc]))
      ((integrableOn_work_coupledRoundAlloc w c i).const_mul v),
    setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
    one_smul, integral_const_mul, integral_work_coupledRoundAlloc hw hc i, CostMechanism.utility,
    coupledRoundMechanism, archerTardosMechanism]

/-- Realized-cost randomized variant of `archerTardosPayment` for `coupledRoundAlloc`, matching the
expected payment of [Lavi2007], Theorem 12.2 / [ArcherTardos2001]: pays machine `i` its realized
reported cost `c i * work w (coupledRoundAlloc w c α) i` plus the deterministic Archer–Tardos
information-rent tail `∫ x in Set.Ioi (c i), fracWork w (Function.update c i x) i`. This preserves
expected payment `(coupledRoundMechanism w).payment c i` over `α ∼ U[0, 1]` while guaranteeing
nonnegative realized utility at every threshold `α`. -/
@[expose] noncomputable def coupledRoundExPostPayment (w : J → ℝ) (c : M → ℝ) (α : ℝ)
    (i : M) : ℝ :=
  c i * work w (coupledRoundAlloc w c α) i +
    ∫ x in Set.Ioi (c i), fracWork w (Function.update c i x) i

/-- Over `α ∼ U[0, 1]`, the expected value of `coupledRoundExPostPayment w c α i` equals the
deterministic Archer–Tardos payment `(coupledRoundMechanism w).payment c i`. -/
theorem integral_coupledRoundExPostPayment {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) :
    ∫ α in Set.Icc (0 : ℝ) 1, coupledRoundExPostPayment w c α i =
      (coupledRoundMechanism w).payment c i := by
  simp only [coupledRoundExPostPayment]
  rw [integral_add ((integrableOn_work_coupledRoundAlloc w c i).const_mul (c i))
      (integrableOn_const (hs := by simp [Real.volume_Icc])),
    integral_const_mul, integral_work_coupledRoundAlloc hw hc i, setIntegral_const, Measure.real,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
  rfl

/-- Over `α ∼ U[0, 1]`, machine `i`'s expected utility under `coupledRoundExPostPayment` and
`coupledRoundAlloc` at true unit cost `v` equals `(coupledRoundMechanism w).utility i v c`. -/
theorem integral_exPostUtility_coupledRoundAlloc {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) (v : ℝ) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      (coupledRoundExPostPayment w c α i - v * work w (coupledRoundAlloc w c α) i)) =
      (coupledRoundMechanism w).utility i v c := by
  have hint : IntegrableOn (fun α => coupledRoundExPostPayment w c α i) (Set.Icc 0 1) volume :=
    ((integrableOn_work_coupledRoundAlloc w c i).const_mul (c i)).add
      (integrableOn_const (hs := by simp [Real.volume_Icc]))
  rw [integral_sub hint ((integrableOn_work_coupledRoundAlloc w c i).const_mul v),
    integral_coupledRoundExPostPayment hw hc i, integral_const_mul,
    integral_work_coupledRoundAlloc hw hc i, CostMechanism.utility]
  rfl

/-- Natural deterministic greedy rounding of the fractional schedule ([Lavi2007], Exercise 12.3,
p. 328): assigns each job in full to the first machine that receives a positive fraction of it
(equivalently `coupledRoundAlloc w c 0`). -/
@[expose] noncomputable def greedyRoundAlloc (w : J → ℝ) (c : M → ℝ) (j : J) : M :=
  coupledRoundAlloc w c 0 j

/-- **Exercise 12.3 (part 1: `2`-approximation)** ([Lavi2007], p. 328): natural deterministic
greedy rounding achieves makespan at most `2 * optRelatedMakespan w c` (via
`relatedMakespan_coupledRoundAlloc_le` and `makespanLBOf_le_optRelatedMakespan`). -/
theorem relatedMakespan_greedyRoundAlloc_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) :
    relatedMakespan w c (greedyRoundAlloc w c) ≤ 2 * optRelatedMakespan w c :=
  (relatedMakespan_coupledRoundAlloc_le hw hc le_rfl zero_le_one).trans
    (mul_le_mul_of_nonneg_left (makespanLBOf_le_optRelatedMakespan hw hc) zero_le_two)

end UnsortedFractionalRounding

section NontrivialFractionalRounding

variable {M J : Type*} [Fintype M] [LinearOrder M] [Nontrivial M] [Fintype J] [LinearOrder J]

/-- With at least two machines (`[Nontrivial M]`), `fracWork w` assigns zero load to machine `i`
whenever `c i` is sufficiently large. -/
theorem fracWork_eq_zero_of_large_cost {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ}
    (hc : c ∈ posCosts) (i : M) :
    ∃ C : ℝ, ∀ x : ℝ, C < x → fracWork w (Function.update c i x) i = 0 := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set p := w ∘ descOrderEquiv w
  have hp : ∀ j, 0 ≤ p j := fun j => hw _
  obtain ⟨C, hC⟩ := exists_largeCost_sum_jobs_le_makespanLB_mul_speedBefore hp hc i one_pos
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨hx_pos, _, hbound⟩ := hC x hx
  set sx : M → ℝ := fun r => (Function.update c i x r)⁻¹
  have hsx : ∀ r, 0 < sx r := fun r => inv_pos.mpr (update_mem_posCosts hc i hx_pos r)
  have hP_le := hbound sx hsx (by simp [sx]) fun r hr => by simp [sx, Function.update_of_ne hr]
  change fracLoadSorted p (sx ∘ descOrderEquiv sx) ((descOrderEquiv sx).symm i) = 0
  simp only [fracLoadSorted, max_eq_left (sub_nonpos.mpr hP_le)]
  exact min_eq_right (mul_nonneg (makespanLB_nonneg hp fun r => hsx (descOrderEquiv sx r))
    (hsx _).le)

/-- With at least two machines (`[Nontrivial M]`), `fracWork w` has an integrable tail on every
`(a, ∞)`. -/
theorem fracWork_hasIntegrableTail {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    HasIntegrableTail (fracWork (M := M) (J := J) w) :=
  hasIntegrableTail_of_antitone_of_eventually_zero (fracWork_isAntitoneWork hw)
    fun _ hc i => fracWork_eq_zero_of_large_cost hw hc i

/-- **Theorem 12.8 (truthfulness in expectation)** ([Lavi2007], §12.2.1, pp. 307–308):
for `m ≥ 2` related machines and nonnegative job weights, `coupledRoundMechanism w` is DSIC (i.e.,
the randomized mechanism `coupledRoundAlloc` with Archer–Tardos payments is truthful in
expectation). -/
theorem coupledRoundMechanism_isDSIC {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (coupledRoundMechanism (M := M) (J := J) w).IsDSIC :=
  archerTardosMechanism_isDSIC (fracWork_isAntitoneWork hw) (fracWork_hasIntegrableTail hw)

/-- **Theorem 12.8 (individual rationality in expectation)** ([Lavi2007], §12.2.1, pp. 307–308):
for `m ≥ 2` related machines and nonnegative job weights, `coupledRoundMechanism w` is individually
rational on expected load `fracWork w`, so pairing `coupledRoundAlloc` with deterministic payment
`(coupledRoundMechanism w).payment` is individually rational in expectation over `α ∼ U[0, 1]`
(not ex-post individually rational; see `expectedUtility_coupledRoundAlloc_nonneg` and
`exPostUtility_coupledRoundAlloc_nonneg`). -/
theorem coupledRoundMechanism_isIR {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (coupledRoundMechanism (M := M) (J := J) w).IsIR :=
  archerTardosMechanism_isIR (fun _ hc i => fracWork_nonneg hw hc i)
    (fracWork_hasIntegrableTail hw)

/-- **Theorem 12.8 (expected-utility truthfulness bridge)** ([Lavi2007], §12.2.1, pp. 307–308):
for `m ≥ 2` related machines, nonnegative job weights, positive reported unit costs `c`, and true
unit cost `v > 0`, truthful reporting `Function.update c i v` maximizes machine `i`'s expected
quasilinear utility over `α ∼ U[0, 1]` under `coupledRoundAlloc` and
`(coupledRoundMechanism w).payment`. -/
theorem expectedUtility_coupledRoundAlloc_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) {v : ℝ} (hv : 0 < v) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      ((coupledRoundMechanism w).payment c i - v * work w (coupledRoundAlloc w c α) i)) ≤
    ∫ α in Set.Icc (0 : ℝ) 1,
      ((coupledRoundMechanism w).payment (Function.update c i v) i -
        v * work w (coupledRoundAlloc w (Function.update c i v) α) i) := by
  rw [integral_utility_coupledRoundAlloc hw hc i v,
    integral_utility_coupledRoundAlloc hw (update_mem_posCosts hc i hv) i v]
  exact coupledRoundMechanism_isDSIC hw c hc i v hv

/-- **Theorem 12.8 (in-expectation individual rationality bridge)** ([Lavi2007], §12.2.1,
pp. 307–308): for `m ≥ 2` related machines, nonnegative job weights, and positive unit costs `c`,
every truthful machine `i` receives nonnegative expected utility over `α ∼ U[0, 1]` under
`coupledRoundAlloc` and deterministic payment `(coupledRoundMechanism w).payment`. -/
theorem expectedUtility_coupledRoundAlloc_nonneg {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) :
    0 ≤ ∫ α in Set.Icc (0 : ℝ) 1,
      ((coupledRoundMechanism w).payment c i - c i * work w (coupledRoundAlloc w c α) i) := by
  rw [integral_utility_coupledRoundAlloc hw hc i (c i)]
  exact coupledRoundMechanism_isIR hw c hc i

/-- Under the realized-cost randomized variant `coupledRoundExPostPayment` of `archerTardosPayment`
(matching the expected payment of [Lavi2007], Theorem 12.2 / [ArcherTardos2001]), every truthful
machine `i` receives nonnegative realized utility ex post for every threshold `α`. -/
theorem exPostUtility_coupledRoundAlloc_nonneg {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (α : ℝ) (i : M) :
    0 ≤ coupledRoundExPostPayment w c α i - c i * work w (coupledRoundAlloc w c α) i := by
  have heq : coupledRoundExPostPayment w c α i - c i * work w (coupledRoundAlloc w c α) i =
      (coupledRoundMechanism w).utility i (c i) c := by
    rw [coupledRoundExPostPayment, add_sub_cancel_left, coupledRoundMechanism,
      utility_archerTardosMechanism]
  exact heq ▸ coupledRoundMechanism_isIR hw c hc i

/-- Under the randomized ex-post individually rational payment `coupledRoundExPostPayment`,
truthful reporting `Function.update c i v` maximizes machine `i`'s expected utility over
`α ∼ U[0, 1]`. -/
theorem expectedExPostUtility_coupledRoundAlloc_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) (i : M) {v : ℝ} (hv : 0 < v) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      (coupledRoundExPostPayment w c α i - v * work w (coupledRoundAlloc w c α) i)) ≤
    ∫ α in Set.Icc (0 : ℝ) 1,
      (coupledRoundExPostPayment w (Function.update c i v) α i -
        v * work w (coupledRoundAlloc w (Function.update c i v) α) i) := by
  rw [integral_exPostUtility_coupledRoundAlloc hw hc i v,
    integral_exPostUtility_coupledRoundAlloc hw (update_mem_posCosts hc i hv) i v]
  exact coupledRoundMechanism_isDSIC hw c hc i v hv

/-- **Theorem 12.8 (bundled ex-post `2`-approximation and expected-utility incentives)**
([Lavi2007], §12.2.1, pp. 307–308; the polynomial-time clause is omitted and tracked under `#7789`):
for `m ≥ 2` related machines, nonnegative job weights `w`, and positive unit costs `c`,
`coupledRoundAlloc w` simultaneously achieves:
1. Ex-post `2`-approximation
   `relatedMakespan w c (coupledRoundAlloc w c α) ≤ 2 * optRelatedMakespan w c` for every
   `α ∈ [0, 1]`;
2. Truthfulness in expectation and individual rationality in expectation over `α ∼ U[0, 1]` under
   the deterministic payment `(coupledRoundMechanism w).payment`;
3. Truthfulness in expectation over `α ∼ U[0, 1]` and ex-post individual rationality at every
   `α ∈ [0, 1]` under `coupledRoundExPostPayment w` (a realized-cost randomized variant of
   `archerTardosPayment` matching the expected payment of [Lavi2007], Theorem 12.2 /
   [ArcherTardos2001]). -/
theorem coupledRoundAlloc_approx_and_expectedIncentives {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {c : M → ℝ} (hc : c ∈ posCosts) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      relatedMakespan w c (coupledRoundAlloc w c α) ≤ 2 * optRelatedMakespan w c) ∧
    (∀ (i : M) {v : ℝ}, 0 < v →
      (∫ α in Set.Icc (0 : ℝ) 1,
        ((coupledRoundMechanism w).payment c i - v * work w (coupledRoundAlloc w c α) i)) ≤
      ∫ α in Set.Icc (0 : ℝ) 1,
        ((coupledRoundMechanism w).payment (Function.update c i v) i -
          v * work w (coupledRoundAlloc w (Function.update c i v) α) i)) ∧
    (∀ i : M,
      0 ≤ ∫ α in Set.Icc (0 : ℝ) 1,
        ((coupledRoundMechanism w).payment c i - c i * work w (coupledRoundAlloc w c α) i)) ∧
    (∀ (i : M) {v : ℝ}, 0 < v →
      (∫ α in Set.Icc (0 : ℝ) 1,
        (coupledRoundExPostPayment w c α i - v * work w (coupledRoundAlloc w c α) i)) ≤
      ∫ α in Set.Icc (0 : ℝ) 1,
        (coupledRoundExPostPayment w (Function.update c i v) α i -
          v * work w (coupledRoundAlloc w (Function.update c i v) α) i)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ i : M,
      0 ≤ coupledRoundExPostPayment w c α i - c i * work w (coupledRoundAlloc w c α) i) :=
  ⟨fun _ hα => (relatedMakespan_coupledRoundAlloc_le hw hc hα.1 hα.2).trans
      (mul_le_mul_of_nonneg_left (makespanLBOf_le_optRelatedMakespan hw hc) zero_le_two),
   fun i _ hv => expectedUtility_coupledRoundAlloc_le hw hc i hv,
   fun i => expectedUtility_coupledRoundAlloc_nonneg hw hc i,
   fun i _ hv => expectedExPostUtility_coupledRoundAlloc_le hw hc i hv,
   fun α _ i => exPostUtility_coupledRoundAlloc_nonneg hw hc α i⟩

end NontrivialFractionalRounding

/-! ### Exercise 12.3: Non-Monotonicity of Natural Greedy Rounding -/

section GreedyCounterexample

private theorem greedyRoundAlloc_witness {x T : ℝ} {a : Fin 4 → Fin 3}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    let s : Fin 3 → ℝ := ![2, x⁻¹, 1 / 2]
    let jp : Fin 4 → ℝ := ![4, 7, 9, 10]
    let jb : Fin 4 → ℝ := ![0, 4, 7, 9]
    let sp : Fin 3 → ℝ := ![2, 2 + x⁻¹, 5 / 2 + x⁻¹]
    let sb : Fin 3 → ℝ := ![0, 2, 2 + x⁻¹]
    (∀ i : Fin 3, T ≤ max ((![4, 3, 2, 1] : Fin 4 → ℝ) 1 / s i) (jp 1 / sp i)) →
    (∀ j : Fin 4,
      let b : Fin 4 → Fin 3 := ![0, 1, 1, 2]
      max ((![4, 3, 2, 1] : Fin 4 → ℝ) j / s (b j)) (jp j / sp (b j)) ≤ T) →
    (∀ j : Fin 4, 0 < max 0 (min (jp j) (T * sp (a j)) - max (jb j) (T * sb (a j)))) →
    (∀ (j : Fin 4) (k : Fin 3), k < a j →
      max 0 (min (jp j) (T * sp k) - max (jb j) (T * sb k)) = 0) →
    greedyRoundAlloc (![4, 3, 2, 1] : Fin 4 → ℝ) (Function.update ![1 / 2, 1, 2] 1 x) = a := by
  intro s jp jb sp sb hT_ge hT_le hpos hprev
  let w : Fin 4 → ℝ := ![4, 3, 2, 1]
  let c : Fin 3 → ℝ := Function.update ![1 / 2, 1, 2] 1 x
  have hs_eq : (fun i : Fin 3 => (c i)⁻¹) = s :=
    funext fun i => by fin_cases i <;> norm_num [c, s]
  have hs_anti : Antitone fun i : Fin 3 => (c i)⁻¹ := by
    rw [hs_eq]
    have h1 : 1 / 2 ≤ x⁻¹ := by simpa only [one_div] using inv_anti₀ (by linarith) hx2
    have h2 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals norm_num [s]
    all_goals first | exact absurd huv (by decide) | linarith
  have heJ : descOrderEquiv w = Equiv.refl (Fin 4) :=
    (descOrderEquiv_of_antitone fun u v huv => by
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | norm_num [w]).trans
      (Equiv.ext fun _ => rfl)
  have heM : descOrderEquiv (fun i : Fin 3 => (c i)⁻¹) = Equiv.refl (Fin 3) :=
    (descOrderEquiv_of_antitone hs_anti).trans (Equiv.ext fun _ => rfl)
  have hjp (j : Fin 4) : jobPrefix w j = jp j := by
    fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_four, w, jp] <;> norm_num
  have hjb (j : Fin 4) : jobBefore w j = jb j := by
    fin_cases j <;> simp [jobBefore, Finset.sum_filter, Fin.sum_univ_four, w, jb] <;> norm_num
  have hsp (i : Fin 3) : speedPrefix s i = sp i := by
    fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_three, s, sp]
    ring
  have hsb (i : Fin 3) : speedBefore s i = sb i := by
    fin_cases i <;> simp [speedBefore, Finset.sum_filter, Fin.sum_univ_three, s, sb]
  have hT : makespanLB w s = T := le_antisymm
    (by
      simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j
      exact (Finset.inf'_le _ (Finset.mem_univ ((![0, 1, 1, 2] : Fin 4 → Fin 3) j))).trans
        (by simpa only [hjp j, hsp] using hT_le j))
    (((Finset.le_inf'_iff _ _).mpr (fun i _ => by simpa only [hjp 1, hsp] using hT_ge i)).trans
      (jobLB_le_makespanLB w s 1))
  funext j
  have hrew : greedyRoundAlloc w c j = firstFracMachine w s j := by
    rw [greedyRoundAlloc, coupledRoundAlloc]
    dsimp only
    rw [heJ, heM, hs_eq]
    exact coupledRoundSorted_zero_eq_firstFracMachine w s j
  rw [hrew]
  refine firstFracMachine_eq_of_pos ?_ fun k hk => ?_
  · simpa only [fracJobWork, hT, hjp, hjb, hsp, hsb] using hpos j
  · simpa only [fracJobWork, hT, hjp, hjb, hsp, hsb] using hprev j k hk

/-- **Exercise 12.3 (part 2: non-monotonicity)** ([Lavi2007], p. 328): on `3` machines and `4`
jobs of weights `![4, 3, 2, 1]`, increasing machine `1`'s unit cost from `1` to `10 / 9`
(slowing its speed from `1` to `9 / 10` while keeping speeds `2` and `1 / 2` fixed) strictly
increases machine `1`'s rounded load from `2` to `3`, violating `IsAntitoneWork`. -/
theorem not_isAntitoneWork_greedyRoundWork :
    ¬ IsAntitoneWork (fun c : Fin 3 → ℝ =>
        work (![4, 3, 2, 1] : Fin 4 → ℝ) (greedyRoundAlloc ![4, 3, 2, 1] c)) := by
  let w : Fin 4 → ℝ := ![4, 3, 2, 1]
  let c₁ : Fin 3 → ℝ := ![1 / 2, 1, 2]
  have ha1 : greedyRoundAlloc w (Function.update c₁ 1 1) = ![0, 0, 1, 2] :=
    greedyRoundAlloc_witness (T := 3) le_rfl (by norm_num)
      (fun i => by fin_cases i <;> norm_num) (fun j => by fin_cases j <;> norm_num)
      (fun j => by fin_cases j <;> norm_num)
      (fun j k hk => by fin_cases j <;> fin_cases k <;>
        first | exact absurd hk (by decide) | norm_num)
  have ha2 : greedyRoundAlloc w (Function.update c₁ 1 (10 / 9)) = ![0, 0, 1, 1] :=
    greedyRoundAlloc_witness (T := 10 / 3) (by norm_num) (by norm_num)
      (fun i => by fin_cases i <;> norm_num) (fun j => by fin_cases j <;> norm_num)
      (fun j => by fin_cases j <;> norm_num)
      (fun j k hk => by fin_cases j <;> fin_cases k <;>
        first | exact absurd hk (by decide) | norm_num)
  intro hanti
  have hle := hanti c₁ (fun i => by fin_cases i <;> norm_num [c₁]) 1 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 10 / 9) (by norm_num : (1 : ℝ) ≤ 10 / 9)
  change work w (greedyRoundAlloc w (Function.update c₁ 1 (10 / 9))) 1 ≤
    work w (greedyRoundAlloc w (Function.update c₁ 1 1)) 1 at hle
  rw [ha1, ha2, work, work, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_four,
    Fin.sum_univ_four] at hle
  norm_num [w] at hle

end GreedyCounterexample

end Cslib.GameTheory.Mechanism.RelatedScheduling
