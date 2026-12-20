/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.GroupTheory.Perm.Counting
import CslibFrontier.Foundations.MeasureTheory.Integral.UnitInterval
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# PPSZ: random placements and the depth recursion

The analysis of PPSZ [Paturi, Pudlák, Saks, Zane][PaturiPudlakSaksZane2005] bounds the
probability that a variable `x` is forced by the probability of a *cut* event on the set `A` of
variables processed before `x`. This file contains the probabilistic part of that argument; it
does not mention formulas.

The paper places the variables at independent uniform times in `[0, 1]`. We work with a uniformly
random order instead. If `x` is fixed and the order `π` is uniform, the set `A` of the other `m`
variables placed before `x` equals a given set `S` with probability
`1 / ((m + 1) * C(m, |S|)) = ∫₀¹ r ^ |S| * (1 - r) ^ (m - |S|) dr`
(`card_filter_placedBefore_mul_choose`, `card_filter_placedBefore_div_factorial`). Hence for
every event `E` on sets of variables, the probability of `E(A)` is the average over `r ∈ [0, 1]`
of the probability of `E` when each of the other variables is included independently with
probability `r` (`card_filter_placedBefore_div_factorial_eq_integral`). The integrand
`Cslib.Combinatorics.BernoulliSubset.bernProb U r E` is a finite sum, so no measure on `[0, 1]ⁿ`
is needed. This reduction is ours (original).

For a fixed `r`, the Harris inequality
(`Cslib.Combinatorics.BernoulliSubset.prod_le_bernProb_forall`) bounds the probability of an
intersection of increasing events below by the product of their probabilities. This gives the
fixed-`r` form of Lemma 7 of the paper with all `qᵢ = r` (`prod_le_bernoulliProb_forall_or`), and
by induction on the depth the bound `Q k d r` of the PPSZ recursion (`Q_le_bernoulliProb`)
[Paturi, Pudlák, Saks, Zane, Lemma 7 (p. 350) and p. 351][PaturiPudlakSaksZane2005].

## Main definitions

* `Cslib.Complexity.PPSZ.Q`: the recursion `Q k 0 r = 0`,
  `Q k (d + 1) r = (r + (1 - r) * Q k d r) ^ (k - 1)`
  [Paturi, Pudlák, Saks, Zane, p. 351][PaturiPudlakSaksZane2005].
* `Cslib.Complexity.PPSZ.qbar`: its average `∫₀¹ Q k d r dr`.
* `Cslib.Complexity.PPSZ.placedBefore`: the variables placed before `x` in an order.

## Main results

* `Cslib.Complexity.PPSZ.qbar_three_two`: `qbar 3 2 = 31 / 70`.
* `Cslib.Complexity.PPSZ.antitone_qbar_width`: `qbar k d` is antitone in the clause width `k`
  (original).
* `Cslib.Complexity.PPSZ.card_filter_placedBefore_mul_choose`: the set placed before `x` is a given
  set `S` in a `1 / (n * C(n - 1, |S|))` fraction of the orders (original).
* `Cslib.Complexity.PPSZ.card_filter_placedBefore_div_factorial_eq_integral`: the probability of
  any event on the set placed before `x` is `∫₀¹ bernProb (univ.erase x) r E dr` (original).
* `Cslib.Complexity.PPSZ.card_add_one_mul_integral_bernoulliProb`: conditioning a random order on
  its first element, in the form of independent inclusion (original).
* `Cslib.Complexity.PPSZ.prod_le_bernoulliProb_forall_or`: Lemma 7 of the paper, for a fixed
  `r`, with all `qᵢ = r` [Paturi, Pudlák, Saks, Zane, Lemma 7][PaturiPudlakSaksZane2005].
* `Cslib.Complexity.PPSZ.Q_le_bernoulliProb`: the depth recursion bounds a recursively defined
  family of increasing events [Paturi, Pudlák, Saks, Zane, p. 351][PaturiPudlakSaksZane2005].
* `Cslib.Complexity.PPSZ.qbar_le_card_filter_placedBefore_div_factorial`: the bound for a uniformly
  random order, by integration.

## References

* [T. Hertli, *3-SAT faster and simpler*][Hertli2011]
* [R. Paturi, P. Pudlák, M. Saks, F. Zane, *An improved exponential-time algorithm for
  k-SAT*][PaturiPudlakSaksZane2005]
-/

@[expose] public section

namespace Cslib.Complexity.PPSZ

open Finset Cslib.Combinatorics.BernoulliSubset
open Cslib.ForMathlib.MeasureTheory (integral_sum_mul_pow integral_pow_mul_one_sub_pow)

/-! ### The depth recursion -/

/-- **The PPSZ depth recursion** [Paturi, Pudlák, Saks, Zane, p. 351][PaturiPudlakSaksZane2005]:
`Q k 0 r = 0` and
`Q k (d + 1) r = (r + (1 - r) * Q k d r) ^ (k - 1)`. For a critical clause tree of degree at most
`k - 1` and depth `d`, it bounds the probability of a cut when each variable is placed before the
root with probability `r`. The uppercase name follows the paper's `Q_k^{(d)}`. -/
noncomputable def Q (k : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d + 1, r => (r + (1 - r) * Q k d r) ^ (k - 1)

/-- The average `∫₀¹ Q k d r dr` of the depth recursion, the bound on the probability that a
variable is forced [Paturi, Pudlák, Saks, Zane, p. 351][PaturiPudlakSaksZane2005]. -/
noncomputable def qbar (k d : ℕ) : ℝ := ∫ r in (0 : ℝ)..1, Q k d r

variable {k d : ℕ} {r : ℝ}

/-- At depth zero the bound is `0`. -/
@[simp]
theorem Q_zero (k : ℕ) (r : ℝ) : Q k 0 r = 0 := rfl

/-- The recursion step. -/
theorem Q_succ (k d : ℕ) (r : ℝ) : Q k (d + 1) r = (r + (1 - r) * Q k d r) ^ (k - 1) := rfl

/-- At depth one the bound is `r ^ (k - 1)`. -/
@[simp]
theorem Q_one (k : ℕ) (r : ℝ) : Q k 1 r = r ^ (k - 1) := by
  simp [Q_succ]

/-- The base `r + (1 - r) * q` of the recursion lies in `[0, 1]`. -/
theorem add_one_sub_mul_mem_Icc {q : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : r + (1 - r) * q ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hq0, hq1⟩ := hq
  constructor <;> nlinarith

/-- `Q` takes values in `[0, 1]` on `[0, 1]`. -/
theorem Q_mem_Icc (hr : r ∈ Set.Icc (0 : ℝ) 1) : Q k d r ∈ Set.Icc (0 : ℝ) 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨h0, h1⟩ := add_one_sub_mul_mem_Icc hr ih
    exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩

/-- `Q` is nonnegative on `[0, 1]`. -/
theorem Q_nonneg (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ Q k d r := (Q_mem_Icc hr).1

/-- `Q` is at most `1` on `[0, 1]`. -/
theorem Q_le_one (hr : r ∈ Set.Icc (0 : ℝ) 1) : Q k d r ≤ 1 := (Q_mem_Icc hr).2

/-- `Q` is monotone in the depth. -/
theorem Q_le_Q_succ (hr : r ∈ Set.Icc (0 : ℝ) 1) : Q k d r ≤ Q k (d + 1) r := by
  induction d with
  | zero => exact Q_nonneg hr
  | succ d ih =>
    rw [Q_succ k (d + 1)]
    exact pow_le_pow_left₀ (add_one_sub_mul_mem_Icc hr (Q_mem_Icc hr)).1
      ((add_le_add_iff_left r).2 (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hr.2))) _

/-- For fixed `r ∈ [0, 1]`, `Q` is monotone in the depth. -/
theorem monotone_Q (hr : r ∈ Set.Icc (0 : ℝ) 1) : Monotone fun d => Q k d r :=
  monotone_nat_of_le_succ fun _ => Q_le_Q_succ hr

/-- `Q` is monotone in `r` on `[0, 1]`. -/
theorem Q_le_Q_of_le {s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) : Q k d r ≤ Q k d s := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, hrs.trans hs⟩
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.trans hrs, hs⟩
    obtain ⟨hq0, hq1⟩ := Q_mem_Icc (k := k) (d := d) hsI
    refine pow_le_pow_left₀ (add_one_sub_mul_mem_Icc hrI (Q_mem_Icc hrI)).1 ?_ _
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hrI.2)]

/-- `Q k d` is a polynomial in `r`, hence continuous. -/
@[fun_prop]
theorem continuous_Q (k d : ℕ) : Continuous (Q k d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih =>
    exact (by fun_prop : Continuous fun r => (r + (1 - r) * Q k d r) ^ (k - 1))

/-- `qbar` is nonnegative. -/
theorem qbar_nonneg : 0 ≤ qbar k d :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hr => Q_nonneg hr

/-- `qbar` is at most `1`. -/
theorem qbar_le_one : qbar k d ≤ 1 := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_Q k d).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    fun r hr => Q_le_one (k := k) (d := d) hr
  unfold qbar
  simpa using h

/-- `qbar` is monotone in the depth. -/
theorem monotone_qbar : Monotone (qbar k) := fun _ _ hde =>
  intervalIntegral.integral_mono_on zero_le_one ((continuous_Q k _).intervalIntegrable 0 1)
    ((continuous_Q k _).intervalIntegrable 0 1) fun _ hr => monotone_Q hr hde

/-- `Q` is antitone in the clause width `k` on `[0, 1]`: wider clauses give smaller bounds. The
idea is the remark of [Hertli, p. 8][Hertli2011] that `S_k` increases with `k`; the proof, by
induction on the depth, is original. -/
theorem antitone_Q_width (hr : r ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) : Antitone fun k => Q k d r := by
  intro j k hjk
  dsimp only
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    obtain ⟨hb0, hb1⟩ := add_one_sub_mul_mem_Icc hr (Q_mem_Icc (k := k) (d := d) hr)
    calc Q k (d + 1) r ≤ (r + (1 - r) * Q k d r) ^ (j - 1) :=
          pow_le_pow_of_le_one hb0 hb1 (Nat.sub_le_sub_right hjk 1)
      _ ≤ Q j (d + 1) r := by
          rw [Q_succ j d]
          have := sub_nonneg.2 hr.2
          gcongr

/-- `qbar` is antitone in the clause width `k`; in particular `qbar k d ≤ qbar 3 d` for
`k ≥ 3`. This is the finite-depth form of the remark of [Hertli, p. 8][Hertli2011] that `S_k`
increases with `k`. -/
theorem antitone_qbar_width (d : ℕ) : Antitone fun k => qbar k d := fun _ _ hjk =>
  intervalIntegral.integral_mono_on zero_le_one ((continuous_Q _ d).intervalIntegrable 0 1)
    ((continuous_Q _ d).intervalIntegrable 0 1) fun _ hr => antitone_Q_width hr d hjk

/-- At depth one the bound is `1 / k`, the bound of PPZ. -/
theorem qbar_one (hk : 1 ≤ k) : qbar k 1 = 1 / k := by
  simp only [qbar, Q_one, integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, not_false_eq_true, zero_pow, sub_zero]
  rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]

/-- **The bound at depth two for `k = 3`**: `Q 3 2 r = (r + (1 - r) * r ^ 2) ^ 2`, so
`qbar 3 2 = 31 / 70`. -/
theorem qbar_three_two : qbar 3 2 = 31 / 70 := by
  let c : ℕ → ℝ := fun i => [0, 0, 1, 2, -1, -2, 1].getD i 0
  rw [qbar, intervalIntegral.integral_congr (g := fun r => ∑ i ∈ range 7, c i * r ^ i)
    fun r _ => by
      simp only [Q_succ, Q_zero, sum_range_succ, sum_range_zero, c, List.getD_cons_succ,
        List.getD_cons_zero]
      ring, integral_sum_mul_pow]
  norm_num [sum_range_succ, c]

/-! ### Independent inclusion -/

section Bernoulli

variable {α : Type*} {U : Finset α} {r : ℝ}

/-- **Averaging independent inclusion over `r`** (original): `∫₀¹ Pr[E] dr` gives each subset
`S ⊆ U` the weight `|S|! * (|U| - |S|)! / (|U| + 1)!`, by the Beta integral. -/
theorem integral_bernoulliProb (U : Finset α) (E : Finset α → Prop) [DecidablePred E] :
    ∫ r in (0 : ℝ)..1, bernProb U r E =
      ∑ S ∈ U.powerset with E S,
        ((#S).factorial * (#U - #S).factorial : ℝ) / (#U + 1).factorial := by
  simp only [bernProb_eq_sum, bernWeight]
  rw [intervalIntegral.integral_finsetSum fun S _ =>
    (by fun_prop : Continuous fun r : ℝ => r ^ #S * (1 - r) ^ (#U - #S)).intervalIntegrable 0 1]
  refine sum_congr rfl fun S hS => ?_
  have := card_le_card (mem_powerset.1 (mem_filter.1 hS).1)
  rw [integral_pow_mul_one_sub_pow, show #S + (#U - #S) + 1 = #U + 1 by omega]

/-- Summing over the elements of the subsets of `U` is summing over the elements `y` of `U` and
the subsets of `U` containing `y`. -/
private theorem sum_powerset_sum_eq_sum_sum_powerset_erase [DecidableEq α] {β : Type*}
    [AddCommMonoid β] (U : Finset α) (g : α → Finset α → β) :
    ∑ S ∈ U.powerset, ∑ y ∈ S, g y S = ∑ y ∈ U, ∑ S ∈ (U.erase y).powerset, g y (insert y S) := by
  calc ∑ S ∈ U.powerset, ∑ y ∈ S, g y S
        = ∑ S ∈ U.powerset, ∑ y ∈ U, if y ∈ S then g y S else 0 := by
          refine sum_congr rfl fun S hS => ?_
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hS)]
    _ = ∑ y ∈ U, ∑ S ∈ U.powerset, if y ∈ S then g y S else 0 := sum_comm
    _ = _ := by
          refine sum_congr rfl fun y hy => ?_
          conv_lhs => rw [← insert_erase hy]
          rw [sum_powerset_insert (notMem_erase y U),
            sum_eq_zero fun S hS => ite_eq_right fun h => notMem_erase y U (mem_powerset.1 hS h),
            zero_add]
          exact sum_congr rfl fun S _ => ite_eq_left (mem_insert_self y S)

/-- **The first element of a random order, for independent inclusion** (original). For every
event `E` on subsets of `U`,
`(|U| + 1) * ∫₀¹ Pr_U[E] dr = [E ∅] + ∑ y ∈ U, ∫₀¹ Pr_{U ∖ {y}}[E (insert y ·)] dr`.
By `card_filter_placedBefore_div_factorial_eq_integral`, the integrals are probabilities over a
uniformly random order of `U` and one more element `x`, of the event on the set placed before `x`.
The identity conditions on the first element of the order: it is `x` with probability
`1 / (|U| + 1)`, and the set placed before `x` is then empty; it is `y ∈ U` with the same
probability, and the rest of the order is then uniform. -/
theorem card_add_one_mul_integral_bernoulliProb [DecidableEq α] (U : Finset α)
    (E : Finset α → Prop) [DecidablePred E] :
    (#U + 1 : ℝ) * ∫ r in (0 : ℝ)..1, bernProb U r E =
      (if E ∅ then 1 else 0) +
        ∑ y ∈ U, ∫ r in (0 : ℝ)..1, bernProb (U.erase y) r fun S => E (insert y S) := by
  set N := #U with hN
  set d : Finset α → ℝ := fun S => ((#S).factorial * (N - 1 - #S).factorial : ℝ) / N.factorial
  have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
  -- the weight of `S` splits over the elements of `S`
  have hc : ∀ S ⊆ U, (#U + 1 : ℝ) *
      (((#S).factorial * (#U - #S).factorial : ℝ) / (#U + 1).factorial) =
      (if S = ∅ then 1 else 0) + ∑ y ∈ S, d (S.erase y) := by
    intro S hS
    have hSN : #S ≤ N := card_le_card hS
    rw [← hN, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [ite_eq_left rfl, sum_empty, card_empty, Nat.factorial_zero, Nat.sub_zero]
      field_simp
      norm_num
    · have hS0 : 0 < #S := hne.card_pos
      rw [ite_eq_right hne.ne_empty, zero_add, sum_congr rfl fun y hy =>
        show d (S.erase y) = ((#S - 1).factorial * (N - #S).factorial : ℝ) / N.factorial by
          simp only [d, card_erase_of_mem hy]
          rw [show N - 1 - (#S - 1) = N - #S by omega], sum_const, nsmul_eq_mul,
        ← Nat.mul_factorial_pred hS0.ne', Nat.cast_mul]
      field_simp
  have hd : ∀ y ∈ U, ∀ S ∈ (U.erase y).powerset,
      ((#S).factorial * (#(U.erase y) - #S).factorial : ℝ) / (#(U.erase y) + 1).factorial =
        d S := by
    intro y hy S _
    rw [card_erase_of_mem hy, ← hN, show N - 1 + 1 = N by have := card_pos.2 ⟨y, hy⟩; omega]
  rw [integral_bernoulliProb, mul_sum, sum_filter]
  simp only [integral_bernoulliProb]
  rw [sum_congr rfl fun y hy => (sum_congr rfl fun S hS => hd y hy S (mem_filter.1 hS).1).trans
    (sum_filter (fun S => E (insert y S)) d)]
  rw [← hN, sum_congr rfl fun S hS => show (if E S then (N + 1 : ℝ) *
      (((#S).factorial * (N - #S).factorial : ℝ) / (N + 1).factorial) else 0) =
      (if E S ∧ S = ∅ then 1 else 0) + ∑ y ∈ S, if E S then d (S.erase y) else 0 by
    rw [hN, hc S (mem_powerset.1 hS)]
    by_cases hES : E S
    · simp only [hES, true_and, ite_true]
    · simp only [hES, false_and, ite_false, sum_const_zero, add_zero]]
  rw [sum_add_distrib, sum_eq_single_of_mem ∅ (empty_mem_powerset U)
    fun S _ hS => ite_eq_right fun h => hS h.2, sum_powerset_sum_eq_sum_sum_powerset_erase]
  congr 1
  · simp only [and_true]
  · refine sum_congr rfl fun y _ => sum_congr rfl fun S hS => ?_
    rw [erase_insert fun h => notMem_erase y U (mem_powerset.1 hS h)]

/-- **The PPSZ product bound**, the fixed-`r` form of
[Paturi, Pudlák, Saks, Zane, Lemma 7][PaturiPudlakSaksZane2005] with all `qᵢ = r`. Let `vᵢ ∈ U`
and let `Eᵢ` be increasing events that do not depend on `vᵢ`. Then the event that every `vᵢ` is
in the random set or `Eᵢ` holds has probability at least `∏ᵢ (r + (1 - r) * Pr[Eᵢ])`. In the
paper, `vᵢ` are the children of the root of a critical clause tree and `Eᵢ` are the cut events of
the subtrees below them. -/
theorem prod_le_bernoulliProb_forall_or [DecidableEq α]
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {ι : Type*} (s : Finset ι) {v : ι → α}
    {E : ι → Finset α → Prop} (hv : ∀ i ∈ s, v i ∈ U) (hE : ∀ i ∈ s, Monotone (E i))
    (hind : ∀ i ∈ s, ∀ S, E i (insert (v i) S) ↔ E i S) :
    ∏ i ∈ s, (r + (1 - r) * bernProb U r (E i)) ≤
      bernProb U r fun S => ∀ i ∈ s, v i ∈ S ∨ E i S := by
  rw [prod_congr rfl fun i hi => (bernProb_mem_or (hv i hi) (hind i hi)).symm]
  exact prod_le_bernProb_forall U hr.1 hr.2 s fun i hi S T hST hS =>
    hS.imp (fun h => hST h) (hE i hi hST)

/-- **The PPSZ product bound, uniform form.** If there are at most `m` events `Eᵢ` as in
`prod_le_bernoulliProb_forall_or`, each of probability at least `q ∈ [0, 1]`, the probability is
at least `(r + (1 - r) * q) ^ m`. -/
theorem pow_le_bernoulliProb_forall_or [DecidableEq α]
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {ι : Type*} {s : Finset ι} {v : ι → α}
    {E : ι → Finset α → Prop} (hv : ∀ i ∈ s, v i ∈ U) (hE : ∀ i ∈ s, Monotone (E i))
    (hind : ∀ i ∈ s, ∀ S, E i (insert (v i) S) ↔ E i S) {m : ℕ} (hs : #s ≤ m) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hqE : ∀ i ∈ s, q ≤ bernProb U r (E i)) :
    (r + (1 - r) * q) ^ m ≤ bernProb U r fun S => ∀ i ∈ s, v i ∈ S ∨ E i S := by
  obtain ⟨hb0, hb1⟩ := add_one_sub_mul_mem_Icc hr hq
  calc (r + (1 - r) * q) ^ m ≤ (r + (1 - r) * q) ^ #s := pow_le_pow_of_le_one hb0 hb1 hs
    _ = ∏ _i ∈ s, (r + (1 - r) * q) := (prod_const _).symm
    _ ≤ ∏ i ∈ s, (r + (1 - r) * bernProb U r (E i)) :=
        prod_le_prod₀ (fun _ _ => hb0) fun i hi =>
          (add_le_add_iff_left r).2 (mul_le_mul_of_nonneg_left (hqE i hi) (sub_nonneg.2 hr.2))
    _ ≤ _ := prod_le_bernoulliProb_forall_or hr s hv hE hind

/-- **One step of the depth recursion.** If at most `k - 1` increasing events `Eᵢ`, each not
depending on `vᵢ ∈ U`, have probability at least `Q k d r`, then the event that every `vᵢ` is in
the random set or `Eᵢ` holds has probability at least `Q k (d + 1) r`. -/
theorem Q_succ_le_bernoulliProb_forall_or [DecidableEq α]
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {ι : Type*} {s : Finset ι} {v : ι → α}
    {E : ι → Finset α → Prop} (hv : ∀ i ∈ s, v i ∈ U) (hE : ∀ i ∈ s, Monotone (E i))
    (hind : ∀ i ∈ s, ∀ S, E i (insert (v i) S) ↔ E i S) {k d : ℕ} (hs : #s ≤ k - 1)
    (hqE : ∀ i ∈ s, Q k d r ≤ bernProb U r (E i)) :
    Q k (d + 1) r ≤ bernProb U r fun S => ∀ i ∈ s, v i ∈ S ∨ E i S :=
  pow_le_bernoulliProb_forall_or hr hv hE hind hs (Q_mem_Icc hr) hqE

/-- **The depth recursion bounds recursive events**
[Paturi, Pudlák, Saks, Zane, p. 351][PaturiPudlakSaksZane2005]. Let `E d b` be increasing
events indexed by a height `d` and a node `b`, among the nodes satisfying `good d b`. Suppose a
good node `b` of height `d + 1` has a set `ch b ⊆ U` of at most `k - 1` child labels, the child
`nxt b y` of label `y` is good of height `d`, its event does not depend on `y`, and `E (d + 1) b`
holds exactly when every child label is in the set or its child's event holds. Then every good
node of height `d` has `Q k d r ≤ Pr[E d b]`. For a critical clause tree, `E d b` is the event
that the paths of length `d` below `b` are cut. -/
theorem Q_le_bernoulliProb [DecidableEq α] (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} {β : Type*} (E : ℕ → β → Finset α → Prop) (good : ℕ → β → Prop) (ch : β → Finset α)
    (nxt : β → α → β) (hmono : ∀ d b, good d b → Monotone (E d b))
    (hch : ∀ d b, good (d + 1) b → ch b ⊆ U ∧ #(ch b) ≤ k - 1)
    (hgood : ∀ d b, good (d + 1) b → ∀ y ∈ ch b, good d (nxt b y))
    (hind : ∀ d b, good (d + 1) b → ∀ y ∈ ch b, ∀ S, E d (nxt b y) (insert y S) ↔ E d (nxt b y) S)
    (hrec : ∀ d b, good (d + 1) b → ∀ S ⊆ U, E (d + 1) b S ↔ ∀ y ∈ ch b, y ∈ S ∨ E d (nxt b y) S) :
    ∀ d b, good d b → Q k d r ≤ bernProb U r (E d b) := by
  intro d
  induction d with
  | zero => exact fun b _ => bernProb_nonneg U hr.1 hr.2 _
  | succ d ih =>
    intro b hb
    rw [bernProb_congr (hrec d b hb)]
    exact Q_succ_le_bernoulliProb_forall_or hr (v := id) (fun y hy => (hch d b hb).1 hy)
      (fun y hy => hmono d _ (hgood d b hb y hy)) (hind d b hb) (hch d b hb).2
      fun y hy => ih _ (hgood d b hb y hy)

end Bernoulli

/-! ### Random placements -/

section Placement

variable {n : ℕ}

/-- The variables placed before `x` by the order `π`, in which `π j` is placed at step `j`. This is
`PPZ.prefixSet π (π.symm x)` (`placedBefore_eq_prefixSet`, in
`CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Unique`); it is defined separately because
this file does not depend on formulas or on PPZ. -/
def placedBefore (π : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y => π.symm y < π.symm x

/-- `y` is placed before `x` when its position is smaller. -/
theorem mem_placedBefore {π : Equiv.Perm (Fin n)} {x y : Fin n} :
    y ∈ placedBefore π x ↔ π.symm y < π.symm x := by
  simp [placedBefore]

/-- `x` is not placed before itself. -/
theorem placedBefore_subset_erase (π : Equiv.Perm (Fin n)) (x : Fin n) :
    placedBefore π x ⊆ univ.erase x := fun y hy =>
  mem_erase.2 ⟨fun h => (lt_irrefl _ (h ▸ mem_placedBefore.1 hy)), mem_univ y⟩

/-- `x` is preceded by as many variables as its position. -/
theorem card_placedBefore (π : Equiv.Perm (Fin n)) (x : Fin n) :
    #(placedBefore π x) = π.symm x := by
  have : placedBefore π x = (Iio (π.symm x)).map π.toEmbedding := by
    ext y
    simp only [mem_placedBefore, mem_map, mem_Iio, Equiv.coe_toEmbedding]
    constructor
    · exact fun h => ⟨π.symm y, h, π.apply_symm_apply y⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  rw [this, card_map, Fin.card_Iio]

private theorem card_lt_of_notMem {x : Fin n} {S : Finset (Fin n)} (hx : x ∉ S) : #S < n := by
  finset_card

/-- **The set placed before `x` is uniform given its size** (original): it is a given set `S` in
a `1 / (n * C(n - 1, |S|))` fraction of the orders. -/
theorem card_filter_placedBefore_mul_choose {x : Fin n} {S : Finset (Fin n)} (hx : x ∉ S) :
    #(univ.filter fun π : Equiv.Perm (Fin n) => placedBefore π x = S) *
      (n * (n - 1).choose #S) = n.factorial := by
  have hs : #S ≤ n - 1 := Nat.le_sub_one_of_lt (card_lt_of_notMem hx)
  unfold placedBefore
  rw [Equiv.Perm.card_filter_symm_lt_symm_eq hx, ← Nat.mul_factorial_pred x.pos.ne',
    ← Nat.choose_mul_factorial_mul_factorial hs]
  ring

/-- **The placement integral for one set** (original): the probability that exactly the
variables of `S` are placed before `x` is `∫₀¹ r ^ |S| * (1 - r) ^ (n - 1 - |S|) dr`. -/
theorem card_filter_placedBefore_div_factorial {x : Fin n} {S : Finset (Fin n)} (hx : x ∉ S) :
    (#(univ.filter fun π : Equiv.Perm (Fin n) => placedBefore π x = S) : ℝ) / n.factorial =
      ∫ r in (0 : ℝ)..1, r ^ #S * (1 - r) ^ (n - 1 - #S) := by
  have hs := card_lt_of_notMem hx
  unfold placedBefore
  rw [integral_pow_mul_one_sub_pow, Equiv.Perm.card_filter_symm_lt_symm_eq hx,
    show #S + (n - 1 - #S) + 1 = n by omega]
  push_cast; rfl

/-- **Random orders as random placements** (original). For every event `E` on sets of variables,
the probability over a uniformly random order that the set placed before `x` satisfies `E` is the
average over `r ∈ [0, 1]` of the probability of `E` when each other variable is included
independently with probability `r`. -/
theorem card_filter_placedBefore_div_factorial_eq_integral (x : Fin n)
    (E : Finset (Fin n) → Prop) [DecidablePred E] :
    (#(univ.filter fun π : Equiv.Perm (Fin n) => E (placedBefore π x)) : ℝ) / n.factorial =
      ∫ r in (0 : ℝ)..1, bernProb (univ.erase x) r E := by
  have hU : #(univ.erase x) = n - 1 := by finset_card
  have hfib := card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) => placedBefore π x)
    (s := univ.filter fun π => E (placedBefore π x))
    (t := (univ.erase x).powerset.filter E) fun π hπ =>
      mem_filter.2 ⟨mem_powerset.2 (placedBefore_subset_erase π x), (mem_filter.1 hπ).2⟩
  have hx : ∀ S ∈ (univ.erase x).powerset.filter E, x ∉ S := fun S hS h =>
    notMem_erase x univ (mem_powerset.1 (mem_filter.1 hS).1 h)
  rw [hfib, Nat.cast_sum, sum_div]
  simp only [bernProb_eq_sum, bernWeight, hU]
  rw [intervalIntegral.integral_finsetSum fun S _ =>
    (by fun_prop : Continuous fun r : ℝ => r ^ #S * (1 - r) ^ (n - 1 - #S)).intervalIntegrable 0 1]
  refine sum_congr rfl fun S hS => ?_
  have hfil : ((univ.filter fun π : Equiv.Perm (Fin n) => E (placedBefore π x)).filter
      fun π => placedBefore π x = S) = univ.filter fun π => placedBefore π x = S := by
    ext π
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact (mem_filter.1 hS).2
  rw [hfil, card_filter_placedBefore_div_factorial (hx S hS)]

/-- **The depth bound for a random order.** If for every `r ∈ [0, 1]` the event `E` has
probability at least `Q k d r` under independent inclusion of the variables other than `x`, then
over a uniformly random order the set placed before `x` satisfies `E` with probability at least
`qbar k d`. -/
theorem qbar_le_card_filter_placedBefore_div_factorial {k d : ℕ} {x : Fin n}
    {E : Finset (Fin n) → Prop} [DecidablePred E]
    (h : ∀ r ∈ Set.Icc (0 : ℝ) 1, Q k d r ≤ bernProb (univ.erase x) r E) :
    qbar k d ≤
      (#(univ.filter fun π : Equiv.Perm (Fin n) => E (placedBefore π x)) : ℝ) / n.factorial := by
  rw [card_filter_placedBefore_div_factorial_eq_integral]
  exact intervalIntegral.integral_mono_on zero_le_one ((continuous_Q k d).intervalIntegrable 0 1)
    ((continuous_bernProb _ E).intervalIntegrable 0 1) h

end Placement

end Cslib.Complexity.PPSZ
