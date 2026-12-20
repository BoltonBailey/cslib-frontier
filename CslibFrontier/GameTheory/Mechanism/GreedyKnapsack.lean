/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Knapsack
public import CslibFrontier.GameTheory.Mechanism.PriorityOrder
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Greedy 1/2-approximate DSIC knapsack auction

In a single-parameter knapsack auction ([Roughgarden2013CS364A], Lecture 4, §2.2, pp. 4–5;
[Roughgarden2016], Lecture 4), bidder `i : ι` has a publicly known positive size `w i > 0` and
private nonnegative bid `b i ≥ 0`, and the seller has capacity `W ≥ 0` with feasible allocations
`SingleParameter.knapsackFeasible w W` (`CslibFrontier.GameTheory.Mechanism.Knapsack`).

Because exact knapsack welfare maximization is NP-hard, Roughgarden's greedy allocation rule
(`GreedyKnapsack.allocation w W`) trades exact optimality for a simple `1/2`-approximation,
reusing the canonical tie-broken strict comparison `PriorityOrder.Beats`:

1. Order bidders by decreasing bang-per-buck `fun i => b i / w i`, breaking ties in favour of
   smaller indices (`PriorityOrder.Beats (fun i => b i / w i)`).
2. Pack bidders in that order until the first bidder that does not fit and halt (`prefixWinners`:
   equivalently, when `w j > 0`, all bidders whose bang-per-buck prefix fits within `W`).
3. Return whichever of `prefixWinners` and the highest feasible single bidder (`singleWinners`,
   ordered by `PriorityOrder.Beats b`) achieves larger reported surplus (`greedyWinners`).

This module proves:

* **Feasibility and binarity** (`allocation_mem_knapsackFeasible`, `isBinary_allocation`): for
  nonnegative sizes and `W ≥ 0`, `allocation w W` always outputs a 0-1 knapsack-feasible vector.
* **Monotonicity and DSIC / IR** (`isMonotone_allocation`, `mechanism_isDSIC`, `mechanism_isIR`,
  `mechanism_isNormalized`, `mechanism_payment_eq_myersonPayment`; [Roughgarden2013CS364A],
  Lecture 4, Exercise 18): when all `w i ≥ 0`, the greedy allocation rule is monotone and
  `SingleParameter.criticalBidMechanism` matches Myerson's integral payment formula (with IR and
  normalization unconditionally, and DSIC stated for `w i > 0`).
* **`1/2`-approximation to optimal welfare** (`two_mul_welfare_ge`; [Roughgarden2013CS364A],
  Lecture 4, §2.2, Theorem 2.1, p. 5): whenever `0 < w i ≤ W` for every bidder `i`, the greedy
  allocation recovers at least half of the welfare of every `y ∈ knapsackFeasible w W` (proved via
  the fractional knapsack cutoff inequality at the stopping bidder `k`).
* **Small-item `(1 - α)`-approximation** (`one_sub_mul_welfare_le_prefixValue`;
  [Roughgarden2013CS364A], Lecture 4, §2.2 remark after Theorem 2.1, p. 5): when `0 < W`, `0 ≤ α`,
  and `w i ≤ α * W` for every bidder `i`, even step 2 alone (`prefixWinners`) achieves surplus at
  least `(1 - α)` times the optimal welfare.

This module proves the mathematical properties of the greedy allocation rule and its critical-bid
mechanism over real bids; no machine-level running-time theorem is claimed here.

## Main definitions

* `SingleParameter.GreedyKnapsack.densityPrefix`, `prefixWinners`: step-2 maximal fitting prefix
  in bang-per-buck order.
* `SingleParameter.GreedyKnapsack.IsBestSingle`, `singleWinners`: step-3 best feasible single
  bidder.
* `SingleParameter.GreedyKnapsack.greedyWinners`, `allocation`, `mechanism`: greedy knapsack
  winners, 0-1 allocation rule, and critical-bid DSIC mechanism.

## Main results

* `SingleParameter.GreedyKnapsack.allocation_mem_knapsackFeasible`, `isBinary_allocation`:
  feasibility and 0-1 property.
* `SingleParameter.GreedyKnapsack.isMonotone_allocation`: monotonicity ([Roughgarden2013CS364A],
  Lecture 4, Exercise 18).
* `SingleParameter.GreedyKnapsack.mechanism_isDSIC`, `mechanism_isIR`, `mechanism_isNormalized`,
  `mechanism_payment_eq_myersonPayment`: DSIC, IR, normalization, and Myerson payment identity.
* `SingleParameter.GreedyKnapsack.two_mul_welfare_ge`: **Theorem 2.1** ([Roughgarden2013CS364A],
  Lecture 4, §2.2, p. 5): `1/2`-approximation to optimal knapsack welfare.
* `SingleParameter.GreedyKnapsack.one_sub_mul_welfare_le_prefixValue`: `(1 - α)`-approximation for
  small items `w i ≤ α * W` without step 3 ([Roughgarden2013CS364A], Lecture 4, §2.2, p. 5).

## References

* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
* [T. Roughgarden, *Twenty Lectures on Algorithmic Game Theory*][Roughgarden2016]
-/

public section

namespace Cslib.GameTheory.SingleParameter.GreedyKnapsack

open PriorityOrder

variable {ι : Type*}

/-! ### Step 1 & Step 2: Bang-per-buck order and prefix packing -/

section Order

variable [LinearOrder ι]

private theorem div_update_eq (w b : ι → ℝ) (i : ι) (z : ℝ) :
    (fun k => Function.update b i z k / w k) =
      Function.update (fun k => b k / w k) i (z / w i) :=
  funext <| Function.apply_update (fun k x => x / w k) b i z

variable [Fintype ι]

/-- Bidders ranked at or before `i` in the bang-per-buck order
`PriorityOrder.Beats (fun j => b j / w j)`. -/
@[expose] noncomputable def densityPrefix (w b : ι → ℝ) (i : ι) : Finset ι :=
  open Classical in insert i (Finset.univ.filter fun j => Beats (fun k => b k / w k) j i)

private theorem mem_densityPrefix_iff {w b : ι → ℝ} {i j : ι} :
    j ∈ densityPrefix w b i ↔ j = i ∨ Beats (fun k => b k / w k) j i := by
  classical
  simp only [densityPrefix, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem densityPrefix_subset_of_beats {w b : ι → ℝ} {j i : ι}
    (h : Beats (fun k => b k / w k) j i) : densityPrefix w b j ⊆ densityPrefix w b i :=
  fun _ hk => mem_densityPrefix_iff.2 <|
    (mem_densityPrefix_iff.1 hk).elim (· ▸ .inr h) fun hkj => .inr (beats_trans hkj h)

/-- Step 2 of the greedy knapsack rule ([Roughgarden2013CS364A], Lecture 4, §2.2): the set of
bidders whose bang-per-buck prefix fits within capacity `W`. -/
@[expose] noncomputable def prefixWinners (w : ι → ℝ) (W : ℝ) (b : ι → ℝ) : Finset ι :=
  open Classical in Finset.univ.filter fun i => ∑ j ∈ densityPrefix w b i, w j ≤ W

private theorem mem_prefixWinners_iff {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} {i : ι} :
    i ∈ prefixWinners w W b ↔ ∑ j ∈ densityPrefix w b i, w j ≤ W := by
  classical
  simp only [prefixWinners, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem prefixWinners_downward {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {W : ℝ} {b : ι → ℝ}
    {i j : ι} (hi : i ∈ prefixWinners w W b) (hji : Beats (fun k => b k / w k) j i) :
    j ∈ prefixWinners w W b :=
  mem_prefixWinners_iff.2 <| (Finset.sum_le_sum_of_subset_of_nonneg
    (densityPrefix_subset_of_beats hji) fun k _ _ => hw k).trans (mem_prefixWinners_iff.1 hi)

private theorem prefixWinners_sum_weight_le {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {W : ℝ} (hW : 0 ≤ W)
    (b : ι → ℝ) : ∑ j ∈ prefixWinners w W b, w j ≤ W := by
  rcases (prefixWinners w W b).eq_empty_or_nonempty with h | hne
  · simp [h, hW]
  · obtain ⟨m, hm, hlast⟩ := exists_beats_min (fun k => b k / w k) hne
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => mem_densityPrefix_iff.2 ?_)
      fun k _ _ => hw k).trans (mem_prefixWinners_iff.1 hm)
    exact (eq_or_ne x m).imp_right (hlast x hx)

/-! ### Step 3: Best feasible single bidder and greedy knapsack rule -/

/-- Bidder `i` is the unique highest-bidding feasible single bidder (`w i ≤ W`), breaking ties in
favour of smaller indices (`PriorityOrder.Beats b`). -/
@[expose] def IsBestSingle (w : ι → ℝ) (W : ℝ) (b : ι → ℝ) (i : ι) : Prop :=
  w i ≤ W ∧ ∀ j, w j ≤ W → j ≠ i → Beats b i j

/-- The singleton (or empty, if no bidder fits) set containing the best feasible single bidder. -/
@[expose] noncomputable def singleWinners (w : ι → ℝ) (W : ℝ) (b : ι → ℝ) : Finset ι :=
  open Classical in Finset.univ.filter (IsBestSingle w W b)

private theorem mem_singleWinners_iff {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} {i : ι} :
    i ∈ singleWinners w W b ↔ IsBestSingle w W b i := by
  classical
  simp only [singleWinners, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem singleWinners_eq_singleton_of_mem {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} {i : ι}
    (hi : i ∈ singleWinners w W b) : singleWinners w W b = {i} := by
  ext j
  simp only [Finset.mem_singleton, mem_singleWinners_iff]
  exact ⟨fun hj => by_contra fun hji =>
    beats_asymm ((mem_singleWinners_iff.1 hi).2 j hj.1 hji)
      (hj.2 i (mem_singleWinners_iff.1 hi).1 (Ne.symm hji)),
    fun h => h ▸ mem_singleWinners_iff.1 hi⟩

private theorem singleWinners_sum_weight_le {w : ι → ℝ} {W : ℝ} (hW : 0 ≤ W) (b : ι → ℝ) :
    ∑ j ∈ singleWinners w W b, w j ≤ W := by
  rcases (singleWinners w W b).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h, hW]
  · rw [singleWinners_eq_singleton_of_mem hi, Finset.sum_singleton]
    exact (mem_singleWinners_iff.1 hi).1

private theorem le_sum_singleWinners {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} {k : ι}
    (hk : w k ≤ W) : b k ≤ ∑ j ∈ singleWinners w W b, b j := by
  classical
  obtain ⟨m, hm, hmax⟩ := exists_beats_max b (A := Finset.univ.filter fun j => w j ≤ W)
    ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  have hbest : IsBestSingle w W b m :=
    ⟨(Finset.mem_filter.1 hm).2,
      fun j hj hjm => hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hjm⟩
  rw [singleWinners_eq_singleton_of_mem (mem_singleWinners_iff.2 hbest), Finset.sum_singleton]
  exact (eq_or_ne k m).elim (· ▸ le_rfl) fun hkm => le_of_beats (hbest.2 k hk hkm)

/-- **Greedy knapsack winning set** ([Roughgarden2013CS364A], Lecture 4, §2.2, step (3)): returns
whichever of `prefixWinners w W b` and `singleWinners w W b` has higher reported surplus (breaking
ties in favour of `prefixWinners`). -/
@[expose] noncomputable def greedyWinners (w : ι → ℝ) (W : ℝ) (b : ι → ℝ) : Finset ι :=
  open Classical in
  if ∑ j ∈ singleWinners w W b, b j ≤ ∑ j ∈ prefixWinners w W b, b j then
    prefixWinners w W b
  else
    singleWinners w W b

/-- **Greedy knapsack 0-1 allocation rule** ([Roughgarden2013CS364A], Lecture 4, §2.2). -/
@[expose] noncomputable def allocation (w : ι → ℝ) (W : ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  open Classical in if i ∈ greedyWinners w W b then 1 else 0

/-- **Greedy knapsack critical-bid mechanism** ([Roughgarden2013CS364A], Lecture 4, §2.2): pairs
`allocation w W` with Myerson's critical-bid payments (`SingleParameter.criticalBidMechanism`). -/
@[expose] noncomputable def mechanism (w : ι → ℝ) (W : ℝ) : Mechanism ι :=
  criticalBidMechanism (allocation w W)

private theorem sum_mul_allocation_eq (w : ι → ℝ) (W : ℝ) (b : ι → ℝ) (c : ι → ℝ) :
    ∑ i, c i * allocation w W b i = ∑ i ∈ greedyWinners w W b, c i := by
  classical
  simp only [allocation, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

/-- `allocation w W` is a 0-1 allocation rule. -/
theorem isBinary_allocation (w : ι → ℝ) (W : ℝ) : IsBinary (allocation w W) := fun _ _ _ => by
  classical
  unfold allocation
  split_ifs <;> simp

/-- For nonnegative sizes and capacity `W ≥ 0`, `allocation w W` always chooses a knapsack-feasible
allocation. -/
theorem allocation_mem_knapsackFeasible {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W : ℝ} (hW : 0 ≤ W)
    (b : ι → ℝ) : allocation w W b ∈ knapsackFeasible w W := by
  refine ⟨fun i => by classical unfold allocation; split_ifs <;> simp, ?_⟩
  rw [sum_mul_allocation_eq]
  unfold greedyWinners
  split_ifs
  · exact prefixWinners_sum_weight_le hw hW b
  · exact singleWinners_sum_weight_le hW b

/-! ### Monotonicity and DSIC / IR (Roughgarden Lecture 4, Exercise 18) -/

private theorem mem_prefixWinners_of_update {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {W : ℝ}
    {b : ι → ℝ} {i x : ι} {z : ℝ} (hz : b i ≤ z) (hxi : x ≠ i)
    (hx' : x ∈ prefixWinners w W (Function.update b i z)) : x ∈ prefixWinners w W b := by
  have hsub : densityPrefix w b x ⊆ densityPrefix w (Function.update b i z) x := fun y hy => by
    rw [mem_densityPrefix_iff, div_update_eq]
    rcases mem_densityPrefix_iff.1 hy with rfl | hyx
    · exact .inl rfl
    · rcases eq_or_ne y i with rfl | hyi
      · exact .inr (beats_update_left (div_le_div_of_nonneg_right hz (hw y)) hyx)
      · exact .inr ((beats_update_of_ne hyi hxi).2 hyx)
  exact mem_prefixWinners_iff.2 <|
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k).trans
      (mem_prefixWinners_iff.1 hx')

private theorem prefixWinners_update_eq_of_mem {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {W : ℝ}
    {b : ι → ℝ} {i : ι} {z : ℝ} (hz : b i ≤ z) (hi : i ∈ prefixWinners w W b) :
    prefixWinners w W (Function.update b i z) = prefixWinners w W b := by
  have hW : 0 ≤ W := (Finset.sum_nonneg fun k _ => hw k).trans (mem_prefixWinners_iff.1 hi)
  ext x
  refine ⟨fun hx' => (eq_or_ne x i).elim (· ▸ hi) fun hxi =>
    mem_prefixWinners_of_update hw hz hxi hx', fun hx => mem_prefixWinners_iff.2 ?_⟩
  have hsub : densityPrefix w (Function.update b i z) x ⊆ prefixWinners w W b := fun y hy => by
    rw [mem_densityPrefix_iff, div_update_eq] at hy
    rcases hy with rfl | hyx
    · exact hx
    · rcases eq_or_ne y i with rfl | hyi
      · exact hi
      · rcases eq_or_ne x i with rfl | hxi
        · exact prefixWinners_downward hw hi
            (beats_of_update_right (div_le_div_of_nonneg_right hz (hw x)) hyx)
        · exact prefixWinners_downward hw hx ((beats_update_of_ne hyi hxi).1 hyx)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k).trans
    (prefixWinners_sum_weight_le hw hW b)

/-- **Monotonicity of the greedy knapsack allocation rule** ([Roughgarden2013CS364A], Lecture 4,
Exercise 18): when all bidder sizes `w i` are nonnegative, raising bidder `i`'s bid from `z`
to `z' ≥ z` never turns a winner into a loser. -/
theorem isMonotone_allocation {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {W : ℝ} :
    IsMonotone (allocation w W) := by
  classical
  intro i b hb z hz z' _ hzz'
  set b₁ := Function.update b i z
  have hb₁_nn : 0 ≤ b₁ := update_nonneg hb i hz
  have hz₁ : b₁ i ≤ z' := by simpa only [b₁, Function.update_self] using hzz'
  change allocation w W b₁ i ≤ allocation w W (Function.update b i z') i
  rw [← Function.update_idem (f := b) (a := i) (v := z) (w := z')]
  set b₂ := Function.update b₁ i z'
  have hmem : i ∈ greedyWinners w W b₁ → i ∈ greedyWinners w W b₂ := fun h1 => by
    unfold greedyWinners at h1 ⊢
    split_ifs at h1 with hcmp1
    · have hpre_eq : prefixWinners w W b₂ = prefixWinners w W b₁ :=
        prefixWinners_update_eq_of_mem hw hz₁ h1
      have hpre_val : ∑ j ∈ prefixWinners w W b₁, b₁ j ≤ ∑ j ∈ prefixWinners w W b₂, b₂ j := by
        rw [hpre_eq]
        exact Finset.sum_le_sum fun j _ => (eq_or_ne j i).elim
          (fun h => h ▸ by simpa only [b₂, Function.update_self] using hz₁)
          (fun h => by simp only [b₂, Function.update_of_ne h, le_rfl])
      split_ifs with hcmp2
      · exact hpre_eq ▸ h1
      · by_contra hi_not
        have hsum_eq : ∑ j ∈ singleWinners w W b₂, b₂ j = ∑ j ∈ singleWinners w W b₂, b₁ j :=
          Finset.sum_update_of_notMem hi_not ..
        have hle_single :
            ∑ j ∈ singleWinners w W b₂, b₁ j ≤ ∑ j ∈ singleWinners w W b₁, b₁ j := by
          rcases (singleWinners w W b₂).eq_empty_or_nonempty with hemp | ⟨k, hk⟩
          · rw [hemp, Finset.sum_empty]
            exact Finset.sum_nonneg fun j _ => hb₁_nn j
          · rw [singleWinners_eq_singleton_of_mem hk, Finset.sum_singleton]
            exact le_sum_singleWinners (mem_singleWinners_iff.1 hk).1
        linarith
    · have hi_mem2 : i ∈ singleWinners w W b₂ :=
        mem_singleWinners_iff.2 ⟨(mem_singleWinners_iff.1 h1).1,
          fun j hj hji => beats_update_left hz₁ ((mem_singleWinners_iff.1 h1).2 j hj hji)⟩
      split_ifs with hcmp2
      · by_contra hi_pre2
        have hsub : prefixWinners w W b₂ ⊆ prefixWinners w W b₁ := fun x hx' =>
          mem_prefixWinners_of_update hw hz₁ (fun h => hi_pre2 (h ▸ hx')) hx'
        have hpre_le : ∑ j ∈ prefixWinners w W b₂, b₂ j ≤ ∑ j ∈ prefixWinners w W b₁, b₁ j :=
          (Finset.sum_update_of_notMem hi_pre2 ..).trans_le
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hb₁_nn j)
        have hsing1 : ∑ j ∈ singleWinners w W b₁, b₁ j = b₁ i := by
          rw [singleWinners_eq_singleton_of_mem h1, Finset.sum_singleton]
        have hsing2 : ∑ j ∈ singleWinners w W b₂, b₂ j = z' := by
          rw [singleWinners_eq_singleton_of_mem hi_mem2, Finset.sum_singleton]
          exact Function.update_self i z' b₁
        linarith
      · exact hi_mem2
  unfold allocation
  split_ifs <;> simp_all

/-- **Greedy knapsack mechanism is DSIC** ([Roughgarden2013CS364A], Lecture 4, §2.2 & Ex. 18). -/
theorem mechanism_isDSIC {w : ι → ℝ} (hw : ∀ i, 0 < w i) (W : ℝ) :
    (mechanism w W).IsDSIC :=
  criticalBidMechanism_isDSIC (isMonotone_allocation fun i => (hw i).le) (isBinary_allocation w W)

/-- **Greedy knapsack mechanism is individually rational.** -/
theorem mechanism_isIR (w : ι → ℝ) (W : ℝ) : (mechanism w W).IsIR :=
  criticalBidMechanism_isIR (isBinary_allocation w W)

/-- **Greedy knapsack mechanism is normalized** (a zero bid pays `0`). -/
theorem mechanism_isNormalized (w : ι → ℝ) (W : ℝ) : (mechanism w W).IsNormalized :=
  criticalBidMechanism_isNormalized (isBinary_allocation w W)

/-- **Greedy knapsack critical-bid payments equal Myerson's payments.** -/
theorem mechanism_payment_eq_myersonPayment {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (W : ℝ)
    {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) :
    (mechanism w W).payment b i = myersonPayment (allocation w W) b i :=
  criticalBid_mul_eq_myersonPayment (isMonotone_allocation hw) (isBinary_allocation w W) hb i

/-! ### Approximation guarantees (Roughgarden Lecture 4, §2.2, Theorem 2.1) -/

omit [LinearOrder ι] in
private theorem welfare_nonneg_of_mem {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} (hb : 0 ≤ b)
    {y : ι → ℝ} (hy : y ∈ knapsackFeasible w W) : 0 ≤ ∑ i, b i * y i :=
  Finset.sum_nonneg fun i _ => by rcases hy.1 i with h | h <;> simp [h, show 0 ≤ b i from hb i]

private theorem welfare_le_prefix_of_not_nonempty {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} (hb : 0 ≤ b)
    {y : ι → ℝ} (hy : y ∈ knapsackFeasible w W)
    (hne : ¬ (Finset.univ \ prefixWinners w W b).Nonempty) :
    ∑ i, b i * y i ≤ ∑ j ∈ prefixWinners w W b, b j := by
  have hpre : prefixWinners w W b = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _)
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 hne))
  rw [hpre]
  exact Finset.sum_le_sum fun i _ => by
    rcases hy.1 i with h | h <;> simp [h, show 0 ≤ b i from hb i]

/-- Fractional-knapsack cutoff bound at the stopping bidder `k`: when `prefixWinners w W b ≠ univ`,
letting `k` be the first bidder outside `prefixWinners` in bang-per-buck order gives
`∑ i, b i * y i ≤ prefixVal + (b k / w k) * (W - ∑ j ∈ prefixWinners, w j)`. -/
private theorem welfare_le_prefix_add_cutoff {w : ι → ℝ} (hw : ∀ i, 0 < w i) {W : ℝ}
    {b : ι → ℝ} (hb : 0 ≤ b) {y : ι → ℝ} (hy : y ∈ knapsackFeasible w W)
    (hne : (Finset.univ \ prefixWinners w W b).Nonempty) :
    ∃ k ∈ Finset.univ \ prefixWinners w W b,
      W < ∑ j ∈ prefixWinners w W b, w j + w k ∧
      (∀ j ∈ prefixWinners w W b, b k / w k ≤ b j / w j) ∧
      ∑ i, b i * y i ≤
        (∑ j ∈ prefixWinners w W b, b j) +
          (b k / w k) * (W - ∑ j ∈ prefixWinners w W b, w j) := by
  classical
  set S := prefixWinners w W b
  obtain ⟨k, hk, hfirst⟩ := exists_beats_max (fun r => b r / w r) hne
  have hk_not : k ∉ S := (Finset.mem_sdiff.1 hk).2
  have hS_beats_k : ∀ j ∈ S, Beats (fun r => b r / w r) j k := fun j hj =>
    (beats_trichotomous (i := j) (j := k) fun h => hk_not (h ▸ hj)).resolve_right fun hkj =>
      hk_not (prefixWinners_downward (fun r => (hw r).le) hj hkj)
  have hpref_k : densityPrefix w b k = insert k S := by
    ext j
    simp only [mem_densityPrefix_iff, Finset.mem_insert]
    refine ⟨Or.imp_right fun hjk => by_contra fun hjnot => ?_, Or.imp_right (hS_beats_k j)⟩
    exact beats_asymm (hfirst j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjnot⟩)
      fun h => beats_irrefl _ k (h ▸ hjk)) hjk
  have hoverflow : W < ∑ j ∈ S, w j + w k := by
    have hnot : ¬ ∑ j ∈ densityPrefix w b k, w j ≤ W := mt mem_prefixWinners_iff.2 hk_not
    rw [hpref_k, Finset.sum_insert hk_not] at hnot
    linarith
  have hrat_in : ∀ j ∈ S, b k / w k ≤ b j / w j := fun j hj => le_of_beats (hS_beats_k j hj)
  have hrat_out : ∀ j ∉ S, b j / w j ≤ b k / w k := fun j hj =>
    (eq_or_ne j k).elim (· ▸ le_rfl) fun hjk =>
      le_of_beats (hfirst j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩) hjk)
  set ρ : ℝ := b k / w k
  have hterm : ∀ j : ι, (b j - ρ * w j) * y j ≤ if j ∈ S then b j - ρ * w j else 0 := fun j => by
    rcases hy.1 j with h0 | h1
    · rw [h0, mul_zero]
      split_ifs with hj
      · linarith [(le_div_iff₀ (hw j)).1 (hrat_in j hj)]
      · exact le_rfl
    · rw [h1, mul_one]
      split_ifs with hj
      · exact le_rfl
      · linarith [(div_le_iff₀ (hw j)).1 (hrat_out j hj)]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    mul_assoc, ← Finset.mul_sum] at hsum
  have hW_le : ρ * ∑ j : ι, w j * y j ≤ ρ * W :=
    mul_le_mul_of_nonneg_left hy.2 (div_nonneg (hb k) (hw k).le)
  exact ⟨k, hk, hoverflow, hrat_in, by linarith⟩

/-- **Greedy knapsack is a `1/2`-approximation to optimal welfare** ([Roughgarden2013CS364A],
Lecture 4, §2.2, Theorem 2.1, p. 5): assuming `0 < w i ≤ W` for every bidder `i` and nonnegative
bids `b`, twice the surplus of `allocation w W b` is at least the surplus of every knapsack-feasible
allocation `y ∈ knapsackFeasible w W`. -/
theorem two_mul_welfare_ge {w : ι → ℝ} (hw : ∀ i, 0 < w i) {W : ℝ} (hfit : ∀ i, w i ≤ W)
    {b : ι → ℝ} (hb : 0 ≤ b) {y : ι → ℝ} (hy : y ∈ knapsackFeasible w W) :
    ∑ i, b i * y i ≤ 2 * ∑ i, b i * allocation w W b i := by
  classical
  rw [sum_mul_allocation_eq]
  have hgreedy : ∑ j ∈ greedyWinners w W b, b j =
      max (∑ j ∈ prefixWinners w W b, b j) (∑ j ∈ singleWinners w W b, b j) := by
    unfold greedyWinners
    split_ifs with h
    · exact (max_eq_left h).symm
    · exact (max_eq_right (le_of_not_ge h)).symm
  rw [hgreedy]
  by_cases hne : (Finset.univ \ prefixWinners w W b).Nonempty
  · obtain ⟨k, _, hoverflow, _, hcut⟩ := welfare_le_prefix_add_cutoff hw hb hy hne
    have hcut_k : (b k / w k) * (W - ∑ j ∈ prefixWinners w W b, w j) ≤ b k := by
      calc (b k / w k) * (W - ∑ j ∈ prefixWinners w W b, w j)
          ≤ (b k / w k) * w k := by
            have : 0 ≤ b k := hb k
            have := hw k
            gcongr
            linarith
        _ = b k := div_mul_cancel₀ (b k) (hw k).ne'
    linarith [le_sum_singleWinners (b := b) (hfit k),
      le_max_left (∑ j ∈ prefixWinners w W b, b j) (∑ j ∈ singleWinners w W b, b j),
      le_max_right (∑ j ∈ prefixWinners w W b, b j) (∑ j ∈ singleWinners w W b, b j)]
  · linarith [welfare_le_prefix_of_not_nonempty hb hy hne,
      Finset.sum_nonneg fun j (_ : j ∈ prefixWinners w W b) => hb j,
      le_max_left (∑ j ∈ prefixWinners w W b, b j) (∑ j ∈ singleWinners w W b, b j)]

/-- **Small-item `(1 - α)`-approximation without step 3** ([Roughgarden2013CS364A], Lecture 4,
§2.2 remark after Theorem 2.1, p. 5): when `0 < W`, `0 ≤ α`, and every bidder satisfies
`0 < w i ≤ α * W`, step 2 alone (`prefixWinners`) already achieves surplus at least `(1 - α)` times
the surplus of every knapsack-feasible allocation `y ∈ knapsackFeasible w W`. -/
theorem one_sub_mul_welfare_le_prefixValue {w : ι → ℝ} (hw : ∀ i, 0 < w i) {W α : ℝ}
    (hW : 0 < W) (hα0 : 0 ≤ α) (hsmall : ∀ i, w i ≤ α * W)
    {b : ι → ℝ} (hb : 0 ≤ b) {y : ι → ℝ} (hy : y ∈ knapsackFeasible w W) :
    (1 - α) * ∑ i, b i * y i ≤ ∑ j ∈ prefixWinners w W b, b j := by
  classical
  have hopt_nn := welfare_nonneg_of_mem hb hy
  by_cases hne : (Finset.univ \ prefixWinners w W b).Nonempty
  · obtain ⟨k, _, hoverflow, hrat_in, hcut⟩ := welfare_le_prefix_add_cutoff hw hb hy hne
    set S := prefixWinners w W b
    have hWS_le : ∑ j ∈ S, w j ≤ W := prefixWinners_sum_weight_le (fun i => (hw i).le) hW.le b
    have hWS_nn : 0 ≤ ∑ j ∈ S, w j := Finset.sum_nonneg fun j _ => (hw j).le
    have hPS_ge : (b k / w k) * ∑ j ∈ S, w j ≤ ∑ j ∈ S, b j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => (le_div_iff₀ (hw j)).1 (hrat_in j hj)
    have h1 := mul_le_mul_of_nonneg_left hcut hWS_nn
    have h2 := mul_le_mul_of_nonneg_right hPS_ge (sub_nonneg.2 hWS_le)
    nlinarith [hsmall k]
  · nlinarith [welfare_le_prefix_of_not_nonempty hb hy hne]

end Order

end Cslib.GameTheory.SingleParameter.GreedyKnapsack
