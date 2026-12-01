/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Knapsack
public import CslibFrontier.GameTheory.Mechanism.MultiUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greedy 1/2-approximate DSIC knapsack auction

In a single-parameter knapsack auction ([Roughgarden2013CS364A], Lecture 4, §2.2, pp. 4–5;
[Roughgarden2016], Lecture 4), bidder `i : ι` has a publicly known positive size `w i > 0` and
private nonnegative bid `b i ≥ 0`, and the seller has capacity `W ≥ 0` with feasible allocations
`SingleParameter.knapsackFeasible w W` (`CslibFrontier.GameTheory.Mechanism.Knapsack`).

Because exact knapsack welfare maximization is NP-hard, Roughgarden's greedy allocation rule
(`GreedyKnapsack.allocation w W`) trades exact optimality for a simple `1/2`-approximation,
reusing the canonical tie-broken strict comparison `SingleParameter.MultiUnit.Beats`:

1. Order bidders by decreasing bang-per-buck `fun i => b i / w i`, breaking ties in favour of
   smaller indices (`MultiUnit.Beats (fun i => b i / w i)`).
2. Pack bidders in that order until the first bidder that does not fit and halt (`prefixWinners`:
   equivalently, when `w j > 0`, all bidders whose bang-per-buck prefix fits within `W`).
3. Return whichever of `prefixWinners` and the highest feasible single bidder (`singleWinners`,
   ordered by `MultiUnit.Beats b`) achieves larger reported surplus (`greedyWinners`).

This module proves:

* **Feasibility and binarity** (`allocation_mem_knapsackFeasible`, `isBinary_allocation`): for
  nonnegative sizes and `W ≥ 0`, `allocation w W` always outputs a 0-1 knapsack-feasible vector.
* **Monotonicity and DSIC / IR** (`isMonotone_allocation`, `mechanism_isDSIC`, `mechanism_isIR`,
  `mechanism_isNormalized`, `mechanism_payment_eq_myersonPayment`; [Roughgarden2013CS364A],
  Lecture 4, Exercise 18): when all `w i > 0` and `W ≥ 0`, the greedy allocation rule is monotone,
  so pairing it with `SingleParameter.criticalBidMechanism` yields a DSIC, individually rational,
  normalized mechanism whose payments agree with Myerson's integral formula.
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

open MultiUnit (Beats beats_irrefl beats_trans beats_trichotomous le_of_beats)

variable {ι : Type*}

/-! ### Strict linear orders on finite sets -/

private theorem exists_min_of_strictOrder {α : Type*} {r : α → α → Prop}
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htrich : ∀ {x y}, x ≠ y → r x y ∨ r y x) {s : Finset α} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≠ m → r m x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx hxa => absurd (Finset.mem_singleton.1 hx) hxa⟩
    · obtain ⟨m, hm, hmin⟩ := ih ht
      have ham : a ≠ m := fun h => ha (h ▸ hm)
      rcases htrich ham with h | h
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx hxa => ?_⟩
        have hxt : x ∈ t := (Finset.mem_insert.1 hx).resolve_left hxa
        rcases eq_or_ne x m with rfl | hxm
        · exact h
        · exact htrans h (hmin x hxt hxm)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxt
        · exact h
        · exact hmin x hxt hxm

/-! ### Step 1 & Step 2: Bang-per-buck order and prefix packing -/

section Order

variable [LinearOrder ι]

private theorem beats_update_of_ne {s : ι → ℝ} {i x y : ι} {v : ℝ} (hxi : x ≠ i) (hyi : y ≠ i) :
    Beats (Function.update s i v) x y ↔ Beats s x y := by
  simp only [Beats, Function.update_of_ne hxi, Function.update_of_ne hyi]

private theorem beats_update_left {s : ι → ℝ} {i x : ι} {v : ℝ} (hv : s i ≤ v)
    (h : Beats s i x) : Beats (Function.update s i v) i x := by
  have hxi : x ≠ i := fun hEq => beats_irrefl s i (hEq ▸ h)
  rw [Beats, Function.update_self, Function.update_of_ne hxi]
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl (hlt.trans_le hv)
  · rcases hv.lt_or_eq with hlt' | heq'
    · exact Or.inl (heq ▸ hlt')
    · exact Or.inr ⟨heq.trans heq', hlt⟩

private theorem beats_of_update_right {s : ι → ℝ} {i x : ι} {v : ℝ} (hv : s i ≤ v)
    (h : Beats (Function.update s i v) x i) : Beats s x i := by
  have hxi : x ≠ i := fun hEq => beats_irrefl (Function.update s i v) i (hEq ▸ h)
  rw [Beats, Function.update_self, Function.update_of_ne hxi] at h
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl (hv.trans_lt hlt)
  · rcases hv.lt_or_eq with hlt' | heq'
    · exact Or.inl (heq ▸ hlt')
    · exact Or.inr ⟨heq'.trans heq, hlt⟩

private theorem div_update_eq (w b : ι → ℝ) (i : ι) (z : ℝ) :
    (fun k => Function.update b i z k / w k) =
      Function.update (fun k => b k / w k) i (z / w i) := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp
  · simp [Function.update_of_ne hki]

variable [Fintype ι]

/-- Bidders ranked at or before `i` in the bang-per-buck order
`MultiUnit.Beats (fun j => b j / w j)`. -/
@[expose] noncomputable def densityPrefix (w b : ι → ℝ) (i : ι) : Finset ι :=
  open Classical in insert i (Finset.univ.filter fun j => Beats (fun k => b k / w k) j i)

private theorem mem_densityPrefix_iff {w b : ι → ℝ} {i j : ι} :
    j ∈ densityPrefix w b i ↔ j = i ∨ Beats (fun k => b k / w k) j i := by
  classical
  simp only [densityPrefix, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem densityPrefix_subset_of_beats {w b : ι → ℝ} {j i : ι}
    (h : Beats (fun k => b k / w k) j i) : densityPrefix w b j ⊆ densityPrefix w b i := by
  intro k hk
  rw [mem_densityPrefix_iff] at hk ⊢
  rcases hk with rfl | hkj
  · exact Or.inr h
  · exact Or.inr (beats_trans hkj h)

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
    j ∈ prefixWinners w W b := by
  rw [mem_prefixWinners_iff] at hi ⊢
  exact (Finset.sum_le_sum_of_subset_of_nonneg (densityPrefix_subset_of_beats hji)
    fun k _ _ => hw k).trans hi

private theorem prefixWinners_sum_weight_le {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {W : ℝ} (hW : 0 ≤ W)
    (b : ι → ℝ) : ∑ j ∈ prefixWinners w W b, w j ≤ W := by
  rcases (prefixWinners w W b).eq_empty_or_nonempty with h | hne
  · rw [h, Finset.sum_empty]; exact hW
  · obtain ⟨m, hm, hlast⟩ := exists_min_of_strictOrder
      (r := fun x y => Beats (fun k => b k / w k) y x)
      (fun hxy hyz => beats_trans hyz hxy)
      (fun hne => (beats_trichotomous hne).symm) hne
    have hsub : prefixWinners w W b ⊆ densityPrefix w b m := fun x hx => by
      rw [mem_densityPrefix_iff]
      rcases eq_or_ne x m with rfl | hxm
      · exact Or.inl rfl
      · exact Or.inr (hlast x hx hxm)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k).trans
      (mem_prefixWinners_iff.1 hm)

/-! ### Step 3: Best feasible single bidder and greedy knapsack rule -/

/-- Bidder `i` is the unique highest-bidding feasible single bidder (`w i ≤ W`), breaking ties in
favour of smaller indices (`MultiUnit.Beats b`). -/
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
  rw [Finset.mem_singleton, mem_singleWinners_iff]
  refine ⟨fun hj => ?_, fun h => h ▸ mem_singleWinners_iff.1 hi⟩
  by_contra hji
  have hi' := mem_singleWinners_iff.1 hi
  exact beats_irrefl b i (beats_trans (hi'.2 j hj.1 hji) (hj.2 i hi'.1 (Ne.symm hji)))

private theorem singleWinners_sum_weight_le {w : ι → ℝ} {W : ℝ} (hW : 0 ≤ W) (b : ι → ℝ) :
    ∑ j ∈ singleWinners w W b, w j ≤ W := by
  rcases (singleWinners w W b).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, Finset.sum_empty]; exact hW
  · rw [singleWinners_eq_singleton_of_mem hi, Finset.sum_singleton]
    exact (mem_singleWinners_iff.1 hi).1

private theorem le_sum_singleWinners {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} {k : ι}
    (hk : w k ≤ W) : b k ≤ ∑ j ∈ singleWinners w W b, b j := by
  classical
  let F : Finset ι := Finset.univ.filter fun j => w j ≤ W
  have hF : F.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_of_strictOrder
    (r := Beats b) beats_trans beats_trichotomous hF
  have hm_best : IsBestSingle w W b m :=
    ⟨(Finset.mem_filter.1 hm).2,
      fun j hj hjm => hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hjm⟩
  have hm_mem : m ∈ singleWinners w W b := mem_singleWinners_iff.2 hm_best
  rw [singleWinners_eq_singleton_of_mem hm_mem, Finset.sum_singleton]
  rcases eq_or_ne k m with rfl | hkm
  · exact le_rfl
  · exact le_of_beats (hm_best.2 k hk hkm)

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
theorem isBinary_allocation (w : ι → ℝ) (W : ℝ) : IsBinary (allocation w W) := fun b _ i => by
  classical
  unfold allocation
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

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

private theorem prefixWinners_update_eq_of_mem {w : ι → ℝ} (hw : ∀ k, 0 < w k) {W : ℝ}
    {b : ι → ℝ} {i : ι} {z : ℝ} (hz : b i ≤ z) (hi : i ∈ prefixWinners w W b) :
    prefixWinners w W (Function.update b i z) = prefixWinners w W b := by
  have hw0 : ∀ k, 0 ≤ w k := fun k => (hw k).le
  have hW : 0 ≤ W :=
    (Finset.sum_nonneg fun k _ => hw0 k).trans (mem_prefixWinners_iff.1 hi)
  have hdiv : b i / w i ≤ z / w i := div_le_div_of_nonneg_right hz (hw i).le
  ext x
  constructor
  · intro hx'
    by_contra hx
    have hxi : x ≠ i := fun h => hx (h ▸ hi)
    have hsub : densityPrefix w b x ⊆ densityPrefix w (Function.update b i z) x := by
      intro y hy
      rw [mem_densityPrefix_iff] at hy ⊢
      rw [div_update_eq]
      rcases hy with rfl | hyx
      · exact Or.inl rfl
      · by_cases hyi : y = i
        · subst hyi; exact Or.inr (beats_update_left hdiv hyx)
        · exact Or.inr ((beats_update_of_ne hyi hxi).2 hyx)
    have hle : ∑ k ∈ densityPrefix w b x, w k ≤
        ∑ k ∈ densityPrefix w (Function.update b i z) x, w k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw0 k
    exact hx (mem_prefixWinners_iff.2 (hle.trans (mem_prefixWinners_iff.1 hx')))
  · intro hx
    rw [mem_prefixWinners_iff]
    have hsub : densityPrefix w (Function.update b i z) x ⊆ prefixWinners w W b := by
      intro y hy
      rw [mem_densityPrefix_iff, div_update_eq] at hy
      rcases hy with rfl | hyx
      · exact hx
      · by_cases hyi : y = i
        · exact hyi ▸ hi
        · by_cases hxi : x = i
          · exact prefixWinners_downward hw0 hi (beats_of_update_right hdiv (hxi ▸ hyx))
          · exact prefixWinners_downward hw0 hx ((beats_update_of_ne hyi hxi).1 hyx)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw0 k).trans
      (prefixWinners_sum_weight_le hw0 hW b)

private theorem prefixWinners_update_subset_of_notMem {w : ι → ℝ} (hw : ∀ k, 0 < w k) {W : ℝ}
    {b : ι → ℝ} {i : ι} {z : ℝ} (hz : b i ≤ z)
    (hi' : i ∉ prefixWinners w W (Function.update b i z)) :
    prefixWinners w W (Function.update b i z) ⊆ prefixWinners w W b := by
  have hw0 : ∀ k, 0 ≤ w k := fun k => (hw k).le
  have hdiv : b i / w i ≤ z / w i := div_le_div_of_nonneg_right hz (hw i).le
  intro x hx'
  have hxi : x ≠ i := fun h => hi' (h ▸ hx')
  have hx_beats_i : Beats (fun k => Function.update b i z k / w k) x i :=
    (beats_trichotomous hxi).resolve_right fun hi_beats_x =>
      hi' (prefixWinners_downward hw0 hx' hi_beats_x)
  rw [div_update_eq] at hx_beats_i
  have hsub : densityPrefix w b x ⊆ densityPrefix w (Function.update b i z) x := by
    intro y hy
    rw [mem_densityPrefix_iff] at hy ⊢
    rw [div_update_eq]
    rcases hy with rfl | hyx
    · exact Or.inl rfl
    · by_cases hyi : y = i
      · have hbi := beats_update_left (s := fun k => b k / w k) hdiv (hyi ▸ hyx)
        exact absurd (beats_trans hbi hx_beats_i) (beats_irrefl _ _)
      · exact Or.inr ((beats_update_of_ne hyi hxi).2 hyx)
  exact mem_prefixWinners_iff.2
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw0 k).trans
      (mem_prefixWinners_iff.1 hx'))

/-- **Monotonicity of the greedy knapsack allocation rule** ([Roughgarden2013CS364A], Lecture 4,
Exercise 18): when all bidder sizes `w i` are strictly positive, raising bidder `i`'s bid from `z`
to `z' ≥ z` never turns a winner into a loser. -/
theorem isMonotone_allocation {w : ι → ℝ} (hw : ∀ i, 0 < w i) {W : ℝ} :
    IsMonotone (allocation w W) := by
  classical
  intro i b hb z hz z' hz' hzz'
  set b₁ := Function.update b i z
  set b₂ := Function.update b i z'
  have hb₁_nonneg : 0 ≤ b₁ := update_nonneg hb i hz
  have hb₂_eq : b₂ = Function.update b₁ i z' := by simp only [b₁, b₂, Function.update_idem]
  have hb₁_i : b₁ i = z := Function.update_self i z b
  change allocation w W b₁ i ≤ allocation w W b₂ i
  unfold allocation
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    unfold greedyWinners at h1 ⊢
    split_ifs at h1 with hcmp1
    · have hpre_eq : prefixWinners w W b₂ = prefixWinners w W b₁ := by
        rw [hb₂_eq]
        exact prefixWinners_update_eq_of_mem hw (hb₁_i ▸ hzz') h1
      have hpre_val : ∑ j ∈ prefixWinners w W b₁, b₁ j ≤ ∑ j ∈ prefixWinners w W b₂, b₂ j := by
        rw [hpre_eq]
        refine Finset.sum_le_sum fun j _ => ?_
        rcases eq_or_ne j i with rfl | hji
        · simp only [b₁, b₂, Function.update_self]; exact hzz'
        · simp only [b₁, b₂, Function.update_of_ne hji, le_rfl]
      split_ifs with hcmp2
      · rw [hpre_eq]; exact h1
      · by_contra hi_not
        have hsum_eq : ∑ j ∈ singleWinners w W b₂, b₂ j = ∑ j ∈ singleWinners w W b₂, b₁ j :=
          Finset.sum_congr rfl fun j hj => by
            have hji : j ≠ i := fun h => hi_not (h ▸ hj)
            simp only [b₁, b₂, Function.update_of_ne hji]
        have hle_single :
            ∑ j ∈ singleWinners w W b₂, b₁ j ≤ ∑ j ∈ singleWinners w W b₁, b₁ j := by
          rcases (singleWinners w W b₂).eq_empty_or_nonempty with hemp | ⟨k, hk⟩
          · rw [hemp, Finset.sum_empty]
            exact Finset.sum_nonneg fun j _ => hb₁_nonneg j
          · rw [singleWinners_eq_singleton_of_mem hk, Finset.sum_singleton]
            exact le_sum_singleWinners (mem_singleWinners_iff.1 hk).1
        linarith
    · have hi_best1 : IsBestSingle w W b₁ i := mem_singleWinners_iff.1 h1
      have hi_best2 : IsBestSingle w W b₂ i :=
        ⟨hi_best1.1, fun j hj hji => by
          rw [hb₂_eq]
          exact beats_update_left (hb₁_i ▸ hzz') (hi_best1.2 j hj hji)⟩
      have hi_mem2 : i ∈ singleWinners w W b₂ := mem_singleWinners_iff.2 hi_best2
      by_cases hi_pre2 : i ∈ prefixWinners w W b₂
      · split_ifs
        · exact hi_pre2
        · exact hi_mem2
      · have hsub : prefixWinners w W b₂ ⊆ prefixWinners w W b₁ := by
          rw [hb₂_eq]
          exact prefixWinners_update_subset_of_notMem hw (hb₁_i ▸ hzz') (hb₂_eq ▸ hi_pre2)
        have hpre_le : ∑ j ∈ prefixWinners w W b₂, b₂ j ≤ ∑ j ∈ prefixWinners w W b₁, b₁ j := by
          have heq : ∑ j ∈ prefixWinners w W b₂, b₂ j = ∑ j ∈ prefixWinners w W b₂, b₁ j :=
            Finset.sum_congr rfl fun j hj => by
              have hji : j ≠ i := fun h => hi_pre2 (h ▸ hj)
              simp only [b₁, b₂, Function.update_of_ne hji]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hb₁_nonneg j
        have hsing1 : ∑ j ∈ singleWinners w W b₁, b₁ j = z := by
          rw [singleWinners_eq_singleton_of_mem h1, Finset.sum_singleton, hb₁_i]
        have hsing2 : ∑ j ∈ singleWinners w W b₂, b₂ j = z' := by
          rw [singleWinners_eq_singleton_of_mem hi_mem2, Finset.sum_singleton]
          exact Function.update_self i z' b
        have hlt2 : ∑ j ∈ prefixWinners w W b₂, b₂ j < ∑ j ∈ singleWinners w W b₂, b₂ j := by
          linarith
        rw [ite_eq_right (not_le.2 hlt2)]
        exact hi_mem2
  · exact zero_le_one
  · exact le_rfl

/-- **Greedy knapsack mechanism is DSIC** ([Roughgarden2013CS364A], Lecture 4, §2.2 & Ex. 18). -/
theorem mechanism_isDSIC {w : ι → ℝ} (hw : ∀ i, 0 < w i) (W : ℝ) :
    (mechanism w W).IsDSIC :=
  criticalBidMechanism_isDSIC (isMonotone_allocation hw) (isBinary_allocation w W)

/-- **Greedy knapsack mechanism is individually rational.** -/
theorem mechanism_isIR (w : ι → ℝ) (W : ℝ) : (mechanism w W).IsIR :=
  criticalBidMechanism_isIR (isBinary_allocation w W)

/-- **Greedy knapsack mechanism is normalized** (a zero bid pays `0`). -/
theorem mechanism_isNormalized (w : ι → ℝ) (W : ℝ) : (mechanism w W).IsNormalized :=
  criticalBidMechanism_isNormalized (isBinary_allocation w W)

/-- **Greedy knapsack critical-bid payments equal Myerson's payments.** -/
theorem mechanism_payment_eq_myersonPayment {w : ι → ℝ} (hw : ∀ i, 0 < w i) (W : ℝ)
    {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) :
    (mechanism w W).payment b i = myersonPayment (allocation w W) b i :=
  criticalBid_mul_eq_myersonPayment (isMonotone_allocation hw) (isBinary_allocation w W) hb i

/-! ### Approximation guarantees (Roughgarden Lecture 4, §2.2, Theorem 2.1) -/

omit [LinearOrder ι] in
private theorem welfare_nonneg_of_mem {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} (hb : 0 ≤ b)
    {y : ι → ℝ} (hy : y ∈ knapsackFeasible w W) : 0 ≤ ∑ i, b i * y i :=
  Finset.sum_nonneg fun i _ => by
    rcases hy.1 i with h0 | h1
    · rw [h0, mul_zero]
    · rw [h1, mul_one]; exact hb i

private theorem welfare_le_prefix_of_not_nonempty {w : ι → ℝ} {W : ℝ} {b : ι → ℝ} (hb : 0 ≤ b)
    {y : ι → ℝ} (hy : y ∈ knapsackFeasible w W)
    (hne : ¬ (Finset.univ \ prefixWinners w W b).Nonempty) :
    ∑ i, b i * y i ≤ ∑ j ∈ prefixWinners w W b, b j := by
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
  have hpre_univ : prefixWinners w W b = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _) hne
  rw [hpre_univ]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases hy.1 i with h0 | h1
  · rw [h0, mul_zero]; exact hb i
  · rw [h1, mul_one]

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
  obtain ⟨k, hk, hfirst⟩ := exists_min_of_strictOrder
    (r := Beats (fun r => b r / w r)) beats_trans beats_trichotomous hne
  have hk_not : k ∉ S := (Finset.mem_sdiff.1 hk).2
  have hS_beats_k : ∀ j ∈ S, Beats (fun r => b r / w r) j k := fun j hj => by
    have hjk : j ≠ k := fun h => hk_not (h ▸ hj)
    exact (beats_trichotomous hjk).resolve_right fun hkj =>
      hk_not (prefixWinners_downward (fun r => (hw r).le) hj hkj)
  have hpref_k : densityPrefix w b k = insert k S := by
    ext j
    rw [mem_densityPrefix_iff, Finset.mem_insert]
    constructor
    · rintro (rfl | hjk)
      · exact Or.inl rfl
      · right
        by_contra hjnot
        have hjdiff : j ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjnot⟩
        have hjk_ne : j ≠ k := fun h => beats_irrefl _ k (h ▸ hjk)
        exact beats_irrefl _ k (beats_trans (hfirst j hjdiff hjk_ne) hjk)
    · rintro (rfl | hjS)
      · exact Or.inl rfl
      · exact Or.inr (hS_beats_k j hjS)
  have hoverflow : W < ∑ j ∈ S, w j + w k := by
    have hnot_le : ¬ ∑ j ∈ densityPrefix w b k, w j ≤ W := fun hle =>
      hk_not (mem_prefixWinners_iff.2 hle)
    rw [hpref_k, Finset.sum_insert hk_not] at hnot_le
    linarith
  have hrat_in : ∀ j ∈ S, b k / w k ≤ b j / w j := fun j hj =>
    le_of_beats (hS_beats_k j hj)
  have hrat_out : ∀ j ∉ S, b j / w j ≤ b k / w k := fun j hj => by
    rcases eq_or_ne j k with rfl | hjk
    · exact le_rfl
    · exact le_of_beats (hfirst j (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩) hjk)
  set ρ : ℝ := b k / w k
  have hρ0 : 0 ≤ ρ := div_nonneg (hb k) (hw k).le
  have hy01 : ∀ j, 0 ≤ y j ∧ y j ≤ 1 := fun j => by
    rcases hy.1 j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hterm : ∀ j : ι, (b j - ρ * w j) * y j ≤ if j ∈ S then b j - ρ * w j else 0 := fun j => by
    split_ifs with hj
    · have hnn : 0 ≤ b j - ρ * w j := by
        have := (le_div_iff₀ (hw j)).1 (hrat_in j hj)
        linarith
      nlinarith [(hy01 j).2]
    · have hnp : b j - ρ * w j ≤ 0 := by
        have := (div_le_iff₀ (hw j)).1 (hrat_out j hj)
        linarith
      nlinarith [(hy01 j).1]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter] at hsum
  have hmul_y : ∑ j : ι, ρ * w j * y j = ρ * ∑ j : ι, w j * y j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hmul_S : ∑ j ∈ S, ρ * w j = ρ * ∑ j ∈ S, w j := by rw [Finset.mul_sum]
  rw [hmul_y, hmul_S] at hsum
  have hW_le : ρ * ∑ j : ι, w j * y j ≤ ρ * W := mul_le_mul_of_nonneg_left hy.2 hρ0
  refine ⟨k, hk, hoverflow, hrat_in, ?_⟩
  linarith

/-- **Greedy knapsack is a `1/2`-approximation to optimal welfare** ([Roughgarden2013CS364A],
Lecture 4, §2.2, Theorem 2.1, p. 5): assuming `0 < w i ≤ W` for every bidder `i` and nonnegative
bids `b`, twice the surplus of `allocation w W b` is at least the surplus of every knapsack-feasible
allocation `y ∈ knapsackFeasible w W`. -/
theorem two_mul_welfare_ge {w : ι → ℝ} (hw : ∀ i, 0 < w i) {W : ℝ} (hfit : ∀ i, w i ≤ W)
    {b : ι → ℝ} (hb : 0 ≤ b) {y : ι → ℝ} (hy : y ∈ knapsackFeasible w W) :
    ∑ i, b i * y i ≤ 2 * ∑ i, b i * allocation w W b i := by
  classical
  rw [sum_mul_allocation_eq]
  have hgreedy_ge_pre : ∑ j ∈ prefixWinners w W b, b j ≤ ∑ j ∈ greedyWinners w W b, b j := by
    unfold greedyWinners
    split_ifs with h
    · exact le_rfl
    · exact le_of_not_ge h
  have hgreedy_ge_sing : ∑ j ∈ singleWinners w W b, b j ≤ ∑ j ∈ greedyWinners w W b, b j := by
    unfold greedyWinners
    split_ifs with h
    · exact h
    · exact le_rfl
  by_cases hne : (Finset.univ \ prefixWinners w W b).Nonempty
  · obtain ⟨k, _, hoverflow, _, hcut⟩ := welfare_le_prefix_add_cutoff hw hb hy hne
    have hρ0 : 0 ≤ b k / w k := div_nonneg (hb k) (hw k).le
    have hdiff_le : W - ∑ j ∈ prefixWinners w W b, w j ≤ w k := by linarith
    have hcut_k : (b k / w k) * (W - ∑ j ∈ prefixWinners w W b, w j) ≤ b k := by
      calc (b k / w k) * (W - ∑ j ∈ prefixWinners w W b, w j)
          ≤ (b k / w k) * w k := mul_le_mul_of_nonneg_left hdiff_le hρ0
        _ = b k := div_mul_cancel₀ (b k) (hw k).ne'
    have hbk_le : b k ≤ ∑ j ∈ singleWinners w W b, b j := le_sum_singleWinners (hfit k)
    linarith
  · have hle_pre := welfare_le_prefix_of_not_nonempty hb hy hne
    have hpre_nn : 0 ≤ ∑ j ∈ prefixWinners w W b, b j := Finset.sum_nonneg fun j _ => hb j
    linarith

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
    set WS : ℝ := ∑ j ∈ S, w j
    set PS : ℝ := ∑ j ∈ S, b j
    have hWS_gt : (1 - α) * W < WS := by linarith [hsmall k]
    have hWS_le : WS ≤ W := prefixWinners_sum_weight_le (fun i => (hw i).le) hW.le b
    have hWS_nn : 0 ≤ WS := Finset.sum_nonneg fun j _ => (hw j).le
    have hPS_ge : (b k / w k) * WS ≤ PS := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      exact (le_div_iff₀ (hw j)).1 (hrat_in j hj)
    have hW_sub_nn : 0 ≤ W - WS := by linarith
    have hmul : WS * ∑ i, b i * y i ≤ W * PS := by
      have h1 : WS * ∑ i, b i * y i ≤ WS * PS + ((b k / w k) * WS) * (W - WS) := by
        have := mul_le_mul_of_nonneg_left hcut hWS_nn
        linarith
      have h2 : ((b k / w k) * WS) * (W - WS) ≤ PS * (W - WS) :=
        mul_le_mul_of_nonneg_right hPS_ge hW_sub_nn
      linarith
    have hscale : (1 - α) * W * ∑ i, b i * y i ≤ WS * ∑ i, b i * y i :=
      mul_le_mul_of_nonneg_right hWS_gt.le hopt_nn
    have hfinal : W * ((1 - α) * ∑ i, b i * y i) ≤ W * PS := by linarith
    exact le_of_mul_le_mul_left hfinal hW
  · have hle_pre := welfare_le_prefix_of_not_nonempty hb hy hne
    nlinarith

end Order

end Cslib.GameTheory.SingleParameter.GreedyKnapsack
