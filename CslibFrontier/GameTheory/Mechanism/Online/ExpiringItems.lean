/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Online.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.GameTheory.Mechanism.PriorityOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Expiring-items online auctions: Greedy `Auction 2` and competitive lower bounds

In the *expiring-items* online environment ([Parkes2007], Example 16.3 & §16.3.2, locators not
verified against primary PDF), there are `T` discrete periods `Fin T` with `cap t : ℕ` identical
units available in period `t` that expire at the end of period `t` (the canonical single-unit case
has `cap = fun _ => 1`). Each agent `i : ι` wants at most one unit during `[aᵢ, dᵢ]` and derives
value `vᵢ ≥ 0`.

## Main definitions

* `IsExpiringAllocation`: window-feasible and per-period capacity-feasible allocation map.
* `optWelfare`: exact offline optimal social welfare (`welfare`, defined in
  `CslibFrontier.GameTheory.Mechanism.Online.Basic`) over all feasible expiring-items allocations.
* `greedyPolicy`, `greedyMechanism`: Lavi–Nisan / Parkes greedy expiring-items mechanism
  (`Auction 2`), which at each period `t` allocates the `cap t` expiring units to the highest-value
  currently active unallocated agents (breaking ties by smallest index) and charges online critical
  values.

## Main results

* `greedyPolicy_isExpiringFeasible`, `greedyPolicy_isCausal`, `greedyPolicy_isMonotone`:
  `Auction 2` is capacity-feasible, online-causal, and online-monotone for arbitrary period
  capacities `cap : Fin T → ℕ`.
* `greedyMechanism_isDSIC`, `greedyMechanism_isIR`, `greedyMechanism_isNPT`,
  `greedyMechanism_isLoserZero`, `optWelfare_le_two_mul_welfare_greedy`: `Auction 2` is strongly
  truthful (under no-early-arrival and no-late-departure misreports), IR, NPT, loser-zero, and
  `2`-competitive for social welfare ([Parkes2007], Theorem 16.17; [LaviNisan2000], locators not
  verified against primary PDF).
* `no_lt_two_competitive_truthful_expiring`: no deterministic causal, DSIC, IR, loser-zero
  expiring-items mechanism achieves competitive ratio `c < 2` for social welfare, even with `2`
  periods and `3` agents ([Parkes2007], Theorem 16.18, locator not verified against primary PDF).
* `no_competitive_arbitrary_departure_expiring`: when late-departure misreports are allowed
  (`IsDSICNoEarlyArrival`), no deterministic causal, truthful, IR, loser-zero expiring-items
  mechanism achieves *any* bounded competitive ratio ([Parkes2007], Theorem 16.19, locator not
  verified against primary PDF; the source also assumes no positive transfers, which the proof
  does not need).

## References

* [D. C. Parkes, *Online Mechanisms*][Parkes2007]
* [R. Lavi and N. Nisan, *Competitive Analysis of Incentive Compatible On-Line
  Auctions*][LaviNisan2000]
* [M. T. Hajiaghayi, R. Kleinberg, and D. C. Parkes, *Adaptive Limited-Supply Online
  Auctions*][HajiaghayiKleinbergParkes2004]
-/

open scoped BigOperators ENNReal

public section

namespace Cslib.GameTheory.OnlineMechanism

section ExpiringModel

variable {ι : Type*} [Fintype ι] {T : ℕ}

/-- A feasible expiring-items allocation for profile `θ` and period capacities `cap : Fin T → ℕ`:
every allocated agent receives a period in its active window, and at most `cap t` agents are
allocated in period `t`. -/
@[expose] def IsExpiringAllocation (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T))
    (f : ι → Option (Fin T)) : Prop :=
  (∀ i t, f i = some t → (θ i).InWindow t) ∧
  ∀ t, (Finset.univ.filter fun i => f i = some t).card ≤ cap t

/-- A policy is capacity-feasible for expiring items with per-period capacities `cap`. -/
@[expose] def Policy.IsExpiringFeasible (cap : Fin T → ℕ) (π : Policy ι (Fin T)) : Prop :=
  ∀ θ, IsExpiringAllocation cap θ (π.alloc θ)

open Classical in
/-- Offline optimal social welfare on profile `θ` with per-period capacities `cap`: the exact
maximum over the finite set of all feasible expiring-items allocations. -/
@[expose] noncomputable def optWelfare (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T)) : ℝ :=
  (Finset.univ.filter (IsExpiringAllocation cap θ)).sup'
    ⟨fun _ => none, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨(fun _ _ h => nomatch h), fun _ => by simp⟩⟩⟩
    (welfare θ)

theorem welfare_le_optWelfare {cap : Fin T → ℕ} {θ : ι → AgentType (Fin T)}
    {f : ι → Option (Fin T)} (hf : IsExpiringAllocation cap θ f) :
    welfare θ f ≤ optWelfare cap θ := by
  classical
  unfold optWelfare
  exact Finset.le_sup' (f := welfare θ) (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩)

theorem exists_optWelfare (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T)) :
    ∃ f : ι → Option (Fin T), IsExpiringAllocation cap θ f ∧ welfare θ f = optWelfare cap θ := by
  classical
  obtain ⟨f, hfmem, hmax⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ.filter (IsExpiringAllocation cap θ))
    ⟨fun _ => none, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨(fun _ _ h => nomatch h), fun _ => by simp⟩⟩⟩
    (welfare θ)
  exact ⟨f, (Finset.mem_filter.mp hfmem).2, hmax.symm⟩

end ExpiringModel

/-! ### Lavi–Nisan / Parkes Greedy Expiring-Items Mechanism (`Auction 2`) -/

section TopKHelpers

variable {ι : Type*} [LinearOrder ι] {T : ℕ}

private abbrev Beats (θ : ι → AgentType (Fin T)) (i j : ι) : Prop :=
  PriorityOrder.Beats (fun k => (θ k).value) i j

private noncomputable abbrev rankIn (θ : ι → AgentType (Fin T)) (A : Finset ι) (i : ι) : ℕ :=
  PriorityOrder.rankIn (fun k => (θ k).value) A i

open Classical in
/-- The top `k` candidates of `A` under `Beats θ`. -/
private noncomputable def topK (θ : ι → AgentType (Fin T)) (k : ℕ) (A : Finset ι) : Finset ι :=
  A.filter fun i => rankIn θ A i < k

private theorem topK_subset (θ : ι → AgentType (Fin T)) (k : ℕ) (A : Finset ι) :
    topK θ k A ⊆ A :=
  Finset.filter_subset _ _

private theorem card_topK (θ : ι → AgentType (Fin T)) (k : ℕ) (A : Finset ι) :
    (topK θ k A).card = min k A.card :=
  PriorityOrder.card_filter_rankIn_lt (fun j => (θ j).value) A k

private theorem card_topK_le (θ : ι → AgentType (Fin T)) (k : ℕ) (A : Finset ι) :
    (topK θ k A).card ≤ k := by
  rw [card_topK]
  exact min_le_left _ _

private theorem beats_of_mem_topK_of_not_mem {θ : ι → AgentType (Fin T)} {k : ℕ} {A : Finset ι}
    {g i : ι} (hg : g ∈ topK θ k A) (hi : i ∈ A) (hni : i ∉ topK θ k A) :
    Beats θ g i := by
  have hrg : rankIn θ A g < k := (Finset.mem_filter.mp hg).2
  have hri : k ≤ rankIn θ A i := not_lt.1 fun h => hni (Finset.mem_filter.mpr ⟨hi, h⟩)
  exact (PriorityOrder.beats_trichotomous fun h : g = i => hni (h ▸ hg)).resolve_right fun h =>
    not_lt_of_ge (hri.trans_lt (PriorityOrder.rankIn_lt_of_beats hi h)).le hrg

/-- Auxiliary lemma for `topK` invariance when an agent `i` is not among the top `k` winners. -/
private theorem topK_eq_erase_of_not_mem {θ : ι → AgentType (Fin T)} {k : ℕ} {A : Finset ι}
    {i : ι} (hni : i ∉ topK θ k A) :
    topK θ k A = topK θ k (A.erase i) := by
  classical
  by_cases hiA : i ∈ A
  swap
  · rw [Finset.erase_eq_of_notMem hiA]
  have hri : k ≤ rankIn θ A i := not_lt.1 fun h => hni (Finset.mem_filter.2 ⟨hiA, h⟩)
  ext j
  by_cases hji : j = i
  · subst hji
    simp only [topK, Finset.mem_filter, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
      iff_false, not_and, not_lt]
    exact fun _ => hri
  -- Erasing `i` lowers the rank of `j` by one exactly when `i` beats `j`.
  have hrank : rankIn θ (A.erase i) j + (if Beats θ i j then 1 else 0) = rankIn θ A j := by
    unfold rankIn PriorityOrder.rankIn
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hiA, h⟩)
    · rw [add_zero]
      exact congrArg Finset.card (Finset.erase_eq_of_notMem fun hm => h (Finset.mem_filter.1 hm).2)
  simp only [topK, Finset.mem_filter, Finset.mem_erase, ne_eq, hji, not_false_eq_true, true_and]
  refine and_congr_right fun _ => ?_
  split_ifs at hrank with h
  · have : rankIn θ A i < rankIn θ A j := PriorityOrder.rankIn_lt_of_beats hiA h
    omega
  · omega

/-- `topK` only depends on the reported values of the candidates. -/
private theorem topK_congr {θ θ' : ι → AgentType (Fin T)} {k : ℕ} {A : Finset ι}
    (h : ∀ j ∈ A, θ j = θ' j) : topK θ k A = topK θ' k A := by
  classical
  have hr : ∀ j ∈ A, rankIn θ A j = rankIn θ' A j := fun j hj =>
    congrArg Finset.card (Finset.filter_congr fun x hx => by
      simp only [PriorityOrder.Beats, h x hx, h j hj])
  exact Finset.filter_congr fun j hj => by rw [hr j hj]

end TopKHelpers

section GreedyAuction

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ}

open Classical in
/-- State after running greedy expiring-items allocation through steps `0, …, s - 1`:
returns the set of agents already allocated before step `s`. -/
private noncomputable def greedyAllocatedBefore (cap : Fin T → ℕ)
    (θ : ι → AgentType (Fin T)) : ℕ → Finset ι
  | 0 => ∅
  | s + 1 =>
    if hs : s < T then
      let prev := greedyAllocatedBefore cap θ s
      let active := Finset.univ.filter fun i => i ∉ prev ∧ (θ i).InWindow ⟨s, hs⟩
      prev ∪ topK θ (cap ⟨s, hs⟩) active
    else
      greedyAllocatedBefore cap θ s

open Classical in
/-- The winners chosen by greedy `Auction 2` at period `t : Fin T`. -/
private noncomputable def greedyWinnersAt (cap : Fin T → ℕ)
    (θ : ι → AgentType (Fin T)) (t : Fin T) : Finset ι :=
  let prev := greedyAllocatedBefore cap θ t.val
  let active := Finset.univ.filter fun i => i ∉ prev ∧ (θ i).InWindow t
  topK θ (cap t) active

private theorem greedyAllocatedBefore_succ_eq (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T))
    (t : Fin T) :
    greedyAllocatedBefore cap θ (t.val + 1) =
      greedyAllocatedBefore cap θ t.val ∪ greedyWinnersAt cap θ t := by
  simp only [greedyAllocatedBefore, t.isLt, ↓reduceDIte, greedyWinnersAt]

private theorem greedyAllocatedBefore_mono (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T))
    {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    greedyAllocatedBefore cap θ s₁ ⊆ greedyAllocatedBefore cap θ s₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    simp only [greedyAllocatedBefore]
    split_ifs
    exacts [ih.trans Finset.subset_union_left, ih]

private theorem greedyWinnersAt_disjoint_before (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T))
    (t : Fin T) {i : ι} (hi : i ∈ greedyWinnersAt cap θ t) :
    i ∉ greedyAllocatedBefore cap θ t.val := by
  classical
  exact (Finset.mem_filter.mp (topK_subset _ _ _ hi)).2.1

private theorem greedyWinnersAt_inWindow (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T))
    (t : Fin T) {i : ι} (hi : i ∈ greedyWinnersAt cap θ t) :
    (θ i).InWindow t := by
  classical
  exact (Finset.mem_filter.mp (topK_subset _ _ _ hi)).2.2

private theorem greedyWinnersAt_unique (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T))
    {t₁ t₂ : Fin T} {i : ι} (h₁ : i ∈ greedyWinnersAt cap θ t₁)
    (h₂ : i ∈ greedyWinnersAt cap θ t₂) : t₁ = t₂ := by
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this h₂ h₁ (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne (Ne.symm hne))
  refine greedyWinnersAt_disjoint_before cap θ t₂ h₂ (greedyAllocatedBefore_mono cap θ hlt ?_)
  rw [greedyAllocatedBefore_succ_eq]
  exact Finset.mem_union_right _ h₁

private theorem mem_greedyAllocatedBefore_iff (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T))
    (s : ℕ) (i : ι) :
    i ∈ greedyAllocatedBefore cap θ s ↔
      ∃ t : Fin T, t.val < s ∧ i ∈ greedyWinnersAt cap θ t := by
  induction s with
  | zero => simp [greedyAllocatedBefore]
  | succ k ih =>
    simp only [greedyAllocatedBefore]
    split_ifs with hk
    · rw [Finset.mem_union, ih]
      refine ⟨?_, fun ⟨t, hlt, ht⟩ => ?_⟩
      · rintro (⟨t, hlt, ht⟩ | hnow)
        exacts [⟨t, by omega, ht⟩, ⟨⟨k, hk⟩, Nat.lt_succ_self k, hnow⟩]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        exacts [Or.inl ⟨t, hlt', ht⟩, Or.inr ht]
    · rw [ih]
      exact exists_congr fun t => and_congr_left fun _ => by omega

open Classical in
/-- The Lavi–Nisan / Parkes greedy expiring-items online allocation policy (`Auction 2`):
at each period `t`, allocates up to `cap t` expiring units to the highest-value active unallocated
agents, breaking ties by smallest index
([Parkes2007], §16.3.2, Theorem 16.17; [LaviNisan2000], locators not verified against primary PDF).
-/
noncomputable def greedyPolicy (cap : Fin T → ℕ) : Policy ι (Fin T) where
  alloc θ i :=
    if h : ∃ t : Fin T, i ∈ greedyWinnersAt cap θ t then some (Classical.choose h) else none
  alloc_in_window θ i t ht := by
    by_cases h : ∃ s : Fin T, i ∈ greedyWinnersAt cap θ s
    · simp only [h, ↓reduceDIte, Option.some.injEq] at ht
      rw [← ht]
      exact greedyWinnersAt_inWindow cap θ (Classical.choose h) (Classical.choose_spec h)
    · simp only [h, ↓reduceDIte, reduceCtorEq] at ht

private theorem greedyPolicy_alloc_eq_some_iff (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T))
    (i : ι) (t : Fin T) :
    (greedyPolicy cap).alloc θ i = some t ↔ i ∈ greedyWinnersAt cap θ t := by
  classical
  simp only [greedyPolicy]
  split_ifs with hex
  · exact ⟨fun h => Option.some.inj h ▸ Classical.choose_spec hex,
      fun ht => congrArg some (greedyWinnersAt_unique cap θ (Classical.choose_spec hex) ht)⟩
  · exact ⟨nofun, fun ht => absurd ⟨t, ht⟩ hex⟩

open Classical in
/-- Period-by-period specification of `greedyPolicy`: agent `i` is allocated at period `t` if and
only if `i` was not allocated at any earlier period `s < t`, period `t` lies in `i`'s active window,
and strictly fewer than `cap t` other active unallocated agents have strictly higher priority
(higher value, or equal value and smaller index). -/
theorem greedyPolicy_alloc_eq_some_iff_priority (cap : Fin T → ℕ)
    (θ : ι → AgentType (Fin T)) (i : ι) (t : Fin T) :
    (greedyPolicy cap).alloc θ i = some t ↔
      (∀ s : Fin T, s < t → (greedyPolicy cap).alloc θ i ≠ some s) ∧
      (θ i).InWindow t ∧
      (Finset.univ.filter fun j : ι =>
        (∀ s : Fin T, s < t → (greedyPolicy cap).alloc θ j ≠ some s) ∧
        (θ j).InWindow t ∧
        ((θ i).value < (θ j).value ∨ ((θ i).value = (θ j).value ∧ j < i))).card < cap t := by
  classical
  rw [greedyPolicy_alloc_eq_some_iff]
  have hprev : ∀ j : ι,
      j ∉ greedyAllocatedBefore cap θ t.val ↔
        ∀ s : Fin T, s < t → (greedyPolicy cap).alloc θ j ≠ some s := fun j => by
    simp only [mem_greedyAllocatedBefore_iff, not_exists, not_and, Fin.lt_def, ne_eq,
      greedyPolicy_alloc_eq_some_iff]
  unfold greedyWinnersAt topK rankIn PriorityOrder.rankIn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.filter_filter, hprev,
    PriorityOrder.Beats, and_assoc]

/-- Greedy `Auction 2` is capacity-feasible for expiring items. -/
theorem greedyPolicy_isExpiringFeasible (cap : Fin T → ℕ) :
    (greedyPolicy (ι := ι) cap).IsExpiringFeasible cap := by
  refine fun θ => ⟨(greedyPolicy cap).alloc_in_window θ, fun t => ?_⟩
  have h : (Finset.univ.filter fun i => (greedyPolicy cap).alloc θ i = some t) =
      greedyWinnersAt cap θ t := Finset.ext fun _ => by simp [greedyPolicy_alloc_eq_some_iff]
  exact h ▸ card_topK_le _ _ _

private theorem greedyWinnersAt_eq_of_agree {ι : Type*} [Fintype ι] [LinearOrder ι] {T : ℕ}
    (cap : Fin T → ℕ) {θ θ' : ι → AgentType (Fin T)} (t : Fin T)
    (hprev : greedyAllocatedBefore cap θ t.val = greedyAllocatedBefore cap θ' t.val)
    (hagree : ∀ j, (θ j).arrival ≤ t ∨ (θ' j).arrival ≤ t → θ j = θ' j) :
    greedyWinnersAt cap θ t = greedyWinnersAt cap θ' t := by
  classical
  have hactive :
      (Finset.univ.filter fun j => j ∉ greedyAllocatedBefore cap θ t.val ∧ (θ j).InWindow t) =
        (Finset.univ.filter fun j =>
          j ∉ greedyAllocatedBefore cap θ' t.val ∧ (θ' j).InWindow t) := by
    refine Finset.filter_congr fun j _ => ?_
    rw [hprev]
    exact and_congr_right fun _ =>
      ⟨fun hw => hagree j (.inl hw.1) ▸ hw, fun hw => (hagree j (.inr hw.1)).symm ▸ hw⟩
  unfold greedyWinnersAt
  dsimp only
  rw [hactive]
  exact topK_congr fun j hj => hagree j (.inr (Finset.mem_filter.mp hj).2.2.1)

/-- Greedy `Auction 2` is online-causal: allocations at period `t` depend only on agents whose
reported arrival is at most `t`. -/
theorem greedyPolicy_isCausal (cap : Fin T → ℕ) : (greedyPolicy (ι := ι) cap).IsCausal := by
  classical
  suffices hstep :
      ∀ (s : ℕ) (θ θ' : ι → AgentType (Fin T)),
        (∀ j, (θ j).arrival.val < s ∨ (θ' j).arrival.val < s → θ j = θ' j) →
        greedyAllocatedBefore cap θ s = greedyAllocatedBefore cap θ' s by
    intro t θ θ' hagree i
    rw [greedyPolicy_alloc_eq_some_iff, greedyPolicy_alloc_eq_some_iff,
      greedyWinnersAt_eq_of_agree cap t
        (hstep t.val θ θ' fun j hj => hagree j (hj.imp le_of_lt le_of_lt)) hagree]
  intro s
  induction s with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro θ θ' hagree
    have hprev := ih θ θ' fun j hj => hagree j (hj.imp Nat.lt_succ_of_lt Nat.lt_succ_of_lt)
    by_cases hk : k < T
    · rw [greedyAllocatedBefore_succ_eq cap θ ⟨k, hk⟩,
        greedyAllocatedBefore_succ_eq cap θ' ⟨k, hk⟩, hprev,
        greedyWinnersAt_eq_of_agree cap ⟨k, hk⟩ hprev
          fun j hj => hagree j (hj.imp Nat.lt_succ_of_le Nat.lt_succ_of_le)]
    · simp only [greedyAllocatedBefore, hk, ↓reduceDIte, hprev]

/-- Greedy `Auction 2` is online-monotone for arbitrary period capacities `cap : Fin T → ℕ`
([Parkes2007], §16.3.2, Theorem 16.17, monotonicity step, locator not verified against primary PDF).
-/
theorem greedyPolicy_isMonotone (cap : Fin T → ℕ) : (greedyPolicy (ι := ι) cap).IsMonotone := by
  classical
  intro i θ θ₁ θ₂ ha hd hv hwin₁
  obtain ⟨tstar, htstar⟩ := Option.isSome_iff_exists.mp hwin₁
  rw [greedyPolicy_alloc_eq_some_iff] at htstar
  set θ'₁ := Function.update θ i θ₁
  set θ'₂ := Function.update θ i θ₂
  by_contra hnotwin₂
  have hno₂ : ∀ t : Fin T, i ∉ greedyWinnersAt cap θ'₂ t := fun t ht =>
    hnotwin₂ (Option.isSome_iff_exists.mpr ⟨t, (greedyPolicy_alloc_eq_some_iff cap θ'₂ i t).mpr ht⟩)
  have hprev_eq :
      ∀ s : ℕ, s ≤ tstar.val →
        greedyAllocatedBefore cap θ'₁ s = greedyAllocatedBefore cap θ'₂ s := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ k ih =>
      intro hks
      have hlt : k < tstar.val := Nat.lt_of_succ_le hks
      have hkT : k < T := lt_trans hlt tstar.isLt
      have hprev := ih (le_of_lt hlt)
      set tk : Fin T := ⟨k, hkT⟩
      have hni₁ : i ∉ greedyWinnersAt cap θ'₁ tk := fun hmem =>
        ne_of_lt hlt (congrArg Fin.val (greedyWinnersAt_unique cap θ'₁ hmem htstar))
      have herase :
          (Finset.univ.filter fun j =>
            j ∉ greedyAllocatedBefore cap θ'₁ k ∧ (θ'₁ j).InWindow tk).erase i =
          (Finset.univ.filter fun j =>
            j ∉ greedyAllocatedBefore cap θ'₂ k ∧ (θ'₂ j).InWindow tk).erase i := by
        rw [← Finset.filter_erase, ← Finset.filter_erase]
        exact Finset.filter_congr fun j hj => by
          simp only [hprev, θ'₁, θ'₂, Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hwin_eq : greedyWinnersAt cap θ'₁ tk = greedyWinnersAt cap θ'₂ tk := by
        unfold greedyWinnersAt
        rw [topK_eq_erase_of_not_mem hni₁, topK_eq_erase_of_not_mem (hno₂ tk), herase]
        exact topK_congr fun j hj => by
          simp only [θ'₁, θ'₂, Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [greedyAllocatedBefore_succ_eq cap θ'₁ tk, greedyAllocatedBefore_succ_eq cap θ'₂ tk,
        hprev, hwin_eq]
  have hprev_star := hprev_eq tstar.val le_rfl
  have hi_not_prev₂ : i ∉ greedyAllocatedBefore cap θ'₂ tstar.val :=
    hprev_star ▸ greedyWinnersAt_disjoint_before cap θ'₁ tstar htstar
  have hi_in_win₁ : θ₁.InWindow tstar := by
    simpa only [θ'₁, Function.update_self] using greedyWinnersAt_inWindow cap θ'₁ tstar htstar
  have hi_in_win₂ : (θ'₂ i).InWindow tstar := by
    simpa only [θ'₂, Function.update_self] using ⟨ha.trans hi_in_win₁.1, hi_in_win₁.2.trans hd⟩
  have hrank₂_le :
      rankIn θ'₂
        (Finset.univ.filter fun j =>
          j ∉ greedyAllocatedBefore cap θ'₂ tstar.val ∧ (θ'₂ j).InWindow tstar) i ≤
      rankIn θ'₁
        (Finset.univ.filter fun j =>
          j ∉ greedyAllocatedBefore cap θ'₁ tstar.val ∧ (θ'₁ j).InWindow tstar) i := by
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    rcases hj with ⟨hjA, hbj⟩
    have hne : j ≠ i := fun h => PriorityOrder.beats_irrefl _ i (h ▸ hbj)
    rw [Finset.mem_filter] at hjA ⊢
    refine ⟨⟨Finset.mem_univ j, hprev_star.symm ▸ hjA.2.1, ?_⟩, ?_⟩
    · simpa only [θ'₁, θ'₂, Function.update_of_ne hne] using hjA.2.2
    · have hle := PriorityOrder.le_of_beats hbj
      simp only [PriorityOrder.Beats, θ'₁, θ'₂, Function.update_self,
        Function.update_of_ne hne] at hle ⊢
      exact Or.inl (hv.trans_le hle)
  exact hno₂ tstar (Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_not_prev₂, hi_in_win₂⟩,
      hrank₂_le.trans_lt (Finset.mem_filter.mp htstar).2⟩)

/-- The Lavi–Nisan / Parkes greedy expiring-items mechanism (`Auction 2`): `greedyPolicy` paired
with its online critical-value payments
([Parkes2007], Theorem 16.17; [LaviNisan2000], locators not verified against primary PDF). -/
@[expose] noncomputable def greedyMechanism (cap : Fin T → ℕ) : Mechanism ι (Fin T) :=
  (greedyPolicy cap).criticalMechanism

/-- `Auction 2` is strongly truthful (DSIC) under no-early-arrival and no-late-departure
misreports ([Parkes2007], Theorem 16.17, truthfulness part, locator not verified against primary
PDF). -/
theorem greedyMechanism_isDSIC (cap : Fin T → ℕ) : (greedyMechanism (ι := ι) cap).IsDSIC :=
  Policy.criticalMechanism_isDSIC (greedyPolicy_isMonotone (ι := ι) cap)

/-- `Auction 2` is ex-post individually rational. -/
theorem greedyMechanism_isIR (cap : Fin T → ℕ) : (greedyMechanism (ι := ι) cap).IsIR :=
  Policy.criticalMechanism_isIR (greedyPolicy (ι := ι) cap)

/-- `Auction 2` has no positive transfers. -/
theorem greedyMechanism_isNPT (cap : Fin T → ℕ) : (greedyMechanism (ι := ι) cap).IsNPT :=
  Policy.criticalMechanism_isNPT (greedyPolicy (ι := ι) cap)

/-- `Auction 2` charges unallocated agents `0`. -/
theorem greedyMechanism_isLoserZero (cap : Fin T → ℕ) :
    (greedyMechanism (ι := ι) cap).IsLoserZero :=
  Policy.criticalMechanism_isLoserZero (greedyPolicy (ι := ι) cap)

/-- `Auction 2` is `2`-competitive for social welfare with arbitrary per-period capacities
`cap : Fin T → ℕ`: `optWelfare cap θ ≤ 2 * welfare θ ((greedyPolicy cap).alloc θ)`
([Parkes2007], Theorem 16.17; [LaviNisan2000], locators not verified against primary PDF). -/
theorem optWelfare_le_two_mul_welfare_greedy (cap : Fin T → ℕ) (θ : ι → AgentType (Fin T)) :
    optWelfare cap θ ≤ 2 * welfare θ ((greedyPolicy cap).alloc θ) := by
  classical
  obtain ⟨f, hf, hfopt⟩ := exists_optWelfare cap θ
  rw [← hfopt, welfare_eq_sum_filter hf.1,
    welfare_eq_sum_filter ((greedyPolicy (ι := ι) cap).alloc_in_window θ)]
  set G := Finset.univ.filter fun i => ((greedyPolicy cap).alloc θ i).isSome
  set F := Finset.univ.filter fun i => (f i).isSome
  have hG : ∀ {i t}, i ∈ greedyWinnersAt cap θ t → i ∈ G := fun h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Option.isSome_iff_exists.mpr ⟨_, (greedyPolicy_alloc_eq_some_iff cap θ _ _).mpr h⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not F (fun i => i ∈ G)]
  have hpart1 : ∑ i ∈ F.filter (fun i => i ∈ G), (θ i).value ≤ ∑ i ∈ G, (θ i).value :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.mp hi).2)
      fun i _ _ => (θ i).value_nonneg
  set U := F.filter fun i => i ∉ G
  -- Split `U` by the period at which the optimum serves each agent, and `G` by the greedy period.
  have hU_eq :
      ∑ i ∈ U, (θ i).value =
        ∑ t : Fin T, ∑ i ∈ U.filter (fun i => f i = some t), (θ i).value := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨t, ht⟩ :=
      Option.isSome_iff_exists.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    simp only [ht, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hG_eq :
      ∑ i ∈ G, (θ i).value =
        ∑ t : Fin T, ∑ i ∈ greedyWinnersAt cap θ t, (θ i).value := by
    have hunion : Finset.univ.biUnion (greedyWinnersAt cap θ) = G := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, G, Finset.mem_filter,
        Option.isSome_iff_exists, greedyPolicy_alloc_eq_some_iff]
    rw [← hunion, Finset.sum_biUnion fun t₁ _ t₂ _ hne =>
      Finset.disjoint_left.2 fun _ h₁ h₂ => hne (greedyWinnersAt_unique cap θ h₁ h₂)]
  have hpart2 : ∑ i ∈ U, (θ i).value ≤ ∑ i ∈ G, (θ i).value := by
    rw [hU_eq, hG_eq]
    refine Finset.sum_le_sum fun t _ => ?_
    set Ut := U.filter fun i => f i = some t
    set active :=
      Finset.univ.filter fun i => i ∉ greedyAllocatedBefore cap θ t.val ∧ (θ i).InWindow t
    -- An agent served at `t` by the optimum but never by greedy was active at `t` and lost.
    have hUt : ∀ i ∈ Ut, i ∈ active ∧ i ∉ greedyWinnersAt cap θ t := by
      intro i hi
      simp only [Ut, U, F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hprev => ?_, hf.1 i t hi.2⟩,
        fun h => hi.1.2 (hG h)⟩
      obtain ⟨s, _, hs⟩ := (mem_greedyAllocatedBefore_iff cap θ t.val i).mp hprev
      exact hi.1.2 (hG hs)
    rcases Ut.eq_empty_or_nonempty with hempty | ⟨i₀, hi₀⟩
    · rw [hempty, Finset.sum_empty]
      exact Finset.sum_nonneg fun g _ => (θ g).value_nonneg
    -- Some active agent lost at `t`, so greedy filled all `cap t` units.
    have hGt_card : (greedyWinnersAt cap θ t).card = cap t := by
      have hrank : cap t ≤ rankIn θ active i₀ := not_lt.1 fun h =>
        (hUt i₀ hi₀).2 (Finset.mem_filter.mpr ⟨(hUt i₀ hi₀).1, h⟩)
      exact (card_topK θ (cap t) active).trans
        (min_eq_left (hrank.trans (PriorityOrder.rankIn_lt_card _ (hUt i₀ hi₀).1).le))
    have hUt_card : Ut.card ≤ (greedyWinnersAt cap θ t).card :=
      hGt_card ▸ (Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩).trans (hf.2 t)
    obtain ⟨i_max, hi_max_mem, hi_max⟩ :=
      Finset.exists_max_image Ut (fun i => (θ i).value) ⟨i₀, hi₀⟩
    calc ∑ i ∈ Ut, (θ i).value ≤ Ut.card • (θ i_max).value :=
          Finset.sum_le_card_nsmul Ut _ _ hi_max
      _ ≤ (greedyWinnersAt cap θ t).card • (θ i_max).value :=
          nsmul_le_nsmul_left (θ i_max).value_nonneg hUt_card
      _ ≤ ∑ g ∈ greedyWinnersAt cap θ t, (θ g).value :=
          Finset.card_nsmul_le_sum _ _ _ fun g hg =>
            PriorityOrder.le_of_beats (s := fun k => (θ k).value)
              (beats_of_mem_topK_of_not_mem hg (hUt i_max hi_max_mem).1 (hUt i_max hi_max_mem).2)
  linarith

end GreedyAuction

/-! ### Competitive Lower Bounds (Theorems 16.18 and 16.19) -/

section LowerBounds

/-- Helper: constructing an `AgentType (Fin T)` with `a = d = t` and nonnegative value `v`. -/
private abbrev pointType {T : ℕ} (t : Fin T) (v : ℝ) (hv : 0 ≤ v) : AgentType (Fin T) :=
  ⟨t, t, v, le_rfl, hv⟩

/-- Helper: constructing an `AgentType (Fin T)` on `[a, d]` with `a ≤ d` and `0 ≤ v`. -/
private abbrev intervalType {T : ℕ} (a d : Fin T) (had : a ≤ d) (v : ℝ) (hv : 0 ≤ v) :
    AgentType (Fin T) :=
  ⟨a, d, v, had, hv⟩

/-- In a unit-capacity expiring-items allocation, at most one agent can win period `t`. -/
private theorem eq_of_alloc_eq_some_unit {ι : Type*} [Fintype ι] {T : ℕ}
    {θ : ι → AgentType (Fin T)} {f : ι → Option (Fin T)}
    (hf : IsExpiringAllocation (fun _ => 1) θ f) {i j : ι} {t : Fin T}
    (hi : f i = some t) (hj : f j = some t) : i = j :=
  Finset.card_le_one.1 (hf.2 t) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) j
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)

/-- A window-feasible allocation that serves at most one agent per period is unit-capacity
feasible. -/
private theorem isExpiringAllocation_unit {ι : Type*} [Fintype ι] {T : ℕ}
    {θ : ι → AgentType (Fin T)} {f : ι → Option (Fin T)}
    (hwin : ∀ i t, f i = some t → (θ i).InWindow t)
    (hinj : ∀ i j t, f i = some t → f j = some t → i = j) :
    IsExpiringAllocation (fun _ => 1) θ f :=
  ⟨hwin, fun t => Finset.card_le_one.2 fun i hi j hj =>
    hinj i j t (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2⟩

/-- An agent whose window is the single period `t` is either unallocated or allocated at `t`. -/
private theorem alloc_eq_none_or_eq_some_of_point {ι : Type*} {T : ℕ} (π : Policy ι (Fin T))
    {θ : ι → AgentType (Fin T)} {i : ι} {t : Fin T} (ha : t ≤ (θ i).arrival)
    (hd : (θ i).departure ≤ t) : π.alloc θ i = none ∨ π.alloc θ i = some t := by
  cases h : π.alloc θ i with
  | none => exact .inl rfl
  | some s =>
    have hs := π.alloc_in_window θ i s h
    exact .inr (congrArg some (le_antisymm (hs.2.trans hd) (ha.trans hs.1)))

/-- Under unit capacities, an agent whose window is the single period `t` loses whenever another
agent wins `t`. -/
private theorem alloc_eq_none_of_point_of_eq_some {ι : Type*} [Fintype ι] {T : ℕ}
    {π : Policy ι (Fin T)} (hfeas : π.IsExpiringFeasible (fun _ => 1))
    {θ : ι → AgentType (Fin T)} {i w : ι} {t : Fin T} (ha : t ≤ (θ i).arrival)
    (hd : (θ i).departure ≤ t) (hw : π.alloc θ w = some t) (hne : i ≠ w) :
    π.alloc θ i = none :=
  (alloc_eq_none_or_eq_some_of_point π ha hd).resolve_right fun h =>
    hne (eq_of_alloc_eq_some_unit (hfeas θ) h hw)

/-- If every agent outside `S` is unallocated or has value `0`, welfare is at most the total
value of `S`. -/
private theorem welfare_le_sum_value {ι : Type*} [Fintype ι] {T : ℕ}
    {θ : ι → AgentType (Fin T)} {f : ι → Option (Fin T)} (S : Finset ι)
    (h : ∀ j ∉ S, f j = none ∨ (θ j).value = 0) : welfare θ f ≤ ∑ j ∈ S, (θ j).value := by
  classical
  unfold welfare
  rw [← Finset.sum_add_sum_compl S]
  have hS : ∑ j ∈ S, (θ j).realizedValue (f j) ≤ ∑ j ∈ S, (θ j).value :=
    Finset.sum_le_sum fun j _ => (θ j).realizedValue_le_value _
  have hSc : ∑ j ∈ Sᶜ, (θ j).realizedValue (f j) ≤ 0 := Finset.sum_nonpos fun j hj => by
    rcases h j (Finset.mem_compl.1 hj) with h | h
    · rw [h, AgentType.realizedValue_none]
    · exact h ▸ (θ j).realizedValue_le_value _
  linarith

/-- Serving every agent `i ∈ S` at its own period `p i`, distinct across `S`, is unit-capacity
feasible, so the total value of `S` bounds `optWelfare` from below. -/
private theorem sum_value_le_optWelfare {ι : Type*} [Fintype ι] {T : ℕ}
    (θ : ι → AgentType (Fin T)) (S : Finset ι) (p : ι → Fin T)
    (hwin : ∀ i ∈ S, (θ i).InWindow (p i)) (hinj : Set.InjOn p S) :
    ∑ i ∈ S, (θ i).value ≤ optWelfare (fun _ => 1) θ := by
  classical
  let f : ι → Option (Fin T) := fun i => if i ∈ S then some (p i) else none
  have hf : IsExpiringAllocation (fun _ => 1) θ f := by
    refine isExpiringAllocation_unit (fun i t h => ?_) fun i j t hi hj => ?_
    · simp only [f, Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact h.2 ▸ hwin i h.1
    · simp only [f, Option.ite_none_right_eq_some, Option.some.injEq] at hi hj
      exact hinj hi.1 hj.1 (hi.2.trans hj.2.symm)
  calc ∑ i ∈ S, (θ i).value = ∑ i ∈ S, (θ i).realizedValue (f i) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [f, hi, ↓reduceIte, AgentType.realizedValue_some_of_inWindow (hwin i hi)]
    _ ≤ welfare θ f := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => (θ i).realizedValue_nonneg _
    _ ≤ optWelfare (fun _ => 1) θ := welfare_le_optWelfare hf

/-- Any single agent's value bounds `optWelfare` from below. -/
private theorem value_le_optWelfare_of_single {ι : Type*} [Fintype ι] {T : ℕ}
    (θ : ι → AgentType (Fin T)) (i : ι) :
    (θ i).value ≤ optWelfare (fun _ => 1) θ := by
  simpa using sum_value_le_optWelfare θ {i} (fun _ => (θ i).arrival)
    (by simpa using ⟨le_rfl, (θ i).arrival_le_departure⟩) (by simp)

/-- Under unit capacities, if `optWelfare θ ≤ c * welfare θ (π.alloc θ)` on every profile, then
an agent `j` is allocated whenever its value exceeds `c` times the total value of a set `S` of
agents and every agent outside `S` other than `j` has value `0`. -/
private theorem alloc_ne_none_of_competitive {ι : Type*} [Fintype ι] {T : ℕ}
    {π : Policy ι (Fin T)} {c : ℝ} (hc : 0 ≤ c)
    (hcomp : ∀ θ, optWelfare (fun _ => 1) θ ≤ c * welfare θ (π.alloc θ))
    (θ : ι → AgentType (Fin T)) (j : ι) (S : Finset ι) (hS : ∀ x ∉ S, x ≠ j → (θ x).value = 0)
    (hlt : c * ∑ x ∈ S, (θ x).value < (θ j).value) : π.alloc θ j ≠ none := fun hj => by
  have hw := welfare_le_sum_value S fun x hx =>
    (eq_or_ne x j).elim (fun h => .inl (h ▸ hj)) fun h => .inr (hS x hx h)
  linarith [hcomp θ, value_le_optWelfare_of_single θ j, mul_le_mul_of_nonneg_left hw hc]

/-- Helper: two-agent allocation on distinct periods `t₀ ≠ t₁` gives a lower bound on
`optWelfare`. -/
private theorem add_le_optWelfare_of_pair {ι : Type*} [Fintype ι] {T : ℕ}
    (θ : ι → AgentType (Fin T)) {i j : ι} {t₀ t₁ : Fin T}
    (hij : i ≠ j) (ht : t₀ ≠ t₁) (hi : (θ i).InWindow t₀) (hj : (θ j).InWindow t₁) :
    (θ i).value + (θ j).value ≤ optWelfare (fun _ => 1) θ := by
  classical
  simpa [Finset.sum_pair hij] using sum_value_le_optWelfare θ {i, j}
    (fun x => if x = i then t₀ else t₁) (by simp [hij.symm, hi, hj])
    (by simp [hij.symm, ht])

/-- Lower bound for deterministic truthful expiring-items auctions: no deterministic, causal,
DSIC, IR, loser-zero unit-capacity expiring-items mechanism achieves competitive ratio `c < 2` for
social welfare, even with `2` periods and `3` agents
([Parkes2007], Theorem 16.18, locator not verified against primary PDF). -/
theorem no_lt_two_competitive_truthful_expiring
    (M : Mechanism (Fin 3) (Fin 2))
    (hfeas : M.policy.IsExpiringFeasible (fun _ => 1))
    (hcausal : M.policy.IsCausal)
    (hdsic : M.IsDSIC) (hir : M.IsIR) (hlz : M.IsLoserZero)
    {c : ℝ} (hc : c < 2) :
    ∃ θ : Fin 3 → AgentType (Fin 2),
      c * welfare θ (M.policy.alloc θ) < optWelfare (fun _ => 1) θ := by
  by_contra! hcomp_not
  set c' : ℝ := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc'2 : c' < 2 := max_lt hc two_pos
  have hcomp : ∀ θ, optWelfare (fun _ => 1) θ ≤ c' * welfare θ (M.policy.alloc θ) := fun θ =>
    (hcomp_not θ).trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (welfare_nonneg _ _))
  have hmono : M.policy.IsMonotone := hdsic.isMonotone hir hlz
  set δ : ℝ := (2 - c') / 4
  have hδpos : 0 < δ := by dsimp only [δ]; linarith
  have hδc1 : c' * (1 + 2 * δ) < 2 + 2 * δ := by dsimp only [δ]; nlinarith
  have hδc2 : c' * (1 + δ) < 2 + 2 * δ := by dsimp only [δ]; nlinarith
  set B : ℝ := 2 * (2 + 2 * δ)
  have hBpos : 0 < B := by positivity
  have h01 : (0 : Fin 2) ≤ (1 : Fin 2) := by decide
  set t0_1 : AgentType (Fin 2) := pointType 0 1 (by norm_num)
  set t0_1d : AgentType (Fin 2) := pointType 0 (1 + δ) (by linarith)
  set t1_0 : AgentType (Fin 2) := pointType 1 0 le_rfl
  set t1_B : AgentType (Fin 2) := pointType 1 B hBpos.le
  set θA : Fin 3 → AgentType (Fin 2) := ![t0_1, t0_1d, t1_0]
  -- Shared argument when agent `w ∈ {0, 1}` wins period `0` in `θA` and `o` is the other one.
  have hwin0_case :
      ∀ (w o : Fin 3), w ≠ o → w ≠ 2 → o ≠ 2 →
        ∀ (v_ext : ℝ) (hv_ext : 0 ≤ v_ext),
          (θA w).value < v_ext →
          v_ext + (θA o).value = 2 + 2 * δ →
          c' * v_ext < 2 + 2 * δ →
          M.policy.alloc θA w = some 0 → False := by
    intro w o hwo hw2 ho2 v_ext hv_ext hgt hsum_val hc_lt hwA
    have hcover : ∀ j : Fin 3, j ≠ w → j ≠ o → j = 2 := by
      intro j; fin_cases w <;> fin_cases o <;> fin_cases j <;> simp_all
    have hθA_dep : ∀ x : Fin 3, x ≠ 2 → (θA x).departure = 0 := by
      intro x hx; fin_cases x <;> simp_all [θA, t0_1, t0_1d]
    have hcausal_upd2 : ∀ (θ : Fin 3 → AgentType (Fin 2)) (τ₂ : AgentType (Fin 2)),
        (θ 2).arrival = 1 → τ₂.arrival = 1 →
        M.policy.alloc θ w = some 0 →
        M.policy.alloc (Function.update θ 2 τ₂) w = some 0 := by
      intro θ τ₂ h2a hτ₂a hw0
      refine (hcausal 0 θ (Function.update θ 2 τ₂) (fun j hj => ?_) w).mp hw0
      rcases eq_or_ne j 2 with rfl | hj2
      · rcases hj with h | h <;> [rw [h2a] at h; rw [Function.update_self, hτ₂a] at h] <;>
          exact absurd h (by decide)
      · rw [Function.update_of_ne hj2]
    set θB : Fin 3 → AgentType (Fin 2) := Function.update θA 2 t1_B
    have hwB : M.policy.alloc θB w = some 0 :=
      hcausal_upd2 θA t1_B rfl rfl hwA
    set θC : Fin 3 → AgentType (Fin 2) :=
      Function.update θB w (intervalType 0 1 h01 v_ext hv_ext)
    have hwC_some : (M.policy.alloc θC w).isSome := by
      have hθBw : θB w = θA w := Function.update_of_ne hw2 _ _
      exact hmono w θB (θA w) (intervalType 0 1 h01 v_ext hv_ext)
        (Fin.zero_le _) (by rw [hθA_dep w hw2]; exact h01) hgt
        (by rw [← hθBw, Function.update_eq_self, hwB]; rfl)
    have hθCo : θC o = θA o := by
      simp only [θC, θB, Function.update_of_ne hwo.symm, Function.update_of_ne ho2]
    have hθCw : θC w = intervalType 0 1 h01 v_ext hv_ext := Function.update_self w _ _
    obtain ⟨tC, htC⟩ := Option.isSome_iff_exists.mp hwC_some
    fin_cases tC
    · -- `w` keeps period `0` with the wider window; lowering agent `2` leaves `o` unserved.
      set θD : Fin 3 → AgentType (Fin 2) := Function.update θC 2 t1_0
      have hwD : M.policy.alloc θD w = some 0 :=
        hcausal_upd2 θC t1_0
          (by dsimp only [θC, θB]; rw [Function.update_of_ne hw2.symm, Function.update_self])
          rfl htC
      have hθDo : θD o = θA o := by simp only [θD, Function.update_of_ne ho2, hθCo]
      have hθDw : θD w = intervalType 0 1 h01 v_ext hv_ext := by
        simp only [θD, Function.update_of_ne hw2, hθCw]
      have hoD_none : M.policy.alloc θD o = none :=
        alloc_eq_none_of_point_of_eq_some hfeas (Fin.zero_le _)
          (by rw [hθDo, hθA_dep o ho2]) hwD hwo.symm
      have hwD_le : welfare θD (M.policy.alloc θD) ≤ v_ext := by
        refine (welfare_le_sum_value {w} fun j hj => ?_).trans_eq
          (by rw [Finset.sum_singleton, hθDw])
        rcases eq_or_ne j o with rfl | hjo
        · exact .inl hoD_none
        · exact .inr (by simp only [hcover j (Finset.notMem_singleton.1 hj) hjo, θD,
            Function.update_self, t1_0, pointType])
      have hoptD : 2 + 2 * δ ≤ optWelfare (fun _ => 1) θD := by
        have h := add_le_optWelfare_of_pair θD (t₀ := 0) (t₁ := 1) hwo.symm (by decide)
          (by rw [hθDo]; exact ⟨(θA o).arrival_le_departure.trans (hθA_dep o ho2).le,
            Fin.zero_le _⟩)
          (by rw [hθDw]; exact ⟨h01, le_rfl⟩)
        rw [hθDo, hθDw] at h
        linarith
      linarith [hcomp θD, mul_le_mul_of_nonneg_left hwD_le hc'0]
    · -- `w` moves to period `1`, so the high-value agent `2` arriving at period `1` loses.
      have hθC2 : θC 2 = t1_B := by
        simp only [θC, θB, Function.update_of_ne hw2.symm, Function.update_self]
      have h2C_none : M.policy.alloc θC 2 = none :=
        alloc_eq_none_of_point_of_eq_some hfeas (by rw [hθC2]; exact le_rfl) (Fin.le_last _) htC
          hw2.symm
      refine alloc_ne_none_of_competitive hc'0 hcomp θC 2 {w, o} (fun j hj hj2 => ?_) ?_ h2C_none
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact absurd (hcover j hj.1 hj.2) hj2
      · rw [Finset.sum_pair hwo, hθCw, hθCo, hθC2, hsum_val]
        nlinarith
  by_cases h1A : M.policy.alloc θA 1 = some 0
  · exact hwin0_case 1 0 (by decide) (by decide) (by decide) (1 + 2 * δ) (by linarith)
      (by dsimp [θA, t0_1d]; linarith) (by dsimp [θA, t0_1]; ring) hδc1 h1A
  by_cases h0A : M.policy.alloc θA 0 = some 0
  · exact hwin0_case 0 1 (by decide) (by decide) (by decide) (1 + δ) (by linarith)
      (by dsimp [θA, t0_1]; linarith) (by dsimp [θA, t0_1d]; ring) hδc2 h0A
  -- Neither agent `0` nor agent `1` wins period `0` in `θA`, so nobody realizes value.
  have hwA : welfare θA (M.policy.alloc θA) = 0 := by
    refine le_antisymm ((welfare_le_sum_value ∅ fun j _ => ?_).trans_eq Finset.sum_empty)
      (welfare_nonneg _ _)
    fin_cases j
    · exact .inl ((alloc_eq_none_or_eq_some_of_point M.policy le_rfl le_rfl).resolve_right h0A)
    · exact .inl ((alloc_eq_none_or_eq_some_of_point M.policy le_rfl le_rfl).resolve_right h1A)
    · exact .inr rfl
  have hoptA : 1 + δ ≤ optWelfare (fun _ => 1) θA := value_le_optWelfare_of_single θA 1
  linarith [hwA ▸ hcomp θA]

/-- Impossibility under arbitrary departure misreports: for every `c : ℝ`, there exist a finite
horizon `T` and agent count `n` such that no deterministic, causal, unit-capacity expiring-items
mechanism that is DSIC under no-early-arrival and arbitrary departure misreports
(`IsDSICNoEarlyArrival`), IR, and loser-zero can be `c`-competitive for social welfare
([Parkes2007], Theorem 16.19, locator not verified against primary PDF; the source also assumes
no positive transfers, which this proof does not need). -/
theorem no_competitive_arbitrary_departure_expiring (c : ℝ) :
    ∃ (n T : ℕ), ∀ (M : Mechanism (Fin n) (Fin T)),
      M.policy.IsExpiringFeasible (fun _ => 1) →
      M.policy.IsCausal →
      M.IsDSICNoEarlyArrival → M.IsIR → M.IsLoserZero →
      ∃ θ : Fin n → AgentType (Fin T),
        c * welfare θ (M.policy.alloc θ) < optWelfare (fun _ => 1) θ := by
  set c' : ℝ := max c 1
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  -- A main agent's value `vlow` is half of a value `z` too small to beat the anchor's value `1`.
  obtain ⟨z, hz0, hz⟩ := exists_pos_mul_lt one_pos c'
  set vlow : NNReal := ⟨z / 2, by positivity⟩
  have hvlow : (vlow : ℝ) = z / 2 := rfl
  obtain ⟨m, hm⟩ := exists_nat_gt (c' / vlow)
  refine ⟨2 * m + 1, m + 1, fun M hfeas hcausal hdsic_nea hir hlz => ?_⟩
  by_contra! hcomp_not
  have hcomp : ∀ θ, optWelfare (fun _ => 1) θ ≤ c' * welfare θ (M.policy.alloc θ) := fun θ =>
    (hcomp_not θ).trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (welfare_nonneg _ _))
  have hforce := alloc_ne_none_of_competitive hc'_pos.le hcomp
  have hdsic : M.IsDSIC := hdsic_nea.isDSIC
  have hmono : M.policy.IsMonotone := hdsic.isMonotone hir hlz
  -- Agent roles in `Fin (2 * m + 1)`, every agent `j` reporting the single period `per j`:
  --   `0`: anchor at period `0` with value `1`;
  --   `2t - 1` (`1 ≤ t ≤ m`): main agent at period `t` with value `vlow`;
  --   `2t` (`1 ≤ t ≤ m`): blocker at period `t` with value `0` (raised in proofs).
  let per : Fin (2 * m + 1) → Fin (m + 1) := fun j => ⟨(j.val + 1) / 2, by omega⟩
  have hper0 : ∀ x, per x ≤ 0 → x = 0 := fun x hx =>
    Fin.ext (by simp only [per, Fin.le_def, Fin.val_zero] at hx; simp only [Fin.val_zero]; omega)
  -- Every profile below is `prof w`, with agent `j` reporting period `per j` and value `w j`,
  -- possibly updated at one agent `i`. Agents arrived by `t` agree when `w` does on them.
  let prof (w : Fin (2 * m + 1) → NNReal) : Fin (2 * m + 1) → AgentType (Fin (m + 1)) :=
    fun j => pointType (per j) (w j) (w j).val_nonneg
  have hcaus : ∀ t w w' i τ, (∀ x, per x ≤ t → w x = w' x) →
      (M.policy.alloc (Function.update (prof w) i τ) i = some t ↔
        M.policy.alloc (Function.update (prof w') i τ) i = some t) := by
    refine fun t w w' i τ h => hcausal t _ _ (fun x hx => ?_) i
    rcases eq_or_ne x i with rfl | hxi
    · simp only [Function.update_self]
    · simp only [Function.update_of_ne hxi, prof, or_self] at hx ⊢
      rw [h x hx]
  let wBase : Fin (2 * m + 1) → NNReal := fun j => if j = 0 then 1 else 0
  let wStar : Fin (2 * m + 1) → NNReal := fun j =>
    if j.val % 2 = 1 then vlow else if j = 0 then 1 else 0
  set θStar := prof wStar
  -- Every main agent (an odd index) loses in `θStar`.
  have hmain_loses : ∀ i : Fin (2 * m + 1), i.val % 2 = 1 → M.policy.alloc θStar i = none := by
    intro i hi
    set tk := per i
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have hθi : θStar i = pointType tk vlow vlow.val_nonneg := by
      simp only [θStar, prof, wStar, hi, ↓reduceIte]; rfl
    -- Updated at `i`, `prof wBase` has the anchor with value `1` and every other agent value `0`.
    have hanchor : ∀ τ, Function.update (prof wBase) i τ 0 = pointType 0 1 zero_le_one :=
      fun τ => by simp [Function.update_of_ne hi0.symm, prof, per, wBase]
    have hzero : ∀ τ x, x ≠ 0 → x ≠ i → (Function.update (prof wBase) i τ x).value = 0 :=
      fun τ x hx0 hxi => by simp [Function.update_of_ne hxi, prof, wBase, hx0]
    -- At period `0` only the anchor and `i` have arrived, so `prof w` behaves as `prof wBase`.
    have hbase : ∀ w : Fin (2 * m + 1) → NNReal, w 0 = 1 → ∀ τ,
        (M.policy.alloc (Function.update (prof w) i τ) i = some 0 ↔
          M.policy.alloc (Function.update (prof wBase) i τ) i = some 0) :=
      fun w hw τ => hcaus 0 w wBase i τ fun x hx => by simp [hper0 x hx, hw, wBase]
    -- Reporting period `0`, agent `i` wins with any value above `c'`, but not with value `z`,
    -- since the anchor would then lose.
    have hwin0 : ∀ w : Fin (2 * m + 1) → NNReal, w 0 = 1 → ∀ v hv, c' < v →
        M.policy.alloc (Function.update (prof w) i (pointType 0 v hv)) i = some 0 :=
      fun w hw v hv hcv => (hbase w hw _).2 <|
        (alloc_eq_none_or_eq_some_of_point M.policy (Fin.zero_le _) (by simp)).resolve_left <|
        hforce _ i {0} (fun x hx hxi => hzero _ x (Finset.notMem_singleton.1 hx) hxi)
          (by simpa [hanchor] using hcv)
    have hlose0 : M.policy.alloc (Function.update θStar i (pointType 0 z hz0.le)) i ≠ some 0 :=
      fun h => hforce _ 0 {i} (fun x hx hx0 => hzero _ x hx0 (Finset.notMem_singleton.1 hx))
        (by simpa [hanchor] using hz) <|
        alloc_eq_none_of_point_of_eq_some hfeas (Fin.zero_le _) (by rw [hanchor])
          ((hbase wStar rfl _).1 h) hi0.symm
    set Y : ℝ := 2 * c' + 1
    have hY : 0 ≤ Y := by positivity
    have h0tk : (0 : Fin (m + 1)) ≤ tk := Fin.zero_le tk
    set I := intervalType 0 tk h0tk Y hY
    -- Reporting `[0, tk]` with value `Y`, agent `i` wins period `0` in `θStar`.
    have hwin_tk_at_0 : M.policy.alloc (Function.update θStar i I) i = some 0 := by
      by_contra hnot0
      -- Raising the blockers at periods `1, …, j` one at a time, each above `c'` times the total
      -- value so far, keeps `i` from winning any period `≤ j`.
      have hind : ∀ j ≤ tk.val, ∃ w : Fin (2 * m + 1) → NNReal, w 0 = 1 ∧
          ∀ t : Fin (m + 1), t.val ≤ j → M.policy.alloc (Function.update (prof w) i I) i ≠ some t
          := by
        intro j
        induction j with
        | zero =>
          refine fun _ => ⟨wBase, rfl, fun t ht h => hnot0 ((hbase wStar rfl I).2 ?_)⟩
          rwa [← (Fin.ext (Nat.le_zero.mp ht) : t = 0)]
        | succ r ih =>
          intro hr
          obtain ⟨w, hw0, hw⟩ := ih (by omega)
          set tr : Fin (m + 1) := ⟨r + 1, by omega⟩
          set br : Fin (2 * m + 1) := ⟨2 * (r + 1), by omega⟩
          have hbr0 : br ≠ 0 := Fin.ne_of_val_ne (by simp only [br, Fin.val_zero]; omega)
          have hbri : br ≠ i := Fin.ne_of_val_ne (by simp only [br]; omega)
          have hbr_per : per br = tr := Fin.ext (by simp only [per, br, tr]; omega)
          set θr := Function.update (prof w) i I with hθr
          have hS : 0 ≤ ∑ x, (θr x).value := Finset.sum_nonneg fun x _ => (θr x).value_nonneg
          set B : NNReal := ⟨c' * ∑ x, (θr x).value + 1, by positivity⟩
          have hB : (B : ℝ) = c' * ∑ x, (θr x).value + 1 := rfl
          set w' := Function.update w br B
          refine ⟨w', by simp only [w', Function.update_of_ne hbr0.symm, hw0], fun t ht hwin => ?_⟩
          rcases Nat.eq_or_lt_of_le ht with ht | ht
          · -- At period `r + 1`, if agent `i` wins, the high-value blocker `br` loses.
            obtain rfl : t = tr := Fin.ext ht
            have hθ : Function.update (prof w') i I =
                Function.update θr br (pointType tr B B.val_nonneg) := by
              rw [hθr, Function.update_comm hbri.symm]
              congr 1
              funext x
              rcases eq_or_ne x br with rfl | hx
              · simp [prof, w', hbr_per]
              · simp [prof, w', hx]
            rw [hθ] at hwin
            refine hforce _ br (Finset.univ.erase br)
              (fun x hx hxbr => absurd (Finset.mem_erase.2 ⟨hxbr, Finset.mem_univ _⟩) hx) ?_
              (alloc_eq_none_of_point_of_eq_some hfeas (by simp) (by simp) hwin hbri)
            rw [Function.update_self, Finset.sum_apply_update_of_notMem (Finset.notMem_erase br _)
              (fun _ r => r.value) θr]
            have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset br Finset.univ)
              fun x _ _ => (θr x).value_nonneg
            change _ < (B : ℝ)
            linarith [mul_le_mul_of_nonneg_left this hc'_pos.le]
          · -- At periods `t ≤ r`, causality transfers the loss from the previous profile.
            refine hw t (by omega) ((hcaus t w' w i I fun x hx => ?_).1 hwin)
            refine Function.update_of_ne (fun h => ?_) _ _
            rw [h, hbr_per, Fin.le_def] at hx
            simp only [tr] at hx
            omega
      obtain ⟨wk, hwk0, hwk⟩ := hind tk.val le_rfl
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp <|
        hmono i (prof wk) (pointType 0 (Y - 1) (by linarith)) I le_rfl h0tk (by linarith)
          (by rw [hwin0 wk hwk0 _ _ (by linarith)]; rfl)
      have htk_le := (M.policy.alloc_in_window _ i t ht).2
      rw [Function.update_self] at htk_le
      exact hwk t htk_le ht
    -- If `i` wins in `θStar`, truthfulness orders the payments
    -- `p(0, 0, Y) ≤ p(0, tk, Y) ≤ p(θStar) ≤ vlow` (late departure, late arrival, IR), yet the
    -- true type `(0, 0, z)` loses, so with `vlow < z` it would gain by reporting `(0, 0, Y)`.
    have hwin_00_Y := hwin0 wStar rfl Y hY (by linarith)
    have hu : ∀ θ (τ : AgentType (Fin (m + 1))) t, M.policy.alloc θ i = some t → τ.InWindow t →
        M.utility i τ θ = τ.value - M.payment θ i := fun θ τ t h ht => by
      rw [Mechanism.utility, h, AgentType.realizedValue_some_of_inWindow ht]
    have h1 := hdsic_nea i (Function.update θStar i I) (pointType 0 Y hY) (Fin.zero_le _)
    rw [Function.update_idem, hu _ _ _ hwin_tk_at_0 ⟨le_rfl, le_rfl⟩,
      hu _ _ _ hwin_00_Y ⟨le_rfl, le_rfl⟩] at h1
    by_contra hne
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
    have hwinStar := M.policy.alloc_in_window θStar i t ht
    have h2 := hdsic i θStar I (by rw [hθi]; exact ⟨h0tk, le_rfl⟩)
    rw [hθi] at hwinStar
    rw [hu _ I _ ht ⟨Fin.zero_le _, hwinStar.2⟩, hu _ _ _ hwin_tk_at_0 ⟨le_rfl, h0tk⟩] at h2
    have h3 := hir i θStar
    rw [M.utility_of_alloc_some ht, hθi] at h3
    have hnone :=
      (alloc_eq_none_or_eq_some_of_point M.policy (Fin.zero_le _) (by simp)).resolve_right hlose0
    have h4 := hdsic i (Function.update θStar i (pointType 0 Y hY)) (pointType 0 z hz0.le)
      (by simp [AgentType.IsValidMisreport])
    rw [Function.update_idem, hu _ _ _ hwin_00_Y ⟨le_rfl, le_rfl⟩, M.utility_of_alloc_none hnone,
      hlz i _ hnone] at h4
    simp only [I] at h1 h2
    linarith
  -- In `θStar`, welfare is at most `1` while `optWelfare ≥ m * vlow > c'`.
  have hwStar : welfare θStar (M.policy.alloc θStar) ≤ 1 := by
    refine (welfare_le_sum_value {0} fun j hj => ?_).trans_eq (by simp [θStar, prof, wStar])
    by_cases hodd : j.val % 2 = 1
    · exact .inl (hmain_loses j hodd)
    · exact .inr (by simp [θStar, prof, wStar, hodd, Finset.notMem_singleton.1 hj])
  have hoptStar : (m : ℝ) * vlow ≤ optWelfare (fun _ => 1) θStar := by
    set S := Finset.univ.filter fun j : Fin (2 * m + 1) => j.val % 2 = 1
    have hcard : m ≤ S.card := by
      simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := S)
        (fun t : Fin m => (⟨2 * t.val + 1, by omega⟩ : Fin (2 * m + 1)))
        (fun t _ => by simp [S]) fun a _ b _ h => by simpa [Fin.ext_iff] using h
    have h := sum_value_le_optWelfare θStar S per (fun _ _ => ⟨le_rfl, le_rfl⟩)
      fun a ha b hb h => Fin.ext (by simp [S, per, Fin.ext_iff] at ha hb h; omega)
    have hSv : ∀ j ∈ S, (θStar j).value = vlow := fun j hj => by
      simp [θStar, prof, wStar, (Finset.mem_filter.1 hj).2]
    rw [Finset.sum_congr rfl hSv, Finset.sum_const, nsmul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) vlow.val_nonneg).trans h
  have hstrict : c' < (m : ℝ) * vlow := (div_lt_iff₀ (half_pos hz0)).1 hm
  linarith [hcomp θStar, mul_le_mul_of_nonneg_left hwStar hc'_pos.le]

end LowerBounds

end Cslib.GameTheory.OnlineMechanism
