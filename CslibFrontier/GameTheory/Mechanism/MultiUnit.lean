/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.PriorityOrder
public import CslibFrontier.GameTheory.Mechanism.Vickrey
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-unit auctions: `(k + 1)`-st price vs discriminatory `(j + 1)`-st price

In a single-minded multi-unit auction ([Nisan2007], §9.3.5.4, p. 221; [Vickrey1961]), `k`
identical items are sold to bidders `i : ι`, each wanting at most one item (`xᵢ ∈ {0, 1}` with
`∑ᵢ xᵢ ≤ k`, `multiUnitFeasible k`).

Ordering bidders by bid with ties broken in favour of smaller indices (`PriorityOrder.Beats`,
`PriorityOrder.rank`), the top-`k` allocation rule (`allocation k`) awards one item to each bidder
with 0-indexed `PriorityOrder.rank b i < k`. On nonnegative bids:

1. **Welfare maximization and uniform `(k + 1)`-st price truthfulness** ([Nisan2007], §9.3.5.4,
   p. 221): `allocation k` maximizes reported welfare `∑ᵢ bᵢ xᵢ` over `multiUnitFeasible k`
   (`isWelfareMaximizing_allocation`), and charging every winner the uniform `(k + 1)`-st highest
   bid (`bidAtRank k b`, which is `0` when `Fintype.card ι ≤ k`) agrees on nonnegative profiles
   with both `criticalBidMechanism (allocation k)` and `myerson (allocation k)`
   (`criticalBidMechanism_eq_on_nonneg`, `mechanism_payment_eq_myersonPayment`). Consequently
   `MultiUnit.mechanism k` is DSIC, individually rational, and normalized (`mechanism_isDSIC`,
   `mechanism_isIR`, `mechanism_isNormalized`), generalizing `Vickrey.mechanism` (`k = 1`).
2. **Failure of DSIC for discriminatory `(j + 1)`-st price auctions** (original contrast, not in
   [Nisan2007]): contrasting with the uniform `(k + 1)`-st price rule, charging the `j`-th highest
   bidder (`1 ≤ j ≤ k`, 0-indexed `rank = j - 1`) the `(j + 1)`-st highest bid
   (`nextBidMechanism k`) is **not** DSIC whenever `2 ≤ k` and `2 ≤ Fintype.card ι`
   (`not_isDSIC_nextBidMechanism`): when bidder `i₀` has value `3`, bidder `i₁` bids `2`, and any
   remaining bidders bid `0`, truthful bidding `3` gives `i₀` rank `0` at price `2` (utility `1`),
   whereas shading to `1` drops `i₀` to rank `1 < k` (still winning!) at price `0` (utility
   `3 > 1`). Both bounds `2 ≤ k` and `2 ≤ Fintype.card ι` are tight
   (`nextBidMechanism_one_eq_mechanism`, `nextBidMechanism_isDSIC_of_card_le_one`).

**Source locator note.** The unit-demand `(k + 1)`-st price multi-unit auction appears directly in
[Nisan2007], §9.3.5.4 (p. 221). Note that Chapter 1, Exercise 1.2 of the edited volume (Nisan et
al., 2007, p. 26) instead concerns pure Nash equilibria in random two-player matrix games; the
contrasting `nextBidMechanism` counterexample is original and not taken from that exercise.

## Main definitions

* `SingleParameter.MultiUnit.multiUnitFeasible`:
  `{x : ι → ℝ | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i ≤ k}`.
* `SingleParameter.MultiUnit.Wins`, `SingleParameter.MultiUnit.allocation`: top-`k` winning
  predicate and 0-1 allocation rule.
* `SingleParameter.MultiUnit.bidAtRank`: the `(r + 1)`-st highest bid (clamped at `0`, and `0` when
  `Fintype.card ι ≤ r`).
* `SingleParameter.MultiUnit.mechanism`: uniform `(k + 1)`-st price `k`-unit auction.
* `SingleParameter.MultiUnit.nextBidMechanism`: discriminatory auction charging the `j`-th highest
  bidder (`1 ≤ j ≤ k`) the `(j + 1)`-st highest bid (original).

## Main results

* `SingleParameter.MultiUnit.isWelfareMaximizing_allocation`: `allocation k` maximizes reported
  welfare over `multiUnitFeasible k`.
* `SingleParameter.MultiUnit.criticalBid_allocation_of_wins`,
  `SingleParameter.MultiUnit.criticalBidMechanism_eq_on_nonneg`,
  `SingleParameter.MultiUnit.mechanism_payment_eq_myersonPayment`: `MultiUnit.mechanism k` agrees
  with `criticalBidMechanism` and `myerson` on nonnegative bids.
* `SingleParameter.MultiUnit.mechanism_isDSIC`, `SingleParameter.MultiUnit.mechanism_isIR`,
  `SingleParameter.MultiUnit.mechanism_isNormalized`: the `(k + 1)`-st price auction is DSIC, IR,
  and normalized.
* `SingleParameter.MultiUnit.mechanism_one_eq_vickrey`: for `k = 1`, `MultiUnit.mechanism 1` agrees
  with `Vickrey.mechanism` on nonnegative bids.
* `SingleParameter.MultiUnit.not_isDSIC_nextBidMechanism`: for `2 ≤ k` and `2 ≤ Fintype.card ι`,
  `nextBidMechanism k` is not DSIC (original).
* `SingleParameter.MultiUnit.nextBidMechanism_one_eq_mechanism`,
  `SingleParameter.MultiUnit.nextBidMechanism_isDSIC_of_card_le_one`: tightness of `2 ≤ k` and
  `2 ≤ Fintype.card ι` (original).

## References

* [N. Nisan, *Introduction to mechanism design (for computer scientists)*][Nisan2007]
* [W. Vickrey, *Counterspeculation, auctions, and competitive sealed tenders*][Vickrey1961]
-/

public section

namespace Cslib.GameTheory.SingleParameter.MultiUnit

open Cslib.GameTheory.PriorityOrder

variable {ι : Type*}

/-- Feasible allocations of `k` identical items to unit-demand bidders: 0-1 vectors summing to at
most `k` ([Nisan2007], §9.3.5.4). -/
def multiUnitFeasible [Fintype ι] (k : ℕ) : Set (ι → ℝ) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i ≤ k}

theorem mem_multiUnitFeasible [Fintype ι] {k : ℕ} {x : ι → ℝ} :
    x ∈ multiUnitFeasible k ↔ (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i ≤ k :=
  Iff.rfl

section Order

variable [LinearOrder ι] [Fintype ι]

/-- Bidder `i` wins one of the `k` identical items iff `PriorityOrder.rank b i < k`. -/
@[expose] def Wins (k : ℕ) (b : ι → ℝ) (i : ι) : Prop :=
  rank b i < k

theorem wins_one_iff {b : ι → ℝ} {i : ι} : Wins 1 b i ↔ Vickrey.Wins b i := by
  classical
  rw [Wins, Nat.lt_one_iff, rank, rankIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, Beats, Vickrey.Wins]
  grind

open Classical in
/-- Top-`k` allocation rule: each of the `k` highest-ranked bidders receives `1` item, and all
other bidders receive `0`. -/
noncomputable def allocation (k : ℕ) (b : ι → ℝ) (i : ι) : ℝ :=
  if Wins k b i then 1 else 0

theorem allocation_one : allocation (ι := ι) 1 = Vickrey.allocation := by
  classical
  ext b i
  simp only [allocation, Vickrey.allocation, wins_one_iff]

theorem allocation_eq_one_iff {k : ℕ} {b : ι → ℝ} {i : ι} :
    allocation k b i = 1 ↔ Wins k b i := by
  simp [allocation]

theorem allocation_eq_zero_iff {k : ℕ} {b : ι → ℝ} {i : ι} :
    allocation k b i = 0 ↔ ¬ Wins k b i := by
  simp [allocation]

theorem allocation_binary (k : ℕ) (b : ι → ℝ) (i : ι) :
    allocation k b i = 0 ∨ allocation k b i = 1 := by
  by_cases h : Wins k b i <;> simp [allocation, h]

theorem isBinary_allocation (k : ℕ) : IsBinary (allocation (ι := ι) k) :=
  fun b _ i => allocation_binary k b i

open Classical in
theorem card_wins (k : ℕ) (b : ι → ℝ) :
    (Finset.univ.filter fun i => Wins k b i).card = min k (Fintype.card ι) := by
  rw [← Finset.card_univ]
  convert card_filter_rankIn_lt b Finset.univ k
  rfl

open Classical in
theorem sum_allocation (k : ℕ) (b : ι → ℝ) :
    ∑ i, allocation k b i = (min k (Fintype.card ι) : ℕ) := by
  simp only [allocation, Finset.sum_boole, card_wins]

theorem allocation_mem_multiUnitFeasible (k : ℕ) (b : ι → ℝ) :
    allocation k b ∈ multiUnitFeasible k :=
  ⟨allocation_binary k b, by rw [sum_allocation]; exact_mod_cast min_le_left k (Fintype.card ι)⟩

/-- **Top-`k` allocation maximizes welfare** ([Nisan2007], §9.3.5.4): on nonnegative bids,
`allocation k` maximizes `∑ᵢ bᵢ yᵢ` over `multiUnitFeasible k`. -/
theorem isWelfareMaximizing_allocation (k : ℕ) :
    IsWelfareMaximizing (multiUnitFeasible (ι := ι) k) (allocation k) := by
  intro b hb
  refine ⟨allocation_mem_multiUnitFeasible k b, fun y hy => ?_⟩
  have hy01 : ∀ i, 0 ≤ y i ∧ y i ≤ 1 := fun i =>
    (hy.1 i).elim (fun h => by simp [h]) (fun h => by simp [h])
  rcases le_or_gt (Fintype.card ι) k with hnk | hkn
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [allocation_eq_one_iff.2 ((rank_lt_card b i).trans_le hnk)]
    exact mul_le_mul_of_nonneg_left (hy01 i).2 (hb i)
  · obtain ⟨ik, hik⟩ := exists_rank_eq (s := b) hkn
    have hsum_shift : ∑ i, (b i - b ik) * y i ≤ ∑ i, (b i - b ik) * allocation k b i := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hw : Wins k b i
      · rw [allocation_eq_one_iff.2 hw]
        exact mul_le_mul_of_nonneg_left (hy01 i).2
          (sub_nonneg.2 (le_of_beats (beats_iff_rank_lt.2 (hik ▸ hw))))
      · rw [allocation_eq_zero_iff.2 hw, mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (le_of_not_beats fun h => hw (hik ▸ beats_iff_rank_lt.1 h))) (hy01 i).1
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_allocation,
      min_eq_left hkn.le] at hsum_shift
    linarith [mul_le_mul_of_nonneg_left hy.2 (hb ik)]

/-- `allocation k` is monotone on nonnegative bids. -/
theorem isMonotone_allocation (k : ℕ) : IsMonotone (allocation (ι := ι) k) :=
  (isWelfareMaximizing_allocation k).isMonotone

/-! ### Uniform `(k + 1)`-st price auction -/

/-- The `(r + 1)`-st highest bid (`0`-indexed rank `r`), clamped below at `0`, or `0` when
`Fintype.card ι ≤ r`. -/
noncomputable def bidAtRank (r : ℕ) (b : ι → ℝ) : ℝ :=
  Function.extend (rank b) (fun i => max 0 (b i)) 0 r

theorem bidAtRank_eq_of_rank {r : ℕ} {b : ι → ℝ} {i : ι} (hi : rank b i = r) :
    bidAtRank r b = max 0 (b i) := by
  rw [← hi, bidAtRank, (rank_injective b).extend_apply]

theorem bidAtRank_eq_of_rank_nonneg {r : ℕ} {b : ι → ℝ} (hb : 0 ≤ b) {i : ι}
    (hi : rank b i = r) : bidAtRank r b = b i :=
  (bidAtRank_eq_of_rank hi).trans (max_eq_right (hb i))

theorem bidAtRank_of_card_le {r : ℕ} (b : ι → ℝ) (hr : Fintype.card ι ≤ r) :
    bidAtRank r b = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => (hi ▸ rank_lt_card b i).not_ge hr

/-- **Uniform `(k + 1)`-st price multi-unit auction** ([Nisan2007], §9.3.5.4, p. 221): the top `k`
bidders win one item each and every winner pays `bidAtRank k b` (the `(k + 1)`-st highest bid, or
`0` when `Fintype.card ι ≤ k`); losers pay `0`. -/
noncomputable def mechanism (k : ℕ) : Mechanism ι where
  allocation := allocation k
  payment b i := bidAtRank k b * allocation k b i

@[simp] theorem mechanism_allocation (k : ℕ) :
    (mechanism (ι := ι) k).allocation = allocation k := by
  rfl

@[simp] theorem mechanism_payment (k : ℕ) (b : ι → ℝ) (i : ι) :
    (mechanism k).payment b i = bidAtRank k b * allocation k b i := by
  rfl

open Classical in
/-- For every winning bidder `i` on a nonnegative profile `b`, `criticalBid (allocation k) b i`
equals the uniform `(k + 1)`-st highest bid `bidAtRank k b`. -/
theorem criticalBid_allocation_of_wins {k : ℕ} {b : ι → ℝ} (hb : 0 ≤ b) {i : ι}
    (hw : Wins k b i) :
    criticalBid (allocation k) b i = bidAtRank k b := by
  rcases le_or_gt (Fintype.card ι) k with hnk | hkn
  · rw [bidAtRank_of_card_le b hnk]
    exact le_antisymm
      (criticalBid_le le_rfl (allocation_eq_one_iff.2 ((rank_lt_card _ i).trans_le hnk)))
      (criticalBid_nonneg _ b i)
  · obtain ⟨ik, hik⟩ := exists_rank_eq (s := b) hkn
    rw [bidAtRank_eq_of_rank_nonneg hb hik]
    have hbeat_i : Beats b i ik := beats_iff_rank_lt.2 (hik ▸ hw)
    have hi_ne_ik : i ≠ ik := fun h => beats_irrefl b i (h ▸ hbeat_i)
    have hcard_er : ((Finset.univ.filter fun j => Beats b j ik).erase i).card + 1 = k :=
      (Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_univ i, hbeat_i⟩)).trans hik
    have her (z : ℝ) : (Finset.univ.filter fun j => Beats (Function.update b i z) j ik).erase i =
        (Finset.univ.filter fun j => Beats b j ik).erase i := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, beats_update_of_ne hj hi_ne_ik.symm]
    refine criticalBid_eq_of_threshold (hb ik) (fun z hz => ?_) (fun z _ hwin => ?_)
    · have hb' : Beats (Function.update b i z) i ik := Or.inl (by update_simp using hz)
      have hrank : rank (Function.update b i z) ik = k := by
        rw [rank, rankIn, ← Finset.card_erase_add_one
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hb'⟩), her, hcard_er]
      exact allocation_eq_one_iff.2 (hrank ▸ rank_lt_of_beats hb')
    · by_contra! hlt
      have hb' : Beats (Function.update b i z) ik i := Or.inl (by update_simp using hlt)
      have hrank_ik : rank (Function.update b i z) ik + 1 = k := by
        rw [← hcard_er, ← her z,
          Finset.erase_eq_of_notMem (by simp [beats_asymm hb']), rank, rankIn]
      exact (rank_lt_of_beats hb').not_ge
        (Nat.lt_add_one_iff.1 (hrank_ik ▸ allocation_eq_one_iff.1 hwin))

/-- On every nonnegative bid profile, `criticalBidMechanism (allocation k)` and `mechanism k` have
identical allocations and payments. -/
theorem criticalBidMechanism_eq_on_nonneg (k : ℕ) {b : ι → ℝ} (hb : 0 ≤ b) :
    (criticalBidMechanism (allocation (ι := ι) k)).allocation b = (mechanism k).allocation b ∧
      (criticalBidMechanism (allocation (ι := ι) k)).payment b = (mechanism k).payment b := by
  refine ⟨rfl, funext fun i => ?_⟩
  simp only [criticalBidMechanism, mechanism]
  by_cases hw : Wins k b i
  · rw [criticalBid_allocation_of_wins hb hw]
  · rw [allocation_eq_zero_iff.2 hw, mul_zero, mul_zero]

/-- **Uniform `(k + 1)`-st price payment equals Myerson's payment** on nonnegative bids. -/
theorem mechanism_payment_eq_myersonPayment (k : ℕ) {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) :
    (mechanism k).payment b i = myersonPayment (allocation k) b i := by
  rw [← (criticalBidMechanism_eq_on_nonneg k hb).2]
  exact criticalBid_mul_eq_myersonPayment (isMonotone_allocation k) (isBinary_allocation k) hb i

/-- **The `(k + 1)`-st price `k`-unit auction is DSIC** ([Nisan2007], §9.3.5.4, p. 221). -/
theorem mechanism_isDSIC (k : ℕ) : (mechanism (ι := ι) k).IsDSIC :=
  (criticalBidMechanism_isDSIC (isMonotone_allocation k) (isBinary_allocation k)).congr
    fun _ hb => criticalBidMechanism_eq_on_nonneg k hb

/-- **The `(k + 1)`-st price `k`-unit auction is individually rational**. -/
theorem mechanism_isIR (k : ℕ) : (mechanism (ι := ι) k).IsIR :=
  (criticalBidMechanism_isIR (isBinary_allocation k)).congr
    fun _ hb => criticalBidMechanism_eq_on_nonneg k hb

/-- In the `(k + 1)`-st price auction, a zero bid pays zero. -/
theorem mechanism_isNormalized (k : ℕ) : (mechanism (ι := ι) k).IsNormalized := by
  intro i b hb
  rw [mechanism_payment_eq_myersonPayment k (update_nonneg hb i le_rfl)]
  exact myerson_isNormalized _ i b hb

/-- For `k = 1`, `MultiUnit.mechanism 1` agrees with `Vickrey.mechanism` on nonnegative bids. -/
theorem mechanism_one_eq_vickrey {b : ι → ℝ} (hb : 0 ≤ b) :
    (mechanism (ι := ι) 1).allocation b = Vickrey.mechanism.allocation b ∧
      (mechanism (ι := ι) 1).payment b = Vickrey.mechanism.payment b := by
  refine ⟨congrFun allocation_one b, funext fun i => ?_⟩
  rw [mechanism_payment_eq_myersonPayment 1 hb i, allocation_one,
    ← Vickrey.mechanism_payment_eq_myersonPayment hb i]

/-! ### Discriminatory `(j + 1)`-st price auction is not DSIC -/

/-- **Discriminatory `(j + 1)`-st price multi-unit auction** (original; not in [Nisan2007]): the
`j`-th highest bidder (`1 ≤ j ≤ k`, 0-indexed `rank b i = j - 1`) wins one item and pays the
`(j + 1)`-st highest bid `bidAtRank (rank b i + 1) b` (`0` if `Fintype.card ι ≤ j`); losers pay
`0`. -/
noncomputable def nextBidMechanism (k : ℕ) : Mechanism ι where
  allocation := allocation k
  payment b i := bidAtRank (rank b i + 1) b * allocation k b i

@[simp] theorem nextBidMechanism_allocation (k : ℕ) :
    (nextBidMechanism (ι := ι) k).allocation = allocation k := by
  rfl

@[simp] theorem nextBidMechanism_payment (k : ℕ) (b : ι → ℝ) (i : ι) :
    (nextBidMechanism k).payment b i = bidAtRank (rank b i + 1) b * allocation k b i := by
  rfl

/-- For `k = 1`, `nextBidMechanism 1` coincides with `mechanism 1` (since the unique winner has
`rank b i = 0`, paying `bidAtRank 1 b`). -/
theorem nextBidMechanism_one_eq_mechanism :
    nextBidMechanism (ι := ι) 1 = mechanism 1 := by
  refine congrArg (Mechanism.mk (allocation 1)) (funext fun b => funext fun i => ?_)
  by_cases hw : Wins 1 b i
  · rw [Nat.lt_one_iff.1 hw]
  · rw [allocation_eq_zero_iff.2 hw, mul_zero, mul_zero]

/-- When `Fintype.card ι ≤ 1`, `nextBidMechanism k` charges `0` everywhere and is DSIC. -/
theorem nextBidMechanism_isDSIC_of_card_le_one (k : ℕ) (hn : Fintype.card ι ≤ 1) :
    (nextBidMechanism (ι := ι) k).IsDSIC := fun i b v _ _ => by
  have hr0 (c : ι → ℝ) : rank c i = 0 := Nat.lt_one_iff.1 ((rank_lt_card c i).trans_le hn)
  simp only [Mechanism.utility, nextBidMechanism_payment, nextBidMechanism_allocation,
    allocation, Wins, hr0, bidAtRank_of_card_le _ (by omega : Fintype.card ι ≤ 0 + 1),
    zero_mul, sub_zero, le_rfl]

open Classical in
/-- **Charging the `j`-th highest bidder the `(j + 1)`-st highest bid is not DSIC** (original; not
in [Nisan2007]) whenever `2 ≤ k` and `2 ≤ Fintype.card ι`: when `i₀` has true value `3`, `i₁ ≠ i₀`
bids `2`, and any remaining bidders bid `0`, bidding truthfully gives `i₀` rank `0` at price `2`
(utility `1`), whereas shading to `1` gives `i₀` rank `1 < k` (still winning one item) at price `0`
(utility `3 > 1`). -/
theorem not_isDSIC_nextBidMechanism {k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ Fintype.card ι) :
    ¬ (nextBidMechanism (ι := ι) k).IsDSIC := by
  intro hDSIC
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.1 hn
  let b : ι → ℝ := fun m => if m = i₀ then 1 else if m = i₁ then 2 else 0
  let bStar := Function.update b i₀ 3
  have hb0 : 0 ≤ b := fun m => by dsimp only [b]; split_ifs <;> norm_num
  have hr {x y : ι} {c : ι → ℝ} (h0 : c y < c x) (h1 : ∀ j, j ≠ y → j ≠ x → c j < c y) :
      rank c x = 0 ∧ rank c y = 1 :=
    ⟨rank_eq_zero_of_gt fun j hjx =>
        (eq_or_ne j y).elim (· ▸ h0) fun hjy => (h1 j hjy hjx).trans h0,
      rank_eq_one_of_between h0 h1⟩
  obtain ⟨hrank_b_i₁, hrank_b_i₀⟩ := hr (x := i₁) (y := i₀) (c := b)
    (by norm_num [b, hne.symm]) fun j hj0 hj1 => by norm_num [b, hj0, hj1]
  obtain ⟨hrank_bStar_i₀, hrank_bStar_i₁⟩ := hr (x := i₀) (y := i₁) (c := bStar)
    (by
      update_simp [bStar]
      norm_num [b, hne.symm])
    fun j hj1 hj0 => by
      update_simp [bStar]
      norm_num [b, hj0, hj1, hne.symm]
  have hpay_shaded : bidAtRank 2 b = 0 :=
    (Classical.em (∃ m, rank b m = 2)).elim (fun ⟨m, hm⟩ => by
      simpa [b, ne_of_apply_ne (rank b) (by omega : rank b m ≠ rank b i₀),
        ne_of_apply_ne (rank b) (by omega : rank b m ≠ rank b i₁)] using
        bidAtRank_eq_of_rank_nonneg hb0 hm) fun h => dite_eq_right h
  have hpay_truth : bidAtRank 1 bStar = 2 := by
    simpa [bStar, b, hne.symm] using
      bidAtRank_eq_of_rank_nonneg (update_nonneg hb0 i₀ (by norm_num)) hrank_bStar_i₁
  have hineq := hDSIC i₀ b 3 hb0 (by norm_num)
  simp only [Mechanism.utility, nextBidMechanism, bStar, hrank_b_i₀, hrank_bStar_i₀,
    allocation_eq_one_iff.2 (hrank_b_i₀.trans_lt (by omega : 1 < k)),
    allocation_eq_one_iff.2 (hrank_bStar_i₀.trans_lt (by omega : 0 < k)),
    hpay_shaded, hpay_truth] at hineq
  norm_num at hineq

end Order

end Cslib.GameTheory.SingleParameter.MultiUnit
