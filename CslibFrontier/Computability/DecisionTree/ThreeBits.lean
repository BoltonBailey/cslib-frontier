/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.SubcubeSearch
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic

/-!
# Searching subcube partitions on at most three bits

An identifying tree needs at most six leaves per five cells. This original argument
counts how many cells the first query duplicates. On each side at most two coordinates
remain, so a single leaf per surviving cell suffices. If no coordinate is fixed in every
cell, a nontrivial three-bit partition consists of three edges and two points.

## Main results

* `IsPartition.exists_identifies_of_card_le_three` constructs a tree with the stated bound.
* `exists_four_bit_obstruction` shows that the factor already fails in dimension four.
-/

namespace Cslib.BitString.SubcubePartition

open Finset DecisionTree

variable {ι : Type*} {P : Finset (PartialAssignment ι)} {S : Finset ι}

/-- A subtree only has to be correct on inputs in the cells reaching it. -/
private def Reports (P : Finset (PartialAssignment ι)) (t : DecisionTree ι (PartialAssignment ι)) :
    Prop := ∀ ρ ∈ P, ∀ x, ρ.Agrees x → t.eval x = ρ

private theorem report_one (hne : P.Nonempty) (hc : P.card ≤ 1) :
    ∃ t, Reports P t ∧ t.leafCount = P.card :=
  hne.elim fun ρ hρ =>
    ⟨.leaf ρ, fun σ hσ _ _ => card_le_one.mp hc ρ hρ σ hσ, hc.antisymm' (card_pos.mpr ⟨ρ, hρ⟩)⟩

private theorem join_branches (i : ι)
    (ht : ∀ b, ∃ t, Reports (queryBranch P i b) t ∧ t.leafCount = (queryBranch P i b).card) :
    ∃ t, Reports P t ∧ t.leafCount = P.card + (P.filter fun ρ => ρ i = none).card := by
  choose t hr hc using ht
  refine ⟨.node i (t false) (t true), fun ρ hρ x ha => ?_,
    by rw [leafCount, hc, hc, card_queryBranch_add_card_queryBranch]⟩
  have hm : ρ ∈ queryBranch P i (x i) := mem_filter.mpr ⟨hρ, fun h => by simpa using ha i _ h⟩
  cases h : x i <;> simpa [h] using hr (x i) ρ hm x ha

private theorem SeparatesOn.split (h : SeparatesOn P S) (hc : 1 < P.card) (hs : S.card ≤ 2) :
    ∃ i ∈ S, (∀ ρ ∈ P, ρ i ≠ none) ∧ ∃ ρ ∈ P, ∃ σ ∈ P, ρ i ≠ σ i := by
  classical
  obtain ⟨ρ, hr, σ, hσ, hne⟩ := one_lt_card.mp hc
  obtain ⟨i, hi, _, _, hd⟩ := h _ hr _ hσ hne
  by_cases hfix : ∃ τ ∈ P, τ i = none
  · obtain ⟨τ, hτ, hτi⟩ := hfix
    obtain ⟨υ, hυ, hne⟩ := exists_mem_ne hc τ
    obtain ⟨j, hj, hτj, _, hd⟩ := h _ hτ _ hυ hne.symm
    refine ⟨j, hj, fun η hη hηj => ?_, τ, hτ, υ, hυ, hd⟩
    obtain ⟨k, hk, hτk, hηk, _⟩ := h _ hτ _ hη (by grind)
    simpa [show i ≠ j by grind, show i ≠ k by grind, show j ≠ k by grind] using
      (card_le_card (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk)))).trans hs
  · exact ⟨i, hi, fun τ hτ h => hfix ⟨τ, hτ, h⟩, ρ, hr, σ, hσ, hd⟩

private theorem report_two (hne : P.Nonempty) (h : SeparatesOn P S) (hs : S.card ≤ 2) :
    ∃ t, Reports P t ∧ t.leafCount = P.card := by
  classical
  induction S using Finset.eraseInduction generalizing P with
  | _ S ih =>
    by_cases hc : P.card ≤ 1
    · exact report_one hne hc
    obtain ⟨i, hi, hfix, ρ, hρ, σ, hσ, hd⟩ := h.split (not_le.mp hc) hs
    refine (join_branches i (P := P) fun b => ih i hi ?_ (h.queryBranch i b)
      ((card_le_card (erase_subset _ _)).trans hs)).imp
      fun t ⟨ht, hc⟩ => ⟨ht, by simpa [filter_eq_empty_iff.mpr hfix] using hc⟩
    exact if he : ρ i = some (!b) then ⟨σ, mem_filter.mpr ⟨hσ, fun e => hd (he.trans e.symm)⟩⟩
      else ⟨ρ, mem_filter.mpr ⟨hρ, he⟩⟩

variable [Fintype ι]

/-- If no coordinate is fixed in every cell, each cell must fix at least two coordinates. -/
private theorem fixes_two (hp : IsPartition P) (hc : 1 < P.card)
    (hmiss : ∀ i, ∃ ρ ∈ P, ρ i = none) {ρ : PartialAssignment ι} (hρ : ρ ∈ P) :
    1 < ρ.support.card := by
  obtain ⟨σ, hσ, hne⟩ := exists_mem_ne hc ρ
  obtain ⟨i, hi, _, _⟩ := hp.conflict hρ hσ hne.symm
  obtain ⟨τ, hτ, hτi⟩ := hmiss i
  obtain ⟨j, hj, hτj, _⟩ := hp.conflict hρ hτ (by grind)
  exact one_lt_card.mpr ⟨i, by simp [Option.isSome_iff_ne_none, hi], j,
    by simp [Option.isSome_iff_ne_none, hj], by grind⟩

/-- Two parallel edges conflict at a fixed bit. An edge in the remaining direction
would need a third value at that bit to avoid both. -/
private theorem one_edge (hp : IsPartition P) (hn : Fintype.card ι = 3)
    (hmiss : ∀ i, ∃ ρ ∈ P, ρ i = none) (hfix : ∀ ρ ∈ P, 1 < ρ.support.card)
    (hfree : ∀ ρ ∈ P, ρ.free.card ≤ 1) (i : ι) :
    (P.filter fun ρ => ρ i = none).card = 1 := by
  classical
  obtain ⟨ρ, hρ, hρi⟩ := hmiss i
  refine le_antisymm (card_le_one.mpr fun σ hσ τ hτ => by_contra fun hne => ?_)
    (card_pos.mpr ⟨ρ, mem_filter.mpr ⟨hρ, hρi⟩⟩)
  simp only [mem_filter] at hσ hτ
  obtain ⟨j, hsj, htj, hd⟩ := hp.conflict hσ.1 hτ.1 hne
  obtain ⟨k, hk, hkj⟩ := exists_mem_ne (hfix σ hσ.1) j
  have hki : k ≠ i := fun h => by simp [h, hσ.2] at hk
  obtain ⟨υ, hυ, hυk⟩ := hmiss k
  have clash {η} (hη : η ∈ P) (hηi : η i = none) : υ j ≠ none ∧ η j ≠ υ j := by
    obtain ⟨l, hl, hυl, hne⟩ := hp.conflict hη hυ fun h =>
      hki (card_le_one.mp (hfree _ hη) k (by simp [h, hυk]) i (by simp [hηi]))
    exact (by_contra fun hlj => by
      simpa [show l ≠ i by grind, hlj, show l ≠ k by grind, hki, hkj,
        show i ≠ j by grind, hn] using card_le_univ ({l, k, i, j} : Finset ι) : l = j) ▸
      ⟨hυl, hne⟩
  have ⟨hυj, h₁⟩ := clash hσ.1 hσ.2
  have ⟨_, h₂⟩ := clash hτ.1 hτ.2
  rcases hσ : σ j with _ | (_ | _) <;> rcases hτ : τ j with _ | (_ | _) <;>
    rcases hυ : υ j with _ | (_ | _) <;> grind

/-- In dimension three, a nontrivial partition has a query duplicating at most
one fifth of its cells. -/
private theorem cheap_query (hp : IsPartition P) (hn : Fintype.card ι = 3) (hc : 1 < P.card) :
    ∃ i, 5 * (P.filter fun ρ => ρ i = none).card ≤ P.card := by
  classical
  by_cases h : ∃ i, ∀ ρ ∈ P, ρ i ≠ none
  · exact h.imp fun i hi => by simp [filter_eq_empty_iff.mpr hi]
  push Not at h
  have hfree (ρ) (hρ : ρ ∈ P) : ρ.free.card ≤ 1 := by
    grind [fixes_two hp hc h hρ, card_add_card_compl ρ.free, PartialAssignment.compl_free]
  have hedge := one_edge hp hn h (fun ρ hρ => fixes_two hp hc h hρ) hfree
  have hv := hp.volume
  rw [sum_congr rfl (g := fun ρ => ρ.free.card + 1) fun ρ hρ => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hfree ρ hρ) with he | he <;> simp [he],
    sum_add_distrib, show ∑ ρ ∈ P, ρ.free.card = 3 from by
      simp only [PartialAssignment.free, card_filter]
      rw [sum_comm]
      simp [hedge, hn], hn, sum_const, smul_eq_mul, mul_one] at hv
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  exact ⟨i, by simpa [hedge] using (by omega : 5 ≤ P.card)⟩

/-- Every partition on at most three coordinates can be identified with at most six
decision tree leaves per five cells. -/
public theorem IsPartition.exists_identifies_of_card_le_three (hp : IsPartition P)
    (hn : Fintype.card ι ≤ 3) : ∃ t, Identifies P t ∧ 5 * t.leafCount ≤ 6 * P.card := by
  classical
  have hs : SeparatesOn P univ := fun ρ hρ σ hσ hne =>
    (hp.conflict hρ hσ hne).imp fun i hi => ⟨mem_univ _, hi⟩
  obtain ⟨ρ, ⟨hρ, _⟩, _⟩ := hp (fun _ => false)
  suffices ∃ t, Reports P t ∧ 5 * t.leafCount ≤ 6 * P.card from
    this.imp fun t ⟨ht, hb⟩ =>
      ⟨fun x => (hp x).exists.elim fun σ ⟨hσ, ha⟩ => ht σ hσ x ha ▸ ⟨hσ, ha⟩, hb⟩
  by_cases hc : P.card ≤ 1
  · exact (report_one ⟨ρ, hρ⟩ hc).imp fun t ⟨ht, he⟩ => ⟨ht, by omega⟩
  by_cases h : Fintype.card ι ≤ 2
  · exact (report_two ⟨ρ, hρ⟩ hs (by simpa using h)).imp fun t ⟨ht, he⟩ => ⟨ht, by omega⟩
  obtain ⟨i, hi⟩ := cheap_query hp (by omega) (by omega)
  exact (join_branches i (P := P) fun b => report_two
    ((hp fun _ => b).exists.imp fun σ ⟨hσ, ha⟩ =>
      mem_filter.mpr ⟨hσ, fun e => by simpa using ha i _ e⟩)
    (hs.queryBranch i b) (by grind [card_erase_of_mem (mem_univ i), card_univ])).imp
    fun t ⟨ht, hc⟩ => ⟨ht, by omega⟩

omit [Fintype ι] in
/-- Each surviving cell requires a distinct leaf in the branch answering `b`. -/
private theorem card_queryBranch_le (hp : IsPartition P) (i : ι) (b : Bool)
    {t : DecisionTree ι (PartialAssignment ι)}
    (h : ∀ x, x i = b → t.eval x ∈ P ∧ (t.eval x).Agrees x) :
    (queryBranch P i b).card ≤ t.leafCount := by
  classical
  refine (card_le_card (t := ((queryBranch P i b).image (·.fill fun _ => b)).image t.eval)
    fun ρ hρ => mem_image.mpr ⟨_, mem_image.mpr ⟨ρ, hρ, rfl⟩,
      (hp _).unique (h _ ?_) ⟨(mem_filter.mp hρ).1, ρ.agrees_fill _⟩⟩).trans
    (t.card_image_eval_le_leafCount _)
  have hi := (mem_filter.mp hρ).2
  cases b <;> rcases he : ρ i with _ | (_ | _) <;> simp [he] at hi ⊢

/-- A perfect matching of the four-cube with two edges in each direction. -/
private def fourBitMatching : Finset (PartialAssignment (Fin 4)) :=
  {![none, some false, some false, some false], ![none, some true, some true, some true],
    ![some false, none, some false, some true], ![some true, none, some false, some true],
    ![some false, some true, none, some false], ![some true, some true, none, some false],
    ![some false, some false, some true, none], ![some true, some false, some true, none]}

/-- On four bits the first query can be forced to duplicate two of eight cells, exceeding
the factor of six leaves per five cells even for a nonsingular partition. -/
public theorem exists_four_bit_obstruction :
    ∃ P : Finset (PartialAssignment (Fin 4)), IsPartition P ∧ Nonsingular P ∧ P.card = 8 ∧
      ∀ t, Identifies P t → 10 ≤ t.leafCount := by
  have hp : IsPartition fourBitMatching := isPartition_iff_card_filter.mpr (by decide)
  have hc : ∀ i b, (queryBranch fourBitMatching i b).card = 5 := by decide
  refine ⟨fourBitMatching, hp,
    show ∀ i b, 2 ≤ (fourBitMatching.filter fun ρ => ρ i = some b).card from by decide,
    by decide, fun t ht => ?_⟩
  cases t with
  | leaf ρ =>
    exact absurd (hc 0 false ▸ card_queryBranch_le hp 0 false (t := .leaf ρ) fun x _ => ht x)
      (by simp [leafCount])
  | node i t₀ t₁ =>
    exact Nat.add_le_add
      (hc i false ▸ card_queryBranch_le hp i false fun x hx => by simpa [hx] using ht x)
      (hc i true ▸ card_queryBranch_le hp i true fun x hx => by simpa [hx] using ht x)

end Cslib.BitString.SubcubePartition
