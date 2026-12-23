/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Schedule
public import CslibFrontier.Algorithms.Lean.Sort.Cole.Ranks

/-!
# Sorted samples on Cole's merge tree

Each stage merges the previous stage's two child samples. This semantic
description keeps an array after it becomes complete. An implementation
can discard it after its last sample is consumed.

## Main results

* `MergeTree.up_full` shows that every subtree has all its keys
  by stage `3 * height`, logarithmic in its number of leaves.
* `MergeTree.send_density` bounds the size of each interval in the next transmitted
  sample by twice its old size plus four.
-/

public section

namespace Cslib.Algorithms.Cole

open Finset (orderedRank orderedRank_le_card)

variable {α : Type*} [LinearOrder α] {height : ℕ}

/-- A complete binary merge tree with one item per leaf. -/
inductive MergeTree (α : Type*) : ℕ → Type _ where
  /-- The initial sorted array at a leaf. -/
  | leaf (key : α) : MergeTree α 0
  /-- The sorted array at a parent comes from its two children. -/
  | node {h : ℕ} (left right : MergeTree α h) : MergeTree α (h + 1)

/-- All keys below a node. -/
@[expose] def MergeTree.keys : {h : ℕ} → MergeTree α h → Finset α
  | _, .leaf key => {key}
  | _, .node left right => left.keys ∪ right.keys

/-- Each key identifies a unique leaf. Duplicate input values can use the
original slot as a tie breaker. -/
@[expose] def MergeTree.Distinct : {h : ℕ} → MergeTree α h → Prop
  | _, .leaf _ => True
  | _, .node left right => left.Distinct ∧ right.Distinct ∧ Disjoint left.keys right.keys

/-- The stage array, viewed as a set ordered by its keys. -/
@[expose] def MergeTree.up : {h : ℕ} → MergeTree α h → ℕ → Finset α
  | _, .leaf key, _ => {key}
  | _, .node _ _, 0 => ∅
  | _, @MergeTree.node _ h left right, stage + 1 =>
    sample (left.up stage) (stride h stage) (stride_pos h stage) ∪
      sample (right.up stage) (stride h stage) (stride_pos h stage)
termination_by structural _ tree _ => tree

/-- The array sent to a parent in the current stage. -/
@[expose] def MergeTree.send (tree : MergeTree α height) (stage : ℕ) : Finset α :=
  sample (tree.up stage) (stride height stage) (stride_pos height stage)

theorem MergeTree.up_subset (tree : MergeTree α height) (stage : ℕ) :
    tree.up stage ⊆ tree.keys := by
  induction tree generalizing stage with
  | leaf _ => exact fun _ => id
  | node left right leftSubset rightSubset =>
    cases stage with
    | zero => exact Finset.empty_subset _
    | succ s =>
      exact Finset.union_subset_union ((sample_subset _ _ _).trans (leftSubset s))
        ((sample_subset _ _ _).trans (rightSubset s))

theorem MergeTree.send_subset (tree : MergeTree α height) (stage : ℕ) :
    tree.send stage ⊆ tree.keys :=
  (sample_subset _ _ _).trans (tree.up_subset stage)

/-- The exact lengths of both working arrays are independent of the keys. -/
theorem MergeTree.up_card (tree : MergeTree α height) (distinct : tree.Distinct) (stage : ℕ) :
    (tree.up stage).card = upCount height stage := by
  induction tree generalizing stage with
  | leaf key =>
    change ({key} : Finset α).card = upCount 0 stage
    simp [upCount]
  | @node h left right leftCard rightCard =>
    obtain ⟨hl, hr, separate⟩ := distinct
    cases stage with
    | zero =>
      simp [up, upCount, show ¬ 3 * (h + 1) ≤ 0 by omega]
    | succ s =>
      change (left.send s ∪ right.send s).card = upCount (h + 1) (s + 1)
      rw [Finset.card_union_of_disjoint (separate.mono (left.send_subset s) (right.send_subset s)),
        upCount_succ_height]
      simp only [send, sample_card, leftCard hl, rightCard hr, sampleCount, Nat.two_mul]

theorem MergeTree.send_card (tree : MergeTree α height) (distinct : tree.Distinct) (stage : ℕ) :
    (tree.send stage).card = sampleCount height stage := by
  rw [send, sample_card, tree.up_card distinct, sampleCount]

/-- Every leaf key is present by the final stage, even if several leaves share a key. -/
theorem MergeTree.up_full (tree : MergeTree α height)
    {stage : ℕ} (done : 3 * height ≤ stage) : tree.up stage = tree.keys := by
  induction tree generalizing stage with
  | leaf _ => rfl
  | @node h left right ihl ihr =>
    cases stage with
    | zero => omega
    | succ s =>
      have all (t : MergeTree α h) : t.send s = t.up s := by
        apply Finset.eq_of_subset_of_card_le (sample_subset _ _ _)
        rw [sample_card, show stride h s = 1 by simp [stride, show 3 * h + 2 ≤ s by omega],
          Nat.div_one]
      change left.send s ∪ right.send s = left.keys ∪ right.keys
      rw [all, all, ihl (by omega), ihr (by omega)]

private theorem sample_density_half (entries : Finset α) {d : ℕ} (pos : 0 < d) :
    HasDensity (sample entries (2 * d) (by omega)) (sample entries d pos) := by
  intro low high ordered
  have coarse := (intervalCount_sample entries (2 * d) (by omega) ordered).2
  have fine := (intervalCount_sample entries d pos ordered).1
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_assoc 2 d] at coarse
  rw [Nat.mul_add, Nat.mul_left_comm d 2, Nat.mul_comm d 4]
  omega

/-- The finite search windows used by the CREW merge remain bounded across
the entire pipeline, including the transition to complete arrays. -/
theorem MergeTree.send_density (tree : MergeTree α height) (distinct : tree.Distinct)
    (stage : ℕ) : HasDensity (tree.send stage) (tree.send (stage + 1)) := by
  induction tree generalizing stage with
  | leaf key =>
    intro low high _
    have card : ((MergeTree.leaf key).send (stage + 1)).card ≤ 1 := by
      rw [MergeTree.send, sample_card, up, Finset.card_singleton]
      exact Nat.div_le_self _ _
    have small := (orderedRank_le_card _ high).trans card
    exact (Nat.sub_le _ _).trans (small.trans (by omega))
  | @node h left right leftDensity rightDensity =>
    let tree := MergeTree.node left right
    have hl := distinct.1
    have hr := distinct.2.1
    have sep := distinct.2.2
    change HasDensity (tree.send stage) (tree.send (stage + 1))
    by_cases complete : 3 * (h + 1) ≤ stage
    · have next : 3 * (h + 1) ≤ stage + 1 := by omega
      rw [send, send, tree.up_full complete, tree.up_full next]
      by_cases last : 3 * (h + 1) + 2 ≤ stage
      · have after : 3 * (h + 1) + 2 ≤ stage + 1 := by omega
        simp only [stride, ite_eq_left last, ite_eq_left after]
        intro low high _
        omega
      · by_cases middle : 3 * (h + 1) + 1 ≤ stage
        · have after : 3 * (h + 1) + 2 ≤ stage + 1 := by omega
          simpa only [stride, ite_eq_right last, ite_eq_left middle, ite_eq_left after] using
            sample_density_half tree.keys (d := 1) (by decide)
        · have notAfter : ¬3 * (h + 1) + 2 ≤ stage + 1 := by omega
          have middleAfter : 3 * (h + 1) + 1 ≤ stage + 1 := by omega
          simpa only [stride, ite_eq_right last, ite_eq_right middle, ite_eq_right notAfter,
            ite_eq_left middleAfter] using
            sample_density_half tree.keys (d := 2) (by decide)
    · cases stage with
      | zero =>
        have empty : (tree.send 1).card = 0 := by
          simp only [tree.send_card distinct, sampleCount, upCount, stride]
          have hfull : ¬3 * (h + 1) ≤ 1 := by omega
          have hstart : ¬2 * (h + 1) < 1 := by omega
          simp only [hfull, hstart, ite_false, Nat.zero_div]
        intro low high _
        have small : orderedRank (tree.send 1) high ≤ 0 :=
          (orderedRank_le_card _ high).trans empty.le
        exact (Nat.sub_le _ _).trans (small.trans (Nat.zero_le _))
      | succ s =>
        let l := left.send s
        let r := right.send s
        let nextL := left.send (s + 1)
        let nextR := right.send (s + 1)
        have distinctOld := sep.mono (left.send_subset s) (right.send_subset s)
        have distinctNew := sep.mono (left.send_subset (s + 1)) (right.send_subset (s + 1))
        have strideOld : stride (h + 1) (s + 1) = 4 := by
          simp only [stride, ite_eq_right (show ¬3 * (h + 1) + 2 ≤ s + 1 by omega),
            ite_eq_right (show ¬3 * (h + 1) + 1 ≤ s + 1 by omega)]
        have strideNew : stride (h + 1) (s + 1 + 1) = 4 := by
          simp only [stride, ite_eq_right (show ¬3 * (h + 1) + 2 ≤ s + 1 + 1 by omega),
            ite_eq_right (show ¬3 * (h + 1) + 1 ≤ s + 1 + 1 by omega)]
        change HasDensity (sample (l ∪ r) (stride (h + 1) (s + 1)) _)
          (sample (nextL ∪ nextR) (stride (h + 1) (s + 1 + 1)) _)
        simpa only [strideOld, strideNew] using
          density_merge_sample distinctOld distinctNew (leftDensity hl s) (rightDensity hr s)

/-- Every first-generation send array is empty, including at the leaves. -/
theorem MergeTree.send_initial (tree : MergeTree α height) : tree.send 0 = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [MergeTree.send, sample_card]
  cases tree <;> simp [MergeTree.up, stride]

/-- Build a complete tree from a consecutive interval of leaf indices. -/
@[expose] def MergeTree.ofInterval (key : ℕ → α) (start : ℕ) :
    (height : ℕ) → MergeTree α height
  | 0 => .leaf (key start)
  | h + 1 => .node (ofInterval key start h) (ofInterval key (start + 2 ^ h) h)

theorem MergeTree.mem_keys_ofInterval (key : ℕ → α) (start height : ℕ) {x : α} :
    x ∈ (ofInterval key start height).keys ↔
      ∃ j, start ≤ j ∧ j < start + 2 ^ height ∧ key j = x := by
  induction height generalizing start with
  | zero =>
    simp only [ofInterval, keys, Finset.mem_singleton, Nat.pow_zero]
    constructor
    · rintro rfl
      exact ⟨start, le_rfl, Nat.lt_succ_self _, rfl⟩
    · rintro ⟨j, lower, upper, same⟩
      have eq : j = start := by omega
      exact eq ▸ same.symm
  | succ h ih =>
    simp only [ofInterval, keys, Finset.mem_union, ih, Nat.pow_succ, Nat.mul_two]
    constructor
    · rintro (⟨j, lo, hi, rfl⟩ | ⟨j, lo, hi, rfl⟩)
      · exact ⟨j, lo, by omega, rfl⟩
      · exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, lo, hi, rfl⟩
      by_cases low : j < start + 2 ^ h
      · exact Or.inl ⟨j, lo, low, rfl⟩
      · exact Or.inr ⟨j, Nat.le_of_not_gt low, by omega, rfl⟩

theorem MergeTree.distinct_ofInterval (key : ℕ → α) (start height : ℕ)
    (unique : Set.InjOn key (Set.Ico start (start + 2 ^ height))) :
    (ofInterval key start height).Distinct := by
  induction height generalizing start with
  | zero => trivial
  | succ h ih =>
    change (ofInterval key start h).Distinct ∧
      (ofInterval key (start + 2 ^ h) h).Distinct ∧
      Disjoint (ofInterval key start h).keys (ofInterval key (start + 2 ^ h) h).keys
    simp only [Nat.pow_succ, Nat.mul_two] at unique
    refine ⟨ih _ ?_, ih _ ?_, Finset.disjoint_left.mpr ?_⟩
    · apply unique.mono
      intro j hmem
      exact ⟨hmem.1, hmem.2.trans_le (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    · apply unique.mono
      intro j hmem
      exact ⟨(Nat.le_add_right _ _).trans hmem.1, by simpa only [Nat.add_assoc] using hmem.2⟩
    · intro x left right
      obtain ⟨i, ilo, ihi, eqi⟩ := (mem_keys_ofInterval key start h).mp left
      obtain ⟨j, jlo, jhi, eqj⟩ := (mem_keys_ofInterval key (start + 2 ^ h) h).mp right
      have eq := unique ⟨ilo, by omega⟩ ⟨by omega, by omega⟩ (eqi.trans eqj.symm)
      omega

end Cslib.Algorithms.Cole
