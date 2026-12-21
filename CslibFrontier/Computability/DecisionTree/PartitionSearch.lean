/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.SubcubeSearch
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
import CslibFrontier.Computability.DecisionTree.ThreeBits
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.VariableBound

/-!
# Searching a partition near the variable bound

The first queries discard coordinates outside a set with search blocks. Each such
query can double the number of surviving rows. Inside that set a query either
splits the rows without duplication, or the family can already be identified
on at most three bits. The leaves of the resulting tree retain the original labels.

## Main results

* `IsPartition.exists_identifies_of_search_blocks` charges a factor of two for each
  coordinate outside the retained set.
* `IsPartition.exists_identifies_of_nonsingular` bounds this overhead by the slack
  in the variable bound. At equality the coefficient agrees with the exact optimum
  for selector trees.
-/

namespace Cslib.BitString.SubcubePartition

open Finset DecisionTree

variable {ι : Type*} {P Q : Finset (PartialAssignment ι)} {W U T : Finset ι}

/-- Every assignment of the free bits has a compatible row. -/
private def CoversOn (Q : Finset (PartialAssignment ι)) (W : Finset ι) : Prop :=
  ∀ x : ι → Bool, ∃ ρ ∈ Q, ∀ i ∈ W, ∀ b, ρ i = some b → x i = b

variable [DecidableEq ι]

private theorem CoversOn.queryBranch (h : CoversOn Q W) {i : ι} (hi : i ∈ W) (b : Bool) :
    CoversOn (queryBranch Q i b) (W.erase i) := fun x => by
  obtain ⟨ρ, hr, hx⟩ := h (Function.update x i b)
  exact ⟨ρ, mem_filter.mpr ⟨hr, fun he => by simpa using hx i hi (!b) he⟩,
    fun j hj c hc => by simpa [(mem_erase.mp hj).1] using hx j (mem_erase.mp hj).2 c hc⟩

omit [DecidableEq ι] in
private theorem projected_partition (hc : CoversOn Q W) (hT : T ⊆ W)
    (hs : SeparatesOn Q T) : IsPartition (patterns Q (T : Set ι)) := by
  classical
  let _ : DecidableEq (PartialAssignment (T : Set ι)) := Classical.decEq _
  intro x
  let y : ι → Bool := fun i => if h : i ∈ T then x ⟨i, h⟩ else false
  obtain ⟨ρ, hr, hy⟩ := hc y
  refine ⟨fun i => ρ i, ⟨mem_image.mpr ⟨ρ, hr, rfl⟩,
    fun i b hb => by simpa [y, i.property] using hy i.val (hT i.property) b hb⟩,
    fun τ ⟨ht, ht'⟩ => by_contra fun hne => ?_⟩
  obtain ⟨σ, hs', rfl⟩ := mem_image.mp ht
  obtain ⟨j, hj, hrj, hsj, hne'⟩ := hs ρ hr σ hs' fun h => hne (h ▸ rfl)
  cases ha : ρ j <;> cases hb : σ j <;> grind [hy j (hT hj), ht' ⟨j, hj⟩]

omit [DecidableEq ι] in
/-- A tree on the projected cube can recover the original row since the projection
distinguishes all the surviving cells. -/
private theorem search_projection (hc : CoversOn Q W)
    (hT : T ⊆ W) (ht : T.card ≤ 3) (hs : SeparatesOn Q T) :
    ∃ t : DecisionTree ι (PartialAssignment ι),
      (∀ ρ ∈ Q, ∀ x, ρ.Agrees x → t.eval x = ρ) ∧ 5 * t.leafCount ≤ 6 * Q.card := by
  classical
  let _ : DecidableEq (PartialAssignment (T : Set ι)) := Classical.decEq _
  have hp : IsPartition (patterns Q (T : Set ι)) := projected_partition hc hT hs
  obtain ⟨t, h, hb⟩ := hp.exists_identifies_of_card_le_three (by simpa using ht)
  refine ⟨(t.mapQueries Subtype.val).map
      fun τ => if hτ : τ ∈ patterns Q (T : Set ι) then (mem_image.mp hτ).choose else fun _ => none,
    fun ρ hr x ha => ?_, by simpa using hb.trans (Nat.mul_le_mul_left _ card_image_le)⟩
  have hm : (fun i : (T : Set ι) => ρ i) ∈ patterns Q (T : Set ι) := mem_image.mpr ⟨ρ, hr, rfl⟩
  obtain ⟨hgQ, hgf⟩ := (mem_image.mp hm).choose_spec
  rw [eval_map, eval_mapQueries, (hp (x ∘ Subtype.val)).unique (h _) ⟨hm, fun i => ha i.val⟩,
    dite_eq_left hm]
  exact by_contra fun hne =>
    (hs _ hgQ _ hr hne).elim fun j ⟨hj, _, _, hdiff⟩ => hdiff (congrFun hgf ⟨j, hj⟩)

private theorem split_cost {i : ι} (hi : i ∈ W) (h : i ∉ U ∨ ∀ ρ ∈ Q, ρ i ≠ none) :
    2 ^ (W.erase i \ U).card * ((queryBranch Q i false).card + (queryBranch Q i true).card) ≤
      2 ^ (W \ U).card * Q.card := by
  rcases h with h | h
  · rw [← card_erase_add_one (mem_sdiff.mpr ⟨hi, h⟩), ← erase_sdiff_comm, pow_succ,
      Nat.mul_assoc, two_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (card_filter_le ..) (card_filter_le ..))
  · rw [card_queryBranch_add_card_queryBranch, card_filter_eq_zero_iff.mpr h, add_zero]
    gcongr
    exact erase_subset i W

private theorem search_face (h : HasSearchBlocks P U)
    (hsub : Q ⊆ P) (hc : CoversOn Q W) (hs : SeparatesOn Q W) :
    ∃ t : DecisionTree ι (PartialAssignment ι),
      (∀ ρ ∈ Q, ∀ x, ρ.Agrees x → t.eval x = ρ) ∧
      5 * t.leafCount ≤ 6 * (2 ^ (W \ U).card * Q.card) := by
  induction W using Finset.eraseInduction generalizing Q with
  | _ W ih =>
    by_cases he : ∃ i ∈ W, i ∉ U ∨ ∀ ρ ∈ Q, ρ i ≠ none
    · obtain ⟨i, hi, ha⟩ := he
      choose t ht hb using fun b : Bool => ih i hi (Q := queryBranch Q i b)
        ((filter_subset _ _).trans hsub) (hc.queryBranch hi b) (hs.queryBranch i b)
      refine ⟨.node i (t false) (t true), fun ρ hr x hx => ?_,
        by grind [split_cost hi ha, hb false, hb true, leafCount]⟩
      cases hi' : x i <;> simpa [hi'] using
        ht (x i) ρ (mem_filter.mpr ⟨hr, fun he => by simpa using hx i _ he⟩) x hx
    have hW : W ⊆ U := fun i hi => by_contra fun hni => he ⟨i, hi, .inl hni⟩
    obtain ⟨T, hT, ht, hsT⟩ := (h.split_or_three hsub hW hs).resolve_left
      fun ⟨i, hi, hi'⟩ => he ⟨i, hi, .inr hi'⟩
    simpa [sdiff_eq_empty_iff_subset.mpr hW] using search_projection hc hT ht hsT

omit [DecidableEq ι] in
/-- Coordinates outside the search blocks cost at most a factor of two each.
No nonsingularity hypothesis is needed once the blocks are given. -/
public theorem IsPartition.exists_identifies_of_search_blocks [Fintype ι] (hp : IsPartition P)
    (h : HasSearchBlocks P U) :
    ∃ t, Identifies P t ∧ 5 * t.leafCount ≤ 6 * (2 ^ (Fintype.card ι - U.card) * P.card) := by
  classical
  exact (search_face h Subset.rfl
    (fun x => (hp x).exists.imp fun ρ ⟨hr, ha⟩ => ⟨hr, fun i _ => ha i⟩)
    (fun ρ hr σ hs hne => (hp.conflict hr hs hne).imp fun i hi => ⟨mem_univ _, hi⟩)).imp
    fun t ⟨ht, hb⟩ => ⟨fun x => (hp x).exists.elim fun ρ ⟨hr, ha⟩ => ht ρ hr x ha ▸ ⟨hr, ha⟩,
      by simpa [card_sdiff_of_subset (subset_univ _)] using hb⟩

omit [DecidableEq ι] in
/-- A nonsingular partition of deficiency `k` in dimension `n` can be searched
with at most `(6/5) * 2^s` leaves per cell, where `s = 4k - 5 - n` is truncated at zero. -/
public theorem IsPartition.exists_identifies_of_nonsingular [Fintype ι] (hp : IsPartition P)
    (hs : Nonsingular P) :
    ∃ t, Identifies P t ∧
      5 * t.leafCount ≤ 6 * (2 ^ (4 * P.card - (5 * Fintype.card ι + 5)) * P.card) := by
  obtain ⟨_, hu, h⟩ := hp.exists_search_blocks hs
  obtain ⟨t, ht, hb⟩ := hp.exists_identifies_of_search_blocks h
  exact ⟨t, ht, hb.trans (by gcongr)⟩

end Cslib.BitString.SubcubePartition
