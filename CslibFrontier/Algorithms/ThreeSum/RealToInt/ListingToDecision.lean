/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.ThreeSets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Ring

/-!
# Listing-to-Decision Query Components for Three-Set Integer 3SUM (§5.1)

This module formalizes supporting constructive oracle-query and exponent-identity steps after
Section 5.1 (Lemma 5.2, p. 25; input conventions §2.2, p. 9) of [FischerPolakSchmidt2026],
listing up to `T` solutions of canonical three-set Integer 3SUM
(`Cslib.Algorithms.ThreeSum.HasThreeSetSolution`) via queries to a correctness-specified Boolean
decision oracle on blocks of size `≤ ⌈n / (⌊√T⌋ + 1)⌉ + 1` using canonical
`Cslib.Algorithms.ThreeSum.ThreeSets (Finset ℤ)` boxes (no comparison-addition or Word-RAM machine
running time is asserted here):

1. **Sorted block partitioning & 3D diagonal antichain (`card_feasibleBlockTriples_le`):**
   partitioning sorted integer sets `A, B, C` into `k` consecutive blocks yields at most
   `3 * k ^ 2` feasible block triples whose min-sums are `≤ 0` and max-sums are `≥ 0`.
2. **Binary halving rounds (`halveIntSet`, `halveBoxStep`, `halveRound`, `runHalvingRounds`):**
   maintaining the disjoint-box invariant `BoxListInv` truncated to `T` surviving boxes, each
   round halves the `first`-set width while recording every oracle query subinstance (at most
   `2 * T` queries per round, every queried set of size `≤ blkSize`; `halveRound_preserves`,
   `runHalvingRounds_preserves`).
3. **Constructive listing-to-decision procedure (`listThreeSumBoxes`, `listThreeSumOut`,
   `listing_to_decision_spec`, `listing_to_decision_exponent`):** runs `⌈log₂ blkSize⌉` halving
   rounds from the oracle-filtered feasible block cover to produce pairwise-disjoint nonempty
   singleton-width (`#b.first ≤ 1`) surviving boxes whose union `listThreeSumOut` contains at
   least `min T #solutions` valid triples, using at most
   `3 * (Nat.sqrt T + 1) ^ 2 + 2 * T * Nat.clog 2 blkSize` recorded oracle queries, every query
   on sets of size `≤ blkSize`.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.threeSetSols`: all zero-sum triples in a
  `ThreeSets (Finset ℤ)` box.
* `Cslib.Algorithms.ThreeSum.RealToInt.sortedBlock`: consecutive sorted block of `S : Finset ℤ`.
* `Cslib.Algorithms.ThreeSum.RealToInt.feasibleBlockTriples`: min/max-feasible block triples.
* `Cslib.Algorithms.ThreeSum.RealToInt.halveIntSet`,
  `Cslib.Algorithms.ThreeSum.RealToInt.halveBoxStep`,
  `Cslib.Algorithms.ThreeSum.RealToInt.halveRound`,
  `Cslib.Algorithms.ThreeSum.RealToInt.runHalvingRounds`: binary-halving oracle rounds with
  recorded query transcripts.
* `Cslib.Algorithms.ThreeSum.RealToInt.BoxListInv`: disjoint-box round invariant.
* `Cslib.Algorithms.ThreeSum.RealToInt.listThreeSumBoxes`,
  `Cslib.Algorithms.ThreeSum.RealToInt.listThreeSumOut`: explicit Lemma 5.2 listing procedure and
  listed solution set.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.card_feasibleBlockTriples_le`: `≤ 3 * k ^ 2` feasible
  block triples.
* `Cslib.Algorithms.ThreeSum.RealToInt.halveBoxStep_spec`,
  `Cslib.Algorithms.ThreeSum.RealToInt.halveRound_preserves`,
  `Cslib.Algorithms.ThreeSum.RealToInt.runHalvingRounds_preserves`: round invariant, query count,
  and query-size bounds.
* `Cslib.Algorithms.ThreeSum.RealToInt.listing_to_decision_spec`,
  `Cslib.Algorithms.ThreeSum.RealToInt.listing_to_decision_exponent`: constructive Lemma 5.2
  listing-to-decision correctness, singleton-width guarantee, query-count/size bounds, and
  real-exponent identity.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §5.1 (Lemma 5.2, p. 25).
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset Cslib.Algorithms.ThreeSum

/-! ### Sorted Blocks and the 3D Diagonal Antichain -/

/-- All zero-sum triples `(a, b, c) ∈ box.first × box.second × box.third`. -/
@[expose] def threeSetSols (box : ThreeSets (Finset ℤ)) : Finset (ℤ × ℤ × ℤ) :=
  (box.first ×ˢ box.second ×ˢ box.third).filter fun (a, b, c) => a + b + c = 0

/-- A `ThreeSets (Finset ℤ)` box has nonempty solution set iff its sets satisfy
`HasThreeSetSolution`. -/
private theorem threeSetSols_nonempty_iff (box : ThreeSets (Finset ℤ)) :
    (threeSetSols box).Nonempty ↔ HasThreeSetSolution box.first box.second box.third := by
  constructor
  · rintro ⟨⟨a, b, c⟩, h⟩
    obtain ⟨hmem, hsum⟩ := mem_filter.mp h
    obtain ⟨ha, hbc⟩ := mem_product.mp hmem
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    exact ⟨a, ha, b, hb, c, hc, hsum⟩
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    exact ⟨(a, b, c), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, hsum⟩⟩

/-- The `i`-th consecutive sorted block of size at most `blkSize` from `S : Finset ℤ`. -/
@[expose] def sortedBlock (S : Finset ℤ) (blkSize i : ℕ) : Finset ℤ :=
  (((S.sort (· ≤ ·)).drop (i * blkSize)).take blkSize).toFinset

/-- Every sorted block is a subset of `S`. -/
private theorem sortedBlock_subset (S : Finset ℤ) (blkSize i : ℕ) :
    sortedBlock S blkSize i ⊆ S := fun _ hx =>
  (Finset.mem_sort (· ≤ ·)).mp
    (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hx)))

/-- Every sorted block has cardinality at most `blkSize`. -/
private theorem card_sortedBlock_le (S : Finset ℤ) (blkSize i : ℕ) :
    #(sortedBlock S blkSize i) ≤ blkSize := by
  unfold sortedBlock
  exact (List.toFinset_card_le _).trans (by simp [List.length_take])

/-- Elements of an earlier sorted block are strictly smaller than elements of a later block. -/
private theorem sortedBlock_lt_of_lt {S : Finset ℤ} {blkSize i₁ i₂ : ℕ} (hi : i₁ < i₂)
    {x y : ℤ} (hx : x ∈ sortedBlock S blkSize i₁) (hy : y ∈ sortedBlock S blkSize i₂) :
    x < y := by
  set L := S.sort (· ≤ ·)
  change x ∈ ((L.drop (i₁ * blkSize)).take blkSize).toFinset at hx
  change y ∈ ((L.drop (i₂ * blkSize)).take blkSize).toFinset at hy
  have hsort : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : L.Nodup := S.sort_nodup (· ≤ ·)
  obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
  rw [List.length_take, List.length_drop] at hp_lt hq_lt
  rw [List.getElem_take, List.getElem_drop] at hp_eq hq_eq
  have hp_b : p < blkSize := lt_of_lt_of_le hp_lt (min_le_left _ _)
  have hp_len : i₁ * blkSize + p < L.length := by
    have := lt_of_lt_of_le hp_lt (min_le_right _ _); omega
  have hq_len : i₂ * blkSize + q < L.length := by
    have := lt_of_lt_of_le hq_lt (min_le_right _ _); omega
  have hidx_lt : i₁ * blkSize + p < i₂ * blkSize + q := by
    have hmul : (i₁ + 1) * blkSize ≤ i₂ * blkSize := Nat.mul_le_mul_right blkSize hi
    rw [add_mul, one_mul] at hmul; omega
  have hle : L[i₁ * blkSize + p]'hp_len ≤ L[i₂ * blkSize + q]'hq_len :=
    List.pairwise_iff_getElem.mp hsort _ _ hp_len hq_len hidx_lt
  have hne : L[i₁ * blkSize + p]'hp_len ≠ L[i₂ * blkSize + q]'hq_len := fun heq => by
    have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  rw [← hp_eq, ← hq_eq]
  exact lt_of_le_of_ne hle hne

/-- Distinct sorted blocks of the same set are disjoint. -/
private theorem sortedBlock_disjoint {S : Finset ℤ} {blkSize i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (sortedBlock S blkSize i₁) (sortedBlock S blkSize i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (sortedBlock_lt_of_lt hlt hx₁ hx₂).ne rfl
  · exact (sortedBlock_lt_of_lt hgt hx₂ hx₁).ne rfl

/-- When `#S ≤ k * blkSize` and `1 ≤ blkSize`, every element of `S` lies in some sorted block
`i : Fin k`. -/
private theorem exists_sortedBlock_of_mem {S : Finset ℤ} {k blkSize : ℕ} (hblk : 1 ≤ blkSize)
    (hS : #S ≤ k * blkSize) {x : ℤ} (hx : x ∈ S) :
    ∃ i : Fin k, x ∈ sortedBlock S blkSize i.val := by
  set L := S.sort (· ≤ ·)
  have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hx
  have hidx_lt : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hxL
  have hlen : L.length = #S := Finset.length_sort (· ≤ ·)
  have hq_lt : L.idxOf x / blkSize < k :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  refine ⟨⟨L.idxOf x / blkSize, hq_lt⟩, List.mem_toFinset.mpr ?_⟩
  have hrem_lt :
      L.idxOf x % blkSize < ((L.drop (L.idxOf x / blkSize * blkSize)).take blkSize).length := by
    rw [List.length_take, List.length_drop]
    have hdiv := Nat.div_add_mod (L.idxOf x) blkSize
    have hmod := Nat.mod_lt (L.idxOf x) (by omega : 0 < blkSize)
    rw [mul_comm] at hdiv
    exact lt_min hmod (by omega)
  have hget : ((L.drop (L.idxOf x / blkSize * blkSize)).take blkSize)[L.idxOf x % blkSize]'hrem_lt =
      x := by
    rw [List.getElem_take, List.getElem_drop]
    have hdiv : L.idxOf x / blkSize * blkSize + L.idxOf x % blkSize = L.idxOf x := by
      rw [mul_comm]; exact Nat.div_add_mod (L.idxOf x) blkSize
    simp only [hdiv, List.getElem_idxOf]
  change x ∈ (L.drop (L.idxOf x / blkSize * blkSize)).take blkSize
  exact List.mem_iff_getElem.mpr ⟨L.idxOf x % blkSize, hrem_lt, hget⟩

/-- Feasible block triples `(i, j, ℓ)` whose block min-sums are `≤ 0` and max-sums are `≥ 0`
([FischerPolakSchmidt2026], Lemma 5.2, p. 25). -/
@[expose] def feasibleBlockTriples (A B C : Finset ℤ) (k blkSize : ℕ) :
    Finset (Fin k × Fin k × Fin k) :=
  Finset.univ.filter fun (i, j, ℓ) =>
    ∃ (hA : (sortedBlock A blkSize i.val).Nonempty)
      (hB : (sortedBlock B blkSize j.val).Nonempty)
      (hC : (sortedBlock C blkSize ℓ.val).Nonempty),
      (sortedBlock A blkSize i.val).min' hA + (sortedBlock B blkSize j.val).min' hB +
        (sortedBlock C blkSize ℓ.val).min' hC ≤ 0 ∧
      0 ≤ (sortedBlock A blkSize i.val).max' hA + (sortedBlock B blkSize j.val).max' hB +
        (sortedBlock C blkSize ℓ.val).max' hC

/-- **3D diagonal antichain bound** ([FischerPolakSchmidt2026], Lemma 5.2, p. 25):
at most `3 * k ^ 2` block triples `(i, j, ℓ) ∈ (Fin k) ^ 3` are feasible. -/
theorem card_feasibleBlockTriples_le (A B C : Finset ℤ) (k blkSize : ℕ) :
    #(feasibleBlockTriples A B C k blkSize) ≤ 3 * k ^ 2 := by
  let proj (t : Fin k × Fin k × Fin k) : Fin k × Fin k × Fin k :=
    let m := min t.1.val (min t.2.1.val t.2.2.val)
    (⟨t.1.val - m, by omega⟩, ⟨t.2.1.val - m, by omega⟩, ⟨t.2.2.val - m, by omega⟩)
  set Faces := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun (i, j, ℓ) =>
    i.val = 0 ∨ j.val = 0 ∨ ℓ.val = 0
  have hmaps : ∀ t ∈ feasibleBlockTriples A B C k blkSize, proj t ∈ Faces := fun t _ =>
    mem_filter.mpr ⟨mem_univ _, by dsimp only [proj]; omega⟩
  have hinj : Set.InjOn proj (feasibleBlockTriples A B C k blkSize) := by
    rintro ⟨i₁, j₁, l₁⟩ h₁ ⟨i₂, j₂, l₂⟩ h₂ heq
    simp only [proj, Prod.mk.injEq, Fin.mk.injEq] at heq
    set m₁ := min i₁.val (min j₁.val l₁.val)
    set m₂ := min i₂.val (min j₂.val l₂.val)
    obtain ⟨h1e, h2e, h3e⟩ :
        i₁.val - m₁ = i₂.val - m₂ ∧ j₁.val - m₁ = j₂.val - m₂ ∧ l₁.val - m₁ = l₂.val - m₂ := heq
    have contra : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : Fin k),
        a₁.val < a₂.val → b₁.val < b₂.val → c₁.val < c₂.val →
        (a₁, b₁, c₁) ∈ feasibleBlockTriples A B C k blkSize →
        (a₂, b₂, c₂) ∈ feasibleBlockTriples A B C k blkSize → False := by
      intro a₁ b₁ c₁ a₂ b₂ c₂ ha hb hc hfa hfb
      obtain ⟨hA1, hB1, hC1, -, hmax1⟩ := (mem_filter.mp hfa).2
      obtain ⟨hA2, hB2, hC2, hmin2, -⟩ := (mem_filter.mp hfb).2
      have h1 := sortedBlock_lt_of_lt ha (max'_mem _ hA1) (min'_mem _ hA2)
      have h2 := sortedBlock_lt_of_lt hb (max'_mem _ hB1) (min'_mem _ hB2)
      have h3 := sortedBlock_lt_of_lt hc (max'_mem _ hC1) (min'_mem _ hC2)
      omega
    have hm1 : m₁ ≤ i₁.val ∧ m₁ ≤ j₁.val ∧ m₁ ≤ l₁.val :=
      ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hm2 : m₂ ≤ i₂.val ∧ m₂ ≤ j₂.val ∧ m₂ ≤ l₂.val :=
      ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    rcases lt_trichotomy m₁ m₂ with hlt | hmeq | hgt
    · exact False.elim (contra i₁ j₁ l₁ i₂ j₂ l₂ (by omega) (by omega) (by omega) h₁ h₂)
    · have hi : i₁.val = i₂.val := by omega
      have hj : j₁.val = j₂.val := by omega
      have hl : l₁.val = l₂.val := by omega
      exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hl))
    · exact False.elim (contra i₂ j₂ l₂ i₁ j₁ l₁ (by omega) (by omega) (by omega) h₂ h₁)
  have hFaces : #Faces ≤ 3 * k ^ 2 := by
    have hface : ∀ (p : Fin k × Fin k × Fin k → Fin k)
        (drop : Fin k × Fin k × Fin k → Fin k × Fin k),
        (∀ x y, p x = p y → drop x = drop y → x = y) →
        #((Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun t => (p t).val = 0) ≤ k ^ 2 :=
      fun p drop hinjF => (Finset.card_le_card_of_injOn drop (fun _ _ => mem_univ _)
        fun _ hx _ hy hd => hinjF _ _
          (Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) hd).trans (by simp [sq])
    set F1 := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun (i, _, _) => i.val = 0
    set F2 := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun (_, j, _) => j.val = 0
    set F3 := (Finset.univ : Finset (Fin k × Fin k × Fin k)).filter fun (_, _, ℓ) => ℓ.val = 0
    have hsub : Faces ⊆ F1 ∪ F2 ∪ F3 := fun ⟨i, j, ℓ⟩ h => by
      rcases (mem_filter.mp h).2 with h1 | h2 | h3
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h3⟩)
    have hF1 : #F1 ≤ k ^ 2 := hface (fun t => t.1) (fun t => (t.2.1, t.2.2))
      (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 => by cases h1; cases h2; rfl)
    have hF2 : #F2 ≤ k ^ 2 := hface (fun t => t.2.1) (fun t => (t.1, t.2.2))
      (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 => by cases h1; cases h2; rfl)
    have hF3 : #F3 ≤ k ^ 2 := hface (fun t => t.2.2) (fun t => (t.1, t.2.1))
      (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 => by cases h1; cases h2; rfl)
    have hu : #Faces ≤ #F1 + #F2 + #F3 := by finset_card
    omega
  exact (Finset.card_le_card_of_injOn proj hmaps hinj).trans hFaces

/-! ### Binary Halving Rounds with Explicit Query Transcripts -/

/-- Split a finite integer set `X` into two disjoint sorted halves of size `≤ (#X + 1) / 2`. -/
@[expose] def halveIntSet (X : Finset ℤ) : Finset ℤ × Finset ℤ :=
  let L := X.sort (· ≤ ·)
  ((L.take (#X / 2)).toFinset, (L.drop (#X / 2)).toFinset)

/-- `halveIntSet X` partitions `X` into two disjoint subsets of size at most `(#X + 1) / 2`. -/
private theorem halveIntSet_spec (X : Finset ℤ) :
    Disjoint (halveIntSet X).1 (halveIntSet X).2 ∧
    (halveIntSet X).1 ∪ (halveIntSet X).2 = X ∧
    #(halveIntSet X).1 ≤ (#X + 1) / 2 ∧
    #(halveIntSet X).2 ≤ (#X + 1) / 2 := by
  set L := X.sort (· ≤ ·)
  have hlen : L.length = #X := Finset.length_sort (· ≤ ·)
  have hnd : L.Nodup := X.sort_nodup (· ≤ ·)
  have hcat : L.take (#X / 2) ++ L.drop (#X / 2) = L := List.take_append_drop _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hnd_app : (L.take (#X / 2) ++ L.drop (#X / 2)).Nodup := by rwa [hcat]
    exact (List.nodup_append.mp hnd_app).2.2 x (List.mem_toFinset.mp hx1)
      x (List.mem_toFinset.mp hx2) rfl
  · ext x
    change x ∈ (L.take (#X / 2)).toFinset ∪ (L.drop (#X / 2)).toFinset ↔ x ∈ X
    rw [mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append, hcat, Finset.mem_sort]
  · exact (List.toFinset_card_le _).trans (by rw [List.length_take, hlen]; omega)
  · exact (List.toFinset_card_le _).trans (by rw [List.length_drop, hlen]; omega)

/-- Single-box binary-halving step using a `HasThreeSetSolution` decision oracle, returning
`(survivingBoxes, queriedBoxes)`. -/
@[expose] def halveBoxStep (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool)
    (b : ThreeSets (Finset ℤ)) : List (ThreeSets (Finset ℤ)) × List (ThreeSets (Finset ℤ)) :=
  if #b.first ≤ 1 then ([b], [])
  else
    let h := halveIntSet b.first
    let b1 : ThreeSets (Finset ℤ) := ⟨h.1, b.second, b.third⟩
    let b2 : ThreeSets (Finset ℤ) := ⟨h.2, b.second, b.third⟩
    ((if oracle b1.first b1.second b1.third then [b1] else []) ++
      (if oracle b2.first b2.second b2.third then [b2] else []),
      [b1, b2])

/-- Single binary-halving round over active boxes using a `HasThreeSetSolution` decision oracle,
returning surviving boxes (truncated to at most `T`) together with the complete list of oracle
subinstances queried in this round. -/
@[expose] def halveRound (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (T : ℕ)
    (boxes : List (ThreeSets (Finset ℤ))) :
    List (ThreeSets (Finset ℤ)) × List (ThreeSets (Finset ℤ)) :=
  let pairs := boxes.map (halveBoxStep oracle)
  ((pairs.flatMap Prod.fst).take T, pairs.flatMap Prod.snd)

/-- Iterate `r` binary-halving rounds and concatenate all recorded oracle queries. -/
@[expose] def runHalvingRounds (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (T : ℕ) :
    ℕ → List (ThreeSets (Finset ℤ)) →
      List (ThreeSets (Finset ℤ)) × List (ThreeSets (Finset ℤ))
  | 0, boxes => (boxes, [])
  | r + 1, boxes =>
    let res1 := halveRound oracle T boxes
    let res2 := runHalvingRounds oracle T r res1.1
    (res2.1, res1.2 ++ res2.2)

/-- Invariant carried across binary-halving rounds in Lemma 5.2. -/
@[expose] def BoxListInv (totalSols : Finset (ℤ × ℤ × ℤ)) (T width blkSize : ℕ)
    (boxes : List (ThreeSets (Finset ℤ))) : Prop :=
  boxes.length ≤ T ∧
  boxes.Pairwise (fun b₁ b₂ => Disjoint (threeSetSols b₁) (threeSetSols b₂)) ∧
  (∀ b ∈ boxes, threeSetSols b ⊆ totalSols ∧ (threeSetSols b).Nonempty ∧
    #b.first ≤ width ∧ #b.second ≤ blkSize ∧ #b.third ≤ blkSize) ∧
  min T #totalSols ≤ (boxes.map fun b => #(threeSetSols b)).sum

/-- Specification of a single-box binary-halving step `halveBoxStep`: preserves pairwise
disjointness, halves the `first`-set width, keeps only nonempty boxes, conserves total solution
count, emits at most `2` oracle queries, and keeps every queried set within `(width + 1) / 2`,
`blkSize`, `blkSize`. -/
theorem halveBoxStep_spec {oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool}
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {width blkSize : ℕ} {b : ThreeSets (Finset ℤ)} (hne : (threeSetSols b).Nonempty)
    (hlw : #b.first ≤ width) (hmw : #b.second ≤ blkSize) (hrw : #b.third ≤ blkSize) :
    (halveBoxStep oracle b).1.Pairwise (fun u v => Disjoint (threeSetSols u) (threeSetSols v)) ∧
    (∀ u ∈ (halveBoxStep oracle b).1, threeSetSols u ⊆ threeSetSols b ∧
      (threeSetSols u).Nonempty ∧
      #u.first ≤ (width + 1) / 2 ∧ #u.second ≤ blkSize ∧ #u.third ≤ blkSize) ∧
    ((halveBoxStep oracle b).1.map fun u => #(threeSetSols u)).sum = #(threeSetSols b) ∧
    (halveBoxStep oracle b).2.length ≤ 2 ∧
    (∀ q ∈ (halveBoxStep oracle b).2,
      #q.first ≤ (width + 1) / 2 ∧ #q.second ≤ blkSize ∧ #q.third ≤ blkSize) := by
  unfold halveBoxStep
  split_ifs with h1
  · refine ⟨List.pairwise_singleton _ _, fun u hu => ?_, by simp, by simp, fun _ h => by simp at h⟩
    rw [List.mem_singleton.mp hu]
    exact ⟨Subset.rfl, hne, by omega, hmw, hrw⟩
  · obtain ⟨hdj, hun, hc1, hc2⟩ := halveIntSet_spec b.first
    set b1 : ThreeSets (Finset ℤ) := ⟨(halveIntSet b.first).1, b.second, b.third⟩
    set b2 : ThreeSets (Finset ℤ) := ⟨(halveIntSet b.first).2, b.second, b.third⟩
    have hsol_dj : Disjoint (threeSetSols b1) (threeSetSols b2) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y, z⟩ h1' h2'
      exact Finset.disjoint_left.mp hdj
        (mem_product.mp (mem_filter.mp h1').1).1 (mem_product.mp (mem_filter.mp h2').1).1
    have hsol_un : threeSetSols b1 ∪ threeSetSols b2 = threeSetSols b := by
      ext ⟨x, y, z⟩
      simp only [threeSetSols, mem_union, mem_filter, mem_product, b1, b2]
      have hx : x ∈ (halveIntSet b.first).1 ∨ x ∈ (halveIntSet b.first).2 ↔ x ∈ b.first := by
        rw [← mem_union, hun]
      tauto
    have hcard_sum : #(threeSetSols b1) + #(threeSetSols b2) = #(threeSetSols b) := by
      rw [← card_union_of_disjoint hsol_dj, hsol_un]
    have hkeep_sum : ∀ u : ThreeSets (Finset ℤ),
        (((if oracle u.first u.second u.third then [u] else []).map
          fun v => #(threeSetSols v)).sum) = #(threeSetSols u) := fun u => by
      cases hu : oracle u.first u.second u.third
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
        symm
        rw [card_eq_zero, ← not_nonempty_iff_eq_empty, threeSetSols_nonempty_iff, ← horacle, hu]
        decide
      · simp
    have hok : ∀ u : ThreeSets (Finset ℤ), threeSetSols u ⊆ threeSetSols b →
        #u.first ≤ (#b.first + 1) / 2 → u.second = b.second → u.third = b.third →
        oracle u.first u.second u.third = true →
        threeSetSols u ⊆ threeSetSols b ∧ (threeSetSols u).Nonempty ∧
          #u.first ≤ (width + 1) / 2 ∧ #u.second ≤ blkSize ∧ #u.third ≤ blkSize :=
      fun u hsub hcl hm hr hor =>
        ⟨hsub, (threeSetSols_nonempty_iff _).mpr ((horacle _ _ _).mp hor),
          hcl.trans (Nat.div_le_div_right (by omega)), hm ▸ hmw, hr ▸ hrw⟩
    set L1 := if oracle b1.first b1.second b1.third then [b1] else []
    set L2 := if oracle b2.first b2.second b2.third then [b2] else []
    refine ⟨?_, ?_, ?_, by simp, ?_⟩
    · refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · dsimp only [L1]; split_ifs <;> simp
      · dsimp only [L2]; split_ifs <;> simp
      · intro u hu v hv
        have hu1 : u = b1 := by
          dsimp only [L1] at hu; split_ifs at hu
          · exact List.mem_singleton.mp hu
          · simp at hu
        have hv2 : v = b2 := by
          dsimp only [L2] at hv; split_ifs at hv
          · exact List.mem_singleton.mp hv
          · simp at hv
        rw [hu1, hv2]; exact hsol_dj
    · intro u hu
      rcases List.mem_append.mp hu with hu1 | hu2
      · dsimp only [L1] at hu1
        split_ifs at hu1 with ho1
        · rw [List.mem_singleton.mp hu1]
          exact hok b1 (hsol_un ▸ subset_union_left) hc1 rfl rfl ho1
        · simp at hu1
      · dsimp only [L2] at hu2
        split_ifs at hu2 with ho2
        · rw [List.mem_singleton.mp hu2]
          exact hok b2 (hsol_un ▸ subset_union_right) hc2 rfl rfl ho2
        · simp at hu2
    · rw [List.map_append, List.sum_append, hkeep_sum b1, hkeep_sum b2, hcard_sum]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨hc1.trans (Nat.div_le_div_right (by omega)), hmw, hrw⟩
      · rw [List.mem_singleton.mp hq']
        exact ⟨hc2.trans (Nat.div_le_div_right (by omega)), hmw, hrw⟩

/-- One binary-halving round `halveRound` preserves `BoxListInv` (halving the `first`-set width to
`(width + 1) / 2`), records at most `2 * T` oracle queries, and keeps every queried set within
`(width + 1) / 2`, `blkSize`, `blkSize`. -/
theorem halveRound_preserves {oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool}
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {totalSols : Finset (ℤ × ℤ × ℤ)} {T width blkSize : ℕ}
    {boxes : List (ThreeSets (Finset ℤ))} (hinv : BoxListInv totalSols T width blkSize boxes) :
    BoxListInv totalSols T ((width + 1) / 2) blkSize (halveRound oracle T boxes).1 ∧
    (halveRound oracle T boxes).2.length ≤ 2 * T ∧
    (∀ q ∈ (halveRound oracle T boxes).2,
      #q.first ≤ (width + 1) / 2 ∧ #q.second ≤ blkSize ∧ #q.third ≤ blkSize) := by
  obtain ⟨hlen, hpw, hall, hsum_ge⟩ := hinv
  have hstep_props := fun b hb => halveBoxStep_spec horacle
    (hall b hb).2.1 (hall b hb).2.2.1 (hall b hb).2.2.2.1 (hall b hb).2.2.2.2
  set flat := boxes.flatMap fun b => (halveBoxStep oracle b).1
  have hflat_eq : (halveRound oracle T boxes).1 = flat.take T := by
    unfold halveRound
    dsimp only
    rw [List.flatMap_map]
  have hq_eq : (halveRound oracle T boxes).2 =
      boxes.flatMap fun b => (halveBoxStep oracle b).2 := by
    unfold halveRound
    dsimp only
    rw [List.flatMap_map]
  have hflat_all : ∀ u ∈ flat, threeSetSols u ⊆ totalSols ∧ (threeSetSols u).Nonempty ∧
      #u.first ≤ (width + 1) / 2 ∧ #u.second ≤ blkSize ∧ #u.third ≤ blkSize := by
    intro u hu
    obtain ⟨b, hb, hub⟩ := List.mem_flatMap.mp hu
    obtain ⟨hsub, hne, h1, h2, h3⟩ := (hstep_props b hb).2.1 u hub
    exact ⟨hsub.trans (hall b hb).1, hne, h1, h2, h3⟩
  have hflat_pw : flat.Pairwise (fun u v => Disjoint (threeSetSols u) (threeSetSols v)) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun b hb => (hstep_props b hb).1, List.Pairwise.imp_of_mem ?_ hpw⟩
    intro b₁ b₂ hb₁ hb₂ hdj u hu v hv
    exact Disjoint.mono ((hstep_props b₁ hb₁).2.1 u hu).1 ((hstep_props b₂ hb₂).2.1 v hv).1 hdj
  have hflat_sum : (flat.map fun u => #(threeSetSols u)).sum =
      (boxes.map fun b => #(threeSetSols b)).sum := by
    rw [List.sum_map_flatMap]
    congr 1
    exact List.map_congr_left fun b hb => (hstep_props b hb).2.2.1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hflat_eq, List.length_take]
    exact min_le_left _ _
  · rw [hflat_eq]
    exact hflat_pw.sublist (List.take_sublist _ _)
  · intro u hu
    rw [hflat_eq] at hu
    exact hflat_all u (List.mem_of_mem_take hu)
  · rw [hflat_eq]
    by_cases hfl : flat.length ≤ T
    · rw [List.take_of_length_le hfl, hflat_sum]
      exact hsum_ge
    · have hlen_t : (flat.take T).length = T := by
        rw [List.length_take]
        omega
      have hge1 : ∀ x ∈ (flat.take T).map fun u => #(threeSetSols u), 1 ≤ x := fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact card_pos.mpr (hflat_all u (List.mem_of_mem_take hu)).2.1
      have hsum_t := List.length_le_sum_of_one_le _ hge1
      rw [List.length_map, hlen_t] at hsum_t
      exact (min_le_left T #totalSols).trans hsum_t
  · rw [hq_eq, List.length_flatMap]
    have hle2 : ∀ x ∈ boxes.map (fun b => (halveBoxStep oracle b).2.length), x ≤ 2 := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact (hstep_props b hb).2.2.2.1
    have hsum_le :
        (boxes.map fun b => (halveBoxStep oracle b).2.length).sum ≤ 2 * boxes.length := by
      simpa only [List.length_map, smul_eq_mul, mul_comm] using List.sum_le_length_nsmul _ 2 hle2
    exact hsum_le.trans (Nat.mul_le_mul_left 2 hlen)
  · intro q hq
    rw [hq_eq] at hq
    obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp hq
    exact (hstep_props b hb).2.2.2.2 q hqb

/-- Iterating `r` binary-halving rounds shrinks the `first`-set width to
`(width + 2 ^ r - 1) / 2 ^ r`, records at most `2 * T * r` oracle queries, and keeps every
queried set within `width`, `blkSize`, `blkSize`. -/
theorem runHalvingRounds_preserves {oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool}
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {totalSols : Finset (ℤ × ℤ × ℤ)} {T blkSize : ℕ} :
    ∀ (r width : ℕ) (boxes : List (ThreeSets (Finset ℤ))),
      BoxListInv totalSols T width blkSize boxes →
      BoxListInv totalSols T ((width + 2 ^ r - 1) / 2 ^ r) blkSize
        (runHalvingRounds oracle T r boxes).1 ∧
      (runHalvingRounds oracle T r boxes).2.length ≤ 2 * T * r ∧
      (∀ q ∈ (runHalvingRounds oracle T r boxes).2,
        #q.first ≤ width ∧ #q.second ≤ blkSize ∧ #q.third ≤ blkSize) := by
  intro r
  induction r with
  | zero =>
    intro width boxes hinv
    refine ⟨?_, by simp [runHalvingRounds], fun _ h => by simp [runHalvingRounds] at h⟩
    simpa only [pow_zero, Nat.add_sub_cancel, Nat.div_one, runHalvingRounds] using hinv
  | succ r ih =>
    intro width boxes hinv
    obtain ⟨h1, hc1, hq1⟩ := halveRound_preserves horacle hinv
    obtain ⟨h2, hc2, hq2⟩ := ih ((width + 1) / 2) _ h1
    have hdiv_eq : ((width + 1) / 2 + 2 ^ r - 1) / 2 ^ r =
        (width + 2 ^ (r + 1) - 1) / 2 ^ (r + 1) := by
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hnum : (width + 1) / 2 + 2 ^ r - 1 = (width + 2 * 2 ^ r - 1) / 2 := by omega
      rw [hnum, Nat.div_div_eq_div_mul, pow_succ, mul_comm 2 (2 ^ r)]
    rw [hdiv_eq] at h2
    refine ⟨h2, ?_, ?_⟩
    · simp only [runHalvingRounds, List.length_append]
      have hmul : 2 * T * (r + 1) = 2 * T + 2 * T * r := by ring
      omega
    · intro q hq
      simp only [runHalvingRounds, List.mem_append] at hq
      rcases hq with hqa | hqb
      · obtain ⟨hf, hs, ht⟩ := hq1 q hqa
        exact ⟨by omega, hs, ht⟩
      · obtain ⟨hf, hs, ht⟩ := hq2 q hqb
        exact ⟨by omega, hs, ht⟩

/-! ### Constructive Listing-to-Decision Procedure (Lemma 5.2) -/

/-- Explicit Lemma 5.2 listing-to-decision procedure: partitions `A, B, C` into
`k = Nat.sqrt T + 1` sorted blocks of size `≤ blkSize = (n + k - 1) / k + 1`, queries `oracle` on
every feasible block triple, retains at most `T` positive boxes, and runs `Nat.clog 2 blkSize`
binary-halving rounds on `first`, returning `(finalBoxes, queries)` where `queries` is the full
list of oracle subinstances queried. -/
@[expose] noncomputable def listThreeSumBoxes
    (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (n T : ℕ) (A B C : Finset ℤ) :
    List (ThreeSets (Finset ℤ)) × List (ThreeSets (Finset ℤ)) :=
  let k := Nat.sqrt T + 1
  let blkSize := (n + k - 1) / k + 1
  let feas := feasibleBlockTriples A B C k blkSize
  let initQueries : List (ThreeSets (Finset ℤ)) :=
    feas.toList.map fun (i, j, ℓ) =>
      ⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩
  let startBoxes := (initQueries.filter fun b => oracle b.first b.second b.third).take T
  let res := runHalvingRounds oracle T (Nat.clog 2 blkSize) startBoxes
  (res.1, initQueries ++ res.2)

/-- The set of zero-sum triples listed by `listThreeSumBoxes`, formed as the disjoint union of
`threeSetSols` over its singleton-width surviving boxes. -/
@[expose] noncomputable def listThreeSumOut
    (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool) (n T : ℕ) (A B C : Finset ℤ) :
    Finset (ℤ × ℤ × ℤ) :=
  ((listThreeSumBoxes oracle n T A B C).1.map threeSetSols).foldr (· ∪ ·) ∅

/-- Initial feasible-block cover for Lemma 5.2: filtering `feasibleBlockTriples` through the
decision oracle yields a pairwise-disjoint list of nonempty boxes of size `≤ blkSize` covering all
zero-sum triples in `A × B × C`. -/
private theorem feasibleBoxes_cover_spec (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool)
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {k blkSize : ℕ} (hblk : 1 ≤ blkSize) {A B C : Finset ℤ}
    (hA : #A ≤ k * blkSize) (hB : #B ≤ k * blkSize) (hC : #C ≤ k * blkSize) :
    let feas := feasibleBlockTriples A B C k blkSize
    let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
    let initQueries : List (ThreeSets (Finset ℤ)) :=
      feas.toList.map fun (i, j, ℓ) =>
        ⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩
    let initList := initQueries.filter fun b => oracle b.first b.second b.third
    initList.Pairwise (fun b₁ b₂ => Disjoint (threeSetSols b₁) (threeSetSols b₂)) ∧
    (∀ b ∈ initList, threeSetSols b ⊆ totalSols ∧ (threeSetSols b).Nonempty ∧
      #b.first ≤ blkSize ∧ #b.second ≤ blkSize ∧ #b.third ≤ blkSize) ∧
    #totalSols ≤ (initList.map fun b => #(threeSetSols b)).sum := by
  classical
  dsimp only
  set feas := feasibleBlockTriples A B C k blkSize
  set totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
  set initQueries : List (ThreeSets (Finset ℤ)) :=
    feas.toList.map fun (i, j, ℓ) =>
      ⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩
  set initList := initQueries.filter fun b => oracle b.first b.second b.third
  have hinit_all : ∀ b ∈ initList, threeSetSols b ⊆ totalSols ∧ (threeSetSols b).Nonempty ∧
      #b.first ≤ blkSize ∧ #b.second ≤ blkSize ∧ #b.third ≤ blkSize := by
    intro b hb
    obtain ⟨hmem, hor⟩ := List.mem_filter.mp hb
    obtain ⟨⟨i, j, ℓ⟩, _, rfl⟩ := List.mem_map.mp hmem
    refine ⟨?_, (threeSetSols_nonempty_iff _).mpr ((horacle _ _ _).mp hor),
      card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _⟩
    rintro ⟨a, b', c⟩ hs
    obtain ⟨hp, hsum⟩ := mem_filter.mp hs
    obtain ⟨ha, hbc⟩ := mem_product.mp hp
    obtain ⟨hb', hc⟩ := mem_product.mp hbc
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sortedBlock_subset _ _ _ ha,
      mem_product.mpr ⟨sortedBlock_subset _ _ _ hb', sortedBlock_subset _ _ _ hc⟩⟩, hsum⟩
  have hinit_pw :
      initList.Pairwise (fun b₁ b₂ => Disjoint (threeSetSols b₁) (threeSetSols b₂)) := by
    refine List.Pairwise.filter _ (List.pairwise_map.mpr
      (List.Pairwise.imp ?_ (Finset.nodup_toList feas)))
    rintro ⟨i₁, j₁, l₁⟩ ⟨i₂, j₂, l₂⟩ hne
    rw [Finset.disjoint_left]
    rintro ⟨a, b', c⟩ h1 h2
    have h1p := mem_product.mp (mem_filter.mp h1).1
    have h2p := mem_product.mp (mem_filter.mp h2).1
    have hi : i₁ = i₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (sortedBlock_disjoint (Fin.val_ne_of_ne h)) h1p.1 h2p.1
    have hj : j₁ = j₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (sortedBlock_disjoint (Fin.val_ne_of_ne h))
        (mem_product.mp h1p.2).1 (mem_product.mp h2p.2).1
    have hl : l₁ = l₂ := by
      by_contra h
      exact Finset.disjoint_left.mp (sortedBlock_disjoint (Fin.val_ne_of_ne h))
        (mem_product.mp h1p.2).2 (mem_product.mp h2p.2).2
    exact hne (by rw [hi, hj, hl])
  have hcov : totalSols ⊆ (initList.map threeSetSols).foldr (· ∪ ·) ∅ := by
    rintro ⟨a, b', c⟩ hs
    obtain ⟨hp, hsum⟩ := mem_filter.mp hs
    obtain ⟨ha, hbc⟩ := mem_product.mp hp
    obtain ⟨hb', hc⟩ := mem_product.mp hbc
    obtain ⟨i, hi⟩ := exists_sortedBlock_of_mem hblk hA ha
    obtain ⟨j, hj⟩ := exists_sortedBlock_of_mem hblk hB hb'
    obtain ⟨ℓ, hℓ⟩ := exists_sortedBlock_of_mem hblk hC hc
    have hfeas : (i, j, ℓ) ∈ feas := by
      refine mem_filter.mpr ⟨mem_univ _, ⟨a, hi⟩, ⟨b', hj⟩, ⟨c, hℓ⟩, ?_, ?_⟩
      · have h1 := min'_le _ a hi; have h2 := min'_le _ b' hj; have h3 := min'_le _ c hℓ; omega
      · have h1 := le_max' _ a hi; have h2 := le_max' _ b' hj; have h3 := le_max' _ c hℓ; omega
    let box : ThreeSets (Finset ℤ) := ⟨sortedBlock A blkSize i.val,
      sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩
    have hmem_box : (a, b', c) ∈ threeSetSols box :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hℓ⟩⟩, hsum⟩
    have hbox_in : box ∈ initList := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨(i, j, ℓ), Finset.mem_toList.mpr hfeas, rfl⟩,
        (horacle _ _ _).mpr ((threeSetSols_nonempty_iff _).mp ⟨_, hmem_box⟩)⟩
    exact Cslib.ForMathlib.Finset.mem_foldr_union_of_mem hmem_box (List.mem_map_of_mem hbox_in)
  have hinit_sum : #totalSols ≤ (initList.map fun b => #(threeSetSols b)).sum := by
    have hc := Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise (List.pairwise_map.mpr hinit_pw)
    rw [List.map_map] at hc
    exact (card_le_card hcov).trans_eq hc
  exact ⟨hinit_pw, hinit_all, hinit_sum⟩

/-- **Constructive Listing-to-Decision Reduction for Integer 3SUM** ([FischerPolakSchmidt2026],
Lemma 5.2, p. 25): given `A, B, C : Finset ℤ` of size `≤ n`, listing target `T`, and a canonical
`HasThreeSetSolution` decision oracle, `listThreeSumBoxes oracle n T A B C` produces at most `T`
pairwise-disjoint nonempty boxes with singleton first set (`#b.first ≤ 1`, `#b.second ≤ blkSize`,
`#b.third ≤ blkSize`) whose union `listThreeSumOut oracle n T A B C` is contained in `totalSols`
and lists at least `min T #totalSols` solutions, using at most
`3 * (Nat.sqrt T + 1) ^ 2 + 2 * T * Nat.clog 2 blkSize` recorded oracle queries, every query on
sets of size `≤ blkSize = (n + k - 1) / k + 1`. -/
theorem listing_to_decision_spec (oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool)
    (horacle : ∀ X Y Z, oracle X Y Z = true ↔ HasThreeSetSolution X Y Z)
    {n T : ℕ} {A B C : Finset ℤ} (hA : #A ≤ n) (hB : #B ≤ n) (hC : #C ≤ n) :
    let k := Nat.sqrt T + 1
    let blkSize := (n + k - 1) / k + 1
    let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
    let res := listThreeSumBoxes oracle n T A B C
    let out := listThreeSumOut oracle n T A B C
    res.1.length ≤ T ∧
    res.1.Pairwise (fun b₁ b₂ => Disjoint (threeSetSols b₁) (threeSetSols b₂)) ∧
    (∀ b ∈ res.1, threeSetSols b ⊆ totalSols ∧ (threeSetSols b).Nonempty ∧
      #b.first ≤ 1 ∧ #b.second ≤ blkSize ∧ #b.third ≤ blkSize) ∧
    out ⊆ totalSols ∧
    min T #totalSols ≤ #out ∧
    res.2.length ≤ 3 * k ^ 2 + 2 * T * Nat.clog 2 blkSize ∧
    (∀ q ∈ res.2, #q.first ≤ blkSize ∧ #q.second ≤ blkSize ∧ #q.third ≤ blkSize) := by
  classical
  dsimp only [listThreeSumBoxes, listThreeSumOut]
  set k := Nat.sqrt T + 1
  set blkSize := (n + k - 1) / k + 1
  set totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
  have hblk_pos : 1 ≤ blkSize := Nat.succ_le_succ (Nat.zero_le _)
  have hn_le : n ≤ k * blkSize := by
    have h1 := Nat.div_add_mod (n + k - 1) k
    have h2 := Nat.mod_lt (n + k - 1) (by omega : 0 < k)
    dsimp only [blkSize]; rw [mul_add, mul_one]; omega
  set feas := feasibleBlockTriples A B C k blkSize
  set initQueries : List (ThreeSets (Finset ℤ)) :=
    feas.toList.map fun (i, j, ℓ) =>
      ⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩
  set initList := initQueries.filter fun b => oracle b.first b.second b.third
  obtain ⟨hinit_pw, hinit_all, hinit_sum⟩ :=
    feasibleBoxes_cover_spec oracle horacle hblk_pos (hA.trans hn_le) (hB.trans hn_le)
      (hC.trans hn_le)
  set startBoxes := initList.take T
  have hstart_inv : BoxListInv totalSols T blkSize blkSize startBoxes := by
    refine ⟨by rw [List.length_take]; exact min_le_left _ _,
      hinit_pw.sublist (List.take_sublist _ _),
      fun b hb => hinit_all b (List.mem_of_mem_take hb), ?_⟩
    by_cases hl : initList.length ≤ T
    · rw [show startBoxes = initList from List.take_of_length_le hl]
      exact (min_le_right T #totalSols).trans hinit_sum
    · have hlen_t : startBoxes.length = T := by rw [List.length_take]; omega
      have hge1 : ∀ x ∈ startBoxes.map fun u => #(threeSetSols u), 1 ≤ x := fun x hx => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact card_pos.mpr (hinit_all u (List.mem_of_mem_take hu)).2.1
      have hT_le := List.length_le_sum_of_one_le _ hge1
      rw [List.length_map, hlen_t] at hT_le
      exact (min_le_left T #totalSols).trans hT_le
  obtain ⟨hfin_inv, hcalls_le, hq_rounds⟩ :=
    runHalvingRounds_preserves horacle (Nat.clog 2 blkSize) blkSize startBoxes hstart_inv
  have hwidth_le1 : (blkSize + 2 ^ Nat.clog 2 blkSize - 1) / 2 ^ Nat.clog 2 blkSize ≤ 1 := by
    have hpow : blkSize ≤ 2 ^ Nat.clog 2 blkSize := Nat.le_pow_clog (by decide) blkSize
    have hpos : 0 < 2 ^ Nat.clog 2 blkSize := Nat.pos_of_ne_zero (by positivity)
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))
  refine ⟨hfin_inv.1, hfin_inv.2.1, fun b hb => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hsub, hne, h1, h2, h3⟩ := hfin_inv.2.2.1 b hb
    exact ⟨hsub, hne, h1.trans hwidth_le1, h2, h3⟩
  · exact Cslib.ForMathlib.Finset.foldr_union_subset fun s hs => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
      exact (hfin_inv.2.2.1 b hb).1
  · rw [Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise (List.pairwise_map.mpr hfin_inv.2.1),
      List.map_map]
    exact hfin_inv.2.2.2
  · rw [List.length_append, List.length_map, Finset.length_toList]
    exact Nat.add_le_add (card_feasibleBlockTriples_le A B C k blkSize) hcalls_le
  · intro q hq
    rcases List.mem_append.mp hq with hqi | hqr
    · obtain ⟨⟨i, j, ℓ⟩, _, rfl⟩ := List.mem_map.mp hqi
      exact ⟨card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _⟩
    · exact hq_rounds q hqr

/-- Exact real-exponent identity for Lemma 5.2:
`T * (n / √T) ^ (2 - ε) = n ^ (2 - ε) * T ^ (ε / 2)`. -/
theorem listing_to_decision_exponent {n T ε : ℝ} (hn : 0 < n) (hT : 0 < T) :
    T * (n / Real.sqrt T) ^ (2 - ε) = n ^ (2 - ε) * T ^ (ε / 2) := by
  have hsqrt : Real.sqrt T = T ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow T
  rw [hsqrt, Real.div_rpow hn.le (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le,
    div_eq_mul_inv, ← Real.rpow_neg hT.le]
  calc T * (n ^ (2 - ε) * T ^ (-((1 / 2) * (2 - ε))))
      = n ^ (2 - ε) * (T ^ (1 : ℝ) * T ^ (-((1 / 2) * (2 - ε)))) := by rw [Real.rpow_one]; ring
    _ = n ^ (2 - ε) * T ^ (1 + -((1 / 2) * (2 - ε))) := by rw [← Real.rpow_add hT]
    _ = n ^ (2 - ε) * T ^ (ε / 2) := by congr 2; ring

/-! ### Inline Non-Vacuity Examples -/

private example :
    #(feasibleBlockTriples ({1} : Finset ℤ) ({2} : Finset ℤ) ({-3} : Finset ℤ) 2 1) ≤ 12 :=
  card_feasibleBlockTriples_le {1} {2} {-3} 2 1

private example :
    let oracle : Finset ℤ → Finset ℤ → Finset ℤ → Bool :=
      fun X Y Z => decide (threeSetSols ⟨X, Y, Z⟩).Nonempty
    1 ≤ #(listThreeSumOut oracle 2 1 {1, 5} {2, 7} {-3, 9}) ∧
      (listThreeSumBoxes oracle 2 1 {1, 5} {2, 7} {-3, 9}).2.length ≤ 14 := by
  intro oracle
  have hspec := listing_to_decision_spec oracle
    (fun X Y Z => decide_eq_true_iff.trans (threeSetSols_nonempty_iff ⟨X, Y, Z⟩)) (n := 2) (T := 1)
    (A := ({1, 5} : Finset ℤ)) (B := ({2, 7} : Finset ℤ)) (C := ({-3, 9} : Finset ℤ))
    (by decide) (by decide) (by decide)
  have hsol : (1, 2, -3) ∈
      (({1, 5} : Finset ℤ) ×ˢ ({2, 7} : Finset ℤ) ×ˢ ({-3, 9} : Finset ℤ)).filter
        fun (a, b, c) => a + b + c = 0 := by decide
  have hcard : 1 ≤ #((({1, 5} : Finset ℤ) ×ˢ ({2, 7} : Finset ℤ) ×ˢ ({-3, 9} : Finset ℤ)).filter
      fun (a, b, c) => a + b + c = 0) := Finset.card_pos.mpr ⟨_, hsol⟩
  have hmin :
      1 ≤ min 1 #((({1, 5} : Finset ℤ) ×ˢ ({2, 7} : Finset ℤ) ×ˢ ({-3, 9} : Finset ℤ)).filter
        fun (a, b, c) => a + b + c = 0) := le_min le_rfl hcard
  exact ⟨hmin.trans hspec.2.2.2.2.1, hspec.2.2.2.2.2.1.trans (by decide)⟩

end Cslib.Algorithms.ThreeSum.RealToInt
