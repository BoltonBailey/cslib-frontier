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
  simp only [Finset.Nonempty, threeSetSols, mem_filter, mem_product, HasThreeSetSolution,
    Prod.exists]
  exact ⟨fun ⟨a, b, c, ⟨ha, hb, hc⟩, h⟩ => ⟨a, ha, b, hb, c, hc, h⟩,
    fun ⟨a, ha, b, hb, c, hc, h⟩ => ⟨a, b, c, ⟨ha, hb, hc⟩, h⟩⟩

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
    #(sortedBlock S blkSize i) ≤ blkSize :=
  (List.toFinset_card_le _).trans (List.length_take.trans_le (min_le_left _ _))

/-- Elements of an earlier sorted block are strictly smaller than elements of a later block. -/
private theorem sortedBlock_lt_of_lt {S : Finset ℤ} {blkSize i₁ i₂ : ℕ} (hi : i₁ < i₂)
    {x y : ℤ} (hx : x ∈ sortedBlock S blkSize i₁) (hy : y ∈ sortedBlock S blkSize i₂) :
    x < y := by
  set L := S.sort (· ≤ ·)
  obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
  rw [List.length_take, List.length_drop, lt_min_iff] at hp_lt hq_lt
  rw [List.getElem_take, List.getElem_drop] at hp_eq hq_eq
  have hmul : (i₁ + 1) * blkSize ≤ i₂ * blkSize := Nat.mul_le_mul_right blkSize hi
  rw [add_mul, one_mul] at hmul
  have hidx_lt : i₁ * blkSize + p < i₂ * blkSize + q := by omega
  rw [← hp_eq, ← hq_eq]
  exact lt_of_le_of_ne
    (List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) _ _ (by omega) (by omega) hidx_lt)
    fun heq => Nat.ne_of_lt hidx_lt ((List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp heq)

/-- Distinct sorted blocks of the same set are disjoint. -/
private theorem sortedBlock_disjoint {S : Finset ℤ} {blkSize i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (sortedBlock S blkSize i₁) (sortedBlock S blkSize i₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ =>
    hne.lt_or_gt.elim (fun h => (sortedBlock_lt_of_lt h hx₁ hx₂).ne rfl)
      fun h => (sortedBlock_lt_of_lt h hx₂ hx₁).ne rfl

/-- When `#S ≤ k * blkSize` and `1 ≤ blkSize`, every element of `S` lies in some sorted block
`i : Fin k`. -/
private theorem exists_sortedBlock_of_mem {S : Finset ℤ} {k blkSize : ℕ} (hblk : 1 ≤ blkSize)
    (hS : #S ≤ k * blkSize) {x : ℤ} (hx : x ∈ S) :
    ∃ i : Fin k, x ∈ sortedBlock S blkSize i.val := by
  set L := S.sort (· ≤ ·)
  have hidx_lt : L.idxOf x < L.length :=
    List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hx)
  have hlen : L.length = #S := Finset.length_sort (· ≤ ·)
  have hdiv : L.idxOf x / blkSize * blkSize + L.idxOf x % blkSize = L.idxOf x :=
    mul_comm blkSize _ ▸ Nat.div_add_mod (L.idxOf x) blkSize
  have hrem_lt :
      L.idxOf x % blkSize < ((L.drop (L.idxOf x / blkSize * blkSize)).take blkSize).length := by
    rw [List.length_take, List.length_drop]
    exact lt_min (Nat.mod_lt _ (by omega)) (by omega)
  refine ⟨⟨L.idxOf x / blkSize,
      Nat.div_lt_of_lt_mul (mul_comm k blkSize ▸ (by omega : L.idxOf x < k * blkSize))⟩, ?_⟩
  change x ∈ ((L.drop (L.idxOf x / blkSize * blkSize)).take blkSize).toFinset
  refine List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨L.idxOf x % blkSize, hrem_lt, ?_⟩)
  rw [List.getElem_take, List.getElem_drop]
  simp only [hdiv, List.getElem_idxOf]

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
  have hmaps : ∀ t ∈ feasibleBlockTriples A B C k blkSize, proj t ∈ Faces := fun t _ => by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [proj]
    omega
  have hinj : Set.InjOn proj (feasibleBlockTriples A B C k blkSize) := by
    rintro ⟨i₁, j₁, l₁⟩ h₁ ⟨i₂, j₂, l₂⟩ h₂ heq
    simp only [proj, Prod.mk.injEq, Fin.mk.injEq] at heq
    set m₁ := min i₁.val (min j₁.val l₁.val)
    set m₂ := min i₂.val (min j₂.val l₂.val)
    obtain ⟨h1e, h2e, h3e⟩ :
        i₁.val - m₁ = i₂.val - m₂ ∧ j₁.val - m₁ = j₂.val - m₂ ∧ l₁.val - m₁ = l₂.val - m₂ := heq
    have contra : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Fin k},
        a₁.val < a₂.val → b₁.val < b₂.val → c₁.val < c₂.val →
        (a₁, b₁, c₁) ∈ feasibleBlockTriples A B C k blkSize →
        (a₂, b₂, c₂) ∈ feasibleBlockTriples A B C k blkSize → False := by
      intro a₁ b₁ c₁ a₂ b₂ c₂ ha hb hc hfa hfb
      obtain ⟨hA1, hB1, hC1, -, hmax1⟩ := (mem_filter.mp hfa).2
      obtain ⟨hA2, hB2, hC2, hmin2, -⟩ := (mem_filter.mp hfb).2
      have := sortedBlock_lt_of_lt ha (max'_mem _ hA1) (min'_mem _ hA2)
      have := sortedBlock_lt_of_lt hb (max'_mem _ hB1) (min'_mem _ hB2)
      have := sortedBlock_lt_of_lt hc (max'_mem _ hC1) (min'_mem _ hC2)
      omega
    have hstep (a b c d : ℕ) (h1 : a ≤ c) (h2 : b ≤ d) (he : c - a = d - b) :
        (a < b → c < d) ∧ (a = b → c = d) ∧ (b < a → d < c) := by omega
    have hi := hstep m₁ m₂ i₁.val i₂.val (min_le_left _ _) (min_le_left _ _) h1e
    have hj := hstep m₁ m₂ j₁.val j₂.val ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _)) h2e
    have hl := hstep m₁ m₂ l₁.val l₂.val ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) h3e
    rcases lt_trichotomy m₁ m₂ with hlt | hmeq | hgt
    · exact False.elim (contra (hi.1 hlt) (hj.1 hlt) (hl.1 hlt) h₁ h₂)
    · exact Prod.ext (Fin.ext (hi.2.1 hmeq))
        (Prod.ext (Fin.ext (hj.2.1 hmeq)) (Fin.ext (hl.2.1 hmeq)))
    · exact False.elim (contra (hi.2.2 hgt) (hj.2.2 hgt) (hl.2.2 hgt) h₂ h₁)
  have hFaces : #Faces ≤ 3 * k ^ 2 := by
    have hface (p : Fin k × Fin k × Fin k → Fin k)
        (drop : Fin k × Fin k × Fin k → Fin k × Fin k)
        (hinjF : ∀ x y, p x = p y → drop x = drop y → x = y) :
        #(Finset.univ.filter fun t => (p t).val = 0) ≤ k ^ 2 :=
      (Finset.card_le_card_of_injOn drop (fun _ _ => mem_univ _) fun _ hx _ hy hd =>
        hinjF _ _ (Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) hd).trans
        (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, sq])
    have hsub : Faces ⊆ (Finset.univ.filter fun t : Fin k × Fin k × Fin k => t.1.val = 0) ∪
        (Finset.univ.filter fun t => t.2.1.val = 0) ∪
        (Finset.univ.filter fun t => t.2.2.val = 0) := fun t h => by
      simp only [Faces, mem_union, mem_filter, mem_univ, true_and] at h ⊢
      tauto
    have := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := hface (·.1) (fun t => (t.2.1, t.2.2)) (by grind)
    have := hface (·.2.1) (fun t => (t.1, t.2.2)) (by grind)
    have := hface (·.2.2) (fun t => (t.1, t.2.1)) (by grind)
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
  have hcat : L.take (#X / 2) ++ L.drop (#X / 2) = L := List.take_append_drop _ _
  refine ⟨Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (List.nodup_append.mp (hcat.symm ▸ X.sort_nodup (· ≤ ·))).2.2 x
        (List.mem_toFinset.mp hx1) x (List.mem_toFinset.mp hx2) rfl,
    Finset.ext fun x => by
      change x ∈ (L.take (#X / 2)).toFinset ∪ (L.drop (#X / 2)).toFinset ↔ x ∈ X
      rw [mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append, hcat,
        Finset.mem_sort],
    (List.toFinset_card_le _).trans (by
      rw [List.length_take, hlen]
      omega),
    (List.toFinset_card_le _).trans (by
      rw [List.length_drop, hlen]
      omega)⟩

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
  · refine ⟨List.pairwise_singleton _ _, fun u hu => by
        rw [List.mem_singleton.mp hu]
        exact ⟨Subset.rfl, hne, by omega, hmw, hrw⟩,
      by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero],
      by simp only [List.length_nil, Nat.zero_le], fun _ h => absurd h List.not_mem_nil⟩
  · obtain ⟨hdj, hun, hc1, hc2⟩ := halveIntSet_spec b.first
    set b1 : ThreeSets (Finset ℤ) := ⟨(halveIntSet b.first).1, b.second, b.third⟩
    set b2 : ThreeSets (Finset ℤ) := ⟨(halveIntSet b.first).2, b.second, b.third⟩
    have hsol_dj : Disjoint (threeSetSols b1) (threeSetSols b2) :=
      Finset.disjoint_left.mpr fun _ h1' h2' => Finset.disjoint_left.mp hdj
        (mem_product.mp (mem_filter.mp h1').1).1 (mem_product.mp (mem_filter.mp h2').1).1
    have hsol_un : threeSetSols b1 ∪ threeSetSols b2 = threeSetSols b := Finset.ext fun ⟨x, _, _⟩ =>
      by
        have hx := Finset.ext_iff.mp hun x
        simp only [threeSetSols, mem_union, mem_filter, mem_product, b1, b2] at hx ⊢
        tauto
    have hkeep_sum (u : ThreeSets (Finset ℤ)) :
        ((if oracle u.first u.second u.third then [u] else []).map
          fun v => #(threeSetSols v)).sum = #(threeSetSols u) := by
      split_ifs with ho
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      · symm
        rw [List.map_nil, List.sum_nil, card_eq_zero, ← not_nonempty_iff_eq_empty,
          threeSetSols_nonempty_iff, ← horacle]
        exact ho
    have hmem_if (u v : ThreeSets (Finset ℤ))
        (hv : v ∈ if oracle u.first u.second u.third then [u] else []) :
        v = u ∧ oracle u.first u.second u.third = true := by
      split_ifs at hv with ho
      · exact ⟨List.mem_singleton.mp hv, ho⟩
      · exact absurd hv List.not_mem_nil
    have hpw_if (u : ThreeSets (Finset ℤ)) :
        (if oracle u.first u.second u.third then [u] else []).Pairwise
          (fun x y => Disjoint (threeSetSols x) (threeSetSols y)) := by
      split_ifs <;> simp only [List.pairwise_singleton, List.Pairwise.nil]
    have hok {u v : ThreeSets (Finset ℤ)} (hsub : threeSetSols u ⊆ threeSetSols b)
        (hcl : #u.first ≤ (#b.first + 1) / 2) (hm : #u.second ≤ blkSize) (hr : #u.third ≤ blkSize)
        (hv : v ∈ if oracle u.first u.second u.third then [u] else []) :
        threeSetSols v ⊆ threeSetSols b ∧ (threeSetSols v).Nonempty ∧
          #v.first ≤ (width + 1) / 2 ∧ #v.second ≤ blkSize ∧ #v.third ≤ blkSize := by
      obtain ⟨rfl, hor⟩ := hmem_if u v hv
      exact ⟨hsub, (threeSetSols_nonempty_iff _).mpr ((horacle _ _ _).mp hor),
        hcl.trans (Nat.div_le_div_right (by omega)), hm, hr⟩
    refine ⟨List.pairwise_append.mpr ⟨hpw_if b1, hpw_if b2, fun u hu v hv =>
        (hmem_if b1 u hu).1 ▸ (hmem_if b2 v hv).1 ▸ hsol_dj⟩,
      fun u hu => (List.mem_append.mp hu).elim
        (hok (hsol_un ▸ subset_union_left) hc1 hmw hrw)
        (hok (hsol_un ▸ subset_union_right) hc2 hmw hrw),
      by rw [List.map_append, List.sum_append, hkeep_sum b1, hkeep_sum b2,
        ← card_union_of_disjoint hsol_dj, hsol_un],
      by simp only [List.length_cons, List.length_nil, Nat.reduceAdd, le_refl],
      fun q hq => (List.mem_cons.mp hq).elim
        (fun h => h ▸ ⟨hc1.trans (Nat.div_le_div_right (by omega)), hmw, hrw⟩)
        (fun h => (List.mem_singleton.mp h) ▸
          ⟨hc2.trans (Nat.div_le_div_right (by omega)), hmw, hrw⟩)⟩

/-- Truncating a list of nonempty boxes to length `T` preserves `min T n ≤ ∑ #sols`. -/
private theorem min_le_sum_take {T n : ℕ} {L : List (ThreeSets (Finset ℤ))}
    (hne : ∀ u ∈ L, (threeSetSols u).Nonempty)
    (hsum : min T n ≤ (L.map fun u => #(threeSetSols u)).sum) :
    min T n ≤ ((L.take T).map fun u => #(threeSetSols u)).sum := by
  by_cases hlen : L.length ≤ T
  · rwa [List.take_of_length_le hlen]
  · have hge1 : ∀ x ∈ (L.take T).map fun u => #(threeSetSols u), 1 ≤ x := fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact card_pos.mpr (hne u (List.mem_of_mem_take hu))
    have hsum_t := List.length_le_sum_of_one_le _ hge1
    rw [List.length_map, List.length_take, min_eq_left (by omega)] at hsum_t
    exact (min_le_left T n).trans hsum_t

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
  have hstep := fun b hb => halveBoxStep_spec horacle
    (hall b hb).2.1 (hall b hb).2.2.1 (hall b hb).2.2.2.1 (hall b hb).2.2.2.2
  set flat := boxes.flatMap fun b => (halveBoxStep oracle b).1
  have hflat_eq : (halveRound oracle T boxes).1 = flat.take T := by
    dsimp only [halveRound]
    rw [List.flatMap_map]
  have hq_eq : (halveRound oracle T boxes).2 = boxes.flatMap fun b => (halveBoxStep oracle b).2 :=
    List.flatMap_map _ _ _
  have hflat_all : ∀ u ∈ flat, threeSetSols u ⊆ totalSols ∧ (threeSetSols u).Nonempty ∧
      #u.first ≤ (width + 1) / 2 ∧ #u.second ≤ blkSize ∧ #u.third ≤ blkSize := fun u hu => by
    obtain ⟨b, hb, hub⟩ := List.mem_flatMap.mp hu
    obtain ⟨hsub, hne, h1, h2, h3⟩ := (hstep b hb).2.1 u hub
    exact ⟨hsub.trans (hall b hb).1, hne, h1, h2, h3⟩
  have hflat_pw : flat.Pairwise (fun u v => Disjoint (threeSetSols u) (threeSetSols v)) :=
    List.pairwise_flatMap.mpr ⟨fun b hb => (hstep b hb).1,
      List.Pairwise.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ hdj u hu v hv =>
        Disjoint.mono ((hstep b₁ hb₁).2.1 u hu).1 ((hstep b₂ hb₂).2.1 v hv).1 hdj) hpw⟩
  have hflat_sum : (flat.map fun u => #(threeSetSols u)).sum =
      (boxes.map fun b => #(threeSetSols b)).sum := by
    rw [List.sum_map_flatMap]
    exact congrArg List.sum (List.map_congr_left fun b hb => (hstep b hb).2.2.1)
  rw [hflat_eq, hq_eq]
  refine ⟨⟨List.length_take.trans_le (min_le_left _ _),
      hflat_pw.sublist (List.take_sublist _ _),
      fun u hu => hflat_all u (List.mem_of_mem_take hu),
      min_le_sum_take (fun u hu => (hflat_all u hu).2.1) (hflat_sum.symm ▸ hsum_ge)⟩,
    ?_, fun q hq => by
      obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp hq
      exact (hstep b hb).2.2.2.2 q hqb⟩
  rw [List.length_flatMap]
  have hsum_le : (boxes.map fun b => (halveBoxStep oracle b).2.length).sum ≤ 2 * boxes.length := by
    simpa only [List.length_map, smul_eq_mul, mul_comm] using
      List.sum_le_length_nsmul (boxes.map fun b => (halveBoxStep oracle b).2.length) 2
        fun x hx => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          exact (hstep b hb).2.2.2.1
  exact hsum_le.trans (Nat.mul_le_mul_left 2 hlen)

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
    refine ⟨by simpa only [pow_zero, Nat.add_sub_cancel, Nat.div_one, runHalvingRounds] using hinv,
      by simp only [runHalvingRounds, List.length_nil, Nat.zero_le],
      fun _ h => absurd h List.not_mem_nil⟩
  | succ r ih =>
    intro width boxes hinv
    obtain ⟨h1, hc1, hq1⟩ := halveRound_preserves horacle hinv
    obtain ⟨h2, hc2, hq2⟩ := ih ((width + 1) / 2) _ h1
    have hdiv_eq : ((width + 1) / 2 + 2 ^ r - 1) / 2 ^ r =
        (width + 2 ^ (r + 1) - 1) / 2 ^ (r + 1) := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [show (width + 1) / 2 + 2 ^ r - 1 = (width + 2 * 2 ^ r - 1) / 2 by omega,
        Nat.div_div_eq_div_mul, pow_succ, mul_comm 2 (2 ^ r)]
    refine ⟨hdiv_eq ▸ h2, ?_, fun q hq => ?_⟩
    · simp only [runHalvingRounds, List.length_append, mul_add, mul_one]
      omega
    · rcases List.mem_append.mp hq with hqa | hqb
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
      #b.first ≤ blkSize ∧ #b.second ≤ blkSize ∧ #b.third ≤ blkSize := fun b hb => by
    obtain ⟨hmem, hor⟩ := List.mem_filter.mp hb
    obtain ⟨⟨i, j, ℓ⟩, _, rfl⟩ := List.mem_map.mp hmem
    refine ⟨fun ⟨a, b', c⟩ hs => ?_, (threeSetSols_nonempty_iff _).mpr ((horacle _ _ _).mp hor),
      card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _⟩
    simp only [threeSetSols, totalSols, mem_filter, mem_product] at hs ⊢
    exact ⟨⟨sortedBlock_subset _ _ _ hs.1.1, sortedBlock_subset _ _ _ hs.1.2.1,
      sortedBlock_subset _ _ _ hs.1.2.2⟩, hs.2⟩
  have hinit_pw :
      initList.Pairwise (fun b₁ b₂ => Disjoint (threeSetSols b₁) (threeSetSols b₂)) := by
    refine (Finset.nodup_toList feas).imp ?_ |> List.pairwise_map.mpr |> List.Pairwise.filter _
    rintro ⟨i₁, j₁, l₁⟩ ⟨i₂, j₂, l₂⟩ hne
    have hdisj : ∀ {S : Finset ℤ} {a b : Fin k} {x : ℤ},
        x ∈ sortedBlock S blkSize a.val → x ∈ sortedBlock S blkSize b.val → a = b :=
      fun ha hb => by_contra fun h =>
        Finset.disjoint_left.mp (sortedBlock_disjoint (Fin.val_ne_of_ne h)) ha hb
    refine Finset.disjoint_left.mpr fun ⟨a, b', c⟩ h1 h2 => ?_
    simp only [threeSetSols, mem_filter, mem_product] at h1 h2
    exact hne (Prod.ext (hdisj h1.1.1 h2.1.1)
      (Prod.ext (hdisj h1.1.2.1 h2.1.2.1) (hdisj h1.1.2.2 h2.1.2.2)))
  have hcov : totalSols ⊆ (initList.map threeSetSols).foldr (· ∪ ·) ∅ := fun ⟨a, b', c⟩ hs => by
    simp only [totalSols, mem_filter, mem_product] at hs
    obtain ⟨i, hi⟩ := exists_sortedBlock_of_mem hblk hA hs.1.1
    obtain ⟨j, hj⟩ := exists_sortedBlock_of_mem hblk hB hs.1.2.1
    obtain ⟨ℓ, hℓ⟩ := exists_sortedBlock_of_mem hblk hC hs.1.2.2
    have hfeas : (i, j, ℓ) ∈ feas := mem_filter.mpr ⟨mem_univ _, ⟨a, hi⟩, ⟨b', hj⟩, ⟨c, hℓ⟩,
      (add_le_add (add_le_add (min'_le _ a hi) (min'_le _ b' hj)) (min'_le _ c hℓ)).trans_eq hs.2,
      hs.2.symm.trans_le (add_le_add (add_le_add (le_max' _ a hi) (le_max' _ b' hj))
        (le_max' _ c hℓ))⟩
    let box : ThreeSets (Finset ℤ) := ⟨sortedBlock A blkSize i.val,
      sortedBlock B blkSize j.val, sortedBlock C blkSize ℓ.val⟩
    have hmem_box : (a, b', c) ∈ threeSetSols box :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj, hℓ⟩⟩, hs.2⟩
    exact Cslib.ForMathlib.Finset.mem_foldr_union_of_mem hmem_box <| List.mem_map_of_mem <|
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(i, j, ℓ), Finset.mem_toList.mpr hfeas, rfl⟩,
        (horacle _ _ _).mpr ((threeSetSols_nonempty_iff _).mp ⟨_, hmem_box⟩)⟩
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
  have hn_le : n ≤ k * blkSize := by
    have := Nat.div_add_mod (n + k - 1) k
    have := Nat.mod_lt (n + k - 1) (by omega : 0 < k)
    dsimp only [blkSize]
    rw [mul_add, mul_one]
    omega
  obtain ⟨hinit_pw, hinit_all, hinit_sum⟩ :=
    feasibleBoxes_cover_spec oracle horacle (Nat.succ_pos _) (hA.trans hn_le) (hB.trans hn_le)
      (hC.trans hn_le)
  have hstart_inv : BoxListInv totalSols T blkSize blkSize
      (((feasibleBlockTriples A B C k blkSize).toList.map fun (i, j, ℓ) =>
        (⟨sortedBlock A blkSize i.val, sortedBlock B blkSize j.val,
          sortedBlock C blkSize ℓ.val⟩ : ThreeSets (Finset ℤ))).filter
        (fun b => oracle b.first b.second b.third) |>.take T) :=
    ⟨List.length_take.trans_le (min_le_left _ _), hinit_pw.sublist (List.take_sublist _ _),
      fun b hb => hinit_all b (List.mem_of_mem_take hb),
      min_le_sum_take (fun u hu => (hinit_all u hu).2.1) ((min_le_right _ _).trans hinit_sum)⟩
  obtain ⟨hfin_inv, hcalls_le, hq_rounds⟩ :=
    runHalvingRounds_preserves horacle (Nat.clog 2 blkSize) blkSize _ hstart_inv
  have hwidth_le1 : (blkSize + 2 ^ Nat.clog 2 blkSize - 1) / 2 ^ Nat.clog 2 blkSize ≤ 1 := by
    have hpow : blkSize ≤ 2 ^ Nat.clog 2 blkSize := Nat.le_pow_clog (by decide) blkSize
    have hpos : 0 < 2 ^ Nat.clog 2 blkSize := Nat.two_pow_pos _
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))
  refine ⟨hfin_inv.1, hfin_inv.2.1, fun b hb => ?_,
    Cslib.ForMathlib.Finset.foldr_union_subset fun s hs => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
      exact (hfin_inv.2.2.1 b hb).1,
    ?_, ?_, fun q hq => ?_⟩
  · obtain ⟨hsub, hne, h1, h2, h3⟩ := hfin_inv.2.2.1 b hb
    exact ⟨hsub, hne, h1.trans hwidth_le1, h2, h3⟩
  · rw [Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise (List.pairwise_map.mpr hfin_inv.2.1),
      List.map_map]
    exact hfin_inv.2.2.2
  · rw [List.length_append, List.length_map, Finset.length_toList]
    exact Nat.add_le_add (card_feasibleBlockTriples_le A B C k blkSize) hcalls_le
  · rcases List.mem_append.mp hq with hqi | hqr
    · obtain ⟨⟨i, j, ℓ⟩, _, rfl⟩ := List.mem_map.mp hqi
      exact ⟨card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _, card_sortedBlock_le _ _ _⟩
    · exact hq_rounds q hqr

/-- Exact real-exponent identity for Lemma 5.2:
`T * (n / √T) ^ (2 - ε) = n ^ (2 - ε) * T ^ (ε / 2)`. -/
theorem listing_to_decision_exponent {n T ε : ℝ} (hn : 0 < n) (hT : 0 < T) :
    T * (n / Real.sqrt T) ^ (2 - ε) = n ^ (2 - ε) * T ^ (ε / 2) := by
  rw [Real.sqrt_eq_rpow, Real.div_rpow hn.le (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le,
    div_eq_mul_inv, ← Real.rpow_neg hT.le]
  calc T * (n ^ (2 - ε) * T ^ (-((1 / 2) * (2 - ε))))
      = n ^ (2 - ε) * (T ^ (1 : ℝ) * T ^ (-((1 / 2) * (2 - ε)))) := by
        rw [Real.rpow_one]
        ring
    _ = n ^ (2 - ε) * T ^ (1 + -((1 / 2) * (2 - ε))) := by rw [← Real.rpow_add hT]
    _ = n ^ (2 - ε) * T ^ (ε / 2) := congrArg (fun e => n ^ (2 - ε) * T ^ e) (by ring)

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
  exact ⟨(le_min le_rfl (Finset.card_pos.mpr ⟨(1, 2, -3), by decide⟩)).trans hspec.2.2.2.2.1,
    hspec.2.2.2.2.2.1.trans (by decide)⟩

end Cslib.Algorithms.ThreeSum.RealToInt
