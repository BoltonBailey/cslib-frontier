/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.FranklWilson
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Foundations.Data.List.IsSortedLT
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# The Frankl–Wilson graph is strongly explicit

The Frankl–Wilson graph
`Cslib.ForMathlib.SimpleGraph.franklWilsonGraph (Fin (p ^ 3)) p (p ^ 2 - 1)` has `C(p³, p² - 1)`
vertices and neither a clique nor an independent set of more than `C(p³, p - 1)` vertices
(`Cslib.ForMathlib.SimpleGraph.choose_lt_ramseyNumber_franklWilson`) [FranklWilson1981]. It is
strongly explicit in the sense of `CslibFrontier.Computability.Complexity.ExplicitRamsey`:

* a vertex, a `d`-subset of `Fin n`, is named by the list of its elements in increasing order
  (`Cslib.ExplicitRamsey.subsetLabel`), and the names are exactly the strictly increasing lists of
  length `d` with entries below `n` (`Cslib.ExplicitRamsey.subsetLabel_injective`,
  `Cslib.ExplicitRamsey.range_subsetLabel`);
* the names are recognized by `Cslib.ExplicitRamsey.isSubsetLabel` in polynomial time with binary
  naturals (`Cslib.ExplicitRamsey.computableInPolyTime_isSubsetLabel`);
* two vertices are adjacent exactly when the number of entries of the first name occurring in the
  second is not congruent to `d` mod `p`
  (`Cslib.ExplicitRamsey.franklWilsonGraph_adj_iff_subsetAdj`), which is polynomial time
  (`Cslib.ExplicitRamsey.computableInPolyTime_subsetAdj`).

For the Frankl–Wilson parameters, `Cslib.ExplicitRamsey.franklWilsonIsLabel` and
`Cslib.ExplicitRamsey.franklWilsonAdj` take only the prime `p`, and one machine serves every `p`
(`Cslib.ExplicitRamsey.computableInPolyTime_franklWilsonIsLabel`,
`Cslib.ExplicitRamsey.computableInPolyTime_franklWilsonAdj`). A name has `p² - 1` entries of
`O(log p)` bits, so its length is `O(p² log p) = O(log N)` for `N = C(p³, p² - 1)` vertices, and
both predicates run in time polylogarithmic in `N`.

## Main definitions

* `Cslib.ExplicitRamsey.SubsetLabelQuery`, `Cslib.ExplicitRamsey.SubsetAdjQuery`,
  `Cslib.ExplicitRamsey.FranklWilsonAdjQuery`: query records for vertex-label recognition and
  adjacency, together with their binary-natural encodings
  `Cslib.ExplicitRamsey.encSubsetLabelQuery`, `Cslib.ExplicitRamsey.encSubsetAdjQuery` and
  `Cslib.ExplicitRamsey.encFranklWilsonAdjQuery`.
* `Cslib.ExplicitRamsey.subsetLabel`: the name of a `d`-subset of `Fin n`.
* `Cslib.ExplicitRamsey.isSubsetLabel`, `Cslib.ExplicitRamsey.subsetAdj`: recognition and
  Frankl–Wilson adjacency on names, for general `n`, `d` and `p`.
* `Cslib.ExplicitRamsey.franklWilsonIsLabel`, `Cslib.ExplicitRamsey.franklWilsonAdj`: the same for
  `n = p³` and `d = p² - 1`, from `p` alone.

## Main results

* `Cslib.ExplicitRamsey.subsetLabel_injective`, `Cslib.ExplicitRamsey.range_subsetLabel`: names
  are a bijection onto the strictly increasing lists of length `d` below `n`.
* `Cslib.ExplicitRamsey.franklWilsonGraph_adj_iff_subsetAdj`,
  `Cslib.ExplicitRamsey.franklWilsonGraph_adj_iff_franklWilsonAdj`: adjacency on names.
* `Cslib.ExplicitRamsey.computableInPolyTime_isSubsetLabel`,
  `Cslib.ExplicitRamsey.computableInPolyTime_subsetAdj`,
  `Cslib.ExplicitRamsey.computableInPolyTime_franklWilsonIsLabel`,
  `Cslib.ExplicitRamsey.computableInPolyTime_franklWilsonAdj`: all four predicates are polynomial
  time.

## References

* [P. Frankl, R. M. Wilson, *Intersection theorems with geometric consequences*][FranklWilson1981]
-/

public section

open Finset SimpleGraph Cslib.ForMathlib.SimpleGraph Turing.MultiTapeTM
open Cslib.ForMathlib.List (isSortedLT isSortedLT_iff)

namespace Cslib.ExplicitRamsey

/-- A query asking whether `entries` names a `size`-subset of `Fin bound`. -/
@[ext]
structure SubsetLabelQuery : Type where
  /-- Strict upper bound `n` on entries, giving the ground set `Fin n`. -/
  bound : ℕ
  /-- Target subset size `d`. -/
  size : ℕ
  /-- Candidate vertex label `l`. -/
  entries : List ℕ

/-- Binary-natural encoding of `SubsetLabelQuery`: `bound`, `size` and `entries`, in that order,
with `bound` and `size` framed. -/
enc_structure encSubsetLabelQuery : SubsetLabelQuery where
  bound : encNat,
  size : encNat,
  entries : (encList encNat)

/-- Recognizes names of `d`-subsets of `Fin n`: strictly increasing lists of length `d` with
entries below `n`. -/
@[expose] def isSubsetLabel (q : SubsetLabelQuery) : Bool :=
  decide (q.entries.length = q.size) && isSortedLT q.entries &&
    q.entries.all fun x => decide (x < q.bound)

/-- A query asking whether vertex labels `first` and `second` are adjacent in the Frankl–Wilson
graph with modulus `modulus` and excluded intersection residue `residue`. -/
@[ext]
structure SubsetAdjQuery : Type where
  /-- Modulus `p` for the intersection-size congruence. -/
  modulus : ℕ
  /-- Excluded intersection residue `d` modulo `modulus`. -/
  residue : ℕ
  /-- First vertex label `a`. -/
  first : List ℕ
  /-- Second vertex label `b`. -/
  second : List ℕ

/-- Binary-natural encoding of `SubsetAdjQuery`: `modulus`, `residue`, `first` and `second`, in
that order, with the first three fields framed. -/
enc_structure encSubsetAdjQuery : SubsetAdjQuery where
  modulus : encNat,
  residue : encNat,
  first : (encList encNat),
  second : (encList encNat)

/-- Frankl–Wilson adjacency on names: whether the number of entries of the first name occurring in
the second is not congruent to `residue` mod `modulus`. -/
@[expose] def subsetAdj (q : SubsetAdjQuery) : Bool :=
  (q.first.filter fun x => decide (x ∈ q.second)).length % q.modulus != q.residue % q.modulus

/-- A query asking whether vertex labels `first` and `second` are adjacent in the Frankl–Wilson
graph for `prime`. -/
@[ext]
structure FranklWilsonAdjQuery : Type where
  /-- Prime parameter `p` of the Frankl–Wilson graph. -/
  prime : ℕ
  /-- First vertex label `a`. -/
  first : List ℕ
  /-- Second vertex label `b`. -/
  second : List ℕ

@[expose] section

deriving instance DecidableEq for SubsetLabelQuery, SubsetAdjQuery, FranklWilsonAdjQuery

end

/-- Binary-natural encoding of `FranklWilsonAdjQuery`: `prime`, `first` and `second`, in that
order, with `prime` and `first` framed. -/
enc_structure encFranklWilsonAdjQuery : FranklWilsonAdjQuery where
  prime : encNat,
  first : (encList encNat),
  second : (encList encNat)

/-- Recognizes names of vertices of the Frankl–Wilson graph for the prime `p`: the
`(p² - 1)`-subsets of `Fin (p ^ 3)`. The input is `(p, l)`. -/
@[expose] def franklWilsonIsLabel (q : ℕ × List ℕ) : Bool :=
  isSubsetLabel { bound := q.1 ^ 3, size := q.1 ^ 2 - 1, entries := q.2 }

/-- Adjacency on names in the Frankl–Wilson graph for the prime `p`. -/
@[expose] def franklWilsonAdj (q : FranklWilsonAdjQuery) : Bool :=
  subsetAdj { modulus := q.prime, residue := q.prime ^ 2 - 1, first := q.first, second := q.second }

/-- The name of a `d`-subset of `Fin n`: its elements in increasing order. -/
def subsetLabel {n d : ℕ} (s : {s : Finset (Fin n) // #s = d}) : List ℕ :=
  (s.val.sort).map Fin.val

private theorem sortedLT_subsetLabel {n d : ℕ} (s : {s : Finset (Fin n) // #s = d}) :
    (subsetLabel s).SortedLT := by
  rw [subsetLabel, List.sortedLT_iff_isChain, List.isChain_map]
  exact List.sortedLT_iff_isChain.1 (sortedLT_sort s.val)

private theorem mem_subsetLabel {n d : ℕ} (s : {s : Finset (Fin n) // #s = d}) (x : Fin n) :
    (x : ℕ) ∈ subsetLabel s ↔ x ∈ s.val := by
  rw [subsetLabel, List.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ => Fin.ext hyx ▸ (mem_sort _).1 hy, fun h => ⟨x, (mem_sort _).2 h, rfl⟩⟩

/-- Distinct vertices have distinct names. -/
theorem subsetLabel_injective {n d : ℕ} : Function.Injective (subsetLabel (n := n) (d := d)) := by
  intro s t h
  apply Subtype.ext
  ext x
  rw [← mem_subsetLabel s x, ← mem_subsetLabel t x, h]

/-- The names of the `d`-subsets of `Fin n` are exactly the lists accepted by `isSubsetLabel`, the
strictly increasing lists of length `d` with entries below `n`. -/
theorem range_subsetLabel (n d : ℕ) :
    Set.range (subsetLabel (n := n) (d := d)) =
      {l | isSubsetLabel { bound := n, size := d, entries := l } = true} := by
  ext l
  simp only [Set.mem_range, Set.mem_ofPred_eq, isSubsetLabel, Bool.and_eq_true, decide_eq_true_eq,
    isSortedLT_iff, List.all_eq_true]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⟨?_, sortedLT_subsetLabel s⟩, fun x hx => ?_⟩
    · rw [subsetLabel, List.length_map, length_sort, s.property]
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.isLt
  · rintro ⟨⟨hlen, hsort⟩, hlt⟩
    let u : Finset (Fin n) := univ.filter fun i => (i : ℕ) ∈ l
    have hmem (a : ℕ) : a ∈ (u.sort).map Fin.val ↔ a ∈ l := by
      rw [List.mem_map]
      exact ⟨fun ⟨y, hy, hya⟩ => hya ▸ (mem_filter.1 ((mem_sort _).1 hy)).2,
        fun ha => ⟨⟨a, hlt a ha⟩, (mem_sort _).2 (mem_filter.2 ⟨mem_univ _, ha⟩), rfl⟩⟩
    have heq : (u.sort).map Fin.val = l :=
      (sortedLT_subsetLabel ⟨u, rfl⟩).eq_of_mem_iff hsort hmem
    exact ⟨⟨u, by rw [← length_sort (· ≤ ·), ← List.length_map (f := Fin.val), heq, hlen]⟩, heq⟩

private theorem card_inter_eq_length {n d : ℕ} (s t : {s : Finset (Fin n) // #s = d}) :
    #(s.val ∩ t.val) = ((subsetLabel s).filter fun x => decide (x ∈ subsetLabel t)).length := by
  have hnd : ((subsetLabel s).filter fun x => decide (x ∈ subsetLabel t)).Nodup :=
    (List.Nodup.map Fin.val_injective (sort_nodup s.val _)).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, Fin.valEmbedding_apply, mem_inter, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨y, ⟨hys, hyt⟩, rfl⟩
    exact ⟨(mem_subsetLabel s y).2 hys, (mem_subsetLabel t y).2 hyt⟩
  · rintro ⟨hxs, hxt⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (show x ∈ (s.val.sort (· ≤ ·)).map Fin.val from hxs)
    exact ⟨y, ⟨(mem_subsetLabel s y).1 hxs, (mem_subsetLabel t y).1 hxt⟩, rfl⟩

/-- Adjacency in the Frankl–Wilson graph on the `d`-subsets of `Fin n` is `subsetAdj` on names. -/
theorem franklWilsonGraph_adj_iff_subsetAdj {n p d : ℕ} (s t : {s : Finset (Fin n) // #s = d}) :
    (franklWilsonGraph (Fin n) p d).Adj s t ↔
      subsetAdj { modulus := p, residue := d, first := subsetLabel s, second := subsetLabel t } =
        true := by
  rw [franklWilsonGraph_adj, card_inter_eq_length, subsetAdj, bne_iff_ne]

/-- Adjacency in the Frankl–Wilson graph for the prime `p` is `franklWilsonAdj` on names. -/
theorem franklWilsonGraph_adj_iff_franklWilsonAdj {p : ℕ}
    (s t : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1}) :
    (franklWilsonGraph (Fin (p ^ 3)) p (p ^ 2 - 1)).Adj s t ↔
      franklWilsonAdj { prime := p, first := subsetLabel s, second := subsetLabel t } = true :=
  franklWilsonGraph_adj_iff_subsetAdj s t

/-- Names are recognized in polynomial time in the binary lengths of `n`, `d` and the name. -/
theorem computableInPolyTime_isSubsetLabel :
    ComputableInPolyTime isSubsetLabel encSubsetLabelQuery encBool := by
  unfold isSubsetLabel isSortedLT
  fun_prop

/-- Adjacency on names is polynomial time in the binary lengths of `p`, `d` and the two names. -/
theorem computableInPolyTime_subsetAdj :
    ComputableInPolyTime subsetAdj encSubsetAdjQuery encBool := by
  unfold subsetAdj
  have hleft := ComputableInPolyTime.binary_mod' (input := encSubsetAdjQuery)
    (left := fun q => (q.first.filter fun x => decide (x ∈ q.second)).length)
    (right := SubsetAdjQuery.modulus) (by fun_prop) (by fun_prop)
  have hright := ComputableInPolyTime.binary_mod' (input := encSubsetAdjQuery)
    (left := SubsetAdjQuery.residue) (right := SubsetAdjQuery.modulus) (by fun_prop) (by fun_prop)
  fun_prop

/-- Names of vertices of the Frankl–Wilson graph are recognized in polynomial time, uniformly in
the prime `p`. -/
theorem computableInPolyTime_franklWilsonIsLabel :
    ComputableInPolyTime franklWilsonIsLabel (encProd encNat (encList encNat)) encBool := by
  unfold franklWilsonIsLabel
  exact computableInPolyTime_isSubsetLabel.comp (by fun_prop)

/-- Adjacency in the Frankl–Wilson graph is polynomial time on names, uniformly in the prime `p`. -/
theorem computableInPolyTime_franklWilsonAdj :
    ComputableInPolyTime franklWilsonAdj encFranklWilsonAdjQuery encBool := by
  unfold franklWilsonAdj
  exact computableInPolyTime_subsetAdj.comp (by fun_prop)

end Cslib.ExplicitRamsey

end
