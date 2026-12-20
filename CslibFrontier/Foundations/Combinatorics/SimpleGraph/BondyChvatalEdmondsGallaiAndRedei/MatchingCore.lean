/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Computable Finset Matchings, Induced Components, and Symmetric-Difference Flips

Zero-`Real` foundational layer for the Edmonds–Gallai decomposition and Petersen's matching
theorem: computable `Finset (Sym2 V)` edge matchings, maximum-matching size, the canonical
Gallai–Edmonds partition `(gallaiD, gallaiA, gallaiC)`, factor-criticality, computable induced
connected components (`iterInducedNbh`, `inducedCompFinsets`), and the symmetric-difference
component-flip lemma (`symmDiff_component_flip`).

## Main definitions

* `Cslib.Combinatorics.HamiltonianAndGallai.IsEdgeMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.matchedFinset`,
  `Cslib.Combinatorics.HamiltonianAndGallai.IsPerfEdgeMatching`,
  `Cslib.Combinatorics.HamiltonianAndGallai.maxMatchingSize`,
  `Cslib.Combinatorics.HamiltonianAndGallai.IsMaxEdgeMatching`: computable `Finset`-based matching
  API.
* `Cslib.Combinatorics.HamiltonianAndGallai.gallaiD`,
  `Cslib.Combinatorics.HamiltonianAndGallai.gallaiA`,
  `Cslib.Combinatorics.HamiltonianAndGallai.gallaiC`,
  `Cslib.Combinatorics.HamiltonianAndGallai.IsFactorCritical`: canonical Gallai–Edmonds partition
  and factor-criticality predicate.
* `Cslib.Combinatorics.HamiltonianAndGallai.iterInducedNbh`,
  `Cslib.Combinatorics.HamiltonianAndGallai.inducedCompFinsets`: computable connected components of
  an induced subgraph `G[S]`.
* `Cslib.Combinatorics.HamiltonianAndGallai.InducedCompProps`,
  `Cslib.Combinatorics.HamiltonianAndGallai.SymmDiffComponentFlip`,
  `Cslib.Combinatorics.HamiltonianAndGallai.GallaiPartitionProps`: `Prop`-valued structures
  packaging component properties, symmetric-difference flip invariants, and Gallai partition
  invariants.

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.mem_inducedCompFinsets_props`,
  `Cslib.Combinatorics.HamiltonianAndGallai.inducedCompFinsets_pairwiseDisjoint`: partition and
  connectivity properties of `inducedCompFinsets`.
* `Cslib.Combinatorics.HamiltonianAndGallai.matchedFinset_card_eq_two_mul`: cardinality
  identity for edge matchings.
* `Cslib.Combinatorics.HamiltonianAndGallai.symmDiff_component_flip`: flipping two matchings on a
  connected component `Q` of their symmetric difference swaps matched vertices on `Q` while keeping
  at most two endpoints with mismatched coverage (`D₁.card + D₂.card ≤ 2`).
* `Cslib.Combinatorics.HamiltonianAndGallai.gallai_partition_props`: pairwise disjointness,
  exhaustiveness, and absence of `D–C` edges in `(gallaiD, gallaiA, gallaiC)`.

## Implementation notes

Working with computable `Finset (Sym2 V)` matchings and `Finset V` induced components avoids
`Quotient`-based `ConnectedComponent` overhead during inductive matching flips. The `Prop`-valued
structures `InducedCompProps`, `SymmDiffComponentFlip`, and `GallaiPartitionProps` package
multi-conjunct invariants with named fields while remaining compatible with positional
destructuring.

## References

* T. Gallai, *Kritische Graphen II*, Magyar Tud. Akad. Mat. Kutató Int. Közl. **8** (1963),
  373–395; *Maximale Systeme unabhängiger Kanten*, ibid. **9** (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. **17** (1965), 449–467.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §24.4b (pp. 423–425).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators
open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)

universe u

/-! ### Core matching, Gallai–Edmonds partition, and induced-component definitions -/

/-- A finset of edges `M ⊆ G.edgeFinset` whose distinct elements are pairwise vertex-disjoint. -/
@[expose] def IsEdgeMatching {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

instance instDecidablePredIsEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsEdgeMatching G) :=
  fun _ => by
    unfold IsEdgeMatching
    infer_instance

/-- The finset of vertices incident to some edge in `M`. -/
@[expose] def matchedFinset {V : Type u} [Fintype V] [DecidableEq V]
    (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v : V => ∃ e ∈ M, v ∈ e)

/-- A perfect edge matching covering all vertices of `G`. -/
@[expose] def IsPerfEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  IsEdgeMatching G M ∧ matchedFinset M = Finset.univ

/-- The maximum cardinality `ν(G)` of an edge matching in `G`. -/
@[expose] def maxMatchingSize {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ((G.edgeFinset.powerset.filter (IsEdgeMatching G)).image Finset.card).max'
    (Finset.image_nonempty.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, Finset.empty_subset _,
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩)

/-- An edge matching of `G` attaining `maxMatchingSize G`. -/
@[expose] def IsMaxEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  IsEdgeMatching G M ∧ M.card = maxMatchingSize G

instance instDecidablePredIsMaxEdgeMatching {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsMaxEdgeMatching G) :=
  fun _ => by
    unfold IsMaxEdgeMatching
    infer_instance

/-- The Gallai–Edmonds set `D(G)` of vertices missed by at least one maximum matching of `G`. -/
@[expose] def gallaiD {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V =>
    ∃ M ∈ G.edgeFinset.powerset.filter (IsMaxEdgeMatching G), v ∉ matchedFinset M)

/-- The Gallai–Edmonds set `A(G)` of vertices outside `D(G)` having a neighbor in `D(G)`. -/
@[expose] def gallaiA {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (Finset.univ \ gallaiD G).filter (fun a : V => ∃ d ∈ gallaiD G, G.Adj a d)

/-- The Gallai–Edmonds set `C(G)` of remaining vertices outside `D(G) ∪ A(G)`. -/
@[expose] def gallaiC {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ \ (gallaiD G ∪ gallaiA G)

/-- A finite simple graph `H` is factor-critical if it is nonempty and deleting any single vertex
leaves a graph with a perfect matching. -/
@[expose] def IsFactorCritical {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  Nonempty W ∧ ∀ v : W,
    letI : DecidableRel (H.induce ((Finset.univ.erase v : Finset W) : Set W)).Adj :=
      fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
    ∃ M, IsPerfEdgeMatching (H.induce ((Finset.univ.erase v : Finset W) : Set W)) M

/-- Iterated neighborhood expansion inside `S` for computing connected components of `G[S]`. -/
@[expose] def iterInducedNbh {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ → Finset V → Finset V
  | 0, A => A
  | k + 1, A => iterInducedNbh G S k (A ∪ A.biUnion fun u => S.filter fun v => G.Adj u v)

/-- The finset of vertex sets of connected components of the induced subgraph `G[S]`. -/
@[expose] def inducedCompFinsets {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Finset V) :=
  S.image fun v => iterInducedNbh G S S.card {v}

/-! ### Induced connected component properties -/

section InducedComponents

variable {V : Type u} [DecidableEq V]

/-- `iterInducedNbh` preserves subsets of `S`. -/
lemma iterInducedNbh_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (k : ℕ) (A : Finset V), A ⊆ S → iterInducedNbh G S k A ⊆ S
  | 0, _, hA => hA
  | k + 1, A, hA => by
    refine iterInducedNbh_subset G S k _ ?_
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hA hx
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨_, _, hv⟩ := hx
      exact (Finset.mem_filter.mp hv).left

/-- Every seed set `A` is contained in `iterInducedNbh G S k A`. -/
lemma subset_iterInducedNbh
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (k : ℕ) (A : Finset V), A ⊆ iterInducedNbh G S k A
  | 0, _ => Finset.Subset.refl _
  | k + 1, _ => Finset.Subset.trans Finset.subset_union_left (subset_iterInducedNbh G S k _)

/-- `iterInducedNbh` is monotone in its initial seed set. -/
lemma iterInducedNbh_mono_init
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (k : ℕ) {A B : Finset V}, A ⊆ B → iterInducedNbh G S k A ⊆ iterInducedNbh G S k B
  | 0, _, _, hAB => hAB
  | k + 1, A, B, hAB => by
    refine iterInducedNbh_mono_init G S k ?_
    intro x hx
    rw [Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (hAB hx)
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨u, hu, hv⟩ := hx
      exact Or.inr (Finset.mem_biUnion.mpr ⟨u, hAB hu, hv⟩)

private lemma iterInducedNbh_add
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (j k : ℕ) (A : Finset V),
      iterInducedNbh G S (j + k) A = iterInducedNbh G S k (iterInducedNbh G S j A)
  | 0, k, A => by simp only [Nat.zero_add, iterInducedNbh]
  | j + 1, k, A => by
    have hsum : j + 1 + k = (j + k) + 1 := by omega
    rw [hsum]
    exact iterInducedNbh_add G S j k _

private lemma iterInducedNbh_fixed
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {A : Finset V}
    (hfix : A ∪ A.biUnion (fun u => S.filter fun v => G.Adj u v) = A) :
    ∀ k : ℕ, iterInducedNbh G S k A = A
  | 0 => rfl
  | k + 1 => by
    simp only [iterInducedNbh, hfix]
    exact iterInducedNbh_fixed G S hfix k

private lemma iterInducedNbh_closed_of_card
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∀ u ∈ iterInducedNbh G S S.card {v}, ∀ w ∈ S, G.Adj u w →
      w ∈ iterInducedNbh G S S.card {v} := by
  let step : Finset V → Finset V := fun A => A ∪ A.biUnion fun u => S.filter fun w => G.Adj u w
  have hex : ∃ k < S.card, step (iterInducedNbh G S k {v}) = iterInducedNbh G S k {v} := by
    by_contra hnone
    push Not at hnone
    have hgrow : ∀ k ≤ S.card, k + 1 ≤ (iterInducedNbh G S k {v}).card := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [iterInducedNbh, Finset.card_singleton, le_refl]
      | succ k ih =>
        intro hk
        have hstep_eq : iterInducedNbh G S (k + 1) {v} = step (iterInducedNbh G S k {v}) := by
          rw [iterInducedNbh_add G S k 1 {v}]
          rfl
        have hsub : iterInducedNbh G S k {v} ⊂ step (iterInducedNbh G S k {v}) := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨Finset.subset_union_left, (hnone k (by omega)).symm⟩
        rw [hstep_eq]
        have hlt := Finset.card_lt_card hsub
        have ihk := ih (by omega)
        omega
    have hbig := hgrow S.card le_rfl
    have hle : (iterInducedNbh G S S.card {v}).card ≤ S.card :=
      Finset.card_le_card
        (iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hv))
    omega
  obtain ⟨k, hklt, hfix⟩ := hex
  have hstat : iterInducedNbh G S S.card {v} = iterInducedNbh G S k {v} := by
    have hsum : S.card = k + (S.card - k) := by omega
    rw [hsum, iterInducedNbh_add, iterInducedNbh_fixed G S hfix]
  rw [hstat]
  intro u hu w hw hadj
  rw [← hfix]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨u, hu, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩)

private lemma mem_iterInducedNbh_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∀ (k : ℕ) (A : Finset V), (∀ x ∈ A, ∃ hx : x ∈ S,
        (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨x, hx⟩) →
      ∀ w ∈ iterInducedNbh G S k A,
        ∃ hw : w ∈ S, (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩
  | 0, A, hA, w, hw => hA w hw
  | k + 1, A, hA, w, hw => by
    refine mem_iterInducedNbh_reachable G S hv k _ ?_ w hw
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hA x hx
    · rw [Finset.mem_biUnion] at hx
      obtain ⟨u, hu, hfx⟩ := hx
      rw [Finset.mem_filter] at hfx
      obtain ⟨huS, hr⟩ := hA u hu
      exact ⟨hfx.left, hr.trans (SimpleGraph.Adj.reachable hfx.right)⟩

/-- Membership in `iterInducedNbh G S S.card {v}` is equivalent to reachability in `G[S]`. -/
lemma mem_iterInducedNbh_iff_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v w : V} (hv : v ∈ S) (hw : w ∈ S) :
    w ∈ iterInducedNbh G S S.card {v} ↔ (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  constructor
  · intro hmem
    have hA : ∀ x ∈ ({v} : Finset V), ∃ hx : x ∈ S,
        (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨x, hx⟩ := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact ⟨hv, SimpleGraph.Reachable.refl _⟩
    exact (mem_iterInducedNbh_reachable G S hv S.card {v} hA w hmem).snd
  · intro hreach
    exact imp_of_adj hreach (P := fun x => x.val ∈ iterInducedNbh G S S.card {v})
      (fun x y hadj hx => iterInducedNbh_closed_of_card G S hv x.val hx y.val y.property hadj)
      (subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v))

/-- Any vertex `u` in the component of `v` generates the same component finset. -/
lemma iterInducedNbh_eq_of_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v u : V} (hv : v ∈ S)
    (hu : u ∈ iterInducedNbh G S S.card {v}) :
    iterInducedNbh G S S.card {u} = iterInducedNbh G S S.card {v} := by
  have huS : u ∈ S :=
    iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hv) hu
  have hru : (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨u, huS⟩ :=
    (mem_iterInducedNbh_iff_reachable G S hv huS).mp hu
  ext w
  by_cases hwS : w ∈ S
  · rw [mem_iterInducedNbh_iff_reachable G S huS hwS, mem_iterInducedNbh_iff_reachable G S hv hwS]
    exact ⟨fun hr => hru.trans hr, fun hr => hru.symm.trans hr⟩
  · constructor <;> intro hmem
    · exact False.elim (hwS (iterInducedNbh_subset G S S.card {u}
        (Finset.singleton_subset_iff.mpr huS) hmem))
    · exact False.elim (hwS (iterInducedNbh_subset G S S.card {v}
        (Finset.singleton_subset_iff.mpr hv) hmem))

/-- Properties satisfied by every connected component finset `K ∈ inducedCompFinsets G S`. -/
structure InducedCompProps (G : SimpleGraph V) (S K : Finset V) : Prop where
  /-- Every component is nonempty. -/
  nonempty : K.Nonempty
  /-- Every component is contained in `S`. -/
  subset : K ⊆ S
  /-- No edge of `G` leaves `K` into `S \ K`. -/
  closed : ∀ u ∈ K, ∀ w ∈ S, G.Adj u w → w ∈ K
  /-- The induced subgraph `G[K]` is connected. -/
  connected : (G.induce (K : Set V)).Connected

/-- Every element of `inducedCompFinsets G S` is a nonempty, closed, connected subset of `S`. -/
lemma mem_inducedCompFinsets_props
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {K : Finset V}
    (hK : K ∈ inducedCompFinsets G S) : InducedCompProps G S K := by
  rw [inducedCompFinsets, Finset.mem_image] at hK
  obtain ⟨v, hvS, rfl⟩ := hK
  have hvK : v ∈ iterInducedNbh G S S.card {v} :=
    subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)
  have hsub : iterInducedNbh G S S.card {v} ⊆ S :=
    iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hvS)
  have hclosed := iterInducedNbh_closed_of_card G S hvS
  refine ⟨⟨v, hvK⟩, hsub, hclosed,
    { preconnected := fun a b => ?_, nonempty := ⟨⟨v, hvK⟩⟩ }⟩
  have haS : a.val ∈ S := hsub a.property
  have hbS : b.val ∈ S := hsub b.property
  have hrS : (G.induce (S : Set V)).Reachable ⟨a.val, haS⟩ ⟨b.val, hbS⟩ :=
    ((mem_iterInducedNbh_iff_reachable G S hvS haS).mp a.property).symm.trans
      ((mem_iterInducedNbh_iff_reachable G S hvS hbS).mp b.property)
  exact (hrS.induce_of_closed (S := {x | x.val ∈ (iterInducedNbh G S S.card {v} : Set V)})
    (fun x y hadj hx => hclosed x.val hx y.val y.property hadj) a.property b.property
    ).map_of_adj_reachable
      (fun x => (⟨x.val.val, x.property⟩ : ↥(iterInducedNbh G S S.card {v} : Set V)))
      fun _ _ hadj => SimpleGraph.Adj.reachable (G := G.induce _) hadj

/-- Distinct components in `inducedCompFinsets G S` are pairwise disjoint. -/
lemma inducedCompFinsets_pairwiseDisjoint
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ K₁ ∈ inducedCompFinsets G S, ∀ K₂ ∈ inducedCompFinsets G S, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
  intro K₁ hK₁ K₂ hK₂ hne
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [inducedCompFinsets, Finset.mem_image] at hK₁ hK₂
  obtain ⟨v₁, hv₁, rfl⟩ := hK₁
  obtain ⟨v₂, hv₂, rfl⟩ := hK₂
  have e1 := iterInducedNbh_eq_of_mem G S hv₁ hu1
  have e2 := iterInducedNbh_eq_of_mem G S hv₂ hu2
  exact hne (e1.symm.trans e2)

end InducedComponents

/-! ### Basic edge-matching cardinality and disjointness lemmas -/

section MatchingBasics

variable {V : Type u} [Fintype V]

/-- Every edge matching of `G` has cardinality at most `maxMatchingSize G`. -/
lemma matching_card_le_max [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    M.card ≤ maxMatchingSize G := by
  unfold maxMatchingSize
  exact Finset.le_max' _ M.card (Finset.mem_image.mpr ⟨M, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hM.left, hM⟩, rfl⟩)

/-- Every finite simple graph admits a maximum edge matching. -/
lemma exists_isMaxEdgeMatching [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ M : Finset (Sym2 V), IsMaxEdgeMatching G M := by
  have hmem := Finset.max'_mem
    ((G.edgeFinset.powerset.filter (IsEdgeMatching G)).image Finset.card)
    (Finset.image_nonempty.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, Finset.empty_subset _,
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩)
  rw [Finset.mem_image] at hmem
  obtain ⟨M, hMf, hMcard⟩ := hmem
  rw [Finset.mem_filter] at hMf
  exact ⟨M, hMf.right, hMcard⟩

/-- An edge matching `M` covers exactly `2 * M.card` vertices. -/
lemma matchedFinset_card_eq_two_mul [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    (matchedFinset M).card = 2 * M.card := by
  induction M using Finset.induction_on with
  | empty =>
    have hempty : matchedFinset (∅ : Finset (Sym2 V)) = ∅ := by
      ext v
      simp [matchedFinset]
    rw [hempty, Finset.card_empty, Finset.card_empty]
  | @insert e M heM ih =>
    have hM' : IsEdgeMatching G M :=
      ⟨Finset.Subset.trans (Finset.subset_insert e M) hM.left,
        fun e₁ h1 e₂ h2 => hM.right e₁ (Finset.mem_insert_of_mem h1) e₂
          (Finset.mem_insert_of_mem h2)⟩
    have ih' := ih hM'
    have heG : e ∈ G.edgeFinset := hM.left (Finset.mem_insert_self e M)
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
      have huv : u ≠ v := G.ne_of_adj heG
      have huM : u ∉ matchedFinset M := by
        intro hu
        rw [matchedFinset, Finset.mem_filter] at hu
        obtain ⟨e', he'M, hue'⟩ := hu.right
        have hne : s(u, v) ≠ e' := fun h => heM (h ▸ he'M)
        exact hM.right s(u, v) (Finset.mem_insert_self ..) e' (Finset.mem_insert_of_mem he'M)
          hne u ⟨Sym2.mem_mk_left u v, hue'⟩
      have hvM : v ∉ matchedFinset M := by
        intro hv
        rw [matchedFinset, Finset.mem_filter] at hv
        obtain ⟨e', he'M, hve'⟩ := hv.right
        have hne : s(u, v) ≠ e' := fun h => heM (h ▸ he'M)
        exact hM.right s(u, v) (Finset.mem_insert_self ..) e' (Finset.mem_insert_of_mem he'M)
          hne v ⟨Sym2.mem_mk_right u v, hve'⟩
      have hEq : matchedFinset (insert s(u, v) M) = insert u (insert v (matchedFinset M)) := by
        ext x
        simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨e', rfl | he'M, hxe'⟩
          · rcases Sym2.mem_iff.mp hxe' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨e', he'M, hxe'⟩)
        · rintro (hx | hx | ⟨e', he'M, hxe'⟩)
          · exact ⟨s(u, v), Or.inl rfl, hx ▸ Sym2.mem_mk_left u v⟩
          · exact ⟨s(u, v), Or.inl rfl, hx ▸ Sym2.mem_mk_right u v⟩
          · exact ⟨e', Or.inr he'M, hxe'⟩
      rw [hEq]
      finset_card

/-- Any subset of an edge matching is an edge matching. -/
lemma edgeMatching_subset
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M' : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (hsub : M' ⊆ M) : IsEdgeMatching G M' :=
  ⟨hsub.trans hM.left, fun e₁ h1 e₂ h2 => hM.right e₁ (hsub h1) e₂ (hsub h2)⟩

/-- Uniqueness of the partner matched to `x` in an edge matching `M`. -/
lemma edgeMatching_eq_of_mk_mem
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) {x y₁ y₂ : V}
    (h1 : s(x, y₁) ∈ M) (h2 : s(x, y₂) ∈ M) : y₁ = y₂ := by
  by_contra hne
  have hne_e : s(x, y₁) ≠ s(x, y₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, hy1⟩
    · exact hne h
    · exact G.loopless.irrefl x (hy1 ▸ (SimpleGraph.mem_edgeFinset (G := G)).mp (hM.left h1))
  exact hM.right _ h1 _ h2 hne_e x ⟨Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩

end MatchingBasics

/-! ### Symmetric-difference component flip -/

section SymmDiffFlip

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The graph formed by the symmetric difference of two edge matchings `M₁, M₂`. -/
abbrev symmDiffGraph (M₁ M₂ : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((symmDiff M₁ M₂ : Finset (Sym2 V)) : Set (Sym2 V))

/-- Edges in `E` with both endpoints inside `Q`. -/
abbrev edgesWithin (E : Finset (Sym2 V)) (Q : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∀ v ∈ e, v ∈ Q

/-- Vertices of `Q` covered by `M₁` and left exposed by `M₂`. -/
abbrev matchedOnlyIn (M₁ M₂ : Finset (Sym2 V)) (Q : Finset V) : Finset V :=
  Q.filter fun v => v ∈ matchedFinset M₁ ∧ v ∉ matchedFinset M₂

/-- Invariants of flipping two matchings `M₁, M₂` along a connected component `Q` of their
symmetric difference. -/
structure SymmDiffComponentFlip (G : SimpleGraph V) [DecidableRel G.Adj]
    (M₁ M₂ : Finset (Sym2 V)) (Q : Finset V) : Prop where
  /-- Flipping `M₁` along `Q` yields a valid matching of `G`. -/
  isMatching₁ : IsEdgeMatching G (symmDiff M₁ (edgesWithin (symmDiff M₁ M₂) Q))
  /-- Flipping `M₂` along `Q` yields a valid matching of `G`. -/
  isMatching₂ : IsEdgeMatching G (symmDiff M₂ (edgesWithin (symmDiff M₁ M₂) Q))
  /-- Vertex coverage of the flipped `M₁` swaps to `M₂` on `Q` and keeps `M₁` outside `Q`. -/
  mem_matched₁ : ∀ v : V, v ∈ matchedFinset (symmDiff M₁ (edgesWithin (symmDiff M₁ M₂) Q)) ↔
    if v ∈ Q then v ∈ matchedFinset M₂ else v ∈ matchedFinset M₁
  /-- Vertex coverage of the flipped `M₂` swaps to `M₁` on `Q` and keeps `M₂` outside `Q`. -/
  mem_matched₂ : ∀ v : V, v ∈ matchedFinset (symmDiff M₂ (edgesWithin (symmDiff M₁ M₂) Q)) ↔
    if v ∈ Q then v ∈ matchedFinset M₁ else v ∈ matchedFinset M₂
  /-- Cardinality balance for the flipped `M₁`. -/
  card_eq₁ : 2 * (symmDiff M₁ (edgesWithin (symmDiff M₁ M₂) Q)).card +
      (matchedOnlyIn M₁ M₂ Q).card = 2 * M₁.card + (matchedOnlyIn M₂ M₁ Q).card
  /-- Cardinality balance for the flipped `M₂`. -/
  card_eq₂ : 2 * (symmDiff M₂ (edgesWithin (symmDiff M₁ M₂) Q)).card +
      (matchedOnlyIn M₂ M₁ Q).card = 2 * M₂.card + (matchedOnlyIn M₁ M₂ Q).card
  /-- A component of `symmDiff M₁ M₂` has at most two endpoints with differing coverage. -/
  card_diff_le_two : (matchedOnlyIn M₁ M₂ Q).card + (matchedOnlyIn M₂ M₁ Q).card ≤ 2

private lemma symmDiff_component_flip_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : IsEdgeMatching G M₁) (hM₂ : IsEdgeMatching G M₂)
    (Q : Finset V) (E_Q : Finset (Sym2 V))
    (hEQ_def : E_Q = edgesWithin (symmDiff M₁ M₂) Q)
    (hEQ_iff : ∀ e ∈ symmDiff M₁ M₂, (e ∈ E_Q ↔ ∃ v ∈ e, v ∈ Q)) :
    IsEdgeMatching G (symmDiff M₁ E_Q) ∧
    (∀ v : V, v ∈ matchedFinset (symmDiff M₁ E_Q) ↔
      if v ∈ Q then v ∈ matchedFinset M₂ else v ∈ matchedFinset M₁) ∧
    2 * (symmDiff M₁ E_Q).card + (matchedOnlyIn M₁ M₂ Q).card =
      2 * M₁.card + (matchedOnlyIn M₂ M₁ Q).card := by
  have hinc : ∀ v : V, ∀ e : Sym2 V, v ∈ e →
      (e ∈ symmDiff M₁ E_Q ↔ if v ∈ Q then e ∈ M₂ else e ∈ M₁) := by
    intro v e hve
    simp only [Finset.mem_symmDiff]
    by_cases hvQ : v ∈ Q
    · have hEQ_mem : e ∈ E_Q ↔ e ∈ symmDiff M₁ M₂ :=
        ⟨fun h => (Finset.mem_filter.mp (by rwa [hEQ_def] at h)).left,
          fun h => (hEQ_iff e h).mpr ⟨v, hve, hvQ⟩⟩
      simp only [hvQ, ite_true, hEQ_mem, Finset.mem_symmDiff]
      by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;> simp [h1, h2]
    · have hnotEQ : e ∉ E_Q := by
        intro h
        rw [hEQ_def] at h
        exact hvQ ((Finset.mem_filter.mp h).right v hve)
      simp only [hvQ, ite_false, hnotEQ, not_false_eq_true, and_true, false_and, or_false]
  have hM₁' : IsEdgeMatching G (symmDiff M₁ E_Q) := by
    refine ⟨fun e he => ?_, fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => ?_⟩
    · rcases Finset.mem_symmDiff.mp he with ⟨he1, _⟩ | ⟨heEQ, _⟩
      · exact hM₁.left he1
      · rcases Finset.mem_symmDiff.mp (Finset.mem_filter.mp (by rwa [hEQ_def] at heEQ)).left with
          ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hM₁.left h1
        · exact hM₂.left h2
    · rw [hinc v e₁ hv1] at h1
      rw [hinc v e₂ hv2] at h2
      by_cases hvQ : v ∈ Q <;> simp only [hvQ, ite_true, ite_false] at h1 h2
      · exact hM₂.right e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
      · exact hM₁.right e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
  have hcov : ∀ v : V, v ∈ matchedFinset (symmDiff M₁ E_Q) ↔
      if v ∈ Q then v ∈ matchedFinset M₂ else v ∈ matchedFinset M₁ := fun v => by
    by_cases hvQ : v ∈ Q <;>
      simp only [hvQ, ite_true, ite_false, matchedFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] <;>
      exact ⟨fun ⟨e, he, hve⟩ =>
          ⟨e, by simpa only [hvQ, ite_true, ite_false] using (hinc v e hve).mp he, hve⟩,
        fun ⟨e, he, hve⟩ =>
          ⟨e, (hinc v e hve).mpr (by simpa only [hvQ, ite_true, ite_false] using he), hve⟩⟩
  have hcard : 2 * (symmDiff M₁ E_Q).card + (matchedOnlyIn M₁ M₂ Q).card =
      2 * M₁.card + (matchedOnlyIn M₂ M₁ Q).card := by
    rw [← matchedFinset_card_eq_two_mul hM₁', ← matchedFinset_card_eq_two_mul hM₁]
    have hdisj1 : Disjoint (matchedFinset (symmDiff M₁ E_Q)) (matchedOnlyIn M₁ M₂ Q) := by
      rw [Finset.disjoint_left]
      intro v hv1 hvD
      rw [hcov v] at hv1
      rw [Finset.mem_filter] at hvD
      simp only [hvD.left, ite_true] at hv1
      exact hvD.right.right hv1
    have hdisj2 : Disjoint (matchedFinset M₁) (matchedOnlyIn M₂ M₁ Q) :=
      Finset.disjoint_left.mpr fun v hv1 hvD => (Finset.mem_filter.mp hvD).right.right hv1
    have hunion : matchedFinset (symmDiff M₁ E_Q) ∪ matchedOnlyIn M₁ M₂ Q =
        matchedFinset M₁ ∪ matchedOnlyIn M₂ M₁ Q := by
      ext v
      simp only [Finset.mem_union, hcov v, matchedOnlyIn, Finset.mem_filter]
      by_cases hvQ : v ∈ Q <;> by_cases h1 : v ∈ matchedFinset M₁ <;>
        by_cases h2 : v ∈ matchedFinset M₂ <;> simp [hvQ, h1, h2]
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
  exact ⟨hM₁', hcov, hcard⟩

/-- Symmetric-difference component flip for two edge matchings `M₁, M₂` of `G`:
flipping `M₁` or `M₂` on a connected component `Q` of `symmDiffGraph M₁ M₂` produces valid
matchings with swapped coverage on `Q` and at most two coverage-asymmetric vertices. -/
lemma symmDiff_component_flip
    (G : SimpleGraph V) [DecidableRel G.Adj] {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : IsEdgeMatching G M₁) (hM₂ : IsEdgeMatching G M₂)
    [DecidableRel (symmDiffGraph M₁ M₂).Adj]
    {Q : Finset V} (hQ : Q ∈ inducedCompFinsets (symmDiffGraph M₁ M₂) Finset.univ) :
    SymmDiffComponentFlip G M₁ M₂ Q := by
  have ⟨_, _, hQclosed, hQconn⟩ :=
    mem_inducedCompFinsets_props (symmDiffGraph M₁ M₂) Finset.univ hQ
  have hsd_not_diag : ∀ e ∈ symmDiff M₁ M₂, ¬ e.IsDiag := by
    intro e he
    have heG : e ∈ G.edgeFinset := by
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hM₁.left h1
      · exact hM₂.left h2
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp heG)
  have hH_adj : ∀ u v : V, (symmDiffGraph M₁ M₂).Adj u v ↔ s(u, v) ∈ symmDiff M₁ M₂ := by
    intro u v
    simp only [symmDiffGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h => h.left, fun h => ⟨h, fun heq => ?_⟩⟩
    subst heq
    exact hsd_not_diag s(u, u) h (Sym2.mk_isDiag_iff.mpr rfl)
  -- Phase 1: characterize component edges and apply the one-sided flip to both `M₁` and `M₂`.
  have hEQ_iff : ∀ e ∈ symmDiff M₁ M₂,
      (e ∈ edgesWithin (symmDiff M₁ M₂) Q ↔ ∃ v ∈ e, v ∈ Q) := by
    intro e he
    simp only [edgesWithin, Finset.mem_filter, he, true_and]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro hall
        exact ⟨x, Sym2.mem_mk_left x y, hall x (Sym2.mem_mk_left x y)⟩
      · rintro ⟨w, hwe, hwQ⟩ z hze
        have hadj : (symmDiffGraph M₁ M₂).Adj x y := (hH_adj x y).mpr he
        rcases Sym2.mem_iff.mp hwe with hw1 | hw1 <;> rcases Sym2.mem_iff.mp hze with hz1 | hz1
        · rw [hz1, ← hw1]
          exact hwQ
        · rw [hz1]
          exact hQclosed x (hw1 ▸ hwQ) y (Finset.mem_univ y) hadj
        · rw [hz1]
          exact hQclosed y (hw1 ▸ hwQ) x (Finset.mem_univ x) hadj.symm
        · rw [hz1, ← hw1]
          exact hwQ
  obtain ⟨hM₁', hcov1, hcard1⟩ :=
    symmDiff_component_flip_one hM₁ hM₂ Q (edgesWithin (symmDiff M₁ M₂) Q) rfl hEQ_iff
  obtain ⟨hM₂', hcov2, hcard2⟩ :=
    symmDiff_component_flip_one hM₂ hM₁ Q (edgesWithin (symmDiff M₁ M₂) Q)
      (by simp only [edgesWithin, symmDiff_comm]) (by simpa only [symmDiff_comm] using hEQ_iff)
  -- Phase 2: bound `|D₁| + |D₂| ≤ 2` via degree sum in the connected induced subgraph `H[Q]`.
  have hD_bound : (matchedOnlyIn M₁ M₂ Q).card + (matchedOnlyIn M₂ M₁ Q).card ≤ 2 := by
    classical
    let HQ := (symmDiffGraph M₁ M₂).induce (Q : Set V)
    have hcardQ : Fintype.card {x : V // x ∈ (Q : Set V)} = Q.card := by
      simp only [Finset.mem_coe, Fintype.card_coe]
    have hconn_edges : Q.card ≤ HQ.edgeFinset.card + 1 := by
      have h1 := hQconn.card_vert_le_card_edgeSet_add_one
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcardQ,
        ← SimpleGraph.edgeFinset_card] at h1
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges HQ
    have hdeg_le2 : ∀ x : {v : V // v ∈ (Q : Set V)}, HQ.degree x ≤ 2 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      let S1 := (HQ.neighborFinset x).filter fun y => s(x.val, y.val) ∈ M₁
      let S2 := (HQ.neighborFinset x).filter fun y => s(x.val, y.val) ∈ M₂
      have hsub : HQ.neighborFinset x ⊆ S1 ∪ S2 := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_union]
        rcases Finset.mem_symmDiff.mp ((hH_adj x.val y.val).mp hy) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨(HQ.mem_neighborFinset x y).mpr hy, h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨(HQ.mem_neighborFinset x y).mpr hy, h2⟩)
      have hS_le : ∀ {M : Finset (Sym2 V)}, IsEdgeMatching G M →
          ((HQ.neighborFinset x).filter fun y => s(x.val, y.val) ∈ M).card ≤ 1 := fun hM =>
        Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ =>
          Subtype.ext (edgeMatching_eq_of_mk_mem hM
            (Finset.mem_filter.mp hy₁).right (Finset.mem_filter.mp hy₂).right)
      have h1 : S1.card ≤ 1 := hS_le hM₁
      have h2 : S2.card ≤ 1 := hS_le hM₂
      finset_card [HQ.neighborFinset x, S1, S2]
    have hdeg_le1 : ∀ x : {v : V // v ∈ (Q : Set V)},
        x.val ∈ matchedOnlyIn M₁ M₂ Q ∪ matchedOnlyIn M₂ M₁ Q → HQ.degree x ≤ 1 := by
      intro x hxD
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      rw [SimpleGraph.mem_neighborFinset] at hy₁ hy₂
      have h1 : s(x.val, y₁.val) ∈ symmDiff M₁ M₂ := (hH_adj x.val y₁.val).mp hy₁
      have h2 : s(x.val, y₂.val) ∈ symmDiff M₁ M₂ := (hH_adj x.val y₂.val).mp hy₂
      have hmem_of_not : ∀ {A B : Finset (Sym2 V)} {y : V},
          s(x.val, y) ∈ symmDiff A B → x.val ∉ matchedFinset B → s(x.val, y) ∈ A := by
        intro A B y hsd hnotB
        rcases Finset.mem_symmDiff.mp hsd with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact ha
        · exact False.elim (hnotB (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, s(x.val, y), hb, Sym2.mem_mk_left ..⟩))
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hxD
      rcases hxD with ⟨_, _, hnot2⟩ | ⟨_, _, hnot1⟩
      · exact Subtype.ext (edgeMatching_eq_of_mk_mem hM₁
          (hmem_of_not h1 hnot2) (hmem_of_not h2 hnot2))
      · exact Subtype.ext (edgeMatching_eq_of_mk_mem hM₂
          (hmem_of_not (symmDiff_comm M₁ M₂ ▸ h1) hnot1)
          (hmem_of_not (symmDiff_comm M₁ M₂ ▸ h2) hnot1))
    let DQ : Finset {v : V // v ∈ (Q : Set V)} :=
      Finset.univ.filter fun x => x.val ∈ matchedOnlyIn M₁ M₂ Q ∪ matchedOnlyIn M₂ M₁ Q
    have hDQ_card : DQ.card = (matchedOnlyIn M₁ M₂ Q).card + (matchedOnlyIn M₂ M₁ Q).card := by
      have hdisjD : Disjoint (matchedOnlyIn M₁ M₂ Q) (matchedOnlyIn M₂ M₁ Q) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact h2.right.right h1.right.left
      rw [← Finset.card_union_of_disjoint hdisjD]
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        exact (Finset.mem_filter.mp hx).right
      · intro a _ b _ h
        exact Subtype.ext h
      · intro v hv
        have hvQ : v ∈ Q := by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hv
          exact hv.elim (fun h => h.left) (fun h => h.left)
        exact ⟨⟨v, hvQ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hsum_le : ∑ x : ↥(Q : Set V), HQ.degree x + DQ.card ≤ 2 * Q.card := by
      have hpt : ∀ x : ↥(Q : Set V),
          HQ.degree x + (if x ∈ DQ then 1 else 0) ≤ 2 := by
        intro x
        by_cases hx : x ∈ DQ
        · simp only [hx, ite_true]
          have h1 := hdeg_le1 x (Finset.mem_filter.mp hx).right
          omega
        · simp only [hx, ite_false, Nat.add_zero]
          exact hdeg_le2 x
      calc
        ∑ x : ↥(Q : Set V), HQ.degree x + DQ.card
            = ∑ x : ↥(Q : Set V), HQ.degree x +
                ∑ x : ↥(Q : Set V), (if x ∈ DQ then 1 else 0) := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        _ = ∑ x : ↥(Q : Set V), (HQ.degree x + if x ∈ DQ then 1 else 0) :=
              (Finset.sum_add_distrib).symm
        _ ≤ ∑ _x : ↥(Q : Set V), 2 := Finset.sum_le_sum fun x _ => hpt x
        _ = 2 * Q.card := by
              rw [Finset.sum_const, Finset.card_univ, hcardQ, smul_eq_mul, Nat.mul_comm]
    rw [hsum, hDQ_card] at hsum_le
    omega
  exact ⟨hM₁', hM₂', hcov1, hcov2, hcard1, hcard2, hD_bound⟩

end SymmDiffFlip

/-! ### Gallai–Edmonds partition basic properties -/

section GallaiPartition

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Basic partition invariants of `(gallaiD G, gallaiA G, gallaiC G)`. -/
structure GallaiPartitionProps (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  /-- `D(G)` and `A(G)` are disjoint. -/
  disjoint_DA : Disjoint (gallaiD G) (gallaiA G)
  /-- `D(G)` and `C(G)` are disjoint. -/
  disjoint_DC : Disjoint (gallaiD G) (gallaiC G)
  /-- `A(G)` and `C(G)` are disjoint. -/
  disjoint_AC : Disjoint (gallaiA G) (gallaiC G)
  /-- `D(G) ∪ A(G) ∪ C(G)` covers all vertices. -/
  union_eq_univ : gallaiD G ∪ gallaiA G ∪ gallaiC G = Finset.univ
  /-- No edge of `G` joins `D(G)` directly to `C(G)`. -/
  no_edge_DC : ∀ d ∈ gallaiD G, ∀ c ∈ gallaiC G, ¬ G.Adj d c

/-- `(gallaiD G, gallaiA G, gallaiC G)` partitions `Finset.univ` with no `D–C` edges. -/
lemma gallai_partition_props (G : SimpleGraph V) [DecidableRel G.Adj] :
    GallaiPartitionProps G := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxD hxA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).left).right hxD
  · rw [Finset.disjoint_left]
    intro x hxD hxC
    exact (Finset.mem_sdiff.mp hxC).right (Finset.mem_union_left _ hxD)
  · rw [Finset.disjoint_left]
    intro x hxA hxC
    exact (Finset.mem_sdiff.mp hxC).right (Finset.mem_union_right _ hxA)
  · ext x
    simp only [Finset.mem_union, gallaiC, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  · intro d hd c hc hadj
    have hnotDA : c ∉ gallaiD G ∪ gallaiA G := (Finset.mem_sdiff.mp hc).right
    have hcnotD : c ∉ gallaiD G := fun h => hnotDA (Finset.mem_union_left _ h)
    have hcA : c ∈ gallaiA G := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcnotD⟩, d, hd, hadj.symm⟩
    exact hnotDA (Finset.mem_union_right _ hcA)

/-- Characterization of membership in `gallaiD G` via maximum edge matchings. -/
lemma mem_gallaiD_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ gallaiD G ↔ ∃ M : Finset (Sym2 V), IsMaxEdgeMatching G M ∧ v ∉ matchedFinset M := by
  simp only [gallaiD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  constructor
  · rintro ⟨M, ⟨_, hmax⟩, hv⟩
    exact ⟨M, hmax, hv⟩
  · rintro ⟨M, hmax, hv⟩
    exact ⟨M, ⟨hmax.left.left, hmax⟩, hv⟩

end GallaiPartition

end Cslib.Combinatorics.HamiltonianAndGallai
