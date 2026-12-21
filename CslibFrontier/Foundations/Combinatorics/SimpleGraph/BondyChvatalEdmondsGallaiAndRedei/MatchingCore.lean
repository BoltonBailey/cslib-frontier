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
import Mathlib.Combinatorics.SimpleGraph.Acyclic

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
  | k + 1, _, hA => iterInducedNbh_subset G S k _ <|
      Finset.union_subset hA (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ S)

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
  | k + 1, _, _, hAB => iterInducedNbh_mono_init G S k <|
      Finset.union_subset_union hAB (Finset.biUnion_subset_biUnion_of_subset_left _ hAB)

private lemma iterInducedNbh_add
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ (j k : ℕ) (A : Finset V),
      iterInducedNbh G S (j + k) A = iterInducedNbh G S k (iterInducedNbh G S j A)
  | 0, _, _ => by simp only [Nat.zero_add, iterInducedNbh]
  | j + 1, k, A => by
    rw [Nat.succ_add]
    exact iterInducedNbh_add G S j k _

private lemma iterInducedNbh_fixed
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {A : Finset V}
    (hfix : A ∪ A.biUnion (fun u => S.filter fun v => G.Adj u v) = A) :
    ∀ k : ℕ, iterInducedNbh G S k A = A
  | 0 => rfl
  | k + 1 => by
    rw [iterInducedNbh, hfix]
    exact iterInducedNbh_fixed G S hfix k

private lemma iterInducedNbh_closed_of_card
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∀ u ∈ iterInducedNbh G S S.card {v}, ∀ w ∈ S, G.Adj u w →
      w ∈ iterInducedNbh G S S.card {v} := by
  let F k := iterInducedNbh G S k {v}
  let step (A : Finset V) : Finset V := A ∪ A.biUnion fun u => S.filter fun w => G.Adj u w
  obtain ⟨k, hklt, hfix⟩ : ∃ k < S.card, step (F k) = F k := by
    by_contra! hnone
    have hgrow : ∀ k ≤ S.card, k + 1 ≤ (F k).card := fun k => by
      induction k with
      | zero => intro _; simp [F, iterInducedNbh]
      | succ k ih =>
        intro hk
        have hlt : (F k).card < (step (F k)).card :=
          Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_union_left, (hnone k (by omega)).symm⟩
        have hstep : (F (k + 1)).card = (step (F k)).card :=
          congrArg Finset.card (iterInducedNbh_add G S k 1 {v})
        have := ih (by omega)
        omega
    have := hgrow S.card le_rfl
    have : (F S.card).card ≤ S.card :=
      Finset.card_le_card (iterInducedNbh_subset G S S.card {v} (by simp [hv]))
    omega
  rw [show S.card = k + (S.card - k) by omega, iterInducedNbh_add, iterInducedNbh_fixed G S hfix]
  exact fun u hu w hw hadj => hfix ▸ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩)

private lemma mem_iterInducedNbh_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∀ (k : ℕ) (A : Finset V), (∀ x ∈ A, ∃ hx : x ∈ S,
        (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨x, hx⟩) →
      ∀ w ∈ iterInducedNbh G S k A,
        ∃ hw : w ∈ S, (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩
  | 0, _, hA, w, hw => hA w hw
  | k + 1, _, hA, w, hw => mem_iterInducedNbh_reachable G S hv k _ (fun x hx => by
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter] at hx
      rcases hx with hx | ⟨u, hu, hxS, hux⟩
      · exact hA x hx
      · exact ⟨hxS, (hA u hu).2.trans (SimpleGraph.Adj.reachable hux)⟩) w hw

/-- Membership in `iterInducedNbh G S S.card {v}` is equivalent to reachability in `G[S]`. -/
lemma mem_iterInducedNbh_iff_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v w : V} (hv : v ∈ S) (hw : w ∈ S) :
    w ∈ iterInducedNbh G S S.card {v} ↔ (G.induce (S : Set V)).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
  exact ⟨fun hmem => (mem_iterInducedNbh_reachable G S hv S.card {v}
      (fun _ hx => (Finset.mem_singleton.mp hx).symm ▸ ⟨hv, .refl _⟩) w hmem).2,
   fun hreach => (hreach.iff_of_adj (P := fun x => x.val ∈ iterInducedNbh G S S.card {v})
      fun x y h =>
        ⟨fun hx => iterInducedNbh_closed_of_card G S hv x.val hx y.val y.prop h,
         fun hy => iterInducedNbh_closed_of_card G S hv y.val hy x.val x.prop h.symm⟩).1
      (subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v))⟩

/-- Any vertex `u` in the component of `v` generates the same component finset. -/
lemma iterInducedNbh_eq_of_mem
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v u : V} (hv : v ∈ S)
    (hu : u ∈ iterInducedNbh G S S.card {v}) :
    iterInducedNbh G S S.card {u} = iterInducedNbh G S S.card {v} := by
  have huS : u ∈ S :=
    iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hv) hu
  have hru := (mem_iterInducedNbh_iff_reachable G S hv huS).mp hu
  ext w
  by_cases hwS : w ∈ S
  · rw [mem_iterInducedNbh_iff_reachable G S huS hwS, mem_iterInducedNbh_iff_reachable G S hv hwS]
    exact ⟨hru.trans, hru.symm.trans⟩
  · exact iff_of_false (fun h => hwS (iterInducedNbh_subset G S S.card {u}
        (Finset.singleton_subset_iff.mpr huS) h))
      (fun h => hwS (iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hv) h))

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
  obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hK
  have hvK : v ∈ iterInducedNbh G S S.card {v} :=
    subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)
  have hsub : iterInducedNbh G S S.card {v} ⊆ S :=
    iterInducedNbh_subset G S S.card {v} (Finset.singleton_subset_iff.mpr hvS)
  have hclosed := iterInducedNbh_closed_of_card G S hvS
  refine ⟨⟨v, hvK⟩, hsub, hclosed, { preconnected := fun a b => ?_, nonempty := ⟨⟨v, hvK⟩⟩ }⟩
  have hrS := ((mem_iterInducedNbh_iff_reachable G S hvS (hsub a.prop)).mp a.prop).symm.trans
    ((mem_iterInducedNbh_iff_reachable G S hvS (hsub b.prop)).mp b.prop)
  exact (hrS.induce_of_closed (S := {x | x.val ∈ (iterInducedNbh G S S.card {v} : Set V)})
    (fun x y hadj hx => hclosed x.val hx y.val y.prop hadj) a.prop b.prop).map_of_adj_reachable
      (fun x => (⟨x.val.val, x.prop⟩ : ↥(iterInducedNbh G S S.card {v} : Set V)))
      fun _ _ hadj => SimpleGraph.Adj.reachable (G := G.induce _) hadj

/-- Distinct components in `inducedCompFinsets G S` are pairwise disjoint. -/
lemma inducedCompFinsets_pairwiseDisjoint
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ K₁ ∈ inducedCompFinsets G S, ∀ K₂ ∈ inducedCompFinsets G S, K₁ ≠ K₂ → Disjoint K₁ K₂ := by
  intro K₁ hK₁ K₂ hK₂ hne
  obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hK₁
  obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hK₂
  exact Finset.disjoint_left.mpr fun _ hu1 hu2 =>
    hne ((iterInducedNbh_eq_of_mem G S hv₁ hu1).symm.trans (iterInducedNbh_eq_of_mem G S hv₂ hu2))

end InducedComponents

/-! ### Basic edge-matching cardinality and disjointness lemmas -/

section MatchingBasics

variable {V : Type u} [Fintype V]

/-- Every edge matching of `G` has cardinality at most `maxMatchingSize G`. -/
lemma matching_card_le_max [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    M.card ≤ maxMatchingSize G :=
  Finset.le_max' _ M.card (Finset.mem_image.mpr
    ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM⟩, rfl⟩)

/-- Every finite simple graph admits a maximum edge matching. -/
lemma exists_isMaxEdgeMatching [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ M : Finset (Sym2 V), IsMaxEdgeMatching G M := by
  obtain ⟨M, hMf, hMcard⟩ := Finset.mem_image.mp (Finset.max'_mem
    ((G.edgeFinset.powerset.filter (IsEdgeMatching G)).image Finset.card)
    (Finset.image_nonempty.mpr ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.empty_mem_powerset _, Finset.empty_subset _,
        fun _ h => (Finset.notMem_empty _ h).elim⟩⟩))
  exact ⟨M, (Finset.mem_filter.mp hMf).2, hMcard⟩

/-- An edge matching `M` covers exactly `2 * M.card` vertices. -/
lemma matchedFinset_card_eq_two_mul [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    (matchedFinset M).card = 2 * M.card := by
  induction M using Finset.induction_on with
  | empty => simp [matchedFinset]
  | @insert e M heM ih =>
    have ih' := ih ⟨(Finset.subset_insert e M).trans hM.1,
      fun e₁ h1 e₂ h2 => hM.2 e₁ (Finset.mem_insert_of_mem h1) e₂ (Finset.mem_insert_of_mem h2)⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v :=
      G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (hM.1 (Finset.mem_insert_self ..)))
    have hnotM {w : V} (hw : w ∈ s(u, v)) : w ∉ matchedFinset M := fun h =>
      let ⟨e', he'M, hwe'⟩ := (Finset.mem_filter.mp h).2
      hM.2 s(u, v) (Finset.mem_insert_self ..) e' (Finset.mem_insert_of_mem he'M)
        (fun heq => heM (heq ▸ he'M)) w ⟨hw, hwe'⟩
    have hEq : matchedFinset (insert s(u, v) M) = insert u (insert v (matchedFinset M)) := by
      ext x
      simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        exists_eq_or_imp, Sym2.mem_iff, or_assoc]
    rw [hEq, Finset.card_insert_of_notMem (by simp [huv, hnotM (Sym2.mem_mk_left u v)]),
      Finset.card_insert_of_notMem (hnotM (Sym2.mem_mk_right u v)),
      Finset.card_insert_of_notMem heM, ih']
    omega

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
  exact hM.2 _ h1 _ h2 (fun heq => (Sym2.eq_iff.mp heq).elim (fun h => hne h.2) fun h =>
    G.loopless.irrefl x (h.2 ▸ (SimpleGraph.mem_edgeFinset (G := G)).mp (hM.1 h1)))
    x ⟨Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩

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
  have hinc (v : V) (e : Sym2 V) (hve : v ∈ e) :
      e ∈ symmDiff M₁ E_Q ↔ if v ∈ Q then e ∈ M₂ else e ∈ M₁ := by
    have hEQ : e ∈ E_Q ↔ v ∈ Q ∧ e ∈ symmDiff M₁ M₂ :=
      ⟨fun h => let h' := Finset.mem_filter.mp (hEQ_def ▸ h : e ∈ edgesWithin (symmDiff M₁ M₂) Q)
         ⟨h'.2 v hve, h'.1⟩,
       fun ⟨hvQ, h⟩ => (hEQ_iff e h).2 ⟨v, hve, hvQ⟩⟩
    simp only [Finset.mem_symmDiff, hEQ]
    split_ifs <;> tauto
  have hM₁' : IsEdgeMatching G (symmDiff M₁ E_Q) :=
    ⟨fun e he => (Finset.mem_symmDiff.mp he).elim (fun h => hM₁.1 h.1) fun h =>
        (Finset.mem_symmDiff.mp (Finset.mem_filter.mp (hEQ_def ▸ h.1)).1).elim
          (fun h1 => hM₁.1 h1.1) (fun h2 => hM₂.1 h2.1),
      fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => by
        rw [hinc v e₁ hv1] at h1
        rw [hinc v e₂ hv2] at h2
        split_ifs at h1 h2
        · exact hM₂.2 e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
        · exact hM₁.2 e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩⟩
  have hcov (v : V) : v ∈ matchedFinset (symmDiff M₁ E_Q) ↔
      if v ∈ Q then v ∈ matchedFinset M₂ else v ∈ matchedFinset M₁ := by
    split_ifs with hvQ <;>
      simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and] <;>
      exact exists_congr fun e => and_congr_left fun hve => by
        simpa only [hvQ, ite_true, ite_false] using hinc v e hve
  refine ⟨hM₁', hcov, ?_⟩
  rw [← matchedFinset_card_eq_two_mul hM₁', ← matchedFinset_card_eq_two_mul hM₁,
    ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 => by
      simp only [hcov, matchedOnlyIn, Finset.mem_filter] at h1 h2
      exact h2.2.2 (by simpa only [h2.1, ite_true] using h1)),
    ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_filter.mp h2).2.2 h1)]
  congr 1
  ext v
  simp only [Finset.mem_union, hcov, matchedOnlyIn, Finset.mem_filter]
  split_ifs <;> tauto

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
  have hH_adj (u v : V) : (symmDiffGraph M₁ M₂).Adj u v ↔ s(u, v) ∈ symmDiff M₁ M₂ := by
    simp only [symmDiffGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, and_iff_left_iff_imp]
    rintro h rfl
    exact G.loopless.irrefl u (SimpleGraph.mem_edgeFinset.mp
      ((Finset.mem_symmDiff.mp h).elim (fun h1 => hM₁.1 h1.1) (fun h2 => hM₂.1 h2.1)))
  have hEQ_iff (e : Sym2 V) (he : e ∈ symmDiff M₁ M₂) :
      e ∈ edgesWithin (symmDiff M₁ M₂) Q ↔ ∃ v ∈ e, v ∈ Q := by
    induction e using Sym2.ind with | _ x y =>
    simp only [edgesWithin, Finset.mem_filter, he, true_and, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq, exists_eq_or_imp, exists_eq_left]
    have hadj : (symmDiffGraph M₁ M₂).Adj x y := (hH_adj x y).2 he
    exact ⟨fun ⟨hx, _⟩ => Or.inl hx, fun h => h.elim
      (fun hx => ⟨hx, hQclosed x hx y (Finset.mem_univ _) hadj⟩)
      (fun hy => ⟨hQclosed y hy x (Finset.mem_univ _) hadj.symm, hy⟩)⟩
  obtain ⟨hM₁', hcov1, hcard1⟩ :=
    symmDiff_component_flip_one hM₁ hM₂ Q (edgesWithin (symmDiff M₁ M₂) Q) rfl hEQ_iff
  obtain ⟨hM₂', hcov2, hcard2⟩ :=
    symmDiff_component_flip_one hM₂ hM₁ Q (edgesWithin (symmDiff M₁ M₂) Q)
      (by simp only [edgesWithin, symmDiff_comm]) (by simpa only [symmDiff_comm] using hEQ_iff)
  refine ⟨hM₁', hM₂', hcov1, hcov2, hcard1, hcard2, ?_⟩
  classical
  let HQ := (symmDiffGraph M₁ M₂).induce (Q : Set V)
  have hconn_edges : Q.card ≤ HQ.edgeFinset.card + 1 := by
    simpa only [HQ, Nat.card_eq_fintype_card, Finset.coe_sort_coe, Fintype.card_coe,
      ← SimpleGraph.edgeFinset_card] using hQconn.card_vert_le_card_edgeSet_add_one
  have hM_le {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) (x : ↥(Q : Set V)) :
      ((HQ.neighborFinset x).filter fun y => s(x.val, y.val) ∈ M).card ≤
        if x.val ∈ matchedFinset M then 1 else 0 := by
    split_ifs with hx
    · exact Finset.card_le_one.mpr fun _ h1 _ h2 => Subtype.ext
        (edgeMatching_eq_of_mk_mem hM (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
    · exact (Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun y _ h =>
        hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(x.val, y.val), h, Sym2.mem_mk_left ..⟩)).le
  have hpt (x : ↥(Q : Set V)) : HQ.degree x +
      (if x.val ∈ matchedOnlyIn M₁ M₂ Q then 1 else 0) +
      (if x.val ∈ matchedOnlyIn M₂ M₁ Q then 1 else 0) ≤ 2 := by
    have hdeg : HQ.degree x ≤
        (if x.val ∈ matchedFinset M₁ then 1 else 0) +
        (if x.val ∈ matchedFinset M₂ then 1 else 0) :=
      (HQ.card_neighborFinset_eq_degree x ▸ Finset.card_le_card (fun (y : ↥(Q : Set V)) hy =>
        (Finset.mem_symmDiff.mp ((hH_adj x.val y.val).mp ((HQ.mem_neighborFinset x y).mp hy))).elim
          (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h.1⟩))
          (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h.1⟩)))).trans <|
        (Finset.card_union_le _ _).trans (Nat.add_le_add (hM_le hM₁ x) (hM_le hM₂ x))
    simp only [matchedOnlyIn, Finset.mem_filter, Finset.mem_coe.1 x.prop, true_and]
    by_cases h1 : x.val ∈ matchedFinset M₁ <;> by_cases h2 : x.val ∈ matchedFinset M₂ <;>
      simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        ite_true, ite_false] at hdeg ⊢ <;> omega
  have hsum_only (A B : Finset (Sym2 V)) :
      ∑ x : ↥Q, (if x.val ∈ matchedOnlyIn A B Q then 1 else 0) = (matchedOnlyIn A B Q).card := by
    rw [Finset.sum_coe_sort Q (fun v => if v ∈ matchedOnlyIn A B Q then 1 else 0),
      Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ Q)]
  have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  simp only [Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, Finset.coe_sort_coe, Fintype.card_coe, hsum_only,
    smul_eq_mul] at hsum_le
  omega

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
    GallaiPartitionProps G :=
  ⟨Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1,
   Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1),
   Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1),
   by
     ext x
     simp only [Finset.mem_union, gallaiC, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
     tauto,
   fun d hd c hc hadj => (Finset.mem_sdiff.mp hc).2 <| Finset.mem_union_right _ <|
     Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
       (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ h)⟩, d, hd, hadj.symm⟩⟩

/-- Characterization of membership in `gallaiD G` via maximum edge matchings. -/
lemma mem_gallaiD_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ gallaiD G ↔ ∃ M : Finset (Sym2 V), IsMaxEdgeMatching G M ∧ v ∉ matchedFinset M := by
  simp only [gallaiD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  exact ⟨fun ⟨M, ⟨_, h⟩, hv⟩ => ⟨M, h, hv⟩, fun ⟨M, h, hv⟩ => ⟨M, ⟨h.1.1, h⟩, hv⟩⟩

end GallaiPartition

end Cslib.Combinatorics.HamiltonianAndGallai
