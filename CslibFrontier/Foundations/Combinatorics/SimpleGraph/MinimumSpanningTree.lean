/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Acyclic.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cut Property (Blue Rule) and Minimum Spanning Tree Uniqueness on `SimpleGraph`

This module formalizes minimum-weight spanning trees (`SimpleGraph.IsMST`), outgoing cut edges
(`SimpleGraph.IsOutgoingEdge`, `SimpleGraph.outgoingEdges`), minimum-weight outgoing edges
(`SimpleGraph.IsMOE`), the cycle-exchange cut property, and distinct-weight MST uniqueness on
Mathlib's `SimpleGraph V`, following Section 2 (Properties 1 and 2, p. 68) of
[GallagerHumbletSpira1983] and bridging sequential Kruskal
(`CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph`).

## Main definitions

* `SimpleGraph.IsSpanningTree`: spanning tree `T ≤ G ∧ T.IsTree` of a simple graph `G`.
* `SimpleGraph.edgeWeightSum`: total edge weight `∑ᶠ e ∈ H.edgeSet, w e` of a simple graph `H`
  with finitely many edges (`[Finite H.edgeSet]`).
* `SimpleGraph.IsMST`: minimum-weight spanning tree of `(G, w)` on a finite vertex type
  (`[Finite V]`).
* `SimpleGraph.IsOutgoingEdge`: undirected edge of `G` with one endpoint in `S : Finset V` and one
  outside `S`.
* `SimpleGraph.crossesCut`, `SimpleGraph.outgoingEdges`: computable Boolean cut test and outgoing
  edge `Finset` for finite decidable graphs.
* `SimpleGraph.IsMOE`: minimum-weight outgoing edge of a vertex subset `S : Finset V` in `(G, w)`.

## Main results

* `SimpleGraph.IsSpanningTree.swap_edge`: adding a non-tree edge `s(u, v)` (`u ∈ S`, `v ∉ S`) to a
  spanning tree `T` and deleting a boundary edge `e'` on the `u`–`v` tree path yields another
  spanning tree preserving any subgraph internal to `S`.
* `SimpleGraph.IsMST.exists_sup_edge_of_isMOE`: **GHS Property 1** ([GallagerHumbletSpira1983], §2,
  p. 68) — extending a fragment `H ≤ T` of an MST `T` by any minimum-weight outgoing edge of its
  vertex set yields a subgraph of an MST `T'`.
* `SimpleGraph.IsMOE.mem_edgeSet_of_isMST_of_injOn`: **Distinct-weight cut / blue-rule theorem** —
  when `w` is injective on `G.edgeSet`, every minimum-weight outgoing edge across any cut belongs to
  every MST of `G`.
* `SimpleGraph.exists_isMOE`, `SimpleGraph.existsUnique_isMOE_of_injOn`: existence (and uniqueness
  under injective edge weights) of the minimum-weight outgoing edge of any nonempty proper vertex
  subset `S` in a finite connected graph.
* `SimpleGraph.exists_isMST`: every finite connected graph admits a minimum-weight spanning tree.
* `SimpleGraph.IsMST.eq_of_injOn`, `SimpleGraph.existsUnique_isMST_of_injOn`: **GHS Property 2**
  ([GallagerHumbletSpira1983], §2, p. 68) — when `w` is injective on `G.edgeSet`, the minimum
  spanning tree of a finite connected graph is unique.
* `SimpleGraph.le_of_forall_isMOE_of_isMST_of_injOn`,
  `SimpleGraph.isAcyclic_of_forall_isMOE_of_injOn`,
  `SimpleGraph.isMST_of_forall_isMOE_of_connected_of_injOn`: any subgraph whose edges are all
  cut-MOEs is contained in the unique MST, hence acyclic, and equals the unique MST once connected.

## References

* [R. G. Gallager, P. A. Humblet, and P. M. Spira, *A Distributed Algorithm for Minimum-Weight
  Spanning Trees*][GallagerHumbletSpira1983], Section 2 (Properties 1–2, p. 68).
-/

public section

namespace SimpleGraph

/-! ### Spanning trees, edge-weight sums, and minimum spanning trees -/

/-- `T` is a spanning tree of `G` when `T` is a spanning subgraph (`T ≤ G`) that is a tree
(`T.IsTree`). -/
@[expose] def IsSpanningTree {V : Type*} (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree

/-- Total weight `∑ᶠ e ∈ H.edgeSet, w e` of the undirected edges of a simple graph
`H : SimpleGraph V` with finitely many edges (`[Finite H.edgeSet]`). Using `finsum` avoids
carrying `[DecidableRel H.Adj]` or `[Fintype H.edgeSet]` in quantified optimality statements while
simplifying to `∑ e ∈ H.edgeFinset, w e` whenever `[Fintype H.edgeSet]` is available; requiring
`[Finite H.edgeSet]` prevents `finsum` from silently defaulting to `0` on infinite edge sets. -/
-- Finiteness restricts the public domain; `finsum` itself does not require it.
@[nolint unusedArguments]
noncomputable def edgeWeightSum {V W : Type*} [AddCommMonoid W]
    (H : SimpleGraph V) [Finite H.edgeSet] (w : Sym2 V → W) : W :=
  ∑ᶠ e ∈ H.edgeSet, w e

@[simp]
theorem edgeWeightSum_eq_sum_edgeFinset {V W : Type*} [AddCommMonoid W]
    (H : SimpleGraph V) [Fintype H.edgeSet] (w : Sym2 V → W) :
    edgeWeightSum H w = ∑ e ∈ H.edgeFinset, w e := by
  rw [edgeWeightSum, ← H.coe_edgeFinset, finsum_mem_coe_finset]

/-- `T` is a minimum-weight spanning tree (MST) of a finite simple graph `G` (`[Finite V]`) with
respect to edge weights `w` if `T` is a spanning tree of `G` whose total edge weight is less than
or equal to that of every spanning tree of `G`. -/
@[expose] def IsMST {V W : Type*} [Finite V] [AddCommMonoid W] [LE W]
    (G : SimpleGraph V) (w : Sym2 V → W) (T : SimpleGraph V) : Prop :=
  IsSpanningTree G T ∧ ∀ T', IsSpanningTree G T' → edgeWeightSum T w ≤ edgeWeightSum T' w

/-! ### Outgoing cut edges and minimum-weight outgoing edges (MOEs) -/

/-- `e` is an outgoing edge of `S : Finset V` in `G` ([GallagerHumbletSpira1983], §2, p. 68) when
`e ∈ G.edgeSet` has one endpoint in `S` and the other outside `S`. -/
@[expose] def IsOutgoingEdge {V : Type*} (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)

theorem IsOutgoingEdge.mem_edgeSet {V : Type*} {G : SimpleGraph V} {S : Finset V} {e : Sym2 V}
    (h : IsOutgoingEdge G S e) : e ∈ G.edgeSet :=
  h.1

theorem IsOutgoingEdge.mono {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) {S : Finset V}
    {e : Sym2 V} (h : IsOutgoingEdge H S e) : IsOutgoingEdge G S e :=
  ⟨edgeSet_mono hle h.1, h.2⟩

theorem isOutgoingEdge_mk {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V} :
    IsOutgoingEdge G S s(u, v) ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)) := by
  simp only [IsOutgoingEdge, mem_edgeSet, Sym2.eq_iff]
  grind

/-- Symmetry-preserving computable Boolean check testing whether `e : Sym2 V` has one endpoint in
`S` and one outside `S`. -/
@[expose] def crossesCut {V : Type*} [DecidableEq V] (S : Finset V) (e : Sym2 V) : Bool :=
  Sym2.lift
    ⟨fun u v => decide (u ∈ S) != decide (v ∈ S),
      fun u v => by dsimp only; cases decide (u ∈ S) <;> cases decide (v ∈ S) <;> rfl⟩
    e

/-- Computable `Finset` of outgoing edges of `S` in `G`. -/
@[expose] def outgoingEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => crossesCut S e)

@[simp]
theorem mem_outgoingEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Finset V) (e : Sym2 V) :
    e ∈ outgoingEdges G S ↔ IsOutgoingEdge G S e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [outgoingEdges, Finset.mem_filter, mem_edgeFinset, IsOutgoingEdge]
    simp only [crossesCut, Sym2.lift_mk, bne_iff_ne, ne_eq, decide_eq_decide, Sym2.eq_iff]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> grind

/-- `e` is a minimum-weight outgoing edge (`MOE`) of `S` in `(G, w)` if `e` is an outgoing edge of
`S` and its weight is at most that of every outgoing edge of `S`. -/
@[expose] def IsMOE {V W : Type*} [LE W] (G : SimpleGraph V) (w : Sym2 V → W) (S : Finset V)
    (e : Sym2 V) : Prop :=
  IsOutgoingEdge G S e ∧ ∀ e', IsOutgoingEdge G S e' → w e ≤ w e'

/-- Computable check for `IsMOE` on a finite decidable graph. -/
instance instDecidableIsMOE {V W : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [LE W] [DecidableLE W] (w : Sym2 V → W) (S : Finset V) (e : Sym2 V) :
    Decidable (IsMOE G w S e) :=
  decidable_of_iff
    (e ∈ outgoingEdges G S ∧ ∀ e' ∈ outgoingEdges G S, w e ≤ w e')
    (by simp [IsMOE])

theorem IsMOE.unique_of_injOn {V W : Type*} [LinearOrder W] {G : SimpleGraph V}
    {w : Sym2 V → W} (hinj : Set.InjOn w G.edgeSet) {S : Finset V} {e₁ e₂ : Sym2 V}
    (h₁ : IsMOE G w S e₁) (h₂ : IsMOE G w S e₂) : e₁ = e₂ :=
  hinj h₁.1.1 h₂.1.1 (le_antisymm (h₁.2 e₂ h₂.1) (h₂.2 e₁ h₁.1))

/-- Every nonempty proper subset `S` of a finite connected graph has at least one outgoing edge. -/
theorem exists_isOutgoingEdge {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃ e, IsOutgoingEdge G S e := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv⟩ := not_forall.mp fun h => hproper (Finset.eq_univ_of_forall h)
  obtain ⟨p⟩ := hconn u v
  obtain ⟨d, -, hdfst, hdsnd⟩ := p.exists_boundary_dart (S : Set V) hu hv
  exact ⟨d.edge, d.adj, d.fst, hdfst, d.snd, hdsnd, rfl⟩

/-- Every nonempty proper subset `S` of a finite connected graph has a minimum-weight outgoing
edge. -/
theorem exists_isMOE {V W : Type*} [Fintype V] [LinearOrder W] {G : SimpleGraph V}
    (hconn : G.Connected) (w : Sym2 V → W) {S : Finset V} (hne : S.Nonempty)
    (hproper : S ≠ Finset.univ) :
    ∃ e, IsMOE G w S e := by
  classical
  let ⟨e₀, he₀⟩ := exists_isOutgoingEdge hconn hne hproper
  let ⟨e, he, hmin⟩ := Finset.exists_min_image (outgoingEdges G S) w
    ⟨e₀, (mem_outgoingEdges G S e₀).mpr he₀⟩
  exact ⟨e, (mem_outgoingEdges G S e).mp he,
    fun e' he' => hmin e' ((mem_outgoingEdges G S e').mpr he')⟩

/-- Under injective edge weights on `G.edgeSet`, every nonempty proper subset `S` of a finite
connected graph has a unique minimum-weight outgoing edge. -/
theorem existsUnique_isMOE_of_injOn {V W : Type*} [Fintype V] [LinearOrder W] {G : SimpleGraph V}
    (hconn : G.Connected) {w : Sym2 V → W} (hinj : Set.InjOn w G.edgeSet)
    {S : Finset V} (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ∃! e, IsMOE G w S e :=
  let ⟨e, he⟩ := exists_isMOE hconn w hne hproper
  ⟨e, he, fun _ he' => he'.unique_of_injOn hinj he⟩

/-! ### Fundamental cycle-exchange lemma on spanning trees -/

/-- **Cycle-exchange lemma across a cut**: if `T` is a spanning tree of `G` on `[Finite V]` and
`G.Adj u v` crosses `(S, Sᶜ)` (`u ∈ S`, `v ∉ S`) with `s(u, v) ∉ T.edgeSet`, there is an edge
`e' ∈ T.edgeSet` crossing `(S, Sᶜ)` in `T` such that `(T ⊔ edge u v).deleteEdges {e'}` is a
spanning tree of `G` with the exact swapped weight sum. -/
theorem IsSpanningTree.swap_edge {V W : Type*} [Finite V] [AddCommMonoid W]
    {G T : SimpleGraph V} (hT : IsSpanningTree G T) {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∉ S) (hadj : G.Adj u v) (hnotMem : s(u, v) ∉ T.edgeSet)
    (w : Sym2 V → W) :
    ∃ e', IsOutgoingEdge T S e' ∧ e' ≠ s(u, v) ∧
      IsSpanningTree G ((T ⊔ SimpleGraph.edge u v).deleteEdges {e'}) ∧
      edgeWeightSum ((T ⊔ SimpleGraph.edge u v).deleteEdges {e'}) w + w e' =
        edgeWeightSum T w + w s(u, v) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hTG, hTree⟩ := hT
  obtain ⟨p, hp⟩ := hTree.connected.exists_isPath u v
  obtain ⟨d, hd, hdfst, hdsnd⟩ := p.exists_boundary_dart (S : Set V) hu hv
  have he'T : d.edge ∈ T.edgeSet := p.edges_subset_edgeSet (List.mem_map_of_mem hd)
  have hadj_vu : (T ⊔ SimpleGraph.edge u v).Adj v u :=
    Or.inr ((edge_adj u v v u).mpr ⟨.inr ⟨rfl, rfl⟩, hadj.ne.symm⟩)
  have hcyc : (Walk.cons hadj_vu (p.mapLe le_sup_left)).IsCycle :=
    Path.cons_isCycle ⟨_, hp.mapLe le_sup_left⟩ hadj_vu fun hm => hnotMem
      (Sym2.eq_swap ▸ p.edges_subset_edgeSet (by simpa only [Walk.edges_mapLe_eq_edges] using hm))
  let T' := (T ⊔ SimpleGraph.edge u v).deleteEdges {d.edge}
  have hedge_fin : T'.edgeFinset = (insert s(u, v) T.edgeFinset).erase d.edge := by
    ext z
    have hdiag : s(u, v) ∉ Sym2.diagSet := by simpa using hadj.ne
    simp only [T', mem_edgeFinset, edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge, Set.mem_sdiff,
      Set.mem_union, Set.mem_singleton_iff, Finset.mem_erase, Finset.mem_insert]
    grind
  have he'_ins : d.edge ∈ insert s(u, v) T.edgeFinset :=
    Finset.mem_insert_of_mem (mem_edgeFinset.mpr he'T)
  have hnot_fin : s(u, v) ∉ T.edgeFinset := mem_edgeFinset.not.mpr hnotMem
  refine ⟨d.edge, ⟨he'T, d.fst, hdfst, d.snd, hdsnd, rfl⟩, fun h => hnotMem (h ▸ he'T),
    ⟨(deleteEdges_le _).trans (sup_le hTG ((edge_le_iff _).2 (.inr hadj))),
      isTree_iff_connected_and_card.mpr
        ⟨(hTree.connected.mono le_sup_left).preconnected.connected_deleteEdges_of_not_isBridge
          fun hb => hb.notMem_edges_of_isCycle hcyc ((Walk.edges_cons hadj_vu _).symm ▸
            List.mem_cons_of_mem _ ((Walk.edges_mapLe_eq_edges _ _).symm ▸ List.mem_map_of_mem hd)),
          by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge_fin,
            Finset.card_erase_of_mem he'_ins, Finset.card_insert_of_notMem hnot_fin,
            Nat.add_sub_cancel, hTree.card_edgeFinset]⟩⟩, ?_⟩
  rw [edgeWeightSum_eq_sum_edgeFinset, edgeWeightSum_eq_sum_edgeFinset, hedge_fin,
    Finset.sum_erase_add _ _ he'_ins, Finset.sum_insert hnot_fin, add_comm (w s(u, v))]

/-! ### Cut optimality (GHS Property 1) and distinct-weight blue rule -/

/-- **GHS Property 1** ([GallagerHumbletSpira1983], §2, p. 68): given a minimum-weight spanning
tree `T` of `G`, any subgraph `H ≤ T` whose edges lie inside `S : Finset V` (in particular, a
connected fragment of `T` on vertex set `S`), and any minimum-weight outgoing edge `s(u, v)` of `S`,
there exists a minimum-weight spanning tree `T'` of `G` containing both `H` and `s(u, v)`. -/
theorem IsMST.exists_sup_edge_of_isMOE {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G T H : SimpleGraph V} {w : Sym2 V → W} (hMST : IsMST G w T)
    {S : Finset V} (hHT : H ≤ T) (hHS : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ S ∧ y ∈ S)
    {u v : V} (hmoe : IsMOE G w S s(u, v)) :
    ∃ T', IsMST G w T' ∧ H ⊔ SimpleGraph.edge u v ≤ T' := by
  by_cases hmem : s(u, v) ∈ T.edgeSet
  · exact ⟨T, hMST, sup_le hHT ((edge_le_iff _).2 (.inr (T.mem_edgeSet.mp hmem)))⟩
  · obtain ⟨hadj_uv, a, ha, b, hb, heq⟩ := hmoe.1
    have hadj_ab : G.Adj a b := G.mem_edgeSet.mp (heq ▸ hadj_uv)
    obtain ⟨e', houtT, hne_e, hST', hsum⟩ := hMST.1.swap_edge ha hb hadj_ab (heq ▸ hmem) w
    let T' := (T ⊔ SimpleGraph.edge a b).deleteEdges {e'}
    have hT'_le := le_of_add_le_add_right
      (hsum.trans_le (add_le_add_right (heq ▸ hmoe.2 e' (houtT.mono hMST.1.1)) _))
    refine ⟨T', ⟨hST', fun _ hT'' => hT'_le.trans (hMST.2 _ hT'')⟩, sup_le
      (fun x y hxy => deleteEdges_adj.mpr ⟨Or.inl (hHT hxy), fun he' => by
        obtain ⟨_, _, _, _, hq, rfl⟩ := houtT
        exact hq (hHS (H.mem_edgeSet.mp (he'.symm ▸ H.mem_edgeSet.mpr hxy))).2⟩)
      ((edge_le_iff _).2 (.inr (T'.mem_edgeSet.mp (heq ▸ deleteEdges_adj.mpr
        ⟨Or.inr ((edge_adj a b a b).mpr ⟨.inl ⟨rfl, rfl⟩, hadj_ab.ne⟩), hne_e.symm⟩))))⟩

/-- **Distinct-weight cut / blue-rule theorem**: when `w` is injective on `G.edgeSet`, the
minimum-weight outgoing edge across any cut `S : Finset V` belongs to **every** minimum-weight
spanning tree of `G`. -/
theorem IsMOE.mem_edgeSet_of_isMST_of_injOn {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G T : SimpleGraph V} {w : Sym2 V → W} (hinj : Set.InjOn w G.edgeSet)
    {S : Finset V} {e : Sym2 V} (hmoe : IsMOE G w S e) (hMST : IsMST G w T) :
    e ∈ T.edgeSet := by
  by_contra hnotMem
  obtain ⟨hadj, u, hu, v, hv, rfl⟩ := hmoe.1
  obtain ⟨e', houtT, hne_e, hST', hsum⟩ := hMST.1.swap_edge hu hv hadj hnotMem w
  have hlt := lt_of_le_of_ne (hmoe.2 e' (houtT.mono hMST.1.1))
    fun heq => hne_e.symm (hinj hadj (edgeSet_mono hMST.1.1 houtT.1) heq)
  exact not_le_of_gt (lt_of_add_lt_add_right (hsum.trans_lt (add_lt_add_right hlt _)))
    (hMST.2 _ hST')

/-! ### Existence and distinct-weight uniqueness of the MST (GHS Property 2) -/

/-- Every finite connected graph admits a minimum-weight spanning tree. -/
theorem exists_isMST {V W : Type*} [Finite V] [AddCommMonoid W] [LinearOrder W]
    {G : SimpleGraph V} (hconn : G.Connected) (w : Sym2 V → W) :
    ∃ T, IsMST G w T := by
  have := Fintype.ofFinite V
  classical
  let ⟨T₀, hle₀, hT₀⟩ := hconn.exists_isTree_le
  let ⟨T, hTmem, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (IsSpanningTree G))
    (fun H => edgeWeightSum H w) ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle₀, hT₀⟩⟩
  exact ⟨T, (Finset.mem_filter.mp hTmem).2,
    fun T' hT' => hmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)⟩

/-- **GHS Property 2** ([GallagerHumbletSpira1983], §2, p. 68): when `w` is injective on
`G.edgeSet`, any two minimum-weight spanning trees of `G` are equal. -/
theorem IsMST.eq_of_injOn {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G T₁ T₂ : SimpleGraph V} {w : Sym2 V → W} (hinj : Set.InjOn w G.edgeSet)
    (h₁ : IsMST G w T₁) (h₂ : IsMST G w T₂) : T₁ = T₂ := by
  have := Fintype.ofFinite V
  classical
  have hle : ∀ {A B : SimpleGraph V}, IsMST G w A → IsMST G w B → A ≤ B := fun {A B} hA hB =>
    edgeSet_subset_edgeSet.mp fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
        let S : Finset V := Finset.univ.filter fun x => (A.deleteEdges {s(u, v)}).Reachable u x
        have huniq {e'} : IsOutgoingEdge A S e' → e' = s(u, v) := by
          rintro ⟨he'A, x, hx, y, hy, rfl⟩
          exact by_contra fun hne => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hx).2.trans (deleteEdges_adj.mpr ⟨he'A, hne⟩).reachable⟩)
        refine IsMOE.mem_edgeSet_of_isMST_of_injOn hinj ⟨⟨edgeSet_mono hA.1.1 he, u,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩, v, fun h =>
              (isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hA.1.2.isAcyclic he))
                (Finset.mem_filter.mp h).2, rfl⟩, fun f hf => ?_⟩ hB
        by_cases hfA : f ∈ A.edgeSet
        · exact (huniq ⟨hfA, hf.2⟩).symm ▸ le_rfl
        · obtain ⟨hadj, a, ha, b, hb, rfl⟩ := hf
          obtain ⟨e', houtA, -, hST', hsum⟩ := hA.1.swap_edge ha hb hadj hfA w
          rw [huniq houtA] at hST' hsum
          exact le_of_add_le_add_left ((add_le_add_left (hA.2 _ hST') (w s(u, v))).trans_eq hsum)
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

/-- On a finite connected graph with edge weights injective on `G.edgeSet`, there exists a unique
minimum-weight spanning tree. -/
theorem existsUnique_isMST_of_injOn {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G : SimpleGraph V} (hconn : G.Connected) {w : Sym2 V → W} (hinj : Set.InjOn w G.edgeSet) :
    ∃! T, IsMST G w T :=
  let ⟨T, hT⟩ := exists_isMST hconn w
  ⟨T, hT, fun _ hT' => hT'.eq_of_injOn hinj hT⟩

/-! ### Cut-MOE subgraphs and acyclicity -/

/-- Any subgraph `H` whose edges are all cut-MOEs of `(G, w)` is contained in every MST of `(G, w)`
when `w` is injective on `G.edgeSet`. -/
theorem le_of_forall_isMOE_of_isMST_of_injOn {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G H T : SimpleGraph V} {w : Sym2 V → W} (hinj : Set.InjOn w G.edgeSet)
    (hMOE : ∀ e ∈ H.edgeSet, ∃ S : Finset V, IsMOE G w S e) (hMST : IsMST G w T) :
    H ≤ T :=
  edgeSet_subset_edgeSet.mp fun e he =>
    let ⟨_, hS⟩ := hMOE e he
    hS.mem_edgeSet_of_isMST_of_injOn hinj hMST

/-- On a finite connected graph with injective edge weights, any subgraph whose edges are all
cut-MOEs is acyclic (since it is a subgraph of the unique MST). -/
theorem isAcyclic_of_forall_isMOE_of_injOn {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G H : SimpleGraph V} (hconn : G.Connected) {w : Sym2 V → W} (hinj : Set.InjOn w G.edgeSet)
    (hMOE : ∀ e ∈ H.edgeSet, ∃ S : Finset V, IsMOE G w S e) :
    H.IsAcyclic :=
  let ⟨_, hMST⟩ := exists_isMST hconn w
  hMST.1.2.isAcyclic.anti (le_of_forall_isMOE_of_isMST_of_injOn hinj hMOE hMST)

/-- On a finite connected graph with injective edge weights, any connected graph `H` whose edges are
all cut-MOEs of `(G, w)` is the unique minimum-weight spanning tree of `(G, w)`. -/
theorem isMST_of_forall_isMOE_of_connected_of_injOn {V W : Type*} [Finite V]
    [AddCancelCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
    {G H : SimpleGraph V} (hconn : G.Connected) {w : Sym2 V → W} (hinj : Set.InjOn w G.edgeSet)
    (hHconn : H.Connected) (hMOE : ∀ e ∈ H.edgeSet, ∃ S : Finset V, IsMOE G w S e) :
    IsMST G w H := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨T, hMST⟩ := exists_isMST hconn w
  have hHT := le_of_forall_isMOE_of_isMST_of_injOn hinj hMOE hMST
  have htreeH : H.IsTree := ⟨hHconn, hMST.1.2.isAcyclic.anti hHT⟩
  exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (edgeFinset_mono hHT)
    (Nat.succ_injective (htreeH.card_edgeFinset.trans hMST.1.2.card_edgeFinset.symm)).ge) ▸ hMST

end SimpleGraph
