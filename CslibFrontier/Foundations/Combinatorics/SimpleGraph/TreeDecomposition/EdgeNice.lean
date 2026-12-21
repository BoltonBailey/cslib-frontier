/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice

/-!
# Edge-Nice Tree Decompositions

This module extends nice tree decompositions (`SimpleGraph.NiceTreeDecomposition`) with explicit
`introduceEdge` bags, modeling tree decompositions whose nodes are `leaf`, `introduceVertex`,
`introduceEdge`, `forget`, and `join` bags where every edge of `G` is introduced exactly once.

## Scope and Provenance

The underlying 4-type nice tree decomposition conversion (`leaf`, `introduce`, `forget`, `join`) is
provided by `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice` following
[CyganEtAl2015, Section 7.2, Lemma 7.4]. The extension with `introduceEdge` bags introducing each
undirected edge of `G` exactly once follows [CyganEtAl2015, Section 7.3.3] (Steiner Tree; see also
[CyganEtAl2015, Section 11.1] for Cut & Count). Unlike the convention that attaches `introduceEdge`
nodes immediately below `forget` bags, the construction here (`insertEdges`) attaches
`introduceEdge` nodes at `introduceVertex` nodes once both endpoints belong to the bag, still
introducing every edge of `G` exactly once without increasing width. The theorems establish
existence, width, and node-count bounds only, with no running-time claim. Intended for undirected
treewidth dynamic programming consumers that introduce each undirected edge of `G` exactly once
(distinct from ordered-arc `NiceTree` refinements that distinguish arc orientations), with
`exists_pinnedEdgeNiceTree` supporting two-terminal / 2-separator dynamic programming where a
prescribed pair `{a, b}` is pinned at the root bag.

## Main definitions and results

* `Cslib.SimpleGraph.EdgeNiceTree`: inductive syntax with `size`, `bag`, `maxBagCard`,
  `width`, `subtreeVerts`, `subtreeEdges`, and `LocalValid`.
* `Cslib.SimpleGraph.EdgeNiceTreeDecomposition`: bundled edge-nice tree decomposition
  covering every vertex and introducing every edge of `G` exactly once.
* `Cslib.SimpleGraph.exists_edgeNiceTreeDecomposition`: converts any finite tree
  decomposition into an `EdgeNiceTreeDecomposition` without increasing width.
* `Cslib.SimpleGraph.exists_pinnedEdgeNiceTree`: constructs a valid `EdgeNiceTree` whose
  root bag is a prescribed pair `{a, b}` without exceeding `width + 2`, for two-terminal /
  2-separator dynamic programming.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Sections 7.2, 7.3.3, and 11.1][CyganEtAl2015]
-/

public section

namespace Cslib.SimpleGraph

section EdgeNiceTreeDecomp

variable {V : Type*}

/-- Inductive syntax of an edge-nice tree decomposition:
an inductive tree whose nodes are `leaf`, `introduceVertex`, `introduceEdge`, `forget`, and
`join` bags. -/
inductive EdgeNiceTree (V : Type*) where
  | leaf : EdgeNiceTree V
  | introduceVertex (v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | introduceEdge (u v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | forget (v : V) (child : EdgeNiceTree V) : EdgeNiceTree V
  | join (left right : EdgeNiceTree V) : EdgeNiceTree V

/-- Number of nodes in an `EdgeNiceTree`. -/
@[expose] def EdgeNiceTree.size : EdgeNiceTree V → ℕ
  | .leaf => 1
  | .introduceVertex _ c => c.size + 1
  | .introduceEdge _ _ c => c.size + 1
  | .forget _ c => c.size + 1
  | .join l r => l.size + r.size + 1

section DecidableEdgeNice

variable [DecidableEq V]

/-- Root bag `B_i ⊆ V` of an `EdgeNiceTree`. -/
@[expose] def EdgeNiceTree.bag : EdgeNiceTree V → Finset V
  | .leaf => ∅
  | .introduceVertex v c => insert v c.bag
  | .introduceEdge _ _ c => c.bag
  | .forget v c => c.bag.erase v
  | .join l _ => l.bag

/-- Maximum bag cardinality over all nodes in `T`. -/
@[expose] def EdgeNiceTree.maxBagCard : EdgeNiceTree V → ℕ
  | .leaf => 0
  | .introduceVertex v c => max (insert v c.bag).card c.maxBagCard
  | .introduceEdge _ _ c => c.maxBagCard
  | .forget v c => max (c.bag.erase v).card c.maxBagCard
  | .join l r => max l.bag.card (max l.maxBagCard r.maxBagCard)

/-- Width `max |B_i| - 1` of an `EdgeNiceTree`. -/
@[expose] def EdgeNiceTree.width (T : EdgeNiceTree V) : ℕ :=
  T.maxBagCard - 1

/-- Subtree vertex set `V_i ⊆ V`. -/
@[expose] def EdgeNiceTree.subtreeVerts : EdgeNiceTree V → Finset V
  | .leaf => ∅
  | .introduceVertex v c => insert v c.subtreeVerts
  | .introduceEdge _ _ c => c.subtreeVerts
  | .forget _ c => c.subtreeVerts
  | .join l r => l.subtreeVerts ∪ r.subtreeVerts

/-- List of edges introduced in descendants of `T`. -/
@[expose] def EdgeNiceTree.subtreeEdges : EdgeNiceTree V → List (Sym2 V)
  | .leaf => []
  | .introduceVertex _ c => c.subtreeEdges
  | .introduceEdge u v c => s(u, v) :: c.subtreeEdges
  | .forget _ c => c.subtreeEdges
  | .join l r => l.subtreeEdges ++ r.subtreeEdges

theorem EdgeNiceTree.bag_subset_subtreeVerts (T : EdgeNiceTree V) : T.bag ⊆ T.subtreeVerts := by
  induction T with
  | leaf => exact Finset.Subset.rfl
  | introduceVertex v c ih => exact Finset.insert_subset_insert v ih
  | introduceEdge _ _ c ih => exact ih
  | forget v c ih => exact (Finset.erase_subset v _).trans ih
  | join l _ ihL _ => exact ihL.trans Finset.subset_union_left

theorem EdgeNiceTree.card_bag_le_maxBagCard (T : EdgeNiceTree V) : T.bag.card ≤ T.maxBagCard := by
  induction T with
  | introduceEdge _ _ _ ih => exact ih
  | _ => simp [bag, maxBagCard]

/-- Local validity of an `EdgeNiceTree` for a simple graph `G`:
* every introduced vertex is fresh in the child's subtree,
* every introduced edge belongs to `G`, has both endpoints in the current bag, and is fresh in
  the child's subtree,
* every forgotten vertex belongs to the child bag,
* every join combines children with identical bags, disjoint forgotten vertex sets, and disjoint
  introduced edge lists. -/
@[expose] def EdgeNiceTree.LocalValid (G : SimpleGraph V) : EdgeNiceTree V → Prop
  | .leaf => True
  | .introduceVertex v c => v ∉ c.subtreeVerts ∧ c.LocalValid G
  | .introduceEdge u v c =>
      G.Adj u v ∧ u ∈ c.bag ∧ v ∈ c.bag ∧ s(u, v) ∉ c.subtreeEdges ∧ c.LocalValid G
  | .forget v c => v ∈ c.bag ∧ c.LocalValid G
  | .join l r =>
      l.bag = r.bag ∧
      Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts ∧
      List.Disjoint l.subtreeEdges r.subtreeEdges ∧
      l.LocalValid G ∧ r.LocalValid G

theorem EdgeNiceTree.subtreeEdges_nodup_of_localValid {G : SimpleGraph V} {T : EdgeNiceTree V}
    (h : T.LocalValid G) : T.subtreeEdges.Nodup := by
  induction T with
  | leaf => exact List.nodup_nil
  | introduceVertex _ _ ih | forget _ _ ih => exact ih h.2
  | introduceEdge _ _ _ ih => exact List.nodup_cons.mpr ⟨h.2.2.2.1, ih h.2.2.2.2⟩
  | join _ _ ihL ihR =>
    exact List.nodup_append.mpr
      ⟨ihL h.2.2.2.1, ihR h.2.2.2.2, fun _ ha _ hb hab => h.2.2.1 ha (hab ▸ hb)⟩

theorem EdgeNiceTree.mem_subtreeEdges_endpoints {G : SimpleGraph V} {T : EdgeNiceTree V}
    (h : T.LocalValid G) {u v : V} (he : s(u, v) ∈ T.subtreeEdges) :
    G.Adj u v ∧ u ∈ T.subtreeVerts ∧ v ∈ T.subtreeVerts := by
  induction T with
  | leaf => cases he
  | introduceVertex _ _ ih =>
    exact (ih h.2 he).imp_right (And.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem)
  | introduceEdge _ _ c ih =>
    rcases List.mem_cons.mp he with heq | hm
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h.1, c.bag_subset_subtreeVerts h.2.1, c.bag_subset_subtreeVerts h.2.2.1⟩
      · exact ⟨h.1.symm, c.bag_subset_subtreeVerts h.2.2.1, c.bag_subset_subtreeVerts h.2.1⟩
    · exact ih h.2.2.2.2 hm
  | forget _ _ ih => exact ih h.2 he
  | join _ _ ihL ihR =>
    exact (List.mem_append.mp he).elim
      (fun hL => (ihL h.2.2.2.1 hL).imp_right
        (And.imp (Finset.mem_union_left _) (Finset.mem_union_left _)))
      (fun hR => (ihR h.2.2.2.2 hR).imp_right
        (And.imp (Finset.mem_union_right _) (Finset.mem_union_right _)))

/-- A valid `EdgeNiceTree` with empty root bag covering all vertices of `G` and introducing every
edge of `G` exactly once. -/
structure EdgeNiceTreeDecomposition (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] where
  /-- Underlying rooted edge-nice tree. -/
  tree : EdgeNiceTree V
  /-- Local validity at every bag. -/
  localValid : tree.LocalValid G
  /-- Root bag is empty (`B_r = ∅`). -/
  bag_root : tree.bag = ∅
  /-- Every vertex of `G` appears in some bag. -/
  verts_eq : tree.subtreeVerts = Finset.univ
  /-- Every edge of `G` is introduced at least once (and hence exactly once by `localValid`). -/
  edges_cover : ∀ e : Sym2 V, e ∈ tree.subtreeEdges ↔ e ∈ G.edgeFinset

/-- Width of an `EdgeNiceTreeDecomposition`. -/
@[expose] def EdgeNiceTreeDecomposition.width {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) : ℕ :=
  E.tree.width

/-- Node count of an `EdgeNiceTreeDecomposition`. -/
@[expose] def EdgeNiceTreeDecomposition.size {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (E : EdgeNiceTreeDecomposition G) : ℕ :=
  E.tree.size

/-- Wrap a tree with a list of `introduceEdge` bags for a given list of edges. -/
private noncomputable def wrapEdges : List (Sym2 V) → EdgeNiceTree V → EdgeNiceTree V
  | [], T => T
  | e :: rest, T => .introduceEdge e.out.1 e.out.2 (wrapEdges rest T)

@[local simp] private theorem wrapEdges_bag (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).bag = T.bag := by
  induction es <;> simp [wrapEdges, EdgeNiceTree.bag, *]

private theorem wrapEdges_subtreeVerts (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).subtreeVerts = T.subtreeVerts := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

@[local simp] private theorem wrapEdges_maxBagCard (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).maxBagCard = T.maxBagCard := by
  induction es <;> simp [wrapEdges, EdgeNiceTree.maxBagCard, *]

omit [DecidableEq V] in
@[local simp] private theorem wrapEdges_size (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).size = T.size + es.length := by
  induction es <;> simp [wrapEdges, EdgeNiceTree.size, Nat.add_assoc, *]

omit [DecidableEq V] in
@[local simp] private theorem wrapEdges_subtreeEdges (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).subtreeEdges = es ++ T.subtreeEdges := by
  induction es <;> simp [wrapEdges, EdgeNiceTree.subtreeEdges, Sym2.mk_fst_out_snd_out, *]

private theorem wrapEdges_localValid {G : SimpleGraph V} (es : List (Sym2 V))
    (T : EdgeNiceTree V) (hT : T.LocalValid G) (hnd : es.Nodup)
    (hdisj : List.Disjoint es T.subtreeEdges)
    (hG : ∀ e ∈ es, G.Adj e.out.1 e.out.2 ∧ e.out.1 ∈ T.bag ∧ e.out.2 ∈ T.bag) :
    (wrapEdges es T).LocalValid G := by
  induction es with
  | nil => exact hT
  | cons e rest ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hadj, hu, hv⟩ := hG e List.mem_cons_self
    exact ⟨hadj, wrapEdges_bag rest T ▸ hu, wrapEdges_bag rest T ▸ hv,
      by simpa [Sym2.mk_fst_out_snd_out, hnot] using hdisj List.mem_cons_self,
      ih hnd' (fun _ h => hdisj (List.mem_cons_of_mem _ h))
        (fun _ h => hG _ (List.mem_cons_of_mem _ h))⟩

/-- Bottom-up insertion of available edges into a `SimpleGraph.NiceTree V`, returning the
resulting `EdgeNiceTree V` and the remaining unintroduced edges. -/
private noncomputable def insertEdges :
    SimpleGraph.NiceTree V → Finset (Sym2 V) → EdgeNiceTree V × Finset (Sym2 V)
  | .leaf, avail => (.leaf, avail)
  | .introduce v c, avail =>
    let res := insertEdges c avail
    let ready := res.2.filter fun e => e.out.1 ∈ insert v c.bag ∧ e.out.2 ∈ insert v c.bag
    (wrapEdges ready.toList (.introduceVertex v res.1), res.2 \ ready)
  | .forget v c, avail =>
    let res := insertEdges c avail
    (.forget v res.1, res.2)
  | .join l r, avail =>
    let resL := insertEdges l avail
    let resR := insertEdges r resL.2
    (.join resL.1 resR.1, resR.2)

private theorem sdiff_union_disjoint {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hBA : B ⊆ A) (hCB : C ⊆ B) :
    (A \ B) ∪ (B \ C) = A \ C ∧ Disjoint (A \ B) (B \ C) :=
  ⟨Finset.sdiff_union_sdiff_cancel hBA hCB, disjoint_sdiff_self_left.mono_right Finset.sdiff_subset⟩

open _root_.SimpleGraph (NiceTree) in
/-- Combined invariants of `insertEdges` proved by one structural induction on `T`. -/
private theorem insertEdges_invariants (G : SimpleGraph V)
    (T : NiceTree V) (hvalid : T.LocalValid)
    (avail : Finset (Sym2 V)) (havail : ∀ e ∈ avail, e ∈ G.edgeSet) :
    let res := insertEdges T avail
    res.1.bag = T.bag ∧
    res.1.subtreeVerts = T.subtreeVerts ∧
    res.1.maxBagCard = T.maxBagCard ∧
    res.2 ⊆ avail ∧
    (∀ e : Sym2 V, e ∈ res.1.subtreeEdges ↔ e ∈ avail \ res.2) ∧
    res.1.LocalValid G ∧
    res.1.size = T.size + (avail \ res.2).card ∧
    (∀ u v : V, s(u, v) ∈ avail → T.CoversFinset {u, v} → s(u, v) ∉ res.2) := by
  induction T generalizing avail with
  | leaf =>
    exact ⟨rfl, rfl, rfl, Finset.Subset.rfl, by simp [insertEdges, EdgeNiceTree.subtreeEdges],
      trivial, by simp [insertEdges, EdgeNiceTree.size],
      fun u _ _ h _ => Finset.notMem_empty u (h (by simp))⟩
  | introduce v c ih =>
    dsimp only [insertEdges]
    obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ := ih hvalid.2 avail havail
    set res := insertEdges c avail
    set ready := res.2.filter fun e => e.out.1 ∈ insert v c.bag ∧ e.out.2 ∈ insert v c.bag
    have ⟨hsdiff, hdisj⟩ := sdiff_union_disjoint hsub (Finset.sdiff_subset (t := ready))
    rw [Finset.sdiff_sdiff_eq_self (t := ready) (Finset.filter_subset _ _)] at hsdiff hdisj
    exact ⟨by simp [EdgeNiceTree.bag, NiceTree.bag, hbag],
      (wrapEdges_subtreeVerts _ _).trans (congrArg (insert v) hverts),
      by simp [EdgeNiceTree.maxBagCard, NiceTree.maxBagCard, hbag, hmax],
      Finset.sdiff_subset.trans hsub,
      fun e => by simp [EdgeNiceTree.subtreeEdges, ← hsdiff, hedge, or_comm],
      wrapEdges_localValid _ _ ⟨hverts ▸ hvalid.1, hlv⟩ (Finset.nodup_toList _)
        (fun e he hm => Finset.disjoint_right.mp hdisj (Finset.mem_toList.mp he) ((hedge e).mp hm))
        fun e he =>
          let ⟨hre, hu, hv⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp he)
          ⟨G.mem_edgeSet.mp ((Sym2.mk_fst_out_snd_out e).symm ▸ havail e (hsub hre)),
            by simp [EdgeNiceTree.bag, hbag, hu], by simp [EdgeNiceTree.bag, hbag, hv]⟩,
      by simp [EdgeNiceTree.size, hsz, ← hsdiff, Finset.card_union_of_disjoint hdisj]; omega,
      fun u w he hcuw hm =>
        let ⟨hm2, hnr⟩ := Finset.mem_sdiff.mp hm
        hcuw.elim
          (fun hb => hnr (Finset.mem_filter.mpr ⟨hm2, hb (by simpa using Sym2.out_fst_mem s(u, w)),
            hb (by simpa using Sym2.out_snd_mem s(u, w))⟩))
          (fun hc => hcov u w he hc hm2)⟩
  | forget v c ih =>
    obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ := ih hvalid.2 avail havail
    exact ⟨by simp [insertEdges, EdgeNiceTree.bag, NiceTree.bag, hbag], hverts,
      by simp [insertEdges, EdgeNiceTree.maxBagCard, NiceTree.maxBagCard, hbag, hmax],
      hsub, hedge, ⟨hbag ▸ hvalid.1, hlv⟩,
      by simp [insertEdges, EdgeNiceTree.size, hsz]; omega,
      fun u w he hcuw => hcov u w he (hcuw.elim
        (fun h => NiceTree.coversFinset_of_subset_bag (h.trans (Finset.erase_subset v _))) id)⟩
  | join l r ihL ihR =>
    dsimp only [insertEdges]
    obtain ⟨hbagL, hvertsL, hmaxL, hsubL, hedgeL, hlvL, hszL, hcovL⟩ :=
      ihL hvalid.2.2.1 avail havail
    set resL := insertEdges l avail
    obtain ⟨hbagR, hvertsR, hmaxR, hsubR, hedgeR, hlvR, hszR, hcovR⟩ :=
      ihR hvalid.2.2.2 resL.2 fun e he => havail e (hsubL he)
    set resR := insertEdges r resL.2
    have ⟨hsdiff, hdisj⟩ := sdiff_union_disjoint hsubL hsubR
    exact ⟨hbagL, congrArg₂ (· ∪ ·) hvertsL hvertsR,
      by simp [EdgeNiceTree.maxBagCard, NiceTree.maxBagCard, hbagL, hmaxL, hmaxR],
      hsubR.trans hsubL,
      fun e => by simp [EdgeNiceTree.subtreeEdges, hedgeL, hedgeR, ← hsdiff],
      ⟨hbagL.trans (hvalid.1.trans hbagR.symm),
        by simpa only [hvertsL, hbagL, hvertsR] using hvalid.2.1,
        fun e hL hR => Finset.disjoint_left.mp hdisj ((hedgeL e).mp hL) ((hedgeR e).mp hR),
        hlvL, hlvR⟩,
      by simp [EdgeNiceTree.size, hszL, hszR, ← hsdiff, Finset.card_union_of_disjoint hdisj]; omega,
      fun u w he hcuw hm => hcuw.elim
        (fun hb => hcovL u w he (NiceTree.coversFinset_of_subset_bag hb) (hsubR hm))
        (Or.elim · (fun hL => hcovL u w he hL (hsubR hm)) (fun hR => hcovR u w (hsubR hm) hR hm))⟩

private theorem insertEdges_complete [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : SimpleGraph.NiceTree V) (hPlv : P.LocalValid)
    (hPcov : ∀ ⦃u v : V⦄, G.Adj u v → P.CoversFinset {u, v}) :
    let res := insertEdges P G.edgeFinset
    res.1.LocalValid G ∧
    res.1.bag = P.bag ∧
    res.1.subtreeVerts = P.subtreeVerts ∧
    (∀ e : Sym2 V, e ∈ res.1.subtreeEdges ↔ e ∈ G.edgeFinset) ∧
    res.1.maxBagCard = P.maxBagCard ∧
    res.1.size = P.size + G.edgeFinset.card := by
  obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ :=
    insertEdges_invariants G P hPlv G.edgeFinset fun _ h => SimpleGraph.mem_edgeFinset.mp h
  have hrem : (insertEdges P G.edgeFinset).2 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he => Sym2.ind
      (fun u v h => hcov u v (hsub h) (hPcov (SimpleGraph.mem_edgeFinset.mp (hsub h))) h) e he
  exact ⟨hlv, hbag, hverts, fun e => by simp [hedge, hrem], hmax, by simp [hsz, hrem]⟩

/-- **Existence of an `EdgeNiceTreeDecomposition` of width `≤ D.width`**:
for every finite graph `G` and tree decomposition `D` of `G`, there exists an edge-nice tree
decomposition `E` of width `≤ D.width` and size `≤ (3 * D.width + 5) * (|V| + 1) + |E(G)|`. -/
theorem exists_edgeNiceTreeDecomposition {ι : Type*} [Fintype ι] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : G.TreeDecomposition ι) :
    ∃ E : EdgeNiceTreeDecomposition G,
      E.width ≤ D.width ∧
      E.size ≤ (3 * D.width + 5) * (Fintype.card V + 1) + G.edgeFinset.card := by
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  obtain ⟨hlv, hbag, hverts, hedge, hmax, hsz⟩ :=
    insertEdges_complete N.tree N.localValid fun _ _ h => N.exists_adj_mem_bag h
  exact ⟨⟨_, hlv, hbag.trans N.bag_root,
      Finset.eq_univ_iff_forall.mpr fun v => hverts ▸ N.exists_mem_bag v, hedge⟩,
    by simpa only [EdgeNiceTreeDecomposition.width, EdgeNiceTree.width,
      SimpleGraph.NiceTreeDecomposition.width, SimpleGraph.NiceTree.width, hmax] using hNw,
    by simpa only [EdgeNiceTreeDecomposition.size, SimpleGraph.NiceTreeDecomposition.size,
      hsz] using Nat.add_le_add_right hNs _⟩

/-- Pin two distinct vertices `a, b` into every bag of a `SimpleGraph.NiceTree V`, producing a
valid `NiceTree V` whose root bag is `insert a (insert b T.bag)` and whose maximum bag size
increases by at most `2`. -/
private def pinPairNiceTree (a b : V) : SimpleGraph.NiceTree V → SimpleGraph.NiceTree V
  | .leaf => .introduce a (.introduce b .leaf)
  | .introduce v c =>
      if v = a ∨ v = b then pinPairNiceTree a b c else .introduce v (pinPairNiceTree a b c)
  | .forget v c =>
      if v = a ∨ v = b then pinPairNiceTree a b c else .forget v (pinPairNiceTree a b c)
  | .join l r => .join (pinPairNiceTree a b l) (pinPairNiceTree a b r)

private theorem card_insert_insert_le (a b : V) (s : Finset V) :
    (insert a (insert b s)).card ≤ s.card + 2 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)

private theorem subset_insert_insert (a b : V) (s : Finset V) :
    s ⊆ insert a (insert b s) :=
  (Finset.subset_insert b s).trans (Finset.subset_insert a _)

private theorem max_card_insert_insert_le (a b : V) (s : Finset V) {m n : ℕ}
    (hm : m ≤ n + 2) :
    max (insert a (insert b s)).card m ≤ max s.card n + 2 :=
  max_le ((card_insert_insert_le a b s).trans (Nat.add_le_add_right (le_max_left _ _) 2))
    (hm.trans (Nat.add_le_add_right (le_max_right _ _) 2))

open _root_.SimpleGraph (NiceTree) in
private theorem pinPairNiceTree_invariants (a b : V) (hab : a ≠ b) (T : NiceTree V)
    (hvalid : T.LocalValid) :
    let P := pinPairNiceTree a b T
    P.bag = insert a (insert b T.bag) ∧
    P.subtreeVerts = insert a (insert b T.subtreeVerts) ∧
    P.maxBagCard ≤ T.maxBagCard + 2 ∧
    P.LocalValid ∧
    P.size ≤ 3 * T.size ∧
    (∀ K : Finset V, T.CoversFinset K → P.CoversFinset K) := by
  have hcov_bag {P : NiceTree V} {B K} (hP : P.bag = insert a (insert b B)) (h : K ⊆ B) :=
    NiceTree.coversFinset_of_subset_bag (h.trans (hP ▸ subset_insert_insert a b B))
  induction T with
  | leaf =>
    exact ⟨rfl, rfl,
      max_le (card_insert_insert_le a b ∅) (by simp [NiceTree.maxBagCard, NiceTree.bag]),
      by simp [pinPairNiceTree, NiceTree.LocalValid, NiceTree.subtreeVerts, hab],
      by simp [pinPairNiceTree], fun _ => hcov_bag rfl⟩
  | introduce v c ih =>
    obtain ⟨hbag, hverts, hmax, hlv, hsz, hcov⟩ := ih hvalid.2
    dsimp only [pinPairNiceTree]
    split_ifs with hv
    · have hpin (s : Finset V) : insert a (insert b (insert v s)) = insert a (insert b s) := by
        rcases hv with rfl | rfl <;> ext <;> simp [or_comm, or_left_comm]
      have hbag' := hbag.trans (hpin c.bag).symm
      exact ⟨hbag', hverts.trans (hpin c.subtreeVerts).symm,
        by simp only [NiceTree.maxBagCard]; omega, hlv,
        by simp only [NiceTree.size_introduce]; omega,
        fun K hK => hK.elim (hcov_bag hbag') (hcov K)⟩
    · have hbag' : insert v (pinPairNiceTree a b c).bag = insert a (insert b (insert v c.bag)) := by
        rw [hbag, Finset.insert_comm v a, Finset.insert_comm v b]
      exact ⟨hbag', by rw [NiceTree.subtreeVerts, NiceTree.subtreeVerts, hverts,
          Finset.insert_comm v a, Finset.insert_comm v b],
        by simpa only [NiceTree.maxBagCard, hbag'] using max_card_insert_insert_le a b _ hmax,
        ⟨by simp [hverts, not_or.mp hv, hvalid.1], hlv⟩,
        by simp only [NiceTree.size_introduce]; omega,
        fun K hK => hK.elim (hcov_bag hbag') (Or.inr ∘ hcov K)⟩
  | forget v c ih =>
    obtain ⟨hbag, hverts, hmax, hlv, hsz, hcov⟩ := ih hvalid.2
    dsimp only [pinPairNiceTree]
    split_ifs with hv
    · have hbag' : (pinPairNiceTree a b c).bag = insert a (insert b (c.bag.erase v)) := by
        rcases hv with rfl | rfl <;> ext <;>
          simp only [hbag, Finset.mem_insert, Finset.mem_erase] <;> tauto
      exact ⟨hbag', hverts,
        by simp only [NiceTree.maxBagCard]; omega, hlv,
        by simp only [NiceTree.size_forget]; omega,
        fun K hK => hK.elim (hcov_bag hbag') (hcov K)⟩
    · have hbag' : (pinPairNiceTree a b c).bag.erase v = insert a (insert b (c.bag.erase v)) := by
        rw [hbag, Finset.erase_insert_of_ne (Ne.symm (not_or.mp hv).1),
          Finset.erase_insert_of_ne (Ne.symm (not_or.mp hv).2)]
      exact ⟨hbag', hverts,
        by simpa only [NiceTree.maxBagCard, hbag'] using max_card_insert_insert_le a b _ hmax,
        ⟨hbag ▸ subset_insert_insert a b c.bag hvalid.1, hlv⟩,
        by simp only [NiceTree.size_forget]; omega,
        fun K hK => hK.elim (hcov_bag hbag') (Or.inr ∘ hcov K)⟩
  | join l r ihL ihR =>
    obtain ⟨hbagL, hvertsL, hmaxL, hlvL, hszL, hcovL⟩ := ihL hvalid.2.2.1
    obtain ⟨hbagR, hvertsR, hmaxR, hlvR, hszR, hcovR⟩ := ihR hvalid.2.2.2
    exact ⟨hbagL,
      Finset.ext fun _ => by simp [pinPairNiceTree, NiceTree.subtreeVerts, hvertsL, hvertsR],
      by simpa only [pinPairNiceTree, NiceTree.maxBagCard, hbagL] using
        max_card_insert_insert_le a b l.bag
          ((max_le_max hmaxL hmaxR).trans_eq (max_add_add_right _ _ 2)),
      ⟨by rw [hbagL, hbagR, hvalid.1], Finset.disjoint_left.mpr fun x hxL hxR => by
        simp only [hvertsL, hbagL, hvertsR, Finset.mem_sdiff, Finset.mem_insert, not_or] at hxL hxR
        exact Finset.disjoint_left.mp hvalid.2.1 (by simp; tauto : x ∈ _) (by tauto), hlvL, hlvR⟩,
      by simp only [pinPairNiceTree, NiceTree.size_join]; omega,
      fun K hK => hK.elim (hcov_bag hbagL) (Or.inr ∘ Or.imp (hcovL K) (hcovR K))⟩

/-- **Pinned Edge-Nice Tree Decomposition**: for any `G : SimpleGraph V`, tree decomposition `D`,
and distinct vertices `a, b : V`, there exists a valid `EdgeNiceTree V` whose root bag is `{a, b}`,
covering all vertices and introducing every edge of `G` exactly once, with width `≤ D.width + 2`
and size `≤ 3 * (3 * D.width + 5) * (|V| + 1) + |E(G)|`. Intended for two-terminal / 2-separator
dynamic programming where `{a, b}` remains pinned at the root bag. -/
theorem exists_pinnedEdgeNiceTree {ι : Type*} [Fintype ι] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : G.TreeDecomposition ι)
    (a b : V) (hab : a ≠ b) :
    ∃ T : EdgeNiceTree V,
      T.LocalValid G ∧
      T.bag = {a, b} ∧
      T.subtreeVerts = Finset.univ ∧
      (∀ e : Sym2 V, e ∈ T.subtreeEdges ↔ e ∈ G.edgeFinset) ∧
      T.width ≤ D.width + 2 ∧
      T.size ≤ 3 * ((3 * D.width + 5) * (Fintype.card V + 1)) + G.edgeFinset.card := by
  obtain ⟨N, hNw, hNs⟩ := D.exists_niceTreeDecomposition
  obtain ⟨hPbag, hPverts, hPmax, hPlv, hPsz, hPcov⟩ :=
    pinPairNiceTree_invariants a b hab N.tree N.localValid
  obtain ⟨hlv, hbag, hverts, hedge, hmax, hsz⟩ :=
    insertEdges_complete _ hPlv fun _ _ h => hPcov _ (N.exists_adj_mem_bag h)
  exact ⟨_, hlv, (hbag.trans hPbag).trans (congrArg (insert a ∘ insert b) N.bag_root),
    Finset.eq_univ_iff_forall.mpr fun v =>
      hverts ▸ hPverts ▸ subset_insert_insert a b _ (N.exists_mem_bag v),
    hedge, by
      have : N.tree.maxBagCard - 1 ≤ D.width := hNw
      simp only [EdgeNiceTree.width, hmax]; omega,
    hsz.symm ▸ Nat.add_le_add_right (hPsz.trans (Nat.mul_le_mul_left 3 hNs)) _⟩

end DecidableEdgeNice

end EdgeNiceTreeDecomp

end Cslib.SimpleGraph
