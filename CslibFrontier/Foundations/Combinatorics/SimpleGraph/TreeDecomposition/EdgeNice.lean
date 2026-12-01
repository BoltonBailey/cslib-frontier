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

private theorem sym2_adj_out {α : Type*} {G : SimpleGraph α} {e : Sym2 α}
    (h : e ∈ G.edgeSet) : G.Adj e.out.1 e.out.2 := by
  have h' : s(e.out.1, e.out.2) ∈ G.edgeSet := (Sym2.mk_fst_out_snd_out e).symm ▸ h
  exact h'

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
  | leaf => simp [bag, maxBagCard]
  | introduceVertex v c _ => simp [bag, maxBagCard]
  | introduceEdge _ _ c ih => exact ih
  | forget v c _ => simp [bag, maxBagCard]
  | join l r _ _ => simp [bag, maxBagCard]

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
  | introduceVertex _ c ih => exact ih h.2
  | introduceEdge u v c ih =>
    exact List.nodup_cons.mpr ⟨h.2.2.2.1, ih h.2.2.2.2⟩
  | forget _ c ih => exact ih h.2
  | join l r ihL ihR =>
    exact List.nodup_append.mpr
      ⟨ihL h.2.2.2.1, ihR h.2.2.2.2, fun a ha b hb hab => h.2.2.1 ha (hab ▸ hb)⟩

theorem EdgeNiceTree.mem_subtreeEdges_endpoints {G : SimpleGraph V} {T : EdgeNiceTree V}
    (h : T.LocalValid G) {u v : V} (he : s(u, v) ∈ T.subtreeEdges) :
    G.Adj u v ∧ u ∈ T.subtreeVerts ∧ v ∈ T.subtreeVerts := by
  induction T with
  | leaf => cases he
  | introduceVertex w c ih =>
    obtain ⟨hadj, hu, hv⟩ := ih h.2 he
    exact ⟨hadj, Finset.mem_insert_of_mem hu, Finset.mem_insert_of_mem hv⟩
  | introduceEdge a b c ih =>
    rcases List.mem_cons.mp he with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h.1, c.bag_subset_subtreeVerts h.2.1, c.bag_subset_subtreeVerts h.2.2.1⟩
      · exact ⟨h.1.symm, c.bag_subset_subtreeVerts h.2.2.1, c.bag_subset_subtreeVerts h.2.1⟩
    · exact ih h.2.2.2.2 hmem
  | forget _ c ih => exact ih h.2 he
  | join l r ihL ihR =>
    rcases List.mem_append.mp he with hL | hR
    · obtain ⟨hadj, hu, hv⟩ := ihL h.2.2.2.1 hL
      exact ⟨hadj, Finset.mem_union_left _ hu, Finset.mem_union_left _ hv⟩
    · obtain ⟨hadj, hu, hv⟩ := ihR h.2.2.2.2 hR
      exact ⟨hadj, Finset.mem_union_right _ hu, Finset.mem_union_right _ hv⟩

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
private noncomputable def wrapEdges (es : List (Sym2 V)) (T : EdgeNiceTree V) : EdgeNiceTree V :=
  match es with
  | [] => T
  | e :: rest =>
    let u := e.out.1
    let v := e.out.2
    .introduceEdge u v (wrapEdges rest T)

private theorem wrapEdges_bag (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).bag = T.bag := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem wrapEdges_subtreeVerts (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).subtreeVerts = T.subtreeVerts := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem wrapEdges_maxBagCard (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).maxBagCard = T.maxBagCard := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [DecidableEq V] in
private theorem wrapEdges_size (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).size = T.size + es.length := by
  induction es with
  | nil => simp [wrapEdges]
  | cons _ rest ih => simp only [wrapEdges, EdgeNiceTree.size, List.length_cons, ih]; omega

omit [DecidableEq V] in
private theorem wrapEdges_subtreeEdges (es : List (Sym2 V)) (T : EdgeNiceTree V) :
    (wrapEdges es T).subtreeEdges = es ++ T.subtreeEdges := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    dsimp only [wrapEdges, EdgeNiceTree.subtreeEdges]
    have he : s(e.out.1, e.out.2) = e := Sym2.mk_fst_out_snd_out e
    rw [he, ih, List.cons_append]

private theorem wrapEdges_localValid {G : SimpleGraph V} (es : List (Sym2 V))
    (T : EdgeNiceTree V) (hT : T.LocalValid G) (hnd : es.Nodup)
    (hdisj : List.Disjoint es T.subtreeEdges)
    (hG : ∀ e ∈ es, G.Adj e.out.1 e.out.2 ∧ e.out.1 ∈ T.bag ∧ e.out.2 ∈ T.bag) :
    (wrapEdges es T).LocalValid G := by
  induction es with
  | nil => exact hT
  | cons e rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hnot_r : e ∉ rest := (List.nodup_cons.mp hnd).1
    have hdisj_r : List.Disjoint rest T.subtreeEdges := fun x hx =>
      hdisj (List.mem_cons_of_mem _ hx)
    have hvalid_r := ih hnd_r hdisj_r (fun x hx => hG x (List.mem_cons_of_mem _ hx))
    obtain ⟨hadj, hu, hv⟩ := hG e List.mem_cons_self
    refine ⟨hadj, ?_, ?_, ?_, hvalid_r⟩
    · rwa [wrapEdges_bag]
    · rwa [wrapEdges_bag]
    · rw [wrapEdges_subtreeEdges, Sym2.mk_fst_out_snd_out, List.mem_append, not_or]
      exact ⟨hnot_r, hdisj List.mem_cons_self⟩

/-- Bottom-up insertion of available edges of `G` into a `SimpleGraph.NiceTree V`, returning the
resulting `EdgeNiceTree V` and the remaining unintroduced edges. -/
private noncomputable def insertEdges (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (T : SimpleGraph.NiceTree V) (avail : Finset (Sym2 V)) :
    EdgeNiceTree V × Finset (Sym2 V) := by
  classical
  match T with
  | .leaf => exact (.leaf, avail)
  | .introduce v c =>
    let res := insertEdges G c avail
    let bagNow := insert v c.bag
    let ready : Finset (Sym2 V) := res.2.filter fun e => ∀ x ∈ e, x ∈ bagNow
    exact (wrapEdges ready.toList (.introduceVertex v res.1), res.2 \ ready)
  | .forget v c =>
    let res := insertEdges G c avail
    exact (.forget v res.1, res.2)
  | .join l r =>
    let resL := insertEdges G l avail
    let resR := insertEdges G r resL.2
    exact (.join resL.1 resR.1, resR.2)

/-- Combined invariants of `insertEdges` proved by one structural induction on `T`. -/
private theorem insertEdges_invariants (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (T : SimpleGraph.NiceTree V) (hvalid : T.LocalValid)
    (avail : Finset (Sym2 V)) (havail : avail ⊆ G.edgeFinset) :
    let res := insertEdges G T avail
    res.1.bag = T.bag ∧
    res.1.subtreeVerts = T.subtreeVerts ∧
    res.1.maxBagCard = T.maxBagCard ∧
    res.2 ⊆ avail ∧
    (∀ e : Sym2 V, e ∈ res.1.subtreeEdges ↔ e ∈ avail \ res.2) ∧
    res.1.LocalValid G ∧
    res.1.size = T.size + (avail \ res.2).card ∧
    (∀ e ∈ avail, ∀ u v : V, e = s(u, v) → T.CoversFinset {u, v} → e ∉ res.2) := by
  classical
  induction T generalizing avail with
  | leaf =>
    refine ⟨rfl, rfl, rfl, Finset.Subset.rfl,
      fun e => by simp [insertEdges, EdgeNiceTree.subtreeEdges],
      trivial, by simp [insertEdges, EdgeNiceTree.size, SimpleGraph.NiceTree.size_leaf], ?_⟩
    intro e _ u v _ hcov
    have hu : u ∈ (∅ : Finset V) := hcov (by simp)
    exact (Finset.notMem_empty u hu).elim
  | introduce v c ih =>
    obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ := ih hvalid.2 avail havail
    set res := insertEdges G c avail
    set bagNow := insert v c.bag
    set ready : Finset (Sym2 V) := res.2.filter fun e => ∀ x ∈ e, x ∈ bagNow
    have hready_sub : ready ⊆ res.2 := Finset.filter_subset _ _
    have hsub' : res.2 \ ready ⊆ avail := (Finset.sdiff_subset).trans hsub
    have hsdiff_eq : avail \ (res.2 \ ready) = (avail \ res.2) ∪ ready := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨ha, hnot⟩
        by_cases hr : e ∈ res.2
        · right; by_contra hnr; exact hnot ⟨hr, hnr⟩
        · left; exact ⟨ha, hr⟩
      · rintro (⟨ha, hnr⟩ | hre)
        · exact ⟨ha, fun h => hnr h.1⟩
        · exact ⟨hsub (hready_sub hre), fun h => h.2 hre⟩
    have hdisj_sr : Disjoint (avail \ res.2) ready := by
      rw [Finset.disjoint_left]; intro e he hr
      exact (Finset.mem_sdiff.mp he).2 (hready_sub hr)
    refine ⟨?_, ?_, ?_, hsub', ?_, ?_, ?_, ?_⟩
    · change (wrapEdges ready.toList (.introduceVertex v res.1)).bag = insert v c.bag
      rw [wrapEdges_bag]; exact congrArg (insert v) hbag
    · change (wrapEdges ready.toList (.introduceVertex v res.1)).subtreeVerts =
      insert v c.subtreeVerts
      rw [wrapEdges_subtreeVerts]; exact congrArg (insert v) hverts
    · change (wrapEdges ready.toList (.introduceVertex v res.1)).maxBagCard =
          max (insert v c.bag).card c.maxBagCard
      rw [wrapEdges_maxBagCard]; dsimp only [EdgeNiceTree.maxBagCard]; rw [hbag, hmax]
    · intro e
      change e ∈ (wrapEdges ready.toList (.introduceVertex v res.1)).subtreeEdges ↔
        e ∈ avail \ (res.2 \ ready)
      rw [wrapEdges_subtreeEdges, List.mem_append, Finset.mem_toList, hsdiff_eq, Finset.mem_union]
      dsimp only [EdgeNiceTree.subtreeEdges]
      rw [hedge e, or_comm]
    · change (wrapEdges ready.toList (.introduceVertex v res.1)).LocalValid G
      refine wrapEdges_localValid ready.toList (.introduceVertex v res.1)
        ⟨hverts.symm ▸ hvalid.1, hlv⟩ (Finset.nodup_toList ready) ?_ ?_
      · intro e he hmem
        have hre : e ∈ ready := (Finset.mem_toList).mp he
        have h1 : e ∈ avail \ res.2 := (hedge e).mp hmem
        exact (Finset.mem_sdiff.mp h1).2 (hready_sub hre)
      · intro e he
        have hre : e ∈ ready := (Finset.mem_toList).mp he
        have heG : e ∈ G.edgeFinset := havail (hsub (hready_sub hre))
        have hadj : G.Adj e.out.1 e.out.2 := sym2_adj_out (SimpleGraph.mem_edgeFinset.mp heG)
        have hend := (Finset.mem_filter.mp hre).2
        have hu : e.out.1 ∈ insert v res.1.bag := by
          rw [hbag]; exact hend e.out.1 (Sym2.out_fst_mem e)
        have hv : e.out.2 ∈ insert v res.1.bag := by
          rw [hbag]; exact hend e.out.2 (Sym2.out_snd_mem e)
        exact ⟨hadj, hu, hv⟩
    · change (wrapEdges ready.toList (.introduceVertex v res.1)).size =
          c.size + 1 + (avail \ (res.2 \ ready)).card
      rw [wrapEdges_size, Finset.length_toList, EdgeNiceTree.size, hsz, hsdiff_eq,
        Finset.card_union_of_disjoint hdisj_sr]
      omega
    · intro e he u w heq hcov_uw hmem
      have h1 := Finset.mem_sdiff.mp hmem
      rcases hcov_uw with hbag_uw | hc_uw
      · apply h1.2
        refine Finset.mem_filter.mpr ⟨h1.1, fun x hx => ?_⟩
        rw [heq, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact hbag_uw (by simp)
        · exact hbag_uw (by simp)
      · exact hcov e he u w heq hc_uw h1.1
  | forget v c ih =>
    obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ := ih hvalid.2 avail havail
    set res := insertEdges G c avail
    refine ⟨?_, hverts, ?_, hsub, hedge, ⟨hbag.symm ▸ hvalid.1, hlv⟩, ?_, ?_⟩
    · change res.1.bag.erase v = c.bag.erase v; rw [hbag]
    · change max (res.1.bag.erase v).card res.1.maxBagCard =
          max (c.bag.erase v).card c.maxBagCard
      rw [hbag, hmax]
    · change res.1.size + 1 = (SimpleGraph.NiceTree.forget v c).size + (avail \ res.2).card
      rw [SimpleGraph.NiceTree.size_forget, hsz]; omega
    · intro e he u w heq hcov_uw
      rcases hcov_uw with hbag_uw | hc_uw
      · exact hcov e he u w heq
          (SimpleGraph.NiceTree.coversFinset_of_subset_bag
            (hbag_uw.trans (Finset.erase_subset v _)))
      · exact hcov e he u w heq hc_uw
  | join l r ihL ihR =>
    obtain ⟨hbagL, hvertsL, hmaxL, hsubL, hedgeL, hlvL, hszL, hcovL⟩ :=
      ihL hvalid.2.2.1 avail havail
    set resL := insertEdges G l avail
    obtain ⟨hbagR, hvertsR, hmaxR, hsubR, hedgeR, hlvR, hszR, hcovR⟩ :=
      ihR hvalid.2.2.2 resL.2 (hsubL.trans havail)
    set resR := insertEdges G r resL.2
    have hsub_all : resR.2 ⊆ avail := hsubR.trans hsubL
    have hsdiff_eq : avail \ resR.2 = (avail \ resL.2) ∪ (resL.2 \ resR.2) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨ha, hnr⟩
        by_cases hl : e ∈ resL.2
        · right; exact ⟨hl, hnr⟩
        · left; exact ⟨ha, hl⟩
      · rintro (⟨ha, hnl⟩ | ⟨hl, hnr⟩)
        · exact ⟨ha, fun h => hnl (hsubR h)⟩
        · exact ⟨hsubL hl, hnr⟩
    have hdisj_lr : Disjoint (avail \ resL.2) (resL.2 \ resR.2) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    refine ⟨hbagL, ?_, ?_, hsub_all, ?_, ?_, ?_, ?_⟩
    · change resL.1.subtreeVerts ∪ resR.1.subtreeVerts = l.subtreeVerts ∪ r.subtreeVerts
      rw [hvertsL, hvertsR]
    · change max resL.1.bag.card (max resL.1.maxBagCard resR.1.maxBagCard) =
        max l.bag.card (max l.maxBagCard r.maxBagCard)
      rw [hbagL, hmaxL, hmaxR]
    · intro e
      change e ∈ resL.1.subtreeEdges ++ resR.1.subtreeEdges ↔ e ∈ avail \ resR.2
      rw [List.mem_append, hedgeL e, hedgeR e, hsdiff_eq, Finset.mem_union]
    · refine ⟨hbagL.trans (hvalid.1.trans hbagR.symm),
        by rw [hvertsL, hbagL, hvertsR]; exact hvalid.2.1, ?_, hlvL, hlvR⟩
      intro e hL hR
      have h1 := (hedgeL e).mp hL
      have h2 := (hedgeR e).mp hR
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    · dsimp only [insertEdges, EdgeNiceTree.size]
      rw [SimpleGraph.NiceTree.size_join, hszL, hszR, hsdiff_eq,
        Finset.card_union_of_disjoint hdisj_lr]
      omega
    · intro e he u w heq hcov_uw
      rcases hcov_uw with hbag_uw | hL_uw | hR_uw
      · have hnotL := hcovL e he u w heq (SimpleGraph.NiceTree.coversFinset_of_subset_bag hbag_uw)
        exact fun h => hnotL (hsubR h)
      · have hnotL := hcovL e he u w heq hL_uw
        exact fun h => hnotL (hsubR h)
      · by_cases hl : e ∈ resL.2
        · exact hcovR e hl u w heq hR_uw
        · exact fun h => hl (hsubR h)

private theorem insertEdges_complete [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (P : SimpleGraph.NiceTree V) (hPlv : P.LocalValid)
    (hPcov : ∀ ⦃u v : V⦄, G.Adj u v → P.CoversFinset {u, v}) :
    let res := insertEdges G P G.edgeFinset
    res.1.LocalValid G ∧
    res.1.bag = P.bag ∧
    res.1.subtreeVerts = P.subtreeVerts ∧
    (∀ e : Sym2 V, e ∈ res.1.subtreeEdges ↔ e ∈ G.edgeFinset) ∧
    res.1.maxBagCard = P.maxBagCard ∧
    res.1.size = P.size + G.edgeFinset.card := by
  obtain ⟨hbag, hverts, hmax, hsub, hedge, hlv, hsz, hcov⟩ :=
    insertEdges_invariants G P hPlv G.edgeFinset Finset.Subset.rfl
  set res := insertEdges G P G.edgeFinset
  have hrem_empty : res.2 = ∅ := by
    ext e; simp only [Finset.notMem_empty, iff_false]
    intro he
    have heG : e ∈ G.edgeFinset := hsub he
    have hadj : G.Adj e.out.1 e.out.2 := sym2_adj_out (SimpleGraph.mem_edgeFinset.mp heG)
    exact hcov e heG e.out.1 e.out.2 (Sym2.mk_fst_out_snd_out e).symm (hPcov hadj) he
  refine ⟨hlv, hbag, hverts, fun e => ?_, hmax, ?_⟩
  · rw [hedge e, hrem_empty, Finset.sdiff_empty]
  · rw [hsz, hrem_empty, Finset.sdiff_empty]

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
  refine ⟨⟨(insertEdges G N.tree G.edgeFinset).1, hlv, hbag.trans N.bag_root, ?_, hedge⟩, ?_, ?_⟩
  · ext v; simp only [Finset.mem_univ, iff_true, hverts]; exact N.exists_mem_bag v
  · change (insertEdges G N.tree G.edgeFinset).1.maxBagCard - 1 ≤ D.width
    rw [hmax]; exact hNw
  · change (insertEdges G N.tree G.edgeFinset).1.size ≤ _
    rw [hsz]; exact Nat.add_le_add_right hNs _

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

private theorem pinPairNiceTree_invariants (a b : V) (hab : a ≠ b) (T : SimpleGraph.NiceTree V)
    (hvalid : T.LocalValid) :
    let P := pinPairNiceTree a b T
    P.bag = insert a (insert b T.bag) ∧
    P.subtreeVerts = insert a (insert b T.subtreeVerts) ∧
    P.maxBagCard ≤ T.maxBagCard + 2 ∧
    P.LocalValid ∧
    P.size ≤ 3 * T.size ∧
    (∀ K : Finset V, T.CoversFinset K → P.CoversFinset K) := by
  induction T with
  | leaf =>
    refine ⟨rfl, rfl, ?_, ?_,
      by simp [pinPairNiceTree, SimpleGraph.NiceTree.size_introduce,
        SimpleGraph.NiceTree.size_leaf],
      fun K hK => ?_⟩
    · dsimp only [pinPairNiceTree, SimpleGraph.NiceTree.maxBagCard, SimpleGraph.NiceTree.bag]
      have h1 : (insert a (insert b (∅ : Finset V))).card ≤ 2 := card_insert_insert_le a b ∅
      have h2 : (insert b (∅ : Finset V)).card ≤ 1 := by simp
      omega
    · exact ⟨by simp [SimpleGraph.NiceTree.subtreeVerts, hab],
        ⟨by simp [SimpleGraph.NiceTree.subtreeVerts], trivial⟩⟩
    · exact SimpleGraph.NiceTree.coversFinset_of_subset_bag (hK.trans (Finset.empty_subset _))
  | introduce v c ih =>
    obtain ⟨hbag, hverts, hmax, hlv, hsz, hcov⟩ := ih hvalid.2
    dsimp only [pinPairNiceTree]
    by_cases hv : v = a ∨ v = b
    · simp only [hv, ↓reduceIte]
      have hbag_eq : insert a (insert b c.bag) = insert a (insert b (insert v c.bag)) := by
        ext x; simp only [Finset.mem_insert]; rcases hv with rfl | rfl <;> tauto
      have hverts_eq : insert a (insert b c.subtreeVerts) =
          insert a (insert b (insert v c.subtreeVerts)) := by
        ext x; simp only [Finset.mem_insert]; rcases hv with rfl | rfl <;> tauto
      refine ⟨hbag.trans hbag_eq, hverts.trans hverts_eq,
        hmax.trans (Nat.add_le_add_right (le_max_right _ _) 2), hlv,
        hsz.trans (by rw [SimpleGraph.NiceTree.size_introduce]; omega),
        fun K hK => hK.elim (fun hsub => SimpleGraph.NiceTree.coversFinset_of_subset_bag
          (hsub.trans (by rw [hbag, hbag_eq]; exact subset_insert_insert a b _))) (hcov K)⟩
    · simp only [hv, ↓reduceIte]
      have hva : v ≠ a := fun h => hv (Or.inl h)
      have hvb : v ≠ b := fun h => hv (Or.inr h)
      have hbag_eq : insert v (insert a (insert b c.bag)) =
        insert a (insert b (insert v c.bag)) := by
        ext x; simp only [Finset.mem_insert]; tauto
      have hverts_eq : insert v (insert a (insert b c.subtreeVerts)) =
          insert a (insert b (insert v c.subtreeVerts)) := by
        ext x; simp only [Finset.mem_insert]; tauto
      refine ⟨by dsimp [SimpleGraph.NiceTree.bag]; rw [hbag, hbag_eq],
        by dsimp [SimpleGraph.NiceTree.subtreeVerts]; rw [hverts, hverts_eq],
        by
          dsimp only [SimpleGraph.NiceTree.maxBagCard]
          rw [hbag, hbag_eq]
          exact max_card_insert_insert_le a b _ hmax,
        ⟨by rw [hverts]; simp [hva, hvb, hvalid.1], hlv⟩,
        by rw [SimpleGraph.NiceTree.size_introduce, SimpleGraph.NiceTree.size_introduce]; omega,
        fun K hK => hK.imp
          (fun hsub => hsub.trans (by rw [hbag, hbag_eq]; exact subset_insert_insert a b _))
          (hcov K)⟩
  | forget v c ih =>
    obtain ⟨hbag, hverts, hmax, hlv, hsz, hcov⟩ := ih hvalid.2
    dsimp only [pinPairNiceTree]
    by_cases hv : v = a ∨ v = b
    · simp only [hv, ↓reduceIte]
      have hbag_eq : insert a (insert b c.bag) = insert a (insert b (c.bag.erase v)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]; rcases hv with rfl | rfl <;> tauto
      refine ⟨hbag.trans hbag_eq, hverts,
        hmax.trans (Nat.add_le_add_right (le_max_right _ _) 2), hlv,
        hsz.trans (by rw [SimpleGraph.NiceTree.size_forget]; omega),
        fun K hK => hK.elim (fun hsub => SimpleGraph.NiceTree.coversFinset_of_subset_bag
          (hsub.trans (by rw [hbag, hbag_eq]; exact subset_insert_insert a b _))) (hcov K)⟩
    · simp only [hv, ↓reduceIte]
      have hva : v ≠ a := fun h => hv (Or.inl h)
      have hvb : v ≠ b := fun h => hv (Or.inr h)
      have hbag_eq : (insert a (insert b c.bag)).erase v = insert a (insert b (c.bag.erase v)) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxv, rfl | rfl | hxc⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hxv, hxc⟩)
        · rintro (rfl | rfl | ⟨hxv, hxc⟩)
          · exact ⟨hva.symm, Or.inl rfl⟩
          · exact ⟨hvb.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hxv, Or.inr (Or.inr hxc)⟩
      refine ⟨by dsimp [SimpleGraph.NiceTree.bag]; rw [hbag, hbag_eq], hverts,
        by
          dsimp only [SimpleGraph.NiceTree.maxBagCard]
          rw [hbag, hbag_eq]
          exact max_card_insert_insert_le a b _ hmax,
        ⟨by rw [hbag]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvalid.1), hlv⟩,
        by rw [SimpleGraph.NiceTree.size_forget, SimpleGraph.NiceTree.size_forget]; omega,
        fun K hK => hK.imp
          (fun hsub => hsub.trans (by rw [hbag, hbag_eq]; exact subset_insert_insert a b _))
          (hcov K)⟩
  | join l r ihL ihR =>
    obtain ⟨hbagL, hvertsL, hmaxL, hlvL, hszL, hcovL⟩ := ihL hvalid.2.2.1
    obtain ⟨hbagR, hvertsR, hmaxR, hlvR, hszR, hcovR⟩ := ihR hvalid.2.2.2
    refine ⟨hbagL, ?_, ?_, ?_,
      by dsimp only [pinPairNiceTree]; rw [SimpleGraph.NiceTree.size_join,
        SimpleGraph.NiceTree.size_join]; omega,
      fun K hK => hK.imp
        (fun hsub => hsub.trans (hbagL ▸ subset_insert_insert a b _))
        (fun h => h.imp (hcovL K) (hcovR K))⟩
    · change (pinPairNiceTree a b l).subtreeVerts ∪ (pinPairNiceTree a b r).subtreeVerts =
          insert a (insert b (l.subtreeVerts ∪ r.subtreeVerts))
      rw [hvertsL, hvertsR]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    · dsimp only [pinPairNiceTree, SimpleGraph.NiceTree.maxBagCard]
      rw [hbagL]
      exact max_card_insert_insert_le a b l.bag
        (max_le (hmaxL.trans (Nat.add_le_add_right (le_max_left _ _) 2))
          (hmaxR.trans (Nat.add_le_add_right (le_max_right _ _) 2)))
    · refine ⟨by rw [hbagL, hbagR, hvalid.1], ?_, hlvL, hlvR⟩
      rw [hvertsL, hbagL, hvertsR, Finset.disjoint_left]
      intro x hxL hxR
      have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hxL
      simp only [Finset.mem_insert, not_or] at h1 h2 hxR
      rcases h1 with rfl | rfl | hxl
      · exact h2.1 rfl
      · exact h2.2.1 rfl
      · rcases hxR with rfl | rfl | hxr
        · exact h2.1 rfl
        · exact h2.2.1 rfl
        · exact Finset.disjoint_left.mp hvalid.2.1 (Finset.mem_sdiff.mpr ⟨hxl, h2.2.2⟩) hxr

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
  set P := pinPairNiceTree a b N.tree
  obtain ⟨hlv, hbag, hverts, hedge, hmax, hsz⟩ :=
    insertEdges_complete P hPlv fun _ _ h => hPcov _ (N.exists_adj_mem_bag h)
  refine ⟨(insertEdges G P G.edgeFinset).1, hlv, ?_, ?_, hedge, ?_, ?_⟩
  · rw [hbag, hPbag, N.bag_root]; rfl
  · ext v; simp only [Finset.mem_univ, iff_true, hverts, hPverts]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (N.exists_mem_bag v))
  · change (insertEdges G P G.edgeFinset).1.maxBagCard - 1 ≤ D.width + 2
    rw [hmax]
    have hNw' : N.tree.maxBagCard - 1 ≤ D.width := hNw
    omega
  · rw [hsz]
    have : P.size ≤ 3 * ((3 * D.width + 5) * (Fintype.card V + 1)) :=
      hPsz.trans (Nat.mul_le_mul_left 3 hNs)
    omega

end DecidableEdgeNice

end EdgeNiceTreeDecomp

end Cslib.SimpleGraph
