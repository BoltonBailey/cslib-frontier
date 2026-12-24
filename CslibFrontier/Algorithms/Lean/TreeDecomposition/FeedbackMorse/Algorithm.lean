/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.FeedbackMorse.EdgeNiceTree

/-!
# Dynamic Programming Specification for Weighted Feedback Morse Matching

Specifies and verifies the bottom-up dynamic-programming recurrences over directed edge-refined
nice tree decompositions (`SimpleGraph.EdgeNiceTree`) for weighted feedback Morse matching and
feedback Morse order optimization on finite loopless digraphs, after
[Philip and Vågset][PhilipVagset2026].

## Main definitions
* `dpLeaf`, `dpIntroVertex`, `dpIntroEdge`, `dpForgetVertex`, `dpJoin`, `dpTable`, `solveFMM`.

## Main results
* `dpTable_eq_rfmoOpt`, `solveFMM_eq_fmoOpt_and_fmmOpt`,
  `exists_niceTreeDecomposition_solveFMM`.

## Provenance, Scope, and Representation Boundary

Pure mathematical dynamic-programming specification and correctness step after
[Philip and Vågset][PhilipVagset2026] (arXiv:2603.05406, SoCG 2026). `dpTable` and `solveFMM`
are `noncomputable` real-valued recurrences over `WithTop ℝ`: `dpTable_eq_rfmoOpt` proves exact
agreement with `rfmoOpt`, and `exists_niceTreeDecomposition_solveFMM` establishes existence of a
width-`≤ k` nice tree decomposition with a linear refined-tree size bound on which `solveFMM`
equals `fmmOpt` and `fmoOpt`. No executable FPT program or machine (Word-RAM / Turing-machine)
running-time bound is proved here. Unlike undirected edge-nice decompositions, the ordered-arc
refinement distinguishes opposite directed arcs `(u, v)` and `(v, u)`.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse

open Cslib.SimpleGraph

/-! ### Dynamic-programming recurrences and inductive invariant (`dpTable_eq_rfmoOpt`) -/

section DynamicProgram

variable {V : Type*} [DecidableEq V]

/-- Leaf recurrence. -/
@[expose] def dpLeaf (g : List V) (U : Finset V) : WithTop ℝ :=
  if g = [] ∧ U = ∅ then (0 : ℝ) else ⊤

/-- Introduce-vertex recurrence. -/
@[expose] def dpIntroVertex (v : V) (X_s : Finset V) (childTbl : List V → Finset V → WithTop ℝ)
    (g' : List V) (U_t : Finset V) : WithTop ℝ :=
  if v ∈ U_t then ⊤ else childTbl (g'.erase v) (U_t ∩ X_s)

/-- Introduce-edge recurrence. -/
@[expose] def dpIntroEdge (u v : V) (childTbl : List V → Finset V → WithTop ℝ)
    (g : List V) (U_t : Finset V) : WithTop ℝ :=
  if g.idxOf u < g.idxOf v then
    childTbl g U_t
  else if g.idxOf v < g.idxOf u ∧ u ∈ U_t ∧ v ∈ U_t then
    childTbl g ((U_t.erase u).erase v)
  else
    ⊤

/-- Forget-vertex recurrence. -/
@[expose] def dpForgetVertex (ω : V → ℝ) (v : V) (childTbl : List V → Finset V → WithTop ℝ)
    (g : List V) (U_t : Finset V) : WithTop ℝ :=
  (Finset.range (g.length + 1)).inf fun i =>
    min (childTbl (g.insertIdx i v) U_t + (ω v : WithTop ℝ))
        (childTbl (g.insertIdx i v) (insert v U_t))

/-- Bag-internal matched vertices `M_I(g)` at a join bag. -/
@[expose] noncomputable def bagInternalMatched (G : _root_.Digraph V) (X : Finset V) (g : List V) :
    Finset V :=
  let _ : DecidablePred (fun x : V => ∃ y ∈ X,
      (G.Adj x y ∧ g.idxOf y < g.idxOf x) ∨ (G.Adj y x ∧ g.idxOf x < g.idxOf y)) :=
    Classical.decPred _
  X.filter fun x => ∃ y ∈ X,
    (G.Adj x y ∧ g.idxOf y < g.idxOf x) ∨ (G.Adj y x ∧ g.idxOf x < g.idxOf y)

private theorem bagInternalMatched_subset (G : _root_.Digraph V) (X : Finset V) (g : List V) :
    bagInternalMatched G X g ⊆ X :=
  @Finset.filter_subset _ _ (Classical.decPred _) _

/-- Join recurrence. -/
@[expose] noncomputable def dpJoin (G : _root_.Digraph V) (X_t : Finset V)
    (leftTbl rightTbl : List V → Finset V → WithTop ℝ) (g : List V) (U_t : Finset V) :
    WithTop ℝ :=
  let MI := bagInternalMatched G X_t g
  if MI ⊆ U_t then
    ((U_t \ MI).powerset).inf fun A =>
      leftTbl g (MI ∪ A) + rightTbl g (MI ∪ ((U_t \ MI) \ A))
  else
    ⊤

/-- Bottom-up dynamic-programming evaluator over `SimpleGraph.EdgeNiceTree V`. -/
@[expose] noncomputable def dpTable (ω : V → ℝ) :
    EdgeNiceTree V → List V → Finset V → WithTop ℝ
  | .leaf => dpLeaf
  | .introduceVertex v c => dpIntroVertex v c.bag (dpTable ω c)
  | .introduceEdge u v c => dpIntroEdge u v (dpTable ω c)
  | .forget v c => dpForgetVertex ω v (dpTable ω c)
  | .join l r => dpJoin (processedGraph l) l.bag (dpTable ω l) (dpTable ω r)

/-- Inductive DP invariant at node `t`: `dpTable` matches `rfmoOpt` on all valid bag states. -/
private abbrev DPTableEq (ω : V → ℝ) (t : EdgeNiceTree V) : Prop :=
  ∀ {g : List V}, IsVertexOrder t.bag g → ∀ {U : Finset V}, U ⊆ t.bag →
    dpTable ω t g U = rfmoOpt t.subtreeVerts (processedGraph t) ω t.bag g U

private theorem rfmoOpt_le_rfmoOpt {W₁ X₁ W₂ X₂ : Finset V} {G₁ G₂ : _root_.Digraph V}
    {ω : V → ℝ} {g₁ g₂ : List V} {U₁ U₂ : Finset V}
    (h : ∀ π, IsConsistentRFMO W₂ G₂ X₂ g₂ U₂ π →
      ∃ π', IsConsistentRFMO W₁ G₁ X₁ g₁ U₁ π' ∧
        rfmoCost ω W₁ X₁ G₁ π' = rfmoCost ω W₂ X₂ G₂ π) :
    rfmoOpt W₁ G₁ ω X₁ g₁ U₁ ≤ rfmoOpt W₂ G₂ ω X₂ g₂ U₂ :=
  le_rfmoOpt_iff.mpr fun π hπ => by
    obtain ⟨π', hπ', hcost⟩ := h π hπ
    exact hcost ▸ rfmoOpt_le_of_consistent hπ'

private theorem rfmoOpt_eq_of_consistent_iff {W₁ X₁ W₂ X₂ : Finset V} {G₁ G₂ : _root_.Digraph V}
    {ω : V → ℝ} {g₁ g₂ : List V} {U₁ U₂ : Finset V}
    (hiff : ∀ π, IsConsistentRFMO W₁ G₁ X₁ g₁ U₁ π ↔ IsConsistentRFMO W₂ G₂ X₂ g₂ U₂ π)
    (hcost : ∀ π, IsConsistentRFMO W₁ G₁ X₁ g₁ U₁ π →
      rfmoCost ω W₁ X₁ G₁ π = rfmoCost ω W₂ X₂ G₂ π) :
    rfmoOpt W₁ G₁ ω X₁ g₁ U₁ = rfmoOpt W₂ G₂ ω X₂ g₂ U₂ :=
  le_antisymm
    (rfmoOpt_le_rfmoOpt fun π hπ => ⟨π, (hiff π).mpr hπ, hcost π ((hiff π).mpr hπ)⟩)
    (rfmoOpt_le_rfmoOpt fun π hπ => ⟨π, (hiff π).mp hπ, (hcost π hπ).symm⟩)

private theorem le_rfmoOpt_add {W X : Finset V} {G : _root_.Digraph V} {ω : V → ℝ}
    {g : List V} {U : Finset V} {r a : WithTop ℝ}
    (h : ∀ π, IsConsistentRFMO W G X g U π → r ≤ (rfmoCost ω W X G π : WithTop ℝ) + a) :
    r ≤ rfmoOpt W G ω X g U + a := by
  by_cases htop : rfmoOpt W G ω X g U = ⊤
  · simp [htop]
  obtain ⟨π, hπ, hmin⟩ := exists_consistent_eq_rfmoOpt htop
  exact hmin ▸ h π hπ

private theorem filter_mem_erase {l : List V} (hnd : l.Nodup) (X : Finset V) (v : V) :
    (l.filter (· ∈ X)).erase v = l.filter (· ∈ X.erase v) := by
  rw [(hnd.filter _).erase_eq_filter, List.filter_filter]
  exact List.filter_congr fun x _ => by by_cases h : x = v <;> simp [h]

private theorem listBackwardArcs_sup_singleArc (G : _root_.Digraph V) (u v : V) (π : List V) :
    listBackwardArcs (G ⊔ singleArc u v) π =
      if u ∈ π ∧ π.idxOf v < π.idxOf u then
        listBackwardArcs G π ⊔ singleArc u v
      else listBackwardArcs G π := by
  ext a b
  split_ifs <;> simp only [listBackwardArcs_adj, Digraph.sup_adj, singleArc_adj] <;> grind

private theorem listBackwardArcs_sup (G₁ G₂ : _root_.Digraph V) (π : List V) :
    listBackwardArcs (G₁ ⊔ G₂) π = listBackwardArcs G₁ π ⊔ listBackwardArcs G₂ π := by
  ext a b
  simp only [listBackwardArcs_adj, Digraph.sup_adj, or_and_right]

omit [DecidableEq V] in
private theorem isMatched_sup_singleArc_of_ne {M : _root_.Digraph V} {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) :
    MorseDigraph.IsMatched (M ⊔ singleArc u v) x ↔ MorseDigraph.IsMatched M x := by
  refine MorseDigraph.isMatched_sup.trans (or_iff_left ?_)
  rintro (⟨w, hw⟩ | ⟨z, hz⟩)
  exacts [hxu hw.1, hxv hz.2]

private theorem listBackwardArcs_sublist_eq {t : EdgeNiceTree V} (ht : DigraphValid t)
    {π₁ π₂ : List V} (hsub : π₁.Sublist π₂) (hnd : π₂.Nodup)
    (hvo : IsVertexOrder t.subtreeVerts π₁) :
    listBackwardArcs (processedGraph t) π₁ = listBackwardArcs (processedGraph t) π₂ := by
  ext a b
  simp only [listBackwardArcs_adj]
  refine and_congr_right fun hab => ?_
  obtain ⟨ha, hb, _⟩ := ht.adj_mem_subtreeVerts hab
  have ha₁ : a ∈ π₁ := (hvo.2 a).mpr ha
  have ha₂ : a ∈ π₂ := hsub.subset ha₁
  simp only [ha₁, ha₂, true_and]
  exact sublist_idxOf_lt_iff hsub hnd ((hvo.2 b).mpr hb) ha₁

omit [DecidableEq V] in
private theorem isArcMatching_of_le {G₁ G₂ M₁ M₂ : _root_.Digraph V}
    (hM : MorseDigraph.IsArcMatching G₂ M₂) (hle₁ : M₁ ≤ G₁) (hle : M₁ ≤ M₂) :
    MorseDigraph.IsArcMatching G₁ M₁ :=
  { le := hle₁
    out_unique := fun _ _ _ h₁ h₂ => hM.out_unique (hle h₁) (hle h₂)
    in_unique := fun _ _ _ h₁ h₂ => hM.in_unique (hle h₁) (hle h₂)
    no_consecutive := fun _ _ _ h₁ h₂ => hM.no_consecutive (hle h₁) (hle h₂) }

/-- Restricting an order `π` whose backward arcs form an arc matching of `G ≥ processedGraph s` to
the subtree of `s` gives a consistent R-FMO order on `s` with the same backward arcs of
`processedGraph s`. -/
private theorem isConsistentRFMO_filter {s : EdgeNiceTree V} (hs : DigraphValid s)
    {W : Finset V} {G : _root_.Digraph V} {g π : List V} {U : Finset V}
    (hvo : IsVertexOrder W π) (hW : s.subtreeVerts ⊆ W) (hle : processedGraph s ≤ G)
    (hmatch : MorseDigraph.IsArcMatching G (listBackwardArcs G π))
    (hfil : π.filter (· ∈ s.bag) = g)
    (hU_sub : U ⊆ s.bag)
    (hU : ∀ x ∈ s.bag,
      x ∈ U ↔ MorseDigraph.IsMatched (listBackwardArcs (processedGraph s) π) x) :
    IsConsistentRFMO s.subtreeVerts (processedGraph s) s.bag g U
        (π.filter (· ∈ s.subtreeVerts)) ∧
      listBackwardArcs (processedGraph s) (π.filter (· ∈ s.subtreeVerts)) =
        listBackwardArcs (processedGraph s) π := by
  have hvo_s : IsVertexOrder s.subtreeVerts (π.filter (· ∈ s.subtreeVerts)) :=
    ⟨hvo.1.filter _, fun x => by
      rw [List.mem_filter, hvo.2, decide_eq_true_eq]
      exact ⟨And.right, fun hx => ⟨hW hx, hx⟩⟩⟩
  have hback := listBackwardArcs_sublist_eq hs List.filter_sublist hvo.1 hvo_s
  refine ⟨⟨⟨hvo_s, hback ▸ isArcMatching_of_le hmatch (fun _ _ h => h.1)
    fun _ _ h => ⟨hle h.1, h.2⟩⟩, s.bag_subset_subtreeVerts, ?_, hU_sub, hback ▸ hU⟩, hback⟩
  rw [List.filter_filter, ← hfil]
  refine List.filter_congr fun x _ => ?_
  by_cases hx : x ∈ s.bag
  · simp [hx, s.bag_subset_subtreeVerts hx]
  · simp [hx]

private theorem rfmoCost_erase (ω : V → ℝ) {W X : Finset V} {v : V} {G : _root_.Digraph V}
    {π : List V} [Decidable (MorseDigraph.IsMatched (listBackwardArcs G π) v)]
    (hvW : v ∈ W) (hvX : v ∈ X) :
    rfmoCost ω W (X.erase v) G π = rfmoCost ω W X G π +
      if MorseDigraph.IsMatched (listBackwardArcs G π) v then 0 else ω v := by
  classical
  have hsdiff : W \ X.erase v = insert v (W \ X) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    grind
  rw [rfmoCost_eq_sum, rfmoCost_eq_sum, hsdiff, Finset.filter_insert]
  by_cases hv : MorseDigraph.IsMatched (listBackwardArcs G π) v
  · simp only [MorseDigraph.isUnmatched_iff_not_isMatched, hv, not_true_eq_false, ↓reduceIte,
      add_zero]
  · simp only [MorseDigraph.isUnmatched_iff_not_isMatched, hv, not_false_eq_true, ↓reduceIte]
    rw [Finset.sum_insert (by simp [hvX]), add_comm]

private theorem rfmoCost_join_eq (ω : V → ℝ)
    {l r : EdgeNiceTree V} (hl : DigraphValid l) (hr : DigraphValid r)
    (hbag_eq : l.bag = r.bag) (hdisj : Disjoint (l.subtreeVerts \ l.bag) r.subtreeVerts)
    {π_l π_r π_t : List V}
    (hback_l : listBackwardArcs (processedGraph l) π_l =
      listBackwardArcs (processedGraph l) π_t)
    (hback_r : listBackwardArcs (processedGraph r) π_r =
      listBackwardArcs (processedGraph r) π_t) :
    rfmoCost ω l.subtreeVerts l.bag (processedGraph l) π_l +
      rfmoCost ω r.subtreeVerts r.bag (processedGraph r) π_r =
    rfmoCost ω (l.subtreeVerts ∪ r.subtreeVerts) l.bag
      (processedGraph l ⊔ processedGraph r) π_t := by
  classical
  have hdisj_R : Disjoint (r.subtreeVerts \ r.bag) l.subtreeVerts :=
    Finset.disjoint_left.mpr fun x hxR hxL =>
      Finset.disjoint_left.mp hdisj
        (Finset.mem_sdiff.mpr ⟨hxL, hbag_eq ▸ (Finset.mem_sdiff.mp hxR).2⟩)
        (Finset.mem_sdiff.mp hxR).1
  have hside : ∀ {t₁ t₂ : EdgeNiceTree V} (ht₂ : DigraphValid t₂)
      (hd : Disjoint (t₁.subtreeVerts \ t₁.bag) t₂.subtreeVerts)
      (M₁ : _root_.Digraph V) (π₂ : List V), ∀ z ∈ t₁.subtreeVerts \ t₁.bag,
      MorseDigraph.IsUnmatched M₁ z ↔
        MorseDigraph.IsUnmatched (M₁ ⊔ listBackwardArcs (processedGraph t₂) π₂) z := by
    intro t₁ t₂ ht₂ hd M₁ π₂ z hz
    refine (not_congr (MorseDigraph.isMatched_sup.trans (or_iff_left fun hm => ?_))).symm
    obtain ⟨a, b, hab, rfl | rfl⟩ := MorseDigraph.isMatched_iff_exists_adj.mp hm
    exacts [Finset.disjoint_left.mp hd hz (ht₂.adj_mem_subtreeVerts hab.1).1,
      Finset.disjoint_left.mp hd hz (ht₂.adj_mem_subtreeVerts hab.1).2.1]
  have hsdiff_union : (l.subtreeVerts ∪ r.subtreeVerts) \ l.bag =
      (l.subtreeVerts \ l.bag) ∪ (r.subtreeVerts \ r.bag) := by
    rw [← hbag_eq, Finset.union_sdiff_distrib]
  simp only [rfmoCost_eq_sum, hsdiff_union, Finset.filter_union, listBackwardArcs_sup,
    hback_l, hback_r]
  rw [Finset.sum_union ((hdisj.mono_right Finset.sdiff_subset).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · exact Finset.sum_congr (Finset.filter_congr fun z hz =>
      hside hr hdisj _ _ z hz) fun _ _ => rfl
  · exact Finset.sum_congr (Finset.filter_congr fun z hz => by
      rw [sup_comm]; exact hside hl hdisj_R _ _ z hz) fun _ _ => rfl

private theorem dpTable_eq_rfmoOpt_leaf (ω : V → ℝ) : DPTableEq ω .leaf := by
  classical
  intro g hg U hU
  have hg_nil : g = [] := by
    cases g with
    | nil => rfl
    | cons a _ => exact (Finset.notMem_empty a ((hg.2 a).mp List.mem_cons_self)).elim
  have hU_emp : U = ∅ := Finset.subset_empty.mp hU
  subst hg_nil hU_emp
  simp only [dpTable, dpLeaf, and_self, ↓reduceIte, EdgeNiceTree.subtreeVerts,
    processedGraph_leaf, EdgeNiceTree.bag]
  apply le_antisymm
  · exact le_rfmoOpt_iff.mpr fun _ _ => by rw [rfmoCost_eq_sum]; simp
  · have hcons : IsConsistentRFMO (∅ : Finset V) ⊥ ∅ [] ∅ [] :=
      ⟨⟨⟨List.nodup_nil, by simp⟩,
        isArcMatching_of_le (MorseDigraph.IsArcMatching.bot ⊥) (fun _ _ h => h.1)
          (fun _ _ h => h.1)⟩, Finset.Subset.refl _, rfl, Finset.Subset.refl _, by simp⟩
    exact (rfmoOpt_le_of_consistent hcons).trans (by rw [rfmoCost_eq_sum]; simp)

private theorem dpTable_eq_rfmoOpt_introduceVertex (ω : V → ℝ) (v : V) (c : EdgeNiceTree V)
    (ht : DigraphValid (.introduceVertex v c)) (ih : DPTableEq ω c) :
    DPTableEq ω (.introduceVertex v c) := by
  classical
  intro g hg U hU
  obtain ⟨hv_not_W, hc_val⟩ := ht
  rw [EdgeNiceTree.bag] at hg hU
  have hv_not_X : v ∉ c.bag := fun h => hv_not_W (c.bag_subset_subtreeVerts h)
  simp only [dpTable, dpIntroVertex, EdgeNiceTree.subtreeVerts,
    processedGraph_introduceVertex, EdgeNiceTree.bag]
  have hv_unmatched : ∀ π : List V,
      ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v := by
    rintro π (⟨w, hvw, _⟩ | ⟨u, huv, _⟩)
    exacts [hv_not_W (hc_val.adj_mem_subtreeVerts hvw).1,
      hv_not_W (hc_val.adj_mem_subtreeVerts huv).2.1]
  by_cases hvU : v ∈ U
  · simp only [hvU, ↓reduceIte]
    exact (rfmoOpt_eq_top_of_forall_not_consistent fun π ⟨_, _, _, _, hmask⟩ =>
      hv_unmatched π ((hmask v (Finset.mem_insert_self _ _)).mp hvU)).symm
  · simp only [hvU, ↓reduceIte]
    have hU_sub_c : U ⊆ c.bag := fun x hx =>
      (Finset.mem_insert.mp (hU hx)).resolve_left fun hxv => hvU (hxv ▸ hx)
    have hg_erase : IsVertexOrder c.bag (g.erase v) :=
      ⟨hg.1.erase v, fun x => by rw [hg.1.mem_erase_iff, hg.2, Finset.mem_insert]; grind⟩
    rw [Finset.inter_eq_left.mpr hU_sub_c, ih hg_erase hU_sub_c]
    have hsdiff_eq : insert v c.subtreeVerts \ insert v c.bag = c.subtreeVerts \ c.bag := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
    apply le_antisymm
    · refine rfmoOpt_le_rfmoOpt fun π_t ⟨⟨hvo_t, hmatch_t⟩, _, hfil_t, _, hmask_t⟩ => ?_
      have hfil_s : π_t.filter (· ∈ c.bag) = g.erase v := by
        rw [← hfil_t, filter_mem_erase hvo_t.1, Finset.erase_insert hv_not_X]
      obtain ⟨hcons_s, hback_eq⟩ := isConsistentRFMO_filter hc_val hvo_t
        (Finset.subset_insert _ _) le_rfl hmatch_t hfil_s hU_sub_c
        fun x hx => hmask_t x (Finset.mem_insert_of_mem hx)
      exact ⟨_, hcons_s, by simp only [rfmoCost_eq_sum, hsdiff_eq, hback_eq]⟩
    · refine rfmoOpt_le_rfmoOpt fun π_s ⟨⟨hvo_s, hmatch_s⟩, _, hfil_s, _, hmask_s⟩ => ?_
      obtain ⟨hvo_t, hsub, hfil_t⟩ :=
        extendOrderIntro_props c.bag_subset_subtreeVerts hv_not_W hg hvo_s hfil_s
      have hback_eq := (listBackwardArcs_sublist_eq hc_val hsub hvo_t.1 hvo_s).symm
      refine ⟨_, ⟨⟨hvo_t, hback_eq ▸ hmatch_s⟩,
        Finset.insert_subset_insert v c.bag_subset_subtreeVerts, hfil_t, hU, fun x hx => ?_⟩,
        by simp only [rfmoCost_eq_sum, hsdiff_eq, hback_eq]⟩
      rw [hback_eq]
      rcases Finset.mem_insert.mp hx with rfl | hx_c
      · exact ⟨fun h => (hvU h).elim, fun h => (hv_unmatched π_s h).elim⟩
      · exact hmask_s x hx_c

private theorem dpTable_eq_rfmoOpt_introduceEdge (ω : V → ℝ) (u v : V) (c : EdgeNiceTree V)
    (ht : DigraphValid (.introduceEdge u v c)) (ih : DPTableEq ω c) :
    DPTableEq ω (.introduceEdge u v c) := by
  classical
  intro g hg U hU
  obtain ⟨hu_bag, hv_bag, hne_uv, hnot_adj, hc_val⟩ := ht
  simp only [dpTable, dpIntroEdge, EdgeNiceTree.subtreeVerts,
    processedGraph_introduceEdge, EdgeNiceTree.bag]
  have hu_g : u ∈ g := (hg.2 u).mpr hu_bag
  have hv_g : v ∈ g := (hg.2 v).mpr hv_bag
  have hu_W : u ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hu_bag
  by_cases hfwd : g.idxOf u < g.idxOf v
  · simp only [hfwd, ↓reduceIte]
    rw [ih hg hU]
    have hback : ∀ {π : List V}, IsVertexOrder c.subtreeVerts π → π.filter (· ∈ c.bag) = g →
        listBackwardArcs (processedGraph c ⊔ singleArc u v) π =
          listBackwardArcs (processedGraph c) π := fun hvo hfil => by
      simp only [listBackwardArcs_sup_singleArc, (hvo.2 u).mpr hu_W, true_and,
        ← sublist_idxOf_lt_iff (hfil ▸ List.filter_sublist) hvo.1 hv_g hu_g,
        not_lt.mpr hfwd.le, ↓reduceIte]
    refine rfmoOpt_eq_of_consistent_iff (fun π => ?_) fun π ⟨⟨hvo, _⟩, _, hfil, _, _⟩ => by
      simp only [rfmoCost_eq_sum, hback hvo hfil]
    exact ⟨fun ⟨⟨hvo, hm⟩, hXW, hfil, hU_s, hmask⟩ =>
        ⟨⟨hvo, hback hvo hfil ▸ { hm with le := hm.le.trans le_sup_left }⟩, hXW, hfil, hU_s,
          hback hvo hfil ▸ hmask⟩,
      fun ⟨⟨hvo, hm⟩, hXW, hfil, hU_t, hmask⟩ =>
        ⟨⟨hvo, { hback hvo hfil ▸ hm with le := fun _ _ h => h.1 }⟩, hXW, hfil, hU_t,
          hback hvo hfil ▸ hmask⟩⟩
  · have hv_lt_u : g.idxOf v < g.idxOf u :=
      lt_of_le_of_ne (not_lt.mp hfwd) fun heq => hne_uv ((List.idxOf_inj hu_g).mp heq.symm)
    simp only [hfwd, hv_lt_u, true_and, ↓reduceIte]
    by_cases huvU : u ∈ U ∧ v ∈ U
    · simp only [huvU, and_self, ↓reduceIte]
      have hU_erase := ((Finset.erase_subset v _).trans (Finset.erase_subset u U)).trans hU
      rw [ih hg hU_erase]
      have hback_add : ∀ {π : List V}, IsVertexOrder c.subtreeVerts π → π.filter (· ∈ c.bag) = g →
          listBackwardArcs (processedGraph c ⊔ singleArc u v) π =
            listBackwardArcs (processedGraph c) π ⊔ singleArc u v := fun hvo hfil => by
        simp only [listBackwardArcs_sup_singleArc, (hvo.2 u).mpr hu_W, true_and,
          ← sublist_idxOf_lt_iff (hfil ▸ List.filter_sublist) hvo.1 hv_g hu_g, hv_lt_u, ↓reduceIte]
      refine rfmoOpt_eq_of_consistent_iff (fun π => ⟨?_, ?_⟩) fun π ⟨⟨hvo, _⟩, _, hfil, _, _⟩ => ?_
      · rintro ⟨⟨hvo, hmatch_s⟩, hXW, hfil, _, hmask_s⟩
        have hunm : ∀ x, (x = u ∨ x = v) →
            ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) x := by
          rintro _ (rfl | rfl) hm
          · exact absurd ((hmask_s _ hu_bag).mpr hm) (by simp)
          · exact absurd ((hmask_s _ hv_bag).mpr hm) (by simp)
        refine ⟨⟨hvo, ?_⟩, hXW, hfil, hU, fun x hx => ?_⟩
        · rw [hback_add hvo hfil]
          refine hmatch_s.sup (.of_eq_of_adj le_rfl (fun _ h => hne_uv (h.1.symm.trans h.2))
            fun _ _ _ _ _ h₁ h₂ _ _ => ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩) ?_
          rintro a b c d x hab ⟨rfl, rfl⟩ hx₁ hx₂
          exact (hunm x hx₂ (MorseDigraph.isMatched_iff_exists_adj.mpr ⟨a, b, hab, hx₁⟩)).elim
        · rw [hback_add hvo hfil]
          rcases eq_or_ne x u with rfl | hxu
          · exact ⟨fun _ => Or.inl ⟨v, Or.inr ⟨rfl, rfl⟩⟩, fun _ => huvU.1⟩
          rcases eq_or_ne x v with rfl | hxv
          · exact ⟨fun _ => Or.inr ⟨u, Or.inr ⟨rfl, rfl⟩⟩, fun _ => huvU.2⟩
          simpa [hxu, hxv, isMatched_sup_singleArc_of_ne hxu hxv] using hmask_s x hx
      · rintro ⟨⟨hvo, hmatch_t⟩, hXW, hfil, _, hmask_t⟩
        rw [hback_add hvo hfil] at hmatch_t hmask_t
        have hunm : ∀ x, (x = u ∨ x = v) →
            ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) x := by
          intro x hx hm
          obtain ⟨a, b, hab, hxab⟩ := MorseDigraph.isMatched_iff_exists_adj.mp hm
          obtain ⟨rfl, rfl⟩ := hmatch_t.eq_of_adj (Or.inl hab) (Or.inr ⟨rfl, rfl⟩) hxab hx
          exact hnot_adj hab.1
        refine ⟨⟨hvo, isArcMatching_of_le hmatch_t (fun _ _ h => h.1) (fun _ _ h => Or.inl h)⟩,
          hXW, hfil, hU_erase, fun x hx => ?_⟩
        rcases eq_or_ne x u with rfl | hxu
        · exact iff_of_false (by simp) (hunm _ (Or.inl rfl))
        rcases eq_or_ne x v with rfl | hxv
        · exact iff_of_false (by simp) (hunm _ (Or.inr rfl))
        simpa [hxu, hxv, isMatched_sup_singleArc_of_ne hxu hxv] using hmask_t x hx
      · rw [rfmoCost_eq_sum, rfmoCost_eq_sum, hback_add hvo hfil]
        refine Finset.sum_congr (Finset.filter_congr fun z hz => not_congr
          (isMatched_sup_singleArc_of_ne (fun h : z = u => (Finset.mem_sdiff.mp hz).2 (h ▸ hu_bag))
            (fun h : z = v => (Finset.mem_sdiff.mp hz).2 (h ▸ hv_bag))).symm) fun _ _ => rfl
    · simp only [huvU, ↓reduceIte]
      refine (rfmoOpt_eq_top_of_forall_not_consistent fun π ⟨⟨hvo, _⟩, _, hfil, _, hm⟩ => ?_).symm
      have hadj : (listBackwardArcs (processedGraph c ⊔ singleArc u v) π).Adj u v :=
        ⟨Or.inr ⟨rfl, rfl⟩, (hvo.2 u).mpr hu_W,
          (sublist_idxOf_lt_iff (hfil ▸ List.filter_sublist) hvo.1 hv_g hu_g).mp hv_lt_u⟩
      exact huvU ⟨(hm u hu_bag).mpr (Or.inl ⟨v, hadj⟩), (hm v hv_bag).mpr (Or.inr ⟨u, hadj⟩)⟩

private theorem dpTable_eq_rfmoOpt_forget (ω : V → ℝ) (v : V) (c : EdgeNiceTree V)
    (ht : DigraphValid (.forget v c)) (ih : DPTableEq ω c) :
    DPTableEq ω (.forget v c) := by
  classical
  intro g hg U hU
  obtain ⟨hv_bag, _⟩ := ht
  rw [EdgeNiceTree.bag] at hg hU
  simp only [dpTable, dpForgetVertex, EdgeNiceTree.subtreeVerts,
    processedGraph_forget, EdgeNiceTree.bag]
  have hv_not_g : v ∉ g := fun h => (Finset.mem_erase.mp ((hg.2 v).mp h)).1 rfl
  have hv_not_U : v ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
  have hv_W : v ∈ c.subtreeVerts := c.bag_subset_subtreeVerts hv_bag
  have hins_vo : ∀ i ∈ Finset.range (g.length + 1), IsVertexOrder c.bag (g.insertIdx i v) := by
    intro i hi
    have hle : i ≤ g.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine ⟨(List.perm_insertIdx v g hle).nodup_iff.mpr (List.nodup_cons.mpr ⟨hv_not_g, hg.1⟩),
      fun x => ?_⟩
    rw [List.mem_insertIdx hle, hg.2, Finset.mem_erase]
    grind
  have hU_sub_c : U ⊆ c.bag := hU.trans (Finset.erase_subset v c.bag)
  rw [Finset.inf_congr rfl fun i hi => by
    rw [ih (hins_vo i hi) hU_sub_c, ih (hins_vo i hi) (Finset.insert_subset hv_bag hU_sub_c)]]
  apply le_antisymm
  · -- Completeness
    refine le_rfmoOpt_iff.mpr fun π ⟨⟨hvo, hmatch⟩, _, hfil, _, hmask⟩ => ?_
    let g_c := π.filter (· ∈ c.bag)
    have hv_gc : v ∈ g_c := List.mem_filter.mpr ⟨(hvo.2 v).mpr hv_W, decide_eq_true hv_bag⟩
    have herase_gc : g_c.erase v = g := (filter_mem_erase hvo.1 c.bag v).trans hfil
    let i := g_c.idxOf v
    have hi_lt : i < g_c.length := List.idxOf_lt_length_of_mem hv_gc
    have hlen_gc : g_c.length = g.length + 1 := by
      rw [← herase_gc, List.length_erase_of_mem hv_gc]; omega
    have hins_gc : g.insertIdx i v = g_c := by
      rw [← herase_gc, ← List.eraseIdx_idxOf_eq_erase]
      simpa only [i, List.getElem_idxOf hi_lt] using List.insertIdx_eraseIdx_getElem hi_lt
    refine (Finset.inf_le (Finset.mem_range.mpr (hlen_gc ▸ hi_lt))).trans ?_
    by_cases hv_mat : MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v
    · refine (min_le_right _ _).trans ?_
      have hcons : IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag
          (g.insertIdx i v) (insert v U) π := ⟨⟨hvo, hmatch⟩, c.bag_subset_subtreeVerts,
        hins_gc.symm, Finset.insert_subset hv_bag hU_sub_c, fun x hx => by
          rcases eq_or_ne x v with rfl | hxv
          · exact iff_of_true (Finset.mem_insert_self _ _) hv_mat
          · simpa [hxv] using hmask x (Finset.mem_erase.mpr ⟨hxv, hx⟩)⟩
      refine (rfmoOpt_le_of_consistent hcons).trans ?_
      rw [rfmoCost_erase ω hv_W hv_bag]
      simp only [hv_mat, ↓reduceIte, add_zero, le_rfl]
    · refine (min_le_left _ _).trans ?_
      have hcons : IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag
          (g.insertIdx i v) U π :=
        ⟨⟨hvo, hmatch⟩, c.bag_subset_subtreeVerts, hins_gc.symm, hU_sub_c, fun x hx => by
          rcases eq_or_ne x v with rfl | hxv
          · exact iff_of_false hv_not_U hv_mat
          · exact hmask x (Finset.mem_erase.mpr ⟨hxv, hx⟩)⟩
      refine (add_le_add (rfmoOpt_le_of_consistent hcons) le_rfl).trans ?_
      rw [← WithTop.coe_add, rfmoCost_erase ω hv_W hv_bag]
      simp only [hv_mat, ↓reduceIte, le_rfl]
  · -- Soundness
    refine Finset.le_inf fun i hi => ?_
    have hcons : ∀ {U' : Finset V} {π : List V}, (∀ x ∈ c.bag.erase v, x ∈ U' ↔ x ∈ U) →
        IsConsistentRFMO c.subtreeVerts (processedGraph c) c.bag (g.insertIdx i v) U' π →
        IsConsistentRFMO c.subtreeVerts (processedGraph c) (c.bag.erase v) g U π := by
      rintro U' π hU' ⟨hsub, hXW, hfil_c, _, hmask_c⟩
      refine ⟨hsub, (Finset.erase_subset v c.bag).trans hXW, ?_, hU,
        fun x hx => (hU' x hx).symm.trans (hmask_c x (Finset.erase_subset v c.bag hx))⟩
      rw [← filter_mem_erase hsub.1.1 c.bag v, hfil_c, (hins_vo i hi).1.erase_eq_filter]
      exact filter_ne_insertIdx hv_not_g (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    refine le_min (le_rfmoOpt_add fun π hπ => ?_) (le_rfmoOpt_iff.mpr fun π hπ => ?_)
    · have hunm : ¬ MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v :=
        fun h => hv_not_U ((hπ.2.2.2.2 v hv_bag).mpr h)
      refine (rfmoOpt_le_of_consistent (hcons (fun _ _ => Iff.rfl) hπ)).trans ?_
      rw [← WithTop.coe_add, rfmoCost_erase ω hv_W hv_bag]
      simp only [hunm, ↓reduceIte, le_rfl]
    · have hmat : MorseDigraph.IsMatched (listBackwardArcs (processedGraph c) π) v :=
        (hπ.2.2.2.2 v hv_bag).mp (Finset.mem_insert_self v U)
      refine (rfmoOpt_le_of_consistent
        (hcons (fun x hx => by simp [(Finset.mem_erase.mp hx).1]) hπ)).trans ?_
      rw [rfmoCost_erase ω hv_W hv_bag]
      simp only [hmat, ↓reduceIte, add_zero, le_rfl]

/-- Membership in `bagInternalMatched G X g`, read off any order `π` restricting to `g` on `X`:
`x` is an endpoint of a backward arc of `G` inside `X`. -/
private theorem mem_bagInternalMatched_iff {G : _root_.Digraph V} {X : Finset V} {g π : List V}
    (hg : IsVertexOrder X g) (hnd : π.Nodup) (hfil : π.filter (· ∈ X) = g) {x : V}
    (hx : x ∈ X) :
    x ∈ bagInternalMatched G X g ↔
      ∃ a ∈ X, ∃ b ∈ X, (listBackwardArcs G π).Adj a b ∧ (x = a ∨ x = b) := by
  have hmem_π : ∀ a ∈ X, a ∈ π := fun a ha =>
    (List.mem_filter.mp (hfil.symm ▸ (hg.2 a).mpr ha)).1
  have hlt : ∀ a ∈ X, ∀ b ∈ X, g.idxOf b < g.idxOf a ↔ π.idxOf b < π.idxOf a :=
    fun a ha b hb => sublist_idxOf_lt_iff (hfil ▸ List.filter_sublist) hnd
      ((hg.2 b).mpr hb) ((hg.2 a).mpr ha)
  simp only [bagInternalMatched, Finset.mem_filter, hx, true_and, listBackwardArcs_adj]
  constructor
  · rintro ⟨y, hy, ⟨h, hyx⟩ | ⟨h, hxy⟩⟩
    exacts [⟨x, hx, y, hy, ⟨h, hmem_π x hx, (hlt x hx y hy).mp hyx⟩, Or.inl rfl⟩,
      ⟨y, hy, x, hx, ⟨h, hmem_π y hy, (hlt y hy x hx).mp hxy⟩, Or.inr rfl⟩]
  · rintro ⟨a, ha, b, hb, ⟨h, _, hab⟩, rfl | rfl⟩
    exacts [⟨b, hb, Or.inl ⟨h, (hlt _ ha b hb).mpr hab⟩⟩,
      ⟨a, ha, Or.inr ⟨h, (hlt a ha _ hb).mpr hab⟩⟩]

private theorem dpTable_eq_rfmoOpt_join (ω : V → ℝ) (l r : EdgeNiceTree V)
    (ht : DigraphValid (.join l r)) (ihL : DPTableEq ω l) (ihR : DPTableEq ω r) :
    DPTableEq ω (.join l r) := by
  classical
  intro g hg U hU
  obtain ⟨hbag_eq, hdisj, hbag_edges, hl_val, hr_val⟩ := ht
  rw [EdgeNiceTree.bag] at hg hU
  simp only [dpTable, dpJoin, EdgeNiceTree.subtreeVerts,
    processedGraph_join, EdgeNiceTree.bag]
  set MI := bagInternalMatched (processedGraph l) l.bag g
  have hMI_mat : ∀ {π : List V}, π.Nodup → π.filter (· ∈ l.bag) = g → ∀ {x : V}, x ∈ MI →
      MorseDigraph.IsMatched (listBackwardArcs (processedGraph l) π) x ∧
      MorseDigraph.IsMatched (listBackwardArcs (processedGraph r) π) x := fun hnd hfil _ hx => by
    obtain ⟨a, ha, b, hb, h, hxab⟩ :=
      (mem_bagInternalMatched_iff hg hnd hfil (bagInternalMatched_subset _ _ _ hx)).mp hx
    exact ⟨MorseDigraph.isMatched_iff_exists_adj.mpr ⟨a, b, h, hxab⟩,
      MorseDigraph.isMatched_iff_exists_adj.mpr ⟨a, b, ⟨(hbag_edges a ha b hb).mp h.1, h.2⟩, hxab⟩⟩
  -- A vertex of both subtrees lies in the common bag.
  have hin : ∀ y ∈ r.subtreeVerts, y ∈ l.subtreeVerts → y ∈ l.bag := fun y hyR hyL =>
    by_contra fun hy => Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hyL, hy⟩) hyR
  by_cases hMI_sub : MI ⊆ U
  · simp only [hMI_sub, ↓reduceIte]
    have hU_sub : ∀ {B : Finset V}, B ⊆ U \ MI → MI ∪ B ⊆ l.bag := fun hB =>
      Finset.union_subset (hMI_sub.trans hU) ((hB.trans Finset.sdiff_subset).trans hU)
    rw [Finset.inf_congr rfl fun A hA => by
      rw [ihL hg (hU_sub (Finset.mem_powerset.mp hA)),
        ihR (hbag_eq ▸ hg) (hbag_eq ▸ hU_sub Finset.sdiff_subset)]]
    apply le_antisymm
    · -- Completeness: split an optimal order on the join into its two children.
      refine le_rfmoOpt_iff.mpr fun π_t ⟨⟨hvo_t, hmatch_t⟩, _, hfil_t, _, hmask_t⟩ => ?_
      simp only [listBackwardArcs_sup, MorseDigraph.isMatched_sup] at hmask_t
      set M_l := listBackwardArcs (processedGraph l) π_t
      set M_r := listBackwardArcs (processedGraph r) π_t
      -- A bag vertex matched on both sides is matched by one arc inside the bag.
      have hboth : ∀ x ∈ l.bag, MorseDigraph.IsMatched M_l x → MorseDigraph.IsMatched M_r x →
          x ∈ MI := by
        intro x hx hl hr
        obtain ⟨a, b, hab, hxab⟩ := MorseDigraph.isMatched_iff_exists_adj.mp hl
        obtain ⟨c, d, hcd, hxcd⟩ := MorseDigraph.isMatched_iff_exists_adj.mp hr
        obtain ⟨rfl, rfl⟩ :=
          hmatch_t.eq_of_adj ⟨Or.inl hab.1, hab.2⟩ ⟨Or.inr hcd.1, hcd.2⟩ hxab hxcd
        obtain ⟨haL, hbL, _⟩ := hl_val.adj_mem_subtreeVerts hab.1
        obtain ⟨haR, hbR, _⟩ := hr_val.adj_mem_subtreeVerts hcd.1
        exact (mem_bagInternalMatched_iff hg hvo_t.1 hfil_t hx).mpr
          ⟨a, hin a haR haL, b, hin b hbR hbL, hab, hxab⟩
      let A := (U \ MI).filter (MorseDigraph.IsMatched M_l)
      have hU_l : ∀ x ∈ l.bag, x ∈ MI ∪ A ↔ MorseDigraph.IsMatched M_l x := fun x hx => by
        have := hmask_t x hx; have := fun h : x ∈ MI => (hMI_mat hvo_t.1 hfil_t h).1
        simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]; grind
      have hU_r : ∀ x ∈ r.bag, x ∈ MI ∪ ((U \ MI) \ A) ↔ MorseDigraph.IsMatched M_r x :=
        fun x hx => by
          rw [← hbag_eq] at hx
          have := hmask_t x hx; have := fun h : x ∈ MI => (hMI_mat hvo_t.1 hfil_t h).2
          have := hboth x hx
          simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]; grind
      have hA_sub : A ⊆ U \ MI := Finset.filter_subset _ _
      obtain ⟨hcons_l, hback_l⟩ := isConsistentRFMO_filter hl_val hvo_t Finset.subset_union_left
        le_sup_left hmatch_t hfil_t (hU_sub hA_sub) hU_l
      obtain ⟨hcons_r, hback_r⟩ := isConsistentRFMO_filter hr_val hvo_t Finset.subset_union_right
        le_sup_right hmatch_t (hbag_eq ▸ hfil_t) (hbag_eq ▸ hU_sub Finset.sdiff_subset) hU_r
      refine (Finset.inf_le (Finset.mem_powerset.mpr hA_sub)).trans ?_
      refine (add_le_add (rfmoOpt_le_of_consistent hcons_l)
        (rfmoOpt_le_of_consistent hcons_r)).trans ?_
      rw [← WithTop.coe_add, rfmoCost_join_eq ω hl_val hr_val hbag_eq hdisj hback_l hback_r]
    · -- Soundness: merge optimal orders of the two children along the bag.
      refine Finset.le_inf fun A hA =>
        le_rfmoOpt_add fun π_l ⟨⟨hvo_l, hmatch_l⟩, _, hfil_l, _, hmask_l⟩ => ?_
      rw [add_comm]
      refine le_rfmoOpt_add fun π_r ⟨⟨hvo_r, hmatch_r⟩, _, hfil_r, _, hmask_r⟩ => ?_
      rw [add_comm]
      have hA_sub : A ⊆ U \ MI := Finset.mem_powerset.mp hA
      obtain ⟨hvo_t, hsub_l, hsub_r, hfil_t⟩ :=
        mergeAlongBoundary_props hdisj hg hvo_l hvo_r hfil_l (hbag_eq ▸ hfil_r)
      set π_t := mergeAlongBoundary l.bag g π_l π_r
      have hback_l := listBackwardArcs_sublist_eq hl_val hsub_l hvo_t.1 hvo_l
      have hback_r := listBackwardArcs_sublist_eq hr_val hsub_r hvo_t.1 hvo_r
      rw [hback_l] at hmatch_l hmask_l
      rw [hback_r] at hmatch_r hmask_r
      -- Arcs of the two sides sharing an endpoint `x` are the bag arc matching `x ∈ MI`.
      have hcross : ∀ ⦃a b c d x : V⦄, (listBackwardArcs (processedGraph l) π_t).Adj a b →
          (listBackwardArcs (processedGraph r) π_t).Adj c d → (x = a ∨ x = b) →
          (x = c ∨ x = d) → a = c ∧ b = d := by
        intro a b c d x hab hcd hx₁ hx₂
        obtain ⟨haL, hbL, _⟩ := hl_val.adj_mem_subtreeVerts hab.1
        obtain ⟨hcR, hdR, _⟩ := hr_val.adj_mem_subtreeVerts hcd.1
        have hx : x ∈ l.bag := hin x (by grind) (by grind)
        have hxMI : x ∈ MI := by
          have := (hmask_l x hx).mpr (MorseDigraph.isMatched_iff_exists_adj.mpr ⟨a, b, hab, hx₁⟩)
          have := (hmask_r x (hbag_eq ▸ hx)).mpr
            (MorseDigraph.isMatched_iff_exists_adj.mpr ⟨c, d, hcd, hx₂⟩)
          simp only [Finset.mem_union, Finset.mem_sdiff] at *; grind
        obtain ⟨p, hp, q, hq, hpq, hxpq⟩ :=
          (mem_bagInternalMatched_iff hg hvo_t.1 hfil_t hx).mp hxMI
        obtain ⟨rfl, rfl⟩ := hmatch_l.eq_of_adj hab hpq hx₁ hxpq
        exact (hmatch_r.eq_of_adj hcd ⟨(hbag_edges a hp b hq).mp hpq.1, hpq.2⟩ hx₂
          hxpq).imp Eq.symm Eq.symm
      have hcons_t : IsConsistentRFMO (l.subtreeVerts ∪ r.subtreeVerts)
          (processedGraph l ⊔ processedGraph r) l.bag g U π_t := by
        rw [IsConsistentRFMO, IsSubgraphFMO, listBackwardArcs_sup]
        refine ⟨⟨hvo_t, hmatch_l.sup hmatch_r hcross⟩,
          l.bag_subset_subtreeVerts.trans Finset.subset_union_left, hfil_t, hU, fun x hx => ?_⟩
        rw [MorseDigraph.isMatched_sup, ← hmask_l x hx, ← hmask_r x (hbag_eq ▸ hx)]
        have : x ∈ A → x ∈ U ∧ x ∉ MI := fun h => Finset.mem_sdiff.mp (hA_sub h)
        have : x ∈ MI → x ∈ U := fun h => hMI_sub h
        simp only [Finset.mem_union, Finset.mem_sdiff]; grind
      refine (rfmoOpt_le_of_consistent hcons_t).trans ?_
      rw [← WithTop.coe_add, rfmoCost_join_eq ω hl_val hr_val hbag_eq hdisj hback_l hback_r]
  · simp only [hMI_sub, ↓reduceIte]
    refine (rfmoOpt_eq_top_of_forall_not_consistent fun π_t ⟨⟨hvo_t, _⟩, _, hfil_t, _, hmask_t⟩ =>
      hMI_sub fun x hxMI => (hmask_t x (bagInternalMatched_subset _ _ _ hxMI)).mpr ?_).symm
    rw [listBackwardArcs_sup, MorseDigraph.isMatched_sup]
    exact Or.inl (hMI_mat hvo_t.1 hfil_t hxMI).1

/-- **Main DP Invariant**: for every valid `SimpleGraph.EdgeNiceTree` `t`, every bag ordering `g`
of `t.bag`, and every subset `U ⊆ t.bag`, the dynamic programming table value `dpTable ω t g U`
equals the exact Restricted Feedback Morse Order optimum
`rfmoOpt t.subtreeVerts (processedGraph t) ω t.bag g U`. -/
theorem dpTable_eq_rfmoOpt (ω : V → ℝ) {t : EdgeNiceTree V} (ht : DigraphValid t)
    {g : List V} (hg : IsVertexOrder t.bag g) {U : Finset V} (hU : U ⊆ t.bag) :
    dpTable ω t g U = rfmoOpt t.subtreeVerts (processedGraph t) ω t.bag g U := by
  induction t generalizing g U with
  | leaf => exact dpTable_eq_rfmoOpt_leaf ω hg hU
  | introduceVertex v c ih => exact dpTable_eq_rfmoOpt_introduceVertex ω v c ht (ih ht.2) hg hU
  | introduceEdge u v c ih =>
    exact dpTable_eq_rfmoOpt_introduceEdge ω u v c ht (ih ht.2.2.2.2) hg hU
  | forget v c ih => exact dpTable_eq_rfmoOpt_forget ω v c ht (ih ht.2) hg hU
  | join l r ihL ihR =>
    exact dpTable_eq_rfmoOpt_join ω l r ht (ihL ht.2.2.2.1) (ihR ht.2.2.2.2) hg hU

end DynamicProgram

/-! ### Global Correctness -/

section GlobalCorrectness

/-- Dynamic-programming evaluator for **FMM** / **FMO** on `(D, ω)` given a
`NiceTreeDecomposition` of `D.toSimpleGraphInclusive`. -/
noncomputable def solveFMM {V : Type*} [DecidableEq V] (D : _root_.Digraph V) (ω : V → ℝ)
    (N : D.toSimpleGraphInclusive.NiceTreeDecomposition) : WithTop ℝ :=
  dpTable ω (refineNiceTree D N.tree) [] ∅

/-- **Global Correctness**: on any finite loopless digraph `D` and nice tree decomposition `N` of
`D.toSimpleGraphInclusive`, `solveFMM D ω N` equals both `fmoOpt D ω` and `fmmOpt D ω`. -/
theorem solveFMM_eq_fmoOpt_and_fmmOpt {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hD : MorseDigraph.IsLoopless D) (ω : V → ℝ)
    (N : D.toSimpleGraphInclusive.NiceTreeDecomposition) :
    solveFMM D ω N = fmoOpt D ω ∧ solveFMM D ω N = fmmOpt D ω := by
  obtain ⟨hbag, hsub, hproc, hval, _, _⟩ := refineNiceTree_decomposition hD N
  have hroot := dpTable_eq_rfmoOpt ω hval (g := [])
    (hbag.symm ▸ ⟨List.nodup_nil, by simp⟩) (Finset.empty_subset _)
  change solveFMM D ω N = _ at hroot
  rw [hbag, hsub, hproc, rfmoOpt_empty_eq_fmoOpt] at hroot
  exact ⟨hroot, hroot.trans (fmmOpt_eq_fmoOpt hD ω).symm⟩

/-- For any finite loopless digraph `D = (V, E)` whose underlying undirected graph
`D.toSimpleGraphInclusive` has treewidth `≤ k` and any real vertex weights `ω : V → ℝ`, there
exists a nice tree decomposition `N` of width `≤ k` on which `solveFMM D ω N` equals both
`fmmOpt D ω` and `fmoOpt D ω`, with refined-tree size `(refineNiceTree D N.tree).size ≤
(2 * k + 3) * (3 * k + 5) * (|V| + 1)`. -/
theorem exists_niceTreeDecomposition_solveFMM {V : Type*} [Fintype V] [DecidableEq V]
    {D : _root_.Digraph V} (hD : MorseDigraph.IsLoopless D) {k : ℕ}
    (htw : digraphTreewidth D ≤ k) (ω : V → ℝ) :
    ∃ N : D.toSimpleGraphInclusive.NiceTreeDecomposition,
      N.width ≤ k ∧
      solveFMM D ω N = fmmOpt D ω ∧
      solveFMM D ω N = fmoOpt D ω ∧
      (refineNiceTree D N.tree).size ≤ (2 * k + 3) * (3 * k + 5) * (Fintype.card V + 1) := by
  obtain ⟨_, TD, hTD_eq⟩ := SimpleGraph.exists_width_eq_treewidth (G := D.toSimpleGraphInclusive)
  have hTD_le : TD.width ≤ k := hTD_eq ▸ htw
  obtain ⟨N, hNw, hNsz⟩ := TD.exists_niceTreeDecomposition
  obtain ⟨_, _, _, _, _, hsz_ref⟩ := refineNiceTree_decomposition hD N
  obtain ⟨heq_fmo, heq_fmm⟩ := solveFMM_eq_fmoOpt_and_fmmOpt hD ω N
  refine ⟨N, hNw.trans hTD_le, heq_fmm, heq_fmo, hsz_ref.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul (by omega) (hNsz.trans (Nat.mul_le_mul_right _ (by omega)))

end GlobalCorrectness

end Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse
