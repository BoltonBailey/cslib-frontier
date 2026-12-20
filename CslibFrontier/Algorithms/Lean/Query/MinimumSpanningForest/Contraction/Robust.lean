/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Contraction.Threshold
public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Basic

/-!
# Dynamic Soft-Heap Robust Contraction and Edge Deduplication

Steps toward Theorem 5.8 of [PettieRamachandran2002] (#8624). Defines `DynamicDJPTree` and proves
this module's dynamic Soft-Heap adaptation of static Lemma 2.1 (§2.2, p. 18; preceding Soft Heaps
in §2.4, p. 19), Definition 3.1 (DJP-contractible subgraphs, §3.1, p. 20), and Lemma 3.2
(§3.1, p. 20), generalizing Lemma 3.2's distinct-weight subset inclusion to multigraphs with
duplicate `ℕ` weights via `WeaklySupported` / `IsMinSpanningForest`. Also proves the combinatorial
stopping-rule step `maxsize_le_card_biUnion_of_stop` toward Lemma 3.3(c) (§3.2, pp. 21–22) and
parallel-edge / self-loop deduplication (`dedupSimpleEdges`) preserving `IsMinSpanningForest`.

## Main definitions

* `Cslib.Query.MinimumSpanningForest.djpVerts`,
  `Cslib.Query.MinimumSpanningForest.DynamicDJPTree`: dynamic Soft-Heap DJP component state and
  monotonic key-corruption invariants.
* `Cslib.Query.MinimumSpanningForest.dedupSimpleEdges`: parallel-edge and self-loop removal via
  `allPairs n`.

## Main results

* `Cslib.Query.MinimumSpanningForest.DynamicDJPTree.rel_treeEdges_filter_of_border`: dynamic
  Soft-Heap border-edge path property adapting [PettieRamachandran2002], Lemma 2.1.
* `Cslib.Query.MinimumSpanningForest.edgePartition_rel_of_contracted_bridge`: lifts
  `edgePartition` relatedness across a contracted edge list along `EndOf`-endpoint bridges.
* `Cslib.Query.MinimumSpanningForest.weaklySupported_of_dynamicDJPTree`,
  `Cslib.Query.MinimumSpanningForest.isMinSpanningForest_of_dynamicDJPTree`: dynamic Soft-Heap
  contraction lifting adapting [PettieRamachandran2002], Definition 3.1 and Lemma 3.2.
* `Cslib.Query.MinimumSpanningForest.maxsize_le_card_biUnion_of_stop`: combinatorial stopping-rule
  step toward Lemma 3.3(c) of [PettieRamachandran2002] (without formalizing the full `Partition`
  procedure, and allowing isolated singletons for disconnected inputs).
* `Cslib.Query.MinimumSpanningForest.dedupSimpleEdges_isSimple`,
  `Cslib.Query.MinimumSpanningForest.isMinSpanningForest_of_dedupSimpleEdges`: simple-graph
  deduplication preserves MSF optimality.
-/

public section

namespace Cslib.Query.MinimumSpanningForest

open Cslib.DataStructure DisjointSet
open Cslib.Algorithms.Lean.Kruskal

/-! ## Dynamic Soft-Heap DJP Invariant -/

/-- Prefix vertex set of the first `k` steps of a dynamic DJP tree starting at `root`. -/
@[expose] def djpVerts {n numSteps : ℕ} (root : Fin n) (vOut : Fin numSteps → Fin n) :
    ℕ → Finset (Fin n)
  | 0 => {root}
  | k + 1 =>
    if hk : k < numSteps then insert (vOut ⟨k, hk⟩) (djpVerts root vOut k)
    else djpVerts root vOut k

theorem mem_djpVerts_mono {n numSteps : ℕ} (root : Fin n) (vOut : Fin numSteps → Fin n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x : Fin n} (hx : x ∈ djpVerts root vOut k₁) :
    x ∈ djpVerts root vOut k₂ := by
  induction hk with
  | refl => exact hx
  | step _ ih =>
    dsimp only [djpVerts]
    split_ifs
    · exact Finset.mem_insert_of_mem ih
    · exact ih

theorem vOut_mem_djpVerts_succ {n numSteps : ℕ} (root : Fin n)
    (vOut : Fin numSteps → Fin n) (s : Fin numSteps) :
    vOut s ∈ djpVerts root vOut (s.val + 1) := by
  simp only [djpVerts, s.isLt, ↓reduceDIte, Finset.mem_insert_self]

/-- Dynamic Soft-Heap DJP tree recording popped edges `edge s`, Soft-Heap pop keys `wPop s`,
and monotonic DJP step invariants ([PettieRamachandran2002], Section 2.4 and Lemma 2.1). -/
structure DynamicDJPTree (n : ℕ) where
  /-- Number of DJP growth steps executed. -/
  numSteps : ℕ
  /-- Starting root vertex of the dynamic DJP component. -/
  root : Fin n
  /-- Real edge inserted at step `s`. -/
  edge : Fin numSteps → WeightedEdge n ℕ
  /-- Corrupted Soft-Heap pop key recorded at step `s`. -/
  wPop : Fin numSteps → ℕ
  /-- Endpoint already inside the tree prior to step `s`. -/
  vIn : Fin numSteps → Fin n
  /-- Newly added endpoint outside the tree prior to step `s`. -/
  vOut : Fin numSteps → Fin n
  edge_weight_le_wPop : ∀ s : Fin numSteps, (edge s).weight ≤ wPop s
  ends_match : ∀ s : Fin numSteps,
    ((edge s).u = vIn s ∧ (edge s).v = vOut s) ∨ ((edge s).v = vIn s ∧ (edge s).u = vOut s)
  vIn_mem : ∀ s : Fin numSteps, vIn s ∈ djpVerts root vOut s.val
  vOut_not_mem : ∀ s : Fin numSteps, vOut s ∉ djpVerts root vOut s.val
  djp_future : ∀ s s' : Fin numSteps, s.val < s'.val →
    ((edge s').u ∈ djpVerts root vOut s.val ↔ (edge s').v ∉ djpVerts root vOut s.val) →
    wPop s ≤ wPop s'

/-- Vertex set at step `k` of a `DynamicDJPTree`. -/
abbrev DynamicDJPTree.treeVerts {n : ℕ} (D : DynamicDJPTree n) (k : ℕ) :
    Finset (Fin n) :=
  djpVerts D.root D.vOut k

/-- List of edges added during a `DynamicDJPTree`. -/
@[expose] def DynamicDJPTree.treeEdges {n : ℕ} (D : DynamicDJPTree n) :
    List (WeightedEdge n ℕ) :=
  (List.finRange D.numSteps).map D.edge

/-- Multigraph endpoint lookup for `DynamicDJPTree`. -/
@[expose] def DynamicDJPTree.ends {n : ℕ} (D : DynamicDJPTree n) (s : Fin D.numSteps) :
    Sym2 (Fin n) :=
  s((D.edge s).u, (D.edge s).v)

theorem DynamicDJPTree.mem_treeVerts_of_edge {n : ℕ} (D : DynamicDJPTree n)
    (s : Fin D.numSteps) :
    (D.edge s).u ∈ D.treeVerts (s.val + 1) ∧ (D.edge s).v ∈ D.treeVerts (s.val + 1) :=
  let hi := mem_djpVerts_mono D.root D.vOut (Nat.le_succ s.val) (D.vIn_mem s)
  let ho := vOut_mem_djpVerts_succ D.root D.vOut s
  (D.ends_match s).elim (fun ⟨hu, hv⟩ => ⟨hu ▸ hi, hv ▸ ho⟩) fun ⟨hv, hu⟩ => ⟨hu ▸ ho, hv ▸ hi⟩

private theorem DynamicDJPTree.ends_eq_vIn_vOut {n : ℕ} (D : DynamicDJPTree n)
    (s : Fin D.numSteps) : D.ends s = s(D.vIn s, D.vOut s) :=
  (D.ends_match s).elim (fun ⟨hu, hv⟩ => by simp [DynamicDJPTree.ends, hu, hv])
    fun ⟨hv, hu⟩ => by simp [DynamicDJPTree.ends, hu, hv, Sym2.eq_swap]

theorem DynamicDJPTree.joins_treeVerts {n : ℕ} (D : DynamicDJPTree n) {x : Fin n}
    (hx : x ∈ D.treeVerts D.numSteps) :
    Cslib.Multigraph.Joins D.ends Set.univ D.root x := by
  suffices ∀ k ≤ D.numSteps, ∀ y ∈ D.treeVerts k,
      Cslib.Multigraph.Joins D.ends Set.univ D.root y from this D.numSteps le_rfl x hx
  intro k
  induction k with
  | zero => exact fun _ _ hy => (Finset.mem_singleton.mp hy).symm ▸ .refl D.root
  | succ k ih =>
    intro hk y hy
    have hkn : k < D.numSteps := Nat.lt_of_succ_le hk
    simp only [DynamicDJPTree.treeVerts, djpVerts, hkn, ↓reduceDIte, Finset.mem_insert] at hy
    exact hy.elim (fun h => h ▸ (ih hkn.le _ (D.vIn_mem ⟨k, hkn⟩)).trans
      (.of_mem (Set.mem_univ ⟨k, hkn⟩) (D.ends_eq_vIn_vOut ⟨k, hkn⟩))) (ih hkn.le y)

/-- Dynamic Soft-Heap border-edge path property toward Theorem 5.8 of [PettieRamachandran2002]
(#8624), adapting static Lemma 2.1 (§2.2, p. 18) to Soft-Heap `wPop` bounds (§2.4, p. 19): any
two tree vertices `x, y ∈ D.treeVerts D.numSteps` with uncorrupted external border edges `e₁, e₂`
are connected in `D.treeEdges` using only edges of actual weight at most
`max e₁.weight e₂.weight`. -/
theorem DynamicDJPTree.rel_treeEdges_filter_of_border {n : ℕ} (D : DynamicDJPTree n) {x y : Fin n}
    (hx : x ∈ D.treeVerts D.numSteps) (hy : y ∈ D.treeVerts D.numSteps)
    (e₁ e₂ : WeightedEdge n ℕ)
    (he₁_cut : (e₁.u = x ∧ e₁.v ∉ D.treeVerts D.numSteps) ∨
      (e₁.v = x ∧ e₁.u ∉ D.treeVerts D.numSteps))
    (he₂_cut : (e₂.u = y ∧ e₂.v ∉ D.treeVerts D.numSteps) ∨
      (e₂.v = y ∧ e₂.u ∉ D.treeVerts D.numSteps))
    (huncorr₁ : ∀ s : Fin D.numSteps,
      (e₁.u ∈ D.treeVerts s.val ↔ e₁.v ∉ D.treeVerts s.val) → D.wPop s ≤ e₁.weight)
    (huncorr₂ : ∀ s : Fin D.numSteps,
      (e₂.u ∈ D.treeVerts s.val ↔ e₂.v ∉ D.treeVerts s.val) → D.wPop s ≤ e₂.weight) :
    (edgePartition (D.treeEdges.filter fun e =>
      decide (e.weight ≤ max e₁.weight e₂.weight))).rel x y = true := by
  classical
  obtain ⟨P, hP_mem, hP_min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun P : Finset (Fin D.numSteps) =>
      Cslib.Multigraph.Joins D.ends (P : Set (Fin D.numSteps)) x y) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (D.joins_treeVerts hx).symm.trans (D.joins_treeVerts hy)⟩⟩
  have hP_conn : Cslib.Multigraph.Joins D.ends (P : Set (Fin D.numSteps)) x y :=
    (Finset.mem_filter.mp hP_mem).2
  rcases P.eq_empty_or_nonempty with rfl | hP_ne
  · exact (Cslib.Multigraph.joins_empty_iff.mp (Finset.coe_empty ▸ hP_conn)) ▸
      (edgePartition _).refl _
  let key : Fin D.numSteps → ℕ ×ₗ ℕ := fun s => toLex (D.wPop s, s.val)
  obtain ⟨sStar, hsStar_mem, hsStar_max⟩ := Finset.exists_max_image P key hP_ne
  let A := D.treeVerts sStar.val
  have hno_cross : ∀ s' ∈ P.erase sStar, (D.edge s').u ∈ A ↔ (D.edge s').v ∈ A := fun s' hs' =>
    by_contra fun hnot => by
      have hcross : (D.edge s').u ∈ A ↔ (D.edge s').v ∉ A := by tauto
      have hgt : sStar.val < s'.val := Nat.lt_of_not_ge fun hle => by
        have hle' : s'.val + 1 ≤ sStar.val :=
          Nat.lt_of_le_of_ne hle (mt Fin.ext (Finset.ne_of_mem_erase hs'))
        exact hcross.mp (mem_djpVerts_mono D.root D.vOut hle' (D.mem_treeVerts_of_edge s').1)
          (mem_djpVerts_mono D.root D.vOut hle' (D.mem_treeVerts_of_edge s').2)
      exact not_lt_of_ge (hsStar_max s' (Finset.mem_of_mem_erase hs')) <| Prod.Lex.lt_iff.mpr <|
        (D.djp_future sStar s' hgt hcross).lt_or_eq.imp id (⟨·, hgt⟩)
  have hcut_inv : ∀ {u v : Fin n},
      Cslib.Multigraph.Joins D.ends ((P.erase sStar : Finset _) : Set _) u v →
      (u ∈ A ↔ v ∈ A) := fun h => by
    induction h with
    | refl => rfl
    | @tail b c _ hstep ih =>
      obtain ⟨s', hs', hbc⟩ := hstep
      rcases Sym2.eq_iff.mp hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [ih.trans (hno_cross s' hs'), ih.trans (hno_cross s' hs').symm]
  have hxy_opp : (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := by
    have hP_ins : Cslib.Multigraph.Joins D.ends
        (insert sStar ((P.erase sStar : Finset _) : Set _)) x y := by
      rwa [← Finset.coe_insert, Finset.insert_erase hsStar_mem]
    rcases Cslib.Multigraph.joins_insert_iff.mp hP_ins with hc | ⟨a, b, hab, hxa, hby⟩
    · exact absurd ((Finset.card_erase_lt_of_mem hsStar_mem).trans_le
        (hP_min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))) (Nat.lt_irrefl _)
    · rcases Sym2.eq_iff.mp (hab.symm.trans (D.ends_eq_vIn_vOut sStar)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨(hcut_inv hxa).mpr (D.vIn_mem sStar),
          fun hy => D.vOut_not_mem sStar ((hcut_inv hby).mpr hy)⟩
      · exact .inr ⟨(hcut_inv hby).mp (D.vIn_mem sStar),
          fun hx => D.vOut_not_mem sStar ((hcut_inv hxa).mp hx)⟩
  have hw_bound : D.wPop sStar ≤ max e₁.weight e₂.weight := by
    have hsubA : A ⊆ D.treeVerts D.numSteps :=
      fun _ => mem_djpVerts_mono D.root D.vOut sStar.isLt.le
    have mk_cross : ∀ {z : Fin n} {e : WeightedEdge n ℕ}, z ∈ A →
        ((e.u = z ∧ e.v ∉ D.treeVerts D.numSteps) ∨ (e.v = z ∧ e.u ∉ D.treeVerts D.numSteps)) →
        (e.u ∈ A ↔ e.v ∉ A) := fun hzA hcut => hcut.elim
      (fun ⟨h1, h2⟩ => h1 ▸ ⟨fun _ hv => h2 (hsubA hv), fun _ => hzA⟩)
      (fun ⟨h1, h2⟩ => h1 ▸ ⟨fun hu => absurd (hsubA hu) h2, fun hnv => absurd hzA hnv⟩)
    exact hxy_opp.elim
      (fun ⟨hxA, _⟩ => (huncorr₁ sStar (mk_cross hxA he₁_cut)).trans (le_max_left _ _))
      fun ⟨hyA, _⟩ => (huncorr₂ sStar (mk_cross hyA he₂_cut)).trans (le_max_right _ _)
  let F := D.treeEdges.filter fun e => decide (e.weight ≤ max e₁.weight e₂.weight)
  suffices ∀ a b, Cslib.Multigraph.Joins D.ends (P : Set (Fin D.numSteps)) a b →
      (edgePartition F).rel a b = true from this x y hP_conn
  intro a b hab
  induction hab with
  | refl => exact (edgePartition F).refl _
  | @tail c d _ hstep ih =>
    obtain ⟨s, hsP, hends⟩ := hstep
    have hrel_s : (edgePartition F).rel (D.edge s).u (D.edge s).v = true :=
      rel_edgePartitionFrom_of_mem (Partition.discrete n) <| List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩, decide_eq_true <|
          (D.edge_weight_le_wPop s).trans <|
            ((Prod.Lex.le_iff.mp (hsStar_max s hsP)).elim le_of_lt fun h => h.1.le).trans hw_bound⟩
    rcases Sym2.eq_iff.mp (hends : s((D.edge s).u, (D.edge s).v) = s(c, d)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(edgePartition F).trans ih hrel_s,
      (edgePartition F).trans ih ((edgePartition F).symm hrel_s)]

/-! ## Dynamic Soft-Heap Contraction Lifting and Stopping Rule -/

/-- Weight-threshold filtering commutes with contraction (`contractEdge` keeps weights). -/
theorem filter_contractEdgeList {n n' : ℕ} (c : Fin n → Fin n')
    (w : ℕ) (xs : List (WeightedEdge n ℕ)) :
    (contractEdgeList c xs).filter (fun e => decide (e.weight ≤ w)) =
      contractEdgeList c (xs.filter fun e => decide (e.weight ≤ w)) := by
  rw [contractEdgeList, contractEdgeList, List.filter_map]
  congr 1

/-- Lifts `edgePartition` relatedness across a contracted edge list `contractEdgeList c H'` back
to `edgePartition U` whenever every edge in `H'` belongs to `U` with endpoints satisfying
`EndOf` and `hbridge` bridges `EndOf` vertices in the same `c`-fiber inside `edgePartition U`. -/
theorem edgePartition_rel_of_contracted_bridge {n n' : ℕ}
    (c : Fin n → Fin n') (H' U : List (WeightedEdge n ℕ))
    (EndOf : Fin n → Prop)
    (hH' : ∀ h ∈ H', EndOf h.u ∧ EndOf h.v ∧ h ∈ U)
    (hbridge : ∀ x y : Fin n, c x = c y → EndOf x → EndOf y →
      (edgePartition U).rel x y = true)
    {u v : Fin n} (hu : EndOf u) (hv : EndOf v)
    (hc : (edgePartition (contractEdgeList c H')).rel (c u) (c v) = true) :
    (edgePartition U).rel u v = true :=
  partition_rel_of_contracted_bridge c H' (edgePartition U) EndOf
    (fun h hh => let ⟨hu, hv, hU⟩ := hH' h hh
      ⟨hu, hv, rel_edgePartitionFrom_of_mem (Partition.discrete n) hU⟩)
    hbridge hu hv hc

/-- Dynamic Soft-Heap contraction lifting toward Theorem 5.8 of [PettieRamachandran2002] (#8624),
adapting Definition 3.1 and Lemma 3.2 (§3.1, p. 20; which applies static Lemma 2.1 to a
raised-weight graph) onto `DynamicDJPTree` and generalizing Lemma 3.2's distinct-weight subset
inclusion to multigraphs with duplicate `ℕ` weights via `WeaklySupported`: given internal edges
`C` containing `D.treeEdges`, corrupted border `M_C`, external edges `H_edges` (uncorrupted across
`D.treeVerts`), MSF `F_C` of `C`, and contraction-MSF lift `H_lift` of `H_edges`, every edge of
`es` is weakly supported by `F_C ++ H_lift ++ M_C`. -/
theorem weaklySupported_of_dynamicDJPTree {n n' : ℕ}
    (es C M_C H_edges F_C H_lift : List (WeightedEdge n ℕ))
    (D : DynamicDJPTree n) (c : Fin n → Fin n')
    (hpart : (C ++ M_C ++ H_edges).Perm es)
    (hD_sub : D.treeEdges.Subperm C)
    (hH_no_int : ∀ e ∈ H_edges,
      ¬ (e.u ∈ D.treeVerts D.numSteps ∧ e.v ∈ D.treeVerts D.numSteps))
    (huncorr : ∀ e ∈ H_edges, ∀ s : Fin D.numSteps,
      (e.u ∈ D.treeVerts s.val ↔ e.v ∉ D.treeVerts s.val) → D.wPop s ≤ e.weight)
    (hc : ∀ x y : Fin n,
      c x = c y ↔ x = y ∨ (x ∈ D.treeVerts D.numSteps ∧ y ∈ D.treeVerts D.numSteps))
    (hFC : IsMinSpanningForest C F_C)
    (hHL_sub : H_lift.Subperm H_edges)
    (hHL_msf : IsMinSpanningForest (contractEdgeList c H_edges) (contractEdgeList c H_lift)) :
    ∀ e ∈ es, WeaklySupported (F_C ++ H_lift ++ M_C) e := by
  intro e he
  have hmem : e ∈ C ∨ e ∈ M_C ∨ e ∈ H_edges := by
    simpa [List.mem_append, or_assoc] using hpart.symm.subset he
  have hFC_thresh := ((isMinSpanningForest_iff_threshold_partition C F_C).mp hFC).2
  have hHL_thresh := ((isMinSpanningForest_iff_threshold_partition
    (contractEdgeList c H_edges) (contractEdgeList c H_lift)).mp hHL_msf).2
  have hFC_sub (t : ℕ) : (F_C.filter fun f => decide (f.weight ≤ t)).Subperm
      ((F_C ++ H_lift ++ M_C).filter fun f => decide (f.weight ≤ t)) :=
    ((List.sublist_append_left F_C H_lift).trans (List.sublist_append_left _ M_C)).subperm.filter _
  rcases hmem with heC | heM | heH
  · exact edgePartition_mono_subperm (hFC_sub e.weight) <| hFC_thresh e.weight ▸
      rel_edgePartitionFrom_of_mem (Partition.discrete n)
        (List.mem_filter.mpr ⟨heC, decide_eq_true le_rfl⟩)
  · exact rel_edgePartitionFrom_of_mem (Partition.discrete n)
      (List.mem_filter.mpr ⟨List.mem_append_right _ heM, decide_eq_true le_rfl⟩)
  · let w := e.weight
    let U := (F_C ++ H_lift ++ M_C).filter fun f => decide (f.weight ≤ w)
    let H' := H_lift.filter fun f => decide (f.weight ≤ w)
    let EndOf (x : Fin n) : Prop := ∃ h ∈ H_edges, h.weight ≤ w ∧ (h.u = x ∨ h.v = x)
    have hc_H : (edgePartition (contractEdgeList c H')).rel (c e.u) (c e.v) = true := by
      rw [← filter_contractEdgeList, hHL_thresh w, filter_contractEdgeList]
      exact rel_edgePartitionFrom_of_mem (Partition.discrete n')
        (List.mem_map_of_mem (f := contractEdge c)
          (List.mem_filter.mpr ⟨heH, decide_eq_true le_rfl⟩))
    have mk_cut : ∀ {z : Fin n} {f : WeightedEdge n ℕ}, z ∈ D.treeVerts D.numSteps →
        f ∈ H_edges → (f.u = z ∨ f.v = z) →
        (f.u = z ∧ f.v ∉ D.treeVerts D.numSteps) ∨ (f.v = z ∧ f.u ∉ D.treeVerts D.numSteps) :=
      fun {z f} hzV hf hzf => hzf.imp (fun h => ⟨h, fun hv => hH_no_int f hf ⟨h ▸ hzV, hv⟩⟩)
        (fun h => ⟨h, fun hu => hH_no_int f hf ⟨hu, h ▸ hzV⟩⟩)
    refine edgePartition_rel_of_contracted_bridge c H' U EndOf (fun h hhH => ?_)
      (fun x y hcxy hxE hyE => ?_) ⟨e, heH, le_rfl, .inl rfl⟩ ⟨e, heH, le_rfl, .inr rfl⟩ hc_H
    · obtain ⟨hh_in, hh_dec⟩ := List.mem_filter.mp hhH
      exact ⟨⟨h, hHL_sub.subset hh_in, of_decide_eq_true hh_dec, .inl rfl⟩,
        ⟨h, hHL_sub.subset hh_in, of_decide_eq_true hh_dec, .inr rfl⟩,
        List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ hh_in), hh_dec⟩⟩
    · rcases (hc x y).mp hcxy with rfl | ⟨hxV, hyV⟩
      · exact (edgePartition U).refl _
      · obtain ⟨h₁, hh₁, hw₁, hx₁⟩ := hxE
        obtain ⟨h₂, hh₂, hw₂, hy₂⟩ := hyE
        exact edgePartition_mono_subperm (hFC_sub w) <| hFC_thresh w ▸
          edgePartition_filter_mono_subperm hD_sub (max_le hw₁ hw₂)
            (D.rel_treeEdges_filter_of_border hxV hyV h₁ h₂ (mk_cut hxV hh₁ hx₁)
              (mk_cut hyV hh₂ hy₂) (huncorr h₁ hh₁) (huncorr h₂ hh₂))

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624): any MSF `F` of the dynamic-DJP
contracted support list `F_C ++ H_lift ++ M_C` is an MSF of `es` (generalizing Lemma 3.2,
§3.1, p. 20 to multigraphs with duplicate `ℕ` weights via `WeaklySupported`). -/
theorem isMinSpanningForest_of_dynamicDJPTree {n n' : ℕ}
    (es C M_C H_edges F_C H_lift F : List (WeightedEdge n ℕ))
    (D : DynamicDJPTree n) (c : Fin n → Fin n')
    (hpart : (C ++ M_C ++ H_edges).Perm es)
    (hD_sub : D.treeEdges.Subperm C)
    (hH_no_int : ∀ e ∈ H_edges,
      ¬ (e.u ∈ D.treeVerts D.numSteps ∧ e.v ∈ D.treeVerts D.numSteps))
    (huncorr : ∀ e ∈ H_edges, ∀ s : Fin D.numSteps,
      (e.u ∈ D.treeVerts s.val ↔ e.v ∉ D.treeVerts s.val) → D.wPop s ≤ e.weight)
    (hc : ∀ x y : Fin n,
      c x = c y ↔ x = y ∨ (x ∈ D.treeVerts D.numSteps ∧ y ∈ D.treeVerts D.numSteps))
    (hFC : IsMinSpanningForest C F_C)
    (hHL_sub : H_lift.Subperm H_edges)
    (hHL_msf : IsMinSpanningForest (contractEdgeList c H_edges) (contractEdgeList c H_lift))
    (hF : IsMinSpanningForest (F_C ++ H_lift ++ M_C) F) :
    IsMinSpanningForest es F := by
  have hsub_base : (F_C ++ H_lift ++ M_C).Subperm es := by
    have hp : (F_C ++ H_lift ++ M_C).Subperm (C ++ H_edges ++ M_C) :=
      (hFC.1.1.append hHL_sub).append (List.Subperm.refl _)
    have hp2 : (C ++ H_edges ++ M_C).Perm (C ++ M_C ++ H_edges) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left C List.perm_append_comm
    exact hp.trans (hp2.trans hpart).subperm
  exact isMinSpanningForest_of_weakSupport es (F_C ++ H_lift ++ M_C) F hsub_base
    (weaklySupported_of_dynamicDJPTree es C M_C H_edges F_C H_lift D c hpart hD_sub
      hH_no_int huncorr hc hFC hHL_sub hHL_msf) hF

/-- Combinatorial stopping-rule step toward Lemma 3.3(c) of [PettieRamachandran2002] (#8624;
§3.2, pp. 21–22, without formalizing the full `Partition` procedure): every connected conglomerate
`I` of stopped vertex sets either reaches size at least `maxsize` or forms an isolated singleton
(generalizing connected inputs to disconnected graphs). -/
theorem maxsize_le_card_biUnion_of_stop {n k maxsize : ℕ}
    (V_comp : Fin k → Finset (Fin n))
    (hstop : ∀ i : Fin k,
      maxsize ≤ (V_comp i).card ∨
      (∃ j : Fin k, j.val < i.val ∧ (V_comp i ∩ V_comp j).Nonempty) ∨
      ¬ ∃ i' : Fin k, i' ≠ i ∧ (V_comp i ∩ V_comp i').Nonempty)
    (I : Finset (Fin k)) (hI_ne : I.Nonempty)
    (hclosed : ∀ i ∈ I, ∀ j : Fin k, (V_comp i ∩ V_comp j).Nonempty → j ∈ I)
    (hI_conn : ∀ J : Finset (Fin k), J.Nonempty → J ⊂ I →
      ∃ a ∈ J, ∃ b ∈ I \ J, (V_comp a ∩ V_comp b).Nonempty) :
    maxsize ≤ (I.biUnion V_comp).card ∨
      (I.card = 1 ∧ ∃ i₀ ∈ I, ¬ ∃ j : Fin k, j ≠ i₀ ∧ (V_comp i₀ ∩ V_comp j).Nonempty) := by
  by_cases hbig : ∃ i ∈ I, maxsize ≤ (V_comp i).card
  · exact let ⟨i, hi, hc⟩ := hbig
      .inl (hc.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem V_comp hi)))
  · obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_min_image I Fin.val hI_ne
    have hiso : ¬ ∃ i' : Fin k, i' ≠ i₀ ∧ (V_comp i₀ ∩ V_comp i').Nonempty := by
      rcases hstop i₀ with h | ⟨j, hjlt, hinter⟩ | h
      · exact absurd h fun h => hbig ⟨i₀, hi₀, h⟩
      · have := hi₀_min j (hclosed i₀ hi₀ j hinter)
        omega
      · exact h
    refine .inr ⟨by_contra fun hne => ?_, i₀, hi₀, hiso⟩
    obtain ⟨a, ha, b, hb, hinter⟩ := hI_conn {i₀} (Finset.singleton_nonempty i₀)
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi₀,
        fun heq => hne (heq ▸ Finset.card_singleton i₀)⟩)
    exact hiso ⟨b, Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hb).2,
      Finset.mem_singleton.mp ha ▸ hinter⟩

/-! ## Edge Deduplication to Simple Graphs -/

private def canonicalPair {n : ℕ} (e : WeightedEdge n ℕ) : Fin n × Fin n :=
  if e.u.val < e.v.val then (e.u, e.v) else (e.v, e.u)

private def minByPairAux {n : ℕ} (p : Fin n × Fin n) :
    List (WeightedEdge n ℕ) → Option (WeightedEdge n ℕ)
  | [] => none
  | e :: rest =>
    let tail := minByPairAux p rest
    if canonicalPair e = p then
      match tail with
      | none => some e
      | some best => some (if e.weight ≤ best.weight then e else best)
    else tail

private theorem minByPairAux_eq_foldr {n : ℕ} (p : Fin n × Fin n)
    (es : List (WeightedEdge n ℕ)) :
    minByPairAux p es = es.foldr (fun e tail =>
      if (if e.u.val < e.v.val then (e.u, e.v) else (e.v, e.u)) = p then
        match tail with
        | none => some e
        | some best => some (if e.weight ≤ best.weight then e else best)
      else tail) none := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [minByPairAux, canonicalPair, List.foldr_cons, ih]

/-- Remove self-loops and keep a minimum-weight edge per unordered vertex pair via
`allPairs n`. -/
@[expose] def dedupSimpleEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    List (WeightedEdge n ℕ) :=
  (allPairs n).filterMap fun p => es.foldr (fun e tail =>
    if (if e.u.val < e.v.val then (e.u, e.v) else (e.v, e.u)) = p then
      match tail with
      | none => some e
      | some best => some (if e.weight ≤ best.weight then e else best)
    else tail) none

private theorem dedupSimpleEdges_eq_filterMap {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    dedupSimpleEdges es = (allPairs n).filterMap fun p => minByPairAux p es := by
  dsimp only [dedupSimpleEdges]
  exact congrArg (fun f => (allPairs n).filterMap f)
    (funext fun p => (minByPairAux_eq_foldr p es).symm)

private theorem minByPairAux_spec {n : ℕ} (p : Fin n × Fin n) (es : List (WeightedEdge n ℕ)) :
    (∀ e, minByPairAux p es = some e →
      e ∈ es ∧ canonicalPair e = p ∧ ∀ f ∈ es, canonicalPair f = p → e.weight ≤ f.weight) ∧
    (∀ f ∈ es, canonicalPair f = p → ∃ e, minByPairAux p es = some e) := by
  induction es with
  | nil => exact ⟨fun _ h => by simp [minByPairAux] at h, fun _ hf => by cases hf⟩
  | cons x rest ih =>
    dsimp only [minByPairAux]
    split_ifs with hpx
    · refine ⟨fun e he => ?_, fun _ _ _ => by cases minByPairAux p rest <;> exact ⟨_, rfl⟩⟩
      cases htail : minByPairAux p rest with
      | none =>
        rw [htail] at he
        cases he
        refine ⟨List.mem_cons_self, hpx, fun f hf hfp =>
          (List.mem_cons.mp hf).elim (fun h => h ▸ le_rfl) fun hfr => ?_⟩
        obtain ⟨_, hg⟩ := ih.2 f hfr hfp
        simp [htail] at hg
      | some best =>
        rw [htail] at he
        obtain ⟨hb_mem, hb_p, hb_min⟩ := ih.1 best htail
        cases he
        split_ifs with hxw
        · exact ⟨List.mem_cons_self, hpx, fun f hf hfp =>
            (List.mem_cons.mp hf).elim (fun h => h ▸ le_rfl) fun hfr =>
              hxw.trans (hb_min f hfr hfp)⟩
        · exact ⟨List.mem_cons_of_mem _ hb_mem, hb_p, fun f hf hfp =>
            (List.mem_cons.mp hf).elim (fun h => h ▸ Nat.le_of_not_ge hxw) fun hfr =>
              hb_min f hfr hfp⟩
    · exact ⟨fun e he => let ⟨hm, hp, hmin⟩ := ih.1 e he
          ⟨List.mem_cons_of_mem _ hm, hp, fun f hf hfp =>
            hmin f ((List.mem_cons.mp hf).resolve_left fun h => hpx (h ▸ hfp)) hfp⟩,
        fun f hf hfp => ih.2 f ((List.mem_cons.mp hf).resolve_left fun h => hpx (h ▸ hfp)) hfp⟩

private theorem dedupSimpleEdges_nodup {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    (dedupSimpleEdges es).Nodup := by
  rw [dedupSimpleEdges_eq_filterMap]
  refine (nodup_allPairs n).filterMap fun a₁ a₂ b ha hb => ?_
  exact ((minByPairAux_spec a₁ es).1 b ha).2.1.symm.trans
    ((minByPairAux_spec a₂ es).1 b hb).2.1

theorem dedupSimpleEdges_subperm {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    (dedupSimpleEdges es).Subperm es := by
  refine List.subperm_of_subset (dedupSimpleEdges_nodup es) fun e he => ?_
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp (dedupSimpleEdges_eq_filterMap es ▸ he)
  exact ((minByPairAux_spec p es).1 e hp).1

private theorem sym2_canonicalPair {n : ℕ} (e : WeightedEdge n ℕ) :
    s((canonicalPair e).1, (canonicalPair e).2) = s(e.u, e.v) := by
  dsimp only [canonicalPair]
  split_ifs
  exacts [rfl, Sym2.eq_swap]

private theorem canonicalPair_eq_of_sym2 {n : ℕ} {e₁ e₂ : WeightedEdge n ℕ}
    (h : s(e₁.u, e₁.v) = s(e₂.u, e₂.v)) : canonicalPair e₁ = canonicalPair e₂ := by
  dsimp only [canonicalPair]
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  split_ifs
  · omega
  · rfl
  · rfl
  · simp [show e₂.u = e₂.v from Fin.ext (by omega)]

private theorem ne_of_canonicalPair_in_allPairs {n : ℕ} {e : WeightedEdge n ℕ}
    {p : Fin n × Fin n} (hp : p ∈ allPairs n) (hcp : canonicalPair e = p) : e.u ≠ e.v := by
  intro heq
  have hlt := allPairs_lt hp
  rw [← hcp] at hlt
  simp [canonicalPair, heq] at hlt

theorem dedupSimpleEdges_isSimple {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    IsSimple (edgeEnds (dedupSimpleEdges es)) := by
  have hmem_aux (i : Fin (dedupSimpleEdges es).length) :
      ∃ p ∈ allPairs n, minByPairAux p es = some (dedupSimpleEdges es)[i.val] :=
    List.mem_filterMap.mp (dedupSimpleEdges_eq_filterMap es ▸ List.getElem_mem i.isLt)
  rw [isSimple_iff]
  refine ⟨fun i => ?_, fun i₁ i₂ hij => ?_⟩
  · obtain ⟨p, hp_all, hp⟩ := hmem_aux i
    rw [edgeEnds, Sym2.mk_isDiag_iff]
    exact ne_of_canonicalPair_in_allPairs hp_all ((minByPairAux_spec p es).1 _ hp).2.1
  · obtain ⟨p₁, _, hp1⟩ := hmem_aux i₁
    obtain ⟨p₂, _, hp2⟩ := hmem_aux i₂
    have hp_eq : p₁ = p₂ := ((minByPairAux_spec p₁ es).1 _ hp1).2.1.symm.trans <|
      (canonicalPair_eq_of_sym2 hij).trans ((minByPairAux_spec p₂ es).1 _ hp2).2.1
    subst hp_eq
    exact Fin.ext ((dedupSimpleEdges_nodup es).getElem_inj_iff.mp
      (Option.some.inj (hp1.symm.trans hp2)))

theorem simpleGraph_weakSupport {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    ∀ e ∈ es, WeaklySupported (dedupSimpleEdges es) e := fun e he => by
  dsimp only [WeaklySupported]
  by_cases huv : e.u = e.v
  · exact huv ▸ (edgePartition _).refl _
  let p := canonicalPair e
  have hp_all : p ∈ allPairs n := by
    have : e.u.val ≠ e.v.val := mt Fin.ext huv
    dsimp only [p, canonicalPair]
    split_ifs <;> rw [mem_allPairs_iff] <;> omega
  obtain ⟨e', he'⟩ := (minByPairAux_spec p es).2 e he rfl
  obtain ⟨_, hcp', hmin'⟩ := (minByPairAux_spec p es).1 e' he'
  have he'_mem : e' ∈ (dedupSimpleEdges es).filter (fun f => decide (f.weight ≤ e.weight)) :=
    List.mem_filter.mpr
      ⟨(dedupSimpleEdges_eq_filterMap es).symm ▸ List.mem_filterMap.mpr ⟨p, hp_all, he'⟩,
        decide_eq_true (hmin' e he rfl)⟩
  have hrel := rel_edgePartitionFrom_of_mem (Partition.discrete n) he'_mem
  have hsym : s(e'.u, e'.v) = s(e.u, e.v) :=
    (sym2_canonicalPair e').symm.trans
      ((congrArg (fun q => s(q.1, q.2)) hcp').trans (sym2_canonicalPair e))
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [h1 ▸ h2 ▸ hrel, h1 ▸ h2 ▸ (edgePartition _).symm hrel]

theorem isMinSpanningForest_of_dedupSimpleEdges {n : ℕ} (es F : List (WeightedEdge n ℕ))
    (hF : IsMinSpanningForest (dedupSimpleEdges es) F) :
    IsMinSpanningForest es F :=
  isMinSpanningForest_of_weakSupport es (dedupSimpleEdges es) F
    (dedupSimpleEdges_subperm es) (simpleGraph_weakSupport es) hF

end Cslib.Query.MinimumSpanningForest
