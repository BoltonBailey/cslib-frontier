/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Contraction.Robust
public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Canonical
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.IndexedEdges
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Decomp
import CslibFrontier.Foundations.Data.List.Subperm

/-!
# Partition Round Bridges: Decision-Tree Depth, Conglomerate Size, and MSF Lifting

Steps toward Theorem 5.8 of [PettieRamachandran2002] (#8624) over caller-supplied dynamic-DJP
round witnesses (`PartitionRoundWitness`), connecting `PartitionRoundWitness` lists to upstream
`Cslib.Query.MinimumSpanningForest` theorems (`sum_optDepth_le_optDepthMN`,
`maxsize_le_card_biUnion_of_stop`, `DynamicDJPTree.rel_treeEdges_filter_of_border`,
`edgePartition_rel_of_contracted_bridge`, and `isMinSpanningForest_of_weakSupport`) for Lemma 3.2
(§3.1, p. 20), Lemma 3.3 (§3.2, pp. 21–22), and Property 5.3 / Corollary 5.6 (§5.1, pp. 25–26).

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.PartitionRoundWitness`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.PartitionRoundWitness.compGlobal`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.PartitionRoundWitness.verts`: mathematical
  witness for one dynamic-DJP partition round, its lifted global edge list, and its vertex set.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.PartitionRoundWitness.prevVerts`: vertices of
  the rounds before a given index.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.PartitionRoundMeta`: shared per-round metadata
  and structural invariants for partition rounds stored in memory.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.PartitionRoundMeta.congr`: frame-preservation
  lemma lifting `PartitionRoundMeta` across memory states agreeing below `bound`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partition_optDepth_sum_le`: decision-tree
  depth sum bound `(rounds.map ...).sum ≤ optDepthMN es.length n`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partition_conglom_active_verts_le`: active
  conglomerate vertex bound `n_a * maxsize ≤ n`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partition_isMinSpanningForest`: multi-round
  conglomerate weak-support MSF lifting theorem.

## References

* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.DataStructure.DisjointSet Cslib.Algorithms.Lean.Kruskal
open Cslib.Query.MinimumSpanningForest
open Cslib.ForMathlib.List (subperm_map)
open Cslib.ForMathlib.List.Subperm (flatten_of_forall₂ nodup)

/-! ## Section 1: Partition Round Witness -/

/-- Mathematical witness for one dynamic-DJP partition round. -/
structure PartitionRoundWitness (n : ℕ) where
  /-- Dynamic Soft-Heap DJP tree grown in this round. -/
  tree : DynamicDJPTree n
  /-- Vertex count `|V_i|` of the dense local vertex set `Fin numVerts`. -/
  numVerts : ℕ
  /-- Map from dense local vertices `Fin numVerts` to global vertices `Fin n`. -/
  lift : Fin numVerts → Fin n
  /-- Local edge list `C_i` on `Fin numVerts`. -/
  compLocal : List (IndexedEdge numVerts)
  /-- Corrupted edges `M_i` collected at the end of this round. -/
  corrEdges : List (IndexedEdge n)

/-- Lift `compLocal` back to global vertices `Fin n` via `lift`. -/
@[expose] def PartitionRoundWitness.compGlobal {n : ℕ} (r : PartitionRoundWitness n) :
    List (IndexedEdge n) :=
  r.compLocal.map fun e => ⟨r.lift e.u, r.lift e.v, e.weight, e.id⟩

/-- Length of `r.compGlobal` equals `r.compLocal.length`. -/
@[simp]
theorem PartitionRoundWitness.compGlobal_length {n : ℕ} (r : PartitionRoundWitness n) :
    r.compGlobal.length = r.compLocal.length :=
  List.length_map _

/-- Vertex set `V_i = tree.treeVerts tree.numSteps` of round `r`. -/
@[expose] def PartitionRoundWitness.verts {n : ℕ} (r : PartitionRoundWitness n) :
    Finset (Fin n) :=
  r.tree.treeVerts r.tree.numSteps

/-- The DJP tree root belongs to its round's vertex set `r.verts`. -/
@[simp]
theorem PartitionRoundWitness.root_mem_verts {n : ℕ} (r : PartitionRoundWitness n) :
    r.tree.root ∈ r.verts :=
  mem_djpVerts_mono _ _ (Nat.zero_le _) (Finset.mem_singleton_self _)

/-- Vertices `⋃_{j < i} V_j` of the rounds before index `i`. -/
@[expose] def PartitionRoundWitness.prevVerts {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (i : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin rounds.length => j.val < i).biUnion
    fun j => (rounds[j.val]'j.isLt).verts

/-- Membership characterization of `prevVerts rounds i`. -/
theorem PartitionRoundWitness.mem_prevVerts {n : ℕ} {rounds : List (PartitionRoundWitness n)}
    {i : ℕ} {x : Fin n} :
    x ∈ prevVerts rounds i ↔
      ∃ j : Fin rounds.length, j.val < i ∧ x ∈ (rounds[j.val]'j.isLt).verts := by
  simp only [prevVerts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

open PartitionRoundWitness (prevVerts mem_prevVerts)

/-- Shared per-round metadata and structural invariants for `rounds` stored at `compMetaBase` and
`liftMetaBase` in memory `mem`. -/
structure PartitionRoundMeta {n : ℕ} (maxsize compMetaBase liftMetaBase : ℕ)
    (rounds : List (PartitionRoundWitness n)) (mem : ℕ → ℕ) : Prop where
  /-- Component vertex count recorded at `compMetaBase + 3 * i`. -/
  numVerts_eq : ∀ i : Fin rounds.length,
    mem (compMetaBase + 3 * i.val) = (rounds[i.val]'i.isLt).numVerts
  /-- Component edge count recorded at `compMetaBase + 3 * i + 1`. -/
  numEdges_eq : ∀ i : Fin rounds.length,
    mem (compMetaBase + 3 * i.val + 1) = (rounds[i.val]'i.isLt).compLocal.length
  /-- Stride-4 local edge array stored at `mem (compMetaBase + 3 * i + 2)`. -/
  holdsEdges : ∀ i : Fin rounds.length,
    HoldsIndexedEdges (mem (compMetaBase + 3 * i.val + 2))
      (rounds[i.val]'i.isLt).compLocal mem
  /-- Local-to-global vertex lift map stored at `mem (liftMetaBase + i)`. -/
  lift_eq : ∀ i : Fin rounds.length, ∀ k : Fin (rounds[i.val]'i.isLt).numVerts,
    mem (mem (liftMetaBase + i.val) + k.val) = ((rounds[i.val]'i.isLt).lift k).val
  /-- Each component has at most `maxsize` vertices. -/
  numVerts_le : ∀ i : Fin rounds.length, (rounds[i.val]'i.isLt).numVerts ≤ maxsize
  /-- Non-empty edge components have at most `2 * compLocal.length` vertices. -/
  numVerts_le_two_mul : ∀ i : Fin rounds.length,
    1 ≤ (rounds[i.val]'i.isLt).compLocal.length →
    (rounds[i.val]'i.isLt).numVerts ≤ 2 * (rounds[i.val]'i.isLt).compLocal.length
  /-- The local-to-global vertex lift map of each round is injective. -/
  lift_injective : ∀ i : Fin rounds.length, Function.Injective (rounds[i.val]'i.isLt).lift
  /-- Each component's local edge multigraph is simple. -/
  isSimple : ∀ i : Fin rounds.length,
    IsSimple (edgeEnds ((rounds[i.val]'i.isLt).compLocal.map IndexedEdge.toWeighted))
  /-- Every lifted edge has both endpoints in that round's vertex set `verts`. -/
  compGlobal_verts : ∀ i : Fin rounds.length,
    ∀ e ∈ (rounds[i.val]'i.isLt).compGlobal,
      e.u ∈ (rounds[i.val]'i.isLt).verts ∧ e.v ∈ (rounds[i.val]'i.isLt).verts
  /-- Each round intersects previous rounds' vertices in at most one vertex. -/
  inter_prev_card_le_one : ∀ i : Fin rounds.length,
    ((rounds[i.val]'i.isLt).verts ∩ (Finset.univ.filter fun j : Fin rounds.length =>
      j.val < i.val).biUnion (fun j => (rounds[j.val]'j.isLt).verts)).card ≤ 1

/-- Frame-preservation lemma for `PartitionRoundMeta`: lifts metadata and structural invariants from
`mem₁` to `mem₂` when `mem₂` agrees with `mem₁` below `bound`. -/
theorem PartitionRoundMeta.congr {n maxsize compMetaBase liftMetaBase bound : ℕ}
    {rounds : List (PartitionRoundWitness n)} {mem₁ mem₂ : ℕ → ℕ}
    (hagree : ∀ a < bound, mem₂ a = mem₁ a)
    (hcomp : compMetaBase + 3 * rounds.length ≤ bound)
    (hlift : liftMetaBase + rounds.length ≤ bound)
    (hbounds : ∀ i : Fin rounds.length,
      let r := rounds[i.val]'i.isLt
      mem₁ (compMetaBase + 3 * i.val + 2) + 4 * r.compLocal.length ≤ bound ∧
      mem₁ (liftMetaBase + i.val) + r.numVerts ≤ bound)
    (h : PartitionRoundMeta maxsize compMetaBase liftMetaBase rounds mem₁) :
    PartitionRoundMeta maxsize compMetaBase liftMetaBase rounds mem₂ :=
  { h with
    numVerts_eq := fun i => (hagree _ (by omega)).trans (h.numVerts_eq i)
    numEdges_eq := fun i => (hagree _ (by omega)).trans (h.numEdges_eq i)
    holdsEdges := fun i => (hagree (compMetaBase + 3 * i.val + 2) (by omega)).symm ▸
      (h.holdsEdges i).congr fun a _ _ => hagree a (by have := (hbounds i).1; omega)
    lift_eq := fun i k => (hagree (liftMetaBase + i.val) (by omega)).symm ▸
      (hagree _ (by have := (hbounds i).2; omega)).trans (h.lift_eq i k) }

/-! ## Section 2: Decision-Tree Depth Sum Bridge -/

private def toGlobalEnds {n : ℕ} (r : PartitionRoundWitness n) : Σ e, Fin e → Sym2 (Fin n) :=
  ⟨(r.compGlobal.map IndexedEdge.toWeighted).length,
    edgeEnds (r.compGlobal.map IndexedEdge.toWeighted)⟩

private theorem optDepth_compLocal_eq_global {n : ℕ} (r : PartitionRoundWitness n)
    (hlift_inj : Function.Injective r.lift) :
    optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)) =
      optDepth (toGlobalEnds r).2 := by
  refine optDepth_reindex _ _ (finCongr (by simp [toGlobalEnds])) ⟨r.lift, hlift_inj⟩ fun i => ?_
  simp only [toGlobalEnds, edgeEnds, PartitionRoundWitness.compGlobal, IndexedEdge.toWeighted,
    List.getElem_map]
  rfl

private theorem compVerts_toGlobalEnds_subset {n : ℕ} (r : PartitionRoundWitness n)
    (hverts : ∀ e ∈ r.compGlobal, e.u ∈ r.verts ∧ e.v ∈ r.verts) :
    compVerts (toGlobalEnds r).2 ⊆ r.verts := by
  intro x hx
  simp only [compVerts, Finset.mem_biUnion, Sym2.mem_toFinset, toGlobalEnds, edgeEnds,
    List.getElem_map, IndexedEdge.toWeighted, Sym2.mem_iff] at hx
  obtain ⟨i, -, rfl | rfl⟩ := hx
  exacts [(hverts _ (List.getElem_mem _)).1, (hverts _ (List.getElem_mem _)).2]

private theorem compVertsList_subset_rounds {n : ℕ} (qs : List (PartitionRoundWitness n))
    (hverts : ∀ q ∈ qs, ∀ e ∈ q.compGlobal, e.u ∈ q.verts ∧ e.v ∈ q.verts) :
    ∀ x ∈ compVertsList (qs.map toGlobalEnds), ∃ q ∈ qs, x ∈ q.verts := by
  induction qs with
  | nil => simp [compVertsList]
  | cons q rest ih =>
    intro x hx
    rcases Finset.mem_union.mp hx with hq | hr
    · exact ⟨q, List.mem_cons_self,
        compVerts_toGlobalEnds_subset q (hverts q List.mem_cons_self) hq⟩
    · obtain ⟨q', hq', hxq⟩ := ih (fun a ha => hverts a (List.mem_cons_of_mem _ ha)) x hr
      exact ⟨q', List.mem_cons_of_mem _ hq', hxq⟩

private theorem validDecomp_rounds_take_reverse {n : ℕ}
    (rounds : List (PartitionRoundWitness n))
    (hrounds : ∀ i : Fin rounds.length,
      (∀ e ∈ (rounds[i.val]'i.isLt).compGlobal,
        e.u ∈ (rounds[i.val]'i.isLt).verts ∧ e.v ∈ (rounds[i.val]'i.isLt).verts) ∧
      ((rounds[i.val]'i.isLt).verts ∩ prevVerts rounds i.val).card ≤ 1) :
    ∀ t ≤ rounds.length, ValidDecomp ((rounds.take t).reverse.map toGlobalEnds) := by
  intro t ht
  induction t with
  | zero => exact validDecomp_nil
  | succ t ih =>
    rw [List.take_succ_eq_append_getElem ht, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, validDecomp_cons]
    refine ⟨(Finset.card_le_card (Finset.inter_subset_inter
      (compVerts_toGlobalEnds_subset _ (hrounds ⟨t, ht⟩).1) fun x hx => ?_)).trans
      (hrounds ⟨t, ht⟩).2, ih (Nat.le_of_lt ht)⟩
    have hrev : ∀ q ∈ (rounds.take t).reverse,
        ∃ j : Fin rounds.length, j.val < t ∧ q = rounds[j.val]'j.isLt := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hq)
      exact ⟨⟨j, (lt_of_lt_of_le hj (by simp)).trans ht⟩, lt_of_lt_of_le hj (by simp),
        by simp [List.getElem_take]⟩
    obtain ⟨q, hq, hxq⟩ := compVertsList_subset_rounds _ (fun q hq =>
      let ⟨j, _, hj⟩ := hrev q hq; hj ▸ (hrounds j).1) x hx
    obtain ⟨j, hj, rfl⟩ := hrev q hq
    exact mem_prevVerts.mpr ⟨j, hj, hxq⟩

private theorem edgeUnionList_ends_equiv {n : ℕ} (L : List (List (WeightedEdge n ℕ))) :
    let Cs := L.map fun xs => (⟨xs.length, edgeEnds xs⟩ : Σ e, Fin e → Sym2 (Fin n))
    ∃ σ : Fin (edgeCountList Cs) ≃ Fin L.flatten.length,
      ∀ i : Fin (edgeCountList Cs),
        edgeUnionList Cs i = s(L.flatten[(σ i).val].u, L.flatten[(σ i).val].v) := by
  induction L with
  | nil => exact ⟨Equiv.refl (Fin 0), fun i => i.elim0⟩
  | cons xs rest ih =>
    obtain ⟨σ_r, hσ_r⟩ := ih
    dsimp only [List.map_cons, edgeCountList, edgeUnionList, List.flatten_cons]
    let σ := (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) σ_r)).trans
      (finSumFinEquiv.trans
        (finCongr (by simp : xs.length + rest.flatten.length = (xs ++ rest.flatten).length)))
    refine ⟨σ, fun i => ?_⟩
    obtain ⟨j | j, rfl⟩ := (finSumFinEquiv (m := xs.length)).surjective i
    · have hv : (σ (finSumFinEquiv (.inl j))).val = j.val := by simp [σ]
      simp only [hv, List.getElem_append_left j.isLt]
      exact (edgeUnion_castAdd (edgeEnds xs) _ j).trans rfl
    · have hv : (σ (finSumFinEquiv (.inr j))).val = xs.length + (σ_r j).val := by simp [σ]
      simp only [hv, List.getElem_append_right (Nat.le_add_right xs.length _),
        Nat.add_sub_cancel_left]
      exact (edgeUnion_natAdd (edgeEnds xs) _ j).trans (hσ_r j)

private theorem edgeUnionList_isSimple_of_subperm {n : ℕ}
    (L : List (List (WeightedEdge n ℕ))) (es : List (WeightedEdge n ℕ))
    (hsub : L.flatten.Subperm es) (hsimp : IsSimple (edgeEnds es)) :
    IsSimple (edgeUnionList (L.map fun xs =>
      (⟨xs.length, edgeEnds xs⟩ : Σ e, Fin e → Sym2 (Fin n)))) := by
  obtain ⟨σ, hσ⟩ := edgeUnionList_ends_equiv L
  have hsimp' := (isSimple_iff _).mp hsimp
  have hnd_es : (es.map fun e : WeightedEdge n ℕ => s(e.u, e.v)).Nodup :=
    List.nodup_iff_injective_getElem.mpr fun i j hij => by
      simp only [List.getElem_map] at hij
      exact Fin.ext (congrArg (Fin.val : Fin es.length → ℕ)
        (hsimp'.2 (a₁ := ⟨i.val, by simpa using i.isLt⟩)
          (a₂ := ⟨j.val, by simpa using j.isLt⟩) hij))
  let endsFlat := L.flatten.map fun e : WeightedEdge n ℕ => s(e.u, e.v)
  have hnd_flat : endsFlat.Nodup := nodup (subperm_map _ hsub) hnd_es
  refine (isSimple_iff _).mpr ⟨fun i => ?_, fun i₁ i₂ hij => ?_⟩
  · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hsub.subset (List.getElem_mem (σ i).isLt))
    exact hσ i ▸ hje ▸ hsimp'.1 ⟨j, hj⟩
  · rw [hσ i₁, hσ i₂] at hij
    exact σ.injective (Fin.ext (congrArg (Fin.val : Fin endsFlat.length → ℕ)
      (List.nodup_iff_injective_getElem.mp hnd_flat
        (a₁ := ⟨(σ i₁).val, by simpa only [endsFlat, List.length_map] using (σ i₁).isLt⟩)
        (a₂ := ⟨(σ i₂).val, by simpa only [endsFlat, List.length_map] using (σ i₂).isLt⟩)
        (by simpa only [endsFlat, List.getElem_map] using hij))))

private theorem map_compGlobal_flatten {n : ℕ} (qs : List (PartitionRoundWitness n)) :
    (qs.map fun r => r.compGlobal.map IndexedEdge.toWeighted).flatten =
      (qs.flatMap PartitionRoundWitness.compGlobal).map IndexedEdge.toWeighted := by
  rw [List.flatMap_def, List.map_flatten, List.map_map]
  rfl

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), adapting Lemma 3.3 (§3.2,
pp. 21–22) via Property 5.3 and Corollary 5.6 (§5.1, pp. 25–26): for component subgraphs
`r.compLocal` emitted across a witness list `rounds` whose global vertex sets `r.verts` overlap
earlier rounds in at most one vertex (`(r.verts ∩ ...).card ≤ 1`), the sum of optimal
decision-tree depths `optDepth` is at most `optDepthMN es.length n`. -/
theorem partition_optDepth_sum_le {n : ℕ} {es : List (IndexedEdge n)}
    {rounds : List (PartitionRoundWitness n)}
    (hsimp : IsSimple (edgeEnds (es.map IndexedEdge.toWeighted)))
    (hsub : (rounds.flatMap PartitionRoundWitness.compGlobal).Subperm es)
    (hrounds : ∀ i : Fin rounds.length,
      let r := rounds[i.val]'i.isLt
      Function.Injective r.lift ∧
      (∀ e ∈ r.compGlobal, e.u ∈ r.verts ∧ e.v ∈ r.verts) ∧
      (r.verts ∩ (Finset.univ.filter fun j : Fin rounds.length =>
        j.val < i.val).biUnion (fun j => (rounds[j.val]'j.isLt).verts)).card ≤ 1) :
    (rounds.map fun r =>
      optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))).sum ≤
      optDepthMN es.length n := by
  let Cs := rounds.reverse.map toGlobalEnds
  have hsub_es : ((rounds.reverse.map fun r =>
      r.compGlobal.map IndexedEdge.toWeighted).flatten).Subperm
      (es.map IndexedEdge.toWeighted) :=
    map_compGlobal_flatten rounds.reverse ▸ subperm_map _
      (((List.reverse_perm _).flatMap fun _ _ => List.Perm.refl _).subperm.trans hsub)
  have hsum_loc : (rounds.map fun r =>
      optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))).sum =
      (Cs.map fun c => optDepth c.2).sum := by
    rw [List.map_congr_left (g := fun r => optDepth (toGlobalEnds r).2) fun r hr =>
      let ⟨i, hi, hri⟩ := List.getElem_of_mem hr
      hri ▸ optDepth_compLocal_eq_global _ (hrounds ⟨i, hi⟩).1]
    exact (((List.reverse_perm rounds).symm.map _).sum_eq).trans
      (by simp [Cs, List.map_map, Function.comp_def])
  have hV : ValidDecomp Cs := by
    simpa [Cs] using validDecomp_rounds_take_reverse rounds
      (fun i => ⟨(hrounds i).2.1, (hrounds i).2.2⟩) rounds.length le_rfl
  have hCs_eq : Cs = (rounds.reverse.map fun r =>
      r.compGlobal.map IndexedEdge.toWeighted).map fun xs =>
      (⟨xs.length, edgeEnds xs⟩ : Σ e, Fin e → Sym2 (Fin n)) := by
    simp [Cs, List.map_map, Function.comp_def, toGlobalEnds]
  refine hsum_loc ▸ sum_optDepth_le_optDepthMN Cs hV
    (hCs_eq ▸ edgeUnionList_isSimple_of_subperm _ _ hsub_es hsimp) ?_
  simpa [Cs, List.length_flatten, List.map_map, Function.comp_def, toGlobalEnds] using
    hsub_es.length_le

/-! ## Section 3: Conglomerate Active-Vertex Bound -/

private theorem verts_conglom_eq {n nConglom : ℕ}
    {rounds : List (PartitionRoundWitness n)} {conglomFn : Fin n → Fin nConglom}
    (hconglom_rel : ∀ x y : Fin n, conglomFn x = conglomFn y ↔
      (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true)
    {r : PartitionRoundWitness n} (hr : r ∈ rounds) {x : Fin n} (hx : x ∈ r.verts) :
    conglomFn x = conglomFn r.tree.root := by
  have hc := r.tree.joins_treeVerts hx
  clear hx
  have hrel_r : (edgePartition r.tree.treeEdges).rel r.tree.root x = true := by
    induction hc with
    | refl => exact (edgePartition _).refl _
    | @tail b c _ hstep ih =>
      obtain ⟨s, -, hends⟩ := hstep
      have he_mem : r.tree.edge s ∈ r.tree.treeEdges :=
        List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
      have hrel_s := rel_edgePartitionFrom_of_mem (Partition.discrete n) he_mem
      rcases Sym2.eq_iff.mp hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (edgePartition _).trans ih hrel_s
      · exact (edgePartition _).trans ih ((edgePartition _).symm hrel_s)
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hr
  have hsub : r.tree.treeEdges.Subperm ((l₁ ++ r :: l₂).flatMap fun q => q.tree.treeEdges) := by
    simp only [List.flatMap_append, List.flatMap_cons]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm
  exact (hconglom_rel x r.tree.root).mpr
    ((edgePartition _).symm (edgePartition_mono_subperm hsub hrel_r))

private theorem eqvGen_cross_edge {α : Type*} {R : α → α → Prop} {P : α → Prop}
    {u v : α} (h : Relation.EqvGen R u v) (hu : P u) (hv : ¬P v) :
    ∃ a b, R a b ∧ ((P a ∧ ¬P b) ∨ (P b ∧ ¬P a)) := by
  suffices ∀ x y, Relation.EqvGen R x y →
      (P x → ¬P y → ∃ a b, R a b ∧ ((P a ∧ ¬P b) ∨ (P b ∧ ¬P a))) ∧
      (P y → ¬P x → ∃ a b, R a b ∧ ((P a ∧ ¬P b) ∨ (P b ∧ ¬P a))) from (this u v h).1 hu hv
  intro x y hxy
  induction hxy with
  | refl _ => exact ⟨fun h hn => absurd h hn, fun h hn => absurd h hn⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ y _ _ _ ih1 ih2 =>
    exact ⟨fun hx hnz => (Classical.em (P y)).elim (ih2.1 · hnz) (ih1.1 hx),
      fun hz hnx => (Classical.em (P y)).elim (ih1.2 · hnx) (ih2.2 hz)⟩
  | rel a b hab =>
    exact ⟨fun ha hnb => ⟨a, b, hab, .inl ⟨ha, hnb⟩⟩, fun hb hna => ⟨a, b, hab, .inr ⟨hb, hna⟩⟩⟩

private theorem mem_flatMap_treeEdges_verts {n : ℕ} {rounds : List (PartitionRoundWitness n)}
    {f : WeightedEdge n ℕ} (hf : f ∈ rounds.flatMap fun r => r.tree.treeEdges) :
    ∃ k : Fin rounds.length,
      f.u ∈ (rounds[k.val]'k.isLt).verts ∧ f.v ∈ (rounds[k.val]'k.isLt).verts := by
  obtain ⟨q, hq, hfq⟩ := List.mem_flatMap.mp hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hfq
  have hm := (rounds[k]'hk).tree.mem_treeVerts_of_edge s
  exact ⟨⟨k, hk⟩, mem_djpVerts_mono _ _ s.isLt hm.1, mem_djpVerts_mono _ _ s.isLt hm.2⟩

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), proving the
active-conglomerate stopping bound of Lemma 3.3 (§3.2, pp. 21–22): any set of `n_a` conglomerate
labels incident to edges in `H_rem` satisfies `n_a * maxsize ≤ n`. -/
theorem partition_conglom_active_verts_le {n nConglom n_a maxsize : ℕ}
    {rounds : List (PartitionRoundWitness n)} {H_rem : List (IndexedEdge n)}
    {conglomFn : Fin n → Fin nConglom} {lift_a : Fin n_a → Fin nConglom}
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts)
    (hconglom_rel : ∀ x y : Fin n, conglomFn x = conglomFn y ↔
      (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true)
    (hstop : ∀ i : Fin rounds.length,
      maxsize ≤ (rounds[i.val]'i.isLt).verts.card ∨
      (∃ j : Fin rounds.length, j.val < i.val ∧
        ((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∨
      ((∀ j : Fin rounds.length, j ≠ i →
        ¬((rounds[i.val]'i.isLt).verts ∩ (rounds[j.val]'j.isLt).verts).Nonempty) ∧
        ∀ e ∈ H_rem, e.u ∉ (rounds[i.val]'i.isLt).verts ∧
          e.v ∉ (rounds[i.val]'i.isLt).verts))
    (hlift_inj : Function.Injective lift_a)
    (hactive : ∀ y : Fin n_a, ∃ e ∈ H_rem,
      conglomFn e.u = lift_a y ∨ conglomFn e.v = lift_a y) :
    n_a * maxsize ≤ n := by
  let S (y : Fin n_a) : Finset (Fin n) := Finset.univ.filter (conglomFn · = lift_a y)
  have hsum_le : ∑ y : Fin n_a, (S y).card ≤ n := by
    rw [← Finset.card_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne (hlift_inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion S)
  refine ((show n_a * maxsize = ∑ _ : Fin n_a, maxsize by simp).trans_le
    (Finset.sum_le_sum fun y _ => ?_)).trans hsum_le
  let V_comp (i : Fin rounds.length) : Finset (Fin n) := (rounds[i.val]'i.isLt).verts
  let I_c : Finset (Fin rounds.length) := Finset.univ.filter fun i =>
    conglomFn (rounds[i.val]'i.isLt).tree.root = lift_a y
  have hvc := fun (i : Fin rounds.length) {x} (hx : x ∈ V_comp i) =>
    verts_conglom_eq hconglom_rel (List.getElem_mem i.isLt) hx
  have hclosed : ∀ i ∈ I_c, ∀ j : Fin rounds.length, (V_comp i ∩ V_comp j).Nonempty → j ∈ I_c :=
    fun i hi j ⟨_, hz⟩ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hvc j (Finset.mem_inter.mp hz).2).symm.trans
        ((hvc i (Finset.mem_inter.mp hz).1).trans (Finset.mem_filter.mp hi).2)⟩
  have hI_conn : ∀ J : Finset (Fin rounds.length), J.Nonempty → J ⊂ I_c →
      ∃ a ∈ J, ∃ b ∈ I_c \ J, (V_comp a ∩ V_comp b).Nonempty := by
    intro J ⟨a₀, ha₀⟩ hJ_sub
    obtain ⟨b₀, hb₀⟩ := Finset.sdiff_nonempty.mpr hJ_sub.not_subset
    have hrel := (rel_edgePartition_iff_eqvGen _ _ _).mp ((hconglom_rel _ _).mp
      ((Finset.mem_filter.mp (hJ_sub.1 ha₀)).2.trans
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb₀).1).2.symm))
    by_cases hb_in : (rounds[b₀.val]'b₀.isLt).tree.root ∈ J.biUnion V_comp
    · obtain ⟨a, haJ, hba⟩ := Finset.mem_biUnion.mp hb_in
      exact ⟨a, haJ, b₀, hb₀, _,
        Finset.mem_inter.mpr ⟨hba, (rounds[b₀.val]'b₀.isLt).root_mem_verts⟩⟩
    · obtain ⟨_, _, ⟨f, hf, rfl, rfl⟩, hcross⟩ := eqvGen_cross_edge (P := (· ∈ J.biUnion V_comp))
        hrel (Finset.mem_biUnion.mpr ⟨a₀, ha₀, (rounds[a₀.val]'a₀.isLt).root_mem_verts⟩) hb_in
      obtain ⟨k, hfu, hfv⟩ := mem_flatMap_treeEdges_verts hf
      obtain ⟨p₁, p₂, hp₁, hp₂, hp₁U, hp₂nU⟩ : ∃ p₁ p₂, p₁ ∈ V_comp k ∧ p₂ ∈ V_comp k ∧
          p₁ ∈ J.biUnion V_comp ∧ p₂ ∉ J.biUnion V_comp :=
        hcross.elim (fun h => ⟨_, _, hfu, hfv, h.1, h.2⟩) (fun h => ⟨_, _, hfv, hfu, h.1, h.2⟩)
      obtain ⟨a, haJ, hpa⟩ := Finset.mem_biUnion.mp hp₁U
      have hinter : (V_comp a ∩ V_comp k).Nonempty := ⟨_, Finset.mem_inter.mpr ⟨hpa, hp₁⟩⟩
      exact ⟨a, haJ, k, Finset.mem_sdiff.mpr ⟨hclosed a (hJ_sub.1 haJ) k hinter,
        fun hkJ => hp₂nU (Finset.mem_biUnion.mpr ⟨k, hkJ, hp₂⟩)⟩, hinter⟩
  obtain ⟨e_act, he_act, hact_eq⟩ := hactive y
  obtain ⟨x_act, hx_end, hx_act_c⟩ : ∃ x, (x = e_act.u ∨ x = e_act.v) ∧ conglomFn x = lift_a y :=
    hact_eq.elim (⟨e_act.u, .inl rfl, ·⟩) (⟨e_act.v, .inr rfl, ·⟩)
  obtain ⟨r_act, hr_act, hxr_act⟩ := hcov x_act
  obtain ⟨i_act, hi_act, rfl⟩ := List.getElem_of_mem hr_act
  have hi_act_mem : (⟨i_act, hi_act⟩ : Fin rounds.length) ∈ I_c := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hvc ⟨i_act, hi_act⟩ hxr_act).symm.trans hx_act_c⟩
  refine (?_ : maxsize ≤ (I_c.biUnion V_comp).card).trans (Finset.card_le_card fun _ hx =>
    let ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hvc i hxi).trans (Finset.mem_filter.mp hi).2⟩)
  rcases maxsize_le_card_biUnion_of_stop V_comp
      (fun i => (hstop i).imp_right fun h =>
        h.imp_right fun ⟨h3, _⟩ ⟨i', hne, hi'⟩ => h3 i' hne hi')
      I_c ⟨_, hi_act_mem⟩ hclosed hI_conn with hbig | ⟨hcard1, i₀, hi₀, hiso⟩
  · exact hbig
  · rcases hstop i₀ with h1 | ⟨j, hj_lt, hj_int⟩ | ⟨_, hno_rem⟩
    · exact h1.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem V_comp hi₀))
    · exact absurd ⟨j, fun h => by subst h; exact Nat.lt_irrefl _ hj_lt, hj_int⟩ hiso
    · have hx_i0 : x_act ∈ V_comp i₀ :=
        (Finset.card_le_one.mp hcard1.le ⟨i_act, hi_act⟩ hi_act_mem i₀ hi₀) ▸ hxr_act
      exact (hx_end.elim ((hno_rem e_act he_act).1 <| · ▸ hx_i0)
        ((hno_rem e_act he_act).2 <| · ▸ hx_i0)).elim

/-! ## Section 4: Weak-Support MSF Lifting Bridge -/

private theorem edgePartition_mono_subset {n : ℕ} {A B : List (WeightedEdge n ℕ)}
    (hsub : ∀ e ∈ A, e ∈ B) {u v : Fin n} (h : (edgePartition A).rel u v = true) :
    (edgePartition B).rel u v = true :=
  (rel_edgePartition_iff_eqvGen _ _ _).mpr <|
    ((rel_edgePartition_iff_eqvGen _ _ _).mp h).mono
      fun _ _ ⟨e, he, h1, h2⟩ => ⟨e, hsub e he, h1, h2⟩

private theorem mem_djpVerts_last {n : ℕ} (D : DynamicDJPTree n) (hpos : 0 < D.numSteps)
    {z : Fin n} (hz : z ∈ D.treeVerts D.numSteps)
    (hne : z ≠ D.vOut ⟨D.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩) :
    z ∈ D.treeVerts (D.numSteps - 1) := by
  have h : z ∈ djpVerts D.root D.vOut ((D.numSteps - 1) + 1) := by rwa [Nat.sub_add_cancel hpos]
  simp only [djpVerts, Nat.sub_lt hpos Nat.one_pos, ↓reduceDIte, Finset.mem_insert] at h
  exact h.resolve_left hne

private theorem djpVerts_truncate {n : ℕ} (D : DynamicDJPTree n) (k : ℕ) (hk : k ≤ D.numSteps) :
    ∀ m ≤ k, djpVerts D.root (fun s : Fin k => D.vOut (Fin.castLE hk s)) m = D.treeVerts m
  | 0, _ => rfl
  | m + 1, hm => by
    have hmk : m < k := hm
    simp only [djpVerts, DynamicDJPTree.treeVerts, hmk, lt_of_lt_of_le hmk hk, ↓reduceDIte,
      djpVerts_truncate D k hk m hmk.le]
    rfl

private def truncateDJP {n : ℕ} (D : DynamicDJPTree n) (k : ℕ) (hk : k ≤ D.numSteps) :
    DynamicDJPTree n where
  numSteps := k
  root := D.root
  edge s := D.edge (Fin.castLE hk s)
  wPop s := D.wPop (Fin.castLE hk s)
  vIn s := D.vIn (Fin.castLE hk s)
  vOut s := D.vOut (Fin.castLE hk s)
  edge_weight_le_wPop s := D.edge_weight_le_wPop (Fin.castLE hk s)
  ends_match s := D.ends_match (Fin.castLE hk s)
  vIn_mem s := (djpVerts_truncate D k hk s.val s.isLt.le).symm ▸ D.vIn_mem (Fin.castLE hk s)
  vOut_not_mem s :=
    (djpVerts_truncate D k hk s.val s.isLt.le).symm ▸ D.vOut_not_mem (Fin.castLE hk s)
  djp_future s s' hlt hcross := by
    rw [djpVerts_truncate D k hk s.val s.isLt.le] at hcross
    exact D.djp_future (Fin.castLE hk s) (Fin.castLE hk s') hlt hcross

/-- `e` leaves `S` at `z`: one endpoint of `e` is `z` and the other lies outside `S`. -/
private abbrev IsBorderEdge {n : ℕ} (S : Finset (Fin n)) (z : Fin n) (e : WeightedEdge n ℕ) :
    Prop :=
  (e.u = z ∧ e.v ∉ S) ∨ (e.v = z ∧ e.u ∉ S)

/-- `D` does not corrupt `e`: every step cut of `D` crossed by `e` popped a key at most
`e.weight`. -/
private abbrev DJPUncorrupted {n : ℕ} (D : DynamicDJPTree n) (e : WeightedEdge n ℕ) : Prop :=
  ∀ s : Fin D.numSteps, (e.u ∈ D.treeVerts s.val ↔ e.v ∉ D.treeVerts s.val) → D.wPop s ≤ e.weight

private theorem isBorderEdge_mono {n : ℕ} {S T : Finset (Fin n)} {z : Fin n}
    {e : WeightedEdge n ℕ} (hST : S ⊆ T) (h : IsBorderEdge T z e) : IsBorderEdge S z e :=
  h.imp (And.imp_right fun hv hS => hv (hST hS)) (And.imp_right fun hu hS => hu (hST hS))

/-- An edge leaving `T` at `z ∈ S ⊆ T` crosses `S`. -/
private theorem isBorderEdge_cross {n : ℕ} {S T : Finset (Fin n)} {z : Fin n}
    {e : WeightedEdge n ℕ} (hz : z ∈ S) (hST : S ⊆ T) (h : IsBorderEdge T z e) :
    e.u ∈ S ↔ e.v ∉ S := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> grind

/-- The step-`s` edge of `D` leaves any `S ∌ vOut s` at `vIn s`, and any `S ∌ vIn s` at
`vOut s`. -/
private theorem isBorderEdge_edge {n : ℕ} (D : DynamicDJPTree n) (s : Fin D.numSteps)
    {S : Finset (Fin n)} :
    (D.vOut s ∉ S → IsBorderEdge S (D.vIn s) (D.edge s)) ∧
      (D.vIn s ∉ S → IsBorderEdge S (D.vOut s) (D.edge s)) := by
  rcases D.ends_match s with ⟨_, _⟩ | ⟨_, _⟩ <;> grind

private theorem rel_vOut_of_border {n : ℕ} (D : DynamicDJPTree n) (s : Fin D.numSteps)
    {z : Fin n} {e : WeightedEdge n ℕ} {w : ℕ} (hz : z ∈ D.treeVerts s.val)
    (hcut : IsBorderEdge (D.treeVerts s.val) z e) (hun : DJPUncorrupted D e)
    (hew : e.weight ≤ w) (hw : D.wPop s ≤ w) :
    (edgePartition (D.treeEdges.filter fun f => decide (f.weight ≤ w))).rel z (D.vOut s) =
      true := by
  let D' := truncateDJP D s.val s.isLt.le
  have hV : ∀ m ≤ s.val, D'.treeVerts m = D.treeVerts m := djpVerts_truncate D _ s.isLt.le
  have h21 := D'.rel_treeEdges_filter_of_border (x := z) (y := D.vIn s)
    (hV _ le_rfl ▸ hz) (hV _ le_rfl ▸ D.vIn_mem s) e ⟨(D.edge s).u, (D.edge s).v, D.wPop s⟩
    (hV _ le_rfl ▸ hcut) (hV _ le_rfl ▸ (isBorderEdge_edge D s).1 (D.vOut_not_mem s))
    (fun t ht => hun (Fin.castLE s.isLt.le t) (hV _ t.isLt.le ▸ ht))
    (fun t ht => by
      rw [hV _ t.isLt.le] at ht
      exact D.djp_future (Fin.castLE s.isLt.le t) s t.isLt ht)
  have hpre : (edgePartition (D.treeEdges.filter fun f => decide (f.weight ≤ w))).rel z
      (D.vIn s) = true := edgePartition_mono_subset (fun f hf => by
    rw [List.mem_filter, decide_eq_true_eq] at hf ⊢
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf.1
    exact ⟨List.mem_map.mpr ⟨Fin.castLE s.isLt.le t, List.mem_finRange _, rfl⟩,
      hf.2.trans (max_le hew hw)⟩) h21
  have hs : (edgePartition (D.treeEdges.filter fun f => decide (f.weight ≤ w))).rel
      (D.edge s).u (D.edge s).v = true := rel_edgePartitionFrom_of_mem (Partition.discrete n)
    (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s, List.mem_finRange _, rfl⟩,
      decide_eq_true ((D.edge_weight_le_wPop s).trans hw)⟩)
  refine (edgePartition _).trans hpre ?_
  rcases D.ends_match s with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · rwa [hu, hv] at hs
  · rw [hu, hv] at hs
    exact (edgePartition _).symm hs

private theorem exists_round_of_mem {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) (z : Fin n) :
    ∃ i : ℕ, ∃ hi : i < rounds.length, z ∈ (rounds[i]'hi).verts :=
  let ⟨_, hr, hzr⟩ := hcov z
  let ⟨i, hi, h⟩ := List.getElem_of_mem hr
  ⟨i, hi, h ▸ hzr⟩

private noncomputable def partRoundOf {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) (z : Fin n) : Fin rounds.length :=
  ⟨Nat.find (exists_round_of_mem rounds hcov z),
   (Nat.find_spec (exists_round_of_mem rounds hcov z)).1⟩

private theorem partRoundOf_mem {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) (z : Fin n) :
    z ∈ (rounds[(partRoundOf rounds hcov z).val]'(partRoundOf rounds hcov z).isLt).verts :=
  (Nat.find_spec (exists_round_of_mem rounds hcov z)).2

private theorem partRoundOf_min {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) (z : Fin n) (j : Fin rounds.length)
    (hj : j.val < (partRoundOf rounds hcov z).val) :
    z ∉ (rounds[j.val]'j.isLt).verts := fun hmem =>
  Nat.find_min (exists_round_of_mem rounds hcov z) hj ⟨j.isLt, hmem⟩

private theorem partRoundOf_lt {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) {k : ℕ} {z : Fin n}
    (hz : z ∈ prevVerts rounds k) : (partRoundOf rounds hcov z).val < k := by
  obtain ⟨j, hj, hzj⟩ := mem_prevVerts.mp hz
  exact by_contra fun hge =>
    partRoundOf_min rounds hcov z j (lt_of_lt_of_le hj (not_lt.mp hge)) hzj

private noncomputable def partRootOf {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts)
    (k : Fin rounds.length) : Fin rounds.length :=
  if h : (prevVerts rounds k.val ∩ (rounds[k.val]'k.isLt).verts).Nonempty then
    partRootOf rounds hcov (partRoundOf rounds hcov h.choose)
  else k
termination_by k.val
decreasing_by exact partRoundOf_lt rounds hcov (Finset.mem_inter.mp h.choose_spec).1

private theorem partRootOf_eq_of_inter {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts)
    (hstop_prev : ∀ i : Fin rounds.length, ∀ x ∈ (rounds[i.val]'i.isLt).verts,
      x ∈ prevVerts rounds i.val → ∃ hpos : 0 < (rounds[i.val]'i.isLt).tree.numSteps,
        x = (rounds[i.val]'i.isLt).tree.vOut
          ⟨(rounds[i.val]'i.isLt).tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩)
    (j₁ j₂ : Fin rounds.length)
    (h : ((rounds[j₁.val]'j₁.isLt).verts ∩ (rounds[j₂.val]'j₂.isLt).verts).Nonempty) :
    partRootOf rounds hcov j₁ = partRootOf rounds hcov j₂ := by
  suffices ∀ s : ℕ, ∀ j₁ j₂ : Fin rounds.length, j₁.val + j₂.val ≤ s →
      ((rounds[j₁.val]'j₁.isLt).verts ∩ (rounds[j₂.val]'j₂.isLt).verts).Nonempty →
      partRootOf rounds hcov j₁ = partRootOf rounds hcov j₂ from this _ j₁ j₂ le_rfl h
  intro s
  induction s with
  | zero => exact fun j₁ j₂ hs _ => congrArg (partRootOf rounds hcov) (Fin.ext (by omega))
  | succ s ih =>
    have step : ∀ {a b : Fin rounds.length} {z : Fin n},
        a.val < b.val → a.val + b.val ≤ s + 1 →
        z ∈ (rounds[a.val]'a.isLt).verts → z ∈ (rounds[b.val]'b.isLt).verts →
        partRootOf rounds hcov a = partRootOf rounds hcov b := fun {a b z} hlt hs hza hzb => by
      have hz_prev : z ∈ prevVerts rounds b.val := mem_prevVerts.mpr ⟨_, hlt, hza⟩
      have hne : (prevVerts rounds b.val ∩ (rounds[b.val]'b.isLt).verts).Nonempty :=
        ⟨z, Finset.mem_inter.mpr ⟨hz_prev, hzb⟩⟩
      have hchoose_eq : hne.choose = z :=
        let ⟨h1, h2⟩ := Finset.mem_inter.mp hne.choose_spec
        (hstop_prev _ _ h2 h1).2.trans (hstop_prev _ z hzb hz_prev).2.symm
      conv_rhs => rw [partRootOf]; simp only [hne, ↓reduceDIte]
      have hjr_le : (partRoundOf rounds hcov hne.choose).val ≤ a.val := by_contra fun hgt' =>
        partRoundOf_min rounds hcov hne.choose _ (not_le.mp hgt') (hchoose_eq ▸ hza)
      exact ih _ (partRoundOf rounds hcov hne.choose) (by omega)
        ⟨z, Finset.mem_inter.mpr ⟨hza, hchoose_eq ▸ partRoundOf_mem rounds hcov hne.choose⟩⟩
    intro j₁ j₂ hs ⟨z, hz⟩
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    rcases Nat.lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
    · exact step hlt hs hz1 hz2
    · exact congrArg (partRootOf rounds hcov) (Fin.ext heq)
    · exact (step hgt (by omega) hz2 hz1).symm

/-- `z` is a light border vertex of round `r` at weight `w`, witnessed by `e`: `z ∈ r.verts`, and
`e` has weight at most `w`, leaves `r.verts` at `z` and is not corrupted by `r.tree`. -/
private structure LightBorder {n : ℕ} (w : ℕ) (r : PartitionRoundWitness n) (z : Fin n)
    (e : WeightedEdge n ℕ) : Prop where
  mem : z ∈ r.verts
  weight_le : e.weight ≤ w
  border : IsBorderEdge r.verts z e
  uncorr : DJPUncorrupted r.tree e

private theorem exists_lightBorder_partRootOf {n : ℕ} {rounds : List (PartitionRoundWitness n)}
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts)
    (hstop_prev : ∀ i : Fin rounds.length, ∀ x ∈ (rounds[i.val]'i.isLt).verts,
      x ∈ prevVerts rounds i.val → ∃ hpos : 0 < (rounds[i.val]'i.isLt).tree.numSteps,
        x = (rounds[i.val]'i.isLt).tree.vOut
          ⟨(rounds[i.val]'i.isLt).tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩)
    (huncorr_tree : ∀ i j : Fin rounds.length, i.val < j.val →
      ∀ e ∈ (rounds[j.val]'j.isLt).tree.treeEdges, DJPUncorrupted (rounds[i.val]'i.isLt).tree e)
    {w : ℕ} {U : List (WeightedEdge n ℕ)}
    (hU : ∀ (k : Fin rounds.length) {a b : Fin n},
      (edgePartition ((rounds[k.val]'k.isLt).tree.treeEdges.filter
        fun f => decide (f.weight ≤ w))).rel a b = true → (edgePartition U).rel a b = true)
    (k : Fin rounds.length) {z : Fin n} {e : WeightedEdge n ℕ}
    (hb : LightBorder w (rounds[k.val]'k.isLt) z e)
    (hmin : ∀ j : Fin rounds.length, j.val < k.val → z ∉ (rounds[j.val]'j.isLt).verts) :
    ∃ z₀ e₀, (edgePartition U).rel z z₀ = true ∧
      LightBorder w (rounds[(partRootOf rounds hcov k).val]'(partRootOf rounds hcov k).isLt)
        z₀ e₀ := by
  rw [partRootOf]
  split_ifs with hne
  · obtain ⟨hprev, hvk⟩ := Finset.mem_inter.mp hne.choose_spec
    obtain ⟨hpos, hv_eq⟩ := hstop_prev k _ hvk hprev
    let D := (rounds[k.val]'k.isLt).tree
    let s : Fin D.numSteps := ⟨D.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hsub : D.treeVerts s.val ⊆ (rounds[k.val]'k.isLt).verts := fun y hy =>
      mem_djpVerts_mono _ _ s.isLt.le hy
    have hz : z ∈ D.treeVerts s.val := mem_djpVerts_last D hpos hb.mem fun h => by
      obtain ⟨j, hj, hzj⟩ := mem_prevVerts.mp hprev
      exact hmin j hj (by rwa [h, ← hv_eq])
    have hw := (hb.uncorr s (isBorderEdge_cross hz hsub hb.border)).trans hb.weight_le
    let k' := partRoundOf rounds hcov hne.choose
    have hk' := partRoundOf_lt rounds hcov hprev
    have hvIn : D.vIn s ∉ (rounds[k'.val]'k'.isLt).verts := fun hmem =>
      D.vOut_not_mem s ((hstop_prev k _ (hsub (D.vIn_mem s))
        (mem_prevVerts.mpr ⟨k', hk', hmem⟩)).2 ▸ D.vIn_mem s)
    obtain ⟨z₀, e₀, h₀, hb₀⟩ := exists_lightBorder_partRootOf hcov hstop_prev huncorr_tree hU k'
      ⟨partRoundOf_mem rounds hcov _, (D.edge_weight_le_wPop s).trans hw,
        hv_eq ▸ (isBorderEdge_edge D s).2 hvIn,
        huncorr_tree k' k hk' _ (List.mem_map.mpr ⟨s, List.mem_finRange _, rfl⟩)⟩
      (partRoundOf_min rounds hcov _)
    exact ⟨z₀, e₀, (edgePartition U).trans (hv_eq ▸ hU k (rel_vOut_of_border D s hz
      (isBorderEdge_mono hsub hb.border) hb.uncorr hb.weight_le hw)) h₀, hb₀⟩
  · exact ⟨z, e, (edgePartition U).refl z, hb⟩
termination_by k.val
decreasing_by exact partRoundOf_lt rounds hcov (Finset.mem_inter.mp hne.choose_spec).1

private theorem partRootOf_conglom_eq {n nConglom : ℕ}
    {rounds : List (PartitionRoundWitness n)} {conglomFn : Fin n → Fin nConglom}
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts)
    (hconglom_rel : ∀ x y : Fin n, conglomFn x = conglomFn y ↔
      (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true)
    (hstop_prev : ∀ i : Fin rounds.length, ∀ x ∈ (rounds[i.val]'i.isLt).verts,
      x ∈ prevVerts rounds i.val → ∃ hpos : 0 < (rounds[i.val]'i.isLt).tree.numSteps,
        x = (rounds[i.val]'i.isLt).tree.vOut
          ⟨(rounds[i.val]'i.isLt).tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩)
    {x y : Fin n} (hxy : conglomFn x = conglomFn y) :
    partRootOf rounds hcov (partRoundOf rounds hcov x) =
      partRootOf rounds hcov (partRoundOf rounds hcov y) :=
  (Equivalence.eqvGen_iff (Setoid.ker fun z =>
    partRootOf rounds hcov (partRoundOf rounds hcov z)).iseqv).mp <|
    ((rel_edgePartition_iff_eqvGen _ _ _).mp ((hconglom_rel x y).mp hxy)).mono <| by
      rintro _ _ ⟨f, hf, rfl, rfl⟩
      obtain ⟨k, hfu, hfv⟩ := mem_flatMap_treeEdges_verts hf
      have hr := fun {z} hz => partRootOf_eq_of_inter rounds hcov hstop_prev _ k
        ⟨z, Finset.mem_inter.mpr ⟨partRoundOf_mem rounds hcov z, hz⟩⟩
      exact (hr hfu).trans (hr hfv).symm

/-- Step toward Theorem 5.8 of [PettieRamachandran2002] (#8624), proving the multi-round
dynamic-DJP conglomerate weak-support lifting step of Lemma 3.2 (§3.1, p. 20): if `F_comps[i]` is
an MSF of `rounds[i].compGlobal` for each round `i`, `H_lift` is a subpermutation of `H_rem` whose
contraction along `conglomFn` is an MSF of the contracted `H_rem`, and `F` is an MSF of
`F_comps.flatten ++ H_lift ++ M_C`, then `F` is an MSF of the full input graph `es`. -/
theorem partition_isMinSpanningForest {n nConglom : ℕ}
    {es : List (WeightedEdge n ℕ)} {rounds : List (PartitionRoundWitness n)}
    {H_rem : List (IndexedEdge n)} {conglomFn : Fin n → Fin nConglom}
    {F_comps : List (List (WeightedEdge n ℕ))} {H_lift F : List (WeightedEdge n ℕ)}
    (hperm : (((rounds.flatMap PartitionRoundWitness.compGlobal) ++ H_rem ++
      (rounds.flatMap PartitionRoundWitness.corrEdges)).map IndexedEdge.toWeighted).Perm es)
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts)
    (hconglom_rel : ∀ x y : Fin n, conglomFn x = conglomFn y ↔
      (edgePartition (rounds.flatMap fun r => r.tree.treeEdges)).rel x y = true)
    (hrounds : ∀ i : Fin rounds.length,
      let r := rounds[i.val]'i.isLt
      r.tree.treeEdges.Subperm (r.compGlobal.map IndexedEdge.toWeighted) ∧
      (∀ x ∈ r.verts, x ∈ (Finset.univ.filter fun j : Fin rounds.length =>
          j.val < i.val).biUnion (fun j => (rounds[j.val]'j.isLt).verts) →
        ∃ hpos : 0 < r.tree.numSteps,
          x = r.tree.vOut ⟨r.tree.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩))
    (huncorr_rem : ∀ i : Fin rounds.length, ∀ e ∈ H_rem,
      ¬(e.u ∈ (rounds[i.val]'i.isLt).verts ∧ e.v ∈ (rounds[i.val]'i.isLt).verts) ∧
      ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
        (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
          e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
        (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight)
    (huncorr_tree : ∀ i j : Fin rounds.length, i.val < j.val →
      ∀ e ∈ (rounds[j.val]'j.isLt).tree.treeEdges,
        ∀ s_step : Fin (rounds[i.val]'i.isLt).tree.numSteps,
          (e.u ∈ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val ↔
            e.v ∉ (rounds[i.val]'i.isLt).tree.treeVerts s_step.val) →
          (rounds[i.val]'i.isLt).tree.wPop s_step ≤ e.weight)
    (hF_len : F_comps.length = rounds.length)
    (hF_msf : ∀ i : Fin rounds.length,
      IsMinSpanningForest ((rounds[i.val]'i.isLt).compGlobal.map IndexedEdge.toWeighted)
        (F_comps[i.val]'(by omega)))
    (hHL_sub : H_lift.Subperm (H_rem.map IndexedEdge.toWeighted))
    (hHL_msf : IsMinSpanningForest
      (contractEdgeList conglomFn (H_rem.map IndexedEdge.toWeighted))
      (contractEdgeList conglomFn H_lift))
    (hF : IsMinSpanningForest
      (F_comps.flatten ++ H_lift ++
        (rounds.flatMap PartitionRoundWitness.corrEdges).map IndexedEdge.toWeighted) F) :
    IsMinSpanningForest es F := by
  classical
  let M_C := (rounds.flatMap PartitionRoundWitness.corrEdges).map IndexedEdge.toWeighted
  let B := F_comps.flatten ++ H_lift ++ M_C
  have hcomp_to_B : ∀ (k : Fin rounds.length) (w : ℕ) {a b : Fin n},
      (edgePartition (((rounds[k.val]'k.isLt).compGlobal.map IndexedEdge.toWeighted).filter
        fun f => decide (f.weight ≤ w))).rel a b = true →
      (edgePartition (B.filter fun f => decide (f.weight ≤ w))).rel a b = true := fun k w _ _ h =>
    edgePartition_filter_mono_subperm ((List.sublist_flatten_of_mem (List.getElem_mem _)).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))).subperm le_rfl
      (((isMinSpanningForest_iff_threshold_partition _ _).mp (hF_msf k)).2 w ▸ h)
  have hFC_sub : F_comps.flatten.Subperm
      ((rounds.flatMap PartitionRoundWitness.compGlobal).map IndexedEdge.toWeighted) :=
    map_compGlobal_flatten rounds ▸ flatten_of_forall₂ (List.forall₂_iff_get.mpr
      ⟨by simp [hF_len], fun i _ _ => by simpa using (hF_msf ⟨i, by omega⟩).1.1⟩)
  refine isMinSpanningForest_of_weakSupport es B F
    (((hFC_sub.append hHL_sub).append (.refl M_C)).trans
      (by simpa [List.map_append] using hperm.subperm)) (fun e he => ?_) hF
  rcases by simpa only [List.map_append, List.mem_append] using hperm.symm.subset he with
    (heC | heH) | heM
  · obtain ⟨_, ⟨_, hr, hie⟩, rfl⟩ := by simpa only [List.mem_map, List.mem_flatMap] using heC
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact hcomp_to_B ⟨i, hi⟩ _ (rel_edgePartitionFrom_of_mem _ (by simp [List.mem_map_of_mem hie]))
  · let U := B.filter fun f => decide (f.weight ≤ e.weight)
    let H' := H_lift.filter fun f => decide (f.weight ≤ e.weight)
    have hc_H : (edgePartition (contractEdgeList conglomFn H')).rel (conglomFn e.u)
        (conglomFn e.v) = true := by
      rw [← filter_contractEdgeList,
        ((isMinSpanningForest_iff_threshold_partition _ _).mp hHL_msf).2, filter_contractEdgeList]
      exact rel_edgePartitionFrom_of_mem _ (List.mem_map_of_mem (by simp [heH]))
    have htree_to_U k {a b} h := hcomp_to_B k e.weight
      (edgePartition_mono_subperm ((hrounds k).1.filter _) (u := a) (v := b) h)
    let EndOf (x : Fin n) : Prop :=
      ∃ h ∈ H_rem.map IndexedEdge.toWeighted, h.weight ≤ e.weight ∧ (h.u = x ∨ h.v = x)
    let R x := partRootOf rounds hcov (partRoundOf rounds hcov x)
    have htrace {x} : EndOf x → ∃ z e', (edgePartition U).rel x z = true ∧
        LightBorder e.weight (rounds[(R x).val]'(R x).isLt) z e' := by
      rintro ⟨_, hh, hw, hx⟩
      obtain ⟨ih, hih, rfl⟩ := List.mem_map.mp hh
      have hxk := partRoundOf_mem rounds hcov x
      obtain ⟨hno, hun⟩ := huncorr_rem (partRoundOf rounds hcov x) ih hih
      exact exists_lightBorder_partRootOf hcov (fun i => (hrounds i).2) huncorr_tree htree_to_U _
        ⟨hxk, hw, hx.imp (fun h => ⟨h, fun hv => hno ⟨h.symm ▸ hxk, hv⟩⟩)
          (fun h => ⟨h, fun hu => hno ⟨hu, h.symm ▸ hxk⟩⟩), hun⟩ (partRoundOf_min rounds hcov x)
    refine edgePartition_rel_of_contracted_bridge conglomFn H' U EndOf
      (fun h hhH => let ⟨hi, hd⟩ := List.mem_filter.mp hhH
        ⟨⟨h, hHL_sub.subset hi, of_decide_eq_true hd, .inl rfl⟩,
          ⟨h, hHL_sub.subset hi, of_decide_eq_true hd, .inr rfl⟩,
          List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ hi), hd⟩⟩)
      (fun x y hxy hx hy => by
        obtain ⟨_, _, h₁, b₁⟩ := htrace hx
        obtain ⟨_, _, h₂, b₂⟩ := htrace hy
        rw [show R x = R y from
          partRootOf_conglom_eq hcov hconglom_rel (fun i => (hrounds i).2) hxy] at b₁
        exact (edgePartition U).trans h₁ ((edgePartition U).trans (htree_to_U _
          (edgePartition_filter_mono_subperm (.refl _) (max_le b₁.weight_le b₂.weight_le)
            (DynamicDJPTree.rel_treeEdges_filter_of_border _ b₁.mem b₂.mem _ _
              b₁.border b₂.border b₁.uncorr b₂.uncorr))) ((edgePartition U).symm h₂)))
      ⟨e, heH, le_rfl, .inl rfl⟩ ⟨e, heH, le_rfl, .inr rfl⟩ hc_H
  · exact rel_edgePartitionFrom_of_mem _ (by simp [B, M_C, heM])

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
