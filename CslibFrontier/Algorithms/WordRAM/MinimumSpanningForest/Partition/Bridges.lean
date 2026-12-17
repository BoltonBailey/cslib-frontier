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
    holdsEdges := fun i => by
      rw [hagree (compMetaBase + 3 * i.val + 2) (by omega)]
      have := (hbounds i).1
      exact (h.holdsEdges i).congr fun a _ _ => hagree a (by omega)
    lift_eq := fun i k => by
      rw [hagree (liftMetaBase + i.val) (by omega)]
      have := (hbounds i).2
      exact (hagree _ (by omega)).trans (h.lift_eq i k) }

/-! ## Section 2: Decision-Tree Depth Sum Bridge -/

private def toGlobalEnds {n : ℕ} (r : PartitionRoundWitness n) : Σ e, Fin e → Sym2 (Fin n) :=
  ⟨(r.compGlobal.map IndexedEdge.toWeighted).length,
    edgeEnds (r.compGlobal.map IndexedEdge.toWeighted)⟩

private theorem optDepth_compLocal_eq_global {n : ℕ} (r : PartitionRoundWitness n)
    (hlift_inj : Function.Injective r.lift) :
    optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted)) =
      optDepth (toGlobalEnds r).2 := by
  have hlen : (r.compLocal.map IndexedEdge.toWeighted).length =
      (r.compGlobal.map IndexedEdge.toWeighted).length := by simp
  refine optDepth_reindex _ _ (finCongr hlen) ⟨r.lift, hlift_inj⟩ fun i => ?_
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
      ((rounds[i.val]'i.isLt).verts ∩ (Finset.univ.filter fun j : Fin rounds.length =>
        j.val < i.val).biUnion (fun j => (rounds[j.val]'j.isLt).verts)).card ≤ 1) :
    ∀ t ≤ rounds.length, ValidDecomp ((rounds.take t).reverse.map toGlobalEnds) := by
  intro t ht
  induction t with
  | zero => exact validDecomp_nil
  | succ t ih =>
    have ht_lt : t < rounds.length := ht
    have htake : rounds.take (t + 1) = rounds.take t ++ [rounds[t]'ht_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt]; rfl
    rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      validDecomp_cons]
    refine ⟨?_, ih ht_lt.le⟩
    have hrev : ∀ q ∈ (rounds.take t).reverse,
        ∃ j : Fin rounds.length, j.val < t ∧ q = rounds[j.val]'j.isLt := fun q hq => by
      obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem (List.mem_reverse.mp hq)
      have hj_lt : j < t := lt_of_lt_of_le hj (by simp)
      exact ⟨⟨j, hj_lt.trans ht_lt⟩, hj_lt, by simpa [List.getElem_take] using hqj.symm⟩
    have hsub2 : compVertsList ((rounds.take t).reverse.map toGlobalEnds) ⊆ prevVerts rounds t :=
      fun x hx => by
        obtain ⟨q, hq_rev, hxq⟩ := compVertsList_subset_rounds _ (fun q hq =>
          let ⟨j, _, hj⟩ := hrev q hq
          hj ▸ (hrounds j).1) x hx
        obtain ⟨j, hj, rfl⟩ := hrev q hq_rev
        exact mem_prevVerts.mpr ⟨j, hj, hxq⟩
    exact (Finset.card_le_card (Finset.inter_subset_inter
      (compVerts_toGlobalEnds_subset _ (hrounds ⟨t, ht_lt⟩).1) hsub2)).trans (hrounds ⟨t, ht_lt⟩).2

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
    let m2 := edgeCountList (rest.map fun ys => (⟨ys.length, edgeEnds ys⟩ :
      Σ e, Fin e → Sym2 (Fin n)))
    have hlen : xs.length + rest.flatten.length = (xs ++ rest.flatten).length := by simp
    let σ := (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) σ_r)).trans
      (finSumFinEquiv.trans (finCongr hlen))
    refine ⟨σ, fun i => ?_⟩
    rcases Nat.lt_or_ge i.val xs.length with hi | hi
    · let j : Fin xs.length := ⟨i.val, hi⟩
      have hj : Fin.castAdd m2 j = i := Fin.ext rfl
      have hsum : finSumFinEquiv.symm (Fin.castAdd m2 j) = .inl j :=
        finSumFinEquiv.symm_apply_apply (.inl j)
      rw [← hj]
      change edgeUnion (edgeEnds xs) _ (Fin.castAdd m2 j) = _
      rw [edgeUnion_castAdd]
      simp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hsum, Sum.map_inl, Equiv.refl_apply,
        finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
        List.getElem_append_left j.isLt, edgeEnds]
    · let j : Fin m2 := ⟨i.val - xs.length, Nat.sub_lt_left_of_lt_add hi i.isLt⟩
      have hj : Fin.natAdd xs.length j = i := Fin.ext (Nat.add_sub_cancel' hi)
      have hsum : finSumFinEquiv.symm (Fin.natAdd xs.length j) = .inr j :=
        finSumFinEquiv.symm_apply_apply (.inr j)
      rw [← hj]
      change edgeUnion (edgeEnds xs) _ (Fin.natAdd xs.length j) = _
      rw [edgeUnion_natAdd]
      simpa only [σ, Equiv.trans_apply, Equiv.sumCongr_apply, hsum, Sum.map_inr,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
        List.getElem_append_right (Nat.le_add_right xs.length _),
        Nat.add_sub_cancel_left] using hσ_r j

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
        (hsimp'.2 (a₁ := ⟨i.val, by simpa only [List.length_map] using i.isLt⟩)
          (a₂ := ⟨j.val, by simpa only [List.length_map] using j.isLt⟩) hij))
  let endsFlat := L.flatten.map fun e : WeightedEdge n ℕ => s(e.u, e.v)
  have hnd_flat : endsFlat.Nodup := (List.subperm_map _ hsub).nodup hnd_es
  rw [isSimple_iff]
  refine ⟨fun i => ?_, fun i₁ i₂ hij => ?_⟩
  · obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hsub.subset (List.getElem_mem (σ i).isLt))
    rw [hσ i, ← hje]
    exact hsimp'.1 ⟨j, hj⟩
  · rw [hσ i₁, hσ i₂] at hij
    exact σ.injective (Fin.ext (congrArg (Fin.val : Fin endsFlat.length → ℕ)
      (List.nodup_iff_injective_getElem.mp hnd_flat
        (a₁ := ⟨(σ i₁).val, by simpa only [endsFlat, List.length_map] using (σ i₁).isLt⟩)
        (a₂ := ⟨(σ i₂).val, by simpa only [endsFlat, List.length_map] using (σ i₂).isLt⟩)
        (by simpa only [endsFlat, List.getElem_map] using hij))))

private theorem map_compGlobal_flatten {n : ℕ} (qs : List (PartitionRoundWitness n)) :
    (qs.map fun r => r.compGlobal.map IndexedEdge.toWeighted).flatten =
      (qs.flatMap PartitionRoundWitness.compGlobal).map IndexedEdge.toWeighted := by
  rw [List.flatMap_def, List.map_flatten, List.map_map]; rfl

private theorem sum_compGlobal_length {n : ℕ} (qs : List (PartitionRoundWitness n)) :
    ((qs.map toGlobalEnds).map Sigma.fst).sum =
      (qs.map fun r => r.compGlobal.map IndexedEdge.toWeighted).flatten.length := by
  rw [List.length_flatten, List.map_map, List.map_map]; rfl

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
  have hV : ValidDecomp Cs := by
    simpa [Cs] using validDecomp_rounds_take_reverse rounds
      (fun i => ⟨(hrounds i).2.1, (hrounds i).2.2⟩) rounds.length le_rfl
  have hsub_es : ((rounds.reverse.map fun r =>
      r.compGlobal.map IndexedEdge.toWeighted).flatten).Subperm
      (es.map IndexedEdge.toWeighted) :=
    map_compGlobal_flatten rounds.reverse ▸ List.subperm_map _
      (((List.reverse_perm _).flatMap fun _ _ => List.Perm.refl _).subperm.trans hsub)
  have hCs_eq : Cs = (rounds.reverse.map fun r =>
      r.compGlobal.map IndexedEdge.toWeighted).map fun xs =>
      (⟨xs.length, edgeEnds xs⟩ : Σ e, Fin e → Sym2 (Fin n)) := by
    simp [Cs, List.map_map, Function.comp_def, toGlobalEnds]
  have hsum_loc : (rounds.map fun r =>
      optDepth (edgeEnds (r.compLocal.map IndexedEdge.toWeighted))).sum =
      (Cs.map fun c => optDepth c.2).sum := by
    have heq_r : rounds.map (fun r => optDepth (edgeEnds
        (r.compLocal.map IndexedEdge.toWeighted))) =
        rounds.map (fun r => optDepth (toGlobalEnds r).2) :=
      List.map_congr_left fun r hr =>
        let ⟨i, hi, hri⟩ := List.getElem_of_mem hr
        hri ▸ optDepth_compLocal_eq_global _ (hrounds ⟨i, hi⟩).1
    rw [heq_r]
    exact (((List.reverse_perm rounds).symm.map _).sum_eq).trans
      (by simp [Cs, List.map_map, Function.comp_def])
  exact hsum_loc ▸ sum_optDepth_le_optDepthMN Cs hV
    (hCs_eq ▸ edgeUnionList_isSimple_of_subperm _ _ hsub_es hsimp)
    ((sum_compGlobal_length rounds.reverse).trans_le (by simpa using hsub_es.length_le))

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
      obtain ⟨s, _, hends⟩ := hstep
      have he_mem : r.tree.edge s ∈ r.tree.treeEdges :=
        List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
      have hrel_s := rel_edgePartitionFrom_of_mem (Partition.discrete n) he_mem
      dsimp only [DynamicDJPTree.ends] at hends
      rcases Sym2.eq_iff.mp hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (edgePartition _).trans ih hrel_s
      · exact (edgePartition _).trans ih ((edgePartition _).symm hrel_s)
  have hsub : r.tree.treeEdges.Subperm (rounds.flatMap fun q => q.tree.treeEdges) := by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hr
    simp only [List.flatMap_append, List.flatMap_cons]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm
  exact ((hconglom_rel x r.tree.root).mpr
    ((edgePartition _).symm (edgePartition_mono_subperm hsub hrel_r)))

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
    exact ⟨fun hx hnz => (Classical.em (P y)).elim (fun hy => ih2.1 hy hnz) (ih1.1 hx),
      fun hz hnx => (Classical.em (P y)).elim (fun hy => ih1.2 hy hnx) (ih2.2 hz)⟩
  | rel a b hab =>
    exact ⟨fun ha hnb => ⟨a, b, hab, .inl ⟨ha, hnb⟩⟩, fun hb hna => ⟨a, b, hab, .inr ⟨hb, hna⟩⟩⟩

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
  let S : Fin n_a → Finset (Fin n) := fun y => Finset.univ.filter (conglomFn · = lift_a y)
  have hdisj : ((Finset.univ : Finset (Fin n_a)) : Set (Fin n_a)).PairwiseDisjoint S :=
    fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun x hx1 hx2 =>
      hne (hlift_inj ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
  have hsum_le : ∑ y : Fin n_a, (S y).card ≤ n := by
    rw [← Finset.card_biUnion hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ ((Finset.univ : Finset (Fin n_a)).biUnion S)
  refine ((show n_a * maxsize = ∑ _ : Fin n_a, maxsize by simp).trans_le
    (Finset.sum_le_sum fun y _ => ?_)).trans hsum_le
  let c := lift_a y
  let V_comp : Fin rounds.length → Finset (Fin n) := fun i => (rounds[i.val]'i.isLt).verts
  let I_c : Finset (Fin rounds.length) := Finset.univ.filter fun i =>
    conglomFn (rounds[i.val]'i.isLt).tree.root = c
  have hclosed : ∀ i ∈ I_c, ∀ j : Fin rounds.length, (V_comp i ∩ V_comp j).Nonempty → j ∈ I_c := by
    intro i hi j ⟨z, hz⟩
    rw [Finset.mem_inter] at hz; rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _,
      (verts_conglom_eq hconglom_rel (List.getElem_mem j.isLt) hz.2).symm.trans
        ((verts_conglom_eq hconglom_rel (List.getElem_mem i.isLt) hz.1).trans hi.2)⟩
  have hI_conn : ∀ J : Finset (Fin rounds.length), J.Nonempty → J ⊂ I_c →
      ∃ a ∈ J, ∃ b ∈ I_c \ J, (V_comp a ∩ V_comp b).Nonempty := by
    intro J ⟨a₀, ha₀⟩ hJ_sub
    obtain ⟨b₀, hb₀⟩ := Finset.sdiff_nonempty.mpr fun h => hJ_sub.not_subset h
    have hrel := (rel_edgePartition_iff_eqvGen _ _ _).mp ((hconglom_rel _ _).mp
      ((Finset.mem_filter.mp (hJ_sub.1 ha₀)).2.trans
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb₀).1).2.symm))
    let U_J : Finset (Fin n) := J.biUnion V_comp
    have ha₀_mem : (rounds[a₀.val]'a₀.isLt).tree.root ∈ U_J :=
      Finset.mem_biUnion.mpr ⟨a₀, ha₀, (rounds[a₀.val]'a₀.isLt).root_mem_verts⟩
    have hb₀_mem : (rounds[b₀.val]'b₀.isLt).tree.root ∈ V_comp b₀ :=
      (rounds[b₀.val]'b₀.isLt).root_mem_verts
    by_cases hb_in : (rounds[b₀.val]'b₀.isLt).tree.root ∈ U_J
    · obtain ⟨a, haJ, hba⟩ := Finset.mem_biUnion.mp hb_in
      exact ⟨a, haJ, b₀, hb₀, _, Finset.mem_inter.mpr ⟨hba, hb₀_mem⟩⟩
    · obtain ⟨_, _, ⟨f, hf, rfl, rfl⟩, hcross⟩ :=
        eqvGen_cross_edge (P := (· ∈ U_J)) hrel ha₀_mem hb_in
      obtain ⟨q, hq, hfq⟩ := List.mem_flatMap.mp hf
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      obtain ⟨s_step, _, hfs⟩ := List.mem_map.mp hfq
      have hmem_e := (rounds[k]'hk).tree.mem_treeVerts_of_edge s_step
      have step : ∀ {p₁ p₂ : Fin n}, p₁ ∈ V_comp ⟨k, hk⟩ → p₂ ∈ V_comp ⟨k, hk⟩ → p₁ ∈ U_J →
          p₂ ∉ U_J → ∃ a ∈ J, ∃ b ∈ I_c \ J, (V_comp a ∩ V_comp b).Nonempty := by
        intro p₁ p₂ hp₁ hp₂ hp₁U hp₂nU
        obtain ⟨a, haJ, hpa⟩ := Finset.mem_biUnion.mp hp₁U
        have hinter : (V_comp a ∩ V_comp ⟨k, hk⟩).Nonempty := ⟨_, Finset.mem_inter.mpr ⟨hpa, hp₁⟩⟩
        exact ⟨a, haJ, ⟨k, hk⟩, Finset.mem_sdiff.mpr ⟨hclosed a (hJ_sub.1 haJ) ⟨k, hk⟩ hinter,
          fun hkJ => hp₂nU (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, hkJ, hp₂⟩)⟩, hinter⟩
      have hfu : f.u ∈ V_comp ⟨k, hk⟩ := hfs ▸ mem_djpVerts_mono _ _ s_step.isLt hmem_e.1
      have hfv : f.v ∈ V_comp ⟨k, hk⟩ := hfs ▸ mem_djpVerts_mono _ _ s_step.isLt hmem_e.2
      exact hcross.elim (fun h => step hfu hfv h.1 h.2) fun h => step hfv hfu h.1 h.2
  obtain ⟨e_act, he_act, hact_eq⟩ := hactive y
  obtain ⟨x_act, hx_end, hx_act_c⟩ : ∃ x_act, (x_act = e_act.u ∨ x_act = e_act.v) ∧
      conglomFn x_act = c :=
    hact_eq.elim (fun h => ⟨e_act.u, .inl rfl, h⟩) fun h => ⟨e_act.v, .inr rfl, h⟩
  obtain ⟨r_act, hr_act, hxr_act⟩ := hcov x_act
  obtain ⟨i_act, hi_act, rfl⟩ := List.getElem_of_mem hr_act
  have hi_act_mem : (⟨i_act, hi_act⟩ : Fin rounds.length) ∈ I_c := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (verts_conglom_eq hconglom_rel hr_act hxr_act).symm.trans hx_act_c⟩
  have hlem := maxsize_le_card_biUnion_of_stop V_comp
    (fun i => (hstop i).imp_right fun h => h.imp_right fun ⟨h3, _⟩ ⟨i', hne, hi'⟩ => h3 i' hne hi')
    I_c ⟨_, hi_act_mem⟩ hclosed hI_conn
  have hsub_Sc : I_c.biUnion V_comp ⊆ S y := fun x hx =>
    let ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (verts_conglom_eq hconglom_rel (List.getElem_mem i.isLt) hxi).trans
        (Finset.mem_filter.mp hi).2⟩
  refine (?_ : maxsize ≤ (I_c.biUnion V_comp).card).trans (Finset.card_le_card hsub_Sc)
  rcases hlem with hbig | ⟨hcard1, i₀, hi₀, hiso⟩
  · exact hbig
  · rcases hstop i₀ with h1 | ⟨j, hj_lt, hj_int⟩ | ⟨_, hno_rem⟩
    · exact h1.trans (Finset.card_le_card (Finset.subset_biUnion_of_mem V_comp hi₀))
    · exact absurd ⟨j, fun h => by subst h; exact Nat.lt_irrefl _ hj_lt, hj_int⟩ hiso
    · have hx_i0 : x_act ∈ (rounds[i₀.val]'i₀.isLt).verts :=
        (Finset.card_le_one.mp hcard1.le ⟨i_act, hi_act⟩ hi_act_mem i₀ hi₀) ▸ hxr_act
      have hno := hno_rem e_act he_act
      exact (hx_end.elim (fun h => hno.1 (h ▸ hx_i0)) (fun h => hno.2 (h ▸ hx_i0))).elim

/-! ## Section 4: Weak-Support MSF Lifting Bridge -/

private theorem edgePartition_mono_subset {n : ℕ} {A B : List (WeightedEdge n ℕ)}
    (hsub : ∀ e ∈ A, e ∈ B) {u v : Fin n} (h : (edgePartition A).rel u v = true) :
    (edgePartition B).rel u v = true := by
  rw [rel_edgePartition_iff_eqvGen] at h ⊢
  exact h.mono fun _ _ ⟨e, he, h1, h2⟩ => ⟨e, hsub e he, h1, h2⟩

private theorem mem_djpVerts_last {n : ℕ} (D : DynamicDJPTree n) (hpos : 0 < D.numSteps)
    {z : Fin n} (hz : z ∈ D.treeVerts D.numSteps)
    (hne : z ≠ D.vOut ⟨D.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩) :
    z ∈ D.treeVerts (D.numSteps - 1) := by
  have h : z ∈ djpVerts D.root D.vOut ((D.numSteps - 1) + 1) := by rwa [Nat.sub_add_cancel hpos]
  simp only [djpVerts, Nat.sub_lt hpos Nat.one_pos, ↓reduceDIte, Finset.mem_insert] at h
  exact h.resolve_left hne

private theorem djpVerts_truncate {n : ℕ} (D : DynamicDJPTree n) (k : ℕ) (hk : k ≤ D.numSteps) :
    ∀ m ≤ k, djpVerts D.root (fun s : Fin k => D.vOut ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩) m =
      djpVerts D.root D.vOut m
  | 0, _ => rfl
  | m + 1, hm => by
    have hmk : m < k := hm
    simp only [djpVerts, hmk, lt_of_lt_of_le hmk hk, ↓reduceDIte, djpVerts_truncate D k hk m hmk.le]

private def truncateDJP {n : ℕ} (D : DynamicDJPTree n) (k : ℕ) (hk : k ≤ D.numSteps) :
    DynamicDJPTree n where
  numSteps := k
  root := D.root
  edge s := D.edge ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  wPop s := D.wPop ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  vIn s := D.vIn ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  vOut s := D.vOut ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  edge_weight_le_wPop s := D.edge_weight_le_wPop ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  ends_match s := D.ends_match ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  vIn_mem s :=
    (djpVerts_truncate D k hk s.val (Nat.le_of_lt s.isLt)).symm ▸
      D.vIn_mem ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  vOut_not_mem s :=
    (djpVerts_truncate D k hk s.val (Nat.le_of_lt s.isLt)).symm ▸
      D.vOut_not_mem ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩
  djp_future s s' hlt hcross :=
    D.djp_future ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩ ⟨s'.val, Nat.lt_of_lt_of_le s'.isLt hk⟩
      hlt (djpVerts_truncate D k hk s.val (Nat.le_of_lt s.isLt) ▸ hcross)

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

/-- A vertex `z` of the tree before step `s`, carrying a border edge `e` of that prefix tree which
`D` does not corrupt, is joined to the vertex `vOut s` added at step `s` by tree edges of weight
at most `w ≥ max e.weight (D.wPop s)`: apply the border path property to the prefix tree with the
border edges `e` (at `z`) and the step-`s` edge (at `vIn s`), then take the step-`s` edge. -/
private theorem rel_vOut_of_border {n : ℕ} (D : DynamicDJPTree n) (s : Fin D.numSteps)
    {z : Fin n} {e : WeightedEdge n ℕ} {w : ℕ} (hz : z ∈ D.treeVerts s.val)
    (hcut : IsBorderEdge (D.treeVerts s.val) z e) (hun : DJPUncorrupted D e)
    (hew : e.weight ≤ w) (hw : D.wPop s ≤ w) :
    (edgePartition (D.treeEdges.filter fun f => decide (f.weight ≤ w))).rel z (D.vOut s) =
      true := by
  let D' := truncateDJP D s.val s.isLt.le
  have hV : ∀ m ≤ s.val, D'.treeVerts m = D.treeVerts m := djpVerts_truncate D _ s.isLt.le
  have hV' : D'.treeVerts D'.numSteps = D.treeVerts s.val := hV _ le_rfl
  have h21 := D'.rel_treeEdges_filter_of_border (x := z) (y := D.vIn s)
    (by rw [hV']; exact hz) (by rw [hV']; exact D.vIn_mem s) e
    ⟨(D.edge s).u, (D.edge s).v, D.wPop s⟩ (by rw [hV']; exact hcut)
    (by rw [hV']; exact (isBorderEdge_edge D s).1 (D.vOut_not_mem s))
    (fun t ht => by rw [hV _ t.isLt.le] at ht; exact hun ⟨t.val, lt_trans t.isLt s.isLt⟩ ht)
    (fun t ht => by
      rw [hV _ t.isLt.le] at ht; exact D.djp_future ⟨t.val, lt_trans t.isLt s.isLt⟩ s t.isLt ht)
  have hpre : (edgePartition (D.treeEdges.filter fun f => decide (f.weight ≤ w))).rel z
      (D.vIn s) = true := by
    refine edgePartition_mono_subset (fun f hf => ?_) h21
    rw [List.mem_filter, decide_eq_true_eq] at hf ⊢
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf.1
    exact ⟨List.mem_map.mpr ⟨⟨t.val, lt_trans t.isLt s.isLt⟩, List.mem_finRange _, rfl⟩,
      hf.2.trans (max_le hew hw)⟩
  have hs : (edgePartition (D.treeEdges.filter fun f => decide (f.weight ≤ w))).rel
      (D.edge s).u (D.edge s).v = true :=
    rel_edgePartitionFrom_of_mem (Partition.discrete n) (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨s, List.mem_finRange _, rfl⟩,
        decide_eq_true ((D.edge_weight_le_wPop s).trans hw)⟩)
  refine (edgePartition _).trans hpre ?_
  rcases D.ends_match s with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · rwa [hu, hv] at hs
  · rw [hu, hv] at hs; exact (edgePartition _).symm hs

private theorem exists_round_of_mem {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) (z : Fin n) :
    ∃ i : ℕ, ∃ hi : i < rounds.length, z ∈ (rounds[i]'hi).verts := by
  obtain ⟨r, hr, hzr⟩ := hcov z
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  exact ⟨i, hi, hzr⟩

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

/-- A vertex of `prevVerts rounds k` first appears in a round before `k`. -/
private theorem partRoundOf_lt {n : ℕ} (rounds : List (PartitionRoundWitness n))
    (hcov : ∀ x : Fin n, ∃ r ∈ rounds, x ∈ r.verts) {k : ℕ} {z : Fin n}
    (hz : z ∈ prevVerts rounds k) : (partRoundOf rounds hcov z).val < k := by
  obtain ⟨j, hj, hzj⟩ := mem_prevVerts.mp hz
  by_contra hge
  exact partRoundOf_min rounds hcov z j (lt_of_lt_of_le hj (not_lt.mp hge)) hzj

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

/-- Tracing a light border vertex to its root round: if tree edges of weight at most `w` of every
round join vertices in `U`, then a light border vertex `z` of round `k` that first appears in
round `k` is joined in `U` to a light border vertex of the root round `partRootOf rounds hcov k`.
If round `k` meets earlier rounds, it meets them in its last-added vertex `v`; `z` reaches `v`
inside round `k` (`rel_vOut_of_border`), and the last step's edge makes `v` a light border vertex
of the round where `v` first appears. -/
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
  by_cases hne : (prevVerts rounds k.val ∩ (rounds[k.val]'k.isLt).verts).Nonempty
  · obtain ⟨hprev, hvk⟩ := Finset.mem_inter.mp hne.choose_spec
    obtain ⟨hpos, hv_eq⟩ := hstop_prev k _ hvk hprev
    let D := (rounds[k.val]'k.isLt).tree
    let s : Fin D.numSteps := ⟨D.numSteps - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hsub : D.treeVerts s.val ⊆ (rounds[k.val]'k.isLt).verts := fun y hy =>
      mem_djpVerts_mono _ _ s.isLt.le hy
    have hz : z ∈ D.treeVerts s.val := mem_djpVerts_last D hpos hb.mem fun h => by
      obtain ⟨j, hj, hzj⟩ := mem_prevVerts.mp hprev
      exact hmin j hj (by rwa [h, ← hv_eq])
    have hw : D.wPop s ≤ w :=
      (hb.uncorr s (isBorderEdge_cross hz hsub hb.border)).trans hb.weight_le
    have hrel : (edgePartition U).rel z hne.choose = true := by
      rw [hv_eq]
      exact hU k (rel_vOut_of_border D s hz (isBorderEdge_mono hsub hb.border) hb.uncorr
        hb.weight_le hw)
    let k' := partRoundOf rounds hcov hne.choose
    have hk' : k'.val < k.val := partRoundOf_lt rounds hcov hprev
    have hvIn : D.vIn s ∉ (rounds[k'.val]'k'.isLt).verts := fun hmem => by
      obtain ⟨_, heq⟩ := hstop_prev k _ (hsub (D.vIn_mem s)) (mem_prevVerts.mpr ⟨k', hk', hmem⟩)
      exact D.vOut_not_mem s (heq ▸ D.vIn_mem s)
    obtain ⟨z₀, e₀, h₀, hb₀⟩ := exists_lightBorder_partRootOf hcov hstop_prev huncorr_tree hU k'
      ⟨partRoundOf_mem rounds hcov _, (D.edge_weight_le_wPop s).trans hw,
        hv_eq ▸ (isBorderEdge_edge D s).2 hvIn,
        huncorr_tree k' k hk' _ (List.mem_map.mpr ⟨s, List.mem_finRange _, rfl⟩)⟩
      (partRoundOf_min rounds hcov _)
    rw [partRootOf]; simp only [hne, ↓reduceDIte]
    exact ⟨z₀, e₀, (edgePartition U).trans hrel h₀, hb₀⟩
  · rw [partRootOf]; simp only [hne, ↓reduceDIte]
    exact ⟨z, e, (edgePartition U).refl z, hb⟩
termination_by k.val
decreasing_by exact hk'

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
  let C_all := (rounds.flatMap PartitionRoundWitness.compGlobal).map IndexedEdge.toWeighted
  let M_C := (rounds.flatMap PartitionRoundWitness.corrEdges).map IndexedEdge.toWeighted
  let H_edges := H_rem.map IndexedEdge.toWeighted
  let B := F_comps.flatten ++ H_lift ++ M_C
  have hC_flat : (rounds.map fun r => r.compGlobal.map IndexedEdge.toWeighted).flatten = C_all :=
    map_compGlobal_flatten rounds
  have hFC_sub : F_comps.flatten.Subperm C_all := by
    rw [← hC_flat]
    exact List.Subperm.flatten_of_forall₂ (List.forall₂_iff_get.mpr ⟨by simp [hF_len],
      fun i hi₁ hi₂ => by simpa using (hF_msf ⟨i, by omega⟩).1.1⟩)
  have hsub_base : B.Subperm es := by
    refine ((hFC_sub.append hHL_sub).append (.refl M_C)).trans (List.Perm.subperm ?_)
    simpa only [List.map_append] using hperm
  -- Each component MSF carries its component's threshold connectivity into `B`.
  have hcomp_to_B : ∀ (k : Fin rounds.length) (w : ℕ) {a b : Fin n},
      (edgePartition (((rounds[k.val]'k.isLt).compGlobal.map IndexedEdge.toWeighted).filter
        fun f => decide (f.weight ≤ w))).rel a b = true →
      (edgePartition (B.filter fun f => decide (f.weight ≤ w))).rel a b = true := by
    intro k w a b h
    rw [← ((isMinSpanningForest_iff_threshold_partition _ _).mp (hF_msf k)).2 w] at h
    exact edgePartition_filter_mono_subperm
      ((List.sublist_flatten_of_mem (List.getElem_mem _)).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))).subperm le_rfl h
  refine isMinSpanningForest_of_weakSupport es B F hsub_base (fun e he => ?_) hF
  have hmem := hperm.symm.subset he
  simp only [List.map_append, List.mem_append] at hmem
  rcases hmem with (heC | heH) | heM
  · obtain ⟨ie, hie, rfl⟩ := List.mem_map.mp heC
    obtain ⟨r, hr, hie⟩ := List.mem_flatMap.mp hie
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact hcomp_to_B ⟨i, hi⟩ _ (rel_edgePartitionFrom_of_mem (Partition.discrete n)
      (List.mem_filter.mpr ⟨List.mem_map_of_mem hie, decide_eq_true le_rfl⟩))
  · let w := e.weight
    let U := B.filter fun f => decide (f.weight ≤ w)
    let H' := H_lift.filter fun f => decide (f.weight ≤ w)
    have hc_H : (edgePartition (contractEdgeList conglomFn H')).rel
        (conglomFn e.u) (conglomFn e.v) = true := by
      rw [← filter_contractEdgeList,
        ((isMinSpanningForest_iff_threshold_partition _ _).mp hHL_msf).2 w, filter_contractEdgeList]
      exact rel_edgePartitionFrom_of_mem (Partition.discrete nConglom)
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨heH, decide_eq_true le_rfl⟩))
    have hstop_prev := fun i => (hrounds i).2
    -- Every vertex of round `k` has the root round of `k`; hence so does its conglomerate.
    have hroot : ∀ (k : Fin rounds.length) (x : Fin n), x ∈ (rounds[k.val]'k.isLt).verts →
        partRootOf rounds hcov (partRoundOf rounds hcov x) = partRootOf rounds hcov k :=
      fun k x hx => partRootOf_eq_of_inter rounds hcov hstop_prev _ k
        ⟨x, Finset.mem_inter.mpr ⟨partRoundOf_mem rounds hcov x, hx⟩⟩
    have hroot_conglom : ∀ x y : Fin n, conglomFn x = conglomFn y →
        partRootOf rounds hcov (partRoundOf rounds hcov x) =
          partRootOf rounds hcov (partRoundOf rounds hcov y) := by
      intro x y hxy
      refine (Equivalence.eqvGen_iff (Setoid.ker fun x =>
        partRootOf rounds hcov (partRoundOf rounds hcov x)).iseqv).mp
        (((rel_edgePartition_iff_eqvGen _ _ _).mp ((hconglom_rel x y).mp hxy)).mono ?_)
      rintro _ _ ⟨f, hf, rfl, rfl⟩
      obtain ⟨q, hq, hfq⟩ := List.mem_flatMap.mp hf
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hfq
      have hends := (rounds[k]'hk).tree.mem_treeVerts_of_edge s
      exact (hroot ⟨k, hk⟩ _ (mem_djpVerts_mono _ _ s.isLt hends.1)).trans
        (hroot ⟨k, hk⟩ _ (mem_djpVerts_mono _ _ s.isLt hends.2)).symm
    have htree_to_U : ∀ (k : Fin rounds.length) {a b : Fin n},
        (edgePartition ((rounds[k.val]'k.isLt).tree.treeEdges.filter
          fun f => decide (f.weight ≤ w))).rel a b = true → (edgePartition U).rel a b = true :=
      fun k _ _ h => hcomp_to_B k w (edgePartition_mono_subperm ((hrounds k).1.filter _) h)
    let EndOf (x : Fin n) : Prop := ∃ h ∈ H_edges, h.weight ≤ w ∧ (h.u = x ∨ h.v = x)
    -- An endpoint `x` of a light edge of `H_edges` is a light border vertex of its first round,
    -- so it is joined in `U` to a light border vertex of that round's root round.
    have htrace : ∀ {x : Fin n}, EndOf x → ∃ z e, (edgePartition U).rel x z = true ∧
        LightBorder w (rounds[(partRootOf rounds hcov (partRoundOf rounds hcov x)).val]'
          (partRootOf rounds hcov (partRoundOf rounds hcov x)).isLt) z e := by
      rintro x ⟨h, hh, hw, hx⟩
      obtain ⟨ih, hih, rfl⟩ := List.mem_map.mp hh
      have hxk := partRoundOf_mem rounds hcov x
      obtain ⟨hno, hun⟩ := huncorr_rem _ ih hih
      refine exists_lightBorder_partRootOf hcov hstop_prev huncorr_tree htree_to_U _
        ⟨hxk, hw, ?_, hun⟩ (partRoundOf_min rounds hcov x)
      rcases hx with rfl | rfl
      · exact .inl ⟨rfl, fun hv => hno ⟨hxk, hv⟩⟩
      · exact .inr ⟨rfl, fun hu => hno ⟨hu, hxk⟩⟩
    -- Two such endpoints in one conglomerate reach light border vertices of the same root round,
    -- which the border path property joins.
    have hbridge : ∀ x y : Fin n, conglomFn x = conglomFn y → EndOf x → EndOf y →
        (edgePartition U).rel x y = true := by
      intro x y hxy hx hy
      obtain ⟨z₁, e₁, hrel₁, hb₁⟩ := htrace hx
      obtain ⟨z₂, e₂, hrel₂, hb₂⟩ := htrace hy
      rw [hroot_conglom x y hxy] at hb₁
      have h21 := DynamicDJPTree.rel_treeEdges_filter_of_border _ hb₁.mem hb₂.mem e₁ e₂
        hb₁.border hb₂.border hb₁.uncorr hb₂.uncorr
      exact (edgePartition U).trans hrel₁ ((edgePartition U).trans (htree_to_U _
        (edgePartition_filter_mono_subperm (.refl _) (max_le hb₁.weight_le hb₂.weight_le) h21))
        ((edgePartition U).symm hrel₂))
    refine edgePartition_rel_of_contracted_bridge conglomFn H' U EndOf (fun h hhH => ?_) hbridge
      ⟨e, heH, le_rfl, .inl rfl⟩ ⟨e, heH, le_rfl, .inr rfl⟩ hc_H
    obtain ⟨hh_in, hh_dec⟩ := List.mem_filter.mp hhH
    have hh_edge : h ∈ H_edges := hHL_sub.subset hh_in
    have hh_w : h.weight ≤ w := of_decide_eq_true hh_dec
    exact ⟨⟨h, hh_edge, hh_w, .inl rfl⟩, ⟨h, hh_edge, hh_w, .inr rfl⟩,
      List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ hh_in), hh_dec⟩⟩
  · exact rel_edgePartitionFrom_of_mem (Partition.discrete n)
      (List.mem_filter.mpr ⟨List.mem_append_right _ heM, decide_eq_true le_rfl⟩)

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
