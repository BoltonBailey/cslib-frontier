/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Kruskal.Basic
public import CslibFrontier.Foundations.Combinatorics.Multigraph.MinimumSpanningForest
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Threshold-Rank MSF Characterization and Contraction Preservation

Threshold-rank and contraction infrastructure toward Theorem 5.8 of [PettieRamachandran2002]
(#8624). Bridges `Cslib.Algorithms.Lean.Kruskal` (`WeightedEdge n ℕ`, `edgePartition`,
`IsMinSpanningForest`) with `Cslib.Multigraph` (`Joins`, `msf`, `isAcyclic_msf`,
`isSpanningForest_msf`, `joins_msf_lt_iff`), proves the threshold-rank characterization of
`IsMinSpanningForest` over `ℕ` weights (handling arbitrary duplicate edge weights), defines
`WeaklySupported` (the `WeightedEdge`-list / `edgePartition` counterpart of
`Cslib.Multigraph.Supported` from [KhannaPuttermanSong2026], Sections 1.2 and 3.1, generalized to
allow equal-weight substitutions), and proves weak-support filtering and contraction preservation
(`exists_extend_isMinSpanningForest_of_cutStep`, `isMinSpanningForest_append_of_contract`).

## Main definitions

* `Cslib.Query.MinimumSpanningForest.edgeEnds`: view `es : List (WeightedEdge n ℕ)` as a
  multigraph `Fin es.length → Sym2 (Fin n)`.
* `Cslib.Query.MinimumSpanningForest.edgeWeight`: injective lexicographic edge weights in `ℕ ×ₗ ℕ`.
* `Cslib.Query.MinimumSpanningForest.msfEdges`: edge list extracted from `Cslib.Multigraph.msf`.
* `Cslib.Query.MinimumSpanningForest.WeaklySupported`: `WeightedEdge`-list counterpart of
  `Cslib.Multigraph.Supported` ([KhannaPuttermanSong2026], Sections 1.2 and 3.1) allowing
  equal-weight substitutions.
* `Cslib.Query.MinimumSpanningForest.contractEdge`,
  `Cslib.Query.MinimumSpanningForest.contractEdgeList`: graph contraction along `Fin n → Fin n'`.

## Main results

* `Cslib.Query.MinimumSpanningForest.isMinSpanningForest_iff_threshold_partition`: threshold-rank
  characterization of `Kruskal.IsMinSpanningForest`.
* `Cslib.Query.MinimumSpanningForest.isMinSpanningForest_of_weakSupport`: `WeaklySupported`
  preservation for `Kruskal.IsMinSpanningForest`.
* `Cslib.Query.MinimumSpanningForest.exists_extend_isMinSpanningForest_of_cutStep`,
  `Cslib.Query.MinimumSpanningForest.isMinSpanningForest_append_of_contract`: contraction
  correctness for cut steps and contraction rounds.
* `Cslib.Query.MinimumSpanningForest.isAcyclic_cons_iff`,
  `Cslib.Query.MinimumSpanningForest.edgePartition_contractEdgeList_rel_inj`,
  `Cslib.Query.MinimumSpanningForest.edgePartition_contractEdgeList_rel_of_not_mem`,
  `Cslib.Query.MinimumSpanningForest.isAcyclic_contractEdgeList_iff_of_injective`,
  `Cslib.Query.MinimumSpanningForest.isAcyclic_length_le_finset_sub_one`: step and injective
  contraction acyclicity lemmas.
-/

public section

namespace Cslib.Query.MinimumSpanningForest

open Cslib.DataStructure DisjointSet
open Cslib.Algorithms.Lean.Kruskal

/-! ## Multigraph Bridge via `Cslib.Multigraph` and Lexicographic Weights -/

/-- Edge endpoint map of a `WeightedEdge n ℕ` list as a multigraph
`Fin es.length → Sym2 (Fin n)`. -/
@[expose] def edgeEnds {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    Fin es.length → Sym2 (Fin n) :=
  fun i => s(es[i.val].u, es[i.val].v)

/-- Injective lexicographic weight `(weight, index)` breaking ties by list position. -/
@[expose] def edgeWeight {n : ℕ} (es : List (WeightedEdge n ℕ)) (i : Fin es.length) :
    ℕ ×ₗ ℕ :=
  toLex (es[i.val].weight, i.val)

theorem edgeWeight_injective {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    Function.Injective (edgeWeight es) := fun _ _ h =>
  Fin.ext (congrArg (fun p : ℕ ×ₗ ℕ => (ofLex p).2) h)

private def edgeWeightPrefer {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i₀ i : Fin es.length) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (es[i.val].weight, toLex (if i = i₀ then 0 else 1, i.val))

private theorem edgeWeightPrefer_injective {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i₀ : Fin es.length) : Function.Injective (edgeWeightPrefer es i₀) := fun _ _ h =>
  Fin.ext (congrArg (fun p : ℕ ×ₗ (ℕ ×ₗ ℕ) => (ofLex (ofLex p).2).2) h)

private theorem edgeWeightPrefer_lt_self_iff {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i₀ f : Fin es.length) :
    edgeWeightPrefer es i₀ f < edgeWeightPrefer es i₀ i₀ ↔
      es[f.val].weight < es[i₀.val].weight := by
  simp only [edgeWeightPrefer, Prod.Lex.lt_iff, ofLex_toLex, ↓reduceIte]
  refine ⟨fun h => ?_, .inl⟩
  rcases h with h | ⟨_, h | ⟨h1, h2⟩⟩
  · exact h
  · split_ifs at h <;> omega
  · split_ifs at h1 with hf
    exact absurd h2 (hf ▸ Nat.lt_irrefl _)

theorem rel_edgePartition_map_iff_joins {n : ℕ} (es : List (WeightedEdge n ℕ))
    (S : Finset (Fin es.length)) (u v : Fin n) :
    (edgePartition (S.toList.map fun i => es[i.val])).rel u v = true ↔
      Cslib.Multigraph.Joins (edgeEnds es) (S : Set (Fin es.length)) u v := by
  rw [rel_edgePartition_iff_eqvGen]
  refine ⟨fun h => Cslib.Multigraph.Joins.equivalence.eqvGen_iff.mp (h.mono ?_), fun h => ?_⟩
  · rintro _ _ ⟨e, he, rfl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact Cslib.Multigraph.Joins.of_mem (Finset.mem_toList.mp hi) rfl
  · induction h with
    | refl => exact .refl _
    | @tail b c _ hstep ih =>
      obtain ⟨i, hiS, hbc⟩ := hstep
      have him : es[i.val] ∈ S.toList.map fun k => es[k.val] :=
        List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiS, rfl⟩
      rcases Sym2.eq_iff.mp hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ih.trans _ _ _ (.rel _ _ ⟨es[i.val], him, h1.symm, h2.symm⟩)
      · exact ih.trans _ _ _ (.symm _ _ (.rel _ _ ⟨es[i.val], him, h1.symm, h2.symm⟩))

/-- `e :: L` is acyclic iff `e`'s endpoints lie in distinct components of `L` and `L` is
acyclic. -/
theorem isAcyclic_cons_iff {n : ℕ} {W : Type} (e : WeightedEdge n W)
    (L : List (WeightedEdge n W)) :
    IsAcyclic (e :: L) ↔ (edgePartition L).rel e.u e.v = false ∧ IsAcyclic L := by
  rw [Perm.isAcyclic_iff (by simpa using (List.perm_append_singleton e L).symm : (e :: L).Perm _),
    isAcyclic_iff, isAcyclic_iff, edgePartition, edgePartitionFrom_append, edgePartitionFrom_cons,
    edgePartitionFrom_nil, List.length_append, List.length_singleton]
  change ((edgePartition L).merge e.u e.v).numComponents + (L.length + 1) = n ↔
    (edgePartition L).rel e.u e.v = false ∧ (edgePartition L).numComponents + L.length = n
  cases hrel : (edgePartition L).rel e.u e.v
  · have := Partition.numComponents_merge_of_not_rel hrel
    simp only [true_and]
    omega
  · rw [Partition.merge_of_rel hrel]
    have hle := numComponents_le_edgePartitionFrom_add_length (Partition.discrete n) L
    rw [Partition.numComponents_discrete] at hle
    change n ≤ (edgePartition L).numComponents + L.length at hle
    simp only [Bool.true_eq_false, false_and, iff_false]
    omega

/-- MSF edge list extracted from `Cslib.Multigraph.msf` under weight function `w`. -/
@[expose] noncomputable def msfEdges {n : ℕ} {W : Type} [LinearOrder W]
    (es : List (WeightedEdge n ℕ)) (w : Fin es.length → W) : List (WeightedEdge n ℕ) :=
  (Cslib.Multigraph.msf (edgeEnds es) w Finset.univ).toList.map fun i => es[i.val]

theorem msfEdges_subperm {n : ℕ} {W : Type} [LinearOrder W]
    (es : List (WeightedEdge n ℕ)) (w : Fin es.length → W) :
    (msfEdges es w).Subperm es := by
  obtain ⟨s, hp, hs⟩ := List.subperm_iff.mp
    (List.subperm_of_subset (Finset.nodup_toList _) fun i _ => List.mem_finRange i)
  have hm := List.subperm_iff.mpr ⟨s.map fun i => es[i.val], hp.map _, hs.map _⟩
  rwa [List.map_getElem_finRange] at hm

private theorem kruskalIsAcyclic_of_multigraph {n : ℕ} (es : List (WeightedEdge n ℕ))
    (M : Finset (Fin es.length))
    (hM : Cslib.Multigraph.IsAcyclic (edgeEnds es) (M : Set (Fin es.length))) :
    IsAcyclic (M.toList.map fun i => es[i.val]) := by
  classical
  induction M using Finset.induction with
  | empty => simp [isAcyclic_nil]
  | @insert i M hi ih =>
    have hperm : ((insert i M).toList.map fun k => es[k.val]).Perm
        (es[i.val] :: M.toList.map fun k => es[k.val]) :=
      (Finset.toList_insert hi).map _
    rw [Perm.isAcyclic_iff hperm, isAcyclic_cons_iff]
    refine ⟨Bool.eq_false_iff.mpr fun hrel => ?_, ih (hM.mono fun _ => Finset.mem_insert_of_mem)⟩
    have hset : ((insert i M : Finset (Fin es.length)) : Set (Fin es.length)) \ {i} = M := by
      simp [Finset.coe_insert, Set.insert_sdiff_self_of_notMem hi]
    exact (Cslib.Multigraph.isAcyclic_iff.mp hM) i (Finset.mem_insert_self i M)
      es[i.val].u es[i.val].v rfl (hset ▸ (rel_edgePartition_map_iff_joins es M _ _).mp hrel)

theorem msfEdges_isAcyclic {n : ℕ} {W : Type} [LinearOrder W]
    (es : List (WeightedEdge n ℕ)) (w : Fin es.length → W) (hw : Function.Injective w) :
    IsAcyclic (msfEdges es w) :=
  kruskalIsAcyclic_of_multigraph es _ (Cslib.Multigraph.isAcyclic_msf w hw)

theorem msfEdges_isSpanningForest {n : ℕ} {W : Type} [LinearOrder W]
    (es : List (WeightedEdge n ℕ)) (w : Fin es.length → W) (hw : Function.Injective w) :
    IsSpanningForest es (msfEdges es w) := by
  have hsf := Cslib.Multigraph.isSpanningForest_msf (ends := edgeEnds es) w (S := Finset.univ) hw
  refine ⟨msfEdges_subperm es w, kruskalIsAcyclic_of_multigraph es _ hsf.isAcyclic, ?_⟩
  have heq_es : ((Finset.univ : Finset (Fin es.length)).toList.map fun i => es[i.val]).Perm es := by
    have hm := (List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList Finset.univ)
      (List.nodup_finRange _) (Finset.ext fun _ => by simp)).map fun i : Fin es.length => es[i.val]
    rwa [List.map_getElem_finRange] at hm
  ext u v
  rw [Bool.eq_iff_iff, ← Perm.edgePartition_eq heq_es, rel_edgePartition_map_iff_joins,
    msfEdges, rel_edgePartition_map_iff_joins]
  exact ⟨fun h => h.mono (by simp), fun h => h.of_forall fun e _ a b hab =>
    (hsf.joins e (Finset.mem_univ e) a b hab).mono (by simp)⟩

theorem msfEdges_threshold_partition {n : ℕ} {W : Type} [LinearOrder W]
    (es : List (WeightedEdge n ℕ)) (w : Fin es.length → W)
    (hcut : ∀ t : ℕ, ∃ k : W, ∀ i : Fin es.length, w i < k ↔ es[i.val].weight ≤ t) (t : ℕ) :
    edgePartition ((msfEdges es w).filter fun e => decide (e.weight ≤ t)) =
      edgePartition (es.filter fun e => decide (e.weight ≤ t)) := by
  classical
  obtain ⟨k, hk⟩ := hcut t
  let M := Cslib.Multigraph.msf (edgeEnds es) w Finset.univ
  have hperm (S : Finset (Fin es.length)) (L : List (Fin es.length)) (hnd : L.Nodup)
      (hS : ∀ i, i ∈ L ↔ i ∈ S) :
      ((L.map fun i => es[i.val]).filter fun e => decide (e.weight ≤ t)).Perm
        ((S.filter fun i => decide (es[i.val].weight ≤ t)).toList.map fun i => es[i.val]) := by
    rw [List.filter_map]
    exact (List.perm_of_nodup_nodup_toFinset_eq (hnd.filter _) (Finset.nodup_toList _)
      (Finset.ext fun i => by simp [hS])).map _
  ext u v
  rw [Bool.eq_iff_iff, msfEdges,
    Perm.edgePartition_eq (hperm M M.toList (Finset.nodup_toList _) fun _ => Finset.mem_toList)]
  conv_rhs => rw [← List.map_getElem_finRange es]
  rw [Perm.edgePartition_eq (hperm Finset.univ (List.finRange _) (List.nodup_finRange _)
      fun _ => by simp),
    rel_edgePartition_map_iff_joins, rel_edgePartition_map_iff_joins]
  have hset (S : Finset (Fin es.length)) :
      ((S.filter fun i => decide (es[i.val].weight ≤ t) : Finset _) : Set _) =
        {f | f ∈ S ∧ w f < k} := Set.ext fun _ => by simp [hk]
  rw [hset M, hset Finset.univ]
  exact Cslib.Multigraph.joins_msf_lt_iff w

/-! ## Threshold-Rank Characterization and Weak Support -/

/-- Edge `e` is weakly supported by `G_b` if `e.u` and `e.v` are connected in `G_b` using only
edges of weight at most `e.weight`. This is the `WeightedEdge`-list / `edgePartition`
counterpart of `Cslib.Multigraph.Supported` ([KhannaPuttermanSong2026], Sections 1.2 and 3.1)
generalized to permit equal-weight substitutions (`f.weight ≤ e.weight`). -/
@[expose] def WeaklySupported {n : ℕ} (G_b : List (WeightedEdge n ℕ))
    (e : WeightedEdge n ℕ) : Prop :=
  (edgePartition (G_b.filter fun f => decide (f.weight ≤ e.weight))).rel e.u e.v = true

private theorem numComponents_edgePartitionFrom_le {n : ℕ} (p : Partition n)
    (es : List (WeightedEdge n ℕ)) :
    (edgePartitionFrom p es).numComponents ≤ p.numComponents := by
  induction es generalizing p with
  | nil => exact le_rfl
  | cons e es ih =>
    rw [edgePartitionFrom_cons]
    have := ih (p.merge e.u e.v)
    cases hrel : p.rel e.u e.v
    · have := Partition.numComponents_merge_of_not_rel hrel
      omega
    · have := Partition.numComponents_merge_of_rel hrel
      omega

private theorem edgePartitionFrom_eq_self_of_forall {n : ℕ}
    (F₁ F₂ : List (WeightedEdge n ℕ))
    (hconn : ∀ e ∈ F₂, (edgePartition F₁).rel e.u e.v = true) :
    edgePartitionFrom (edgePartition F₁) F₂ = edgePartition F₁ := by
  induction F₂ with
  | nil => rfl
  | cons e rest ih =>
    rw [edgePartitionFrom_cons, Partition.merge_of_rel (hconn e List.mem_cons_self)]
    exact ih fun f hf => hconn f (List.mem_cons_of_mem _ hf)

theorem edgePartition_mono_subperm {n : ℕ} {F G : List (WeightedEdge n ℕ)} (hsub : F.Subperm G)
    {u v : Fin n} (hrel : (edgePartition F).rel u v = true) :
    (edgePartition G).rel u v = true := by
  rw [rel_edgePartition_iff_eqvGen] at hrel ⊢
  exact hrel.mono fun _ _ ⟨e, he, h⟩ => ⟨e, hsub.subset he, h⟩

private theorem edgePartitionFrom_subperm_eq {n : ℕ} {F G : List (WeightedEdge n ℕ)}
    (hsub : F.Subperm G) :
    edgePartitionFrom (edgePartition F) G = edgePartition G := by
  ext u v
  rw [Bool.eq_iff_iff, rel_edgePartitionFrom_iff_eqvGen, rel_edgePartition_iff_eqvGen]
  refine ⟨Relation.eqvGen_le (fun a b hab => ?_) _ _, fun h => h.mono fun _ _ => .inr⟩
  rcases hab with hF | heG
  · exact (rel_edgePartition_iff_eqvGen G a b).mp (edgePartition_mono_subperm hsub hF)
  · exact .rel _ _ heG

private theorem numComponents_edgePartition_subperm_ge {n : ℕ} {F G : List (WeightedEdge n ℕ)}
    (hsub : F.Subperm G) :
    (edgePartition G).numComponents ≤ (edgePartition F).numComponents := by
  rw [← edgePartitionFrom_subperm_eq hsub]
  exact numComponents_edgePartitionFrom_le (edgePartition F) G

private theorem edgePartition_eq_of_subperm_of_numComponents_eq {n : ℕ}
    {F G : List (WeightedEdge n ℕ)} (hsub : F.Subperm G)
    (hc : (edgePartition F).numComponents = (edgePartition G).numComponents) :
    edgePartition F = edgePartition G := by
  rw [← edgePartitionFrom_subperm_eq hsub]
  symm
  suffices ∀ (p : Partition n) (L : List (WeightedEdge n ℕ)),
      (edgePartitionFrom p L).numComponents = p.numComponents → edgePartitionFrom p L = p from
    this (edgePartition F) G (by rw [edgePartitionFrom_subperm_eq hsub, hc])
  intro p L
  induction L generalizing p with
  | nil => exact fun _ => rfl
  | cons x xs ihx =>
    intro hx
    rw [edgePartitionFrom_cons] at hx ⊢
    cases hrel : p.rel x.u x.v
    · have := Partition.numComponents_merge_of_not_rel hrel
      have := numComponents_edgePartitionFrom_le (p.merge x.u x.v) xs
      omega
    · rw [Partition.merge_of_rel hrel] at hx ⊢
      exact ihx p hx

theorem isAcyclic_sublist {n : ℕ} {F G : List (WeightedEdge n ℕ)} (hsub : F.Sublist G)
    (hG : IsAcyclic G) : IsAcyclic F := by
  obtain ⟨K, hK⟩ := hsub.exists_perm_append
  have ha := (isAcyclic_iff _).mp ((Perm.isAcyclic_iff hK.symm).mpr hG)
  rw [edgePartition, edgePartitionFrom_append, List.length_append] at ha
  have hnc := numComponents_le_edgePartitionFrom_add_length (edgePartition F) K
  have hup := Partition.numComponents_discrete n ▸
    numComponents_le_edgePartitionFrom_add_length (Partition.discrete n) F
  rw [edgePartition] at hnc
  rw [isAcyclic_iff, edgePartition]
  omega

theorem isAcyclic_subperm {n : ℕ} {F G : List (WeightedEdge n ℕ)} (hsub : F.Subperm G)
    (hG : IsAcyclic G) : IsAcyclic F := by
  obtain ⟨G', hperm, hsl⟩ := List.subperm_iff.mp hsub
  exact isAcyclic_sublist hsl ((Perm.isAcyclic_iff hperm).mpr hG)

private theorem layer_cake_totalWeight {n : ℕ} (W : ℕ) (L : List (WeightedEdge n ℕ))
    (hW : ∀ e ∈ L, e.weight < W) :
    totalWeight L = ∑ t ∈ Finset.range W,
      (L.length - (L.filter fun e => decide (e.weight ≤ t)).length) := by
  induction L with
  | nil => simp [totalWeight]
  | cons e L ih =>
    have heW : e.weight < W := hW e List.mem_cons_self
    rw [totalWeight_cons, ih fun f hf => hW f (List.mem_cons_of_mem _ hf),
      show (∑ t ∈ Finset.range W,
          ((e :: L).length - ((e :: L).filter fun f => decide (f.weight ≤ t)).length)) =
          (∑ t ∈ Finset.range W, if e.weight ≤ t then 0 else 1) +
            ∑ t ∈ Finset.range W, (L.length - (L.filter fun f => decide (f.weight ≤ t)).length) by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have := List.length_filter_le (fun f : WeightedEdge n ℕ => decide (f.weight ≤ t)) L
        by_cases hwt : e.weight ≤ t
        · simp [hwt]
        · simp only [hwt, ↓reduceIte, List.filter_cons, decide_false, Bool.false_eq_true,
            List.length_cons]
          omega,
      Finset.sum_ite, Finset.sum_const_zero, zero_add,
      show (Finset.range W).filter (fun t => ¬e.weight ≤ t) = Finset.range e.weight from
        Finset.ext fun t => by simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp

private theorem weight_le_totalWeight_of_mem {n : ℕ} {es : List (WeightedEdge n ℕ)}
    {e : WeightedEdge n ℕ} (he : e ∈ es) : e.weight ≤ totalWeight es :=
  List.le_sum_of_mem (List.mem_map_of_mem he)

private theorem isAcyclic_filter_numComponents {n : ℕ} {F : List (WeightedEdge n ℕ)}
    (hF : IsAcyclic F) (t : ℕ) :
    (edgePartition (F.filter fun e => decide (e.weight ≤ t))).numComponents +
      (F.filter fun e => decide (e.weight ≤ t)).length = n :=
  (isAcyclic_iff _).mp (isAcyclic_sublist List.filter_sublist hF)

private theorem filter_length_le_of_threshold {n : ℕ} {es U G' : List (WeightedEdge n ℕ)}
    (hU_sf : IsSpanningForest es U) (hG' : IsSpanningForest es G')
    (hU_thresh : ∀ t : ℕ,
      edgePartition (U.filter fun e => decide (e.weight ≤ t)) =
        edgePartition (es.filter fun e => decide (e.weight ≤ t))) (t : ℕ) :
    (G'.filter fun e => decide (e.weight ≤ t)).length ≤
      (U.filter fun e => decide (e.weight ≤ t)).length := by
  have hGt_sub : (G'.filter fun e => decide (e.weight ≤ t)).Subperm
      (es.filter fun e => decide (e.weight ≤ t)) := hG'.1.filter _
  have hGt_ac := isAcyclic_filter_numComponents hG'.2.1 t
  have hUt_ac := isAcyclic_filter_numComponents hU_sf.2.1 t
  have hnc := numComponents_edgePartition_subperm_ge hGt_sub
  rw [← hU_thresh t] at hnc
  omega

private theorem isMinSpanningForest_of_threshold {n : ℕ} (es U : List (WeightedEdge n ℕ))
    (hU_sf : IsSpanningForest es U)
    (hU_thresh : ∀ t : ℕ,
      edgePartition (U.filter fun e => decide (e.weight ≤ t)) =
        edgePartition (es.filter fun e => decide (e.weight ≤ t))) :
    IsMinSpanningForest es U := by
  refine ⟨hU_sf, fun G' hG' => ?_⟩
  let W := totalWeight es + 1
  rw [layer_cake_totalWeight W U fun e he => Nat.lt_add_one_iff.mpr
      (weight_le_totalWeight_of_mem (hU_sf.1.subset he)),
    layer_cake_totalWeight W G' fun e he => Nat.lt_add_one_iff.mpr
      (weight_le_totalWeight_of_mem (hG'.1.subset he))]
  refine Finset.sum_le_sum fun t _ => ?_
  have := hG'.length_eq hU_sf
  have := filter_length_le_of_threshold hU_sf hG' hU_thresh t
  omega

private theorem edgeWeight_cut {n : ℕ} (es : List (WeightedEdge n ℕ)) (t : ℕ) :
    ∃ k : ℕ ×ₗ ℕ, ∀ i : Fin es.length, edgeWeight es i < k ↔ es[i.val].weight ≤ t :=
  ⟨toLex (t + 1, 0), fun i => by
    dsimp only [edgeWeight]
    rw [Prod.Lex.lt_iff]
    simp only [ofLex_toLex]
    omega⟩

private theorem filter_eq_self_of_subperm_totalWeight {n : ℕ} {F G : List (WeightedEdge n ℕ)}
    (hsub : F.Subperm G) {t : ℕ} (ht : totalWeight G ≤ t) :
    F.filter (fun e => decide (e.weight ≤ t)) = F := by
  rw [List.filter_eq_self]
  intro e he
  have := weight_le_totalWeight_of_mem (hsub.subset he)
  exact decide_eq_true (by omega)

/-- Threshold-rank characterization of `Kruskal.IsMinSpanningForest` over `ℕ` weights (handles
arbitrary equal edge weights via `layer_cake_totalWeight`). -/
theorem isMinSpanningForest_iff_threshold_partition {n : ℕ} (es F : List (WeightedEdge n ℕ)) :
    IsMinSpanningForest es F ↔
      IsSpanningForest es F ∧ ∀ t : ℕ,
        edgePartition (F.filter fun e => decide (e.weight ≤ t)) =
          edgePartition (es.filter fun e => decide (e.weight ≤ t)) := by
  set U := msfEdges es (edgeWeight es)
  have hU_sf : IsSpanningForest es U :=
    msfEdges_isSpanningForest es (edgeWeight es) (edgeWeight_injective es)
  have hU_thresh := msfEdges_threshold_partition es (edgeWeight es) (edgeWeight_cut es)
  let W := totalWeight es + 1
  refine ⟨fun hF => ⟨hF.1, fun t => ?_⟩, fun ⟨hF_sf, hF_thresh⟩ =>
    isMinSpanningForest_of_threshold es F hF_sf hF_thresh⟩
  by_cases htW : t < W
  · have hlen_eq : F.length = U.length := hF.1.length_eq hU_sf
    have htw := hF.2 U hU_sf
    rw [layer_cake_totalWeight W F fun e he => Nat.lt_succ_of_le
        (weight_le_totalWeight_of_mem (hF.1.1.subset he)),
      layer_cake_totalWeight W U fun e he => Nat.lt_succ_of_le
        (weight_le_totalWeight_of_mem (hU_sf.1.subset he))] at htw
    have hpt : ∀ s ∈ Finset.range W,
        U.length - (U.filter fun e => decide (e.weight ≤ s)).length ≤
          F.length - (F.filter fun e => decide (e.weight ≤ s)).length := fun s _ => by
      have := filter_length_le_of_threshold hU_sf hF.1 hU_thresh s
      omega
    have heq_t := (Finset.sum_eq_sum_iff_of_le hpt).mp
      (le_antisymm (Finset.sum_le_sum hpt) htw) t (Finset.mem_range.mpr htW)
    have := List.length_filter_le (fun e : WeightedEdge n ℕ => decide (e.weight ≤ t)) U
    have := filter_length_le_of_threshold hU_sf hF.1 hU_thresh t
    have := isAcyclic_filter_numComponents hF.1.2.1 t
    have := isAcyclic_filter_numComponents hU_sf.2.1 t
    exact edgePartition_eq_of_subperm_of_numComponents_eq (hF.1.1.filter _) <| by
      dsimp only [U] at *
      rw [← hU_thresh t]
      omega
  · have ht_le : totalWeight es ≤ t := Nat.le_of_succ_le (Nat.not_lt.mp htW)
    rw [filter_eq_self_of_subperm_totalWeight hF.1.1 ht_le,
      filter_eq_self_of_subperm_totalWeight (.refl es) ht_le, hF.1.2.2]

theorem weaklySupported_mono_subperm {n : ℕ} {G₁ G₂ : List (WeightedEdge n ℕ)}
    (hsub : G₁.Subperm G₂) {e : WeightedEdge n ℕ}
    (hws : WeaklySupported G₁ e) : WeaklySupported G₂ e :=
  edgePartition_mono_subperm (hsub.filter _) hws

private theorem filter_sublist_of_imp {α : Type*} (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) (xs : List α) :
    (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p x
    · cases q x <;> simp [ih, List.Sublist.cons]
    · simp only [hpq x hp, ↓reduceIte]
      exact List.Sublist.cons_cons x ih

/-- Monotonicity of threshold `edgePartition` connectivity in both the edge list (`F.Subperm G`)
and the weight threshold (`t₁ ≤ t₂`). -/
theorem edgePartition_filter_mono_subperm {n : ℕ} {F G : List (WeightedEdge n ℕ)}
    (hsub : F.Subperm G) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {u v : Fin n}
    (hrel : (edgePartition (F.filter fun e => decide (e.weight ≤ t₁))).rel u v = true) :
    (edgePartition (G.filter fun e => decide (e.weight ≤ t₂))).rel u v = true :=
  edgePartition_mono_subperm
    ((filter_sublist_of_imp _ _ (fun g hg => by
      simp only [decide_eq_true_eq] at hg ⊢; omega) F).subperm.trans (hsub.filter _))
    hrel

private theorem rel_edgePartitionFrom_mono_init {n : ℕ} (p : Partition n)
    (L : List (WeightedEdge n ℕ)) {u v : Fin n} (h : (edgePartition L).rel u v = true) :
    (edgePartitionFrom p L).rel u v = true := by
  rw [rel_edgePartition_iff_eqvGen] at h
  rw [rel_edgePartitionFrom_iff_eqvGen]
  exact h.mono fun _ _ => .inr

private theorem edgePartitionFrom_filter_eq_of_weakSupport {n : ℕ}
    (A B : List (WeightedEdge n ℕ)) (hAB : ∀ f ∈ A, WeaklySupported B f) (t : ℕ) :
    edgePartitionFrom (edgePartition (B.filter fun g => decide (g.weight ≤ t)))
      (A.filter fun f => decide (f.weight ≤ t)) =
      edgePartition (B.filter fun g => decide (g.weight ≤ t)) := by
  refine edgePartitionFrom_eq_self_of_forall _ _ fun f hf => ?_
  rw [List.mem_filter, decide_eq_true_eq] at hf
  exact edgePartition_filter_mono_subperm (List.Subperm.refl _) hf.2 (hAB f hf.1)

theorem weaklySupported_trans {n : ℕ} (A B : List (WeightedEdge n ℕ))
    (hAB : ∀ f ∈ A, WeaklySupported B f) {e : WeightedEdge n ℕ}
    (he : WeaklySupported A e) : WeaklySupported B e := by
  dsimp only [WeaklySupported] at he ⊢
  rw [← edgePartitionFrom_filter_eq_of_weakSupport A B hAB e.weight]
  exact rel_edgePartitionFrom_mono_init _ _ he

theorem isMinSpanningForest_of_weakSupport {n : ℕ} (G G_b F : List (WeightedEdge n ℕ))
    (hsub : G_b.Subperm G) (hws : ∀ e ∈ G, WeaklySupported G_b e)
    (hF : IsMinSpanningForest G_b F) : IsMinSpanningForest G F := by
  have hF_thresh := (isMinSpanningForest_iff_threshold_partition G_b F).mp hF
  have hF_G_thresh : ∀ t : ℕ,
      edgePartition (F.filter fun e => decide (e.weight ≤ t)) =
        edgePartition (G.filter fun e => decide (e.weight ≤ t)) := fun t => by
    rw [hF_thresh.2 t, ← edgePartitionFrom_subperm_eq (hsub.filter _),
      edgePartitionFrom_filter_eq_of_weakSupport G G_b hws t]
  have hFG_part : edgePartition F = edgePartition G := by
    simpa only [filter_eq_self_of_subperm_totalWeight (hF.1.1.trans hsub) le_rfl,
      filter_eq_self_of_subperm_totalWeight (.refl G) le_rfl] using hF_G_thresh (totalWeight G)
  exact (isMinSpanningForest_iff_threshold_partition G F).mpr
    ⟨⟨hF.1.1.trans hsub, hF.1.2.1, hFG_part⟩, hF_G_thresh⟩

/-! ## Graph Contraction and Cut-Step Extension -/

/-- Remap a weighted edge's endpoints along a vertex contraction map `c : Fin n → Fin n'`. -/
@[expose] def contractEdge {n n' : ℕ} (c : Fin n → Fin n')
    (e : WeightedEdge n ℕ) : WeightedEdge n' ℕ :=
  ⟨c e.u, c e.v, e.weight⟩

/-- Remap every edge in `es` along a vertex contraction map `c : Fin n → Fin n'`. -/
@[expose] def contractEdgeList {n n' : ℕ} (c : Fin n → Fin n')
    (es : List (WeightedEdge n ℕ)) : List (WeightedEdge n' ℕ) :=
  es.map (contractEdge c)

theorem totalWeight_contractEdgeList {n n' : ℕ} (c : Fin n → Fin n')
    (es : List (WeightedEdge n ℕ)) :
    totalWeight (contractEdgeList c es) = totalWeight es := by
  dsimp only [totalWeight, contractEdgeList]
  rw [List.map_map]
  rfl

/-- Lifts `edgePartition` relatedness across a contracted edge list `contractEdgeList c H'` into
any partition `Q` whenever every edge in `H'` has `EndOf` endpoints related in `Q` and `hbridge`
relates `EndOf` vertices in the same `c`-fiber inside `Q`. -/
theorem partition_rel_of_contracted_bridge {n n' : ℕ}
    (c : Fin n → Fin n') (H' : List (WeightedEdge n ℕ)) (Q : Partition n)
    (EndOf : Fin n → Prop)
    (hH' : ∀ h ∈ H', EndOf h.u ∧ EndOf h.v ∧ Q.rel h.u h.v = true)
    (hbridge : ∀ x y : Fin n, c x = c y → EndOf x → EndOf y → Q.rel x y = true)
    {u v : Fin n} (hu : EndOf u) (hv : EndOf v)
    (hc : (edgePartition (contractEdgeList c H')).rel (c u) (c v) = true) :
    Q.rel u v = true := by
  let R : Fin n' → Fin n' → Prop := fun x' y' =>
    x' = y' ∨ ∃ a b : Fin n, c a = x' ∧ c b = y' ∧ EndOf a ∧ EndOf b ∧ Q.rel a b = true
  have hR_eqv : Equivalence R :=
    ⟨fun _ => .inl rfl,
     fun h => h.imp Eq.symm fun ⟨a, b, ha, hb, oa, ob, hab⟩ => ⟨b, a, hb, ha, ob, oa, Q.symm hab⟩,
     fun h1 h2 => by
       rcases h1 with rfl | ⟨a, y₁, ha, hy₁, oa, oy₁, h1⟩
       · exact h2
       · rcases h2 with rfl | ⟨y₂, b, hy₂, hb, oy₂, ob, h2⟩
         · exact .inr ⟨a, y₁, ha, hy₁, oa, oy₁, h1⟩
         · exact .inr ⟨a, b, ha, hb, oa, ob,
             Q.trans h1 (Q.trans (hbridge y₁ y₂ (hy₁.trans hy₂.symm) oy₁ oy₂) h2)⟩⟩
  have hrel : R (c u) (c v) := hR_eqv.eqvGen_iff.mp <|
    ((rel_edgePartition_iff_eqvGen _ _ _).mp hc).mono <| by
      rintro _ _ ⟨_, hf, rfl, rfl⟩
      obtain ⟨h, hhH, rfl⟩ := List.mem_map.mp hf
      obtain ⟨hhu, hhv, hhQ⟩ := hH' h hhH
      exact .inr ⟨h.u, h.v, rfl, rfl, hhu, hhv, hhQ⟩
  rcases hrel with heq | ⟨a, b, ha, hb, oa, ob, hab⟩
  · exact hbridge u v heq hu hv
  · exact Q.trans (hbridge u a ha.symm hu oa) (Q.trans hab (hbridge b v hb ob hv))

private theorem edgePartitionFrom_contract_rel {n n' : ℕ} (p : Partition n) (c : Fin n → Fin n')
    (hc : ∀ x y : Fin n, c x = c y ↔ p.rel x y = true) (M : List (WeightedEdge n ℕ))
    (u v : Fin n) :
    (edgePartition (contractEdgeList c M)).rel (c u) (c v) = true ↔
      (edgePartitionFrom p M).rel u v = true := by
  refine ⟨partition_rel_of_contracted_bridge c M (edgePartitionFrom p M) (fun _ => True)
      (fun h hh => ⟨trivial, trivial,
        (rel_edgePartitionFrom_iff_eqvGen p M _ _).mpr (.rel _ _ (.inr ⟨h, hh, rfl, rfl⟩))⟩)
      (fun x y hxy _ _ =>
        (rel_edgePartitionFrom_iff_eqvGen p M x y).mpr (.rel _ _ (.inl ((hc x y).mp hxy))))
      trivial trivial, fun h => ?_⟩
  rw [rel_edgePartitionFrom_iff_eqvGen] at h
  refine ((edgePartition (contractEdgeList c M)).toSetoid.iseqv.comap c).eqvGen_iff.mp
    (h.mono fun a b hab => ?_)
  rcases hab with hp | ⟨e, heM, rfl, rfl⟩
  · rw [Function.onFun, (hc _ _).mpr hp]
  · exact rel_edgePartitionFrom_of_mem (Partition.discrete n')
      (List.mem_map_of_mem (f := contractEdge c) heM)

private theorem numComponents_contract_eq {n n' : ℕ} (p : Partition n) (c : Fin n → Fin n')
    (hc : ∀ x y : Fin n, c x = c y ↔ p.rel x y = true)
    (hsurj : Function.Surjective c) (M : List (WeightedEdge n ℕ)) :
    (edgePartition (contractEdgeList c M)).numComponents =
      (edgePartitionFrom p M).numComponents := by
  have himg_eq : ∀ x : Fin n,
      ((edgePartitionFrom p M).classOf x).image c =
        (edgePartition (contractEdgeList c M)).classOf (c x) := fun x => by
    ext y'
    obtain ⟨y, rfl⟩ := hsurj y'
    simp only [Finset.mem_image, Partition.classOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨z, hxz, hzy⟩ => (edgePartitionFrom_contract_rel p c hc M x y).mpr
        ((edgePartitionFrom p M).trans hxz ((rel_edgePartitionFrom_iff_eqvGen p M z y).mpr
          (.rel _ _ (.inl ((hc _ _).mp hzy))))),
      fun hrel' => ⟨y, (edgePartitionFrom_contract_rel p c hc M x y).mp hrel', rfl⟩⟩
  symm
  refine Finset.card_bij (fun C _ => C.image c)
    (fun C hC => let ⟨x, _, hx⟩ := Finset.mem_image.mp hC
      hx ▸ himg_eq x ▸ (edgePartition (contractEdgeList c M)).classOf_mem_components (c x))
    (fun C₁ hC₁ C₂ hC₂ heq => by
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hC₂
      rw [himg_eq x₁, himg_eq x₂, Partition.classOf_eq_iff] at heq
      exact Partition.classOf_eq_iff.mpr ((edgePartitionFrom_contract_rel p c hc M x₁ x₂).mp heq))
    fun C' hC' => by
      obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hC'
      obtain ⟨x, rfl⟩ := hsurj x'
      exact ⟨(edgePartitionFrom p M).classOf x, (edgePartitionFrom p M).classOf_mem_components x,
        himg_eq x⟩

private theorem isMinSpanningForest_of_perm {n : ℕ} {es F₁ F₂ : List (WeightedEdge n ℕ)}
    (hperm : F₁.Perm F₂) (h₂ : IsMinSpanningForest es F₂) : IsMinSpanningForest es F₁ :=
  ⟨⟨hperm.subperm.trans h₂.1.1, (Perm.isAcyclic_iff hperm).mpr h₂.1.2.1,
    (Perm.edgePartition_eq hperm).trans h₂.1.2.2⟩,
    fun G' hG' => Perm.totalWeight_eq hperm ▸ h₂.2 G' hG'⟩

theorem exists_extend_isMinSpanningForest_of_cutStep {n : ℕ}
    (es : List (WeightedEdge n ℕ)) (e : WeightedEdge n ℕ) (he : e ∈ es)
    (A : Finset (Fin n)) (hcut : e.u ∈ A ↔ e.v ∉ A)
    (hmin : ∀ f ∈ es, (f.u ∈ A ↔ f.v ∉ A) → e.weight ≤ f.weight) :
    ∃ F_ext : List (WeightedEdge n ℕ), IsMinSpanningForest es (e :: F_ext) := by
  obtain ⟨k, hk, he_i₀⟩ := List.mem_iff_getElem.mp he
  let i₀ : Fin es.length := ⟨k, hk⟩
  let w := edgeWeightPrefer es i₀
  have hcut_w : ∀ t : ℕ, ∃ m : ℕ ×ₗ (ℕ ×ₗ ℕ), ∀ i : Fin es.length,
      w i < m ↔ es[i.val].weight ≤ t := fun t =>
    ⟨toLex (t + 1, toLex (0, 0)), fun i => by
      simp [w, edgeWeightPrefer, Prod.Lex.lt_iff]⟩
  let U := msfEdges es w
  have hU_msf : IsMinSpanningForest es U := isMinSpanningForest_of_threshold es U
    (msfEdges_isSpanningForest es w (edgeWeightPrefer_injective es i₀))
    (msfEdges_threshold_partition es w hcut_w)
  have hi₀_in : i₀ ∈ Cslib.Multigraph.msf (edgeEnds es) w Finset.univ := by
    have he_ends : edgeEnds es i₀ = s(e.u, e.v) := by simp [edgeEnds, i₀, he_i₀]
    rw [Cslib.Multigraph.mem_msf_iff w he_ends]
    refine ⟨Finset.mem_univ _, fun hj => ?_⟩
    have not_joins_cut : ∀ {x y : Fin n}, x ∈ A → y ∉ A →
        ¬ Cslib.Multigraph.Joins (edgeEnds es)
          {f | f ∈ (Finset.univ : Finset (Fin es.length)) ∧ w f < w i₀} x y := fun hx hy hxy => by
      obtain ⟨f, ⟨_, hwf⟩, hfcut⟩ := hxy.exists_mem_edgeCut (P := (A : Set (Fin n))) hx hy
      obtain ⟨a, b, hab, ha, hb⟩ := Graph.mem_edgeCut_iff.1 hfcut
      have hcross : es[f.val].u ∈ A ↔ es[f.val].v ∉ A := by
        rcases Sym2.eq_iff.mp (hab : s(es[f.val].u, es[f.val].v) = s(a, b)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ => hb, fun _ => ha⟩
        · exact ⟨fun h => absurd h hb, fun h => absurd ha h⟩
      have hge := hmin es[f.val] (List.getElem_mem f.isLt) hcross
      have hlt := he_i₀ ▸ (edgeWeightPrefer_lt_self_iff es i₀ f).mp hwf
      omega
    by_cases hu : e.u ∈ A
    · exact not_joins_cut hu (hcut.mp hu) hj
    · exact not_joins_cut (by by_contra hv; exact hu (hcut.mpr hv)) hu hj.symm
  have he_U : e ∈ U := List.mem_map.mpr ⟨i₀, Finset.mem_toList.mpr hi₀_in, he_i₀⟩
  exact ⟨U.erase e, isMinSpanningForest_of_perm (List.perm_cons_erase he_U).symm hU_msf⟩

theorem exists_extend_isMinSpanningForest_of_subperm_msfEdges {n : ℕ}
    (es F' : List (WeightedEdge n ℕ)) (hsub : F'.Subperm (msfEdges es (edgeWeight es))) :
    ∃ F_ext : List (WeightedEdge n ℕ), IsMinSpanningForest es (F' ++ F_ext) := by
  let U := msfEdges es (edgeWeight es)
  obtain ⟨U', hperm, hsublist⟩ := List.subperm_iff.mp hsub
  obtain ⟨F_ext, hK⟩ := hsublist.exists_perm_append
  exact ⟨F_ext, isMinSpanningForest_of_perm (hK.symm.trans hperm)
    (isMinSpanningForest_of_threshold es U
      (msfEdges_isSpanningForest es (edgeWeight es) (edgeWeight_injective es))
      (msfEdges_threshold_partition es (edgeWeight es) (edgeWeight_cut es)))⟩

theorem isMinSpanningForest_append_of_contract {n n' : ℕ}
    (es F' L : List (WeightedEdge n ℕ)) (c : Fin n → Fin n')
    (hF'_sub : F'.Subperm es) (hF'_ac : IsAcyclic F')
    (hc : ∀ x y : Fin n, c x = c y ↔ (edgePartition F').rel x y = true)
    (hsurj : Function.Surjective c)
    (hext : ∃ F_ext : List (WeightedEdge n ℕ), IsMinSpanningForest es (F' ++ F_ext))
    (hL_sub : L.Subperm es)
    (hL_msf : IsMinSpanningForest (contractEdgeList c es) (contractEdgeList c L)) :
    IsMinSpanningForest es (F' ++ L) := by
  obtain ⟨F_ext, hF_ext⟩ := hext
  let p := edgePartition F'
  have hF'_ac_n : p.numComponents + F'.length = n := (isAcyclic_iff F').mp hF'_ac
  have hp_eq : p.numComponents = n' := by
    simpa [p, contractEdgeList, edgePartition, Partition.numComponents_discrete] using
      (numComponents_contract_eq p c hc hsurj []).symm
  have hac_iff (M : List (WeightedEdge n ℕ)) :
      IsAcyclic (contractEdgeList c M) ↔ IsAcyclic (F' ++ M) := by
    rw [isAcyclic_iff, isAcyclic_iff, numComponents_contract_eq p c hc hsurj M, contractEdgeList,
      List.length_map, edgePartition, edgePartitionFrom_append, List.length_append]
    change (edgePartitionFrom p M).numComponents + M.length = n' ↔
      (edgePartitionFrom p M).numComponents + (F'.length + M.length) = n
    omega
  have hpart_iff (M : List (WeightedEdge n ℕ)) :
      edgePartition (contractEdgeList c M) = edgePartition (contractEdgeList c es) ↔
        edgePartition (F' ++ M) = edgePartition es := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · ext u v
      rw [Bool.eq_iff_iff, edgePartition, edgePartitionFrom_append]
      change (edgePartitionFrom p M).rel u v = true ↔ _
      rw [← edgePartitionFrom_contract_rel p c hc M, h, edgePartitionFrom_contract_rel p c hc es,
        edgePartitionFrom_subperm_eq hF'_sub]
    · ext u' v'
      obtain ⟨u, rfl⟩ := hsurj u'
      obtain ⟨v, rfl⟩ := hsurj v'
      rw [Bool.eq_iff_iff, edgePartitionFrom_contract_rel p c hc M,
        edgePartitionFrom_contract_rel p c hc es, edgePartitionFrom_subperm_eq hF'_sub, ← h,
        edgePartition, edgePartitionFrom_append]
      exact Iff.rfl
  have hdisj : ∀ e ∈ F', e ∉ L := fun e heF heL =>
    hL_msf.1.2.1.ne_of_mem (List.mem_map_of_mem (f := contractEdge c) heL)
      ((hc e.u e.v).mpr (rel_edgePartitionFrom_of_mem (Partition.discrete n) heF))
  refine ⟨⟨List.subperm_iff_count.mpr fun a => by
      rw [List.count_append]
      by_cases ha : a ∈ F'
      · simpa [List.count_eq_zero.mpr (hdisj a ha)] using hF'_sub.count_le a
      · simpa [List.count_eq_zero.mpr ha] using hL_sub.count_le a,
    (hac_iff L).mp hL_msf.1.2.1, (hpart_iff L).mp hL_msf.1.2.2⟩, fun G' hG' => ?_⟩
  obtain ⟨s, hsp, hss⟩ :=
    List.subperm_iff.mp ((List.sublist_append_right F' F_ext).subperm.trans hF_ext.1.1)
  have htw_c := hL_msf.2 (contractEdgeList c F_ext)
    ⟨List.subperm_iff.mpr ⟨s.map (contractEdge c), hsp.map _, hss.map _⟩,
      (hac_iff F_ext).mpr hF_ext.1.2.1, (hpart_iff F_ext).mpr hF_ext.1.2.2⟩
  rw [totalWeight_contractEdgeList, totalWeight_contractEdgeList] at htw_c
  have htw_G := hF_ext.2 G' hG'
  rw [totalWeight_append] at htw_G ⊢
  omega

/-- Injective contraction `lift : Fin k → Fin n` preserves connected-component equivalence
classes on embedded vertices. -/
theorem edgePartition_contractEdgeList_rel_inj {k n : ℕ}
    {lift : Fin k → Fin n} (hlift : Function.Injective lift)
    (L : List (WeightedEdge k ℕ)) (u v : Fin k) :
    (edgePartition (contractEdgeList lift L)).rel (lift u) (lift v) =
      (edgePartition L).rel u v := by
  rw [Bool.eq_iff_iff]
  exact edgePartitionFrom_contract_rel (Partition.discrete k) lift
    (fun x y => by simp [hlift.eq_iff]) L u v

/-- A vertex outside the image of `lift` lies in a singleton connected component of
`contractEdgeList lift L`. -/
theorem edgePartition_contractEdgeList_rel_of_not_mem {k n : ℕ}
    (lift : Fin k → Fin n) (L : List (WeightedEdge k ℕ))
    {u v : Fin n} (hu : ∀ x : Fin k, lift x ≠ u) :
    (edgePartition (contractEdgeList lift L)).rel u v = decide (u = v) := by
  rw [Bool.eq_iff_iff, rel_edgePartition_iff_eqvGen, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => h ▸ .refl _⟩
  suffices ∀ {a b}, Relation.EqvGen (fun a b => ∃ e ∈ contractEdgeList lift L, a = e.u ∧ b = e.v)
      a b → (∀ x, lift x ≠ a) ∨ (∀ x, lift x ≠ b) → a = b from this h (.inl hu)
  intro a b h
  induction h with
  | rel _ _ h =>
    obtain ⟨_, he, rfl, rfl⟩ := h
    obtain ⟨e', _, rfl⟩ := List.mem_map.mp he
    rintro (h | h)
    exacts [absurd rfl (h e'.u), absurd rfl (h e'.v)]
  | refl => exact fun _ => rfl
  | symm _ _ _ ih => exact fun h => (ih h.symm).symm
  | trans _ _ _ _ _ ih1 ih2 =>
    exact fun h => h.elim (fun ha => let h1 := ih1 (.inl ha); h1.trans (ih2 (.inl (h1 ▸ ha))))
      fun hc => let h2 := ih2 (.inr hc); (ih1 (.inr (h2 ▸ hc))).trans h2

/-- Injective contraction `lift : Fin k → Fin n` preserves acyclicity iff. -/
theorem isAcyclic_contractEdgeList_iff_of_injective {k n : ℕ}
    {lift : Fin k → Fin n} (hlift : Function.Injective lift)
    (L : List (WeightedEdge k ℕ)) :
    IsAcyclic (contractEdgeList lift L) ↔ IsAcyclic L := by
  induction L with
  | nil => simp only [contractEdgeList, List.map_nil, isAcyclic_nil]
  | cons e rest ih =>
    change IsAcyclic (contractEdge lift e :: contractEdgeList lift rest) ↔ IsAcyclic (e :: rest)
    rw [isAcyclic_cons_iff, isAcyclic_cons_iff, ih]
    simp only [contractEdge, edgePartition_contractEdgeList_rel_inj hlift rest e.u e.v]

/-- Any acyclic edge list supported on a vertex subset `S : Finset (Fin n)` has length at most
`S.card - 1`. -/
theorem isAcyclic_length_le_finset_sub_one {n : ℕ} (S : Finset (Fin n))
    (F : List (WeightedEdge n ℕ)) (hF : IsAcyclic F)
    (hmem : ∀ e ∈ F, e.u ∈ S ∧ e.v ∈ S) : F.length ≤ S.card - 1 := by
  by_cases hS : S.card = 0
  · simp only [List.eq_nil_iff_forall_not_mem.mpr fun e he =>
      Finset.notMem_empty _ (Finset.card_eq_zero.mp hS ▸ (hmem e he).1), List.length_nil,
      Nat.zero_le]
  · let eS := S.equivFin
    let ι : Fin S.card → Fin n := fun i => (eS.symm i).val
    let F' : List (WeightedEdge S.card ℕ) := F.pmap
      (fun e he => ⟨eS ⟨e.u, (hmem e he).1⟩, eS ⟨e.v, (hmem e he).2⟩, e.weight⟩) fun _ he => he
    have hcon : contractEdgeList ι F' = F := List.ext_getElem (by simp [contractEdgeList, F'])
      fun i _ _ => by
        simp only [contractEdgeList, F', List.getElem_map, List.getElem_pmap, contractEdge, ι]
        change WeightedEdge.mk _ _ _ = WeightedEdge.mk F[i].u F[i].v F[i].weight
        simp [eS]
    have hlen := IsAcyclic.length_le_pred (Nat.pos_of_ne_zero hS)
      ((isAcyclic_contractEdgeList_iff_of_injective (fun _ _ hab => eS.symm.injective
        (Subtype.ext hab)) F').mp (hcon ▸ hF))
    exact Nat.le_sub_of_add_le (by simpa only [F', List.length_pmap] using hlen)

end Cslib.Query.MinimumSpanningForest
