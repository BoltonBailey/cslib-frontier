/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Quadratic Tie-Breaking, Cycle-Property Threshold MSF, and `USTCON` Encoding

Combinatorial foundations for parallel minimum spanning forests on arbitrary weighted multigraphs:
quadratic index tie-breaking (`msfTieWeight`), cycle-property threshold MSF characterization
(`canonicalThresholdMSF_isMinSpanningForest`) [Kruskal1956] [CLRS2009], raw multigraph
`enc_structure` binary encodings (`RawWeightedEdge`, `RawWeightedMultigraph`,
`WeightedGraphEdgeQuery`, `WeightedGraphWeightBound`), and the `2 * edges.length`-vertex
`thresholdUSTCON` graph equivalence (`canonicalMSFMask_map_weightedEdges`).
-/

public section

namespace Cslib.Circuits.Boolean.ParallelMSF

open Cslib.Algorithms.Lean.Kruskal Cslib.Complexity Cslib.DataStructure.DisjointSet
open _root_.Turing.MultiTapeTM

/-! ### Quadratic Tie-Breaking and Cycle-Property Threshold MSF -/

/-- Quadratic index tie-breaking weight `(m * m + 1) * w + idx`: strictly injective across
`idx < m` and strictly monotone with respect to subset weight sums on all subsets of `Fin m`. -/
@[expose] def msfTieWeight (m w idx : ℕ) : ℕ :=
  (m * m + 1) * w + idx

/-- For `i₁, i₂ < m`, `msfTieWeight m` orders pairs `(w, i)` lexicographically. -/
theorem msfTieWeight_lt_iff_of_lt {m w₁ w₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m) :
    msfTieWeight m w₁ i₁ < msfTieWeight m w₂ i₂ ↔ w₁ < w₂ ∨ (w₁ = w₂ ∧ i₁ < i₂) := by
  have hm : m ≤ m * m := Nat.le_mul_self m
  dsimp only [msfTieWeight]
  constructor
  · intro hlt
    rcases lt_trichotomy w₁ w₂ with h | rfl | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩
    · nlinarith
  · rintro (h | ⟨rfl, h⟩) <;> nlinarith

/-- `msfTieWeight m` is jointly injective in `(w, idx)` for `idx < m`. -/
theorem msfTieWeight_injective_of_lt {m w₁ w₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (heq : msfTieWeight m w₁ i₁ = msfTieWeight m w₂ i₂) :
    w₁ = w₂ ∧ i₁ = i₂ := by
  have hm : m ≤ m * m := Nat.le_mul_self m
  dsimp only [msfTieWeight] at heq
  rcases lt_trichotomy w₁ w₂ with h | rfl | h <;> first | exact ⟨rfl, by omega⟩ | nlinarith

/-- Subset-sum monotonicity of quadratic tie-breaking: comparing tie-broken sums on arbitrary
subsets of `Fin m` preserves the original weight sum order. -/
theorem sum_le_of_sum_msfTieWeight_le {m : ℕ} (w : Fin m → ℕ) {S₁ S₂ : Finset (Fin m)}
    (h : ∑ i ∈ S₁, msfTieWeight m (w i) i.val ≤ ∑ i ∈ S₂, msfTieWeight m (w i) i.val) :
    ∑ i ∈ S₁, w i ≤ ∑ i ∈ S₂, w i := by
  simp only [msfTieWeight, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hsum_le : ∑ i ∈ S₂, i.val ≤ S₂.card * m := by
    simpa only [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ S₂) => i.isLt.le
  have hcard : S₂.card ≤ m := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S₂
  have hmul_c : S₂.card * m ≤ m * m := Nat.mul_le_mul_right m hcard
  by_contra hgt
  push Not at hgt
  have hmul := Nat.mul_le_mul_left (m * m + 1) hgt
  rw [Nat.mul_succ] at hmul
  omega

/-- Strictly lighter simple threshold subgraph `G_{< i}` on `Fin n` excluding self-loops and edges
whose quadratic tie-broken weight is at least that of edge `i`. -/
@[expose] def strictLighterGraph {n : ℕ} (es : List (WeightedEdge n ℕ)) (i : Fin es.length) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b =>
    ∃ j : Fin es.length,
      (es[j.val]).u ≠ (es[j.val]).v ∧
      msfTieWeight es.length (es[j.val]).weight j.val <
        msfTieWeight es.length (es[i.val]).weight i.val ∧
      (((es[j.val]).u = a ∧ (es[j.val]).v = b) ∨
        ((es[j.val]).u = b ∧ (es[j.val]).v = a))

/-- Explicit edge list of all non-loop edges strictly lighter than edge `i` under `msfTieWeight`. -/
@[expose] def strictLighterEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : List (WeightedEdge n ℕ) :=
  (List.finRange es.length).filterMap fun j =>
    let e := es[j.val]
    if e.u ≠ e.v ∧
        msfTieWeight es.length e.weight j.val <
          msfTieWeight es.length (es[i.val]).weight i.val then
      some e
    else none

private theorem strictLighterGraph_adj_iff {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) (a b : Fin n) :
    (strictLighterGraph es i).Adj a b ↔
      a ≠ b ∧ ∃ j : Fin es.length,
        (es[j.val]).u ≠ (es[j.val]).v ∧
        msfTieWeight es.length (es[j.val]).weight j.val <
          msfTieWeight es.length (es[i.val]).weight i.val ∧
        (((es[j.val]).u = a ∧ (es[j.val]).v = b) ∨
          ((es[j.val]).u = b ∧ (es[j.val]).v = a)) := by
  rw [strictLighterGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩)
  · exact ⟨j, h1, h2, h3⟩
  · exact ⟨j, h1, h2, h3.symm⟩

private theorem toSimpleGraph_strictLighterEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    toSimpleGraph (strictLighterEdges es i) = strictLighterGraph es i := by
  ext a b
  rw [toSimpleGraph_adj, strictLighterGraph_adj_iff]
  simp only [strictLighterEdges, List.mem_map, List.mem_filterMap, List.mem_finRange, true_and,
    WeightedEdge.sym2_eq]
  constructor
  · rintro ⟨⟨e, ⟨j, hj⟩, hsym⟩, hne⟩
    split_ifs at hj with hcond
    injection hj with he
    subst he
    exact ⟨hne, j, hcond.1, hcond.2, Sym2.eq_iff.mp hsym⟩
  · rintro ⟨hne, j, hne_j, hlt_j, hpair⟩
    exact ⟨⟨es[j.val], ⟨j, ite_eq_left ⟨hne_j, hlt_j⟩⟩, Sym2.eq_iff.mpr hpair⟩, hne⟩

/-- Computable decidability of reachability in `strictLighterGraph es i` via `edgePartition`. -/
instance instDecidableRelReachableStrictLighterGraph {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : DecidableRel (strictLighterGraph es i).Reachable := fun a b =>
  decidable_of_iff ((edgePartition (strictLighterEdges es i)).rel a b = true)
    (by rw [rel_edgePartition_iff_reachable, toSimpleGraph_strictLighterEdges])

/-- Cycle-property threshold selection of edges of `es`: retain edge `i` iff it is not a self-loop
and its endpoints are disconnected in `strictLighterGraph es i`. -/
@[expose] def canonicalThresholdMSF {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    List (WeightedEdge n ℕ) :=
  (List.finRange es.length).filterMap fun i =>
    let e := es[i.val]
    if e.u ≠ e.v ∧ ¬ (strictLighterGraph es i).Reachable e.u e.v then some e else none

private def msfSelPred {n : ℕ} (es : List (WeightedEdge n ℕ)) (i : Fin es.length) : Bool :=
  decide ((es[i.val]).u ≠ (es[i.val]).v ∧
    ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v)

private def tieBrokenEdge {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : WeightedEdge n ℕ :=
  ⟨(es[i.val]).u, (es[i.val]).v, msfTieWeight es.length (es[i.val]).weight i.val⟩

private def tieBrokenEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) : List (WeightedEdge n ℕ) :=
  (List.finRange es.length).map (tieBrokenEdge es)

private theorem tieBrokenEdge_weight_injective {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    Function.Injective (fun i : Fin es.length => (tieBrokenEdge es i).weight) := fun i j hij =>
  Fin.ext (msfTieWeight_injective_of_lt i.isLt j.isLt hij).2

private theorem tieBrokenEdge_injective {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    Function.Injective (tieBrokenEdge es) := fun _ _ hij =>
  tieBrokenEdge_weight_injective es (congrArg WeightedEdge.weight hij)

private theorem kruskalScan_append {n : ℕ} {W : Type} (p : Partition n)
    (l₁ l₂ : List (WeightedEdge n W)) :
    kruskalScan p (l₁ ++ l₂) = kruskalScan p l₁ ++ kruskalScan (edgePartitionFrom p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => rfl
  | cons e l₁ ih =>
    rw [List.cons_append, kruskalScan_cons, kruskalScan_cons, edgePartitionFrom_cons]
    cases hrel : p.rel e.u e.v
    · simp only [Bool.not_false, ↓reduceIte, List.cons_append]
      exact congrArg (e :: ·) (ih (p.merge e.u e.v))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Partition.merge_of_rel hrel]
      exact ih p

private theorem mem_kruskalScan_iff_of_sorted_nodup {n : ℕ} {sorted : List (WeightedEdge n ℕ)}
    (hsorted : sorted.Pairwise (fun a b => a.weight ≤ b.weight))
    (hnodup : (sorted.map WeightedEdge.weight).Nodup)
    {e : WeightedEdge n ℕ} (he : e ∈ sorted) :
    e ∈ kruskalScan (Partition.discrete n) sorted ↔
      (edgePartition (sorted.filter fun f =>
        decide (f.weight < e.weight))).rel e.u e.v = false := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  obtain ⟨_, hl₂_s, hcross⟩ := List.pairwise_append.mp hsorted
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
  obtain ⟨_, ⟨he_not_l₂, _⟩, hdisj⟩ := hnodup
  have hl₁_lt : ∀ f ∈ l₁, f.weight < e.weight := fun f hf =>
    lt_of_le_of_ne (hcross f hf e List.mem_cons_self) fun h =>
      hdisj f.weight (List.mem_map_of_mem hf) e.weight List.mem_cons_self h
  have hl₂_gt : ∀ f ∈ l₂, e.weight < f.weight := fun f hf =>
    lt_of_le_of_ne ((List.pairwise_cons.mp hl₂_s).1 f hf) fun h =>
      he_not_l₂ (h ▸ List.mem_map_of_mem hf)
  have hfilt : (l₁ ++ e :: l₂).filter (fun f => decide (f.weight < e.weight)) = l₁ := by
    rw [List.filter_append, List.filter_cons,
      List.filter_eq_self.mpr fun f hf => decide_eq_true (hl₁_lt f hf),
      List.filter_eq_nil_iff.mpr fun f hf => by
        simp only [decide_eq_true_eq]
        exact Nat.not_lt.mpr (hl₂_gt f hf).le]
    simp
  rw [hfilt, kruskalScan_append, kruskalScan_cons]
  have hnot_l₁ : e ∉ kruskalScan (Partition.discrete n) l₁ := fun hmem =>
    Nat.lt_irrefl e.weight (hl₁_lt e ((kruskalScan_sublist _ _).subset hmem))
  have hnot_l₂ : ∀ p, e ∉ kruskalScan p l₂ := fun p hmem =>
    Nat.lt_irrefl e.weight (hl₂_gt e ((kruskalScan_sublist _ _).subset hmem))
  change e ∈ kruskalScan (Partition.discrete n) l₁ ++
      (if !(edgePartition l₁).rel e.u e.v then
        e :: kruskalScan ((edgePartition l₁).merge e.u e.v) l₂
      else kruskalScan (edgePartition l₁) l₂) ↔ _
  cases hrel : (edgePartition l₁).rel e.u e.v <;> simp [hnot_l₁, hnot_l₂]

private theorem edgePartition_map_tieBroken {n : ℕ} (es : List (WeightedEdge n ℕ))
    (idxs : List (Fin es.length)) :
    edgePartition (idxs.map fun i => es[i.val]) = edgePartition (idxs.map (tieBrokenEdge es)) := by
  have hmap : ∀ (p : Partition n) (l : List (Fin es.length)),
      edgePartitionFrom p (l.map fun i => es[i.val]) =
        edgePartitionFrom p (l.map (tieBrokenEdge es)) := fun p l => by
    induction l generalizing p with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, edgePartitionFrom_cons, tieBrokenEdge, ih]
  exact hmap (Partition.discrete n) idxs

private theorem isAcyclic_of_edgePartition_eq {n : ℕ} {W : Type}
    {F₁ F₂ : List (WeightedEdge n W)}
    (hpart : edgePartition F₁ = edgePartition F₂) (hlen : F₁.length = F₂.length)
    (hacyc : IsAcyclic F₁) : IsAcyclic F₂ := by
  rw [isAcyclic_iff, ← hpart, ← hlen]
  exact (isAcyclic_iff F₁).mp hacyc

private theorem totalWeight_map_fin {n m : ℕ} (f : Fin m → WeightedEdge n ℕ)
    {idxs : List (Fin m)} (hnd : idxs.Nodup) :
    totalWeight (idxs.map f) = ∑ i ∈ idxs.toFinset, (f i).weight := by
  rw [totalWeight, List.map_map, List.sum_toFinset _ hnd]
  rfl

private theorem exists_nodup_fin_of_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    ∃ idxs : List (Fin l₂.length), idxs.Nodup ∧ idxs.map (fun i => l₂[i.val]) = l₁ := by
  induction h with
  | slnil => exact ⟨[], List.nodup_nil, rfl⟩
  | cons a _ ih =>
    obtain ⟨idxs, hnd, hmap⟩ := ih
    refine ⟨idxs.map Fin.succ, hnd.map (Fin.succ_injective _), ?_⟩
    simpa only [List.map_map, Function.comp_def, Fin.val_succ, List.getElem_cons_succ] using hmap
  | cons_cons a _ ih =>
    obtain ⟨idxs, hnd, hmap⟩ := ih
    refine ⟨⟨0, Nat.zero_lt_succ _⟩ :: idxs.map Fin.succ,
      List.nodup_cons.mpr ⟨fun hmem => by
        obtain ⟨j, -, hj⟩ := List.mem_map.mp hmem
        exact Fin.succ_ne_zero j hj, hnd.map (Fin.succ_injective _)⟩, ?_⟩
    simpa only [List.map_cons, List.map_map, Function.comp_def, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ] using congrArg (a :: ·) hmap

private theorem toSimpleGraph_filter_tieBroken {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    toSimpleGraph ((sortEdges (tieBrokenEdges es)).filter
      fun f => decide (f.weight < (tieBrokenEdge es i).weight)) =
    strictLighterGraph es i := by
  rw [Perm.toSimpleGraph_eq ((sortEdges_perm (tieBrokenEdges es)).filter _),
    ← toSimpleGraph_strictLighterEdges]
  ext a b
  rw [toSimpleGraph_adj, toSimpleGraph_adj]
  simp only [tieBrokenEdges, strictLighterEdges, List.mem_map, List.mem_filter,
    List.mem_filterMap, List.mem_finRange, true_and, WeightedEdge.sym2_eq, tieBrokenEdge]
  constructor
  · rintro ⟨⟨_, ⟨⟨j, rfl⟩, hlt⟩, hsym⟩, hne⟩
    have hne_j : (es[j.val]).u ≠ (es[j.val]).v := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    exact ⟨⟨es[j.val], ⟨j, ite_eq_left ⟨hne_j, of_decide_eq_true hlt⟩⟩, hsym⟩, hne⟩
  · rintro ⟨⟨e, ⟨j, hj⟩, hsym⟩, hne⟩
    split_ifs at hj with hc
    injection hj with he
    subst he
    exact ⟨⟨tieBrokenEdge es j, ⟨⟨j, rfl⟩, decide_eq_true hc.2⟩, hsym⟩, hne⟩

private theorem tieBroken_sel_isMinSpanningForest {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    IsMinSpanningForest (tieBrokenEdges es)
      (((List.finRange es.length).filter (msfSelPred es)).map (tieBrokenEdge es)) := by
  let selTie := ((List.finRange es.length).filter (msfSelPred es)).map (tieBrokenEdge es)
  let K := kruskalEdges (tieBrokenEdges es)
  have hperm_s := sortEdges_perm (tieBrokenEdges es)
  have hnodup_s : ((sortEdges (tieBrokenEdges es)).map WeightedEdge.weight).Nodup :=
    (hperm_s.map WeightedEdge.weight).nodup_iff.mpr <| by
      rw [tieBrokenEdges, List.map_map]
      exact (List.nodup_finRange es.length).map (tieBrokenEdge_weight_injective es)
  have hmem_K : ∀ i : Fin es.length, tieBrokenEdge es i ∈ K ↔ msfSelPred es i = true := fun i => by
    have hi_mem : tieBrokenEdge es i ∈ sortEdges (tieBrokenEdges es) :=
      hperm_s.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange i))
    rw [show K = kruskalScan (Partition.discrete n) (sortEdges (tieBrokenEdges es)) from rfl,
      mem_kruskalScan_iff_of_sorted_nodup (sortEdges_sorted _) hnodup_s hi_mem,
      Bool.eq_false_iff, ne_eq, rel_edgePartition_iff_reachable,
      toSimpleGraph_filter_tieBroken es i]
    dsimp only [msfSelPred, tieBrokenEdge]
    rw [decide_eq_true_iff]
    exact ⟨fun hn => ⟨fun heq => hn (heq ▸ SimpleGraph.Reachable.rfl), hn⟩, fun h => h.2⟩
  have hperm_selTie : selTie.Perm K :=
    (List.perm_ext_iff_of_nodup
      (((List.nodup_finRange es.length).filter _).map (tieBrokenEdge_injective es))
      ((List.Nodup.of_map WeightedEdge.weight hnodup_s).sublist (kruskalScan_sublist _ _))).mpr
      fun e => ⟨fun he => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
          exact (hmem_K i).mpr (List.mem_filter.mp hi).2,
        fun he => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp ((kruskalEdges_subperm _).subset he)
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, (hmem_K i).mp he⟩)⟩
  obtain ⟨⟨hKsub, hKacyc, hKpart⟩, hKopt⟩ := kruskalEdges_isMinSpanningForest (tieBrokenEdges es)
  refine ⟨⟨hperm_selTie.subperm.trans hKsub, (Perm.isAcyclic_iff hperm_selTie).mpr hKacyc,
    (Perm.edgePartition_eq hperm_selTie).trans hKpart⟩, fun F' hF' => ?_⟩
  rw [Perm.totalWeight_eq hperm_selTie]
  exact hKopt F' hF'

/-- **Cycle-property threshold characterization of the canonical tie-broken MSF** [Kruskal1956]
[CLRS2009]: filtering `es` by non-loop non-reachability in `strictLighterGraph es i` yields an
exact minimum-weight spanning forest of `es` with respect to the original (possibly duplicate)
weights, handling parallel edges, self-loops, and disconnected components uniformly. -/
theorem canonicalThresholdMSF_isMinSpanningForest {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    IsMinSpanningForest es (canonicalThresholdMSF es) := by
  let selIdx := (List.finRange es.length).filter (msfSelPred es)
  have hsel_eq : canonicalThresholdMSF es = selIdx.map (fun i => es[i.val]) := by
    have hfm : ∀ l : List (Fin es.length),
        l.filterMap (fun i => if msfSelPred es i = true then some es[i.val] else none) =
        (l.filter (msfSelPred es)).map (fun i => es[i.val]) := fun l => by
      induction l with
      | nil => rfl
      | cons i l ih => cases h : msfSelPred es i <;> simp [h, ih]
    simpa only [canonicalThresholdMSF, msfSelPred, decide_eq_true_eq] using
      hfm (List.finRange es.length)
  let selTie := selIdx.map (tieBrokenEdge es)
  obtain ⟨⟨_, hTieAcyc, hTiePart⟩, hTieOpt⟩ := tieBroken_sel_isMinSpanningForest es
  have hfr : (List.finRange es.length).map (fun i => es[i.val]) = es :=
    List.ext_getElem (by simp) fun k hk _ => by simp
  have hsub_sel : (canonicalThresholdMSF es).Subperm es := by
    have hsub := (List.filter_sublist (p := msfSelPred es) (l := List.finRange es.length)).map
      (fun i : Fin es.length => es[i.val])
    simpa only [hsel_eq, hfr] using hsub.subperm
  have hpart_sel : edgePartition (canonicalThresholdMSF es) = edgePartition selTie :=
    hsel_eq ▸ edgePartition_map_tieBroken es selIdx
  have hpart_es : edgePartition es = edgePartition (tieBrokenEdges es) := by
    conv_lhs => rw [← hfr]
    exact edgePartition_map_tieBroken es (List.finRange es.length)
  refine ⟨⟨hsub_sel,
      isAcyclic_of_edgePartition_eq hpart_sel.symm (by simp [hsel_eq, selTie]) hTieAcyc,
      hpart_sel.trans (hTiePart.trans hpart_es.symm)⟩,
    fun F' ⟨hF'sub, hF'acyc, hF'part⟩ => ?_⟩
  obtain ⟨l₁, hl₁_perm, hl₁_sub⟩ := hF'sub
  obtain ⟨idxF', hidxF'_nd, hidxF'_map⟩ := exists_nodup_fin_of_sublist hl₁_sub
  let F'tie := idxF'.map (tieBrokenEdge es)
  have hF'tie_sub : F'tie.Subperm (tieBrokenEdges es) :=
    List.subperm_of_subset (hidxF'_nd.map (tieBrokenEdge_injective es)) fun e he => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact List.mem_map_of_mem (List.mem_finRange i)
  have hF'_part : edgePartition F' = edgePartition F'tie := by
    rw [← Perm.edgePartition_eq hl₁_perm, ← hidxF'_map]
    exact edgePartition_map_tieBroken es idxF'
  have hopt_tie := hTieOpt F'tie ⟨hF'tie_sub,
    isAcyclic_of_edgePartition_eq hF'_part
      (by rw [← hl₁_perm.length_eq, ← hidxF'_map, List.length_map, List.length_map]) hF'acyc,
    (hF'_part.symm.trans hF'part).trans hpart_es⟩
  have hselIdx_nd : selIdx.Nodup := (List.nodup_finRange es.length).filter _
  rw [hsel_eq, totalWeight_map_fin _ hselIdx_nd,
    ← Perm.totalWeight_eq hl₁_perm, ← hidxF'_map, totalWeight_map_fin _ hidxF'_nd]
  rw [totalWeight_map_fin (tieBrokenEdge es) hselIdx_nd,
    totalWeight_map_fin (tieBrokenEdge es) hidxF'_nd] at hopt_tie
  exact sum_le_of_sum_msfTieWeight_le (fun i : Fin es.length => (es[i.val]).weight) hopt_tie

/-! ### Raw Weighted Multigraph Encodings and Threshold `USTCON` Equivalence -/

/-- Raw weighted undirected edge `(u, v, weight)` on natural-number vertex labels. -/
structure RawWeightedEdge where
  /-- First endpoint vertex index. -/
  u : ℕ
  /-- Second endpoint vertex index. -/
  v : ℕ
  /-- Nonnegative integer weight of the edge. -/
  weight : ℕ
deriving DecidableEq

/-- Binary encoding of `RawWeightedEdge` as framed `u`, framed `v`, and `weight`. -/
enc_structure encRawWeightedEdge : RawWeightedEdge logspace where
  u : encNat,
  v : encNat,
  weight : encNat

/-- Framed list of raw weighted undirected edges encoded in binary via `encRawWeightedEdge`. -/
abbrev encWeightedEdgeList : List RawWeightedEdge ↪ List Bool :=
  encList encRawWeightedEdge

/-- Weighted multigraph on `numVerts` vertices with raw edge list `edges` (allowing parallel edges,
self-loops, and duplicate weights). -/
structure RawWeightedMultigraph where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- List of weighted undirected edges. -/
  edges : List RawWeightedEdge
deriving DecidableEq

/-- Binary encoding of `RawWeightedMultigraph` as framed `numVerts` followed by
`encWeightedEdgeList`. -/
enc_structure encWeightedMultigraph : RawWeightedMultigraph logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList

/-- Encoded weighted multigraph instance on `numVerts` vertices with edge list `edges`
and queried edge index `queryIdx`. -/
structure WeightedGraphEdgeQuery where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- Edge list (allowing parallel edges, self-loops, and duplicate weights). -/
  edges : List RawWeightedEdge
  /-- Zero-based index of the queried edge in `edges`. -/
  queryIdx : ℕ

/-- Binary encoding of `WeightedGraphEdgeQuery` as framed `numVerts`, framed `edges`, and
`queryIdx`. -/
enc_structure encWeightedGraphEdgeQuery : WeightedGraphEdgeQuery logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList,
  queryIdx : encNat

/-- Encoded weighted multigraph weight-threshold decision instance on `numVerts` vertices. -/
structure WeightedGraphWeightBound where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- Edge list. -/
  edges : List RawWeightedEdge
  /-- Upper bound on the total weight of the minimum spanning forest. -/
  weightBound : ℕ

/-- Binary encoding of `WeightedGraphWeightBound` as framed `numVerts`, framed `edges`, and
`weightBound`. -/
enc_structure encWeightedGraphWeightBound : WeightedGraphWeightBound logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList,
  weightBound : encNat

/-- Whether a raw weighted edge is a valid non-loop edge on `Fin numVerts`. -/
@[expose] def rawEdgeValid (numVerts : ℕ) (e : RawWeightedEdge) : Bool :=
  decide (e.u < numVerts ∧ e.v < numVerts ∧ e.u ≠ e.v)

/-- Endpoint vertex ID at occurrence slot `a < 2 * edges.length` (even slots read `u`, odd slots
read `v`). -/
@[expose] def rawEdgeEndpoint (edges : List RawWeightedEdge) (a : ℕ) : ℕ :=
  let e := edges.getD (a / 2) ⟨0, 0, 0⟩
  if a % 2 = 0 then e.u else e.v

/-- Whether edge `j` has strictly smaller quadratic tie-broken weight than edge `i`. -/
@[expose] def rawEdgeLighter (edges : List RawWeightedEdge) (j i : ℕ) : Bool :=
  decide (msfTieWeight edges.length (edges.getD j ⟨0, 0, 0⟩).weight j <
    msfTieWeight edges.length (edges.getD i ⟨0, 0, 0⟩).weight i)

/-- Adjacency predicate on `2 * edges.length` endpoint-occurrence vertices: connect distinct slots
with identical vertex IDs (equality edges) and connect the two endpoints `{2 * j, 2 * j + 1}` of
every valid non-loop edge `j` strictly lighter than `i`. -/
@[expose] def thresholdAdj (numVerts : ℕ) (edges : List RawWeightedEdge) (i a b : ℕ) : Bool :=
  if a = b then false
  else if rawEdgeEndpoint edges a = rawEdgeEndpoint edges b then true
  else if a / 2 = b / 2 then
    rawEdgeValid numVerts (edges.getD (a / 2) ⟨0, 0, 0⟩) && rawEdgeLighter edges (a / 2) i
  else false

/-- Symmetry of `thresholdAdj`. -/
theorem thresholdAdj_symm (numVerts : ℕ) (edges : List RawWeightedEdge) (i a b : ℕ) :
    thresholdAdj numVerts edges i a b = thresholdAdj numVerts edges i b a := by
  unfold thresholdAdj
  split_ifs <;> simp_all [eq_comm]

/-- Polynomial-size (`2 * edges.length` vertices, independent of binary `numVerts`) `USTCON`
instance testing whether the endpoints of edge `i` are connected via strictly lighter valid edges
of `edges`. -/
@[expose] def thresholdUSTCON (numVerts : ℕ) (edges : List RawWeightedEdge)
    (i : ℕ) : USTCONInstance :=
  if hi : i < edges.length then
    { n := 2 * edges.length
      adj := fun a b => thresholdAdj numVerts edges i a.val b.val
      symm := fun a b => thresholdAdj_symm numVerts edges i a.val b.val
      loopless := fun a => by simp [thresholdAdj]
      s := ⟨2 * i, by omega⟩
      t := ⟨2 * i + 1, by omega⟩ }
  else
    USTCONInstance.edgeTwo

/-- Canonical MSF indicator bit for edge `i` of `(numVerts, edges)`: `true` iff `i < edges.length`,
edge `i` is a valid non-loop edge on `Fin numVerts`, and its endpoints are disconnected in the
strictly lighter subgraph (`thresholdUSTCON numVerts edges i ∉ USTCON`). -/
@[expose] def canonicalMSFEdgeSelected (numVerts : ℕ) (edges : List RawWeightedEdge)
    (i : ℕ) : Bool :=
  if hi : i < edges.length then
    rawEdgeValid numVerts edges[i] &&
      !(edgePartition (graphEdges (thresholdUSTCON numVerts edges i).graph
        (fun _ => ()))).rel
        (thresholdUSTCON numVerts edges i).s (thresholdUSTCON numVerts edges i).t
  else false

/-- Canonical `edges.length`-bit indicator mask of the unique tie-broken minimum spanning forest
of `(numVerts, edges)`. -/
@[expose] def canonicalMSFMask (numVerts : ℕ) (edges : List RawWeightedEdge) : List Bool :=
  (List.range edges.length).map (canonicalMSFEdgeSelected numVerts edges)

/-- Total weight of the edges selected by `canonicalMSFMask numVerts edges`. -/
@[expose] def canonicalMSFWeight (numVerts : ℕ) (edges : List RawWeightedEdge) : ℕ :=
  ((List.range edges.length).map fun i =>
    if canonicalMSFEdgeSelected numVerts edges i then
      (edges.getD i ⟨0, 0, 0⟩).weight
    else 0).sum

/-- Decision problem: queried edge `q.queryIdx` belongs to the canonical minimum spanning forest
of `(q.numVerts, q.edges)`. -/
@[expose] def MinSpanningForestEdgeMem : Set WeightedGraphEdgeQuery :=
  {q | canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx = true}

/-- Decision problem: the canonical minimum spanning forest of `(inst.numVerts, inst.edges)` has
total weight at most `inst.weightBound`. -/
@[expose] def MinSpanningForestWeightLe : Set WeightedGraphWeightBound :=
  {inst | canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound}

private def toRawEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) : List RawWeightedEdge :=
  es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩

private theorem length_toRawEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    (toRawEdges es).length = es.length :=
  List.length_map _

private theorem rawEdges_getD {n : ℕ} (es : List (WeightedEdge n ℕ)) (j : Fin es.length) :
    (toRawEdges es).getD j.val ⟨0, 0, 0⟩ =
      ⟨(es[j.val]).u.val, (es[j.val]).v.val, (es[j.val]).weight⟩ := by
  rw [toRawEdges, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
  rfl

private def rawThresholdUSTCON {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : USTCONInstance where
  n := 2 * (toRawEdges es).length
  adj a b := thresholdAdj n (toRawEdges es) i.val a.val b.val
  symm a b := thresholdAdj_symm n (toRawEdges es) i.val a.val b.val
  loopless a := by simp [thresholdAdj]
  s := ⟨2 * i.val, by
    have := length_toRawEdges es
    omega⟩
  t := ⟨2 * i.val + 1, by
    have := length_toRawEdges es
    omega⟩

private def slotVertex {n : ℕ} (es : List (WeightedEdge n ℕ))
    (a : Fin (2 * (toRawEdges es).length)) : Fin n :=
  have hdiv : a.val / 2 < es.length := by
    have := a.isLt
    have := length_toRawEdges es
    omega
  if a.val % 2 = 0 then (es[a.val / 2]).u else (es[a.val / 2]).v

private theorem slotVertex_val {n : ℕ} (es : List (WeightedEdge n ℕ))
    (a : Fin (2 * (toRawEdges es).length)) :
    (slotVertex es a).val = rawEdgeEndpoint (toRawEdges es) a.val := by
  have hdiv : a.val / 2 < es.length := by
    have := a.isLt
    have := length_toRawEdges es
    omega
  dsimp only [slotVertex, rawEdgeEndpoint]
  rw [rawEdges_getD es ⟨a.val / 2, hdiv⟩]
  split_ifs <;> rfl

private theorem slotVertex_even {n : ℕ} (es : List (WeightedEdge n ℕ)) (j : Fin es.length)
    (h : 2 * j.val < 2 * (toRawEdges es).length) :
    slotVertex es ⟨2 * j.val, h⟩ = (es[j.val]).u := by
  simp [slotVertex, show (2 * j.val) % 2 = 0 by omega, show (2 * j.val) / 2 = j.val by omega]

private theorem slotVertex_odd {n : ℕ} (es : List (WeightedEdge n ℕ)) (j : Fin es.length)
    (h : 2 * j.val + 1 < 2 * (toRawEdges es).length) :
    slotVertex es ⟨2 * j.val + 1, h⟩ = (es[j.val]).v := by
  simp [slotVertex, show (2 * j.val + 1) / 2 = j.val by omega]

private theorem thresholdUSTCON_reachable_imp {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    (rawThresholdUSTCON es i).graph.Reachable
      (rawThresholdUSTCON es i).s (rawThresholdUSTCON es i).t →
      (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v := by
  rintro ⟨w⟩
  have hwalk : ∀ {a b : Fin (2 * (toRawEdges es).length)},
      (rawThresholdUSTCON es i).graph.Walk a b →
      (strictLighterGraph es i).Reachable (slotVertex es a) (slotVertex es b) := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hadj _ ih =>
      have hadj' : thresholdAdj n (toRawEdges es) i.val a.val b.val = true := hadj
      dsimp only [thresholdAdj] at hadj'
      split_ifs at hadj' with hab hep hdiv
      · have hslot : slotVertex es a = slotVertex es b :=
          Fin.ext (by rw [slotVertex_val, slotVertex_val, hep])
        rw [hslot]
        exact ih
      · rw [Bool.and_eq_true] at hadj'
        have hlen := length_toRawEdges es
        let j : Fin es.length := ⟨a.val / 2, by omega⟩
        have hraw_j : (toRawEdges es).getD (a.val / 2) ⟨0, 0, 0⟩ =
            ⟨(es[j.val]).u.val, (es[j.val]).v.val, (es[j.val]).weight⟩ := rawEdges_getD es j
        have hne_j : (es[j.val]).u ≠ (es[j.val]).v := fun h => by
          obtain ⟨_, _, hne⟩ := of_decide_eq_true (hraw_j ▸ hadj'.1)
          exact hne (congrArg Fin.val h)
        have hlt_j : msfTieWeight es.length (es[j.val]).weight j.val <
            msfTieWeight es.length (es[i.val]).weight i.val := by
          have hlt := of_decide_eq_true hadj'.2
          rw [hraw_j, rawEdges_getD es i] at hlt
          simpa only [hlen] using hlt
        have hstep : (strictLighterGraph es i).Adj (slotVertex es a) (slotVertex es b) := by
          rw [strictLighterGraph_adj_iff]
          refine ⟨fun h => hep (by rw [← slotVertex_val, ← slotVertex_val, h]),
            j, hne_j, hlt_j, ?_⟩
          dsimp only [slotVertex]
          rcases Nat.mod_two_eq_zero_or_one a.val with ha0 | ha1 <;>
            rcases Nat.mod_two_eq_zero_or_one b.val with hb0 | hb1
          · omega
          · exact Or.inl ⟨by simp [ha0, j], by simp [hb1, ← hdiv, j]⟩
          · exact Or.inr ⟨by simp [hb0, ← hdiv, j], by simp [ha1, j]⟩
          · omega
        exact hstep.reachable.trans ih
  simpa only [rawThresholdUSTCON, slotVertex_even es i, slotVertex_odd es i] using hwalk w

private theorem thresholdUSTCON_reachable_of {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v →
      (rawThresholdUSTCON es i).graph.Reachable
        (rawThresholdUSTCON es i).s (rawThresholdUSTCON es i).t := by
  have hlen := length_toRawEdges es
  have heq_reach : ∀ a b : Fin (2 * (toRawEdges es).length),
      slotVertex es a = slotVertex es b → (rawThresholdUSTCON es i).graph.Reachable a b := by
    intro a b h
    by_cases hab : a = b
    · exact hab ▸ SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ?_
      change thresholdAdj n (toRawEdges es) i.val a.val b.val = true
      have hep : rawEdgeEndpoint (toRawEdges es) a.val = rawEdgeEndpoint (toRawEdges es) b.val := by
        rw [← slotVertex_val, ← slotVertex_val, h]
      simp [thresholdAdj, show a.val ≠ b.val from fun he => hab (Fin.ext he), hep]
  rintro ⟨w⟩
  have hwalk : ∀ {x y : Fin n}, (strictLighterGraph es i).Walk x y →
      ∀ a b : Fin (2 * (toRawEdges es).length),
        slotVertex es a = x → slotVertex es b = y →
        (rawThresholdUSTCON es i).graph.Reachable a b := by
    intro x y p
    induction p with
    | nil =>
      intro a b ha hb
      exact heq_reach a b (ha.trans hb.symm)
    | @cons x y z hadj _ ih =>
      intro a b ha hb
      obtain ⟨_, j, hne_j, hlt_j, hpair⟩ := (strictLighterGraph_adj_iff es i x y).mp hadj
      let uSlot : Fin (2 * (toRawEdges es).length) := ⟨2 * j.val, by omega⟩
      let vSlot : Fin (2 * (toRawEdges es).length) := ⟨2 * j.val + 1, by omega⟩
      have huSlot : slotVertex es uSlot = (es[j.val]).u := slotVertex_even es j uSlot.isLt
      have hvSlot : slotVertex es vSlot = (es[j.val]).v := slotVertex_odd es j vSlot.isLt
      have huv_adj : (rawThresholdUSTCON es i).graph.Adj uSlot vSlot := by
        change thresholdAdj n (toRawEdges es) i.val uSlot.val vSlot.val = true
        dsimp only [thresholdAdj]
        rw [ite_eq_right (show uSlot.val ≠ vSlot.val by
              dsimp only [uSlot, vSlot]
              omega)]
        split_ifs with h2 h3
        · rfl
        · rw [show uSlot.val / 2 = j.val by
              dsimp only [uSlot]
              omega, Bool.and_eq_true, rawEdgeValid, rawEdgeLighter, rawEdges_getD es j,
            rawEdges_getD es i, hlen, decide_eq_true_iff, decide_eq_true_iff]
          exact ⟨⟨(es[j.val]).u.isLt, (es[j.val]).v.isLt, fun h => hne_j (Fin.ext h)⟩, hlt_j⟩
        · exfalso
          dsimp only [uSlot, vSlot] at h3
          omega
      rcases hpair with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · exact (heq_reach a uSlot (ha.trans (hux.symm.trans huSlot.symm))).trans
          (huv_adj.reachable.trans (ih vSlot b (hvSlot.trans hvy) hb))
      · exact (heq_reach a vSlot (ha.trans (hvx.symm.trans hvSlot.symm))).trans
          (huv_adj.symm.reachable.trans (ih uSlot b (huSlot.trans huy) hb))
  exact hwalk w (rawThresholdUSTCON es i).s (rawThresholdUSTCON es i).t
    (slotVertex_even es i _) (slotVertex_odd es i _)

/-- Exact equivalence between `canonicalMSFMask` on raw edge lists and `canonicalThresholdMSF` on
`List (WeightedEdge n ℕ)`. -/
theorem canonicalMSFMask_map_weightedEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    (canonicalMSFMask n (es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩)).getD i.val false = true ↔
      (es[i.val]).u ≠ (es[i.val]).v ∧
        ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v := by
  change (canonicalMSFMask n (toRawEdges es)).getD i.val false = true ↔ _
  have hi : i.val < (toRawEdges es).length := by
    rw [length_toRawEdges]
    exact i.isLt
  have hget : (canonicalMSFMask n (toRawEdges es)).getD i.val false =
      canonicalMSFEdgeSelected n (toRawEdges es) i.val := by
    rw [canonicalMSFMask, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have hI : thresholdUSTCON n (toRawEdges es) i.val = rawThresholdUSTCON es i := by
    simp only [thresholdUSTCON, dite_eq_left hi, rawThresholdUSTCON]
  rw [hget, canonicalMSFEdgeSelected, dite_eq_left hi, hI, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, rel_edgePartition_iff_reachable, toSimpleGraph_graphEdges,
    show (toRawEdges es)[i.val]'hi =
      ⟨(es[i.val]).u.val, (es[i.val]).v.val, (es[i.val]).weight⟩ by simp [toRawEdges],
    rawEdgeValid, decide_eq_true_iff]
  have hreach := Iff.intro (thresholdUSTCON_reachable_imp es i) (thresholdUSTCON_reachable_of es i)
  rw [hreach]
  exact ⟨fun ⟨⟨_, _, hne⟩, hnr⟩ => ⟨fun h => hne (congrArg Fin.val h), hnr⟩,
    fun ⟨hne, hnr⟩ => ⟨⟨(es[i.val]).u.isLt, (es[i.val]).v.isLt, fun h => hne (Fin.ext h)⟩, hnr⟩⟩

end Cslib.Circuits.Boolean.ParallelMSF
