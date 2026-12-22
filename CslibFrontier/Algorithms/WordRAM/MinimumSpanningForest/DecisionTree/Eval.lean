/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Contraction.Threshold
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.Layout
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.IndexedEdges
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Tactic.UpdateSimp

/-!
# Canonicalization and Single-Component Decision-Tree Evaluation on the Word RAM

Implements `evalDecisionTreeProg` and caller-scratch `evalDecisionTreeWithSlotMapProg` as steps
toward Theorem 5.8 of [PettieRamachandran2002] (`Section 4.1, p. 23; Section 5.1, pp. 25–26`,
Corollary 5.6 and Theorem 5.8, `#8624`) for evaluating a precomputed optimal MSF decision tree
stored in `HoldsDTTable` on a vertex-compacted simple component `C` (`v ≤ r0` vertices,
`m = C.length` edges). Reuses `edgePairIdx`, `dtGraphMask`, `walkCompleteTree`, `HoldsDTTable`,
`DTTableInBounds`, and `testBit_eq_decide_shift_and` from `DecisionTree.Layout`, `HoldsIndexedEdges`
from `GraphOps.IndexedEdges`, `Memory.copy` from `ArrayOps`, `Memory.FramedTriple.iterate` from
`FramedLoop`, and `Contraction.Threshold` / `DecisionTree.Canonical` bridges.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DTQuery`: query handle (`tableBase`,
  `numVerts`, `numEdges`, `edgeBase`, `outBase`) encoded via `word_enc_structure`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DTScratchQuery`: query handle adding caller
  `slotMap` scratch buffer (`v.choose 2` words) encoded via `word_enc_structure`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeWithSlotMapProg`: Word-RAM
  evaluation using a caller-supplied reusable `slotMap` buffer in `O(m + optDepth C + 1)` time.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeWithSlotMapProgSafe`: native
  word-width safety predicate for `evalDecisionTreeWithSlotMapProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeProg`: Word-RAM program
  allocating `slotMap`, canonicalizing `C`, querying `HoldsDTTable`, walking the stored complete
  decision tree, and emitting the resulting MSF at `outBase` in `O(m + optDepth C + 1)` time.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeProgSafe`: native word-width
  safety predicate for `evalDecisionTreeProg`.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.dt_eval_msf_correct`: pure correctness bridge
  from `HoldsCompleteTree` + `MSFDT.Correct` on `endsOfMask` to `IsMinSpanningForest`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_evalDecisionTreeWithSlotMapProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeWithSlotMapProg_spec`: uniform
  `Realizes .exact` (`work = 0`) and `Memory.FramedTriple` specification with caller-supplied
  `slotMap` (`s'.frontier ≤ s.frontier + m`).
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_evalDecisionTreeProg`: uniform
  `Realizes .exact` certificate with `work = 0`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.evalDecisionTreeProg_spec`: `Memory.FramedTriple`
  specification proving `IsMinSpanningForest`, `Subperm`, `HoldsIndexedEdges`, space bound
  `s'.frontier ≤ s.frontier + v.choose 2 + m`, and time bound `≤ 15 * (m + optDepth C + 1)`.

## References

* [PettieRamachandran2002] Seth Pettie and Vijaya Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*, Journal of the ACM 49(1), 16–34, 2002.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest

/-! ## Section 1: Pure Decision-Tree Readout and Reindexing Bridges -/

private theorem edgePairIdx_sym2_eq {n : ℕ} (e₁ e₂ : IndexedEdge n)
    (hn1 : e₁.u ≠ e₁.v) (hn2 : e₂.u ≠ e₂.v)
    (he12 : edgePairIdx e₁.u.val e₁.v.val = edgePairIdx e₂.u.val e₂.v.val) :
    s(e₁.u, e₁.v) = s(e₂.u, e₂.v) := by
  have hord : ∀ e : IndexedEdge n, e.u ≠ e.v →
      ∃ p : Fin n × Fin n, p.1.val < p.2.val ∧
        Nat.pairIdx p.1.val p.2.val = edgePairIdx e.u.val e.v.val ∧ s(p.1, p.2) = s(e.u, e.v) := by
    intro e hne
    have := Fin.val_ne_of_ne hne
    by_cases h : e.u.val < e.v.val
    · exact ⟨(e.u, e.v), h, by simp [edgePairIdx, h], rfl⟩
    · exact ⟨(e.v, e.u), by grind, by simp [edgePairIdx, h], Sym2.eq_swap⟩
  obtain ⟨⟨a1, b1⟩, hp1, hi1, hs1⟩ := hord e₁ hn1
  obtain ⟨⟨a2, b2⟩, hp2, hi2, hs2⟩ := hord e₂ hn2
  have heq : (a1, b1) = (a2, b2) := by
    rw [← getElem_allPairs_pairIdx hp1, ← getElem_allPairs_pairIdx hp2]
    simp only [hi1.trans (he12.trans hi2.symm)]
  rw [← hs1, ← hs2, Prod.mk.inj heq |>.1, Prod.mk.inj heq |>.2]

private theorem endsOfMask_reindex_indexedEdges {v : ℕ} (C : List (IndexedEdge v))
    (hsimp : IsSimple (edgeEnds (C.map IndexedEdge.toWeighted))) :
    let pairs := C.map fun e => (e.u, e.v)
    let mask := dtGraphMask pairs
    mask < 2 ^ v.choose 2 ∧
    (maskEdgePairs v mask).length = C.length ∧
    optDepth (edgeEnds (C.map IndexedEdge.toWeighted)) = optDepth (endsOfMask v mask) ∧
    ∃ σ : Fin C.length ≃ Fin (maskEdgePairs v mask).length,
      (∀ k : Fin C.length,
        Nat.pairIdx ((maskEdgePairs v mask)[(σ k).val]).1.val
          ((maskEdgePairs v mask)[(σ k).val]).2.val =
          edgePairIdx C[k.val].u.val C[k.val].v.val) ∧
      (∀ k : Fin C.length,
        s(C[k.val].u, C[k.val].v) = endsOfMask v mask (σ k)) := by
  let pairs : List (Fin v × Fin v) := C.map fun e => (e.u, e.v)
  have hlen : pairs.length = C.length := List.length_map _
  have hsimp' := (isSimple_iff _).mp hsimp
  have hsimp_pairs : IsSimple (fun i : Fin pairs.length => s(pairs[i.val].1, pairs[i.val].2)) :=
    (isSimple_iff _).mpr
      ⟨fun i => by
        simpa [edgeEnds, pairs, IndexedEdge.toWeighted] using
          hsimp'.1 ⟨i.val, by simpa [pairs] using i.isLt⟩,
       fun i₁ i₂ he => Fin.ext (congrArg
        (Fin.val (n := (C.map IndexedEdge.toWeighted).length)) (hsimp'.2 (by
          simpa [edgeEnds, pairs, IndexedEdge.toWeighted] using he :
            edgeEnds (C.map IndexedEdge.toWeighted) ⟨i₁.val, by simpa [pairs] using i₁.isLt⟩ =
            edgeEnds (C.map IndexedEdge.toWeighted) ⟨i₂.val, by simpa [pairs] using i₂.isLt⟩)))⟩
  obtain ⟨hm_lt, hlen_mask, hopt_pairs, σp, hpidx, he_pairs⟩ :=
    endsOfMask_reindex_dtGraphMask pairs hsimp_pairs
  let σ₀ : Fin C.length ≃ Fin pairs.length := (Fin.castOrderIso hlen.symm).toEquiv
  have hopt_C : optDepth (edgeEnds (C.map IndexedEdge.toWeighted)) =
      optDepth (fun i : Fin pairs.length => s(pairs[i.val].1, pairs[i.val].2)) :=
    optDepth_reindex _ _ (Fin.castOrderIso (by simp [pairs])).toEquiv
      (Equiv.refl (Fin v)).toEmbedding
      fun i => by simp [edgeEnds, pairs, IndexedEdge.toWeighted, Fin.castOrderIso]
  exact ⟨hm_lt, hlen_mask.trans hlen, hopt_C.trans hopt_pairs, σ₀.trans σp,
    fun k => by simpa [σ₀, pairs, Fin.castOrderIso] using hpidx (σ₀ k),
    fun k => by simpa [σ₀, pairs, Fin.castOrderIso] using he_pairs (σ₀ k)⟩

/-- Correctness bridge from `HoldsCompleteTree` + `MSFDT.Correct` on `endsOfMask v mask` to
`Subperm` and `IsMinSpanningForest` on `C : List (IndexedEdge v)`. -/
theorem dt_eval_msf_correct {v mask d intBase leafBase : ℕ} {mem : ℕ → ℕ}
    {C : List (IndexedEdge v)} {T : MSFDT (maskEdgePairs v mask).length}
    (hcorr : T.Correct (endsOfMask v mask))
    (hhold : HoldsCompleteTree d intBase leafBase d 1 mem T)
    (σ : Fin C.length ≃ Fin (maskEdgePairs v mask).length)
    (hEnds : ∀ k : Fin C.length,
      s(C[k.val].u, C[k.val].v) = endsOfMask v mask (σ k)) :
    let e := (maskEdgePairs v mask).length
    let cmp : Fin e → Fin e → Bool := fun a b =>
      let i := σ.symm a
      let j := σ.symm b
      decide (C[i.val].weight < C[j.val].weight ∨
        (C[i.val].weight = C[j.val].weight ∧ i.val < j.val))
    let endNode := walkCompleteTree intBase leafBase mem cmp d 1
    let ansMask := mem (leafBase + (endNode - 2 ^ d))
    let F := ((List.finRange e).filter fun j => ansMask.testBit j.val).map
      fun j => C[(σ.symm j).val]
    F.Subperm C ∧
      IsMinSpanningForest (C.map IndexedEdge.toWeighted) (F.map IndexedEdge.toWeighted) := by
  classical
  let e := (maskEdgePairs v mask).length
  let Cw := C.map IndexedEdge.toWeighted
  have hCw_len : Cw.length = C.length := List.length_map _
  let σ' : Fin Cw.length ≃ Fin e := (Fin.castOrderIso hCw_len).toEquiv.trans σ
  let wC : Fin Cw.length → ℕ ×ₗ ℕ := edgeWeight Cw
  let wM : Fin e → ℕ ×ₗ ℕ := fun a => wC (σ'.symm a)
  let pC : Equiv.Perm (Fin Cw.length) := orderPerm wC (edgeWeight_injective Cw)
  let pM : Equiv.Perm (Fin e) := orderPerm wM ((edgeWeight_injective Cw).comp σ'.symm.injective)
  let cmp : Fin e → Fin e → Bool := fun a b =>
    decide (C[(σ.symm a).val].weight < C[(σ.symm b).val].weight ∨
      (C[(σ.symm a).val].weight = C[(σ.symm b).val].weight ∧ (σ.symm a).val < (σ.symm b).val))
  have hcmp : ∀ a b : Fin e, cmp a b = true ↔ (pM a).val < (pM b).val := fun a b => by
    simp [cmp, pM, orderPerm_lt_iff, wM, wC, edgeWeight, Prod.Lex.lt_iff, Cw, σ', Fin.castOrderIso,
      IndexedEdge.toWeighted]
  have hans : mem (leafBase + (walkCompleteTree intBase leafBase mem cmp d 1 - 2 ^ d)) =
      maskOfFinset (Cslib.Multigraph.msf (endsOfMask v mask) pM Finset.univ) :=
    ((MSFDT.correct_iff _ _).mp hcorr pM) ▸ (walkCompleteTree_eval pM cmp hcmp hhold).2.2
  have hmsf_eq : Cslib.Multigraph.msf (endsOfMask v mask) pM Finset.univ =
      (Cslib.Multigraph.msf (edgeEnds Cw) wC Finset.univ).map σ'.toEmbedding := by
    rw [← msf_congr_lt (edgeEnds Cw) pC wC Finset.univ
      (orderPerm_lt_iff wC (edgeWeight_injective Cw))]
    exact msf_reindex_perm _ _ σ' (Equiv.refl (Fin v)).toEmbedding
      (fun k => by
        simpa [edgeEnds, Cw, IndexedEdge.toWeighted, σ', Fin.castOrderIso] using
          hEnds (Fin.cast hCw_len k))
      pC pM fun a b => by simp [pC, pM, orderPerm_lt_iff, wM]
  set ansMask := mem (leafBase + (walkCompleteTree intBase leafBase mem cmp d 1 - 2 ^ d))
  have hF_perm_S : ((List.finRange e).filter fun j => ansMask.testBit j.val).Perm
      ((Cslib.Multigraph.msf (edgeEnds Cw) wC Finset.univ).toList.map σ'.toEmbedding) :=
    List.perm_of_nodup_nodup_toFinset_eq ((List.nodup_finRange e).filter _)
      ((Finset.nodup_toList _).map σ'.toEmbedding.injective) <| Finset.ext fun j => by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, List.mem_map,
          Finset.mem_toList, Equiv.coe_toEmbedding, hans, hmsf_eq, testBit_maskOfFinset,
          decide_eq_true_eq, Finset.mem_map]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨j.isLt, h⟩⟩
  have hF_sub : (((List.finRange e).filter fun j => ansMask.testBit j.val).map
      fun j => C[(σ.symm j).val]).Subperm C := by
    have hm := (List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange e)
      ((List.nodup_finRange C.length).map σ.injective) <| Finset.ext fun j => by
        simpa using ⟨σ.symm j, σ.apply_symm_apply j⟩).map fun j => C[(σ.symm j).val]
    rw [List.map_map, List.map_congr_left (g := fun i : Fin C.length => C[i.val])
      (fun _ _ => by simp), List.map_getElem_finRange] at hm
    exact (List.filter_sublist.map _).subperm.trans hm.subperm
  have hFw_perm : ((((List.finRange e).filter fun j => ansMask.testBit j.val).map
      fun j => C[(σ.symm j).val]).map IndexedEdge.toWeighted).Perm (msfEdges Cw wC) := by
    simpa [msfEdges, List.map_map, Cw, σ', Fin.castOrderIso, Function.comp_def] using
      hF_perm_S.map fun j => Cw[(σ'.symm j).val]
  have hU_sf := msfEdges_isSpanningForest Cw wC (edgeWeight_injective Cw)
  refine ⟨hF_sub, (isMinSpanningForest_iff_threshold_partition Cw _).mpr
    ⟨⟨hFw_perm.subperm.trans hU_sf.1, (Perm.isAcyclic_iff hFw_perm).mpr hU_sf.2.1,
      (Perm.edgePartition_eq hFw_perm).trans hU_sf.2.2⟩, fun t => ?_⟩⟩
  rw [Perm.edgePartition_eq (hFw_perm.filter _)]
  exact msfEdges_threshold_partition Cw wC
    (fun t => ⟨toLex (t + 1, 0), fun i => by simp [wC, edgeWeight, Prod.Lex.lt_iff]⟩) t

/-! ## Section 2: Word-RAM Structures and Step Realizations -/

private structure DTScanEnv where
  edgeBase : ℕ
  slotMap : ℕ
  deriving DecidableEq

private word_enc_structure encDTScanEnv : DTScanEnv where
  edgeBase : wordWords,
  slotMap : wordWords

private instance : WordEncoding DTScanEnv := ⟨2, encDTScanEnv⟩

private structure DTFillEnv where
  pairsBase : ℕ
  slotMap : ℕ
  origSlot : ℕ
  deriving DecidableEq

private word_enc_structure encDTFillEnv : DTFillEnv where
  pairsBase : wordWords,
  slotMap : wordWords,
  origSlot : wordWords

private instance : WordEncoding DTFillEnv := ⟨3, encDTFillEnv⟩

private structure DTWalkBranchArgs where
  edgeBase : ℕ
  jA : ℕ
  jB : ℕ
  node : ℕ
  deriving DecidableEq

private word_enc_structure encDTWalkBranchArgs : DTWalkBranchArgs where
  edgeBase : wordWords,
  jA : wordWords,
  jB : wordWords,
  node : wordWords

private instance : WordEncoding DTWalkBranchArgs := ⟨4, encDTWalkBranchArgs⟩

private structure DTWalkEnv where
  intBase : ℕ
  origSlot : ℕ
  edgeBase : ℕ
  deriving DecidableEq

private word_enc_structure encDTWalkEnv : DTWalkEnv where
  intBase : wordWords,
  origSlot : wordWords,
  edgeBase : wordWords

private instance : WordEncoding DTWalkEnv := ⟨3, encDTWalkEnv⟩

private structure DTEmitEnv where
  ansMask : ℕ
  origSlot : ℕ
  edgeBase : ℕ
  outBase : ℕ
  deriving DecidableEq

private word_enc_structure encDTEmitEnv : DTEmitEnv where
  ansMask : wordWords,
  origSlot : wordWords,
  edgeBase : wordWords,
  outBase : wordWords

private instance : WordEncoding DTEmitEnv := ⟨4, encDTEmitEnv⟩

private structure DTSetupOut where
  entryPtr : ℕ
  edgeCount : ℕ
  origSlot : ℕ
  slotMap : ℕ
  deriving DecidableEq

private word_enc_structure encDTSetupOut : DTSetupOut where
  entryPtr : wordWords,
  edgeCount : wordWords,
  origSlot : wordWords,
  slotMap : wordWords

private instance : WordEncoding DTSetupOut := ⟨4, encDTSetupOut⟩

private structure DTRunArgs where
  setup : DTSetupOut
  edgeBase : ℕ
  outBase : ℕ
  deriving DecidableEq

private word_enc_structure encDTRunArgs : DTRunArgs where
  setup : encDTSetupOut,
  edgeBase : wordWords,
  outBase : wordWords

private instance : WordEncoding DTRunArgs := ⟨6, encDTRunArgs⟩

private structure DTSetupArgs where
  tableBase : ℕ
  numVerts : ℕ
  numEdges : ℕ
  edgeBase : ℕ
  slotMap : ℕ
  deriving DecidableEq

private word_enc_structure encDTSetupArgs : DTSetupArgs where
  tableBase : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  slotMap : wordWords

private instance : WordEncoding DTSetupArgs := ⟨5, encDTSetupArgs⟩

/-- Query handle for single-component optimal decision-tree evaluation. -/
structure DTQuery where
  /-- Base address of precomputed decision-tree lookup table. -/
  tableBase : ℕ
  /-- Compacted vertex count `v ≤ r0`. -/
  numVerts : ℕ
  /-- Edge count `m`. -/
  numEdges : ℕ
  /-- Base address of stride-4 input `IndexedEdge` array. -/
  edgeBase : ℕ
  /-- Base address of stride-4 output `IndexedEdge` array. -/
  outBase : ℕ
  deriving DecidableEq

/-- Faithful five-word encoding of `DTQuery` as
`[tableBase, numVerts, numEdges, edgeBase, outBase]`. -/
word_enc_structure encDTQuery : DTQuery where
  tableBase : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  outBase : wordWords

/-- Registered `WordEncoding` instance for `DTQuery`. -/
instance : WordEncoding DTQuery := ⟨5, encDTQuery⟩

/-- Query handle for single-component optimal decision-tree evaluation using a caller-supplied
reusable `slotMap` scratch buffer of size `v.choose 2`. -/
structure DTScratchQuery where
  /-- Base address of precomputed decision-tree lookup table. -/
  tableBase : ℕ
  /-- Compacted vertex count `v ≤ r0`. -/
  numVerts : ℕ
  /-- Edge count `m`. -/
  numEdges : ℕ
  /-- Base address of stride-4 input `IndexedEdge` array. -/
  edgeBase : ℕ
  /-- Base address of stride-4 output `IndexedEdge` array. -/
  outBase : ℕ
  /-- Base address of caller-supplied `v.choose 2`-word edge-pair scratch buffer. -/
  slotMap : ℕ
  deriving DecidableEq

/-- Faithful six-word encoding of `DTScratchQuery` as
`[tableBase, numVerts, numEdges, edgeBase, outBase, slotMap]`. -/
word_enc_structure encDTScratchQuery : DTScratchQuery where
  tableBase : wordWords,
  numVerts : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  outBase : wordWords,
  slotMap : wordWords

/-- Registered `WordEncoding` instance for `DTScratchQuery`. -/
instance : WordEncoding DTScratchQuery := ⟨6, encDTScratchQuery⟩

private def copy4 (p : ℕ × ℕ) : Memory.Prog Unit :=
  Memory.copy (Prod.fst p) (Prod.snd p) 4

set_option realize.tidy true in
private theorem realizes_copy4 :
    Realizes .exact copy4 WordEncoding.encode WordEncoding.encode
      (fun w p s => Fits w 16 ∧ Prod.fst p + 4 ≤ s.frontier ∧ Prod.snd p + 4 ≤ s.frontier)
      (fun _ _ => 0) := by
  unfold copy4
  realize [realizes_copy]
  fits [h.1]

private def dtScanEdgeBody : (DTScanEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, k), mask) => do
    let u ← Memory.read (env.edgeBase + 4 * k)
    let v ← Memory.read (env.edgeBase + 4 * k + 1)
    if u < v then
      let p := v * (v - 1) / 2 + u
      Memory.write (env.slotMap + p) k
      pure (mask ||| (1 <<< p))
    else
      let p := u * (u - 1) / 2 + v
      Memory.write (env.slotMap + p) k
      pure (mask ||| (1 <<< p))

private def dtScanEdgeBodySafe (w : ℕ) : (DTScanEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, k), mask), s =>
    let u := s.mem (env.edgeBase + 4 * k)
    let v := s.mem (env.edgeBase + 4 * k + 1)
    let hi := if u < v then v else u
    Fits w 16 ∧ 1 ≤ hi ∧ Fits w (hi * (hi - 1)) ∧ Fits w (mask ||| (1 <<< edgePairIdx u v))

private theorem realizes_dtScanEdgeLoop : Realizes .exact
    (fun ((env, n), init) => forRangeFoldProg dtScanEdgeBody env n init)
    WordEncoding.encode WordEncoding.encode
    (fun w ((env, n), init) s =>
      forRangeFoldSafe dtScanEdgeBody dtScanEdgeBodySafe w env n init s)
    (fun _ _ => 0) :=
  realizes_forRangeFoldProg
    (by
      unfold dtScanEdgeBody
      realize with hv
      all_goals
        obtain ⟨h16, hhi, hmul, hor⟩ := h
        rcases hv with ⟨h1, h2, hv⟩
        simp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid, edgePairIdx,
          Nat.pairIdx, PFunctor.FreeM.bind_eq_bind, pure_bind] at h1 h2 hhi hmul hor hv
        try simp only [hc, ite_true, ite_false] at hhi hmul hor hv
        simp only [StateTransitionSpec.runClient_lift_bind',
          StateTransitionSpec.validHistory_cons, StateTransitionSpec.stepFn, Memory.write,
          Memory.valid] at hv
        first | exact hhi | decide | fits [hmem.frontier_fits])
    fun ((env, k), mask) _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _

private def dtFillOrigBody (x : DTFillEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let j := Prod.snd x
  let p ← Memory.read (env.pairsBase + j)
  let slot ← Memory.read (env.slotMap + p)
  Memory.write (env.origSlot + j) slot

private theorem realizes_dtFillOrigLoop : Realizes .exact
    (fun (env, n) => forRangeProg dtFillOrigBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold dtFillOrigBody
      realize with hv
      all_goals
        rcases hv with ⟨h1, h2, ⟨h3, _⟩, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1 h2 h3
        fits [hmem.frontier_fits])
    (fun _ _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _)
    fun _ _ _ _ _ h16 _ _ _ => h16

private def dtWalkBranch (d : DTWalkBranchArgs) : Memory.Prog ℕ := do
  let wA ← Memory.read (d.edgeBase + 4 * d.jA + 2)
  let wB ← Memory.read (d.edgeBase + 4 * d.jB + 2)
  if wA < wB then pure (2 * d.node)
  else if wA = wB then
    if d.jA < d.jB then pure (2 * d.node) else pure (2 * d.node + 1)
  else pure (2 * d.node + 1)

private def dtWalkBranchSafe (w : ℕ) (d : DTWalkBranchArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (2 * d.node + 1) ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dtWalkBranch d))

private theorem realizes_dtWalkBranch : Realizes .exact
    dtWalkBranch (WordEncoding.encode (α := DTWalkBranchArgs)) (WordEncoding.encode (α := ℕ))
    dtWalkBranchSafe (fun _ _ => 0) := by
  unfold dtWalkBranch
  realize with hv'
  all_goals
    obtain ⟨h16, hnode, _⟩ := h
    rcases hv' with ⟨h1, h2, _⟩
    dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1 h2
    fits [hmem.frontier_fits]

private def dtWalkStep (x : DTWalkEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let node := Prod.snd x
  let a ← Memory.read (env.intBase + 2 * (node - 1))
  let b ← Memory.read (env.intBase + 2 * (node - 1) + 1)
  let jA ← Memory.read (env.origSlot + a)
  let jB ← Memory.read (env.origSlot + b)
  dtWalkBranch ⟨env.edgeBase, jA, jB, node⟩

private def dtWalkStepSafe (w : ℕ) (x : DTWalkEnv × ℕ) (s : Memory.State) : Prop :=
  Fits w 16 ∧ 1 ≤ Prod.snd x ∧ Fits w (2 * Prod.snd x + 1) ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dtWalkStep x))

private theorem realizes_dtWalkStep : Realizes .exact
    dtWalkStep
    (appendWords (WordEncoding.encode (α := DTWalkEnv)) (WordEncoding.encode (α := ℕ)))
    (WordEncoding.encode (α := ℕ)) dtWalkStepSafe (fun _ _ => 0) := by
  unfold dtWalkStep
  realize [realizes_dtWalkBranch] with hv'
  all_goals
    obtain ⟨h16, h1, hnode, _⟩ := h
    rcases hv' with ⟨h1', h2', h3', h4', hbr⟩
    dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1' h2' h3' h4'
    first | exact h1 | exact ⟨h16, hnode, hbr⟩ | fits [hmem.frontier_fits]

private def dtEmitBody (x : (DTEmitEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let slot ← Memory.read (x.1.1.origSlot + x.1.2)
  if (x.1.1.ansMask >>> x.1.2) &&& 1 = 1 then
    copy4 (x.1.1.edgeBase + 4 * slot, x.1.1.outBase + 4 * x.2)
    pure (x.2 + 1)
  else
    pure x.2

private def dtEmitBodySafe (w : ℕ) (x : (DTEmitEnv × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  ((x.1.1.ansMask >>> x.1.2) &&& 1 = 1 →
    x.1.1.edgeBase + 4 * s.mem (x.1.1.origSlot + x.1.2) + 4 ≤ s.frontier ∧
    x.1.1.outBase + 4 * x.2 + 4 ≤ s.frontier)

private theorem realizes_dtEmitLoop : Realizes .exact
    (fun ((env, n), init) => forRangeFoldProg dtEmitBody env n init)
    WordEncoding.encode WordEncoding.encode
    (fun w ((env, n), init) s => forRangeFoldSafe dtEmitBody dtEmitBodySafe w env n init s)
    (fun _ _ => 0) :=
  realizes_forRangeFoldProg
    (by
      unfold dtEmitBody
      realize [realizes_copy4] with hv
      all_goals
        obtain ⟨h16, hcopy⟩ := h
        rcases hv with ⟨h1, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1
        first
        | exact (hcopy hc).1
        | exact (hcopy hc).2
        | fits [hmem.frontier_fits, (hcopy hc).1, (hcopy hc).2]
        | fits [hmem.frontier_fits])
    fun _ _ => memoryCost_bind' .. ▸ Nat.le_add_right 1 _

private def evalDTSetupWithSlotMap (d : DTSetupArgs) : Memory.Prog DTSetupOut := do
  let mask ← forRangeFoldProg dtScanEdgeBody ⟨d.edgeBase, d.slotMap⟩ d.numEdges 0
  let entryPtr ← Memory.read (d.tableBase + mask)
  let e ← Memory.read entryPtr
  let origSlot ← Memory.allocDirty e
  pure ⟨entryPtr, e, origSlot, d.slotMap⟩

private def evalDTSetupWithSlotMapSafe (w : ℕ) (d : DTSetupArgs) (s : Memory.State) : Prop :=
  let mask := (Memory.spec 0).clientResult s
    (forRangeFoldProg dtScanEdgeBody ⟨d.edgeBase, d.slotMap⟩ d.numEdges 0)
  let s1 := (Memory.spec 0).clientState s
    (forRangeFoldProg dtScanEdgeBody ⟨d.edgeBase, d.slotMap⟩ d.numEdges 0)
  let entryPtr := s1.mem (d.tableBase + mask)
  let e := s1.mem entryPtr
  Fits w 16 ∧ 1 ≤ d.numVerts ∧ Fits w (d.numVerts * (d.numVerts - 1)) ∧
  Fits w (d.tableBase + mask) ∧ Fits w (s1.frontier + e) ∧
  d.tableBase + mask < s1.frontier ∧ entryPtr < s1.frontier ∧
  forRangeFoldSafe dtScanEdgeBody dtScanEdgeBodySafe w ⟨d.edgeBase, d.slotMap⟩ d.numEdges 0 s

set_option realize.tidy true in
private theorem realizes_evalDTSetupWithSlotMap : Realizes .exact
    evalDTSetupWithSlotMap (WordEncoding.encode (α := DTSetupArgs))
    (WordEncoding.encode (α := DTSetupOut)) evalDTSetupWithSlotMapSafe (fun _ _ => 0) := by
  unfold evalDTSetupWithSlotMap
  realize [realizes_dtScanEdgeLoop]

private def evalDTRunTree (d : DTRunArgs) : Memory.Prog ℕ := do
  forRangeProg dtFillOrigBody
    ⟨d.setup.entryPtr + 2, d.setup.slotMap, d.setup.origSlot⟩ d.setup.edgeCount
  let depth ← Memory.read (d.setup.entryPtr + 1)
  let node ← iterate dtWalkStep
    ⟨d.setup.entryPtr + 2 + d.setup.edgeCount, d.setup.origSlot, d.edgeBase⟩ depth 1
  let ansMask ← Memory.read
    (d.setup.entryPtr + 2 + d.setup.edgeCount + 2 * ((1 <<< depth) - 1) + (node - (1 <<< depth)))
  forRangeFoldProg dtEmitBody
    ⟨ansMask, d.setup.origSlot, d.edgeBase, d.outBase⟩ d.setup.edgeCount 0

private def evalDTRunTreeSafe (w : ℕ) (d : DTRunArgs) (s : Memory.State) : Prop :=
  let fillEnv : DTFillEnv := ⟨d.setup.entryPtr + 2, d.setup.slotMap, d.setup.origSlot⟩
  let s1 := (Memory.spec 0).clientState s (forRangeProg dtFillOrigBody fillEnv d.setup.edgeCount)
  let depth := s1.mem (d.setup.entryPtr + 1)
  let walkEnv : DTWalkEnv :=
    ⟨d.setup.entryPtr + 2 + d.setup.edgeCount, d.setup.origSlot, d.edgeBase⟩
  let node := (Memory.spec 0).clientResult s1 (iterate dtWalkStep walkEnv depth 1)
  let s2 := (Memory.spec 0).clientState s1 (iterate dtWalkStep walkEnv depth 1)
  let pow2d := 1 <<< depth
  let intBase := d.setup.entryPtr + 2 + d.setup.edgeCount
  let leafAddr := intBase + 2 * (pow2d - 1) + (node - pow2d)
  let ansMask := s2.mem leafAddr
  Fits w 16 ∧ Fits w pow2d ∧ pow2d ≤ node ∧ Fits w (intBase + 2 * (pow2d - 1)) ∧
  Fits w (d.setup.entryPtr + 2 + d.setup.edgeCount) ∧ Fits w ansMask ∧ Fits w leafAddr ∧
  d.setup.entryPtr + 1 < s1.frontier ∧ leafAddr < s2.frontier ∧
  iterationSafe dtWalkStep dtWalkStepSafe w walkEnv depth 1 s1 ∧
  forRangeFoldSafe dtEmitBody dtEmitBodySafe w
    ⟨ansMask, d.setup.origSlot, d.edgeBase, d.outBase⟩ d.setup.edgeCount 0 s2

set_option realize.tidy true in
private theorem realizes_evalDTRunTree : Realizes .exact
    evalDTRunTree (WordEncoding.encode (α := DTRunArgs)) (WordEncoding.encode (α := ℕ))
    evalDTRunTreeSafe (fun _ _ => 0) := by
  unfold evalDTRunTree
  set_option realize.stageLoopEnv true in
  realize [realizes_dtFillOrigLoop, realizes_dtWalkStep, realizes_dtEmitLoop]
  all_goals
    obtain ⟨h16, hp, hle, hlt, hint, ham, hla, hd1, hl, hw, he⟩ := h
    first
    | simpa [Nat.shiftLeft_eq] using Nat.one_le_two_pow
    | fits


/-- Evaluates the precomputed optimal decision tree on a vertex-compacted simple graph `C_i`
using a caller-supplied `slotMap` buffer of size `d.numVerts.choose 2`, emitting `F_i` at
`d.outBase` and returning `|F_i|` in `O(m_i + optDepth C_i + 1)` time with `work = 0`. -/
def evalDecisionTreeWithSlotMapProg (d : DTScratchQuery) : Memory.Prog ℕ := do
  if d.numEdges = 0 then pure 0
  else if d.numEdges = 1 then
    copy4 (d.edgeBase, d.outBase)
    pure 1
  else
    let st ← evalDTSetupWithSlotMap ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, d.slotMap⟩
    evalDTRunTree ⟨st, d.edgeBase, d.outBase⟩

/-- Native safety domain for `evalDecisionTreeWithSlotMapProg`. -/
def evalDecisionTreeWithSlotMapProgSafe (w : ℕ) (d : DTScratchQuery) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  (d.numEdges = 1 → d.edgeBase + 4 ≤ s.frontier ∧ d.outBase + 4 ≤ s.frontier) ∧
  (d.numEdges ≠ 0 → d.numEdges ≠ 1 →
    let setupArgs : DTSetupArgs :=
      ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, d.slotMap⟩
    let st := (Memory.spec 0).clientResult s (evalDTSetupWithSlotMap setupArgs)
    let s1 := (Memory.spec 0).clientState s (evalDTSetupWithSlotMap setupArgs)
    evalDTSetupWithSlotMapSafe w setupArgs s ∧
    evalDTRunTreeSafe w ⟨st, d.edgeBase, d.outBase⟩ s1)

set_option realize.tidy true in
/-- Uniform `Realizes .exact` certificate for `evalDecisionTreeWithSlotMapProg` with
`work = 0`. -/
theorem realizes_evalDecisionTreeWithSlotMapProg : Realizes .exact
    evalDecisionTreeWithSlotMapProg (WordEncoding.encode (α := DTScratchQuery))
    (WordEncoding.encode (α := ℕ)) evalDecisionTreeWithSlotMapProgSafe (fun _ _ => 0) := by
  unfold evalDecisionTreeWithSlotMapProg
  realize [realizes_copy4, realizes_evalDTSetupWithSlotMap, realizes_evalDTRunTree]
  all_goals
    obtain ⟨h16, h1, h2⟩ := h
    first
    | exact (h1 ‹_›).1
    | exact (h1 ‹_›).2
    | exact (h2 ‹_› ‹_›).1
    | exact (h2 ‹_› ‹_›).2
    | fits

/-- Evaluates the precomputed optimal decision tree on a vertex-compacted simple graph `C_i`,
emitting `F_i` at `d.outBase` and returning `|F_i|` in `O(m_i + optDepth C_i + 1)` time with
`work = 0`. -/
def evalDecisionTreeProg (d : DTQuery) : Memory.Prog ℕ := do
  if d.numEdges = 0 then pure 0
  else if d.numEdges = 1 then
    copy4 (d.edgeBase, d.outBase)
    pure 1
  else
    let slotMap ← Memory.allocDirty (d.numVerts * (d.numVerts - 1) / 2)
    let st ← evalDTSetupWithSlotMap ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, slotMap⟩
    evalDTRunTree ⟨st, d.edgeBase, d.outBase⟩

/-- Native safety domain for `evalDecisionTreeProg`. -/
def evalDecisionTreeProgSafe (w : ℕ) (d : DTQuery) (s : Memory.State) : Prop :=
  Fits w 16 ∧
  (d.numEdges = 1 → d.edgeBase + 4 ≤ s.frontier ∧ d.outBase + 4 ≤ s.frontier) ∧
  (d.numEdges ≠ 0 → d.numEdges ≠ 1 →
    let maxE := d.numVerts * (d.numVerts - 1) / 2
    let slotMap := s.frontier
    let s0 : Memory.State := ⟨s.mem, s.frontier + maxE⟩
    let setupArgs : DTSetupArgs := ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, slotMap⟩
    let st := (Memory.spec 0).clientResult s0 (evalDTSetupWithSlotMap setupArgs)
    let s1 := (Memory.spec 0).clientState s0 (evalDTSetupWithSlotMap setupArgs)
    1 ≤ d.numVerts ∧ Fits w d.numVerts ∧ Fits w (d.numVerts * (d.numVerts - 1)) ∧
    Fits w maxE ∧ Fits w (s.frontier + maxE) ∧
    evalDTSetupWithSlotMapSafe w setupArgs s0 ∧
    evalDTRunTreeSafe w ⟨st, d.edgeBase, d.outBase⟩ s1)

set_option realize.tidy true in
/-- Uniform `Realizes .exact` certificate for `evalDecisionTreeProg` with `work = 0`. -/
theorem realizes_evalDecisionTreeProg : Realizes .exact
    evalDecisionTreeProg (WordEncoding.encode (α := DTQuery)) (WordEncoding.encode (α := ℕ))
    evalDecisionTreeProgSafe (fun _ _ => 0) := by
  unfold evalDecisionTreeProg
  realize [realizes_copy4, realizes_evalDTSetupWithSlotMap, realizes_evalDTRunTree]
  all_goals
    obtain ⟨h16, h1, h2⟩ := h
    first
    | exact (h1 ‹_›).1
    | exact (h1 ‹_›).2
    | exact (h2 ‹_› ‹_›).1
    | exact (h2 ‹_› ‹_›).2.2.1
    | exact (h2 ‹_› ‹_›).2.2.2.2.2.1
    | exact (h2 ‹_› ‹_›).2.2.2.2.2.2
    | fits

/-! ## Section 3: Specifications for Setup, Tree Walk, Emission, and Main Evaluation -/

private theorem copy4_edge_spec {w v : ℕ} {C : List (IndexedEdge v)} {s : Memory.State}
    (hwf : Memory.WellFormed w s) {edgeBase dst srcIdx : ℕ} (hsrc_lt : srcIdx < C.length)
    (hin : HoldsIndexedEdges edgeBase C s.mem)
    (hdisj : edgeBase + 4 * srcIdx + 4 ≤ dst ∨ dst + 4 ≤ edgeBase + 4 * srcIdx)
    (hsrc : edgeBase + 4 * srcIdx + 4 ≤ s.frontier) (hdst : dst + 4 ≤ s.frontier) :
    Memory.FramedTriple w s (copy4 (edgeBase + 4 * srcIdx, dst)) 8 (Set.Ico dst (dst + 4))
      fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        HoldsIndexedEdges dst [C[srcIdx]] s'.mem := by
  refine ((Memory.FramedTriple.copy hdisj hsrc hdst (fun _ _ => hwf.mem_fits _)
    (Q := fun _ s' => s' = ⟨ArrayCopy.copyPrefix s.mem (edgeBase + 4 * srcIdx) dst 4, s.frontier⟩)
    rfl).wellFormed hwf).mono le_rfl fun _ s' ⟨hs', hwf'⟩ => by
      subst hs'
      refine ⟨rfl, hwf', fun i hi => ?_⟩
      obtain rfl : i = 0 := by simpa using hi
      obtain ⟨hu, hv, hw, hid⟩ := hin srcIdx hsrc_lt
      have hrd {q} (hq : q < 4) :=
        ArrayCopy.copyPrefix_read (mem := s.mem) (src := edgeBase + 4 * srcIdx) (dst := dst) hq
      exact ⟨by simpa [Nat.add_zero] using (hrd (by decide : 0 < 4)).trans hu,
        by simpa [hrd (by decide : 1 < 4)] using hv,
        by simpa [hrd (by decide : 2 < 4)] using hw,
        by simpa [hrd (by decide : 3 < 4)] using hid⟩

private theorem walkCompleteTree_bounds {e dInit intBase leafBase : ℕ} {mem : ℕ → ℕ}
    (cmp : Fin e → Fin e → Bool) :
    ∀ {d node : ℕ} {T : MSFDT e},
      HoldsCompleteTree dInit intBase leafBase d node mem T →
      2 ^ dInit ≤ walkCompleteTree intBase leafBase mem cmp d node ∧
      walkCompleteTree intBase leafBase mem cmp d node < 2 ^ (dInit + 1)
  | 0, _, .node _ _ _ _, h => absurd h holdsCompleteTree_zero_node
  | 0, _, .leaf _, h => ⟨(holdsCompleteTree_leaf.mp h).1, (holdsCompleteTree_leaf.mp h).2.1⟩
  | _ + 1, _, .leaf _, h => absurd h holdsCompleteTree_succ_leaf
  | d + 1, node, .node a b l r, h => by
    obtain ⟨_, _, ha_m, hb_m, hl, hr⟩ := holdsCompleteTree_node.mp h
    dsimp only [walkCompleteTree]
    rw [dite_eq_left ⟨ha_m ▸ a.isLt, hb_m ▸ b.isLt⟩]
    split_ifs
    · exact walkCompleteTree_bounds cmp hl
    · exact walkCompleteTree_bounds cmp hr

private def DTScanSlotInv {v : ℕ} (w slotMap : ℕ) (C : List (IndexedEdge v))
    (s : Memory.State) (k curMask : ℕ) (t : Memory.State) : Prop :=
  (curMask = dtGraphMask ((C.take k).map fun e => (e.u, e.v)) ∧
    t.frontier = s.frontier ∧
    ∀ i (_ : i < k), ∀ (hiC : i < C.length),
      t.mem (slotMap + edgePairIdx (C[i]'hiC).u.val (C[i]'hiC).v.val) = i) ∧
  Memory.WellFormed w t

private theorem evalDTSetupWithSlotMap_spec {w r0 tableFrontier : ℕ} {d : DTSetupArgs}
    {C : List (IndexedEdge d.numVerts)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hvr : d.numVerts ≤ r0) (hm_eq : d.numEdges = C.length) (hm_ge : 2 ≤ C.length)
    (hsimp : IsSimple (edgeEnds (C.map IndexedEdge.toWeighted)))
    (hin : HoldsIndexedEdges d.edgeBase C s.mem)
    (hin_lt : d.edgeBase + 4 * C.length ≤ s.frontier)
    (htab : HoldsDTTable r0 d.tableBase s.mem)
    (hbnd : DTTableInBounds r0 d.tableBase tableFrontier s.mem)
    (htab_fr : tableFrontier ≤ s.frontier)
    (hslot_lt : d.slotMap + d.numVerts.choose 2 ≤ s.frontier)
    (hslot_disj_in :
      d.edgeBase + 4 * C.length ≤ d.slotMap ∨ d.slotMap + d.numVerts.choose 2 ≤ d.edgeBase)
    (hslot_disj_tab : ∀ a < tableFrontier,
      ¬(d.slotMap ≤ a ∧ a < d.slotMap + d.numVerts.choose 2))
    (hfit_mul : Fits w (d.numVerts * (d.numVerts - 1)))
    (hfit : Fits w (s.frontier + C.length)) :
    Memory.FramedTriple w s (evalDTSetupWithSlotMap d) (3 * C.length + 3)
      (Set.Ico d.slotMap (d.slotMap + d.numVerts.choose 2)) fun res s' =>
      evalDTSetupWithSlotMapSafe w d s ∧
      s'.frontier = s.frontier + C.length ∧
      Memory.WellFormed w s' ∧
      res.slotMap = d.slotMap ∧
      res.origSlot = s.frontier ∧
      res.entryPtr = s.mem (d.tableBase + dtGraphMask (C.map fun e => (e.u, e.v))) ∧
      res.edgeCount = C.length ∧
      (∀ k (hk : k < C.length),
        s'.mem (res.slotMap + edgePairIdx C[k].u.val C[k].v.val) = k) := by
  have hbnd' := (dtTableInBounds_iff _ _ _ _).mp hbnd
  have hsimp' := (isSimple_iff _).mp hsimp
  have hno : ∀ e ∈ C, e.u ≠ e.v := fun e he => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    simpa [edgeEnds, IndexedEdge.toWeighted] using hsimp'.1 ⟨j, by simpa using hj⟩
  let mask := dtGraphMask (C.map fun e => (e.u, e.v))
  let S_scan : Set ℕ := Set.Ico d.slotMap (d.slotMap + d.numVerts.choose 2)
  obtain ⟨hsafe_loop, hft_scan⟩ := forRangeFoldProg_framed
    (body := dtScanEdgeBody) (bodySafe := dtScanEdgeBodySafe)
    (env := ⟨d.edgeBase, d.slotMap⟩) (c := 3) (n := C.length) (init := 0) (S := S_scan)
    (DTScanSlotInv w d.slotMap C s)
    ⟨⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hwf⟩
    (fun {k} hk curMask t ⟨⟨hmask_eq, htfr, hslots⟩, hwt⟩ hmod => by
      obtain ⟨hu, hv, _, _⟩ :=
        (hin.congr fun a _ _ => hmod.mem_eq_of_not_mem (by omega) (by region_omega)) k hk
      dsimp only at hu hv
      let u := C[k].u.val
      let vv := C[k].v.val
      let p := edgePairIdx u vv
      have hne : u ≠ vv := Fin.val_ne_of_ne (hno _ (List.getElem_mem hk))
      have hp_lt : p < d.numVerts.choose 2 := by grind [C[k].u.isLt, C[k].v.isLt]
      have hhi_le : (if u < vv then vv else u) ≤ d.numVerts := by grind
      have hlt_2e : curMask ||| (1 <<< p) < 2 ^ d.numVerts.choose 2 :=
        Nat.or_lt_two_pow (hmask_eq ▸ dtGraphMask_lt _ fun e he => by
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          exact hno e₀ (List.mem_of_mem_take he₀))
          (Nat.one_shiftLeft p ▸ Nat.pow_lt_pow_right (by decide) hp_lt)
      have hstep : Memory.FramedTriple w t
          (Memory.write (d.slotMap + p) k >>= fun _ => pure (curMask ||| (1 <<< p))) 1 S_scan
          (fun m' t' => m' = dtGraphMask ((C.take (k + 1)).map fun e => (e.u, e.v)) ∧
            t'.frontier = s.frontier ∧ ∀ i (_ : i < k + 1) (hiC : i < C.length),
              t'.mem (d.slotMap + edgePairIdx (C[i]'hiC).u.val (C[i]'hiC).v.val) = i) := by
        framed_walk
        refine ⟨by
            rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
              List.map_singleton]
            simp [hmask_eq, p, u, vv],
          htfr, fun i hi hiC => ?_⟩
        rcases eq_or_ne i k with rfl | hist
        · update_simp [p, u, vv]
        · have hp_ne : edgePairIdx (C[i]'hiC).u.val (C[i]'hiC).v.val ≠ p := fun heq =>
            hist (congrArg Fin.val (hsimp'.2 (by
              simpa [edgeEnds, IndexedEdge.toWeighted] using edgePairIdx_sym2_eq _ _
                (hno _ (List.getElem_mem hiC)) (hno _ (List.getElem_mem hk)) heq :
              edgeEnds (C.map IndexedEdge.toWeighted) ⟨i, (List.length_map _).symm ▸ hiC⟩ =
              edgeEnds (C.map IndexedEdge.toWeighted) ⟨k, (List.length_map _).symm ▸ hk⟩)))
          update_simp
          exact hslots i (by omega) hiC
      refine ⟨by
          simp only [dtScanEdgeBodySafe, hu, hv]
          exact ⟨h16, by split_ifs <;> omega,
            hfit_mul.of_le (Nat.mul_le_mul hhi_le (Nat.sub_le_sub_right hhi_le 1)),
            hwt.frontier_fits.of_le ((hlt_2e.le.trans (Nat.pow_le_pow_right (by decide)
              (Nat.choose_le_choose 2 hvr))).trans
              ((Nat.le_add_left _ _).trans (hbnd'.1.trans (htfr.symm ▸ htab_fr))))⟩,
        Memory.FramedTriple.wellFormed hwt ?_⟩
      dsimp only [dtScanEdgeBody]
      refine .read_bind (by omega) (.read_bind (by omega) ?_)
      rw [hu, hv]
      exact .ite (fun huv => (show vv * (vv - 1) / 2 + u = p by
          simp [p, u, vv, edgePairIdx, huv]).symm ▸ hstep)
        fun huv => (show u * (u - 1) / 2 + vv = p by
          simp [p, u, vv, edgePairIdx, huv]).symm ▸ hstep)
    fun _ _ h _ => h
  obtain ⟨scanMask, s1, hscan_eq, hs1_eq, hft_scan_eq, hmod_scan,
      ⟨hscan_mask, hs1_fr, hslots_s1⟩, hwf1⟩ := hft_scan.exists_eq
  rw [List.take_of_length_le le_rfl] at hscan_mask
  obtain ⟨hmask_lt_v, hlen_mask, _, _⟩ := endsOfMask_reindex_indexedEdges C hsimp
  obtain ⟨hmask_lt_r0, hep_e, _, _⟩ := holdsDTTable_for_le htab hvr hmask_lt_v
  have hbnd_m := hbnd'.2 mask hmask_lt_r0
  have htb_lt_tab : d.tableBase + scanMask < tableFrontier := by grind [hbnd'.1]
  have hep_s1 : s1.mem (d.tableBase + scanMask) = s.mem (d.tableBase + mask) := by
    rw [hmod_scan.mem_eq_of_not_mem (by omega) (hslot_disj_tab _ htb_lt_tab), hscan_mask]
  have hep_lt_tab : s1.mem (d.tableBase + scanMask) < tableFrontier := by
    grind [Nat.one_le_two_pow (n := s.mem (s.mem (d.tableBase + mask) + 1))]
  have he_s1 : s1.mem (s1.mem (d.tableBase + scanMask)) = C.length := by
    rw [hep_s1, hmod_scan.mem_eq_of_not_mem (by omega)
      (hslot_disj_tab _ (hep_s1 ▸ hep_lt_tab)), hep_e, hlen_mask]
  have hfit_e : Fits w (s1.frontier + s1.mem (s1.mem (d.tableBase + scanMask))) := by
    rwa [hs1_fr, he_s1]
  unfold evalDTSetupWithSlotMap
  rw [hm_eq]
  framed_walk
  exact ⟨by
      dsimp only [evalDTSetupWithSlotMapSafe]
      rw [hm_eq, hscan_eq, hs1_eq]
      exact ⟨h16, (C[0]'(by omega)).u.pos, hfit_mul, by fits, hfit_e,
        by omega, hep_lt_tab.trans_le (by omega), hsafe_loop⟩,
    by rw [hs1_fr, he_s1], ⟨hfit_e, hwf1.mem_fits⟩, rfl, hs1_fr, hep_s1, he_s1,
    fun k hk => hslots_s1 k hk hk⟩

private theorem forRange_dtFillOrig_spec {w e pairsBase slotMap origSlot : ℕ}
    {v : ℕ} {C : List (IndexedEdge v)} (σ : Fin C.length ≃ Fin e)
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (he_len : e = C.length)
    (hpairs_lt : pairsBase + e ≤ s.frontier)
    (horig_lt : origSlot + e ≤ s.frontier)
    (hslot_lt : ∀ j < e, slotMap + s.mem (pairsBase + j) < s.frontier)
    (hdisj_s : ∀ j < e, ¬(origSlot ≤ slotMap + s.mem (pairsBase + j) ∧
      slotMap + s.mem (pairsBase + j) < origSlot + e))
    (hdisj_p : ∀ j < e, ¬(origSlot ≤ pairsBase + j ∧ pairsBase + j < origSlot + e))
    (horig_val : ∀ j (hj : j < e),
      s.mem (slotMap + s.mem (pairsBase + j)) = (σ.symm ⟨j, hj⟩).val) :
    let env : DTFillEnv := ⟨pairsBase, slotMap, origSlot⟩
    let prog := forRangeProg dtFillOrigBody env e
    Memory.FramedTriple w s prog (3 * e) (Set.Ico origSlot (origSlot + e)) fun _ s' =>
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      ∀ j (hj : j < e), s'.mem (origSlot + j) = (σ.symm ⟨j, hj⟩).val := by
  intro env prog
  let S : Set ℕ := Set.Ico origSlot (origSlot + e)
  refine forRangeProg_framed_triple (S := S) (c := 3)
    (fun k t => (t.frontier = s.frontier ∧
      ∀ j (_ : j < k), ∀ (hje : j < e), t.mem (origSlot + j) = (σ.symm ⟨j, hje⟩).val) ∧
      Memory.WellFormed w t)
    ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hwf⟩
    (fun k hk t ⟨⟨htfr, hpref⟩, hwt⟩ hmod => by
      have hslot_k : slotMap + s.mem (pairsBase + k) < t.frontier := htfr ▸ hslot_lt k hk
      refine Memory.FramedTriple.wellFormed hwt ?_
      dsimp only [dtFillOrigBody, env]
      framed_walk [hmod.mem_eq_of_not_mem (by omega) (hdisj_p k hk),
        hmod.mem_eq_of_not_mem (hslot_lt k hk) (hdisj_s k hk)]
      · fits
      refine ⟨htfr, fun j hj hje => if hjk : j = k then by
          subst hjk
          update_simp
          exact horig_val j hje
        else by
          update_simp
          exact hpref j (by omega) hje⟩)
    fun _ ⟨⟨hfr, hvals⟩, hwf'⟩ _ => ⟨hfr, hwf', fun j hj => hvals j hj hj⟩

private theorem iterate_dtWalkStep_spec {w v dInit intBase leafBase edgeBase origSlot : ℕ}
    {C : List (IndexedEdge v)} {mask : ℕ} {T : MSFDT (maskEdgePairs v mask).length}
    {s : Memory.State} (σ : Fin C.length ≃ Fin (maskEdgePairs v mask).length)
    (hC_len : C.length = (maskEdgePairs v mask).length)
    (hhold : HoldsCompleteTree dInit intBase leafBase dInit 1 s.mem T)
    (h16 : Fits w 16) (h2d_fit : Fits w (2 ^ (dInit + 1)))
    (hint_lt : intBase + 2 * (2 ^ dInit - 1) ≤ s.frontier)
    (horig_lt : origSlot + (maskEdgePairs v mask).length ≤ s.frontier)
    (horig_val : ∀ j (hj : j < (maskEdgePairs v mask).length),
      s.mem (origSlot + j) = (σ.symm ⟨j, hj⟩).val)
    (hin : HoldsIndexedEdges edgeBase C s.mem)
    (hin_lt : edgeBase + 4 * C.length ≤ s.frontier) :
    let env : DTWalkEnv := ⟨intBase, origSlot, edgeBase⟩
    let cmp : Fin (maskEdgePairs v mask).length → Fin (maskEdgePairs v mask).length → Bool :=
      fun a b =>
        let i := σ.symm a
        let j := σ.symm b
        decide (C[i.val].weight < C[j.val].weight ∨
          (C[i.val].weight = C[j.val].weight ∧ i.val < j.val))
    let prog := iterate dtWalkStep env dInit 1
    iterationSafe dtWalkStep dtWalkStepSafe w env dInit 1 s ∧
    Memory.FramedTriple w s prog (6 * dInit) ∅ fun node s' =>
      s' = s ∧ node = walkCompleteTree intBase leafBase s.mem cmp dInit 1 := by
  intro env cmp prog
  let inv (k node : ℕ) (t : Memory.State) : Prop :=
    t = s ∧ node < 2 ^ (k + 1) ∧
    ∃ T' : MSFDT (maskEdgePairs v mask).length,
      HoldsCompleteTree dInit intBase leafBase (dInit - k) node s.mem T' ∧
      walkCompleteTree intBase leafBase s.mem cmp (dInit - k) node =
        walkCompleteTree intBase leafBase s.mem cmp dInit 1
  refine Memory.FramedTriple.iterate (S := ∅) (c := 6) inv
    ⟨rfl, by decide, T, by simpa using hhold, by simp⟩
    (fun k hk node t ⟨ht, hnode_lt, T', hhold', hwalk'⟩ _ => by
      subst t
      have hrem : dInit - k = (dInit - (k + 1)) + 1 := by omega
      rw [hrem] at hhold' hwalk'
      cases T' with
      | leaf _ => grind
      | node a b l r =>
        obtain ⟨h1, _, ha_mem, hb_mem, hl, hr⟩ := holdsCompleteTree_node.mp hhold'
        have hnode_lt_d : node < 2 ^ dInit := by wram_omega
        have hjA_val : s.mem (origSlot + a.val) = (σ.symm a).val := horig_val a.val a.isLt
        have hjB_val : s.mem (origSlot + b.val) = (σ.symm b).val := horig_val b.val b.isLt
        obtain ⟨_, _, hwA, _⟩ := hin (σ.symm a).val (σ.symm a).isLt
        obtain ⟨_, _, hwB, _⟩ := hin (σ.symm b).val (σ.symm b).isLt
        dsimp only [walkCompleteTree] at hwalk'
        rw [dite_eq_left ⟨ha_mem ▸ a.isLt, hb_mem ▸ b.isLt⟩,
          show (⟨s.mem (intBase + 2 * (node - 1)), ha_mem ▸ a.isLt⟩ :
            Fin (maskEdgePairs v mask).length) = a from Fin.ext ha_mem,
          show (⟨s.mem (intBase + 2 * (node - 1) + 1), hb_mem ▸ b.isLt⟩ :
            Fin (maskEdgePairs v mask).length) = b from Fin.ext hb_mem] at hwalk'
        have h2 : 2 * node + 1 < 2 ^ (k + 1 + 1) := by wram_omega
        have hft : Memory.FramedTriple w s (dtWalkStep (env, node)) 6 ∅ (inv (k + 1)) := by
          dsimp only [dtWalkStep, dtWalkBranch, env]
          framed_walk [ha_mem, hb_mem, hjA_val, hjB_val, hwA, hwB]
          · exact ⟨rfl, by omega, l, hl, by grind⟩
          · exact ⟨rfl, by omega, l, hl, by grind⟩
          · exact ⟨rfl, by omega, r, hr, by grind⟩
          · exact ⟨rfl, by omega, r, hr, by grind⟩
        exact hft.safe_and fun hv_st => ⟨h16, h1, by wram_omega, hv_st⟩)
    fun res _ ⟨ht_end, _, _, _, hwalk_end⟩ _ => ⟨ht_end, by grind⟩

private theorem forRangeFold_dtEmit_spec {w v e ansMask origSlot edgeBase outBase : ℕ}
    {C : List (IndexedEdge v)} (σ : Fin C.length ≃ Fin e) (he_len : e = C.length)
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase C s.mem)
    (hin_lt : edgeBase + 4 * C.length ≤ s.frontier)
    (horig_lt : origSlot + e ≤ s.frontier)
    (hout_lt : outBase + 4 * e ≤ s.frontier)
    (hout_disj_in : edgeBase + 4 * C.length ≤ outBase ∨ outBase + 4 * e ≤ edgeBase)
    (hout_disj_orig : origSlot + e ≤ outBase ∨ outBase + 4 * e ≤ origSlot)
    (horig : ∀ j (hj : j < e), s.mem (origSlot + j) = (σ.symm ⟨j, hj⟩).val) :
    let env : DTEmitEnv := ⟨ansMask, origSlot, edgeBase, outBase⟩
    let prog := forRangeFoldProg dtEmitBody env e 0
    let F := ((List.finRange e).filter fun j => ansMask.testBit j.val).map
      fun j => C[(σ.symm j).val]
    forRangeFoldSafe dtEmitBody dtEmitBodySafe w env e 0 s ∧
    Memory.FramedTriple w s prog (9 * e) (Set.Ico outBase (outBase + 4 * e)) fun res s' =>
      res = F.length ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      HoldsIndexedEdges outBase F s'.mem := by
  intro env prog F
  let S : Set ℕ := Set.Ico outBase (outBase + 4 * e)
  let prefF : ℕ → List (IndexedEdge v) := fun k =>
    (((List.finRange e).take k).filter fun j => ansMask.testBit j.val).map
      fun j => C[(σ.symm j).val]
  have hpref_e : prefF e = F := by
    simp only [prefF, F, List.take_of_length_le (List.length_finRange (n := e)).le]
  refine forRangeFoldProg_framed (S := S) (c := 9)
    (fun k outCnt t => outCnt = (prefF k).length ∧ t.frontier = s.frontier ∧
      Memory.WellFormed w t ∧ HoldsIndexedEdges outBase (prefF k) t.mem)
    ⟨rfl, rfl, hwf, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk outCnt t ⟨hcnt_len, htfr, hwt, ht_holds⟩ hmod => by
      have hlen_le : (prefF k).length ≤ k := by
        simpa only [prefF, List.length_map] using (List.length_filter_le _ _).trans
          (List.length_take .. ▸ Nat.min_le_left k (List.finRange e).length)
      have horig_eq : t.mem (origSlot + k) = (σ.symm ⟨k, hk⟩).val :=
        (hmod.mem_eq_of_not_mem (by omega) (by region_omega)).trans (horig k hk)
      have hslot_lt : (σ.symm ⟨k, hk⟩).val < C.length := (σ.symm ⟨k, hk⟩).isLt
      have hin_t : HoldsIndexedEdges edgeBase C t.mem :=
        hin.congr fun a _ _ => hmod.mem_eq_of_not_mem (by omega) (by region_omega)
      have htake : (List.finRange e).take (k + 1) = (List.finRange e).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem ((List.length_finRange (n := e)).symm ▸ hk)]
        simp
      refine ⟨by
          dsimp only [dtEmitBodySafe, env]
          exact ⟨h16, fun _ => ⟨by omega, by omega⟩⟩,
        ?_⟩
      obtain ⟨_, t', _, _, hcp_eq, hcp_mod, ht'_fr, hwt', hnew⟩ :=
        (copy4_edge_spec hwt hslot_lt hin_t (by omega)
          (by omega) (by omega) (dst := outBase + 4 * outCnt)).exists_eq
      dsimp only [dtEmitBody, env]
      framed_walk [horig_eq]
      · have hpref_next : prefF (k + 1) = prefF k ++ [C[(σ.symm ⟨k, hk⟩).val]] := by
          simp [prefF, htake, show ansMask.testBit k = true by grind]
        exact ⟨by simp [hpref_next, hcnt_len], ht'_fr.trans htfr, hwt',
          hpref_next ▸ holdsIndexedEdges_append
            (ht_holds.congr fun a _ _ => hcp_mod.mem_eq_of_not_mem (by omega) (by region_omega))
            (hcnt_len ▸ hnew)⟩
      · have hpref_next : prefF (k + 1) = prefF k := by
          simp [prefF, htake, show ansMask.testBit k = false by grind]
        exact ⟨hpref_next ▸ hcnt_len, htfr, hwt, hpref_next ▸ ht_holds⟩)
    fun _ _ ⟨hcnt_end, hfr_end, hwf_end, hholds_end⟩ _ =>
      ⟨hpref_e ▸ hcnt_end, hfr_end, hwf_end, hpref_e ▸ hholds_end⟩

private theorem evalDTRunTree_spec {w r0 v tableBase tableFrontier : ℕ} {d : DTRunArgs}
    {C : List (IndexedEdge v)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s) (hvr : v ≤ r0)
    (hsimp : IsSimple (edgeEnds (C.map IndexedEdge.toWeighted)))
    (hin : HoldsIndexedEdges d.edgeBase C s.mem)
    (hin_lt : d.edgeBase + 4 * C.length ≤ s.frontier)
    (hout_lt : d.outBase + 4 * C.length ≤ s.frontier)
    (hout_disj_in :
      d.edgeBase + 4 * C.length ≤ d.outBase ∨ d.outBase + 4 * C.length ≤ d.edgeBase)
    (htab : HoldsDTTable r0 tableBase s.mem)
    (hbnd : DTTableInBounds r0 tableBase tableFrontier s.mem)
    (htab_fr : tableFrontier ≤ s.frontier)
    (hsetup_ep : d.setup.entryPtr = s.mem (tableBase + dtGraphMask (C.map fun e => (e.u, e.v))))
    (hsetup_ec : d.setup.edgeCount = C.length)
    (hsetup_os : d.setup.origSlot + C.length ≤ s.frontier)
    (hsetup_sm : d.setup.slotMap + v.choose 2 ≤ s.frontier)
    (hdisj_os_sm :
      d.setup.slotMap + v.choose 2 ≤ d.setup.origSlot ∨
      d.setup.origSlot + C.length ≤ d.setup.slotMap)
    (hdisj_os_out :
      d.outBase + 4 * C.length ≤ d.setup.origSlot ∨ d.setup.origSlot + C.length ≤ d.outBase)
    (hdisj_os_in :
      d.edgeBase + 4 * C.length ≤ d.setup.origSlot ∨ d.setup.origSlot + C.length ≤ d.edgeBase)
    (hdisj_os_tab : ∀ a < tableFrontier,
      ¬(d.setup.origSlot ≤ a ∧ a < d.setup.origSlot + C.length))
    (hslots : ∀ k (hk : k < C.length),
      s.mem (d.setup.slotMap + edgePairIdx C[k].u.val C[k].v.val) = k) :
    let prog := evalDTRunTree d
    let optD := optDepth (edgeEnds (C.map IndexedEdge.toWeighted))
    Memory.FramedTriple w s prog (12 * C.length + 6 * optD + 2)
      (Set.Ico d.setup.origSlot (d.setup.origSlot + C.length) ∪
        Set.Ico d.outBase (d.outBase + 4 * C.length)) fun res s' =>
      evalDTRunTreeSafe w d s ∧
      s'.frontier = s.frontier ∧
      Memory.WellFormed w s' ∧
      res ≤ C.length ∧
      ∃ F : List (IndexedEdge v),
        F.length = res ∧
        F.Subperm C ∧
        HoldsIndexedEdges d.outBase F s'.mem ∧
        IsMinSpanningForest (C.map IndexedEdge.toWeighted) (F.map IndexedEdge.toWeighted) := by
  have hbnd' := (dtTableInBounds_iff _ _ _ _).mp hbnd
  obtain ⟨hmask_lt_v, he_len, hopt_eq, σ, hσ_pidx, hσ_ends⟩ :=
    endsOfMask_reindex_indexedEdges C hsimp
  obtain ⟨hmask_lt_r0, _, hd_eq, _, hpairs_mem, T, _, hT_corr, hT_hold⟩ :=
    holdsDTTable_for_le htab hvr hmask_lt_v
  let mask := dtGraphMask (C.map fun e => (e.u, e.v))
  let e := (maskEdgePairs v mask).length
  let dDepth := s.mem (d.setup.entryPtr + 1)
  have hec_e : d.setup.edgeCount = e := hsetup_ec.trans he_len.symm
  have hlen_r0 : (maskEdgePairs r0 mask).length = e := by
    rw [maskEdgePairs_cast hvr hmask_lt_v, List.length_map]
  have hbnd_ep : d.setup.entryPtr + 2 + e + 2 * (2 ^ dDepth - 1) + 2 ^ dDepth ≤ tableFrontier := by
    simpa only [mask, dDepth, hsetup_ep, hlen_r0] using hbnd'.2 mask hmask_lt_r0
  have h2d_pos : 1 ≤ 2 ^ dDepth := Nat.one_le_two_pow
  have hp_lt_v : ∀ j < e, s.mem (d.setup.entryPtr + 2 + j) < v.choose 2 := fun j hj => by
    rw [hsetup_ep, hpairs_mem j hj]
    exact Nat.pairIdx_lt_choose_two (mem_maskEdgePairs_iff.mp (List.getElem_mem hj)).1
      ((maskEdgePairs v mask)[j]'hj).2.isLt
  have horig_val : ∀ j (hj : j < e),
      s.mem (d.setup.slotMap + s.mem (d.setup.entryPtr + 2 + j)) =
        (σ.symm ⟨j, hj⟩).val := fun j hj => by
    have hpk : Nat.pairIdx (maskEdgePairs v mask)[j].1.val (maskEdgePairs v mask)[j].2.val =
        edgePairIdx C[(σ.symm ⟨j, hj⟩).val].u.val C[(σ.symm ⟨j, hj⟩).val].v.val := by
      simpa only [σ.apply_symm_apply] using hσ_pidx (σ.symm ⟨j, hj⟩)
    rw [hsetup_ep, hpairs_mem j hj, hpk]
    exact hslots (σ.symm ⟨j, hj⟩).val (σ.symm ⟨j, hj⟩).isLt
  have hft_f := forRange_dtFillOrig_spec (pairsBase := d.setup.entryPtr + 2)
    (slotMap := d.setup.slotMap) (origSlot := d.setup.origSlot) σ hwf he_len (by omega)
    (by omega) (fun j hj => by wram_omega [hp_lt_v j hj])
    (fun j hj => by wram_omega [hp_lt_v j hj])
    (fun j hj => he_len ▸ hdisj_os_tab (d.setup.entryPtr + 2 + j) (by omega))
    horig_val
  obtain ⟨_, s1, _, hs1_eq, hft_f_eq, hmod_f, hs1_fr, hwf1, horig_s1⟩ := hft_f.exists_eq
  have hs1_pres : ∀ a < tableFrontier, s1.mem a = s.mem a := fun a ha =>
    hmod_f.mem_eq_of_not_mem (by omega) (he_len ▸ hdisj_os_tab a ha)
  have hT_hold_s1 : HoldsCompleteTree dDepth (d.setup.entryPtr + 2 + e)
      (d.setup.entryPtr + 2 + e + 2 * (2 ^ dDepth - 1)) dDepth 1 s1.mem T :=
    HoldsCompleteTree.congr (fun a _ _ => hs1_pres a (by omega))
      (fun a _ _ => hs1_pres a (by omega)) le_rfl le_rfl (by simp)
      (by simpa only [mask, dDepth, hsetup_ep] using hT_hold)
  have hin_s1 : HoldsIndexedEdges d.edgeBase C s1.mem :=
    hin.congr fun a _ _ => hmod_f.mem_eq_of_not_mem (by omega) (by region_omega)
  have hdDepth_s1 : s1.mem (d.setup.entryPtr + 1) = dDepth := hs1_pres _ (by omega)
  obtain ⟨hsafe_w, hft_w⟩ := iterate_dtWalkStep_spec
    (leafBase := d.setup.entryPtr + 2 + e + 2 * (2 ^ dDepth - 1)) σ he_len.symm hT_hold_s1 h16
    (by wram_omega [pow_succ' 2 dDepth, hwf.frontier_fits]) (by omega) (by omega)
    horig_s1 hin_s1 (by omega)
  obtain ⟨node, s2, hnode_eq, hs2_eq, hft_w_eq, _, hs2_s1, hnode_walk⟩ := hft_w.exists_eq
  rw [hs2_s1] at hs2_eq hft_w_eq
  have hbounds := hnode_walk ▸ walkCompleteTree_bounds _ hT_hold_s1
  let leafAddr := d.setup.entryPtr + 2 + e + 2 * (2 ^ dDepth - 1) + (node - 2 ^ dDepth)
  let ansMask := s1.mem leafAddr
  have hleaf_lt_tab : leafAddr < tableFrontier := by
    wram_omega [pow_succ' 2 dDepth, hbounds.1, hbounds.2]
  obtain ⟨hsafe_e, hft_e⟩ := forRangeFold_dtEmit_spec (ansMask := ansMask)
    (origSlot := d.setup.origSlot) (outBase := d.outBase) σ he_len h16 hwf1 hin_s1
    (by omega) (by omega) (by omega) (by omega) (by omega) horig_s1
  obtain ⟨res, s3, _, _, hft_e_eq, _, hres_len, hs3_fr, hwf3, hF_holds⟩ := hft_e.exists_eq
  have hmsf := dt_eval_msf_correct hT_corr hT_hold_s1 σ hσ_ends
  dsimp only at hmsf
  rw [← hnode_walk] at hmsf
  have hopt_eq_dDepth : dDepth = optDepth (edgeEnds (C.map IndexedEdge.toWeighted)) :=
    (hsetup_ep.symm ▸ hd_eq).trans hopt_eq.symm
  unfold evalDTRunTree
  rw [hec_e]
  framed_walk [hdDepth_s1, Nat.shiftLeft_eq, one_mul]
  exact ⟨by
      dsimp only [evalDTRunTreeSafe]
      rw [hec_e, hs1_eq, hdDepth_s1, hnode_eq, hs2_eq, Nat.shiftLeft_eq, one_mul]
      exact ⟨h16, by fits, hbounds.1, by fits, by fits, hwf1.mem_fits leafAddr, by fits,
        by omega, by omega, hsafe_w, hsafe_e⟩,
    hs3_fr.trans hs1_fr, hwf3, hres_len ▸ hmsf.1.length_le, _, hres_len.symm, hmsf.1, hF_holds,
    hmsf.2⟩

private theorem evalDTCore_spec {w r0 outBase tableFrontier : ℕ} {d : DTSetupArgs}
    {C : List (IndexedEdge d.numVerts)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hvr : d.numVerts ≤ r0) (hm_eq : d.numEdges = C.length) (hm_ge : 2 ≤ C.length)
    (hsimp : IsSimple (edgeEnds (C.map IndexedEdge.toWeighted)))
    (hin : HoldsIndexedEdges d.edgeBase C s.mem)
    (hin_lt : d.edgeBase + 4 * C.length ≤ s.frontier)
    (hout_lt : outBase + 4 * C.length ≤ s.frontier)
    (hout_disj_in :
      d.edgeBase + 4 * C.length ≤ outBase ∨ outBase + 4 * C.length ≤ d.edgeBase)
    (htab : HoldsDTTable r0 d.tableBase s.mem)
    (hbnd : DTTableInBounds r0 d.tableBase tableFrontier s.mem)
    (htab_fr : tableFrontier ≤ s.frontier)
    (hslot_lt : d.slotMap + d.numVerts.choose 2 ≤ s.frontier)
    (hslot_disj_in :
      d.edgeBase + 4 * C.length ≤ d.slotMap ∨ d.slotMap + d.numVerts.choose 2 ≤ d.edgeBase)
    (hslot_disj_tab : ∀ a < tableFrontier,
      ¬(d.slotMap ≤ a ∧ a < d.slotMap + d.numVerts.choose 2))
    (hfit_mul : Fits w (d.numVerts * (d.numVerts - 1)))
    (hfit : Fits w (s.frontier + C.length)) :
    let prog := evalDTSetupWithSlotMap d >>= fun st => evalDTRunTree ⟨st, d.edgeBase, outBase⟩
    let optD := optDepth (edgeEnds (C.map IndexedEdge.toWeighted))
    Memory.FramedTriple w s prog (15 * C.length + 6 * optD + 5)
      (Set.Ico d.slotMap (d.slotMap + d.numVerts.choose 2) ∪
        Set.Ico outBase (outBase + 4 * C.length)) fun res s' =>
        evalDTSetupWithSlotMapSafe w d s ∧
        evalDTRunTreeSafe w ⟨(Memory.spec 0).clientResult s (evalDTSetupWithSlotMap d),
          d.edgeBase, outBase⟩
          ((Memory.spec 0).clientState s (evalDTSetupWithSlotMap d)) ∧
        Memory.WellFormed w s' ∧
        s'.frontier ≤ s.frontier + C.length ∧
        res ≤ C.length ∧
        ∃ F : List (IndexedEdge d.numVerts),
          F.length = res ∧
          F.Subperm C ∧
          HoldsIndexedEdges outBase F s'.mem ∧
          IsMinSpanningForest (C.map IndexedEdge.toWeighted) (F.map IndexedEdge.toWeighted) := by
  have hbnd' := (dtTableInBounds_iff _ _ _ _).mp hbnd
  obtain ⟨st, s1, hst_eq, hs1_eq, hsu_eq, hsu_mod,
      hsu_safe, hs1_fr, hwf1, hsm_eq, hos_eq, hep_eq, hec_eq, hslots⟩ :=
    (evalDTSetupWithSlotMap_spec h16 hwf hvr hm_eq hm_ge hsimp hin hin_lt htab hbnd htab_fr
      hslot_lt hslot_disj_in hslot_disj_tab hfit_mul hfit).exists_eq
  have hpres_in : HoldsIndexedEdges d.edgeBase C s1.mem :=
    hin.congr fun a _ _ => hsu_mod.mem_eq_of_not_mem (by omega) (by region_omega)
  have hpres_tab : ∀ a < tableFrontier, s1.mem a = s.mem a := fun a ha =>
    hsu_mod.mem_eq_of_not_mem (by omega) (hslot_disj_tab a ha)
  have hep_s1 : st.entryPtr =
      s1.mem (d.tableBase + dtGraphMask (C.map fun e => (e.u, e.v))) := by
    have hm_lt := (endsOfMask_reindex_indexedEdges C hsimp).1
    rw [hep_eq, hpres_tab _ (by wram_omega [Nat.choose_le_choose 2 hvr, hbnd'.1])]
  obtain ⟨res, s', _, _, hrun_eq, _, hrun_safe, hs'_fr, hwf', hres, F, hF⟩ :=
    (evalDTRunTree_spec (d := ⟨st, d.edgeBase, outBase⟩) h16 hwf1 hvr hsimp hpres_in
      (by grind) (by grind) hout_disj_in (htab.congr hbnd hpres_tab)
      (hbnd.mono le_rfl hpres_tab) (by omega) hep_s1 hec_eq (by grind)
      (by grind) (.inl (by grind)) (.inl (by grind)) (.inl (by grind))
      (fun a _ => by grind) hslots).exists_eq
  refine Memory.FramedTriple.drop_fresh ?_
  framed_walk
  exact ⟨hsu_safe, hst_eq ▸ hs1_eq ▸ hrun_safe, hwf', by omega, hres, F, hF⟩

private theorem evalDTBase_spec {w v edgeBase outBase : ℕ} {C : List (IndexedEdge v)}
    {s : Memory.State} {prog : Memory.Prog ℕ} {safe : Prop}
    (hC_lt : C.length < 2)
    (hprog0 : C.length = 0 → prog = pure 0)
    (hprog1 : C.length = 1 → prog = (copy4 (edgeBase, outBase) >>= fun _ => pure 1))
    (hsafe : safe) (hwf : Memory.WellFormed w s)
    (hsimp : IsSimple (edgeEnds (C.map IndexedEdge.toWeighted)))
    (hin : HoldsIndexedEdges edgeBase C s.mem)
    (hin_lt : edgeBase + 4 * C.length ≤ s.frontier)
    (hout_lt : outBase + 4 * C.length ≤ s.frontier)
    (hout_disj_in :
      edgeBase + 4 * C.length ≤ outBase ∨ outBase + 4 * C.length ≤ edgeBase) :
    Memory.FramedTriple w s prog
      (15 * (C.length + optDepth (edgeEnds (C.map IndexedEdge.toWeighted)) + 1))
      (Set.Ico outBase (outBase + 4 * C.length)) fun res s' =>
        safe ∧
        Memory.WellFormed w s' ∧
        s'.frontier ≤ s.frontier ∧
        res ≤ C.length ∧
        ∃ F : List (IndexedEdge v),
          F.length = res ∧
          F.Subperm C ∧
          HoldsIndexedEdges outBase F s'.mem ∧
          IsMinSpanningForest (C.map IndexedEdge.toWeighted) (F.map IndexedEdge.toWeighted) := by
  by_cases hm0 : C.length = 0
  · rw [hprog0 hm0]
    obtain rfl : C = [] := List.eq_nil_of_length_eq_zero hm0
    refine Memory.FramedTriple.pure ⟨hsafe, hwf, le_rfl, le_rfl, [], rfl, List.Subperm.refl _,
      fun _ hi => by simp at hi, ?_⟩
    exact (isMinSpanningForest_iff_threshold_partition _ _).mpr
      ⟨⟨List.Subperm.refl _, by simp [isAcyclic_nil], rfl⟩, fun _ => rfl⟩
  · rw [hprog1 (by omega)]
    obtain ⟨e₀, rfl⟩ := List.length_eq_one_iff.mp (show C.length = 1 by omega)
    have hno : e₀.u ≠ e₀.v := fun heq =>
      ((isSimple_iff _).mp hsimp).1 ⟨0, by simp⟩ (Sym2.mk_isDiag_iff.mpr heq)
    obtain ⟨_, s', _, _, hcp_eq, _, hs'_fr, hwf', hholds'⟩ :=
      (copy4_edge_spec (srcIdx := 0) (dst := outBase) hwf (by simp) hin
        (by simpa using hout_disj_in) (by simpa using hin_lt) (by simpa using hout_lt)).exists_eq
    have hcp_eq' : Memory.FramedTriple w s (copy4 (edgeBase, outBase)) 8
        (Set.Ico outBase (outBase + 4)) fun r' t' => r' = () ∧ t' = s' := by simpa using hcp_eq
    framed_walk
    refine ⟨hsafe, hwf', hs'_fr.le, le_rfl, [e₀], rfl, List.Subperm.refl _, hholds',
      (isMinSpanningForest_iff_threshold_partition _ _).mpr
        ⟨⟨List.Subperm.refl _, ?_, rfl⟩, fun _ => rfl⟩⟩
    have hnot : (DisjointSet.Partition.discrete v).rel e₀.u e₀.v = false := by
      simp [DisjointSet.Partition.rel_discrete, hno]
    simp [isAcyclic_iff, edgePartition, IndexedEdge.toWeighted,
      DisjointSet.Partition.numComponents_merge_of_not_rel hnot,
      DisjointSet.Partition.numComponents_discrete]

/-- Framed specification of `evalDecisionTreeWithSlotMapProg`: produces an `IsMinSpanningForest`
sublist `F` at `d.outBase` using caller-supplied `d.slotMap`, at most `m` fresh words, and at most
`15 * (m + optDepth C + 1)` memory operations, preserving all cells below `s.frontier` outside
`[d.slotMap, d.slotMap + v.choose 2) ∪ [d.outBase, d.outBase + 4 * m)`. -/
theorem evalDecisionTreeWithSlotMapProg_spec {w r0 tableFrontier : ℕ} {d : DTScratchQuery}
    {C : List (IndexedEdge d.numVerts)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hvr : d.numVerts ≤ r0) (hm_eq : d.numEdges = C.length)
    (hsimp : IsSimple (edgeEnds (C.map IndexedEdge.toWeighted)))
    (hin : HoldsIndexedEdges d.edgeBase C s.mem)
    (hin_lt : d.edgeBase + 4 * C.length ≤ s.frontier)
    (hout_lt : d.outBase + 4 * C.length ≤ s.frontier)
    (hout_disj_in :
      d.edgeBase + 4 * C.length ≤ d.outBase ∨ d.outBase + 4 * C.length ≤ d.edgeBase)
    (htab : HoldsDTTable r0 d.tableBase s.mem)
    (hbnd : DTTableInBounds r0 d.tableBase tableFrontier s.mem)
    (htab_fr : tableFrontier ≤ s.frontier)
    (hslot_lt : d.slotMap + d.numVerts.choose 2 ≤ s.frontier)
    (hslot_disj_in :
      d.edgeBase + 4 * C.length ≤ d.slotMap ∨ d.slotMap + d.numVerts.choose 2 ≤ d.edgeBase)
    (hslot_disj_tab : ∀ a < tableFrontier,
      ¬(d.slotMap ≤ a ∧ a < d.slotMap + d.numVerts.choose 2))
    (hfit_mul : Fits w (d.numVerts * (d.numVerts - 1)))
    (hfit : Fits w (s.frontier + C.length)) :
    let prog := evalDecisionTreeWithSlotMapProg d
    let optD := optDepth (edgeEnds (C.map IndexedEdge.toWeighted))
    Memory.FramedTriple w s prog (15 * (C.length + optD + 1))
      (Set.Ico d.slotMap (d.slotMap + d.numVerts.choose 2) ∪
        Set.Ico d.outBase (d.outBase + 4 * C.length)) fun res s' =>
        evalDecisionTreeWithSlotMapProgSafe w d s ∧
        Memory.WellFormed w s' ∧
        s'.frontier ≤ s.frontier + C.length ∧
        res ≤ C.length ∧
        ∃ F : List (IndexedEdge d.numVerts),
          F.length = res ∧
          F.Subperm C ∧
          HoldsIndexedEdges d.outBase F s'.mem ∧
          IsMinSpanningForest (C.map IndexedEdge.toWeighted) (F.map IndexedEdge.toWeighted) := by
  by_cases hm_lt : C.length < 2
  · refine ((evalDTBase_spec hm_lt
      (fun h => by simp only [evalDecisionTreeWithSlotMapProg, hm_eq, h, ↓reduceIte])
      (fun h => by
        simp only [evalDecisionTreeWithSlotMapProg, hm_eq, h, Nat.one_ne_zero, ↓reduceIte])
      ⟨h16, fun h => ⟨by omega, by omega⟩, fun _ _ => by omega⟩
      hwf hsimp hin hin_lt hout_lt hout_disj_in).frame_mono fun _ ha => Or.inr ha).mono
      le_rfl fun _ _ ⟨hs, hwf', hfr', hres, F, hF⟩ =>
      ⟨hs, hwf', by omega, hres, F, hF⟩
  · have hm_ge : 2 ≤ C.length := by omega
    have hm0 : d.numEdges ≠ 0 := by omega
    have hm1 : d.numEdges ≠ 1 := by omega
    have hcore := evalDTCore_spec
      (d := ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, d.slotMap⟩)
      h16 hwf hvr hm_eq hm_ge hsimp hin hin_lt hout_lt hout_disj_in htab hbnd htab_fr
      hslot_lt hslot_disj_in hslot_disj_tab hfit_mul hfit
    simp only [evalDecisionTreeWithSlotMapProg, hm0, hm1, ↓reduceIte]
    exact hcore.mono (by omega) fun _ _ ⟨hsu_safe, hrun_safe, hwf', hfr', hres, F, hF⟩ =>
      ⟨⟨h16, fun h => absurd h hm1, fun _ _ => ⟨hsu_safe, hrun_safe⟩⟩, hwf', hfr', hres, F, hF⟩

/-- Framed specification of `evalDecisionTreeProg`: produces an `IsMinSpanningForest` sublist `F`
at `d.outBase` using at most `v.choose 2 + m` fresh words and `15 * (m + optDepth C + 1)` memory
operations, preserving all cells below `s.frontier` outside `[d.outBase, d.outBase + 4 * m)`. -/
theorem evalDecisionTreeProg_spec {w r0 tableFrontier : ℕ} {d : DTQuery}
    {C : List (IndexedEdge d.numVerts)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hvr : d.numVerts ≤ r0) (hm_eq : d.numEdges = C.length)
    (hsimp : IsSimple (edgeEnds (C.map IndexedEdge.toWeighted)))
    (hin : HoldsIndexedEdges d.edgeBase C s.mem)
    (hin_lt : d.edgeBase + 4 * C.length ≤ s.frontier)
    (hout_lt : d.outBase + 4 * C.length ≤ s.frontier)
    (hout_disj_in :
      d.edgeBase + 4 * C.length ≤ d.outBase ∨ d.outBase + 4 * C.length ≤ d.edgeBase)
    (htab : HoldsDTTable r0 d.tableBase s.mem)
    (hbnd : DTTableInBounds r0 d.tableBase tableFrontier s.mem)
    (htab_fr : tableFrontier ≤ s.frontier)
    (hout_disj_tab : ∀ a < tableFrontier, ¬(d.outBase ≤ a ∧ a < d.outBase + 4 * C.length))
    (hfit : Fits w (s.frontier + d.numVerts.choose 2 + C.length)) :
    let prog := evalDecisionTreeProg d
    let optD := optDepth (edgeEnds (C.map IndexedEdge.toWeighted))
    Memory.FramedTriple w s prog (15 * (C.length + optD + 1))
      (Set.Ico d.outBase (d.outBase + 4 * C.length)) fun res s' =>
        evalDecisionTreeProgSafe w d s ∧
        Memory.WellFormed w s' ∧
        s'.frontier ≤ s.frontier + d.numVerts.choose 2 + C.length ∧
        res ≤ C.length ∧
        ∃ F : List (IndexedEdge d.numVerts),
          F.length = res ∧
          F.Subperm C ∧
          HoldsIndexedEdges d.outBase F s'.mem ∧
          IsMinSpanningForest (C.map IndexedEdge.toWeighted) (F.map IndexedEdge.toWeighted) := by
  have _ := hout_disj_tab
  by_cases hm_lt : C.length < 2
  · refine (evalDTBase_spec hm_lt
      (fun h => by simp only [evalDecisionTreeProg, hm_eq, h, ↓reduceIte])
      (fun h => by simp only [evalDecisionTreeProg, hm_eq, h, Nat.one_ne_zero, ↓reduceIte])
      ⟨h16, fun h => ⟨by omega, by omega⟩, fun _ _ => by omega⟩
      hwf hsimp hin hin_lt hout_lt hout_disj_in).mono le_rfl
      fun _ _ ⟨hs, hwf', hfr', hres, F, hF⟩ =>
      ⟨hs, hwf', by omega, hres, F, hF⟩
  · have hm0 : d.numEdges ≠ 0 := by omega
    have hm1 : d.numEdges ≠ 1 := by omega
    let maxE := d.numVerts.choose 2
    have hmaxE_def : d.numVerts * (d.numVerts - 1) / 2 = maxE := (Nat.choose_two_right _).symm
    have hfit_mul : Fits w (d.numVerts * (d.numVerts - 1)) := Nat.two_mul_choose_two _ ▸
      by fits [((dtTableInBounds_iff _ _ _ _).mp hbnd).1, Nat.choose_le_choose 2 hvr]
    have hfit_nv : Fits w d.numVerts := if hv3 : 3 ≤ d.numVerts then
      hfit_mul.of_le (Nat.le_mul_of_pos_right _ (by omega)) else by fits
    have hfit_s0 : Fits w (s.frontier + maxE) := by fits
    have hcore := evalDTCore_spec (s := ⟨s.mem, s.frontier + maxE⟩)
      (d := ⟨d.tableBase, d.numVerts, d.numEdges, d.edgeBase, s.frontier⟩)
      h16 ⟨hfit_s0, hwf.mem_fits⟩ hvr hm_eq (by omega) hsimp hin (by grind)
      (by grind) hout_disj_in htab hbnd (by grind)
      le_rfl (.inl hin_lt) (fun a ha => by grind) hfit_mul hfit
    simp only [evalDecisionTreeProg, hmaxE_def, hm0, hm1, ↓reduceIte]
    refine Memory.FramedTriple.drop_fresh <| (Memory.FramedTriple.allocDirty_bind hfit_s0
      (hcore.frame_mono (by region_omega))).mono (by omega)
      fun _ _ ⟨hsu_safe, hrun_safe, hwf', hs'_fr, hres, F, hF⟩ =>
        ⟨⟨h16, fun h => absurd h hm1, fun _ _ =>
          ⟨(C[0]'(by omega)).u.pos, hfit_nv, hfit_mul, hmaxE_def ▸ by fits, hmaxE_def ▸ hfit_s0,
            hmaxE_def ▸ hsu_safe, hmaxE_def ▸ hrun_safe⟩⟩, hwf', by grind, hres, F, hF⟩

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
