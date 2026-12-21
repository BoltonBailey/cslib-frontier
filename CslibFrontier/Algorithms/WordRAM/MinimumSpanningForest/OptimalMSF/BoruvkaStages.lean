/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Dedup
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Boruvka
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Compaction
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.OptimalMSF.BaseOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Initial Graph Preprocessing and Borůvka Contraction Stages for Optimal MSF

Word-RAM preprocessing and 3-round Borůvka contraction toward Section 2.1 (p. 18), Section 5
(pp. 23–24), and Theorem 5.8 (Section 5.1, p. 27) of [PettieRamachandran2002] (#8624).
Pettie and Ramachandran (Section 2.1, p. 18; Section 5, pp. 23–24) use 2-round `Boruvka2` on
connected inputs with `ε = 1 / 8`, whereas `boruvkaThreeStageProg` runs three contraction rounds
for an `8×` vertex reduction matching `Partition`'s fixed `ε = 1 / 16` (`partRankThreshold = 8`)
on general non-isolated multigraphs (`n ≤ 2m`):

- `MSFLiftInv` and `MSFLiftInv.sum_le`: loop invariant tracking accumulated selected edge IDs and
  remaining contracted edges, guaranteeing that any MSF of the contracted graph lifts back to an
  MSF of the original input edge list.
- `InitPreprocessArgs`, `initPreprocessProg`: materializes stride-3 raw input edges into indexed
  edges, removes self-loops and parallel edges via `dedupSimpleEdgesProg`, and compacts isolated
  vertices via `compactVerticesProg`, returning a simple non-isolated `GraphSlice`.
- `BoruvkaStageArgs`, `BoruvkaStageResult`, `boruvkaThreeStageProg`: 3-round Borůvka contraction
  stage appending selected original edge IDs to the accumulated MSF array and reducing the active
  vertex count by at least a factor of `8` (`8 * res.numVertices ≤ nCur`).

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.MSFLiftInv`: invariant preserving MSF liftability
  across Borůvka contraction stages.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.InitPreprocessArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encInitPreprocessArgs`: 3-word argument bundle
  for `initPreprocessProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.initPreprocessProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.initPreprocessProgSafe`: initial indexing,
  deduplication, and vertex compaction pipeline.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.BoruvkaStageArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encBoruvkaStageArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.BoruvkaStageResult`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encBoruvkaStageResult`: flat 5-word input and
  4-word result bundles for `boruvkaThreeStageProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.boruvkaThreeStageProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.boruvkaThreeStageProgSafe`: three-round Borůvka
  contraction stage and its closed-form Word-RAM safety domain.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.MSFLiftInv.sum_le`: total edge budget bound
  `accIds.length + esCur.length ≤ es.length`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_initPreprocessProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.initPreprocessProg_spec`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.initPreprocessProg_numVertices_le`:
  Word-RAM realization, framed `O(m + n)` spec, and vertex bound for `initPreprocessProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_boruvkaThreeStageProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.boruvkaThreeStageProg_spec`: Word-RAM realization
  and framed `O(m + n)` specification for `boruvkaThreeStageProg` (`8 * res.numVertices ≤ nCur`).

## References

* [Pettie and Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), 2002][PettieRamachandran2002], Section 2.1 (p. 18),
  Section 5 (pp. 23–24), and Section 5.1 (pp. 25–27)
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal
open Cslib.Query.MinimumSpanningForest

/-! ## Section 1: Invariant and Graph-Lifting Helpers -/

/-- Loop invariant tracking accumulated original MSF edge indices `accIds` and remaining
contracted edges `esCur`, ensuring any MSF of `esCur` lifts back to an MSF of `es`. -/
@[expose] def MSFLiftInv {n nCur : ℕ} (es : List (WeightedEdge n ℕ))
    (accIds : List (Fin es.length)) (esCur : List (IndexedEdge nCur)) : Prop :=
  accIds.Nodup ∧
  (esCur.map IndexedEdge.id).Nodup ∧
  (∀ e ∈ esCur, e.id < es.length) ∧
  (∀ i ∈ accIds, ∀ e ∈ esCur, e.id ≠ i.val) ∧
  ∀ L : List (IndexedEdge nCur),
    L.Subperm esCur →
    IsMinSpanningForest (esCur.map IndexedEdge.toWeighted) (L.map IndexedEdge.toWeighted) →
    ∃ remIds : List (Fin es.length),
      remIds.map Fin.val = L.map IndexedEdge.id ∧
      IsMinSpanningForest es ((accIds ++ remIds).map fun i => es[i.val])

/-- Total count of accumulated selected IDs and remaining edges never exceeds `es.length`. -/
theorem MSFLiftInv.sum_le {n nCur : ℕ} {es : List (WeightedEdge n ℕ)}
    {accIds : List (Fin es.length)} {esCur : List (IndexedEdge nCur)}
    (h : MSFLiftInv es accIds esCur) : accIds.length + esCur.length ≤ es.length := by
  have hnd : (accIds.map Fin.val ++ esCur.map IndexedEdge.id).Nodup :=
    List.nodup_append.2 ⟨h.1.map Fin.val_injective, h.2.1, by grind [MSFLiftInv]⟩
  simpa using (List.subperm_of_subset hnd fun x hx =>
    List.mem_range.2 (by grind [MSFLiftInv])).length_le

private theorem nodup_map_id_of_nodup {n : ℕ} {es : List (IndexedEdge n)}
    (hnd : (es.map IndexedEdge.id).Nodup) {idxs : List (Fin es.length)} (hidxs : idxs.Nodup) :
    (idxs.map fun i => (es[i.val]).id).Nodup :=
  hidxs.map fun x y heq => Fin.ext (hnd.eq_of_getElem_eq
    (by simp [x.isLt]) (by simp [y.isLt]) (by simpa only [List.getElem_map] using heq))

/-! ## Section 2: Initial Indexing, Deduplication, and Compaction (`initPreprocessProg`) -/

/-- Input arguments for `initPreprocessProg`: vertex count, raw edge count, and stride-3 raw
edge array base address. -/
structure InitPreprocessArgs where
  /-- Number of input vertices `n`. -/
  numVertices : ℕ
  /-- Number of stride-3 raw input edges `m`. -/
  numEdges : ℕ
  /-- Base address of the stride-3 raw edge array `[u, v, weight, ...]`. -/
  inBase : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `InitPreprocessArgs` as `[numVertices, numEdges, inBase]`. -/
word_enc_structure encInitPreprocessArgs : InitPreprocessArgs where
  numVertices : wordWords,
  numEdges : wordWords,
  inBase : wordWords

instance : WordEncoding InitPreprocessArgs := ⟨3, encInitPreprocessArgs⟩

/-- Materialize stride-3 raw input edges at `a.inBase` into indexed edges, remove self-loops and
parallel edges via `dedupSimpleEdgesProg`, and compact isolated vertices via `compactVerticesProg`,
returning the compacted simple `GraphSlice`. -/
def initPreprocessProg (a : InitPreprocessArgs) : Memory.Prog GraphSlice := do
  let eb1 ← initIndexedEdges a.inBase a.numEdges
  let dd ← dedupSimpleEdgesProg ⟨a.numVertices, a.numEdges, eb1⟩
  let cp ← compactVerticesProg dd
  pure ⟨cp.numVertices, dd.numEdges, cp.edgeBase⟩

/-- Closed-form Word-RAM safety domain for `initPreprocessProg`. -/
@[expose] def initPreprocessProgSafe (w : ℕ) (a : InitPreprocessArgs)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧ a.inBase + 3 * a.numEdges ≤ s.frontier ∧
    Fits w (s.frontier + (21 * a.numEdges + 3 * a.numVertices + 1)) ∧
    ∀ j < a.numEdges,
      s.mem (a.inBase + 3 * j) < a.numVertices ∧
      s.mem (a.inBase + 3 * j + 1) < a.numVertices

private theorem exists_rawEdges_of_initPreprocessSafe {w : ℕ} {a : InitPreprocessArgs}
    {s : Memory.State} (hsafe : initPreprocessProgSafe w a s) :
    ∃ rawEs : List (WeightedEdge a.numVertices ℕ),
      rawEs.length = a.numEdges ∧ HoldsEdges a.inBase rawEs s.mem :=
  ⟨List.ofFn fun i : Fin a.numEdges =>
      ⟨⟨s.mem (a.inBase + 3 * i.val), (hsafe.2.2.2 i.val i.isLt).1⟩,
        ⟨s.mem (a.inBase + 3 * i.val + 1), (hsafe.2.2.2 i.val i.isLt).2⟩,
        s.mem (a.inBase + 3 * i.val + 2)⟩,
    List.length_ofFn, fun i hi => by simp⟩

private theorem initPreprocess_word_post {w : ℕ} {a : InitPreprocessArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsafe : initPreprocessProgSafe w a s) :
    let eb1 := (Memory.spec 0).clientResult s (initIndexedEdges a.inBase a.numEdges)
    let s₁ := (Memory.spec 0).clientState s (initIndexedEdges a.inBase a.numEdges)
    let g₁ : GraphSlice := ⟨a.numVertices, a.numEdges, eb1⟩
    let dd := (Memory.spec 0).clientResult s₁ (dedupSimpleEdgesProg g₁)
    let s₂ := (Memory.spec 0).clientState s₁ (dedupSimpleEdgesProg g₁)
    (eb1 + 4 * a.numEdges ≤ s₁.frontier ∧
      Fits w (s₁.frontier + (13 * a.numEdges + 2 * a.numVertices)) ∧
      ∀ j < a.numEdges, s₁.mem (eb1 + 4 * j) < a.numVertices ∧
        s₁.mem (eb1 + 4 * j + 1) < a.numVertices) ∧
    (dd.edgeBase + 4 * dd.numEdges ≤ s₂.frontier ∧
      Fits w (s₂.frontier + (dd.numVertices + 4 * dd.numEdges + 1)) ∧
      ∀ j < dd.numEdges, s₂.mem (dd.edgeBase + 4 * j) < dd.numVertices ∧
        s₂.mem (dd.edgeBase + 4 * j + 1) < dd.numVertices) := by
  obtain ⟨rawEs, hlen, hraw⟩ := exists_rawEdges_of_initPreprocessSafe hsafe
  have h1 := (initIndexedEdges_spec hsafe.1 hwf hraw (hlen.symm ▸ hsafe.2.1)
    (by rw [hlen]; fits [hsafe.2.2.1])).post
  rw [hlen, clientResult_width, clientState_width] at h1
  obtain ⟨heb1, hs1_fr, hwf1, hidx1⟩ := h1
  let es1 : List (IndexedEdge a.numVertices) := rawEs.mapIdx fun i e => ⟨e.u, e.v, e.weight, i⟩
  have hlen1 : es1.length = a.numEdges := by simp [es1, hlen]
  have h2 := (dedupSimpleEdgesProg_spec (es := es1) hsafe.1 hwf1 hidx1
    (by rw [hlen1, heb1, hs1_fr]) (by rw [hlen1, hs1_fr]; fits [hsafe.2.2.1])).post
  simp only [hlen1, clientResult_width w, clientState_width w] at h2
  obtain ⟨hdd_n, hdd_fr, hs2_fr, _, esOut, hesOut_len, hesOut_sub, hholds2, _⟩ := h2
  have : esOut.length ≤ a.numEdges := hlen1 ▸ hesOut_sub.length_le
  exact ⟨⟨by omega, by rw [hs1_fr]; fits [hsafe.2.2.1],
      fun j hj => hidx1.endpoints_lt j (hlen1.symm ▸ hj)⟩,
    hdd_fr, by rw [hdd_n]; fits [hs1_fr, hs2_fr, hsafe.2.2.1],
    fun j hj => by rw [hdd_n]; exact hholds2.endpoints_lt j (hesOut_len.symm ▸ hj)⟩

/-- Uniform `Realizes .exact` certificate for `initPreprocessProg` with `work = 0`. -/
theorem realizes_initPreprocessProg : Realizes .exact
    initPreprocessProg WordEncoding.encode WordEncoding.encode
    initPreprocessProgSafe (fun _ _ => 0) := by
  unfold initPreprocessProg
  realize [realizes_initIndexedEdges, realizes_dedupSimpleEdgesProg, realizes_compactVerticesProg]
  all_goals
    obtain ⟨p1, p2⟩ := initPreprocess_word_post hmem h
    first
      | exact h.1 | exact h.2.1 | fits [h.2.2.1]
      | exact p1.1 | exact p1.2.2 | exact p2.1 | exact p2.2.2

/-- Framed `O(m + n)` specification for `initPreprocessProg`: indexes raw stride-3 edges,
deduplicates self-loops and parallel edges, and compacts isolated vertices, returning a simple
non-isolated `GraphSlice` `res` above `s.frontier` satisfying `res.numVertices ≤ 2 * res.numEdges`
and initial `MSFLiftInv es [] es₀`, in at most `63 * es.length + 9 * n + 9` memory operations
with `Modifies ∅`. -/
theorem initPreprocessProg_spec {w n inBase : ℕ} {es : List (WeightedEdge n ℕ)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hraw : HoldsEdges inBase es s.mem) (hin : inBase + 3 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (21 * es.length + 3 * n + 1))) :
    Memory.FramedTriple w s (initPreprocessProg ⟨n, es.length, inBase⟩)
      (63 * es.length + 9 * n + 9) ∅ fun res s' =>
        res.numVertices ≤ 2 * res.numEdges ∧
        res.numVertices ≤ n ∧
        res.numEdges ≤ es.length ∧
        s.frontier ≤ res.edgeBase ∧
        res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + (21 * es.length + 3 * n + 1) ∧
        Memory.WellFormed w s' ∧
        ∃ es₀ : List (IndexedEdge res.numVertices),
          es₀.length = res.numEdges ∧
          HoldsIndexedEdges res.edgeBase es₀ s'.mem ∧
          IsSimple (edgeEnds (es₀.map IndexedEdge.toWeighted)) ∧
          (res.numEdges = 0 ↔ ∀ e ∈ es, e.u = e.v) ∧
          MSFLiftInv es [] es₀ := by
  dsimp only [initPreprocessProg]
  let es1 : List (IndexedEdge n) := es.mapIdx fun i e => ⟨e.u, e.v, e.weight, i⟩
  have hes1_len : es1.length = es.length := by simp [es1]
  obtain ⟨eb1, s₁, -, -, h1, -, heb1, hs1_fr, hwf1, hholds1⟩ :=
    (initIndexedEdges_spec h16 hwf hraw hin (by fits)).exists_eq
  obtain ⟨dd, s₂, -, -, h2, hmod₂, hdd_n, hdd_fr, hs2_fr, hwf2, esOut1, hesOut1_len, hesOut1_sub,
      hholds2, hdedup_eq, hsimp2, hdedup_rep⟩ :=
    (dedupSimpleEdgesProg_spec (es := es1) h16 hwf1 hholds1 (by rw [hes1_len, heb1, hs1_fr])
      (by rw [hes1_len, hs1_fr]; fits)).exists_eq
  simp only [hes1_len] at h2 hs2_fr
  have hm1_le : esOut1.length ≤ es.length := hes1_len ▸ hesOut1_sub.length_le
  obtain ⟨cp, s₃, -, -, h3, -, _, hcp_eb, hcp_n, hs3_fr, hwf3, lift, es₀, hlift_inj,
      hes₀_len, hholds3, _, hnoiso, hlift_eq⟩ :=
    (compactVerticesProg_spec (es := esOut1) h16 hwf2 hholds2 (hesOut1_len ▸ hdd_fr)
      (by fits)).exists_eq
  rw [show (⟨n, esOut1.length, dd.edgeBase⟩ : GraphSlice) = dd by cases dd; simp_all] at h3
  framed_triple
  rw [← hesOut1_len]
  have hs1_le_s2 := hmod₂.1
  have hsp_range : (es₀.map IndexedEdge.id).Subperm (List.range es.length) :=
    let ⟨l, hp, hs⟩ := hesOut1_sub
    have hrg : es1.map IndexedEdge.id = List.range es.length :=
      List.ext_getElem (by simp [es1]) (by simp [es1])
    (List.map_map .. ▸ congrArg (List.map IndexedEdge.id) hlift_eq) ▸ hrg ▸
      ⟨l.map IndexedEdge.id, hp.map _, hs.map _⟩
  have hlt₀ (e) (he : e ∈ es₀) : e.id < es.length :=
    List.mem_range.1 (hsp_range.subset (List.mem_map_of_mem he))
  refine ⟨hes₀_len ▸ card_le_two_mul_of_noIsolated hnoiso, hcp_n, hm1_le,
    by dsimp only; omega, by dsimp only; omega, by omega, hwf3, es₀, hes₀_len, hholds3,
    compactVertices_isSimple hlift_eq hsimp2, ⟨fun h0 e he => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      by_contra hne
      obtain ⟨_, he', _⟩ := hdedup_rep _ (List.mem_mapIdx.2 ⟨i, hi, rfl⟩) hne
      simp [List.eq_nil_of_length_eq_zero h0] at he',
    fun hall => by
      by_contra hne
      have h0 := Nat.pos_of_ne_zero hne
      obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.1 (hesOut1_sub.subset (List.getElem_mem h0))
      exact ((isSimple_iff _).1 hsimp2).1 ⟨0, by simpa using h0⟩
        (by simp [edgeEnds_map_toWeighted, ← heq, hall es[i] (List.getElem_mem hi)])⟩,
    ⟨List.nodup_nil, let ⟨_, hp, hs⟩ := hsp_range; hp.nodup_iff.1 (List.nodup_range.sublist hs),
      hlt₀, by simp, fun L hL hmsf => ?_⟩⟩
  let remIds : List (Fin es.length) := L.attach.map fun ⟨e, he⟩ => ⟨e.id, hlt₀ e (hL.subset he)⟩
  let Lo : List (IndexedEdge n) := L.map fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩
  have hLo_sub : Lo.Subperm es1 :=
    let ⟨l, hp, hs⟩ := hL
    List.Subperm.trans (hlift_eq ▸ (⟨l.map _, hp.map _, hs.map _⟩ : Lo.Subperm _)) hesOut1_sub
  have hLo_eq : Lo.map IndexedEdge.toWeighted = remIds.map fun i => es[i.val] := by
    rw [show Lo = L.attach.map fun ⟨e, _⟩ => ⟨lift e.u, lift e.v, e.weight, e.id⟩ by simp [Lo]]
    simp only [remIds, List.map_map]
    refine List.map_congr_left fun ⟨e, he⟩ _ => ?_
    obtain ⟨j, _, hj⟩ := List.mem_mapIdx.1 (hLo_sub.subset (List.mem_map_of_mem he))
    rcases IndexedEdge.mk.inj hj with ⟨hu, hv, hw, rfl⟩
    simp only [Function.comp_apply, IndexedEdge.toWeighted, ← hu, ← hv, ← hw]
  exact ⟨remIds, by simp [remIds],
    List.nil_append _ ▸ hLo_eq ▸
      (List.ext_getElem (by simp [es1]) (by simp [es1, IndexedEdge.toWeighted]) :
        es1.map IndexedEdge.toWeighted = es) ▸ isMinSpanningForest_of_dedupSimpleEdges _ _
        (hdedup_eq ▸ contractEdgeList_map_toWeighted lift L ▸
          compactVertices_isMinSpanningForest hlift_inj hlift_eq hmsf)⟩

/-- Any safe Word-RAM state for `initPreprocessProg` outputs at most `a.numVertices` compacted
vertices. -/
theorem initPreprocessProg_numVertices_le {w : ℕ} {a : InitPreprocessArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsafe : initPreprocessProgSafe w a s) :
    ((Memory.spec 0).clientResult s (initPreprocessProg a)).numVertices ≤ a.numVertices := by
  rcases a with ⟨n, m, inBase⟩
  obtain ⟨rawEs, hlen, hraw⟩ := exists_rawEdges_of_initPreprocessSafe hsafe
  have h := (initPreprocessProg_spec hsafe.1 hwf hraw
    (hlen.symm ▸ hsafe.2.1) (hlen.symm ▸ hsafe.2.2.1)).post
  rw [clientResult_width] at h
  simpa [hlen] using h.2.1

/-! ## Section 3: 3-Stage Borůvka Contraction Pipeline -/

/-- Input arguments for `boruvkaThreeStageProg`. -/
structure BoruvkaStageArgs where
  /-- Current vertex count `nCur`. -/
  numVertices : ℕ
  /-- Current edge count `mCur`. -/
  numEdges : ℕ
  /-- Base address of current stride-4 `IndexedEdge` array. -/
  edgeBase : ℕ
  /-- Base address of accumulated original MSF edge-ID array. -/
  selBase : ℕ
  /-- Current number of edge IDs already stored at `selBase`. -/
  selOff : ℕ
  deriving DecidableEq

/-- Faithful 5-word encoding of `BoruvkaStageArgs` as
`[numVertices, numEdges, edgeBase, selBase, selOff]`. -/
word_enc_structure encBoruvkaStageArgs : BoruvkaStageArgs where
  numVertices : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  selBase : wordWords,
  selOff : wordWords

instance : WordEncoding BoruvkaStageArgs := ⟨5, encBoruvkaStageArgs⟩

/-- Output state returned by a Borůvka contraction stage program. -/
structure BoruvkaStageResult where
  /-- Remaining active vertex count after contraction. -/
  numVertices : ℕ
  /-- Remaining edge count after contraction and deduplication. -/
  numEdges : ℕ
  /-- Base address of the compacted, deduplicated stride-4 output edges. -/
  edgeBase : ℕ
  /-- Updated number of accumulated original MSF edge IDs stored at `selBase`. -/
  selOff : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `BoruvkaStageResult` as
`[numVertices, numEdges, edgeBase, selOff]`. -/
word_enc_structure encBoruvkaStageResult : BoruvkaStageResult where
  numVertices : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  selOff : wordWords

instance : WordEncoding BoruvkaStageResult := ⟨4, encBoruvkaStageResult⟩

private def boruvkaStagePre (fBound : ℕ → ℕ → ℕ) (w : ℕ) (a : BoruvkaStageArgs)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧
  a.edgeBase + 4 * a.numEdges ≤ s.frontier ∧
  a.selBase + a.selOff + a.numEdges ≤ s.frontier ∧
  Fits w (s.frontier + fBound a.numVertices a.numEdges) ∧
  ∀ j < a.numEdges,
    s.mem (a.edgeBase + 4 * j) < a.numVertices ∧
    s.mem (a.edgeBase + 4 * j + 1) < a.numVertices

private def boruvkaOneStageProg (a : BoruvkaStageArgs) : Memory.Prog BoruvkaStageResult := do
  let b ← boruvkaStepProg ⟨a.numVertices, a.numEdges, a.edgeBase⟩
  let sl ← appendSelIdsProg ⟨b.selBase, a.selBase, a.selOff, b.selCount⟩
  pure ⟨b.outVertices, b.outEdges, b.outBase, sl⟩

private def boruvkaOneStageProgSafe (w : ℕ) (a : BoruvkaStageArgs) (s : Memory.State) : Prop :=
  boruvkaStagePre (fun n m => 22 * m + 16 * n + 4) w a s

private theorem boruvkaOneStage_core_spec {w : ℕ} {a : BoruvkaStageArgs}
    {esCur : List (IndexedEdge a.numVertices)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hholds : HoldsIndexedEdges a.edgeBase esCur s.mem)
    (hlen : esCur.length = a.numEdges)
    (hedges_fr : a.edgeBase + 4 * a.numEdges ≤ s.frontier)
    (hsel_fr : a.selBase + a.selOff + a.numEdges ≤ s.frontier)
    (hfit : Fits w (s.frontier + (22 * a.numEdges + 16 * a.numVertices + 4))) :
    Memory.FramedTriple w s (boruvkaOneStageProg a)
      (78 * a.numEdges + 61 * a.numVertices + 34)
      (Set.Ico (a.selBase + a.selOff) (a.selBase + a.selOff + a.numEdges))
      fun res s' =>
        2 * res.numVertices ≤ a.numVertices ∧
        a.selOff ≤ res.selOff ∧
        res.selOff + res.numEdges ≤ a.selOff + a.numEdges ∧
        s.frontier ≤ res.edgeBase ∧
        res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + (22 * a.numEdges + 16 * a.numVertices + 4) ∧
        Memory.WellFormed w s' ∧
        ∃ (selIdxs : List (Fin esCur.length)) (esOut : List (IndexedEdge res.numVertices)),
          selIdxs.length = res.selOff - a.selOff ∧
          selIdxs.Nodup ∧
          esOut.length = res.numEdges ∧
          HoldsIndexedEdges res.edgeBase esOut s'.mem ∧
          IsSimple (edgeEnds (esOut.map IndexedEdge.toWeighted)) ∧
          (∀ j (hj : j < selIdxs.length),
            s'.mem (a.selBase + a.selOff + j) = (esCur[selIdxs[j].val]).id) ∧
          (∀ e ∈ esOut, ∃ i ∈ esCur, e.id = i.id) ∧
          ((esCur.map IndexedEdge.id).Nodup →
            (∀ i ∈ selIdxs, ∀ e ∈ esOut, e.id ≠ (esCur[i.val]).id) ∧
            (esOut.map IndexedEdge.id).Nodup) ∧
          (∀ L_out : List (IndexedEdge res.numVertices),
            L_out.Subperm esOut →
            IsMinSpanningForest (esOut.map IndexedEdge.toWeighted)
              (L_out.map IndexedEdge.toWeighted) →
            ∃ L_orig : List (IndexedEdge a.numVertices),
              (selIdxs.map (fun i => esCur[i.val]) ++ L_orig).Subperm esCur ∧
              L_orig.map IndexedEdge.id = L_out.map IndexedEdge.id ∧
              IsMinSpanningForest (esCur.map IndexedEdge.toWeighted)
                ((selIdxs.map (fun i => esCur[i.val]) ++ L_orig).map IndexedEdge.toWeighted)) := by
  dsimp only [boruvkaOneStageProg]
  obtain ⟨b, s₁, -, -, hb, -, hs1_fr, hsel_ge, hsel_fr1, hout_ge, hout_fr1, hn_out, hm_out, _,
      hsel_le, hwf₁, selIdxs, outIdxs, esOut, hsel_len, hsel_nd, hout_len, hout_nd, hesOut_len,
      hdisj_io, hholds_sel, hholds_out, hsimp_out, _, hid_out, hmsf_lift, _, _⟩ :=
    (boruvkaStepProg_spec h16 hwf hholds (hlen.symm ▸ hedges_fr) (hlen.symm ▸ hfit)).exists_eq
  simp only [hlen] at hb hs1_fr
  have hsum_step : b.selCount + b.outEdges ≤ a.numEdges := by
    simpa [hsel_len, hout_len, hlen] using
      (List.subperm_of_subset (List.nodup_append.2 ⟨hsel_nd, hout_nd, by grind⟩)
        fun _ _ => List.mem_finRange _).length_le
  let selSrcEs := selIdxs.map fun i => esCur[i.val]
  have hselSrc_len : selSrcEs.length = b.selCount := by simp [selSrcEs, hsel_len]
  obtain ⟨sl, s₂, -, -, ha', -, ⟨hsl_eq, hs2_fr, hwf₂, hwritten⟩, hholds_out2⟩ :=
    (holdsIndexedEdges_frame_mem
      ((appendSelIdsProg_spec (srcEs := selSrcEs) (dstBase := a.selBase) (dstOff := a.selOff)
        h16 hwf₁ hholds_sel (hselSrc_len.symm ▸ hsel_fr1) (by rw [hselSrc_len]; omega)
        (Or.inr (by rw [hselSrc_len]; omega))).frame_mono
          (S' := Set.Ico (a.selBase + a.selOff) (a.selBase + a.selOff + a.numEdges))
          (Set.Ico_subset_Ico_right (by omega)))
      hholds_out (Set.disjoint_left.2 fun _ _ _ => by region_omega)
      (hesOut_len.symm ▸ hout_fr1)).exists_eq
  rw [hselSrc_len] at ha'
  framed_triple
  refine ⟨hn_out, by dsimp only; omega, by dsimp only; omega, hout_ge, hs2_fr ▸ hout_fr1,
    by omega, hwf₂, selIdxs, esOut, by dsimp only; omega, hsel_nd, hesOut_len, hholds_out2,
    hsimp_out, fun j hj => (hwritten j (by simpa [selSrcEs] using hj)).trans (by simp [selSrcEs]),
    fun e he =>
      let ⟨i, _, hi⟩ := List.mem_map.1 (hid_out ▸ List.mem_map_of_mem he)
      ⟨esCur[i.val], List.getElem_mem _, hi.symm⟩,
    fun hnd_id => ⟨fun i hi e he hid => by
      obtain ⟨io, hio, hio_eq⟩ := List.mem_map.1 (hid_out ▸ List.mem_map_of_mem he)
      exact hdisj_io io (Fin.ext (hnd_id.eq_of_getElem_eq (i := io.val) (j := i.val)
        (by simp) (by simp) (by simpa [hio_eq] using hid)) ▸ hi) hio,
      hid_out ▸ nodup_map_id_of_nodup hnd_id hout_nd⟩, hmsf_lift⟩

private theorem boruvkaOneStage_word_post {w : ℕ} {fBound : ℕ → ℕ → ℕ}
    {a : BoruvkaStageArgs} {s : Memory.State}
    (hf : 22 * a.numEdges + 16 * a.numVertices + 4 ≤ fBound a.numVertices a.numEdges)
    (hwf : Memory.WellFormed w s) (hsafe : boruvkaStagePre fBound w a s) :
    let g : GraphSlice := ⟨a.numVertices, a.numEdges, a.edgeBase⟩
    let b := (Memory.spec 0).clientResult s (boruvkaStepProg g)
    let s₁ := (Memory.spec 0).clientState s (boruvkaStepProg g)
    let res := (Memory.spec 0).clientResult s (boruvkaOneStageProg a)
    let s₂ := (Memory.spec 0).clientState s (boruvkaOneStageProg a)
    (Fits w 16 ∧ b.selBase + 4 * b.selCount ≤ s₁.frontier ∧
      a.selBase + a.selOff + b.selCount ≤ s₁.frontier) ∧
    ∀ fNext : ℕ → ℕ → ℕ,
      (∀ n₁ m₁, 2 * n₁ ≤ a.numVertices → m₁ ≤ a.numEdges →
        22 * a.numEdges + 16 * a.numVertices + 4 + fNext n₁ m₁ ≤
          fBound a.numVertices a.numEdges) →
      boruvkaStagePre fNext w
        ⟨res.numVertices, res.numEdges, res.edgeBase, a.selBase, res.selOff⟩ s₂ ∧
      Memory.WellFormed w s₂ := by
  obtain ⟨h16, hed_fr, hsel_fr, hfit_f, hends⟩ := hsafe
  obtain ⟨esCur, hlen, hholds⟩ := exists_indexedEdges_of_mem_lt hends
  have hb := boruvkaStepProg_spec h16 hwf hholds (hlen.symm ▸ hed_fr) (by rw [hlen]; fits [hfit_f])
  have hc := boruvkaOneStage_core_spec h16 hwf hholds hlen hed_fr hsel_fr (by fits [hfit_f])
  have ⟨hmod₁, hp₁, hmod₂, hp₂⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨hb.modifies, hb.post, hc.modifies, hc.post⟩
  simp only [hlen, clientResult_width w, clientState_width w] at hmod₁ hp₁ hmod₂ hp₂
  obtain ⟨hn_out, hoff_le, hsum_out, _, hout_fr2, hs2_le, hwf₂, _, _, _, _, hesOut_len,
    hholds_out2, _⟩ := hp₂
  have hm1 := hmod₁.1
  have hm2 := hmod₂.1
  have hsel_le := hp₁.2.2.2.2.2.2.2.2.1
  exact ⟨⟨h16, hp₁.2.2.1, by omega⟩, fun fNext hfNext =>
    have := hfNext ((Memory.spec 0).clientResult s (boruvkaOneStageProg a)).numVertices
      ((Memory.spec 0).clientResult s (boruvkaOneStageProg a)).numEdges hn_out (by omega)
    ⟨⟨h16, hout_fr2, by dsimp only; omega, by dsimp only; fits [hfit_f], fun j hj => by
      simpa only [clientResult_width w] using hholds_out2.endpoints_lt j (hesOut_len.symm ▸ hj)⟩,
      hwf₂⟩⟩

private abbrev BoruvkaStagePost (w : ℕ) {n nCur : ℕ} (es : List (WeightedEdge n ℕ))
    (accIds : List (Fin es.length)) (esCur : List (IndexedEdge nCur))
    (selBase mulFactor frontBound : ℕ) (s : Memory.State)
    (res : BoruvkaStageResult) (s' : Memory.State) : Prop :=
  mulFactor * res.numVertices ≤ nCur ∧
  accIds.length ≤ res.selOff ∧
  res.selOff + res.numEdges ≤ accIds.length + esCur.length ∧
  s.frontier ≤ res.edgeBase ∧
  res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
  s'.frontier ≤ s.frontier + frontBound ∧
  Memory.WellFormed w s' ∧
  ∃ (accIds' : List (Fin es.length)) (es' : List (IndexedEdge res.numVertices)),
    es'.length = res.numEdges ∧
    HoldsIndexedEdges res.edgeBase es' s'.mem ∧
    IsSimple (edgeEnds (es'.map IndexedEdge.toWeighted)) ∧
    accIds'.length = res.selOff ∧
    (∀ j (hj : j < accIds'.length), s'.mem (selBase + j) = accIds'[j].val) ∧
    MSFLiftInv es accIds' es'

private theorem realizes_boruvkaOneStageProg : Realizes .exact
    boruvkaOneStageProg WordEncoding.encode WordEncoding.encode
    boruvkaOneStageProgSafe (fun _ _ => 0) := by
  unfold boruvkaOneStageProg
  realize [realizes_boruvkaStepProg, realizes_appendSelIdsProg]
  all_goals
    obtain ⟨p1, _⟩ := boruvkaOneStage_word_post le_rfl hmem h
    try dsimp only [appendSelIdsProgSafe]
    first | exact h.1 | exact h.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2 | exact p1

private theorem boruvkaOneStageProg_spec {w n nCur edgeBase selBase : ℕ}
    {es : List (WeightedEdge n ℕ)} {accIds : List (Fin es.length)}
    {esCur : List (IndexedEdge nCur)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hholds : HoldsIndexedEdges edgeBase esCur s.mem)
    (hedges_fr : edgeBase + 4 * esCur.length ≤ s.frontier)
    (hacc_mem : ∀ j (hj : j < accIds.length), s.mem (selBase + j) = accIds[j].val)
    (hsel_fr : selBase + accIds.length + esCur.length ≤ s.frontier)
    (hinv : MSFLiftInv es accIds esCur)
    (hfit : Fits w (s.frontier + (22 * esCur.length + 16 * nCur + 4))) :
    Memory.FramedTriple w s
      (boruvkaOneStageProg ⟨nCur, esCur.length, edgeBase, selBase, accIds.length⟩)
      (78 * esCur.length + 61 * nCur + 34)
      (Set.Ico (selBase + accIds.length) (selBase + accIds.length + esCur.length))
      (BoruvkaStagePost w es accIds esCur selBase 2 (22 * esCur.length + 16 * nCur + 4) s) := by
  have hkept := (boruvkaOneStage_core_spec
    (a := ⟨nCur, esCur.length, edgeBase, selBase, accIds.length⟩)
    h16 hwf hholds rfl hedges_fr hsel_fr hfit).frame_mem
    (D := Set.Ico selBase (selBase + accIds.length))
    (R := fun m => ∀ j (hj : j < accIds.length), m (selBase + j) = accIds[j].val) hacc_mem
    (fun _ _ heq hm j hj => (heq _ (by region_omega)).symm.trans (hm j hj))
    (Set.disjoint_left.2 fun _ _ _ => by region_omega) (fun _ _ => by region_omega)
  refine hkept.mono le_rfl fun res s'
    ⟨⟨hn_out, hoff_le, hsum_out, hout_ge, hout_fr, hs_le, hwf', selIdxs, esOut, hsel_len,
      hsel_nd, hesOut_len, hholds_out, hsimp_out, hwritten, hesOut_id, hdisj_nodup,
      hmsf_lift⟩, hacc_kept⟩ => ?_
  have ⟨hdisj_io, hesOut_nd⟩ := hdisj_nodup hinv.2.1
  let newIds : List (Fin es.length) :=
    selIdxs.map fun i => ⟨(esCur[i.val]).id, hinv.2.2.1 _ (List.getElem_mem _)⟩
  have hnew_val : newIds.map Fin.val = selIdxs.map (fun i => (esCur[i.val]).id) := by simp [newIds]
  have hacc'_nd : (accIds ++ newIds).Nodup := List.nodup_append.2
    ⟨hinv.1, List.Nodup.of_map Fin.val (hnew_val ▸ nodup_map_id_of_nodup hinv.2.1 hsel_nd),
      fun i hi j hj heq => by
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 (heq ▸ hj)
        exact hinv.2.2.2.1 _ hi esCur[k.val] (List.getElem_mem _) rfl⟩
  have hesOut_disj : ∀ i ∈ accIds ++ newIds, ∀ e ∈ esOut, e.id ≠ i.val := fun i hi e he hid => by
    rcases List.mem_append.1 hi with hi1 | hi2
    · obtain ⟨c, hc, hcid⟩ := hesOut_id e he
      exact hinv.2.2.2.1 i hi1 c hc (hcid ▸ hid)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi2
      exact hdisj_io k hk e he hid
  refine ⟨hn_out, hoff_le, hsum_out, hout_ge, hout_fr, hs_le, hwf', accIds ++ newIds, esOut,
    hesOut_len, hholds_out, hsimp_out, by simp [newIds, hsel_len, hoff_le],
    selBuf_holds_append hacc_kept
      (fun j hj => by simpa [newIds] using hwritten j (by simpa [newIds] using hj)),
    hacc'_nd, hesOut_nd, fun e he => let ⟨c, hc, hid⟩ := hesOut_id e he; hid ▸ hinv.2.2.1 c hc,
    hesOut_disj, fun L_out hL_sub hL_msf => ?_⟩
  obtain ⟨L_orig, hL_orig_sub, hL_orig_id, hL_orig_msf⟩ := hmsf_lift L_out hL_sub hL_msf
  obtain ⟨remIds, hrem_val, hrem_msf⟩ := hinv.2.2.2.2 _ hL_orig_sub hL_orig_msf
  have hsplit : remIds.map Fin.val = newIds.map Fin.val ++ L_orig.map IndexedEdge.id := by
    simp only [hrem_val, List.map_append, List.map_map, Function.comp_def, ← hnew_val]
  have hr1 : remIds.take newIds.length = newIds := List.map_injective_iff.2 Fin.val_injective <| by
    simpa [List.map_take, List.take_left' (List.length_map _)] using
      congrArg (List.take newIds.length) hsplit
  refine ⟨remIds.drop newIds.length, by
    simpa [hL_orig_id, List.map_drop, List.drop_left' (List.length_map _)] using
      congrArg (List.drop newIds.length) hsplit, ?_⟩
  rwa [← List.take_append_drop newIds.length remIds, hr1, ← List.append_assoc] at hrem_msf

private theorem boruvkaStage_seq_spec
    {w n nCur edgeBase selBase mulA costA frontA costOut frontOut : ℕ}
    {es : List (WeightedEdge n ℕ)} {accIds : List (Fin es.length)}
    {esCur : List (IndexedEdge nCur)} {s : Memory.State}
    {progA : BoruvkaStageArgs → Memory.Prog BoruvkaStageResult}
    (h16 : Fits w 16) (_hwf : Memory.WellFormed w s)
    (hsel_fr : selBase + accIds.length + esCur.length ≤ s.frontier)
    (hA : Memory.FramedTriple w s
      (progA ⟨nCur, esCur.length, edgeBase, selBase, accIds.length⟩) costA
      (Set.Ico (selBase + accIds.length) (selBase + accIds.length + esCur.length))
      (BoruvkaStagePost w es accIds esCur selBase mulA frontA s))
    (hmul_pos : 0 < mulA)
    (hcost : costA + (78 * esCur.length + 61 * (nCur / mulA) + 34) ≤ costOut)
    (hfront : frontA + (22 * esCur.length + 16 * (nCur / mulA) + 4) ≤ frontOut)
    (hfit2 : ∀ r1 : BoruvkaStageResult, mulA * r1.numVertices ≤ nCur →
      accIds.length ≤ r1.selOff →
      r1.selOff + r1.numEdges ≤ accIds.length + esCur.length →
      Fits w (s.frontier + frontA + (22 * r1.numEdges + 16 * r1.numVertices + 4))) :
    let S := Set.Ico (selBase + accIds.length) (selBase + accIds.length + esCur.length)
    Memory.FramedTriple w s
      (progA ⟨nCur, esCur.length, edgeBase, selBase, accIds.length⟩ >>= fun r1 =>
        boruvkaOneStageProg ⟨r1.numVertices, r1.numEdges, r1.edgeBase, selBase, r1.selOff⟩)
      costOut S
      (BoruvkaStagePost w es accIds esCur selBase (2 * mulA) frontOut s) := by
  refine (Memory.FramedTriple.bind_same (c₂ := 78 * esCur.length + 61 * (nCur / mulA) + 34)
    (hA.mono le_rfl fun r1 s₁ ⟨hmul1, hoff1, hsum1, hed1_ge, hed1_fr, hs1_le, hwf1, acc1, es1,
      hes1_len, hholds1, _, hacc1_len, hacc1_mem, hinv1⟩ => ?_)).mono hcost fun _ _ => id
  have hB := boruvkaOneStageProg_spec h16 hwf1 hholds1 (hes1_len.symm ▸ hed1_fr)
    hacc1_mem (by rw [hes1_len, hacc1_len]; omega) hinv1
    (by rw [hes1_len]; fits [hfit2 r1 hmul1 hoff1 hsum1])
  rw [hes1_len, hacc1_len] at hB
  have hmul_div : r1.numVertices ≤ nCur / mulA :=
    (Nat.le_div_iff_mul_le hmul_pos).2 (Nat.mul_comm mulA _ ▸ hmul1)
  exact (hB.frame_mono fun _ _ => by region_omega).mono (by omega) fun res s₂
    ⟨hn2, hoff2, hsum2, hed2_ge, hed2_fr, hs2_le, hwf2, acc2, es2, hes2_len, hholds2, hsimp2,
      hacc2_len, hacc2_mem, hinv2⟩ =>
    ⟨by rw [Nat.mul_assoc, Nat.mul_left_comm]
        exact (Nat.mul_le_mul_left mulA hn2).trans hmul1,
      by omega, by omega, by omega, hed2_fr, by omega, hwf2,
      acc2, es2, hes2_len, hholds2, hsimp2, hacc2_len, hacc2_mem, hinv2⟩

private def boruvkaTwoStageProg (a : BoruvkaStageArgs) : Memory.Prog BoruvkaStageResult := do
  let r1 ← boruvkaOneStageProg a
  boruvkaOneStageProg ⟨r1.numVertices, r1.numEdges, r1.edgeBase, a.selBase, r1.selOff⟩

private def boruvkaTwoStageProgSafe (w : ℕ) (a : BoruvkaStageArgs) (s : Memory.State) : Prop :=
  boruvkaStagePre (fun n m => 44 * m + 24 * n + 8) w a s

private theorem boruvkaStagePre_mono {f₁ f₂ : ℕ → ℕ → ℕ} {w : ℕ} {a : BoruvkaStageArgs}
    {s : Memory.State} (hle : f₁ a.numVertices a.numEdges ≤ f₂ a.numVertices a.numEdges)
    (h : boruvkaStagePre f₂ w a s) : boruvkaStagePre f₁ w a s :=
  ⟨h.1, h.2.1, h.2.2.1, by fits [h.2.2.2.1], h.2.2.2.2⟩

private theorem realizes_boruvkaTwoStageProg : Realizes .exact
    boruvkaTwoStageProg WordEncoding.encode WordEncoding.encode
    boruvkaTwoStageProgSafe (fun _ _ => 0) := by
  unfold boruvkaTwoStageProg
  realize [realizes_boruvkaOneStageProg]
  · exact boruvkaStagePre_mono (by omega) h
  · exact ((boruvkaOneStage_word_post (by omega) hmem h).2 (fun n m => 22 * m + 16 * n + 4)
      (by omega)).1

private theorem boruvkaTwoStageProg_spec {w n nCur edgeBase selBase : ℕ}
    {es : List (WeightedEdge n ℕ)} {accIds : List (Fin es.length)}
    {esCur : List (IndexedEdge nCur)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hholds : HoldsIndexedEdges edgeBase esCur s.mem)
    (hedges_fr : edgeBase + 4 * esCur.length ≤ s.frontier)
    (hacc_mem : ∀ j (hj : j < accIds.length), s.mem (selBase + j) = accIds[j].val)
    (hsel_fr : selBase + accIds.length + esCur.length ≤ s.frontier)
    (hinv : MSFLiftInv es accIds esCur)
    (hfit : Fits w (s.frontier + (44 * esCur.length + 24 * nCur + 8))) :
    Memory.FramedTriple w s
      (boruvkaTwoStageProg ⟨nCur, esCur.length, edgeBase, selBase, accIds.length⟩)
      (156 * esCur.length + 92 * nCur + 68)
      (Set.Ico (selBase + accIds.length) (selBase + accIds.length + esCur.length))
      (BoruvkaStagePost w es accIds esCur selBase 4 (44 * esCur.length + 24 * nCur + 8) s) :=
  boruvkaStage_seq_spec h16 hwf hsel_fr
    (boruvkaOneStageProg_spec h16 hwf hholds hedges_fr hacc_mem hsel_fr hinv (by fits))
    (by omega) (by omega) (by omega) fun r1 hn1 hoff1 hsum1 => by fits

/-- Execute three consecutive Borůvka contraction stages, appending selected original edge IDs
to `a.selBase` starting at `a.selOff`. -/
def boruvkaThreeStageProg (a : BoruvkaStageArgs) : Memory.Prog BoruvkaStageResult := do
  let r2 ← boruvkaTwoStageProg a
  boruvkaOneStageProg ⟨r2.numVertices, r2.numEdges, r2.edgeBase, a.selBase, r2.selOff⟩

/-- Closed-form Word-RAM safety domain for `boruvkaThreeStageProg`. -/
@[expose] def boruvkaThreeStageProgSafe (w : ℕ) (a : BoruvkaStageArgs)
    (s : Memory.State) : Prop :=
  Fits w 16 ∧
  a.edgeBase + 4 * a.numEdges ≤ s.frontier ∧
  a.selBase + a.selOff + a.numEdges ≤ s.frontier ∧
  Fits w (s.frontier + (66 * a.numEdges + 28 * a.numVertices + 12)) ∧
  ∀ j < a.numEdges,
    s.mem (a.edgeBase + 4 * j) < a.numVertices ∧
    s.mem (a.edgeBase + 4 * j + 1) < a.numVertices

/-- Uniform `Realizes .exact` certificate for `boruvkaThreeStageProg` with `work = 0`. -/
theorem realizes_boruvkaThreeStageProg : Realizes .exact
    boruvkaThreeStageProg WordEncoding.encode WordEncoding.encode
    boruvkaThreeStageProgSafe (fun _ _ => 0) := by
  unfold boruvkaThreeStageProg
  realize [realizes_boruvkaTwoStageProg, realizes_boruvkaOneStageProg]
  · exact boruvkaStagePre_mono (by omega)
      (show boruvkaStagePre (fun n m => 66 * m + 28 * n + 12) w d s from h)
  · have ⟨hsafe1, hwf1⟩ := (boruvkaOneStage_word_post (by omega) hmem
      (show boruvkaStagePre (fun n m => 66 * m + 28 * n + 12) w d s from h)).2
      (fun n m => 44 * m + 24 * n + 8) (by omega)
    simpa only [boruvkaOneStageProgSafe, boruvkaTwoStageProg, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientState_bind] using
      ((boruvkaOneStage_word_post (by omega) hwf1 hsafe1).2
        (fun n m => 22 * m + 16 * n + 4) (by omega)).1

/-- Framed `O(m + n)` specification for `boruvkaThreeStageProg`: runs three Borůvka contraction
stages, reducing active vertices by at least a factor of `8` (`8 * res.numVertices ≤ nCur`),
appending selected original edge IDs onto `selBase + accIds.length`, preserving `MSFLiftInv`, and
modifying only `Set.Ico (selBase + accIds.length) (selBase + accIds.length + esCur.length)`, in at
most `234 * esCur.length + 108 * nCur + 102` memory operations. -/
theorem boruvkaThreeStageProg_spec {w n nCur edgeBase selBase : ℕ}
    {es : List (WeightedEdge n ℕ)} {accIds : List (Fin es.length)}
    {esCur : List (IndexedEdge nCur)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hholds : HoldsIndexedEdges edgeBase esCur s.mem)
    (hedges_fr : edgeBase + 4 * esCur.length ≤ s.frontier)
    (hacc_mem : ∀ j (hj : j < accIds.length), s.mem (selBase + j) = accIds[j].val)
    (hsel_fr : selBase + accIds.length + esCur.length ≤ s.frontier)
    (hinv : MSFLiftInv es accIds esCur)
    (hfit : Fits w (s.frontier + (66 * esCur.length + 28 * nCur + 12))) :
    Memory.FramedTriple w s
      (boruvkaThreeStageProg ⟨nCur, esCur.length, edgeBase, selBase, accIds.length⟩)
      (234 * esCur.length + 108 * nCur + 102)
      (Set.Ico (selBase + accIds.length) (selBase + accIds.length + esCur.length))
      fun res s' =>
        8 * res.numVertices ≤ nCur ∧
        accIds.length ≤ res.selOff ∧
        res.selOff + res.numEdges ≤ accIds.length + esCur.length ∧
        s.frontier ≤ res.edgeBase ∧
        res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + (66 * esCur.length + 28 * nCur + 12) ∧
        Memory.WellFormed w s' ∧
        ∃ (accIds' : List (Fin es.length)) (es' : List (IndexedEdge res.numVertices)),
          es'.length = res.numEdges ∧
          HoldsIndexedEdges res.edgeBase es' s'.mem ∧
          IsSimple (edgeEnds (es'.map IndexedEdge.toWeighted)) ∧
          accIds'.length = res.selOff ∧
          (∀ j (hj : j < accIds'.length), s'.mem (selBase + j) = accIds'[j].val) ∧
          MSFLiftInv es accIds' es' :=
  boruvkaStage_seq_spec h16 hwf hsel_fr
    (boruvkaTwoStageProg_spec h16 hwf hholds hedges_fr hacc_mem hsel_fr hinv (by fits))
    (by omega) (by omega) (by omega) fun r2 hn2 hoff2 hsum2 => by fits

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
