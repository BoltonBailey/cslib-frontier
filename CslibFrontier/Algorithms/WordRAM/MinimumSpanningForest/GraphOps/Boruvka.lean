/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.BoruvkaSelect
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Dedup
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Components
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Subperm
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Linear-Time Borůvka Contraction Step

Implements one linear-time Borůvka contraction step ([PettieRamachandran2002], Section 2.1,
p. 18; toward Theorem 5.8, #8624) on `Cslib.DataStructure.Memory.Prog` over stride-4
`IndexedEdge` multigraphs (admitting disconnected graphs, self-loops, parallel edges, and
duplicate `ℕ` weights). Whereas [PettieRamachandran2002] assumes distinct edge weights and
groups two rounds as `Boruvka2`, this module implements a single contraction round with tied
weights broken deterministically by smallest list index, reducing the remaining vertex count to at
most half of the total input vertices after dropping isolated output vertices
(`2 * res.outVertices ≤ n`) in `O(m + n)` memory operations with `work = 0` and preserving MSF
liftability, re-exporting minimum-edge selection and edge collection from `GraphOps.BoruvkaSelect`.

## Main definitions

* `BoruvkaPartitionResult`, `BoruvkaShrinkArgs`, `BoruvkaStepResult`: argument/result encodings for
  the partition, shrink, and combined Borůvka step programs.
* `boruvkaPartitionProg`: runs `boruvkaMinProg`, `boruvkaSelectProg`, and
  `connectedComponentsProg` in `O(m + n)` time.
* `boruvkaShrinkProg`: runs `contractEdgesProg`, `dedupSimpleEdgesProg`, and `compactVerticesProg`
  in `O(m + nComp)` time.
* `boruvkaStepProg`: runs one full Borůvka contraction round in `O(m + n)` time.

## Main results

* `realizes_boruvkaPartitionProg`, `boruvkaPartitionProg_spec`: WordRAM realization and framed
  `O(m + n)` specification for `boruvkaPartitionProg`.
* `realizes_boruvkaShrinkProg`, `boruvkaShrinkProg_spec`: WordRAM realization and framed
  `O(m + nComp)` specification for `boruvkaShrinkProg`.
* `realizes_boruvkaStepProg`, `boruvkaStepProg_spec`: WordRAM realization and framed `O(m + n)`
  specification for `boruvkaStepProg`, reducing the remaining non-isolated output vertex count to
  at most half of the total input vertices (`2 * res.outVertices ≤ n`) and preserving minimum
  spanning forest liftability.
* `boruvkaStepProg_lift_msf`: pure lifting theorem recovering an MSF of the original graph from an
  MSF of the compacted contracted output.

## References

* [PettieRamachandran2002] Seth Pettie and Vijaya Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*, Journal of the ACM 49(1), 16–34, 2002.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.Kruskal
open Cslib.Query.MinimumSpanningForest
open Cslib.ForMathlib.List (subperm_map)
open Cslib.ForMathlib.List.Subperm (append_of_disjoint exists_map nodup)

/-! ## Public Argument and Result Encodings -/

/-- Output handles produced by `boruvkaPartitionProg`: selected edges plus component labels. -/
structure BoruvkaPartitionResult where
  /-- Base address of the stride-4 selected `IndexedEdge` array. -/
  selBase : ℕ
  /-- Number of selected Borůvka edges. -/
  selCount : ℕ
  /-- Base address of the length-`n` component label array. -/
  compBase : ℕ
  /-- Number of connected components induced by the selected edges. -/
  numComps : ℕ

/-- Faithful four-word encoding of `BoruvkaPartitionResult` as
`[selBase, selCount, compBase, numComps]`. -/
word_enc_structure encBoruvkaPartitionResult : BoruvkaPartitionResult where
  selBase : wordWords,
  selCount : wordWords,
  compBase : wordWords,
  numComps : wordWords

instance : WordEncoding BoruvkaPartitionResult := ⟨4, encBoruvkaPartitionResult⟩

/-- Arguments for `boruvkaShrinkProg`: input graph slice `(numVertices, numEdges, edgeBase)`,
number of components `numComps`, and component label array `compBase`. -/
structure BoruvkaShrinkArgs where
  /-- Number of input vertices `n`. -/
  numVertices : ℕ
  /-- Number of contracted components `nComp`. -/
  numComps : ℕ
  /-- Number of input edges `m`. -/
  numEdges : ℕ
  /-- Base address of the input stride-4 `IndexedEdge` array. -/
  edgeBase : ℕ
  /-- Base address of the length-`n` component label array. -/
  compBase : ℕ

/-- Faithful five-word encoding of `BoruvkaShrinkArgs` as
`[numVertices, numComps, numEdges, edgeBase, compBase]`. -/
word_enc_structure encBoruvkaShrinkArgs : BoruvkaShrinkArgs where
  numVertices : wordWords,
  numComps : wordWords,
  numEdges : wordWords,
  edgeBase : wordWords,
  compBase : wordWords

instance : WordEncoding BoruvkaShrinkArgs := ⟨5, encBoruvkaShrinkArgs⟩

/-- Output handles produced by `boruvkaStepProg`: selected Borůvka edges and shrunk graph slice. -/
structure BoruvkaStepResult where
  /-- Base address of the selected stride-4 `IndexedEdge` array. -/
  selBase : ℕ
  /-- Number of selected Borůvka edges. -/
  selCount : ℕ
  /-- Non-isolated output vertices kept (`2 * outVertices ≤ n` total input vertices). -/
  outVertices : ℕ
  /-- Number of output edges (`outEdges ≤ m`). -/
  outEdges : ℕ
  /-- Base address of the compacted, deduplicated stride-4 output edges. -/
  outBase : ℕ

/-- Faithful five-word encoding of `BoruvkaStepResult` as
`[selBase, selCount, outVertices, outEdges, outBase]`. -/
word_enc_structure encBoruvkaStepResult : BoruvkaStepResult where
  selBase : wordWords,
  selCount : wordWords,
  outVertices : wordWords,
  outEdges : wordWords,
  outBase : wordWords

instance : WordEncoding BoruvkaStepResult := ⟨5, encBoruvkaStepResult⟩

/-! ## Algebraic Helpers & Two-Phase Borůvka Contraction -/

private theorem boruvka_selected_extends_msf {n : ℕ} {es : List (IndexedEdge n)}
    {selIdxs : List (Fin es.length)} (hnd : selIdxs.Nodup)
    (hmin : ∀ idx ∈ selIdxs, ∃ x : Fin n,
      (es[idx.val]).u ≠ (es[idx.val]).v ∧ ((es[idx.val]).u = x ∨ (es[idx.val]).v = x) ∧
      ∀ j : Fin es.length, (es[j.val]).u ≠ (es[j.val]).v →
        ((es[j.val]).u = x ∨ (es[j.val]).v = x) →
        (es[idx.val]).weight < (es[j.val]).weight ∨
          ((es[idx.val]).weight = (es[j.val]).weight ∧ idx.val ≤ j.val)) :
    ∃ F_ext : List (WeightedEdge n ℕ),
      IsMinSpanningForest (es.map IndexedEdge.toWeighted)
        ((selIdxs.map fun i => es[i.val]).map IndexedEdge.toWeighted ++ F_ext) := by
  classical
  let esW := es.map IndexedEdge.toWeighted
  let ends := edgeEnds esW; let wt := edgeWeight esW
  let M := Cslib.Multigraph.msf ends wt Finset.univ
  let idxW : List (Fin esW.length) :=
    selIdxs.map fun i => ⟨i.val, by simp only [esW, List.length_map]; exact i.isLt⟩
  have hsub_W : ∀ i' ∈ idxW, i' ∈ M.toList := fun i' hi' => Finset.mem_toList.mpr <| by
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hi'
    obtain ⟨x, hne, hinc, hbest⟩ := hmin idx hidx
    refine Cslib.Multigraph.mem_msf_of_mem_edgeCut wt (P := ({x} : Set (Fin n)))
      (Finset.mem_univ _) (Graph.mem_edgeCut_iff.mpr <| by
        rcases hinc with h1 | h2
        · refine ⟨x, (es[idx.val]).v, ?_, rfl, fun heq => hne (h1.trans heq.symm)⟩
          change edgeEnds (es.map IndexedEdge.toWeighted) ⟨idx.val, _⟩ = _
          simp only [edgeEnds_map_toWeighted, h1]
        · refine ⟨x, (es[idx.val]).u, ?_, rfl, fun heq => hne (heq.trans h2.symm)⟩
          change edgeEnds (es.map IndexedEdge.toWeighted) ⟨idx.val, _⟩ = _
          simp only [edgeEnds_map_toWeighted, h2, Sym2.eq_swap])
      fun f _ hfcut => by
        obtain ⟨a, b, hab, ha, hb⟩ := Graph.mem_edgeCut_iff.1 hfcut
        simp only [Set.mem_singleton_iff] at ha hb; subst a
        let jf : Fin es.length := ⟨f.val, by simpa only [esW, List.length_map] using f.isLt⟩
        have hbest_f (hne_f : es[jf.val].u ≠ es[jf.val].v)
            (hinc_f : es[jf.val].u = x ∨ es[jf.val].v = x) :
            wt ⟨idx.val, by simp only [esW, List.length_map]; exact idx.isLt⟩ ≤ wt f :=
          (hbest jf hne_f hinc_f).elim
            (fun h => (Prod.Lex.toLex_lt_toLex.mpr (.inl (by
              simpa only [esW, List.getElem_map, IndexedEdge.toWeighted_weight] using h))).le)
            fun ⟨h1, h2⟩ => Prod.Lex.toLex_le_toLex.mpr (.inr ⟨by
              simpa only [esW, List.getElem_map, IndexedEdge.toWeighted_weight] using h1, h2⟩)
        change edgeEnds (es.map IndexedEdge.toWeighted) f = s(x, b) at hab
        rw [edgeEnds_map_toWeighted, Sym2.eq_iff] at hab
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hbest_f (fun heq => hb (h1.symm.trans (heq.trans h2)).symm) (.inl h1)
        · exact hbest_f (fun heq => hb (h2.symm.trans (heq.symm.trans h1)).symm) (.inr h2)
  have hm : ((selIdxs.map fun i => es[i.val]).map IndexedEdge.toWeighted).Subperm
      (msfEdges esW wt) := by
    rw [show (selIdxs.map fun i => es[i.val]).map IndexedEdge.toWeighted =
        idxW.map (fun i : Fin esW.length => esW[i.val]) from by
      simp only [idxW, esW, List.map_map, Function.comp_def, List.getElem_map]]
    exact subperm_map (fun i : Fin esW.length => esW[i.val]) (List.subperm_of_subset
      (hnd.map fun _ _ h => Fin.ext (Fin.mk.inj h)) hsub_W)
  exact exists_extend_isMinSpanningForest_of_subperm_msfEdges esW _ hm

private theorem isSimple_indexed_ne {n : ℕ} {es : List (IndexedEdge n)}
    (hs : IsSimple (edgeEnds (es.map IndexedEdge.toWeighted))) {j : ℕ} (hj : j < es.length) :
    (es[j]'hj).u ≠ (es[j]'hj).v := by
  have hno := ((isSimple_iff _).mp hs).1 ⟨j, by rw [List.length_map]; exact hj⟩
  simpa only [edgeEnds_map_toWeighted, Sym2.mk_isDiag_iff] using hno

private theorem compFn_eq_of_mem_sel {n nComp : ℕ} {es : List (IndexedEdge n)}
    {selIdxs : List (Fin es.length)} {compFn : Fin n → Fin nComp}
    (hcomp_rel : ∀ x y : Fin n, compFn x = compFn y ↔
      (edgePartition ((selIdxs.map fun i => es[i.val]).map IndexedEdge.toWeighted)).rel x y = true)
    {idx : Fin es.length} (hmem : idx ∈ selIdxs) :
    compFn (es[idx.val]).u = compFn (es[idx.val]).v :=
  (hcomp_rel _ _).mpr ((rel_edgePartition_iff_eqvGen _ _ _).mpr (.rel _ _
    ⟨(es[idx.val]).toWeighted, List.mem_map.mpr ⟨es[idx.val],
      List.mem_map.mpr ⟨idx, hmem, rfl⟩, rfl⟩, rfl, rfl⟩))

/-- Lifts any MSF `L_out` of the compacted deduplicated graph produced by `boruvkaStepProg` back
to original edges `L_orig` so `selEs ++ L_orig` is an MSF of `es`. -/
theorem boruvkaStepProg_lift_msf {n nComp nOut : ℕ}
    {es selEs : List (IndexedEdge n)}
    {compFn : Fin n → Fin nComp}
    {esCon esDedup : List (IndexedEdge nComp)}
    {lift : Fin nOut → Fin nComp}
    {esOut : List (IndexedEdge nOut)}
    (hsel_sub : selEs.Subperm es)
    (hsel_ext : ∃ F_ext : List (WeightedEdge n ℕ),
      IsMinSpanningForest (es.map IndexedEdge.toWeighted)
        (selEs.map IndexedEdge.toWeighted ++ F_ext))
    (hcomp_surj : Function.Surjective compFn)
    (hcomp_rel : ∀ x y : Fin n, compFn x = compFn y ↔
      (edgePartition (selEs.map IndexedEdge.toWeighted)).rel x y = true)
    (hes_con : es.map (fun e => ⟨compFn e.u, compFn e.v, e.weight, e.id⟩) = esCon)
    (hdedup_sub : esDedup.Subperm esCon)
    (hdedup_eq : esDedup.map IndexedEdge.toWeighted =
      dedupSimpleEdges (esCon.map IndexedEdge.toWeighted))
    (hdedup_simp : IsSimple (edgeEnds (esDedup.map IndexedEdge.toWeighted)))
    (hlift_inj : Function.Injective lift)
    (hes_compact : esOut.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = esDedup)
    {L_out : List (IndexedEdge nOut)}
    (hL_sub : L_out.Subperm esOut)
    (hL_msf : IsMinSpanningForest (esOut.map IndexedEdge.toWeighted)
      (L_out.map IndexedEdge.toWeighted)) :
    ∃ L_orig : List (IndexedEdge n),
      (selEs ++ L_orig).Subperm es ∧
      L_orig.map IndexedEdge.id = L_out.map IndexedEdge.id ∧
      IsMinSpanningForest (es.map IndexedEdge.toWeighted)
        ((selEs ++ L_orig).map IndexedEdge.toWeighted) := by
  let remapper (e : IndexedEdge n) : IndexedEdge nComp :=
    ⟨compFn e.u, compFn e.v, e.weight, e.id⟩
  let clift (e : IndexedEdge nOut) : IndexedEdge nComp := ⟨lift e.u, lift e.v, e.weight, e.id⟩
  have hL_dedup_sub : (L_out.map clift).Subperm esDedup :=
    hes_compact ▸ subperm_map clift hL_sub
  obtain ⟨L_orig, hL_orig_sub, hL_orig_map⟩ :=
    exists_map (hL_dedup_sub.trans hdedup_sub |>.trans (by rw [← hes_con]))
  have hdisj : List.Disjoint selEs L_orig := List.disjoint_left.mpr fun e he_sel he_L => by
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp (hL_dedup_sub.subset
      (hL_orig_map ▸ List.mem_map.mpr ⟨e, he_L, rfl⟩))
    have hno := isSimple_indexed_ne hdedup_simp hi
    rw [hi_eq] at hno
    exact hno ((hcomp_rel e.u e.v).mpr ((rel_edgePartition_iff_eqvGen _ _ _).mpr
      (.rel _ _ ⟨e.toWeighted, List.mem_map.mpr ⟨e, he_sel, rfl⟩, rfl, rfl⟩)))
  have hL_con_msf : IsMinSpanningForest (contractEdgeList compFn (es.map IndexedEdge.toWeighted))
      (contractEdgeList compFn (L_orig.map IndexedEdge.toWeighted)) := by
    rw [contractEdgeList_map_toWeighted, hes_con, contractEdgeList_map_toWeighted,
      show L_orig.map _ = L_out.map clift from hL_orig_map]
    refine isMinSpanningForest_of_dedupSimpleEdges _ _ (hdedup_eq ▸ ?_)
    simpa only [clift, contractEdgeList_map_toWeighted] using
      compactVertices_isMinSpanningForest hlift_inj hes_compact hL_msf
  obtain ⟨F_ext, hmsf_ext⟩ := hsel_ext
  refine ⟨L_orig, append_of_disjoint hsel_sub hL_orig_sub hdisj, by
    simpa only [remapper, clift, List.map_map, Function.comp_def] using
      congrArg (List.map IndexedEdge.id) hL_orig_map, ?_⟩
  simpa only [List.map_append] using isMinSpanningForest_append_of_contract
    (es.map IndexedEdge.toWeighted) (selEs.map IndexedEdge.toWeighted)
    (L_orig.map IndexedEdge.toWeighted) compFn (subperm_map IndexedEdge.toWeighted hsel_sub)
    (isAcyclic_sublist (List.sublist_append_left _ _) hmsf_ext.1.2.1) hcomp_rel hcomp_surj
    ⟨F_ext, hmsf_ext⟩ (subperm_map IndexedEdge.toWeighted hL_orig_sub) hL_con_msf

/-- Phase 1 of Borůvka contraction: computes minimum incident edges, materializes `sel`, and runs
BFS connected components in `O(m + n)` time. -/
def boruvkaPartitionProg (g : GraphSlice) : Memory.Prog BoruvkaPartitionResult := do
  let minIdxBase ← boruvkaMinProg g
  let sel ← boruvkaSelectProg ⟨g.numVertices, g.numEdges, g.edgeBase, minIdxBase⟩
  let cc ← connectedComponentsProg ⟨g.numVertices, sel.selCount, sel.selBase⟩
  pure ⟨sel.selBase, sel.selCount, cc.compBase, cc.numComps⟩

/-- Framed specification for `boruvkaPartitionProg`: selects lightest incident edges and computes
component labels induced by those edges, leaving all cells below `s.frontier` untouched, in at
most `10 * es.length + 50 * n + 11` memory operations. -/
theorem boruvkaPartitionProg_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (es.length + 13 * n + 1))) :
    Memory.FramedTriple w s (boruvkaPartitionProg ⟨n, es.length, edgeBase⟩)
      (10 * es.length + 50 * n + 11) ∅ fun res s' =>
        s'.frontier ≤ s.frontier + (es.length + 13 * n + 1) ∧
        s.frontier ≤ res.selBase ∧
        res.selBase + 4 * res.selCount ≤ s'.frontier ∧
        s.frontier ≤ res.compBase ∧
        res.compBase + n ≤ s'.frontier ∧
        res.selCount ≤ n ∧ res.selCount ≤ es.length ∧ res.numComps ≤ n ∧
        Memory.WellFormed w s' ∧
        ∃ (selIdxs : List (Fin es.length)) (compFn : Fin n → Fin res.numComps),
          selIdxs.length = res.selCount ∧
          selIdxs.Nodup ∧
          (selIdxs.map fun i => es[i.val]).Subperm es ∧
          (∃ F_ext : List (WeightedEdge n ℕ),
            IsMinSpanningForest (es.map IndexedEdge.toWeighted)
              ((selIdxs.map fun i => es[i.val]).map IndexedEdge.toWeighted ++ F_ext)) ∧
          HoldsIndexedEdges res.selBase (selIdxs.map fun i => es[i.val]) s'.mem ∧
          (∀ x : Fin n, (∃ e ∈ es, e.u ≠ e.v ∧ (e.u = x ∨ e.v = x)) →
            ∃ idx ∈ selIdxs, (es[idx.val]).u ≠ (es[idx.val]).v ∧
              ((es[idx.val]).u = x ∨ (es[idx.val]).v = x)) ∧
          (∀ u : Fin n, s'.mem (res.compBase + u.val) = (compFn u).val) ∧
          Function.Surjective compFn ∧
          (∀ x y : Fin n, compFn x = compFn y ↔
            (edgePartition ((selIdxs.map fun i => es[i.val]).map IndexedEdge.toWeighted)).rel x y =
              true) ∧
          (∀ idx ∈ selIdxs, ∃ x : Fin n, IsVertexMinEdge es x idx) ∧
          ∀ x : Fin n, (∃ e ∈ es, e.u ≠ e.v ∧ (e.u = x ∨ e.v = x)) →
            ∃ idx ∈ selIdxs, IsVertexMinEdge es x idx := by
  obtain ⟨minIdxBase, s₁, -, -, hmin_eq, -, ⟨hmin_res, hfr₁, hwf₁, hopt⟩, hin₁⟩ :=
    (holdsIndexedEdges_frame_mem (boruvkaMinProg_spec h16 hwf hin hin_lt (by fits))
      hin (Set.empty_disjoint _) hin_lt).exists_eq
  obtain ⟨sel, s₂, -, -, hsel_eq, -, hsel_b, hsel_cn, hsel_cm, hfr₂, hwf₂, selIdxs, hsl_len, hnd,
    hsel_holds, hsrc, hcov⟩ := (boruvkaSelectProg_spec (minIdxBase := minIdxBase) h16 hwf₁ hin₁
    (by omega) (by rw [hmin_res, hfr₁]) (by rw [hfr₁]; fits)).exists_eq
  let selEs := selIdxs.map fun i => es[i.val]
  have hsel_len_eq : selEs.length = sel.selCount := by simp only [selEs, List.length_map, hsl_len]
  have hcc := holdsIndexedEdges_frame_mem (@connectedComponentsProg_spec w n sel.selBase selEs s₂
    h16 hwf₂ hsel_holds (by omega)
    (by rw [hsel_len_eq, hfr₂, hfr₁]; fits)) hsel_holds (Set.empty_disjoint _)
    (by
      rw [List.length_map]
      omega)
  rw [hsel_len_eq] at hcc
  obtain ⟨cc, s₃, -, -, hcc_eq, -, ⟨hcc_b, hcc_le, hfr₃, hwf₃, hcc_lt, hcc_surj, hcc_rel, _⟩,
    hsel_holds3⟩ := hcc.exists_eq
  have hsel_sub : selEs.Subperm es := by
    simpa only [List.map_getElem_finRange] using subperm_map
      (fun i : Fin es.length => es[i.val])
      (List.subperm_of_subset hnd fun i _ => List.mem_finRange i)
  have hmin_at (x : Fin n) (idx : Fin es.length)
      (hmx : s₁.mem (minIdxBase + x.val) = idx.val) : IsVertexMinEdge es x idx := by
    rcases hopt x with ⟨heq, _⟩ | ⟨idx', heq, hne, hinc, hbest⟩
    · exact absurd hmx.symm (by rw [heq]; exact Nat.ne_of_lt idx.isLt)
    · exact (Fin.ext (hmx.symm.trans heq)) ▸ ⟨hne, hinc, hbest⟩
  have hsel_sound : ∀ idx ∈ selIdxs, ∃ x : Fin n, IsVertexMinEdge es x idx :=
    fun idx hidx => let ⟨x, hx⟩ := hsrc idx hidx; ⟨x, hmin_at x idx hx⟩
  have hsel_msf := boruvka_selected_extends_msf hnd hsel_sound
  have hcov_min : ∀ x : Fin n, (∃ e ∈ es, e.u ≠ e.v ∧ (e.u = x ∨ e.v = x)) →
      ∃ idx ∈ selIdxs, IsVertexMinEdge es x idx := by
    rintro x ⟨e, he_es, hne_e, hinc_e⟩
    obtain ⟨i_e, hi_e, rfl⟩ := List.mem_iff_getElem.mp he_es
    rcases hopt x with ⟨_, hnone⟩ | ⟨idx, heq, hne_idx, hinc_idx, hbest⟩
    · exact absurd hinc_e (not_or.mpr (hnone ⟨i_e, hi_e⟩ hne_e))
    · have hlt : s₁.mem (minIdxBase + x.val) < es.length := heq ▸ idx.isLt
      exact ⟨idx, (show (⟨s₁.mem (minIdxBase + x.val), hlt⟩ : Fin es.length) = idx from
        Fin.ext heq) ▸ hcov x hlt, hne_idx, hinc_idx, hbest⟩
  unfold boruvkaPartitionProg
  refine (Memory.FramedTriple.call_eq hmin_eq Set.Subset.rfl
    (Memory.FramedTriple.call_eq hsel_eq Set.Subset.rfl
      (Memory.FramedTriple.call_eq (c₂ := 0)
        (k := fun cc => pure (BoruvkaPartitionResult.mk sel.selBase sel.selCount cc.compBase
          cc.numComps))
        hcc_eq Set.Subset.rfl (Memory.FramedTriple.pure ?_)))).mono ?_ fun _ _ h => h
  · exact ⟨by omega,
      show s.frontier ≤ sel.selBase by omega,
      show sel.selBase + 4 * sel.selCount ≤ s₃.frontier by omega,
      show s.frontier ≤ cc.compBase by omega,
      show cc.compBase + n ≤ s₃.frontier by omega,
      hsel_cn, hsel_cm, hcc_le, hwf₃, selIdxs, fun u => ⟨s₃.mem (cc.compBase + u.val), hcc_lt u⟩,
      hsl_len, hnd, hsel_sub, hsel_msf, hsel_holds3,
      fun x hx => let ⟨idx, hmem, hm⟩ := hcov_min x hx; ⟨idx, hmem, hm.1, hm.2.1⟩,
      fun _ => rfl,
      fun c => let ⟨u, hu⟩ := hcc_surj c; ⟨u, Fin.ext hu⟩,
      fun x y => Fin.ext_iff.trans (hcc_rel x y),
      hsel_sound, hcov_min⟩
  · omega

private theorem boruvkaPartition_word_posts {w : ℕ} {d : GraphSlice} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h16 : Fits w 16)
    (hin_lt : d.edgeBase + 4 * d.numEdges ≤ s.frontier)
    (hfit : Fits w (s.frontier + (d.numEdges + 13 * d.numVertices + 1)))
    (hedges : ∀ j < d.numEdges, s.mem (d.edgeBase + 4 * j) < d.numVertices ∧
      s.mem (d.edgeBase + 4 * j + 1) < d.numVertices) :
    let mb := (Memory.spec 0).clientResult s (boruvkaMinProg d)
    let s₁ := (Memory.spec 0).clientState s (boruvkaMinProg d)
    let sel := (Memory.spec 0).clientResult s₁
      (boruvkaSelectProg ⟨d.numVertices, d.numEdges, d.edgeBase, mb⟩)
    let s₂ := (Memory.spec 0).clientState s₁
      (boruvkaSelectProg ⟨d.numVertices, d.numEdges, d.edgeBase, mb⟩)
    (d.edgeBase + 4 * d.numEdges ≤ s₁.frontier ∧ mb + d.numVertices ≤ s₁.frontier ∧
      Fits w (s₁.frontier + (d.numEdges + 4 * d.numVertices + 1))) ∧
    (sel.selBase + 4 * sel.selCount ≤ s₂.frontier ∧
      Fits w (s₂.frontier + (4 * d.numVertices + 4 * sel.selCount + 1)) ∧
      ∀ j < sel.selCount, s₂.mem (sel.selBase + 4 * j) < d.numVertices ∧
        s₂.mem (sel.selBase + 4 * j + 1) < d.numVertices) := by
  rcases d with ⟨n, m, eb⟩; dsimp only at *
  obtain ⟨es, hlen, hin⟩ := exists_indexedEdges_of_mem_lt hedges
  have hmin_ft := holdsIndexedEdges_frame_mem (boruvkaMinProg_spec h16 hwf hin
    (by rw [hlen]; exact hin_lt) (by fits)) hin (Set.empty_disjoint _)
    (by rw [hlen]; exact hin_lt)
  rw [show (⟨n, es.length, eb⟩ : GraphSlice) = ⟨n, m, eb⟩ from by rw [hlen]] at hmin_ft
  obtain ⟨_, _, _, ⟨hres₁, hfr₁, hwf₁, _⟩, hin₁⟩ := framedTriple_iff_realization.mp hmin_ft
  have hsel_ft := boruvkaSelectProg_spec
    (minIdxBase := (Memory.spec 0).clientResult s (boruvkaMinProg ⟨n, m, eb⟩)) h16 hwf₁ hin₁
    (by rw [hfr₁, hlen]; omega) (by rw [hres₁, hfr₁])
    (by rw [hfr₁, hlen]; fits)
  rw [show (⟨n, es.length, eb, _⟩ : BoruvkaSelectArgs) = ⟨n, m, eb, _⟩ from by rw [hlen]]
    at hsel_ft
  obtain ⟨_, _, _, hsb, hcn, _, hfr₂, _, selIdxs, hsl_len, _, hsel_holds, _⟩ :=
    framedTriple_iff_realization.mp hsel_ft
  refine ⟨⟨by rw [hfr₁]; omega, by rw [hres₁, hfr₁], by rw [hfr₁]; fits⟩,
    ⟨by rw [hfr₂, hsb]; omega, by rw [hfr₂, hfr₁, hlen]; fits, fun j hj =>
      hsel_holds.endpoints_lt j (by rw [List.length_map, hsl_len]; exact hj)⟩⟩

/-- Uniform `Realizes .exact` certificate for `boruvkaPartitionProg` with `work = 0`. -/
theorem realizes_boruvkaPartitionProg : Realizes .exact
    boruvkaPartitionProg WordEncoding.encode WordEncoding.encode
    (fun w g s => Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
      Fits w (s.frontier + (g.numEdges + 13 * g.numVertices + 1)) ∧
      ∀ j < g.numEdges, s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
        s.mem (g.edgeBase + 4 * j + 1) < g.numVertices)
    (fun _ _ => 0) := by
  unfold boruvkaPartitionProg
  realize [realizes_boruvkaMinProg, realizes_boruvkaSelectProg, realizes_connectedComponentsProg]
  · exact h.1
  · exact h.2.1
  · fits [h.2.2.1]
  · exact h.2.2.2
  · exact (boruvkaPartition_word_posts hmem h.1 h.2.1 h.2.2.1 h.2.2.2).1.1
  · exact (boruvkaPartition_word_posts hmem h.1 h.2.1 h.2.2.1 h.2.2.2).1.2.1
  · exact (boruvkaPartition_word_posts hmem h.1 h.2.1 h.2.2.1 h.2.2.2).1.2.2
  · exact (boruvkaPartition_word_posts hmem h.1 h.2.1 h.2.2.1 h.2.2.2).2.1
  · exact (boruvkaPartition_word_posts hmem h.1 h.2.1 h.2.2.1 h.2.2.2).2.2.1
  · exact (boruvkaPartition_word_posts hmem h.1 h.2.1 h.2.2.1 h.2.2.2).2.2.2

/-- Phase 2 of Borůvka contraction: remaps edge endpoints along component labels, removes
self-loops and duplicate parallel edges, and compacts isolated vertices in `O(m + nComp)` time. -/
def boruvkaShrinkProg (a : BoruvkaShrinkArgs) : Memory.Prog GraphSlice := do
  let conBase ← contractEdgesProg ⟨a.numEdges, a.edgeBase, a.compBase⟩
  let dedup ← dedupSimpleEdgesProg ⟨a.numComps, a.numEdges, conBase⟩
  let comp ← compactVerticesProg ⟨a.numComps, dedup.numEdges, dedup.edgeBase⟩
  pure ⟨comp.numVertices, dedup.numEdges, comp.edgeBase⟩

/-- Framed specification for `boruvkaShrinkProg`: contracts, deduplicates, and vertex-compacts
in at most `66 * es.length + 11 * nComp + 23` memory operations using at most
`21 * es.length + 3 * nComp + 3` words while leaving cells below `s.frontier` untouched. -/
theorem boruvkaShrinkProg_spec {w n nComp edgeBase compBase : ℕ}
    {es : List (IndexedEdge n)} {compFn : Fin n → Fin nComp} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hcomp : ∀ u : Fin n, s.mem (compBase + u.val) = (compFn u).val)
    (hcomp_disj : compBase + n ≤ s.frontier)
    (hfit : Fits w (s.frontier + (21 * es.length + 3 * nComp + 3))) :
    Memory.FramedTriple w s (boruvkaShrinkProg ⟨n, nComp, es.length, edgeBase, compBase⟩)
      (66 * es.length + 11 * nComp + 23) ∅ fun res s' =>
        s'.frontier ≤ s.frontier + (21 * es.length + 3 * nComp + 3) ∧
        s.frontier ≤ res.edgeBase ∧
        res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
        res.numVertices ≤ nComp ∧ res.numEdges ≤ es.length ∧
        Memory.WellFormed w s' ∧
        ∃ (esCon esDedup : List (IndexedEdge nComp))
            (lift : Fin res.numVertices → Fin nComp)
            (esOut : List (IndexedEdge res.numVertices)),
          es.map (fun e => ⟨compFn e.u, compFn e.v, e.weight, e.id⟩) = esCon ∧
          esDedup.Subperm esCon ∧
          esDedup.map IndexedEdge.toWeighted =
            dedupSimpleEdges (esCon.map IndexedEdge.toWeighted) ∧
          IsSimple (edgeEnds (esDedup.map IndexedEdge.toWeighted)) ∧
          Function.Injective lift ∧
          esOut.length = res.numEdges ∧
          HoldsIndexedEdges res.edgeBase esOut s'.mem ∧
          (∀ y : Fin res.numVertices, ∃ e ∈ esOut, e.u = y ∨ e.v = y) ∧
          esOut.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = esDedup := by
  obtain ⟨conBase, s₁, -, -, hcon_eq, -, hres_con, hfr₁, hwf₁, esCon, hlen_con, hcon_holds,
    hel_con⟩ := (@contractEdgesProg_spec w n nComp edgeBase compBase es (fun x => (compFn x).val)
    s h16 hwf hin hin_lt hcomp hcomp_disj (fun e _ => ⟨(compFn e.u).isLt, (compFn e.v).isLt⟩)
    (by fits)).exists_eq
  have hded := dedupSimpleEdgesProg_spec h16 hwf₁ hcon_holds
    (by rw [hlen_con, hres_con, hfr₁]) (by rw [hlen_con, hfr₁]; fits)
  rw [show (⟨nComp, esCon.length, conBase⟩ : GraphSlice) = ⟨nComp, es.length, conBase⟩ from by
    rw [hlen_con]] at hded
  obtain ⟨dedup, s₂, -, -, hded_eq_ft, hmod₂, _, hded_bound, hfr₂_le, hwf₂, esDedup, hlen_ded,
    hded_sub, hded_holds, hded_eq, hded_simp, _⟩ := hded.exists_eq
  have hfr₁_le : s₁.frontier ≤ s₂.frontier := hmod₂.1
  have hfr_s2 : s.frontier ≤ s₂.frontier := by rw [hfr₁] at hfr₁_le; omega
  rw [hfr₁, hlen_con] at hfr₂_le
  have hded_le : dedup.numEdges ≤ es.length := hlen_ded ▸ hded_sub.length_le.trans hlen_con.le
  have hcmp := compactVerticesProg_spec h16 hwf₂ hded_holds
    (by rw [hlen_ded]; exact hded_bound) (by rw [hlen_ded]; fits)
  rw [show (⟨nComp, esDedup.length, dedup.edgeBase⟩ : GraphSlice) =
    ⟨nComp, dedup.numEdges, dedup.edgeBase⟩ from by rw [hlen_ded]] at hcmp
  obtain ⟨comp, s₃, -, -, hcmp_eq, -, _, hcmp_eb, hcmp_nv, hfr₃, hwf₃, lift, esOut, hlift_inj,
    hlen_out, hout_holds, _, hout_cover, hes_compact⟩ := hcmp.exists_eq
  unfold boruvkaShrinkProg
  refine (Memory.FramedTriple.call_eq hcon_eq Set.Subset.rfl
    (Memory.FramedTriple.call_eq hded_eq_ft Set.Subset.rfl
      (Memory.FramedTriple.call_eq (c₂ := 0)
        (k := fun comp => pure (GraphSlice.mk comp.numVertices dedup.numEdges comp.edgeBase))
        hcmp_eq Set.Subset.rfl (Memory.FramedTriple.pure ?_)))).mono ?_ fun _ _ h => h
  · exact ⟨by rw [hfr₃, hlen_ded]; omega,
      by dsimp only; rw [hcmp_eb]; omega,
      by dsimp only; rw [hfr₃, hcmp_eb, hlen_ded], hcmp_nv, hded_le, hwf₃, esCon, esDedup, lift,
      esOut, List.ext_getElem (by simp only [List.length_map, hlen_con]) fun i hi₁ hi₂ => by
        obtain ⟨hu, hv, hw, hid⟩ := hel_con i (by simpa only [List.length_map] using hi₁) hi₂
        simp only [List.getElem_map]
        exact IndexedEdge.ext (Fin.ext hu.symm) (Fin.ext hv.symm) hw.symm hid.symm,
      hded_sub, hded_eq, hded_simp, hlift_inj, hlen_out.trans hlen_ded, hout_holds,
      hout_cover, hes_compact⟩
  · rw [hlen_con, hlen_ded]
    omega

private theorem boruvkaShrink_word_posts {w : ℕ} {d : BoruvkaShrinkArgs} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin_lt : d.edgeBase + 4 * d.numEdges ≤ s.frontier)
    (hcomp_disj : d.compBase + d.numVertices ≤ s.frontier)
    (hfit : Fits w (s.frontier + (21 * d.numEdges + 3 * d.numComps + 3)))
    (hedges : ∀ j < d.numEdges, s.mem (d.edgeBase + 4 * j) < d.numVertices ∧
      s.mem (d.edgeBase + 4 * j + 1) < d.numVertices)
    (hcomp : ∀ u < d.numVertices, s.mem (d.compBase + u) < d.numComps) :
    let p₀ : ContractEdgesArgs := ⟨d.numEdges, d.edgeBase, d.compBase⟩
    let cb := (Memory.spec 0).clientResult s (contractEdgesProg p₀)
    let s₁ := (Memory.spec 0).clientState s (contractEdgesProg p₀)
    let g₁ : GraphSlice := ⟨d.numComps, d.numEdges, cb⟩
    let dedup := (Memory.spec 0).clientResult s₁ (dedupSimpleEdgesProg g₁)
    let s₂ := (Memory.spec 0).clientState s₁ (dedupSimpleEdgesProg g₁)
    (cb + 4 * d.numEdges ≤ s₁.frontier ∧ Fits w (s₁.frontier + (13 * d.numEdges + 2 * d.numComps)) ∧
      ∀ j < d.numEdges, s₁.mem (cb + 4 * j) < d.numComps ∧
        s₁.mem (cb + 4 * j + 1) < d.numComps) ∧
    (dedup.edgeBase + 4 * dedup.numEdges ≤ s₂.frontier ∧
      Fits w (s₂.frontier + (d.numComps + 4 * dedup.numEdges + 1)) ∧
      ∀ j < dedup.numEdges, s₂.mem (dedup.edgeBase + 4 * j) < d.numComps ∧
        s₂.mem (dedup.edgeBase + 4 * j + 1) < d.numComps) := by
  rcases d with ⟨n, nComp, m, eb, cb⟩; dsimp only at *
  obtain ⟨es, hlen, hin⟩ := exists_indexedEdges_of_mem_lt hedges
  let compFn : Fin n → Fin nComp := fun u => ⟨s.mem (cb + u.val), hcomp u.val u.isLt⟩
  have hcon_ft := @contractEdgesProg_spec w n nComp eb cb es (fun x => (compFn x).val) s h16 hwf
    hin (by rw [hlen]; exact hin_lt) (fun _ => rfl) hcomp_disj
    (fun e _ => ⟨(compFn e.u).isLt, (compFn e.v).isLt⟩) (by rw [hlen]; fits)
  rw [show (⟨es.length, eb, cb⟩ : ContractEdgesArgs) = ⟨m, eb, cb⟩ from by rw [hlen]]
    at hcon_ft
  obtain ⟨_, _, _, hout, hfr₁, hwf₁, esCon, hlen_con, hcon_holds, _⟩ :=
    framedTriple_iff_realization.mp hcon_ft
  have hded_ft := dedupSimpleEdgesProg_spec h16 hwf₁ hcon_holds
    (by rw [hlen_con, hout, hfr₁]) (by rw [hlen_con, hfr₁]; fits)
  rw [show (⟨nComp, esCon.length, _⟩ : GraphSlice) = ⟨nComp, m, _⟩ from by rw [hlen_con, hlen]]
    at hded_ft
  obtain ⟨_, _, _, _, hded_bound, hfr₂_le, _, esDedup, hlen_ded, hded_sub, hded_holds, _⟩ :=
    framedTriple_iff_realization.mp hded_ft
  have hded_le : esDedup.length ≤ m := hded_sub.length_le.trans (hlen_con.trans hlen).le
  refine ⟨⟨by rw [hout, hfr₁]; omega, by rw [hfr₁]; fits, fun j hj =>
      hcon_holds.endpoints_lt j ((hlen_con.trans hlen) ▸ hj)⟩,
    ⟨hded_bound, by rw [hlen_con, hlen, hfr₁] at hfr₂_le; rw [← hlen_ded]; fits,
      fun j hj => hded_holds.endpoints_lt j (hlen_ded.symm ▸ hj)⟩⟩

/-- Uniform `Realizes .exact` certificate for `boruvkaShrinkProg` with `work = 0`. -/
theorem realizes_boruvkaShrinkProg : Realizes .exact
    boruvkaShrinkProg WordEncoding.encode WordEncoding.encode
    (fun w a s => Fits w 16 ∧ a.edgeBase + 4 * a.numEdges ≤ s.frontier ∧
      a.compBase + a.numVertices ≤ s.frontier ∧
      Fits w (s.frontier + (21 * a.numEdges + 3 * a.numComps + 3)) ∧
      (∀ j < a.numEdges, s.mem (a.edgeBase + 4 * j) < a.numVertices ∧
        s.mem (a.edgeBase + 4 * j + 1) < a.numVertices) ∧
      ∀ u < a.numVertices, s.mem (a.compBase + u) < a.numComps)
    (fun _ _ => 0) := by
  unfold boruvkaShrinkProg
  realize [realizes_contractEdgesProg, realizes_dedupSimpleEdgesProg, realizes_compactVerticesProg]
  · exact h.1
  · fits [h.2.2.2.1]
  · intro j hj
    have h1 := h.2.1
    have h2 := h.2.2.1
    have h3 := h.2.2.2.2.1 j hj
    exact ⟨by omega, by omega, by omega⟩
  · exact (boruvkaShrink_word_posts h.1 hmem h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).1.1
  · exact (boruvkaShrink_word_posts h.1 hmem h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).1.2.1
  · exact (boruvkaShrink_word_posts h.1 hmem h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).1.2.2
  · exact (boruvkaShrink_word_posts h.1 hmem h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.1
  · exact (boruvkaShrink_word_posts h.1 hmem h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.2.1
  · exact (boruvkaShrink_word_posts h.1 hmem h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).2.2.2

/-- Executes one complete Borůvka contraction round on `g`: runs `boruvkaPartitionProg` and
`boruvkaShrinkProg` in `O(m + n)` time. -/
def boruvkaStepProg (g : GraphSlice) : Memory.Prog BoruvkaStepResult := do
  let p ← boruvkaPartitionProg g
  let out ← boruvkaShrinkProg ⟨g.numVertices, p.numComps, g.numEdges, g.edgeBase, p.compBase⟩
  pure ⟨p.selBase, p.selCount, out.numVertices, out.numEdges, out.edgeBase⟩

private theorem boruvkaStep_two_mul_le {n nComp nOut : ℕ}
    {es : List (IndexedEdge n)} {selIdxs : List (Fin es.length)}
    {compFn : Fin n → Fin nComp}
    {esCon esDedup : List (IndexedEdge nComp)}
    {lift : Fin nOut → Fin nComp}
    {esOut : List (IndexedEdge nOut)}
    (hes_con : es.map (fun e => ⟨compFn e.u, compFn e.v, e.weight, e.id⟩) = esCon)
    (hded_sub : esDedup.Subperm esCon)
    (hlift_inj : Function.Injective lift)
    (hout_cover : ∀ y : Fin nOut, ∃ e ∈ esOut, e.u = y ∨ e.v = y)
    (hes_compact : esOut.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) = esDedup)
    (hes_out_simp : IsSimple (edgeEnds (esOut.map IndexedEdge.toWeighted)))
    (hcov_nonloop : ∀ x : Fin n, (∃ e ∈ es, e.u ≠ e.v ∧ (e.u = x ∨ e.v = x)) →
      ∃ idx ∈ selIdxs, (es[idx.val]).u ≠ (es[idx.val]).v ∧
        ((es[idx.val]).u = x ∨ (es[idx.val]).v = x))
    (hcomp_rel : ∀ x y : Fin n, compFn x = compFn y ↔
      (edgePartition ((selIdxs.map fun i => es[i.val]).map IndexedEdge.toWeighted)).rel x y =
        true) :
    2 * nOut ≤ n := by
  let F : Fin nOut → Finset (Fin n) := fun y => Finset.univ.filter fun x => compFn x = lift y
  have hdisj_F : Set.PairwiseDisjoint (Finset.univ : Finset (Fin nOut)) F := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ => by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hlift_inj (hx₁.symm.trans hx₂))
  have hcard_ge2 : ∀ y : Fin nOut, 2 ≤ (F y).card := fun y => by
    obtain ⟨eOut, heOut, heOut_inc⟩ := hout_cover y
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp heOut
    have hno := isSimple_indexed_ne hes_out_simp hj
    obtain ⟨e, he_es, he_rem⟩ := List.mem_map.mp (hes_con ▸ hded_sub.subset
      (hes_compact ▸ List.mem_map.mpr ⟨esOut[j]'hj, List.getElem_mem hj, rfl⟩))
    obtain ⟨x₀, hx₀, hinc0⟩ : ∃ x₀ : Fin n, compFn x₀ = lift y ∧ (e.u = x₀ ∨ e.v = x₀) :=
      heOut_inc.elim (fun h => ⟨e.u, (congrArg IndexedEdge.u he_rem).trans (congrArg lift h),
        .inl rfl⟩) fun h => ⟨e.v, (congrArg IndexedEdge.v he_rem).trans (congrArg lift h), .inr rfl⟩
    obtain ⟨idx, hmem_sel, hne_idx, hinc_idx⟩ := hcov_nonloop x₀ ⟨e, he_es, fun huv => hno
      (hlift_inj ((congrArg IndexedEdge.u he_rem).symm.trans ((congrArg compFn huv).trans
        (congrArg IndexedEdge.v he_rem)))), hinc0⟩
    have hcomp_idx := compFn_eq_of_mem_sel hcomp_rel hmem_sel
    let x₁ : Fin n := if (es[idx.val]).u = x₀ then (es[idx.val]).v else (es[idx.val]).u
    have hx₁_ne : x₁ ≠ x₀ := by
      dsimp only [x₁]; split_ifs with h <;> [exact fun h1 => hne_idx (h.trans h1.symm); exact h]
    have hx₁_comp : compFn x₁ = lift y := by
      dsimp only [x₁]; split_ifs with h <;> [rw [← hcomp_idx, h, hx₀];
        exact hcomp_idx.trans ((hinc_idx.resolve_left h) ▸ hx₀)]
    exact (Finset.card_pair hx₁_ne.symm) ▸ Finset.card_le_card fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton, F, Finset.mem_filter, Finset.mem_univ,
        true_and] at hz ⊢
      rcases hz with rfl | rfl <;> assumption
  calc 2 * nOut = ∑ _ ∈ (Finset.univ : Finset (Fin nOut)), 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ y ∈ (Finset.univ : Finset (Fin nOut)), (F y).card :=
      Finset.sum_le_sum fun y _ => hcard_ge2 y
    _ = ((Finset.univ : Finset (Fin nOut)).biUnion F).card := (Finset.card_biUnion hdisj_F).symm
    _ ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (Finset.card_fin n).le

private theorem boruvkaStep_word_post {w : ℕ} {d : GraphSlice} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin_lt : d.edgeBase + 4 * d.numEdges ≤ s.frontier)
    (hfit : Fits w (s.frontier + (22 * d.numEdges + 16 * d.numVertices + 4)))
    (hedges : ∀ j < d.numEdges, s.mem (d.edgeBase + 4 * j) < d.numVertices ∧
      s.mem (d.edgeBase + 4 * j + 1) < d.numVertices) :
    let p := (Memory.spec 0).clientResult s (boruvkaPartitionProg d)
    let s₁ := (Memory.spec 0).clientState s (boruvkaPartitionProg d)
    d.edgeBase + 4 * d.numEdges ≤ s₁.frontier ∧ p.compBase + d.numVertices ≤ s₁.frontier ∧
    Fits w (s₁.frontier + (21 * d.numEdges + 3 * p.numComps + 3)) ∧
    (∀ j < d.numEdges, s₁.mem (d.edgeBase + 4 * j) < d.numVertices ∧
      s₁.mem (d.edgeBase + 4 * j + 1) < d.numVertices) ∧
    ∀ u < d.numVertices, s₁.mem (p.compBase + u) < p.numComps := by
  rcases d with ⟨n, m, eb⟩; dsimp only at *
  obtain ⟨es, hlen, hin⟩ := exists_indexedEdges_of_mem_lt hedges
  have hpart_ft := boruvkaPartitionProg_spec h16 hwf hin
    (by rw [hlen]; exact hin_lt) (by rw [hlen]; fits)
  rw [show (⟨n, es.length, eb⟩ : GraphSlice) = ⟨n, m, eb⟩ from by rw [hlen]] at hpart_ft
  obtain ⟨_, _, hmod₁, hfr₁, _, _, _, hcc_fr, _, _, hcc_le, _, _, compFn, _, _, _, _, _, _,
      hcomp_mem, _⟩ := framedTriple_iff_realization.mp hpart_ft
  rw [hlen] at hfr₁
  refine ⟨Nat.le_trans hin_lt hmod₁.1, hcc_fr, by fits, fun j hj => by
    rw [hmod₁.mem_eq_of_not_mem (by omega) (Set.notMem_empty _),
      hmod₁.mem_eq_of_not_mem (by omega) (Set.notMem_empty _)]
    exact hedges j hj, fun u hu => hcomp_mem ⟨u, hu⟩ ▸ (compFn ⟨u, hu⟩).isLt⟩

/-- Uniform `Realizes .exact` certificate for `boruvkaStepProg` with `work = 0`. -/
theorem realizes_boruvkaStepProg : Realizes .exact
    boruvkaStepProg WordEncoding.encode WordEncoding.encode
    (fun w g s => Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
      Fits w (s.frontier + (22 * g.numEdges + 16 * g.numVertices + 4)) ∧
      ∀ j < g.numEdges, s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
        s.mem (g.edgeBase + 4 * j + 1) < g.numVertices)
    (fun _ _ => 0) := by
  unfold boruvkaStepProg
  realize [realizes_boruvkaPartitionProg, realizes_boruvkaShrinkProg]
  · exact h.1
  · exact h.2.1
  · fits [h.2.2.1]
  · exact h.2.2.2
  · exact (boruvkaStep_word_post h.1 hmem h.2.1 h.2.2.1 h.2.2.2).1
  · exact (boruvkaStep_word_post h.1 hmem h.2.1 h.2.2.1 h.2.2.2).2.1
  · exact (boruvkaStep_word_post h.1 hmem h.2.1 h.2.2.1 h.2.2.2).2.2.1
  · exact (boruvkaStep_word_post h.1 hmem h.2.1 h.2.2.1 h.2.2.2).2.2.2.1
  · exact (boruvkaStep_word_post h.1 hmem h.2.1 h.2.2.1 h.2.2.2).2.2.2.2

/-- Framed specification for `boruvkaStepProg`: executes one Borůvka contraction round
([PettieRamachandran2002], Section 2.1, p. 18) in at most `76 * es.length + 61 * n + 34` memory
operations using at most `22 * es.length + 16 * n + 4` words while leaving cells below
`s.frontier` untouched, reducing the remaining vertex count to at most half of the total input
vertices after dropping isolated output vertices (`2 * res.outVertices ≤ n`), and preserving MSF
liftability. Unlike [PettieRamachandran2002] (which assumes distinct weights and groups two
rounds as `Boruvka2`), this step contracts a single round over indexed multigraphs with tied
weights broken deterministically by smallest list index. -/
theorem boruvkaStepProg_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (22 * es.length + 16 * n + 4))) :
    Memory.FramedTriple w s (boruvkaStepProg ⟨n, es.length, edgeBase⟩)
      (76 * es.length + 61 * n + 34) ∅ fun res s' =>
        s'.frontier ≤ s.frontier + (22 * es.length + 16 * n + 4) ∧
        s.frontier ≤ res.selBase ∧
        res.selBase + 4 * res.selCount ≤ s'.frontier ∧
        s.frontier ≤ res.outBase ∧
        res.outBase + 4 * res.outEdges ≤ s'.frontier ∧
        2 * res.outVertices ≤ n ∧ res.outEdges ≤ es.length ∧
        res.selCount ≤ n ∧ res.selCount ≤ es.length ∧ Memory.WellFormed w s' ∧
        ∃ (selIdxs outIdxs : List (Fin es.length)) (esOut : List (IndexedEdge res.outVertices)),
          selIdxs.length = res.selCount ∧ selIdxs.Nodup ∧
          outIdxs.length = res.outEdges ∧ outIdxs.Nodup ∧ esOut.length = res.outEdges ∧
          (∀ i ∈ selIdxs, i ∉ outIdxs) ∧
          HoldsIndexedEdges res.selBase (selIdxs.map fun i => es[i.val]) s'.mem ∧
          HoldsIndexedEdges res.outBase esOut s'.mem ∧
          IsSimple (edgeEnds (esOut.map IndexedEdge.toWeighted)) ∧
          esOut.map IndexedEdge.weight = outIdxs.map (fun i => es[i.val].weight) ∧
          esOut.map IndexedEdge.id = outIdxs.map (fun i => es[i.val].id) ∧
          (∀ L_out : List (IndexedEdge res.outVertices),
            L_out.Subperm esOut →
            IsMinSpanningForest (esOut.map IndexedEdge.toWeighted)
              (L_out.map IndexedEdge.toWeighted) →
            ∃ L_orig : List (IndexedEdge n),
              (selIdxs.map (fun i => es[i.val]) ++ L_orig).Subperm es ∧
              L_orig.map IndexedEdge.id = L_out.map IndexedEdge.id ∧
              IsMinSpanningForest (es.map IndexedEdge.toWeighted)
                ((selIdxs.map (fun i => es[i.val]) ++ L_orig).map IndexedEdge.toWeighted)) ∧
          (∀ idx ∈ selIdxs, ∃ x : Fin n, IsVertexMinEdge es x idx) ∧
          ∀ x : Fin n, (∃ e ∈ es, e.u ≠ e.v ∧ (e.u = x ∨ e.v = x)) →
            ∃ idx ∈ selIdxs, IsVertexMinEdge es x idx := by
  obtain ⟨p, s₁, -, -, hpart_eq, hmod₁, ⟨hfr₁, hsel_ge, hsel_fr1, _, hcc_fr1, hsel_cn, hsel_cm,
    hp_nc, hwf₁, selIdxs, compFn, hsl_len, hnd_sel, hsel_sub, hsel_msf, hsel_holds, hcov_nonloop,
    hcomp_mem, hcomp_surj, hcomp_rel, hsel_sound, hcov_min⟩, hin₁⟩ :=
    (holdsIndexedEdges_frame_mem (boruvkaPartitionProg_spec h16 hwf hin hin_lt (by fits))
      hin (Set.empty_disjoint _) hin_lt).exists_eq
  obtain ⟨out, s₂, -, -, hshr_eq, hmod₂, ⟨hfr₂, hout_ge, hout_fr2, _, hne_le, hwf₂, esCon,
    esDedup, lift, esOut, hes_con, hded_sub, hded_eq, hded_simp, hlift_inj, hlen_out, hout_holds,
    hout_cover, hes_compact⟩, hsel_holds2⟩ := (holdsIndexedEdges_frame_mem
    (boruvkaShrinkProg_spec h16 hwf₁ hin₁ (Nat.le_trans hin_lt hmod₁.1) hcomp_mem hcc_fr1
      (by fits)) hsel_holds (Set.empty_disjoint _)
    (by rw [List.length_map, hsl_len]; exact hsel_fr1)).exists_eq
  let remapper (e : IndexedEdge n) : IndexedEdge p.numComps :=
    ⟨compFn e.u, compFn e.v, e.weight, e.id⟩
  have hes_out_simp := compactVertices_isSimple hes_compact hded_simp
  have hfull : (List.finRange es.length).map (fun i : Fin es.length => remapper es[i.val]) =
      es.map remapper := List.ext_getElem (by simp only [List.length_map, List.length_finRange])
    fun _ _ _ => by simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  obtain ⟨outIdxs, hout_sub_range, hout_map_eq⟩ :=
    exists_map ((hfull ▸ hes_con ▸ hded_sub) :
      esDedup.Subperm ((List.finRange es.length).map fun i => remapper es[i.val]))
  have hmap_eq := hes_compact.trans hout_map_eq.symm
  have hout_len : outIdxs.length = out.numEdges := by
    have h1 := congrArg List.length hmap_eq; simp only [List.length_map] at h1; rw [← h1, hlen_out]
  have hdisj_idx : ∀ i ∈ selIdxs, i ∉ outIdxs := fun i hi_sel hi_out => by
    have hcomp_eq := compFn_eq_of_mem_sel hcomp_rel hi_sel
    obtain ⟨eOut, heOut, he_eq⟩ := List.mem_map.mp
      (hmap_eq ▸ List.mem_map.mpr ⟨i, hi_out, rfl⟩)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp heOut
    exact isSimple_indexed_ne hes_out_simp hj (hlift_inj ((congrArg IndexedEdge.u he_eq).trans
      (hcomp_eq.trans (congrArg IndexedEdge.v he_eq).symm)))
  unfold boruvkaStepProg
  refine (Memory.FramedTriple.call_eq hpart_eq Set.Subset.rfl
    (Memory.FramedTriple.call_eq (c₂ := 0)
      (k := fun out => pure (BoruvkaStepResult.mk p.selBase p.selCount out.numVertices
        out.numEdges out.edgeBase))
      hshr_eq Set.Subset.rfl (Memory.FramedTriple.pure ?_))).mono ?_ fun _ _ h => h
  · exact ⟨by omega, hsel_ge, Nat.le_trans hsel_fr1 hmod₂.1,
      Nat.le_trans hmod₁.1 hout_ge, hout_fr2,
      boruvkaStep_two_mul_le hes_con hded_sub hlift_inj hout_cover hes_compact hes_out_simp
        hcov_nonloop hcomp_rel,
      hne_le, hsel_cn, hsel_cm, hwf₂, selIdxs, outIdxs, esOut, hsl_len, hnd_sel, hout_len,
      nodup hout_sub_range (List.nodup_finRange _), hlen_out, hdisj_idx, hsel_holds2,
      hout_holds, hes_out_simp,
      by simpa only [List.map_map, Function.comp_def, remapper] using
        congrArg (List.map IndexedEdge.weight) hmap_eq,
      by simpa only [List.map_map, Function.comp_def, remapper] using
        congrArg (List.map IndexedEdge.id) hmap_eq,
      fun L_out hL_sub hL_msf => boruvkaStepProg_lift_msf hsel_sub hsel_msf hcomp_surj hcomp_rel
        hes_con hded_sub hded_eq hded_simp hlift_inj hes_compact hL_sub hL_msf,
      hsel_sound, hcov_min⟩
  · omega

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
