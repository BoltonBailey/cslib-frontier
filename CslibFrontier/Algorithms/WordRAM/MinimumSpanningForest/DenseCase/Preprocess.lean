/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.IndexedEdges
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Compaction
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.Dedup
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.Subperm
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg

/-!
# Dense-Case Input Preprocessing (`densePreprocessProg`)

Retags stride-4 input edges with local ordinals `0 .. m - 1`, deduplicates self-loops and parallel
edges (`dedupSimpleEdgesProg`), and compacts isolated vertices (`compactVerticesProg`) before the
Fredman–Tarjan bounded-heap contraction loop in `DenseCase/Driver`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.densePreprocessProg`: preprocessing
  subroutine mapping an arbitrary `GraphSlice` to a simple, isolated-vertex-free `GraphSlice`
  with local ordinal edge IDs.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.realizes_densePreprocessProg`: uniform
  `Realizes .exact` witness with zero auxiliary register work.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.densePreprocessProg_spec`: framed
  `O(m + n)` correctness and MSF-lifting specification.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.densePreprocessProg_cost_lower`:
  `7 * g.numEdges + 1` memory-cost lower bound used to amortize register work in `denseCaseProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.MinimumSpanningForest
open Cslib.Query.MinimumSpanningForest
open Cslib.ForMathlib.List (subperm_map)
open Cslib.ForMathlib.List.Subperm (exists_map)

/-! ## Local Edge Retagging (`retagLocalEdgesProg`) -/

private structure RetagEnv where
  srcBase : ℕ
  dstBase : ℕ

private word_enc_structure encRetagEnv : RetagEnv where
  srcBase : wordWords,
  dstBase : wordWords

private instance : WordEncoding RetagEnv := ⟨2, encRetagEnv⟩

private structure RetagArgs where
  edgeBase : ℕ
  count : ℕ

private word_enc_structure encRetagArgs : RetagArgs where
  edgeBase : wordWords,
  count : wordWords

private instance : WordEncoding RetagArgs := ⟨2, encRetagArgs⟩

private def retagEdgeBody (x : (RetagEnv × ℕ) × Unit) : Memory.Prog Unit := do
  let ((env, idx), _) := x
  let u ← Memory.read (env.srcBase + 4 * idx)
  let v ← Memory.read (env.srcBase + 4 * idx + 1)
  let wt ← Memory.read (env.srcBase + 4 * idx + 2)
  Memory.write (env.dstBase + 4 * idx) u
  Memory.write (env.dstBase + 4 * idx + 1) v
  Memory.write (env.dstBase + 4 * idx + 2) wt
  Memory.write (env.dstBase + 4 * idx + 3) idx

private def retagEdgeBodySafe (w : ℕ) (x : (RetagEnv × ℕ) × Unit) (s : Memory.State) : Prop :=
  let ((env, idx), _) := x
  Fits w 16 ∧ Fits w (env.srcBase + 4 * idx + 3) ∧ Fits w (env.dstBase + 4 * idx + 4) ∧
    env.srcBase + 4 * idx + 3 < s.frontier ∧ env.dstBase + 4 * idx + 4 ≤ s.frontier

private theorem realizes_retagEdgeBody : Realizes .exact
    retagEdgeBody WordEncoding.encode WordEncoding.encode
    retagEdgeBodySafe (fun _ _ => 0) := by
  have hraw : Realizes .exact retagEdgeBody WordEncoding.encode WordEncoding.encode
      (fun w d s => retagEdgeBodySafe w d s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (retagEdgeBody d)))
      (fun _ _ => 0) := by
    unfold retagEdgeBody
    realize
    all_goals
      obtain ⟨⟨h16, hsrc, hdst, _, _⟩, hv⟩ := h
      dsimp only [StateTransitionSpec.clientHistory] at hv
      simp_all only [StateTransitionSpec.runClient_lift_bind',
        StateTransitionSpec.validHistory_cons, StateTransitionSpec.stepFn, Memory.read,
        Memory.write, Memory.step_read, Memory.step_write, Memory.valid]
    all_goals fits
  exact hraw.consequence_valid fun _ _ _ _ _ hv h => ⟨h, hv⟩

private def retagLocalEdgesProg (a : RetagArgs) : Memory.Prog ℕ := do
  let out ← Memory.allocBlockDirty (4 * a.count)
  forRangeFoldProg retagEdgeBody ⟨a.edgeBase, out.base⟩ a.count ()
  pure out.base

private theorem memoryCost_retagEdgeBody (x : (RetagEnv × ℕ) × Unit) (t : Memory.State) :
    memoryCost (retagEdgeBody x) t = 7 := by
  dsimp only [retagEdgeBody]
  prog_cost

private theorem memoryCost_retagLocalEdgesProg (a : RetagArgs) (s : Memory.State) :
    memoryCost (retagLocalEdgesProg a) s = 7 * a.count + 1 := by
  dsimp only [retagLocalEdgesProg, Memory.allocBlockDirty]
  rw [bind_assoc]
  prog_cost [memoryCost_forRangeFoldProg_eq (fun _ _ => memoryCost_retagEdgeBody _),
    clientState_allocDirty]

private theorem retagLocalEdgesProg_word_spec {w edgeBase count : ℕ} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin_lt : edgeBase + 4 * count ≤ s.frontier)
    (hfit : Fits w (s.frontier + 4 * count)) :
    forRangeFoldSafe retagEdgeBody retagEdgeBodySafe w
      ⟨edgeBase, s.frontier⟩ count () ⟨s.mem, s.frontier + 4 * count⟩ ∧
    Memory.FramedTriple w s (retagLocalEdgesProg ⟨edgeBase, count⟩) (7 * count + 1) ∅
      fun outBase s' =>
        outBase = s.frontier ∧
        s'.frontier = s.frontier + 4 * count ∧
        Memory.WellFormed w s' ∧
        ∀ i < count,
          s'.mem (outBase + 4 * i) = s.mem (edgeBase + 4 * i) ∧
          s'.mem (outBase + 4 * i + 1) = s.mem (edgeBase + 4 * i + 1) ∧
          s'.mem (outBase + 4 * i + 2) = s.mem (edgeBase + 4 * i + 2) ∧
          s'.mem (outBase + 4 * i + 3) = i := by
  let S : Set ℕ := Set.Ico s.frontier (s.frontier + 4 * count)
  obtain ⟨hsafe, hit⟩ := forRangeFoldProg_framed (w := w)
    (s := ⟨s.mem, s.frontier + 4 * count⟩) (body := retagEdgeBody)
    (bodySafe := retagEdgeBodySafe) (env := ⟨edgeBase, s.frontier⟩) (c := 7) (n := count)
    (init := ()) (S := S)
    (fun k _ t => (t.frontier = s.frontier + 4 * count ∧
      ∀ i < k,
        t.mem (s.frontier + 4 * i) = s.mem (edgeBase + 4 * i) ∧
        t.mem (s.frontier + 4 * i + 1) = s.mem (edgeBase + 4 * i + 1) ∧
        t.mem (s.frontier + 4 * i + 2) = s.mem (edgeBase + 4 * i + 2) ∧
        t.mem (s.frontier + 4 * i + 3) = i) ∧ Memory.WellFormed w t)
    ⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨hfit, hwf.mem_fits⟩⟩
    (fun k hk _ t ⟨⟨htfr, hpref⟩, hwt⟩ ⟨_, hframe⟩ => by
      have hin_eq : ∀ q < 3, t.mem (edgeBase + 4 * k + q) = s.mem (edgeBase + 4 * k + q) :=
        fun q hq => hframe _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right _ _))
          (by region_omega)
      refine ⟨?_, Memory.FramedTriple.wellFormed hwt ?_⟩
      · dsimp only [retagEdgeBodySafe]
        exact ⟨h16, by fits, by fits, by omega, by omega⟩
      unfold retagEdgeBody
      framed_walk
      all_goals try exact hwt.mem_fits _
      refine ⟨htfr, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst i
        have h0 := hin_eq 0 (by decide)
        have h1 := hin_eq 1 (by decide)
        have h2 := hin_eq 2 (by decide)
        simp only [Nat.add_zero] at h0
        refine ⟨?_, ?_, ?_, ?_⟩ <;> update_simp <;> simp [h0, h1, h2]
      · have hp := hpref i (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> update_simp <;> simp [hp])
    fun _ _ h _ => h
  refine ⟨hsafe, ((Memory.FramedTriple.allocBlockDirty_bind hfit (hit.call (c₂ := 0) subset_rfl
    fun _ _ ⟨⟨hfr, hvals⟩, hw⟩ _ => Memory.FramedTriple.pure ⟨rfl, hfr, hw, hvals⟩))
    |>.frame_empty_of_ge_frontier (S := S) fun _ ha => (Set.mem_Ico.mp ha).1).mono
    le_rfl fun _ _ h => h⟩

private theorem realizes_retagLocalEdgesProg : Realizes .exact
    retagLocalEdgesProg WordEncoding.encode WordEncoding.encode
    (fun w a s => Fits w 16 ∧ a.edgeBase + 4 * a.count ≤ s.frontier ∧
      Fits w (s.frontier + 4 * a.count))
    (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_retagEdgeBody fun x t => by
    simp [memoryCost_retagEdgeBody]
  unfold retagLocalEdgesProg
  realize [realizes_allocBlockDirty, hloop]
  · fits [h.2.2]
  · exact (retagLocalEdgesProg_word_spec h.1 hmem h.2.1 h.2.2).1

private theorem retagLocalEdgesProg_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + 4 * es.length)) :
    Memory.FramedTriple w s (retagLocalEdgesProg ⟨edgeBase, es.length⟩) (7 * es.length + 1) ∅
      fun outBase s' =>
        outBase = s.frontier ∧
        s'.frontier = s.frontier + 4 * es.length ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges outBase (es.mapIdx fun i e => ⟨e.u, e.v, e.weight, i⟩) s'.mem := by
  refine (retagLocalEdgesProg_word_spec h16 hwf hin_lt hfit).2.mono le_rfl
    fun outBase s' ⟨hout, hfr, hwf', hvals⟩ => ⟨hout, hfr, hwf', fun i hi => ?_⟩
  have hi_len : i < es.length := by simpa using hi
  obtain ⟨hu, hv, hw, _⟩ := hin i hi_len
  obtain ⟨h0, h1, h2, h3⟩ := hvals i hi_len
  simp only [List.getElem_mapIdx]
  exact ⟨h0.trans hu, h1.trans hv, h2.trans hw, h3⟩

/-! ## Dense-Case Preprocessing Program (`densePreprocessProg`) -/

/-- Retags edges with local ordinal IDs `0 .. m - 1`, deduplicates self-loops and parallel edges,
and compacts isolated vertices. -/
def densePreprocessProg (g : GraphSlice) : Memory.Prog GraphSlice := do
  let locBase ← retagLocalEdgesProg ⟨g.edgeBase, g.numEdges⟩
  let ded ← dedupSimpleEdgesProg ⟨g.numVertices, g.numEdges, locBase⟩
  let comp ← compactVerticesProg ⟨g.numVertices, ded.numEdges, ded.edgeBase⟩
  pure ⟨comp.numVertices, ded.numEdges, comp.edgeBase⟩

/-- Lower bound `7 * g.numEdges + 1 ≤ memoryCost (densePreprocessProg g) s` from local retagging. -/
theorem densePreprocessProg_cost_lower (g : GraphSlice) (s : Memory.State) :
    7 * g.numEdges + 1 ≤ memoryCost (densePreprocessProg g) s := by
  dsimp only [densePreprocessProg]
  rw [memoryCost_bind', memoryCost_retagLocalEdgesProg]
  dsimp only
  omega

/-- Framed `O(m + n)` specification for `densePreprocessProg`, returning an isolated-vertex-free
simple graph whose MSFs lift back to MSFs of the original `es` via the local ordinal IDs. -/
theorem densePreprocessProg_spec {w n edgeBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges edgeBase es s.mem)
    (hin_lt : edgeBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + (21 * es.length + 3 * n + 3))) :
    Memory.FramedTriple w s (densePreprocessProg ⟨n, es.length, edgeBase⟩)
      (62 * es.length + 9 * n + 9) ∅ fun res s' =>
        s'.frontier ≤ s.frontier + (21 * es.length + 3 * n) ∧
        res.edgeBase + 4 * res.numEdges ≤ s'.frontier ∧
        res.numVertices ≤ n ∧
        res.numEdges ≤ es.length ∧
        Memory.WellFormed w s' ∧
        ∃ esOut : List (IndexedEdge res.numVertices),
          esOut.length = res.numEdges ∧
          HoldsIndexedEdges res.edgeBase esOut s'.mem ∧
          (∀ y : Fin res.numVertices, ∃ e ∈ esOut, e.u = y ∨ e.v = y) ∧
          ∀ L : List (IndexedEdge res.numVertices),
            L.Subperm esOut →
            IsMinSpanningForest (esOut.map IndexedEdge.toWeighted)
              (L.map IndexedEdge.toWeighted) →
            ∃ msfEs : List (IndexedEdge n),
              msfEs.Subperm es ∧
              msfEs.length = L.length ∧
              (∀ j (hj : j < L.length) (hj' : j < msfEs.length),
                ∃ hid : L[j].id < es.length, msfEs[j] = es[L[j].id]'hid) ∧
              IsMinSpanningForest (es.map IndexedEdge.toWeighted)
                (msfEs.map IndexedEdge.toWeighted) := by
  let esLoc : List (IndexedEdge n) := es.mapIdx fun i e => ⟨e.u, e.v, e.weight, i⟩
  have hloc_len : esLoc.length = es.length := List.length_mapIdx
  obtain ⟨locBase, s₁, -, -, h1_eq, -, hloc_eq, hfr₁, hwf₁, hholds₁⟩ :=
    (retagLocalEdgesProg_spec h16 hwf hin hin_lt (by fits)).exists_eq
  change HoldsIndexedEdges locBase esLoc s₁.mem at hholds₁
  obtain ⟨dedup, s₂, -, -, h2_eq, -, -, hded_bound, hfr₂_le, hwf₂, esDedup, hded_len, hded_sub,
      hded_holds, hded_eq, -, -⟩ :=
    (dedupSimpleEdgesProg_spec h16 hwf₁ hholds₁ (by omega) (by fits)).exists_eq
  rw [hloc_len] at h2_eq hfr₂_le
  have hded_le : dedup.numEdges ≤ es.length := hded_len ▸ hded_sub.length_le.trans hloc_len.le
  obtain ⟨comp, s₃, -, -, h3_eq, -, -, hcomp_eb, hcomp_nv, hfr₃, hwf₃, lift, esOut, hlift_inj,
      hesOut_len, hesOut_holds, -, hnoniso, hesOut_map⟩ :=
    (compactVerticesProg_spec h16 hwf₂ hded_holds (hded_len.symm ▸ hded_bound)
      (by fits)).exists_eq
  rw [hded_len] at h3_eq hfr₃
  dsimp only [densePreprocessProg]
  framed_walk
  dsimp only
  refine ⟨by omega, by omega, hcomp_nv, hded_le, hwf₃,
    esOut, hesOut_len.trans hded_len, hesOut_holds, hnoniso, fun L hL_sub hL_msf => ?_⟩
  let clift : IndexedEdge comp.numVertices → IndexedEdge n :=
    fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩
  let L_ded : List (IndexedEdge n) := L.map clift
  have hL_ded_sub_ded : L_ded.Subperm esDedup :=
    hesOut_map ▸ subperm_map clift hL_sub
  have hesLoc_eq : esLoc = (List.finRange es.length).map
      (fun i : Fin es.length => ⟨es[i.val].u, es[i.val].v, es[i.val].weight, i.val⟩) :=
    List.ext_getElem (by simp [esLoc]) fun i _ _ => by simp [esLoc, List.getElem_mapIdx]
  have hL_ded_sub_fin : L_ded.Subperm ((List.finRange es.length).map
      fun i : Fin es.length => ⟨es[i.val].u, es[i.val].v, es[i.val].weight, i.val⟩) := by
    simpa only [← hesLoc_eq] using hL_ded_sub_ded.trans hded_sub
  obtain ⟨idxs, hidxs_sub, hidxs_map⟩ := exists_map hL_ded_sub_fin
  let msfEs := idxs.map (fun i : Fin es.length => es[i.val])
  have hmsf_sub : msfEs.Subperm es := by
    have hm := subperm_map (fun i : Fin es.length => es[i.val]) hidxs_sub
    rwa [List.map_getElem_finRange] at hm
  have hmsf_len : msfEs.length = L.length := by
    simpa [msfEs, L_ded] using congrArg List.length hidxs_map
  have hmsf_get : ∀ (j : ℕ) (hj : j < L.length) (hj' : j < msfEs.length),
      ∃ hid : L[j].id < es.length, msfEs[j] = es[L[j].id]'hid := by
    intro j hj hj'
    have hj_id : j < idxs.length := by simpa only [msfEs, List.length_map] using hj'
    have hget := congrArg (fun l => l[j]?) hidxs_map
    simp only [List.getElem?_map, L_ded, List.getElem?_eq_getElem hj_id,
      List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hget
    have hid_eq : idxs[j].val = L[j].id := congrArg IndexedEdge.id hget
    refine ⟨hid_eq ▸ idxs[j].isLt, ?_⟩
    simp only [msfEs, List.getElem_map]
    congr 1
  have hL_ded_msf : IsMinSpanningForest (esDedup.map IndexedEdge.toWeighted)
      (L_ded.map IndexedEdge.toWeighted) := by
    have h1 := compactVertices_isMinSpanningForest hlift_inj hesOut_map hL_msf
    have h2 : contractEdgeList lift (L.map IndexedEdge.toWeighted) =
        L_ded.map IndexedEdge.toWeighted := by
      simp [L_ded, clift, contractEdgeList, List.map_map, Function.comp_def, contractEdge,
        IndexedEdge.toWeighted]
    rwa [← h2]
  have hL_loc_msf : IsMinSpanningForest (esLoc.map IndexedEdge.toWeighted)
      (L_ded.map IndexedEdge.toWeighted) :=
    isMinSpanningForest_of_dedupSimpleEdges _ _ (hded_eq ▸ hL_ded_msf)
  have hes_w : esLoc.map IndexedEdge.toWeighted = es.map IndexedEdge.toWeighted :=
    List.ext_getElem (by simp [hloc_len]) fun i _ _ => by simp [esLoc, IndexedEdge.toWeighted]
  have hmsf_w : msfEs.map IndexedEdge.toWeighted = L_ded.map IndexedEdge.toWeighted := by
    rw [← hidxs_map, List.map_map, List.map_map]
    rfl
  rw [hes_w, ← hmsf_w] at hL_loc_msf
  exact ⟨msfEs, hmsf_sub, hmsf_len, hmsf_get, hL_loc_msf⟩

private theorem densePreprocess_word_posts {w : ℕ} {g : GraphSlice} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin_lt : g.edgeBase + 4 * g.numEdges ≤ s.frontier)
    (hfit : Fits w (s.frontier + (21 * g.numEdges + 3 * g.numVertices + 3)))
    (hedges : ∀ j < g.numEdges,
      s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
      s.mem (g.edgeBase + 4 * j + 1) < g.numVertices) :
    let locBase := (Memory.spec 0).clientResult s (retagLocalEdgesProg ⟨g.edgeBase, g.numEdges⟩)
    let s₁ := (Memory.spec 0).clientState s (retagLocalEdgesProg ⟨g.edgeBase, g.numEdges⟩)
    let g₁ : GraphSlice := ⟨g.numVertices, g.numEdges, locBase⟩
    let ded := (Memory.spec 0).clientResult s₁ (dedupSimpleEdgesProg g₁)
    let s₂ := (Memory.spec 0).clientState s₁ (dedupSimpleEdgesProg g₁)
    (locBase + 4 * g.numEdges ≤ s₁.frontier ∧
      Fits w (s₁.frontier + (13 * g.numEdges + 2 * g.numVertices)) ∧
      ∀ j < g.numEdges,
        s₁.mem (locBase + 4 * j) < g.numVertices ∧
        s₁.mem (locBase + 4 * j + 1) < g.numVertices) ∧
    (ded.edgeBase + 4 * ded.numEdges ≤ s₂.frontier ∧
      Fits w (s₂.frontier + (g.numVertices + 4 * ded.numEdges + 1)) ∧
      ∀ j < ded.numEdges,
        s₂.mem (ded.edgeBase + 4 * j) < g.numVertices ∧
        s₂.mem (ded.edgeBase + 4 * j + 1) < g.numVertices) := by
  rcases g with ⟨n, m, eb⟩
  dsimp only at *
  obtain ⟨es, hlen, hin⟩ := exists_indexedEdges_of_mem_lt hedges
  have h1_ft := retagLocalEdgesProg_spec h16 hwf hin (hlen.symm ▸ hin_lt) (by fits)
  rw [hlen] at h1_ft
  obtain ⟨_, _, _, hloc, hfr₁, hwf₁, hholds₁⟩ := framedTriple_iff_realization.mp h1_ft
  let esLoc := es.mapIdx fun i e => (⟨e.u, e.v, e.weight, i⟩ : IndexedEdge n)
  have hloc_len : esLoc.length = m := by simp [esLoc, hlen]
  change HoldsIndexedEdges _ esLoc _ at hholds₁
  have h2_ft := dedupSimpleEdgesProg_spec h16 hwf₁ hholds₁ (by omega) (by fits)
  rw [show (⟨n, esLoc.length, _⟩ : GraphSlice) = ⟨n, m, _⟩ from by rw [hloc_len]] at h2_ft
  obtain ⟨_, _, _, _, hded_bound, hfr₂_le, _, esDedup, hded_len, hded_sub, hded_holds, _⟩ :=
    framedTriple_iff_realization.mp h2_ft
  have hded_le : esDedup.length ≤ m := hded_len ▸ hded_sub.length_le.trans hloc_len.le
  rw [hfr₁, hloc_len] at hfr₂_le
  refine ⟨⟨by omega, by fits, fun j hj => hholds₁.endpoints_lt j (hloc_len.symm ▸ hj)⟩,
    ⟨hded_bound, by fits, fun j hj => hded_holds.endpoints_lt j (hded_len.symm ▸ hj)⟩⟩

/-- Uniform `Realizes .exact` witness for `densePreprocessProg` (`work = 0`). -/
theorem realizes_densePreprocessProg : Realizes .exact
    densePreprocessProg WordEncoding.encode WordEncoding.encode
    (fun w g s => Fits w 16 ∧ g.edgeBase + 4 * g.numEdges ≤ s.frontier ∧
      Fits w (s.frontier + (21 * g.numEdges + 3 * g.numVertices + 3)) ∧
      ∀ j < g.numEdges,
        s.mem (g.edgeBase + 4 * j) < g.numVertices ∧
        s.mem (g.edgeBase + 4 * j + 1) < g.numVertices)
    (fun _ _ => 0) := by
  unfold densePreprocessProg
  realize [realizes_retagLocalEdgesProg, realizes_dedupSimpleEdgesProg,
    realizes_compactVerticesProg]
  all_goals
    obtain ⟨h16, hin_lt, hfit, hedges⟩ := h
    first
    | exact h16 | exact hin_lt | fits
    | (obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ :=
         densePreprocess_word_posts h16 hmem hin_lt hfit hedges
       first | exact a1 | exact a2 | exact a3 | exact b1 | exact b2 | exact b3)

end Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase
