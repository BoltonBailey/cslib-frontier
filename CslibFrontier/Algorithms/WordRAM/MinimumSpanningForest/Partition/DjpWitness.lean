/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.DjpStep
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum

/-!
# Dynamic Soft-Heap DJP Round Witness, Rank, Potential, and Shared Framing Helpers

Defines the core `DjpWitness` state invariant, termination rank `djpRank`, amortized `ℚ`-potential
`djpPot`, memory-preservation accessors (`DjpWitness.agree_outside_mod`, `djpWitness_csr`,
`djpWitness_edges`, `djpWitness_dead`, `djpWitness_edgeState`), structural corollaries
(`DjpWitness.card_inter_dead`, `DjpWitness.liveVerts_iff`), and the shared `write3Mem` / step
framing lemmas consumed by `Partition.DjpDispatch`, `Partition.DjpLoop`, and
`Partition.OuterEmit`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DjpWitness`: complete round state invariant
  relating Word-RAM memory, Soft-Heap forest, and `DynamicDJPTree`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.djpRank`: termination rank for `partDjpLoop`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.djpPot`: amortized `ℚ`-potential combining
  `totalPhi partRankThreshold`, remaining CSR degree (`2450 * remDeg`), and headroom (`275 * ...`).

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DjpWitness.agree_outside_mod`,
  `djpWitness_csr`, `djpWitness_edges`, `djpWitness_dead`, `djpWitness_edgeState`: memory
  preservation across any DJP round state.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DjpWitness.card_inter_dead`,
  `DjpWitness.liveVerts_iff`: overlap and live-vertex characterizations for post-DJP emission.
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
open scoped PartLayout

/-! ## Three-Write Round Update Helper -/

/-- Updates `compVerts[size] := v`, `inCur[v] := cid`, and `localIdx[v] := size` in memory. -/
@[expose] def write3Mem (bufBase n size cid v : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update
    (Function.update (Function.update mem (bufBase + 3 * n + size) v) (bufBase + n + v) cid)
    (bufBase + 2 * n + v) size

/-- Piecewise evaluation equation for `write3Mem`. -/
@[scoped grind =]
theorem write3Mem_apply (bufBase n size cid v : ℕ) (mem : ℕ → ℕ) (x : ℕ) :
    write3Mem bufBase n size cid v mem x =
      if x = bufBase + 2 * n + v then size
      else if x = bufBase + n + v then cid
      else if x = bufBase + 3 * n + size then v
      else mem x := by
  simp only [write3Mem, Function.update_apply]

private theorem write3Mem_wf {w bufBase n size cid v : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : Fits w v) (hcid : Fits w cid) (hsz : Fits w size) :
    Memory.WellFormed w ⟨write3Mem bufBase n size cid v s.mem, s.frontier⟩ :=
  ⟨hwf.frontier_fits, fun a => by grind [hwf.mem_fits a]⟩

/-- `write3Mem` leaves every address other than the three written slots unchanged. -/
theorem write3Mem_agree_outside {bufBase n size cid v x : ℕ} {mem : ℕ → ℕ}
    (hx1 : x ≠ bufBase + 3 * n + size) (hx2 : x ≠ bufBase + n + v)
    (hx3 : x ≠ bufBase + 2 * n + v) : write3Mem bufBase n size cid v mem x = mem x := by
  grind

private theorem write3Mem_in_range {bufBase n size cid v x : ℕ} {mem : ℕ → ℕ}
    (hv_lt : v < n) (hsz_lt : size < n) (hmod : write3Mem bufBase n size cid v mem x ≠ mem x) :
    bufBase + n ≤ x ∧ x < bufBase + 4 * n := by
  grind

/-! ## Dynamic-DJP Round Witness, Termination Rank, and Potential -/

/-- Complete state invariant maintained across `partRoundInit`, `partDjpStep`, and
`partDjpLoop` relative to pre-round state `s₀`. -/
structure DjpWitness {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (cid ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (a : PartDjpState) (s : Memory.State) where
  /-- Logical Soft-Heap root forest. -/
  roots : List SHTree
  /-- Soft-Heap birth counts per rank. -/
  created : ℕ → ℕ
  /-- Dynamic DJP tree built so far in the current round. -/
  D : DynamicDJPTree n
  /-- Original `IndexedEdge` records corresponding to `D.treeEdges`. -/
  treeIndexed : List (IndexedEdge n)
  /-- Frontier invariant preserving the pre-round allocated workspace. -/
  hfr : s.frontier = L.bufBase + (14 * n + 14 * L.es.length)
  /-- Modified cells lie in the Soft-Heap slice, `[inCur, compVerts)`, or round DJP slice. -/
  hmod : ∀ x, s.mem x ≠ s₀.mem x →
    InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length)
      ⟨L.itemBase, L.nodeBase, 0, ic0, nc0, partRankThreshold⟩ x ∨
    (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) ∨
    (L.bufBase + 10 * n + 4 * tLen0 ≤ x ∧ x < L.bufBase + 10 * n + 4 * a.tLen)
  /-- Soft-Heap item base invariant. -/
  hib : a.sh.itemBase = L.itemBase
  /-- Soft-Heap node base invariant. -/
  hnb : a.sh.nodeBase = L.nodeBase
  /-- Soft-Heap rank threshold invariant (`partRankThreshold = 8`). -/
  hrt : a.sh.rankThreshold = partRankThreshold
  /-- Soft-Heap item count lower bound (`ic0 ≤ itemCount`). -/
  hic_ge : ic0 ≤ a.sh.itemCount
  /-- Soft-Heap item count capacity bound (`itemCount ≤ 2 * m`). -/
  hic_le : a.sh.itemCount ≤ 2 * L.es.length
  /-- Soft-Heap structural invariant. -/
  hsh : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) a.sh roots created s
  /-- Root of `D` is `u`. -/
  hroot : D.root = u
  /-- Vertex count matches `D.numSteps + 1`. -/
  hsize : a.size = D.numSteps + 1
  /-- Vertex count does not exceed `maxsize`. -/
  hsize_le : a.size ≤ L.maxsize
  /-- Cumulative DJP tree edge count matches `tLen0 + D.numSteps`. -/
  htlen : a.tLen = tLen0 + D.numSteps
  /-- Cumulative DJP tree edge count does not exceed `n`. -/
  htlen_le : a.tLen ≤ n
  /-- Dead-vertex credit invariant for `tLen`. -/
  htlen_dead : a.tLen ≤ (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card + D.numSteps
  /-- Tree edge list length equals `D.numSteps`. -/
  htree_len : treeIndexed.length = D.numSteps
  /-- Weighted projection of `treeIndexed` equals `D.treeEdges`. -/
  htree_w : treeIndexed.map IndexedEdge.toWeighted = D.treeEdges
  /-- Every edge in `treeIndexed` came from an active edge in `L.es`. -/
  htree_src : ∀ e ∈ treeIndexed, ∃ eIdx : Fin L.es.length,
    e = (L.es[eIdx.val]'eIdx.isLt) ∧ edgeState0 eIdx.val = 0
  /-- `treeIndexed` is stored in memory at `bufBase + 10 * n + 4 * tLen0`. -/
  htree_mem : HoldsIndexedEdges (L.bufBase + 10 * n + 4 * tLen0) treeIndexed s.mem
  /-- `compVerts[0..size)` holds `djpVertsList D`. -/
  hverts_mem : ∀ k (hk : k < a.size), s.mem (L.bufBase + 3 * n + k) =
    ((djpVertsList D)[k]'(by rw [djpVertsList_length]; omega)).val
  /-- Every vertex in `D` has `inCur = cid` and consistent `localIdx`. -/
  hincur_in : ∀ x : Fin n, x ∈ D.treeVerts D.numSteps → s.mem (L.bufBase + n + x.val) = cid ∧
    ∃ k < a.size, s.mem (L.bufBase + 3 * n + k) = x.val ∧ s.mem (L.bufBase + 2 * n + x.val) = k
  /-- Vertices outside `D` preserve pre-round `inCur0`. -/
  hincur_out : ∀ x : Fin n, x ∉ D.treeVerts D.numSteps →
    s.mem (L.bufBase + n + x.val) = inCur0 x.val
  /-- Hitting an already-dead vertex stops the loop with `hitPrev = 1, cont = 0`. -/
  hstop_dead : ∀ x : Fin n, x ∈ D.treeVerts D.numSteps → dead0 x.val ≠ 0 →
    a.hitPrev = 1 ∧ a.cont = 0 ∧ 1 ≤ D.numSteps ∧
      (∀ h1 : 1 ≤ D.numSteps, x = D.vOut ⟨D.numSteps - 1, by omega⟩)
  /-- Nonzero `hitPrev` implies the last added vertex `vOut` was dead. -/
  hhit_prev : a.hitPrev ≠ 0 → a.hitPrev = 1 ∧ a.cont = 0 ∧ 1 ≤ D.numSteps ∧
    (∀ h1 : 1 ≤ D.numSteps, dead0 (D.vOut ⟨D.numSteps - 1, by omega⟩).val ≠ 0)
  /-- Zero `hitPrev` means all vertices of `D` were initially alive. -/
  hno_hit : a.hitPrev = 0 → ∀ x ∈ D.treeVerts D.numSteps, dead0 x.val = 0
  /-- Soft-Heap capacity headroom bounded by unexpanded CSR half-edges. -/
  hcap_rem : a.sh.itemCount + remDeg n L.offBase s.mem
    (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ D.treeVerts D.numSteps) ≤
    2 * L.es.length
  /-- Live Soft-Heap items carry distinct edge IDs. -/
  hnd_edge : ((forestItems roots).map SHItem.val).Nodup
  /-- Every Soft-Heap entry corresponds to an active edge incident to `D`. -/
  hent_prop : ∀ p ∈ forestEntries roots, ∃ eIdx : Fin L.es.length, p.1.val = eIdx.val ∧
    p.1.origKey = (L.es[eIdx.val]'eIdx.isLt).weight ∧ p.1.origKey ≤ p.2 ∧
    edgeState0 eIdx.val = 0 ∧
    ((L.es[eIdx.val]'eIdx.isLt).u ∈ D.treeVerts D.numSteps ∨
     (L.es[eIdx.val]'eIdx.isLt).v ∈ D.treeVerts D.numSteps)
  /-- While continuing (`cont ≠ 0`), every active edge crossing `D` is in the Soft Heap. -/
  hcont_cov : a.cont ≠ 0 → ∀ eIdx : Fin L.es.length, edgeState0 eIdx.val = 0 →
    ((L.es[eIdx.val]'eIdx.isLt).u ∈ D.treeVerts D.numSteps ↔
      (L.es[eIdx.val]'eIdx.isLt).v ∉ D.treeVerts D.numSteps) →
    ∃ p ∈ forestEntries roots, p.1.val = eIdx.val
  /-- Every active edge crossing some prefix of `D` and not internal stays in the Soft Heap. -/
  hcut_cov : ∀ eIdx : Fin L.es.length, edgeState0 eIdx.val = 0 →
    ¬((L.es[eIdx.val]'eIdx.isLt).u ∈ D.treeVerts D.numSteps ∧
      (L.es[eIdx.val]'eIdx.isLt).v ∈ D.treeVerts D.numSteps) →
    (∃ s_step : Fin D.numSteps, (L.es[eIdx.val]'eIdx.isLt).u ∈ D.treeVerts s_step.val ↔
      (L.es[eIdx.val]'eIdx.isLt).v ∉ D.treeVerts s_step.val) →
    ∃ p ∈ forestEntries roots, p.1.val = eIdx.val
  /-- Any surviving item crossing prefix `s_step` has corrupted key at least `D.wPop s_step`. -/
  hwpop_fut : ∀ s_step : Fin D.numSteps, ∀ p ∈ forestEntries roots,
    (∃ hlt : p.1.val < L.es.length, ((L.es[p.1.val]'hlt).u ∈ D.treeVerts s_step.val ↔
      (L.es[p.1.val]'hlt).v ∉ D.treeVerts s_step.val)) → D.wPop s_step ≤ p.2
  /-- Early stop while alive and below `maxsize` implies no active cut edge remains. -/
  hempty_stop : a.cont = 0 → a.hitPrev = 0 → a.size < L.maxsize →
    ∀ eIdx : Fin L.es.length, edgeState0 eIdx.val = 0 →
      ¬((L.es[eIdx.val]'eIdx.isLt).u ∈ D.treeVerts D.numSteps ↔
        (L.es[eIdx.val]'eIdx.isLt).v ∉ D.treeVerts D.numSteps)
  /-- Continuation implies strict headroom below `maxsize`. -/
  hcont_size : a.cont ≠ 0 → a.size < L.maxsize

section WitnessVars

variable {w n : ℕ} {L : PartLayout w n} {s₀ : Memory.State}
  {dead0 inCur0 edgeState0 : ℕ → ℕ} {cid ic0 nc0 tLen0 : ℕ} {u : Fin n}
  {a : PartDjpState} {s : Memory.State}

/-- Termination measure for `partDjpLoop`. -/
@[expose] def djpRank (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) : ℕ :=
  if a.cont = 0 then 0 else 1 + (2 * L.es.length - a.sh.itemCount) + (forestItems W.roots).length

/-- Amortized `ℚ`-potential (`totalPhi 8 + 2450 * remDeg + 275 * headroom`) for `partDjpLoop`. -/
@[expose] def djpPot (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) : ℚ :=
  totalPhi partRankThreshold W.roots + 2450 * (remDeg n L.offBase s.mem
    (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps) : ℚ) +
  275 * ((2 * L.es.length - a.sh.itemCount : ℕ) + (forestItems W.roots).length : ℚ) +
  (if a.cont = 0 then 0 else 10)

/-- Addresses outside the Soft Heap, `[inCur, compVerts)`, and round DJP tree slice agree
with pre-round memory `s₀`. -/
theorem DjpWitness.agree_outside_mod
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) {x : ℕ}
    (h1 : ¬InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length)
      ⟨L.itemBase, L.nodeBase, 0, ic0, nc0, partRankThreshold⟩ x)
    (h2 : ¬(L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n))
    (h3 : ¬(L.bufBase + 10 * n + 4 * tLen0 ≤ x ∧ x < L.bufBase + 10 * n + 4 * a.tLen)) :
    s.mem x = s₀.mem x := by_contra fun hne => (W.hmod x hne).elim h1 fun h => h.elim h2 h3

private theorem djpWitness_agree_below_pool
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) :
    ∀ x < L.itemBase, s.mem x = s₀.mem x :=
  fun _ _ => W.agree_outside_mod (by grind) (by grind) (by grind)

/-- Preserves `HoldsUndirCSR` under any `DjpWitness`. -/
theorem djpWitness_csr (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem) :
    HoldsUndirCSR L.offBase L.adjBase L.es s.mem :=
  (L.congr_below_itemBase (djpWitness_agree_below_pool W)).2 hcsr₀

/-- Preserves `HoldsIndexedEdges` under any `DjpWitness`. -/
theorem djpWitness_edges (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem) :
    HoldsIndexedEdges L.edgeBase L.es s.mem :=
  (L.congr_below_itemBase (djpWitness_agree_below_pool W)).1 hin₀

/-- Preserves `dead0` under any `DjpWitness`. -/
theorem djpWitness_dead (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hdead₀ : ∀ x < n, s₀.mem (L.bufBase + x) = dead0 x) :
    ∀ x < n, s.mem (L.bufBase + x) = dead0 x := fun x hx =>
  (W.agree_outside_mod (by grind) (by omega) (by omega)).trans (hdead₀ x hx)

/-- Preserves `edgeState0` under any `DjpWitness`. -/
theorem djpWitness_edgeState (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i) :
    ∀ i < L.es.length, s.mem (L.bufBase + 14 * n + i) = edgeState0 i := fun i hi =>
  have := W.htlen_le
  (W.agree_outside_mod (by grind) (by omega) (by omega)).trans (hedge₀ i hi)

/-- A DJP round meets the dead vertices in no vertex when it stopped without hitting a previous
component, and otherwise in exactly its last vertex. -/
theorem DjpWitness.card_inter_dead
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) :
    (W.D.treeVerts W.D.numSteps ∩ Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card =
      if a.hitPrev = 0 then 0 else 1 := by
  split_ifs with hp0
  · exact Finset.card_eq_zero.mpr (by ext x; simpa using W.hno_hit hp0 x)
  · obtain ⟨-, -, h1, hdead⟩ := W.hhit_prev hp0
    refine Finset.card_eq_one.mpr ⟨W.D.vOut ⟨W.D.numSteps - 1, by omega⟩,
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr
        ⟨mem_djpVerts_mono W.D.root W.D.vOut (by omega)
          (vOut_mem_djpVerts_succ W.D.root W.D.vOut _), by simp [hdead h1]⟩,
        fun x hx => by
          rw [Finset.mem_inter, Finset.mem_filter] at hx
          exact (W.hstop_dead x hx.1 hx.2.2).2.2.2 h1⟩⟩

/-- Number of vertices in a `DjpWitness` tree never exceeds `n`. -/
theorem DjpWitness.size_le_n
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) : a.size ≤ n :=
  W.hsize.le.trans (djp_numSteps_add_one_le W.D)

/-- Cardinality of a `DjpWitness` tree equals `a.size`. -/
theorem DjpWitness.treeVerts_card
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s) :
    (W.D.treeVerts W.D.numSteps).card = a.size :=
  (djpVerts_card W.D W.D.numSteps le_rfl).trans W.hsize.symm

/-- Continuing a DJP round (`a.cont ≠ 0`) implies no dead vertex has been hit (`a.hitPrev = 0`). -/
theorem DjpWitness.hitPrev_eq_zero
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hcont : a.cont ≠ 0) : a.hitPrev = 0 :=
  by_contra fun hne => hcont (W.hhit_prev hne).2.1

/-- Characterizes which positions of `djpVertsList W.D` are live (`dead0 = 0`): all `a.size`
vertices when `a.hitPrev = 0`, and all except the last vertex otherwise. -/
theorem DjpWitness.liveVerts_iff
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (k : Fin a.size) :
    let liveCount := if a.hitPrev = 0 then a.size else a.size - 1
    let lift : Fin a.size → Fin n := fun j =>
      (djpVertsList W.D)[j.val]'(by rw [djpVertsList_length, ← W.hsize]; exact j.isLt)
    k.val < liveCount ↔ dead0 (lift k).val = 0 := by
  intro liveCount lift
  have hmem : ∀ j : Fin a.size, lift j ∈ W.D.treeVerts W.D.numSteps := fun j =>
    (mem_djpVertsList_iff W.D _).mp (List.getElem_mem _)
  by_cases hp0 : a.hitPrev = 0
  · simp [liveCount, hp0, W.hno_hit hp0 _ (hmem k)]
  obtain ⟨-, -, h1, hdead⟩ := W.hhit_prev hp0
  have hsz := W.hsize
  have hlast : lift ⟨a.size - 1, by omega⟩ = W.D.vOut ⟨W.D.numSteps - 1, by omega⟩ := by
    simpa [lift, show a.size - 1 = W.D.numSteps - 1 + 1 by omega] using
      djpVertsList_getElem_succ W.D ⟨W.D.numSteps - 1, by omega⟩
  simp only [liveCount, hp0, ↓reduceIte]
  refine ⟨fun hk => by_contra fun hd => absurd ((djpVertsList_nodup W.D).getElem_inj_iff.mp
      (((W.hstop_dead _ (hmem k) hd).2.2.2 h1).trans hlast.symm)) (by grind),
    fun hd => by_contra fun hk => hdead h1 ?_⟩
  rwa [show k = ⟨a.size - 1, by omega⟩ from Fin.ext (by grind), hlast] at hd

/-- While no dead vertex has been hit (`a.hitPrev = 0`) and a fresh vertex `vOut ∉ D` is discovered,
both `a.size + 1 ≤ n` and `a.tLen < n` hold. -/
theorem DjpWitness.size_add_one_le_and_tlen_lt
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hhit0 : a.hitPrev = 0) {vOut : Fin n} (hvOut : vOut ∉ W.D.treeVerts W.D.numSteps) :
    a.size + 1 ≤ n ∧ a.tLen < n := by
  let deadSet : Finset (Fin n) := Finset.univ.filter fun x : Fin n => dead0 x.val ≠ 0
  have h1 := (Finset.card_le_univ (insert vOut (W.D.treeVerts W.D.numSteps))).trans_eq
    (Fintype.card_fin n)
  rw [Finset.card_insert_of_notMem hvOut, djpVerts_card W.D W.D.numSteps le_rfl] at h1
  have h2 := (Finset.card_le_univ (deadSet ∪ W.D.treeVerts W.D.numSteps)).trans_eq
    (Fintype.card_fin n)
  have hdisj : Disjoint deadSet (W.D.treeVerts W.D.numSteps) :=
    Finset.disjoint_left.mpr fun x hxd hxt => by
      simp only [deadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxd
      exact hxd (W.hno_hit hhit0 x hxt)
  rw [Finset.card_union_of_disjoint hdisj, djpVerts_card W.D W.D.numSteps le_rfl] at h2
  grind [W.hsize, W.htlen_dead]

/-! ## Shared Step Plumbing and Framing Helpers -/

/-- `remDeg` reads only CSR offsets, which lie below the Soft-Heap pool. -/
theorem remDeg_eq_of_agree_below {w n : ℕ} (L : PartLayout w n) {m₁ m₂ : ℕ → ℕ}
    (h : ∀ x < L.itemBase, m₂ x = m₁ x) (S : Finset (Fin n)) :
    remDeg n L.offBase m₂ S = remDeg n L.offBase m₁ S :=
  remDeg_congr S fun _ _ => h _ (by grind)

/-- `write3Mem` leaves `[0, L.itemBase)` unchanged and preserves `SHInv`. -/
theorem write3Mem_frame {w n ic0 nc0 sz cid v : ℕ} {L : PartLayout w n}
    {h : SHHandle} {roots : List SHTree} {created : ℕ → ℕ} {s s' : Memory.State}
    (hsh : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h roots created s)
    (hib : h.itemBase = L.itemBase) (hnb : h.nodeBase = L.nodeBase)
    (hwf' : Memory.WellFormed w s') (hv : v < n) (hsz : sz < n) (hcid : Fits w cid)
    (hfr : s'.frontier = s.frontier) (hagree : ∀ x < L.bufBase, s'.mem x = s.mem x) :
    let t : Memory.State := ⟨write3Mem L.bufBase n sz cid v s'.mem, s'.frontier⟩
    (∀ x < L.itemBase, t.mem x = s.mem x) ∧
    SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h roots created t :=
  ⟨fun x hx => by grind,
    hsh.congr_outside (write3Mem_wf hwf' (by fits [L.hfit_end]) hcid (by fits [L.hfit_end]))
      hfr fun a' ha' => by grind⟩

/-- Address range modified by a DJP step relative to pre-round state `s₀`. -/
abbrev DjpModRange {w n : ℕ} (L : PartLayout w n) (ic0 nc0 tLen0 sz x : ℕ) : Prop :=
  InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length) (L.emptySH ic0 nc0) x ∨
  (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) ∨
  (L.bufBase + 10 * n + 4 * tLen0 ≤ x ∧ x < L.bufBase + 10 * n + 4 * sz)

/-- Uniform postcondition bundle for popped-edge dispatch and vertex-addition sub-routines. -/
abbrev DjpStepPost (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    {α : Type} (prog : Memory.Prog PartDjpState)
    (safe : ℕ → α → Memory.State → Prop) (arg : α) (s₁ : Memory.State)
    (extraCost : ℚ) (roots₁ : List SHTree) : Prop :=
  safe w arg s₁ ∧ (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
  ((Memory.spec 0).clientState s₁ prog).frontier = s.frontier ∧
  (∀ x, ¬(InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length) (L.emptySH ic0 nc0) x ∨
    (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) ∨
    (L.bufBase + 10 * n ≤ x ∧ x < L.bufBase + 14 * n)) →
    ((Memory.spec 0).clientState s₁ prog).mem x = s₁.mem x) ∧
  ∃ W' : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ((Memory.spec 0).clientResult s₁ prog) ((Memory.spec 0).clientState s₁ prog),
    djpPot W' + (memoryCost prog s₁ : ℚ) + extraCost ≤
      djpPot W + (totalPhi partRankThreshold roots₁ - totalPhi partRankThreshold W.roots) ∧
    djpRank W' < djpRank W

/-- Lifts `W.hent_prop` across a Soft-Heap extraction into any superset `S` of `W.D`. -/
theorem hent_prop_lift
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    {h₁ : SHHandle} {roots₁ : List SHTree} {s₁ : Memory.State}
    (hsh₁ : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h₁ roots₁ W.created s₁)
    (hent₁ : ∀ p ∈ forestEntries roots₁, ∃ c₀, (p.1, c₀) ∈ forestEntries W.roots ∧ c₀ ≤ p.2)
    (S : Finset (Fin n)) (hsub : W.D.treeVerts W.D.numSteps ⊆ S) :
    ∀ p ∈ forestEntries roots₁, ∃ e' : Fin L.es.length,
      p.1.val = e'.val ∧ p.1.origKey = (L.es[e'.val]'e'.isLt).weight ∧ p.1.origKey ≤ p.2 ∧
      edgeState0 e'.val = 0 ∧ ((L.es[e'.val]'e'.isLt).u ∈ S ∨ (L.es[e'.val]'e'.isLt).v ∈ S) :=
  fun p hp => by
  rcases hent₁ p hp with ⟨c₀, hc₀, _⟩
  rcases W.hent_prop (p.1, c₀) hc₀ with ⟨e', h1, h2, _, h4, h5⟩
  exact ⟨e', h1, h2, hsh₁.origKey_le_ckey p hp, h4, h5.imp (fun hu => hsub hu) (fun hv => hsub hv)⟩

/-- Any vertex carrying `inCur[v] = cid` belongs to the current DJP tree. -/
theorem djpWitness_mem_of_inCur_cid
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ cid) (v : Fin n)
    (hv : s.mem (L.bufBase + n + v.val) = cid) : v ∈ W.D.treeVerts W.D.numSteps :=
  by_contra fun hnin => hincur₀_ne v.val v.isLt ((W.hincur_out v hnin).symm.trans hv)

/-- Transports `inCur`/`localIdx`/`compVerts` invariants across writes outside `[bufBase, +4n)`. -/
theorem djp_inCur_transport {n bufBase cid : ℕ} {inCur0 : ℕ → ℕ}
    {S : Finset (Fin n)} {sz : ℕ} {s s' : Memory.State} (hsz : sz ≤ n)
    (hagree : ∀ x, bufBase ≤ x → x < bufBase + 4 * n → s'.mem x = s.mem x)
    (hin : ∀ x : Fin n, x ∈ S → s.mem (bufBase + n + x.val) = cid ∧
      ∃ k < sz, s.mem (bufBase + 3 * n + k) = x.val ∧ s.mem (bufBase + 2 * n + x.val) = k)
    (hout : ∀ x : Fin n, x ∉ S → s.mem (bufBase + n + x.val) = inCur0 x.val) :
    (∀ x : Fin n, x ∈ S → s'.mem (bufBase + n + x.val) = cid ∧
      ∃ k < sz, s'.mem (bufBase + 3 * n + k) = x.val ∧ s'.mem (bufBase + 2 * n + x.val) = k) ∧
    (∀ x : Fin n, x ∉ S → s'.mem (bufBase + n + x.val) = inCur0 x.val) :=
  ⟨fun x hx => by
    rcases hin x hx with ⟨_, k, hk, _, _⟩
    exact ⟨by grind, k, hk, by grind, by grind⟩,
   fun x hx => (hagree _ (by omega) (by omega)).trans (hout x hx)⟩

/-- Composes `DjpModRange` with a subsequent Soft-Heap pool modification. -/
theorem inSHPool_mod_trans {w n ic₀ nc₀ tLen₀ sz' : ℕ} {L : PartLayout w n}
    {s₀ s s' : Memory.State} {h₀ : SHHandle} (hib : h₀.itemBase = L.itemBase)
    (hnb : h₀.nodeBase = L.nodeBase)
    (hs : ∀ x, s.mem x ≠ s₀.mem x → DjpModRange L ic₀ nc₀ tLen₀ sz' x)
    (hs' : ∀ x, s'.mem x ≠ s.mem x → InSHPool ic₀ nc₀ (2 * L.es.length) (4 * L.es.length) h₀ x) :
    ∀ x, s'.mem x ≠ s₀.mem x → DjpModRange L ic₀ nc₀ tLen₀ sz' x := fun x hx =>
  if h : s'.mem x = s.mem x then hs x (h ▸ hx)
  else .inl ((L.inSHPool_emptySH hib hnb).mp (hs' x h))

/-- Updates `inCur`/`localIdx`/`compVerts` invariants when `write3Mem` inserts `vNew ∉ S`. -/
theorem write3Mem_incur {n bufBase sz cid : ℕ} {inCur0 : ℕ → ℕ}
    {S : Finset (Fin n)} {vNew : Fin n} (hv_not : vNew ∉ S) (hsz_lt : sz < n) {mem : ℕ → ℕ}
    (hin : ∀ x : Fin n, x ∈ S → mem (bufBase + n + x.val) = cid ∧
      ∃ k < sz, mem (bufBase + 3 * n + k) = x.val ∧ mem (bufBase + 2 * n + x.val) = k)
    (hout : ∀ x : Fin n, x ∉ S → mem (bufBase + n + x.val) = inCur0 x.val) :
    let m' := write3Mem bufBase n sz cid vNew.val mem
    (∀ x : Fin n, x ∈ insert vNew S → m' (bufBase + n + x.val) = cid ∧
      ∃ k < sz + 1, m' (bufBase + 3 * n + k) = x.val ∧ m' (bufBase + 2 * n + x.val) = k) ∧
    (∀ x : Fin n, x ∉ insert vNew S → m' (bufBase + n + x.val) = inCur0 x.val) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx_old
    · exact ⟨by grind, sz, by omega, by grind, by grind⟩
    · rcases hin x hx_old with ⟨_, k, hk, _, _⟩
      have hne : x.val ≠ vNew.val := fun h => hv_not (Fin.ext h ▸ hx_old)
      exact ⟨by grind, k, Nat.lt_succ_of_lt hk, by grind, by grind⟩
  · rw [Finset.mem_insert, not_or] at hx
    have hne : x.val ≠ vNew.val := fun h => hx.1 (Fin.ext h)
    grind [hout x hx.2]

/-- An edge with neither endpoint in `S` that crosses `insert vOut S` is incident to `vOut` with
its other endpoint outside `insert vOut S`. -/
theorem edge_cross_insert_imp {n cid : ℕ} {e : IndexedEdge n} {S : Finset (Fin n)}
    {vOut : Fin n} {inCur inCur0 : ℕ → ℕ}
    (hout : ∀ x : Fin n, x ∉ insert vOut S → inCur x.val = inCur0 x.val)
    (hne : ∀ x < n, inCur0 x ≠ cid) (hu_old : e.u ∉ S) (hv_old : e.v ∉ S)
    (hcross : e.u ∈ insert vOut S ↔ e.v ∉ insert vOut S) :
    (e.u = vOut ∧ inCur e.v.val ≠ cid) ∨ (e.v = vOut ∧ inCur e.u.val ≠ cid) := by
  by_cases hu : e.u = vOut
  · exact .inl ⟨hu, fun h => hne _ e.v.isLt
      ((hout _ (hcross.mp (hu ▸ Finset.mem_insert_self _ _))).symm.trans h)⟩
  · have hu_new : e.u ∉ insert vOut S := by simp [Finset.mem_insert, hu, hu_old]
    have hv_new : e.v ∈ insert vOut S := by_contra fun h => hu_new (hcross.mpr h)
    exact .inr ⟨(Finset.mem_insert.mp hv_new).elim id (fun h => absurd h hv_old),
      fun h => hne _ e.u.isLt ((hout _ hu_new).symm.trans h)⟩

/-- A dispatch step that pops one Soft-Heap item pays for its cost `cost`, the step credit
`4 + 251` and at most `14` units beyond the pushed degree `deg`, out of the popped item's
headroom, and lowers `djpRank`. -/
theorem djpPot_rank_step {a' : PartDjpState} {s' : Memory.State}
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a s)
    (W' : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u a' s') (hcont : a.cont ≠ 0)
    {roots₁ : List SHTree} {cost : ℚ} {deg : ℕ}
    (hc : cost + totalPhi partRankThreshold W'.roots ≤
      totalPhi partRankThreshold roots₁ + 14 + 2450 * deg)
    (hrem : remDeg n L.offBase s'.mem
        (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W'.D.treeVerts W'.D.numSteps) +
        deg ≤ remDeg n L.offBase s.mem
        (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ W.D.treeVerts W.D.numSteps))
    (hhead : 2 * L.es.length - a'.sh.itemCount + (forestItems W'.roots).length + 1 =
      2 * L.es.length - a.sh.itemCount + (forestItems W.roots).length) :
    djpPot W' + cost + (4 + 251) ≤
        djpPot W + (totalPhi partRankThreshold roots₁ - totalPhi partRankThreshold W.roots) ∧
      djpRank W' < djpRank W := by
  have h10 : (if a'.cont = 0 then (0 : ℚ) else 10) ≤ 10 := by split_ifs <;> norm_num
  refine ⟨?_, by grind [djpRank]⟩
  dsimp only [djpPot]
  simp only [hcont, ↓reduceIte]
  cast_linarith

/-- Packages the three-write singleton initialization state `s₁` at `u` before optional root
expansion in `partRoundInit`. -/
theorem write3Mem_init_singleton {w n : ℕ} (L : PartLayout w n)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (cid ic0 nc0 : ℕ) (u : Fin n)
    (h₀ : SHHandle) (s₀ : Memory.State)
    (hib₀ : h₀.itemBase = L.itemBase) (hnb₀ : h₀.nodeBase = L.nodeBase)
    (hsh₀ : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h₀ [] (fun _ => 0) s₀)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hincur₀ : ∀ x < n, s₀.mem (L.bufBase + n + x) = inCur0 x)
    (hcid_fit : Fits w cid) (hu_alive : dead0 u.val = 0)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i) :
    let s₁ : Memory.State := ⟨write3Mem L.bufBase n 0 cid u.val s₀.mem, s₀.frontier⟩
    SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h₀ [] (fun _ => 0) s₁ ∧
    HoldsIndexedEdges L.edgeBase L.es s₁.mem ∧
    HoldsUndirCSR L.offBase L.adjBase L.es s₁.mem ∧
    (∀ i < L.es.length, s₁.mem (L.bufBase + 14 * n + i) = edgeState0 i) ∧
    (∀ x, s₁.mem x ≠ s₀.mem x → L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n) ∧
    (remDeg n L.offBase s₁.mem (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ {u}) +
        (s₁.mem (L.offBase + u.val + 1) - s₁.mem (L.offBase + u.val)) =
      remDeg n L.offBase s₀.mem (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0))) ∧
    (∀ k < 1, s₁.mem (L.bufBase + 3 * n + k) = u.val) ∧
    (∀ x : Fin n, x ∈ ({u} : Finset (Fin n)) → s₁.mem (L.bufBase + n + x.val) = cid ∧
      ∃ k < 1, s₁.mem (L.bufBase + 3 * n + k) = x.val ∧ s₁.mem (L.bufBase + 2 * n + x.val) = k) ∧
    (∀ x : Fin n, x ∉ ({u} : Finset (Fin n)) → s₁.mem (L.bufBase + n + x.val) = inCur0 x.val) ∧
    ⟨Function.update (Function.update (Function.update s₀.mem
        (L.bufBase + 3 * n) u.val) (L.bufBase + n + u.val) cid)
        (L.bufBase + 2 * n + u.val) 0, s₀.frontier⟩ = s₁ := by
  intro s₁
  obtain ⟨hs1_below, hs1_sh⟩ := write3Mem_frame (sz := 0) hsh₀ hib₀ hnb₀ hsh₀.wf u.isLt L.hn_pos
    hcid_fit rfl fun _ _ => rfl
  have ⟨hs1_in, hs1_out⟩ := write3Mem_incur (cid := cid) (inCur0 := inCur0)
    (mem := s₀.mem) (S := ∅) (Finset.notMem_empty u) L.hn_pos (fun _ h => by simp at h)
    fun x _ => hincur₀ x.val x.isLt
  refine ⟨hs1_sh, (L.congr_below_itemBase hs1_below).1 hin₀,
    (L.congr_below_itemBase hs1_below).2 hcsr₀,
    fun i hi => by grind [hedge₀ i hi],
    fun _ hx => write3Mem_in_range u.isLt L.hn_pos hx, ?_,
    fun k hk => by grind, by simpa using hs1_in, by simpa using hs1_out, by simp [s₁, write3Mem]⟩
  rw [← remDeg_eq_of_agree_below L hs1_below, Finset.union_comm, ← Finset.insert_eq]
  exact remDeg_insert (by simp [hu_alive])

/-- Constructs a singleton-tree `DjpWitness` rooted at `u` (`D₀ = {u}`, `size = 1`). -/
theorem DjpWitness.of_singleton {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (cid ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (hu_alive : dead0 u.val = 0)
    (htLen_dead : tLen0 ≤ (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)).card)
    (cont0 : ℕ) (h' : SHHandle) (roots' : List SHTree) (created' : ℕ → ℕ) (s' : Memory.State)
    (hs'_fr : s'.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hs'_mod : ∀ x, s'.mem x ≠ s₀.mem x →
      InSHPool ic0 nc0 (2 * L.es.length) (4 * L.es.length) (L.emptySH ic0 nc0) x ∨
      (L.bufBase + n ≤ x ∧ x < L.bufBase + 4 * n))
    (hh' : h'.itemBase = L.itemBase ∧ h'.nodeBase = L.nodeBase ∧
      h'.rankThreshold = partRankThreshold ∧ ic0 ≤ h'.itemCount)
    (hsh' : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h' roots' created' s')
    (hincur_in' : ∀ x : Fin n, x ∈ ({u} : Finset (Fin n)) → s'.mem (L.bufBase + n + x.val) = cid ∧
      ∃ k < 1, s'.mem (L.bufBase + 3 * n + k) = x.val ∧ s'.mem (L.bufBase + 2 * n + x.val) = k)
    (hincur_out' : ∀ x : Fin n, x ∉ ({u} : Finset (Fin n)) →
      s'.mem (L.bufBase + n + x.val) = inCur0 x.val)
    (hcap_rem' : h'.itemCount + remDeg n L.offBase s'.mem
      (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ {u}) ≤ 2 * L.es.length)
    (hnd' : ((forestItems roots').map SHItem.val).Nodup)
    (hent_prop' : ∀ p ∈ forestEntries roots', ∃ e' : Fin L.es.length, p.1.val = e'.val ∧
      p.1.origKey = (L.es[e'.val]'e'.isLt).weight ∧ p.1.origKey ≤ p.2 ∧ edgeState0 e'.val = 0 ∧
      ((L.es[e'.val]'e'.isLt).u ∈ ({u} : Finset (Fin n)) ∨
       (L.es[e'.val]'e'.isLt).v ∈ ({u} : Finset (Fin n))))
    (hcont_cov' : cont0 ≠ 0 → ∀ e' : Fin L.es.length, edgeState0 e'.val = 0 →
      ((L.es[e'.val]'e'.isLt).u ∈ ({u} : Finset (Fin n)) ↔
        (L.es[e'.val]'e'.isLt).v ∉ ({u} : Finset (Fin n))) →
      ∃ p ∈ forestEntries roots', p.1.val = e'.val)
    (hempty_stop' : cont0 = 0 → 1 < L.maxsize → ∀ e' : Fin L.es.length,
      edgeState0 e'.val = 0 → ¬((L.es[e'.val]'e'.isLt).u ∈ ({u} : Finset (Fin n)) ↔
        (L.es[e'.val]'e'.isLt).v ∉ ({u} : Finset (Fin n))))
    (hcont_size' : cont0 ≠ 0 → 1 < L.maxsize) :
    ∃ W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
        ⟨cont0, 0, 1, tLen0, h'⟩ s',
      W.roots = roots' ∧ W.D.treeVerts W.D.numSteps = {u} := by
  let D₀ : DynamicDJPTree n := ⟨0, u, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have hD0_verts : D₀.treeVerts D₀.numSteps = {u} := by
    simp [D₀, DynamicDJPTree.treeVerts, djpVerts]
  refine ⟨{
    roots := roots', created := created', D := D₀, treeIndexed := [], hfr := hs'_fr,
    hmod := fun x hx => (hs'_mod x hx).imp id .inl,
    hib := hh'.1, hnb := hh'.2.1, hrt := hh'.2.2.1, hic_ge := hh'.2.2.2,
    hic_le := hsh'.ic_max, hsh := hsh', hroot := rfl, hsize := rfl, hsize_le := L.hmax_pos,
    htlen := rfl,
    htlen_le := htLen_dead.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)),
    htlen_dead := by simpa [D₀] using htLen_dead,
    htree_len := rfl, htree_w := rfl, htree_src := fun _ h => (by cases h),
    htree_mem := fun _ hi => (by simp at hi),
    hverts_mem := fun k hk => by
      obtain ⟨_, k', hk', hmem_u, _⟩ := hincur_in' u (Finset.mem_singleton_self u)
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ k' = 0 := ⟨Nat.lt_one_iff.mp hk, Nat.lt_one_iff.mp hk'⟩
      simpa only [djpVertsList, D₀, List.getElem_cons_zero] using hmem_u,
    hincur_in := hD0_verts ▸ hincur_in', hincur_out := hD0_verts ▸ hincur_out',
    hstop_dead := fun x hx hdx =>
      absurd (Finset.mem_singleton.mp (hD0_verts ▸ hx) ▸ hu_alive) hdx,
    hhit_prev := fun h => absurd rfl h,
    hno_hit := fun _ x hx => Finset.mem_singleton.mp (hD0_verts ▸ hx) ▸ hu_alive,
    hcap_rem := hD0_verts ▸ hcap_rem', hnd_edge := hnd',
    hent_prop := hD0_verts ▸ hent_prop', hcont_cov := hD0_verts ▸ hcont_cov',
    hcut_cov := fun _ _ _ ⟨s, _⟩ => Fin.elim0 s, hwpop_fut := fun s => Fin.elim0 s,
    hempty_stop := fun hc _ => hD0_verts ▸ hempty_stop' hc,
    hcont_size := hcont_size' }, rfl, hD0_verts⟩

end WitnessVars

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
