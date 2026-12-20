/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.Layout
import CslibFrontier.Foundations.Data.List.Subperm

/-!
# Fredman–Tarjan Tree-Growth and Cut-Extraction Invariants

Pure invariant structures and graph/partition transition lemmas for bounded-heap DJP tree growth
in `DenseCase`: `growMod`, `FTGrowInv`, `FTPostScan`, and cut-step extraction
(`ftExtract_cutStep`, `ftExtract_grow_cutInv`, `ftExtract_grow_conn`).

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.growMod`: memory footprint modified
  during a single DJP tree-growth loop.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTGrowInv`: inner DJP tree-growth loop
  invariant.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTPostScan`: invariant right after
  scanning a tree vertex, before stopping or extracting the minimum cut edge.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.ftExtract_cutStep`
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTGrowInv.toPostScan`
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTPostScan.toGrowInv_stop`
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTPostScan.toGrowInv_merge`
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase.FTPostScan.toGrowInv_advance`
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.PriorityQueue Cslib.DataStructure.PriorityQueue.FibonacciHeap
open Cslib.DataStructure.PriorityQueue.FibonacciHeap.Native
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.WordRAM.MinimumSpanningForest
open Cslib.Query.MinimumSpanningForest
open Cslib.ForMathlib.List (subperm_map)

/-! ## Edge-Partition Closure and Disjointness Lemmas -/

private theorem edgePartition_mem_iff_of_closed {n : ℕ} (L : List (WeightedEdge n ℕ))
    (A : Finset (Fin n)) (hclosed : ∀ f ∈ L, f.u ∈ A ↔ f.v ∈ A)
    {x y : Fin n} (hrel : (edgePartition L).rel x y = true) : x ∈ A ↔ y ∈ A := by
  rw [rel_edgePartition_iff_eqvGen] at hrel
  exact iff_of_eq <| congrArg
    (Quot.lift (· ∈ A) fun _ _ ⟨f, hf, hu, hv⟩ => propext (hu ▸ hv ▸ hclosed f hf))
    (Quot.eqvGen_sound hrel)

private theorem edgePartition_append_bridge {n : ℕ} (selW : List (WeightedEdge n ℕ))
    (A : Finset (Fin n)) (e : WeightedEdge n ℕ) (y : Fin n)
    (hA_conn : ∀ x ∈ A, ∀ z ∈ A, (edgePartition selW).rel x z = true)
    (hend : (e.u ∈ A ∧ e.v = y) ∨ (e.v ∈ A ∧ e.u = y)) :
    (∀ a b, (edgePartition selW).rel a b = true →
      (edgePartition (selW ++ [e])).rel a b = true) ∧
    (∀ z ∈ A, (edgePartition (selW ++ [e])).rel z y = true) := by
  refine ⟨fun a b hab => (edgePartition_append_single_rel selW e a b).mpr (Or.inl hab),
    fun z hz => (edgePartition_append_single_rel selW e z y).mpr ?_⟩
  rcases hend with ⟨hu, hev⟩ | ⟨hv, heu⟩
  · exact Or.inr (Or.inl ⟨hA_conn z hz e.u hu, by rw [hev]; exact (edgePartition selW).refl y⟩)
  · exact Or.inr (Or.inr ⟨hA_conn z hz e.v hv, by rw [heu]; exact (edgePartition selW).refl y⟩)

/-- Connectivity preservation in `trSet ∪ {yf}` after appending bridging edge `e`. -/
theorem ftExtract_grow_conn {n : ℕ} (F : List (WeightedEdge n ℕ))
    (A : Finset (Fin n)) (e : WeightedEdge n ℕ) (yf : Fin n)
    (hA_conn : ∀ x' ∈ A, ∀ y' ∈ A, (edgePartition F).rel x' y' = true)
    (hend : (e.u ∈ A ∧ e.v = yf) ∨ (e.v ∈ A ∧ e.u = yf)) :
    ∀ x' ∈ insert yf A, ∀ y' ∈ insert yf A,
      (edgePartition (F ++ [e])).rel x' y' = true := by
  obtain ⟨hsub_rel, he_conn⟩ := edgePartition_append_bridge F A e yf hA_conn hend
  intro x' hx' y' hy'
  rw [Finset.mem_insert] at hx' hy'
  rcases hx' with rfl | hx_old <;> rcases hy' with rfl | hy_old
  · exact (edgePartition (F ++ [e])).refl _
  · exact (edgePartition (F ++ [e])).symm (he_conn y' hy_old)
  · exact he_conn x' hx_old
  · exact hsub_rel x' y' (hA_conn x' hx_old y' hy_old)

/-- Left-projection of `edgePartition (F ++ G)` across disjoint vertex sets `V` and `A`. -/
theorem eqvGen_append_disjoint_left {n : ℕ} (F G : List (WeightedEdge n ℕ))
    (V A : Finset (Fin n)) (hdisj : Disjoint V A)
    (hF : ∀ e ∈ F, e.u ∈ V ∧ e.v ∈ V) (hG : ∀ e ∈ G, e.u ∈ A ∧ e.v ∈ A)
    {u : Fin n} (hu : u ∈ V) {v : Fin n}
    (hrel : (edgePartition (F ++ G)).rel u v = true) :
    v ∈ V ∧ (edgePartition F).rel u v = true := by
  rw [rel_edgePartition_iff_eqvGen] at hrel
  have hgen : ∀ a b, Relation.EqvGen (fun x y => ∃ e ∈ F ++ G, x = e.u ∧ y = e.v) a b →
      (a ∈ V → b ∈ V ∧ (edgePartition F).rel a b = true) ∧
      (b ∈ V → a ∈ V ∧ (edgePartition F).rel b a = true) := by
    intro a b hab
    induction hab with
    | refl x =>
      exact ⟨fun hx => ⟨hx, (edgePartition F).refl x⟩, fun hx => ⟨hx, (edgePartition F).refl x⟩⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨fun hx =>
          let ⟨hy, h1⟩ := ih1.1 hx
          let ⟨hz, h2⟩ := ih2.1 hy
          ⟨hz, (edgePartition F).trans h1 h2⟩,
        fun hz =>
          let ⟨hy, h2⟩ := ih2.2 hz
          let ⟨hx, h1⟩ := ih1.2 hy
          ⟨hx, (edgePartition F).trans h2 h1⟩⟩
    | rel _ _ hxy =>
      obtain ⟨e, he, rfl, rfl⟩ := hxy
      rw [List.mem_append] at he
      rcases he with heF | heG
      · have ⟨huV, hvV⟩ := hF e heF
        have hrelF : (edgePartition F).rel e.u e.v = true :=
          (rel_edgePartition_iff_eqvGen F e.u e.v).mpr (.rel e.u e.v ⟨e, heF, rfl, rfl⟩)
        exact ⟨fun _ => ⟨hvV, hrelF⟩, fun _ => ⟨huV, (edgePartition F).symm hrelF⟩⟩
      · have ⟨huA, _⟩ := hG e heG
        exact ⟨fun hx => absurd hx (Finset.disjoint_right.mp hdisj huA),
          fun hy => absurd hy (Finset.disjoint_right.mp hdisj (hG e heG).2)⟩
  exact (hgen u v hrel).1 hu

/-- Undirected endpoint characterization of `edgePartition (L ++ [e])`. -/
theorem edgePartition_append_undir {n : ℕ} (L : List (WeightedEdge n ℕ))
    (e : WeightedEdge n ℕ) {u v : Fin n} (hend : (e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v))
    (a b : Fin n) :
    (edgePartition (L ++ [e])).rel a b = true ↔
      (edgePartition L).rel a b = true ∨
      ((edgePartition L).rel a u = true ∧ (edgePartition L).rel v b = true) ∨
      ((edgePartition L).rel a v = true ∧ (edgePartition L).rel u b = true) := by
  rw [edgePartition_append_single_rel]
  rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- Vertices in disjoint vertex sets `V` and `A` remain disconnected under `F ++ G`. -/
theorem edgePartition_append_disjoint_false {n : ℕ} (F G : List (WeightedEdge n ℕ))
    (V A : Finset (Fin n)) (hdisj : Disjoint V A)
    (hF : ∀ e ∈ F, e.u ∈ V ∧ e.v ∈ V) (hG : ∀ e ∈ G, e.u ∈ A ∧ e.v ∈ A)
    {u v : Fin n} (hu : u ∈ V) (hv : v ∈ A) :
    (edgePartition (F ++ G)).rel u v = false ∧ (edgePartition (F ++ G)).rel v u = false := by
  have h : (edgePartition (F ++ G)).rel u v = false := Bool.eq_false_iff.mpr fun hr =>
    Finset.disjoint_right.mp hdisj hv (eqvGen_append_disjoint_left F G V A hdisj hF hG hu hr).1
  exact ⟨h, Bool.eq_false_iff.mpr fun hr => Bool.eq_false_iff.mp h ((edgePartition _).symm hr)⟩

/-! ## `growMod`, `FTGrowInv`, and Potential Drop -/

/-- Memory addresses modified during DJP tree growth for root `t`. -/
@[expose] def growMod (ctx : FTCtx) (n selLen0 sel0Len : ℕ) (a : ℕ) : Prop :=
  a ∈ footprint n ctx.fhBase ∨
  (ctx.auxBase ≤ a ∧ a < ctx.auxBase + 2 * n) ∨
  (ctx.auxBase + 4 * n ≤ a ∧ a < ctx.auxBase + 5 * n) ∨
  (ctx.selBufBase + selLen0 + sel0Len ≤ a ∧ a < ctx.selBufBase + selLen0 + n)

/-- Every address modified by `ftScanVertex` lies in `growMod`. -/
theorem scanMod_imp_growMod {ctx : FTCtx} {n selLen0 sel0Len a : ℕ}
    (h : scanMod ctx n a) : growMod ctx n selLen0 sel0Len a := by
  rcases h with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨by omega, h2.2⟩)
  · exact Or.inr (Or.inr (Or.inl h3))

/-- Transports `FTStatic` across a step modifying only `growMod`. -/
theorem FTStatic.of_growMod {w n K mRef selLen0 sel0Len : ℕ} {ctx : FTCtx}
    {es : List (IndexedEdge n)} {s s' : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s) (hfr : s.frontier ≤ s'.frontier)
    (hmod : ∀ a, ¬growMod ctx n selLen0 sel0Len a → s'.mem a = s.mem a) :
    FTStatic w n K mRef selLen0 ctx es s' :=
  hs.of_workMod hfr fun a hfp haux hsel => hmod a fun hg => by
    rcases hg with h | h | h | h
    · exact hfp h
    · rcases haux with h' | h' <;> omega
    · rcases haux with h' | h' <;> omega
    · rcases hsel with h' | h' <;> omega

/-- CSR offset addresses lie outside `growMod`. -/
theorem FTStatic.off_not_growMod {w n K mRef selLen0 sel0Len a : ℕ} {ctx : FTCtx}
    {es : List (IndexedEdge n)} {s : Memory.State} (hs : FTStatic w n K mRef selLen0 ctx es s)
    (h1 : ctx.offBase ≤ a) (h2 : a < ctx.offBase + n + 1) :
    ¬growMod ctx n selLen0 sel0Len a := by
  simp only [growMod, footprint, Finset.mem_Ico, not_or, not_and]
  have := hs.offLtFh
  have := hs.fhLtAux
  rcases hs.selDisjOff with hd | hd <;> omega

/-- Inner DJP bounded-heap tree-growth invariant relating `FTGrowState` and `Memory.State`. -/
structure FTGrowInv {w n K : ℕ} (hn : Fits w n) (hK : Fits w K)
    (ctx : FTCtx) (es : List (IndexedEdge n)) (t : Fin n)
    (nComp selLen0 : ℕ) (selIdxs0 : List (Fin es.length)) (s₀ : Memory.State)
    (selTree : List (Fin es.length)) (scanned : Finset (Fin n))
    (st : FTGrowState) (s : Memory.State) : Prop where
  /-- Memory frontier is unchanged from tree start `s₀`. -/
  hfr : s.frontier = s₀.frontier
  /-- Memory state remains word-well-formed. -/
  hwf : Memory.WellFormed w s
  /-- Continuation flag is boolean (`0` or `1`). -/
  hgo_bin : st.go = 0 ∨ st.go = 1
  /-- Memory outside `growMod` agrees with `s₀`. -/
  hmod : ∀ a, ¬growMod ctx n selLen0 selIdxs0.length a → s.mem a = s₀.mem a
  /-- Root `t` belongs to the current tree set. -/
  ht_tr : t ∈ trSet ctx.auxBase n t s.mem
  /-- All `tr` entries are `< t`, `= t`, or `= n`. -/
  hbound : ∀ v : Fin n,
    s.mem (ctx.auxBase + v.val) < t.val ∨
    s.mem (ctx.auxBase + v.val) = t.val ∨
    s.mem (ctx.auxBase + v.val) = n
  /-- Every vertex currently in `trSet` was unvisited (`tr = n`) at tree start `s₀`. -/
  htr_new : ∀ v ∈ trSet ctx.auxBase n t s.mem, s₀.mem (ctx.auxBase + v.val) = n
  /-- Every `tr[v]` either equals `s₀` or newly entered tree `t` from `n`. -/
  htr_rel : ∀ v : Fin n, s.mem (ctx.auxBase + v.val) = s₀.mem (ctx.auxBase + v.val) ∨
    (s₀.mem (ctx.auxBase + v.val) = n ∧ s.mem (ctx.auxBase + v.val) = t.val)
  /-- Framed Fibonacci heap invariant holds. -/
  hinv : (framed hn hK ctx.fhBase).inv s
  /-- Touched-stack length fits in `n`. -/
  htl_le : st.touchedLen ≤ n
  /-- Every touched-stack entry is `< n`. -/
  htouched_lt : ∀ i < st.touchedLen, s.mem (ctx.auxBase + 4 * n + i) < n
  /-- Every vertex in the Fibonacci heap appears in the touched stack. -/
  htouched_cov : ∀ v : Fin n, ((framed hn hK ctx.fhBase).abs s v).isSome →
    ∃ i < st.touchedLen, s.mem (ctx.auxBase + 4 * n + i) = v.val
  /-- Recorded selection buffer length matches `selLen0 + (selIdxs0 ++ selTree).length`. -/
  hsel_len : st.selLen = selLen0 + (selIdxs0 ++ selTree).length
  /-- Selected edge + component count invariant across merged/unmerged termination. -/
  hsel_card : (selIdxs0 ++ selTree).length + nComp +
      (if st.go = 0 ∧ st.jn < t.val then 0 else 1) =
    (visitedSet ctx.auxBase n t.val s₀.mem).card + (trSet ctx.auxBase n t s.mem).card
  /-- Accumulated selected edge indices are duplicate-free. -/
  hsel_nd : (selIdxs0 ++ selTree).Nodup
  /-- Prior-tree selected edges lie inside `visitedSet`. -/
  hphase_verts : ∀ idx ∈ selIdxs0,
    es[idx.val].u ∈ visitedSet ctx.auxBase n t.val s₀.mem ∧
    es[idx.val].v ∈ visitedSet ctx.auxBase n t.val s₀.mem
  /-- All selected edges lie inside `visitedSet ∪ trSet`. -/
  hsel_verts : ∀ idx ∈ selIdxs0 ++ selTree,
    es[idx.val].u ∈ visitedSet ctx.auxBase n t.val s₀.mem ∪ trSet ctx.auxBase n t s.mem ∧
    es[idx.val].v ∈ visitedSet ctx.auxBase n t.val s₀.mem ∪ trSet ctx.auxBase n t s.mem
  /-- Selected edges form an acyclic forest. -/
  hacyclic : IsAcyclic (((selIdxs0 ++ selTree).map fun i => es[i.val]).map
    IndexedEdge.toWeighted)
  /-- Selected edges extend to a minimum spanning forest of `es`. -/
  hext : ∃ F_ext : List (WeightedEdge n ℕ),
    IsMinSpanningForest (es.map IndexedEdge.toWeighted)
      ((((selIdxs0 ++ selTree).map fun i => es[i.val]).map
        IndexedEdge.toWeighted) ++ F_ext)
  /-- Newly selected edge ids appear consecutively in `selBuf`. -/
  hsel_buf : ∀ j (hj : j < selTree.length),
    s.mem (ctx.selBufBase + selLen0 + selIdxs0.length + j) = es[selTree[j].val].id
  /-- Branch invariant: continuing (`go = 1`) vs stopped (`go = 0`: closed/heavy or merged). -/
  hgo : if st.go = 1 then
      FTCutInv hn hK ctx es t scanned st.touchedLen s ∧
      ∃ x : Fin n, st.x = x.val ∧ x ∈ trSet ctx.auxBase n t s.mem ∧ x ∉ scanned ∧
        trSet ctx.auxBase n t s.mem = insert x scanned ∧
        (∀ idx ∈ selTree,
          es[idx.val].u ∈ trSet ctx.auxBase n t s.mem ∧
          es[idx.val].v ∈ trSet ctx.auxBase n t s.mem) ∧
        (∀ x' ∈ trSet ctx.auxBase n t s.mem, ∀ y' ∈ trSet ctx.auxBase n t s.mem,
          (edgePartition (((selIdxs0 ++ selTree).map fun i => es[i.val]).map
            IndexedEdge.toWeighted)).rel x' y' = true)
    else
      scanned = trSet ctx.auxBase n t s.mem ∧
      ((st.jn = n ∧
        (∀ idx ∈ selTree,
          es[idx.val].u ∈ trSet ctx.auxBase n t s.mem ∧
          es[idx.val].v ∈ trSet ctx.auxBase n t s.mem) ∧
        (∀ x' ∈ trSet ctx.auxBase n t s.mem, ∀ y' ∈ trSet ctx.auxBase n t s.mem,
          (edgePartition (((selIdxs0 ++ selTree).map fun i => es[i.val]).map
            IndexedEdge.toWeighted)).rel x' y' = true) ∧
        ((∀ e ∈ es, (e.u ∈ trSet ctx.auxBase n t s.mem ↔ e.v ∈ trSet ctx.auxBase n t s.mem)) ∨
          ∃ Z : Finset (Fin n), ctx.thresh + 1 ≤ Z.card ∧
            ∀ z ∈ Z, z ∉ trSet ctx.auxBase n t s.mem ∧
              ∃ e ∈ es,
                (e.u ∈ trSet ctx.auxBase n t s.mem ∧ e.v = z) ∨
                (e.v ∈ trSet ctx.auxBase n t s.mem ∧ e.u = z))) ∨
       (st.jn < t.val ∧ selTree ≠ [] ∧
        ∃ eIdx : Fin es.length, selTree.getLast? = some eIdx ∧
          (∀ idx ∈ selTree.dropLast,
            es[idx.val].u ∈ trSet ctx.auxBase n t s.mem ∧
            es[idx.val].v ∈ trSet ctx.auxBase n t s.mem) ∧
          (∀ x' ∈ trSet ctx.auxBase n t s.mem, ∀ y' ∈ trSet ctx.auxBase n t s.mem,
            (edgePartition (((selIdxs0 ++ selTree.dropLast).map fun i => es[i.val]).map
              IndexedEdge.toWeighted)).rel x' y' = true) ∧
          ∃ y : Fin n, ∃ u : Fin n, u ∈ trSet ctx.auxBase n t s.mem ∧
            s₀.mem (ctx.auxBase + y.val) = st.jn ∧
            ((es[eIdx.val].u = u ∧ es[eIdx.val].v = y) ∨
              (es[eIdx.val].v = u ∧ es[eIdx.val].u = y))))

/-- Vertex potential drop across scanning vertex `x` during tree growth. -/
theorem grow_vertexSum_step_le {n mRef : ℕ} {ctx : FTCtx} {t x : Fin n}
    {st st' : FTGrowState} {m m' : ℕ → ℕ}
    (hoff : ∀ v : Fin n,
      m' (ctx.offBase + v.val) = m (ctx.offBase + v.val) ∧
      m' (ctx.offBase + v.val + 1) = m (ctx.offBase + v.val + 1))
    (hx_before : m (ctx.auxBase + x.val) = t.val ∧ st.go = 1 ∧ x.val = st.x)
    (hx_after : m' (ctx.auxBase + x.val) = t.val ∧ ¬(st'.go = 1 ∧ x.val = st'.x))
    (hother : ∀ v : Fin n, v ≠ x → m (ctx.auxBase + v.val) = t.val →
      m' (ctx.auxBase + v.val) = t.val ∧ ¬(st'.go = 1 ∧ v.val = st'.x)) :
    (∑ v : Fin n,
      if m' (ctx.auxBase + v.val) = t.val ∧ ¬(st'.go = 1 ∧ v.val = st'.x) then 0
      else vertexPot ctx n mRef v m') + vertexPot ctx n mRef x m ≤
    ∑ v : Fin n,
      if m (ctx.auxBase + v.val) = t.val ∧ ¬(st.go = 1 ∧ v.val = st.x) then 0
      else vertexPot ctx n mRef v m := by
  let f' (v : Fin n) : ℕ :=
    if m' (ctx.auxBase + v.val) = t.val ∧ ¬(st'.go = 1 ∧ v.val = st'.x) then 0
    else vertexPot ctx n mRef v m'
  let f (v : Fin n) : ℕ :=
    if m (ctx.auxBase + v.val) = t.val ∧ ¬(st.go = 1 ∧ v.val = st.x) then 0
    else vertexPot ctx n mRef v m
  have hsum_x' : ∑ v : Fin n, f' v = f' x + ∑ v ∈ Finset.univ.erase x, f' v :=
    (Finset.add_sum_erase Finset.univ f' (Finset.mem_univ x)).symm
  have hsum_x : ∑ v : Fin n, f v = f x + ∑ v ∈ Finset.univ.erase x, f v :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)).symm
  have hfx' : f' x = 0 := ite_eq_left hx_after
  have hfx : f x = vertexPot ctx n mRef x m := by
    dsimp only [f]
    rw [ite_eq_right]
    intro h
    exact h.2 ⟨hx_before.2.1, hx_before.2.2⟩
  have hrest : ∑ v ∈ Finset.univ.erase x, f' v ≤ ∑ v ∈ Finset.univ.erase x, f v := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hne : v ≠ x := (Finset.mem_erase.mp hv).1
    have hvp : vertexPot ctx n mRef v m' = vertexPot ctx n mRef v m := by
      simp only [vertexPot_eq, (hoff v).1, (hoff v).2]
    dsimp only [f', f]
    split_ifs with h1 h2 h2
    · omega
    · omega
    · exact absurd (hother v hne h2.1) h1
    · rw [hvp]
  change ∑ v : Fin n, f' v + vertexPot ctx n mRef x m ≤ ∑ v : Fin n, f v
  rw [hsum_x', hsum_x, hfx', hfx, Nat.zero_add]
  omega

/-! ## Cut Extraction and Post-Scan Transitions -/

/-- Cut-step extension of selected acyclic MSF edges when extracting min edge `eIdx`. -/
theorem ftExtract_cutStep {w n K : ℕ} {hn : Fits w n} {hK : Fits w K}
    {ctx : FTCtx} {es : List (IndexedEdge n)} {t yf : Fin n} {eIdx : Fin es.length}
    {selIdxs0 selTree : List (Fin es.length)} {s₀ s : Memory.State} {tl ky : ℕ}
    (ht_tr : t ∈ trSet ctx.auxBase n t s.mem)
    (hy_not_tr : yf ∉ trSet ctx.auxBase n t s.mem)
    (htr_new : ∀ v ∈ trSet ctx.auxBase n t s.mem, s₀.mem (ctx.auxBase + v.val) = n)
    (heIdx_wt : es[eIdx.val].weight = ky)
    (heIdx_end : (es[eIdx.val].u ∈ trSet ctx.auxBase n t s.mem ∧ es[eIdx.val].v = yf) ∨
      (es[eIdx.val].v ∈ trSet ctx.auxBase n t s.mem ∧ es[eIdx.val].u = yf))
    (hmin_ex : ∀ z : Fin n, ∀ kz, (framed hn hK ctx.fhBase).abs s z = some kz →
      ky < kz ∨ (ky = kz ∧ yf.val ≤ z.val))
    (hcut : FTCutInv hn hK ctx es t (trSet ctx.auxBase n t s.mem) tl s)
    (hsel_nd : (selIdxs0 ++ selTree).Nodup)
    (hphase_verts : ∀ idx ∈ selIdxs0,
      es[idx.val].u ∈ visitedSet ctx.auxBase n t.val s₀.mem ∧
      es[idx.val].v ∈ visitedSet ctx.auxBase n t.val s₀.mem)
    (hsel_tree_verts : ∀ idx ∈ selTree,
      es[idx.val].u ∈ trSet ctx.auxBase n t s.mem ∧ es[idx.val].v ∈ trSet ctx.auxBase n t s.mem)
    (htr_conn : ∀ x' ∈ trSet ctx.auxBase n t s.mem, ∀ y' ∈ trSet ctx.auxBase n t s.mem,
      (edgePartition (((selIdxs0 ++ selTree).map fun i => es[i.val]).map
        IndexedEdge.toWeighted)).rel x' y' = true)
    (hacyclic : IsAcyclic (((selIdxs0 ++ selTree).map fun i => es[i.val]).map
      IndexedEdge.toWeighted))
    (hext : ∃ F_ext : List (WeightedEdge n ℕ),
      IsMinSpanningForest (es.map IndexedEdge.toWeighted)
        ((((selIdxs0 ++ selTree).map fun i => es[i.val]).map
          IndexedEdge.toWeighted) ++ F_ext)) :
    (selIdxs0 ++ (selTree ++ [eIdx])).Nodup ∧
    IsAcyclic (((selIdxs0 ++ (selTree ++ [eIdx])).map fun i => es[i.val]).map
      IndexedEdge.toWeighted) ∧
    ∃ F_ext : List (WeightedEdge n ℕ),
      IsMinSpanningForest (es.map IndexedEdge.toWeighted)
        ((((selIdxs0 ++ (selTree ++ [eIdx])).map fun i => es[i.val]).map
          IndexedEdge.toWeighted) ++ F_ext) := by
  set A := trSet ctx.auxBase n t s.mem
  set e0 := es[eIdx.val]
  have hdisj_vt : Disjoint (visitedSet ctx.auxBase n t.val s₀.mem) A :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rw [mem_visitedSet] at hv1
      have := htr_new v hv2
      omega
  let selW := ((selIdxs0 ++ selTree).map fun i => es[i.val]).map IndexedEdge.toWeighted
  have hsub_es : selW.Subperm (es.map IndexedEdge.toWeighted) :=
    subperm_map IndexedEdge.toWeighted (selIdxs_subperm_es hsel_nd)
  have hA_comp : ∀ x' ∈ A, ∀ z : Fin n, (edgePartition selW).rel x' z = true ↔ z ∈ A := by
    intro x' hx' z
    refine ⟨fun hrel => ?_, htr_conn x' hx' z⟩
    have hcl : ∀ f ∈ selW, f.u ∈ A ↔ f.v ∈ A := by
      intro f hf
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hf
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he'
      rcases List.mem_append.mp hidx with h0 | htr
      · exact iff_of_false (Finset.disjoint_left.mp hdisj_vt (hphase_verts idx h0).1)
          (Finset.disjoint_left.mp hdisj_vt (hphase_verts idx h0).2)
      · exact iff_of_true (hsel_tree_verts idx htr).1 (hsel_tree_verts idx htr).2
    exact (edgePartition_mem_iff_of_closed selW _ hcl hrel).mp hx'
  have hcut_e : e0.toWeighted.u ∈ A ↔ e0.toWeighted.v ∉ A := by
    rcases heIdx_end with ⟨hu, hev⟩ | ⟨hv, heu⟩
    · exact iff_of_true hu (by change e0.v ∉ A; rw [hev]; exact hy_not_tr)
    · exact iff_of_false (by change e0.u ∉ A; rw [heu]; exact hy_not_tr) (not_not.mpr hv)
  have hmin_e : ∀ f ∈ es.map IndexedEdge.toWeighted,
      (f.u ∈ A ↔ f.v ∉ A) → e0.toWeighted.weight ≤ f.weight := by
    intro f hf hcross
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    have of_cov : ∀ {z : Fin n} {kz : ℕ}, (framed hn hK ctx.fhBase).abs s z = some kz →
        kz ≤ f₀.weight → e0.toWeighted.weight ≤ f₀.toWeighted.weight := fun {z kz} hkz hle => by
      change e0.weight ≤ f₀.weight
      rw [heIdx_wt]
      exact (hmin_ex z kz hkz).elim (fun h => h.le.trans hle) (fun h => h.1 ▸ hle)
    by_cases hfu : f₀.u ∈ A
    · obtain ⟨kz, hkz, hle⟩ := (hcut.hscanned_cov f₀.u hfu f₀ hf₀).1 ⟨rfl, hcross.mp hfu⟩
      exact of_cov hkz hle
    · have hfv : f₀.v ∈ A := by_contra fun hc => hfu (hcross.mpr hc)
      obtain ⟨kz, hkz, hle⟩ := (hcut.hscanned_cov f₀.v hfv f₀ hf₀).2 ⟨rfl, hfu⟩
      exact of_cov hkz hle
  have hcs := exists_extend_isMinSpanningForest_cutStep (es.map IndexedEdge.toWeighted) selW
    hsub_es hacyclic hext A ⟨t, ht_tr⟩ hA_comp e0.toWeighted
    (List.mem_map.mpr ⟨_, List.getElem_mem eIdx.isLt, rfl⟩) hcut_e hmin_e
  have heIdx_fresh : eIdx ∉ selIdxs0 ++ selTree := by
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h0 | htr
    · have h0u := (hphase_verts eIdx h0).1
      have h0v := (hphase_verts eIdx h0).2
      rcases heIdx_end with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact Finset.disjoint_left.mp hdisj_vt h0u hu
      · exact Finset.disjoint_left.mp hdisj_vt h0v hv
    · have htu := (hsel_tree_verts eIdx htr).1
      have htv := (hsel_tree_verts eIdx htr).2
      rcases heIdx_end with ⟨_, hev⟩ | ⟨_, heu⟩
      · exact hy_not_tr (hev ▸ htv)
      · exact hy_not_tr (heu ▸ htu)
  have hnd' : (selIdxs0 ++ (selTree ++ [eIdx])).Nodup := by
    rw [← List.append_assoc, List.nodup_append]
    refine ⟨hsel_nd, List.nodup_singleton _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    intro h
    subst h
    exact heIdx_fresh ha
  refine ⟨hnd', ?_, ?_⟩
  · simpa only [selW, ← List.append_assoc, List.map_append, List.map_singleton] using hcs.2.1
  · simpa only [selW, ← List.append_assoc, List.map_append, List.map_singleton] using hcs.2.2

/-- Preserve `selBuf` invariants when appending a newly selected edge id. -/
theorem ftExtract_sel_buf_eq {n : ℕ} {ctx : FTCtx} {es : List (IndexedEdge n)}
    {selIdxs0 selTree : List (Fin es.length)} {eIdx : Fin es.length}
    {selLen0 selLen : ℕ} {s s' : Memory.State}
    (hsel_len : selLen = selLen0 + (selIdxs0 ++ selTree).length)
    (hsel_buf : ∀ j (hj : j < selTree.length),
      s.mem (ctx.selBufBase + selLen0 + selIdxs0.length + j) = es[selTree[j].val].id)
    (hnew : s'.mem (ctx.selBufBase + selLen) = es[eIdx.val].id)
    (hother : ∀ j < selTree.length,
      s'.mem (ctx.selBufBase + selLen0 + selIdxs0.length + j) =
        s.mem (ctx.selBufBase + selLen0 + selIdxs0.length + j)) :
    ∀ j (hj : j < (selTree ++ [eIdx]).length),
      s'.mem (ctx.selBufBase + selLen0 + selIdxs0.length + j) =
        es[(selTree ++ [eIdx])[j].val].id := by
  intro j hj
  by_cases hjl : j < selTree.length
  · rw [hother j hjl, hsel_buf j hjl]
    simp only [List.getElem_append_left hjl]
  · have hj_eq : j = selTree.length := by
      simp at hj
      omega
    subst hj_eq
    have heq_addr : ctx.selBufBase + selLen0 + selIdxs0.length + selTree.length =
        ctx.selBufBase + selLen := by
      rw [hsel_len, List.length_append]
      omega
    rw [heq_addr, hnew]
    simp

/-- Preserve `FTCutInv` when extracting `yf` and inserting it into `trSet`. -/
theorem ftExtract_grow_cutInv {w n K tl : ℕ} {hn : Fits w n} {hK : Fits w K}
    {ctx : FTCtx} {es : List (IndexedEdge n)} {t yf : Fin n}
    {s s₃ : Memory.State}
    (hinv₃ : (framed hn hK ctx.fhBase).inv s₃)
    (habs₃ : (framed hn hK ctx.fhBase).abs s₃ =
      Function.update ((framed hn hK ctx.fhBase).abs s) yf none)
    (hcut : FTCutInv hn hK ctx es t (trSet ctx.auxBase n t s.mem) tl s)
    (htr_s3_v : ∀ v : Fin n, v ≠ yf → s₃.mem (ctx.auxBase + v.val) = s.mem (ctx.auxBase + v.val))
    (htr_set_s3 : trSet ctx.auxBase n t s₃.mem = insert yf (trSet ctx.auxBase n t s.mem))
    (htch_s3 : ∀ i < tl, s₃.mem (ctx.auxBase + 4 * n + i) = s.mem (ctx.auxBase + 4 * n + i))
    (hbest_s3 : ∀ v : Fin n, v ≠ yf →
      s₃.mem (ctx.auxBase + n + v.val) = s.mem (ctx.auxBase + n + v.val)) :
    FTCutInv hn hK ctx es t (trSet ctx.auxBase n t s.mem) tl s₃ := by
  have hnd_t : (touchedList ctx.auxBase n tl s₃.mem).Nodup := by
    rw [touchedList_congr htch_s3]
    exact hcut.htouched_nd
  refine ⟨hinv₃, hcut.htl_le,
    fun i hi => by rw [htch_s3 i hi]; exact hcut.htouched_lt i hi, hnd_t,
    fun i hi => by rw [htch_s3 i hi]; exact hcut.htouched_ne_t i hi, fun i hi hv => ?_,
    fun v hv => ?_, fun v kv hkv => ?_, fun u' hu' e he => ?_⟩
  · have hv0 : s.mem (ctx.auxBase + 4 * n + i) < n := by
      rw [← htch_s3 i hi]
      exact hv
    have hmem_v : (⟨_, hv⟩ : Fin n) = ⟨_, hv0⟩ := Fin.ext (htch_s3 i hi)
    by_cases hvy : (⟨_, hv⟩ : Fin n) = yf
    · right
      rw [hvy, htr_set_s3]
      exact Finset.mem_insert_self _ _
    · have hne' : (⟨_, hv0⟩ : Fin n) ≠ yf := fun h => hvy (hmem_v.trans h)
      rw [hmem_v, habs₃, Function.update_of_ne hne', htr_set_s3]
      rcases hcut.htouched_in i hi hv0 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_insert_of_mem h2)
  · rw [habs₃] at hv
    by_cases hvy : v = yf
    · rw [hvy, Function.update_self] at hv
      exact absurd hv (by simp)
    · rw [Function.update_of_ne hvy] at hv
      obtain ⟨i, hi, heq⟩ := hcut.htouched_cov v hv
      exact ⟨i, hi, by rw [htch_s3 i hi, heq]⟩
  · rw [habs₃] at hkv
    by_cases hvy : v = yf
    · rw [hvy, Function.update_self] at hkv
      exact absurd hkv (by simp)
    · rw [Function.update_of_ne hvy] at hkv
      obtain ⟨hne, e0, he0_b, he0_w, he0_e⟩ := hcut.hheap_cut v kv hkv
      refine ⟨by rw [htr_s3_v v hvy]; exact hne, ⟨e0, ?_, he0_w, ?_⟩⟩
      · rw [hbest_s3 v hvy]
        exact he0_b
      · rw [htr_set_s3]
        rcases he0_e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;>
          exact ⟨Finset.mem_insert_of_mem h1, h2⟩
  · obtain ⟨hL, hR⟩ := hcut.hscanned_cov u' hu' e he
    have lift_end : ∀ {z : Fin n} {P : Prop},
        (P ∧ z ∉ trSet ctx.auxBase n t s.mem →
          ∃ kz, (framed hn hK ctx.fhBase).abs s z = some kz ∧ kz ≤ e.weight) →
        P ∧ z ∉ trSet ctx.auxBase n t s₃.mem →
        ∃ kz, (framed hn hK ctx.fhBase).abs s₃ z = some kz ∧ kz ≤ e.weight := by
      intro z P h ⟨h1, h2⟩
      rw [htr_set_s3, Finset.mem_insert, not_or] at h2
      obtain ⟨kz, hkz, hle⟩ := h ⟨h1, h2.2⟩
      exact ⟨kz, (congrFun habs₃ z).trans ((Function.update_of_ne h2.1 _ _).trans hkz), hle⟩
    exact ⟨lift_end hL, lift_end hR⟩

/-- Tree-growth invariant right after scanning the current tree's newest vertex: every vertex in
`trSet` is covered by `FTCutInv`, ready either to stop or to extract the minimum cut edge. -/
structure FTPostScan {w n K : ℕ} (hn : Fits w n) (hK : Fits w K)
    (ctx : FTCtx) (es : List (IndexedEdge n)) (t : Fin n)
    (nComp selLen0 selLen tl : ℕ) (selIdxs0 selTree : List (Fin es.length))
    (s₀ s : Memory.State) : Prop where
  /-- Memory frontier agrees with tree start `s₀`. -/
  hfr : s.frontier = s₀.frontier
  /-- Memory state remains word-well-formed. -/
  hwf : Memory.WellFormed w s
  /-- Memory outside `growMod` agrees with `s₀`. -/
  hmod : ∀ a, ¬growMod ctx n selLen0 selIdxs0.length a → s.mem a = s₀.mem a
  /-- Root `t` belongs to `trSet`. -/
  ht_tr : t ∈ trSet ctx.auxBase n t s.mem
  /-- Every `tr[v]` is `< t`, `= t`, or `= n`. -/
  hbound : ∀ v : Fin n, s.mem (ctx.auxBase + v.val) < t.val ∨
    s.mem (ctx.auxBase + v.val) = t.val ∨ s.mem (ctx.auxBase + v.val) = n
  /-- Every vertex in `trSet` was unvisited at `s₀`. -/
  htr_new : ∀ v ∈ trSet ctx.auxBase n t s.mem, s₀.mem (ctx.auxBase + v.val) = n
  /-- Every `tr[v]` either matches `s₀` or newly entered tree `t` from `n`. -/
  htr_rel : ∀ v : Fin n, s.mem (ctx.auxBase + v.val) = s₀.mem (ctx.auxBase + v.val) ∨
    (s₀.mem (ctx.auxBase + v.val) = n ∧ s.mem (ctx.auxBase + v.val) = t.val)
  /-- Cut invariant covers every vertex currently in `trSet`. -/
  hcut : FTCutInv hn hK ctx es t (trSet ctx.auxBase n t s.mem) tl s
  /-- Recorded selection length equals `selLen0 + (selIdxs0 ++ selTree).length`. -/
  hsel_len : selLen = selLen0 + (selIdxs0 ++ selTree).length
  /-- Euler relation for active tree before termination. -/
  hsel_card : (selIdxs0 ++ selTree).length + nComp + 1 =
    (visitedSet ctx.auxBase n t.val s₀.mem).card + (trSet ctx.auxBase n t s.mem).card
  /-- Accumulated selected edge indices are duplicate-free. -/
  hsel_nd : (selIdxs0 ++ selTree).Nodup
  /-- Prior-tree selected edges lie inside `visitedSet`. -/
  hphase_verts : ∀ idx ∈ selIdxs0,
    es[idx.val].u ∈ visitedSet ctx.auxBase n t.val s₀.mem ∧
    es[idx.val].v ∈ visitedSet ctx.auxBase n t.val s₀.mem
  /-- Current-tree selected edges lie inside `trSet`. -/
  hsel_tree_verts : ∀ idx ∈ selTree,
    es[idx.val].u ∈ trSet ctx.auxBase n t s.mem ∧ es[idx.val].v ∈ trSet ctx.auxBase n t s.mem
  /-- Current tree `trSet` is connected by `selIdxs0 ++ selTree`. -/
  htr_conn : ∀ x' ∈ trSet ctx.auxBase n t s.mem, ∀ y' ∈ trSet ctx.auxBase n t s.mem,
    (edgePartition (((selIdxs0 ++ selTree).map fun i => es[i.val]).map
      IndexedEdge.toWeighted)).rel x' y' = true
  /-- Accumulated selected edges are acyclic. -/
  hacyclic : IsAcyclic (((selIdxs0 ++ selTree).map fun i => es[i.val]).map
    IndexedEdge.toWeighted)
  /-- Accumulated selected edges extend to an MSF of `es`. -/
  hext : ∃ F_ext : List (WeightedEdge n ℕ),
    IsMinSpanningForest (es.map IndexedEdge.toWeighted)
      ((((selIdxs0 ++ selTree).map fun i => es[i.val]).map IndexedEdge.toWeighted) ++ F_ext)
  /-- Newly selected edge ids appear consecutively in `selBuf`. -/
  hsel_buf : ∀ j (hj : j < selTree.length),
    s.mem (ctx.selBufBase + selLen0 + selIdxs0.length + j) = es[selTree[j].val].id

/-- All edges in `selIdxs0 ++ selTree` have endpoints in `visitedSet ∪ trSet`. -/
theorem FTPostScan.hsel_verts {w n K nComp selLen0 selLen tl : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t : Fin n}
    {selIdxs0 selTree : List (Fin es.length)} {s₀ s : Memory.State}
    (hp : FTPostScan hn hK ctx es t nComp selLen0 selLen tl selIdxs0 selTree s₀ s) :
    ∀ idx ∈ selIdxs0 ++ selTree,
      es[idx.val].u ∈ visitedSet ctx.auxBase n t.val s₀.mem ∪ trSet ctx.auxBase n t s.mem ∧
      es[idx.val].v ∈ visitedSet ctx.auxBase n t.val s₀.mem ∪ trSet ctx.auxBase n t s.mem :=
  fun idx hidx => (List.mem_append.mp hidx).elim
    (fun h => (hp.hphase_verts idx h).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
    fun h => (hp.hsel_tree_verts idx h).imp (Finset.mem_union_right _) (Finset.mem_union_right _)

/-- Selection-buffer index bounds from acyclicity of `selIdxs0 ++ selTree`. -/
theorem FTPostScan.selLen_bounds {w n K nComp selLen0 selLen tl : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t : Fin n}
    {selIdxs0 selTree : List (Fin es.length)} {s₀ s : Memory.State}
    (hp : FTPostScan hn hK ctx es t nComp selLen0 selLen tl selIdxs0 selTree s₀ s) :
    selLen0 + selIdxs0.length ≤ selLen ∧ selLen < selLen0 + n := by
  have hac := hp.hacyclic.length_le_pred (Nat.zero_lt_of_lt t.isLt)
  simp only [List.length_map, List.length_append] at hac
  have hlen := hp.hsel_len
  simp only [List.length_append] at hlen
  omega

/-- Advances `FTGrowInv` (`go = 1`) into `FTPostScan` after `ftScanVertex` scans the newest tree
vertex `x`. -/
theorem FTGrowInv.toPostScan {w n K mRef nComp selLen0 tl : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t x : Fin n}
    {selIdxs0 selTree : List (Fin es.length)} {scanned : Finset (Fin n)}
    {st : FTGrowState} {s₀ s s₁ : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s) (hgo1 : st.go = 1)
    (hgrow : FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀ selTree scanned st s)
    (htr_eq_ins : trSet ctx.auxBase n t s.mem = insert x scanned)
    (hfr₁ : s₁.frontier = s.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hmod₁ : ∀ a, ¬scanMod ctx n a → s₁.mem a = s.mem a)
    (hcut₁ : FTCutInv hn hK ctx es t (insert x scanned) tl s₁) :
    FTPostScan hn hK ctx es t nComp selLen0 st.selLen tl selIdxs0 selTree s₀ s₁ := by
  have hgo := hgrow.hgo
  rw [ite_eq_left hgo1] at hgo
  obtain ⟨-, -, -, -, -, -, hsel_tree_verts, htr_conn⟩ := hgo
  have htr_s1 : ∀ v : Fin n, s₁.mem (ctx.auxBase + v.val) = s.mem (ctx.auxBase + v.val) :=
    fun v => hmod₁ _ (hs.not_scanMod_aux_tr v)
  have htrSet_s1 : trSet ctx.auxBase n t s₁.mem = trSet ctx.auxBase n t s.mem := trSet_congr htr_s1
  have hsel_card := hgrow.hsel_card
  rw [ite_eq_right (by intro ⟨h0, _⟩; omega)] at hsel_card
  refine ⟨hfr₁.trans hgrow.hfr, hwf₁,
    fun a ha => (hmod₁ a fun hm => ha (scanMod_imp_growMod hm)).trans (hgrow.hmod a ha),
    htrSet_s1 ▸ hgrow.ht_tr, fun v => htr_s1 v ▸ hgrow.hbound v,
    fun v hv => hgrow.htr_new v (htrSet_s1 ▸ hv), fun v => htr_s1 v ▸ hgrow.htr_rel v,
    htrSet_s1.symm ▸ htr_eq_ins.symm ▸ hcut₁, hgrow.hsel_len, htrSet_s1 ▸ hsel_card,
    hgrow.hsel_nd, hgrow.hphase_verts, fun idx hidx => htrSet_s1 ▸ hsel_tree_verts idx hidx,
    fun x' hx' y' hy' => htr_conn x' (htrSet_s1 ▸ hx') y' (htrSet_s1 ▸ hy'),
    hgrow.hacyclic, hgrow.hext, fun j hj => ?_⟩
  have hac := hgrow.hacyclic.length_le_pred (Nat.zero_lt_of_lt t.isLt)
  simp only [List.length_map, List.length_append] at hac
  rw [hmod₁ _ (by
    simp only [scanMod, footprint, Finset.mem_Ico]
    rcases hs.selDisjFh with _ | _ <;> rcases hs.selDisjAux with _ | _ <;> omega)]
  exact hgrow.hsel_buf j hj

/-- Transitions `FTPostScan` to a stopped `FTGrowInv` (`go = 0`, `jn = n`) when the Fibonacci heap
is either empty (closed component) or strictly larger than `ctx.thresh` (heavy boundary). -/
theorem FTPostScan.toGrowInv_stop {w n K nComp selLen0 selLen tl sz : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t : Fin n}
    {selIdxs0 selTree : List (Fin es.length)} {s₀ s : Memory.State}
    (hp : FTPostScan hn hK ctx es t nComp selLen0 selLen tl selIdxs0 selTree s₀ s)
    (hcn : ctx.n = n)
    (hdom_sz : (IndexedMinPQ.dom ((framed hn hK ctx.fhBase).abs s)).card = sz)
    (hstop : sz = 0 ∨ ctx.thresh < sz) :
    FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀ selTree (trSet ctx.auxBase n t s.mem)
      ⟨0, 0, tl, selLen, ctx.n⟩ s := by
  refine ⟨hp.hfr, hp.hwf, .inl rfl, hp.hmod, hp.ht_tr, hp.hbound, hp.htr_new, hp.htr_rel,
    hp.hcut.hinv, hp.hcut.htl_le, hp.hcut.htouched_lt, hp.hcut.htouched_cov, hp.hsel_len, ?_,
    hp.hsel_nd, hp.hphase_verts, hp.hsel_verts, hp.hacyclic, hp.hext, hp.hsel_buf, ?_⟩
  · rw [ite_eq_right (by intro ⟨_, hlt⟩; dsimp only at hlt; have := t.isLt; omega)]
    exact hp.hsel_card
  · dsimp only
    rw [ite_eq_right (by decide)]
    refine ⟨rfl, .inl ⟨hcn, hp.hsel_tree_verts, hp.htr_conn, ?_⟩⟩
    rcases hstop with h0 | hhi
    · have hempty := Finset.card_eq_zero.mp (hdom_sz.trans h0)
      refine .inl fun e he =>
        ⟨fun hu => by_contra fun hnv => ?_, fun hv => by_contra fun hnu => ?_⟩
      · obtain ⟨kz, hkz, _⟩ := (hp.hcut.hscanned_cov e.u hu e he).1 ⟨rfl, hnv⟩
        exact Finset.notMem_empty e.v (hempty ▸ IndexedMinPQ.mem_dom_iff.mpr ⟨kz, hkz⟩)
      · obtain ⟨kz, hkz, _⟩ := (hp.hcut.hscanned_cov e.v hv e he).2 ⟨rfl, hnu⟩
        exact Finset.notMem_empty e.u (hempty ▸ IndexedMinPQ.mem_dom_iff.mpr ⟨kz, hkz⟩)
    · refine .inr ⟨_, hdom_sz ▸ hhi, fun z hz => ?_⟩
      obtain ⟨kz, hkz⟩ := IndexedMinPQ.mem_dom_iff.mp hz
      obtain ⟨hne, eIdx, _, _, hend⟩ := hp.hcut.hheap_cut z kz hkz
      exact ⟨fun hm => hne (mem_trSet.mp hm), es[eIdx.val], List.getElem_mem eIdx.isLt, hend⟩

/-- Shared framing facts after extracting `yf` from the heap and writing `eIdx.id` to `selBuf`. -/
private theorem ftPostScan_extract_frame {w n K mRef nComp selLen0 selLen tl : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t yf : Fin n}
    {eIdx : Fin es.length} {selIdxs0 selTree : List (Fin es.length)}
    {s₀ s s' : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hp : FTPostScan hn hK ctx es t nComp selLen0 selLen tl selIdxs0 selTree s₀ s)
    (hs'_mod : ∀ a, a ∉ footprint n ctx.fhBase → a ≠ ctx.selBufBase + selLen →
      a ≠ ctx.auxBase + yf.val → s'.mem a = s.mem a)
    (habs' : (framed hn hK ctx.fhBase).abs s' =
      Function.update ((framed hn hK ctx.fhBase).abs s) yf none)
    (hsel_buf_new : s'.mem (ctx.selBufBase + selLen) = es[eIdx.val].id)
    (heIdx_end : (es[eIdx.val].u ∈ trSet ctx.auxBase n t s.mem ∧ es[eIdx.val].v = yf) ∨
      (es[eIdx.val].v ∈ trSet ctx.auxBase n t s.mem ∧ es[eIdx.val].u = yf)) :
    (∀ a, ¬growMod ctx n selLen0 selIdxs0.length a → s'.mem a = s₀.mem a) ∧
    (∀ a, ctx.auxBase ≤ a → a < ctx.auxBase + 5 * n → a ≠ ctx.auxBase + yf.val →
      s'.mem a = s.mem a) ∧
    (∀ i < tl, s'.mem (ctx.auxBase + 4 * n + i) = s.mem (ctx.auxBase + 4 * n + i)) ∧
    (∀ v : Fin n, v ≠ yf → s'.mem (ctx.auxBase + v.val) = s.mem (ctx.auxBase + v.val)) ∧
    (∀ v : Fin n, ((framed hn hK ctx.fhBase).abs s' v).isSome →
      ∃ i < tl, s'.mem (ctx.auxBase + 4 * n + i) = v.val) ∧
    selLen + 1 = selLen0 + (selIdxs0 ++ (selTree ++ [eIdx])).length ∧
    (∀ j (hj : j < (selTree ++ [eIdx]).length),
      s'.mem (ctx.selBufBase + selLen0 + selIdxs0.length + j) =
        es[(selTree ++ [eIdx])[j].val].id) ∧
    (trSet ctx.auxBase n t s.mem ⊆ trSet ctx.auxBase n t s'.mem →
      yf ∈ visitedSet ctx.auxBase n t.val s₀.mem ∪ trSet ctx.auxBase n t s'.mem →
      ∀ idx ∈ selIdxs0 ++ (selTree ++ [eIdx]),
        es[idx.val].u ∈ visitedSet ctx.auxBase n t.val s₀.mem ∪ trSet ctx.auxBase n t s'.mem ∧
        es[idx.val].v ∈ visitedSet ctx.auxBase n t.val s₀.mem ∪ trSet ctx.auxBase n t s'.mem) := by
  obtain ⟨hsel_lo, hsel_hi⟩ := hp.selLen_bounds
  have haux_ne : ∀ a, ctx.auxBase ≤ a → a < ctx.auxBase + 5 * n → a ≠ ctx.auxBase + yf.val →
      s'.mem a = s.mem a := fun a h1 h2 =>
    hs'_mod a (hs.aux_not_fp h1) (hs.aux_ne_sel h1 h2 (by omega) (by omega))
  have htch' : ∀ i < tl, s'.mem (ctx.auxBase + 4 * n + i) = s.mem (ctx.auxBase + 4 * n + i) :=
    fun i hi => haux_ne _ (by omega) (by have := hp.hcut.htl_le; omega) (by omega)
  refine ⟨fun a ha => (hs'_mod a (fun h => ha (.inl h))
      (fun h => ha (.inr (.inr (.inr (by rw [h]; exact ⟨by omega, by omega⟩)))))
      (fun h => ha (.inr (.inl (by rw [h]; have := yf.isLt; omega))))).trans (hp.hmod a ha),
    haux_ne, htch',
    fun v hv => haux_ne _ (by omega) (by omega) fun h => hv (Fin.ext (by omega)),
    fun v hv => by
      rw [habs'] at hv
      by_cases hvy : v = yf
      · simp [hvy] at hv
      · obtain ⟨i, hi, heq⟩ := hp.hcut.htouched_cov v (by rwa [Function.update_of_ne hvy] at hv)
        exact ⟨i, hi, (htch' i hi).trans heq⟩,
    by simp only [hp.hsel_len, List.length_append, List.length_singleton]; omega,
    ftExtract_sel_buf_eq hp.hsel_len hp.hsel_buf hsel_buf_new fun j hj =>
      hs'_mod _
        (hs.sel_not_fp (by omega) (by rw [hp.hsel_len, List.length_append] at hsel_hi; omega))
        (by rw [hp.hsel_len, List.length_append]; omega)
        (hs.aux_ne_sel (by omega) (by omega) (by omega)
          (by rw [hp.hsel_len, List.length_append] at hsel_hi; omega)).symm,
    fun hsub hy_in idx hidx => by
      rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hidx
      rcases hidx with h0 | rfl
      · exact (hp.hsel_verts idx h0).imp (Finset.union_subset_union_right hsub ·)
          (Finset.union_subset_union_right hsub ·)
      · exact heIdx_end.elim (fun ⟨hu, hev⟩ => ⟨Finset.mem_union_right _ (hsub hu), hev ▸ hy_in⟩)
          fun ⟨hv, heu⟩ => ⟨heu ▸ hy_in, Finset.mem_union_right _ (hsub hv)⟩⟩

/-- Transitions `FTPostScan` to a merged stopped `FTGrowInv` (`go = 0`, `jn < t`) when the
extracted vertex `yf` already belongs to an earlier tree (`tr[yf] < t`). -/
theorem FTPostScan.toGrowInv_merge {w n K mRef nComp selLen0 selLen tl : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t yf : Fin n}
    {eIdx : Fin es.length} {selIdxs0 selTree : List (Fin es.length)}
    {s₀ s s' : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hp : FTPostScan hn hK ctx es t nComp selLen0 selLen tl selIdxs0 selTree s₀ s)
    (hfr' : s'.frontier = s.frontier) (hwf' : Memory.WellFormed w s')
    (hs'_mod : ∀ a, a ∉ footprint n ctx.fhBase → a ≠ ctx.selBufBase + selLen →
      a ≠ ctx.auxBase + yf.val → s'.mem a = s.mem a)
    (hinv' : (framed hn hK ctx.fhBase).inv s')
    (habs' : (framed hn hK ctx.fhBase).abs s' =
      Function.update ((framed hn hK ctx.fhBase).abs s) yf none)
    (hsel_buf_new : s'.mem (ctx.selBufBase + selLen) = es[eIdx.val].id)
    (hcutStep : (selIdxs0 ++ (selTree ++ [eIdx])).Nodup ∧
      IsAcyclic (((selIdxs0 ++ (selTree ++ [eIdx])).map fun i => es[i.val]).map
        IndexedEdge.toWeighted) ∧
      ∃ F_ext : List (WeightedEdge n ℕ),
        IsMinSpanningForest (es.map IndexedEdge.toWeighted)
          ((((selIdxs0 ++ (selTree ++ [eIdx])).map fun i => es[i.val]).map
            IndexedEdge.toWeighted) ++ F_ext))
    (heIdx_end : (es[eIdx.val].u ∈ trSet ctx.auxBase n t s.mem ∧ es[eIdx.val].v = yf) ∨
      (es[eIdx.val].v ∈ trSet ctx.auxBase n t s.mem ∧ es[eIdx.val].u = yf))
    (htrY : s.mem (ctx.auxBase + yf.val) < t.val)
    (hy_eq : s'.mem (ctx.auxBase + yf.val) = s.mem (ctx.auxBase + yf.val)) :
    FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀
      (selTree ++ [eIdx]) (trSet ctx.auxBase n t s.mem)
      ⟨0, 0, tl, selLen + 1, s.mem (ctx.auxBase + yf.val)⟩ s' := by
  obtain ⟨hnd', hacyclic', hext'⟩ := hcutStep
  obtain ⟨hmod_all, _, htch', htr_ne, htouched_cov', hsel_len', hsel_buf', hsel_verts'⟩ :=
    ftPostScan_extract_frame hs hp hs'_mod habs' hsel_buf_new heIdx_end
  have htr_eq : ∀ v : Fin n, s'.mem (ctx.auxBase + v.val) = s.mem (ctx.auxBase + v.val) :=
    fun v => if h : v = yf then h ▸ hy_eq else htr_ne v h
  have htr_set : trSet ctx.auxBase n t s'.mem = trSet ctx.auxBase n t s.mem := trSet_congr htr_eq
  have hy_eq_s0 : s₀.mem (ctx.auxBase + yf.val) = s.mem (ctx.auxBase + yf.val) := by
    rcases hp.htr_rel yf with h | ⟨_, h⟩
    · exact h.symm
    · omega
  refine ⟨hfr'.trans hp.hfr, hwf', .inl rfl, hmod_all, htr_set ▸ hp.ht_tr,
    fun v => htr_eq v ▸ hp.hbound v, fun v hv => hp.htr_new v (htr_set ▸ hv),
    fun v => htr_eq v ▸ hp.htr_rel v, hinv', hp.hcut.htl_le,
    fun i hi => (htch' i hi).symm ▸ hp.hcut.htouched_lt i hi, htouched_cov', hsel_len', ?_,
    hnd', hp.hphase_verts, hsel_verts' (htr_set ▸ Finset.Subset.rfl)
      (Finset.mem_union_left _ (mem_visitedSet.mpr (hy_eq_s0 ▸ htrY))),
    hacyclic', hext', hsel_buf', ?_⟩
  · rw [htr_set, ite_eq_left (⟨rfl, htrY⟩ : (0 : ℕ) = 0 ∧ _)]
    have := hp.hsel_card
    simp only [List.length_append, List.length_singleton] at this ⊢
    omega
  · dsimp only
    rw [ite_eq_right (by decide)]
    refine ⟨htr_set.symm, .inr ⟨htrY, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      eIdx, by simp, fun idx hidx => ?_, fun x' hx' y' hy' => ?_, yf, ?_⟩⟩
    · simp only [List.dropLast_concat] at hidx
      exact htr_set ▸ hp.hsel_tree_verts idx hidx
    · simp only [List.dropLast_concat]
      exact hp.htr_conn x' (htr_set ▸ hx') y' (htr_set ▸ hy')
    · exact heIdx_end.elim (fun ⟨hu, hev⟩ => ⟨_, htr_set ▸ hu, hy_eq_s0, .inl ⟨rfl, hev⟩⟩)
        fun ⟨hv, heu⟩ => ⟨_, htr_set ▸ hv, hy_eq_s0, .inr ⟨rfl, heu⟩⟩

/-- Transitions `FTPostScan` to a continuing `FTGrowInv` (`go = 1`, `x = yf`) when the extracted
vertex `yf` was previously unvisited (`tr[yf] = n`) and is assigned to tree `t`. -/
theorem FTPostScan.toGrowInv_advance {w n K mRef nComp selLen0 selLen tl : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t yf : Fin n}
    {eIdx : Fin es.length} {selIdxs0 selTree : List (Fin es.length)}
    {s₀ s s' : Memory.State}
    (hs : FTStatic w n K mRef selLen0 ctx es s)
    (hp : FTPostScan hn hK ctx es t nComp selLen0 selLen tl selIdxs0 selTree s₀ s)
    (hfr' : s'.frontier = s.frontier) (hwf' : Memory.WellFormed w s')
    (hs'_mod : ∀ a, a ∉ footprint n ctx.fhBase → a ≠ ctx.selBufBase + selLen →
      a ≠ ctx.auxBase + yf.val → s'.mem a = s.mem a)
    (hinv' : (framed hn hK ctx.fhBase).inv s')
    (habs' : (framed hn hK ctx.fhBase).abs s' =
      Function.update ((framed hn hK ctx.fhBase).abs s) yf none)
    (hsel_buf_new : s'.mem (ctx.selBufBase + selLen) = es[eIdx.val].id)
    (hcutStep : (selIdxs0 ++ (selTree ++ [eIdx])).Nodup ∧
      IsAcyclic (((selIdxs0 ++ (selTree ++ [eIdx])).map fun i => es[i.val]).map
        IndexedEdge.toWeighted) ∧
      ∃ F_ext : List (WeightedEdge n ℕ),
        IsMinSpanningForest (es.map IndexedEdge.toWeighted)
          ((((selIdxs0 ++ (selTree ++ [eIdx])).map fun i => es[i.val]).map
            IndexedEdge.toWeighted) ++ F_ext))
    (heIdx_end : (es[eIdx.val].u ∈ trSet ctx.auxBase n t s.mem ∧ es[eIdx.val].v = yf) ∨
      (es[eIdx.val].v ∈ trSet ctx.auxBase n t s.mem ∧ es[eIdx.val].u = yf))
    (hy_is_n : s.mem (ctx.auxBase + yf.val) = n)
    (htr_y : s'.mem (ctx.auxBase + yf.val) = t.val) :
    FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀
      (selTree ++ [eIdx]) (trSet ctx.auxBase n t s.mem)
      ⟨1, yf.val, tl, selLen + 1, ctx.n⟩ s' := by
  obtain ⟨hnd', hacyclic', hext'⟩ := hcutStep
  have hy_not_tr : yf ∉ trSet ctx.auxBase n t s.mem := fun h => by
    have := mem_trSet.mp h
    have := t.isLt
    omega
  obtain ⟨hmod_all, haux_ne, htch', htr_ne, htouched_cov', hsel_len', hsel_buf', hsel_verts'⟩ :=
    ftPostScan_extract_frame hs hp hs'_mod habs' hsel_buf_new heIdx_end
  have hy_s0_n : s₀.mem (ctx.auxBase + yf.val) = n :=
    (hp.htr_rel yf).elim (·.symm.trans hy_is_n) (·.1)
  have htr_set : trSet ctx.auxBase n t s'.mem = insert yf (trSet ctx.auxBase n t s.mem) := by
    ext v
    simp only [mem_trSet, Finset.mem_insert]
    by_cases hvy : v = yf <;> simp [hvy, htr_y, htr_ne]
  have hcut' := ftExtract_grow_cutInv hinv' habs' hp.hcut htr_ne htr_set htch'
    fun v _ => haux_ne _ (by omega) (by omega) (by omega)
  refine ⟨hfr'.trans hp.hfr, hwf', .inr rfl, hmod_all,
    htr_set ▸ Finset.mem_insert_of_mem hp.ht_tr,
    fun v => if h : v = yf then .inr (.inl (h ▸ htr_y)) else htr_ne v h ▸ hp.hbound v,
    fun v hv => by
      rw [htr_set, Finset.mem_insert] at hv
      exact hv.elim (· ▸ hy_s0_n) (hp.htr_new v),
    fun v => if h : v = yf then .inr ⟨h ▸ hy_s0_n, h ▸ htr_y⟩ else htr_ne v h ▸ hp.htr_rel v,
    hinv', hp.hcut.htl_le,
    fun i hi => (htch' i hi).symm ▸ hp.hcut.htouched_lt i hi, htouched_cov',
    hsel_len', ?_, hnd', hp.hphase_verts, hsel_verts' (htr_set ▸ Finset.subset_insert _ _)
      (Finset.mem_union_right _ (htr_set ▸ Finset.mem_insert_self _ _)),
    hacyclic', hext', hsel_buf', ?_⟩
  · rw [htr_set, Finset.card_insert_of_notMem hy_not_tr,
      ite_eq_right (fun h => Nat.one_ne_zero h.1)]
    have := hp.hsel_card
    simp only [List.length_append, List.length_singleton] at this ⊢
    omega
  · dsimp only
    rw [ite_eq_left rfl]
    refine ⟨hcut', yf, rfl, htr_set ▸ Finset.mem_insert_self _ _, hy_not_tr, htr_set,
      fun idx hidx => ?_, fun x' hx' y' hy' => ?_⟩
    · rw [List.mem_append, List.mem_singleton] at hidx
      rw [htr_set]
      rcases hidx with htr | rfl
      · exact (hp.hsel_tree_verts idx htr).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
      · rcases heIdx_end with ⟨hu, hev⟩ | ⟨hv, heu⟩
        · exact ⟨Finset.mem_insert_of_mem hu, hev ▸ Finset.mem_insert_self _ _⟩
        · exact ⟨heu ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hv⟩
    · rw [htr_set] at hx' hy'
      rw [← List.append_assoc, List.map_append, List.map_append, List.map_singleton,
        List.map_singleton]
      exact ftExtract_grow_conn _ _ _ yf hp.htr_conn heIdx_end x' hx' y' hy'

/-- Strict `growRank` decrease across one `ftGrowStep` transition from `st.go = 1`. -/
theorem FTGrowInv.growRank_lt {w n K nComp selLen0 : ℕ}
    {hn : Fits w n} {hK : Fits w K} {ctx : FTCtx} {es : List (IndexedEdge n)} {t : Fin n}
    {selIdxs0 selTree' : List (Fin es.length)} {scanned' : Finset (Fin n)}
    {st st' : FTGrowState} {s₀ s s₂ : Memory.State}
    (hgrow' : FTGrowInv hn hK ctx es t nComp selLen0 selIdxs0 s₀ selTree' scanned' st' s₂)
    (hgo1 : st.go = 1)
    (hkeep_t : ∀ v : Fin n,
      s.mem (ctx.auxBase + v.val) = t.val → s₂.mem (ctx.auxBase + v.val) = t.val)
    (hfresh : st'.go = 1 → s.mem (ctx.auxBase + st'.x) = n) :
    growRank ctx n t st' s₂ < growRank ctx n t st s := by
  have hc_le : ∀ m, (trSet ctx.auxBase n t m).card ≤ n := fun _ =>
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  simp only [growRank_eq, ite_eq_right (by omega : ¬st.go = 0)]
  rcases hgrow'.hgo_bin with h0' | h1'
  · rw [ite_eq_left h0']
    have := hc_le s.mem
    omega
  · have hgo' := hgrow'.hgo
    rw [ite_eq_left h1'] at hgo'
    obtain ⟨_, x', hx'_eq, hx'_tr2, _⟩ := hgo'
    have hsub : trSet ctx.auxBase n t s.mem ⊂ trSet ctx.auxBase n t s₂.mem :=
      ⟨fun v hv => mem_trSet.mpr (hkeep_t v (mem_trSet.mp hv)), fun hsup => by
        have := mem_trSet.mp (hsup hx'_tr2)
        have := hfresh h1'
        rw [hx'_eq] at this
        have := t.isLt
        omega⟩
    rw [ite_eq_right (by omega : ¬st'.go = 0)]
    have := Finset.card_lt_card hsub
    have := hc_le s₂.mem
    omega

end Cslib.Algorithms.WordRAM.MinimumSpanningForest.DenseCase
