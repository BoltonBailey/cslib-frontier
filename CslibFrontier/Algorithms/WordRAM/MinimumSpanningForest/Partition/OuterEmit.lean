/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.OuterOps
public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.Partition.DjpWitness
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.SoftHeap.Collect
import CslibFrontier.Tactic.UpdateSimp

/-!
# Post-DJP Component Emission, Corrupted Edges, and Metadata for `Partition`

Steps toward Theorem 5.8 of [PettieRamachandran2002] (#8624), verifying post-DJP edge emission
(`partEmitComp_spec`), corrupted-edge collection and emission (`partRoundFinish_corr_spec`),
dead-vertex and lift-array marking (`partMarkDeadLoop_spec`), and round metadata writes
(`partWriteRoundMeta_spec`) (§3.1, p. 20; §3.2, pp. 21–22; §5.1, pp. 25–26).

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partEmitComp_spec`: verifies CSR component-edge
  emission and active/dead edge marking via potential reduction on `remDeg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partRoundFinish_corr_spec`: verifies corrupted
  Soft-Heap item collection and `M_C` edge emission with `16 * ΔmcLen ≤ ΔitemCount`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.partMarkDeadLoop_spec`,
  `partWriteRoundMeta_spec`: verifies dead-vertex marking, lift emission, and round metadata.

## References

* [S. Pettie and V. Ramachandran, *An Optimal Minimum Spanning Tree
  Algorithm*][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Algorithms.Lean.Kruskal Cslib.Query.MinimumSpanningForest
open Cslib.DataStructure.PriorityQueue.WordRAM.SoftHeap
open scoped PartLayout

/-! ## Shared Framing and List Helpers -/

/-- Preserves indexed-edge and CSR layout predicates under memory agreement below `L.bufBase`. -/
theorem partCongrEdges_of_agree_buf {w n : ℕ} (L : PartLayout w n) {m₁ m₂ : ℕ → ℕ}
    (hagree : ∀ x < L.bufBase, m₂ x = m₁ x) :
    (HoldsIndexedEdges L.edgeBase L.es m₁ → HoldsIndexedEdges L.edgeBase L.es m₂) ∧
    (HoldsUndirCSR L.offBase L.adjBase L.es m₁ → HoldsUndirCSR L.offBase L.adjBase L.es m₂) :=
  L.congr_below_itemBase fun x _ => hagree x (by grind)

/-- Preserves `SHInv` when all memory writes lie at or above `L.bufBase`. -/
theorem partCongrSh_of_mod_ge {w n ic nc : ℕ} (L : PartLayout w n) {h : SHHandle}
    (hib : h.itemBase = L.itemBase) (hnb : h.nodeBase = L.nodeBase)
    {roots : List SHTree} {created : ℕ → ℕ} {s s' : Memory.State}
    (hsh : SHInv w ic nc (2 * L.es.length) (4 * L.es.length) h roots created s)
    (hwf' : Memory.WellFormed w s') (hfr' : s'.frontier = s.frontier)
    (hmod : ∀ x, s'.mem x ≠ s.mem x → L.bufBase ≤ x) :
    SHInv w ic nc (2 * L.es.length) (4 * L.es.length) h roots created s' :=
  hsh.congr_outside hwf' hfr' fun a ha => by grind [hmod a]

private theorem finList_of_natList {m : ℕ} (l : List ℕ) (hlt : ∀ x ∈ l, x < m) :
    ∃ fl : List (Fin m), fl.map Fin.val = l :=
  ⟨l.pmap Fin.mk hlt, by simp [List.map_pmap]⟩

/-! ## Edge-Claim Logs

Both the component scan and the corrupted-edge pass claim free input edges (edge state `0`) by
writing a nonzero `tag` into their edge-state cell and copying each claimed edge into a stride-4
output array. `EmitLog` records the edges claimed so far, in order, together with the frame of
the pass and the edges it is known to have examined (`covered`). -/

private structure EmitLog {w n size : ℕ} (L : PartLayout w n) (lift : Fin size → Fin n)
    (s : Memory.State) (es0 : ℕ → ℕ) (ok covered : Fin L.es.length → Prop) (tag dst c0 count : ℕ)
    (emitted : List (Fin L.es.length)) (st : Memory.State) : Prop where
  le : c0 ≤ count
  frontier : st.frontier = s.frontier
  frame : Memory.Modifies (Set.Ico (L.bufBase + 14 * n) (L.bufBase + 14 * n + L.es.length) ∪
    Set.Ico (dst + 4 * c0) (dst + 4 * count)) s st
  nodup : emitted.Nodup
  len : emitted.length = count - c0
  sub : ∀ e ∈ emitted, es0 e.val = 0 ∧ ok e
  cov : ∀ e, es0 e.val = 0 → ok e → covered e → e ∈ emitted
  state : ∀ i < L.es.length, st.mem (L.bufBase + 14 * n + i) =
    if ∃ hlt : i < L.es.length, (⟨i, hlt⟩ : Fin L.es.length) ∈ emitted then tag else es0 i
  out : ∃ out : List (IndexedEdge size), HoldsIndexedEdges (dst + 4 * c0) out st.mem ∧
    out.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) =
      emitted.map (fun e => L.es[e.val]'e.isLt)

namespace EmitLog

variable {w n size : ℕ} {L : PartLayout w n} {lift : Fin size → Fin n} {s : Memory.State}
  {es0 : ℕ → ℕ} {ok covered : Fin L.es.length → Prop} {tag dst c0 count : ℕ}
  {emitted : List (Fin L.es.length)} {st : Memory.State}

/-- A scan that has claimed nothing yet. -/
private theorem init (hes : ∀ i < L.es.length, s.mem (L.bufBase + 14 * n + i) = es0 i) :
    EmitLog L lift s es0 ok (fun _ => False) tag dst c0 c0 [] s :=
  ⟨le_rfl, rfl, .refl _ s, List.nodup_nil, by simp, by simp, fun _ _ _ h => h.elim,
    by simpa using hes, [], fun _ h => by simp at h, rfl⟩

/-- Shrink the set of edges known to be examined. -/
private theorem mono {covered' : Fin L.es.length → Prop}
    (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st)
    (hcov : ∀ e, covered' e → covered e) :
    EmitLog L lift s es0 ok covered' tag dst c0 count emitted st :=
  { h with cov := fun e h0 hok hc => h.cov e h0 hok (hcov e hc) }

/-- The scan leaves every cell below the edge-state array unchanged. -/
private theorem below (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st)
    (hs : L.bufBase + 14 * n ≤ s.frontier) (hdst : L.bufBase + 14 * n ≤ dst) :
    ∀ x < L.bufBase + 14 * n, st.mem x = s.mem x := fun x _ =>
  h.frame.2 x (by omega) (by region_omega)

/-- An edge whose state cell still reads `0` is unclaimed and was free. -/
private theorem free_of_zero (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st)
    (htag : tag ≠ 0) {e : Fin L.es.length} (he : st.mem (L.bufBase + 14 * n + e.val) = 0) :
    e ∉ emitted ∧ es0 e.val = 0 := by
  have hst := h.state e.val e.isLt
  by_cases hm : e ∈ emitted
  · rw [ite_eq_left ⟨e.isLt, hm⟩] at hst; omega
  · rw [ite_eq_right fun ⟨_, h'⟩ => hm h'] at hst; exact ⟨hm, hst ▸ he⟩

/-- A free edge whose state cell does not read `0` has been claimed. -/
private theorem mem_of_ne_zero (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st)
    {e : Fin L.es.length} (h0 : es0 e.val = 0) (he : st.mem (L.bufBase + 14 * n + e.val) ≠ 0) :
    e ∈ emitted :=
  by_contra fun hm => he (by rw [h.state e.val e.isLt, ite_eq_right fun ⟨_, h'⟩ => hm h', h0])

/-- The edge-state cells that are nonzero are those of `es0` and the claimed edges. -/
private theorem card_eq (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st)
    (htag : tag ≠ 0) :
    (Finset.univ.filter fun i : Fin L.es.length => st.mem (L.bufBase + 14 * n + i.val) ≠ 0).card =
      (Finset.univ.filter fun i : Fin L.es.length => es0 i.val ≠ 0).card + (count - c0) := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin L.es.length => es0 i.val ≠ 0)
      emitted.toFinset := Finset.disjoint_left.mpr fun i hi hm =>
    (Finset.mem_filter.mp hi).2 (h.sub i (List.mem_toFinset.mp hm)).1
  rw [← h.len, ← List.toFinset_card_of_nodup h.nodup, ← Finset.card_union_of_disjoint hdisj]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, List.mem_toFinset,
    h.state i.val i.isLt]
  by_cases hm : i ∈ emitted
  · simp [hm, htag, (h.sub i hm).1]
  · simp [hm]

/-- A scan writes at most one output edge per input edge. -/
private theorem count_le (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st)
    (htag : tag ≠ 0) {k : ℕ}
    (hclaim : c0 + k ≤ (Finset.univ.filter fun i : Fin L.es.length => es0 i.val ≠ 0).card) :
    count + k ≤ L.es.length := by
  have h1 := h.card_eq htag
  have h2 := (Finset.card_filter_le Finset.univ fun i : Fin L.es.length =>
    st.mem (L.bufBase + 14 * n + i.val) ≠ 0).trans_eq (Finset.card_fin _)
  have := h.le; omega

/-- An examined edge that is not free or not `ok`, or is already claimed, needs no claim. -/
private theorem skip {covered' : Fin L.es.length → Prop} {e₀ : Fin L.es.length}
    (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st)
    (he₀ : es0 e₀.val = 0 → ok e₀ → e₀ ∈ emitted) (hcov : ∀ e, covered' e → covered e ∨ e = e₀) :
    EmitLog L lift s es0 ok covered' tag dst c0 count emitted st :=
  { h with cov := fun e h0 hok hc => (hcov e hc).elim (h.cov e h0 hok) fun he =>
      he ▸ he₀ (he ▸ h0) (he ▸ hok) }

/-- Claim a free `ok` edge `e₀`: tag its state cell and append its copy `le` to the output. -/
private theorem snoc {covered' : Fin L.es.length → Prop} {e₀ : Fin L.es.length} {st' : Memory.State}
    {le : IndexedEdge size}
    (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st) (htag : tag ≠ 0)
    (hdst : L.bufBase + 14 * n + L.es.length ≤ dst)
    (hz : st.mem (L.bufBase + 14 * n + e₀.val) = 0) (hok : ok e₀)
    (hcov : ∀ e, covered' e → covered e ∨ e = e₀) (hroom : dst + 4 * count + 4 ≤ st.frontier)
    (hfr : st'.frontier = st.frontier)
    (hmod : Memory.Modifies (insert (L.bufBase + 14 * n + e₀.val)
      (Set.Ico (dst + 4 * count) (dst + 4 * count + 4))) st st')
    (hset : st'.mem (L.bufBase + 14 * n + e₀.val) = tag)
    (hle : (⟨lift le.u, lift le.v, le.weight, le.id⟩ : IndexedEdge n) = L.es[e₀.val]'e₀.isLt)
    (hhold : HoldsIndexedEdges (dst + 4 * count) [le] st'.mem) :
    EmitLog L lift s es0 ok covered' tag dst c0 (count + 1) (emitted ++ [e₀]) st' := by
  obtain ⟨hnm, h0⟩ := h.free_of_zero htag hz
  obtain ⟨out, hout, hmap⟩ := h.out
  have hlen : out.length = count - c0 := by rw [← h.len]; simpa using congrArg List.length hmap
  have he₀ := e₀.isLt; have hc0 := h.le
  have hst := h.frontier
  refine ⟨by omega, hfr.trans h.frontier, (h.frame.union hmod).mono (by region_omega),
    List.nodup_append.mpr ⟨h.nodup, List.nodup_singleton _, fun _ ha _ hb heq =>
      hnm (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩,
    by rw [List.length_append, h.len, List.length_singleton]; omega,
    fun e he => (List.mem_append.mp he).elim (h.sub e) fun h' =>
      List.mem_singleton.mp h' ▸ ⟨h0, hok⟩,
    fun e he0 hok' hc => (hcov e hc).elim (fun h' => List.mem_append_left _ (h.cov e he0 hok' h'))
      fun h' => h' ▸ List.mem_append_right _ (by simp),
    fun i hi => by
      by_cases hie : i = e₀.val
      · subst hie; rw [hset, ite_eq_left ⟨hi, by simp⟩]
      · rw [hmod.2 _ (by omega) (by region_omega), h.state i hi]
        simp only [List.mem_append, List.mem_singleton, Fin.ext_iff, hie, or_false],
    out ++ [le],
    holdsIndexedEdges_append (hout.congr fun x _ hx => hmod.2 x (by omega) (by region_omega))
      (by rwa [hlen, show dst + 4 * c0 + 4 * (count - c0) = dst + 4 * count by omega]),
    by simp [hmap, hle]⟩

/-- Every cell that a finished scan changed lies in its frame, given that it changed only
allocated cells. -/
private theorem changed (h : EmitLog L lift s es0 ok covered tag dst c0 count emitted st)
    (hS : ∀ x, st.mem x ≠ s.mem x → x < s.frontier) :
    ∀ x, st.mem x ≠ s.mem x → (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + L.es.length) ∨
      (dst + 4 * c0 ≤ x ∧ x < dst + 4 * count) := fun x hx =>
  by_contra fun hn => hx (h.frame.2 x (hS x hx) (by region_omega))

end EmitLog

/-! ## Local Edge Emission and CSR Component Scan -/

private structure EmitCtx {w n size : ℕ} (L : PartLayout w n) (s : Memory.State)
    (V : Finset (Fin n)) (lift : Fin size → Fin n) (cid : ℕ) : Prop where
  wf : Memory.WellFormed w s
  fr : s.frontier = L.bufBase + (14 * n + 14 * L.es.length)
  csr : HoldsUndirCSR L.offBase L.adjBase L.es s.mem
  edges : HoldsIndexedEdges L.edgeBase L.es s.mem
  inCur : ∀ x : Fin n, s.mem (L.bufBase + n + x.val) = cid ↔ x ∈ V
  localIdx : ∀ x ∈ V, ∃ k : Fin size, s.mem (L.bufBase + 2 * n + x.val) = k.val ∧ lift k = x

private theorem partWriteLocalEdge_spec {w n size : ℕ} (L : PartLayout w n) {t : Memory.State}
    {e : Fin L.es.length} {lu lv : Fin size} {dst c : ℕ}
    (hfr : t.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hin : HoldsIndexedEdges L.edgeBase L.es t.mem)
    (hfit : ∀ x < L.bufBase + 14 * n, Fits w (t.mem x))
    (hlu : t.mem (L.bufBase + 2 * n + (L.es[e.val]'e.isLt).u.val) = lu.val)
    (hlv : t.mem (L.bufBase + 2 * n + (L.es[e.val]'e.isLt).v.val) = lv.val)
    (hc : Fits w (c + 1)) (hdst : dst + 4 * c + 3 < t.frontier) :
    let d : PartWriteLocalEdgeArgs := ⟨L.edgeBase, L.bufBase + 2 * n, dst, e.val, c⟩
    partWriteLocalEdgeSafe w d t ∧
    FramedTriple w t (partWriteLocalEdge d) 10 (Set.Ico (dst + 4 * c) (dst + 4 * c + 4))
      fun r t' => r = c + 1 ∧ t'.frontier = t.frontier ∧
        HoldsIndexedEdges (dst + 4 * c)
          [⟨lu, lv, (L.es[e.val]'e.isLt).weight, (L.es[e.val]'e.isLt).id⟩] t'.mem := by
  obtain ⟨hu, hv, hw, hid⟩ := hin e.val e.isLt
  have := e.isLt; have := (L.es[e.val]'e.isLt).u.isLt; have := (L.es[e.val]'e.isLt).v.isLt
  have := L.edge_lt_bufBase; have h16 := L.h16
  refine ⟨by rw [partWriteLocalEdgeSafe_def]; dsimp only; rw [hu, hv]; exact ⟨h16, hc, by omega,
    by omega, by omega, hdst⟩, ?_⟩
  simp only [partWriteLocalEdge_def, partWriteStride4_def, bind_assoc]
  framed_walk
  · rw [hu]; exact hfit _ (by omega)
  · rw [hv]; exact hfit _ (by omega)
  · exact hfit _ (by omega)
  · exact hfit _ (by omega)
  · refine ⟨rfl, rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    simp only [List.getElem_singleton, Nat.mul_zero, Nat.add_zero]
    update_simp
    exact ⟨by rw [hu, hlu], by rw [hv, hlv], hw, hid⟩

private abbrev InternalTo {w n : ℕ} (L : PartLayout w n) (V : Finset (Fin n))
    (e : Fin L.es.length) : Prop :=
  (L.es[e.val]'e.isLt).u ∈ V ∧ (L.es[e.val]'e.isLt).v ∈ V

private theorem partMaybeEmitLocal_spec {w n size : ℕ} {L : PartLayout w n} {s : Memory.State}
    {V : Finset (Fin n)} {lift : Fin size → Fin n} {cid : ℕ} (C : EmitCtx L s V lift cid)
    {t : Memory.State} (htfr : t.frontier = s.frontier)
    (hbelow : ∀ y < L.bufBase + 14 * n, t.mem y = s.mem y) (e : Fin L.es.length) (x : Fin n)
    (c : ℕ) (hV : x ∈ V → InternalTo L V e) (hc : c ≤ L.es.length) :
    let d : PartMaybeEmitLocalArgs := ⟨L.edgeBase, L.bufBase, n, L.es.length, cid, x, e, c⟩
    partMaybeEmitLocalSafe w d t ∧
    FramedTriple w t (partMaybeEmitLocal d) 13 (insert (L.bufBase + 14 * n + e.val)
      (Set.Ico (L.bufBase + 14 * n + 2 * L.es.length + 4 * c)
        (L.bufBase + 14 * n + 2 * L.es.length + 4 * c + 4)))
      fun r t' => t'.frontier = t.frontier ∧
        (t.mem (L.bufBase + 14 * n + e.val) = 0 → x ∈ V → r = c + 1 ∧
          t'.mem (L.bufBase + 14 * n + e.val) = 1 ∧ ∃ le : IndexedEdge size,
            (⟨lift le.u, lift le.v, le.weight, le.id⟩ : IndexedEdge n) = L.es[e.val]'e.isLt ∧
            HoldsIndexedEdges (L.bufBase + 14 * n + 2 * L.es.length + 4 * c) [le] t'.mem) ∧
        (¬(t.mem (L.bufBase + 14 * n + e.val) = 0 ∧ x ∈ V) → r = c ∧ t' = t) := by
  have hfr := C.fr
  have h16 := L.h16
  have := e.isLt
  have := x.isLt
  have hx : t.mem (L.bufBase + n + x.val) = cid ↔ x ∈ V := by
    rw [hbelow _ (by omega)]
    exact C.inCur x
  have hfit : Fits w (L.bufBase + 14 * n + 14 * L.es.length) := by fits [L.hfit_end]
  dsimp only
  rw [partMaybeEmitLocalSafe_def, partMaybeEmitLocal_def]
  dsimp only
  by_cases hcond : t.mem (L.bufBase + 14 * n + e.val) = 0 ∧ x ∈ V
  · obtain ⟨hz, hxV⟩ := hcond
    obtain ⟨lu, hlu, hliftu⟩ := C.localIdx _ (hV hxV).1
    obtain ⟨lv, hlv, hliftv⟩ := C.localIdx _ (hV hxV).2
    have hb₁ : ∀ y < L.bufBase + 14 * n,
        (Function.update t.mem (L.bufBase + 14 * n + e.val) 1) y = s.mem y := fun y hy => by
      update_simp
      exact hbelow y hy
    obtain ⟨hsafe, hwl⟩ := partWriteLocalEdge_spec L
      (t := ⟨Function.update t.mem (L.bufBase + 14 * n + e.val) 1, t.frontier⟩) (lu := lu)
      (lv := lv) (dst := L.bufBase + 14 * n + 2 * L.es.length) (c := c) (htfr.trans hfr)
      ((partCongrEdges_of_agree_buf L fun y hy => hb₁ y (by omega)).1 C.edges)
      (fun y hy => by
        dsimp only
        rw [hb₁ y hy]
        exact C.wf.mem_fits y)
      ((hb₁ _ (by omega)).trans hlu) ((hb₁ _ (by omega)).trans hlv) (by fits [L.hfit_end])
      (by dsimp only; omega)
    obtain ⟨r_wl, t_wl, -, -, hwl_eq, hm, hr, hfr', hhold⟩ := hwl.exists_eq
    have hxc := hx.mpr hxV
    refine ⟨⟨h16, hfit, by omega, by omega, fun _ _ => hsafe⟩, ?_⟩
    framed_triple
    refine ⟨hfr', fun _ _ => ⟨hr, ?_, ⟨lu, lv, _, _⟩, by simp [hliftu, hliftv], hhold⟩,
      fun h => absurd ⟨hz, hxV⟩ h⟩
    rw [hm.2 _ (by dsimp only; omega) (by region_omega)]
    update_simp
  · refine ⟨⟨h16, hfit, by omega, by omega, fun hz hxc => absurd ⟨hz, hx.mp hxc⟩ hcond⟩, ?_⟩
    framed_triple
    · rename_i h
      exact absurd ⟨h.1, hx.mp h.2⟩ hcond
    · exact ⟨rfl, fun hz hxV => absurd ⟨hz, hxV⟩ hcond, fun _ => ⟨rfl, rfl⟩⟩

private theorem partEmitEdgeStep_spec {w n size : ℕ} {L : PartLayout w n} {s : Memory.State}
    {V : Finset (Fin n)} {lift : Fin size → Fin n} {cid : ℕ} (C : EmitCtx L s V lift cid)
    {es0 : ℕ → ℕ} {c0 mc0 : ℕ}
    (hclaim : c0 + mc0 ≤ (Finset.univ.filter fun i : Fin L.es.length => es0 i.val ≠ 0).card)
    {covered covered' : Fin L.es.length → Prop} {uk : Fin n} (huk : uk ∈ V) {b : PartCursor}
    (hb₁ : s.mem (L.offBase + uk.val) ≤ b.idx) (hb₂ : b.idx < s.mem (L.offBase + uk.val + 1))
    (hcov : ∀ e, covered' e → covered e ∨ s.mem (L.adjBase + 2 * b.idx + 1) = e.val)
    {emitted : List (Fin L.es.length)} {t : Memory.State}
    (h : EmitLog L lift s es0 (InternalTo L V) covered 1 (L.bufBase + 14 * n + 2 * L.es.length)
      c0 b.count emitted t) :
    let env : PartAdjEnv := ⟨L.adjBase, L.edgeBase, L.bufBase, n, L.es.length, cid⟩
    partEmitEdgeStepSafe w (env, b) t ∧
    FramedTriple w t (partEmitEdgeStep (env, b)) 15
      (Set.Ico (L.bufBase + 14 * n) (L.bufBase + 14 * n + 14 * L.es.length))
      fun b' t' => b'.idx = b.idx + 1 ∧ ∃ emitted', EmitLog L lift s es0 (InternalTo L V)
        covered' 1 (L.bufBase + 14 * n + 2 * L.es.length) c0 b'.count emitted' t' := by
  have hfr := C.fr; have hst : t.frontier = s.frontier := h.frontier
  have h16 := L.h16; have := L.csr_lt_bufBase
  have hend := C.csr.offset_le_end (uk.val + 1) uk.isLt; rw [← Nat.add_assoc] at hend
  have hbelow := h.below (by omega) (by omega)
  have hcount := h.count_le one_ne_zero hclaim
  obtain ⟨e₀, x, hx, he₀, hends⟩ := C.csr.slot uk hb₁ hb₂
  have := e₀.isLt
  have hxV : x ∈ V ↔ InternalTo L V e₀ := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [InternalTo, h1, h2] <;> simp [huk]
  have hrd₀ : t.mem (L.adjBase + 2 * b.idx) = x := (hbelow _ (by omega)).trans hx
  have hrd₁ : t.mem (L.adjBase + 2 * b.idx + 1) = e₀ := (hbelow _ (by omega)).trans he₀
  obtain ⟨hsafe, hme⟩ := partMaybeEmitLocal_spec C hst hbelow e₀ x b.count hxV.mp (by omega)
  refine ⟨by rw [partEmitEdgeStepSafe_def]; dsimp only; rw [hrd₀, hrd₁]; exact ⟨h16,
    by fits [L.hfit_end], by omega, hsafe⟩, ?_⟩
  obtain ⟨r, t', -, -, hme_eq, hm, hfr', hemit, hskip⟩ := hme.exists_eq
  rw [partEmitEdgeStep_def]; dsimp only
  framed_triple [hrd₀, hrd₁]
  refine ⟨rfl, ?_⟩
  have hcov' : ∀ e, covered' e → covered e ∨ e = e₀ := fun e he =>
    (hcov e he).imp_right fun h' => Fin.ext (h'.symm.trans he₀)
  by_cases hcond : t.mem (L.bufBase + 14 * n + e₀.val) = 0 ∧ x ∈ V
  · obtain ⟨hr, hset, le, hle, hhold⟩ := hemit hcond.1 hcond.2
    exact ⟨_, hr ▸ h.snoc one_ne_zero (by omega) hcond.1 (hxV.mp hcond.2) hcov' (by omega) hfr'
      hm hset hle hhold⟩
  · obtain ⟨rfl, rfl⟩ := hskip hcond
    exact ⟨emitted, h.skip (fun h0 hok => h.mem_of_ne_zero h0 fun hz =>
      hcond ⟨hz, hxV.mpr hok⟩) hcov'⟩

private theorem remDeg_sub_tree_eq {n : ℕ} (offBase bufBase size liveCount : ℕ)
    (mem : ℕ → ℕ) (V_i : Finset (Fin n)) (dead0 : ℕ → ℕ) (lift : Fin size → Fin n)
    (hlift_inj : Function.Injective lift) (hlive_le : liveCount ≤ size)
    (hverts_mem : ∀ k : Fin size, mem (bufBase + 3 * n + k.val) = (lift k).val)
    (hlive_verts : ∀ t < liveCount, ∃ x : Fin n,
      mem (bufBase + 3 * n + t) = x.val ∧ x ∈ V_i ∧ dead0 x.val = 0)
    (hverts_in_live : ∀ x ∈ V_i, dead0 x.val = 0 →
      ∃ t < liveCount, mem (bufBase + 3 * n + t) = x.val) :
    ∑ t ∈ Finset.range liveCount,
      (mem (offBase + mem (bufBase + 3 * n + t) + 1) - mem (offBase + mem (bufBase + 3 * n + t))) =
    remDeg n offBase mem (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)) -
      remDeg n offBase mem (Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0) ∪ V_i) := by
  let deadSet : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)
  let liveFin : Finset (Fin n) := V_i.filter (fun x => dead0 x.val = 0)
  have hbij : ∑ t ∈ Finset.range liveCount,
        (mem (offBase + mem (bufBase + 3 * n + t) + 1) -
          mem (offBase + mem (bufBase + 3 * n + t))) =
      ∑ x ∈ liveFin, (mem (offBase + x.val + 1) - mem (offBase + x.val)) := by
    refine Finset.sum_bij (fun t ht => lift ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hlive_le⟩)
      (fun t ht => by
        obtain ⟨x, hx_eq, hx_in, hx_dz⟩ := hlive_verts t (Finset.mem_range.mp ht)
        have hxe : lift ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hlive_le⟩ = x :=
          Fin.ext ((hverts_mem ⟨t,
            lt_of_lt_of_le (Finset.mem_range.mp ht) hlive_le⟩).symm.trans hx_eq)
        exact hxe ▸ Finset.mem_filter.mpr ⟨hx_in, hx_dz⟩)
      (fun _ _ _ _ heq => congrArg Fin.val (hlift_inj heq))
      (fun x hx => by
        rw [Finset.mem_filter] at hx; obtain ⟨t, ht_lt, htv⟩ := hverts_in_live x hx.1 hx.2
        exact ⟨t, Finset.mem_range.mpr ht_lt, Fin.ext (by rw [← hverts_mem ⟨t, _⟩, htv])⟩)
      (fun t ht => by rw [← hverts_mem ⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hlive_le⟩])
  -- `remDeg S` sums the degrees outside `S`; the vertices outside `deadSet` but not outside
  -- `deadSet ∪ V_i` are the live round vertices.
  have hrem : ∀ S : Finset (Fin n), remDeg n offBase mem S = ∑ x ∈ Finset.univ.filter (· ∉ S),
      (mem (offBase + x.val + 1) - mem (offBase + x.val)) := fun S => by
    simp only [remDeg, Finset.sum_filter, ite_not]
  have hsub : Finset.univ.filter (· ∉ deadSet ∪ V_i) ⊆ Finset.univ.filter (· ∉ deadSet) :=
    fun x => by simp only [Finset.mem_filter, Finset.mem_union]; tauto
  rw [hbij, hrem, hrem, ← Finset.sum_sdiff hsub, Nat.add_sub_cancel]
  congr 1; ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union,
    Finset.mem_univ, true_and, deadSet, liveFin]; tauto


private theorem DjpWitness.internal_edge_has_live_endpoint {w n : ℕ} {L : PartLayout w n}
    {s₀ : Memory.State} {dead0 inCur0 edgeState0 : ℕ → ℕ} {cid ic0 nc0 tLen0 : ℕ} {u : Fin n}
    {h₀ : SHHandle} {hitPrev size tLen' : ℕ} {s : Memory.State}
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨0, hitPrev, size, tLen', h₀⟩ s)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (eIdx : Fin L.es.length)
    (hu_in : (L.es[eIdx.val]'eIdx.isLt).u ∈ W.D.treeVerts W.D.numSteps)
    (hv_in : (L.es[eIdx.val]'eIdx.isLt).v ∈ W.D.treeVerts W.D.numSteps) :
    dead0 (L.es[eIdx.val]'eIdx.isLt).u.val = 0 ∨ dead0 (L.es[eIdx.val]'eIdx.isLt).v.val = 0 := by
  by_contra hnot; push Not at hnot
  by_cases hp0 : hitPrev = 0
  · exact hnot.1 (W.hno_hit hp0 _ hu_in)
  have h1 := (W.hhit_prev hp0).2.2.1
  exact hsimp eIdx (((W.hstop_dead _ hu_in hnot.1).2.2.2 h1).trans
    ((W.hstop_dead _ hv_in hnot.2).2.2.2 h1).symm)

/-- Specification of CSR component-edge emission (`partEmitComp`). -/
theorem partEmitComp_spec {w n : ℕ} (L : PartLayout w n) (s₀ : Memory.State)
    (dead0 inCur0 edgeState0 : ℕ → ℕ) (cid ic0 nc0 tLen0 : ℕ) (u : Fin n)
    (h₀ : SHHandle) (hitPrev size tLen' : ℕ) (s : Memory.State)
    (W : DjpWitness L s₀ dead0 inCur0 edgeState0 cid ic0 nc0 tLen0 u
      ⟨0, hitPrev, size, tLen', h₀⟩ s)
    (hcsr₀ : HoldsUndirCSR L.offBase L.adjBase L.es s₀.mem)
    (hin₀ : HoldsIndexedEdges L.edgeBase L.es s₀.mem)
    (hedge₀ : ∀ i < L.es.length, s₀.mem (L.bufBase + 14 * n + i) = edgeState0 i)
    (hincur₀_ne : ∀ x < n, inCur0 x ≠ cid)
    (hsimp : ∀ e : Fin L.es.length, (L.es[e.val]'e.isLt).u ≠ (L.es[e.val]'e.isLt).v)
    (cEdgeLen0 mcLen0 : ℕ)
    (hclaimed : cEdgeLen0 + mcLen0 ≤
      (Finset.univ.filter (fun i : Fin L.es.length => edgeState0 i.val ≠ 0)).card) :
    let m := L.es.length
    let d : PartEmitCompArgs :=
      ⟨⟨L.offBase, L.adjBase, L.edgeBase, L.bufBase, n, m, cid⟩, hitPrev, size, cEdgeLen0⟩
    let prog := partEmitComp d
    let cRes := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    let liveCount := if hitPrev = 0 then size else size - 1
    let V_i := W.D.treeVerts W.D.numSteps
    let deadSet := Finset.univ.filter (fun x : Fin n => dead0 x.val ≠ 0)
    let lift : Fin size → Fin n := fun k =>
      (djpVertsList W.D)[k.val]'(by rw [djpVertsList_length, ← W.hsize]; exact k.isLt)
    partEmitCompSafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    (∀ x, s'.mem x ≠ s.mem x →
      (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + m) ∨
      (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 2 * m + 4 * cRes.count)) ∧
    cEdgeLen0 ≤ cRes.count ∧
    memoryCost prog s ≤ 3 * liveCount + 15 *
      (remDeg n L.offBase s.mem deadSet - remDeg n L.offBase s.mem (deadSet ∪ V_i)) ∧
    ∃ (emittedIdx : List (Fin m)) (compLocal : List (IndexedEdge size)),
      emittedIdx.Nodup ∧ compLocal.length = cRes.count - cEdgeLen0 ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 2 * m + 4 * cEdgeLen0) compLocal s'.mem ∧
      compLocal.map (fun e => ⟨lift e.u, lift e.v, e.weight, e.id⟩) =
        emittedIdx.map (fun eIdx => (L.es[eIdx.val]'eIdx.isLt)) ∧
      (∀ eIdx : Fin m, eIdx ∈ emittedIdx ↔
        edgeState0 eIdx.val = 0 ∧ (L.es[eIdx.val]'eIdx.isLt).u ∈ V_i ∧
          (L.es[eIdx.val]'eIdx.isLt).v ∈ V_i) ∧
      (∀ i < m, s'.mem (L.bufBase + 14 * n + i) =
        if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ emittedIdx then 1 else edgeState0 i) ∧
      cRes.count + mcLen0 ≤
        (Finset.univ.filter (fun i : Fin m => s'.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card := by
  let m := L.es.length
  let vertStepD : PartEmitVertEnv := ⟨L.offBase, L.adjBase, L.edgeBase, L.bufBase, n, m, cid⟩
  let V_i := W.D.treeVerts W.D.numSteps
  let liveCount : ℕ := if hitPrev = 0 then size else size - 1
  let lift : Fin size → Fin n := fun k =>
    (djpVertsList W.D)[k.val]'(by rw [djpVertsList_length, ← W.hsize]; exact k.isLt)
  have h16 := L.h16; have hwf := W.hsh.wf; have hfr := W.hfr
  have hsz : size = W.D.numSteps + 1 := W.hsize
  have hhit_sub : hitPrev ≠ 0 → 1 ≤ size := fun hne => by have := (W.hhit_prev hne).2.2.1; omega
  have hlive_le : liveCount ≤ size := by dsimp only [liveCount]; split_ifs <;> omega
  have hverts_in_Vi : ∀ k : Fin size, lift k ∈ V_i := fun k => by
    dsimp only [lift, V_i]; rw [← mem_djpVertsList_iff]
    exact List.getElem_mem (by rw [djpVertsList_length, ← hsz]; exact k.isLt)
  have hverts_mem : ∀ k : Fin size, s.mem (L.bufBase + 3 * n + k.val) = (lift k).val := fun k =>
    W.hverts_mem k.val k.isLt
  have hlift_inj : Function.Injective lift := fun a b hab =>
    Fin.ext ((djpVertsList_nodup W.D).getElem_inj_iff.mp hab)
  have hlive_iff : ∀ k : Fin size, k.val < liveCount ↔ dead0 (lift k).val = 0 := W.liveVerts_iff
  have hlive_verts : ∀ t < liveCount, ∃ x : Fin n,
      s.mem (L.bufBase + 3 * n + t) = x.val ∧ x ∈ V_i ∧ dead0 x.val = 0 := fun t ht =>
    ⟨_, hverts_mem ⟨t, by omega⟩, hverts_in_Vi _, (hlive_iff ⟨t, by omega⟩).mp ht⟩
  have hverts_in_live : ∀ x ∈ V_i, dead0 x.val = 0 →
      ∃ t < liveCount, s.mem (L.bufBase + 3 * n + t) = x.val := fun x hx hdz => by
    obtain ⟨-, k, hk, hkx, -⟩ := W.hincur_in x hx
    exact ⟨k, (hlive_iff ⟨k, hk⟩).mpr
      ((Fin.ext ((hverts_mem ⟨k, hk⟩).symm.trans hkx) : lift ⟨k, hk⟩ = x) ▸ hdz), hkx⟩
  have hsz_le_n : size ≤ n := le_of_eq_of_le hsz (djp_numSteps_add_one_le W.D)
  have C : EmitCtx L s V_i lift cid := ⟨hwf, hfr, djpWitness_csr W hcsr₀, djpWitness_edges W hin₀,
    fun x => ⟨fun h => by_contra fun hx => hincur₀_ne x x.isLt (W.hincur_out x hx ▸ h),
      fun hx => (W.hincur_in x hx).1⟩, fun x hx => by
      obtain ⟨-, k, hk, hkx, hloc⟩ := W.hincur_in x hx
      exact ⟨⟨k, hk⟩, hloc, Fin.ext ((hverts_mem ⟨k, hk⟩).symm.trans hkx)⟩⟩
  let S : Set ℕ := Set.Ico (L.bufBase + 14 * n) (L.bufBase + 14 * n + 14 * m)
  let degAt (k : ℕ) : ℕ :=
    s.mem (L.offBase + s.mem (L.bufBase + 3 * n + k) + 1) -
      s.mem (L.offBase + s.mem (L.bufBase + 3 * n + k))
  let covAt (k : ℕ) (e : Fin m) : Prop := ∃ r < k,
    s.mem (L.bufBase + 3 * n + r) = (L.es[e.val]'e.isLt).u.val ∨
      s.mem (L.bufBase + 3 * n + r) = (L.es[e.val]'e.isLt).v.val
  let OuterInv (k : ℕ) (a : PartCursor) (st : Memory.State) : Prop := a.idx = k ∧
    ∃ emitted, EmitLog L lift s edgeState0 (InternalTo L V_i) (covAt k) 1
      (L.bufBase + 14 * n + 2 * m) cEdgeLen0 a.count emitted st
  obtain ⟨hcsr1, hcsr2⟩ := L.csr_lt_bufBase
  obtain ⟨hsafe_o, hft_o⟩ := FramedTriple.iterate_sum
    (body := partEmitVertStep) (safe := partEmitVertStepSafe) (d := vertStepD) (S := S)
    (a₀ := ⟨0, cEdgeLen0⟩)
    (fun k => 15 * degAt k + 3) (Q := fun a t => t.frontier = s.frontier ∧ OuterInv liveCount a t)
    OuterInv
    ⟨rfl, [], (EmitLog.init (djpWitness_edgeState W hedge₀)).mono fun _ ⟨_, hr, _⟩ =>
      absurd hr (Nat.not_lt_zero _)⟩
    (fun k hk a st ⟨ha, emitted, h⟩ _ => by
      obtain ⟨uk, huk_eq, huk_in, -⟩ := hlive_verts k hk
      have := uk.isLt; have hst : st.frontier = s.frontier := h.frontier
      have hbelow := h.below (by omega) (by omega)
      have hu : st.mem (L.bufBase + 3 * n + a.idx) = uk := (hbelow _ (by omega)).trans (ha ▸ huk_eq)
      have hstart := hbelow (L.offBase + uk.val) (by omega)
      have hend := hbelow (L.offBase + uk.val + 1) (by omega)
      let start := s.mem (L.offBase + uk.val)
      let deg := s.mem (L.offBase + uk.val + 1) - start
      let covIn (q : ℕ) (e : Fin m) : Prop :=
        covAt k e ∨ ∃ p, start ≤ p ∧ p < start + q ∧ s.mem (L.adjBase + 2 * p + 1) = e.val
      obtain ⟨hsafe_it, hft_it⟩ := FramedTriple.iterate (S := S) (c := 15)
        (body := partEmitEdgeStep) (safe := partEmitEdgeStepSafe)
        (d := ⟨L.adjBase, L.edgeBase, L.bufBase, n, m, cid⟩) (n := deg)
        (a₀ := ⟨start, a.count⟩) (Q := fun b t => a.idx + 1 = k + 1 ∧ ∃ emitted',
          EmitLog L lift s edgeState0 (InternalTo L V_i) (covAt (k + 1)) 1
            (L.bufBase + 14 * n + 2 * m) cEdgeLen0 b.count emitted' t)
        (fun q b t => b.idx = start + q ∧ ∃ emitted, EmitLog L lift s edgeState0 (InternalTo L V_i)
          (covIn q) 1 (L.bufBase + 14 * n + 2 * m) cEdgeLen0 b.count emitted t)
        ⟨rfl, emitted, h.mono fun e he => he.elim id fun ⟨_, h1, h2, _⟩ => absurd h2 (by omega)⟩
        (fun q hq b t ⟨hb, emitted, h⟩ _ => by
          obtain ⟨hs, hft⟩ := partEmitEdgeStep_spec (covered' := covIn (q + 1)) C hclaimed huk_in
            (b := b) (by omega) (by omega) (fun e he => he.elim (fun he => .inl (.inl he))
              fun ⟨p, h1, h2, h3⟩ => (Nat.lt_succ_iff_lt_or_eq.mp h2).imp
                (fun h2 => .inr ⟨p, h1, h2, h3⟩) fun h2 => by subst h2; rw [hb]; exact h3) h
          exact ⟨hs, hft.mono le_rfl fun b' t' ⟨hb', h'⟩ => ⟨by omega, h'⟩⟩)
        (fun b t ⟨_, emitted, h⟩ _ => ⟨by omega, emitted, h.mono fun e ⟨r, hr, hre⟩ => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | hr_eq
          · exact .inl ⟨r, hr, hre⟩
          · subst r
            have huk' := fun x (h' : s.mem (L.bufBase + 3 * n + k) = Fin.val x) =>
              (Fin.ext (h'.symm.trans huk_eq) : x = uk)
            rcases hre with h' | h'
            · obtain ⟨p, h1, h2, -, h3⟩ := C.csr.exists_slot uk _ e (.inl ⟨huk' _ h', rfl⟩)
              exact .inr ⟨p, h1, by omega, h3⟩
            · obtain ⟨p, h1, h2, -, h3⟩ := C.csr.exists_slot uk _ e (.inr ⟨huk' _ h', rfl⟩)
              exact .inr ⟨p, h1, by omega, h3⟩⟩)
      refine ⟨?_, ?_⟩
      · rw [partEmitVertStepSafe_def]; dsimp only [vertStepD]; rw [hu, hstart, hend]
        exact ⟨h16, by fits [L.hfit_end], by omega, by omega, C.csr.off_mono uk, hsafe_it⟩
      · obtain ⟨_, _, -, -, hft_it_eq, -, hpost⟩ := hft_it.exists_eq
        rw [partEmitVertStep_def]; dsimp only [vertStepD, degAt]; rw [huk_eq]
        framed_triple [hu, hstart, hend])
    fun _ _ h _ => ⟨h.2.elim fun _ h => h.frontier, h⟩
  obtain ⟨hvh_o, hcost_o, -, hS_o, -, emittedIdx, h⟩ :=
    FramedTriple.realization_of_frontier_eq hft_o
  obtain ⟨compLocal, hhold, hmap⟩ := h.out
  have hrem_sub := remDeg_sub_tree_eq L.offBase L.bufBase size liveCount s.mem V_i dead0 lift
    hlift_inj hlive_le hverts_mem hlive_verts hverts_in_live
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    smul_eq_mul] at hcost_o
  dsimp only [degAt] at hcost_o; rw [hrem_sub] at hcost_o
  have hemit_iff : ∀ eIdx : Fin m, eIdx ∈ emittedIdx ↔
      edgeState0 eIdx.val = 0 ∧ (L.es[eIdx.val]'eIdx.isLt).u ∈ V_i ∧
        (L.es[eIdx.val]'eIdx.isLt).v ∈ V_i := fun eIdx => by
    refine ⟨h.sub eIdx, fun ⟨he0, hu_in, hv_in⟩ => h.cov eIdx he0 ⟨hu_in, hv_in⟩ ?_⟩
    rcases W.internal_edge_has_live_endpoint hsimp eIdx hu_in hv_in with h_a | h_a
    · obtain ⟨t, ht_lt, ht_m⟩ := hverts_in_live _ hu_in h_a; exact ⟨t, ht_lt, .inl ht_m⟩
    · obtain ⟨t, ht_lt, ht_m⟩ := hverts_in_live _ hv_in h_a; exact ⟨t, ht_lt, .inr ht_m⟩
  have hprog_eq : partEmitComp ⟨vertStepD, hitPrev, size, cEdgeLen0⟩ =
      iterate partEmitVertStep vertStepD liveCount ⟨0, cEdgeLen0⟩ := by
    rw [partEmitComp_def]; dsimp only [liveCount]; split_ifs <;> rfl
  have hcard := h.card_eq one_ne_zero
  dsimp only; rw [hprog_eq]; dsimp only [m, vertStepD, V_i, liveCount] at hcost_o hcard ⊢
  refine ⟨by rw [partEmitCompSafe_def]; exact ⟨h16, hhit_sub, by simpa [liveCount] using hsafe_o⟩,
    hvh_o, h.frontier, wellFormed_clientState hwf hvh_o, h.changed fun x hx => by
      have := hS_o x hx; simp only [S, Set.mem_Ico] at this; omega, h.le, by omega,
    emittedIdx, compLocal, h.nodup, by rw [← h.len]; simpa using congrArg List.length hmap, hhold,
    hmap, hemit_iff, h.state, by omega⟩

/-! ## Corrupted-Edge Emission, Dead-Vertex Marking, and Round Metadata -/

private theorem partEmitCorrLoop_spec {w n : ℕ} (L : PartLayout w n)
    (numCorr mcLen0 cEdgeLen : ℕ) (corrIds : List (Fin L.es.length))
    (edgeState1 : ℕ → ℕ) (s : Memory.State)
    (hwf : Memory.WellFormed w s) (hfr : s.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hin : HoldsIndexedEdges L.edgeBase L.es s.mem)
    (hcorr : corrIds.map Fin.val =
      (List.range numCorr).map fun t => s.mem (L.bufBase + 14 * n + L.es.length + t))
    (hest1 : ∀ i < L.es.length, s.mem (L.bufBase + 14 * n + i) = edgeState1 i)
    (hclaim : cEdgeLen + mcLen0 ≤
      (Finset.univ.filter (fun i : Fin L.es.length => edgeState1 i.val ≠ 0)).card)
    (hnum_le : numCorr ≤ L.es.length) :
    let m := L.es.length
    let d : PartEmitCorrLoopArgs := ⟨⟨L.edgeBase, L.bufBase, n, m⟩, numCorr, mcLen0⟩
    let prog := partEmitCorrLoop d
    let mRes := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    partEmitCorrLoopSafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    (∀ x, s'.mem x ≠ s.mem x →
      (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + m) ∨
      (L.bufBase + 14 * n + 6 * m + 4 * mcLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 6 * m + 4 * mRes.count)) ∧
    mcLen0 ≤ mRes.count ∧ mRes.count ≤ mcLen0 + numCorr ∧ memoryCost prog s ≤ 11 * numCorr ∧
    ∃ corrEmitted : List (Fin m),
      corrEmitted.Nodup ∧ corrEmitted.length = mRes.count - mcLen0 ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 6 * m + 4 * mcLen0)
        (corrEmitted.map fun eIdx => L.es[eIdx.val]'eIdx.isLt) s'.mem ∧
      (∀ eIdx : Fin m, eIdx ∈ corrEmitted ↔ eIdx ∈ corrIds ∧ edgeState1 eIdx.val = 0) ∧
      (∀ i < m, s'.mem (L.bufBase + 14 * n + i) =
        if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ corrEmitted then 2 else edgeState1 i) ∧
      cEdgeLen + mRes.count ≤
        (Finset.univ.filter (fun i : Fin m => s'.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card := by
  let m := L.es.length
  let stepD : PartEdgeBufEnv := ⟨L.edgeBase, L.bufBase, n, m⟩
  have h16 := L.h16
  have hed_buf := L.edge_lt_bufBase
  have hcorr_len : corrIds.length = numCorr := by simpa using congrArg List.length hcorr
  let S : Set ℕ := Set.Ico (L.bufBase + 14 * n) (L.bufBase + 14 * n + 14 * m)
  -- The first `r` collected corrupted edges.
  let covAt (r : ℕ) (e : Fin m) : Prop := ∃ q < r, corrIds[q]? = some e
  let Inv (r : ℕ) (a : PartCursor) (st : Memory.State) : Prop :=
    a.idx = r ∧ a.count ≤ mcLen0 + r ∧ ∃ corrEmitted, EmitLog L id s edgeState1 (· ∈ corrIds)
      (covAt r) 2 (L.bufBase + 14 * n + 6 * m) mcLen0 a.count corrEmitted st
  have hstep : ∀ r < numCorr, ∀ a st, Inv r a st → Memory.Modifies S s st →
      partEmitCorrStepSafe w (stepD, a) st ∧
      Memory.FramedTriple w st (partEmitCorrStep (stepD, a)) 11 S (Inv (r + 1)) := by
    rintro r hr a st ⟨rfl, hcnt, ce, h⟩ -
    have hst : st.frontier = s.frontier := h.frontier
    have hbelow := h.below (by omega) (by omega)
    have hcount := h.count_le two_ne_zero (k := cEdgeLen) (by omega)
    let e₀ : Fin m := corrIds[a.idx]'(by omega)
    have := e₀.isLt
    have := L.hfit_end
    have hcorr_at : st.mem (L.bufBase + 14 * n + m + a.idx) = e₀ := by
      rw [h.frame.2 _ (by omega) (by simp only [Set.mem_union, Set.mem_Ico]; omega)]
      simpa [hr, hcorr_len, e₀, m] using (congrArg (·[a.idx]?) hcorr).symm
    have hcov : ∀ e, covAt (a.idx + 1) e → covAt a.idx e ∨ e = e₀ := fun e ⟨q, hq, he⟩ =>
      (Nat.lt_succ_iff_lt_or_eq.mp hq).imp (fun hq => ⟨q, hq, he⟩) fun hq => by
        subst hq; exact (Option.some_inj.mp ((List.getElem?_eq_getElem _).symm.trans he)).symm
    rw [partEmitCorrStepSafe_def, partEmitCorrStep_def]; dsimp only [stepD]; rw [hcorr_at]
    by_cases hz : st.mem (L.bufBase + 14 * n + e₀.val) = 0
    · let t₁ : Memory.State := ⟨Function.update st.mem (L.bufBase + 14 * n + e₀.val) 2, st.frontier⟩
      have hb₁ : ∀ x < L.bufBase + 14 * n, t₁.mem x = s.mem x := fun x hx => by
        dsimp only [t₁]; rw [Function.update_of_ne (by omega)]; exact hbelow x hx
      have hcp := partCopyIndexedEdge_framed L (t := t₁) (e := e₀)
        (dst := L.bufBase + 14 * n + 6 * m) (c := a.count)
        ((partCongrEdges_of_agree_buf L fun x hx => hb₁ x (by omega)).1 hin)
        (fun x hx => (hb₁ x (by omega)).symm ▸ hwf.mem_fits x) (by dsimp only [t₁]; omega)
        (by dsimp only [t₁]; omega)
      obtain ⟨_, t₂, -, -, hcp_eq, hm₂, hfr₂, hhold⟩ := hcp.exists_eq
      refine ⟨⟨h16, by fits, by fits, by fits, by omega, by omega, fun _ => by
        rw [partCopyIndexedEdgeSafe_def]; dsimp only [t₁]; exact ⟨h16, by omega, by omega⟩⟩, ?_⟩
      framed_triple [hcorr_at, ite_eq_left hz]
      refine ⟨rfl, by dsimp only; omega, _, h.snoc two_ne_zero (by omega) hz
        (List.getElem_mem _) hcov (by omega) hfr₂ (Set.insert_eq _ _ ▸
          (Memory.Modifies.write st _ 2).union hm₂) ?_ rfl hhold⟩
      rw [hm₂.2 _ (by dsimp only [t₁]; omega) (by simp only [Set.mem_Ico]; omega)]
      exact Function.update_self ..
    · refine ⟨⟨h16, by fits, by fits, by fits, by omega, by omega, fun h0 => absurd h0 hz⟩, ?_⟩
      framed_triple [hcorr_at, ite_eq_right hz]
      exact ⟨rfl, by dsimp only; omega, ce,
        h.skip (fun h0 _ => h.mem_of_ne_zero h0 hz) hcov⟩
  obtain ⟨hsafe_it, hft⟩ := FramedTriple.iterate (a₀ := ⟨0, mcLen0⟩)
    (Q := fun a t => t.frontier = s.frontier ∧ Inv numCorr a t) Inv
    (by exact ⟨rfl, by dsimp only; omega, [], (EmitLog.init hest1).mono fun _ ⟨_, hq, _⟩ =>
      absurd hq (Nat.not_lt_zero _)⟩) hstep fun _ _ h _ => ⟨h.2.2.elim fun _ h => h.frontier, h⟩
  obtain ⟨hvh_it, hcost_it, -, hS, -, hcnt, corrEmitted, h⟩ :=
    FramedTriple.realization_of_frontier_eq hft
  obtain ⟨out, hhold, hmap⟩ := h.out
  have hcard := h.card_eq two_ne_zero
  dsimp only; rw [partEmitCorrLoop_def]; dsimp only
  refine ⟨by rw [partEmitCorrLoopSafe_def]; exact ⟨h16, hsafe_it⟩, hvh_it, h.frontier,
    wellFormed_clientState hwf hvh_it, h.changed fun x hx => by
      have := hS x hx; simp only [S, Set.mem_Ico] at this; omega, h.le, hcnt, hcost_it,
    corrEmitted, h.nodup, h.len, by simpa [← hmap] using hhold, fun e => ⟨fun he =>
      (h.sub e he).symm, fun ⟨he, he0⟩ => h.cov e he0 he ?_⟩, h.state, by
      have := h.le; dsimp only [stepD, m] at hcard this ⊢; omega⟩
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp he
  exact ⟨q, by rw [← hcorr_len]; exact (List.getElem?_eq_some_iff.mp hq).1, hq⟩


/-- Specification of dead-vertex and lift-array marking (`partMarkDeadLoop`). -/
theorem partMarkDeadLoop_spec {w n : ℕ} (L : PartLayout w n)
    (size cLiftLen0 : ℕ) (lift : Fin size → Fin n) (dead0 : ℕ → ℕ) (s : Memory.State)
    (hwf : Memory.WellFormed w s) (hfr : s.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hsz_le : size ≤ n) (hcl_le : cLiftLen0 + size ≤ 2 * n)
    (hverts : ∀ k : Fin size, s.mem (L.bufBase + 3 * n + k.val) = (lift k).val)
    (hdead : ∀ x < n, s.mem (L.bufBase + x) = dead0 x) :
    let d : PartMarkDeadLoopArgs := ⟨⟨L.bufBase, n⟩, size, cLiftLen0⟩
    let prog := partMarkDeadLoop d
    let lRes := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    partMarkDeadLoopSafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    (∀ x, s'.mem x ≠ s.mem x →
      (L.bufBase ≤ x ∧ x < L.bufBase + n) ∨
      (L.bufBase + 4 * n + cLiftLen0 ≤ x ∧ x < L.bufBase + 4 * n + lRes.count)) ∧
    lRes.count = cLiftLen0 + size ∧ memoryCost prog s ≤ 3 * size ∧
    (∀ k : Fin size, s'.mem (L.bufBase + 4 * n + cLiftLen0 + k.val) = (lift k).val) ∧
    (∀ x : Fin n, s'.mem (L.bufBase + x.val) =
      if ∃ k : Fin size, lift k = x then 1 else dead0 x.val) := by
  have h16 := L.h16; have hfit := L.hfit_end
  obtain ⟨hsafe, hft⟩ := Memory.FramedTriple.iterate (w := w) (s := s) (body := partMarkDeadStep)
    (safe := partMarkDeadStepSafe) (d := ⟨L.bufBase, n⟩) (n := size) (a₀ := ⟨0, cLiftLen0⟩) (c := 3)
    (S := {x | (L.bufBase ≤ x ∧ x < L.bufBase + n) ∨
      (L.bufBase + 4 * n + cLiftLen0 ≤ x ∧ x < L.bufBase + 4 * n + (cLiftLen0 + size))})
    (Q := fun a t => t.frontier = s.frontier ∧ a.count = cLiftLen0 + size ∧
      (∀ k : Fin size, t.mem (L.bufBase + 4 * n + cLiftLen0 + k.val) = (lift k).val) ∧
      ∀ x : Fin n, t.mem (L.bufBase + x.val) =
        if ∃ k : Fin size, lift k = x then 1 else dead0 x.val)
    (fun t a st => a.idx = t ∧ a.count = cLiftLen0 + t ∧ st.frontier = s.frontier ∧
      (∀ k : Fin size, k.val < t → st.mem (L.bufBase + 4 * n + cLiftLen0 + k.val) = (lift k).val) ∧
      ∀ x : Fin n, st.mem (L.bufBase + x.val) =
        if ∃ k : Fin size, k.val < t ∧ lift k = x then 1 else dead0 x.val)
    ⟨rfl, rfl, rfl, fun _ h => by omega, fun x => by simp [hdead x.val x.isLt]⟩
    (fun t ht a st ⟨ha1, ha2, hst_fr, hcl_vals, hdead_vals⟩ ⟨_, hframe⟩ => by
      let kFin : Fin size := ⟨t, ht⟩; let vk : Fin n := lift kFin; have hvk := vk.isLt
      have hv_eq : st.mem (L.bufBase + 3 * n + a.idx) = vk.val :=
        (hframe _ (by omega) (by region_omega)).trans (ha1 ▸ hverts kFin)
      have hvfit : Fits w (st.mem (L.bufBase + 3 * n + a.idx)) := hv_eq ▸ hfit.of_le (by omega)
      refine ⟨by rw [partMarkDeadStepSafe_def]; dsimp only; exact ⟨h16, by fits, by fits, by omega,
        by omega, by omega⟩, ?_⟩
      rw [partMarkDeadStep_def]; framed_triple
      simp only [hv_eq]
      refine ⟨by omega, by omega, hst_fr, fun k hk => ?_, fun x => ?_⟩
      · by_cases hkt : k.val = t
        · update_simp
          exact congrArg (fun k => (lift k).val) (Fin.ext hkt.symm : kFin = k)
        · update_simp
          exact hcl_vals k (by omega)
      · by_cases hxv : x = vk
        · subst hxv
          update_simp
          rw [ite_eq_left ⟨kFin, by simp [kFin], rfl⟩]
        · have := Fin.val_ne_of_ne hxv
          update_simp
          rw [hdead_vals x]
          refine if_congr ⟨fun ⟨k, hk1, hkx⟩ => ⟨k, by omega, hkx⟩, fun ⟨k, hk1, hkx⟩ =>
            ⟨k, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk1) fun hkt => hxv ?_, hkx⟩⟩ rfl rfl
          exact hkx.symm.trans (congrArg lift (Fin.ext hkt)))
    fun a t h _ => ⟨h.2.2.1, h.2.1, fun k => h.2.2.2.1 k k.isLt, fun x => by
      simpa using h.2.2.2.2 x⟩
  rw [← partMarkDeadLoop_def ⟨⟨L.bufBase, n⟩, size, cLiftLen0⟩] at hft
  obtain ⟨hv, hc, hfr', hS, hcnt, hcl', hdead'⟩ := FramedTriple.realization_of_frontier_eq hft
  exact ⟨by rw [partMarkDeadLoopSafe_def]; exact ⟨h16, hsafe⟩, hv, hfr',
    wellFormed_clientState hwf hv, fun x hx => by rw [hcnt]; exact hS x hx, hcnt, hc, hcl', hdead'⟩

/-- Specification of round metadata writes (`partWriteRoundMeta`). -/
theorem partWriteRoundMeta_spec {w n : ℕ} (L : PartLayout w n)
    (numComps size cLen cEdgeBase cLiftBase : ℕ) (s : Memory.State)
    (hwf : Memory.WellFormed w s) (hfr : s.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hnc : numComps < n) (hsz_fit : Fits w size) (hcl_fit : Fits w cLen)
    (hce_fit : Fits w cEdgeBase) (hclf_fit : Fits w cLiftBase) :
    let d : PartWriteRoundMetaArgs := ⟨L.bufBase, n, numComps, size, cLen, cEdgeBase, cLiftBase⟩
    let prog := partWriteRoundMeta d
    let s' := (Memory.spec 0).clientState s prog
    partWriteRoundMetaSafe w d s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
    (∀ x, s'.mem x ≠ s.mem x →
      (L.bufBase + 6 * n + 3 * numComps ≤ x ∧ x < L.bufBase + 6 * n + 3 * (numComps + 1)) ∨
      x = L.bufBase + 9 * n + numComps) ∧
    memoryCost prog s = 4 ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps) = size ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps + 1) = cLen ∧
    s'.mem (L.bufBase + 6 * n + 3 * numComps + 2) = cEdgeBase ∧
    s'.mem (L.bufBase + 9 * n + numComps) = cLiftBase := by
  have h16 := L.h16
  obtain ⟨hv, -, hfr', hS, h0, h1, h2, h3⟩ :=
    FramedTriple.realization_of_frontier_eq (w := w) (s := s) (c := 4)
    (p := partWriteRoundMeta ⟨L.bufBase, n, numComps, size, cLen, cEdgeBase, cLiftBase⟩)
    (S := {x | (L.bufBase + 6 * n + 3 * numComps ≤ x ∧ x < L.bufBase + 6 * n + 3 * (numComps + 1)) ∨
      x = L.bufBase + 9 * n + numComps})
    (Q := fun _ t => t.mem (L.bufBase + 6 * n + 3 * numComps) = size ∧
      t.mem (L.bufBase + 6 * n + 3 * numComps + 1) = cLen ∧
      t.mem (L.bufBase + 6 * n + 3 * numComps + 2) = cEdgeBase ∧
      t.mem (L.bufBase + 9 * n + numComps) = cLiftBase) (by
    rw [partWriteRoundMeta_def]; framed_triple
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> update_simp)
  refine ⟨by rw [partWriteRoundMetaSafe_def]; dsimp only; exact ⟨h16, by omega, by omega⟩, hv, hfr',
    wellFormed_clientState hwf hv, hS, ?_, h0, h1, h2, h3⟩
  simp [partWriteRoundMeta_def, memoryCost_bind', memoryCost_write, client_simps]

/-- Specification of corrupted-item collection and `M_C` edge emission in `partRoundFinish`. -/
theorem partRoundFinish_corr_spec {w n : ℕ} (L : PartLayout w n)
    (ic0 nc0 mcLen0 cEdgeLen : ℕ) (h₀ : SHHandle) (roots : List SHTree)
    (created : ℕ → ℕ) (edgeState1 : ℕ → ℕ) (s₁ : Memory.State)
    (hsh₁ : SHInv w ic0 nc0 (2 * L.es.length) (4 * L.es.length) h₀ roots created s₁)
    (hfr₁ : s₁.frontier = L.bufBase + (14 * n + 14 * L.es.length))
    (hib₀ : h₀.itemBase = L.itemBase) (hnb₀ : h₀.nodeBase = L.nodeBase)
    (hrt₀ : h₀.rankThreshold = partRankThreshold)
    (hin₁ : HoldsIndexedEdges L.edgeBase L.es s₁.mem)
    (hest₁ : ∀ i < L.es.length, s₁.mem (L.bufBase + 14 * n + i) = edgeState1 i)
    (hent_id : ∀ p ∈ forestEntries roots, ∃ eIdx : Fin L.es.length, p.1.val = eIdx.val)
    (hclaim : cEdgeLen + mcLen0 ≤
      (Finset.univ.filter (fun i : Fin L.es.length => edgeState1 i.val ≠ 0)).card) :
    let m := L.es.length
    let pCorr := shCollectCorrupted (h₀, nc0, L.bufBase + 14 * n + m, 0, 2 * m)
    let numCorr := (Memory.spec 0).clientResult s₁ pCorr
    let s₂ := (Memory.spec 0).clientState s₁ pCorr
    let pMc := partEmitCorrLoop ⟨⟨L.edgeBase, L.bufBase, n, m⟩, numCorr, mcLen0⟩
    let mRes := (Memory.spec 0).clientResult s₂ pMc
    let s₃ := (Memory.spec 0).clientState s₂ pMc
    shCollectCorruptedSafe w (h₀, nc0, L.bufBase + 14 * n + m, 0, 2 * m) s₁ ∧
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ pCorr) ∧
    partEmitCorrLoopSafe w ⟨⟨L.edgeBase, L.bufBase, n, m⟩, numCorr, mcLen0⟩ s₂ ∧
    (Memory.spec w).ValidHistory s₂ ((Memory.spec w).clientHistory s₂ pMc) ∧
    s₃.frontier = s₁.frontier ∧ Memory.WellFormed w s₃ ∧
    SHInv w ic0 nc0 (2 * m) (4 * m) h₀ roots created s₃ ∧
    mcLen0 ≤ mRes.count ∧ 16 * (mRes.count - mcLen0) ≤ h₀.itemCount - ic0 ∧
    memoryCost pCorr s₁ + memoryCost pMc s₂ ≤ 20 * (h₀.itemCount - ic0) ∧
    (∀ x, s₃.mem x ≠ s₁.mem x →
      (L.bufBase + 14 * n ≤ x ∧ x < L.bufBase + 14 * n + 2 * m) ∨
      (L.bufBase + 14 * n + 6 * m + 4 * mcLen0 ≤ x ∧
        x < L.bufBase + 14 * n + 6 * m + 4 * mRes.count)) ∧
    ∃ (corrIds corrEmitted : List (Fin m)),
      corrEmitted.Nodup ∧ corrEmitted.length = mRes.count - mcLen0 ∧
      HoldsIndexedEdges (L.bufBase + 14 * n + 6 * m + 4 * mcLen0)
        (corrEmitted.map fun eIdx => L.es[eIdx.val]'eIdx.isLt) s₃.mem ∧
      (∀ eIdx : Fin m, eIdx ∈ corrEmitted ↔ eIdx ∈ corrIds ∧ edgeState1 eIdx.val = 0) ∧
      (∀ i < m, s₃.mem (L.bufBase + 14 * n + i) =
        if ∃ hlt : i < m, (⟨i, hlt⟩ : Fin m) ∈ corrEmitted then 2 else edgeState1 i) ∧
      cEdgeLen + mRes.count ≤
        (Finset.univ.filter (fun i : Fin m => s₃.mem (L.bufBase + 14 * n + i.val) ≠ 0)).card ∧
      (∀ eIdx ∈ corrEmitted, edgeState1 eIdx.val = 0) ∧
      (∀ eIdx : Fin m, edgeState1 eIdx.val = 0 → eIdx ∉ corrEmitted →
        ∀ p ∈ forestEntries roots, p.1.val = eIdx.val → p.2 ≤ p.1.origKey) := by
  let m := L.es.length
  let corrPairs := (forestEntries roots).filter (fun p => decide (p.1.origKey < p.2))
  have hcorr_pow := shInv_corrupted_le hsh₁; rw [hrt₀] at hcorr_pow
  have hic_le := hsh₁.ic_max
  have hcorr_le16 : 16 * corrPairs.length ≤ h₀.itemCount - ic0 := by
    dsimp only [corrPairs, partRankThreshold] at hcorr_pow ⊢; omega
  have hcorr := shCollectCorrupted_spec (w := w) (ic₀ := ic0) (nc₀ := nc0)
    (maxItems := 2 * m) (maxNodes := 4 * m)
    (outBase := L.bufBase + 14 * n + m) (outCount := 0) (outCap := m) (fuel := 2 * m)
    hsh₁ (by omega) (by simpa using (by omega : corrPairs.length ≤ m)) (by rw [hfr₁]; omega)
    (by fits [L.hfit_end]) fun a _ _ hp => by have := L.inSHPool_lt_bufBase hib₀ hnb₀ hp; omega
  dsimp only at hcorr
  generalize h_numCorr : (Memory.spec 0).clientResult s₁
    (shCollectCorrupted (h₀, nc0, L.bufBase + 14 * n + m, 0, 2 * m)) = numCorr at *
  generalize h_s2 : (Memory.spec 0).clientState s₁
    (shCollectCorrupted (h₀, nc0, L.bufBase + 14 * n + m, 0, 2 * m)) = s₂ at *
  rcases hcorr with ⟨hvh2, hsafe2, hncorr_eq, hfr2, hmod2, hsh_s2, hperm2, hcost2⟩
  have hcorr_len_eq : numCorr = corrPairs.length := by simpa using hncorr_eq
  let corrVals := (List.range numCorr).map (fun i => s₂.mem (L.bufBase + 14 * n + m + i))
  have hvals_perm : corrVals.Perm (corrPairs.map fun p => p.1.val) := by
    simpa [corrVals, Nat.sub_zero, Nat.add_zero] using hperm2
  have hvals_lt : ∀ x ∈ corrVals, x < m := fun x hx =>
    let ⟨p, hp, hpx⟩ := List.mem_map.mp (hvals_perm.subset hx)
    let ⟨eIdx, he_id⟩ := hent_id p (List.mem_filter.mp hp).1
    hpx ▸ he_id ▸ eIdx.isLt
  obtain ⟨corrIds, hcorr_map⟩ := finList_of_natList corrVals hvals_lt
  have hs2_agree : ∀ x, ¬(L.bufBase + 14 * n + m ≤ x ∧ x < L.bufBase + 14 * n + m + numCorr) →
      s₂.mem x = s₁.mem x := fun x hx => by_contra fun hne => hx (by simpa using hmod2 x hne)
  have hemitCorr := partEmitCorrLoop_spec L numCorr mcLen0 cEdgeLen corrIds edgeState1 s₂
    hsh_s2.wf (hfr2.trans hfr₁)
    ((partCongrEdges_of_agree_buf L fun x _ => hs2_agree x (by omega)).1 hin₁)
    hcorr_map (fun i hi => (hs2_agree _ (by omega)).trans (hest₁ i hi)) hclaim (by omega)
  dsimp only at hemitCorr
  generalize h_mRes : (Memory.spec 0).clientResult s₂
    (partEmitCorrLoop ⟨⟨L.edgeBase, L.bufBase, n, m⟩, numCorr, mcLen0⟩) = mRes at *
  generalize h_s3 : (Memory.spec 0).clientState s₂
    (partEmitCorrLoop ⟨⟨L.edgeBase, L.bufBase, n, m⟩, numCorr, mcLen0⟩) = s₃ at *
  rcases hemitCorr with ⟨hsafe3, hvh3, hfr3, hwf3, hmod3, hmc_ge, hmc_le, hcost3,
    corrEmitted, hnd_corr, hlen_corr, hhold_corr, hcorr_iff, hest3, hclaim3⟩
  dsimp only [m] at *
  have hsh_s3 := partCongrSh_of_mod_ge L hib₀ hnb₀ hsh_s2 hwf3 hfr3 fun x hx => by
    rcases hmod3 x hx with h | h <;> omega
  rw [h_numCorr, h_s2, h_mRes, h_s3]
  refine ⟨hsafe2, hvh2, hsafe3, hvh3, hfr3.trans hfr2, hwf3, hsh_s3, hmc_ge, by omega, by omega,
    fun x hx => if hx2 : s₃.mem x = s₂.mem x then .inl (by have := hmod2 x (hx2 ▸ hx); omega)
      else (hmod3 x hx2).imp_left fun h => by omega,
    corrIds, corrEmitted, hnd_corr, hlen_corr, hhold_corr,
    hcorr_iff, hest3, hclaim3, fun eIdx he => ((hcorr_iff eIdx).mp he).2,
    fun eIdx he1 hnot_ce p hp he_eq => by_contra fun hlt => ?_⟩
  have hmem_v : eIdx.val ∈ corrVals := hvals_perm.mem_iff.mpr
    (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (Nat.lt_of_not_ge hlt)⟩, he_eq⟩)
  obtain ⟨e', he', he'_eq⟩ := List.mem_map.mp (hcorr_map.symm ▸ hmem_v)
  exact hnot_ce ((hcorr_iff eIdx).mpr ⟨Fin.ext he'_eq ▸ he', he1⟩)

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
