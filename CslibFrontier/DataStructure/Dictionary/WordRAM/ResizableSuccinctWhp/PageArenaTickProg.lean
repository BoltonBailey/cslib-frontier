/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaOpsProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Deamortized Background Rebalance Ticks (`PageArenaTickProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations, adapting the deamortized background promotion and
demotion ticks of `PagePairState` (`PagePairState.tick` and `iterSwaps PagePairState.tick fuel`)
to concrete Word-RAM programs over `PageArenaLayout`. It does not yet expose the full resizable
dictionary API (`append`, `popBack`, `query`).

Specifically, it defines `pageTickBoundedProg` (bounded by `≤ 80` memory operations) and
`pageRunTicksBatchProg` (bounded by `≤ 80 * fuel` memory operations) atop `PageArenaOpsProg`,
certified with `RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and
`Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageTickBoundedProg`,
  `pageRunTicksBatchProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageTick`,
  `rwConfined_pageTickBoundedProg`, `pageTickBoundedProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageRunTicksBatch`,
  `rwConfined_pageRunTicksBatchProg`, `pageRunTicksBatchProg_framedTriple`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Background Promotion & Demotion Step Programs -/

private theorem rwConfined_pageWriteJobProg {L : PageArenaLayout} {jk js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hW : L.metaSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteJobProg L.hdrBase jk js jc) :=
  rwConfined_pageWriteScalarTripleProg (hdr_mem_of_meta_sub hW (k := 9) (by decide))
    (hdr_mem_of_meta_sub hW (k := 10) (by decide)) (hdr_mem_of_meta_sub hW (k := 11) (by decide))

private def pageWriteSideMetaProg (hb sb qv rv thv : ℕ) : Memory.Prog Unit :=
  let a₁ := hb + if sb = 0 then 3 else 4
  let a₂ := hb + if sb = 0 then 5 else 6
  let a₃ := hb + if sb = 0 then 7 else 8
  pageWriteScalarTripleProg ((a₁, (a₂, a₃)), (qv, (rv, thv)))

private theorem rwConfined_pageWriteSideMetaProg {L : PageArenaLayout} {sb qv rv thv : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hW : L.metaSet ⊆ W) :
    Memory.RWConfined R W s (pageWriteSideMetaProg L.hdrBase sb qv rv thv) :=
  rwConfined_pageWriteScalarTripleProg
    (hdr_mem_of_meta_sub hW (by split_ifs <;> decide))
    (hdr_mem_of_meta_sub hW (by split_ifs <;> decide))
    (hdr_mem_of_meta_sub hW (by split_ifs <;> decide))

/-- Confine reads of a scalar header pair read followed by a continuation `k` to `R ⊇ L.metaSet`.
-/
theorem rwConfined_readHdrPair_bind {L : PageArenaLayout} {i j : ℕ} {R W : Set ℕ}
    {s : Memory.State} {α : Type} {k : ℕ × ℕ → Memory.Prog α} (hR : L.metaSet ⊆ R)
    (hi : i < 14) (hj : j < 14)
    (hk : Memory.RWConfined R W s (k (s.mem (L.hdrBase + i), s.mem (L.hdrBase + j)))) :
    Memory.RWConfined R W s (pageReadScalarPairProg (L.hdrBase + i, L.hdrBase + j) >>= k) :=
  Memory.RWConfined.bind_same
    ((rwConfined_pageReadScalarPairProg _ _ (hdr_mem_of_meta_sub hR hi)
      (hdr_mem_of_meta_sub hR hj)).mono Set.Subset.rfl (Set.empty_subset _))
    ((clientState_pageReadScalarPairProg ..).symm ▸ hk)

private theorem extractPageUnperm_writeSideMeta {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) (qv rv thv : ℕ) :
    let sb := if side then 1 else 0
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + if sb = 0 then 3 else 4) qv)
      (L.hdrBase + if sb = 0 then 5 else 6) rv)
      (L.hdrBase + if sb = 0 then 7 else 8) thv
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          fullPages := Function.update (extractPagePair L mem).fullPages side qv
          tailCount := Function.update (extractPagePair L mem).tailCount side rv
          tailHead := Function.update (extractPagePair L mem).tailHead side thv } } := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hout {A : Set ℕ} (hA : Disjoint L.hdrSet A) {a : ℕ} (ha : a ∈ A) :
      Function.update (Function.update (Function.update mem
        (L.hdrBase + if (if side then 1 else 0) = 0 then 3 else 4) qv)
        (L.hdrBase + if (if side then 1 else 0) = 0 then 5 else 6) rv)
        (L.hdrBase + if (if side then 1 else 0) = 0 then 7 else 8) thv a = mem a := by
    have hno (k : ℕ) (hk : k < 14) : a ≠ L.hdrBase + k := fun heq =>
      Set.disjoint_right.mp hA ha (heq ▸ ⟨Nat.le_add_right _ _, by omega⟩)
    rw [Function.update_of_ne (hno _ (by cases side <;> decide)),
      Function.update_of_ne (hno _ (by cases side <;> decide)),
      Function.update_of_ne (hno _ (by cases side <;> decide))]
  refine extractPageUnperm_of_sideMeta
    (fun k _ hk => by
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero] <;>
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)])
    (fun _ hd => readPacked_congr hw (fun _ ha => hout hvL.hdisjHdrDir ha) hd)
    (fun _ ht => readPacked_congr hw (fun _ ha => hout hvL.hdisjHdrTail ha) ht) ?_ ?_ ?_ <;>
    · ext s
      cases side <;> cases s <;> simp [extractPagePair, Function.update]

private theorem side_if_eq {α : Type*} (side : Bool) (a b : α) :
    (if (if side then 1 else 0) = 0 then a else b) = if side then b else a := by
  cases side <;> rfl

private theorem bool_rec_eq_ite (b : Bool) : Bool.rec 0 1 b = if b then 1 else 0 := by
  cases b <;> rfl

private theorem hdr_pair_defs (L : PageArenaLayout) (mem : ℕ → ℕ) (side : Bool) :
    mem (L.hdrBase + 3) = (extractPagePair L mem).fullPages false ∧
    mem (L.hdrBase + 4) = (extractPagePair L mem).fullPages true ∧
    (if side then mem (L.hdrBase + 4) else mem (L.hdrBase + 3)) =
      (extractPagePair L mem).fullPages side ∧
    mem (L.hdrBase + 3) + mem (L.hdrBase + 4) = (extractPagePair L mem).totalPages ∧
    (if side then mem (L.hdrBase + 6) else mem (L.hdrBase + 5)) =
      (extractPagePair L mem).tailCount side ∧
    (if side then mem (L.hdrBase + 8) else mem (L.hdrBase + 7)) =
      (extractPagePair L mem).tailHead side :=
  ⟨rfl, rfl, by cases side <;> rfl, rfl, by cases side <;> rfl, by cases side <;> rfl⟩

private theorem hdrReadPairs {L : PageArenaLayout} {s : Memory.State}
    (hfr : L.inFrontier s.frontier) :
    Memory.FramedTriple L.w s (pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4))
      2 ∅ (fun r t => r = (s.mem (L.hdrBase + 3), s.mem (L.hdrBase + 4)) ∧ t = s) ∧
    Memory.FramedTriple L.w s (pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6))
      2 ∅ (fun r t => r = (s.mem (L.hdrBase + 5), s.mem (L.hdrBase + 6)) ∧ t = s) ∧
    Memory.FramedTriple L.w s (pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8))
      2 ∅ (fun r t => r = (s.mem (L.hdrBase + 7), s.mem (L.hdrBase + 8)) ∧ t = s) :=
  have hhdr := hfr.1
  ⟨pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega) (by omega),
    pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega) (by omega),
    pageReadScalarPairProg_framedTriple (w := L.w) (s := s) (by omega) (by omega)⟩

private theorem pageWriteSideMetaProg_framedTriple {L : PageArenaLayout} {qv rv thv : ℕ}
    {S : Set ℕ} {s : Memory.State} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (side : Bool) (hq : Fits L.w qv) (hr_fit : Fits L.w rv) (hth : Fits L.w thv)
    (hsub : L.hdrSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteSideMetaProg L.hdrBase (if side then 1 else 0) qv rv thv)
      3 S fun r t => r = () ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          { extractPageUnperm L s.mem with
            st := { extractPagePair L s.mem with
              fullPages := Function.update (extractPagePair L s.mem).fullPages side qv
              tailCount := Function.update (extractPagePair L s.mem).tailCount side rv
              tailHead := Function.update (extractPagePair L s.mem).tailHead side thv } } :=
  have hlt {k} (hk : k < 14) : L.hdrBase + k < s.frontier :=
    lt_of_lt_of_le (Nat.add_lt_add_left hk _) hfr.1
  have hm {k} (hk : k < 14) : L.hdrBase + k ∈ S := hsub ⟨Nat.le_add_right _ _, by omega⟩
  (pageWriteScalarTripleProg_framedTriple (hlt (by cases side <;> decide))
    (hlt (by cases side <;> decide)) (hlt (by cases side <;> decide)) hq hr_fit hth
    (hm (by cases side <;> decide)) (hm (by cases side <;> decide))
    (hm (by cases side <;> decide))).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
      ht ▸ ⟨hr, rfl, extractPageUnperm_writeSideMeta hvL s.mem side qv rv thv⟩

private theorem mul_add_lt_of_div_le {x pgB jc nCap : ℕ} (hpg : 0 < pgB)
    (hx : x ≤ (nCap - 1 - jc) / pgB) (hjc : jc < nCap) : x * pgB + jc < nCap := by
  stride_omega

private def pageTickPromoteStepProg : PageArenaLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (qTot, (js, jc))) => do
    let p₁ ← pageTailPhysBoundedProg (L, (js, jc))
    if jc < L.nCap ∧ p₁ < L.nCap ∧ qTot ≤ (L.nCap - 1 - jc) / L.pgB then do
      pageSwapTailSlotsProg (L, (p₁, qTot * L.pgB + jc))
      pageWriteJobProg L.hdrBase 1 js (jc + 1)
    else
      pure ()

private theorem rwConfined_pageTickPromoteStepProg {L : PageArenaLayout} {qTot js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickPromoteStepProg (L, (qTot, (js, jc)))) :=
  have htp := rwConfined_pageTailPhysBoundedProg (L := L) (sb := js) (t := jc) (s := s) hw
    (Set.subset_union_left.trans hR)
  have hti {S} (hS : L.ownedSet ⊆ S) : L.tailSet ∪ L.itemSet ⊆ S :=
    Set.union_subset (fun _ h => hS (Or.inl (Or.inr h))) (Set.subset_union_right.trans hS)
  Memory.RWConfined.bind_same (htp.mono Set.Subset.rfl (Set.empty_subset _))
    (htp.clientState_eq_of_empty.symm ▸ Memory.RWConfined.ite (fun _ =>
      Memory.RWConfined.bind_same (rwConfined_pageSwapTailSlotsProg hw (hti hR) (hti hW))
        (rwConfined_pageWriteJobProg (Set.subset_union_left.trans hW)))
      fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageTickPromoteStep :
    RealizesBounded .exact pageTickPromoteStepProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (qTot, (_, jc))) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ qTot < L.maxPages ∧ jc < L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageTailPhys, realizesBounded_pageSwapTailSlots,
    realizesBounded_pageWriteScalarTriple] cases ⟨L, qTot, js, jc⟩
  all_goals
    obtain ⟨hv, hfr, hqt, hjc⟩ := h
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have hw := hv.hwEq ▸ hv.hw_pos
    have hsw_fr (p₁ p₂ s') := (rwConfined_pageSwapTailSlotsProg (L := L) (p₁ := p₁) (p₂ := p₂)
      (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have htp_fr := (rwConfined_pageTailPhysBoundedProg (L := L) (sb := js) (t := jc) (s := s)
      hw Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, hsw_fr, htp_fr] at *
    first
      | exact hfr
      | omega
      | (have := mul_add_lt_of_div_le hv.pgB_pos
           (by omega : qTot ≤ (L.nCap - 1 - jc) / L.pgB) (by omega)
         have := hwords 13
         omega)

private def pageTickPromoteCommitProg : PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, ((q0, q1), (js, _))) => do
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let qs := if js = 0 then q0 else q1
    let rs := if js = 0 then rc.1 else rc.2
    let ths := if js = 0 then th.1 else th.2
    let qTot := q0 + q1
    if qs < L.maxPages ∧ L.pgB ≤ rs ∧ rs - L.pgB < 4 * L.pgB ∧ ths < 4 * L.pgB then do
      pageWriteSideMetaProg L.hdrBase js (qs + 1) (rs - L.pgB) ((ths + L.pgB) % (4 * L.pgB))
      pageWritePageOfProg ((L, (js, qs)), qTot)
      pageWriteOwnerProg ((L, qTot), (js, qs))
      pageWriteJobProg L.hdrBase 0 0 0
    else
      pure ()

private theorem rwConfined_pageTickPromoteCommitProg {L : PageArenaLayout} {fp : ℕ × ℕ}
    {js jc : ℕ} {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickPromoteCommitProg (L, (fp, (js, jc)))) :=
  have hmR := Set.subset_union_left.trans hR
  have hmW := Set.subset_union_left.trans hW
  have hdR : L.dirSet ⊆ R := fun _ ha => hmR (Or.inl (Or.inr ha))
  have hdW : L.dirSet ⊆ W := fun _ ha => hmW (Or.inl (Or.inr ha))
  rwConfined_readHdrPair_bind hmR (by decide) (by decide)
    (rwConfined_readHdrPair_bind hmR (by decide) (by decide)
      (Memory.RWConfined.ite (fun _ =>
        Memory.RWConfined.bind_same (rwConfined_pageWriteSideMetaProg hmW)
          (Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hdR hdW)
            (Memory.RWConfined.bind_same (rwConfined_pageWriteOwnerProg hw hdR hdW)
              (rwConfined_pageWriteJobProg hmW)))) fun _ => Memory.RWConfined.pure _))

private theorem realizesBounded_pageTickPromoteCommit :
    RealizesBounded .exact pageTickPromoteCommitProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, ((q0, q1), _)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ q0 + q1 < L.maxPages)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageWriteScalarTriple,
    realizesBounded_pageWritePageOf, realizesBounded_pageWriteOwner] cases ⟨L, ⟨q0, q1⟩, js, jc⟩
  all_goals
    obtain ⟨hv, hfr, hqt⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    have := hfr.1
    have := hmem.frontier_fits
    have hw := hv.hwEq ▸ hv.hw_pos
    have hwp_fr (sb vp v s') := (rwConfined_pageWritePageOfProg (L := L) (sb := sb) (vp := vp)
      (val := v) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hwo_fr (P sb vp s') := (rwConfined_pageWriteOwnerProg (L := L) (P := P) (sb := sb)
      (vp := vp) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hwm_fr (sb qv rv thv s') := (rwConfined_pageWriteSideMetaProg (L := L) (R := Set.univ)
      (sb := sb) (qv := qv) (rv := rv) (thv := thv) (s := s') Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, clientState_pageReadScalarPairProg, hwo_fr, hwp_fr, hwm_fr] at *
    first | exact hfr | ((try split_ifs at *) <;> omega)

private def pageTickPromoteProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    if fp.1 < L.maxPages ∧ fp.2 < L.maxPages ∧ fp.1 + fp.2 < L.maxPages then
      if jc < L.pgB then
        pageTickPromoteStepProg (L, (fp.1 + fp.2, (js, jc)))
      else
        pageTickPromoteCommitProg (L, (fp, (js, jc)))
    else
      pure ()

private theorem rwConfined_pageTickPromoteProg {L : PageArenaLayout} {js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickPromoteProg (L, (js, jc))) :=
  rwConfined_readHdrPair_bind (Set.subset_union_left.trans hR) (by decide) (by decide)
    (Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
      (fun _ => rwConfined_pageTickPromoteStepProg hw hR hW)
      (fun _ => rwConfined_pageTickPromoteCommitProg hw hR hW))
      fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageTickPromote :
    RealizesBounded .exact pageTickPromoteProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageTickPromoteStep,
    realizesBounded_pageTickPromoteCommit] cases ⟨L, js, jc⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    have := hfr.1
    have := hmem.frontier_fits
    simp only [Fits, clientState_pageReadScalarPairProg] at *
    first | exact hfr | omega

private def setPageUnpermJob (u : PageUnpermState) (j : PageJob) : PageUnpermState :=
  ⟨{ u.st with job := j }, u.cleanPhase, u.cleanVp, u.cleanOff⟩

private theorem pageWriteJobProg_meta_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (jk : ℕ) (hjk : jk ≤ 3) (side : Bool) (jc : ℕ) (hjc : jc ≤ L.pgB) :
    Memory.FramedTriple L.w s (pageWriteJobProg L.hdrBase jk (if side then 1 else 0) jc) 3
      L.metaSet fun r t =>
        (r = () ∧ t.frontier = s.frontier ∧ extractPageUnperm L t.mem =
          setPageUnpermJob (extractPageUnperm L s.mem)
            (decodePageJob jk (if side then 1 else 0) jc)) ∧
        Memory.WellFormed L.w t := by
  obtain ⟨_, hpg_w, _, h32⟩ := hvL.tailBounds
  have hsb : (if side then 1 else 0) ≤ 1 := by cases side <;> decide
  exact (pageWriteJobProg_framedTriple hvL hfr (show jk < 2 ^ L.w from by omega)
    (show (if side then 1 else 0) < 2 ^ L.w from by omega) (show jc < 2 ^ L.w from by omega)
    (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwf

private theorem pageTickPromoteProg_step_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .promote side jc)
    (hjc : jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickPromoteProg (L, (if side then 1 else 0, jc))) 56 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap,
          arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  dsimp only
  obtain ⟨hf0, hf1, _, hqt_eq, _, _⟩ := hdr_pair_defs L s.mem side
  have htp2 := totalPages_add_two_le hvL hps hti
  simp only [PagePairState.JobValid, hj, hps] at hjv
  have hp1_lo : (extractPagePair L s.mem).totalPages * L.pgB ≤
      (extractPagePair L s.mem).tailPhys side jc := hps ▸ denseOfCirc_ge _ _ _
  have hp1_hi := hv.tail_lt side jc (hjc.trans hjv.2.1)
  have hp2_hi : (extractPagePair L s.mem).totalPages * L.pgB + jc <
      (extractPagePair L s.mem).totalItems := by
    have := hps ▸ (extractPagePair L s.mem).totalItems_eq
    cases side <;> omega
  have hlim : (extractPagePair L s.mem).totalPages ≤ (L.nCap - 1 - jc) / L.pgB :=
    (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by omega)
  obtain ⟨_, _, _⟩ := hdrReadPairs hfr
  have _ := pageTailPhysBoundedProg_framedTriple hvL hfr hv hps hti side (hjc.trans hjv.2.1)
  obtain ⟨_, t₁, _, _, _, _, _, hwft1, hfrt1, hut1, har1⟩ :=
    (pageSwapTailSlotsProg_framedTriple hwf hvL hfr hps (hp1_hi.trans_le hti)
      (hp2_hi.trans_le hti) (hps ▸ hv.tail_owner _ (hps ▸ hp1_lo) hp1_hi).1
      (hps ▸ hv.tail_owner _ (by
        rw [hps]
        exact Nat.le_add_right _ _) hp2_hi).1).exists_eq
  obtain ⟨_, t₂, _, _, _, hmod2, ⟨hr2, hft2, hut2⟩, hwft2⟩ :=
    (pageWriteJobProg_meta_framed hwft1 hvL (hfrt1 ▸ hfr) 1 (by decide) side (jc + 1)
      hjc).exists_eq
  have hc1 : s.mem (L.hdrBase + 3) < L.maxPages ∧ s.mem (L.hdrBase + 4) < L.maxPages ∧
      s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) < L.maxPages := by omega
  have hc2 : jc < L.nCap ∧ (extractPagePair L s.mem).tailPhys side jc < L.nCap ∧
      s.mem (L.hdrBase + 3) + s.mem (L.hdrBase + 4) ≤ (L.nCap - 1 - jc) / L.pgB :=
    ⟨by omega, hp1_hi.trans_le hti, hlim⟩
  unfold pageTickPromoteProg pageTickPromoteStepProg
  framed_triple [hc1, hjc, hc2]
  · exact fun _ ha => ha.elim (fun h => Or.inl (Or.inr h)) Or.inr
  · exact Set.subset_union_left
  · refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd => ?_⟩
    · rw [hut2, hut1]
      cases side <;> simp [setPageUnpermJob, extractPageUnperm, PagePairState.tickOne, hj, hps,
        hjc, decodePageJob]
    · rw [arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) (hfrt1 ▸ hfr)
        hvL.disjoint_item_meta.symm hmod2 hd, har1 d hd]
      simp [extractPageUnperm, PagePairState.tickOne, hj, hps, hjc]

private theorem pageTickPromoteProg_commit_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .promote side jc)
    (hjc : ¬jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickPromoteProg (L, (if side then 1 else 0, jc))) 56 L.metaSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, htc_side, hth_side⟩ := hdr_pair_defs L s.mem side
  have htp2 := totalPages_add_two_le hvL hps hti
  simp only [PagePairState.JobValid, hj, hps] at hjv
  have hqs_lt : (extractPagePair L s.mem).fullPages side < L.maxPages := by cases side <;> omega
  obtain ⟨_, hmp_w, _, _⟩ := hvL.dirBounds
  obtain ⟨_, hpg_w, _, _⟩ := hvL.tailBounds
  have hrs_lt := hps ▸ hv.tailCount_lt side
  obtain ⟨_, _, _⟩ := hdrReadPairs hfr
  obtain ⟨_, t₁, _, _, _, _, ⟨_, hfrt1, hut1⟩, hwft1⟩ := ((pageWriteSideMetaProg_framedTriple
      (qv := (extractPagePair L s.mem).fullPages side + 1)
      (rv := (extractPagePair L s.mem).tailCount side - L.pgB)
      (thv := ((extractPagePair L s.mem).tailHead side + L.pgB) % (4 * L.pgB)) (S := L.metaSet)
      hvL hfr side (by fits) (by fits)
      ((Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)).trans (by omega))
      (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwf).exists_eq
  have hwf' {s' idx val} := wellFormed_writePacked (base := L.metaBase + L.offDir) (s := s')
    (idx := idx) (val := val) (hvL.hwEq ▸ hvL.hptrB)
  have _ := pageWritePageOfProg_framedTriple (S := L.metaSet) hwft1 hvL (hfrt1 ▸ hfr) hqs_lt
    (fun _ ha => Or.inl (Or.inr ha)) (sb := if side then 1 else 0)
    (val := (extractPagePair L s.mem).totalPages)
  have _ := pageWriteOwnerProg_framedTriple (S := L.metaSet)
    (s := ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w t₁.mem
      (4 * (extractPagePair L s.mem).fullPages side + if (if side then 1 else 0) = 0 then 0 else 1)
      (extractPagePair L s.mem).totalPages, t₁.frontier⟩)
    (hwf' hwft1) hvL (hfrt1 ▸ hfr) (P := (extractPagePair L s.mem).totalPages) (by omega)
    (fun _ ha => Or.inl (Or.inr ha)) (sb := if side then 1 else 0)
    (vp := (extractPagePair L s.mem).fullPages side)
  obtain ⟨_, t₄, _, _, _, _, ⟨hr4, hft4, hut4⟩, hwft4⟩ := (pageWriteJobProg_meta_framed
      (hwf' (hwf' (hwf' hwft1))) hvL (hfrt1 ▸ hfr) 0 (by decide) false 0 (Nat.zero_le _)).exists_eq
  have hc1 : s.mem (L.hdrBase + 3) < L.maxPages ∧ s.mem (L.hdrBase + 4) < L.maxPages ∧
      (extractPagePair L s.mem).totalPages < L.maxPages := by omega
  have hrs_sub : (extractPagePair L s.mem).tailCount side - L.pgB < 4 * L.pgB := by omega
  unfold pageTickPromoteProg pageTickPromoteCommitProg
  framed_triple [side_if_eq, hc1, hfp_side, htc_side, hth_side, hqt_eq, hjc, hqs_lt, hjv.2.1.le,
    hrs_sub, hps ▸ hv.tailHead_lt side]
  refine ⟨hr4, hwft4, hft4.trans hfrt1, ?_⟩
  have hq_p {n : ℕ} (hn : n < L.maxPages) : n < 2 ^ L.ptrB := lt_trans (by omega) hvL.hmaxPagesCap
  have hpo := extractPageUnperm_writePageOf hvL t₁.mem side hqs_lt (hq_p (by omega))
    (val := (extractPagePair L s.mem).totalPages)
  have hpo_st : extractPagePair L _ = _ := congrArg PageUnpermState.st hpo
  simp only [hut4, side_if_eq]
  rw [extractPageUnperm_writeOwner hvL _ (P := (extractPagePair L s.mem).totalPages)
      (sb := if side then 1 else 0) (vp := (extractPagePair L s.mem).fullPages side) (by omega)
      (by cases side <;> first | exact Nat.two_pow_pos _ |
        exact show (1 : ℕ) < 2 ^ L.ptrB from hq_p (by omega)) (hq_p hqs_lt)]
  simp only [← bool_rec_eq_ite] at hpo hpo_st ⊢
  rw [hpo, hpo_st, hut1, (show extractPagePair L t₁.mem = _ from congrArg PageUnpermState.st hut1)]
  simp only [extractPageUnperm, setPageUnpermJob, PagePairState.tickOne, hj, hps,
    ite_eq_right hjc, PagePairState.commitPromoteState, decodePageJob]
  congr 1
  congr 1 <;> funext x <;> (try funext y) <;> cases side <;>
    simp [Function.update] <;> split_ifs <;> simp_all

private def pageTickDemoteSwapProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let qs := if js = 0 then fp.1 else fp.2
    if fp.1 ≤ L.maxPages ∧ fp.2 ≤ L.maxPages ∧ 0 < qs ∧
        0 < fp.1 + fp.2 ∧ fp.1 + fp.2 ≤ L.maxPages then do
      let qTot := fp.1 + fp.2
      let pDem ← pageReadPageOfProg (L, (js, qs - 1))
      if pDem < L.maxPages then
        if jc < L.pgB then
          if jc < L.nCap ∧ pDem ≤ (L.nCap - 1 - jc) / L.pgB ∧
              qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB then do
            pageSwapPhysProg (L, (pDem * L.pgB + jc, (qTot - 1) * L.pgB + jc))
            pageWriteJobProg L.hdrBase 2 js (jc + 1)
          else
            pure ()
        else do
          pageSwapPhysPagesDirProg (L, (pDem, qTot - 1))
          pageWriteJobProg L.hdrBase 3 js 0
      else
        pure ()
    else
      pure ()

private theorem rwConfined_pageTickDemoteSwapProg {L : PageArenaLayout} {js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickDemoteSwapProg (L, (js, jc))) :=
  have hmR := Set.subset_union_left.trans hR
  have hmW := Set.subset_union_left.trans hW
  have hdR : L.dirSet ⊆ R := fun _ ha => hmR (Or.inl (Or.inr ha))
  have hdW : L.dirSet ⊆ W := fun _ ha => hmW (Or.inl (Or.inr ha))
  rwConfined_readHdrPair_bind hmR (by decide) (by decide)
    (Memory.RWConfined.ite (fun _ =>
      Memory.RWConfined.bind_same
        ((rwConfined_pageReadPageOfProg hw hdR).mono Set.Subset.rfl (Set.empty_subset _))
        ((clientState_pageReadPageOfProg ..).symm ▸ Memory.RWConfined.ite (fun _ =>
          Memory.RWConfined.ite
            (fun _ => Memory.RWConfined.ite (fun _ =>
              Memory.RWConfined.bind_same
                (rwConfined_pageSwapPhysProg hw (Set.subset_union_right.trans hR)
                  (Set.subset_union_right.trans hW))
                (rwConfined_pageWriteJobProg hmW)) fun _ => Memory.RWConfined.pure _)
            fun _ => Memory.RWConfined.bind_same (rwConfined_pageSwapPhysPagesDirProg hw hdR hdW)
              (rwConfined_pageWriteJobProg hmW)) fun _ => Memory.RWConfined.pure _))
      fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageTickDemoteSwap :
    RealizesBounded .exact pageTickDemoteSwapProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageReadPageOf,
    realizesBounded_pageSwapPhys, realizesBounded_pageSwapPhysPagesDir,
    realizesBounded_pageWriteScalarTriple] cases ⟨L, js, jc⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have hw := hv.hwEq ▸ hv.hw_pos
    have hsp_fr (p₁ p₂ s') := (rwConfined_pageSwapPhysProg (L := L) (p₁ := p₁) (p₂ := p₂)
      (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hspd_fr (p₁ p₂ s') := (rwConfined_pageSwapPhysPagesDirProg (L := L) (p₁ := p₁) (p₂ := p₂)
      (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, clientState_pageReadScalarPairProg, clientState_pageReadPageOfProg,
      hsp_fr, hspd_fr] at *
    (try split_ifs at *)
    all_goals first
      | exact hfr
      | omega
      | (have := hwords 12
         omega)
      | (apply lt_trans (mul_add_lt_of_div_le hv.pgB_pos _ _) hv.hnCapFit <;> omega)

private theorem demoteSwap_common_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .demoteSwap side jc) :
    let st := extractPagePair L mem
    (mem (L.hdrBase + 3) ≤ L.maxPages ∧ mem (L.hdrBase + 4) ≤ L.maxPages ∧ 0 < st.fullPages side ∧
      0 < st.totalPages ∧ st.totalPages ≤ L.maxPages) ∧
    0 < st.totalPages ∧ st.totalPages < L.maxPages ∧
    st.pageOf side (st.fullPages side - 1) < L.maxPages := by
  have ⟨hf0, hf1, _, hqt_eq, _, _⟩ := hdr_pair_defs L mem side
  have htp2 := totalPages_add_two_le hvL hps hti
  simp only [PagePairState.JobValid, hj, hps] at hjv
  have hpdem := (hv.page_lt side ((extractPagePair L mem).fullPages side - 1) (by omega)).trans_le
    (by omega : _ ≤ L.maxPages)
  exact ⟨⟨by omega, by omega, hjv.2.1, by cases side <;> omega, by omega⟩,
    by cases side <;> omega, by omega, hpdem⟩

private theorem pageTickDemoteSwapProg_step_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteSwap side jc)
    (hjc : jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteSwapProg (L, (if side then 1 else 0, jc))) 41
      L.ownedSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap,
          arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, _, _⟩ := hdr_pair_defs L s.mem side
  obtain ⟨hc1, htp_pos, _, hpdem⟩ := demoteSwap_common_bounds hvL s.mem hv hjv hps hti hj
  have hti_eq := hps ▸ (extractPagePair L s.mem).totalItems_eq
  have hp1_lt : (extractPagePair L s.mem).pageOf side
      ((extractPagePair L s.mem).fullPages side - 1) * L.pgB + jc < L.nCap := by
    have := hv.page_lt side _ (Nat.sub_lt hc1.2.2.1 Nat.zero_lt_one)
    stride_omega
  have hp2_lt : ((extractPagePair L s.mem).totalPages - 1) * L.pgB + jc < L.nCap := by
    have := Nat.sub_lt htp_pos Nat.zero_lt_one
    stride_omega
  have hw := hvL.hwEq ▸ hvL.hw_pos
  obtain ⟨_, _, _⟩ := hdrReadPairs hfr
  have _ := pageReadPageOfProg_framedTriple hvL hfr side
    (vp := (extractPagePair L s.mem).fullPages side - 1)
  obtain ⟨_, t₁, _, ht1, _, _, _, hwft1, _⟩ := (pageSwapPhysProg_framedTriple
    (p₁ := (extractPagePair L s.mem).pageOf side ((extractPagePair L s.mem).fullPages side - 1) *
      L.pgB + jc)
    (p₂ := ((extractPagePair L s.mem).totalPages - 1) * L.pgB + jc)
    hwf hvL hfr Set.subset_union_right).exists_eq
  have hfrt1 : t₁.frontier = s.frontier := ht1 ▸
    (rwConfined_pageSwapPhysProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
  obtain ⟨_, t₂, _, _, _, hmod2, ⟨hr2, hft2, hut2⟩, hwft2⟩ :=
    (pageWriteJobProg_meta_framed hwft1 hvL (hfrt1 ▸ hfr) 2 (by decide) side (jc + 1)
      hjc).exists_eq
  have hc2 : jc < L.nCap ∧
      (extractPagePair L s.mem).pageOf side ((extractPagePair L s.mem).fullPages side - 1) ≤
        (L.nCap - 1 - jc) / L.pgB ∧
      (extractPagePair L s.mem).totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB :=
    ⟨by omega, (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by omega),
      (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by omega)⟩
  unfold pageTickDemoteSwapProg
  framed_triple [side_if_eq, hfp_side, hqt_eq, hc1, hpdem, hjc, hc2]
  · exact Set.subset_union_left
  · have hu1 : extractPageUnperm L t₁.mem = extractPageUnperm L s.mem := ht1 ▸
      extractPageUnperm_of_modifies_disjoint hw hfr hvL.disjoint_item_meta
        (rwConfined_pageSwapPhysProg hw Set.Subset.rfl Set.Subset.rfl).modifies
    refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_, fun d hd => ?_⟩
    · rw [hut2, hu1]
      cases side <;> simp [extractPageUnperm, setPageUnpermJob, PagePairState.tickOne, hj,
        decodePageJob, hps, hjc]
    · rw [arenaPairAt_of_modifies_disjoint hw (hfrt1 ▸ hfr) hvL.disjoint_item_meta.symm hmod2 hd,
        ← ht1, arenaPairAt_pageSwapPhysProg hw _ hp1_lt hp2_lt]
      simp only [extractPageUnperm, PagePairState.tickOne, hj, hps, ite_eq_left hjc,
        applySwaps_cons, applySwaps_nil]

private theorem pageTickDemoteSwapProg_commit_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteSwap side jc)
    (hjc : ¬jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteSwapProg (L, (if side then 1 else 0, jc))) 41
      L.metaSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, _, _⟩ := hdr_pair_defs L s.mem side
  obtain ⟨hc1, htp_pos, htp_lt, hpdem⟩ := demoteSwap_common_bounds hvL s.mem hv hjv hps hti hj
  have hv1 : (extractPagePair L s.mem).ownerVp
      ((extractPagePair L s.mem).pageOf side ((extractPagePair L s.mem).fullPages side - 1)) <
      L.maxPages := by
    have := (hv.owner_pageOf side _ (Nat.sub_lt hc1.2.2.1 Nat.zero_lt_one)).2
    have := hc1.1
    have := hc1.2.1
    cases side <;> omega
  have hv2 : (extractPagePair L s.mem).ownerVp ((extractPagePair L s.mem).totalPages - 1) <
      L.maxPages := by
    have hpo := (hv.pageOf_owner ((extractPagePair L s.mem).totalPages - 1) (by omega)).1
    cases h_os : (extractPagePair L s.mem).ownerSide ((extractPagePair L s.mem).totalPages - 1) <;>
      rw [h_os] at hpo <;> have := hc1.1 <;> have := hc1.2.1 <;> omega
  obtain ⟨_, _, _⟩ := hdrReadPairs hfr
  have _ := pageReadPageOfProg_framedTriple hvL hfr side
    (vp := (extractPagePair L s.mem).fullPages side - 1)
  obtain ⟨_, t₁, _, _, _, _, _, hwft1, hfrt1, hut1⟩ :=
    (pageSwapPhysPagesDirProg_framedTriple hwf hvL hfr hpdem (by omega) hv1 hv2).exists_eq
  obtain ⟨_, t₂, _, _, _, _, ⟨hr2, hft2, hut2⟩, hwft2⟩ :=
    (pageWriteJobProg_meta_framed hwft1 hvL (hfrt1 ▸ hfr) 3 (by decide) side 0
      (Nat.zero_le _)).exists_eq
  unfold pageTickDemoteSwapProg
  framed_triple [side_if_eq, hfp_side, hqt_eq, hc1, hpdem, hjc]
  · exact fun _ ha => Or.inl (Or.inr ha)
  · refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_⟩
    rw [hut2, hut1]
    cases side <;> simp [extractPageUnperm, setPageUnpermJob, PagePairState.tickOne,
      PagePairState.commitDemoteSwapState, hj, decodePageJob, hps, hjc]

private def pageTickDemoteBuildStepProg :
    PageArenaLayout × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, ((js, jc), (qs, (qTot, ths)))) =>
    if 0 < qs ∧ 0 < qTot ∧ qTot ≤ L.maxPages ∧ ths < 4 * L.pgB ∧
        jc < L.nCap ∧ qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB then do
      let kCur := (ths + 3 * L.pgB + jc) % (4 * L.pgB)
      let resCur := ((qTot - 1) * L.pgB + jc) % (8 * L.pgB)
      pageWriteTailResProg ((L, (js, kCur)), resCur)
      pageWriteTailOwnerProg ((L, resCur), (js, kCur))
      pageWriteJobProg L.hdrBase 3 js (jc + 1)
    else
      pure ()

private theorem rwConfined_pageTickDemoteBuildStepProg {L : PageArenaLayout} {js jc qs qTot ths : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.metaSet ⊆ W) :
    Memory.RWConfined R W s (pageTickDemoteBuildStepProg (L, ((js, jc), (qs, (qTot, ths))))) :=
  have htR : L.tailSet ⊆ R := fun _ ha => hR (Or.inr ha)
  have htW : L.tailSet ⊆ W := fun _ ha => hW (Or.inr ha)
  Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw htR htW)
      (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw htR htW)
        (rwConfined_pageWriteJobProg hW))) fun _ => Memory.RWConfined.pure _

private theorem realizesBounded_pageTickDemoteBuildStep :
    RealizesBounded .exact pageTickDemoteBuildStepProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, ((_, jc), _)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ jc < L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageWriteTailRes, realizesBounded_pageWriteTailOwner,
    realizesBounded_pageWriteScalarTriple] cases ⟨L, ⟨js, jc⟩, qs, qTot, ths⟩
  all_goals
    obtain ⟨hv, hfr, hjc⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hfr.1
    have := hmem.frontier_fits
    have hw := hv.hwEq ▸ hv.hw_pos
    have htr_fr (sb k val s') := (rwConfined_pageWriteTailResProg (L := L) (sb := sb) (k := k)
      (val := val) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hto_fr (res sb k s') := (rwConfined_pageWriteTailOwnerProg (L := L) (res := res) (sb := sb)
      (k := k) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, hto_fr, htr_fr] at *
    first
      | exact hfr
      | (have := Nat.mod_lt (ths + 3 * L.pgB + jc) (by omega : 0 < 4 * L.pgB)
         have := Nat.mod_lt ((qTot - 1) * L.pgB + jc) (by omega : 0 < 8 * L.pgB)
         have := hwords 12
         omega)
      | (have := mul_add_lt_of_div_le hv.pgB_pos
           (by omega : qTot - 1 ≤ (L.nCap - 1 - jc) / L.pgB) (by omega)
         have := Nat.mod_lt ((qTot - 1) * L.pgB + jc) (by omega : 0 < 8 * L.pgB)
         omega)

private def pageTickDemoteBuildCommitProg :
    PageArenaLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, (js, (qs, (rs, ths)))) =>
    if 0 < qs ∧ rs < 4 * L.pgB ∧ rs + L.pgB < 4 * L.pgB ∧ ths < 4 * L.pgB then do
      pageWriteSideMetaProg L.hdrBase js (qs - 1) (rs + L.pgB) ((ths + 3 * L.pgB) % (4 * L.pgB))
      pageWriteJobProg L.hdrBase 0 0 0
    else
      pure ()

private theorem rwConfined_pageTickDemoteBuildCommitProg {L : PageArenaLayout} {js qs rs ths : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hW : L.metaSet ⊆ W) :
    Memory.RWConfined R W s (pageTickDemoteBuildCommitProg (L, (js, (qs, (rs, ths))))) :=
  Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.bind_same (rwConfined_pageWriteSideMetaProg hW)
      (rwConfined_pageWriteJobProg hW)) fun _ => Memory.RWConfined.pure _

private theorem realizesBounded_pageTickDemoteBuildCommit :
    RealizesBounded .exact pageTickDemoteBuildCommitProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageWriteScalarTriple] cases ⟨L, js, qs, rs, ths⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hfr.1
    have := hmem.frontier_fits
    have hwm_fr (sb qv rv thv s') := (rwConfined_pageWriteSideMetaProg (L := L) (R := Set.univ)
      (sb := sb) (qv := qv) (rv := rv) (thv := thv) (s := s') Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, hwm_fr] at *
    have := hwords 13
    (try split_ifs) <;> omega

private def pageTickDemoteBuildProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (js, jc)) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let rc ← pageReadScalarPairProg (L.hdrBase + 5, L.hdrBase + 6)
    let th ← pageReadScalarPairProg (L.hdrBase + 7, L.hdrBase + 8)
    let qs := if js = 0 then fp.1 else fp.2
    let rs := if js = 0 then rc.1 else rc.2
    let ths := if js = 0 then th.1 else th.2
    if fp.1 ≤ L.maxPages ∧ fp.2 ≤ L.maxPages ∧ fp.1 + fp.2 ≤ L.maxPages then
      if jc < L.pgB then
        pageTickDemoteBuildStepProg (L, ((js, jc), (qs, (fp.1 + fp.2, ths))))
      else
        pageTickDemoteBuildCommitProg (L, (js, (qs, (rs, ths))))
    else
      pure ()

private theorem rwConfined_pageTickDemoteBuildProg {L : PageArenaLayout} {js jc : ℕ}
    {R W : Set ℕ} {s : Memory.State} (hw : 0 < L.w)
    (hR : L.metaSet ⊆ R) (hW : L.metaSet ⊆ W) :
    Memory.RWConfined R W s (pageTickDemoteBuildProg (L, (js, jc))) :=
  rwConfined_readHdrPair_bind hR (by decide) (by decide)
    (rwConfined_readHdrPair_bind hR (by decide) (by decide)
      (rwConfined_readHdrPair_bind hR (by decide) (by decide)
        (Memory.RWConfined.ite (fun _ => Memory.RWConfined.ite
          (fun _ => rwConfined_pageTickDemoteBuildStepProg hw hR hW)
          (fun _ => rwConfined_pageTickDemoteBuildCommitProg hW))
          fun _ => Memory.RWConfined.pure _)))

private theorem realizesBounded_pageTickDemoteBuild :
    RealizesBounded .exact pageTickDemoteBuildProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageTickDemoteBuildStep,
    realizesBounded_pageTickDemoteBuildCommit] cases ⟨L, js, jc⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    have := hfr.1
    have := hmem.frontier_fits
    simp only [Fits, clientState_pageReadScalarPairProg] at *
    first | exact hfr | omega

private theorem demoteBuild_common_bounds {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (hv : (extractPagePair L mem).Valid) (hjv : (extractPagePair L mem).JobValid)
    (hps : (extractPagePair L mem).pageSize = L.pgB)
    (hti : (extractPagePair L mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L mem).job = .demoteBuild side jc) :
    let st := extractPagePair L mem
    st.totalPages + 2 ≤ L.maxPages ∧ 0 < st.fullPages side ∧ st.fullPages side < L.maxPages ∧
    st.tailHead side < 4 * L.pgB ∧ 0 < st.totalPages := by
  obtain ⟨hf0, hf1, _, hqt_eq, _, _⟩ := hdr_pair_defs L mem side
  have htp2 := totalPages_add_two_le hvL hps hti
  simp only [PagePairState.JobValid, hj, hps] at hjv
  exact ⟨htp2, hjv.2.1, by cases side <;> omega, hps ▸ hv.tailHead_lt side, by cases side <;> omega⟩

private theorem pageTickDemoteBuildProg_step_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteBuild side jc)
    (hjc : jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteBuildProg (L, (if side then 1 else 0, jc))) 17
      L.metaSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, _, hth_side⟩ := hdr_pair_defs L s.mem side
  obtain ⟨htp2, hqs_pos, _, hths, htp_pos⟩ := demoteBuild_common_bounds hvL s.mem hv hjv hps hti hj
  obtain ⟨_, hpg_w, _, h32⟩ := hvL.tailBounds
  have hti_eq := hps ▸ (extractPagePair L s.mem).totalItems_eq
  let kCur := ((extractPagePair L s.mem).tailHead side + 3 * L.pgB + jc) % (4 * L.pgB)
  let resCur := (((extractPagePair L s.mem).totalPages - 1) * L.pgB + jc) % (8 * L.pgB)
  have hk_lt : kCur < 4 * L.pgB := Nat.mod_lt _ (by omega)
  have hr_lt : resCur < 8 * L.pgB := Nat.mod_lt _ (by omega)
  have hlim : (extractPagePair L s.mem).totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB := by
    have := Nat.sub_mul (extractPagePair L s.mem).totalPages 1 L.pgB
    exact (Nat.le_div_iff_mul_le hvL.pgB_pos).mpr (by omega)
  have hwf' {s' idx val} := wellFormed_writePacked (base := L.metaBase + L.offTail) (s := s')
    (idx := idx) (val := val) (hvL.hwEq ▸ hvL.hptrB)
  obtain ⟨_, _, _⟩ := hdrReadPairs hfr
  have _ := pageWriteTailResProg_framedTriple (S := L.metaSet) hwf hvL hfr hk_lt
    (fun _ ha => Or.inr ha) (sb := if side then 1 else 0) (val := resCur)
  have _ := pageWriteTailOwnerProg_framedTriple (S := L.metaSet)
    (s := ⟨writePacked (L.metaBase + L.offTail) L.ptrB L.w s.mem
      (4 * L.pgB * (if (if side then 1 else 0) = 0 then 0 else 1) + kCur) resCur, s.frontier⟩)
    (hwf' hwf) hvL hfr hr_lt (fun _ ha => Or.inr ha) (sb := if side then 1 else 0) (k := kCur)
  obtain ⟨_, t₃, _, _, _, _, ⟨hr3, hft3, hut3⟩, hwft3⟩ :=
    (pageWriteJobProg_meta_framed (hwf' (hwf' hwf)) hvL hfr 3 (by decide) side (jc + 1)
      hjc).exists_eq
  have hc1 : s.mem (L.hdrBase + 3) ≤ L.maxPages ∧ s.mem (L.hdrBase + 4) ≤ L.maxPages ∧
      (extractPagePair L s.mem).totalPages ≤ L.maxPages := by omega
  have hjc_cap : jc < L.nCap := by
    have := Nat.le_mul_of_pos_left L.pgB htp_pos
    omega
  have hc2 : 0 < (extractPagePair L s.mem).fullPages side ∧
      0 < (extractPagePair L s.mem).totalPages ∧
      (extractPagePair L s.mem).tailHead side < 4 * L.pgB ∧ jc < L.nCap ∧
      (extractPagePair L s.mem).totalPages - 1 ≤ (L.nCap - 1 - jc) / L.pgB :=
    ⟨hqs_pos, htp_pos, hths, hjc_cap, hlim⟩
  unfold pageTickDemoteBuildProg pageTickDemoteBuildStepProg
  framed_triple [side_if_eq, hfp_side, hqt_eq, hth_side, hc1, hjc, hc2]
  refine ⟨hr3, hwft3, hft3, ?_⟩
  have htr := extractPageUnperm_writeTailRes hvL s.mem side hk_lt
    (hr_lt.trans ((by omega : 8 * L.pgB < 16 * L.pgB).trans hvL.hpgTail))
  have htr_st : extractPagePair L _ = _ := congrArg PageUnpermState.st htr
  simp only [bool_rec_eq_ite] at htr htr_st
  rw [hut3]
  simp only [kCur, side_if_eq]
  rw [extractPageUnperm_writeTailOwner hvL _ side hr_lt (by omega), htr, htr_st]
  simp only [extractPageUnperm, setPageUnpermJob, PagePairState.tickOne, hj, hps, ite_eq_left hjc]
  congr 1
  congr 1 <;> (try funext x) <;> (try funext y) <;> cases side <;>
    simp [kCur, resCur, decodePageJob, Function.update] <;> split_ifs <;> simp_all

private theorem pageTickDemoteBuildProg_commit_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap)
    {side : Bool} {jc : ℕ} (hj : (extractPagePair L s.mem).job = .demoteBuild side jc)
    (hjc : ¬jc < L.pgB) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickDemoteBuildProg (L, (if side then 1 else 0, jc))) 17
      L.metaSet fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only
  obtain ⟨hf0, hf1, hfp_side, hqt_eq, htc_side, hth_side⟩ := hdr_pair_defs L s.mem side
  obtain ⟨htp2, hqs_pos, hqs_max, hths, _⟩ :=
    demoteBuild_common_bounds hvL s.mem hv hjv hps hti hj
  simp only [PagePairState.JobValid, hj, hps] at hjv
  have hqs_lt : (extractPagePair L s.mem).tailCount side < 4 * L.pgB := hps ▸ hv.tailCount_lt side
  have hrs_le : (extractPagePair L s.mem).tailCount side + L.pgB < 4 * L.pgB := by
    have := hjv.2.2.2.1
    omega
  obtain ⟨_, hmp_w, _, _⟩ := hvL.dirBounds
  obtain ⟨_, hpg_w, _, _⟩ := hvL.tailBounds
  obtain ⟨_, _, _⟩ := hdrReadPairs hfr
  obtain ⟨_, t₁, _, _, _, _, ⟨_, hfrt1, hut1⟩, hwft1⟩ := ((pageWriteSideMetaProg_framedTriple
      (qv := (extractPagePair L s.mem).fullPages side - 1)
      (rv := (extractPagePair L s.mem).tailCount side + L.pgB)
      (thv := ((extractPagePair L s.mem).tailHead side + 3 * L.pgB) % (4 * L.pgB))
      (S := L.metaSet) hvL hfr side (by fits) (by fits)
      ((Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)).trans (by omega))
      (fun _ ha => Or.inl (Or.inl ha))).wellFormed hwf).exists_eq
  obtain ⟨_, t₂, _, _, _, _, ⟨hr2, hft2, hut2⟩, hwft2⟩ :=
    (pageWriteJobProg_meta_framed hwft1 hvL (hfrt1 ▸ hfr) 0 (by decide) false 0
      (Nat.zero_le _)).exists_eq
  have hc1 : s.mem (L.hdrBase + 3) ≤ L.maxPages ∧ s.mem (L.hdrBase + 4) ≤ L.maxPages ∧
      (extractPagePair L s.mem).totalPages ≤ L.maxPages := by omega
  have hc2 : 0 < (extractPagePair L s.mem).fullPages side ∧
      (extractPagePair L s.mem).tailCount side < 4 * L.pgB ∧
      (extractPagePair L s.mem).tailCount side + L.pgB < 4 * L.pgB ∧
      (extractPagePair L s.mem).tailHead side < 4 * L.pgB := ⟨hqs_pos, hqs_lt, hrs_le, hths⟩
  unfold pageTickDemoteBuildProg pageTickDemoteBuildCommitProg
  framed_triple [side_if_eq, hfp_side, hqt_eq, htc_side, hth_side, hc1, hjc, hc2]
  refine ⟨hr2, hwft2, hft2.trans hfrt1, ?_⟩
  rw [hut2, hut1]
  dsimp only [extractPageUnperm, setPageUnpermJob]
  unfold PagePairState.tickOne
  rw [hj, hps]
  dsimp only
  rw [ite_eq_right hjc]
  simp [PagePairState.commitDemoteBuildState, decodePageJob, hps]

private def pageTickOneProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let jk ← Memory.read (L.hdrBase + 9)
    let js ← Memory.read (L.hdrBase + 10)
    let jc ← Memory.read (L.hdrBase + 11)
    let jsb := if js = 0 then 0 else 1
    if jk = 1 then
      pageTickPromoteProg (L, (jsb, jc))
    else if jk = 2 then
      pageTickDemoteSwapProg (L, (jsb, jc))
    else if jk = 3 then
      pageTickDemoteBuildProg (L, (jsb, jc))
    else
      pure ()

private theorem rwConfined_pageTickOneProg {L : PageArenaLayout} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickOneProg L) :=
  have hmR := Set.subset_union_left.trans hR
  have hhR {k} (hk : k < 14) := hdr_mem_of_meta_sub hmR (k := k) hk
  Memory.RWConfined.read_bind (hhR (by decide)) (Memory.RWConfined.read_bind (hhR (by decide))
    (Memory.RWConfined.read_bind (hhR (by decide))
      (Memory.RWConfined.ite (fun _ => rwConfined_pageTickPromoteProg hw hR hW) fun _ =>
        Memory.RWConfined.ite (fun _ => rwConfined_pageTickDemoteSwapProg hw hR hW) fun _ =>
          Memory.RWConfined.ite (fun _ => rwConfined_pageTickDemoteBuildProg hw hmR
            (Set.subset_union_left.trans hW)) fun _ => Memory.RWConfined.pure _)))

private theorem realizesBounded_pageTickOne :
    RealizesBounded .exact pageTickOneProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageTickPromote, realizesBounded_pageTickDemoteSwap,
    realizesBounded_pageTickDemoteBuild]
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hfr.1
    have := hmem.frontier_fits
    dsimp only [Fits] at *
    first | exact hv | exact hfr | omega

/-- Single deamortized background rebalance tick refining `PagePairState.tick` (`RealizesBounded
.exact`, `¬ReadsWidth`, bounded by `≤ 80` memory operations). -/
def pageTickBoundedProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    pageTickOneProg L
    pageMaybeStartJobProg L

/-- Confine reads and writes of `pageTickBoundedProg` to `L.ownedSet`. -/
theorem rwConfined_pageTickBoundedProg {L : PageArenaLayout} {R W : Set ℕ} {s : Memory.State}
    (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageTickBoundedProg L) :=
  Memory.RWConfined.bind_same (rwConfined_pageTickOneProg hw hR hW)
    (rwConfined_pageMaybeStartJobProg hw (fun _ ha => hR (Or.inl (Or.inl ha)))
      fun _ ha => hW (Or.inl (Or.inl (Or.inl ha))))

/-- Exact width-oblivious Word-RAM realization of `pageTickBoundedProg`. -/
theorem realizesBounded_pageTick :
    RealizesBounded .exact pageTickBoundedProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageTickOne, realizesBounded_pageMaybeStartJob]
  all_goals
    obtain ⟨hv, hfr⟩ := h
    first
      | exact hv
      | exact hfr
      | (rw [(rwConfined_pageTickOneProg (L := d) (hv.hwEq ▸ hv.hw_pos)
           Set.Subset.rfl Set.Subset.rfl).frontier_eq]
         exact hfr)

private theorem pageTickOne_step_framed {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageTickOneProg L) 66 L.ownedSet fun _ t =>
      Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap,
          arenaPairAt L t.mem d = applySwaps u.st.tickOne.2 (arenaPairAt L s.mem) d := by
  let u := extractPageUnperm L s.mem
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hmeta {p c'} (hc' : c' ≤ 63)
      (ht : Memory.FramedTriple L.w s p c' L.metaSet fun r t => r = () ∧
        Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.tickOne.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩)
      (hsw : u.st.tickOne.2 = []) :=
    (ht.weaken (Set.subset_union_left (t := L.itemSet)) fun _ _ ⟨_, a, b, c⟩ hm =>
      And.intro a (And.intro b (And.intro c fun d hd =>
        (arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) hfr
          hvL.disjoint_item_meta.symm hm hd).trans
          (congrArg (fun l => applySwaps l (arenaPairAt L s.mem) d) hsw).symm))).mono hc'
      fun _ _ h => h
  let side := decide (s.mem (L.hdrBase + 10) ≠ 0)
  let sb := if side then 1 else 0
  let jc := s.mem (L.hdrBase + 11)
  have hjs : (if s.mem (L.hdrBase + 10) = 0 then 0 else 1) = sb := by
    cases h : s.mem (L.hdrBase + 10) <;> simp [sb, side, h]
  unfold pageTickOneProg
  refine Memory.FramedTriple.mono ?_ (by decide : 1 + (1 + (1 + 63)) ≤ 66) fun _ _ => id
  iterate 3 framed_triple_step
  dsimp only
  rw [hjs]
  split_ifs with h1 h2 h3
  · have hjob : (extractPagePair L s.mem).job = .promote side jc := by
      simp [extractPagePair, decodePageJob, h1, side, jc]
    by_cases hjc : jc < L.pgB
    · exact (pageTickPromoteProg_step_framed hwf hvL hfr hv hjv hps hti hjob hjc).mono
        (by decide) fun _ _ ⟨_, h⟩ => h
    · exact hmeta (by decide)
        (pageTickPromoteProg_commit_framed hwf hvL hfr hv hjv hps hti hjob hjc)
        (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc])
  · have hjob : (extractPagePair L s.mem).job = .demoteSwap side jc := by
      simp [extractPagePair, decodePageJob, h2, side, jc]
    by_cases hjc : jc < L.pgB
    · exact (pageTickDemoteSwapProg_step_framed hwf hvL hfr hv hjv hps hti hjob hjc).mono
        (by decide) fun _ _ ⟨_, h⟩ => h
    · exact hmeta (by decide)
        (pageTickDemoteSwapProg_commit_framed hwf hvL hfr hv hjv hps hti hjob hjc)
        (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc])
  · have hjob : (extractPagePair L s.mem).job = .demoteBuild side jc := by
      simp [extractPagePair, decodePageJob, h3, side, jc]
    by_cases hjc : jc < L.pgB
    · exact hmeta (by decide)
        (pageTickDemoteBuildProg_step_framed hwf hvL hfr hv hjv hps hti hjob hjc)
        (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc])
    · exact hmeta (by decide)
        (pageTickDemoteBuildProg_commit_framed hwf hvL hfr hv hjv hps hti hjob hjc)
        (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob, hps, hjc])
  · have hjob : (extractPagePair L s.mem).job = .idle := by
      simp [extractPagePair, decodePageJob, h1, h2, h3]
    exact hmeta (by decide) (Memory.FramedTriple.pure (c := 0) ⟨rfl, hwf, rfl,
      by simp [u, extractPageUnperm, PagePairState.tickOne, hjob]⟩)
      (by simp [u, extractPageUnperm, PagePairState.tickOne, hjob])

/-- Framed refinement of `PagePairState.tick` on `L.ownedSet` (bounded by `≤ 80` memory
operations). -/
theorem pageTickBoundedProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hv : (extractPagePair L s.mem).Valid) (hjv : (extractPagePair L s.mem).JobValid)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) :
    let u := extractPageUnperm L s.mem
    let res := u.st.tick
    Memory.FramedTriple L.w s (pageTickBoundedProg L) 80 L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  have h1_bounds := PagePairState.tickOne_meta_bounds hv hjv
  refine ((pageTickOne_step_framed hwf hvL hfr hv hjv hps hti).call (c₂ := 14) Set.Subset.rfl
    fun _ t₁ ⟨hwft1, hfrt1, hut1, har1⟩ _ => ?_).mono (by decide) fun _ _ h => h
  have ht1_eq : extractPagePair L t₁.mem = (extractPagePair L s.mem).tickOne.1 :=
    congrArg PageUnpermState.st hut1
  have htp1 := totalPages_add_two_le hvL (ht1_eq ▸ h1_bounds.1.trans hps)
    (ht1_eq ▸ h1_bounds.2.2.symm ▸ hti)
  exact (pageMaybeStartJobProg_framedTriple hwft1 hvL (hfrt1 ▸ hfr)
    (fun side => ht1_eq ▸ hps ▸ h1_bounds.2.1 side) (ht1_eq ▸ h1_bounds.1.trans hps)
    (by omega)).weaken (fun _ ha => Or.inl (Or.inl (Or.inl ha)))
    fun _ _ ⟨hr2, hwft2, hft2, hut2⟩ hm => ⟨hr2, hwft2, hft2.trans hfrt1,
      by
        rw [hut2, hut1]
        rfl,
      fun d hd => by
        rw [arenaPairAt_of_modifies_disjoint (hvL.hwEq ▸ hvL.hw_pos) (hfrt1 ▸ hfr)
          hvL.disjoint_item_meta.symm (hm.mono fun _ ha => Or.inl (Or.inl ha)) hd, har1 d hd]
        rfl⟩

private def pageTickIterStepProg : PageArenaLayout × ℕ → Memory.Prog ℕ
  | (L, _) => do
    pageTickBoundedProg L
    pure 0

private theorem memoryCost_pageTickIterStepProg_pos (x : PageArenaLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (pageTickIterStepProg x) s := by
  rcases x with ⟨L, _⟩
  dsimp only [pageTickIterStepProg, pageTickBoundedProg, pageTickOneProg]
  prog_cost

/-- Batched deamortized background rebalance ticks refining `iterSwaps PagePairState.tick fuel`
(`RealizesBounded .exact`, `¬ReadsWidth`, bounded by `≤ 80 * fuel` memory operations). -/
def pageRunTicksBatchProg : PageArenaLayout × ℕ → Memory.Prog Unit
  | (L, fuel) => do
    let _ ← iterate pageTickIterStepProg L fuel 0
    pure ()

/-- Confine reads and writes of `pageRunTicksBatchProg` to `L.ownedSet`. -/
theorem rwConfined_pageRunTicksBatchProg {L : PageArenaLayout} {fuel : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.ownedSet ⊆ R) (hW : L.ownedSet ⊆ W) :
    Memory.RWConfined R W s (pageRunTicksBatchProg (L, fuel)) :=
  Memory.RWConfined.bind_same (Memory.RWConfined.iterate (fun _ _ _ => True) trivial
    fun _ _ _ _ _ => ⟨Memory.RWConfined.bind_same (rwConfined_pageTickBoundedProg hw hR hW)
      (Memory.RWConfined.pure _), trivial⟩) (Memory.RWConfined.pure _)

/-- Exact width-oblivious Word-RAM realization of `pageRunTicksBatchProg`. -/
theorem realizesBounded_pageRunTicksBatch :
    RealizesBounded .exact pageRunTicksBatchProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hstep : RealizesBounded .exact pageTickIterStepProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
    realize [realizesBounded_pageTick] cases ⟨L, _⟩
  realize [hstep, memoryCost_pageTickIterStepProg_pos] using
    fun _ _ s' => d.1.Valid w ∧ d.1.inFrontier s'.frontier
  · exact h
  · rintro _ _ _ s' ⟨hv', hfr'⟩
    refine ⟨⟨hv', hfr'⟩, hv', ?_⟩
    rw [pageTickIterStepProg, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure,
      (rwConfined_pageTickBoundedProg (hv'.hwEq ▸ hv'.hw_pos)
        Set.Subset.rfl Set.Subset.rfl).frontier_eq]
    exact hfr'

/-- Framed refinement of `iterSwaps PagePairState.tick fuel` on `L.ownedSet` (bounded by
`≤ 80 * fuel` memory operations). -/
theorem pageRunTicksBatchProg_framedTriple {L : PageArenaLayout} {s : Memory.State} {slack : ℕ}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hd : PagePairState.DriftInv (extractPagePair L s.mem) slack)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hti : (extractPagePair L s.mem).totalItems ≤ L.nCap) (fuel : ℕ) :
    let u := extractPageUnperm L s.mem
    let res := iterSwaps PagePairState.tick fuel u.st
    Memory.FramedTriple L.w s (pageRunTicksBatchProg (L, fuel)) (80 * fuel) L.ownedSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  dsimp only
  set u := extractPageUnperm L s.mem
  refine ((Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (c := 80)
    (fun k _ t => Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
      extractPageUnperm L t.mem =
        ⟨(iterSwaps PagePairState.tick k u.st).1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
      (∀ d < L.nCap, arenaPairAt L t.mem d =
        applySwaps (iterSwaps PagePairState.tick k u.st).2 (arenaPairAt L s.mem) d) ∧
      PagePairState.DriftInv (extractPagePair L t.mem) (slack - k) ∧
      (extractPagePair L t.mem).pageSize = L.pgB ∧
      (extractPagePair L t.mem).totalItems ≤ L.nCap)
    ⟨hwf, rfl, rfl, fun _ _ => rfl, hd, hps, hti⟩
    (fun k _ _ t ⟨hwft, hfrt, hut, hart, hdt, hpst, htit⟩ _ => ?_)
    fun _ _ h _ => h).2.call Set.Subset.rfl
    fun _ _ ⟨hwft, hfrt, hut, hart, _⟩ _ =>
      Memory.FramedTriple.pure (c := 0) ⟨rfl, hwft, hfrt, hut, hart⟩).mono (by omega) fun _ _ h => h
  refine ⟨trivial, ((pageTickBoundedProg_framedTriple hwft hvL (hfrt ▸ hfr) hdt.valid hdt.jobValid
    hpst htit).call Set.Subset.rfl fun _ t' ⟨_, hwft', hfrt', hut', hart'⟩ _ =>
      Memory.FramedTriple.pure (a := (0 : ℕ)) ?_).mono (by decide : 80 + 0 ≤ 80) fun _ _ h => h⟩
  have hst' : extractPagePair L t'.mem = (extractPagePair L t.mem).tick.1 :=
    congrArg PageUnpermState.st hut'
  obtain ⟨hdt', hpst', _, htit', _, hsw', _⟩ := PagePairState.tick_driftInv.{0} hdt
  rw [iterSwaps_add (k₁ := k) (k₂ := 1)]
  rcases h_it : iterSwaps PagePairState.tick k u.st with ⟨s₁, sws₁⟩
  simp only [iterSwaps, List.append_nil]
  rw [h_it] at hut hart
  refine ⟨hwft', hfrt'.trans hfrt, by rw [hut', hut], fun d hd_lt => ?_,
    hst'.symm ▸ (Nat.sub_add_eq slack k 1).symm ▸ hdt',
    hst'.symm ▸ hpst'.trans hpst, hst'.symm ▸ htit'.trans_le htit⟩
  have ht_st : extractPagePair L t.mem = s₁ := congrArg PageUnpermState.st hut
  rw [hart' d hd_lt]
  dsimp only [extractPageUnperm]
  rw [applySwaps_eqOn hart (fun sw hsw =>
    ⟨(hsw' sw hsw).1.trans_le htit, (hsw' sw hsw).2.trans_le htit⟩) hd_lt,
    ← applySwaps_append, ht_st]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
