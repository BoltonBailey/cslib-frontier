/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.PageArenaBaseProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Page-Arena Directory/Tail Swaps and Side-Job Launcher (`PageArenaOpsProg`)

This module is an intermediate building block toward the resizable succinct high-probability
dynamic dictionary tracked by `#3167` and `#5356`. In SOSA 2024
([Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul][BenderFarachColtonKuszmaulKuszmaul2024],
Section 6), incremental resizing is motivated at the bucket and table level; the packed page
arena and all Word-RAM swap and side-job launcher programs and proofs in this module are
**original** constructions of this development.

Target consumers:
* `IncrementalRebuild` physical page/tail permutation and job scheduling (`#3167`, `#5356`) consume
  `pageSwapPhysPagesDirProg`, `pageSwapTailSlotsProg`, and `pageMaybeStartJobProg` together with
  their `Memory.FramedTriple`, `RealizesBounded .exact`, and `Memory.RWConfined` certificates.

Built atop `PageArenaBaseProg`, all three `Memory.Prog` operations satisfy
`RealizesBounded .exact` (`¬ReadsWidth`), `Memory.RWConfined`, and `Memory.FramedTriple`:

1. **Directory page swap (`pageSwapPhysPagesDirProg`)**: transposes two physical pages `(p₁, p₂)`
   in the packed `offDir` directory (`pageOf`, `ownerSide`, `ownerVp`), refining
   `PagePairState.swapPhysPages` (`≤ 32` memory operations).
2. **Tail-slot swap (`pageSwapTailSlotsProg`)**: transposes two tail slots `(p₁, p₂)` across
   `offTail` (`tailRes`, `tailOwnerSide`, `tailOwnerRing`) and `itemBase` (`pageSwapPhysProg`),
   refining `PagePairState.swapTailSlots` (`≤ 44` memory operations).
3. **Side-job launcher (`pageMaybeStartJobProg`)**: inspects the header job word and hysteresis
   thresholds to launch `.promote`, `.demoteBuild`, or `.demoteSwap`, refining
   `PagePairState.maybeStartJob` (`≤ 14` memory operations).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.pageSwapPhysPagesDirProg`,
  `pageSwapTailSlotsProg`, `pageMaybeStartJobProg`, `pageWriteJobProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.extractPageUnperm_writePageOf`,
  `extractPageUnperm_writeOwner`, `extractPageUnperm_writeTailRes`,
  `extractPageUnperm_writeTailOwner`, `pageWriteJobProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.rwConfined_pageSwapPhysPagesDirProg`,
  `realizesBounded_pageSwapPhysPagesDir`, `pageSwapPhysPagesDirProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageSwapTailSlots`,
  `rwConfined_pageSwapTailSlotsProg`, `pageSwapTailSlotsProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_pageMaybeStartJob`,
  `rwConfined_pageMaybeStartJobProg`, `pageMaybeStartJobProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Packed Write & Header Job Writer Helpers -/

private theorem hdr_lt {L : PageArenaLayout} {fr : ℕ} (hfr : L.inFrontier fr) {k : ℕ}
    (hk : k < 14) : L.hdrBase + k < fr :=
  lt_of_lt_of_le (Nat.add_lt_add_left hk _) hfr.1

private theorem writeDir_pres {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    {idx : ℕ} (hidx : idx < 4 * L.maxPages) (val : ℕ) :
    (∀ k < 13, writePacked (L.metaBase + L.offDir) L.ptrB L.w mem idx val (L.hdrBase + k) =
      mem (L.hdrBase + k)) ∧
    (∀ i < 16 * L.pgB, readPacked (L.metaBase + L.offTail) L.ptrB L.w
      (writePacked (L.metaBase + L.offDir) L.ptrB L.w mem idx val) i =
      readPacked (L.metaBase + L.offTail) L.ptrB L.w mem i) :=
  let hw := hvL.hwEq ▸ hvL.hw_pos
  have hdt := hvL.hdirTail
  ⟨fun _ hk => writePacked_outside hw mem hidx val fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrDir hm ⟨Nat.le_add_right _ _, by omega⟩,
   fun _ ht => readPacked_writePacked_disjoint hw ht hidx (Or.inr (by omega))⟩

private theorem writeTail_pres {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    {idx : ℕ} (hidx : idx < 16 * L.pgB) (val : ℕ) :
    (∀ k < 13, writePacked (L.metaBase + L.offTail) L.ptrB L.w mem idx val (L.hdrBase + k) =
      mem (L.hdrBase + k)) ∧
    (∀ i < 4 * L.maxPages, readPacked (L.metaBase + L.offDir) L.ptrB L.w
      (writePacked (L.metaBase + L.offTail) L.ptrB L.w mem idx val) i =
      readPacked (L.metaBase + L.offDir) L.ptrB L.w mem i) :=
  let hw := hvL.hwEq ▸ hvL.hw_pos
  have hdt := hvL.hdirTail
  ⟨fun _ hk => writePacked_outside hw mem hidx val fun hm =>
      Set.disjoint_right.mp hvL.hdisjHdrTail hm ⟨Nat.le_add_right _ _, by omega⟩,
   fun _ hd => readPacked_writePacked_disjoint hw hd hidx (Or.inl (by omega))⟩

/-- Update `extractPageUnperm` after writing one packed `pageOf` slot in `L.offDir`. -/
theorem extractPageUnperm_writePageOf {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {vp val : ℕ} (hvp : vp < L.maxPages)
    (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
      (4 * vp + Bool.rec 0 1 side) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          pageOf := fun s' vp' =>
            if s' = side ∧ vp' = vp then val else (extractPagePair L mem).pageOf s' vp' } } := by
  have hpr := writeDir_pres hvL mem
    (by cases side <;> dsimp only <;> omega : 4 * vp + Bool.rec 0 1 side < 4 * L.maxPages) val
  exact extractPageUnperm_of_dir hpr.1
    (extractPagePair_writePageOf (hvL.hwEq ▸ hvL.hw_pos) mem side hvp hval) hpr.2

/-- Update `extractPageUnperm` after writing an owner `(side, vp)` pair in `L.offDir`. -/
theorem extractPageUnperm_writeOwner {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {P sb vp : ℕ} (hP : P < L.maxPages) (hsb : sb < 2 ^ L.ptrB)
    (hvp : vp < 2 ^ L.ptrB) :
    let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb
    let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁ (4 * P + 3) vp
    extractPageUnperm L m₂ =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          ownerSide := Function.update (extractPagePair L mem).ownerSide P (decide (sb ≠ 0))
          ownerVp := Function.update (extractPagePair L mem).ownerVp P vp } } := by
  have h1 := writeDir_pres hvL mem (by omega : 4 * P + 2 < 4 * L.maxPages) sb
  have h2 := writeDir_pres hvL
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w mem (4 * P + 2) sb)
    (by omega : 4 * P + 3 < 4 * L.maxPages) vp
  exact extractPageUnperm_of_dir (fun k hk => (h2.1 k hk).trans (h1.1 k hk))
    (extractPagePair_writeOwner (hvL.hwEq ▸ hvL.hw_pos) mem hP hsb hvp)
    fun i hi => (h2.2 i hi).trans (h1.2 i hi)

/-- Update `extractPageUnperm` after writing one `tailRes` slot in `L.offTail`. -/
theorem extractPageUnperm_writeTailRes {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) (side : Bool) {k val : ℕ} (hk : k < 4 * L.pgB) (hval : val < 2 ^ L.ptrB) :
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
      (4 * L.pgB * Bool.rec 0 1 side + k) val
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailRes := fun s' k' =>
            if s' = side ∧ k' = k then val else (extractPagePair L mem).tailRes s' k' } } := by
  have hpr := writeTail_pres hvL mem
    (by cases side <;> dsimp only <;> omega : 4 * L.pgB * Bool.rec 0 1 side + k < 16 * L.pgB) val
  exact extractPageUnperm_of_tail hpr.1 hpr.2
    (extractPagePair_writeTailRes (hvL.hwEq ▸ hvL.hw_pos) mem side hk hval)

/-- Update `extractPageUnperm` after writing one `tailOwner` slot in `L.offTail`. -/
theorem extractPageUnperm_writeTailOwner {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {res k : ℕ} (side : Bool) (hres : res < 8 * L.pgB) (hk : k < 8 * L.pgB) :
    let enc := 2 * k + if side then 1 else 0
    let m' := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem (8 * L.pgB + res) enc
    extractPageUnperm L m' =
      { extractPageUnperm L mem with
        st := { extractPagePair L mem with
          tailOwnerSide := Function.update (extractPagePair L mem).tailOwnerSide res side
          tailOwnerRing := Function.update (extractPagePair L mem).tailOwnerRing res k } } := by
  dsimp only
  rw [show (if side then 1 else 0) = Bool.rec 0 1 side by cases side <;> rfl]
  have hpr := writeTail_pres hvL mem (by omega : 8 * L.pgB + res < 16 * L.pgB)
    (2 * k + Bool.rec 0 1 side)
  have := hvL.hpgTail
  exact extractPageUnperm_of_tail hpr.1 hpr.2
    (extractPagePair_writeTailOwner (hvL.hwEq ▸ hvL.hw_pos) mem side hres
      (by cases side <;> dsimp only <;> omega))

private theorem extractPageUnperm_writeJob {L : PageArenaLayout} (hvL : L.Valid L.w) (mem : ℕ → ℕ)
    (jk js jc : ℕ) :
    let m' := Function.update (Function.update (Function.update mem
      (L.hdrBase + 9) jk) (L.hdrBase + 10) js) (L.hdrBase + 11) jc
    extractPageUnperm L m' = { extractPageUnperm L mem with
      st := { extractPagePair L mem with job := decodePageJob jk js jc } } := by
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have hout {A : Set ℕ} (hA : Disjoint L.hdrSet A) {a : ℕ} (ha : a ∈ A) :
      Function.update (Function.update (Function.update mem (L.hdrBase + 9) jk)
        (L.hdrBase + 10) js) (L.hdrBase + 11) jc a = mem a := by
    have hno (k : ℕ) (hk : k < 14) : a ≠ L.hdrBase + k := fun heq =>
      Set.disjoint_right.mp hA ha (heq ▸ ⟨Nat.le_add_right _ _, by omega⟩)
    rw [Function.update_of_ne (hno 11 (by decide)), Function.update_of_ne (hno 10 (by decide)),
      Function.update_of_ne (hno 9 (by decide))]
  exact extractPageUnperm_of_job
    (fun k _ h9 h10 h11 => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)])
    (fun _ hd => readPacked_congr hw (fun _ ha => hout hvL.hdisjHdrDir ha) hd)
    (fun _ ht => readPacked_congr hw (fun _ ha => hout hvL.hdisjHdrTail ha) ht)
    (by
      dsimp only [extractPagePair]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self, Function.update_of_ne (by omega), Function.update_self,
        Function.update_self])

/-- Write the 3-word active job tuple `(jk, js, jc)` to header slots `hb + 9..11`. -/
@[expose] def pageWriteJobProg (hb jk js jc : ℕ) : Memory.Prog Unit :=
  pageWriteScalarTripleProg ((hb + 9, (hb + 10, hb + 11)), (jk, (js, jc)))

/-- Framed postcondition for `pageWriteJobProg` updating `extractPageUnperm`'s active `job`. -/
theorem pageWriteJobProg_framedTriple {L : PageArenaLayout} {jk js jc : ℕ} {S : Set ℕ}
    {s : Memory.State} (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hjk : Fits L.w jk) (hjs : Fits L.w js) (hjc : Fits L.w jc) (hsub : L.hdrSet ⊆ S) :
    Memory.FramedTriple L.w s (pageWriteJobProg L.hdrBase jk js jc) 3 S
      fun r t => r = () ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = { extractPageUnperm L s.mem with
          st := { extractPagePair L s.mem with job := decodePageJob jk js jc } } :=
  have hm {k} (hk : k < 14) : L.hdrBase + k ∈ S := hsub ⟨Nat.le_add_right _ _, by omega⟩
  (pageWriteScalarTripleProg_framedTriple (hdr_lt hfr (by decide)) (hdr_lt hfr (by decide))
    (hdr_lt hfr (by decide)) hjk hjs hjc (hm (by decide)) (hm (by decide))
    (hm (by decide))).mono le_rfl fun _ _ ⟨hr, ht⟩ =>
      ht ▸ ⟨hr, rfl, extractPageUnperm_writeJob hvL s.mem jk js jc⟩

/-! ## Section 2: Directory Physical Page Swap (`pageSwapPhysPagesDirProg`) -/

/-- Swap two physical pages `p₁` and `p₂` inside the `offDir` directory (`pageOf`, `ownerSide`,
`ownerVp`), refining `PagePairState.swapPhysPages` (`¬ReadsWidth`, bounded by `≤ 32` memory
operations). -/
def pageSwapPhysPagesDirProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ < L.maxPages ∧ p₂ < L.maxPages then do
      let o₁ ← pageReadOwnerProg (L, p₁)
      let o₂ ← pageReadOwnerProg (L, p₂)
      pageWritePageOfProg ((L, o₁), p₂)
      pageWritePageOfProg ((L, o₂), p₁)
      pageWriteOwnerProg ((L, p₁), o₂)
      pageWriteOwnerProg ((L, p₂), o₁)
    else
      pure ()

/-- Confine reads and writes of `pageSwapPhysPagesDirProg` to `L.dirSet`. -/
theorem rwConfined_pageSwapPhysPagesDirProg {L : PageArenaLayout} {p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) (hW : L.dirSet ⊆ W) :
    Memory.RWConfined R W s (pageSwapPhysPagesDirProg (L, (p₁, p₂))) :=
  Memory.RWConfined.ite (fun _ =>
    Memory.RWConfined.bind_same
      ((rwConfined_pageReadOwnerProg hw hR).mono Set.Subset.rfl (Set.empty_subset _))
      (Memory.RWConfined.bind_same
        ((rwConfined_pageReadOwnerProg hw hR).mono Set.Subset.rfl (Set.empty_subset _))
        (Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hR hW)
          (Memory.RWConfined.bind_same (rwConfined_pageWritePageOfProg hw hR hW)
            (Memory.RWConfined.bind_same (rwConfined_pageWriteOwnerProg hw hR hW)
              (rwConfined_pageWriteOwnerProg hw hR hW))))))
    fun _ => Memory.RWConfined.pure _

/-- Exact width-oblivious Word-RAM realization of `pageSwapPhysPagesDirProg`. -/
theorem realizesBounded_pageSwapPhysPagesDir :
    RealizesBounded .exact pageSwapPhysPagesDirProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadOwner, realizesBounded_pageWritePageOf,
    realizesBounded_pageWriteOwner] cases ⟨L, p₁, p₂⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hw := hv.hwEq ▸ hv.hw_pos
    have hwp (sb vp v s') := (rwConfined_pageWritePageOfProg (L := L) (sb := sb) (vp := vp)
      (val := v) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hwo (P sb vp s') := (rwConfined_pageWriteOwnerProg (L := L) (P := P) (sb := sb) (vp := vp)
      (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [clientState_pageReadOwnerProg, hwp, hwo]
    exact hfr

/-- Four-step packed-memory state chain shared between swap framing and extraction proofs. -/
private structure SwapMemChain where
  m₁ : ℕ → ℕ
  m₂ : ℕ → ℕ
  m₃ : ℕ → ℕ
  m₄ : ℕ → ℕ

private noncomputable abbrev swapPhysMemChain (L : PageArenaLayout) (mem : ℕ → ℕ)
    (p₁ p₂ : ℕ) : SwapMemChain :=
  let st := extractPagePair L mem
  let sb₁ := if st.ownerSide p₁ then 1 else 0
  let sb₂ := if st.ownerSide p₂ then 1 else 0
  let m₁ := writePacked (L.metaBase + L.offDir) L.ptrB L.w mem
    (4 * st.ownerVp p₁ + if sb₁ = 0 then 0 else 1) p₂
  let m₂ := writePacked (L.metaBase + L.offDir) L.ptrB L.w m₁
    (4 * st.ownerVp p₂ + if sb₂ = 0 then 0 else 1) p₁
  let m₃ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₂ (4 * p₁ + 2) sb₂) (4 * p₁ + 3)
    (st.ownerVp p₂)
  let m₄ := writePacked (L.metaBase + L.offDir) L.ptrB L.w
    (writePacked (L.metaBase + L.offDir) L.ptrB L.w m₃ (4 * p₂ + 2) sb₁) (4 * p₂ + 3)
    (st.ownerVp p₁)
  ⟨m₁, m₂, m₃, m₄⟩

private theorem swapPhysPages_extract_eq {L : PageArenaLayout} (hvL : L.Valid L.w)
    (mem : ℕ → ℕ) {p₁ p₂ : ℕ} (hp₁ : p₁ < L.maxPages) (hp₂ : p₂ < L.maxPages)
    (hv₁ : (extractPagePair L mem).ownerVp p₁ < L.maxPages)
    (hv₂ : (extractPagePair L mem).ownerVp p₂ < L.maxPages) :
    extractPageUnperm L (swapPhysMemChain L mem p₁ p₂).m₄ =
      { extractPageUnperm L mem with st := (extractPagePair L mem).swapPhysPages p₁ p₂ } := by
  dsimp only [swapPhysMemChain]
  set st := extractPagePair L mem
  have hvp_lt {v} (h : v < L.maxPages) : v < 2 ^ L.ptrB :=
    (h.trans_le (Nat.le_mul_of_pos_left _ (by decide))).trans hvL.hmaxPagesCap
  have hsb_lt (b : Bool) : (if b then 1 else 0) < 2 ^ L.ptrB :=
    ((by cases b <;> decide : _ < 4).trans_le
      (hvL.hmaxPages.trans (Nat.le_mul_of_pos_left _ (by decide)))).trans hvL.hmaxPagesCap
  have hwp_st {base b w m i v} :
      extractPagePair L (writePacked base b w m i v) =
        (extractPageUnperm L (writePacked base b w m i v)).st := rfl
  simp only [show ∀ b : Bool, (if (if b then 1 else 0) = 0 then 0 else 1) = Bool.rec 0 1 b by
    rintro (_ | _) <;> rfl]
  rw [extractPageUnperm_writeOwner hvL _ hp₂ (hsb_lt _) (hvp_lt hv₁), hwp_st,
    extractPageUnperm_writeOwner hvL _ hp₁ (hsb_lt _) (hvp_lt hv₂), hwp_st,
    extractPageUnperm_writePageOf hvL _ (st.ownerSide p₂) hv₂ (hvp_lt hp₁), hwp_st,
    extractPageUnperm_writePageOf hvL _ (st.ownerSide p₁) hv₁ (hvp_lt hp₂)]
  dsimp only [PagePairState.swapPhysPages, st]
  congr 1
  congr 1
  · ext s' k'
    simp only [Function.update]
    split_ifs <;> simp_all
  · ext P
    cases st.ownerSide p₁ <;> cases st.ownerSide p₂ <;>
      by_cases h2 : P = p₂ <;> by_cases h1 : P = p₁ <;> simp [Function.update, h1, h2]

/-- Framed refinement of `PagePairState.swapPhysPages` on `L.dirSet` (bounded by `≤ 32`
memory operations). -/
theorem pageSwapPhysPagesDirProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {p₁ p₂ : ℕ} (hp₁ : p₁ < L.maxPages) (hp₂ : p₂ < L.maxPages)
    (hv₁ : (extractPagePair L s.mem).ownerVp p₁ < L.maxPages)
    (hv₂ : (extractPagePair L s.mem).ownerVp p₂ < L.maxPages) :
    Memory.FramedTriple L.w s (pageSwapPhysPagesDirProg (L, (p₁, p₂))) 32 L.dirSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          { extractPageUnperm L s.mem with
            st := (extractPagePair L s.mem).swapPhysPages p₁ p₂ } := by
  have hwf_wp {m idx val} (h : Memory.WellFormed L.w ⟨m, s.frontier⟩) :
      Memory.WellFormed L.w
        ⟨writePacked (L.metaBase + L.offDir) L.ptrB L.w m idx val, s.frontier⟩ :=
    wellFormed_writePacked (hvL.hwEq ▸ hvL.hptrB) h
  set st := extractPagePair L s.mem
  let mc := swapPhysMemChain L s.mem p₁ p₂
  have hwf₁ : Memory.WellFormed L.w ⟨mc.m₁, s.frontier⟩ := hwf_wp hwf
  have hwf₂ : Memory.WellFormed L.w ⟨mc.m₂, s.frontier⟩ := hwf_wp hwf₁
  have hwf₃ : Memory.WellFormed L.w ⟨mc.m₃, s.frontier⟩ := hwf_wp (hwf_wp hwf₂)
  have _ := pageReadOwnerProg_framedTriple hvL hfr (P := p₁)
  have _ := pageReadOwnerProg_framedTriple hvL hfr (P := p₂)
  have _ := pageWritePageOfProg_framedTriple hwf hvL hfr
    (sb := if st.ownerSide p₁ then 1 else 0) (val := p₂) hv₁ Set.Subset.rfl
  have hwp₂ := pageWritePageOfProg_framedTriple hwf₁ hvL hfr
    (sb := if st.ownerSide p₂ then 1 else 0) (val := p₁) hv₂ Set.Subset.rfl
  have hwo₁ := pageWriteOwnerProg_framedTriple (P := p₁)
    (sb := if st.ownerSide p₂ then 1 else 0) (vp := st.ownerVp p₂) hwf₂ hvL hfr hp₁ Set.Subset.rfl
  have hwo₂ := pageWriteOwnerProg_framedTriple (P := p₂)
    (sb := if st.ownerSide p₁ then 1 else 0) (vp := st.ownerVp p₁) hwf₃ hvL hfr hp₂ Set.Subset.rfl
  dsimp only [mc, swapPhysMemChain] at hwp₂ hwo₁ hwo₂
  unfold pageSwapPhysPagesDirProg
  framed_triple [hp₁, hp₂]
  exact ⟨rfl, hwf_wp (hwf_wp hwf₃), rfl, swapPhysPages_extract_eq hvL s.mem hp₁ hp₂ hv₁ hv₂⟩


/-! ## Section 3: `pageSwapTailSlotsProg` and `pageMaybeStartJobProg` -/

/-- Swap physical tail slots `(p₁, p₂)` in both `offTail` metadata and physical `itemBase`
(`RealizesBounded .exact`, `¬ReadsWidth`, bounded by `≤ 44` memory operations). -/
def pageSwapTailSlotsProg : PageArenaLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (p₁, p₂)) =>
    if p₁ = p₂ then
      pure ()
    else if p₁ < L.nCap ∧ p₂ < L.nCap then do
      let r₁ ← pure (p₁ % (8 * L.pgB))
      let r₂ ← pure (p₂ % (8 * L.pgB))
      let ow₁ ← pageReadTailOwnerProg (L, r₁)
      let ow₂ ← pageReadTailOwnerProg (L, r₂)
      pageWriteTailResProg ((L, ow₁), r₂)
      pageWriteTailResProg ((L, ow₂), r₁)
      pageWriteTailOwnerProg ((L, r₁), ow₂)
      pageWriteTailOwnerProg ((L, r₂), ow₁)
      pageSwapPhysProg (L, (p₁, p₂))
    else
      pure ()

/-- Confine reads and writes of `pageSwapTailSlotsProg` to `L.tailSet ∪ L.itemSet`. -/
theorem rwConfined_pageSwapTailSlotsProg {L : PageArenaLayout} {p₁ p₂ : ℕ} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w)
    (hR : L.tailSet ∪ L.itemSet ⊆ R) (hW : L.tailSet ∪ L.itemSet ⊆ W) :
    Memory.RWConfined R W s (pageSwapTailSlotsProg (L, (p₁, p₂))) := by
  have hRt : L.tailSet ⊆ R := Set.subset_union_left.trans hR
  have hWt : L.tailSet ⊆ W := Set.subset_union_left.trans hW
  have hRi : L.itemSet ⊆ R := Set.subset_union_right.trans hR
  have hWi : L.itemSet ⊆ W := Set.subset_union_right.trans hW
  dsimp only [pageSwapTailSlotsProg]
  simp only [pure_bind]
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ =>
    Memory.RWConfined.ite (fun _ =>
      Memory.RWConfined.bind_same
        ((rwConfined_pageReadTailOwnerProg hw hRt).mono Set.Subset.rfl (Set.empty_subset _))
        (Memory.RWConfined.bind_same
          ((rwConfined_pageReadTailOwnerProg hw hRt).mono Set.Subset.rfl (Set.empty_subset _))
          (Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw hRt hWt)
            (Memory.RWConfined.bind_same (rwConfined_pageWriteTailResProg hw hRt hWt)
              (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hWt)
                (Memory.RWConfined.bind_same (rwConfined_pageWriteTailOwnerProg hw hRt hWt)
                  (rwConfined_pageSwapPhysProg hw hRi hWi)))))))
      fun _ => Memory.RWConfined.pure _

private theorem tailOwner_prog_bounds {L : PageArenaLayout} {w r : ℕ}
    (hv : L.Valid w) (s' : Memory.State) (hr : r < 8 * L.pgB) :
    ((Memory.spec 0).clientResult s' (pageReadTailOwnerProg (L, r))).1 ≤ 1 ∧
    ((Memory.spec 0).clientResult s' (pageReadTailOwnerProg (L, r))).2 < 2 ^ L.ptrB / 2 := by
  have hpow_even : 2 ∣ 2 ^ L.ptrB := dvd_pow_self 2 fun h0 => by
    have := hv.hpgTail
    have := hv.hpgB
    rw [h0, pow_zero] at *
    omega
  rw [clientResult_pageReadTailOwnerProg]
  refine ⟨by cases (extractPagePair L s'.mem).tailOwnerSide r <;> simp, ?_⟩
  simp only [extractPagePair, ite_eq_left hr]
  exact Nat.div_lt_div_of_lt_of_dvd hpow_even (readPacked_lt _ _ _ _ _)

/-- Exact width-oblivious Word-RAM realization of `pageSwapTailSlotsProg`. -/
theorem realizesBounded_pageSwapTailSlots :
    RealizesBounded .exact pageSwapTailSlotsProg
      (WordEncoding.encode (α := PageArenaLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadTailOwner, realizesBounded_pageWriteTailRes,
    realizesBounded_pageWriteTailOwner, realizesBounded_pageSwapPhys] cases ⟨L, p₁, p₂⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.tailBounds
    have := hv.hnCapFit
    have := hv.pow_ptrB_le
    have := hv.hpgTail
    have hw := hv.hwEq ▸ hv.hw_pos
    have h1 : p₁ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
    have h2 : p₂ % (8 * L.pgB) < 8 * L.pgB := Nat.mod_lt _ (by omega)
    have hf_wtr (sb k val s') := (rwConfined_pageWriteTailResProg (L := L) (sb := sb) (k := k)
      (val := val) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    have hf_wto (res sb ring s') := (rwConfined_pageWriteTailOwnerProg (L := L) (res := res)
      (sb := sb) (k := ring) (s := s') hw Set.Subset.rfl Set.Subset.rfl).frontier_eq (w := 0)
    simp only [Fits, clientState_pageReadTailOwnerProg, hf_wtr, hf_wto] at *
    have := tailOwner_prog_bounds hv s h1
    have := tailOwner_prog_bounds hv s h2
    first | exact hfr | omega

private noncomputable abbrev swapTailMemChain (L : PageArenaLayout) (mem : ℕ → ℕ)
    (p₁ p₂ : ℕ) : SwapMemChain :=
  let st := extractPagePair L mem
  let r₁ := p₁ % (8 * L.pgB)
  let r₂ := p₂ % (8 * L.pgB)
  let m₁ := writePacked (L.metaBase + L.offTail) L.ptrB L.w mem
    (4 * L.pgB * (if st.tailOwnerSide r₁ then 1 else 0) + st.tailOwnerRing r₁) r₂
  let m₂ := writePacked (L.metaBase + L.offTail) L.ptrB L.w m₁
    (4 * L.pgB * (if st.tailOwnerSide r₂ then 1 else 0) + st.tailOwnerRing r₂) r₁
  let m₃ := writePacked (L.metaBase + L.offTail) L.ptrB L.w m₂ (8 * L.pgB + r₁)
    (2 * st.tailOwnerRing r₂ + if st.tailOwnerSide r₂ then 1 else 0)
  let m₄ := writePacked (L.metaBase + L.offTail) L.ptrB L.w m₃ (8 * L.pgB + r₂)
    (2 * st.tailOwnerRing r₁ + if st.tailOwnerSide r₁ then 1 else 0)
  ⟨m₁, m₂, m₃, m₄⟩

/-- Post-state frontier, extracted `PageUnpermState`, and per-slot `arenaPairAt` equality after
the four `offTail` writes of `swapTailMemChain` followed by `pageSwapPhysProg`. -/
private theorem swapTailSlots_extract_eq {L : PageArenaLayout} {s t : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) (hp1 : p₁ < L.nCap) (hp2 : p₂ < L.nCap)
    (hto1 : (extractPagePair L s.mem).tailOwnerRing (p₁ % (8 * L.pgB)) < 4 * L.pgB)
    (hto2 : (extractPagePair L s.mem).tailOwnerRing (p₂ % (8 * L.pgB)) < 4 * L.pgB)
    (ht : t = (Memory.spec 0).clientState ⟨(swapTailMemChain L s.mem p₁ p₂).m₄, s.frontier⟩
      (pageSwapPhysProg (L, (p₁, p₂)))) :
    let u := extractPageUnperm L s.mem
    let res := u.st.swapTailSlots p₁ p₂
    t.frontier = s.frontier ∧
      extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
      ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  set st := extractPagePair L s.mem
  set r₁ := p₁ % (8 * L.pgB)
  set r₂ := p₂ % (8 * L.pgB)
  have hw := hvL.hwEq ▸ hvL.hw_pos
  have := hvL.hpgTail
  have := hvL.hpgB
  have hm1 : r₁ < 8 * L.pgB := Nat.mod_lt _ (by omega)
  have hm2 : r₂ < 8 * L.pgB := Nat.mod_lt _ (by omega)
  let s4 : Memory.State := ⟨(swapTailMemChain L s.mem p₁ p₂).m₄, s.frontier⟩
  have hrw := rwConfined_pageSwapPhysProg (L := L) (p₁ := p₁) (p₂ := p₂) (s := s4)
    hw Set.Subset.rfl Set.Subset.rfl
  have hex : extractPageUnperm L s4.mem =
      { extractPageUnperm L s.mem with st := (st.swapTailSlots p₁ p₂).1 } := by
    have hwp_st {base b w m i v} :
        extractPagePair L (writePacked base b w m i v) =
          (extractPageUnperm L (writePacked base b w m i v)).st := rfl
    dsimp only [s4, swapTailMemChain]
    rw [extractPageUnperm_writeTailOwner hvL _ (st.tailOwnerSide r₁) hm2 (hto1.trans (by omega)),
      hwp_st, extractPageUnperm_writeTailOwner hvL _ (st.tailOwnerSide r₂) hm1
        (hto2.trans (by omega)), hwp_st]
    simp only [← show ∀ b : Bool, Bool.rec 0 1 b = if b then 1 else 0 by rintro (_ | _) <;> rfl]
    rw [extractPageUnperm_writeTailRes hvL _ (st.tailOwnerSide r₂) hto2 (hm1.trans_le (by omega)),
      hwp_st, extractPageUnperm_writeTailRes hvL s.mem (st.tailOwnerSide r₁) hto1
        (hm2.trans_le (by omega)),
      congrArg Prod.fst (PagePairState.swapTailSlots_of_ne st hne),
      show st.pageSize = L.pgB from hps]
  have har {d} (hd : d < L.nCap) :
      arenaPairAt L (swapTailMemChain L s.mem p₁ p₂).m₄ d = arenaPairAt L s.mem d :=
    arenaPairAt_congr hw (fun a ha => by
      have hout : a ∉ L.tailSet := fun ht' =>
        Set.disjoint_left.mp hvL.disjoint_item_meta ha (Or.inr ht')
      have hlim (s : Bool) {k} (hk : k < 4 * L.pgB) :
          4 * L.pgB * (if s then 1 else 0) + k < 16 * L.pgB := by cases s <;> simp <;> omega
      dsimp only [swapTailMemChain]
      rw [writePacked_outside hw _ (by omega : 8 * L.pgB + r₂ < 16 * L.pgB) _ hout,
        writePacked_outside hw _ (by omega : 8 * L.pgB + r₁ < 16 * L.pgB) _ hout,
        writePacked_outside hw _ (hlim (st.tailOwnerSide r₂) hto2) _ hout,
        writePacked_outside hw _ (hlim (st.tailOwnerSide r₁) hto1) _ hout]) hd
  refine ⟨ht ▸ hrw.frontier_eq, ?_, fun d hd => ?_⟩
  · rw [ht, extractPageUnperm_of_modifies_disjoint (s := s4) hw hfr
      hvL.disjoint_item_meta hrw.modifies, hex]
    rfl
  · rw [ht, arenaPairAt_pageSwapPhysProg hw _ hp1 hp2,
      congrArg Prod.snd (PagePairState.swapTailSlots_of_ne _ hne), applySwaps_cons, applySwaps_nil]
    simp only [PhysSwap.apply, ite_eq_right hne, Function.update_apply, har hp1, har hp2, har hd]

/-- Framed refinement of `PagePairState.swapTailSlots` on `L.tailSet ∪ L.itemSet` (bounded by
`≤ 44` memory operations). -/
theorem pageSwapTailSlotsProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    {p₁ p₂ : ℕ} (hp₁ : p₁ < L.nCap) (hp₂ : p₂ < L.nCap)
    (hto₁ : (extractPagePair L s.mem).tailOwnerRing (p₁ % (8 * L.pgB)) < 4 * L.pgB)
    (hto₂ : (extractPagePair L s.mem).tailOwnerRing (p₂ % (8 * L.pgB)) < 4 * L.pgB) :
    let u := extractPageUnperm L s.mem
    let res := u.st.swapTailSlots p₁ p₂
    Memory.FramedTriple L.w s (pageSwapTailSlotsProg (L, (p₁, p₂))) 44 (L.tailSet ∪ L.itemSet)
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨res.1, u.cleanPhase, u.cleanVp, u.cleanOff⟩ ∧
        ∀ d < L.nCap, arenaPairAt L t.mem d = applySwaps res.2 (arenaPairAt L s.mem) d := by
  by_cases heq : p₁ = p₂
  · subst heq
    dsimp only [pageSwapTailSlotsProg]
    rw [ite_eq_left rfl, PagePairState.swapTailSlots_self]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl, fun _ _ => rfl⟩
  · dsimp only
    set st := extractPagePair L s.mem
    set r₁ := p₁ % (8 * L.pgB)
    set r₂ := p₂ % (8 * L.pgB)
    have hm1 : r₁ < 8 * L.pgB := Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)
    have hm2 : r₂ < 8 * L.pgB := Nat.mod_lt _ (Nat.mul_pos (by decide) hvL.pgB_pos)
    have hwb := hvL.hwEq ▸ hvL.hptrB
    let mc := swapTailMemChain L s.mem p₁ p₂
    have hwf1 : Memory.WellFormed L.w ⟨mc.m₁, s.frontier⟩ := wellFormed_writePacked hwb hwf
    have hwf2 : Memory.WellFormed L.w ⟨mc.m₂, s.frontier⟩ := wellFormed_writePacked hwb hwf1
    have hwf3 : Memory.WellFormed L.w ⟨mc.m₃, s.frontier⟩ := wellFormed_writePacked hwb hwf2
    have _ := pageReadTailOwnerProg_framedTriple hvL hfr (res := r₁)
    have _ := pageReadTailOwnerProg_framedTriple hvL hfr (res := r₂)
    have hwtr1 := pageWriteTailResProg_framedTriple (sb := if st.tailOwnerSide r₁ then 1 else 0)
      (val := r₂) hwf hvL hfr hto₁ (Set.subset_union_left (t := L.itemSet))
    have hwtr2 := pageWriteTailResProg_framedTriple (sb := if st.tailOwnerSide r₂ then 1 else 0)
      (val := r₁) hwf1 hvL hfr hto₂ (Set.subset_union_left (t := L.itemSet))
    have hwto1 := pageWriteTailOwnerProg_framedTriple (sb := if st.tailOwnerSide r₂ then 1 else 0)
      (k := st.tailOwnerRing r₂) hwf2 hvL hfr hm1 (Set.subset_union_left (t := L.itemSet))
    have hwto2 := pageWriteTailOwnerProg_framedTriple (sb := if st.tailOwnerSide r₁ then 1 else 0)
      (k := st.tailOwnerRing r₁) hwf3 hvL hfr hm2 (Set.subset_union_left (t := L.itemSet))
    obtain ⟨_, _, _, ht_eq, hsw, _, hr_swap, hwft, _⟩ :=
      (pageSwapPhysProg_framedTriple (s := ⟨mc.m₄, s.frontier⟩) (p₁ := p₁) (p₂ := p₂)
        (S := L.tailSet ∪ L.itemSet) (wellFormed_writePacked hwb hwf3) hvL hfr
        Set.subset_union_right).exists_eq
    have hsb : ∀ b : Bool, (if (if b then 1 else 0) = 0 then 0 else 1) = if b then 1 else 0 :=
      by rintro (_ | _) <;> rfl
    rw [hsb (st.tailOwnerSide r₁)] at hwtr1 hwto2
    rw [hsb (st.tailOwnerSide r₂)] at hwtr2 hwto1
    dsimp only [mc, swapTailMemChain] at hwtr2 hwto1 hwto2 hsw ht_eq
    dsimp only [pageSwapTailSlotsProg]
    rw [pure_bind, pure_bind]
    framed_triple [heq, hp₁, hp₂]
    exact ⟨hr_swap, hwft, swapTailSlots_extract_eq hvL hfr hps heq hp₁ hp₂ hto₁ hto₂ ht_eq.symm⟩

/-- 3-word job specification returned by the side-job launcher checks (`kind = 0` for none;
`1 = promote`, `2 = demoteSwap`, `3 = demoteBuild`). -/
private structure PageJobWord where
  kind : ℕ
  side : ℕ
  cur : ℕ

private word_enc_structure encPageJobWord : PageJobWord where
  kind : wordWords, side : wordWords, cur : wordWords

private instance : WordEncoding PageJobWord := ⟨3, encPageJobWord⟩

private abbrev encodePageJobWord : Option PageJob → PageJobWord
  | none => ⟨0, 0, 0⟩
  | some j => ⟨encodePageJobKind j, encodePageJobSide j, encodePageJobCur j⟩

private def pageStartDemoteCheckProg :
    PageArenaLayout × ((ℕ × ℕ) × ℕ) → Memory.Prog PageJobWord
  | (L, ((sb, qs), qTot)) => do
    let pLast ← pageReadPageOfProg (L, (sb, qs - 1))
    if pLast = qTot - 1 then
      pure ⟨3, sb, 0⟩
    else
      pure ⟨2, sb, 0⟩

private theorem rwConfined_pageStartDemoteCheckProg {L : PageArenaLayout} {sb qs qTot : ℕ}
    {R : Set ℕ} {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageStartDemoteCheckProg (L, ((sb, qs), qTot))) :=
  Memory.RWConfined.bind_same (rwConfined_pageReadPageOfProg hw hR)
    (Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ => Memory.RWConfined.pure _)

private theorem realizesBounded_pageStartDemoteCheck :
    RealizesBounded .exact pageStartDemoteCheckProg
      (WordEncoding.encode (α := PageArenaLayout × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := PageJobWord))
      (fun w (L, ((_, qs), qTot)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ 0 < qs ∧ 0 < qTot) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadPageOf] cases ⟨L, ⟨sb, qs⟩, qTot⟩
  all_goals
    obtain ⟨hv, hfr, hqs, hqt⟩ := h
    have := hv.dirBounds
    dsimp only [Fits] at *
    omega

private def pageStartSideCheckProg :
    (PageArenaLayout × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog PageJobWord
  | ((L, sb), ((q0, q1), r)) =>
    if 11 * L.pgB ≤ 4 * r then
      pure ⟨1, sb, 0⟩
    else
      let qs := if sb = 0 then q0 else q1
      if 0 < qs ∧ 4 * r ≤ 5 * L.pgB then
        pageStartDemoteCheckProg (L, ((sb, qs), q0 + q1))
      else
        pure ⟨0, 0, 0⟩

private theorem rwConfined_pageStartSideCheckProg {L : PageArenaLayout} {sb q0 q1 r : ℕ}
    {R : Set ℕ} {s : Memory.State} (hw : 0 < L.w) (hR : L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageStartSideCheckProg ((L, sb), ((q0, q1), r))) :=
  Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) fun _ =>
    Memory.RWConfined.ite (fun _ => rwConfined_pageStartDemoteCheckProg hw hR)
      fun _ => Memory.RWConfined.pure _

private theorem realizesBounded_pageStartSideCheck :
    RealizesBounded .exact pageStartSideCheckProg
      (WordEncoding.encode (α := (PageArenaLayout × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := PageJobWord))
      (fun w ((L, _), ((q0, q1), r)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ q0 + q1 ≤ L.maxPages ∧ r < 4 * L.pgB)
      (fun _ _ => 0) := by
  realize [realizesBounded_pageStartDemoteCheck] cases ⟨⟨L, sb⟩, ⟨⟨q0, q1⟩, r⟩⟩
  all_goals
    obtain ⟨hv, hfr, hsum, hr_lt⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    dsimp only [Fits] at *
    (try split_ifs at *) <;> omega

private def pageStartSideProg : PageArenaLayout × ℕ → Memory.Prog PageJobWord
  | (L, sb) => do
    let fp ← pageReadScalarPairProg (L.hdrBase + 3, L.hdrBase + 4)
    let r ← Memory.read (L.hdrBase + if sb = 0 then 5 else 6)
    if fp.1 < L.maxPages ∧ fp.2 < L.maxPages ∧ fp.1 + fp.2 ≤ L.maxPages ∧ r < 4 * L.pgB then
      pageStartSideCheckProg ((L, sb), (fp, r))
    else
      pure ⟨0, 0, 0⟩

private theorem rwConfined_pageStartSideProg {L : PageArenaLayout} {sb : ℕ} {R : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.hdrSet ∪ L.dirSet ⊆ R) :
    Memory.RWConfined R ∅ s (pageStartSideProg (L, sb)) :=
  have hh {k} (hk : k < 14) : L.hdrBase + k ∈ R := hR (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)
  Memory.RWConfined.bind_same
    (rwConfined_pageReadScalarPairProg _ _ (hh (by decide)) (hh (by decide)))
    (Memory.RWConfined.read_bind (by split_ifs <;> exact hh (by decide))
      (Memory.RWConfined.ite
        (fun _ => rwConfined_pageStartSideCheckProg hw (Set.subset_union_right.trans hR))
        fun _ => Memory.RWConfined.pure _))

private theorem realizesBounded_pageStartSide :
    RealizesBounded .exact pageStartSideProg
      (WordEncoding.encode (α := PageArenaLayout × ℕ))
      (WordEncoding.encode (α := PageJobWord))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageReadScalarPair, realizesBounded_pageStartSideCheck] cases ⟨L, sb⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hv.tailBounds
    have := hfr.1
    have := hmem.frontier_fits
    simp only [Fits, clientState_pageReadScalarPairProg] at *
    first | exact hfr | omega

/-- Realize `PagePairState.maybeStartJob` in `Memory.Prog` (`¬ReadsWidth`, bounded by `≤ 14`
memory operations).

The launcher guards on strict per-side page bounds (`fullPages false < L.maxPages` and
`fullPages true < L.maxPages`, with `fullPages false + fullPages true ≤ L.maxPages`); callers with
`totalItems ≤ L.nCap` satisfy `totalPages + 2 ≤ L.maxPages` via `totalPages_add_two_le`
and hence the stronger `totalPages < L.maxPages` premise of `pageMaybeStartJobProg_framedTriple`. -/
def pageMaybeStartJobProg : PageArenaLayout → Memory.Prog Unit
  | L => do
    let jk ← Memory.read (L.hdrBase + 9)
    if jk = 0 ∨ 4 ≤ jk then do
      let j0 ← pageStartSideProg (L, 0)
      if j0.kind ≠ 0 then
        pageWriteJobProg L.hdrBase j0.kind j0.side j0.cur
      else do
        let j1 ← pageStartSideProg (L, 1)
        if j1.kind ≠ 0 then
          pageWriteJobProg L.hdrBase j1.kind j1.side j1.cur
        else
          pure ()
    else
      pure ()

/-- Confine reads of `pageMaybeStartJobProg` to `L.hdrSet ∪ L.dirSet` and writes to `L.hdrSet`. -/
theorem rwConfined_pageMaybeStartJobProg {L : PageArenaLayout} {R W : Set ℕ}
    {s : Memory.State} (hw : 0 < L.w) (hR : L.hdrSet ∪ L.dirSet ⊆ R) (hW : L.hdrSet ⊆ W) :
    Memory.RWConfined R W s (pageMaybeStartJobProg L) := by
  have hh {k} (hk : k < 14) : L.hdrBase + k ∈ W := hW ⟨Nat.le_add_right _ _, by omega⟩
  have hst (sb : ℕ) : (Memory.spec 0).clientState s (pageStartSideProg (L, sb)) = s :=
    (rwConfined_pageStartSideProg hw hR).clientState_eq_of_empty
  have hss (sb : ℕ) := (rwConfined_pageStartSideProg (sb := sb) (s := s) hw hR).mono
    Set.Subset.rfl (Set.empty_subset W)
  have hwj (j : PageJobWord) := rwConfined_pageWriteScalarTripleProg (R := R) (W := W) (s := s)
    (v₁ := j.kind) (v₂ := j.side) (v₃ := j.cur) (hh (k := 9) (by decide))
    (hh (k := 10) (by decide)) (hh (k := 11) (by decide))
  refine Memory.RWConfined.read_bind (hR (Or.inl ⟨Nat.le_add_right _ _, by omega⟩))
    (Memory.RWConfined.ite (fun _ => Memory.RWConfined.bind_same (hss 0) ?_)
      fun _ => Memory.RWConfined.pure _)
  rw [hst 0]
  exact Memory.RWConfined.ite (fun _ => hwj _) fun _ =>
    Memory.RWConfined.bind_same (hss 1)
      ((hst 1).symm ▸ Memory.RWConfined.ite (fun _ => hwj _) fun _ => Memory.RWConfined.pure _)

/-- Exact width-oblivious Word-RAM realization of `pageMaybeStartJobProg`. -/
theorem realizesBounded_pageMaybeStartJob :
    RealizesBounded .exact pageMaybeStartJobProg
      (WordEncoding.encode (α := PageArenaLayout))
      (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_pageStartSide, realizesBounded_pageWriteScalarTriple]
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.dirBounds
    have := hfr.1
    have := hmem.frontier_fits
    have hst : ∀ sb, (Memory.spec 0).clientState s (pageStartSideProg (d, sb)) = s := fun _ =>
      (rwConfined_pageStartSideProg (hv.hwEq ▸ hv.hw_pos) Set.Subset.rfl).clientState_eq_of_empty
    simp only [Fits, hst] at *
    first | exact hv | exact hfr | omega

private theorem pageStartSideProg_framed {L : PageArenaLayout} {s : Memory.State}
    (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier) (side : Bool)
    (htc : (extractPagePair L s.mem).tailCount side < 4 * L.pgB)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hmp : (extractPagePair L s.mem).totalPages < L.maxPages) :
    Memory.FramedTriple L.w s (pageStartSideProg (L, if side then 1 else 0)) 5 ∅
      fun r t => r = encodePageJobWord ((extractPagePair L s.mem).startSideJob side) ∧
        t = s := by
  set st := extractPagePair L s.mem
  have hsum : st.totalPages = st.fullPages false + st.fullPages true := rfl
  have hq0 : st.fullPages false < L.maxPages := by omega
  have hq1 : st.fullPages true < L.maxPages := by omega
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  have hrp := pageReadScalarPairProg_framedTriple (w := L.w) (a₁ := L.hdrBase + 3)
    (a₂ := L.hdrBase + 4) (s := s) (by omega) (by omega)
  have hrpo := pageReadPageOfProg_framedTriple hvL hfr side (vp := st.fullPages side - 1)
  have hf0 : s.mem (L.hdrBase + 3) = st.fullPages false := rfl
  have hf1 : s.mem (L.hdrBase + 4) = st.fullPages true := rfl
  have hr_eq : s.mem (L.hdrBase + if (if side then 1 else 0) = 0 then 5 else 6) =
      st.tailCount side := by cases side <;> rfl
  have hqs_eq : (if (if side then 1 else 0) = 0 then st.fullPages false else st.fullPages true) =
      st.fullPages side := by cases side <;> rfl
  have hcond : st.fullPages false < L.maxPages ∧ st.fullPages true < L.maxPages ∧
      st.fullPages false + st.fullPages true ≤ L.maxPages ∧ st.tailCount side < 4 * L.pgB :=
    ⟨hq0, hq1, by omega, htc⟩
  have hread : L.hdrBase + (if (if side then 1 else 0) = 0 then 5 else 6) < s.frontier := by
    cases side <;> simp <;> omega
  unfold pageStartSideProg pageStartSideCheckProg pageStartDemoteCheckProg
    PagePairState.startSideJob
  framed_triple [hf0, hf1, hr_eq, hqs_eq, hcond, hps, and_self]
  all_goals exact ⟨by
    cases side <;>
      dsimp only [encodePageJobWord, encodePageJobKind, encodePageJobSide, encodePageJobCur] <;>
      simp [st, PagePairState.totalPages, *], rfl⟩

private theorem startSideJob_spec {L : PageArenaLayout} (hvL : L.Valid L.w)
    {st : PagePairState} {side : Bool} {j : PageJob}
    (hj : st.startSideJob side = some j) :
    encodePageJobKind j ≠ 0 ∧
    Fits L.w (encodePageJobKind j) ∧
    Fits L.w (encodePageJobSide j) ∧
    Fits L.w (encodePageJobCur j) := by
  have ⟨_, hpg_w, _, h32⟩ := hvL.tailBounds
  have h32_w : 32 < 2 ^ L.w := by omega
  unfold PagePairState.startSideJob at hj
  split_ifs at hj <;> cases hj <;> cases side <;>
    exact ⟨by decide, lt_trans (by decide) h32_w, lt_trans (by decide) h32_w, Nat.two_pow_pos _⟩

private theorem pageWriteJobProg_framed_of_startSide {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    {side : Bool} {j : PageJob}
    (hj : (extractPagePair L s.mem).startSideJob side = some j) {k : ℕ} (hk : 3 ≤ k)
    (elseBranch : Memory.Prog Unit) :
    let u := extractPageUnperm L s.mem
    let jw := encodePageJobWord (some j)
    Memory.FramedTriple L.w s
      (if jw.kind ≠ 0 then pageWriteJobProg L.hdrBase jw.kind jw.side jw.cur else elseBranch)
      k L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem =
          ⟨{ u.st with job := j }, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  obtain ⟨hne, hjk, hjs, hjc⟩ := startSideJob_spec hvL hj
  dsimp only [encodePageJobWord]
  rw [ite_eq_left hne]
  exact ((pageWriteJobProg_framedTriple hvL hfr hjk hjs hjc
    Set.Subset.rfl).wellFormed hwf).mono hk fun _ _ ⟨⟨hr, hft, hut⟩, hwft⟩ =>
      ⟨hr, hwft, hft, by
        rw [hut, decodePageJob_encodePageJob]
        rfl⟩

/-- Framed refinement of `PagePairState.maybeStartJob` (bounded by `≤ 14` memory operations).

The `hmp : totalPages < L.maxPages` hypothesis ensures both `fullPages false` and `fullPages true`
lie strictly below `L.maxPages`, matching the launcher's guard (`totalItems ≤ L.nCap` implies
`totalPages + 2 ≤ L.maxPages` by `totalPages_add_two_le`). -/
theorem pageMaybeStartJobProg_framedTriple {L : PageArenaLayout} {s : Memory.State}
    (hwf : Memory.WellFormed L.w s) (hvL : L.Valid L.w) (hfr : L.inFrontier s.frontier)
    (htc : ∀ side, (extractPagePair L s.mem).tailCount side < 4 * L.pgB)
    (hps : (extractPagePair L s.mem).pageSize = L.pgB)
    (hmp : (extractPagePair L s.mem).totalPages < L.maxPages) :
    let u := extractPageUnperm L s.mem
    Memory.FramedTriple L.w s (pageMaybeStartJobProg L) 14 L.hdrSet
      fun r t => r = () ∧ Memory.WellFormed L.w t ∧ t.frontier = s.frontier ∧
        extractPageUnperm L t.mem = ⟨u.st.maybeStartJob, u.cleanPhase, u.cleanVp, u.cleanOff⟩ := by
  dsimp only [extractPageUnperm]
  have hs0 := pageStartSideProg_framed hvL hfr false (htc false) hps hmp
  have hs1 := pageStartSideProg_framed hvL hfr true (htc true) hps hmp
  have hhdr : L.hdrBase + 14 ≤ s.frontier := hfr.1
  unfold pageMaybeStartJobProg
  refine (Memory.FramedTriple.read_bind (by omega)
    (?_ : Memory.FramedTriple L.w s _ 13 L.hdrSet _)).mono (by decide) fun _ _ h => h
  by_cases hidle : (extractPagePair L s.mem).job = .idle
  · rw [PagePairState.maybeStartJob_of_idle hidle,
      ite_eq_left ((decodePageJob_eq_idle_iff _ _ _).mp hidle)]
    refine (hs0.call_eq (Set.empty_subset _)
      (?_ : Memory.FramedTriple L.w s _ 8 L.hdrSet _)).mono (by decide) fun _ _ h => h
    cases hst0 : (extractPagePair L s.mem).startSideJob false with
    | some j =>
      exact pageWriteJobProg_framed_of_startSide hwf hvL hfr hst0 (k := 8) (by decide) _
    | none =>
      rw [show (if (encodePageJobWord none).kind ≠ 0 then _ else _) = _
          from ite_eq_right (by decide)]
      refine (hs1.call_eq (Set.empty_subset _)
        (?_ : Memory.FramedTriple L.w s _ 3 L.hdrSet _)).mono (by decide) fun _ _ h => h
      cases hst1 : (extractPagePair L s.mem).startSideJob true with
      | none =>
        rw [show (if (encodePageJobWord none).kind ≠ 0 then _ else _) = _
            from ite_eq_right (by decide)]
        exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩
      | some j =>
        exact pageWriteJobProg_framed_of_startSide hwf hvL hfr hst1 le_rfl _
  · rw [PagePairState.maybeStartJob_of_ne_idle hidle,
      ite_eq_right (fun h => hidle ((decodePageJob_eq_idle_iff _ _ _).mpr h))]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
