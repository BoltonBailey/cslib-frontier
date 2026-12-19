/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochLayout
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Result
import CslibFrontier.Computability.WordRAM.Realization.SubSatProg

/-!
# Large-Epoch Parameter Loaders, Hash Evaluators, and Metadata Accessors (`LargeEpochAccessProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) stacked atop
`LargeEpochLayout`: `O(1)` parameter loaders, guarded hash/Feistel evaluators
(`RealizesBounded .exact`, `¬ReadsWidth`, `S = ∅`), and scalar/lane/`BlockPool` accessors.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.bktHashLayout`:
  canonical `FeistelHashLayout` for the bucket hash seed at `fl.bktHashBase`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.loadBlockPoolSysCtxProg`,
  `loadHashStaticCtxProg`, `loadTrieRtProg`, `loadBTreeSliceRefProg`: `O(1)` parameter loaders.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastFeistelSplitProg`,
  `fastFeistelReconProg`, `fastRKeyProg`, `fastFpHashProg`: guarded hash/Feistel evaluators.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastReadMetaProg`,
  `fastWriteMetaProg`, `fastReadBktLaneProg`, `FastWriteBktLaneArgs`, `fastWriteBktLaneProg`,
  `fastBpReadAtProg`, `FastBpReadAtPre`: scalar, lane, and block-pool accessors.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochLayout.Valid.sys_inFrontier`
  : derives `fl.sysL.inFrontier fr` from `FastEpochLayout.Valid`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.meta_add_le_frontier`: derives
  `fl.metaBase + off ≤ s.frontier` and `Fits w (fl.metaBase + off)` for `off ≤ 36`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.loadHashStaticCtxProg_framedTriple`,
  `loadBlockPoolSysCtxProg_framedTriple`, `realizesBounded_loadBlockPoolSysCtx`,
  `realizesBounded_loadHashStaticCtx`, `loadTrieRtProg_framedTriple`, `realizesBounded_loadTrieRt`,
  `loadBTreeSliceRefProg_framedTriple`, `realizesBounded_loadBTreeSliceRef`,
  `fastFeistelSplitProg_framedTriple`, `realizesBounded_fastFeistelSplit`,
  `fastFeistelReconProg_framedTriple`, `realizesBounded_fastFeistelRecon`,
  `fastRKeyProg_framedTriple`, `realizesBounded_fastRKey`, `fastFpHashProg_framedTriple`,
  `realizesBounded_fastFpHash`: loader and evaluator correctness/realization specs.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastReadMetaProg_framedTriple`,
  `realizesBounded_fastReadMeta`, `fastWriteMetaProg_framedTriple`, `realizesBounded_fastWriteMeta`,
  `fastReadBktLaneProg_framedTriple`, `realizesBounded_fastReadBktLane`,
  `fastWriteBktLaneProg_framedTriple`, `realizesBounded_fastWriteBktLane`,
  `fastBpReadAtProg_framedTriple`, `realizesBounded_fastBpReadAt`: accessor specs.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.writeBktLane_preserves_bp`,
  `writeBktLane_preserves_io`, `writeBktLane_preserves_btree`, `writeBktLane_preserves_trie`:
  cross-structure preservation for per-bucket lane writes (`lane ∈ {5, 12..15}`).

## Implementation notes

Generic read-only loader bridge helpers `client_of_load_framedTriple` and `fast_load_call_ready`
are factored here for downstream `pBase`-addressed wrapper modules.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Layout Bridges and Read-Only `O(1)` Context Loaders -/

/-- Canonical `FeistelHashLayout` for the Feistel quotient bucket hash seed at `fl.bktHashBase`. -/
@[expose] def FastEpochLayout.bktHashLayout (fl : FastEpochLayout) : FeistelHashLayout :=
  { fl.fpHashLayout with hashBase := fl.bktHashBase, bBits := bWhp fl.N }

/-- Derives `fl.sysL.inFrontier fr` from `FastEpochLayout.Valid`. -/
theorem FastEpochLayout.Valid.sys_inFrontier {fl : FastEpochLayout} {w fr : ℕ}
    (hv : fl.Valid w fr) : fl.sysL.inFrontier fr := by
  have hK64 := hv.mp_valid.hK
  have hM := hv.mp_valid.hM
  dsimp only [FastEpochLayout.mp, epochBpMetaLayout] at hK64 hM
  have htr_le : 6 * numBucketsWhp fl.N * slabSize fl.N + 16 * numBucketsWhp fl.N ≤
      8 * numBucketsWhp fl.N * slabSize fl.N := by nlinarith [show 16 ≤ 2 * slabSize fl.N by omega]
  have htr := packedWords_mono (w := fl.w) htr_le (le_refl (globalPtrBits fl.N))
  have hto_le : 16 * numBucketsWhp fl.N * slabSize fl.N ≤ 16 * maxTailWhp fl.N := by
    rw [maxTailWhp, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 16 (Nat.le_add_right _ 4)
  have hto := packedWords_mono (w := fl.w) hto_le (le_refl (globalPtrBits fl.N))
  have hend := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le
  have hmf := hv.meta_frontier
  rw [← hend] at hmf
  refine ⟨fun a ha => ?_, hv.io_frontier⟩
  dsimp only [FastEpochLayout.sysL] at ha
  simp only [BlockPoolLayout.footprint, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
    BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
    BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
    BlockPoolLayout.tailRingCap, FastEpochLayout.mp, epochBpMetaLayout, Set.mem_union,
    Set.mem_Ico] at ha
  rcases ha with ((((h | h) | h) | h) | h) | h
  all_goals wram_omega

private theorem fastPre_param_le_frontier {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) : fl.pBase + 64 ≤ s.frontier :=
  hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)

private theorem param_mem_at {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (k : ℕ) (hk : k < 64 := by decide) :
    s.mem (fl.pBase + k) = fl.paramWord k := hr.2.1 k hk

private theorem param_eq {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (k v : ℕ) (hk : k < 64 := by decide)
    (hv : fl.paramWord k = v := by rfl) : s.mem (fl.pBase + k) = v :=
  (hr.2.1 k hk).trans hv

private theorem fastPre_param_lt {fl : FastEpochLayout} {w k : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hk : k < 64) : fl.pBase + k < s.frontier :=
  lt_of_lt_of_le (by omega) (fastPre_param_le_frontier hr)

/-- Extracts `(clientResult, clientState)` equalities from a read-only `Memory.FramedTriple`
whose postcondition pins the return value and leaves memory unchanged. -/
theorem client_of_load_framedTriple {β : Type} {w c₁ : ℕ} {s₀ : Memory.State}
    {load : Memory.Prog β} {v : β}
    (hl : Memory.FramedTriple w s₀ load c₁ ∅ fun x t => x = v ∧ t = s₀) :
    (Memory.spec 0).clientResult s₀ load = v ∧
    (Memory.spec 0).clientState s₀ load = s₀ := by
  obtain ⟨_, _, hr_eq, hs_eq, _, _, hl_res, hl_st⟩ := hl.exists_eq
  exact ⟨hr_eq.trans hl_res, hs_eq.trans hl_st⟩

/-- Chains a read-only loader `load : Memory.Prog β` into a continuation `k : β → Memory.Prog α`,
framing `FastLayoutReady w fl` across writes confined to `S ⊆ fl.OwnsFastAddr`. -/
theorem fast_load_call_ready {α β : Type} {w c₁ c₂ cOut : ℕ} {fl : FastEpochLayout}
    {S : Set ℕ} {s₀ : Memory.State} {load : Memory.Prog β} {v : β}
    (hr : FastLayoutReady w fl s₀)
    (hl : Memory.FramedTriple w s₀ load c₁ ∅ fun x t => x = v ∧ t = s₀)
    (k : β → Memory.Prog α) {Q : α → Memory.State → Prop}
    (hk : Memory.FramedTriple w s₀ (k v) c₂ S fun r t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ Q r t)
    (hS : ∀ a ∈ S, fl.OwnsFastAddr a) (hc : c₁ + c₂ ≤ cOut := by omega) :
    Memory.FramedTriple w s₀ (do
      let x ← load
      k x) cOut S fun r t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧ Q r t := by
  have hstep : Memory.FramedTriple w s₀ (do
      let x ← load
      k x) (c₁ + c₂) S fun r t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ Q r t := by
    refine Memory.FramedTriple.bind_same (c₂ := c₂)
      ((hl.frame_mono (Set.empty_subset S)).mono le_rfl fun _ _ ⟨hx, ht⟩ => ?_)
    rw [hx, ht]
    exact hk
  exact Memory.Triple.mono hstep hc fun _ t ⟨hm, hwt, ft, hq⟩ =>
    ⟨hm, hwt, ft, FastLayoutReady.of_modifies hr ft hS hm, hq⟩

private theorem fastPre_param_fits_addr {fl : FastEpochLayout} {w k : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s) (hk : k < 64) :
    Fits w (fl.pBase + k) :=
  hwf.fits_of_lt_frontier (fastPre_param_lt hr hk)

/-- Derive `fl.metaBase + off ≤ s.frontier` and `Fits w (fl.metaBase + off)` for `off ≤ 36`. -/
theorem meta_add_le_frontier {fl : FastEpochLayout} {w off : ℕ} {s : Memory.State}
    (hv : fl.Valid w s.frontier) (hoff : off ≤ 36) :
    fl.metaBase + off ≤ s.frontier ∧ Fits w (fl.metaBase + off) := by
  have hend := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le
  have hmf := hv.meta_frontier
  rw [← hend] at hmf
  have hle : fl.metaBase + off ≤ s.frontier := by wram_omega
  exact ⟨hle, hv.fits_frontier.of_le hle⟩

private def loadBpMetaProg : ℕ × ℕ → Memory.Prog BlockPoolLayout
  | (pBase, mb) => do
    let mCount ← Memory.read (pBase + 11)
    let kCap ← Memory.read (pBase + 12)
    let maxSl ← Memory.read (pBase + 13)
    let maxBl ← Memory.read (pBase + 14)
    let ptrB ← Memory.read (pBase + 10)
    let w ← Memory.read (pBase + 2)
    let obm ← Memory.read (pBase + 31)
    let osd ← Memory.read (pBase + 32)
    let otd ← Memory.read (pBase + 33)
    let oso ← Memory.read (pBase + 34)
    let oto ← Memory.read (pBase + 35)
    pure {
      M := mCount, K := kCap, maxSlabs := maxSl, maxBlks := maxBl, bktStride := 16, ptrBits := ptrB,
      w := w, hdrBase := mb + 10, bktMetaBase := mb + obm, slabOfBase := mb + osd,
      tailRingBase := mb + otd, blkBase := mb + oso, tailOwnerBase := mb + oto }

private theorem loadBpMetaProg_ft {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) :
    Memory.FramedTriple w s (loadBpMetaProg (fl.pBase, fl.metaBase)) 11 ∅ fun r t =>
      r = fl.mp ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have p (k : ℕ) (hk : k < 64 := by decide) := param_mem_at hr k hk
  unfold loadBpMetaProg
  framed_triple
  simp only [p 11, p 12, p 13, p 14, p 10, p 2, p 31, p 32, p 33, p 34, p 35,
    FastEpochLayout.paramWord, FastEpochLayout.mp, epochBpMetaLayout]
  exact ⟨trivial, trivial⟩

private theorem realizesBounded_loadBpMeta :
    RealizesBounded .exact loadBpMetaProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := BlockPoolLayout))
      (fun w (pBase, mb) s => ∃ fl : FastEpochLayout, fl.pBase = pBase ∧ fl.metaBase = mb ∧
        FastLayoutReady w fl s)
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨pBase, mb⟩
    obtain ⟨fl, rfl, rfl, hr⟩ := h
    obtain ⟨hreg1, hreg2, hreg3, hreg4, hreg5, hreg6⟩ := hr.1.mp_valid.hfitRegs
    obtain ⟨_, _, _, _, _, _, hbkt, _⟩ := hr.1.mp_valid.bounds_for_omega
    dsimp only [FastEpochLayout.mp, epochBpMetaLayout, BlockPoolLayout.endOf, Fits] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide)
    | exact hbkt
    | (try rw [param_eq hr 31 (offBktMeta fl.c fl.w fl.N)]
       try rw [param_eq hr 32 (offSlabDir fl.c fl.w fl.N)]
       try rw [param_eq hr 33 (offTailDir fl.c fl.w fl.N)]
       try rw [param_eq hr 34 (offSlabOwner fl.c fl.w fl.N)]
       try rw [param_eq hr 35 (offTailOwner fl.c fl.w fl.N)]
       omega)

private def loadSlotIoProg : ℕ → Memory.Prog SlotIoLayout
  | pBase => do
    let usePaged ← Memory.read (pBase + 48)
    let sideBit ← Memory.read (pBase + 49)
    let pgMeta ← Memory.read (pBase + 50)
    let offDir ← Memory.read (pBase + 51)
    let offTail ← Memory.read (pBase + 52)
    let ptrB ← Memory.read (pBase + 53)
    let w ← Memory.read (pBase + 54)
    let pgB ← Memory.read (pBase + 55)
    let maxPages ← Memory.read (pBase + 56)
    let itemBase ← Memory.read (pBase + 57)
    let qBits ← Memory.read (pBase + 58)
    let vBits ← Memory.read (pBase + 59)
    let nCap ← Memory.read (pBase + 60)
    let hdrBase ← Memory.read (pBase + 63)
    pure ({ usePaged := usePaged, sideBit := sideBit, pgL :=
      { w := w, qBits := qBits, vBits := vBits, ptrB := ptrB, pgB := pgB,
        maxPages := maxPages, nCap := nCap, metaBase := pgMeta,
        hdrBase := hdrBase, offDir := offDir, offTail := offTail, itemBase := itemBase } } :
      SlotIoLayout)

private theorem loadSlotIoProg_ft {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) :
    Memory.FramedTriple w s (loadSlotIoProg fl.pBase) 14 ∅ fun r t =>
      r = fl.io ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have p (k : ℕ) (hk : k < 64 := by decide) := param_mem_at hr k hk
  unfold loadSlotIoProg
  framed_triple
  simp only [p 48, p 49, p 50, p 51, p 52, p 53, p 54, p 55, p 56, p 57, p 58, p 59, p 60, p 63,
    FastEpochLayout.paramWord]
  exact ⟨trivial, trivial⟩

private theorem realizesBounded_loadSlotIo :
    RealizesBounded .exact loadSlotIoProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := SlotIoLayout))
      FastProgPre (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    exact fastPre_param_fits_addr hr hmem (by decide)

/-- Load `BlockPoolSysLayout` (`fl.sysL`) from `pBase` (`26` reads, `S = ∅`, `¬ReadsWidth`). -/
def loadBlockPoolSysCtxProg (pBase : ℕ) : Memory.Prog BlockPoolSysLayout := do
  let mb ← Memory.read (pBase + 1)
  let mp ← loadBpMetaProg (pBase, mb)
  let io ← loadSlotIoProg pBase
  pure ⟨mp, io⟩

/-- Read-only `Memory.FramedTriple` for `loadBlockPoolSysCtxProg` (`cost ≤ 26`, `S = ∅`). -/
theorem loadBlockPoolSysCtxProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) :
    Memory.FramedTriple w s (loadBlockPoolSysCtxProg fl.pBase) 26 ∅ fun r t =>
      r = fl.sysL ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have h1_eq : s.mem (fl.pBase + 1) = fl.metaBase := hr.2.1 1 (by decide)
  have hmp := loadBpMetaProg_ft hr
  have hio := loadSlotIoProg_ft hr
  unfold loadBlockPoolSysCtxProg FastEpochLayout.sysL
  framed_triple [h1_eq]

/-- Parameter-free `RealizesBounded .exact` certificate for `loadBlockPoolSysCtxProg`. -/
theorem realizesBounded_loadBlockPoolSysCtx :
    RealizesBounded .exact loadBlockPoolSysCtxProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := BlockPoolSysLayout))
      FastProgPre (fun _ _ => 0) := by
  have hm := realizesBounded_loadBpMeta
  have hi := realizesBounded_loadSlotIo
  realize
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    first
    | exact fastPre_param_fits_addr hr hmem (by decide : 1 < 64)
    | exact ⟨fl, rfl, (hr.2.1 1 (by decide)).symm, hr⟩
    | exact ⟨fl, rfl, hr⟩

/-- Load `FeistelHashLayout` (`fl.bktHashLayout` when `isFp = 0`, `fl.fpHashLayout` when `isFp ≠ 0`)
from `(pBase, isFp)` (`9` reads, `S = ∅`, `¬ReadsWidth`). -/
def loadHashStaticCtxProg : ℕ × ℕ → Memory.Prog FeistelHashLayout
  | (pBase, isFp) => do
    let kHb ← pure (if isFp = 0 then 61 else 62)
    let kOut ← pure (if isFp = 0 then 8 else 9)
    let hashBase ← Memory.read (pBase + kHb)
    let offBot ← Memory.read (pBase + 29)
    let w ← Memory.read (pBase + 2)
    let w₀ ← Memory.read (pBase + 3)
    let rBits ← Memory.read (pBase + 4)
    let cTab ← Memory.read (pBase + 5)
    let dTab ← Memory.read (pBase + 6)
    let bChar ← Memory.read (pBase + 7)
    let bBits ← Memory.read (pBase + kOut)
    pure { hashBase, offBot, w, w₀, rBits, cTab, dTab, bChar, bBits }

/-- Read-only `Memory.FramedTriple` for `loadHashStaticCtxProg` (`cost ≤ 9`, `S = ∅`). -/
theorem loadHashStaticCtxProg_framedTriple {fl : FastEpochLayout} {w isFp : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) :
    Memory.FramedTriple w s (loadHashStaticCtxProg (fl.pBase, isFp)) 9 ∅ fun r t =>
      r = (if isFp = 0 then fl.bktHashLayout else fl.fpHashLayout) ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have p (k : ℕ) (hk : k < 64 := by decide) := param_mem_at hr k hk
  unfold loadHashStaticCtxProg
  by_cases h0 : isFp = 0
  · subst h0
    simp only [↓reduceIte]
    framed_triple
    simp only [p 61, p 29, p 2, p 3, p 4, p 5, p 6, p 7, p 8, FastEpochLayout.paramWord,
      FastEpochLayout.bktHashLayout, FastEpochLayout.fpHashLayout]
    exact ⟨trivial, trivial⟩
  · simp only [h0, ↓reduceIte]
    framed_triple
    simp only [p 62, p 29, p 2, p 3, p 4, p 5, p 6, p 7, p 9, FastEpochLayout.paramWord,
      FastEpochLayout.fpHashLayout]
    exact ⟨trivial, trivial⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `loadHashStaticCtxProg`. -/
theorem realizesBounded_loadHashStaticCtx :
    RealizesBounded .exact loadHashStaticCtxProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := FeistelHashLayout))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨pBase, isFp⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have h2048 := hr.1.two_pow_ge_2048
    dsimp only [Fits] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide)
    | omega
    | (split_ifs
       all_goals exact fastPre_param_fits_addr hr hmem (by decide))

/-- Load `SuccinctWhp.BufRt` (`fl.trieL.toBufRt role`) from `(pBase, role)` (`10` reads, `S = ∅`,
`¬ReadsWidth`). -/
def loadTrieRtProg : ℕ × ℕ → Memory.Prog BufRt
  | (pBase, role) => do
    let rBit ← pure (if role = 0 then 0 else 1)
    let kOc ← pure (if role = 0 then 39 else 40)
    let kOn ← pure (if role = 0 then 41 else 42)
    let kOi ← pure (if role = 0 then 43 else 44)
    let base ← Memory.read (pBase + 1)
    let w ← Memory.read (pBase + 2)
    let gBits ← Memory.read (pBase + 10)
    let bChar ← Memory.read (pBase + 7)
    let cTab ← Memory.read (pBase + 5)
    let qEp ← Memory.read (pBase + 23)
    let maxNodes ← Memory.read (pBase + 22)
    let offChild ← Memory.read (pBase + kOc)
    let offMeta ← Memory.read (pBase + kOn)
    let offItems ← Memory.read (pBase + kOi)
    let powBChar ← pure (1 <<< bChar)
    let maskBChar ← pure (powBChar - 1)
    let hdrNA ← pure (32 + 2 * rBit)
    let hdrIA ← pure (33 + 2 * rBit)
    pure (⟨base, w, gBits, bChar, powBChar, maskBChar, cTab, qEp, maxNodes, offChild, offMeta,
      offItems, hdrNA, hdrIA⟩ : BufRt)

/-- Read-only `Memory.FramedTriple` for `loadTrieRtProg` (`cost ≤ 10`, `S = ∅`). -/
theorem loadTrieRtProg_framedTriple {fl : FastEpochLayout} {w role : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) :
    Memory.FramedTriple w s (loadTrieRtProg (fl.pBase, role)) 10 ∅ fun r t =>
      r = fl.trieL.toBufRt role ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have p (k : ℕ) (hk : k < 64 := by decide) := param_mem_at hr k hk
  unfold loadTrieRtProg
  by_cases h0 : role = 0
  · subst h0
    simp only [↓reduceIte]
    framed_triple
    simp only [p 1, p 2, p 10, p 7, p 5, p 23, p 22, p 39, p 41, p 43, FastEpochLayout.paramWord,
      EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout, Nat.shiftLeft_eq,
      one_mul, mul_zero, add_zero, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  · simp only [h0, ↓reduceIte]
    framed_triple
    simp only [p 1, p 2, p 10, p 7, p 5, p 23, p 22, p 40, p 42, p 44, FastEpochLayout.paramWord,
      EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout, h0, Nat.shiftLeft_eq,
      one_mul, mul_one, ↓reduceIte]
    exact ⟨trivial, trivial⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `loadTrieRtProg`. -/
theorem realizesBounded_loadTrieRt :
    RealizesBounded .exact loadTrieRtProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := BufRt))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨pBase, role⟩
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨_, _, hbc_w, _⟩ := hr.1.hash_bounds
    have hpow_bc : 2 ^ bCharWhp fl.N < 2 ^ w := Nat.pow_lt_pow_right (by decide) hbc_w
    have h1_bc : 1 ≤ 2 ^ bCharWhp fl.N := Nat.one_le_two_pow
    have h2048 := hr.1.two_pow_ge_2048
    dsimp only [Fits] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide)
    | exact Nat.one_lt_two_pow hr.1.io_valid.hw.ne'
    | (try rw [param_eq hr 7 (bCharWhp fl.N)]
       try simp only [Nat.shiftLeft_eq, one_mul]
       try split_ifs
       all_goals
         first
         | exact fastPre_param_fits_addr hr hmem (by decide)
         | exact hpow_bc
         | omega)

/-- Guarded loader for `SuccinctWhp.BTreeSliceRef` (`fl.btL.toSliceRef b role` when
`b < numBucketsWhp N ∧ role < 3`) from `(pBase, (b, role))` (`≤ 15` reads, `S = ∅`,
`¬ReadsWidth`). -/
def loadBTreeSliceRefProg : ℕ × (ℕ × ℕ) → Memory.Prog BTreeSliceRef
  | (pBase, (b, role)) => do
    let mCount ← Memory.read (pBase + 11)
    if b < mCount ∧ role < 3 then do
      let base ← Memory.read (pBase + 1)
      let offHdr ← Memory.read (pBase + 31)
      let offMeta ← Memory.read (pBase + 36)
      let offKeys ← Memory.read (pBase + 37)
      let offVals ← Memory.read (pBase + 38)
      let hdrBits ← Memory.read (pBase + 10)
      let w ← Memory.read (pBase + 2)
      let wMeta ← Memory.read (pBase + 16)
      let wKeys ← Memory.read (pBase + 17)
      let wVals ← Memory.read (pBase + 18)
      let fpBits ← Memory.read (pBase + 9)
      let wValLane ← Memory.read (pBase + 19)
      let tMin ← Memory.read (pBase + 20)
      let nSlice ← Memory.read (pBase + 21)
      let hdrIdx ← pure (16 * b + 6 + 2 * role)
      let nodeBase ← pure ((3 * b + role) * nSlice)
      pure (⟨⟨base, offHdr, offMeta, offKeys, offVals⟩,
        ⟨hdrBits, w, wMeta, wKeys, wVals⟩,
        ⟨fpBits, wValLane, tMin, hdrIdx, nodeBase⟩⟩ : BTreeSliceRef)
    else
      pure (⟨⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩ : BTreeSliceRef)

/-- Read-only `Memory.FramedTriple` for `loadBTreeSliceRefProg` (`cost ≤ 15`, `S = ∅`). -/
theorem loadBTreeSliceRefProg_framedTriple {fl : FastEpochLayout} {w b role : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N)
    (hrole : role < 3) :
    Memory.FramedTriple w s (loadBTreeSliceRefProg (fl.pBase, (b, role))) 15 ∅ fun r t =>
      r = fl.btL.toSliceRef b role ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have p (k : ℕ) (hk : k < 64 := by decide) := param_mem_at hr k hk
  have h11_eq : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := p 11
  unfold loadBTreeSliceRefProg
  framed_triple [h11_eq, eq_true (⟨hb, hrole⟩ : b < numBucketsWhp fl.N ∧ role < 3)]
  simp only [p 1, p 31, p 36, p 37, p 38, p 10, p 2, p 16, p 17, p 18, p 9, p 19, p 20, p 21,
    FastEpochLayout.paramWord, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL, epochBTreeLayout]
  exact ⟨trivial, trivial⟩

private theorem btree_slice_idx_fits {fl : FastEpochLayout} {w b role : ℕ} {fr : ℕ}
    (hv : fl.Valid w fr) (hb : b < numBucketsWhp fl.N) (hrole : role < 3) :
    Fits w (16 * b + 6 + 2 * role) ∧
    Fits w ((3 * b + role) * nSliceWhp fl.N) ∧
    Fits w (3 * b + role) := by
  have hbt := hv.w_eq ▸ hv.bt_valid
  have h16M := hbt.hfitHdrCap
  have htot := hbt.hfitTot
  dsimp only [FastEpochLayout.btL, epochBTreeLayout, BTreeEpochLayout.totalNodes] at h16M htot
  have h1 : 16 * b + 6 + 2 * role < 16 * numBucketsWhp fl.N := by omega
  have h3b : 3 * b + role ≤ 3 * numBucketsWhp fl.N := by omega
  have hns : 1 ≤ nSliceWhp fl.N := by
    unfold nSliceWhp
    exact (by decide : 1 ≤ 64).trans (Nat.le_add_left 64 _)
  have hmul : (3 * b + role) * nSliceWhp fl.N ≤ 3 * numBucketsWhp fl.N * nSliceWhp fl.N :=
    Nat.mul_le_mul_right _ h3b
  have h3b_lt : (3 * b + role) * nSliceWhp fl.N < 2 ^ w := hmul.trans_lt htot
  exact ⟨h1.trans h16M, h3b_lt, (Nat.le_mul_of_pos_right _ hns).trans_lt h3b_lt⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `loadBTreeSliceRefProg`. -/
theorem realizesBounded_loadBTreeSliceRef :
    RealizesBounded .exact loadBTreeSliceRefProg
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) (WordEncoding.encode (α := BTreeSliceRef))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨pBase, b, role⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have hv := hr.1
    have h2048 := hv.two_pow_ge_2048
    dsimp only [Fits] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide)
    | omega
    | (rw [param_mem_at hr 11] at *
       try rw [param_mem_at hr 21] at *
       simp only [FastEpochLayout.paramWord] at *
       have hb_lt : b < numBucketsWhp fl.N := by assumption
       have hrole_lt : role < 3 := by assumption
       have ⟨h16, hmul, h3b⟩ := btree_slice_idx_fits (b := b) (role := role) hv hb_lt hrole_lt
       dsimp only [Fits] at h16 hmul h3b ⊢
       omega)

/-! ## Section 2: Guarded Hash and Feistel Evaluators -/

private theorem u_lt_two_pow_w0 {fl : FastEpochLayout} {w fr u_val : ℕ}
    (hv : fl.Valid w fr) (hle : u_val ≤ fl.U - 1) :
    u_val < fl.U ∧ u_val < 2 ^ w0Whp fl.U := by
  have hU_pos : 0 < fl.U := lt_of_lt_of_le (whpThreshold_pos fl.c) (hv.thresh_le.trans hv.N_le_U)
  have hu_lt : u_val < fl.U := by omega
  exact ⟨hu_lt, hu_lt.trans_le (le_two_pow_w0Whp fl.U)⟩

private theorem evalSalted_ready_pre {fl : FastEpochLayout} {w sVal uVal : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hs : sVal < 2 ^ bCharWhp fl.N)
    (hu : uVal < 2 ^ w0Whp fl.U) (isFp : ℕ) :
    EvalSaltedBoundedPre w
      ((if isFp = 0 then fl.bktHashLayout else fl.fpHashLayout), (sVal, uVal)) s := by
  obtain ⟨hv, _, hbkt, hfp⟩ := hr
  obtain ⟨hw0, hw0_le, hbc_w, hbw_w, hfp_w, _, hc1_lt, htop_lt, _, hfr_bkt, hfr_fp⟩ :=
    hv.hash_bounds
  by_cases h0 : isFp = 0
  · subst h0
    exact ⟨hv.w_eq, hw0, hw0_le, hbc_w, hbw_w.le, rfl, hbkt, hs, hu, hc1_lt, htop_lt,
      hv.fits_frontier.of_le hfr_bkt⟩
  · simp only [h0, ↓reduceIte]
    exact ⟨hv.w_eq, hw0, hw0_le, hbc_w, hfp_w.le, rfl, hfp, hs, hu, hc1_lt, htop_lt,
      hv.fits_frontier.of_le hfr_fp⟩

/-- Guarded Feistel split `(bkt, q)` from `(pBase, u_val)` (`cost ≤ 11 + 2 * dTab * (cTab + 2)`,
`S = ∅`, `¬ReadsWidth`). -/
def fastFeistelSplitProg : ℕ × ℕ → Memory.Prog (ℕ × ℕ)
  | (pBase, u_val) => do
    let uMax ← Memory.read (pBase + 46)
    if u_val ≤ uMax then do
      let fctx ← loadHashStaticCtxProg (pBase, 0)
      feistelSplitBoundedProg (fctx, u_val)
    else
      pure (0, 0)

/-- Read-only `Memory.FramedTriple` for `fastFeistelSplitProg` (`cost ≤ 11 + 2 * dTab * (cTab + 2)`,
`S = ∅`). -/
theorem fastFeistelSplitProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrep : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s.mem)
    (u : Fin fl.U) :
    Memory.FramedTriple w s (fastFeistelSplitProg (fl.pBase, u.val))
      (11 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun r t =>
        r = (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val,
          keyQuotient (bWhp fl.N) u.val) ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have h46_eq : s.mem (fl.pBase + 46) = fl.U - 1 := hr.2.1 46 (by decide)
  have hl := loadHashStaticCtxProg_framedTriple (isFp := 0) hr
  obtain ⟨hw0, _, _, _, _, _, _, _, _, hfr_bkt, _⟩ := hr.1.hash_bounds
  have hw_fl : 0 < fl.w := hr.1.w_eq ▸ hr.1.io_valid.hw
  have hev : Memory.FramedTriple w s
      (feistelSplitBoundedProg (fl.bktHashLayout, u.val))
      (1 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun r t =>
        r = (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val,
          keyQuotient (bWhp fl.N) u.val) ∧ t = s := by
    rw [hr.1.w_eq]
    exact feistelSplitBoundedProg_framedTriple (L := fl.bktHashLayout)
      hw_fl hw0 rfl hrep hfr_bkt u
  unfold fastFeistelSplitProg
  dsimp only [FastEpochLayout.bktHashLayout, FastEpochLayout.fpHashLayout] at hev ⊢
  framed_triple [h46_eq, eq_true (Nat.le_sub_one_of_lt u.isLt : u.val ≤ fl.U - 1)]

/-- Parameter-free `RealizesBounded .exact` certificate for `fastFeistelSplitProg`. -/
theorem realizesBounded_fastFeistelSplit :
    RealizesBounded .exact fastFeistelSplitProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  have hl := realizesBounded_loadHashStaticCtx
  have hfs := realizesBounded_feistelSplit
  realize
  all_goals
    rcases d with ⟨pBase, u_val⟩
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨_, _, _, hl_res, hl_st⟩ :=
      framedTriple_iff_realization.mp (loadHashStaticCtxProg_framedTriple (isFp := 0) hr)
    dsimp only at *
    try rw [param_eq hr 46 (fl.U - 1)] at *
    simp only [hl_st, ↓reduceIte] at *
    simp only [StateTransitionSpec.clientResult, hl_res] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide : 46 < 64)
    | exact ⟨fl, rfl, hr⟩
    | (have hu := u_lt_two_pow_w0 hr.1 (by omega : u_val ≤ fl.U - 1)
       have hpre := evalSalted_ready_pre hr (Nat.two_pow_pos _)
         ((Nat.shiftRight_le u_val (bWhp fl.N)).trans_lt hu.2) 0
       simp only [↓reduceIte] at hpre
       exact ⟨hr.1.hash_bounds.2.2.2.1, hpre⟩)

/-- Guarded Feistel key reconstruction from `(pBase, (bkt, q_val))`
(`cost ≤ 10 + 2 * dTab * (cTab + 2)`, `S = ∅`, `¬ReadsWidth`). -/
def fastFeistelReconProg : ℕ × (ℕ × ℕ) → Memory.Prog ℕ
  | (pBase, (bkt, q_val)) => do
    let fctx ← loadHashStaticCtxProg (pBase, 0)
    if fctx.bBits ≤ fctx.w₀ then do
      let qLim ← pure (fctx.w₀ - fctx.bBits)
      if qLim < fctx.w then
        if q_val < (1 <<< qLim) then
          feistelReconBoundedProg (fctx, (bkt, q_val))
        else
          pure 0
      else
        pure 0
    else
      pure 0

private theorem recon_qLim_facts {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    bWhp fl.N ≤ w0Whp fl.U ∧ w0Whp fl.U - bWhp fl.N = quotBitsWhp fl.U fl.N ∧
    w0Whp fl.U - bWhp fl.N < fl.w ∧ 2 ^ quotBitsWhp fl.U fl.N < fl.U := by
  have hbw_w0 : bWhp fl.N ≤ w0Whp fl.U := (bWhp_le_keyBits hv.N_le_U).trans (le_max_right 1 _)
  have hk_pos : 1 ≤ keyBits fl.U :=
    (by decide : 1 ≤ Nat.clog 2 4).trans (Nat.clog_mono_right 2 (by
      have := (four_le_of_whpThreshold_le hv.thresh_le).trans hv.N_le_U
      omega))
  have hw0_eq : w0Whp fl.U = keyBits fl.U := max_eq_right hk_pos
  have hq_add : quotBitsWhp fl.U fl.N + bWhp fl.N = keyBits fl.U := quotBitsWhp_add_bWhp hv.N_le_U
  have hk_le : keyBits fl.U ≤ fl.w := hv.w_eq ▸ Nat.clog_le_of_le_pow hv.fits_U.le
  have h1 : 1 ≤ bWhp fl.N := bWhp_pos_of_whpThreshold hv.thresh_le
  have hq_pow : 2 ^ quotBitsWhp fl.U fl.N < fl.U := by
    by_contra hle
    have hcl : keyBits fl.U ≤ quotBitsWhp fl.U fl.N := Nat.clog_le_of_le_pow (not_lt.mp hle)
    omega
  refine ⟨hbw_w0, hw0_eq ▸ rfl, by omega, hq_pow⟩

/-- Read-only `Memory.FramedTriple` for `fastFeistelReconProg` (`cost ≤ 10 + 2 * dTab * (cTab + 2)`,
`S = ∅`). -/
theorem fastFeistelReconProg_framedTriple {fl : FastEpochLayout} {w bkt q_val : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hq_lt : q_val < 2 ^ quotBitsWhp fl.U fl.N)
    (hrep : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s.mem) :
    Memory.FramedTriple w s (fastFeistelReconProg (fl.pBase, (bkt, q_val)))
      (10 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun r t =>
        r = feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) bkt q_val ∧ t = s := by
  have hl := loadHashStaticCtxProg_framedTriple (isFp := 0) hr
  simp only [↓reduceIte] at hl
  obtain ⟨hbw_w0, hqLim_eq, hqLim_lt, hq_pow⟩ := recon_qLim_facts hr.1
  obtain ⟨hw0, _, _, _, _, _, _, _, _, hfr_bkt, _⟩ := hr.1.hash_bounds
  have hw_fl : 0 < fl.w := hr.1.w_eq ▸ hr.1.io_valid.hw
  have hrec : Memory.FramedTriple w s
      (feistelReconBoundedProg (fl.bktHashLayout, (bkt, q_val)))
      (1 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun r t =>
        r = feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) bkt q_val ∧
          t = s := by
    rw [hr.1.w_eq]
    exact feistelReconBoundedProg_framedTriple (L := fl.bktHashLayout)
      hw_fl hw0 (hq_lt.trans hq_pow) rfl hrep hfr_bkt (bkt := bkt)
  have hsh : q_val < 1 <<< (w0Whp fl.U - bWhp fl.N) := by
    rw [hqLim_eq, Nat.shiftLeft_eq, one_mul]
    exact hq_lt
  unfold fastFeistelReconProg
  dsimp only [FastEpochLayout.bktHashLayout, FastEpochLayout.fpHashLayout] at hl hrec ⊢
  framed_triple [eq_true hbw_w0, eq_true hqLim_lt, eq_true hsh]

/-- Parameter-free `RealizesBounded .exact` certificate for `fastFeistelReconProg`. -/
theorem realizesBounded_fastFeistelRecon :
    RealizesBounded .exact fastFeistelReconProg
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  have hl := realizesBounded_loadHashStaticCtx
  have hrec := realizesBounded_feistelRecon
  realize
  all_goals
    rcases d with ⟨pBase, bkt, q_val⟩
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨_, _, _, hl_res, hl_st⟩ :=
      framedTriple_iff_realization.mp (loadHashStaticCtxProg_framedTriple (isFp := 0) hr)
    simp only [hl_st] at *
    simp only [StateTransitionSpec.clientResult, hl_res, ↓reduceIte,
      FastEpochLayout.bktHashLayout, FastEpochLayout.fpHashLayout] at *
    have hw_eq := hr.1.w_eq
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    first
    | exact ⟨fl, rfl, hr⟩
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.pow_lt_pow_right (by decide) (by omega))
    | omega
    | (have ⟨hbw_w0, hqLim_eq, hqLim_lt, _⟩ := recon_qLim_facts hr.1
       have hq_sh : q_val < 1 <<< (w0Whp fl.U - bWhp fl.N) := by assumption
       rw [Nat.shiftLeft_eq, one_mul, hqLim_eq] at hq_sh
       obtain ⟨_, hw0_le, _, hbw_w, _⟩ := hr.1.hash_bounds
       have hpre := evalSalted_ready_pre hr (Nat.two_pow_pos _)
         (hq_sh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) 0
       simp only [↓reduceIte] at hpre
       refine ⟨hbw_w, hq_sh.trans_le (Nat.pow_le_pow_right (by decide) (by
         dsimp only
         omega)), hpre⟩)

private def mkStage1RecProg : ℕ × ℕ → Memory.Prog BitPackedDoubleTabulation.HashParamsRec
  | (w₀, rBits) => do
    let shiftR ← subSatProg (w₀, rBits)
    let m := w₀ - 1
    let halfM := m >>> 1
    pure {
      w := 0, shiftR, halfM, twoHalfM := halfM + halfM, maskM := (1 <<< m) - 1,
      maskHalf := (1 <<< halfM) - 1, maskRem := (1 <<< (m - halfM)) - 1,
      maskTop := (1 <<< (m - (halfM + halfM))) - 1,
      bChar := 0, maskB := 0, powB := 1, mOut := 0,
      offBot := BitPackedDoubleTabulation.offBot 0 0 0 0, cPlusOne := 1, cTab := 0, dTab := 0 }

private def mkStage1ParamsProg : ℕ × ℕ → Memory.Prog BitPackedDoubleTabulation.HashParams
  | p => do
    let r ← mkStage1RecProg p
    pure (BitPackedDoubleTabulation.encHashParamsRec r)

private theorem mkStage1ParamsProg_ft {w w₀ rBits : ℕ} {s : Memory.State} :
    Memory.FramedTriple w s (mkStage1ParamsProg (w₀, rBits)) 0 ∅ fun r t =>
      r = BitPackedDoubleTabulation.mkHashParams 0 w₀ rBits 0 0 0 0 ∧ t = s := by
  have hss : Memory.FramedTriple w s (subSatProg (w₀, rBits)) 0 ∅ fun r t =>
      r = w₀ - rBits ∧ t = s :=
    Memory.FramedTriple.of_readOnly (validHistory_subSatProg _ _) (clientState_subSatProg _ _)
      (clientResult_subSatProg w₀ rBits s) (memoryCost_subSatProg _ _).le
  unfold mkStage1ParamsProg mkStage1RecProg
  simp only [pure_bind, bind_assoc]
  framed_triple
  simp only [BitPackedDoubleTabulation.mkHashParams, Nat.shiftLeft_eq, one_mul, two_mul,
    Nat.shiftRight_eq_div_pow, pow_one, pow_zero, Nat.sub_self, Nat.zero_add]
  exact ⟨rfl, trivial⟩

private theorem realizesBounded_mkStage1Rec :
    RealizesBounded .exact mkStage1RecProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := BitPackedDoubleTabulation.HashParamsRec))
      (fun w (w₀, _) _ => 2 ≤ w₀ ∧ w₀ ≤ w) (fun _ _ => 0) := by
  have hss := realizesBounded_subSat
  realize
  all_goals
    rcases d with ⟨w₀, rBits⟩
    obtain ⟨hw₀, hw₀_le⟩ := h
    have hw : 2 ≤ w := hw₀.trans hw₀_le
    have hob : BitPackedDoubleTabulation.offBot 0 0 0 0 = 3 := by decide
    dsimp only [Fits] at *
    try simp only [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow, pow_one] at *
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    have hmul2 : 2 * ((w₀ - 1) / 2) ≤ w₀ - 1 := Nat.mul_div_le _ 2
    have h4w : 4 ≤ 2 ^ w := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) hw
    first
    | exact Nat.one_lt_two_pow (by omega)
    | exact Nat.two_pow_pos _
    | exact Nat.pow_lt_pow_right (by decide) (by omega)
    | omega

private theorem realizesBounded_mkStage1Params :
    RealizesBounded .exact mkStage1ParamsProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := BitPackedDoubleTabulation.HashParams))
      (fun w (w₀, _) _ => 2 ≤ w₀ ∧ w₀ ≤ w) (fun _ _ => 0) :=
  realizesBounded_mkStage1Rec.result (fun _ => BitPackedDoubleTabulation.encHashParamsRec)
    fun _ _ => rfl

private theorem stage1RedGenProg_ft {U w w₀ R : ℕ} {α : Fin (2 ^ (w₀ - 1))}
    {base : ℕ} {s : Memory.State} (hw₀ : 0 < w₀) (hα : s.mem base = α.val)
    (hb : base < s.frontier) (u : Fin U) :
    Memory.FramedTriple w s
      (BitPackedDoubleTabulation.stage1RedGenProg
        (BitPackedDoubleTabulation.mkHashParams 0 w₀ R 0 0 0 0, (base, u.val))) 1 ∅
      fun r t => r = (Cslib.Probability.multiplyShiftReduced U w₀ R α u).val ∧ t = s := by
  unfold BitPackedDoubleTabulation.stage1RedGenProg
  exact Memory.FramedTriple.read_bind hb
    (Memory.FramedTriple.pure (c := 0)
      ⟨BitPackedDoubleTabulation.clientResult_stage1RedGenProg hw₀ hα u, rfl⟩)

/-- Guarded Stage-1 reduced key `fpReducedKey c U N θ_fp u` from `(pBase, u_val)` (`cost ≤ 5`,
`S = ∅`, `¬ReadsWidth`). -/
def fastRKeyProg : ℕ × ℕ → Memory.Prog ℕ
  | (pBase, u_val) => do
    let uMax ← Memory.read (pBase + 46)
    if u_val ≤ uMax then do
      let hbFp ← Memory.read (pBase + 62)
      let w₀ ← Memory.read (pBase + 3)
      let rBits ← Memory.read (pBase + 4)
      let hp ← mkStage1ParamsProg (w₀, rBits)
      BitPackedDoubleTabulation.stage1RedGenProg (hp, (hbFp, u_val))
    else
      pure 0

/-- Read-only `Memory.FramedTriple` for `fastRKeyProg` (`cost ≤ 5`, `S = ∅`). -/
theorem fastRKeyProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrep : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s.mem)
    (u : Fin fl.U) :
    Memory.FramedTriple w s (fastRKeyProg (fl.pBase, u.val)) 5 ∅ fun r t =>
      r = fpReducedKey fl.c fl.U fl.N θ_fp u ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have p (k : ℕ) (hk : k < 64 := by decide) := param_mem_at hr k hk
  have h46_eq : s.mem (fl.pBase + 46) = fl.U - 1 := p 46
  have h62_eq : s.mem (fl.pBase + 62) = fl.fpHashBase := p 62
  have h3_eq : s.mem (fl.pBase + 3) = w0Whp fl.U := p 3
  have h4_eq : s.mem (fl.pBase + 4) = rRedWhp fl.c fl.N := p 4
  have hmk := mkStage1ParamsProg_ft (w := w) (w₀ := w0Whp fl.U) (rBits := rRedWhp fl.c fl.N)
    (s := s)
  obtain ⟨hw0, _, _, _, _, _, _, _, _, _, hfr_fp⟩ := hr.1.hash_bounds
  have hsp := BitPackedDoubleTabulation.space_pos fl.w (cTabWhp fl.c) (dTabWhp fl.c)
    (bCharWhp fl.N) (fpBitsWhp fl.N)
  have hs1 := stage1RedGenProg_ft (w := w) (R := rRedWhp fl.c fl.N) hw0 hrep.1
    (lt_of_lt_of_le (Nat.lt_add_of_pos_right hsp) hfr_fp) u
  unfold fastRKeyProg
  framed_triple [h46_eq, eq_true (Nat.le_sub_one_of_lt u.isLt : u.val ≤ fl.U - 1),
    h62_eq, h3_eq, h4_eq]

/-- Parameter-free `RealizesBounded .exact` certificate for `fastRKeyProg`. -/
theorem realizesBounded_fastRKey :
    RealizesBounded .exact fastRKeyProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  have hmk := realizesBounded_mkStage1Params
  realize
  all_goals
    rcases d with ⟨pBase, u_val⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have h2048 := hr.1.two_pow_ge_2048
    obtain ⟨hw0, hw0_le, _⟩ := hr.1.hash_bounds
    have h2_w0 : 2 ≤ w0Whp fl.U :=
      (by decide : 2 ≤ Nat.clog 2 4).trans
        ((Nat.clog_mono_right 2 (four_le_of_whpThreshold_le hr.1.thresh_le)).trans
          (le_trans (Nat.clog_mono_right 2 hr.1.N_le_U) (le_max_right 1 _)))
    obtain ⟨_, _, _, hmk_res, hmk_st⟩ :=
      framedTriple_iff_realization.mp (mkStage1ParamsProg_ft (w := w) (w₀ := w0Whp fl.U)
        (rBits := rRedWhp fl.c fl.N) (s := s))
    dsimp only [Fits] at *
    try rw [param_eq hr 46 (fl.U - 1)] at *
    try rw [param_eq hr 62 fl.fpHashBase] at *
    try rw [param_eq hr 3 (w0Whp fl.U)] at *
    try rw [param_eq hr 4 (rRedWhp fl.c fl.N)] at *
    simp only [hmk_st] at *
    simp only [StateTransitionSpec.clientResult, hmk_res] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide)
    | omega
    | (have hu := u_lt_two_pow_w0 hr.1 (by omega : u_val ≤ fl.U - 1)
       have ⟨_, _, _, hfp_α⟩ := hr
       simp only [BitPackedDoubleTabulation.hpMaskM_mk, BitPackedDoubleTabulation.hpMaskHalf_mk,
         BitPackedDoubleTabulation.hpHalfM_mk, BitPackedDoubleTabulation.hpMaskRem_mk,
         BitPackedDoubleTabulation.hpMaskTop_mk, BitPackedDoubleTabulation.hpTwoHalfM_mk]
       have hpow : 2 ^ w0Whp fl.U ≤ 2 ^ w := Nat.pow_le_pow_right Nat.zero_lt_two hw0_le
       obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10, h11, _, h13⟩ :=
         Cslib.Probability.oddMulModWord_parts_lt hw0 hfp_α hu.2
       first
       | exact h1.trans_le hpow | exact h2.trans_le hpow | exact h3.trans_le hpow
       | exact h4.trans_le hpow | exact h5.trans_le hpow | exact h7.trans_le hpow
       | exact h8.trans_le hpow | exact h9.trans_le hpow | exact h10.trans_le hpow
       | exact h11.trans_le hpow | exact h13.trans_le hpow)

/-- Guarded Stage-2 salted fingerprint `(fpHash c U N θ_fp salt u).val` from
`(pBase, (salt, u_val))` (`cost ≤ 12 + 2 * dTab * (cTab + 2)`, `S = ∅`, `¬ReadsWidth`). -/
def fastFpHashProg : ℕ × (ℕ × ℕ) → Memory.Prog ℕ
  | (pBase, (salt, u_val)) => do
    let uMax ← Memory.read (pBase + 46)
    let sMax ← Memory.read (pBase + 24)
    if u_val ≤ uMax then
      if salt < sMax then do
        let hctx ← loadHashStaticCtxProg (pBase, 1)
        evalSaltedBoundedProg (hctx, (salt, u_val))
      else
        pure 0
    else
      pure 0

/-- Read-only `Memory.FramedTriple` for `fastFpHashProg` (`cost ≤ 12 + 2 * dTab * (cTab + 2)`,
`S = ∅`). -/
theorem fastFpHashProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrep : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s.mem)
    (salt : Fin (sMaxWhp fl.c fl.N)) (u : Fin fl.U) :
    Memory.FramedTriple w s (fastFpHashProg (fl.pBase, (salt.val, u.val)))
      (12 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun r t =>
        r = fpHash fl.c fl.U fl.N θ_fp salt u ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have hpt := hr.2.1
  have h46_eq : s.mem (fl.pBase + 46) = fl.U - 1 := hpt 46 (by decide)
  have h24_eq : s.mem (fl.pBase + 24) = sMaxWhp fl.c fl.N := hpt 24 (by decide)
  have hl := loadHashStaticCtxProg_framedTriple (isFp := 1) hr
  obtain ⟨hw0, _, _, _, _, _, _, _, _, _, hfr_fp⟩ := hr.1.hash_bounds
  have hw_fl : 0 < fl.w := hr.1.w_eq ▸ hr.1.io_valid.hw
  have hev : Memory.FramedTriple w s
      (evalSaltedBoundedProg (fl.fpHashLayout, (salt.val, u.val)))
      (1 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun r t =>
        r = fpHash fl.c fl.U fl.N θ_fp salt u ∧ t = s := by
    rw [hr.1.w_eq]
    exact evalSaltedBoundedProg_framedTriple (L := fl.fpHashLayout) hw_fl hw0 rfl hrep
      hfr_fp salt (salt.isLt.trans_le (sMaxWhp_le_pow_bChar hr.1.thresh_le)) u
  unfold fastFpHashProg
  dsimp only [FastEpochLayout.fpHashLayout] at hev ⊢
  framed_triple [h46_eq, h24_eq, eq_true (Nat.le_sub_one_of_lt u.isLt : u.val ≤ fl.U - 1),
    eq_true salt.isLt, Nat.one_ne_zero]

/-- Parameter-free `RealizesBounded .exact` certificate for `fastFpHashProg`. -/
theorem realizesBounded_fastFpHash :
    RealizesBounded .exact fastFpHashProg
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  have hl := realizesBounded_loadHashStaticCtx
  have hes := realizesBounded_evalSaltedBounded
  realize
  all_goals
    rcases d with ⟨pBase, salt, u_val⟩
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨_, _, _, hl_res, hl_st⟩ :=
      framedTriple_iff_realization.mp (loadHashStaticCtxProg_framedTriple (isFp := 1) hr)
    have h2048 := hr.1.two_pow_ge_2048
    dsimp only [Fits] at *
    try rw [param_eq hr 46 (fl.U - 1)] at *
    try rw [param_eq hr 24 (sMaxWhp fl.c fl.N)] at *
    simp only [hl_st] at *
    simp only [StateTransitionSpec.clientResult, hl_res, Nat.one_ne_zero] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide)
    | exact ⟨fl, rfl, hr⟩
    | omega
    | (have hu := u_lt_two_pow_w0 hr.1 (by omega : u_val ≤ fl.U - 1)
       have hs := lt_of_lt_of_le (by omega : salt < sMaxWhp fl.c fl.N)
         (sMaxWhp_le_pow_bChar hr.1.thresh_le)
       have hpre := evalSalted_ready_pre hr hs hu.2 1
       simp only [Nat.one_ne_zero, ↓reduceIte] at hpre
       exact hpre)

/-! ## Section 3: Scalar, Per-Bucket Lane (`5, 12..15`), and `BlockPool` Accessors -/

/-- Read scalar `s.mem (metaBase + off)` for `off < 18` via `pBase` (`cost ≤ 2`, `S = ∅`,
`¬ReadsWidth`). -/
def fastReadMetaProg : ℕ × ℕ → Memory.Prog ℕ
  | (pBase, off) =>
    if off < 18 then do
      let mb ← Memory.read (pBase + 1)
      Memory.read (mb + off)
    else
      pure 0

/-- Read-only `Memory.FramedTriple` for `fastReadMetaProg` (`cost ≤ 2`, `S = ∅`). -/
theorem fastReadMetaProg_framedTriple {fl : FastEpochLayout} {w off : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hoff : off < 18) :
    Memory.FramedTriple w s (fastReadMetaProg (fl.pBase, off)) 2 ∅ fun r t =>
      r = s.mem (fl.metaBase + off) ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  have h1_eq : s.mem (fl.pBase + 1) = fl.metaBase := hr.2.1 1 (by decide)
  have hm := (meta_add_le_frontier hr.1 (by omega : off + 1 ≤ 36)).1
  unfold fastReadMetaProg
  framed_triple [h1_eq, hoff]

/-- Parameter-free `RealizesBounded .exact` certificate for `fastReadMetaProg`. -/
theorem realizesBounded_fastReadMeta :
    RealizesBounded .exact fastReadMetaProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨pBase, off⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have ⟨_, hfit⟩ := meta_add_le_frontier hr.1 (by omega : 36 ≤ 36)
    try rw [param_eq hr 1 fl.metaBase] at *
    dsimp only [Fits] at hfit ⊢
    first | exact fastPre_param_fits_addr hr hmem (by decide : 1 < 64) | omega

/-- Write control scalar `s.mem (metaBase + off) := val` for `2 ≤ off < 10` via `pBase`
(`cost ≤ 2`, `S = {metaBase + off}`, `¬ReadsWidth`). -/
def fastWriteMetaProg : (ℕ × ℕ) × ℕ → Memory.Prog Unit
  | ((pBase, off), val) =>
    if 2 ≤ off ∧ off < 10 then do
      let mb ← Memory.read (pBase + 1)
      Memory.write (mb + off) val
    else
      pure ()

/-- `Memory.FramedTriple` for `fastWriteMetaProg` (`cost ≤ 2`, `S = {fl.metaBase + off}`),
preserving `FastLayoutReady`. -/
theorem fastWriteMetaProg_framedTriple {fl : FastEpochLayout} {w off val : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hoff : 2 ≤ off ∧ off < 10) (hval : Fits w val) :
    Memory.FramedTriple w s (fastWriteMetaProg ((fl.pBase, off), val)) 2 {fl.metaBase + off}
      fun r t =>
        r = () ∧ t = ⟨Function.update s.mem (fl.metaBase + off) val, s.frontier⟩ ∧
        FastLayoutReady w fl t := by
  have hp_fr := fastPre_param_le_frontier hr
  have h1_eq : s.mem (fl.pBase + 1) = fl.metaBase := hr.2.1 1 (by decide)
  have hm := (meta_add_le_frontier hr.1 (by omega : off + 1 ≤ 36)).1
  unfold fastWriteMetaProg
  framed_triple [h1_eq, eq_true hoff]
  refine ⟨rfl, rfl, hr.of_frame rfl fun addr ha =>
    Function.update_of_ne (fun _ => ha (Or.inl (by omega))) val s.mem⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastWriteMetaProg`. -/
theorem realizesBounded_fastWriteMeta :
    RealizesBounded .exact fastWriteMetaProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w ((pBase, _), _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨pBase, off⟩, val⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have ⟨_, hfit⟩ := meta_add_le_frontier hr.1 (by omega : 36 ≤ 36)
    try dsimp only at *
    try rw [param_eq hr 1 fl.metaBase] at *
    dsimp only [Fits] at hfit ⊢
    first | exact fastPre_param_fits_addr hr hmem (by decide : 1 < 64) | omega

private theorem bktMeta_readPacked_safe {fl : FastEpochLayout} {w b lane : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N)
    (hlane : lane < 16) :
    w = fl.w ∧ 0 < w ∧ globalPtrBits fl.N ≤ w ∧ 16 * b + lane < 16 * numBucketsWhp fl.N ∧
    fl.metaBase + offBktMeta fl.c fl.w fl.N +
      packedWords (16 * numBucketsWhp fl.N) (globalPtrBits fl.N) fl.w ≤ s.frontier ∧
    Fits w (fl.metaBase + offBktMeta fl.c fl.w fl.N +
      packedWords (16 * numBucketsWhp fl.N) (globalPtrBits fl.N) fl.w) := by
  obtain ⟨hv, _, _, _⟩ := hr
  have hmp := hv.mp_valid
  have hsys := hv.sys_inFrontier
  obtain ⟨_, hfr_b, _⟩ := BlockPoolLayout.inFrontier_bounds hsys.1
  dsimp only [FastEpochLayout.mp, epochBpMetaLayout, BlockPoolLayout.endOf] at hmp hfr_b
  exact ⟨hv.w_eq, hv.io_valid.hw, hmp.hptrBits, by omega, hfr_b,
    hv.fits_frontier.of_le hfr_b⟩

private theorem bktLane_param_eqs {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) :
    s.mem (fl.pBase + 11) = numBucketsWhp fl.N ∧ s.mem (fl.pBase + 1) = fl.metaBase ∧
    s.mem (fl.pBase + 31) = offBktMeta fl.c fl.w fl.N ∧
    s.mem (fl.pBase + 10) = globalPtrBits fl.N ∧ s.mem (fl.pBase + 2) = fl.w :=
  have p (k : ℕ) (hk : k < 64 := by decide) := param_mem_at hr k hk
  ⟨p 11, p 1, p 31, p 10, p 2⟩

/-- Read per-bucket `ptrB`-bit lane `lane < 16` of bucket `b < M` in `offBktMeta` via `pBase`
(`cost ≤ 7`, `S = ∅`, `¬ReadsWidth`). -/
def fastReadBktLaneProg : ℕ × (ℕ × ℕ) → Memory.Prog ℕ
  | (pBase, (b, lane)) => do
    let mCount ← Memory.read (pBase + 11)
    if b < mCount ∧ lane < 16 then do
      let mb ← Memory.read (pBase + 1)
      let obm ← Memory.read (pBase + 31)
      let ptrB ← Memory.read (pBase + 10)
      let w ← Memory.read (pBase + 2)
      readPackedGenProg (((mb, obm), (ptrB, w)), 16 * b + lane)
    else
      pure 0

/-- Read-only `Memory.FramedTriple` for `fastReadBktLaneProg` (`cost ≤ 7`, `S = ∅`). -/
theorem fastReadBktLaneProg_framedTriple {fl : FastEpochLayout} {w b lane : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N)
    (hlane : lane < 16) :
    Memory.FramedTriple w s (fastReadBktLaneProg (fl.pBase, (b, lane))) 7 ∅ fun r t =>
      r = readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
        (16 * b + lane) ∧ t = s := by
  have hp_fr := fastPre_param_le_frontier hr
  obtain ⟨h11, h1, h31, h10, h2⟩ := bktLane_param_eqs hr
  obtain ⟨hw_eq, hw_pos, _, hidx, hfr_b, _⟩ := bktMeta_readPacked_safe hr hb hlane
  subst hw_eq
  have hrd := framedTriple_readPackedGen (w := fl.w) (base := fl.metaBase)
    (offset := offBktMeta fl.c fl.w fl.N) (N := 16 * numBucketsWhp fl.N)
    (k := globalPtrBits fl.N) (idx := 16 * b + lane) (s := s) hw_pos hidx hfr_b
  unfold fastReadBktLaneProg
  framed_triple [h11, eq_true (⟨hb, hlane⟩ : b < numBucketsWhp fl.N ∧ lane < 16),
    h1, h31, h10, h2]

/-- Parameter-free `RealizesBounded .exact` certificate for `fastReadBktLaneProg`. -/
theorem realizesBounded_fastReadBktLane :
    RealizesBounded .exact fastReadBktLaneProg
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  have hrk := realizesBounded_readPackedGen
  realize
  all_goals
    rcases d with ⟨pBase, b, lane⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have h16M := hr.1.mp_valid.hfitBktMeta
    have h2048 := hr.1.two_pow_ge_2048
    dsimp only [FastEpochLayout.mp, epochBpMetaLayout, Fits] at h16M ⊢
    dsimp only at *
    try rw [param_eq hr 11 (numBucketsWhp fl.N)] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide)
    | omega
    | (rw [param_eq hr 1 fl.metaBase]
       rw [param_eq hr 31 (offBktMeta fl.c fl.w fl.N)]
       rw [param_eq hr 10 (globalPtrBits fl.N)]
       rw [param_eq hr 2 fl.w]
       obtain ⟨hw_eq, hw_pos, hptr_le, hidx, _, hfit⟩ :=
         bktMeta_readPacked_safe hr (by assumption) (by assumption)
       exact ⟨16 * numBucketsWhp fl.N, hw_eq, hw_pos, hptr_le, hidx, hw_eq ▸ hfit⟩)

/-- Four-word arguments `(pBase, b, lane, val)` for `fastWriteBktLaneProg`. -/
structure FastWriteBktLaneArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Target bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Per-bucket lane (`5` or `12..15`). -/
  lane : ℕ
  /-- Value (`≤ N`) to write into `(b, lane)`. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FastWriteBktLaneArgs`. -/
word_enc_structure encFastWriteBktLaneArgs : FastWriteBktLaneArgs where
  pBase : wordWords, b : wordWords, lane : wordWords, val : wordWords

instance : WordEncoding FastWriteBktLaneArgs := ⟨4, encFastWriteBktLaneArgs⟩

/-- Write per-bucket `ptrB`-bit lane `lane ∈ {5, 12..15}` of bucket `b < M` in `offBktMeta` via
`pBase` (`cost ≤ 10`, `S = fl.mp.bktMetaReg`, `¬ReadsWidth`). -/
def fastWriteBktLaneProg : FastWriteBktLaneArgs → Memory.Prog Unit
  | args => do
    let mCount ← Memory.read (args.pBase + 11)
    let nCap ← Memory.read (args.pBase + 0)
    if args.b < mCount ∧ (args.lane = 5 ∨ (12 ≤ args.lane ∧ args.lane < 16)) ∧
        args.val ≤ nCap then do
      let mb ← Memory.read (args.pBase + 1)
      let obm ← Memory.read (args.pBase + 31)
      let ptrB ← Memory.read (args.pBase + 10)
      let w ← Memory.read (args.pBase + 2)
      writePackedGenProg ((((mb, obm), (ptrB, w)), 16 * args.b + args.lane), args.val)
    else
      pure ()

/-- `Memory.FramedTriple` for `fastWriteBktLaneProg` (`cost ≤ 10`, `S = fl.mp.bktMetaReg`). -/
theorem fastWriteBktLaneProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : FastWriteBktLaneArgs} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hwf : Memory.WellFormed w s) (hp : args.pBase = fl.pBase)
    (hb : args.b < numBucketsWhp fl.N)
    (hlane : args.lane = 5 ∨ (12 ≤ args.lane ∧ args.lane < 16)) (hval : args.val ≤ fl.N) :
    Memory.FramedTriple w s (fastWriteBktLaneProg args) 10 fl.mp.bktMetaReg fun r t =>
      r = () ∧
      t = ⟨writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
        (16 * args.b + args.lane) args.val, s.frontier⟩ ∧
      Memory.WellFormed w t ∧ FastLayoutReady w fl t := by
  have hbase : Memory.FramedTriple w s (fastWriteBktLaneProg args) 10 fl.mp.bktMetaReg fun r t =>
      r = () ∧
      t = ⟨writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
        (16 * args.b + args.lane) args.val, s.frontier⟩ ∧
      FastLayoutReady w fl t := by
    have hp_fr := fastPre_param_le_frontier hr
    obtain ⟨h11, h1, h31, h10, h2⟩ := bktLane_param_eqs hr
    have h0 : s.mem (fl.pBase + 0) = fl.N := param_mem_at hr 0
    obtain ⟨hw_eq, hw_pos, hptr_le, hidx, hfr_b, _⟩ :=
      bktMeta_readPacked_safe hr hb (by omega : args.lane < 16)
    subst hw_eq
    have hwr := framedTriple_writePackedGen (w := fl.w) (base := fl.metaBase)
      (offset := offBktMeta fl.c fl.w fl.N) (N := 16 * numBucketsWhp fl.N)
      (k := globalPtrBits fl.N) (idx := 16 * args.b + args.lane) (val := args.val)
      (S := fl.mp.bktMetaReg) hw_pos hptr_le hidx hwf hfr_b Set.Subset.rfl
    unfold fastWriteBktLaneProg
    framed_triple [hp, h11, h0, eq_true (⟨hb, hlane, hval⟩ : args.b < numBucketsWhp fl.N ∧
      (args.lane = 5 ∨ (12 ≤ args.lane ∧ args.lane < 16)) ∧ args.val ≤ fl.N), h1, h31, h10, h2]
    refine ⟨rfl, rfl, hr.of_frame rfl fun addr hnot => ?_⟩
    dsimp only
    rw [writePacked_outside hw_pos s.mem hidx args.val]
    intro ha_in
    apply hnot
    refine Or.inr (Or.inr (Or.inl ⟨ha_in.1, ?_⟩))
    wram_omega
  exact (hbase.wellFormed hwf).mono le_rfl fun _ _ ⟨⟨hr', ht', hready⟩, hwt⟩ =>
    ⟨hr', ht', hwt, hready⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastWriteBktLaneProg`. -/
theorem realizesBounded_fastWriteBktLane :
    RealizesBounded .exact fastWriteBktLaneProg
      (WordEncoding.encode (α := FastWriteBktLaneArgs)) (WordEncoding.encode (α := Unit))
      (fun w args s => FastProgPre w args.pBase s) (fun _ _ => 0) := by
  have hwr := realizesBounded_writePackedGen
  realize
  all_goals
    rcases d with ⟨pBase, b, lane, val⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have h16M := hr.1.mp_valid.hfitBktMeta
    have h2048 := hr.1.two_pow_ge_2048
    dsimp only [FastEpochLayout.mp, epochBpMetaLayout, Fits] at h16M ⊢
    dsimp only at *
    try rw [param_eq hr 11 (numBucketsWhp fl.N)] at *
    first
    | exact fastPre_param_fits_addr hr hmem (by decide)
    | omega
    | (rw [param_eq hr 1 fl.metaBase]
       rw [param_eq hr 31 (offBktMeta fl.c fl.w fl.N)]
       rw [param_eq hr 10 (globalPtrBits fl.N)]
       rw [param_eq hr 2 fl.w]
       have hb_lt : b < numBucketsWhp fl.N := by assumption
       have hlane16 : lane < 16 := by omega
       obtain ⟨hw_eq, hw_pos, hptr_le, hidx, _, hfit⟩ := bktMeta_readPacked_safe hr hb_lt hlane16
       exact ⟨16 * numBucketsWhp fl.N, hw_eq, hw_pos, hptr_le, hidx, hw_eq ▸ hfit⟩)

/-- Writing lane `lane ∈ {5, 12..15}` of bucket `b < M` in `offBktMeta` preserves `BlockPoolRep`. -/
theorem writeBktLane_preserves_bp {fl : FastEpochLayout} {w b lane val : ℕ}
    {bp : BlockPoolState} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrep : BlockPoolRep fl.mp bp s.mem) (hb : b < numBucketsWhp fl.N)
    (hlane : lane = 5 ∨ (12 ≤ lane ∧ lane < 16)) :
    BlockPoolRep fl.mp bp
      (writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
        (16 * b + lane) val) := by
  have hv := hr.1
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hidx : 16 * b + lane < 16 * numBucketsWhp fl.N := by omega
  obtain ⟨⟨hdisj_hdr, _⟩, _⟩ := hv.mp_valid.disj_pairs
  let m' := writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
    (16 * b + lane) val
  let hh {j} (hj : j < 8) := writePacked_outside (addr := fl.mp.hdrBase + j)
    hw s.mem hidx val fun ha =>
      Set.disjoint_left.mp hdisj_hdr ⟨Nat.le_add_right _ _, by omega⟩ ha
  let hb' {b' j} (hj : j < 5) :
      readPacked fl.mp.bktMetaBase fl.mp.ptrBits fl.w m' (16 * b' + j) =
        readPacked fl.mp.bktMetaBase fl.mp.ptrBits fl.w s.mem (16 * b' + j) :=
    readPacked_writePacked_of_ne hw s.mem (by omega : 16 * b' + j ≠ 16 * b + lane) val
  let ho {base idx} (hbase : fl.metaBase + offBktMeta fl.c fl.w fl.N +
      packedWords (16 * numBucketsWhp fl.N) (globalPtrBits fl.N) fl.w ≤ base) :
      readPacked base (globalPtrBits fl.N) fl.w m' idx =
        readPacked base (globalPtrBits fl.N) fl.w s.mem idx :=
    readBitSlice_congr
      (writePacked_outside hw s.mem hidx val fun ha => by exact absurd ha.2 (by omega))
      (writePacked_outside hw s.mem hidx val fun ha => by exact absurd ha.2 (by omega))
  have hge : fl.metaBase + offBktMeta fl.c fl.w fl.N +
        packedWords (16 * numBucketsWhp fl.N) (globalPtrBits fl.N) fl.w ≤ fl.mp.slabOfBase ∧
      fl.mp.slabOfBase ≤ fl.mp.tailRingBase ∧ fl.mp.tailRingBase ≤ fl.mp.blkBase ∧
      fl.mp.blkBase ≤ fl.mp.tailOwnerBase := by
    dsimp only [FastEpochLayout.mp, epochBpMetaLayout]
    wram_omega
  let ht {j v} (hj : j < 8) (e : s.mem (fl.mp.hdrBase + j) = v) := (hh hj).trans e
  let hm {b' j v} (hj : j < 5) (e : fl.mp.rdBktMeta s.mem (16 * b' + j) = v) := (hb' hj).trans e
  let hbk {P v} (e : readPacked fl.mp.blkBase fl.mp.ptrBits fl.w s.mem P = v) :=
    (ho (by omega)).trans e
  let hto {u v} (e : readPacked fl.mp.tailOwnerBase fl.mp.ptrBits fl.w s.mem u = v) :=
    (ho (by omega)).trans e
  exact
    { M_eq := hrep.M_eq, K_eq := hrep.K_eq, maxSlabs_eq := hrep.maxSlabs_eq
      nSide_lt := hrep.nSide_lt, nSide_fits := hrep.nSide_fits
      hdr_nSide := ht (by decide) hrep.hdr_nSide, hdr_unresLen := ht (by decide) hrep.hdr_unresLen
      hdr_tbHighWater := ht (by decide) hrep.hdr_tbHighWater
      hdr_freeTbTop := ht (by decide) hrep.hdr_freeTbTop
      hdr_topSwapAct := ht (by decide) hrep.hdr_topSwapAct
      hdr_topSwapSrc := ht (by decide) hrep.hdr_topSwapSrc
      hdr_topSwapDst := ht (by decide) hrep.hdr_topSwapDst
      hdr_topSwapCur := ht (by decide) hrep.hdr_topSwapCur
      bkt_q := fun _ h => hm (by decide) (hrep.bkt_q _ h)
      bkt_r := fun _ h => hm (by decide) (hrep.bkt_r _ h)
      bkt_head := fun _ h => hm (by decide) (hrep.bkt_head _ h)
      bkt_actCode := fun _ h => hm (by decide) (hrep.bkt_actCode _ h)
      bkt_actBlk := fun _ h c => hm (by decide) (hrep.bkt_actBlk _ h c)
      bkt_slabOf := fun _ h1 _ h2 => (ho hge.1).trans (hrep.bkt_slabOf _ h1 _ h2)
      bkt_tailRing := fun _ h1 _ h2 h3 => (ho (by omega)).trans (hrep.bkt_tailRing _ h1 _ h2 h3)
      blkTag := fun _ h => hbk (hrep.blkTag _ h), blkMeta1 := fun _ h => hbk (hrep.blkMeta1 _ h)
      blkMeta2 := fun _ h => hbk (hrep.blkMeta2 _ h)
      unresStack := fun _ h => hbk (hrep.unresStack _ h)
      freeTbStack := fun _ h => (ho (by omega)).trans (hrep.freeTbStack _ h)
      tbPhysBlk := fun _ h t => (ho (by omega)).trans (hrep.tbPhysBlk _ h t)
      tailOwnerBkt := fun _ h => hto (hrep.tailOwnerBkt _ h)
      tailOwnerRing := fun _ h => hto (hrep.tailOwnerRing _ h) }

/-- Writing per-bucket lane `lane < 16` in `offBktMeta` preserves `fl.io.StateInvWithSlack` and
all virtual pairs `slotIoPairAt fl.io · idx` (`idx < len`). -/
theorem writeBktLane_preserves_io {fl : FastEpochLayout} {w len slack b lane val : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hb : b < numBucketsWhp fl.N) (hlane : lane < 16)
    (hio : fl.io.StateInvWithSlack s.mem len slack) :
    let m' := writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      s.mem (16 * b + lane) val
    fl.io.StateInvWithSlack m' len slack ∧
    ∀ idx < len, slotIoPairAt fl.io m' idx = slotIoPairAt fl.io s.mem idx := by
  intro m'
  have hv := hr.1
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hsys := hv.sys_valid
  have hwIo : 0 < fl.io.pgL.w := hv.w_eq_io ▸ hw
  obtain ⟨_, hsub, _⟩ := fl.mp.reg_sub_fp
  refine fl.io.congr_of_outside hwIo hio fun a ha => ?_
  refine writePacked_outside hw s.mem (by omega : 16 * b + lane < 16 * numBucketsWhp fl.N)
    val fun hbm => ?_
  exact Set.disjoint_right.mp hsys.disjoint ha (hsub hbm)

/-- Writing per-bucket lane `lane ∈ {5, 12..15}` in `offBktMeta` preserves
`(fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl` for every slice `(b', role')`. -/
theorem writeBktLane_preserves_btree {fl : FastEpochLayout} {w b lane b' role' val : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hb : b < numBucketsWhp fl.N) (hb' : b' < numBucketsWhp fl.N) (hrole' : role' < 3)
    (hlane : lane = 5 ∨ (12 ≤ lane ∧ lane < 16))
    (hrep : (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl s.mem) :
    (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl
      (writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
        (16 * b + lane) val) := by
  have hw : 0 < fl.w := hr.1.w_eq ▸ hr.1.io_valid.hw
  have hidx : 16 * b + lane < 16 * numBucketsWhp fl.N := by omega
  have hrv := hr.1.bt_valid.toSliceRefValid hb' hrole'
  have hne (k : ℕ) (hk : k ≤ 1) : (fl.btL.toSliceRef b' role').hdrIdx + k ≠ 16 * b + lane := by
    dsimp only [BTreeEpochLayout.toSliceRef]
    omega
  obtain ⟨halloc, h0, h1, hnd⟩ := hrep
  refine ⟨halloc, (readPacked_writePacked_of_ne hw s.mem (hne 0 (by omega)) val).trans h0,
    (readPacked_writePacked_of_ne hw s.mem (hne 1 (by omega)) val).trans h1, fun u hu => ?_⟩
  have hnod : (fl.btL.toSliceRef b' role').nodeBase + u < fl.btL.toPoolBounds.totalNodes := by
    have hu_lt : u < fl.btL.nSlice := lt_of_lt_of_le hu halloc
    dsimp only [BTreeEpochLayout.toSliceRef, BTreeEpochLayout.toPoolBounds,
      BTreeEpochLayout.totalNodes]
    have hmul : (3 * b' + role' + 1) * fl.btL.nSlice ≤ 3 * fl.btL.numBuckets * fl.btL.nSlice :=
      Nat.mul_le_mul_right _ (by
        dsimp only [FastEpochLayout.btL, epochBTreeLayout]
        omega)
    nlinarith
  exact (hrv.rdNode_congr_of_hdrOut hnod fun a ha =>
    writePacked_outside hw s.mem hidx val fun hbm => ha hbm).trans (hnd u hu)

/-- Writing per-bucket lane `lane < 16` in `offBktMeta` preserves `(fl.trieL.toBufRt role').MemRep`
and `(fl.trieL.toBufRt role').ItemsTailFrame` for `role' < 2`. -/
theorem writeBktLane_preserves_trie {fl : FastEpochLayout} {w b lane role' val : ℕ}
    {tr : BufTrie} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hb : b < numBucketsWhp fl.N) (hlane : lane < 16) :
    let m' := writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      s.mem (16 * b + lane) val
    ((fl.trieL.toBufRt role').MemRep tr s.mem → (fl.trieL.toBufRt role').MemRep tr m') ∧
    (fl.trieL.toBufRt role').ItemsTailFrame s.mem m' := by
  intro m'
  have hv := hr.1
  have hw_pos : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have h36 : 36 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hbm_tc : offBktMeta fl.c fl.w fl.N +
      packedWords (16 * numBucketsWhp fl.N) (globalPtrBits fl.N) fl.w ≤
      offBTreeVals fl.c fl.w fl.N +
        packedWords (totalBTreeNodesWhp fl.N) (valsWordBitsWhp fl.N) fl.w := by wram_omega
  have hdisj : Disjoint fl.mp.bktMetaReg (fl.trieL.toBufRt role').ownedSet := by
    rw [Set.disjoint_right]
    intro a ha hbm
    simp only [BlockPoolLayout.bktMetaReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
      FastEpochLayout.mp, epochBpMetaLayout, Set.mem_Ico] at hbm
    simp only [BufRt.ownedSet, BufRt.hdrSet, BufRt.childSet, BufRt.metaSet, BufRt.itemsSet,
      BufRt.seg, BufRt.childEntries, BufRt.metaEntries, BufRt.itemsEntries,
      EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ico] at ha
    split_ifs at ha
    all_goals
      rcases ha with ((ha | ha) | ha) | ha
      · rcases ha with rfl | rfl
        all_goals omega
      all_goals
        dsimp only [offTrieItem, offTrieNode, offTrieChild] at ha
        omega
  have hout : ∀ a ∉ fl.mp.bktMetaReg, m' a = s.mem a := fun a ha =>
    writePacked_outside hw_pos s.mem (by omega : 16 * b + lane < 16 * numBucketsWhp fl.N) val ha
  refine ⟨fun hrep => BufRt.MemRep.congr hw_pos (fun a ha =>
    hout a (Set.disjoint_right.mp hdisj ha)) hrep,
    BufRt.ItemsTailFrame.of_disjoint hw_pos (hdisj.mono_right fun _ ha => Or.inr ha) hout⟩

/-- Delegated block-pool point lookup `(q, v)` at `(b, loc)` via `pBase` (`cost ≤ 58`, `S = ∅`,
`¬ReadsWidth`). -/
def fastBpReadAtProg : ℕ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (pBase, (b, loc)) => do
    let sys ← loadBlockPoolSysCtxProg pBase
    bpReadAtProg (sys, (b, loc))

/-- Word-RAM safety precondition for `fastBpReadAtProg`. -/
@[expose] def FastBpReadAtPre (w : ℕ) : ℕ × (ℕ × ℕ) → Memory.State → Prop
  | (pBase, (b, loc)), s =>
    ∃ (fl : FastEpochLayout) (bp : BlockPoolState),
      fl.pBase = pBase ∧ FastLayoutReady w fl s ∧
      BlockPoolRep fl.mp bp s.mem ∧ bp.CoreValid ∧ b < fl.mp.M ∧ loc < bp.bktCount b

/-- Read-only `Memory.FramedTriple` for `fastBpReadAtProg` (`cost ≤ 58`, `S = ∅`). -/
theorem fastBpReadAtProg_framedTriple {fl : FastEpochLayout} {w slack b loc : ℕ}
    {bp : BlockPoolState} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hinv : fl.sysL.StateInv bp slack s.mem) (hb : b < fl.mp.M) (hloc : loc < bp.bktCount b) :
    Memory.FramedTriple w s (fastBpReadAtProg (fl.pBase, (b, loc))) 58 ∅ fun r t =>
      r = fl.sysL.bpPairAt bp s.mem b loc ∧ t = s := by
  have hl := loadBlockPoolSysCtxProg_framedTriple hr
  have hbp := bpReadAtProg_framedTriple hr.1.sys_valid hr.1.sys_inFrontier hinv hb hloc
  unfold fastBpReadAtProg
  framed_triple

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBpReadAtProg`. -/
theorem realizesBounded_fastBpReadAt :
    RealizesBounded .exact fastBpReadAtProg
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ × ℕ))
      FastBpReadAtPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBlockPoolSysCtx
  have hbp := realizesBounded_bpReadAt
  realize
  all_goals
    rcases d with ⟨pBase, b, loc⟩
    obtain ⟨fl, bp, rfl, hr, hrep, hcv, hb, hloc⟩ := h
    obtain ⟨_, _, _, hl_res, hl_st⟩ :=
      framedTriple_iff_realization.mp (loadBlockPoolSysCtxProg_framedTriple hr)
    simp only [hl_st] at *
    simp only [StateTransitionSpec.clientResult, hl_res] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨bp, hr.1.sys_valid, hr.1.sys_inFrontier, hrep, hcv, hb, hloc⟩

/-! ## Section 4: Unconditional Non-Vacuity & Accessor Composition Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ s₁ : Memory.State),
      FastLayoutReady w fl s₁ ∧
      s₁.mem (fl.metaBase + 2) = 7 ∧
      ((Memory.spec 0).clientResult s₁ (fastReadMetaProg (fl.pBase, 2)) = 7) ∧
      fl.io.StateInvWithSlack s₁.mem 0 0 ∧
      ((Memory.spec 0).clientResult s₀ (loadBlockPoolSysCtxProg fl.pBase) = fl.sysL) ∧
      ((Memory.spec 0).clientResult s₀ (loadTrieRtProg (fl.pBase, 0)) = fl.trieL.toBufRt 0) := by
  obtain ⟨w, fl, frW, hp0, _, hup, hbkt, hfp, hv⟩ := FastEpochLayout.exists_valid_witness
  let m₀ : ℕ → ℕ := fun a => if a < 64 then fl.paramWord a else 0
  have hs0 {a} (ha : 64 ≤ a) : m₀ a < 2 ^ (w0Whp fl.U - 1) := by
    simp only [m₀, Nat.not_lt.mpr ha, ↓reduceIte]
    exact Nat.two_pow_pos _
  let s₀ : Memory.State := ⟨m₀, frW⟩
  have hr₀ : FastLayoutReady w fl s₀ :=
    ⟨hv, fun k hk => by simp only [s₀, m₀, hp0, Nat.zero_add, hk, ↓reduceIte], hs0 hbkt, hs0 hfp⟩
  have hio₀ : fl.io.StateInvWithSlack s₀.mem 0 0 := by
    simp only [SlotIoLayout.StateInvWithSlack, hup, ↓reduceIte]
    exact Nat.zero_le _
  obtain ⟨_, _, _, hsys_res, _⟩ :=
    framedTriple_iff_realization.mp (loadBlockPoolSysCtxProg_framedTriple hr₀)
  obtain ⟨_, _, _, htr_res, _⟩ :=
    framedTriple_iff_realization.mp (loadTrieRtProg_framedTriple (role := 0) hr₀)
  have h7 : Fits w 7 := hr₀.1.fits_of_lt_2048 (by decide)
  obtain ⟨_, _, _, _, hwr_st, hr₁⟩ := framedTriple_iff_realization.mp
    (fastWriteMetaProg_framedTriple hr₀ (off := 2) (val := 7) (by omega) h7)
  set s₁ := (Memory.spec 0).clientState s₀ (fastWriteMetaProg ((fl.pBase, 2), 7))
  obtain ⟨_, _, _, hrd_res, _⟩ :=
    framedTriple_iff_realization.mp (fastReadMetaProg_framedTriple hr₁ (off := 2) (by decide))
  refine ⟨w, fl, s₀, s₁, hr₁, hwr_st ▸ Function.update_self _ _ _,
    hrd_res.trans (hwr_st ▸ Function.update_self _ _ _),
    hwr_st ▸ (fl.io.congr_of_outside (hr₀.1.w_eq_io ▸ hr₀.1.w_eq ▸ hr₀.1.io_valid.hw) hio₀
      fun a ha => Function.update_of_ne (fun he => hr₀.1.disj_fast_io (fl.metaBase + 2)
        (Or.inl ⟨by omega, by omega⟩) (he ▸ ha)) 7 s₀.mem).1, hsys_res, htr_res⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
