/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SlotIoProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Composed Word-RAM Block-Pool System (`BlockPoolSysLayout`, `LargeBlockPoolProg`)

Composes the metadata-level programs of `LargeBlockPoolMetaProg` (`BlockPoolLayout`) with the
multi-mode pair-array I/O layer of `SlotIoProg` (`SlotIoLayout`) into a complete frontier-bounded
(`RealizesBounded .exact`, `¬ReadsWidth`, `Memory.FramedTriple`) external block-pool system
preserving caller-owned per-bucket metadata slots (`5 ≤ s < bktStride`) and partner-side paged
state.

This module is an **intermediate building block toward `#3167` and `#5356`**, providing the full
large-epoch block-pool operations used by `LargeEpoch` and `DualEpoch`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BlockPoolSysLayout`,
  `encBlockPoolSysLayout`: 27-word system layout pairing `BlockPoolLayout` (`13` words) with
  `SlotIoLayout` (`14` words).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BlockPoolSysLayout.OwnsAddr`,
  `BlockPoolSysLayout.inFrontier`, `BlockPoolSysLayout.Valid`,
  `BlockPoolSysLayout.bpPairAt`, `BlockPoolSysLayout.StateInv`,
  `BlockPoolSysLayout.BktMetaOtherFrame`: system footprint, disjoint static validity, logical pair
  lookup, dynamic invariant, and caller-slot frame.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpSysInitProg`,
  `BpSysInitPre`: initialize empty `BlockPoolState` metadata (`cost ≤ 20 + 16 * L.mp.M`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpReadAtProg`,
  `BpReadAtPre`: read logical `(q, v)` at `(b, loc)` (`cost ≤ 32`, read-only `S = ∅`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpWriteAtProg`,
  `BpWriteAtPre`: overwrite `(q, v)` at `(b, loc)` (`cost ≤ 36`, frame `L.io.ownedSet`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpAppendProg`,
  `BpAppendPre`: append `(q, v)` to bucket `b` and execute `16` bucket rebalance ticks via
  `Realization.iterate` (`cost ≤ 5237`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpPopBktBackProg`,
  `BpPopBktBackPre`: pop the back of bucket `b` and execute `16` bucket rebalance ticks plus `16`
  top-boundary cleaning ticks via `Realization.iterate` (`cost ≤ 8208`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BlockPoolSysLayout.Valid.of_ico`:
  interval-disjointness validity constructor.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpSysInitProg_framedTriple`,
  `realizesBounded_bpSysInit`: framed initialization and `RealizesBounded .exact` certificate.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpReadAtProg_framedTriple`,
  `realizesBounded_bpReadAt`: framed lookup and `RealizesBounded .exact` certificate.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpWriteAtProg_framedTriple`,
  `realizesBounded_bpWriteAt`: framed update and `RealizesBounded .exact` certificate.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpAppendProg_framedTriple`,
  `realizesBounded_bpAppend`: framed append with `stepAppend` postcondition, `BktMetaOtherFrame`,
  and `RealizesBounded .exact` certificate.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bpPopBktBackProg_framedTriple`,
  `realizesBounded_bpPopBktBack`: framed pop-back with `stepPopBack` postcondition,
  `BktMetaOtherFrame`, and `RealizesBounded .exact` certificate.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

/-! ## Section 1: `BlockPoolSysLayout`, Validity, and Dynamic Invariant -/

/-- 27-word block-pool system layout pairing metadata `BlockPoolLayout` (`13` words) with
pair-array `SlotIoLayout` (`14` words). -/
structure BlockPoolSysLayout where
  /-- Packed block-pool metadata layout (`hdrReg`, `bktMetaReg`, `slabOfReg`, `tailRingReg`,
  `blkReg`, `tailOwnerReg`). -/
  mp : BlockPoolLayout
  /-- Backing `[0, nSide)` pair-array I/O layout (`direct`, `split`, or `paged`). -/
  io : SlotIoLayout
  deriving DecidableEq

/-- Faithful 27-word register encoding of `BlockPoolSysLayout`. -/
word_enc_structure encBlockPoolSysLayout : BlockPoolSysLayout where
  mp : encBlockPoolLayout, io : slotIoLayoutWords

instance : WordEncoding BlockPoolSysLayout := ⟨27, encBlockPoolSysLayout⟩

namespace BlockPoolSysLayout

/-- Word-address footprint owned by `L`. -/
@[expose] def OwnsAddr (L : BlockPoolSysLayout) : Set ℕ :=
  L.mp.footprint ∪ L.io.ownedSet

/-- Frontier upper-bound predicate for `L`. -/
@[expose] def inFrontier (L : BlockPoolSysLayout) (fr : ℕ) : Prop :=
  L.mp.inFrontier fr ∧ L.io.inFrontier fr

/-- Every word address owned by `L` lies strictly below `fr` under `L.inFrontier fr`. -/
theorem inFrontier.mem_owned_lt {L : BlockPoolSysLayout} {fr a : ℕ}
    (hf : L.inFrontier fr) (ha : a ∈ L.OwnsAddr) : a < fr := by
  rcases ha with hm | hi
  · exact hf.1 a hm
  · exact hf.2.mem_owned_lt hi

/-- Static width validity and footprint disjointness for `BlockPoolSysLayout`. -/
structure Valid (L : BlockPoolSysLayout) (w : ℕ) : Prop where
  /-- Metadata layout is valid at machine word width `w`. -/
  mp_valid : L.mp.Valid w
  /-- Backing pair-array layout is valid at machine word width `w`. -/
  io_valid : L.io.Valid w
  /-- Metadata and backing pair-array footprints are disjoint. -/
  disjoint : Disjoint L.mp.footprint L.io.ownedSet

/-- Construct `BlockPoolSysLayout.Valid` when the six metadata regions sit inside `[lo, hi)`
and `io.ownedSet` is disjoint from `[lo, hi)`. -/
theorem Valid.of_ico {mp : BlockPoolLayout} {io : SlotIoLayout} {w lo hi : ℕ}
    (hmp : mp.Valid w) (hio : io.Valid w)
    (h1 : lo ≤ mp.hdrBase ∧ mp.hdrBase + 8 ≤ hi)
    (h2 : lo ≤ mp.bktMetaBase ∧ mp.endOf mp.bktMetaBase (mp.bktStride * mp.M) ≤ hi)
    (h3 : lo ≤ mp.slabOfBase ∧ mp.endOf mp.slabOfBase (mp.M * mp.maxSlabs) ≤ hi)
    (h4 : lo ≤ mp.tailRingBase ∧ mp.endOf mp.tailRingBase mp.tailRingCap ≤ hi)
    (h5 : lo ≤ mp.blkBase ∧ mp.endOf mp.blkBase (4 * mp.maxBlks) ≤ hi)
    (h6 : lo ≤ mp.tailOwnerBase ∧ mp.endOf mp.tailOwnerBase (16 * mp.M * mp.K) ≤ hi)
    (hdisj : Disjoint (Set.Ico lo hi) io.ownedSet) :
    BlockPoolSysLayout.Valid ⟨mp, io⟩ w := by
  refine ⟨hmp, hio, hdisj.mono_left fun a ha => ?_⟩
  simp only [BlockPoolLayout.footprint, BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg,
    BlockPoolLayout.slabOfReg, BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg,
    BlockPoolLayout.tailOwnerReg, BlockPoolLayout.reg, Set.mem_union, Set.mem_Ico] at ha ⊢
  rcases ha with ((((h | h) | h) | h) | h) | h <;> omega

/-- Logical `(quotient, value)` pair at bucket `b`, intra-bucket index `loc` of `L`. -/
@[expose] def bpPairAt (L : BlockPoolSysLayout) (bp : BlockPoolState) (mem : ℕ → ℕ)
    (b loc : ℕ) : ℕ × ℕ :=
  slotIoPairAt L.io mem (bp.toPhys b loc)

/-- Dynamic block-pool invariant coupling `BlockPoolRep L.mp bp mem`, `bp.Balanced`, and
`L.io.StateInvWithSlack mem bp.nSide slack`. -/
@[expose] def StateInv (L : BlockPoolSysLayout) (bp : BlockPoolState) (slack : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  BlockPoolRep L.mp bp mem ∧ bp.Balanced ∧ L.io.StateInvWithSlack mem bp.nSide slack

/-- Caller-owned per-bucket metadata frame (`5 ≤ s < bktStride`) forwarded from `L.mp`. -/
abbrev BktMetaOtherFrame (L : BlockPoolSysLayout) (m₁ m₂ : ℕ → ℕ) : Prop :=
  L.mp.BktMetaOtherFrame m₁ m₂

end BlockPoolSysLayout

/-! ## Section 2: Shared Cross-Region Preservation & Opt-Swap Execution Helpers -/

private abbrev PagedPreserved (L : BlockPoolSysLayout) (m₀ m₁ : ℕ → ℕ) : Prop :=
  L.io.usePaged ≠ 0 →
    extractPageUnperm L.io.pgL m₁ = extractPageUnperm L.io.pgL m₀ ∧
    ∀ idx < (extractPagePair L.io.pgL m₀).virtLen L.io.partner.side,
      slotIoPairAt L.io.partner m₁ idx = slotIoPairAt L.io.partner m₀ idx

private theorem PagedPreserved.refl (L : BlockPoolSysLayout) (m : ℕ → ℕ) :
    PagedPreserved L m m :=
  fun _ => ⟨rfl, fun _ _ => rfl⟩

private theorem PagedPreserved.trans {L : BlockPoolSysLayout} {m₀ m₁ m₂ : ℕ → ℕ}
    (h1 : PagedPreserved L m₀ m₁) (h2 : PagedPreserved L m₁ m₂) :
    PagedPreserved L m₀ m₂ :=
  fun hnz => L.io.partner_trans (h1 hnz) (h2 hnz)

private theorem meta_preserves_io {L : BlockPoolSysLayout} {w nSide slack : ℕ}
    {s t : Memory.State} (hv : L.Valid w) (hfr : L.io.inFrontier s.frontier)
    (hm : Memory.Modifies L.mp.footprint s t) (hio : L.io.StateInvWithSlack s.mem nSide slack) :
    L.io.StateInvWithSlack t.mem nSide slack ∧
    (∀ idx < nSide, slotIoPairAt L.io t.mem idx = slotIoPairAt L.io s.mem idx) ∧
    PagedPreserved L s.mem t.mem := by
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  have hout_io : ∀ a ∈ L.io.ownedSet, t.mem a = s.mem a := fun a ha =>
    hm.2 a (hfr.mem_owned_lt ha) (Set.disjoint_right.mp hv.disjoint ha)
  obtain ⟨hio', harr'⟩ := L.io.congr_of_outside hwIo hio hout_io
  exact ⟨hio', harr', fun hnz => L.io.partner_congr_of_outside hwIo hio hout_io hnz⟩

private theorem io_preserves_meta {L : BlockPoolSysLayout} {w : ℕ} {bp : BlockPoolState}
    {s t : Memory.State} (hv : L.Valid w) (hfr : L.mp.inFrontier s.frontier)
    (hm : Memory.Modifies L.io.ownedSet s t) (hcv : bp.CoreValid)
    (hrep : BlockPoolRep L.mp bp s.mem) :
    BlockPoolRep L.mp bp t.mem ∧ L.BktMetaOtherFrame s.mem t.mem := by
  have hrep' := BlockPoolRep.congr_mem hv.mp_valid hcv hrep fun a ha =>
    hm.2 a (hfr a ha) (Set.disjoint_left.mp hv.disjoint ha)
  have hbmo := BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hv.mp_valid hfr
    (hv.disjoint.symm.mono_right L.mp.reg_sub_fp.2.1) hm
  exact ⟨hrep', hbmo⟩

private def bpExecOptSwapProg : SlotIoLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (io, (hasSw, (p₁, p₂))) =>
    if hasSw = 0 then pure () else slotIoSwapProg (io, (p₁, p₂))

private theorem realizesBounded_bpExecOptSwap :
    RealizesBounded .exact bpExecOptSwapProg
      (WordEncoding.encode (α := SlotIoLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (io, _) s => io.Valid w ∧ io.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_slotIoSwap] cases ⟨io, hasSw, p₁, p₂⟩

private theorem bpExecOptSwapProg_framedTriple {L : BlockPoolSysLayout} {w nSide slack : ℕ}
    {bp : BlockPoolState} {osw : Option PhysSwap} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L.mp bp s₀.mem) (hcv : bp.CoreValid)
    (hio : L.io.StateInvWithSlack s₀.mem nSide slack)
    (hsw_lt : ∀ sw, osw = some sw → sw.p₁ < nSide ∧ sw.p₂ < nSide) :
    Memory.FramedTriple w s₀ (bpExecOptSwapProg (L.io, encOptSwap osw)) 80 L.io.ownedSet
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        BlockPoolRep L.mp bp t.mem ∧ L.io.StateInvWithSlack t.mem nSide slack ∧
        L.BktMetaOtherFrame s₀.mem t.mem ∧
        (∀ idx < nSide,
          slotIoPairAt L.io t.mem idx =
            applySwaps osw.toList (slotIoPairAt L.io s₀.mem) idx) ∧
        PagedPreserved L s₀.mem t.mem := by
  cases osw with
  | none =>
    unfold encOptSwap bpExecOptSwapProg
    dsimp only
    rw [ite_eq_left rfl]
    exact Memory.FramedTriple.pure ⟨hwf, rfl, hrep, hio, BlockPoolLayout.BktMetaOtherFrame.refl _ _,
      fun _ _ => rfl, PagedPreserved.refl L _⟩
  | some sw =>
    obtain ⟨hp₁, hp₂⟩ := hsw_lt sw rfl
    unfold encOptSwap bpExecOptSwapProg
    dsimp only
    rw [ite_eq_right Nat.one_ne_zero]
    have hsw := hv.io_valid.hwEq ▸ slotIoSwapProg_framedTriple (hv.io_valid.hwEq ▸ hwf)
      (hv.io_valid.hwEq ▸ hv.io_valid) hfr.2 hio hp₁ hp₂
    refine hsw.weaken Set.Subset.rfl fun _ t ⟨_, hwt, ft, hio', harr', hpart'⟩ hm => ?_
    obtain ⟨hrep', hbmo⟩ := io_preserves_meta hv hfr.1 hm hcv hrep
    exact ⟨hwt, ft, hrep', hio', hbmo, fun idx hidx => by
      simpa only [Option.toList_some, applySwaps_cons, applySwaps_nil] using harr' idx hidx,
      hpart'⟩

/-! ## Section 3: System Initialization, Point Lookup, and Point Update -/

/-- Initialize empty metadata for `L` (`cost ≤ 20 + 16 * L.mp.M`, preserves `BktMetaOtherFrame`). -/
def bpSysInitProg (L : BlockPoolSysLayout) : Memory.Prog Unit :=
  initMetaProg L.mp

/-- Word-RAM safety precondition for `bpSysInitProg`. -/
@[expose] def BpSysInitPre (w : ℕ) (L : BlockPoolSysLayout) (s : Memory.State) : Prop :=
  L.Valid w ∧ L.inFrontier s.frontier

/-- `FramedTriple` for `bpSysInitProg` (`cost ≤ 20 + 16 * L.mp.M`, frame `L.mp.footprint`). -/
theorem bpSysInitProg_framedTriple {w slack : ℕ} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hio : L.io.StateInvWithSlack s₀.mem 0 slack) :
    Memory.FramedTriple w s₀ (bpSysInitProg L) (20 + 16 * L.mp.M) L.mp.footprint fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      L.StateInv (BlockPoolState.empty L.mp.M L.mp.K L.mp.maxSlabs) slack t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
        ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  unfold bpSysInitProg
  refine (initMetaProg_framedTriple hwf hv.mp_valid hfr.1).weaken Set.Subset.rfl
    fun _ t ⟨hwt, ft, hrep, hbmo⟩ hm => ?_
  obtain ⟨hio', _, hpart'⟩ := meta_preserves_io hv hfr.2 hm hio
  have hbal := BlockPoolState.empty_balanced
    (maxSlabs := L.mp.maxSlabs) hv.mp_valid.hM hv.mp_valid.hK
  exact ⟨hwt, ft, ⟨hrep, hbal, hio'⟩, hbmo, hpart'⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `bpSysInitProg`. -/
theorem realizesBounded_bpSysInit :
    RealizesBounded .exact bpSysInitProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := Unit))
      BpSysInitPre (fun _ _ => 0) := by
  realize [realizesBounded_initMeta]
  exact ⟨h.1.mp_valid, h.2.1⟩

/-- Read `(q, v)` at bucket `b`, intra-bucket index `loc` in `L`. -/
def bpReadAtProg : BlockPoolSysLayout × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (L, (b, loc)) => do
    let phys ← toPhysProg (L.mp, (b, loc))
    slotIoReadProg (L.io, phys)

/-- Word-RAM safety precondition for `bpReadAtProg`. -/
@[expose] def BpReadAtPre (w : ℕ) : BlockPoolSysLayout × (ℕ × ℕ) → Memory.State → Prop
  | (L, (b, loc)), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧
      BlockPoolRep L.mp bp s.mem ∧ bp.CoreValid ∧ b < L.mp.M ∧ loc < bp.bktCount b

/-- Read-only `FramedTriple` for `bpReadAtProg` (`cost ≤ 32`, `S = ∅`). -/
theorem bpReadAtProg_framedTriple {w slack b loc : ℕ} {L : BlockPoolSysLayout}
    {bp : BlockPoolState} {s₀ : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hinv : L.StateInv bp slack s₀.mem)
    (hb : b < L.mp.M) (hloc : loc < bp.bktCount b) :
    Memory.FramedTriple w s₀ (bpReadAtProg (L, (b, loc))) 32 ∅ fun r t =>
      r = L.bpPairAt bp s₀.mem b loc ∧ t = s₀ := by
  unfold bpReadAtProg BlockPoolSysLayout.bpPairAt
  dsimp only
  have htp := toPhysProg_framedTriple hv.mp_valid hfr.1 hinv.1 hinv.2.1.core hb hloc
  have hp_lt := hinv.2.1.core.toPhys_lt (hinv.1.M_eq ▸ hb) hloc
  have hrd := hv.io_valid.hwEq ▸
    slotIoReadProg_framedTriple (hv.io_valid.hwEq ▸ hv.io_valid) hfr.2 hinv.2.2 hp_lt
  framed_triple

/-- Parameter-free `RealizesBounded .exact` certificate for `bpReadAtProg`. -/
theorem realizesBounded_bpReadAt :
    RealizesBounded .exact bpReadAtProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      BpReadAtPre (fun _ _ => 0) := by
  realize [realizesBounded_toPhys, realizesBounded_slotIoRead] cases ⟨L, b, loc⟩
  all_goals
    obtain ⟨bp, hv, hfr, hrep, hcv, hb, hloc⟩ := h
    first
    | exact ⟨bp, hv.mp_valid, hfr.1, hrep, hcv, hb, hloc⟩ | exact hv.io_valid
    | exact (framedTriple_iff_realization.mp
        (toPhysProg_framedTriple hv.mp_valid hfr.1 hrep hcv hb hloc)).2.2.2.2.symm ▸ hfr.2

/-- Overwrite `(q, v)` at bucket `b`, intra-bucket index `loc` in `L`. -/
def bpWriteAtProg : BlockPoolSysLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, (b, (loc, qv))) => do
    let phys ← toPhysProg (L.mp, (b, loc))
    slotIoWriteProg (L.io, (phys, qv))

/-- Word-RAM safety precondition for `bpWriteAtProg`. -/
@[expose] def BpWriteAtPre (w : ℕ) :
    BlockPoolSysLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.State → Prop
  | (L, (b, (loc, _))), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧
      BlockPoolRep L.mp bp s.mem ∧ bp.CoreValid ∧ b < L.mp.M ∧ loc < bp.bktCount b

/-- `FramedTriple` for `bpWriteAtProg` (`cost ≤ 36`, frame `L.io.ownedSet`, preserving
`BktMetaOtherFrame` and partner-side paged data). -/
theorem bpWriteAtProg_framedTriple {w slack b loc q v : ℕ} {L : BlockPoolSysLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀)
    (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hinv : L.StateInv bp slack s₀.mem)
    (hb : b < L.mp.M) (hloc : loc < bp.bktCount b)
    (hq : q < 2 ^ L.io.pgL.qBits) (hv_lt : v < 2 ^ L.io.pgL.vBits) :
    Memory.FramedTriple w s₀ (bpWriteAtProg (L, (b, (loc, (q, v))))) 36 L.io.ownedSet
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ L.StateInv bp slack t.mem ∧
        L.BktMetaOtherFrame s₀.mem t.mem ∧
        (∀ b' < L.mp.M, ∀ loc' < bp.bktCount b',
          L.bpPairAt bp t.mem b' loc' =
            if b' = b ∧ loc' = loc then (q, v) else L.bpPairAt bp s₀.mem b' loc') ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  unfold bpWriteAtProg
  dsimp only
  have htp := toPhysProg_framedTriple hv.mp_valid hfr.1 hinv.1 hinv.2.1.core hb hloc
  have hp_lt := hinv.2.1.core.toPhys_lt (hinv.1.M_eq ▸ hb) hloc
  have hwr := hv.io_valid.hwEq ▸ slotIoWriteProg_framedTriple (hv.io_valid.hwEq ▸ hwf)
    (hv.io_valid.hwEq ▸ hv.io_valid) hfr.2 hinv.2.2 hp_lt hq hv_lt
  refine (Memory.FramedTriple.call_eq
      (k := fun phys => slotIoWriteProg (L.io, (phys, (q, v))))
      htp (Set.empty_subset _) hwr).weaken Set.Subset.rfl
    fun _ t ⟨_, hwt, ft, hio', harr', hpart'⟩ hm => ?_
  obtain ⟨hrep', hbmo⟩ := io_preserves_meta hv hfr.1 hm hinv.2.1.core hinv.1
  refine ⟨hwt, ft, ⟨hrep', hinv.2.1, hio'⟩, hbmo, fun b' hb' loc' hloc' => ?_, hpart'⟩
  unfold BlockPoolSysLayout.bpPairAt
  rw [harr' _ (hinv.2.1.core.toPhys_lt (hinv.1.M_eq ▸ hb') hloc')]
  have hinj : (bp.toPhys b' loc' = bp.toPhys b loc) ↔ (b' = b ∧ loc' = loc) :=
    ⟨fun heq => hinv.2.1.core.toPhys_inj (hinv.1.M_eq ▸ hb') hloc' (hinv.1.M_eq ▸ hb) hloc heq,
     fun ⟨hb_e, hl_e⟩ => congrArg₂ bp.toPhys hb_e hl_e⟩
  by_cases hbl : b' = b ∧ loc' = loc
  · rw [ite_eq_left (hinj.mpr hbl), ite_eq_left hbl]
  · rw [ite_eq_right (mt hinj.mp hbl), ite_eq_right hbl]

/-- Parameter-free `RealizesBounded .exact` certificate for `bpWriteAtProg`. -/
theorem realizesBounded_bpWriteAt :
    RealizesBounded .exact bpWriteAtProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      BpWriteAtPre (fun _ _ => 0) := by
  realize [realizesBounded_toPhys, realizesBounded_slotIoWrite] cases ⟨L, b, loc, q, v⟩
  all_goals
    obtain ⟨bp, hv, hfr, hrep, hcv, hb, hloc⟩ := h
    first
    | exact ⟨bp, hv.mp_valid, hfr.1, hrep, hcv, hb, hloc⟩ | exact hv.io_valid
    | exact (framedTriple_iff_realization.mp
        (toPhysProg_framedTriple hv.mp_valid hfr.1 hrep hcv hb hloc)).2.2.2.2.symm ▸ hfr.2

/-! ## Section 4: Shared `iterSwaps` Tick Loops (`bpRunBktTicksProg`, `bpRunTopCleanProg`) -/

private theorem call_eq_le {w c c₁ c₂ : ℕ} {α β : Type} {s : Memory.State}
    {S S₁ : Set ℕ} {Q : α → Memory.State → Prop} {p : Memory.Prog β} (k : β → Memory.Prog α)
    {r : β} {t : Memory.State}
    (hp : Memory.FramedTriple w s p c₁ S₁ fun r' t' => r' = r ∧ t' = t) (hS : S₁ ⊆ S)
    (hc : c₁ + c₂ ≤ c) (hk : Memory.FramedTriple w t (k r) c₂ S Q) :
    Memory.FramedTriple w s (p >>= k) c S Q :=
  (Memory.FramedTriple.call_eq hp hS hk).mono hc fun _ _ h => h

private theorem paged_wrap_op {L : BlockPoolSysLayout} {s₀ s₁ s₂ s₃ : Memory.State}
    {f : PageUnpermState → PageUnpermState} (lhsItems rhsItems : ℕ → ℕ)
    (h0 : PagedPreserved L s₀.mem s₁.mem)
    (h1 : L.io.usePaged ≠ 0 →
      extractPageUnperm L.io.pgL s₂.mem = f (extractPageUnperm L.io.pgL s₁.mem) ∧
      (extractPagePair L.io.pgL s₂.mem).virtLen L.io.partner.side =
        (extractPagePair L.io.pgL s₁.mem).virtLen L.io.partner.side ∧
      lhsItems (extractPagePair L.io.pgL s₂.mem).totalItems =
        rhsItems (extractPagePair L.io.pgL s₁.mem).totalItems ∧
      ∀ idx < (extractPagePair L.io.pgL s₁.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₂.mem idx = slotIoPairAt L.io.partner s₁.mem idx)
    (h2 : PagedPreserved L s₂.mem s₃.mem) :
    L.io.usePaged ≠ 0 →
      extractPageUnperm L.io.pgL s₃.mem = f (extractPageUnperm L.io.pgL s₀.mem) ∧
      (extractPagePair L.io.pgL s₃.mem).virtLen L.io.partner.side =
        (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
      lhsItems (extractPagePair L.io.pgL s₃.mem).totalItems =
        rhsItems (extractPagePair L.io.pgL s₀.mem).totalItems ∧
      ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₃.mem idx = slotIoPairAt L.io.partner s₀.mem idx := fun hnz => by
  obtain ⟨hu₀, hp₀⟩ := h0 hnz
  obtain ⟨hu₁, hvl₁, hti₁, hp₁⟩ := h1 hnz
  obtain ⟨hu₂, hp₂⟩ := h2 hnz
  have hst₀ : extractPagePair L.io.pgL s₁.mem = extractPagePair L.io.pgL s₀.mem :=
    congrArg PageUnpermState.st hu₀
  have hst₂ : extractPagePair L.io.pgL s₃.mem = extractPagePair L.io.pgL s₂.mem :=
    congrArg PageUnpermState.st hu₂
  exact ⟨hu₂.trans (hu₁.trans (congrArg f hu₀)), by rw [hst₂, hvl₁, hst₀],
    by rw [hst₂, hti₁, hst₀],
    fun idx hidx =>
      (hp₂ idx (hvl₁ ▸ hst₀ ▸ hidx)).trans ((hp₁ idx (hst₀ ▸ hidx)).trans (hp₀ idx hidx))⟩

private theorem iterTick_loop_spec {δ : Type} (getSys : δ → BlockPoolSysLayout)
    (bodyMeta : δ → Memory.Prog (ℕ × (ℕ × ℕ)))
    (stepBody : δ × Unit → Memory.Prog Unit)
    (hbody_eq : ∀ x : δ × Unit, stepBody x = (do
      let osw ← bodyMeta x.1
      bpExecOptSwapProg ((getSys x.1).io, osw)))
    (safeMeta : ℕ → δ → Memory.State → Prop)
    (safeBody : ℕ → δ × Unit → Memory.State → Prop)
    (hsafe_intro : ∀ w' d' s, safeMeta w' d' s → (getSys d').io.Valid w' →
      (getSys d').io.inFrontier ((Memory.spec 0).clientState s (bodyMeta d')).frontier →
      safeBody w' (d', ()) s)
    (step : BlockPoolState → BlockPoolState × Option PhysSwap)
    {cMeta w n slack : ℕ} (d : δ) {bp₀ : BlockPoolState} {s₀ : Memory.State}
    (Inv : BlockPoolState → ℕ → Prop)
    (hwf : Memory.WellFormed w s₀) (hv : (getSys d).Valid w)
    (hfr : (getSys d).inFrontier s₀.frontier) (hrep₀ : BlockPoolRep (getSys d).mp bp₀ s₀.mem)
    (hio₀ : (getSys d).io.StateInvWithSlack s₀.mem bp₀.nSide slack)
    (hinv₀ : Inv bp₀ 0)
    (hstep : ∀ k < n, ∀ {bp : BlockPoolState} {t : Memory.State},
      Inv bp k → Memory.WellFormed w t → (getSys d).inFrontier t.frontier →
      BlockPoolRep (getSys d).mp bp t.mem →
      safeMeta w d t ∧
      Inv (step bp).1 (k + 1) ∧
      (step bp).1.CoreValid ∧ (step bp).1.nSide = bp.nSide ∧
      (∀ sw, (step bp).2 = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
      Memory.FramedTriple w t (bodyMeta d) cMeta (getSys d).mp.footprint fun r t₁ =>
        r = encOptSwap (step bp).2 ∧ t₁.frontier = t.frontier ∧ Memory.WellFormed w t₁ ∧
        BlockPoolRep (getSys d).mp (step bp).1 t₁.mem ∧
        (getSys d).mp.BktMetaOtherFrame t.mem t₁.mem) :
    let res := iterSwaps (fun s => let r := step s; (r.1, r.2.toList)) n bp₀
    iterationSafe stepBody safeBody w d n () s₀ ∧
      Memory.FramedTriple w s₀ (Realization.iterate stepBody d n ()) ((cMeta + 80) * n)
        (getSys d).OwnsAddr fun _ t =>
          Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
          BlockPoolRep (getSys d).mp res.1 t.mem ∧ Inv res.1 n ∧
          res.1.nSide = bp₀.nSide ∧
          (getSys d).io.StateInvWithSlack t.mem bp₀.nSide slack ∧
          (getSys d).BktMetaOtherFrame s₀.mem t.mem ∧
          (∀ idx < bp₀.nSide,
            slotIoPairAt (getSys d).io t.mem idx =
              applySwaps res.2 (slotIoPairAt (getSys d).io s₀.mem) idx) ∧
          PagedPreserved (getSys d) s₀.mem t.mem := by
  set L := getSys d
  let res : ℕ → BlockPoolState × List PhysSwap :=
    fun k => iterSwaps (fun s => let r := step s; (r.1, r.2.toList)) k bp₀
  refine Memory.FramedTriple.iterate (S := L.OwnsAddr) (c := cMeta + 80) (d := d) (n := n)
    (a₀ := ())
    (fun k _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      BlockPoolRep L.mp (res k).1 t.mem ∧ Inv (res k).1 k ∧
      (res k).1.nSide = bp₀.nSide ∧
      L.io.StateInvWithSlack t.mem bp₀.nSide slack ∧
      L.BktMetaOtherFrame s₀.mem t.mem ∧
      (∀ idx < bp₀.nSide,
        slotIoPairAt L.io t.mem idx = applySwaps (res k).2 (slotIoPairAt L.io s₀.mem) idx) ∧
      PagedPreserved L s₀.mem t.mem)
    ⟨hwf, rfl, hrep₀, hinv₀, rfl, hio₀, BlockPoolLayout.BktMetaOtherFrame.refl _ _,
      fun _ _ => rfl, PagedPreserved.refl L _⟩
    (fun k hk _ t ⟨hwt, ft, hrept, hinvt, hnt, hiot, hbmot, harrt, hpartt⟩ _ => ?_)
    fun _ t h _ => h
  have hfrt : L.inFrontier t.frontier := ft ▸ hfr
  obtain ⟨hsafe, hinv_s, hcv_s, hn_s, hsw_s, hmeta⟩ := hstep k hk hinvt hwt hfrt hrept
  have hfr_m : L.io.inFrontier ((Memory.spec 0).clientState t (bodyMeta d)).frontier :=
    (clientState_width w (bodyMeta d) t ▸ hmeta.post.2.1).symm ▸ hfrt.2
  rw [hbody_eq (d, ())]
  refine ⟨hsafe_intro w d t hsafe hv.io_valid hfr_m,
    Memory.FramedTriple.call hmeta Set.subset_union_left
      fun r t₁ ⟨hr, ft₁, hwt₁, hrep₁, hbmo₁⟩ hm₁ => ?_⟩
  subst r
  obtain ⟨hio₁, harr₁, hpart₁⟩ := meta_preserves_io hv hfrt.2 hm₁ hiot
  have hsw_lt : ∀ sw, (step (res k).1).2 = some sw → sw.p₁ < bp₀.nSide ∧ sw.p₂ < bp₀.nSide :=
    fun sw h => hnt ▸ hsw_s sw h
  refine (bpExecOptSwapProg_framedTriple hwt₁ hv (ft₁ ▸ hfrt) hrep₁ hcv_s hio₁ hsw_lt).weaken
    Set.subset_union_right fun _ t₂ ⟨hwt₂, ft₂, hrep₂, hio₂, hbmo₂, harr₂, hpart₂⟩ _ => ?_
  have hres_add : res (k + 1) =
      ((step (res k).1).1, (res k).2 ++ (step (res k).1).2.toList) := by
    simpa only [res, iterSwaps, List.append_nil] using
      iterSwaps_add (fun s => let r := step s; (r.1, r.2.toList)) k 1 bp₀
  have hres1 : (res (k + 1)).1 = (step (res k).1).1 := congrArg Prod.fst hres_add
  refine ⟨hwt₂, ft₂.trans (ft₁.trans ft), hres1 ▸ hrep₂, hres1 ▸ hinv_s,
    hres1 ▸ hn_s.trans hnt, hio₂, hbmot.trans (hbmo₁.trans hbmo₂), fun idx hidx => ?_,
    (hpartt.trans hpart₁).trans hpart₂⟩
  rw [congrArg Prod.snd hres_add, applySwaps_append, harr₂ idx hidx]
  exact applySwaps_eqOn (fun j hj => (harr₁ j hj).trans (harrt j hj))
    (fun sw hsw => hsw_lt sw (Option.mem_toList.mp hsw)) hidx

private def bpBktTickStepProg (x : (BlockPoolSysLayout × ℕ) × Unit) : Memory.Prog Unit := do
  let osw ← bktTickOneMetaProg (x.1.1.mp, x.1.2)
  bpExecOptSwapProg (x.1.1.io, osw)

private theorem bpBktTickStepProg_query (x : (BlockPoolSysLayout × ℕ) × Unit) (s : Memory.State) :
    1 ≤ memoryCost (bpBktTickStepProg x) s := by
  unfold bpBktTickStepProg
  rw [memoryCost_bind']
  exact (memoryCost_bktTickOneMetaProg (x.1.1.mp, x.1.2) s).trans (Nat.le_add_right _ _)

private def BktTickStepPre (w : ℕ) (x : (BlockPoolSysLayout × ℕ) × Unit)
    (s : Memory.State) : Prop :=
  BktTickOneMetaPre w (x.1.1.mp, x.1.2) s ∧ x.1.1.io.Valid w ∧
    x.1.1.io.inFrontier
      ((Memory.spec 0).clientState s (bktTickOneMetaProg (x.1.1.mp, x.1.2))).frontier

private theorem realizesBounded_bpBktTickStep :
    RealizesBounded .exact bpBktTickStepProg
      (WordEncoding.encode (α := (BlockPoolSysLayout × ℕ) × Unit))
      (WordEncoding.encode (α := Unit)) BktTickStepPre (fun _ _ => 0) := by
  realize [realizesBounded_bktTickOneMeta, realizesBounded_bpExecOptSwap] cases ⟨⟨L, b⟩, _⟩

private def bpRunBktTicksProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, b) => Realization.iterate bpBktTickStepProg (L, b) 16 ()

private def BpRunBktTicksPre (w : ℕ) : BlockPoolSysLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp slack, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L.mp bp s.mem ∧
      bp.StepInv b 16 ∧ b < L.mp.M ∧ L.io.StateInvWithSlack s.mem bp.nSide slack

private theorem bpRunBktTicksProg_spec {w b slack : ℕ} {L : BlockPoolSysLayout}
    {bp₀ : BlockPoolState} {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep₀ : BlockPoolRep L.mp bp₀ s₀.mem)
    (hsi₀ : bp₀.StepInv b 16) (hb : b < L.mp.M)
    (hio₀ : L.io.StateInvWithSlack s₀.mem bp₀.nSide slack) :
    let res := BlockPoolState.runBktTicks b 16 bp₀
    Realization.iterationSafe bpBktTickStepProg BktTickStepPre w (L, b) 16 () s₀ ∧
      Memory.FramedTriple w s₀ (bpRunBktTicksProg (L, b)) 3776 L.OwnsAddr fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ BlockPoolRep L.mp res.1 t.mem ∧
        res.1.StepInv b 0 ∧ res.1.nSide = bp₀.nSide ∧
        L.io.StateInvWithSlack t.mem bp₀.nSide slack ∧ L.BktMetaOtherFrame s₀.mem t.mem ∧
        (∀ idx < bp₀.nSide,
          slotIoPairAt L.io t.mem idx = applySwaps res.2 (slotIoPairAt L.io s₀.mem) idx) ∧
        PagedPreserved L s₀.mem t.mem := by
  have hloop := iterTick_loop_spec Prod.fst (fun (L', b') => bktTickOneMetaProg (L'.mp, b'))
    bpBktTickStepProg (fun _ => rfl)
    (fun w' (L', b') s => BktTickOneMetaPre w' (L'.mp, b') s) BktTickStepPre
    (fun _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) (fun bp => bp.bktTickOne b)
    (cMeta := 156) (n := 16) (L, b) (fun bp k => bp.StepInv b (16 - k))
    hwf hv hfr hrep₀ hio₀ hsi₀ fun k hk {bp t} hsi hwt hfrt hrept => by
      have hs := hsi.bktTickOne_spec.{0} (hrept.M_eq ▸ hb)
      have hft := bktTickOneMetaProg_framedTriple hv.mp_valid hwt hfrt.1 hrept hsi hb
      rcases heq : bp.bktTickOne b with ⟨bp₁, osw⟩
      rw [heq] at hs hft
      exact ⟨⟨bp, 16 - k, hv.mp_valid, hfrt.1, hrept, hsi, hb⟩,
        (by omega : 16 - k - 1 = 16 - (k + 1)) ▸ hs.1, hs.1.core, hs.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, hft⟩
  simpa only [bpRunBktTicksProg, BlockPoolState.runBktTicks, Nat.sub_self] using hloop

private theorem realizesBounded_bpRunBktTicks :
    RealizesBounded .exact bpRunBktTicksProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      BpRunBktTicksPre (fun _ _ => 0) := by
  realize [RealizesBounded.iterate₀ (WordEncoding.encode (α := BlockPoolSysLayout × ℕ))
    (WordEncoding.encode (α := Unit)) realizesBounded_bpBktTickStep bpBktTickStepProg_query]
    cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, slack, hv, hfr, hrep, hsi, hb, hio⟩ := h
    first
    | exact (by decide : 16 < 2 ^ 11).trans_le hv.mp_valid.arith_bounds.1
    | exact (bpRunBktTicksProg_spec hmem hv hfr hrep hsi hb hio).1

private def bpTopCleanMetaStepProg (L : BlockPoolLayout) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let _ ← Memory.read L.hdrBase
  topCleanOneMetaProg L

private theorem bpTopCleanMetaStepProg_framedTriple {w : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hv : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcap : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K) :
    Memory.FramedTriple w s₀ (bpTopCleanMetaStepProg L) 99 L.footprint fun r s₁ =>
      r = encOptSwap bp.topCleanOne.2 ∧ s₁.frontier = s₀.frontier ∧
      Memory.WellFormed w s₁ ∧ BlockPoolRep L bp.topCleanOne.1 s₁.mem ∧
      L.BktMetaOtherFrame s₀.mem s₁.mem := by
  have hlt : L.hdrBase < s₀.frontier := by
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    omega
  unfold bpTopCleanMetaStepProg
  exact Memory.FramedTriple.read_bind hlt
    (topCleanOneMetaProg_framedTriple hv hwf hfr hrep hcv hcap)

private theorem realizesBounded_bpTopCleanMetaStep :
    RealizesBounded .exact bpTopCleanMetaStepProg
      (WordEncoding.encode (α := BlockPoolLayout)) (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      TopCleanOneMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_topCleanOneMeta]
  exact h

private def bpTopCleanStepProg (x : BlockPoolSysLayout × Unit) : Memory.Prog Unit := do
  let osw ← bpTopCleanMetaStepProg x.1.mp
  bpExecOptSwapProg (x.1.io, osw)

private theorem memoryCost_bpTopCleanMetaStepProg (L : BlockPoolLayout) (s : Memory.State) :
    1 ≤ memoryCost (bpTopCleanMetaStepProg L) s := by
  unfold bpTopCleanMetaStepProg
  rw [memoryCost_bind']
  exact (le_of_eq (memoryCost_read L.hdrBase s).symm).trans (Nat.le_add_right _ _)

private theorem bpTopCleanStepProg_query (x : BlockPoolSysLayout × Unit) (s : Memory.State) :
    1 ≤ memoryCost (bpTopCleanStepProg x) s := by
  unfold bpTopCleanStepProg
  rw [memoryCost_bind']
  exact (memoryCost_bpTopCleanMetaStepProg x.1.mp s).trans (Nat.le_add_right _ _)

private def TopCleanStepPre (w : ℕ) (x : BlockPoolSysLayout × Unit) (s : Memory.State) : Prop :=
  TopCleanOneMetaPre w x.1.mp s ∧ x.1.io.Valid w ∧
    x.1.io.inFrontier ((Memory.spec 0).clientState s (bpTopCleanMetaStepProg x.1.mp)).frontier

private theorem realizesBounded_bpTopCleanStep :
    RealizesBounded .exact bpTopCleanStepProg
      (WordEncoding.encode (α := BlockPoolSysLayout × Unit))
      (WordEncoding.encode (α := Unit)) TopCleanStepPre (fun _ _ => 0) := by
  realize [realizesBounded_bpTopCleanMetaStep, realizesBounded_bpExecOptSwap] cases ⟨L, _⟩

private def bpRunTopCleanProg : BlockPoolSysLayout → Memory.Prog Unit
  | L => Realization.iterate bpTopCleanStepProg L 16 ()

private def BpRunTopCleanPre (w : ℕ) : BlockPoolSysLayout → Memory.State → Prop
  | L, s =>
    ∃ bp b₀ slack, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L.mp bp s.mem ∧
      bp.StepInv b₀ 0 ∧ L.io.StateInvWithSlack s.mem bp.nSide slack

private theorem bpRunTopCleanProg_spec {w b₀ slack : ℕ} {L : BlockPoolSysLayout}
    {bp₀ : BlockPoolState} {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep₀ : BlockPoolRep L.mp bp₀ s₀.mem)
    (hsi₀ : bp₀.StepInv b₀ 0) (hio₀ : L.io.StateInvWithSlack s₀.mem bp₀.nSide slack) :
    let res := BlockPoolState.runTopCleanTicks 16 bp₀
    Realization.iterationSafe bpTopCleanStepProg TopCleanStepPre w L 16 () s₀ ∧
      Memory.FramedTriple w s₀ (bpRunTopCleanProg L) 2864 L.OwnsAddr fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ BlockPoolRep L.mp res.1 t.mem ∧
        res.1.StepInv b₀ 0 ∧ res.1.nSide = bp₀.nSide ∧
        L.io.StateInvWithSlack t.mem bp₀.nSide slack ∧ L.BktMetaOtherFrame s₀.mem t.mem ∧
        (∀ idx < bp₀.nSide,
          slotIoPairAt L.io t.mem idx = applySwaps res.2 (slotIoPairAt L.io s₀.mem) idx) ∧
        PagedPreserved L s₀.mem t.mem := by
  have hloop := iterTick_loop_spec id (fun L' => bpTopCleanMetaStepProg L'.mp)
    bpTopCleanStepProg (fun _ => rfl)
    (fun w' L' s => TopCleanOneMetaPre w' L'.mp s) TopCleanStepPre
    (fun _ _ _ h1 h2 h3 => ⟨h1, h2, h3⟩) BlockPoolState.topCleanOne
    (cMeta := 99) (n := 16) L (fun bp _ => bp.StepInv b₀ 0)
    hwf hv hfr hrep₀ hio₀ hsi₀ fun k _ {bp t} hsi hwt hfrt hrept => by
      have hs := hsi.topCleanOne_debt_spec.{0}
      have hft := bpTopCleanMetaStepProg_framedTriple hv.mp_valid hwt hfrt.1 hrept hsi.core
        hsi.bktCount_le
      rcases heq : bp.topCleanOne with ⟨bp₁, osw⟩
      rw [heq] at hs hft
      exact ⟨⟨bp, hv.mp_valid, hfrt.1, hrept, hsi.core, hsi.bktCount_le⟩,
        hs.1, hs.1.core, hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hft⟩
  simpa only [id, bpRunTopCleanProg, BlockPoolState.runTopCleanTicks] using hloop

private theorem realizesBounded_bpRunTopClean :
    RealizesBounded .exact bpRunTopCleanProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := Unit))
      BpRunTopCleanPre (fun _ _ => 0) := by
  realize [RealizesBounded.iterate₀ (WordEncoding.encode (α := BlockPoolSysLayout))
    (WordEncoding.encode (α := Unit)) realizesBounded_bpTopCleanStep bpTopCleanStepProg_query]
  all_goals
    dsimp only [Fits] at *
    obtain ⟨bp, b₀, slack, hv, hfr, hrep, hsi, hio⟩ := h
    first
    | exact (by decide : 16 < 2 ^ 11).trans_le hv.mp_valid.arith_bounds.1
    | exact (bpRunTopCleanProg_spec hmem hv hfr hrep hsi hio).1

/-! ## Section 5: Deamortized Append (`bpAppendProg`) and Pop-Back (`bpPopBktBackProg`) -/

/-- Append `(q, v)` to bucket `b` in `L` and run `16` bucket rebalance ticks (`cost ≤ 5237`). -/
def bpAppendProg : BlockPoolSysLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (b, qv)) => do
    let nSide ← readNSideProg L.mp
    slotIoAppendProg (L.io, (nSide, qv))
    rawPostAppendMetaProg (L.mp, b)
    bpRunBktTicksProg (L, b)

/-- Word-RAM safety precondition for `bpAppendProg`. -/
@[expose] def BpAppendPre (w : ℕ) : BlockPoolSysLayout × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (L, (b, (q, v))), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧
      L.StateInv bp 0 s.mem ∧ L.io.AppendCap s.mem bp.nSide ∧
      b < L.mp.M ∧ bp.bktCount b < L.mp.maxSlabs * L.mp.K ∧
      bp.nSide + 1 < L.mp.maxBlks * L.mp.K ∧ Fits w (bp.nSide + 1) ∧
      q < 2 ^ L.io.pgL.qBits ∧ v < 2 ^ L.io.pgL.vBits

/-- `FramedTriple` for `bpAppendProg` (`cost ≤ 5237`, frame `L.OwnsAddr`). -/
theorem bpAppendProg_framedTriple {w b q v : ℕ} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hinv : L.StateInv bp 0 s₀.mem)
    (hcap_io : L.io.AppendCap s₀.mem bp.nSide) (hb : b < L.mp.M)
    (hcap_bkt : bp.bktCount b < L.mp.maxSlabs * L.mp.K)
    (hn_max : bp.nSide + 1 < L.mp.maxBlks * L.mp.K) (hn_fit : Fits w (bp.nSide + 1))
    (hq : q < 2 ^ L.io.pgL.qBits) (hv_lt : v < 2 ^ L.io.pgL.vBits) :
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (bpAppendProg (L, (b, (q, v)))) 5237 L.OwnsAddr fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      L.StateInv (bp.stepAppend b).1 slack' t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem ∧
      L.bpPairAt (bp.stepAppend b).1 t.mem b (bp.bktCount b) = (q, v) ∧
      (∀ b' < L.mp.M, ∀ loc' < bp.bktCount b',
        L.bpPairAt (bp.stepAppend b).1 t.mem b' loc' = L.bpPairAt bp s₀.mem b' loc') ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem =
          ((extractPageUnperm L.io.pgL s₀.mem).appendSlot L.io.side).1 ∧
        (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
          (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
        (extractPagePair L.io.pgL t.mem).totalItems =
          (extractPagePair L.io.pgL s₀.mem).totalItems + 1 ∧
        ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have hrns := hinv.1.hdr_nSide ▸ readNSideProg_framedTriple (w := w) (L := L.mp) (by omega)
  obtain ⟨_, s₁, _, _, hap_eq, hm₁, _, hwt₁, ft₁, hio₁, harr₁, hpart₁⟩ :=
    (hv.io_valid.hwEq ▸ slotIoAppendProg_framedTriple (hv.io_valid.hwEq ▸ hwf)
      (hv.io_valid.hwEq ▸ hv.io_valid) hfr.2 hinv.2.2 hcap_io hq hv_lt).exists_eq
  obtain ⟨hrep₁, hbmo₁⟩ := io_preserves_meta hv hfr.1 hm₁ hinv.2.1.core hinv.1
  have hfr₁ : L.inFrontier s₁.frontier := ft₁ ▸ hfr
  have hcb_raw : bp.bktCount b < bp.maxSlabs * bp.K :=
    hinv.1.maxSlabs_eq ▸ hinv.1.K_eq ▸ hcap_bkt
  obtain ⟨_, s₂, _, _, hrpa_eq, hm₂, hwt₂, ft₂, hrep₂, hbmo₂⟩ :=
    (rawPostAppendMetaProg_framedTriple hwt₁ hv.mp_valid hfr₁.1 hrep₁ hinv.2.1 hb
      hcap_bkt hn_max hn_fit).exists_eq
  obtain ⟨hio₂, harr₂, hpart₂⟩ := meta_preserves_io hv hfr₁.2 hm₂ hio₁
  obtain ⟨hsi_rpa, _, _, _, hn_rpa, _, _, _, _⟩ :=
    hinv.2.1.rawPostAppend_spec (hinv.1.M_eq ▸ hb) hcb_raw
  have hloop := (bpRunBktTicksProg_spec hwt₂ hv (ft₂ ▸ hfr₁) hrep₂ hsi_rpa hb (hn_rpa ▸ hio₂)).2
  have hsp_end := hinv.2.1.stepAppend_spec.{0} (hinv.1.M_eq ▸ hb) hcb_raw
  rw [BlockPoolState.stepAppend_eq] at hsp_end ⊢
  rcases hbt_res : BlockPoolState.runBktTicks b 16 (bp.rawPostAppend b) with ⟨bp_end, sw_end⟩
  rw [hbt_res] at hloop hsp_end
  dsimp only at hloop hsp_end ⊢
  obtain ⟨hbal_end, hM_end, _, _, hn_end, hbc_b, hbc_ne, _, _, harr_end⟩ := hsp_end
  unfold bpAppendProg
  dsimp only
  refine call_eq_le _ hrns (Set.empty_subset _) (c₂ := 5236) (by omega) ?_
  refine call_eq_le _ hap_eq Set.subset_union_right (c₂ := 3836) (by omega) ?_
  refine call_eq_le _ hrpa_eq Set.subset_union_left (c₂ := 3776) (by omega) ?_
  refine hloop.mono le_rfl fun _ t ⟨hwt, ft, hrep₃, _, _, hio₃, hbmo₃, harr₃, hpart₃⟩ => ?_
  have hpair : ∀ i < bp.nSide + 1, slotIoPairAt L.io s₂.mem i =
      if i = bp.nSide then (q, v) else slotIoPairAt L.io s₀.mem i :=
    fun i hi => (harr₂ i hi).trans (harr₁ i hi)
  refine ⟨hwt, ft.trans (ft₂.trans ft₁),
    ⟨hrep₃, hbal_end, hn_end.symm ▸ hn_rpa ▸ hio₃⟩,
    hbmo₁.trans (hbmo₂.trans hbmo₃), by
      have htp_lt := hbal_end.core.toPhys_lt (hM_end ▸ hinv.1.M_eq ▸ hb)
        (hbc_b.symm ▸ Nat.lt_add_one (bp.bktCount b))
      rw [BlockPoolSysLayout.bpPairAt, harr₃ _ (hn_rpa ▸ hn_end ▸ htp_lt),
        (harr_end (slotIoPairAt L.io s₂.mem)).1, hpair _ (Nat.lt_succ_self _), ite_eq_left rfl],
    fun b' hb' loc' hloc' => by
      have hlt_loc : loc' < bp_end.bktCount b' :=
        if hbe : b' = b then hbe ▸ hbc_b.symm ▸ Nat.lt_succ_of_lt (hbe ▸ hloc')
        else (hbc_ne b' hbe) ▸ hloc'
      have htp_lt := hbal_end.core.toPhys_lt (hM_end ▸ hinv.1.M_eq ▸ hb') hlt_loc
      have htp₀_lt := hinv.2.1.core.toPhys_lt (hinv.1.M_eq ▸ hb') hloc'
      simp only [BlockPoolSysLayout.bpPairAt, harr₃ _ (hn_rpa ▸ hn_end ▸ htp_lt),
        (harr_end (slotIoPairAt L.io s₂.mem)).2 b' (hinv.1.M_eq ▸ hb') loc' hloc',
        hpair _ (Nat.lt_succ_of_lt htp₀_lt), ite_eq_right (ne_of_lt htp₀_lt)],
    paged_wrap_op (f := fun u => (u.appendSlot L.io.side).1) id (· + 1)
      (PagedPreserved.refl L _) hpart₁ (hpart₂.trans hpart₃)⟩

private theorem bpAppend_io_post {w q v : ℕ} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s : Memory.State} (hmem : Memory.WellFormed w s) (hv : L.Valid w)
    (hfr : L.inFrontier s.frontier) (hinv : L.StateInv bp 0 s.mem)
    (hcap_io : L.io.AppendCap s.mem bp.nSide) (hq : q < 2 ^ L.io.pgL.qBits)
    (hv_lt : v < 2 ^ L.io.pgL.vBits) :
    let s₁ := (Memory.spec 0).clientState s (slotIoAppendProg (L.io, (bp.nSide, (q, v))))
    let sl :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s.mem).cleanPhase = 0 then 0 else 24
    (Memory.spec 0).clientResult s (readNSideProg L.mp) = bp.nSide ∧
    (Memory.spec 0).clientState s (readNSideProg L.mp) = s ∧
    Memory.WellFormed w s₁ ∧ L.inFrontier s₁.frontier ∧
    BlockPoolRep L.mp bp s₁.mem ∧ L.io.StateInvWithSlack s₁.mem (bp.nSide + 1) sl := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  obtain ⟨_, _, _, hns_res, hns_st⟩ := framedTriple_iff_realization.mp
    (hinv.1.hdr_nSide ▸ readNSideProg_framedTriple (w := w) (s₀ := s) (L := L.mp) (by omega))
  have hap_ft := hv.io_valid.hwEq ▸ slotIoAppendProg_framedTriple (hv.io_valid.hwEq ▸ hmem)
    (hv.io_valid.hwEq ▸ hv.io_valid) hfr.2 hinv.2.2 hcap_io hq hv_lt
  obtain ⟨_, _, hap_hm, _, hap_wf, hap_fr, hap_io, _⟩ := framedTriple_iff_realization.mp hap_ft
  exact ⟨hns_res, hns_st, hap_wf, hap_fr ▸ hfr,
    (io_preserves_meta hv hfr.1 hap_hm hinv.2.1.core hinv.1).1, hap_io⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `bpAppendProg`. -/
theorem realizesBounded_bpAppend :
    RealizesBounded .exact bpAppendProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit)) BpAppendPre (fun _ _ => 0) := by
  realize [realizesBounded_readNSide, realizesBounded_slotIoAppend,
    realizesBounded_rawPostAppendMeta, realizesBounded_bpRunBktTicks] cases ⟨L, b, q, v⟩
  all_goals
    obtain ⟨bp, hv, hfr, hinv, hcap_io, hb, hcap_bkt, hn_max, hn_fit, hq, hv_lt⟩ := h
    obtain ⟨hns_res, hns_st, hap_wf, hfr₁, hrep₁, hap_io⟩ :=
      bpAppend_io_post hmem hv hfr hinv hcap_io hq hv_lt
    try rw [hns_res]
    try rw [hns_st]
  · exact hv.io_valid
  · exact hfr.2
  · exact ⟨bp, hv.mp_valid, hfr₁.1, hrep₁, hinv.2.1, hb, hn_max, hn_fit⟩
  · have hrpa_ft := rawPostAppendMetaProg_framedTriple hap_wf hv.mp_valid hfr₁.1 hrep₁ hinv.2.1 hb
      hcap_bkt hn_max hn_fit
    obtain ⟨_, _, hrpa_hm, _, hrpa_fr, hrpa_rep, _⟩ := framedTriple_iff_realization.mp hrpa_ft
    obtain ⟨hsi_rpa, _, _, _, hn_rpa, _⟩ := hinv.2.1.rawPostAppend_spec (hinv.1.M_eq ▸ hb)
      (hinv.1.maxSlabs_eq ▸ hinv.1.K_eq ▸ hcap_bkt)
    exact ⟨bp.rawPostAppend b, _, hv, hrpa_fr ▸ hfr₁, hrpa_rep, hsi_rpa, hb,
      hn_rpa ▸ (meta_preserves_io hv hfr₁.2 hrpa_hm hap_io).1⟩

/-- Auxiliary 4-step prefix of `bpPopBktBackProg`: `prepPopBktBack`, optional swap,
`slotIoPopBack`, and `commitPopBktBack` (`cost ≤ 1568`). -/
private def bpPopBktBackPrefixProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let osw ← prepPopBktBackMetaProg (L.mp, b)
    bpExecOptSwapProg (L.io, osw)
    slotIoPopBackProg L.io
    commitPopBktBackMetaProg (L.mp, b)

/-- Pop the back of bucket `b` in `L` and run `16` bucket rebalance ticks plus `16`
top-boundary cleaning ticks (`cost ≤ 8208`). -/
def bpPopBktBackProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    bpPopBktBackPrefixProg (L, b)
    bpRunBktTicksProg (L, b)
    bpRunTopCleanProg L

/-- Word-RAM safety precondition for `bpPopBktBackProg`. -/
@[expose] def BpPopBktBackPre (w : ℕ) : BlockPoolSysLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧
      L.StateInv bp 0 s.mem ∧ b < L.mp.M ∧ 0 < bp.bktCount b

private theorem bpPopBktBackPrefix_spec {w b : ℕ} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hinv : L.StateInv bp 0 s₀.mem)
    (hb : b < L.mp.M) (hcnt : 0 < bp.bktCount b) :
    let bp₁ := (bp.prepPopBktBack b).1
    let osw := (bp.prepPopBktBack b).2
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (bpPopBktBackPrefixProg (L, b)) 1568 L.OwnsAddr fun _ s₄ =>
      Memory.WellFormed w s₄ ∧ s₄.frontier = s₀.frontier ∧
      BlockPoolRep L.mp (bp₁.commitPopBktBack b) s₄.mem ∧
      (bp₁.commitPopBktBack b).StepInv b 16 ∧
      (bp₁.commitPopBktBack b).nSide = bp.nSide - 1 ∧
      L.io.StateInvWithSlack s₄.mem (bp.nSide - 1) slack' ∧
      L.BktMetaOtherFrame s₀.mem s₄.mem ∧
      (∀ idx < bp.nSide - 1,
        slotIoPairAt L.io s₄.mem idx = applySwaps osw.toList (slotIoPairAt L.io s₀.mem) idx) ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL s₄.mem =
          ((extractPageUnperm L.io.pgL s₀.mem).popBackSlot L.io.side).1 ∧
        (extractPagePair L.io.pgL s₄.mem).virtLen L.io.partner.side =
          (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
        (extractPagePair L.io.pgL s₄.mem).totalItems + 1 =
          (extractPagePair L.io.pgL s₀.mem).totalItems ∧
        ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner s₄.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set bp₁ := (bp.prepPopBktBack b).1
  set osw := (bp.prepPopBktBack b).2
  set slack' :=
    if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
  have hpp_pure := hinv.2.1.prepPopBktBack_spec.{0} (hinv.1.M_eq ▸ hb) hcnt
  dsimp only at hpp_pure
  obtain ⟨hbal₁, hM₁, _, _, hn₁, hbc₁, hn_pos, htp_end, hsw_lt, _⟩ := hpp_pure
  have hpp := prepPopBktBackMetaProg_framedTriple hv.mp_valid hwf hfr.1 hinv.1 hinv.2.1 hb hcnt
  obtain ⟨_, s₁, _, _, hpp_eq, hm₁, hw_osw, ft₁, hwt₁, hrep₁, hbmo₁⟩ := hpp.exists_eq
  subst hw_osw
  obtain ⟨hio₁, harr₁, hpart₁⟩ := meta_preserves_io hv hfr.2 hm₁ hinv.2.2
  have hfr₁ : L.inFrontier s₁.frontier := ft₁ ▸ hfr
  have hsw := bpExecOptSwapProg_framedTriple hwt₁ hv hfr₁ hrep₁ hbal₁.core hio₁ hsw_lt
  obtain ⟨_, s₂, _, _, hsw_eq, hm₂, hwt₂, ft₂, hrep₂, hio₂, hbmo₂, harr₂, hpart₂⟩ := hsw.exists_eq
  have hfr₂ : L.inFrontier s₂.frontier := ft₂ ▸ hfr₁
  have hpb := hv.io_valid.hwEq ▸ slotIoPopBackProg_framedTriple (hv.io_valid.hwEq ▸ hwt₂)
    (hv.io_valid.hwEq ▸ hv.io_valid) hfr₂.2 hio₂ hn_pos
  obtain ⟨_, s₃, _, _, hpb_eq, hm₃, _, hwt₃, ft₃, hio₃_raw, harr₃, hpart₃⟩ := hpb.exists_eq
  have hslack_eq : (if L.io.usePaged = 0 ∨
      (extractPageUnperm L.io.pgL s₂.mem).cleanPhase = 0 then 0 else 24) = slack' := by
    by_cases h0 : L.io.usePaged = 0
    · simp only [slack', h0, true_or, ↓reduceIte]
    · simp only [slack', (hpart₁.trans hpart₂ h0).1]
  have hio₃ : L.io.StateInvWithSlack s₃.mem (bp.nSide - 1) slack' := hslack_eq ▸ hio₃_raw
  obtain ⟨hrep₃, hbmo₃⟩ := io_preserves_meta hv hfr₂.1 hm₃ hbal₁.core hrep₂
  have hfr₃ : L.inFrontier s₃.frontier := ft₃ ▸ hfr₂
  have htp_end₁ : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1 := by rwa [hbc₁ b, hn₁]
  have hcp := commitPopBktBackMetaProg_framedTriple hv.mp_valid hwt₃ hfr₃.1 hrep₃ hbal₁ hb
    (hbc₁ b ▸ hcnt)
  obtain ⟨hsi₄, _, _, _, hn_cp, _, _, _, _⟩ :=
    hbal₁.commitPopBktBack_spec (hM₁.symm ▸ hinv.1.M_eq ▸ hb) (hbc₁ b ▸ hcnt) htp_end₁
  unfold bpPopBktBackPrefixProg
  dsimp only
  refine call_eq_le _ hpp_eq Set.subset_union_left (c₂ := 1512) (by omega) ?_
  refine call_eq_le _ hsw_eq Set.subset_union_right (c₂ := 1432) (by omega) ?_
  refine call_eq_le _ hpb_eq Set.subset_union_right (c₂ := 32) (by omega) ?_
  refine hcp.weaken Set.subset_union_left
    fun _ s₄ ⟨_, ft₄, hwt₄, hrep₄, hbmo₄⟩ hm₄ => ?_
  obtain ⟨hio₄, harr₄, hpart₄⟩ := meta_preserves_io hv hfr₃.2 hm₄ hio₃
  refine ⟨hwt₄, ft₄.trans (ft₃.trans (ft₂.trans ft₁)), hrep₄, hsi₄, hn_cp.trans (hn₁ ▸ rfl),
    hio₄, hbmo₁.trans (hbmo₂.trans (hbmo₃.trans hbmo₄)), fun idx hidx => ?_,
    paged_wrap_op (f := fun u => (u.popBackSlot L.io.side).1) (· + 1) id
      (hpart₁.trans hpart₂) hpart₃ hpart₄⟩
  rw [harr₄ idx hidx, harr₃ idx hidx, harr₂ idx (hidx.trans_le (Nat.sub_le _ 1))]
  exact applySwaps_eqOn harr₁ (fun sw hsw => hsw_lt sw (Option.mem_toList.mp hsw))
    (hidx.trans_le (Nat.sub_le _ 1))

private theorem bpPopBktBack_swap_post {w b : ℕ} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s : Memory.State} (hmem : Memory.WellFormed w s) (hv : L.Valid w)
    (hfr : L.inFrontier s.frontier) (hinv : L.StateInv bp 0 s.mem)
    (hb : b < L.mp.M) (hcnt : 0 < bp.bktCount b) :
    let bp₁ := (bp.prepPopBktBack b).1
    let osw := (bp.prepPopBktBack b).2
    let s₁ := (Memory.spec w).clientState s (prepPopBktBackMetaProg (L.mp, b))
    let s₂ := (Memory.spec w).clientState s₁ (bpExecOptSwapProg (L.io, encOptSwap osw))
    bp₁.Balanced ∧ (∀ i, bp₁.bktCount i = bp.bktCount i) ∧
    0 < bp.nSide ∧
    (Memory.spec w).clientResult s (prepPopBktBackMetaProg (L.mp, b)) = encOptSwap osw ∧
    Memory.WellFormed w s₂ ∧ L.inFrontier s₂.frontier ∧
    BlockPoolRep L.mp bp₁ s₂.mem ∧ L.io.StateInvWithSlack s₂.mem bp.nSide 0 := by
  obtain ⟨hbal₁, _, _, _, _, hbc₁, hn_pos, _, hsw_lt, _⟩ :=
    hinv.2.1.prepPopBktBack_spec.{0} (hinv.1.M_eq ▸ hb) hcnt
  have hpp := prepPopBktBackMetaProg_framedTriple hv.mp_valid hmem hfr.1 hinv.1 hinv.2.1 hb hcnt
  obtain ⟨hpp_res, hpp_fr, hpp_wf, hpp_rep, _⟩ := hpp.post
  have hsw := bpExecOptSwapProg_framedTriple hpp_wf hv (hpp_fr ▸ hfr) hpp_rep hbal₁.core
    (meta_preserves_io hv hfr.2 hpp.modifies hinv.2.2).1 hsw_lt
  obtain ⟨hsw_wf, hsw_fr, hsw_rep, hsw_io, _⟩ := hsw.post
  exact ⟨hbal₁, hbc₁, hn_pos, hpp_res, hsw_wf, hsw_fr ▸ hpp_fr ▸ hfr, hsw_rep, hsw_io⟩

private theorem realizesBounded_bpPopBktBackPrefix :
    RealizesBounded .exact bpPopBktBackPrefixProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      BpPopBktBackPre (fun _ _ => 0) := by
  realize [realizesBounded_prepPopBktBackMeta, realizesBounded_bpExecOptSwap,
    realizesBounded_slotIoPopBack, realizesBounded_commitPopBktBackMeta] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hv, hfr, hinv, hb, hcnt⟩ := h
  · exact ⟨bp, hv.mp_valid, hfr.1, hinv.1, hinv.2.1, hb, hcnt⟩
  · exact hv.io_valid
  · rw [← clientState_width w]
    exact (prepPopBktBackMetaProg_framedTriple hv.mp_valid hmem hfr.1 hinv.1
      hinv.2.1 hb hcnt).post.2.1 ▸ hfr.2
  · simp only [← clientState_width w, ← clientResult_width w]
    obtain ⟨_, _, _, hpp_res, _, hfr₂, _, _⟩ :=
      bpPopBktBack_swap_post hmem hv hfr hinv hb hcnt
    rw [hpp_res]
    exact hfr₂.2
  · simp only [← clientState_width w, ← clientResult_width w]
    obtain ⟨hbal₁, hbc₁, hn_pos, hpp_res, hsw_wf, hfr₂, hsw_rep, hsw_io⟩ :=
      bpPopBktBack_swap_post hmem hv hfr hinv hb hcnt
    rw [hpp_res]
    have hpb := hv.io_valid.hwEq ▸ slotIoPopBackProg_framedTriple (hv.io_valid.hwEq ▸ hsw_wf)
      (hv.io_valid.hwEq ▸ hv.io_valid) (hv.io_valid.hwEq ▸ hfr₂.2) (hv.io_valid.hwEq ▸ hsw_io)
      hn_pos
    exact ⟨(bp.prepPopBktBack b).1, hv.mp_valid, hpb.post.2.2.1 ▸ hfr₂.1,
      (io_preserves_meta hv hfr₂.1 hpb.modifies hbal₁.core hsw_rep).1,
      hbal₁, hb, hbc₁ b ▸ hcnt⟩

/-- `FramedTriple` for `bpPopBktBackProg` (`cost ≤ 8208`, frame `L.OwnsAddr`). -/
theorem bpPopBktBackProg_framedTriple {w b : ℕ} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hinv : L.StateInv bp 0 s₀.mem)
    (hb : b < L.mp.M) (hcnt : 0 < bp.bktCount b) :
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (bpPopBktBackProg (L, b)) 8208 L.OwnsAddr fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      L.StateInv (bp.stepPopBack b).1 slack' t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem ∧
      (∀ b' < L.mp.M, ∀ loc' < (bp.stepPopBack b).1.bktCount b',
        L.bpPairAt (bp.stepPopBack b).1 t.mem b' loc' = L.bpPairAt bp s₀.mem b' loc') ∧
      (L.io.usePaged ≠ 0 →
        extractPageUnperm L.io.pgL t.mem =
          ((extractPageUnperm L.io.pgL s₀.mem).popBackSlot L.io.side).1 ∧
        (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
          (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
        (extractPagePair L.io.pgL t.mem).totalItems + 1 =
          (extractPagePair L.io.pgL s₀.mem).totalItems ∧
        ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  rw [BlockPoolState.stepPopBack_eq]
  rcases hpp_res : bp.prepPopBktBack b with ⟨bp₁', osw'⟩
  rcases hbt_res : BlockPoolState.runBktTicks b 16 (bp₁'.commitPopBktBack b) with ⟨bp_bt, sw_bt⟩
  rcases htc_res : BlockPoolState.runTopCleanTicks 16 bp_bt with ⟨bp_tc, sw_tc⟩
  have hpre := bpPopBktBackPrefix_spec hwf hv hfr hinv hb hcnt
  rw [hpp_res] at hpre
  obtain ⟨_, s₄, _, _, hpre_eq, _, hwt₄, ft₄, hrep₄, hsi₄, hn₄, hio₄, hbmo₄, harr₄, hpart₄⟩ :=
    hpre.exists_eq
  have hfr₄ : L.inFrontier s₄.frontier := ft₄ ▸ hfr
  have hbt := (bpRunBktTicksProg_spec hwt₄ hv hfr₄ hrep₄ hsi₄ hb (hn₄ ▸ hio₄)).2
  rw [hbt_res] at hbt
  obtain ⟨_, s₅, _, _, hbt_eq, _, hwt₅, ft₅, hrep₅, hsi₅, hn₅, hio₅, hbmo₅, harr₅, hpart₅⟩ :=
    hbt.exists_eq
  have htc := (bpRunTopCleanProg_spec hwt₅ hv (ft₅ ▸ hfr₄) hrep₅ hsi₅ (hn₅ ▸ hio₅)).2
  rw [htc_res] at htc
  have hsp_end := hinv.2.1.stepPopBack_spec.{0} (hinv.1.M_eq ▸ hb) hcnt
  simp only [BlockPoolState.stepPopBack_eq, hpp_res, hbt_res, htc_res] at hsp_end ⊢
  obtain ⟨hbal_end, hM_end, _, _, _, hn_end, _, _, _, _, harr_end⟩ := hsp_end
  have hsw₁ := (hbt_res ▸ hsi₄.runBktTicks_spec.{0} 16 (hrep₄.M_eq ▸ hb)).2.2.2.2.2.2.2.2.1
  have hsw₂ := (htc_res ▸ hsi₅.runTopCleanTicks_spec.{0} 16).2.2.2.2.2.2.2.2.1
  unfold bpPopBktBackProg
  dsimp only
  refine call_eq_le _ hpre_eq Set.Subset.rfl (c₂ := 6640) (by omega) ?_
  refine call_eq_le _ hbt_eq Set.Subset.rfl (c₂ := 2864) (by omega) ?_
  refine htc.mono le_rfl
    fun _ t ⟨hwt, ft, hrep₆, _, hn₆, hio₆, hbmo₆, harr₆, hpart₆⟩ => ?_
  refine ⟨hwt, ft.trans (ft₅.trans ft₄),
    ⟨hrep₆, hbal_end, hn_end.symm ▸ hn₄ ▸ hn₅ ▸ hio₆⟩,
    hbmo₄.trans (hbmo₅.trans hbmo₆), fun b' hb' loc' hloc' => ?_,
    paged_wrap_op (f := fun u => (u.popBackSlot L.io.side).1) (· + 1) id
      (PagedPreserved.refl L _) hpart₄ (hpart₅.trans hpart₆)⟩
  have hidx₆ : bp_tc.toPhys b' loc' < bp_bt.nSide :=
    hn₆ ▸ hbal_end.core.toPhys_lt (hM_end ▸ hinv.1.M_eq ▸ hb') hloc'
  unfold BlockPoolSysLayout.bpPairAt
  rw [harr₆ _ hidx₆, applySwaps_eqOn (fun j hj => harr₅ j (hn₅ ▸ hj)) hsw₂ hidx₆,
    ← applySwaps_append,
    applySwaps_eqOn (fun j hj => harr₄ j (hn₄ ▸ hj))
      (fun sw hsw => (List.mem_append.mp hsw).elim (fun h => hsw₁ sw h) (fun h => hn₅ ▸ hsw₂ sw h))
      (hn₅ ▸ hidx₆),
    ← applySwaps_append, ← List.append_assoc]
  exact (harr_end (slotIoPairAt L.io s₀.mem)).2 b' (hinv.1.M_eq ▸ hb') loc' hloc'

/-- Parameter-free `RealizesBounded .exact` certificate for `bpPopBktBackProg`. -/
theorem realizesBounded_bpPopBktBack :
    RealizesBounded .exact bpPopBktBackProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      BpPopBktBackPre (fun _ _ => 0) := by
  realize [realizesBounded_bpPopBktBackPrefix, realizesBounded_bpRunBktTicks,
    realizesBounded_bpRunTopClean] cases ⟨L, b⟩
  all_goals
    simp only [← clientState_width w]
    obtain ⟨bp, hv, hfr, hinv, hb, hcnt⟩ := h
    obtain ⟨hpre_wf, hpre_fr, hpre_rep, hpre_si, hpre_ns, hpre_io, _⟩ :=
      (bpPopBktBackPrefix_spec hmem hv hfr hinv hb hcnt).post
    first
    | exact ⟨_, _, hv, hpre_fr ▸ hfr, hpre_rep, hpre_si, hb, hpre_ns.symm ▸ hpre_io⟩
    | (obtain ⟨_, hbt_fr, hbt_rep, hbt_si, hbt_ns, hbt_io, _⟩ :=
         (bpRunBktTicksProg_spec hpre_wf hv (hpre_fr ▸ hfr) hpre_rep hpre_si hb
           (hpre_ns.symm ▸ hpre_io)).2.post
       exact ⟨_, b, _, hv, hbt_fr ▸ hpre_fr ▸ hfr, hbt_rep, hbt_si, hbt_ns.symm ▸ hbt_io⟩)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
