/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochAccessProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Large-Epoch Block-Pool Operations (`LargeEpochBpOpsProg`)

Intermediate Word-RAM realization building block toward `#5356`
([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) stacked atop `LargeEpochAccessProg`.
Wraps the `pBase`-addressed `BlockPool` operations (`fastBpInitProg`, `fastBpOwnerOfZeroProg`,
`fastReadBktCntProg`, `fastBpWriteAtProg`, `fastBpAppendProg`, and `fastBpPopBktBackProg`) with
named `word_enc_structure` inputs, `Memory.FramedTriple` specs preserving `FastLayoutReady`,
and parameter-free `RealizesBounded .exact` certificates (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBpWriteAtArgs`,
  `FastBpAppendArgs`: word-encoded argument records for `fastBpWriteAtProg` and `fastBpAppendProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpInitProg`: `O(1)`
  zeroed-region block-pool metadata initializer (`cost ≤ 2`, `S = {fl.metaBase + 12}`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpOwnerOfZeroProg`,
  `FastBpOwnerOfZeroPre`: `O(1)` read-only `ownerOf 0` lookup via `pBase` (`S = ∅`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastReadBktCntProg`,
  `FastReadBktCntPre`: `O(1)` read-only bucket count lookup via `pBase` (`S = ∅`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpWriteAtProg`,
  `FastBpWriteAtPre`: bucket-indexed `(q, v)` overwrite via `pBase` (`S = fl.io.ownedSet`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpAppendProg`,
  `FastBpAppendPre`: amortized bucket append via `pBase` (`S = fl.sysL.OwnsAddr`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpPopBktBackProg`,
  `FastBpPopBktBackPre`: bucket pop-back via `pBase` (`S = fl.sysL.OwnsAddr`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpInitProg_framedTriple`,
  `fastBpInitProg_zeroed_stateInv`, `realizesBounded_fastBpInit`: exact `Memory.FramedTriple`,
  zeroed-region `StateInv` initialization bridge, and `RealizesBounded .exact` certificate for
  `fastBpInitProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpOwnerOfZeroProg_framedTriple`,
  `realizesBounded_fastBpOwnerOfZero`: exact `Memory.FramedTriple` (`S = ∅`) and
  `RealizesBounded .exact` certificate for `fastBpOwnerOfZeroProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastReadBktCntProg_framedTriple`,
  `realizesBounded_fastReadBktCnt`: exact `Memory.FramedTriple` (`S = ∅`) and
  `RealizesBounded .exact` certificate for `fastReadBktCntProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpWriteAtProg_framedTriple`,
  `realizesBounded_fastBpWriteAt`: exact `Memory.FramedTriple` (`S = fl.io.ownedSet`) and
  `RealizesBounded .exact` certificate for `fastBpWriteAtProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpAppendProg_framedTriple`,
  `realizesBounded_fastBpAppend`: exact `Memory.FramedTriple` (`S = fl.sysL.OwnsAddr`) and
  `RealizesBounded .exact` certificate for `fastBpAppendProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpPopBktBackProg_framedTriple`,
  `realizesBounded_fastBpPopBktBack`: exact `Memory.FramedTriple` (`S = fl.sysL.OwnsAddr`) and
  `RealizesBounded .exact` certificate for `fastBpPopBktBackProg`.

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
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-! ## Section 1: Argument Records and Shared Bounds Helpers -/

/-- Argument record for `fastBpWriteAtProg` (`pBase`, bucket `b`, slot `loc`, `(q, v)`). -/
structure FastBpWriteAtArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Intra-bucket virtual slot index `loc < bp.bktCount b`. -/
  loc : ℕ
  /-- Quotient value `q < 2 ^ qBits`. -/
  q : ℕ
  /-- Payload value `v < 2 ^ vBits`. -/
  v : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `FastBpWriteAtArgs`. -/
word_enc_structure encFastBpWriteAtArgs : FastBpWriteAtArgs where
  pBase : wordWords, b : wordWords, loc : wordWords, q : wordWords, v : wordWords

instance : WordEncoding FastBpWriteAtArgs := ⟨5, encFastBpWriteAtArgs⟩

/-- Argument record for `fastBpAppendProg` (`pBase`, bucket `b`, `(q, v)`). -/
structure FastBpAppendArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Quotient value `q < 2 ^ qBits`. -/
  q : ℕ
  /-- Payload value `v < 2 ^ vBits`. -/
  v : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FastBpAppendArgs`. -/
word_enc_structure encFastBpAppendArgs : FastBpAppendArgs where
  pBase : wordWords, b : wordWords, q : wordWords, v : wordWords

instance : WordEncoding FastBpAppendArgs := ⟨4, encFastBpAppendArgs⟩

private theorem append_nside_bounds {fl : FastEpochLayout} {w fr : ℕ} {bp : BlockPoolState}
    {s : Memory.State} (hv : fl.Valid w fr) (hinv : fl.sysL.StateInv bp 0 s.mem)
    (hcap : fl.io.AppendCap s.mem bp.nSide) :
    bp.nSide + 1 ≤ fl.N ∧ bp.nSide + 1 < fl.mp.maxBlks * fl.mp.K ∧ Fits w (bp.nSide + 1) := by
  have hle : bp.nSide + 1 ≤ fl.N := by
    rw [← hv.nCap_eq]
    obtain ⟨_, _, hio⟩ := hinv
    dsimp only [FastEpochLayout.sysL, SlotIoLayout.AppendCap,
      SlotIoLayout.StateInvWithSlack] at hcap hio
    split_ifs at hcap hio
    · exact hcap
    · obtain ⟨_, _, _, hvl, _, _⟩ := hio
      dsimp only [extractPageUnperm] at hvl
      rw [← hvl]
      cases fl.io.side <;>
        simp only [Cslib.DataStructure.WordRAM.Resizable.PagePairState.totalItems] at hcap <;>
        omega
  have hK_pos : 0 < fl.mp.K := hv.mp_valid.K_pos
  have hdiv := Nat.lt_div_mul_add hK_pos (a := fl.N)
  dsimp only [FastEpochLayout.mp, epochBpMetaLayout] at hK_pos hdiv
  have hlt_blk : bp.nSide + 1 < fl.mp.maxBlks * fl.mp.K := by
    dsimp only [FastEpochLayout.mp, epochBpMetaLayout]
    stride_omega
  exact ⟨hle, hlt_blk, (hv.fits_U.of_le hv.N_le_U).of_le hle⟩

/-! ## Section 2: `O(1)` Initialization and Read-Only Queries -/

/-- Initialize `BlockPool` metadata on a Phase-1 zeroed region in `O(1)` steps by setting
`metaBase + 12 := 1` (`mp.hdrBase + 2 := 1`, `cost ≤ 2`, `S = {fl.metaBase + 12}`,
`¬ReadsWidth`). -/
def fastBpInitProg (pBase : ℕ) : Memory.Prog Unit := do
  let mb ← Memory.read (pBase + 1)
  Memory.write (mb + 12) 1

/-- `Memory.FramedTriple` for `fastBpInitProg` (`cost ≤ 2`, `S = {fl.metaBase + 12}`),
preserving `Memory.WellFormed` and `FastLayoutReady`. -/
theorem fastBpInitProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) :
    Memory.FramedTriple w s₀ (fastBpInitProg fl.pBase) 2 {fl.metaBase + 12} fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
      t.mem = Function.update s₀.mem (fl.metaBase + 12) 1 := by
  have hv := hr.1
  have h1_eq : s₀.mem (fl.pBase + 1) = fl.metaBase := by
    obtain ⟨_, hpt, _⟩ := hr
    exact hpt 1 (by decide)
  have h12 : fl.metaBase + 12 < s₀.frontier := by
    have hm := (meta_add_le_frontier hv (by omega : 13 ≤ 36)).1
    omega
  have hp_lt : fl.pBase + 1 < s₀.frontier := lt_of_lt_of_le (by omega)
    (hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier))
  have h1_fit : Fits w 1 := hv.fits_of_lt_2048 (by decide)
  have hbase : Memory.FramedTriple w s₀ (fastBpInitProg fl.pBase) 2 {fl.metaBase + 12} fun _ t =>
      t.frontier = s₀.frontier ∧ t.mem = Function.update s₀.mem (fl.metaBase + 12) 1 := by
    unfold fastBpInitProg
    framed_triple [h1_eq]
  refine Memory.Triple.mono (hbase.wellFormed hwf) le_rfl
    fun _ t ⟨hm, ⟨ft, hmem⟩, hwt⟩ =>
      ⟨hm, hwt, ft, FastLayoutReady.of_modifies hr ft (fun a ha => by
        rw [Set.mem_singleton_iff.mp ha]
        exact Or.inl ⟨by omega, by omega⟩) hm, hmem⟩

/-- Zeroed-region `StateInv` postcondition bridge after `fastBpInitProg`. -/
theorem fastBpInitProg_zeroed_stateInv {fl : FastEpochLayout} {w slack : ℕ} {s₀ t : Memory.State}
    (hv : fl.Valid w s₀.frontier)
    (hzero : ∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → s₀.mem a = 0)
    (hio : fl.io.StateInvWithSlack s₀.mem 0 slack)
    (ht : t.mem = Function.update s₀.mem (fl.metaBase + 12) 1) :
    t.mem (fl.mp.hdrBase + 2) = 1 ∧
    (∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → t.mem a = 0) ∧
    fl.sysL.StateInv (BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs) slack t.mem := by
  have hhdr : fl.mp.hdrBase + 2 = fl.metaBase + 12 := rfl
  have h2 : t.mem (fl.mp.hdrBase + 2) = 1 := by
    rw [ht, hhdr, Function.update_self]
  have hz : ∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → t.mem a = 0 := fun a ha hne => by
    rw [ht, Function.update_of_ne (hhdr ▸ hne)]
    exact hzero a ha hne
  have hrep := BlockPoolRep.of_zero hv.mp_valid hz h2
  have hbal := BlockPoolState.empty_balanced (maxSlabs := fl.mp.maxSlabs)
    hv.mp_valid.hM hv.mp_valid.hK
  have hio' := (fl.io.congr_of_outside (mem₂ := t.mem) (hv.io_valid.hwEq ▸ hv.io_valid.hw) hio
    fun a ha => by
      rw [ht]
      exact Function.update_of_ne (fun he =>
        hv.disj_fast_io a (Or.inl ⟨by omega, by omega⟩) ha) 1 s₀.mem).1
  exact ⟨h2, hz, ⟨hrep, hbal, hio'⟩⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBpInitProg`. -/
theorem realizesBounded_fastBpInit :
    RealizesBounded .exact fastBpInitProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastProgPre (fun _ _ => 0) := by
  realize
  all_goals
    have hp := h.pBase_bound.2
    obtain ⟨fl, rfl, hv, hpt, _, _⟩ := h
    have ⟨_, h12_fit⟩ := meta_add_le_frontier hv (by omega : 12 ≤ 36)
    first
    | exact hmem.fits_of_lt_frontier (by omega)
    | rw [hpt 1 (by decide)]
      exact h12_fit

/-- Read `bp.ownerOf 0` in `O(1)` time via `pBase` (`cost ≤ 46`, `S = ∅`, `¬ReadsWidth`). -/
def fastBpOwnerOfZeroProg (pBase : ℕ) : Memory.Prog (ℕ × ℕ) := do
  let sys ← loadBlockPoolSysCtxProg pBase
  ownerOfProg (sys.mp, 0)

/-- Word-RAM safety precondition for `fastBpOwnerOfZeroProg`. -/
@[expose] def FastBpOwnerOfZeroPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (bp : BlockPoolState),
    fl.pBase = pBase ∧ FastLayoutReady w fl s ∧
    BlockPoolRep fl.mp bp s.mem ∧ bp.CoreValid ∧ 0 < bp.nSide

/-- Read-only `Memory.FramedTriple` for `fastBpOwnerOfZeroProg` (`cost ≤ 46`, `S = ∅`). -/
theorem fastBpOwnerOfZeroProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {bp : BlockPoolState}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀) (hrep : BlockPoolRep fl.mp bp s₀.mem)
    (hcv : bp.CoreValid) (hpos : 0 < bp.nSide) :
    Memory.FramedTriple w s₀ (fastBpOwnerOfZeroProg fl.pBase) 46 ∅ fun r t =>
      r = bp.ownerOf 0 ∧ t = s₀ := by
  have hv := hr.1
  have hl := loadBlockPoolSysCtxProg_framedTriple hr
  have ho := ownerOfProg_framedTriple hv.mp_valid hv.sys_inFrontier.1 hrep hcv hpos
  unfold fastBpOwnerOfZeroProg
  framed_triple

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBpOwnerOfZeroProg`. -/
theorem realizesBounded_fastBpOwnerOfZero :
    RealizesBounded .exact fastBpOwnerOfZeroProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ × ℕ)) FastBpOwnerOfZeroPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBlockPoolSysCtx
  have ho := realizesBounded_ownerOf
  realize
  all_goals
    obtain ⟨fl, bp, rfl, hr, hrep, hcv, hpos⟩ := h
    have hv := hr.1
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadBlockPoolSysCtxProg_framedTriple hr)
    simp only [StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first | exact ⟨fl, rfl, hr⟩
          | exact ⟨bp, hv.mp_valid, hv.sys_inFrontier.1, hrep, hcv, hpos⟩

/-- Read bucket count `bp.bktCount b` in `O(1)` time via `pBase` (`cost ≤ 30`, `S = ∅`,
`¬ReadsWidth`). -/
def fastReadBktCntProg : ℕ × ℕ → Memory.Prog ℕ
  | (pBase, b) => do
    let sys ← loadBlockPoolSysCtxProg pBase
    readBktCountProg (sys.mp, b)

/-- Word-RAM safety precondition for `fastReadBktCntProg`. -/
@[expose] def FastReadBktCntPre (w : ℕ) : ℕ × ℕ → Memory.State → Prop
  | (pBase, b), s =>
    ∃ (fl : FastEpochLayout) (bp : BlockPoolState),
      fl.pBase = pBase ∧ FastLayoutReady w fl s ∧
      BlockPoolRep fl.mp bp s.mem ∧ bp.CoreValid ∧ b < fl.mp.M

/-- Read-only `Memory.FramedTriple` for `fastReadBktCntProg` (`cost ≤ 30`, `S = ∅`). -/
theorem fastReadBktCntProg_framedTriple {fl : FastEpochLayout} {w b : ℕ} {bp : BlockPoolState}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀) (hrep : BlockPoolRep fl.mp bp s₀.mem)
    (hb : b < fl.mp.M) :
    Memory.FramedTriple w s₀ (fastReadBktCntProg (fl.pBase, b)) 30 ∅ fun r t =>
      r = bp.bktCount b ∧ t = s₀ := by
  have hv := hr.1
  have hl := loadBlockPoolSysCtxProg_framedTriple hr
  have hc := readBktCountProg_framedTriple hv.mp_valid hv.sys_inFrontier.1 hrep hb
  unfold fastReadBktCntProg
  dsimp only
  framed_triple

/-- Parameter-free `RealizesBounded .exact` certificate for `fastReadBktCntProg`. -/
theorem realizesBounded_fastReadBktCnt :
    RealizesBounded .exact fastReadBktCntProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) FastReadBktCntPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBlockPoolSysCtx
  have hc := realizesBounded_readBktCount
  realize
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨fl, bp, rfl, hr, hrep, hcv, hb⟩ := h
    have hv := hr.1
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadBlockPoolSysCtxProg_framedTriple hr)
    simp only [StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first | exact ⟨fl, rfl, hr⟩
          | exact ⟨bp, hv.mp_valid, hv.sys_inFrontier.1, hrep, hcv, hb⟩

/-! ## Section 3: Mutating `BlockPool` Operations (`WriteAt`, `Append`, `PopBktBack`) -/

/-- Overwrite `(q, v)` at bucket `b`, slot `loc` in `BlockPool` via `pBase` (`cost ≤ 62`,
`S = fl.io.ownedSet`, `¬ReadsWidth`). -/
def fastBpWriteAtProg : FastBpWriteAtArgs → Memory.Prog Unit
  | args => do
    let sys ← loadBlockPoolSysCtxProg args.pBase
    bpWriteAtProg (sys, (args.b, (args.loc, (args.q, args.v))))

/-- Word-RAM safety precondition for `fastBpWriteAtProg`. -/
@[expose] def FastBpWriteAtPre (w : ℕ) (args : FastBpWriteAtArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (bp : BlockPoolState),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    BlockPoolRep fl.mp bp s.mem ∧ bp.CoreValid ∧ args.b < fl.mp.M ∧ args.loc < bp.bktCount args.b

/-- `Memory.FramedTriple` for `fastBpWriteAtProg` (`cost ≤ 62`, `S = fl.io.ownedSet`). -/
theorem fastBpWriteAtProg_framedTriple {fl : FastEpochLayout} {w slack : ℕ} {bp : BlockPoolState}
    {args : FastBpWriteAtArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hinv : fl.sysL.StateInv bp slack s₀.mem) (hp : args.pBase = fl.pBase)
    (hb : args.b < fl.mp.M) (hloc : args.loc < bp.bktCount args.b)
    (hq : args.q < 2 ^ fl.io.pgL.qBits) (hv_lt : args.v < 2 ^ fl.io.pgL.vBits) :
    Memory.FramedTriple w s₀ (fastBpWriteAtProg args) 62 fl.io.ownedSet fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
      fl.sysL.StateInv bp slack t.mem ∧ fl.sysL.BktMetaOtherFrame s₀.mem t.mem ∧
      (∀ b' < fl.mp.M, ∀ loc' < bp.bktCount b',
        fl.sysL.bpPairAt bp t.mem b' loc' =
          if b' = args.b ∧ loc' = args.loc then (args.q, args.v)
          else fl.sysL.bpPairAt bp s₀.mem b' loc') ∧
      (fl.io.usePaged ≠ 0 →
        extractPageUnperm fl.io.pgL t.mem = extractPageUnperm fl.io.pgL s₀.mem ∧
        ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
          slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx) := by
  have hv := hr.1
  have hwr := bpWriteAtProg_framedTriple hwf hv.sys_valid hv.sys_inFrontier hinv hb hloc hq hv_lt
  unfold fastBpWriteAtProg
  dsimp only
  rw [hp]
  exact fast_load_call_ready hr (loadBlockPoolSysCtxProg_framedTriple hr)
    (fun sys => bpWriteAtProg (sys, (args.b, (args.loc, (args.q, args.v)))))
    hwr fun _ ha => hv.sys_owns (Or.inr ha)

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBpWriteAtProg`. -/
theorem realizesBounded_fastBpWriteAt :
    RealizesBounded .exact fastBpWriteAtProg (WordEncoding.encode (α := FastBpWriteAtArgs))
      (WordEncoding.encode (α := Unit)) FastBpWriteAtPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBlockPoolSysCtx
  have hwr := realizesBounded_bpWriteAt
  realize
  all_goals
    rcases d with ⟨pBase, b, loc, q, v⟩
    obtain ⟨fl, bp, rfl, hr, hrep, hcv, hb, hloc⟩ := h
    have hv := hr.1
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadBlockPoolSysCtxProg_framedTriple hr)
    simp only [StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first | exact ⟨fl, rfl, hr⟩
          | exact ⟨bp, hv.sys_valid, hv.sys_inFrontier, hrep, hcv, hb, hloc⟩

/-- Append `(q, v)` to bucket `b` in `BlockPool` via `pBase` (`cost ≤ 5263`, `S = fl.sysL.OwnsAddr`,
`¬ReadsWidth`). -/
def fastBpAppendProg : FastBpAppendArgs → Memory.Prog Unit
  | args => do
    let sys ← loadBlockPoolSysCtxProg args.pBase
    bpAppendProg (sys, (args.b, (args.q, args.v)))

/-- Word-RAM safety precondition for `fastBpAppendProg`. -/
@[expose] def FastBpAppendPre (w : ℕ) (args : FastBpAppendArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (bp : BlockPoolState),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    fl.sysL.StateInv bp 0 s.mem ∧ fl.io.AppendCap s.mem bp.nSide ∧
    args.b < fl.mp.M ∧ bp.bktCount args.b < fl.mp.maxSlabs * fl.mp.K ∧
    args.q < 2 ^ fl.io.pgL.qBits ∧ args.v < 2 ^ fl.io.pgL.vBits

/-- `Memory.FramedTriple` for `fastBpAppendProg` (`cost ≤ 5263`, `S = fl.sysL.OwnsAddr`). -/
theorem fastBpAppendProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {bp : BlockPoolState}
    {args : FastBpAppendArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hinv : fl.sysL.StateInv bp 0 s₀.mem) (hcap_io : fl.io.AppendCap s₀.mem bp.nSide)
    (hp : args.pBase = fl.pBase) (hb : args.b < fl.mp.M)
    (hcap_bkt : bp.bktCount args.b < fl.mp.maxSlabs * fl.mp.K)
    (hq : args.q < 2 ^ fl.io.pgL.qBits) (hv_lt : args.v < 2 ^ fl.io.pgL.vBits) :
    let slack' :=
      if fl.io.usePaged = 0 ∨ (extractPageUnperm fl.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fastBpAppendProg args) 5263 fl.sysL.OwnsAddr fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
      fl.sysL.StateInv (bp.stepAppend args.b).1 slack' t.mem ∧
      fl.sysL.BktMetaOtherFrame s₀.mem t.mem ∧
      fl.sysL.bpPairAt (bp.stepAppend args.b).1 t.mem args.b (bp.bktCount args.b) =
        (args.q, args.v) ∧
      (∀ b' < fl.mp.M, ∀ loc' < bp.bktCount b',
        fl.sysL.bpPairAt (bp.stepAppend args.b).1 t.mem b' loc' =
          fl.sysL.bpPairAt bp s₀.mem b' loc') ∧
      (fl.io.usePaged ≠ 0 →
        extractPageUnperm fl.io.pgL t.mem =
          ((extractPageUnperm fl.io.pgL s₀.mem).appendSlot fl.io.side).1 ∧
        (extractPagePair fl.io.pgL t.mem).virtLen fl.io.partner.side =
          (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side ∧
        (extractPagePair fl.io.pgL t.mem).totalItems =
          (extractPagePair fl.io.pgL s₀.mem).totalItems + 1 ∧
        ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
          slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx) := by
  dsimp only
  have hv := hr.1
  obtain ⟨_, hn_max, hn_fit⟩ := append_nside_bounds hv hinv hcap_io
  have hap := bpAppendProg_framedTriple hwf hv.sys_valid hv.sys_inFrontier hinv hcap_io hb
    hcap_bkt hn_max hn_fit hq hv_lt
  unfold fastBpAppendProg
  dsimp only
  rw [hp]
  exact fast_load_call_ready hr (loadBlockPoolSysCtxProg_framedTriple hr)
    (fun sys => bpAppendProg (sys, (args.b, (args.q, args.v))))
    hap fun _ ha => hv.sys_owns ha

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBpAppendProg`. -/
theorem realizesBounded_fastBpAppend :
    RealizesBounded .exact fastBpAppendProg (WordEncoding.encode (α := FastBpAppendArgs))
      (WordEncoding.encode (α := Unit)) FastBpAppendPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBlockPoolSysCtx
  have hap := realizesBounded_bpAppend
  realize
  all_goals
    rcases d with ⟨pBase, b, q, v⟩
    obtain ⟨fl, bp, rfl, hr, hinv, hcap_io, hb, hcap_bkt, hq, hv_lt⟩ := h
    have hv := hr.1
    obtain ⟨_, hn_max, hn_fit⟩ := append_nside_bounds hv hinv hcap_io
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadBlockPoolSysCtxProg_framedTriple hr)
    simp only [StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first | exact ⟨fl, rfl, hr⟩
          | exact ⟨bp, hv.sys_valid, hv.sys_inFrontier, hinv, hcap_io, hb, hcap_bkt,
              hn_max, hn_fit, hq, hv_lt⟩

/-- Pop `(b, bktCount b - 1)` from `BlockPool` via `pBase` (`cost ≤ 8234`, `S = fl.sysL.OwnsAddr`,
`¬ReadsWidth`). -/
def fastBpPopBktBackProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    let sys ← loadBlockPoolSysCtxProg pBase
    bpPopBktBackProg (sys, b)

/-- Word-RAM safety precondition for `fastBpPopBktBackProg`. -/
@[expose] def FastBpPopBktBackPre (w : ℕ) : ℕ × ℕ → Memory.State → Prop
  | (pBase, b), s =>
    ∃ (fl : FastEpochLayout) (bp : BlockPoolState),
      fl.pBase = pBase ∧ FastLayoutReady w fl s ∧
      fl.sysL.StateInv bp 0 s.mem ∧ b < fl.mp.M ∧ 0 < bp.bktCount b

/-- `Memory.FramedTriple` for `fastBpPopBktBackProg` (`cost ≤ 8234`, `S = fl.sysL.OwnsAddr`). -/
theorem fastBpPopBktBackProg_framedTriple {fl : FastEpochLayout} {w b : ℕ} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hinv : fl.sysL.StateInv bp 0 s₀.mem) (hb : b < fl.mp.M) (hcnt : 0 < bp.bktCount b) :
    let slack' :=
      if fl.io.usePaged = 0 ∨ (extractPageUnperm fl.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fastBpPopBktBackProg (fl.pBase, b)) 8234 fl.sysL.OwnsAddr fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
      fl.sysL.StateInv (bp.stepPopBack b).1 slack' t.mem ∧
      fl.sysL.BktMetaOtherFrame s₀.mem t.mem ∧
      (∀ b' < fl.mp.M, ∀ loc' < (bp.stepPopBack b).1.bktCount b',
        fl.sysL.bpPairAt (bp.stepPopBack b).1 t.mem b' loc' =
          fl.sysL.bpPairAt bp s₀.mem b' loc') ∧
      (fl.io.usePaged ≠ 0 →
        extractPageUnperm fl.io.pgL t.mem =
          ((extractPageUnperm fl.io.pgL s₀.mem).popBackSlot fl.io.side).1 ∧
        (extractPagePair fl.io.pgL t.mem).virtLen fl.io.partner.side =
          (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side ∧
        (extractPagePair fl.io.pgL t.mem).totalItems + 1 =
          (extractPagePair fl.io.pgL s₀.mem).totalItems ∧
        ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
          slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx) := by
  dsimp only
  have hv := hr.1
  have hp := bpPopBktBackProg_framedTriple hwf hv.sys_valid hv.sys_inFrontier hinv hb hcnt
  unfold fastBpPopBktBackProg
  dsimp only
  exact fast_load_call_ready hr (loadBlockPoolSysCtxProg_framedTriple hr)
    (fun sys => bpPopBktBackProg (sys, b))
    hp fun _ ha => hv.sys_owns ha

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBpPopBktBackProg`. -/
theorem realizesBounded_fastBpPopBktBack :
    RealizesBounded .exact fastBpPopBktBackProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit)) FastBpPopBktBackPre (fun _ _ => 0) := by
  have hl := realizesBounded_loadBlockPoolSysCtx
  have hp := realizesBounded_bpPopBktBack
  realize
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨fl, bp, rfl, hr, hinv, hb, hcnt⟩ := h
    have hv := hr.1
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadBlockPoolSysCtxProg_framedTriple hr)
    simp only [StateTransitionSpec.clientResult,
      hl_res, hl_st] at *
    first | exact ⟨fl, rfl, hr⟩
          | exact ⟨bp, hv.sys_valid, hv.sys_inFrontier, hinv, hb, hcnt⟩

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witnesses -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp₁ : BlockPoolState) (s₀ : Memory.State),
      Memory.FramedTriple w s₀ (fastBpInitProg fl.pBase) 2 {fl.metaBase + 12} fun _ s₁ =>
        Memory.FramedTriple w s₁ (fastBpAppendProg ⟨fl.pBase, 0, 0, 0⟩) 5263 fl.sysL.OwnsAddr
          fun _ s₂ =>
            fl.sysL.bpPairAt bp₁ s₂.mem 0 0 = (0, 0) ∧
            Memory.FramedTriple w s₂ (fastReadBktCntProg (fl.pBase, 0)) 30 ∅
              (fun c u => u = s₂ ∧ c = 1) ∧
            Memory.FramedTriple w s₂ (fastBpOwnerOfZeroProg fl.pBase) 46 ∅
              (fun ow v => v = s₂ ∧ ow = (0, 0)) := by
  obtain ⟨w, fl, s₀, hp0, _, hup, hwf₀, hr₀, hm64, hio₀⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  have hv₀ := hr₀.1
  have hzero : ∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → s₀.mem a = 0 := fun a ha _ =>
    hm64 a (Nat.not_lt.mp fun hlt => hv₀.not_ownsFast_pBase (hp0 ▸ Nat.zero_le a)
      (hp0 ▸ hlt) (hv₀.sys_owns (Or.inl ha)))
  set bp₀ := BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs
  set bp₁ := (bp₀.stepAppend 0).1
  refine ⟨w, fl, bp₁, s₀,
    (fastBpInitProg_framedTriple hwf₀ hr₀).mono le_rfl fun _ s₁ ⟨hwf₁, _, hr₁, hs₁⟩ => ?_⟩
  have hv₁ := hr₁.1
  obtain ⟨_, _, hinv₁⟩ := fastBpInitProg_zeroed_stateInv hv₀ hzero hio₀ hs₁
  have hcap_io : fl.io.AppendCap s₁.mem bp₀.nSide := by
    simp only [SlotIoLayout.AppendCap, hup, ↓reduceIte, hv₁.nCap_eq, bp₀, BlockPoolState.empty]
    exact (whpThreshold_pos fl.c).trans_le hv₁.thresh_le
  have hcap_bkt : bp₀.bktCount 0 < fl.mp.maxSlabs * fl.mp.K := by
    simp only [bp₀, BlockPoolState.bktCount, BlockPoolState.empty, Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_pos (Nat.mul_pos (by decide)
      (@Nat.pow_pos _ 10 (Nat.lt_of_lt_of_le (by decide) (two_le_slabScale fl.N))))
      hv₁.mp_valid.K_pos
  have hap := fastBpAppendProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0⟩) hwf₁ hr₁ hinv₁
    hcap_io rfl hv₁.mp_valid.hM hcap_bkt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  simp only [hup, true_or, ↓reduceIte] at hap
  obtain ⟨hrep₁, hbal₁, _⟩ := hinv₁
  obtain ⟨_, hM', _, _, hns1, hbc1, _⟩ :=
    hbal₁.stepAppend_spec.{0} (hrep₁.M_eq ▸ hv₁.mp_valid.hM) hcap_bkt
  have hbc₀ : bp₀.bktCount 0 = 0 := by
    simp only [bp₀, BlockPoolState.bktCount, BlockPoolState.empty, Nat.zero_mul, Nat.add_zero]
  have hcnt1 : bp₁.bktCount 0 = 1 := hbc1.trans (by rw [hbc₀])
  have hns1' : bp₁.nSide = 1 :=
    hns1.trans (by simp only [BlockPoolState.empty])
  refine hap.mono le_rfl fun _ s₂ ⟨_, _, hr₂, ⟨hrep₂, hbal₂, _⟩, _, hnew, _, _⟩ => ?_
  have hv₂ := hr₂.1
  have hb₂ : 0 < bp₁.M := hM' ▸ hrep₁.M_eq ▸ hv₁.mp_valid.hM
  have htp0 : bp₁.toPhys 0 0 = 0 := Nat.lt_one_iff.mp
    (hns1' ▸ hbal₂.core.toPhys_lt (b := 0) (loc := 0) hb₂ (hcnt1 ▸ zero_lt_one))
  have how0 : bp₁.ownerOf 0 = (0, 0) := by
    have h := hbal₂.core.ownerOf_toPhys (b := 0) (loc := 0) hb₂ (hcnt1 ▸ zero_lt_one)
    rwa [htp0] at h
  rw [hbc₀] at hnew
  exact ⟨hnew,
    (fastReadBktCntProg_framedTriple hr₂ hrep₂ hv₂.mp_valid.hM).mono le_rfl
      fun _ _ ⟨hc, hu⟩ => ⟨hu, hcnt1 ▸ hc⟩,
    (fastBpOwnerOfZeroProg_framedTriple hr₂ hrep₂ hbal₂.core (hns1' ▸ zero_lt_one)).mono le_rfl
      fun _ _ ⟨ho, hv⟩ => ⟨hv, how0 ▸ ho⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
