/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochRemRelocProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochRemFrameProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.CheckSlot
import CslibFrontier.Tactic.UpdateSimp

/-!
# Large-Epoch Slot Removal and Migration Pop (`LargeEpochRemProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) implementing
`fastRemoveAtProg` and `fastPopAnyProg` on a zero-slack large fast epoch (`FastEpochInvGen` with
`slack = 0` and arbitrary `slackCur`). Given a live slot `(b, delLoc)` holding `u`,
`fastRemoveAtProg` unindexes `(b, delLoc)` via `fastUnindexAtProg`, swaps down and relocates the
bucket tail `(b, cnt - 1)` via `fastSwapLastDownProg`, promotes the shadow slice via
`fastCommitShadowProg` when `shadowCode b = cnt`, clamps `tryPos` from `cnt` to `cnt - 1` when
`tryAct = 1 ∧ tryBkt = b ∧ tryPos = cnt`, and finally pops the tail slot via
`fastBpPopBktBackProg`. `fastPopAnyProg` reads `nSide`, locates bucket `(bp.ownerOf 0).1` via
`fastBpOwnerOfZeroProg`, reads and reconstructs its tail entry, and removes it via
`fastRemoveAtProg` without advancing `subStep`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastRemoveAtFrame`: static memory
  footprint modified by `fastRemoveAtProg` and `fastPopAnyProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastRemoveAtCost`,
  `fastPopAnyCost`: worst-case `memoryCost` bounds as pure functions of `c`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastRemoveAtPre`,
  `FastEpochZeroSlackPre`: parameter-free Word-RAM safety preconditions on zero-slack
  `FastEpochInvGen` states (arbitrary `slackCur`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BufRemoveProv`: slot-provenance
  predicate for a `BufTrie` across removing `(b, delLoc)` and relocating `(b, lastLoc)` into it.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastRemoveMetaOut`: named `Prop`
  metadata-transition contract of `fastRemoveAtProg`, reusing `RelocTryDelta`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastRemoveAtOut`: named `Prop`
  postcondition of `fastRemoveAtProg`, extending `FastRemoveMetaOut` and reusing `FastEpochInvGen`
  and `BufRemoveProv`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastRemoveAtProg`,
  `fastPopAnyProg`: `@[irreducible]` slot-removal (reusing `FastUnindexArgs`) and migration-pop
  programs (`¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastRemoveAtOut.bufSlot_keys`:
  active-slot key preservation derived from `FastRemoveAtOut` and `BufRemoveProv`, applicable to
  both `cur_slot_prov` and drain-half `old_slot_prov`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastRemoveAtProg_framedTriple`,
  `fastPopAnyProg_framedTriple`: `Memory.FramedTriple` specifications preserving `FastEpochInvGen`
  on all hash seeds for arbitrary `slackCur`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_fastRemoveAt`,
  `realizesBounded_fastPopAny`: parameter-free `RealizesBounded .exact` certificates
  (`¬ReadsWidth`, `work = 0`).

## Implementation notes

* Promoting a completed shadow slice and clamping `tryPos` before `fastBpPopBktBackProg` keeps
  `TierInvHole` intact across every metadata update while `bp` is unchanged, so the final
  metadata-preserving pop converts `TierInvHole` directly into `FastEpochTiers`.
* The closing `private example`s exercise both the live and guard paths: the first runs
  `fastRemoveAtProg` and `fastPopAnyProg` on `FastEpochInv.exists_one_slot_witness` (a single-slot
  bucket with `delLoc = lastLoc = 0`, `subStep = 0`, `tryAct = 0`, and `shadowCode = 0`), and the
  second uses `FastEpochInv.exists_zero_witness` to check the out-of-bounds `fastRemoveAtProg`
  no-ops at the bucket bound (`b = numBucketsWhp fl.N`) and slot bound (`b = 0`,
  `delLoc = bp.bktCount 0 = 0`) and the empty-pool `fastPopAnyProg` sentinel `(0, 0)` with
  unchanged state (`bp.nSide = 0`) under `FastRemoveAtPre` and `FastEpochZeroSlackPre`. They do
  not exercise `delLoc < lastLoc` swap-down, shadow promotion, `tryPos` clamping, non-empty
  buffer-trie slots (or `FastRemoveAtOut.bufSlot_keys`), or native compiled execution.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Frame, Costs, Preconditions, Postcondition, and Programs -/

/-- Static memory footprint modified by `fastRemoveAtProg` and `fastPopAnyProg`: block-pool
metadata `fl.mp.footprint` together with `fastSwapLastDownFrame fl` (which already contains
`fl.io.ownedSet`, `fl.btL.OwnsAddr`, scalar try-salt words `2, 8, 9`, and both `BufTrie`s). -/
@[expose] def fastRemoveAtFrame (fl : FastEpochLayout) : Set ℕ :=
  fl.mp.footprint ∪ fastSwapLastDownFrame fl

/-- Worst-case `memoryCost` bound for `fastRemoveAtProg`, independent of `N, U, V, w`. -/
@[expose] def fastRemoveAtCost (c : ℕ) : ℕ :=
  15013 + 30 * cTabWhp c + 10 * dTabWhp c * (cTabWhp c + 2)

/-- Worst-case `memoryCost` bound for `fastPopAnyProg`, independent of `N, U, V, w`. -/
@[expose] def fastPopAnyCost (c : ℕ) : ℕ :=
  fastRemoveAtCost c + 146 + 2 * dTabWhp c * (cTabWhp c + 2)

/-- Parameter-free Word-RAM safety precondition for `fastRemoveAtProg` on a zero-slack
`FastEpochInvGen` state (arbitrary `slackCur`), requiring `args.uVal` to match the key stored at
`(args.b, args.delLoc)` only when both indices pass the in-bounds guards. -/
@[expose] def FastRemoveAtPre (w : ℕ) (args : FastUnindexArgs) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp 0 θ_bkt θ_fp s.mem s_abs ∧
    (args.b < numBucketsWhp fl.N → args.delLoc < bp.bktCount args.b →
      fastKeyAt fl bp θ_bkt s.mem args.b args.delLoc = args.uVal)

/-- Parameter-free Word-RAM safety precondition: a valid `FastEpochLayout` at `pBase` satisfying
`FastEpochInvGen` with paged-arena `slack = 0` and arbitrary `slackCur`. -/
@[expose] def FastEpochZeroSlackPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp 0 θ_bkt θ_fp s.mem s_abs

/-- Slot-provenance guarantee on a `BufTrie` across removing `(b, delLoc)` and relocating
`(b, lastLoc) ↦ (b, delLoc)`: for any two represented tries with zeroed `nodeLeafItem` at and above
`nodeAlloc`, `itemAlloc` is preserved, any post-state active slot pointing to `(b, delLoc)` came
from `(b, lastLoc)` with `delLoc < lastLoc`, and every other post-state active slot stayed at the
same `(b', loc')`. -/
@[expose] def BufRemoveProv (rt : BufRt) (b delLoc lastLoc : ℕ) (m₀ m₁ : ℕ → ℕ) : Prop :=
  ∀ tr₀ tr₁, rt.MemRep tr₀ m₀ → rt.MemRep tr₁ m₁ →
    (∀ x, tr₀.nodeAlloc ≤ x → tr₀.nodeLeafItem x = 0) →
    (∀ x, tr₁.nodeAlloc ≤ x → tr₁.nodeLeafItem x = 0) →
    tr₁.itemAlloc = tr₀.itemAlloc ∧
    ∀ id b' loc', bufCheckSlot tr₁ id = some (b', loc') →
      if b' = b ∧ loc' = delLoc then
        delLoc < lastLoc ∧ bufCheckSlot tr₀ id = some (b, lastLoc)
      else bufCheckSlot tr₀ id = some (b', loc')

/-- Metadata-transition contract of `fastRemoveAtProg` between pre-state `fm₀` and post-state `fm₁`
when removing `(b, delLoc)` from a bucket of pre-state count `bp.bktCount b`: records the six
preserved scalar and salt fields, the four preserved non-target bucket lanes, bucket-`b` shadow
reset or retention, and the clamped or relocated candidate salt-search transition. -/
structure FastRemoveMetaOut (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (m₀ : ℕ → ℕ)
    (b delLoc : ℕ) (fm₀ fm₁ : FastEpochMeta) : Prop where
  /-- Active buffer role is unchanged. -/
  curBufRole : fm₁.curBufRole = fm₀.curBufRole
  /-- Sub-epoch step counter is unchanged. -/
  subStep : fm₁.subStep = fm₀.subStep
  /-- Old-buffer drain cursor is unchanged. -/
  drainPos : fm₁.drainPos = fm₀.drainPos
  /-- Candidate salt-search active flag is unchanged. -/
  tryAct : fm₁.tryAct = fm₀.tryAct
  /-- Candidate salt-search target bucket is unchanged. -/
  tryBkt : fm₁.tryBkt = fm₀.tryBkt
  /-- Per-bucket active fingerprint salts are unchanged. -/
  bktSalt : fm₁.bktSalt = fm₀.bktSalt
  /-- Non-target buckets retain `curRole`. -/
  curRole_ne : ∀ b' ≠ b, fm₁.curRole b' = fm₀.curRole b'
  /-- Non-target buckets retain `curIns`. -/
  curIns_ne : ∀ b' ≠ b, fm₁.curIns b' = fm₀.curIns b'
  /-- Non-target buckets retain `shadowIns`. -/
  shadowIns_ne : ∀ b' ≠ b, fm₁.shadowIns b' = fm₀.shadowIns b'
  /-- Non-target buckets retain `shadowCode`. -/
  shadowCode_ne : ∀ b' ≠ b, fm₁.shadowCode b' = fm₀.shadowCode b'
  /-- When `shadowCode b = bp.bktCount b`, `shadowCode b` resets to `0` (idle). -/
  shadow_prom : fm₀.shadowCode b = bp.bktCount b → fm₁.shadowCode b = 0
  /-- When `shadowCode b ≠ bp.bktCount b`, `shadowCode b` and `curIns b` stay fixed and
  `shadowIns b` grows by at most `1` (staying fixed when idle or `delLoc` is at or past the
  shadow cursor). -/
  shadow_stay : fm₀.shadowCode b ≠ bp.bktCount b →
    fm₁.shadowCode b = fm₀.shadowCode b ∧ fm₁.curIns b = fm₀.curIns b ∧
    fm₁.shadowIns b ≤ fm₀.shadowIns b + 1 ∧
    (fm₀.shadowCode b = 0 ∨ ¬(delLoc < fm₀.shadowCode b - 1) →
      fm₁.shadowIns b = fm₀.shadowIns b)
  /-- Candidate salt-search transition: clamps `tryPos` to `bp.bktCount b - 1` with `trySalt` fixed
  when `tryAct = 1 ∧ tryBkt = b ∧ tryPos = bp.bktCount b`, and otherwise satisfies
  `RelocTryDelta`. -/
  try_delta :
    if fm₀.tryAct = 1 ∧ fm₀.tryBkt = b ∧ fm₀.tryPos = bp.bktCount b then
      fm₁.trySalt = fm₀.trySalt ∧ fm₁.tryPos = bp.bktCount b - 1
    else
      RelocTryDelta fl bp θ_bkt θ_fp m₀ b delLoc (bp.bktCount b - 1) fm₀ fm₁

/-- Postcondition of `fastRemoveAtProg` removing `(b, delLoc)` holding `u`, extending
`FastRemoveMetaOut` with `FastEpochInvGen` for `(bp.stepPopBack b).1` and
`Function.update s_abs u none`, pool counts and key mapping, external framing below `s₀.frontier`,
paged `popBackSlot` and partner preservation, and `BufCur` and drain-half `BufOld`
`BufRemoveProv`. -/
structure FastRemoveAtOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w b delLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (u : Fin fl.U) (s₀ t : Memory.State) : Prop
    extends FastRemoveMetaOut fl bp θ_bkt θ_fp s₀.mem b delLoc
      (extractFastMeta fl s₀.mem) (extractFastMeta fl t.mem) where
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Runtime layout readiness is preserved. -/
  ready : FastLayoutReady w fl t
  /-- Full 3-tier fast-epoch invariant holds for `(bp.stepPopBack b).1` with `u` removed. -/
  inv : FastEpochInvGen slackCur fl (bp.stepPopBack b).1
    (if fl.io.usePaged = 0 ∨ (extractPageUnperm fl.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24)
    θ_bkt θ_fp t.mem (Function.update s_abs u none)
  /-- Total live slot count decrements by `1`. -/
  nSide_eq : (bp.stepPopBack b).1.nSide = bp.nSide - 1
  /-- Target bucket count decrements by `1`. -/
  bktCount_self : (bp.stepPopBack b).1.bktCount b = bp.bktCount b - 1
  /-- Every other bucket count is unchanged. -/
  bktCount_ne : ∀ b' ≠ b, (bp.stepPopBack b).1.bktCount b' = bp.bktCount b'
  /-- Remaining live slots keep their keys, except `(b, delLoc)` gets `(b, bp.bktCount b - 1)`. -/
  key_at : ∀ b' < numBucketsWhp fl.N, ∀ loc' < (bp.stepPopBack b).1.bktCount b',
    fastKeyAt fl (bp.stepPopBack b).1 θ_bkt t.mem b' loc' =
      if b' = b ∧ loc' = delLoc then fastKeyAt fl bp θ_bkt s₀.mem b (bp.bktCount b - 1)
      else fastKeyAt fl bp θ_bkt s₀.mem b' loc'
  /-- Every allocated cell below `s₀.frontier` outside `fl.OwnsFastAddr` is untouched. -/
  outside_pres : ∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a
  /-- When paged, `PageUnpermState` advances by `popBackSlot fl.io.side`. -/
  paged_unperm : fl.io.usePaged ≠ 0 →
    extractPageUnperm fl.io.pgL t.mem =
      ((extractPageUnperm fl.io.pgL s₀.mem).popBackSlot fl.io.side).1
  /-- When paged, the partner side's virtual length is unchanged. -/
  paged_virtLen : fl.io.usePaged ≠ 0 →
    (extractPagePair fl.io.pgL t.mem).virtLen fl.io.partner.side =
      (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side
  /-- When paged, total paired item count decrements by `1`. -/
  paged_totalItems : fl.io.usePaged ≠ 0 →
    (extractPagePair fl.io.pgL t.mem).totalItems + 1 =
      (extractPagePair fl.io.pgL s₀.mem).totalItems
  /-- When paged, every live partner-side virtual pair is unchanged. -/
  paged_partner : fl.io.usePaged ≠ 0 →
    ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
      slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx
  /-- `BufCur` slot provenance across removal and tail relocation. -/
  cur_slot_prov : BufRemoveProv (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole)
    b delLoc (bp.bktCount b - 1) s₀.mem t.mem
  /-- Drain-half `BufOld` slot provenance across removal and tail relocation. -/
  old_slot_prov : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2 →
    BufRemoveProv (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole))
      b delLoc (bp.bktCount b - 1) s₀.mem t.mem

private structure FastUnindexSwapArgs where
  (pBase b delLoc uVal cnt : ℕ)
  deriving DecidableEq

private word_enc_structure encFastUnindexSwapArgs : FastUnindexSwapArgs where
  pBase : wordWords, b : wordWords, delLoc : wordWords, uVal : wordWords, cnt : wordWords

private instance : WordEncoding FastUnindexSwapArgs := ⟨5, encFastUnindexSwapArgs⟩

private structure FastRemTailArgs where
  (pBase b cnt : ℕ)
  deriving DecidableEq

private word_enc_structure encFastRemTailArgs : FastRemTailArgs where
  pBase : wordWords, b : wordWords, cnt : wordWords

private instance : WordEncoding FastRemTailArgs := ⟨3, encFastRemTailArgs⟩

@[irreducible] private def fastUnindexSwapProg (args : FastUnindexSwapArgs) :
    Memory.Prog Unit := do
  fastUnindexAtProg ⟨args.pBase, args.b, args.delLoc, args.uVal⟩
  fastSwapLastDownProg ⟨args.pBase, args.b, args.delLoc, args.cnt - 1⟩

@[irreducible] private def fastPromoteShadowIfDoneProg (args : FastRemTailArgs) :
    Memory.Prog Unit := do
  let sc ← fastReadBktLaneProg (args.pBase, (args.b, 15))
  if sc = args.cnt then do
    let role ← fastReadBktLaneProg (args.pBase, (args.b, 12))
    let shIns ← fastReadBktLaneProg (args.pBase, (args.b, 14))
    let shRole ← shadowRoleProg role
    fastCommitShadowProg ⟨args.pBase, args.b, shRole, shIns⟩
  else pure ()

@[irreducible] private def fastClampTryPosProg (args : FastRemTailArgs) : Memory.Prog Unit := do
  let ta ← fastReadMetaProg (args.pBase, 6)
  let tb ← fastReadMetaProg (args.pBase, 7)
  let tp ← fastReadMetaProg (args.pBase, 9)
  if ta = 1 ∧ tb = args.b ∧ tp = args.cnt then
    fastWriteMetaProg ((args.pBase, 9), args.cnt - 1)
  else pure ()

@[irreducible] private def fastPrepPopProg (args : FastUnindexSwapArgs) : Memory.Prog Unit := do
  fastUnindexSwapProg args
  fastPromoteShadowIfDoneProg ⟨args.pBase, args.b, args.cnt⟩
  fastClampTryPosProg ⟨args.pBase, args.b, args.cnt⟩

/-- Remove key `args.uVal` stored at `(args.b, args.delLoc)` by unindexing, swapping down the
bucket tail slot, promoting a completed shadow slice, clamping `tryPos` when it hits the old bucket
count, and popping the tail slot (`cost ≤ fastRemoveAtCost c`, `S = fastRemoveAtFrame fl`,
`¬ReadsWidth`). No-op when `args.b` or `args.delLoc` is out of bounds. -/
@[irreducible] def fastRemoveAtProg (args : FastUnindexArgs) : Memory.Prog Unit := do
  let mCount ← Memory.read (args.pBase + 11)
  if args.b < mCount then do
    let cnt ← fastReadBktCntProg (args.pBase, args.b)
    if args.delLoc < cnt then do
      fastPrepPopProg ⟨args.pBase, args.b, args.delLoc, args.uVal, cnt⟩
      fastBpPopBktBackProg (args.pBase, args.b)
    else pure ()
  else pure ()

/-- Migration pop on a large fast epoch: when `0 < bp.nSide`, reads and removes the tail entry of
bucket `(bp.ownerOf 0).1` via `fastRemoveAtProg` and returns `(u.val, v.val)` without advancing
`subStep` (`cost ≤ fastPopAnyCost c`, `S = fastRemoveAtFrame fl`, `¬ReadsWidth`). Returns `(0, 0)`
when `bp.nSide = 0`. -/
@[irreducible] def fastPopAnyProg (pBase : ℕ) : Memory.Prog (ℕ × ℕ) := do
  let nSide ← fastReadMetaProg (pBase, 10)
  if 0 < nSide then do
    let (b, _) ← fastBpOwnerOfZeroProg pBase
    let cnt ← fastReadBktCntProg (pBase, b)
    let (q, v) ← fastBpReadAtProg (pBase, (b, cnt - 1))
    let uVal ← fastFeistelReconProg (pBase, (b, q))
    fastRemoveAtProg ⟨pBase, b, cnt - 1, uVal⟩
    pure (uVal, v)
  else pure (0, 0)

/-! ## Section 2: Shared Count, Frame, Provenance, and `TierInvHole` Helpers -/

private theorem bktCount_pop_eq {bp bp' : BlockPoolState} {b b' : ℕ}
    (hbc_b : bp'.bktCount b = bp.bktCount b - 1)
    (hbc_ne : ∀ x ≠ b, bp'.bktCount x = bp.bktCount x) :
    bp'.bktCount b' = if (true : Bool) ∧ b' = b then bp.bktCount b' - 1 else bp.bktCount b' := by
  by_cases h : b' = b
  · subst h
    rw [ite_eq_left (And.intro (rfl : true = true) (rfl : b' = b')), hbc_b]
  · rw [ite_eq_right (show ¬((true : Bool) ∧ b' = b) from fun c => h c.2), hbc_ne b' h]

private theorem lt_pop_iff {bp bp' : BlockPoolState} {b b' loc' : ℕ}
    (hbc_b : bp'.bktCount b = bp.bktCount b - 1)
    (hbc_ne : ∀ x ≠ b, bp'.bktCount x = bp.bktCount x) :
    loc' < bp'.bktCount b' ↔ loc' < bp.bktCount b' ∧ ¬(b' = b ∧ loc' = bp.bktCount b - 1) := by
  by_cases h : b' = b
  · subst h
    rw [hbc_b]
    omega
  · rw [hbc_ne b' h]
    exact ⟨fun hl => ⟨hl, fun hc => h hc.1⟩, And.left⟩

private theorem le_pop_of_ne {bp bp' : BlockPoolState} {b b' k : ℕ}
    (hbc_b : bp'.bktCount b = bp.bktCount b - 1)
    (hbc_ne : ∀ x ≠ b, bp'.bktCount x = bp.bktCount x)
    (hle : k ≤ bp.bktCount b') (hne : b' = b → k ≠ bp.bktCount b) :
    k ≤ bp'.bktCount b' := by
  by_cases h : b' = b
  · subst h
    have := hne rfl
    rw [hbc_b]
    omega
  · rwa [hbc_ne b' h]

/-- Every surviving active slot of a `BufTrie` satisfying `BufRemoveProv` after `fastRemoveAtProg`
already occupied the same bucket at some pre-state slot `loc₀ < bp.bktCount b'` with the exact same
reconstructed key (either stationary at `loc'` or relocated from `bp.bktCount b - 1`). Applies to
both `FastRemoveAtOut.cur_slot_prov` and drain-half `FastRemoveAtOut.old_slot_prov`. -/
theorem FastRemoveAtOut.bufSlot_keys {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w b delLoc id b' loc' : ℕ} {rt : BufRt} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)} {u : Fin fl.U}
    {s₀ t : Memory.State} {tr₀ tr₁ : BufTrie}
    (ho : FastRemoveAtOut slackCur fl bp w b delLoc θ_bkt θ_fp s_abs u s₀ t)
    (hprov : BufRemoveProv rt b delLoc (bp.bktCount b - 1) s₀.mem t.mem)
    (h0 : rt.MemRep tr₀ s₀.mem) (h1 : rt.MemRep tr₁ t.mem)
    (hz0 : ∀ x, tr₀.nodeAlloc ≤ x → tr₀.nodeLeafItem x = 0)
    (hz1 : ∀ x, tr₁.nodeAlloc ≤ x → tr₁.nodeLeafItem x = 0)
    (hchk : bufCheckSlot tr₁ id = some (b', loc'))
    (hb' : b' < numBucketsWhp fl.N) (hloc' : loc' < (bp.stepPopBack b).1.bktCount b') :
    ∃ loc₀ < bp.bktCount b',
      bufCheckSlot tr₀ id = some (b', loc₀) ∧
      fastKeyAt fl (bp.stepPopBack b).1 θ_bkt t.mem b' loc' =
        fastKeyAt fl bp θ_bkt s₀.mem b' loc₀ := by
  have hp := (hprov tr₀ tr₁ h0 h1 hz0 hz1).2 id b' loc' hchk
  have hk := ho.key_at b' hb' loc' hloc'
  by_cases hbd : b' = b ∧ loc' = delLoc
  · rw [ite_eq_left hbd] at hp hk
    obtain ⟨rfl, rfl⟩ := hbd
    exact ⟨bp.bktCount b' - 1, by omega, hp.2, hk⟩
  · rw [ite_eq_right hbd] at hp hk
    exact ⟨loc', ((lt_pop_iff ho.bktCount_self ho.bktCount_ne).mp hloc').1, hp, hk⟩

private theorem bktMeta_sub_fp {fl : FastEpochLayout} : fl.mp.bktMetaReg ⊆ fl.mp.footprint :=
  fl.mp.reg_sub_fp.elim fun _ h => h.1

private theorem pair_eq_of_io {fl : FastEpochLayout} {bp : BlockPoolState} {w fr slack b' loc' : ℕ}
    {m₀ m₁ : ℕ → ℕ} (hv : fl.Valid w fr) (hsys : fl.sysL.StateInv bp slack m₀)
    (hio_eq : ∀ a ∈ fl.io.ownedSet, m₁ a = m₀ a)
    (hb' : b' < numBucketsWhp fl.N) (hl' : loc' < bp.bktCount b') :
    fl.sysL.bpPairAt bp m₁ b' loc' = fl.sysL.bpPairAt bp m₀ b' loc' := by
  obtain ⟨hrep, hbal, hio⟩ := hsys
  exact (fl.io.congr_of_outside (hv.io_valid.hwEq ▸ hv.io_valid.hw) hio hio_eq).2 _
    (hbal.core.toPhys_lt (hrep.M_eq.symm ▸ hb') hl')

private theorem shadowSliceOk_of_bt {fl : FastEpochLayout} {m₀ m₁ : ℕ → ℕ}
    {b' role ins shPos : ℕ} {mb : ℕ → Option ℕ}
    (hbt : ∀ sl, (fl.btL.toSliceRef b' (shadowRoleOf role)).MemRep fl.btL.nSlice sl m₀ →
      (fl.btL.toSliceRef b' (shadowRoleOf role)).MemRep fl.btL.nSlice sl m₁)
    (h : FastShadowSliceOk fl m₀ b' role ins shPos mb) :
    FastShadowSliceOk fl m₁ b' role ins shPos mb :=
  let ⟨sl, sm, hr, hv, heq⟩ := h
  ⟨sl, sm, hbt sl hr, hv, heq⟩

private theorem outside_trans {fl : FastEpochLayout} {fr₀ fr₁ : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (hfr : fr₁ = fr₀)
    (h1 : ∀ a < fr₀, ¬fl.OwnsFastAddr a → m₁ a = m₀ a)
    (h2 : ∀ a < fr₁, ¬fl.OwnsFastAddr a → m₂ a = m₁ a) :
    ∀ a < fr₀, ¬fl.OwnsFastAddr a → m₂ a = m₀ a :=
  (Memory.Modifies.trans (S := {a | fl.OwnsFastAddr a})
    (s₁ := ⟨m₀, fr₀⟩) (s₂ := ⟨m₁, fr₁⟩) (s₃ := ⟨m₂, fr₁⟩) ⟨hfr.symm.le, h1⟩ ⟨le_rfl, h2⟩).2

private structure BktLanesEq (fm₀ fm₁ : FastEpochMeta) (b' : ℕ) : Prop where
  cr : fm₁.curRole b' = fm₀.curRole b'
  ci : fm₁.curIns b' = fm₀.curIns b'
  si : fm₁.shadowIns b' = fm₀.shadowIns b'
  sc : fm₁.shadowCode b' = fm₀.shadowCode b'

private def promoteMeta (fm : FastEpochMeta) (b cnt : ℕ) : FastEpochMeta :=
  { fm with
    curRole := if fm.shadowCode b = cnt then
      Function.update fm.curRole b (shadowRoleOf (fm.curRole b)) else fm.curRole
    curIns := if fm.shadowCode b = cnt then
      Function.update fm.curIns b (fm.shadowIns b) else fm.curIns
    shadowIns := if fm.shadowCode b = cnt then
      Function.update fm.shadowIns b 0 else fm.shadowIns
    shadowCode := if fm.shadowCode b = cnt then
      Function.update fm.shadowCode b 0 else fm.shadowCode }

private def clampMeta (fm : FastEpochMeta) (b cnt : ℕ) : FastEpochMeta :=
  { fm with
    tryPos := if fm.tryAct = 1 ∧ fm.tryBkt = b ∧ fm.tryPos = cnt then cnt - 1 else fm.tryPos }

private theorem promote_clamp_lanes {fm₂ fm₅ : FastEpochMeta} {b b' cnt : ℕ}
    (hfm : fm₅ = clampMeta (promoteMeta fm₂ b cnt) b cnt)
    (hnp : ¬(b' = b ∧ fm₂.shadowCode b = cnt)) :
    BktLanesEq fm₂ fm₅ b' := by
  subst hfm
  by_cases hd : fm₂.shadowCode b = cnt
  · have hne : b' ≠ b := fun he => hnp ⟨he, hd⟩
    constructor <;> simp only [clampMeta, promoteMeta, hd, ↓reduceIte, Function.update_of_ne hne]
  · constructor <;> simp only [clampMeta, promoteMeta, hd, ↓reduceIte]

private abbrev RemBktSeed (fl : FastEpochLayout) (θ_bkt : BktSeed fl.c fl.U fl.N)
    (m : ℕ → ℕ) : Prop :=
  BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt m

private abbrev RemFpSeed (fl : FastEpochLayout) (θ_fp : FpSeed fl.c fl.U fl.N)
    (m : ℕ → ℕ) : Prop :=
  BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp m

private abbrev RemBtAllPres (fl : FastEpochLayout) (m₀ m₁ : ℕ → ℕ) : Prop :=
  ∀ b' < numBucketsWhp fl.N, ∀ r < 3, ∀ sl,
    (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl m₀ →
    (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl m₁

private theorem bt_valid_of_bt {fl : FastEpochLayout} {m₀ m₁ : ℕ → ℕ} {b' role ins : ℕ}
    {mb : ℕ → Option ℕ} (hbt : RemBtAllPres fl m₀ m₁) (hb' : b' < numBucketsWhp fl.N)
    (hr : role < 3)
    (h : ∃ sl : BTreeSlice, (fl.btL.toSliceRef b' role).MemRep fl.btL.nSlice sl m₀ ∧
      ValidWhpSlice fl.N ins sl mb) :
    ∃ sl : BTreeSlice, (fl.btL.toSliceRef b' role).MemRep fl.btL.nSlice sl m₁ ∧
      ValidWhpSlice fl.N ins sl mb :=
  let ⟨sl, hrep, hv⟩ := h
  ⟨sl, hbt b' hb' role hr sl hrep, hv⟩

private theorem bkt_meta_of_lanes {fm₀ fm₁ : FastEpochMeta} {c N b' : ℕ}
    (hm : FastBucketMetaBounds fm₀ c N b')
    (hs : fm₁.bktSalt b' = fm₀.bktSalt b') (hr : fm₁.curRole b' = fm₀.curRole b')
    (hi : fm₁.curIns b' = fm₀.curIns b') (hc : fm₁.shadowCode b' = fm₀.shadowCode b')
    (hta : fm₁.tryAct = fm₀.tryAct) (htb : fm₁.tryBkt = fm₀.tryBkt) :
    FastBucketMetaBounds fm₁ c N b' :=
  ⟨hs.trans_lt hm.bktSalt_lt, hr.trans_lt hm.curRole_lt, hi.trans_le hm.curIns_le,
    fun h0 hn => hi.trans_lt (hm.idle_curIns_lt (hc.symm.trans h0)
      fun ⟨a, d⟩ => hn ⟨hta.trans a, htb.trans d⟩)⟩

private structure TailStepOut (fl : FastEpochLayout) (bp : BlockPoolState) (w : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s₀ t : Memory.State) : Prop where
  wf : Memory.WellFormed w t
  frontier_eq : t.frontier = s₀.frontier
  ready : FastLayoutReady w fl t
  bp_inv : fl.sysL.StateInv bp 0 t.mem
  hdr_N : t.mem fl.metaBase = s₀.mem fl.metaBase
  hdr_mode : t.mem (fl.metaBase + 1) = s₀.mem (fl.metaBase + 1)
  seed_bkt : RemBktSeed fl θ_bkt t.mem
  seed_fp : RemFpSeed fl θ_fp t.mem
  trie_memRep : ∀ r tr, (fl.trieL.toBufRt r).MemRep tr s₀.mem →
    (fl.trieL.toBufRt r).MemRep tr t.mem
  outside_pres : ∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a
  pair_eq : ∀ b' < numBucketsWhp fl.N, ∀ l < bp.bktCount b',
    fl.sysL.bpPairAt bp t.mem b' l = fl.sysL.bpPairAt bp s₀.mem b' l
  key_eq : ∀ b' < numBucketsWhp fl.N, ∀ l < bp.bktCount b',
    fastKeyAt fl bp θ_bkt t.mem b' l = fastKeyAt fl bp θ_bkt s₀.mem b' l
  paged : fl.io.usePaged ≠ 0 →
    extractPageUnperm fl.io.pgL t.mem = extractPageUnperm fl.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
      slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx

section RemCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
  {w b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)}

private theorem TailStepOut.refl {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hr : FastLayoutReady w fl s) (hsys : fl.sysL.StateInv bp 0 s.mem)
    (hsb : RemBktSeed fl θ_bkt s.mem) (hsf : RemFpSeed fl θ_fp s.mem) :
    TailStepOut fl bp w θ_bkt θ_fp s s :=
  ⟨hwf, rfl, hr, hsys, rfl, rfl, hsb, hsf, fun _ _ => id, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

private theorem TailStepOut.of_mod {s₀ t : Memory.State}
    (hv : fl.Valid w s₀.frontier) (hsys : fl.sysL.StateInv bp 0 s₀.mem)
    (hsb : RemBktSeed fl θ_bkt s₀.mem) (hsf : RemFpSeed fl θ_fp s₀.mem)
    (hmod : Memory.Modifies (fl.mp.bktMetaReg ∪ {fl.metaBase + 9}) s₀ t)
    (hsl : BktSlotsPres fl 5 s₀.mem t.mem)
    (hwt : Memory.WellFormed w t) (hfr : t.frontier = s₀.frontier) (hrt : FastLayoutReady w fl t) :
    TailStepOut fl bp w θ_bkt θ_fp s₀ t := by
  have hS (a) (ha : a ∈ fl.mp.bktMetaReg ∪ {fl.metaBase + 9}) : TrySaltMemBound fl a :=
    ha.elim (fun h => shadow_owned_mem_tryBound (b := 0) (shRole := 0) hv (Or.inr h)) fun h => by
      rw [Set.mem_singleton_iff.mp h]
      exact Or.inl ⟨by omega, by omega⟩
  have hio (a) (ha : a ∈ fl.io.ownedSet) : t.mem a = s₀.mem a :=
    hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun hs => by
      rcases hS a hs with h | h | h
      · exact hv.disj_fast_io a (Or.inl ⟨by omega, by omega⟩) ha
      all_goals exact hv.disj_fast_io a (Or.inr ⟨by wram_omega, by wram_omega⟩) ha
  have hout (a) (hf : a < s₀.frontier) (hn : ¬fl.OwnsFastAddr a) : t.mem a = s₀.mem a :=
    hmod.2 a hf fun hs => hn (hs.elim (fun h => hv.sys_owns (Or.inl (bktMeta_sub_fp h)))
      fun h => by
        rw [Set.mem_singleton_iff.mp h]
        exact Or.inl ⟨by omega, by omega⟩)
  have hlow (k) (hk : k < 2) : t.mem (fl.metaBase + k) = s₀.mem (fl.metaBase + k) :=
    hmod.2 (fl.metaBase + k)
      (lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by omega : 2 ≤ 36)).1)
      fun hs => by
        rcases hS _ hs with h | h | h
        · omega
        all_goals wram_omega
  obtain ⟨hsys', hsb', hsf', hpair', hkey'⟩ := reloc_fixed_pool_of_io_out hv hsys
    (fun hcv => shadow_bp_congr hv hcv hS hmod hsl) hsb hsf hio hout
  obtain ⟨_, _, hio₀⟩ := hsys
  exact ⟨hwt, hfr, hrt, hsys', hlow 0 (by decide), hlow 1 (by decide), hsb', hsf',
    shadow_trie_congr hv hS hmod, hout, hpair', hkey',
    fl.io.partner_congr_of_outside (hv.io_valid.hwEq ▸ hv.io_valid.hw) hio₀ hio⟩

private theorem shadowIns_le_five {m : ℕ → ℕ} {fm : FastEpochMeta} {lastLoc : ℕ}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m fm b lastLoc true
      curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hsc : fm.shadowCode b ≠ 0) :
    fm.shadowIns b ≤ 5 * slabScale fl.N ^ 12 := by
  obtain ⟨_, _, hbd, _⟩ := ht.shadow b hb hsc
  omega

private theorem lastSlotRef_of_unindex {s₀ s₁ : Memory.State}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp 0 θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hdel : delLoc < bp.bktCount b)
    (ho₁ : FastUnindexOut slackCur fl bp w 0 b delLoc θ_bkt θ_fp s_abs s₀ s₁) :
    FastLastSlotRef fl bp θ_bkt s₁.mem b delLoc (bp.bktCount b - 1) := by
  set lastLoc := bp.bktCount b - 1
  have hlast_lt : lastLoc < bp.bktCount b := by omega
  obtain ⟨uL, vL, huL, hvL, _, hqL, _⟩ := hinv.bktSlot_refines hb hlast_lt
  have hpr := pair_eq_of_io hv hinv.bp_inv ho₁.io_pres hb hlast_lt
  refine ⟨uL, vL, huL.trans (ho₁.key_eq b hb lastLoc hlast_lt).symm,
    hvL.trans (congrArg Prod.snd hpr).symm, hqL.trans (congrArg Prod.fst hpr).symm,
    fun l' hl' _ heq => ?_⟩
  obtain ⟨hrep, hbal, _⟩ := hinv.bp_inv
  have hbM : b < bp.M := hrep.M_eq.symm ▸ hb
  have hl_lt : l' < bp.bktCount b := hl'.trans hlast_lt
  have hq' := ((fastKeyAt_eq_iff hb uL.val).mpr ((ho₁.key_eq b hb l' hl_lt).symm.trans heq)).2
  have hpe := hinv.refines.slot_inj _ (hbal.core.toPhys_lt hbM hl_lt) _
    (hbal.core.toPhys_lt hbM hlast_lt)
    ((congrArg Prod.fst (hbal.core.ownerOf_toPhys hbM hl_lt)).trans
      (congrArg Prod.fst (hbal.core.ownerOf_toPhys hbM hlast_lt)).symm) (hq'.trans hqL)
  exact hl'.ne (hbal.core.toPhys_inj hbM hl_lt hbM hlast_lt hpe).2

private theorem hole_old_sound {m : ℕ → ℕ} {fm : FastEpochMeta} {holeLoc : ℕ} {pop : Bool}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m fm b holeLoc pop
      curTr oldTr mapCur mapOld mapBTree) :
    HoleBufSound fl bp θ_bkt θ_fp m b holeLoc mapOld := fun rk b' l' hm => by
  have hsub : fm.subStep < qEpochWhp fl.N / 2 := by_contra fun hn =>
    Option.some_ne_none _ (hm.symm.trans (congrFun (ht.old_clear_half hn).1 rk))
  obtain ⟨_, _, _, _, _, hsnd⟩ := ht.old_valid_half hsub
  exact (hsnd rk b' l' hm).2

private theorem bufRemoveProv_of_steps {rt : BufRt} {lastLoc : ℕ}
    {m₀ m₁ m₂ m₃ : ℕ → ℕ} {tr₁ tr₂ : BufTrie} {map₁ map₂ : ℕ → Option (ℕ × ℕ)}
    (hmono : ∀ t₀ t₁, rt.MemRep t₀ m₀ → rt.MemRep t₁ m₁ →
      (∀ x, t₀.nodeAlloc ≤ x → t₀.nodeLeafItem x = 0) →
      (∀ x, t₁.nodeAlloc ≤ x → t₁.nodeLeafItem x = 0) →
      t₁.itemAlloc = t₀.itemAlloc ∧
      ∀ id b' loc', bufCheckSlot t₁ id = some (b', loc') →
        bufCheckSlot t₀ id = some (b', loc'))
    (hrel : BufRelocProv rt b delLoc lastLoc m₁ m₂)
    (hr₁ : rt.MemRep tr₁ m₁) (hv₁ : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr₁ map₁)
    (hs₁ : HoleBufSound fl bp θ_bkt θ_fp m₁ b delLoc map₁)
    (hr₂ : rt.MemRep tr₂ m₂) (hv₂ : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr₂ map₂)
    (hpres : ∀ tr, rt.MemRep tr m₂ → rt.MemRep tr m₃) :
    BufRemoveProv rt b delLoc lastLoc m₀ m₃ := by
  intro tr₀ tr₃ h0 h3 hz0 hz3
  obtain ⟨_, hz1, _⟩ := hv₁.bounds
  obtain ⟨_, hz2, _⟩ := hv₂.bounds
  obtain ⟨hia1, hck1⟩ := hmono tr₀ tr₁ h0 hr₁ hz0 hz1
  obtain ⟨hia2, hck2⟩ := hrel tr₁ tr₂ hr₁ hr₂ hz1 hz2
  have hr₂' := hpres tr₂ hr₂
  have hcs := bufCheckSlot_eq_of_memRep h3 hr₂' hz3 hz2
  obtain ⟨_, _, _, hia2', _⟩ := hr₂'
  obtain ⟨_, _, _, hia3, _⟩ := h3
  refine ⟨(hia3.symm.trans hia2').trans (hia2.trans hia1), fun id b' loc' hchk => ?_⟩
  rcases hck2 id b' loc' ((hcs id).symm.trans hchk) with h | ⟨hbe, hle, hlt, h⟩
  · obtain ⟨_, rk, _, _, hm⟩ := hv₁.checkSlot_some h
    obtain ⟨_, _, hne, _⟩ := hs₁ rk b' loc' hm
    rw [ite_eq_right hne]
    exact hck1 id b' loc' h
  · rw [ite_eq_left (And.intro hbe hle)]
    exact ⟨hlt, hck1 id b lastLoc h⟩

private theorem relocTryDelta_transport {m₀ m₁ : ℕ → ℕ} {fm₀ fm₁ fm₂ : FastEpochMeta}
    {lastLoc : ℕ} (hlast_lt : lastLoc < bp.bktCount b)
    (hkey : ∀ l < bp.bktCount b, fastKeyAt fl bp θ_bkt m₁ b l = fastKeyAt fl bp θ_bkt m₀ b l)
    (hts : fm₂.trySalt = fm₁.trySalt) (hti : fm₂.tryIns = fm₁.tryIns)
    (htp : fm₂.tryPos = fm₁.tryPos)
    (htd : RelocTryDelta fl bp θ_bkt θ_fp m₁ b delLoc lastLoc fm₀ fm₁) :
    RelocTryDelta fl bp θ_bkt θ_fp m₀ b delLoc lastLoc fm₀ fm₂ :=
  htd.imp (fun ⟨a, c⟩ => ⟨hts.trans a, htp.trans c⟩)
    fun ⟨a, c, d, e, f, g, i, hs, wl, wk, uL, h1, h2, h3, hwk, hkl, hfe⟩ =>
      ⟨a, c, d, e, hts.trans f, htp.trans g, hti.trans i, hs, wl, wk, uL, h1, h2, h3,
        (hkey wl (h1.trans hlast_lt)).symm.trans hwk, (hkey lastLoc hlast_lt).symm.trans hkl, hfe⟩

private theorem buf_sound_pop {bp' : BlockPoolState} {m₀ m₁ : ℕ → ℕ}
    {mapFn : ℕ → Option (ℕ × ℕ)} {rk b' loc' : ℕ}
    (hbc_b : bp'.bktCount b = bp.bktCount b - 1)
    (hbc_ne : ∀ x ≠ b, bp'.bktCount x = bp.bktCount x)
    (hkey : ∀ x < numBucketsWhp fl.N, ∀ l < bp'.bktCount x,
      fastKeyAt fl bp' θ_bkt m₁ x l = fastKeyAt fl bp θ_bkt m₀ x l)
    (hs : HoleBufSound fl bp θ_bkt θ_fp m₀ b (bp.bktCount b - 1) mapFn)
    (hm : mapFn rk = some (b', loc')) :
    b' < numBucketsWhp fl.N ∧ loc' < bp'.bktCount b' ∧
    ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk ∧
      fastKeyAt fl bp' θ_bkt m₁ b' loc' = u'.val := by
  obtain ⟨hb', hl', hne, u', hrk', hk'⟩ := hs rk b' loc' hm
  have hl1 := (lt_pop_iff hbc_b hbc_ne).mpr ⟨hl', hne⟩
  exact ⟨hb', hl1, u', hrk', (hkey b' hb' loc' hl1).trans hk'⟩

private theorem buf_key_eq_pop {bp' : BlockPoolState} {m₀ m₁ : ℕ → ℕ}
    {mapFn : ℕ → Option (ℕ × ℕ)} {rk b' loc' : ℕ}
    (hbc_b : bp'.bktCount b = bp.bktCount b - 1)
    (hbc_ne : ∀ x ≠ b, bp'.bktCount x = bp.bktCount x)
    (hkey : ∀ x < numBucketsWhp fl.N, ∀ l < bp'.bktCount x,
      fastKeyAt fl bp' θ_bkt m₁ x l = fastKeyAt fl bp θ_bkt m₀ x l)
    (hs : HoleBufSound fl bp θ_bkt θ_fp m₀ b (bp.bktCount b - 1) mapFn)
    (hm : mapFn rk = some (b', loc')) :
    fastKeyAt fl bp' θ_bkt m₁ b' loc' = fastKeyAt fl bp θ_bkt m₀ b' loc' := by
  obtain ⟨hb', hl', hne, _⟩ := hs rk b' loc' hm
  exact hkey b' hb' loc' ((lt_pop_iff hbc_b hbc_ne).mpr ⟨hl', hne⟩)

private theorem tierInvHole_of_tail {m₀ m₁ : ℕ → ℕ} {fm₀ : FastEpochMeta}
    {lastLoc tp : ℕ} {cr ci si sc : ℕ → ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ fm₀ b lastLoc true
      curTr oldTr mapCur mapOld mapBTree)
    (hkey : ∀ b' < numBucketsWhp fl.N, ∀ l < bp.bktCount b',
      fastKeyAt fl bp θ_bkt m₁ b' l = fastKeyAt fl bp θ_bkt m₀ b' l)
    (htr : ∀ r tr, (fl.trieL.toBufRt r).MemRep tr m₀ → (fl.trieL.toBufRt r).MemRep tr m₁)
    (hbm : ∀ b' < numBucketsWhp fl.N, FastBucketMetaBounds
      { fm₀ with tryPos := tp, curRole := cr, curIns := ci, shadowIns := si, shadowCode := sc }
      fl.c fl.N b')
    (hbv : ∀ b' < numBucketsWhp fl.N, ∃ sl : BTreeSlice,
      (fl.btL.toSliceRef b' (cr b')).MemRep fl.btL.nSlice sl m₁ ∧
      ValidWhpSlice fl.N (ci b') sl (mapBTree b'))
    (hsh : HoleShadowInv fl bp m₁
      { fm₀ with tryPos := tp, curRole := cr, curIns := ci, shadowIns := si, shadowCode := sc }
      b true mapBTree)
    (htry : HoleTryInv fl bp θ_bkt θ_fp m₁ m₁
      { fm₀ with tryPos := tp, curRole := cr, curIns := ci, shadowIns := si, shadowCode := sc }
      b lastLoc true mapBTree (fun b' hb' => (hbm b' hb').bktSalt_lt)) :
    TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₁
      { fm₀ with tryPos := tp, curRole := cr, curIns := ci, shadowIns := si, shadowCode := sc }
      b lastLoc true curTr oldTr mapCur mapOld mapBTree :=
  { role_lt := ht.role_lt, subStep_lt := ht.subStep_lt, bkt_meta_bounds := hbm
    cur_mem_rep := htr _ _ ht.cur_mem_rep, cur_valid := ht.cur_valid
    cur_item_le := ht.cur_item_le, cur_node_le := ht.cur_node_le
    cur_sound := ht.cur_sound.congr_key fun b' hb' l' hl' _ => hkey b' hb' l' hl'
    old_mem_rep := htr _ _ ht.old_mem_rep
    old_valid_half := fun hsub =>
      let ⟨h1, h2, h3, h4, h5, hsnd⟩ := ht.old_valid_half hsub
      ⟨h1, h2, h3, h4, h5, fun rk b' l' hm =>
        ⟨(hsnd rk b' l' hm).1, ((hole_old_sound ht).congr_key
          fun x hx l hl _ => hkey x hx l hl) rk b' l' hm⟩⟩
    old_clear_half := ht.old_clear_half, bt_valid := hbv
    bt_sound := fun b' hb' fp l' hm =>
      let ⟨hl', hne, u', hfp', hk', hd1, hd2⟩ := ht.bt_sound b' hb' fp l' hm
      ⟨hl', hne, u', hfp', (hkey b' hb' l' hl').trans hk',
        fun b₁ l₁ hm₁ =>
          let ⟨hb₁, hl₁, _⟩ := ht.cur_sound _ b₁ l₁ hm₁
          ne_of_eq_of_ne (hkey b₁ hb₁ l₁ hl₁) (hd1 b₁ l₁ hm₁),
        fun b₂ l₂ hm₂ =>
          let ⟨hb₂, hl₂, _⟩ := hole_old_sound ht _ b₂ l₂ hm₂
          ne_of_eq_of_ne (hkey b₂ hb₂ l₂ hl₂) (hd2 b₂ l₂ hm₂)⟩
    complete := fun b' hb' l' hl' hne =>
      let ⟨u', hk', htier⟩ := ht.complete b' hb' l' hl' hne
      ⟨u', (hkey b' hb' l' hl').trans hk', htier⟩
    shadow := hsh, tryAct_le := ht.tryAct_le, try_ok := htry }

/-! ## Section 3: Subprogram Specs and `fastRemoveAtProg` / `fastPopAnyProg` Triples -/

private structure PrepState (fl : FastEpochLayout) (bp : BlockPoolState)
    (w b delLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s₀ t : Memory.State) : Prop where
  wf : Memory.WellFormed w t
  frontier_eq : t.frontier = s₀.frontier
  ready : FastLayoutReady w fl t
  bp_inv : fl.sysL.StateInv bp 0 t.mem
  hdr_N : t.mem fl.metaBase = fl.N
  mode_zero : t.mem (fl.metaBase + 1) = 0
  seed_bkt : RemBktSeed fl θ_bkt t.mem
  seed_fp : RemFpSeed fl θ_fp t.mem
  outside_pres : ∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a
  pair_at : ∀ b' < numBucketsWhp fl.N, ∀ l < bp.bktCount b',
    ¬(b' = b ∧ l = bp.bktCount b - 1) →
    fl.sysL.bpPairAt bp t.mem b' l =
      if b' = b ∧ l = delLoc then fl.sysL.bpPairAt bp s₀.mem b (bp.bktCount b - 1)
      else fl.sysL.bpPairAt bp s₀.mem b' l
  paged : fl.io.usePaged ≠ 0 →
    extractPageUnperm fl.io.pgL t.mem = extractPageUnperm fl.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
      slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx
  cur_prov : ∀ m',
    (∀ tr, (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep tr t.mem →
      (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep tr m') →
    BufRemoveProv (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole)
      b delLoc (bp.bktCount b - 1) s₀.mem m'
  old_prov : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2 → ∀ m',
    (∀ tr, (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep tr t.mem →
      (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep tr m') →
    BufRemoveProv (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole))
      b delLoc (bp.bktCount b - 1) s₀.mem m'

private theorem PrepState.step {s₀ s₁ s₂ : Memory.State}
    (hp : PrepState fl bp w b delLoc θ_bkt θ_fp s₀ s₁)
    (hs : TailStepOut fl bp w θ_bkt θ_fp s₁ s₂) :
    PrepState fl bp w b delLoc θ_bkt θ_fp s₀ s₂ :=
  ⟨hs.wf, hs.frontier_eq.trans hp.frontier_eq, hs.ready, hs.bp_inv, hs.hdr_N.trans hp.hdr_N,
    hs.hdr_mode.trans hp.mode_zero, hs.seed_bkt, hs.seed_fp,
    outside_trans hp.frontier_eq hp.outside_pres hs.outside_pres,
    fun b' hb' l hl hne => (hs.pair_eq b' hb' l hl).trans (hp.pair_at b' hb' l hl hne),
    fun hup => SlotIoLayout.partner_trans (hp.paged hup) (hs.paged hup),
    fun m' htr => hp.cur_prov m' fun tr h => htr tr (hs.trie_memRep _ tr h),
    fun hsub m' htr => hp.old_prov hsub m' fun tr h => htr tr (hs.trie_memRep _ tr h)⟩

private structure UnindexSwapOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w b delLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s₀ t : Memory.State) : Prop extends PrepState fl bp w b delLoc θ_bkt θ_fp s₀ t where
  meta_core : RelocMetaCore (extractFastMeta fl s₀.mem) (extractFastMeta fl t.mem)
  si_ne : ∀ b' ≠ b,
    (extractFastMeta fl t.mem).shadowIns b' = (extractFastMeta fl s₀.mem).shadowIns b'
  si_le : (extractFastMeta fl t.mem).shadowIns b ≤ (extractFastMeta fl s₀.mem).shadowIns b + 1
  si_noop : (extractFastMeta fl s₀.mem).shadowCode b = 0 ∨
      ¬(delLoc < (extractFastMeta fl s₀.mem).shadowCode b - 1) →
    (extractFastMeta fl t.mem).shadowIns b = (extractFastMeta fl s₀.mem).shadowIns b
  try_delta : RelocTryDelta fl bp θ_bkt θ_fp s₀.mem b delLoc (bp.bktCount b - 1)
    (extractFastMeta fl s₀.mem) (extractFastMeta fl t.mem)
  hole : TierInvHole slackCur fl bp θ_bkt θ_fp t.mem b (bp.bktCount b - 1) true

private structure PrepPopOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w b delLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s₀ t : Memory.State) : Prop extends PrepState fl bp w b delLoc θ_bkt θ_fp s₀ t where
  meta_out : FastRemoveMetaOut fl bp θ_bkt θ_fp s₀.mem b delLoc
    (extractFastMeta fl s₀.mem) (extractFastMeta fl t.mem)
  sc_ne : (extractFastMeta fl t.mem).shadowCode b ≠ bp.bktCount b
  tp_ne : ¬((extractFastMeta fl t.mem).tryAct = 1 ∧ (extractFastMeta fl t.mem).tryBkt = b ∧
    (extractFastMeta fl t.mem).tryPos = bp.bktCount b)
  hole : TierInvHole slackCur fl bp θ_bkt θ_fp t.mem b (bp.bktCount b - 1) true

private theorem fastUnindexSwap_ft {s₀ : Memory.State} (u : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp 0 θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hdel : delLoc < bp.bktCount b)
    (hk_u : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = u.val) :
    Memory.FramedTriple w s₀ (fastUnindexSwapProg ⟨fl.pBase, b, delLoc, u.val, bp.bktCount b⟩)
      (6677 + 30 * cTabWhp fl.c + 10 * dTabWhp fl.c * (cTabWhp fl.c + 2))
      (fastSwapLastDownFrame fl) fun _ t =>
        UnindexSwapOut slackCur fl bp w b delLoc θ_bkt θ_fp s₀ t := by
  unfold fastUnindexSwapProg
  refine Memory.FramedTriple.mono (c := (969 + 6 * cTabWhp fl.c +
    4 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + (5708 + 24 * cTabWhp fl.c +
    6 * dTabWhp fl.c * (cTabWhp fl.c + 2))) ?_ (by
    simp only [Nat.mul_assoc]
    omega) fun _ _ => id
  refine (fastUnindexAtProg_framedTriple u hwf hv hinv hb hdel hk_u).call (fun _ h =>
    h.elim (fun h1 => h1.elim (fun x => Or.inr (Or.inl (Or.inl (Or.inl x))))
      fun x => Or.inr (Or.inl (Or.inr (Or.inl (Or.inr x)))))
      fun x => Or.inr (Or.inr (Or.inl (Or.inr x)))) fun _ s₁ ho₁ _ => ?_
  have href₁ := lastSlotRef_of_unindex hv hinv hb hdel ho₁
  refine (fastSwapLastDownProg_framedTriple (lastLoc := bp.bktCount b - 1) ho₁.wf ho₁.ready
    ho₁.bp_inv ho₁.seed_bkt ho₁.seed_fp hb (hinv.bkt_le_capMax b hb) (by omega) (by omega)
    (fun _ => href₁) ho₁.hole).weaken subset_rfl fun _ s₂ ho₂ _ => ?_
  obtain ⟨_, _, hio₀⟩ := hinv.bp_inv
  obtain ⟨_, _, _, _, _, ht₁⟩ := ho₁.hole
  obtain ⟨ct₂, ot₂, mc₂, mo₂, mb₂, ht₂⟩ := ho₂.hole
  have hfm1 := ho₁.fast_meta
  have hc02 := (RelocMetaCore.of_eq hfm1).trans ho₂.meta_core
  have htd2 := ho₂.try_delta
  obtain ⟨hsi_ne, hsi_le, hsi_no⟩ := ho₂.shadowIns_delta
  rw [hfm1] at ht₁ htd2 hsi_ne hsi_le hsi_no
  refine ⟨⟨ho₂.wf, ho₂.frontier_eq.trans ho₁.frontier_eq, ho₂.ready, ho₂.bp_inv,
    ho₂.hdr_N.trans ho₁.hdr_N, ho₂.hdr_mode.trans ho₁.mode_zero, ho₂.seed_bkt, ho₂.seed_fp,
    outside_trans ho₁.frontier_eq ho₁.outside_pres ho₂.outside_pres, fun b' hb' l hl hne => by
      rw [ho₂.pair_at b' hb' l hl]
      by_cases hbd : b' = b ∧ l = delLoc
      · have hlt : delLoc < bp.bktCount b - 1 := by omega
        simp only [hbd.1, hbd.2, hlt, and_self, ↓reduceIte]
        exact pair_eq_of_io hv hinv.bp_inv ho₁.io_pres hb (by omega)
      · have h1 : ¬(b' = b ∧ l = delLoc ∧ delLoc < bp.bktCount b - 1) :=
          fun ⟨a, c, _⟩ => hbd ⟨a, c⟩
        rw [ite_eq_right h1, ite_eq_right hbd]
        exact pair_eq_of_io hv hinv.bp_inv ho₁.io_pres hb' hl,
    fun hup => SlotIoLayout.partner_trans (fl.io.partner_congr_of_outside
      (hv.io_valid.hwEq ▸ hv.io_valid.hw) hio₀ ho₁.io_pres hup) (ho₂.paged hup),
    fun _ hp => bufRemoveProv_of_steps ho₁.cur_slot_mono
      (by simpa only [hfm1] using ho₂.cur_slot_prov) ht₁.cur_mem_rep ht₁.cur_valid ht₁.cur_sound
      (by simpa only [hc02.curBufRole] using ht₂.cur_mem_rep) ht₂.cur_valid hp,
    fun hsub _ hp =>
      let ⟨hvo₁, _⟩ := ht₁.old_valid_half hsub
      let ⟨hvo₂, _⟩ := ht₂.old_valid_half (hc02.subStep.trans_lt hsub)
      bufRemoveProv_of_steps ho₁.old_slot_mono
        (by simpa only [hfm1] using ho₂.old_slot_prov) ht₁.old_mem_rep hvo₁ (hole_old_sound ht₁)
        (by simpa only [hc02.curBufRole] using ht₂.old_mem_rep) hvo₂ hp⟩,
    hc02, hsi_ne, hsi_le, fun h0 => hsi_no (by rwa [congrFun hc02.shadowCode b]),
    relocTryDelta_transport (by omega) (ho₁.key_eq b hb) rfl rfl rfl htd2,
    ⟨ct₂, ot₂, mc₂, mo₂, mb₂, ht₂⟩⟩

private theorem hole_of_promote {m₀ m₁ : ℕ → ℕ} {fm₀ : FastEpochMeta}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hb : b < numBucketsWhp fl.N) (hcnt_pos : 0 < bp.bktCount b)
    (hd : fm₀.shadowCode b = bp.bktCount b)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ fm₀ b (bp.bktCount b - 1) true
      curTr oldTr mapCur mapOld mapBTree)
    (hkey : ∀ b' < numBucketsWhp fl.N, ∀ l < bp.bktCount b',
      fastKeyAt fl bp θ_bkt m₁ b' l = fastKeyAt fl bp θ_bkt m₀ b' l)
    (htr : ∀ r tr, (fl.trieL.toBufRt r).MemRep tr m₀ → (fl.trieL.toBufRt r).MemRep tr m₁)
    (hbt : RemBtAllPres fl m₀ m₁) :
    TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₁
      { fm₀ with
        curRole := Function.update fm₀.curRole b (shadowRoleOf (fm₀.curRole b))
        curIns := Function.update fm₀.curIns b (fm₀.shadowIns b)
        shadowIns := Function.update fm₀.shadowIns b 0
        shadowCode := Function.update fm₀.shadowCode b 0 }
      b (bp.bktCount b - 1) true curTr oldTr mapCur mapOld mapBTree := by
  have hnz : fm₀.shadowCode b ≠ 0 := hd.symm ▸ hcnt_pos.ne'
  have hsi := shadowIns_le_five ht hb hnz
  have hL : 0 < slabScale fl.N ^ 12 := Nat.pow_pos (slabScale_pos fl.N)
  refine tierInvHole_of_tail (tp := fm₀.tryPos) ht hkey htr (fun b' hb' => ?_) (fun b' hb' => ?_)
    (fun b' hb' hsc => ?_) (fun hta => ?_)
  · have hm := ht.bkt_meta_bounds b' hb'
    by_cases hbb : b' = b
    · subst hbb
      refine ⟨hm.bktSalt_lt, ?_, ?_, fun _ _ => ?_⟩ <;> simp only [Function.update_self]
      · exact (shadowRoleOf_lt_and_ne _).1
      all_goals omega
    · refine bkt_meta_of_lanes hm rfl ?_ ?_ ?_ rfl rfl <;> update_simp
  · by_cases hbb : b' = b
    · subst hbb
      simp only [Function.update_self]
      obtain ⟨_, _, _, _, slS, sm, hrS, hvS, heq⟩ := ht.shadow b' hb' hnz
      have hsm : sm = mapBTree b' := funext fun fp => by
        rw [heq fp]
        cases hm : mapBTree b' fp with
        | none => rfl
        | some l' =>
          obtain ⟨hl', hne, _⟩ := ht.bt_sound b' hb' fp l' hm
          exact ite_eq_left (by omega)
      exact ⟨slS, hbt b' hb' _ (shadowRoleOf_lt_and_ne _).1 _ hrS, hsm ▸ hvS⟩
    · simp only [Function.update_of_ne hbb]
      exact bt_valid_of_bt hbt hb' (ht.bkt_meta_bounds b' hb').curRole_lt (ht.bt_valid b' hb')
  · have hbb : b' ≠ b := fun he => hsc (by simp only [he, Function.update_self])
    simp only [Function.update_of_ne hbb] at hsc
    obtain ⟨h1, h2, h3, h4, hsl⟩ := ht.shadow b' hb' hsc
    simp only [Function.update_of_ne hbb, hbb, and_false, ↓reduceIte] at h3 h4 ⊢
    exact ⟨h1, h2, h3, h4, shadowSliceOk_of_bt (hbt b' hb' _ (shadowRoleOf_lt_and_ne _).1) hsl⟩
  · obtain ⟨hsub, hb_t, hs_t, htp, hsc_t, hbd, slT, tm, hrT, hvT, hmap⟩ := ht.try_ok hta
    have hne : fm₀.tryBkt ≠ b := fun he => hnz (he ▸ hsc_t)
    refine ⟨hsub, hb_t, hs_t, htp, by simpa only [Function.update_of_ne hne] using hsc_t, hbd,
      slT, tm, ?_, hvT, hmap.congr_key fun l' hlt _ => hkey _ hb_t l' (hlt.trans_le htp)⟩
    simpa only [Function.update_of_ne hne] using hbt _ hb_t _ (tryRoleOf_lt_and_ne _).1 _ hrT

private theorem fastPromoteShadowIfDone_ft {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hsys : fl.sysL.StateInv bp 0 s₀.mem) (hsb : RemBktSeed fl θ_bkt s₀.mem)
    (hsf : RemFpSeed fl θ_fp s₀.mem) (hb : b < numBucketsWhp fl.N) (hcnt_pos : 0 < bp.bktCount b)
    (ht : TierInvHole slackCur fl bp θ_bkt θ_fp s₀.mem b (bp.bktCount b - 1) true) :
    Memory.FramedTriple w s₀ (fastPromoteShadowIfDoneProg ⟨fl.pBase, b, bp.bktCount b⟩) 63
      fl.mp.bktMetaReg fun _ t =>
        TailStepOut fl bp w θ_bkt θ_fp s₀ t ∧
        extractFastMeta fl t.mem = promoteMeta (extractFastMeta fl s₀.mem) b (bp.bktCount b) ∧
        (extractFastMeta fl t.mem).shadowCode b ≠ bp.bktCount b ∧
        TierInvHole slackCur fl bp θ_bkt θ_fp t.mem b (bp.bktCount b - 1) true := by
  have hl15 := fastReadBktLaneProg_framedTriple hr hb (by decide : 15 < 16)
  have hlanes :
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
        s₀.mem (16 * b + 15) = (extractFastMeta fl s₀.mem).shadowCode b ∧
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
        s₀.mem (16 * b + 14) = (extractFastMeta fl s₀.mem).shadowIns b := by
    simp only [extractFastMeta, hb, ↓reduceIte, and_self]
  unfold fastPromoteShadowIfDoneProg
  dsimp only
  refine Memory.FramedTriple.mono (c := 7 + (7 + (7 + (0 + 42)))) ?_ (by decide) fun _ _ => id
  framed_triple_step
  rw [hlanes.1]
  by_cases hd : (extractFastMeta fl s₀.mem).shadowCode b = bp.bktCount b
  · rw [ite_eq_left hd]
    obtain ⟨ct, ot, mc, mo, mb, htw⟩ := ht
    have hl12 := fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)
    have hl14 := fastReadBktLaneProg_framedTriple hr hb (by decide : 14 < 16)
    iterate 2 framed_triple_step
    rw [readPacked_curRole_eq hb, hlanes.2]
    have hsrp := shadowRoleProg_ft (w := w) (r := (extractFastMeta fl s₀.mem).curRole b) (s := s₀)
    framed_triple_step
    obtain ⟨_, _, _, h8, _⟩ := large_bounds_lt_n_max hr.1.thresh_le
    have h4 := four_le_of_whpThreshold_le hr.1.thresh_le
    have hsr := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)).1
    have hsi5 := shadowIns_le_five htw hb (hd.symm ▸ hcnt_pos.ne')
    have hcom := fastCommitShadowProg_framedTriple
      (args := ⟨fl.pBase, b, shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b),
        (extractFastMeta fl s₀.mem).shadowIns b⟩) hwf hr rfl hb
      (hsr.le.trans (by omega)) (hsi5.trans (by omega))
    obtain ⟨_, t, -, ht_eq, hcom_eq, hmod, hwt, hft, hrt, hfm, hsl⟩ := hcom.exists_eq
    dsimp only at hfm hsl
    have hout (a) (ha : a ∉ fl.mp.bktMetaReg) : t.mem a = s₀.mem a := by
      rw [← ht_eq, ← clientState_width w]
      exact hcom.mem_eq_of_frontier_eq (by
        rw [clientState_width w, ht_eq]
        exact hft) a ha
    have hsl12 : BktSlotsPres fl 12 s₀.mem t.mem := fun sl hs hm =>
      hsl sl hs (by omega) (by omega) (by omega) (by omega)
    have hst := TailStepOut.of_mod hr.1 hsys hsb hsf (hmod.mono Set.subset_union_left)
      (fun sl hs hm => hsl12 sl hs (by omega)) hwt hft hrt
    have hhp := hole_of_promote hb hcnt_pos hd htw hst.key_eq hst.trie_memRep
      fun _ hb' _ hr' _ => bktMeta_mod_preserves_btree hr.1 hb' hr' hout hsl12
    rw [← hfm] at hhp
    exact Memory.FramedTriple.call_eq_tail hcom_eq subset_rfl
      ⟨hst, by simp only [hfm, promoteMeta, hd, ↓reduceIte],
        by simpa only [hfm, Function.update_self] using hcnt_pos.ne, ⟨ct, ot, mc, mo, mb, hhp⟩⟩
  · rw [ite_eq_right hd]
    exact Memory.FramedTriple.pure ⟨TailStepOut.refl hwf hr hsys hsb hsf,
      by simp only [promoteMeta, hd, ↓reduceIte], hd, ht⟩

private theorem hole_of_clamp {m₀ m₁ : ℕ → ℕ} {fm₀ : FastEpochMeta}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hc : fm₀.tryAct = 1 ∧ fm₀.tryBkt = b ∧ fm₀.tryPos = bp.bktCount b)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ fm₀ b (bp.bktCount b - 1) true
      curTr oldTr mapCur mapOld mapBTree)
    (hkey : ∀ b' < numBucketsWhp fl.N, ∀ l < bp.bktCount b',
      fastKeyAt fl bp θ_bkt m₁ b' l = fastKeyAt fl bp θ_bkt m₀ b' l)
    (htr : ∀ r tr, (fl.trieL.toBufRt r).MemRep tr m₀ → (fl.trieL.toBufRt r).MemRep tr m₁)
    (hbt : RemBtAllPres fl m₀ m₁) :
    TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₁ { fm₀ with tryPos := bp.bktCount b - 1 }
      b (bp.bktCount b - 1) true curTr oldTr mapCur mapOld mapBTree := by
  obtain ⟨hact, htb, htp_eq⟩ := hc
  refine tierInvHole_of_tail (tp := bp.bktCount b - 1) (cr := fm₀.curRole) (ci := fm₀.curIns)
    (si := fm₀.shadowIns) (sc := fm₀.shadowCode) ht hkey htr
    (fun b' hb' => bkt_meta_of_lanes (ht.bkt_meta_bounds b' hb') rfl rfl rfl rfl rfl rfl)
    (fun x hx => bt_valid_of_bt hbt hx (ht.bkt_meta_bounds x hx).curRole_lt (ht.bt_valid x hx))
    (fun b' hb' hsc => let ⟨h1, h2, h3, h4, hsl⟩ := ht.shadow b' hb' hsc
      ⟨h1, h2, h3, h4, shadowSliceOk_of_bt (hbt b' hb' _ (shadowRoleOf_lt_and_ne _).1) hsl⟩)
    fun _ => ?_
  obtain ⟨hsub, hb_t, hs_t, htp, hsc_t, hbd, slT, tm, hrT, hvT, hmap⟩ := ht.try_ok hact
  have hmap' := hmap.congr_key fun l' hlt _ => hkey _ hb_t l' (hlt.trans_le htp)
  dsimp only
  refine ⟨hsub, hb_t, hs_t, by omega, hsc_t, ?_, slT, tm,
    hbt _ hb_t _ (tryRoleOf_lt_and_ne _).1 _ hrT, hvT,
    fun fp l' hm => let ⟨hlt, hne, rest⟩ := hmap'.1 fp l' hm
      ⟨by omega, hne, rest⟩, fun l' hlt hne => hmap'.2 l' (by omega) hne⟩
  rw [ite_eq_left (And.intro (rfl : true = true) htb), htb]
  omega

private theorem fastClampTryPos_ft {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hsys : fl.sysL.StateInv bp 0 s₀.mem) (hsb : RemBktSeed fl θ_bkt s₀.mem)
    (hsf : RemFpSeed fl θ_fp s₀.mem) (hcnt_pos : 0 < bp.bktCount b)
    (hcnt_le : bp.bktCount b ≤ capMaxWhp fl.N)
    (ht : TierInvHole slackCur fl bp θ_bkt θ_fp s₀.mem b (bp.bktCount b - 1) true) :
    Memory.FramedTriple w s₀ (fastClampTryPosProg ⟨fl.pBase, b, bp.bktCount b⟩) 8
      {fl.metaBase + 9} fun _ t =>
        TailStepOut fl bp w θ_bkt θ_fp s₀ t ∧
        extractFastMeta fl t.mem = clampMeta (extractFastMeta fl s₀.mem) b (bp.bktCount b) ∧
        ¬((extractFastMeta fl t.mem).tryAct = 1 ∧ (extractFastMeta fl t.mem).tryBkt = b ∧
          (extractFastMeta fl t.mem).tryPos = bp.bktCount b) ∧
        TierInvHole slackCur fl bp θ_bkt θ_fp t.mem b (bp.bktCount b - 1) true ∧
        (∀ (fm₀ : FastEpochMeta) (m₀ : ℕ → ℕ),
          (extractFastMeta fl s₀.mem).tryAct = fm₀.tryAct →
          (extractFastMeta fl s₀.mem).tryBkt = fm₀.tryBkt →
          RelocTryDelta fl bp θ_bkt θ_fp m₀ b delLoc (bp.bktCount b - 1)
            fm₀ (extractFastMeta fl s₀.mem) →
          if fm₀.tryAct = 1 ∧ fm₀.tryBkt = b ∧ fm₀.tryPos = bp.bktCount b then
            (extractFastMeta fl t.mem).trySalt = fm₀.trySalt ∧
              (extractFastMeta fl t.mem).tryPos = bp.bktCount b - 1
          else
            RelocTryDelta fl bp θ_bkt θ_fp m₀ b delLoc (bp.bktCount b - 1)
              fm₀ (extractFastMeta fl t.mem)) := by
  have hm6 := fastReadMetaProg_framedTriple hr (by decide : 6 < 18)
  have hm7 := fastReadMetaProg_framedTriple hr (by decide : 7 < 18)
  have hm9 := fastReadMetaProg_framedTriple hr (by decide : 9 < 18)
  unfold fastClampTryPosProg
  dsimp only
  refine Memory.FramedTriple.mono (c := 2 + (2 + (2 + 2))) ?_ (by decide) fun _ _ => id
  iterate 3 framed_triple_step
  by_cases hc : (extractFastMeta fl s₀.mem).tryAct = 1 ∧
      (extractFastMeta fl s₀.mem).tryBkt = b ∧ (extractFastMeta fl s₀.mem).tryPos = bp.bktCount b
  · rw [ite_eq_left (show s₀.mem (fl.metaBase + 6) = 1 ∧ s₀.mem (fl.metaBase + 7) = b ∧
      s₀.mem (fl.metaBase + 9) = bp.bktCount b from hc)]
    obtain ⟨_, _, _, h8, _⟩ := large_bounds_lt_n_max hr.1.thresh_le
    unfold capMaxWhp at hcnt_le
    obtain ⟨ct, ot, mc, mo, mb, htw⟩ := ht
    refine (writeMeta_scalar_step (off := 9) (val := bp.bktCount b - 1) hr hwf (by decide)
      (by fits [hr.1.fits_U, hr.1.N_le_U])).weaken subset_rfl
      fun _ t ⟨hwt, hft, hrt, hsl, hbt, hfm⟩ hmod => ?_
    simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm
    have hst := TailStepOut.of_mod hr.1 hsys hsb hsf (hmod.mono Set.subset_union_right)
      (fun sl hs hm => hsl sl hs (by omega)) hwt hft hrt
    have hhc := hole_of_clamp hc htw hst.key_eq hst.trie_memRep hbt
    rw [← hfm] at hhc
    have htp' : (extractFastMeta fl t.mem).tryPos = bp.bktCount b - 1 :=
      congrArg FastEpochMeta.tryPos hfm
    refine ⟨hst, by simp only [hfm, clampMeta, hc, and_self, ↓reduceIte], fun ⟨_, _, h⟩ => by omega,
      ⟨ct, ot, mc, mo, mb, hhc⟩, fun fm₀ _ hta htb htd => ?_⟩
    rcases htd with ⟨hsa, hpo⟩ | ⟨_, _, _, _, _, h0, _⟩
    · rw [ite_eq_left (show fm₀.tryAct = 1 ∧ fm₀.tryBkt = b ∧
        fm₀.tryPos = bp.bktCount b by omega), hfm]
      exact ⟨hsa, rfl⟩
    · omega
  · rw [ite_eq_right (show ¬(s₀.mem (fl.metaBase + 6) = 1 ∧ s₀.mem (fl.metaBase + 7) = b ∧
      s₀.mem (fl.metaBase + 9) = bp.bktCount b) from hc)]
    refine Memory.FramedTriple.pure ⟨TailStepOut.refl hwf hr hsys hsb hsf,
      by simp only [clampMeta, hc, ↓reduceIte], hc, ht, fun _ _ hta htb htd => ?_⟩
    split_ifs with h0
    · exfalso
      rcases htd with ⟨_, hpo⟩ | ⟨_, _, _, hle, _⟩ <;> omega
    · exact htd

private theorem fastPrepPop_ft {s₀ : Memory.State} (u : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp 0 θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hdel : delLoc < bp.bktCount b)
    (hk_u : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = u.val) :
    Memory.FramedTriple w s₀ (fastPrepPopProg ⟨fl.pBase, b, delLoc, u.val, bp.bktCount b⟩)
      ((6677 + 30 * cTabWhp fl.c + 10 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + (63 + 8))
      (fastRemoveAtFrame fl) fun _ t =>
        PrepPopOut slackCur fl bp w b delLoc θ_bkt θ_fp s₀ t := by
  have hpos : 0 < bp.bktCount b := Nat.zero_lt_of_lt hdel
  unfold fastPrepPopProg
  refine (fastUnindexSwap_ft u hwf hv hinv hb hdel hk_u).call (c₂ := 63 + 8)
    Set.subset_union_right fun _ s₂ hu _ => ?_
  refine (fastPromoteShadowIfDone_ft hu.wf hu.ready hu.bp_inv hu.seed_bkt hu.seed_fp hb hpos
    hu.hole).call (c₂ := 8) (fun _ h => Or.inl (bktMeta_sub_fp h))
    fun _ s₃ ⟨hs₃, hfm₃, hsc₃, ht₃⟩ _ => ?_
  refine (fastClampTryPos_ft (delLoc := delLoc) hs₃.wf hs₃.ready hs₃.bp_inv hs₃.seed_bkt
    hs₃.seed_fp hpos (hinv.bkt_le_capMax b hb) ht₃).weaken
    (fun _ h => Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h)))))))
    fun _ s₄ ⟨hs₄, hfm₄, htp₄, ht₄, htd₄⟩ _ => ?_
  have hfm : extractFastMeta fl s₄.mem =
      clampMeta (promoteMeta (extractFastMeta fl s₂.mem) b (bp.bktCount b)) b (bp.bktCount b) :=
    hfm₄.trans (congrArg (fun m => clampMeta m b (bp.bktCount b)) hfm₃)
  have hmc := hu.meta_core
  have hsc2 := congrFun hmc.shadowCode b
  have hne_l {b'} (hne : b' ≠ b) := promote_clamp_lanes hfm fun c => hne c.1
  exact ⟨(hu.toPrepState.step hs₃).step hs₄,
    ⟨(congrArg FastEpochMeta.curBufRole hfm).trans hmc.curBufRole,
      (congrArg FastEpochMeta.subStep hfm).trans hmc.subStep,
      (congrArg FastEpochMeta.drainPos hfm).trans hmc.drainPos,
      (congrArg FastEpochMeta.tryAct hfm).trans hmc.tryAct,
      (congrArg FastEpochMeta.tryBkt hfm).trans hmc.tryBkt,
      (congrArg FastEpochMeta.bktSalt hfm).trans hmc.bktSalt,
      fun _ h => (hne_l h).cr.trans (congrFun hmc.curRole _),
      fun _ h => (hne_l h).ci.trans (congrFun hmc.curIns _),
      fun _ h => (hne_l h).si.trans (hu.si_ne _ h),
      fun _ h => (hne_l h).sc.trans (congrFun hmc.shadowCode _),
      fun hd => by simp only [hfm, clampMeta, promoteMeta, hsc2.trans hd, ↓reduceIte,
        Function.update_self],
      fun hn => let hl := promote_clamp_lanes hfm (b' := b) fun c => hn (hsc2.symm.trans c.2)
        ⟨hl.sc.trans hsc2, hl.ci.trans (congrFun hmc.curIns b), hl.si.trans_le hu.si_le,
          fun h0 => hl.si.trans (hu.si_noop h0)⟩,
      htd₄ _ _ ((congrArg FastEpochMeta.tryAct hfm₃).trans hmc.tryAct)
        ((congrArg FastEpochMeta.tryBkt hfm₃).trans hmc.tryBkt)
        (relocTryDelta_transport (by omega) (fun _ _ => rfl) (congrArg FastEpochMeta.trySalt hfm₃)
          (congrArg FastEpochMeta.tryIns hfm₃) (congrArg FastEpochMeta.tryPos hfm₃) hu.try_delta)⟩,
    by simpa only [hfm₄, clampMeta] using hsc₃, htp₄, ht₄⟩

private theorem tiers_of_pop {bp' : BlockPoolState} {m₀ m₁ : ℕ → ℕ}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hbc_b : bp'.bktCount b = bp.bktCount b - 1)
    (hbc_ne : ∀ x ≠ b, bp'.bktCount x = bp.bktCount x)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₁)
      b (bp.bktCount b - 1) true curTr oldTr mapCur mapOld mapBTree)
    (hsc_ne : (extractFastMeta fl m₁).shadowCode b ≠ bp.bktCount b)
    (htp_ne : ¬((extractFastMeta fl m₁).tryAct = 1 ∧ (extractFastMeta fl m₁).tryBkt = b ∧
      (extractFastMeta fl m₁).tryPos = bp.bktCount b))
    (htr : ∀ r tr, (fl.trieL.toBufRt r).MemRep tr m₀ → (fl.trieL.toBufRt r).MemRep tr m₁)
    (hbt : RemBtAllPres fl m₀ m₁)
    (hkey : ∀ b' < numBucketsWhp fl.N, ∀ l < bp'.bktCount b',
      fastKeyAt fl bp' θ_bkt m₁ b' l = fastKeyAt fl bp θ_bkt m₀ b' l) :
    FastEpochTiers slackCur fl bp' θ_bkt θ_fp m₁
      (fun b' hb' => (ht.bkt_meta_bounds b' hb').bktSalt_lt)
      curTr oldTr mapCur mapOld mapBTree := by
  have hos := hole_old_sound ht
  refine ⟨⟨htr _ _ ht.cur_mem_rep, ht.cur_valid,
      fun _ _ _ => buf_sound_pop hbc_b hbc_ne hkey ht.cur_sound⟩,
    ht.cur_item_le, ht.cur_node_le, htr _ _ ht.old_mem_rep, ?_,
    fun b' hb' => ⟨bt_valid_of_bt hbt hb' (ht.bkt_meta_bounds b' hb').curRole_lt
        (ht.bt_valid b' hb'), fun fp l' hm =>
      let ⟨hl', hne, u', hfp', hk', hd1, hd2⟩ := ht.bt_sound b' hb' fp l' hm
      let hl1 := (lt_pop_iff hbc_b hbc_ne).mpr ⟨hl', hne⟩
      ⟨hl1, u', hfp', (hkey b' hb' l' hl1).trans hk',
        fun _ _ h => ne_of_eq_of_ne (buf_key_eq_pop hbc_b hbc_ne hkey ht.cur_sound h) (hd1 _ _ h),
        fun _ _ h => ne_of_eq_of_ne (buf_key_eq_pop hbc_b hbc_ne hkey hos h) (hd2 _ _ h)⟩⟩,
    fun b' hb' l' hl' => let ⟨hl0, hne⟩ := (lt_pop_iff hbc_b hbc_ne).mp hl'
      let ⟨u', hk', htier⟩ := ht.complete b' hb' l' hl0 hne
      ⟨u', (hkey b' hb' l' hl').trans hk', htier⟩,
    fun b' hb' hsc => ?_, ht.tryAct_le, fun hta => ?_⟩
  · dsimp only
    by_cases hsub : (extractFastMeta fl m₁).subStep < qEpochWhp fl.N / 2
    · obtain ⟨h1, h2, h3, h4, h5, hsnd⟩ := ht.old_valid_half hsub
      exact (ite_eq_left hsub).mpr ⟨h1, h2, h3, h4, h5, fun _ _ _ hm =>
        ⟨(hsnd _ _ _ hm).1, buf_sound_pop hbc_b hbc_ne hkey hos hm⟩⟩
    · exact (ite_eq_right hsub).mpr (ht.old_clear_half hsub)
  · obtain ⟨hlt, hnt, hb1, hb2, hsl⟩ := ht.shadow b' hb' hsc
    rw [← bktCount_pop_eq hbc_b hbc_ne] at hb1 hb2
    have hle := le_pop_of_ne (b' := b') (k := (extractFastMeta fl m₁).shadowCode b') hbc_b hbc_ne
      (by omega) fun he => by rwa [he]
    exact ⟨by omega, hnt, hb1, hb2,
      shadowSliceOk_of_bt (hbt b' hb' _ (shadowRoleOf_lt_and_ne _).1) hsl⟩
  · obtain ⟨hsub, hb_t, hs_t, htp, hsc_t, hbd, slT, tm, hrT, hvT, htm1, htm2⟩ := ht.try_ok hta
    rw [← bktCount_pop_eq hbc_b hbc_ne] at hbd
    have htp_le := le_pop_of_ne hbc_b hbc_ne htp fun he hp => htp_ne ⟨hta, he, hp⟩
    exact ⟨hsub, hb_t, hs_t, htp_le, hsc_t, hbd, slT, tm,
      hbt _ hb_t _ (tryRoleOf_lt_and_ne _).1 _ hrT, hvT,
      fun fp l' hm => let ⟨h, _, u', hk', hmb, hf'⟩ := htm1 fp l' hm
        ⟨h, u', (hkey _ hb_t l' (h.trans_le htp_le)).trans hk', hmb, hf'⟩,
      fun l' h u' hk' => htm2 l' h ((lt_pop_iff hbc_b hbc_ne).mp (h.trans_le htp_le)).2 u'
        ((hkey _ hb_t l' (h.trans_le htp_le)).symm.trans hk')⟩

/-- `Memory.FramedTriple` specification for `fastRemoveAtProg`
(`cost ≤ fastRemoveAtCost fl.c`, `S = fastRemoveAtFrame fl`): for arbitrary `slackCur`, removes
live slot `(b, delLoc)` holding `u` from a zero-slack `FastEpochInvGen` state and establishes
`FastRemoveAtOut` on all hash seeds. -/
theorem fastRemoveAtProg_framedTriple {s₀ : Memory.State} (u : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp 0 θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hdel : delLoc < bp.bktCount b)
    (hk_u : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = u.val) :
    Memory.FramedTriple w s₀ (fastRemoveAtProg ⟨fl.pBase, b, delLoc, u.val⟩)
      (fastRemoveAtCost fl.c) (fastRemoveAtFrame fl) fun _ t =>
        FastRemoveAtOut slackCur fl bp w b delLoc θ_bkt θ_fp s_abs u s₀ t := by
  have hr := hinv.ready hv rfl
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
  have hcnt_ft := fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb
  have hpos : 0 < bp.bktCount b := Nat.zero_lt_of_lt hdel
  unfold fastRemoveAtProg
  dsimp only
  refine Memory.FramedTriple.mono (c := (30 + (((6677 + 30 * cTabWhp fl.c +
    10 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + (63 + 8)) + 8234)) + 1) ?_ (by
    unfold fastRemoveAtCost
    omega) fun _ _ => id
  framed_triple_step
  rw [h11, ite_eq_left hb]
  framed_triple_step
  rw [ite_eq_left hdel]
  refine (fastPrepPop_ft u hwf hv hinv hb hdel hk_u).call (c₂ := 8234) subset_rfl
    fun _ s₄ hp₄ _ => (fastBpPopBktBackProg_fastFramedTriple hp₄.wf hp₄.ready hp₄.bp_inv hb
      hpos).weaken (fun _ h => h.elim Or.inl fun x => Or.inr (Or.inl x)) fun _ t hp₅ _ => ?_
  obtain ⟨hrep₀, hbal₀, _⟩ := hinv.bp_inv
  obtain ⟨hrep₅, hbal₅, hio₅⟩ := hp₅.bp_inv
  obtain ⟨_, hpt₅, _⟩ := hp₅.ready
  obtain ⟨hsb₅, hsf₅⟩ := hp₅.frame.seeds hp₄.ready.1 hp₄.seed_bkt hp₄.seed_fp
  obtain ⟨hb_u, hq_u⟩ := (fastKeyAt_eq_iff hb u.val).mpr hk_u
  obtain ⟨ct, ot, mc, mo, mb, htw⟩ := hp₄.hole
  obtain ⟨hm, hsc, htp⟩ := And.intro hp₄.meta_out (And.intro hp₄.sc_ne hp₄.tp_ne)
  rw [← hp₅.frame.fast_meta] at htw hm hsc htp
  have hpair (b') (hb' : b' < numBucketsWhp fl.N) (l)
      (hl : l < (bp.stepPopBack b).1.bktCount b') :=
    let ⟨h0, hn⟩ := (lt_pop_iff hp₅.bktCount_self hp₅.bktCount_ne).mp hl
    (hp₅.pair_old b' hb' l hl).trans (hp₄.pair_at b' hb' l h0 hn)
  have hpg (hup) := SlotIoLayout.partner_trans_sub_one (hv.io_valid.hwEq ▸ hv.io_valid.hw) hio₅
    (fun _ _ => rfl) hup (hp₄.paged hup) (hp₅.paged hup).2
  exact ⟨hm, hp₅.wellFormed, hp₅.frontier_eq.trans hp₄.frontier_eq, hp₅.ready,
    ⟨hpt₅, hp₅.frame.hdr_N.trans hp₄.hdr_N, hp₅.frame.hdr_mode.trans hp₄.mode_zero, hsb₅, hsf₅,
      SlotIoLayout.slack_eq_of_unperm_eq (fun hup => (hp₄.paged hup).1) ▸ hp₅.bp_inv,
      fun b' hb' => le_trans (b := bp.bktCount b') (by
        rw [bktCount_pop_eq hp₅.bktCount_self hp₅.bktCount_ne]
        split_ifs <;> omega) (hinv.bkt_le_capMax b' hb'),
      poolRefines_bpSwapPop hrep₀.M_eq hrep₅.M_eq hbal₀.core hbal₅.core hinv.refines hdel hb_u hq_u
        hp₅.bktCount_self hp₅.bktCount_ne hpair, htw.role_lt, htw.subStep_lt,
      htw.bkt_meta_bounds, ct, ot, mc, mo, mb,
      tiers_of_pop hp₅.bktCount_self hp₅.bktCount_ne htw hsc htp hp₅.frame.trie_memRep
        (fun _ hb' _ hr' _ => hp₅.frame.bt_memRep hb' hr')
        (fun b' hb' l hl => by simp only [fastKeyAt, hp₅.pair_old b' hb' l hl])⟩,
    hp₅.nSide_eq, hp₅.bktCount_self, hp₅.bktCount_ne, fun b' hb' l hl => by
      simp only [fastKeyAt, hpair b' hb' l hl]
      split_ifs with h
      · rw [h.1]
      · rfl,
    outside_trans hp₄.frontier_eq hp₄.outside_pres hp₅.frame.outside_fast,
    fun hup => (hp₅.paged hup).1.trans (congrArg (fun p => (p.popBackSlot fl.io.side).1)
      (hp₄.paged hup).1), fun hup => (hpg hup).1, fun hup => (hpg hup).elim fun _ h => h.1,
    fun hup => (hpg hup).elim fun _ h => h.2, hp₄.cur_prov t.mem (hp₅.frame.trie_memRep _),
    fun hsub => hp₄.old_prov hsub t.mem (hp₅.frame.trie_memRep _)⟩

/-- `Memory.FramedTriple` specification for `fastPopAnyProg`
(`cost ≤ fastPopAnyCost fl.c`, `S = fastRemoveAtFrame fl`): on a non-empty zero-slack
`FastEpochInvGen` state (`0 < bp.nSide`, arbitrary `slackCur`), returns `(u.val, v.val)` for a
live entry (`s_abs u = some v`) and establishes `FastRemoveAtOut` for removing `u` at the tail
slot of bucket `(bp.ownerOf 0).1`. -/
theorem fastPopAnyProg_framedTriple {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp 0 θ_bkt θ_fp s₀.mem s_abs)
    (hpos : 0 < bp.nSide) :
    let b₀ := (bp.ownerOf 0).1
    Memory.FramedTriple w s₀ (fastPopAnyProg fl.pBase) (fastPopAnyCost fl.c)
      (fastRemoveAtFrame fl) fun res t =>
        ∃ (u : Fin fl.U) (v : Fin fl.V),
          res = (u.val, v.val) ∧ s_abs u = some v ∧
          FastRemoveAtOut slackCur fl bp w b₀ (bp.bktCount b₀ - 1) θ_bkt θ_fp s_abs u s₀ t := by
  dsimp only
  have hr := hinv.ready hv rfl
  obtain ⟨hrep, hbal, hio⟩ := hinv.bp_inv
  have hm10 := fastReadMetaProg_framedTriple hr (by decide : 10 < 18)
  have hns : s₀.mem (fl.metaBase + 10) = bp.nSide := hrep.hdr_nSide
  obtain ⟨hbM, hl_lt, _⟩ := hbal.core.ownerOf_bounds_and_toPhys hpos
  have hb₀ : (bp.ownerOf 0).1 < numBucketsWhp fl.N := lt_of_lt_of_eq hbM hrep.M_eq
  have hlast_lt : bp.bktCount (bp.ownerOf 0).1 - 1 < bp.bktCount (bp.ownerOf 0).1 := by omega
  obtain ⟨u, v, hu, hv_eq, _, hq_u, hs_u⟩ := hinv.bktSlot_refines hb₀ hlast_lt
  have hq_lt := hq_u.symm.trans_lt (keyQuotient_lt_two_pow_quotBitsWhp hv.N_le_U u)
  have how := fastBpOwnerOfZeroProg_framedTriple hr hrep hbal.core hpos
  have hcnt := fastReadBktCntProg_framedTriple hr hrep hb₀
  have hrd := fastBpReadAtProg_framedTriple hr ⟨hrep, hbal, hio⟩ hb₀ hlast_lt
  have hrec := (fastFeistelReconProg_framedTriple hr hq_lt hinv.seed_bkt
    (bkt := (bp.ownerOf 0).1)).mono le_rfl fun _ _ h => And.intro (h.1.trans hu.symm) h.2
  unfold fastPopAnyProg
  refine Memory.FramedTriple.mono (c := 2 + (46 + (30 + (58 +
    ((10 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + (fastRemoveAtCost fl.c + 0)))))) ?_ (by
    unfold fastPopAnyCost
    omega) fun _ _ => id
  framed_triple_step
  rw [hns, ite_eq_left hpos]
  iterate 4 framed_triple_step
  exact (fastRemoveAtProg_framedTriple u hwf hv hinv hb₀ hlast_lt hu.symm).call subset_rfl
    fun _ _ ho _ => Memory.FramedTriple.pure ⟨u, v, Prod.ext rfl hv_eq.symm, hs_u, ho⟩

end RemCtx

/-! ## Section 4: Parameter-Free `RealizesBounded .exact` Certificates -/

private def FastUnindexSwapPre (w : ℕ) (args : FastUnindexSwapArgs) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (u : Fin fl.U),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp 0 θ_bkt θ_fp s.mem s_abs ∧
    args.b < numBucketsWhp fl.N ∧ args.cnt = bp.bktCount args.b ∧
    args.delLoc < bp.bktCount args.b ∧ u.val = args.uVal ∧
    fastKeyAt fl bp θ_bkt s.mem args.b args.delLoc = u.val

private def FastPromotePre (w : ℕ) (args : FastRemTailArgs) (s : Memory.State) : Prop :=
  ∃ fl : FastEpochLayout, fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    args.b < numBucketsWhp fl.N

private def FastClampPre (w : ℕ) (args : FastRemTailArgs) (s : Memory.State) : Prop :=
  ∃ fl : FastEpochLayout, fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ 1 ≤ args.cnt

private theorem realizesBounded_fastUnindexSwap :
    RealizesBounded .exact fastUnindexSwapProg (WordEncoding.encode (α := FastUnindexSwapArgs))
      (WordEncoding.encode (α := Unit)) FastUnindexSwapPre (fun _ _ => 0) := by
  unfold fastUnindexSwapProg
  realize [realizesBounded_fastUnindexAt, realizesBounded_fastSwapLastDown]
  all_goals
    rcases d with ⟨pBase, b, delLoc, uVal, cnt⟩
    obtain ⟨sc, fl, bp, θb, θf, sa, u, rfl, hv, hinv, hb, hcnt, hdel, hu, hk⟩ := h
    dsimp only at hb hcnt hdel hu hk ⊢
    subst hcnt hu
    first
    | omega
    | exact ⟨sc, fl, bp, 0, θb, θf, sa, rfl, hv, hinv⟩
    | (obtain ⟨_, s₁, -, hs₁, -, -, ho₁⟩ :=
         (fastUnindexAtProg_framedTriple u hmem hv hinv hb hdel hk).exists_eq
       obtain ⟨uL, vL, h1, h2, h3, _⟩ := lastSlotRef_of_unindex hv hinv hb hdel ho₁
       rw [hs₁]
       exact ⟨sc, fl, bp, 0, θb, θf, rfl, ho₁.ready, ho₁.bp_inv, ho₁.seed_bkt, ho₁.seed_fp,
         hb, hinv.bkt_le_capMax b hb, show bp.bktCount b = bp.bktCount b - 1 + 1 by omega,
         fun _ => ⟨uL, vL, h1, h2, h3⟩, ho₁.hole⟩)

private theorem realizesBounded_fastPromoteShadowIfDone :
    RealizesBounded .exact fastPromoteShadowIfDoneProg (WordEncoding.encode (α := FastRemTailArgs))
      (WordEncoding.encode (α := Unit)) FastPromotePre (fun _ _ => 0) := by
  unfold fastPromoteShadowIfDoneProg
  realize [realizesBounded_fastReadBktLane, realizesBounded_shadowRole,
    realizesBounded_fastCommitShadow]
  all_goals
    rcases d with ⟨pBase, b, cnt⟩
    obtain ⟨fl, rfl, hr, hb⟩ := h
    dsimp only at hb ⊢
    have hl (k) (hk : k < 16) :=
      client_of_load_framedTriple (fastReadBktLaneProg_framedTriple hr hb hk)
    have hs (r : ℕ) :=
      (client_of_load_framedTriple (shadowRoleProg_ft (w := w) (r := r) (s := s))).2
    try simp only [(hl 15 (by decide)).2, (hl 12 (by decide)).2, (hl 14 (by decide)).2, hs]
    first | exact hr.1.fits_of_lt_2048 (by decide) | exact ⟨fl, rfl, hr⟩

private theorem realizesBounded_fastClampTryPos :
    RealizesBounded .exact fastClampTryPosProg (WordEncoding.encode (α := FastRemTailArgs))
      (WordEncoding.encode (α := Unit)) FastClampPre (fun _ _ => 0) := by
  unfold fastClampTryPosProg
  realize [realizesBounded_fastReadMeta, realizesBounded_fastWriteMeta]
  all_goals
    rcases d with ⟨pBase, b, cnt⟩
    obtain ⟨fl, rfl, hr, hcnt⟩ := h
    have hm (i) (hi : i < 18) := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr hi)
    try simp only [(hm 6 (by decide)).2, (hm 7 (by decide)).2, (hm 9 (by decide)).2]
    first | exact hr.1.fits_of_lt_2048 (by decide) | exact hcnt | exact ⟨fl, rfl, hr⟩

private theorem realizesBounded_fastPrepPop :
    RealizesBounded .exact fastPrepPopProg (WordEncoding.encode (α := FastUnindexSwapArgs))
      (WordEncoding.encode (α := Unit)) FastUnindexSwapPre (fun _ _ => 0) := by
  unfold fastPrepPopProg
  realize [realizesBounded_fastUnindexSwap, realizesBounded_fastPromoteShadowIfDone,
    realizesBounded_fastClampTryPos]
  all_goals
    first
    | exact h
    | (rcases d with ⟨pBase, b, delLoc, uVal, cnt⟩
       obtain ⟨_, fl, bp, _, _, _, u, rfl, hv, hinv, hb, hcnt, hdel, hu, hk⟩ := h
       dsimp only at hb hcnt hdel hu hk ⊢
       subst hcnt hu
       obtain ⟨_, s₂, -, hs₂, -, -, ho₂⟩ :=
         (fastUnindexSwap_ft u hmem hv hinv hb hdel hk).exists_eq
       rw [hs₂]
       first
       | exact ⟨fl, rfl, ho₂.ready, hb⟩
       | (obtain ⟨_, s₃, -, hs₃, -, -, ho₃, -⟩ :=
            (fastPromoteShadowIfDone_ft ho₂.wf ho₂.ready ho₂.bp_inv ho₂.seed_bkt ho₂.seed_fp
              hb (Nat.zero_lt_of_lt hdel) ho₂.hole).exists_eq
          rw [hs₃]
          exact ⟨fl, rfl, ho₃.ready, show 1 ≤ bp.bktCount b by omega⟩))

/-- Parameter-free `RealizesBounded .exact` certificate for `fastRemoveAtProg` (`¬ReadsWidth`,
`work = 0`) under `FastRemoveAtPre`. -/
theorem realizesBounded_fastRemoveAt :
    RealizesBounded .exact fastRemoveAtProg (WordEncoding.encode (α := FastUnindexArgs))
      (WordEncoding.encode (α := Unit)) FastRemoveAtPre (fun _ _ => 0) := by
  unfold fastRemoveAtProg
  realize [realizesBounded_fastReadBktCnt, realizesBounded_fastPrepPop,
    realizesBounded_fastBpPopBktBack]
  all_goals
    rcases d with ⟨pBase, b, delLoc, uVal⟩
    obtain ⟨sc, fl, bp, θb, θf, sa, rfl, hv, hinv, hk⟩ := h
    dsimp only at *
    have hr := hinv.ready hv rfl
    have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    first
    | exact hmem.fits_of_lt_frontier (by omega)
    | (have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
       simp only [h11] at *
       have hb : b < numBucketsWhp fl.N := by omega
       obtain ⟨hrep, hbal, _⟩ := hinv.bp_inv
       first
       | exact ⟨fl, bp, rfl, hr, hrep, hbal.core, hb⟩
       | (have hcnt := client_of_load_framedTriple (fastReadBktCntProg_framedTriple hr hrep hb)
          simp only [StateTransitionSpec.clientResult, hcnt.1, hcnt.2] at *
          have hdel : delLoc < bp.bktCount b := by omega
          obtain ⟨u, _, hu, _⟩ := hinv.bktSlot_refines hb hdel
          have hu_eq : u.val = uVal := hu.trans (hk hb hdel)
          first
          | exact ⟨sc, fl, bp, θb, θf, sa, u, rfl, hv, hinv, hb, rfl, hdel, hu_eq, hu.symm⟩
          | (obtain ⟨_, s₄, -, hs₄, -, -, ho₄⟩ :=
               (fastPrepPop_ft u hmem hv hinv hb hdel hu.symm).exists_eq
             rw [← hu_eq, hs₄]
             exact ⟨fl, bp, rfl, ho₄.ready, ho₄.bp_inv, hb, Nat.zero_lt_of_lt hdel⟩)))

/-- Parameter-free `RealizesBounded .exact` certificate for `fastPopAnyProg` (`¬ReadsWidth`,
`work = 0`) under `FastEpochZeroSlackPre`. -/
theorem realizesBounded_fastPopAny :
    RealizesBounded .exact fastPopAnyProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ × ℕ)) FastEpochZeroSlackPre (fun _ _ => 0) := by
  unfold fastPopAnyProg
  realize [realizesBounded_fastReadMeta, realizesBounded_fastBpOwnerOfZero,
    realizesBounded_fastReadBktCnt, realizesBounded_fastBpReadAt,
    realizesBounded_fastFeistelRecon, realizesBounded_fastRemoveAt]
  all_goals
    obtain ⟨slackCur, fl, bp, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have hpp : FastProgPre w fl.pBase s := ⟨fl, rfl, hr⟩
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | with_reducible exact hpp
    | (obtain ⟨hrep, hbal, hio⟩ := hinv.bp_inv
       have hm10 := client_of_load_framedTriple
         (fastReadMetaProg_framedTriple hr (by decide : 10 < 18))
       have hns : s.mem (fl.metaBase + 10) = bp.nSide := hrep.hdr_nSide
       simp only [StateTransitionSpec.clientResult, hm10.1, hm10.2, hns] at *
       have hpos : 0 < bp.nSide := by omega
       first
       | exact ⟨fl, bp, rfl, hr, hrep, hbal.core, hpos⟩
       | (obtain ⟨hbM, hl_lt, _⟩ := hbal.core.ownerOf_bounds_and_toPhys hpos
          have hb₀ : (bp.ownerOf 0).1 < numBucketsWhp fl.N := lt_of_lt_of_eq hbM hrep.M_eq
          have hlast_lt : bp.bktCount (bp.ownerOf 0).1 - 1 < bp.bktCount (bp.ownerOf 0).1 := by
            omega
          obtain ⟨u, _, _, _, _, hq_u, _⟩ := hinv.bktSlot_refines hb₀ hlast_lt
          have hq_lt := hq_u.symm.trans_lt (keyQuotient_lt_two_pow_quotBitsWhp hv.N_le_U u)
          have how := client_of_load_framedTriple
            (fastBpOwnerOfZeroProg_framedTriple hr hrep hbal.core hpos)
          have hcnt := client_of_load_framedTriple (fastReadBktCntProg_framedTriple hr hrep hb₀)
          have hrd := client_of_load_framedTriple
            (fastBpReadAtProg_framedTriple hr ⟨hrep, hbal, hio⟩ hb₀ hlast_lt)
          have hrec := client_of_load_framedTriple
            (fastFeistelReconProg_framedTriple hr hq_lt hinv.seed_bkt (bkt := (bp.ownerOf 0).1))
          simp only [how.1, how.2, hcnt.1, hcnt.2, hrd.1, hrd.2, hrec.1, hrec.2] at *
          first
          | omega
          | exact ⟨fl, bp, rfl, hr, hrep, hbal.core, hb₀⟩
          | exact ⟨fl, bp, rfl, hr, hrep, hbal.core, hb₀, hlast_lt⟩
          | exact ⟨slackCur, fl, bp, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, fun _ _ => rfl⟩))

/-! ## Section 5: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (u₀ : Fin fl.U) (v₀ : Fin fl.V) (b₀ : ℕ) (s₀ t₁ t₂ : Memory.State),
      let slack' :=
        if fl.io.usePaged = 0 ∨ (extractPageUnperm fl.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
      FastRemoveAtPre w ⟨fl.pBase, b₀, 0, u₀.val⟩ s₀ ∧
      FastEpochZeroSlackPre w fl.pBase s₀ ∧
      t₁ = (Memory.spec 0).clientState s₀ (fastRemoveAtProg ⟨fl.pBase, b₀, 0, u₀.val⟩) ∧
      (bp.stepPopBack b₀).1.bktCount b₀ = 0 ∧
      FastEpochInv fl (bp.stepPopBack b₀).1 slack' θ_bkt θ_fp t₁.mem (fun _ => none) ∧
      (Memory.spec 0).clientResult s₀ (fastPopAnyProg fl.pBase) = (u₀.val, v₀.val) ∧
      t₂ = (Memory.spec 0).clientState s₀ (fastPopAnyProg fl.pBase) ∧
      FastEpochInv fl (bp.stepPopBack (bp.ownerOf 0).1).1 slack' θ_bkt θ_fp t₂.mem
        (fun _ => none) := by
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₀, u₀, v₀, hv₀, hwf₀, _, hinv₀, hb₀, hbc1, -, -, -⟩ :=
    FastEpochInv.exists_one_slot_witness
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have huniq {u' v'} (hs : Function.update (fun _ : Fin fl.U => (none : Option (Fin fl.V)))
      u₀ (some v₀) u' = some v') : u' = u₀ ∧ v' = v₀ := by
    by_cases h : u' = u₀
    · rw [h, Function.update_self] at hs
      exact ⟨h, (Option.some.inj hs).symm⟩
    · exact absurd (hs.symm.trans (Function.update_of_ne h ..)) (Option.some_ne_none _)
  have hempty : Function.update (Function.update (fun _ : Fin fl.U => (none : Option (Fin fl.V)))
      u₀ (some v₀)) u₀ none = fun _ => none := funext fun x => by
    by_cases hx : x = u₀ <;> simp only [Function.update_apply, hx, ↓reduceIte]
  obtain ⟨u₁, _, hu1, _, _, _, hs1⟩ := hinv₀.bktSlot_refines hb₀ (hbc1 ▸ zero_lt_one)
  have hk₀ : fastKeyAt fl bp₁ θ_bkt s₀.mem b₀ 0 = u₀.val := ((huniq hs1).1 ▸ hu1).symm
  obtain ⟨_, t₁, -, hs_t₁, -, -, ho₁⟩ :=
    (fastRemoveAtProg_framedTriple u₀ hwf₀ hv₀ hinv₀ hb₀ (hbc1 ▸ zero_lt_one) hk₀).exists_eq
  obtain ⟨hrep, hbal, _⟩ := hinv₀.bp_inv
  have hpos : 0 < bp₁.nSide :=
    Nat.zero_lt_of_lt (hbal.core.toPhys_lt (hrep.M_eq.symm ▸ hb₀) (hbc1 ▸ zero_lt_one))
  obtain ⟨_, t₂, hr_t₂, hs_t₂, -, -, u₂, v₂, hres, hs₂, ho₂⟩ :=
    (fastPopAnyProg_framedTriple hwf₀ hv₀ hinv₀ hpos).exists_eq
  obtain ⟨hu2, hv2⟩ := huniq hs₂
  subst u₂ v₂
  exact ⟨w, fl, bp₁, θ_bkt, θ_fp, u₀, v₀, b₀, s₀, t₁, t₂,
    ⟨0, fl, bp₁, θ_bkt, θ_fp, _, rfl, hv₀, hinv₀, fun _ _ => hk₀⟩,
    ⟨0, fl, bp₁, θ_bkt, θ_fp, _, rfl, hv₀, hinv₀⟩,
    hs_t₁.symm, ho₁.bktCount_self.trans (by omega), hempty ▸ ho₁.inv,
    hr_t₂.trans hres, hs_t₂.symm, hempty ▸ ho₂.inv⟩

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      let bp₀ := BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs
      0 < numBucketsWhp fl.N ∧ bp₀.bktCount 0 = 0 ∧ bp₀.nSide = 0 ∧
      FastRemoveAtPre w ⟨fl.pBase, numBucketsWhp fl.N, 0, 0⟩ s₀ ∧
      (Memory.spec 0).clientState s₀
        (fastRemoveAtProg ⟨fl.pBase, numBucketsWhp fl.N, 0, 0⟩) = s₀ ∧
      FastRemoveAtPre w ⟨fl.pBase, 0, bp₀.bktCount 0, 0⟩ s₀ ∧
      (Memory.spec 0).clientState s₀
        (fastRemoveAtProg ⟨fl.pBase, 0, bp₀.bktCount 0, 0⟩) = s₀ ∧
      FastEpochZeroSlackPre w fl.pBase s₀ ∧
      (Memory.spec 0).clientResult s₀ (fastPopAnyProg fl.pBase) = (0, 0) ∧
      (Memory.spec 0).clientState s₀ (fastPopAnyProg fl.pBase) = s₀ := by
  obtain ⟨w, fl, θ_bkt, θ_fp, s₀, -, hv, -, hr, hinv, -, -, -⟩ :=
    FastEpochInv.exists_zero_witness
  set bp₀ := BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  have hbc0 : bp₀.bktCount 0 = 0 := Nat.zero_mul fl.mp.K
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
  have hcnt_ft := fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb0
  have hm10 := fastReadMetaProg_framedTriple hr (by decide : 10 < 18)
  have hns : s₀.mem (fl.metaBase + 10) = 0 := hinv.bp_inv.1.hdr_nSide
  have hrem_b : Memory.FramedTriple w s₀
      (fastRemoveAtProg ⟨fl.pBase, numBucketsWhp fl.N, 0, 0⟩) (0 + 1) ∅
      fun r t => r = () ∧ t = s₀ := by
    unfold fastRemoveAtProg
    dsimp only
    framed_triple_step
    rw [h11, ite_eq_right (Nat.lt_irrefl (numBucketsWhp fl.N))]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  have hrem_s : Memory.FramedTriple w s₀
      (fastRemoveAtProg ⟨fl.pBase, 0, bp₀.bktCount 0, 0⟩) ((30 + 0) + 1) ∅
      fun r t => r = () ∧ t = s₀ := by
    unfold fastRemoveAtProg
    dsimp only
    framed_triple_step
    rw [h11, ite_eq_left hb0]
    refine hcnt_ft.call (c₂ := 0) subset_rfl fun _ _ ⟨hr_eq, ht_eq⟩ _ => ?_
    rw [hr_eq, ht_eq, ite_eq_right (Nat.lt_irrefl (bp₀.bktCount 0))]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  have hpop : Memory.FramedTriple w s₀ (fastPopAnyProg fl.pBase) (2 + 0) ∅
      fun r t => r = (0, 0) ∧ t = s₀ := by
    unfold fastPopAnyProg
    framed_triple_step
    rw [hns, ite_eq_right (Nat.lt_irrefl 0)]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  obtain ⟨hpop_r, hpop_s⟩ := client_of_load_framedTriple hpop
  exact ⟨w, fl, s₀, hb0, hbc0, rfl,
    ⟨0, fl, bp₀, θ_bkt, θ_fp, fun _ => none, rfl, hv, hinv,
      fun h => absurd h (Nat.lt_irrefl _)⟩,
    (client_of_load_framedTriple hrem_b).2,
    ⟨0, fl, bp₀, θ_bkt, θ_fp, fun _ => none, rfl, hv, hinv,
      fun _ h => absurd h (Nat.lt_irrefl _)⟩,
    (client_of_load_framedTriple hrem_s).2,
    ⟨0, fl, bp₀, θ_bkt, θ_fp, fun _ => none, rfl, hv, hinv⟩,
    hpop_r, hpop_s⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
