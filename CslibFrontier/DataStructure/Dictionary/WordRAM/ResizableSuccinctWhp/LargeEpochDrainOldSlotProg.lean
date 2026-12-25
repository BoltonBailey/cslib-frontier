/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBpOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainOldInsertProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.CheckSlot

/-!
# Large-Epoch `BufOld` Slot Drain Step (`LargeEpochDrainOldSlotProg`)

Word-RAM realization ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) of the unified
per-slot `BufOld` drain dispatcher `drainOldSlotProg`, completing the incremental Tier-2 to Tier-3
migration pipeline during the first half of each sub-epoch (`subStep < qEpochWhp N / 2`) when
candidate salt search is inactive (`tryAct = 0`):

* When `oldTr.itemAlloc ≤ drainPos`, `drainOldSlotProg` is a read-only no-op.
* When `drainPos < oldTr.itemAlloc` and `bufCheckSlot oldTr drainPos = none`, `drainOldSlotProg`
  advances `drainPos := drainPos + 1`.
* When `bufCheckSlot oldTr drainPos = some (b, loc)`, `drainOldSlotProg` first executes eight
  shadow-compaction steps (`fastShadowSteps8Prog (pBase, b)`), then probes `BTree(b, curRole b)`
  for the slot's salted fingerprint:
  * On a miss, `drainOldInsertNoCollProg` inserts `(fp, loc)` into `BTree(b, curRole b)`,
    maintains the shadow slice, lazily deletes `rk` from `BufOld`, and advances `drainPos`.
  * On a hit (yielding a genuine distinct-key collision in bucket `b`), if `shadowCode b ≠ 0`
    the step stalls at the post-`fastShadowSteps8Prog` state, and if `shadowCode b = 0` it
    starts candidate salt search via `startTrySaltProg (pBase, b)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainOldSlotProg`: non-exposed
  `@[irreducible]` `BufOld` single-slot drain dispatcher
  (`cost ≤ 28615 + 36 * dTabWhp c * (cTabWhp c + 2) + 2 * cTabWhp c`, `¬ReadsWidth`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainOldSlotFrame`: static memory
  footprint modified by `drainOldSlotProg` (`fl.btL.OwnsAddr`, `BufOld` metadata, and scalar
  drain / try-salt header words).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.DrainOldSlotInactive`,
  `DrainOldSlotInserted`, `DrainOldSlotCollision`, `DrainOldSlotShadowStall`,
  `DrainOldSlotStartTry`, `DrainOldSlotPost`: named `Prop` postcondition structures capturing the
  4-way active drain outcomes, `FastEpochInvGen` preservation, and cross-region frames.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_drainOldSlot`:
  parameter-free `RealizesBounded .exact` certificate (`¬ReadsWidth`, `work = 0`) for
  `drainOldSlotProg` under `FastEpochInvPre`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainOldSlotProg_framedTriple`:
  `Memory.FramedTriple` specification for `drainOldSlotProg` preserving `FastEpochInvGen` on all
  hash seeds and establishing `DrainOldSlotPost`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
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

/-! ## Section 1: Program, Frame, and Postcondition Structures -/

private structure DrainOldActiveBodyArgs where
  pBase : ℕ
  oldRole : ℕ
  dp : ℕ
  b : ℕ
  loc : ℕ
  deriving DecidableEq

private word_enc_structure encDrainOldActiveBodyArgs : DrainOldActiveBodyArgs where
  pBase : wordWords, oldRole : wordWords, dp : wordWords, b : wordWords, loc : wordWords

private instance : WordEncoding DrainOldActiveBodyArgs := ⟨5, encDrainOldActiveBodyArgs⟩

private def drainOldActiveBodyProg : DrainOldActiveBodyArgs → Memory.Prog Unit
  | args => do
    let mCount ← Memory.read (args.pBase + 11)
    if args.b < mCount then do
      let cnt ← fastReadBktCntProg (args.pBase, args.b)
      if args.loc < cnt then do
        let (q, _v) ← fastBpReadAtProg (args.pBase, (args.b, args.loc))
        let uVal ← fastFeistelReconProg (args.pBase, (args.b, q))
        let rk ← fastRKeyProg (args.pBase, uVal)
        let bs ← fastReadBktLaneProg (args.pBase, (args.b, 5))
        let cRole ← fastReadBktLaneProg (args.pBase, (args.b, 12))
        let fp ← fastFpHashProg (args.pBase, (bs, uVal))
        let (hit, _loc') ← fastBTreeLookupProg ⟨args.pBase, args.b, cRole, fp⟩
        if hit = 0 then
          drainOldInsertNoCollProg ⟨args.pBase, args.oldRole, args.dp, rk, args.b, fp, args.loc⟩
        else do
          let sc ← fastReadBktLaneProg (args.pBase, (args.b, 15))
          if sc = 0 then
            startTrySaltProg (args.pBase, args.b)
          else
            pure ()
      else
        pure ()
    else
      pure ()

/-- Drain one `BufOld` item-log slot `drainPos` when `subStep < qEpochWhp N / 2` and `tryAct = 0`
(`cost ≤ 28615 + 36 * dTabWhp c * (cTabWhp c + 2) + 2 * cTabWhp c`, `¬ReadsWidth`). -/
@[irreducible] def drainOldSlotProg (pBase : ℕ) : Memory.Prog Unit := do
  let curR ← fastReadMetaProg (pBase, 3)
  let ss ← fastReadMetaProg (pBase, 4)
  let dp ← fastReadMetaProg (pBase, 5)
  let qMax ← Memory.read (pBase + 23)
  if curR < 2 ∧ ss < (qMax >>> 1) then do
    let ia ← fastBufItemAllocProg (pBase, 1 - curR)
    if ia ≤ qMax ∧ dp < ia then do
      let res ← fastBufCheckSlotProg ⟨pBase, 1 - curR, dp⟩
      if res.hit = 0 then
        fastWriteMetaProg ((pBase, 5), dp + 1)
      else do
        fastShadowSteps8Prog (pBase, res.b)
        drainOldActiveBodyProg ⟨pBase, 1 - curR, dp, res.b, res.loc⟩
    else
      pure ()
  else
    pure ()

/-- Static memory footprint modified by `drainOldSlotProg`: the 3-role B+-tree pool
`fl.btL.OwnsAddr` (covering `fl.mp.bktMetaReg`), `BufOld` metadata `(fl.trieL.toBufRt
oldRole).metaSet`, and scalar header words `2, 5, 6, 7, 8, 9`. -/
@[expose] def drainOldSlotFrame (fl : FastEpochLayout) (oldRole : ℕ) : Set ℕ :=
  fl.btL.OwnsAddr ∪ (fl.trieL.toBufRt oldRole).metaSet ∪
    {fl.metaBase + 2, fl.metaBase + 5, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8,
      fl.metaBase + 9}

/-- Case 1 outcome of `drainOldSlotProg`: slot `drainPos` in `oldTr` is inactive
(`bufCheckSlot = none`), `drainPos` advances by `1`, `tryAct = 0`, `oldTr` remains represented in
`BufOld`, and the per-bucket `shadowCode`, `shadowIns`, `curIns`, and `curRole` fields are
unchanged (candidate salt-search fields `tryBkt`, `trySalt`, `tryPos`, and `tryIns` are not
constrained here). -/
structure DrainOldSlotInactive (fl : FastEpochLayout) (oldTr : BufTrie)
    (s₀ t : Memory.State) : Prop where
  /-- Current `drainPos` slot in `BufOld` was already inactive. -/
  checkSlot_none : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = none
  /-- Drain cursor advanced by `1`. -/
  drainPos_eq : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s₀.mem).drainPos + 1
  /-- Candidate salt search remains inactive (`tryAct = 0`). -/
  tryAct_zero : (extractFastMeta fl t.mem).tryAct = 0
  /-- `BufOld` trie representation is unchanged. -/
  old_memRep :
    (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr t.mem
  /-- Per-bucket shadow compaction cursors are unchanged. -/
  shadowCode_eq : (extractFastMeta fl t.mem).shadowCode = (extractFastMeta fl s₀.mem).shadowCode
  /-- Per-bucket shadow insertion counters are unchanged. -/
  shadowIns_eq : (extractFastMeta fl t.mem).shadowIns = (extractFastMeta fl s₀.mem).shadowIns
  /-- Per-bucket active B+-tree insertion counters are unchanged. -/
  curIns_eq : (extractFastMeta fl t.mem).curIns = (extractFastMeta fl s₀.mem).curIns
  /-- Per-bucket active B+-tree slice roles are unchanged. -/
  curRole_eq : (extractFastMeta fl t.mem).curRole = (extractFastMeta fl s₀.mem).curRole

/-- Case 2 outcome of `drainOldSlotProg` (returned on the no-collision drain branch): records that
`BufOld` slot `drainPos` pointed to an in-bounds pool slot `(b, loc)` reconstructing key `u`,
`drainPos` advances by `1`, `tryAct = 0`, `BufOld` represents `oldTr` after `bufDelete` of `u`'s
reduced key, and every bucket `b' ≠ b` retains `curRole`, `curIns`, `shadowIns`, and `shadowCode`.
It does not separately expose a pre-state B+-tree miss or a direct B+-tree insertion witness;
continued 3-tier indexing of `s_abs` is carried by `DrainOldSlotPost.inv`. -/
structure DrainOldSlotInserted (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (oldTr : BufTrie)
    (b loc : ℕ) (u : Fin fl.U) (s₀ t : Memory.State) : Prop where
  /-- Target bucket lies below `numBucketsWhp fl.N`. -/
  b_lt : b < numBucketsWhp fl.N
  /-- Bucket-local slot lies below `bp.bktCount b`. -/
  loc_lt : loc < bp.bktCount b
  /-- `BufOld` slot `drainPos` pointed to `(b, loc)`. -/
  checkSlot_eq : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b, loc)
  /-- Pool slot `(b, loc)` reconstructs key `u`. -/
  key_eq : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val
  /-- Drain cursor advanced by `1`. -/
  drainPos_eq : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s₀.mem).drainPos + 1
  /-- Candidate salt search remains inactive (`tryAct = 0`). -/
  tryAct_zero : (extractFastMeta fl t.mem).tryAct = 0
  /-- `BufOld` trie representation reflects lazy deletion of `u`'s reduced key. -/
  old_memRep :
    (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep
      (bufDelete (cTabWhp fl.c) (bCharWhp fl.N) oldTr (fpReducedKey fl.c fl.U fl.N θ_fp u)) t.mem
  /-- Non-target buckets `b' ≠ b` retain `curRole`, `curIns`, `shadowIns`, and `shadowCode`. -/
  other_bkt : ∀ b' ≠ b,
    (extractFastMeta fl t.mem).curRole b' = (extractFastMeta fl s₀.mem).curRole b' ∧
    (extractFastMeta fl t.mem).curIns b' = (extractFastMeta fl s₀.mem).curIns b' ∧
    (extractFastMeta fl t.mem).shadowIns b' = (extractFastMeta fl s₀.mem).shadowIns b' ∧
    (extractFastMeta fl t.mem).shadowCode b' = (extractFastMeta fl s₀.mem).shadowCode b'

/-- Shared distinct-key fingerprint collision witness for `BufOld` slot `drainPos` pointing to
`(b, loc)` (reconstructing key `u`) with `b < numBucketsWhp fl.N` and
`bktSalt b < sMaxWhp fl.c fl.N`: records that `u` and `v` are two distinct keys live in `s_abs`
that both hash to bucket `b` and have equal `fpHash` under `bktSalt b`. It does not record a pool
slot for `v` or a hit in the active B+-tree (see `DrainOldSlotStartTry.lookup_hit` for the
conditional pre-state lookup guarantee). -/
structure DrainOldSlotCollision (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (oldTr : BufTrie)
    (b loc : ℕ) (u v : Fin fl.U) (s₀ : Memory.State) : Prop where
  /-- Target bucket lies below `numBucketsWhp fl.N`. -/
  b_lt : b < numBucketsWhp fl.N
  /-- Active salt of bucket `b` lies below `sMaxWhp fl.c fl.N`. -/
  bktSalt_lt : (extractFastMeta fl s₀.mem).bktSalt b < sMaxWhp fl.c fl.N
  /-- `BufOld` slot `drainPos` pointed to `(b, loc)`. -/
  checkSlot_eq : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b, loc)
  /-- Pool slot `(b, loc)` reconstructs key `u`. -/
  key_eq : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val
  /-- Colliding keys `u` and `v` are distinct. -/
  ne : u ≠ v
  /-- Key `u` is present in the abstract dictionary `s_abs`. -/
  u_live : s_abs u ≠ none
  /-- Key `v` is present in the abstract dictionary `s_abs`. -/
  v_live : s_abs v ≠ none
  /-- Key `u` hashes to bucket `b`. -/
  u_bkt : feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val = b
  /-- Key `v` hashes to bucket `b`. -/
  v_bkt : feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) v.val = b
  /-- Keys `u` and `v` collide under bucket `b`'s active fingerprint salt. -/
  fp_eq :
    fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).bktSalt b, bktSalt_lt⟩ u =
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).bktSalt b, bktSalt_lt⟩ v

/-- Case 3 outcome of `drainOldSlotProg`: records a `DrainOldSlotCollision` witness for `(b, loc)`,
that `t` equals the state after `fastShadowSteps8Prog (fl.pBase, b)` with `shadowCode b ≠ 0`,
`tryAct = 0`, unchanged `drainPos`, `oldTr` still represented in `BufOld`, and unchanged
`curRole`, `curIns`, `shadowIns`, and `shadowCode` on every bucket `b' ≠ b`. -/
structure DrainOldSlotShadowStall (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (oldTr : BufTrie)
    (b loc : ℕ) (u v : Fin fl.U) (s₀ t : Memory.State) : Prop where
  /-- Genuine distinct-key fingerprint collision witness in bucket `b`. -/
  collision : DrainOldSlotCollision fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀
  /-- Output state equals the post-`fastShadowSteps8Prog (fl.pBase, b)` state. -/
  state_eq : t = (Memory.spec 0).clientState s₀ (fastShadowSteps8Prog (fl.pBase, b))
  /-- Shadow compaction remains active on bucket `b`. -/
  shadowCode_ne : (extractFastMeta fl t.mem).shadowCode b ≠ 0
  /-- Candidate salt search remains inactive (`tryAct = 0`). -/
  tryAct_zero : (extractFastMeta fl t.mem).tryAct = 0
  /-- Drain cursor did not advance. -/
  drainPos_eq : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s₀.mem).drainPos
  /-- `BufOld` trie representation is unchanged. -/
  old_memRep :
    (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr t.mem
  /-- Non-target buckets `b' ≠ b` retain `curRole`, `curIns`, `shadowIns`, and `shadowCode`. -/
  other_bkt : ∀ b' ≠ b,
    (extractFastMeta fl t.mem).curRole b' = (extractFastMeta fl s₀.mem).curRole b' ∧
    (extractFastMeta fl t.mem).curIns b' = (extractFastMeta fl s₀.mem).curIns b' ∧
    (extractFastMeta fl t.mem).shadowIns b' = (extractFastMeta fl s₀.mem).shadowIns b' ∧
    (extractFastMeta fl t.mem).shadowCode b' = (extractFastMeta fl s₀.mem).shadowCode b'

/-- Case 4 outcome of `drainOldSlotProg`: records a `DrainOldSlotCollision` witness for `(b, loc)`,
post-state `shadowCode b = 0`, candidate salt-search fields `tryAct = 1`, `tryBkt = b`, and
`trySalt = tryPos = tryIns = 0`, unchanged `drainPos`, `oldTr` still represented in `BufOld`, and
a non-`(0, 0)` pre-state `fastBTreeLookupProg` result for `u`'s fingerprint whenever
`shadowCode b = 0` already held at `s₀`. -/
structure DrainOldSlotStartTry (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (oldTr : BufTrie)
    (b loc : ℕ) (u v : Fin fl.U) (s₀ t : Memory.State) : Prop where
  /-- Genuine distinct-key fingerprint collision witness in bucket `b`. -/
  collision : DrainOldSlotCollision fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀
  /-- Candidate salt search activated (`tryAct = 1`). -/
  tryAct_one : (extractFastMeta fl t.mem).tryAct = 1
  /-- Candidate salt search targets colliding bucket `b`. -/
  tryBkt_eq : (extractFastMeta fl t.mem).tryBkt = b
  /-- Candidate salt initialized to `0`. -/
  trySalt_zero : (extractFastMeta fl t.mem).trySalt = 0
  /-- Candidate scan cursor initialized to `0`. -/
  tryPos_zero : (extractFastMeta fl t.mem).tryPos = 0
  /-- Candidate tree insertion count initialized to `0`. -/
  tryIns_zero : (extractFastMeta fl t.mem).tryIns = 0
  /-- Drain cursor did not advance. -/
  drainPos_eq : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s₀.mem).drainPos
  /-- Shadow compaction is inactive on bucket `b`. -/
  shadowCode_zero : (extractFastMeta fl t.mem).shadowCode b = 0
  /-- `BufOld` trie representation is unchanged. -/
  old_memRep :
    (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr t.mem
  /-- If `shadowCode b = 0` at `s₀`, the pre-state B+-tree lookup did not return `(0, 0)`. -/
  lookup_hit :
    (extractFastMeta fl s₀.mem).shadowCode b = 0 →
      (Memory.spec 0).clientResult s₀
        (fastBTreeLookupProg ⟨fl.pBase, b, (extractFastMeta fl s₀.mem).curRole b,
          fpHash fl.c fl.U fl.N θ_fp
            ⟨(extractFastMeta fl s₀.mem).bktSalt b, collision.bktSalt_lt⟩ u⟩) ≠ (0, 0)

/-- Postcondition structure for `drainOldSlotProg`: records post-state `Memory.WellFormed`,
unchanged `frontier`, `FastEpochInvGen` (with the same `bp` and `s_abs`), preservation of every
`BufCur` `MemRep`, `fl.io.ownedSet`, allocated words below `s₀.frontier` outside
`fl.OwnsFastAddr`, `curBufRole`, `subStep`, and `bktSalt`, `t = s₀` when
`oldTr.itemAlloc ≤ drainPos`, and the 4-way outcome disjunction (`DrainOldSlotInactive`,
`DrainOldSlotInserted`, `DrainOldSlotShadowStall`, or `DrainOldSlotStartTry`) when
`drainPos < oldTr.itemAlloc`. -/
structure DrainOldSlotPost (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (oldTr : BufTrie)
    (s₀ t : Memory.State) : Prop where
  /-- Post-state remains `w`-bit word well-formed. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Full 3-tier `FastEpochInvGen` invariant is preserved with unchanged `bp` and `s_abs`. -/
  inv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs
  /-- Active `BufCur` trie representation is preserved unchanged. -/
  cur_memRep :
    ∀ curTr : BufTrie,
      (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep curTr s₀.mem →
      (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep curTr t.mem
  /-- Slot I/O memory (`fl.io.ownedSet`) is untouched. -/
  io_frame : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr
  /-- All allocated words outside `fl.OwnsFastAddr` are untouched. -/
  outside_frame : ∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr
  /-- Active buffer role is unchanged. -/
  curBufRole_eq : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s₀.mem).curBufRole
  /-- Sub-epoch step counter is unchanged. -/
  subStep_eq : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s₀.mem).subStep
  /-- Active per-bucket fingerprint salts are unchanged. -/
  bktSalt_eq : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s₀.mem).bktSalt
  /-- Exhausted drain cursor (`oldTr.itemAlloc ≤ drainPos`) is a strict no-op. -/
  exhausted_eq : oldTr.itemAlloc ≤ (extractFastMeta fl s₀.mem).drainPos → t = s₀
  /-- Live drain cursor (`drainPos < oldTr.itemAlloc`) satisfies the 4-way drain classification. -/
  active_cases :
    (extractFastMeta fl s₀.mem).drainPos < oldTr.itemAlloc →
      DrainOldSlotInactive fl oldTr s₀ t ∨
      (∃ (b loc : ℕ) (u : Fin fl.U),
        DrainOldSlotInserted fl bp θ_bkt θ_fp oldTr b loc u s₀ t) ∨
      (∃ (b loc : ℕ) (u v : Fin fl.U),
        DrainOldSlotShadowStall fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ t) ∨
      (∃ (b loc : ℕ) (u v : Fin fl.U),
        DrainOldSlotStartTry fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ t)

/-! ## Section 2: `RealizesBounded` Certificate (`realizesBounded_drainOldSlot`) -/

private def DrainOldActiveBodyPre (w : ℕ) (args : DrainOldActiveBodyArgs)
    (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    args.oldRole = 1 - (extractFastMeta fl s.mem).curBufRole ∧
    (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2

private theorem readMeta345_ft {slackCur w slack : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs) :
    FastLayoutReady w fl s ∧ fl.pBase + 64 ≤ s.frontier ∧
    s.mem (fl.pBase + 23) = qEpochWhp fl.N ∧
    Memory.FramedTriple w s (fastReadMetaProg (fl.pBase, 3)) 2 ∅
      (fun r t => r = s.mem (fl.metaBase + 3) ∧ t = s) ∧
    Memory.FramedTriple w s (fastReadMetaProg (fl.pBase, 4)) 2 ∅
      (fun r t => r = s.mem (fl.metaBase + 4) ∧ t = s) ∧
    Memory.FramedTriple w s (fastReadMetaProg (fl.pBase, 5)) 2 ∅
      (fun r t => r = s.mem (fl.metaBase + 5) ∧ t = s) :=
  let hr := hinv.ready hv rfl
  ⟨hr, (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2, hinv.param_table 23 (by decide),
    fastReadMetaProg_framedTriple hr (by decide), fastReadMetaProg_framedTriple hr (by decide),
    fastReadMetaProg_framedTriple hr (by decide)⟩

private theorem bufOldRead_ft {fl : FastEpochLayout} {w : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrep : (fl.trieL.toBufRt (1 - (extractFastMeta fl s.mem).curBufRole)).MemRep tr s.mem)
    (hv : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    let oldR := 1 - s.mem (fl.metaBase + 3)
    1 - (extractFastMeta fl s.mem).curBufRole < 2 ∧ tr.itemAlloc ≤ qEpochWhp fl.N ∧
    Memory.FramedTriple w s (fastBufItemAllocProg (fl.pBase, oldR)) 11 ∅
      (fun r t => r = tr.itemAlloc ∧ t = s) ∧
    Memory.FramedTriple w s (fastBufCheckSlotProg ⟨fl.pBase, oldR, s.mem (fl.metaBase + 5)⟩) 22 ∅
      fun r t => r = (bufCheckSlot tr (extractFastMeta fl s.mem).drainPos).elim ⟨0, 0, 0⟩
        (fun p => ⟨1, p.1, p.2⟩) ∧ t = s :=
  let hold : 1 - s.mem (fl.metaBase + 3) < 2 := (Nat.sub_le 1 _).trans_lt (by decide)
  let ⟨_, hia_le, _⟩ := hrep
  let ⟨_, hz, _, _⟩ := hv.bounds
  ⟨hold, hia_le,
    (fastBufItemAllocProg_framedTriple hr hold hrep).mono le_rfl fun _ _ p => p.symm,
    (fastBufCheckSlotProg_framedTriple (args := ⟨fl.pBase, _, _⟩) hr rfl hold hrep hz).mono
      le_rfl fun _ _ p => p.symm⟩

private theorem drainPos_succ_lt_pow {fl : FastEpochLayout} {w fr dp : ℕ}
    (hv : fl.Valid w fr) (hdp : dp < qEpochWhp fl.N) : dp + 1 < 2 ^ w :=
  let ⟨_, _, _, _, _, _, hq, _⟩ := large_bounds_lt_n_max hv.thresh_le
  (Nat.succ_le_of_lt (hdp.trans hq)).trans_lt (hv.N_le_U.trans_lt hv.fits_U)

private theorem bktSlotRead_ft {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapFn : ℕ → Option ℕ} {s : Memory.State} (u : Fin fl.U) (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hloc : loc < bp.bktCount b)
    (hbt : FastBTreeSliceInv fl bp θ_bkt θ_fp s.mem mapCur mapOld b
      (hinv.bkt_meta_bounds b hb).bktSalt_lt mapFn)
    (hu_key : fastKeyAt fl bp θ_bkt s.mem b loc = u.val) :
    let fm := extractFastMeta fl s.mem
    let qv := fl.sysL.bpPairAt bp s.mem b loc
    let fp := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
    ∃ sl : BTreeSlice,
      (fl.btL.toSliceRef b (fm.curRole b)).MemRep fl.btL.nSlice sl s.mem ∧
      ValidWhpSlice fl.N (fm.curIns b) sl mapFn ∧
      fl.pBase + 64 ≤ s.frontier ∧ s.mem (fl.pBase + 11) = numBucketsWhp fl.N ∧
      Memory.FramedTriple w s (fastReadBktCntProg (fl.pBase, b)) 30 ∅
        (fun r t => r = bp.bktCount b ∧ t = s) ∧
      Memory.FramedTriple w s (fastBpReadAtProg (fl.pBase, (b, loc))) 58 ∅
        (fun r t => r = qv ∧ t = s) ∧
      Memory.FramedTriple w s (fastFeistelReconProg (fl.pBase, (b, qv.1)))
        (10 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ (fun r t => r = u.val ∧ t = s) ∧
      Memory.FramedTriple w s (fastRKeyProg (fl.pBase, u.val)) 5 ∅
        (fun r t => r = fpReducedKey fl.c fl.U fl.N θ_fp u ∧ t = s) ∧
      Memory.FramedTriple w s (fastReadBktLaneProg (fl.pBase, (b, 5))) 7 ∅
        (fun r t => r = fm.bktSalt b ∧ t = s) ∧
      Memory.FramedTriple w s (fastReadBktLaneProg (fl.pBase, (b, 12))) 7 ∅
        (fun r t => r = fm.curRole b ∧ t = s) ∧
      Memory.FramedTriple w s (fastFpHashProg (fl.pBase, (fm.bktSalt b, u.val)))
        (12 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ (fun r t => r = fp ∧ t = s) ∧
      Memory.FramedTriple w s (fastBTreeLookupProg ⟨fl.pBase, b, fm.curRole b, fp⟩) 277 ∅
        (fun res t => res = (match mapFn fp with | some v => (1, v) | none => (0, 0)) ∧ t = s) ∧
      Memory.FramedTriple w s (fastReadBktLaneProg (fl.pBase, (b, 15))) 7 ∅
        (fun r t => r = fm.shadowCode b ∧ t = s) := by
  have hr := hinv.ready hv rfl
  have hbm := hinv.bkt_meta_bounds b hb
  obtain ⟨sl, hrep_sl, hv_sl⟩ := hbt.slice
  obtain ⟨u_s, _, _, _, _, hq_u, _⟩ := hinv.bktSlot_refines hb hloc
  refine ⟨sl, hrep_sl, hv_sl, (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2,
    hinv.param_table 11 (by decide), fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb,
    fastBpReadAtProg_framedTriple hr hinv.bp_inv hb hloc,
    (fastFeistelReconProg_framedTriple hr (hq_u ▸ keyQuotient_lt_two_pow_quotBitsWhp hv.N_le_U u_s)
      hinv.seed_bkt (bkt := b)).mono le_rfl (fun _ _ h => ⟨h.1.trans hu_key, h.2⟩),
    fastRKeyProg_framedTriple hr hinv.seed_fp u,
    readBktLane_ft hr rfl hb (by decide : 5 < 16) (readPacked_bktSalt_eq hb),
    readBktLane_ft hr rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb),
    fastFpHashProg_framedTriple hr hinv.seed_fp ⟨_, hbm.bktSalt_lt⟩ u,
    fastBTreeLookupProg_framedTriple hr rfl hb hbm.curRole_lt hbm.curIns_le hrep_sl hv_sl
      (fpHash_lt fl.c fl.U fl.N θ_fp ⟨_, hbm.bktSalt_lt⟩ u),
    readBktLane_ft hr rfl hb (by decide : 15 < 16) (by simp only [extractFastMeta, hb, ↓reduceIte])⟩

private theorem fastShadowSteps8_of_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) :
    Memory.FramedTriple w s₀ (fastShadowSteps8Prog (fl.pBase, b)) (8 * fastShadowStepCost fl.c)
      (drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        t = (Memory.spec 0).clientState s₀ (fastShadowSteps8Prog (fl.pBase, b)) ∧
        Memory.WellFormed w t ∧
        FastShadowPost slackCur fl bp slack b 8 θ_bkt θ_fp s_abs s₀ t ∧
        (∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s₀.mem →
          (fl.trieL.toBufRt r).MemRep tr t.mem) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
          fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s₀.mem b' loc') := by
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  have hft := fastShadowSteps8Prog_framedTriple (k := 0) hwf hv hinv hb fun hsc =>
    ⟨by simpa only [Nat.add_zero] using (htiers.shadow b hb hsc).work_le,
     by simpa only [Nat.add_zero] using (htiers.shadow b hb hsc).cur_excess_le⟩
  refine (framedTriple_with_realization hft).weaken
    (Set.union_subset (fun _ h => Or.inl (Or.inl h))
      (fun _ h => Or.inl (Or.inl (Set.subset_union_left h))))
    fun _ _ ⟨_, ht, hwf₁, hsh₁⟩ hmod => ?_
  obtain ⟨hfr₁, hinv₁, hslots₁, hscal₁, hslack₁⟩ := hsh₁
  obtain ⟨_, _, _, _, _, _, _, htr₁, hkey₁⟩ := shadow_frame_preserves hv
    (fun _ ha => shadow_owned_mem_tryBound hv ha) hmod
    (fun slot hs hl => hslots₁ slot hs (Nat.lt_trans hl (by decide))) hinv.param_table
    hinv.bp_inv hinv.seed_bkt hinv.seed_fp hinv.refines
  exact ⟨ht, hwf₁, ⟨hfr₁, hinv₁, hslots₁, hscal₁, hslack₁⟩, htr₁, hkey₁⟩

private theorem realizesBounded_drainOldActiveBody :
    RealizesBounded .exact drainOldActiveBodyProg
      (WordEncoding.encode (α := DrainOldActiveBodyArgs))
      (WordEncoding.encode (α := Unit)) DrainOldActiveBodyPre (fun _ _ => 0) := by
  unfold drainOldActiveBodyProg
  realize [realizesBounded_fastReadBktCnt, realizesBounded_fastBpReadAt,
    realizesBounded_fastFeistelRecon, realizesBounded_fastRKey, realizesBounded_fastReadBktLane,
    realizesBounded_fastFpHash, realizesBounded_fastBTreeLookup,
    realizesBounded_drainOldInsertNoColl, realizesBounded_startTrySalt]
  all_goals
    rcases d with ⟨pBase, oldRole, dp, b, loc⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hold_eq, hsub⟩ := h
    have hr := hinv.ready hv rfl
    simp only [StateTransitionSpec.clientResult, hinv.param_table 11 (by decide),
      FastEpochLayout.paramWord] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | (have hb : b < numBucketsWhp fl.N := by assumption
       obtain ⟨hbp_rep, hbp_bal, _⟩ := hinv.bp_inv
       obtain ⟨hcnt_r, hcnt_s⟩ := client_of_load_framedTriple
         (fastReadBktCntProg_framedTriple hr hbp_rep hb)
       simp only [StateTransitionSpec.clientResult, hcnt_r, hcnt_s] at *
       first
       | exact ⟨fl, bp, rfl, hr, hbp_rep, hbp_bal.core, hb⟩
       | (have hloc : loc < bp.bktCount b := by assumption
          have hbm := hinv.bkt_meta_bounds b hb
          obtain ⟨u, _, hu_val, _⟩ := hinv.bktSlot_refines hb hloc
          obtain ⟨_, oldTr, _, mapOld, mapBTree, htiers⟩ := hinv.tiers
          have hfp_lt := fpHash_lt fl.c fl.U fl.N θ_fp ⟨_, hbm.bktSalt_lt⟩ u
          obtain ⟨sl, hrep_sl, hv_sl, _, _, _, hbp, hrec, hrk, h5, h12, hfp, hlk, h15⟩ :=
            bktSlotRead_ft u hv hinv hb hloc (htiers.bt_tier b hb) hu_val.symm
          have hc {α} {c : ℕ} {p : Memory.Prog α} {v : α}
              (hft : Memory.FramedTriple w s p c ∅ fun r t => r = v ∧ t = s) :=
            client_of_load_framedTriple hft
          simp only [StateTransitionSpec.clientResult, (hc hbp).1, (hc hbp).2, (hc hrec).1,
            (hc hrec).2, (hc hrk).1, (hc hrk).2, (hc h5).1, (hc h5).2, (hc h12).1, (hc h12).2,
            (hc hfp).1, (hc hfp).2, (hc hlk).2, (hc h15).2] at *
          first
          | exact ⟨fl, rfl, hr⟩
          | exact ⟨fl, bp, rfl, hr, hbp_rep, hbp_bal.core, hb, hloc⟩
          | exact ⟨fl, _, sl, mapBTree b, rfl, hr, hb, hbm.curRole_lt, hbm.curIns_le,
              hrep_sl, hv_sl, hfp_lt⟩
          | (have hcnt_le : bp.bktCount b ≤ 4 * slabScale fl.N ^ 12 := hinv.bkt_le_capMax b hb
             exact ⟨fl, _, sl, mapBTree b, oldTr, mapOld, rfl, hr,
               (hold_eq ▸ (Nat.sub_le 1 _).trans_lt (by decide) : oldRole < 2), hb, hbm.curRole_lt,
               hbm.curIns_le, hrep_sl, hv_sl, hfp_lt,
               ((two_pow_valLaneBitsWhp fl.N).symm ▸ by omega : loc < 2 ^ valLaneBitsWhp fl.N),
               hold_eq ▸ htiers.old_mem_rep, ((ite_eq_left hsub).mp htiers.old_half).1,
               fun hsc _ _ =>
                 let ⟨slSh, shMap, hrepSh, hvSh, _⟩ := (htiers.shadow b hb hsc).slice_refines
                 ⟨slSh, shMap, Nat.le_of_mul_le_mul_left (((Nat.le_add_right _ _).trans
                   (htiers.shadow b hb hsc).work_le).trans (by omega)) (by decide : 0 < 4),
                   hrepSh, hvSh⟩⟩)))

/-- Parameter-free `RealizesBounded .exact` certificate for `drainOldSlotProg` (`¬ReadsWidth`,
`work = 0`) under `FastEpochInvPre`. -/
theorem realizesBounded_drainOldSlot :
    RealizesBounded .exact drainOldSlotProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      FastEpochInvPre (fun _ _ => 0) := by
  unfold drainOldSlotProg
  realize [realizesBounded_fastReadMeta, realizesBounded_fastBufItemAlloc,
    realizesBounded_fastBufCheckSlot, realizesBounded_fastWriteMeta,
    realizesBounded_fastShadowSteps8, realizesBounded_drainOldActiveBody]
  all_goals
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    obtain ⟨hr, hp_fr, hp23, h3, h4, h5⟩ := readMeta345_ft hv hinv
    have c3 := client_of_load_framedTriple h3
    have c4 := client_of_load_framedTriple h4
    have c5 := client_of_load_framedTriple h5
    simp only [StateTransitionSpec.clientResult, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2,
      hp23, Nat.shiftRight_one] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | omega
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact ⟨fl, rfl, hr⟩
    | (have hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 :=
         show s.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 by omega
       obtain ⟨_, oldTr, _, _, _, htiers⟩ := hinv.tiers
       obtain ⟨_, _, hia_ft, hcs_ft⟩ :=
         bufOldRead_ft hr htiers.old_mem_rep ((ite_eq_left hsub).mp htiers.old_half).1
       have hia := client_of_load_framedTriple hia_ft
       have hcs := client_of_load_framedTriple hcs_ft
       simp only [StateTransitionSpec.clientResult, hia.1, hia.2, hcs.1, hcs.2] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | (obtain ⟨hna_le, hia_le, hna_eq, hia_eq, _⟩ := htiers.old_mem_rep
          exact ⟨fl, rfl, hr, hna_eq.symm ▸ hna_le, hia_eq.symm ▸ hia_le⟩)
       | exact drainPos_succ_lt_pow hv (by omega)
       | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩
       | (cases hchk : bufCheckSlot oldTr (extractFastMeta fl s.mem).drainPos with
          | none => simp only [hchk, Option.elim, not_true_eq_false] at *
          | some bl =>
            obtain ⟨_, _, _, hs1, -, -, _, _, ⟨hfr1, hinv1, _, hscal1, _⟩, _, _⟩ :=
              (fastShadowSteps8_of_inv hmem hv hinv
                (htiers.oldCheckSlot_bkt_lt hsub hchk)).exists_eq
            simp only [hchk, Option.elim, hs1] at *
            exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hfr1.symm ▸ hv,
              hinv1, hscal1.curBufRole.symm ▸ rfl, hscal1.subStep.symm ▸ hsub⟩))

/-! ## Section 3: Invariant Bridges and `drainOldSlotProg_framedTriple` -/

/-- Any write confined to `drainOldSlotFrame fl oldRole` preserves every `BufCur` trie
representation (`curRole ≠ oldRole`), `fl.io.ownedSet`, and every address below `s₀.frontier`
outside `fl.OwnsFastAddr`. -/
private theorem drainOldSlotFrame_pres {fl : FastEpochLayout} {w curRole oldRole : ℕ}
    {s₀ t : Memory.State} (hv : fl.Valid w s₀.frontier) (hcur : curRole < 2) (hold : oldRole < 2)
    (hne : curRole ≠ oldRole) (hmod : Memory.Modifies (drainOldSlotFrame fl oldRole) s₀ t) :
    (∀ curTr : BufTrie,
      (fl.trieL.toBufRt curRole).MemRep curTr s₀.mem →
      (fl.trieL.toBufRt curRole).MemRep curTr t.mem) ∧
    (∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr) ∧
    (∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr) := by
  have htb {a} (h : TrySaltMemBound fl a) :
      fl.OwnsFastAddr a ∧ a ∉ fl.io.ownedSet ∧ a ∉ (fl.trieL.toBufRt curRole).ownedSet :=
    ⟨(h.props hv).owns, (h.props hv).not_io, fun ht => by
      rcases h with _ | _ | _ <;> rcases fl.trie_owned_bounds curRole a ht with _ | _ <;>
        first | omega | wram_omega⟩
  have hnot {a} : a ∈ drainOldSlotFrame fl oldRole →
      fl.OwnsFastAddr a ∧ a ∉ fl.io.ownedSet ∧ a ∉ (fl.trieL.toBufRt curRole).ownedSet
    | .inl (.inl h) => htb (shadow_owned_mem_tryBound (b := 0) (shRole := 0) hv (.inl h))
    | .inl (.inr h) => ⟨fl.trie_owns oldRole a (.inl (.inr h)),
        (fl.trie_owned_bounds oldRole a (.inl (.inr h))).elim
          (fun hb => hv.disj_fast_io a (.inr ⟨hb.1, by wram_omega⟩))
          (fun hb => hv.disj_fast_io a (.inr ⟨by wram_omega, hb.2⟩)),
        fun ht => Set.disjoint_left.mp (EpochTrieLayout.toBufRt_disjoint hv.trie_valid hcur hold
          hne) ht (.inl (.inr h))⟩
    | .inr h => htb (by
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inl ⟨by omega, by omega⟩)
  exact ⟨fun _ => BufRt.MemRep.congr (show 0 < fl.w from hv.w_eq ▸ hv.io_valid.hw) fun a ha =>
      hmod.2 a (((hv.trie_valid_w curRole).owned_lt_end a ha).trans_le (trie_inFrontier hv curRole))
        fun hS => hnot hS |> fun ⟨_, _, hnt⟩ => hnt ha,
    fun a ha => hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun hS =>
      hnot hS |> fun ⟨_, hnio, _⟩ => hnio ha,
    fun a hfr hno => hmod.2 a hfr fun hS => hno (hnot hS).1⟩

private theorem FastEpochInvGen.tiers_with_oldTr {slackCur w slack : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {oldTr : BufTrie} {mapOld : ℕ → Option (ℕ × ℕ)}
    {s : Memory.State} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hrep : (fl.trieL.toBufRt (1 - (extractFastMeta fl s.mem).curBufRole)).MemRep oldTr s.mem)
    (hv_old : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld) :
    ∃ curTr mapCur mapOld₀ mapBTree,
      FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
        (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt)
        curTr oldTr mapCur mapOld₀ mapBTree := by
  obtain ⟨curTr, oldTr₀, mapCur, mapOld₀, mapBTree, ht⟩ := hinv.tiers
  obtain ⟨hv₀, hia₀, hna₀, hdp₀, hscan₀, hsnd₀⟩ := (ite_eq_left hsub).mp ht.old_half
  obtain ⟨⟨_, _, hna_r0, hia_r0, _⟩, ⟨_, _, hna_r, hia_r, _⟩⟩ := And.intro ht.old_mem_rep hrep
  obtain ⟨⟨_, hz₀, _⟩, ⟨_, hz, _⟩⟩ := And.intro hv₀.bounds hv_old.bounds
  have hia : oldTr.itemAlloc = oldTr₀.itemAlloc := hia_r.symm.trans hia_r0
  have hna : oldTr.nodeAlloc = oldTr₀.nodeAlloc := hna_r.symm.trans hna_r0
  have hmap : mapOld = mapOld₀ := funext fun rk => by
    by_cases hrk : rk < 2 ^ (cTabWhp fl.c * bCharWhp fl.N)
    · have hl {tr m} (hp : (fl.trieL.toBufRt (1 - (extractFastMeta fl s.mem).curBufRole)).MemRep
          tr s.mem) (hvt : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr m) :=
        (client_of_load_framedTriple ((fastBufLookupRawProg_framedTriple
          (args := ⟨fl.pBase, 1 - (extractFastMeta fl s.mem).curBufRole, rk⟩)
          (hinv.ready hv rfl) rfl hp hvt).mono le_rfl fun _ _ p => p.symm)).1
      have heq := (hl hrep hv_old).symm.trans (hl ht.old_mem_rep hv₀)
      simp only [hv_old.lookup_eq hrk, hv₀.lookup_eq hrk] at heq
      cases hm1 : mapOld rk <;> cases hm2 : mapOld₀ rk <;> simp only [hm1, hm2, Option.elim_none,
        Option.elim_some, FastBufLookupResult.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero,
        false_and, true_and] at heq
      · rfl
      · exact congrArg some (Prod.ext heq.1 heq.2)
    · exact (Classical.byContradiction fun h => hrk (hv_old.key_lt_of_ne_none h)).trans
        (Classical.byContradiction fun h => hrk (hv₀.key_lt_of_ne_none h)).symm
  exact ⟨curTr, mapCur, mapOld₀, mapBTree, { ht with
    old_mem_rep := hrep
    old_half := (ite_eq_left hsub).mpr ⟨hmap ▸ hv_old, hia ▸ hia₀, hna ▸ hna₀, hdp₀,
      fun id hid => (bufCheckSlot_eq_of_memRep hrep ht.old_mem_rep hz hz₀ id).trans
        (hscan₀ id (hia ▸ hid)), hsnd₀⟩ }⟩

private theorem oldCheckSlot_key {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    {mem : ℕ → ℕ} {b loc : ℕ}
    {hsalt : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp mem hsalt curTr oldTr mapCur mapOld mapBTree)
    (hsub : (extractFastMeta fl mem).subStep < qEpochWhp fl.N / 2)
    (hchk : bufCheckSlot oldTr (extractFastMeta fl mem).drainPos = some (b, loc)) :
    ∃ (rk : ℕ) (u : Fin fl.U), mapOld rk = some (b, loc) ∧ b < numBucketsWhp fl.N ∧
      loc < bp.bktCount b ∧ fpReducedKey fl.c fl.U fl.N θ_fp u = rk ∧
      fastKeyAt fl bp θ_bkt mem b loc = u.val := by
  obtain ⟨hv_old, _, _, _, _, hsnd⟩ := (ite_eq_left hsub).mp htiers.old_half
  obtain ⟨_, rk, _, _, hmo⟩ := hv_old.checkSlot_some hchk
  obtain ⟨_, hb, hloc, u, hrk, hk⟩ := hsnd rk b loc hmo
  exact ⟨rk, u, hmo, hb, hloc, hrk, hk⟩

private theorem drainFrame_sub_startTry {fl : FastEpochLayout} {oldRole b tRole : ℕ} :
    (fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9} ⊆
      drainOldSlotFrame fl oldRole := by
  rintro a (h | rfl | rfl | rfl | rfl | rfl)
  · exact .inl (.inl (Set.subset_union_left h))
  all_goals exact .inr (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
    or_true])

private structure DrainCore (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (oldTr : BufTrie)
    (s₀ t : Memory.State) : Prop where
  wf : Memory.WellFormed w t
  fr : t.frontier = s₀.frontier
  inv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs
  cb : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s₀.mem).curBufRole
  ss : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s₀.mem).subStep
  bs : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s₀.mem).bktSalt
  out :
    DrainOldSlotInactive fl oldTr s₀ t ∨
    (∃ (b loc : ℕ) (u : Fin fl.U), DrainOldSlotInserted fl bp θ_bkt θ_fp oldTr b loc u s₀ t) ∨
    (∃ (b loc : ℕ) (u v : Fin fl.U),
      DrainOldSlotShadowStall fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ t) ∨
    (∃ (b loc : ℕ) (u v : Fin fl.U),
      DrainOldSlotStartTry fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ t)

private theorem drainOldActiveBody_ft {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {oldTr : BufTrie} {mapOld : ℕ → Option (ℕ × ℕ)}
    {s₀ s₁ : Memory.State} (u : Fin fl.U) (hr₀ : FastLayoutReady w fl s₀)
    (hinv₀ : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hwf₁ : Memory.WellFormed w s₁)
    (hsh : FastShadowPost slackCur fl bp slack b 8 θ_bkt θ_fp s_abs s₀ s₁)
    (hs₁ : s₁ = (Memory.spec 0).clientState s₀ (fastShadowSteps8Prog (fl.pBase, b)))
    (hsub₀ : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta₀ : (extractFastMeta fl s₀.mem).tryAct = 0)
    (hold : 1 - (extractFastMeta fl s₀.mem).curBufRole < 2)
    (hb : b < numBucketsWhp fl.N) (hloc : loc < bp.bktCount b)
    (hrep : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr s₁.mem)
    (hv_old : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld)
    (hchk₀ : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b, loc))
    (hk₀ : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val)
    (hk₁ : fastKeyAt fl bp θ_bkt s₁.mem b loc = u.val) :
    let fm₀ := extractFastMeta fl s₀.mem
    let oldRole := 1 - fm₀.curBufRole
    Memory.FramedTriple w s₁ (drainOldActiveBodyProg ⟨fl.pBase, oldRole, fm₀.drainPos, b, loc⟩)
      (5367 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c)
      (drainOldSlotFrame fl oldRole) fun _ t =>
        DrainCore slackCur fl bp w slack θ_bkt θ_fp s_abs oldTr s₀ t := by
  obtain ⟨hfr₁, hinv₁, _, hsc, hsl⟩ := hsh
  have hv₁ : fl.Valid w s₁.frontier := hfr₁.symm ▸ hr₀.1
  have ⟨hsub₁, hta₁⟩ := And.intro (hsc.subStep.symm ▸ hsub₀) (hsc.tryAct.trans hta₀)
  obtain ⟨_, _, _, mB, ht₁⟩ := hinv₁.tiers_with_oldTr hv₁ hsub₁ (hsc.curBufRole.symm ▸ hrep) hv_old
  obtain ⟨_, _, _, hp_fr, hp11, hcnt, hbp, hrec, hrk, h5, h12, hfp, hlk, h15⟩ :=
    bktSlotRead_ft u hv₁ hinv₁ hb hloc (ht₁.bt_tier b hb) hk₁
  unfold drainOldActiveBodyProg
  eapply FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 4 (framed_triple_step [hp11, eq_true hb, eq_true hloc])
    iterate 7 framed_triple_step
    rcases hmb : mB b (fpHash _ _ _ θ_fp ⟨_, (hinv₁.bkt_meta_bounds b hb).bktSalt_lt⟩ u)
      with _ | lh <;> simp only [Nat.one_ne_zero, ↓reduceIte]
    · have hi := drainOldInsertNoCollProg_framedTriple u hv₁ hwf₁ hinv₁ ht₁ hsub₁ hta₁
        (hsc.drainPos ▸ hchk₀) hk₁ hmb fun h => hsl h |> fun ⟨_, hw, hc⟩ => ⟨by omega, hc⟩
      simp only [hsc.curBufRole, hsc.drainPos] at hi
      exact hi.weaken (fun _ h => Or.elim h (Or.elim · (fun h => Or.inl (Or.inl (Or.elim h
        (Or.elim · id id) Or.inl))) (Or.inl ∘ Or.inr)) (Or.inr ∘ Or.inr ∘ Or.inl)) fun _ _ p _ =>
        ⟨p.wellFormed, p.frontier_eq.trans hfr₁, p.inv, p.curBufRole_eq.trans hsc.curBufRole,
          p.subStep_eq.trans hsc.subStep, p.bktSalt_eq.trans hsc.bktSalt, .inr (.inl ⟨b, loc, u,
            hb, hloc, hchk₀, hk₀, p.drainPos_eq.trans (congrArg (· + 1) hsc.drainPos),
            p.tryAct_zero, hsc.curBufRole ▸ p.old_memRep, fun b' hn =>
              match p.other_bkt b' hn, hsc.other b' hn with
              | ⟨a, c, d, e⟩, ⟨x, y, z, q⟩ => ⟨a.trans x, c.trans y, d.trans z, e.trans q⟩⟩)⟩
    · refine FramedTriple.mono (c := 7 + 41) ?_ (by omega) fun _ _ => id
      obtain ⟨hl, v, hfv, hkv, _, hd2⟩ := (ht₁.bt_tier b hb).sound _ lh hmb
      obtain ⟨u', _, hu, _, hbu, _, hsu⟩ := hinv₁.bktSlot_refines hb hloc
      obtain ⟨v', _, hv', _, hbv, _, hsv⟩ := hinv₁.bktSlot_refines hb hl
      obtain ⟨rfl, rfl⟩ := And.intro (Fin.ext (hu.trans hk₁).symm) (Fin.ext (hv'.trans hkv).symm)
      obtain ⟨_, u_d, hmo, _, _, hrk', hkd⟩ := oldCheckSlot_key ht₁ hsub₁ (hsc.drainPos ▸ hchk₀)
      have hbs := congrFun hsc.bktSalt b
      have hcol : DrainOldSlotCollision fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ :=
        ⟨hb, (hinv₀.bkt_meta_bounds b hb).bktSalt_lt, hchk₀, hk₀, fun he => hd2 b loc
          (he ▸ (Fin.ext (hkd.symm.trans hk₁) : u_d = u) ▸ hrk'.symm ▸ hmo) (he ▸ hk₁),
          hsu ▸ Option.some_ne_none _, hsv ▸ Option.some_ne_none _, hbu, hbv,
          (fpHash_congr_salt hbs.symm u).trans (hfv.symm.trans (fpHash_congr_salt hbs v))⟩
      framed_triple_step
      split_ifs with hsc₁
      · refine (startTrySaltProg_inv hwf₁ hv₁ hinv₁ hsub₁ hta₁ hb hsc₁).weaken
          drainFrame_sub_startTry fun _ _ ⟨hwt, hfrt, ht, hfm⟩ hm => ?_
        refine ⟨hwt, hfrt.trans hfr₁, ht, ?_, ?_, ?_, .inr (.inr (.inr ⟨b, loc, u, v, hcol, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, (drainOldSlotFrame_pres hv₁ hold hinv₀.role_lt (by omega)
            (hm.mono drainFrame_sub_startTry)).1 _ hrep, fun hsc₀ h0 => ?_⟩))⟩
        any_goals simp only [hfm, hsc.curBufRole, hsc.subStep, hsc.bktSalt, hsc.drainPos, hsc₁]
        obtain rfl := hs₁.trans (fastShadowSteps8Prog_eq_of_shadowZero hr₀ hsc₀)
        have heq := h0.symm.trans (client_of_load_framedTriple hlk).1
        simp only [hmb, Prod.mk.injEq, Nat.zero_ne_one, false_and] at heq
      · exact FramedTriple.pure ⟨hwf₁, hfr₁, hinv₁, hsc.curBufRole, hsc.subStep, hsc.bktSalt,
          .inr (.inr (.inl ⟨b, loc, u, v, hcol, hs₁, hsc₁, hta₁, hsc.drainPos, hrep, hsc.other⟩))⟩
  · simp only [Nat.mul_assoc]
    omega

/-- `Memory.FramedTriple` specification for `drainOldSlotProg`
(`cost ≤ 28615 + 36 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c`,
`S = drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)`): preserves
`FastEpochInvGen` unconditionally on all hash seeds and establishes `DrainOldSlotPost`. -/
theorem drainOldSlotProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {oldTr : BufTrie} {mapOld : ℕ → Option (ℕ × ℕ)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta0 : (extractFastMeta fl s₀.mem).tryAct = 0)
    (hrep_old : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr s₀.mem)
    (hv_old : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld) :
    Memory.FramedTriple w s₀ (drainOldSlotProg fl.pBase)
      (28615 + 36 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c)
      (drainOldSlotFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)) fun _ t =>
        DrainOldSlotPost slackCur fl bp w slack θ_bkt θ_fp s_abs oldTr s₀ t := by
  obtain ⟨hr₀, hp_fr, hp23, h3, h4, h5⟩ := readMeta345_ft hv hinv
  obtain ⟨hold, hia_le, hia, hcs⟩ := bufOldRead_ft hr₀ hrep_old hv_old
  unfold drainOldSlotProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 4 framed_triple_step
    iterate 2 (framed_triple_step [hp23, Nat.shiftRight_one, eq_true (⟨hinv.role_lt, hsub⟩ :
      s₀.mem (fl.metaBase + 3) < 2 ∧ s₀.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2)])
    split_ifs with hdp
    · eapply FramedTriple.weaken (Q₁ := fun _ => DrainCore slackCur fl bp w slack θ_bkt θ_fp s_abs
          oldTr s₀) (hS := subset_rfl) (hQ := fun _ _ h hm => drainOldSlotFrame_pres hv hinv.role_lt
        hold (by omega) hm |> fun ⟨hc, hi, ho⟩ => ⟨h.wf, h.fr, h.inv, hc, hi, ho, h.cb, h.ss, h.bs,
          fun hl => absurd hdp.2 hl.not_gt, fun _ => h.out⟩)
      framed_triple_step
      obtain ⟨_, _, _, _, ht0⟩ := hinv.tiers_with_oldTr hv hsub hrep_old hv_old
      cases hchk : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos with
      | some bl =>
        simp only [Option.elim_some, Nat.one_ne_zero, ↓reduceIte]
        obtain ⟨_, u, _, hb, hloc, _, hk0⟩ := oldCheckSlot_key ht0 hsub hchk
        exact (fastShadowSteps8_of_inv hwf hv hinv hb).call subset_rfl
          fun _ _ ⟨hs₁, hw₁, hsh, htr, hk₁⟩ _ => drainOldActiveBody_ft u hr₀ hinv hw₁ hsh hs₁ hsub
            hta0 hold hb hloc (htr _ _ hrep_old) hv_old hchk hk0 ((hk₁ _ hb _ hloc).trans hk0)
      | none =>
        simp only [Option.elim_none, ↓reduceIte]
        obtain ⟨hbp, hbal, _⟩ := hinv.bp_inv
        obtain ⟨_, _, _, _, hsc0, _⟩ := (ite_eq_left hsub).mp ht0.old_half
        refine FramedTriple.mono (c := 2) ?_ (by omega) fun _ _ => id
        refine ((fastWriteMetaProg_framedTriple hr₀ (off := 5) ⟨by decide, by decide⟩
          (drainPos_succ_lt_pow hv (hdp.2.trans_le hia_le))).wellFormed hwf).weaken
          (fun _ h => Or.inr (Or.inr (Or.inl h))) fun _ t ⟨⟨_, ht, _⟩, hwt⟩ hm => ?_
        subst t
        have hfd := drainOldDeleteAdvance_frame (dp := (extractFastMeta fl s₀.mem).drainPos) hv
          hbal.core hinv.role_lt hold (by omega) (hm.mono Set.subset_union_right)
          (Function.update_self (fl.metaBase + 5) _ s₀.mem) hbp hrep_old
        refine ⟨hwt, rfl, hinv.of_drainHalf_meta (b := 0) hv ht0 hm
          (fun _ h => Set.mem_singleton_iff.mp h ▸ Or.inl ⟨by omega, by omega⟩)
          (fun _ hs _ => readPacked_congr (hv.w_eq ▸ hv.io_valid.hw)
            (fun _ _ => Function.update_of_ne (by wram_omega) _ s₀.mem) hs)
          (Nat.two_pow_pos _) hsub (fun b' hb' r' hr' _ => hfd.bt_pres b' hb' r' hr') hfd.meta_eq
          (hdp.2.trans_le hia_le) (fun i hi => if h : i < (extractFastMeta fl s₀.mem).drainPos then
            hsc0 i (by omega) else (congrArg (bufCheckSlot oldTr) (by omega)).trans hchk)
          (fun b' hb' => (hinv.bkt_meta_bounds b' hb').idle_curIns_lt) ht0.try_le
          (fun h1 => absurd (hta0.symm.trans h1) Nat.zero_ne_one), ?_, ?_, ?_,
          .inl ⟨hchk, ?_, ?_, hfd.cur_memRep, ?_, ?_, ?_, ?_⟩⟩
        all_goals simp only [hfd.meta_eq, hta0]
    · exact FramedTriple.pure ⟨hwf, rfl, hinv, fun _ => id, fun _ _ => rfl, fun _ _ _ => rfl,
        rfl, rfl, rfl, fun _ => rfl, fun h => (hdp ⟨hia_le, h⟩).elim⟩
  · simp only [fastShadowStepCost, Nat.mul_add, Nat.mul_assoc]
    omega

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (θ_bkt : BktSeed fl.c fl.U fl.N)
      (θ_fp : FpSeed fl.c fl.U fl.N) (s_abs : Fin fl.U → Option (Fin fl.V)) (oldTr : BufTrie)
      (u₀ : Fin fl.U) (b₀ : ℕ) (s₀ s₁ : Memory.State),
      FastEpochInvPre w fl.pBase s₀ ∧
      s₁ = (Memory.spec 0).clientState s₀ (drainOldSlotProg fl.pBase) ∧
      DrainOldSlotPost 0 fl bp w 0 θ_bkt θ_fp s_abs oldTr s₀ s₁ ∧
      DrainOldSlotInserted fl bp θ_bkt θ_fp oldTr b₀ 0 u₀ s₀ s₁ ∧
      (extractFastMeta fl s₁.mem).drainPos = 1 := by
  obtain ⟨w, fl, bp, θ_bkt, θ_fp, s₀, s_abs, curTr, oldTr, u₀, b₀, hv, hwf, hr, hinv, htiers,
    _, hss, hdp, hta, hsc, hb₀, hchk, hu_key⟩ := FastEpochInv.exists_one_old_buf_witness
  have hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2 := by
    have hq := two_mul_rIndepWhp_lt_qEpochWhp hv.thresh_le
    have hs := sMaxWhp_pos fl.c fl.N
    omega
  obtain ⟨hv_old, -⟩ := (ite_eq_left hsub).mp htiers.old_half
  have hchk' : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b₀, 0) := by
    rwa [hdp]
  have hdp_lt : (extractFastMeta fl s₀.mem).drainPos < oldTr.itemAlloc :=
    (hv_old.checkSlot_some hchk').1
  obtain ⟨_, s₁, -, hs₁, -, -, hpost⟩ :=
    (drainOldSlotProg_framedTriple hwf hv hinv hsub hta htiers.old_mem_rep hv_old).exists_eq
  rcases hpost.active_cases hdp_lt with hin | ⟨b, loc, u, hins⟩ | ⟨b, loc, u, v, hst⟩ |
      ⟨b, loc, u, v, htr⟩
  · exact absurd (hchk'.symm.trans hin.checkSlot_none) (Option.some_ne_none _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hins.checkSlot_eq.symm.trans hchk'))
    have hu_eq : u = u₀ := Fin.ext (hins.key_eq.symm.trans hu_key)
    subst hu_eq
    exact ⟨w, fl, bp, θ_bkt, θ_fp, s_abs, oldTr, u, b, s₀, s₁,
      ⟨0, fl, bp, 0, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩, hs₁.symm, hpost, hins,
      hins.drainPos_eq.trans (by rw [hdp])⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hst.collision.checkSlot_eq.symm.trans hchk'))
    have hs_eq : s₁ = s₀ := hst.state_eq.trans (fastShadowSteps8Prog_eq_of_shadowZero hr hsc)
    exact absurd (hs_eq ▸ hsc) hst.shadowCode_ne
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (htr.collision.checkSlot_eq.symm.trans hchk'))
    obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb₀).slice
    have hbm := hinv.bkt_meta_bounds b hb₀
    have hlk := (client_of_load_framedTriple (fastBTreeLookupProg_framedTriple
      (args := ⟨fl.pBase, b, (extractFastMeta fl s₀.mem).curRole b,
        fpHash fl.c fl.U fl.N θ_fp ⟨_, htr.collision.bktSalt_lt⟩ u⟩)
      hr rfl hb₀ hbm.curRole_lt hbm.curIns_le hrep_sl hv_sl
      (fpHash_lt fl.c fl.U fl.N θ_fp _ u))).1
    exact absurd hlk (htr.lookup_hit hsc)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
