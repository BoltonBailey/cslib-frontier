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
import CslibFrontier.Tactic.WramOmega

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

private theorem readMeta345_ft {fl : FastEpochLayout} {w : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) :
    Memory.FramedTriple w s (fastReadMetaProg (fl.pBase, 3)) 2 ∅
      (fun r t => r = s.mem (fl.metaBase + 3) ∧ t = s) ∧
    Memory.FramedTriple w s (fastReadMetaProg (fl.pBase, 4)) 2 ∅
      (fun r t => r = s.mem (fl.metaBase + 4) ∧ t = s) ∧
    Memory.FramedTriple w s (fastReadMetaProg (fl.pBase, 5)) 2 ∅
      (fun r t => r = s.mem (fl.metaBase + 5) ∧ t = s) :=
  ⟨fastReadMetaProg_framedTriple hr (by decide), fastReadMetaProg_framedTriple hr (by decide),
    fastReadMetaProg_framedTriple hr (by decide)⟩

private theorem bufCheckSlot_ft {fl : FastEpochLayout} {w role id : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrole : role < 2) (hrep : (fl.trieL.toBufRt role).MemRep tr s.mem)
    (hv : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s (fastBufCheckSlotProg ⟨fl.pBase, role, id⟩) 22 ∅ fun r t =>
      r = (bufCheckSlot tr id).elim ⟨0, 0, 0⟩ (fun p => ⟨1, p.1, p.2⟩) ∧ t = s :=
  let ⟨_, hz, _, _⟩ := hv.bounds
  (fastBufCheckSlotProg_framedTriple (args := ⟨fl.pBase, role, id⟩) hr rfl hrole hrep hz).mono
    le_rfl fun _ _ p => p.symm

private theorem drainPos_succ_lt_pow {fl : FastEpochLayout} {w fr dp : ℕ}
    (hv : fl.Valid w fr) (hdp : dp < qEpochWhp fl.N) : dp + 1 < 2 ^ w :=
  let ⟨_, _, _, _, _, _, hq, _⟩ := large_bounds_lt_n_max hv.thresh_le
  (Nat.succ_le_of_lt (hdp.trans hq)).trans_lt (hv.fits_U.of_le hv.N_le_U)

private theorem bktSlotRead_ft {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    {s : Memory.State} (u : Fin fl.U) (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hloc : loc < bp.bktCount b)
    (hrep_sl : (fl.btL.toSliceRef b ((extractFastMeta fl s.mem).curRole b)).MemRep
      fl.btL.nSlice sl s.mem)
    (hv_sl : ValidWhpSlice fl.N ((extractFastMeta fl s.mem).curIns b) sl mapFn)
    (hu_key : fastKeyAt fl bp θ_bkt s.mem b loc = u.val) :
    let fm := extractFastMeta fl s.mem
    let qv := fl.sysL.bpPairAt bp s.mem b loc
    let fp := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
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
  obtain ⟨u_s, _, _, _, _, hq_u, _⟩ := hinv.bktSlot_refines hb hloc
  refine ⟨fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb,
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
          obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb).slice
          have hfp_lt := fpHash_lt fl.c fl.U fl.N θ_fp ⟨_, hbm.bktSalt_lt⟩ u
          obtain ⟨_, hbp, hrec, hrk, h5, h12, hfp, hlk, h15⟩ :=
            bktSlotRead_ft u hv hinv hb hloc hrep_sl hv_sl hu_val.symm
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
    have hr := hinv.ready hv rfl
    obtain ⟨h3, h4, h5⟩ := readMeta345_ft hr
    have c3 := client_of_load_framedTriple h3
    have c4 := client_of_load_framedTriple h4
    have c5 := client_of_load_framedTriple h5
    simp only [StateTransitionSpec.clientResult, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2,
      hinv.param_table 23 (by decide), FastEpochLayout.paramWord, Nat.shiftRight_one] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | omega
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | exact ⟨fl, rfl, hr⟩
    | (have hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 :=
         show s.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 by omega
       obtain ⟨_, oldTr, _, _, _, htiers⟩ := hinv.tiers
       have hv_old := ((ite_eq_left hsub).mp htiers.old_half).1
       have hold : 1 - s.mem (fl.metaBase + 3) < 2 := (Nat.sub_le 1 _).trans_lt (by decide)
       have hia := client_of_load_framedTriple ((fastBufItemAllocProg_framedTriple hr hold
         htiers.old_mem_rep).mono le_rfl fun _ _ p => p.symm)
       have hcs := client_of_load_framedTriple (bufCheckSlot_ft (id := s.mem (fl.metaBase + 5))
         hr hold htiers.old_mem_rep hv_old)
       simp only [StateTransitionSpec.clientResult, hia.1, hia.2, hcs.1, hcs.2] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | (obtain ⟨hna_le, hia_le, hna_eq, hia_eq, _⟩ := htiers.old_mem_rep
          exact ⟨fl, rfl, hr, hna_eq.symm ▸ hna_le, hia_eq.symm ▸ hia_le⟩)
       | exact drainPos_succ_lt_pow hv (by omega)
       | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩
       | (cases hchk : bufCheckSlot oldTr (s.mem (fl.metaBase + 5)) with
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
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hnot {a} : a ∈ drainOldSlotFrame fl oldRole →
      fl.OwnsFastAddr a ∧ a ∉ fl.io.ownedSet ∧ a ∉ (fl.trieL.toBufRt curRole).ownedSet
    | .inl (.inl h) => by
      rcases shadow_owned_mem_bounds hv (.inl h) with h1 | h2 <;>
        exact ⟨.inr (.inr (.inl ⟨by wram_omega, by wram_omega⟩)),
          hv.disj_fast_io a (.inr ⟨by wram_omega, by wram_omega⟩), fun ht => by
            rcases fl.trie_owned_bounds curRole a ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
              first | omega | wram_omega⟩
    | .inl (.inr h) => ⟨fl.trie_owns oldRole a (.inl (.inr h)),
        by rcases fl.trie_owned_bounds oldRole a (.inl (.inr h)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
             exact hv.disj_fast_io a (.inr ⟨by first | omega | wram_omega, by wram_omega⟩),
        fun ht => Set.disjoint_left.mp (EpochTrieLayout.toBufRt_disjoint hv.trie_valid hcur hold
          hne) ht (.inl (.inr h))⟩
    | .inr h => by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨.inl ⟨by omega, by omega⟩, hv.disj_fast_io _ (.inl ⟨by omega, by omega⟩),
          fun ht => by
            rcases fl.trie_owned_bounds curRole _ ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
              first | omega | wram_omega⟩
  exact ⟨fun _ => BufRt.MemRep.congr hw fun a ha => hmod.2 a
      (((hv.trie_valid_w curRole).owned_lt_end a ha).trans_le (trie_inFrontier hv curRole))
      fun hS =>
        let ⟨_, _, hnt⟩ := hnot hS
        hnt ha,
    fun a ha => hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun hS =>
      let ⟨_, hnio, _⟩ := hnot hS
      hnio ha,
    fun a hfr hno => hmod.2 a hfr fun hS => hno (hnot hS).1⟩

private theorem bufRt_memRep_trans {rt : BufRt} {t₁ t₂ : BufTrie} {m₀ m₁ : ℕ → ℕ} :
    rt.MemRep t₁ m₀ → rt.MemRep t₂ m₀ → rt.MemRep t₁ m₁ → rt.MemRep t₂ m₁
  | ⟨_, _, c₁, d₁, e₁, f₁, g₁, i₁⟩, ⟨a₂, b₂, c₂, d₂, e₂, f₂, g₂, i₂⟩,
    ⟨_, _, c', d', e', f', g', i'⟩ =>
    let hna : t₁.nodeAlloc = t₂.nodeAlloc := c₁.symm.trans c₂
    let hia : t₁.itemAlloc = t₂.itemAlloc := d₁.symm.trans d₂
    ⟨a₂, b₂, c'.trans hna, d'.trans hia,
      fun u hu c hc => (e' u hu c hc).trans ((e₁ u hu c hc).symm.trans (e₂ u hu c hc)),
      fun u h1 h2 =>
        ⟨(f' u h1 (hna ▸ h2)).1.trans ((f₁ u h1 (hna ▸ h2)).1.symm.trans (f₂ u h1 h2).1),
          (f' u h1 (hna ▸ h2)).2.trans ((f₁ u h1 (hna ▸ h2)).2.symm.trans (f₂ u h1 h2).2)⟩,
      fun u hu =>
        ⟨(g' u (hna ▸ hu)).1.trans ((g₁ u (hna ▸ hu)).1.symm.trans (g₂ u hu).1), fun hnz =>
          let h1 := ((g₁ u (hna ▸ hu)).1.symm.trans (g₂ u hu).1).symm ▸ hnz
          ((g' u (hna ▸ hu)).2 h1).trans (((g₁ u (hna ▸ hu)).2 h1).symm.trans ((g₂ u hu).2 hnz))⟩,
      fun id hid =>
        let ⟨x', y', z'⟩ := i' id (hia ▸ hid)
        let ⟨x₁, y₁, z₁⟩ := i₁ id (hia ▸ hid)
        let ⟨x₂, y₂, z₂⟩ := i₂ id hid
        ⟨x'.trans (x₁.symm.trans x₂), y'.trans (y₁.symm.trans y₂), z'.trans (z₁.symm.trans z₂)⟩⟩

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

private theorem drainFrame_sub_insert {fl : FastEpochLayout} {oldRole b cRole : ℕ} :
    drainOldInsertFrame fl oldRole b cRole ⊆ drainOldSlotFrame fl oldRole := by
  rintro a ((((h | h) | h) | h) | rfl)
  · exact .inl (.inl h)
  · exact .inl (.inl h)
  · exact .inl (.inl (Set.subset_union_left h))
  · exact .inl (.inr h)
  · exact .inr (.inr (.inl rfl))

private theorem drainFrame_sub_startTry {fl : FastEpochLayout} {oldRole b tRole : ℕ} :
    (fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9} ⊆
      drainOldSlotFrame fl oldRole := by
  rintro a (h | rfl | rfl | rfl | rfl | rfl)
  · exact .inl (.inl (Set.subset_union_left h))
  all_goals exact .inr (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or,
    or_true])

/-- Advancing `drainPos := drainPos + 1` past an already-inactive `BufOld` slot
(`bufCheckSlot oldTr drainPos = none`) preserves `FastEpochInvGen` and establishes
`DrainOldSlotInactive`. -/
private theorem FastEpochInvGen.of_drainOldSlot_inactive {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {oldTr : BufTrie} {mapOld : ℕ → Option (ℕ × ℕ)} {s₀ t : Memory.State}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta0 : (extractFastMeta fl s₀.mem).tryAct = 0)
    (hrep_old : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr s₀.mem)
    (hv_old : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld)
    (hdp_lt : (extractFastMeta fl s₀.mem).drainPos < oldTr.itemAlloc)
    (hnone : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = none)
    (ht5 : t.mem (fl.metaBase + 5) = (extractFastMeta fl s₀.mem).drainPos + 1)
    (hmod : Memory.Modifies {fl.metaBase + 5} s₀ t) :
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
    (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s₀.mem).curBufRole ∧
    (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s₀.mem).subStep ∧
    (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s₀.mem).bktSalt ∧
    DrainOldSlotInactive fl oldTr s₀ t := by
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hm := offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv.thresh_le ▸ hv.meta_frontier
  have hcur := hinv.role_lt
  obtain ⟨curTr0, oldTr0, mapCur0, mapOld0, mapBTree0, htiers0⟩ := hinv.tiers
  obtain ⟨hv_old0, hia0, hna0, _, hscan0, hsnd0⟩ := (ite_eq_left hsub).mp htiers0.old_half
  obtain ⟨hbp_rep, hbp_bal, _⟩ := hinv.bp_inv
  have hfr_del := drainOldDeleteAdvance_frame
    (oldRole := 1 - (extractFastMeta fl s₀.mem).curBufRole) hv hbp_bal.core (by omega) hcur
    (by omega) (hmod.mono Set.subset_union_right) ht5 hbp_rep htiers0.cur_tier.mem_rep
  have hfm := hfr_del.meta_eq
  obtain ⟨hpt', hsys', hsb', hsf', href', hN', hm1', htr', hkey'⟩ := shadow_frame_preserves hv
    (fun _ ha => Set.mem_singleton_iff.mp ha ▸ Or.inl ⟨by omega, by omega⟩) hmod
    (fun _ hs _ => readPacked_congr hw (fun _ ha => hmod.2 _ (lt_of_lt_of_le ha.2 (by wram_omega))
      fun h5 => by
        have := Set.mem_singleton_iff.mp h5 ▸ ha
        wram_omega) hs) hinv.param_table hinv.bp_inv hinv.seed_bkt hinv.seed_fp hinv.refines
  obtain ⟨⟨_, hz0, _, _⟩, ⟨_, hz, _, _⟩⟩ := And.intro hv_old0.bounds hv_old.bounds
  have hnone0 := (bufCheckSlot_eq_of_memRep htiers0.old_mem_rep hrep_old hz0 hz _).trans hnone
  obtain ⟨⟨_, _, _, hia_r, _⟩, ⟨_, _, _, hia_r0, _⟩⟩ := And.intro hrep_old htiers0.old_mem_rep
  have hia_eq : oldTr.itemAlloc = oldTr0.itemAlloc := hia_r.symm.trans hia_r0
  have hb0 := lt_of_lt_of_le (by decide : 0 < 1024) (large_bounds_lt_n_max hv.thresh_le).1
  obtain ⟨sl0, hsl0, hv0⟩ := (htiers0.bt_tier 0 hb0).slice
  obtain ⟨hbt_t, hcomp_t⟩ := shadow_bt_complete_preserves (b := 0) (shRole := 0) (t := t) hinv
    htiers0 (by rw [hfm]) (fun _ _ => ⟨by rw [hfm], by rw [hfm]⟩)
    (fun b' hb' r' hr' _ sl₂ h => hfr_del.bt_pres b' hb' r' hr' sl₂ h)
    ⟨sl0, hfm.symm ▸ hfr_del.bt_pres 0 hb0 _ (hinv.bkt_meta_bounds 0 hb0).curRole_lt sl0 hsl0,
      hfm.symm ▸ hv0⟩ hkey'
  refine ⟨⟨hpt', hN'.trans hinv.hdr_N, hm1'.trans hinv.mode_zero, hsb', hsf', hsys',
    hinv.bkt_le_capMax, href', hfm.symm ▸ hcur, hfm.symm ▸ hinv.subStep_lt,
    fun b' hb' =>
      let ⟨h1, h2, h3, h4⟩ := hinv.bkt_meta_bounds b' hb'
      ⟨hfm.symm ▸ h1, hfm.symm ▸ h2, hfm.symm ▸ h3, hfm.symm ▸ h4⟩,
    ⟨curTr0, oldTr0, mapCur0, mapOld0, mapBTree0,
      ⟨hfm.symm ▸ hfr_del.cur_memRep, htiers0.cur_tier.valid, fun rk' b' loc' hm =>
        let ⟨hb', hl', u', hrk', hk'⟩ := htiers0.cur_tier.sound rk' b' loc' hm
        ⟨hb', hl', u', hrk', (hkey' b' hb' loc' hl').trans hk'⟩⟩,
      hfm.symm ▸ htiers0.cur_item_le, htiers0.cur_node_le,
      hfm.symm ▸ htr' _ oldTr0 htiers0.old_mem_rep,
      by
        simp only [hfm, hsub, ↓reduceIte]
        exact ⟨hv_old0, hia0, hna0, by omega, fun id hid =>
          if hlt : id < (extractFastMeta fl s₀.mem).drainPos then
            hscan0 id (Nat.lt_min.mpr ⟨hlt, (Nat.lt_min.mp hid).2⟩)
          else (show id = (extractFastMeta fl s₀.mem).drainPos by omega).symm ▸ hnone0,
          fun rk' b' loc' hm =>
            let ⟨hc', hb', hl', u', hrk', hk'⟩ := hsnd0 rk' b' loc' hm
            ⟨hc', hb', hl', u', hrk', (hkey' b' hb' loc' hl').trans hk'⟩⟩,
      hbt_t, hcomp_t, fun b' hb' hsc' =>
        let ⟨h1, h2, h3, h4, sm', hm', hrep_s, hv_s, heq_s⟩ :=
          htiers0.shadow b' hb' (by simpa only [hfm] using hsc')
        ⟨hfm.symm ▸ h1, hfm.symm ▸ h2, hfm.symm ▸ h3, hfm.symm ▸ h4, sm', hm',
          hfm.symm ▸ hfr_del.bt_pres b' hb' _ (shadowRoleOf_lt_and_ne _).1 sm' hrep_s,
          hfm.symm ▸ hv_s, by simpa only [hfm] using heq_s⟩,
      hfm.symm ▸ htiers0.try_le,
      fun h1 => absurd ((by simpa only [hfm] using h1 :
        (extractFastMeta fl s₀.mem).tryAct = 1).symm.trans hta0) Nat.one_ne_zero⟩⟩,
    by rw [hfm], by rw [hfm], by rw [hfm],
    ⟨hnone, by rw [hfm], hfm.symm ▸ hta0, htr' _ oldTr hrep_old,
      by rw [hfm], by rw [hfm], by rw [hfm], by rw [hfm]⟩⟩

/-- Extract a genuine distinct-key `DrainOldSlotCollision` witness when an active `BufOld` slot
`(b, loc)` holding `u` hits `mapBTree b fp = some loc_hit` in Tier 3. -/
private theorem DrainOldSlotCollision.of_btree_hit {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack b loc loc_hit : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {curTr oldTr₁ oldTr : BufTrie} {mapCur mapOld₁ : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ} {s₀ s₁ : Memory.State} (u : Fin fl.U)
    (hinv₁ : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₁.mem s_abs)
    (htiers₁ : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₁.mem
      (fun b' hb' => (hinv₁.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr₁ mapCur mapOld₁
      mapBTree)
    (hsub₁ : (extractFastMeta fl s₁.mem).subStep < qEpochWhp fl.N / 2)
    (hb : b < numBucketsWhp fl.N) (hloc : loc < bp.bktCount b)
    (hbs_eq : (extractFastMeta fl s₁.mem).bktSalt b = (extractFastMeta fl s₀.mem).bktSalt b)
    (hchk₀ : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b, loc))
    (hchk₁ : bufCheckSlot oldTr₁ (extractFastMeta fl s₁.mem).drainPos = some (b, loc))
    (hu_key₀ : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val)
    (hu_key₁ : fastKeyAt fl bp θ_bkt s₁.mem b loc = u.val)
    (hmb : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₁.mem).bktSalt b, (hinv₁.bkt_meta_bounds b hb).bktSalt_lt⟩ u) =
      some loc_hit) :
    ∃ v : Fin fl.U, DrainOldSlotCollision fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ := by
  obtain ⟨u_s, _, hu_val, _, hb_u, _, hs_u⟩ := hinv₁.bktSlot_refines hb hloc
  have hu_eq : u_s = u := Fin.ext (hu_val.trans hu_key₁)
  rw [hu_eq] at hb_u hs_u
  obtain ⟨hl_hit, v, hfp_v, hk_v, _, hd2_v⟩ := (htiers₁.bt_tier b hb).sound _ loc_hit hmb
  obtain ⟨u_sv, _, hu_sv, _, hb_v, _, hs_v⟩ := hinv₁.bktSlot_refines hb hl_hit
  have huv_eq : u_sv = v := Fin.ext (hu_sv.trans hk_v)
  rw [huv_eq] at hb_v hs_v
  obtain ⟨rk_dp, u_dp, hmo_dp, _, _, hrk_dp, hk_dp⟩ := oldCheckSlot_key htiers₁ hsub₁ hchk₁
  have hbs₀ : (extractFastMeta fl s₀.mem).bktSalt b < sMaxWhp fl.c fl.N :=
    hbs_eq ▸ (hinv₁.bkt_meta_bounds b hb).bktSalt_lt
  have hsf : (⟨(extractFastMeta fl s₁.mem).bktSalt b, (hinv₁.bkt_meta_bounds b hb).bktSalt_lt⟩ :
      Fin (sMaxWhp fl.c fl.N)) = ⟨(extractFastMeta fl s₀.mem).bktSalt b, hbs₀⟩ := Fin.ext hbs_eq
  refine ⟨v, hb, hbs₀, hchk₀, hu_key₀,
    fun he => hd2_v b loc (he ▸ (Fin.ext (hk_dp.symm.trans hu_key₁) : u_dp = u) ▸ hrk_dp.symm ▸
      hmo_dp) (he ▸ hu_key₁),
    hs_u.symm ▸ Option.some_ne_none _, hs_v.symm ▸ Option.some_ne_none _, hb_u, hb_v,
    (congrArg (fun s => fpHash fl.c fl.U fl.N θ_fp s u) hsf).symm.trans
      (hfp_v.symm.trans (congrArg (fun s => fpHash fl.c fl.U fl.N θ_fp s v) hsf))⟩

/-- Compose `FastShadowPost` (`s₀ → s₁`) with `DrainOldInsertPost` (`s₁ → t`), transporting the
`BufOld` deletion representation onto `oldTr` and establishing `DrainOldSlotInserted`. -/
private theorem DrainOldSlotInserted.of_shadow_insert {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {curTr₁ oldTr₁ oldTr : BufTrie} {mapOld₁ mapOld : ℕ → Option (ℕ × ℕ)}
    {s₀ s₁ t : Memory.State} (u : Fin fl.U)
    (hwf₁ : Memory.WellFormed w s₁) (hr₁ : FastLayoutReady w fl s₁)
    (hscal₁ : ShadowScalarsPres fl b s₀.mem s₁.mem)
    (hb : b < numBucketsWhp fl.N) (hloc : loc < bp.bktCount b)
    (hrep₁ : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₁.mem).curBufRole)).MemRep oldTr₁ s₁.mem)
    (hrep : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr s₁.mem)
    (hv₁ : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr₁ mapOld₁)
    (hv : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld)
    (hchk₀ : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b, loc))
    (hu_key₀ : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val)
    (hp : DrainOldInsertPost slackCur fl bp w slack b (fpReducedKey fl.c fl.U fl.N θ_fp u)
      θ_bkt θ_fp s_abs curTr₁ oldTr₁ s₁ t) :
    DrainOldSlotInserted fl bp θ_bkt θ_fp oldTr b loc u s₀ t := by
  have hold : _ < 2 := (Nat.sub_le 1 (extractFastMeta fl s₀.mem).curBufRole).trans_lt (by decide)
  obtain ⟨_, _, -, hs₁, -, -, _, _, _, hd₁⟩ := (fastBufDeleteProg_framedTriple (args :=
    ⟨fl.pBase, 1 - (extractFastMeta fl s₀.mem).curBufRole, fpReducedKey fl.c fl.U fl.N θ_fp u⟩)
    hwf₁ hr₁ rfl hold (hscal₁.curBufRole ▸ hrep₁) hv₁).exists_eq
  obtain ⟨_, _, -, hs₂, -, -, _, _, _, hd₂⟩ := (fastBufDeleteProg_framedTriple (args :=
    ⟨fl.pBase, 1 - (extractFastMeta fl s₀.mem).curBufRole, fpReducedKey fl.c fl.U fl.N θ_fp u⟩)
    hwf₁ hr₁ rfl hold hrep hv).exists_eq
  exact ⟨hb, hloc, hchk₀, hu_key₀, hp.drainPos_eq.trans (congrArg (· + 1) hscal₁.drainPos),
    hp.tryAct_zero,
    bufRt_memRep_trans hd₁ ((hs₁.symm.trans hs₂) ▸ hd₂) (hscal₁.curBufRole ▸ hp.old_memRep),
    fun b' hne =>
      let ⟨a₁, a₂, a₃, a₄⟩ := hp.other_bkt b' hne
      let ⟨b₁, b₂, b₃, b₄⟩ := hscal₁.other b' hne
      ⟨a₁.trans b₁, a₂.trans b₂, a₃.trans b₃, a₄.trans b₄⟩⟩

/-- Compose `FastShadowPost` (`s₀ → s₁`) with `startTrySaltProg_inv` (`s₁ → t`) after a Tier-3
collision at `shadowCode b = 0`, establishing `DrainOldSlotStartTry`. -/
private theorem DrainOldSlotStartTry.of_shadow_startTry {fl : FastEpochLayout}
    {bp : BlockPoolState} {w b loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {oldTr : BufTrie} {u v : Fin fl.U}
    {s₀ s₁ t : Memory.State} (hr₀ : FastLayoutReady w fl s₀) (hv₁ : fl.Valid w s₁.frontier)
    (hscal₁ : ShadowScalarsPres fl b s₀.mem s₁.mem)
    (hs₁_eq : s₁ = (Memory.spec 0).clientState s₀ (fastShadowSteps8Prog (fl.pBase, b)))
    (hcol : DrainOldSlotCollision fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀)
    (hsc₁ : (extractFastMeta fl s₁.mem).shadowCode b = 0)
    (hrep_old : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr s₁.mem)
    (hmod : Memory.Modifies
      ((fl.btL.toSliceRef b (tryRoleOf ((extractFastMeta fl s₁.mem).curRole b))).hdrOwnedSet
        fl.btL.toPoolBounds ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7,
          fl.metaBase + 8, fl.metaBase + 9}) s₁ t)
    (hfmt : extractFastMeta fl t.mem =
      { extractFastMeta fl s₁.mem with
        tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 })
    (hlk_ne : (Memory.spec 0).clientResult s₁ (fastBTreeLookupProg
      ⟨fl.pBase, b, (extractFastMeta fl s₁.mem).curRole b,
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₁.mem).bktSalt b,
          (congrFun hscal₁.bktSalt b).symm ▸ hcol.bktSalt_lt⟩ u⟩) ≠ (0, 0)) :
    DrainOldSlotStartTry fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ t := by
  have hrep_t := shadow_trie_congr hv₁ (fun a ha => by
    rcases ha with ha | rfl | rfl | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound hv₁ (Or.inl (Set.subset_union_left ha))
    all_goals exact Or.inl ⟨by omega, by omega⟩) hmod _ oldTr hrep_old
  refine ⟨hcol, hfmt.symm ▸ rfl, hfmt.symm ▸ rfl, hfmt.symm ▸ rfl, hfmt.symm ▸ rfl,
    hfmt.symm ▸ rfl, (congrArg FastEpochMeta.drainPos hfmt).trans hscal₁.drainPos,
    hfmt.symm ▸ hsc₁, hrep_t, fun hsc₀ hlk0 => ?_⟩
  have hs10 : s₁ = s₀ := hs₁_eq.trans (fastShadowSteps8Prog_eq_of_shadowZero hr₀ hsc₀)
  subst hs10
  exact hlk_ne hlk0

private abbrev DrainActive (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (oldTr : BufTrie) (s₀ t : Memory.State) : Prop :=
  DrainOldSlotInactive fl oldTr s₀ t ∨
  (∃ (b loc : ℕ) (u : Fin fl.U), DrainOldSlotInserted fl bp θ_bkt θ_fp oldTr b loc u s₀ t) ∨
  (∃ (b loc : ℕ) (u v : Fin fl.U),
    DrainOldSlotShadowStall fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ t) ∨
  (∃ (b loc : ℕ) (u v : Fin fl.U),
    DrainOldSlotStartTry fl bp θ_bkt θ_fp s_abs oldTr b loc u v s₀ t)

private abbrev DrainCases (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (oldTr : BufTrie) (s₀ t : Memory.State) : Prop :=
  (oldTr.itemAlloc ≤ (extractFastMeta fl s₀.mem).drainPos → t = s₀) ∧
  ((extractFastMeta fl s₀.mem).drainPos < oldTr.itemAlloc →
    DrainActive fl bp θ_bkt θ_fp s_abs oldTr s₀ t)

private structure DrainCore (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) (P : Prop) : Prop where
  wf : Memory.WellFormed w t
  fr : t.frontier = s₀.frontier
  inv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs
  cb : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s₀.mem).curBufRole
  ss : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s₀.mem).subStep
  bs : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s₀.mem).bktSalt
  out : P

private theorem drainOldActiveBody_ft {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {oldTr : BufTrie} {mapOld : ℕ → Option (ℕ × ℕ)}
    {s₀ s₁ : Memory.State} (u : Fin fl.U)
    (hv₀ : fl.Valid w s₀.frontier)
    (hinv₀ : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hwf₁ : Memory.WellFormed w s₁)
    (hsh : FastShadowPost slackCur fl bp slack b 8 θ_bkt θ_fp s_abs s₀ s₁)
    (hs₁_eq : s₁ = (Memory.spec 0).clientState s₀ (fastShadowSteps8Prog (fl.pBase, b)))
    (hsub₀ : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta₀ : (extractFastMeta fl s₀.mem).tryAct = 0) (hb : b < numBucketsWhp fl.N)
    (hloc : loc < bp.bktCount b)
    (hrep_old : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr s₁.mem)
    (hv_old : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld)
    (hchk₀ : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b, loc))
    (hu_key₀ : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val)
    (hu_key₁ : fastKeyAt fl bp θ_bkt s₁.mem b loc = u.val) :
    let fm₀ := extractFastMeta fl s₀.mem
    let oldRole := 1 - fm₀.curBufRole
    Memory.FramedTriple w s₁ (drainOldActiveBodyProg ⟨fl.pBase, oldRole, fm₀.drainPos, b, loc⟩)
      (5367 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c)
      (drainOldSlotFrame fl oldRole) fun _ t =>
        DrainCore slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t
          (DrainActive fl bp θ_bkt θ_fp s_abs oldTr s₀ t) := by
  obtain ⟨hfr₁, hinv₁, _, hscal₁, hslack₁⟩ := hsh
  have hv₁ : fl.Valid w s₁.frontier := hfr₁.symm ▸ hv₀
  have hr₁ := hinv₁.ready hv₁ rfl
  obtain ⟨_, oldTr₁, _, _, mapBTree₁, htiers₁⟩ := hinv₁.tiers
  have hv_old₁ := ((ite_eq_left (hscal₁.subStep.symm ▸ hsub₀)).mp htiers₁.old_half).1
  obtain ⟨sl₁, hrep_sl₁, hv_sl₁⟩ := (htiers₁.bt_tier b hb).slice
  obtain ⟨hcnt, hbp, hrec, hrk, h5, h12, hfp, hlk, h15⟩ :=
    bktSlotRead_ft u hv₁ hinv₁ hb hloc hrep_sl₁ hv_sl₁ hu_key₁
  obtain ⟨⟨_, hz₁, _, _⟩, ⟨_, hz, _, _⟩⟩ := And.intro hv_old₁.bounds hv_old.bounds
  have hchk₁ := (bufCheckSlot_eq_of_memRep htiers₁.old_mem_rep
    (hscal₁.curBufRole.symm ▸ hrep_old) hz₁ hz _).trans (hscal₁.drainPos ▸ hchk₀)
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr₁⟩).2
  have hp11 : s₁.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv₁.param_table 11 (by decide)
  unfold drainOldActiveBodyProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 4 (framed_triple_step [hp11, eq_true hb, eq_true hloc])
    iterate 7 framed_triple_step
    rcases hmb : mapBTree₁ b (fpHash _ _ _ θ_fp ⟨_, (hinv₁.bkt_meta_bounds b hb).bktSalt_lt⟩ u)
      with _ | loc_hit <;> dsimp only
    · rw [ite_eq_left rfl]
      have hins := drainOldInsertNoCollProg_framedTriple u hv₁ hwf₁ hinv₁ htiers₁
        (hscal₁.subStep.symm ▸ hsub₀) (hscal₁.tryAct.trans hta₀) hchk₁ hu_key₁ hmb fun hsc =>
          let ⟨_, hw, hc⟩ := hslack₁ hsc
          ⟨(Nat.add_le_add_left (by decide : 4 ≤ 8) _).trans hw, hc⟩
      simp only [hscal₁.curBufRole, hscal₁.drainPos] at hins
      exact (hins.frame_mono drainFrame_sub_insert).mono le_rfl fun _ t hp => ⟨hp.wellFormed,
        hp.frontier_eq.trans hfr₁, hp.inv, hp.curBufRole_eq.trans hscal₁.curBufRole,
        hp.subStep_eq.trans hscal₁.subStep, hp.bktSalt_eq.trans hscal₁.bktSalt,
        .inr (.inl ⟨b, loc, u, DrainOldSlotInserted.of_shadow_insert u hwf₁ hr₁ hscal₁ hb hloc
          htiers₁.old_mem_rep hrep_old hv_old₁ hv_old hchk₀ hu_key₀ hp⟩)⟩
    · rw [ite_eq_right Nat.one_ne_zero]
      refine Memory.FramedTriple.mono (c := 7 + 41) ?_ (by omega) fun _ _ => id
      obtain ⟨v, hcol⟩ := DrainOldSlotCollision.of_btree_hit u hinv₁ htiers₁
        (hscal₁.subStep.symm ▸ hsub₀) hb hloc (congrFun hscal₁.bktSalt b) hchk₀ hchk₁
        hu_key₀ hu_key₁ hmb
      framed_triple_step
      by_cases hsc₁ : (extractFastMeta fl s₁.mem).shadowCode b = 0
      · rw [ite_eq_left hsc₁]
        exact (startTrySaltProg_inv hwf₁ hv₁ hinv₁ (hscal₁.subStep.symm ▸ hsub₀)
          (hscal₁.tryAct.trans hta₀) hb hsc₁).weaken drainFrame_sub_startTry
          fun _ t ⟨hwt, hfrt, ht, hfm⟩ hmod => ⟨hwt, hfrt.trans hfr₁, ht,
            hfm.symm ▸ hscal₁.curBufRole, hfm.symm ▸ hscal₁.subStep, hfm.symm ▸ hscal₁.bktSalt,
            .inr (.inr (.inr ⟨b, loc, u, v, DrainOldSlotStartTry.of_shadow_startTry
              (hinv₀.ready hv₀ rfl) hv₁ hscal₁ hs₁_eq hcol hsc₁ hrep_old hmod hfm fun h0 =>
                Nat.zero_ne_one (Prod.mk.inj (show (0, 0) = (1, loc_hit) by
                  simpa only [hmb] using h0.symm.trans (client_of_load_framedTriple hlk).1)).1⟩))⟩
      · rw [ite_eq_right hsc₁]
        exact Memory.FramedTriple.pure ⟨hwf₁, hfr₁, hinv₁, hscal₁.curBufRole, hscal₁.subStep,
          hscal₁.bktSalt, .inr (.inr (.inl ⟨b, loc, u, v, hcol, hs₁_eq, hsc₁,
            hscal₁.tryAct.trans hta₀, hscal₁.drainPos, hrep_old, hscal₁.other⟩))⟩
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
  have hr₀ := hinv.ready hv rfl
  have hold : _ < 2 := (Nat.sub_le 1 (extractFastMeta fl s₀.mem).curBufRole).trans_lt (by decide)
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr₀⟩).2
  obtain ⟨h3, h4, h5⟩ := readMeta345_ft hr₀
  have hia := (fastBufItemAllocProg_framedTriple hr₀ hold hrep_old).mono le_rfl fun _ _ p => p.symm
  have hcs := bufCheckSlot_ft (id := (extractFastMeta fl s₀.mem).drainPos) hr₀ hold hrep_old hv_old
  have hia_le : oldTr.itemAlloc ≤ qEpochWhp fl.N :=
    let ⟨_, h, _, _, _, _, _, _⟩ := hrep_old
    h
  refine FramedTriple.weaken (Q₁ := fun _ t => DrainCore slackCur fl bp w slack θ_bkt θ_fp s_abs
      s₀ t (DrainCases fl bp θ_bkt θ_fp s_abs oldTr s₀ t)) ?_ Set.Subset.rfl fun _ _ h hmod =>
    let ⟨hcur_t, hio_t, hout_t⟩ := drainOldSlotFrame_pres hv hinv.role_lt hold (by omega) hmod
    ⟨h.wf, h.fr, h.inv, hcur_t, hio_t, hout_t, h.cb, h.ss, h.bs, h.out.1, h.out.2⟩
  unfold drainOldSlotProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 4 framed_triple_step
    framed_triple_step [hinv.param_table 23 (by decide), FastEpochLayout.paramWord,
      Nat.shiftRight_one, eq_true (⟨hinv.role_lt, hsub⟩ :
        s₀.mem (fl.metaBase + 3) < 2 ∧ s₀.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2)]
    framed_triple_step
    by_cases hdp : (extractFastMeta fl s₀.mem).drainPos < oldTr.itemAlloc
    · rw [ite_eq_left (⟨hia_le, hdp⟩ : _ ≤ qEpochWhp fl.N ∧ s₀.mem (fl.metaBase + 5) < _)]
      refine FramedTriple.mono (c := 22 + (8 * fastShadowStepCost fl.c +
          (5367 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 2 * cTabWhp fl.c)))
        (Q := fun _ t => DrainCore slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t
          (DrainActive fl bp θ_bkt θ_fp s_abs oldTr s₀ t)) ?_ le_rfl fun _ _ h =>
        ⟨h.wf, h.fr, h.inv, h.cb, h.ss, h.bs, fun hl => absurd hdp hl.not_gt, fun _ => h.out⟩
      framed_triple_step
      rcases hchk : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos with _ | ⟨b, loc⟩
      · simp only [Option.elim_none, ↓reduceIte]
        refine FramedTriple.mono (c := 2) ?_ (by omega) fun _ _ => id
        exact ((fastWriteMetaProg_framedTriple hr₀ (off := 5)
          (val := (extractFastMeta fl s₀.mem).drainPos + 1) ⟨by decide, by decide⟩
          (drainPos_succ_lt_pow hv (hdp.trans_le hia_le))).wellFormed hwf).weaken
          (fun _ h => Or.inr (Or.inr (Or.inl (Set.mem_singleton_iff.mp h))))
          fun _ t ⟨⟨_, ht, _⟩, hwt⟩ hmod =>
            let ⟨hinv', hcb', hss', hbs', hin'⟩ :=
              FastEpochInvGen.of_drainOldSlot_inactive (t := t) hv hinv hsub hta0 hrep_old hv_old
                hdp hchk (by simp only [ht, Function.update_self]) hmod
            ⟨hwt, by rw [ht], hinv', hcb', hss', hbs', Or.inl hin'⟩
      · simp only [Option.elim_some, Nat.one_ne_zero, ↓reduceIte]
        obtain ⟨_, _, _, _, _, htiers0⟩ := hinv.tiers
        obtain ⟨_, hz0, _, _⟩ := ((ite_eq_left hsub).mp htiers0.old_half).1.bounds
        obtain ⟨_, hz, _, _⟩ := hv_old.bounds
        obtain ⟨_, u, _, hb, hloc, _, hu_key0⟩ := oldCheckSlot_key htiers0 hsub
          ((bufCheckSlot_eq_of_memRep htiers0.old_mem_rep hrep_old hz0 hz _).trans hchk)
        exact Memory.FramedTriple.call (fastShadowSteps8_of_inv hwf hv hinv hb) Set.Subset.rfl
          fun _ s₁ ⟨hs₁_eq, hwf₁, hsh₁, htr₁, hkey₁⟩ _ =>
            drainOldActiveBody_ft u hv hinv hwf₁ hsh₁ hs₁_eq hsub hta0 hb hloc
              (htr₁ _ oldTr hrep_old) hv_old hchk hu_key0 ((hkey₁ b hb loc hloc).trans hu_key0)
    · rw [ite_eq_right fun h : _ ≤ qEpochWhp fl.N ∧ s₀.mem (fl.metaBase + 5) < _ => hdp h.2]
      exact FramedTriple.pure ⟨hwf, rfl, hinv, rfl, rfl, rfl, fun _ => rfl, fun h => (hdp h).elim⟩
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
