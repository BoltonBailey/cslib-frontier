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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.Frame

/-!
# Large-Epoch 3-Tier Invariant and Per-Tier Checkers (`LargeEpochTierProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) built atop
`LargeEpochAccessProg`: pure `FastEpochMeta` snapshot, structured 3-tier
`FastEpochInvGen` / `FastEpochInv` (`fallbackMode = 0` at `metaBase + 1`; scalars `[2, 10)`),
and read-only per-tier lookup programs `fastCheckTrieRoleProg` and `fastCheckBTreeProg`
(`Memory.FramedTriple`, `RealizesBounded .exact`, `¬ReadsWidth`, write frame `∅`). Full 3-tier
probe `fastProbeProg` and `fastQueryProg` follow in `LargeEpochProbeProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochMeta`, `extractFastMeta`:
  pure snapshot of fast-path scalar lanes (`[2, 10)`) and per-bucket lanes (`5, 12..15`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.shadowRoleOf`, `tryRoleOf`,
  `fastKeyAt`: per-bucket B+-tree role rotation and Feistel key reconstruction helpers.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBucketMetaBounds`,
  `FastBufTrieTierInv`, `FastBTreeSliceInv`, `FastOldClearBound`, `FastShadowSliceOk`,
  `FastShadowCompInv`, `FastTrySaltInv`,
  `FastEpochTiers`, `FastEpochTiersInv`, `FastBktSeedRep`, `FastFpSeedRep`, `FastEpochInvGen`,
  `FastEpochInv`, `FastEpochInvPre`,
  `FastEpochQueryPre`, `FastCheckTrieArgs`, `FastCheckTrieResult`, `FastCheckTriePre`,
  `FastCheckBTreeArgs`, `FastCheckBTreeResult`:
  structured 3-tier invariant, word-encoded checker argument/result records (`WordEncoding`),
  and checker preconditions.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastCheckTrieRoleProg`,
  `fastCheckBTreeProg`: read-only per-tier lookup programs (`S = ∅`, `¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochInvGen.bktSlot_refines`,
  `fastKeyAt_eq_iff`, `FastEpochInvGen.bktSlot_of_some`, `FastEpochInv.of_zero`:
  pool-slot refinement, `(bucket, quotient)` key equivalence, `s_abs` lookup bridges,
  and empty-memory initialization.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastCheckTrieRoleProg_framedTriple`,
  `fastCheckTrieRoleProg_miss_or_coll`, `realizesBounded_fastCheckTrieRole`,
  `fastCheckBTreeProg_framedTriple`, `realizesBounded_fastCheckBTree`: exact
  `Memory.FramedTriple` (`S = ∅`) and `RealizesBounded .exact` certificates for per-tier checks.

## Implementation notes

Auxiliary helper lemmas kept public outside `## Main results` for downstream probe and transition
modules: `readPacked_bktSalt_eq`, `readPacked_curRole_eq` (packed bucket lane projections),
`shadowRoleOf_lt_and_ne`, `tryRoleOf_lt_and_ne` (`< 3` and distinctness bounds for rotated
B+-tree roles), `FastEpochInvGen.ready`, `FastEpochInvGen.no_bktSlot_of_none`,
`toBufRt_memRep_empty`, `toSliceRef_memRep_zero` (empty tier memory-representation constructors),
`fastBktSlotEval_setup` (shared bucket-slot client-evaluation setup), and
`FastEpochInv.exists_zero_witness` (reusable well-formed zero-state `FastEpochInv` witness for
`private example` non-vacuity checks).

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
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Pure `FastEpochMeta`, Role Helpers, and Structured `FastEpochInvGen` -/

/-- Pure snapshot of the fast-path scalar (`[2, 10)`) and per-bucket (`5, 12..15`) control
lanes. -/
structure FastEpochMeta where
  /-- Number of insertions performed on the `tryRoleOf` B+-tree (scalar offset `metaBase + 2`). -/
  tryIns : ℕ
  /-- Active `BufCur` trie role (`0` or `1`; scalar offset `metaBase + 3`). -/
  curBufRole : ℕ
  /-- Current sub-epoch step counter in `[0, qEpochWhp N)` (scalar offset `metaBase + 4`). -/
  subStep : ℕ
  /-- Next `BufOld` item slot to drain during `subStep < Q / 2` (scalar offset `metaBase + 5`). -/
  drainPos : ℕ
  /-- Candidate salt-search active flag (`0` inactive, `1` active; scalar offset `metaBase + 6`). -/
  tryAct : ℕ
  /-- Target bucket index of the active candidate salt search (scalar offset `metaBase + 7`). -/
  tryBkt : ℕ
  /-- Candidate salt value currently being tested for `tryBkt` (scalar offset `metaBase + 8`). -/
  trySalt : ℕ
  /-- Next bucket-local slot to insert into `tryRoleOf` (scalar offset `metaBase + 9`). -/
  tryPos : ℕ
  /-- Per-bucket active fingerprint salt (lane `5` of `offBktMeta`). -/
  bktSalt : ℕ → ℕ
  /-- Per-bucket active B+-tree slice role in `{0, 1, 2}` (lane `12` of `offBktMeta`). -/
  curRole : ℕ → ℕ
  /-- Per-bucket insertion counter for the active `curRole` B+-tree (lane `13` of `offBktMeta`). -/
  curIns : ℕ → ℕ
  /-- Per-bucket insertion counter for the `shadowRoleOf` B+-tree (lane `14` of `offBktMeta`). -/
  shadowIns : ℕ → ℕ
  /-- Per-bucket encoded shadow-compaction state word (lane `15` of `offBktMeta`). -/
  shadowCode : ℕ → ℕ

/-- Extract `FastEpochMeta` from memory `mem` at `fl`. -/
@[expose] def extractFastMeta (fl : FastEpochLayout) (mem : ℕ → ℕ) : FastEpochMeta where
  tryIns := mem (fl.metaBase + 2)
  curBufRole := mem (fl.metaBase + 3)
  subStep := mem (fl.metaBase + 4)
  drainPos := mem (fl.metaBase + 5)
  tryAct := mem (fl.metaBase + 6)
  tryBkt := mem (fl.metaBase + 7)
  trySalt := mem (fl.metaBase + 8)
  tryPos := mem (fl.metaBase + 9)
  bktSalt := fun b =>
    if b < numBucketsWhp fl.N then
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
        (16 * b + 5)
    else 0
  curRole := fun b =>
    if b < numBucketsWhp fl.N then
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
        (16 * b + 12)
    else 0
  curIns := fun b =>
    if b < numBucketsWhp fl.N then
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
        (16 * b + 13)
    else 0
  shadowIns := fun b =>
    if b < numBucketsWhp fl.N then
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
        (16 * b + 14)
    else 0
  shadowCode := fun b =>
    if b < numBucketsWhp fl.N then
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
        (16 * b + 15)
    else 0

/-- Bucket lane `5` of `offBktMeta` equals `(extractFastMeta fl mem).bktSalt b` for valid `b`. -/
theorem readPacked_bktSalt_eq {fl : FastEpochLayout} {b : ℕ} {mem : ℕ → ℕ}
    (hb : b < numBucketsWhp fl.N) :
    readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
      (16 * b + 5) = (extractFastMeta fl mem).bktSalt b := by
  simp only [extractFastMeta, hb, ↓reduceIte]

/-- Bucket lane `12` of `offBktMeta` equals `(extractFastMeta fl mem).curRole b` for valid `b`. -/
theorem readPacked_curRole_eq {fl : FastEpochLayout} {b : ℕ} {mem : ℕ → ℕ}
    (hb : b < numBucketsWhp fl.N) :
    readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
      (16 * b + 12) = (extractFastMeta fl mem).curRole b := by
  simp only [extractFastMeta, hb, ↓reduceIte]

/-- Shadow compaction role (equal to `(curRole + 1) % 3` for `curRole < 3`) of bucket `b`. -/
@[expose] def shadowRoleOf (r : ℕ) : ℕ :=
  if r = 0 then 1 else if r = 1 then 2 else 0

/-- Candidate salt-search role (equal to `(curRole + 2) % 3` for `curRole < 3`) of bucket `b`. -/
@[expose] def tryRoleOf (r : ℕ) : ℕ :=
  if r = 0 then 2 else if r = 1 then 0 else 1

/-- `shadowRoleOf r` stays `< 3` and differs from `r` for every `r : ℕ`. -/
theorem shadowRoleOf_lt_and_ne (r : ℕ) :
    shadowRoleOf r < 3 ∧ shadowRoleOf r ≠ r := by
  unfold shadowRoleOf
  split_ifs
  all_goals omega

/-- `tryRoleOf r` stays `< 3` and differs from both `r` and `shadowRoleOf r` for every `r : ℕ`. -/
theorem tryRoleOf_lt_and_ne (r : ℕ) :
    tryRoleOf r < 3 ∧ tryRoleOf r ≠ r ∧ tryRoleOf r ≠ shadowRoleOf r := by
  unfold tryRoleOf shadowRoleOf
  split_ifs
  all_goals omega

/-- Reconstructed key stored at `(b, loc)` in `fl.sysL` under `bp` and `θ_bkt`. -/
@[expose] def fastKeyAt (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (mem : ℕ → ℕ) (b loc : ℕ) : ℕ :=
  feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) b
    (fl.sysL.bpPairAt bp mem b loc).1

/-- Per-bucket control bounds for `b < numBucketsWhp fl.N` in `FastEpochMeta`. -/
structure FastBucketMetaBounds (fm : FastEpochMeta) (c N b : ℕ) : Prop where
  /-- Active fingerprint salt lies below `sMaxWhp c N`. -/
  bktSalt_lt : fm.bktSalt b < sMaxWhp c N
  /-- Active B+-tree slice role lies in `{0, 1, 2}`. -/
  curRole_lt : fm.curRole b < 3
  /-- Active B+-tree slice insertion counter stays within `8 * slabScale N ^ 12`. -/
  curIns_le : fm.curIns b ≤ 8 * slabScale N ^ 12
  /-- Idle buckets (`shadowCode = 0` and not active salt-search target) keep
  `curIns b < 6 * slabScale N ^ 12`. -/
  idle_curIns_lt : fm.shadowCode b = 0 → ¬(fm.tryAct = 1 ∧ fm.tryBkt = b) →
    fm.curIns b < 6 * slabScale N ^ 12

/-- Soundness and memory representation of one `BufTrie` tier (`BufCur` or `BufOld`). -/
structure FastBufTrieTierInv (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (mem : ℕ → ℕ) (role : ℕ) (tr : BufTrie) (mapFn : ℕ → Option (ℕ × ℕ)) : Prop where
  /-- `BufRt` representation in memory at `fl.trieL.toBufRt role`. -/
  mem_rep : (fl.trieL.toBufRt role).MemRep tr mem
  /-- Exact `ValidBufTrie` invariant for `mapFn`. -/
  valid : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn
  /-- Every mapped reduced key points to a live `(b, loc)` holding a key hashing to `rk`. -/
  sound : ∀ rk b loc, mapFn rk = some (b, loc) →
    b < numBucketsWhp fl.N ∧ loc < bp.bktCount b ∧
    ∃ u : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u = rk ∧
      fastKeyAt fl bp θ_bkt mem b loc = u.val

/-- Per-bucket Tier-3 B+-tree invariant (`BTree(b, curRole b)`). -/
structure FastBTreeSliceInv (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (mem : ℕ → ℕ) (mapCur mapOld : ℕ → Option (ℕ × ℕ)) (b : ℕ)
    (hsalt : (extractFastMeta fl mem).bktSalt b < sMaxWhp fl.c fl.N)
    (mapFn : ℕ → Option ℕ) : Prop where
  /-- Concrete `BTreeSlice` stored at `(b, fm.curRole b)` and valid for `fm.curIns b`. -/
  slice : ∃ sl : BTreeSlice,
    (fl.btL.toSliceRef b ((extractFastMeta fl mem).curRole b)).MemRep fl.btL.nSlice sl mem ∧
    ValidWhpSlice fl.N ((extractFastMeta fl mem).curIns b) sl mapFn
  /-- Every fingerprint match in `mapFn` identifies a live slot disjoint from `mapCur` and
  `mapOld`. -/
  sound : ∀ fp loc, mapFn fp = some loc →
    loc < bp.bktCount b ∧
    ∃ u : Fin fl.U,
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl mem).bktSalt b, hsalt⟩ u = fp ∧
      fastKeyAt fl bp θ_bkt mem b loc = u.val ∧
      (∀ b₁ loc₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₁, loc₁) →
        fastKeyAt fl bp θ_bkt mem b₁ loc₁ ≠ u.val) ∧
      (∀ b₂ loc₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₂, loc₂) →
        fastKeyAt fl bp θ_bkt mem b₂ loc₂ ≠ u.val)

/-- Clear-half `BufOld` clearability and remaining-node-count bound at sub-epoch step `subStep`. -/
abbrev FastOldClearBound (fl : FastEpochLayout) (subStep : ℕ) (oldTr : BufTrie) : Prop :=
  ClearableBufTrie oldTr ∧
  oldTr.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * qEpochWhp fl.N) -
    4 * (cTabWhp fl.c + 2) * (subStep - qEpochWhp fl.N / 2))

/-- Single-bucket shadow compaction slice representation and `[0, shPos)` prefix refinement of
`mb`. -/
abbrev FastShadowSliceOk (fl : FastEpochLayout) (mem : ℕ → ℕ) (b role ins shPos : ℕ)
    (mb : ℕ → Option ℕ) : Prop :=
  ∃ (slSh : BTreeSlice) (shMap : ℕ → Option ℕ),
    (fl.btL.toSliceRef b (shadowRoleOf role)).MemRep fl.btL.nSlice slSh mem ∧
    ValidWhpSlice fl.N ins slSh shMap ∧
    ∀ fp, shMap fp =
      match mb fp with
      | some loc => if loc < shPos then some loc else none
      | none => none

/-- Deamortized shadow compaction invariant (`shadowCode b = 1 + shPos`). -/
structure FastShadowCompInv (fl : FastEpochLayout) (bp : BlockPoolState) (mem : ℕ → ℕ)
    (mapBTree : ℕ → ℕ → Option ℕ) (b : ℕ) : Prop where
  /-- Current scan cursor lies strictly below `bp.bktCount b`. -/
  shPos_lt : (extractFastMeta fl mem).shadowCode b - 1 < bp.bktCount b
  /-- Shadow compaction does not overlap active candidate salt search on bucket `b`. -/
  not_try : ¬((extractFastMeta fl mem).tryAct = 1 ∧ (extractFastMeta fl mem).tryBkt = b)
  /-- Work budget coupling shadow insertions and remaining slots. -/
  work_le :
    4 * (extractFastMeta fl mem).shadowIns b +
      5 * (bp.bktCount b - ((extractFastMeta fl mem).shadowCode b - 1)) ≤ 20 * slabScale fl.N ^ 12
  /-- Active insertion excess coupled to remaining shadow scan slots. -/
  cur_excess_le :
    8 * ((extractFastMeta fl mem).curIns b - 6 * slabScale fl.N ^ 12) +
      (bp.bktCount b - ((extractFastMeta fl mem).shadowCode b - 1)) ≤ 4 * slabScale fl.N ^ 12
  /-- Shadow slice `shadowRoleOf (curRole b)` matches the `[0, shPos)` prefix of `mapBTree b`. -/
  slice_refines :
    FastShadowSliceOk fl mem b ((extractFastMeta fl mem).curRole b)
      ((extractFastMeta fl mem).shadowIns b) ((extractFastMeta fl mem).shadowCode b - 1)
      (mapBTree b)

/-- Active candidate salt-search invariant (`tryAct = 1`). -/
structure FastTrySaltInv (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (mem : ℕ → ℕ)
    (hsalt : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl mem).bktSalt b < sMaxWhp fl.c fl.N)
    (mapBTree : ℕ → ℕ → Option ℕ) : Prop where
  /-- Candidate salt search only runs during the drain half `subStep < Q / 2`. -/
  subStep_lt : (extractFastMeta fl mem).subStep < qEpochWhp fl.N / 2
  /-- Target bucket index lies below `numBucketsWhp fl.N`. -/
  tryBkt_lt : (extractFastMeta fl mem).tryBkt < numBucketsWhp fl.N
  /-- Candidate salt lies below `sMaxWhp fl.c fl.N`. -/
  trySalt_lt : (extractFastMeta fl mem).trySalt < sMaxWhp fl.c fl.N
  /-- Current scan position does not exceed `bp.bktCount tryBkt`. -/
  tryPos_le : (extractFastMeta fl mem).tryPos ≤ bp.bktCount (extractFastMeta fl mem).tryBkt
  /-- Target bucket is not simultaneously running shadow compaction. -/
  shadowCode_zero : (extractFastMeta fl mem).shadowCode (extractFastMeta fl mem).tryBkt = 0
  /-- Work budget coupling candidate insertions and remaining scan slots. -/
  work_le :
    4 * (extractFastMeta fl mem).tryIns +
      5 * (bp.bktCount (extractFastMeta fl mem).tryBkt - (extractFastMeta fl mem).tryPos) ≤
      20 * slabScale fl.N ^ 12
  /-- Candidate B+-tree slice matches the `[0, tryPos)` prefix rehashed under `trySalt`. -/
  slice_refines :
    let fm := extractFastMeta fl mem
    ∃ (slTry : BTreeSlice) (tryMap : ℕ → Option ℕ),
      (fl.btL.toSliceRef fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))).MemRep
        fl.btL.nSlice slTry mem ∧
      ValidWhpSlice fl.N fm.tryIns slTry tryMap ∧
      (∀ fp loc, tryMap fp = some loc →
        loc < fm.tryPos ∧
        ∃ u : Fin fl.U,
          fastKeyAt fl bp θ_bkt mem fm.tryBkt loc = u.val ∧
          mapBTree fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
            ⟨fm.bktSalt fm.tryBkt, hsalt fm.tryBkt tryBkt_lt⟩ u) = some loc ∧
          fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, trySalt_lt⟩ u = fp) ∧
      (∀ loc < fm.tryPos, ∀ u : Fin fl.U,
        fastKeyAt fl bp θ_bkt mem fm.tryBkt loc = u.val →
        mapBTree fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
          ⟨fm.bktSalt fm.tryBkt, hsalt fm.tryBkt tryBkt_lt⟩ u) = some loc →
        tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, trySalt_lt⟩ u) = some loc)

/-- Witnessed 3-tier partition invariant for fixed `(curTr, oldTr, mapCur, mapOld, mapBTree)`. -/
structure FastEpochTiers (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (mem : ℕ → ℕ)
    (hsalt : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl mem).bktSalt b < sMaxWhp fl.c fl.N)
    (curTr oldTr : BufTrie) (mapCur mapOld : ℕ → Option (ℕ × ℕ))
    (mapBTree : ℕ → ℕ → Option ℕ) : Prop where
  /-- Tier 1 (`BufCur`) representation, validity, and slot soundness. -/
  cur_tier : FastBufTrieTierInv fl bp θ_bkt θ_fp mem (extractFastMeta fl mem).curBufRole
    curTr mapCur
  /-- `BufCur` allocated item count bounded by `subStep + slackCur`. -/
  cur_item_le : curTr.itemAlloc ≤ (extractFastMeta fl mem).subStep + slackCur
  /-- `BufCur` allocated node count bounded by `1 + cTab * itemAlloc`. -/
  cur_node_le : curTr.nodeAlloc ≤ 1 + cTabWhp fl.c * curTr.itemAlloc
  /-- Tier 2 (`BufOld`) `BufRt` representation in memory. -/
  old_mem_rep : (fl.trieL.toBufRt (1 - (extractFastMeta fl mem).curBufRole)).MemRep oldTr mem
  /-- Tier 2 (`BufOld`) half-epoch invariant: draining in `[0, Q / 2)`, clearing in `[Q / 2, Q)`. -/
  old_half :
    let fm := extractFastMeta fl mem
    let Q := qEpochWhp fl.N
    if fm.subStep < Q / 2 then
      ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld ∧
      oldTr.itemAlloc ≤ Q ∧
      oldTr.nodeAlloc ≤ 1 + cTabWhp fl.c * Q ∧
      fm.drainPos ≤ Q ∧
      (∀ id < min fm.drainPos oldTr.itemAlloc, bufCheckSlot oldTr id = none) ∧
      (∀ rk b loc, mapOld rk = some (b, loc) →
        mapCur rk = none ∧
        b < numBucketsWhp fl.N ∧ loc < bp.bktCount b ∧
        ∃ u : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u = rk ∧
          fastKeyAt fl bp θ_bkt mem b loc = u.val)
    else
      mapOld = (fun _ => none) ∧
      fm.tryAct = 0 ∧
      FastOldClearBound fl fm.subStep oldTr
  /-- Tier 3 (`BTree(b, curRole b)`) representation and soundness for every bucket. -/
  bt_tier : ∀ (b : ℕ) (hb : b < numBucketsWhp fl.N),
    FastBTreeSliceInv fl bp θ_bkt θ_fp mem mapCur mapOld b (hsalt b hb) (mapBTree b)
  /-- Every live `(b, loc)` slot appears in `mapCur`, `mapOld`, or `mapBTree b`. -/
  complete : ∀ (b : ℕ) (hb : b < numBucketsWhp fl.N), ∀ loc < bp.bktCount b,
    ∃ u : Fin fl.U,
      fastKeyAt fl bp θ_bkt mem b loc = u.val ∧
      (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b, loc) ∨
        mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b, loc) ∨
        mapBTree b (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl mem).bktSalt b, hsalt b hb⟩ u) = some loc)
  /-- Deamortized shadow compaction invariant whenever `shadowCode b ≠ 0`. -/
  shadow : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl mem).shadowCode b ≠ 0 →
    FastShadowCompInv fl bp mem mapBTree b
  /-- Candidate salt-search flag stays in `{0, 1}`. -/
  try_le : (extractFastMeta fl mem).tryAct ≤ 1
  /-- Candidate salt-search invariant whenever `tryAct = 1`. -/
  try_inv : (extractFastMeta fl mem).tryAct = 1 →
    FastTrySaltInv fl bp θ_bkt θ_fp mem hsalt mapBTree

/-- Existentially packaged 3-tier partition invariant. -/
@[expose] def FastEpochTiersInv (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (mem : ℕ → ℕ)
    (hsalt : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl mem).bktSalt b < sMaxWhp fl.c fl.N) :
    Prop :=
  ∃ (curTr oldTr : BufTrie) (mapCur mapOld : ℕ → Option (ℕ × ℕ))
    (mapBTree : ℕ → ℕ → Option ℕ),
    FastEpochTiers slackCur fl bp θ_bkt θ_fp mem hsalt curTr oldTr mapCur mapOld mapBTree

/-- Bucket Feistel hash seed representation at `fl.bktHashBase`. -/
abbrev FastBktSeedRep (fl : FastEpochLayout) (θ_bkt : BktSeed fl.c fl.U fl.N)
    (mem : ℕ → ℕ) : Prop :=
  BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt mem

/-- Salted fingerprint / `fpReducedKey` hash seed representation at `fl.fpHashBase`. -/
abbrev FastFpSeedRep (fl : FastEpochLayout) (θ_fp : FpSeed fl.c fl.U fl.N)
    (mem : ℕ → ℕ) : Prop :=
  BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp mem

/-- Parameterized 3-tier representation invariant (`curTr.itemAlloc ≤ fm.subStep + slackCur`,
`fallbackMode = 0` at `metaBase + 1`). `FastEpochInv` is the steady-state specialization
`slackCur = 0`; `slackCur = 1` covers the intermediate state after a single `BufCur` insertion
before `advanceSubEpochProg`. -/
structure FastEpochInvGen (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (slack : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (mem : ℕ → ℕ) (s_abs : Fin fl.U → Option (Fin fl.V)) : Prop where
  /-- Static 64-word parameter table at `[pBase, pBase + 64)`. -/
  param_table : fl.ParamTable mem
  /-- Epoch header `+0` stores capacity `fl.N`. -/
  hdr_N : mem fl.metaBase = fl.N
  /-- Epoch header `+1` stores `fallbackMode = 0`. -/
  mode_zero : mem (fl.metaBase + 1) = 0
  /-- Bucket Feistel hash seed representation in `fl.bktHashBase`. -/
  seed_bkt : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt mem
  /-- Salted fingerprint / `fpReducedKey` seed representation in `fl.fpHashBase`. -/
  seed_fp : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp mem
  /-- Dynamic block-pool and backing `SlotIoLayout` invariant for `bp` with slack `slack`. -/
  bp_inv : fl.sysL.StateInv bp slack mem
  /-- Every bucket stays within `capMaxWhp fl.N`. -/
  bkt_le_capMax : ∀ b < numBucketsWhp fl.N, bp.bktCount b ≤ capMaxWhp fl.N
  /-- Abstract dictionary refinement via `PoolItemsRefines`. -/
  refines : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
    bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io mem) s_abs
  /-- Active `BufCur` role index lies in `{0, 1}`. -/
  role_lt : (extractFastMeta fl mem).curBufRole < 2
  /-- Sub-epoch step counter lies below `qEpochWhp fl.N`. -/
  subStep_lt : (extractFastMeta fl mem).subStep < qEpochWhp fl.N
  /-- Per-bucket salt, active role, and insertion bounds. -/
  bkt_meta_bounds : ∀ b < numBucketsWhp fl.N,
    FastBucketMetaBounds (extractFastMeta fl mem) fl.c fl.N b
  /-- 3-tier `BufCur` / `BufOld` / `BTree` partition, shadow compaction, and salt search. -/
  tiers : FastEpochTiersInv slackCur fl bp θ_bkt θ_fp mem
    (fun b hb => (bkt_meta_bounds b hb).bktSalt_lt)

/-- Steady-state master 3-tier representation invariant (`FastEpochInvGen 0`, `fallbackMode = 0`).
-/
abbrev FastEpochInv (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (mem : ℕ → ℕ)
    (s_abs : Fin fl.U → Option (Fin fl.V)) : Prop :=
  FastEpochInvGen 0 fl bp slack θ_bkt θ_fp mem s_abs

/-- Parameter-free Word-RAM safety precondition: a valid `FastEpochLayout` at `pBase`
satisfying `FastEpochInvGen`. -/
@[expose] def FastEpochInvPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs

/-- Project `FastLayoutReady` from `fl.Valid` and `FastEpochInvGen`. -/
theorem FastEpochInvGen.ready {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w fr slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s : Memory.State} {s_abs : Fin fl.U → Option (Fin fl.V)}
    (hv : fl.Valid w fr) (hfr : fr = s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs) :
    FastLayoutReady w fl s :=
  ⟨hfr ▸ hv, hinv.param_table, hinv.seed_bkt.1 ▸ θ_bkt.alpha.isLt,
    hinv.seed_fp.1 ▸ θ_fp.alpha.isLt⟩

/-- Refine bucket slot `(b, loc)` in `fl.sysL` to a unique live `(u, v)` entry in `s_abs`. -/
theorem FastEpochInvGen.bktSlot_refines {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack b loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hloc : loc < bp.bktCount b) :
    let qv := fl.sysL.bpPairAt bp mem b loc
    let u_val := fastKeyAt fl bp θ_bkt mem b loc
    ∃ (u : Fin fl.U) (v : Fin fl.V),
      u.val = u_val ∧ v.val = qv.2 ∧
      feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val = b ∧
      keyQuotient (bWhp fl.N) u.val = qv.1 ∧
      s_abs u = some v := by
  dsimp only
  have hcv : bp.CoreValid := hinv.bp_inv.2.1.core
  have hb_M : b < bp.M := hinv.bp_inv.1.M_eq ▸ hb
  set p := bp.toPhys b loc
  have how_p : (bp.ownerOf p).1 = b := congrArg Prod.fst (hcv.ownerOf_toPhys hb_M hloc)
  obtain ⟨hu_lt, hv_lt, hbkt_u, hkq_u, hs_u⟩ := hinv.refines.slot_key_val (hcv.toPhys_lt hb_M hloc)
  have hu_lt' : feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) b
      (slotIoPairAt fl.io mem p).1 < fl.U := how_p ▸ hu_lt
  rw [how_p] at hbkt_u hkq_u
  refine ⟨⟨_, hu_lt'⟩, ⟨_, hv_lt⟩, rfl, rfl, hbkt_u, hkq_u, ?_⟩
  rw [show (⟨_, hu_lt'⟩ : Fin fl.U) = ⟨_, hu_lt⟩ from Fin.ext
    (congrArg (fun x => feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) x
      (slotIoPairAt fl.io mem p).1) how_p.symm)]
  exact hs_u

/-- Exact equivalence between matching `(b, keyQuotient)` in `fl.sysL` and `fastKeyAt = u`. -/
theorem fastKeyAt_eq_iff {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {mem : ℕ → ℕ} {b loc : ℕ}
    (hb : b < numBucketsWhp fl.N) (u : ℕ) :
    (b = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u ∧
      (fl.sysL.bpPairAt bp mem b loc).1 = keyQuotient (bWhp fl.N) u) ↔
    fastKeyAt fl bp θ_bkt mem b loc = u :=
  ⟨fun ⟨hb_eq, hq_eq⟩ => by
    rw [fastKeyAt, hq_eq, hb_eq]
    exact feistelReconstruct_feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u,
   fun hu => hu ▸
    let hfb := feistelBucket_feistelReconstruct (bktHash fl.c fl.U fl.N θ_bkt)
      (hb : b < 2 ^ bWhp fl.N) (fl.sysL.bpPairAt bp mem b loc).1
    ⟨hfb.1.symm, hfb.2.symm⟩⟩

/-- Refine a present abstract key `s_abs u = some v` to a bucket-local slot in `fl.sysL`. -/
theorem FastEpochInvGen.bktSlot_of_some {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp mem s_abs)
    (u : Fin fl.U) {v : Fin fl.V} (hs_u : s_abs u = some v) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    ∃ loc_u < bp.bktCount b,
      fastKeyAt fl bp θ_bkt mem b loc_u = u.val ∧
      fl.sysL.bpPairAt bp mem b loc_u = (keyQuotient (bWhp fl.N) u.val, v.val) := by
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  obtain ⟨p_u, hp_u, how_u, hq_pu, hv_pu⟩ := (hinv.refines.models u v).mp hs_u
  change (bp.ownerOf p_u).1 = b at how_u
  obtain ⟨_, hloc_u, htp_u⟩ := hinv.bp_inv.2.1.core.ownerOf_bounds_and_toPhys hp_u
  have hpair : fl.sysL.bpPairAt bp mem b (bp.ownerOf p_u).2 =
      (keyQuotient (bWhp fl.N) u.val, v.val) := by
    rw [BlockPoolSysLayout.bpPairAt, ← how_u, htp_u]
    exact Prod.ext hq_pu hv_pu
  exact ⟨(bp.ownerOf p_u).2, how_u ▸ hloc_u,
    (fastKeyAt_eq_iff (feistelBucket_lt (bWhp fl.N) _ u.val) u.val).mp
      ⟨rfl, congrArg Prod.fst hpair⟩, hpair⟩

/-- Exclude an absent abstract key `s_abs u = none` from every bucket slot in `fl.sysL`. -/
theorem FastEpochInvGen.no_bktSlot_of_none {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp mem s_abs)
    {u : Fin fl.U} (hs_u : s_abs u = none) :
    ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt mem b' loc' ≠ u.val := by
  intro b' hb' loc' hloc' heq
  obtain ⟨u_s, _, hu_s, _, _, _, hs_s⟩ := hinv.bktSlot_refines hb' hloc'
  rw [Fin.ext (hu_s.trans heq), hs_u] at hs_s
  cases hs_s

private theorem readPacked_zero_of_meta_zero {fl : FastEpochLayout} {w fr lo base N k idx : ℕ}
    {mem : ℕ → ℕ} (hv : fl.Valid w fr) (hi : idx < N)
    (hlo : fl.metaBase + lo ≤ base)
    (hhi : base + packedWords N k fl.w ≤ fl.metaBase + offPageDir fl.c fl.w fl.N)
    (hm : ∀ a, fl.metaBase + lo ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → mem a = 0) :
    readPacked base k fl.w mem idx = 0 :=
  readPacked_eq_zero_of_zero_range (hv.w_eq ▸ hv.io_valid.hw) hi fun _ ha1 ha2 =>
    hm _ (hlo.trans ha1) (ha2.trans_le hhi)

/-- Empty `BufRt` representation in memory from zeroed trie tables in `[offTrieChild 0, offPageDir)`
and header scalars `32..35`. -/
theorem toBufRt_memRep_empty {fl : FastEpochLayout} {w fr role : ℕ}
    {mem : ℕ → ℕ} (hv : fl.Valid w fr) (hr : role < 2)
    (hna : mem (fl.metaBase + (if role = 0 then 32 else 34)) = 1)
    (hia : mem (fl.metaBase + (if role = 0 then 33 else 35)) = 0)
    (hm_ge : ∀ a, fl.metaBase + offTrieChild fl.c fl.w fl.N 0 ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → mem a = 0) :
    (fl.trieL.toBufRt role).MemRep emptyBufTrie mem := by
  have htv := hv.trie_valid_w role
  have hmn : 0 < maxTrieNodesWhp fl.c fl.N := htv.hmaxNodesPos
  rcases (by omega : role = 0 ∨ role = 1) with rfl | rfl
  all_goals
    refine BufRt.memRep_empty htv.hmaxNodesPos hna hia
      (fun _ hi => readPacked_zero_of_meta_zero hv hi ?_ ?_ hm_ge)
      (readPacked_zero_of_meta_zero (N := 6 * maxTrieNodesWhp fl.c fl.N) hv (by omega) ?_ ?_ hm_ge)
    all_goals
      simp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout,
        BufRt.childEntries, Nat.one_ne_zero, ↓reduceIte]
      wram_omega

/-- Zero `BTreeSlice` representation in memory from zeroed slice header slots `6 + 2 * role` and
`7 + 2 * role` in bucket `b`. -/
theorem toSliceRef_memRep_zero {fl : FastEpochLayout} {b role : ℕ} {mem : ℕ → ℕ}
    (hr0 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
      (16 * b + 6 + 2 * role) = 0)
    (hr1 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
      (16 * b + 7 + 2 * role) = 0) :
    (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice zeroBTreeSlice mem :=
  ⟨Nat.zero_le _, by
    dsimp only [BTreeSliceRef.rdHdr, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
      epochBTreeLayout, zeroBTreeSlice]
    exact hr0,
    by
    dsimp only [BTreeSliceRef.rdHdr, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
      epochBTreeLayout, zeroBTreeSlice]
    rw [show 16 * b + 6 + 2 * role + 1 = 16 * b + 7 + 2 * role by omega]
    exact hr1,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem empty_bt_slice_inv {fl : FastEpochLayout} {bp : BlockPoolState} {w fr b : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ}
    (hv : fl.Valid w fr) (hb : b < numBucketsWhp fl.N)
    (hcurRole : (extractFastMeta fl mem).curRole b = 0)
    (hcurIns : (extractFastMeta fl mem).curIns b = 0)
    (hm_ge : ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → mem a = 0)
    (hsalt : (extractFastMeta fl mem).bktSalt b < sMaxWhp fl.c fl.N) :
    FastBTreeSliceInv fl bp θ_bkt θ_fp mem (fun _ => none) (fun _ => none) b hsalt
      (fun _ => none) :=
  let h0 {idx : ℕ} (hi : idx < 16 * numBucketsWhp fl.N) :=
    readPacked_zero_of_meta_zero (k := globalPtrBits fl.N) hv hi le_rfl (by wram_omega) hm_ge
  ⟨⟨zeroBTreeSlice, hcurRole.symm ▸ toSliceRef_memRep_zero (role := 0)
      (h0 (by omega)) (h0 (by omega)), hcurIns.symm ▸ validWhpSlice_zero _ _ _⟩,
    fun _ _ h => by cases h⟩

private theorem empty_fast_tiers_of_zero {fl : FastEpochLayout} {w fr : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ}
    (hv : fl.Valid w fr) (hscalars : ∀ j, 1 ≤ j → j < 10 → mem (fl.metaBase + j) = 0)
    (hbuf0 : (fl.trieL.toBufRt 0).MemRep emptyBufTrie mem)
    (hbuf1 : (fl.trieL.toBufRt 1).MemRep emptyBufTrie mem)
    (hm_ge : ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → mem a = 0)
    (hbm_zero : ∀ b < numBucketsWhp fl.N,
      (extractFastMeta fl mem).bktSalt b = 0 ∧ (extractFastMeta fl mem).curRole b = 0 ∧
      (extractFastMeta fl mem).curIns b = 0 ∧ (extractFastMeta fl mem).shadowIns b = 0 ∧
      (extractFastMeta fl mem).shadowCode b = 0)
    (hq_half : 0 < qEpochWhp fl.N / 2)
    (hs_pos : 0 < sMaxWhp fl.c fl.N) :
    FastEpochTiers 0 fl (BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs) θ_bkt θ_fp mem
      (fun b hb => (hbm_zero b hb).1.symm ▸ hs_pos)
      emptyBufTrie emptyBufTrie (fun _ => none) (fun _ => none) (fun _ _ => none) :=
  let hsc (j : ℕ) (h1 : 1 ≤ j := by decide) (h2 : j < 10 := by decide) := hscalars j h1 h2
  let hrole0 : (extractFastMeta fl mem).curBufRole = 0 := hsc 3
  let htry0 : (extractFastMeta fl mem).tryAct = 0 := hsc 6
  { cur_tier := ⟨hrole0.symm ▸ hbuf0, validBufTrie_empty _ _, fun _ _ _ h => by cases h⟩
    cur_item_le := Nat.zero_le _
    cur_node_le := Nat.le_add_right 1 _
    old_mem_rep := hrole0.symm ▸ hbuf1
    old_half := by
      dsimp only [extractFastMeta]
      rw [hsc 4, hsc 5, ite_eq_left hq_half]
      exact ⟨validBufTrie_empty _ _, Nat.zero_le _, Nat.le_add_right 1 _, Nat.zero_le _,
        fun _ h => absurd h (by
          simp only [emptyBufTrie]
          omega),
        fun _ _ _ h => by cases h⟩
    bt_tier := fun b hb => empty_bt_slice_inv hv hb (hbm_zero b hb).2.1 (hbm_zero b hb).2.2.1
      hm_ge _
    complete := fun _ _ _ h => absurd h (by
      simp only [BlockPoolState.bktCount, BlockPoolState.empty]
      omega)
    shadow := fun b hb hnz => absurd (hbm_zero b hb).2.2.2.2 hnz
    try_le := htry0.symm ▸ Nat.zero_le _
    try_inv := fun h1 => absurd (htry0.symm.trans h1) (by decide) }

/-- Construct `FastEpochInv` for the empty map `fun _ => none` on zero-initialized epoch metadata
(with `hdr_N`, zeroed scalars `[1, 10)`, `mp.hdrBase + 2 = 1`, both `BufTrie` `hdrNA = 1`, and
zeroed bucket/B+-tree/buffer-trie tables `[offBktMeta, offPageDir)`). -/
theorem FastEpochInv.of_zero {fl : FastEpochLayout} {w fr : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ}
    (hv : fl.Valid w fr) (hpt : fl.ParamTable mem)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt mem)
    (hsf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp mem)
    (hN : mem fl.metaBase = fl.N)
    (hscalars : ∀ j, 1 ≤ j → j < 10 → mem (fl.metaBase + j) = 0)
    (hmp_hdr : mem (fl.mp.hdrBase + 2) = 1)
    (hmp_zero : ∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → mem a = 0)
    (htrie_na0 : mem (fl.metaBase + 32) = 1) (htrie_na1 : mem (fl.metaBase + 34) = 1)
    (htrie_ia0 : mem (fl.metaBase + 33) = 0) (htrie_ia1 : mem (fl.metaBase + 35) = 0)
    (hm_ge : ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → mem a = 0)
    (hio_slack : fl.io.StateInvWithSlack mem 0 0) :
    FastEpochInv fl (BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs) 0 θ_bkt θ_fp mem
      (fun _ => none) := by
  have hbm0 (j : ℕ) (hj : j < 16 * numBucketsWhp fl.N) :=
    readPacked_zero_of_meta_zero (k := globalPtrBits fl.N) hv hj le_rfl (by wram_omega) hm_ge
  have hs_pos : 0 < sMaxWhp fl.c fl.N := Nat.mul_pos (Nat.succ_pos _) (slabScale_pos fl.N)
  have hq_half : 0 < qEpochWhp fl.N / 2 := by
    have := two_mul_rIndepWhp_lt_qEpochWhp hv.thresh_le
    omega
  have hbm_zero : ∀ b < numBucketsWhp fl.N,
      (extractFastMeta fl mem).bktSalt b = 0 ∧ (extractFastMeta fl mem).curRole b = 0 ∧
      (extractFastMeta fl mem).curIns b = 0 ∧ (extractFastMeta fl mem).shadowIns b = 0 ∧
      (extractFastMeta fl mem).shadowCode b = 0 := fun b hb => by
    simp only [extractFastMeta, hb, ↓reduceIte]
    exact ⟨hbm0 (16 * b + 5) (by omega), hbm0 (16 * b + 12) (by omega),
      hbm0 (16 * b + 13) (by omega), hbm0 (16 * b + 14) (by omega),
      hbm0 (16 * b + 15) (by omega)⟩
  have hsc (j : ℕ) (h1 : 1 ≤ j := by decide) (h2 : j < 10 := by decide) := hscalars j h1 h2
  have hrole0 : (extractFastMeta fl mem).curBufRole = 0 := hsc 3
  have hsub0 : (extractFastMeta fl mem).subStep = 0 := hsc 4
  exact
    { param_table := hpt, hdr_N := hN, mode_zero := hsc 1, seed_bkt := hsb, seed_fp := hsf
      bp_inv := ⟨BlockPoolRep.of_zero hv.mp_valid hmp_zero hmp_hdr,
        BlockPoolState.empty_balanced (Nat.two_pow_pos _) (sixtyFour_le_slabSize hv.thresh_le),
        hio_slack⟩
      bkt_le_capMax := fun _ _ => by
        simp only [BlockPoolState.bktCount, BlockPoolState.empty]
        omega
      refines := PoolItemsRefines.empty _ _ _ _ _ _
      role_lt := hrole0.symm ▸ by decide
      subStep_lt := hsub0.symm ▸ by omega
      bkt_meta_bounds := fun b hb =>
        ⟨(hbm_zero b hb).1.symm ▸ hs_pos, (hbm_zero b hb).2.1.symm ▸ by decide,
          (hbm_zero b hb).2.2.1.symm ▸ Nat.zero_le _, fun _ _ => (hbm_zero b hb).2.2.1.symm ▸
            Nat.mul_pos (by decide) (pow_pos (slabScale_pos fl.N) 12)⟩
      tiers := ⟨emptyBufTrie, emptyBufTrie, fun _ => none, fun _ => none, fun _ _ => none,
        empty_fast_tiers_of_zero hv hscalars
          (toBufRt_memRep_empty hv (by decide) htrie_na0 htrie_ia0 fun a ha1 ha2 =>
            hm_ge a (le_trans (by wram_omega) ha1) ha2)
          (toBufRt_memRep_empty hv (by decide) htrie_na1 htrie_ia1 fun a ha1 ha2 =>
            hm_ge a (le_trans (by wram_omega) ha1) ha2)
          hm_ge hbm_zero hq_half hs_pos⟩ }

/-! ## Section 2: Read-Only Per-Tier Lookup Programs -/

/-- Parameter-free `FastEpoch` query precondition: a valid `FastEpochLayout` at `pBase`
satisfying `FastEpochInv`. -/
@[expose] def FastEpochQueryPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInv fl bp slack θ_bkt θ_fp s.mem s_abs

/-- Five-word arguments `(pBase, role, rk, b, qU)` for `fastCheckTrieRoleProg`. -/
structure FastCheckTrieArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Buffer-trie role index (`0` or `1`). -/
  role : ℕ
  /-- Reduced fingerprint key `fpReducedKey c U N θ_fp u`. -/
  rk : ℕ
  /-- Target bucket index `feistelBucket`. -/
  b : ℕ
  /-- Target key quotient `keyQuotient`. -/
  qU : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `FastCheckTrieArgs`. -/
word_enc_structure encFastCheckTrieArgs : FastCheckTrieArgs where
  pBase : wordWords, role : wordWords, rk : wordWords, b : wordWords, qU : wordWords

instance : WordEncoding FastCheckTrieArgs := ⟨5, encFastCheckTrieArgs⟩

/-- Four-word lookup result `(found, coll, loc, val)` returned by `fastCheckTrieRoleProg`. -/
structure FastCheckTrieResult where
  /-- Exact-match indicator (`1` if `b' = b ∧ q' = qU`, `0` otherwise). -/
  found : ℕ
  /-- Reduced-key collision indicator (`1` if `rk` matched a different key, `0` otherwise). -/
  coll : ℕ
  /-- Matching bucket-local slot index (`0` unless `found = 1`). -/
  loc : ℕ
  /-- Payload value stored at `(b, loc)` (`0` unless `found = 1`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FastCheckTrieResult`. -/
word_enc_structure encFastCheckTrieResult : FastCheckTrieResult where
  found : wordWords, coll : wordWords, loc : wordWords, val : wordWords

instance : WordEncoding FastCheckTrieResult := ⟨4, encFastCheckTrieResult⟩

/-- Precondition for `fastCheckTrieRoleProg` (valid `BufRt` and bounded pool map). -/
@[expose] def FastCheckTriePre (w : ℕ) (args : FastCheckTrieArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (bp : BlockPoolState) (tr : BufTrie)
    (mapFn : ℕ → Option (ℕ × ℕ)),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    args.rk < 2 ^ (cTabWhp fl.c * bCharWhp fl.N) ∧
    BlockPoolRep fl.mp bp s.mem ∧ bp.CoreValid ∧
    (fl.trieL.toBufRt args.role).MemRep tr s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn ∧
    ∀ rk' b' loc', mapFn rk' = some (b', loc') →
      b' < fl.mp.M ∧ loc' < bp.bktCount b'

/-- Read-only `BufRt` tier check `fastCheckTrieRoleProg args`
(`cost ≤ 76 + 2 * cTabWhp fl.c`, `S = ∅`, `¬ReadsWidth`). Delegates the lower lookup stage to
`fastBufLookupRawProg`, so all nonzero `role` values map to trie `1`. -/
def fastCheckTrieRoleProg : FastCheckTrieArgs → Memory.Prog FastCheckTrieResult
  | args => do
    let res ← fastBufLookupRawProg ⟨args.pBase, args.role, args.rk⟩
    if res.hit = 1 then do
      let (q', v') ← fastBpReadAtProg (args.pBase, (res.b, res.loc))
      if res.b = args.b then
        if q' = args.qU then
          pure ⟨1, 0, res.loc, v'⟩
        else
          pure ⟨0, 1, 0, 0⟩
      else
        pure ⟨0, 1, 0, 0⟩
    else
      pure ⟨0, 0, 0, 0⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastCheckTrieRoleProg`. -/
theorem realizesBounded_fastCheckTrieRole :
    RealizesBounded .exact fastCheckTrieRoleProg
      (WordEncoding.encode (α := FastCheckTrieArgs))
      (WordEncoding.encode (α := FastCheckTrieResult))
      FastCheckTriePre (fun _ _ => 0) := by
  realize [realizesBounded_fastBufLookupRaw, realizesBounded_fastBpReadAt] cases
    ⟨pBase, role, rk, b, qU⟩
  all_goals
    obtain ⟨fl, bp, tr, mapFn, rfl, hr, hrk, hrep, hcv, hrep_tr, hvb, hsnd⟩ := h
    obtain ⟨hlu_res, hlu_st⟩ := client_of_load_framedTriple
      ((fastBufLookupRawProg_framedTriple (args := ⟨fl.pBase, role, rk⟩) hr rfl hrep_tr hvb).mono
        le_rfl fun _ _ ⟨ht, hres⟩ => ⟨hres.trans (by rw [hvb.lookup_eq hrk]), ht⟩)
    simp only [hlu_st, hlu_res] at *
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact ⟨fl, tr, mapFn, rfl, hr, hrep_tr, hvb⟩
    | (cases hmp : mapFn rk with
       | none =>
         simp only [hmp, Option.elim_none] at *
         omega
       | some p' =>
         obtain ⟨hb', hloc'⟩ := hsnd rk p'.1 p'.2 hmp
         simp only [hmp, Option.elim_some] at *
         exact ⟨fl, bp, rfl, hr, hrep, hcv, hb', hloc'⟩)

/-- Exact `Memory.FramedTriple` specification of `fastCheckTrieRoleProg` (`S = ∅`). -/
theorem fastCheckTrieRoleProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack role : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hrep_tr : (fl.trieL.toBufRt role).MemRep tr s.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hsnd : ∀ rk' b' loc', mapFn rk' = some (b', loc') →
      b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk' ∧
        fastKeyAt fl bp θ_bkt s.mem b' loc' = u'.val)
    (u : Fin fl.U) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    Memory.FramedTriple w s (fastCheckTrieRoleProg ⟨fl.pBase, role, rk, b, q_u⟩)
      (76 + 2 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧
        match mapFn rk with
        | none => res = ⟨0, 0, 0, 0⟩
        | some (b', loc') =>
          if fastKeyAt fl bp θ_bkt s.mem b' loc' = u.val then
            b' = b ∧ loc' < bp.bktCount b ∧
            res = ⟨1, 0, loc', (fl.sysL.bpPairAt bp s.mem b loc').2⟩
          else
            res = ⟨0, 1, 0, 0⟩ ∧
            ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
              fpReducedKey fl.c fl.U fl.N θ_fp u' = rk := by
  dsimp only
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set q_u := keyQuotient (bWhp fl.N) u.val
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  have hr := hinv.ready hv rfl
  have hbl := (fastBufLookupRawProg_framedTriple
    (args := ⟨fl.pBase, role, rk⟩) hr rfl hrep_tr hvb).mono
    le_rfl (Q' := fun res t => res = (mapFn rk).elim ⟨0, 0, 0⟩ (fun p => ⟨1, p.1, p.2⟩) ∧ t = s)
    fun _ _ ⟨ht, hres⟩ =>
      ⟨hres.trans (by rw [hvb.lookup_eq (fpReducedKey_lt fl.c fl.U fl.N θ_fp u)]), ht⟩
  unfold fastCheckTrieRoleProg
  cases hm_rk : mapFn rk with
  | none =>
    simp only [hm_rk, Option.elim_none] at hbl
    framed_triple [eq_false (by decide : (⟨0, 0, 0⟩ : FastBufLookupResult).hit ≠ 1)]
  | some p' =>
    rcases p' with ⟨b', loc'⟩
    simp only [hm_rk, Option.elim_some] at hbl
    obtain ⟨hb', hloc', u', hu'_rk, hu'_key⟩ := hsnd rk b' loc' hm_rk
    obtain ⟨u_s, _, hu_s_val, _, _, _, hs_u_s⟩ := hinv.bktSlot_refines hb' hloc'
    have hbp := fastBpReadAtProg_framedTriple hr hinv.bp_inv hb' hloc'
    have hk_iff := fastKeyAt_eq_iff (fl := fl) (bp := bp) (θ_bkt := θ_bkt) (mem := s.mem)
      (loc := loc') hb' u.val
    by_cases hkey_eq : fastKeyAt fl bp θ_bkt s.mem b' loc' = u.val
    · obtain ⟨hb_eq, hq_eq⟩ := hk_iff.mpr hkey_eq
      subst hb_eq
      simp only [hkey_eq, ↓reduceIte]
      framed_triple [eq_true hq_eq]
    · have hnot_bq := mt hk_iff.mp hkey_eq
      have hsa_ne : s_abs u' ≠ none :=
        Fin.ext (hu_s_val.trans hu'_key) ▸ hs_u_s ▸ Option.some_ne_none _
      simp only [hkey_eq, ↓reduceIte]
      framed_walk
      all_goals
        first
        | exact absurd ⟨‹_›, ‹_›⟩ hnot_bq
        | exact ⟨rfl, rfl, u', fun he => hkey_eq (hu'_key.trans (congrArg Fin.val he)),
            hsa_ne, hu'_rk⟩

/-- Specialization of `fastCheckTrieRoleProg_framedTriple` when `mapFn rk` cannot decode to `u`. -/
theorem fastCheckTrieRoleProg_miss_or_coll {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack role : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hrep_tr : (fl.trieL.toBufRt role).MemRep tr s.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hsnd : ∀ rk' b' loc', mapFn rk' = some (b', loc') →
      b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk' ∧
        fastKeyAt fl bp θ_bkt s.mem b' loc' = u'.val)
    (u : Fin fl.U)
    (hno : ∀ b' loc', mapFn (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b', loc') →
      fastKeyAt fl bp θ_bkt s.mem b' loc' ≠ u.val) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    Memory.FramedTriple w s (fastCheckTrieRoleProg ⟨fl.pBase, role, rk, b, q_u⟩)
      (76 + 2 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧
        ((res = ⟨0, 0, 0, 0⟩ ∧ mapFn rk = none) ∨
         (res = ⟨0, 1, 0, 0⟩ ∧
           ∃ u' : Fin fl.U,
             u' ≠ u ∧ s_abs u' ≠ none ∧ fpReducedKey fl.c fl.U fl.N θ_fp u' = rk)) :=
  (fastCheckTrieRoleProg_framedTriple hv hinv hrep_tr hvb hsnd u).mono le_rfl fun _ _ ⟨ht, hm⟩ =>
    ⟨ht, by
      cases h : mapFn (fpReducedKey fl.c fl.U fl.N θ_fp u) with
      | none =>
        rw [h] at hm
        exact Or.inl ⟨hm, rfl⟩
      | some p' =>
        simp only [h, ite_eq_right (hno p'.1 p'.2 h)] at hm
        exact Or.inr hm⟩

/-- Four-word arguments `(pBase, uVal, b, qU)` for `fastCheckBTreeProg`. -/
structure FastCheckBTreeArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Query key `u.val`. -/
  uVal : ℕ
  /-- Target bucket index `feistelBucket`. -/
  b : ℕ
  /-- Target key quotient `keyQuotient`. -/
  qU : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FastCheckBTreeArgs`. -/
word_enc_structure encFastCheckBTreeArgs : FastCheckBTreeArgs where
  pBase : wordWords, uVal : wordWords, b : wordWords, qU : wordWords

instance : WordEncoding FastCheckBTreeArgs := ⟨4, encFastCheckBTreeArgs⟩

/-- Three-word lookup result `(found, loc, val)` returned by `fastCheckBTreeProg`. -/
structure FastCheckBTreeResult where
  /-- Exact-match indicator (`1` if found with matching quotient, `0` otherwise). -/
  found : ℕ
  /-- Matching bucket-local slot index (`0` unless `found = 1`). -/
  loc : ℕ
  /-- Payload value stored at `(b, loc)` (`0` unless `found = 1`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FastCheckBTreeResult`. -/
word_enc_structure encFastCheckBTreeResult : FastCheckBTreeResult where
  found : wordWords, loc : wordWords, val : wordWords

instance : WordEncoding FastCheckBTreeResult := ⟨3, encFastCheckBTreeResult⟩

private structure FastCheckBTreeSliceArgs where
  pBase : ℕ
  b : ℕ
  role : ℕ
  fp : ℕ
  qU : ℕ
  deriving DecidableEq

private word_enc_structure encFastCheckBTreeSliceArgs : FastCheckBTreeSliceArgs where
  pBase : wordWords, b : wordWords, role : wordWords, fp : wordWords, qU : wordWords

private instance : WordEncoding FastCheckBTreeSliceArgs := ⟨5, encFastCheckBTreeSliceArgs⟩

private def FastCheckBTreeSlicePre (w : ℕ) (args : FastCheckBTreeSliceArgs)
    (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (bp : BlockPoolState) (sl : BTreeSlice) (mf : ℕ → Option ℕ)
    (insCount : ℕ),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    args.b < numBucketsWhp fl.N ∧ args.role < 3 ∧
    insCount ≤ 8 * slabScale fl.N ^ 12 ∧ args.fp < 2 ^ fpBitsWhp fl.N ∧
    BlockPoolRep fl.mp bp s.mem ∧ bp.CoreValid ∧
    (fl.btL.toSliceRef args.b args.role).MemRep fl.btL.nSlice sl s.mem ∧
    ValidWhpSlice fl.N insCount sl mf ∧
    ∀ fp' loc', mf fp' = some loc' → loc' < bp.bktCount args.b

private def fastCheckBTreeSliceProg : FastCheckBTreeSliceArgs → Memory.Prog FastCheckBTreeResult
  | args => do
    let (hit, loc) ← fastBTreeLookupProg ⟨args.pBase, args.b, args.role, args.fp⟩
    if hit = 1 then do
      let (q', v') ← fastBpReadAtProg (args.pBase, (args.b, loc))
      if q' = args.qU then
        pure ⟨1, loc, v'⟩
      else
        pure ⟨0, 0, 0⟩
    else
      pure ⟨0, 0, 0⟩

private theorem realizesBounded_fastCheckBTreeSlice :
    RealizesBounded .exact fastCheckBTreeSliceProg
      (WordEncoding.encode (α := FastCheckBTreeSliceArgs))
      (WordEncoding.encode (α := FastCheckBTreeResult))
      FastCheckBTreeSlicePre (fun _ _ => 0) := by
  realize [realizesBounded_fastBTreeLookup, realizesBounded_fastBpReadAt] cases
    ⟨pBase, b, role, fp, qU⟩
  all_goals
    obtain ⟨fl, bp, sl, mf, insCount, rfl, hr, hb, hrole, hins, hfp, hrep, hcv, hrep_sl,
      hv_sl, hsnd⟩ := h
    obtain ⟨hres, hst⟩ := client_of_load_framedTriple
      (fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, b, role, fp⟩) hr rfl hb hrole hins
        hrep_sl hv_sl hfp)
    simp only [hres, hst] at *
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact ⟨fl, insCount, sl, mf, rfl, hr, hb, hrole, hins, hrep_sl, hv_sl, hfp⟩
    | (cases hmp : mf fp with
       | none =>
         simp only [hmp] at *
         omega
       | some loc =>
         have hloc := hsnd fp loc hmp
         simp only [hmp] at *
         exact ⟨fl, bp, rfl, hr, hrep, hcv, hb, hloc⟩)

private theorem fastReadBktLane_salt_role_ft {fl : FastEpochLayout} {w b : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N) :
    Memory.FramedTriple w s (fastReadBktLaneProg (fl.pBase, (b, 5))) 7 ∅
      (fun r t => r = (extractFastMeta fl s.mem).bktSalt b ∧ t = s) ∧
    Memory.FramedTriple w s (fastReadBktLaneProg (fl.pBase, (b, 12))) 7 ∅
      (fun r t => r = (extractFastMeta fl s.mem).curRole b ∧ t = s) :=
  ⟨readPacked_bktSalt_eq hb ▸ fastReadBktLaneProg_framedTriple hr hb (by decide : 5 < 16),
   readPacked_curRole_eq hb ▸ fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)⟩

/-- Shared client-evaluation setup for reading bucket slot `(b, pos)`, reconstructing its key `u`,
reading bucket lanes `5` (`bktSalt`) and `12` (`curRole`), and hashing `u` under any valid salt
`salt < sMaxWhp fl.c fl.N`. -/
theorem fastBktSlotEval_setup {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b pos salt : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hpos : pos < bp.bktCount b)
    (hsalt : salt < sMaxWhp fl.c fl.N) :
    let fm := extractFastMeta fl s.mem
    let qv := fl.sysL.bpPairAt bp s.mem b pos
    ∃ u : Fin fl.U,
      u.val = fastKeyAt fl bp θ_bkt s.mem b pos ∧ qv.1 < 2 ^ quotBitsWhp fl.U fl.N ∧
      (Memory.spec 0).clientResult s (fastBpReadAtProg (fl.pBase, (b, pos))) = qv ∧
      (Memory.spec 0).clientState s (fastBpReadAtProg (fl.pBase, (b, pos))) = s ∧
      (Memory.spec 0).clientResult s (fastFeistelReconProg (fl.pBase, (b, qv.1))) = u.val ∧
      (Memory.spec 0).clientState s (fastFeistelReconProg (fl.pBase, (b, qv.1))) = s ∧
      (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 5))) = fm.bktSalt b ∧
      (Memory.spec 0).clientState s (fastReadBktLaneProg (fl.pBase, (b, 5))) = s ∧
      (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 12))) = fm.curRole b ∧
      (Memory.spec 0).clientState s (fastReadBktLaneProg (fl.pBase, (b, 12))) = s ∧
      (Memory.spec 0).clientResult s (fastFpHashProg (fl.pBase, (salt, u.val))) =
        fpHash fl.c fl.U fl.N θ_fp ⟨salt, hsalt⟩ u ∧
      (Memory.spec 0).clientState s (fastFpHashProg (fl.pBase, (salt, u.val))) = s := by
  dsimp only
  have hr := hinv.ready hv rfl
  obtain ⟨u, _, hu_val, _, _, hq_u, _⟩ := hinv.bktSlot_refines hb hpos
  have hq_lt := hq_u ▸ keyQuotient_lt_two_pow_quotBitsWhp hv.N_le_U u
  obtain ⟨h1_r, h1_s⟩ :=
    client_of_load_framedTriple (fastBpReadAtProg_framedTriple hr hinv.bp_inv hb hpos)
  obtain ⟨h2_r, h2_s⟩ := client_of_load_framedTriple (fastFeistelReconProg_framedTriple hr hq_lt
    hinv.seed_bkt (bkt := b) (q_val := (fl.sysL.bpPairAt bp s.mem b pos).1))
  obtain ⟨hrl5, hrl12⟩ := fastReadBktLane_salt_role_ft hr hb
  obtain ⟨h5_r, h5_s⟩ := client_of_load_framedTriple hrl5
  obtain ⟨h12_r, h12_s⟩ := client_of_load_framedTriple hrl12
  obtain ⟨hfp_r, hfp_s⟩ := client_of_load_framedTriple
    (fastFpHashProg_framedTriple hr hinv.seed_fp ⟨salt, hsalt⟩ u)
  exact ⟨u, hu_val, hq_lt, h1_r, h1_s, h2_r.trans hu_val.symm, h2_s,
    h5_r, h5_s, h12_r, h12_s, hfp_r, hfp_s⟩

/-- Read-only bucket-local B+-tree lookup `fastCheckBTreeProg args`
(`cost ≤ 365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)`, `S = ∅`, `¬ReadsWidth`). -/
def fastCheckBTreeProg : FastCheckBTreeArgs → Memory.Prog FastCheckBTreeResult
  | args => do
    let mCount ← Memory.read (args.pBase + 11)
    let uMax ← Memory.read (args.pBase + 46)
    if args.b < mCount ∧ args.uVal ≤ uMax then do
      let salt ← fastReadBktLaneProg (args.pBase, (args.b, 5))
      let role ← fastReadBktLaneProg (args.pBase, (args.b, 12))
      if role < 3 then do
        let fpBits ← Memory.read (args.pBase + 9)
        let wBit ← Memory.read (args.pBase + 2)
        if fpBits < wBit then do
          let fp ← fastFpHashProg (args.pBase, (salt, args.uVal))
          if fp < (1 <<< fpBits) then
            fastCheckBTreeSliceProg ⟨args.pBase, args.b, role, fp, args.qU⟩
          else
            pure ⟨0, 0, 0⟩
        else
          pure ⟨0, 0, 0⟩
      else
        pure ⟨0, 0, 0⟩
    else
      pure ⟨0, 0, 0⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastCheckBTreeProg`. -/
theorem realizesBounded_fastCheckBTree :
    RealizesBounded .exact fastCheckBTreeProg
      (WordEncoding.encode (α := FastCheckBTreeArgs))
      (WordEncoding.encode (α := FastCheckBTreeResult))
      (fun w args s => FastEpochQueryPre w args.pBase s) (fun _ _ => 0) := by
  realize [realizesBounded_fastReadBktLane, realizesBounded_fastFpHash,
    realizesBounded_fastCheckBTreeSlice] cases ⟨pBase, uVal, b, qU⟩
  all_goals
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have hp := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    first
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega) hp)
    | exact ⟨fl, rfl, hr⟩
    | (simp only [hinv.param_table 11 (by decide), hinv.param_table 46 (by decide),
         FastEpochLayout.paramWord] at *
       have hb_lt : b < numBucketsWhp fl.N := by omega
       have h4U := (four_le_of_whpThreshold_le hv.thresh_le).trans hv.N_le_U
       have hu_lt : uVal < fl.U := by omega
       have hbm := hinv.bkt_meta_bounds b hb_lt
       obtain ⟨hrl5_ft, hrl12_ft⟩ := fastReadBktLane_salt_role_ft hr hb_lt
       obtain ⟨hrl5_res, hrl5_st⟩ := client_of_load_framedTriple hrl5_ft
       obtain ⟨hrl12_res, hrl12_st⟩ := client_of_load_framedTriple hrl12_ft
       obtain ⟨_, hfp_st⟩ := client_of_load_framedTriple
         (fastFpHashProg_framedTriple hr hinv.seed_fp ⟨_, hbm.bktSalt_lt⟩ ⟨uVal, hu_lt⟩)
       simp only [hrl5_st, hrl5_res, hrl12_st, hrl12_res, hfp_st,
         hinv.param_table 9 (by decide), hinv.param_table 2 (by decide),
         FastEpochLayout.paramWord, Nat.shiftLeft_eq, one_mul] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | exact Nat.pow_lt_pow_right Nat.one_lt_two hv.hash_bounds.2.2.2.2.1
       | (obtain ⟨_, _, _, _, mapBTree, htiers⟩ := hinv.tiers
          obtain ⟨⟨sl, hrep_sl, hv_sl⟩, hsnd⟩ := htiers.bt_tier b hb_lt
          exact ⟨fl, bp, sl, mapBTree b, (extractFastMeta fl s.mem).curIns b, rfl, hr, hb_lt,
            by assumption, hbm.curIns_le, by assumption, hinv.bp_inv.1, hinv.bp_inv.2.1.core,
            hrep_sl, hv_sl, fun fp' loc' hmp => (hsnd fp' loc' hmp).1⟩))

/-- Exact `Memory.FramedTriple` specification of `fastCheckBTreeProg` (`S = ∅`). -/
theorem fastCheckBTreeProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (u : Fin fl.U)
    (hbt_tier : FastBTreeSliceInv fl bp θ_bkt θ_fp s.mem mapCur mapOld
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
      (hinv.bkt_meta_bounds _ (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt
      (mapBTree (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val))) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    let salt_fin : Fin (sMaxWhp fl.c fl.N) :=
      ⟨(extractFastMeta fl s.mem).bktSalt b,
        (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩
    let fp_u := fpHash fl.c fl.U fl.N θ_fp salt_fin u
    Memory.FramedTriple w s (fastCheckBTreeProg ⟨fl.pBase, u.val, b, q_u⟩)
      (365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧
        match mapBTree b fp_u with
        | none => res = ⟨0, 0, 0⟩
        | some loc' =>
          if fastKeyAt fl bp θ_bkt s.mem b loc' = u.val then
            loc' < bp.bktCount b ∧ res = ⟨1, loc', (fl.sysL.bpPairAt bp s.mem b loc').2⟩
          else
            res = ⟨0, 0, 0⟩ := by
  dsimp only
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set q_u := keyQuotient (bWhp fl.N) u.val
  set fm := extractFastMeta fl s.mem
  have hb_lt : b < numBucketsWhp fl.N := feistelBucket_lt (bWhp fl.N) _ u.val
  have hbm := hinv.bkt_meta_bounds b hb_lt
  let salt_fin : Fin (sMaxWhp fl.c fl.N) := ⟨fm.bktSalt b, hbm.bktSalt_lt⟩
  set fp_u := fpHash fl.c fl.U fl.N θ_fp salt_fin u
  have hfp_lt : fp_u < 2 ^ fpBitsWhp fl.N := fpHash_lt fl.c fl.U fl.N θ_fp salt_fin u
  have hr := hinv.ready hv rfl
  have hp_fr := hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)
  obtain ⟨hrl5, hrl12⟩ := fastReadBktLane_salt_role_ft hr hb_lt
  have hfp_ft := fastFpHashProg_framedTriple hr hinv.seed_fp salt_fin u
  have hfp_w : fpBitsWhp fl.N < fl.w := hv.w_eq ▸ hv.hash_bounds.2.2.2.2.1
  have hfp_sh : fp_u < 1 <<< fpBitsWhp fl.N := by
    simpa only [Nat.shiftLeft_eq, one_mul] using hfp_lt
  have p (k : ℕ) (hk : k < 64 := by decide) := hinv.param_table k hk
  unfold fastCheckBTreeProg
  dsimp only
  refine Memory.FramedTriple.mono
    (c := 7 + (7 + (((12 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + 335) + 1 + 1)) + 1 + 1)
    ?_ (by omega) fun _ _ => id
  refine Memory.FramedTriple.read_bind (by omega) (Memory.FramedTriple.read_bind (by omega) ?_)
  rw [p 11, p 46, FastEpochLayout.paramWord, FastEpochLayout.paramWord,
    ite_eq_left ⟨hb_lt, Nat.le_sub_one_of_lt u.isLt⟩]
  refine hrl5.call_eq Set.Subset.rfl ?_
  refine hrl12.call_eq Set.Subset.rfl ?_
  rw [ite_eq_left hbm.curRole_lt]
  refine Memory.FramedTriple.read_bind (by omega) (Memory.FramedTriple.read_bind (by omega) ?_)
  rw [p 9, p 2, FastEpochLayout.paramWord, FastEpochLayout.paramWord, ite_eq_left hfp_w]
  refine hfp_ft.call_eq Set.Subset.rfl ?_
  rw [ite_eq_left hfp_sh]
  obtain ⟨sl, hrep_sl, hv_sl⟩ := hbt_tier.slice
  have hbt := fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, b, fm.curRole b, fp_u⟩)
    hr rfl hb_lt hbm.curRole_lt hbm.curIns_le hrep_sl hv_sl hfp_lt
  dsimp only at hbt
  unfold fastCheckBTreeSliceProg
  cases hm_bt : mapBTree b fp_u with
  | none =>
    rw [hm_bt] at hbt
    framed_triple [eq_false (by decide : (0, 0).1 ≠ 1)]
  | some loc' =>
    rw [hm_bt] at hbt
    obtain ⟨hloc', _⟩ := hbt_tier.sound fp_u loc' hm_bt
    have hbp := fastBpReadAtProg_framedTriple hr hinv.bp_inv hb_lt hloc'
    have hk_iff := fastKeyAt_eq_iff (fl := fl) (bp := bp) (θ_bkt := θ_bkt) (mem := s.mem)
      (loc := loc') hb_lt u.val
    by_cases hkey_eq : fastKeyAt fl bp θ_bkt s.mem b loc' = u.val
    · framed_triple [eq_true (hk_iff.mpr hkey_eq).2]
      rw [ite_eq_left hkey_eq]
      exact ⟨rfl, hloc', rfl⟩
    · framed_triple [show (fl.sysL.bpPairAt bp s.mem b loc').1 ≠ q_u from
        fun hq => hkey_eq (hk_iff.mp ⟨rfl, hq⟩)]
      rw [ite_eq_right hkey_eq]
      exact ⟨rfl, rfl⟩

/-! ## Section 3: Unconditional Non-Vacuity & Per-Tier Check Witness -/

/-- Reusable non-vacuous zero-state witness for `FastEpochInv` with `Memory.WellFormed`,
`FastLayoutReady`, `usePaged = 0`, and zeroed metadata (`a ≥ fl.metaBase + 1` outside `+12, +32,
+34`). -/
theorem FastEpochInv.exists_zero_witness :
    ∃ (w : ℕ) (fl : FastEpochLayout)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (s : Memory.State),
      fl.io.usePaged = 0 ∧
      fl.Valid w s.frontier ∧ Memory.WellFormed w s ∧ FastLayoutReady w fl s ∧
      FastEpochInv fl (BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs) 0 θ_bkt θ_fp
        s.mem (fun _ => none) ∧
      s.mem (fl.metaBase + 32) = 1 ∧ s.mem (fl.metaBase + 34) = 1 ∧
      ∀ a, fl.metaBase + 1 ≤ a → a ≠ fl.metaBase + 12 → a ≠ fl.metaBase + 32 →
        a ≠ fl.metaBase + 34 → s.mem a = 0 := by
  obtain ⟨w, fl, s₀, hp, hmb, hup, hwf₀, hr₀, hm0, -⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  have hv := hr₀.1
  let m₀ : ℕ → ℕ := fun a =>
    if a = 64 then fl.N else if a = 76 ∨ a = 96 ∨ a = 98 then 1 else s₀.mem a
  let θ_bkt := BitPackedDoubleTabulation.extractSeed fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) m₀
  let θ_fp := BitPackedDoubleTabulation.extractSeed fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) m₀
  have hwf_m : Memory.WellFormed w ⟨m₀, s₀.frontier⟩ := ⟨hwf₀.frontier_fits, fun a => by
    dsimp only [m₀]
    split_ifs
    · exact hv.fits_U.of_le hv.N_le_U
    · exact lt_of_lt_of_le (by decide) hv.two_pow_ge_2048
    · exact hwf₀.mem_fits a⟩
  have hzero {a} (ha : 64 < a ∧ a ≠ 76 ∧ a ≠ 96 ∧ a ≠ 98 := by omega) : m₀ a = 0 := by
    simp only [m₀, show a ≠ 64 by omega, ha.2, or_self, ↓reduceIte]
    exact hm0 a (by omega)
  have h100 {a} (ha : 100 ≤ a) : m₀ a = 0 := hzero
  have hmp_zero : ∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → m₀ a = 0 := fun a ha hne => by
    dsimp only [FastEpochLayout.mp, epochBpMetaLayout, hmb] at hne
    rcases hv.mp_footprint_bounds ha with ⟨_, _⟩ | ⟨_, _⟩
    · exact hzero
    · exact h100 (by wram_omega)
  have hat {a} (h1 : a = 76 ∨ a = 96 ∨ a = 98 := by omega) : m₀ a = 1 := by
    simp only [m₀, show a ≠ 64 by omega, h1, ↓reduceIte]
  have hinv := FastEpochInv.of_zero hv
    (fun k hk => by
      dsimp only [m₀]
      rw [hp, Nat.zero_add, ite_eq_right (by omega), ite_eq_right (by omega)]
      simpa only [hp, Nat.zero_add] using hr₀.2.1 k hk)
    (BitPackedDoubleTabulation.seedRep_extractSeed
      (h100 (a := fl.bktHashBase) (by wram_omega) ▸ Nat.two_pow_pos _))
    (BitPackedDoubleTabulation.seedRep_extractSeed
      (h100 (a := fl.fpHashBase) (by wram_omega) ▸ Nat.two_pow_pos _))
    (by simp only [m₀, hmb, ↓reduceIte])
    (fun _ _ _ => hzero)
    (hat (a := fl.mp.hdrBase + 2) (by
      dsimp only [FastEpochLayout.mp, epochBpMetaLayout]
      omega))
    hmp_zero hat hat hzero hzero (fun _ _ _ => h100 (by wram_omega))
    (by simpa only [SlotIoLayout.StateInvWithSlack, hup, ↓reduceIte] using Nat.zero_le _)
  exact ⟨w, fl, θ_bkt, θ_fp, ⟨m₀, s₀.frontier⟩, hup, hv, hwf_m, hinv.ready hv rfl, hinv,
    hat (a := fl.metaBase + 32), hat (a := fl.metaBase + 34), fun _ _ _ _ _ => hzero⟩

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (s : Memory.State),
      fl.Valid w s.frontier ∧ FastEpochInv fl bp 0 θ_bkt θ_fp s.mem (fun _ => none) ∧
      Memory.FramedTriple w s
        (fastCheckBTreeProg ⟨fl.pBase, 0,
          feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) 0,
          keyQuotient (bWhp fl.N) 0⟩)
        (365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
          t = s ∧ res = ⟨0, 0, 0⟩ := by
  obtain ⟨w, fl, θ_bkt, θ_fp, s₀, -, hv, -, -, hinv, -, -, hm⟩ := FastEpochInv.exists_zero_witness
  have h36 : 36 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hge : ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → s₀.mem a = 0 := fun a ha1 _ =>
    hm a (by omega) (by omega) (by omega) (by omega)
  let u₀ : Fin fl.U := ⟨0, (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)⟩
  let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hb₀ : b₀ < numBucketsWhp fl.N := feistelBucket_lt (bWhp fl.N) _ 0
  have hbm0 (j : ℕ) (hj : j < 16 * numBucketsWhp fl.N) :=
    readPacked_zero_of_meta_zero (k := globalPtrBits fl.N) hv hj le_rfl (by wram_omega) hge
  have hbt0 := empty_bt_slice_inv (bp := BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs)
    (θ_bkt := θ_bkt) (θ_fp := θ_fp) hv hb₀
    ((readPacked_curRole_eq hb₀).symm.trans (hbm0 (16 * b₀ + 12) (by omega)))
    (by simp only [extractFastMeta, hb₀, ↓reduceIte, hbm0 (16 * b₀ + 13) (by omega)])
    hge (hinv.bkt_meta_bounds b₀ hb₀).bktSalt_lt
  exact ⟨w, fl, BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs, θ_bkt, θ_fp, s₀, hv, hinv,
    (fastCheckBTreeProg_framedTriple hv hinv u₀ (mapCur := fun _ => none) (mapOld := fun _ => none)
      (mapBTree := fun _ _ => none) hbt0).mono le_rfl fun _ _ h => h⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
