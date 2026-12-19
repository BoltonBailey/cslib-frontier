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
  `FastBufTrieTierInv`, `FastBTreeSliceInv`, `FastShadowCompInv`, `FastTrySaltInv`,
  `FastEpochTiers`, `FastEpochTiersInv`, `FastEpochInvGen`, `FastEpochInv`,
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

Auxiliary helper lemmas kept public outside `## Main results` for downstream probe modules:
`shadowRoleOf_lt_and_ne`, `tryRoleOf_lt_and_ne` (`< 3` and distinctness bounds for rotated
B+-tree roles), `FastEpochInvGen.ready`, `FastEpochInvGen.no_bktSlot_of_none`, and
`FastEpochInv.exists_zero_witness` (reusable zero-state `FastEpochInv` witness for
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
    ∃ (slSh : BTreeSlice) (shMap : ℕ → Option ℕ),
      (fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl mem).curRole b))).MemRep
        fl.btL.nSlice slSh mem ∧
      ValidWhpSlice fl.N ((extractFastMeta fl mem).shadowIns b) slSh shMap ∧
      ∀ fp, shMap fp =
        match mapBTree b fp with
        | some loc => if loc < (extractFastMeta fl mem).shadowCode b - 1 then some loc else none
        | none => none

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
      ClearableBufTrie oldTr ∧
      oldTr.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * Q) -
        4 * (cTabWhp fl.c + 2) * (fm.subStep - Q / 2))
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
  have hp_lt : p < bp.nSide := hcv.toPhys_lt hb_M hloc
  have how_p : (bp.ownerOf p).1 = b := congrArg Prod.fst (hcv.ownerOf_toPhys hb_M hloc)
  obtain ⟨hu_lt, hv_lt, hbkt_u, hkq_u, hs_u⟩ := hinv.refines.slot_key_val hp_lt
  have hu_lt' : feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) b
      (slotIoPairAt fl.io mem p).1 < fl.U := how_p ▸ hu_lt
  have hs_u' : s_abs ⟨_, hu_lt'⟩ = some ⟨(slotIoPairAt fl.io mem p).2, hv_lt⟩ := by
    rw [show (⟨_, hu_lt'⟩ : Fin fl.U) = ⟨_, hu_lt⟩ from Fin.ext
      (congrArg (fun x => feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) x
        (slotIoPairAt fl.io mem p).1) how_p.symm)]
    exact hs_u
  rw [how_p] at hbkt_u hkq_u
  exact ⟨⟨_, hu_lt'⟩, ⟨_, hv_lt⟩, rfl, rfl, hbkt_u, hkq_u, hs_u'⟩

/-- Exact equivalence between matching `(b, keyQuotient)` in `fl.sysL` and `fastKeyAt = u`. -/
theorem fastKeyAt_eq_iff {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {mem : ℕ → ℕ} {b loc : ℕ}
    (hb : b < numBucketsWhp fl.N) (u : ℕ) :
    (b = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u ∧
      (fl.sysL.bpPairAt bp mem b loc).1 = keyQuotient (bWhp fl.N) u) ↔
    fastKeyAt fl bp θ_bkt mem b loc = u := by
  constructor
  · rintro ⟨rfl, hq_eq⟩
    unfold fastKeyAt
    rw [hq_eq]
    exact feistelReconstruct_feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u
  · rintro rfl
    have hfb := feistelBucket_feistelReconstruct (bktHash fl.c fl.U fl.N θ_bkt)
      (hb : b < 2 ^ bWhp fl.N) (fl.sysL.bpPairAt bp mem b loc).1
    exact ⟨hfb.1.symm, hfb.2.symm⟩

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
  have hloc_u' : (bp.ownerOf p_u).2 < bp.bktCount b := how_u ▸ hloc_u
  have hpair : fl.sysL.bpPairAt bp mem b (bp.ownerOf p_u).2 =
      (keyQuotient (bWhp fl.N) u.val, v.val) := by
    unfold BlockPoolSysLayout.bpPairAt
    rw [← how_u, htp_u]
    exact Prod.ext hq_pu hv_pu
  have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  exact ⟨(bp.ownerOf p_u).2, hloc_u',
    (fastKeyAt_eq_iff hb_lt u.val).mp ⟨rfl, congrArg Prod.fst hpair⟩, hpair⟩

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

private theorem toBufRt_memRep_empty {fl : FastEpochLayout} {w fr role : ℕ}
    {mem : ℕ → ℕ} (hv : fl.Valid w fr) (hr : role < 2)
    (hna : mem (fl.metaBase + (if role = 0 then 32 else 34)) = 1)
    (hia : mem (fl.metaBase + (if role = 0 then 33 else 35)) = 0)
    (hm_ge : ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → mem a = 0) :
    (fl.trieL.toBufRt role).MemRep emptyBufTrie mem := by
  have htv := hv.trie_valid_w role
  rcases (by omega : role = 0 ∨ role = 1) with hrole | hrole
  all_goals
    have hch : ∀ idx < (fl.trieL.toBufRt role).childEntries,
        readPacked ((fl.trieL.toBufRt role).base + (fl.trieL.toBufRt role).offChild)
          (fl.trieL.toBufRt role).gBits (fl.trieL.toBufRt role).w mem idx = 0 := fun _ hi =>
      readPacked_eq_zero_of_zero_range htv.hw_pos hi fun _ ha1 ha2 => by
        dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout,
          BufRt.childEntries] at ha1 ha2
        simp only [hrole, Nat.one_ne_zero, ↓reduceIte] at ha1 ha2
        exact hm_ge _ (by wram_omega) (by wram_omega)
    have hmt : (fl.trieL.toBufRt role).rdMeta mem 2 = 0 :=
      readPacked_eq_zero_of_zero_range (N := 6 * maxTrieNodesWhp fl.c fl.N) htv.hw_pos
        (by
          have hmn := htv.hmaxNodesPos
          simp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout] at hmn
          omega) fun _ ha1 ha2 => by
          simp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout] at ha1 ha2
          simp only [hrole, Nat.one_ne_zero, ↓reduceIte] at ha1 ha2
          exact hm_ge _ (by wram_omega) (by wram_omega)
    refine BufRt.memRep_empty htv.hmaxNodesPos ?_ ?_ hch hmt
    all_goals
      dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
      simp only [hrole, Nat.one_ne_zero, ↓reduceIte] at *
      assumption

private theorem toSliceRef_memRep_zero {fl : FastEpochLayout} {w fr b role : ℕ}
    {mem : ℕ → ℕ} (hv : fl.Valid w fr) (hb : b < numBucketsWhp fl.N) (hr : role < 3)
    (hm_ge : ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → mem a = 0) :
    (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice zeroBTreeSlice mem := by
  have hhdr_end : fl.metaBase + offBktMeta fl.c fl.w fl.N +
      packedWords (16 * numBucketsWhp fl.N) (globalPtrBits fl.N) fl.w ≤
      fl.metaBase + offPageDir fl.c fl.w fl.N := by wram_omega
  have hrv := hv.bt_valid.toSliceRefValid hb hr
  have hr0 : ∀ i < 16 * fl.btL.numBuckets, (fl.btL.toSliceRef b role).rdHdr mem i = 0 :=
    fun _ hi => readPacked_eq_zero_of_zero_range hrv.w_pos hi fun _ ha1 ha2 => hm_ge _ (by
      simp only [BTreeEpochLayout.toSliceRef, FastEpochLayout.btL, epochBTreeLayout] at ha1 ⊢
      wram_omega) (Nat.lt_of_lt_of_le ha2 hhdr_end)
  have hh_lt : (fl.btL.toSliceRef b role).hdrIdx < 16 * fl.btL.numBuckets :=
    Nat.lt_of_succ_lt hrv.hhdrIdx
  exact ⟨Nat.zero_le _, hr0 _ hh_lt, hr0 _ hrv.hhdrIdx, fun _ h => absurd h (Nat.not_lt_zero _)⟩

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
  ⟨⟨zeroBTreeSlice, hcurRole.symm ▸ toSliceRef_memRep_zero hv hb (role := 0) (by decide) hm_ge,
      hcurIns.symm ▸ validWhpSlice_zero _ _ _⟩, fun _ _ h => by cases h⟩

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
  { cur_tier := ⟨(show (extractFastMeta fl mem).curBufRole = 0 from
      hscalars 3 (by decide) (by decide)).symm ▸ hbuf0, validBufTrie_empty _ _,
      fun _ _ _ h => by cases h⟩
    cur_item_le := Nat.zero_le _
    cur_node_le := by
      simp only [emptyBufTrie]
      omega
    old_mem_rep := (show (extractFastMeta fl mem).curBufRole = 0 from
      hscalars 3 (by decide) (by decide)).symm ▸ hbuf1
    old_half := by
      dsimp only [extractFastMeta]
      rw [hscalars 4 (by decide) (by decide), hscalars 5 (by decide) (by decide)]
      simp only [hq_half, ↓reduceIte]
      refine ⟨validBufTrie_empty _ _, Nat.zero_le _, ?_, Nat.zero_le _,
        fun _ h => by
          simp only [emptyBufTrie] at h
          omega,
        fun _ _ _ h => by cases h⟩
      simp only [emptyBufTrie]
      omega
    bt_tier := fun b hb => empty_bt_slice_inv hv hb (hbm_zero b hb).2.1 (hbm_zero b hb).2.2.1
      hm_ge _
    complete := fun _ _ _ h => by
      simp only [BlockPoolState.bktCount, BlockPoolState.empty, Nat.zero_mul, Nat.add_zero] at h
      cases h
    shadow := fun b hb hnz => absurd (hbm_zero b hb).2.2.2.2 hnz
    try_le := (show (extractFastMeta fl mem).tryAct = 0 from
      hscalars 6 (by decide) (by decide)).symm ▸ Nat.zero_le _
    try_inv := fun h1 => absurd h1 (by
      dsimp only [extractFastMeta]
      rw [hscalars 6 (by decide) (by decide)]
      decide) }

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
  have hhdr_end : fl.metaBase + offBktMeta fl.c fl.w fl.N +
      packedWords (16 * numBucketsWhp fl.N) (globalPtrBits fl.N) fl.w ≤
      fl.metaBase + offPageDir fl.c fl.w fl.N := by wram_omega
  have hw_fl : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hbm0 : ∀ j < 16 * numBucketsWhp fl.N,
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem j = 0 :=
    fun j hj => readPacked_eq_zero_of_zero_range hw_fl hj fun _ ha1 ha2 =>
      hm_ge _ ha1 (Nat.lt_of_lt_of_le ha2 hhdr_end)
  have hbuf0 : (fl.trieL.toBufRt 0).MemRep emptyBufTrie mem :=
    toBufRt_memRep_empty hv (by decide) htrie_na0 htrie_ia0 hm_ge
  have hbuf1 : (fl.trieL.toBufRt 1).MemRep emptyBufTrie mem :=
    toBufRt_memRep_empty hv (by decide) htrie_na1 htrie_ia1 hm_ge
  have hs_pos : 0 < sMaxWhp fl.c fl.N := by
    unfold sMaxWhp
    exact Nat.mul_pos (Nat.succ_pos _) (slabScale_pos fl.N)
  have hq_half : 0 < qEpochWhp fl.N / 2 := by
    have hq2 := two_mul_rIndepWhp_lt_qEpochWhp hv.thresh_le
    omega
  have hbm_zero : ∀ b < numBucketsWhp fl.N,
      (extractFastMeta fl mem).bktSalt b = 0 ∧ (extractFastMeta fl mem).curRole b = 0 ∧
      (extractFastMeta fl mem).curIns b = 0 ∧ (extractFastMeta fl mem).shadowIns b = 0 ∧
      (extractFastMeta fl mem).shadowCode b = 0 := fun b hb => by
    simp only [extractFastMeta, hb, ↓reduceIte]
    exact ⟨hbm0 (16 * b + 5) (by omega), hbm0 (16 * b + 12) (by omega),
      hbm0 (16 * b + 13) (by omega), hbm0 (16 * b + 14) (by omega),
      hbm0 (16 * b + 15) (by omega)⟩
  exact
    { param_table := hpt, hdr_N := hN, mode_zero := hscalars 1 (by decide) (by decide)
      seed_bkt := hsb, seed_fp := hsf
      bp_inv := ⟨BlockPoolRep.of_zero hv.mp_valid hmp_zero hmp_hdr,
        BlockPoolState.empty_balanced (Nat.two_pow_pos _) (sixtyFour_le_slabSize hv.thresh_le),
        hio_slack⟩
      bkt_le_capMax := fun _ _ => by
        simp only [BlockPoolState.bktCount, BlockPoolState.empty]
        omega, refines := PoolItemsRefines.empty _ _ _ _ _ _
      role_lt := by
        rw [show (extractFastMeta fl mem).curBufRole = 0 from hscalars 3 (by decide) (by decide)]
        decide
      subStep_lt := by
        rw [show (extractFastMeta fl mem).subStep = 0 from hscalars 4 (by decide) (by decide)]
        omega
      bkt_meta_bounds := fun b hb =>
        ⟨(hbm_zero b hb).1.symm ▸ hs_pos, (hbm_zero b hb).2.1.symm ▸ by decide,
          (hbm_zero b hb).2.2.1.symm ▸ Nat.zero_le _, fun _ _ => (hbm_zero b hb).2.2.1.symm ▸
            Nat.mul_pos (by decide) (pow_pos (slabScale_pos fl.N) 12)⟩
      tiers := ⟨emptyBufTrie, emptyBufTrie, fun _ => none, fun _ => none, fun _ _ => none,
        empty_fast_tiers_of_zero hv hscalars hbuf0 hbuf1 hm_ge hbm_zero hq_half hs_pos⟩ }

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
  have hlu := realizesBounded_fastBufLookupRaw
  have hra := realizesBounded_fastBpReadAt
  realize
  all_goals
    rcases d with ⟨pBase, role, rk, b, qU⟩
    obtain ⟨fl, bp, tr, mapFn, rfl, hr, hrk, hrep, hcv, hrep_tr, hvb, hsnd⟩ := h
    have hpow2 : 2 ≤ 2 ^ w := (by decide : 2 ≤ 2048).trans hr.1.two_pow_ge_2048
    obtain ⟨_, _, _, hlu_st, hlu_res⟩ := framedTriple_iff_realization.mp
      (fastBufLookupRawProg_framedTriple (args := ⟨fl.pBase, role, rk⟩) hr rfl hrep_tr hvb)
    have hlu_eq : bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr rk = mapFn rk := hvb.lookup_eq hrk
    dsimp only at hlu_res
    simp only [StateTransitionSpec.clientResult,
      hlu_st, hlu_res, hlu_eq] at *
    first
    | omega
    | wram_omega
    | exact ⟨fl, tr, mapFn, rfl, hr, hrep_tr, hvb⟩
    | (cases hmp : mapFn rk with
       | none =>
         simp only [hmp, Option.elim_none] at *
         omega
       | some p' =>
         rcases p' with ⟨b', loc'⟩
         have hloc_p := hsnd rk b' loc' hmp
         simp only [hmp, Option.elim_some] at *
         exact ⟨fl, bp, rfl, hr, hrep, hcv, hloc_p⟩)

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
  have hlu : bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr rk = mapFn rk :=
    hvb.lookup_eq (fpReducedKey_lt fl.c fl.U fl.N θ_fp u)
  have hbl : Memory.FramedTriple w s (fastBufLookupRawProg ⟨fl.pBase, role, rk⟩)
      (2 * cTabWhp fl.c + 18) ∅ fun res t =>
        res = (mapFn rk).elim ⟨0, 0, 0⟩ (fun p => ⟨1, p.1, p.2⟩) ∧ t = s :=
    (fastBufLookupRawProg_framedTriple (args := ⟨fl.pBase, role, rk⟩) hr rfl hrep_tr hvb).mono
      le_rfl fun _ _ ⟨ht, hres⟩ => ⟨hres.trans (by rw [hlu]), ht⟩
  unfold fastCheckTrieRoleProg
  cases hm_rk : mapFn rk with
  | none =>
    rw [hm_rk] at hbl
    have h0 : (Option.elim (none : Option (ℕ × ℕ)) (⟨0, 0, 0⟩ : FastBufLookupResult)
        fun p => ⟨1, p.1, p.2⟩) = ⟨0, 0, 0⟩ := rfl
    rw [h0] at hbl
    framed_triple [eq_false (by decide : (⟨0, 0, 0⟩ : FastBufLookupResult).hit ≠ 1)]
  | some p' =>
    rcases p' with ⟨b', loc'⟩
    rw [hm_rk] at hbl
    have h1 : (Option.elim (some (b', loc')) (⟨0, 0, 0⟩ : FastBufLookupResult)
        fun p => ⟨1, p.1, p.2⟩) = ⟨1, b', loc'⟩ := rfl
    rw [h1] at hbl
    obtain ⟨hb', hloc', u', hu'_rk, hu'_key⟩ := hsnd rk b' loc' hm_rk
    obtain ⟨u_s, _, hu_s_val, _, _, _, hs_u_s⟩ := hinv.bktSlot_refines hb' hloc'
    have hu_s_eq : u_s = u' := Fin.ext (hu_s_val.trans hu'_key)
    rw [hu_s_eq] at hs_u_s
    have hbp := fastBpReadAtProg_framedTriple hr hinv.bp_inv hb' hloc'
    have hk_iff := fastKeyAt_eq_iff (fl := fl) (bp := bp) (θ_bkt := θ_bkt) (mem := s.mem)
      (loc := loc') hb' u.val
    by_cases hkey_eq : fastKeyAt fl bp θ_bkt s.mem b' loc' = u.val
    · obtain ⟨hb_eq, hq_eq⟩ := hk_iff.mpr hkey_eq
      subst hb_eq
      simp only [hkey_eq, ↓reduceIte]
      framed_triple [eq_true hq_eq]
    · have hnot_bq : ¬(b' = b ∧ (fl.sysL.bpPairAt bp s.mem b' loc').1 = q_u) :=
        mt hk_iff.mp hkey_eq
      have hne_ne : u' ≠ u := fun he => hkey_eq (hu'_key.trans (congrArg Fin.val he))
      have hsa_ne : s_abs u' ≠ none := by
        rw [hs_u_s]
        exact Option.some_ne_none _
      simp only [hkey_eq, ↓reduceIte]
      by_cases hbe : b' = b
      · have hqne : (fl.sysL.bpPairAt bp s.mem b' loc').1 ≠ q_u := fun hq => hnot_bq ⟨hbe, hq⟩
        framed_triple [eq_true hbe, hqne]
        exact ⟨rfl, rfl, u', hne_ne, hsa_ne, hu'_rk⟩
      · framed_triple [hbe]
        exact ⟨rfl, rfl, u', hne_ne, hsa_ne, hu'_rk⟩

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
             u' ≠ u ∧ s_abs u' ≠ none ∧ fpReducedKey fl.c fl.U fl.N θ_fp u' = rk)) := by
  have hft := fastCheckTrieRoleProg_framedTriple hv hinv hrep_tr hvb hsnd u
  refine hft.mono le_rfl fun res t ⟨ht, hmatch⟩ => ⟨ht, ?_⟩
  cases hm : mapFn (fpReducedKey fl.c fl.U fl.N θ_fp u) with
  | none =>
    rw [hm] at hmatch
    exact Or.inl ⟨hmatch, rfl⟩
  | some p' =>
    rcases p' with ⟨b', loc'⟩
    rw [hm] at hmatch
    dsimp only at hmatch
    rw [ite_eq_right (hno b' loc' hm)] at hmatch
    exact Or.inr hmatch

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
  have hlu := realizesBounded_fastBTreeLookup
  have hra := realizesBounded_fastBpReadAt
  realize
  all_goals
    rcases d with ⟨pBase, b, role, fp, qU⟩
    obtain ⟨fl, bp, sl, mf, insCount, rfl, hr, hb, hrole, hins, hfp, hrep, hcv, hrep_sl,
      hv_sl, hsnd⟩ := h
    have hpow2 : 2 ≤ 2 ^ w := (by decide : 2 ≤ 2048).trans hr.1.two_pow_ge_2048
    obtain ⟨_, _, hl_res, hl_st, _, _, hbt_res, hbt_st⟩ :=
      (fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, b, role, fp⟩) hr rfl hb hrole hins
        hrep_sl hv_sl hfp).exists_eq
    have hres := hl_res.trans hbt_res
    have hst := hl_st.trans hbt_st
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hres hst
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, hres, hst] at *
    first
    | exact ⟨fl, insCount, sl, mf, rfl, hr, hb, hrole, hins, hrep_sl, hv_sl, hfp⟩
    | wram_omega
    | omega
    | (cases hmp : mf fp with
       | none =>
         simp only [hmp] at *
         omega
       | some loc =>
         have hlt_loc := hsnd fp loc hmp
         simp only [hmp] at *
         exact ⟨fl, bp, rfl, hr, hrep, hcv, hb, hlt_loc⟩)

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
  have hrl := realizesBounded_fastReadBktLane
  have hfp := realizesBounded_fastFpHash
  have hsl := realizesBounded_fastCheckBTreeSlice
  realize
  all_goals
    rcases d with ⟨pBase, uVal, b, qU⟩
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have hp := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    have hpow2 : 2 ≤ 2 ^ w := (by decide : 2 ≤ 2048).trans hr.1.two_pow_ge_2048
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
    have h46 : s.mem (fl.pBase + 46) = fl.U - 1 := hinv.param_table 46 (by decide)
    have h9 : s.mem (fl.pBase + 9) = fpBitsWhp fl.N := hinv.param_table 9 (by decide)
    have h2 : s.mem (fl.pBase + 2) = fl.w := hinv.param_table 2 (by decide)
    have hfp_lt_w : fpBitsWhp fl.N < w := hv.hash_bounds.2.2.2.2.1
    simp only [StateTransitionSpec.clientResult] at *
    first
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega) hp)
    | wram_omega
    | omega
    | exact ⟨fl, rfl, hr⟩
    | (simp only [h11, h46] at *
       have hb_lt : b < numBucketsWhp fl.N := by omega
       have h4U := (four_le_of_whpThreshold_le hv.thresh_le).trans hv.N_le_U
       have hu_lt : uVal < fl.U := by omega
       have hbm := hinv.bkt_meta_bounds b hb_lt
       obtain ⟨_, _, _, hrl5_res, hrl5_st⟩ := framedTriple_iff_realization.mp
         (fastReadBktLaneProg_framedTriple hr hb_lt (by decide : 5 < 16))
       obtain ⟨_, _, _, hrl12_res, hrl12_st⟩ := framedTriple_iff_realization.mp
         (fastReadBktLaneProg_framedTriple hr hb_lt (by decide : 12 < 16))
       have hs5 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
           s.mem (16 * b + 5) = (extractFastMeta fl s.mem).bktSalt b := by
         simp only [extractFastMeta, hb_lt, ↓reduceIte]
       have hs12 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
           s.mem (16 * b + 12) = (extractFastMeta fl s.mem).curRole b := by
         simp only [extractFastMeta, hb_lt, ↓reduceIte]
       obtain ⟨_, _, _, _, hfp_st⟩ := framedTriple_iff_realization.mp
         (fastFpHashProg_framedTriple hr hinv.seed_fp ⟨_, hbm.bktSalt_lt⟩ ⟨uVal, hu_lt⟩)
       simp only [StateTransitionSpec.clientResult, hrl5_st,
         hrl5_res, hrl12_st, hrl12_res, hs5, hs12, hfp_st, h9, h2] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | (rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right Nat.one_lt_two hfp_lt_w)
       | (obtain ⟨_, _, _, _, mapBTree, htiers⟩ := hinv.tiers
          obtain ⟨⟨sl, hrep_sl, hv_sl⟩, hsnd⟩ := htiers.bt_tier b hb_lt
          rw [Nat.shiftLeft_eq, one_mul] at *
          exact ⟨fl, bp, sl, mapBTree b, (extractFastMeta fl s.mem).curIns b, rfl, hr, hb_lt,
            by assumption, hbm.curIns_le, by assumption, hinv.bp_inv.1, hinv.bp_inv.2.1.core,
            by simpa only [extractFastMeta, hb_lt, ↓reduceIte] using hrep_sl, hv_sl,
            fun fp' loc' hmp => (hsnd fp' loc' hmp).1⟩))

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
  have hrole_lt : fm.curRole b < 3 := hbm.curRole_lt
  let salt_fin : Fin (sMaxWhp fl.c fl.N) := ⟨fm.bktSalt b, hbm.bktSalt_lt⟩
  set fp_u := fpHash fl.c fl.U fl.N θ_fp salt_fin u
  have hfp_lt : fp_u < 2 ^ fpBitsWhp fl.N := fpHash_lt fl.c fl.U fl.N θ_fp salt_fin u
  have hr := hinv.ready hv rfl
  have hp_fr : fl.pBase + 64 ≤ s.frontier :=
    hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)
  have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
  have h46 : s.mem (fl.pBase + 46) = fl.U - 1 := hinv.param_table 46 (by decide)
  have h9 : s.mem (fl.pBase + 9) = fpBitsWhp fl.N := hinv.param_table 9 (by decide)
  have h2 : s.mem (fl.pBase + 2) = fl.w := hinv.param_table 2 (by decide)
  have hfp_w : fpBitsWhp fl.N < fl.w := hv.w_eq ▸ hv.hash_bounds.2.2.2.2.1
  have hfp_sh : fp_u < 1 <<< fpBitsWhp fl.N :=
    (Nat.shiftLeft_eq (1 : ℕ) (fpBitsWhp fl.N)).symm ▸ (Nat.one_mul _).symm ▸ hfp_lt
  have hrl5 := fastReadBktLaneProg_framedTriple hr hb_lt (by decide : 5 < 16)
  have hrl12 := fastReadBktLaneProg_framedTriple hr hb_lt (by decide : 12 < 16)
  have hfp_ft := fastFpHashProg_framedTriple hr hinv.seed_fp salt_fin u
  obtain ⟨sl, hrep_sl, hv_sl⟩ := hbt_tier.slice
  have hbt := fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, b, fm.curRole b, fp_u⟩)
    hr rfl hb_lt hrole_lt hbm.curIns_le hrep_sl hv_sl hfp_lt
  unfold fastCheckBTreeProg fastCheckBTreeSliceProg
  have hs5 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
      (16 * b + 5) = fm.bktSalt b := by simp only [fm, extractFastMeta, hb_lt, ↓reduceIte]
  have hs12 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
      (16 * b + 12) = fm.curRole b := by simp only [fm, extractFastMeta, hb_lt, ↓reduceIte]
  have hbu_ok : b < numBucketsWhp fl.N ∧ u.val ≤ fl.U - 1 := ⟨hb_lt, Nat.le_sub_one_of_lt u.isLt⟩
  cases hm_bt : mapBTree b fp_u with
  | none =>
    rw [hm_bt] at hbt
    dsimp only at hbt
    framed_triple [h11, h46, eq_true hbu_ok, hs5, hs12, eq_true hrole_lt, h9, h2,
      eq_true hfp_w, eq_true hfp_sh, eq_false (by decide : (0, 0).1 ≠ 1)]
  | some loc' =>
    rw [hm_bt] at hbt
    dsimp only at hbt
    obtain ⟨hloc', _⟩ := hbt_tier.sound fp_u loc' hm_bt
    have hbp := fastBpReadAtProg_framedTriple hr hinv.bp_inv hb_lt hloc'
    have hk_iff := fastKeyAt_eq_iff (fl := fl) (bp := bp) (θ_bkt := θ_bkt) (mem := s.mem)
      (loc := loc') hb_lt u.val
    by_cases hkey_eq : fastKeyAt fl bp θ_bkt s.mem b loc' = u.val
    · obtain ⟨_, hq_eq⟩ := hk_iff.mpr hkey_eq
      dsimp only [b] at hkey_eq
      simp only [hkey_eq, ↓reduceIte]
      framed_triple [h11, h46, eq_true hbu_ok, hs5, hs12, eq_true hrole_lt, h9, h2,
        eq_true hfp_w, eq_true hfp_sh, eq_true hq_eq]
    · have hq_ne : (fl.sysL.bpPairAt bp s.mem b loc').1 ≠ q_u :=
        fun hq => hkey_eq (hk_iff.mp ⟨rfl, hq⟩)
      dsimp only [b] at hkey_eq
      simp only [hkey_eq, ↓reduceIte]
      framed_triple [h11, h46, eq_true hbu_ok, hs5, hs12, eq_true hrole_lt, h9, h2,
        eq_true hfp_w, eq_true hfp_sh, hq_ne]

/-! ## Section 3: Unconditional Non-Vacuity & Per-Tier Check Witness -/

/-- Reusable non-vacuous zero-state witness for `FastEpochInv`, exposing zeroed metadata
words in `[offBktMeta, offPageDir)` for downstream non-vacuity examples. -/
theorem FastEpochInv.exists_zero_witness :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (s : Memory.State),
      fl.Valid w s.frontier ∧ FastEpochInv fl bp 0 θ_bkt θ_fp s.mem (fun _ => none) ∧
      ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
        a < fl.metaBase + offPageDir fl.c fl.w fl.N → s.mem a = 0 := by
  obtain ⟨w, fl, frW, hp0, hmb, hup, _, _, hv⟩ := FastEpochLayout.exists_valid_witness
  let m₀ : ℕ → ℕ := fun a =>
    if a < 64 then fl.paramWord a else if a = 64 then fl.N
    else if a = 76 ∨ a = 96 ∨ a = 98 then 1 else 0
  let θ_bkt := BitPackedDoubleTabulation.extractSeed fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) m₀
  let θ_fp := BitPackedDoubleTabulation.extractSeed fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) m₀
  have hm_zero : ∀ a, 64 ≤ a → a ≠ 64 → a ≠ 76 → a ≠ 96 → a ≠ 98 → m₀ a = 0 :=
    fun a h1 h2 h3 h4 h5 => by
      simp only [m₀, show ¬(a < 64) by omega, h2, h3, h4, h5, or_self, ↓reduceIte]
  have hoff : 36 ≤ offBktMeta fl.c fl.w fl.N ∧
      offBktMeta fl.c fl.w fl.N ≤ offSlabDir fl.c fl.w fl.N ∧
      offSlabDir fl.c fl.w fl.N ≤ offTailDir fl.c fl.w fl.N ∧
      offTailDir fl.c fl.w fl.N ≤ offSlabOwner fl.c fl.w fl.N ∧
      offSlabOwner fl.c fl.w fl.N ≤ offTailOwner fl.c fl.w fl.N := by wram_omega
  have h100 : ∀ a, 100 ≤ a → m₀ a = 0 := fun a ha =>
    hm_zero a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hge : ∀ a, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a →
      a < fl.metaBase + offPageDir fl.c fl.w fl.N → m₀ a = 0 := fun a ha _ => h100 a (by omega)
  have hmp_zero : ∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → m₀ a = 0 := fun a ha hne => by
    simp only [FastEpochLayout.mp, epochBpMetaLayout, hmb] at hne
    dsimp only [BlockPoolLayout.footprint] at ha
    rcases ha with ((((h | h) | h) | h) | h) | h
    all_goals
      simp only [BlockPoolLayout.hdrReg, BlockPoolLayout.bktMetaReg, BlockPoolLayout.slabOfReg,
        BlockPoolLayout.tailRingReg, BlockPoolLayout.blkReg, BlockPoolLayout.tailOwnerReg,
        BlockPoolLayout.reg, BlockPoolLayout.endOf, BlockPoolLayout.tailRingCap,
        FastEpochLayout.mp, epochBpMetaLayout, hmb, Set.mem_Ico] at h
    all_goals exact hm_zero a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hat (a : ℕ) (h1 : a = 76 ∨ a = 96 ∨ a = 98) : m₀ a = 1 := by
    simp only [m₀, show ¬(a < 64) by omega, show a ≠ 64 by omega, h1, ↓reduceIte]
  have hinv := FastEpochInv.of_zero hv
    (fun k hk => by simp only [m₀, hp0, Nat.zero_add, hk, ↓reduceIte])
    (BitPackedDoubleTabulation.seedRep_extractSeed
      (h100 fl.bktHashBase (by wram_omega) ▸ Nat.two_pow_pos _))
    (BitPackedDoubleTabulation.seedRep_extractSeed
      (h100 fl.fpHashBase (by wram_omega) ▸ Nat.two_pow_pos _))
    (by simp only [m₀, hmb, show ¬(64 < 64) by decide, ↓reduceIte])
    (fun j _ _ => hm_zero (fl.metaBase + j) (by omega) (by omega) (by omega) (by omega) (by omega))
    (hat (fl.metaBase + 10 + 2) (by omega)) hmp_zero
    (hat (fl.metaBase + 32) (by omega)) (hat (fl.metaBase + 34) (by omega))
    (hm_zero _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (hm_zero _ (by omega) (by omega) (by omega) (by omega) (by omega)) hge
    (by simpa only [SlotIoLayout.StateInvWithSlack, hup, ↓reduceIte] using Nat.zero_le _)
  exact ⟨w, fl, _, θ_bkt, θ_fp, ⟨m₀, frW⟩, hv, hinv, hge⟩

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
  obtain ⟨w, fl, bp, θ_bkt, θ_fp, s₀, hv, hinv, hge⟩ := FastEpochInv.exists_zero_witness
  let u₀ : Fin fl.U := ⟨0, (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)⟩
  let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hb₀ : b₀ < numBucketsWhp fl.N := feistelBucket_lt (bWhp fl.N) _ 0
  have hbm0 : ∀ j < 16 * numBucketsWhp fl.N,
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem j = 0 :=
    fun j hj => readPacked_eq_zero_of_zero_range (hv.w_eq ▸ hv.io_valid.hw) hj fun _ _ ha2 =>
      hge _ (by omega) (Nat.lt_of_lt_of_le ha2 (by wram_omega))
  have hbt0 := empty_bt_slice_inv (bp := bp) (θ_bkt := θ_bkt) (θ_fp := θ_fp) hv hb₀
    (by simp only [extractFastMeta, hb₀, ↓reduceIte, hbm0 (16 * b₀ + 12) (by omega)])
    (by simp only [extractFastMeta, hb₀, ↓reduceIte, hbm0 (16 * b₀ + 13) (by omega)])
    hge (hinv.bkt_meta_bounds b₀ hb₀).bktSalt_lt
  exact ⟨w, fl, bp, θ_bkt, θ_fp, s₀, hv, hinv,
    (fastCheckBTreeProg_framedTriple hv hinv u₀ (mapCur := fun _ => none) (mapOld := fun _ => none)
      (mapBTree := fun _ _ => none) hbt0).mono le_rfl fun _ _ h => h⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
