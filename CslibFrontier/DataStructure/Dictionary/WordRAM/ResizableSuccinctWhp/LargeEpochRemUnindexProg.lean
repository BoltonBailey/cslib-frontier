/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.Tactic.WramOmega

/-!
# Large-Epoch Slot Unindexing (`LargeEpochRemUnindexProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) toward
`#5356` and `#3167`, built atop `LargeEpochTierProg`, `LargeEpochBTreeOpsProg`,
`LargeEpochBufOpsProg`, `LargeEpochDrainBaseProg`, `LargeEpochShadowCommitProg`, and
`LargeEpochTrySaltBaseProg`. Implements tier-aware slot unindexing prior to swap-pop relocation:

* `fastDeleteFromBTreesProg`: deletes key `u` at bucket slot `(b, delLoc)` from the active
  B+-tree slice `(b, curRole b)` and, when active, from the bucket's shadow-compaction slice
  `(b, shadowRoleOf (curRole b))` and candidate salt-search slice `(b, tryRoleOf (curRole b))`.
* `fastUnindexAtProg`: removes `(b, delLoc)` from whichever tier currently indexes `u` (`BufCur`,
  `BufOld` during the drain half `subStep < Q / 2`, or Tier-3 B+-trees via
  `fastDeleteFromBTreesProg`), leaving `BlockPool` storage untouched and establishing the
  single-hole 3-tier invariant `TierInvHole`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastUnindexArgs`: flat 4-word
  register-encoded argument record `(pBase, b, delLoc, uVal)` for slot unindexing.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastDeleteFromBTreesProg`,
  `fastUnindexAtProg`: non-exposed `@[irreducible]` Tier-3 and full 3-tier slot unindexing
  programs (`¬ReadsWidth`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastUnindexFrame`: static memory
  footprint modified by `fastUnindexAtProg` (`fl.btL.OwnsAddr` plus both `BufTrie` metadata sets).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.TierInvHoleWith`, `TierInvHole`:
  witnessed and existentially packaged 3-tier indexing invariants omitting a single hole slot
  `(holeB, holeLoc)` (with optional `usePopCnt` effective bucket-count flag for swap-pop).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastUnindexOut`: named `Prop`
  postcondition structure capturing `FastLayoutReady`, `fl.sysL.StateInv`, `extractFastMeta`,
  hash-seed, `PoolItemsRefines`, frame, `BufTrie` slot-monotonicity, and `TierInvHole` guarantees.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_fastUnindexAt`,
  `realizesBounded_fastDeleteFromBTrees`: parameter-free `RealizesBounded .exact` certificates
  (`¬ReadsWidth`, `work = 0`) under `FastEpochInvPre`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastUnindexAtProg_framedTriple`,
  `fastDeleteFromBTreesProg_framedTriple`: `Memory.FramedTriple` specifications preserving all hash
  seeds and pool storage and establishing `FastUnindexOut`.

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

/-! ## Section 1: Argument Record, Programs, Frame, Hole Invariant, and Postcondition -/

/-- Four-word argument record `(pBase, b, delLoc, uVal)` for `fastDeleteFromBTreesProg` and
`fastUnindexAtProg`. -/
structure FastUnindexArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Bucket-local slot index `delLoc < bp.bktCount b` to unindex. -/
  delLoc : ℕ
  /-- Key value `uVal < U` currently stored at `(b, delLoc)`. -/
  uVal : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FastUnindexArgs`. -/
word_enc_structure encFastUnindexArgs : FastUnindexArgs where
  pBase : wordWords, b : wordWords, delLoc : wordWords, uVal : wordWords

instance : WordEncoding FastUnindexArgs := ⟨4, encFastUnindexArgs⟩

private structure FastDelTryArgs where
  pBase : ℕ
  b : ℕ
  role : ℕ
  delLoc : ℕ
  uVal : ℕ
  deriving DecidableEq

private word_enc_structure encFastDelTryArgs : FastDelTryArgs where
  pBase : wordWords, b : wordWords, role : wordWords, delLoc : wordWords, uVal : wordWords

private instance : WordEncoding FastDelTryArgs := ⟨5, encFastDelTryArgs⟩

private def shadowRoleProg (r : ℕ) : Memory.Prog ℕ :=
  if r = 0 then pure 1 else if r = 1 then pure 2 else pure 0

private def fastDelCurShadowProg (args : FastBTreeKeyArgs) : Memory.Prog Unit := do
  fastBTreeDeleteProg args
  let sc ← fastReadBktLaneProg (args.pBase, (args.b, 15))
  if sc ≠ 0 then do
    let sRole ← shadowRoleProg args.role
    fastBTreeDeleteProg ⟨args.pBase, args.b, sRole, args.fp⟩
  else
    pure ()

private def fastDelTryStepProg (args : FastDelTryArgs) : Memory.Prog Unit := do
  let ta ← fastReadMetaProg (args.pBase, 6)
  let tb ← fastReadMetaProg (args.pBase, 7)
  let tp ← fastReadMetaProg (args.pBase, 9)
  if ta = 1 ∧ tb = args.b ∧ args.delLoc < tp then do
    let ts ← fastReadMetaProg (args.pBase, 8)
    let fpT ← fastFpHashProg (args.pBase, (ts, args.uVal))
    let tRole ← tryRoleProg args.role
    fastBTreeDeleteProg ⟨args.pBase, args.b, tRole, fpT⟩
  else
    pure ()

/-- Delete key `args.uVal` (at `(args.b, args.delLoc)`) from `curRole b`, plus from
`shadowRoleOf (curRole b)` when `shadowCode b ≠ 0` and from `tryRoleOf (curRole b)` when
`tryAct = 1 ∧ tryBkt = b ∧ delLoc < tryPos` (`cost ≤ 922 + 4 * dTabWhp c * (cTabWhp c + 2)`,
`S = fl.btL.OwnsAddr`, `¬ReadsWidth`). -/
@[irreducible] def fastDeleteFromBTreesProg (args : FastUnindexArgs) : Memory.Prog Unit := do
  let mCount ← Memory.read (args.pBase + 11)
  let uMax ← Memory.read (args.pBase + 46)
  if args.b < mCount ∧ args.uVal ≤ uMax then do
    let salt ← fastReadBktLaneProg (args.pBase, (args.b, 5))
    let role ← fastReadBktLaneProg (args.pBase, (args.b, 12))
    let fp ← fastFpHashProg (args.pBase, (salt, args.uVal))
    fastDelCurShadowProg ⟨args.pBase, args.b, role, fp⟩
    fastDelTryStepProg ⟨args.pBase, args.b, role, args.delLoc, args.uVal⟩
  else
    pure ()

/-- Remove key `args.uVal` stored at `(args.b, args.delLoc)` from whichever tier currently indexes
it (`BufCur`, `BufOld` during `subStep < Q / 2`, or Tier-3 B+-trees;
`cost ≤ 969 + 6 * cTabWhp c + 4 * dTabWhp c * (cTabWhp c + 2)`, `S = fastUnindexFrame fl`,
`¬ReadsWidth`). -/
@[irreducible] def fastUnindexAtProg (args : FastUnindexArgs) : Memory.Prog Unit := do
  let uMax ← Memory.read (args.pBase + 46)
  if args.uVal ≤ uMax then do
    let rk ← fastRKeyProg (args.pBase, args.uVal)
    let curR ← fastReadMetaProg (args.pBase, 3)
    if curR < 2 then do
      let hc ← fastBufLookupProg ⟨args.pBase, curR, rk⟩
      if hc.hit = 1 ∧ hc.b = args.b ∧ hc.loc = args.delLoc then
        fastBufDeleteProg ⟨args.pBase, curR, rk⟩
      else do
        let ss ← fastReadMetaProg (args.pBase, 4)
        let qMax ← Memory.read (args.pBase + 23)
        if ss < qMax / 2 then do
          let ho ← fastBufLookupProg ⟨args.pBase, 1 - curR, rk⟩
          if ho.hit = 1 ∧ ho.b = args.b ∧ ho.loc = args.delLoc then
            fastBufDeleteProg ⟨args.pBase, 1 - curR, rk⟩
          else
            fastDeleteFromBTreesProg args
        else
          fastDeleteFromBTreesProg args
    else
      pure ()
  else
    pure ()

/-- Static memory footprint modified by `fastUnindexAtProg`: the 3-role B+-tree pool
`fl.btL.OwnsAddr` and the metadata arrays of both `BufTrie`s. -/
@[expose] def fastUnindexFrame (fl : FastEpochLayout) : Set ℕ :=
  fl.btL.OwnsAddr ∪ (fl.trieL.toBufRt 0).metaSet ∪ (fl.trieL.toBufRt 1).metaSet

/-- Witnessed 3-tier indexing invariant omitting a single hole slot `(holeB, holeLoc)` inside
bucket `holeB`, parameterized by metadata snapshot `fm` (`extractFastMeta fl mem` in
`TierInvHole`), `(curTr, oldTr, mapCur, mapOld, mapBTree)`, and `usePopCnt` (when `true`, bucket
`holeB`'s effective count for shadow and candidate salt-search work budgets is
`bp.bktCount holeB - 1` prior to `fastBpPopBktBackProg`). -/
structure TierInvHoleWith (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (mem : ℕ → ℕ)
    (fm : FastEpochMeta) (holeB holeLoc : ℕ) (usePopCnt : Bool) (curTr oldTr : BufTrie)
    (mapCur mapOld : ℕ → Option (ℕ × ℕ)) (mapBTree : ℕ → ℕ → Option ℕ) : Prop where
  /-- Active `BufCur` role index lies in `{0, 1}`. -/
  role_lt : fm.curBufRole < 2
  /-- Sub-epoch step counter lies below `qEpochWhp fl.N`. -/
  subStep_lt : fm.subStep < qEpochWhp fl.N
  /-- Per-bucket salt, active role, and insertion bounds. -/
  bkt_meta_bounds : ∀ b' < numBucketsWhp fl.N, FastBucketMetaBounds fm fl.c fl.N b'
  /-- Tier 1 (`BufCur`) representation in memory. -/
  cur_mem_rep : (fl.trieL.toBufRt fm.curBufRole).MemRep curTr mem
  /-- Tier 1 (`BufCur`) `ValidBufTrie` invariant for `mapCur`. -/
  cur_valid : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) curTr mapCur
  /-- `BufCur` allocated item count bounded by `subStep + slackCur`. -/
  cur_item_le : curTr.itemAlloc ≤ fm.subStep + slackCur
  /-- `BufCur` allocated node count bounded by `1 + cTab * itemAlloc`. -/
  cur_node_le : curTr.nodeAlloc ≤ 1 + cTabWhp fl.c * curTr.itemAlloc
  /-- Every `mapCur` entry points to a non-hole live slot holding a matching key. -/
  cur_sound : ∀ rk b' loc', mapCur rk = some (b', loc') →
    b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧ ¬(b' = holeB ∧ loc' = holeLoc) ∧
    ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk ∧
      fastKeyAt fl bp θ_bkt mem b' loc' = u'.val
  /-- Tier 2 (`BufOld`) representation in memory. -/
  old_mem_rep : (fl.trieL.toBufRt (1 - fm.curBufRole)).MemRep oldTr mem
  /-- Tier 2 (`BufOld`) drain-half invariant (`subStep < Q / 2`), excluding `(holeB, holeLoc)`. -/
  old_valid_half : fm.subStep < qEpochWhp fl.N / 2 →
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld ∧
    oldTr.itemAlloc ≤ qEpochWhp fl.N ∧
    oldTr.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N ∧
    fm.drainPos ≤ qEpochWhp fl.N ∧
    (∀ id < min fm.drainPos oldTr.itemAlloc, bufCheckSlot oldTr id = none) ∧
    (∀ rk b' loc', mapOld rk = some (b', loc') →
      mapCur rk = none ∧ b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧
      ¬(b' = holeB ∧ loc' = holeLoc) ∧
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk ∧
        fastKeyAt fl bp θ_bkt mem b' loc' = u'.val)
  /-- Tier 2 (`BufOld`) clear-half invariant (`¬(subStep < Q / 2)`). -/
  old_clear_half : ¬(fm.subStep < qEpochWhp fl.N / 2) →
    mapOld = (fun _ => none) ∧
    fm.tryAct = 0 ∧
    ClearableBufTrie oldTr ∧
    oldTr.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * qEpochWhp fl.N) -
      4 * (cTabWhp fl.c + 2) * (fm.subStep - qEpochWhp fl.N / 2))
  /-- Tier 3 (`BTree(b', curRole b')`) concrete slice representation and validity. -/
  bt_valid : ∀ b' < numBucketsWhp fl.N,
    ∃ sl : BTreeSlice,
      (fl.btL.toSliceRef b' (fm.curRole b')).MemRep fl.btL.nSlice sl mem ∧
      ValidWhpSlice fl.N (fm.curIns b') sl (mapBTree b')
  /-- Tier 3 (`mapBTree`) soundness excluding `(holeB, holeLoc)` and disjoint from buffers. -/
  bt_sound : ∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) (fp loc' : ℕ),
    mapBTree b' fp = some loc' →
    loc' < bp.bktCount b' ∧ ¬(b' = holeB ∧ loc' = holeLoc) ∧
    ∃ u' : Fin fl.U,
      fpHash fl.c fl.U fl.N θ_fp
        ⟨fm.bktSalt b', (bkt_meta_bounds b' hb').bktSalt_lt⟩ u' = fp ∧
      fastKeyAt fl bp θ_bkt mem b' loc' = u'.val ∧
      (∀ b₁ loc₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, loc₁) →
        fastKeyAt fl bp θ_bkt mem b₁ loc₁ ≠ u'.val) ∧
      (∀ b₂ loc₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₂, loc₂) →
        fastKeyAt fl bp θ_bkt mem b₂ loc₂ ≠ u'.val)
  /-- Every live non-hole slot `(b', loc')` is indexed in `mapCur`, `mapOld`, or `mapBTree b'`. -/
  complete : ∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) (loc' : ℕ),
    loc' < bp.bktCount b' → ¬(b' = holeB ∧ loc' = holeLoc) →
    ∃ u' : Fin fl.U,
      fastKeyAt fl bp θ_bkt mem b' loc' = u'.val ∧
      (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
        mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
        mapBTree b' (fpHash fl.c fl.U fl.N θ_fp
          ⟨fm.bktSalt b', (bkt_meta_bounds b' hb').bktSalt_lt⟩ u') = some loc')
  /-- Deamortized shadow compaction invariant with effective count `effCnt`. -/
  shadow : ∀ b' < numBucketsWhp fl.N, fm.shadowCode b' ≠ 0 →
    let shPos := fm.shadowCode b' - 1
    let cnt := bp.bktCount b'
    let effCnt := if usePopCnt ∧ b' = holeB then cnt - 1 else cnt
    shPos < cnt ∧ ¬(fm.tryAct = 1 ∧ fm.tryBkt = b') ∧
    4 * fm.shadowIns b' + 5 * (effCnt - shPos) ≤ 20 * slabScale fl.N ^ 12 ∧
    8 * (fm.curIns b' - 6 * slabScale fl.N ^ 12) + (effCnt - shPos) ≤ 4 * slabScale fl.N ^ 12 ∧
    ∃ (slSh : BTreeSlice) (shMap : ℕ → Option ℕ),
      (fl.btL.toSliceRef b' (shadowRoleOf (fm.curRole b'))).MemRep fl.btL.nSlice slSh mem ∧
      ValidWhpSlice fl.N (fm.shadowIns b') slSh shMap ∧
      ∀ fp, shMap fp =
        match mapBTree b' fp with
        | some loc' => if loc' < shPos then some loc' else none
        | none => none
  /-- Candidate salt-search flag stays in `{0, 1}`. -/
  tryAct_le : fm.tryAct ≤ 1
  /-- Active candidate salt-search invariant (`tryAct = 1`) excluding `(holeB, holeLoc)`. -/
  try_ok : fm.tryAct = 1 →
    let bt := fm.tryBkt
    let cnt := bp.bktCount bt
    let effCnt := if usePopCnt ∧ bt = holeB then cnt - 1 else cnt
    fm.subStep < qEpochWhp fl.N / 2 ∧
    ∃ (hb_t : bt < numBucketsWhp fl.N) (hs_t : fm.trySalt < sMaxWhp fl.c fl.N),
      fm.tryPos ≤ cnt ∧ fm.shadowCode bt = 0 ∧
      4 * fm.tryIns + 5 * (effCnt - fm.tryPos) ≤ 20 * slabScale fl.N ^ 12 ∧
      ∃ (slTry : BTreeSlice) (tryMap : ℕ → Option ℕ),
        (fl.btL.toSliceRef bt (tryRoleOf (fm.curRole bt))).MemRep fl.btL.nSlice slTry mem ∧
        ValidWhpSlice fl.N fm.tryIns slTry tryMap ∧
        (∀ fp loc', tryMap fp = some loc' →
          loc' < fm.tryPos ∧ ¬(bt = holeB ∧ loc' = holeLoc) ∧
          ∃ u' : Fin fl.U,
            fastKeyAt fl bp θ_bkt mem bt loc' = u'.val ∧
            mapBTree bt (fpHash fl.c fl.U fl.N θ_fp
              ⟨fm.bktSalt bt, (bkt_meta_bounds bt hb_t).bktSalt_lt⟩ u') = some loc' ∧
            fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u' = fp) ∧
        (∀ loc' < fm.tryPos, ¬(bt = holeB ∧ loc' = holeLoc) → ∀ u' : Fin fl.U,
          fastKeyAt fl bp θ_bkt mem bt loc' = u'.val →
          mapBTree bt (fpHash fl.c fl.U fl.N θ_fp
            ⟨fm.bktSalt bt, (bkt_meta_bounds bt hb_t).bktSalt_lt⟩ u') = some loc' →
          tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u') = some loc')

/-- Existentially packaged 3-tier hole invariant omitting `(holeB, holeLoc)`. -/
@[expose] def TierInvHole (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (mem : ℕ → ℕ)
    (holeB holeLoc : ℕ) (usePopCnt : Bool) : Prop :=
  ∃ (curTr oldTr : BufTrie) (mapCur mapOld : ℕ → Option (ℕ × ℕ))
    (mapBTree : ℕ → ℕ → Option ℕ),
    TierInvHoleWith slackCur fl bp θ_bkt θ_fp mem (extractFastMeta fl mem) holeB holeLoc usePopCnt
      curTr oldTr mapCur mapOld mapBTree

/-- Complete postcondition for unindexing slot `(b, delLoc)` (`fastDeleteFromBTreesProg` and
`fastUnindexAtProg`): preserves `Memory.WellFormed`, `frontier`, `FastLayoutReady`,
`fl.sysL.StateInv`, `extractFastMeta`, epoch headers, hash seeds, `PoolItemsRefines`,
`fl.io.ownedSet`, external memory outside `fl.OwnsFastAddr`, `fastKeyAt`, `BufCur` and `BufOld`
`itemAlloc` / `bufCheckSlot` monotonicity, and establishes `TierInvHole` omitting `(b, delLoc)`. -/
structure FastUnindexOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack b delLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop where
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Runtime layout readiness is preserved. -/
  ready : FastLayoutReady w fl t
  /-- Block-pool and backing `SlotIoLayout` invariant is preserved for unchanged `bp`. -/
  bp_inv : fl.sysL.StateInv bp slack t.mem
  /-- Pure `FastEpochMeta` snapshot is unchanged. -/
  fast_meta : extractFastMeta fl t.mem = extractFastMeta fl s₀.mem
  /-- Immutable epoch capacity word `fl.metaBase` stays `fl.N`. -/
  hdr_N : t.mem fl.metaBase = fl.N
  /-- Epoch fallback-mode word `fl.metaBase + 1` stays `0`. -/
  mode_zero : t.mem (fl.metaBase + 1) = 0
  /-- Bucket Feistel hash seed representation is preserved. -/
  seed_bkt : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem
  /-- Fingerprint hash seed representation is preserved. -/
  seed_fp : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem
  /-- Abstract dictionary refinement is preserved verbatim. -/
  refines : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
    bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io t.mem) s_abs
  /-- Backing `SlotIoLayout` storage `fl.io.ownedSet` is untouched. -/
  io_pres : ∀ a ∈ fl.io.ownedSet, t.mem a = s₀.mem a
  /-- Every allocated cell outside `fl.OwnsFastAddr` is untouched. -/
  outside_pres : ∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a
  /-- Every live bucket slot reconstructs to the same key. -/
  key_eq : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
    fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s₀.mem b' loc'
  /-- `BufCur` preserves `itemAlloc` and never activates or alters a `bufCheckSlot` entry. -/
  cur_slot_mono : ∀ curTr₀ curTr₁,
    (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep curTr₀ s₀.mem →
    (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep curTr₁ t.mem →
    (∀ u, curTr₀.nodeAlloc ≤ u → curTr₀.nodeLeafItem u = 0) →
    (∀ u, curTr₁.nodeAlloc ≤ u → curTr₁.nodeLeafItem u = 0) →
    curTr₁.itemAlloc = curTr₀.itemAlloc ∧
    ∀ id b' loc', bufCheckSlot curTr₁ id = some (b', loc') →
      bufCheckSlot curTr₀ id = some (b', loc')
  /-- `BufOld` preserves `itemAlloc` and never activates or alters a `bufCheckSlot` entry. -/
  old_slot_mono : ∀ oldTr₀ oldTr₁,
    (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr₀ s₀.mem →
    (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr₁ t.mem →
    (∀ u, oldTr₀.nodeAlloc ≤ u → oldTr₀.nodeLeafItem u = 0) →
    (∀ u, oldTr₁.nodeAlloc ≤ u → oldTr₁.nodeLeafItem u = 0) →
    oldTr₁.itemAlloc = oldTr₀.itemAlloc ∧
    ∀ id b' loc', bufCheckSlot oldTr₁ id = some (b', loc') →
      bufCheckSlot oldTr₀ id = some (b', loc')
  /-- Resulting 3-tier hole invariant omitting `(b, delLoc)` (`usePopCnt = false`). -/
  hole : TierInvHole slackCur fl bp θ_bkt θ_fp t.mem b delLoc false

/-! ## Section 2: Shared Buffer, Frame, and `RealizesBounded` Helpers -/

private theorem shadowRoleProg_ft {w r : ℕ} {s : Memory.State} :
    Memory.FramedTriple w s (shadowRoleProg r) 0 ∅ fun res t =>
      res = shadowRoleOf r ∧ t = s := by
  unfold shadowRoleProg shadowRoleOf
  split_ifs <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem realizesBounded_shadowRole :
    RealizesBounded .exact shadowRoleProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w _ _ => 2 < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals fits

private theorem tiers_old_valid {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {m : ℕ → ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hsub : (extractFastMeta fl m).subStep < qEpochWhp fl.N / 2) :
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld ∧
    oldTr.itemAlloc ≤ qEpochWhp fl.N ∧
    oldTr.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N ∧
    (extractFastMeta fl m).drainPos ≤ qEpochWhp fl.N ∧
    (∀ id < min (extractFastMeta fl m).drainPos oldTr.itemAlloc, bufCheckSlot oldTr id = none) ∧
    (∀ rk b' loc', mapOld rk = some (b', loc') →
      mapCur rk = none ∧ b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk ∧
        fastKeyAt fl bp θ_bkt m b' loc' = u'.val) := by
  have hho := htiers.old_half
  dsimp only at hho
  rwa [ite_eq_left hsub] at hho

private theorem tiers_old_clear {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {m : ℕ → ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hsub : ¬((extractFastMeta fl m).subStep < qEpochWhp fl.N / 2)) :
    mapOld = (fun _ => none) ∧ (extractFastMeta fl m).tryAct = 0 ∧ ClearableBufTrie oldTr ∧
    oldTr.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * qEpochWhp fl.N) -
      4 * (cTabWhp fl.c + 2) * ((extractFastMeta fl m).subStep - qEpochWhp fl.N / 2)) := by
  have hho := htiers.old_half
  dsimp only at hho
  rwa [ite_eq_right hsub] at hho

private theorem update_none_some {α β : Type*} [DecidableEq α] {f : α → Option β} {k k' : α}
    {v : β} (h : Function.update f k none k' = some v) : f k' = some v ∧ k' ≠ k := by
  by_cases he : k' = k
  · rw [he, Function.update_self] at h
    cases h
  · exact ⟨(Function.update_of_ne he ..).symm.trans h, he⟩

private theorem update_none_pres_of_hit {α β : Type*} [DecidableEq α] {f : α → Option β}
    {k k' : α} {v v' : β} (hhit : f k = some v) (hne : v' ≠ v) (h : f k' = some v') :
    Function.update f k none k' = some v' := by
  have hk : k' ≠ k := fun he => hne (Option.some.inj ((he ▸ h).symm.trans hhit))
  exact (Function.update_of_ne hk ..).trans h

private theorem runClient_of_load {β : Type} {w c : ℕ} {s : Memory.State} {p : Memory.Prog β}
    {v : β} (h : Memory.FramedTriple w s p c ∅ fun r t => r = v ∧ t = s) :
    ((Memory.spec 0).runClient s p).1 = v ∧ (Memory.spec 0).clientState s p = s :=
  client_of_load_framedTriple h

private theorem fastBufLookup_ft {fl : FastEpochLayout} {w role rk : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrole : role < 2) (hrep : (fl.trieL.toBufRt role).MemRep tr s.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s (fastBufLookupProg ⟨fl.pBase, role, rk⟩) (2 * cTabWhp fl.c + 18) ∅
      fun r t => r = (bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr rk).elim ⟨0, 0, 0⟩
        (fun p => ⟨1, p.1, p.2⟩) ∧ t = s :=
  (fastBufLookupProg_framedTriple (args := ⟨fl.pBase, role, rk⟩) hr rfl hrole hrep hvb).mono
    le_rfl fun _ _ h => ⟨h.2, h.1⟩

private theorem fastBufLookup_client {fl : FastEpochLayout} {w role rk : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State} (hr : FastLayoutReady w fl s)
    (hrole : role < 2) (hrep : (fl.trieL.toBufRt role).MemRep tr s.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    ((Memory.spec 0).runClient s (fastBufLookupProg ⟨fl.pBase, role, rk⟩)).1 =
      (bufLookup (cTabWhp fl.c) (bCharWhp fl.N) tr rk).elim ⟨0, 0, 0⟩ (fun p => ⟨1, p.1, p.2⟩) ∧
    (Memory.spec 0).clientState s (fastBufLookupProg ⟨fl.pBase, role, rk⟩) = s :=
  runClient_of_load (fastBufLookup_ft hr hrole hrep hvb)

private theorem readPacked_shadowCode_eq {fl : FastEpochLayout} {b : ℕ} {mem : ℕ → ℕ}
    (hb : b < numBucketsWhp fl.N) :
    readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
      (16 * b + 15) = (extractFastMeta fl mem).shadowCode b := by
  simp only [extractFastMeta, hb, ↓reduceIte]

private theorem bufCheckSlot_eq_of_memRep {rt : BufRt} {tr₁ tr₂ : BufTrie} {m : ℕ → ℕ}
    (h1 : rt.MemRep tr₁ m) (h2 : rt.MemRep tr₂ m)
    (hz1 : ∀ u, tr₁.nodeAlloc ≤ u → tr₁.nodeLeafItem u = 0)
    (hz2 : ∀ u, tr₂.nodeAlloc ≤ u → tr₂.nodeLeafItem u = 0) (id : ℕ) :
    bufCheckSlot tr₁ id = bufCheckSlot tr₂ id := by
  have hna : tr₁.nodeAlloc = tr₂.nodeAlloc := h1.2.2.1.symm.trans h2.2.2.1
  have hia : tr₁.itemAlloc = tr₂.itemAlloc := h1.2.2.2.1.symm.trans h2.2.2.2.1
  unfold bufCheckSlot
  by_cases hid : id < tr₁.itemAlloc
  · have hid2 : id < tr₂.itemAlloc := hia ▸ hid
    obtain ⟨hl1, hb1, hloc1⟩ := h1.2.2.2.2.2.2.2 id hid
    obtain ⟨hl2, hb2, hloc2⟩ := h2.2.2.2.2.2.2.2 id hid2
    simp only [hid, hid2, ↓reduceIte, ← hl1.symm.trans hl2, ← hb1.symm.trans hb2,
      ← hloc1.symm.trans hloc2]
    by_cases hnd : tr₁.itemLeaf id < tr₁.nodeAlloc
    · obtain ⟨hli1, ha1⟩ := h1.2.2.2.2.2.2.1 _ hnd
      obtain ⟨hli2, ha2⟩ := h2.2.2.2.2.2.2.1 _ (hna ▸ hnd)
      have hli := hli1.symm.trans hli2
      by_cases hnz : tr₁.nodeLeafItem (tr₁.itemLeaf id) = id + 1
      · simp only [hli, (ha1 (by omega)).symm.trans (ha2 (by omega))]
      · have h1f : ¬(tr₁.nodeLeafItem (tr₁.itemLeaf id) = id + 1 ∧
            tr₁.nodeActive (tr₁.itemLeaf id) ≠ 0) := fun h => hnz h.1
        have h2f : ¬(tr₂.nodeLeafItem (tr₁.itemLeaf id) = id + 1 ∧
            tr₂.nodeActive (tr₁.itemLeaf id) ≠ 0) := fun h => hnz (hli.trans h.1)
        simp only [h1f, h2f, ↓reduceIte]
    · have h1f : ¬(tr₁.nodeLeafItem (tr₁.itemLeaf id) = id + 1 ∧
          tr₁.nodeActive (tr₁.itemLeaf id) ≠ 0) :=
        fun h => Nat.succ_ne_zero id (h.1.symm.trans (hz1 _ (Nat.not_lt.mp hnd)))
      have h2f : ¬(tr₂.nodeLeafItem (tr₁.itemLeaf id) = id + 1 ∧
          tr₂.nodeActive (tr₁.itemLeaf id) ≠ 0) :=
        fun h => Nat.succ_ne_zero id (h.1.symm.trans (hz2 _ (hna ▸ Nat.not_lt.mp hnd)))
      simp only [h1f, h2f, ↓reduceIte]
  · have hid2 : ¬id < tr₂.itemAlloc := hia ▸ hid
    simp only [hid, hid2, ↓reduceIte]

private theorem slot_mono_of_memRep {rt : BufRt} {m₀ m₁ : ℕ → ℕ}
    (hpres : ∀ tr, rt.MemRep tr m₀ → rt.MemRep tr m₁) (tr₀ tr₁ : BufTrie)
    (h0 : rt.MemRep tr₀ m₀) (h1 : rt.MemRep tr₁ m₁)
    (hz0 : ∀ u, tr₀.nodeAlloc ≤ u → tr₀.nodeLeafItem u = 0)
    (hz1 : ∀ u, tr₁.nodeAlloc ≤ u → tr₁.nodeLeafItem u = 0) :
    tr₁.itemAlloc = tr₀.itemAlloc ∧
    ∀ id b' loc', bufCheckSlot tr₁ id = some (b', loc') →
      bufCheckSlot tr₀ id = some (b', loc') :=
  have h0' := hpres tr₀ h0
  ⟨h1.2.2.2.1.symm.trans h0'.2.2.2.1, fun id _ _ h =>
    (bufCheckSlot_eq_of_memRep h1 h0' hz1 hz0 id).symm.trans h⟩

private theorem bufDelete_checkSlot_some {cTab bChar rKey id b' loc' : ℕ} {tr : BufTrie}
    (h : bufCheckSlot (bufDelete cTab bChar tr rKey) id = some (b', loc')) :
    bufCheckSlot tr id = some (b', loc') := by
  unfold bufDelete at h
  rcases hwk : bufWalk bChar tr.trieChild rKey cTab 0 0 with _ | leaf
  · rwa [hwk] at h
  · rw [hwk] at h
    dsimp only at h
    by_cases hcond : tr.nodeLeafItem leaf = 0 ∨ tr.nodeActive leaf = 0
    · rwa [ite_eq_left hcond] at h
    · rw [ite_eq_right hcond] at h
      unfold bufCheckSlot at h ⊢
      dsimp only at h ⊢
      split_ifs at h with hid hc
      have hne : tr.itemLeaf id ≠ leaf := fun he => hc.2 (he ▸ Function.update_self ..)
      rwa [ite_eq_left hid,
        ite_eq_left ⟨hc.1, by simpa only [Function.update_of_ne hne] using hc.2⟩]

private theorem slot_mono_of_bufDelete {rt : BufRt} {cTab bChar rKey : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} {m₀ m₁ : ℕ → ℕ}
    (hrep0 : rt.MemRep tr m₀) (hvb : ValidBufTrie cTab bChar tr mapFn)
    (hrk : rKey < 2 ^ (cTab * bChar))
    (hrep1 : rt.MemRep (bufDelete cTab bChar tr rKey) m₁) (tr₀ tr₁ : BufTrie)
    (h0 : rt.MemRep tr₀ m₀) (h1 : rt.MemRep tr₁ m₁)
    (hz0 : ∀ u, tr₀.nodeAlloc ≤ u → tr₀.nodeLeafItem u = 0)
    (hz1 : ∀ u, tr₁.nodeAlloc ≤ u → tr₁.nodeLeafItem u = 0) :
    tr₁.itemAlloc = tr₀.itemAlloc ∧
    ∀ id b' loc', bufCheckSlot tr₁ id = some (b', loc') →
      bufCheckSlot tr₀ id = some (b', loc') := by
  obtain ⟨hvb', -, hia_eq, -, -⟩ := hvb.delete_spec hrk
  refine ⟨(h1.2.2.2.1.symm.trans hrep1.2.2.2.1).trans
      (hia_eq.trans (hrep0.2.2.2.1.symm.trans h0.2.2.2.1)), fun id b' loc' h => ?_⟩
  rw [bufCheckSlot_eq_of_memRep h1 hrep1 hz1 hvb'.bounds.2.1 id] at h
  rw [bufCheckSlot_eq_of_memRep h0 hrep0 hz0 hvb.bounds.2.1 id]
  exact bufDelete_checkSlot_some h

private theorem fastBTreeDelete_step_frame {fl : FastEpochLayout} {w insCount b role fp : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : b < numBucketsWhp fl.N) (hrole : role < 3)
    (hins : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_sl : ValidWhpSlice fl.N insCount sl mapFn) (hfp : fp < 2 ^ fpBitsWhp fl.N) :
    let sl' := btreeDelete (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl fp
    Memory.FramedTriple w s₀ (fastBTreeDeleteProg ⟨fl.pBase, b, role, fp⟩) 289 fl.btL.OwnsAddr
      fun _ t =>
        Memory.Modifies fl.btL.OwnsAddr s₀ t ∧
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice sl' t.mem ∧
        ValidWhpSlice fl.N insCount sl' (Function.update mapFn fp none) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ r' < 3, (b' ≠ b ∨ r' ≠ role) → ∀ sl₂,
          (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem = extractFastMeta fl s₀.mem ∧
        BktSlotsPres fl 5 s₀.mem t.mem := by
  have hft := fastBTreeDeleteProg_framedTriple (args := ⟨fl.pBase, b, role, fp⟩)
    hwf hr rfl hb hrole hins hrep hv_sl hfp
  refine Memory.Triple.mono hft le_rfl fun _ t ⟨hmod, hwt, hfr, hrt, hrep', hvs', hoth, hsl⟩ =>
    ⟨hmod.mono Set.subset_union_right, hmod.mono Set.subset_union_right, hwt, hfr, hrt, hrep', hvs',
      hoth, extractFastMeta_congr_bt hr.1 hrole (hmod.mono Set.subset_union_right)
        fun slot hs _ _ => hsl slot hs, fun slot hs _ => hsl slot hs⟩

private theorem bt_owns_frame_core {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ t : Memory.State}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hmod : Memory.Modifies fl.btL.OwnsAddr s₀ t) (hslots : BktSlotsPres fl 5 s₀.mem t.mem) :
    fl.sysL.StateInv bp slack t.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem ∧
    PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io t.mem) s_abs ∧
    t.mem fl.metaBase = fl.N ∧ t.mem (fl.metaBase + 1) = 0 ∧
    (∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s₀.mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem) ∧
    (∀ a ∈ fl.io.ownedSet, t.mem a = s₀.mem a) ∧
    (∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a) ∧
    (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s₀.mem b' loc') := by
  have hS : ∀ a ∈ fl.btL.OwnsAddr, TrySaltMemBound fl a := fun a ha =>
    shadow_owned_mem_tryBound (b := 0) (shRole := 0) hv (Or.inl ha)
  obtain ⟨_, hsys', hsb', hsf', href', hN', hm1', htr', hkey'⟩ := shadow_frame_preserves hv hS hmod
    hslots hinv.param_table hinv.bp_inv hinv.seed_bkt hinv.seed_fp hinv.refines
  refine ⟨hsys', hsb', hsf', href', hN'.trans hinv.hdr_N, hm1'.trans hinv.mode_zero, htr',
    fun a ha => hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun haS => ?_,
    fun a hfr hnot => hmod.2 a hfr fun haS => hnot ?_, hkey'⟩
  · rcases shadow_owned_mem_bounds (b := 0) (shRole := 0) hv (Or.inl haS) with hbm | hbt
    all_goals exact hv.disj_fast_io a (Or.inr ⟨by wram_omega, by wram_omega⟩) ha
  · rcases shadow_owned_mem_bounds (b := 0) (shRole := 0) hv (Or.inl haS) with hbm | hbt
    all_goals exact Or.inr (Or.inr (Or.inl ⟨by wram_omega, by wram_omega⟩))

private theorem fast_pBase_lt {fl : FastEpochLayout} {w k : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hk : k < 64) : fl.pBase + k < s.frontier :=
  lt_of_lt_of_le (Nat.add_lt_add_left hk fl.pBase) (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2

private theorem fast_pBase_add_fits {fl : FastEpochLayout} {w k : ℕ} {s : Memory.State}
    (hmem : Memory.WellFormed w s) (hr : FastLayoutReady w fl s) (hk : k < 64) :
    Fits w (fl.pBase + k) :=
  hmem.fits_of_lt_frontier (fast_pBase_lt hr hk)

private theorem fastEpoch_u_lt {fl : FastEpochLayout} {w fr uVal : ℕ}
    (hv : fl.Valid w fr) (hu : uVal ≤ fl.U - 1) : uVal < fl.U := by
  have := (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)
  omega

private theorem ins_le_of_work_le {x y s : ℕ} (h : 4 * x + 5 * y ≤ 20 * s) : x ≤ 8 * s := by
  omega

private theorem fast_param_words {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {m : ℕ → ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m s_abs) :
    m (fl.pBase + 11) = numBucketsWhp fl.N ∧ m (fl.pBase + 23) = qEpochWhp fl.N ∧
    m (fl.pBase + 46) = fl.U - 1 :=
  ⟨hinv.param_table 11 (by decide), hinv.param_table 23 (by decide),
    hinv.param_table 46 (by decide)⟩

private theorem fastDelCurShadow_of_tiers {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b fp : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hfp : fp < 2 ^ fpBitsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    Memory.FramedTriple w s₀ (fastDelCurShadowProg ⟨fl.pBase, b, fm.curRole b, fp⟩)
      585 fl.btL.OwnsAddr fun _ t =>
        Memory.Modifies fl.btL.OwnsAddr s₀ t ∧
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        extractFastMeta fl t.mem = fm ∧ BktSlotsPres fl 5 s₀.mem t.mem ∧
        BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
          (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem ∧
        (∃ sl₁, (fl.btL.toSliceRef b (fm.curRole b)).MemRep fl.btL.nSlice sl₁ t.mem ∧
          ValidWhpSlice fl.N (fm.curIns b) sl₁ (Function.update (mapBTree b) fp none)) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ r' < 3,
          (b' ≠ b ∨ (r' ≠ fm.curRole b ∧ r' ≠ shadowRoleOf (fm.curRole b))) → ∀ sl₂,
          (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        (fm.shadowCode b ≠ 0 →
          ∃ (slSh' : BTreeSlice) (shMap' : ℕ → Option ℕ),
            (fl.btL.toSliceRef b (shadowRoleOf (fm.curRole b))).MemRep fl.btL.nSlice slSh' t.mem ∧
            ValidWhpSlice fl.N (fm.shadowIns b) slSh' shMap' ∧
            ∀ fp', shMap' fp' = match Function.update (mapBTree b) fp none fp' with
              | some loc' => if loc' < fm.shadowCode b - 1 then some loc' else none
              | none => none) := by
  have hr := hinv.ready hv rfl
  have hmb := hinv.bkt_meta_bounds b hb
  obtain ⟨sl₀, hrep₀, hvs₀⟩ := (htiers.bt_tier b hb).slice
  unfold fastDelCurShadowProg
  refine Memory.FramedTriple.mono (c := 289 + (7 + (0 + 289))) ?_ (by omega) fun _ _ h => h
  refine Memory.FramedTriple.bind_same (c₂ := 7 + (0 + 289))
    ((fastBTreeDelete_step_frame hwf hr hb hmb.curRole_lt hmb.curIns_le hrep₀ hvs₀ hfp).mono le_rfl
      fun _ s₁ ⟨hmod₁, hwf₁, hfr₁, hr₁, hrep₁, hvs₁, hoth₁, hfm₁, hsl₁⟩ => ?_)
  have h15 := fastReadBktLaneProg_framedTriple hr₁ hb (by decide : 15 < 16)
  have hsr := shadowRoleProg_ft (w := w) (r := (extractFastMeta fl s₀.mem).curRole b) (s := s₁)
  have hsc_eq := (readPacked_shadowCode_eq hb).trans (congrArg (fun fm => fm.shadowCode b) hfm₁)
  framed_triple_step
  rw [hsc_eq]
  by_cases hsc : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0
  · rw [ite_eq_left hsc]
    framed_triple_step
    have hsh := htiers.shadow b hb hsc
    obtain ⟨slSh, shMap, hrepS, hvsS, heqS⟩ := hsh.slice_refines
    have hsne := shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)
    exact (fastBTreeDelete_step_frame hwf₁ hr₁ hb hsne.1 (ins_le_of_work_le hsh.work_le)
      (hoth₁ b hb _ hsne.1 (Or.inr hsne.2) _ hrepS) hvsS hfp).mono le_rfl
      fun _ t ⟨hmod₂, hw, hf, hrt, hrep', hvs', hoth₂, hfm₂, hsl₂⟩ =>
        have hmod := hmod₁.trans hmod₂
        have hsl : BktSlotsPres fl 5 s₀.mem t.mem :=
          fun sl h1 h2 => (hsl₂ sl h1 h2).trans (hsl₁ sl h1 h2)
        ⟨hmod, hw, hf.trans hfr₁, hrt, hfm₂.trans hfm₁, hsl,
          (bt_owns_frame_core hv hinv hmod hsl).2.2.1,
          ⟨_, hoth₂ b hb _ hmb.curRole_lt (Or.inr hsne.2.symm) _ hrep₁, hvs₁⟩,
          fun b' hb' r' hr' hne sl₂ h2 =>
            hoth₂ b' hb' r' hr' (hne.imp id And.right) sl₂
              (hoth₁ b' hb' r' hr' (hne.imp id And.left) sl₂ h2),
          fun _ => ⟨_, Function.update shMap fp none, hrep', hvs', fun fp' => by
            by_cases hfe : fp' = fp
            · simp only [Function.update_apply, hfe, ↓reduceIte]
            · simp only [Function.update_apply, hfe, ↓reduceIte, heqS fp']
              rfl⟩⟩
  · rw [ite_eq_right hsc]
    exact (Memory.FramedTriple.pure ⟨hmod₁, hwf₁, hfr₁, hr₁, hfm₁, hsl₁,
      (bt_owns_frame_core hv hinv hmod₁ hsl₁).2.2.1, ⟨_, hrep₁, hvs₁⟩,
      fun b' hb' r' hr' hne => hoth₁ b' hb' r' hr' (hne.imp id And.left),
      fun h => absurd h hsc⟩).mono (Nat.zero_le _) fun _ _ h => h

private def FastDelCurShadowPre (w : ℕ) : FastBTreeKeyArgs → Memory.State → Prop
  | ⟨pBase, b, role, fp⟩, s =>
    ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (s_abs : Fin fl.U → Option (Fin fl.V)),
      fl.pBase = pBase ∧ fl.Valid w s.frontier ∧
      FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
      b < numBucketsWhp fl.N ∧ role = (extractFastMeta fl s.mem).curRole b ∧
      fp < 2 ^ fpBitsWhp fl.N

private theorem realizesBounded_fastDelCurShadow :
    RealizesBounded .exact fastDelCurShadowProg
      (WordEncoding.encode (α := FastBTreeKeyArgs)) (WordEncoding.encode (α := Unit))
      FastDelCurShadowPre (fun _ _ => 0) := by
  have hbd := realizesBounded_fastBTreeDelete
  have hrl := realizesBounded_fastReadBktLane
  have hsr := realizesBounded_shadowRole
  realize
  all_goals
    rcases d with ⟨pBase, b, role, fp⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hb, rfl, hfp⟩ := h
    have hr := hinv.ready hv rfl
    have hmb := hinv.bkt_meta_bounds b hb
    obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    obtain ⟨sl₀, hrep₀, hvs₀⟩ := (htiers.bt_tier b hb).slice
    first
    | exact ⟨fl, _, sl₀, _, rfl, hr, hb, hmb.curRole_lt, hmb.curIns_le, hrep₀, hvs₀, hfp⟩
    | (obtain ⟨_, _, -, rfl, -, _, -, -, -, hr₁, -, -, hoth₁, hfm₁, -⟩ :=
         (fastBTreeDelete_step_frame hmem hr hb hmb.curRole_lt hmb.curIns_le hrep₀ hvs₀
           hfp).exists_eq
       first
       | exact hr₁.1.fits_of_lt_2048 (by decide)
       | exact ⟨fl, rfl, hr₁⟩
       | (have hl := runClient_of_load
            (fastReadBktLaneProg_framedTriple hr₁ hb (by decide : 15 < 16))
          have hs (s₁) := runClient_of_load
            (shadowRoleProg_ft (w := w) (r := (extractFastMeta fl s.mem).curRole b) (s := s₁))
          simp only [StateTransitionSpec.clientResult, hl.1, hl.2, (hs _).1, (hs _).2] at *
          have hsc : (extractFastMeta fl s.mem).shadowCode b ≠ 0 :=
            (congrArg (fun fm => fm.shadowCode b) hfm₁).symm.trans_ne
              ((readPacked_shadowCode_eq hb).symm.trans_ne (by assumption))
          obtain ⟨slSh, shMap, hrepS, hvsS, -⟩ := (htiers.shadow b hb hsc).slice_refines
          have hsne := shadowRoleOf_lt_and_ne ((extractFastMeta fl s.mem).curRole b)
          exact ⟨fl, _, slSh, shMap, rfl, hr₁, hb, hsne.1,
            ins_le_of_work_le (htiers.shadow b hb hsc).work_le,
            hoth₁ b hb _ hsne.1 (Or.inr hsne.2) _ hrepS, hvsS, hfp⟩))

private def FastDelTryPre (w : ℕ) : FastDelTryArgs → Memory.State → Prop
  | ⟨pBase, b, role, _, uVal⟩, s =>
    ∃ (fl : FastEpochLayout) (θ_fp : FpSeed fl.c fl.U fl.N),
      fl.pBase = pBase ∧ FastLayoutReady w fl s ∧
      BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
        (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s.mem ∧
      b < numBucketsWhp fl.N ∧ role < 3 ∧ uVal < fl.U ∧
      ((extractFastMeta fl s.mem).tryAct = 1 → (extractFastMeta fl s.mem).tryBkt = b →
        ∃ (tryIns : ℕ) (sl : BTreeSlice) (tryMap : ℕ → Option ℕ),
          (extractFastMeta fl s.mem).trySalt < sMaxWhp fl.c fl.N ∧
          tryIns ≤ 8 * slabScale fl.N ^ 12 ∧
          (fl.btL.toSliceRef b (tryRoleOf role)).MemRep fl.btL.nSlice sl s.mem ∧
          ValidWhpSlice fl.N tryIns sl tryMap)

private theorem realizesBounded_fastDelTryStep :
    RealizesBounded .exact fastDelTryStepProg
      (WordEncoding.encode (α := FastDelTryArgs)) (WordEncoding.encode (α := Unit))
      FastDelTryPre (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hfp := realizesBounded_fastFpHash
  have htr := realizesBounded_tryRole
  have hbd := realizesBounded_fastBTreeDelete
  realize
  all_goals
    rcases d with ⟨pBase, b, role, delLoc, uVal⟩
    obtain ⟨fl, θ_fp, rfl, hr, hfp_rep, hb, hrole, hu, htry⟩ := h
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | (have hm (i : ℕ) (hi : i < 18) := runClient_of_load (fastReadMetaProg_framedTriple hr hi)
       simp only [StateTransitionSpec.clientResult, (hm 6 (by decide)).1, (hm 6 (by decide)).2,
         (hm 7 (by decide)).1, (hm 7 (by decide)).2, (hm 8 (by decide)).1, (hm 8 (by decide)).2,
         (hm 9 (by decide)).1, (hm 9 (by decide)).2] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | (obtain ⟨_, sl, tm, hts, hins, hrep, hvs⟩ := htry (by assumption) (by assumption)
          have hfp' := runClient_of_load
            (fastFpHashProg_framedTriple hr hfp_rep ⟨s.mem (fl.metaBase + 8), hts⟩ ⟨_, hu⟩)
          have htr' := runClient_of_load (tryRoleProg_ft (w := w) (r := role) (s := s))
          simp only [hfp'.1, hfp'.2, htr'.1, htr'.2] at *
          exact ⟨fl, _, sl, tm, rfl, hr, hb, (tryRoleOf_lt_and_ne role).1, hins, hrep, hvs,
            fpHash_lt fl.c fl.U fl.N θ_fp ⟨_, hts⟩ ⟨uVal, hu⟩⟩))

/-- Parameter-free `RealizesBounded .exact` certificate for `fastDeleteFromBTreesProg`
(`¬ReadsWidth`, `work = 0`) under `FastEpochInvPre`. -/
theorem realizesBounded_fastDeleteFromBTrees :
    RealizesBounded .exact fastDeleteFromBTreesProg
      (WordEncoding.encode (α := FastUnindexArgs)) (WordEncoding.encode (α := Unit))
      (fun w args s => FastEpochInvPre w args.pBase s) (fun _ _ => 0) := by
  have hrl := realizesBounded_fastReadBktLane
  have hfp := realizesBounded_fastFpHash
  have hcs := realizesBounded_fastDelCurShadow
  have hdt := realizesBounded_fastDelTryStep
  unfold fastDeleteFromBTreesProg
  realize
  all_goals
    rcases d with ⟨pBase, b, delLoc, uVal⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact fast_pBase_add_fits hmem hr (by decide)
    | exact ⟨fl, rfl, hr⟩
    | (simp only [(fast_param_words hinv).1, (fast_param_words hinv).2.2] at *
       have hb : b < numBucketsWhp fl.N := by omega
       have hu : uVal < fl.U := fastEpoch_u_lt hv (by omega)
       have hmb := hinv.bkt_meta_bounds b hb
       have hl (k) (hk : k < 16) := runClient_of_load (fastReadBktLaneProg_framedTriple hr hb hk)
       have hfp' := runClient_of_load
         (fastFpHashProg_framedTriple hr hinv.seed_fp ⟨_, hmb.bktSalt_lt⟩ ⟨uVal, hu⟩)
       obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
       simp only [StateTransitionSpec.clientResult, (hl 5 (by decide)).1, (hl 5 (by decide)).2,
         (hl 12 (by decide)).1, (hl 12 (by decide)).2, readPacked_bktSalt_eq hb,
         readPacked_curRole_eq hb, hfp'.1, hfp'.2] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hb, rfl,
           fpHash_lt _ _ _ _ _ _⟩
       | (obtain ⟨_, _, -, rfl, -, _, -, -, -, hr₂, hfm₂, -, hsf₂, -, hoth₂, -⟩ :=
            (fastDelCurShadow_of_tiers hmem hv hinv htiers hb (fpHash_lt _ _ _ _ _ _)).exists_eq
          refine ⟨fl, θ_fp, rfl, hr₂, hsf₂, hb, hmb.curRole_lt, hu, fun hta htb => ?_⟩
          rw [hfm₂] at hta htb ⊢
          obtain ⟨slT, tMap, hrepT, hvsT, -⟩ := (htiers.try_inv hta).slice_refines
          exact ⟨_, slT, tMap, (htiers.try_inv hta).trySalt_lt,
            ins_le_of_work_le (htiers.try_inv hta).work_le, hoth₂ b hb _ (tryRoleOf_lt_and_ne _).1
              (Or.inr (tryRoleOf_lt_and_ne _).2) _ (htb ▸ hrepT), hvsT⟩))

/-- Parameter-free `RealizesBounded .exact` certificate for `fastUnindexAtProg` (`¬ReadsWidth`,
`work = 0`) under `FastEpochInvPre`. -/
theorem realizesBounded_fastUnindexAt :
    RealizesBounded .exact fastUnindexAtProg
      (WordEncoding.encode (α := FastUnindexArgs)) (WordEncoding.encode (α := Unit))
      (fun w args s => FastEpochInvPre w args.pBase s) (fun _ _ => 0) := by
  have hrk := realizesBounded_fastRKey
  have hrm := realizesBounded_fastReadMeta
  have hbl := realizesBounded_fastBufLookup
  have hbd := realizesBounded_fastBufDelete
  have hdt := realizesBounded_fastDeleteFromBTrees
  unfold fastUnindexAtProg
  realize
  all_goals
    rcases d with ⟨pBase, b, delLoc, uVal⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact fast_pBase_add_fits hmem hr (by decide)
    | exact ⟨fl, rfl, hr⟩
    | (simp only [(fast_param_words hinv).2.2] at *
       have hu : uVal < fl.U := fastEpoch_u_lt hv (by omega)
       obtain ⟨curTr, oldTr, mapCur, mapOld, _, htiers⟩ := hinv.tiers
       have hrk' := runClient_of_load (fastRKeyProg_framedTriple hr hinv.seed_fp ⟨uVal, hu⟩)
       have hm (i : ℕ) (hi : i < 18) := runClient_of_load (fastReadMetaProg_framedTriple hr hi)
       have hlc := fastBufLookup_client (role := s.mem (fl.metaBase + 3))
         (rk := fpReducedKey fl.c fl.U fl.N θ_fp ⟨uVal, hu⟩) hr hinv.role_lt
         htiers.cur_tier.mem_rep htiers.cur_tier.valid
       simp only [StateTransitionSpec.clientResult, hrk'.1, hrk'.2, (hm 3 (by decide)).1,
         (hm 3 (by decide)).2, hlc.2] at *
       first
       | omega
       | exact ⟨fl, rfl, hr⟩
       | exact ⟨fl, curTr, mapCur, rfl, hr, htiers.cur_tier.mem_rep, htiers.cur_tier.valid⟩
       | (simp only [(hm 4 (by decide)).1, (hm 4 (by decide)).2, (fast_param_words hinv).2.1] at *
          first
          | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩
          | (have hho := tiers_old_valid hinv htiers (by assumption)
             have hlo := fastBufLookup_client (role := 1 - s.mem (fl.metaBase + 3))
               (rk := fpReducedKey fl.c fl.U fl.N θ_fp ⟨uVal, hu⟩) hr
               (Nat.lt_of_le_of_lt (Nat.sub_le 1 _) (by decide)) htiers.old_mem_rep hho.1
             simp only [hlo.2] at *
             first
             | exact ⟨fl, oldTr, mapOld, rfl, hr, htiers.old_mem_rep, hho.1⟩
             | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩)))

/-! ## Section 3: Hole-Invariant Builders and `fastDeleteFromBTreesProg_framedTriple` -/

private theorem mapBTree_fpHash_eq {c U N b₁ b₂ : ℕ} {θ_fp : FpSeed c U N} {salt : ℕ → ℕ}
    {h₁ : salt b₁ < sMaxWhp c N} {h₂ : salt b₂ < sMaxWhp c N}
    {mapBTree : ℕ → ℕ → Option ℕ} (he : b₁ = b₂) (u : Fin U) :
    mapBTree b₁ (fpHash c U N θ_fp ⟨salt b₁, h₁⟩ u) =
      mapBTree b₂ (fpHash c U N θ_fp ⟨salt b₂, h₂⟩ u) := by
  subst he
  rfl

private theorem mapBTree_update_pres {c U N b delLoc b' loc' : ℕ} {θ_fp : FpSeed c U N}
    (salt : ℕ → ℕ) {hs : salt b < sMaxWhp c N} {hs' : salt b' < sMaxWhp c N}
    {mapBTree : ℕ → ℕ → Option ℕ} {u u' : Fin U}
    (hmb_u : mapBTree b (fpHash c U N θ_fp ⟨salt b, hs⟩ u) = some delLoc)
    (hne : ¬(b' = b ∧ loc' = delLoc))
    (h : mapBTree b' (fpHash c U N θ_fp ⟨salt b', hs'⟩ u') = some loc') :
    Function.update mapBTree b
      (Function.update (mapBTree b) (fpHash c U N θ_fp ⟨salt b, hs⟩ u) none)
      b' (fpHash c U N θ_fp ⟨salt b', hs'⟩ u') = some loc' := by
  by_cases hbe : b' = b
  · subst hbe
    rw [Function.update_self]
    exact update_none_pres_of_hit hmb_u (fun hle => hne ⟨rfl, hle⟩) h
  · rw [Function.update_of_ne hbe]
    exact h

private theorem subStep_lt_of_mapOld_some {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {m : ℕ → ℕ} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    {rk b' loc' : ℕ} (hm : mapOld rk = some (b', loc')) :
    (extractFastMeta fl m).subStep < qEpochWhp fl.N / 2 := by
  by_contra hn
  rw [(tiers_old_clear hinv htiers hn).1] at hm
  cases hm

private theorem cur_sub_of_unchanged {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {m : ℕ → ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {u : Fin fl.U}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hk_u : fastKeyAt fl bp θ_bkt m b delLoc = u.val)
    (hmc_ne : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some (b, delLoc))
    (rk' b' loc' : ℕ) (hm : mapCur rk' = some (b', loc')) :
    mapCur rk' = some (b', loc') ∧ ¬(b' = b ∧ loc' = delLoc) :=
  ⟨hm, fun ⟨hbe, hle⟩ => by
    subst hbe
    subst hle
    obtain ⟨_, _, u', hrk', hk'⟩ := htiers.cur_tier.sound rk' b' loc' hm
    have hu' : u' = u := Fin.ext (hk'.symm.trans hk_u)
    apply hmc_ne
    rwa [← hu', hrk']⟩

private theorem old_unchanged_of_ne {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {m : ℕ → ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld mapCur' : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {u : Fin fl.U}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hk_u : fastKeyAt fl bp θ_bkt m b delLoc = u.val)
    (hmo_ne : mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some (b, delLoc))
    (hcur_none : ∀ rk', mapCur rk' = none → mapCur' rk' = none) :
    ((extractFastMeta fl m).subStep < qEpochWhp fl.N / 2 →
      ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld ∧
      oldTr.itemAlloc ≤ qEpochWhp fl.N ∧ oldTr.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N ∧
      (∀ id < min (extractFastMeta fl m).drainPos oldTr.itemAlloc, bufCheckSlot oldTr id = none)) ∧
    (¬((extractFastMeta fl m).subStep < qEpochWhp fl.N / 2) →
      mapOld = (fun _ => none) ∧ ClearableBufTrie oldTr ∧
      oldTr.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * qEpochWhp fl.N) -
        4 * (cTabWhp fl.c + 2) * ((extractFastMeta fl m).subStep - qEpochWhp fl.N / 2))) ∧
    (∀ rk' b' loc', mapOld rk' = some (b', loc') →
      mapOld rk' = some (b', loc') ∧ mapCur' rk' = none ∧ ¬(b' = b ∧ loc' = delLoc)) := by
  refine ⟨fun hsub =>
      let h := tiers_old_valid hinv htiers hsub
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩,
    fun hsub =>
      let h := tiers_old_clear hinv htiers hsub
      ⟨h.1, h.2.2.1, h.2.2.2⟩,
    fun rk' b' loc' hm => ?_⟩
  obtain ⟨hcn, _, _, u', hrk', hk'⟩ :=
    (tiers_old_valid hinv htiers
      (subStep_lt_of_mapOld_some hinv htiers hm)).2.2.2.2.2 rk' b' loc' hm
  exact ⟨hm, hcur_none rk' hcn, fun ⟨hbe, hle⟩ => by
    subst hbe
    subst hle
    have hu' : u' = u := Fin.ext (hk'.symm.trans hk_u)
    apply hmo_ne
    rwa [← hu', hrk']⟩

private theorem tierInvHole_of_tier_update {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {m₀ m₁ : ℕ → ℕ} {curTr oldTr curTr' oldTr' : BufTrie}
    {mapCur mapOld mapCur' mapOld' : ℕ → Option (ℕ × ℕ)}
    {mapBTree mapBTree' : ℕ → ℕ → Option ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m₀ s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m₀
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hfm : extractFastMeta fl m₁ = extractFastMeta fl m₀)
    (hkey : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt m₁ b' loc' = fastKeyAt fl bp θ_bkt m₀ b' loc')
    (hcur_rep : (fl.trieL.toBufRt (extractFastMeta fl m₀).curBufRole).MemRep curTr' m₁)
    (hcur_val : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) curTr' mapCur')
    (hcur_ia : curTr'.itemAlloc ≤ (extractFastMeta fl m₀).subStep + slackCur)
    (hcur_na : curTr'.nodeAlloc ≤ 1 + cTabWhp fl.c * curTr'.itemAlloc)
    (hcur_sub : ∀ rk b' loc', mapCur' rk = some (b', loc') →
      mapCur rk = some (b', loc') ∧ ¬(b' = b ∧ loc' = delLoc))
    (hold_rep : (fl.trieL.toBufRt (1 - (extractFastMeta fl m₀).curBufRole)).MemRep oldTr' m₁)
    (hold_val : (extractFastMeta fl m₀).subStep < qEpochWhp fl.N / 2 →
      ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr' mapOld' ∧
      oldTr'.itemAlloc ≤ qEpochWhp fl.N ∧ oldTr'.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N ∧
      (∀ id < min (extractFastMeta fl m₀).drainPos oldTr'.itemAlloc, bufCheckSlot oldTr' id = none))
    (hold_clr : ¬((extractFastMeta fl m₀).subStep < qEpochWhp fl.N / 2) →
      mapOld' = (fun _ => none) ∧ ClearableBufTrie oldTr' ∧
      oldTr'.nodeAlloc ≤ max 1 ((1 + cTabWhp fl.c * qEpochWhp fl.N) -
        4 * (cTabWhp fl.c + 2) * ((extractFastMeta fl m₀).subStep - qEpochWhp fl.N / 2)))
    (hold_sub : ∀ rk b' loc', mapOld' rk = some (b', loc') →
      mapOld rk = some (b', loc') ∧ mapCur' rk = none ∧ ¬(b' = b ∧ loc' = delLoc))
    (hbt_val : ∀ b' < numBucketsWhp fl.N, ∃ sl : BTreeSlice,
      (fl.btL.toSliceRef b' ((extractFastMeta fl m₀).curRole b')).MemRep fl.btL.nSlice sl m₁ ∧
      ValidWhpSlice fl.N ((extractFastMeta fl m₀).curIns b') sl (mapBTree' b'))
    (hbt_sub : ∀ b' < numBucketsWhp fl.N, ∀ fp loc', mapBTree' b' fp = some loc' →
      mapBTree b' fp = some loc' ∧ ¬(b' = b ∧ loc' = delLoc))
    (hcomp : ∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) (loc' : ℕ) (u' : Fin fl.U),
      loc' < bp.bktCount b' → ¬(b' = b ∧ loc' = delLoc) →
      fastKeyAt fl bp θ_bkt m₀ b' loc' = u'.val →
      (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
        mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
        mapBTree b' (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl m₀).bktSalt b', (hinv.bkt_meta_bounds b' hb').bktSalt_lt⟩ u') =
          some loc') →
      mapCur' (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
        mapOld' (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
        mapBTree' b' (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl m₀).bktSalt b', (hinv.bkt_meta_bounds b' hb').bktSalt_lt⟩ u') =
          some loc')
    (hsh : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl m₀).shadowCode b' ≠ 0 →
      let fm := extractFastMeta fl m₀
      ∃ (slSh : BTreeSlice) (shMap : ℕ → Option ℕ),
        (fl.btL.toSliceRef b' (shadowRoleOf (fm.curRole b'))).MemRep fl.btL.nSlice slSh m₁ ∧
        ValidWhpSlice fl.N (fm.shadowIns b') slSh shMap ∧
        ∀ fp, shMap fp = match mapBTree' b' fp with
          | some loc' => if loc' < fm.shadowCode b' - 1 then some loc' else none
          | none => none)
    (htry : ∀ hta : (extractFastMeta fl m₀).tryAct = 1,
      let fm := extractFastMeta fl m₀
      let hti := htiers.try_inv hta
      ∃ (slTry : BTreeSlice) (tryMap : ℕ → Option ℕ),
        (fl.btL.toSliceRef fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))).MemRep fl.btL.nSlice
          slTry m₁ ∧ ValidWhpSlice fl.N fm.tryIns slTry tryMap ∧
        (∀ fp loc', tryMap fp = some loc' →
          loc' < fm.tryPos ∧ ¬(fm.tryBkt = b ∧ loc' = delLoc) ∧
          ∃ u' : Fin fl.U, fastKeyAt fl bp θ_bkt m₀ fm.tryBkt loc' = u'.val ∧
            mapBTree' fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
              ⟨fm.bktSalt fm.tryBkt, (hinv.bkt_meta_bounds _ hti.tryBkt_lt).bktSalt_lt⟩ u') =
              some loc' ∧
            fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hti.trySalt_lt⟩ u' = fp) ∧
        (∀ loc' < fm.tryPos, ¬(fm.tryBkt = b ∧ loc' = delLoc) → ∀ u' : Fin fl.U,
          fastKeyAt fl bp θ_bkt m₀ fm.tryBkt loc' = u'.val →
          mapBTree' fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
            ⟨fm.bktSalt fm.tryBkt, (hinv.bkt_meta_bounds _ hti.tryBkt_lt).bktSalt_lt⟩ u') =
            some loc' →
          tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hti.trySalt_lt⟩ u') = some loc')) :
    TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₁ (extractFastMeta fl m₁) b delLoc false
      curTr' oldTr' mapCur' mapOld' mapBTree' := by
  rw [hfm]
  exact
    { role_lt := hinv.role_lt
      subStep_lt := hinv.subStep_lt
      bkt_meta_bounds := hinv.bkt_meta_bounds
      cur_mem_rep := hcur_rep
      cur_valid := hcur_val
      cur_item_le := hcur_ia
      cur_node_le := hcur_na
      cur_sound := fun rk b' loc' hm =>
        let ⟨hm0, hne⟩ := hcur_sub rk b' loc' hm
        let ⟨hb', hl', u', hrk', hk'⟩ := htiers.cur_tier.sound rk b' loc' hm0
        ⟨hb', hl', hne, u', hrk', (hkey b' hb' loc' hl').trans hk'⟩
      old_mem_rep := hold_rep
      old_valid_half := fun hsub =>
        let hho := tiers_old_valid hinv htiers hsub
        let ⟨hv_o, hia_o, hna_o, hclr_o⟩ := hold_val hsub
        ⟨hv_o, hia_o, hna_o, hho.2.2.2.1, hclr_o, fun rk b' loc' hm =>
          let ⟨hm0, hcn', hne⟩ := hold_sub rk b' loc' hm
          let ⟨_, hb', hl', u', hrk', hk'⟩ := hho.2.2.2.2.2 rk b' loc' hm0
          ⟨hcn', hb', hl', hne, u', hrk', (hkey b' hb' loc' hl').trans hk'⟩⟩
      old_clear_half := fun hsub =>
        let ⟨hmo, hclr, hna⟩ := hold_clr hsub
        ⟨hmo, (tiers_old_clear hinv htiers hsub).2.1, hclr, hna⟩
      bt_valid := hbt_val
      bt_sound := fun b' hb' fp loc' hm => by
        obtain ⟨hm0, hne⟩ := hbt_sub b' hb' fp loc' hm
        obtain ⟨hl', u', hfp', hk', hd1, hd2⟩ := (htiers.bt_tier b' hb').sound fp loc' hm0
        refine ⟨hl', hne, u', hfp', (hkey b' hb' loc' hl').trans hk', fun b₁ l₁ hm₁ he => ?_,
          fun b₂ l₂ hm₂ he => ?_⟩
        · have hm₁₀ := (hcur_sub _ b₁ l₁ hm₁).1
          obtain ⟨hb₁, hl₁, -⟩ := htiers.cur_tier.sound _ b₁ l₁ hm₁₀
          exact hd1 b₁ l₁ hm₁₀ ((hkey b₁ hb₁ l₁ hl₁).symm.trans he)
        · have hm₂₀ := (hold_sub _ b₂ l₂ hm₂).1
          obtain ⟨_, hb₂, hl₂, -⟩ := (tiers_old_valid hinv htiers
            (subStep_lt_of_mapOld_some hinv htiers hm₂₀)).2.2.2.2.2 _ b₂ l₂ hm₂₀
          exact hd2 b₂ l₂ hm₂₀ ((hkey b₂ hb₂ l₂ hl₂).symm.trans he)
      complete := fun b' hb' loc' hl' hne =>
        let ⟨u', hk', ht'⟩ := htiers.complete b' hb' loc' hl'
        ⟨u', (hkey b' hb' loc' hl').trans hk', hcomp b' hb' loc' u' hl' hne hk' ht'⟩
      shadow := fun b' hb' hsc => by
        dsimp only
        simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        have hs := htiers.shadow b' hb' hsc
        exact ⟨hs.shPos_lt, hs.not_try, hs.work_le, hs.cur_excess_le, hsh b' hb' hsc⟩
      tryAct_le := htiers.try_le
      try_ok := fun hta => by
        dsimp only
        simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        have hti := htiers.try_inv hta
        obtain ⟨slT, tMap, hrepT, hvsT, h1, h2⟩ := htry hta
        refine ⟨hti.subStep_lt, hti.tryBkt_lt, hti.trySalt_lt, hti.tryPos_le, hti.shadowCode_zero,
          hti.work_le, slT, tMap, hrepT, hvsT, fun fp loc' hm => ?_,
          fun loc' hlt hne u' hk' hmb' => h2 loc' hlt hne u'
            ((hkey _ hti.tryBkt_lt loc' (hlt.trans_le hti.tryPos_le)).symm.trans hk') hmb'⟩
        obtain ⟨hlt, hne, u', hk', hmb', hf'⟩ := h1 fp loc' hm
        exact ⟨hlt, hne, u', (hkey _ hti.tryBkt_lt loc' (hlt.trans_le hti.tryPos_le)).trans hk',
          hmb', hf'⟩ }

private theorem mapBTree_update_sub {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {m : ℕ → ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {u : Fin fl.U}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hk_u : fastKeyAt fl bp θ_bkt m b delLoc = u.val)
    {b' fp' l' : ℕ}
    (hm : Function.update mapBTree b (Function.update (mapBTree b)
      (fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl m).bktSalt b,
        (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u) none) b' fp' = some l') :
    mapBTree b' fp' = some l' ∧ ¬(b' = b ∧ l' = delLoc) := by
  by_cases hbb : b' = b
  · subst hbb
    rw [Function.update_self] at hm
    obtain ⟨hm0, hne⟩ := update_none_some hm
    refine ⟨hm0, fun ⟨_, hle⟩ => ?_⟩
    subst hle
    obtain ⟨_, u', hf', hk', -⟩ := (htiers.bt_tier b' hb).sound fp' l' hm0
    exact hne (hf'.symm.trans (congrArg _ (Fin.ext (hk'.symm.trans hk_u))))
  · rw [Function.update_of_ne hbb] at hm
    exact ⟨hm, fun h => hbb h.1⟩

private theorem btDelete_try_ok {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {m₀ m₁ : ℕ → ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {u : Fin fl.U}
    {slT' : BTreeSlice} {tMap : ℕ → Option ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m₀ s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m₀
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hk_u : fastKeyAt fl bp θ_bkt m₀ b delLoc = u.val)
    (hmb_u : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl m₀).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u) = some delLoc)
    (hta : (extractFastMeta fl m₀).tryAct = 1)
    (htm1 : ∀ fp loc', tMap fp = some loc' →
      loc' < (extractFastMeta fl m₀).tryPos ∧ ∃ u' : Fin fl.U,
        fastKeyAt fl bp θ_bkt m₀ (extractFastMeta fl m₀).tryBkt loc' = u'.val ∧
        mapBTree (extractFastMeta fl m₀).tryBkt (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl m₀).bktSalt (extractFastMeta fl m₀).tryBkt,
            (hinv.bkt_meta_bounds _ (htiers.try_inv hta).tryBkt_lt).bktSalt_lt⟩ u') = some loc' ∧
        fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl m₀).trySalt, (htiers.try_inv hta).trySalt_lt⟩ u' = fp)
    (htm2 : ∀ loc' < (extractFastMeta fl m₀).tryPos, ∀ u' : Fin fl.U,
      fastKeyAt fl bp θ_bkt m₀ (extractFastMeta fl m₀).tryBkt loc' = u'.val →
      mapBTree (extractFastMeta fl m₀).tryBkt (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl m₀).bktSalt (extractFastMeta fl m₀).tryBkt,
          (hinv.bkt_meta_bounds _ (htiers.try_inv hta).tryBkt_lt).bktSalt_lt⟩ u') = some loc' →
      tMap (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl m₀).trySalt, (htiers.try_inv hta).trySalt_lt⟩ u') = some loc')
    (hrepT' : (fl.btL.toSliceRef (extractFastMeta fl m₀).tryBkt
      (tryRoleOf ((extractFastMeta fl m₀).curRole (extractFastMeta fl m₀).tryBkt))).MemRep
        fl.btL.nSlice slT' m₁)
    (hvsT' : ValidWhpSlice fl.N (extractFastMeta fl m₀).tryIns slT'
      (if (extractFastMeta fl m₀).tryBkt = b ∧ delLoc < (extractFastMeta fl m₀).tryPos then
        Function.update tMap (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl m₀).trySalt, (htiers.try_inv hta).trySalt_lt⟩ u) none
      else tMap)) :
    let fm := extractFastMeta fl m₀
    let hti := htiers.try_inv hta
    let fp_u := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
    let mapBTree' := Function.update mapBTree b (Function.update (mapBTree b) fp_u none)
    ∃ (slTry : BTreeSlice) (tryMap : ℕ → Option ℕ),
      (fl.btL.toSliceRef fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))).MemRep fl.btL.nSlice
        slTry m₁ ∧ ValidWhpSlice fl.N fm.tryIns slTry tryMap ∧
      (∀ fp loc', tryMap fp = some loc' →
        loc' < fm.tryPos ∧ ¬(fm.tryBkt = b ∧ loc' = delLoc) ∧
        ∃ u' : Fin fl.U, fastKeyAt fl bp θ_bkt m₀ fm.tryBkt loc' = u'.val ∧
          mapBTree' fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
            ⟨fm.bktSalt fm.tryBkt, (hinv.bkt_meta_bounds _ hti.tryBkt_lt).bktSalt_lt⟩ u') =
            some loc' ∧
          fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hti.trySalt_lt⟩ u' = fp) ∧
      (∀ loc' < fm.tryPos, ¬(fm.tryBkt = b ∧ loc' = delLoc) → ∀ u' : Fin fl.U,
        fastKeyAt fl bp θ_bkt m₀ fm.tryBkt loc' = u'.val →
        mapBTree' fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
          ⟨fm.bktSalt fm.tryBkt, (hinv.bkt_meta_bounds _ hti.tryBkt_lt).bktSalt_lt⟩ u') =
          some loc' →
        tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hti.trySalt_lt⟩ u') = some loc') := by
  refine ⟨slT', _, hrepT', hvsT', fun fp loc' hm => ?_, fun loc' hlt hne u' hk' hmb' => ?_⟩
  · by_cases hc : (extractFastMeta fl m₀).tryBkt = b ∧ delLoc < (extractFastMeta fl m₀).tryPos
    · obtain ⟨hm0, hnf⟩ := update_none_some (by rwa [ite_eq_left hc] at hm)
      obtain ⟨hlt, u', hk', hmb', hf'⟩ := htm1 fp loc' hm0
      have hne : ¬((extractFastMeta fl m₀).tryBkt = b ∧ loc' = delLoc) := fun ⟨hbe, hle⟩ =>
        hnf (hf'.symm.trans (congrArg _ (Fin.ext ((hbe ▸ hle ▸ hk' :
          fastKeyAt fl bp θ_bkt m₀ b delLoc = u'.val).symm.trans hk_u))))
      exact ⟨hlt, hne, u', hk', mapBTree_update_pres (extractFastMeta fl m₀).bktSalt hmb_u hne hmb',
        hf'⟩
    · obtain ⟨hlt, u', hk', hmb', hf'⟩ := htm1 fp loc' (by rwa [ite_eq_right hc] at hm)
      have hne : ¬((extractFastMeta fl m₀).tryBkt = b ∧ loc' = delLoc) :=
        fun ⟨hbe, hle⟩ => hc ⟨hbe, hle ▸ hlt⟩
      exact ⟨hlt, hne, u', hk', mapBTree_update_pres (extractFastMeta fl m₀).bktSalt hmb_u hne hmb',
        hf'⟩
  · have htu := htm2 loc' hlt u' hk' (mapBTree_update_sub hinv htiers hb hk_u hmb').1
    by_cases hc : (extractFastMeta fl m₀).tryBkt = b ∧ delLoc < (extractFastMeta fl m₀).tryPos
    · rw [ite_eq_left hc]
      exact update_none_pres_of_hit (htm2 delLoc hc.2 u (hc.1.symm ▸ hk_u)
        ((mapBTree_fpHash_eq hc.1 u).trans hmb_u)) (fun hle => hne ⟨hc.1, hle⟩) htu
    · rwa [ite_eq_right hc]

private theorem fastDelTryStep_of_tiers {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ s₂ : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} (u : Fin fl.U)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hk_u : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = u.val)
    (hmb_u : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u) =
      some delLoc)
    (hwf₂ : Memory.WellFormed w s₂) (hr₂ : FastLayoutReady w fl s₂)
    (hsf₂ : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s₂.mem)
    (hfm₁₂ : extractFastMeta fl s₂.mem = extractFastMeta fl s₀.mem)
    (hoth₁₂ : ∀ b' < numBucketsWhp fl.N, ∀ r' < 3,
      (b' ≠ b ∨ (r' ≠ (extractFastMeta fl s₀.mem).curRole b ∧
        r' ≠ shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b))) → ∀ sl₂,
      (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ s₀.mem →
      (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ s₂.mem) :
    let fm := extractFastMeta fl s₀.mem
    let fp_u := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
    let mapBTree' := Function.update mapBTree b (Function.update (mapBTree b) fp_u none)
    Memory.FramedTriple w s₂
      (fastDelTryStepProg ⟨fl.pBase, b, fm.curRole b, delLoc, u.val⟩)
      (309 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) fl.btL.OwnsAddr fun _ t =>
        Memory.Modifies fl.btL.OwnsAddr s₂ t ∧
        Memory.WellFormed w t ∧ t.frontier = s₂.frontier ∧ FastLayoutReady w fl t ∧
        extractFastMeta fl t.mem = fm ∧ BktSlotsPres fl 5 s₂.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ r' < 3, (b' ≠ b ∨ r' ≠ tryRoleOf (fm.curRole b)) → ∀ sl₂,
          (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ s₂.mem →
          (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        (∀ hta : fm.tryAct = 1,
          let hti := htiers.try_inv hta
          ∃ (slTry : BTreeSlice) (tryMap : ℕ → Option ℕ),
            (fl.btL.toSliceRef fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))).MemRep fl.btL.nSlice
              slTry t.mem ∧ ValidWhpSlice fl.N fm.tryIns slTry tryMap ∧
            (∀ fp loc', tryMap fp = some loc' →
              loc' < fm.tryPos ∧ ¬(fm.tryBkt = b ∧ loc' = delLoc) ∧
              ∃ u' : Fin fl.U, fastKeyAt fl bp θ_bkt s₀.mem fm.tryBkt loc' = u'.val ∧
                mapBTree' fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
                  ⟨fm.bktSalt fm.tryBkt, (hinv.bkt_meta_bounds _ hti.tryBkt_lt).bktSalt_lt⟩ u') =
                  some loc' ∧
                fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hti.trySalt_lt⟩ u' = fp) ∧
            (∀ loc' < fm.tryPos, ¬(fm.tryBkt = b ∧ loc' = delLoc) → ∀ u' : Fin fl.U,
              fastKeyAt fl bp θ_bkt s₀.mem fm.tryBkt loc' = u'.val →
              mapBTree' fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
                ⟨fm.bktSalt fm.tryBkt, (hinv.bkt_meta_bounds _ hti.tryBkt_lt).bktSalt_lt⟩ u') =
                some loc' →
              tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hti.trySalt_lt⟩ u') =
                some loc')) := by
  have hm (i) (hi : i < 18) {v : ℕ} (h : s₂.mem (fl.metaBase + i) = v) :=
    h ▸ fastReadMetaProg_framedTriple hr₂ hi
  have hm6 := hm 6 (by decide) (congrArg FastEpochMeta.tryAct hfm₁₂)
  have hm7 := hm 7 (by decide) (congrArg FastEpochMeta.tryBkt hfm₁₂)
  have hm9 := hm 9 (by decide) (congrArg FastEpochMeta.tryPos hfm₁₂)
  have hm8 := hm 8 (by decide) (congrArg FastEpochMeta.trySalt hfm₁₂)
  have htr := tryRoleProg_ft (w := w) (r := (extractFastMeta fl s₀.mem).curRole b) (s := s₂)
  unfold fastDelTryStepProg
  refine Memory.FramedTriple.mono (c := 2 + (2 + (2 + (2 + ((12 + 2 * dTabWhp fl.c *
      (cTabWhp fl.c + 2)) + (0 + 289)))))) ?_ (by omega) fun _ _ => id
  iterate 3 framed_triple_step
  dsimp only
  by_cases hc : (extractFastMeta fl s₀.mem).tryAct = 1 ∧
      (extractFastMeta fl s₀.mem).tryBkt = b ∧ delLoc < (extractFastMeta fl s₀.mem).tryPos
  · rw [ite_eq_left hc]
    obtain ⟨slT, tMap, hrepT, hvsT, htm1, htm2⟩ := (htiers.try_inv hc.1).slice_refines
    have hfp := fastFpHashProg_framedTriple hr₂ hsf₂ ⟨_, (htiers.try_inv hc.1).trySalt_lt⟩ u
    iterate 3 framed_triple_step
    exact (fastBTreeDelete_step_frame hwf₂ hr₂ hb (tryRoleOf_lt_and_ne _).1
      (ins_le_of_work_le (htiers.try_inv hc.1).work_le) (hoth₁₂ b hb _ (tryRoleOf_lt_and_ne _).1
      (Or.inr (tryRoleOf_lt_and_ne _).2) _ (hc.2.1 ▸ hrepT)) hvsT (fpHash_lt _ _ _ _ _ _)).mono
      le_rfl fun _ _ ⟨hmod, hw, hf, hrt, hrep', hvs', hoth, hfm, hsl⟩ =>
      ⟨hmod, hw, hf, hrt, hfm.trans hfm₁₂, hsl, hoth, fun _ => btDelete_try_ok hinv htiers hb hk_u
        hmb_u hc.1 htm1 htm2 (by rwa [hc.2.1]) (by rwa [ite_eq_left hc.2])⟩
  · rw [ite_eq_right hc]
    exact (Memory.FramedTriple.pure ⟨⟨le_rfl, fun _ _ _ => rfl⟩, hwf₂, rfl, hr₂, hfm₁₂,
      fun _ _ _ => rfl, fun _ _ _ _ _ _ h => h, fun hta =>
      let ⟨_, _, hrepT, hvsT, htm1, htm2⟩ := (htiers.try_inv hta).slice_refines
      btDelete_try_ok hinv htiers hb hk_u hmb_u hta htm1 htm2
        (hoth₁₂ _ (htiers.try_inv hta).tryBkt_lt _ (tryRoleOf_lt_and_ne _).1 (if htb : _ = b then
          Or.inr (htb.symm ▸ (tryRoleOf_lt_and_ne _).2) else Or.inl htb) _ hrepT)
        (by rwa [ite_eq_right (fun h => hc ⟨hta, h⟩)])⟩).mono (Nat.zero_le _) fun _ _ => id

/-- `Memory.FramedTriple` specification for `fastDeleteFromBTreesProg`
(`cost ≤ 922 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)`, `S = fl.btL.OwnsAddr`) when `(b, delLoc)` is
absent from `BufCur` and (during the drain half) from `BufOld`. -/
theorem fastDeleteFromBTreesProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (u : Fin fl.U) (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hdel : delLoc < bp.bktCount b)
    (hk_u : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = u.val)
    (hcur_ne : ∀ curTr mapCur,
      (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep curTr s₀.mem →
      ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) curTr mapCur →
      mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some (b, delLoc))
    (hold_ne : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2 →
      ∀ oldTr mapOld,
        (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr s₀.mem →
        ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld →
        mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some (b, delLoc)) :
    Memory.FramedTriple w s₀ (fastDeleteFromBTreesProg ⟨fl.pBase, b, delLoc, u.val⟩)
      (922 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)) fl.btL.OwnsAddr fun _ t =>
        FastUnindexOut slackCur fl bp w slack b delLoc θ_bkt θ_fp s_abs s₀ t := by
  have hr := hinv.ready hv rfl
  set fm := extractFastMeta fl s₀.mem
  have hmb := hinv.bkt_meta_bounds b hb
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
  have hmc_ne := hcur_ne curTr mapCur htiers.cur_tier.mem_rep htiers.cur_tier.valid
  have hmo_ne : mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some (b, delLoc) := fun hm =>
    have hs := subStep_lt_of_mapOld_some hinv htiers hm
    hold_ne hs oldTr mapOld htiers.old_mem_rep (tiers_old_valid hinv htiers hs).1 hm
  set fp_u := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, hmb.bktSalt_lt⟩ u
  have hmb_u : mapBTree b fp_u = some delLoc :=
    let ⟨_, hk₀, ht⟩ := htiers.complete b hb delLoc hdel
    (Fin.ext (hk₀.symm.trans hk_u) ▸ ht).elim (absurd · hmc_ne) (·.elim (absurd · hmo_ne) id)
  unfold fastDeleteFromBTreesProg
  refine Memory.FramedTriple.mono (c := (7 + (7 + ((12 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) +
    (585 + (309 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)))))) + 1 + 1) ?_
    (by rw [← show 2 * dTabWhp fl.c + 2 * dTabWhp fl.c = 4 * dTabWhp fl.c by omega, Nat.add_mul]
        omega) fun _ _ => id
  refine .read_bind (fast_pBase_lt hr (by decide)) (.read_bind (fast_pBase_lt hr (by decide)) ?_)
  dsimp only
  rw [(fast_param_words hinv).1, (fast_param_words hinv).2.2,
    ite_eq_left ⟨hb, Nat.le_sub_one_of_lt u.isLt⟩]
  refine (readPacked_bktSalt_eq hb ▸ fastReadBktLaneProg_framedTriple hr hb (by decide)).call_eq
    (Set.empty_subset _) ((readPacked_curRole_eq hb ▸ fastReadBktLaneProg_framedTriple hr hb
      (by decide)).call_eq (Set.empty_subset _) ((fastFpHashProg_framedTriple hr hinv.seed_fp
        ⟨fm.bktSalt b, hmb.bktSalt_lt⟩ u).call_eq (Set.empty_subset _) ?_))
  refine Memory.FramedTriple.bind_same (c₂ := 309 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))
    ((fastDelCurShadow_of_tiers hwf hv hinv htiers hb (fpHash_lt _ _ _ _ _ _)).mono le_rfl
      fun _ s₂ ⟨hmod₂, hwf₂, hfr₂, hr₂, hfm₂, hsl₂, hsf₂, ⟨sl₁, hrep₁, hvs₁⟩, hoth₂, hsh₂⟩ =>
    (fastDelTryStep_of_tiers u hinv htiers hb hk_u hmb_u hwf₂ hr₂ hsf₂ hfm₂ hoth₂).mono le_rfl
      fun _ s₃ ⟨hmod₃, hwf₃, hfr₃, hr₃, hfm_tot, hsl₃, hoth₃, htry₃⟩ => ?_)
  obtain ⟨hsys₃, hsb₃, hsf₃, href₃, hN₃, hm1₃, htr₃, hio₃, hout₃, hkey₃⟩ := bt_owns_frame_core hv
    hinv (hmod₂.trans hmod₃) fun sl h1 h2 => (hsl₃ sl h1 h2).trans (hsl₂ sl h1 h2)
  obtain ⟨hov, hoc, hos⟩ := old_unchanged_of_ne hinv htiers hk_u hmo_ne fun _ => id
  have hoth_ne {b'} (hb') (hbb : b' ≠ b) {r} (hr') {sl} (h) :=
    hoth₃ b' hb' r hr' (Or.inl hbb) sl (hoth₂ b' hb' r hr' (Or.inl hbb) sl h)
  exact ⟨hwf₃, hfr₃.trans hfr₂, hr₃, hsys₃, hfm_tot, hN₃, hm1₃, hsb₃, hsf₃, href₃, hio₃, hout₃,
    hkey₃, slot_mono_of_memRep (htr₃ _), slot_mono_of_memRep (htr₃ _), curTr, oldTr, mapCur, mapOld,
    Function.update mapBTree b (Function.update (mapBTree b) fp_u none), tierInvHole_of_tier_update
      hinv htiers hfm_tot hkey₃ (htr₃ _ _ htiers.cur_tier.mem_rep) htiers.cur_tier.valid
      htiers.cur_item_le htiers.cur_node_le (cur_sub_of_unchanged hinv htiers hk_u hmc_ne)
      (htr₃ _ _ htiers.old_mem_rep) hov hoc hos (fun b' hb' => if hbb : b' = b then by
        subst b'
        exact ⟨sl₁, hoth₃ b hb _ hmb.curRole_lt (Or.inr (tryRoleOf_lt_and_ne _).2.1.symm) _ hrep₁,
          by simpa only [Function.update_self] using hvs₁⟩ else
        let ⟨sl', hr', hv'⟩ := (htiers.bt_tier b' hb').slice
        ⟨sl', hoth_ne hb' hbb (hinv.bkt_meta_bounds b' hb').curRole_lt hr',
          by simpa only [Function.update_of_ne hbb] using hv'⟩)
      (fun _ _ _ _ => mapBTree_update_sub hinv htiers hb hk_u) (fun _ _ _ _ _ hne _ ht =>
        ht.imp id fun h => h.imp id (mapBTree_update_pres fm.bktSalt hmb_u hne))
      (fun b' hb' hsc => if hbb : b' = b then by
        subst b'
        obtain ⟨slS', shM', hrS', hvS', heq⟩ := hsh₂ hsc
        exact ⟨slS', shM', hoth₃ b hb _ (shadowRoleOf_lt_and_ne _).1
          (Or.inr (tryRoleOf_lt_and_ne _).2.2.symm) _ hrS', hvS',
          fun fp' => by simpa only [Function.update_self] using heq fp'⟩ else
        let ⟨slS, shM, hrS, hvS, heq⟩ := (htiers.shadow b' hb' hsc).slice_refines
        ⟨slS, shM, hoth_ne hb' hbb (shadowRoleOf_lt_and_ne (fm.curRole b')).1 hrS, hvS,
          fun fp' => by
            rw [Function.update_of_ne hbb, heq fp']
            cases mapBTree b' fp' <;> rfl⟩) htry₃⟩

/-! ## Section 4: `BufTrie` Delete Frame and `fastUnindexAtProg_framedTriple` -/

private theorem fastBufDelete_frame {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack role rk : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs) (hrole : role < 2)
    (hrep : (fl.trieL.toBufRt role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn) :
    Memory.FramedTriple w s₀ (fastBufDeleteProg ⟨fl.pBase, role, rk⟩) (2 * cTabWhp fl.c + 18)
      (fastUnindexFrame fl) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (fl.trieL.toBufRt role).MemRep (bufDelete (cTabWhp fl.c) (bCharWhp fl.N) tr rk) t.mem ∧
        fl.sysL.StateInv bp slack t.mem ∧
        extractFastMeta fl t.mem = extractFastMeta fl s₀.mem ∧
        t.mem fl.metaBase = fl.N ∧ t.mem (fl.metaBase + 1) = 0 ∧
        BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
          (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem ∧
        BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
          (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem ∧
        PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
          bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io t.mem) s_abs ∧
        (∀ b' < numBucketsWhp fl.N, ∀ r < 3, ∀ sl,
          (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl s₀.mem →
          (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl t.mem) ∧
        (∀ tr', (fl.trieL.toBufRt (1 - role)).MemRep tr' s₀.mem →
          (fl.trieL.toBufRt (1 - role)).MemRep tr' t.mem) ∧
        (∀ a ∈ fl.io.ownedSet, t.mem a = s₀.mem a) ∧
        (∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
          fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s₀.mem b' loc') := by
  have hw_pos : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hmf := offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv.thresh_le ▸ hv.meta_frontier
  have hsub : (fl.trieL.toBufRt role).metaSet ⊆ fastUnindexFrame fl :=
    (by omega : role = 0 ∨ role = 1).elim (fun h => h ▸ Set.subset_union_of_subset_left
      Set.subset_union_right _) (fun h => h ▸ Set.subset_union_right)
  refine Memory.Triple.mono (fastBufDeleteProg_framedTriple (args := ⟨fl.pBase, role, rk⟩) hwf
    (hinv.ready hv rfl) rfl hrole hrep hvb) le_rfl fun _ t ⟨hm, hwt, ft, hrt, hrep'⟩ => ?_
  have hlow (a : ℕ) (h1 : fl.metaBase ≤ a) (h2 : a < fl.metaBase + 32) : t.mem a = s₀.mem a :=
    hm.2 a (by wram_omega) fun ha => by
      rcases fl.trie_owned_bounds role a (Or.inl (Or.inr ha)) with h | h <;>
        first | omega | wram_omega
  have hmid (a : ℕ) (h1 : fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a)
      (h2 : a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0) : t.mem a = s₀.mem a :=
    hm.2 a (by wram_omega) fun ha => by
      rcases fl.trie_owned_bounds role a (Or.inl (Or.inr ha)) with h | h <;>
        first | omega | wram_omega
  have hio (a : ℕ) (ha : a ∈ fl.io.ownedSet) : t.mem a = s₀.mem a :=
    hm.2 a (hv.io_frontier.mem_owned_lt ha) fun ht =>
      (fl.trie_owned_bounds role a (Or.inl (Or.inr ht))).elim
        (fun h => hv.disj_fast_io a (Or.inr ⟨h.1, by wram_omega⟩) ha)
        (fun h => hv.disj_fast_io a (Or.inr ⟨by wram_omega, h.2⟩) ha)
  have hout (a : ℕ) (ha : a < s₀.frontier) (hnot : ¬fl.OwnsFastAddr a) : t.mem a = s₀.mem a :=
    hm.2 a ha fun ht => hnot (fl.trie_owns role a (Or.inl (Or.inr ht)))
  have hbp : BlockPoolRep fl.mp bp t.mem :=
    BlockPoolRep.congr_mem hv.mp_valid hinv.bp_inv.2.1.core hinv.bp_inv.1 fun a ha =>
      (hv.mp_footprint_bounds ha).elim (fun h => hlow a (by omega) (by omega))
        (fun h => hmid a h.1 (by wram_omega))
  obtain ⟨hN', hsb', hsf', hsys', -, href'⟩ := FastEpochInvGen.fixed_pool_core hv hinv hbp hio hout
  have hdisj := EpochTrieLayout.toBufRt_disjoint hv.trie_valid (r₁ := role) (r₂ := 1 - role)
    hrole (by omega) (by omega)
  refine ⟨hm.mono hsub, hwt, ft, hrt, hrep', hsys', ?_, hN',
    (hlow _ (by omega) (by omega)).trans hinv.mode_zero, hsb', hsf', href',
    fun b' hb' r hr' sl hsr => fl.btL.memRep_congr_owned (hv.w_eq ▸ hv.bt_valid) hb' hr'
      (fun a ha => by
        rcases shadow_owned_mem_bounds (b := 0) (shRole := 0) hv (Or.inl ha) with h | h <;>
          exact hmid a (by wram_omega) (by wram_omega)) hsr,
    fun tr' htr' => BufRt.MemRep.congr (by
        dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
        exact hw_pos)
      (fun a ha => hm.2 a (((hv.trie_valid_w (1 - role)).owned_lt_end a ha).trans_le
        (trie_inFrontier hv (1 - role)))
        fun ht => Set.disjoint_right.mp hdisj ha (Or.inl (Or.inr ht))) htr',
    hio, hout, fun b' hb' loc' hl' => fastKeyAt_eq_of_fixed_pool hv hinv.bp_inv hio hb' hl'⟩
  unfold extractFastMeta
  congr 1
  any_goals exact hlow _ (by omega) (by omega)
  all_goals
    funext b'
    split_ifs with hb'
    · exact readPacked_congr (N := 16 * numBucketsWhp fl.N) hw_pos
        (fun a ⟨h1, h2⟩ => hmid a h1 (by wram_omega)) (by omega)
    · rfl

private theorem tierInvHole_btPres {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {m₀ m₁ : ℕ → ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {u : Fin fl.U}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp m₀ s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp m₀
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hk_u : fastKeyAt fl bp θ_bkt m₀ b delLoc = u.val)
    (hhit : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b, delLoc) ∨
      mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b, delLoc))
    (hbt_pres : ∀ b' < numBucketsWhp fl.N, ∀ r < 3, ∀ sl,
      (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl m₀ →
      (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl m₁) :
    (∀ b' < numBucketsWhp fl.N, ∃ sl : BTreeSlice,
      (fl.btL.toSliceRef b' ((extractFastMeta fl m₀).curRole b')).MemRep fl.btL.nSlice sl m₁ ∧
      ValidWhpSlice fl.N ((extractFastMeta fl m₀).curIns b') sl (mapBTree b')) ∧
    (∀ b' < numBucketsWhp fl.N, ∀ fp loc', mapBTree b' fp = some loc' →
      mapBTree b' fp = some loc' ∧ ¬(b' = b ∧ loc' = delLoc)) ∧
    (∀ b' < numBucketsWhp fl.N, (extractFastMeta fl m₀).shadowCode b' ≠ 0 →
      let fm := extractFastMeta fl m₀
      ∃ (slSh : BTreeSlice) (shMap : ℕ → Option ℕ),
        (fl.btL.toSliceRef b' (shadowRoleOf (fm.curRole b'))).MemRep fl.btL.nSlice slSh m₁ ∧
        ValidWhpSlice fl.N (fm.shadowIns b') slSh shMap ∧
        ∀ fp, shMap fp = match mapBTree b' fp with
          | some loc' => if loc' < fm.shadowCode b' - 1 then some loc' else none
          | none => none) ∧
    (∀ hta : (extractFastMeta fl m₀).tryAct = 1,
      let fm := extractFastMeta fl m₀
      let hti := htiers.try_inv hta
      ∃ (slTry : BTreeSlice) (tryMap : ℕ → Option ℕ),
        (fl.btL.toSliceRef fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))).MemRep fl.btL.nSlice
          slTry m₁ ∧ ValidWhpSlice fl.N fm.tryIns slTry tryMap ∧
        (∀ fp loc', tryMap fp = some loc' →
          loc' < fm.tryPos ∧ ¬(fm.tryBkt = b ∧ loc' = delLoc) ∧
          ∃ u' : Fin fl.U, fastKeyAt fl bp θ_bkt m₀ fm.tryBkt loc' = u'.val ∧
            mapBTree fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
              ⟨fm.bktSalt fm.tryBkt, (hinv.bkt_meta_bounds _ hti.tryBkt_lt).bktSalt_lt⟩ u') =
              some loc' ∧
            fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hti.trySalt_lt⟩ u' = fp) ∧
        (∀ loc' < fm.tryPos, ¬(fm.tryBkt = b ∧ loc' = delLoc) → ∀ u' : Fin fl.U,
          fastKeyAt fl bp θ_bkt m₀ fm.tryBkt loc' = u'.val →
          mapBTree fm.tryBkt (fpHash fl.c fl.U fl.N θ_fp
            ⟨fm.bktSalt fm.tryBkt, (hinv.bkt_meta_bounds _ hti.tryBkt_lt).bktSalt_lt⟩ u') =
            some loc' →
          tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hti.trySalt_lt⟩ u') = some loc')) := by
  have hbt_ne : ∀ b' < numBucketsWhp fl.N, ∀ fp l',
      mapBTree b' fp = some l' → ¬(b' = b ∧ l' = delLoc) := fun b' hb' fp l' hm ⟨hbe, hle⟩ => by
    subst hbe
    subst hle
    obtain ⟨_, u', _, hk', hd1, hd2⟩ := (htiers.bt_tier b' hb').sound fp l' hm
    have hu' : u' = u := Fin.ext (hk'.symm.trans hk_u)
    exact hhit.elim (fun h => hd1 b' l' (hu' ▸ h) (hu' ▸ hk_u))
      fun h => hd2 b' l' (hu' ▸ h) (hu' ▸ hk_u)
  exact ⟨fun b' hb' => let ⟨sl, hr, hv⟩ := (htiers.bt_tier b' hb').slice
      ⟨sl, hbt_pres b' hb' _ (hinv.bkt_meta_bounds b' hb').curRole_lt sl hr, hv⟩,
    fun b' hb' fp l' hm => ⟨hm, hbt_ne b' hb' fp l' hm⟩,
    fun b' hb' hsc => let ⟨sl, sm, hr, hv, heq⟩ := (htiers.shadow b' hb' hsc).slice_refines
      ⟨sl, sm, hbt_pres b' hb' _ (shadowRoleOf_lt_and_ne _).1 sl hr, hv, heq⟩,
    fun hta => by
      have hti := htiers.try_inv hta
      obtain ⟨sl, tm, hr, hv, h1, h2⟩ := hti.slice_refines
      exact ⟨sl, tm, hbt_pres _ hti.tryBkt_lt _ (tryRoleOf_lt_and_ne _).1 sl hr, hv,
        fun fp l' hm => let ⟨hlt, u', hk', hmb', hf'⟩ := h1 fp l' hm
          ⟨hlt, hbt_ne _ hti.tryBkt_lt _ l' hmb', u', hk', hmb', hf'⟩,
        fun l' hlt _ u' hk' hmb' => h2 l' hlt u' hk' hmb'⟩⟩

private theorem map_eq_of_memRep_valid {fl : FastEpochLayout} {w role rk : ℕ}
    {tr₁ tr₂ : BufTrie} {map₁ map₂ : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hrole : role < 2) (hrk : rk < 2 ^ (cTabWhp fl.c * bCharWhp fl.N))
    (h1 : (fl.trieL.toBufRt role).MemRep tr₁ s.mem)
    (h2 : (fl.trieL.toBufRt role).MemRep tr₂ s.mem)
    (hv1 : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr₁ map₁)
    (hv2 : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr₂ map₂) :
    map₁ rk = map₂ rk := by
  have heq := (fastBufLookup_client (rk := rk) hr hrole h1 hv1).1.symm.trans
    (fastBufLookup_client (rk := rk) hr hrole h2 hv2).1
  rw [hv1.lookup_eq hrk, hv2.lookup_eq hrk] at heq
  rcases h1m : map₁ rk with _ | ⟨b₁, l₁⟩ <;> rcases h2m : map₂ rk with _ | ⟨b₂, l₂⟩ <;>
    simp only [h1m, h2m, Option.elim_none, Option.elim_some, FastBufLookupResult.mk.injEq] at heq
  all_goals first
    | rfl | exact absurd heq.1 (by decide) | exact congrArg some (Prod.ext heq.2.1 heq.2.2)

private theorem bufLookup_elim_ne_hit {o : Option (ℕ × ℕ)} {b loc : ℕ}
    (hne : o ≠ some (b, loc)) :
    ¬((o.elim (⟨0, 0, 0⟩ : FastBufLookupResult) fun p => ⟨1, p.1, p.2⟩).hit = 1 ∧
      (o.elim (⟨0, 0, 0⟩ : FastBufLookupResult) fun p => ⟨1, p.1, p.2⟩).b = b ∧
      (o.elim (⟨0, 0, 0⟩ : FastBufLookupResult) fun p => ⟨1, p.1, p.2⟩).loc = loc) := by
  rcases o with _ | ⟨b₁, l₁⟩
  · exact fun h => Nat.zero_ne_one h.1
  · rintro ⟨-, h1, h2⟩
    exact hne (congrArg some (Prod.ext h1 h2))

private theorem buf_update_none_sub {fl : FastEpochLayout} {bp : BlockPoolState} {b delLoc : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {m : ℕ → ℕ}
    {mapFn : ℕ → Option (ℕ × ℕ)} {u : Fin fl.U}
    (hk_u : fastKeyAt fl bp θ_bkt m b delLoc = u.val)
    (hsound : ∀ rk b' l', mapFn rk = some (b', l') →
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk ∧
        fastKeyAt fl bp θ_bkt m b' l' = u'.val)
    {rk' b' l' : ℕ}
    (hm : Function.update mapFn (fpReducedKey fl.c fl.U fl.N θ_fp u) none rk' = some (b', l')) :
    mapFn rk' = some (b', l') ∧ ¬(b' = b ∧ l' = delLoc) := by
  obtain ⟨hm0, hne⟩ := update_none_some hm
  refine ⟨hm0, fun ⟨hbe, hle⟩ => ?_⟩
  subst hbe
  subst hle
  obtain ⟨u', hrk', hk'⟩ := hsound rk' b' l' hm0
  exact hne (hrk'.symm.trans (congrArg _ (Fin.ext (hk'.symm.trans hk_u))))

private theorem unindex_cur_branch {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} (u : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hk_u : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = u.val)
    (hcur_hit : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b, delLoc)) :
    Memory.FramedTriple w s₀
      (fastBufDeleteProg ⟨fl.pBase, (extractFastMeta fl s₀.mem).curBufRole,
        fpReducedKey fl.c fl.U fl.N θ_fp u⟩)
      (2 * cTabWhp fl.c + 18) (fastUnindexFrame fl) fun _ t =>
        FastUnindexOut slackCur fl bp w slack b delLoc θ_bkt θ_fp s_abs s₀ t := by
  have hrk_lt := fpReducedKey_lt fl.c fl.U fl.N θ_fp u
  refine (fastBufDelete_frame hwf hv hinv hinv.role_lt htiers.cur_tier.mem_rep
    htiers.cur_tier.valid).mono le_rfl fun _ t ⟨hwt, ft, hrt, hrep', hsys', hfm', hN', hm1', hsb',
      hsf', href', hbt', hto', hio', hout', hkey'⟩ => ?_
  obtain ⟨hvc', hna', hia', -⟩ := htiers.cur_tier.valid.delete_spec hrk_lt
  obtain ⟨hbv, hbs, hsh, htr⟩ := tierInvHole_btPres hinv htiers hk_u (Or.inl hcur_hit) hbt'
  obtain ⟨hov, hoc, hos⟩ := old_unchanged_of_ne
    (mapCur' := Function.update mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) none) hinv htiers hk_u
    (fun hm => Option.some_ne_none _ (hcur_hit.symm.trans ((tiers_old_valid hinv htiers
      (subStep_lt_of_mapOld_some hinv htiers hm)).2.2.2.2.2 _ b delLoc hm).1))
    (fun rk' hcn => by by_cases he : rk' = fpReducedKey fl.c fl.U fl.N θ_fp u <;>
      simp only [Function.update_apply, he, ↓reduceIte, hcn])
  exact ⟨hwt, ft, hrt, hsys', hfm', hN', hm1', hsb', hsf', href', hio', hout', hkey',
    slot_mono_of_bufDelete htiers.cur_tier.mem_rep htiers.cur_tier.valid hrk_lt hrep',
    slot_mono_of_memRep hto', _, oldTr, Function.update mapCur _ none, mapOld, mapBTree,
    tierInvHole_of_tier_update hinv htiers hfm' hkey' hrep' hvc' (hia'.trans_le htiers.cur_item_le)
      (hna'.trans_le (hia' ▸ htiers.cur_node_le))
      (fun _ _ _ => buf_update_none_sub hk_u fun k b' l' h => (htiers.cur_tier.sound k b' l' h).2.2)
      (hto' oldTr htiers.old_mem_rep) hov hoc hos hbv hbs (fun _ _ _ _ _ hne _ ht => ht.imp
        (update_none_pres_of_hit hcur_hit fun hp => hne (Prod.mk.inj hp)) id) hsh htr⟩

private theorem unindex_old_branch {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} (u : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hk_u : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = u.val)
    (hcur_ne : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some (b, delLoc))
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (ho_hit : mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b, delLoc)) :
    Memory.FramedTriple w s₀
      (fastBufDeleteProg ⟨fl.pBase, 1 - (extractFastMeta fl s₀.mem).curBufRole,
        fpReducedKey fl.c fl.U fl.N θ_fp u⟩)
      (2 * cTabWhp fl.c + 18) (fastUnindexFrame fl) fun _ t =>
        FastUnindexOut slackCur fl bp w slack b delLoc θ_bkt θ_fp s_abs s₀ t := by
  have hrk_lt := fpReducedKey_lt fl.c fl.U fl.N θ_fp u
  have hho := tiers_old_valid hinv htiers hsub
  refine (fastBufDelete_frame (role := 1 - (extractFastMeta fl s₀.mem).curBufRole) hwf hv hinv
    (Nat.lt_of_le_of_lt (Nat.sub_le 1 _) (by decide)) htiers.old_mem_rep hho.1).mono le_rfl
    fun _ t ⟨hwt, ft, hrt, hrep', hsys', hfm', hN', hm1', hsb', hsf', href', hbt', htc', hio',
      hout', hkey'⟩ => ?_
  have htc := Nat.sub_sub_self (Nat.le_of_lt_succ hinv.role_lt) ▸ htc'
  obtain ⟨hvo', hna', hia', -, hnone'⟩ := hho.1.delete_spec hrk_lt
  obtain ⟨hbv, hbs, hsh, htr⟩ := tierInvHole_btPres hinv htiers hk_u (Or.inr ho_hit) hbt'
  exact ⟨hwt, ft, hrt, hsys', hfm', hN', hm1', hsb', hsf', href', hio', hout', hkey',
    slot_mono_of_memRep htc, slot_mono_of_bufDelete htiers.old_mem_rep hho.1 hrk_lt hrep', curTr,
    _, mapCur, Function.update mapOld _ none, mapBTree, tierInvHole_of_tier_update hinv htiers hfm'
      hkey' (htc curTr htiers.cur_tier.mem_rep) htiers.cur_tier.valid htiers.cur_item_le
      htiers.cur_node_le (cur_sub_of_unchanged hinv htiers hk_u hcur_ne) hrep'
      (fun _ => ⟨hvo', hia'.trans_le hho.2.1, hna'.trans_le hho.2.2.1, fun id hid =>
        hnone' id (hho.2.2.2.2.1 id (Nat.lt_of_lt_of_eq hid (congrArg _ hia')))⟩) (absurd hsub)
      (fun rk' b' l' hm => (buf_update_none_sub hk_u (fun k b₁ l₁ h =>
        (hho.2.2.2.2.2 k b₁ l₁ h).2.2.2) hm).elim fun hm0 hne =>
          ⟨hm0, (hho.2.2.2.2.2 rk' b' l' hm0).1, hne⟩)
      hbv hbs (fun _ _ _ _ _ hne _ ht => ht.imp id fun h => h.imp (update_none_pres_of_hit ho_hit
        fun hp => hne (Prod.mk.inj hp)) id) hsh htr⟩

/-- `Memory.FramedTriple` specification for `fastUnindexAtProg`
(`cost ≤ 969 + 6 * cTabWhp fl.c + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)`,
`S = fastUnindexFrame fl`): removes `(b, delLoc)` holding `u` from whichever tier indexes it,
preserving all hash seeds and `BlockPool` storage and establishing `FastUnindexOut`. -/
theorem fastUnindexAtProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b delLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State} (u : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hdel : delLoc < bp.bktCount b)
    (hk_u : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = u.val) :
    Memory.FramedTriple w s₀ (fastUnindexAtProg ⟨fl.pBase, b, delLoc, u.val⟩)
      (969 + 6 * cTabWhp fl.c + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2))
      (fastUnindexFrame fl) fun _ t =>
        FastUnindexOut slackCur fl bp w slack b delLoc θ_bkt θ_fp s_abs s₀ t := by
  have hr := hinv.ready hv rfl
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  have hrk_lt : rk < 2 ^ (cTabWhp fl.c * bCharWhp fl.N) := fpReducedKey_lt fl.c fl.U fl.N θ_fp u
  obtain ⟨curTr, oldTr, mapCur, mapOld, _, htiers⟩ := hinv.tiers
  have hrk_ft := fastRKeyProg_framedTriple hr hinv.seed_fp u
  have hm3 := fastReadMetaProg_framedTriple hr (by decide : 3 < 18)
  have hm4 := fastReadMetaProg_framedTriple hr (by decide : 4 < 18)
  have hlc := fastBufLookup_ft (role := s₀.mem (fl.metaBase + 3)) (rk := rk) hr hinv.role_lt
    htiers.cur_tier.mem_rep htiers.cur_tier.valid
  unfold fastUnindexAtProg
  refine Memory.FramedTriple.mono (c := (5 + (2 + ((2 * cTabWhp fl.c + 18) + (2 +
    (((2 * cTabWhp fl.c + 18) + (922 + 2 * cTabWhp fl.c + 4 * dTabWhp fl.c *
      (cTabWhp fl.c + 2))) + 1))))) + 1) ?_ (by omega) fun _ _ => id
  framed_triple_step
  dsimp only
  rw [(fast_param_words hinv).2.2, ite_eq_left (Nat.le_sub_one_of_lt u.isLt)]
  iterate 2 framed_triple_step
  rw [ite_eq_left (show s₀.mem (fl.metaBase + 3) < 2 from hinv.role_lt)]
  framed_triple_step
  rw [htiers.cur_tier.valid.lookup_eq hrk_lt]
  by_cases hcur_hit : mapCur rk = some (b, delLoc)
  · simp only [hcur_hit, Option.elim_some, and_self, ↓reduceIte]
    exact (unindex_cur_branch u hwf hv hinv htiers hk_u hcur_hit).mono (by omega) fun _ _ => id
  · rw [ite_eq_right (bufLookup_elim_ne_hit hcur_hit)]
    iterate 2 framed_triple_step
    rw [(fast_param_words hinv).2.1]
    have hbt_ft (hold_ne) := (fastDeleteFromBTreesProg_framedTriple u hwf hv hinv hb hdel hk_u
      (fun _ _ hr' hv' => (map_eq_of_memRep_valid hr hinv.role_lt hrk_lt hr' htiers.cur_tier.mem_rep
        hv' htiers.cur_tier.valid).symm ▸ hcur_hit) hold_ne).frame_mono (S' := fastUnindexFrame fl)
      fun _ h => Or.inl (Or.inl h)
    by_cases hsub : s₀.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2
    · rw [ite_eq_left hsub]
      have hho := tiers_old_valid hinv htiers hsub
      have hrole' : 1 - s₀.mem (fl.metaBase + 3) < 2 := by omega
      have hlo := fastBufLookup_ft (role := 1 - s₀.mem (fl.metaBase + 3)) (rk := rk) hr hrole'
        htiers.old_mem_rep hho.1
      framed_triple_step
      rw [hho.1.lookup_eq hrk_lt]
      by_cases ho_hit : mapOld rk = some (b, delLoc)
      · simp only [ho_hit, Option.elim_some, and_self, ↓reduceIte]
        exact (unindex_old_branch u hwf hv hinv htiers hk_u hcur_hit hsub ho_hit).mono
          (by omega) fun _ _ => id
      · rw [ite_eq_right (bufLookup_elim_ne_hit ho_hit)]
        exact (hbt_ft fun _ _ _ hr' hv' => (map_eq_of_memRep_valid hr hrole' hrk_lt hr'
          htiers.old_mem_rep hv' hho.1).symm ▸ ho_hit).mono (by omega) fun _ _ => id
    · rw [ite_eq_right hsub]
      exact (hbt_ft fun h => absurd h hsub).mono (by omega) fun _ _ => id

/-! ## Section 5: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (u₀ : Fin fl.U) (b₀ : ℕ) (s₀ t : Memory.State) (curTr oldTr : BufTrie)
      (mapCur mapOld : ℕ → Option (ℕ × ℕ)) (mapBTree : ℕ → ℕ → Option ℕ),
      FastEpochInvPre w fl.pBase s₀ ∧
      b₀ < numBucketsWhp fl.N ∧
      t = (Memory.spec 0).clientState s₀ (fastUnindexAtProg ⟨fl.pBase, b₀, 0, u₀.val⟩) ∧
      TierInvHoleWith 0 fl bp θ_bkt θ_fp t.mem (extractFastMeta fl t.mem) b₀ 0 false curTr oldTr
        mapCur mapOld mapBTree ∧
      mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u₀) ≠ some (b₀, 0) ∧
      mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u₀) ≠ some (b₀, 0) ∧
      ∀ fp, mapBTree b₀ fp ≠ some 0 := by
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₀, u₀, v₀, hv₀, hwf₀, _, hinv₀, hb₀, hbc1, hm4, _, _⟩ :=
    FastEpochInv.exists_one_slot_witness
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  obtain ⟨u₁, _, hu1, -, -, -, hs1⟩ := hinv₀.bktSlot_refines hb₀ (hbc1 ▸ zero_lt_one)
  have hu_eq : u₁ = u₀ := by
    by_contra hne
    rw [Function.update_of_ne hne] at hs1
    cases hs1
  have hk_u : fastKeyAt fl bp₁ θ_bkt s₀.mem b₀ 0 = u₀.val := (hu_eq ▸ hu1).symm
  obtain ⟨_, t, -, hs_t, -, -, hout⟩ :=
    (fastUnindexAtProg_framedTriple u₀ hwf₀ hv₀ hinv₀ hb₀ (hbc1 ▸ zero_lt_one) hk_u).exists_eq
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htw⟩ := hout.hole
  have hsub : (extractFastMeta fl t.mem).subStep < qEpochWhp fl.N / 2 := by
    rw [hout.fast_meta]
    dsimp only [extractFastMeta]
    rw [hm4]
    exact Nat.div_pos
      ((by decide : 2 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left (two_le_slabScale fl.N) 18)) (by decide)
  exact ⟨w, fl, bp₁, θ_bkt, θ_fp, u₀, b₀, s₀, t, curTr, oldTr, mapCur, mapOld, mapBTree,
    ⟨0, fl, bp₁, 0, θ_bkt, θ_fp, _, rfl, hv₀, hinv₀⟩, hb₀, hs_t.symm, htw,
    fun hm => (htw.cur_sound _ b₀ 0 hm).2.2.1 ⟨rfl, rfl⟩,
    fun hm => ((htw.old_valid_half hsub).2.2.2.2.2 _ b₀ 0 hm).2.2.2.1 ⟨rfl, rfl⟩,
    fun fp hm => (htw.bt_sound b₀ hb₀ fp 0 hm).2.1 ⟨rfl, rfl⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
