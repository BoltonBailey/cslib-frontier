/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochRemUnindexProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg.CheckSlot
import CslibFrontier.Tactic.WramOmega

/-!
# Large-Epoch Tier-3 B+-Tree Slot Relocation (`LargeEpochRemRelocBTreeProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) providing the
shared postcondition records and `TierInvHole` relocation builders for swap-pop removal, together
with `fastRelocBTreeProg`, which relocates a Tier-3 B+-tree entry for `uLast` from `(b, lastLoc)`
to `(b, delLoc)` across the three disjoint bucket roles: the candidate salt-search slice
`tryRoleOf (curRole b)` (when `tryAct = 1 ∧ tryBkt = b`, updating in place if `lastLoc < tryPos`,
and when `delLoc < tryPos ≤ lastLoc` either inserting or advancing `trySalt` modulo `sMaxWhp` with a
distinct-key fingerprint collision witness on hit), the shadow compaction slice
`shadowRoleOf (curRole b)` (when `shadowCode b ≠ 0 ∧ delLoc < shadowCode b - 1`, reusing
`drainOldShadowMaintProg` with `cIns' = 0`), and the active slice `curRole b`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastRelocLastArgs`,
  `encFastRelocLastArgs`: flat 5-word argument record `(pBase, b, delLoc, lastLoc, uLast)` and its
  register encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastRelocBTreeFrame`: static memory
  footprint of `fastRelocBTreeProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastRelocLastPre`: parameter-free
  Word-RAM safety precondition on post-copy `TierInvHole` states.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BufRelocProv`, `RelocMetaCore`,
  `RelocTryDelta`, `FastRelocCoreOut`, `FastRelocLastOut`: named `Prop` postcondition predicates
  and records shared with `LargeEpochRemRelocProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.RelocOldValidCore`,
  `RelocOldClearCore`: transparent `BufOld` half-epoch `TierInvHoleWith` core abbreviations
  (built on `HoleBufSound` and `FastOldClearBound`, omitting the metadata-only `drainPos` and
  `tryAct` clauses preserved via `RelocMetaCore`) shared with `LargeEpochRemRelocProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastRelocBTreeProg`: `@[irreducible]`
  Tier-3 B+-tree relocation program (`¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.RelocMetaCore.of_eq`,
  `RelocMetaCore.trans`, `BufRelocProv.of_memRep`,
  `reloc_fixed_pool_of_io_out`, `tierInvHole_reloc_update`, `reloc_bufSound_unchanged`,
  `reloc_old_unchanged`, `reloc_shadow_to_popCnt`, `reloc_tryInvPop_of_unchanged`: shared
  metadata, slot-provenance, fixed-pool frame, and `TierInvHoleWith` relocation bridges.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastRelocBTreeProg_framedTriple`:
  `Memory.FramedTriple` specification advancing `TierInvHole` from `(b, delLoc, false)` to
  `(b, lastLoc, true)`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_fastRelocBTree`:
  parameter-free `RealizesBounded .exact` certificate (`¬ReadsWidth`, `work = 0`).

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

/-! ## Section 1: Shared Relocation Records, Abbreviations, and Programs -/

/-- Five-word argument record `(pBase, b, delLoc, lastLoc, uLast)` for tier index relocation. -/
structure FastRelocLastArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Destination hole slot index `delLoc < lastLoc`. -/
  delLoc : ℕ
  /-- Source tail slot index `lastLoc = bp.bktCount b - 1`. -/
  lastLoc : ℕ
  /-- Key value `uLast < U` originally stored at `(b, lastLoc)`. -/
  uLast : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `FastRelocLastArgs`. -/
word_enc_structure encFastRelocLastArgs : FastRelocLastArgs where
  pBase : wordWords, b : wordWords, delLoc : wordWords, lastLoc : wordWords, uLast : wordWords

instance : WordEncoding FastRelocLastArgs := ⟨5, encFastRelocLastArgs⟩

/-- Static memory footprint modified by `fastRelocBTreeProg`: the 3-role B+-tree pool
`fl.btL.OwnsAddr` (which includes `fl.mp.bktMetaReg`) and scalar try-salt words `2, 8, 9`. -/
@[expose] def fastRelocBTreeFrame (fl : FastEpochLayout) : Set ℕ :=
  fl.btL.OwnsAddr ∪ {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}

/-- Parameter-free Word-RAM safety precondition for tier index relocation on a
`TierInvHole ... b delLoc false` state (with layout readiness, fingerprint seed, and slot/key
bounds, for arbitrary `slackCur`; it does not constrain the payload stored at `(b, delLoc)`). -/
@[expose] def FastRelocLastPre (w : ℕ) (args : FastRelocLastArgs) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s.mem ∧
    args.b < numBucketsWhp fl.N ∧ bp.bktCount args.b ≤ capMaxWhp fl.N ∧
    bp.bktCount args.b = args.lastLoc + 1 ∧ args.delLoc < args.lastLoc ∧ args.uLast < fl.U ∧
    TierInvHole slackCur fl bp θ_bkt θ_fp s.mem args.b args.delLoc false

/-- Slot-provenance guarantee on a `BufTrie` across `(b, lastLoc) ↦ (b, delLoc)`: for any two
represented tries with zeroed `nodeLeafItem` at and above `nodeAlloc`, `itemAlloc` is preserved,
and every post-state active slot stayed fixed or moved from `(b, lastLoc)` to `(b, delLoc)` (with
`delLoc < lastLoc`). -/
@[expose] def BufRelocProv (rt : BufRt) (b delLoc lastLoc : ℕ) (m₀ m₁ : ℕ → ℕ) : Prop :=
  ∀ tr₀ tr₁, rt.MemRep tr₀ m₀ → rt.MemRep tr₁ m₁ →
    (∀ u, tr₀.nodeAlloc ≤ u → tr₀.nodeLeafItem u = 0) →
    (∀ u, tr₁.nodeAlloc ≤ u → tr₁.nodeLeafItem u = 0) →
    tr₁.itemAlloc = tr₀.itemAlloc ∧
    ∀ id b' loc', bufCheckSlot tr₁ id = some (b', loc') →
      bufCheckSlot tr₀ id = some (b', loc') ∨
      (b' = b ∧ loc' = delLoc ∧ delLoc < lastLoc ∧ bufCheckSlot tr₀ id = some (b, lastLoc))

/-- The nine `FastEpochMeta` fields held equal across bucket-tail relocation (`curBufRole`,
`subStep`, `drainPos`, `tryAct`, `tryBkt`, `bktSalt`, `curRole`, `curIns`, and `shadowCode`);
`tryIns`, `trySalt`, `tryPos`, and `shadowIns` are not constrained here. -/
structure RelocMetaCore (fm₀ fm₁ : FastEpochMeta) : Prop where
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
  /-- Per-bucket active salts are unchanged. -/
  bktSalt : fm₁.bktSalt = fm₀.bktSalt
  /-- Per-bucket active B+-tree roles are unchanged. -/
  curRole : fm₁.curRole = fm₀.curRole
  /-- Per-bucket active B+-tree insertion counts are unchanged. -/
  curIns : fm₁.curIns = fm₀.curIns
  /-- Per-bucket shadow compaction codes are unchanged. -/
  shadowCode : fm₁.shadowCode = fm₀.shadowCode

/-- Candidate salt-search transition contract across relocating `(b, lastLoc)` to `(b, delLoc)`:
either `(trySalt, tryPos)` are unchanged (`tryIns` is left unconstrained here, bounded via
`TierInvHole`), or `tryAct = 1`, `tryBkt = b`, `delLoc < tryPos ≤ lastLoc`, `trySalt` advances by
`1` modulo `sMaxWhp fl.c fl.N` with `tryPos = tryIns = 0`, and two distinct keys reconstructed in
`m₀` at `(b, wLoc)` (`wLoc < lastLoc`, `wLoc ≠ delLoc`) and `(b, lastLoc)` collide under `fpHash`
at the prior `trySalt`. -/
abbrev RelocTryDelta (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (m₀ : ℕ → ℕ)
    (b delLoc lastLoc : ℕ) (fm₀ fm₁ : FastEpochMeta) : Prop :=
  (fm₁.trySalt = fm₀.trySalt ∧ fm₁.tryPos = fm₀.tryPos) ∨
  (fm₀.tryAct = 1 ∧ fm₀.tryBkt = b ∧ delLoc < fm₀.tryPos ∧ fm₀.tryPos ≤ lastLoc ∧
    fm₁.trySalt = (if fm₀.trySalt + 1 < sMaxWhp fl.c fl.N then fm₀.trySalt + 1 else 0) ∧
    fm₁.tryPos = 0 ∧ fm₁.tryIns = 0 ∧
    ∃ (hs_t : fm₀.trySalt < sMaxWhp fl.c fl.N) (wLoc : ℕ) (wKey uLast : Fin fl.U),
      wLoc < lastLoc ∧ wLoc ≠ delLoc ∧ wKey ≠ uLast ∧
      fastKeyAt fl bp θ_bkt m₀ b wLoc = wKey.val ∧
      fastKeyAt fl bp θ_bkt m₀ b lastLoc = uLast.val ∧
      fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.trySalt, hs_t⟩ wKey =
        fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.trySalt, hs_t⟩ uLast)

/-- Shared core postcondition for bucket-tail relocation and swap-down. -/
structure FastRelocCoreOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack b delLoc lastLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N)
    (θ_fp : FpSeed fl.c fl.U fl.N) (s₀ t : Memory.State) : Prop where
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Runtime layout readiness is preserved. -/
  ready : FastLayoutReady w fl t
  /-- Block-pool and backing `SlotIoLayout` invariant holds for unchanged `bp` and `slack`. -/
  bp_inv : fl.sysL.StateInv bp slack t.mem
  /-- Epoch capacity header word `fl.metaBase` is unchanged. -/
  hdr_N : t.mem fl.metaBase = s₀.mem fl.metaBase
  /-- Epoch fallback-mode header word `fl.metaBase + 1` is unchanged. -/
  hdr_mode : t.mem (fl.metaBase + 1) = s₀.mem (fl.metaBase + 1)
  /-- Bucket Feistel hash seed representation is preserved. -/
  seed_bkt : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem
  /-- Fingerprint hash seed representation is preserved. -/
  seed_fp : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem
  /-- Every allocated cell below `s₀.frontier` outside `fl.OwnsFastAddr` is untouched. -/
  outside_pres : ∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a
  /-- `BufCur` slot provenance across relocation. -/
  cur_slot_prov : BufRelocProv (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole)
    b delLoc lastLoc s₀.mem t.mem
  /-- `BufOld` slot provenance across relocation. -/
  old_slot_prov : BufRelocProv (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole))
    b delLoc lastLoc s₀.mem t.mem
  /-- The nine `FastEpochMeta` fields preserved by `RelocMetaCore`. -/
  meta_core : RelocMetaCore (extractFastMeta fl s₀.mem) (extractFastMeta fl t.mem)
  /-- `shadowIns` is fixed outside `b` and grows by at most `1` at `b` (staying equal whenever
  post-state `shadowCode b = 0` or `¬(delLoc < fm₀.shadowCode b - 1)`). -/
  shadowIns_delta :
    let fm₀ := extractFastMeta fl s₀.mem
    let fm₁ := extractFastMeta fl t.mem
    (∀ b' ≠ b, fm₁.shadowIns b' = fm₀.shadowIns b') ∧ fm₁.shadowIns b ≤ fm₀.shadowIns b + 1 ∧
    (fm₁.shadowCode b = 0 ∨ ¬(delLoc < fm₀.shadowCode b - 1) → fm₁.shadowIns b = fm₀.shadowIns b)
  /-- Candidate salt-search transition between `s₀` and `t` (`tryIns` is bounded via `hole`). -/
  try_delta : RelocTryDelta fl bp θ_bkt θ_fp s₀.mem b delLoc lastLoc
    (extractFastMeta fl s₀.mem) (extractFastMeta fl t.mem)
  /-- Resulting 3-tier hole invariant omitting `(b, lastLoc)` with `usePopCnt = true`. -/
  hole : TierInvHole slackCur fl bp θ_bkt θ_fp t.mem b lastLoc true

/-- Postcondition for tier index relocation, extending `FastRelocCoreOut` with untouched backing
slot I/O and unchanged logical `bpPairAt` values. -/
structure FastRelocLastOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack b delLoc lastLoc : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N)
    (θ_fp : FpSeed fl.c fl.U fl.N) (s₀ t : Memory.State) : Prop
    extends FastRelocCoreOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t where
  /-- Backing `SlotIoLayout` storage `fl.io.ownedSet` is untouched. -/
  io_pres : ∀ a ∈ fl.io.ownedSet, t.mem a = s₀.mem a
  /-- Logical `(q, v)` pairs are unchanged at every live slot. -/
  pair_eq : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
    fl.sysL.bpPairAt bp t.mem b' loc' = fl.sysL.bpPairAt bp s₀.mem b' loc'

/-- Drain-half `BufOld` invariant core (omitting `drainPos ≤ qEpochWhp fl.N`, preserved via
`RelocMetaCore`). -/
abbrev RelocOldValidCore (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (m : ℕ → ℕ)
    (fm : FastEpochMeta) (b holeLoc : ℕ) (oldTr : BufTrie)
    (mapCur mapOld : ℕ → Option (ℕ × ℕ)) : Prop :=
  fm.subStep < qEpochWhp fl.N / 2 →
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld ∧
    oldTr.itemAlloc ≤ qEpochWhp fl.N ∧ oldTr.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N ∧
    (∀ id < min fm.drainPos oldTr.itemAlloc, bufCheckSlot oldTr id = none) ∧
    (∀ rk b' loc', mapOld rk = some (b', loc') → mapCur rk = none) ∧
    HoleBufSound fl bp θ_bkt θ_fp m b holeLoc mapOld

/-- Clear-half `BufOld` invariant core (omitting `tryAct = 0`, preserved via `RelocMetaCore`). -/
abbrev RelocOldClearCore (fl : FastEpochLayout) (fm : FastEpochMeta) (oldTr : BufTrie)
    (mapOld : ℕ → Option (ℕ × ℕ)) : Prop :=
  ¬(fm.subStep < qEpochWhp fl.N / 2) →
    mapOld = (fun _ => none) ∧ FastOldClearBound fl fm.subStep oldTr

private structure FastRelocTryArgs where
  (pBase b role delLoc lastLoc uLast : ℕ)
  deriving DecidableEq

private word_enc_structure encFastRelocTryArgs : FastRelocTryArgs where
  pBase : wordWords, b : wordWords, role : wordWords, delLoc : wordWords, lastLoc : wordWords,
    uLast : wordWords

private instance : WordEncoding FastRelocTryArgs := ⟨6, encFastRelocTryArgs⟩

@[irreducible] private def fastRelocTryStepProg (args : FastRelocTryArgs) : Memory.Prog Unit := do
  let ta ← fastReadMetaProg (args.pBase, 6)
  let tb ← fastReadMetaProg (args.pBase, 7)
  let tp ← fastReadMetaProg (args.pBase, 9)
  if ta = 1 ∧ tb = args.b then do
    let ts ← fastReadMetaProg (args.pBase, 8)
    let fpT ← fastFpHashProg (args.pBase, (ts, args.uLast))
    let tRole ← tryRoleProg args.role
    if args.lastLoc < tp then fastBTreeUpdateProg ⟨args.pBase, args.b, tRole, fpT, args.delLoc⟩
    else if args.delLoc < tp then do
      let (hit, _loc) ← fastBTreeLookupProg ⟨args.pBase, args.b, tRole, fpT⟩
      if hit = 1 then advanceTrySaltProg args.pBase
      else do
        let nCap ← Memory.read (args.pBase + 0)
        fastBTreeInsertProg ⟨args.pBase, args.b, tRole, fpT, args.delLoc⟩
        let ti ← fastReadMetaProg (args.pBase, 2)
        if ti < nCap then fastWriteMetaProg ((args.pBase, 2), ti + 1) else pure ()
    else pure ()
  else pure ()

/-- Relocate `args.uLast` in Tier-3 B+-trees from `(args.b, args.lastLoc)` to
`(args.b, args.delLoc)` across `tryRoleOf`, `shadowRoleOf` (via `drainOldShadowMaintProg` with
`cIns' = 0`), and `curRole`
(`cost ≤ 5532 + 4 * dTabWhp c * (cTabWhp c + 2)`, `S = fastRelocBTreeFrame fl`, `¬ReadsWidth`). -/
@[irreducible] def fastRelocBTreeProg (args : FastRelocLastArgs) : Memory.Prog Unit := do
  let mCount ← Memory.read (args.pBase + 11)
  if args.b < mCount ∧ args.delLoc < args.lastLoc then do
    let salt ← fastReadBktLaneProg (args.pBase, (args.b, 5))
    let role ← fastReadBktLaneProg (args.pBase, (args.b, 12))
    let fp ← fastFpHashProg (args.pBase, (salt, args.uLast))
    fastRelocTryStepProg ⟨args.pBase, args.b, role, args.delLoc, args.lastLoc, args.uLast⟩
    drainOldShadowMaintProg ⟨args.pBase, args.b, fp, args.delLoc, 0⟩
    fastBTreeUpdateProg ⟨args.pBase, args.b, role, fp, args.delLoc⟩
  else pure ()

/-! ## Section 2: Shared Frame, Provenance, and `TierInvHoleWith` Relocation Bridges -/

/-- Reflexivity of `RelocMetaCore` along a metadata equality `fm₁ = fm₀`. -/
theorem RelocMetaCore.of_eq {fm₀ fm₁ : FastEpochMeta} (h : fm₁ = fm₀) :
    RelocMetaCore fm₀ fm₁ := h ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Transitivity of `RelocMetaCore`. -/
theorem RelocMetaCore.trans {fm₀ fm₁ fm₂ : FastEpochMeta}
    (h1 : RelocMetaCore fm₀ fm₁) (h2 : RelocMetaCore fm₁ fm₂) : RelocMetaCore fm₀ fm₂ :=
  ⟨h2.curBufRole.trans h1.curBufRole, h2.subStep.trans h1.subStep, h2.drainPos.trans h1.drainPos,
    h2.tryAct.trans h1.tryAct, h2.tryBkt.trans h1.tryBkt, h2.bktSalt.trans h1.bktSalt,
    h2.curRole.trans h1.curRole, h2.curIns.trans h1.curIns, h2.shadowCode.trans h1.shadowCode⟩

/-- `BufRelocProv` holds trivially whenever `rt.MemRep` is preserved across `m₀ → m₁`. -/
theorem BufRelocProv.of_memRep {rt : BufRt} {b delLoc lastLoc : ℕ} {m₀ m₁ : ℕ → ℕ}
    (hpres : ∀ tr, rt.MemRep tr m₀ → rt.MemRep tr m₁) :
    BufRelocProv rt b delLoc lastLoc m₀ m₁ := fun tr₀ _ h0 h1 hz0 hz1 =>
  let h0' := hpres tr₀ h0
  let ⟨_, _, _, hia0, _⟩ := h0'
  let ⟨_, _, _, hia1, _⟩ := h1
  ⟨hia1.symm.trans hia0, fun id _ _ h =>
    Or.inl ((bufCheckSlot_eq_of_memRep h1 h0' hz1 hz0 id).symm.trans h)⟩

/-- Shared fixed-pool bridge preserving `fl.sysL.StateInv`, both hash seeds, `bpPairAt`, and
`fastKeyAt` whenever `BlockPoolRep`, `fl.io.ownedSet`, and non-`OwnsFastAddr` cells below `fr`
survive. -/
theorem reloc_fixed_pool_of_io_out {fl : FastEpochLayout} {bp : BlockPoolState} {w fr slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {m₀ m₁ : ℕ → ℕ}
    (hv : fl.Valid w fr) (hsys : fl.sysL.StateInv bp slack m₀)
    (hbp : bp.CoreValid → BlockPoolRep fl.mp bp m₀ → BlockPoolRep fl.mp bp m₁)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt m₀)
    (hsf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp m₀)
    (hio_eq : ∀ a ∈ fl.io.ownedSet, m₁ a = m₀ a)
    (hout : ∀ a < fr, ¬fl.OwnsFastAddr a → m₁ a = m₀ a) :
    fl.sysL.StateInv bp slack m₁ ∧
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt m₁ ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp m₁ ∧
    (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fl.sysL.bpPairAt bp m₁ b' loc' = fl.sysL.bpPairAt bp m₀ b' loc') ∧
    (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt m₁ b' loc' = fastKeyAt fl bp θ_bkt m₀ b' loc') := by
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  obtain ⟨_, _, _, _, _, _, _, _, _, hbkt_fr, hfp_fr⟩ := hv.hash_bounds
  obtain ⟨hrep, hbal, hio0⟩ := hsys
  obtain ⟨hio', hpair'⟩ := fl.io.congr_of_outside (hv.w_eq_io ▸ hw) hio0 hio_eq
  have hpe (b') (hb' : b' < numBucketsWhp fl.N) (l') (hl' : l' < bp.bktCount b') :
      fl.sysL.bpPairAt bp m₁ b' l' = fl.sysL.bpPairAt bp m₀ b' l' :=
    hpair' _ (hbal.core.toPhys_lt (hrep.M_eq ▸ hb') hl')
  exact ⟨⟨hbp hbal.core hrep, hbal, hio'⟩,
    hsb.congr_on hw (fun a h1 h2 => hout a (lt_of_lt_of_le h2 hbkt_fr)
      (hv.not_ownsFast_seeds h1 (by
        dsimp only [FastEpochLayout.bktHashBase, offBktMeta, offFpHash] at h2 ⊢
        omega))),
    hsf.congr_on hw (fun a h1 h2 => hout a (lt_of_lt_of_le h2 hfp_fr)
      (hv.not_ownsFast_seeds
        (by
          dsimp only [FastEpochLayout.fpHashBase, offFpHash] at h1
          omega)
        (by
          dsimp only [FastEpochLayout.fpHashBase, offBktMeta] at h2 ⊢
          omega))),
    hpe, fun b' hb' l' hl' => by simp only [fastKeyAt, hpe b' hb' l' hl']⟩

section RelocCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
  {w slack b delLoc lastLoc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
  {θ_fp : FpSeed fl.c fl.U fl.N} {curTr oldTr : BufTrie}
  {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}

/-- Assemble `TierInvHoleWith ... b lastLoc true` on `m₁` from a `TierInvHoleWith ... b delLoc
false` on `m₀` with identical `fastKeyAt`, `RelocMetaCore`, and updated tier witnesses. -/
theorem tierInvHole_reloc_update {m₀ m₁ : ℕ → ℕ} {fm₁ : FastEpochMeta}
    {curTr₁ oldTr₁ : BufTrie} {mapCur₁ mapOld₁ : ℕ → Option (ℕ × ℕ)}
    {mapB₁ : ℕ → ℕ → Option ℕ} (uLast : Fin fl.U)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hkey : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt m₁ b' loc' = fastKeyAt fl bp θ_bkt m₀ b' loc')
    (hkey_del : fastKeyAt fl bp θ_bkt m₀ b delLoc = uLast.val)
    (hcore : RelocMetaCore (extractFastMeta fl m₀) fm₁)
    (hcm : (fl.trieL.toBufRt fm₁.curBufRole).MemRep curTr₁ m₁)
    (hcv : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) curTr₁ mapCur₁)
    (hci : curTr₁.itemAlloc ≤ fm₁.subStep + slackCur)
    (hcn : curTr₁.nodeAlloc ≤ 1 + cTabWhp fl.c * curTr₁.itemAlloc)
    (hcs : HoleBufSound fl bp θ_bkt θ_fp m₀ b lastLoc mapCur₁)
    (hom : (fl.trieL.toBufRt (1 - fm₁.curBufRole)).MemRep oldTr₁ m₁)
    (hov : RelocOldValidCore fl bp θ_bkt θ_fp m₀ fm₁ b lastLoc oldTr₁ mapCur₁ mapOld₁)
    (hoc : RelocOldClearCore fl fm₁ oldTr₁ mapOld₁)
    (hbv : ∀ b' < numBucketsWhp fl.N, ∃ sl : BTreeSlice,
      (fl.btL.toSliceRef b' (fm₁.curRole b')).MemRep fl.btL.nSlice sl m₁ ∧
      ValidWhpSlice fl.N (fm₁.curIns b') sl (mapB₁ b'))
    (hbs : ∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) (fp loc' : ℕ), mapB₁ b' fp = some loc' →
      loc' < bp.bktCount b' ∧ ¬(b' = b ∧ loc' = lastLoc) ∧ ∃ u' : Fin fl.U,
        fpHash fl.c fl.U fl.N θ_fp
          ⟨fm₁.bktSalt b', hcore.bktSalt.symm ▸ (ht.bkt_meta_bounds b' hb').bktSalt_lt⟩ u' = fp ∧
        fastKeyAt fl bp θ_bkt m₀ b' loc' = u'.val ∧
        (∀ b₁ l₁, mapCur₁ (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
          fastKeyAt fl bp θ_bkt m₀ b₁ l₁ ≠ u'.val) ∧
        (∀ b₂ l₂, mapOld₁ (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₂, l₂) →
          fastKeyAt fl bp θ_bkt m₀ b₂ l₂ ≠ u'.val))
    (hdel_in : mapCur₁ (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, delLoc) ∨
      mapOld₁ (fpReducedKey fl.c fl.U fl.N θ_fp uLast) = some (b, delLoc) ∨
      ∀ hb : b < numBucketsWhp fl.N, mapB₁ b (fpHash fl.c fl.U fl.N θ_fp
        ⟨fm₁.bktSalt b, hcore.bktSalt.symm ▸ (ht.bkt_meta_bounds b hb).bktSalt_lt⟩ uLast) =
        some delLoc)
    (hcomp : ∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) loc' (u' : Fin fl.U),
      ¬(b' = b ∧ loc' = lastLoc) →
      (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
        mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
        mapBTree b' (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl m₀).bktSalt b', (ht.bkt_meta_bounds b' hb').bktSalt_lt⟩ u') =
          some loc') →
      mapCur₁ (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
      mapOld₁ (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
      mapB₁ b' (fpHash fl.c fl.U fl.N θ_fp
        ⟨fm₁.bktSalt b', hcore.bktSalt.symm ▸ (ht.bkt_meta_bounds b' hb').bktSalt_lt⟩ u') =
        some loc')
    (hsh : HoleShadowInv fl bp m₁ fm₁ b true mapB₁)
    (htry : HoleTryInv fl bp θ_bkt θ_fp m₀ m₁ fm₁ b lastLoc true mapB₁
      (fun b' hb' => hcore.bktSalt.symm ▸ (ht.bkt_meta_bounds b' hb').bktSalt_lt)) :
    TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₁ fm₁ b lastLoc true curTr₁ oldTr₁ mapCur₁ mapOld₁
      mapB₁ := by
  have hbm (b') (hb' : b' < numBucketsWhp fl.N) : FastBucketMetaBounds fm₁ fl.c fl.N b' :=
    let h0 := ht.bkt_meta_bounds b' hb'
    ⟨congrFun hcore.bktSalt b' ▸ h0.bktSalt_lt, congrFun hcore.curRole b' ▸ h0.curRole_lt,
      congrFun hcore.curIns b' ▸ h0.curIns_le, fun hsc hnt => congrFun hcore.curIns b' ▸
        h0.idle_curIns_lt (congrFun hcore.shadowCode b' ▸ hsc)
          (hcore.tryAct ▸ hcore.tryBkt ▸ hnt)⟩
  refine ⟨hcore.curBufRole ▸ ht.role_lt, hcore.subStep ▸ ht.subStep_lt, hbm, hcm, hcv, hci, hcn,
    hcs.congr_key (fun _ hb' _ hl' _ => hkey _ hb' _ hl'), hom,
    fun hsub => by
      obtain ⟨_, _, _, hdp0, _⟩ := ht.old_valid_half (hcore.subStep ▸ hsub)
      obtain ⟨h1, h2, h3, h5, hcn0, hsnd⟩ := hov hsub
      exact ⟨h1, h2, h3, hcore.drainPos ▸ hdp0, h5, fun rk b' l' hm =>
        ⟨hcn0 rk b' l' hm, hsnd.congr_key (fun _ hb' _ hl' _ => hkey _ hb' _ hl') rk b' l' hm⟩⟩,
    fun hsub => by
      obtain ⟨_, hta0, _⟩ := ht.old_clear_half (hcore.subStep ▸ hsub)
      obtain ⟨h1, h3, h4⟩ := hoc hsub
      exact ⟨h1, hcore.tryAct.trans hta0, h3, h4⟩, hbv,
    fun b' hb' fp' l' hm => by
      obtain ⟨hl', hne, u', hf', hk', hd1, hd2⟩ := hbs b' hb' fp' l' hm
      refine ⟨hl', hne, u', hf', (hkey b' hb' l' hl').trans hk',
        fun b₁ l₁ hm₁ => let ⟨hb₁, hl₁, _⟩ := hcs _ b₁ l₁ hm₁
          (hkey b₁ hb₁ l₁ hl₁).symm ▸ hd1 b₁ l₁ hm₁, fun b₂ l₂ hm₂ => ?_⟩
      have hsub : fm₁.subStep < qEpochWhp fl.N / 2 :=
        by_contra fun hn => Option.some_ne_none _ (hm₂.symm.trans (congrFun (hoc hn).1 _))
      obtain ⟨_, _, _, _, _, hsnd⟩ := hov hsub
      obtain ⟨hb₂, hl₂, _⟩ := hsnd _ b₂ l₂ hm₂
      exact (hkey b₂ hb₂ l₂ hl₂).symm ▸ hd2 b₂ l₂ hm₂,
    fun b' hb' l' hl' hne => if hd : b' = b ∧ l' = delLoc then by
      rcases hd with ⟨rfl, rfl⟩
      exact ⟨uLast, (hkey b' hb' l' hl').trans hkey_del,
        hdel_in.imp id fun h => h.imp id fun h3 => h3 hb'⟩
    else let ⟨u', hk', htier⟩ := ht.complete b' hb' l' hl' hd
      ⟨u', (hkey b' hb' l' hl').trans hk', hcomp b' hb' l' u' hne htier⟩,
    hsh, hcore.tryAct ▸ ht.tryAct_le, fun hta => by
      obtain ⟨hsub, hb_t, hs_t, htp, hsc, hbd, slT, tm, hrT, hvT, hmap⟩ := htry hta
      exact ⟨hsub, hb_t, hs_t, htp, hsc, hbd, slT, tm, hrT, hvT,
        hmap.congr_key fun l' hlt _ => hkey _ hb_t l' (hlt.trans_le htp)⟩⟩

/-- Shift the excluded hole of an unchanged buffer map from `(b, delLoc)` to `(b, lastLoc)` when
`uLast`'s reduced key does not point to `(b, lastLoc)`. -/
theorem reloc_bufSound_unchanged {m₀ : ℕ → ℕ} {mapFn : ℕ → Option (ℕ × ℕ)} (uLast : Fin fl.U)
    (hsnd : HoleBufSound fl bp θ_bkt θ_fp m₀ b delLoc mapFn)
    (hkey_last : fastKeyAt fl bp θ_bkt m₀ b lastLoc = uLast.val)
    (hne : mapFn (fpReducedKey fl.c fl.U fl.N θ_fp uLast) ≠ some (b, lastLoc)) :
    HoleBufSound fl bp θ_bkt θ_fp m₀ b lastLoc mapFn := fun rk b' l' hm =>
  let ⟨hb', hl', _, u', hrk', hk'⟩ := hsnd rk b' l' hm
  ⟨hb', hl', fun ⟨hbe, hle⟩ => by
    subst hbe
    subst hle
    exact hne ((hrk' ▸ congrArg (fpReducedKey fl.c fl.U fl.N θ_fp)
      (Fin.ext (hk'.symm.trans hkey_last))) ▸ hm), u', hrk', hk'⟩

/-- Preserve `BufOld` drain-half and clear-half cores when `oldTr` and `mapOld` are unchanged,
`mapCur₁` keeps `mapCur`'s `none` entries, and (in the drain half) `mapOld` does not map `uLast`'s
reduced key to `(b, lastLoc)`. -/
theorem reloc_old_unchanged {m₀ : ℕ → ℕ} {fm₁ : FastEpochMeta}
    {mapCur₁ : ℕ → Option (ℕ × ℕ)} (uLast : Fin fl.U)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hkey_last : fastKeyAt fl bp θ_bkt m₀ b lastLoc = uLast.val)
    (hss : fm₁.subStep = (extractFastMeta fl m₀).subStep)
    (hdp : fm₁.drainPos = (extractFastMeta fl m₀).drainPos)
    (hcn : ∀ rk, mapCur rk = none → mapCur₁ rk = none)
    (hold_ne : (extractFastMeta fl m₀).subStep < qEpochWhp fl.N / 2 →
      mapOld (fpReducedKey fl.c fl.U fl.N θ_fp uLast) ≠ some (b, lastLoc)) :
    RelocOldValidCore fl bp θ_bkt θ_fp m₀ fm₁ b lastLoc oldTr mapCur₁ mapOld ∧
    RelocOldClearCore fl fm₁ oldTr mapOld :=
  ⟨fun hsub =>
    let ⟨h1, h2, h3, _, h5, hsnd⟩ := ht.old_valid_half (hss ▸ hsub)
    ⟨h1, h2, h3, hdp.symm ▸ h5, fun rk b' l' hm => hcn rk (hsnd rk b' l' hm).1,
      reloc_bufSound_unchanged uLast (fun rk b' l' hm => (hsnd rk b' l' hm).2) hkey_last
        (hold_ne (hss ▸ hsub))⟩,
   fun hsub => let ⟨h1, _, h3, h4⟩ := ht.old_clear_half (hss ▸ hsub)
     ⟨h1, h3, hss.symm ▸ h4⟩⟩

/-- Lift `TierInvHoleWith.shadow` (`usePopCnt = false`) to `HoleShadowInv` (`usePopCnt = true`)
allowing `shadowIns b` to grow by at most `1` (paid for by decrementing bucket `b`'s effective
count from `cnt` to `cnt - 1`). -/
theorem reloc_shadow_to_popCnt {m₀ m₁ : ℕ → ℕ} {fm₁ : FastEpochMeta} {mapB₁ : ℕ → ℕ → Option ℕ}
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hcore : RelocMetaCore (extractFastMeta fl m₀) fm₁)
    (hsi_ne : ∀ b' ≠ b, fm₁.shadowIns b' = (extractFastMeta fl m₀).shadowIns b')
    (hsi_b : fm₁.shadowIns b ≤ (extractFastMeta fl m₀).shadowIns b + 1)
    (hmap_ne : ∀ b' ≠ b, mapB₁ b' = mapBTree b')
    (hbt_ne : ∀ b' < numBucketsWhp fl.N, b' ≠ b → ∀ sl,
      (fl.btL.toSliceRef b' (shadowRoleOf ((extractFastMeta fl m₀).curRole b'))).MemRep
        fl.btL.nSlice sl m₀ →
      (fl.btL.toSliceRef b' (shadowRoleOf ((extractFastMeta fl m₀).curRole b'))).MemRep
        fl.btL.nSlice sl m₁)
    (hsh_b : (extractFastMeta fl m₀).shadowCode b ≠ 0 →
      FastShadowSliceOk fl m₁ b ((extractFastMeta fl m₀).curRole b) (fm₁.shadowIns b)
        ((extractFastMeta fl m₀).shadowCode b - 1) (mapB₁ b)) :
    HoleShadowInv fl bp m₁ fm₁ b true mapB₁ := fun b' hb' hsc' => by
  have hsc0 : (extractFastMeta fl m₀).shadowCode b' ≠ 0 := congrFun hcore.shadowCode b' ▸ hsc'
  obtain ⟨h1, h2, h3, h4, slS, sm, hrS, hvS, heq⟩ := ht.shadow b' hb' hsc0
  simp only [Bool.false_eq_true, false_and, ↓reduceIte] at h3 h4
  dsimp only
  rw [congrFun hcore.shadowCode b', congrFun hcore.curRole b', congrFun hcore.curIns b',
    hcore.tryAct, hcore.tryBkt]
  by_cases hbb : b' = b
  · subst hbb
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact ⟨h1, h2, by omega, by omega, hsh_b hsc0⟩
  · rw [ite_eq_right (fun h => hbb h.2), hsi_ne b' hbb, hmap_ne b' hbb]
    exact ⟨h1, h2, h3, h4, slS, sm, hbt_ne b' hb' hbb slS hrS, hvS, heq⟩

/-- Lift `TierInvHoleWith.try_ok` (`usePopCnt = false`) to `HoleTryInv` (`usePopCnt = true`)
at unchanged metadata when, whenever `tryAct = 1`, the candidate salt-search slice is preserved
and `mapBTree` and `mapB₁` correspond on non-hole slots below `tryPos` in `tryBkt`. -/
theorem reloc_tryInvPop_of_unchanged {m₀ m₁ : ℕ → ℕ} {mapB₁ : ℕ → ℕ → Option ℕ}
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hrep : (extractFastMeta fl m₀).tryAct = 1 →
      (extractFastMeta fl m₀).tryBkt < numBucketsWhp fl.N → ∀ sl,
      (fl.btL.toSliceRef (extractFastMeta fl m₀).tryBkt
        (tryRoleOf ((extractFastMeta fl m₀).curRole (extractFastMeta fl m₀).tryBkt))).MemRep
        fl.btL.nSlice sl m₀ →
      (fl.btL.toSliceRef (extractFastMeta fl m₀).tryBkt
        (tryRoleOf ((extractFastMeta fl m₀).curRole (extractFastMeta fl m₀).tryBkt))).MemRep
        fl.btL.nSlice sl m₁)
    (hfwd : (extractFastMeta fl m₀).tryAct = 1 →
      (extractFastMeta fl m₀).tryBkt < numBucketsWhp fl.N →
      ∀ fp l', l' < (extractFastMeta fl m₀).tryPos →
        ¬((extractFastMeta fl m₀).tryBkt = b ∧ l' = delLoc) →
        mapBTree (extractFastMeta fl m₀).tryBkt fp = some l' →
        ¬((extractFastMeta fl m₀).tryBkt = b ∧ l' = lastLoc) ∧
        mapB₁ (extractFastMeta fl m₀).tryBkt fp = some l')
    (hbwd : (extractFastMeta fl m₀).tryAct = 1 →
      (extractFastMeta fl m₀).tryBkt < numBucketsWhp fl.N →
      ∀ fp l', l' < (extractFastMeta fl m₀).tryPos →
        ¬((extractFastMeta fl m₀).tryBkt = b ∧ l' = lastLoc) →
        mapB₁ (extractFastMeta fl m₀).tryBkt fp = some l' →
        ¬((extractFastMeta fl m₀).tryBkt = b ∧ l' = delLoc) ∧
        mapBTree (extractFastMeta fl m₀).tryBkt fp = some l') :
    HoleTryInv fl bp θ_bkt θ_fp m₀ m₁ (extractFastMeta fl m₀) b lastLoc true mapB₁
      (fun b' hb' => (ht.bkt_meta_bounds b' hb').bktSalt_lt) := fun hta => by
  obtain ⟨hsub, hb_t, hs_t, htp0, hsc_t, hbd, slT, tm, hrT, hvT, h1, h2⟩ := ht.try_ok hta
  simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hbd
  refine ⟨hsub, hb_t, hs_t, htp0, hsc_t, by split_ifs <;> omega, slT, tm, hrep hta hb_t slT hrT,
    hvT, fun fp l' hm => ?_, fun l' hlt hne u' hk' hmb => ?_⟩
  · obtain ⟨hlt, hnd, u', hk', hmb, hf'⟩ := h1 fp l' hm
    obtain ⟨hnl, hmb'⟩ := hfwd hta hb_t _ l' hlt hnd hmb
    exact ⟨hlt, hnl, u', hk', hmb', hf'⟩
  · obtain ⟨hnd, hmb'⟩ := hbwd hta hb_t _ l' hlt hne hmb
    exact h2 l' hlt hnd u' hk' hmb'

/-! ## Section 3: Private `BTree` Step Helpers and `fastRelocBTreeProg_framedTriple` -/

private abbrev FpSeedRep (fl : FastEpochLayout) (θ : FpSeed fl.c fl.U fl.N) (m : ℕ → ℕ) : Prop :=
  BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ m

private abbrev BtStepPost (fl : FastEpochLayout) (w b role ins' : ℕ) (sl' : BTreeSlice)
    (map' : ℕ → Option ℕ) (s₀ t : Memory.State) : Prop :=
  Memory.WellFormed w t ∧
  t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
  (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice sl' t.mem ∧
  ValidWhpSlice fl.N ins' sl' map' ∧ BtOtherPres fl b role s₀.mem t.mem ∧
  extractFastMeta fl t.mem = extractFastMeta fl s₀.mem ∧ BktSlotsPres fl 5 s₀.mem t.mem

private abbrev TryKeyCtx (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (m₀ : ℕ → ℕ) (b delLoc lastLoc fp_L : ℕ)
    (uLast : Fin fl.U) (mapB : ℕ → ℕ → Option ℕ) : Prop :=
  mapB b fp_L = some lastLoc ∧ fastKeyAt fl bp θ_bkt m₀ b delLoc = uLast.val ∧
  fastKeyAt fl bp θ_bkt m₀ b lastLoc = uLast.val ∧
  ∀ loc' < lastLoc, loc' ≠ delLoc → fastKeyAt fl bp θ_bkt m₀ b loc' ≠ uLast.val

private abbrev TryStepPost (fl : FastEpochLayout) (bp : BlockPoolState)
    (w b delLoc lastLoc fp_L : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (uLast : Fin fl.U) (mapB : ℕ → ℕ → Option ℕ) (s₀ t : Memory.State) : Prop :=
  let fm₀ := extractFastMeta fl s₀.mem
  Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
  FastLayoutReady w fl t ∧ BktSlotsPres fl 5 s₀.mem t.mem ∧
  BtOtherPres fl b (tryRoleOf (fm₀.curRole b)) s₀.mem t.mem ∧
  RelocMetaCore fm₀ (extractFastMeta fl t.mem) ∧
  (extractFastMeta fl t.mem).shadowIns = fm₀.shadowIns ∧
  (TryKeyCtx fl bp θ_bkt s₀.mem b delLoc lastLoc fp_L uLast mapB →
    RelocTryDelta fl bp θ_bkt θ_fp s₀.mem b delLoc lastLoc fm₀ (extractFastMeta fl t.mem) ∧
    ∀ hs₁ : (∀ b' < numBucketsWhp fl.N, (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N),
      HoleTryInv fl bp θ_bkt θ_fp s₀.mem t.mem (extractFastMeta fl t.mem) b lastLoc true
        (Function.update mapB b (Function.update (mapB b) fp_L (some delLoc))) hs₁)

private theorem fpHash_of_core {m₀ : ℕ → ℕ} {fm₁ : FastEpochMeta}
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hcore : RelocMetaCore (extractFastMeta fl m₀) fm₁)
    {b' : ℕ} (hb' : b' < numBucketsWhp fl.N) (u' : Fin fl.U) :
    fpHash fl.c fl.U fl.N θ_fp
      ⟨fm₁.bktSalt b', hcore.bktSalt.symm ▸ (ht.bkt_meta_bounds b' hb').bktSalt_lt⟩ u' =
      fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl m₀).bktSalt b', (ht.bkt_meta_bounds b' hb').bktSalt_lt⟩ u' :=
  congrArg (fun s => fpHash fl.c fl.U fl.N θ_fp s u') (Fin.ext (congrFun hcore.bktSalt b'))

private theorem param_NM {s : Memory.State} (hr : FastLayoutReady w fl s) :
    s.mem (fl.pBase + 0) = fl.N ∧ s.mem (fl.pBase + 11) = numBucketsWhp fl.N :=
  let ⟨_, hpt, _⟩ := hr
  ⟨hpt 0 (by decide), hpt 11 (by decide)⟩

private theorem ins_lt_N {fr x : ℕ} (hv : fl.Valid w fr) (h : x ≤ 8 * slabScale fl.N ^ 12) :
    x < fl.N :=
  let ⟨_, _, _, h8, _⟩ := large_bounds_lt_n_max hv.thresh_le
  h.trans_lt h8

private theorem delLoc_lt_valLane (hcnt : bp.bktCount b ≤ capMaxWhp fl.N)
    (hlast : bp.bktCount b = lastLoc + 1) (hdel : delLoc < lastLoc) :
    delLoc < 2 ^ valLaneBitsWhp fl.N := by
  rw [two_pow_valLaneBitsWhp]
  unfold capMaxWhp at hcnt
  omega

private theorem bktSlotsPres_trans {k : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (h1 : BktSlotsPres fl k m₀ m₁) (h2 : BktSlotsPres fl k m₁ m₂) : BktSlotsPres fl k m₀ m₂ :=
  fun s hs hlt => (h2 s hs hlt).trans (h1 s hs hlt)

private structure TryBoundProps (fl : FastEpochLayout) (a : ℕ) : Prop where
  ge_two : fl.metaBase + 2 ≤ a
  not_io : a ∉ fl.io.ownedSet
  owns : fl.OwnsFastAddr a

private theorem tryBound_props {fr a : ℕ} (hv : fl.Valid w fr) (h : TrySaltMemBound fl a) :
    TryBoundProps fl a := by
  rcases h with h | h | h
  · exact ⟨h.1, hv.disj_fast_io a (Or.inl (by omega)), Or.inl (by omega)⟩
  all_goals exact ⟨by wram_omega, hv.disj_fast_io a (Or.inr ⟨by wram_omega, by wram_omega⟩),
    Or.inr (Or.inr (Or.inl ⟨by first | omega | wram_omega, by wram_omega⟩))⟩

private theorem relocBTreeFrame_tryBound {fr : ℕ} (hv : fl.Valid w fr) (a : ℕ)
    (ha : a ∈ fastRelocBTreeFrame fl) : TrySaltMemBound fl a :=
  ha.elim (fun h => shadow_owned_mem_tryBound (b := 0) (shRole := 0) hv (Or.inl h)) fun hsc => by
    rcases hsc with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩

private theorem relocBTreeFrame_pres {s₀ t : Memory.State}
    (hv : fl.Valid w s₀.frontier) (hsys : fl.sysL.StateInv bp slack s₀.mem)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₀.mem)
    (hsf : FpSeedRep fl θ_fp s₀.mem)
    (hmod : Memory.Modifies (fastRelocBTreeFrame fl) s₀ t)
    (hsl : BktSlotsPres fl 5 s₀.mem t.mem) :
    fl.sysL.StateInv bp slack t.mem ∧ t.mem fl.metaBase = s₀.mem fl.metaBase ∧
    t.mem (fl.metaBase + 1) = s₀.mem (fl.metaBase + 1) ∧
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem ∧
    FpSeedRep fl θ_fp t.mem ∧
    (∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s₀.mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem) ∧
    (∀ a ∈ fl.io.ownedSet, t.mem a = s₀.mem a) ∧
    (∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a) ∧
    (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fl.sysL.bpPairAt bp t.mem b' loc' = fl.sysL.bpPairAt bp s₀.mem b' loc') ∧
    (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s₀.mem b' loc') := by
  have hio (a) (ha) := hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun hs =>
    (tryBound_props hv (relocBTreeFrame_tryBound hv a hs)).not_io ha
  have hout (a) (hf) (hn : ¬fl.OwnsFastAddr a) := hmod.2 a hf fun hs =>
    hn (tryBound_props hv (relocBTreeFrame_tryBound hv a hs)).owns
  have hhdr (k) (hk : k < 2) := hmod.2 (fl.metaBase + k)
    (lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by omega : 2 ≤ 36)).1)
    fun hs => absurd (tryBound_props hv (relocBTreeFrame_tryBound hv _ hs)).ge_two (by omega)
  obtain ⟨hsys', hsb', hsf', hpair', hkey'⟩ := reloc_fixed_pool_of_io_out hv hsys
    (fun hcv => shadow_bp_congr hv hcv (relocBTreeFrame_tryBound hv) hmod hsl) hsb hsf hio hout
  exact ⟨hsys', hhdr 0 (by decide), hhdr 1 (by decide), hsb', hsf',
    shadow_trie_congr hv (relocBTreeFrame_tryBound hv) hmod, hio, hout, hpair', hkey'⟩

private theorem fastBTreeUpdate_step_frame {insCount role fp val : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : b < numBucketsWhp fl.N) (hrole : role < 3) (hins : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_sl : ValidWhpSlice fl.N insCount sl mapFn)
    (hfp : fp < 2 ^ fpBitsWhp fl.N) (hval : val < 2 ^ valLaneBitsWhp fl.N) :
    Memory.FramedTriple w s₀ (fastBTreeUpdateProg ⟨fl.pBase, b, role, fp, val⟩) 289
      fl.btL.OwnsAddr fun _ t => BtStepPost fl w b role insCount
        (btreeUpdate (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl fp val)
        (if (mapFn fp).isSome then Function.update mapFn fp (some val) else mapFn) s₀ t :=
  (fastBTreeUpdateProg_framedTriple (args := ⟨fl.pBase, b, role, fp, val⟩)
    hwf hr rfl hb hrole hins hrep hv_sl hfp hval).weaken Set.subset_union_right
    fun _ _ ⟨hwt, hfr, hrt, hrep', hv', hoth, hsl⟩ hm =>
      ⟨hwt, hfr, hrt, hrep', hv', hoth,
        extractFastMeta_congr_bt hr.1 hrole (hm.mono Set.subset_union_right)
          fun s hs _ _ => hsl s hs, fun s hs _ => hsl s hs⟩

private theorem fastBTreeInsert_step_frame {insCount role fp val : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : b < numBucketsWhp fl.N) (hrole : role < 3) (hins : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_sl : ValidWhpSlice fl.N insCount sl mapFn)
    (hfp : fp < 2 ^ fpBitsWhp fl.N) (hval : val < 2 ^ valLaneBitsWhp fl.N) :
    Memory.FramedTriple w s₀ (fastBTreeInsertProg ⟨fl.pBase, b, role, fp, val⟩) 2441
      fl.btL.OwnsAddr fun _ t => BtStepPost fl w b role (insCount + 1)
        (btreeInsert (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl fp val)
        (Function.update mapFn fp (some val)) s₀ t :=
  (fastBTreeInsertProg_framedTriple (args := ⟨fl.pBase, b, role, fp, val⟩)
    hwf hr rfl hb hrole hins hrep hv_sl hfp hval).weaken (fun _ h => h)
    fun _ _ ⟨hwt, hfr, hrt, hrep', hv', hoth, hsl⟩ hm =>
      ⟨hwt, hfr, hrt, hrep', hv', hoth, extractFastMeta_congr_bt hr.1 hrole hm hsl,
        fun s hs hlt => hsl s hs (show s ≠ 16 * b + 6 + 2 * role by omega)
          (show s ≠ 16 * b + 7 + 2 * role by omega)⟩

private theorem valid_upd_of_some {N ins fp v₀ v₁ : ℕ} {sl : BTreeSlice}
    {mb : ℕ → Option ℕ} (hhit : mb fp = some v₀)
    (hv : ValidWhpSlice N ins sl
      (if (mb fp).isSome then Function.update mb fp (some v₁) else mb)) :
    ValidWhpSlice N ins sl (Function.update mb fp (some v₁)) := by
  simpa only [hhit, Option.isSome_some, ↓reduceIte] using hv

private theorem mapB_upd_fwd {mapB : ℕ → ℕ → Option ℕ} {b' fp fp' l' : ℕ}
    (hhit : mapB b fp = some lastLoc) (hne : ¬(b' = b ∧ l' = lastLoc))
    (h : mapB b' fp' = some l') :
    Function.update mapB b (Function.update (mapB b) fp (some delLoc)) b' fp' = some l' := by
  by_cases hb : b' = b
  · subst hb
    have hf : fp' ≠ fp := fun he => hne ⟨rfl, Option.some.inj (h.symm.trans (he ▸ hhit))⟩
    rwa [Function.update_self, Function.update_of_ne hf]
  · rwa [Function.update_of_ne hb]

private theorem mapB_upd_cases {mapB : ℕ → ℕ → Option ℕ} {b' fp fp' l' : ℕ}
    (h : Function.update mapB b (Function.update (mapB b) fp (some delLoc)) b' fp' = some l') :
    (b' = b ∧ fp' = fp ∧ l' = delLoc) ∨ (¬(b' = b ∧ fp' = fp) ∧ mapB b' fp' = some l') := by
  by_cases hb : b' = b
  · subst hb
    rw [Function.update_self] at h
    by_cases hf : fp' = fp
    · rw [hf, Function.update_self] at h
      exact Or.inl ⟨rfl, hf, (Option.some.inj h).symm⟩
    · exact Or.inr ⟨fun hc => hf hc.2, by rwa [Function.update_of_ne hf] at h⟩
  · exact Or.inr ⟨fun hc => hb hc.1, by rwa [Function.update_of_ne hb] at h⟩

private theorem shadow_map_upd {mb sm : ℕ → Option ℕ} {fp shPos : ℕ}
    (hlast : ¬(lastLoc < shPos)) (hmb : mb fp = some lastLoc)
    (heq : ∀ fp', sm fp' = match mb fp' with
      | some l' => if l' < shPos then some l' else none | none => none) (fp' : ℕ) :
    BlockPoolCell.updIf (delLoc < shPos) sm fp (some delLoc) fp' =
      match Function.update mb fp (some delLoc) fp' with
      | some l' => if l' < shPos then some l' else none | none => none := by
  by_cases hfe : fp' = fp
  · subst fp'
    unfold BlockPoolCell.updIf
    rw [Function.update_self]
    dsimp only
    split_ifs
    · exact Function.update_self fp (some delLoc) sm
    · rw [heq fp, hmb]
      exact ite_eq_right hlast
  · rw [BlockPoolCell.updIf_of_ne hfe, Function.update_of_ne hfe, heq fp']

private theorem tryInvPop_of_b {m₀ m₁ : ℕ → ℕ} {fm₀ fm₁ : FastEpochMeta}
    {mapB₁ : ℕ → ℕ → Option ℕ} {slT : BTreeSlice} {tm : ℕ → Option ℕ}
    {hs₀ : ∀ b' < numBucketsWhp fl.N, fm₀.bktSalt b' < sMaxWhp fl.c fl.N}
    (hct : RelocMetaCore fm₀ fm₁) (htb : fm₀.tryBkt = b) (hb : b < numBucketsWhp fl.N)
    (hsub : fm₀.subStep < qEpochWhp fl.N / 2) (hsc : fm₀.shadowCode b = 0)
    (hs_t : fm₁.trySalt < sMaxWhp fl.c fl.N) (htp : fm₁.tryPos ≤ bp.bktCount b)
    (hbd : 4 * fm₁.tryIns + 5 * (bp.bktCount b - 1 - fm₁.tryPos) ≤ 20 * slabScale fl.N ^ 12)
    (hrT : (fl.btL.toSliceRef b (tryRoleOf (fm₀.curRole b))).MemRep fl.btL.nSlice slT m₁)
    (hvT : ValidWhpSlice fl.N fm₁.tryIns slT tm)
    (hmap : HoleTryMapOk fl bp θ_bkt θ_fp m₀ b fm₁.tryPos b lastLoc
      ⟨fm₀.bktSalt b, hs₀ b hb⟩ ⟨fm₁.trySalt, hs_t⟩ (mapB₁ b) tm)
    (hs₁ : ∀ b' < numBucketsWhp fl.N, fm₁.bktSalt b' < sMaxWhp fl.c fl.N) :
    HoleTryInv fl bp θ_bkt θ_fp m₀ m₁ fm₁ b lastLoc true mapB₁ hs₁ := fun _ => by
  have htb1 : fm₁.tryBkt = b := hct.tryBkt.trans htb
  have hsb : (⟨fm₁.bktSalt b, hs₁ b hb⟩ : Fin (sMaxWhp fl.c fl.N)) = ⟨fm₀.bktSalt b, hs₀ b hb⟩ :=
    Fin.ext (congrFun hct.bktSalt b)
  simp only [htb1, hct.subStep, congrFun hct.shadowCode b, congrFun hct.curRole b,
    and_self, ↓reduceIte]
  exact ⟨hsub, hb, hs_t, htp, hsc, hbd, slT, tm, hrT, hvT, by rwa [hsb]⟩

private theorem relocBTree_try_upd_ok {m₀ m₁ : ℕ → ℕ} {fm₀ fm₁ : FastEpochMeta}
    {slT' : BTreeSlice} {tm : ℕ → Option ℕ} (uLast : Fin fl.U)
    {hs₀ : ∀ b' < numBucketsWhp fl.N, fm₀.bktSalt b' < sMaxWhp fl.c fl.N}
    {hs_t : fm₀.trySalt < sMaxWhp fl.c fl.N}
    (hct : RelocMetaCore fm₀ fm₁) (htb : fm₀.tryBkt = b) (hb : b < numBucketsWhp fl.N)
    (hts : fm₁.trySalt = fm₀.trySalt) (htp_eq : fm₁.tryPos = fm₀.tryPos)
    (hsub : fm₀.subStep < qEpochWhp fl.N / 2) (htp : fm₀.tryPos ≤ bp.bktCount b)
    (hsc : fm₀.shadowCode b = 0)
    (hbd : 4 * fm₁.tryIns + 5 * (bp.bktCount b - 1 - fm₀.tryPos) ≤ 20 * slabScale fl.N ^ 12)
    (hdel_lt : delLoc < lastLoc) (hdl_tp : delLoc < fm₀.tryPos)
    (hkey_del : fastKeyAt fl bp θ_bkt m₀ b delLoc = uLast.val)
    (hkey_last : fastKeyAt fl bp θ_bkt m₀ b lastLoc = uLast.val)
    (hmb_L : mapBTree b (fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.bktSalt b, hs₀ b hb⟩ uLast) = some lastLoc)
    (hmap : HoleTryMapOk fl bp θ_bkt θ_fp m₀ b fm₀.tryPos b delLoc
      ⟨fm₀.bktSalt b, hs₀ b hb⟩ ⟨fm₀.trySalt, hs_t⟩ (mapBTree b) tm)
    (hfp_last : tm (fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.trySalt, hs_t⟩ uLast) = some lastLoc ∨
      tm (fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.trySalt, hs_t⟩ uLast) = none)
    (hrT' : (fl.btL.toSliceRef b (tryRoleOf (fm₀.curRole b))).MemRep fl.btL.nSlice slT' m₁)
    (hvT' : ValidWhpSlice fl.N fm₁.tryIns slT'
      (Function.update tm (fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.trySalt, hs_t⟩ uLast) (some delLoc)))
    (hs₁ : ∀ b' < numBucketsWhp fl.N, fm₁.bktSalt b' < sMaxWhp fl.c fl.N) :
    HoleTryInv fl bp θ_bkt θ_fp m₀ m₁ fm₁ b lastLoc true
      (Function.update mapBTree b (Function.update (mapBTree b)
        (fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.bktSalt b, hs₀ b hb⟩ uLast) (some delLoc))) hs₁ := by
  set fpT := fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.trySalt, hs_t⟩ uLast
  refine tryInvPop_of_b (hs₀ := hs₀) hct htb hb hsub hsc (hts ▸ hs_t) (htp_eq ▸ htp)
    (htp_eq ▸ hbd) hrT' hvT' ?_ hs₁
  have hst : (⟨fm₁.trySalt, hts ▸ hs_t⟩ : Fin (sMaxWhp fl.c fl.N)) = ⟨fm₀.trySalt, hs_t⟩ :=
    Fin.ext hts
  rw [htp_eq, hst]
  refine ⟨fun fp' l' hm => ?_, fun l' hlt' hne_l u' hk' hmb' => ?_⟩
  · by_cases hfe : fp' = fpT
    · rw [hfe, Function.update_self] at hm
      obtain rfl := Option.some.inj hm
      exact ⟨hdl_tp, fun h => hdel_lt.ne h.2, uLast, hkey_del,
        by rw [Function.update_self, Function.update_self], hfe.symm⟩
    · obtain ⟨hlt', _, u', hk', hmb', hf'⟩ :=
        hmap.1 fp' l' (by rwa [Function.update_of_ne hfe] at hm)
      have hnl : l' ≠ lastLoc := fun he =>
        hfe (hf'.symm.trans (congrArg _ (Fin.ext ((he ▸ hk').symm.trans hkey_last))))
      exact ⟨hlt', fun h => hnl h.2, u', hk', mapB_upd_fwd hmb_L (fun h => hnl h.2) hmb', hf'⟩
  · rcases mapB_upd_cases hmb' with ⟨_, _, rfl⟩ | ⟨_, hmb0⟩
    · rw [Fin.ext (hk'.symm.trans hkey_del), Function.update_self]
    · by_cases hdl : l' = delLoc
      · rw [hdl] at hk' ⊢
        rw [Fin.ext (hk'.symm.trans hkey_del), Function.update_self]
      · have htu := hmap.2 l' hlt' (fun h => hdl h.2) u' hk' hmb0
        have hne : fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.trySalt, hs_t⟩ u' ≠ fpT := fun hf =>
          hfp_last.elim (fun hs => hne_l ⟨rfl, Option.some.inj (htu.symm.trans (hf ▸ hs))⟩)
            (fun hn => Option.some_ne_none _ (htu.symm.trans (hf ▸ hn)))
        rwa [Function.update_of_ne hne]

private theorem tryStep_noop {c fp_L : ℕ} {s₀ : Memory.State} (uLast : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hdel : delLoc < lastLoc)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp s₀.mem (extractFastMeta fl s₀.mem) b delLoc
      false curTr oldTr mapCur mapOld mapBTree)
    (hskip : (extractFastMeta fl s₀.mem).tryAct = 1 →
      (extractFastMeta fl s₀.mem).tryBkt ≠ b ∨ ¬(delLoc < (extractFastMeta fl s₀.mem).tryPos)) :
    Memory.FramedTriple w s₀ (pure ()) c (fastRelocBTreeFrame fl) fun _ t =>
      TryStepPost fl bp w b delLoc lastLoc fp_L θ_bkt θ_fp uLast mapBTree s₀ t :=
  (Memory.FramedTriple.pure ⟨hwf, rfl, hr, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ h => h, .of_eq rfl, rfl, fun ⟨hmb_L, _, _, _⟩ => ⟨Or.inl ⟨rfl, rfl⟩, fun _ =>
    reloc_tryInvPop_of_unchanged ht (fun _ _ _ h => h)
      (fun hta _ _ l' hlt _ hmb =>
        have hnl : ¬((extractFastMeta fl s₀.mem).tryBkt = b ∧ l' = lastLoc) := fun ⟨h1, h2⟩ =>
          (hskip hta).elim (· h1) (· (hdel.trans (h2 ▸ hlt)))
        ⟨hnl, mapB_upd_fwd hmb_L hnl hmb⟩)
      (fun hta _ _ l' hlt _ hmb =>
        have hnd : ¬((extractFastMeta fl s₀.mem).tryBkt = b ∧ l' = delLoc) := fun ⟨h1, h2⟩ =>
          (hskip hta).elim (· h1) (· (h2 ▸ hlt))
        ⟨hnd, (mapB_upd_cases hmb).elim (fun ⟨h1, _, h3⟩ => absurd ⟨h1, h3⟩ hnd) And.right⟩)⟩⟩
    ).mono (Nat.zero_le _) fun _ _ => id

private theorem tryStep_ins_or_adv {s₀ : Memory.State} {slT : BTreeSlice} {tm : ℕ → Option ℕ}
    (uLast : Fin fl.U) (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : b < numBucketsWhp fl.N) (hcnt : bp.bktCount b ≤ capMaxWhp fl.N)
    (hlast : bp.bktCount b = lastLoc + 1) (hdel : delLoc < lastLoc)
    (hs₀ : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl s₀.mem).bktSalt b' < sMaxWhp fl.c fl.N)
    (hact : (extractFastMeta fl s₀.mem).tryAct = 1 ∧ (extractFastMeta fl s₀.mem).tryBkt = b)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hs : (extractFastMeta fl s₀.mem).trySalt < sMaxWhp fl.c fl.N)
    (htp : (extractFastMeta fl s₀.mem).tryPos ≤ bp.bktCount b)
    (hsc : (extractFastMeta fl s₀.mem).shadowCode b = 0)
    (hbd : 4 * (extractFastMeta fl s₀.mem).tryIns +
      5 * (bp.bktCount b - (extractFastMeta fl s₀.mem).tryPos) ≤ 20 * slabScale fl.N ^ 12)
    (hrT : (fl.btL.toSliceRef b (tryRoleOf ((extractFastMeta fl s₀.mem).curRole b))).MemRep
      fl.btL.nSlice slT s₀.mem)
    (hvT : ValidWhpSlice fl.N (extractFastMeta fl s₀.mem).tryIns slT tm)
    (hmap : HoleTryMapOk fl bp θ_bkt θ_fp s₀.mem b (extractFastMeta fl s₀.mem).tryPos b delLoc
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, hs₀ b hb⟩
      ⟨(extractFastMeta fl s₀.mem).trySalt, hs⟩ (mapBTree b) tm)
    (hnlt : ¬(lastLoc < (extractFastMeta fl s₀.mem).tryPos))
    (hdl : delLoc < (extractFastMeta fl s₀.mem).tryPos) :
    let fm₀ := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm₀.curRole b)
    let fpT := fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.trySalt, hs⟩ uLast
    Memory.FramedTriple w s₀
      (do
        let (hit, _loc) ← fastBTreeLookupProg ⟨fl.pBase, b, tRole, fpT⟩
        if hit = 1 then advanceTrySaltProg fl.pBase
        else do
          let nCap ← Memory.read (fl.pBase + 0)
          fastBTreeInsertProg ⟨fl.pBase, b, tRole, fpT, delLoc⟩
          let ti ← fastReadMetaProg (fl.pBase, 2)
          if ti < nCap then fastWriteMetaProg ((fl.pBase, 2), ti + 1) else pure ())
      (277 + ((2441 + (2 + 2)) + 1)) (fastRelocBTreeFrame fl) fun _ t =>
        TryStepPost fl bp w b delLoc lastLoc
          (fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.bktSalt b, hs₀ b hb⟩ uLast)
          θ_bkt θ_fp uLast mapBTree s₀ t := by
  dsimp only
  set fpT := fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).trySalt, hs⟩ uLast
  have htlt := (tryRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)).1
  have hins : (extractFastMeta fl s₀.mem).tryIns ≤ 8 * slabScale fl.N ^ 12 := by omega
  have hlk := fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, b, _, fpT⟩) hr rfl hb htlt hins
    hrT hvT (fpHash_lt _ _ _ _ _ _)
  framed_triple_step
  dsimp only
  rcases hhit : tm fpT with _ | wLoc <;> dsimp only
  · rw [ite_eq_right Nat.zero_ne_one]
    have hti_N := ins_lt_N hr.1 hins
    have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    framed_triple_step
    refine (fastBTreeInsert_step_frame hwf hr hb htlt hins hrT hvT (fpHash_lt _ _ _ _ _ _)
      (delLoc_lt_valLane hcnt hlast hdel)).call (c₂ := 2 + 2) Set.subset_union_left
      fun _ s₁ ⟨hw₁, hf₁, hr₁, hrT₁, hvT₁, hoth₁, hfm₁, hsl₁⟩ _ => ?_
    have hm2 := fastReadMetaProg_framedTriple hr₁ (by decide : 2 < 18)
    framed_triple_step
    rw [(param_NM hr).1, show s₁.mem (fl.metaBase + 2) = (extractFastMeta fl s₀.mem).tryIns from
      congrArg FastEpochMeta.tryIns hfm₁, ite_eq_left hti_N]
    refine (writeMeta_scalar_step hr₁ hw₁ (off := 2) (Or.inl rfl)
      ((Nat.succ_le_of_lt hti_N).trans_lt (hr₁.1.fits_U.of_le hr₁.1.N_le_U))).weaken
      (fun _ ha => Or.inr (Or.inl ha)) fun _ t ⟨hw₂, hf₂, hr₂, hsl₂, hbt₂, hfm₂⟩ _ => ?_
    refine ⟨hw₂, hf₂.trans hf₁, hr₂, bktSlotsPres_trans hsl₁ (fun s h1 h2 => hsl₂ s h1 (by omega)),
      fun b' hb' r' hr' hne sl hp => hbt₂ b' hb' r' hr' sl (hoth₁ b' hb' r' hr' hne sl hp), ?_⟩
    rw [hfm₂, hfm₁, setScalarMeta, ite_eq_left (rfl : 2 = 2)]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun ⟨hmb, hkd, hkl, _⟩ =>
      ⟨Or.inl ⟨rfl, rfl⟩, fun hs₁ => relocBTree_try_upd_ok (hs₀ := hs₀)
        (fm₁ := { extractFastMeta fl s₀.mem with tryIns := (extractFastMeta fl s₀.mem).tryIns + 1 })
        uLast ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hact.2 hb rfl rfl hsub htp hsc (by
          dsimp only
          omega) hdel hdl hkd hkl hmb hmap (Or.inr hhit) (hbt₂ b hb _ htlt _ hrT₁) hvT₁ hs₁⟩⟩
  · rw [ite_eq_left rfl]
    obtain ⟨hwl_lt, hwl_ne, wKey, hwk, _, hwf_k⟩ := hmap.1 _ wLoc hhit
    refine ((advanceTrySaltProg_framedTriple hwf hr (hact.2.symm ▸ hb)).frame_mono
      (S' := fastRelocBTreeFrame fl) fun _ ha => ha.imp Or.inl id).mono (by omega)
      fun _ t ⟨hwt, hfr, hrt, hsl, hfm, hrZ, hvZ, hoth⟩ => ?_
    unfold capMaxWhp at hcnt
    refine ⟨hwt, hfr, hrt, hsl, hact.2 ▸ hoth, ?_⟩
    rw [hfm]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun ⟨_, _, hkl, hkne⟩ =>
      ⟨Or.inr ⟨hact.1, hact.2, hdl, by omega, rfl, rfl, rfl, hs, wLoc, wKey, uLast, by omega,
        fun h => hwl_ne ⟨rfl, h⟩, fun he => hkne wLoc (by omega) (fun h => hwl_ne ⟨rfl, h⟩)
          (hwk.trans (congrArg Fin.val he)), hwk, hkl, hwf_k⟩,
       fun hs₁ => tryInvPop_of_b (hs₀ := hs₀)
        (fm₁ := { extractFastMeta fl s₀.mem with trySalt := _, tryPos := 0, tryIns := 0 })
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hact.2 hb hsub hsc
        (show (if (extractFastMeta fl s₀.mem).trySalt + 1 < sMaxWhp fl.c fl.N then
          (extractFastMeta fl s₀.mem).trySalt + 1 else 0) < sMaxWhp fl.c fl.N by
          split_ifs <;> omega) (Nat.zero_le _)
        (show 4 * 0 + 5 * (bp.bktCount b - 1 - 0) ≤ 20 * slabScale fl.N ^ 12 by omega)
        (hact.2 ▸ hrZ) hvZ ⟨fun _ _ h => (by cases h), fun _ h => (Nat.not_lt_zero _ h).elim⟩ hs₁⟩⟩

private theorem fastRelocTryStep_of_hole {s₀ : Memory.State} (uLast : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hsf : FpSeedRep fl θ_fp s₀.mem)
    (hb : b < numBucketsWhp fl.N) (hcnt : bp.bktCount b ≤ capMaxWhp fl.N)
    (hlast : bp.bktCount b = lastLoc + 1) (hdel : delLoc < lastLoc)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp s₀.mem (extractFastMeta fl s₀.mem) b delLoc
      false curTr oldTr mapCur mapOld mapBTree) :
    let fm₀ := extractFastMeta fl s₀.mem
    Memory.FramedTriple w s₀
      (fastRelocTryStepProg ⟨fl.pBase, b, fm₀.curRole b, delLoc, lastLoc, uLast.val⟩)
      (2743 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) (fastRelocBTreeFrame fl) fun _ t =>
        TryStepPost fl bp w b delLoc lastLoc
          (fpHash fl.c fl.U fl.N θ_fp ⟨fm₀.bktSalt b, (ht.bkt_meta_bounds b hb).bktSalt_lt⟩ uLast)
          θ_bkt θ_fp uLast mapBTree s₀ t := by
  dsimp only
  set fm₀ := extractFastMeta fl s₀.mem
  let hs₀ (b') (hb' : b' < numBucketsWhp fl.N) := (ht.bkt_meta_bounds b' hb').bktSalt_lt
  have hm6 := fastReadMetaProg_framedTriple hr (by decide : 6 < 18)
  have hm7 := fastReadMetaProg_framedTriple hr (by decide : 7 < 18)
  have hm9 := fastReadMetaProg_framedTriple hr (by decide : 9 < 18)
  unfold fastRelocTryStepProg
  dsimp only
  refine Memory.FramedTriple.mono (c := 2 + (2 + (2 + (2 + ((12 + 2 * dTabWhp fl.c *
    (cTabWhp fl.c + 2)) + (0 + (277 + ((2441 + (2 + 2)) + 1)))))))) ?_ (by omega) fun _ _ => id
  iterate 3 framed_triple_step
  by_cases hact : s₀.mem (fl.metaBase + 6) = 1 ∧ s₀.mem (fl.metaBase + 7) = b
  · rw [ite_eq_left hact]
    have hact' : fm₀.tryAct = 1 ∧ fm₀.tryBkt = b := hact
    have hto := ht.try_ok hact'.1
    rw [hact'.2] at hto
    obtain ⟨hsub, _, hs, htp, hsc, hbd, slT, tm, hrT, hvT, hmap⟩ := hto
    simp only [Bool.false_eq_true, false_and, ↓reduceIte] at hbd
    have hm8 := fastReadMetaProg_framedTriple hr (by decide : 8 < 18)
    have hfp := fastFpHashProg_framedTriple hr hsf ⟨fm₀.trySalt, hs⟩ uLast
    have htr := tryRoleProg_ft (w := w) (r := fm₀.curRole b) (s := s₀)
    iterate 3 framed_triple_step
    by_cases hlt : lastLoc < s₀.mem (fl.metaBase + 9)
    · rw [ite_eq_left hlt]
      refine ((fastBTreeUpdate_step_frame hwf hr hb (tryRoleOf_lt_and_ne _).1
        (show fm₀.tryIns ≤ 8 * slabScale fl.N ^ 12 by omega) hrT hvT (fpHash_lt _ _ _ _ _ _)
        (delLoc_lt_valLane hcnt hlast hdel)).frame_mono (S' := fastRelocBTreeFrame fl)
        Set.subset_union_left).mono (by omega)
        fun _ t ⟨hwt, hfr, hrt, hrT', hvT', hoth, hfm, hsl⟩ => ?_
      refine ⟨hwt, hfr, hrt, hsl, hoth, ?_⟩
      rw [show extractFastMeta fl t.mem = fm₀ from hfm]
      exact ⟨.of_eq rfl, rfl, fun ⟨hmb, hkd, hkl, _⟩ =>
        let hlt_t := hmap.2 lastLoc hlt (fun h => hdel.ne' h.2) uLast hkl hmb
        ⟨Or.inl ⟨rfl, rfl⟩, fun hs₁ => relocBTree_try_upd_ok (hs₀ := hs₀) uLast (.of_eq rfl) hact'.2
          hb rfl rfl hsub htp hsc (by omega) hdel (hdel.trans hlt) hkd hkl hmb hmap (Or.inl hlt_t)
          hrT' (valid_upd_of_some hlt_t hvT') hs₁⟩⟩
    · rw [ite_eq_right hlt]
      by_cases hdl : delLoc < s₀.mem (fl.metaBase + 9)
      · rw [ite_eq_left hdl]
        exact tryStep_ins_or_adv uLast hwf hr hb hcnt hlast hdel hs₀ hact' hsub hs htp hsc hbd
          hrT hvT hmap hlt hdl
      · rw [ite_eq_right hdl]
        exact tryStep_noop uLast hwf hr hdel ht fun _ => Or.inr hdl
  · rw [ite_eq_right hact]
    exact tryStep_noop uLast hwf hr hdel ht fun h1 => Or.inl fun h2 => hact ⟨h1, h2⟩

private theorem shadow_pre_of_try {m₀ m₁ : ℕ → ℕ} (hb : b < numBucketsWhp fl.N)
    (hlast : bp.bktCount b = lastLoc + 1)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hcore : RelocMetaCore (extractFastMeta fl m₀) (extractFastMeta fl m₁))
    (hsi : (extractFastMeta fl m₁).shadowIns = (extractFastMeta fl m₀).shadowIns)
    (hoth : BtOtherPres fl b (tryRoleOf ((extractFastMeta fl m₀).curRole b)) m₀ m₁)
    (hsc : (extractFastMeta fl m₁).shadowCode b ≠ 0) :
    (extractFastMeta fl m₁).shadowIns b ≤ 8 * slabScale fl.N ^ 12 ∧
    ¬(lastLoc < (extractFastMeta fl m₁).shadowCode b - 1) ∧
    FastShadowSliceOk fl m₁ b ((extractFastMeta fl m₁).curRole b)
      ((extractFastMeta fl m₁).shadowIns b) ((extractFastMeta fl m₁).shadowCode b - 1)
      (mapBTree b) := by
  have hsc_eq := congrFun hcore.shadowCode b
  obtain ⟨h1, _, h3, _, slS, sm, hrS, hvS, heq⟩ := ht.shadow b hb (hsc_eq ▸ hsc)
  obtain ⟨_, _, htr_ns⟩ := tryRoleOf_lt_and_ne ((extractFastMeta fl m₀).curRole b)
  rw [hsc_eq, congrFun hsi b, congrFun hcore.curRole b]
  exact ⟨by omega, by omega, slS, sm,
    hoth b hb _ (shadowRoleOf_lt_and_ne _).1 (Or.inr htr_ns.symm) _ hrS, hvS, heq⟩

private theorem reloc_shadow_step_ft {m₀ : ℕ → ℕ} {s₁ : Memory.State} {fp : ℕ}
    (hwf : Memory.WellFormed w s₁) (hr : FastLayoutReady w fl s₁)
    (hb : b < numBucketsWhp fl.N) (hcnt : bp.bktCount b ≤ capMaxWhp fl.N)
    (hlast : bp.bktCount b = lastLoc + 1) (hdel : delLoc < lastLoc)
    (hfp : fp < 2 ^ fpBitsWhp fl.N) (hval : delLoc < 2 ^ valLaneBitsWhp fl.N)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hc₁ : RelocMetaCore (extractFastMeta fl m₀) (extractFastMeta fl s₁.mem))
    (hsi₁ : (extractFastMeta fl s₁.mem).shadowIns = (extractFastMeta fl m₀).shadowIns)
    (hoth₁ : BtOtherPres fl b (tryRoleOf ((extractFastMeta fl m₀).curRole b)) m₀ s₁.mem) :
    let fm₀ := extractFastMeta fl m₀
    let fm₁ := extractFastMeta fl s₁.mem
    Memory.FramedTriple w s₁ (drainOldShadowMaintProg ⟨fl.pBase, b, fp, delLoc, 0⟩) 2473
      fl.btL.OwnsAddr fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₁.mem t.mem ∧
        BtOtherPres fl b (shadowRoleOf (fm₀.curRole b)) s₁.mem t.mem ∧
        RelocMetaCore fm₀ (extractFastMeta fl t.mem) ∧
        (∃ si', extractFastMeta fl t.mem = { fm₁ with shadowIns := si' } ∧
          (∀ b' ≠ b, si' b' = fm₀.shadowIns b') ∧ si' b ≤ fm₀.shadowIns b + 1 ∧
          (fm₀.shadowCode b = 0 ∨ ¬(delLoc < fm₀.shadowCode b - 1) → si' b = fm₀.shadowIns b)) ∧
        (fm₀.shadowCode b ≠ 0 → mapBTree b fp = some lastLoc →
          FastShadowSliceOk fl t.mem b (fm₀.curRole b) ((extractFastMeta fl t.mem).shadowIns b)
            (fm₀.shadowCode b - 1) (Function.update (mapBTree b) fp (some delLoc))) := by
  dsimp only
  have hcr := congrFun hc₁.curRole b
  have hsc_eq := congrFun hc₁.shadowCode b
  have hpre := shadow_pre_of_try hb hlast ht hc₁ hsi₁ hoth₁
  have hdl_N : delLoc < fl.N := by
    unfold capMaxWhp at hcnt
    exact ins_lt_N hr.1 (by omega)
  by_cases hc : (extractFastMeta fl s₁.mem).shadowCode b ≠ 0 ∧
      delLoc < (extractFastMeta fl s₁.mem).shadowCode b - 1
  · obtain ⟨hsi, hnlt, slS, sm, hrS, hvS, heq⟩ := hpre hc.1
    refine (drainOldShadowMaintProg_framedTriple (args := ⟨fl.pBase, b, fp, delLoc, 0⟩)
      hwf hr rfl hb (fun _ _ _ => ⟨hsi, hrS, hvS, hfp, hval⟩)).weaken
      (Set.union_subset (fun _ h => h) Set.subset_union_left)
      fun _ t ⟨hwt, hfr, hrt, hsl, hoth, hpost⟩ _ => ?_
    have hlt1 : delLoc + 1 < (extractFastMeta fl s₁.mem).shadowCode b := by omega
    simp only [hc.1, hdl_N, hlt1, and_self, ↓reduceIte] at hpost
    obtain ⟨hfm, hrS', hvS'⟩ := hpost
    exact ⟨hwt, hfr, hrt, fun s hs hl => hsl s hs (by omega), hcr ▸ hoth,
      by
        rw [hfm]
        exact hc₁.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, hfm, fun b' hn => (Function.update_of_ne hn ..).trans (congrFun hsi₁ b'),
        by simp only [Function.update_self, hsi₁, le_refl], fun _ => by omega⟩,
      fun _ hmb => ⟨_, _, hcr ▸ hrS', by simpa only [hfm, Function.update_self] using hvS',
        fun fp' => by
          rw [← hsc_eq]
          have h := shadow_map_upd (delLoc := delLoc) hnlt hmb heq fp'
          rwa [BlockPoolCell.updIf, ite_eq_left hc.2] at h⟩⟩
  · have hthr : ¬(6 * slabScale fl.N ^ 12 ≤ 0) :=
      Nat.not_le.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (slabScale_pos fl.N)))
    refine (drainOldShadowMaintProg_framedTriple (args := ⟨fl.pBase, b, fp, delLoc, 0⟩)
      (slSh := zeroBTreeSlice) (shMap := fun _ => none) hwf hr rfl hb
      (fun h1 _ h2 => absurd ⟨h1, Nat.lt_sub_of_add_lt h2⟩ hc)).weaken
      (Set.union_subset (fun _ h => h) Set.subset_union_left)
      fun _ t ⟨hwt, hfr, hrt, hsl, hoth, hpost⟩ _ => ?_
    have hts : t = s₁ := by
      simp only [hthr, ↓reduceIte] at hpost
      split_ifs at hpost
      · exact hpost
      · exact absurd ⟨‹_›, by omega⟩ hc
      · exact hpost
    subst t
    exact ⟨hwt, hfr, hrt, fun s hs hl => hsl s hs (by omega), hcr ▸ hoth, hc₁,
      ⟨_, rfl, fun b' _ => congrFun hsi₁ b', hsi₁ ▸ Nat.le_succ _, fun _ => congrFun hsi₁ b⟩,
      fun hsc0 hmb => let ⟨_, hnlt, slS, _, hrS, hvS, heq⟩ := hpre (hsc_eq.symm ▸ hsc0)
        ⟨slS, _, hcr ▸ hrS, hvS, fun fp' => by
          rw [← hsc_eq]
          have h := shadow_map_upd (delLoc := delLoc) hnlt hmb heq fp'
          rwa [BlockPoolCell.updIf, ite_eq_right
            (show ¬(delLoc < (extractFastMeta fl s₁.mem).shadowCode b - 1) by omega)] at h⟩⟩

private theorem cur_rep_after_try_shadow {m₀ m₁ m₂ : ℕ → ℕ} {role : ℕ} {sl : BTreeSlice}
    (hb : b < numBucketsWhp fl.N) (hrole : role < 3)
    (h1 : BtOtherPres fl b (tryRoleOf role) m₀ m₁)
    (h2 : BtOtherPres fl b (shadowRoleOf role) m₁ m₂)
    (hr : (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice sl m₀) :
    (fl.btL.toSliceRef b role).MemRep fl.btL.nSlice sl m₂ :=
  let ⟨_, hnc, _⟩ := tryRoleOf_lt_and_ne role
  h2 b hb role hrole (Or.inr (shadowRoleOf_lt_and_ne role).2.symm) sl
    (h1 b hb role hrole (Or.inr hnc.symm) sl hr)

private theorem btOther_ne3 {m₀ m₁ m₂ m₃ : ℕ → ℕ} {r₁ r₂ r₃ b' r : ℕ} {sl : BTreeSlice}
    (h1 : BtOtherPres fl b r₁ m₀ m₁) (h2 : BtOtherPres fl b r₂ m₁ m₂)
    (h3 : BtOtherPres fl b r₃ m₂ m₃) (hb' : b' < numBucketsWhp fl.N) (hne : b' ≠ b) (hr : r < 3)
    (hp : (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl m₀) :
    (fl.btL.toSliceRef b' r).MemRep fl.btL.nSlice sl m₃ :=
  h3 b' hb' r hr (Or.inl hne) sl
    (h2 b' hb' r hr (Or.inl hne) sl (h1 b' hb' r hr (Or.inl hne) sl hp))

private abbrev updMapB (mapB : ℕ → ℕ → Option ℕ) (b fp val : ℕ) : ℕ → ℕ → Option ℕ :=
  Function.update mapB b (Function.update (mapB b) fp (some val))

private theorem updMapB_self (mapB : ℕ → ℕ → Option ℕ) (b fp val : ℕ) :
    updMapB mapB b fp val b = Function.update (mapB b) fp (some val) :=
  Function.update_self ..

private theorem salt_lt_of_core {m₀ : ℕ → ℕ} {fm₁ : FastEpochMeta}
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hc : RelocMetaCore (extractFastMeta fl m₀) fm₁) :
    ∀ b' < numBucketsWhp fl.N, fm₁.bktSalt b' < sMaxWhp fl.c fl.N :=
  fun b' hb' => (congrFun hc.bktSalt b').trans_lt (ht.bkt_meta_bounds b' hb').bktSalt_lt

private theorem trie_rep_of_eq {r₀ r₁ : ℕ} {tr : BufTrie} {m : ℕ → ℕ} (h : r₁ = r₀)
    (hr : (fl.trieL.toBufRt r₀).MemRep tr m) : (fl.trieL.toBufRt r₁).MemRep tr m :=
  h ▸ hr

private theorem try_step_of_shadowIns {m₀ m₁ m₂ : ℕ → ℕ} {fm₀ fm₁ fm₂ : FastEpochMeta}
    {r₀ r : ℕ} {mapB₁ : ℕ → ℕ → Option ℕ}
    {hs₁ : ∀ b' < numBucketsWhp fl.N, fm₁.bktSalt b' < sMaxWhp fl.c fl.N}
    (htd : RelocTryDelta fl bp θ_bkt θ_fp m₀ b delLoc lastLoc fm₀ fm₁)
    (htry : HoleTryInv fl bp θ_bkt θ_fp m₀ m₁ fm₁ b lastLoc true mapB₁ hs₁)
    (hfm : ∃ si, fm₂ = { fm₁ with shadowIns := si })
    (hcr : fm₁.curRole b = r₀) (hne : tryRoleOf r₀ ≠ r) (hoth : BtOtherPres fl b r m₁ m₂)
    (hs₂ : ∀ b' < numBucketsWhp fl.N, fm₂.bktSalt b' < sMaxWhp fl.c fl.N) :
    RelocTryDelta fl bp θ_bkt θ_fp m₀ b delLoc lastLoc fm₀ fm₂ ∧
    HoleTryInv fl bp θ_bkt θ_fp m₀ m₂ fm₂ b lastLoc true mapB₁ hs₂ := by
  obtain ⟨_, rfl⟩ := hfm
  refine ⟨htd, fun hta => ?_⟩
  obtain ⟨h1, hb_t, hs_t, h2, h3, h4, slT, tm, hrT, hvT, hmap⟩ := htry hta
  exact ⟨h1, hb_t, hs_t, h2, h3, h4, slT, tm, hoth _ hb_t _ (tryRoleOf_lt_and_ne _).1
    (if h : fm₁.tryBkt = b then Or.inr (by rwa [h, hcr]) else Or.inl h) _ hrT, hvT, hmap⟩

private theorem relocBTree_bt_sound {m₀ : ℕ → ℕ} {fm₁ : FastEpochMeta} (uLast : Fin fl.U)
    (hb : b < numBucketsWhp fl.N) (hlast : bp.bktCount b = lastLoc + 1) (hdel : delLoc < lastLoc)
    (hkd : fastKeyAt fl bp θ_bkt m₀ b delLoc = uLast.val)
    (hkl : fastKeyAt fl bp θ_bkt m₀ b lastLoc = uLast.val)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp m₀ (extractFastMeta fl m₀) b delLoc false
      curTr oldTr mapCur mapOld mapBTree)
    (hcore : RelocMetaCore (extractFastMeta fl m₀) fm₁)
    (hmb_L : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl m₀).bktSalt b, (ht.bkt_meta_bounds b hb).bktSalt_lt⟩ uLast) =
      some lastLoc)
    (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) (fp' l' : ℕ)
    (hm : Function.update mapBTree b (Function.update (mapBTree b)
      (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl m₀).bktSalt b, (ht.bkt_meta_bounds b hb).bktSalt_lt⟩ uLast)
      (some delLoc)) b' fp' = some l') :
    l' < bp.bktCount b' ∧ ¬(b' = b ∧ l' = lastLoc) ∧ ∃ u' : Fin fl.U,
      fpHash fl.c fl.U fl.N θ_fp
        ⟨fm₁.bktSalt b', hcore.bktSalt.symm ▸ (ht.bkt_meta_bounds b' hb').bktSalt_lt⟩ u' = fp' ∧
      fastKeyAt fl bp θ_bkt m₀ b' l' = u'.val ∧
      (∀ b₁ l₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
        fastKeyAt fl bp θ_bkt m₀ b₁ l₁ ≠ u'.val) ∧
      (∀ b₂ l₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₂, l₂) →
        fastKeyAt fl bp θ_bkt m₀ b₂ l₂ ≠ u'.val) := by
  rcases mapB_upd_cases hm with ⟨rfl, rfl, rfl⟩ | ⟨hnf, hm0⟩
  · obtain ⟨_, _, _, _, hk₀, hd1, hd2⟩ := ht.bt_sound b' hb _ lastLoc hmb_L
    have hu := Fin.ext (hk₀.symm.trans hkl)
    exact ⟨by omega, fun h => hdel.ne h.2, uLast, fpHash_of_core ht hcore hb' _, hkd,
      hu ▸ hd1, hu ▸ hd2⟩
  · obtain ⟨hl', _, u', hf', hk', hd1, hd2⟩ := ht.bt_sound b' hb' fp' l' hm0
    refine ⟨hl', ?_, u', (fpHash_of_core ht hcore hb' u').trans hf', hk', hd1, hd2⟩
    rintro ⟨rfl, rfl⟩
    exact hnf ⟨rfl, hf'.symm.trans (congrArg _ (Fin.ext (hk'.symm.trans hkl)))⟩

private theorem relocBTree_post {s₀ s₁ s₂ t : Memory.State} {slB' : BTreeSlice} {fp_L : ℕ}
    (uLast : Fin fl.U)
    (hv : fl.Valid w s₀.frontier) (hsys : fl.sysL.StateInv bp slack s₀.mem)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₀.mem)
    (hsf : FpSeedRep fl θ_fp s₀.mem) (hb : b < numBucketsWhp fl.N)
    (hlast_eq : bp.bktCount b = lastLoc + 1) (hdel_lt : delLoc < lastLoc)
    (hkey_del : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = uLast.val)
    (hkey_last : fastKeyAt fl bp θ_bkt s₀.mem b lastLoc = uLast.val)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp s₀.mem (extractFastMeta fl s₀.mem) b delLoc
      false curTr oldTr mapCur mapOld mapBTree)
    (hfp : fp_L = fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (ht.bkt_meta_bounds b hb).bktSalt_lt⟩ uLast)
    (hcur_ne : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp uLast) ≠ some (b, lastLoc))
    (hold_ne : mapOld (fpReducedKey fl.c fl.U fl.N θ_fp uLast) ≠ some (b, lastLoc))
    (hkey_ne : ∀ loc' < lastLoc, loc' ≠ delLoc → fastKeyAt fl bp θ_bkt s₀.mem b loc' ≠ uLast.val)
    (hmod : Memory.Modifies (fastRelocBTreeFrame fl) s₀ t) (hsl : BktSlotsPres fl 5 s₀.mem t.mem)
    (hw₃ : Memory.WellFormed w t) (hfr : t.frontier = s₀.frontier) (hr₃ : FastLayoutReady w fl t)
    (hoth₁ : BtOtherPres fl b (tryRoleOf ((extractFastMeta fl s₀.mem).curRole b)) s₀.mem s₁.mem)
    (hoth₂ : BtOtherPres fl b (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)) s₁.mem s₂.mem)
    (hoth₃ : BtOtherPres fl b ((extractFastMeta fl s₀.mem).curRole b) s₂.mem t.mem)
    (hc₁ : RelocMetaCore (extractFastMeta fl s₀.mem) (extractFastMeta fl s₁.mem))
    (hc₂ : RelocMetaCore (extractFastMeta fl s₀.mem) (extractFastMeta fl s₂.mem))
    (hfm₃ : extractFastMeta fl t.mem = extractFastMeta fl s₂.mem)
    (hsi₂ : ∃ si', extractFastMeta fl s₂.mem = { extractFastMeta fl s₁.mem with shadowIns := si' } ∧
      (∀ b' ≠ b, si' b' = (extractFastMeta fl s₀.mem).shadowIns b') ∧
      si' b ≤ (extractFastMeta fl s₀.mem).shadowIns b + 1 ∧
      ((extractFastMeta fl s₀.mem).shadowCode b = 0 ∨
        ¬(delLoc < (extractFastMeta fl s₀.mem).shadowCode b - 1) →
        si' b = (extractFastMeta fl s₀.mem).shadowIns b))
    (htk : TryKeyCtx fl bp θ_bkt s₀.mem b delLoc lastLoc fp_L uLast mapBTree →
      RelocTryDelta fl bp θ_bkt θ_fp s₀.mem b delLoc lastLoc (extractFastMeta fl s₀.mem)
        (extractFastMeta fl s₁.mem) ∧
      ∀ hs₁ : (∀ b' < numBucketsWhp fl.N,
          (extractFastMeta fl s₁.mem).bktSalt b' < sMaxWhp fl.c fl.N),
        HoleTryInv fl bp θ_bkt θ_fp s₀.mem s₁.mem (extractFastMeta fl s₁.mem) b lastLoc true
          (updMapB mapBTree b fp_L delLoc) hs₁)
    (hshB : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0 → mapBTree b fp_L = some lastLoc →
      FastShadowSliceOk fl s₂.mem b ((extractFastMeta fl s₀.mem).curRole b)
        ((extractFastMeta fl s₂.mem).shadowIns b) ((extractFastMeta fl s₀.mem).shadowCode b - 1)
        (Function.update (mapBTree b) fp_L (some delLoc)))
    (hrB₃ : (fl.btL.toSliceRef b ((extractFastMeta fl s₀.mem).curRole b)).MemRep
      fl.btL.nSlice slB' t.mem)
    (hvB₃ : ValidWhpSlice fl.N ((extractFastMeta fl s₀.mem).curIns b) slB'
      (if (mapBTree b fp_L).isSome then Function.update (mapBTree b) fp_L (some delLoc)
      else mapBTree b)) :
    FastRelocLastOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t := by
  let mB := updMapB mapBTree b fp_L delLoc
  subst hfp
  obtain ⟨si', hfm₂, hsi_ne, hsi_b, hsi_eq⟩ := hsi₂
  have hsi_t := congrArg FastEpochMeta.shadowIns (hfm₃.trans hfm₂)
  have hcore := hc₂.trans (.of_eq hfm₃)
  obtain ⟨u₀, hk₀, htier⟩ := ht.complete b hb lastLoc (by omega) (fun h => hdel_lt.ne' h.2)
  rw [show u₀ = uLast from Fin.ext (hk₀.symm.trans hkey_last)] at htier
  have hmb_L := htier.elim (absurd · hcur_ne) (·.elim (absurd · hold_ne) id)
  obtain ⟨hsys', hN', hm1', hsb', hsf', htr', hio', hout', hpair', hkey'⟩ :=
    relocBTreeFrame_pres hv hsys hsb hsf hmod hsl
  obtain ⟨htd₁, htry₁⟩ := htk ⟨hmb_L, hkey_del, hkey_last, hkey_ne⟩
  obtain ⟨_, htr_nc, htr_ns⟩ := tryRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)
  obtain ⟨htd₂, htry₂⟩ := try_step_of_shadowIns htd₁ (htry₁ (salt_lt_of_core ht hc₁))
    ⟨si', hfm₂⟩ (congrFun hc₁.curRole b) htr_ns hoth₂ (salt_lt_of_core ht hc₂)
  obtain ⟨htd₃, htry₃⟩ := try_step_of_shadowIns htd₂ htry₂
    ⟨(extractFastMeta fl s₂.mem).shadowIns, hfm₃⟩ (congrFun hc₂.curRole b) htr_nc hoth₃
    (salt_lt_of_core ht hcore)
  obtain ⟨hov, hoc⟩ := reloc_old_unchanged uLast ht hkey_last hcore.subStep hcore.drainPos
    (fun _ => id) (fun _ => hold_ne)
  have hsne := shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)
  have hsn (b') (h) := (congrFun hsi_t b').trans (hsi_ne b' h)
  have hsi_le := (congrFun hsi_t b).trans_le hsi_b
  exact ⟨⟨hw₃, hfr, hr₃, hsys', hN', hm1', hsb', hsf', hout', .of_memRep (htr' _),
    .of_memRep (htr' _), hcore, ⟨hsn, hsi_le, fun h =>
      (congrFun hsi_t b).trans (hsi_eq (h.imp (congrFun hcore.shadowCode b).symm.trans id))⟩,
    htd₃, curTr, oldTr, mapCur, mapOld, mB,
    tierInvHole_reloc_update (mapB₁ := mB) uLast ht hkey' hkey_del hcore
      (htr' _ _ (trie_rep_of_eq hcore.curBufRole ht.cur_mem_rep)) ht.cur_valid
      (ht.cur_item_le.trans_eq (congrArg (· + slackCur) hcore.subStep.symm)) ht.cur_node_le
      (reloc_bufSound_unchanged uLast ht.cur_sound hkey_last hcur_ne)
      (htr' _ _ (trie_rep_of_eq (congrArg (1 - ·) hcore.curBufRole) ht.old_mem_rep)) hov hoc
      (fun b' hb' => by
        rw [congrFun hcore.curRole b', congrFun hcore.curIns b']
        rcases eq_or_ne b' b with rfl | hbb
        · exact ⟨_, hrB₃, by simpa only [mB, updMapB_self] using valid_upd_of_some hmb_L hvB₃⟩
        · exact let ⟨sl, hr0, hv0⟩ := ht.bt_valid b' hb'
            ⟨sl, btOther_ne3 hoth₁ hoth₂ hoth₃ hb' hbb (ht.bkt_meta_bounds b' hb').curRole_lt hr0,
              by simpa only [mB, updMapB, Function.update_of_ne hbb] using hv0⟩)
      (relocBTree_bt_sound uLast hb hlast_eq hdel_lt hkey_del hkey_last ht hcore hmb_L)
      (Or.inr (Or.inr fun _ => (congrArg (mB b) (fpHash_of_core ht hcore hb uLast)).trans
        (by simp only [mB, Function.update_self])))
      (fun b' hb' _ u' hne => Or.imp id (Or.imp id fun h3 =>
        (congrArg (mB b') (fpHash_of_core ht hcore hb' u')).trans (mapB_upd_fwd hmb_L hne h3)))
      (reloc_shadow_to_popCnt ht hcore hsn hsi_le (fun _ h => Function.update_of_ne h ..)
        (fun _ hb' h _ => btOther_ne3 hoth₁ hoth₂ hoth₃ hb' h (shadowRoleOf_lt_and_ne _).1)
        (fun hsc0 => let ⟨slS, sm, hrS, hvS, heq⟩ := hshB hsc0 hmb_L
          ⟨slS, sm, hoth₃ b hb _ hsne.1 (Or.inr hsne.2) _ hrS, by rwa [hfm₃],
            by simpa only [mB, updMapB_self] using heq⟩)) htry₃⟩, hio', hpair'⟩

/-- `Memory.FramedTriple` specification for `fastRelocBTreeProg`
(`cost ≤ 5532 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)`, `S = fastRelocBTreeFrame fl`): when neither
`mapCur` nor `mapOld` maps `uLast`'s reduced key to `(b, lastLoc)`, establishes `FastRelocLastOut`
(preserving `fl.sysL.StateInv`, `fl.io.ownedSet`, live `bpPairAt` values, and both hash seeds,
recording `BufRelocProv` on both buffer tries, and advancing `TierInvHole` from
`(b, delLoc, false)` to `(b, lastLoc, true)`). -/
theorem fastRelocBTreeProg_framedTriple {s₀ : Memory.State} (uLast : Fin fl.U)
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hsys : fl.sysL.StateInv bp slack s₀.mem)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₀.mem)
    (hsf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s₀.mem)
    (hb : b < numBucketsWhp fl.N) (hcnt : bp.bktCount b ≤ capMaxWhp fl.N)
    (hlast_eq : bp.bktCount b = lastLoc + 1) (hdel_lt : delLoc < lastLoc)
    (hkey_del : fastKeyAt fl bp θ_bkt s₀.mem b delLoc = uLast.val)
    (hkey_last : fastKeyAt fl bp θ_bkt s₀.mem b lastLoc = uLast.val)
    (ht : TierInvHoleWith slackCur fl bp θ_bkt θ_fp s₀.mem (extractFastMeta fl s₀.mem) b delLoc
      false curTr oldTr mapCur mapOld mapBTree)
    (hcur_ne : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp uLast) ≠ some (b, lastLoc))
    (hold_ne : mapOld (fpReducedKey fl.c fl.U fl.N θ_fp uLast) ≠ some (b, lastLoc))
    (hkey_ne : ∀ loc' < lastLoc, loc' ≠ delLoc → fastKeyAt fl bp θ_bkt s₀.mem b loc' ≠ uLast.val) :
    Memory.FramedTriple w s₀ (fastRelocBTreeProg ⟨fl.pBase, b, delLoc, lastLoc, uLast.val⟩)
      (5532 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)) (fastRelocBTreeFrame fl) fun _ t =>
        FastRelocLastOut slackCur fl bp w slack b delLoc lastLoc θ_bkt θ_fp s₀ t := by
  have hmb := ht.bkt_meta_bounds b hb
  set fp_L := fpHash fl.c fl.U fl.N θ_fp ⟨_, hmb.bktSalt_lt⟩ uLast
  have hdv := delLoc_lt_valLane hcnt hlast_eq hdel_lt
  obtain ⟨_, hrB, hvB⟩ := ht.bt_valid b hb
  unfold fastRelocBTreeProg
  dsimp only
  refine Memory.FramedTriple.mono (c := (7 + (7 + ((12 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) +
    ((2743 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + (2473 + 289))))) + 1) ?_ (by
    simp only [Nat.mul_assoc]
    omega) fun _ _ => id
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  framed_triple_step
  rw [(param_NM hr).2, ite_eq_left ⟨hb, hdel_lt⟩]
  have hl5 := readBktLane_ft hr rfl hb (by decide : 5 < 16) (readPacked_bktSalt_eq hb)
  have hl12 := readBktLane_ft hr rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb)
  have hfp := fastFpHashProg_framedTriple hr hsf ⟨_, hmb.bktSalt_lt⟩ uLast
  iterate 3 framed_triple_step
  exact (fastRelocTryStep_of_hole uLast hwf hr hsf hb hcnt hlast_eq hdel_lt ht).call subset_rfl
    fun _ _ ⟨hw₁, hf₁, hr₁, hsl₁, hoth₁, hc₁, hsi₁, htk⟩ hm₁ =>
    (reloc_shadow_step_ft (fp := fp_L) hw₁ hr₁ hb hcnt hlast_eq hdel_lt (fpHash_lt _ _ _ _ _ _) hdv
      ht hc₁ hsi₁ hoth₁).call Set.subset_union_left
      fun _ _ ⟨hw₂, hf₂, hr₂, hsl₂, hoth₂, hc₂, hsi₂, hshB⟩ hm₂ =>
      (fastBTreeUpdate_step_frame (fp := fp_L) hw₂ hr₂ hb hmb.curRole_lt hmb.curIns_le
        (cur_rep_after_try_shadow hb hmb.curRole_lt hoth₁ hoth₂ hrB) hvB (fpHash_lt _ _ _ _ _ _)
        hdv).weaken Set.subset_union_left
        fun _ _ ⟨hw₃, hf₃, hr₃, hrB₃, hvB₃, hoth₃, hfm₃, hsl₃⟩ hm₃ =>
          relocBTree_post uLast hr.1 hsys hsb hsf hb hlast_eq hdel_lt hkey_del hkey_last ht rfl
            hcur_ne hold_ne hkey_ne (hm₁.trans ((hm₂.trans hm₃).mono Set.subset_union_left))
            (bktSlotsPres_trans (bktSlotsPres_trans hsl₁ hsl₂) hsl₃) hw₃ (hf₃.trans (hf₂.trans hf₁))
            hr₃ hoth₁ hoth₂ hoth₃ hc₁ hc₂ hfm₃ hsi₂ htk hshB hrB₃ hvB₃

end RelocCtx

/-! ## Section 4: Parameter-Free `RealizesBounded .exact` Certificate -/

private def FastRelocTryPre (w : ℕ) (args : FastRelocTryArgs) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (θ_fp : FpSeed fl.c fl.U fl.N),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ FpSeedRep fl θ_fp s.mem ∧
    args.b < numBucketsWhp fl.N ∧ args.delLoc < 2 ^ valLaneBitsWhp fl.N ∧ args.uLast < fl.U ∧
    ((extractFastMeta fl s.mem).tryAct = 1 → (extractFastMeta fl s.mem).tryBkt = args.b →
      ∃ (slT : BTreeSlice) (tryMap : ℕ → Option ℕ),
        (extractFastMeta fl s.mem).trySalt < sMaxWhp fl.c fl.N ∧
        (extractFastMeta fl s.mem).tryIns ≤ 8 * slabScale fl.N ^ 12 ∧
        (fl.btL.toSliceRef args.b (tryRoleOf args.role)).MemRep fl.btL.nSlice slT s.mem ∧
        ValidWhpSlice fl.N (extractFastMeta fl s.mem).tryIns slT tryMap)

private theorem realizesBounded_fastRelocTryStep :
    RealizesBounded .exact fastRelocTryStepProg (WordEncoding.encode (α := FastRelocTryArgs))
      (WordEncoding.encode (α := Unit)) FastRelocTryPre (fun _ _ => 0) := by
  unfold fastRelocTryStepProg
  realize [realizesBounded_fastReadMeta, realizesBounded_fastFpHash, realizesBounded_tryRole,
    realizesBounded_fastBTreeUpdate, realizesBounded_fastBTreeLookup,
    realizesBounded_advanceTrySalt, realizesBounded_fastBTreeInsert,
    realizesBounded_fastWriteMeta] cases ⟨pBase, b, role, delLoc, lastLoc, uLast⟩
  all_goals
    obtain ⟨fl, θ_fp, rfl, hr, hsf, hb, hdel, hu, htry⟩ := h
    have hpp : FastProgPre w fl.pBase s := ⟨fl, rfl, hr⟩
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | with_reducible exact hpp
    | (have hm (i) (hi : i < 18) :=
         client_of_load_framedTriple (fastReadMetaProg_framedTriple hr hi)
       simp only [StateTransitionSpec.clientResult, (hm 6 (by decide)).1, (hm 6 (by decide)).2,
         (hm 7 (by decide)).1, (hm 7 (by decide)).2, (hm 8 (by decide)).1, (hm 8 (by decide)).2,
         (hm 9 (by decide)).1, (hm 9 (by decide)).2] at *
       first
       | with_reducible exact hpp
       | (obtain ⟨slT, tm, hts, hins, hrT, hvT⟩ :=
            htry (show s.mem (fl.metaBase + 6) = 1 by omega)
              (show s.mem (fl.metaBase + 7) = b by omega)
          have htlt := (tryRoleOf_lt_and_ne role).1
          have hfp' := client_of_load_framedTriple
            (fastFpHashProg_framedTriple hr hsf ⟨s.mem (fl.metaBase + 8), hts⟩ ⟨uLast, hu⟩)
          have htr' := client_of_load_framedTriple (tryRoleProg_ft (w := w) (r := role) (s := s))
          have hlk := client_of_load_framedTriple (fastBTreeLookupProg_framedTriple
            (args := ⟨fl.pBase, b, tryRoleOf role,
              fpHash fl.c fl.U fl.N θ_fp ⟨s.mem (fl.metaBase + 8), hts⟩ ⟨uLast, hu⟩⟩)
            hr rfl hb htlt hins hrT hvT (fpHash_lt _ _ _ _ _ _))
          simp only [hfp'.1, hfp'.2, htr'.1, htr'.2, hlk.2] at *
          first
          | with_reducible exact hpp
          | exact ⟨fl, _, slT, tm, rfl, hr, hb, htlt, hins, hrT, hvT, fpHash_lt _ _ _ _ _ _⟩
          | exact ⟨fl, _, slT, tm, rfl, hr, hb, htlt, hins, hrT, hvT, fpHash_lt _ _ _ _ _ _, hdel⟩
          | (obtain ⟨_, s₁, -, hs₁, -, -, -, -, hr₁, -⟩ :=
               (fastBTreeInsert_step_frame
                 (fp := fpHash fl.c fl.U fl.N θ_fp ⟨s.mem (fl.metaBase + 8), hts⟩ ⟨uLast, hu⟩)
                 hmem hr hb htlt hins hrT hvT (fpHash_lt _ _ _ _ _ _) hdel).exists_eq
             have hm2 := client_of_load_framedTriple
               (fastReadMetaProg_framedTriple hr₁ (by decide : 2 < 18))
             simp only [hs₁, hm2.2] at *
             first
             | exact ⟨fl, rfl, hr₁⟩
             | (have hN0 : s.mem fl.pBase = fl.N := (param_NM hr).1
                have hNw : fl.N < 2 ^ w := hr₁.1.fits_U.of_le hr₁.1.N_le_U
                exact show _ < 2 ^ w by omega))))

/-- Parameter-free `RealizesBounded .exact` certificate for `fastRelocBTreeProg` (`¬ReadsWidth`,
`work = 0`) under `FastRelocLastPre`. -/
theorem realizesBounded_fastRelocBTree :
    RealizesBounded .exact fastRelocBTreeProg (WordEncoding.encode (α := FastRelocLastArgs))
      (WordEncoding.encode (α := Unit)) FastRelocLastPre (fun _ _ => 0) := by
  unfold fastRelocBTreeProg
  realize [realizesBounded_fastReadBktLane, realizesBounded_fastFpHash,
    realizesBounded_fastRelocTryStep, realizesBounded_drainOldShadowMaint,
    realizesBounded_fastBTreeUpdate] cases ⟨pBase, b, delLoc, lastLoc, uLast⟩
  all_goals
    obtain ⟨_, fl, bp, _, θ_fp, rfl, hr, hsf, hb, hcnt, hlast, hdel, hu,
      _, _, _, _, mapBTree, ht⟩ := h
    have hpp : FastProgPre w fl.pBase s := ⟨fl, rfl, hr⟩
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega) hpp.pBase_bound.2)
    | with_reducible exact hpp
    | (dsimp only at hb hcnt hlast hdel hu ht
       have hmb := ht.bkt_meta_bounds b hb
       have hdv := delLoc_lt_valLane hcnt hlast hdel
       have hl (k) (hk : k < 16) :=
         client_of_load_framedTriple (fastReadBktLaneProg_framedTriple hr hb hk)
       have hfp' := client_of_load_framedTriple (fastFpHashProg_framedTriple hr hsf
         ⟨(extractFastMeta fl s.mem).bktSalt b, hmb.bktSalt_lt⟩ ⟨uLast, hu⟩)
       simp only [StateTransitionSpec.clientResult, (hl 5 (by decide)).1, (hl 5 (by decide)).2,
         (hl 12 (by decide)).1, (hl 12 (by decide)).2, readPacked_bktSalt_eq hb,
         readPacked_curRole_eq hb, hfp'.1, hfp'.2]
       first
       | with_reducible exact hpp
       | (with_reducible change FastRelocTryPre _ _ _
          refine ⟨fl, θ_fp, rfl, hr, hsf, hb, hdv, hu, fun hta htb => ?_⟩
          dsimp only at htb ⊢
          obtain ⟨_, _, hs, _, _, hbd, slT, tm, hrT, hvT, -⟩ := ht.try_ok hta
          exact ⟨slT, tm, hs, by omega, by rwa [← htb], hvT⟩)
       | (obtain ⟨_, s₁, -, hs₁, -, -, hw₁, -, hr₁, -, hoth₁, hc₁, hsi₁, -⟩ :=
            (fastRelocTryStep_of_hole ⟨uLast, hu⟩ hmem hr hsf hb hcnt hlast hdel ht).exists_eq
          rw [show (Memory.spec 0).clientState s (fastRelocTryStepProg
            ⟨fl.pBase, b, (extractFastMeta fl s.mem).curRole b, delLoc, lastLoc, uLast⟩) = s₁
            from hs₁]
          first
          | (with_reducible change DrainOldShadowPre _ _ _
             refine ⟨fl, rfl, hr₁, hb, fun hsc _ _ => ?_⟩
             dsimp only at hsc ⊢
             obtain ⟨hsi, _, slS, sm, hrS, hvS, -⟩ :=
               shadow_pre_of_try hb hlast ht hc₁ hsi₁ hoth₁ hsc
             exact ⟨slS, sm, hsi, hrS, hvS, fpHash_lt _ _ _ _ _ _, hdv⟩)
          | (obtain ⟨_, s₂, -, hs₂, -, -, -, -, hr₂, -, hoth₂, -⟩ :=
               (reloc_shadow_step_ft (fp := fpHash fl.c fl.U fl.N θ_fp
                 ⟨(extractFastMeta fl s.mem).bktSalt b, hmb.bktSalt_lt⟩ ⟨uLast, hu⟩)
                 hw₁ hr₁ hb hcnt hlast hdel (fpHash_lt _ _ _ _ _ _) hdv ht hc₁ hsi₁ hoth₁).exists_eq
             rw [hs₂]
             obtain ⟨slB, hrB, hvB⟩ := ht.bt_valid b hb
             exact ⟨fl, _, slB, mapBTree b, rfl, hr₂, hb, hmb.curRole_lt, hmb.curIns_le,
               cur_rep_after_try_shadow hb hmb.curRole_lt hoth₁ hoth₂ hrB,
               hvB, fpHash_lt _ _ _ _ _ _, hdv⟩)))

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
