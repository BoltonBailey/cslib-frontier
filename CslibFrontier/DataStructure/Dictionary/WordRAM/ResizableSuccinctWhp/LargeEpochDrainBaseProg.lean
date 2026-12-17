/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg

/-!
# Large-Epoch Drain Base Primitives and Shadow Maintenance (`LargeEpochDrainBaseProg`)

Intermediate Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6)
toward `#5356` and `#3167`, built on `LargeEpochShadowCommitProg` and `LargeEpochBTreeOpsProg`.
Provides:

* `fastBufItemAllocProg`: `O(1)` read-only buffer-trie item allocation counter lookup (`cost ≤ 11`,
  `S = ∅`, `¬ReadsWidth`).
* `bufCheckSlot_bufDelete_self_none`, `FastEpochInvGen.fixed_pool_core`,
  `fastKeyAt_eq_of_fixed_pool`: shared slot-deletion, fixed-pool core reconstruction, and key
  invariance lemmas for sub-epoch maintenance.
* `DrainOldShadowInput` and `drainOldShadowMaintProg`: per-bucket shadow B+-tree compaction
  maintenance step during `BufOld` draining (`cost ≤ 2473`,
  `S = (fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg`,
  `¬ReadsWidth`), certified with `Memory.FramedTriple` and `RealizesBounded .exact`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufItemAllocProg`: `pBase`-
  addressed read of `(fl.trieL.toBufRt role).itemAlloc` for `role < 2` (`0` otherwise; `cost ≤ 11`,
  `S = ∅`, `¬ReadsWidth`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.DrainOldShadowInput`,
  `DrainOldShadowPre`, `drainOldShadowMaintProg`: flat 5-word `word_enc_structure` argument record,
  safety precondition, and shadow-maintenance helper program (`cost ≤ 2473`, `¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBufItemAllocProg_framedTriple`,
  `realizesBounded_fastBufItemAlloc`: `Memory.FramedTriple` (`S = ∅`, `cost ≤ 11`) and
  `RealizesBounded .exact` certificates for `fastBufItemAllocProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bufCheckSlot_bufDelete_self_none`:
  `bufCheckSlot` clears to `none` after deleting the key at `tr.itemLeaf id`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochInvGen.fixed_pool_core`,
  `fastKeyAt_eq_of_fixed_pool`: shared non-tier `FastEpochInvGen` fields and `fastKeyAt`
  invariance across transitions preserving `fl.mp` and `fl.io.ownedSet`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_drainOldShadowMaint`,
  `drainOldShadowMaintProg_framedTriple`: `Memory.FramedTriple` (`cost ≤ 2473`) and
  `RealizesBounded .exact` certificates for `drainOldShadowMaintProg`.

## Implementation notes

* Candidate salt-search initialization `startTrySaltProg_inv` is already exported in
  `LargeEpochTrySaltBaseProg`, so this module omits any duplicate declaration.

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

/-! ## Section 1: Buffer-Trie `itemAlloc` Reader (`fastBufItemAllocProg`) -/

/-- Read `(fl.trieL.toBufRt role).itemAlloc` via `pBase` for `role < 2` (`0` otherwise;
`cost ≤ 11`, `S = ∅`, `¬ReadsWidth`). -/
@[irreducible] def fastBufItemAllocProg : ℕ × ℕ → Memory.Prog ℕ
  | (pBase, role) =>
    if role < 2 then do
      let rt ← loadTrieRtProg (pBase, role)
      Memory.read (rt.base + rt.hdrIA)
    else
      pure 0

/-- Read-only `Memory.FramedTriple` for `fastBufItemAllocProg` (`cost ≤ 11`, `S = ∅`). -/
theorem fastBufItemAllocProg_framedTriple {fl : FastEpochLayout} {w role : ℕ} {tr : BufTrie}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀) (hrole : role < 2)
    (hrep : (fl.trieL.toBufRt role).MemRep tr s₀.mem) :
    Memory.FramedTriple w s₀ (fastBufItemAllocProg (fl.pBase, role)) 11 ∅ fun r t =>
      t = s₀ ∧ r = tr.itemAlloc := by
  have hv := hr.1
  have hlt := lt_of_lt_of_le (hv.trie_valid_w role).hdrIA_lt_end (trie_inFrontier hv role)
  unfold fastBufItemAllocProg
  dsimp only
  rw [ite_eq_left hrole]
  refine Memory.FramedTriple.bind_same (c₂ := 1)
    ((loadTrieRtProg_framedTriple (role := role) hr).mono le_rfl
      fun _ _ ⟨hrt, ht⟩ => ?_)
  rw [hrt, ht]
  exact Memory.FramedTriple.read hlt ⟨rfl, hrep.2.2.2.1⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastBufItemAllocProg`. -/
theorem realizesBounded_fastBufItemAlloc :
    RealizesBounded .exact fastBufItemAllocProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w (pBase, _) s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  have hlt := realizesBounded_loadTrieRt
  unfold fastBufItemAllocProg
  realize
  all_goals
    rcases d with ⟨pBase, role⟩
    obtain ⟨fl, rfl, hr⟩ := h
    have hv := hr.1
    have h2_fit : Fits w 2 := hv.fits_of_lt_2048 (by decide)
    obtain ⟨hl_res, hl_st⟩ :=
      client_of_load_framedTriple (loadTrieRtProg_framedTriple (role := role) hr)
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, hl_res,
      hl_st] at *
    first
    | exact h2_fit
    | exact ⟨fl, rfl, hr⟩
    | exact (hv.trie_valid_w role).fits_hdrIA

/-! ## Section 2: Shared Drain and Tier-Invariance Lemmas -/

/-- Deleting `rKey` whose trie walk reaches `tr.itemLeaf id` clears `bufCheckSlot` at `id` to
`none`. -/
theorem bufCheckSlot_bufDelete_self_none {cTab bChar rKey id : ℕ} {tr : BufTrie}
    (hwk : bufWalk bChar tr.trieChild rKey cTab 0 0 = some (tr.itemLeaf id)) :
    bufCheckSlot (bufDelete cTab bChar tr rKey) id = none := by
  unfold bufDelete
  rw [hwk]
  dsimp only
  by_cases hcond : tr.nodeLeafItem (tr.itemLeaf id) = 0 ∨ tr.nodeActive (tr.itemLeaf id) = 0
  · rw [ite_eq_left hcond]
    unfold bufCheckSlot
    by_cases hid : id < tr.itemAlloc
    · rw [ite_eq_left hid]
      dsimp only
      rcases hcond with h0 | h0
      · exact ite_eq_right fun h => Nat.succ_ne_zero id (h0 ▸ h.1.symm)
      · exact ite_eq_right fun h => h.2 h0
    · exact ite_eq_right hid
  · rw [ite_eq_right hcond]
    unfold bufCheckSlot
    dsimp only
    by_cases hid : id < tr.itemAlloc
    · rw [ite_eq_left hid]
      exact ite_eq_right fun h => h.2 (Function.update_self _ _ _)
    · exact ite_eq_right hid

/-- Shared non-tier fields for rebuilding `FastEpochInvGen` across transitions that preserve
`BlockPoolRep fl.mp bp`, `fl.io.ownedSet`, and non-owned addresses below `s.frontier`. -/
theorem FastEpochInvGen.fixed_pool_core {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)} {s t : Memory.State}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hbp_rep : BlockPoolRep fl.mp bp t.mem)
    (hoi : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s.mem addr)
    (hof : ∀ addr < s.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s.mem addr) :
    t.mem fl.metaBase = fl.N ∧
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem ∧
    fl.sysL.StateInv bp slack t.mem ∧
    (∀ b < numBucketsWhp fl.N, bp.bktCount b ≤ capMaxWhp fl.N) ∧
    PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io t.mem) s_abs := by
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hio := fl.io.congr_of_outside (hv.w_eq_io ▸ hw) hinv.bp_inv.2.2 hoi
  obtain ⟨_, _, _, _, _, _, _, _, _, hbkt_fr, hfp_fr⟩ := hv.hash_bounds
  have hhdr_lt : fl.metaBase < s.frontier := by
    dsimp only [FastEpochLayout.bktHashBase, offBktHash] at hbkt_fr
    omega
  refine ⟨(hof fl.metaBase hhdr_lt hv.not_ownsFast_hdr0).trans hinv.hdr_N,
    hinv.seed_bkt.congr_on hw fun a h1 h2 =>
      hof a (lt_of_lt_of_le h2 hbkt_fr) (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega)),
    hinv.seed_fp.congr_on hw fun a h1 h2 =>
      hof a (lt_of_lt_of_le h2 hfp_fr) (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega)),
    ⟨hbp_rep, hinv.bp_inv.2.1, hio.1⟩,
    hinv.bkt_le_capMax,
    hinv.refines.congr (fun _ _ => rfl) fun p hp => hio.2 p hp⟩

/-- Exact invariance of `fastKeyAt` across any transition preserving `fl.io.ownedSet`. -/
theorem fastKeyAt_eq_of_fixed_pool {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {s t : Memory.State}
    (hv : fl.Valid w s.frontier) (hbp_inv : fl.sysL.StateInv bp slack s.mem)
    (hoi : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s.mem addr)
    {b loc : ℕ} (hb : b < numBucketsWhp fl.N) (hloc : loc < bp.bktCount b) :
    fastKeyAt fl bp θ_bkt t.mem b loc = fastKeyAt fl bp θ_bkt s.mem b loc := by
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hp_lt := hbp_inv.2.1.core.toPhys_lt (hbp_inv.1.M_eq ▸ hb) hloc
  unfold fastKeyAt BlockPoolSysLayout.bpPairAt
  dsimp only [FastEpochLayout.sysL]
  rw [(fl.io.congr_of_outside (hv.w_eq_io ▸ hw) hbp_inv.2.2 hoi).2 _ hp_lt]

/-! ## Section 3: Per-Bucket Shadow Maintenance (`drainOldShadowMaintProg`) -/

/-- Five-word arguments `(pBase, b, fp, loc, cIns')` for `drainOldShadowMaintProg`. -/
structure DrainOldShadowInput where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Target bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Fingerprint of the drained key in bucket `b`. -/
  fp : ℕ
  /-- Bucket-local slot index `loc` (`< N`) of the drained key. -/
  loc : ℕ
  /-- Updated active insertion counter `cIns'` of bucket `b`. -/
  cIns' : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `DrainOldShadowInput`. -/
word_enc_structure encDrainOldShadowInput : DrainOldShadowInput where
  pBase : wordWords, b : wordWords, fp : wordWords, loc : wordWords, cIns' : wordWords

instance : WordEncoding DrainOldShadowInput := ⟨5, encDrainOldShadowInput⟩

/-- Parameter-free Word-RAM safety precondition for `drainOldShadowMaintProg`: `fl` is
`FastLayoutReady` at `args.pBase`, `args.b < numBucketsWhp fl.N`, and whenever shadow compaction
is active past `args.loc` (`shadowCode b ≠ 0 ∧ args.loc < fl.N ∧ args.loc + 1 < shadowCode b`),
`shadowRoleOf (curRole b)` holds a valid slice below `8 * slabScale fl.N ^ 12` with `args.fp`
and `args.loc` in range. -/
@[expose] def DrainOldShadowPre (w : ℕ) (args : DrainOldShadowInput) (s : Memory.State) : Prop :=
  ∃ fl : FastEpochLayout,
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ args.b < numBucketsWhp fl.N ∧
    ((extractFastMeta fl s.mem).shadowCode args.b ≠ 0 → args.loc < fl.N →
      args.loc + 1 < (extractFastMeta fl s.mem).shadowCode args.b →
      ∃ (slSh : BTreeSlice) (shMap : ℕ → Option ℕ),
        (extractFastMeta fl s.mem).shadowIns args.b ≤ 8 * slabScale fl.N ^ 12 ∧
        (fl.btL.toSliceRef args.b
          (shadowRoleOf ((extractFastMeta fl s.mem).curRole args.b))).MemRep
          fl.btL.nSlice slSh s.mem ∧
        ValidWhpSlice fl.N ((extractFastMeta fl s.mem).shadowIns args.b) slSh shMap ∧
        args.fp < 2 ^ fpBitsWhp fl.N ∧ args.loc < 2 ^ valLaneBitsWhp fl.N)

private def shadowRoleProg (r : ℕ) : Memory.Prog ℕ :=
  if r = 0 then pure 1 else if r = 1 then pure 2 else pure 0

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

/-- Maintain bucket `args.b`'s shadow B+-tree slice after a drained key insertion (`cost ≤ 2473`,
`S = (fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg`,
`¬ReadsWidth`). Starts shadow compaction (`shadowCode b := 1`) when idle above threshold, or
inserts `(args.fp, args.loc)` when `args.loc + 1 < shadowCode b`. -/
@[irreducible] def drainOldShadowMaintProg : DrainOldShadowInput → Memory.Prog Unit
  | args => do
    let sc ← fastReadBktLaneProg (args.pBase, (args.b, 15))
    let cRole ← fastReadBktLaneProg (args.pBase, (args.b, 12))
    let shRole ← shadowRoleProg cRole
    if sc = 0 then do
      let thr6 ← Memory.read (args.pBase + 26)
      if thr6 ≤ args.cIns' then do
        fastBTreeResetProg ⟨args.pBase, args.b, shRole⟩
        fastWriteBktLaneProg ⟨args.pBase, args.b, 14, 0⟩
        fastWriteBktLaneProg ⟨args.pBase, args.b, 15, 1⟩
      else
        pure ()
    else do
      let nCap ← Memory.read (args.pBase + 0)
      if args.loc < nCap then
        if args.loc + 1 < sc then do
          let shIns ← fastReadBktLaneProg (args.pBase, (args.b, 14))
          if shIns < nCap then do
            fastBTreeInsertProg ⟨args.pBase, args.b, shRole, args.fp, args.loc⟩
            fastWriteBktLaneProg ⟨args.pBase, args.b, 14, shIns + 1⟩
          else
            pure ()
        else
          pure ()
      else
        pure ()

private theorem eight_slabScale_lt_N {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    8 * slabScale fl.N ^ 12 < fl.N := by
  have h8L12 : 8 * slabScale fl.N ^ 12 ≤ qEpochWhp fl.N :=
    (Nat.mul_le_mul_right _ ((by decide : 8 ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_left (two_le_slabScale fl.N) 6))).trans_eq
      (by rw [qEpochWhp, show 18 = 6 + 12 from rfl, pow_add])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h6q, _, _⟩ :=
    largeEpoch_param_bounds hv.thresh_le (hv.fits_U.of_le hv.N_le_U)
  omega

private theorem drainShadowWriteLane_step {fl : FastEpochLayout} {w b lane val : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hb : b < numBucketsWhp fl.N) (hlane : 12 ≤ lane ∧ lane < 16) (hval : val ≤ fl.N) :
    Memory.FramedTriple w s (fastWriteBktLaneProg ⟨fl.pBase, b, lane, val⟩) 10
      fl.mp.bktMetaReg fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 12 s.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem = setBktLaneMeta (extractFastMeta fl s.mem) b lane val :=
  (writeBktLane_step hr hwf hb (Or.inr hlane) hval).mono le_rfl
    fun _ _ ⟨hwt, hfr, hrt, hsl, hbt, hfm⟩ =>
      ⟨hwt, hfr, hrt, fun slot hs hm => hsl slot hs (by omega), hbt, hfm⟩

private theorem drainShadow_start_ft {fl : FastEpochLayout} {w : ℕ} {args : DrainOldShadowInput}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hb : args.b < numBucketsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let shRole := shadowRoleOf (fm.curRole args.b)
    Memory.FramedTriple w s₀
      (do
        let thr6 ← Memory.read (args.pBase + 26)
        if thr6 ≤ args.cIns' then do
          fastBTreeResetProg ⟨args.pBase, args.b, shRole⟩
          fastWriteBktLaneProg ⟨args.pBase, args.b, 14, 0⟩
          fastWriteBktLaneProg ⟨args.pBase, args.b, 15, 1⟩
        else
          pure ()) 44
      ((fl.btL.toSliceRef args.b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 6 s₀.mem t.mem ∧ BtOtherPres fl args.b shRole s₀.mem t.mem ∧
        if 6 * slabScale fl.N ^ 12 ≤ args.cIns' then
          extractFastMeta fl t.mem =
            { fm with
              shadowIns := Function.update fm.shadowIns args.b 0
              shadowCode := Function.update fm.shadowCode args.b 1 } ∧
          (fl.btL.toSliceRef args.b shRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
          ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none)
        else
          t = s₀ := by
  have hp_fr := hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h26 : s₀.mem (args.pBase + 26) = 6 * slabScale fl.N ^ 12 := hp ▸ hr.2.1 26 (by decide)
  refine Memory.FramedTriple.read_bind (by omega : args.pBase + 26 < s₀.frontier) ?_
  rw [h26]
  by_cases hthr : 6 * slabScale fl.N ^ 12 ≤ args.cIns'
  · rw [ite_eq_left hthr]
    have hshRole_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole args.b)).1
    have h1N : 1 ≤ fl.N := (whpThreshold_pos fl.c).trans_le hr.1.thresh_le
    have hrst := fastBTreeResetProg_framedTriple
      (args := ⟨args.pBase, args.b, shadowRoleOf ((extractFastMeta fl s₀.mem).curRole args.b)⟩)
      hwf hr hp.symm hb hshRole_lt
    refine Memory.FramedTriple.call hrst (c₂ := 20)
      (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
      fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hbt_o₁, hsl₁⟩ hmod₁ => ?_
    have hfm₁ := extractFastMeta_congr_bt (hfr₁.symm ▸ hr₁.1) hshRole_lt
      (hmod₁.mono Set.subset_union_left) hsl₁
    have hw14 := drainShadowWriteLane_step hr₁ hwf₁ hb (lane := 14) (val := 0)
      ⟨by decide, by decide⟩ (Nat.zero_le _)
    refine Memory.FramedTriple.call (hp ▸ hw14) (c₂ := 10) Set.subset_union_right
      fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ _ => ?_
    have hw15 := drainShadowWriteLane_step hr₂ hwf₂ hb (lane := 15) (val := 1)
      ⟨by decide, by decide⟩ h1N
    refine ((hp ▸ hw15).frame_mono Set.subset_union_right).mono le_rfl
      fun _ t ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ => ?_
    simp only [setBktLaneMeta, Nat.reduceEqDiff, ↓reduceIte] at hfm₂ hfm₃
    refine ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃, fun slot hs hm => ?_, ?_, ?_⟩
    · dsimp only at hsl₁
      exact (hsl₃ slot hs (by omega)).trans ((hsl₂ slot hs (by omega)).trans
        (hsl₁ slot hs (by omega) (by omega)))
    · intro b' hb' r' hr' hne sl₂ hrep₂
      exact hbt₃ b' hb' r' hr' sl₂ (hbt₂ b' hb' r' hr' sl₂ (hbt_o₁ b' hb' r' hr' hne sl₂ hrep₂))
    · rw [ite_eq_left hthr]
      exact ⟨by rw [hfm₃, hfm₂, hfm₁],
        hbt₃ _ hb _ hshRole_lt _ (hbt₂ _ hb _ hshRole_lt _ hrep₁), hv₁⟩
  · rw [ite_eq_right hthr]
    refine ((Memory.FramedTriple.pure ⟨hwf, rfl, hr, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ h => h, ?_⟩).frame_mono (Set.empty_subset _)).mono (Nat.zero_le _)
      fun _ _ h => h
    rw [ite_eq_right hthr]

private theorem readBktLane_ft {fl : FastEpochLayout} {w pBase b lane v : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hp : pBase = fl.pBase)
    (hb : b < numBucketsWhp fl.N) (hl : lane < 16)
    (hv : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      s.mem (16 * b + lane) = v) :
    Memory.FramedTriple w s (fastReadBktLaneProg (pBase, (b, lane))) 7 ∅
      fun r t => r = v ∧ t = s := by
  rw [hp]
  exact (fastReadBktLaneProg_framedTriple hr hb hl).mono le_rfl
    fun _ _ ⟨hr', ht'⟩ => ⟨hr'.trans hv, ht'⟩

private theorem drainShadow_step_ft {fl : FastEpochLayout} {w : ℕ} {args : DrainOldShadowInput}
    {slSh : BTreeSlice} {shMap : ℕ → Option ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hb : args.b < numBucketsWhp fl.N)
    (hsh_valid : args.loc < fl.N → args.loc + 1 < (extractFastMeta fl s₀.mem).shadowCode args.b →
      (extractFastMeta fl s₀.mem).shadowIns args.b ≤ 8 * slabScale fl.N ^ 12 ∧
      (fl.btL.toSliceRef args.b
        (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole args.b))).MemRep
        fl.btL.nSlice slSh s₀.mem ∧
      ValidWhpSlice fl.N ((extractFastMeta fl s₀.mem).shadowIns args.b) slSh shMap ∧
      args.fp < 2 ^ fpBitsWhp fl.N ∧ args.loc < 2 ^ valLaneBitsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let shRole := shadowRoleOf (fm.curRole args.b)
    Memory.FramedTriple w s₀
      (do
        let nCap ← Memory.read (args.pBase + 0)
        if args.loc < nCap then
          if args.loc + 1 < fm.shadowCode args.b then do
            let shIns ← fastReadBktLaneProg (args.pBase, (args.b, 14))
            if shIns < nCap then do
              fastBTreeInsertProg ⟨args.pBase, args.b, shRole, args.fp, args.loc⟩
              fastWriteBktLaneProg ⟨args.pBase, args.b, 14, shIns + 1⟩
            else
              pure ()
          else
            pure ()
        else
          pure ()) 2459
      ((fl.btL.toSliceRef args.b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 6 s₀.mem t.mem ∧ BtOtherPres fl args.b shRole s₀.mem t.mem ∧
        if args.loc < fl.N ∧ args.loc + 1 < fm.shadowCode args.b then
          let slSh' := btreeInsert (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N)
            slSh args.fp args.loc
          extractFastMeta fl t.mem =
            { fm with
              shadowIns := Function.update fm.shadowIns args.b (fm.shadowIns args.b + 1) } ∧
          (fl.btL.toSliceRef args.b shRole).MemRep fl.btL.nSlice slSh' t.mem ∧
          ValidWhpSlice fl.N (fm.shadowIns args.b + 1) slSh'
            (Function.update shMap args.fp (some args.loc))
        else
          t = s₀ := by
  have hp_fr := hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h0 : s₀.mem (args.pBase + 0) = fl.N := hp ▸ hr.2.1 0 (by decide)
  refine Memory.FramedTriple.read_bind (by omega : args.pBase + 0 < s₀.frontier) ?_
  rw [h0]
  by_cases hln : args.loc < fl.N
  · rw [ite_eq_left hln]
    by_cases hls : args.loc + 1 < (extractFastMeta fl s₀.mem).shadowCode args.b
    · rw [ite_eq_left hls]
      obtain ⟨hsi_le, hrep_sh, hv_sh, hfp_lt, hloc_val⟩ := hsh_valid hln hls
      have hsi_N : (extractFastMeta fl s₀.mem).shadowIns args.b < fl.N :=
        lt_of_le_of_lt hsi_le (eight_slabScale_lt_N hr.1)
      have h14 := readBktLane_ft hr hp hb (by decide : 14 < 16)
        (by simp only [extractFastMeta, hb, ↓reduceIte] :
          _ = (extractFastMeta fl s₀.mem).shadowIns args.b)
      refine (Memory.FramedTriple.bind_same (c₂ := 2451)
        ((h14.frame_mono (Set.empty_subset _)).mono le_rfl fun _ _ ⟨hr', ht'⟩ => by
          rw [hr', ht', ite_eq_left hsi_N]
          have hshRole_lt :=
            (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole args.b)).1
          have hins := fastBTreeInsertProg_framedTriple
            (args := ⟨args.pBase, args.b,
              shadowRoleOf ((extractFastMeta fl s₀.mem).curRole args.b), args.fp, args.loc⟩)
            hwf hr hp.symm hb hshRole_lt hsi_le hrep_sh hv_sh hfp_lt hloc_val
          refine Memory.FramedTriple.call hins (c₂ := 10) Set.subset_union_left
            fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hbt_o₁, hsl₁⟩ hmod₁ => ?_
          have hfm₁ := extractFastMeta_congr_bt (hfr₁.symm ▸ hr₁.1) hshRole_lt hmod₁ hsl₁
          have hw14 := drainShadowWriteLane_step hr₁ hwf₁ hb (lane := 14)
            (val := (extractFastMeta fl s₀.mem).shadowIns args.b + 1) ⟨by decide, by decide⟩
            (Nat.succ_le_of_lt hsi_N)
          refine ((hp ▸ hw14).frame_mono Set.subset_union_right).mono le_rfl
            fun _ t ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_
          simp only [setBktLaneMeta, Nat.reduceEqDiff, ↓reduceIte] at hfm₂
          refine ⟨hwf₂, hfr₂.trans hfr₁, hr₂, fun slot hs hm => ?_, ?_, ?_⟩
          · dsimp only at hsl₁
            exact (hsl₂ slot hs (by omega)).trans (hsl₁ slot hs (by omega) (by omega))
          · exact fun b' hb' r' hr' hne sl₂ hrep₂ =>
              hbt₂ b' hb' r' hr' sl₂ (hbt_o₁ b' hb' r' hr' hne sl₂ hrep₂)
          · rw [ite_eq_left ⟨hln, hls⟩]
            exact ⟨by rw [hfm₂, hfm₁], hbt₂ _ hb _ hshRole_lt _ hrep₁, hv₁⟩)).mono
        (by omega) fun _ _ h => h
    · rw [ite_eq_right hls]
      refine ((Memory.FramedTriple.pure ⟨hwf, rfl, hr, fun _ _ _ => rfl,
        fun _ _ _ _ _ _ h => h, ?_⟩).frame_mono (Set.empty_subset _)).mono (Nat.zero_le _)
        fun _ _ h => h
      rw [ite_eq_right fun h => hls h.2]
  · rw [ite_eq_right hln]
    refine ((Memory.FramedTriple.pure ⟨hwf, rfl, hr, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ h => h, ?_⟩).frame_mono (Set.empty_subset _)).mono (Nat.zero_le _)
      fun _ _ h => h
    rw [ite_eq_right fun h => hln h.1]

/-- `Memory.FramedTriple` specification of `drainOldShadowMaintProg` (`cost ≤ 2473`,
`S = (fl.btL.toSliceRef args.b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg`). -/
theorem drainOldShadowMaintProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : DrainOldShadowInput} {slSh : BTreeSlice} {shMap : ℕ → Option ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hb : args.b < numBucketsWhp fl.N)
    (hsh_valid : (extractFastMeta fl s₀.mem).shadowCode args.b ≠ 0 → args.loc < fl.N →
      args.loc + 1 < (extractFastMeta fl s₀.mem).shadowCode args.b →
      (extractFastMeta fl s₀.mem).shadowIns args.b ≤ 8 * slabScale fl.N ^ 12 ∧
      (fl.btL.toSliceRef args.b
        (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole args.b))).MemRep
        fl.btL.nSlice slSh s₀.mem ∧
      ValidWhpSlice fl.N ((extractFastMeta fl s₀.mem).shadowIns args.b) slSh shMap ∧
      args.fp < 2 ^ fpBitsWhp fl.N ∧ args.loc < 2 ^ valLaneBitsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let shRole := shadowRoleOf (fm.curRole args.b)
    Memory.FramedTriple w s₀ (drainOldShadowMaintProg args) 2473
      ((fl.btL.toSliceRef args.b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 6 s₀.mem t.mem ∧ BtOtherPres fl args.b shRole s₀.mem t.mem ∧
        if fm.shadowCode args.b = 0 then
          if 6 * slabScale fl.N ^ 12 ≤ args.cIns' then
            extractFastMeta fl t.mem =
              { fm with
                shadowIns := Function.update fm.shadowIns args.b 0
                shadowCode := Function.update fm.shadowCode args.b 1 } ∧
            (fl.btL.toSliceRef args.b shRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
            ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none)
          else
            t = s₀
        else
          if args.loc < fl.N ∧ args.loc + 1 < fm.shadowCode args.b then
            let slSh' := btreeInsert (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N)
              slSh args.fp args.loc
            extractFastMeta fl t.mem =
              { fm with
                shadowIns := Function.update fm.shadowIns args.b (fm.shadowIns args.b + 1) } ∧
            (fl.btL.toSliceRef args.b shRole).MemRep fl.btL.nSlice slSh' t.mem ∧
            ValidWhpSlice fl.N (fm.shadowIns args.b + 1) slSh'
              (Function.update shMap args.fp (some args.loc))
          else
            t = s₀ := by
  dsimp only
  have h15 := readBktLane_ft hr hp hb (by decide : 15 < 16)
    (by simp only [extractFastMeta, hb, ↓reduceIte] :
      _ = (extractFastMeta fl s₀.mem).shadowCode args.b)
  have h12 := readBktLane_ft hr hp hb (by decide : 12 < 16)
    (by simp only [extractFastMeta, hb, ↓reduceIte] :
      _ = (extractFastMeta fl s₀.mem).curRole args.b)
  have hsr := shadowRoleProg_ft (w := w) (r := (extractFastMeta fl s₀.mem).curRole args.b)
    (s := s₀)
  unfold drainOldShadowMaintProg
  dsimp only
  refine Memory.FramedTriple.mono (c := 7 + (7 + (0 + 2459))) ?_ (by omega) fun _ _ h => h
  refine Memory.FramedTriple.bind_same (c₂ := 7 + (0 + 2459))
    ((h15.frame_mono (Set.empty_subset _)).mono le_rfl fun _ _ ⟨hr15, ht15⟩ => ?_)
  rw [hr15, ht15]
  refine Memory.FramedTriple.bind_same (c₂ := 0 + 2459)
    ((h12.frame_mono (Set.empty_subset _)).mono le_rfl fun _ _ ⟨hr12, ht12⟩ => ?_)
  rw [hr12, ht12]
  refine Memory.FramedTriple.bind_same (c₂ := 2459)
    ((hsr.frame_mono (Set.empty_subset _)).mono le_rfl fun _ _ ⟨hrsr, htsr⟩ => ?_)
  rw [hrsr, htsr]
  by_cases hsc : (extractFastMeta fl s₀.mem).shadowCode args.b = 0
  · rw [ite_eq_left hsc]
    exact (drainShadow_start_ft hwf hr hp hb).mono (by omega) fun _ _ h => by
      simpa only [ite_eq_left hsc] using h
  · rw [ite_eq_right hsc]
    exact (drainShadow_step_ft hwf hr hp hb (hsh_valid hsc)).mono le_rfl fun _ _ h => by
      simpa only [ite_eq_right hsc] using h

private theorem drainOldShadow_reset_ready {fl : FastEpochLayout} {w b shRole : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hr : FastLayoutReady w fl s)
    (hb : b < numBucketsWhp fl.N) (hrole : shRole < 3) :
    let sR := (Memory.spec 0).clientState s (fastBTreeResetProg ⟨fl.pBase, b, shRole⟩)
    let sW := (Memory.spec 0).clientState sR (fastWriteBktLaneProg ⟨fl.pBase, b, 14, 0⟩)
    FastProgPre w fl.pBase sR ∧ FastProgPre w fl.pBase sW := by
  obtain ⟨_, _, _, hrst_st, -, -, hwf₁, -, hr₁, -⟩ :=
    (fastBTreeResetProg_framedTriple (args := ⟨fl.pBase, b, shRole⟩) hwf hr rfl hb hrole).exists_eq
  have h14_lane : (14 : ℕ) = 5 ∨ (12 ≤ (14 : ℕ) ∧ (14 : ℕ) < 16) := by decide
  obtain ⟨_, _, _, hw_st, -, -, -, -, -, hr₂⟩ := (fastWriteBktLaneProg_framedTriple
    (args := ⟨fl.pBase, b, 14, 0⟩) hr₁ hwf₁ rfl hb h14_lane (Nat.zero_le _)).exists_eq
  refine ⟨hrst_st ▸ ⟨fl, rfl, hr₁⟩, ?_⟩
  rw [hrst_st, hw_st]
  exact ⟨fl, rfl, hr₂⟩

private theorem drainOldShadow_insert_ready {fl : FastEpochLayout} {w b shRole fp loc ins : ℕ}
    {slSh : BTreeSlice} {shMap : ℕ → Option ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hr : FastLayoutReady w fl s) (hb : b < numBucketsWhp fl.N)
    (hrole : shRole < 3) (hins : ins ≤ 8 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b shRole).MemRep fl.btL.nSlice slSh s.mem)
    (hv_sl : ValidWhpSlice fl.N ins slSh shMap) (hfp : fp < 2 ^ fpBitsWhp fl.N)
    (hval : loc < 2 ^ valLaneBitsWhp fl.N) :
    FastProgPre w fl.pBase
      ((Memory.spec 0).clientState s (fastBTreeInsertProg ⟨fl.pBase, b, shRole, fp, loc⟩)) := by
  obtain ⟨_, _, _, hins_st, -, -, -, -, hr₃, -⟩ := (fastBTreeInsertProg_framedTriple
    (args := ⟨fl.pBase, b, shRole, fp, loc⟩) hwf hr rfl hb hrole hins hrep hv_sl hfp
    hval).exists_eq
  exact hins_st ▸ ⟨fl, rfl, hr₃⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `drainOldShadowMaintProg`. -/
theorem realizesBounded_drainOldShadowMaint :
    RealizesBounded .exact drainOldShadowMaintProg
      (WordEncoding.encode (α := DrainOldShadowInput)) (WordEncoding.encode (α := Unit))
      DrainOldShadowPre (fun _ _ => 0) := by
  have hrl := realizesBounded_fastReadBktLane
  have hsr := realizesBounded_shadowRole
  have hbr := realizesBounded_fastBTreeReset
  have hwl := realizesBounded_fastWriteBktLane
  have hbi := realizesBounded_fastBTreeInsert
  unfold drainOldShadowMaintProg
  realize
  all_goals
    rcases d with ⟨pBase, b, fp, loc, cIns'⟩
    obtain ⟨fl, rfl, hr, hb, hsh_valid⟩ := h
    have hv := hr.1
    have hN_w : fl.N < 2 ^ w := hv.fits_U.of_le hv.N_le_U
    have h0 : s.mem (fl.pBase + 0) = fl.N := hr.2.1 0 (by decide)
    have h0' : s.mem fl.pBase = fl.N := by
      simpa only [Nat.add_zero] using h0
    have hshRole_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s.mem).curRole b)).1
    obtain ⟨h15_r, h15_s⟩ :=
      client_of_load_framedTriple (fastReadBktLaneProg_framedTriple hr hb (by decide : 15 < 16))
    obtain ⟨h12_r, h12_s⟩ :=
      client_of_load_framedTriple (fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16))
    obtain ⟨hsr_r, hsr_s⟩ :=
      client_of_load_framedTriple (shadowRoleProg_ft (w := w)
        (r := (extractFastMeta fl s.mem).curRole b) (s := s))
    obtain ⟨h14_r, h14_s⟩ :=
      client_of_load_framedTriple (fastReadBktLaneProg_framedTriple hr hb (by decide : 14 < 16))
    have h15_eq : (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 15))) =
        (extractFastMeta fl s.mem).shadowCode b := by
      simpa only [extractFastMeta, hb, ↓reduceIte] using h15_r
    have h12_eq : (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 12))) =
        (extractFastMeta fl s.mem).curRole b := by
      simpa only [extractFastMeta, hb, ↓reduceIte] using h12_r
    have h14_eq : (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 14))) =
        (extractFastMeta fl s.mem).shadowIns b := by
      simpa only [extractFastMeta, hb, ↓reduceIte] using h14_r
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, h15_s, h15_eq,
      h12_s, h12_eq, hsr_s, hsr_r, h14_s, h14_eq, h0, h0'] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr, hb, hshRole_lt⟩
    | exact lt_of_le_of_lt (Nat.succ_le_of_lt (by assumption : loc < fl.N)) hN_w
    | exact lt_of_le_of_lt
        (Nat.succ_le_of_lt (by assumption : (extractFastMeta fl s.mem).shadowIns b < fl.N)) hN_w
    | exact (by
        obtain ⟨slSh, shMap, hsi_le, hrep_sh, hv_sh, hfp_lt, hloc_val⟩ :=
          hsh_valid (by assumption) (by assumption) (by assumption)
        exact ⟨fl, (extractFastMeta fl s.mem).shadowIns b, slSh, shMap, rfl, hr, hb, hshRole_lt,
          hsi_le, hrep_sh, hv_sh, hfp_lt, hloc_val⟩)
    | (obtain ⟨hpR, hpW⟩ := drainOldShadow_reset_ready hmem hr hb hshRole_lt
       simp only [StateTransitionSpec.clientState] at hpR hpW
       first | exact hpR | exact hpW)
    | (obtain ⟨slSh, shMap, hsi_le, hrep_sh, hv_sh, hfp_lt, hloc_val⟩ :=
        hsh_valid (by assumption) (by assumption) (by assumption)
       have hpI := drainOldShadow_insert_ready hmem hr hb hshRole_lt hsi_le hrep_sh
         hv_sh hfp_lt hloc_val
       simp only [StateTransitionSpec.clientState] at hpI
       exact hpI)

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₁ s₂ : Memory.State),
      FastProgPre w fl.pBase s₁ ∧
      (Memory.spec 0).clientResult s₁ (fastBufItemAllocProg (fl.pBase, 0)) = 0 ∧
      DrainOldShadowPre w ⟨fl.pBase, 0, 0, 0, fl.N⟩ s₁ ∧
      s₂ = (Memory.spec 0).clientState s₁
        (drainOldShadowMaintProg ⟨fl.pBase, 0, 0, 0, fl.N⟩) ∧
      (extractFastMeta fl s₂.mem).shadowCode 0 = 1 := by
  obtain ⟨w, fl, s₀, -, hmb, -, hwf₀, hr₀, hm0, -⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  have h36 : 36 ≤ offTrieChild fl.c fl.w fl.N 0 := by wram_omega
  have h36n : 36 ≤ offTrieNode fl.c fl.w fl.N 0 := by wram_omega
  have hzeroC : ∀ a ∈ (fl.trieL.toBufRt 0).childSet, s₀.mem a = 0 := fun a ha => by
    simp only [BufRt.childSet, BufRt.seg, EpochTrieLayout.toBufRt, FastEpochLayout.trieL,
      epochTrieLayout, ↓reduceIte, Set.mem_Ico] at ha
    rw [hmb] at ha
    exact hm0 a (by omega)
  have hzeroM : ∀ a ∈ (fl.trieL.toBufRt 0).metaSet, s₀.mem a = 0 := fun a ha => by
    simp only [BufRt.metaSet, BufRt.seg, EpochTrieLayout.toBufRt, FastEpochLayout.trieL,
      epochTrieLayout, ↓reduceIte, Set.mem_Ico] at ha
    rw [hmb] at ha
    exact hm0 a (by omega)
  obtain ⟨_, s₁, -, -, -, -, hwf₁, -, hr₁, hmem₁, hrep₁⟩ :=
    (fastBufInitEmptyProg_framedTriple hwf₀ hr₀ (by decide) hzeroC hzeroM).exists_eq
  obtain ⟨_, _, hia_res, -, -, -, -, hia_eq⟩ :=
    (fastBufItemAllocProg_framedTriple hr₁ (by decide) hrep₁).exists_eq
  have hbm0 : ∀ j < 16 * numBucketsWhp fl.N,
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
        s₁.mem j = 0 := fun j hj =>
    readPacked_eq_zero_of_zero_range (hr₁.1.w_eq ▸ hr₁.1.io_valid.hw) hj fun a ha1 _ => by
      have h36b : 36 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
      simp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout,
        ↓reduceIte] at hmem₁
      rw [hmem₁, hmb, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hm0 a (by rw [hmb] at ha1; omega)
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  have hsc0 : (extractFastMeta fl s₁.mem).shadowCode 0 = 0 := by
    simp only [extractFastMeta, hb0, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    exact hbm0 15 (by omega)
  obtain ⟨_, s₂, -, hs₂, -, -, -, -, -, -, -, hpost₂⟩ := (drainOldShadowMaintProg_framedTriple
    (args := ⟨fl.pBase, 0, 0, 0, fl.N⟩) (slSh := zeroBTreeSlice) (shMap := fun _ => none)
    hwf₁ hr₁ rfl hb0
    (fun (h : (extractFastMeta fl s₁.mem).shadowCode 0 ≠ 0) _ _ => False.elim (h hsc0))).exists_eq
  have h6L : 6 * slabScale fl.N ^ 12 ≤ fl.N :=
    le_trans (Nat.mul_le_mul_right _ (by decide : 6 ≤ 8)) (eight_slabScale_lt_N hr₁.1).le
  rw [ite_eq_left hsc0, ite_eq_left h6L] at hpost₂
  refine ⟨w, fl, s₁, s₂, ⟨fl, rfl, hr₁⟩, hia_res.trans hia_eq,
    ⟨fl, rfl, hr₁, hb0,
      fun (h : (extractFastMeta fl s₁.mem).shadowCode 0 ≠ 0) _ _ => False.elim (h hsc0)⟩,
    hs₂.symm, ?_⟩
  rw [hpost₂.1]
  dsimp only
  rw [Function.update_self]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
