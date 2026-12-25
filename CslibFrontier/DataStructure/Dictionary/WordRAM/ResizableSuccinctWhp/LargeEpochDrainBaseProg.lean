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
    simp only [StateTransitionSpec.clientResult, hl_res, hl_st] at *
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
  dsimp only
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have ⟨_, hpt, _⟩ := hr
  have h0 : s₀.mem (args.pBase + 0) = fl.N := hp ▸ hpt 0 (by decide)
  framed_triple_step
  rw [h0]
  by_cases hln : args.loc < fl.N
  · rw [ite_eq_left hln]
    by_cases hls : args.loc + 1 < (extractFastMeta fl s₀.mem).shadowCode args.b
    · rw [ite_eq_left hls]
      obtain ⟨hsi_le, hrep_sh, hv_sh, hfp_lt, hloc_val⟩ := hsh_valid hln hls
      obtain ⟨_, _, _, h8, _⟩ := large_bounds_lt_n_max hr.1.thresh_le
      have hsi_N : (extractFastMeta fl s₀.mem).shadowIns args.b < fl.N := hsi_le.trans_lt h8
      refine (readBktLane_ft hr hp hb (by decide : 14 < 16)
        (v := (extractFastMeta fl s₀.mem).shadowIns args.b)
        (by simp only [extractFastMeta, hb, ↓reduceIte])).call_eq (c₂ := 2451)
        (Set.empty_subset _) ?_
      rw [ite_eq_left hsi_N]
      have hsr_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole args.b)).1
      refine (fastBTreeInsertProg_framedTriple (args := ⟨args.pBase, args.b,
          shadowRoleOf ((extractFastMeta fl s₀.mem).curRole args.b), args.fp, args.loc⟩)
        hwf hr hp.symm hb hsr_lt hsi_le hrep_sh hv_sh hfp_lt hloc_val).call (c₂ := 10)
        Set.subset_union_left fun _ _ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hbt_o₁, hsl₁⟩ hmod₁ => ?_
      have hfm₁ := extractFastMeta_congr_bt (hfr₁.symm ▸ hr₁.1) hsr_lt hmod₁ hsl₁
      rw [hp]
      refine (writeBktLane_step (lane := 14) hr₁ hwf₁ hb (by decide)
        (Nat.succ_le_of_lt hsi_N)).weaken Set.subset_union_right
        fun _ _ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ _ => ?_
      simp only [setBktLaneMeta, Nat.reduceEqDiff, ↓reduceIte] at hfm₂
      dsimp only at hsl₁
      refine ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
        fun slot hs hm => (hsl₂ slot hs (by omega)).trans (hsl₁ slot hs (by omega) (by omega)),
        fun b' hb' r' hr' hne sl₂ h => hbt₂ b' hb' r' hr' sl₂ (hbt_o₁ b' hb' r' hr' hne sl₂ h), ?_⟩
      rw [ite_eq_left ⟨hln, hls⟩]
      exact ⟨by rw [hfm₂, hfm₁], hbt₂ _ hb _ hsr_lt _ hrep₁, hv₁⟩
    · rw [ite_eq_right hls]
      exact Memory.FramedTriple.pure ⟨hwf, rfl, hr, fun _ _ _ => rfl,
        fun _ _ _ _ _ _ h => h, by rw [ite_eq_right fun h => hls h.2]⟩
  · rw [ite_eq_right hln]
    exact Memory.FramedTriple.pure ⟨hwf, rfl, hr, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ h => h, by rw [ite_eq_right fun h => hln h.1]⟩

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
    (v := (extractFastMeta fl s₀.mem).shadowCode args.b)
    (by simp only [extractFastMeta, hb, ↓reduceIte])
  have h12 := readBktLane_ft hr hp hb (by decide : 12 < 16) (readPacked_curRole_eq hb)
  have hsr := shadowRoleProg_ft (w := w) (r := (extractFastMeta fl s₀.mem).curRole args.b) (s := s₀)
  unfold drainOldShadowMaintProg
  dsimp only
  refine Memory.FramedTriple.mono (c := 7 + (7 + (0 + 2459))) ?_ (by decide) fun _ _ => id
  iterate 3 framed_triple_step
  by_cases hsc : (extractFastMeta fl s₀.mem).shadowCode args.b = 0
  · rw [ite_eq_left hsc]
    have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    have ⟨_, hpt, _⟩ := hr
    have h26 : s₀.mem (args.pBase + 26) = 6 * slabScale fl.N ^ 12 := hp ▸ hpt 26 (by decide)
    framed_triple_step
    rw [h26]
    by_cases hthr : 6 * slabScale fl.N ^ 12 ≤ args.cIns'
    · rw [ite_eq_left hthr]
      have hsr_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole args.b)).1
      refine Memory.FramedTriple.mono (c := 23 + 20) ?_ (by decide) fun _ _ => id
      refine (fastBTreeResetProg_framedTriple (args := ⟨args.pBase, args.b,
          shadowRoleOf ((extractFastMeta fl s₀.mem).curRole args.b)⟩)
        hwf hr hp.symm hb hsr_lt).call (c₂ := 20)
        (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
        fun _ _ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hbt_o₁, hsl₁⟩ hmod₁ => ?_
      have hfm₁ := extractFastMeta_congr_bt (hfr₁.symm ▸ hr₁.1) hsr_lt
        (hmod₁.mono Set.subset_union_left) hsl₁
      rw [hp]
      refine (writeShadowLanes_step hr₁ hwf₁ hb (Nat.zero_le _)
        ((whpThreshold_pos fl.c).trans_le hr.1.thresh_le)).weaken Set.subset_union_right
        fun _ _ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ _ => ?_
      dsimp only at hsl₁
      refine ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
        fun slot hs hm => (hsl₂ slot hs (by omega) (by omega)).trans
          (hsl₁ slot hs (by omega) (by omega)),
        fun b' hb' r' hr' hne sl₂ h => hbt₂ b' hb' r' hr' sl₂ (hbt_o₁ b' hb' r' hr' hne sl₂ h), ?_⟩
      rw [ite_eq_left hsc, ite_eq_left hthr]
      exact ⟨by rw [hfm₂, hfm₁], hbt₂ _ hb _ hsr_lt _ hrep₁, hv₁⟩
    · rw [ite_eq_right hthr]
      exact Memory.FramedTriple.pure ⟨hwf, rfl, hr, fun _ _ _ => rfl,
        fun _ _ _ _ _ _ h => h, by rw [ite_eq_left hsc, ite_eq_right hthr]⟩
  · rw [ite_eq_right hsc]
    exact (drainShadow_step_ft hwf hr hp hb (hsh_valid hsc)).mono le_rfl fun _ _ h => by
      simpa only [ite_eq_right hsc] using h

/-- Parameter-free `RealizesBounded .exact` certificate for `drainOldShadowMaintProg`. -/
theorem realizesBounded_drainOldShadowMaint :
    RealizesBounded .exact drainOldShadowMaintProg
      (WordEncoding.encode (α := DrainOldShadowInput)) (WordEncoding.encode (α := Unit))
      DrainOldShadowPre (fun _ _ => 0) := by
  unfold drainOldShadowMaintProg
  realize [realizesBounded_fastReadBktLane, realizesBounded_shadowRole,
    realizesBounded_fastBTreeReset, realizesBounded_fastWriteBktLane,
    realizesBounded_fastBTreeInsert]
  all_goals
    rcases d with ⟨pBase, b, fp, loc, cIns'⟩
    obtain ⟨fl, rfl, hr, hb, hsh_valid⟩ := h
    have ⟨hv, hpt, _⟩ := hr
    have h0 : s.mem fl.pBase = fl.N := hpt 0 (by decide)
    have hshRole_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s.mem).curRole b)).1
    obtain ⟨h15_r, h15_s⟩ := client_of_load_framedTriple (readBktLane_ft hr rfl hb
      (by decide : 15 < 16) (v := (extractFastMeta fl s.mem).shadowCode b)
      (by simp only [extractFastMeta, hb, ↓reduceIte]))
    obtain ⟨h12_r, h12_s⟩ := client_of_load_framedTriple
      (readBktLane_ft hr rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb))
    obtain ⟨hsr_r, hsr_s⟩ := client_of_load_framedTriple
      (shadowRoleProg_ft (w := w) (r := (extractFastMeta fl s.mem).curRole b) (s := s))
    obtain ⟨h14_r, h14_s⟩ := client_of_load_framedTriple (readBktLane_ft hr rfl hb
      (by decide : 14 < 16) (v := (extractFastMeta fl s.mem).shadowIns b)
      (by simp only [extractFastMeta, hb, ↓reduceIte]))
    simp only [StateTransitionSpec.clientResult, h15_s, h15_r,
      h12_s, h12_r, hsr_s, hsr_r, h14_s, h14_r, h0] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr, hb, hshRole_lt⟩
    | fits [hv.fits_U, hv.N_le_U]
    | (obtain ⟨_, _, _, hrst_st, -, -, hwf₁, -, hr₁, -⟩ := (fastBTreeResetProg_framedTriple
         (args := ⟨fl.pBase, b, shadowRoleOf ((extractFastMeta fl s.mem).curRole b)⟩)
         hmem hr rfl hb hshRole_lt).exists_eq
       rw [hrst_st]
       first
       | exact ⟨fl, rfl, hr₁⟩
       | exact ⟨fl, rfl, (fastWriteBktLane_client_ok (lane := 14) (val := 0) hr₁ hwf₁ hb
           (by decide) (Nat.zero_le _)).2⟩)
    | (obtain ⟨slSh, shMap, hsi_le, hrep_sh, hv_sh, hfp_lt, hloc_val⟩ :=
         hsh_valid (by assumption) (by assumption) (by assumption)
       first
       | exact ⟨fl, (extractFastMeta fl s.mem).shadowIns b, slSh, shMap, rfl, hr, hb, hshRole_lt,
           hsi_le, hrep_sh, hv_sh, hfp_lt, hloc_val⟩
       | (obtain ⟨_, _, _, hins_st, -, -, -, -, hr₃, -⟩ := (fastBTreeInsertProg_framedTriple
            (args := ⟨fl.pBase, b, shadowRoleOf ((extractFastMeta fl s.mem).curRole b), fp, loc⟩)
            hmem hr rfl hb hshRole_lt hsi_le hrep_sh hv_sh hfp_lt hloc_val).exists_eq
          exact hins_st ▸ ⟨fl, rfl, hr₃⟩))

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₁ s₂ : Memory.State),
      FastProgPre w fl.pBase s₁ ∧
      (Memory.spec 0).clientResult s₁ (fastBufItemAllocProg (fl.pBase, 0)) = 0 ∧
      DrainOldShadowPre w ⟨fl.pBase, 0, 0, 0, fl.N⟩ s₁ ∧
      s₂ = (Memory.spec 0).clientState s₁
        (drainOldShadowMaintProg ⟨fl.pBase, 0, 0, 0, fl.N⟩) ∧
      (extractFastMeta fl s₂.mem).shadowCode 0 = 1 := by
  obtain ⟨w, fl, _, _, s₁, -, hv₁, hwf₁, hr₁, hinv₁, -, -, hm⟩ :=
    FastEpochInv.exists_zero_witness
  obtain ⟨curTr, _, _, _, _, htiers⟩ := hinv₁.tiers
  have hcb0 : (extractFastMeta fl s₁.mem).curBufRole = 0 :=
    hm (fl.metaBase + 3) (by omega) (by omega) (by omega) (by omega)
  have hss0 : (extractFastMeta fl s₁.mem).subStep = 0 :=
    hm (fl.metaBase + 4) (by omega) (by omega) (by omega) (by omega)
  have hia0 : curTr.itemAlloc = 0 := by
    have := htiers.cur_item_le
    omega
  obtain ⟨_, _, hia_res, -, -, -, -, hia_eq⟩ :=
    (fastBufItemAllocProg_framedTriple hr₁ (by decide) (hcb0 ▸ htiers.cur_tier.mem_rep)).exists_eq
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  have h36 : 36 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hsc0 : (extractFastMeta fl s₁.mem).shadowCode 0 = 0 := by
    simp only [extractFastMeta, hb0, ↓reduceIte]
    exact readPacked_zero (hm _ (by omega) (by omega) (by omega) (by omega))
      (hm _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨_, s₂, -, hs₂, -, -, -, -, -, -, -, hpost₂⟩ := (drainOldShadowMaintProg_framedTriple
    (args := ⟨fl.pBase, 0, 0, 0, fl.N⟩) (slSh := zeroBTreeSlice) (shMap := fun _ => none)
    hwf₁ hr₁ rfl hb0 (fun h _ _ => absurd hsc0 h)).exists_eq
  obtain ⟨_, _, _, h8, _⟩ := large_bounds_lt_n_max hv₁.thresh_le
  rw [ite_eq_left hsc0, ite_eq_left (show 6 * slabScale fl.N ^ 12 ≤ fl.N by omega)] at hpost₂
  exact ⟨w, fl, s₁, s₂, ⟨fl, rfl, hr₁⟩, hia_res.trans (hia_eq.trans hia0),
    ⟨fl, rfl, hr₁, hb0, fun h _ _ => absurd hsc0 h⟩, hs₂.symm,
    by simp only [hpost₂.1, Function.update_self]⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
