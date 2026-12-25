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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochRemFrameProg

/-!
# Large-Epoch Candidate Salt-Search Primitives (`LargeEpochTrySaltBaseProg`)

Intermediate Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6)
toward `#5356` and `#3167`, built on `LargeEpochBTreeOpsProg` and `LargeEpochShadowCommitProg`.
Provides the slice-reset candidate salt-search transitions (`advanceTrySaltProg`,
`startTrySaltProg`) certified with `Memory.FramedTriple` specs, `FastEpochInvGen` preservation
theorems on all hash seeds, parameter-free `RealizesBounded .exact` certificates (`¬ReadsWidth`),
and a closed non-vacuity witness.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.writeTryResetMetaProg`: shared scalar
  try-salt metadata write (`off := val`, `tryPos := 0`, `tryIns := 0`, `cost ≤ 6`, `¬ReadsWidth`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceTrySaltProg`,
  `startTrySaltProg`: candidate salt-search reset/advance and initialization programs
  (`tryPos := 0`, `tryIns := 0`; no-op when out of bounds; `¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochInvGen.of_drainHalf_meta`:
  shared drain-half `FastEpochInvGen` preservation across `TrySaltMemBound` updates modifying only
  `drainPos` and the five try-salt scalars.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.writeTryResetMetaProg_ft`,
  `realizesBounded_writeTryResetMeta`: `Memory.FramedTriple` (`cost ≤ 6`) and
  `RealizesBounded .exact` certificates for `writeTryResetMetaProg`.

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceTrySaltProg_framedTriple`,
  `realizesBounded_advanceTrySalt`, `advanceTrySaltProg_inv`: `Memory.FramedTriple` (`cost ≤ 42`),
  `RealizesBounded .exact`, and `FastEpochInvGen` preservation on all hash seeds for
  `advanceTrySaltProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.startTrySaltProg_framedTriple`,
  `realizesBounded_startTrySalt`, `startTrySaltProg_inv`: `Memory.FramedTriple` (`cost ≤ 41`),
  `RealizesBounded .exact`, and `FastEpochInvGen` preservation on all hash seeds for
  `startTrySaltProg`.

## Implementation notes

* `setScalarMeta`, `writeMeta_scalar_step`, `fastWriteMeta_client_ok`, `tryRoleProg`,
  `tryRoleProg_ft`, `realizesBounded_tryRole`, `OneSlotPoolState`,
  `OneSlotPoolState.toFastEpochInv`, `FastEpochInv.exists_one_slot_pool`, and
  `FastEpochInv.exists_one_slot_witness` are exported so sibling salt-search and drain modules
  (`LargeEpochTrySaltCommitProg`, `LargeEpochDrainTryOpsProg`, `LargeEpochDrainOldInsertProg`) can
  share try-salt metadata updates, role rotation, and 1-slot non-vacuity
  witnesses without duplicating proofs.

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

/-! ## Section 1: Try-Salt `FastEpochInvGen` Invariant Helpers -/

section TrySaltFrameCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
  {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)} {S : Set ℕ} {s t : Memory.State}

private theorem trySalt_try_inv {b ta ns : ℕ}
    {hsalt : ∀ b' < numBucketsWhp fl.N,
      (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    {mapBTree : ℕ → ℕ → Option ℕ} (hb : b < numBucketsWhp fl.N)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0) (hns_lt : ns < sMaxWhp fl.c fl.N)
    (hcap : bp.bktCount b ≤ 4 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b (tryRoleOf ((extractFastMeta fl s.mem).curRole b))).MemRep
      fl.btL.nSlice zeroBTreeSlice t.mem)
    (hv_z : ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none))
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := ta, tryBkt := b, trySalt := ns, tryPos := 0, tryIns := 0 }) :
    FastTrySaltInv fl bp θ_bkt θ_fp t.mem hsalt mapBTree := by
  refine ⟨hfm.symm ▸ hsub, hfm.symm ▸ hb, hfm.symm ▸ hns_lt, ?_, hfm.symm ▸ hsc0, ?_,
    zeroBTreeSlice, fun _ => none, hfm.symm ▸ hrep, hfm.symm ▸ hv_z,
    (fun _ _ h => nomatch h), fun _ h => ?_⟩
  · simp only [hfm, Nat.zero_le]
  · simp only [hfm]
    omega
  · simp only [hfm, Nat.not_lt_zero] at h

/-- Shared drain-half (`subStep < qEpochWhp fl.N / 2`) `FastEpochInvGen` preservation across
`TrySaltMemBound` transitions preserving `BktSlotsPres fl 5`, all B+-tree slices outside
`(b, tryRoleOf (curRole b))`, and all `FastEpochMeta` fields except `drainPos` and the five
try-salt scalars. -/
theorem FastEpochInvGen.of_drainHalf_meta {b dp' ta' tb' ts' tp' ti' : ℕ}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    {hsalt : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl s.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hmod : Memory.Modifies S s t) (hS : ∀ a ∈ S, TrySaltMemBound fl a)
    (hsl : BktSlotsPres fl 5 s.mem t.mem) (hb : b < numBucketsWhp fl.N)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hother : BtOtherPres fl b (tryRoleOf ((extractFastMeta fl s.mem).curRole b)) s.mem t.mem)
    (hfm : extractFastMeta fl t.mem = { extractFastMeta fl s.mem with
      drainPos := dp', tryAct := ta', tryBkt := tb',
      trySalt := ts', tryPos := tp', tryIns := ti' })
    (hdp_le : dp' ≤ qEpochWhp fl.N)
    (hscan : ∀ id < min dp' oldTr.itemAlloc, bufCheckSlot oldTr id = none)
    (hidle : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl s.mem).shadowCode b' = 0 →
      ¬(ta' = 1 ∧ tb' = b') → (extractFastMeta fl s.mem).curIns b' < 6 * slabScale fl.N ^ 12)
    (htry_le : ta' ≤ 1)
    (htry_t : ta' = 1 → FastTrySaltInv fl bp θ_bkt θ_fp t.mem
      (fun b' hb' => (congrArg (fun m => m.bktSalt b') hfm).trans_lt (hsalt b' hb')) mapBTree) :
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs := by
  obtain ⟨hpt, hsys, hsb, hsf, href, hcN, hm1, htr, hkey⟩ := shadow_frame_preserves hv hS hmod
    hsl hinv.param_table hinv.bp_inv hinv.seed_bkt hinv.seed_fp hinv.refines
  obtain ⟨hv_o, hia_o, hna_o, _, _, hsnd_o⟩ := (ite_eq_left hsub).mp htiers.old_half
  obtain ⟨sl', hrep', hv'⟩ := (htiers.bt_tier b hb).slice
  obtain ⟨_, hne_c, hne_s⟩ := tryRoleOf_lt_and_ne ((extractFastMeta fl s.mem).curRole b)
  obtain ⟨hbt', hcomp'⟩ := shadow_bt_complete_preserves (b := b)
    (shRole := tryRoleOf ((extractFastMeta fl s.mem).curRole b)) hinv htiers (by rw [hfm])
    (fun _ _ => ⟨by rw [hfm], by rw [hfm]⟩) hother
    ⟨sl', hfm.symm ▸ hother b hb _ (hinv.bkt_meta_bounds b hb).curRole_lt (.inr hne_c.symm) sl'
      hrep', hfm.symm ▸ hv'⟩ hkey
  refine ⟨hpt, hcN.trans hinv.hdr_N, hm1.trans hinv.mode_zero, hsb, hsf, hsys,
    hinv.bkt_le_capMax, href, hfm.symm ▸ hinv.role_lt, hfm.symm ▸ hinv.subStep_lt,
    fun b' hb' => hinv.bkt_meta_bounds b' hb' |> fun ⟨h1, h2, h3, _⟩ =>
      ⟨hfm.symm ▸ h1, hfm.symm ▸ h2, hfm.symm ▸ h3, by simpa only [hfm] using hidle b' hb'⟩,
    ⟨curTr, oldTr, mapCur, mapOld, mapBTree,
      ⟨hfm.symm ▸ htr _ curTr htiers.cur_tier.mem_rep, htiers.cur_tier.valid, fun rk b' l' hm =>
        htiers.cur_tier.sound rk b' l' hm |> fun ⟨hb', hl', u', hrk', hk'⟩ =>
          ⟨hb', hl', u', hrk', (hkey b' hb' l' hl').trans hk'⟩⟩,
      hfm.symm ▸ htiers.cur_item_le, htiers.cur_node_le,
      hfm.symm ▸ htr _ oldTr htiers.old_mem_rep,
      by
        simp only [hfm, hsub, ↓reduceIte]
        exact ⟨hv_o, hia_o, hna_o, hdp_le, hscan, fun rk b' l' hm =>
          hsnd_o rk b' l' hm |> fun ⟨hc', hb', hl', u', hrk', hk'⟩ =>
            ⟨hc', hb', hl', u', hrk', (hkey b' hb' l' hl').trans hk'⟩⟩,
      hbt', hcomp', fun b' hb' hsc' => by
        obtain ⟨h1, _, h3, h4, sm', hm', hrep_s, hv_s, heq_s⟩ :=
          htiers.shadow b' hb' (by simpa only [hfm] using hsc')
        have hne : b' ≠ b ∨ shadowRoleOf ((extractFastMeta fl s.mem).curRole b') ≠
            tryRoleOf ((extractFastMeta fl s.mem).curRole b) :=
          if he : b' = b then .inr (he ▸ hne_s.symm) else .inl he
        exact ⟨hfm.symm ▸ h1, fun ⟨hta1, htb⟩ =>
            hsc' (htb ▸ (htry_t (by simpa only [hfm] using hta1)).shadowCode_zero),
          hfm.symm ▸ h3, hfm.symm ▸ h4, sm', hm',
          hfm.symm ▸ hother b' hb' _ (shadowRoleOf_lt_and_ne _).1 hne sm' hrep_s,
          hfm.symm ▸ hv_s, by simpa only [hfm] using heq_s⟩,
      hfm.symm ▸ htry_le, fun hta1 => htry_t (by simpa only [hfm] using hta1)⟩⟩

end TrySaltFrameCtx

/-! ## Section 2: Candidate Salt Search (`advanceTrySaltProg`, `startTrySaltProg`) -/

/-- Pure `FastEpochMeta` update corresponding to scalar try-salt metadata offset
`off ∈ {2, 6, 7, 8, 9}`. -/
@[expose] def setScalarMeta (fm : FastEpochMeta) (off val : ℕ) : FastEpochMeta :=
  if off = 2 then { fm with tryIns := val }
  else if off = 6 then { fm with tryAct := val }
  else if off = 7 then { fm with tryBkt := val }
  else if off = 8 then { fm with trySalt := val }
  else if off = 9 then { fm with tryPos := val }
  else fm

/-- `Memory.FramedTriple` step for writing scalar try-salt metadata offset
`off ∈ {2, 6, 7, 8, 9}` via `fastWriteMetaProg` (`cost ≤ 2`, `S = {fl.metaBase + off}`). -/
theorem writeMeta_scalar_step {fl : FastEpochLayout} {w off val : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hoff : off = 2 ∨ off = 6 ∨ off = 7 ∨ off = 8 ∨ off = 9) (hval : Fits w val) :
    Memory.FramedTriple w s (fastWriteMetaProg ((fl.pBase, off), val)) 2 {fl.metaBase + off}
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s.mem t.mem ∧ BtAllPres fl s.mem t.mem ∧
        extractFastMeta fl t.mem = setScalarMeta (extractFastMeta fl s.mem) off val := by
  have hv := hr.1
  have hoff_rng : 2 ≤ off ∧ off < 10 := by omega
  refine ((fastWriteMetaProg_framedTriple hr hoff_rng hval).wellFormed hwf).mono le_rfl
    fun _ t ⟨⟨_, ht, hrt⟩, hwt⟩ => ?_
  subst ht
  have hsl : BktSlotsPres fl 16 s.mem (Function.update s.mem (fl.metaBase + off) val) :=
    fun _ hslot _ => readPacked_congr (hv.w_eq ▸ hv.io_valid.hw)
      (fun _ _ => Function.update_of_ne (by wram_omega) val s.mem) hslot
  have hbt : BtAllPres fl s.mem (Function.update s.mem (fl.metaBase + off) val) :=
    fun b' hb' role' hrole' _ hrep =>
    let hrv := hv.bt_valid.toSliceRefValid hb' hrole'
    BTreeSliceRef.MemRep.congr hrv.w_pos hrep (fun _ ha => Function.update_of_ne (by
      rcases shadow_owned_mem_bounds hv (Or.inl ha) with _ | _ <;> wram_omega) val s.mem)
      hrv.hhdrIdx hrv.hnodeRange
  refine ⟨hwt, rfl, hrt, hsl, hbt, ?_⟩
  have hsc (k : ℕ) :
      Function.update s.mem (fl.metaBase + off) val (fl.metaBase + k) =
        if k = off then val else s.mem (fl.metaBase + k) := by
    simp only [Function.update_apply, Nat.add_left_cancel_iff]
  have hupd (l0 : ℕ) (hl0 : l0 < 16) :
      (fun b => if b < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
          (Function.update s.mem (fl.metaBase + off) val) (16 * b + l0) else 0) =
      (fun b => if b < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
          s.mem (16 * b + l0) else 0) := by
    funext b
    split_ifs with hb
    · exact hsl _ (by omega) (by omega)
    · rfl
  rcases hoff with rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold extractFastMeta setScalarMeta
    simp only [hsc, hupd 5 (by decide), hupd 12 (by decide), hupd 13 (by decide),
      hupd 14 (by decide), hupd 15 (by decide), ↓reduceIte, Nat.reduceEqDiff]

/-- Single scalar metadata write via `fastWriteMetaProg` preserves `Memory.WellFormed` and
`FastLayoutReady`. -/
theorem fastWriteMeta_client_ok {fl : FastEpochLayout} {w off val : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hoff : 2 ≤ off ∧ off < 10) (hval : Fits w val) :
    Memory.WellFormed w ((Memory.spec 0).clientState s (fastWriteMetaProg ((fl.pBase, off), val))) ∧
    FastLayoutReady w fl
      ((Memory.spec 0).clientState s (fastWriteMetaProg ((fl.pBase, off), val))) := by
  obtain ⟨_, s₁, -, hs₁, -, -, ⟨-, -, hr₁⟩, hwf₁⟩ :=
    ((fastWriteMetaProg_framedTriple hr hoff hval).wellFormed hwf).exists_eq
  exact hs₁ ▸ ⟨hwf₁, hr₁⟩

private theorem scalar_step_bind {fl : FastEpochLayout} {w off val c₂ : ℕ} {S : Set ℕ}
    {s₀ : Memory.State} {k : Memory.Prog Unit} {upd : FastEpochMeta → FastEpochMeta}
    (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀)
    (hoff : off = 2 ∨ off = 6 ∨ off = 7 ∨ off = 8 ∨ off = 9) (hval : Fits w val)
    (hmem : fl.metaBase + off ∈ S)
    (hk : ∀ {s₁ : Memory.State}, FastLayoutReady w fl s₁ → Memory.WellFormed w s₁ →
      Memory.FramedTriple w s₁ k c₂ S fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₁.mem t.mem ∧ BtAllPres fl s₁.mem t.mem ∧
        extractFastMeta fl t.mem = upd (extractFastMeta fl s₁.mem)) :
    Memory.FramedTriple w s₀
      (do
        fastWriteMetaProg ((fl.pBase, off), val)
        k) (2 + c₂) S fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
      BktSlotsPres fl 16 s₀.mem t.mem ∧ BtAllPres fl s₀.mem t.mem ∧
      extractFastMeta fl t.mem = upd (setScalarMeta (extractFastMeta fl s₀.mem) off val) :=
  (writeMeta_scalar_step hr hwf hoff hval).call (c₂ := c₂) (Set.singleton_subset_iff.mpr hmem)
    fun _ _ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ _ =>
      (hk hr₁ hwf₁).mono le_rfl fun _ _ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ =>
        ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
          fun slot hs hm => (hsl₂ slot hs hm).trans (hsl₁ slot hs hm),
          fun b' hb' r' hr' sl hp => hbt₂ b' hb' r' hr' sl (hbt₁ b' hb' r' hr' sl hp),
          hfm₂.trans (congrArg upd hfm₁)⟩

/-- Write scalar metadata slot `off := val` and reset `tryPos := 0` (offset `9`) and `tryIns := 0`
(offset `2`) (`cost ≤ 6`). -/
def writeTryResetMetaProg : (ℕ × ℕ) × ℕ → Memory.Prog Unit
  | ((pBase, off), val) => do
    fastWriteMetaProg ((pBase, off), val)
    fastWriteMetaProg ((pBase, 9), 0)
    fastWriteMetaProg ((pBase, 2), 0)

/-- `Memory.FramedTriple` specification for `writeTryResetMetaProg` on `off ∈ {2, 6, 7, 8, 9}`
(`cost ≤ 6`, `S = {fl.metaBase + 2, fl.metaBase + off, fl.metaBase + 9}`). -/
theorem writeTryResetMetaProg_ft {fl : FastEpochLayout} {w off val : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀)
    (hoff : off = 2 ∨ off = 6 ∨ off = 7 ∨ off = 8 ∨ off = 9) (hval : Fits w val) :
    Memory.FramedTriple w s₀ (writeTryResetMetaProg ((fl.pBase, off), val)) 6
      {fl.metaBase + 2, fl.metaBase + off, fl.metaBase + 9} fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₀.mem t.mem ∧ BtAllPres fl s₀.mem t.mem ∧
        extractFastMeta fl t.mem =
          { setScalarMeta (extractFastMeta fl s₀.mem) off val with tryPos := 0, tryIns := 0 } := by
  have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
  unfold writeTryResetMetaProg
  refine scalar_step_bind (c₂ := 4) (upd := fun fm => { fm with tryPos := 0, tryIns := 0 })
    hr hwf hoff hval (Or.inr (Or.inl rfl)) fun hr₁ hwf₁ => ?_
  refine scalar_step_bind (off := 9) (c₂ := 2) (upd := fun fm => { fm with tryIns := 0 })
    hr₁ hwf₁ (by decide) hz (Or.inr (Or.inr rfl)) fun hr₂ hwf₂ => ?_
  exact (writeMeta_scalar_step (off := 2) hr₂ hwf₂ (Or.inl rfl) hz).frame_mono
    (Set.singleton_subset_iff.mpr (Or.inl rfl))

/-- Parameter-free `RealizesBounded .exact` certificate for `writeTryResetMetaProg`
(`¬ReadsWidth`, `work = 0`) when `2 ≤ off < 10`. -/
theorem realizesBounded_writeTryResetMeta :
    RealizesBounded .exact writeTryResetMetaProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w ((pBase, off), _) s => FastProgPre w pBase s ∧ 2 ≤ off ∧ off < 10)
      (fun _ _ => 0) := by
  unfold writeTryResetMetaProg
  realize [realizesBounded_fastWriteMeta]
  all_goals
    rcases d with ⟨⟨pBase, off⟩, val⟩
    obtain ⟨⟨fl, rfl, hr⟩, hoff⟩ := h
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok (val := val) hr hmem hoff (hwords 2)
    obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok (val := 0) hr₁ hwf₁ (by decide : 2 ≤ 9 ∧ 9 < 10)
      (hr.1.fits_of_lt_2048 (by decide))
    first | exact ⟨fl, rfl, hr⟩ | exact ⟨fl, rfl, hr₁⟩ | exact ⟨fl, rfl, hr₂⟩
          | exact hr.1.fits_of_lt_2048 (by decide)

private def nextSaltProg : ℕ × ℕ → Memory.Prog ℕ
  | (ts, sMax) =>
    if ts < sMax then
      if ts + 1 < sMax then pure (ts + 1) else pure 0
    else pure 0

private theorem nextSaltProg_ft {w ts sMax : ℕ} {s : Memory.State} :
    Memory.FramedTriple w s (nextSaltProg (ts, sMax)) 0 ∅ fun res t =>
      res = (if ts + 1 < sMax then ts + 1 else 0) ∧ t = s := by
  unfold nextSaltProg
  dsimp only
  split_ifs <;> exact Memory.FramedTriple.pure ⟨by omega, rfl⟩

private theorem realizesBounded_nextSalt :
    RealizesBounded .exact nextSaltProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (_, sMax) _ => 6 ≤ w ∧ sMax < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨ts, sMax⟩
    obtain ⟨hw6, hs⟩ := h
    have hpow6 : 64 ≤ 2 ^ w := (by decide : 64 = 2 ^ 6) ▸ Nat.pow_le_pow_right (by decide) hw6
    fits

/-- Candidate salt-search B+-tree slice role rotation corresponding to `tryRoleOf` (`cost = 0`,
`S = ∅`). -/
def tryRoleProg (r : ℕ) : Memory.Prog ℕ :=
  if r = 0 then pure 2 else if r = 1 then pure 0 else pure 1

/-- Pure `Memory.FramedTriple` specification for `tryRoleProg` (`cost = 0`, `S = ∅`). -/
theorem tryRoleProg_ft {w r : ℕ} {s : Memory.State} :
    Memory.FramedTriple w s (tryRoleProg r) 0 ∅ fun res t => res = tryRoleOf r ∧ t = s := by
  unfold tryRoleProg tryRoleOf
  split_ifs <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `tryRoleProg` (`¬ReadsWidth`). -/
theorem realizesBounded_tryRole :
    RealizesBounded .exact tryRoleProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w _ _ => 2 < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals fits

private def resetTryBucketProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    let cRole ← fastReadBktLaneProg (pBase, (b, 12))
    let tRole ← tryRoleProg cRole
    fastBTreeResetProg ⟨pBase, b, tRole⟩

private theorem resetTryBucketProg_ft {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hb : b < numBucketsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (resetTryBucketProg (fl.pBase, b)) 30
      ((fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds) fun _ s₁ =>
        Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧ FastLayoutReady w fl s₁ ∧
        (fl.btL.toSliceRef b tRole).MemRep fl.btL.nSlice zeroBTreeSlice s₁.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        BtOtherPres fl b tRole s₀.mem s₁.mem ∧
        BktSlotsPres fl 5 s₀.mem s₁.mem ∧ extractFastMeta fl s₁.mem = fm := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  have htr_lt : tRole < 3 := (tryRoleOf_lt_and_ne _).1
  have hl := readBktLane_ft hr rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb)
  have htr := tryRoleProg_ft (w := w) (r := fm.curRole b) (s := s₀)
  unfold resetTryBucketProg
  refine Memory.FramedTriple.mono (c := 7 + (0 + 23)) ?_ (by decide) fun _ _ => id
  iterate 2 framed_triple_step
  exact (fastBTreeResetProg_framedTriple (args := ⟨fl.pBase, b, tRole⟩)
    hwf hr rfl hb htr_lt).weaken subset_rfl
    fun _ _ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hother₁, hsl₁⟩ hmod₁ => by
      dsimp only at hsl₁
      exact ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hother₁,
        fun slot hs hm => hsl₁ slot hs (by omega) (by omega),
        extractFastMeta_congr_bt hr.1 htr_lt (hmod₁.mono Set.subset_union_left) hsl₁⟩

private theorem realizesBounded_resetTryBucket :
    RealizesBounded .exact resetTryBucketProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (pBase, b) s => ∃ fl : FastEpochLayout, fl.pBase = pBase ∧
        FastLayoutReady w fl s ∧ b < numBucketsWhp fl.N)
      (fun _ _ => 0) := by
  unfold resetTryBucketProg
  realize [realizesBounded_fastReadBktLane, realizesBounded_tryRole,
    realizesBounded_fastBTreeReset]
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨fl, rfl, hr, hb_lt⟩ := h
    have hrl_c := client_of_load_framedTriple
      (readBktLane_ft hr rfl hb_lt (by decide : 12 < 16) (readPacked_curRole_eq hb_lt))
    have htr_c := client_of_load_framedTriple (tryRoleProg_ft (w := w)
      (r := (extractFastMeta fl s.mem).curRole b) (s := s))
    simp only [StateTransitionSpec.clientResult, hrl_c.1, hrl_c.2, htr_c.1, htr_c.2] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr, hb_lt, (tryRoleOf_lt_and_ne _).1⟩

private theorem compose_resetTryBucket_meta {fl : FastEpochLayout} {w b cTail : ℕ}
    {S S' : Set ℕ} {s₀ : Memory.State} {k : Memory.Prog Unit}
    {upd : FastEpochMeta → FastEpochMeta} (hwf : Memory.WellFormed w s₀)
    (hr : FastLayoutReady w fl s₀) (hb : b < numBucketsWhp fl.N)
    (hS : (fl.btL.toSliceRef b (tryRoleOf ((extractFastMeta fl s₀.mem).curRole b))).hdrOwnedSet
      fl.btL.toPoolBounds ⊆ S')
    (hS_k : S ⊆ S')
    (hk : ∀ {s₁ : Memory.State}, Memory.WellFormed w s₁ → FastLayoutReady w fl s₁ →
      Memory.FramedTriple w s₁ k cTail S fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₁.mem t.mem ∧ BtAllPres fl s₁.mem t.mem ∧
        extractFastMeta fl t.mem = upd (extractFastMeta fl s₁.mem)) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (do resetTryBucketProg (fl.pBase, b); k) (30 + cTail) S'
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧ extractFastMeta fl t.mem = upd fm ∧
        (fl.btL.toSliceRef b tRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        BtOtherPres fl b tRole s₀.mem t.mem :=
  (resetTryBucketProg_ft hwf hr hb).call (c₂ := cTail) hS
    fun _ _ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hother₁, hsl₁, hfm₁⟩ _ =>
      (hk hwf₁ hr₁).weaken hS_k fun _ _ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ _ =>
        ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
          fun slot hs hmod => (hsl₂ slot hs (by omega)).trans (hsl₁ slot hs hmod),
          hfm₂.trans (congrArg upd hfm₁), hbt₂ b hb _ (tryRoleOf_lt_and_ne _).1 _ hrep₁, hv₁,
          fun b' hb' r' hr' hor sl₂ hp =>
            hbt₂ b' hb' r' hr' sl₂ (hother₁ b' hb' r' hr' hor sl₂ hp)⟩

/-- Reset `tryRole` on `tryBkt` (`tryPos := 0`, `tryIns := 0`) and advance `trySalt` (`ts + 1`
if `ts + 1 < sMax`, else `0` on bad seeds so `FastEpochInvGen` holds on all hash seeds until
`Q / 2`). Out-of-bounds `tryBkt ≥ numBucketsWhp fl.N` is a no-op. -/
def advanceTrySaltProg (pBase : ℕ) : Memory.Prog Unit := do
  let b ← fastReadMetaProg (pBase, 7)
  let mCount ← Memory.read (pBase + 11)
  if b < mCount then do
    let ts ← fastReadMetaProg (pBase, 8)
    let sMax ← Memory.read (pBase + 24)
    let nextSalt ← nextSaltProg (ts, sMax)
    resetTryBucketProg (pBase, b)
    writeTryResetMetaProg ((pBase, 8), nextSalt)
  else
    pure ()

/-- `Memory.FramedTriple` specification for `advanceTrySaltProg` (`cost ≤ 42`,
`S = (fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
{fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}`). -/
theorem advanceTrySaltProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : (extractFastMeta fl s₀.mem).tryBkt < numBucketsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole fm.tryBkt)
    let nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
    Memory.FramedTriple w s₀ (advanceTrySaltProg fl.pBase) 42
      ((fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧
        extractFastMeta fl t.mem = { fm with trySalt := nextSalt, tryPos := 0, tryIns := 0 } ∧
        (fl.btL.toSliceRef fm.tryBkt tRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        BtOtherPres fl fm.tryBkt tRole s₀.mem t.mem := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have ⟨_, hpt, _⟩ := hr
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hpt 11 (by decide)
  have h24 : s₀.mem (fl.pBase + 24) = sMaxWhp fl.c fl.N := hpt 24 (by decide)
  have hns_fit : Fits w nextSalt := by
    obtain ⟨_, _, _, _, hsmax_N, _⟩ := large_bounds_lt_n_max hr.1.thresh_le
    dsimp only [nextSalt]
    split_ifs <;> fits [hr.1.fits_U, hr.1.N_le_U]
  have hm7 := fastReadMetaProg_framedTriple hr (by decide : 7 < 18)
  have hm8 := fastReadMetaProg_framedTriple hr (by decide : 8 < 18)
  have hns := nextSaltProg_ft (w := w) (ts := fm.trySalt) (sMax := sMaxWhp fl.c fl.N) (s := s₀)
  unfold advanceTrySaltProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  on_goal 1 =>
    iterate 2 framed_triple_step
    framed_triple_step [h11, eq_true (show s₀.mem (fl.metaBase + 7) < numBucketsWhp fl.N from hb)]
    iterate 2 framed_triple_step
    framed_triple_step [h24]
    framed_triple_step
    exact compose_resetTryBucket_meta
      (upd := fun fm => { fm with trySalt := nextSalt, tryPos := 0, tryIns := 0 }) hwf hr hb
      Set.subset_union_left Set.subset_union_right
      (fun hwf₁ hr₁ => writeTryResetMetaProg_ft (off := 8) hr₁ hwf₁ (by decide) hns_fit)
  omega

/-- Parameter-free `RealizesBounded .exact` certificate for `advanceTrySaltProg`. -/
theorem realizesBounded_advanceTrySalt :
    RealizesBounded .exact advanceTrySaltProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) (fun w pBase s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  unfold advanceTrySaltProg
  realize [realizesBounded_fastReadMeta, realizesBounded_nextSalt,
    realizesBounded_resetTryBucket, realizesBounded_writeTryResetMeta]
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨hw6, hp⟩ := FastProgPre.pBase_bound ⟨fl, rfl, hr⟩
    have hsm_lt : sMaxWhp fl.c fl.N < 2 ^ w := (sMaxWhp_le_pow_bChar hr.1.thresh_le).trans_lt
      (Nat.pow_lt_pow_right (by decide) hr.1.hash_bounds.2.2.1)
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
    have h24 : s.mem (fl.pBase + 24) = sMaxWhp fl.c fl.N := hr.2.1 24 (by decide)
    have hrm7 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 7 < 18))
    have hrm8 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 8 < 18))
    have hns_c := client_of_load_framedTriple (nextSaltProg_ft (w := w)
      (ts := s.mem (fl.metaBase + 8)) (sMax := sMaxWhp fl.c fl.N) (s := s))
    simp only [StateTransitionSpec.clientResult, hrm7.1, hrm7.2, hrm8.1, hrm8.2, h24, hns_c.2] at *
    first
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact ⟨fl, rfl, hr⟩
    | exact hsm_lt
    | omega
    | (have hb_lt : s.mem (fl.metaBase + 7) < numBucketsWhp fl.N := by rwa [← h11]
       first
       | exact ⟨fl, rfl, hr, hb_lt⟩
       | (obtain ⟨_, _, -, hs₁, -, -, _, -, hr₁, -⟩ :=
            (resetTryBucketProg_ft hmem hr hb_lt).exists_eq
          exact hs₁ ▸ ⟨fl, rfl, hr₁⟩))

/-- Advancing to the next candidate salt on `tryBkt` (`advanceTrySaltProg fl.pBase`) preserves
`FastEpochInvGen` on all hash seeds when `tryAct = 1`. -/
theorem advanceTrySaltProg_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hta : (extractFastMeta fl s₀.mem).tryAct = 1) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole fm.tryBkt)
    let nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
    Memory.FramedTriple w s₀ (advanceTrySaltProg fl.pBase) 42
      ((fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
        extractFastMeta fl t.mem = { fm with trySalt := nextSalt, tryPos := 0, tryIns := 0 } := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  have ht_inv := htiers.try_inv hta
  obtain ⟨_, _, _, hdp_le, hscan, _⟩ := (ite_eq_left ht_inv.subStep_lt).mp htiers.old_half
  have hns_lt : nextSalt < sMaxWhp fl.c fl.N := by
    have := SuccinctWhp.sMaxWhp_pos fl.c fl.N
    dsimp only [nextSalt]
    split_ifs <;> omega
  refine (advanceTrySaltProg_framedTriple hwf (hinv.ready hv rfl) ht_inv.tryBkt_lt).weaken
    subset_rfl fun _ _ ⟨hwt, hfr, _, hsl, hfm, hrep, hv_z, hother⟩ hmod => ⟨hwt, hfr, ?_, hfm⟩
  exact hinv.of_drainHalf_meta hv htiers hmod (fun _ ha => by
    rcases ha with ha | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound hv (Or.inl (Set.subset_union_left ha))
    all_goals exact Or.inl ⟨by omega, by omega⟩) hsl ht_inv.tryBkt_lt ht_inv.subStep_lt
    hother hfm hdp_le hscan (fun b' hb' => (hinv.bkt_meta_bounds b' hb').idle_curIns_lt)
    htiers.try_le fun _ => trySalt_try_inv ht_inv.tryBkt_lt ht_inv.subStep_lt
      ht_inv.shadowCode_zero hns_lt (hinv.bkt_le_capMax _ ht_inv.tryBkt_lt) hrep hv_z hfm

private def writeStartTryMetaProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    fastWriteMetaProg ((pBase, 6), 1)
    fastWriteMetaProg ((pBase, 7), b)
    writeTryResetMetaProg ((pBase, 8), 0)

private theorem writeStartTryMetaProg_ft {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀) (hb : Fits w b) :
    Memory.FramedTriple w s₀ (writeStartTryMetaProg (fl.pBase, b)) 10
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9}
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₀.mem t.mem ∧ BtAllPres fl s₀.mem t.mem ∧
        extractFastMeta fl t.mem =
          { extractFastMeta fl s₀.mem with
            tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 } := by
  unfold writeStartTryMetaProg
  refine scalar_step_bind (off := 6) (val := 1) (c₂ := 8)
    (upd := fun fm => { fm with tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 })
    hr hwf (by decide) (hr.1.fits_of_lt_2048 (by decide)) (Or.inr (Or.inl rfl)) fun hr₁ hwf₁ => ?_
  refine scalar_step_bind (off := 7) (c₂ := 6)
    (upd := fun fm => { fm with trySalt := 0, tryPos := 0, tryIns := 0 })
    hr₁ hwf₁ (by decide) hb (Or.inr (Or.inr (Or.inl rfl))) fun hr₂ hwf₂ => ?_
  exact (writeTryResetMetaProg_ft (off := 8) (val := 0) hr₂ hwf₂ (by decide)
    (hr.1.fits_of_lt_2048 (by decide))).frame_mono fun _ ha => by
      rcases ha with rfl | rfl | rfl <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

private theorem realizesBounded_writeStartTryMeta :
    RealizesBounded .exact writeStartTryMetaProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, _) s => FastProgPre w pBase s) (fun _ _ => 0) := by
  unfold writeStartTryMetaProg
  realize [realizesBounded_fastWriteMeta, realizesBounded_writeTryResetMeta]
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok (val := 1) hr hmem (by decide : 2 ≤ 6 ∧ 6 < 10)
      (hr.1.fits_of_lt_2048 (by decide))
    obtain ⟨_, hr₂⟩ :=
      fastWriteMeta_client_ok (val := b) hr₁ hwf₁ (by decide : 2 ≤ 7 ∧ 7 < 10) (hwords 1)
    first | decide | exact ⟨fl, rfl, hr⟩ | exact ⟨fl, rfl, hr₁⟩ | exact ⟨fl, rfl, hr₂⟩
          | exact hr.1.fits_of_lt_2048 (by decide)

/-- Initiate candidate salt search on bucket `b` (`tryAct := 1`, `tryBkt := b`, `trySalt := 0`,
`tryPos := 0`, `tryIns := 0`, resetting `tryRoleOf (curRole b)`). Out-of-bounds
`b ≥ numBucketsWhp fl.N` is a no-op. -/
def startTrySaltProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    let mCount ← Memory.read (pBase + 11)
    if b < mCount then do
      resetTryBucketProg (pBase, b)
      writeStartTryMetaProg (pBase, b)
    else
      pure ()

/-- `Memory.FramedTriple` specification for `startTrySaltProg` (`cost ≤ 41`,
`S = (fl.btL.toSliceRef b (tryRoleOf (fm.curRole b))).hdrOwnedSet fl.btL.toPoolBounds ∪
{fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9}`). -/
theorem startTrySaltProg_framedTriple {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hb : b < numBucketsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (startTrySaltProg (fl.pBase, b)) 41
      ((fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9})
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧
        extractFastMeta fl t.mem =
          { fm with tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 } ∧
        (fl.btL.toSliceRef b tRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        BtOtherPres fl b tRole s₀.mem t.mem := by
  dsimp only
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have ⟨_, hpt, _⟩ := hr
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hpt 11 (by decide)
  have hb_fit : Fits w b := by
    have := numBucketsWhp_le ((whpThreshold_pos fl.c).trans_le hr.1.thresh_le)
    fits [hr.1.fits_U, hr.1.N_le_U]
  unfold startTrySaltProg
  dsimp only
  framed_triple_step
  rw [h11, ite_eq_left hb]
  exact compose_resetTryBucket_meta
    (upd := fun fm => { fm with tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 })
    hwf hr hb Set.subset_union_left Set.subset_union_right
    (fun hwf₁ hr₁ => writeStartTryMetaProg_ft hr₁ hwf₁ hb_fit)

/-- Parameter-free `RealizesBounded .exact` certificate for `startTrySaltProg`. -/
theorem realizesBounded_startTrySalt :
    RealizesBounded .exact startTrySaltProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit)) (fun w (pBase, _) s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  unfold startTrySaltProg
  realize [realizesBounded_resetTryBucket, realizesBounded_writeStartTryMeta]
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨hw6, hp⟩ := FastProgPre.pBase_bound ⟨fl, rfl, hr⟩
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
    first
    | exact hmem.fits_of_lt_frontier (by omega)
    | omega
    | (have hb_lt : b < numBucketsWhp fl.N := by rwa [← h11]
       first
       | exact ⟨fl, rfl, hr, hb_lt⟩
       | (obtain ⟨_, _, -, hs₁, -, -, _, -, hr₁, -⟩ :=
            (resetTryBucketProg_ft hmem hr hb_lt).exists_eq
          exact hs₁ ▸ ⟨fl, rfl, hr₁⟩))

/-- Starting candidate salt search on bucket `b < numBucketsWhp fl.N`
(`startTrySaltProg (fl.pBase, b)`) preserves `FastEpochInvGen` on all hash seeds when
`subStep < Q / 2`, `tryAct = 0`, and `shadowCode b = 0`. -/
theorem startTrySaltProg_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack b : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta0 : (extractFastMeta fl s₀.mem).tryAct = 0)
    (hb : b < numBucketsWhp fl.N) (hsc0 : (extractFastMeta fl s₀.mem).shadowCode b = 0) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (startTrySaltProg (fl.pBase, b)) 41
      ((fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9})
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
        extractFastMeta fl t.mem =
          { fm with tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 } := by
  dsimp only
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  obtain ⟨_, _, _, hdp_le, hscan, _⟩ := (ite_eq_left hsub).mp htiers.old_half
  refine (startTrySaltProg_framedTriple hwf (hinv.ready hv rfl) hb).weaken subset_rfl
    fun _ _ ⟨hwt, hfr, _, hsl, hfm, hrep, hv_z, hother⟩ hmod => ⟨hwt, hfr, ?_, hfm⟩
  exact hinv.of_drainHalf_meta hv htiers hmod (fun _ ha => by
    rcases ha with ha | rfl | rfl | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound hv (Or.inl (Set.subset_union_left ha))
    all_goals exact Or.inl ⟨by omega, by omega⟩) hsl hb hsub hother hfm hdp_le hscan
    (fun b' hb' hsc' _ => (hinv.bkt_meta_bounds b' hb').idle_curIns_lt hsc'
      fun ⟨h1, _⟩ => Nat.zero_ne_one (hta0.symm.trans h1)) le_rfl
    fun _ => trySalt_try_inv hb hsub hsc0 (SuccinctWhp.sMaxWhp_pos fl.c fl.N)
      (hinv.bkt_le_capMax _ hb) hrep hv_z hfm

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

/-- Bundled 1-slot pool invariants with zeroed headers `1..9` and empty `BufCur`. -/
structure OneSlotPoolState (fl : FastEpochLayout) (bp₁ : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (u₀ : Fin fl.U) (v₀ : Fin fl.V) (b₀ : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Static 64-word epoch parameter table is intact. -/
  param_table : fl.ParamTable mem
  /-- Epoch capacity header `metaBase` stores `fl.N`. -/
  hdr_N : mem fl.metaBase = fl.N
  /-- Scalar header slots `1..9` are zero. -/
  hdr_zero : ∀ k, 1 ≤ k → k < 10 → mem (fl.metaBase + k) = 0
  /-- Bucket hash seed is faithfully represented. -/
  seed_bkt : FastBktSeedRep fl θ_bkt mem
  /-- Fingerprint hash seed is faithfully represented. -/
  seed_fp : FastFpSeedRep fl θ_fp mem
  /-- Block-pool system invariant holds at slack `0`. -/
  sys_inv : fl.sysL.StateInv bp₁ 0 mem
  /-- Target bucket index `b₀ < numBucketsWhp fl.N`. -/
  b_lt : b₀ < numBucketsWhp fl.N
  /-- Target bucket holds exactly `1` slot. -/
  bktCount_self : bp₁.bktCount b₀ = 1
  /-- Every non-target bucket is empty. -/
  bktCount_ne : ∀ b' ≠ b₀, bp₁.bktCount b' = 0
  /-- Pool items refine the singleton map `u₀ ↦ v₀`. -/
  refines : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) bp₁.nSide
    (fun p => (bp₁.ownerOf p).1) (slotIoPairAt fl.io mem)
    (Function.update (fun _ : Fin fl.U => (none : Option (Fin fl.V))) u₀ (some v₀))
  /-- Reconstructed key at `(b₀, 0)` equals `u₀.val`. -/
  key_eq : fastKeyAt fl bp₁ θ_bkt mem b₀ 0 = u₀.val
  /-- `BufCur` (`role = 0`) represents `emptyBufTrie`. -/
  cur_empty : (fl.trieL.toBufRt 0).MemRep emptyBufTrie mem

/-- Assemble `FastEpochInv` from `OneSlotPoolState`, bucket bounds, and `FastEpochTiersInv`. -/
theorem OneSlotPoolState.toFastEpochInv {fl : FastEpochLayout} {bp₁ : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {u₀ : Fin fl.U}
    {v₀ : Fin fl.V} {b₀ : ℕ} {mem : ℕ → ℕ}
    (hp : OneSlotPoolState fl bp₁ θ_bkt θ_fp u₀ v₀ b₀ mem)
    (hbm : ∀ b' < numBucketsWhp fl.N, FastBucketMetaBounds (extractFastMeta fl mem) fl.c fl.N b')
    (htiers : FastEpochTiersInv 0 fl bp₁ θ_bkt θ_fp mem
      (fun b' hb' => (hbm b' hb').bktSalt_lt)) :
    FastEpochInv fl bp₁ 0 θ_bkt θ_fp mem
      (Function.update (fun _ : Fin fl.U => (none : Option (Fin fl.V))) u₀ (some v₀)) :=
  ⟨hp.param_table, hp.hdr_N, hp.hdr_zero 1 (by decide) (by decide), hp.seed_bkt, hp.seed_fp,
    hp.sys_inv, fun b' _ => if hbb : b' = b₀ then
      (congrArg bp₁.bktCount hbb |>.trans hp.bktCount_self).le.trans
        ((by decide : 1 ≤ 4).trans (Nat.le_mul_of_pos_right 4 (pow_pos (slabScale_pos fl.N) 12)))
      else (hp.bktCount_ne b' hbb).symm ▸ Nat.zero_le _, hp.refines,
    lt_of_eq_of_lt (hp.hdr_zero 3 (by decide) (by decide)) (by decide),
    lt_of_eq_of_lt (hp.hdr_zero 4 (by decide) (by decide)) (Nat.pow_pos (slabScale_pos fl.N)),
    hbm, htiers⟩

/-- Reachable 1-slot `OneSlotPoolState` witness from `FastEpochInv.exists_zero_witness`. -/
theorem FastEpochInv.exists_one_slot_pool :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp₁ : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (s₁ : Memory.State) (u₀ : Fin fl.U) (v₀ : Fin fl.V),
      let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
      fl.Valid w s₁.frontier ∧ Memory.WellFormed w s₁ ∧ FastLayoutReady w fl s₁ ∧
      OneSlotPoolState fl bp₁ θ_bkt θ_fp u₀ v₀ b₀ s₁.mem ∧
      (∀ b' < numBucketsWhp fl.N, ∀ l0, 5 ≤ l0 → l0 < 16 →
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₁.mem
          (16 * b' + l0) = 0) ∧
      (fl.trieL.toBufRt 1).MemRep emptyBufTrie s₁.mem := by
  obtain ⟨w, fl, θ_bkt, θ_fp, s₀, hup, hv₀, hwf₀, hr₀, hinv₀, h32, h34, hm0⟩ :=
    FastEpochInv.exists_zero_witness
  let bp₀ := BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs
  let u₀ : Fin fl.U := ⟨0, (whpThreshold_pos fl.c).trans_le (hv₀.thresh_le.trans hv₀.N_le_U)⟩
  let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hb₀ : b₀ < numBucketsWhp fl.N := feistelBucket_lt (bWhp fl.N) _ _
  have hbp0 (b' : ℕ) : bp₀.bktCount b' = 0 := Nat.zero_mul fl.mp.K
  have hcap : bp₀.bktCount b₀ < fl.mp.maxSlabs * fl.mp.K := (hbp0 b₀).symm ▸ Nat.mul_pos
    (Nat.mul_pos (by decide : 0 < 4) (pow_pos (slabScale_pos fl.N) 10)) hv₀.mp_valid.K_pos
  obtain ⟨hrep₀, hbal₀, _⟩ := hinv₀.bp_inv
  obtain ⟨_, s₁, -, -, -, hmod₁, hwf₁, hfr₁, hr₁, hsys₁, hbmo₁, hpair₁, hold₁, -⟩ :=
    (fastBpAppendProg_framedTriple (args := ⟨fl.pBase, b₀, keyQuotient (bWhp fl.N) u₀.val, 0⟩)
      hwf₀ hr₀ hinv₀.bp_inv (by simpa only [SlotIoLayout.AppendCap, hup, ↓reduceIte, hv₀.nCap_eq,
        bp₀, BlockPoolState.empty] using Nat.succ_le_of_lt ((whpThreshold_pos fl.c).trans_le
        hv₀.thresh_le)) rfl (hrep₀.M_eq ▸ hb₀) hcap
      ((keyQuotient_lt_two_pow_quotBitsWhp hv₀.N_le_U u₀).trans_le
        (Nat.pow_le_pow_right (by decide) hv₀.qBits_le)) (Nat.two_pow_pos _)).exists_eq
  rw [ite_eq_left (.inl hup)] at hsys₁
  obtain ⟨hbal₁, hM₁, _, _, _, hbc₁, hbc_ne, -⟩ :=
    hbal₀.stepAppend_spec.{0} (hrep₀.M_eq ▸ hb₀) hcap
  have hfr := fastBpMod_frame hv₀ hmod₁.2 hbmo₁
  obtain ⟨hsb₁, hsf₁⟩ := hfr.seeds hv₀ hinv₀.seed_bkt hinv₀.seed_fp
  have ⟨_, hpt₁, _⟩ := hr₁
  have h36 : 36 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hz {a : ℕ} (h : fl.metaBase + 36 ≤ a) : s₀.mem a = 0 :=
    hm0 a (by omega) (by omega) (by omega) (by omega)
  have htr {r : ℕ} (hr : r < 2) (h1 : s₀.mem (fl.metaBase + (if r = 0 then 32 else 34)) = 1) :=
    hfr.trie_memRep r emptyBufTrie (toBufRt_memRep_empty hv₀ hr h1
      (by split_ifs <;> exact hm0 _ (by omega) (by omega) (by omega) (by omega))
      fun _ _ _ => hz (by wram_omega))
  have hhz (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 10) : s₁.mem (fl.metaBase + k) = 0 :=
    (show s₁.mem (fl.metaBase + k) = s₀.mem (fl.metaBase + k) by
      have hfm := hfr.fast_meta
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hfr.hdr_mode, congrArg (·.tryIns) hfm, congrArg (·.curBufRole) hfm,
        congrArg (·.subStep) hfm, congrArg (·.drainPos) hfm, congrArg (·.tryAct) hfm,
        congrArg (·.tryBkt) hfm, congrArg (·.trySalt) hfm, congrArg (·.tryPos) hfm]).trans
      (hm0 _ (by omega) (by omega) (by omega) (by omega))
  dsimp only [BlockPoolSysLayout.BktMetaOtherFrame, BlockPoolLayout.BktMetaOtherFrame,
    BlockPoolLayout.rdBktMeta, FastEpochLayout.sysL, FastEpochLayout.mp, epochBpMetaLayout] at hbmo₁
  exact ⟨w, fl, (bp₀.stepAppend b₀).1, θ_bkt, θ_fp, s₁, u₀, ⟨0, hv₀.V_pos⟩, hfr₁.symm ▸ hv₀,
    hwf₁, hr₁, ⟨hpt₁, hfr.hdr_N.trans hinv₀.hdr_N, hhz, hsb₁, hsf₁, hsys₁, hb₀,
      hbc₁.trans (congrArg (· + 1) (hbp0 b₀)), fun b' hne => (hbc_ne b' hne).trans (hbp0 b'),
      poolRefines_bpAppend ⟨0, hv₀.V_pos⟩ hrep₀.M_eq (hM₁.trans hrep₀.M_eq) hbal₀.core hbal₁.core
        hinv₀.refines rfl rfl hbc₁ hbc_ne hpair₁ hold₁,
      (fastKeyAt_eq_iff hb₀ u₀.val).mp ⟨rfl, congrArg Prod.fst (hbp0 b₀ ▸ hpair₁)⟩,
      htr (by decide) h32⟩,
    fun b' hb' l0 hl1 hl2 =>
      (hbmo₁ b' hb' l0 hl1 hl2).trans (readPacked_zero (hz (by omega)) (hz (by omega))),
    htr (r := 1) (by decide) h34⟩

private theorem one_slot_insert :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp₁ : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (s₃ : Memory.State) (u₀ : Fin fl.U) (v₀ : Fin fl.V) (sl₁ : BTreeSlice),
      let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
      let hs := SuccinctWhp.sMaxWhp_pos fl.c fl.N
      fl.Valid w s₃.frontier ∧ Memory.WellFormed w s₃ ∧ FastLayoutReady w fl s₃ ∧
      OneSlotPoolState fl bp₁ θ_bkt θ_fp u₀ v₀ b₀ s₃.mem ∧
      (fl.trieL.toBufRt 1).MemRep emptyBufTrie s₃.mem ∧
      (fl.btL.toSliceRef b₀ 0).MemRep fl.btL.nSlice sl₁ s₃.mem ∧
      ValidWhpSlice fl.N 1 sl₁ (Function.update (fun _ => none)
        (fpHash fl.c fl.U fl.N θ_fp ⟨0, hs⟩ u₀) (some 0)) ∧
      (∀ b' < numBucketsWhp fl.N,
        (extractFastMeta fl s₃.mem).bktSalt b' = 0 ∧ (extractFastMeta fl s₃.mem).curRole b' = 0 ∧
        (extractFastMeta fl s₃.mem).curIns b' = (if b' = b₀ then 1 else 0) ∧
        (extractFastMeta fl s₃.mem).shadowCode b' = 0 ∧
        (b' ≠ b₀ → (fl.btL.toSliceRef b' 0).MemRep fl.btL.nSlice zeroBTreeSlice s₃.mem)) := by
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₁, u₀, v₀, hv₁, hwf₁, hr₁, hp₁, hl₁, htr1₁⟩ :=
    FastEpochInv.exists_one_slot_pool
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hs_pos := SuccinctWhp.sMaxWhp_pos fl.c fl.N
  have hbt₁ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) :
      (fl.btL.toSliceRef b' 0).MemRep fl.btL.nSlice zeroBTreeSlice s₁.mem :=
    toSliceRef_memRep_zero (hl₁ b' hb' 6 (by decide) (by decide))
      (hl₁ b' hb' 7 (by decide) (by decide))
  obtain ⟨_, s₂, -, -, -, hmod₂, hwf₂, hfr₂, hr₂, hrep₂, hv₂, hbt_o₂, hsl₂⟩ :=
    (fastBTreeInsertProg_framedTriple (args := ⟨fl.pBase, b₀, 0,
        fpHash fl.c fl.U fl.N θ_fp ⟨0, hs_pos⟩ u₀, 0⟩) hwf₁ hr₁ rfl hp₁.b_lt (Nat.zero_lt_succ 2)
      (Nat.zero_le _) (hbt₁ b₀ hp₁.b_lt) (validWhpSlice_zero _ _ _)
      (fpHash_lt fl.c fl.U fl.N θ_fp ⟨0, hs_pos⟩ u₀) (Nat.two_pow_pos _)).exists_eq
  dsimp only at hrep₂ hv₂ hbt_o₂ hsl₂ hmod₂
  obtain ⟨_, s₃, -, -, -, hmod₃, hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ :=
    (writeBktLane_step (lane := 13) (val := 1) hr₂ hwf₂ hp₁.b_lt (by decide)
      ((whpThreshold_pos fl.c).trans_le hv₁.thresh_le)).exists_eq
  have hmod := (hmod₂.mono Set.subset_union_left).trans (hmod₃.mono Set.subset_union_right)
  obtain ⟨hpt₃, hsys₃, hsb₃, hsf₃, href₃, hN₃, _, htr₃, hkey₃⟩ := shadow_frame_preserves hv₁
    (fun _ => shadow_owned_mem_tryBound hv₁) hmod
    (fun slot hs hm => (hsl₃ slot hs (by omega)).trans (hsl₂ slot hs (by omega) (by omega)))
    hp₁.param_table hp₁.sys_inv hp₁.seed_bkt hp₁.seed_fp hp₁.refines
  have hfm₂ := extractFastMeta_congr_bt (hfr₂.symm ▸ hr₂.1) (by decide) hmod₂ hsl₂
  refine ⟨w, fl, bp₁, θ_bkt, θ_fp, s₃, u₀, v₀, _, (hfr₃.trans hfr₂).symm ▸ hv₁, hwf₃, hr₃,
    ⟨hpt₃, hN₃.trans hp₁.hdr_N, fun j hj1 hj2 => (hmod.2 _ (lt_of_lt_of_le (by omega)
      (meta_add_le_frontier hv₁ (by omega : 10 ≤ 36)).1) fun ha => by
        rcases shadow_owned_mem_bounds hv₁ ha with h | h <;> wram_omega).trans
      (hp₁.hdr_zero j hj1 hj2), hsb₃, hsf₃, hsys₃, hp₁.b_lt, hp₁.bktCount_self, hp₁.bktCount_ne,
      href₃, (hkey₃ b₀ hp₁.b_lt 0 (hp₁.bktCount_self ▸ zero_lt_one)).trans hp₁.key_eq,
      htr₃ 0 emptyBufTrie hp₁.cur_empty⟩,
    htr₃ 1 emptyBufTrie htr1₁, hbt₃ b₀ hp₁.b_lt 0 (by decide) _ hrep₂, hv₂, fun b' hb' => ?_⟩
  rw [hfm₃, hfm₂]
  simp only [setBktLaneMeta, Nat.reduceEqDiff, ↓reduceIte, extractFastMeta,
    Function.update_apply, hb']
  exact ⟨hl₁ b' hb' 5 (by decide) (by decide), hl₁ b' hb' 12 (by decide) (by decide),
    by rw [hl₁ b' hb' 13 (by decide) (by decide)], hl₁ b' hb' 15 (by decide) (by decide),
    fun hne => hbt₃ b' hb' 0 (by decide) _ (hbt_o₂ b' hb' 0 (by decide) (.inl hne) _ (hbt₁ b' hb'))⟩

private theorem one_slot_tiers {fl : FastEpochLayout} {bp₁ : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ}
    {u₀ : Fin fl.U} {v₀ : Fin fl.V} {b₀ : ℕ} {sl₁ : BTreeSlice}
    (hth : whpThreshold fl.c ≤ fl.N) (hp : OneSlotPoolState fl bp₁ θ_bkt θ_fp u₀ v₀ b₀ mem)
    (htr1 : (fl.trieL.toBufRt 1).MemRep emptyBufTrie mem)
    (hrep_b0 : (fl.btL.toSliceRef b₀ 0).MemRep fl.btL.nSlice sl₁ mem)
    (hv_b0 : ValidWhpSlice fl.N 1 sl₁ (Function.update (fun _ => none)
      (fpHash fl.c fl.U fl.N θ_fp ⟨0, SuccinctWhp.sMaxWhp_pos fl.c fl.N⟩ u₀) (some 0)))
    (hfm_lanes : ∀ b' < numBucketsWhp fl.N,
      (extractFastMeta fl mem).bktSalt b' = 0 ∧ (extractFastMeta fl mem).curRole b' = 0 ∧
      (extractFastMeta fl mem).curIns b' = (if b' = b₀ then 1 else 0) ∧
      (extractFastMeta fl mem).shadowCode b' = 0 ∧
      (b' ≠ b₀ → (fl.btL.toSliceRef b' 0).MemRep fl.btL.nSlice zeroBTreeSlice mem)) :
    FastEpochTiersInv 0 fl bp₁ θ_bkt θ_fp mem
      (fun b' hb' => (hfm_lanes b' hb').1.symm ▸ SuccinctWhp.sMaxWhp_pos fl.c fl.N) := by
  have hs_pos := SuccinctWhp.sMaxWhp_pos fl.c fl.N
  have hq := two_mul_rIndepWhp_lt_qEpochWhp hth
  have hq_half : 0 < qEpochWhp fl.N / 2 := by omega
  set fp₀ := fpHash fl.c fl.U fl.N θ_fp ⟨0, hs_pos⟩ u₀
  have hcr0 : (extractFastMeta fl mem).curBufRole = 0 := hp.hdr_zero 3 (by decide) (by decide)
  have hta0 : (extractFastMeta fl mem).tryAct = 0 := hp.hdr_zero 6 (by decide) (by decide)
  have hfp_eq : fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl mem).bktSalt b₀, (hfm_lanes b₀ hp.b_lt).1.symm ▸ hs_pos⟩ u₀ = fp₀ :=
    fpHash_congr_salt (hfm_lanes b₀ hp.b_lt).1 u₀
  refine ⟨emptyBufTrie, emptyBufTrie, fun _ => none, fun _ => none,
    fun b' => if b' = b₀ then Function.update (fun _ => none) fp₀ (some 0) else fun _ => none,
    { cur_tier := ⟨hcr0.symm ▸ hp.cur_empty, validBufTrie_empty _ _, fun _ _ _ h => nomatch h⟩
      cur_item_le := Nat.zero_le _, cur_node_le := Nat.le_add_right 1 _
      old_mem_rep := by simpa only [hcr0, Nat.sub_zero] using htr1
      old_half := by
        simp only [extractFastMeta, hp.hdr_zero 4 (by decide) (by decide),
          hp.hdr_zero 5 (by decide) (by decide), hq_half, ↓reduceIte]
        exact ⟨validBufTrie_empty _ _, Nat.zero_le _, Nat.le_add_right 1 _, Nat.zero_le _,
          fun _ h => absurd h (by omega), fun _ _ _ h => nomatch h⟩
      bt_tier := fun b' hb' => by
        obtain ⟨_, hcr, hci, _, hbtz⟩ := hfm_lanes b' hb'
        rcases eq_or_ne b' b₀ with rfl | hbb
        · refine ⟨⟨sl₁, hcr.symm ▸ hrep_b0, by simpa only [hci, ↓reduceIte] using hv_b0⟩,
            fun fp' _ h => ?_⟩
          rcases eq_or_ne fp' fp₀ with rfl | hfp
          · rw [ite_eq_left rfl, Function.update_self] at h
            rcases Option.some.inj h with rfl
            exact ⟨hp.bktCount_self ▸ zero_lt_one, u₀, hfp_eq, hp.key_eq,
              (fun _ _ h => nomatch h), fun _ _ h => nomatch h⟩
          · rw [ite_eq_left rfl, Function.update_of_ne hfp] at h
            cases h
        · refine ⟨⟨zeroBTreeSlice, hcr.symm ▸ hbtz hbb, ?_⟩,
            fun _ _ h => nomatch (congrFun (ite_eq_right hbb) _).symm.trans h⟩
          rw [ite_eq_right hbb]
          exact validWhpSlice_zero _ _ _
      complete := fun b' _ loc' hloc' => by
        rcases eq_or_ne b' b₀ with rfl | hbb
        · rcases Nat.lt_one_iff.mp (hp.bktCount_self ▸ hloc') with rfl
          exact ⟨u₀, hp.key_eq, .inr (.inr (by rw [ite_eq_left rfl, hfp_eq, Function.update_self]))⟩
        · exact absurd (hp.bktCount_ne b' hbb ▸ hloc') (Nat.not_lt_zero _)
      shadow := fun b' hb' hnz => hfm_lanes b' hb' |> fun ⟨_, _, _, hsc, _⟩ => (hnz hsc).elim
      try_le := hta0.symm ▸ Nat.zero_le _
      try_inv := fun h1 => (Nat.one_ne_zero (h1.symm.trans hta0)).elim }⟩

/-- Reusable non-vacuous reachable 1-slot active `FastEpochInv` witness (`bktCount b₀ = 1`,
`subStep = 0`, `tryAct = 0`, `shadowCode b₀ = 0`) for downstream scan and driver examples. -/
theorem FastEpochInv.exists_one_slot_witness :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp₁ : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (s₃ : Memory.State) (u₀ : Fin fl.U) (v₀ : Fin fl.V),
      let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
      let s_abs₁ := Function.update (fun (_ : Fin fl.U) => (none : Option (Fin fl.V))) u₀ (some v₀)
      fl.Valid w s₃.frontier ∧ Memory.WellFormed w s₃ ∧ FastLayoutReady w fl s₃ ∧
      FastEpochInv fl bp₁ 0 θ_bkt θ_fp s₃.mem s_abs₁ ∧
      b₀ < numBucketsWhp fl.N ∧ bp₁.bktCount b₀ = 1 ∧
      s₃.mem (fl.metaBase + 4) = 0 ∧ s₃.mem (fl.metaBase + 6) = 0 ∧
      (extractFastMeta fl s₃.mem).shadowCode b₀ = 0 := by
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₃, u₀, v₀, sl₁, hv₃, hwf₃, hr₃, hp₃, htr1, hrep_b0, hv_b0,
    hfm_lanes⟩ := one_slot_insert
  have hL : 1 ≤ slabScale fl.N ^ 12 := Nat.one_le_pow 12 _ (slabScale_pos fl.N)
  obtain ⟨_, _, _, hsc₀, _⟩ := hfm_lanes _ hp₃.b_lt
  exact ⟨w, fl, bp₁, θ_bkt, θ_fp, s₃, u₀, v₀, hv₃, hwf₃, hr₃,
    hp₃.toFastEpochInv (fun b' hb' => by
      obtain ⟨hbs, hcr, hci, _⟩ := hfm_lanes b' hb'
      refine ⟨hbs.symm ▸ SuccinctWhp.sMaxWhp_pos fl.c fl.N, hcr.symm ▸ by decide, ?_,
        fun _ _ => ?_⟩ <;> rw [hci] <;> split_ifs <;> omega)
      (one_slot_tiers hv₃.thresh_le hp₃ htr1 hrep_b0 hv_b0 hfm_lanes),
    hp₃.b_lt, hp₃.bktCount_self, hp₃.hdr_zero 4 (by decide) (by decide),
    hp₃.hdr_zero 6 (by decide) (by decide), hsc₀⟩

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ s₁ : Memory.State),
      FastProgPre w fl.pBase s₀ ∧
      s₁ = (Memory.spec 0).clientState s₀ (startTrySaltProg (fl.pBase, 0)) ∧
      (extractFastMeta fl s₁.mem).tryAct = 1 := by
  obtain ⟨w, fl, s₀, -, -, -, hwf₀, hr₀, -, -⟩ := FastEpochLayout.exists_ready_wellFormed_witness
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  obtain ⟨_, s₁, -, hs₁, -, -, -, -, -, -, hfm₁, -⟩ :=
    (startTrySaltProg_framedTriple hwf₀ hr₀ hb0).exists_eq
  exact ⟨w, fl, s₀, s₁, ⟨fl, rfl, hr₀⟩, hs₁.symm, by rw [hfm₁]⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
