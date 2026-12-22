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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBpOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
import CslibFrontier.Tactic.WramOmega

/-!
# Large-Epoch Candidate Salt-Search Primitives (`LargeEpochTrySaltBaseProg`)

Intermediate Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6)
toward `#5356` and `#3167`, built on `LargeEpochBTreeOpsProg` and `LargeEpochShadowCommitProg`.
Provides the slice-reset candidate salt-search transitions (`advanceTrySaltProg`,
`startTrySaltProg`) certified with `Memory.FramedTriple` specs, `FastEpochInvGen` preservation
theorems on all hash seeds, parameter-free `RealizesBounded .exact` certificates (`¬ReadsWidth`),
and a closed non-vacuity witness.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.advanceTrySaltProg`,
  `startTrySaltProg`: candidate salt-search reset/advance and initialization programs
  (`tryPos := 0`, `tryIns := 0`; no-op when out of bounds; `¬ReadsWidth`).

## Main results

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
  `tryRoleProg_ft`, `realizesBounded_tryRole`, `trySalt_inv_of_reset`, and
  `FastEpochInv.exists_one_slot_witness` are exported so sibling candidate salt-search modules
  (`LargeEpochTrySaltCommitProg`, `LargeEpochDrainTryOpsProg`) can share try-salt metadata updates,
  role rotation, 3-tier preservation, and 1-slot non-vacuity witnesses without duplicating proofs.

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

private theorem trySalt_try_inv {b ns : ℕ}
    (hsalt : ∀ b' < numBucketsWhp fl.N,
      (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N)
    {mapBTree : ℕ → ℕ → Option ℕ} (hb : b < numBucketsWhp fl.N)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0) (hns_lt : ns < sMaxWhp fl.c fl.N)
    (hcap : bp.bktCount b ≤ 4 * slabScale fl.N ^ 12)
    (hrep : (fl.btL.toSliceRef b (tryRoleOf ((extractFastMeta fl s.mem).curRole b))).MemRep
      fl.btL.nSlice zeroBTreeSlice t.mem)
    (hv_z : ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none))
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 1, tryBkt := b, trySalt := ns, tryPos := 0, tryIns := 0 }) :
    FastTrySaltInv fl bp θ_bkt θ_fp t.mem hsalt mapBTree := by
  have htp : (extractFastMeta fl t.mem).tryPos = 0 := by rw [hfm]
  have hti : (extractFastMeta fl t.mem).tryIns = 0 := by rw [hfm]
  refine
    { subStep_lt := by rw [hfm]; exact hsub
      tryBkt_lt := by rw [hfm]; exact hb
      trySalt_lt := by rw [hfm]; exact hns_lt
      tryPos_le := htp ▸ Nat.zero_le _
      shadowCode_zero := by rw [hfm]; exact hsc0
      work_le := by rw [hfm]; dsimp only; omega
      slice_refines := ?_ }
  refine ⟨zeroBTreeSlice, fun _ => none, ?_, hti ▸ hv_z,
    (fun _ _ h => by cases h), fun _ h => absurd (htp ▸ h) (Nat.not_lt_zero _)⟩
  rw [hfm]
  exact hrep

private theorem trySalt_shadow_pres {b b' : ℕ} {mapBTree : ℕ → ℕ → Option ℕ}
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0)
    (hother : BtOtherPres fl b (tryRoleOf ((extractFastMeta fl s.mem).curRole b)) s.mem t.mem)
    (hsh : (extractFastMeta fl s.mem).shadowCode b' ≠ 0 →
      FastShadowCompInv fl bp s.mem mapBTree b')
    (hfm_b :
      (extractFastMeta fl t.mem).shadowCode b' = (extractFastMeta fl s.mem).shadowCode b' ∧
      (extractFastMeta fl t.mem).shadowIns b' = (extractFastMeta fl s.mem).shadowIns b' ∧
      (extractFastMeta fl t.mem).curIns b' = (extractFastMeta fl s.mem).curIns b' ∧
      (extractFastMeta fl t.mem).curRole b' = (extractFastMeta fl s.mem).curRole b')
    (hfm_tb : (extractFastMeta fl t.mem).tryAct = 1 ∧ (extractFastMeta fl t.mem).tryBkt = b)
    (hb' : b' < numBucketsWhp fl.N) (hsc' : (extractFastMeta fl t.mem).shadowCode b' ≠ 0) :
    FastShadowCompInv fl bp t.mem mapBTree b' := by
  have hsc_s : (extractFastMeta fl s.mem).shadowCode b' ≠ 0 := hfm_b.1 ▸ hsc'
  have hne : b' ≠ b := fun he => hsc_s (he ▸ hsc0)
  obtain ⟨h1, _, h3, h4, sm', hm', hrep_s, hv_s, heq_s⟩ := hsh hsc_s
  refine
    { shPos_lt := hfm_b.1.symm ▸ h1
      not_try := fun ⟨_, hb_eq⟩ => hne (hb_eq.symm.trans hfm_tb.2)
      work_le := hfm_b.1.symm ▸ hfm_b.2.1.symm ▸ h3
      cur_excess_le := hfm_b.1.symm ▸ hfm_b.2.2.1.symm ▸ h4
      slice_refines := ?_ }
  rw [hfm_b.2.2.2, hfm_b.2.1, hfm_b.1]
  exact ⟨sm', hm', hother b' hb' _ (shadowRoleOf_lt_and_ne _).1 (Or.inl hne) sm' hrep_s,
    hv_s, heq_s⟩

/-- Shared 3-tier `FastEpochInvGen` preservation theorem across candidate salt-search transitions
with preserved non-try tiers and an arbitrary valid `FastTrySaltInv` on `t` (`100%` of seeds). -/
theorem trySalt_inv_of_reset {b : ℕ} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    {hsalt : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl s.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    {hsalt₁ : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t)
    (hsl : BktSlotsPres fl 5 s.mem t.mem) (hb : b < numBucketsWhp fl.N)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0)
    (hother : BtOtherPres fl b (tryRoleOf ((extractFastMeta fl s.mem).curRole b)) s.mem t.mem)
    (hcb : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s.mem).curBufRole)
    (hss : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s.mem).subStep)
    (hdp : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s.mem).drainPos)
    (hbs : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s.mem).bktSalt)
    (hfm_b : ∀ b',
      (extractFastMeta fl t.mem).shadowCode b' = (extractFastMeta fl s.mem).shadowCode b' ∧
      (extractFastMeta fl t.mem).shadowIns b' = (extractFastMeta fl s.mem).shadowIns b' ∧
      (extractFastMeta fl t.mem).curIns b' = (extractFastMeta fl s.mem).curIns b' ∧
      (extractFastMeta fl t.mem).curRole b' = (extractFastMeta fl s.mem).curRole b')
    (hfm_tb : (extractFastMeta fl t.mem).tryAct = 1 ∧ (extractFastMeta fl t.mem).tryBkt = b)
    (hbm' : ∀ b' < numBucketsWhp fl.N,
      FastBucketMetaBounds (extractFastMeta fl t.mem) fl.c fl.N b')
    (htry_t : FastTrySaltInv fl bp θ_bkt θ_fp t.mem hsalt₁ mapBTree) :
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs := by
  obtain ⟨hpt, hsys, hsb, hsf, href, hcN, hm1, htr, hkey⟩ := shadow_frame_preserves hv hS hmod
    hsl hinv.param_table hinv.bp_inv hinv.seed_bkt hinv.seed_fp hinv.refines
  obtain ⟨hcur', hold_rep', hold_half'⟩ := shadow_cur_old_preserves htiers htr hkey
    hcb hss hdp fun hnot => absurd hsub hnot
  obtain ⟨sl', hrep', hv'⟩ := (htiers.bt_tier b hb).slice
  have hbt_b : ∃ sl,
      (fl.btL.toSliceRef b ((extractFastMeta fl t.mem).curRole b)).MemRep fl.btL.nSlice sl t.mem ∧
      ValidWhpSlice fl.N ((extractFastMeta fl t.mem).curIns b) sl (mapBTree b) :=
    ⟨sl', by
      rw [(hfm_b b).2.2.2]
      exact hother b hb _ (hinv.bkt_meta_bounds b hb).curRole_lt
        (Or.inr (tryRoleOf_lt_and_ne _).2.1.symm) sl' hrep', by
      rw [(hfm_b b).2.2.1]
      exact hv'⟩
  obtain ⟨hbt', hcomp'⟩ := shadow_bt_complete_preserves hinv htiers hbs
    (fun b' _ => ⟨(hfm_b b').2.2.2, (hfm_b b').2.2.1⟩) hother hbt_b hkey
  refine
    { param_table := hpt, hdr_N := hcN.trans hinv.hdr_N, mode_zero := hm1.trans hinv.mode_zero,
      seed_bkt := hsb, seed_fp := hsf, bp_inv := hsys, bkt_le_capMax := hinv.bkt_le_capMax,
      refines := href, role_lt := hcb ▸ hinv.role_lt, subStep_lt := hss ▸ hinv.subStep_lt,
      bkt_meta_bounds := hbm',
      tiers := ⟨curTr, oldTr, mapCur, mapOld, mapBTree, hcur',
        hss ▸ htiers.cur_item_le, htiers.cur_node_le, hold_rep', hold_half',
        hbt', hcomp', fun b' hb' => trySalt_shadow_pres hsc0 hother (htiers.shadow b' hb')
          (hfm_b b') hfm_tb hb',
        hfm_tb.1 ▸ Nat.le_refl 1, fun _ => htry_t⟩ }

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
        BktSlotsPres fl 16 s.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem = setScalarMeta (extractFastMeta fl s.mem) off val := by
  have hv := hr.1
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hoff_rng : 2 ≤ off ∧ off < 10 := by
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ((fastWriteMetaProg_framedTriple hr hoff_rng hval).wellFormed hwf).mono le_rfl
    fun _ t ⟨⟨_, ht, hrt⟩, hwt⟩ => ?_
  subst ht
  have hsl : BktSlotsPres fl 16 s.mem
      (Function.update s.mem (fl.metaBase + off) val) := fun slot hslot _ =>
    readPacked_congr hw (fun a _ => by
      refine Function.update_of_ne ?_ val s.mem
      have h32 : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
      omega) hslot
  have hbt : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂
        (Function.update s.mem (fl.metaBase + off) val) := fun b' hb' role' hrole' sl₂ hrep =>
    let hrv := hv.bt_valid.toSliceRefValid hb' hrole'
    BTreeSliceRef.MemRep.congr hrv.w_pos hrep (fun a ha => by
      refine Function.update_of_ne ?_ val s.mem
      rcases shadow_owned_mem_bounds hv (Or.inl ha) with h1 | h2
      · have : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
        omega
      · have : 32 ≤ offBTreeMeta fl.c fl.w fl.N := by wram_omega
        omega) hrv.hhdrIdx hrv.hnodeRange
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

private def writeTryResetMetaProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, nextSalt) => do
    fastWriteMetaProg ((pBase, 8), nextSalt)
    fastWriteMetaProg ((pBase, 9), 0)
    fastWriteMetaProg ((pBase, 2), 0)

private theorem writeTryResetMetaProg_ft {fl : FastEpochLayout} {w nextSalt : ℕ}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀)
    (hns : Fits w nextSalt) :
    Memory.FramedTriple w s₀ (writeTryResetMetaProg (fl.pBase, nextSalt)) 6
      {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9} fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₀.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem =
          { extractFastMeta fl s₀.mem with trySalt := nextSalt, tryPos := 0, tryIns := 0 } := by
  have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
  unfold writeTryResetMetaProg
  refine Memory.FramedTriple.bind_same (c₂ := 4)
    (((writeMeta_scalar_step hr hwf (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hns).frame_mono
      (by simp)).mono le_rfl fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ => ?_)
  refine Memory.FramedTriple.bind_same (c₂ := 2)
    (((writeMeta_scalar_step hr₁ hwf₁ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hz).frame_mono
      (by simp)).mono le_rfl fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_)
  exact ((writeMeta_scalar_step hr₂ hwf₂ (Or.inl rfl) hz).frame_mono (by simp)).mono le_rfl
    fun _ t ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ => by
      simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂ hfm₃
      exact ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃,
        fun slot hs hk => (hsl₃ slot hs hk).trans ((hsl₂ slot hs hk).trans (hsl₁ slot hs hk)),
        fun b' hb' r' hr' sl₂ hp => hbt₃ b' hb' r' hr' sl₂ (hbt₂ b' hb' r' hr' sl₂
          (hbt₁ b' hb' r' hr' sl₂ hp)),
        by rw [hfm₃, hfm₂, hfm₁]⟩

private theorem realizesBounded_writeTryResetMeta :
    RealizesBounded .exact writeTryResetMetaProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, nextSalt) s => FastProgPre w pBase s ∧ Fits w nextSalt) (fun _ _ => 0) := by
  have hw := realizesBounded_fastWriteMeta
  unfold writeTryResetMetaProg
  realize
  all_goals
    rcases d with ⟨pBase, nextSalt⟩
    obtain ⟨⟨fl, rfl, hr⟩, hns⟩ := h
    have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok hr hmem (by decide : 2 ≤ 8 ∧ 8 < 10) hns
    obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok hr₁ hwf₁ (by decide : 2 ≤ 9 ∧ 9 < 10) hz
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr₁⟩
    | exact ⟨fl, rfl, hr₂⟩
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
  by_cases h1 : ts + 1 < sMax
  · have h0 : ts < sMax := by omega
    simp only [h0, h1, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · by_cases h0 : ts < sMax <;> simp only [h0, h1, ↓reduceIte] <;>
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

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
  set S := (fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds
  have htr_lt : tRole < 3 := (tryRoleOf_lt_and_ne _).1
  have hl12 := readPacked_curRole_eq (fl := fl) (mem := s₀.mem) hb
  have hl := (fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)).frame_mono
    (Set.empty_subset S)
  have htr := (tryRoleProg_ft (w := w) (r := fm.curRole b) (s := s₀)).frame_mono
    (Set.empty_subset S)
  unfold resetTryBucketProg
  refine Memory.FramedTriple.bind_same (c₂ := 23) (hl.mono le_rfl fun _ _ ⟨hcr, hst⟩ => ?_)
  rw [hcr, hst, hl12]
  refine Memory.FramedTriple.bind_same (c₂ := 23) (htr.mono le_rfl fun _ _ ⟨htr', hst⟩ => ?_)
  rw [htr', hst]
  have hbr := fastBTreeResetProg_framedTriple (args := ⟨fl.pBase, b, tRole⟩) hwf hr rfl hb htr_lt
  exact Memory.Triple.mono hbr le_rfl
    fun _ s₁ ⟨hmod₁, hwf₁, hfr₁, hr₁, hrep₁, hv₁, hother₁, hsl₁⟩ => by
      dsimp only at hsl₁
      exact ⟨hmod₁, hwf₁, hfr₁, hr₁, hrep₁, hv₁, hother₁,
        fun slot hs hm => hsl₁ slot hs (by omega) (by omega),
        extractFastMeta_congr_bt hr.1 htr_lt (hmod₁.mono Set.subset_union_left) hsl₁⟩

private theorem realizesBounded_resetTryBucket :
    RealizesBounded .exact resetTryBucketProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (pBase, b) s => ∃ fl : FastEpochLayout, fl.pBase = pBase ∧
        FastLayoutReady w fl s ∧ b < numBucketsWhp fl.N)
      (fun _ _ => 0) := by
  have hrl := realizesBounded_fastReadBktLane
  have htr := realizesBounded_tryRole
  have hbr := realizesBounded_fastBTreeReset
  unfold resetTryBucketProg
  realize
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨fl, rfl, hr, hb_lt⟩ := h
    have hrl_c := client_of_load_framedTriple
      (fastReadBktLaneProg_framedTriple hr hb_lt (by decide : 12 < 16))
    have htr_c := client_of_load_framedTriple (tryRoleProg_ft (w := w)
      (r := (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 12)))) (s := s))
    simp only [StateTransitionSpec.clientResult] at hrl_c htr_c
    simp only [hrl_c.1] at htr_c
    simp only [hrl_c.1, hrl_c.2, htr_c.1, htr_c.2] at *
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
        BktSlotsPres fl 16 s₁.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₁.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem = upd (extractFastMeta fl s₁.mem)) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (do resetTryBucketProg (fl.pBase, b); k) (30 + cTail) S'
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧ extractFastMeta fl t.mem = upd fm ∧
        (fl.btL.toSliceRef b tRole).MemRep fl.btL.nSlice zeroBTreeSlice t.mem ∧
        ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none) ∧
        BtOtherPres fl b tRole s₀.mem t.mem := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  refine Memory.FramedTriple.bind_same (c₂ := cTail)
    ((resetTryBucketProg_ft hwf hr hb).frame_mono hS |>.mono le_rfl
      fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hother₁, hsl₁, hfm₁⟩ => ?_)
  refine ((hk hwf₁ hr₁).frame_mono hS_k).mono le_rfl
    fun _ t ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ =>
      ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
        fun slot hs hmod => (hsl₂ slot hs (by omega)).trans (hsl₁ slot hs hmod),
        by rw [hfm₂, hfm₁], hbt₂ b hb tRole (tryRoleOf_lt_and_ne _).1 _ hrep₁, hv₁,
        fun b' hb' r' hr' hor sl₂ hp => hbt₂ b' hb' r' hr' sl₂ (hother₁ b' hb' r' hr' hor sl₂ hp)⟩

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
    writeTryResetMetaProg (pBase, nextSalt)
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
  set tRole := tryRoleOf (fm.curRole fm.tryBkt)
  set nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
  set S := (fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
    {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}
  have hp_fr : fl.pBase + 64 ≤ s₀.frontier :=
    hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
  have h24 : s₀.mem (fl.pBase + 24) = sMaxWhp fl.c fl.N := hr.2.1 24 (by decide)
  have hns_fit : Fits w nextSalt := by
    have hsm := (sMaxWhp_le_pow_bChar hr.1.thresh_le).trans_lt
      (Nat.pow_lt_pow_right (by decide) hr.1.hash_bounds.2.2.1)
    have hsm_pos := SuccinctWhp.sMaxWhp_pos fl.c fl.N
    dsimp only [nextSalt]
    split_ifs
    · exact Nat.lt_of_lt_of_le (by omega) hsm.le
    · exact Nat.lt_of_lt_of_le hsm_pos hsm.le
  have hm7 :=
    (fastReadMetaProg_framedTriple hr (by decide : 7 < 18)).frame_mono (Set.empty_subset S)
  have hm11 := (Memory.FramedTriple.read (w := w) (s := s₀)
    (Q := fun r t => r = s₀.mem (fl.pBase + 11) ∧ t = s₀) (by omega) ⟨rfl, rfl⟩).frame_mono
    (Set.empty_subset S)
  have hm8 :=
    (fastReadMetaProg_framedTriple hr (by decide : 8 < 18)).frame_mono (Set.empty_subset S)
  have hm24 := (Memory.FramedTriple.read (w := w) (s := s₀)
    (Q := fun r t => r = s₀.mem (fl.pBase + 24) ∧ t = s₀) (by omega) ⟨rfl, rfl⟩).frame_mono
    (Set.empty_subset S)
  have hns := (nextSaltProg_ft (w := w) (ts := fm.trySalt) (sMax := sMaxWhp fl.c fl.N)
    (s := s₀)).frame_mono (Set.empty_subset S)
  have htail := compose_resetTryBucket_meta (upd := fun fm =>
    { fm with trySalt := nextSalt, tryPos := 0, tryIns := 0 }) hwf hr hb
    (Set.subset_union_left : _ ⊆ S) Set.subset_union_right
    (fun {s₁} hwf₁ hr₁ => writeTryResetMetaProg_ft hr₁ hwf₁ hns_fit)
  unfold advanceTrySaltProg
  refine Memory.FramedTriple.bind_same (c₂ := 40) (hm7.mono le_rfl fun _ _ ⟨hb7, hst⟩ => ?_)
  rw [hb7, hst]
  have hb_mem : s₀.mem (fl.metaBase + 7) < numBucketsWhp fl.N := hb
  refine Memory.FramedTriple.bind_same (c₂ := 39) (hm11.mono le_rfl fun _ _ ⟨hmc, hst⟩ => ?_)
  rw [hmc, hst, h11, ite_eq_left hb_mem]
  refine Memory.FramedTriple.bind_same (c₂ := 37) (hm8.mono le_rfl fun _ _ ⟨hts, hst⟩ => ?_)
  rw [hts, hst]
  refine Memory.FramedTriple.bind_same (c₂ := 36) (hm24.mono le_rfl fun _ _ ⟨hsm, hst⟩ => ?_)
  rw [hsm, hst, h24]
  refine Memory.FramedTriple.bind_same (c₂ := 36) (hns.mono le_rfl fun _ _ ⟨hns', hst⟩ => ?_)
  rw [hns', hst]
  exact htail

/-- Parameter-free `RealizesBounded .exact` certificate for `advanceTrySaltProg`. -/
theorem realizesBounded_advanceTrySalt :
    RealizesBounded .exact advanceTrySaltProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) (fun w pBase s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hns := realizesBounded_nextSalt
  have hrb := realizesBounded_resetTryBucket
  have hwt := realizesBounded_writeTryResetMeta
  unfold advanceTrySaltProg
  realize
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
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hrm7 hrm8 hns_c
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hrm7.1, hrm7.2, hrm8.1, hrm8.2, h24, hns_c.1, hns_c.2] at *
    first
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact ⟨fl, rfl, hr⟩
    | exact hsm_lt
    | omega
    | (have hb_lt : s.mem (fl.metaBase + 7) < numBucketsWhp fl.N := by rwa [← h11]
       first
       | exact ⟨fl, rfl, hr, hb_lt⟩
       | (obtain ⟨_, s₁, -, hs₁, -, -, _, -, hr₁, -⟩ :=
            (resetTryBucketProg_ft hmem hr hb_lt).exists_eq
          simp only [StateTransitionSpec.clientState] at hs₁
          try rw [hs₁]
          first
          | exact ⟨fl, rfl, hr₁⟩
          | (have hsm_pos := SuccinctWhp.sMaxWhp_pos fl.c fl.N
             split_ifs
             · exact Nat.lt_of_lt_of_le (by omega) hsm_lt.le
             · exact Nat.lt_of_lt_of_le hsm_pos hsm_lt.le)))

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
  set tRole := tryRoleOf (fm.curRole fm.tryBkt)
  set nextSalt := if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
  have ht_inv := htiers.try_inv hta
  have hb := ht_inv.tryBkt_lt
  have hS : ∀ a ∈ (fl.btL.toSliceRef fm.tryBkt tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
      {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}, TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound hv (Or.inl (Set.subset_union_left ha))
    all_goals exact Or.inl ⟨by omega, by omega⟩
  have hns_lt : nextSalt < sMaxWhp fl.c fl.N := by
    have hsm_pos := SuccinctWhp.sMaxWhp_pos fl.c fl.N
    dsimp only [nextSalt]
    split_ifs <;> omega
  refine Memory.Triple.mono (advanceTrySaltProg_framedTriple hwf (hinv.ready hv rfl) hb) le_rfl
    fun _ t ⟨hmod, hwt, hfr, _, hsl, hfm, hrep, hv_z, hother⟩ => ⟨hmod, hwt, hfr, ?_, hfm⟩
  have hfm' : extractFastMeta fl t.mem =
      { fm with
        tryAct := 1, tryBkt := fm.tryBkt, trySalt := nextSalt, tryPos := 0, tryIns := 0 } := by
    rw [hfm]
    let g : ℕ → FastEpochMeta := fun a =>
      { fm with tryAct := a, tryBkt := fm.tryBkt, trySalt := nextSalt, tryPos := 0, tryIns := 0 }
    exact congrArg g hta
  obtain ⟨_, _, _, _, mapBTree, htiers⟩ := hinv.tiers
  exact trySalt_inv_of_reset hv hinv htiers hS hmod hsl hb ht_inv.subStep_lt
    ht_inv.shadowCode_zero hother (by rw [hfm']) (by rw [hfm']) (by rw [hfm']) (by rw [hfm'])
    (fun _ => ⟨by rw [hfm'], by rw [hfm'], by rw [hfm'], by rw [hfm']⟩)
    ⟨by rw [hfm'], by rw [hfm']⟩ (fun b' hb' => by
      have hbm := hinv.bkt_meta_bounds b' hb'
      rw [hfm]
      exact ⟨hbm.bktSalt_lt, hbm.curRole_lt, hbm.curIns_le, hbm.idle_curIns_lt⟩)
    (trySalt_try_inv (fun b' hb' =>
        (congrArg (fun m => m.bktSalt b') hfm').trans_lt (hinv.bkt_meta_bounds b' hb').bktSalt_lt)
      hb ht_inv.subStep_lt ht_inv.shadowCode_zero hns_lt (hinv.bkt_le_capMax _ hb) hrep hv_z hfm')

private def writeStartTryMetaProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    fastWriteMetaProg ((pBase, 6), 1)
    fastWriteMetaProg ((pBase, 7), b)
    writeTryResetMetaProg (pBase, 0)

private theorem writeStartTryMetaProg_ft {fl : FastEpochLayout} {w b : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀) (hb : Fits w b) :
    Memory.FramedTriple w s₀ (writeStartTryMetaProg (fl.pBase, b)) 10
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9}
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₀.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem =
          { extractFastMeta fl s₀.mem with
            tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 } := by
  have h1 : Fits w 1 := hr.1.fits_of_lt_2048 (by decide)
  have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
  unfold writeStartTryMetaProg
  refine Memory.FramedTriple.bind_same (c₂ := 8)
    (((writeMeta_scalar_step hr hwf (Or.inr (Or.inl rfl)) h1).frame_mono (by simp)).mono le_rfl
      fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ => ?_)
  refine Memory.FramedTriple.bind_same (c₂ := 6)
    (((writeMeta_scalar_step hr₁ hwf₁ (Or.inr (Or.inr (Or.inl rfl))) hb).frame_mono
      (by simp)).mono le_rfl fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_)
  have hs289 : ({fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9} : Set ℕ) ⊆
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9} := by
    intro a ha
    rcases ha with rfl | rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  exact ((writeTryResetMetaProg_ft hr₂ hwf₂ hz).frame_mono hs289).mono le_rfl
    fun _ t ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ => by
      simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂
      exact ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃,
        fun slot hs hk => (hsl₃ slot hs hk).trans ((hsl₂ slot hs hk).trans (hsl₁ slot hs hk)),
        fun b' hb' r' hr' sl₂ hp => hbt₃ b' hb' r' hr' sl₂ (hbt₂ b' hb' r' hr' sl₂
          (hbt₁ b' hb' r' hr' sl₂ hp)),
        by rw [hfm₃, hfm₂, hfm₁]⟩

private theorem realizesBounded_writeStartTryMeta :
    RealizesBounded .exact writeStartTryMetaProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, b) s => FastProgPre w pBase s ∧ Fits w b) (fun _ _ => 0) := by
  have hw := realizesBounded_fastWriteMeta
  have hwt := realizesBounded_writeTryResetMeta
  unfold writeStartTryMetaProg
  realize
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨⟨fl, rfl, hr⟩, hb⟩ := h
    have h1 : Fits w 1 := hr.1.fits_of_lt_2048 (by decide)
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok hr hmem (by decide : 2 ≤ 6 ∧ 6 < 10) h1
    obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok hr₁ hwf₁ (by decide : 2 ≤ 7 ∧ 7 < 10) hb
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr₁⟩
    | exact ⟨fl, rfl, hr₂⟩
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
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  set S := (fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
    {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9}
  have hp_fr : fl.pBase + 64 ≤ s₀.frontier :=
    hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
  have hb_fit : Fits w b :=
    Nat.lt_of_lt_of_le (hb.trans_le (numBucketsWhp_le ((whpThreshold_pos fl.c).trans_le
      hr.1.thresh_le))) (hr.1.fits_U.of_le hr.1.N_le_U).le
  have hm11 := (Memory.FramedTriple.read (w := w) (s := s₀)
    (Q := fun r t => r = s₀.mem (fl.pBase + 11) ∧ t = s₀) (by omega) ⟨rfl, rfl⟩).frame_mono
    (Set.empty_subset S)
  have htail := compose_resetTryBucket_meta (upd := fun fm =>
    { fm with tryAct := 1, tryBkt := b, trySalt := 0, tryPos := 0, tryIns := 0 }) hwf hr hb
    (Set.subset_union_left : _ ⊆ S) Set.subset_union_right
    (fun {s₁} hwf₁ hr₁ => writeStartTryMetaProg_ft hr₁ hwf₁ hb_fit)
  unfold startTrySaltProg
  dsimp only
  refine Memory.FramedTriple.bind_same (c₂ := 40) (hm11.mono le_rfl fun _ _ ⟨hmc, hst⟩ => ?_)
  rw [hmc, hst, h11, ite_eq_left hb]
  exact htail

/-- Parameter-free `RealizesBounded .exact` certificate for `startTrySaltProg`. -/
theorem realizesBounded_startTrySalt :
    RealizesBounded .exact startTrySaltProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit)) (fun w (pBase, _) s => FastProgPre w pBase s)
      (fun _ _ => 0) := by
  have hrb := realizesBounded_resetTryBucket
  have hws := realizesBounded_writeStartTryMeta
  unfold startTrySaltProg
  realize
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
       | (have hb_fit : Fits w b :=
            Nat.lt_of_lt_of_le (hb_lt.trans_le (numBucketsWhp_le ((whpThreshold_pos fl.c).trans_le
              hr.1.thresh_le))) (hr.1.fits_U.of_le hr.1.N_le_U).le
          obtain ⟨_, s₁, -, hs₁, -, -, _, -, hr₁, -⟩ :=
            (resetTryBucketProg_ft hmem hr hb_lt).exists_eq
          simp only [StateTransitionSpec.clientState] at hs₁ ⊢
          try rw [hs₁]
          first | exact ⟨fl, rfl, hr₁⟩ | exact hb_fit))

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
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  have hS : ∀ a ∈ (fl.btL.toSliceRef b tRole).hdrOwnedSet fl.btL.toPoolBounds ∪
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 7, fl.metaBase + 8, fl.metaBase + 9},
      TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound hv (Or.inl (Set.subset_union_left ha))
    all_goals exact Or.inl ⟨by omega, by omega⟩
  have hs0_lt := SuccinctWhp.sMaxWhp_pos fl.c fl.N
  refine Memory.Triple.mono (startTrySaltProg_framedTriple hwf (hinv.ready hv rfl) hb) le_rfl
    fun _ t ⟨hmod, hwt, hfr, _, hsl, hfm, hrep, hv_z, hother⟩ => ⟨hmod, hwt, hfr, ?_, hfm⟩
  obtain ⟨_, _, _, _, mapBTree, htiers⟩ := hinv.tiers
  exact trySalt_inv_of_reset hv hinv htiers hS hmod hsl hb hsub hsc0 hother
    (by rw [hfm]) (by rw [hfm]) (by rw [hfm]) (by rw [hfm])
    (fun _ => ⟨by rw [hfm], by rw [hfm], by rw [hfm], by rw [hfm]⟩)
    ⟨by rw [hfm], by rw [hfm]⟩ (fun b' hb' => by
      rw [hfm]
      have ⟨h1, h2, h3, h4⟩ := hinv.bkt_meta_bounds b' hb'
      exact ⟨h1, h2, h3, fun hsc' _ => h4 hsc' fun ⟨h1', _⟩ =>
        absurd (hta0.symm.trans h1') (by decide)⟩)
    (trySalt_try_inv (fun b' hb' =>
        (congrArg (fun m => m.bktSalt b') hfm).trans_lt (hinv.bkt_meta_bounds b' hb').bktSalt_lt)
      hb hsub hsc0 hs0_lt (hinv.bkt_le_capMax _ hb) hrep hv_z hfm)

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private theorem one_slot_append_step {w : ℕ} {fl : FastEpochLayout}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s₀ : Memory.State} (hup : fl.io.usePaged = 0) (hv₀ : fl.Valid w s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hr₀ : FastLayoutReady w fl s₀)
    (hinv₀ : FastEpochInv fl (BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs) 0 θ_bkt θ_fp
      s₀.mem (fun _ => none)) (u₀ : Fin fl.U) (v₀ : Fin fl.V) :
    let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
    ∃ (bp₁ : BlockPoolState) (s₁ : Memory.State),
      bp₁.Balanced ∧ bp₁.M = fl.mp.M ∧ bp₁.nSide = 1 ∧ bp₁.bktCount b₀ = 1 ∧
      (∀ b' ≠ b₀, bp₁.bktCount b' = 0) ∧ bp₁.toPhys b₀ 0 = 0 ∧
      Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      FastLayoutReady w fl s₁ ∧ fl.sysL.StateInv bp₁ 0 s₁.mem ∧
      Memory.Modifies fl.sysL.OwnsAddr s₀ s₁ ∧ fl.sysL.BktMetaOtherFrame s₀.mem s₁.mem ∧
      slotIoPairAt fl.io s₁.mem 0 = (keyQuotient (bWhp fl.N) u₀.val, v₀.val) := by
  intro b₀
  let bp₀ := BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs
  have hbc₀ (b' : ℕ) : bp₀.bktCount b' = 0 := by
    simp only [bp₀, BlockPoolState.bktCount, BlockPoolState.empty, Nat.zero_mul, Nat.add_zero]
  have hcap_bkt : bp₀.bktCount b₀ < fl.mp.maxSlabs * fl.mp.K :=
    (hbc₀ b₀).symm ▸ Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4)
      (pow_pos (slabScale_pos fl.N) 10)) hv₀.mp_valid.K_pos
  have hcap_app : fl.io.AppendCap s₀.mem bp₀.nSide := by
    simp only [SlotIoLayout.AppendCap, hup, ↓reduceIte, hv₀.nCap_eq]
    exact (whpThreshold_pos fl.c).trans_le hv₀.thresh_le
  obtain ⟨_, s₁, -, -, -, hmod₁, hwf₁, hfr₁, hr₁, hsys₁, hbmo₁, hnew₁, -, -⟩ :=
    (fastBpAppendProg_framedTriple (args := ⟨fl.pBase, b₀, keyQuotient (bWhp fl.N) u₀.val, v₀.val⟩)
      hwf₀ hr₀ hinv₀.bp_inv hcap_app rfl (feistelBucket_lt (bWhp fl.N) _ _)
      hcap_bkt ((keyQuotient_lt_two_pow_quotBitsWhp hv₀.N_le_U u₀).trans_le
        (Nat.pow_le_pow_right (by decide) hv₀.qBits_le))
      (hv₀.vBits_eq ▸ v₀.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two fl.V))).exists_eq
  simp only [hup, true_or, ↓reduceIte] at hsys₁
  obtain ⟨hbal₁, hM', _, _, hns1, hbc1, hbc_ne, -⟩ := hinv₀.bp_inv.2.1.stepAppend_spec.{0}
    (feistelBucket_lt (bWhp fl.N) _ _) hcap_bkt
  have hns1' : (bp₀.stepAppend b₀).1.nSide = 1 := hns1.trans (by simp only [BlockPoolState.empty])
  have htp0 : (bp₀.stepAppend b₀).1.toPhys b₀ 0 = 0 := Nat.lt_one_iff.mp (hns1' ▸
    hbal₁.core.toPhys_lt (hM' ▸ feistelBucket_lt (bWhp fl.N) _ _) (hbc1 ▸ Nat.succ_pos _))
  have hsp0 : slotIoPairAt fl.io s₁.mem 0 = (keyQuotient (bWhp fl.N) u₀.val, v₀.val) :=
    (congrArg (slotIoPairAt fl.io s₁.mem)
      ((congrArg ((bp₀.stepAppend b₀).1.toPhys b₀) (hbc₀ b₀)).trans htp0)).symm.trans hnew₁
  exact ⟨_, s₁, hbal₁, hM', hns1', hbc1.trans (congrArg (· + 1) (hbc₀ b₀)),
    fun b' hne => (hbc_ne b' hne).trans (hbc₀ b'), htp0, hwf₁, hfr₁, hr₁, hsys₁, hmod₁, hbmo₁, hsp0⟩

private theorem one_slot_append :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp₁ : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (s₁ : Memory.State) (u₀ : Fin fl.U) (v₀ : Fin fl.V),
      let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
      fl.Valid w s₁.frontier ∧ Memory.WellFormed w s₁ ∧ FastLayoutReady w fl s₁ ∧
      fl.sysL.StateInv bp₁ 0 s₁.mem ∧ b₀ < numBucketsWhp fl.N ∧
      bp₁.bktCount b₀ = 1 ∧ (∀ b' ≠ b₀, bp₁.bktCount b' = 0) ∧
      BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
        (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₁.mem ∧
      BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
        (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s₁.mem ∧
      PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) bp₁.nSide
        (fun p => (bp₁.ownerOf p).1) (slotIoPairAt fl.io s₁.mem)
        (Function.update (fun (_ : Fin fl.U) => (none : Option (Fin fl.V))) u₀ (some v₀)) ∧
      fastKeyAt fl bp₁ θ_bkt s₁.mem b₀ 0 = u₀.val ∧
      s₁.mem fl.metaBase = fl.N ∧ (∀ j, 1 ≤ j → j < 10 → s₁.mem (fl.metaBase + j) = 0) ∧
      (fl.trieL.toBufRt 0).MemRep emptyBufTrie s₁.mem ∧
      (fl.trieL.toBufRt 1).MemRep emptyBufTrie s₁.mem ∧
      (∀ b' < numBucketsWhp fl.N, ∀ slot < 16, 5 ≤ slot →
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₁.mem
          (16 * b' + slot) = 0) := by
  obtain ⟨w, fl, θ_bkt, θ_fp, s₀, hup, hv₀, hwf₀, hr₀, hinv₀, h32, h34, hm0⟩ :=
    FastEpochInv.exists_zero_witness
  let u₀ : Fin fl.U := ⟨0, (whpThreshold_pos fl.c).trans_le (hv₀.thresh_le.trans hv₀.N_le_U)⟩
  let v₀ : Fin fl.V := ⟨0, hv₀.V_pos⟩
  let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  obtain ⟨bp₁, s₁, hbal₁, hM', hns1, hbc1, hbc_ne, htp0, hwf₁, hfr₁, hr₁, hsys₁, hmod₁, hbmo₁,
    hsp0⟩ := one_slot_append_step hup hv₀ hwf₀ hr₀ hinv₀ u₀ v₀
  have hw_fl : 0 < fl.w := hv₀.w_eq ▸ hv₀.io_valid.hw
  have hbm36 : 36 ≤ offBktMeta fl.c fl.w fl.N ∧
      offBktMeta fl.c fl.w fl.N ≤ offBTreeMeta fl.c fl.w fl.N ∧
      offBTreeMeta fl.c fl.w fl.N ≤ offTrieChild fl.c fl.w fl.N 0 := by wram_omega
  have hmf : fl.metaBase + offEpochEnd fl.c fl.w fl.N ≤ s₀.frontier :=
    offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv₀.thresh_le ▸ hv₀.meta_frontier
  have hout₁ {a : ℕ} (ha : (fl.metaBase ≤ a ∧ a < fl.metaBase + 10) ∨
      (fl.metaBase + 32 ≤ a ∧ a < fl.metaBase + offBktMeta fl.c fl.w fl.N) ∨
      (fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ a ∧
        a < fl.metaBase + offPageDir fl.c fl.w fl.N)) : s₁.mem a = s₀.mem a :=
    hmod₁.2 a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> wram_omega) (fun hown => by
      rcases hown with hmp | hio
      · rcases hv₀.mp_footprint_bounds hmp with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · exact hv₀.disj_fast_io a (ha.imp (fun h => ⟨h.1, by omega⟩)
          (Or.elim · (fun h => ⟨h.1, by wram_omega⟩) (fun h => ⟨by omega, h.2⟩))) hio)
  have htr_fr (r k1 k2 : ℕ) (hr : r < 2) (hk1 : k1 = if r = 0 then 32 else 34)
      (hk2 : k2 = if r = 0 then 33 else 35) (hb : k1 = 32 ∧ k2 = 33 ∨ k1 = 34 ∧ k2 = 35)
      (h1 : s₀.mem (fl.metaBase + k1) = 1) : (fl.trieL.toBufRt r).MemRep emptyBufTrie s₁.mem :=
    toBufRt_memRep_empty (hfr₁.symm ▸ hv₀) hr
      (hk1 ▸ (hout₁ (.inr (.inl ⟨by omega, by omega⟩))).trans h1)
      (hk2 ▸ (hout₁ (.inr (.inl ⟨by omega, by omega⟩))).trans
        (hm0 _ (by omega) (by omega) (by omega) (by omega)))
      fun _ ha1 ha2 => (hout₁ (.inr (.inr ⟨by omega, ha2⟩))).trans
        (hm0 _ (by omega) (by omega) (by omega) (by omega))
  exact ⟨w, fl, bp₁, θ_bkt, θ_fp, s₁, u₀, v₀, hfr₁.symm ▸ hv₀, hwf₁, hr₁, hsys₁,
    feistelBucket_lt (bWhp fl.N) _ _, hbc1, hbc_ne,
    hinv₀.seed_bkt.congr_on hw_fl fun _ _ _ => hout₁ (.inr (.inl ⟨by wram_omega, by wram_omega⟩)),
    hinv₀.seed_fp.congr_on hw_fl fun _ _ _ => hout₁ (.inr (.inl ⟨by wram_omega, by wram_omega⟩)),
    hns1 ▸ hinv₀.refines.append_new v₀ rfl (congrArg Prod.fst ((congrArg bp₁.ownerOf
      htp0.symm).trans (hbal₁.core.ownerOf_toPhys (hM' ▸ feistelBucket_lt (bWhp fl.N) _ _)
      (hbc1 ▸ zero_lt_one)))) hsp0 (fun _ h => nomatch h) (fun _ h => nomatch h),
    (by
      dsimp only [fastKeyAt, BlockPoolSysLayout.bpPairAt, FastEpochLayout.sysL]
      rw [htp0, hsp0]
      exact feistelReconstruct_feistelBucket _ _ _),
    (hout₁ (.inl ⟨le_rfl, by omega⟩)).trans hinv₀.hdr_N,
    fun j hj1 hj2 => (hout₁ (.inl ⟨by omega, by omega⟩)).trans
      (hm0 _ (by omega) (by omega) (by omega) (by omega)),
    htr_fr 0 32 33 (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩) h32,
    htr_fr 1 34 35 (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩) h34,
    fun b' hb' sl hsl1 hsl2 => by
      have h := hbmo₁ b' hb' sl hsl2 hsl1
      dsimp only [FastEpochLayout.sysL, FastEpochLayout.mp, epochBpMetaLayout,
        BlockPoolLayout.rdBktMeta] at h
      exact h.trans (readPacked_eq_zero_of_zero_range (N := 16 * numBucketsWhp fl.N) hw_fl
        (by omega) fun _ ha1 _ => hm0 _ (by omega) (by omega) (by omega) (by omega))⟩

private theorem one_slot_insert :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp₁ : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
      (s₃ : Memory.State) (u₀ : Fin fl.U) (v₀ : Fin fl.V) (sl₁ : BTreeSlice),
      let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
      let hs := SuccinctWhp.sMaxWhp_pos fl.c fl.N
      fl.Valid w s₃.frontier ∧ Memory.WellFormed w s₃ ∧ FastLayoutReady w fl s₃ ∧
      fl.ParamTable s₃.mem ∧ fl.sysL.StateInv bp₁ 0 s₃.mem ∧
      b₀ < numBucketsWhp fl.N ∧ bp₁.bktCount b₀ = 1 ∧ (∀ b' ≠ b₀, bp₁.bktCount b' = 0) ∧
      BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
        (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s₃.mem ∧
      BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
        (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s₃.mem ∧
      PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) bp₁.nSide
        (fun p => (bp₁.ownerOf p).1) (slotIoPairAt fl.io s₃.mem)
        (Function.update (fun (_ : Fin fl.U) => (none : Option (Fin fl.V))) u₀ (some v₀)) ∧
      fastKeyAt fl bp₁ θ_bkt s₃.mem b₀ 0 = u₀.val ∧
      s₃.mem fl.metaBase = fl.N ∧ (∀ j, 1 ≤ j → j < 10 → s₃.mem (fl.metaBase + j) = 0) ∧
      (fl.trieL.toBufRt 0).MemRep emptyBufTrie s₃.mem ∧
      (fl.trieL.toBufRt 1).MemRep emptyBufTrie s₃.mem ∧
      (fl.btL.toSliceRef b₀ 0).MemRep fl.btL.nSlice sl₁ s₃.mem ∧
      ValidWhpSlice fl.N 1 sl₁ (Function.update (fun _ => none)
        (fpHash fl.c fl.U fl.N θ_fp ⟨0, hs⟩ u₀) (some 0)) ∧
      (∀ b' < numBucketsWhp fl.N,
        (extractFastMeta fl s₃.mem).bktSalt b' = 0 ∧ (extractFastMeta fl s₃.mem).curRole b' = 0 ∧
        (extractFastMeta fl s₃.mem).curIns b' = (if b' = b₀ then 1 else 0) ∧
        (extractFastMeta fl s₃.mem).shadowCode b' = 0 ∧
        (b' ≠ b₀ → (fl.btL.toSliceRef b' 0).MemRep fl.btL.nSlice zeroBTreeSlice s₃.mem)) := by
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₁, u₀, v₀, hv₁, hwf₁, hr₁, hsys₁, hb₀, hbc1, hbc_ne,
    hsb₁, hsf₁, href₁, hk₀, hN₁, hsc₁, htr0₁, htr1₁, hl0⟩ := one_slot_append
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hs_pos := SuccinctWhp.sMaxWhp_pos fl.c fl.N
  have hbt₁ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) :
      (fl.btL.toSliceRef b' 0).MemRep fl.btL.nSlice zeroBTreeSlice s₁.mem :=
    toSliceRef_memRep_zero
      (hl0 b' hb' 6 (by decide) (by decide)) (hl0 b' hb' 7 (by decide) (by decide))
  obtain ⟨_, s₂, -, -, -, hmod₂, hwf₂, hfr₂, hr₂, hrep₂, hv₂, hbt_o₂, hsl₂⟩ :=
    (fastBTreeInsertProg_framedTriple (args := ⟨fl.pBase, b₀, 0,
        fpHash fl.c fl.U fl.N θ_fp ⟨0, hs_pos⟩ u₀, 0⟩) hwf₁ hr₁ rfl hb₀ (Nat.zero_lt_succ 2)
      (Nat.zero_le _) (hbt₁ b₀ hb₀) (validWhpSlice_zero _ _ _)
      (fpHash_lt fl.c fl.U fl.N θ_fp ⟨0, hs_pos⟩ u₀) (Nat.two_pow_pos _)).exists_eq
  dsimp only at hrep₂ hv₂ hbt_o₂ hsl₂ hmod₂
  have hN_gt : 1 < fl.N :=
    lt_of_lt_of_le (by decide : 1 < 4) (four_le_of_whpThreshold_le hv₁.thresh_le)
  obtain ⟨_, s₃, -, -, -, hmod₃, hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ :=
    (writeBktLane_step (lane := 13) (val := 1) hr₂ hwf₂ hb₀ (Or.inr ⟨by decide, by decide⟩)
      hN_gt.le).exists_eq
  have hmod := (hmod₂.mono Set.subset_union_left).trans (hmod₃.mono Set.subset_union_right)
  have hS : ∀ a ∈ (fl.btL.toSliceRef b₀ 0).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg,
      TrySaltMemBound fl a := fun a ha => shadow_owned_mem_tryBound hv₁ ha
  have hsl : BktSlotsPres fl 5 s₁.mem s₃.mem := fun slot hs hm =>
    (hsl₃ slot hs (by omega)).trans (hsl₂ slot hs (by omega) (by omega))
  obtain ⟨hpt₃, hsys₃, hsb₃, hsf₃, href₃, hN₃, _, htr₃, hkey₃⟩ := shadow_frame_preserves
    hv₁ hS hmod hsl hr₁.2.1 hsys₁ hsb₁ hsf₁ href₁
  have hfm₂ := extractFastMeta_congr_bt (hfr₂.symm ▸ hr₂.1) (by decide) hmod₂ hsl₂
  have hfm_lanes (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) :
      (extractFastMeta fl s₃.mem).bktSalt b' = 0 ∧ (extractFastMeta fl s₃.mem).curRole b' = 0 ∧
      (extractFastMeta fl s₃.mem).curIns b' = (if b' = b₀ then 1 else 0) ∧
      (extractFastMeta fl s₃.mem).shadowCode b' = 0 ∧
      (b' ≠ b₀ → (fl.btL.toSliceRef b' 0).MemRep fl.btL.nSlice zeroBTreeSlice s₃.mem) := by
    rw [hfm₃, hfm₂]
    simp only [setBktLaneMeta, Nat.reduceEqDiff, ↓reduceIte, extractFastMeta]
    refine ⟨?_, ?_, ?_, ?_, fun hne =>
      hbt₃ b' hb' 0 (by decide) _ (hbt_o₂ b' hb' 0 (by decide) (Or.inl hne) _ (hbt₁ b' hb'))⟩
    · rw [ite_eq_left hb']
      exact hl0 b' hb' 5 (by decide) (by decide)
    · rw [ite_eq_left hb']
      exact hl0 b' hb' 12 (by decide) (by decide)
    · split_ifs with hbb
      · rw [hbb, Function.update_self]
      · rw [Function.update_of_ne hbb, ite_eq_left hb']
        exact hl0 b' hb' 13 (by decide) (by decide)
    · rw [ite_eq_left hb']
      exact hl0 b' hb' 15 (by decide) (by decide)
  exact ⟨w, fl, bp₁, θ_bkt, θ_fp, s₃, u₀, v₀, _, (hfr₃.trans hfr₂).symm ▸ hv₁, hwf₃, hr₃,
    hpt₃, hsys₃, hb₀, hbc1, hbc_ne, hsb₃, hsf₃, href₃,
    (hkey₃ b₀ hb₀ 0 (hbc1 ▸ zero_lt_one)).trans hk₀, hN₃.trans hN₁, fun j hj1 hj2 =>
    (hmod.2 _ (lt_of_lt_of_le (by omega) (meta_add_le_frontier hv₁ (by omega : 10 ≤ 36)).1)
      fun ha => by rcases shadow_owned_mem_bounds hv₁ ha with h | h <;> wram_omega).trans
      (hsc₁ j hj1 hj2),
    htr₃ 0 emptyBufTrie htr0₁, htr₃ 1 emptyBufTrie htr1₁,
    hbt₃ b₀ hb₀ 0 (by decide) _ hrep₂, hv₂, hfm_lanes⟩

private theorem one_slot_tiers {fl : FastEpochLayout} {bp₁ : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ}
    {u₀ : Fin fl.U} {sl₁ : BTreeSlice}
    (hb₀ : feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val < numBucketsWhp fl.N)
    (hbc1 : bp₁.bktCount (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val) = 1)
    (hbc_ne : ∀ b' ≠ feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val,
      bp₁.bktCount b' = 0)
    (hk₀ : fastKeyAt fl bp₁ θ_bkt mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val) 0 = u₀.val)
    (hsc₃ : ∀ j, 1 ≤ j → j < 10 → mem (fl.metaBase + j) = 0)
    (htr0 : (fl.trieL.toBufRt 0).MemRep emptyBufTrie mem)
    (htr1 : (fl.trieL.toBufRt 1).MemRep emptyBufTrie mem)
    (hrep_b0 : (fl.btL.toSliceRef
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val) 0).MemRep
      fl.btL.nSlice sl₁ mem)
    (hv_b0 : ValidWhpSlice fl.N 1 sl₁ (Function.update (fun _ => none)
      (fpHash fl.c fl.U fl.N θ_fp ⟨0, SuccinctWhp.sMaxWhp_pos fl.c fl.N⟩ u₀) (some 0)))
    (hfm_lanes : ∀ b' < numBucketsWhp fl.N,
      (extractFastMeta fl mem).bktSalt b' = 0 ∧ (extractFastMeta fl mem).curRole b' = 0 ∧
      (extractFastMeta fl mem).curIns b' =
        (if b' = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val then 1 else 0) ∧
      (extractFastMeta fl mem).shadowCode b' = 0 ∧
      (b' ≠ feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val →
        (fl.btL.toSliceRef b' 0).MemRep fl.btL.nSlice zeroBTreeSlice mem)) :
    FastEpochTiersInv 0 fl bp₁ θ_bkt θ_fp mem
      (fun b' hb' => (hfm_lanes b' hb').1.symm ▸ SuccinctWhp.sMaxWhp_pos fl.c fl.N) := by
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hs_pos := SuccinctWhp.sMaxWhp_pos fl.c fl.N
  set fp₀ := fpHash fl.c fl.U fl.N θ_fp ⟨0, hs_pos⟩ u₀
  have hcr0 : (extractFastMeta fl mem).curBufRole = 0 := hsc₃ 3 (by decide) (by decide)
  have hq_half : 0 < qEpochWhp fl.N / 2 :=
    Nat.div_pos ((by decide : 2 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left (two_le_slabScale fl.N) 18))
      (by decide)
  have hfp_eq : fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl mem).bktSalt b₀, (hfm_lanes b₀ hb₀).1.symm ▸ hs_pos⟩ u₀ = fp₀ :=
    congrArg (fun x => fpHash fl.c fl.U fl.N θ_fp x u₀) (Fin.ext (hfm_lanes b₀ hb₀).1)
  refine ⟨emptyBufTrie, emptyBufTrie, fun _ => none, fun _ => none,
    fun b' => if b' = b₀ then Function.update (fun _ => none) fp₀ (some 0) else fun _ => none,
    { cur_tier := ⟨hcr0.symm ▸ htr0, validBufTrie_empty _ _, fun _ _ _ h => by cases h⟩
      cur_item_le := Nat.zero_le _
      cur_node_le := Nat.le_add_right 1 _
      old_mem_rep := by simpa only [hcr0, Nat.sub_zero] using htr1
      old_half := by
        simp only [extractFastMeta, hsc₃ 4 (by decide) (by decide),
          hsc₃ 5 (by decide) (by decide), hq_half, ↓reduceIte]
        exact ⟨validBufTrie_empty _ _, Nat.zero_le _, Nat.le_add_right 1 _, Nat.zero_le _,
          fun _ h => absurd h (by simp only [emptyBufTrie]; omega), fun _ _ _ h => by cases h⟩
      bt_tier := fun b' hb' => by
        by_cases hbb : b' = b₀
        · subst hbb
          refine ⟨⟨sl₁, (hfm_lanes b₀ hb₀).2.1.symm ▸ hrep_b0, by
            simp only [(hfm_lanes b₀ hb₀).2.2.1, ↓reduceIte]
            exact hv_b0⟩, fun fp' loc' h => ?_⟩
          rw [ite_eq_left rfl] at h
          by_cases hfp : fp' = fp₀
          · subst hfp
            rw [Function.update_self, Option.some.injEq] at h
            subst h
            exact ⟨hbc1 ▸ zero_lt_one, u₀, hfp_eq, hk₀,
              (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
          · rw [Function.update_of_ne hfp] at h
            cases h
        · refine ⟨⟨zeroBTreeSlice, (hfm_lanes b' hb').2.1.symm ▸
              (hfm_lanes b' hb').2.2.2.2 hbb, by
            simp only [(hfm_lanes b' hb').2.2.1, hbb, ↓reduceIte]
            exact validWhpSlice_zero _ _ _⟩,
            fun _ _ h => nomatch (congrFun (ite_eq_right hbb) _).symm.trans h⟩
      complete := fun b' _ loc' hloc' => by
        by_cases hbb : b' = b₀
        · subst hbb
          rcases Nat.lt_one_iff.mp (hbc1 ▸ hloc') with rfl
          exact ⟨u₀, hk₀,
            Or.inr (Or.inr (by rw [ite_eq_left rfl, hfp_eq, Function.update_self]))⟩
        · exact absurd (hbc_ne b' hbb ▸ hloc') (Nat.not_lt_zero _)
      shadow := fun b' hb' hnz => absurd (hfm_lanes b' hb').2.2.2.1 hnz
      try_le := (show (extractFastMeta fl mem).tryAct = 0 from
        hsc₃ 6 (by decide) (by decide)).symm ▸ Nat.zero_le _
      try_inv := fun h1 =>
        (Nat.one_ne_zero (h1.symm.trans (hsc₃ 6 (by decide) (by decide)))).elim }⟩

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
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₃, u₀, v₀, sl₁, hv₃, hwf₃, hr₃, hpt₃, hsys₃, hb₀, hbc1,
    hbc_ne, hsb₃, hsf₃, href₃, hk₀, hN₃, hsc₃, htr0, htr1, hrep_b0, hv_b0, hfm_lanes⟩ :=
    one_slot_insert
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have h4L : 4 ≤ 4 * slabScale fl.N ^ 12 := Nat.le_mul_of_pos_right 4
    (Nat.pow_pos (Nat.zero_lt_two.trans_le (two_le_slabScale fl.N)))
  refine ⟨w, fl, bp₁, θ_bkt, θ_fp, s₃, u₀, v₀, hv₃, hwf₃, hr₃,
    { param_table := hpt₃, hdr_N := hN₃, mode_zero := hsc₃ 1 (by decide) (by decide)
      seed_bkt := hsb₃, seed_fp := hsf₃, bp_inv := hsys₃, refines := href₃
      bkt_le_capMax := fun b' _ => if hbb : b' = b₀
        then hbb ▸ hbc1 ▸ Nat.le_trans (by decide : 1 ≤ 4) h4L
        else (hbc_ne b' hbb).symm ▸ Nat.zero_le _
      role_lt := lt_of_eq_of_lt (hsc₃ 3 (by decide) (by decide)) (by decide)
      subStep_lt := lt_of_eq_of_lt (hsc₃ 4 (by decide) (by decide))
        (Nat.pow_pos (Nat.zero_lt_two.trans_le (two_le_slabScale fl.N)))
      bkt_meta_bounds := fun b' hb' =>
        { bktSalt_lt := (hfm_lanes b' hb').1.symm ▸ SuccinctWhp.sMaxWhp_pos fl.c fl.N
          curRole_lt := (hfm_lanes b' hb').2.1.symm ▸ by decide
          curIns_le := by
            rw [(hfm_lanes b' hb').2.2.1]
            split_ifs
            · exact Nat.le_trans (by decide) (h4L.trans (Nat.mul_le_mul_right _ (by decide)))
            · exact Nat.zero_le _
          idle_curIns_lt := fun _ _ => by
            rw [(hfm_lanes b' hb').2.2.1]
            split_ifs <;> omega }
      tiers := one_slot_tiers hb₀ hbc1 hbc_ne hk₀ hsc₃ htr0 htr1 hrep_b0 hv_b0 hfm_lanes },
    hb₀, hbc1, hsc₃ 4 (by decide) (by decide), hsc₃ 6 (by decide) (by decide),
    (hfm_lanes b₀ hb₀).2.2.2.1⟩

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
