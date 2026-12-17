/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Common
import CslibFrontier.Tactic.ValidProg

/-!
# Stage 1 of `epochTick`

Implements and verifies `epochTickStage1GenProg`, which scans `buf oldEp` to collect unique dirty
buckets (`rebQueued`, `dirtyBuckets`, `dirtyCount`) and then enters either Stage 2 (if nonempty)
or Stage 3 (if empty).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

attribute [local simp] clientResult_pure_whp clientState_pure_whp
attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite

/-! ### Symbolic register wiring for `Realizes` (avoids unrolling `WhpCoreParams`) -/

section Wire
variable {ε δ γ α β : Type} [WordEncoding ε] [WordEncoding δ] [WordEncoding γ]
  [WordEncoding α] [WordEncoding β]

private abbrev R0 (p : δ → Memory.Prog α) (safe : ℕ → δ → Memory.State → Prop) : Prop :=
  Realizes .exact p WordEncoding.encode WordEncoding.encode safe (fun _ _ => 0)

end Wire

/-! ### Stage 1 helpers -/

/-- Enter Stage 2 on `dirtyBuckets 0` (`d = (cp, base)`). -/
@[irreducible] private def stage1EnterStage2Prog : WhpCoreParams × ℕ → Memory.Prog Unit
  | (cp, base) => do
    let b0 ← readDirtyBucketGenProg ((cp, base), 0)
    let rIdx0 ← readRebSliceIdxGenProg ((cp, base), b0)
    resetBTreeSliceGenProg ((cp, base), rIdx0)
    writeHdrProg ((base, hdrRebStage), 2)
    writeHdrProg ((base, hdrDirtyIdx), 0)
    resetRebScanHdrsProg (base, 0)

private theorem realizes_stage1EnterStage2 :
    R0 stage1EnterStage2Prog (fun w (cp, base) s =>
      ∃ (c U V w₀ n_max : ℕ) (fs : FastState),
        WhpLargeEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max ∧
        FastMemRep base c U V w₀ n_max fs s.mem ∧ 0 < fs.dirtyCount ∧
        fs.dirtyBuckets 0 < numBucketsWhp n_max ∧
        fs.rebSliceIdx (fs.dirtyBuckets 0) < 3 * numBucketsWhp n_max) := by
  let wBase3 : Wire (fun p : (((WhpCoreParams × ℕ) × ℕ) × ℕ) × Unit => p.1.1.1.2) :=
    Wire.snd.comp ((Wire.fst.comp Wire.fst).comp Wire.fst)
  let hTail := (realizes_writeHdr_const wBase3 hdrRebStage 2).bind₀
    ((realizes_writeHdr_const (wBase3.comp Wire.fst) hdrDirtyIdx 0).bind₀
      (((wBase3.comp Wire.fst).comp Wire.fst).appConst 0 realizes_resetRebScanHdrs))
  have hFull := (Wire.id.appConst 0 realizes_readDirtyBucketGen).bind₀
    (((Wire.fst.prod Wire.snd).realizes realizes_readRebSliceIdxGen).bind₀
      ((((Wire.fst.comp Wire.fst).prod Wire.snd).realizes realizes_resetBTreeSliceGen).bind₀ hTail))
  clear wBase3 hTail
  refine (hFull.congr fun ⟨_, _⟩ => by
    unfold stage1EnterStage2Prog
    rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨cp, base⟩ s _ _ ⟨c, U, V, w₀, n_max, fs, henv, rfl, hrep, hdc0, hb0, hr0⟩
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  obtain ⟨hd_st, hd_res, _, _⟩ := readDirtyBucketGenProg_spec henv hdc0 hrep (s := s)
  obtain ⟨_, hr_res, _, _⟩ := readRebSliceIdxGenProg_spec henv hb0 hrep (s := s)
  refine ⟨⟨henv.fits_const (by decide), ⟨c, U, V, w, n_max, henv, rfl⟩,
    wp_large_qEpoch hth ▸ hdc0.trans_le hrep.header.dirtyCount_le⟩, ?_⟩
  dsimp only
  rw [hd_st, hd_res]
  refine ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, wp_large_M hth ▸ hb0⟩, ?_⟩
  rw [hr_res]
  exact ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, wp_large_M hth ▸ hr0⟩,
    ⟨henv.fits_const (by decide), henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩,
    ⟨henv.fits_const (by decide), henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩,
    henv.fits_const (by decide), henv.2.1, henv.fits_largeSpace.of_le (by omega)⟩

private theorem stage1EnterStage2Prog_fastStep {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hdc0 : 0 < fs.dirtyCount)
    (hb0 : fs.dirtyBuckets 0 < numBucketsWhp n_max)
    (hr0 : fs.rebSliceIdx (fs.dirtyBuckets 0) < 3 * numBucketsWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage1EnterStage2Prog (mkWhpCoreParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    let b0 := fs.dirtyBuckets 0
    let rIdx0 := fs.rebSliceIdx b0
    memoryCost prog s ≤ 20 ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        rebStage := 2, dirtyIdx := 0, rebCandSalt := 0, rebScanCursor := 0,
        rebInsCount := 0, rebCollision := 0,
        slices := Function.update fs.slices rIdx0 (resetBTreeSlice (fs.slices rIdx0)) } s s' := by
  set cp := mkWhpCoreParams c U V w n_max
  set b0 := fs.dirtyBuckets 0
  set rIdx0 := fs.rebSliceIdx b0
  obtain ⟨hd_st, hd_res, hd_mc, hd_vp⟩ := readDirtyBucketGenProg_spec henv hdc0 hrep (s := s)
  obtain ⟨hr_st, hr_res, hr_mc, hr_vp⟩ := readRebSliceIdxGenProg_spec henv hb0 hrep (s := s)
  obtain ⟨hrs_mc, hrs_vp, hrs_step⟩ :=
    resetBTreeSliceGenProg_fastStep henv hr0 hseed hrep (s := s)
  set s1 := (Memory.spec 0).clientState s (resetBTreeSliceGenProg ((cp, base), rIdx0))
  set fs1 : FastState :=
    { fs with slices := Function.update fs.slices rIdx0 (resetBTreeSlice (fs.slices rIdx0)) }
  have hw1 := writeHdrStep (fs := fs1) henv (by dsimp [hdrRebStage]; decide)
    (henv.fits_const (by decide)) (fun h => by dsimp [hdrRebStage] at h; omega)
    hrs_step.2.1 hrs_step.2.2.1 (hdrOff := hdrRebStage) (val := 2) (s := s1)
  have htail := seqUnitProg_fastStep hw1
    (writeHdrZero_then (hdrOff := hdrDirtyIdx) henv (by dsimp [hdrDirtyIdx]; decide)
      hw1.2.2.2.1 hw1.2.2.2.2.1
      fun s₃ hsd₃ hrp₃ =>
        resetRebScanHdrsProg_fastStep henv (Nat.two_pow_pos w) hsd₃ hrp₃ (cand := 0) (s := s₃))
  have hseq := seqUnitProg_fastStep (c₁ := 8) (c₂ := 6) ⟨le_of_eq hrs_mc, hrs_vp, hrs_step⟩ htail
  dsimp only
  unfold stage1EnterStage2Prog
  dsimp only
  rw [clientState_bind, hd_st, hd_res, clientState_bind, hr_st, hr_res]
  refine ⟨?_, ?_, hseq.2.2⟩
  · have hmc := hseq.1
    simp only [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind] at hmc
    dsimp only [s1, cp, b0, rIdx0] at hmc ⊢
    prog_cost [cp, b0, rIdx0, hd_st, hd_res, hd_mc, hr_st, hr_res, hr_mc]
  · rw [(bind_of_readOnly hd_st hd_res hd_vp _ _).2.2.2,
      (bind_of_readOnly hr_st hr_res hr_vp _ _).2.2.2]
    exact hseq.2.1

/-- Finish Stage 1 (`dirtyCount = 0` → Stage 3, else → Stage 2 on `dirtyBuckets 0`). -/
@[irreducible] private def stage1FinishGenProg : WhpCoreParams × ℕ → Memory.Prog Unit
  | (cp, base) => do
    let dc ← readHdrProg (base, hdrDirtyCount)
    if dc = 0 then tickToStage3Prog base else stage1EnterStage2Prog (cp, base)

private theorem realizes_stage1FinishGen :
    R0 stage1FinishGenProg (fun w (cp, base) s =>
      ∃ (c U V w₀ n_max : ℕ) (fs : FastState),
        WhpLargeEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max ∧
        FastMemRep base c U V w₀ n_max fs s.mem ∧
        (0 < fs.dirtyCount → fs.dirtyBuckets 0 < numBucketsWhp n_max ∧
          fs.rebSliceIdx (fs.dirtyBuckets 0) < 3 * numBucketsWhp n_max)) := by
  have hFull := ((Wire.snd (α := WhpCoreParams)).appConst hdrDirtyCount realizes_readHdr).bind₀
    (Wire.branchEqConst Wire.snd 0
      ((Wire.snd.comp (Wire.fst (β := ℕ))).realizes realizes_tickToStage3)
      ((Wire.fst (α := WhpCoreParams × ℕ) (β := ℕ)).realizes realizes_stage1EnterStage2))
  refine (hFull.congr fun ⟨_, _⟩ => by
    unfold stage1FinishGenProg
    rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨cp, base⟩ s _ _ ⟨c, U, V, w₀, n_max, fs, henv, rfl, hrep, hpos_fn⟩
  obtain rfl := henv.2.2.1
  have hh := fastMemHdrs hrep
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  obtain ⟨hdc_st, hdc_res, _, _⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrDirtyCount) (s := s) (by decide)
  rw [hh.dirtyCount] at hdc_res
  refine ⟨⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩,
    henv.fits_const (by decide), ?_⟩
  dsimp only
  rw [hdc_st, hdc_res]
  split_ifs with hdc0
  · exact ⟨henv.two_le_w, henv.fits_largeSpace.of_le (by omega)⟩
  · have hpos : 0 < fs.dirtyCount := Nat.pos_of_ne_zero hdc0
    obtain ⟨hb0, hr0⟩ := hpos_fn hpos
    exact ⟨c, U, V, w, n_max, fs, henv, rfl, hrep, hpos, hb0, hr0⟩

private theorem stage1FinishGenProg_fastStep {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hpos_fn : 0 < fs.dirtyCount → fs.dirtyBuckets 0 < numBucketsWhp n_max ∧
      fs.rebSliceIdx (fs.dirtyBuckets 0) < 3 * numBucketsWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage1FinishGenProg (mkWhpCoreParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 21 ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ (epochTickStage1Finish fs) s s' := by
  have hh := fastMemHdrs hrep
  set cp := mkWhpCoreParams c U V w n_max
  obtain ⟨hdc_st, hdc_res, hdc_mc, hdc_vp⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrDirtyCount) (s := s) (by decide)
  rw [hh.dirtyCount] at hdc_res
  unfold stage1FinishGenProg; dsimp only [epochTickStage1Finish]
  by_cases hdc0 : fs.dirtyCount = 0
  · obtain ⟨ht3_mc, ht3_vp, ht3_step⟩ := tickToStage3Prog_fastStep henv hseed hrep (s := s)
    rw [ite_eq_left hdc0, clientState_bind, hdc_st, hdc_res, ite_eq_left hdc0]
    refine ⟨by prog_cost [hdc_st, hdc_res, hdc_mc, ite_eq_left hdc0],
      validProg_bind hdc_vp (by rwa [hdc_st, hdc_res, ite_eq_left hdc0]), ht3_step⟩
  · obtain ⟨hb0, hr0⟩ := hpos_fn (Nat.pos_of_ne_zero hdc0)
    obtain ⟨he2_mc, he2_vp, he2_step⟩ :=
      stage1EnterStage2Prog_fastStep henv (Nat.pos_of_ne_zero hdc0) hb0 hr0 hseed hrep (s := s)
    rw [ite_eq_right hdc0, clientState_bind, hdc_st, hdc_res, ite_eq_right hdc0]
    refine ⟨?_, validProg_bind hdc_vp (by rwa [hdc_st, hdc_res, ite_eq_right hdc0]), he2_step⟩
    dsimp only [cp] at he2_mc ⊢
    prog_cost [hdc_st, hdc_res, hdc_mc, ite_eq_right hdc0]

/-- Stage 1 `some (b, _)` helper: queue bucket `b` if `rebQueued b = 0` (`d = ((cp, base), b)`). -/
@[irreducible] private def stage1QueueBucketProg : (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), b) => do
    let rq ← readBktFieldGenProg (((cp, base), b), 9)
    if rq = 0 then
      writeBktFieldGenProg ((((cp, base), b), 9), 1)
      pushDirtyBucketGenProg ((cp, base), b)
    else pure ()

private theorem realizes_stage1QueueBucket :
    R0 stage1QueueBucketProg (fun w ((cp, base), b) s =>
      ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
        WhpLargeEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max ∧
        SeedWhpMemRep base c U w₀ n_max θ s.mem ∧ FastMemRep base c U V w₀ n_max fs s.mem ∧
        b < numBucketsWhp n_max ∧ fs.dirtyCount < qEpochWhp n_max) := by
  have hFull := (Wire.id.appConst 9 realizes_readBktFieldGen).bind₀
    (Wire.branchEqConst Wire.snd 0
      ((Wire.fst.appConst 9 (Wire.id.appConst 1 realizes_writeBktFieldGen)).bind₀
        ((Wire.fst.comp (Wire.fst (β := Unit))).realizes realizes_pushDirtyBucketGen))
      Wire.pureUnit)
  refine (hFull.congr fun ⟨⟨_, _⟩, _⟩ => by
    unfold stage1QueueBucketProg
    rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨⟨cp, base⟩, b⟩ s _ _ ⟨c, U, V, w₀, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hdc_lt⟩
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have h1_n : 1 ≤ n_max := by
    have := henv.numBuckets_le_n_max
    omega
  obtain ⟨h9_st, _, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 9 < 10) hrep (s := s)
  obtain ⟨_, _, hw9_step⟩ := writeBktFieldGenProg_fastStep henv hb (by decide : 9 < 10)
    h1_n hseed hrep (s := s)
  have hh1 := fastMemHdrs hw9_step.2.2.1
  refine ⟨⟨henv.fits_const (by decide), ⟨c, U, V, w, n_max, henv, rfl⟩,
    wp_large_M hth ▸ hb, by simp⟩, henv.fits_const (by decide), ?_⟩
  dsimp only
  rw [h9_st]
  split_ifs
  exact ⟨⟨henv.fits_const (by decide), henv.fits_const (by decide),
    ⟨c, U, V, w, n_max, henv, rfl⟩, wp_large_M hth ▸ hb, by simp⟩,
    ⟨c, U, V, w, n_max, henv, rfl⟩,
    by simpa only [wp_large_qEpoch hth, hh1.dirtyCount, setBktField] using hdc_lt⟩

private theorem stage1QueueBucketProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hb : b < numBucketsWhp n_max)
    (hdc_lt : fs.dirtyCount < qEpochWhp n_max) (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage1QueueBucketProg ((mkWhpCoreParams c U V w n_max, base), b)
    let s' := (Memory.spec 0).clientState s prog
    let fs' := if fs.rebQueued b = 0 then
      { fs with
        rebQueued := Function.update fs.rebQueued b 1
        dirtyBuckets := Function.update fs.dirtyBuckets fs.dirtyCount b
        dirtyCount := fs.dirtyCount + 1 } else fs
    memoryCost prog s ≤ 12 ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fs' s s' := by
  set cp := mkWhpCoreParams c U V w n_max
  obtain ⟨h9_st, h9_res, h9_mc, h9_vp⟩ :=
    readBktFieldGenProg_spec henv hb (by decide : 9 < 10) hrep (s := s)
  simp only [getBktField] at h9_res
  dsimp only; unfold stage1QueueBucketProg; dsimp only
  by_cases hrq0 : fs.rebQueued b = 0
  · rw [ite_eq_left hrq0]
    obtain ⟨hw_mc, hw_vp, hw_step⟩ := writeBktFieldGenProg_fastStep henv hb (by decide : 9 < 10)
      (by have := henv.numBuckets_le_n_max; omega : 1 ≤ n_max) hseed hrep (s := s)
    simp only [setBktField] at hw_step
    set s1 := (Memory.spec 0).clientState s (writeBktFieldGenProg ((((cp, base), b), 9), 1))
    set fs1 : FastState := { fs with rebQueued := Function.update fs.rebQueued b 1 }
    obtain ⟨hpd_mc, hpd_vp, hpd_step⟩ :=
      pushDirtyBucketGenProg_fastStep (fs := fs1) henv hdc_lt hb hw_step.2.1 hw_step.2.2.1 (s := s1)
    rw [clientState_bind, h9_st, h9_res, ite_eq_left hrq0, clientState_bind]
    refine ⟨?_, ?_, hw_step.trans hpd_step⟩
    · dsimp only [s1, cp] at hw_mc hpd_mc ⊢
      prog_cost [cp, h9_st, h9_res, h9_mc, ite_eq_left hrq0]
    · dsimp only [cp]; dsimp only [s1] at hpd_vp
      valid_prog [h9_vp, hw_vp, hpd_vp] with [h9_st, h9_res, ite_eq_left hrq0]
  · rw [ite_eq_right hrq0, clientState_bind, h9_st, h9_res, ite_eq_right hrq0]
    refine ⟨by prog_cost [cp, h9_st, h9_res, h9_mc, ite_eq_right hrq0],
      by dsimp only [cp]; valid_prog [h9_vp] with [h9_st, h9_res, ite_eq_right hrq0],
      FastStateStep.refl hseed hrep⟩

/-- Execute Stage 1 of `epochTick` (`d = (cp, base)`). -/
@[irreducible] def epochTickStage1GenProg : WhpCoreParams × ℕ → Memory.Prog Unit
  | (cp, base) => do
    let oldEp ← readOldEpProg base
    let allocs ← readBufAllocsProg (base, oldEp)
    let sc ← readHdrProg (base, hdrStageCursor)
    if sc < allocs.2 then
      let cs ← bufCheckSlotGenProg (((cp, base), oldEp), sc)
      if cs.1 = 1 then
        stage1QueueBucketProg ((cp, base), slotCheckBucket cs)
        writeHdrProg ((base, hdrStageCursor), sc + 1)
        if allocs.2 ≤ sc + 1 then stage1FinishGenProg (cp, base) else pure ()
      else
        writeHdrProg ((base, hdrStageCursor), sc + 1)
        if allocs.2 ≤ sc + 1 then stage1FinishGenProg (cp, base) else pure ()
    else stage1FinishGenProg (cp, base)

private theorem stage1_unpack_pre {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hth : whpThreshold c ≤ n_max)
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hpre : ValidEpochStagePreTick c U n_max θ fs) (hs1 : fs.rebStage = 1) :
    (fs.oldEp = 0 ∨ fs.oldEp = 1) ∧ (fs.buf fs.oldEp).itemAlloc < n_max ∧
    fs.stageCursor ≤ (fs.buf fs.oldEp).itemAlloc ∧ fs.dirtyCount < qEpochWhp n_max ∧
    (0 < fs.dirtyCount → fs.dirtyBuckets 0 < numBucketsWhp n_max ∧
      fs.rebSliceIdx (fs.dirtyBuckets 0) < 3 * numBucketsWhp n_max) ∧
    ∃ oldMap, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap ∧
      ∀ k b loc, oldMap k = some (b, loc) → b < numBucketsWhp n_max := by
  have hold_or : fs.oldEp = 0 ∨ fs.oldEp = 1 := by
    rcases hc.curEp_or with h | h <;> simp [FastState.oldEp, h]
  have hbo := hc.bufOld_valid
  simp only [hs1, Nat.reduceLeDiff, ↓reduceIte] at hbo
  obtain ⟨hia_o, _, oldMap, hv_o, hrel_o⟩ := hbo
  simp only [ValidEpochStagePreTick, hs1, Nat.one_ne_zero, ↓reduceIte] at hpre
  obtain ⟨hsc_le, hdc_le_sc, hd_bnds, _⟩ := hpre
  have hrc_lt := two_mul_rIndepWhp_lt_qEpochWhp hth
  have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  exact ⟨hold_or, by omega, hsc_le, by omega,
    fun hpos => ⟨(hd_bnds 0 hpos).1, rebSliceIdx_lt_of_core hc (hd_bnds 0 hpos).1⟩,
    oldMap, hv_o, fun k b loc hmk => ((hrel_o.2 k b loc).mp hmk).1⟩

private theorem stage1_dirtyZero_bounds_after_queue {c U V n_max b₀ : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) (hb₀ : b₀ < numBucketsWhp n_max)
    (hpos_init : 0 < fs.dirtyCount → fs.dirtyBuckets 0 < numBucketsWhp n_max ∧
      fs.rebSliceIdx (fs.dirtyBuckets 0) < 3 * numBucketsWhp n_max)
    {fs_q : FastState}
    (hfs_q : fs_q = if fs.rebQueued b₀ = 0 then
      { fs with
        rebQueued := Function.update fs.rebQueued b₀ 1
        dirtyBuckets := Function.update fs.dirtyBuckets fs.dirtyCount b₀
        dirtyCount := fs.dirtyCount + 1 } else fs) :
    0 < fs_q.dirtyCount → fs_q.dirtyBuckets 0 < numBucketsWhp n_max ∧
      fs_q.rebSliceIdx (fs_q.dirtyBuckets 0) < 3 * numBucketsWhp n_max := by
  subst hfs_q
  split_ifs with hrq0
  · intro _
    have hb_z : Function.update fs.dirtyBuckets fs.dirtyCount b₀ 0 < numBucketsWhp n_max := by
      rcases eq_or_ne fs.dirtyCount 0 with hdc0 | hdc0
      · simpa only [hdc0, Function.update_self] using hb₀
      · simpa only [Function.update_of_ne (Ne.symm hdc0)] using
          (hpos_init (Nat.pos_of_ne_zero hdc0)).1
    exact ⟨hb_z, rebSliceIdx_lt_of_core hc hb_z⟩
  · exact hpos_init

/-- `Realizes .exact` certificate for `epochTickStage1GenProg`. -/
theorem realizes_epochTickStage1Gen :
    Realizes .exact epochTickStage1GenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (cp, base) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          CoreFastInv c U V n_max θ fs dict ∧
          ValidEpochStagePreTick c U n_max θ fs ∧
          fs.rebStage = 1)
      (fun _ _ => 0) := by
  let D := WhpCoreParams × ℕ
  let D3 := ((D × ℕ) × (ℕ × ℕ)) × ℕ
  let wD3 : Wire (fun p : D3 => p.1.1.1) := (Wire.fst.comp Wire.fst).comp Wire.fst
  let wOldEp3 : Wire (fun p : D3 => p.1.1.2) := Wire.snd.comp (Wire.fst.comp Wire.fst)
  let wIa3 : Wire (fun p : D3 => p.1.2.2) := Wire.snd.comp (Wire.snd.comp Wire.fst)
  let wSc3 : Wire (fun p : D3 => p.2) := Wire.snd
  let mkBump {ε : Type} [WordEncoding ε] {dFn : ε → D} {iaFn scFn : ε → ℕ}
      (wD : Wire dFn) (wIa : Wire iaFn) (wSc : Wire scFn) :
      R0 (fun e => do
          writeHdrProg (((dFn e).2, hdrStageCursor), scFn e + 1)
          if iaFn e ≤ scFn e + 1 then stage1FinishGenProg (dFn e) else pure ())
        (fun w e s =>
          Fits w (scFn e + 1) ∧ Fits w hdrStageCursor ∧ Fits w ((dFn e).2 + hdrStageCursor) ∧
          (iaFn e ≤ scFn e + 1 → ∃ (c U V w₀ n_max : ℕ) (fs : FastState),
            WhpLargeEnv c U V w₀ n_max w (dFn e).2 ∧ (dFn e).1 = mkWhpCoreParams c U V w₀ n_max ∧
            FastMemRep (dFn e).2 c U V w₀ n_max fs
              ((Memory.spec 0).clientState s
                (writeHdrProg (((dFn e).2, hdrStageCursor), scFn e + 1))).mem ∧
            (0 < fs.dirtyCount → fs.dirtyBuckets 0 < numBucketsWhp n_max ∧
              fs.rebSliceIdx (fs.dirtyBuckets 0) < 3 * numBucketsWhp n_max))) :=
    ((wSc.addConst 1).bind₀
      ((realizes_writeHdr_val (Wire.snd.comp (wD.comp Wire.fst)) hdrStageCursor Wire.snd).bind₀
        ((Wire.branchLt (Wire.snd.comp (Wire.fst (β := Unit)))
          ((wIa.comp Wire.fst).comp (Wire.fst (β := Unit)))
          Wire.pureUnit
          (((wD.comp Wire.fst).comp Wire.fst).realizes realizes_stage1FinishGen)).congr
          (p' := fun e : (ε × ℕ) × Unit =>
            if iaFn e.1.1 ≤ e.1.2 then stage1FinishGenProg (dFn e.1.1) else pure ())
          fun _ => by simp only [← Nat.not_lt, ite_not]))).consequence
      (fun _ _ _ _ _ ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, ⟨h2, h3⟩, by
          split_ifs with h
          exact h4 (Nat.not_lt.mp h)⟩)
      (fun _ _ => le_rfl)
  let hBumpPos := mkBump ((wD3.comp (Wire.fst (β := ℕ × (ℕ × ℕ)))).comp (Wire.fst (β := Unit)))
    ((wIa3.comp Wire.fst).comp Wire.fst) ((wSc3.comp Wire.fst).comp Wire.fst)
  let hBumpNeg := mkBump (wD3.comp (Wire.fst (β := ℕ × (ℕ × ℕ)))) (wIa3.comp Wire.fst)
    (wSc3.comp Wire.fst)
  let hPos := (((wD3.comp (Wire.fst (β := ℕ × (ℕ × ℕ)))).prod
      (Wire.fst.comp (Wire.snd.comp Wire.snd))).realizes realizes_stage1QueueBucket).bind₀ hBumpPos
  let hSlot := (((wD3.prod wOldEp3).prod wSc3).realizes realizes_bufCheckSlotGen).bind₀
    (Wire.branchEqConst (Wire.fst.comp Wire.snd) 1 hPos hBumpNeg)
  let hBody3 := Wire.branchLt wSc3 wIa3 hSlot (wD3.realizes realizes_stage1FinishGen)
  have hFull := ((Wire.snd (α := WhpCoreParams)).realizes realizes_readOldEp).bind₀
    ((((Wire.snd.comp (Wire.fst (β := ℕ))).prod Wire.snd).realizes realizes_readBufAllocs).bind₀
      (((Wire.snd.comp (Wire.fst.comp (Wire.fst (β := ℕ × ℕ)))).appConst hdrStageCursor
          realizes_readHdr).bind₀ hBody3))
  refine (hFull.congr fun ⟨_, _⟩ => by
    unfold epochTickStage1GenProg
    rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨cp, base⟩ s _ _ ⟨c, U, V, w₀, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hcore,
    hpre, hs1⟩
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  obtain ⟨hold_or, hia_lt, hsc_le, hdc_lt_q, hpos_init, oldMap, hv_o, hrel_o⟩ :=
    stage1_unpack_pre hth hcore hpre hs1
  have hr := stageCursorReads_spec henv hcore.curEp_or hold_or hrep (s := s)
  obtain ⟨hcs_st, hcs_res, _, _⟩ := bufCheckSlotGenProg_spec henv hold_or (hrep.buf_rep hold_or)
    hv_o (id := fs.stageCursor) (s := s)
  refine ⟨⟨henv.two_le_w, henv.fits_hdr_addr (by decide)⟩, ?_⟩
  simp only [hr.ro_st, hr.ro_res]
  refine ⟨⟨henv.2.1, henv.fits_largeSpace.of_le (by omega)⟩, ?_⟩
  rw [hr.ra_st, hr.ra_res]
  refine ⟨⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩, ?_⟩
  simp only [hr.sc_st, hr.sc_res]
  by_cases hlt : fs.stageCursor < (fs.buf fs.oldEp).itemAlloc
  · rw [ite_eq_left hlt]
    refine ⟨⟨c, U, V, w, n_max, fs.buf fs.oldEp, oldMap, henv, rfl, hold_or,
      hrep.buf_rep hold_or, hv_o⟩, henv.fits_const (by decide), ?_⟩
    rw [hcs_st]
    rcases hchk : bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor with _ | ⟨b₀, loc₀⟩
    · rw [hchk] at hcs_res
      rw [hcs_res, ite_eq_right Nat.zero_ne_one]
      refine ⟨henv.fits_of_le_n_max (by omega), henv.fits_const (by decide),
        henv.fits_hdr_addr (by decide), fun _ => ?_⟩
      have hw := writeHdrStep (fs := fs) henv (by decide)
        (henv.fits_of_le_n_max (by omega)) (by simp [hdrStageCursor])
        hseed hrep (hdrOff := hdrStageCursor) (val := fs.stageCursor + 1) (s := s)
      exact ⟨c, U, V, w, n_max, { fs with stageCursor := fs.stageCursor + 1 },
        henv, rfl, hw.2.2.2.2.1, hpos_init⟩
    · rw [hchk] at hcs_res
      obtain ⟨_, k, _, _, hmk⟩ := hv_o.checkSlot_some hchk
      have hb₀ : b₀ < numBucketsWhp n_max := hrel_o k b₀ loc₀ hmk
      rw [hcs_res, ite_eq_left rfl]
      obtain ⟨_, _, hqb_step⟩ :=
        stage1QueueBucketProg_fastStep henv hb₀ hdc_lt_q hseed hrep (s := s)
      refine ⟨⟨c, U, V, w, n_max, θ, fs, henv, rfl, hseed, hrep, hb₀, hdc_lt_q⟩,
        henv.fits_of_le_n_max (by omega), henv.fits_const (by decide),
        henv.fits_hdr_addr (by decide), fun _ => ?_⟩
      have hw := writeHdrStep henv (by simp [hdrStageCursor])
        (henv.fits_of_le_n_max (by omega)) (by simp [hdrStageCursor])
        hqb_step.2.1 hqb_step.2.2.1 (hdrOff := hdrStageCursor) (val := fs.stageCursor + 1)
      exact ⟨c, U, V, w, n_max, _, henv, rfl, hw.2.2.2.2.1,
        by simpa [updateFastHdr, hdrStageCursor, FastState.rebSliceIdx, FastState.rebRole] using
          stage1_dirtyZero_bounds_after_queue hcore hb₀ hpos_init rfl⟩
  · rw [ite_eq_right hlt]
    exact ⟨c, U, V, w, n_max, fs, henv, rfl, hrep, hpos_init⟩

private theorem stage1BumpAndFinish_fastStep {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs fsMid : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hcur1_fit : Fits w (fs.stageCursor + 1))
    (hpos_fn : 0 < fsMid.dirtyCount → fsMid.dirtyBuckets 0 < numBucketsWhp n_max ∧
      fsMid.rebSliceIdx (fsMid.dirtyBuckets 0) < 3 * numBucketsWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fsMid s.mem) :
    let cp := mkWhpCoreParams c U V w n_max
    let ia := (fs.buf fs.oldEp).itemAlloc
    let nextCur := fs.stageCursor + 1
    let prog := writeHdrProg ((base, hdrStageCursor), nextCur) >>= fun _ =>
      if ia ≤ nextCur then stage1FinishGenProg (cp, base) else pure ()
    let fsW : FastState := { fsMid with stageCursor := nextCur }
    let fsOut := if ia ≤ nextCur then epochTickStage1Finish fsW else fsW
    memoryCost prog s ≤ 22 ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fsOut s ((Memory.spec 0).clientState s prog) := by
  have hw := writeHdrStep (fs := fsMid) henv (by dsimp [hdrStageCursor]; decide) hcur1_fit
    (fun h6 => by dsimp [hdrStageCursor] at h6; omega) hseed hrep
    (hdrOff := hdrStageCursor) (val := fs.stageCursor + 1) (s := s)
  set sW := (Memory.spec 0).clientState s
    (writeHdrProg ((base, hdrStageCursor), fs.stageCursor + 1))
  set fsW : FastState := { fsMid with stageCursor := fs.stageCursor + 1 }
  dsimp only
  by_cases hdone : (fs.buf fs.oldEp).itemAlloc ≤ fs.stageCursor + 1
  · rw [ite_eq_left hdone, ite_eq_left hdone]
    obtain ⟨hfn_mc, hfn_vp, hfn_step⟩ :=
      stage1FinishGenProg_fastStep (fs := fsW) henv hpos_fn hw.2.2.2.1 hw.2.2.2.2.1 (s := sW)
    exact seqUnitProg_fastStep (c₁ := 1) (c₂ := 21) hw ⟨hfn_mc, hfn_vp, hfn_step⟩
  · rw [ite_eq_right hdone, ite_eq_right hdone]
    refine ⟨by have := hw.1; prog_cost, validProg_bind hw.2.1 (validProg_pure _), ?_⟩
    rw [clientState_bind, clientState_pure_whp]
    exact hw.2.2

/-- `FastStateStep` specification for `epochTickStage1GenProg`. -/
theorem epochTickStage1GenProg_fastStep {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hpre : ValidEpochStagePreTick c U n_max θ fs)
    (hs1 : fs.rebStage = 1)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := epochTickStage1GenProg (mkWhpCoreParams c U V w n_max, base)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 52 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ (epochTickStage1 fs) s s' := by
  obtain ⟨_, hia_lt, _, hdc_lt_q, hpos_init, oldMap, hv_o, hrel_o⟩ :=
    stage1_unpack_pre henv.2.2.2.1 hc hpre hs1
  unfold epochTickStage1GenProg; dsimp only
  refine stageSlotCheckDispatch_fastStep henv hc.curEp_or hv_o hrep ?_ ?_ ?_
  · intro ⟨b₀, loc₀⟩ hlt hchk
    obtain ⟨_, k, _, _, hmk⟩ := hv_o.checkSlot_some hchk
    have hb₀ : b₀ < numBucketsWhp n_max := hrel_o k b₀ loc₀ hmk
    obtain ⟨hqb_mc, hqb_vp, hqb_step⟩ :=
      stage1QueueBucketProg_fastStep henv hb₀ hdc_lt_q hseed hrep (s := s)
    have hbf := stage1BumpAndFinish_fastStep (fs := fs) henv (henv.fits_of_le_n_max (by omega))
      (stage1_dirtyZero_bounds_after_queue hc hb₀ hpos_init rfl) hqb_step.2.1 hqb_step.2.2.1
    rw [epochTickStage1, ite_eq_left hlt, hchk]
    exact ⟨_, _, _, by simp [slotCheckBucket], hqb_vp, hqb_step, hbf.2.1,
      by simpa only [apply_ite fun f : FastState =>
        { f with stageCursor := fs.stageCursor + 1 }] using hbf.2.2,
      by have := hbf.1; omega⟩
  · intro hlt hchk
    have hbf := stage1BumpAndFinish_fastStep (fs := fs) (fsMid := fs) henv
      (henv.fits_of_le_n_max (by omega)) hpos_init hseed hrep (s := s)
    rw [epochTickStage1, ite_eq_left hlt, hchk]
    simpa [zero_ne_one] using ⟨by have := hbf.1; omega, hbf.2.1, hbf.2.2⟩
  · intro hge
    obtain ⟨hfn_mc, hfn_vp, hfn_step⟩ :=
      stage1FinishGenProg_fastStep (fs := fs) henv hpos_init hseed hrep (s := s)
    rw [epochTickStage1, ite_eq_right hge]
    exact ⟨by omega, hfn_vp, hfn_step⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

end
