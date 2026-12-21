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
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

attribute [local irreducible] ValidProg

private theorem bindReadFastStep {α : Type} {c U V w n_max base C₁ C₂ : ℕ}
    {θ : SeedWhp c U n_max} {fs' : FastState} {s : Memory.State}
    {p : Memory.Prog α} {k : α → Memory.Prog Unit} {x : α}
    (hp : (Memory.spec 0).clientState s p = s ∧ (Memory.spec 0).clientResult s p = x ∧
      memoryCost p s = C₁ ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p)
    (hk : memoryCost (k x) s ≤ C₂ ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s (k x) ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s (k x))) :
    memoryCost (p >>= k) s ≤ C₁ + C₂ ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s (p >>= k) ∧
    FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s (p >>= k)) := by
  have hro := bind_of_readOnly hp.1 hp.2.1 hp.2.2.2 Unit (k := k)
  rw [hro.1, hro.2.2.1, hro.2.2.2, hp.2.2.1]
  exact ⟨Nat.add_le_add_left hk.1 C₁, hk.2.1, hk.2.2⟩

/-! ### Stage 1 helpers -/

/-- Finish Stage 1 (`dirtyCount = 0` → Stage 3, else → Stage 2 on `dirtyBuckets 0`). -/
@[irreducible] private def stage1FinishGenProg : WhpCoreParams × ℕ → Memory.Prog Unit
  | (cp, base) => do
    let dc ← readHdrProg (base, hdrDirtyCount)
    if dc = 0 then tickToStage3Prog base
    else
      let b0 ← readDirtyBucketGenProg ((cp, base), 0)
      let rIdx0 ← readRebSliceIdxGenProg ((cp, base), b0)
      resetBTreeSliceGenProg ((cp, base), rIdx0)
      writeHdrProg ((base, hdrRebStage), 2)
      writeHdrProg ((base, hdrDirtyIdx), 0)
      resetRebScanHdrsProg (base, 0)

private theorem realizes_stage1FinishGen :
    Realizes .exact stage1FinishGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (cp, base) s =>
        ∃ (c U V w₀ n_max : ℕ) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          (0 < fs.dirtyCount → fs.dirtyBuckets 0 < numBucketsWhp n_max ∧
            fs.rebSliceIdx (fs.dirtyBuckets 0) < 3 * numBucketsWhp n_max))
      (fun _ _ => 0) := by
  unfold stage1FinishGenProg
  realize [realizes_readHdr, realizes_tickToStage3, realizes_readDirtyBucketGen,
    realizes_readRebSliceIdxGen, realizes_resetBTreeSliceGen, realizes_writeHdr,
    realizes_resetRebScanHdrs] cases ⟨cp, base⟩
  all_goals (
    obtain ⟨c, U, V, _, n_max, fs, henv, rfl, hrep, hpos_fn⟩ := h
    obtain ⟨rfl, hth, -⟩ := henv.2.2
    first
    | exact henv.2.1
    | exact henv.two_le_w
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | exact henv.fits_largeSpace.of_le (Nat.add_le_add_left (headerWords_le_largeSpaceWhp ..) _)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (have hdc := readHdrProg_large_spec c U V w n_max (base := base)
         (hdrOff := hdrDirtyCount) (s := s) (by decide)
       simp only [hdc.1, hdc.2.1, hrep.header.dirtyCount,
         wp_large_qEpoch hth, wp_large_M hth] at *
       have hpos : 0 < fs.dirtyCount := by omega
       obtain ⟨hb0, hr0⟩ := hpos_fn hpos
       have hd := readDirtyBucketGenProg_spec henv hpos hrep (s := s)
       simp only [hd.1, hd.2.1, (readRebSliceIdxGenProg_spec henv hb0 hrep (s := s)).2.1] at *
       first | exact hpos.trans_le hrep.header.dirtyCount_le | exact hb0 | exact hr0))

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
  have hdc := readHdrProg_large_spec c U V w n_max (base := base)
    (hdrOff := hdrDirtyCount) (s := s) (by decide)
  rw [hrep.header.dirtyCount] at hdc
  unfold stage1FinishGenProg epochTickStage1Finish
  refine bindReadFastStep (C₂ := 20) hdc ?_
  by_cases hdc0 : fs.dirtyCount = 0
  · rw [ite_eq_left hdc0, ite_eq_left hdc0]
    have h := tickToStage3Prog_fastStep henv hseed hrep (s := s)
    exact ⟨h.1.trans (by decide), h.2⟩
  · have hpos : 0 < fs.dirtyCount := Nat.pos_of_ne_zero hdc0
    obtain ⟨hb0, hr0⟩ := hpos_fn hpos
    rw [ite_eq_right hdc0, ite_eq_right hdc0]
    refine bindReadFastStep (C₂ := 18) (readDirtyBucketGenProg_spec henv hpos hrep (s := s)) <|
      bindReadFastStep (C₂ := 14) (readRebSliceIdxGenProg_spec henv hb0 hrep (s := s)) ?_
    have hrs := resetBTreeSliceGenProg_fastStep henv hr0 hseed hrep (s := s)
    have hw1 := writeHdrStep henv (by decide) (henv.fits_const (by decide))
      (by simp [hdrRebStage]) hrs.2.2.2.1 hrs.2.2.2.2.1 (hdrOff := hdrRebStage) (val := 2)
    exact seqUnitProg_fastStep (c₁ := 8) (c₂ := 6) ⟨hrs.1.le, hrs.2⟩ <|
      seqUnitProg_fastStep hw1 <| writeHdrZero_then (hdrOff := hdrDirtyIdx) henv (by decide)
        hw1.2.2.2.1 hw1.2.2.2.2.1 fun s₃ hsd₃ hrp₃ =>
          resetRebScanHdrsProg_fastStep henv (Nat.two_pow_pos w) hsd₃ hrp₃ (cand := 0) (s := s₃)

/-- Stage 1 `some (b, _)` helper: queue bucket `b` if `rebQueued b = 0` (`d = ((cp, base), b)`). -/
@[irreducible] private def stage1QueueBucketProg : (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), b) => do
    let rq ← readBktFieldGenProg (((cp, base), b), 9)
    if rq = 0 then
      writeBktFieldGenProg ((((cp, base), b), 9), 1)
      pushDirtyBucketGenProg ((cp, base), b)
    else pure ()

private theorem realizes_stage1QueueBucket :
    Realizes .exact stage1QueueBucketProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((cp, base), b) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧ FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧ fs.dirtyCount < qEpochWhp n_max)
      (fun _ _ => 0) := by
  unfold stage1QueueBucketProg
  realize [realizes_readBktFieldGen, realizes_writeBktFieldGen, realizes_pushDirtyBucketGen]
    cases ⟨⟨cp, base⟩, b⟩
  all_goals (
    obtain ⟨c, U, V, _, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hdc_lt⟩ := h
    obtain ⟨rfl, hth, -⟩ := henv.2.2
    have h9 := readBktFieldGenProg_spec henv hb (by decide : 9 < 10) hrep (s := s)
    have hw9 := writeBktFieldGenProg_fastStep henv hb (by decide : 9 < 10)
      (by have := henv.numBuckets_le_n_max; omega : 1 ≤ n_max) hseed hrep (s := s)
    simp only [h9.1, wp_large_M hth, wp_large_qEpoch hth] at *
    first | exact henv.fits_const (by decide) | exact ⟨c, U, V, w, n_max, henv, rfl⟩ | exact hb
          | simpa only [hw9.2.2.2.2.1.header.dirtyCount, setBktField] using hdc_lt)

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
  have h9 := readBktFieldGenProg_spec henv hb (by decide : 9 < 10) hrep (s := s)
  simp only [getBktField] at h9
  unfold stage1QueueBucketProg
  refine bindReadFastStep (C₂ := 10) h9 ?_
  by_cases hrq0 : fs.rebQueued b = 0
  · rw [ite_eq_left hrq0, ite_eq_left hrq0]
    have hw := writeBktFieldGenProg_fastStep henv hb (by decide : 9 < 10)
      (by have := henv.numBuckets_le_n_max; omega : 1 ≤ n_max) hseed hrep (s := s)
    simp only [setBktField] at hw
    have hpd := pushDirtyBucketGenProg_fastStep
      (fs := { fs with rebQueued := Function.update fs.rebQueued b 1 })
      henv hdc_lt hb hw.2.2.2.1 hw.2.2.2.2.1
    exact seqUnitProg_fastStep (c₁ := 4) (c₂ := 6) ⟨hw.1.le, hw.2⟩ ⟨hpd.1.le, hpd.2⟩
  · rw [ite_eq_right hrq0, ite_eq_right hrq0]
    exact ⟨(memoryCost_pure () s).le.trans (by decide), validProg_pure (),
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
  have hbo := hc.bufOld_valid
  simp only [hs1, Nat.reduceLeDiff, ↓reduceIte] at hbo
  obtain ⟨hia_o, _, oldMap, hv_o, hrel_o⟩ := hbo
  simp only [ValidEpochStagePreTick, hs1, Nat.one_ne_zero, ↓reduceIte] at hpre
  obtain ⟨hsc_le, hdc_le_sc, hd_bnds, _⟩ := hpre
  have := two_mul_rIndepWhp_lt_qEpochWhp hth
  have := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  exact ⟨by rcases hc.curEp_or with h | h <;> simp [FastState.oldEp, h], by omega, hsc_le, by omega,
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
      rcases eq_or_ne fs.dirtyCount 0 with hdc0 | hdc0 <;>
        simp [hdc0, Ne.symm, hb₀, fun h => (hpos_init (Nat.pos_of_ne_zero h)).1]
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
  unfold epochTickStage1GenProg
  realize [realizes_readOldEp, realizes_readBufAllocs, realizes_readHdr, realizes_bufCheckSlotGen,
    realizes_stage1QueueBucket, realizes_writeHdr, realizes_stage1FinishGen] cases ⟨cp, base⟩
  all_goals (
    obtain ⟨c, U, V, _, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hcore, hpre, hs1⟩ := h
    obtain rfl := henv.2.2.1
    first
    | exact henv.2.1
    | exact henv.two_le_w
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | exact henv.fits_largeSpace.of_le (Nat.add_le_add_left (headerWords_le_largeSpaceWhp ..) _)
    | (obtain ⟨hold_or, hia_lt, hsc_le, hdc_lt_q, hpos_init, oldMap, hv_o, hrel_o⟩ :=
         stage1_unpack_pre henv.2.2.2.1 hcore hpre hs1
       have hr := stageCursorReads_spec henv hcore.curEp_or hold_or hrep (s := s)
       obtain ⟨hcs_st, hcs_res, _, _⟩ :=
         bufCheckSlotGenProg_spec henv hold_or (hrep.buf_rep hold_or) hv_o
           (id := fs.stageCursor) (s := s)
       simp only [hr.ro_st, hr.ro_res, hr.ra_st, hr.ra_res, hr.sc_st, hr.sc_res, hcs_st] at *
       first
       | exact henv.fits_of_le_n_max (by omega)
       | exact ⟨c, U, V, w, n_max, fs, henv, rfl, hrep, hpos_init⟩
       | exact ⟨c, U, V, w, n_max, fs.buf fs.oldEp, oldMap, henv, rfl,
           hold_or, hrep.buf_rep hold_or, hv_o⟩
       | exact ⟨c, U, V, w, n_max, _, henv, rfl,
           (writeHdrStep henv (by decide) (henv.fits_of_le_n_max (by omega))
             (by simp [hdrStageCursor]) hseed hrep (hdrOff := hdrStageCursor)
             (val := fs.stageCursor + 1) (s := s)).2.2.2.2.1, hpos_init⟩
       | (rcases hchk : bufCheckSlot (fs.buf fs.oldEp) fs.stageCursor with _ | ⟨b₀, loc₀⟩ <;>
            simp only [hchk] at hcs_res
          · simp [hcs_res] at *
          · simp only [hcs_res, slotCheckBucket] at *
            obtain ⟨_, k, _, _, hmk⟩ := hv_o.checkSlot_some hchk
            have hb₀ := hrel_o k b₀ loc₀ hmk
            first
            | exact ⟨c, U, V, w, n_max, θ, fs, henv, rfl, hseed, hrep, hb₀, hdc_lt_q⟩
            | (obtain ⟨_, _, hqb_step⟩ :=
                 stage1QueueBucketProg_fastStep henv hb₀ hdc_lt_q hseed hrep (s := s)
               exact ⟨c, U, V, w, n_max, _, henv, rfl,
                 (writeHdrStep henv (by decide) (henv.fits_of_le_n_max (by omega))
                   (by simp [hdrStageCursor]) hqb_step.2.1 hqb_step.2.2.1
                   (hdrOff := hdrStageCursor) (val := fs.stageCursor + 1)).2.2.2.2.1,
                 by simpa [updateFastHdr, hdrStageCursor, FastState.rebSliceIdx,
                     FastState.rebRole] using
                   stage1_dirtyZero_bounds_after_queue hcore hb₀ hpos_init rfl⟩))))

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
  have hw := writeHdrStep (fs := fsMid) henv (by decide) hcur1_fit
    (by simp [hdrStageCursor]) hseed hrep (hdrOff := hdrStageCursor)
    (val := fs.stageCursor + 1) (s := s)
  dsimp only
  by_cases hdone : (fs.buf fs.oldEp).itemAlloc ≤ fs.stageCursor + 1
  · rw [ite_eq_left hdone, ite_eq_left hdone]
    exact seqUnitProg_fastStep (c₁ := 1) (c₂ := 21) hw
      (stage1FinishGenProg_fastStep henv hpos_fn hw.2.2.2.1 hw.2.2.2.2.1)
  · rw [ite_eq_right hdone, ite_eq_right hdone]
    exact seqUnitProg_fastStep (c₁ := 1) (c₂ := 21) hw
      ⟨(memoryCost_pure () _).le.trans (by decide), validProg_pure (),
        FastStateStep.refl hw.2.2.2.1 hw.2.2.2.2.1⟩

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
  unfold epochTickStage1GenProg
  refine stageSlotCheckDispatch_fastStep henv hc.curEp_or hv_o hrep ?_ ?_ ?_
  · intro ⟨b₀, loc₀⟩ hlt hchk
    obtain ⟨_, k, _, _, hmk⟩ := hv_o.checkSlot_some hchk
    have hb₀ := hrel_o k b₀ loc₀ hmk
    have hqb := stage1QueueBucketProg_fastStep henv hb₀ hdc_lt_q hseed hrep (s := s)
    have hbf := stage1BumpAndFinish_fastStep (fs := fs) henv (henv.fits_of_le_n_max (by omega))
      (stage1_dirtyZero_bounds_after_queue hc hb₀ hpos_init rfl) hqb.2.2.2.1 hqb.2.2.2.2.1
    rw [epochTickStage1, ite_eq_left hlt, hchk]
    exact ⟨_, _, _, by simp [slotCheckBucket], hqb.2.1, hqb.2.2, hbf.2.1,
      by simpa only [apply_ite fun f : FastState =>
        { f with stageCursor := fs.stageCursor + 1 }] using hbf.2.2,
      (Nat.add_le_add_right (Nat.add_le_add hqb.1 hbf.1) 16).trans (by decide)⟩
  · intro hlt hchk
    have hbf := stage1BumpAndFinish_fastStep (fs := fs) (fsMid := fs) henv
      (henv.fits_of_le_n_max (by omega)) hpos_init hseed hrep (s := s)
    rw [epochTickStage1, ite_eq_left hlt, hchk]
    simpa [zero_ne_one] using ⟨hbf.1.trans (by decide), hbf.2.1, hbf.2.2⟩
  · intro hge
    have hfn := stage1FinishGenProg_fastStep (fs := fs) henv hpos_init hseed hrep (s := s)
    rw [epochTickStage1, ite_eq_right hge]
    exact ⟨(Nat.add_le_add_right hfn.1 4).trans (by decide), hfn.2.1, hfn.2.2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

end
