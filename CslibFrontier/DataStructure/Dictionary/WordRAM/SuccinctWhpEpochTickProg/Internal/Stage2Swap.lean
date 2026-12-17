/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Common
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Stage 2 Post-Scan Collision Recovery and Bucket-Role Swap

Implements and verifies `stage2PostScanGenProg` (handling collision salt-increment reset vs
completed-bucket live/rebuild role swap, slice reset, and transition to the next dirty bucket or
Stage 3).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite

attribute [local simp] clientResult_pure_whp clientState_pure_whp

private theorem readHdr_large_spec {c U V w n_max base hdrOff val : ℕ} {s : Memory.State}
    (_henv : WhpLargeEnv c U V w n_max w base)
    (hoff : hdrOff < 32) (hval : s.mem (base + hdrOff) = val) :
    let prog := readHdrProg (base, hdrOff)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = val ∧
    memoryCost prog s = 1 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have h := readHdrProg_spec (w := w) (F := base + largeSpaceWhp c U V w n_max) (base := base)
    (hdrOff := hdrOff) (by dsimp only [largeSpaceWhp]; omega) (s := s)
  exact ⟨h.1, h.2.1.trans hval, h.2.2⟩

/-- Stage 2 collision recovery: reset `rebSlice[b]` and advance `rebCandSalt := cand + 1`
(`d = ((cp, base), b)`). -/
@[irreducible] private def stage2CollisionResetProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), b) => do
    let rIdx ← readRebSliceIdxGenProg ((cp, base), b)
    resetBTreeSliceGenProg ((cp, base), rIdx)
    let cand ← readHdrProg (base, hdrRebCandSalt)
    let cand1 ← pure (cand + 1)
    resetRebScanHdrsProg (base, cand1)

private theorem realizes_stage2CollisionReset :
    Realizes .exact stage2CollisionResetProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((cp, base), b) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          fs.rebSliceIdx b < 3 * numBucketsWhp n_max ∧
          fs.rebCandSalt < sMaxWhp c n_max)
      (fun _ _ => 0) := by
  unfold stage2CollisionResetProg
  realize [realizes_readRebSliceIdxGen, realizes_resetBTreeSliceGen, realizes_readHdr,
    realizes_resetRebScanHdrs]
  all_goals (
    rcases d with ⟨⟨cp, base⟩, b⟩
    dsimp only at *
    obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hrIdx, hcand_lt⟩ := h
    rcases henv.2.2 with ⟨rfl, hth, -⟩
    first
    | exact henv.2.1
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by
        dsimp [hdrRebCandSalt]
        omega)
    | exact henv.fits_largeSpace.of_le (by
        have := headerWords_le_largeSpaceWhp c U V w n_max
        omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (rw [wp_large_M hth]
       exact hb)
    | (obtain ⟨hrs_st, hrs_res, _, _⟩ := readRebSliceIdxGenProg_spec henv hb hrep (s := s)
       simp only [hrs_st, hrs_res] at *
       first
       | (rw [wp_large_M hth]
          exact hrIdx)
       | (obtain ⟨_, _, hrb_step⟩ := resetBTreeSliceGenProg_fastStep henv hrIdx hseed hrep (s := s)
          obtain ⟨hcd_st, hcd_res, _, _⟩ :=
            readHdr_large_spec henv (by decide) (fastMemHdrs hrb_step.2.2.1).rebCandSalt
          dsimp only at hcd_res
          simp only [hcd_st, hcd_res] at *
          have hrc_lt := two_mul_rIndepWhp_lt_qEpochWhp hth
          have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
          exact henv.fits_of_le_n_max (by omega)))
  )

private theorem stage2CollisionResetProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hrIdx : fs.rebSliceIdx b < 3 * numBucketsWhp n_max)
    (hcand_lt : fs.rebCandSalt < sMaxWhp c n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage2CollisionResetProg ((mkWhpCoreParams c U V w n_max, base), b)
    let s' := (Memory.spec 0).clientState s prog
    let rIdx := fs.rebSliceIdx b
    memoryCost prog s ≤ 20 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        rebCandSalt := fs.rebCandSalt + 1
        rebScanCursor := 0
        rebInsCount := 0
        rebCollision := 0
        slices := Function.update fs.slices rIdx (resetBTreeSlice (fs.slices rIdx)) } s s' := by
  have hth := henv.2.2.2.1
  have hrc_lt := two_mul_rIndepWhp_lt_qEpochWhp hth
  have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  obtain ⟨hrs_st, hrs_res, hrs_mc, hrs_vp⟩ := readRebSliceIdxGenProg_spec henv hb hrep (s := s)
  obtain ⟨hrb_mc, hrb_vp, hrb_step⟩ :=
    resetBTreeSliceGenProg_fastStep henv hrIdx hseed hrep (s := s)
  obtain ⟨hcd_st, hcd_res, hcd_mc, hcd_vp⟩ :=
    readHdr_large_spec henv (by decide) (fastMemHdrs hrb_step.2.2.1).rebCandSalt
  dsimp only at hcd_res
  obtain ⟨hzh_mc, hzh_vp, hzh_step⟩ := resetRebScanHdrsProg_fastStep henv
    (henv.fits_of_le_n_max (by omega)) hrb_step.2.1 hrb_step.2.2.1 (cand := fs.rebCandSalt + 1)
  unfold stage2CollisionResetProg
  simp only [pure_bind]
  refine ⟨by prog_cost [hrs_st, hrs_res, hrs_mc, hrb_mc, hcd_st, hcd_res, hcd_mc],
    by valid_prog [hrs_vp, hrb_vp, hcd_vp, hzh_vp] with [hrs_st, hrs_res, hcd_st, hcd_res], ?_⟩
  rw [clientState_bind, hrs_st, hrs_res, clientState_bind, clientState_bind, hcd_st, hcd_res]
  exact hrb_step.trans hzh_step

/-- Stage 2 bucket-swap scalar metadata updates (`d = ((cp, base), b)`), returning `omRole`. -/
@[irreducible] private def stage2SwapScalarsProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, base), b) => do
    let ro ← readRebAndOmRoleGenProg ((cp, base), b)
    let f2 ← pure 2
    writeBktFieldGenProg ((((cp, base), b), f2), ro.1)
    let f1 ← pure 1
    let f3 ← pure 3
    let cand ← readHdrProg (base, hdrRebCandSalt)
    let ins ← readHdrProg (base, hdrRebInsCount)
    writeBktFieldGenProg ((((cp, base), b), f1), cand)
    writeBktFieldGenProg ((((cp, base), b), f3), ins)
    let z0 ← pure 0
    let z1 ← pure 1
    let f8 ← pure 8
    let bm ← mkBktMetaRtProg (cp, base)
    setOvermarsActRtProg ((bm, b), z0)
    writeBktFieldGenProg ((((cp, base), b), f8), z1)
    pure ro.2

private theorem realizes_stage2SwapScalars :
    Realizes .exact stage2SwapScalarsProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cp, base), b) _ => WhpLargeEnvGen w cp base ∧ b < wpM cp)
      (fun _ _ => 0) := by
  unfold stage2SwapScalarsProg
  realize [realizes_readRebAndOmRoleGen, realizes_writeBktFieldGen, realizes_readHdr,
    realizes_mkBktMetaRt, realizes_setOvermarsActRt]
  all_goals (
    first
    | decide
    | exact h.1
    | exact h.2
    | (rcases d with ⟨⟨cp, base⟩, b⟩
       dsimp only at *
       obtain ⟨⟨c, U, V, w₀, n_max, henv, rfl⟩, hb⟩ := h
       rcases henv.2.2 with ⟨rfl, hth, -⟩
       first
       | exact henv.fits_const (by decide)
       | exact henv.fits_hdr_addr (by
           dsimp [hdrRebCandSalt, hdrRebInsCount]
           omega)
       | (rw [wp_large_M hth] at hb
          exact ⟨c, U, V, w, n_max, base, henv,
            (mkBktMetaRtProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
              (base := base) hth _).2.1, hb⟩))
  )

private theorem stage2SwapScalarsProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hrv : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b)
    (hcand_le : fs.rebCandSalt ≤ n_max)
    (hins_le : fs.rebInsCount ≤ n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage2SwapScalarsProg ((mkWhpCoreParams c U V w n_max, base), b)
    let s' := (Memory.spec 0).clientState s prog
    (Memory.spec 0).clientResult s prog = fs.overmarsRole b ∧
    memoryCost prog s ≤ 40 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        liveRole := Function.update fs.liveRole b (fs.rebRole b)
        bktSalt := Function.update fs.bktSalt b fs.rebCandSalt
        liveInsCount := Function.update fs.liveInsCount b fs.rebInsCount
        overmarsActive := Function.update fs.overmarsActive b 0
        overmarsCursor := Function.update fs.overmarsCursor b 0
        overmarsInsCount := Function.update fs.overmarsInsCount b 0
        rebDoneFlag := Function.update fs.rebDoneFlag b 1 } s s' := by
  have hth := henv.2.2.2.1
  have h3_le : 3 ≤ n_max :=
    (by decide : 3 ≤ 1024).trans ((large_bounds_lt_n_max hth).1.trans henv.numBuckets_le_n_max)
  obtain ⟨hro_st, hro_res, hro_mc, hro_vp⟩ := readRebAndOmRoleGenProg_spec henv hb hrep (s := s)
  rw [ite_eq_left ⟨by omega, by omega⟩] at hro_res
  obtain ⟨hw2_mc, hw2_vp, hw2_step⟩ :=
    writeBktFieldGenProg_fastStep henv hb (by decide : 2 < 10)
      (by dsimp [FastState.rebRole]; omega) hseed hrep (val := fs.rebRole b) (s := s)
  simp only [setBktField] at hw2_step
  have hh := fastMemHdrs hw2_step.2.2.1
  obtain ⟨hcd_st, hcd_res, hcd_mc, hcd_vp⟩ := readHdr_large_spec henv (by decide) hh.rebCandSalt
  obtain ⟨hin_st, hin_res, hin_mc, hin_vp⟩ := readHdr_large_spec henv (by decide) hh.rebInsCount
  obtain ⟨hw1_mc, hw1_vp, hw1_step⟩ := writeBktFieldGenProg_fastStep henv hb (by decide : 1 < 10)
    hcand_le hw2_step.2.1 hw2_step.2.2.1 (val := fs.rebCandSalt)
  simp only [setBktField] at hw1_step
  obtain ⟨hw3_mc, hw3_vp, hw3_step⟩ := writeBktFieldGenProg_fastStep henv hb (by decide : 3 < 10)
    hins_le hw1_step.2.1 hw1_step.2.2.1 (val := fs.rebInsCount)
  simp only [setBktField] at hw3_step
  obtain ⟨hmb_st, hmb_res, hmb_mc, hmb_vp⟩ :=
    mkBktMetaRtProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max) (base := base) hth _
  obtain ⟨hsa_mc, hsa_vp, hsa_step⟩ :=
    setOvermarsActRtProg_fastStep henv hb (Nat.zero_le _) hw3_step.2.1 hw3_step.2.2.1 (actVal := 0)
  obtain ⟨hw8_mc, hw8_vp, hw8_step⟩ := writeBktFieldGenProg_fastStep henv hb (by decide : 8 < 10)
    (by omega : 1 ≤ n_max) hsa_step.2.1 hsa_step.2.2.1 (val := 1)
  simp only [setBktField] at hw8_step
  unfold stage2SwapScalarsProg
  simp only [pure_bind]
  refine ⟨by simp only [clientResult_bind, hro_st, hro_res, hcd_st, hcd_res, hin_st, hin_res,
      clientResult_pure_whp],
    by prog_cost [hro_st, hro_res, hro_mc, hw2_mc, hcd_st, hcd_res, hcd_mc, hin_st, hin_res,
      hin_mc, hw1_mc, hw3_mc, hmb_st, hmb_res, hmb_mc, hsa_mc, hw8_mc],
    by valid_prog [hro_vp, hw2_vp, hcd_vp, hin_vp, hw1_vp, hw3_vp, hmb_vp, hsa_vp, hw8_vp] with
      [hro_st, hro_res, hcd_st, hcd_res, hin_st, hin_res, hmb_st, hmb_res], ?_⟩
  rw [clientState_bind, hro_st, hro_res, clientState_bind, clientState_bind, hcd_st, hcd_res,
    clientState_bind, hin_st, hin_res, clientState_bind, clientState_bind,
    clientState_bind, hmb_st, hmb_res, clientState_bind, clientState_bind, clientState_pure_whp]
  exact (((hw2_step.trans hw1_step).trans hw3_step).trans hsa_step).trans hw8_step

@[irreducible] private def stage2SwapPreAdvanceProg :
    (WhpCoreParams × ℕ) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((cp, base), (b, omRole)) => do
    let z0 ← pure 0
    let z3 ← pure 3
    let omIdx ← pure (z3 * b + omRole)
    resetBTreeSliceGenProg ((cp, base), omIdx)
    let di ← readHdrProg (base, hdrDirtyIdx)
    let nextIdx ← pure (di + 1)
    writeHdrProg ((base, hdrDirtyIdx), nextIdx)
    resetRebScanHdrsProg (base, z0)
    pure nextIdx

private theorem realizes_stage2SwapPreAdvance :
    Realizes .exact stage2SwapPreAdvanceProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cp, base), (b, omRole)) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          omRole < 3 ∧
          fs.dirtyIdx < fs.dirtyCount)
      (fun _ _ => 0) := by
  unfold stage2SwapPreAdvanceProg
  realize [realizes_resetBTreeSliceGen, realizes_readHdr, realizes_writeHdr,
    realizes_resetRebScanHdrs]
  all_goals (
    rcases d with ⟨⟨cp, base⟩, ⟨b, omRole⟩⟩
    dsimp only at *
    obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hom_lt, hdi_lt⟩ := h
    rcases henv.2.2 with ⟨rfl, hth, -⟩
    have homIdx_lt : 3 * b + omRole < 3 * numBucketsWhp n_max := by omega
    first
    | exact henv.2.1
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by
        dsimp [hdrDirtyIdx]
        omega)
    | exact henv.fits_largeSpace.of_le (by
        have := headerWords_le_largeSpaceWhp c U V w n_max
        omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (rw [wp_large_M hth]
       exact homIdx_lt)
    | (have h3M_le := (large_index_bounds hth).2.2.2.2.1
       exact henv.fits_of_le_n_max (by omega))
    | (obtain ⟨_, _, hrs1_step⟩ :=
         resetBTreeSliceGenProg_fastStep henv homIdx_lt hseed hrep (s := s)
       obtain ⟨hdi_st, hdi_res, _, _⟩ :=
         readHdr_large_spec henv (by decide) (fastMemHdrs hrs1_step.2.2.1).dirtyIdx
       dsimp only at hdi_res
       simp only [hdi_st, hdi_res] at *
       have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
       have hdc_le := hrep.header.dirtyCount_le
       exact henv.fits_of_le_n_max (by omega))
  )

private theorem stage2SwapPreAdvanceProg_fastStep {c U V w n_max base b omRole : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hom_lt : omRole < 3)
    (hdi_lt : fs.dirtyIdx < fs.dirtyCount)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage2SwapPreAdvanceProg ((mkWhpCoreParams c U V w n_max, base), (b, omRole))
    let s' := (Memory.spec 0).clientState s prog
    let omIdx := 3 * b + omRole
    let nextIdx := fs.dirtyIdx + 1
    (Memory.spec 0).clientResult s prog = nextIdx ∧
    memoryCost prog s ≤ 16 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        slices := Function.update fs.slices omIdx (resetBTreeSlice (fs.slices omIdx))
        dirtyIdx := nextIdx
        rebCandSalt := 0
        rebScanCursor := 0
        rebInsCount := 0
        rebCollision := 0 } s s' := by
  have hth := henv.2.2.2.1
  have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  have hdc_le := hrep.header.dirtyCount_le
  have homIdx_lt : 3 * b + omRole < 3 * numBucketsWhp n_max := by omega
  obtain ⟨hrs1_mc, hrs1_vp, hrs1_step⟩ :=
    resetBTreeSliceGenProg_fastStep henv homIdx_lt hseed hrep (s := s)
  obtain ⟨hdi_st, hdi_res, hdi_mc, hdi_vp⟩ :=
    readHdr_large_spec henv (by decide) (fastMemHdrs hrs1_step.2.2.1).dirtyIdx
  dsimp only at hdi_res
  obtain ⟨hw_mc, hw_vp, hw_step⟩ := writeHdrStep henv (by decide)
    (henv.fits_of_le_n_max (by omega))
    (fun h6 => by dsimp [hdrDirtyIdx] at h6; omega)
    hrs1_step.2.1 hrs1_step.2.2.1 (hdrOff := hdrDirtyIdx) (val := fs.dirtyIdx + 1)
  obtain ⟨hzh_mc, hzh_vp, hzh_step⟩ := resetRebScanHdrsProg_fastStep henv
    (Nat.two_pow_pos w) hw_step.2.1 hw_step.2.2.1 (cand := 0)
  unfold stage2SwapPreAdvanceProg
  simp only [pure_bind]
  refine ⟨by simp only [clientResult_bind, hdi_st, hdi_res, clientResult_pure_whp],
    by prog_cost [hdi_st, hdi_res, hdi_mc],
    by valid_prog [hrs1_vp, hdi_vp, hw_vp, hzh_vp] with [hdi_st, hdi_res], ?_⟩
  rw [clientState_bind, clientState_bind, hdi_st, hdi_res,
    clientState_bind, clientState_bind, clientState_pure_whp]
  exact (hrs1_step.trans hw_step).trans hzh_step

@[irreducible] private def stage2SwapAdvanceNextProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), nextIdx) => do
    let dc ← readHdrProg (base, hdrDirtyCount)
    if dc ≤ nextIdx then
      tickToStage3Prog base
    else
      let bNext ← readDirtyBucketGenProg ((cp, base), nextIdx)
      let rIdxNext ← readRebSliceIdxGenProg ((cp, base), bNext)
      resetBTreeSliceGenProg ((cp, base), rIdxNext)

private theorem realizes_stage2SwapAdvanceNext :
    Realizes .exact stage2SwapAdvanceNextProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((cp, base), nextIdx) s =>
        ∃ (c U V w₀ n_max : ℕ) (fsSw : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          FastMemRep base c U V w₀ n_max fsSw s.mem ∧
          (nextIdx < fsSw.dirtyCount →
            fsSw.dirtyBuckets nextIdx < numBucketsWhp n_max ∧
            fsSw.rebSliceIdx (fsSw.dirtyBuckets nextIdx) < 3 * numBucketsWhp n_max))
      (fun _ _ => 0) := by
  unfold stage2SwapAdvanceNextProg
  realize [realizes_readHdr, realizes_tickToStage3, realizes_readDirtyBucketGen,
    realizes_readRebSliceIdxGen, realizes_resetBTreeSliceGen]
  all_goals (
    rcases d with ⟨⟨cp, base⟩, nextIdx⟩
    dsimp only at *
    obtain ⟨c, U, V, w₀, n_max, fsSw, henv, rfl, hrep, hnxt_fn⟩ := h
    rcases henv.2.2 with ⟨rfl, hth, -⟩
    first
    | exact henv.two_le_w
    | exact henv.fits_const (by
        dsimp [hdrDirtyCount]
        omega)
    | exact henv.fits_hdr_addr (by
        dsimp [hdrDirtyCount]
        omega)
    | exact henv.fits_largeSpace.of_le (by
        have := headerWords_le_largeSpaceWhp c U V w n_max
        omega)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (obtain ⟨hdc_st, hdc_res, _, _⟩ :=
         readHdr_large_spec henv (by decide) (fastMemHdrs hrep).dirtyCount
       simp only [hdc_st, hdc_res] at *
       have hlt_nxt : nextIdx < fsSw.dirtyCount := by omega
       first
       | (have hdc_le := hrep.header.dirtyCount_le
          rw [wp_large_qEpoch hth]
          omega)
       | (obtain ⟨hbN, hrN⟩ := hnxt_fn hlt_nxt
          obtain ⟨hrd_st, hrd_res, _, _⟩ := readDirtyBucketGenProg_spec henv hlt_nxt hrep (s := s)
          simp only [hrd_st, hrd_res] at *
          first
          | (rw [wp_large_M hth]
             exact hbN)
          | (obtain ⟨hrs_st, hrs_res, _, _⟩ := readRebSliceIdxGenProg_spec henv hbN hrep (s := s)
             simp only [hrs_st, hrs_res] at *
             rw [wp_large_M hth]
             exact hrN)))
  )

private theorem stage2SwapAdvanceNextProg_fastStep {c U V w n_max base nextIdx : ℕ}
    {θ : SeedWhp c U n_max} {fsSw : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hnxt_fn : nextIdx < fsSw.dirtyCount →
      fsSw.dirtyBuckets nextIdx < numBucketsWhp n_max ∧
      fsSw.rebSliceIdx (fsSw.dirtyBuckets nextIdx) < 3 * numBucketsWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fsSw s.mem) :
    let prog := stage2SwapAdvanceNextProg ((mkWhpCoreParams c U V w n_max, base), nextIdx)
    let s' := (Memory.spec 0).clientState s prog
    let fsOut : FastState :=
      if fsSw.dirtyCount ≤ nextIdx then
        { fsSw with rebStage := 3, stageCursor := 0 }
      else
        let bNext := fsSw.dirtyBuckets nextIdx
        let rIdxNext := fsSw.rebSliceIdx bNext
        { fsSw with
          slices := Function.update fsSw.slices rIdxNext
            (resetBTreeSlice (fsSw.slices rIdxNext)) }
    memoryCost prog s ≤ 16 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fsOut s s' := by
  obtain ⟨hdc_st, hdc_res, hdc_mc, hdc_vp⟩ :=
    readHdr_large_spec henv (by decide) (fastMemHdrs hrep).dirtyCount
  dsimp only
  unfold stage2SwapAdvanceNextProg
  by_cases hall : fsSw.dirtyCount ≤ nextIdx
  · rw [ite_eq_left hall]
    obtain ⟨ht3_mc, ht3_vp, ht3_step⟩ := tickToStage3Prog_fastStep henv hseed hrep (s := s)
    refine ⟨by prog_cost [hdc_st, hdc_res, hdc_mc, ite_eq_left hall],
      by valid_prog [hdc_vp, ht3_vp] with [hdc_st, hdc_res, ite_eq_left hall], ?_⟩
    rw [clientState_bind, hdc_st, hdc_res, ite_eq_left hall]
    exact ht3_step
  · rw [ite_eq_right hall]
    have hlt_nxt : nextIdx < fsSw.dirtyCount := Nat.lt_of_not_le hall
    obtain ⟨hbN, hrN⟩ := hnxt_fn hlt_nxt
    obtain ⟨hrd_st, hrd_res, hrd_mc, hrd_vp⟩ :=
      readDirtyBucketGenProg_spec henv hlt_nxt hrep (s := s)
    obtain ⟨hrs_st, hrs_res, hrs_mc, hrs_vp⟩ :=
      readRebSliceIdxGenProg_spec henv hbN hrep (s := s)
    obtain ⟨hrb_mc, hrb_vp, hrb_step⟩ :=
      resetBTreeSliceGenProg_fastStep henv hrN hseed hrep (s := s)
    refine ⟨by prog_cost [hdc_st, hdc_res, hdc_mc, ite_eq_right hall,
          hrd_st, hrd_res, hrd_mc, hrs_st, hrs_res, hrs_mc, hrb_mc],
      by valid_prog [hdc_vp, hrd_vp, hrs_vp, hrb_vp] with
          [hdc_st, hdc_res, ite_eq_right hall, hrd_st, hrd_res, hrs_st, hrs_res], ?_⟩
    rw [clientState_bind, hdc_st, hdc_res, ite_eq_right hall,
      clientState_bind, hrd_st, hrd_res, clientState_bind, hrs_st, hrs_res]
    exact hrb_step

/-- Post-scan phase of Stage 2 (`d = ((cp, base), b)`). -/
@[irreducible] def stage2PostScanGenProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), b) => do
    let z0 ← pure 0
    let coll ← readHdrProg (base, hdrRebCollision)
    if coll = z0 then
      let cnt ← readBktFieldGenProg (((cp, base), b), z0)
      let cur ← readHdrProg (base, hdrRebScanCursor)
      if cnt ≤ cur then
        let omRole ← stage2SwapScalarsProg ((cp, base), b)
        let nextIdx ← stage2SwapPreAdvanceProg ((cp, base), (b, omRole))
        stage2SwapAdvanceNextProg ((cp, base), nextIdx)
      else
        pure ()
    else
      stage2CollisionResetProg ((cp, base), b)

/-- `Realizes .exact` certificate for `stage2PostScanGenProg`. -/
theorem realizes_stage2PostScanGen :
    Realizes .exact stage2PostScanGenProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((cp, base), b) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fsScan : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fsScan s.mem ∧
          b < numBucketsWhp n_max ∧
          fsScan.liveRole b < 3 ∧
          fsScan.overmarsRole b < 3 ∧
          fsScan.liveRole b ≠ fsScan.overmarsRole b ∧
          fsScan.rebSliceIdx b < 3 * numBucketsWhp n_max ∧
          fsScan.rebCandSalt < sMaxWhp c n_max ∧
          fsScan.rebInsCount ≤ n_max ∧
          fsScan.dirtyIdx < fsScan.dirtyCount ∧
          (fsScan.dirtyIdx + 1 < fsScan.dirtyCount →
            fsScan.dirtyBuckets (fsScan.dirtyIdx + 1) < numBucketsWhp n_max ∧
            ({ fsScan with
                liveRole := Function.update fsScan.liveRole b (fsScan.rebRole b) } :
              FastState).rebSliceIdx (fsScan.dirtyBuckets (fsScan.dirtyIdx + 1)) <
              3 * numBucketsWhp n_max))
      (fun _ _ => 0) := by
  unfold stage2PostScanGenProg
  realize [realizes_readHdr, realizes_readBktFieldGen, realizes_stage2SwapScalars,
    realizes_stage2SwapPreAdvance, realizes_stage2SwapAdvanceNext, realizes_stage2CollisionReset]
  all_goals (
    first
    | decide
    | (rcases d with ⟨⟨cp, base⟩, b⟩
       dsimp only at *
       obtain ⟨c, U, V, w₀, n_max, θ, fsScan, henv, rfl, hseed, hrep, hb, hlr_lt, hom_lt, hne_lr,
         hrIdx, hcand_lt, hins_le, hdi_lt, hnxt_fn⟩ := h
       rcases henv.2.2 with ⟨rfl, hth, -⟩
       first
       | exact henv.fits_const (by decide)
       | exact henv.fits_hdr_addr (by
           dsimp [hdrRebCollision, hdrRebScanCursor]
           omega)
       | exact ⟨c, U, V, w, n_max, henv, rfl⟩
       | (rw [wp_large_M hth]
          exact hb)
       | (have hh := fastMemHdrs hrep
          obtain ⟨hcl_st, hcl_res, _, _⟩ := readHdr_large_spec henv (by decide) hh.rebCollision
          simp only [hcl_st, hcl_res] at *
          first
          | exact ⟨c, U, V, w, n_max, θ, fsScan, henv, rfl, hseed, hrep, hb, hrIdx, hcand_lt⟩
          | (obtain ⟨h0_st, h0_res, _, _⟩ :=
               readBktFieldGenProg_spec henv hb (by decide : 0 < 10) hrep (s := s)
             obtain ⟨hcr_st, hcr_res, _, _⟩ :=
               readHdr_large_spec henv (by decide) hh.rebScanCursor
             have hrc_lt := two_mul_rIndepWhp_lt_qEpochWhp hth
             have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
             obtain ⟨hss_res, _, _, hss_step⟩ :=
               stage2SwapScalarsProg_fastStep henv hb ⟨hlr_lt, hom_lt, hne_lr⟩ (by omega) hins_le
                 hseed hrep (s := s)
             simp only [h0_st, h0_res, hcr_st, hcr_res, hss_res] at *
             first
             | exact ⟨c, U, V, w, n_max, θ, _, henv, rfl, hss_step.2.1, hss_step.2.2.1,
                 hb, hom_lt, hdi_lt⟩
             | (obtain ⟨hpa_res, _, _, hpa_step⟩ :=
                  stage2SwapPreAdvanceProg_fastStep henv hb hom_lt (by exact hdi_lt)
                    hss_step.2.1 hss_step.2.2.1
                simp only [hpa_res] at *
                exact ⟨c, U, V, w, n_max, _, henv, rfl, hpa_step.2.2.1, by exact hnxt_fn⟩))))
  )

/-- `FastStateStep` specification for `stage2PostScanGenProg`. -/
theorem stage2PostScanGenProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fsScan : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hrv : fsScan.liveRole b < 3 ∧ fsScan.overmarsRole b < 3 ∧
      fsScan.liveRole b ≠ fsScan.overmarsRole b)
    (hrIdx : fsScan.rebSliceIdx b < 3 * numBucketsWhp n_max)
    (hcand_lt : fsScan.rebCandSalt < sMaxWhp c n_max)
    (hins_le : fsScan.rebInsCount ≤ n_max)
    (hdi_lt : fsScan.dirtyIdx < fsScan.dirtyCount)
    (hnxt_fn : fsScan.dirtyIdx + 1 < fsScan.dirtyCount →
      fsScan.dirtyBuckets (fsScan.dirtyIdx + 1) < numBucketsWhp n_max ∧
      ({ fsScan with liveRole := Function.update fsScan.liveRole b (fsScan.rebRole b) } :
        FastState).rebSliceIdx (fsScan.dirtyBuckets (fsScan.dirtyIdx + 1)) <
        3 * numBucketsWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fsScan s.mem) :
    let prog := stage2PostScanGenProg ((mkWhpCoreParams c U V w n_max, base), b)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 76 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ (epochTickStage2PostScan b fsScan) s s' := by
  have hth := henv.2.2.2.1
  have hh := fastMemHdrs hrep
  have hrc_lt := two_mul_rIndepWhp_lt_qEpochWhp hth
  have hq_lt := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  obtain ⟨hcl_st, hcl_res, hcl_mc, hcl_vp⟩ :=
    readHdr_large_spec henv (by decide) hh.rebCollision
  unfold stage2PostScanGenProg
  simp only [pure_bind]
  unfold epochTickStage2PostScan epochTickStage2AfterSwap epochTickStage2Swap; dsimp only
  by_cases hcnz : fsScan.rebCollision ≠ 0
  · rw [ite_eq_left hcnz]
    obtain ⟨hcr_mc, hcr_vp, hcr_step⟩ :=
      stage2CollisionResetProg_fastStep henv hb hrIdx hcand_lt hseed hrep (s := s)
    refine ⟨by prog_cost [hcl_st, hcl_res, hcl_mc, ite_eq_right hcnz],
      by valid_prog [hcl_vp, hcr_vp] with [hcl_st, hcl_res, ite_eq_right hcnz], ?_⟩
    rw [clientState_bind, hcl_st, hcl_res, ite_eq_right hcnz]
    exact hcr_step
  · rw [ite_eq_right hcnz]
    have hc0 : fsScan.rebCollision = 0 := Classical.not_not.mp hcnz
    obtain ⟨h0_st, h0_res, h0_mc, h0_vp⟩ :=
      readBktFieldGenProg_spec henv hb (by decide : 0 < 10) hrep (s := s)
    simp only [getBktField] at h0_res
    obtain ⟨hcr_st, hcr_res, hcr_mc, hcr_vp⟩ :=
      readHdr_large_spec henv (by decide) hh.rebScanCursor
    by_cases hdone_b : fsScan.bktCount b ≤ fsScan.rebScanCursor
    · rw [ite_eq_left hdone_b]
      obtain ⟨hss_res, hss_mc, hss_vp, hss_step⟩ :=
        stage2SwapScalarsProg_fastStep henv hb hrv (by omega) hins_le hseed hrep (s := s)
      obtain ⟨hpa_res, hpa_mc, hpa_vp, hpa_step⟩ :=
        stage2SwapPreAdvanceProg_fastStep henv hb hrv.2.1 (by exact hdi_lt)
          hss_step.2.1 hss_step.2.2.1
      obtain ⟨han_mc, han_vp, han_step⟩ :=
        stage2SwapAdvanceNextProg_fastStep henv (by exact hnxt_fn) hpa_step.2.1 hpa_step.2.2.1
      refine ⟨by prog_cost [hcl_st, hcl_res, hcl_mc, ite_eq_left hc0, h0_st, h0_res, h0_mc,
            hcr_st, hcr_res, hcr_mc, ite_eq_left hdone_b, hss_res, hpa_res],
        by valid_prog [hcl_vp, h0_vp, hcr_vp, hss_vp, hpa_vp, han_vp] with
            [hcl_st, hcl_res, ite_eq_left hc0, h0_st, h0_res, hcr_st, hcr_res,
             ite_eq_left hdone_b, hss_res, hpa_res], ?_⟩
      rw [clientState_bind, hcl_st, hcl_res, ite_eq_left hc0, clientState_bind, h0_st, h0_res,
        clientState_bind, hcr_st, hcr_res, ite_eq_left hdone_b, clientState_bind, hss_res,
        clientState_bind, hpa_res]
      exact (hss_step.trans hpa_step).trans han_step
    · rw [ite_eq_right hdone_b]
      refine ⟨by prog_cost [hcl_st, hcl_res, hcl_mc, ite_eq_left hc0, h0_st, h0_res, h0_mc,
            hcr_st, hcr_res, hcr_mc, ite_eq_right hdone_b, memoryCost_pure],
        by valid_prog [hcl_vp, h0_vp, hcr_vp] with
            [hcl_st, hcl_res, ite_eq_left hc0, h0_st, h0_res, hcr_st, hcr_res,
             ite_eq_right hdone_b], ?_⟩
      rw [clientState_bind, hcl_st, hcl_res, ite_eq_left hc0, clientState_bind, h0_st, h0_res,
        clientState_bind, hcr_st, hcr_res, ite_eq_right hdone_b, clientState_pure_whp]
      exact FastStateStep.refl hseed hrep

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

end
