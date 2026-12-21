/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Common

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

/-- Bundled result, cost, validity, and `FastStateStep` for Stage-2 post-scan subprograms. -/
private structure Stage2Step {α : Type} (c U V w n_max base : ℕ) (θ : SeedWhp c U n_max)
    (fs' : FastState) (s : Memory.State) (p : Memory.Prog α) (r : α) (C : ℕ) : Prop where
  res : (Memory.spec 0).clientResult s p = r
  cost : memoryCost p s ≤ C
  vp : ValidProg w (base + largeSpaceWhp c U V w n_max) s p
  step : FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s p)

section Stage2Step
variable {α β : Type} {c U V w n_max base C C' C₁ C₂ : ℕ} {θ : SeedWhp c U n_max}
  {fs fs₁ fs₂ : FastState} {s : Memory.State}

private theorem Stage2Step.pure {r : α} (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    Stage2Step c U V w n_max base θ fs s (Pure.pure r) r 0 :=
  ⟨rfl, (memoryCost_pure r s).le, validProg_pure r, FastStateStep.refl hseed hrep⟩

private theorem Stage2Step.ofUnit {p : Memory.Prog Unit}
    (h : memoryCost p s ≤ C ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p ∧
      FastStateStep base c U V w n_max θ fs s ((Memory.spec 0).clientState s p)) :
    Stage2Step c U V w n_max base θ fs s p () C :=
  ⟨rfl, h.1, h.2.1, h.2.2⟩

private theorem Stage2Step.ofUnitEq {p : Memory.Prog Unit}
    (h : memoryCost p s = C ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p ∧
      FastStateStep base c U V w n_max θ fs s ((Memory.spec 0).clientState s p)) :
    Stage2Step c U V w n_max base θ fs s p () C :=
  ⟨rfl, h.1.le, h.2.1, h.2.2⟩

private theorem Stage2Step.mono {p : Memory.Prog α} {r : α}
    (h : Stage2Step c U V w n_max base θ fs s p r C) (hC : C ≤ C') :
    Stage2Step c U V w n_max base θ fs s p r C' :=
  ⟨h.res, h.cost.trans hC, h.vp, h.step⟩

private theorem Stage2Step.bind {p : Memory.Prog α} {k : α → Memory.Prog β} {x : α} {y : β}
    (hp : Stage2Step c U V w n_max base θ fs₁ s p x C₁)
    (hk : ∀ s₁, SeedWhpMemRep base c U w n_max θ s₁.mem →
      FastMemRep base c U V w n_max fs₁ s₁.mem →
      Stage2Step c U V w n_max base θ fs₂ s₁ (k x) y C₂) :
    Stage2Step c U V w n_max base θ fs₂ s (p >>= k) y (C₁ + C₂) :=
  let h := hk _ hp.step.2.1 hp.step.2.2.1
  ⟨by rw [clientResult_bind, hp.res, h.res],
   by rw [memoryCost_bind', hp.res]; exact Nat.add_le_add hp.cost h.cost,
   validProg_bind hp.vp (by rw [hp.res]; exact h.vp),
   by rw [clientState_bind, hp.res]; exact hp.step.trans h.step⟩

private theorem Stage2Step.bindBkt {b field val : ℕ} {k : Unit → Memory.Prog β} {y : β}
    (henv : WhpLargeEnv c U V w n_max w base) (hb : b < numBucketsWhp n_max) (hf : field < 10)
    (hval : val ≤ n_max) (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs₁ s.mem)
    (hk : ∀ s₁, SeedWhpMemRep base c U w n_max θ s₁.mem →
      FastMemRep base c U V w n_max (setBktField fs₁ b field val) s₁.mem →
      Stage2Step c U V w n_max base θ fs₂ s₁ (k ()) y C₂) :
    Stage2Step c U V w n_max base θ fs₂ s
      (writeBktFieldGenProg ((((mkWhpCoreParams c U V w n_max, base), b), field), val) >>= k)
      y (4 + C₂) :=
  (Stage2Step.ofUnitEq (writeBktFieldGenProg_fastStep henv hb hf hval hseed hrep (s := s))).bind hk

private theorem Stage2Step.bindRead {p : Memory.Prog α} {k : α → Memory.Prog β} {x : α} {y : β}
    (hp : (Memory.spec 0).clientState s p = s ∧ (Memory.spec 0).clientResult s p = x ∧
      memoryCost p s = C₁ ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s p)
    (hk : Stage2Step c U V w n_max base θ fs₂ s (k x) y C₂) :
    Stage2Step c U V w n_max base θ fs₂ s (p >>= k) y (C₁ + C₂) :=
  let ⟨hst, hres, hmc, hvp⟩ := hp
  ⟨by rw [clientResult_bind, hst, hres, hk.res],
   by rw [memoryCost_bind', hst, hres, hmc]; exact Nat.add_le_add_left hk.cost C₁,
   validProg_bind hvp (by rw [hst, hres]; exact hk.vp),
   by rw [clientState_bind, hst, hres]; exact hk.step⟩

private theorem Stage2Step.bindHdr {hdrOff val : ℕ} {k : ℕ → Memory.Prog β} {y : β}
    (hoff : hdrOff < 32) (hval : s.mem (base + hdrOff) = val)
    (hk : Stage2Step c U V w n_max base θ fs₂ s (k val) y C₂) :
    Stage2Step c U V w n_max base θ fs₂ s (readHdrProg (base, hdrOff) >>= k) y (1 + C₂) :=
  let h := readHdrProg_large_spec c U V w n_max (base := base) (hdrOff := hdrOff) (s := s) hoff
  Stage2Step.bindRead ⟨h.1, h.2.1.trans hval, h.2.2⟩ hk

private theorem stage2_readHdr (_henv : WhpLargeEnv c U V w n_max w base) (hdrOff : ℕ)
    (hoff : hdrOff < 32 := by decide) :
    (Memory.spec 0).clientState s (readHdrProg (base, hdrOff)) = s ∧
    (Memory.spec 0).clientResult s (readHdrProg (base, hdrOff)) = s.mem (base + hdrOff) :=
  let h := readHdrProg_large_spec c U V w n_max (base := base) (hdrOff := hdrOff) (s := s) hoff
  ⟨h.1, h.2.1⟩
end Stage2Step

/-- Stage 2 bucket-swap core: update bucket metadata, reset the old Overmars slice, advance
`dirtyIdx`, and reset rebuild scan headers (`d = ((cp, base), b)`), returning `nextIdx`. -/
@[irreducible] private def stage2SwapCoreProg : (WhpCoreParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, base), b) => do
    let ro ← readRebAndOmRoleGenProg ((cp, base), b)
    let cand ← readHdrProg (base, hdrRebCandSalt)
    let ins ← readHdrProg (base, hdrRebInsCount)
    let di ← readHdrProg (base, hdrDirtyIdx)
    let bm ← mkBktMetaRtProg (cp, base)
    writeBktFieldGenProg ((((cp, base), b), 2), ro.1)
    writeBktFieldGenProg ((((cp, base), b), 1), cand)
    writeBktFieldGenProg ((((cp, base), b), 3), ins)
    setOvermarsActRtProg ((bm, b), 0)
    writeBktFieldGenProg ((((cp, base), b), 8), 1)
    resetBTreeSliceGenProg ((cp, base), 3 * b + ro.2)
    writeHdrProg ((base, hdrDirtyIdx), di + 1)
    resetRebScanHdrsProg (base, 0)
    pure (di + 1)

private theorem realizes_stage2SwapCore :
    Realizes .exact stage2SwapCoreProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cp, base), b) s =>
        ∃ (c U V w₀ n_max : ℕ) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧ b < numBucketsWhp n_max ∧
          fs.overmarsRole b < 3 ∧ fs.dirtyIdx < fs.dirtyCount)
      (fun _ _ => 0) := by
  unfold stage2SwapCoreProg
  realize [realizes_readRebAndOmRoleGen, realizes_readHdr, realizes_mkBktMetaRt,
    realizes_writeBktFieldGen, realizes_setOvermarsActRt, realizes_resetBTreeSliceGen,
    realizes_writeHdr, realizes_resetRebScanHdrs] cases ⟨⟨cp, base⟩, b⟩
  all_goals (
    obtain ⟨c, U, V, _, n_max, fs, henv, rfl, hrep, hb, hom_lt, hdi_lt⟩ := h
    obtain ⟨rfl, hth, -⟩ := henv.2.2
    first
    | exact henv.2.1
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | exact henv.fits_largeSpace.of_le (Nat.add_le_add_left (headerWords_le_largeSpaceWhp ..) _)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact wp_large_M hth ▸ hb
    | exact ⟨c, U, V, w, n_max, base, henv, (mkBktMetaRtProg_spec hth _).2.1, hb⟩
    | (have hro := readRebAndOmRoleGenProg_spec henv hb hrep (s := s)
       have := (large_index_bounds hth).2.2.2.2.1
       have := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
       have := hrep.header.dirtyCount_le
       simp only [hro.1, hro.2.1, (stage2_readHdr henv hdrDirtyIdx).2,
         (stage2_readHdr henv hdrRebCandSalt).1, (stage2_readHdr henv hdrRebInsCount).1,
         hrep.header.dirtyIdx, wp_large_M hth] at *
       first | exact henv.fits_of_le_n_max (by omega) | omega))

private theorem stage2SwapCoreProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hb : b < numBucketsWhp n_max)
    (hrv : fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b)
    (hcand_le : fs.rebCandSalt ≤ n_max) (hins_le : fs.rebInsCount ≤ n_max)
    (hdi_lt : fs.dirtyIdx < fs.dirtyCount)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := stage2SwapCoreProg ((mkWhpCoreParams c U V w n_max, base), b)
    let omIdx := 3 * b + fs.overmarsRole b
    Stage2Step c U V w n_max base θ
      { fs with
        liveRole := Function.update fs.liveRole b (fs.rebRole b)
        bktSalt := Function.update fs.bktSalt b fs.rebCandSalt
        liveInsCount := Function.update fs.liveInsCount b fs.rebInsCount
        overmarsActive := Function.update fs.overmarsActive b 0
        overmarsCursor := Function.update fs.overmarsCursor b 0
        overmarsInsCount := Function.update fs.overmarsInsCount b 0
        rebDoneFlag := Function.update fs.rebDoneFlag b 1
        slices := Function.update fs.slices omIdx (resetBTreeSlice (fs.slices omIdx))
        dirtyIdx := fs.dirtyIdx + 1
        rebCandSalt := 0, rebScanCursor := 0, rebInsCount := 0, rebCollision := 0 }
      s prog (fs.dirtyIdx + 1) 56 := by
  have hth := henv.2.2.2.1
  have h3_le : 3 ≤ n_max :=
    (by decide : 3 ≤ 1024).trans ((large_bounds_lt_n_max hth).1.trans henv.numBuckets_le_n_max)
  have := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  have := hrep.header.dirtyCount_le
  have hro := readRebAndOmRoleGenProg_spec henv hb hrep (s := s)
  rw [ite_eq_left ⟨by omega, by omega⟩] at hro
  unfold stage2SwapCoreProg
  refine (Stage2Step.bindRead hro <|
    Stage2Step.bindHdr (by decide) hrep.header.rebCandSalt <|
    Stage2Step.bindHdr (by decide) hrep.header.rebInsCount <|
    Stage2Step.bindHdr (by decide) hrep.header.dirtyIdx <|
    Stage2Step.bindRead (mkBktMetaRtProg_spec hth s) <|
    Stage2Step.bindBkt henv hb (by decide) (by dsimp [FastState.rebRole]; omega)
      hseed hrep fun _ hsd hrp =>
    Stage2Step.bindBkt henv hb (by decide) hcand_le hsd hrp fun _ hsd hrp =>
    Stage2Step.bindBkt henv hb (by decide) hins_le hsd hrp fun _ hsd hrp =>
    (Stage2Step.ofUnitEq (setOvermarsActRtProg_fastStep henv hb (Nat.zero_le _) hsd hrp)).bind
      fun _ hsd hrp =>
    Stage2Step.bindBkt henv hb (by decide) (by omega) hsd hrp fun _ hsd hrp =>
    (Stage2Step.ofUnitEq (resetBTreeSliceGenProg_fastStep henv (by omega) hsd hrp)).bind
      fun _ hsd hrp =>
    (Stage2Step.ofUnit (writeHdrStep henv (by decide) (henv.fits_of_le_n_max (by omega))
      (by simp [hdrDirtyIdx]) hsd hrp (hdrOff := hdrDirtyIdx) (val := fs.dirtyIdx + 1))).bind
      fun _ hsd hrp =>
    (Stage2Step.ofUnit (resetRebScanHdrsProg_fastStep henv (Nat.two_pow_pos w)
      hsd hrp (cand := 0))).bind (C₂ := 0) fun _ hsd hrp => ?_).mono (by decide)
  simpa only [setBktField, updateFastHdr, hdrDirtyIdx] using
    Stage2Step.pure (r := fs.dirtyIdx + 1) hsd hrp

/-- Stage 2 post-swap advance: transition to Stage 3 if `dirtyCount ≤ nextIdx`, else reset the
next dirty bucket's rebuild slice (`d = ((cp, base), nextIdx)`). -/
@[irreducible] private def stage2AdvanceNextProg : (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), nextIdx) => do
    let dc ← readHdrProg (base, hdrDirtyCount)
    if dc ≤ nextIdx then
      tickToStage3Prog base
    else
      let bNext ← readDirtyBucketGenProg ((cp, base), nextIdx)
      let rIdxNext ← readRebSliceIdxGenProg ((cp, base), bNext)
      resetBTreeSliceGenProg ((cp, base), rIdxNext)

private theorem realizes_stage2AdvanceNext :
    Realizes .exact stage2AdvanceNextProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((cp, base), nextIdx) s =>
        ∃ (c U V w₀ n_max : ℕ) (fsSw : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧ cp = mkWhpCoreParams c U V w₀ n_max ∧
          FastMemRep base c U V w₀ n_max fsSw s.mem ∧
          (nextIdx < fsSw.dirtyCount → fsSw.dirtyBuckets nextIdx < numBucketsWhp n_max ∧
            fsSw.rebSliceIdx (fsSw.dirtyBuckets nextIdx) < 3 * numBucketsWhp n_max))
      (fun _ _ => 0) := by
  unfold stage2AdvanceNextProg
  realize [realizes_readHdr, realizes_tickToStage3, realizes_readDirtyBucketGen,
    realizes_readRebSliceIdxGen, realizes_resetBTreeSliceGen] cases ⟨⟨cp, base⟩, nextIdx⟩
  all_goals (
    obtain ⟨c, U, V, _, n_max, fsSw, henv, rfl, hrep, hnxt_fn⟩ := h
    obtain ⟨rfl, hth, -⟩ := henv.2.2
    first
    | exact henv.two_le_w
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | exact henv.fits_largeSpace.of_le (Nat.add_le_add_left (headerWords_le_largeSpaceWhp ..) _)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | (have := hrep.header.dirtyCount_le
       simp only [(stage2_readHdr henv hdrDirtyCount).1, (stage2_readHdr henv hdrDirtyCount).2,
         hrep.header.dirtyCount, wp_large_qEpoch hth, wp_large_M hth] at *
       obtain ⟨hbN, hrN⟩ := hnxt_fn (by omega)
       have hdb := readDirtyBucketGenProg_spec henv (by omega) hrep (s := s)
       simp only [hdb.1, hdb.2.1,
         (readRebSliceIdxGenProg_spec henv hbN hrep (s := s)).2.1] at *
       omega))

private theorem stage2AdvanceNextProg_fastStep {c U V w n_max base nextIdx : ℕ}
    {θ : SeedWhp c U n_max} {fsSw : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hnxt_fn : nextIdx < fsSw.dirtyCount → fsSw.dirtyBuckets nextIdx < numBucketsWhp n_max ∧
      fsSw.rebSliceIdx (fsSw.dirtyBuckets nextIdx) < 3 * numBucketsWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fsSw s.mem) :
    Stage2Step c U V w n_max base θ
      (if fsSw.dirtyCount ≤ nextIdx then { fsSw with rebStage := 3, stageCursor := 0 }
       else let bNext := fsSw.dirtyBuckets nextIdx; let rIdxNext := fsSw.rebSliceIdx bNext
         { fsSw with
           slices := Function.update fsSw.slices rIdxNext
             (resetBTreeSlice (fsSw.slices rIdxNext)) })
      s (stage2AdvanceNextProg ((mkWhpCoreParams c U V w n_max, base), nextIdx)) () 16 := by
  unfold stage2AdvanceNextProg
  refine Stage2Step.bindHdr (C₂ := 15) (by decide) hrep.header.dirtyCount ?_
  by_cases hall : fsSw.dirtyCount ≤ nextIdx
  · rw [ite_eq_left hall, ite_eq_left hall]
    exact (Stage2Step.ofUnit (tickToStage3Prog_fastStep henv hseed hrep (s := s))).mono (by decide)
  · rw [ite_eq_right hall, ite_eq_right hall]
    have hlt : nextIdx < fsSw.dirtyCount := Nat.lt_of_not_le hall
    obtain ⟨hbN, hrN⟩ := hnxt_fn hlt
    exact (Stage2Step.bindRead (readDirtyBucketGenProg_spec henv hlt hrep (s := s)) <|
      Stage2Step.bindRead (readRebSliceIdxGenProg_spec henv hbN hrep (s := s)) <|
      Stage2Step.ofUnitEq
        (resetBTreeSliceGenProg_fastStep henv hrN hseed hrep (s := s))).mono (by decide)

/-- Post-scan phase of Stage 2 (`d = ((cp, base), b)`). -/
@[irreducible] def stage2PostScanGenProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog Unit
  | ((cp, base), b) => do
    let coll ← readHdrProg (base, hdrRebCollision)
    if coll = 0 then
      let cnt ← readBktFieldGenProg (((cp, base), b), 0)
      let cur ← readHdrProg (base, hdrRebScanCursor)
      if cnt ≤ cur then
        let nextIdx ← stage2SwapCoreProg ((cp, base), b)
        stage2AdvanceNextProg ((cp, base), nextIdx)
      else
        pure ()
    else
      let rIdx ← readRebSliceIdxGenProg ((cp, base), b)
      let cand ← readHdrProg (base, hdrRebCandSalt)
      resetBTreeSliceGenProg ((cp, base), rIdx)
      resetRebScanHdrsProg (base, cand + 1)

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
  realize [realizes_readHdr, realizes_readBktFieldGen, realizes_stage2SwapCore,
    realizes_stage2AdvanceNext, realizes_readRebSliceIdxGen, realizes_resetBTreeSliceGen,
    realizes_resetRebScanHdrs] cases ⟨⟨cp, base⟩, b⟩
  all_goals (
    obtain ⟨c, U, V, _, n_max, θ, fsScan, henv, rfl, hseed, hrep, hb, hlr_lt, hom_lt, hne_lr,
      hrIdx, hcand_lt, hins_le, hdi_lt, hnxt_fn⟩ := h
    obtain ⟨rfl, hth, -⟩ := henv.2.2
    first
    | exact henv.2.1
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | exact henv.fits_largeSpace.of_le (Nat.add_le_add_left (headerWords_le_largeSpaceWhp ..) _)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact wp_large_M hth ▸ hb
    | (have := two_mul_rIndepWhp_lt_qEpochWhp hth
       have := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
       simp only [(stage2_readHdr henv hdrRebCollision).1,
         (stage2_readHdr henv hdrRebCollision).2, hrep.header.rebCollision] at *
       first
       | (have hri := readRebSliceIdxGenProg_spec henv hb hrep (s := s)
          simp only [hri.1, hri.2.1, (stage2_readHdr henv hdrRebCandSalt).2,
            hrep.header.rebCandSalt, wp_large_M hth] at *
          first | exact hrIdx | exact henv.fits_of_le_n_max (by omega))
       | (have h0 := readBktFieldGenProg_spec henv hb (by decide : 0 < 10) hrep (s := s)
          simp only [h0.1, h0.2.1, (stage2_readHdr henv hdrRebScanCursor).1,
            (stage2_readHdr henv hdrRebScanCursor).2, hrep.header.rebScanCursor] at *
          first
          | exact ⟨c, U, V, w, n_max, fsScan, henv, rfl, hrep, hb, hom_lt, hdi_lt⟩
          | (have hcore := stage2SwapCoreProg_fastStep henv hb ⟨hlr_lt, hom_lt, hne_lr⟩
               (by omega) hins_le hdi_lt hseed hrep (s := s)
             simp only [hcore.res] at *
             exact ⟨c, U, V, w, n_max, _, henv, rfl, hcore.step.2.2.1, by exact hnxt_fn⟩))))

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
  have := two_mul_rIndepWhp_lt_qEpochWhp hth
  have := (large_bounds_lt_n_max hth).2.2.2.2.2.2.1
  suffices h : Stage2Step c U V w n_max base θ (epochTickStage2PostScan b fsScan) s
      (stage2PostScanGenProg ((mkWhpCoreParams c U V w n_max, base), b)) () 76 from
    ⟨h.cost, h.vp, h.step⟩
  unfold stage2PostScanGenProg epochTickStage2PostScan epochTickStage2AfterSwap epochTickStage2Swap
  refine Stage2Step.bindHdr (C₂ := 75) (by decide) hrep.header.rebCollision ?_
  by_cases hcnz : fsScan.rebCollision ≠ 0
  · rw [ite_eq_left hcnz, ite_eq_right hcnz]
    exact (Stage2Step.bindRead (readRebSliceIdxGenProg_spec henv hb hrep (s := s)) <|
      Stage2Step.bindHdr (by decide) hrep.header.rebCandSalt <|
      (Stage2Step.ofUnitEq (resetBTreeSliceGenProg_fastStep henv hrIdx hseed hrep (s := s))).bind
        fun _ hsd hrp => Stage2Step.ofUnit (resetRebScanHdrsProg_fastStep henv
          (henv.fits_of_le_n_max (by omega)) hsd hrp (cand := fsScan.rebCandSalt + 1))).mono
        (by decide)
  · have hc0 : fsScan.rebCollision = 0 := Classical.not_not.mp hcnz
    rw [ite_eq_right hcnz, ite_eq_left hc0]
    have h0 := readBktFieldGenProg_spec henv hb (by decide : 0 < 10) hrep (s := s)
    simp only [getBktField] at h0
    refine Stage2Step.bindRead (C₂ := 73) h0 <|
      Stage2Step.bindHdr (C₂ := 72) (by decide) hrep.header.rebScanCursor ?_
    by_cases hdone_b : fsScan.bktCount b ≤ fsScan.rebScanCursor
    · rw [ite_eq_left hdone_b, ite_eq_left hdone_b]
      exact (stage2SwapCoreProg_fastStep henv hb hrv (by omega) hins_le hdi_lt
        hseed hrep (s := s)).bind (C₂ := 16) fun _ hsd hrp =>
          stage2AdvanceNextProg_fastStep henv (by exact hnxt_fn) hsd hrp
    · rw [ite_eq_right hdone_b, ite_eq_right hdone_b]
      exact (Stage2Step.pure hseed hrep).mono (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

end
