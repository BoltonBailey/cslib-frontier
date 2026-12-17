/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.Bounds

/-!
# Fast Deletion Move-Last Live & Overmars Slice Relocation

Sub-helper 6.2b relocating `loc_last -> loc_del` in `liveSlice[b]` and `overmarsSlice[b]` with
exact Overmars collision handling.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delMoveLiveOmGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_delMoveLiveOmGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delMoveLiveOmGenProg_fastStep`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.Dynamic (logLogFactor one_le_logLogFactor)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Overmars tail helper for `delMoveLiveOmGenProg`: relocate `loc_last → loc_del` in
`overmarsSlice[b]` when `overmarsActive b = 1`. -/
@[irreducible] private def delMoveOmSubProg :
    ((WhpCoreParams × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog Unit
  | (((cp, base), b), ((loc_del, loc_last), fp_live_last)) => do
    let omAct ← readBktFieldGenProg (((cp, base), b), 5)
    if omAct = 1 then do
      let omCur ← readBktFieldGenProg (((cp, base), b), 6)
      let orl ← readBktFieldGenProg (((cp, base), b), 4)
      let omIdx := 3 * b + orl
      if loc_last < omCur then
        btreeUpdateGenProg ((((cp, base), omIdx), fp_live_last), loc_del)
      else if loc_del < omCur then do
        btreeInsertGenProg ((((cp, base), omIdx), fp_live_last), loc_del)
        let omIns ← readBktFieldGenProg (((cp, base), b), 7)
        writeBktFieldGenProg ((((cp, base), b), 7), omIns + 1)
      else
        pure ()
    else
      pure ()

private theorem realizes_delMoveOmSub :
    Realizes .exact delMoveOmSubProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (((cp, base), b), ((loc_del, _), fp_live_last)) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          fs.overmarsRole b < 3 ∧
          loc_del < totalLocalCoordsWhp n_max ∧
          fp_live_last < 2 ^ fpBitsWhp n_max ∧
          (fs.overmarsActive b = 1 →
            fs.overmarsInsCount b < 8 * (slabScale n_max) ^ 12 ∧
            ∃ om, ValidWhpSlice n_max (fs.overmarsInsCount b)
              (fs.slices (fs.overmarsSliceIdx b)) om))
      (fun _ _ => 0) := by
  let D := ((WhpCoreParams × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)
  let wCpBaseB : Wire (fun d : D => d.1) := Wire.fst
  let wR : Wire (fun d : D => d.2) := Wire.snd
  let wD4 : Wire (fun d : (((D × ℕ) × ℕ) × ℕ) × ℕ => d.1.1.1.1) := Wire.fst.liftFst.liftFst.liftFst
  let wOmCur : Wire (fun d : (((D × ℕ) × ℕ) × ℕ) × ℕ => d.1.1.2) := Wire.snd.liftFst.liftFst
  let wBt := (((wCpBaseB.projFst.comp wD4).prod Wire.snd).prod (wR.projSnd.comp wD4)).prod
    (wR.projFst.projFst.comp wD4)
  have hIns := (wBt.realizes realizes_btreeInsertGen).bind₀ <|
    ((wCpBaseB.comp wD4).liftFst.appConst 7 realizes_readBktFieldGen).bind₀ <|
    ((Wire.snd (α := ((((D × ℕ) × ℕ) × ℕ) × ℕ) × Unit) (β := ℕ)).addConst 1).bind₀ <|
    Wire.bindConst 7 ((((wCpBaseB.comp wD4).liftFst.liftFst.liftFst.liftFst.prod Wire.snd).prod
      Wire.snd.liftFst).realizes realizes_writeBktFieldGen)
  have hAct := (wCpBaseB.liftFst.appConst 6 realizes_readBktFieldGen).bind₀ <|
    (wCpBaseB.liftFst.liftFst.appConst 4 realizes_readBktFieldGen).bind₀ <|
    (Wire.pureConstMulAdd 3 (by decide) wCpBaseB.projSnd.liftFst.liftFst.liftFst Wire.snd).bind₀ <|
    (wR.projFst.projSnd.comp wD4).branchLt wOmCur (wBt.realizes realizes_btreeUpdateGen)
      ((wR.projFst.projFst.comp wD4).branchLt wOmCur hIns Wire.pureUnit)
  refine (((wCpBaseB.appConst 5 realizes_readBktFieldGen).bind₀
      (Wire.snd.branchEqConst 1 hAct Wire.pureUnit)).congr fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ => by
    unfold delMoveOmSubProg
    rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨⟨⟨cp, base⟩, b⟩, ⟨⟨loc_del, loc_last⟩, fp_live_last⟩⟩ s _ _
    ⟨c, U, V, _, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hor, hld, hfp, hom_fn⟩
  cases henv.2.2.1
  have hth := henv.2.2.2.1
  have h3M := (large_index_bounds hth).2.2.2.2.1
  have hM_ge := (large_bounds_lt_n_max hth).1
  have h8L12 := (Nat.mul_le_mul_right _ (by omega : 8 ≤ numBucketsWhp n_max)).trans
    (numBucketsWhp_mul_scale_pow12_le hth)
  have hval_ld := loc_lt_two_pow_valLaneBits hld
  have homIdx : fs.overmarsSliceIdx b < 3 * numBucketsWhp n_max :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hor _) (by omega)
  obtain ⟨hs5, hr5, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 5 < 10) hrep (s := s)
  obtain ⟨hs6, hr6, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 6 < 10) hrep (s := s)
  obtain ⟨hs4, hr4, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 4 < 10) hrep (s := s)
  have hbkt (k : ℕ) (hk : k < 10) : Fits w k ∧ WhpLargeEnvGen w (mkWhpCoreParams c U V w n_max)
      base ∧ b < wpM (mkWhpCoreParams c U V w n_max) ∧ k < 10 :=
    ⟨henv.fits_const (by omega), ⟨c, U, V, w, n_max, henv, rfl⟩, (wp_large_M hth).symm ▸ hb, hk⟩
  refine ⟨hbkt 5 (by decide), henv.fits_const (by decide), ?_⟩
  simp only [hs5, hr5, getBktField]
  by_cases ha1 : fs.overmarsActive b = 1
  · rw [ite_eq_left ha1]
    obtain ⟨hins_lt, om, hv_om⟩ := hom_fn ha1
    obtain ⟨_, _, hbi_step⟩ :=
      btreeInsertGenProg_fastStep henv homIdx hins_lt.le hseed hrep hv_om hfp hval_ld (s := s)
    obtain ⟨_, hr7, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 7 < 10) hbi_step.2.2.1
    have hst_idx : (Memory.spec 0).clientState s (pure (3 * b + fs.overmarsRole b)) = s := rfl
    refine ⟨hbkt 6 (by decide), hbkt 4 (by decide), ?_⟩
    simp only [hs6, hr6, hs4, hr4, getBktField, hst_idx, clientResult_pure_whp]
    refine ⟨henv.fits_of_le_n_max (by omega), ?_⟩
    split_ifs
    · exact ⟨c, U, V, w, n_max, fs.overmarsInsCount b, fs.slices (fs.overmarsSliceIdx b), om,
        henv, rfl, homIdx, hins_lt.le, hrep.slice_rep homIdx, hv_om, hfp, hval_ld⟩
    · refine ⟨⟨c, U, V, w, n_max, fs.overmarsInsCount b, fs.slices (fs.overmarsSliceIdx b), om,
        henv, rfl, homIdx, hins_lt.le, hrep.slice_rep homIdx, hv_om, hfp, hval_ld⟩,
        hbkt 7 (by decide), ?_⟩
      dsimp only [FastState.overmarsSliceIdx] at hr7
      simp only [hr7, getBktField]
      exact ⟨henv.fits_of_le_n_max (by omega), hbkt 7 (by decide)⟩
  · exact (ite_eq_right ha1).symm ▸ trivial

private theorem delMoveOmSubProg_fastStep {c U V w n_max base b loc_del loc_last fp_live_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hor : fs.overmarsRole b < 3)
    (hld : loc_del < totalLocalCoordsWhp n_max)
    (hfp : fp_live_last < 2 ^ fpBitsWhp n_max)
    (hom_fn : fs.overmarsActive b = 1 →
      fs.overmarsInsCount b < 8 * (slabScale n_max) ^ 12 ∧
      ∃ om, ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) om)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := delMoveOmSubProg
      (((mkWhpCoreParams c U V w n_max, base), b), ((loc_del, loc_last), fp_live_last))
    let s' := (Memory.spec 0).clientState s prog
    let omIdx := fs.overmarsSliceIdx b
    let omPair :=
      if fs.overmarsActive b = 1 then
        if loc_last < fs.overmarsCursor b then
          (Function.update fs.slices omIdx
            (btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
              (fs.slices omIdx) fp_live_last loc_del),
           fs.overmarsInsCount)
        else if loc_del < fs.overmarsCursor b then
          (Function.update fs.slices omIdx
            (btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
              (fs.slices omIdx) fp_live_last loc_del),
           Function.update fs.overmarsInsCount b (fs.overmarsInsCount b + 1))
        else (fs.slices, fs.overmarsInsCount)
      else (fs.slices, fs.overmarsInsCount)
    memoryCost prog s ≤ 2438 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with slices := omPair.1, overmarsInsCount := omPair.2 } s s' := by
  have hth := henv.2.2.2.1
  have hM_ge := (large_bounds_lt_n_max hth).1
  have h8L12 : 8 * (slabScale n_max) ^ 12 ≤ n_max :=
    (Nat.mul_le_mul_right _ (by omega)).trans (numBucketsWhp_mul_scale_pow12_le hth)
  have hval_ld := loc_lt_two_pow_valLaneBits hld
  set cp := mkWhpCoreParams c U V w n_max
  dsimp only
  unfold delMoveOmSubProg
  simp only [cp]
  have h5 := CostBoundedStep.readBkt henv hb (by decide : 5 < 10) hrep (s := s)
  by_cases ha1 : fs.overmarsActive b = 1
  · rw [ite_eq_left ha1]
    obtain ⟨hins_lt, om, hv_om⟩ := hom_fn ha1
    have homIdx : fs.overmarsSliceIdx b < 3 * numBucketsWhp n_max := by
      dsimp only [FastState.overmarsSliceIdx]; omega
    have hpre {k : ℕ → ℕ → Memory.Prog Unit} {s₂ C}
        (h : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
          (k (fs.overmarsCursor b) (fs.overmarsRole b)) s₂ () C) :
        CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
          (readBktFieldGenProg (((cp, base), b), 5) >>= fun omAct =>
            if omAct = 1 then
              readBktFieldGenProg (((cp, base), b), 6) >>= fun omCur =>
              readBktFieldGenProg (((cp, base), b), 4) >>= fun orl => k omCur orl
            else pure ()) s₂ () (2 + (2 + (2 + C))) :=
      .bind h5 (by
        simp only [getBktField, ite_eq_left ha1]
        exact .bind (CostBoundedStep.readBkt henv hb (by decide : 6 < 10) hrep) <|
          .bind (CostBoundedStep.readBkt henv hb (by decide : 4 < 10) hrep) h)
    by_cases hll_c : loc_last < fs.overmarsCursor b
    · rw [ite_eq_left hll_c]
      obtain ⟨hbu_mc, hbu_vp, hbu_step⟩ :=
        btreeUpdateGenProg_fastStep henv homIdx hins_lt.le hseed hrep hv_om hfp hval_ld (s := s)
      refine CostBoundedStep.elim (hpre (C := 274) ?_) (by omega) hbu_step
      rw [ite_eq_left hll_c]
      exact ⟨rfl, rfl, hbu_mc, hbu_vp⟩
    · rw [ite_eq_right hll_c]
      by_cases hld_c : loc_del < fs.overmarsCursor b
      · rw [ite_eq_left hld_c]
        obtain ⟨hbi_mc, hbi_vp, hbi_step⟩ :=
          btreeInsertGenProg_fastStep henv homIdx hins_lt.le hseed hrep hv_om hfp hval_ld (s := s)
        obtain ⟨hwb_mc, hwb_vp, hwb_step⟩ :=
          writeBktFieldGenProg_fastStep henv hb (by decide : 7 < 10) (by omega)
            hbi_step.2.1 hbi_step.2.2.1 (val := fs.overmarsInsCount b + 1)
            (s := (Memory.spec 0).clientState s
              (btreeInsertGenProg ((((cp, base), fs.overmarsSliceIdx b), fp_live_last), loc_del)))
        refine CostBoundedStep.elim (hpre (C := 2426 + (2 + 4)) ?_) (by omega)
          (hbi_step.trans hwb_step)
        rw [ite_eq_right hll_c, ite_eq_left hld_c]
        exact .bind ⟨rfl, rfl, hbi_mc, hbi_vp⟩ <|
          .bind (CostBoundedStep.readBkt henv hb (by decide : 7 < 10) hbi_step.2.2.1)
            ⟨rfl, rfl, hwb_mc.le, hwb_vp⟩
      · rw [ite_eq_right hld_c]
        refine CostBoundedStep.elim (hpre (C := 0) ?_) (by omega) (FastStateStep.refl hseed hrep)
        rw [ite_eq_right hll_c, ite_eq_right hld_c]
        exact .pure _ _
  · rw [ite_eq_right ha1]
    refine CostBoundedStep.elim (r := ()) (C := 2 + 0) (.bind h5 ?_) (by omega)
      (FastStateStep.refl hseed hrep)
    simp only [getBktField, ite_eq_right ha1]
    exact .pure _ _

/-- Sub-helper 6.2b: relocate `loc_last → loc_del` in `liveSlice[b]` and `overmarsSlice[b]`
(`fastDeleteMoveSlices`). -/
@[irreducible] def delMoveLiveOmGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog Unit
  | ((((cp, base), b), (loc_del, loc_last)), (st_last, fp_live_last)) => do
    let stg ← readHdrProg (base, hdrRebStage)
    let oldEp ← readOldEpProg base
    let doneB ← readBktFieldGenProg (((cp, base), b), 8)
    let inL ← inLiveTreeProg ((stg, oldEp), (doneB, st_last))
    if inL = 1 then do
      let lr ← readBktFieldGenProg (((cp, base), b), 2)
      btreeUpdateGenProg ((((cp, base), 3 * b + lr), fp_live_last), loc_del)
      delMoveOmSubProg (((cp, base), b), ((loc_del, loc_last), fp_live_last))
    else
      pure ()

theorem realizes_delMoveLiveOmGen :
    Realizes .exact delMoveLiveOmGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), b), (loc_del, _)), (_, fp_live_last)) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (lm : ℕ → Option ℕ),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          (fs.curEp = 0 ∨ fs.curEp = 1) ∧
          b < numBucketsWhp n_max ∧
          fs.liveRole b < 3 ∧
          fs.overmarsRole b < 3 ∧
          fs.liveSliceIdx b ≠ fs.overmarsSliceIdx b ∧
          loc_del < totalLocalCoordsWhp n_max ∧
          fp_live_last < 2 ^ fpBitsWhp n_max ∧
          fs.liveInsCount b ≤ 8 * (slabScale n_max) ^ 12 ∧
          ValidWhpSlice n_max (fs.liveInsCount b) (fs.slices (fs.liveSliceIdx b)) lm ∧
          (fs.overmarsActive b = 1 →
            fs.overmarsInsCount b < 8 * (slabScale n_max) ^ 12 ∧
            ∃ om, ValidWhpSlice n_max (fs.overmarsInsCount b)
              (fs.slices (fs.overmarsSliceIdx b)) om))
      (fun _ _ => 0) := by
  let D := (((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)
  let wCpBaseB : Wire (fun d : D => d.1.1) := Wire.fst.projFst
  let wR : Wire (fun d : D => d.2) := Wire.snd
  let wD4 : Wire (fun d : (((D × ℕ) × ℕ) × ℕ) × ℕ => d.1.1.1.1) := Wire.fst.liftFst.liftFst.liftFst
  let wD6 := (wD4.liftFst (β := ℕ)).liftFst (β := ℕ)
  have hAct := ((wCpBaseB.comp wD4).appConst 2 realizes_readBktFieldGen).bind₀ <|
    (Wire.pureConstMulAdd 3 (by decide) (wCpBaseB.projSnd.comp wD4).liftFst Wire.snd).bind₀ <|
    (((((wCpBaseB.projFst.comp wD6).prod Wire.snd).prod wD6.projSnd.projSnd).prod
      wD6.projFst.projSnd.projFst).realizes realizes_btreeUpdateGen).bind₀ <|
    (wD6.projFst.projFst.liftFst.prod (wD6.projFst.projSnd.liftFst.prod
      wD6.projSnd.projSnd.liftFst)).realizes realizes_delMoveOmSub
  have hPipe := (wCpBaseB.projFst.projSnd.appConst hdrRebStage realizes_readHdr).bind₀ <|
    (wCpBaseB.projFst.projSnd.liftFst.realizes realizes_readOldEp).bind₀ <|
    (wCpBaseB.liftFst.liftFst.appConst 8 realizes_readBktFieldGen).bind₀ <|
    ((((Wire.snd (α := D) (β := ℕ)).liftFst.liftFst.prod
        (Wire.snd (α := D × ℕ) (β := ℕ)).liftFst).prod
      (Wire.snd.prod wR.projFst.liftFst.liftFst.liftFst)).realizes realizes_inLiveTree).bind₀ <|
    Wire.snd.branchEqConst 1 hAct Wire.pureUnit
  refine (hPipe.congr fun ⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => by
    unfold delMoveLiveOmGenProg
    rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨⟨⟨⟨cp, base⟩, b⟩, ⟨loc_del, loc_last⟩⟩, ⟨st_last, fp_live_last⟩⟩ s _ _
    ⟨c, U, V, _, n_max, θ, fs, lm, henv, rfl, hseed, hrep, hce, hb, hlr, hor, hne_lo,
      hld, hfp, hlic, hv_l, hom_fn⟩
  cases henv.2.2.1
  have h3M := (large_index_bounds henv.2.2.2.1).2.2.2.2.1
  have hval_ld := loc_lt_two_pow_valLaneBits hld
  have hlIdx : fs.liveSliceIdx b < 3 * numBucketsWhp n_max :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlr _) (by omega)
  have hbM : b < wpM (mkWhpCoreParams c U V w n_max) := (wp_large_M henv.2.2.2.1).symm ▸ hb
  let F := base + largeSpaceWhp c U V w n_max
  obtain ⟨hsS, hrS, _, _⟩ :=
    readHdrProg_large_spec c U V w n_max (base := base) (hdrOff := hdrRebStage) (s := s) (by decide)
  obtain ⟨hsO, hrO, _, _⟩ := readOldEpProg_spec (w := w) (F := F) (s := s)
    ((Nat.add_lt_add_left (by decide : hdrCurEp < 32) base).trans_le
      (Nat.add_le_add_left (headerWords_le_largeSpaceWhp c U V w n_max) base)) hce hrep.header.curEp
  obtain ⟨hs8, hr8, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 8 < 10) hrep (s := s)
  obtain ⟨hsI, _, _, _⟩ := inLiveTreeProg_spec (w := w) (F := F) (st := st_last) (s := s)
    (rebStage := s.mem (base + hdrRebStage)) (oldEp := fs.oldEp) (rebDoneB := fs.rebDoneFlag b)
  obtain ⟨hs2, hr2, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 2 < 10) hrep (s := s)
  obtain ⟨_, _, hbu⟩ :=
    btreeUpdateGenProg_fastStep henv hlIdx hlic hseed hrep hv_l hfp hval_ld (s := s)
  refine ⟨⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩, ?_⟩
  simp only [hsS, hrS, hsO, hrO, hs8, hr8, getBktField, hsI]
  refine ⟨⟨henv.two_le_w, henv.fits_hdr_addr (by decide)⟩,
    ⟨henv.fits_const (by decide), ⟨c, U, V, w, n_max, henv, rfl⟩, hbM, by decide⟩,
    ⟨henv.two_le_w, by rcases hce with hc | hc <;> simp [FastState.oldEp, hc]⟩,
    henv.fits_const (by decide), ?_⟩
  split_ifs
  refine ⟨⟨henv.fits_const (by decide), ⟨c, U, V, w, n_max, henv, rfl⟩, hbM, by decide⟩, ?_⟩
  have hst_idx : (Memory.spec 0).clientState s (pure (3 * b + fs.liveRole b)) = s := rfl
  simp only [hs2, hr2, getBktField, hst_idx, clientResult_pure_whp]
  refine ⟨henv.fits_of_le_n_max (by omega),
    ⟨c, U, V, w, n_max, fs.liveInsCount b, fs.slices (fs.liveSliceIdx b), lm,
      henv, rfl, hlIdx, hlic, hrep.slice_rep hlIdx, hv_l, hfp, hval_ld⟩,
    ⟨c, U, V, w, n_max, θ, _, henv, rfl, hbu.2.1, hbu.2.2.1, hb, hor, hld, hfp,
      fun ha1 => match hom_fn ha1 with
      | ⟨hins_lt, om, hv_om⟩ => ⟨hins_lt, om, by
        dsimp only [FastState.overmarsSliceIdx, FastState.liveSliceIdx] at hne_lo hv_om ⊢
        rwa [Function.update_of_ne hne_lo.symm]⟩⟩⟩

theorem delMoveLiveOmGenProg_fastStep
    {c U V w n_max base b loc_del loc_last st_last fp_live_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {lm : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hce : fs.curEp = 0 ∨ fs.curEp = 1)
    (hb : b < numBucketsWhp n_max)
    (hlr : fs.liveRole b < 3) (hor : fs.overmarsRole b < 3)
    (hne_lo : fs.liveSliceIdx b ≠ fs.overmarsSliceIdx b)
    (hld : loc_del < totalLocalCoordsWhp n_max)
    (hfp : fp_live_last < 2 ^ fpBitsWhp n_max)
    (hlic : fs.liveInsCount b ≤ 8 * (slabScale n_max) ^ 12)
    (hv_l : ValidWhpSlice n_max (fs.liveInsCount b) (fs.slices (fs.liveSliceIdx b)) lm)
    (hom_fn : fs.overmarsActive b = 1 →
      fs.overmarsInsCount b < 8 * (slabScale n_max) ^ 12 ∧
      ∃ om, ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) om)
    (hst_eq : st_last = fs.locState b loc_last)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := delMoveLiveOmGenProg
      ((((mkWhpCoreParams c U V w n_max, base), b), (loc_del, loc_last)), (st_last, fp_live_last))
    let s' := (Memory.spec 0).clientState s prog
    let omPair := fastDeleteMoveSlices n_max b loc_del loc_last fp_live_last fs
    memoryCost prog s ≤ 2718 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with slices := omPair.1, overmarsInsCount := omPair.2 } s s' := by
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  have hval_ld := loc_lt_two_pow_valLaneBits hld
  set cp := mkWhpCoreParams c U V w n_max
  have hS := CostBoundedStep.of (readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrRebStage) (s := s) (by decide))
  rw [hrep.header.rebStage] at hS
  have hO := CostBoundedStep.of (readOldEpProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (by dsimp [hdrCurEp]; omega) hce
    hrep.header.curEp (s := s))
  have hIL := CostBoundedStep.of (inLiveTreeProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (rebStage := fs.rebStage) (oldEp := fs.oldEp)
    (rebDoneB := fs.rebDoneFlag b) (st := st_last) (s := s))
  have hpre_il : ∀ {s₂ C}, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (if (if inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) st_last then 1 else 0) = 1 then do
        let lr ← readBktFieldGenProg (((cp, base), b), 2)
        btreeUpdateGenProg ((((cp, base), 3 * b + lr), fp_live_last), loc_del)
        delMoveOmSubProg (((cp, base), b), ((loc_del, loc_last), fp_live_last))
      else pure ()) s₂ () C →
      CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
        (delMoveLiveOmGenProg ((((cp, base), b), (loc_del, loc_last)), (st_last, fp_live_last)))
        s₂ () (1 + (1 + (2 + (0 + C)))) := fun h => by
    unfold delMoveLiveOmGenProg
    exact .bind hS <| .bind hO <| .bind (CostBoundedStep.readBkt henv hb (by decide : 8 < 10) hrep)
      <| .bind hIL h
  dsimp only
  unfold fastDeleteMoveSlices fastDeleteMoveLiveSlice
  simp only [cp, ← hst_eq]
  by_cases hin : inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) st_last = true
  · have hlIdx : fs.liveSliceIdx b < 3 * numBucketsWhp n_max := by
      unfold FastState.liveSliceIdx; omega
    obtain ⟨hbu_mc, hbu_vp, hbu_step⟩ :=
      btreeUpdateGenProg_fastStep henv hlIdx hlic hseed hrep hv_l hfp hval_ld (s := s)
    set s_bu := (Memory.spec 0).clientState s
      (btreeUpdateGenProg ((((cp, base), fs.liveSliceIdx b), fp_live_last), loc_del))
    set fs_bu : FastState := { fs with
      slices := Function.update fs.slices (fs.liveSliceIdx b)
        (btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.liveSliceIdx b)) fp_live_last loc_del) }
    have hom_fn' : fs_bu.overmarsActive b = 1 →
        fs_bu.overmarsInsCount b < 8 * (slabScale n_max) ^ 12 ∧
        ∃ om, ValidWhpSlice n_max (fs_bu.overmarsInsCount b)
          (fs_bu.slices (fs.overmarsSliceIdx b)) om := fun ha1 => by
      obtain ⟨hins_lt, om, hv_om⟩ := hom_fn ha1
      exact ⟨hins_lt, om, by simpa only [fs_bu, Function.update_of_ne hne_lo.symm] using hv_om⟩
    obtain ⟨hom_mc, hom_vp, hom_step⟩ :=
      delMoveOmSubProg_fastStep (fs := fs_bu) henv hb hor hld hfp hom_fn'
        hbu_step.2.1 hbu_step.2.2.1 (loc_last := loc_last) (s := s_bu)
    simp only [hin, ↓reduceIte, and_true]
    refine CostBoundedStep.elim (hpre_il (C := 2 + (274 + 2438)) ?_) (by omega)
      (hbu_step.trans hom_step)
    rw [ite_eq_left hin, ite_eq_left rfl]
    exact .bind (CostBoundedStep.readBkt henv hb (by decide : 2 < 10) hrep) <|
      .bind ⟨rfl, rfl, hbu_mc, hbu_vp⟩ ⟨rfl, rfl, hom_mc, hom_vp⟩
  · simp only [hin, Bool.false_eq_true, ↓reduceIte, and_false]
    refine CostBoundedStep.elim (hpre_il (C := 0) ?_) (by omega) (FastStateStep.refl hseed hrep)
    rw [ite_eq_right hin, ite_eq_right zero_ne_one]
    exact .pure _ _

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
