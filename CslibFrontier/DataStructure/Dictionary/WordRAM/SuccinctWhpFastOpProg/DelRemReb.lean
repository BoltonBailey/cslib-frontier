/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpHashProg
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.LocPoolArrays
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.SliceBuf
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.RebRole

/-!
# Fast Deletion Removal in Rebuild Slice & Info Reader

Stage-2 rebuild-slice deletion helper and read-only pre-fetch `(st_del, (rKey_u, fp_live_u))`
for `fastDeleteRemoveGenProg`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delRemRebGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delRemReadInfoGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_delRemRebGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delRemRebGenProg_fastStep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_delRemReadInfoGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delRemReadInfoGenProg_spec`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

private def delRemRebCond (loc_del st_del rebAct rebCur oldEp : ℕ) : ℕ :=
  if rebAct = 1 ∧ loc_del < rebCur ∧ (st_del = 1 ∨ st_del = 2 + oldEp) then 1 else 0

private theorem realizes_delRemRebCond :
    Realizes .exact
      (fun d : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        pure (delRemRebCond d.1.1.1.1 d.1.1.1.2 d.1.1.2 d.1.2 d.2))
      WordEncoding.encode WordEncoding.encode
      (fun w d _ => Fits w (2 + d.2)) (fun _ _ => 0) := by
  let bd : (Fin 5 → ℕ) → ℕ := fun v => max (2 + v 4) (max (v 1) (v 2))
  let hc0 {P} := GlueComputable.const (B := .exact) (P := P) (bound := bd) 0
    (fun _ _ => Nat.zero_le _)
  let hc1 {P} := GlueComputable.const (B := .exact) (P := P) (bound := bd) 1
    (fun _ _ => le_trans (by omega) (le_max_left _ _))
  let hp1 {P} := GlueComputable.proj (B := .exact) (P := P) (bound := bd) (1 : Fin 5)
    (fun _ _ => (le_max_left _ _).trans (le_max_right _ _))
  refine (Realizes.pure₀ (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) WordEncoding.encode
    (fun d => delRemRebCond d.1.1.1.1 d.1.1.1.2 d.1.1.2 d.1.2 d.2) (fun _ => _)
    (P := fun _ => True) (bound := bd) (need := fun w v => Fits w (2 + v 4))
    (fun d _ => by
      change delRemRebCond d.1.1.1.1 d.1.1.1.2 d.1.1.2 d.1.2 d.2 =
        if d.1.1.2 = 1 then if d.1.1.1.1 < d.1.2 then
          if d.1.1.1.2 = 1 then 1 else if d.1.1.1.2 = 2 + d.2 then 1 else 0 else 0 else 0
      by_cases ha : d.1.1.2 = 1 <;> by_cases hb : d.1.1.1.1 < d.1.2 <;>
        by_cases hc : d.1.1.1.2 = 1 <;> by_cases hd : d.1.1.1.2 = 2 + d.2 <;>
        simp [delRemRebCond, ha, hb, hc, hd])
    (fun _ => GlueComputable.ite_eq_staged
      (GlueComputable.proj 2 (fun _ _ => (le_max_right _ _).trans (le_max_right _ _))) hc1
      (GlueComputable.ite_lt 0 3 (GlueComputable.ite_eq_staged hp1 hc1 hc1
        (GlueComputable.ite_eq_staged hp1
          (GlueComputable.add
            (GlueComputable.const 2 (fun _ _ => le_trans (by omega) (le_max_left _ _)))
            (GlueComputable.proj 4 (fun _ _ => le_trans (by omega) (le_max_left _ _)))
            (fun _ _ => le_max_left _ _)) hc1 hc0)) hc0) hc0)
    (fun _ _ hwords _ hfit => max_lt hfit (max_lt (hwords 1) (hwords 2)))).consequence
    (fun _ _ _ _ _ h => ⟨trivial, h⟩) (fun _ _ => le_rfl)

/-- Sub-helper 6.1d: delete `fpOfSalt rebCandSalt u` from `rebSlice[b]` when Stage 2 is actively
scanning bucket `b` past `loc_del`. -/
@[irreducible] def delRemRebGenProg :
    (((WhpParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((((wp, base), b), loc_del), (st_del, u_val)) => do
    let rebAct ← readRebActiveBGenProg ((wp.1, base), b)
    let rebCur ← readHdrProg (base, hdrRebScanCursor)
    let oldEp ← readOldEpProg base
    let act ← pure (delRemRebCond loc_del st_del rebAct rebCur oldEp)
    let z1 ← pure 1
    if act = z1 then
      let cand ← readHdrProg (base, hdrRebCandSalt)
      let hrt ← mkHashRtGenProg (wp, base)
      let fp_c ← fpOfSaltOptRtProg ((hrt, cand), u_val)
      let rIdx ← readRebSliceIdxGenProg ((wp.1, base), b)
      btreeDeleteGenProg (((wp.1, base), rIdx), fp_c)
    else
      pure ()

theorem realizes_delRemRebGen :
    Realizes .exact delRemRebGenProg
      (WordEncoding.encode (α := (((WhpParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((((wp, base), b), _), _) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          (fs.curEp = 0 ∨ fs.curEp = 1) ∧
          b < numBucketsWhp n_max ∧
          fs.rebSliceIdx b < 3 * numBucketsWhp n_max ∧
          (decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
              fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
              fs.rebCollision = 0) = true →
            fs.rebInsCount ≤ 8 * (slabScale n_max) ^ 12 ∧
            ∃ rm, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b)) rm))
      (fun _ _ => 0) := by
  let D := (((WhpParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)
  let wWpBase : Wire (fun d : D => d.1.1.1) := Wire.fst.comp (Wire.fst.comp Wire.fst)
  let wCpBase : Wire (fun d : D => (d.1.1.1.1.1, d.1.1.1.2)) :=
    (Wire.fst.comp (Wire.fst.comp wWpBase)).prod (Wire.snd.comp wWpBase)
  let wBase : Wire (fun d : D => d.1.1.1.2) := Wire.snd.comp wWpBase
  let wB : Wire (fun d : D => d.1.1.2) := Wire.snd.comp (Wire.fst.comp Wire.fst)
  let E2 := (D × ℕ) × ℕ
  let wD2 : Wire (fun p : E2 => p.1.1) := Wire.fst.comp Wire.fst
  let E3 := E2 × ℕ
  let wD3 : Wire (fun p : E3 => p.1.1.1) := wD2.comp Wire.fst
  let wCond : Wire (fun p : E3 => ((((p.1.1.1.1.2, p.1.1.1.2.1), p.1.1.2), p.1.2), p.2)) :=
    ((((Wire.snd.comp Wire.fst |>.comp wD3).prod (Wire.fst.comp Wire.snd |>.comp wD3)).prod
      (Wire.snd.comp (Wire.fst.comp (Wire.fst (α := E2) (β := ℕ))))).prod
      (Wire.snd.comp (Wire.fst (α := E2) (β := ℕ)))).prod Wire.snd
  let E5 := (E3 × ℕ) × ℕ
  let wD5 : Wire (fun p : E5 => p.1.1.1.1.1) := wD3.comp (Wire.fst.comp Wire.fst)
  let E8 := ((E5 × ℕ) × HashRt) × ℕ
  let wD8 : Wire (fun p : E8 => p.1.1.1.1.1.1.1.1) :=
    wD5.comp (Wire.fst.comp (Wire.fst.comp Wire.fst))
  let hPos := Realizes.bind₀ (realizes_readHdr_const (wBase.comp wD5) hdrRebCandSalt)
    (Realizes.bind₀ ((wWpBase.comp (wD5.comp (Wire.fst (α := E5) (β := ℕ)))).realizes
        realizes_mkHashRtGen)
      (Realizes.bind₀ (((Wire.snd.prod (Wire.snd.comp (Wire.fst (α := E5 × ℕ) (β := HashRt)))).prod
          ((Wire.snd.comp Wire.snd).comp
            (wD5.comp (Wire.fst.comp (Wire.fst (α := E5 × ℕ) (β := HashRt)))))).realizes
          realizes_fpOfSaltOptRt)
        (Realizes.bind₀ (((wCpBase.prod wB).comp wD8).realizes realizes_readRebSliceIdxGen)
          ((((wCpBase.comp (wD8.comp (Wire.fst (α := E8) (β := ℕ)))).prod Wire.snd).prod
            (Wire.snd.comp (Wire.fst (α := E8) (β := ℕ)))).realizes realizes_btreeDeleteGen))))
  let hRaw := (Realizes.bind₀ ((wCpBase.prod wB).realizes realizes_readRebActiveBGen)
    (Realizes.bind₀ (realizes_readHdr_const (wBase.comp (Wire.fst (α := D) (β := ℕ)))
        hdrRebScanCursor)
      (Realizes.bind₀ ((wBase.comp wD2).realizes realizes_readOldEp)
        (Realizes.bind₀ (wCond.realizes realizes_delRemRebCond)
          (Realizes.bind₀ (Wire.pureConst (ε := E3 × ℕ) 1)
            (Wire.branchEq (Wire.snd.comp Wire.fst) Wire.snd hPos Wire.pureUnit)))))).congr
    (p' := delRemRebGenProg) (fun d => by
      rcases d with ⟨⟨⟨⟨wp, base⟩, b⟩, loc_del⟩, ⟨st_del, u_val⟩⟩
      unfold delRemRebGenProg
      rfl)
  refine hRaw.consequence (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨⟨wp, base⟩, b⟩, loc_del⟩, ⟨st_del, u_val⟩⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, rfl, hseed, hrep, hce, hb, hrIdx, hreb_fn⟩ := h
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have h2w := henv.two_le_w
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hst_ra, hres_ra, _, _⟩ := readRebActiveBGenProg_spec henv hrep (b := b) (s := s)
  obtain ⟨hst_rc, _, _, _⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrRebScanCursor) (s := s) (by decide)
  obtain ⟨hst_o, hres_o, _, _⟩ := readOldEpProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (by dsimp [hdrCurEp]; omega) hce
    hrep.header.curEp (s := s)
  have hfit_old : Fits w (2 + fs.oldEp) := by
    have h4 : 4 ≤ 2 ^ w := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos h2w)
    rcases hce with hc | hc <;> simp only [Fits, FastState.oldEp, hc] <;> omega
  dsimp only [Function.comp_apply]
  rw [hcp_eq]
  refine ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩,
      wp_large_qEpoch hth ▸ hrep.header.dirtyCount.trans_le hrep.header.dirtyCount_le⟩, ?_⟩
  simp only [hst_ra, hres_ra, hst_rc, hst_o, hres_o, clientResult_pure_whp]
  refine ⟨⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide : hdrRebScanCursor < 32)⟩,
    ⟨h2w, henv.fits_hdr_addr (by decide : hdrCurEp < 32)⟩, hfit_old,
    henv.fits_const (by decide), ?_⟩
  by_cases hcond1 : delRemRebCond loc_del st_del
      (if decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
          fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
          fs.rebCollision = 0) then 1 else 0)
      ((Memory.spec 0).clientResult s (readHdrProg (base, hdrRebScanCursor))) fs.oldEp = 1
  · rw [ite_eq_left hcond1]
    have hact : decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
        fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
        fs.rebCollision = 0) = true := by
      by_contra hne
      rw [Bool.not_eq_true] at hne
      rw [hne] at hcond1
      simp [delRemRebCond] at hcond1
    obtain ⟨hins_r, rm, hv_r⟩ := hreb_fn hact
    obtain ⟨hst_cs, hres_cs, _, _⟩ := readHdrProg_large_spec c U V w n_max
      (base := base) (hdrOff := hdrRebCandSalt) (s := s) (by decide)
    obtain ⟨hmh_st, hmh_res, _, _⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
      (w := w) (n_max := n_max) (base := base) hth s
    obtain ⟨hfp_st, hfp_res, _, _⟩ :=
      fpOfSaltOptRtProg_spec (salt := s.mem (base + hdrRebCandSalt)) (kv := u_val) henv hseed
        (s := s)
    obtain ⟨hrs_st, hrs_res, _, _⟩ := readRebSliceIdxGenProg_spec henv hb hrep (s := s)
    have hfp_lt := fpOfSaltOpt_lt c U n_max (s.mem (base + hdrRebCandSalt)) u_val θ.fp
    have hps : ∀ {α : Type} (x : α) (st : Memory.State),
        (Memory.spec 0).clientState st (pure x) = st := fun _ _ => rfl
    simp only [hps, hst_cs, hres_cs, hmh_st, hmh_res, hfp_st, hfp_res, hrs_st, hrs_res]
    exact ⟨⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide : hdrRebCandSalt < 32)⟩,
      trivial, ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩,
      ⟨⟨c, U, V, w, n_max, henv, rfl⟩, wp_large_M hth ▸ hb⟩,
      ⟨c, U, V, w, n_max, fs.rebInsCount, fs.slices (fs.rebSliceIdx b), rm,
        henv, rfl, hrIdx, hins_r, hrep.slice_rep hrIdx, hv_r, hfp_lt⟩⟩
  · rw [ite_eq_right hcond1]
    trivial

theorem delRemRebGenProg_fastStep {c U V w n_max base b loc_del st_del : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State} (u : Fin U)
    (henv : WhpLargeEnv c U V w n_max w base)
    (hce : fs.curEp = 0 ∨ fs.curEp = 1)
    (hb : b < numBucketsWhp n_max)
    (hrIdx : fs.rebSliceIdx b < 3 * numBucketsWhp n_max)
    (hreb_fn : decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
        fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
        fs.rebCollision = 0) = true →
      fs.rebInsCount ≤ 8 * (slabScale n_max) ^ 12 ∧
      ∃ rm, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b)) rm)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := delRemRebGenProg
      ((((mkWhpParams c U V w n_max, base), b), loc_del), (st_del, u.val))
    let s' := (Memory.spec 0).clientState s prog
    let rebActiveB : Bool :=
      decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
        fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
        fs.rebCollision = 0)
    let slices3 := fastDeleteRebuildSlice n_max b loc_del st_del
      (fpOfSalt c U n_max θ.fp fs.rebCandSalt u) fs rebActiveB fs.slices
    memoryCost prog s ≤ hashEvalCostWhp c + 290 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ { fs with slices := slices3 } s s' := by
  have hth := henv.2.2.2.1
  set cp := mkWhpCoreParams c U V w n_max
  have hwp1 : (mkWhpParams c U V w n_max).1 = cp := by
    simp [cp, mkWhpParams, Nat.not_lt.mpr hth]
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  obtain ⟨hst_ra, hres_ra, hmc_ra, hvp_ra⟩ := readRebActiveBGenProg_spec henv hrep (b := b) (s := s)
  obtain ⟨hst_rc, hres_rc, hmc_rc, hvp_rc⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrRebScanCursor) (s := s) (by decide)
  rw [hrep.header.rebScanCursor] at hres_rc
  obtain ⟨hst_o, hres_o, hmc_o, hvp_o⟩ := readOldEpProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (by dsimp [hdrCurEp]; omega) hce
    hrep.header.curEp (s := s)
  set rebActiveB : Bool :=
    decide (fs.rebStage = 2 ∧ fs.dirtyIdx < fs.dirtyCount ∧
      fs.dirtyBuckets fs.dirtyIdx = b ∧ fs.rebCandSalt < sMaxWhp c n_max ∧
      fs.rebCollision = 0)
  have hcond_iff :
      delRemRebCond loc_del st_del (if rebActiveB then 1 else 0) fs.rebScanCursor fs.oldEp = 1 ↔
      (rebActiveB && decide (loc_del < fs.rebScanCursor ∧
        (st_del = 1 ∨ st_del = 2 + fs.oldEp))) = true := by
    cases rebActiveB <;> by_cases h1 : loc_del < fs.rebScanCursor <;>
      by_cases h2 : st_del = 1 ∨ st_del = 2 + fs.oldEp <;> simp [delRemRebCond, h1, h2]
  have hprefix {sEnd : Memory.State} {cRest : ℕ}
      (hcont : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
        (if delRemRebCond loc_del st_del (if rebActiveB then 1 else 0)
            fs.rebScanCursor fs.oldEp = 1 then do
          let cand ← readHdrProg (base, hdrRebCandSalt)
          let hrt ← mkHashRtGenProg (mkWhpParams c U V w n_max, base)
          let fp_c ← fpOfSaltOptRtProg ((hrt, cand), u.val)
          let rIdx ← readRebSliceIdxGenProg ((cp, base), b)
          btreeDeleteGenProg (((cp, base), rIdx), fp_c)
        else pure ()) sEnd () cRest) (hle : 10 + cRest ≤ hashEvalCostWhp c + 290) :
      CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
        (delRemRebGenProg ((((mkWhpParams c U V w n_max, base), b), loc_del), (st_del, u.val)))
        sEnd () (hashEvalCostWhp c + 290) := by
    unfold delRemRebGenProg
    simp only [hwp1, pure_bind]
    exact .mono (.bind ⟨hst_ra, hres_ra, hmc_ra, hvp_ra⟩ <|
      .bind ⟨hst_rc, hres_rc, hmc_rc.le, hvp_rc⟩ <|
      .bind ⟨hst_o, hres_o, hmc_o.le, hvp_o⟩ hcont) (by omega)
  simp only [fastDeleteRebuildSlice]
  by_cases hcond : (rebActiveB && decide (loc_del < fs.rebScanCursor ∧
      (st_del = 1 ∨ st_del = 2 + fs.oldEp))) = true
  · rw [ite_eq_left hcond]
    obtain ⟨hins_r, rm, hv_r⟩ := hreb_fn ((Bool.and_eq_true _ _).mp hcond).1
    obtain ⟨hst_cs, hres_cs, hmc_cs, hvp_cs⟩ := readHdrProg_large_spec c U V w n_max
      (base := base) (hdrOff := hdrRebCandSalt) (s := s) (by decide)
    rw [hrep.header.rebCandSalt] at hres_cs
    obtain ⟨hmh_st, hmh_res, hmh_mc, hmh_vp⟩ :=
      mkHashRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max) (base := base) hth s
    obtain ⟨hfp_st, hfp_res, hfp_mc, hfp_vp⟩ :=
      fpOfSaltOptRtProg_spec (salt := fs.rebCandSalt) (kv := u.val) henv hseed (s := s)
    simp only [u.isLt, ↓reduceDIte] at hfp_res
    change _ = fpOfSalt c U n_max θ.fp fs.rebCandSalt u at hfp_res
    obtain ⟨hrs_st, hrs_res, hrs_mc, hrs_vp⟩ := readRebSliceIdxGenProg_spec henv hb hrep (s := s)
    obtain ⟨hbd_mc, hbd_vp, hbd_step⟩ :=
      btreeDeleteGenProg_fastStep henv hrIdx hins_r hseed hrep hv_r
        (fpOfSalt_lt θ.fp fs.rebCandSalt u) (s := s)
    refine (hprefix (cRest := hashEvalCostWhp c + 279) ?_ (by omega)).elim le_rfl hbd_step
    rw [ite_eq_left (hcond_iff.mpr hcond)]
    exact .mono (.bind ⟨hst_cs, hres_cs, hmc_cs.le, hvp_cs⟩ <|
      .bind ⟨hmh_st, hmh_res, hmh_mc.le, hmh_vp⟩ <|
      .bind ⟨hfp_st, hfp_res, hfp_mc, hfp_vp⟩ <|
      .bind ⟨hrs_st, hrs_res, hrs_mc.le, hrs_vp⟩ ⟨rfl, rfl, hbd_mc, hbd_vp⟩)
  · rw [ite_eq_right hcond]
    refine (hprefix (cRest := 0) ?_ (by omega)).elim le_rfl (FastStateStep.refl hseed hrep)
    rw [ite_eq_right (mt hcond_iff.mp hcond)]
    exact .pure _ _

/-- Read `(st_del, (rKey_u, fp_live_u))` for `fastDeleteRemoveGenProg` without mutating memory. -/
@[irreducible] def delRemReadInfoGenProg :
    (((WhpParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((((wp, base), b), loc_del), u_val) => do
    let st_del ← readFastLocGenProg (((wp.1, base), b), loc_del)
    let hrt ← mkHashRtGenProg (wp, base)
    let rKey_u ← fpReducedKeyOptRtProg (hrt, u_val)
    let salt_b ← readBktFieldGenProg (((wp.1, base), b), 1)
    let fp_live_u ← fpOfSaltOptRtProg ((hrt, salt_b), u_val)
    pure (st_del, (rKey_u, fp_live_u))

theorem realizes_delRemReadInfoGen :
    Realizes .exact delRemReadInfoGenProg
      (WordEncoding.encode (α := (((WhpParams × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w ((((wp, base), b), loc_del), _) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          loc_del < totalLocalCoordsWhp n_max)
      (fun _ _ => 0) := by
  let D := (((WhpParams × ℕ) × ℕ) × ℕ) × ℕ
  let wWpBase : Wire (fun d : D => d.1.1.1) := Wire.fst.comp (Wire.fst.comp Wire.fst)
  let wCpBase : Wire (fun d : D => (d.1.1.1.1.1, d.1.1.1.2)) :=
    (Wire.fst.comp (Wire.fst.comp wWpBase)).prod (Wire.snd.comp wWpBase)
  let wB : Wire (fun d : D => d.1.1.2) := Wire.snd.comp (Wire.fst.comp Wire.fst)
  let E3 := ((D × ℕ) × HashRt) × ℕ
  let wD3 : Wire (fun p : E3 => p.1.1.1) := Wire.fst.comp (Wire.fst.comp Wire.fst)
  let hS4 := Realizes.bind₀ (Wire.pureConst (ε := E3) 1)
    ((((wCpBase.prod wB).comp (wD3.comp Wire.fst)).prod Wire.snd).realizes
      realizes_readBktFieldGen)
  let hRaw := (Realizes.bind₀
    (((wCpBase.prod wB).prod (Wire.snd.comp Wire.fst)).realizes realizes_readFastLocGen)
    (Realizes.bind₀ ((wWpBase.comp (Wire.fst (α := D) (β := ℕ))).realizes realizes_mkHashRtGen)
      (Realizes.bind₀ ((Wire.snd.prod (Wire.snd.comp (Wire.fst.comp
          (Wire.fst (α := D × ℕ) (β := HashRt))))).realizes realizes_fpReducedKeyOptRt)
        (Realizes.bind₀ hS4
          (Realizes.bind₀
            ((((Wire.snd.comp (Wire.fst.comp (Wire.fst (α := E3) (β := ℕ)))).prod Wire.snd).prod
              (Wire.snd.comp (wD3.comp Wire.fst))).realizes realizes_fpOfSaltOptRt)
            (((Wire.snd.comp (Wire.fst.comp (Wire.fst.comp (Wire.fst.comp
                (Wire.fst (α := E3 × ℕ) (β := ℕ)))))).prod
              ((Wire.snd.comp (Wire.fst.comp Wire.fst)).prod Wire.snd)).pureWire)))))).congr
    (p' := delRemReadInfoGenProg) (fun d => by
      rcases d with ⟨⟨⟨⟨wp, base⟩, b⟩, loc_del⟩, u_val⟩
      unfold delRemReadInfoGenProg
      rfl)
  refine hRaw.consequence (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨⟨wp, base⟩, b⟩, loc_del⟩, u_val⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, rfl, hseed, hrep, hb, hld_tl⟩ := h
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hst_l, _, _, _⟩ := readFastLocGenProg_spec henv hb hld_tl hrep (s := s)
  obtain ⟨hmh_st, hmh_res, _, _⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) hth s
  obtain ⟨hrk_st, _, _, _⟩ := fpReducedKeyOptRtProg_spec (kv := u_val) henv hseed (s := s)
  obtain ⟨hs1_st, _, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 1 < 10) hrep (s := s)
  dsimp only [Function.comp_apply]
  rw [hcp_eq]
  refine ⟨⟨⟨c, U, V, w, n_max, henv, rfl⟩, wp_large_M hth ▸ hb,
      wp_large_totalLoc hth ▸ hld_tl⟩, ?_⟩
  rw [hst_l]
  refine ⟨trivial, ?_⟩
  rw [hmh_st, hmh_res]
  refine ⟨⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩, ?_⟩
  rw [hrk_st]
  refine ⟨⟨henv.fits_const (by decide), ?_⟩, ?_⟩
  · simpa only [clientState_pure_whp, clientResult_pure_whp] using
      ⟨⟨c, U, V, w, n_max, henv, rfl⟩, wp_large_M hth ▸ hb, by decide⟩
  · rw [show (Memory.spec 0).clientState s
        ((pure 1 : Memory.Prog ℕ).bind fun a =>
          readBktFieldGenProg (((mkWhpCoreParams c U V w n_max, base), b), a)) = s from hs1_st]
    exact ⟨⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩, trivial⟩

theorem delRemReadInfoGenProg_spec {c U V w n_max base b loc_del : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State} (u : Fin U)
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hb : b < numBucketsWhp n_max)
    (hld_tl : loc_del < totalLocalCoordsWhp n_max) :
    let prog := delRemReadInfoGenProg ((((mkWhpParams c U V w n_max, base), b), loc_del), u.val)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (fs.locState b loc_del,
       (fpReducedKey c U n_max θ.fp u, fpOfSalt c U n_max θ.fp (fs.bktSalt b) u)) ∧
    memoryCost prog s ≤ hashEvalCostWhp c + 5 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hth := henv.2.2.2.1
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hst_l, hres_l, hmc_l, hvp_l⟩ := readFastLocGenProg_spec henv hb hld_tl hrep (s := s)
  obtain ⟨hmh_st, hmh_res, hmh_mc, hmh_vp⟩ :=
    mkHashRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max) (base := base) hth s
  obtain ⟨hrk_st, hrk_res, hrk_mc, hrk_vp⟩ :=
    fpReducedKeyOptRtProg_spec (kv := u.val) henv hseed (s := s)
  obtain ⟨hs1_st, hs1_res, hs1_mc, hs1_vp⟩ := readBktFieldGenProg_spec henv hb (by decide : 1 < 10)
    hrep (s := s)
  simp only [getBktField] at hs1_res
  obtain ⟨hfp_st, hfp_res, hfp_mc, hfp_vp⟩ :=
    fpOfSaltOptRtProg_spec (salt := fs.bktSalt b) (kv := u.val) henv hseed (s := s)
  simp only [u.isLt, ↓reduceDIte] at hrk_res hfp_res
  change _ = fpOfSalt c U n_max θ.fp (fs.bktSalt b) u at hfp_res
  suffices h : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (delRemReadInfoGenProg ((((mkWhpParams c U V w n_max, base), b), loc_del), u.val)) s
      (fs.locState b loc_del,
        (fpReducedKey c U n_max θ.fp u, fpOfSalt c U n_max θ.fp (fs.bktSalt b) u))
      (hashEvalCostWhp c + 5) from
    ⟨h.clientState_eq, h.clientResult_eq, h.memoryCost_le, h.validProg⟩
  unfold delRemReadInfoGenProg
  simp only [hwp1]
  exact .mono (.bind ⟨hst_l, hres_l, hmc_l.le, hvp_l⟩ <|
    .bind ⟨hmh_st, hmh_res, hmh_mc.le, hmh_vp⟩ <| .bind ⟨hrk_st, hrk_res, hrk_mc, hrk_vp⟩ <|
    .bind ⟨hs1_st, hs1_res, hs1_mc.le, hs1_vp⟩ <|
    .bind ⟨hfp_st, hfp_res, hfp_mc, hfp_vp⟩ (.pure _ _))

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
