/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpEpochTickProg.Internal.Common
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.Bounds
import CslibFrontier.Tactic.Realize

/-!
# Stage-2 Candidate-Salt Scan Loop (`rebScanLoopGenProg`)

Implements and verifies `rebScanOneProg` and its `Realizes.iterate₀` wrapper `rebScanLoopGenProg`,
refining `rebScanSteps c U n_max θ b k fs` in `O_c(1)` per iteration.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

/-- Precondition for `rebScanOneProg` (`p = (((wp, base), b), ())`). -/
def RebScanOnePre (w : ℕ) :
    ((WhpParams × ℕ) × ℕ) × Unit → Memory.State → Prop
  | (((wp, base), b), _), s =>
    ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
      WhpLargeEnv c U V w₀ n_max w base ∧
      wp = mkWhpParams c U V w₀ n_max ∧
      SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
      FastMemRep base c U V w₀ n_max fs s.mem ∧
      b < numBucketsWhp n_max ∧
      (fs.curEp = 0 ∨ fs.curEp = 1) ∧
      fs.rebSliceIdx b < 3 * numBucketsWhp n_max ∧
      fs.bktCount b ≤ totalLocalCoordsWhp n_max ∧
      (∀ p, fs.quotArr p < 2 ^ quotBitsWhp U n_max) ∧
      (∀ k < fs.bktCount b - capFrontWhp n_max, fs.backPtr b k < poolSizeWhp n_max) ∧
      (fs.rebCollision = 0 →
        fs.rebScanCursor < n_max ∧
        fs.rebInsCount < 8 * (slabScale n_max) ^ 12 ∧
        ∃ rm, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b)) rm)

/-- Commit a non-colliding Stage-2 insertion into `rIdx` (`d = ((((cp, base), rIdx), fp), cur)`). -/
@[irreducible] private def rebScanCommitNoneProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, base), rIdx), fp), cur) => do
    btreeInsertGenProg ((((cp, base), rIdx), fp), cur)
    let ins ← readHdrProg (base, hdrRebInsCount)
    let cur1 ← pure (cur + 1)
    let ins1 ← pure (ins + 1)
    writeHdrProg ((base, hdrRebScanCursor), cur1)
    writeHdrProg ((base, hdrRebInsCount), ins1)

private theorem realizes_rebScanCommitNone :
    Realizes .exact rebScanCommitNoneProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), rIdx), fp), cur) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (rm : ℕ → Option ℕ),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          rIdx < 3 * numBucketsWhp n_max ∧
          fp < 2 ^ fpBitsWhp n_max ∧
          cur < totalLocalCoordsWhp n_max ∧
          fs.rebInsCount < 8 * (slabScale n_max) ^ 12 ∧
          ValidWhpSlice n_max fs.rebInsCount (fs.slices rIdx) rm)
      (fun _ _ => 0) := by
  unfold rebScanCommitNoneProg
  realize [realizes_btreeInsertGen, realizes_readHdr, realizes_writeHdr]
  all_goals
    rcases d with ⟨⟨⟨⟨cp, base⟩, rIdx⟩, fp⟩, cur⟩
    obtain ⟨c, U, V, w₀, n_max, θ, fs, rm, henv, rfl, hseed, hrep, hrIdx, hfp_lt,
      hcur_tl, hins_lt, hv_r⟩ := h
    obtain rfl := henv.2.2.1
    have hth := henv.2.2.2.1
    have htl_lt := (large_bounds_lt_n_max hth).2.2.1
    have h8L_lt := (large_bounds_lt_n_max hth).2.2.2.1
    have hcur_val := loc_lt_two_pow_valLaneBits hcur_tl
    obtain ⟨_, _, hbi_step⟩ :=
      btreeInsertGenProg_fastStep henv hrIdx hins_lt.le hseed hrep hv_r hfp_lt hcur_val (s := s)
    obtain ⟨_, hi_res, _, _⟩ := readHdrProg_large_spec c U V w n_max (base := base)
      (hdrOff := hdrRebInsCount) (by decide)
      (s := (Memory.spec 0).clientState s
        (btreeInsertGenProg ((((mkWhpCoreParams c U V w n_max, base), rIdx), fp), cur)))
    rw [(fastMemHdrs hbi_step.2.2.1).rebInsCount] at hi_res
    simp only [hi_res] at *
    first
    | exact ⟨c, U, V, w, n_max, fs.rebInsCount, fs.slices rIdx, rm, henv, rfl,
        hrIdx, hins_lt.le, hrep.slice_rep hrIdx, hv_r, hfp_lt, hcur_val⟩
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | exact henv.fits_of_le_n_max (by omega)

private theorem rebScanCommitNoneProg_fastStep {c U V w n_max base rIdx fp cur : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {rm : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hrIdx : rIdx < 3 * numBucketsWhp n_max)
    (hfp_lt : fp < 2 ^ fpBitsWhp n_max)
    (hcur_tl : cur < totalLocalCoordsWhp n_max)
    (hins_lt : fs.rebInsCount < 8 * (slabScale n_max) ^ 12)
    (hv_r : ValidWhpSlice n_max fs.rebInsCount (fs.slices rIdx) rm)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := rebScanCommitNoneProg ((((mkWhpCoreParams c U V w n_max, base), rIdx), fp), cur)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices rIdx) fp cur
    memoryCost prog s ≤ 2445 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        slices := Function.update fs.slices rIdx sl'
        rebScanCursor := cur + 1
        rebInsCount := fs.rebInsCount + 1 } s s' := by
  have hth := henv.2.2.2.1
  have htl_lt := (large_bounds_lt_n_max hth).2.2.1
  have h8L_lt := (large_bounds_lt_n_max hth).2.2.2.1
  have hcur_val := loc_lt_two_pow_valLaneBits hcur_tl
  set cp := mkWhpCoreParams c U V w n_max
  obtain ⟨hbi_mc, hbi_vp, hbi_step⟩ :=
    btreeInsertGenProg_fastStep henv hrIdx hins_lt.le hseed hrep hv_r hfp_lt hcur_val (s := s)
  set s1 := (Memory.spec 0).clientState s (btreeInsertGenProg ((((cp, base), rIdx), fp), cur))
  set sl' := btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
    (fs.slices rIdx) fp cur
  set fs1 : FastState := { fs with slices := Function.update fs.slices rIdx sl' }
  have hi := (CostBoundedStep.of (readHdrProg_large_spec c U V w n_max (base := base)
    (hdrOff := hdrRebInsCount) (by decide) (s := s1))).weaken
    (fastMemHdrs hbi_step.2.2.1).rebInsCount le_rfl
  have hw1 := writeHdrStep (fs := fs1) henv (by dsimp [hdrRebScanCursor]; decide)
    (henv.fits_of_le_n_max (by omega)) (fun h => by dsimp [hdrRebScanCursor] at h; omega)
    hbi_step.2.1 hbi_step.2.2.1 (hdrOff := hdrRebScanCursor) (val := cur + 1) (s := s1)
  have hw2 := thenWriteHdr (hdrOff := hdrRebInsCount) (val := fs.rebInsCount + 1) henv
    (by dsimp [hdrRebInsCount]; decide) (henv.fits_of_le_n_max (by omega))
    (fun h => by dsimp [hdrRebInsCount] at h; omega) hw1
  have hstep : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (rebScanCommitNoneProg ((((cp, base), rIdx), fp), cur))
      ((Memory.spec 0).clientState s1
        (writeHdrProg ((base, hdrRebScanCursor), cur + 1) >>= fun _ =>
          writeHdrProg ((base, hdrRebInsCount), fs.rebInsCount + 1))) ()
      (2426 + (1 + (1 + 1))) := by
    unfold rebScanCommitNoneProg
    simp only [pure_bind]
    exact (CostBoundedStep.mk (C := 2426) rfl rfl hbi_mc hbi_vp).bind <|
      hi.bind <| CostBoundedStep.mk rfl rfl hw2.1 hw2.2.1
  exact hstep.elim (by omega) (hbi_step.trans hw2.2.2)

/-- Lookup and insert coordinate `cur` into `rebSlice[b]` (`d = (((wp, base), b), cur)`). -/
@[irreducible] private def rebScanInsertCoordProg :
    ((WhpParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((wp, base), b), cur) => do
    let z1 ← pure 1
    let cand ← readHdrProg (base, hdrRebCandSalt)
    let fp ← fpAtGenProg ((((wp, base), cand), b), cur)
    let rIdx ← readRebSliceIdxGenProg ((wp.1, base), b)
    let lk ← btreeLookupGenProg (((wp.1, base), rIdx), fp)
    if lk.1 = z1 then
      writeHdrProg ((base, hdrRebCollision), z1)
    else
      rebScanCommitNoneProg ((((wp.1, base), rIdx), fp), cur)

private theorem realizes_rebScanInsertCoord :
    Realizes .exact rebScanInsertCoordProg
      (WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (((wp, base), b), cur) s =>
        RebScanOnePre w (((wp, base), b), ()) s ∧
        s.mem (base + hdrRebCollision) = 0 ∧
        cur < readPacked (base + wpOffBktMeta wp.1) (wpGlobalPtrBits wp.1) (wpW wp.1)
          s.mem (16 * b))
      (fun _ _ => 0) := by
  unfold rebScanInsertCoordProg
  realize [realizes_readHdr, realizes_fpAtGen, realizes_readRebSliceIdxGen,
    realizes_btreeLookupGen, realizes_writeHdr, realizes_rebScanCommitNone]
  all_goals
    rcases d with ⟨⟨⟨wp, base⟩, b⟩, cur⟩
    dsimp only [RebScanOnePre] at h ⊢
    simp only [Prod.mk.eta] at *
    obtain ⟨⟨c, U, V, w₀, n_max, θ, fs, henv, heq_wp, hseed, hrep, hb, hce_or, hrIdx,
      hcnt_le, hq_all, hbp_v, hcoll_fn⟩, hmc0, hcur_lt0⟩ := h
    obtain rfl := henv.2.2.1
    subst heq_wp
    have hth := henv.2.2.2.1
    have hcp_eq := mkWhpParams_fst c U V w n_max
    have hh := fastMemHdrs hrep
    rw [hcp_eq, wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth,
      hh.bktCount_read b hb] at hcur_lt0
    obtain ⟨_, hins_lt, rm, hv_r⟩ := hcoll_fn (hh.rebCollision.symm.trans hmc0)
    have hcur_tot : cur < totalLocalCoordsWhp n_max := hcur_lt0.trans_le hcnt_le
    have hbp_cur : capFrontWhp n_max ≤ cur → fs.backPtr b (cur - capFrontWhp n_max) <
        poolSizeWhp n_max := fun hcf => hbp_v _ (by omega)
    obtain ⟨hcs_st, hcs_res, _, _⟩ := readHdrProg_large_spec c U V w n_max (base := base)
      (hdrOff := hdrRebCandSalt) (by decide) (s := s)
    rw [hh.rebCandSalt] at hcs_res
    obtain ⟨hfp_st, hfp_res, _, _⟩ :=
      fpAtGenProg_spec henv hseed hrep hb hcur_tot hbp_cur (salt := fs.rebCandSalt) (s := s)
    obtain ⟨hrs_st, hrs_res, _, _⟩ := readRebSliceIdxGenProg_spec henv hb hrep (s := s)
    have hfp_lt := fpAt_lt θ fs fs.rebCandSalt b cur
    obtain ⟨hbl_st, _, _, _⟩ := btreeLookupGenProg_spec henv hrIdx hins_lt.le
      (hrep.slice_rep hrIdx) hv_r hfp_lt (s := s)
    simp only [hcp_eq, hcs_st, hcs_res, hfp_st, hfp_res, hrs_st, hrs_res, hbl_st,
      wp_large_M hth] at *
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact hb
    | exact ⟨c, U, V, w, n_max, θ, fs, henv, rfl, hseed, hrep, fun p _ => hq_all p, hb, hcur_tot,
        hbp_cur⟩
    | exact ⟨c, U, V, w, n_max, fs.rebInsCount, fs.slices (fs.rebSliceIdx b), rm,
        henv, rfl, hrIdx, hins_lt.le, hrep.slice_rep hrIdx, hv_r, hfp_lt⟩
    | exact ⟨c, U, V, w, n_max, θ, fs, rm, henv, rfl, hseed, hrep, hrIdx, hfp_lt,
        hcur_tot, hins_lt, hv_r⟩

/-- In-bounds branch (`cur < bktCount b`) of `rebScanOneProg` (`d = (((wp, base), b), cur)`). -/
@[irreducible] private def rebScanInBoundsProg :
    ((WhpParams × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((wp, base), b), cur) => do
    let z1 ← pure 1
    let z2 ← pure 2
    let st ← readFastLocGenProg (((wp.1, base), b), cur)
    let oldEp ← readOldEpProg base
    let tagOld ← pure (z2 + oldEp)
    if st = z1 ∨ st = tagOld then
      rebScanInsertCoordProg (((wp, base), b), cur)
    else
      let cur1 ← pure (cur + 1)
      writeHdrProg ((base, hdrRebScanCursor), cur1)

private theorem realizes_rebScanInBounds :
    Realizes .exact rebScanInBoundsProg
      (WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w (((wp, base), b), cur) s =>
        RebScanOnePre w (((wp, base), b), ()) s ∧
        s.mem (base + hdrRebCollision) = 0 ∧
        cur = s.mem (base + hdrRebScanCursor) ∧
        cur < readPacked (base + wpOffBktMeta wp.1) (wpGlobalPtrBits wp.1) (wpW wp.1)
          s.mem (16 * b))
      (fun _ _ => 0) := by
  unfold rebScanInBoundsProg
  realize [realizes_readFastLocGen, realizes_readOldEp, realizes_rebScanInsertCoord,
    realizes_writeHdr]
  all_goals
    rcases d with ⟨⟨⟨wp, base⟩, b⟩, cur⟩
    simp only [Prod.mk.eta] at *
    have hInsPre := And.intro h.1 (And.intro h.2.1 h.2.2.2)
    obtain ⟨⟨c, U, V, w₀, n_max, θ, fs, henv, heq_wp, hseed, hrep, hb, hce_or, hrIdx,
      hcnt_le, hq_all, hbp_v, hcoll_fn⟩, hmc0, hcur_eq0, hcur_lt0⟩ := h
    obtain rfl := henv.2.2.1
    subst heq_wp
    have hth := henv.2.2.2.1
    have h2w := henv.two_le_w
    have hh := fastMemHdrs hrep
    have hcp_eq := mkWhpParams_fst c U V w n_max
    rw [hcp_eq, wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth,
      hh.bktCount_read b hb] at hcur_lt0
    obtain ⟨hcur_n, _, _, _⟩ := hcoll_fn (hh.rebCollision.symm.trans hmc0)
    rw [hh.rebScanCursor] at hcur_eq0
    have hcur_tot : cur < totalLocalCoordsWhp n_max := hcur_lt0.trans_le hcnt_le
    obtain ⟨hrl_st, _, _, _⟩ := readFastLocGenProg_spec henv hb hcur_tot hrep (s := s)
    obtain ⟨hro_st, hro_res, _, _⟩ := readOldEpProg_spec (w := w)
      (F := base + largeSpaceWhp c U V w n_max)
      (Nat.add_lt_add_left ((by decide : hdrCurEp < 32).trans_le
        (headerWords_le_largeSpaceWhp c U V w n_max)) base) hce_or hh.curEp (s := s)
    have hfit_old : Fits w (2 + fs.oldEp) :=
      (Nat.add_le_add_left (by rcases hce_or with hc | hc <;> simp [FastState.oldEp, hc] :
        fs.oldEp ≤ 1) 2).trans_lt
        ((by decide : 3 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos h2w))
    rw [← hcp_eq] at hrl_st
    simp only [hrl_st, hro_st, hro_res] at *
    first
    | exact hInsPre.1
    | exact hInsPre.2.1
    | exact hInsPre.2.2
    | exact henv.fits_const (by decide)
    | exact h2w
    | exact hfit_old
    | exact henv.fits_of_le_n_max (by omega)
    | exact henv.fits_hdr_addr (by decide)
    | (simp only [hcp_eq, wp_large_M hth, wp_large_totalLoc hth]
       first | exact ⟨c, U, V, w, n_max, henv, rfl⟩ | exact hb | exact hcur_tot)

/-- Single coordinate step of Stage-2 candidate-salt scan (`p = (((wp, base), b), ())`). -/
def rebScanOneProg : ((WhpParams × ℕ) × ℕ) × Unit → Memory.Prog Unit
  | (((wp, base), b), _) => do
    let z0 ← pure 0
    let addrC ← pure (base + hdrRebCollision)
    let coll ← Memory.read addrC
    if coll = z0 then
      let cur ← readHdrProg (base, hdrRebScanCursor)
      let cnt ← readBktFieldGenProg (((wp.1, base), b), z0)
      if cur < cnt then
        rebScanInBoundsProg (((wp, base), b), cur)
      else
        let cur1 ← pure (cur + 1)
        writeHdrProg ((base, hdrRebScanCursor), cur1)
    else
      pure ()

private theorem memoryCost_rebScanOneProg_pos (p : ((WhpParams × ℕ) × ℕ) × Unit)
    (s : Memory.State) :
    1 ≤ memoryCost (rebScanOneProg p) s := by
  rcases p with ⟨⟨⟨wp, base⟩, b⟩, ⟨⟩⟩
  unfold rebScanOneProg
  simp only [pure_bind, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]
  change 1 ≤ 1 + _
  omega

private theorem realizes_rebScanOne :
    Realizes .exact rebScanOneProg
      (WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × Unit))
      (WordEncoding.encode (α := Unit))
      RebScanOnePre
      (fun _ _ => 0) := by
  unfold rebScanOneProg
  realize [realizes_readHdr, realizes_readBktFieldGen, realizes_rebScanInBounds, realizes_writeHdr]
  all_goals
    rcases d with ⟨⟨⟨wp, base⟩, b⟩, ⟨⟩⟩
    simp only [Prod.mk.eta] at *
    have hPre := h
    dsimp only [RebScanOnePre] at h
    obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, heq_wp, hseed, hrep, hb, hce_or, hrIdx,
      hcnt_le, hq_all, hbp_v, hcoll_fn⟩ := h
    obtain rfl := henv.2.2.1
    subst heq_wp
    have hth := henv.2.2.2.1
    have hh := fastMemHdrs hrep
    have hcp_eq := mkWhpParams_fst c U V w n_max
    obtain ⟨hcur_st, hcur_res, _, _⟩ := readHdrProg_large_spec c U V w n_max (base := base)
      (hdrOff := hdrRebScanCursor) (by decide) (s := s)
    obtain ⟨h0_st, h0_res, _, _⟩ :=
      readBktFieldGenProg_spec henv hb (by decide : 0 < 10) hrep (s := s)
    have hcs_m a (t : Memory.State) : (Memory.spec 0).clientState t (Memory.read a) = t := rfl
    have hcr_m a (t : Memory.State) :
        (Memory.spec 0).clientResult t (Memory.read a) = t.mem a := rfl
    rw [← hcp_eq] at h0_st h0_res
    simp only [hcs_m, hcr_m, hcur_st, hcur_res, h0_st, h0_res, getBktField] at *
    first
    | done
    | exact hPre
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | assumption
    | decide
    | (simp only [hcp_eq, wp_large_M hth]
       first | exact ⟨c, U, V, w, n_max, henv, rfl⟩ | exact hb)
    | rwa [hcp_eq, wp_large_offBktMeta hth, wp_large_globalPtrBits hth, wp_large_w hth,
        hh.bktCount_read b hb]
    | (have hcur_n := (hcoll_fn (hh.rebCollision.symm.trans (by assumption))).1
       rw [hh.rebScanCursor]
       exact henv.fits_of_le_n_max (by omega))

/-- Bucket and epoch invariants preserved across each Stage-2 scan step. -/
private structure RebScanInv (U n_max b : ℕ) (fs : FastState) : Prop where
  curEp_or : fs.curEp = 0 ∨ fs.curEp = 1
  rebSliceIdx_lt : fs.rebSliceIdx b < 3 * numBucketsWhp n_max
  bktCount_le : fs.bktCount b ≤ totalLocalCoordsWhp n_max
  quot_lt : ∀ p, fs.quotArr p < 2 ^ quotBitsWhp U n_max
  backPtr_lt : ∀ k < fs.bktCount b - capFrontWhp n_max, fs.backPtr b k < poolSizeWhp n_max

private theorem RebScanInv.of_fields {U n_max b : ℕ} {fs fs' : FastState}
    (h : RebScanInv U n_max b fs)
    (h1 : fs'.curEp = fs.curEp := by rfl) (h2 : fs'.rebSliceIdx b = fs.rebSliceIdx b := by rfl)
    (h3 : fs'.bktCount b = fs.bktCount b := by rfl) (h4 : fs'.quotArr = fs.quotArr := by rfl)
    (h5 : fs'.backPtr = fs.backPtr := by rfl) :
    RebScanInv U n_max b fs' :=
  ⟨h1 ▸ h.curEp_or, h2 ▸ h.rebSliceIdx_lt, h3 ▸ h.bktCount_le, h4 ▸ h.quot_lt,
    h3 ▸ h5 ▸ h.backPtr_lt⟩

private theorem rebScanOneProg_fastStep {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hinv : RebScanInv U n_max b fs)
    (hcoll_fn : fs.rebCollision = 0 →
      fs.rebScanCursor < n_max ∧
      fs.rebInsCount < 8 * (slabScale n_max) ^ 12 ∧
      ∃ rm, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b)) rm)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := rebScanOneProg (((mkWhpParams c U V w n_max, base), b), ())
    let s' := (Memory.spec 0).clientState s prog
    let fs1 := rebScanSteps c U n_max θ b 1 fs
    memoryCost prog s ≤ 2 * hashEvalCostWhp c + 2740 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ fs1 s s' ∧
    RebScanInv U n_max b fs1 ∧
    (fs1.rebCollision = 0 →
      fs.rebCollision = 0 ∧
      fs1.rebScanCursor = fs.rebScanCursor + 1 ∧
      fs1.rebInsCount ≤ fs.rebInsCount + 1 ∧
      ∃ rm1, ValidWhpSlice n_max fs1.rebInsCount (fs1.slices (fs1.rebSliceIdx b)) rm1) := by
  have hth := henv.2.2.2.1
  have hh := fastMemHdrs hrep
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  have hwp1 := mkWhpParams_fst c U V w n_max
  set wp := mkWhpParams c U V w n_max
  set cp := mkWhpCoreParams c U V w n_max
  let F := base + largeSpaceWhp c U V w n_max
  have hc : CostBoundedStep w F s (Memory.read (base + hdrRebCollision)) s fs.rebCollision 1 :=
    .memRead (by dsimp [hdrRebCollision]; omega) hh.rebCollision
  dsimp only [rebScanSteps]
  by_cases hcnz : fs.rebCollision ≠ 0
  · rw [ite_eq_left hcnz]
    have hrun : CostBoundedStep w F s (rebScanOneProg (((wp, base), b), ())) s () (1 + 0) := by
      simp only [rebScanOneProg, pure_bind]
      exact hc.bind (.if_neg hcnz (.pure s ()))
    have ⟨hmc, hvp, hst⟩ := hrun.elim (C' := 2 * hashEvalCostWhp c + 2740) (by omega)
      (FastStateStep.refl hseed hrep)
    exact ⟨hmc, hvp, hst, hinv, fun h0 => absurd h0 hcnz⟩
  · rw [ite_eq_right hcnz]
    have hc0 : fs.rebCollision = 0 := Classical.not_not.mp hcnz
    obtain ⟨hcur_n, hins_lt, rm, hv_r⟩ := hcoll_fn hc0
    set cur := fs.rebScanCursor
    have hro := CostBoundedStep.of (readOldEpProg_spec (w := w) (F := F)
      (by dsimp [hdrCurEp]; omega) hinv.curEp_or hh.curEp (s := s))
    have liftPrefix {s' : Memory.State} {C : ℕ} (hBr : CostBoundedStep w F s
        (if cur < fs.bktCount b then rebScanInBoundsProg (((wp, base), b), cur)
         else writeHdrProg ((base, hdrRebScanCursor), cur + 1)) s' () C) :
        CostBoundedStep w F s (rebScanOneProg (((wp, base), b), ())) s' () (1 + (1 + (2 + C))) := by
      simp only [rebScanOneProg, hwp1, pure_bind]
      exact hc.bind (.if_pos hc0
        (((CostBoundedStep.of (readHdrProg_large_spec c U V w n_max (base := base)
          (hdrOff := hdrRebScanCursor) (by decide) (s := s))).weaken hh.rebScanCursor le_rfl).bind
          ((CostBoundedStep.of (readBktFieldGenProg_spec henv hb (by decide : 0 < 10)
            hrep (s := s))).bind hBr)))
    by_cases hcond : cur < fs.bktCount b ∧
        (fs.locState b cur = 1 ∨ fs.locState b cur = 2 + fs.oldEp)
    · rw [ite_eq_left hcond]
      obtain ⟨hcur_lt, hst_act⟩ := hcond
      have hcur_tot : cur < totalLocalCoordsWhp n_max := hcur_lt.trans_le hinv.bktCount_le
      set fp := fs.fpAt c U n_max θ fs.rebCandSalt b cur
      have hfp_lt := fpAt_lt θ fs fs.rebCandSalt b cur
      have liftInsert {s' : Memory.State} {C : ℕ} (htail : CostBoundedStep w F s
          (if (match rm fp with | some v => (1, v) | none => (0, 0)).1 = 1 then
            writeHdrProg ((base, hdrRebCollision), 1)
           else rebScanCommitNoneProg ((((cp, base), fs.rebSliceIdx b), fp), cur)) s' () C) :
          CostBoundedStep w F s (rebScanOneProg (((wp, base), b), ())) s' ()
            (1 + (1 + (2 + (2 + (1 + (1 + (2 * hashEvalCostWhp c + 4 + (4 + (262 + C))))))))) := by
        refine liftPrefix (.if_pos hcur_lt ?_)
        simp only [rebScanInBoundsProg, rebScanInsertCoordProg, hwp1, pure_bind]
        exact (CostBoundedStep.of (readFastLocGenProg_spec henv hb hcur_tot hrep (s := s))).bind
          (hro.bind (.if_pos hst_act
            (((CostBoundedStep.of (readHdrProg_large_spec c U V w n_max (base := base)
              (hdrOff := hdrRebCandSalt) (by decide) (s := s))).weaken hh.rebCandSalt le_rfl).bind
              ((CostBoundedStep.of_readOnly (fpAtGenProg_spec henv hseed hrep hb hcur_tot
                (fun hcf => hinv.backPtr_lt _ (by omega)) (salt := fs.rebCandSalt) (s := s))).bind
                ((CostBoundedStep.of (readRebSliceIdxGenProg_spec henv hb hrep (s := s))).bind
                  ((CostBoundedStep.of_readOnly (btreeLookupGenProg_spec henv hinv.rebSliceIdx_lt
                    hins_lt.le (hrep.slice_rep hinv.rebSliceIdx_lt) hv_r hfp_lt (s := s))).bind
                    htail))))))
      cases hlk : btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
          (fs.slices (fs.rebSliceIdx b)) fp with
      | some v_old =>
        have hwc := writeHdrStep (fs := fs) henv (by decide) (henv.fits_const (by decide))
          (fun h => absurd h (by decide)) hseed hrep (hdrOff := hdrRebCollision) (val := 1) (s := s)
        have ⟨hmc, hvp, hst⟩ := (liftInsert (by
          rw [(hv_r.lookup_eq hth hins_lt.le hfp_lt).symm.trans hlk]
          exact .if_pos rfl (CostBoundedStep.mk rfl rfl hwc.1 hwc.2.1))).elim
          (C' := 2 * hashEvalCostWhp c + 2740) (by omega) hwc.2.2
        exact ⟨hmc, hvp, hst, hinv.of_fields, fun h0 => by cases h0⟩
      | none =>
        obtain ⟨hcn_mc, hcn_vp, hcn_step⟩ := rebScanCommitNoneProg_fastStep henv
          hinv.rebSliceIdx_lt hfp_lt hcur_tot hins_lt hv_r hseed hrep (s := s)
        have ⟨hmc, hvp, hst⟩ := (liftInsert (by
          rw [(hv_r.lookup_eq hth hins_lt.le hfp_lt).symm.trans hlk]
          exact .if_neg (by decide) (CostBoundedStep.mk rfl rfl hcn_mc hcn_vp))).elim
          (C' := 2 * hashEvalCostWhp c + 2740) (by omega) hcn_step
        exact ⟨hmc, hvp, hst, hinv.of_fields,
          fun _ => ⟨hc0, rfl, le_rfl, Function.update rm fp (some cur), by
            simpa only [FastState.rebSliceIdx, FastState.rebRole, Function.update_self] using
              (hv_r.insert_spec hth hins_lt.le hfp_lt (loc_lt_two_pow_valLaneBits hcur_tot)).2⟩⟩
    · rw [ite_eq_right hcond]
      have hw := writeHdrStep (fs := fs) henv (by decide) (henv.fits_of_le_n_max (by omega))
        (fun h => absurd h (by decide)) hseed hrep
        (hdrOff := hdrRebScanCursor) (val := cur + 1) (s := s)
      have ⟨hmc, hvp, hst⟩ := (liftPrefix (C := 4) (by
        by_cases hcur_lt : cur < fs.bktCount b
        · refine .if_pos hcur_lt ?_
          simp only [rebScanInBoundsProg, hwp1, pure_bind]
          exact ((CostBoundedStep.of (readFastLocGenProg_spec henv hb
            (hcur_lt.trans_le hinv.bktCount_le) hrep (s := s))).bind
            (hro.bind (.if_neg (fun h => hcond ⟨hcur_lt, h⟩)
              (CostBoundedStep.mk rfl rfl hw.1 hw.2.1)))).mono
        · exact .if_neg hcur_lt (CostBoundedStep.mk rfl rfl hw.1 hw.2.1).mono)).elim
        (C' := 2 * hashEvalCostWhp c + 2740) (by omega) hw.2.2
      exact ⟨hmc, hvp, hst, hinv.of_fields, fun _ => ⟨hc0, rfl, Nat.le_succ _, rm, hv_r⟩⟩

/-- Parameter-free `iterate` wrapper for `rebScanOneProg` (`p = ((((wp, base), b), ()), k)`). -/
@[irreducible] def rebScanLoopGenProg : (((WhpParams × ℕ) × ℕ) × Unit) × ℕ → Memory.Prog Unit
  | ((d, u), k) => iterate rebScanOneProg d k u

/-- `Realizes .exact` certificate for `rebScanLoopGenProg`. -/
theorem realizes_rebScanLoopGen :
    Realizes .exact rebScanLoopGenProg
      (WordEncoding.encode (α := (((WhpParams × ℕ) × ℕ) × Unit) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((d, u), k) s => iterationSafe rebScanOneProg RebScanOnePre w d k u s)
      (fun _ _ => 0) := by
  unfold rebScanLoopGenProg
  exact Realizes.iterate₀
    (WordEncoding.encode (α := (WhpParams × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
    realizes_rebScanOne memoryCost_rebScanOneProg_pos

private theorem rebScanSteps_one_trans {c U n_max : ℕ} (θ : SeedWhp c U n_max) (b k : ℕ)
    (fs : FastState) :
    rebScanSteps c U n_max θ b (k + 1) fs =
      rebScanSteps c U n_max θ b k (rebScanSteps c U n_max θ b 1 fs) := by
  dsimp only [rebScanSteps]
  by_cases hc : fs.rebCollision ≠ 0
  · rw [ite_eq_left hc, ite_eq_left hc]
    cases k with
    | zero => rfl
    | succ k' => dsimp only [rebScanSteps]; exact (ite_eq_left hc).symm
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- Iteration cost and `FastStateStep` specification for `rebScanLoopGenProg`. -/
theorem rebScanLoop_spec {c U V w n_max base b : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (hb : b < numBucketsWhp n_max)
    (θ : SeedWhp c U n_max) :
    let d := ((mkWhpParams c U V w n_max, base), b)
    ∀ k (fs : FastState) (s : Memory.State),
      (fs.curEp = 0 ∨ fs.curEp = 1) →
      fs.rebSliceIdx b < 3 * numBucketsWhp n_max →
      fs.bktCount b ≤ totalLocalCoordsWhp n_max →
      (∀ p, fs.quotArr p < 2 ^ quotBitsWhp U n_max) →
      (∀ idx < fs.bktCount b - capFrontWhp n_max, fs.backPtr b idx < poolSizeWhp n_max) →
      (fs.rebCollision = 0 →
        fs.rebScanCursor + k ≤ n_max ∧
        fs.rebInsCount + k ≤ 8 * (slabScale n_max) ^ 12 ∧
        ∃ rm, ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b)) rm) →
      SeedWhpMemRep base c U w n_max θ s.mem →
      FastMemRep base c U V w n_max fs s.mem →
      let prog := rebScanLoopGenProg ((d, ()), k)
      let s' := (Memory.spec 0).clientState s prog
      iterationSafe rebScanOneProg RebScanOnePre w d k () s ∧
      memoryCost prog s ≤ k * (2 * hashEvalCostWhp c + 2740) ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
      FastStateStep base c U V w n_max θ (rebScanSteps c U n_max θ b k fs) s s' := by
  intro d k fs s hce hrIdx hcnt hq_all hbp_v hcoll hseed hrep
  -- `J r () t`: `r` steps remain from `t`, which represents a state `fs'` reaching the target.
  let J : ℕ → Unit → Memory.State → Prop := fun r _ t => ∃ fs',
    rebScanSteps c U n_max θ b r fs' = rebScanSteps c U n_max θ b k fs ∧
    FastStateStep base c U V w n_max θ fs' s t ∧
    RebScanInv U n_max b fs' ∧
    (fs'.rebCollision = 0 →
      fs'.rebScanCursor + r ≤ n_max ∧ fs'.rebInsCount + r ≤ 8 * (slabScale n_max) ^ 12 ∧
      ∃ rm, ValidWhpSlice n_max fs'.rebInsCount (fs'.slices (fs'.rebSliceIdx b)) rm)
  have hJ : ∀ r t, J (r + 1) () t →
      RebScanOnePre w (d, ()) t ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) t (rebScanOneProg (d, ())) ∧
      memoryCost (rebScanOneProg (d, ())) t ≤ 2 * hashEvalCostWhp c + 2740 ∧
      J r () ((Memory.spec 0).clientState t (rebScanOneProg (d, ()))) := by
    rintro r t ⟨fs', heq, hst, hinv', hcoll'⟩
    have hcoll1 : fs'.rebCollision = 0 →
        fs'.rebScanCursor < n_max ∧
        fs'.rebInsCount < 8 * (slabScale n_max) ^ 12 ∧
        ∃ rm, ValidWhpSlice n_max fs'.rebInsCount (fs'.slices (fs'.rebSliceIdx b)) rm := by
      intro hc0
      obtain ⟨h1, h2, rm, hv⟩ := hcoll' hc0
      exact ⟨by omega, by omega, rm, hv⟩
    obtain ⟨hmc1, hvp1, hstep1, hinv1, hnext1⟩ :=
      rebScanOneProg_fastStep henv hb hinv' hcoll1 hst.2.1 hst.2.2.1 (s := t)
    refine ⟨⟨c, U, V, w, n_max, θ, fs', henv, rfl, hst.2.1, hst.2.2.1, hb, hinv'.curEp_or,
      hinv'.rebSliceIdx_lt, hinv'.bktCount_le, hinv'.quot_lt, hinv'.backPtr_lt, hcoll1⟩,
      hvp1, hmc1, rebScanSteps c U n_max θ b 1 fs', by rw [← rebScanSteps_one_trans]; exact heq,
      hst.trans hstep1, hinv1, fun hc1 => ?_⟩
    obtain ⟨hc0, hcur1, hins1, rm1, hv1⟩ := hnext1 hc1
    obtain ⟨hcur_k, hins_k, _⟩ := hcoll' hc0
    exact ⟨by omega, by omega, rm1, hv1⟩
  have hJk : J k () s := ⟨fs, rfl, FastStateStep.refl hseed hrep,
    ⟨hce, hrIdx, hcnt, hq_all, hbp_v⟩, hcoll⟩
  obtain ⟨hsafe, hvp, hmc, fs', hfs', hstep, -⟩ :=
    validProg_iterate_potential (body := rebScanOneProg) (safe := RebScanOnePre)
      (B := 2 * hashEvalCostWhp c + 2740) J (fun _ _ => 0) (fun r () t h => hJ r t h) hJk
  rw [Nat.add_zero, Nat.add_zero, Nat.mul_comm] at hmc
  obtain rfl : fs' = rebScanSteps c U n_max θ b k fs := hfs'
  unfold rebScanLoopGenProg
  exact ⟨hsafe, hmc, hvp, hstep⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.EpochTickInternal

end
