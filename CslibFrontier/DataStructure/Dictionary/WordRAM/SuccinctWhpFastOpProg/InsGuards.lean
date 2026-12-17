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

/-!
# Fast Insertion Read-Only Pre-Check Guards

Read-only `Memory.Prog` subroutines evaluating Guard 1 (bucket capacity & pool free stack), Guard 2
(`rKey` collisions in `buf curEp` / `buf oldEp`), live-slice fingerprint collision status, and
Guard 3 (`buf curEp` collision capacity).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insCheckCapPoolGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insCheckRKeyGuardsGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insReadFpLiveGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insCheckFpCapOptGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insCheckCapPoolGenProg_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insCheckRKeyGuardsGenProg_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insReadFpLiveGenProg_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.insCheckFpCapOptGenProg_spec`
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

/-- Guard 1 (`insCheckCapPoolGenProg`): check `totalLocalCoordsWhp ≤ X ∨ (cf ≤ X ∧ poolFreeTop = 0)`
without mutating memory, returning `(0, 0)` if rejected or `(1, X)` if accepted. -/
@[irreducible] def insCheckCapPoolGenProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((cp, base), b) => do
    let z0 ← pure 0
    let z1 ← pure 1
    let X ← readBktFieldGenProg (((cp, base), b), z0)
    let top ← readHdrProg (base, hdrPoolFreeTop)
    if wpTotalLoc cp ≤ X ∨ (wpCapFront cp ≤ X ∧ top = z0) then
      pure (z0, z0)
    else
      pure (z1, X)

theorem realizes_insCheckCapPoolGen :
    Realizes .exact insCheckCapPoolGenProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((cp, base), b) _ => WhpLargeEnvGen w cp base ∧ b < wpM cp)
      (fun _ _ => 0) := by
  let D := (WhpCoreParams × ℕ) × ℕ
  let wBase : Wire (fun d : D => d.1.2) := Wire.fst.projSnd
  have h0 := Wire.pureConst (ε := D) 0
  have h1 := Wire.pureConst (ε := D × ℕ) 1
  have h2 := (((Wire.fst (α := D) (β := ℕ)).liftFst (β := ℕ)).prod
    ((Wire.snd (α := D) (β := ℕ)).liftFst (β := ℕ))).realizes realizes_readBktFieldGen
  have h3 := (((wBase.liftFst (β := ℕ)).liftFst (β := ℕ)).liftFst (β := ℕ)).appConst
    hdrPoolFreeTop realizes_readHdr
  let D4 := (((D × ℕ) × ℕ) × ℕ) × ℕ
  let wZ0 : Wire (fun d : D4 => d.1.1.1.2) := Wire.snd.liftFst.liftFst.liftFst
  let wZ1 : Wire (fun d : D4 => d.1.1.2) := Wire.snd.liftFst.liftFst
  let wX : Wire (fun d : D4 => d.1.2) := Wire.snd.liftFst
  let wCp : Wire (fun d : D4 => d.1.1.1.1.1.1) :=
    Wire.fst.projFst.liftFst.liftFst.liftFst.liftFst
  have hRet0 := (wZ0.prod wZ0).pureWire
  have hRet1 := (wZ1.prod wX).pureWire
  have hBr := Wire.branchLe (show Wire (fun d : D4 => d.1.1.1.1.1.1 26) from wCp.wordAt 26) wX hRet0
    (Wire.branchLe (show Wire (fun d : D4 => d.1.1.1.1.1.1 24) from wCp.wordAt 24) wX
      (Wire.snd.branchEq wZ0 hRet0 hRet1) hRet1)
  refine ((h0.bind₀ (h1.bind₀ (h2.bind₀ (h3.bind₀ hBr)))).congr fun ⟨⟨cp, base⟩, b⟩ => by
    unfold insCheckCapPoolGenProg
    dsimp only [wpTotalLoc, wpCapFront]
    refine congrArg (PFunctor.FreeM.bind (pure 0)) (funext fun z0 =>
      congrArg (PFunctor.FreeM.bind (pure 1)) (funext fun z1 =>
        congrArg (PFunctor.FreeM.bind _) (funext fun X =>
          congrArg (PFunctor.FreeM.bind _) (funext fun top => by
            by_cases htl : cp 26 ≤ X <;> by_cases hcf : cp 24 ≤ X <;>
              by_cases ht : top = z0 <;> simp [htl, hcf, ht]))))).consequence
    ?_ (fun _ _ => le_rfl)
  rintro w ⟨⟨cp, base⟩, b⟩ s _ _ ⟨⟨c, U, V, _, n_max, henv, rfl⟩, hb⟩
  cases henv.2.2.1
  have hst0 : (Memory.spec 0).clientState s (pure 0) = s := rfl
  have hst1 : (Memory.spec 0).clientState s (pure 1) = s := rfl
  simp only [clientResult_pure_whp, hst0, hst1]
  exact ⟨henv.fits_const (by decide), henv.fits_const (by decide),
    ⟨⟨c, U, V, w, n_max, henv, rfl⟩, hb, by decide⟩,
    ⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩, by split_ifs⟩

theorem insCheckCapPoolGenProg_spec {c U V w n_max base b : ℕ}
    {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := insCheckCapPoolGenProg ((mkWhpCoreParams c U V w n_max, base), b)
    let X := fs.bktCount b
    let cf := capFrontWhp n_max
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if totalLocalCoordsWhp n_max ≤ X ∨ (cf ≤ X ∧ fs.poolFreeTop = 0) then (0, 0) else (1, X)) ∧
    memoryCost prog s ≤ 3 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hth := henv.2.2.2.1
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  obtain ⟨hc0_st, hc0_res, hc0_mc, hc0_vp⟩ :=
    readBktFieldGenProg_spec henv hb (by decide : 0 < 10) hrep (s := s)
  simp only [getBktField] at hc0_res
  obtain ⟨ht_st, ht_res, ht_mc, ht_vp⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrPoolFreeTop) (s := s) (by decide)
  rw [hrep.header.poolFreeTop] at ht_res
  dsimp only
  unfold insCheckCapPoolGenProg
  dsimp only
  simp only [wp_large_totalLoc hth, wp_large_capFront hth, pure_bind]
  exact CostBoundedStep.toSpec (.bind ⟨hc0_st, hc0_res, hc0_mc.le, hc0_vp⟩ <|
    .bind ⟨ht_st, ht_res, ht_mc.le, ht_vp⟩ <| .ite (.pure _ _) (.pure _ _)) rfl

/-- Guard 2 (`insCheckRKeyGuardsGenProg`): return `0` if `rKey` collides in `buf curEp` or active
`buf oldEp`, else `1` (`d = ((cp, base), rKey)`). -/
@[irreducible] def insCheckRKeyGuardsGenProg :
    (WhpCoreParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((cp, base), rKey) => do
    let curEp ← readHdrProg (base, hdrCurEp)
    let cLk ← bufLookupGenProg (((cp, base), curEp), rKey)
    let stg ← readHdrProg (base, hdrRebStage)
    let oldEp ← readOldEpProg base
    if cLk.1 = 1 then
      pure 0
    else if stg ≤ 3 then do
      let oLk ← bufLookupGenProg (((cp, base), oldEp), rKey)
      if oLk.1 = 1 then pure 0 else pure 1
    else
      pure 1

theorem realizes_insCheckRKeyGuardsGen :
    Realizes .exact insCheckRKeyGuardsGenProg
      (WordEncoding.encode (α := (WhpCoreParams × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((cp, base), _) s =>
        ∃ (c U V w₀ n_max : ℕ) (fs : FastState) (curMap : ℕ → Option (ℕ × ℕ)),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          (fs.curEp = 0 ∨ fs.curEp = 1) ∧
          ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) curMap ∧
          (fs.rebStage ≤ 3 →
            ∃ oldMap, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap))
      (fun _ _ => 0) := by
  let D := (WhpCoreParams × ℕ) × ℕ
  let wBase : Wire (fun d : D => d.1.2) := Wire.fst.projSnd
  have h1 := wBase.appConst hdrCurEp realizes_readHdr
  have h2 := (((Wire.fst (α := D) (β := ℕ)).projFst.prod Wire.snd).prod
    (Wire.fst (α := D) (β := ℕ)).projSnd).realizes realizes_bufLookupGen
  let D2 := (D × ℕ) × (ℕ × (ℕ × ℕ))
  let wD2 : Wire (fun d : D2 => d.1.1) := Wire.fst.liftFst
  have h3 := (wBase.comp wD2).appConst hdrRebStage realizes_readHdr
  have h4 := ((wBase.comp wD2).liftFst (β := ℕ)).realizes realizes_readOldEp
  let D4 := (D2 × ℕ) × ℕ
  let wD4 : Wire (fun d : D4 => d.1.1.1.1) := wD2.liftFst.liftFst
  have hOLk := (((wD4.projFst.prod Wire.snd).prod wD4.projSnd)).realizes realizes_bufLookupGen
  have hOB := hOLk.bind₀ ((Wire.snd (α := D4) (β := ℕ × (ℕ × ℕ))).projFst.branchEqConst 1
    (Wire.pureConst 0) (Wire.pureConst 1))
  have hBr := ((Wire.snd (α := D × ℕ) (β := ℕ × (ℕ × ℕ))).projFst.liftFst.liftFst).branchEqConst 1
    (Wire.pureConst 0) (Wire.bindConst 3 (Wire.branchLe
      (Wire.snd (α := D2) (β := ℕ)).liftFst.liftFst Wire.snd
      (Wire.fst.realizes hOB) (Wire.fst.realizes (Wire.pureConst 1))))
  refine ((h1.bind₀ (h2.bind₀ (h3.bind₀ (h4.bind₀ hBr)))).congr fun ⟨⟨cp, base⟩, rKey⟩ => by
    unfold insCheckRKeyGuardsGenProg
    rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨⟨cp, base⟩, rKey⟩ s _ _ h
  obtain ⟨c, U, V, _, n_max, fs, curMap, henv, rfl, hrep, hce, hv_cur, hbo_fn⟩ := h
  cases henv.2.2.1
  have h2w := henv.two_le_w
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  have hold_or : fs.oldEp = 0 ∨ fs.oldEp = 1 := by
    rcases hce with hc | hc <;> simp [FastState.oldEp, hc]
  obtain ⟨hce_st, hce_res, _, _⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrCurEp) (s := s) (by decide)
  rw [hrep.header.curEp] at hce_res
  obtain ⟨hc_st, _, _, _⟩ :=
    bufLookupGenProg_spec henv hce (hrep.buf_rep hce) hv_cur (rKey := rKey) (s := s)
  obtain ⟨hst_st, hst_res, _, _⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrRebStage) (s := s) (by decide)
  rw [hrep.header.rebStage] at hst_res
  obtain ⟨hro_st, hro_res, _, _⟩ := readOldEpProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (by dsimp [hdrCurEp]; omega) hce
      hrep.header.curEp (s := s)
  simp only [hce_st, hce_res, hc_st, hst_st, hst_res, hro_st, hro_res]
  refine ⟨⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩,
    ⟨c, U, V, w, n_max, fs.buf fs.curEp, curMap, henv, rfl, hce, hrep.buf_rep hce, hv_cur⟩,
    ⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩,
    ⟨h2w, henv.fits_hdr_addr (by decide)⟩, henv.fits_const (by decide), ?_⟩
  by_cases h1 : ((Memory.spec 0).clientResult s
      (bufLookupGenProg (((mkWhpCoreParams c U V w n_max, base), fs.curEp), rKey))).1 = 1
  · exact (ite_eq_left h1).symm ▸ henv.fits_const (by decide)
  · rw [ite_eq_right h1]
    refine ⟨henv.fits_const (by decide), ?_⟩
    by_cases hle3 : fs.rebStage ≤ 3
    · rw [ite_eq_left hle3]
      obtain ⟨oldMap, hv_old⟩ := hbo_fn hle3
      exact ⟨⟨c, U, V, w, n_max, fs.buf fs.oldEp, oldMap, henv, rfl, hold_or,
          hrep.buf_rep hold_or, hv_old⟩,
        henv.fits_const (by decide), by split_ifs <;> exact henv.fits_const (by decide)⟩
    · exact (ite_eq_right hle3).symm ▸ henv.fits_const (by decide)

theorem insCheckRKeyGuardsGenProg_spec {c U V w n_max base rKey : ℕ}
    {fs : FastState} {curMap : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hce : fs.curEp = 0 ∨ fs.curEp = 1)
    (hv_cur : ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) curMap)
    (hbo_fn : fs.rebStage ≤ 3 →
      ∃ oldMap, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := insCheckRKeyGuardsGenProg ((mkWhpCoreParams c U V w n_max, base), rKey)
    let bad : Prop :=
      (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey).isSome ∨
        (fs.rebStage ≤ 3 ∧
          (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey).isSome)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (if bad then 0 else 1) ∧
    memoryCost prog s ≤ 4 * cTabWhp c + 19 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  have hold_or : fs.oldEp = 0 ∨ fs.oldEp = 1 := by
    rcases hce with hc | hc <;> simp [FastState.oldEp, hc]
  obtain ⟨hce_st, hce_res, hce_mc, hce_vp⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrCurEp) (s := s) (by decide)
  rw [hrep.header.curEp] at hce_res
  obtain ⟨hc_st, hc_res, hc_mc, hc_vp⟩ :=
    bufLookupGenProg_spec henv hce (hrep.buf_rep hce) hv_cur (rKey := rKey) (s := s)
  obtain ⟨hst_st, hst_res, hst_mc, hst_vp⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrRebStage) (s := s) (by decide)
  rw [hrep.header.rebStage] at hst_res
  obtain ⟨hro_st, hro_res, hro_mc, hro_vp⟩ := readOldEpProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (by dsimp [hdrCurEp]; omega) hce
      hrep.header.curEp (s := s)
  dsimp only
  unfold insCheckRKeyGuardsGenProg
  dsimp only
  refine CostBoundedStep.toSpec (C := 1 + ((2 * cTabWhp c + 8) + (1 + (1 + (2 * cTabWhp c + 8)))))
    (.bind ⟨hce_st, hce_res, hce_mc.le, hce_vp⟩ <| .bind ⟨hc_st, hc_res, hc_mc, hc_vp⟩ <|
      .bind ⟨hst_st, hst_res, hst_mc.le, hst_vp⟩ <| .bind ⟨hro_st, hro_res, hro_mc.le, hro_vp⟩ ?_)
    rfl
  cases hc : bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey with
  | some p =>
    simpa only [Option.isSome_some, true_or, ↓reduceIte] using
      (CostBoundedStep.pure s 0).mono (Nat.zero_le (2 * cTabWhp c + 8))
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_or, zero_ne_one, ↓reduceIte]
    by_cases hle3 : fs.rebStage ≤ 3
    · obtain ⟨oldMap, hv_old⟩ := hbo_fn hle3
      obtain ⟨ho_st, ho_res, ho_mc, ho_vp⟩ :=
        bufLookupGenProg_spec henv hold_or (hrep.buf_rep hold_or) hv_old (rKey := rKey) (s := s)
      rw [ite_eq_left hle3]
      refine CostBoundedStep.mono (C := (2 * cTabWhp c + 8) + 0)
        (.bind ⟨ho_st, ho_res, ho_mc, ho_vp⟩ ?_) (by omega)
      cases ho : bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey <;>
        simpa [hle3, ho] using (CostBoundedStep.pure s _ : CostBoundedStep _ _ s _ s _ 0)
    · simpa only [hle3, false_and, ↓reduceIte] using
        (CostBoundedStep.pure s 1).mono (Nat.zero_le (2 * cTabWhp c + 8))

/-- Read `(hasFpCollision, (fp, liveSliceIdx b))` for key `u` without mutating memory. -/
@[irreducible] def insReadFpLiveGenProg :
    (WhpParams × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | ((wp, base), (b, u_val)) => do
    let si ← readLiveSaltIdxGenProg ((wp.1, base), b)
    let hrt ← mkHashRtGenProg (wp, base)
    let fp ← fpOfSaltOptRtProg ((hrt, si.1), u_val)
    let lk ← btreeLookupGenProg (((wp.1, base), si.2), fp)
    pure (lk.1, (fp, si.2))

theorem realizes_insReadFpLiveGen :
    Realizes .exact insReadFpLiveGenProg
      (WordEncoding.encode (α := (WhpParams × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w ((wp, base), (b, _)) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (lm : ℕ → Option ℕ),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          fs.liveRole b < 3 ∧
          fs.liveInsCount b ≤ 8 * (slabScale n_max) ^ 12 ∧
          ValidWhpSlice n_max (fs.liveInsCount b) (fs.slices (fs.liveSliceIdx b)) lm)
      (fun _ _ => 0) := by
  let D := (WhpParams × ℕ) × (ℕ × ℕ)
  let wCp : Wire (fun d : D => d.1.1.1) := Wire.fst.projFst.projFst
  let wBase : Wire (fun d : D => d.1.2) := Wire.fst.projSnd
  have h1 := ((wCp.prod wBase).prod Wire.snd.projFst).realizes realizes_readLiveSaltIdxGen
  have h2 := (Wire.fst (α := D) (β := ℕ × ℕ)).projFst.realizes realizes_mkHashRtGen
  let D2 := (D × (ℕ × ℕ)) × HashRt
  let wD2 : Wire (fun d : D2 => d.1.1) := Wire.fst.liftFst
  let wSi2 : Wire (fun d : D2 => d.1.2.2) := (Wire.snd (α := D) (β := ℕ × ℕ)).projSnd.liftFst
  have h3 := ((Wire.snd.prod (Wire.snd (α := D) (β := ℕ × ℕ)).projFst.liftFst).prod
    wD2.projSnd.projSnd).realizes realizes_fpOfSaltOptRt
  have h4 := ((((wCp.comp wD2).liftFst.prod (wBase.comp wD2).liftFst).prod wSi2.liftFst).prod
    Wire.snd).realizes realizes_btreeLookupGen
  have h5 := ((Wire.snd (α := D2 × ℕ) (β := ℕ × ℕ)).projFst.prod
    ((Wire.snd (α := D2) (β := ℕ)).liftFst.prod wSi2.liftFst.liftFst)).pureWire
  refine ((h1.bind₀ (h2.bind₀ (h3.bind₀ (h4.bind₀ h5)))).congr fun ⟨⟨wp, base⟩, ⟨b, u_val⟩⟩ => by
    unfold insReadFpLiveGenProg
    rfl).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨⟨wp, base⟩, ⟨b, u_val⟩⟩ s _ _ h
  obtain ⟨c, U, V, _, n_max, θ, fs, lm, henv, rfl, hseed, hrep, hb, hlr, hins, hv_sl⟩ := h
  cases henv.2.2.1
  have hth := henv.2.2.2.1
  have hcp_eq : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hrs_st, hrs_res, _, _⟩ := readLiveSaltIdxGenProg_spec henv hb hrep (s := s)
  obtain ⟨hmh_st, hmh_res, _, _⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) hth s
  obtain ⟨hfp_st, hfp_res, _, _⟩ :=
    fpOfSaltOptRtProg_spec (salt := fs.bktSalt b) (kv := u_val) henv hseed (s := s)
  have hlIdx : fs.liveSliceIdx b < 3 * numBucketsWhp n_max := by
    dsimp only [FastState.liveSliceIdx]; omega
  have hfp_lt := fpOfSaltOpt_lt c U n_max (fs.bktSalt b) u_val θ.fp
  simp only [hcp_eq, hrs_st, hrs_res, hmh_st, hmh_res, hfp_st, hfp_res]
  exact ⟨⟨c, U, V, w, n_max, fs, henv, rfl, hrep, hb, hlr⟩, trivial,
    ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩,
    ⟨c, U, V, w, n_max, fs.liveInsCount b, fs.slices (fs.liveSliceIdx b), lm,
      henv, rfl, hlIdx, hins, hrep.slice_rep hlIdx, hv_sl, hfp_lt⟩, trivial⟩

theorem insReadFpLiveGenProg_spec {c U V w n_max base b : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {lm : ℕ → Option ℕ} {s : Memory.State} (u : Fin U)
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hb : b < numBucketsWhp n_max) (hlr : fs.liveRole b < 3)
    (hins : fs.liveInsCount b ≤ 8 * (slabScale n_max) ^ 12)
    (hv_sl : ValidWhpSlice n_max (fs.liveInsCount b) (fs.slices (fs.liveSliceIdx b)) lm) :
    let prog := insReadFpLiveGenProg ((mkWhpParams c U V w n_max, base), (b, u.val))
    let fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
    let lIdx := fs.liveSliceIdx b
    let hasCol := (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices lIdx) fp).isSome
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (if hasCol then 1 else 0, (fp, lIdx)) ∧
    memoryCost prog s ≤ hashEvalCostWhp c + 266 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hth := henv.2.2.2.1
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  set fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
  have hfp_eq : (if hs : fs.bktSalt b < sMaxWhp c n_max then
      if hu : u.val < U then fpHash c U n_max θ.fp ⟨fs.bktSalt b, hs⟩ ⟨u.val, hu⟩ else 0
     else 0) = fp := by simp [fp, fpOfSalt, u.isLt]
  obtain ⟨hrs_st, hrs_res, hrs_mc, hrs_vp⟩ := readLiveSaltIdxGenProg_spec henv hb hrep (s := s)
  obtain ⟨hmh_st, hmh_res, hmh_mc, hmh_vp⟩ :=
    mkHashRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max) (base := base) hth s
  obtain ⟨hfp_st, hfp_res, hfp_mc, hfp_vp⟩ :=
    fpOfSaltOptRtProg_spec (salt := fs.bktSalt b) (kv := u.val) henv hseed (s := s)
  rw [hfp_eq] at hfp_res
  have hfp_lt : fp < 2 ^ fpBitsWhp n_max := hfp_eq ▸ fpOfSaltOpt_lt c U n_max _ _ θ.fp
  have hlIdx : fs.liveSliceIdx b < 3 * numBucketsWhp n_max := by
    dsimp only [FastState.liveSliceIdx]; omega
  obtain ⟨hbt_st, hbt_res, hbt_mc, hbt_vp⟩ :=
    btreeLookupGenProg_spec henv hlIdx hins (hrep.slice_rep hlIdx) hv_sl hfp_lt (s := s)
  rw [← hv_sl.lookup_eq hth hins hfp_lt] at hbt_res
  dsimp only
  unfold insReadFpLiveGenProg
  dsimp only
  rw [hwp1]
  refine CostBoundedStep.toSpec
    (.bind ⟨hrs_st, hrs_res, hrs_mc.le, hrs_vp⟩ <| .bind ⟨hmh_st, hmh_res, hmh_mc.le, hmh_vp⟩ <|
      .bind ⟨hfp_st, hfp_res, hfp_mc, hfp_vp⟩ <| .bind ⟨hbt_st, hbt_res, hbt_mc, hbt_vp⟩ <|
      .pure _ _) ?_
  cases btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
    (fs.slices (fs.liveSliceIdx b)) fp <;> rfl

/-- Guard 3 wrapper (`d = (((cp, base), hasCol), rKey)`). -/
@[irreducible] def insCheckFpCapOptGenProg :
    ((WhpCoreParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((cp, base), hasCol), rKey) => do
    if hasCol = 1 then do
      let curEp ← readHdrProg (base, hdrCurEp)
      let ev ← bufEverPresentGenProg (((cp, base), curEp), rKey)
      let ia ← if curEp = 0 then readHdrProg (base, hdrBuf0ItemAlloc)
               else readHdrProg (base, hdrBuf1ItemAlloc)
      if ev = 0 ∧ wpBufItemCap cp ≤ ia then pure 0 else pure 1
    else
      pure 1

theorem realizes_insCheckFpCapOptGen :
    Realizes .exact insCheckFpCapOptGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (((cp, base), _), _) s =>
        ∃ (c U V w₀ n_max : ℕ) (fs : FastState) (curMap : ℕ → Option (ℕ × ℕ)),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          (fs.curEp = 0 ∨ fs.curEp = 1) ∧
          ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) curMap)
      (fun _ _ => 0) := by
  let D := ((WhpCoreParams × ℕ) × ℕ) × ℕ
  let wCpBase : Wire (fun d : D => d.1.1) := Wire.fst.projFst
  let wBase : Wire (fun d : D => d.1.1.2) := wCpBase.projSnd
  have h1 := wBase.appConst hdrCurEp realizes_readHdr
  have h2 := ((wCpBase.liftFst.prod Wire.snd).prod
    (Wire.fst (α := D) (β := ℕ)).projSnd).realizes realizes_bufEverPresentGen
  have h3 := ((Wire.snd (α := D) (β := ℕ)).liftFst (β := ℕ)).branchEqConst 0
    (((wBase.liftFst (β := ℕ)).liftFst (β := ℕ)).appConst hdrBuf0ItemAlloc realizes_readHdr)
    (((wBase.liftFst (β := ℕ)).liftFst (β := ℕ)).appConst hdrBuf1ItemAlloc realizes_readHdr)
  have h4 := ((Wire.snd (α := D × ℕ) (β := ℕ)).liftFst (β := ℕ)).branchEqConst 0
    (Wire.branchLe (show Wire (fun d : ((D × ℕ) × ℕ) × ℕ => d.1.1.1.1.1.1 21) from
      (((wCpBase.projFst.liftFst (β := ℕ)).liftFst (β := ℕ)).liftFst (β := ℕ)).wordAt 21) Wire.snd
      (Wire.pureConst 0) (Wire.pureConst 1)) (Wire.pureConst 1)
  have hBr := (Wire.fst (α := (WhpCoreParams × ℕ) × ℕ) (β := ℕ)).projSnd.branchEqConst 1
    (h1.bind₀ (h2.bind₀ (h3.bind₀ h4))) (Wire.pureConst 1)
  refine (hBr.congr fun ⟨⟨⟨cp, base⟩, hasCol⟩, rKey⟩ => by
    unfold insCheckFpCapOptGenProg
    dsimp only [wpBufItemCap]
    by_cases hc : hasCol = 1
    · simp only [hc, ↓reduceIte]
      refine congrArg (PFunctor.FreeM.bind _) (funext fun curEp =>
        congrArg (PFunctor.FreeM.bind _) (funext fun ev => by
          by_cases he0 : curEp = 0
          all_goals
            simp only [he0, ↓reduceIte]
            exact congrArg (PFunctor.FreeM.bind _) (funext fun ia => by
              by_cases he : ev = 0 <;> by_cases hcap : cp 21 ≤ ia <;> simp [he, hcap])))
    · simp only [hc, ↓reduceIte]).consequence ?_ (fun _ _ => le_rfl)
  rintro w ⟨⟨⟨cp, base⟩, hasCol⟩, rKey⟩ s _ _ h
  obtain ⟨c, U, V, _, n_max, fs, curMap, henv, rfl, hrep, hce, hv_cur⟩ := h
  cases henv.2.2.1
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  obtain ⟨hce_st, hce_res, _, _⟩ := readHdrProg_large_spec c U V w n_max
    (base := base) (hdrOff := hdrCurEp) (s := s) (by decide)
  rw [hrep.header.curEp] at hce_res
  obtain ⟨hev_st, _, _, _⟩ :=
    bufEverPresentGenProg_spec henv hce (hrep.buf_rep hce) hv_cur (rKey := rKey) (s := s)
  refine ⟨henv.fits_const (by decide), ?_⟩
  by_cases hc : hasCol = 1
  · rw [ite_eq_left hc]
    refine ⟨⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩, ?_⟩
    simp only [hce_st, hce_res, hev_st]
    refine ⟨⟨c, U, V, w, n_max, fs.buf fs.curEp, curMap, henv, rfl, hce, hrep.buf_rep hce, hv_cur⟩,
      ⟨henv.fits_const (by decide), by
        split_ifs <;> exact ⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide)⟩⟩,
      henv.fits_const (by decide), by split_ifs <;> exact henv.fits_const (by decide)⟩
  · exact (ite_eq_right hc).symm ▸ henv.fits_const (by decide)

theorem insCheckFpCapOptGenProg_spec {c U V w n_max base rKey : ℕ}
    {fs : FastState} {curMap : ℕ → Option (ℕ × ℕ)} {s : Memory.State} (hasFpCollision : Bool)
    (henv : WhpLargeEnv c U V w n_max w base)
    (hce : fs.curEp = 0 ∨ fs.curEp = 1)
    (hv_cur : ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) curMap)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let hasCol := if hasFpCollision then 1 else 0
    let prog := insCheckFpCapOptGenProg (((mkWhpCoreParams c U V w n_max, base), hasCol), rKey)
    let bad3 : Prop :=
      hasFpCollision ∧
        !bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey ∧
        2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (if bad3 then 0 else 1) ∧
    memoryCost prog s ≤ 2 * cTabWhp c + 5 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hth := henv.2.2.2.1
  have h32_sp := headerWords_le_largeSpaceWhp c U V w n_max
  dsimp only
  unfold insCheckFpCapOptGenProg
  dsimp only
  cases hasFpCollision with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_and, memoryCost_pure]
    exact ⟨rfl, rfl, Nat.zero_le _, validProg_pure _⟩
  | true =>
    simp only [↓reduceIte, true_and, wp_large_bufItemCap hth]
    obtain ⟨hce_st, hce_res, hce_mc, hce_vp⟩ := readHdrProg_large_spec c U V w n_max
      (base := base) (hdrOff := hdrCurEp) (s := s) (by decide)
    rw [hrep.header.curEp] at hce_res
    obtain ⟨hev_st, hev_res, hev_mc, hev_vp⟩ :=
      bufEverPresentGenProg_spec henv hce (hrep.buf_rep hce) hv_cur (rKey := rKey) (s := s)
    obtain ⟨_, _, _, hmIa, _⟩ := hrep.buf_rep hce
    obtain ⟨hi_st, hi_res, hi_mc, hi_vp⟩ := readHdrProg_spec (w := w)
      (F := base + largeSpaceWhp c U V w n_max) (base := base)
      (hdrOff := if fs.curEp = 0 then hdrBuf0ItemAlloc else hdrBuf1ItemAlloc)
      (by split_ifs <;> dsimp [hdrBuf0ItemAlloc, hdrBuf1ItemAlloc] <;> omega) (s := s)
    have h_r : (if (if bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey
          then 1 else 0) = 0 ∧ 2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc then 0 else 1) =
        (if (!bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey) = true ∧
          2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc then 0 else 1) := by
      cases bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey <;> simp
    refine CostBoundedStep.toSpec (C := 1 + ((2 * cTabWhp c + 2) + (1 + 0)))
      (.bind ⟨hce_st, hce_res, hce_mc.le, hce_vp⟩ <| .bind ⟨hev_st, hev_res, hev_mc, hev_vp⟩ ?_) h_r
    have h : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
        (readHdrProg (base, if fs.curEp = 0 then hdrBuf0ItemAlloc else hdrBuf1ItemAlloc)) s
        (fs.buf fs.curEp).itemAlloc 1 := ⟨hi_st, hi_res.trans hmIa, hi_mc.le, hi_vp⟩
    by_cases hc0 : fs.curEp = 0
    all_goals
      simp only [hc0, ↓reduceIte] at h ⊢
      exact .bind h (.ite (.pure _ _) (.pure _ _))

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
