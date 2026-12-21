/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg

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

private theorem readHdrStep {c U V w n_max base hdrOff val : ℕ} {s : Memory.State}
    (hoff : hdrOff < 32) (hval : s.mem (base + hdrOff) = val) :
    CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (readHdrProg (base, hdrOff)) s val 1 :=
  (CostBoundedStep.of (readHdrProg_large_spec c U V w n_max hoff)).weaken hval

private theorem readOldEpStep {c U V w n_max base : ℕ} {fs : FastState} {s : Memory.State}
    (hce : fs.curEp = 0 ∨ fs.curEp = 1) (hrep : FastMemRep base c U V w n_max fs s.mem) :
    CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (readOldEpProg base) s fs.oldEp 1 :=
  CostBoundedStep.of (readOldEpProg_spec
    (Nat.add_lt_add_left ((by decide : hdrCurEp < 32).trans_le
      (headerWords_le_largeSpaceWhp c U V w n_max)) base) hce hrep.header.curEp)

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
  unfold insCheckCapPoolGenProg
  realize [realizes_readBktFieldGen, realizes_readHdr] cases ⟨⟨cp, base⟩, b⟩
  all_goals
    obtain ⟨⟨c, U, V, _, n_max, henv, rfl⟩, _⟩ := h
    obtain rfl := henv.2.2.1
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)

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
  unfold insCheckCapPoolGenProg
  simp only [wp_large_totalLoc hth, wp_large_capFront hth, pure_bind]
  exact CostBoundedStep.toSpec
    ((CostBoundedStep.readBkt henv hb (by decide : 0 < 10) hrep).bind <|
      (readHdrStep (by decide) hrep.header.poolFreeTop).bind <|
      .ite (.pure _ _) (.pure _ _)) rfl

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
  unfold insCheckRKeyGuardsGenProg
  realize [realizes_readHdr, realizes_bufLookupGen, realizes_readOldEp] cases ⟨⟨cp, base⟩, rKey⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, fs, curMap, henv, rfl, hrep, hce, hv_cur, hbo_fn⟩ := h
    obtain rfl := henv.2.2.1
    first
    | exact henv.two_le_w
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | (have hce_s := readHdrStep (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
         (by decide) hrep.header.curEp (s := s)
       first
       | (rw [hce_s.clientState_eq, hce_s.clientResult_eq]
          exact ⟨c, U, V, w, n_max, fs.buf fs.curEp, curMap, henv, rfl, hce,
            hrep.buf_rep hce, hv_cur⟩)
       | (have hc_s := CostBoundedStep.of_readOnly
            (bufLookupGenProg_spec henv hce (hrep.buf_rep hce) hv_cur (rKey := rKey) (s := s))
          have hst_s := readHdrStep (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
            (by decide) hrep.header.rebStage (s := s)
          have hro_s := readOldEpStep hce hrep (s := s)
          simp only [hce_s.clientState_eq, hce_s.clientResult_eq, hc_s.clientState_eq,
            hst_s.clientState_eq, hst_s.clientResult_eq, hro_s.clientState_eq,
            hro_s.clientResult_eq] at *
          obtain ⟨oldMap, hv_old⟩ := hbo_fn (by omega)
          have ho := FastState.oldEp_or hce
          exact ⟨c, U, V, w, n_max, fs.buf fs.oldEp, oldMap, henv, rfl, ho,
            hrep.buf_rep ho, hv_old⟩))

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
  unfold insCheckRKeyGuardsGenProg
  refine CostBoundedStep.toSpec (C := 1 + ((2 * cTabWhp c + 8) + (1 + (1 + (2 * cTabWhp c + 8)))))
    ((readHdrStep (by decide) hrep.header.curEp).bind <|
      (CostBoundedStep.of_readOnly
        (bufLookupGenProg_spec henv hce (hrep.buf_rep hce) hv_cur)).bind <|
      (readHdrStep (by decide) hrep.header.rebStage).bind <|
      (readOldEpStep hce hrep).bind ?_) rfl
  cases bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey with
  | some _ =>
    rw [ite_eq_left rfl]
    exact .weaken (.pure s 0) (by simp)
  | none =>
    rw [ite_eq_right (by decide)]
    by_cases hle3 : fs.rebStage ≤ 3
    · rw [ite_eq_left hle3]
      obtain ⟨oldMap, hv_old⟩ := hbo_fn hle3
      have ho := FastState.oldEp_or hce
      exact .weaken
        ((CostBoundedStep.of_readOnly
          (bufLookupGenProg_spec henv ho (hrep.buf_rep ho) hv_old)).bind <|
        .ite (.pure s 0) (.pure s 1))
        (by cases bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey <;> simp [hle3])
    · rw [ite_eq_right hle3]
      exact .weaken (.pure s 1) (by simp [hle3])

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
  unfold insReadFpLiveGenProg
  realize [realizes_readLiveSaltIdxGen, realizes_mkHashRtGen, realizes_fpOfSaltOptRt,
    realizes_btreeLookupGen] cases ⟨⟨wp, base⟩, ⟨b, u_val⟩⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, θ, fs, lm, henv, rfl, hseed, hrep, hb, hlr, hins, hv_sl⟩ := h
    obtain rfl := henv.2.2.1
    have hrs := readLiveSaltIdxGenProg_spec henv hb hrep (s := s)
    have hmh := mkHashRtGenProg_spec (U := U) (V := V) (w := w) (base := base) henv.2.2.2.1 s
    have hfp := fpOfSaltOptRtProg_spec (salt := fs.bktSalt b) (kv := u_val) henv hseed (s := s)
    have hlIdx : fs.liveSliceIdx b < 3 * numBucketsWhp n_max := by
      dsimp only [FastState.liveSliceIdx]
      omega
    simp only [mkWhpParams_fst, hrs.1, hrs.2.1, hmh.1, hmh.2.1, hfp.1, hfp.2.1] at *
    first
    | exact ⟨c, U, V, w, n_max, fs, henv, rfl, hrep, hb, hlr⟩
    | exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩
    | exact ⟨c, U, V, w, n_max, fs.liveInsCount b, fs.slices (fs.liveSliceIdx b), lm,
        henv, rfl, hlIdx, hins, hrep.slice_rep hlIdx, hv_sl, fpOfSaltOpt_lt c U n_max _ _ θ.fp⟩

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
  have hfp_eq : (if hs : fs.bktSalt b < sMaxWhp c n_max then
      if hu : u.val < U then fpHash c U n_max θ.fp ⟨fs.bktSalt b, hs⟩ ⟨u.val, hu⟩ else 0
     else 0) = fpOfSalt c U n_max θ.fp (fs.bktSalt b) u := by simp [fpOfSalt, u.isLt]
  have hfp_lt := hfp_eq ▸ fpOfSaltOpt_lt c U n_max (fs.bktSalt b) u.val θ.fp
  have hlIdx : fs.liveSliceIdx b < 3 * numBucketsWhp n_max := by
    dsimp only [FastState.liveSliceIdx]
    omega
  have hbt := CostBoundedStep.of_readOnly
    (btreeLookupGenProg_spec henv hlIdx hins (hrep.slice_rep hlIdx) hv_sl hfp_lt (s := s))
  rw [← hv_sl.lookup_eq henv.2.2.2.1 hins hfp_lt] at hbt
  unfold insReadFpLiveGenProg
  simp only [mkWhpParams_fst]
  refine CostBoundedStep.toSpec
    ((CostBoundedStep.of (readLiveSaltIdxGenProg_spec henv hb hrep)).bind <|
      (CostBoundedStep.of (mkHashRtGenProg_spec henv.2.2.2.1 s)).bind <|
      ((CostBoundedStep.of_readOnly (fpOfSaltOptRtProg_spec henv hseed)).weaken hfp_eq
        le_rfl).bind <|
      hbt.bind <| .pure _ _) ?_
  cases btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
    (fs.slices (fs.liveSliceIdx b)) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) u) <;> rfl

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
  unfold insCheckFpCapOptGenProg
  realize [realizes_readHdr, realizes_bufEverPresentGen] cases ⟨⟨⟨cp, base⟩, hasCol⟩, rKey⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, fs, curMap, henv, rfl, hrep, hce, hv_cur⟩ := h
    obtain rfl := henv.2.2.1
    first
    | exact henv.fits_const (by decide)
    | exact henv.fits_hdr_addr (by decide)
    | (have hce_s := readHdrStep (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
         (by decide) hrep.header.curEp (s := s)
       rw [hce_s.clientState_eq, hce_s.clientResult_eq]
       exact ⟨c, U, V, w, n_max, fs.buf fs.curEp, curMap, henv, rfl, hce, hrep.buf_rep hce,
         hv_cur⟩)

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
  unfold insCheckFpCapOptGenProg
  dsimp only
  cases hasFpCollision with
  | false =>
    rw [ite_eq_right (by decide)]
    exact CostBoundedStep.toSpec (.pure s 1) (by simp)
  | true =>
    obtain ⟨_, _, _, hmIa, _⟩ := hrep.buf_rep hce
    simp only [↓reduceIte, true_and, wp_large_bufItemCap henv.2.2.2.1]
    refine CostBoundedStep.toSpec (r := if (if bufEverPresent (cTabWhp c) (bCharWhp n_max)
        (fs.buf fs.curEp) rKey then 1 else 0) = 0 ∧
        2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc then 0 else 1)
      (C := 1 + ((2 * cTabWhp c + 2) + (1 + 0)))
      ((readHdrStep (by decide) hrep.header.curEp).bind <|
        (CostBoundedStep.of_readOnly
          (bufEverPresentGenProg_spec henv hce (hrep.buf_rep hce) hv_cur)).bind ?_)
      (by cases bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey <;> simp)
    rcases hce with h | h <;> rw [h] at hmIa ⊢ <;>
      exact (readHdrStep (by decide) hmIa).bind (.ite (.pure s 0) (.pure s 1))

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
