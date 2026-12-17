/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.SlotArrays
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.HeaderBkt
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.LocPoolArrays
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.SliceBuf

/-!
# Fast Deletion Move-Last Info Reader, Buffer Relocation & Slot Copy

Sub-helpers for Substep 2 (`fastDeleteMoveLast`): reading `loc_last` metadata, updating
epoch-buffer back-pointers, and copying `(quotArr, valArr, locState)` into `loc_del`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delMoveBufGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delCopySlotGenProg`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delMoveReadInfoGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_delMoveBufGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delMoveBufGenProg_fastStep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_delCopySlotGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delCopySlotGenProg_fastStep`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.delMoveReadInfoGenProg_spec`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_delMoveReadInfoGen`
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.FeistelQuotient (valBits)
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Sub-helper 6.2a: relocate `(b, loc_last) → (b, loc_del)` in `buf 0` or `buf 1`. -/
@[irreducible] def delMoveBufGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((((cp, base), b), loc_del), (st_last, rKey_last)) => do
    let z0 ← pure 0
    let z1 ← pure 1
    let z2 ← pure 2
    let z3 ← pure 3
    if st_last = z2 then
      bufInsertGenProg ((((cp, base), z0), rKey_last), (b, loc_del))
    else if st_last = z3 then
      bufInsertGenProg ((((cp, base), z1), rKey_last), (b, loc_del))
    else
      pure ()

theorem realizes_delMoveBufGen :
    Realizes .exact delMoveBufGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), b), loc_del), (st_last, _)) s =>
        ∃ (c U V w₀ n_max : ℕ) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          loc_del < totalLocalCoordsWhp n_max ∧
          (st_last = 2 →
            (fs.buf 0).nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max ∧
            (fs.buf 0).itemAlloc < qEpochWhp n_max ∧
            ∃ m0, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf 0) m0) ∧
          (st_last = 3 →
            (fs.buf 1).nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max ∧
            (fs.buf 1).itemAlloc < qEpochWhp n_max ∧
            ∃ m1, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf 1) m1))
      (fun _ _ => 0) := by
  let D := (((WhpCoreParams × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)
  let wE := Wire.id (ε := (((D × ℕ) × ℕ) × ℕ) × ℕ)
  let wD := wE.projFst.projFst.projFst.projFst
  let wB := wD.projFst.projFst.projSnd
  let wLoc := wD.projFst.projSnd
  let wCpBase := wD.projFst.projFst.projFst
  let wRKey := wD.projSnd.projSnd
  let wSt := wD.projSnd.projFst
  let h0 := (((wCpBase.prod wE.projFst.projFst.projFst.projSnd).prod wRKey).prod
    (wB.prod wLoc)).realizes realizes_bufInsertGen
  let h1 := (((wCpBase.prod wE.projFst.projFst.projSnd).prod wRKey).prod
    (wB.prod wLoc)).realizes realizes_bufInsertGen
  let hAll := Wire.bindConst 0 <| Wire.bindConst 1 <| Wire.bindConst 2 <| Wire.bindConst 3 <|
    Wire.branchEq wSt wE.projFst.projSnd h0 (Wire.branchEq wSt wE.projSnd h1 Wire.pureUnit)
  refine (hAll.congr fun d => by
    rcases d with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _, _⟩
    unfold delMoveBufGenProg
    rfl).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨⟨cp, base⟩, b⟩, loc_del⟩, ⟨st_last, rKey_last⟩⟩
  obtain ⟨c, U, V, w₀, n_max, fs, henv, rfl, hrep, hb, hld, h2, h3⟩ := h
  obtain rfl := henv.2.2.1
  refine ⟨henv.fits_const (by decide), henv.fits_const (by decide), henv.fits_const (by decide),
    henv.fits_const (by decide), ?_⟩
  split_ifs with hs2 hs3
  · obtain ⟨hna0, hia0, m0, hv0⟩ := h2 hs2
    exact ⟨c, U, V, w, n_max, fs.buf 0, m0, henv, rfl, Or.inl rfl,
      hrep.buf_rep (Or.inl rfl), hv0, hna0, hia0, hb, hld⟩
  · obtain ⟨hna1, hia1, m1, hv1⟩ := h3 hs3
    exact ⟨c, U, V, w, n_max, fs.buf 1, m1, henv, rfl, Or.inr rfl,
      hrep.buf_rep (Or.inr rfl), hv1, hna1, hia1, hb, hld⟩

theorem delMoveBufGenProg_fastStep {c U V w n_max base b loc_del st_last rKey_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max) (hld : loc_del < totalLocalCoordsWhp n_max)
    (h2 : st_last = 2 →
      (fs.buf 0).nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max ∧
      (fs.buf 0).itemAlloc < qEpochWhp n_max ∧
      ∃ m0, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf 0) m0)
    (h3 : st_last = 3 →
      (fs.buf 1).nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max ∧
      (fs.buf 1).itemAlloc < qEpochWhp n_max ∧
      ∃ m1, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf 1) m1)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := delMoveBufGenProg
      ((((mkWhpCoreParams c U V w n_max, base), b), loc_del), (st_last, rKey_last))
    let s' := (Memory.spec 0).clientState s prog
    let buf2 :=
      if st_last = 2 then
        Function.update fs.buf 0
          (bufInsert (cTabWhp c) (bCharWhp n_max) (fs.buf 0) rKey_last b loc_del)
      else if st_last = 3 then
        Function.update fs.buf 1
          (bufInsert (cTabWhp c) (bCharWhp n_max) (fs.buf 1) rKey_last b loc_del)
      else fs.buf
    memoryCost prog s ≤ 20 * cTabWhp c + 24 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ { fs with buf := buf2 } s s' := by
  unfold delMoveBufGenProg
  simp only [pure_bind]
  split_ifs with hs2 hs3
  · obtain ⟨hna0, hia0, m0, hv0⟩ := h2 hs2
    exact bufInsertGenProg_fastStep henv (Or.inl rfl) hseed hrep hv0 hna0 hia0 hb hld
  · obtain ⟨hna1, hia1, m1, hv1⟩ := h3 hs3
    exact bufInsertGenProg_fastStep henv (Or.inr rfl) hseed hrep hv1 hna1 hia1 hb hld
  · exact ⟨Nat.zero_le _, validProg_pure _, FastStateStep.refl hseed hrep⟩

/-- Sub-helper 6.2d: copy `(quotArr[p_last], valArr[p_last], st_last)` into `(p_del, loc_del)`
(`d = ((((cp, base), b), (loc_del, loc_last)), st_last)`). -/
@[irreducible] def delCopySlotGenProg :
    (((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((((cp, base), b), (loc_del, loc_last)), st_last) => do
    let p_last ← physSlotGenProg (((cp, base), b), loc_last)
    let p_del ← physSlotGenProg (((cp, base), b), loc_del)
    let q_last ← readQuotGenProg ((cp, base), p_last)
    let v_last ← readValGenProg ((cp, base), p_last)
    writeQuotGenProg (((cp, base), p_del), q_last)
    writeValGenProg (((cp, base), p_del), v_last)
    writeFastLocGenProg ((((cp, base), b), loc_del), st_last)

theorem realizes_delCopySlotGen :
    Realizes .exact delCopySlotGenProg
      (WordEncoding.encode (α := (((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((((cp, base), b), (loc_del, loc_last)), _) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState),
          WhpLargeEnv c U V w₀ n_max w base ∧
          cp = mkWhpCoreParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          b < numBucketsWhp n_max ∧
          loc_del < loc_last ∧
          loc_last < totalLocalCoordsWhp n_max ∧
          (∀ k < loc_last + 1 - capFrontWhp n_max, fs.backPtr b k < poolSizeWhp n_max) ∧
          fs.quotArr (fs.physSlot n_max b loc_last) < 2 ^ quotBitsWhp U n_max ∧
          fs.valArr (fs.physSlot n_max b loc_last) < 2 ^ valBits V)
      (fun _ _ => 0) := by
  let w0 := Wire.id (ε := (((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ)
  let w1 := w0.liftFst (β := ℕ)
  let w2 := w1.liftFst (β := ℕ)
  let w3 := w2.liftFst (β := ℕ)
  let w4 := w3.liftFst (β := ℕ)
  let w5 := w4.liftFst (β := Unit)
  let w6 := w5.liftFst (β := Unit)
  let hAll := ((w0.projFst.projFst.prod w0.projFst.projSnd.projSnd).realizes
      realizes_physSlotGen).bind₀ <|
    ((w1.projFst.projFst.prod w1.projFst.projSnd.projFst).realizes
      realizes_physSlotGen).bind₀ <|
    ((w2.projFst.projFst.projFst.prod Wire.snd.liftFst).realizes
      realizes_readQuotGen).bind₀ <|
    ((w3.projFst.projFst.projFst.prod Wire.snd.liftFst.liftFst).realizes
      realizes_readValGen).bind₀ <|
    (((w4.projFst.projFst.projFst.prod Wire.snd.liftFst.liftFst).prod Wire.snd.liftFst).realizes
      realizes_writeQuotGen).bind₀ <|
    (((w5.projFst.projFst.projFst.prod Wire.snd.liftFst.liftFst.liftFst).prod
      Wire.snd.liftFst).realizes realizes_writeValGen).bind₀ <|
    ((w6.projFst.projFst.prod w6.projFst.projSnd.projFst).prod w6.projSnd).realizes
      realizes_writeFastLocGen
  refine (hAll.congr fun d => by
    rcases d with ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩
    unfold delCopySlotGenProg
    rfl).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨⟨cp, base⟩, b⟩, ⟨loc_del, loc_last⟩⟩, st_last⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, hcp, hseed, hrep, hb, hlt, hll, hbp, _, _⟩ := h
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have hld : loc_del < totalLocalCoordsWhp n_max := hlt.trans hll
  have hbp_l : capFrontWhp n_max ≤ loc_last →
      fs.backPtr b (loc_last - capFrontWhp n_max) < poolSizeWhp n_max := fun _ => hbp _ (by omega)
  have hbp_d : capFrontWhp n_max ≤ loc_del →
      fs.backPtr b (loc_del - capFrontWhp n_max) < poolSizeWhp n_max := fun _ => hbp _ (by omega)
  obtain ⟨hps1_st, hps1_res, hps1_lt, _, _⟩ := physSlotGenProg_spec henv hb hll hbp_l hrep (s := s)
  obtain ⟨_, hps2_res, hps2_lt, _, _⟩ := physSlotGenProg_spec henv hb hld hbp_d hrep (s := s)
  rw [← hcp] at hps1_st hps1_res hps2_res
  have hgen : WhpLargeEnvGen w cp base := ⟨c, U, V, w, n_max, henv, hcp⟩
  have hnMax : wpNMax cp = n_max := hcp ▸ wp_large_nMax hth
  dsimp only
  refine ⟨⟨c, U, V, w, n_max, fs, henv, hcp, hrep, hb, hll, hbp_l⟩, ?_⟩
  rw [hps1_st, hps1_res, hps2_res]
  exact ⟨⟨c, U, V, w, n_max, fs, henv, hcp, hrep, hb, hld, hbp_d⟩,
    ⟨hgen, hnMax ▸ hps1_lt⟩, ⟨hgen, hnMax ▸ hps1_lt⟩,
    ⟨hgen, hnMax ▸ hps2_lt⟩, ⟨hgen, hnMax ▸ hps2_lt⟩,
    hgen, (hcp ▸ wp_large_M hth) ▸ hb, (hcp ▸ wp_large_totalLoc hth) ▸ hld⟩

theorem delCopySlotGenProg_fastStep
    {c U V w n_max base b loc_del loc_last st_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hb : b < numBucketsWhp n_max)
    (hlt : loc_del < loc_last) (hll : loc_last < totalLocalCoordsWhp n_max)
    (hbp : ∀ k < loc_last + 1 - capFrontWhp n_max, fs.backPtr b k < poolSizeWhp n_max)
    (hq_lt : fs.quotArr (fs.physSlot n_max b loc_last) < 2 ^ quotBitsWhp U n_max)
    (hv_lt : fs.valArr (fs.physSlot n_max b loc_last) < 2 ^ valBits V)
    (hst_lt : st_last < 4)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := delCopySlotGenProg
      ((((mkWhpCoreParams c U V w n_max, base), b), (loc_del, loc_last)), st_last)
    let s' := (Memory.spec 0).clientState s prog
    let p_last := fs.physSlot n_max b loc_last
    let p_del := fs.physSlot n_max b loc_del
    memoryCost prog s ≤ 20 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with
        quotArr := Function.update fs.quotArr p_del (fs.quotArr p_last)
        valArr := Function.update fs.valArr p_del (fs.valArr p_last)
        locState := Function.update fs.locState b
          (Function.update (fs.locState b) loc_del st_last) } s s' := by
  set cp := mkWhpCoreParams c U V w n_max
  have hld : loc_del < totalLocalCoordsWhp n_max := hlt.trans hll
  obtain ⟨hps1_st, hps1_res, hps1_lt, hps1_mc, hps1_vp⟩ :=
    physSlotGenProg_spec henv hb hll (fun _ => hbp _ (by omega)) hrep (s := s)
  obtain ⟨hps2_st, hps2_res, hps2_lt, hps2_mc, hps2_vp⟩ :=
    physSlotGenProg_spec henv hb hld (fun _ => hbp _ (by omega)) hrep (s := s)
  obtain ⟨hrq_st, hrq_res, hrq_mc, hrq_vp⟩ := readQuotGenProg_spec henv hps1_lt hrep (s := s)
  obtain ⟨hrv_st, hrv_res, hrv_mc, hrv_vp⟩ := readValGenProg_spec henv hps1_lt hrep (s := s)
  obtain ⟨hwq_mc, hwq_vp, hwq_step⟩ :=
    writeQuotGenProg_fastStep henv hps2_lt hq_lt hseed hrep (s := s)
  set s1 := (Memory.spec 0).clientState s
    (writeQuotGenProg (((cp, base), fs.physSlot n_max b loc_del),
      fs.quotArr (fs.physSlot n_max b loc_last)))
  obtain ⟨hwv_mc, hwv_vp, hwv_step⟩ :=
    writeValGenProg_fastStep henv hps2_lt hv_lt hwq_step.2.1 hwq_step.2.2.1 (s := s1)
  set s2 := (Memory.spec 0).clientState s1
    (writeValGenProg (((cp, base), fs.physSlot n_max b loc_del),
      fs.valArr (fs.physSlot n_max b loc_last)))
  obtain ⟨hwl_mc, hwl_vp, hwl_step⟩ :=
    writeFastLocGenProg_fastStep henv hb hld hst_lt hwv_step.2.1 hwv_step.2.2.1 (s := s2)
  unfold delCopySlotGenProg
  exact CostBoundedStep.elim
    (.bind ⟨hps1_st, hps1_res, hps1_mc, hps1_vp⟩ <|
      .bind ⟨hps2_st, hps2_res, hps2_mc, hps2_vp⟩ <|
      .bind ⟨hrq_st, hrq_res, hrq_mc.le, hrq_vp⟩ <|
      .bind ⟨hrv_st, hrv_res, hrv_mc.le, hrv_vp⟩ <|
      .bind ⟨rfl, rfl, hwq_mc.le, hwq_vp⟩ <|
      .bind ⟨rfl, rfl, hwv_mc.le, hwv_vp⟩ ⟨rfl, rfl, hwl_mc.le, hwl_vp⟩)
    (by omega) ((hwq_step.trans hwv_step).trans hwl_step)

/-- Read `(st_last, (rKey_last, (fp_live_last, fp_cand_last)))` for `fastDeleteMoveLastGenProg`
without mutating memory. -/
@[irreducible] def delMoveReadInfoGenProg :
    ((WhpParams × ℕ) × ℕ) × ℕ → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | (((wp, base), b), loc_last) => do
    let st_last ← readFastLocGenProg (((wp.1, base), b), loc_last)
    let rKey_last ← rKeyAtGenProg (((wp, base), b), loc_last)
    let one ← pure 1
    let salt_b ← readBktFieldGenProg (((wp.1, base), b), one)
    let fp_l ← fpAtGenProg ((((wp, base), salt_b), b), loc_last)
    let hdr ← pure hdrRebCandSalt
    let cand ← readHdrProg (base, hdr)
    let fp_c ← fpAtGenProg ((((wp, base), cand), b), loc_last)
    pure (st_last, (rKey_last, (fp_l, fp_c)))

theorem delMoveReadInfoGenProg_spec {c U V w n_max base b loc_last : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hb : b < numBucketsWhp n_max)
    (hll : loc_last < totalLocalCoordsWhp n_max)
    (hbp_ll : capFrontWhp n_max ≤ loc_last →
      fs.backPtr b (loc_last - capFrontWhp n_max) < poolSizeWhp n_max) :
    let prog := delMoveReadInfoGenProg (((mkWhpParams c U V w n_max, base), b), loc_last)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (fs.locState b loc_last,
       (fs.rKeyAt c U n_max θ b loc_last,
        (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_last,
         fs.fpAt c U n_max θ fs.rebCandSalt b loc_last))) ∧
    memoryCost prog s ≤ 5 * hashEvalCostWhp c + 18 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr henv.2.2.2.1]
  obtain ⟨hst_l, hres_l, hmc_l, hvp_l⟩ := readFastLocGenProg_spec henv hb hll hrep (s := s)
  obtain ⟨hrk_st, hrk_res, hrk_mc, hrk_vp⟩ :=
    rKeyAtGenProg_spec henv hseed hrep hb hll hbp_ll (s := s)
  obtain ⟨hs1_st, hs1_res, hs1_mc, hs1_vp⟩ :=
    readBktFieldGenProg_spec henv hb (by decide : 1 < 10) hrep (s := s)
  simp only [getBktField] at hs1_res
  obtain ⟨hfp1_st, hfp1_res, hfp1_mc, hfp1_vp⟩ :=
    fpAtGenProg_spec henv hseed hrep hb hll hbp_ll (salt := fs.bktSalt b) (s := s)
  obtain ⟨hcs_st, hcs_res, hcs_mc, hcs_vp⟩ := readHdrProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (base := base) (hdrOff := hdrRebCandSalt)
    (by dsimp [hdrRebCandSalt, largeSpaceWhp]; omega) (s := s)
  rw [hrep.header.rebCandSalt] at hcs_res
  obtain ⟨hfp2_st, hfp2_res, hfp2_mc, hfp2_vp⟩ :=
    fpAtGenProg_spec henv hseed hrep hb hll hbp_ll (salt := fs.rebCandSalt) (s := s)
  have htot : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (delMoveReadInfoGenProg (((mkWhpParams c U V w n_max, base), b), loc_last)) s
      (fs.locState b loc_last,
       (fs.rKeyAt c U n_max θ b loc_last,
        (fs.fpAt c U n_max θ (fs.bktSalt b) b loc_last,
         fs.fpAt c U n_max θ fs.rebCandSalt b loc_last)))
      (5 * hashEvalCostWhp c + 18) := by
    unfold delMoveReadInfoGenProg
    simp only [hwp1, pure_bind]
    exact .mono (.bind ⟨hst_l, hres_l, hmc_l.le, hvp_l⟩ <|
      .bind ⟨hrk_st, hrk_res, hrk_mc, hrk_vp⟩ <|
      .bind ⟨hs1_st, hs1_res, hs1_mc.le, hs1_vp⟩ <|
      .bind ⟨hfp1_st, hfp1_res, hfp1_mc, hfp1_vp⟩ <|
      .bind ⟨hcs_st, hcs_res, hcs_mc.le, hcs_vp⟩ <|
      .bind ⟨hfp2_st, hfp2_res, hfp2_mc, hfp2_vp⟩ <|
      .pure _ _)
  exact ⟨htot.clientState_eq, htot.clientResult_eq, htot.memoryCost_le, htot.validProg⟩

theorem realizes_delMoveReadInfoGen :
    Realizes .exact delMoveReadInfoGenProg
      (WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      CoordHashPre
      (fun _ _ => 0) := by
  let w0 := Wire.id (ε := ((WhpParams × ℕ) × ℕ) × ℕ)
  let w1 := w0.liftFst (β := ℕ)
  let w2 := w1.liftFst (β := ℕ)
  let w3 := w2.liftFst (β := ℕ)
  let w4 := w3.liftFst (β := ℕ)
  let w5 := w4.liftFst (β := ℕ)
  let w6 := w5.liftFst (β := ℕ)
  let w7 := w6.liftFst (β := ℕ)
  let w8 := w7.liftFst (β := ℕ)
  let hAll :=
    ((((w0.projFst.projFst.projFst.projFst.prod w0.projFst.projFst.projSnd).prod
      w0.projFst.projSnd).prod w0.projSnd).realizes realizes_readFastLocGen).bind₀ <|
    (w1.realizes realizes_rKeyAtGen).bind₀ <|
    Wire.bindConst 1 <|
    ((((w3.projFst.projFst.projFst.projFst.prod w3.projFst.projFst.projSnd).prod
      w3.projFst.projSnd).prod Wire.snd).realizes realizes_readBktFieldGen).bind₀ <|
    ((((w4.projFst.projFst.prod Wire.snd).prod w4.projFst.projSnd).prod w4.projSnd).realizes
      realizes_fpAtGen).bind₀ <|
    Wire.bindConst hdrRebCandSalt <|
    ((w6.projFst.projFst.projSnd.prod Wire.snd).realizes realizes_readHdr).bind₀ <|
    ((((w7.projFst.projFst.prod Wire.snd).prod w7.projFst.projSnd).prod w7.projSnd).realizes
      realizes_fpAtGen).bind₀ <|
    (Wire.snd.liftFst.liftFst.liftFst.liftFst.liftFst.liftFst.liftFst.prod
      (Wire.snd.liftFst.liftFst.liftFst.liftFst.liftFst.liftFst.prod
        (Wire.snd.liftFst.liftFst.liftFst.prod Wire.snd))).pureWire
  refine (hAll.congr fun d => by
    rcases d with ⟨⟨⟨_, _⟩, _⟩, _⟩
    unfold delMoveReadInfoGenProg
    rfl).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨wp, base⟩, b⟩, loc_last⟩
  obtain ⟨c, U, V, w₀, n_max, θ, fs, henv, hwp, hseed, hrep, hq_all, hb, hll, hbp_ll⟩ := h
  obtain rfl := henv.2.2.1
  have hth := henv.2.2.2.1
  have hcp_eq : wp.1 = mkWhpCoreParams c U V w n_max := by
    simp [hwp, mkWhpParams, Nat.not_lt.mpr hth]
  obtain ⟨hst_l, _, _, _⟩ := readFastLocGenProg_spec henv hb hll hrep (s := s)
  obtain ⟨hrk_st, _, _, _⟩ := rKeyAtGenProg_spec henv hseed hrep hb hll hbp_ll (s := s)
  obtain ⟨hs1_st, hs1_res, _, _⟩ := readBktFieldGenProg_spec henv hb (by decide : 1 < 10)
    hrep (s := s)
  obtain ⟨hfp1_st, _, _, _⟩ :=
    fpAtGenProg_spec henv hseed hrep hb hll hbp_ll (salt := fs.bktSalt b) (s := s)
  obtain ⟨hcs_st, _, _, _⟩ := readHdrProg_spec (w := w)
    (F := base + largeSpaceWhp c U V w n_max) (base := base) (hdrOff := hdrRebCandSalt)
    (by
      dsimp [hdrRebCandSalt, largeSpaceWhp]
      omega) (s := s)
  rw [← hcp_eq] at hst_l hs1_st hs1_res
  rw [← hwp] at hrk_st hfp1_st
  have hch : CoordHashPre w (((wp, base), b), loc_last) s :=
    ⟨c, U, V, w, n_max, θ, fs, henv, hwp, hseed, hrep, hq_all, hb, hll, hbp_ll⟩
  have hgen : WhpLargeEnvGen w wp.1 base := ⟨c, U, V, w, n_max, henv, hcp_eq⟩
  have hM : b < wpM wp.1 := (hcp_eq ▸ wp_large_M hth) ▸ hb
  dsimp only
  refine ⟨⟨hgen, hM, (hcp_eq ▸ wp_large_totalLoc hth) ▸ hll⟩, ?_⟩
  rw [hst_l]
  refine ⟨hch, ?_⟩
  rw [hrk_st]
  refine ⟨henv.fits_const (by decide), ⟨hgen, hM, by decide⟩, ?_⟩
  rw [hs1_st, hs1_res]
  simp only [getBktField]
  refine ⟨hch, ?_⟩
  rw [hfp1_st]
  refine ⟨henv.fits_const (by decide), henv.fits_hdr_addr (by decide), ?_⟩
  rw [hcs_st]
  exact ⟨hch, trivial⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
