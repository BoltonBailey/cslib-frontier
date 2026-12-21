/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Lookup
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.InsOverwrite
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.InsGuards
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastOpProg.InsFresh

/-!
# Fast-Mode Guarded Insertion / Overwrite (`fastInsertGenProg`)

Worst-case `O_c(1)` guarded insertion and overwrite program refining `fastInsert` and leaving
memory untouched whenever any fast-mode guard rejects.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastInsertGenProg`

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_fastInsertGen`
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastInsertGenProg_spec`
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
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

private theorem validFastState_bufOld_exists {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict)
    (hle3 : fs.rebStage ≤ 3) :
    ∃ oldMap, ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap := by
  obtain ⟨_, _, oldMap, hv_old, _⟩ := ite_eq_left hle3 ▸ hv.bufOld_valid
  exact ⟨oldMap, hv_old⟩

private abbrev FastInsertPost (base c U V w n_max : ℕ) (θ : SeedWhp c U n_max)
    (opt : Option FastState) (s : Memory.State) (p : Memory.Prog ℕ) : Prop :=
  match opt with
  | some fs' => (Memory.spec 0).clientResult s p = 1 ∧
      FastStateStep base c U V w n_max θ fs' s ((Memory.spec 0).clientState s p)
  | none => (Memory.spec 0).clientResult s p = 0 ∧ (Memory.spec 0).clientState s p = s

private theorem bind_read_post {α : Type} {c U V w n_max base C₀ C B : ℕ}
    {θ : SeedWhp c U n_max} {opt : Option FastState} {s : Memory.State}
    {p : Memory.Prog α} {k : α → Memory.Prog ℕ} {a : α}
    (hp : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s p s a C)
    (hk : C₀ + C + memoryCost (k a) s ≤ B ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (k a) ∧
      FastInsertPost base c U V w n_max θ opt s (k a)) :
    C₀ + memoryCost (p >>= k) s ≤ B ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s (p >>= k) ∧
      FastInsertPost base c U V w n_max θ opt s (p >>= k) := by
  obtain ⟨hst, hres, hcost, hvp⟩ :=
    bind_of_readOnly hp.clientState_eq hp.clientResult_eq hp.validProg ℕ k
  have hpost : FastInsertPost base c U V w n_max θ opt s (p >>= k) := by
    cases opt <;> simpa only [FastInsertPost, hst, hres] using hk.2.2
  rw [hcost, hvp]
  have := hp.memoryCost_le
  exact ⟨by omega, hk.2.1, hpost⟩

private theorem guard_post {c U V w n_max base C₀ B : ℕ} {θ : SeedWhp c U n_max}
    {P : Prop} [Decidable P] {opt : Option FastState} {s : Memory.State} {k : Memory.Prog ℕ}
    (hC : C₀ ≤ B)
    (hk : ¬P → C₀ + memoryCost k s ≤ B ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s k ∧
      FastInsertPost base c U V w n_max θ opt s k) :
    C₀ + memoryCost (if (if P then 0 else 1) = 1 then k else pure 0) s ≤ B ∧
      ValidProg w (base + largeSpaceWhp c U V w n_max) s
        (if (if P then 0 else 1) = 1 then k else pure 0) ∧
      FastInsertPost base c U V w n_max θ (if P then none else opt) s
        (if (if P then 0 else 1) = 1 then k else pure 0) := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte, zero_ne_one, FastInsertPost, memoryCost_pure,
      clientResult_pure_whp, clientState_pure_whp, and_self]
    exact ⟨by omega, validProg_pure 0, trivial⟩
  · simpa only [hP, ↓reduceIte] using hk hP

/-- Miss branch of `fastInsert`: evaluate Guards 1–3 and commit fresh insertion on success. -/
@[irreducible] private def fastInsertMissGenProg :
    (((WhpParams × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((wp, base), (b, q_val)), u_val), v_val) => do
    let cpRes ← insCheckCapPoolGenProg ((wp.1, base), b)
    if cpRes.1 = 1 then do
      let hrt ← mkHashRtGenProg (wp, base)
      let rKey ← fpReducedKeyOptRtProg (hrt, u_val)
      let ok2 ← insCheckRKeyGuardsGenProg ((wp.1, base), rKey)
      if ok2 = 1 then do
        let cfp ← insReadFpLiveGenProg ((wp, base), (b, u_val))
        let ok3 ← insCheckFpCapOptGenProg (((wp.1, base), cfp.1), rKey)
        if ok3 = 1 then
          insCommitFreshGenProg
            ((((wp, base), (b, cpRes.2)), (q_val, v_val)), (cfp.1, (rKey, cfp.2)))
        else pure 0
      else pure 0
    else pure 0

private theorem realizes_fastInsertMissGen :
    Realizes .exact fastInsertMissGenProg
      (WordEncoding.encode (α := (((WhpParams × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((((wp, base), (b, q_val)), u_val), v_val) s =>
        ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max) (fs : FastState) (dict : State U),
          WhpLargeEnv c U V w₀ n_max w base ∧
          wp = mkWhpParams c U V w₀ n_max ∧
          SeedWhpMemRep base c U w₀ n_max θ s.mem ∧
          FastMemRep base c U V w₀ n_max fs s.mem ∧
          ValidFastState c U V n_max θ fs dict ∧
          u_val < U ∧
          b < numBucketsWhp n_max ∧
          q_val < 2 ^ quotBitsWhp U n_max ∧
          v_val < V)
      (fun _ _ => 0) := by
  unfold fastInsertMissGenProg
  realize [realizes_insCheckCapPoolGen, realizes_mkHashRtGen, realizes_fpReducedKeyOptRt,
    realizes_insCheckRKeyGuardsGen, realizes_insReadFpLiveGen, realizes_insCheckFpCapOptGen,
    realizes_insCommitFreshGen] cases ⟨⟨⟨⟨wp, base⟩, ⟨b, q_val⟩⟩, u_val⟩, v_val⟩
  all_goals
    try simp only [Prod.mk.eta] at *
    obtain ⟨c, U, V, _, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu,
      hb, hq_lt, hv_v⟩ := h
    obtain rfl := henv.2.2.1
    obtain ⟨_, _, curMap, hv_cur, _⟩ := hv.bufCur_valid
    obtain ⟨liveMap, hv_live, _⟩ := hv.live_valid b hb
    obtain ⟨hcp_st, hcp_res, _, _⟩ := insCheckCapPoolGenProg_spec henv hb hrep (s := s)
    obtain ⟨hmh_st, hmh_res, _, _⟩ :=
      mkHashRtGenProg_spec (U := U) (V := V) (w := w) (base := base) henv.2.2.2.1 s
    obtain ⟨hrk_st, hrk_res, _, _⟩ := fpReducedKeyOptRtProg_spec (kv := u_val) henv hseed (s := s)
    obtain ⟨hcg_st, _, _, _⟩ := insCheckRKeyGuardsGenProg_spec henv hv.curEp_or hv_cur
      (validFastState_bufOld_exists hv) hrep
      (rKey := fpReducedKey c U n_max θ.fp ⟨u_val, hu⟩) (s := s)
    obtain ⟨hrf_st, hrf_res, _, _⟩ := insReadFpLiveGenProg_spec ⟨u_val, hu⟩ henv hseed hrep hb
      (hv.roles_valid b hb).1 (liveInsCount_le_eight hv.toCore hb (hv.overmars_valid b hb))
      hv_live (s := s)
    set hasCol := (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices (fs.liveSliceIdx b)) (fpOfSalt c U n_max θ.fp (fs.bktSalt b) ⟨u_val, hu⟩)).isSome
    obtain ⟨hck_st, _, _, _⟩ := insCheckFpCapOptGenProg_spec hasCol henv hv.curEp_or hv_cur hrep
      (rKey := fpReducedKey c U n_max θ.fp ⟨u_val, hu⟩) (s := s)
    simp only [mkWhpParams_fst, wp_large_M henv.2.2.2.1, hu, ↓reduceDIte, hcp_st, hcp_res, hmh_st,
      hmh_res, hrk_st, hrk_res, hcg_st, hrf_st, hrf_res, hck_st] at *
    first
    | exact henv.fits_const (by decide)
    | exact ⟨c, U, V, w, n_max, henv, rfl⟩
    | exact hb
    | exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩
    | exact ⟨c, U, V, w, n_max, fs, curMap, henv, rfl, hrep, hv.curEp_or, hv_cur,
        validFastState_bufOld_exists hv⟩
    | exact ⟨c, U, V, w, n_max, θ, fs, liveMap, henv, rfl, hseed, hrep, hb,
        (hv.roles_valid b hb).1, liveInsCount_le_eight hv.toCore hb (hv.overmars_valid b hb),
        hv_live⟩
    | exact ⟨c, U, V, w, n_max, fs, curMap, henv, rfl, hrep, hv.curEp_or, hv_cur⟩
    | (have hnot : ¬(totalLocalCoordsWhp n_max ≤ fs.bktCount b ∨
           capFrontWhp n_max ≤ fs.bktCount b ∧ fs.poolFreeTop = 0) := fun hb1 => by
         simp only [hb1, ↓reduceIte] at *
         omega
       simp only [hnot, ↓reduceIte]
       exact ⟨c, U, V, w, n_max, θ, fs, dict, hasCol, henv, rfl, hseed, hrep, hv, hb, rfl,
         by omega, fun _ => by omega, hq_lt, hv_v, rfl, rfl, fpOfSalt_lt θ.fp _ ⟨u_val, hu⟩⟩)

private theorem fastInsertMissGenProg_spec {c U V w n_max base b q_val v_val : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State} (u : Fin U)
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidFastState c U V n_max θ fs dict)
    (hb : b < numBucketsWhp n_max)
    (hq_lt : q_val < 2 ^ quotBitsWhp U n_max)
    (hv_v : v_val < V) :
    let prog := fastInsertMissGenProg
      ((((mkWhpParams c U V w n_max, base), (b, q_val)), u.val), v_val)
    let s' := (Memory.spec 0).clientState s prog
    let X := fs.bktCount b
    let cf := capFrontWhp n_max
    let rKey := fpReducedKey c U n_max θ.fp u
    let fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u
    let lIdx := fs.liveSliceIdx b
    let hasFpCollision :=
      (btreeLookup (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        (fs.slices lIdx) fp).isSome
    let missOpt : Option FastState :=
      if totalLocalCoordsWhp n_max ≤ X ∨ (cf ≤ X ∧ fs.poolFreeTop = 0) then
        none
      else if (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey).isSome ∨
          (fs.rebStage ≤ 3 ∧
            (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey).isSome) then
        none
      else if hasFpCollision ∧
          !bufEverPresent (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) rKey ∧
          2 * sMaxWhp c n_max ≤ (fs.buf fs.curEp).itemAlloc then
        none
      else
        some (overmarsStep c U n_max θ b
          (fastInsertFresh c n_max b X q_val v_val rKey fp lIdx hasFpCollision
        (fastInsertAlloc n_max b X fs)))
    memoryCost prog s ≤ 26 * cTabWhp c + 33 * hashEvalCostWhp c + 42082 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    match missOpt with
    | some fs' =>
      (Memory.spec 0).clientResult s prog = 1 ∧
      FastStateStep base c U V w n_max θ fs' s s'
    | none =>
      (Memory.spec 0).clientResult s prog = 0 ∧ s' = s := by
  dsimp only
  rw [← Nat.zero_add (memoryCost _ s), fastInsertMissGenProg.eq_1]
  simp only [mkWhpParams_fst]
  refine bind_read_post (CostBoundedStep.of_readOnly (insCheckCapPoolGenProg_spec henv hb hrep)) ?_
  rw [apply_ite Prod.fst]
  refine guard_post (by omega) fun hbad1 => ?_
  rw [ite_eq_right hbad1]
  obtain ⟨_, _, curMap, hv_cur, _⟩ := hv.bufCur_valid
  have hrk := (CostBoundedStep.of_readOnly
    (fpReducedKeyOptRtProg_spec (kv := u.val) henv hseed (s := s))).weaken
    (by simp [u.isLt] : _ = fpReducedKey c U n_max θ.fp u) le_rfl
  refine bind_read_post (CostBoundedStep.of (mkHashRtGenProg_spec henv.2.2.2.1 s))
    (bind_read_post hrk (bind_read_post (CostBoundedStep.of_readOnly
      (insCheckRKeyGuardsGenProg_spec henv hv.curEp_or hv_cur
        (validFastState_bufOld_exists hv) hrep))
      (guard_post (by omega) fun _ => ?_)))
  obtain ⟨liveMap, hv_live, _⟩ := hv.live_valid b hb
  refine bind_read_post (CostBoundedStep.of_readOnly (insReadFpLiveGenProg_spec u henv hseed hrep
      hb (hv.roles_valid b hb).1 (liveInsCount_le_eight hv.toCore hb (hv.overmars_valid b hb))
      hv_live))
    (bind_read_post (CostBoundedStep.of_readOnly
      (insCheckFpCapOptGenProg_spec _ henv hv.curEp_or hv_cur hrep))
      (guard_post (by omega) fun _ => ?_))
  obtain ⟨hcm_res, hcm_mc, hcm_vp, hcm_step⟩ := insCommitFreshGenProg_spec _ henv hseed hrep hv hb
    (by omega) (fun _ => by omega) hq_lt hv_v (fpOfSalt_lt θ.fp _ u) (s := s)
  dsimp only
  exact ⟨by omega, hcm_vp, hcm_res, hcm_step⟩

/-- Fast-mode guarded insertion / overwrite `fastInsertGenProg`
(`d = (((wp, base), u_val), v_val)`), returning `1` when `fastInsert` succeeds (`FastStateStep`)
and `0` without mutating memory when any fast-mode guard fires. -/
@[irreducible] def fastInsertGenProg : ((WhpParams × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((wp, base), u_val), v_val) => do
    let hrt ← mkHashRtGenProg (wp, base)
    let bq ← feistelSplitRtProg (hrt, u_val)
    let fl ← fastFindLocBqGenProg (((wp, base), bq), u_val)
    if fl.1 = 1 then
      fastInsertOverwriteGenProg (((wp, base), (bq.1, fl.2)), v_val)
    else
      fastInsertMissGenProg ((((wp, base), bq), u_val), v_val)

theorem realizes_fastInsertGen :
    Realizes .exact fastInsertGenProg
      (WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (((wp, base), u_val), v_val) s =>
        ValidFastMemPre w wp base s ∧ u_val < wpU wp.1 ∧ v_val < wpV wp.1)
      (fun _ _ => 0) := by
  unfold fastInsertGenProg
  realize [realizes_mkHashRtGen, realizes_feistelSplitRt, realizes_fastFindLocBqGen,
    realizes_fastInsertOverwriteGen, realizes_fastInsertMissGen] cases ⟨⟨⟨wp, base⟩, u_val⟩, v_val⟩
  all_goals
    try simp only [Prod.mk.eta] at *
    obtain ⟨⟨c, U, V, _, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv⟩, hu, hv_v⟩ := h
    obtain rfl := henv.2.2.1
    have hth := henv.2.2.2.1
    simp only [mkWhpParams_fst, wp_large_U hth, wp_large_V hth, wp_large_M hth] at *
    have hb : feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val < numBucketsWhp n_max :=
      feistelBucket_lt _ _ _
    have hmh := mkHashRtGenProg_spec (U := U) (V := V) (w := w) (base := base) hth s
    have hfs := feistelSplitRtProg_spec (u_val := u_val) henv hseed (s := s)
    have hfl := fastFindLocBqGenProg_spec henv hseed hrep hv ⟨u_val, hu⟩ (s := s)
    simp only [hmh.1, hmh.2.1, hfs.1, hfs.2.1, hfl.1, hfl.2.1] at *
    first
    | exact henv.fits_const (by decide)
    | exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩
    | exact ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv⟩
    | exact hb
    | exact ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hu, hb,
        keyQuotient_lt_pow_quotBits ⟨u_val, hu⟩, hv_v⟩
    | (have hspec := hv.fastFindLoc_spec ⟨u_val, hu⟩
       cases hfind : fastFindLoc c U n_max θ fs ⟨u_val, hu⟩ with
       | none => simp only [hfind] at *; omega
       | some loc =>
         simp only [hfind] at hspec ⊢
         exact ⟨c, U, V, w, n_max, θ, fs, dict, henv, rfl, hseed, hrep, hv, hb, hspec.1, hv_v⟩)

theorem fastInsertGenProg_spec {c U V w n_max base : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {dict : State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidFastState c U V n_max θ fs dict)
    (u : Fin U) {v_val : ℕ} (hv_v : v_val < V) :
    let prog := fastInsertGenProg (((mkWhpParams c U V w n_max, base), u.val), v_val)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s ≤ 30 * cTabWhp c + 35 * hashEvalCostWhp c + 42386 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    match fastInsert c U n_max θ fs u v_val with
    | some fs' =>
      (Memory.spec 0).clientResult s prog = 1 ∧
      FastStateStep base c U V w n_max θ fs' s s'
    | none =>
      (Memory.spec 0).clientResult s prog = 0 ∧ s' = s := by
  dsimp only
  rw [← Nat.zero_add (memoryCost _ s)]
  unfold fastInsertGenProg
  refine bind_read_post (CostBoundedStep.of (mkHashRtGenProg_spec henv.2.2.2.1 s))
    (bind_read_post (CostBoundedStep.of_readOnly
      (feistelSplitRtProg_spec (u_val := u.val) henv hseed))
    (bind_read_post (CostBoundedStep.of_readOnly
      (fastFindLocBqGenProg_spec henv hseed hrep hv u)) ?_))
  have hspec := hv.fastFindLoc_spec u
  unfold fastInsert
  cases hfind : fastFindLoc c U n_max θ fs u with
  | some loc =>
    rw [hfind] at hspec
    simp only [↓reduceIte]
    obtain ⟨hr, hm, hvp, hs⟩ :=
      fastInsertOverwriteGenProg_spec henv hseed hrep hv (feistelBucket_lt _ _ _)
        hspec.1 hv_v (s := s)
    exact ⟨by omega, hvp, hr, hs⟩
  | none =>
    simp only [zero_ne_one, ↓reduceIte]
    obtain ⟨hm, hvp, hmt⟩ := fastInsertMissGenProg_spec u henv hseed hrep hv
      (feistelBucket_lt _ _ _) (keyQuotient_lt_pow_quotBits u) hv_v (s := s)
    exact ⟨by omega, hvp, hmt⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
