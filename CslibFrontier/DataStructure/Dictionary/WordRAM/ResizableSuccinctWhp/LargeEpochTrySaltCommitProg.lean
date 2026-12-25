/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg

/-!
# Large-Epoch Candidate Salt-Search Commit (`LargeEpochTrySaltCommitProg`)

Intermediate Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6)
toward `#5356` and `#3167`, built atop `LargeEpochShadowCommitProg` and `LargeEpochTrySaltBaseProg`.
Provides `commitTrySaltProg`, which promotes the winning candidate salt `trySalt` and rotated slice
`(tryRoleOf (curRole tryBkt), tryIns)` into bucket `tryBkt` while clearing try-salt metadata
(`tryAct := 0`, `tryPos := 0`, `tryIns := 0`; no-op when out of bounds), certified with a
`Memory.FramedTriple` specification (`cost ≤ 51`,
`S = fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}`), a parameter-free
`RealizesBounded .exact` certificate (`¬ReadsWidth`, `O(memoryCost + 1)` native Word-RAM
instructions), a `FastEpochInvGen` preservation theorem on all hash seeds, and a
closed non-vacuity witness.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.commitTrySaltProg`: non-exposed
  `@[irreducible]` candidate salt-search commit transition (`bktSalt := trySalt`,
  `curRole := tryRoleOf (curRole tryBkt)`, `curIns := tryIns`, clearing `tryAct`/`tryPos`/`tryIns`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.commitTrySaltProg_framedTriple`,
  `realizesBounded_commitTrySalt`, `commitTrySaltProg_inv`: `Memory.FramedTriple` (`cost ≤ 51`),
  `RealizesBounded .exact` (`¬ReadsWidth`), and `FastEpochInvGen` preservation on
  all hash seeds for `commitTrySaltProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: `commitTrySaltProg`, Specification, `RealizesBounded`, and Invariant -/

private def commitTrySaltBody (pBase b ts ti : ℕ) : Memory.Prog Unit := do
  let cRole ← fastReadBktLaneProg (pBase, (b, 12))
  let tRole ← tryRoleProg cRole
  fastWriteBktLaneProg ⟨pBase, b, 5, ts⟩
  fastWriteBktLaneProg ⟨pBase, b, 12, tRole⟩
  fastWriteBktLaneProg ⟨pBase, b, 13, ti⟩
  writeTryResetMetaProg ((pBase, 6), 0)

/-- Commit winning candidate salt `trySalt` and rotated slice `(tryRoleOf (curRole tryBkt),
tryIns)` into bucket `tryBkt` and clear `tryAct := 0`, `tryPos := 0`, `tryIns := 0` (`cost ≤ 51`,
`S = fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}`). Out-of-bounds
indices or values (`b ≥ numBucketsWhp fl.N ∨ ts > fl.N ∨ ti > fl.N`) are total no-ops. -/
@[irreducible] def commitTrySaltProg (pBase : ℕ) : Memory.Prog Unit := do
  let b ← fastReadMetaProg (pBase, 7)
  let ts ← fastReadMetaProg (pBase, 8)
  let ti ← fastReadMetaProg (pBase, 2)
  let mCount ← Memory.read (pBase + 11)
  let nCap ← Memory.read (pBase + 0)
  if b < mCount ∧ ts ≤ nCap ∧ ti ≤ nCap then
    commitTrySaltBody pBase b ts ti
  else
    pure ()

/-- `Memory.FramedTriple` specification for `commitTrySaltProg` (`cost ≤ 51`,
`S = fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}`). -/
theorem commitTrySaltProg_framedTriple {fl : FastEpochLayout} {w : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : (extractFastMeta fl s₀.mem).tryBkt < numBucketsWhp fl.N)
    (hts : (extractFastMeta fl s₀.mem).trySalt ≤ fl.N)
    (hti : (extractFastMeta fl s₀.mem).tryIns ≤ fl.N) :
    let fm := extractFastMeta fl s₀.mem
    Memory.FramedTriple w s₀ (commitTrySaltProg fl.pBase) 51
      (fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 5 s₀.mem t.mem ∧
        extractFastMeta fl t.mem =
          { fm with
            tryAct := 0
            tryPos := 0
            tryIns := 0
            bktSalt := Function.update fm.bktSalt fm.tryBkt fm.trySalt
            curRole := Function.update fm.curRole fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))
            curIns := Function.update fm.curIns fm.tryBkt fm.tryIns } ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have ⟨_, hpt, _⟩ := hr
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hpt 11 (by decide)
  have h0 : s₀.mem (fl.pBase + 0) = fl.N := hpt 0 (by decide)
  have htr_le : tryRoleOf (fm.curRole fm.tryBkt) ≤ fl.N := (tryRoleOf_lt_and_ne _).1.le.trans
    ((by decide : 3 ≤ 4).trans (four_le_of_whpThreshold_le hr.1.thresh_le))
  have hm7 := fastReadMetaProg_framedTriple hr (by decide : 7 < 18)
  have hm8 := fastReadMetaProg_framedTriple hr (by decide : 8 < 18)
  have hm2 := fastReadMetaProg_framedTriple hr (by decide : 2 < 18)
  have hl := readBktLane_ft hr rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb)
  have htr := tryRoleProg_ft (w := w) (r := fm.curRole fm.tryBkt) (s := s₀)
  unfold commitTrySaltProg commitTrySaltBody
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  on_goal 1 =>
    iterate 5 framed_triple_step
    framed_triple_step [h11, h0, eq_true (⟨hb, hts, hti⟩ :
      s₀.mem (fl.metaBase + 7) < numBucketsWhp fl.N ∧
        s₀.mem (fl.metaBase + 8) ≤ fl.N ∧ s₀.mem (fl.metaBase + 2) ≤ fl.N)]
    iterate 2 framed_triple_step
    refine (writeBktLane_step (lane := 5) hr hwf hb (Or.inl rfl) hts).call (c₂ := 26)
      Set.subset_union_left fun _ _ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ _ => ?_
    refine (writeBktLane_step (lane := 12) hr₁ hwf₁ hb (by decide) htr_le).call (c₂ := 16)
      Set.subset_union_left fun _ _ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ _ => ?_
    refine (writeBktLane_step (lane := 13) hr₂ hwf₂ hb (by decide) hti).call (c₂ := 6)
      Set.subset_union_left fun _ _ ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ _ => ?_
    exact (writeTryResetMetaProg_ft (off := 6) (val := 0) hr₃ hwf₃ (by decide)
      (hr₃.1.fits_of_lt_2048 (by decide))).weaken Set.subset_union_right
      fun _ _ ⟨hwf₄, hfr₄, hr₄, hsl₄, hbt₄, hfm₄⟩ _ => by
        simp only [setBktLaneMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂ hfm₃
        simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₄
        exact ⟨hwf₄, hfr₄.trans (hfr₃.trans (hfr₂.trans hfr₁)), hr₄,
          fun slot hs hm => (hsl₄ slot hs (by omega)).trans ((hsl₃ slot hs (by omega)).trans
            ((hsl₂ slot hs (by omega)).trans (hsl₁ slot hs (by omega)))),
          by rw [hfm₄, hfm₃, hfm₂, hfm₁],
          fun b' hb' r' hr' sl hp => hbt₄ b' hb' r' hr' sl (hbt₃ b' hb' r' hr' sl
            (hbt₂ b' hb' r' hr' sl (hbt₁ b' hb' r' hr' sl hp)))⟩
  omega

/-- Parameter-free `RealizesBounded .exact` certificate for `commitTrySaltProg` (`¬ReadsWidth`,
so native Word-RAM instruction cost is `O(memoryCost + 1)`). -/
theorem realizesBounded_commitTrySalt :
    RealizesBounded .exact commitTrySaltProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastProgPre (fun _ _ => 0) := by
  unfold commitTrySaltProg commitTrySaltBody
  realize [realizesBounded_fastReadMeta, realizesBounded_fastReadBktLane, realizesBounded_tryRole,
    realizesBounded_fastWriteBktLane, realizesBounded_writeTryResetMeta]
  all_goals
    have hp_fr := (FastProgPre.pBase_bound h).2
    obtain ⟨fl, rfl, hr⟩ := h
    have ⟨_, hpt, _⟩ := hr
    have hpp : FastProgPre w fl.pBase s := ⟨fl, rfl, hr⟩
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hpt 11 (by decide)
    have h0 : s.mem fl.pBase = fl.N := hpt 0 (by decide)
    have hrm7 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 7 < 18))
    have hrm8 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 8 < 18))
    have hrm2 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 2 < 18))
    simp only [StateTransitionSpec.clientResult] at hrm7 hrm8 hrm2
    simp only [StateTransitionSpec.clientResult,
      hrm7.1, hrm7.2, hrm8.1, hrm8.2, hrm2.1, hrm2.2, h11, h0] at *
    first
    | fits
    | decide
    | with_reducible exact hpp
    | (have hb : s.mem (fl.metaBase + 7) < numBucketsWhp fl.N := by omega
       have hts : s.mem (fl.metaBase + 8) ≤ fl.N := by omega
       have hti : s.mem (fl.metaBase + 2) ≤ fl.N := by omega
       have hrl_c := client_of_load_framedTriple
         (readBktLane_ft hr rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb))
       have htr_c := client_of_load_framedTriple (tryRoleProg_ft (w := w)
         (r := (extractFastMeta fl s.mem).curRole (s.mem (fl.metaBase + 7))) (s := s))
       simp only [StateTransitionSpec.clientResult] at hrl_c htr_c
       obtain ⟨hwf₁, hr₁⟩ := fastWriteBktLane_client_ok (lane := 5) hr hmem hb (by decide) hts
       obtain ⟨hwf₂, hr₂⟩ := fastWriteBktLane_client_ok (lane := 12)
         (val := tryRoleOf ((extractFastMeta fl s.mem).curRole (s.mem (fl.metaBase + 7))))
         hr₁ hwf₁ hb (by decide) ((tryRoleOf_lt_and_ne _).1.le.trans
           ((by decide : 3 ≤ 4).trans (four_le_of_whpThreshold_le hr.1.thresh_le)))
       obtain ⟨_, hr₃⟩ := fastWriteBktLane_client_ok (lane := 13) hr₂ hwf₂ hb (by decide) hti
       simp only [hrl_c.1, hrl_c.2, htr_c.1, htr_c.2]
       first | with_reducible exact hpp | exact ⟨fl, rfl, hr₁⟩
             | exact ⟨fl, rfl, hr₂⟩ | exact ⟨fl, rfl, hr₃⟩)

private theorem commitTry_bt_complete {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s t : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hta1 : (extractFastMeta fl s.mem).tryAct = 1)
    (htp_cnt : (extractFastMeta fl s.mem).tryPos = bp.bktCount (extractFastMeta fl s.mem).tryBkt)
    (hsalt_t : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 0, tryPos := 0, tryIns := 0,
        bktSalt := Function.update (extractFastMeta fl s.mem).bktSalt
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).trySalt,
        curRole := Function.update (extractFastMeta fl s.mem).curRole
          (extractFastMeta fl s.mem).tryBkt
          (tryRoleOf ((extractFastMeta fl s.mem).curRole (extractFastMeta fl s.mem).tryBkt)),
        curIns := Function.update (extractFastMeta fl s.mem).curIns
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).tryIns })
    (hbt_pres : BtAllPres fl s.mem t.mem)
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc') :
    ∃ mapBTree' : ℕ → ℕ → Option ℕ,
      (∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), FastBTreeSliceInv fl bp θ_bkt θ_fp t.mem mapCur
        mapOld b' (hsalt_t b' hb') (mapBTree' b')) ∧
      (∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), ∀ loc' < bp.bktCount b',
        ∃ u : Fin fl.U, fastKeyAt fl bp θ_bkt t.mem b' loc' = u.val ∧
          (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b', loc') ∨
            mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b', loc') ∨
            mapBTree' b' (fpHash fl.c fl.U fl.N θ_fp
              ⟨(extractFastMeta fl t.mem).bktSalt b', hsalt_t b' hb'⟩ u) = some loc')) ∧
      (∀ b' ≠ (extractFastMeta fl s.mem).tryBkt, mapBTree' b' = mapBTree b') := by
  have ht_inv := htiers.try_inv hta1
  obtain ⟨slTry, tryMap, hrepT, hvT, hsT, hcT⟩ := ht_inv.slice_refines
  have hbs_tb : (extractFastMeta fl t.mem).bktSalt (extractFastMeta fl s.mem).tryBkt =
      (extractFastMeta fl s.mem).trySalt := by simp only [hfm, Function.update_self]
  have hbs_ne (b') (he : b' ≠ (extractFastMeta fl s.mem).tryBkt) :
      (extractFastMeta fl t.mem).bktSalt b' = (extractFastMeta fl s.mem).bktSalt b' := by
    simp only [hfm, Function.update_of_ne he]
  refine ⟨Function.update mapBTree (extractFastMeta fl s.mem).tryBkt tryMap, fun b' hb' => ?_,
    fun b' hb' loc' hloc' => ?_, fun _ he => Function.update_of_ne he _ _⟩
  · rcases eq_or_ne b' (extractFastMeta fl s.mem).tryBkt with rfl | he
    · rw [Function.update_self]
      refine ⟨⟨slTry, ?_, ?_⟩, fun fp' loc' hm => ?_⟩
      · simpa only [hfm, Function.update_self] using
          hbt_pres _ hb' _ (tryRoleOf_lt_and_ne _).1 slTry hrepT
      · simpa only [hfm, Function.update_self] using hvT
      · obtain ⟨hl_tp, u', hk', hmb_old, hfp_ts⟩ := hsT fp' loc' hm
        obtain ⟨_, _, _, hk_old, hd1, hd2⟩ := (htiers.bt_tier _ hb').sound _ loc' hmb_old
        have hu := Fin.ext (hk_old.symm.trans hk')
        exact shadow_bt_sound_entry htiers hkey' hb' (htp_cnt ▸ hl_tp)
          ((fpHash_congr_salt (h₁ := hsalt_t _ hb') hbs_tb u').trans hfp_ts) hk'
          (hu ▸ hd1) (hu ▸ hd2)
    · rw [Function.update_of_ne he]
      obtain ⟨sl', hrep', hv'⟩ := (htiers.bt_tier b' hb').slice
      refine ⟨⟨sl', ?_, ?_⟩, fun fp' loc' hm => ?_⟩
      · simpa only [hfm, Function.update_of_ne he] using
          hbt_pres b' hb' _ (hinv.bkt_meta_bounds b' hb').curRole_lt sl' hrep'
      · simpa only [hfm, Function.update_of_ne he] using hv'
      · obtain ⟨hl', u', hfp', hk', hd1, hd2⟩ := (htiers.bt_tier b' hb').sound fp' loc' hm
        exact shadow_bt_sound_entry htiers hkey' hb' hl'
          ((fpHash_congr_salt (h₁ := hsalt_t _ hb') (hbs_ne b' he) u').trans hfp') hk' hd1 hd2
  · obtain ⟨u', hk', ht'⟩ := htiers.complete b' hb' loc' hloc'
    refine ⟨u', (hkey' b' hb' loc' hloc').trans hk', ht'.imp id (Or.imp id fun h3 => ?_)⟩
    rcases eq_or_ne b' (extractFastMeta fl s.mem).tryBkt with rfl | he
    · rw [Function.update_self, fpHash_congr_salt (h₂ := ht_inv.trySalt_lt) hbs_tb u']
      exact hcT loc' (htp_cnt.symm ▸ hloc') u' hk' h3
    · rw [Function.update_of_ne he, fpHash_congr_salt
        (h₂ := (hinv.bkt_meta_bounds b' hb').bktSalt_lt) (hbs_ne b' he) u']
      exact h3

/-- Committing the winning candidate salt on `tryBkt` (`commitTrySaltProg fl.pBase`) preserves
`FastEpochInvGen` unconditionally on all hash seeds whenever `tryAct = 1` and
`tryPos = bp.bktCount tryBkt`. -/
theorem commitTrySaltProg_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (htp_cnt : (extractFastMeta fl s₀.mem).tryPos =
      bp.bktCount (extractFastMeta fl s₀.mem).tryBkt) :
    let fm := extractFastMeta fl s₀.mem
    Memory.FramedTriple w s₀ (commitTrySaltProg fl.pBase) 51
      (fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
        extractFastMeta fl t.mem =
          { fm with
            tryAct := 0
            tryPos := 0
            tryIns := 0
            bktSalt := Function.update fm.bktSalt fm.tryBkt fm.trySalt
            curRole := Function.update fm.curRole fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))
            curIns := Function.update fm.curIns fm.tryBkt fm.tryIns } := by
  dsimp only
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
  have ht_inv := htiers.try_inv hta1
  obtain ⟨_, _, _, h8L_N, hsmax_N, _⟩ := large_bounds_lt_n_max hv.thresh_le
  have hwork := ht_inv.work_le
  have h1_L12 : 1 ≤ slabScale fl.N ^ 12 := Nat.one_le_pow 12 _ (slabScale_pos fl.N)
  have hti_6L : (extractFastMeta fl s₀.mem).tryIns < 6 * slabScale fl.N ^ 12 := by omega
  have hS : ∀ a ∈ fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9},
      TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound (b := 0) (shRole := 0) hv (Or.inr ha)
    all_goals exact Or.inl ⟨by omega, by omega⟩
  refine (commitTrySaltProg_framedTriple hwf (hinv.ready hv rfl) ht_inv.tryBkt_lt
    (ht_inv.trySalt_lt.le.trans hsmax_N.le) (by omega)).weaken subset_rfl
    fun _ t ⟨hwt, hfr, _, hsl, hfm, hbt_pres⟩ hmod => ?_
  obtain ⟨hpt', hsys', hsb', hsf', href', hN', hm1', htr', hkey'⟩ := shadow_frame_preserves hv hS
    hmod hsl hinv.param_table hinv.bp_inv hinv.seed_bkt hinv.seed_fp hinv.refines
  have hcb := congrArg FastEpochMeta.curBufRole hfm
  have hss := congrArg FastEpochMeta.subStep hfm
  have hta0 := congrArg FastEpochMeta.tryAct hfm
  obtain ⟨hcur', hold_rep', hold_half'⟩ := shadow_cur_old_preserves htiers htr' hkey'
    hcb hss (by rw [hfm]) (absurd ht_inv.subStep_lt)
  have hbm' (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) :
      FastBucketMetaBounds (extractFastMeta fl t.mem) fl.c fl.N b' := by
    have hbm0 := hinv.bkt_meta_bounds b' hb'
    rw [hfm]
    rcases eq_or_ne b' (extractFastMeta fl s₀.mem).tryBkt with rfl | he
    · refine ⟨?_, ?_, ?_, fun _ _ => ?_⟩ <;> simp only [Function.update_self]
      exacts [ht_inv.trySalt_lt, (tryRoleOf_lt_and_ne _).1, by omega, hti_6L]
    · refine ⟨?_, ?_, ?_, fun hsc _ => ?_⟩ <;> simp only [Function.update_of_ne he]
      exacts [hbm0.bktSalt_lt, hbm0.curRole_lt, hbm0.curIns_le,
        hbm0.idle_curIns_lt hsc fun ⟨_, h2⟩ => he h2.symm]
  obtain ⟨mapBTree', hbt', hcomp', hmap_ne⟩ := commitTry_bt_complete hinv htiers hta1 htp_cnt
    (fun b' hb' => (hbm' b' hb').bktSalt_lt) hfm hbt_pres hkey'
  refine ⟨hwt, hfr, ⟨hpt', hN'.trans hinv.hdr_N, hm1'.trans hinv.mode_zero, hsb', hsf', hsys',
    hinv.bkt_le_capMax, href', hcb ▸ hinv.role_lt, hss ▸ hinv.subStep_lt, hbm',
    ⟨curTr, oldTr, mapCur, mapOld, mapBTree', hcur', hss ▸ htiers.cur_item_le,
      htiers.cur_node_le, hold_rep', hold_half', hbt', hcomp', fun b' hb' hsc' => ?_,
      hta0 ▸ Nat.zero_le _, fun hta => (Nat.zero_ne_one (hta0.symm.trans hta)).elim⟩⟩, hfm⟩
  rw [hfm] at hsc'
  have hne : b' ≠ (extractFastMeta fl s₀.mem).tryBkt :=
    fun he => hsc' (he ▸ ht_inv.shadowCode_zero)
  obtain ⟨h1, _, h3, h4, slSh, shMap, hrep_s, hv_s, heq_s⟩ := htiers.shadow b' hb' hsc'
  refine ⟨?_, ?_, ?_, ?_, slSh, shMap, ?_, ?_, ?_⟩ <;>
    simp only [hfm, Function.update_of_ne hne]
  exacts [h1, fun ⟨h0, _⟩ => Nat.zero_ne_one h0, h3, h4,
    hbt_pres b' hb' _ (shadowRoleOf_lt_and_ne _).1 slSh hrep_s, hv_s,
    fun fp => hmap_ne b' hne ▸ heq_s fp]

/-! ## Section 2: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ s₁ s₂ : Memory.State),
      FastProgPre w fl.pBase s₀ ∧
      s₁ = (Memory.spec 0).clientState s₀ (startTrySaltProg (fl.pBase, 0)) ∧
      s₂ = (Memory.spec 0).clientState s₁ (commitTrySaltProg fl.pBase) ∧
      (extractFastMeta fl s₁.mem).tryAct = 1 ∧
      (extractFastMeta fl s₂.mem).tryAct = 0 ∧
      (extractFastMeta fl s₂.mem).curRole 0 = 2 := by
  obtain ⟨w, fl, s₀, -, hmb, -, hwf₀, hr₀, hm₀, -⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  obtain ⟨_, s₁, -, hs₁, -, -, hwf₁, _, hr₁, _, hfm₁, -⟩ :=
    (startTrySaltProg_framedTriple hwf₀ hr₀ hb0).exists_eq
  have htb1 := congrArg FastEpochMeta.tryBkt hfm₁
  have hts1 := congrArg FastEpochMeta.trySalt hfm₁
  have hti1 := congrArg FastEpochMeta.tryIns hfm₁
  obtain ⟨_, s₂, -, hs₂, -, -, _, _, _, _, hfm₂, -⟩ :=
    (commitTrySaltProg_framedTriple hwf₁ hr₁ (htb1 ▸ hb0) (hts1 ▸ Nat.zero_le _)
      (hti1 ▸ Nat.zero_le _)).exists_eq
  have hcr0 : (extractFastMeta fl s₀.mem).curRole 0 = 0 := by
    simp only [extractFastMeta, hb0, ↓reduceIte]
    exact readPacked_zero (hm₀ _ (by omega)) (hm₀ _ (by omega))
  refine ⟨w, fl, s₀, s₁, s₂, ⟨fl, rfl, hr₀⟩, hs₁.symm, hs₂.symm,
    by rw [hfm₁], by rw [hfm₂], ?_⟩
  rw [hfm₂, hfm₁]
  dsimp only
  rw [Function.update_self, hcr0]
  decide

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
