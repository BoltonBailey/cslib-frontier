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

/-! ## Section 1: Try-Meta Clearing -/

private def clearTryMetaProg (pBase : ℕ) : Memory.Prog Unit := do
  fastWriteMetaProg ((pBase, 6), 0)
  fastWriteMetaProg ((pBase, 9), 0)
  fastWriteMetaProg ((pBase, 2), 0)

private theorem clearTryMetaProg_ft {fl : FastEpochLayout} {w : ℕ} {s₀ : Memory.State}
    (hr : FastLayoutReady w fl s₀) (hwf : Memory.WellFormed w s₀) :
    Memory.FramedTriple w s₀ (clearTryMetaProg fl.pBase) 6
      {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9} fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 16 s₀.mem t.mem ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem =
          { extractFastMeta fl s₀.mem with tryAct := 0, tryPos := 0, tryIns := 0 } := by
  have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
  unfold clearTryMetaProg
  refine Memory.FramedTriple.bind_same (c₂ := 4)
    (((writeMeta_scalar_step hr hwf (Or.inr (Or.inl rfl)) hz).frame_mono
      (by simp)).mono le_rfl fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ => ?_)
  refine Memory.FramedTriple.bind_same (c₂ := 2)
    (((writeMeta_scalar_step hr₁ hwf₁ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hz).frame_mono
      (by simp)).mono le_rfl fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_)
  exact ((writeMeta_scalar_step hr₂ hwf₂ (Or.inl rfl) hz).frame_mono (by simp)).mono le_rfl
    fun _ t ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ => by
      simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂ hfm₃
      exact ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃,
        fun slot hs hk => (hsl₃ slot hs hk).trans ((hsl₂ slot hs hk).trans (hsl₁ slot hs hk)),
        fun b' hb' r' hr' sl₂ hp => hbt₃ b' hb' r' hr' sl₂ (hbt₂ b' hb' r' hr' sl₂
          (hbt₁ b' hb' r' hr' sl₂ hp)),
        by rw [hfm₃, hfm₂, hfm₁]⟩

private theorem realizesBounded_clearTryMeta :
    RealizesBounded .exact clearTryMetaProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastProgPre (fun _ _ => 0) := by
  have hw := realizesBounded_fastWriteMeta
  unfold clearTryMetaProg
  realize
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    have hz : Fits w 0 := hr.1.fits_of_lt_2048 (by decide)
    obtain ⟨hwf₁, hr₁⟩ := fastWriteMeta_client_ok hr hmem (by decide : 2 ≤ 6 ∧ 6 < 10) hz
    obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok hr₁ hwf₁ (by decide : 2 ≤ 9 ∧ 9 < 10) hz
    first
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hr₁⟩
    | exact ⟨fl, rfl, hr₂⟩
    | exact hr.1.fits_of_lt_2048 (by decide)

/-! ## Section 2: `commitTrySaltProg`, Specification, `RealizesBounded`, and Invariant -/

private def commitTrySaltBody (pBase b ts ti : ℕ) : Memory.Prog Unit := do
  let cRole ← fastReadBktLaneProg (pBase, (b, 12))
  let tRole ← tryRoleProg cRole
  fastWriteBktLaneProg ⟨pBase, b, 5, ts⟩
  fastWriteBktLaneProg ⟨pBase, b, 12, tRole⟩
  fastWriteBktLaneProg ⟨pBase, b, 13, ti⟩
  clearTryMetaProg pBase

private theorem commitTrySaltBody_ft {fl : FastEpochLayout} {w b ts ti : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hb : b < numBucketsWhp fl.N) (hts : ts ≤ fl.N) (hti : ti ≤ fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole b)
    Memory.FramedTriple w s₀ (commitTrySaltBody fl.pBase b ts ti) 43
      (fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (∀ slot < 16 * numBucketsWhp fl.N,
          slot ≠ 16 * b + 5 → slot ≠ 16 * b + 12 → slot ≠ 16 * b + 13 →
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
            slot =
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
            slot) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem =
          { fm with
            tryAct := 0
            tryPos := 0
            tryIns := 0
            bktSalt := Function.update fm.bktSalt b ts
            curRole := Function.update fm.curRole b tRole
            curIns := Function.update fm.curIns b ti } := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set tRole := tryRoleOf (fm.curRole b)
  set S := fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}
  have hl12 := readPacked_curRole_eq (fl := fl) (mem := s₀.mem) hb
  have htr_le : tRole ≤ fl.N := (tryRoleOf_lt_and_ne _).1.le.trans
    ((by decide : 3 ≤ 4).trans (four_le_of_whpThreshold_le hr.1.thresh_le))
  have hl := fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)
  have htr := tryRoleProg_ft (w := w)
    (r := readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
      (16 * b + 12))
    (s := s₀)
  unfold commitTrySaltBody
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  on_goal 1 =>
    framed_triple_step
    framed_triple_step
    rw [hl12]
    refine Memory.FramedTriple.bind_same (c₂ := 26)
      (((writeBktLane_step hr hwf hb (Or.inl rfl) hts).frame_mono Set.subset_union_left).mono
        le_rfl fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ => ?_)
    refine Memory.FramedTriple.bind_same (c₂ := 16)
      (((writeBktLane_step hr₁ hwf₁ hb (Or.inr ⟨by decide, by decide⟩) htr_le).frame_mono
        Set.subset_union_left).mono le_rfl
        fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_)
    refine Memory.FramedTriple.bind_same (c₂ := 6)
      (((writeBktLane_step hr₂ hwf₂ hb (Or.inr ⟨by decide, by decide⟩) hti).frame_mono
        Set.subset_union_left).mono le_rfl
        fun _ s₃ ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hfm₃⟩ => ?_)
    exact ((clearTryMetaProg_ft hr₃ hwf₃).frame_mono (Set.subset_union_right : _ ⊆ S)).mono le_rfl
      fun _ t ⟨hwf₄, hfr₄, hr₄, hsl₄, hbt₄, hfm₄⟩ => by
        simp only [setBktLaneMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂ hfm₃
        exact ⟨hwf₄, hfr₄.trans (hfr₃.trans (hfr₂.trans hfr₁)), hr₄,
          fun slot hs h5 h12 h13 => (hsl₄ slot hs (by omega)).trans
            ((hsl₃ slot hs h13).trans ((hsl₂ slot hs h12).trans (hsl₁ slot hs h5))),
          fun b' hb' r' hr' sl₂ hp => hbt₄ b' hb' r' hr' sl₂ (hbt₃ b' hb' r' hr' sl₂
            (hbt₂ b' hb' r' hr' sl₂ (hbt₁ b' hb' r' hr' sl₂ hp))),
          by rw [hfm₄, hfm₃, hfm₂, hfm₁]⟩
  omega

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
  set S := fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9}
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
  have h0 : s₀.mem (fl.pBase + 0) = fl.N := by
    simpa only [FastEpochLayout.paramWord] using hr.2.1 0 (by decide)
  have hm7 := fastReadMetaProg_framedTriple hr (by decide : 7 < 18)
  have hm8 := fastReadMetaProg_framedTriple hr (by decide : 8 < 18)
  have hm2 := fastReadMetaProg_framedTriple hr (by decide : 2 < 18)
  unfold commitTrySaltProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  on_goal 1 =>
    framed_triple_step
    framed_triple_step
    framed_triple_step
    framed_triple_step
    framed_triple_step
    framed_triple_step [h11, h0, eq_true (⟨hb, hts, hti⟩ :
      s₀.mem (fl.metaBase + 7) < numBucketsWhp fl.N ∧
        s₀.mem (fl.metaBase + 8) ≤ fl.N ∧ s₀.mem (fl.metaBase + 2) ≤ fl.N)]
    exact Memory.FramedTriple.mono (commitTrySaltBody_ft hwf hr hb hts hti) le_rfl
      fun _ t ⟨hwt, hfr, hrt, hslots, hbt, hfm⟩ =>
        ⟨hwt, hfr, hrt, fun slot hs hm => hslots slot hs (by omega) (by omega) (by omega),
          hfm, hbt⟩
  omega

/-- Parameter-free `RealizesBounded .exact` certificate for `commitTrySaltProg` (`¬ReadsWidth`,
so native Word-RAM instruction cost is `O(memoryCost + 1)`). -/
theorem realizesBounded_commitTrySalt :
    RealizesBounded .exact commitTrySaltProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastProgPre (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hrl := realizesBounded_fastReadBktLane
  have htr := realizesBounded_tryRole
  have hwl := realizesBounded_fastWriteBktLane
  have hcl := realizesBounded_clearTryMeta
  unfold commitTrySaltProg commitTrySaltBody
  realize
  all_goals
    have hp_fr := (FastProgPre.pBase_bound h).2
    obtain ⟨fl, rfl, hr⟩ := h
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
    have h0 : s.mem fl.pBase = fl.N := by
      simpa only [Nat.add_zero, FastEpochLayout.paramWord] using hr.2.1 0 (by decide)
    have hrm7 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 7 < 18))
    have hrm8 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 8 < 18))
    have hrm2 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 2 < 18))
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hrm7 hrm8 hrm2
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      hrm7.1, hrm7.2, hrm8.1, hrm8.2, hrm2.1, hrm2.2, h11, h0] at *
    first
    | fits
    | exact ⟨fl, rfl, hr⟩
    | (have hb : s.mem (fl.metaBase + 7) < numBucketsWhp fl.N := by omega
       have hts : s.mem (fl.metaBase + 8) ≤ fl.N := by omega
       have hti : s.mem (fl.metaBase + 2) ≤ fl.N := by omega
       have hrl_c := client_of_load_framedTriple
         (fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16))
       have htr_c := client_of_load_framedTriple (tryRoleProg_ft (w := w)
         (r := (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase,
           (s.mem (fl.metaBase + 7), 12)))) (s := s))
       simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at hrl_c htr_c
       simp only [hrl_c.1] at htr_c
       obtain ⟨_, s₁, -, hs₁, -, -, -, -, hwf₁, hr₁⟩ := (fastWriteBktLaneProg_framedTriple
         (args := ⟨fl.pBase, s.mem (fl.metaBase + 7), 5, s.mem (fl.metaBase + 8)⟩)
         hr hmem rfl hb (Or.inl rfl) hts).exists_eq
       obtain ⟨_, s₂, -, hs₂, -, -, -, -, hwf₂, hr₂⟩ := (fastWriteBktLaneProg_framedTriple
         (args := ⟨fl.pBase, s.mem (fl.metaBase + 7), 12,
           tryRoleOf ((Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase,
             (s.mem (fl.metaBase + 7), 12))))⟩)
         hr₁ hwf₁ rfl hb (Or.inr (show 12 ≤ 12 ∧ 12 < 16 from by decide))
         ((tryRoleOf_lt_and_ne _).1.le.trans
           ((by decide : 3 ≤ 4).trans (four_le_of_whpThreshold_le hr.1.thresh_le)))).exists_eq
       obtain ⟨_, s₃, -, hs₃, -, -, -, -, -, hr₃⟩ := (fastWriteBktLaneProg_framedTriple
         (args := ⟨fl.pBase, s.mem (fl.metaBase + 7), 13, s.mem (fl.metaBase + 2)⟩)
         hr₂ hwf₂ rfl hb (Or.inr (show 12 ≤ 13 ∧ 13 < 16 from by decide)) hti).exists_eq
       simp only [StateTransitionSpec.clientState] at hs₁ hs₂ hs₃
       simp only [hrl_c.1] at hs₂ hs₃
       simp only [hrl_c.1, hrl_c.2, htr_c.2]
       first
       | exact ⟨fl, rfl, hr⟩
       | rw [hs₁]
         exact ⟨fl, rfl, hr₁⟩
       | simp only [htr_c.1, hs₁, hs₂]
         exact ⟨fl, rfl, hr₂⟩
       | simp only [htr_c.1, hs₁, hs₂, hs₃]
         exact ⟨fl, rfl, hr₃⟩)

private theorem commitTry_bt_sound_rest {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s t : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {b' loc' : ℕ} {u' : Fin fl.U} {fp' : ℕ}
    {slackCur slack : ℕ} {mapBTree : ℕ → ℕ → Option ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {hsalt_b : (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2)
    (hkey' : ∀ b'' < numBucketsWhp fl.N, ∀ loc'' < bp.bktCount b'',
      fastKeyAt fl bp θ_bkt t.mem b'' loc'' = fastKeyAt fl bp θ_bkt s.mem b'' loc'')
    (hb' : b' < numBucketsWhp fl.N) (hl' : loc' < bp.bktCount b')
    (hfp : fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl t.mem).bktSalt b', hsalt_b⟩ u' = fp')
    (hk' : fastKeyAt fl bp θ_bkt s.mem b' loc' = u'.val)
    (hd1 : ∀ b₁ l₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
      fastKeyAt fl bp θ_bkt s.mem b₁ l₁ ≠ u'.val)
    (hd2 : ∀ b₂ l₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₂, l₂) →
      fastKeyAt fl bp θ_bkt s.mem b₂ l₂ ≠ u'.val) :
    loc' < bp.bktCount b' ∧ ∃ u : Fin fl.U,
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).bktSalt b', hsalt_b⟩ u = fp' ∧
      fastKeyAt fl bp θ_bkt t.mem b' loc' = u.val ∧
      (∀ b₁ l₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₁, l₁) →
        fastKeyAt fl bp θ_bkt t.mem b₁ l₁ ≠ u.val) ∧
      (∀ b₂ l₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₂, l₂) →
        fastKeyAt fl bp θ_bkt t.mem b₂ l₂ ≠ u.val) := by
  refine ⟨hl', u', hfp, (hkey' b' hb' loc' hl').trans hk', fun b₁ l₁ hm₁ => ?_,
    fun b₂ l₂ hm₂ => ?_⟩
  · have hc1 := htiers.cur_tier.sound _ _ _ hm₁
    rw [hkey' b₁ hc1.1 l₁ hc1.2.1]
    exact hd1 b₁ l₁ hm₁
  · have hh := htiers.old_half
    rw [ite_eq_left hsub] at hh
    obtain ⟨_, hb₂, hl₂, _⟩ := hh.2.2.2.2.2 _ b₂ l₂ hm₂
    rw [hkey' b₂ hb₂ l₂ hl₂]
    exact hd2 b₂ l₂ hm₂

private theorem commitTry_bt_slice_inv {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s t : Memory.State} {curTr oldTr : BufTrie}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {slTry : BTreeSlice}
    {tryMap : ℕ → Option ℕ}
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
    (hbt_pres : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem)
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc')
    (hrepT : (fl.btL.toSliceRef (extractFastMeta fl s.mem).tryBkt
        (tryRoleOf ((extractFastMeta fl s.mem).curRole
          (extractFastMeta fl s.mem).tryBkt))).MemRep fl.btL.nSlice slTry s.mem)
    (hvT : ValidWhpSlice fl.N (extractFastMeta fl s.mem).tryIns slTry tryMap)
    (hsT : ∀ fp loc, tryMap fp = some loc → loc < (extractFastMeta fl s.mem).tryPos ∧
      ∃ u : Fin fl.U, fastKeyAt fl bp θ_bkt s.mem (extractFastMeta fl s.mem).tryBkt loc = u.val ∧
        mapBTree (extractFastMeta fl s.mem).tryBkt
          (fpHash fl.c fl.U fl.N θ_fp
            ⟨(extractFastMeta fl s.mem).bktSalt (extractFastMeta fl s.mem).tryBkt,
              (hinv.bkt_meta_bounds _ (htiers.try_inv hta1).tryBkt_lt).bktSalt_lt⟩ u) =
          some loc ∧
        fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl s.mem).trySalt, (htiers.try_inv hta1).trySalt_lt⟩ u = fp) :
    ∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), FastBTreeSliceInv fl bp θ_bkt θ_fp t.mem mapCur
      mapOld b' (hsalt_t b' hb')
      (Function.update mapBTree (extractFastMeta fl s.mem).tryBkt tryMap b') := by
  set fm := extractFastMeta fl s.mem
  have ht_inv := htiers.try_inv hta1
  have hbs_fn := congrArg FastEpochMeta.bktSalt hfm
  have hrl_fn := congrArg FastEpochMeta.curRole hfm
  have hci_fn := congrArg FastEpochMeta.curIns hfm
  intro b' hb'
  by_cases he : b' = fm.tryBkt
  · subst he
    have hsalt_tb := (congrFun hbs_fn fm.tryBkt).trans (Function.update_self _ _ _)
    have hrl_tb := (congrFun hrl_fn fm.tryBkt).trans (Function.update_self _ _ _)
    have hci_tb := (congrFun hci_fn fm.tryBkt).trans (Function.update_self _ _ _)
    have hbt_tb : (fl.btL.toSliceRef fm.tryBkt
        ((extractFastMeta fl t.mem).curRole fm.tryBkt)).MemRep fl.btL.nSlice slTry t.mem := by
      rw [hrl_tb]
      exact hbt_pres fm.tryBkt hb' _ (tryRoleOf_lt_and_ne _).1 slTry hrepT
    have hv_tb : ValidWhpSlice fl.N ((extractFastMeta fl t.mem).curIns fm.tryBkt)
        slTry (Function.update mapBTree fm.tryBkt tryMap fm.tryBkt) := by
      rw [hci_tb, Function.update_self]
      exact hvT
    refine ⟨⟨slTry, hbt_tb, hv_tb⟩, fun fp' loc' hm => ?_⟩
    rw [Function.update_self] at hm
    obtain ⟨hl_tp, u', hk', hmb_old, hfp_ts⟩ := hsT fp' loc' hm
    obtain ⟨_, u_old, _, hk_old, hd1, hd2⟩ :=
      (htiers.bt_tier fm.tryBkt hb').sound _ loc' hmb_old
    rw [Fin.ext (hk_old.symm.trans hk')] at hd1 hd2
    exact commitTry_bt_sound_rest hinv htiers ht_inv.subStep_lt hkey' hb' (htp_cnt ▸ hl_tp)
      ((congrArg (fun x : Fin (sMaxWhp fl.c fl.N) => fpHash fl.c fl.U fl.N θ_fp x u')
        (Fin.ext hsalt_tb)).trans hfp_ts) hk' hd1 hd2
  · have hbs_ne := (congrFun hbs_fn b').trans (Function.update_of_ne he _ _)
    have hrl_ne := (congrFun hrl_fn b').trans (Function.update_of_ne he _ _)
    have hci_ne := (congrFun hci_fn b').trans (Function.update_of_ne he _ _)
    obtain ⟨sl', hrep', hv'⟩ := (htiers.bt_tier b' hb').slice
    have hbt_ne : (fl.btL.toSliceRef b' ((extractFastMeta fl t.mem).curRole b')).MemRep
        fl.btL.nSlice sl' t.mem := by
      rw [hrl_ne]
      exact hbt_pres b' hb' _ (hinv.bkt_meta_bounds b' hb').curRole_lt sl' hrep'
    have hv_ne : ValidWhpSlice fl.N ((extractFastMeta fl t.mem).curIns b')
        sl' (Function.update mapBTree fm.tryBkt tryMap b') := by
      rw [hci_ne, Function.update_of_ne he]
      exact hv'
    refine ⟨⟨sl', hbt_ne, hv_ne⟩, fun fp' loc' hm => ?_⟩
    rw [Function.update_of_ne he] at hm
    obtain ⟨hl', u', hfp', hk', hd1, hd2⟩ := (htiers.bt_tier b' hb').sound fp' loc' hm
    exact commitTry_bt_sound_rest hinv htiers ht_inv.subStep_lt hkey' hb' hl'
      ((congrArg (fun x : Fin (sMaxWhp fl.c fl.N) => fpHash fl.c fl.U fl.N θ_fp x u')
        (Fin.ext hbs_ne)).trans hfp') hk' hd1 hd2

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
    (hbt_pres : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem)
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
  set fm := extractFastMeta fl s.mem
  have ht_inv := htiers.try_inv hta1
  obtain ⟨slTry, tryMap, hrepT, hvT, hsT, hcT⟩ := ht_inv.slice_refines
  have hbs_fn := congrArg FastEpochMeta.bktSalt hfm
  have hsalt_tb : (extractFastMeta fl t.mem).bktSalt fm.tryBkt = fm.trySalt :=
    (congrFun hbs_fn fm.tryBkt).trans (Function.update_self _ _ _)
  refine ⟨Function.update mapBTree fm.tryBkt tryMap,
    commitTry_bt_slice_inv hinv htiers hta1 htp_cnt hsalt_t hfm hbt_pres hkey' hrepT hvT hsT,
    fun b' hb' loc' hloc' => ?_, fun _ he => Function.update_of_ne he _ _⟩
  obtain ⟨u', hk', ht'⟩ := htiers.complete b' hb' loc' hloc'
  refine ⟨u', (hkey' b' hb' loc' hloc').trans hk', ?_⟩
  rcases ht' with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · right
    right
    by_cases he : b' = fm.tryBkt
    · subst he
      rw [Function.update_self, congrArg (fun x : Fin (sMaxWhp fl.c fl.N) =>
          fpHash fl.c fl.U fl.N θ_fp x u') (Fin.ext hsalt_tb :
            (⟨_, hsalt_t fm.tryBkt hb'⟩ : Fin (sMaxWhp fl.c fl.N)) =
              ⟨fm.trySalt, ht_inv.trySalt_lt⟩)]
      exact hcT loc' (htp_cnt.symm ▸ hloc') u' hk' h3
    · have hbs_ne : (extractFastMeta fl t.mem).bktSalt b' = fm.bktSalt b' :=
        (congrFun hbs_fn b').trans (Function.update_of_ne he _ _)
      rw [Function.update_of_ne he, congrArg (fun x : Fin (sMaxWhp fl.c fl.N) =>
          fpHash fl.c fl.U fl.N θ_fp x u') (Fin.ext hbs_ne :
            (⟨_, hsalt_t b' hb'⟩ : Fin (sMaxWhp fl.c fl.N)) =
              ⟨fm.bktSalt b', (hinv.bkt_meta_bounds b' hb').bktSalt_lt⟩)]
      exact h3

private theorem commitTry_bkt_meta_bounds {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s t : Memory.State}
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hs_lt : (extractFastMeta fl s.mem).trySalt < sMaxWhp fl.c fl.N)
    (hti_6L : (extractFastMeta fl s.mem).tryIns < 6 * slabScale fl.N ^ 12)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        tryAct := 0, tryPos := 0, tryIns := 0,
        bktSalt := Function.update (extractFastMeta fl s.mem).bktSalt
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).trySalt,
        curRole := Function.update (extractFastMeta fl s.mem).curRole
          (extractFastMeta fl s.mem).tryBkt
          (tryRoleOf ((extractFastMeta fl s.mem).curRole (extractFastMeta fl s.mem).tryBkt)),
        curIns := Function.update (extractFastMeta fl s.mem).curIns
          (extractFastMeta fl s.mem).tryBkt (extractFastMeta fl s.mem).tryIns }) :
    ∀ b' < numBucketsWhp fl.N, FastBucketMetaBounds (extractFastMeta fl t.mem) fl.c fl.N b' := by
  intro b' hb'
  have hbm0 := hinv.bkt_meta_bounds b' hb'
  rw [hfm]
  by_cases he : b' = (extractFastMeta fl s.mem).tryBkt
  · subst he
    refine ⟨?_, ?_, ?_, fun _ _ => ?_⟩ <;> dsimp only <;> rw [Function.update_self]
    · exact hs_lt
    · exact (tryRoleOf_lt_and_ne _).1
    · exact hti_6L.le.trans (Nat.mul_le_mul_right _ (by decide))
    · exact hti_6L
  · refine ⟨?_, ?_, ?_, fun hsc _ => ?_⟩ <;> dsimp only at * <;> rw [Function.update_of_ne he]
    · exact hbm0.bktSalt_lt
    · exact hbm0.curRole_lt
    · exact hbm0.curIns_le
    · exact hbm0.idle_curIns_lt hsc (fun ⟨_, h2⟩ => he h2.symm)

private theorem commitTry_shadow_pres {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s₀ t : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree mapBTree' : ℕ → ℕ → Option ℕ}
    {bs0 : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl s₀.mem).bktSalt b < sMaxWhp fl.c fl.N}
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem bs0 curTr oldTr mapCur mapOld
      mapBTree)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s₀.mem with
        tryAct := 0, tryPos := 0, tryIns := 0,
        bktSalt := Function.update (extractFastMeta fl s₀.mem).bktSalt
          (extractFastMeta fl s₀.mem).tryBkt (extractFastMeta fl s₀.mem).trySalt,
        curRole := Function.update (extractFastMeta fl s₀.mem).curRole
          (extractFastMeta fl s₀.mem).tryBkt
          (tryRoleOf ((extractFastMeta fl s₀.mem).curRole (extractFastMeta fl s₀.mem).tryBkt)),
        curIns := Function.update (extractFastMeta fl s₀.mem).curIns
          (extractFastMeta fl s₀.mem).tryBkt (extractFastMeta fl s₀.mem).tryIns })
    (hbt_pres : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem)
    (hmap_ne : ∀ b' ≠ (extractFastMeta fl s₀.mem).tryBkt, mapBTree' b' = mapBTree b') :
    ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl t.mem).shadowCode b' ≠ 0 →
      FastShadowCompInv fl bp t.mem mapBTree' b' := by
  intro b' hb' hsc'
  rw [hfm] at hsc'
  have hne : b' ≠ (extractFastMeta fl s₀.mem).tryBkt :=
    fun he => hsc' (he ▸ (htiers.try_inv hta1).shadowCode_zero)
  obtain ⟨h1, _, h3, h4, slSh, shMap, hrep_s, hv_s, heq_s⟩ := htiers.shadow b' hb' hsc'
  refine ⟨?_, ?_, ?_, ?_, slSh, shMap, ?_, ?_, ?_⟩ <;> rw [hfm] <;> dsimp only
  · exact h1
  · exact fun ⟨h0, _⟩ => Nat.zero_ne_one h0
  · exact h3
  · exact (Function.update_of_ne hne _ _).symm ▸ h4
  · exact (Function.update_of_ne hne _ _).symm ▸
      hbt_pres b' hb' _ (shadowRoleOf_lt_and_ne _).1 slSh hrep_s
  · exact hv_s
  · exact fun fp => hmap_ne b' hne ▸ heq_s fp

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
  set fm := extractFastMeta fl s₀.mem
  obtain ⟨curTr, oldTr, mapCur, mapOld, mapBTree, htiers⟩ := hinv.tiers
  have ht_inv := htiers.try_inv hta1
  have hb := ht_inv.tryBkt_lt
  obtain ⟨_, _, _, h8L_N, hsmax_N, _⟩ := large_bounds_lt_n_max hv.thresh_le
  have hts_N : fm.trySalt ≤ fl.N := ht_inv.trySalt_lt.le.trans hsmax_N.le
  have hti_5L : fm.tryIns ≤ 5 * slabScale fl.N ^ 12 := by
    have hwork := ht_inv.work_le
    rw [htp_cnt, Nat.sub_self, mul_zero, add_zero] at hwork
    dsimp only [fm]
    omega
  have h1_L12 : 1 ≤ slabScale fl.N ^ 12 := Nat.one_le_pow 12 (slabScale fl.N) (slabScale_pos fl.N)
  have hti_6L : fm.tryIns < 6 * slabScale fl.N ^ 12 := by omega
  have hti_N : fm.tryIns ≤ fl.N := hti_6L.le.trans (by omega)
  have hS : ∀ a ∈ fl.mp.bktMetaReg ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 9},
      TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound (b := 0) (shRole := 0) hv (Or.inr ha)
    all_goals exact Or.inl ⟨by omega, by omega⟩
  refine Memory.Triple.mono (commitTrySaltProg_framedTriple hwf (hinv.ready hv rfl) hb hts_N hti_N)
    le_rfl fun _ t ⟨hmod, hwt, hfr, _, hsl, hfm, hbt_pres⟩ => ?_
  obtain ⟨hpt', hsys', hsb', hsf', href', hN', hm1', htr', hkey'⟩ := shadow_frame_preserves hv hS
    hmod hsl hinv.param_table hinv.bp_inv hinv.seed_bkt hinv.seed_fp hinv.refines
  obtain ⟨hcur', hold_rep', hold_half'⟩ := shadow_cur_old_preserves htiers htr' hkey'
    (by rw [hfm]) (by rw [hfm]) (by rw [hfm]) (fun hnsub => absurd ht_inv.subStep_lt hnsub)
  have hbm' := commitTry_bkt_meta_bounds hinv ht_inv.trySalt_lt hti_6L hfm
  obtain ⟨mapBTree', hbt', hcomp', hmap_ne⟩ := commitTry_bt_complete hinv htiers hta1 htp_cnt
    (fun b' hb' => (hbm' b' hb').bktSalt_lt) hfm hbt_pres hkey'
  have hcb := congrArg FastEpochMeta.curBufRole hfm
  have hss := congrArg FastEpochMeta.subStep hfm
  have hta0 := congrArg FastEpochMeta.tryAct hfm
  refine ⟨hmod, hwt, hfr,
    { param_table := hpt', hdr_N := hN'.trans hinv.hdr_N, mode_zero := hm1'.trans hinv.mode_zero,
      seed_bkt := hsb', seed_fp := hsf', bp_inv := hsys', bkt_le_capMax := hinv.bkt_le_capMax,
      refines := href', role_lt := hcb ▸ hinv.role_lt, subStep_lt := hss ▸ hinv.subStep_lt,
      bkt_meta_bounds := hbm', tiers := ?_ },
    hfm⟩
  refine ⟨curTr, oldTr, mapCur, mapOld, mapBTree', hcur', hss ▸ htiers.cur_item_le,
    htiers.cur_node_le, hold_rep', hold_half', hbt', hcomp',
    commitTry_shadow_pres htiers hta1 hfm hbt_pres hmap_ne,
    hta0 ▸ Nat.zero_le _, fun hta => ?_⟩
  rw [hfm] at hta
  cases hta

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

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
