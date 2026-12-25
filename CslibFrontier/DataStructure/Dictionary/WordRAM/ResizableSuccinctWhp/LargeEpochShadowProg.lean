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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBpOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg

/-!
# Large-Epoch Deamortized Shadow Compaction (`LargeEpochShadowProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) built on
`LargeEpochShadowCommitProg`, `LargeEpochBpOpsProg`, and `LargeEpochBTreeOpsProg`: deamortized
per-bucket shadow-slice compaction (`fastShadowSteps8Prog`), certified with `Memory.FramedTriple`
specs preserving `FastEpochInvGen` on **100%** of hash seeds and parameter-free
`RealizesBounded .exact` certificates (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastShadowPost`: batch preservation
  postcondition for per-bucket shadow compaction.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastShadowStepCost`,
  `fastShadowSteps8Prog`: worst-case `memoryCost` bound (`cost ≤ fastShadowStepCost c` per step,
  so native Word-RAM instructions are `O(memoryCost + 1)`) and `8`-step batched deamortized
  shadow-compaction program (`cost ≤ 8 * fastShadowStepCost c`, `¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastShadowSteps8Prog_framedTriple`,
  `fastShadowSteps8Prog_eq_of_shadowZero`, `realizesBounded_fastShadowSteps8`: `Memory.FramedTriple`
  specification, inactive-bucket state-preservation equation, and `RealizesBounded .exact`
  certificate for `fastShadowSteps8Prog`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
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

private theorem capMax_le_N {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    capMaxWhp fl.N ≤ fl.N := by
  obtain ⟨_, _, _, h8, _⟩ := large_bounds_lt_n_max hv.thresh_le
  unfold capMaxWhp
  omega

private structure FastShadowBodyTailArgs where
  pBase : ℕ
  b : ℕ
  shPos : ℕ
  cnt : ℕ
  fp : ℕ
  deriving DecidableEq

private word_enc_structure encFastShadowBodyTailArgs : FastShadowBodyTailArgs where
  pBase : wordWords, b : wordWords, shPos : wordWords, cnt : wordWords, fp : wordWords

private instance : WordEncoding FastShadowBodyTailArgs := ⟨5, encFastShadowBodyTailArgs⟩

private def fastShadowBodyTailProg : FastShadowBodyTailArgs → Memory.Prog Unit
  | args => do
    let nCap ← Memory.read (args.pBase + 0)
    let cRole ← fastReadBktLaneProg (args.pBase, (args.b, 12))
    let (lkHit, lkLoc) ← fastBTreeLookupProg ⟨args.pBase, args.b, cRole, args.fp⟩
    let shRole ← shadowRoleProg cRole
    let shIns ← fastReadBktLaneProg (args.pBase, (args.b, 14))
    let shIns' ←
      if lkHit = 1 ∧ lkLoc = args.shPos ∧ shIns < nCap then do
        fastBTreeInsertProg ⟨args.pBase, args.b, shRole, args.fp, args.shPos⟩
        pure (shIns + 1)
      else
        pure shIns
    if args.shPos + 1 < args.cnt ∧ args.cnt ≤ nCap then do
      fastWriteBktLaneProg ⟨args.pBase, args.b, 14, shIns'⟩
      fastWriteBktLaneProg ⟨args.pBase, args.b, 15, args.shPos + 2⟩
    else
      fastCommitShadowProg ⟨args.pBase, args.b, shRole, shIns'⟩

private def FastShadowBodyTailPre (w : ℕ) (args : FastShadowBodyTailArgs) (s : Memory.State) :
    Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    args.b < numBucketsWhp fl.N ∧
    (extractFastMeta fl s.mem).shadowCode args.b ≠ 0 ∧
    args.shPos < capMaxWhp fl.N ∧ args.fp < 2 ^ fpBitsWhp fl.N

private def extractFastMetaStep (fm : FastEpochMeta) (b shPos cnt shIns₁ : ℕ) : FastEpochMeta :=
  if shPos + 1 < cnt then
    { fm with
      shadowIns := Function.update fm.shadowIns b shIns₁
      shadowCode := Function.update fm.shadowCode b (shPos + 2) }
  else
    { fm with
      curRole := Function.update fm.curRole b (shadowRoleOf (fm.curRole b))
      curIns := Function.update fm.curIns b shIns₁
      shadowIns := Function.update fm.shadowIns b 0
      shadowCode := Function.update fm.shadowCode b 0 }

private def ShMapTrunc (mapBTree : ℕ → ℕ → Option ℕ) (b shPos : ℕ)
    (shMap₁ : ℕ → Option ℕ) : Prop :=
  ∀ fp', shMap₁ fp' = match mapBTree b fp' with
    | some loc => if loc < shPos + 1 then some loc else none
    | none => none

private theorem shadowBodyTail_pre_bounds {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b shPos : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s.mem).shadowCode b ≠ 0)
    (hsh_lt : shPos < capMaxWhp fl.N) :
    let fm := extractFastMeta fl s.mem
    shPos < 2 ^ valLaneBitsWhp fl.N ∧ fm.shadowIns b < fl.N ∧
    fm.shadowIns b ≤ 8 * slabScale fl.N ^ 12 ∧ shPos + 2 < 2 ^ w := by
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  have hs_inv := htiers.shadow b hb hsc
  have h5 := Nat.le_mul_of_pos_right 5 (Nat.sub_pos_of_lt hs_inv.shPos_lt)
  have h45 := (Nat.add_le_add_left h5 _).trans hs_inv.work_le
  obtain ⟨_, _, _, h8, _⟩ := large_bounds_lt_n_max hv.thresh_le
  have hN_fit : fl.N < 2 ^ w := hv.N_le_U.trans_lt hv.fits_U
  have h12 : 0 < slabScale fl.N ^ 12 := Nat.pow_pos (slabScale_pos fl.N)
  rw [two_pow_valLaneBitsWhp]
  unfold capMaxWhp at hsh_lt
  exact ⟨by omega, by omega, by omega, by omega⟩

private structure ShadowBodySetup (w pBase b shPos fp cr sr ins : ℕ)
    (s s₁ s₂ s₃ : Memory.State) : Prop where
  small : ∀ {k : ℕ}, k < 2048 → Fits w k
  sh2 : Fits w (shPos + 2)
  sh1 : Fits w (shPos + 1)
  ins1 : Fits w (ins + 1)
  pp : FastProgPre w pBase s
  cr_r : (Memory.spec 0).clientResult s (fastReadBktLaneProg (pBase, (b, 12))) = cr
  cr_s : (Memory.spec 0).clientState s (fastReadBktLaneProg (pBase, (b, 12))) = s
  lk_s : (Memory.spec 0).clientState s (fastBTreeLookupProg ⟨pBase, b, cr, fp⟩) = s
  sr_r : (Memory.spec 0).clientResult s (shadowRoleProg cr) = sr
  sr_s : (Memory.spec 0).clientState s (shadowRoleProg cr) = s
  i14_r : (Memory.spec 0).clientResult s (fastReadBktLaneProg (pBase, (b, 14))) = ins
  i14_s : (Memory.spec 0).clientState s (fastReadBktLaneProg (pBase, (b, 14))) = s
  bi_s : (Memory.spec 0).clientState s (fastBTreeInsertProg ⟨pBase, b, sr, fp, shPos⟩) = s₁
  w1_s : (Memory.spec 0).clientState s₁ (fastWriteBktLaneProg ⟨pBase, b, 14, ins + 1⟩) = s₂
  w0_s : (Memory.spec 0).clientState s (fastWriteBktLaneProg ⟨pBase, b, 14, ins⟩) = s₃
  q : FastBTreeQueryPre w ⟨pBase, b, cr, fp⟩ s
  kv : FastBTreeKVPre w ⟨pBase, b, sr, fp, shPos⟩ s
  p1 : FastProgPre w pBase s₁
  p2 : FastProgPre w pBase s₂
  p3 : FastProgPre w pBase s₃

private theorem fastShadowBodyTail_setup {w pBase b shPos cnt fp : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : FastShadowBodyTailPre w ⟨pBase, b, shPos, cnt, fp⟩ s) :
    ∃ (cr sr ins : ℕ) (s₁ s₂ s₃ : Memory.State),
      ShadowBodySetup w pBase b shPos fp cr sr ins s s₁ s₂ s₃ := by
  obtain ⟨_, fl, _, _, _, _, _, rfl, hv, hinv, hb, hsc, hsh_lt, hfp⟩ := h
  dsimp only at hb hsc hsh_lt hfp
  have hr := hinv.ready hv rfl
  obtain ⟨hval, hins_N, hins_le, hsh2⟩ := shadowBodyTail_pre_bounds hv hinv hb hsc hsh_lt
  have hbm := hinv.bkt_meta_bounds b hb
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb).slice
  obtain ⟨slSh, shMap, hrep_sh, hv_sh, _⟩ := (htiers.shadow b hb hsc).slice_refines
  let cr := (extractFastMeta fl s.mem).curRole b
  let sr := shadowRoleOf cr
  let ins := (extractFastMeta fl s.mem).shadowIns b
  have hsr_lt : sr < 3 := (shadowRoleOf_lt_and_ne cr).1
  have hcr := client_of_load_framedTriple
    (readBktLane_ft hr rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb))
  have hlk := client_of_load_framedTriple (fastBTreeLookupProg_framedTriple
    (args := ⟨fl.pBase, b, cr, fp⟩) hr rfl hb hbm.curRole_lt hbm.curIns_le hrep_sl hv_sl hfp)
  have hsr := client_of_load_framedTriple (shadowRoleProg_ft (w := w) (r := cr) (s := s))
  have hi := client_of_load_framedTriple (readBktLane_ft hr rfl hb (by decide : 14 < 16)
    (v := ins) (by simp only [ins, extractFastMeta, hb, ↓reduceIte]))
  obtain ⟨_, s₁, -, hbi_s, -, -, hwf₁, -, hr₁, -⟩ := (fastBTreeInsertProg_framedTriple
    (args := ⟨fl.pBase, b, sr, fp, shPos⟩)
    hwf hr rfl hb hsr_lt hins_le hrep_sh hv_sh hfp hval).exists_eq
  have h14 : (14 : ℕ) = 5 ∨ (12 ≤ 14 ∧ 14 < 16) := Or.inr (by decide)
  have hw1 := fastWriteBktLane_client_ok (lane := 14) (val := ins + 1) hr₁ hwf₁ hb h14
    (Nat.succ_le_of_lt hins_N)
  have hw0 := fastWriteBktLane_client_ok (lane := 14) (val := ins) hr hwf hb h14 hins_N.le
  exact ⟨cr, sr, ins, s₁, _, _, ⟨fun hk => hv.fits_of_lt_2048 hk, hsh2,
    Nat.lt_trans (Nat.lt_succ_self (shPos + 1)) hsh2,
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hins_N) (hv.N_le_U.trans_lt hv.fits_U), ⟨fl, rfl, hr⟩,
    hcr.1, hcr.2, hlk.2, hsr.1, hsr.2, hi.1, hi.2, hbi_s, rfl, rfl,
    ⟨fl, _, sl, _, rfl, hr, hb, hbm.curRole_lt, hbm.curIns_le, hrep_sl, hv_sl, hfp⟩,
    ⟨fl, _, slSh, shMap, rfl, hr, hb, hsr_lt, hins_le, hrep_sh, hv_sh, hfp, hval⟩,
    ⟨fl, rfl, hr₁⟩, ⟨fl, rfl, hw1.2⟩, ⟨fl, rfl, hw0.2⟩⟩⟩

private theorem realizesBounded_fastShadowBodyTail :
    RealizesBounded .exact fastShadowBodyTailProg
      (WordEncoding.encode (α := FastShadowBodyTailArgs)) (WordEncoding.encode (α := Unit))
      FastShadowBodyTailPre (fun _ _ => 0) := by
  realize [realizesBounded_fastReadBktLane, realizesBounded_fastBTreeLookup,
    realizesBounded_shadowRole, realizesBounded_fastBTreeInsert,
    realizesBounded_fastWriteBktLane, realizesBounded_fastCommitShadow]
  all_goals
    rcases d with ⟨pBase, b, shPos, cnt, fp⟩
    obtain ⟨_, _, _, _, _, _, hs⟩ := fastShadowBodyTail_setup hmem h
    try simp only [hs.cr_s, hs.cr_r, hs.lk_s, hs.sr_s, hs.sr_r, hs.i14_s, hs.i14_r,
      hs.bi_s, hs.w1_s, hs.w0_s]
    first
    | with_reducible exact hs.pp | with_reducible exact hs.p1 | with_reducible exact hs.p2
    | with_reducible exact hs.p3 | with_reducible exact hs.q | with_reducible exact hs.kv
    | exact hs.sh2 | exact hs.sh1 | exact hs.ins1 | exact hs.small (by decide)

private theorem shMap_step_eq {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ}
    {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {b shPos : ℕ}
    {shMap : ℕ → Option ℕ} {hsalt : (extractFastMeta fl mem).bktSalt b < sMaxWhp fl.c fl.N}
    (hsound : ∀ fp loc, mapBTree b fp = some loc →
      loc < bp.bktCount b ∧ ∃ u : Fin fl.U,
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl mem).bktSalt b, hsalt⟩ u = fp ∧
        fastKeyAt fl bp θ_bkt mem b loc = u.val ∧
        (∀ b₁ loc₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₁, loc₁) →
          fastKeyAt fl bp θ_bkt mem b₁ loc₁ ≠ u.val) ∧
        (∀ b₂ loc₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₂, loc₂) →
          fastKeyAt fl bp θ_bkt mem b₂ loc₂ ≠ u.val))
    (u : Fin fl.U) (hu_val : fastKeyAt fl bp θ_bkt mem b shPos = u.val)
    (hsh_eq : ∀ fp', shMap fp' = match mapBTree b fp' with
      | some loc => if loc < shPos then some loc else none | none => none)
    (fp_u : ℕ) (hfp_def : fp_u = fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl mem).bktSalt b, hsalt⟩ u) :
    ShMapTrunc mapBTree b shPos
      (if mapBTree b fp_u = some shPos then Function.update shMap fp_u (some shPos)
        else shMap) := by
  intro fp'
  have hne (h : fp' ≠ fp_u ∨ mapBTree b fp_u ≠ some shPos) (hm : mapBTree b fp' = some shPos) :
      False := by
    obtain ⟨_, u', hfp', hk', _⟩ := hsound fp' shPos hm
    have hu' : u' = u := Fin.ext (hk'.symm.trans hu_val)
    subst hu'
    exact h.elim (· (hfp'.symm.trans hfp_def.symm)) (· ((hfp'.symm.trans hfp_def.symm) ▸ hm))
  by_cases hhit : mapBTree b fp_u = some shPos
  · rw [ite_eq_left hhit]
    by_cases hfp : fp' = fp_u
    · subst hfp
      rw [Function.update_self, hhit]
      exact (ite_eq_left (Nat.lt_succ_self _)).symm
    · rw [Function.update_of_ne hfp, hsh_eq fp']
      cases hm : mapBTree b fp' with
      | none => rfl
      | some loc =>
        have hloc : loc ≠ shPos := fun he => hne (Or.inl hfp) (he ▸ hm)
        exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right hhit, hsh_eq fp']
    cases hm : mapBTree b fp' with
    | none => rfl
    | some loc =>
      have hloc : loc ≠ shPos := fun he => hne (Or.inr hhit) (he ▸ hm)
      exact if_congr (by omega) rfl rfl

private theorem shadow_tail_write_ft {fl : FastEpochLayout} {w b shPos cnt shRole shIns' : ℕ}
    {s₁ : Memory.State} (hwf₁ : Memory.WellFormed w s₁) (hr₁ : FastLayoutReady w fl s₁)
    (hb : b < numBucketsWhp fl.N)
    (hrole : shRole = shadowRoleOf ((extractFastMeta fl s₁.mem).curRole b))
    (hrole_N : shRole ≤ fl.N) (hins : shIns' ≤ fl.N) (hcnt : cnt ≤ fl.N) :
    Memory.FramedTriple w s₁
      (if shPos + 1 < cnt ∧ cnt ≤ fl.N then do
         fastWriteBktLaneProg ⟨fl.pBase, b, 14, shIns'⟩
         fastWriteBktLaneProg ⟨fl.pBase, b, 15, shPos + 2⟩
       else
         fastCommitShadowProg ⟨fl.pBase, b, shRole, shIns'⟩) 42 fl.mp.bktMetaReg fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧ FastLayoutReady w fl t ∧
      BktSlotsPres fl 12 s₁.mem t.mem ∧
      extractFastMeta fl t.mem =
        extractFastMetaStep (extractFastMeta fl s₁.mem) b shPos cnt shIns' := by
  by_cases hadv : shPos + 1 < cnt
  · rw [ite_eq_left ⟨hadv, hcnt⟩]
    exact (writeShadowLanes_step hr₁ hwf₁ hb hins (by omega : shPos + 2 ≤ fl.N)).mono
      (by decide) fun _ _ ⟨hwf₂, hfr₂, hr₂, hsl₂, _, hfm₂⟩ => ⟨hwf₂, hfr₂, hr₂,
        fun slot hs hm => hsl₂ slot hs (by omega) (by omega),
        by simp only [extractFastMetaStep, ite_eq_left hadv, hfm₂]⟩
  · rw [ite_eq_right fun h => hadv h.1]
    exact (fastCommitShadowProg_framedTriple hwf₁ hr₁ rfl hb hrole_N hins).mono le_rfl
      fun _ t ⟨hwt, hft, hrt, hfm, hsl⟩ => ⟨hwt, hft, hrt,
        fun slot hs hm => hsl slot hs (by omega) (by omega) (by omega) (by omega),
        by simp only [extractFastMetaStep, ite_eq_right hadv, ← hrole, hfm]⟩

private def ShadowBodyOut (fl : FastEpochLayout) (bp : BlockPoolState) (w b shPos : ℕ)
    (mapBTree : ℕ → ℕ → Option ℕ) (s₀ t : Memory.State) : Prop :=
  let fm := extractFastMeta fl s₀.mem
  let shRole := shadowRoleOf (fm.curRole b)
  Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
  BktSlotsPres fl 6 s₀.mem t.mem ∧
  ∃ (shIns₁ : ℕ) (shMap₁ : ℕ → Option ℕ) (slSh₁ : BTreeSlice),
    shIns₁ ≤ fm.shadowIns b + 1 ∧
    (fl.btL.toSliceRef b shRole).MemRep fl.btL.nSlice slSh₁ t.mem ∧
    ValidWhpSlice fl.N shIns₁ slSh₁ shMap₁ ∧ ShMapTrunc mapBTree b shPos shMap₁ ∧
    BtOtherPres fl b shRole s₀.mem t.mem ∧
    extractFastMeta fl t.mem = extractFastMetaStep fm b shPos (bp.bktCount b) shIns₁

section ShadowStepCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {w slack b : ℕ}
  {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State} {curTr oldTr : BufTrie}
  {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}

private theorem fastShadowBodyTail_write_ft (hv : fl.Valid w s₀.frontier)
    (hb : b < numBucketsWhp fl.N) (hcnt_le : bp.bktCount b ≤ fl.N) {shIns₁ : ℕ}
    {s₁ : Memory.State} (hfr₁ : s₁.frontier = s₀.frontier) (hwf₁ : Memory.WellFormed w s₁)
    (hr₁ : FastLayoutReady w fl s₁)
    (hfm₁ : extractFastMeta fl s₁.mem = extractFastMeta fl s₀.mem)
    (hins_le : shIns₁ ≤ (extractFastMeta fl s₀.mem).shadowIns b + 1) (hins_N : shIns₁ ≤ fl.N)
    (hsl₁ : BktSlotsPres fl 6 s₀.mem s₁.mem) {shMap₁ : ℕ → Option ℕ} {slSh₁ : BTreeSlice}
    (hrep₁ : (fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b))).MemRep
      fl.btL.nSlice slSh₁ s₁.mem)
    (hv₁ : ValidWhpSlice fl.N shIns₁ slSh₁ shMap₁)
    (hsmap₁ : ShMapTrunc mapBTree b ((extractFastMeta fl s₀.mem).shadowCode b - 1) shMap₁)
    (hbt_o₁ : BtOtherPres fl b (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)) s₀.mem
      s₁.mem) :
    let fm := extractFastMeta fl s₀.mem
    let shPos := fm.shadowCode b - 1
    let shRole := shadowRoleOf (fm.curRole b)
    Memory.FramedTriple w s₁
      (if shPos + 1 < bp.bktCount b ∧ bp.bktCount b ≤ fl.N then do
         fastWriteBktLaneProg ⟨fl.pBase, b, 14, shIns₁⟩
         fastWriteBktLaneProg ⟨fl.pBase, b, 15, shPos + 2⟩
       else
         fastCommitShadowProg ⟨fl.pBase, b, shRole, shIns₁⟩) 42
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t => ShadowBodyOut fl bp w b shPos mapBTree s₀ t := by
  dsimp only
  have hshRole_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)).1
  have h3N : 3 ≤ fl.N := (by decide : 3 ≤ 4).trans (four_le_of_whpThreshold_le hv.thresh_le)
  have htw := shadow_tail_write_ft (shPos := (extractFastMeta fl s₀.mem).shadowCode b - 1)
    hwf₁ hr₁ hb (by rw [hfm₁]) (hshRole_lt.le.trans h3N) hins_N hcnt_le
  obtain ⟨_, t, -, ht_eq, htw_eq, -, hwf₂, hfr₂, hr₂, hsl₂, hfm₂⟩ := htw.exists_eq
  have hout : ∀ a, a ∉ fl.mp.bktMetaReg → t.mem a = s₁.mem a := fun a ha => by
    rw [← ht_eq, ← clientState_width w]
    exact htw.mem_eq_of_frontier_eq (by rw [clientState_width w, ht_eq]; exact hfr₂) a ha
  exact Memory.FramedTriple.call_eq_tail htw_eq Set.subset_union_right
    ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
      fun slot hs hm => (hsl₂ slot hs (by omega)).trans (hsl₁ slot hs hm),
      shIns₁, shMap₁, slSh₁, hins_le,
      bktMeta_mod_preserves_btree hv hb hshRole_lt hout hsl₂ hrep₁, hv₁, hsmap₁,
      fun b' hb' r' hr' hne sl₂ hrep₂ => bktMeta_mod_preserves_btree hv hb' hr' hout hsl₂
        (hbt_o₁ b' hb' r' hr' hne sl₂ hrep₂),
      by rw [hfm₂, hfm₁]⟩

private theorem fastShadowBodyTail_tail_ft (hwf : Memory.WellFormed w s₀)
    (hv : fl.Valid w s₀.frontier) (hr : FastLayoutReady w fl s₀)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0)
    (hcnt_le : bp.bktCount b ≤ fl.N) (u : Fin fl.U)
    (hu_val : fastKeyAt fl bp θ_bkt s₀.mem b ((extractFastMeta fl s₀.mem).shadowCode b - 1) =
      u.val)
    {lkHit lkLoc : ℕ}
    (hlk_iff : (lkHit = 1 ∧ lkLoc = (extractFastMeta fl s₀.mem).shadowCode b - 1) ↔
      mapBTree b (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u) =
        some ((extractFastMeta fl s₀.mem).shadowCode b - 1)) :
    let fm := extractFastMeta fl s₀.mem
    let shPos := fm.shadowCode b - 1
    let shRole := shadowRoleOf (fm.curRole b)
    let fp_u := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
    Memory.FramedTriple w s₀
      (do
        let shIns₁ ←
          if lkHit = 1 ∧ lkLoc = shPos ∧ fm.shadowIns b < fl.N then do
            fastBTreeInsertProg ⟨fl.pBase, b, shRole, fp_u, shPos⟩
            pure (fm.shadowIns b + 1)
          else
            pure (fm.shadowIns b)
        if shPos + 1 < bp.bktCount b ∧ bp.bktCount b ≤ fl.N then do
          fastWriteBktLaneProg ⟨fl.pBase, b, 14, shIns₁⟩
          fastWriteBktLaneProg ⟨fl.pBase, b, 15, shPos + 2⟩
        else
          fastCommitShadowProg ⟨fl.pBase, b, shRole, shIns₁⟩) 2483
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t => ShadowBodyOut fl bp w b shPos mapBTree s₀ t := by
  dsimp only
  have hs_inv := htiers.shadow b hb hsc
  obtain ⟨slSh, shMap, hrep_sh, hv_sh, hsh_eq⟩ := hs_inv.slice_refines
  obtain ⟨hval_lt, hshIns_N, hshIns_le, -⟩ := shadowBodyTail_pre_bounds hv hinv hb hsc
    (hs_inv.shPos_lt.trans_le (hinv.bkt_le_capMax b hb))
  have hsmap := shMap_step_eq (htiers.bt_tier b hb).sound u hu_val hsh_eq _ rfl
  have hshRole_lt := (shadowRoleOf_lt_and_ne ((extractFastMeta fl s₀.mem).curRole b)).1
  by_cases hhit : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u) =
      some ((extractFastMeta fl s₀.mem).shadowCode b - 1)
  · obtain ⟨hlk1, hlk2⟩ := hlk_iff.mpr hhit
    rw [ite_eq_left ⟨hlk1, hlk2, hshIns_N⟩]
    have hbi := fastBTreeInsertProg_framedTriple
      (args := ⟨fl.pBase, b, shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b),
        fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u,
        (extractFastMeta fl s₀.mem).shadowCode b - 1⟩)
      hwf hr rfl hb hshRole_lt hshIns_le hrep_sh hv_sh (fpHash_lt fl.c fl.U fl.N θ_fp _ u)
      hval_lt
    refine Memory.FramedTriple.call hbi (c₂ := 42) Set.subset_union_left
      fun _ s₁ h₁ hmod₁ => ?_
    obtain ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hbt_o₁, hsl₁⟩ := h₁
    dsimp only at hsl₁ hrep₁ hv₁ hbt_o₁
    exact fastShadowBodyTail_write_ft hv hb hcnt_le hfr₁ hwf₁ hr₁
      (extractFastMeta_congr_bt hv hshRole_lt hmod₁ hsl₁) le_rfl (by omega)
      (fun slot hs hm => hsl₁ slot hs (by omega) (by omega)) hrep₁ hv₁
      (fun fp' => by simpa only [hhit, ↓reduceIte] using hsmap fp') hbt_o₁
  · rw [ite_eq_right fun h => hhit (hlk_iff.mp ⟨h.1, h.2.1⟩)]
    exact (fastShadowBodyTail_write_ft hv hb hcnt_le rfl hwf hr rfl (Nat.le_succ _) hshIns_N.le
      (fun _ _ _ => rfl) hrep_sh hv_sh
      (fun fp' => by simpa only [hhit, ↓reduceIte] using hsmap fp')
      fun _ _ _ _ _ _ h => h).mono (by omega) fun _ _ h => h

private theorem fastShadowBodyTailProg_framedTriple (hwf : Memory.WellFormed w s₀)
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0)
    (u : Fin fl.U)
    (hu_val : fastKeyAt fl bp θ_bkt s₀.mem b ((extractFastMeta fl s₀.mem).shadowCode b - 1) =
      u.val) :
    let fm := extractFastMeta fl s₀.mem
    let shPos := fm.shadowCode b - 1
    let shRole := shadowRoleOf (fm.curRole b)
    let fp_u := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
    Memory.FramedTriple w s₀
      (fastShadowBodyTailProg ⟨fl.pBase, b, shPos, bp.bktCount b, fp_u⟩) 2775
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg)
      fun _ t => ShadowBodyOut fl bp w b shPos mapBTree s₀ t := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set fp_u := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
  have hr := hinv.ready hv rfl
  have hfr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  obtain ⟨_, hcr_lt, hci_le, _⟩ := hinv.bkt_meta_bounds b hb
  obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb).slice
  have hcnt_le : bp.bktCount b ≤ fl.N := (hinv.bkt_le_capMax b hb).trans (capMax_le_N hv)
  have h0 : s₀.mem (fl.pBase + 0) = fl.N := hinv.param_table 0 (by decide)
  have hrl12 := readBktLane_ft hr rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb)
  have hsr := shadowRoleProg_ft (w := w) (r := fm.curRole b) (s := s₀)
  have hrl14 := readBktLane_ft hr rfl hb (by decide : 14 < 16) (v := fm.shadowIns b)
    (by simp only [fm, extractFastMeta, hb, ↓reduceIte])
  have hlk := fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, b, fm.curRole b, fp_u⟩)
    hr rfl hb hcr_lt hci_le hrep_sl hv_sl (fpHash_lt _ _ _ _ _ _)
  unfold fastShadowBodyTailProg
  dsimp only
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  on_goal 1 =>
    framed_triple_step
    framed_triple_step [h0]
    iterate 4 framed_triple_step
    dsimp only
    cases hmap : mapBTree b fp_u
    · exact fastShadowBodyTail_tail_ft (lkHit := 0) (lkLoc := 0) hwf hv hr hinv htiers hb hsc
        hcnt_le u hu_val ⟨(fun h => nomatch h.1), fun h => nomatch hmap.symm.trans h⟩
    · exact fastShadowBodyTail_tail_ft (lkHit := 1) hwf hv hr hinv htiers hb hsc
        hcnt_le u hu_val ⟨fun h => hmap.trans (congrArg some h.2),
          fun h => ⟨rfl, Option.some.inj (hmap.symm.trans h)⟩⟩
  omega

end ShadowStepCtx

attribute [local irreducible] fastShadowBodyTailProg

/-- Worst-case `Memory.FramedTriple` `memoryCost` (memory-operation) bound per step of
`fastShadowSteps8Prog` as a function of `c` (native Word-RAM instructions are `O(memoryCost + 1)`
via `RealizesBounded .exact`). -/
@[expose] def fastShadowStepCost (c : ℕ) : ℕ :=
  2901 + 4 * dTabWhp c * (cTabWhp c + 2)

private def fastShadowStepProg : ℕ × ℕ → Memory.Prog Unit
  | (pBase, b) => do
    let M ← Memory.read (pBase + 11)
    if b < M then do
      let sc ← fastReadBktLaneProg (pBase, (b, 15))
      if sc ≠ 0 then do
        let cnt ← fastReadBktCntProg (pBase, b)
        let nCap ← Memory.read (pBase + 0)
        if sc - 1 < cnt ∧ cnt ≤ nCap then do
          let (qv, _) ← fastBpReadAtProg (pBase, (b, sc - 1))
          let u_val ← fastFeistelReconProg (pBase, (b, qv))
          let salt ← fastReadBktLaneProg (pBase, (b, 5))
          let fp ← fastFpHashProg (pBase, (salt, u_val))
          fastShadowBodyTailProg ⟨pBase, b, sc - 1, cnt, fp⟩
        else
          pure ()
      else
        pure ()
    else
      pure ()

/-- Postcondition preserved across `fastShadowSteps8Prog`, recording `FastEpochInvGen`, unchanged
frontier, preserved lower-`6` bucket slots (`BktSlotsPres fl 6`), `ShadowScalarsPres`, and active
shadow slack (`k'`). -/
@[expose] def FastShadowPost (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (slack b k' : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop :=
  let fm := extractFastMeta fl s₀.mem
  let fm' := extractFastMeta fl t.mem
  t.frontier = s₀.frontier ∧ FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
  BktSlotsPres fl 6 s₀.mem t.mem ∧ ShadowScalarsPres fl b s₀.mem t.mem ∧
  (fm'.shadowCode b ≠ 0 →
    fm'.curRole b = fm.curRole b ∧
    4 * fm'.shadowIns b + 5 * (bp.bktCount b - (fm'.shadowCode b - 1)) + k' ≤
      20 * slabScale fl.N ^ 12 ∧
    8 * (fm'.curIns b - 6 * slabScale fl.N ^ 12) +
      (bp.bktCount b - (fm'.shadowCode b - 1)) + k' ≤ 4 * slabScale fl.N ^ 12)

private theorem shadowScalarsPres_trans {fl : FastEpochLayout} {b : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (h₁ : ShadowScalarsPres fl b m₀ m₁) (h₂ : ShadowScalarsPres fl b m₁ m₂) :
    ShadowScalarsPres fl b m₀ m₂ :=
  ⟨h₂.curBufRole.trans h₁.curBufRole, h₂.subStep.trans h₁.subStep,
    h₂.drainPos.trans h₁.drainPos, h₂.tryAct.trans h₁.tryAct, h₂.tryBkt.trans h₁.tryBkt,
    h₂.trySalt.trans h₁.trySalt, h₂.tryPos.trans h₁.tryPos, h₂.tryIns.trans h₁.tryIns,
    h₂.bktSalt.trans h₁.bktSalt, fun b' hb =>
      let a := h₁.other b' hb
      let c := h₂.other b' hb
      ⟨c.1.trans a.1, c.2.1.trans a.2.1, c.2.2.1.trans a.2.2.1, c.2.2.2.trans a.2.2.2⟩⟩

private theorem fastShadowStepProg_zero_framedTriple {fl : FastEpochLayout} {w b : ℕ}
    {s₀ : Memory.State} (hr : FastLayoutReady w fl s₀)
    (hzero : b < numBucketsWhp fl.N → (extractFastMeta fl s₀.mem).shadowCode b = 0) :
    Memory.FramedTriple w s₀ (fastShadowStepProg (fl.pBase, b)) 10 ∅ fun _ t => t = s₀ := by
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hr.2.1 11 (by decide)
  have hfr := hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  unfold fastShadowStepProg
  dsimp only
  by_cases hb : b < numBucketsWhp fl.N
  · have h15 : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
        (16 * b + 15) = 0 := by simpa only [extractFastMeta, hb, ↓reduceIte] using hzero hb
    have hne : ¬((0 : ℕ) ≠ 0) := fun h => h rfl
    have hrl15 := fastReadBktLaneProg_framedTriple hr hb (by decide : 15 < 16)
    eapply Memory.FramedTriple.mono (Q := fun _ t => t = s₀)
    · framed_triple_step
      framed_triple_step [h11, eq_true hb]
      framed_triple_step
      framed_triple_step [h15, eq_false hne]
      exact Memory.FramedTriple.pure (c := 0) rfl
    · omega
    · exact fun _ _ h => h
  · eapply Memory.FramedTriple.mono (Q := fun _ t => t = s₀)
    · framed_triple_step
      framed_triple_step [h11, eq_false hb]
      exact Memory.FramedTriple.pure (c := 0) rfl
    · omega
    · exact fun _ _ h => h

private theorem fastShadowStep_finish_post {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ t : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0)
    (hsl1 : 4 * (extractFastMeta fl s₀.mem).shadowIns b +
      5 * (bp.bktCount b - ((extractFastMeta fl s₀.mem).shadowCode b - 1)) + k ≤
      20 * slabScale fl.N ^ 12)
    (hsl2 : 8 * ((extractFastMeta fl s₀.mem).curIns b - 6 * slabScale fl.N ^ 12) +
      (bp.bktCount b - ((extractFastMeta fl s₀.mem).shadowCode b - 1)) + k ≤
      4 * slabScale fl.N ^ 12)
    (hmod : Memory.Modifies
      ((fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b))).ownedSet
        fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) s₀ t)
    (hout : ShadowBodyOut fl bp w b ((extractFastMeta fl s₀.mem).shadowCode b - 1) mapBTree s₀ t) :
    Memory.WellFormed w t ∧
    FastShadowPost slackCur fl bp slack b (k + 1) θ_bkt θ_fp s_abs s₀ t := by
  obtain ⟨hwf', hfr', -, hsl', shIns₁, shMap₁, slSh₁, hins_le, hsh_rep, hsh_valid, hsh_eq,
    hbt_o, hfm'⟩ := hout
  have hs_inv := htiers.shadow b hb hsc
  have hsl5 : BktSlotsPres fl 5 s₀.mem t.mem := fun s hs hl => hsl' s hs (by omega)
  by_cases hadv : (extractFastMeta fl s₀.mem).shadowCode b - 1 + 1 < bp.bktCount b
  · simp only [extractFastMetaStep, ite_eq_left hadv] at hfm'
    have hbm := hinv.bkt_meta_bounds b hb
    obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb).slice
    have hsc_p : ShadowScalarsPres fl b s₀.mem t.mem := shadowScalarsPres_of_bktUpd
      (cr := (extractFastMeta fl s₀.mem).curRole b) (ci := (extractFastMeta fl s₀.mem).curIns b)
      (si := shIns₁) (sc := (extractFastMeta fl s₀.mem).shadowCode b - 1 + 2)
      (by simp only [hfm', Function.update_eq_self])
    have ⟨hsi', hsc'⟩ : (extractFastMeta fl t.mem).shadowIns b = shIns₁ ∧
        (extractFastMeta fl t.mem).shadowCode b = (extractFastMeta fl s₀.mem).shadowCode b - 1 + 2
      := by simp only [hfm', Function.update_self, and_self]
    have hcr' := congrFun (congrArg FastEpochMeta.curRole hfm') b
    have hci' := congrFun (congrArg FastEpochMeta.curIns hfm') b
    dsimp only at hcr' hci'
    refine ⟨hwf', hfr', shadow_tiers_preserve hv hinv htiers hs_inv.not_try hmod hsl5 hsc_p hbt_o
      ⟨hfm' ▸ hbm.bktSalt_lt, hcr'.symm ▸ hbm.curRole_lt, hci'.symm ▸ hbm.curIns_le,
        fun h0 => absurd h0 (by omega)⟩
      ⟨sl, hcr'.symm ▸ hbt_o b hb _ hbm.curRole_lt
        (Or.inr (shadowRoleOf_lt_and_ne _).2.symm) sl hrep_sl, hci'.symm ▸ hv_sl⟩
      (fun _ => ⟨by omega, by simpa only [hfm'] using hs_inv.not_try, by omega, by omega,
        slSh₁, shMap₁, hcr'.symm ▸ hsh_rep, hsi'.symm ▸ hsh_valid, fun fp' => by
          rw [hsc']
          exact hsh_eq fp'⟩), hsl', hsc_p, fun _ => ⟨hcr', by omega, by omega⟩⟩
  · simp only [extractFastMetaStep, ite_eq_right hadv] at hfm'
    have hsh_lt := hs_inv.shPos_lt
    have hL : 0 < slabScale fl.N ^ 12 := Nat.pow_pos (slabScale_pos fl.N)
    have hsm : shMap₁ = mapBTree b := funext fun fp' => by
      rw [hsh_eq fp']
      cases hm' : mapBTree b fp' with
      | none => rfl
      | some _ => exact ite_eq_left (((htiers.bt_tier b hb).sound fp' _ hm').1.trans_le (by omega))
    exact ⟨hwf', hfr', FastEpochInvGen.of_commitShadow hv hinv htiers hb hmod hsl5 hfm' hbt_o
      ⟨slSh₁, hsh_rep, hsm ▸ hsh_valid⟩ hs_inv.not_try (by omega), hsl',
      shadowScalarsPres_of_bktUpd hfm',
      fun hnz => (hnz (by simp only [hfm', Function.update_self])).elim⟩

private theorem fastShadowStepProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N) (hsc : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0)
    (hsl1 : 4 * (extractFastMeta fl s₀.mem).shadowIns b +
      5 * (bp.bktCount b - ((extractFastMeta fl s₀.mem).shadowCode b - 1)) + k ≤
      20 * slabScale fl.N ^ 12)
    (hsl2 : 8 * ((extractFastMeta fl s₀.mem).curIns b - 6 * slabScale fl.N ^ 12) +
      (bp.bktCount b - ((extractFastMeta fl s₀.mem).shadowCode b - 1)) + k ≤
      4 * slabScale fl.N ^ 12) :
    let shRole := shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)
    Memory.FramedTriple w s₀ (fastShadowStepProg (fl.pBase, b)) (fastShadowStepCost fl.c)
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
        Memory.WellFormed w t ∧
        FastShadowPost slackCur fl bp slack b (k + 1) θ_bkt θ_fp s_abs s₀ t := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  have hr := hinv.ready hv rfl
  have hfr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
  have h0 : s₀.mem (fl.pBase + 0) = fl.N := hinv.param_table 0 (by decide)
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  have hsh_lt : fm.shadowCode b - 1 < bp.bktCount b := (htiers.shadow b hb hsc).shPos_lt
  have hcnt_le : bp.bktCount b ≤ fl.N := (hinv.bkt_le_capMax b hb).trans (capMax_le_N hv)
  obtain ⟨u, _, hu_val, _, _, hq_u, _⟩ := hinv.bktSlot_refines hb hsh_lt
  have hrl15 := readBktLane_ft hr rfl hb (by decide : 15 < 16) (v := fm.shadowCode b)
    (by simp only [fm, extractFastMeta, hb, ↓reduceIte])
  have hcnt := fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb
  have hrp := fastBpReadAtProg_framedTriple hr hinv.bp_inv hb hsh_lt
  have hrc := fastFeistelReconProg_framedTriple hr
    (hq_u.symm.trans_lt (keyQuotient_lt_two_pow_quotBitsWhp hv.N_le_U u)) hinv.seed_bkt (bkt := b)
  have hrl5 := readBktLane_ft hr rfl hb (by decide : 5 < 16) (readPacked_bktSalt_eq hb)
  have hfp := fastFpHashProg_framedTriple hr hinv.seed_fp
    ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb).bktSalt_lt⟩ u
  have hcond : fm.shadowCode b - 1 < bp.bktCount b ∧ bp.bktCount b ≤ fl.N := ⟨hsh_lt, hcnt_le⟩
  have hrec : feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
    b (fl.sysL.bpPairAt bp s₀.mem b (fm.shadowCode b - 1)).1 = u.val := hu_val.symm
  unfold fastShadowStepProg
  framed_triple [h11, eq_true hb, eq_true (show fm.shadowCode b ≠ 0 from hsc), h0, eq_true hcond,
    hrec]
  · exact (fastShadowBodyTailProg_framedTriple hwf hv hinv htiers hb hsc u hu_val.symm).weaken
      subset_rfl fun _ _ ho hm => fastShadowStep_finish_post hv hinv htiers hb hsc hsl1 hsl2 hm ho
  · simp only [fastShadowStepCost, Nat.mul_assoc]
    omega

private theorem fastShadowStepProg_pre {w pBase b : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (h : FastEpochInvPre w pBase s) :
    Memory.WellFormed w ((Memory.spec 0).clientState s (fastShadowStepProg (pBase, b))) ∧
    FastEpochInvPre w pBase ((Memory.spec 0).clientState s (fastShadowStepProg (pBase, b))) := by
  obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
  by_cases hact : b < numBucketsWhp fl.N ∧ (extractFastMeta fl s.mem).shadowCode b ≠ 0
  · obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have hs_sh := htiers.shadow b hact.1 hact.2
    obtain ⟨_, _, _, hs_eq, -, -, hwf', hfr', hinv', -⟩ := (fastShadowStepProg_framedTriple (k := 0)
      hwf hv hinv hact.1 hact.2 hs_sh.work_le hs_sh.cur_excess_le).exists_eq
    exact hs_eq ▸ ⟨hwf', slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hfr'.symm ▸ hv, hinv'⟩
  · obtain ⟨_, _, _, hs_eq, -, -, hst⟩ := (fastShadowStepProg_zero_framedTriple
      (hinv.ready hv rfl) fun hb => by_contra fun hne => hact ⟨hb, hne⟩).exists_eq
    exact (hs_eq.trans hst).symm ▸ ⟨hwf, slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩

private theorem realizesBounded_fastShadowStep :
    RealizesBounded .exact fastShadowStepProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, _) s => FastEpochInvPre w pBase s) (fun _ _ => 0) := by
  realize [realizesBounded_fastReadBktLane, realizesBounded_fastReadBktCnt,
    realizesBounded_fastBpReadAt, realizesBounded_fastFeistelRecon,
    realizesBounded_fastFpHash, realizesBounded_fastShadowBodyTail]
  all_goals
    rcases d with ⟨pBase, b⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    dsimp only at *
    have hr := hinv.ready hv rfl
    have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
    have h0 : s.mem fl.pBase = fl.N := hinv.param_table 0 (by decide)
    simp only [StateTransitionSpec.clientResult, h11] at *
    first
    | exact hmem.fits_of_lt_frontier (by omega) | exact ⟨fl, rfl, hr⟩
    | (have hb : b < numBucketsWhp fl.N := by assumption
       obtain ⟨h15, hl_st⟩ := client_of_load_framedTriple (readBktLane_ft hr rfl hb
         (by decide : 15 < 16) (v := (extractFastMeta fl s.mem).shadowCode b)
         (by simp only [extractFastMeta, hb, ↓reduceIte]))
       have ⟨hbp_rep, hbp_bal, _⟩ := hinv.bp_inv
       simp only [StateTransitionSpec.clientResult, hl_st, h15] at *
       first
       | exact ⟨fl, bp, rfl, hr, hbp_rep, hbp_bal.core, hb⟩
       | (have hsc : (extractFastMeta fl s.mem).shadowCode b ≠ 0 := by assumption
          obtain ⟨hcnt_r, hcnt_s⟩ :=
            client_of_load_framedTriple (fastReadBktCntProg_framedTriple hr hbp_rep hb)
          obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
          have hsh_lt := (htiers.shadow b hb hsc).shPos_lt
          obtain ⟨_, _, _, hr1, hs1, hr2, hs2, hr3, hs3, _, _, hr4, hs4⟩ :=
            fastBktSlotEval_setup hv hinv hb hsh_lt (hinv.bkt_meta_bounds b hb).bktSalt_lt
          simp only [StateTransitionSpec.clientResult, hcnt_s, hcnt_r, h0,
            hr1, hs1, hr2, hs2, hr3, hs3, hr4, hs4] at *
          first | omega | exact ⟨fl, rfl, hr⟩
                | exact ⟨fl, bp, rfl, hr, hbp_rep, hbp_bal.core, hb, hsh_lt⟩
                | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hb, hsc,
                    hsh_lt.trans_le (hinv.bkt_le_capMax b hb), fpHash_lt _ _ _ _ _ _⟩))

/-- Batch of `8` consecutive shadow-compaction steps on bucket `b` addressed via `pBase`
(`cost ≤ 8 * fastShadowStepCost c`, `¬ReadsWidth`). -/
def fastShadowSteps8Prog : ℕ × ℕ → Memory.Prog Unit
  | x => iterate (fun (y, _) => fastShadowStepProg y) x 8 ()

/-- `Memory.FramedTriple` specification for `fastShadowSteps8Prog`
(`cost ≤ 8 * fastShadowStepCost fl.c`,
`S = (fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg`). -/
theorem fastShadowSteps8Prog_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b k : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hb : b < numBucketsWhp fl.N)
    (hslack_in : (extractFastMeta fl s₀.mem).shadowCode b ≠ 0 →
      let fm := extractFastMeta fl s₀.mem
      4 * fm.shadowIns b + 5 * (bp.bktCount b - (fm.shadowCode b - 1)) + k ≤
        20 * slabScale fl.N ^ 12 ∧
      8 * (fm.curIns b - 6 * slabScale fl.N ^ 12) + (bp.bktCount b - (fm.shadowCode b - 1)) + k ≤
        4 * slabScale fl.N ^ 12) :
    let shRole := shadowRoleOf ((extractFastMeta fl s₀.mem).curRole b)
    Memory.FramedTriple w s₀ (fastShadowSteps8Prog (fl.pBase, b)) (8 * fastShadowStepCost fl.c)
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
        Memory.WellFormed w t ∧
        FastShadowPost slackCur fl bp slack b (k + 8) θ_bkt θ_fp s_abs s₀ t := by
  dsimp only
  unfold fastShadowSteps8Prog
  refine ((Memory.FramedTriple.iterate (safe := fun _ _ _ => True)
    (fun i _ t => Memory.WellFormed w t ∧
      FastShadowPost slackCur fl bp slack b (k + i) θ_bkt θ_fp s_abs s₀ t)
    ⟨hwf, rfl, hinv, fun _ _ _ => rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
      fun hnz => ⟨rfl, by rw [Nat.add_zero]; exact (hslack_in hnz).1,
        by rw [Nat.add_zero]; exact (hslack_in hnz).2⟩⟩
    (fun i _ _ t ⟨hwf_t, hfr_t, hinv_t, hsl_t, hsc_t, hsurv_t⟩ _ => ?_)
    fun _ _ h _ => h).2).mono (Nat.mul_comm _ _).le fun _ _ h => h
  refine ⟨trivial, ?_⟩
  have hv_t : fl.Valid w t.frontier := hfr_t.symm ▸ hv
  by_cases hsc : (extractFastMeta fl t.mem).shadowCode b = 0
  · exact ((fastShadowStepProg_zero_framedTriple (hinv_t.ready hv_t rfl) (fun _ => hsc)).frame_mono
      (Set.empty_subset _)).mono (by
        unfold fastShadowStepCost
        omega) fun _ t' ht' => by
      subst ht'
      exact ⟨hwf_t, hfr_t, hinv_t, hsl_t, hsc_t, fun hnz => absurd hsc hnz⟩
  · obtain ⟨hcr_t, hs1_t, hs2_t⟩ := hsurv_t hsc
    have hstep := fastShadowStepProg_framedTriple (k := k + i) hwf_t hv_t hinv_t hb hsc hs1_t hs2_t
    dsimp only at hstep
    rw [hcr_t] at hstep
    exact hstep.mono le_rfl fun _ t' ⟨hwf', hfr', hinv', hsl', hsc', hsurv'⟩ =>
      ⟨hwf', hfr'.trans hfr_t, hinv', fun slot hs hm => (hsl' slot hs hm).trans (hsl_t slot hs hm),
        shadowScalarsPres_trans hsc_t hsc', fun hnz =>
          let ⟨hcr', g1, g2⟩ := hsurv' hnz
          ⟨hcr'.trans hcr_t, by omega, by omega⟩⟩

/-- Inactive-bucket (`shadowCode b = 0`) state-preservation equation for `fastShadowSteps8Prog`. -/
theorem fastShadowSteps8Prog_eq_of_shadowZero {fl : FastEpochLayout} {w b : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s)
    (hsc0 : (extractFastMeta fl s.mem).shadowCode b = 0) :
    (Memory.spec 0).clientState s (fastShadowSteps8Prog (fl.pBase, b)) = s := by
  unfold fastShadowSteps8Prog
  dsimp only
  let body : (ℕ × ℕ) × Unit → Memory.Prog Unit := fun (y, _) => fastShadowStepProg y
  obtain ⟨_, _, _, hs_eq, -, -, hst⟩ := ((Memory.FramedTriple.iterate
    (body := body) (d := (fl.pBase, b)) (a₀ := ()) (safe := fun _ _ _ => True)
    (fun _ _ t => t = s) rfl
    (fun _ _ _ t ht _ => ⟨trivial, by
      subst ht
      exact fastShadowStepProg_zero_framedTriple hr (fun _ => hsc0)⟩)
    (fun _ _ h _ => h)).2).exists_eq
  exact hs_eq.trans hst

/-- Parameter-free `RealizesBounded .exact` certificate for `fastShadowSteps8Prog`. -/
theorem realizesBounded_fastShadowSteps8 :
    RealizesBounded .exact fastShadowSteps8Prog
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (pBase, _) s => FastEpochInvPre w pBase s) (fun _ _ => 0) := by
  realize [realizesBounded_fastShadowStep] cases ⟨pBase, b⟩
  all_goals
    have ⟨_, _, _, _, _, _, _, _, hv, _⟩ := h
    first | exact hv.fits_of_lt_2048 (by decide)
          | exact iterationSafe_of_stepInv (fun (y, _) => fastShadowStepProg y) _ w (pBase, b)
              (fun _ _ t => Memory.WellFormed w t ∧ FastEpochInvPre w pBase t)
              (fun _ _ _ ⟨hwf', hp'⟩ => ⟨hp', fastShadowStepProg_pre hwf' hp'⟩) ⟨hmem, h⟩

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      FastEpochInvPre w fl.pBase s₀ ∧
      (Memory.spec 0).clientState s₀ (fastShadowSteps8Prog (fl.pBase, 0)) = s₀ := by
  obtain ⟨w, fl, θ_bkt, θ_fp, s₀, -, hv, -, -, hinv, -, -, hm⟩ := FastEpochInv.exists_zero_witness
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  have h36 : 36 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hsc0 : (extractFastMeta fl s₀.mem).shadowCode 0 = 0 := by
    simp only [extractFastMeta, hb0, ↓reduceIte]
    exact readPacked_zero (hm _ (by omega) (by omega) (by omega) (by omega))
      (hm _ (by omega) (by omega) (by omega) (by omega))
  exact ⟨w, fl, s₀, ⟨0, fl, _, 0, θ_bkt, θ_fp, fun _ => none, rfl, hv, hinv⟩,
    fastShadowSteps8Prog_eq_of_shadowZero (hinv.ready hv rfl) hsc0⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
