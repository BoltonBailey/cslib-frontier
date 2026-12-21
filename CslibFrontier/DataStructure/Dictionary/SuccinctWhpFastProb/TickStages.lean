/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpFastProb.WorkPotential
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpFastProb.ScanMeta
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelTick.EpochTick

/-!
# Stage-by-Stage `epochTick` Work Decrease for `SuccinctWhpFastProb`

Internal proof that Stages `0 .. 4` strictly decrease `stageWorkRemaining` and that `epochTick`
always returns `some fs'` under bounded remaining work and collision-free trailing-window salts
(not re-exported by `SuccinctWhpFastProb`).
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset

private abbrev AllBucketSalts (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (W_keys : Finset (Fin U)) : Prop :=
  ∀ b : Fin (numBucketsWhp n_max),
    ∃ salt : Fin (sMaxWhp c n_max),
      Set.InjOn (fpHash c U n_max θ.fp salt)
        (W_keys.filter (fun u =>
          feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b.val) : Set (Fin U))

private abbrev StageStepOK (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (W_keys : Finset (Fin U)) (fs fs1 : FastState) : Prop :=
  fs1.epochClock = fs.epochClock ∧
  fs1.buf fs1.curEp = fs.buf fs.curEp ∧
  stageWorkRemaining c n_max fs1 < stageWorkRemaining c n_max fs ∧
  SaltBoundAt c U n_max θ W_keys fs1

private theorem tickStage0_props {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) (hs0 : fs.rebStage = 0) :
    StageStepOK c U n_max θ W_keys fs (epochTickStage0 fs) := by
  have hia_le := (ite_eq_left (by omega : fs.rebStage ≤ 3) ▸ hc.bufOld_valid).1
  dsimp only [epochTickStage0]
  split_ifs <;> (try split) <;>
    refine ⟨rfl, rfl, ?_, fun h => by simp [hs0] at h⟩ <;>
    simp [stageWorkRemaining, stage1Max, hs0] <;> omega

private theorem tickStage1Fin_props {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} (fs s : FastState) (hs1 : fs.rebStage = 1)
    (hclk : s.epochClock = fs.epochClock) (hbuf : s.buf s.curEp = fs.buf fs.curEp)
    (hdc_le : s.dirtyCount ≤ 2 * sMaxWhp c n_max)
    (hd_lt : ∀ j < s.dirtyCount, s.dirtyBuckets j < numBucketsWhp n_max)
    (hsalt_all : AllBucketSalts c U n_max θ W_keys) :
    StageStepOK c U n_max θ W_keys fs (epochTickStage1Finish s) := by
  dsimp only [StageStepOK, epochTickStage1Finish]
  split_ifs with hdc0
  · refine ⟨hclk, hbuf, ?_, fun h => by cases h⟩
    simp [stageWorkRemaining, stage2Max, stage3Max, hs1]
    omega
  · refine ⟨hclk, hbuf, ?_, fun _ hdi =>
      (hsalt_all ⟨s.dirtyBuckets 0, hd_lt 0 hdi⟩).imp fun _ hs => ⟨hs, Nat.zero_le _⟩⟩
    have := bktWorkUnit_eq c n_max
    have htot := Nat.mul_le_mul_right (bktWorkUnit c n_max) hdc_le
    rw [← Nat.sub_one_add_one hdc0, add_one_mul] at htot
    simp [stageWorkRemaining, stage2Max, hs1]
    omega

private theorem tickStage1_props {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) (hs1 : fs.rebStage = 1)
    (hpre : ValidEpochStagePreTick c U n_max θ fs)
    (hsalt_all : AllBucketSalts c U n_max θ W_keys) :
    StageStepOK c U n_max θ W_keys fs (epochTickStage1 fs) := by
  obtain ⟨hia_le, _, _, hv_o, hrel_o⟩ := ite_eq_left (by omega : fs.rebStage ≤ 3) ▸ hc.bufOld_valid
  obtain ⟨hsc_le, hdc_sc, hd_props, _⟩ :=
    by simpa only [ValidEpochStagePreTick, hs1, Nat.reduceEqDiff, ↓reduceIte] using hpre
  dsimp only [StageStepOK, epochTickStage1]
  split_ifs with hlt hdone
  · split <;> (try split_ifs) <;>
      refine tickStage1Fin_props fs _ hs1 rfl rfl ?_ (fun j hj => ?_) hsalt_all <;>
      dsimp only at * <;>
      first
      | omega
      | exact (hd_props j hj).1
      | (rename_i b₀ loc₀ hchk _
         obtain ⟨_, k, _, _, hmk⟩ := hv_o.checkSlot_some hchk
         rcases eq_or_ne j fs.dirtyCount with rfl | hne
         · simpa using ((hrel_o.2 k b₀ loc₀).mp hmk).1
         · simpa [hne] using (hd_props j (by omega)).1)
  · split <;> (try split_ifs) <;> refine ⟨rfl, rfl, ?_, fun h => by simp [hs1] at h⟩ <;>
      simp [stageWorkRemaining, hs1] <;> omega
  · exact tickStage1Fin_props fs fs hs1 rfl rfl (by omega) (fun j hj => (hd_props j hj).1) hsalt_all

private theorem tickStage2_props {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) (hs2 : fs.rebStage = 2)
    (hpre : ValidEpochStagePreTick c U n_max θ fs)
    (hdom_sub : (Dictionary.dom dict : Set (Fin U)) ⊆ (W_keys : Set (Fin U)))
    (hsalt_all : AllBucketSalts c U n_max θ W_keys)
    (hsalt_cur : SaltBoundAt c U n_max θ W_keys fs) :
    StageStepOK c U n_max θ W_keys fs (epochTickStage2 c U n_max θ fs) := by
  obtain ⟨_, hd2, hd3, _, _, _, hreb⟩ :=
    by simpa only [ValidEpochStagePreTick, hs2, Nat.reduceEqDiff, ↓reduceIte] using hpre
  obtain ⟨⟨s_opt, hs_opt_lt⟩, hs_opt_inj, hc_le_s_opt⟩ := hsalt_cur hs2 hd2
  have hcs_lt : fs.rebCandSalt < sMaxWhp c n_max := hc_le_s_opt.trans_lt hs_opt_lt
  obtain ⟨hcur_r, _, hrm⟩ := hreb hcs_lt
  have hcnt_3L := (hc.bktCount_le _ (hd3 _ hd2)).trans totalLocalCoordsWhp_le_three_mul
  simp only [StageStepOK, epochTickStage2, epochTickStage2PostScan, hd2, hcs_lt, ↓reduceIte]
  obtain ⟨hm_clk, hm_ep, hm_buf, hm_stg, hm_dc, hm_di, hm_db, hm_cs, hm_cnt⟩ :=
    rebScanSteps_meta c U n_max (fs.dirtyBuckets fs.dirtyIdx) θ 16 fs
  set fsScan := rebScanSteps c U n_max θ (fs.dirtyBuckets fs.dirtyIdx) 16 fs
  have hbuf : fsScan.buf fsScan.curEp = fs.buf fs.curEp := by rw [hm_buf, hm_ep]
  split_ifs with hcoll_nz hdone_b
  · have := Nat.pow_le_pow_left (two_le_slabScale n_max) 12
    have hlt : fs.rebCandSalt < s_opt := lt_of_le_of_ne hc_le_s_opt fun heq =>
      hcoll_nz <| rebScanSteps_rebCollision_eq_zero_of_inj hc.hth θ 16 fs hc.rebCollision_zero
        hcnt_3L (by rcases hcur_r with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega)
        (fun _ hi _ hj _ _ hfp =>
          hc.injOn_fpAt_of_injOn_fpHash hdom_sub (hd3 _ hd2) hs_opt_inj hi hj (heq ▸ hfp)) hrm
    refine ⟨hm_clk, hbuf, ?_, fun _ _ => ⟨⟨s_opt, hs_opt_lt⟩,
      by simpa only [hm_db, hm_di] using hs_opt_inj, Nat.succ_le_of_lt (hm_cs.symm ▸ hlt)⟩⟩
    simp only [stageWorkRemaining, hm_stg, hm_dc, hm_di, hm_cs, hs2, Nat.reduceEqDiff, ↓reduceIte]
    rw [← Nat.sub_add_cancel (show 1 ≤ sMaxWhp c n_max - 1 - fs.rebCandSalt by omega),
      Nat.sub_add_eq _ fs.rebCandSalt 1, add_one_mul]
    omega
  · dsimp only [epochTickStage2AfterSwap, epochTickStage2Swap]
    split_ifs with hall_done
    · refine ⟨hm_clk, hbuf, ?_, fun h => by cases h⟩
      simp [stageWorkRemaining, hs2, stage3Max]
      omega
    · refine ⟨hm_clk, hbuf, ?_, fun _ hdi' => (hsalt_all ⟨fs.dirtyBuckets (fs.dirtyIdx + 1),
          hd3 _ (by rwa [hm_dc, hm_di] at hdi')⟩).imp fun _ hs =>
            ⟨by simpa only [hm_db, hm_di] using hs, Nat.zero_le _⟩⟩
      have := bktWorkUnit_eq c n_max
      simp only [stageWorkRemaining, hm_stg, hm_dc, hm_di, hs2, Nat.reduceEqDiff, ↓reduceIte,
        Nat.sub_zero]
      rw [← Nat.sub_add_cancel (show 1 ≤ fs.dirtyCount - 1 - fs.dirtyIdx by omega),
        Nat.sub_add_eq _ fs.dirtyIdx 1, add_one_mul]
      omega
  · have hm_cur : fsScan.rebScanCursor = fs.rebScanCursor + 16 :=
      rebScanSteps_cursor_of_zero _ _ _ _ _ _ _ (Classical.not_not.mp hcoll_nz)
    refine ⟨hm_clk, hbuf, ?_, fun _ _ => ⟨⟨s_opt, hs_opt_lt⟩,
      by simpa only [hm_db, hm_di] using hs_opt_inj, hm_cs.symm ▸ hc_le_s_opt⟩⟩
    simp [stageWorkRemaining, hm_stg, hm_dc, hm_di, hm_cs, hm_cur, hm_cnt, hs2] at hdone_b ⊢
    omega

private theorem tickStage3_props {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) (hs3 : fs.rebStage = 3) :
    StageStepOK c U n_max θ W_keys fs (epochTickStage3 c U n_max θ fs) := by
  obtain ⟨hia_le, hna_le, _, hv_o, _⟩ := ite_eq_left (by omega : fs.rebStage ≤ 3) ▸ hc.bufOld_valid
  have hna_lt : (fs.buf fs.oldEp).nodeAlloc < stageWorkRemaining c n_max fs := by
    have := Nat.mul_le_mul_left (cTabWhp c) hia_le
    simp [stageWorkRemaining, stage4Max, hs3]
    omega
  dsimp only [StageStepOK, epochTickStage3]
  split_ifs <;> (try split) <;>
    refine ⟨rfl, by first | rfl | exact Function.update_of_ne (curEp_ne_oldEp hc.curEp_or) _ _,
      ?_, fun h => by simp [hs3] at h⟩ <;>
    first
    | exact hna_lt
    | (simp [stageWorkRemaining, hs3]
       omega)
    | (rename_i b loc _
       simpa only [stageWorkRemaining, Nat.reduceEqDiff, ↓reduceIte, FastState.oldEp,
         Function.update_self] using (hv_o.delete_spec (rKeyAt_lt θ fs b loc)).2.1.symm ▸ hna_lt)

private theorem tickStage4_props {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict) (hs4 : fs.rebStage = 4) :
    StageStepOK c U n_max θ W_keys fs (epochTickStage4 fs) := by
  obtain ⟨_, hclr, _⟩ :=
    ite_eq_left hs4 ▸ ite_eq_right (by omega : ¬fs.rebStage ≤ 3) ▸ hc.bufOld_valid
  have h1_le := hclr.bounds.1
  have hclr8 := hclr.clearSteps_nodeAlloc_eq 8
  dsimp only [FastState.oldEp] at h1_le hclr8
  by_cases hle8 : (fs.buf (1 - fs.curEp)).nodeAlloc ≤ 8 <;>
    refine ⟨rfl, Function.update_of_ne (curEp_ne_oldEp hc.curEp_or) _ _, ?_,
      by simp [epochTickStage4, SaltBoundAt, FastState.oldEp, hle8]⟩ <;>
    simp [epochTickStage4, stageWorkRemaining, hs4, FastState.oldEp, hle8] <;>
    omega

/-- Under bounded remaining rebuild work and collision-free window salts `< sMaxWhp c n_max`,
`epochTick` always returns `some fs'`, preserves the work bound and Stage-2 salt invariant, and
either leaves `fs'.buf fs'.curEp` untouched or rolls over to `itemAlloc = 0`. -/
theorem epochTick_some_of_work_bound {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {W_keys : Finset (Fin U)} {fs : FastState} {dict : State U}
    (hc : CoreFastInv c U V n_max θ fs dict)
    (hom : ∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs b)
    (hpre : ValidEpochStagePreTick c U n_max θ fs)
    (hdom_sub : (Dictionary.dom dict : Set (Fin U)) ⊆ (W_keys : Set (Fin U)))
    (hsalt_all : ∀ b : Fin (numBucketsWhp n_max),
      ∃ salt : Fin (sMaxWhp c n_max),
        Set.InjOn (fpHash c U n_max θ.fp salt)
          (W_keys.filter (fun u =>
            feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b.val) : Set (Fin U)))
    (hsalt_cur : SaltBoundAt c U n_max θ W_keys fs)
    (hwork : fs.epochClock + stageWorkRemaining c n_max fs + 1 ≤ qEpochWhp n_max) :
    ∃ fs',
      epochTick c U n_max θ fs = some fs' ∧
      ValidFastState c U V n_max θ fs' dict ∧
      fs'.epochClock + stageWorkRemaining c n_max fs' + 1 ≤ qEpochWhp n_max ∧
      SaltBoundAt c U n_max θ W_keys fs' ∧
      (fs'.buf fs'.curEp = fs.buf fs.curEp ∨ (fs'.buf fs'.curEp).itemAlloc = 0) := by
  set fs1 := epochTickStage c U n_max θ fs
  have h1 : StageStepOK c U n_max θ W_keys fs fs1 ∨ (fs.rebStage = 5 ∧ fs1 = fs) := by
    dsimp only [fs1, epochTickStage]
    split_ifs with hs0 hs1 hs2 hs3 hs4
    · exact .inl (tickStage0_props hc hs0)
    · exact .inl (tickStage1_props hc hs1 hpre hsalt_all)
    · exact .inl (tickStage2_props hc hs2 hpre hdom_sub hsalt_all hsalt_cur)
    · exact .inl (tickStage3_props hc hs3)
    · exact .inl (tickStage4_props hc hs4)
    · exact .inr ⟨le_antisymm hc.rebStage_le (by omega), rfl⟩
  by_cases hroll : qEpochWhp n_max ≤ fs1.epochClock + 1
  · obtain ⟨hs5, hfs1_eq⟩ := h1.resolve_left fun ⟨hclk1, _, hw_lt, _⟩ => by omega
    have htick : epochTick c U n_max θ fs = some { fs1 with
        curEp := 1 - fs1.curEp, epochClock := 0, rebStage := 0, stageCursor := 0 } := by
      simp only [epochTick, epochTickRollover, fs1, hroll, hfs1_eq.symm ▸ hs5, ↓reduceIte]
    have hia0 : (fs1.buf (1 - fs1.curEp)).itemAlloc = 0 := hfs1_eq.symm ▸
      (ite_eq_right (by omega : ¬fs.rebStage = 4) ▸
        ite_eq_right (by omega : ¬fs.rebStage ≤ 3) ▸ hc.bufOld_valid).2.2.2
    have hcw := CleanWindowFast.of_clean_fast (W_keys := W_keys) (BadIns := ∅)
      (epochTick_spec hc hom hpre htick) hia0 rfl (by simp)
    exact ⟨_, htick, hcw.valid, hcw.work_le, hcw.salt_bound, Or.inr hia0⟩
  · have htick : epochTick c U n_max θ fs = some { fs1 with epochClock := fs1.epochClock + 1 } := by
      simp only [epochTick, epochTickRollover, fs1, hroll, ↓reduceIte]
    refine ⟨_, htick, epochTick_spec hc hom hpre htick, ?_,
      h1.elim (·.2.2.2) fun ⟨_, h⟩ => h ▸ hsalt_cur,
      Or.inl (h1.elim (·.2.1) fun ⟨_, h⟩ => by rw [h])⟩
    rcases h1 with ⟨hclk1, _, hw_lt, _⟩ | ⟨hs5, hfs1_eq⟩
    · exact show (fs1.epochClock + 1) + stageWorkRemaining c n_max fs1 + 1 ≤ _ by omega
    · simp [stageWorkRemaining, hfs1_eq, hs5] at hroll ⊢
      omega

end Cslib.DataStructure.Dictionary.SuccinctWhp
