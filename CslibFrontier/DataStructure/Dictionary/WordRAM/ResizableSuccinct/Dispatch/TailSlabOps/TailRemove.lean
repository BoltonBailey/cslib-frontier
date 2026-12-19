/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.WindowHelpers
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Compacted Last-Tail-Item Removal (`compRemoveLastTailItemGenProg`)

Implements and certifies `compRemoveLastTailItemGenProg`, coupling compacted circular-window
swap-and-shrink removal to `removeLastTailItemProg` via `FixedCoupled`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local simp] Realization.memoryCost_bind'
attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite

private def compRemoveTailReadGM1Prog : (CompParams × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((cp, metaBase), b) => do
    let n_slabs ← readCompGMGenProg ((cp, metaBase), 0)
    let r_idx := 4 + (b + b + b) + 1
    let r_b ← readCompGMGenProg ((cp, metaBase), r_idx)
    pure (n_slabs, r_b)

private def compRemoveTailReadGM2Prog :
    ((CompParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (((cp, metaBase), b), (n_slabs, r_b)) => do
    let ptr_del_idx := cpGmTailPtrBase cp + (b * cpTailCap cp + (r_b - 1))
    let t_del ← readCompGMGenProg ((cp, metaBase), ptr_del_idx)
    let n_tails ← readCompGMGenProg ((cp, metaBase), 1)
    pure ((n_slabs * cpSlabSize cp, n_tails - 1), t_del)

private def compRemoveTailReadTDProg : (CompParams × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((cp, metaBase), (t_del, n')) => do
    let c_del ← readCompTDGenProg ((cp, metaBase), t_del)
    let c_last ← readCompTDGenProg ((cp, metaBase), n')
    pure (c_del, c_last)

private def compRemoveTailCalcDenseProg : (CompParams × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((cp, b_win), (c_del, c_last)) => do
    let d_del ← denseOfCircGenProg (cp, (b_win, c_del))
    let d_last ← denseOfCircGenProg (cp, (b_win, c_last))
    pure (d_del, d_last)

private def compRemoveTailLocateProg : (CompParams × ℕ) × ℕ → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | ((cp, metaBase), b) => do
    let gm1 ← compRemoveTailReadGM1Prog ((cp, metaBase), b)
    let gm2 ← compRemoveTailReadGM2Prog (((cp, metaBase), b), gm1)
    let cs ← compRemoveTailReadTDProg ((cp, metaBase), (gm2.2, gm2.1.2))
    let ds ← compRemoveTailCalcDenseProg ((cp, gm2.1.1), cs)
    pure (gm2.1, ds)

private def compRemoveTailApplyProg :
    ((CompParams × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog Unit
  | (((cp, (metaBase, itemBase)), b), ((b_win, n'), (d_del, d_last))) => do
    copyCompItemGenProg ((cp, itemBase), (d_last, d_del))
    copyCompItemGenProg ((cp, itemBase), (b_win + n', d_last))
    winShrinkRightGenProg ((cp, metaBase), (b_win, n'))
    gmRemoveTailOnlyProg ((cpToGmParams cp, metaBase), b)

/-- Remove the last tail item of bucket `b` and shrink the circular tail window on the right. -/
def compRemoveLastTailItemGenProg : (CompParams × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((cp, (metaBase, itemBase)), b) => do
    let loc ← compRemoveTailLocateProg ((cp, metaBase), b)
    compRemoveTailApplyProg ((((cp, (metaBase, itemBase)), b), loc))

@[simp] theorem memoryCost_compRemoveLastTailItemGenProg
    (d : (CompParams × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (compRemoveLastTailItemGenProg d) s = 72 := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
  simp [compRemoveLastTailItemGenProg, compRemoveTailLocateProg, compRemoveTailReadGM1Prog,
    compRemoveTailReadGM2Prog, compRemoveTailReadTDProg, compRemoveTailCalcDenseProg,
    compRemoveTailApplyProg]

/-- Precondition for `compRemoveLastTailItemGenProg`. -/
@[expose] def CompRemoveLastTailPre (w : ℕ) :
    (CompParams × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((cp, (metaBase, itemBase)), b), s =>
    ∃ U V N m_cap s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      b < numBuckets N ∧
      1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b) ∧
      totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap

private def CompRemoveTailApplyPre (w : ℕ) :
    ((CompParams × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.State → Prop
  | (((cp, (metaBase, itemBase)), b), ((b_win, n'), (d_del, d_last))), s =>
    ∃ U V N m_cap,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      b < numBuckets N ∧
      TailBijection N (compGmAt metaBase U w N s.mem)
        (fun b' => compGmAt metaBase U w N s.mem (gmRIdx b'))
        (compGmAt metaBase U w N s.mem 1) ∧
      1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b) ∧
      b_win + n' + 1 ≤ N ∧
      b_win + n' + 1 ≤ m_cap ∧
      d_del < b_win + n' + 1 ∧
      d_last < b_win + n' + 1 ∧
      n' < maxTailItems N ∧
      compDTAt metaBase U w N s.mem ((b_win + n') % maxTailItems N) < maxTailItems N ∧
      compTDAt metaBase U w N s.mem n' < maxTailItems N

private theorem compRemoveTailLocate_stages {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (hr_pos : 1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b)) :
    let gm := compGmAt metaBase U w N s.mem
    let td := compTDAt metaBase U w N s.mem
    let b_win := gm 0 * slabSize N
    let n' := gm 1 - 1
    let t_del := gm (gmTailPtrIdx N b (gm (gmRIdx b) - 1))
    let d_del := denseOfCirc (maxTailItems N) b_win (td t_del)
    let d_last := denseOfCirc (maxTailItems N) b_win (td n')
    StepSpec w 0 s (compRemoveTailReadGM1Prog ((mkCompParams U V w N, metaBase), b))
      s (gm 0, gm (gmRIdx b)) ∧
    StepSpec w 0 s (compRemoveTailReadGM2Prog (((mkCompParams U V w N, metaBase), b),
      (gm 0, gm (gmRIdx b)))) s ((b_win, n'), t_del) ∧
    StepSpec w 0 s (compRemoveTailReadTDProg ((mkCompParams U V w N, metaBase), (t_del, n')))
      s (td t_del, td n') ∧
    StepSpec w 0 s (compRemoveTailCalcDenseProg ((mkCompParams U V w N, b_win), (td t_del, td n')))
      s (d_del, d_last) ∧
    t_del < gm 1 ∧ n' < gm 1 ∧
    WindowInv (maxTailItems N) b_win (gm 1) td (compDTAt metaBase U w N s.mem) := by
  intro gm td b_win n' t_del d_del d_last
  have htail := hslot.multi_tail hb_pos
  have hr_le_nt := r_le_ntails_of_tailBijection htail hb
  have h0_lt : 0 < globalMetaLen N := by wram_omega [globalMetaLen]
  have h1_lt : 1 < globalMetaLen N := by wram_omega [globalMetaLen]
  have hr_idx_lt : gmRIdx b < globalMetaLen N := gmRIdx_lt hb_pos hb
  have hr_eq : 4 + (b + b + b) + 1 = gmRIdx b := by wram_omega [gmRIdx]
  have hr_del_lt : gm (gmRIdx b) - 1 < gm (gmRIdx b) := by dsimp only [gm]; omega
  have hptr_del_lt : gmTailPtrIdx N b (gm (gmRIdx b) - 1) < globalMetaLen N :=
    gmTailPtrIdx_lt hb_pos hb (lt_of_lt_of_le hr_del_lt (htail.r_le b hb))
  have ht_del_lt : t_del < gm 1 := htail.ptr_lt b hb _ hr_del_lt
  have hn'_lt : n' < gm 1 := by dsimp only [n', gm]; omega
  have ht_del_max : t_del < maxTailItems N := lt_of_lt_of_le ht_del_lt htail.ntails_le
  have hn'_max : n' < maxTailItems N := lt_of_lt_of_le hn'_lt htail.ntails_le
  have hwin0 : WindowInv (maxTailItems N) b_win (gm 1) td (compDTAt metaBase U w N s.mem) := by
    simpa only [FixedCoupled, hb_pos.ne', ↓reduceIte] using hcpl.win_inv
  refine ⟨?_, ?_, ?_, ?_, ht_del_lt, hn'_lt, hwin0⟩
  · dsimp only [compRemoveTailReadGM1Prog]; rw [hr_eq]
    exact (stepSpec_readCompGM henv.compMetaEnv h0_lt).bind <|
      (stepSpec_readCompGM henv.compMetaEnv hr_idx_lt).bind (.pure _ _)
  · dsimp only [compRemoveTailReadGM2Prog, cpGmTailPtrBase_mk, cpTailCap_mk, cpSlabSize_mk]
    exact (stepSpec_readCompGM henv.compMetaEnv hptr_del_lt).bind <|
      (stepSpec_readCompGM henv.compMetaEnv h1_lt).bind (.pure _ _)
  · dsimp only [compRemoveTailReadTDProg]
    exact (stepSpec_readCompTD henv.compMetaEnv ht_del_max).bind <|
      (stepSpec_readCompTD henv.compMetaEnv hn'_max).bind (.pure _ _)
  · dsimp only [compRemoveTailCalcDenseProg]
    exact (stepSpec_denseOfCirc fun _ => hwin0.td_lt _ ht_del_lt).bind <|
      (stepSpec_denseOfCirc fun _ => hwin0.td_lt _ hn'_lt).bind (.pure _ _)

private theorem compRemoveTailLocate_spec {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (hr_pos : 1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b)) :
    let gm := compGmAt metaBase U w N s.mem
    let td := compTDAt metaBase U w N s.mem
    let b_win := gm 0 * slabSize N
    let n' := gm 1 - 1
    let t_del := gm (gmTailPtrIdx N b (gm (gmRIdx b) - 1))
    let d_del := denseOfCirc (maxTailItems N) b_win (td t_del)
    let d_last := denseOfCirc (maxTailItems N) b_win (td n')
    (Memory.spec 0).clientState s
      (compRemoveTailLocateProg ((mkCompParams U V w N, metaBase), b)) = s ∧
    (Memory.spec 0).clientResult s
      (compRemoveTailLocateProg ((mkCompParams U V w N, metaBase), b)) =
      ((b_win, n'), (d_del, d_last)) ∧
    ValidProg w 0 s (compRemoveTailLocateProg ((mkCompParams U V w N, metaBase), b)) := by
  intro gm td b_win n' t_del d_del d_last
  obtain ⟨hg1, hg2, htd, hdc, _, _, _⟩ :=
    compRemoveTailLocate_stages henv hb_pos hcpl hslot hb hr_pos
  have hloc : StepSpec w 0 s
      (compRemoveTailLocateProg ((mkCompParams U V w N, metaBase), b))
      s ((b_win, n'), (d_del, d_last)) := by
    dsimp only [compRemoveTailLocateProg]
    refine hg1.bind ?_
    refine hg2.bind ?_
    refine htd.bind ?_
    exact hdc.bind (.pure _ _)
  exact ⟨hloc.state_eq, hloc.result_eq, hloc.valid⟩

theorem compRemoveLastTailItem_effect {metaBase itemBase U V w N m_cap b : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (hr_pos : 1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b))
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let s' := (Memory.spec 0).clientState s
      (compRemoveLastTailItemGenProg ((mkCompParams U V w N, (metaBase, itemBase)), b))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (removeLastTailItemProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
    compGmAt metaBase U w N s'.mem = gmRemoveTail N (compGmAt metaBase U w N s.mem) b := by
  intro s' s_fix'
  have hb0 : bucketBits N ≠ 0 := hb_pos.ne'
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  set gm := compGmAt metaBase U w N s.mem
  set td := compTDAt metaBase U w N s.mem
  set b_win := gm 0 * slabSize N
  set n' := gm 1 - 1
  set t_del := gm (gmTailPtrIdx N b (gm (gmRIdx b) - 1))
  set d_del := denseOfCirc (maxTailItems N) b_win (td t_del)
  set d_last := denseOfCirc (maxTailItems N) b_win (td n')
  have htail := hslot.multi_tail hb_pos
  have hr_le_nt := r_le_ntails_of_tailBijection htail hb
  have hn1_eq : n' + 1 = gm 1 := by dsimp only [n']; omega
  have hSN : b_win + (n' + 1) ≤ N := by rw [hn1_eq]; exact hslot.multi_total_le hb_pos
  have hm_le : b_win + (n' + 1) ≤ m_cap := by
    rw [hn1_eq]; unfold totalSlots at hm_cap; rw [ite_eq_right hb0] at hm_cap; exact hm_cap
  have hM_le : n' + 1 ≤ maxTailItems N := by rw [hn1_eq]; exact htail.ntails_le
  have hmax_eq : max (maxTailItems N) 1 = maxTailItems N :=
    Nat.max_eq_left (maxTailItems_pos_of_bucketBits_pos hb_pos)
  obtain ⟨hloc_s, hloc_r, _⟩ := compRemoveTailLocate_spec henv hb_pos hcpl hslot hb hr_pos
  have hwin0 : WindowCoupled metaBase itemBase U V w N b_win (n' + 1) (b_win + (n' + 1))
      s_fix s := by
    simpa only [FixedCoupled, epochTotalSlots, hb0, ↓reduceIte, hn1_eq] using hcpl
  have ht_del_lt : t_del < n' + 1 := by rw [hn1_eq]; exact htail.ptr_lt b hb _ (by omega)
  have hp_del := physByBase_tail_denseOfCirc hb_pos hwin0.win_inv ht_del_lt
  have hp_last := physByBase_tail_denseOfCirc hb_pos hwin0.win_inv (Nat.lt_succ_self n')
  have hslot_fix : SlotStoreInv N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      s_fix.mem) := slotStoreInv_of_gm_eq hcpl.gm_eq.symm hslot
  obtain ⟨_, _, hq_fix, hv_fix, hl_fix, hgm_fix⟩ :=
    removeLastTailItemProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hwg hb_pos hb s_fix
      (hslot_fix.multi_tail hb_pos) (by rw [← hcpl.gm_eq]; exact hr_pos)
  set s₁ := (Memory.spec 0).clientState s
    (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (d_last, d_del)))
  obtain ⟨hfr1, hcpl1, hg_m, hl_m, hq_m, hv_m, htd1_eq, _⟩ :=
    windowCoupled_copyCompItem_step henv.pos_w henv.meta_le_item hb_pos hSN hM_le hm_le hwin0
      hp_last.2.1 hp_del.2.1 hp_last.2.2 hp_del.2.2
  set s₂ := (Memory.spec 0).clientState s₁
    (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (b_win + n', d_last)))
  set s₃ := (Memory.spec 0).clientState s₂
    (winShrinkRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n')))
  have hcpl3 := windowCoupled_shrinkRight henv.pos_w henv.meta_le_item hb_pos hM_le hcpl1
  rw [htd1_eq] at hcpl3
  have hgm3_eq : compGmAt metaBase U w N s₃.mem = gm :=
    hcpl3.gm_eq.trans (hg_m.trans hcpl.gm_eq.symm)
  set s₄ := (Memory.spec 0).clientState s₃
    (gmRemoveTailOnlyProg ((mkGmParams w N (offCompGM U w N), metaBase), b))
  obtain ⟨hfr4_gm, hgm4⟩ := gmRemoveTailOnlyProg_effect (off := offCompGM U w N)
    (base := metaBase) henv.pos_w hb_pos hb s₃
    (tailBijection_of_gm_eq hgm3_eq htail) (by rw [gmSliceAt_comp_eq, hgm3_eq]; exact hr_pos)
  have hfr4 := compGmFrame_of_gmSliceFrame (itemBase := itemBase) (V := V)
    (m_items := b_win + n') hfr4_gm henv.pos_w henv.meta_le_item
  rw [gmSliceAt_comp_eq, gmSliceAt_comp_eq, hgm3_eq] at hgm4
  have hs'_eq : s' = s₄ := by
    dsimp only [s', s₄, s₃, s₂, s₁, compRemoveLastTailItemGenProg, compRemoveTailApplyProg,
      cpToGmParams_mk]
    rw [StateTransitionSpec.clientState_bind, hloc_s, hloc_r,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind]
  obtain ⟨_, _, _, htd2_step, hdt2_step⟩ := copyCompItem_meta_frame (metaBase := metaBase)
    (V := V) henv.pos_w henv.meta_le_item (b_win + n') d_last s₁
  obtain ⟨hf_w3, _, _, _, _, _, _, hout_w3⟩ :=
    winShrinkRightGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := m_cap) (b_win := b_win) (n_win := n')
      henv.pos_w henv.meta_le_item (by omega) s₂
      (by rw [hdt2_step, ← hmax_eq]; exact hcpl1.dt_lt _)
      (by rw [htd2_step, ← hmax_eq]; exact hcpl1.td_lt _)
  have hframe : CompOpFrame metaBase itemBase U V w N m_cap s s' :=
    hs'_eq.symm ▸ (hfr1.trans <|
      (compOpFrame_copyCompItem henv.pos_w (by omega)
        (lt_of_lt_of_le hp_last.2.1 hm_le) s₁).trans <|
      (compOpFrame_tailWindow hf_w3 hout_w3).trans (CompOpFrame.of_gmFrame hfr4))
  have hpres := gmRemoveTail_preserves_nonTail hb hr_pos htail
  have hgm_fix_eq : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem = gm :=
    hcpl.gm_eq.symm
  refine ⟨hframe, hs'_eq ▸ fixedCoupled_of_gm_update hb_pos hcpl3 hfr4
      (by rw [hgm4, hgm_fix, hgm_fix_eq])
      (by rw [hgm4, hpres.1])
      (by rw [hgm4, hpres.2.1])
      (hl_fix.trans hl_m.symm)
      (by rw [hq_fix, hq_m, hgm_fix_eq])
      (by rw [hv_fix, hv_m, hgm_fix_eq]),
    hs'_eq ▸ hgm4⟩

private def CompRemoveTailLocatePre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), b), s =>
    ∃ U V N m_cap itemBase s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      b < numBuckets N ∧
      1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b)

private def CompRemoveTailReadGM1Pre (w : ℕ) : (CompParams × ℕ) × ℕ → Memory.State → Prop
  | ((cp, metaBase), b), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      0 < bucketBits N ∧
      b < numBuckets N

private theorem realizesBounded_compRemoveTailReadGM1 :
    RealizesBounded .exact compRemoveTailReadGM1Prog
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      CompRemoveTailReadGM1Pre (fun _ _ => 0) := by
  have hrgm := realizesBounded_readCompGMGen
  realize
  all_goals (
    rcases d with ⟨⟨cp, metaBase⟩, b⟩
    dsimp only at *
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hb⟩ := h
    have h0_lt : 0 < globalMetaLen N := by wram_omega [globalMetaLen]
    have hr_idx_lt : gmRIdx b < globalMetaLen N := gmRIdx_lt hb_pos hb
    try simp only [clientState_readCompGMGenProg] at *)
  all_goals try exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by
    simp only [cpN_mk]
    wram_omega [gmRIdx]⟩
  exact fits_of_le_globalMetaLen_comp hb_pos hw hnU hU (by wram_omega [gmRIdx])

private def CompRemoveTailReadGM2Pre (w : ℕ) :
    ((CompParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((cp, metaBase), b), (n_slabs, r_b)), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      0 < bucketBits N ∧
      b < numBuckets N ∧
      n_slabs * slabSize N ≤ N ∧
      1 ≤ r_b ∧ r_b ≤ tailCapPerBucket N ∧
      1 ≤ compGmAt metaBase U w N s.mem 1

private theorem realizesBounded_compRemoveTailReadGM2 :
    RealizesBounded .exact compRemoveTailReadGM2Prog
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      CompRemoveTailReadGM2Pre (fun _ _ => 0) := by
  have hrgm := realizesBounded_readCompGMGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨cp, metaBase⟩, b⟩, ⟨n_slabs, r_b⟩⟩
    try dsimp only at *
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, hb_pos, hb, hns_le, hr_pos, hr_le,
      hnt_pos⟩ := h
    have h1_lt : 1 < globalMetaLen N := by wram_omega [globalMetaLen]
    have hptr_lt : gmTailPtrBase N + (b * tailCapPerBucket N + (r_b - 1)) < globalMetaLen N :=
      gmTailPtrIdx_lt hb_pos hb (by omega)
    have hfit_meta : Fits w (metaBase + offCompItems U w N) := lt_of_le_of_lt hfr hmem.frontier_fits
    try simp only [cpGmTailPtrBase_mk, cpTailCap_mk, cpSlabSize_mk,
      clientState_readCompGMGenProg] at *
    try rw [clientResult_readCompGMGenProg h1_lt] at *)
  all_goals try exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by simp only [cpN_mk]; omega⟩
  all_goals try assumption
  all_goals first
    | exact fits_const_of_offCompItems hfit_meta (by omega)
    | exact fits_of_le_globalMetaLen_comp hb_pos hw hnU hU (by omega)
    | fits

private def CompRemoveTailReadTDPre (w : ℕ) : (CompParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((cp, metaBase), (t_del, n')), s =>
    CompMetaEnv w cp metaBase s ∧ t_del < cpMaxTail cp ∧ n' < cpMaxTail cp

private theorem realizesBounded_compRemoveTailReadTD :
    RealizesBounded .exact compRemoveTailReadTDProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      CompRemoveTailReadTDPre (fun _ _ => 0) := by
  have hrtd := realizesBounded_readCompTDGen
  realize
  all_goals (
    rcases d with ⟨⟨cp, metaBase⟩, ⟨t_del, n'⟩⟩
    dsimp only at *
    obtain ⟨hmeta, ht, hn'⟩ := h
    try simp only [clientState_readCompTDGenProg] at *)
  · exact ⟨hmeta, ht⟩
  · exact ⟨hmeta, hn'⟩

private def CompRemoveTailCalcDensePre (w : ℕ) :
    (CompParams × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((cp, b_win), (c_del, c_last)), _s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      b_win ≤ N ∧
      (0 < maxTailItems N →
        c_del < maxTailItems N ∧ denseOfCirc (maxTailItems N) b_win c_del ≤ N ∧
        c_last < maxTailItems N ∧ denseOfCirc (maxTailItems N) b_win c_last ≤ N)

private theorem realizesBounded_compRemoveTailCalcDense :
    RealizesBounded .exact compRemoveTailCalcDenseProg
      (WordEncoding.encode (α := (CompParams × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      CompRemoveTailCalcDensePre (fun _ _ => 0) := by
  have hdoc := realizesBounded_denseOfCircGen
  realize
  all_goals (
    rcases d with ⟨⟨cp, b_win⟩, ⟨c_del, c_last⟩⟩
    dsimp only at *
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hb_le, hcond⟩ := h)
  · exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hb_le,
      fun hb => ⟨(hcond hb).1, (hcond hb).2.1⟩⟩
  · exact ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hb_le,
      fun hb => ⟨(hcond hb).2.2.1, (hcond hb).2.2.2⟩⟩

private theorem realizesBounded_compRemoveTailLocate :
    RealizesBounded .exact compRemoveTailLocateProg
      (WordEncoding.encode (α := (CompParams × ℕ) × ℕ))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      CompRemoveTailLocatePre (fun _ _ => 0) := by
  have hg1 := realizesBounded_compRemoveTailReadGM1
  have hg2 := realizesBounded_compRemoveTailReadGM2
  have htd := realizesBounded_compRemoveTailReadTD
  have hdc := realizesBounded_compRemoveTailCalcDense
  realize
  · rcases d with ⟨⟨cp, metaBase⟩, b⟩
    obtain ⟨U, V, N, _, _, _, rfl, henv, hb_pos, _, _, hb, _⟩ := h
    exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      henv.meta_le_frontier, hb_pos, hb⟩
  · rcases d with ⟨⟨cp, metaBase⟩, b⟩
    obtain ⟨U, V, N, _, _, _, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos⟩ := h
    have htail := hslot.multi_tail hb_pos
    have hr_le_nt := r_le_ntails_of_tailBijection htail hb
    have hSN := hslot.multi_total_le hb_pos
    obtain ⟨hs1, _, _, _, _, _, _⟩ := compRemoveTailLocate_stages henv hb_pos hcpl hslot hb hr_pos
    dsimp only at *
    rw [hs1.state_eq, hs1.result_eq]; dsimp only
    exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      henv.meta_le_frontier, hb_pos, hb, by omega, hr_pos, htail.r_le b hb, by omega⟩
  · rcases d with ⟨⟨cp, metaBase⟩, b⟩
    obtain ⟨U, V, N, _, _, _, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos⟩ := h
    have htail := hslot.multi_tail hb_pos
    obtain ⟨hs1, hs2, _, _, ht_del_lt, hn'_lt, _⟩ :=
      compRemoveTailLocate_stages henv hb_pos hcpl hslot hb hr_pos
    dsimp only at *
    rw [hs1.state_eq, hs1.result_eq, hs2.state_eq, hs2.result_eq]; dsimp only
    exact ⟨henv.compMetaEnv,
      by simp only [cpMaxTail_mk]; exact lt_of_lt_of_le ht_del_lt htail.ntails_le,
      by simp only [cpMaxTail_mk]; exact lt_of_lt_of_le hn'_lt htail.ntails_le⟩
  · rcases d with ⟨⟨cp, metaBase⟩, b⟩
    obtain ⟨U, V, N, _, _, _, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos⟩ := h
    have hSN := hslot.multi_total_le hb_pos
    obtain ⟨hs1, hs2, hs3, _, ht_del_lt, hn'_lt, hwin0⟩ :=
      compRemoveTailLocate_stages henv hb_pos hcpl hslot hb hr_pos
    dsimp only at *
    rw [hs1.state_eq, hs1.result_eq, hs2.state_eq, hs2.result_eq, hs3.result_eq]; dsimp only
    exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      by omega, fun _ => ⟨hwin0.td_lt _ ht_del_lt,
        le_trans (le_of_lt (hwin0.dense_lt _ ht_del_lt)) hSN,
        hwin0.td_lt _ hn'_lt,
        le_trans (le_of_lt (hwin0.dense_lt _ hn'_lt)) hSN⟩⟩

private theorem compRemoveTailApply_step_pres
    {metaBase itemBase U V w N m_cap b_win n' : ℕ} {s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (d_del d_last : ℕ) (hbn_N : b_win + n' + 1 ≤ N)
    (hn'_max : n' < maxTailItems N)
    (hdt_lt : compDTAt metaBase U w N s.mem ((b_win + n') % maxTailItems N) < maxTailItems N)
    (htd_lt : compTDAt metaBase U w N s.mem n' < maxTailItems N) :
    let s1 := (Memory.spec 0).clientState s
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (d_last, d_del)))
    let s2 := (Memory.spec 0).clientState s1
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (b_win + n', d_last)))
    let s3 := (Memory.spec 0).clientState s2
      (winShrinkRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n')))
    s1.frontier = s.frontier ∧
    WinShrinkRightPre w ((mkCompParams U V w N, metaBase), (b_win, n')) s2 ∧
    s3.frontier = s.frontier ∧
    compGmAt metaBase U w N s3.mem = compGmAt metaBase U w N s.mem := by
  intro s1 s2 s3
  obtain ⟨hf1, _, hgm1, htd1, hdt1⟩ := copyCompItem_meta_frame (metaBase := metaBase) (V := V)
    henv.pos_w henv.meta_le_item d_last d_del s
  obtain ⟨hf2, _, hgm2, htd2, hdt2⟩ := copyCompItem_meta_frame (metaBase := metaBase) (V := V)
    henv.pos_w henv.meta_le_item (b_win + n') d_last s1
  have hf2' : s2.frontier = s.frontier := hf2.trans hf1
  have hgm2' : compGmAt metaBase U w N s2.mem = compGmAt metaBase U w N s.mem := hgm2.trans hgm1
  have htd2' : compTDAt metaBase U w N s2.mem = compTDAt metaBase U w N s.mem := htd2.trans htd1
  have hdt2' : compDTAt metaBase U w N s2.mem = compDTAt metaBase U w N s.mem := hdt2.trans hdt1
  have hdt2_lt : compDTAt metaBase U w N s2.mem ((b_win + n') % maxTailItems N) <
      maxTailItems N := by rw [hdt2']; exact hdt_lt
  have htd2_lt : compTDAt metaBase U w N s2.mem n' < maxTailItems N := by rw [htd2']; exact htd_lt
  obtain ⟨hf3, _, _, _, hgm3, _, _, _⟩ :=
    winShrinkRightGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := m_cap) (b_win := b_win) (n_win := n')
      henv.pos_w henv.meta_le_item hn'_max s2 hdt2_lt htd2_lt
  exact ⟨hf1,
    ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      by rw [hf2']; exact henv.meta_le_frontier, hn'_max, by omega, hdt2_lt, htd2_lt⟩,
    hf3.trans hf2', hgm3.trans hgm2'⟩

private theorem realizesBounded_compRemoveTailApply :
    RealizesBounded .exact compRemoveTailApplyProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      CompRemoveTailApplyPre (fun _ _ => 0) := by
  have hcpy := realizesBounded_copyCompItemGen
  have hwsr := realizesBounded_winShrinkRightGen
  have hrm := realizesBounded_gmRemoveTailOnly
  realize
  all_goals (
    rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, ⟨⟨b_win, n'⟩, ⟨d_del, d_last⟩⟩⟩
    obtain ⟨U, V, N, m_cap, rfl, henv, hb_pos, hb, htail, hr_pos, hbn_N, hbn_cap,
      hd_del, hd_last, hn'_max, hdt_lt, htd_lt⟩ := h
    dsimp only at *
    obtain ⟨hf1, hwsr_pre, _, hgm3'⟩ := compRemoveTailApply_step_pres
      henv d_del d_last hbn_N hn'_max hdt_lt htd_lt)
  · exact ⟨m_cap, henv.compItemEnv, by omega, by omega⟩
  · exact lt_of_le_of_lt (by have := henv.le_U; omega) henv.lt_pow_U
  · exact ⟨m_cap, (henv.of_mem_eq (by rw [hf1])).compItemEnv, by omega, by omega⟩
  · exact hwsr_pre
  · exact ⟨henv.toGmEnv hmem, tailBijection_of_gm_eq hgm3' htail, hb,
      show 1 ≤ compGmAt metaBase U w N _ (gmRIdx b) from hgm3'.symm ▸ hr_pos, hb_pos⟩

private theorem validProg_compRemoveTailApply {w : ℕ}
    {d : ((CompParams × (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))} {s : Memory.State}
    (h : CompRemoveTailApplyPre w d s) :
    ValidProg w 0 s (compRemoveTailApplyProg d) := by
  rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, ⟨⟨b_win, n'⟩, ⟨d_del, d_last⟩⟩⟩
  obtain ⟨U, V, N, m_cap, rfl, henv, hb_pos, hb, htail, hr_pos, hbn_N, hbn_cap,
    hd_del, hd_last, hn'_max, hdt_lt, htd_lt⟩ := h
  obtain ⟨hf1, hwsr_pre, hf3', hgm3'⟩ := compRemoveTailApply_step_pres
    henv d_del d_last hbn_N hn'_max hdt_lt htd_lt
  dsimp only [compRemoveTailApplyProg]
  simp only [cpToGmParams_mk]
  valid_prog [validProg_winShrinkRightGen hwsr_pre,
    (validProg_gmRemoveTailOnly henv.pos_w (lt_of_le_of_lt henv.le_U henv.lt_pow_U)
      hb_pos hb (tailBijection_of_gm_eq hgm3' htail)
      (show 1 ≤ compGmAt metaBase U w N _ (gmRIdx b) from hgm3'.symm ▸ hr_pos)).of_frontier_le
      (hf3' ▸ (gmFrontier_comp_le U w N metaBase).trans henv.meta_le_frontier)]
  · exact validProg_copyCompItemGen ⟨m_cap, henv.compItemEnv, by omega, by omega⟩
  · exact validProg_copyCompItemGen ⟨m_cap, (henv.of_mem_eq hf1.ge).compItemEnv, hbn_cap, by omega⟩

private theorem compRemoveTailApplyPre_of_lastTailPre
    {metaBase itemBase U V w N m_cap b : ℕ} {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (hr_pos : 1 ≤ compGmAt metaBase U w N s.mem (gmRIdx b))
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) ≤ m_cap) :
    let gm := compGmAt metaBase U w N s.mem
    let td := compTDAt metaBase U w N s.mem
    let b_win := gm 0 * slabSize N
    let n' := gm 1 - 1
    let d_del := denseOfCirc (maxTailItems N) b_win
      (td (gm (gmTailPtrIdx N b (gm (gmRIdx b) - 1))))
    let d_last := denseOfCirc (maxTailItems N) b_win (td n')
    CompRemoveTailApplyPre w
      ((((mkCompParams U V w N, (metaBase, itemBase)), b), ((b_win, n'), (d_del, d_last)))) s := by
  have htail := hslot.multi_tail hb_pos
  have hr_le_nt := r_le_ntails_of_tailBijection htail hb
  have hSN := hslot.multi_total_le hb_pos
  have hmax_eq : max (maxTailItems N) 1 = maxTailItems N :=
    Nat.max_eq_left (maxTailItems_pos_of_bucketBits_pos hb_pos)
  obtain ⟨_, _, _, _, ht_del_lt, hn'_lt, hwin0⟩ :=
    compRemoveTailLocate_stages henv hb_pos hcpl hslot hb hr_pos
  unfold totalSlots at hm_cap; rw [ite_eq_right hb_pos.ne'] at hm_cap
  refine ⟨U, V, N, m_cap, rfl, henv, hb_pos, hb, htail, hr_pos, by omega, by omega,
    by have := hwin0.dense_lt _ ht_del_lt; omega,
    by have := hwin0.dense_lt _ hn'_lt; omega,
    lt_of_lt_of_le hn'_lt htail.ntails_le,
    by rw [← hmax_eq]; exact hcpl.dt_lt _,
    by rw [← hmax_eq]; exact hcpl.td_lt _⟩

theorem realizesBounded_compRemoveLastTailItemGen :
    RealizesBounded .exact compRemoveLastTailItemGenProg
      (WordEncoding.encode (α := (CompParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompRemoveLastTailPre (fun _ _ => 0) := by
  have hloc := realizesBounded_compRemoveTailLocate
  have happ := realizesBounded_compRemoveTailApply
  realize
  · rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, _⟩ := h
    exact ⟨U, V, N, m_cap, itemBase, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos⟩
  · rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, hm_cap⟩ := h
    dsimp only at *
    obtain ⟨hloc_s, hloc_r, _⟩ := compRemoveTailLocate_spec henv hb_pos hcpl hslot hb hr_pos
    rw [hloc_s, hloc_r]
    dsimp only
    exact compRemoveTailApplyPre_of_lastTailPre henv hb_pos hcpl hslot hb hr_pos hm_cap

theorem validProg_compRemoveLastTailItemGen {w : ℕ} {d : (CompParams × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (h : CompRemoveLastTailPre w d s) :
    ValidProg w 0 s (compRemoveLastTailItemGenProg d) := by
  rcases d with ⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩
  obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, hr_pos, hm_cap⟩ := h
  obtain ⟨hloc_s, hloc_r, hloc_v⟩ := compRemoveTailLocate_spec henv hb_pos hcpl hslot hb hr_pos
  dsimp only [compRemoveLastTailItemGenProg]
  valid_prog [hloc_v, validProg_compRemoveTailApply
      (compRemoveTailApplyPre_of_lastTailPre henv hb_pos hcpl hslot hb hr_pos hm_cap)]
    with [hloc_s, hloc_r]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
