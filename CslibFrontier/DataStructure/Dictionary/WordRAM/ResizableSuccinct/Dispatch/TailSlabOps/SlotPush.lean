/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.WindowHelpers
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.TailPush
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.PromoteSlab
import CslibFrontier.Tactic.ValidProg

/-!
# Amortized `O(1)` Compacted Slot Push (`compPushBackSlotGenProg`)

Implements and certifies `compPushBackSlotGenProg`, appending `(q_val, v_val)` at logical slot
`bCount N gm b` of bucket `b` and promoting `K` tail items into a full slab when `r_b + 1 = 2 * K`,
with `O(1)` amortized `memoryCost` against `98 * slotPotential N gm`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compPushBackSlotGenProg`,
  `CompPushBackSlotPre`: compacted bucket-append operation and its parameter-free realization
  precondition.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.compPushBackSlotGenProg_effect`,
  `realizesBounded_compPushBackSlotGen`, `validProg_compPushBackSlotGen`: `FixedCoupled` equivalence
  to `pushBackSlotProg`, `O(1)` amortized cost bound, `RealizesBounded .exact` certificate, and
  `ValidProg` admissibility.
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

private def compPushBackSingleGenProg :
    ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog Unit
  | (((cp, (metaBase, itemBase)), q_val), v_val) => do
    let c ← readCompGMGenProg ((cp, metaBase), 0)
    writeCompItemGenProg (((cp, itemBase), c), (q_val, v_val))
    writeCompGMGenProg (((cp, metaBase), 0), c + 1)

private def compPushBackMultiGenProg :
    (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, (metaBase, itemBase)), b), q_val), v_val) => do
    let r_b_new ← compPushBackTailWriteGenProg
      ((((cp, (metaBase, itemBase)), b), q_val), v_val)
    if r_b_new = cpTwoSlabSize cp then
      compPromoteSlabGenProg ((cp, (metaBase, itemBase)), b)
    else
      pure ()

/-- Append `(q_val, v_val)` at logical slot `bCount N gm b` of bucket `b` in compacted layout
`(metaBase, itemBase)`, promoting `K = slabSize N` tail items into a full slab when
`r_b + 1 = 2 * K` (`¬ReadsWidth`). -/
def compPushBackSlotGenProg :
    (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | ((((cp, (metaBase, itemBase)), b), q_val), v_val) =>
    if cpBucketBits cp = 0 then
      compPushBackSingleGenProg (((cp, (metaBase, itemBase)), q_val), v_val)
    else
      compPushBackMultiGenProg ((((cp, (metaBase, itemBase)), b), q_val), v_val)

/-- Precondition for `compPushBackSlotGenProg`. -/
@[expose] def CompPushBackSlotPre (w : ℕ) :
    (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | ((((cp, (metaBase, itemBase)), b), q_val), v_val), s =>
    ∃ U V N m_cap s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      b < numBuckets N ∧
      totalSlots N (compGmAt metaBase U w N s.mem) < N ∧
      totalSlots N (compGmAt metaBase U w N s.mem) + 1 ≤ m_cap ∧
      q_val < 2 ^ quotientBits U N ∧
      v_val < 2 ^ valBits V

private theorem promoteSlabInv_and_cap_of_tailWrite
    {metaBase itemBase U V w N m_cap b q_val v_val : ℕ} {s_fix s : Memory.State}
    (hb_pos : 0 < bucketBits N)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hcpl1 : FixedCoupled metaBase itemBase U V w N
      ((Memory.spec 0).clientState s_fix
        (pushBackTailWriteProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
          (((0, b), q_val), v_val)))
      ((Memory.spec 0).clientState s
        (compPushBackTailWriteGenProg
          ((((mkCompParams U V w N, (metaBase, itemBase)), b), q_val), v_val))))
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (htot : totalSlots N (compGmAt metaBase U w N s.mem) < N)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) + 1 ≤ m_cap)
    (hq_lt : q_val < 2 ^ quotientBits U N) (hv_lt : v_val < 2 ^ valBits V)
    (hprom : compGmAt metaBase U w N s.mem (gmRIdx b) + 1 = 2 * slabSize N) :
    PromoteSlabInv U V (ghostW w) N (epochHashSpace U (ghostW w) N) 0 b
        ((Memory.spec 0).clientState s_fix
          (pushBackTailWriteProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
            (((0, b), q_val), v_val))) ∧
      totalSlots N (compGmAt metaBase U w N
        ((Memory.spec 0).clientState s
          (compPushBackTailWriteGenProg
            ((((mkCompParams U V w N, (metaBase, itemBase)), b), q_val), v_val))).mem) ≤
        m_cap := by
  have hb0 : bucketBits N ≠ 0 := hb_pos.ne'
  have hwg : 0 < ghostW w := by simp only [ghostW]; omega
  have hslot_fix : SlotStoreInv N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      s_fix.mem) := slotStoreInv_of_gm_eq hcpl.gm_eq.symm hslot
  have htot_fix : totalSlots N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      s_fix.mem) < N := hcpl.gm_eq ▸ htot
  obtain ⟨_, _, _, _, _, htail_f1, hslab_f1, htot_f1, _, hrb_f1, hother_f1, _⟩ :=
    pushBackTailWriteProg_effect (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hwg hb_pos s_fix hslot_fix hb htot_fix
      hq_lt hv_lt
  simp only [totalSlots, hb0, ↓reduceIte] at htot_fix
  refine ⟨⟨hb, htail_f1, hslab_f1, ?_, fun b' hb' hne => ?_, by omega⟩, ?_⟩
  · rw [hrb_f1, congrFun hcpl.gm_eq.symm (gmRIdx b), hprom]
  · rw [(hother_f1 b' hb' hne).1, (hother_f1 b' hb' hne).2]
    exact hslot_fix.multi_r_bounds hb_pos b' hb'
  · simp only [hcpl1.gm_eq, hcpl.gm_eq, totalSlots, hb0, ↓reduceIte, htot_f1] at hm_cap ⊢; omega

/-- `compPushBackSlotGenProg` maintains `FixedCoupled` with `pushBackSlotProg`, preserves outside
memory via `CompOpFrame`, and satisfies the `O(1)` amortized `memoryCost` bound against
`98 * slotPotential N gm`. -/
theorem compPushBackSlotGenProg_effect {metaBase itemBase U V w N m_cap b q_val v_val : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (htot : totalSlots N (compGmAt metaBase U w N s.mem) < N)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) + 1 ≤ m_cap)
    (hq_lt : q_val < 2 ^ quotientBits U N) (hv_lt : v_val < 2 ^ valBits V) :
    let d := ((((mkCompParams U V w N, (metaBase, itemBase)), b), q_val), v_val)
    let s' := (Memory.spec 0).clientState s (compPushBackSlotGenProg d)
    let s_fix' := (Memory.spec 0).clientState s_fix
      (pushBackSlotProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, b), q_val), v_val))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
    memoryCost (compPushBackSlotGenProg d) s +
      98 * slotPotential N (compGmAt metaBase U w N s'.mem) ≤
      98 * slotPotential N (compGmAt metaBase U w N s.mem) + 178 := by
  intro d s' s_fix'
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  set gm₀ := compGmAt metaBase U w N s.mem
  have hslot_fix : SlotStoreInv N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      s_fix.mem) := slotStoreInv_of_gm_eq hcpl.gm_eq.symm hslot
  have htot_fix : totalSlots N (gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N)
      s_fix.mem) < N := by rw [← hcpl.gm_eq]; exact htot
  by_cases hb0 : bucketBits N = 0
  · obtain rfl : b = 0 := Nat.lt_one_iff.mp (by simpa only [numBuckets, hb0, pow_zero] using hb)
    unfold totalSlots at htot hm_cap; rw [ite_eq_left hb0] at htot hm_cap
    have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
    have hc1_pow : gm₀ 0 + 1 < 2 ^ globalPtrBits N :=
      lt_two_pow_globalPtrBits_of_le_n_max (by omega)
    set s₂ := (Memory.spec 0).clientState s
      (writeCompItemGenProg (((mkCompParams U V w N, itemBase), gm₀ 0), (q_val, v_val)))
    set s₃ := (Memory.spec 0).clientState s₂
      (writeCompGMGenProg (((mkCompParams U V w N, metaBase), 0), gm₀ 0 + 1))
    have hs'_eq : s' = s₃ := by
      dsimp only [s', d, compPushBackSlotGenProg, compPushBackSingleGenProg]
      simp only [cpBucketBits_mk, hb0, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, clientResult_readCompGMGenProg h0_lt,
        clientState_readCompGMGenProg, StateTransitionSpec.clientState_bind]
    obtain ⟨hlm_item, hgm_item, htd_item, hdt_item, hq_item, hv_item⟩ :=
      writeCompItemGenProg_effect henv.pos_w henv.meta_le_item (Nat.lt_succ_self (gm₀ 0))
        hq_lt hv_lt s
    obtain ⟨hg_f, hl_f, hq_f, hv_f⟩ := writeQuotValProg_effect hwg htot hq_lt hv_lt s_fix
    have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s_fix
            (writeQuotProg U (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, gm₀ 0), q_val)))
          (writeValProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, gm₀ 0), v_val)))
        (writeGMProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, 0), gm₀ 0 + 1)) := by
      dsimp only [s_fix', pushBackSlotProg, pushBackSlotGenProg]
      simp only [p_bucketBits_mk, hb0, ↓reduceIte, readGMGenProg_mk, writeQuotGenProg_mk,
        writeValGenProg_mk, writeGMGenProg_mk]
      rw [StateTransitionSpec.clientState_bind, clientState_readGMProg,
        clientResult_readGMProg s_fix h0_lt, congrFun hcpl.gm_eq.symm 0,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
    have het0 : epochTotalSlots N (compGmAt metaBase U w N s.mem) = gm₀ 0 := ite_eq_left hb0
    have field_eq {comp_new comp_old fix : ℕ → ℕ} {v : ℕ}
        (hagree : ∀ i < gm₀ 0, comp_new i = comp_old i)
        (hcpl_f : ∀ i < gm₀ 0, comp_old i = fix i) :
        ∀ idx < gm₀ 0 + 1, Function.update comp_new (gm₀ 0) v idx =
          Function.update fix (gm₀ 0) v idx := fun idx hidx => by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hi | rfl
      · rw [Function.update_of_ne hi.ne, Function.update_of_ne hi.ne, hagree idx hi, hcpl_f idx hi]
      · rw [Function.update_self, Function.update_self]
    obtain ⟨hfr3, hcpl'⟩ := fixedCoupled_singleBucket_writeGM (m_cap := m_cap) henv.pos_w
      henv.meta_le_item hb0 hc1_pow (hgm_item.trans (hcpl.gm_eq.trans hg_f.symm))
      (hlm_item.trans (hcpl.lm_eq.trans hl_f.symm))
      (fun i => htd_item.symm ▸ hcpl.td_lt i) (fun i => hdt_item.symm ▸ hcpl.dt_lt i)
      (fun idx hidx => hq_item ▸ hq_f ▸ field_eq
        (fun i hi => compQuotAt_of_lt s.mem (by omega) hi)
        (fun i hi => by
          simpa only [het0, physByBase, hb0, ↓reduceIte] using hcpl.quot_eq i (het0 ▸ hi))
        idx hidx)
      (fun idx hidx => hv_item ▸ hv_f ▸ field_eq
        (fun i hi => compValAt_of_lt s.mem (by omega) hi)
        (fun i hi => by
          simpa only [het0, physByBase, hb0, ↓reduceIte] using hcpl.val_eq i (het0 ▸ hi))
        idx hidx)
    refine ⟨hs'_eq.symm ▸ (compOpFrame_writeCompItem henv.pos_w (by omega) s).trans hfr3,
      hs'_eq.symm ▸ hs_fix'_eq.symm ▸ hcpl', ?_⟩
    have hcost : memoryCost (compPushBackSlotGenProg d) s = 14 := by
      dsimp only [d, compPushBackSlotGenProg, compPushBackSingleGenProg, writeCompItemGenProg]
      simp [hb0]
    simp only [hcost, slotPotential, hb0, ↓reduceIte]; omega
  · have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    obtain ⟨hres1, hfr1, hcpl1⟩ :=
      compPushBackTailWrite_effect henv hb_pos hcpl hslot hb htot hm_cap hq_lt hv_lt
    obtain ⟨hres_f1, _, _, _, _, _, _, _, hqb_f1, hrb_f1, hother_f1, _⟩ :=
      pushBackTailWriteProg_effect (U := U) (V := V) (w := ghostW w) (n_max := N)
        (h_space := epochHashSpace U (ghostW w) N) hwg hb_pos s_fix hslot_fix hb htot_fix
        hq_lt hv_lt
    set s₁ := (Memory.spec 0).clientState s (compPushBackTailWriteGenProg d)
    set s_fix₁ := (Memory.spec 0).clientState s_fix
      (pushBackTailWriteProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, b), q_val), v_val))
    rw [congrFun hcpl.gm_eq.symm (gmRIdx b)] at hres_f1 hrb_f1
    let finish : Memory.Prog Unit :=
      if gm₀ (gmRIdx b) + 1 = 2 * slabSize N then
        compPromoteSlabGenProg ((mkCompParams U V w N, (metaBase, itemBase)), b)
      else pure ()
    have hstate : s' = (Memory.spec 0).clientState s₁ finish := by
      dsimp only [s', s₁, d, gm₀, finish, compPushBackSlotGenProg, compPushBackMultiGenProg]
      simp only [cpBucketBits_mk, hb0, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, hres1]
      simp only [cpTwoSlabSize_mk]
      by_cases h : compGmAt metaBase U w N s.mem (gmRIdx b) + 1 = 2 * slabSize N <;>
        simp only [h, ↓reduceIte]
    have hstateFix : s_fix' = (Memory.spec 0).clientState s_fix₁
        (if gm₀ (gmRIdx b) + 1 = 2 * slabSize N then
          promoteSlabProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b)
        else pure ()) := by
      dsimp only [s_fix', pushBackSlotProg, pushBackSlotGenProg]
      simp only [succinct_param_simps, hb0, ↓reduceIte, pushBackTailWriteGenProg_mk,
        promoteSlabGenProg_mk]
      rw [StateTransitionSpec.clientState_bind, hres_f1]
    have hcost : memoryCost (compPushBackSlotGenProg d) s = 42 + memoryCost finish s₁ := by
      prog_cost [d, s₁, gm₀, finish, compPushBackSlotGenProg, compPushBackMultiGenProg,
        cpBucketBits_mk, hb0, cpTwoSlabSize_mk, memoryCost_compPushBackTailWriteGenProg, hres1]
    suffices hrun : CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
        FixedCoupled metaBase itemBase U V w N s_fix' s' ∧
        memoryCost (compPushBackSlotGenProg d) s ≤
          98 * pushBackWork (slabSize N) (gm₀ (gmRIdx b)) + 80 ∧
        (compGmAt metaBase U w N s'.mem (gmQIdx b) =
            (pushBackCounts (slabSize N) (gm₀ (gmQIdx b)) (gm₀ (gmRIdx b))).1 ∧
          compGmAt metaBase U w N s'.mem (gmRIdx b) =
            (pushBackCounts (slabSize N) (gm₀ (gmQIdx b)) (gm₀ (gmRIdx b))).2) ∧
        ∀ b' < numBuckets N, b' ≠ b →
          compGmAt metaBase U w N s'.mem (gmQIdx b') = gm₀ (gmQIdx b') ∧
          compGmAt metaBase U w N s'.mem (gmRIdx b') = gm₀ (gmRIdx b') by
      obtain ⟨hfr, hcpl', hcharge, hcnt, hoth⟩ := hrun
      have hpot := slotPotential_pushBack_le (gm := gm₀) (gm' := compGmAt metaBase U w N s'.mem)
        hb_pos hb hcnt hoth
      exact ⟨hfr, hcpl', by dsimp only [gm₀] at hcharge hpot ⊢; omega⟩
    by_cases hprom : gm₀ (gmRIdx b) + 1 = 2 * slabSize N
    · have hs'_eq : s' = (Memory.spec 0).clientState s₁
          (compPromoteSlabGenProg ((mkCompParams U V w N, (metaBase, itemBase)), b)) := by
        simpa only [finish, hprom, ↓reduceIte] using hstate
      have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState s_fix₁
          (promoteSlabProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b)) := by
        simpa only [hprom, ↓reduceIte] using hstateFix
      obtain ⟨hpre_prom, hm_cap1⟩ :=
        promoteSlabInv_and_cap_of_tailWrite hb_pos hcpl hcpl1 hslot hb htot hm_cap hq_lt hv_lt hprom
      obtain ⟨hfr2, hcpl2, hcost2⟩ :=
        compPromoteSlab_effect (henv.of_mem_eq (s' := s₁) (by rw [hfr1.frontier_eq]))
          hb_pos hpre_prom hcpl1 hm_cap1
      obtain ⟨_, _, _, _, hqb_f2, hrb_f2, hother_f2, _, _, _⟩ :=
        promoteSlabProg_effect hwg hb_pos s_fix₁ hpre_prom
      refine ⟨hs'_eq.symm ▸ hfr1.trans hfr2, hs'_eq.symm ▸ hs_fix'_eq.symm ▸ hcpl2, ?_, ?_, ?_⟩
      · rw [hcost, pushBackWork, ite_eq_left hprom]
        simp only [finish, hprom, ↓reduceIte]; omega
      · rw [pushBackCounts, ite_eq_left hprom, hs'_eq, hcpl2.gm_eq]
        exact ⟨hqb_f2.trans (congrArg (· + 1) (hqb_f1.trans (congrFun hcpl.gm_eq.symm _))), hrb_f2⟩
      · intro b' hb' hne; rw [hs'_eq, hcpl2.gm_eq]
        exact ⟨(hother_f2 b' hb' hne).1.trans ((hother_f1 b' hb' hne).1.trans
            (congrFun hcpl.gm_eq.symm _)),
          (hother_f2 b' hb' hne).2.trans ((hother_f1 b' hb' hne).2.trans
            (congrFun hcpl.gm_eq.symm _))⟩
    · have hs'_eq : s' = s₁ := by
        rw [hstate]
        simp only [finish, hprom, ↓reduceIte]
        rw [StateTransitionSpec.clientState_pure]
      have hs_fix'_eq : s_fix' = s_fix₁ := by
        rw [hstateFix]
        simp only [hprom, ↓reduceIte]
        rw [StateTransitionSpec.clientState_pure]
      refine ⟨hs'_eq.symm ▸ hfr1, hs'_eq.symm ▸ hs_fix'_eq.symm ▸ hcpl1, ?_, ?_, ?_⟩
      · simp only [hcost, finish, pushBackWork, hprom, ↓reduceIte, memoryCost_pure]; omega
      · rw [pushBackCounts, ite_eq_right hprom, hs'_eq, hcpl1.gm_eq]
        exact ⟨hqb_f1.trans (congrFun hcpl.gm_eq.symm _), hrb_f1⟩
      · intro b' hb' hne; rw [hs'_eq, hcpl1.gm_eq]
        exact ⟨(hother_f1 b' hb' hne).1.trans (congrFun hcpl.gm_eq.symm _),
          (hother_f1 b' hb' hne).2.trans (congrFun hcpl.gm_eq.symm _)⟩

private theorem realizesBounded_compPushBackMultiGen :
    RealizesBounded .exact compPushBackMultiGenProg
      (WordEncoding.encode (α := (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompPushBackTailWritePre (fun _ _ => 0) := by
  have htw := realizesBounded_compPushBackTailWriteGen
  have hpr := realizesBounded_compPromoteSlabGen
  realize
  · exact h
  · rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, q_val⟩, v_val⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, htot, hm_cap,
      hq_lt, hv_lt⟩ := h
    obtain ⟨hres1, hfr1, hcpl1⟩ :=
      compPushBackTailWrite_effect henv hb_pos hcpl hslot hb htot hm_cap hq_lt hv_lt
    rw [hres1, cpTwoSlabSize_mk] at hc
    obtain ⟨hpre_prom, hm_cap1⟩ := promoteSlabInv_and_cap_of_tailWrite hb_pos hcpl hcpl1
      hslot hb htot hm_cap hq_lt hv_lt hc
    exact ⟨U, V, N, m_cap, _, rfl, henv.of_mem_eq hfr1.frontier_eq.symm.le,
      hb_pos, hpre_prom, hcpl1, hm_cap1⟩

private def CompPushBackSinglePre (w : ℕ) :
    ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ → Memory.State → Prop
  | (((cp, (metaBase, itemBase)), _q_val), _v_val), s =>
    ∃ U V N m_cap,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      compGmAt metaBase U w N s.mem 0 < N ∧
      compGmAt metaBase U w N s.mem 0 < m_cap

private theorem realizesBounded_compPushBackSingleGen :
    RealizesBounded .exact compPushBackSingleGenProg
      (WordEncoding.encode (α := ((CompParams × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompPushBackSinglePre (fun _ _ => 0) := by
  have hrgm := realizesBounded_readCompGMGen
  have hwit := realizesBounded_writeCompItemGen
  have hwgm := realizesBounded_writeCompGMGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, q_val⟩, v_val⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, rfl, henv, hc_lt_N, hc_lt_cap⟩ := h
    have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
    try simp only [clientState_readCompGMGenProg] at *
    try rw [clientResult_readCompGMGenProg h0_lt] at *)
  · exact ⟨henv.compMetaEnv, by simp only [cpN_mk]; exact h0_lt⟩
  all_goals try {
    change Fits w _
    exact lt_of_le_of_lt (by have := henv.le_U; omega) henv.lt_pow_U
  }
  · exact ⟨m_cap, henv.compItemEnv, hc_lt_cap⟩
  · refine ⟨(henv.of_mem_eq ?_).compMetaEnv, by simp only [cpN_mk]; exact h0_lt⟩
    dsimp only [writeCompItemGenProg]
    rw [StateTransitionSpec.clientState_bind, clientState_writeCompValGenProg,
      clientState_writeCompQuotGenProg]

theorem realizesBounded_compPushBackSlotGen :
    RealizesBounded .exact compPushBackSlotGenProg
      (WordEncoding.encode (α := (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      CompPushBackSlotPre (fun _ _ => 0) := by
  have hsng := realizesBounded_compPushBackSingleGen
  have hmul := realizesBounded_compPushBackMultiGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, q_val⟩, v_val⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hcpl, hslot, hb, htot, hm_cap, hq_lt, hv_lt⟩ := h)
  · rw [cpBucketBits_mk] at hc
    unfold totalSlots at htot hm_cap; rw [ite_eq_left hc] at htot hm_cap
    exact ⟨U, V, N, m_cap, rfl, henv, htot, by omega⟩
  · rw [cpBucketBits_mk] at hc
    exact ⟨U, V, N, m_cap, s_fix, rfl, henv, Nat.pos_of_ne_zero hc, hcpl, hslot, hb, htot,
      hm_cap, hq_lt, hv_lt⟩

theorem validProg_compPushBackSlotGen {w : ℕ}
    {d : (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (h : CompPushBackSlotPre w d s) :
    ValidProg w 0 s (compPushBackSlotGenProg d) := by
  rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, q_val⟩, v_val⟩
  obtain ⟨U, V, N, m_cap, s_fix, rfl, henv, hcpl, hslot, hb, htot, hm_cap, hq_lt, hv_lt⟩ := h
  have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
  dsimp only [compPushBackSlotGenProg, compPushBackSingleGenProg, compPushBackMultiGenProg]
  simp only [succinct_param_simps]
  apply validProg_ite
  · intro hb0
    unfold totalSlots at hm_cap; rw [ite_eq_left hb0] at hm_cap
    valid_prog with [clientState_readCompGMGenProg, clientResult_readCompGMGenProg h0_lt]
    · exact validProg_readCompGMGen ⟨henv.compMetaEnv, h0_lt⟩
    · exact validProg_writeCompItemGen ⟨m_cap, henv.compItemEnv, by omega⟩
    · exact validProg_writeCompGMGen
        ⟨(henv.of_mem_eq (by rw [clientState_writeCompItemGenProg])).compMetaEnv, h0_lt⟩
  · intro hb0
    have hb_pos : 0 < bucketBits N := Nat.pos_of_ne_zero hb0
    obtain ⟨hres1, hfr1, hcpl1⟩ :=
      compPushBackTailWrite_effect henv hb_pos hcpl hslot hb htot hm_cap hq_lt hv_lt
    valid_prog with [hres1]
    · exact validProg_compPushBackTailWriteGen
        ⟨U, V, N, m_cap, s_fix, rfl, henv, hb_pos, hcpl, hslot, hb, htot, hm_cap, hq_lt, hv_lt⟩
    · rename_i hprom
      obtain ⟨hpre_prom, hm_cap1⟩ := promoteSlabInv_and_cap_of_tailWrite hb_pos hcpl hcpl1
        hslot hb htot hm_cap hq_lt hv_lt hprom
      exact validProg_compPromoteSlabGen ⟨U, V, N, m_cap, _, rfl,
        henv.of_mem_eq hfr1.frontier_eq.symm.le, hb_pos, hpre_prom, hcpl1, hm_cap1⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

end
