/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.WindowHelpers

/-!
# Compacted Tail Push-Write Subroutine (`compPushBackTailWriteGenProg`)

Implements and certifies `compPushBackTailWriteGenProg`, coupling compacted circular-window growth
and tail-item append to `pushBackTailWriteProg` via `FixedCoupled`.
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

private def compPushBackReadWinProg : CompParams × ℕ → Memory.Prog (ℕ × ℕ)
  | (cp, metaBase) => do
    let n_slabs ← readCompGMGenProg ((cp, metaBase), 0)
    let n_tails ← readCompGMGenProg ((cp, metaBase), 1)
    pure (n_slabs * cpSlabSize cp, n_tails)

private def compPushBackGrowGMProg : ((CompParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog ℕ
  | (((cp, metaBase), b), (b_win, n_tails)) => do
    winGrowRightGenProg ((cp, metaBase), (b_win, n_tails))
    let t_new ← compAppendTailGMGenProg ((cp, metaBase), b)
    pure (b_win + t_new)

private def compPushBackWriteReadProg :
    (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((((cp, (metaBase, itemBase)), b), d_new), (q_val, v_val)) => do
    writeCompItemGenProg (((cp, itemBase), d_new), (q_val, v_val))
    let r_idx := 4 + (b + b + b) + 1
    readCompGMGenProg ((cp, metaBase), r_idx)

/-- Grow the circular tail window on the right, append a tail entry for bucket `b`, write
`(q_val, v_val)`, and return `r_b'`. -/
def compPushBackTailWriteGenProg :
    (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((cp, (metaBase, itemBase)), b), q_val), v_val) => do
    let wn ← compPushBackReadWinProg (cp, metaBase)
    let d_new ← compPushBackGrowGMProg (((cp, metaBase), b), wn)
    compPushBackWriteReadProg ((((cp, (metaBase, itemBase)), b), d_new), (q_val, v_val))

@[simp] theorem memoryCost_compPushBackTailWriteGenProg
    (d : (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (compPushBackTailWriteGenProg d) s = 42 := by
  rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, q_val⟩, v_val⟩
  simp [compPushBackTailWriteGenProg, compPushBackReadWinProg, compPushBackGrowGMProg,
    compPushBackWriteReadProg, writeCompItemGenProg]

/-- Precondition for `compPushBackTailWriteGenProg`. -/
@[expose] def CompPushBackTailWritePre (w : ℕ) :
    (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | ((((cp, (metaBase, itemBase)), b), q_val), v_val), s =>
    ∃ U V N m_cap s_fix,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      FixedCoupled metaBase itemBase U V w N s_fix s ∧
      SlotStoreInv N (compGmAt metaBase U w N s.mem) ∧
      b < numBuckets N ∧
      totalSlots N (compGmAt metaBase U w N s.mem) < N ∧
      totalSlots N (compGmAt metaBase U w N s.mem) + 1 ≤ m_cap ∧
      q_val < 2 ^ quotientBits U N ∧
      v_val < 2 ^ valBits V

private theorem compPushBackReadWin_step {metaBase U V w N : ℕ} {s : Memory.State}
    (hmeta : CompMetaEnv w (mkCompParams U V w N) metaBase s) :
    StepSpec w 0 s (compPushBackReadWinProg (mkCompParams U V w N, metaBase))
      s (compGmAt metaBase U w N s.mem 0 * slabSize N, compGmAt metaBase U w N s.mem 1) := by
  have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
  have h1_lt : 1 < globalMetaLen N := by unfold globalMetaLen; omega
  dsimp only [compPushBackReadWinProg, cpSlabSize_mk]
  exact (stepSpec_readCompGM hmeta h0_lt).bind <|
    (stepSpec_readCompGM hmeta h1_lt).bind (.pure _ _)

private theorem compPushBackGrowGM_step {metaBase itemBase U V w N m_cap m_items b b_win n_win : ℕ}
    {s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (htail : TailBijection N (compGmAt metaBase U w N s.mem)
      (fun b' => compGmAt metaBase U w N s.mem (gmRIdx b'))
      (compGmAt metaBase U w N s.mem 1))
    (hr_lt : compGmAt metaBase U w N s.mem (gmRIdx b) < tailCapPerBucket N)
    (hbn_N : b_win + n_win ≤ N) (hn_win : n_win = compGmAt metaBase U w N s.mem 1) :
    let s₁ := (Memory.spec 0).clientState s
      (winGrowRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win)))
    let s₂ := (Memory.spec 0).clientState s₁
      (compAppendTailGMGenProg ((mkCompParams U V w N, metaBase), b))
    StepSpec w 0 s
      (compPushBackGrowGMProg (((mkCompParams U V w N, metaBase), b), (b_win, n_win)))
      s₂ (b_win + n_win) ∧
    CompOpFrame metaBase itemBase U V w N m_cap s s₂ ∧
    compTDAt metaBase U w N s₂.mem =
      (winGrowRight (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).1 ∧
    compDTAt metaBase U w N s₂.mem =
      (winGrowRight (maxTailItems N) b_win n_win
        (compTDAt metaBase U w N s.mem, compDTAt metaBase U w N s.mem)).2 ∧
    compLmAt metaBase U w N s₂.mem = compLmAt metaBase U w N s.mem ∧
    compGmAt metaBase U w N s₂.mem = gmAppendTail N (compGmAt metaBase U w N s.mem) b ∧
    compQuotAt itemBase U V w N m_items s₂.mem = compQuotAt itemBase U V w N m_items s.mem ∧
    compValAt itemBase U V w N m_items s₂.mem = compValAt itemBase U V w N m_items s.mem := by
  intro s₁ s₂
  have ht_cap : n_win < maxTailItems N := hn_win ▸ ntails_lt_maxTailItems_of_r_lt hb hr_lt htail
  obtain ⟨hf_w1, htd_w1, hdt_w1, hlm_w1, hgm_w1, hq_w1, hv_w1, hout_w1⟩ :=
    winGrowRightGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := m_items) (b_win := b_win) (n_win := n_win)
      henv.pos_w henv.meta_le_item ht_cap s
  obtain ⟨hres_app, hfr_app, hgm_app⟩ :=
    compAppendTailGMGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := m_items) (b := b)
      henv.pos_w henv.meta_le_item hb_pos hb s₁
      (tailBijection_of_gm_eq hgm_w1 htail) (by rw [hgm_w1]; exact hr_lt)
  rw [hgm_w1] at hres_app hgm_app
  have hv1 : StepSpec w 0 s
      (winGrowRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win))) s₁ () :=
    ⟨rfl, Subsingleton.elim _ _, validProg_winGrowRightGen ⟨henv.compMetaEnv,
      by simpa only [cpMaxTail_mk] using ht_cap, by simpa only [cpN_mk] using hbn_N⟩⟩
  have hv2 : StepSpec w 0 s₁
      (compAppendTailGMGenProg ((mkCompParams U V w N, metaBase), b)) s₂ n_win :=
    ⟨rfl, hres_app.trans hn_win.symm, validProg_compAppendTailGMGen
      ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
        by rw [hf_w1]; exact henv.meta_le_frontier, hb_pos, hb,
        tailBijection_of_gm_eq hgm_w1 htail, by rw [hgm_w1]; exact hr_lt⟩⟩
  refine ⟨hv1.bind (hv2.bind (.pure _ _)),
    (compOpFrame_tailWindow hf_w1 hout_w1).trans (CompOpFrame.of_gmFrame hfr_app),
    hfr_app.td_eq.trans htd_w1, hfr_app.dt_eq.trans hdt_w1,
    hfr_app.lm_eq.trans hlm_w1, hgm_app, hfr_app.quot_eq.trans hq_w1, hfr_app.val_eq.trans hv_w1⟩

theorem compPushBackTailWrite_effect {metaBase itemBase U V w N m_cap b q_val v_val : ℕ}
    {s_fix s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hcpl : FixedCoupled metaBase itemBase U V w N s_fix s)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (htot : totalSlots N (compGmAt metaBase U w N s.mem) < N)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) + 1 ≤ m_cap)
    (hq_lt : q_val < 2 ^ quotientBits U N) (hv_lt : v_val < 2 ^ valBits V) :
    let d := ((((mkCompParams U V w N, (metaBase, itemBase)), b), q_val), v_val)
    let s' := (Memory.spec 0).clientState s (compPushBackTailWriteGenProg d)
    let s_fix' := (Memory.spec 0).clientState s_fix
      (pushBackTailWriteProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        (((0, b), q_val), v_val))
    (Memory.spec 0).clientResult s (compPushBackTailWriteGenProg d) =
      compGmAt metaBase U w N s.mem (gmRIdx b) + 1 ∧
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' := by
  intro d s' s_fix'
  have hb0 : bucketBits N ≠ 0 := hb_pos.ne'
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  set gm₀ := compGmAt metaBase U w N s.mem
  have htot_eq : totalSlots N gm₀ = gm₀ 0 * slabSize N + gm₀ 1 := ite_eq_right hb0
  have hSN_lt : gm₀ 0 * slabSize N + gm₀ 1 < N := htot_eq ▸ htot
  have htail₀ := hslot.multi_tail hb_pos
  have hr_lt : gm₀ (gmRIdx b) < tailCapPerBucket N := (hslot.multi_r_bounds hb_pos b hb).1
  have ht_cap : gm₀ 1 < maxTailItems N := ntails_lt_maxTailItems_of_r_lt hb hr_lt htail₀
  have hmax_eq : max (maxTailItems N) 1 = maxTailItems N :=
    Nat.max_eq_left (maxTailItems_pos_of_bucketBits_pos hb_pos)
  have hr_idx_lt : gmRIdx b < globalMetaLen N := gmRIdx_lt hb_pos hb
  have hr_eq : 4 + (b + b + b) + 1 = gmRIdx b := by unfold gmRIdx; omega
  set b_win := gm₀ 0 * slabSize N
  set n_win := gm₀ 1
  set d_new := b_win + n_win
  have hd_new_cap : d_new < m_cap := by dsimp only [d_new, b_win, n_win]; omega
  set s₁ := (Memory.spec 0).clientState s
    (winGrowRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win)))
  set s₂ := (Memory.spec 0).clientState s₁
    (compAppendTailGMGenProg ((mkCompParams U V w N, metaBase), b))
  obtain ⟨hgg_step, hfr_gg, htd_gg, hdt_gg, hlm_gg, hgm_gg, hq_gg, hv_gg⟩ :=
    compPushBackGrowGM_step (m_items := d_new) henv hb_pos hb htail₀ hr_lt hSN_lt.le rfl
  set s₄ := (Memory.spec 0).clientState s₂
    (writeCompItemGenProg (((mkCompParams U V w N, itemBase), d_new), (q_val, v_val)))
  obtain ⟨hlm_item, hgm_item, htd_item, hdt_item, hq_item, hv_item⟩ :=
    writeCompItemGenProg_effect henv.pos_w henv.meta_le_item (Nat.lt_succ_self d_new)
      hq_lt hv_lt s₂
  have hgm4 : compGmAt metaBase U w N s₄.mem = gmAppendTail N gm₀ b := hgm_item.trans hgm_gg
  have hpres_gm := gmAppendTail_preserves_nonTail gm₀ hb hr_lt ht_cap
  have hrun : ProgRun s (compPushBackTailWriteGenProg d) s₄ (gm₀ (gmRIdx b) + 1) := by
    dsimp only [d, compPushBackTailWriteGenProg, compPushBackWriteReadProg]
    rw [hr_eq]
    have hlast : ProgRun s₄ (readCompGMGenProg ((mkCompParams U V w N, metaBase), gmRIdx b))
        s₄ (gm₀ (gmRIdx b) + 1) :=
      ⟨clientState_readCompGMGenProg _ s₄,
       (clientResult_readCompGMGenProg hr_idx_lt s₄).trans (by rw [hgm4, hpres_gm.2.2.1])⟩
    exact (compPushBackReadWin_step henv.compMetaEnv).toProgRun.bind <|
      hgg_step.toProgRun.bind <| (ProgRun.unit s₂ _).bind hlast
  have hs'_eq : s' = s₄ := hrun.state_eq
  have hframe : CompOpFrame metaBase itemBase U V w N m_cap s s' :=
    hs'_eq.symm ▸ (hfr_gg.trans (compOpFrame_writeCompItem henv.pos_w hd_new_cap s₂))
  obtain ⟨hr_fa, _, _, hq_fa, hv_fa, hl_fa, hgm_fa⟩ :=
    appendTailItemProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hwg hb_pos hb s_fix
      (tailBijection_of_gm_eq hcpl.gm_eq.symm htail₀) (hcpl.gm_eq.symm ▸ hr_lt)
  have hr_fa' : (Memory.spec 0).clientResult s_fix
      (appendTailItemProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b)) = n_win :=
    hr_fa.trans (congrFun hcpl.gm_eq.symm 1)
  obtain ⟨hg_f, hl_f, hq_f, hv_f⟩ := writeQuotValProg_effect hwg (by omega : N - 1 - n_win < N)
    hq_lt hv_lt ((Memory.spec 0).clientState s_fix
      (appendTailItemProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b)))
  have hs_fix'_eq : s_fix' = (Memory.spec 0).clientState
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s_fix
          (appendTailItemProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) (0, b)))
        (writeQuotProg U (ghostW w) N (epochHashSpace U (ghostW w) N)
          ((0, N - 1 - n_win), q_val)))
      (writeValProg U V (ghostW w) N (epochHashSpace U (ghostW w) N)
        ((0, N - 1 - n_win), v_val)) := by
    dsimp only [s_fix', pushBackTailWriteProg, pushBackTailWriteGenProg]
    simp only [appendTailItemGenProg_mk, p_nMaxSubOne_mk, writeQuotGenProg_mk,
      writeValGenProg_mk, readGMGenProg_mk]
    rw [StateTransitionSpec.clientState_bind, hr_fa',
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      clientState_readGMProg]
  have hwin0 : WindowInv (maxTailItems N) b_win n_win
      (compTDAt metaBase U w N s.mem) (compDTAt metaBase U w N s.mem) := by
    simpa only [FixedCoupled, hb0, ↓reduceIte] using hcpl.win_inv
  have hwspec := winGrowRight_spec hwin0 (by omega : n_win + 1 ≤ maxTailItems N)
    (fun i => hmax_eq ▸ hcpl.td_lt i) (fun i => hmax_eq ▸ hcpl.dt_lt i)
  have hp_grow := physByBase_winGrowRight (N := N) (b := b_win) (n := n_win)
    (td := compTDAt metaBase U w N s.mem) (dt := compDTAt metaBase U w N s.mem) hb_pos (by omega)
  dsimp only [winGrowRight] at hwspec hp_grow htd_gg hdt_gg
  set dt_new := Function.update (compDTAt metaBase U w N s.mem)
    ((b_win + n_win) % maxTailItems N) n_win
  have htd4' : compTDAt metaBase U w N s₄.mem =
      Function.update (compTDAt metaBase U w N s.mem) n_win ((b_win + n_win) % maxTailItems N) :=
    htd_item.trans htd_gg
  have hdt4' : compDTAt metaBase U w N s₄.mem = dt_new := hdt_item.trans hdt_gg
  refine ⟨hrun.result_eq, hframe, ?_⟩
  rw [hs'_eq, hs_fix'_eq]
  unfold FixedCoupled
  have hgm4_0 : compGmAt metaBase U w N s₄.mem 0 = gm₀ 0 := by rw [hgm4, hpres_gm.1]
  have hgm4_1 : compGmAt metaBase U w N s₄.mem 1 = n_win + 1 := by rw [hgm4, hpres_gm.2.1]
  have htot4 : epochTotalSlots N (compGmAt metaBase U w N s₄.mem) = b_win + n_win + 1 := by
    unfold epochTotalSlots; rw [ite_eq_right hb0, hgm4_0, hgm4_1]; dsimp only [b_win]; omega
  have hne_g : ∀ idx < b_win + n_win, physByBase N b_win dt_new idx ≠ N - 1 - n_win := by
    intro idx hlt0
    rw [hp_grow.2 idx hlt0]
    rcases (physByBase_range_and_inj hb_pos (by omega : b_win + n_win ≤ N)
        (by omega : n_win ≤ maxTailItems N) hwin0).1 idx hlt0 with
      ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  -- Each field gains one entry. Old slots retain their physical addresses, and the
  -- appended slot maps to the first unused tail address.
  have append_field {compact fixed : ℕ → ℕ} (value : ℕ) {idx : ℕ} (hidx : idx < d_new + 1)
      (hfield : ∀ i < d_new, compact i = fixed (physByBase N b_win dt_new i)) :
      Function.update compact d_new value idx =
        Function.update fixed (N - 1 - n_win) value (physByBase N b_win dt_new idx) := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with h | rfl
    · rw [Function.update_of_ne h.ne, Function.update_of_ne (hne_g idx h), hfield idx h]
    · rw [hp_grow.1, Function.update_self, Function.update_self]
  have htot0 : epochTotalSlots N (compGmAt metaBase U w N s.mem) = d_new := ite_eq_right hb0
  refine ⟨hgm4.trans ((congrArg (fun g => gmAppendTail N g b) hcpl.gm_eq).trans
      (hg_f.trans hgm_fa).symm),
    (hlm_item.trans hlm_gg).trans (hcpl.lm_eq.trans (hl_f.trans hl_fa).symm),
    by simp only [hb0, ↓reduceIte, hgm4_0, hgm4_1, htd4', hdt4']; exact hwspec.1,
    fun i => by rw [htd4', hmax_eq]; exact hwspec.2.1 i,
    fun i => by rw [hdt4', hmax_eq]; exact hwspec.2.2 i,
    fun idx hidx => ?_,
    fun idx hidx => ?_⟩
  · rw [htot4] at hidx ⊢
    rw [hgm4_0, hdt4', hq_item, hq_f, hq_fa]
    exact append_field q_val hidx fun i hi => by
      rw [compQuotAt_of_lt s₂.mem (by omega) hi, hq_gg, hp_grow.2 i hi]
      simpa only [htot0] using hcpl.quot_eq i (htot0 ▸ hi)
  · rw [htot4] at hidx ⊢
    rw [hgm4_0, hdt4', hv_item, hv_f, hv_fa]
    exact append_field v_val hidx fun i hi => by
      rw [compValAt_of_lt s₂.mem (by omega) hi, hv_gg, hp_grow.2 i hi]
      simpa only [htot0] using hcpl.val_eq i (htot0 ▸ hi)

private def CompPushBackReadWinPre (w : ℕ) : CompParams × ℕ → Memory.State → Prop
  | (cp, metaBase), s =>
    ∃ U V N,
      0 < w ∧ 0 < N ∧ N ≤ U ∧ U < 2 ^ w ∧ V ≤ 2 ^ w ∧
      cp = mkCompParams U V w N ∧
      metaBase + offCompItems U w N ≤ s.frontier ∧
      0 < bucketBits N ∧
      compGmAt metaBase U w N s.mem 0 * slabSize N ≤ N

private theorem realizesBounded_compPushBackReadWin :
    RealizesBounded .exact compPushBackReadWinProg
      (WordEncoding.encode (α := CompParams × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      CompPushBackReadWinPre (fun _ _ => 0) := by
  have hrgm := realizesBounded_readCompGMGen
  realize
  all_goals (
    rcases d with ⟨cp, metaBase⟩
    obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr, _hb_pos, hb_le⟩ := h
    have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
    have h1_lt : 1 < globalMetaLen N := by unfold globalMetaLen; omega
    have hfit_meta : Fits w (metaBase + offCompItems U w N) := lt_of_le_of_lt hfr hmem.frontier_fits
    try simp only [cpSlabSize_mk,
      clientState_readCompGMGenProg] at *
    try rw [clientResult_readCompGMGenProg h0_lt] at *)
  all_goals try exact ⟨⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, by simp only [cpN_mk]; omega⟩
  all_goals try exact fits_const_of_offCompItems hfit_meta (by omega)
  exact lt_of_le_of_lt (by omega) hU

private def CompPushBackGrowGMPre (w : ℕ) :
    ((CompParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((cp, metaBase), b), (b_win, n_tails)), s =>
    ∃ U V N m_cap itemBase,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      b < numBuckets N ∧
      b_win + n_tails ≤ N ∧
      n_tails < maxTailItems N ∧
      b_win + compGmAt metaBase U w N s.mem 1 ≤ N ∧
      TailBijection N (compGmAt metaBase U w N s.mem)
        (fun b' => compGmAt metaBase U w N s.mem (gmRIdx b'))
        (compGmAt metaBase U w N s.mem 1) ∧
      compGmAt metaBase U w N s.mem (gmRIdx b) < tailCapPerBucket N

private theorem realizesBounded_compPushBackGrowGM :
    RealizesBounded .exact compPushBackGrowGMProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      CompPushBackGrowGMPre (fun _ _ => 0) := by
  have hwgr := realizesBounded_winGrowRightGen
  have happ := realizesBounded_compAppendTailGMGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨cp, metaBase⟩, b⟩, ⟨b_win, n_tails⟩⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, itemBase, rfl, henv, hb_pos, hb, hb_N, ht_cap, hbn_N,
      htail, hr_lt⟩ := h)
  · exact ⟨henv.compMetaEnv, ht_cap, by simp only [cpN_mk]; exact hb_N⟩
  · obtain ⟨hf_w1, _, _, _, hgm_w1, _, _, _⟩ :=
      winGrowRightGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
        (w := w) (N := N) (m_items := m_cap) (b_win := b_win) (n_win := n_tails)
        henv.pos_w henv.meta_le_item ht_cap s
    exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      by rw [hf_w1]; exact henv.meta_le_frontier, hb_pos, hb,
      tailBijection_of_gm_eq hgm_w1 htail, by rw [hgm_w1]; exact hr_lt⟩
  · obtain ⟨_, _, _, _, hgm_w1, _, _, _⟩ :=
      winGrowRightGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
        (w := w) (N := N) (m_items := m_cap) (b_win := b_win) (n_win := n_tails)
        henv.pos_w henv.meta_le_item ht_cap s
    obtain ⟨hres_app, _, _⟩ :=
      compAppendTailGMGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U)
        (V := V) (w := w) (N := N) (m_items := m_cap) (b := b)
        henv.pos_w henv.meta_le_item hb_pos hb _
        (tailBijection_of_gm_eq hgm_w1 htail) (by rw [hgm_w1]; exact hr_lt)
    rw [hres_app, hgm_w1]
    exact lt_of_le_of_lt (by have := henv.le_U; omega) henv.lt_pow_U

private def CompPushBackWriteReadPre (w : ℕ) :
    (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((((cp, (metaBase, itemBase)), b), d_new), _qv), s =>
    ∃ U V N m_cap,
      cp = mkCompParams U V w N ∧
      CompEpochEnv U V w N metaBase itemBase m_cap s ∧
      0 < bucketBits N ∧
      b < numBuckets N ∧
      d_new < m_cap

private theorem realizesBounded_compPushBackWriteRead :
    RealizesBounded .exact compPushBackWriteReadProg
      (WordEncoding.encode (α := (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      CompPushBackWriteReadPre (fun _ _ => 0) := by
  have hwit := realizesBounded_writeCompItemGen
  have hrgm := realizesBounded_readCompGMGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, d_new⟩, ⟨q_val, v_val⟩⟩
    dsimp only at *
    obtain ⟨U, V, N, m_cap, rfl, henv, hb_pos, hb, hd_cap⟩ := h
    have hr_idx_lt : gmRIdx b < globalMetaLen N := gmRIdx_lt hb_pos hb
    have hfit_meta : Fits w (metaBase + offCompItems U w N) :=
      lt_of_le_of_lt henv.meta_le_frontier hmem.frontier_fits)
  · exact ⟨m_cap, henv.compItemEnv, hd_cap⟩
  all_goals try {
    change Fits w _
    refine fits_of_le_globalMetaLen_comp hb_pos henv.pos_w henv.le_U henv.lt_pow_U ?_
    unfold gmRIdx at hr_idx_lt; omega
  }
  · refine ⟨(henv.of_mem_eq ?_).compMetaEnv,
      by simp only [cpN_mk]; unfold gmRIdx at hr_idx_lt; omega⟩
    dsimp only [writeCompItemGenProg]
    rw [StateTransitionSpec.clientState_bind, clientState_writeCompValGenProg,
      clientState_writeCompQuotGenProg]

private theorem compPushBackTailWrite_stages {metaBase itemBase U V w N m_cap b : ℕ}
    {s : Memory.State}
    (henv : CompEpochEnv U V w N metaBase itemBase m_cap s)
    (hb_pos : 0 < bucketBits N)
    (hslot : SlotStoreInv N (compGmAt metaBase U w N s.mem))
    (hb : b < numBuckets N)
    (htot : totalSlots N (compGmAt metaBase U w N s.mem) < N)
    (hm_cap : totalSlots N (compGmAt metaBase U w N s.mem) + 1 ≤ m_cap) :
    let b_win := compGmAt metaBase U w N s.mem 0 * slabSize N
    let n_win := compGmAt metaBase U w N s.mem 1
    let s₁ := (Memory.spec 0).clientState s
      (winGrowRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n_win)))
    let s₂ := (Memory.spec 0).clientState s₁
      (compAppendTailGMGenProg ((mkCompParams U V w N, metaBase), b))
    b_win + n_win < N ∧ b_win + n_win < m_cap ∧
    StepSpec w 0 s (compPushBackReadWinProg (mkCompParams U V w N, metaBase)) s (b_win, n_win) ∧
    StepSpec w 0 s
      (compPushBackGrowGMProg (((mkCompParams U V w N, metaBase), b), (b_win, n_win)))
      s₂ (b_win + n_win) ∧
    CompOpFrame metaBase itemBase U V w N m_cap s s₂ := by
  have htot_eq : totalSlots N (compGmAt metaBase U w N s.mem) =
      compGmAt metaBase U w N s.mem 0 * slabSize N + compGmAt metaBase U w N s.mem 1 :=
    ite_eq_right hb_pos.ne'
  rw [htot_eq] at htot hm_cap
  obtain ⟨hgg_step, hfr_gg, _, _, _, _, _, _⟩ :=
    compPushBackGrowGM_step (m_items := m_cap) henv hb_pos hb (hslot.multi_tail hb_pos)
      (hslot.multi_r_bounds hb_pos b hb).1 htot.le rfl
  exact ⟨htot, by omega, compPushBackReadWin_step henv.compMetaEnv, hgg_step, hfr_gg⟩

theorem realizesBounded_compPushBackTailWriteGen :
    RealizesBounded .exact compPushBackTailWriteGenProg
      (WordEncoding.encode (α := (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      CompPushBackTailWritePre (fun _ _ => 0) := by
  have hrw := realizesBounded_compPushBackReadWin
  have hgg := realizesBounded_compPushBackGrowGM
  have hwr := realizesBounded_compPushBackWriteRead
  realize
  · rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, q_val⟩, v_val⟩
    obtain ⟨U, V, N, m_cap, _, rfl, henv, hb_pos, _, hslot, hb, htot, hm_cap, _, _⟩ := h
    obtain ⟨hSN, _, _, _, _⟩ := compPushBackTailWrite_stages henv hb_pos hslot hb htot hm_cap
    exact ⟨U, V, N, henv.pos_w, henv.pos_N, henv.le_U, henv.lt_pow_U, henv.le_pow_V, rfl,
      henv.meta_le_frontier, hb_pos, Nat.le_of_add_right_le hSN.le⟩
  · rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, q_val⟩, v_val⟩
    obtain ⟨U, V, N, m_cap, _, rfl, henv, hb_pos, _, hslot, hb, htot, hm_cap, _, _⟩ := h
    obtain ⟨hSN, _, hrw_step, _, _⟩ := compPushBackTailWrite_stages henv hb_pos hslot hb htot hm_cap
    have htail₀ := hslot.multi_tail hb_pos
    have hr_lt := (hslot.multi_r_bounds hb_pos b hb).1
    rw [hrw_step.state_eq, hrw_step.result_eq]
    dsimp only at *
    exact ⟨U, V, N, m_cap, itemBase, rfl, henv, hb_pos, hb, hSN.le,
      ntails_lt_maxTailItems_of_r_lt hb hr_lt htail₀, hSN.le, htail₀, hr_lt⟩
  · rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, q_val⟩, v_val⟩
    obtain ⟨U, V, N, m_cap, _, rfl, henv, hb_pos, _, hslot, hb, htot, hm_cap, _, _⟩ := h
    obtain ⟨_, hcap, hrw_step, hgg_step, hfr_gg⟩ :=
      compPushBackTailWrite_stages henv hb_pos hslot hb htot hm_cap
    rw [hrw_step.state_eq, hrw_step.result_eq, hgg_step.state_eq, hgg_step.result_eq]
    dsimp only at *
    exact ⟨U, V, N, m_cap, rfl, henv.of_mem_eq hfr_gg.frontier_eq.symm.le, hb_pos, hb, hcap⟩

theorem validProg_compPushBackTailWriteGen {w : ℕ}
    {d : (((CompParams × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (h : CompPushBackTailWritePre w d s) :
    ValidProg w 0 s (compPushBackTailWriteGenProg d) := by
  rcases d with ⟨⟨⟨⟨cp, ⟨metaBase, itemBase⟩⟩, b⟩, q_val⟩, v_val⟩
  obtain ⟨U, V, N, m_cap, _, rfl, henv, hb_pos, _, hslot, hb, htot, hm_cap, _, _⟩ := h
  obtain ⟨_, hcap, hrw_step, hgg_step, hfr_gg⟩ :=
    compPushBackTailWrite_stages henv hb_pos hslot hb htot hm_cap
  have hr_eq : 4 + (b + b + b) + 1 = gmRIdx b := by unfold gmRIdx; omega
  have henv2 := henv.of_mem_eq hfr_gg.frontier_eq.symm.le
  dsimp only [compPushBackTailWriteGenProg]
  refine validProg_bind hrw_step.valid ?_
  rw [hrw_step.state_eq, hrw_step.result_eq]
  refine validProg_bind hgg_step.valid ?_
  rw [hgg_step.state_eq, hgg_step.result_eq]
  dsimp only [compPushBackWriteReadProg]
  rw [hr_eq]
  refine validProg_bind_unit
    (validProg_writeCompItemGen ⟨m_cap, henv2.compItemEnv, hcap⟩) fun s3 hs3 => ?_
  exact validProg_readCompGMGen
    ⟨(henv2.of_mem_eq (by rw [hs3, clientState_writeCompItemGenProg])).compMetaEnv,
      gmRIdx_lt hb_pos hb⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
