/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctStepSpec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.TailSlabOps.Frame

/-!
# Internal `WindowCoupled` Bijection, Frame, Dense Item, and Slab-Loop Helpers

Shared `CompOpFrame` constructors, compacted-layout `ProgRun`/`StepSpec` step lemmas
(`progRun_readCompQuot`, `progRun_readCompVal`, `stepSpec_readCompGM`, `stepSpec_readCompTD`,
`stepSpec_denseOfCirc`), `TailBijection` / `SlabBijection` / `SlotStoreInv` congruence helpers,
`WindowCoupled` circular-window write/copy/shrink lemmas (`windowCoupled_copyCompItem_step`),
`writeCompItemGenProg`, generic `K`-step slab-loop simulation (`iterate_compSlabStep_spec`), and
post-update `GlobalMeta` coupling (`windowCoupled_of_gm_update`, `fixedCoupled_of_gm_update`,
`fixedCoupled_singleBucket_writeGM`) shared by `TailSlabOps` submodules.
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

theorem progRun_readCompQuot {itemBase U V w N m d : ℕ} (hd : d < m) (s : Memory.State) :
    ProgRun s (readCompQuotGenProg ((mkCompParams U V w N, itemBase), d))
      s (compQuotAt itemBase U V w N m s.mem d) :=
  ⟨clientState_readCompQuotGenProg _ s, clientResult_readCompQuotGenProg hd s⟩

theorem progRun_readCompVal {itemBase U V w N m d : ℕ} (hd : d < m) (s : Memory.State) :
    ProgRun s (readCompValGenProg ((mkCompParams U V w N, itemBase), d))
      s (compValAt itemBase U V w N m s.mem d) :=
  ⟨clientState_readCompValGenProg _ s, clientResult_readCompValGenProg hd s⟩

theorem stepSpec_readCompGM {metaBase U V w N idx : ℕ} {s : Memory.State}
    (hmeta : CompMetaEnv w (mkCompParams U V w N) metaBase s) (hidx : idx < globalMetaLen N) :
    StepSpec w 0 s (readCompGMGenProg ((mkCompParams U V w N, metaBase), idx))
      s (compGmAt metaBase U w N s.mem idx) :=
  ⟨clientState_readCompGMGenProg _ s, clientResult_readCompGMGenProg hidx s,
   validProg_readCompGMGen ⟨hmeta, by simpa only [cpN_mk] using hidx⟩⟩

theorem stepSpec_readCompTD {metaBase U V w N t : ℕ} {s : Memory.State}
    (hmeta : CompMetaEnv w (mkCompParams U V w N) metaBase s) (ht : t < maxTailItems N) :
    StepSpec w 0 s (readCompTDGenProg ((mkCompParams U V w N, metaBase), t))
      s (compTDAt metaBase U w N s.mem t) :=
  ⟨clientState_readCompTDGenProg _ s, clientResult_readCompTDGenProg ht s,
   validProg_readCompTDGen ⟨hmeta, by simpa only [cpMaxTail_mk] using ht⟩⟩

theorem stepSpec_denseOfCirc {U V w N b_win c : ℕ} {s : Memory.State}
    (hc : 0 < maxTailItems N → c < maxTailItems N) :
    StepSpec w 0 s (denseOfCircGenProg (mkCompParams U V w N, (b_win, c)))
      s (denseOfCirc (maxTailItems N) b_win c) :=
  ⟨clientState_denseOfCircGenProg _ s, clientResult_denseOfCircGenProg hc s,
   validProg_denseOfCircGen _ _⟩

theorem CompOpFrame.of_gmFrame {metaBase itemBase U V w N m_items m_cap : ℕ}
    {s s' : Memory.State} (h : CompGmFrame metaBase itemBase U V w N m_items s s') :
    CompOpFrame metaBase itemBase U V w N m_cap s s' := by
  have h0 : offCompLM U w N ≤ offCompGM U w N := Nat.le_add_right _ _
  have h1 : offTailToDense U w N ≤ offDenseToTail U w N := Nat.le_add_right _ _
  have h2 : offDenseToTail U w N ≤ offCompItems U w N := Nat.le_add_right _ _
  exact ⟨h.frontier_eq, fun a hm _ => h.outside_eq a (by omega)⟩

theorem tailBijection_of_gm_eq {N : ℕ} {gm₁ gm₂ : ℕ → ℕ} (h : gm₁ = gm₂)
    (htail : TailBijection N gm₂ (fun b' => gm₂ (gmRIdx b')) (gm₂ 1)) :
    TailBijection N gm₁ (fun b' => gm₁ (gmRIdx b')) (gm₁ 1) := h ▸ htail

theorem slabBijection_of_gm_eq {N : ℕ} {gm₁ gm₂ : ℕ → ℕ} (h : gm₁ = gm₂)
    (hslab : SlabBijection N gm₂ (fun b' => gm₂ (gmQIdx b')) (gm₂ 0)) :
    SlabBijection N gm₁ (fun b' => gm₁ (gmQIdx b')) (gm₁ 0) := h ▸ hslab

theorem slotStoreInv_of_gm_eq {N : ℕ} {gm₁ gm₂ : ℕ → ℕ} (h : gm₁ = gm₂)
    (hs : SlotStoreInv N gm₂) :
    SlotStoreInv N gm₁ := h ▸ hs

/-- Write `(q_val, v_val)` to dense compacted item slot `dst` at `itemBase`. -/
@[expose] def writeCompItemGenProg : ((CompParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | (((cp, itemBase), dst), (q_val, v_val)) => do
    writeCompQuotGenProg (((cp, itemBase), dst), q_val)
    writeCompValGenProg (((cp, itemBase), dst), v_val)

theorem clientState_writeCompItemGenProg (itemBase U V w N d q v : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (writeCompItemGenProg (((mkCompParams U V w N, itemBase), d), (q, v))) =
      { s with
        mem := writeCompVal itemBase U V w N (writeCompQuot itemBase U V w N s.mem d q) d v } := by
  rw [writeCompItemGenProg, StateTransitionSpec.clientState_bind, clientState_writeCompValGenProg,
    clientState_writeCompQuotGenProg]

theorem compOpFrame_writeCompItem {metaBase itemBase U V w N m_cap d q v : ℕ}
    (hw : 0 < w) (hd : d < m_cap) (s : Memory.State) :
    CompOpFrame metaBase itemBase U V w N m_cap s
      ((Memory.spec 0).clientState s
        (writeCompItemGenProg (((mkCompParams U V w N, itemBase), d), (q, v)))) := by
  rw [clientState_writeCompItemGenProg]
  exact ⟨rfl, fun a _ hi =>
    (writeCompVal_outside hw hd _ hi).trans (writeCompQuot_outside hw hd s.mem hi)⟩

theorem compOpFrame_copyCompItem {metaBase itemBase U V w N m_cap src dst : ℕ}
    (hw : 0 < w) (hsrc : src < m_cap) (hdst : dst < m_cap) (s : Memory.State) :
    CompOpFrame metaBase itemBase U V w N m_cap s
      ((Memory.spec 0).clientState s
        (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (src, dst)))) := by
  rw [clientState_copyCompItemGenProg hsrc]
  exact ⟨rfl, fun a _ hi =>
    (writeCompVal_outside hw hdst _ hi).trans (writeCompQuot_outside hw hdst s.mem hi)⟩

theorem compOpFrame_tailWindow {metaBase itemBase U V w N m_cap : ℕ} {s s' : Memory.State}
    (hfr : s'.frontier = s.frontier)
    (hout : ∀ a, ¬(metaBase + offTailToDense U w N ≤ a ∧ a < metaBase + offCompItems U w N) →
      s'.mem a = s.mem a) :
    CompOpFrame metaBase itemBase U V w N m_cap s s' := by
  have h0 : offCompLM U w N ≤ offCompGM U w N := Nat.le_add_right _ _
  have h1 : offCompGM U w N ≤ offTailToDense U w N := Nat.le_add_right _ _
  exact ⟨hfr, fun a hm _ => hout a (by omega)⟩

theorem writeCompItem_meta_frame {metaBase itemBase U V w N d q v : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (mem : ℕ → ℕ) :
    let mem' := writeCompVal itemBase U V w N (writeCompQuot itemBase U V w N mem d q) d v
    compLmAt metaBase U w N mem' = compLmAt metaBase U w N mem ∧
    compGmAt metaBase U w N mem' = compGmAt metaBase U w N mem ∧
    compTDAt metaBase U w N mem' = compTDAt metaBase U w N mem ∧
    compDTAt metaBase U w N mem' = compDTAt metaBase U w N mem := by
  obtain ⟨hlq, hgq, htq, hdq⟩ := writeCompQuot_meta_frame (U := U) (V := V) (N := N) (q := q)
    hw hitem mem
  obtain ⟨hlv, hgv, htv, hdv⟩ := writeCompVal_meta_frame (U := U) (V := V) (N := N) (v := v)
    hw hitem (writeCompQuot itemBase U V w N mem d q)
  exact ⟨hlv.trans hlq, hgv.trans hgq, htv.trans htq, hdv.trans hdq⟩

private theorem writeCompItem_fields {itemBase U V w N m_items d q v : ℕ}
    (hw : 0 < w) (hd : d < m_items)
    (hq : q < 2 ^ quotientBits U N) (hv : v < 2 ^ valBits V) (mem : ℕ → ℕ) :
    let mem' := writeCompVal itemBase U V w N (writeCompQuot itemBase U V w N mem d q) d v
    compQuotAt itemBase U V w N m_items mem' =
      Function.update (compQuotAt itemBase U V w N m_items mem) d q ∧
    compValAt itemBase U V w N m_items mem' =
      Function.update (compValAt itemBase U V w N m_items mem) d v := by
  constructor
  · funext i
    rw [compQuotAt_writeCompVal hw]
    rcases eq_or_ne i d with rfl | h
    · rw [compQuotAt_writeCompQuot_self mem hd hq, Function.update_self]
    · rw [compQuotAt_writeCompQuot_of_ne hw mem h, Function.update_of_ne h]
  · funext i
    rcases eq_or_ne i d with rfl | h
    · rw [compValAt_writeCompVal_self _ hd hv, Function.update_self]
    · rw [compValAt_writeCompVal_of_ne hw _ h, compValAt_writeCompQuot hw, Function.update_of_ne h]

theorem writeCompItemGenProg_effect {metaBase itemBase U V w N m_items d q v : ℕ}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase) (hd : d < m_items)
    (hq : q < 2 ^ quotientBits U N) (hv : v < 2 ^ valBits V) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s
      (writeCompItemGenProg (((mkCompParams U V w N, itemBase), d), (q, v)))
    compLmAt metaBase U w N s'.mem = compLmAt metaBase U w N s.mem ∧
    compGmAt metaBase U w N s'.mem = compGmAt metaBase U w N s.mem ∧
    compTDAt metaBase U w N s'.mem = compTDAt metaBase U w N s.mem ∧
    compDTAt metaBase U w N s'.mem = compDTAt metaBase U w N s.mem ∧
    compQuotAt itemBase U V w N m_items s'.mem =
      Function.update (compQuotAt itemBase U V w N m_items s.mem) d q ∧
    compValAt itemBase U V w N m_items s'.mem =
      Function.update (compValAt itemBase U V w N m_items s.mem) d v := by
  dsimp only
  rw [clientState_writeCompItemGenProg]
  obtain ⟨hl, hg, ht, hdt⟩ := writeCompItem_meta_frame (U := U) (V := V) (N := N)
    (d := d) (q := q) (v := v) hw hitem s.mem
  exact ⟨hl, hg, ht, hdt, writeCompItem_fields hw hd hq hv s.mem⟩

theorem copyCompItem_meta_frame {metaBase itemBase U V w N : ℕ}
    (hw : 0 < w) (h_order : metaBase + offCompItems U w N ≤ itemBase)
    (src dst : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (src, dst)))
    s'.frontier = s.frontier ∧
    compLmAt metaBase U w N s'.mem = compLmAt metaBase U w N s.mem ∧
    compGmAt metaBase U w N s'.mem = compGmAt metaBase U w N s.mem ∧
    compTDAt metaBase U w N s'.mem = compTDAt metaBase U w N s.mem ∧
    compDTAt metaBase U w N s'.mem = compDTAt metaBase U w N s.mem := by
  intro s'
  dsimp only [s']
  rw [clientState_copyCompItemGenProg (Nat.lt_succ_self src)]
  exact ⟨rfl, writeCompItem_meta_frame hw h_order s.mem⟩

private theorem copyCompItem_fields {itemBase U V w N m src dst : ℕ}
    (hw : 0 < w) (hsrc : src < m) (hdst : dst < m) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (src, dst)))
    let quot := compQuotAt itemBase U V w N m s.mem
    let val := compValAt itemBase U V w N m s.mem
    compQuotAt itemBase U V w N m s'.mem = Function.update quot dst (quot src) ∧
    compValAt itemBase U V w N m s'.mem = Function.update val dst (val src) := by
  dsimp only
  rw [clientState_copyCompItemGenProg hsrc]
  exact writeCompItem_fields hw hdst (compQuotAt_lt _ _ _ _ _ _ _ _)
    (compValAt_lt _ _ _ _ _ _ _ _) s.mem

theorem writeQuotValProg_effect {U V w N g q v : ℕ}
    (hw : 0 < ghostW w) (hg : g < N)
    (hq : q < 2 ^ quotientBits U N) (hv : v < 2 ^ valBits V) (s_fix : Memory.State) :
    let s_fix' := (Memory.spec 0).clientState
      ((Memory.spec 0).clientState s_fix
        (writeQuotProg U (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, g), q)))
      (writeValProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, g), v))
    gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem ∧
    lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem ∧
    quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      Function.update (quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) g q ∧
    valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      Function.update (valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) g v := by
  intro s_fix'
  obtain ⟨_, _, hq_a, hv_a, hl_a, hg_a⟩ :=
    writeQuotProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hw hg hq s_fix
  obtain ⟨_, _, hq_b, hv_b, hl_b, hg_b⟩ :=
    writeValProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hw hg hv _
  exact ⟨hg_b.trans hg_a, hl_b.trans hl_a, hq_b.trans hq_a,
    hv_b.trans (congrArg (fun f => Function.update f _ _) hv_a)⟩

theorem maxTailItems_pos_of_bucketBits_pos {N : ℕ} (hb_pos : 0 < bucketBits N) :
    0 < maxTailItems N := by
  have hK : 0 < slabSize N := slabSize_pos N
  unfold maxTailItems tailCapPerBucket
  rw [ite_eq_right hb_pos.ne']
  exact Nat.mul_pos (numBuckets_pos N) (by omega)

theorem physByBase_slab {N b_win : ℕ} (dt : ℕ → ℕ) {g : ℕ} (hg : g < b_win) :
    physByBase N b_win dt g = g := by
  unfold physByBase; split_ifs <;> rfl

theorem physByBase_tail_denseOfCirc {N b_win n_win : ℕ} {td dt : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hw : WindowInv (maxTailItems N) b_win n_win td dt)
    {t : ℕ} (ht : t < n_win) :
    let d := denseOfCirc (maxTailItems N) b_win (td t)
    b_win ≤ d ∧ d < b_win + n_win ∧ physByBase N b_win dt d = N - 1 - t := by
  intro d
  refine ⟨denseOfCirc_ge (maxTailItems N) b_win (td t), hw.dense_lt t ht, ?_⟩
  unfold physByBase
  rw [ite_eq_right hb_pos.ne', ite_eq_right (Nat.not_lt.mpr (denseOfCirc_ge _ _ _)),
    denseOfCirc_mod (hw.td_lt t ht), hw.dt_td t ht]

theorem physByBase_range_and_inj {N b_win n_win : ℕ} {td dt : ℕ → ℕ}
    (hb_pos : 0 < bucketBits N) (hbn : b_win + n_win ≤ N) (hM : n_win ≤ maxTailItems N)
    (hw : WindowInv (maxTailItems N) b_win n_win td dt) :
    (∀ d < b_win + n_win,
      (d < b_win ∧ physByBase N b_win dt d = d) ∨
      (b_win ≤ d ∧ N - n_win ≤ physByBase N b_win dt d ∧ physByBase N b_win dt d < N)) ∧
    (∀ d₁ < b_win + n_win, ∀ d₂ < b_win + n_win,
      physByBase N b_win dt d₁ = physByBase N b_win dt d₂ → d₁ = d₂) := by
  have hb0 : bucketBits N ≠ 0 := hb_pos.ne'
  have hrng : ∀ d < b_win + n_win,
      (d < b_win ∧ physByBase N b_win dt d = d) ∨
      (b_win ≤ d ∧ N - n_win ≤ physByBase N b_win dt d ∧ physByBase N b_win dt d < N) := by
    intro d hd
    by_cases hlt : d < b_win
    · exact Or.inl ⟨hlt, physByBase_slab dt hlt⟩
    · obtain ⟨ht_lt, _⟩ := hw.owner_valid d (by omega) hd
      unfold physByBase
      rw [ite_eq_right hb0, ite_eq_right hlt]
      exact Or.inr ⟨by omega, by omega, by omega⟩
  refine ⟨hrng, fun d₁ hd₁ d₂ hd₂ heq => ?_⟩
  rcases hrng d₁ hd₁ with ⟨h1, hp1⟩ | ⟨h1, hlo1, _⟩ <;>
    rcases hrng d₂ hd₂ with ⟨h2, hp2⟩ | ⟨h2, hlo2, _⟩ <;> try omega
  obtain ⟨ht1, htd1⟩ := hw.owner_valid d₁ h1 hd₁
  obtain ⟨ht2, htd2⟩ := hw.owner_valid d₂ h2 hd₂
  unfold physByBase at heq
  rw [ite_eq_right hb0, ite_eq_right (Nat.not_lt.mpr h1),
    ite_eq_right hb0, ite_eq_right (Nat.not_lt.mpr h2)] at heq
  have hdt_eq : dt (d₁ % maxTailItems N) = dt (d₂ % maxTailItems N) := by omega
  have hmod_eq : d₁ % maxTailItems N = d₂ % maxTailItems N :=
    htd1.symm.trans ((congrArg td hdt_eq).trans htd2)
  rw [← denseOfCirc_mod_self h1 (hd₁.trans_le (Nat.add_le_add_left hM b_win)),
    ← denseOfCirc_mod_self h2 (hd₂.trans_le (Nat.add_le_add_left hM b_win)), hmod_eq]

/-- Writing `(q, v)` to dense slot `d < b_win + n_win` in `s` preserves `WindowCoupled` against
updating `(quotAt, valAt)` at `g = physByBase N b_win dt d` in `s_fix`. -/
private theorem windowCoupled_write_at {metaBase itemBase U V w N b_win n_win d g q v : ℕ}
    {s_fix s_fix' s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hb_pos : 0 < bucketBits N) (hbn : b_win + n_win ≤ N) (hM : n_win ≤ maxTailItems N)
    (hcpl : WindowCoupled metaBase itemBase U V w N b_win n_win (b_win + n_win) s_fix s)
    (hd : d < b_win + n_win)
    (hg : physByBase N b_win (compDTAt metaBase U w N s.mem) d = g)
    (hq_lt : q < 2 ^ quotientBits U N) (hv_lt : v < 2 ^ valBits V)
    (hgm_fix : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem)
    (hlm_fix : lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem)
    (hq_fix : quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      Function.update (quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) g q)
    (hv_fix : valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      Function.update (valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) g v) :
    let s' : Memory.State :=
      { mem := writeCompVal itemBase U V w N (writeCompQuot itemBase U V w N s.mem d q) d v,
        frontier := s.frontier }
    WindowCoupled metaBase itemBase U V w N b_win n_win (b_win + n_win) s_fix' s' := by
  intro s'
  obtain ⟨hlm, hgm, htd_s, hdt_s⟩ := writeCompItem_meta_frame (V := V) (q := q) (v := v)
    hw hitem (d := d) s.mem
  have hinj := (physByBase_range_and_inj hb_pos hbn hM hcpl.win_inv).2
  obtain ⟨hquot, hval⟩ := writeCompItem_fields (itemBase := itemBase) hw hd hq_lt hv_lt s.mem
  have haddr i (hi : i < b_win + n_win) :
      physByBase N b_win (compDTAt metaBase U w N s.mem) i = g ↔ i = d :=
    ⟨fun hp => hinj i hi d hd (hp.trans hg.symm), fun h => h ▸ hg⟩
  refine ⟨hgm.trans (hcpl.gm_eq.trans hgm_fix.symm),
    hlm.trans (hcpl.lm_eq.trans hlm_fix.symm),
    htd_s.symm ▸ hdt_s.symm ▸ hcpl.win_inv,
    fun i => htd_s.symm ▸ hcpl.td_lt i,
    fun i => hdt_s.symm ▸ hcpl.dt_lt i,
    fun d' hd' => ?_,
    fun d' hd' => ?_⟩
  · simp only [s', hquot, hdt_s, hq_fix, Function.update_apply, haddr d' hd', hcpl.quot_eq d' hd']
  · simp only [s', hval, hdt_s, hv_fix, Function.update_apply, haddr d' hd', hcpl.val_eq d' hd']

/-- Lockstep dense item copy `src → dst` in `s` against `(writeQuotProg, writeValProg)` copying
`g_src → g_dst` in `s_fix`, bundling `CompOpFrame`, `WindowCoupled`, fixed-side field updates, and
compacted `TailToDense`/`DenseToTail` preservation. -/
theorem windowCoupled_copyCompItem_step {metaBase itemBase U V w N m_cap b_win n_win src dst
    g_src g_dst : ℕ} {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hb_pos : 0 < bucketBits N) (hbn : b_win + n_win ≤ N) (hM : n_win ≤ maxTailItems N)
    (hm_cap : b_win + n_win ≤ m_cap)
    (hcpl : WindowCoupled metaBase itemBase U V w N b_win n_win (b_win + n_win) s_fix s)
    (hsrc : src < b_win + n_win) (hdst : dst < b_win + n_win)
    (hg_src : physByBase N b_win (compDTAt metaBase U w N s.mem) src = g_src)
    (hg_dst : physByBase N b_win (compDTAt metaBase U w N s.mem) dst = g_dst) :
    let qA := quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
    let vA := valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem
    let s_fix' := (Memory.spec 0).clientState
      ((Memory.spec 0).clientState s_fix
        (writeQuotProg U (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, g_dst), qA g_src)))
      (writeValProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, g_dst), vA g_src))
    let s' := (Memory.spec 0).clientState s
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (src, dst)))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    WindowCoupled metaBase itemBase U V w N b_win n_win (b_win + n_win) s_fix' s' ∧
    gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem ∧
    lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem ∧
    quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      Function.update qA g_dst (qA g_src) ∧
    valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      Function.update vA g_dst (vA g_src) ∧
    compTDAt metaBase U w N s'.mem = compTDAt metaBase U w N s.mem ∧
    compDTAt metaBase U w N s'.mem = compDTAt metaBase U w N s.mem := by
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  have hg_dst_lt : g_dst < N := by
    rcases (physByBase_range_and_inj hb_pos hbn hM hcpl.win_inv).1 dst hdst with
      ⟨_, hp⟩ | ⟨_, _, hlt⟩ <;> omega
  obtain ⟨hg_f, hl_f, hq_f, hv_f⟩ := writeQuotValProg_effect hwg hg_dst_lt
    (quotAt_lt _ _ _ _ _ _ _) (valAt_lt _ _ _ _ _ _ _ _) s_fix
  obtain ⟨_, _, _, htd_eq, hdt_eq⟩ := copyCompItem_meta_frame hw hitem src dst s
  have hq_eq : compQuotAt itemBase U V w N (b_win + n_win) s.mem src =
      quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem g_src :=
    (hcpl.quot_eq src hsrc).trans (congrArg _ hg_src)
  have hv_eq : compValAt itemBase U V w N (b_win + n_win) s.mem src =
      valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem g_src :=
    (hcpl.val_eq src hsrc).trans (congrArg _ hg_src)
  refine ⟨compOpFrame_copyCompItem hw (lt_of_lt_of_le hsrc hm_cap) (lt_of_lt_of_le hdst hm_cap) s,
    ?_, hg_f, hl_f, hq_f, hv_f, htd_eq, hdt_eq⟩
  rw [clientState_copyCompItemGenProg hsrc]
  exact windowCoupled_write_at hw hitem hb_pos hbn hM hcpl hdst hg_dst
    (hq_eq.trans_lt (quotAt_lt _ _ _ _ _ _ _)) (hv_eq.trans_lt (valAt_lt _ _ _ _ _ _ _ _))
    hg_f hl_f (hq_eq.symm ▸ hq_f) (hv_eq.symm ▸ hv_f)

/-- Copying `(b_win + n') → d_last` followed by `winShrinkRight` transitions `WindowCoupled`
from `(b_win, n' + 1, b_win + n' + 1)` to `(b_win, n', b_win + n')` against the same `s_fix`. -/
theorem windowCoupled_shrinkRight {metaBase itemBase U V w N b_win n' : ℕ}
    {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hb_pos : 0 < bucketBits N) (hM : n' + 1 ≤ maxTailItems N)
    (hcpl : WindowCoupled metaBase itemBase U V w N b_win (n' + 1) (b_win + (n' + 1)) s_fix s) :
    let d_last := denseOfCirc (maxTailItems N) b_win (compTDAt metaBase U w N s.mem n')
    let s₁ := (Memory.spec 0).clientState s
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (b_win + n', d_last)))
    let s₂ := (Memory.spec 0).clientState s₁
      (winShrinkRightGenProg ((mkCompParams U V w N, metaBase), (b_win, n')))
    WindowCoupled metaBase itemBase U V w N b_win n' (b_win + n') s_fix s₂ := by
  intro d_last s₁ s₂
  set M := maxTailItems N
  have hmax_eq : max M 1 = M := Nat.max_eq_left (maxTailItems_pos_of_bucketBits_pos hb_pos)
  have hbn_lt : b_win + n' < b_win + (n' + 1) := by omega
  have hd_last_lt : d_last < b_win + (n' + 1) := hcpl.win_inv.dense_lt n' (Nat.lt_succ_self n')
  obtain ⟨hq1, hv1⟩ := copyCompItem_fields (itemBase := itemBase) (U := U)
    (V := V) (N := N) hw hbn_lt hd_last_lt s
  obtain ⟨_, hlm1, hgm1, htd1, hdt1⟩ := copyCompItem_meta_frame (U := U) (V := V) (N := N)
    hw hitem (b_win + n') d_last s
  have htd_b : ∀ i, compTDAt metaBase U w N s.mem i < M := fun i => hmax_eq ▸ hcpl.td_lt i
  have hdt_b : ∀ i, compDTAt metaBase U w N s.mem i < M := fun i => hmax_eq ▸ hcpl.dt_lt i
  obtain ⟨_, htd2, hdt2, hlm2, hgm2, hq2, hv2, _⟩ :=
    winShrinkRightGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := b_win + n') (b_win := b_win) (n_win := n')
      hw hitem (by omega) s₁ (by rw [hdt1]; exact hdt_b _) (by rw [htd1]; exact htd_b _)
  have hspec := winShrinkRight_spec hcpl.win_inv hM htd_b hdt_b
  have hp := physByBase_winShrinkRight hb_pos hcpl.win_inv hM
  dsimp only [winShrinkRight] at htd2 hdt2 hspec hp
  rw [htd1, hdt1] at htd2 hdt2
  have copy_field (f fixed : ℕ → ℕ)
      (heq : ∀ i < b_win + (n' + 1),
        f i = fixed (physByBase N b_win (compDTAt metaBase U w N s.mem) i))
      (d : ℕ) (hd : d < b_win + n') :
      Function.update f d_last (f (b_win + n')) d =
        fixed (physByBase N b_win (compDTAt metaBase U w N s₂.mem) d) := by
    rw [hdt2]
    rcases eq_or_ne d d_last with rfl | hne
    · rw [Function.update_self, hp.2.1]
      exact heq _ hbn_lt
    · rw [Function.update_of_ne hne, hp.2.2 d hd hne]
      exact heq _ (hd.trans hbn_lt)
  refine ⟨hgm2.trans (hgm1.trans hcpl.gm_eq),
    hlm2.trans (hlm1.trans hcpl.lm_eq),
    by rw [htd2, hdt2]; exact hspec.1,
    fun i => by rw [htd2, hmax_eq]; exact hspec.2.1 i,
    fun i => by rw [hdt2, hmax_eq]; exact hspec.2.2 i,
    fun d hd => ?_,
    fun d hd => ?_⟩
  · rw [congrFun hq2 d, compQuotAt_of_lt s₁.mem hd (hd.trans hbn_lt), hq1]
    exact copy_field _ _ hcpl.quot_eq d hd
  · rw [congrFun hv2 d, compValAt_of_lt s₁.mem hd (hd.trans hbn_lt), hv1]
    exact copy_field _ _ hcpl.val_eq d hd

/-- Copying `b_win → d_last`, calling `winShrinkLeft`, and writing `(q, v)` to `b_win` transitions
`WindowCoupled` from `(b_win, n' + 1, m)` to `(b_win + 1, n', m)` against updating `(quotAt, valAt)`
at `b_win` to `(q, v)`. -/
theorem windowCoupled_shrinkLeft_write {metaBase itemBase U V w N b_win n' q v : ℕ}
    {s_fix s_fix' s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hb_pos : 0 < bucketBits N) (hbn : b_win + (n' + 1) ≤ N) (hM : n' + 1 ≤ maxTailItems N)
    (hcpl : WindowCoupled metaBase itemBase U V w N b_win (n' + 1) (b_win + (n' + 1)) s_fix s)
    (hq_lt : q < 2 ^ quotientBits U N) (hv_lt : v < 2 ^ valBits V)
    (hgm_fix : gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem)
    (hlm_fix : lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem)
    (hq_fix : quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      Function.update (quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem) b_win q)
    (hv_fix : valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix'.mem =
      Function.update (valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem)
        b_win v) :
    let d_last := denseOfCirc (maxTailItems N) b_win (compTDAt metaBase U w N s.mem n')
    let s₁ := (Memory.spec 0).clientState s
      (copyCompItemGenProg ((mkCompParams U V w N, itemBase), (b_win, d_last)))
    let s₂ := (Memory.spec 0).clientState s₁
      (winShrinkLeftGenProg ((mkCompParams U V w N, metaBase), (b_win, n')))
    let s₃ : Memory.State :=
      { mem := writeCompVal itemBase U V w N (writeCompQuot itemBase U V w N s₂.mem b_win q)
          b_win v,
        frontier := s₂.frontier }
    WindowCoupled metaBase itemBase U V w N (b_win + 1) n' ((b_win + 1) + n') s_fix' s₃ := by
  intro d_last s₁ s₂ s₃
  have hmax_eq : max (maxTailItems N) 1 = maxTailItems N :=
    Nat.max_eq_left (maxTailItems_pos_of_bucketBits_pos hb_pos)
  have hm_eq : (b_win + 1) + n' = b_win + (n' + 1) := by omega
  have hb_lt : b_win < b_win + (n' + 1) := by omega
  have hd_last_lt : d_last < b_win + (n' + 1) := hcpl.win_inv.dense_lt n' (Nat.lt_succ_self n')
  obtain ⟨hq1, hv1⟩ := copyCompItem_fields (itemBase := itemBase) (U := U)
    (V := V) (N := N) hw hb_lt hd_last_lt s
  obtain ⟨_, hlm1, hgm1, htd1, hdt1⟩ := copyCompItem_meta_frame (U := U) (V := V) (N := N)
    hw hitem b_win d_last s
  have htd_b (i) : compTDAt metaBase U w N s.mem i < maxTailItems N := hmax_eq ▸ hcpl.td_lt i
  have hdt_b (i) : compDTAt metaBase U w N s.mem i < maxTailItems N := hmax_eq ▸ hcpl.dt_lt i
  obtain ⟨_, htd2, hdt2, hlm2, hgm2, hq2, hv2, _⟩ :=
    winShrinkLeftGenProg_effect (metaBase := metaBase) (itemBase := itemBase) (U := U) (V := V)
      (w := w) (N := N) (m_items := b_win + (n' + 1)) (b_win := b_win) (n_win := n')
      hw hitem (by omega) s₁ (by rw [hdt1]; exact hdt_b _) (by rw [htd1]; exact htd_b _)
  rw [htd1, hdt1] at htd2 hdt2
  obtain ⟨hlm3, hgm3, htd3, hdt3⟩ := writeCompItem_meta_frame (V := V) (q := q) (v := v)
    hw hitem (d := b_win) s₂.mem
  have hspec := winShrinkLeft_spec hcpl.win_inv hM htd_b hdt_b
  have hp := physByBase_winShrinkLeft hb_pos hcpl.win_inv hM
  dsimp only [winShrinkLeft] at htd2 hdt2 hspec hp
  have htd_s3 := htd3.trans htd2
  have hdt_s3 := hdt3.trans hdt2
  obtain ⟨hq3, hv3⟩ := writeCompItem_fields (itemBase := itemBase) hw hb_lt hq_lt hv_lt s₂.mem
  have hp_ne_bwin : ∀ d < (b_win + 1) + n', d ≠ b_win →
      physByBase N (b_win + 1) (compDTAt metaBase U w N s₃.mem) d ≠ b_win := fun d hd hneb => by
    rw [hdt_s3]
    rcases (physByBase_range_and_inj hb_pos (hm_eq.symm ▸ hbn) (Nat.le_of_succ_le hM) hspec.1).1
      d hd with ⟨_, hp_eq⟩ | ⟨_, _, _⟩ <;> omega
  have hp_b : physByBase N b_win (compDTAt metaBase U w N s.mem) b_win =
      N - 1 - compDTAt metaBase U w N s.mem (b_win % maxTailItems N) := by
    unfold physByBase
    rw [ite_eq_right hb_pos.ne', ite_eq_right (Nat.lt_irrefl b_win)]
  have update_field (f fixed : ℕ → ℕ) (x : ℕ)
      (heq : ∀ i < b_win + (n' + 1),
        f i = fixed (physByBase N b_win (compDTAt metaBase U w N s.mem) i))
      (d : ℕ) (hd : d < (b_win + 1) + n') :
      Function.update (Function.update f d_last (f b_win)) b_win x d =
        Function.update fixed b_win x
          (physByBase N (b_win + 1) (compDTAt metaBase U w N s₃.mem) d) := by
    rcases eq_or_ne d b_win with rfl | hnb
    · rw [physByBase_slab _ (Nat.lt_succ_self _), Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hnb, Function.update_of_ne (hp_ne_bwin d hd hnb), hdt_s3]
      rcases eq_or_ne d d_last with rfl | hnl
      · rw [Function.update_self, hp.2.2.1 (lt_of_le_of_ne hp.1 hnb.symm), ← hp_b]
        exact heq _ hb_lt
      · rw [Function.update_of_ne hnl, hp.2.2.2 d hd hnb hnl]
        exact heq _ (hm_eq ▸ hd)
  refine ⟨hgm3.trans (hgm2.trans (hgm1.trans (hcpl.gm_eq.trans hgm_fix.symm))),
    hlm3.trans (hlm2.trans (hlm1.trans (hcpl.lm_eq.trans hlm_fix.symm))),
    by rw [htd_s3, hdt_s3]; exact hspec.1,
    fun i => by rw [htd_s3, hmax_eq]; exact hspec.2.1 i,
    fun i => by rw [hdt_s3, hmax_eq]; exact hspec.2.2 i,
    fun d hd => ?_,
    fun d hd => ?_⟩
  · dsimp only [s₃]
    rw [hm_eq, hq3, hq2, hq1, hq_fix]
    exact update_field _ _ q hcpl.quot_eq d hd
  · dsimp only [s₃]
    rw [hm_eq, hv3, hv2, hv1, hv_fix]
    exact update_field _ _ v hcpl.val_eq d hd

/-- Precondition for `writeCompItemGenProg`. -/
@[expose] def WriteCompItemPre (w : ℕ) : ((CompParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | (((cp, itemBase), dst), _qv), s =>
    ∃ m_items, CompItemEnv w cp itemBase m_items s ∧ dst < m_items

theorem realizesBounded_writeCompItemGen :
    RealizesBounded .exact writeCompItemGenProg
      (WordEncoding.encode (α := ((CompParams × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      WriteCompItemPre (fun _ _ => 0) := by
  have hwq := realizesBounded_writeCompQuotGen
  have hwv := realizesBounded_writeCompValGen
  realize
  all_goals (
    rcases d with ⟨⟨⟨cp, itemBase⟩, dst⟩, ⟨q_val, v_val⟩⟩
    obtain ⟨m_items, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hdst⟩ := h
    simp only [clientState_writeCompQuotGenProg] at *)
  all_goals exact ⟨m_items, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hdst⟩

theorem validProg_writeCompItemGen {w : ℕ} {d : ((CompParams × ℕ) × ℕ) × (ℕ × ℕ)}
    {s : Memory.State} (h : WriteCompItemPre w d s) :
    ValidProg w 0 s (writeCompItemGenProg d) := by
  rcases d with ⟨⟨⟨cp, itemBase⟩, dst⟩, ⟨q_val, v_val⟩⟩
  obtain ⟨m_items, hce, hdst⟩ := h
  refine validProg_bind_unit (validProg_writeCompQuotGen ⟨m_items, hce, hdst⟩) fun s1 hs1 => ?_
  obtain ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩ := hce
  rw [hs1, clientState_writeCompQuotGenProg]
  exact validProg_writeCompValGen ⟨m_items, ⟨U, V, N, hw, hN, hnU, hU, hV, rfl, hfr⟩, hdst⟩

/-- Generic `m`-iteration loop simulation for compacted slab demotion and promotion steps,
preserving `CompOpFrame`, `WindowCoupled` with window base `bWin (gm 0) (k + m)`, the fixed-side
loop invariant `LoopInv`, linear `memoryCost = stepCost * m`, and `iterationSafe`. -/
theorem iterate_compSlabStep_spec
    {δ δ_fix : Type} {metaBase itemBase U V w N m_cap K stepCost : ℕ}
    {compStep : δ × ℕ → Memory.Prog ℕ}
    {fixStep : δ_fix × ℕ → Memory.Prog ℕ}
    {d_env : δ} {d_fix : δ_fix}
    {LoopInv StepInv : ℕ → Memory.State → Prop}
    (compPre : ℕ → δ × ℕ → Memory.State → Prop)
    (bWin : ℕ → ℕ → ℕ)
    (hstepInv : ∀ k s_fix, LoopInv k s_fix → k < K → StepInv k s_fix)
    (hfixStep : ∀ k s_fix, LoopInv k s_fix → k < K →
      (Memory.spec 0).clientResult s_fix (fixStep (d_fix, k)) = k + 1 ∧
      LoopInv (k + 1) ((Memory.spec 0).clientState s_fix (fixStep (d_fix, k))))
    (hcompStep : ∀ k s_fix s,
      CompEpochEnv U V w N metaBase itemBase m_cap s →
      StepInv k s_fix →
      WindowCoupled metaBase itemBase U V w N
        (bWin (compGmAt metaBase U w N s.mem 0) k)
        (compGmAt metaBase U w N s.mem 1)
        (bWin (compGmAt metaBase U w N s.mem 0) k + compGmAt metaBase U w N s.mem 1)
        s_fix s →
      bWin (compGmAt metaBase U w N s.mem 0) k + compGmAt metaBase U w N s.mem 1 ≤ m_cap →
      let s₁ := (Memory.spec 0).clientState s (compStep (d_env, k))
      let s_fix₁ := (Memory.spec 0).clientState s_fix (fixStep (d_fix, k))
      (Memory.spec 0).clientResult s (compStep (d_env, k)) = k + 1 ∧
      CompOpFrame metaBase itemBase U V w N m_cap s s₁ ∧
      WindowCoupled metaBase itemBase U V w N
        (bWin (compGmAt metaBase U w N s₁.mem 0) (k + 1))
        (compGmAt metaBase U w N s₁.mem 1)
        (bWin (compGmAt metaBase U w N s₁.mem 0) (k + 1) + compGmAt metaBase U w N s₁.mem 1)
        s_fix₁ s₁ ∧
      bWin (compGmAt metaBase U w N s₁.mem 0) (k + 1) + compGmAt metaBase U w N s₁.mem 1 ≤ m_cap)
    (hcost : ∀ k < K, ∀ s, memoryCost (compStep (d_env, k)) s = stepCost)
    (hmkPre : ∀ k s_fix s,
      CompEpochEnv U V w N metaBase itemBase m_cap s →
      StepInv k s_fix →
      WindowCoupled metaBase itemBase U V w N
        (bWin (compGmAt metaBase U w N s.mem 0) k)
        (compGmAt metaBase U w N s.mem 1)
        (bWin (compGmAt metaBase U w N s.mem 0) k + compGmAt metaBase U w N s.mem 1)
        s_fix s →
      bWin (compGmAt metaBase U w N s.mem 0) k + compGmAt metaBase U w N s.mem 1 ≤ m_cap →
      compPre w (d_env, k) s) :
    ∀ m k (s_fix s : Memory.State),
      k + m ≤ K →
      CompEpochEnv U V w N metaBase itemBase m_cap s →
      LoopInv k s_fix →
      WindowCoupled metaBase itemBase U V w N
        (bWin (compGmAt metaBase U w N s.mem 0) k)
        (compGmAt metaBase U w N s.mem 1)
        (bWin (compGmAt metaBase U w N s.mem 0) k + compGmAt metaBase U w N s.mem 1)
        s_fix s →
      bWin (compGmAt metaBase U w N s.mem 0) k + compGmAt metaBase U w N s.mem 1 ≤ m_cap →
      let s_end := (Memory.spec 0).clientState s (iterate compStep d_env m k)
      let s_fix_end := (Memory.spec 0).clientState s_fix (iterate fixStep d_fix m k)
      CompOpFrame metaBase itemBase U V w N m_cap s s_end ∧
      WindowCoupled metaBase itemBase U V w N
        (bWin (compGmAt metaBase U w N s_end.mem 0) (k + m))
        (compGmAt metaBase U w N s_end.mem 1)
        (bWin (compGmAt metaBase U w N s_end.mem 0) (k + m) + compGmAt metaBase U w N s_end.mem 1)
        s_fix_end s_end ∧
      LoopInv (k + m) s_fix_end ∧
      memoryCost (iterate compStep d_env m k) s = stepCost * m ∧
      iterationSafe compStep compPre w d_env m k s := by
  intro m
  induction m with
  | zero =>
    intro k s_fix s _ _ hloop hcpl _
    simp only [iterate, Nat.add_zero, memoryCost_pure, Nat.mul_zero, iterationSafe]
    exact ⟨CompOpFrame.refl s, hcpl, hloop, trivial, trivial⟩
  | succ m ih =>
    intro k s_fix s hkm henv hloop hcpl hm_cap
    have hk_lt : k < K := by omega
    have hstep := hstepInv k s_fix hloop hk_lt
    obtain ⟨hres_fix, hloop'⟩ := hfixStep k s_fix hloop hk_lt
    obtain ⟨hres_s, hfr1, hcpl1, hm_cap1⟩ := hcompStep k s_fix s henv hstep hcpl hm_cap
    set s₁ := (Memory.spec 0).clientState s (compStep (d_env, k))
    set s_fix₁ := (Memory.spec 0).clientState s_fix (fixStep (d_fix, k))
    have henv1 := henv.of_mem_eq (s' := s₁) (by rw [hfr1.frontier_eq])
    obtain ⟨hfr_m, hcpl_m, hloop_m, hcost_m, hsafe_m⟩ :=
      ih (k + 1) s_fix₁ s₁ (by omega) henv1 hloop' hcpl1 hm_cap1
    have hk_add : k + (m + 1) = k + 1 + m := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [iterate, StateTransitionSpec.clientState_bind, hres_s]
      exact hfr1.trans hfr_m
    · rw [iterate, StateTransitionSpec.clientState_bind, hres_s,
        iterate, StateTransitionSpec.clientState_bind, hres_fix, hk_add]
      exact hcpl_m
    · rw [iterate, StateTransitionSpec.clientState_bind, hres_fix, hk_add]
      exact hloop_m
    · dsimp only [s₁] at hcost_m
      simp only [iterate, Realization.memoryCost_bind', hcost k hk_lt, hres_s, hcost_m]
      rw [Nat.mul_succ, Nat.add_comm]
    · simp only [iterationSafe, hres_s]
      exact ⟨hmkPre k s_fix s henv hstep hcpl hm_cap, hsafe_m⟩

/-- Preserves `WindowCoupled` across a metadata-only `GlobalMeta` update (`CompGmFrame`) whose
fixed-side counterpart updates `gmAt` to match and preserves `lmAt`, `quotAt`, and `valAt`. -/
theorem windowCoupled_of_gm_update
    {metaBase itemBase U V w N b_win n_win m_items : ℕ} {s_fix₁ s_fix₂ s₁ s₂ : Memory.State}
    (hcpl : WindowCoupled metaBase itemBase U V w N b_win n_win m_items s_fix₁ s₁)
    (hfr : CompGmFrame metaBase itemBase U V w N m_items s₁ s₂)
    (hgm : compGmAt metaBase U w N s₂.mem =
      gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₂.mem)
    (hl_f : lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₂.mem =
      lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem)
    (hq_f : quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₂.mem =
      quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem)
    (hv_f : valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₂.mem =
      valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem) :
    WindowCoupled metaBase itemBase U V w N b_win n_win m_items s_fix₂ s₂ :=
  ⟨hgm, hfr.lm_eq.trans (hcpl.lm_eq.trans hl_f.symm),
    hfr.td_eq.symm ▸ hfr.dt_eq.symm ▸ hcpl.win_inv,
    fun i => hfr.td_eq.symm ▸ hcpl.td_lt i,
    fun i => hfr.dt_eq.symm ▸ hcpl.dt_lt i,
    fun idx hidx => by rw [congrFun hfr.quot_eq idx, hfr.dt_eq, hq_f]; exact hcpl.quot_eq idx hidx,
    fun idx hidx => by rw [congrFun hfr.val_eq idx, hfr.dt_eq, hv_f]; exact hcpl.val_eq idx hidx⟩

/-- Converts a `WindowCoupled` state into `FixedCoupled` after a metadata-only `GlobalMeta`
update (`compGmPopSlabGenProg`, `gmPushSlabProg`, `gmRemoveTailOnlyProg`) whose
updated slab and tail counts match `(b_win, n_win)` and whose fixed-side counterpart preserves
`lmAt`, `quotAt`, and `valAt`. -/
theorem fixedCoupled_of_gm_update
    {metaBase itemBase U V w N b_win n_win : ℕ} {s_fix₁ s_fix₂ s₁ s₂ : Memory.State}
    (hb_pos : 0 < bucketBits N)
    (hcpl : WindowCoupled metaBase itemBase U V w N b_win n_win (b_win + n_win) s_fix₁ s₁)
    (hfr : CompGmFrame metaBase itemBase U V w N (b_win + n_win) s₁ s₂)
    (hgm : compGmAt metaBase U w N s₂.mem =
      gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₂.mem)
    (hb_win : compGmAt metaBase U w N s₂.mem 0 * slabSize N = b_win)
    (hn_win : compGmAt metaBase U w N s₂.mem 1 = n_win)
    (hl_f : lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₂.mem =
      lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem)
    (hq_f : quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₂.mem =
      quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem)
    (hv_f : valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₂.mem =
      valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix₁.mem) :
    FixedCoupled metaBase itemBase U V w N s_fix₂ s₂ := by
  have hb0 : bucketBits N ≠ 0 := hb_pos.ne'
  have htot : epochTotalSlots N (compGmAt metaBase U w N s₂.mem) = b_win + n_win := by
    simp only [epochTotalSlots, hb0, ↓reduceIte, hb_win, hn_win]
  simpa only [FixedCoupled, hb0, ↓reduceIte, hb_win, hn_win, htot] using
    windowCoupled_of_gm_update hcpl hfr hgm hl_f hq_f hv_f

/-- In the single-bucket regime (`bucketBits N = 0`), writing `newCount` to `GlobalMeta[0]` on both
sides preserves `CompOpFrame` and establishes `FixedCoupled` whenever metadata agrees and the first
`newCount` dense `(quotient, value)` slots match the fixed-side arrays. -/
theorem fixedCoupled_singleBucket_writeGM
    {metaBase itemBase U V w N m_cap newCount : ℕ} {s_fix s : Memory.State}
    (hw : 0 < w) (hitem : metaBase + offCompItems U w N ≤ itemBase)
    (hb0 : bucketBits N = 0) (hc_pow : newCount < 2 ^ globalPtrBits N)
    (hgm : compGmAt metaBase U w N s.mem =
      gmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem)
    (hlm : compLmAt metaBase U w N s.mem =
      lmAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem)
    (htd_lt : ∀ i, compTDAt metaBase U w N s.mem i < max (maxTailItems N) 1)
    (hdt_lt : ∀ i, compDTAt metaBase U w N s.mem i < max (maxTailItems N) 1)
    (hq : ∀ idx < newCount, compQuotAt itemBase U V w N newCount s.mem idx =
      quotAt 0 U (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem idx)
    (hv : ∀ idx < newCount, compValAt itemBase U V w N newCount s.mem idx =
      valAt 0 U V (ghostW w) N (epochHashSpace U (ghostW w) N) s_fix.mem idx) :
    let s' := (Memory.spec 0).clientState s
      (writeCompGMGenProg (((mkCompParams U V w N, metaBase), 0), newCount))
    let s_fix' := (Memory.spec 0).clientState s_fix
      (writeGMProg U V (ghostW w) N (epochHashSpace U (ghostW w) N) ((0, 0), newCount))
    CompOpFrame metaBase itemBase U V w N m_cap s s' ∧
    FixedCoupled metaBase itemBase U V w N s_fix' s' := by
  intro s' s_fix'
  have hwg : 0 < ghostW w := by unfold ghostW; omega
  have h0_lt : 0 < globalMetaLen N := by unfold globalMetaLen; omega
  obtain ⟨hfr, hgm'⟩ := compGmFrame_writeCompGMGenProg (metaBase := metaBase)
    (itemBase := itemBase) (U := U) (V := V) (w := w) (N := N) (m_items := newCount)
    (idx := 0) (val := newCount) hw hitem h0_lt hc_pow s
  obtain ⟨_, _, hq_f, hv_f, hl_f, hg_f⟩ :=
    writeGMProg_effect (base := 0) (U := U) (V := V) (w := ghostW w) (n_max := N)
      (h_space := epochHashSpace U (ghostW w) N) hwg h0_lt hc_pow s_fix
  have htot' : epochTotalSlots N (compGmAt metaBase U w N s'.mem) = newCount := by
    rw [epochTotalSlots, ite_eq_left hb0, hgm', Function.update_self]
  refine ⟨CompOpFrame.of_gmFrame hfr, hgm'.trans (by rw [hg_f, hgm]),
    hfr.lm_eq.trans (by rw [hl_f, hlm]),
    by simp only [hb0, ↓reduceIte]; exact windowInv_zero _ _ _ _,
    fun i => by rw [hfr.td_eq]; exact htd_lt i,
    fun i => by rw [hfr.dt_eq]; exact hdt_lt i,
    fun idx hidx => ?_, fun idx hidx => ?_⟩
  · rw [htot'] at hidx ⊢
    rw [congrFun hfr.quot_eq idx, hq_f, physByBase, ite_eq_left hb0]
    exact hq idx hidx
  · rw [htot'] at hidx ⊢
    rw [congrFun hfr.val_eq idx, hv_f, physByBase, ite_eq_left hb0]
    exact hv idx hidx

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
