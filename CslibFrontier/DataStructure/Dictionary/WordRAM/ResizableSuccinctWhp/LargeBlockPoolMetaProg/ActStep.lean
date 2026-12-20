/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.PopBack
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp

/-!
# Active-Job Step Metadata Program for `BlockPoolState`

Implements `actStepOneProg`, compiling `BlockPoolState.actStepOne` (promotion step / commit and
demotion step / end) into Word-RAM metadata operations over `BlockPoolLayout` (`cost ≤ 92`),
together with `Memory.FramedTriple` (`actStepOneProg_framedTriple`, preserving
`BktMetaOtherFrame`) and parameter-free `RealizesBounded .exact` (`work = 0`) certificates
(`realizesBounded_actStepOne`).

## Main definitions & results

- `actStepOneProg`: compiles `BlockPoolState.actStepOne` (`cost ≤ 92`).
- `memoryCost_actStepOneProg`: unconditional lower bound `1 ≤ memoryCost`.
- `ActStepOneMetaPre`: safety precondition for `actStepOneProg` realization.
- `actStepOneProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_actStepOne`: parameter-free `RealizesBounded .exact` certificate.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped BlockPoolCell

private theorem circOffset_inj {M hd a b : ℕ} (ha : a < M) (hb : b < M) (hab : a ≠ b) :
    (hd + a) % M ≠ (hd + b) % M := fun he =>
  hab (Nat.add_left_cancel (mod_inj_of_range (Nat.le_add_right _ _)
    (Nat.add_lt_add_left ha _) (Nat.le_add_right _ _) (Nat.add_lt_add_left hb _) he))

private def promoteCommitBkt4Prog : BlockPoolLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, (b, (q_b, (r_b, hd_b)))) => do
    wrBktMetaProg (L, (L.bktStride * b + 0, q_b + 1))
    wrBktMetaProg (L, (L.bktStride * b + 1, r_b - L.K))
    wrBktMetaProg (L, (L.bktStride * b + 2, (hd_b + L.K) % (6 * L.K)))
    wrBktMetaProg (L, (L.bktStride * b + 3, 0))

private def promoteCommitBlk2Prog : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (P_act, q_b)) => do
    wrBlkArrProg (L, (4 * P_act + 0, 1))
    wrBlkArrProg (L, (4 * P_act + 2, q_b))

private def promoteCommitProg : BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog Unit
  | (L, (b, (r_b, (hd_b, (P_act, tb))))) => do
    let q_b ← rdBktMetaProg (L, L.bktStride * b + 0)
    wrSlabOfIdxProg (L, (b * L.maxSlabs + q_b, P_act))
    promoteCommitBkt4Prog (L, (b, (q_b, (r_b, hd_b))))
    promoteCommitBlk2Prog (L, (P_act, q_b))
    freeTbProg (L, tb)

private theorem promotes_bkt4_hd_lt {w hd_b : ℕ} {L : BlockPoolLayout} (hval : L.Valid w)
    (hhd : hd_b < 6 * L.K) :
    hd_b + L.K < 2 ^ w := by
  have := hval.bounds_for_omega
  have := hval.hM
  stride_omega

private theorem realizesBounded_promoteCommitBkt4 :
    RealizesBounded .exact promoteCommitBkt4Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (q_b, (r_b, hd_b)))) _ => L.Valid w ∧ b < L.M ∧
        q_b + 1 < 2 ^ L.ptrBits ∧ L.K ≤ r_b ∧ r_b < 6 * L.K ∧ hd_b < 6 * L.K)
      (fun _ _ => 0) := by
  realize [realizesBounded_wrBktMeta] cases ⟨L, ⟨b, ⟨q_b, ⟨r_b, hd_b⟩⟩⟩⟩
  all_goals
    obtain ⟨hval, hb, hq, hKr, hr, hhd⟩ := h
    have := hval.realize_bounds
    have := promotes_bkt4_hd_lt hval hhd
    have := Nat.mod_lt (hd_b + L.K) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
  all_goals first
    | exact BlockPoolLayout.bktMeta_base_lt hval hb
    | exact BlockPoolLayout.bktMeta_base_fit hval hb
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | fits | omega

private theorem realizesBounded_promoteCommitBlk2 :
    RealizesBounded .exact promoteCommitBlk2Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (P_act, q_b)) _ => L.Valid w ∧ P_act < L.maxBlks ∧ q_b < 2 ^ L.ptrBits)
      (fun _ _ => 0) := by
  realize [realizesBounded_wrBlkArr] cases ⟨L, ⟨P_act, q_b⟩⟩
  all_goals
    obtain ⟨hval, hP, hq⟩ := h
    have := hval.realize_bounds
    first | fits | omega

@[local simp] private abbrev promoteCommitBkt4Upd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (b q_b r_b hd_b : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update (Function.update (Function.update g₀
    (.bktMeta (L.bktStride * b + 0)) (q_b + 1)) (.bktMeta (L.bktStride * b + 1)) (r_b - L.K))
    (.bktMeta (L.bktStride * b + 2)) ((hd_b + L.K) % (6 * L.K))) (.bktMeta (L.bktStride * b + 3)) 0

@[local simp] private abbrev promoteCommitPreFreeUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (b q_b r_b hd_b P_act : ℕ) : BlockPoolCell → ℕ :=
  let g₁ := promoteCommitBkt4Upd L (Function.update g₀ (.slabOf (b * L.maxSlabs + q_b)) P_act)
    b q_b r_b hd_b
  Function.update (Function.update g₁ (.blk (4 * P_act + 0)) 1) (.blk (4 * P_act + 2)) q_b

@[local simp] private abbrev promoteCommitUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (b q_b r_b hd_b P_act tb ft : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update (promoteCommitPreFreeUpd L g₀ b q_b r_b hd_b P_act)
    (.tailRing (6 * L.M * L.K + 2 * ft)) tb) (.hdr 3) (ft + 1)

private theorem promoteCommit_wrBkt4_abs {w b r_b hd_b q_b : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hr : r_b - L.K < 2 ^ L.ptrBits)
    (hq_ptr : q_b + 1 < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (promoteCommitBkt4Prog (L, (b, (q_b, (r_b, hd_b)))))
      16 L.bktMetaReg
      (AbsPost L hval s₀
        (promoteCommitBkt4Upd L ((L.packedLayout hval).abs s₀.mem) b q_b r_b hd_b)) := by
  have hhd_ptr : (hd_b + L.K) % (6 * L.K) < 2 ^ L.ptrBits :=
    (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)).trans_le (ptr_bounds hval).2.2.1
  dsimp only [promoteCommitBkt4Prog]
  exact ft_abs_wr (ft_wrBktMeta_abs hval hwf hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by decide)) hq_ptr) rfl
      Set.Subset.rfl Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr)
        (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by decide)) hr) g₁
      Set.Subset.rfl Set.Subset.rfl fun _ f₂ hw₂ g₂ =>
      ft_abs_wr (ft_wrBktMeta_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr)
          (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by decide)) hhd_ptr) g₂
        Set.Subset.rfl Set.Subset.rfl fun _ f₃ hw₃ g₃ =>
        ft_wr_on (ft_wrBktMeta_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr)
          (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by decide)) (Nat.two_pow_pos _)) g₃

private theorem promoteCommit_wrBlk2_abs {w P_act q_b : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hP : P_act < L.maxBlks) (hq_ptr : q_b < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (promoteCommitBlk2Prog (L, (P_act, q_b))) 8 L.blkReg
      (AbsPost L hval s₀
        (Function.update (Function.update ((L.packedLayout hval).abs s₀.mem)
          (.blk (4 * P_act + 0)) 1) (.blk (4 * P_act + 2)) q_b)) := by
  have h1_ptr : 1 < 2 ^ L.ptrBits := lt_of_lt_of_le (by decide) (ptr_bounds hval).1
  dsimp only [promoteCommitBlk2Prog]
  exact ft_abs_wr (ft_wrBlk_abs hval hwf hfr (by omega : 4 * P_act + 0 < 4 * L.maxBlks) h1_ptr)
      rfl Set.Subset.rfl Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_wr_on (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega : 4 * P_act + 2 < 4 * L.maxBlks) hq_ptr) g₁

private theorem promoteCommit_actCur_le {b k : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    (hK : bp₁.K = L.K) (hKpos : 0 < L.K) (hcK : bp₁.actCode b = L.K) :
    bp₁.actCur b ≤ bp₁.K + k := by
  have : bp₁.actCur b = bp₁.K - 1 := by
    rw [BlockPoolState.actCur_of_val (hK.symm ▸ hcK),
      ite_eq_right (hK.symm ▸ hKpos.ne'), ite_eq_left le_rfl]
  omega

private theorem promoteCommit_liveTail {w b idx : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    (hval : L.Valid w) (hK : bp₁.K = L.K) (hcK : bp₁.actCode b = L.K)
    (hl : (bp₁.promoteCommitState b).LiveTail idx) :
    bp₁.LiveTail idx := by
  obtain ⟨b', hb', k, hk1, hk2, htr⟩ := hl
  by_cases he : b' = b
  · subst he
    simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, Function.update_self]
      at hk2 htr
    refine ⟨b', hb', bp₁.K + k, promoteCommit_actCur_le hK hval.K_pos hcK, by omega, ?_⟩
    rw [Nat.mod_add_mod, Nat.add_assoc] at htr
    exact htr
  · simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, Function.update_of_ne he]
      at hk2 htr
    have hc_eq : (bp₁.promoteCommitState b).actCur b' = bp₁.actCur b' :=
      BlockPoolState.actCur_of_eq rfl (by
        simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, he])
    rw [hc_eq] at hk1
    exact ⟨b', hb', k, hk1, hk2, htr⟩

private theorem promoteCommit_setup_bounds {w b : ℕ} {L : BlockPoolLayout}
    {bp₁ : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid) (hb : b < L.M)
    (hcK : bp₁.actCode b = L.K) (hq : bp₁.q b < L.maxSlabs) :
    bp₁.actBlk b < L.maxBlks ∧ bp₁.blkMeta2 (bp₁.actBlk b) < 8 * L.M ∧
      bp₁.freeTbTop < 8 * L.M ∧ bp₁.r b - L.K < 2 ^ L.ptrBits ∧
      bp₁.q b + 1 < 2 ^ L.ptrBits ∧ bp₁.actBlk b < 2 ^ L.ptrBits := by
  have hpb := ptr_bounds hval
  have hK := hrep.K_eq
  have hK_pos := hval.K_pos
  have hb_bp : b < bp₁.M := hrep.M_eq ▸ hb
  obtain ⟨hP_lt, hP_tag2, _⟩ := hcv.act_fwd b hb_bp (by omega)
  have hP_max : bp₁.actBlk b < L.maxBlks :=
    hP_lt.trans (hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt))
  have htb_lt : bp₁.blkMeta2 (bp₁.actBlk b) < 8 * L.M :=
    hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ hP_lt.le (Or.inr hP_tag2)).1.trans_le
      hcv.tbAlloc.tbHighWater_le_max
  have hft_lt : bp₁.freeTbTop < 8 * L.M :=
    hrep.M_eq ▸ hcv.freeTb_push_lt hP_lt.le (Or.inr hP_tag2)
  have hr_ptr : bp₁.r b - L.K < 2 ^ L.ptrBits :=
    ((Nat.sub_le _ _).trans_lt (hK ▸ (hcv.bkt_bounds b hb_bp).2.1)).trans_le hpb.2.2.1
  have hq_ptr : bp₁.q b + 1 < 2 ^ L.ptrBits :=
    Nat.lt_of_le_of_lt (by omega : bp₁.q b + 1 ≤ L.maxSlabs) hpb.2.2.2.2.2.1
  exact ⟨hP_max, htb_lt, hft_lt, hr_ptr, hq_ptr, hP_max.trans_le hpb.2.2.2.2.2.2.1⟩

private theorem promoteCommit_bkt_abs {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (hM : bp₁.M = L.M) (hK : bp₁.K = L.K)
    (hMS : bp₁.maxSlabs = L.maxSlabs) (hcv : bp₁.CoreValid) (hb : b < L.M)
    (hq : bp₁.q b < L.maxSlabs) (a₀ : BlockPoolAbsRep L bp₁ g₀)
    (hg : g = promoteCommitUpd L g₀ b (bp₁.q b) (bp₁.r b) (bp₁.head b) (bp₁.actBlk b)
      (bp₁.blkMeta2 (bp₁.actBlk b)) bp₁.freeTbTop) :
    let bp' := bp₁.promoteCommitState b
    (∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      g (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j) ∧
    (∀ b' < L.M, ∀ vp < bp'.q b', g (.slabOf (b' * L.maxSlabs + vp)) = bp'.slabOf b' vp) := by
  refine ⟨a₀.bktMeta_single hval hb
      (fun _ h => by simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, h])
      (fun _ h => by simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, h])
      (fun _ h => by simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, h])
      (fun _ h => by simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, h])
      (fun _ _ => rfl)
      (fun _ _ hne => by
        have h0 : _ ≠ L.bktStride * b := hne 0 (by decide)
        simp [hg, hne, h0])
      (fun _ => by simp [hg, BlockPoolState.promoteCommitState, BlockPoolState.freeTb])
      (fun _ => by simp [hg, BlockPoolState.promoteCommitState, BlockPoolState.freeTb, hK])
      (fun _ => by simp [hg, BlockPoolState.promoteCommitState, BlockPoolState.freeTb, hK])
      (fun _ => by simp [hg, BlockPoolState.promoteCommitState, BlockPoolState.freeTb])
      (fun h _ => absurd (by simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb]) h),
    fun b' hb' vp hvp => ?_⟩
  simp only [hg, promoteCommitUpd, promoteCommitPreFreeUpd, promoteCommitBkt4Upd,
    Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
    BlockPoolCell.update_slabOf]
  by_cases he : b' = b
  · subst he
    simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb,
      Function.update_self] at hvp ⊢
    rcases eq_or_ne vp (bp₁.q b') with rfl | hne
    · update_simp
    · have := BlockPoolLayout.slabOf_idx_inj (b₁ := b') (b₂ := b') (by omega) hq (Or.inr hne)
      update_simp using a₀.bkt_slabOf b' hb' vp (by omega)
  · simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb,
      Function.update_of_ne he] at hvp ⊢
    have := BlockPoolLayout.slabOf_idx_inj
      (hvp.trans_le (hMS ▸ (hcv.bkt_bounds b' (hM ▸ hb')).1)) hq (Or.inl he)
    update_simp using a₀.bkt_slabOf b' hb' vp hvp

private theorem promoteCommit_tailRing_abs {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (hK : bp₁.K = L.K) (hb : b < L.M)
    (hcK : bp₁.actCode b = L.K) (a₀ : BlockPoolAbsRep L bp₁ g₀)
    (hg : g = promoteCommitUpd L g₀ b (bp₁.q b) (bp₁.r b) (bp₁.head b) (bp₁.actBlk b)
      (bp₁.blkMeta2 (bp₁.actBlk b)) bp₁.freeTbTop) :
    let bp' := bp₁.promoteCommitState b
    (∀ b' < L.M, ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      g (.tailRing (b' * (6 * L.K) + (bp'.head b' + k) % (6 * L.K))) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) ∧
    (∀ i < bp'.freeTbTop, g (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      g (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have htr : ∀ ix, g (.tailRing ix) = Function.update (fun i => g₀ (.tailRing i))
      (6 * L.M * L.K + 2 * bp₁.freeTbTop) (bp₁.blkMeta2 (bp₁.actBlk b)) ix := fun _ => by
    simp only [hg, promoteCommitUpd, promoteCommitPreFreeUpd, promoteCommitBkt4Upd,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      BlockPoolCell.update_tailRing]
  refine ⟨fun b' hb' k hk1 hk2 => ?_, fun i hi => ?_, fun P hP ht => ?_⟩
  · have hrk := Nat.mod_lt ((bp₁.promoteCommitState b).head b' + k)
      (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    rw [htr, Function.update_of_ne (BlockPoolLayout.tailRing_slot_ne_tb hb' hrk).symm]
    by_cases he : b' = b
    · subst he
      simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb,
        Function.update_self, ← hK] at hk1 hk2 ⊢
      rw [Nat.mod_add_mod, Nat.add_assoc, hK]
      simpa only [hK] using a₀.bkt_tailRing b' hb' (bp₁.K + k)
        (promoteCommit_actCur_le hK hval.K_pos hcK) (by omega)
    · have hcur := BlockPoolState.actCur_of_eq
        (show (bp₁.promoteCommitState b).K = bp₁.K from rfl)
        (show (bp₁.promoteCommitState b).actCode b' = bp₁.actCode b' by
          simp [BlockPoolState.promoteCommitState, BlockPoolState.freeTb, he])
      simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb,
        Function.update_of_ne he] at hk2 ⊢
      exact a₀.bkt_tailRing b' hb' k (hcur ▸ hk1) hk2
  · rw [htr]
    simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb] at hi ⊢
    rcases eq_or_ne i bp₁.freeTbTop with rfl | hne
    · update_simp
    · update_simp using a₀.freeTbStack i (by omega)
  · have hne : P ≠ bp₁.actBlk b := fun h => by
      have ht1 : (bp₁.promoteCommitState b).blkTag (bp₁.actBlk b) = 1 := Function.update_self ..
      rw [h, ht1] at ht
      omega
    rw [htr]
    simp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb,
      Function.update_of_ne hne] at ht ⊢
    update_simp using a₀.tbPhysBlk P hP ht

private theorem promoteCommit_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid)
    (hcv' : (bp₁.promoteCommitState b).CoreValid) (hb : b < L.M) (hcK : bp₁.actCode b = L.K)
    (hq : bp₁.q b < L.maxSlabs)
    (habs : (L.packedLayout hval).abs t.mem =
      promoteCommitUpd L ((L.packedLayout hval).abs s₀.mem) b (bp₁.q b) (bp₁.r b) (bp₁.head b)
        (bp₁.actBlk b) (bp₁.blkMeta2 (bp₁.actBlk b)) bp₁.freeTbTop) :
    BlockPoolRep L (bp₁.promoteCommitState b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hbkt := promoteCommit_bkt_abs hval hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hcv hb hq a₀ habs
  have htr := promoteCommit_tailRing_abs hval hrep.K_eq hb hcK a₀ habs
  have hblk : ∀ ix, (L.packedLayout hval).abs t.mem (.blk ix) =
      Function.update (Function.update (fun i => (L.packedLayout hval).abs s₀.mem (.blk i))
        (4 * bp₁.actBlk b + 0) 1) (4 * bp₁.actBlk b + 2) (bp₁.q b) ix := fun _ => by
    simp only [habs, promoteCommitUpd, promoteCommitPreFreeUpd, promoteCommitBkt4Upd,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, BlockPoolCell.update_blk]
  have hto : ∀ ix, (L.packedLayout hval).abs t.mem (.tailOwner ix) =
      (L.packedLayout hval).abs s₀.mem (.tailOwner ix) := fun _ => by simp [habs]
  have hlive {u} := promoteCommit_liveTail (idx := u) hval hrep.K_eq hcK
  refine ⟨BlockPoolRep.of_absRep hval hwt hcv' hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hrep.nSide_lt
      { hdr := fun j hj => match j, hj, a₀.hdr j hj with
          | 3, _, _ => by
            simp [habs, BlockPoolState.hdrVal, BlockPoolState.promoteCommitState,
              BlockPoolState.freeTb]
          | 0, _, h0 | 1, _, h0 | 2, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 => by
            simpa [habs, BlockPoolState.hdrVal, BlockPoolState.promoteCommitState,
              BlockPoolState.freeTb] using h0
        bktMeta := hbkt.1, bkt_slabOf := hbkt.2, bkt_tailRing := htr.1
        blkTag := fun P hP => (hblk _).trans (by
          dsimp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb]
          rcases eq_or_ne P (bp₁.actBlk b) with rfl | hne <;>
            first | update_simp using a₀.blkTag P hP | update_simp)
        blkMeta1 := fun P hP => (hblk _).trans (by update_simp using a₀.blkMeta1 P hP)
        blkMeta2 := fun P hP => (hblk _).trans (by
          dsimp only [BlockPoolState.promoteCommitState, BlockPoolState.freeTb]
          rcases eq_or_ne P (bp₁.actBlk b) with rfl | hne <;>
            first | update_simp using a₀.blkMeta2 P hP | update_simp)
        unresStack := fun i hi => (hblk _).trans (by update_simp using a₀.unresStack i hi)
        freeTbStack := htr.2.1, tbPhysBlk := htr.2.2
        tailOwnerBkt := fun u hu => (hto _).trans (a₀.tailOwnerBkt u (hlive hu))
        tailOwnerRing := fun u hu => (hto _).trans (a₀.tailOwnerRing u (hlive hu)) },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      have hne := fun j hj =>
        BlockPoolLayout.bktMeta_slot_ne_other (b' := b') (b := b) (j := j) hj hs5 hslt
      have h0 : L.bktStride * b' + s ≠ L.bktStride * b := hne 0 (by decide)
      simp [habs, hne, h0]⟩

private theorem promoteCommit_preFree_abs {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid)
    (hb : b < L.M) (hcK : bp₁.actCode b = L.K) (hq : bp₁.q b < L.maxSlabs) :
    let prog := do
      wrSlabOfIdxProg (L, (b * L.maxSlabs + bp₁.q b, bp₁.actBlk b))
      promoteCommitBkt4Prog (L, (b, (bp₁.q b, (bp₁.r b, bp₁.head b))))
      promoteCommitBlk2Prog (L, (bp₁.actBlk b, bp₁.q b))
    Memory.FramedTriple w s₀ prog 28 (L.bktMetaReg ∪ L.slabOfReg ∪ L.blkReg)
      (AbsPost L hval s₀
        (promoteCommitPreFreeUpd L ((L.packedLayout hval).abs s₀.mem) b (bp₁.q b) (bp₁.r b)
          (bp₁.head b) (bp₁.actBlk b))) := by
  obtain ⟨hP_max, _, _, hr_ptr, hq_ptr, hP_ptr⟩ :=
    promoteCommit_setup_bounds hval hrep hcv hb hcK hq
  exact ft_abs_wr (c₂ := 24) (ft_wrSlabOf_abs hval hwf hfr (BlockPoolLayout.slabOf_idx_lt hb hq)
      hP_ptr) rfl (Set.subset_union_right.trans Set.subset_union_left) Set.Subset.rfl
    fun _ f₁ hw₁ g₁ =>
    ft_abs_seq (c₂ := 8) (promoteCommit_wrBkt4_abs hval hw₁ (f₁ ▸ hfr) hb hr_ptr hq_ptr)
      (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right
      fun _ f₂ hw₂ g₂ =>
      (promoteCommit_wrBlk2_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) hP_max
        ((Nat.lt_succ_self _).trans hq_ptr)).mono le_rfl
        fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by simpa only [g₂, g₁] using habs⟩

private theorem promoteCommitProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp₁ : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid)
    (hcv' : (bp₁.promoteCommitState b).CoreValid) (hb : b < L.M) (hcK : bp₁.actCode b = L.K)
    (hq : bp₁.q b < L.maxSlabs) :
    let prog := promoteCommitProg (L, (b, (bp₁.r b, (bp₁.head b,
      (bp₁.actBlk b, bp₁.blkMeta2 (bp₁.actBlk b))))))
    Memory.FramedTriple w s₀ prog 36
      (L.hdrReg ∪ L.bktMetaReg ∪ L.slabOfReg ∪ L.blkReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (BlockPoolState.promoteCommitState bp₁ b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  obtain ⟨_, htb_lt, hft_lt, _, _, _⟩ := promoteCommit_setup_bounds hval hrep hcv hb hcK hq
  have a₀ := hrep.to_absRep hval hwf hcv
  have hrd := (hrep.bkt_q b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by decide))
  let S := L.hdrReg ∪ L.bktMetaReg ∪ L.slabOfReg ∪ L.blkReg ∪ L.tailRingReg
  have hS_pre : L.bktMetaReg ∪ L.slabOfReg ∪ L.blkReg ⊆ S := Set.union_subset (Set.union_subset
    (Set.subset_union_right.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
    (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)))
    (Set.subset_union_right.trans Set.subset_union_left)
  have hS_ft : L.hdrReg ∪ L.tailRingReg ⊆ S := Set.union_subset
    (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left))) Set.subset_union_right
  dsimp only [promoteCommitProg]
  refine Memory.FramedTriple.call_eq (c₂ := 34) hrd (Set.empty_subset _) ?_
  rw [← bind_assoc, ← bind_assoc, bind_assoc (wrSlabOfIdxProg _)]
  refine (ft_abs_seq (c₂ := 6) (promoteCommit_preFree_abs hval hwf hfr hrep hcv hb hcK hq)
      hS_pre hS_ft fun s₃ f₃ hw₃ g₃ => ?_).mono le_rfl fun _ _ ⟨hr, ft, hwt, habs⟩ =>
    let ⟨hrep', hbmo⟩ := promoteCommit_rep_of_abs hval hwf hwt hrep hcv hcv' hb hcK hq habs
    ⟨hr, ft, hwt, hrep', hbmo⟩
  have hft3 : s₃.mem (L.hdrBase + 3) = bp₁.freeTbTop :=
    L.hdr_eq_of_abs hval hw₃ (by decide)
      (by simpa [g₃, promoteCommitPreFreeUpd, promoteCommitBkt4Upd,
        BlockPoolState.hdrVal] using a₀.hdr 3 (by decide))
  exact (freeTbProg_framedTriple_abs hval hw₃ (f₃ ▸ hfr) htb_lt (hft3 ▸ hft_lt)).mono le_rfl
    fun _ _ ⟨hr, ft, hwt, habs⟩ =>
      ⟨hr, ft, hwt, by simpa only [g₃, hft3, promoteCommitUpd] using habs⟩

private def PromoteCommitMetaPre (w : ℕ) :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.State → Prop
  | (L, (b, (r_b, (hd_b, (P_act, tb))))), s =>
    ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
      b < L.M ∧ bp.actCode b = L.K ∧ bp.q b < L.maxSlabs ∧ L.K ≤ bp.r b ∧
      r_b = bp.r b ∧ hd_b = bp.head b ∧ P_act = bp.actBlk b ∧
      tb = bp.blkMeta2 (bp.actBlk b)

private theorem promoteCommit_pre_freeTb_aux {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hcK : bp.actCode b = L.K) (hq : bp.q b < L.maxSlabs) :
    let s1 := (Memory.spec 0).clientState s
      (wrSlabOfIdxProg (L, (b * L.maxSlabs + bp.q b, bp.actBlk b)))
    let s2 := (Memory.spec 0).clientState s1
      (promoteCommitBkt4Prog (L, (b, (bp.q b, (bp.r b, bp.head b)))))
    let s3 := (Memory.spec 0).clientState s2
      (promoteCommitBlk2Prog (L, (bp.actBlk b, bp.q b)))
    L.inFrontier s3.frontier ∧ s3.mem (L.hdrBase + 3) = bp.freeTbTop := by
  have a₀ := hrep.to_absRep hval hwf hcv
  obtain ⟨_, f3, hw3, g3⟩ := (framedTriple_iff_realization.mp
    (promoteCommit_preFree_abs hval hwf hfr hrep hcv hb hcK hq)).2.2.2
  refine ⟨f3.symm ▸ hfr, L.hdr_eq_of_abs hval hw3 (by decide) ((congrFun g3 (.hdr 3)).trans
    (by simpa [promoteCommitPreFreeUpd, promoteCommitBkt4Upd,
      BlockPoolState.hdrVal] using a₀.hdr 3 (by decide)))⟩

private theorem realizesBounded_promoteCommit :
    RealizesBounded .exact promoteCommitProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit)) PromoteCommitMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_wrSlabOfIdx,
    realizesBounded_promoteCommitBkt4, realizesBounded_promoteCommitBlk2,
    realizesBounded_freeTb] cases ⟨L, ⟨b, ⟨r_b, ⟨hd_b, ⟨P_act, tb⟩⟩⟩⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hcK, hq, hKr, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hP_max, htb_lt, hft_lt, hr_ptr, hq_ptr, hP_ptr⟩ :=
      promoteCommit_setup_bounds hval hrep hcv hb hcK hq
    have hr_lt : bp.r b < 6 * L.K := hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
    have hhd_lt : bp.head b < 6 * L.K := hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
    have := hval.bounds_for_omega
    have := hval.arith_bounds
    have := promotes_bkt4_hd_lt hval hhd_lt
    try simp only [client_simps] at *
    try rw [hrep.bkt_q₀ b hb] at *
  all_goals first
    | exact hval | exact hb | exact hP_max | exact hKr | exact hr_lt | exact hq_ptr | exact hhd_lt
    | exact htb_lt | exact BlockPoolLayout.bktMeta_base_lt hval hb
    | exact BlockPoolLayout.bktMeta_base_fit hval hb | exact BlockPoolLayout.slabOf_idx_lt hb hq
    | exact (BlockPoolLayout.slabOf_idx_lt hb hq).trans hval.hfitSlabOf
    | exact ((Nat.lt_succ_self _).trans hq_ptr)
    | (have hax := promoteCommit_pre_freeTb_aux hval hmem hfr hrep hcv hb hcK hq
       first | exact hax.1 | exact hax.2.symm ▸ hft_lt)
    | omega | fits

private def demoteEndTailProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (b, P_act)) => do
    unresPushProg (L, P_act)
    wrBktMetaProg (L, (L.bktStride * b + 3, 0))

private theorem demoteEndTailProg_framedTriple_abs {w b P_act : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hP : P_act < L.maxBlks)
    (hu : s₀.mem (L.hdrBase + 1) < L.maxBlks) (hb : b < L.M) :
    let u := s₀.mem (L.hdrBase + 1)
    Memory.FramedTriple w s₀ (demoteEndTailProg (L, (b, P_act))) 18
      (L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg)
      (AbsPost L hval s₀
        (Function.update (Function.update (Function.update (Function.update (Function.update
          ((L.packedLayout hval).abs s₀.mem) (.blk (4 * P_act)) 0) (.blk (4 * P_act + 1)) u)
          (.blk (4 * u + 3)) P_act) (.hdr 1) (u + 1)) (.bktMeta (L.bktStride * b + 3)) 0)) := by
  dsimp only [demoteEndTailProg]
  exact ft_abs_seq (unresPushProg_framedTriple_abs hval hwf hfr hP hu) Set.subset_union_left
    Set.subset_union_right fun _ f₁ hw₁ g₁ =>
    ft_wr_on (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr)
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by decide)) (Nat.two_pow_pos _)) g₁

private theorem realizesBounded_demoteEndTail :
    RealizesBounded .exact demoteEndTailProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, P_act)) s => L.Valid w ∧ L.inFrontier s.frontier ∧
        P_act < L.maxBlks ∧ s.mem (L.hdrBase + 1) < L.maxBlks ∧ b < L.M)
      (fun _ _ => 0) := by
  realize [realizesBounded_unresPush, realizesBounded_wrBktMeta] cases ⟨L, ⟨b, P_act⟩⟩
  all_goals
    obtain ⟨hval, hfr, hP, hu, hb⟩ := h
    have := hval.bounds_for_omega
    have := ptr_bounds hval
    first
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 3) (by omega)
    | fits

private def demoteStepProg : BlockPoolLayout × (ℕ × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (L, (b, (c, (hd_b, P_act)))) => do
    let cur' := c - L.K - 1
    let tb ← rdBlkArrProg (L, 4 * P_act + 2)
    bindTailSlotProg (L, (b, ((hd_b + cur') % (6 * L.K), tb * L.K + cur')))
    if 1 < c - L.K then
      wrBktMetaProg (L, (L.bktStride * b + 3, c - 1))
    else
      demoteEndTailProg (L, (b, P_act))

private theorem demoteStep_setup_facts {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hK : bp.K = L.K) (hM : bp.M = L.M)
    (hns : bp.nSide < L.maxBlks * L.K) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) :
    let cur' := bp.actCode b - L.K - 1
    let P_act := bp.actBlk b
    let tb := bp.blkMeta2 P_act
    P_act < L.maxBlks ∧ tb < 8 * L.M ∧ cur' < L.K ∧
      bp.r b < 6 * L.K ∧ bp.head b < 6 * L.K ∧ tb * L.K + cur' < 8 * L.M * L.K ∧
      bp.unresLen < L.maxBlks ∧ bp.blkTag P_act = 2 ∧ bp.actCur b = bp.actCode b - L.K ∧
      bp.actCode b ≤ 2 * L.K := by
  have hb_bp : b < bp.M := hM ▸ hb
  obtain ⟨_, hr_lt, hhd_lt, hc_le, _⟩ := hcv.bkt_bounds b hb_bp
  have hc0 : bp.actCode b ≠ 0 := (hval.K_pos.trans hc_gt).ne'
  obtain ⟨hP_lt, hP_tag, _⟩ := hcv.act_fwd b hb_bp hc0
  obtain ⟨htb_lt, _⟩ := hcv.tbAlloc.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)
  have htb_8M : bp.blkMeta2 (bp.actBlk b) < 8 * L.M :=
    hM ▸ htb_lt.trans_le hcv.tbAlloc.tbHighWater_le_max
  have hbf_lt := hcv.bFull_lt_maxBlks (hK ▸ hns)
  have hc_le' : bp.actCode b ≤ 2 * L.K := hK ▸ hc_le
  have hcur_eq : bp.actCur b = bp.actCode b - L.K := by
    rw [BlockPoolState.actCur_of_val rfl, ite_eq_right hc0, ite_eq_right (hK ▸ hc_gt).not_ge, hK]
  have hlt_8MK : bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1) < 8 * L.M * L.K := by
    have hKpos := hval.K_pos
    stride_omega
  exact ⟨hP_lt.trans hbf_lt, htb_8M, by omega, hK ▸ hr_lt, hK ▸ hhd_lt, hlt_8MK,
    hcv.unresLen_le_bFull.trans_lt hbf_lt, hP_tag, hcur_eq, hc_le'⟩

private structure DemoteStepFields (bp bp' : BlockPoolState) (b : ℕ) : Prop where
  M : bp'.M = bp.M
  K : bp'.K = bp.K
  maxSlabs : bp'.maxSlabs = bp.maxSlabs
  bFull : bp'.bFull = bp.bFull
  q : bp'.q = bp.q
  r : bp'.r = bp.r
  head : bp'.head = bp.head
  slabOf : bp'.slabOf = bp.slabOf
  actBlk : bp'.actBlk = bp.actBlk
  blkMeta2 : bp'.blkMeta2 = bp.blkMeta2
  freeTbTop : bp'.freeTbTop = bp.freeTbTop
  freeTbStack : bp'.freeTbStack = bp.freeTbStack
  tbPhysBlk : bp'.tbPhysBlk = bp.tbPhysBlk
  tailOwnerBkt : bp'.tailOwnerBkt =
    Function.update bp.tailOwnerBkt (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - bp.K - 1)) b
  tailOwnerRing : bp'.tailOwnerRing =
    Function.update bp.tailOwnerRing (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - bp.K - 1))
      ((bp.head b + (bp.actCode b - bp.K - 1)) % (6 * bp.K))
  tailRing : bp'.tailRing = Function.update bp.tailRing b
    (Function.update (bp.tailRing b) ((bp.head b + (bp.actCode b - bp.K - 1)) % (6 * bp.K))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - bp.K - 1)))
  actCode_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b'
  actCode_b : bp'.actCode b = (if 1 < bp.actCode b - bp.K then bp.actCode b - 1 else 0)

private theorem demoteStep_fields {bp : BlockPoolState} {b : ℕ}
    (hK : 0 < bp.K) (hc_gt : bp.K < bp.actCode b) :
    DemoteStepFields bp (bp.actStepOne b).1 b := by
  unfold BlockPoolState.actStepOne
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot]
  by_cases h1 : 1 < bp.actCode b - bp.K
  · rw [ite_eq_left h1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h => by simp [h], by simp [h1]⟩
  · rw [ite_eq_right h1]
    dsimp only [BlockPoolState.unresPush]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h => by simp [h], by simp [h1]⟩

private theorem demoteStep_actCur {L : BlockPoolLayout} {bp : BlockPoolState} {b b' : ℕ}
    (hK : bp.K = L.K) (hKpos : 0 < L.K) (hc_gt : L.K < bp.actCode b) :
    (bp.actStepOne b).1.actCur b' =
      if b' = b then (if 1 < bp.actCode b - L.K then bp.actCode b - L.K - 1 else 0)
      else bp.actCur b' := by
  have hfb := demoteStep_fields (hK.symm ▸ hKpos) (hK ▸ hc_gt)
  by_cases he : b' = b
  · subst he
    rw [ite_eq_left rfl, BlockPoolState.actCur_of_val rfl, hfb.actCode_b, hfb.K, hK]
    by_cases h1 : 1 < bp.actCode b' - L.K
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega : bp.actCode b' - 1 ≠ 0),
        ite_eq_right (by omega : ¬ bp.actCode b' - 1 ≤ L.K)]
      omega
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl]
  · rw [ite_eq_right he]
    exact BlockPoolState.actCur_of_eq hfb.K (hfb.actCode_ne b' he)

private theorem demoteStep_liveTail {w b idx : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hK : bp.K = L.K) (hM : bp.M = L.M)
    (hns : bp.nSide < L.maxBlks * L.K) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b)
    (hi : idx ≠ bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1))
    (hl : (bp.actStepOne b).1.LiveTail idx) :
    bp.LiveTail idx := by
  have hs := demoteStep_setup_facts hval hK hM hns hcv hb hc_gt
  have hfb := demoteStep_fields hcv.K_pos (hK ▸ hc_gt)
  obtain ⟨b', hb', k', hk1, hk2, htr⟩ := hl
  have hrk_lt : k' < bp.r b' := hfb.r ▸ hk2
  have hb'_M : b' < bp.M := hfb.M ▸ hb'
  have hne_pair : b' ≠ b ∨ (bp.head b' + k') % (6 * L.K) ≠
      (bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K) := by
    by_cases he : b' = b
    · subst he
      right
      have hkr' : k' ≠ bp.actCode b' - L.K - 1 := fun hkc => hi (by
        rw [← htr, hfb.tailRing, hfb.head, hfb.K, hK, hkc, Function.update_self,
          Function.update_self])
      exact circOffset_inj (hrk_lt.trans (hK ▸ (hcv.bkt_bounds b' hb'_M).2.1))
        (hs.2.2.1.trans (by omega)) hkr'
    · exact Or.inl he
  rw [demoteStep_actCur hK hval.K_pos hc_gt] at hk1
  have hk_ge : bp.actCur b' ≤ k' := by
    by_cases he : b' = b
    · subst he
      rw [ite_eq_left rfl] at hk1
      have hne_c : k' ≠ bp.actCode b' - L.K - 1 := fun hkc =>
        hne_pair.elim (fun h => h rfl) (fun h => h (by rw [hkc]))
      rw [hs.2.2.2.2.2.2.2.2.1]
      split_ifs at hk1 <;> omega
    · rwa [ite_eq_right he] at hk1
  have htr_old : bp.tailRing b' ((bp.head b' + k') % (6 * bp.K)) = idx := by
    rw [← htr, hfb.head, hfb.K, hfb.tailRing]
    rcases hne_pair with hne_b | hne_rk
    · rw [Function.update_of_ne hne_b]
    · rw [← hK] at hne_rk
      by_cases he : b' = b
      · subst he
        rw [Function.update_self, Function.update_of_ne hne_rk]
      · rw [Function.update_of_ne he]
  exact ⟨b', hb'_M, k', hk_ge, hrk_lt, htr_old⟩

@[local simp] private abbrev demoteStepUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) (b : ℕ) : BlockPoolCell → ℕ :=
  let cur' := bp.actCode b - L.K - 1
  let rk' := (bp.head b + cur') % (6 * L.K)
  let tIdx := bp.blkMeta2 (bp.actBlk b) * L.K + cur'
  let g₁ := Function.update (Function.update (Function.update g₀
    (.tailRing (b * (6 * L.K) + rk')) tIdx) (.tailOwner (2 * tIdx)) b)
    (.tailOwner (2 * tIdx + 1)) rk'
  if 1 < bp.actCode b - L.K then
    Function.update g₁ (.bktMeta (L.bktStride * b + 3)) (bp.actCode b - 1)
  else
    Function.update (Function.update (Function.update (Function.update (Function.update g₁
      (.blk (4 * bp.actBlk b)) 0) (.blk (4 * bp.actBlk b + 1)) bp.unresLen)
      (.blk (4 * bp.unresLen + 3)) (bp.actBlk b)) (.hdr 1) (bp.unresLen + 1))
      (.bktMeta (L.bktStride * b + 3)) 0

private theorem demoteStep_bkt_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (hM : bp.M = L.M) (hK : bp.K = L.K)
    (hns : bp.nSide < L.maxBlks * L.K) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = demoteStepUpd L g₀ bp b) :
    let bp' := (bp.actStepOne b).1
    (∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      g (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j) ∧
    (∀ b' < L.M, ∀ vp < bp'.q b', g (.slabOf (b' * L.maxSlabs + vp)) = bp'.slabOf b' vp) ∧
    (∀ b' < L.M, ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      g (.tailRing (b' * (6 * L.K) + (bp'.head b' + k) % (6 * L.K))) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) := by
  have hs := demoteStep_setup_facts hval hK hM hns hcv hb hc_gt
  have hfb := demoteStep_fields hcv.K_pos (hK ▸ hc_gt)
  refine ⟨a₀.bktMeta_single hval hb (fun _ _ => congrFun hfb.q _) (fun _ _ => congrFun hfb.r _)
      (fun _ _ => congrFun hfb.head _) hfb.actCode_ne (fun _ _ => congrFun hfb.actBlk _)
      (fun _ _ hne => by simp [hg, ite_apply, hne])
      (fun h => by simpa [hg, ite_apply, hfb.q] using h)
      (fun h => by simpa [hg, ite_apply, hfb.r] using h)
      (fun h => by simpa [hg, ite_apply, hfb.head] using h)
      (fun _ => by
        rw [hfb.actCode_b, hK]
        split_ifs with h1 <;> simp [hg, h1])
      (fun _ h => by simpa [hg, ite_apply, hfb.actBlk] using h (hval.K_pos.trans hc_gt).ne'),
    fun b' hb' vp hvp => by
      simpa [hg, ite_apply, hfb.slabOf] using a₀.bkt_slabOf b' hb' vp (hfb.q ▸ hvp),
    fun b' hb' k hk1 hk2 => ?_⟩
  · rw [demoteStep_actCur hK hval.K_pos hc_gt] at hk1
    have hrk_lt := Nat.mod_lt (bp.head b' + k) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    have hrk_b := Nat.mod_lt (bp.head b + (bp.actCode b - L.K - 1))
      (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    rw [hfb.head, hfb.tailRing, hK]
    simp only [hg, demoteStepUpd, ite_apply, Function.update_of_ne, ne_eq, reduceCtorEq,
      ite_self, not_false_eq_true, BlockPoolCell.update_tailRing]
    by_cases he : b' = b
    · subst he
      rw [ite_eq_left rfl] at hk1
      rw [hfb.r] at hk2
      rw [Function.update_self]
      rcases eq_or_ne k (bp.actCode b' - L.K - 1) with rfl | hkc
      · rw [Function.update_self, Function.update_self]
      · have hne_rk := circOffset_inj (hd := bp.head b')
          (hk2.trans (hK ▸ (hcv.bkt_bounds b' (hM ▸ hb')).2.1))
          (hs.2.2.1.trans (by omega)) hkc
        have hsl := BlockPoolLayout.tailRing_slot_inj (b₁ := b') (b₂ := b') hrk_lt hrk_b
          (Or.inr hne_rk)
        have hk_ge : bp.actCur b' ≤ k := by
          rw [hs.2.2.2.2.2.2.2.2.1]
          split_ifs at hk1 <;> omega
        rw [Function.update_of_ne hsl, Function.update_of_ne hne_rk]
        exact a₀.bkt_tailRing b' hb' k hk_ge hk2
    · rw [ite_eq_right he] at hk1
      have hsl := BlockPoolLayout.tailRing_slot_inj hrk_lt hrk_b (Or.inl he)
      rw [Function.update_of_ne hsl, Function.update_of_ne he]
      exact a₀.bkt_tailRing b' hb' k hk1 (hfb.r ▸ hk2)

private theorem demoteStep_hdr_blk_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (hK : bp.K = L.K) (hM : bp.M = L.M)
    (hns : bp.nSide < L.maxBlks * L.K) (hcv : bp.CoreValid) (hb : b < L.M)
    (hc_gt : L.K < bp.actCode b) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = demoteStepUpd L g₀ bp b) :
    let bp' := (bp.actStepOne b).1
    (∀ j < 8, g (.hdr j) = bp'.hdrVal j) ∧
    (∀ P ≤ bp'.bFull, g (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → g (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      g (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, g (.blk (4 * i + 3)) = bp'.unresStack i) ∧
    (∀ i < bp'.freeTbTop, g (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      g (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hs := demoteStep_setup_facts hval hK hM hns hcv hb hc_gt
  have htr_tb : ∀ i, g (.tailRing (6 * L.M * L.K + i)) = g₀ (.tailRing (6 * L.M * L.K + i)) :=
    fun i => by
      have hne := BlockPoolLayout.tailRing_slot_ne_tb (i := i) hb
        (Nat.mod_lt (bp.head b + (bp.actCode b - L.K - 1))
          (Nat.mul_pos (by decide : 0 < 6) hval.K_pos))
      simp [hg, demoteStepUpd, ite_apply, hne]
  dsimp only
  unfold BlockPoolState.actStepOne
  rw [ite_eq_right (hval.K_pos.trans hc_gt).ne', ite_eq_right (hK ▸ hc_gt).not_ge]
  dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot, BlockPoolState.unresPush]
  by_cases h1 : 1 < bp.actCode b - L.K
  · rw [ite_eq_left (hK ▸ h1)]
    have hhdr : ∀ j, g (.hdr j) = g₀ (.hdr j) := fun _ => by simp [hg, demoteStepUpd, h1]
    have hblk : ∀ ix, g (.blk ix) = g₀ (.blk ix) := fun _ => by simp [hg, demoteStepUpd, h1]
    exact ⟨fun j hj => (hhdr j).trans (a₀.hdr j hj),
      fun P hP => ⟨(hblk _).trans (a₀.blkTag P hP), fun hPl => (hblk _).trans (a₀.blkMeta1 P hPl),
        (hblk _).trans (a₀.blkMeta2 P hP)⟩,
      fun i hi => (hblk _).trans (a₀.unresStack i hi),
      fun i hi => (htr_tb (2 * i)).trans (a₀.freeTbStack i hi),
      fun P hP ht => (Nat.add_assoc .. ▸ htr_tb _).trans (a₀.tbPhysBlk P hP ht)⟩
  · rw [ite_eq_right (hK ▸ h1)]
    have hblk : ∀ ix, g (.blk ix) =
        Function.update (Function.update (Function.update (fun i => g₀ (.blk i))
          (4 * bp.actBlk b) 0) (4 * bp.actBlk b + 1) bp.unresLen)
          (4 * bp.unresLen + 3) (bp.actBlk b) ix := fun _ => by
      simp only [hg, demoteStepUpd, ite_eq_right h1, Function.update_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true, BlockPoolCell.update_blk]
    refine ⟨fun j hj => match j, hj, a₀.hdr j hj with
        | 1, _, _ => by simp [hg, demoteStepUpd, h1, BlockPoolState.hdrVal]
        | 0, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 => by
          simpa [hg, demoteStepUpd, h1, BlockPoolState.hdrVal] using h0,
      fun P hP => ⟨(hblk _).trans (by
          rcases eq_or_ne P (bp.actBlk b) with rfl | hne <;>
            first | update_simp using a₀.blkTag P hP | update_simp),
        fun hPl => (hblk _).trans (by
          rcases eq_or_ne P (bp.actBlk b) with rfl | hne <;>
            first | update_simp using a₀.blkMeta1 P hPl | update_simp),
        (hblk _).trans (by update_simp using a₀.blkMeta2 P hP)⟩,
      fun i hi => (hblk _).trans (by
        dsimp only at hi ⊢
        rcases eq_or_ne i bp.unresLen with rfl | hne <;>
          first | update_simp using a₀.unresStack i (by omega) | update_simp),
      fun i hi => (htr_tb (2 * i)).trans (a₀.freeTbStack i hi),
      fun P hP ht => (Nat.add_assoc .. ▸ htr_tb _).trans (a₀.tbPhysBlk P hP
        (if hPe : P = bp.actBlk b then Or.inr (hPe ▸ hs.2.2.2.2.2.2.2.1)
         else by simpa only [Function.update_of_ne hPe] using ht))⟩

private theorem demoteStep_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc_gt : L.K < bp.actCode b)
    (habs : (L.packedLayout hval).abs t.mem =
      demoteStepUpd L ((L.packedLayout hval).abs s₀.mem) bp b) :
    BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hspec := hcv.actStepOne_spec.{0} (hrep.M_eq ▸ hb)
    (fun hcK => False.elim (hc_gt.not_ge (hrep.K_eq ▸ hcK.le)))
  have hfb := demoteStep_fields hcv.K_pos (hrep.K_eq ▸ hc_gt)
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hbkt := demoteStep_bkt_abs hval hrep.M_eq hrep.K_eq hrep.nSide_lt hcv hb hc_gt a₀ habs
  have hhb := demoteStep_hdr_blk_abs hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt a₀ habs
  have hto : ∀ ix, (L.packedLayout hval).abs t.mem (.tailOwner ix) =
      Function.update (Function.update (fun i => (L.packedLayout hval).abs s₀.mem (.tailOwner i))
        (2 * (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1))) b)
        (2 * (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1)) + 1)
        ((bp.head b + (bp.actCode b - L.K - 1)) % (6 * L.K)) ix := fun _ => by
    simp only [habs, demoteStepUpd, ite_apply, Function.update_of_ne, ne_eq, reduceCtorEq,
      ite_self, not_false_eq_true, BlockPoolCell.update_tailOwner]
  have hto_pair : ∀ u, (bp.actStepOne b).1.LiveTail u →
      (L.packedLayout hval).abs t.mem (.tailOwner (2 * u)) = (bp.actStepOne b).1.tailOwnerBkt u ∧
      (L.packedLayout hval).abs t.mem (.tailOwner (2 * u + 1)) =
        (bp.actStepOne b).1.tailOwnerRing u := fun u hu => by
    rw [hto, hto, hfb.tailOwnerBkt, hfb.tailOwnerRing, hrep.K_eq]
    rcases eq_or_ne u (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1)) with rfl | hne
    · exact ⟨by update_simp, by update_simp⟩
    · have hl := demoteStep_liveTail hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt hne hu
      exact ⟨by update_simp using a₀.tailOwnerBkt u hl,
        by update_simp using a₀.tailOwnerRing u hl⟩
  refine ⟨BlockPoolRep.of_absRep hval hwt hspec.coreValid (hfb.M.trans hrep.M_eq)
      (hfb.K.trans hrep.K_eq) (hfb.maxSlabs.trans hrep.maxSlabs_eq) (hspec.nSide ▸ hrep.nSide_lt)
      { hdr := hhb.1, bktMeta := hbkt.1, bkt_slabOf := hbkt.2.1, bkt_tailRing := hbkt.2.2
        blkTag := fun P hP => (hhb.2.1 P hP).1, blkMeta1 := fun P hP => (hhb.2.1 P hP.le).2.1 hP
        blkMeta2 := fun P hP => (hhb.2.1 P hP).2.2, unresStack := hhb.2.2.1
        freeTbStack := hhb.2.2.2.1, tbPhysBlk := hhb.2.2.2.2
        tailOwnerBkt := fun u hu => (hto_pair u hu).1
        tailOwnerRing := fun u hu => (hto_pair u hu).2 },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ _ hs5 hslt => by
      simp [habs, ite_apply, BlockPoolLayout.bktMeta_slot_ne_other (j := 3) (by decide) hs5 hslt]⟩

private theorem demoteStepProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc_gt : L.K < bp.actCode b) :
    let prog := demoteStepProg (L, (b, (bp.actCode b, (bp.head b, bp.actBlk b))))
    Memory.FramedTriple w s₀ prog 32 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hs := demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have a₀ := hrep.to_absRep hval hwf hcv
  have hrk := Nat.mod_lt (bp.head b + (bp.actCode b - L.K - 1))
    (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
  have htb_eq : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.actBlk b + 2) =
      bp.blkMeta2 (bp.actBlk b) :=
    hrep.blkMeta2 (bp.actBlk b) (hcv.act_fwd b (hrep.M_eq ▸ hb) (hval.K_pos.trans hc_gt).ne').1.le
  have hrd := htb_eq ▸ ft_rdBlk hval hfr (by omega : 4 * bp.actBlk b + 2 < 4 * L.maxBlks)
  have hS1 : L.tailRingReg ∪ L.tailOwnerReg ⊆ L.footprint :=
    Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2
  have hS2 : L.hdrReg ∪ L.blkReg ∪ L.bktMetaReg ⊆ L.footprint :=
    Set.union_subset (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1) L.reg_sub_fp.2.1
  dsimp only [demoteStepProg]
  refine Memory.FramedTriple.call_eq (c₂ := 30) hrd (Set.empty_subset _)
    ((ft_abs_seq (c₂ := 18) (bindTailSlotProg_framedTriple_abs hval hwf hfr hb hrk
      hs.2.2.2.2.2.1) hS1 Set.Subset.rfl fun s₁ f₁ hw₁ g₁ => ?_).mono le_rfl
      fun _ _ ⟨hr, ft, hwt, g⟩ =>
        let ⟨hrep', hbmo⟩ := demoteStep_rep_of_abs hval hwf hwt hrep hcv hb hc_gt g
        ⟨hr, ft, hwt, hrep', hbmo⟩)
  by_cases hc1 : 1 < bp.actCode b - L.K
  · rw [ite_eq_left hc1]
    have hlt_cap := lt_of_lt_of_le (Nat.sub_lt (hval.K_pos.trans hc_gt) (by decide : 0 < 1))
      (le_trans hs.2.2.2.2.2.2.2.2.2 hval.arith_bounds.2.2.1)
    simpa only [demoteStepUpd, ite_eq_left hc1] using
      ((ft_wr_on (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr)
        (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by decide)) hlt_cap) g₁).frame_mono
        L.reg_sub_fp.2.1).mono (by decide) fun _ _ h => h
  · rw [ite_eq_right hc1]
    have hu1 : s₁.mem (L.hdrBase + 1) = bp.unresLen :=
      L.hdr_eq_of_abs hval hw₁ (by decide)
        (by simpa [g₁, BlockPoolState.hdrVal] using a₀.hdr 1 (by decide))
    simpa only [demoteStepUpd, ite_eq_right hc1, g₁, hu1] using
      (demoteEndTailProg_framedTriple_abs hval hw₁ (f₁ ▸ hfr) hs.1
        (hu1 ▸ hs.2.2.2.2.2.2.1) hb).frame_mono hS2

private theorem demoteStep_pre_end_aux {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc_gt : L.K < bp.actCode b) :
    let cur' := bp.actCode b - L.K - 1
    let rk' := (bp.head b + cur') % (6 * L.K)
    let tIdx := bp.blkMeta2 (bp.actBlk b) * L.K + cur'
    let s1 := (Memory.spec 0).clientState s (bindTailSlotProg (L, (b, (rk', tIdx))))
    s1.mem (L.hdrBase + 1) < L.maxBlks := by
  have hs := demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have a₀ := hrep.to_absRep hval hwf hcv
  have hrk := Nat.mod_lt (bp.head b + (bp.actCode b - L.K - 1))
    (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
  obtain ⟨_, _, hw1, g1⟩ := (framedTriple_iff_realization.mp
    (bindTailSlotProg_framedTriple_abs hval hwf hfr hb hrk hs.2.2.2.2.2.1)).2.2.2
  have hu1 := L.hdr_eq_of_abs hval hw1 (j := 1) (v := bp.unresLen) (by decide)
    (by simpa [g1, BlockPoolState.hdrVal] using a₀.hdr 1 (by decide))
  dsimp only
  rw [hu1]
  exact hs.2.2.2.2.2.2.1

private theorem realizesBounded_demoteStep :
    RealizesBounded .exact demoteStepProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (c, (hd_b, P_act)))) s =>
        ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
          b < L.M ∧ L.K < bp.actCode b ∧ c = bp.actCode b ∧ hd_b = bp.head b ∧
          P_act = bp.actBlk b)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_bindTailSlot,
    realizesBounded_wrBktMeta, realizesBounded_demoteEndTail] cases ⟨L, ⟨b, ⟨c, ⟨hd_b, P_act⟩⟩⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc_gt, rfl, rfl, rfl⟩ := h
    have hs := demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
    have htb_eq : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.actBlk b + 2) =
        bp.blkMeta2 (bp.actBlk b) :=
      hrep.blkMeta2 (bp.actBlk b) (hcv.act_fwd b (hrep.M_eq ▸ hb) (hval.K_pos.trans hc_gt).ne').1.le
    have := hval.realize_bounds
    have := hs.1
    have := hs.2.1
    have := hs.2.2.2.1
    have := hs.2.2.2.2.1
    have := hs.2.2.2.2.2.1
    have := hs.2.2.2.2.2.2.2.2.2
    simp only [client_simps, htb_eq] at *
  all_goals first
    | exact hval | exact hb | exact hfr | exact hs.1
    | exact Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | exact demoteStep_pre_end_aux hval hmem hfr hrep hcv hb hc_gt | fits | omega

private theorem promoteMid_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid)
    (hcv' : (bp₁.promoteMidState b).CoreValid) (hb : b < L.M) (hc0 : bp₁.actCode b ≠ 0)
    (hc_lt : bp₁.actCode b < L.K)
    (habs : (L.packedLayout hval).abs t.mem =
      Function.update ((L.packedLayout hval).abs s₀.mem) (.bktMeta (L.bktStride * b + 3))
        (bp₁.actCode b + 1)) :
    BlockPoolRep L (bp₁.promoteMidState b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hcur_le : bp₁.actCur b ≤ (bp₁.promoteMidState b).actCur b := by
    rw [BlockPoolState.actCur_of_val rfl, BlockPoolState.actCur_of_val rfl]
    simp only [BlockPoolState.promoteMidState, Function.update_self]
    rw [hrep.K_eq, ite_eq_right hc0, ite_eq_left hc_lt.le,
      ite_eq_right (Nat.add_one_ne_zero _), ite_eq_left (Nat.succ_le_of_lt hc_lt)]
    omega
  have hcur_ne : ∀ b', b' ≠ b → (bp₁.promoteMidState b).actCur b' = bp₁.actCur b' := fun b' he =>
    BlockPoolState.actCur_of_eq rfl (by simp [BlockPoolState.promoteMidState, he])
  have hcur_b' : ∀ b' k, (bp₁.promoteMidState b).actCur b' ≤ k → bp₁.actCur b' ≤ k :=
    fun b' _ hk => if he : b' = b then he ▸ hcur_le.trans (he ▸ hk) else hcur_ne b' he ▸ hk
  have hlive : ∀ u, (bp₁.promoteMidState b).LiveTail u → bp₁.LiveTail u :=
    fun _ ⟨b', hb', k', hk1, hk2, htr⟩ => ⟨b', hb', k', hcur_b' b' k' hk1, hk2, htr⟩
  have hne_bm : ∀ {c : BlockPoolCell}, c ≠ .bktMeta (L.bktStride * b + 3) →
      (L.packedLayout hval).abs t.mem c = (L.packedLayout hval).abs s₀.mem c :=
    fun hc => (congrFun habs _).trans (Function.update_of_ne hc ..)
  refine ⟨BlockPoolRep.of_absRep hval hwt hcv' hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hrep.nSide_lt
      { hdr := fun j hj => (hne_bm (by simp)).trans (a₀.hdr j hj)
        bktMeta := a₀.bktMeta_single hval hb (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ h => Function.update_of_ne h ..) (fun _ _ => rfl)
          (fun _ _ hne => by simp [habs, hne])
          (fun h => (hne_bm (by simp)).trans h) (fun h => (hne_bm (by simp)).trans h)
          (fun h => (hne_bm (by simp)).trans h)
          (fun _ => by simp [habs, BlockPoolState.promoteMidState])
          (fun _ h => (hne_bm (by simp)).trans (h hc0))
        bkt_slabOf := fun b' hb' vp hvp => (hne_bm (by simp)).trans (a₀.bkt_slabOf b' hb' vp hvp)
        bkt_tailRing := fun b' hb' k hk1 hk2 =>
          (hne_bm (by simp)).trans (a₀.bkt_tailRing b' hb' k (hcur_b' b' k hk1) hk2)
        blkTag := fun P hP => (hne_bm (by simp)).trans (a₀.blkTag P hP)
        blkMeta1 := fun P hP => (hne_bm (by simp)).trans (a₀.blkMeta1 P hP)
        blkMeta2 := fun P hP => (hne_bm (by simp)).trans (a₀.blkMeta2 P hP)
        unresStack := fun i hi => (hne_bm (by simp)).trans (a₀.unresStack i hi)
        freeTbStack := fun i hi => (hne_bm (by simp)).trans (a₀.freeTbStack i hi)
        tbPhysBlk := fun P hP ht => (hne_bm (by simp)).trans (a₀.tbPhysBlk P hP ht)
        tailOwnerBkt := fun u hu => (hne_bm (by simp)).trans (a₀.tailOwnerBkt u (hlive u hu))
        tailOwnerRing := fun u hu => (hne_bm (by simp)).trans (a₀.tailOwnerRing u (hlive u hu)) },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ _ hs5 hslt =>
      hne_bm (by simp [BlockPoolLayout.bktMeta_slot_ne_other (j := 3) (by decide) hs5 hslt])⟩

private def promoteStepProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, (b, (c, (r_b, (hd_b, P_act))))) => do
    let cur := c - 1
    if r_b ≤ cur then
      pure (0, (0, 0))
    else
      let tb ← rdBlkArrProg (L, 4 * P_act + 2)
      let t_cur ← rdTailRingIdxProg (L, b * (6 * L.K) + (hd_b + cur) % (6 * L.K))
      let osw ← swapTailCoordsProg (L, (t_cur, tb * L.K + cur))
      if cur + 1 < L.K then
        wrBktMetaProg (L, (L.bktStride * b + 3, c + 1))
        pure osw
      else
        promoteCommitProg (L, (b, (r_b, (hd_b, (P_act, tb)))))
        pure osw

private theorem promoteStep_live_facts {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ L.K)
    (hcur_r : bp.actCode b - 1 < bp.r b) :
    let cur := bp.actCode b - 1
    let t_cur := bp.tailRing b ((bp.head b + cur) % (6 * L.K))
    let t_act := bp.blkMeta2 (bp.actBlk b) * L.K + cur
    bp.actBlk b < L.maxBlks ∧ bp.blkMeta2 (bp.actBlk b) < 8 * L.M ∧ bp.LiveTail t_cur ∧
      bp.LiveTail t_act ∧ t_act < 8 * L.M * L.K ∧
      readPacked L.blkBase L.ptrBits L.w m (4 * bp.actBlk b + 2) = bp.blkMeta2 (bp.actBlk b) ∧
      readPacked L.tailRingBase L.ptrBits L.w m (b * (6 * L.K) + (bp.head b + cur) % (6 * L.K)) =
        t_cur := by
  have hK := hrep.K_eq
  have hbf := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hcv.act_fwd b (hrep.M_eq ▸ hb) hc0
  obtain ⟨htb_lt, _⟩ := hcv.tbAlloc.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)
  have htb_8M : bp.blkMeta2 (bp.actBlk b) < 8 * L.M :=
    hrep.M_eq ▸ htb_lt.trans_le hcv.tbAlloc.tbHighWater_le_max
  have hcur_eq : bp.actCur b = bp.actCode b - 1 := by
    rw [BlockPoolState.actCur_of_val rfl, ite_eq_right hc0, ite_eq_left (hK ▸ hcK)]
  have hl_cur : bp.LiveTail (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K))) :=
    ⟨b, hrep.M_eq ▸ hb, bp.actCode b - 1, hcur_eq.le, hcur_r, hK ▸ rfl⟩
  have hl_act : bp.LiveTail (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1)) := by
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hcv.tail_bwd (bp.actBlk b) hP_lt.le (bp.actCode b - 1)
      (by omega) (Or.inl hP_lt) (Or.inr ⟨hP_tag, by rw [hP_m1, hcur_eq]⟩)
    refine ⟨_, hbo, _, hge, hlt', ?_⟩
    rw [← hK, add_circOffset_mod hrko]
    exact htr
  have hlt_8MK := hcv.liveTail_lt hl_act
  rw [hrep.M_eq, hK] at hlt_8MK
  exact ⟨hP_lt.trans hbf, htb_8M, hl_cur, hl_act, hlt_8MK,
    hrep.blkMeta2 (bp.actBlk b) hP_lt.le,
    hrep.bkt_tailRing b hb (bp.actCode b - 1) hcur_eq.le hcur_r⟩

private theorem promoteStep_after_swap_ft {w b c r_b hd_b P_act tb : ℕ} {r1 : ℕ × (ℕ × ℕ)}
    {L : BlockPoolLayout} {bp₁ : BlockPoolState} {osw : Option PhysSwap} {s1 : Memory.State}
    (hval : L.Valid w) (hw1 : Memory.WellFormed w s1) (hfr1 : L.inFrontier s1.frontier)
    (hrep1 : BlockPoolRep L bp₁ s1.mem) (hcv1 : bp₁.CoreValid)
    (hcv' : (if c - 1 + 1 < L.K then bp₁.promoteMidState b
      else bp₁.promoteCommitState b).CoreValid)
    (hb : b < L.M) (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b ≤ L.K)
    (hprom_q : bp₁.actCode b = L.K → bp₁.q b < L.maxSlabs)
    (hc_eq : c = bp₁.actCode b) (hr_eq : r_b = bp₁.r b) (hhd_eq : hd_b = bp₁.head b)
    (hP_eq : P_act = bp₁.actBlk b) (htb_eq : tb = bp₁.blkMeta2 (bp₁.actBlk b))
    (hr1 : r1 = encOptSwap osw) :
    let prog : Memory.Prog (ℕ × (ℕ × ℕ)) :=
      if c - 1 + 1 < L.K then wrBktMetaProg (L, (L.bktStride * b + 3, c + 1)) *> pure r1
      else promoteCommitProg (L, (b, (r_b, (hd_b, (P_act, tb))))) *> pure r1
    Memory.FramedTriple w s1 prog 36 L.footprint fun r t =>
      r = encOptSwap osw ∧ t.frontier = s1.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (if c - 1 + 1 < L.K then BlockPoolState.promoteMidState bp₁ b
        else BlockPoolState.promoteCommitState bp₁ b) t.mem ∧ L.BktMetaOtherFrame s1.mem t.mem := by
  subst hc_eq hr_eq hhd_eq hP_eq htb_eq
  dsimp only
  by_cases hmid : bp₁.actCode b - 1 + 1 < L.K
  · rw [ite_eq_left hmid] at hcv'
    rw [ite_eq_left hmid, ite_eq_left hmid]
    have := hval.K_pos
    have hlt_cap : bp₁.actCode b + 1 < 2 ^ L.ptrBits :=
      lt_of_lt_of_le (by omega : bp₁.actCode b + 1 < 2 * L.K) hval.arith_bounds.2.2.1
    obtain ⟨_, t, -, -, hw2, -, _, f2, hwt, g2⟩ := (ft_wrBktMeta_abs hval hw1 hfr1
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by decide)) hlt_cap).exists_eq
    have ⟨hrep', hbmo⟩ := promoteMid_rep_of_abs hval hw1 hwt hrep1 hcv1 hcv' hb hc0 (by omega) g2
    change Memory.FramedTriple w s1 (_ >>= fun _ => pure r1) _ _ _
    framed_triple
    exact L.reg_sub_fp.2.1
  · rw [ite_eq_right hmid] at hcv'
    rw [ite_eq_right hmid, ite_eq_right hmid]
    have hc_eq : bp₁.actCode b = L.K := by omega
    obtain ⟨_, t, -, -, hpc, -, _, f2, hwt, hrep', hbmo⟩ :=
      (promoteCommitProg_framedTriple hval hw1 hfr1 hrep1 hcv1 hcv' hb hc_eq
        (hprom_q hc_eq)).exists_eq
    change Memory.FramedTriple w s1 (_ >>= fun _ => pure r1) _ _ _
    framed_triple
    exact Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset
      L.reg_sub_fp.1 L.reg_sub_fp.2.1) L.reg_sub_fp.2.2.1) L.reg_sub_fp.2.2.2.2.1)
      L.reg_sub_fp.2.2.2.1

private theorem promoteStepProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ L.K)
    (hprom_q : bp.actCode b = L.K → bp.q b < L.maxSlabs) :
    let prog := promoteStepProg (L, (b, (bp.actCode b, (bp.r b, (bp.head b, bp.actBlk b)))))
    Memory.FramedTriple w s₀ prog 84 L.footprint fun r t =>
      r = encOptSwap (bp.actStepOne b).2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have hK := hrep.K_eq
  have hrk_lt : (bp.head b + (bp.actCode b - 1)) % (6 * L.K) < 6 * L.K :=
    Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
  unfold promoteStepProg
  dsimp only
  by_cases hr_le : bp.r b ≤ bp.actCode b - 1
  · rw [ite_eq_left hr_le]
    unfold BlockPoolState.actStepOne
    rw [ite_eq_right hc0, ite_eq_left (hK ▸ hcK), ite_eq_left hr_le]
    framed_triple
    exact ⟨rfl, rfl, hwf, hrep, BlockPoolLayout.BktMetaOtherFrame.refl L _⟩
  · rw [ite_eq_right hr_le]
    have hcur_r : bp.actCode b - 1 < bp.r b := Nat.lt_of_not_le hr_le
    have hf := promoteStep_live_facts hrep hcv hb hc0 hcK hcur_r
    have hP_max := hf.1
    have hrd1 := hf.2.2.2.2.2.1 ▸ ft_rdBlk hval hfr (by omega)
    have hrd2 := (show readPacked L.tailRingBase L.ptrBits L.w s₀.mem
        (b * (6 * L.K) + (bp.head b + (bp.actCode b - 1)) % (6 * L.K)) = _ from
      hf.2.2.2.2.2.2) ▸ ft_rdTailRing hval hfr (BlockPoolLayout.tailRing_idx_lt hb hrk_lt)
    obtain ⟨r1, s1, -, -, hsw, hm1, hr1, f1, hw1, hrep1⟩ :=
      (swapTailCoordsProg_framedTriple hval hwf hfr hrep hcv hf.2.2.1 hf.2.2.2.1).exists_eq
    have hm1_bmo := BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
      (Disjoint.union_left hd.2.1.2.1.symm hd.2.1.2.2.2.symm) hm1
    have hcv1 := (hcv.swapTailCoords_coreValid hf.2.2.1 hf.2.2.2.1).1
    have huf := bp.swapTailCoords_unchanged
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K)))
      (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1))
    rcases hsw_eq : bp.swapTailCoords _ _ with ⟨bp₁, osw⟩
    rw [hsw_eq] at hcv1 huf hr1 hrep1
    have hcK' : bp.actCode b ≤ bp.K := hK ▸ hcK
    have hact_eq : bp.actStepOne b =
        (if bp.actCode b - 1 + 1 < L.K then bp₁.promoteMidState b else bp₁.promoteCommitState b,
          osw) := by
      unfold BlockPoolState.actStepOne
      rw [ite_eq_right hc0, ite_eq_left hcK', ite_eq_right hr_le]
      dsimp only
      rw [hK, hsw_eq]
      split_ifs <;> rfl
    have hcv_if : (if bp.actCode b - 1 + 1 < L.K then bp₁.promoteMidState b
        else bp₁.promoteCommitState b).CoreValid := by
      have h : (bp.actStepOne b).1.CoreValid := (hcv.actStepOne_spec.{0} (hrep.M_eq ▸ hb)
        (fun h => hrep.maxSlabs_eq ▸ hprom_q (hK ▸ h))).coreValid
      rw [hact_eq] at h
      exact h
    rw [hact_eq]
    obtain ⟨r2, t, -, -, haft, -, hr2, f2, hwt, hrep', hbmo2⟩ :=
      (promoteStep_after_swap_ft hval hw1 (f1 ▸ hfr) hrep1 hcv1 hcv_if hb
        ((congrFun huf.actCode.symm b) ▸ hc0) ((congrFun huf.actCode.symm b) ▸ hcK)
        (fun h => (congrFun huf.q.symm b) ▸ hprom_q ((congrFun huf.actCode b) ▸ h))
        (congrFun huf.actCode.symm b) (congrFun huf.r.symm b) (congrFun huf.head.symm b)
        (congrFun huf.actBlk.symm b) (by rw [huf.blkMeta2, huf.actBlk]) hr1).exists_eq
    framed_triple
    · exact Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2
    · split_ifs at hrep' ⊢ <;> exact ⟨hr2, f2.trans f1, hwt, hrep', hm1_bmo.trans hbmo2⟩

private theorem promoteStep_pre_after_swap_aux {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ L.K)
    (hcur_r : bp.actCode b - 1 < bp.r b) (hprom_q : bp.actCode b = L.K → bp.q b < L.maxSlabs) :
    let t_cur := bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K))
    let t_act := bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1)
    let s1 := (Memory.spec 0).clientState s (swapTailCoordsProg (L, (t_cur, t_act)))
    let osw := (Memory.spec 0).clientResult s (swapTailCoordsProg (L, (t_cur, t_act)))
    L.inFrontier s1.frontier ∧ Fits w osw.1 ∧ Fits w osw.2.1 ∧ Fits w osw.2.2 ∧
      (bp.actCode b = L.K → PromoteCommitMetaPre w
        (L, (b, (bp.r b, (bp.head b, (bp.actBlk b, bp.blkMeta2 (bp.actBlk b)))))) s1) := by
  let t_cur := bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K))
  let t_act := bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1)
  have hf := promoteStep_live_facts hrep hcv hb hc0 hcK hcur_r
  obtain ⟨hr1, f1, _, hrep1⟩ := (framedTriple_iff_realization.mp
    (swapTailCoordsProg_framedTriple hval hwf hfr hrep hcv hf.2.2.1 hf.2.2.2.1)).2.2.2
  have hcv1 := (hcv.swapTailCoords_coreValid hf.2.2.1 hf.2.2.2.1).1
  have hsw_lt := (hcv.swapTailCoords_spec.{0} hf.2.2.1 hf.2.2.2.1).2.1
  have huf := bp.swapTailCoords_unchanged t_cur t_act
  have hfr1 : L.inFrontier
      ((Memory.spec 0).clientState s (swapTailCoordsProg (L, (t_cur, t_act)))).frontier :=
    f1.symm ▸ hfr
  have hfit_n : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
  have hfit_osw : Fits w (encOptSwap (bp.swapTailCoords t_cur t_act).2).1 ∧
      Fits w (encOptSwap (bp.swapTailCoords t_cur t_act).2).2.1 ∧
      Fits w (encOptSwap (bp.swapTailCoords t_cur t_act).2).2.2 := by
    cases hsw : (bp.swapTailCoords t_cur t_act).2 with
    | none => exact ⟨Nat.two_pow_pos w, Nat.two_pow_pos w, Nat.two_pow_pos w⟩
    | some sw =>
      exact ⟨hval.arith_bounds.2.2.2.2.2.2.2, (hsw_lt sw hsw).1.trans hfit_n,
        (hsw_lt sw hsw).2.trans hfit_n⟩
  refine ⟨hfr1, hr1 ▸ hfit_osw.1, hr1 ▸ hfit_osw.2.1, hr1 ▸ hfit_osw.2.2, fun hc_eq => ?_⟩
  · have := hval.hK
    have hr_le : L.K ≤ (bp.swapTailCoords t_cur t_act).1.r b := by
      rw [congrFun huf.r b]
      omega
    exact ⟨(bp.swapTailCoords t_cur t_act).1, hval, hfr1, hrep1, hcv1, hb,
      (congrFun huf.actCode.symm b) ▸ hc_eq, (congrFun huf.q.symm b) ▸ hprom_q hc_eq,
      hr_le, congrFun huf.r.symm b, congrFun huf.head.symm b,
      congrFun huf.actBlk.symm b, by rw [huf.blkMeta2, huf.actBlk]⟩

private theorem realizesBounded_promoteStep :
    RealizesBounded .exact promoteStepProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (b, (c, (r_b, (hd_b, P_act))))) s =>
        ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
          b < L.M ∧ bp.actCode b ≠ 0 ∧ bp.actCode b ≤ L.K ∧
          c = bp.actCode b ∧ r_b = bp.r b ∧ hd_b = bp.head b ∧ P_act = bp.actBlk b ∧
          (bp.actCode b = L.K → bp.q b < L.maxSlabs))
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_rdTailRingIdx,
    realizesBounded_swapTailCoords, realizesBounded_wrBktMeta,
    realizesBounded_promoteCommit] cases ⟨L, ⟨b, ⟨c, ⟨r_b, ⟨hd_b, P_act⟩⟩⟩⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hcK, rfl, rfl, rfl, rfl, hprom_q⟩ := h
    have hK := hrep.K_eq
    have := hK ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
    have := hK ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
    have hrk_lt := Nat.mod_lt (bp.head b + (bp.actCode b - 1))
      (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    have := hval.realize_bounds
    have := BlockPoolLayout.tailRing_idx_lt hb hrk_lt
    try simp only [client_simps] at *
  all_goals first
    | exact hval | fits | omega
    | (have hcur_r : bp.actCode b - 1 < bp.r b := by omega
       have hf := promoteStep_live_facts hrep hcv hb hc0 hcK hcur_r
       simp only [hf.2.2.2.2.2.1, hf.2.2.2.2.2.2] at *
       have hax := promoteStep_pre_after_swap_aux hval hmem hfr hrep hcv hb hc0 hcK hcur_r hprom_q
       first
       | exact ⟨bp, hval, hfr, hrep, hcv, hf.2.2.1, hf.2.2.2.1⟩
       | exact hax.2.2.2.2 (by omega)
       | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
       | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
       | (have := hrep.M_eq ▸ hK ▸ hcv.liveTail_lt (hK ▸ hf.2.2.1)
          have : 6 * L.M * L.K ≤ L.tailRingCap := Nat.le_add_right _ _
          have := hf.1
          have := hf.2.1
          have := hf.2.2.2.2.1
          first | fits | omega))

/-- Compile one active promotion/demotion job step `bp.actStepOne b` (`cost ≤ 92`). -/
def actStepOneProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, b) => do
    let c ← rdBktMetaProg (L, L.bktStride * b + 3)
    if c = 0 then
      pure (0, (0, 0))
    else
      let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
      let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
      let P_act ← rdBktMetaProg (L, L.bktStride * b + 4)
      if c ≤ L.K then
        promoteStepProg (L, (b, (c, (r_b, (hd_b, P_act)))))
      else
        demoteStepProg (L, (b, (c, (hd_b, P_act))))
        pure (0, (0, 0))

/-- Unconditional query-cost lower bound `1 ≤ memoryCost` for `actStepOneProg`. -/
theorem memoryCost_actStepOneProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (actStepOneProg x) s := by
  rcases x with ⟨L, b⟩
  unfold actStepOneProg rdBktMetaProg readPackedGenProg
  rw [memoryCost_bind', memoryCost_readPackedProg]
  exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right 2 _)

/-- Safety precondition for `actStepOneProg` realization. -/
@[expose] def ActStepOneMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
      b < L.M ∧ (bp.actCode b = L.K → bp.q b < L.maxSlabs)

/-- `FramedTriple` specification for `actStepOneProg` (`cost ≤ 92`, preserving `BktMetaOtherFrame`
and `frontier`). -/
theorem actStepOneProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hprom_q : bp.actCode b = L.K → bp.q b < L.maxSlabs) :
    Memory.FramedTriple w s₀ (actStepOneProg (L, b)) 92 L.footprint fun r t =>
      r = encOptSwap (bp.actStepOne b).2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hr_c := (hrep.bkt_actCode b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega))
  unfold actStepOneProg
  by_cases hc0 : bp.actCode b = 0
  · unfold BlockPoolState.actStepOne
    rw [ite_eq_left hc0]
    framed_triple [hc0]
    exact ⟨rfl, rfl, hwf, hrep, BlockPoolLayout.BktMetaOtherFrame.refl L _⟩
  · have hr_r := (hrep.bkt_r b hb) ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
    have hr_hd := (hrep.bkt_head b hb) ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
    have hr_P := (hrep.bkt_actBlk b hb hc0) ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4) (by omega))
    by_cases hcK : bp.actCode b ≤ L.K
    · obtain ⟨_, _, -, -, hps, -, hpost⟩ :=
        (promoteStepProg_framedTriple hval hwf hfr hrep hcv hb hc0 hcK hprom_q).exists_eq
      framed_triple [hc0, hcK]
    · obtain ⟨_, t, -, -, hds, -, _, ft, hwt, hrep', hbmo⟩ :=
        (demoteStepProg_framedTriple hval hwf hfr hrep hcv hb (lt_of_not_ge hcK)).exists_eq
      rcases hst : bp.actStepOne b with ⟨bp', osw⟩
      have hosw : osw = none := by
        unfold BlockPoolState.actStepOne at hst
        rw [ite_eq_right hc0, ite_eq_right (hrep.K_eq ▸ hcK)] at hst
        dsimp only at hst
        split_ifs at hst <;> exact (Prod.mk.inj hst).2.symm
      subst hosw
      framed_triple [hc0, hcK, SeqRight.seqRight]
      refine ⟨rfl, ft, hwt, ?_, hbmo⟩
      rw [hst] at hrep'
      exact hrep'

/-- Parameter-free `RealizesBounded .exact` certificate for `actStepOneProg`. -/
theorem realizesBounded_actStepOne :
    RealizesBounded .exact actStepOneProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) ActStepOneMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_promoteStep,
    realizesBounded_demoteStep] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hprom_q⟩ := h
    have := hval.realize_bounds
    try simp only [client_simps, hrep.bkt_actCode b hb] at *
  all_goals first
    | exact hval
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | (simp only [hrep.bkt_r b hb, hrep.bkt_head b hb,
          hrep.bkt_actBlk b hb (by omega : bp.actCode b ≠ 0)] at *
       first
       | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, by omega, rfl, rfl, rfl, rfl, hprom_q⟩
       | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, rfl, rfl, rfl⟩)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
