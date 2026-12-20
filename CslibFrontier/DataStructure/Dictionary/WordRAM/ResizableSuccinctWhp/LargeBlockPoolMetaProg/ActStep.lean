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
open Cslib.DataStructure.Memory (FramedTriple)
open Function (update_apply update_self update_of_ne)
open BlockPoolLayout (bktMeta_base_lt bktMeta_base_fit bktMeta_idx_lt bktMeta_idx_fit
  bktMeta_slot_ne_other slabOf_idx_lt slabOf_idx_inj tailRing_idx_lt tailRing_slot_inj
  tailRing_slot_ne_tb BktMetaOtherFrame rdBlkMeta2)
open BlockPoolState (hdrVal actCur actCur_of_eq promoteCommitState freeTb actStepOne
  demoteStepBase bindTailSlot unresPush promoteMidState)
open scoped BlockPoolCell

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
    have := And.intro hval.realize_bounds
      (Nat.mod_lt (hd_b + L.K) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos))
    first
    | exact bktMeta_base_lt hval hb | exact bktMeta_base_fit hval hb
    | exact bktMeta_idx_lt hval hb (by omega) | exact bktMeta_idx_fit hval hb (by omega)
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
  have hidx := fun j hj => bktMeta_idx_lt hval hb (j := j) hj
  dsimp only [promoteCommitBkt4Prog]
  exact ft_abs_wr (ft_wrBktMeta_abs hval hwf hfr (hidx 0 (by decide)) hq_ptr) rfl .rfl .rfl
    fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr) (hidx 1 (by decide)) hr) g₁ .rfl .rfl
      fun _ f₂ hw₂ g₂ =>
      ft_abs_wr (ft_wrBktMeta_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) (hidx 2 (by decide))
          ((Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)).trans_le (ptr_bounds hval).2.2.1))
        g₂ .rfl .rfl fun _ f₃ hw₃ g₃ =>
        ft_wr_on (ft_wrBktMeta_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) (hidx 3 (by decide))
          (Nat.two_pow_pos _)) g₃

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

private theorem promoteCommit_liveTail {w b idx : ℕ} {L : BlockPoolLayout} {bp₁ : BlockPoolState}
    (hval : L.Valid w) (hK : bp₁.K = L.K) (hcK : bp₁.actCode b = L.K)
    (hl : (bp₁.promoteCommitState b).LiveTail idx) :
    bp₁.LiveTail idx := by
  obtain ⟨b', hb', k, hk1, hk2, htr⟩ := hl
  by_cases he : b' = b
  · subst he
    have := hval.K_pos
    simp only [promoteCommitState, freeTb, update_self, Nat.mod_add_mod, Nat.add_assoc] at hk2 htr
    exact ⟨b', hb', bp₁.K + k, by grind [actCur], by omega, htr⟩
  · simp only [promoteCommitState, freeTb, update_of_ne he] at hk2 htr
    exact ⟨b', hb', k, actCur_of_eq (bp := bp₁.promoteCommitState b) (bp' := bp₁) (b' := b') rfl
      (by simp [promoteCommitState, freeTb, he]) ▸ hk1, hk2, htr⟩

private theorem promoteCommit_setup_bounds {w b : ℕ} {L : BlockPoolLayout}
    {bp₁ : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp₁ s₀.mem) (hcv : bp₁.CoreValid) (hb : b < L.M)
    (hcK : bp₁.actCode b = L.K) (hq : bp₁.q b < L.maxSlabs) :
    bp₁.actBlk b < L.maxBlks ∧ bp₁.blkMeta2 (bp₁.actBlk b) < 8 * L.M ∧
      bp₁.freeTbTop < 8 * L.M ∧ bp₁.r b - L.K < 2 ^ L.ptrBits ∧
      bp₁.q b + 1 < 2 ^ L.ptrBits ∧ bp₁.actBlk b < 2 ^ L.ptrBits := by
  have hpb := ptr_bounds hval
  have hK_pos := hval.K_pos
  have hb_bp : b < bp₁.M := hrep.M_eq ▸ hb
  obtain ⟨hP_lt, hP_tag2, _⟩ := hcv.act_fwd b hb_bp (by omega)
  have hP_max := hP_lt.trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt))
  exact ⟨hP_max, hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ hP_lt.le (Or.inr hP_tag2)).1.trans_le
      hcv.tbAlloc.tbHighWater_le_max, hrep.M_eq ▸ hcv.freeTb_push_lt hP_lt.le (Or.inr hP_tag2),
    ((Nat.sub_le _ _).trans_lt (hrep.K_eq ▸ (hcv.bkt_bounds b hb_bp).2.1)).trans_le hpb.2.2.1,
    Nat.lt_of_le_of_lt (by omega : bp₁.q b + 1 ≤ L.maxSlabs) hpb.2.2.2.2.2.1,
    hP_max.trans_le hpb.2.2.2.2.2.2.1⟩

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
  have hK := hrep.K_eq
  refine ⟨BlockPoolRep.of_absRep hval hwt hcv' hrep.M_eq hK hrep.maxSlabs_eq hrep.nSide_lt
      (habs ▸ ?_),
    BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      have hne := fun j hj => bktMeta_slot_ne_other (b' := b') (b := b) (j := j) hj hs5 hslt
      simp [habs, hne, show L.bktStride * b' + s ≠ L.bktStride * b from hne 0 (by decide)]⟩
  dsimp only [promoteCommitState, freeTb]
  constructor
  case hdr =>
    intro j hj
    match j, hj, a₀.hdr j hj with
    | 3, _, _ => simp [hdrVal]
    | 0, _, h0 | 1, _, h0 | 2, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 =>
      simpa [hdrVal] using h0
  case bktMeta =>
    exact a₀.bktMeta_single hval hb (fun _ h => update_of_ne h ..) (fun _ h => update_of_ne h ..)
      (fun _ h => update_of_ne h ..) (fun _ h => update_of_ne h ..) (fun _ _ => rfl)
      (fun _ _ hne => by simp [hne, show _ ≠ L.bktStride * b from hne 0 (by decide)])
      (fun _ => by simp) (fun _ => by simp [hK]) (fun _ => by simp [hK])
      (fun _ => by simp) (fun h _ => absurd (by simp) h)
  case bkt_slabOf =>
    intro b' hb' vp hvp
    have := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).1
    have (hn : ¬(b' = b ∧ vp = bp₁.q b)) :=
      And.intro (slabOf_idx_inj (by grind [update_apply]) hq (not_and_or.mp hn))
        (a₀.bkt_slabOf b' hb' vp (by grind [update_apply]))
    simp only [promoteCommitUpd, promoteCommitPreFreeUpd, promoteCommitBkt4Upd, update_apply]
    grind
  case bkt_tailRing =>
    intro b' hb' k hk1 hk2
    have hne := (tailRing_slot_ne_tb (i := 2 * bp₁.freeTbTop) hb'
      (Nat.mod_lt (Function.update bp₁.head b ((bp₁.head b + bp₁.K) % (6 * bp₁.K)) b' + k)
        (Nat.mul_pos (by decide : 0 < 6) hval.K_pos))).symm
    by_cases he : b' = b
    · subst he
      have := hval.K_pos
      simp only [update_self, ← hK] at hk2 hne ⊢
      rw [Nat.mod_add_mod, Nat.add_assoc, hK] at hne ⊢
      simpa [hne, hK] using a₀.bkt_tailRing b' hb' (bp₁.K + k) (by grind [actCur]) (by omega)
    · simp only [update_of_ne he] at hk2 hne ⊢
      simpa [hne] using a₀.bkt_tailRing b' hb' k
        (actCur_of_eq (bp := bp₁.promoteCommitState b) (bp' := bp₁) (b' := b') rfl
          (by simp [promoteCommitState, freeTb, he]) ▸ hk1) hk2
  all_goals
    intro x hx
    try have := a₀.tailOwnerBkt x (promoteCommit_liveTail hval hK hcK hx)
    try have := a₀.tailOwnerRing x (promoteCommit_liveTail hval hK hcK hx)
    try have := a₀.blkTag x hx
    try have := a₀.blkMeta1 x hx
    try have := a₀.blkMeta2 x hx
    try have := a₀.unresStack x hx
    try have (_ : x ≠ bp₁.freeTbTop) := a₀.freeTbStack x (by grind)
    try (intro ht
         dsimp only at ht
         have := a₀.tbPhysBlk x hx (by grind [update_apply]))
    simp only [promoteCommitUpd, promoteCommitPreFreeUpd, promoteCommitBkt4Upd, update_apply]
    grind [update_apply]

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
  dsimp only [promoteCommitProg]
  refine FramedTriple.call_eq (c₂ := 34)
    (hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (j := 0) (by decide)))
    (Set.empty_subset _) ?_
  rw [← bind_assoc, ← bind_assoc, bind_assoc (wrSlabOfIdxProg _)]
  let S := L.hdrReg ∪ L.bktMetaReg ∪ L.slabOfReg ∪ L.blkReg ∪ L.tailRingReg
  refine (ft_abs_seq (c₂ := 6) (S₂ := L.hdrReg ∪ L.tailRingReg) (S := S)
      (promoteCommit_preFree_abs hval hwf hfr hrep hcv hb hcK hq)
      (by rintro a ((h | h) | h) <;> simp [S, h]) (by rintro a (h | h) <;> simp [S, h])
      fun s₃ f₃ hw₃ g₃ => ?_).mono le_rfl fun _ _ ⟨hr, ft, hwt, habs⟩ =>
    ⟨hr, ft, hwt, promoteCommit_rep_of_abs hval hwf hwt hrep hcv hcv' hb hcK hq habs⟩
  have hft3 : s₃.mem (L.hdrBase + 3) = bp₁.freeTbTop := L.hdr_eq_of_abs hval hw₃ (by decide) (by
    simpa [g₃, promoteCommitPreFreeUpd, promoteCommitBkt4Upd, hdrVal] using
      (hrep.to_absRep hval hwf hcv).hdr 3 (by decide))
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

private theorem realizesBounded_promoteCommit :
    RealizesBounded .exact promoteCommitProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit)) PromoteCommitMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_wrSlabOfIdx,
    realizesBounded_promoteCommitBkt4, realizesBounded_promoteCommitBlk2,
    realizesBounded_freeTb] cases ⟨L, ⟨b, ⟨r_b, ⟨hd_b, ⟨P_act, tb⟩⟩⟩⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hcK, hq, hKr, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hP_max, htb_lt, hft_lt, _, hq_ptr, _⟩ :=
      promoteCommit_setup_bounds hval hrep hcv hb hcK hq
    obtain ⟨_, hr_lt, hhd_lt, _⟩ := hcv.bkt_bounds b (hrep.M_eq ▸ hb)
    have := And.intro hrep.K_eq hval.realize_bounds
    try simp only [client_simps, hrep.bkt_q₀ b hb] at *
    first
    | exact hval | exact hb | exact hP_max | exact hKr | exact hq_ptr | exact htb_lt
    | exact bktMeta_base_lt hval hb | exact bktMeta_base_fit hval hb
    | exact slabOf_idx_lt hb hq | exact (slabOf_idx_lt hb hq).trans hval.hfitSlabOf
    | (obtain ⟨_, f3, hw3, g3⟩ := (framedTriple_iff_realization.mp
         (promoteCommit_preFree_abs hval hmem hfr hrep hcv hb hcK hq)).2.2.2
       first
       | exact f3.symm ▸ hfr
       | exact (L.hdr_eq_of_abs hval hw3 (by decide) ((congrFun g3 (.hdr 3)).trans
           (by simpa [promoteCommitPreFreeUpd, promoteCommitBkt4Upd, hdrVal] using
             (hrep.to_absRep hval hmem hcv).hdr 3 (by decide)))).symm ▸ hft_lt)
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
    have := And.intro hval.bounds_for_omega (ptr_bounds hval)
    first
    | exact bktMeta_idx_lt hval hb (j := 3) (by omega)
    | exact bktMeta_idx_fit hval hb (j := 3) (by omega) | fits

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
  have htb_8M : bp.blkMeta2 (bp.actBlk b) < 8 * L.M :=
    hM ▸ (hcv.tbAlloc.tb_fwd _ hP_lt.le (Or.inr hP_tag)).1.trans_le hcv.tbAlloc.tbHighWater_le_max
  have hbf_lt := hcv.bFull_lt_maxBlks (hK ▸ hns)
  have hc_le' : bp.actCode b ≤ 2 * L.K := hK ▸ hc_le
  exact ⟨hP_lt.trans hbf_lt, htb_8M, by omega, hK ▸ hr_lt, hK ▸ hhd_lt,
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt htb_8M (by omega : _ < L.K),
    hcv.unresLen_le_bFull.trans_lt hbf_lt, hP_tag, by grind [BlockPoolState.actCur], hc_le'⟩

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
  dsimp only [BlockPoolState.demoteStepBase, BlockPoolState.bindTailSlot, BlockPoolState.unresPush]
  split_ifs with h1 <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h => by simp [h], by simp [h1]⟩

private theorem demoteStep_actCur {L : BlockPoolLayout} {bp : BlockPoolState} {b b' : ℕ}
    (hK : bp.K = L.K) (hKpos : 0 < L.K) (hc_gt : L.K < bp.actCode b) :
    (bp.actStepOne b).1.actCur b' =
      if b' = b then (if 1 < bp.actCode b - L.K then bp.actCode b - L.K - 1 else 0)
      else bp.actCur b' := by
  have hfb := demoteStep_fields (hK.symm ▸ hKpos) (hK ▸ hc_gt)
  dsimp only [BlockPoolState.actCur]
  rw [hfb.K]
  have := hfb.actCode_b
  have := hfb.actCode_ne b'
  grind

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
  rw [demoteStep_actCur hK hval.K_pos hc_gt] at hk1
  rw [hfb.head, hfb.K, hfb.tailRing] at htr
  by_cases he : b' = b
  · subst he
    have hne_rk : (bp.head b' + k') % (6 * bp.K) ≠
        (bp.head b' + (bp.actCode b' - bp.K - 1)) % (6 * bp.K) := fun h => hi (by
      have hkc := Nat.add_left_cancel (mod_inj_of_range (Nat.le_add_right _ _)
        (Nat.add_lt_add_left ((hfb.r ▸ hk2).trans (hcv.bkt_bounds b' (hfb.M ▸ hb')).2.1) _)
        (Nat.le_add_right _ _) (Nat.add_lt_add_left (hK.symm ▸ hs.2.2.1.trans (by omega)) _) h)
      rw [← htr, hkc, hK, update_self, update_self])
    rw [update_self, update_of_ne hne_rk] at htr
    exact ⟨b', hfb.M ▸ hb', k', by grind [hs.2.2.2.2.2.2.2.2.1], hfb.r ▸ hk2, htr⟩
  · rw [update_of_ne he] at htr
    exact ⟨b', hfb.M ▸ hb', k', by grind, hfb.r ▸ hk2, htr⟩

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

private theorem demoteStep_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc_gt : L.K < bp.actCode b)
    (habs : (L.packedLayout hval).abs t.mem =
      demoteStepUpd L ((L.packedLayout hval).abs s₀.mem) bp b) :
    BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hK := hrep.K_eq
  have hspec := hcv.actStepOne_spec.{0} (hrep.M_eq ▸ hb) fun hcK =>
    False.elim (hc_gt.not_ge (hK ▸ hcK.le))
  have hs := demoteStep_setup_facts hval hK hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have hfb := demoteStep_fields hcv.K_pos (hK ▸ hc_gt)
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  refine ⟨BlockPoolRep.of_absRep hval hwt hspec.coreValid (hfb.M.trans hrep.M_eq) (hfb.K.trans hK)
      (hfb.maxSlabs.trans hrep.maxSlabs_eq) (hspec.nSide ▸ hrep.nSide_lt) (habs ▸ ?_),
    BktMetaOtherFrame.of_abs hval fun _ _ _ hs5 hslt => by
      simp [habs, ite_apply, bktMeta_slot_ne_other (j := 3) (by decide) hs5 hslt]⟩
  constructor
  case bktMeta =>
    exact a₀.bktMeta_single hval hb (fun _ _ => congrFun hfb.q _) (fun _ _ => congrFun hfb.r _)
      (fun _ _ => congrFun hfb.head _) hfb.actCode_ne (fun _ _ => congrFun hfb.actBlk _)
      (fun _ _ hne => by simp [ite_apply, hne])
      (fun h => by simpa [ite_apply, hfb.q] using h) (fun h => by simpa [ite_apply, hfb.r] using h)
      (fun h => by simpa [ite_apply, hfb.head] using h)
      (fun _ => by
        rw [hfb.actCode_b, hK]
        split_ifs with h1 <;> simp [h1])
      (fun _ h => by simpa [ite_apply, hfb.actBlk] using h (hval.K_pos.trans hc_gt).ne')
  case bkt_slabOf =>
    exact fun b' hb' vp hvp => by
      simpa [ite_apply, hfb.slabOf] using a₀.bkt_slabOf b' hb' vp (hfb.q ▸ hvp)
  case bkt_tailRing =>
    intro b' hb' k hk1 hk2
    rw [demoteStep_actCur hK hval.K_pos hc_gt] at hk1
    rw [hfb.head, hfb.tailRing, hK]
    by_cases hhit : b' = b ∧ k = bp.actCode b - L.K - 1
    · rcases hhit with ⟨rfl, rfl⟩
      simp [ite_apply]
    · have h6K : 0 < 6 * L.K := Nat.mul_pos (by decide) hval.K_pos
      have hne := tailRing_slot_inj (Nat.mod_lt (bp.head b' + k) h6K)
        (Nat.mod_lt (bp.head b + (bp.actCode b - L.K - 1)) h6K)
        (or_iff_not_imp_left.mpr fun he h => let he' := not_ne_iff.mp he
          hhit ⟨he', Nat.add_left_cancel (mod_inj_of_range (Nat.le_add_right _ _)
            (Nat.add_lt_add_left ((hfb.r ▸ hk2).trans
              (hK ▸ (hcv.bkt_bounds b' (hrep.M_eq ▸ hb')).2.1)) _) (Nat.le_add_right _ _)
            (Nat.add_lt_add_left (hs.2.2.1.trans (by omega)) _) (he' ▸ h))⟩)
      have := a₀.bkt_tailRing b' hb' k (by grind [hs.2.2.2.2.2.2.2.2.1]) (hfb.r ▸ hk2)
      simp only [demoteStepUpd, update_apply]
      grind
  case hdr =>
    intro j hj
    rw [actStepOne, ite_eq_right (by omega), ite_eq_right (by omega)]
    match j, hj, a₀.hdr j hj with
    | 0, _, h0 | 1, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 =>
      simp only [demoteStepUpd, demoteStepBase, bindTailSlot, unresPush, hdrVal] at h0 ⊢
      grind
  all_goals
    have hmod := Nat.mod_lt (bp.head b + (bp.actCode b - L.K - 1))
      (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    intro x hx
    try have := a₀.blkTag x (hfb.bFull ▸ hx)
    try have := a₀.blkMeta1 x (hfb.bFull ▸ hx)
    try have := a₀.blkMeta2 x (hfb.bFull ▸ hx)
    have (_ : x < bp.unresLen) := a₀.unresStack x
    try have := a₀.freeTbStack x (hfb.freeTbTop ▸ hx)
    have := tailRing_slot_ne_tb (i := 2 * x) hb hmod
    try have (hne : x ≠ bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - L.K - 1)) :=
      let hl := demoteStep_liveTail hval hK hrep.M_eq hrep.nSide_lt hcv hb hc_gt hne hx
      And.intro (a₀.tailOwnerBkt x hl) (a₀.tailOwnerRing x hl)
    try (intro ht
         have := tailRing_slot_ne_tb (i := 2 * bp.blkMeta2 x + 1) hb hmod
         have := a₀.tbPhysBlk x (hfb.bFull ▸ hx) (by
           rw [actStepOne, ite_eq_right (by omega), ite_eq_right (by omega)] at ht
           dsimp only [demoteStepBase, bindTailSlot, unresPush] at ht
           split_ifs at ht <;> grind [update_apply, hs.2.2.2.2.2.2.2.1]))
    rw [actStepOne, ite_eq_right (by omega), ite_eq_right (by omega)] at hx ⊢
    dsimp only [demoteStepUpd, demoteStepBase, bindTailSlot, unresPush] at hx ⊢
    split_ifs <;> simp only [update_apply] <;> grind

private theorem demoteStepProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc_gt : L.K < bp.actCode b) :
    let prog := demoteStepProg (L, (b, (bp.actCode b, (bp.head b, bp.actBlk b))))
    Memory.FramedTriple w s₀ prog 32 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hs := demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
  have := hs.1
  dsimp only [demoteStepProg]
  refine FramedTriple.call_eq (c₂ := 30)
    ((show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.actBlk b + 2) = _ from
      hrep.blkMeta2 _ (hcv.act_fwd b (hrep.M_eq ▸ hb) (hval.K_pos.trans hc_gt).ne').1.le) ▸
      ft_rdBlk hval hfr (by omega)) (Set.empty_subset _)
    ((ft_abs_seq (c₂ := 18) (bindTailSlotProg_framedTriple_abs hval hwf hfr hb
      (Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)) hs.2.2.2.2.2.1)
      (Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2) .rfl
      fun s₁ f₁ hw₁ g₁ => ?_).mono le_rfl fun _ _ ⟨hr, ft, hwt, g⟩ =>
      ⟨hr, ft, hwt, demoteStep_rep_of_abs hval hwf hwt hrep hcv hb hc_gt g⟩)
  split_ifs with hc1
  · simpa only [demoteStepUpd, ite_eq_left hc1] using
      ((ft_wr_on (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr) (bktMeta_idx_lt hval hb (by decide))
        ((Nat.sub_lt (hval.K_pos.trans hc_gt) (by decide : 0 < 1)).trans_le
          (hs.2.2.2.2.2.2.2.2.2.trans hval.arith_bounds.2.2.1))) g₁).frame_mono
        L.reg_sub_fp.2.1).mono (by decide) fun _ _ h => h
  · have hu1 : s₁.mem (L.hdrBase + 1) = bp.unresLen := L.hdr_eq_of_abs hval hw₁ (by decide) (by
      simpa [g₁, hdrVal] using (hrep.to_absRep hval hwf hcv).hdr 1 (by decide))
    simpa only [demoteStepUpd, ite_eq_right hc1, g₁, hu1] using
      (demoteEndTailProg_framedTriple_abs hval hw₁ (f₁ ▸ hfr) hs.1
        (hu1 ▸ hs.2.2.2.2.2.2.1) hb).frame_mono
        (Set.union_subset (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1) L.reg_sub_fp.2.1)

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
    obtain ⟨h1, h2, _, h4, h5, h6, h7, _, _, h10⟩ :=
      demoteStep_setup_facts hval hrep.K_eq hrep.M_eq hrep.nSide_lt hcv hb hc_gt
    have htb := hrep.blkMeta2 _ (hcv.act_fwd b (hrep.M_eq ▸ hb) (hval.K_pos.trans hc_gt).ne').1.le
    dsimp only [rdBlkMeta2] at htb
    have := hval.realize_bounds
    simp only [client_simps, htb] at *
    first
    | exact hval | exact hb | exact hfr | exact h1
    | exact Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    | exact bktMeta_idx_lt hval hb (by omega) | exact bktMeta_idx_fit hval hb (by omega)
    | (obtain ⟨_, _, hw1, g1⟩ := (framedTriple_iff_realization.mp
         (bindTailSlotProg_framedTriple_abs hval hmem hfr hb
           (Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)) h6)).2.2.2
       exact (L.hdr_eq_of_abs hval hw1 (j := 1) (v := bp.unresLen) (by decide)
         (by simpa [g1, hdrVal] using (hrep.to_absRep hval hmem hcv).hdr 1 (by decide))).symm ▸ h7)
    | fits | omega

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
  have hcur_b' {b' k} (hk : (bp₁.promoteMidState b).actCur b' ≤ k) : bp₁.actCur b' ≤ k := by
    have := hrep.K_eq
    dsimp only [actCur, promoteMidState] at hk ⊢
    grind [update_apply]
  refine ⟨BlockPoolRep.of_absRep hval hwt hcv' hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hrep.nSide_lt
      (habs ▸ ?_),
    BktMetaOtherFrame.of_abs hval fun _ _ _ hs5 hslt => by
      simp [habs, bktMeta_slot_ne_other (j := 3) (by decide) hs5 hslt]⟩
  have hbf : (bp₁.promoteMidState b).bFull = bp₁.bFull := rfl
  dsimp only [promoteMidState] at hbf ⊢
  constructor
  case bktMeta =>
    exact a₀.bktMeta_single hval hb (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ h => update_of_ne h ..) (fun _ _ => rfl) (fun _ _ hne => by simp [hne])
      (fun h => by simpa using h) (fun h => by simpa using h) (fun h => by simpa using h)
      (fun _ => by simp) (fun _ h => by simpa using h hc0)
  case bkt_tailRing =>
    exact fun b' hb' k hk1 hk2 => by simpa using a₀.bkt_tailRing b' hb' k (hcur_b' hk1) hk2
  case tailOwnerBkt =>
    exact fun u ⟨b', hb', k', hk1, hk2, htr⟩ => by
      simpa using a₀.tailOwnerBkt u ⟨b', hb', k', hcur_b' hk1, hk2, htr⟩
  case tailOwnerRing =>
    exact fun u ⟨b', hb', k', hk1, hk2, htr⟩ => by
      simpa using a₀.tailOwnerRing u ⟨b', hb', k', hcur_b' hk1, hk2, htr⟩
  all_goals
    intros
    try dsimp only at *
    simp only [hbf] at *
    simp [hdrVal, a₀.hdr, a₀.bkt_slabOf, a₀.blkTag, a₀.blkMeta1, a₀.blkMeta2,
      a₀.unresStack, a₀.freeTbStack, a₀.tbPhysBlk, *]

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
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hcv.act_fwd b (hrep.M_eq ▸ hb) hc0
  have hK := hrep.K_eq
  have hcur_eq : bp.actCur b = bp.actCode b - 1 := by
    rw [BlockPoolState.actCur_of_val rfl, ite_eq_right hc0, ite_eq_left (hK ▸ hcK)]
  have hl_act : bp.LiveTail (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1)) := by
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hcv.tail_bwd (bp.actBlk b) hP_lt.le (bp.actCode b - 1)
      (by omega) (Or.inl hP_lt) (Or.inr ⟨hP_tag, by rw [hP_m1, hcur_eq]⟩)
    refine ⟨_, hbo, _, hge, hlt', ?_⟩
    rw [← hK, add_circOffset_mod hrko]
    exact htr
  exact ⟨hP_lt.trans (hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)),
    hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ hP_lt.le (Or.inr hP_tag)).1.trans_le
      hcv.tbAlloc.tbHighWater_le_max,
    ⟨b, hrep.M_eq ▸ hb, bp.actCode b - 1, hcur_eq.le, hcur_r, hK ▸ rfl⟩, hl_act,
    hrep.M_eq ▸ hK ▸ hcv.liveTail_lt (hK.symm ▸ hl_act),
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
  split_ifs at hcv' ⊢ with hmid
  · have := hval.K_pos
    have hlt_cap : bp₁.actCode b + 1 < 2 ^ L.ptrBits :=
      lt_of_lt_of_le (by omega : bp₁.actCode b + 1 < 2 * L.K) hval.arith_bounds.2.2.1
    exact (FramedTriple.call (ft_wrBktMeta_abs hval hw1 hfr1
        (bktMeta_idx_lt hval hb (j := 3) (by decide)) hlt_cap) L.reg_sub_fp.2.1
      fun _ _ ⟨_, f2, hwt, g2⟩ _ => FramedTriple.pure (c := 0)
      ⟨hr1, f2, hwt, promoteMid_rep_of_abs hval hw1 hwt hrep1 hcv1 hcv' hb hc0 (by omega) g2⟩).mono
      (by decide) fun _ _ h => h
  · have hc_eq : bp₁.actCode b = L.K := by omega
    exact (FramedTriple.call (promoteCommitProg_framedTriple hval hw1 hfr1 hrep1 hcv1 hcv'
        hb hc_eq (hprom_q hc_eq))
      (by rintro a ((((h | h) | h) | h) | h) <;> simp [BlockPoolLayout.footprint, h])
      fun _ _ ⟨_, f2, hwt, hrep', hbmo⟩ _ =>
        FramedTriple.pure (c := 0) ⟨hr1, f2, hwt, hrep', hbmo⟩).mono le_rfl fun _ _ h => h

private theorem promoteStepProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ L.K)
    (hprom_q : bp.actCode b = L.K → bp.q b < L.maxSlabs) :
    let prog := promoteStepProg (L, (b, (bp.actCode b, (bp.r b, (bp.head b, bp.actBlk b)))))
    Memory.FramedTriple w s₀ prog 84 L.footprint fun r t =>
      r = encOptSwap (bp.actStepOne b).2 ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.actStepOne b).1 t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  dsimp only [promoteStepProg]
  by_cases hr_le : bp.r b ≤ bp.actCode b - 1
  · rw [ite_eq_left hr_le]
    unfold actStepOne
    rw [ite_eq_right hc0, ite_eq_left (hrep.K_eq ▸ hcK), ite_eq_left hr_le]
    exact FramedTriple.pure ⟨rfl, rfl, hwf, hrep, BktMetaOtherFrame.refl L _⟩
  · rw [ite_eq_right hr_le]
    have hf := promoteStep_live_facts hrep hcv hb hc0 hcK (Nat.lt_of_not_le hr_le)
    have := hf.1
    have hsw_ft := swapTailCoordsProg_framedTriple hval hwf hfr hrep hcv hf.2.2.1 hf.2.2.2.1
    have hcv1 := (hcv.swapTailCoords_coreValid hf.2.2.1 hf.2.2.2.1).1
    have huf := bp.swapTailCoords_unchanged
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * L.K)))
      (bp.blkMeta2 (bp.actBlk b) * L.K + (bp.actCode b - 1))
    rcases hsw_eq : bp.swapTailCoords _ _ with ⟨bp₁, osw⟩
    rw [hsw_eq] at hsw_ft hcv1 huf
    have hact_eq : bp.actStepOne b = (if bp.actCode b - 1 + 1 < L.K then
        bp₁.promoteMidState b else bp₁.promoteCommitState b, osw) := by
      unfold actStepOne
      rw [ite_eq_right hc0, ite_eq_left (hrep.K_eq ▸ hcK), ite_eq_right hr_le]
      simp only [hrep.K_eq, hsw_eq]
      split_ifs <;> rfl
    rw [hact_eq]
    refine FramedTriple.call_eq (c₂ := 82) (hf.2.2.2.2.2.1 ▸ ft_rdBlk hval hfr (by omega))
      (Set.empty_subset _) (FramedTriple.call_eq (c₂ := 80) (hf.2.2.2.2.2.2 ▸ ft_rdTailRing hval hfr
        (tailRing_idx_lt hb (Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos))))
        (Set.empty_subset _) (FramedTriple.call (c₂ := 36) hsw_ft
          (Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2)
          fun _ _ ⟨hr1, f1, hw1, hrep1⟩ hm1 =>
            (promoteStep_after_swap_ft hval hw1 (f1 ▸ hfr) hrep1 hcv1
              ((show (bp.actStepOne b).1 = (if bp.actCode b - 1 + 1 < L.K then bp₁.promoteMidState b
                else bp₁.promoteCommitState b) from congrArg Prod.fst hact_eq) ▸
                (hcv.actStepOne_spec.{0} (hrep.M_eq ▸ hb)
                  (fun h => hrep.maxSlabs_eq ▸ hprom_q (hrep.K_eq ▸ h))).coreValid) hb
              (congrFun huf.actCode.symm b ▸ hc0) (congrFun huf.actCode.symm b ▸ hcK)
              (fun h => congrFun huf.q.symm b ▸ hprom_q (congrFun huf.actCode b ▸ h))
              (congrFun huf.actCode.symm b) (congrFun huf.r.symm b) (congrFun huf.head.symm b)
              (congrFun huf.actBlk.symm b) (by rw [huf.blkMeta2, huf.actBlk]) hr1).mono le_rfl
              fun _ _ ⟨hr2, f2, hwt, hrep', hbmo2⟩ =>
                ⟨hr2, f2.trans f1, hwt, hrep', (BktMetaOtherFrame.of_modifies_disj hval hfr
                  (Disjoint.union_left hval.disj_pairs.2.1.2.1.symm
                    hval.disj_pairs.2.1.2.2.2.symm) hm1).trans hbmo2⟩))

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
  have huf := bp.swapTailCoords_unchanged t_cur t_act
  have hfit_osw : Fits w (encOptSwap (bp.swapTailCoords t_cur t_act).2).1 ∧
      Fits w (encOptSwap (bp.swapTailCoords t_cur t_act).2).2.1 ∧
      Fits w (encOptSwap (bp.swapTailCoords t_cur t_act).2).2.2 := by
    cases hsw : (bp.swapTailCoords t_cur t_act).2 with
    | none => exact ⟨Nat.two_pow_pos w, Nat.two_pow_pos w, Nat.two_pow_pos w⟩
    | some sw =>
      have hfn : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
      have hlt := (hcv.swapTailCoords_spec.{0} hf.2.2.1 hf.2.2.2.1).2.1 sw hsw
      exact ⟨hval.arith_bounds.2.2.2.2.2.2.2, hlt.1.trans hfn, hlt.2.trans hfn⟩
  have := And.intro hval.hK (congrFun huf.r b)
  exact ⟨f1.symm ▸ hfr, hr1 ▸ hfit_osw.1, hr1 ▸ hfit_osw.2.1, hr1 ▸ hfit_osw.2.2, fun hc_eq =>
    ⟨(bp.swapTailCoords t_cur t_act).1, hval, f1.symm ▸ hfr, hrep1,
      (hcv.swapTailCoords_coreValid hf.2.2.1 hf.2.2.2.1).1, hb,
      congrFun huf.actCode.symm b ▸ hc_eq, congrFun huf.q.symm b ▸ hprom_q hc_eq,
      by omega, congrFun huf.r.symm b, congrFun huf.head.symm b,
      congrFun huf.actBlk.symm b, by rw [huf.blkMeta2, huf.actBlk]⟩⟩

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
    obtain ⟨_, hr_lt, hhd_lt, _⟩ := hcv.bkt_bounds b (hrep.M_eq ▸ hb)
    have hK := hrep.K_eq
    have := And.intro hval.realize_bounds (tailRing_idx_lt hb
      (Nat.mod_lt (bp.head b + (bp.actCode b - 1)) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)))
    try simp only [client_simps] at *
    first
    | exact hval | fits | omega
    | (have hcur_r : bp.actCode b - 1 < bp.r b := by omega
       obtain ⟨h1, h2, hl1, hl2, h5, h6, h7⟩ := promoteStep_live_facts hrep hcv hb hc0 hcK hcur_r
       simp only [h6, h7] at *
       have hax := promoteStep_pre_after_swap_aux hval hmem hfr hrep hcv hb hc0 hcK hcur_r hprom_q
       first
       | exact ⟨bp, hval, hfr, hrep, hcv, hl1, hl2⟩ | exact hax.2.2.2.2 (by omega)
       | exact bktMeta_idx_lt hval hb (by omega) | exact bktMeta_idx_fit hval hb (by omega)
       | (have := hrep.M_eq ▸ hK ▸ hcv.liveTail_lt (hK ▸ hl1)
          have : 6 * L.M * L.K ≤ L.tailRingCap := Nat.le_add_right _ _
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
  have rb {c₂ j v P} {p : ℕ → Memory.Prog (ℕ × (ℕ × ℕ))} (hj : j < 5)
      (hv : L.rdBktMeta s₀.mem (L.bktStride * b + j) = v)
      (k : FramedTriple w s₀ (p v) c₂ L.footprint P) :=
    FramedTriple.call_eq (hv ▸ ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb hj))
      (Set.empty_subset _) k
  dsimp only [actStepOneProg]
  refine rb (c₂ := 90) (by decide) (hrep.bkt_actCode b hb) ?_
  by_cases hc0 : bp.actCode b = 0
  · rw [ite_eq_left hc0]
    unfold actStepOne
    rw [ite_eq_left hc0]
    exact FramedTriple.pure ⟨rfl, rfl, hwf, hrep, BktMetaOtherFrame.refl L _⟩
  · rw [ite_eq_right hc0]
    refine rb (c₂ := 88) (by decide) (hrep.bkt_r b hb) <|
      rb (c₂ := 86) (by decide) (hrep.bkt_head b hb) <|
      rb (c₂ := 84) (by decide) (hrep.bkt_actBlk b hb hc0) ?_
    split_ifs with hcK
    · exact promoteStepProg_framedTriple hval hwf hfr hrep hcv hb hc0 hcK hprom_q
    · have hosw : (bp.actStepOne b).2 = none := by
        unfold actStepOne
        rw [ite_eq_right hc0, ite_eq_right (hrep.K_eq ▸ hcK)]
        dsimp only
        split_ifs <;> rfl
      exact (FramedTriple.call
        (demoteStepProg_framedTriple hval hwf hfr hrep hcv hb (lt_of_not_ge hcK)) .rfl
        fun _ _ ⟨_, ft, hwt, hrep', hbmo⟩ _ =>
          FramedTriple.pure (c := 0) ⟨hosw.symm ▸ rfl, ft, hwt, hrep', hbmo⟩).mono
        (by decide) fun _ _ h => h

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
    first
    | exact hval | exact bktMeta_idx_lt hval hb (by omega)
    | exact bktMeta_idx_fit hval hb (by omega)
    | (simp only [hrep.bkt_r b hb, hrep.bkt_head b hb, hrep.bkt_actBlk b hb (by omega)] at *
       first
       | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, by omega, rfl, rfl, rfl, rfl, hprom_q⟩
       | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, rfl, rfl, rfl⟩)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
