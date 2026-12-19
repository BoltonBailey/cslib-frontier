/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackDemoteProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Fallback Pool Slot Deletion and `topSwap` Undo (`FallbackDrainProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024]), built atop
`FallbackDemoteProg`. Downstream routines under `#3167` and `#5356` consume `fbDeleteSlotProg`
and `fbUndoTopSwapProg`.

1. **Slot deletion (`fbDeleteSlotProg`):**
   Deletes any live fallback slot `hitP < nSide`. Tail slots delegate to the private
   `fbPopTailAtProg` helper (swap with `nSide - 1`, pop via `slotIoPopBackProg`, decrement
   `nSide`), while full-block slots run `fbMaybePromoteProg`, demote `hitP / L.mp.K` via
   `fbDemoteBlkProg`, and pop the relocated tail slot (`RealizesBounded .exact`, `¬ReadsWidth`,
   frame `L.OwnsAddr`).
2. **`topSwap` undo (`fbUndoTopSwapProg`):**
   Checks header slot `hdrBase + 4` (`topSwapAct`), reverts any partial `topSwapCur`-slot range
   swap via `fbSwapRangeProg`, and clears `topSwapAct` to `0` (`RealizesBounded .exact`,
   `¬ReadsWidth`, upper-bound cost `1` when idle and `81 * bp.topSwapCur + 6` when active, frame
   `L.OwnsAddr`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbDeleteSlotProg`: certified fallback
  slot deletion routine handling both tail slots and full-block slots.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbUndoTopSwapProg`: certified undo
  routine for an interrupted top-boundary range swap (`topSwapAct = 1`).

## Main results

* `frontier_fbDeleteSlotProg`, `realizesBounded_fbDeleteSlot`, `fbDeleteSlotProg_spec`: frontier
  preservation, `RealizesBounded .exact` (`¬ReadsWidth`), and `Memory.FramedTriple` specification
  for `fbDeleteSlotProg`.
* `frontier_fbUndoTopSwapProg`, `realizesBounded_fbUndoTopSwap`, `fbUndoTopSwapProg_spec`:
  frontier preservation, `RealizesBounded .exact` (`¬ReadsWidth`), and `Memory.FramedTriple`
  specification for `fbUndoTopSwapProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.FeistelQuotient

private theorem equivSwap_lt {i j n x : ℕ} (hi : i < n) (hj : j < n) (hx : x < n) :
    Equiv.swap i j x < n := by
  dsimp only [Equiv.swap_apply_def]
  split_ifs <;> assumption

private theorem sixteen_le_pow {w : ℕ} (h11 : 11 ≤ w) : 16 ≤ 2 ^ w :=
  le_trans (by decide : 16 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by decide) h11)

private theorem sys_hdr_word_bounds {L : BlockPoolSysLayout} {w : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hmem : Memory.WellFormed w s) :
    L.mp.hdrBase + 8 ≤ s.frontier ∧ s.frontier < 2 ^ w ∧ s.mem L.mp.hdrBase < 2 ^ w ∧
    16 ≤ 2 ^ w ∧ 0 < L.mp.K ∧ s.mem L.mp.hdrBase / L.mp.K ≤ s.mem L.mp.hdrBase ∧
    0 < L.io.pgL.w := by
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  exact ⟨hhb, hmem.frontier_fits, hmem.mem_fits L.mp.hdrBase,
    sixteen_le_pow hv.mp_valid.eleven_le_w, hv.mp_valid.K_pos, Nat.div_le_self _ _,
    hv.io_valid.hwEq ▸ hv.io_valid.hw⟩

private theorem ft_slotIoPopBack {io : SlotIoLayout} {w len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : io.Valid w) (hfr : io.inFrontier s.frontier)
    (hinv : io.StateInv s.mem len) (hpos : 0 < len) :
    let slack' :=
      if io.usePaged = 0 ∨ (extractPageUnperm io.pgL s.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s (slotIoPopBackProg io) 1400 io.ownedSet fun r t =>
      r = () ∧ Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        io.StateInvWithSlack t.mem (len - 1) slack' ∧
        (∀ idx < len - 1, slotIoPairAt io t.mem idx = slotIoPairAt io s.mem idx) ∧
        (io.usePaged ≠ 0 →
          extractPageUnperm io.pgL t.mem =
            ((extractPageUnperm io.pgL s.mem).popBackSlot io.side).1 ∧
          (extractPagePair io.pgL t.mem).virtLen io.partner.side =
            (extractPagePair io.pgL s.mem).virtLen io.partner.side ∧
          (extractPagePair io.pgL t.mem).totalItems + 1 =
            (extractPagePair io.pgL s.mem).totalItems ∧
          ∀ idx < (extractPagePair io.pgL s.mem).virtLen io.partner.side,
            slotIoPairAt io.partner t.mem idx = slotIoPairAt io.partner s.mem idx) := by
  rcases hv.hwEq with rfl
  exact slotIoPopBackProg_framedTriple hwf hv hfr hinv hpos

/-! ## Section 1: Tail Pop and Slot Deletion -/

private def fbPopTailWriteProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, last) => do
    slotIoPopBackProg L.io
    Memory.write L.mp.hdrBase last

private theorem frontier_fbPopTailWriteProg (L : BlockPoolSysLayout) (last : ℕ)
    (s : Memory.State) (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPopTailWriteProg (L, last))).frontier = s.frontier := by
  unfold fbPopTailWriteProg
  rw [StateTransitionSpec.clientState_bind, clientState_write]
  exact (rwConfined_slotIoPopBackProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq

private theorem realizesBounded_fbPopTailWrite :
    RealizesBounded .exact fbPopTailWriteProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hpb := realizesBounded_slotIoPopBack
  realize
  all_goals
    rcases d with ⟨L, last⟩
    obtain ⟨hv, _, hioFr⟩ := h
    first | exact hv.io_valid | exact hioFr

private def fbPopTailAtProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, p) => do
    let nSide ← Memory.read L.mp.hdrBase
    let fb0 ← Memory.read (L.mp.hdrBase + 1)
    if fb0 ≤ nSide / L.mp.K then
      let fbBase := fb0 * L.mp.K
      if fbBase ≤ p then
        if p < nSide then do
          let last := nSide - 1
          fbSwapTailSlotsProg ⟨L, fbBase, p - fbBase, last - fbBase⟩
          fbPopTailWriteProg (L, last)
        else pure ()
      else pure ()
    else pure ()

private theorem frontier_fbPopTailAtProg (L : BlockPoolSysLayout) (p : ℕ) (s : Memory.State)
    (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPopTailAtProg (L, p))).frontier = s.frontier := by
  unfold fbPopTailAtProg
  iterate 2 rw [StateTransitionSpec.clientState_bind, clientState_read]
  dsimp only
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, frontier_fbPopTailWriteProg _ _ _ hw]
    exact frontier_fbSwapTailSlotsProg _ s hw
  all_goals rfl

private theorem realizesBounded_fbPopTailAt :
    RealizesBounded .exact fbPopTailAtProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsw := realizesBounded_fbSwapTailSlots
  have hwr := realizesBounded_fbPopTailWrite
  realize
  all_goals
    rcases d with ⟨L, p⟩
    obtain ⟨hv, hfr⟩ := h
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, hdivLe, hwIo⟩ := sys_hdr_word_bounds hv hfr hmem
    have hpW : p < 2 ^ w := hwords 27
    dsimp only [Fits] at *
    first
    | exact hv
    | exact hfr
    | exact hK.ne'
    | (rw [frontier_fbSwapTailSlotsProg _ s hwIo]
       exact hfr)
    | stride_omega

private theorem popTail_owner_eq {fb fb₁ : FallbackState} {k p last : ℕ}
    (hK : fb.K = k) (hK₁ : fb₁.K = k) (hblk₁ : fb₁.fullBlocks = fb.fullBlocks)
    (hob₁ : fb₁.ownerBlk = fb.ownerBlk)
    (hot₁ : fb₁.ownerTail =
      (PhysSwap.mk (p - fb.fullBlocks * k) (last - fb.fullBlocks * k)).apply fb.ownerTail)
    (hpGe : fb.fullBlocks * k ≤ p) (hlastGe : fb.fullBlocks * k ≤ last) (q : ℕ) :
    fb₁.owner q = (PhysSwap.mk p last).apply fb.owner q := by
  set fbBase := fb.fullBlocks * k
  rw [PhysSwap.apply_eq_swap]
  unfold FallbackState.owner
  rw [hblk₁, hK₁, hK, hob₁, hot₁, PhysSwap.apply_eq_swap]
  dsimp only [Equiv.swap_apply_def]
  split_ifs <;> first | rfl | omega

private theorem popTail_validWith {fb fb' : FallbackState} {maxT t₁ t₂ : ℕ}
    (hM : fb'.M = fb.M) (hK : fb'.K = fb.K) (hns : fb'.nSide = fb.nSide - 1)
    (hblk : fb'.fullBlocks = fb.fullBlocks) (hob : fb'.ownerBlk = fb.ownerBlk)
    (hot : fb'.ownerTail = (PhysSwap.mk t₁ t₂).apply fb.ownerTail)
    (hfb : fb.ValidWith maxT) (hlastGe : fb.fullBlocks * fb.K ≤ fb.nSide - 1)
    (ht₁ : t₁ < fb.tailLen) (ht₂ : t₂ < fb.tailLen) :
    fb'.ValidWith maxT where
  blocks_le := hblk.symm ▸ hK.symm ▸ hns.symm ▸ hlastGe
  tail_le := by
    have htl := hfb.tail_le
    simp only [FallbackState.tailLen, hns, hblk, hK] at htl ⊢
    omega
  blk_lt b hb := hM.symm ▸ hob.symm ▸ hfb.blk_lt b (hblk ▸ hb)
  tail_lt t ht := by
    rw [hot, PhysSwap.apply_eq_swap, hM]
    refine hfb.tail_lt _ (equivSwap_lt ht₁ ht₂ ?_)
    simp only [FallbackState.tailLen, hns, hblk, hK] at ht ⊢
    omega

private theorem popTail_refines {U V bBits : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {fb fb₁ fb₃ : FallbackState}
    {pr₀ pr₁ pr₃ : ℕ → ℕ × ℕ} {k p : ℕ} {u : Fin U}
    (href : PoolItemsRefines U V bBits hBkt fb.nSide fb.owner pr₀ s_abs)
    (hpos : 0 < fb.nSide) (hK : fb.K = k) (hK₁ : fb₁.K = k) (hK₃ : fb₃.K = k)
    (hblk₁ : fb₁.fullBlocks = fb.fullBlocks) (hob₁ : fb₁.ownerBlk = fb.ownerBlk)
    (hot₁ : fb₁.ownerTail =
      (PhysSwap.mk (p - fb.fullBlocks * k) (fb.nSide - 1 - fb.fullBlocks * k)).apply fb.ownerTail)
    (hblk₃ : fb₃.fullBlocks = fb.fullBlocks) (hob₃ : fb₃.ownerBlk = fb.ownerBlk)
    (hot₃ : fb₃.ownerTail = fb₁.ownerTail)
    (hpGe : fb.fullBlocks * k ≤ p) (hpLt : p < fb.nSide)
    (hpr₁ : ∀ q < fb.nSide, pr₁ q = (PhysSwap.mk p (fb.nSide - 1)).apply pr₀ q)
    (hpr₃ : ∀ q < fb.nSide - 1, pr₃ q = pr₁ q)
    (howP : fb.owner p = feistelBucket bBits hBkt u.val)
    (hprP : (pr₀ p).1 = keyQuotient bBits u.val) :
    PoolItemsRefines U V bBits hBkt (fb.nSide - 1) fb₃.owner pr₃
      (Function.update s_abs u none) := by
  set last := fb.nSide - 1
  have hlastLt := Nat.sub_lt hpos Nat.one_pos
  have how₁ : ∀ q < fb.nSide, fb₁.owner q = (PhysSwap.mk p last).apply fb.owner q := fun q _ =>
    popTail_owner_eq hK hK₁ hblk₁ hob₁ hot₁ hpGe (by omega) q
  exact ((href.apply_swap (sw := ⟨p, last⟩) hpLt hlastLt).congr how₁ hpr₁).pop_last hpos
    (by rw [how₁ last hlastLt, (PhysSwap.mk p last).apply_p₂, howP])
    (by rw [hpr₁ last hlastLt, (PhysSwap.mk p last).apply_p₂, hprP])
    (fun q _ => by
      rw [FallbackState.owner, FallbackState.owner, hblk₃, hblk₁, hK₃, hK₁, hob₃, hob₁, hot₃])
    hpr₃

private theorem fbPopTailAtProg_spec {U V bBits w maxT p : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).ValidWith maxT)
    (hmaxT : maxT ≤ 8 * L.mp.M * L.mp.K)
    (hio : L.io.StateInv s₀.mem (extractFallback L.mp s₀.mem).nSide)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs)
    (hpGe : (extractFallback L.mp s₀.mem).fullBlocks * L.mp.K ≤ p)
    (hpLt : p < (extractFallback L.mp s₀.mem).nSide)
    (u : Fin U)
    (howP : (extractFallback L.mp s₀.mem).owner p = feistelBucket bBits hBkt u.val)
    (hprP : (slotIoPairAt L.io s₀.mem p).1 = keyQuotient bBits u.val) :
    let fb := extractFallback L.mp s₀.mem
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fbPopTailAtProg (L, p)) 1495 L.OwnsAddr fun r t =>
      let fb' := extractFallback L.mp t.mem
      r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide - 1 ∧
      fb'.ValidWith maxT ∧ L.io.StateInvWithSlack t.mem (fb.nSide - 1) slack' ∧
      PoolItemsRefines U V bBits hBkt (fb.nSide - 1) fb'.owner (slotIoPairAt L.io t.mem)
        (Function.update s_abs u none) ∧
      (L.io.usePaged ≠ 0 →
        (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
          (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
        (extractPagePair L.io.pgL t.mem).totalItems + 1 =
          (extractPagePair L.io.pgL s₀.mem).totalItems ∧
        ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
          slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  set fb := extractFallback L.mp s₀.mem
  set fbBase := fb.fullBlocks * L.mp.K
  set last := fb.nSide - 1
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  have hK := hv.mp_valid.K_pos
  have hdiv : fb.fullBlocks ≤ fb.nSide / L.mp.K := by
    have hbl := hfb.blocks_le
    stride_omega
  have ht₁ : p - fbBase < fb.tailLen := Nat.sub_lt_sub_right hpGe hpLt
  have ht₂ : last - fbBase < fb.tailLen := Nat.sub_lt_sub_right (by omega) (by omega)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  unfold fbPopTailAtProg fbPopTailWriteProg
  iterate 2 framed_triple_step
  dsimp only
  rw [show s₀.mem (L.mp.hdrBase + 1) = fb.fullBlocks from rfl,
    show s₀.mem L.mp.hdrBase = fb.nSide from rfl, ite_eq_left hdiv, ite_eq_left hpGe,
    ite_eq_left hpLt]
  have hsw := fbSwapTailSlotsProg_spec (args := ⟨L, fbBase, p - fbBase, last - fbBase⟩) hwf hv hfr
    hio (ht₁.trans_le (hfb.tail_le.trans hmaxT)) (ht₂.trans_le (hfb.tail_le.trans hmaxT))
    (show fbBase + (p - fbBase) < fb.nSide by omega)
    (show fbBase + (last - fbBase) < fb.nSide by omega)
  dsimp only at hsw
  refine (hsw.call (c₂ := 1401) (Set.union_subset (fun _ ha => Or.inl (Or.inr ha))
    Set.subset_union_right) fun _ s₁ ⟨_, hwf₁, hfr₁, hfb₁, hio₁, harr₁, hpg₁⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  have hpb := ft_slotIoPopBack hwf₁ hv.io_valid (hfr₁.symm ▸ hfr.2) hio₁ (by omega)
  refine hpb.call (c₂ := 1) Set.subset_union_right
    fun _ s₂ ⟨_, hwf₂, hfr₂, hio₂Raw, harr₂, hpg₂⟩ hm₁₂ => ?_
  have hio₂ := L.io.slack_eq_of_unperm_eq (fun hnz => (hpg₁ hnz).1) ▸ hio₂Raw
  have hlastFit : Fits w last := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (hwf.mem_fits L.mp.hdrBase)
  refine ((Memory.FramedTriple.write (S := L.mp.hdrReg)
    (Q := fun r t => r = () ∧ t = ⟨Function.update s₂.mem L.mp.hdrBase last, s₂.frontier⟩)
    (hfr₂.symm ▸ hfr₁.symm ▸ by omega) hlastFit
    (Set.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (by decide)⟩) ⟨rfl, rfl⟩).wellFormed
    hwf₂).weaken (fun _ ha => Or.inl (L.mp.reg_sub_fp.1 ha)) fun _ _ ⟨⟨_, ht⟩, hwf₃⟩ _ => ?_
  subst ht
  have hfb₂ : extractFallback L.mp s₂.mem = extractFallback L.mp s₁.mem :=
    extractFallback_congr hv.mp_valid.w_pos fun a ha =>
      hm₁₂.2 a (hfr₁.symm ▸ hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
  have hfb₃ := (extractFallback_writeNSide (val := last) hv.mp_valid (mem := s₂.mem)).trans
    (by rw [hfb₂, hfb₁])
  have hioEq : ∀ a ∈ L.io.ownedSet, Function.update s₂.mem L.mp.hdrBase last a = s₂.mem a :=
    fun a ha => Function.update_of_ne (fun (he : a = L.mp.hdrBase) => Set.disjoint_left.mp
      hv.disjoint (he ▸ L.mp.reg_sub_fp.1 ⟨le_rfl, Nat.lt_add_of_pos_right (by decide)⟩) ha) _ _
  obtain ⟨hio₃, harr₃⟩ := L.io.congr_of_outside hwIo hio₂ hioEq
  set m₃ := Function.update s₂.mem L.mp.hdrBase last
  refine ⟨rfl, hwf₃, hfr₂.trans hfr₁, congrArg FallbackState.nSide hfb₃,
    popTail_validWith (fb := fb) (fb' := extractFallback L.mp m₃) rfl rfl
      (congrArg FallbackState.nSide hfb₃) (by rw [hfb₃]) (by rw [hfb₃])
      (congrArg FallbackState.ownerTail hfb₃) hfb (show fbBase ≤ last by omega) ht₁ ht₂, hio₃,
    popTail_refines (fb := fb) (fb₁ := extractFallback L.mp s₁.mem)
      (fb₃ := extractFallback L.mp m₃) href (by omega) rfl rfl rfl (by rw [hfb₁]) (by rw [hfb₁])
      (congrArg FallbackState.ownerTail hfb₁) (by rw [hfb₃]) (by rw [hfb₃])
      ((congrArg FallbackState.ownerTail hfb₃).trans (congrArg FallbackState.ownerTail hfb₁).symm)
      hpGe hpLt
      (fun q hq => by rw [harr₁ q hq, Nat.add_sub_of_le hpGe, Nat.add_sub_of_le (by omega)])
      (fun q hq => (harr₃ q hq).trans (harr₂ q hq)) howP hprP,
    fun hnz => L.io.partner_trans_sub_one hwIo hio₂ hioEq hnz (hpg₁ hnz) (hpg₂ hnz).2⟩

private def fbDemotePopRunProg : (BlockPoolSysLayout × ℕ) × ℕ → Memory.Prog Unit
  | ((L, blk), off) => do
    let fb1 ← Memory.read (L.mp.hdrBase + 1)
    let nSide ← Memory.read L.mp.hdrBase
    if blk < fb1 then
      if fb1 ≤ nSide / L.mp.K then do
        fbDemoteBlkProg (L, blk)
        fbPopTailAtProg (L, (fb1 - 1) * L.mp.K + off)
      else pure ()
    else pure ()

private theorem frontier_fbDemotePopRunProg (L : BlockPoolSysLayout) (blk off : ℕ)
    (s : Memory.State) (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbDemotePopRunProg ((L, blk), off))).frontier = s.frontier := by
  unfold fbDemotePopRunProg
  iterate 2 rw [StateTransitionSpec.clientState_bind, clientState_read]
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, frontier_fbPopTailAtProg _ _ _ hw]
    exact frontier_fbDemoteBlkProg _ s hw
  all_goals rfl

private theorem realizesBounded_fbDemotePopRun :
    RealizesBounded .exact fbDemotePopRunProg
      (WordEncoding.encode (α := (BlockPoolSysLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), off) s => L.Valid w ∧ L.inFrontier s.frontier ∧ off < L.mp.K)
      (fun _ _ => 0) := by
  have hdb := realizesBounded_fbDemoteBlk
  have hpt := realizesBounded_fbPopTailAt
  realize
  all_goals
    rcases d with ⟨⟨L, blk⟩, off⟩
    obtain ⟨hv, hfr, hoff⟩ := h
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, hdivLe, hwIo⟩ := sys_hdr_word_bounds hv hfr hmem
    dsimp only [Fits] at *
    first
    | exact hv
    | exact hfr
    | exact hK.ne'
    | (rw [frontier_fbDemoteBlkProg (L, blk) s hwIo]
       exact hfr)
    | stride_omega

/-- Delete any live fallback slot `hitP < nSide`: tail slots delegate directly to
`fbPopTailAtProg`, while full-block slots run `fbMaybePromoteProg`, demote `hitP / L.mp.K` via
`fbDemoteBlkProg`, and pop the relocated slot (`¬ReadsWidth`, frame `L.OwnsAddr`). -/
def fbDeleteSlotProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, hitP) => do
    let fb0 ← Memory.read (L.mp.hdrBase + 1)
    let blk := hitP / L.mp.K
    let off := hitP % L.mp.K
    if blk < fb0 then do
      fbMaybePromoteProg L
      fbDemotePopRunProg ((L, blk), off)
    else
      fbPopTailAtProg (L, hitP)

/-- `fbDeleteSlotProg` preserves `s.frontier`. -/
theorem frontier_fbDeleteSlotProg (x : BlockPoolSysLayout × ℕ) (s : Memory.State)
    (hw : 0 < x.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbDeleteSlotProg x)).frontier = s.frontier := by
  rcases x with ⟨L, hitP⟩
  unfold fbDeleteSlotProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  dsimp only
  split_ifs
  · rw [StateTransitionSpec.clientState_bind, frontier_fbDemotePopRunProg _ _ _ _ hw]
    exact frontier_fbMaybePromoteProg L s hw
  · exact frontier_fbPopTailAtProg L hitP s hw

/-- Parameter-free `RealizesBounded .exact` certificate for `fbDeleteSlotProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbDeleteSlot :
    RealizesBounded .exact fbDeleteSlotProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hmp := realizesBounded_fbMaybePromote
  have hrun := realizesBounded_fbDemotePopRun
  have hpt := realizesBounded_fbPopTailAt
  realize
  all_goals
    rcases d with ⟨L, hitP⟩
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hmpFr
    have hfrW := hmem.frontier_fits
    have hpW : hitP < 2 ^ w := hwords 27
    have h2w := sixteen_le_pow hv.mp_valid.eleven_le_w
    have hK := hv.mp_valid.K_pos
    have hKlt : L.mp.K < 2 ^ w := hv.mp_valid.fits_K
    have hdivLe : hitP / L.mp.K ≤ hitP := Nat.div_le_self _ _
    have hmodLt : hitP % L.mp.K < L.mp.K := Nat.mod_lt hitP hK
    have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
    dsimp only [Fits] at *
    first
    | exact hv
    | exact ⟨hmpFr, hioFr⟩
    | exact hK.ne'
    | exact hmodLt
    | (rw [frontier_fbMaybePromoteProg L s hwIo]
       exact ⟨hmpFr, hioFr⟩)
    | omega

private theorem deleteSlot_partner {io : SlotIoLayout} {m₀ m₁ m₂ m₃ : ℕ → ℕ}
    (hpg₁ : extractPageUnperm io.pgL m₁ = extractPageUnperm io.pgL m₀ ∧
      ∀ idx < (extractPagePair io.pgL m₀).virtLen io.partner.side,
        slotIoPairAt io.partner m₁ idx = slotIoPairAt io.partner m₀ idx)
    (hpg₂ : extractPageUnperm io.pgL m₂ = extractPageUnperm io.pgL m₁ ∧
      ∀ idx < (extractPagePair io.pgL m₁).virtLen io.partner.side,
        slotIoPairAt io.partner m₂ idx = slotIoPairAt io.partner m₁ idx)
    (hpg₃ : (extractPagePair io.pgL m₃).virtLen io.partner.side =
        (extractPagePair io.pgL m₂).virtLen io.partner.side ∧
      (extractPagePair io.pgL m₃).totalItems + 1 = (extractPagePair io.pgL m₂).totalItems ∧
      ∀ idx < (extractPagePair io.pgL m₂).virtLen io.partner.side,
        slotIoPairAt io.partner m₃ idx = slotIoPairAt io.partner m₂ idx) :
    (extractPagePair io.pgL m₃).virtLen io.partner.side =
      (extractPagePair io.pgL m₀).virtLen io.partner.side ∧
    (extractPagePair io.pgL m₃).totalItems + 1 = (extractPagePair io.pgL m₀).totalItems ∧
    ∀ idx < (extractPagePair io.pgL m₀).virtLen io.partner.side,
      slotIoPairAt io.partner m₃ idx = slotIoPairAt io.partner m₀ idx := by
  have hst₁ : extractPagePair io.pgL m₁ = extractPagePair io.pgL m₀ :=
    congrArg PageUnpermState.st hpg₁.1
  have hst₂ : extractPagePair io.pgL m₂ = extractPagePair io.pgL m₁ :=
    congrArg PageUnpermState.st hpg₂.1
  have hst := hst₂.trans hst₁
  obtain ⟨hvl₃, htot₃, hp₃⟩ := hpg₃
  exact ⟨hst ▸ hvl₃, hst ▸ htot₃, fun idx hidx =>
    (hp₃ idx (hst.symm ▸ hidx)).trans ((hpg₂.2 idx (hst₁.symm ▸ hidx)).trans (hpg₁.2 idx hidx))⟩

private theorem fb_fullBlocks_lt_of_tail {fb : FallbackState} {maxBlks : ℕ}
    (hM : 1 ≤ fb.M) (hbl : fb.fullBlocks * fb.K ≤ fb.nSide) (hfit : fb.nSide ≤ maxBlks * fb.K)
    (hgt : 5 * fb.M * fb.K < fb.tailLen) : fb.fullBlocks < maxBlks := by
  have hK5 : fb.K ≤ 5 * fb.M * fb.K :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hM)
  dsimp only [FallbackState.tailLen] at hgt
  refine Nat.lt_of_mul_lt_mul_right (a := fb.K) (by omega)

private theorem deleteSlot_full_branch {U V bBits w hitP : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).Valid)
    (hltBlk : hitP / L.mp.K < (extractFallback L.mp s₀.mem).fullBlocks)
    (hnsFit : (extractFallback L.mp s₀.mem).nSide ≤ L.mp.maxBlks * L.mp.K)
    (hio : L.io.StateInv s₀.mem (extractFallback L.mp s₀.mem).nSide)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs)
    (u : Fin U)
    (howP : (extractFallback L.mp s₀.mem).owner hitP = feistelBucket bBits hBkt u.val)
    (hprP : (slotIoPairAt L.io s₀.mem hitP).1 = keyQuotient bBits u.val) :
    let fb := extractFallback L.mp s₀.mem
    let tl := fb.tailLen
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀
      (fbMaybePromoteProg L >>= fun _ => fbDemotePopRunProg ((L, hitP / L.mp.K), hitP % L.mp.K))
      ((3 * tl + 1) * L.mp.M + (3 * tl + 179) * L.mp.K + 7 * (tl - L.mp.K) + 7 * tl + 1521)
      L.OwnsAddr fun r t =>
        let fb' := extractFallback L.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide - 1 ∧
        fb'.Valid ∧ L.io.StateInvWithSlack t.mem (fb.nSide - 1) slack' ∧
        PoolItemsRefines U V bBits hBkt (fb.nSide - 1) fb'.owner (slotIoPairAt L.io t.mem)
          (Function.update s_abs u none) ∧
        (L.io.usePaged ≠ 0 →
          (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
            (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
          (extractPagePair L.io.pgL t.mem).totalItems + 1 =
            (extractPagePair L.io.pgL s₀.mem).totalItems ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback L.mp s₀.mem
  have hK := hv.mp_valid.K_pos
  have hoff : hitP % L.mp.K < L.mp.K := Nat.mod_lt hitP hK
  have hdmEq : hitP / L.mp.K * L.mp.K + hitP % L.mp.K = hitP :=
    (congrArg (· + hitP % L.mp.K) (Nat.mul_comm _ _)).trans (Nat.div_add_mod _ _)
  have hmp := fbMaybePromoteProg_spec hwf hv hfr hfb
    (fb_fullBlocks_lt_of_tail hv.mp_valid.hM hfb.blocks_le hnsFit) hio href
  have hfbEq : extractFallback L.mp s₀.mem = fb := rfl
  have hcost : (3 * fb.tailLen + 93) * L.mp.K + 86 * L.mp.K = (3 * fb.tailLen + 179) * L.mp.K :=
    (Nat.add_mul _ _ _).symm
  dsimp only at hmp
  rw [hfbEq] at hmp
  refine (hmp.call (c₂ := 7 * fb.tailLen + 86 * L.mp.K + 1512) Set.Subset.rfl
    fun _ s₁ ⟨_, hwf₁, hfr₁, hns₁, hblkLe₁, htl₁, hval₁, hio₁, href₁, hlow₁, hpg₁⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  set fb1 := (extractFallback L.mp s₁.mem).fullBlocks
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  have hblkLt₁ : hitP / L.mp.K < fb1 := hltBlk.trans_le hblkLe₁
  have hfb1Le : fb1 ≤ L.mp.maxBlks :=
    Nat.le_of_mul_le_mul_right (hval₁.blocks_le.trans (hns₁.symm ▸ hnsFit)) hK
  have hfb1Div : fb1 ≤ fb.nSide / L.mp.K :=
    (Nat.le_div_iff_mul_le hK).mpr (hval₁.blocks_le.trans hns₁.le)
  unfold fbDemotePopRunProg
  iterate 2 framed_triple_step
  rw [show s₁.mem (L.mp.hdrBase + 1) = fb1 from rfl, show s₁.mem L.mp.hdrBase = fb.nSide from hns₁,
    ite_eq_left hblkLt₁, ite_eq_left hfb1Div]
  have h68 : 6 * L.mp.M * L.mp.K ≤ 8 * L.mp.M * L.mp.K := by stride_omega
  have hdm := fbDemoteBlkProg_spec hwf₁ hv (hfr₁.symm ▸ hfr) hval₁ h68 hfb1Le htl₁ hblkLt₁
    (hns₁.symm ▸ hio₁) (hns₁.symm ▸ href₁)
  have htlLe : (extractFallback L.mp s₁.mem).tailLen ≤ fb.tailLen := by
    have hbm : fb.fullBlocks * L.mp.K ≤ fb1 * L.mp.K := by stride_omega
    change (extractFallback L.mp s₁.mem).nSide - fb1 * L.mp.K ≤ fb.nSide - fb.fullBlocks * L.mp.K
    rw [hns₁]
    omega
  dsimp only at hdm
  refine (hdm.call (c₂ := 1495) Set.Subset.rfl
    fun _ s₂ ⟨_, hwf₂, hfr₂, hns₂, hblk₂, hval₂, hio₂, href₂, hslot₂, hpg₂⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  have hsplit : (fb1 - 1) * L.mp.K + L.mp.K = fb1 * L.mp.K := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.one_le_of_lt hblkLt₁)]
  have hb₁ : fb1 * L.mp.K ≤ (extractFallback L.mp s₁.mem).nSide := hval₁.blocks_le
  have hlsLt : (fb1 - 1) * L.mp.K + hitP % L.mp.K < (extractFallback L.mp s₂.mem).nSide := by
    rw [hns₂]
    omega
  obtain ⟨hprLs, howLs⟩ := hslot₂ (hitP % L.mp.K) hoff
  obtain ⟨hprLo, howLo⟩ := hlow₁ hitP ((Nat.div_lt_iff_lt_mul hK).mp hltBlk)
  have hpt := fbPopTailAtProg_spec hwf₂ hv (hfr₂.symm ▸ hfr₁.symm ▸ hfr) hval₂ h68
    (hns₂.symm ▸ hio₂) (hns₂.symm ▸ href₂) (hblk₂ ▸ Nat.le_add_right _ _) hlsLt u
    ((hdmEq ▸ howLs).trans (howLo.trans howP))
    ((congrArg Prod.fst ((hdmEq ▸ hprLs).trans hprLo)).trans hprP)
  dsimp only at hpt
  have hsl := (L.io.slack_eq_of_unperm_eq (fun hnz => (hpg₂ hnz).1)).trans
    (L.io.slack_eq_of_unperm_eq (fun hnz => (hpg₁ hnz).1))
  refine hpt.mono le_rfl fun r t ⟨hr, hwf₃, hfr₃, hns₃, hval₃, hio₃, href₃, hpg₃⟩ => ?_
  rw [hns₂, hns₁] at hns₃ hio₃ href₃
  exact ⟨hr, hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hns₃, hval₃, hsl ▸ hio₃, href₃,
    fun hnz => deleteSlot_partner (hpg₁ hnz) (hpg₂ hnz) (hpg₃ hnz)⟩

/-- `Memory.FramedTriple` specification for `fbDeleteSlotProg` (frame `L.OwnsAddr`). Requires
`nSide ≤ L.mp.maxBlks * L.mp.K` only when `hitP` lies in a full block
(`hitP / L.mp.K < fullBlocks`). -/
theorem fbDeleteSlotProg_spec {U V bBits w hitP : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).Valid)
    (hnsFit : hitP / L.mp.K < (extractFallback L.mp s₀.mem).fullBlocks →
      (extractFallback L.mp s₀.mem).nSide ≤ L.mp.maxBlks * L.mp.K)
    (hio : L.io.StateInv s₀.mem (extractFallback L.mp s₀.mem).nSide)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs)
    (hpLt : hitP < (extractFallback L.mp s₀.mem).nSide)
    (u : Fin U)
    (howP : (extractFallback L.mp s₀.mem).owner hitP = feistelBucket bBits hBkt u.val)
    (hprP : (slotIoPairAt L.io s₀.mem hitP).1 = keyQuotient bBits u.val) :
    let fb := extractFallback L.mp s₀.mem
    let tl := fb.tailLen
    let slack' :=
      if L.io.usePaged = 0 ∨ (extractPageUnperm L.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24
    Memory.FramedTriple w s₀ (fbDeleteSlotProg (L, hitP))
      ((3 * tl + 1) * L.mp.M + (3 * tl + 179) * L.mp.K + 7 * (tl - L.mp.K) + 7 * tl + 1522)
      L.OwnsAddr fun r t =>
        let fb' := extractFallback L.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ fb'.nSide = fb.nSide - 1 ∧
        fb'.Valid ∧ L.io.StateInvWithSlack t.mem (fb.nSide - 1) slack' ∧
        PoolItemsRefines U V bBits hBkt (fb.nSide - 1) fb'.owner (slotIoPairAt L.io t.mem)
          (Function.update s_abs u none) ∧
        (L.io.usePaged ≠ 0 →
          (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side =
            (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side ∧
          (extractPagePair L.io.pgL t.mem).totalItems + 1 =
            (extractPagePair L.io.pgL s₀.mem).totalItems ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  unfold fbDeleteSlotProg
  framed_triple_step
  dsimp only
  rw [show s₀.mem (L.mp.hdrBase + 1) = (extractFallback L.mp s₀.mem).fullBlocks from rfl]
  by_cases hltBlk : hitP / L.mp.K < (extractFallback L.mp s₀.mem).fullBlocks
  · rw [ite_eq_left hltBlk]
    exact deleteSlot_full_branch hwf hv hfr hfb hltBlk (hnsFit hltBlk) hio href u howP hprP
  · rw [ite_eq_right hltBlk]
    have hK := hv.mp_valid.K_pos
    have hpGe : (extractFallback L.mp s₀.mem).fullBlocks * L.mp.K ≤ hitP :=
      Nat.le_of_not_lt fun h => hltBlk ((Nat.div_lt_iff_lt_mul hK).mpr h)
    have h68 : 6 * L.mp.M * L.mp.K ≤ 8 * L.mp.M * L.mp.K := by stride_omega
    exact (fbPopTailAtProg_spec hwf hv hfr hfb h68 hio href hpGe hpLt u howP hprP).mono
      (by omega) fun _ _ h => h

/-! ## Section 2: `topSwap` Undo -/

/-- Undo an active partial top-boundary swap (`hdrBase + 4 = 1`) by reverting the swapped
`topSwapCur`-slot prefix between `topSwapSrc * K` and `topSwapDst * K` via `fbSwapRangeProg` and
clearing `topSwapAct` to `0` (`¬ReadsWidth`, frame `L.OwnsAddr`). -/
def fbUndoTopSwapProg (L : BlockPoolSysLayout) : Memory.Prog Unit := do
  let act ← Memory.read (L.mp.hdrBase + 4)
  if act = 1 then do
    let nSide ← Memory.read L.mp.hdrBase
    let src ← Memory.read (L.mp.hdrBase + 5)
    let dst ← Memory.read (L.mp.hdrBase + 6)
    let cur ← Memory.read (L.mp.hdrBase + 7)
    let k := L.mp.K
    if src ≤ nSide / k then
      if dst ≤ nSide / k then do
        fbSwapRangeProg ⟨L, src * k, dst * k, cur⟩
        Memory.write (L.mp.hdrBase + 4) 0
      else pure ()
    else pure ()
  else pure ()

/-- `fbUndoTopSwapProg` preserves `s.frontier`. -/
theorem frontier_fbUndoTopSwapProg (L : BlockPoolSysLayout) (s : Memory.State)
    (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbUndoTopSwapProg L)).frontier = s.frontier := by
  unfold fbUndoTopSwapProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  dsimp only
  split_ifs
  · iterate 4 rw [StateTransitionSpec.clientState_bind, clientState_read]
    split_ifs
    · rw [StateTransitionSpec.clientState_bind, clientState_write]
      exact frontier_fbSwapRangeProg _ s hw
    all_goals rfl
  · rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbUndoTopSwapProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbUndoTopSwap :
    RealizesBounded .exact fbUndoTopSwapProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  have hsr := realizesBounded_fbSwapRange
  realize
  all_goals
    obtain ⟨hv, hfr⟩ := h
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, hdivLe, _⟩ := sys_hdr_word_bounds hv hfr hmem
    dsimp only [Fits] at *
    first | exact hv | exact hfr | exact hK.ne' | stride_omega

private theorem blockPoolRep_clear_topSwap {w : ℕ} {mp : BlockPoolLayout} {bp : BlockPoolState}
    {m m₀ : ℕ → ℕ} (hval : mp.Valid w) (hmFits : ∀ j < 8, Fits w (m (mp.hdrBase + j)))
    (hcv : bp.CoreValid)
    (habs : (mp.packedLayout hval).abs m =
      Function.update ((mp.packedLayout hval).abs m₀) (.hdr 4) 0)
    (hm₀ : BlockPoolRep mp bp m₀) (hm₀Fits : ∀ j < 8, Fits w (m₀ (mp.hdrBase + j))) :
    BlockPoolRep mp { bp with topSwapAct := 0 } m := by
  have hh : ∀ j < 8, j ≠ 4 → m (mp.hdrBase + j) = m₀ (mp.hdrBase + j) := fun j hj hne => by
    rw [← mp.abs_hdr (m := m) hval hj (hval.hwEq ▸ hmFits j hj), habs,
      Function.update_of_ne (fun h => hne (BlockPoolCell.hdr.inj h)),
      mp.abs_hdr (m := m₀) hval hj (hval.hwEq ▸ hm₀Fits j hj)]
  exact BlockPoolRep.of_nonHdr_abs hval hcv hm₀ (fun j hj => hh j (by omega) (by omega))
    (by rw [← mp.abs_hdr (m := m) hval (by decide) (hval.hwEq ▸ hmFits 4 (by decide)), habs,
      Function.update_self]) ((hh 5 (by decide) (by decide)).trans hm₀.hdr_topSwapSrc)
    ((hh 6 (by decide) (by decide)).trans hm₀.hdr_topSwapDst)
    ((hh 7 (by decide) (by decide)).trans hm₀.hdr_topSwapCur) fun c hc _ => by
      rw [habs, Function.update_of_ne (hc 4)]

private theorem undoTopSwap_effBlk_eq {bp : BlockPoolState} {k : ℕ} (hk : 0 < k)
    (hact1 : bp.topSwapAct = 1) (hcurK : bp.topSwapCur < k) (p : ℕ) :
    let σ := swapRangeIdx (bp.topSwapSrc * k) (bp.topSwapDst * k) bp.topSwapCur
    p / k = bp.effBlk (σ p / k) (σ p % k) ∧ p % k = σ p % k := by
  have hit : ∀ a b, a * k ≤ p → p < a * k + bp.topSwapCur →
      Equiv.swap bp.topSwapSrc bp.topSwapDst b = a →
      p / k = bp.effBlk ((b * k + (p - a * k)) / k) ((b * k + (p - a * k)) % k) ∧
        p % k = (b * k + (p - a * k)) % k := fun a b ha1 ha2 hsw => by
    have hoff : p - a * k < k := by omega
    have hdm : ∀ c, (c * k + (p - a * k)) / k = c ∧ (c * k + (p - a * k)) % k = p - a * k :=
      fun c => ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hoff,
        Nat.zero_add], by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]⟩
    rw [(hdm b).1, (hdm b).2, BlockPoolState.effBlk, ite_eq_left ⟨hact1, by omega⟩, hsw]
    exact ⟨(congrArg (· / k) (Nat.add_sub_of_le ha1).symm).trans (hdm a).1,
      (congrArg (· % k) (Nat.add_sub_of_le ha1).symm).trans (hdm a).2⟩
  dsimp only
  unfold swapRangeIdx
  split_ifs with h1 h2
  · exact hit _ _ h1.1 h1.2 (Equiv.swap_apply_right _ _)
  · exact hit _ _ h2.1 h2.2 (Equiv.swap_apply_left _ _)
  · refine ⟨?_, rfl⟩
    unfold BlockPoolState.effBlk
    split_ifs with hc
    · exact (Equiv.swap_apply_of_ne_of_ne (fun he => h1 ⟨by stride_omega, by stride_omega⟩)
        (fun he => h2 ⟨by stride_omega, by stride_omega⟩)).symm
    · rfl

private theorem undoTopSwap_active {U V bBits w slack : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hcv : bp.CoreValid) (hrep : BlockPoolRep L.mp bp s₀.mem)
    (hact1 : bp.topSwapAct = 1) (hio : L.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp.ownerOf p).1)
      (slotIoPairAt L.io s₀.mem) s_abs) :
    let bp₁ := { bp with topSwapAct := 0 }
    Memory.FramedTriple w s₀
      (do
        let nSide ← Memory.read L.mp.hdrBase
        let src ← Memory.read (L.mp.hdrBase + 5)
        let dst ← Memory.read (L.mp.hdrBase + 6)
        let cur ← Memory.read (L.mp.hdrBase + 7)
        if src ≤ nSide / L.mp.K then
          if dst ≤ nSide / L.mp.K then do
            fbSwapRangeProg ⟨L, src * L.mp.K, dst * L.mp.K, cur⟩
            Memory.write (L.mp.hdrBase + 4) 0
          else pure ()
        else pure ())
      (81 * bp.topSwapCur + 5) L.OwnsAddr fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        bp₁.CoreValid ∧ BlockPoolRep L.mp bp₁ t.mem ∧ L.io.StateInvWithSlack t.mem bp.nSide slack ∧
        PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp₁.ownerOf p).1)
          (slotIoPairAt L.io t.mem) s_abs ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  obtain ⟨hcurK, hsrcB, hdstB, _, hne⟩ := hcv.topSwap_valid hact1
  have hK := hv.mp_valid.K_pos
  have hcurK' : bp.topSwapCur < L.mp.K := hrep.K_eq ▸ hcurK
  have hbfLe : bp.bFull * L.mp.K ≤ bp.nSide := hrep.K_eq ▸ Nat.div_mul_le_self bp.nSide bp.K
  have hb1 : bp.topSwapSrc * L.mp.K + bp.topSwapCur ≤ bp.nSide := by stride_omega
  have hb2 : bp.topSwapDst * L.mp.K + bp.topSwapCur ≤ bp.nSide := by stride_omega
  have hdisj : bp.topSwapSrc * L.mp.K = bp.topSwapDst * L.mp.K ∨
      bp.topSwapSrc * L.mp.K + bp.topSwapCur ≤ bp.topSwapDst * L.mp.K ∨
      bp.topSwapDst * L.mp.K + bp.topSwapCur ≤ bp.topSwapSrc * L.mp.K :=
    (lt_trichotomy bp.topSwapSrc bp.topSwapDst).elim (fun _ => Or.inr (Or.inl (by stride_omega)))
      (Or.elim · (fun heq => absurd heq hne) fun _ => Or.inr (Or.inr (by stride_omega)))
  iterate 4 framed_triple_step
  rw [(congrArg s₀.mem (Nat.add_zero L.mp.hdrBase).symm).trans hrep.hdr_nSide,
    hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst, hrep.hdr_topSwapCur,
    ite_eq_left (by stride_omega : bp.topSwapSrc ≤ bp.nSide / L.mp.K),
    ite_eq_left (by stride_omega : bp.topSwapDst ≤ bp.nSide / L.mp.K)]
  set σ := swapRangeIdx (bp.topSwapSrc * L.mp.K) (bp.topSwapDst * L.mp.K) bp.topSwapCur
  have hsr := fbSwapRangeProg_spec (args := ⟨L, bp.topSwapSrc * L.mp.K, bp.topSwapDst * L.mp.K,
    bp.topSwapCur⟩) hwf hv hfr hio hb1 hb2 hdisj
  dsimp only at hsr
  refine (hsr.call (c₂ := 1) Set.subset_union_right
    fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpg₁⟩ hm₁ => ?_).mono (by omega) fun _ _ h => h
  have hrep₁ := BlockPoolRep.congr_mem hv.mp_valid hcv hrep fun a ha =>
    hm₁.2 a (hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
  refine (ft_wrHdr_abs hv.mp_valid hwf₁ (hfr₁.symm ▸ hfr.1) (j := 4) (by decide)
    (Nat.pow_pos (by decide : 0 < 2))).weaken (fun _ ha => Or.inl (L.mp.reg_sub_fp.1 ha))
    fun _ t ⟨_, hfr₂, hwf₂, habs⟩ hm₂ => ?_
  have hioEq : ∀ a ∈ L.io.ownedSet, t.mem a = s₁.mem a := fun a ha =>
    hm₂.2 a (hfr₁.symm ▸ hfr.2.mem_owned_lt ha) fun haHdr =>
      Set.disjoint_left.mp hv.disjoint (L.mp.reg_sub_fp.1 haHdr) ha
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₂, harr₂⟩ := L.io.congr_of_outside hwIo hio₁ hioEq
  refine ⟨rfl, hwf₂, hfr₂.trans hfr₁,
    { hcv with
      tbAlloc := ⟨hcv.tbAlloc.tb_fwd, hcv.tbAlloc.freeTb_valid, hcv.tbAlloc.freeTb_inj,
        hcv.tbAlloc.tbHighWater_supply, hcv.tbAlloc.tbHighWater_le_max⟩
      topSwap_act_le := Nat.zero_le 1, topSwap_valid := fun h => absurd h Nat.zero_ne_one },
    blockPoolRep_clear_topSwap hv.mp_valid (fun _ _ => hwf₂.mem_fits _) hcv habs
      hrep₁ (fun _ _ => hwf₁.mem_fits _),
    hio₂, href.comp_involution σ (fun _ _ => swapRangeIdx_involutive hdisj)
      (fun _ hp => swapRangeIdx_lt hb1 hb2 hp) (fun p _ => by
        obtain ⟨heff, hmod⟩ := undoTopSwap_effBlk_eq hK hact1 hcurK' p
        simp only [BlockPoolState.ownerOf, BlockPoolState.ownerOfTail, BlockPoolState.effBlk,
          BlockPoolState.actCur, ite_eq_right (fun h : (0 : ℕ) = 1 ∧ _ => Nat.zero_ne_one h.1),
          hrep.K_eq, heff, hmod]
        rfl) (fun p hp => (harr₂ p hp).trans (harr₁ p hp)),
    fun hnz => L.io.partner_trans (hpg₁ hnz)
      (L.io.partner_congr_of_outside hwIo hio₁ hioEq hnz)⟩

/-- `Memory.FramedTriple` specification for `fbUndoTopSwapProg` (upper-bound cost `1` when
`bp.topSwapAct = 0` and `81 * bp.topSwapCur + 6` when `bp.topSwapAct = 1`, frame `L.OwnsAddr`). -/
theorem fbUndoTopSwapProg_spec {U V bBits w slack : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hcv : bp.CoreValid) (hrep : BlockPoolRep L.mp bp s₀.mem)
    (hio : L.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp.ownerOf p).1)
      (slotIoPairAt L.io s₀.mem) s_abs) :
    let bp₁ := { bp with topSwapAct := 0 }
    Memory.FramedTriple w s₀ (fbUndoTopSwapProg L)
      (if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 6 else 1) L.OwnsAddr fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        bp₁.CoreValid ∧ BlockPoolRep L.mp bp₁ t.mem ∧ L.io.StateInvWithSlack t.mem bp.nSide slack ∧
        PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp₁.ownerOf p).1)
          (slotIoPairAt L.io t.mem) s_abs ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  obtain ⟨hhb, _, _, _, _, _⟩ := BlockPoolLayout.inFrontier_bounds hfr.1
  unfold fbUndoTopSwapProg
  refine Memory.FramedTriple.mono
    (c := (if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 5 else 0) + 1) ?_
    (by split_ifs <;> omega) fun _ _ h => h
  framed_triple_step
  dsimp only
  rw [hrep.hdr_topSwapAct]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcv.topSwap_act_le with h0 | h1
  · have hbpEq := congrArg (fun a => { bp with topSwapAct := a }) h0.symm
    rw [ite_eq_right (by omega : bp.topSwapAct ≠ 1), ite_eq_right (by omega : bp.topSwapAct ≠ 1)]
    exact (Memory.FramedTriple.pure ⟨rfl, hwf, rfl, hbpEq ▸ hcv, hbpEq ▸ hrep, hio, hbpEq ▸ href,
      fun _ => ⟨rfl, fun _ _ => rfl⟩⟩).mono (Nat.zero_le _) fun _ _ h => h
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact undoTopSwap_active hwf hv hfr hcv hrep h1 hio href

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
