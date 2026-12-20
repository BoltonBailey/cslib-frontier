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

private theorem sys_hdr_word_bounds {L : BlockPoolSysLayout} {w : ℕ} {s : Memory.State}
    (hv : L.Valid w) (hfr : L.inFrontier s.frontier) (hmem : Memory.WellFormed w s) :
    L.mp.hdrBase + 8 ≤ s.frontier ∧ s.frontier < 2 ^ w ∧ s.mem L.mp.hdrBase < 2 ^ w ∧
    16 ≤ 2 ^ w ∧ 0 < L.mp.K ∧ L.mp.K < 2 ^ w ∧
    s.mem L.mp.hdrBase / L.mp.K ≤ s.mem L.mp.hdrBase ∧ 0 < L.io.pgL.w :=
  ⟨(BlockPoolLayout.inFrontier_bounds hfr.1).1, hmem.frontier_fits, hmem.mem_fits L.mp.hdrBase,
    (by decide : 16 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hv.mp_valid.eleven_le_w),
    hv.mp_valid.K_pos, hv.mp_valid.fits_K, Nat.div_le_self _ _, hv.io_valid.hwEq ▸ hv.io_valid.hw⟩

/-! ## Section 1: Tail Pop and Slot Deletion -/

private def fbPopTailWriteProg : BlockPoolSysLayout × ℕ → Memory.Prog Unit
  | (L, last) => do
    slotIoPopBackProg L.io
    Memory.write L.mp.hdrBase last

private theorem frontier_fbPopTailWriteProg (L : BlockPoolSysLayout) (last : ℕ)
    (s : Memory.State) (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPopTailWriteProg (L, last))).frontier = s.frontier := by
  simp only [fbPopTailWriteProg, StateTransitionSpec.clientState_bind, clientState_write]
  exact (rwConfined_slotIoPopBackProg hw Set.Subset.rfl Set.Subset.rfl).frontier_eq

private theorem realizesBounded_fbPopTailWrite :
    RealizesBounded .exact fbPopTailWriteProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_slotIoPopBack] cases ⟨L, _⟩
  exact h.1.io_valid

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
  simp only [fbPopTailAtProg, client_simps, frontier_fbPopTailWriteProg _ _ _ hw,
    frontier_fbSwapTailSlotsProg ⟨L, _, _, _⟩ s hw, ite_self]

private theorem realizesBounded_fbPopTailAt :
    RealizesBounded .exact fbPopTailAtProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbSwapTailSlots, realizesBounded_fbPopTailWrite] cases ⟨L, p⟩
  all_goals
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, _, hdivLe, hwIo⟩ := sys_hdr_word_bounds h.1 h.2 hmem
    have hpW : p < 2 ^ w := hwords 27
    dsimp only [Fits] at *
    try rw [frontier_fbSwapTailSlotsProg _ s hwIo]
    first | exact h.2 | exact hK.ne' | stride_omega

private theorem popTail_owner_eq {fb : FallbackState} {p last : ℕ}
    (hpGe : fb.fullBlocks * fb.K ≤ p) (hlastGe : fb.fullBlocks * fb.K ≤ last) (q : ℕ) :
    ({ fb with
        nSide := last
        ownerTail := (PhysSwap.mk (p - fb.fullBlocks * fb.K)
          (last - fb.fullBlocks * fb.K)).apply fb.ownerTail } : FallbackState).owner q =
      (PhysSwap.mk p last).apply fb.owner q := by
  simp only [FallbackState.owner, PhysSwap.apply_eq_swap, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | omega

private theorem popTail_validWith {fb : FallbackState} {maxT t₁ t₂ : ℕ}
    (hfb : fb.ValidWith maxT) (hlastGe : fb.fullBlocks * fb.K ≤ fb.nSide - 1)
    (ht₁ : t₁ < fb.tailLen) (ht₂ : t₂ < fb.tailLen) :
    ({ fb with
        nSide := fb.nSide - 1
        ownerTail := (PhysSwap.mk t₁ t₂).apply fb.ownerTail } : FallbackState).ValidWith maxT where
  blocks_le := hlastGe
  tail_le := (Nat.sub_le_sub_right (Nat.sub_le fb.nSide 1) _).trans hfb.tail_le
  blk_lt := hfb.blk_lt
  tail_lt t ht := by
    dsimp only at ht ⊢
    rw [PhysSwap.apply_eq_swap]
    apply hfb.tail_lt
    dsimp only [Equiv.swap_apply_def, FallbackState.tailLen] at ht ht₁ ht₂ ⊢
    split_ifs <;> omega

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
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have hK := hv.mp_valid.K_pos
  have hbl := hfb.blocks_le
  have hlastGe : fbBase ≤ last := Nat.le_sub_one_of_lt (hpGe.trans_lt hpLt)
  have ht₁ : p - fbBase < fb.tailLen := Nat.sub_lt_sub_right hpGe hpLt
  have ht₂ : last - fbBase < fb.tailLen :=
    Nat.sub_lt_sub_right hlastGe (Nat.sub_lt (Nat.zero_lt_of_lt hpLt) Nat.one_pos)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  unfold fbPopTailAtProg fbPopTailWriteProg
  iterate 2 framed_triple_step
  rw [show s₀.mem (L.mp.hdrBase + 1) = fb.fullBlocks from rfl,
    show s₀.mem L.mp.hdrBase = fb.nSide from rfl,
    ite_eq_left (by stride_omega : fb.fullBlocks ≤ fb.nSide / L.mp.K),
    ite_eq_left hpGe, ite_eq_left hpLt]
  refine ((fbSwapTailSlotsProg_spec (args := ⟨L, fbBase, p - fbBase, last - fbBase⟩) hwf hv hfr
    hio (ht₁.trans_le (hfb.tail_le.trans hmaxT)) (ht₂.trans_le (hfb.tail_le.trans hmaxT))
    (show fbBase + (p - fbBase) < fb.nSide by omega)
    (show fbBase + (last - fbBase) < fb.nSide by omega)).call (c₂ := 1401)
    (Set.union_subset (fun _ ha => Or.inl (Or.inr ha)) Set.subset_union_right)
    fun _ s₁ ⟨_, hwf₁, hfr₁, hfb₁, hio₁, harr₁, hpg₁⟩ _ =>
      (hv.io_valid.hwEq ▸ slotIoPopBackProg_framedTriple (hwf := hv.io_valid.hwEq ▸ hwf₁)
        (hv.io_valid.hwEq ▸ hv.io_valid) (hfr₁.symm ▸ hfr.2) hio₁ (Nat.zero_lt_of_lt hpLt)).call
        (c₂ := 1) Set.subset_union_right
        fun _ s₂ ⟨_, hwf₂, hfr₂, hio₂Raw, harr₂, hpg₂⟩ hm₁₂ => ?_).mono (by omega) fun _ _ h => h
  have hio₂ := L.io.slack_eq_of_unperm_eq (fun hnz => (hpg₁ hnz).1) ▸ hio₂Raw
  refine ((Memory.FramedTriple.write (S := L.mp.hdrReg) (hfr₂.symm ▸ hfr₁.symm ▸ by omega)
    ((Nat.sub_le _ 1).trans_lt (hwf.mem_fits L.mp.hdrBase))
    ⟨le_rfl, Nat.lt_add_of_pos_right (by decide)⟩ ?_).wellFormed hwf₂).weaken
    (fun _ ha => Or.inl (L.mp.reg_sub_fp.1 ha)) fun _ _ ⟨h, hwf₃⟩ _ => ⟨rfl, hwf₃, h⟩
  have hfb₃ := (extractFallback_writeNSide (val := last) hv.mp_valid (mem := s₂.mem)).trans (by
    rw [extractFallback_congr hv.mp_valid.w_pos fun a ha =>
      hm₁₂.2 a (hfr₁.symm ▸ hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha), hfb₁])
  have hioEq (a : ℕ) (ha : a ∈ L.io.ownedSet) :
      Function.update s₂.mem L.mp.hdrBase last a = s₂.mem a :=
    Function.update_of_ne (fun (h : a = L.mp.hdrBase) => Set.disjoint_left.mp hv.disjoint
      (L.mp.reg_sub_fp.1 ⟨le_rfl, Nat.lt_add_of_pos_right (by decide)⟩) (h ▸ ha)) _ _
  obtain ⟨hio₃, harr₃⟩ := L.io.congr_of_outside hwIo hio₂ hioEq
  rw [show s₀.mem L.mp.hdrBase - 1 = last from rfl, hfb₃]
  exact ⟨hfr₂.trans hfr₁, rfl, popTail_validWith hfb hlastGe ht₁ ht₂, hio₃,
    (href.apply_swap (sw := ⟨p, last⟩) hpLt
      (Nat.sub_lt (Nat.zero_lt_of_lt hpLt) Nat.one_pos)).pop_last
      (Nat.zero_lt_of_lt hpLt) (by rw [PhysSwap.apply_p₂, howP]) (by rw [PhysSwap.apply_p₂, hprP])
      (fun q _ => popTail_owner_eq hpGe hlastGe q)
      (fun q hq => by
        rw [harr₃ q hq, harr₂ q hq, harr₁ q (by omega),
          Nat.add_sub_of_le hpGe, Nat.add_sub_of_le hlastGe]),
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
  simp only [fbDemotePopRunProg, client_simps, frontier_fbPopTailAtProg _ _ _ hw,
    frontier_fbDemoteBlkProg (L, blk) s hw, ite_self]

private theorem realizesBounded_fbDemotePopRun :
    RealizesBounded .exact fbDemotePopRunProg
      (WordEncoding.encode (α := (BlockPoolSysLayout × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w ((L, _), off) s => L.Valid w ∧ L.inFrontier s.frontier ∧ off < L.mp.K)
      (fun _ _ => 0) := by
  realize [realizesBounded_fbDemoteBlk, realizesBounded_fbPopTailAt] cases ⟨⟨L, blk⟩, off⟩
  all_goals
    obtain ⟨hv, hfr, hoff⟩ := h
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, _, hdivLe, hwIo⟩ := sys_hdr_word_bounds hv hfr hmem
    dsimp only [Fits] at *
    try rw [frontier_fbDemoteBlkProg (L, blk) s hwIo]
    first | exact hfr | exact hK.ne' | stride_omega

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
  simp only [fbDeleteSlotProg, client_simps, frontier_fbDemotePopRunProg _ _ _ _ hw,
    frontier_fbMaybePromoteProg L s hw, frontier_fbPopTailAtProg L hitP s hw, ite_self]

/-- Parameter-free `RealizesBounded .exact` certificate for `fbDeleteSlotProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbDeleteSlot :
    RealizesBounded .exact fbDeleteSlotProg
      (WordEncoding.encode (α := BlockPoolSysLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbMaybePromote, realizesBounded_fbDemotePopRun,
    realizesBounded_fbPopTailAt] cases ⟨L, hitP⟩
  all_goals
    obtain ⟨hhb, hfrW, _, h2w, hK, hKlt, _, hwIo⟩ := sys_hdr_word_bounds h.1 h.2 hmem
    have hpW : hitP < 2 ^ w := hwords 27
    have hdivLe : hitP / L.mp.K ≤ hitP := Nat.div_le_self _ _
    have hmodLt : hitP % L.mp.K < L.mp.K := Nat.mod_lt hitP hK
    dsimp only [Fits] at *
    try rw [frontier_fbMaybePromoteProg L s hwIo]
    first | exact h.2 | exact hK.ne' | exact hmodLt | omega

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
  set fb := extractFallback L.mp s₀.mem
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have hK := hv.mp_valid.K_pos
  have h68 : 6 * L.mp.M * L.mp.K ≤ 8 * L.mp.M * L.mp.K := by stride_omega
  unfold fbDeleteSlotProg
  framed_triple_step
  rw [show s₀.mem (L.mp.hdrBase + 1) = fb.fullBlocks from rfl]
  by_cases hltBlk : hitP / L.mp.K < fb.fullBlocks
  · rw [ite_eq_left hltBlk]
    have hdmEq : hitP / L.mp.K * L.mp.K + hitP % L.mp.K = hitP :=
      Nat.mul_comm _ L.mp.K ▸ Nat.div_add_mod _ _
    refine ((fbMaybePromoteProg_spec hwf hv hfr hfb (fun hgt =>
      Nat.lt_of_mul_lt_mul_right (a := L.mp.K)
        (Nat.lt_of_add_right_lt ((Nat.add_lt_of_lt_sub' hgt).trans_le (hnsFit hltBlk))))
      hio href).call (c₂ := 7 * fb.tailLen + 86 * L.mp.K + 1512) Set.Subset.rfl
      fun _ s₁ ⟨_, hwf₁, hfr₁, hns₁, hblkLe₁, htl₁, hval₁, hio₁, href₁, hlow₁, hpg₁⟩ _ =>
        ?_).mono (Nat.le_of_eq (by ring)) fun _ _ h => h
    set fb1 := (extractFallback L.mp s₁.mem).fullBlocks
    have hblkLt₁ : hitP / L.mp.K < fb1 := hltBlk.trans_le hblkLe₁
    have htlLe : (extractFallback L.mp s₁.mem).tailLen ≤ fb.tailLen :=
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right L.mp.K hblkLe₁) _).trans_eq (congrArg (· - _) hns₁)
    unfold fbDemotePopRunProg
    iterate 2 framed_triple_step
    rw [show s₁.mem (L.mp.hdrBase + 1) = fb1 from rfl,
      show s₁.mem L.mp.hdrBase = fb.nSide from hns₁,
      ite_eq_left hblkLt₁,
      ite_eq_left ((Nat.le_div_iff_mul_le hK).mpr (hval₁.blocks_le.trans hns₁.le))]
    refine ((fbDemoteBlkProg_spec hwf₁ hv (hfr₁.symm ▸ hfr) hval₁ h68
      (Nat.le_of_mul_le_mul_right (hval₁.blocks_le.trans (hns₁.symm ▸ hnsFit hltBlk)) hK)
      htl₁ hblkLt₁ (hns₁.symm ▸ hio₁) (hns₁.symm ▸ href₁)).call (c₂ := 1495) Set.Subset.rfl
      fun _ s₂ ⟨_, hwf₂, hfr₂, hns₂, hblk₂, hval₂, hio₂, href₂, hslot₂, hpg₂⟩ _ => ?_).mono
      (by omega) fun _ _ h => h
    have hlsLt : (fb1 - 1) * L.mp.K + hitP % L.mp.K < (extractFallback L.mp s₂.mem).nSide :=
      (Nat.add_lt_add_left (Nat.mod_lt hitP hK) _).trans_le (hns₂.symm ▸
        ((Nat.add_one_mul _ L.mp.K).symm.trans
          (congrArg (· * L.mp.K)
            (Nat.sub_add_cancel (Nat.one_le_of_lt hblkLt₁)))) ▸ hval₁.blocks_le)
    obtain ⟨hprLs, howLs⟩ := hslot₂ (hitP % L.mp.K) (Nat.mod_lt hitP hK)
    obtain ⟨hprLo, howLo⟩ := hlow₁ hitP ((Nat.div_lt_iff_lt_mul hK).mp hltBlk)
    exact (fbPopTailAtProg_spec hwf₂ hv (hfr₂.symm ▸ hfr₁.symm ▸ hfr) hval₂ h68
      (hns₂.symm ▸ hio₂) (hns₂.symm ▸ href₂) (hblk₂ ▸ Nat.le_add_right _ _) hlsLt u
      ((hdmEq ▸ howLs).trans (howLo.trans howP))
      ((congrArg Prod.fst ((hdmEq ▸ hprLs).trans hprLo)).trans hprP)).mono le_rfl
      fun _ _ ⟨hr, hwf₃, hfr₃, hns₃, hval₃, hio₃, href₃, hpg₃⟩ =>
        ⟨hr, hwf₃, hfr₃.trans (hfr₂.trans hfr₁),
          hns₃.trans (congrArg (· - 1) (hns₂.trans hns₁)), hval₃,
          ((L.io.slack_eq_of_unperm_eq (fun hnz => (hpg₂ hnz).1)).trans
            (L.io.slack_eq_of_unperm_eq (fun hnz => (hpg₁ hnz).1))) ▸ (hns₂.trans hns₁) ▸ hio₃,
          (hns₂.trans hns₁) ▸ href₃, fun hnz =>
          L.io.partner_trans_sub_one (hv.io_valid.hwEq ▸ hv.io_valid.hw)
            ((hns₂.trans hns₁) ▸ hio₃) (fun _ _ => rfl) hnz
            (L.io.partner_trans (hpg₁ hnz) (hpg₂ hnz)) (hpg₃ hnz)⟩
  · rw [ite_eq_right hltBlk]
    exact (fbPopTailAtProg_spec hwf hv hfr hfb h68 hio href
      (Nat.le_of_not_lt fun h => hltBlk ((Nat.div_lt_iff_lt_mul hK).mpr h)) hpLt u howP hprP).mono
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
  simp only [fbUndoTopSwapProg, client_simps, frontier_fbSwapRangeProg ⟨L, _, _, _⟩ s hw, ite_self]

/-- Parameter-free `RealizesBounded .exact` certificate for `fbUndoTopSwapProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbUndoTopSwap :
    RealizesBounded .exact fbUndoTopSwapProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbSwapRange] cases L
  all_goals
    obtain ⟨hhb, hfrW, hnsW, h2w, hK, _, hdivLe, _⟩ := sys_hdr_word_bounds h.1 h.2 hmem
    dsimp only [Fits] at *
    first | exact hK.ne' | stride_omega

private theorem undoTopSwap_effBlk_eq {bp : BlockPoolState} {k : ℕ} (hk : 0 < k)
    (hact1 : bp.topSwapAct = 1) (hcurK : bp.topSwapCur < k) (p : ℕ) :
    let σ := swapRangeIdx (bp.topSwapSrc * k) (bp.topSwapDst * k) bp.topSwapCur
    p / k = bp.effBlk (σ p / k) (σ p % k) ∧ p % k = σ p % k := by
  have hdm (c r : ℕ) (hr : r < k) : (c * k + r) / k = c ∧ (c * k + r) % k = r :=
    ⟨by rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero],
     by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  have hit (a b : ℕ) (ha1 : a * k ≤ p) (ha2 : p < a * k + bp.topSwapCur)
      (hsw : Equiv.swap bp.topSwapSrc bp.topSwapDst b = a) :
      p / k = bp.effBlk ((b * k + (p - a * k)) / k) ((b * k + (p - a * k)) % k) ∧
        p % k = (b * k + (p - a * k)) % k := by
    have hr : p - a * k < k := by omega
    rw [(hdm b _ hr).1, (hdm b _ hr).2, BlockPoolState.effBlk, ite_eq_left ⟨hact1, by omega⟩, hsw]
    have h := hdm a _ hr
    rwa [Nat.add_sub_of_le ha1] at h
  dsimp only [swapRangeIdx]
  split_ifs with h1 h2
  · exact hit _ _ h1.1 h1.2 (Equiv.swap_apply_right _ _)
  · exact hit _ _ h2.1 h2.2 (Equiv.swap_apply_left _ _)
  · refine ⟨?_, rfl⟩
    unfold BlockPoolState.effBlk
    split_ifs with hc
    · exact (Equiv.swap_apply_of_ne_of_ne (fun he => h1 ⟨by stride_omega, by stride_omega⟩)
        (fun he => h2 ⟨by stride_omega, by stride_omega⟩)).symm
    · rfl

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
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  refine (Memory.FramedTriple.read_bind
    (c := if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 5 else 0) (by omega) ?_).mono
    (by split_ifs <;> omega) fun _ _ h => h
  rw [hrep.hdr_topSwapAct]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcv.topSwap_act_le with h0 | h1
  · have hbpEq := congrArg (fun a => { bp with topSwapAct := a }) h0.symm
    rw [ite_eq_right (by omega : bp.topSwapAct ≠ 1), ite_eq_right (by omega : bp.topSwapAct ≠ 1)]
    exact Memory.FramedTriple.pure ⟨rfl, hwf, rfl, hbpEq ▸ hcv, hbpEq ▸ hrep, hio, hbpEq ▸ href,
      fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  · rw [ite_eq_left h1, ite_eq_left h1]
    obtain ⟨hcurK, hsrcB, hdstB, _, hne⟩ := hcv.topSwap_valid h1
    have hK := hv.mp_valid.K_pos
    have hcurK' : bp.topSwapCur < L.mp.K := hrep.K_eq ▸ hcurK
    have hbfLe : bp.bFull * L.mp.K ≤ bp.nSide := hrep.K_eq ▸ Nat.div_mul_le_self bp.nSide bp.K
    have hb1 : bp.topSwapSrc * L.mp.K + bp.topSwapCur ≤ bp.nSide := by stride_omega
    have hb2 : bp.topSwapDst * L.mp.K + bp.topSwapCur ≤ bp.nSide := by stride_omega
    have hdisj : bp.topSwapSrc * L.mp.K = bp.topSwapDst * L.mp.K ∨
        bp.topSwapSrc * L.mp.K + bp.topSwapCur ≤ bp.topSwapDst * L.mp.K ∨
        bp.topSwapDst * L.mp.K + bp.topSwapCur ≤ bp.topSwapSrc * L.mp.K :=
      Or.inr ((lt_or_gt_of_ne hne).imp (fun _ => by stride_omega) fun _ => by stride_omega)
    iterate 4 framed_triple_step
    rw [show s₀.mem L.mp.hdrBase = bp.nSide from hrep.hdr_nSide, hrep.hdr_topSwapSrc,
      hrep.hdr_topSwapDst, hrep.hdr_topSwapCur, ite_eq_left (by stride_omega : bp.topSwapSrc ≤ _),
      ite_eq_left (by stride_omega : bp.topSwapDst ≤ bp.nSide / L.mp.K)]
    refine (fbSwapRangeProg_spec (args := ⟨L, bp.topSwapSrc * L.mp.K, bp.topSwapDst * L.mp.K,
        bp.topSwapCur⟩) hwf hv hfr hio hb1 hb2 hdisj).call (c₂ := 1) Set.subset_union_right
      fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpg₁⟩ hm₁ =>
        (ft_wrHdr_abs hv.mp_valid hwf₁ (hfr₁.symm ▸ hfr.1) (j := 4) (by decide)
          (Nat.two_pow_pos w)).weaken (fun _ ha => Or.inl (L.mp.reg_sub_fp.1 ha))
          fun _ t ⟨_, hfr₂, hwf₂, habs⟩ hm₂ => ?_
    have hrep₁ := BlockPoolRep.congr_mem hv.mp_valid hcv hrep fun a ha =>
      hm₁.2 a (hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
    have hioEq (a : ℕ) (ha : a ∈ L.io.ownedSet) : t.mem a = s₁.mem a := hm₂.2 a
      (hfr₁.symm ▸ hfr.2.mem_owned_lt ha) fun h =>
        Set.disjoint_left.mp hv.disjoint (L.mp.reg_sub_fp.1 h) ha
    have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
    obtain ⟨hio₂, harr₂⟩ := L.io.congr_of_outside hwIo hio₁ hioEq
    have hh (j : ℕ) (hj : j < 8) (hne : j ≠ 4) :
        t.mem (L.mp.hdrBase + j) = s₁.mem (L.mp.hdrBase + j) := by
      rw [← L.mp.abs_hdr (m := t.mem) hv.mp_valid hj (hv.mp_valid.hwEq ▸ hwf₂.mem_fits _), habs,
        Function.update_of_ne (fun h => hne (BlockPoolCell.hdr.inj h)),
        L.mp.abs_hdr (m := s₁.mem) hv.mp_valid hj (hv.mp_valid.hwEq ▸ hwf₁.mem_fits _)]
    refine ⟨rfl, hwf₂, hfr₂.trans hfr₁, { hcv with
      tbAlloc := { hcv.tbAlloc with }, topSwap_act_le := Nat.zero_le 1,
      topSwap_valid := fun h => absurd h Nat.zero_ne_one },
      BlockPoolRep.of_nonHdr_abs hv.mp_valid hcv hrep₁ (fun j hj => hh j (by omega) (by omega))
        (by rw [← L.mp.abs_hdr (m := t.mem) hv.mp_valid (by decide)
            (hv.mp_valid.hwEq ▸ hwf₂.mem_fits _), habs, Function.update_self])
        ((hh 5 (by decide) (by decide)).trans hrep₁.hdr_topSwapSrc)
        ((hh 6 (by decide) (by decide)).trans hrep₁.hdr_topSwapDst)
        ((hh 7 (by decide) (by decide)).trans hrep₁.hdr_topSwapCur)
        (fun c hc _ => by rw [habs, Function.update_of_ne (hc 4)]),
      hio₂, href.comp_involution _ (fun _ _ => swapRangeIdx_involutive hdisj)
        (fun _ hp => swapRangeIdx_lt hb1 hb2 hp) (fun p _ => by
          obtain ⟨heff, hmod⟩ := undoTopSwap_effBlk_eq hK h1 hcurK' p
          simp only [BlockPoolState.ownerOf, BlockPoolState.ownerOfTail, BlockPoolState.effBlk,
            BlockPoolState.actCur, ite_eq_right (fun h : (0 : ℕ) = 1 ∧ _ => Nat.zero_ne_one h.1),
            hrep.K_eq, heff, hmod]) (fun p hp => (harr₂ p hp).trans (harr₁ p hp)),
      fun hnz => L.io.partner_trans (hpg₁ hnz) (L.io.partner_congr_of_outside hwIo hio₁ hioEq hnz)⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
