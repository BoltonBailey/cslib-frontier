/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackSwapProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Deterministic `1 · OPT` Fallback Pool Block Promotion (`FallbackPromoteProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024]), stacked on
`FallbackSwapProg` to formalize single-block pigeonhole tail promotion for the deterministic
`1 · OPT` fallback pool (`fallbackMode = 1`). Fallback insertion/deletion drivers and epoch
migration consume `fbPromoteOneBlockProg` under `#3167` and `#5356`.

`fbPromoteOneBlockProg` reads `nSide` and `fullBlocks`, locates a heavy bucket with
`fbFindHeavyBktLoopProg` whenever `L.mp.M * L.mp.K ≤ tailLen`, privately partitions `L.mp.K` of
its tail items into the front of the tail (`fbPartHeavyProg`), writes `ownerBlk[fb0] := bStar`,
shifts remaining tail owners left by `L.mp.K`, and advances `fullBlocks` to `fb0 + 1`
(`RealizesBounded .exact`, `¬ReadsWidth`, frame `L.OwnsAddr`). When `tailLen < L.mp.M * L.mp.K`,
it returns `s₀` unchanged in cost `2` (`fbPromoteOneBlockProg_noop_spec`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbPromoteOneBlockProg`:
  guarded single-block pigeonhole tail promotion program.

## Main results

* `frontier_fbPromoteOneBlockProg`, `realizesBounded_fbPromoteOneBlock`,
  `fbPromoteOneBlockProg_spec`, `fbPromoteOneBlockProg_noop_spec`: frontier preservation,
  `RealizesBounded .exact` (`¬ReadsWidth`), promotion specification, and short-tail no-op
  specification for `fbPromoteOneBlockProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset

private theorem exists_tail_match_of_lt_card {n k b : ℕ} {f : ℕ → ℕ}
    (h : k < ((Finset.range n).filter (fun i => f i = b)).card) :
    ∃ j, k ≤ j ∧ j < n ∧ f j = b := by
  by_contra hno
  push Not at hno
  have hsub : (Finset.range n).filter (fun i => f i = b) ⊆ Finset.range k := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact Nat.lt_of_not_ge fun hge => hno i hge hi.1 hi.2
  exact absurd (Finset.card_range k ▸ Finset.card_le_card hsub) (Nat.not_le_of_gt h)

private theorem filter_card_comp_swap {n k src b : ℕ} {f : ℕ → ℕ}
    (hk : k < n) (hsrc : src < n) :
    ((Finset.range n).filter (fun i => f (Equiv.swap k src i) = b)).card =
      ((Finset.range n).filter (fun i => f i = b)).card :=
  Finset.card_equiv (Equiv.swap k src) fun i => by
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_left_iff]
    intro _
    dsimp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-! ## Section 1: Heavy-Bucket Tail Partitioning (`fbPartHeavyProg`) -/

/-- Register-encoded argument bundle (`30` words) for internal `fbPartHeavyProg`. -/
private structure FbPartArgs where
  sysL : BlockPoolSysLayout
  fbBase : ℕ
  tailLen : ℕ
  bStar : ℕ
  deriving DecidableEq

private word_enc_structure encFbPartArgs : FbPartArgs where
  sysL : encBlockPoolSysLayout, fbBase : wordWords, tailLen : wordWords, bStar : wordWords

private instance : WordEncoding FbPartArgs := ⟨30, encFbPartArgs⟩

private def fbPartHeavyStepProg : FbPartArgs × ℕ → Memory.Prog ℕ
  | (args, dst) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read args.sysL.mp.hdrBase
    if dst < args.tailLen then do
      let src ← fbFindMatchLoopProg ⟨args.sysL.mp, args.tailLen, args.bStar, dst⟩
      fbSwapTailSlotsProg ⟨args.sysL, args.fbBase, dst, src⟩
      pure (dst + 1)
    else pure dst

private def FbPartStepPre (w : ℕ) : FbPartArgs × ℕ → Memory.State → Prop
  | (args, _), s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier

private theorem frontier_fbPartHeavyStep (args : FbPartArgs) (dst : ℕ) (s : Memory.State)
    (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPartHeavyStepProg (args, dst))).frontier = s.frontier := by
  simp only [fbPartHeavyStepProg, client_simps, clientState_fbFindMatchLoopProg]
  split_ifs
  · exact frontier_fbSwapTailSlotsProg ⟨args.sysL, args.fbBase, dst, _⟩ s hw
  · rfl

private theorem realizesBounded_fbPartHeavyStep :
    RealizesBounded .exact fbPartHeavyStepProg
      (WordEncoding.encode (α := FbPartArgs × ℕ)) (WordEncoding.encode (α := ℕ))
      FbPartStepPre (fun _ _ => 0) := by
  realize [realizesBounded_fbFindMatchLoop, realizesBounded_fbSwapTailSlots] cases ⟨args, dst⟩
  all_goals
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    have := (BlockPoolLayout.inFrontier_bounds hmpFr).1
    have := hmem.frontier_fits
    have : args.tailLen < 2 ^ w := hwords 28
    try rw [clientState_fbFindMatchLoopProg] at *
    first | exact hv.mp_valid | exact ⟨hmpFr, hioFr⟩ | fits

private theorem owner_after_tailSwap {mp : BlockPoolLayout} {m₀ m₁ : ℕ → ℕ} {dst src : ℕ}
    (hfb₁ : extractFallback mp m₁ =
      { extractFallback mp m₀ with
        ownerTail := (PhysSwap.mk dst src).apply (extractFallback mp m₀).ownerTail }) (p : ℕ) :
    (extractFallback mp m₁).owner p =
      (PhysSwap.mk ((extractFallback mp m₀).fullBlocks * mp.K + dst)
        ((extractFallback mp m₀).fullBlocks * mp.K + src)).apply
        (extractFallback mp m₀).owner p := by
  simp only [FallbackState.owner, hfb₁, PhysSwap.apply_eq_swap,
    show (extractFallback mp m₀).K = mp.K from rfl, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | omega | exact congrArg (extractFallback mp m₀).ownerTail (by omega)

/-- Loop-body invariant preserved across each iteration of `fbPartHeavyProg`. -/
private structure PartInv (U V bBits slack maxT : ℕ) (hBkt : ℕ → ℕ)
    (s_abs : Fin U → Option (Fin V)) (args : FbPartArgs) (fb : FallbackState)
    (s₀ : Memory.State) (w k dst : ℕ) (t : Memory.State) : Prop where
  dst_eq : dst = k
  wf : Memory.WellFormed w t
  fr_eq : t.frontier = s₀.frontier
  nSide_eq : (extractFallback args.sysL.mp t.mem).nSide = fb.nSide
  fb_eq : (extractFallback args.sysL.mp t.mem).fullBlocks = fb.fullBlocks
  blk_eq : (extractFallback args.sysL.mp t.mem).ownerBlk = fb.ownerBlk
  valid : (extractFallback args.sysL.mp t.mem).ValidWith maxT
  pref : ∀ i < k, (extractFallback args.sysL.mp t.mem).ownerTail i = args.bStar
  io_inv : args.sysL.io.StateInvWithSlack t.mem fb.nSide slack
  refines : PoolItemsRefines U V bBits hBkt fb.nSide (extractFallback args.sysL.mp t.mem).owner
    (slotIoPairAt args.sysL.io t.mem) s_abs
  low_eq : ∀ p < args.fbBase, slotIoPairAt args.sysL.io t.mem p = slotIoPairAt args.sysL.io s₀.mem p
  partner_eq : args.sysL.io.usePaged ≠ 0 →
    extractPageUnperm args.sysL.io.pgL t.mem = extractPageUnperm args.sysL.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair args.sysL.io.pgL s₀.mem).virtLen args.sysL.io.partner.side,
      slotIoPairAt args.sysL.io.partner t.mem idx = slotIoPairAt args.sysL.io.partner s₀.mem idx

private theorem partInv_step_valid {mp : BlockPoolLayout} {m₀ m₁ : ℕ → ℕ}
    {maxT tailLen dst src : ℕ} (hval : (extractFallback mp m₀).ValidWith maxT)
    (htl₀ : (extractFallback mp m₀).tailLen = tailLen)
    (hdst : dst < tailLen) (hsrc : src < tailLen)
    (hfb₁ : extractFallback mp m₁ =
      { extractFallback mp m₀ with
        ownerTail := (PhysSwap.mk dst src).apply (extractFallback mp m₀).ownerTail }) :
    (extractFallback mp m₁).ValidWith maxT where
  blocks_le := hfb₁ ▸ hval.blocks_le
  tail_le := (congrArg FallbackState.tailLen hfb₁).symm ▸ hval.tail_le
  blk_lt := hfb₁ ▸ hval.blk_lt
  tail_lt i hi := by
    simp only [FallbackState.tailLen, hfb₁, PhysSwap.apply_eq_swap, Equiv.swap_apply_def] at hi ⊢
    have hi₀ : i < tailLen := htl₀ ▸ hi
    split_ifs <;> exact hval.tail_lt _ (htl₀.symm ▸ by omega)

private theorem partInv_step {U V bBits slack maxT count w k dst : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {args : FbPartArgs} {fb : FallbackState}
    {s₀ t : Memory.State} (hv : args.sysL.Valid w) (hfr : args.sysL.inFrontier s₀.frontier)
    (hK : fb.K = args.sysL.mp.K)
    (hbase : args.fbBase = fb.fullBlocks * args.sysL.mp.K) (htl : args.tailLen = fb.tailLen)
    (hmaxT : maxT ≤ 8 * args.sysL.mp.M * args.sysL.mp.K)
    (hcnt : count ≤ ((Finset.range args.tailLen).filter
      (fun i => (extractFallback args.sysL.mp t.mem).ownerTail i = args.bStar)).card)
    (hk : k < count) (hi : PartInv U V bBits slack maxT hBkt s_abs args fb s₀ w k dst t) :
    Memory.FramedTriple w t (fbPartHeavyStepProg (args, dst)) (3 * args.tailLen + 93)
      (args.sysL.mp.tailOwnerReg ∪ args.sysL.io.ownedSet) fun r t₁ =>
        count ≤ ((Finset.range args.tailLen).filter
          (fun i => (extractFallback args.sysL.mp t₁.mem).ownerTail i = args.bStar)).card ∧
        PartInv U V bBits slack maxT hBkt s_abs args fb s₀ w (k + 1) r t₁ := by
  cases hi.dst_eq
  have hmpFr := hi.fr_eq ▸ hfr.1
  rw [FallbackState.tailLen, hK] at htl
  have htlT : (extractFallback args.sysL.mp t.mem).tailLen = args.tailLen := by
    simp only [FallbackState.tailLen, hi.nSide_eq, hi.fb_eq, htl]
    rfl
  obtain ⟨j, hjGe, hjLt, hjEq⟩ := exists_tail_match_of_lt_card (hk.trans_le hcnt)
  have hkLt := hjGe.trans_lt hjLt
  have hhdr := (BlockPoolLayout.inFrontier_bounds hmpFr).1
  unfold fbPartHeavyStepProg
  framed_triple_step
  rw [ite_eq_left hkLt]
  have htl8 := (htlT ▸ hi.valid.tail_le).trans hmaxT
  have hltK := Nat.add_lt_of_lt_sub' (hbase ▸ htl ▸ hkLt)
  refine ((fbFindMatchLoop_spec (args := ⟨args.sysL.mp, args.tailLen, args.bStar, k⟩)
    hv.mp_valid hmpFr htl8 ⟨j, hjGe, hjLt, hjEq⟩).mono
    (Nat.mul_le_mul_left 3 (Nat.sub_le _ _)) fun _ _ h => h).call
    (c₂ := 92) (Set.empty_subset _) fun src tM ⟨htM, hsrcGe, hsrcLt, hsrcEq⟩ _ => ?_
  rw [htM]
  have hltS := Nat.add_lt_of_lt_sub' (hbase ▸ htl ▸ hsrcLt)
  refine (fbSwapTailSlotsProg_spec (args := ⟨args.sysL, args.fbBase, k, src⟩) hi.wf hv
    (hi.fr_eq ▸ hfr) hi.io_inv (hkLt.trans_le htl8) (hsrcLt.trans_le htl8) hltK hltS).call
    (c₂ := 0) Set.Subset.rfl fun _ t₁ ⟨_, hwf₁, hfr₁, hfb₁, hio₁, harr₁, hpart₁⟩ _ =>
    Memory.FramedTriple.pure ?_
  dsimp only at hsrcGe hsrcLt hfb₁ hio₁ harr₁ hpart₁
  refine ⟨by simpa only [hfb₁, PhysSwap.apply_eq_swap,
      filter_card_comp_swap hkLt hsrcLt] using hcnt,
    rfl, hwf₁, hfr₁.trans hi.fr_eq, hfb₁ ▸ hi.nSide_eq, hfb₁ ▸ hi.fb_eq, hfb₁ ▸ hi.blk_eq,
    partInv_step_valid hi.valid htlT hkLt hsrcLt hfb₁, fun i hiLt => ?_, hio₁, ?_, fun p hp => ?_,
    fun hnz => args.sysL.io.partner_trans (hi.partner_eq hnz) (hpart₁ hnz)⟩
  · simp only [hfb₁, PhysSwap.apply_eq_swap, Equiv.swap_apply_def]
    split_ifs <;> first | exact hsrcEq | omega | exact hi.pref i (by omega)
  · refine (hi.refines.apply_swap hltK hltS).congr (fun p _ => ?_) harr₁
    simpa only [hi.fb_eq, ← hbase] using owner_after_tailSwap hfb₁ p
  · rw [harr₁ p (hp.trans_le (hbase ▸ hi.fb_eq ▸ hi.nSide_eq ▸ hi.valid.blocks_le)),
      (PhysSwap.mk (args.fbBase + k) (args.fbBase + src)).apply_of_ne _ (p := p)
        (Nat.ne_of_lt (hp.trans_le (Nat.le_add_right _ _)))
        (Nat.ne_of_lt (hp.trans_le (Nat.le_add_right _ _)))]
    exact hi.low_eq p hp

private def fbPartHeavyProg : FbPartArgs × ℕ → Memory.Prog Unit
  | (args, count) => do
    let _ ← iterate fbPartHeavyStepProg args count 0
    pure ()

private theorem frontier_fbPartHeavyProg (args : FbPartArgs) (count : ℕ) (s : Memory.State)
    (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPartHeavyProg (args, count))).frontier = s.frontier := by
  simp only [fbPartHeavyProg, client_simps]
  exact (iterationSafe_of_frontier fbPartHeavyStepProg
    (fun _ a _ => 0 < a.sysL.io.pgL.w) (w := 0)
    (fun dst st _ => frontier_fbPartHeavyStep args dst st hw) hw count 0).2

private theorem realizesBounded_fbPartHeavy :
    RealizesBounded .exact fbPartHeavyProg
      (WordEncoding.encode (α := FbPartArgs × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (args, _) s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier)
      (fun _ _ => 0) := by
  realize [realizesBounded_fbPartHeavyStep] cases ⟨args, count⟩
  exact (iterationSafe_of_frontier fbPartHeavyStepProg
    (fun w a fr => a.sysL.Valid w ∧ a.sysL.inFrontier fr)
    (fun dst t ha => frontier_fbPartHeavyStep args dst t (ha.1.io_valid.hwEq ▸ ha.1.io_valid.hw))
    h count 0).1

private theorem fbPartHeavyProg_spec {U V bBits w slack maxT count : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {args : FbPartArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : args.sysL.Valid w)
    (hfr : args.sysL.inFrontier s₀.frontier)
    (hbase : args.fbBase = (extractFallback args.sysL.mp s₀.mem).fullBlocks * args.sysL.mp.K)
    (htl : args.tailLen = (extractFallback args.sysL.mp s₀.mem).tailLen)
    (hfb : (extractFallback args.sysL.mp s₀.mem).ValidWith maxT)
    (hmaxT : maxT ≤ 8 * args.sysL.mp.M * args.sysL.mp.K)
    (hio : args.sysL.io.StateInvWithSlack s₀.mem (extractFallback args.sysL.mp s₀.mem).nSide slack)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback args.sysL.mp s₀.mem).nSide
      (extractFallback args.sysL.mp s₀.mem).owner (slotIoPairAt args.sysL.io s₀.mem) s_abs)
    (hcnt : count ≤ ((Finset.range args.tailLen).filter
      (fun i => (extractFallback args.sysL.mp s₀.mem).ownerTail i = args.bStar)).card) :
    let fb := extractFallback args.sysL.mp s₀.mem
    Memory.FramedTriple w s₀ (fbPartHeavyProg (args, count)) ((3 * args.tailLen + 93) * count)
      (args.sysL.mp.tailOwnerReg ∪ args.sysL.io.ownedSet) fun r t =>
        let fb' := extractFallback args.sysL.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        fb'.nSide = fb.nSide ∧ fb'.fullBlocks = fb.fullBlocks ∧ fb'.ownerBlk = fb.ownerBlk ∧
        fb'.ValidWith maxT ∧ (∀ i < count, fb'.ownerTail i = args.bStar) ∧
        args.sysL.io.StateInvWithSlack t.mem fb.nSide slack ∧
        PoolItemsRefines U V bBits hBkt fb.nSide fb'.owner (slotIoPairAt args.sysL.io t.mem) s_abs ∧
        (∀ p < args.fbBase,
          slotIoPairAt args.sysL.io t.mem p = slotIoPairAt args.sysL.io s₀.mem p) ∧
        (args.sysL.io.usePaged ≠ 0 →
          extractPageUnperm args.sysL.io.pgL t.mem = extractPageUnperm args.sysL.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair args.sysL.io.pgL s₀.mem).virtLen args.sysL.io.partner.side,
            slotIoPairAt args.sysL.io.partner t.mem idx =
              slotIoPairAt args.sysL.io.partner s₀.mem idx) := by
  set fb := extractFallback args.sysL.mp s₀.mem
  unfold fbPartHeavyProg
  refine (Memory.FramedTriple.iterate (safe := FbPartStepPre) (c := 3 * args.tailLen + 93)
    (S := args.sysL.mp.tailOwnerReg ∪ args.sysL.io.ownedSet)
    (Q := PartInv U V bBits slack maxT hBkt s_abs args fb s₀ w count)
    (fun k dst t =>
      count ≤ ((Finset.range args.tailLen).filter
        (fun i => (extractFallback args.sysL.mp t.mem).ownerTail i = args.bStar)).card ∧
      PartInv U V bBits slack maxT hBkt s_abs args fb s₀ w k dst t)
    ⟨hcnt, rfl, hwf, rfl, rfl, rfl, rfl, hfb, fun _ h => absurd h (Nat.not_lt_zero _),
      hio, href, fun _ _ => rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    (fun k hk dst t ⟨hcntT, hiT⟩ _ =>
      ⟨⟨hv, hiT.fr_eq ▸ hfr⟩, partInv_step hv hfr rfl hbase htl hmaxT hcntT hk hiT⟩)
    fun _ _ h _ => h.2).2.call (c₂ := 0) Set.Subset.rfl fun _ _ hi _ =>
      Memory.FramedTriple.pure ⟨rfl, hi.wf, hi.fr_eq, hi.nSide_eq, hi.fb_eq, hi.blk_eq, hi.valid,
        hi.pref, hi.io_inv, hi.refines, hi.low_eq, hi.partner_eq⟩

/-! ## Section 2: Tail-Owner Left Shift (`fbShiftLeftProg`) -/

/-- Register-encoded argument bundle (`14` words) for internal `fbShiftLeftProg`. -/
private structure FbShiftArgs where
  mp : BlockPoolLayout
  shift : ℕ
  deriving DecidableEq

private word_enc_structure encFbShiftArgs : FbShiftArgs where
  mp : encBlockPoolLayout, shift : wordWords

private instance : WordEncoding FbShiftArgs := ⟨14, encFbShiftArgs⟩

private def fbShiftLeftStepProg : FbShiftArgs × ℕ → Memory.Prog ℕ
  | (args, t) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read args.mp.hdrBase
    if t < 8 * args.mp.M * args.mp.K then
      if args.shift < 8 * args.mp.M * args.mp.K - t then do
        let v ← rdTailOwnerProg (args.mp, 2 * (t + args.shift))
        wrTailOwnerProg (args.mp, (2 * t, v))
        pure (t + 1)
      else pure t
    else pure t

private def FbShiftStepPre (w : ℕ) : FbShiftArgs × ℕ → Memory.State → Prop
  | (args, _), s => args.mp.Valid w ∧ args.mp.inFrontier s.frontier

private theorem frontier_fbShiftLeftStep (args : FbShiftArgs) (t : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbShiftLeftStepProg (args, t))).frontier = s.frontier := by
  simp only [fbShiftLeftStepProg, client_simps, clientState_rdTailOwnerProg]
  split_ifs <;> rfl

private theorem realizesBounded_fbShiftLeftStep :
    RealizesBounded .exact fbShiftLeftStepProg
      (WordEncoding.encode (α := FbShiftArgs × ℕ)) (WordEncoding.encode (α := ℕ))
      FbShiftStepPre (fun _ _ => 0) := by
  realize [realizesBounded_rdTailOwner, realizesBounded_wrTailOwner] cases ⟨args, t⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := meta_tail_step_bounds hv hfr hmem
    try rw [clientResult_rdTailOwnerProg] at *
    dsimp only [Fits] at *
    first | exact hv.fits_readPacked_ptr |
      exact (BlockPoolLayout.tailOwner_idx_lt ‹t < 8 * args.mp.M * args.mp.K›).1 |
      exact (BlockPoolLayout.tailOwner_idx_lt
        (by omega : t + args.shift < 8 * args.mp.M * args.mp.K)).1 |
      omega

private def fbShiftLeftProg : FbShiftArgs × ℕ → Memory.Prog Unit
  | (args, count) => do
    let _ ← iterate fbShiftLeftStepProg args count 0
    pure ()

private theorem frontier_fbShiftLeftProg (args : FbShiftArgs) (count : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbShiftLeftProg (args, count))).frontier = s.frontier := by
  simp only [fbShiftLeftProg, client_simps]
  exact (iterationSafe_of_frontier fbShiftLeftStepProg
    (fun _ _ _ => True) (w := 0) (fun t st _ => frontier_fbShiftLeftStep args t st) trivial
    count 0).2

private theorem realizesBounded_fbShiftLeft :
    RealizesBounded .exact fbShiftLeftProg
      (WordEncoding.encode (α := FbShiftArgs × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (args, _) s => args.mp.Valid w ∧ args.mp.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbShiftLeftStep] cases ⟨args, count⟩
  exact (iterationSafe_of_frontier fbShiftLeftStepProg
    (fun w a fr => a.mp.Valid w ∧ a.mp.inFrontier fr)
    (fun t st _ => frontier_fbShiftLeftStep args t st) h count 0).1

private def ShiftCore (mp : BlockPoolLayout) (fb : FallbackState) (s₀ : Memory.State) (w : ℕ)
    (t : Memory.State) : Prop :=
  Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
  (extractFallback mp t.mem).nSide = fb.nSide ∧
  (extractFallback mp t.mem).fullBlocks = fb.fullBlocks ∧
  (extractFallback mp t.mem).ownerBlk = fb.ownerBlk

private theorem fbShiftLeftProg_spec {args : FbShiftArgs} {w count : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : args.mp.Valid w) (hfr : args.mp.inFrontier s₀.frontier)
    (hbound : count + args.shift ≤ 8 * args.mp.M * args.mp.K) :
    let fb := extractFallback args.mp s₀.mem
    Memory.FramedTriple w s₀ (fbShiftLeftProg (args, count)) (7 * count) args.mp.tailOwnerReg
      fun r t =>
        let fb' := extractFallback args.mp t.mem
        r = () ∧ ShiftCore args.mp fb s₀ w t ∧
        ∀ i < count, fb'.ownerTail i = fb.ownerTail (i + args.shift) := by
  set fb := extractFallback args.mp s₀.mem
  obtain ⟨hhdr, _, _, _, _, htoFr⟩ := BlockPoolLayout.inFrontier_bounds hfr
  unfold fbShiftLeftProg
  refine (Memory.FramedTriple.iterate (safe := FbShiftStepPre) (c := 7) (S := args.mp.tailOwnerReg)
    (Q := fun _ t => ShiftCore args.mp fb s₀ w t ∧
      ∀ i < count, (extractFallback args.mp t.mem).ownerTail i = fb.ownerTail (i + args.shift))
    (fun k idx t => idx = k ∧ ShiftCore args.mp fb s₀ w t ∧
      (∀ i < k, (extractFallback args.mp t.mem).ownerTail i = fb.ownerTail (i + args.shift)) ∧
      ∀ j, k ≤ j → j < count + args.shift →
        (extractFallback args.mp t.mem).ownerTail j = fb.ownerTail j)
    ⟨rfl, ⟨hwf, rfl, rfl, rfl, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk idx t ⟨hidx, ⟨hwfT, hfrT, hnsT, hfbT, hobT⟩, hloT, hhiT⟩ _ => ?_)
    fun _ _ ⟨_, hbase, hlo, _⟩ _ => ⟨hbase, hlo⟩).2.call (c₂ := 0)
      Set.Subset.rfl fun _ _ h _ => Memory.FramedTriple.pure ⟨rfl, h⟩
  subst idx
  have hk8 : k < 8 * args.mp.M * args.mp.K := by omega
  have hks8 : k + args.shift < 8 * args.mp.M * args.mp.K := by omega
  refine ⟨⟨hv, hfrT ▸ hfr⟩, ?_⟩
  unfold fbShiftLeftStepProg
  framed_triple_step
  rw [ite_eq_left hk8, ite_eq_left (by omega)]
  refine (ft_rdTailOwner hv (hfrT ▸ hfr) (BlockPoolLayout.tailOwner_idx_lt hks8).1).call_eq
    (c₂ := 4) (Set.empty_subset _) ?_
  rw [tailOwner_eq_extract hks8, hhiT (k + args.shift) (by omega) (by omega)]
  refine ((ft_wrPacked hv hwfT (hfrT ▸ htoFr) (BlockPoolLayout.tailOwner_idx_lt hk8).1
    Set.Subset.rfl (val := fb.ownerTail (k + args.shift))).wellFormed hwfT).call
    (c₂ := 0) Set.Subset.rfl fun _ t₁ ⟨⟨_, ht₁⟩, hwf₁⟩ _ => ?_
  subst ht₁
  have hfb₁ := extractFallback_writeOwnerTail (mem := t.mem) hv hk8
    (tailOwner_eq_extract hks8 ▸ readPacked_lt _ args.mp.ptrBits _ s₀.mem _)
  refine Memory.FramedTriple.pure ⟨rfl, ⟨hwf₁, hfrT, hfb₁ ▸ hnsT, hfb₁ ▸ hfbT,
    hfb₁ ▸ hobT⟩, fun i hi => ?_, fun j hj1 hj2 =>
    hfb₁ ▸ (Function.update_of_ne (by omega) _ _).trans (hhiT j (by omega) hj2)⟩
  rw [hfb₁]
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hltI
  · update_simp
  · update_simp using hloT i hltI

/-! ## Section 3: Promotion Commit (`fbPromoteFinishProg`) -/

private structure FbPromoteFinishArgs where
  mp : BlockPoolLayout
  fb0 : ℕ
  tailLen : ℕ
  bStar : ℕ
  deriving DecidableEq

private word_enc_structure encFbPromoteFinishArgs : FbPromoteFinishArgs where
  mp : encBlockPoolLayout, fb0 : wordWords, tailLen : wordWords, bStar : wordWords

private instance : WordEncoding FbPromoteFinishArgs := ⟨16, encFbPromoteFinishArgs⟩

private def fbPromoteFinishProg (args : FbPromoteFinishArgs) : Memory.Prog Unit :=
  if args.fb0 < args.mp.maxBlks then
    if args.mp.K ≤ args.tailLen then do
      wrBlkArrProg (args.mp, (4 * args.fb0 + 1, args.bStar))
      fbShiftLeftProg (⟨args.mp, args.mp.K⟩, args.tailLen - args.mp.K)
      Memory.write (args.mp.hdrBase + 1) (args.fb0 + 1)
    else pure ()
  else pure ()

private theorem frontier_wrBlkArrProg (mp : BlockPoolLayout) (idx val : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (wrBlkArrProg (mp, (idx, val)))).frontier = s.frontier :=
  rfl

private theorem frontier_fbPromoteFinishProg (args : FbPromoteFinishArgs) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fbPromoteFinishProg args)).frontier = s.frontier := by
  simp only [fbPromoteFinishProg, client_simps, frontier_fbShiftLeftProg, frontier_wrBlkArrProg,
    ite_self]

private theorem realizesBounded_fbPromoteFinish :
    RealizesBounded .exact fbPromoteFinishProg
      (WordEncoding.encode (α := FbPromoteFinishArgs)) (WordEncoding.encode (α := Unit))
      (fun w args s => args.mp.Valid w ∧ args.mp.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_wrBlkArr, realizesBounded_fbShiftLeft] cases ⟨mp, fb0, tailLen, bStar⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hmem.frontier_fits
    have := hv.bounds_for_omega
    have : tailLen < 2 ^ w := hwords 14
    have : bStar < 2 ^ w := hwords 15
    try rw [frontier_wrBlkArrProg] at *
    dsimp only [Fits] at *
    first | exact hfr | omega

private theorem fbPromoteFinishProg_spec {args : FbPromoteFinishArgs} {w : ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : args.mp.Valid w) (hfr : args.mp.inFrontier s₀.frontier)
    (hfb0 : args.fb0 < args.mp.maxBlks) (hkLe : args.mp.K ≤ args.tailLen)
    (htlLe : args.tailLen ≤ 8 * args.mp.M * args.mp.K)
    (hbStar : args.bStar < 2 ^ args.mp.ptrBits) :
    let fb := extractFallback args.mp s₀.mem
    Memory.FramedTriple w s₀ (fbPromoteFinishProg args) (7 * (args.tailLen - args.mp.K) + 5)
      ({args.mp.hdrBase + 1} ∪ args.mp.blkReg ∪ args.mp.tailOwnerReg) fun r t =>
        let fb' := extractFallback args.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        fb'.nSide = fb.nSide ∧ fb'.fullBlocks = args.fb0 + 1 ∧
        fb'.ownerBlk = Function.update fb.ownerBlk args.fb0 args.bStar ∧
        ∀ i < args.tailLen - args.mp.K, fb'.ownerTail i = fb.ownerTail (i + args.mp.K) := by
  set fb := extractFallback args.mp s₀.mem
  set modSet : Set ℕ := {args.mp.hdrBase + 1} ∪ args.mp.blkReg ∪ args.mp.tailOwnerReg
  obtain ⟨hhdr, _, _, _, hblkFr, _⟩ := BlockPoolLayout.inFrontier_bounds hfr
  have hfrW := hwf.frontier_fits
  have hbd := hv.bounds_for_omega
  unfold fbPromoteFinishProg
  rw [ite_eq_left hfb0, ite_eq_left hkLe]
  refine (((ft_wrPacked hv hwf hblkFr (idx := 4 * args.fb0 + 1) (by omega)
      Set.Subset.rfl (val := args.bStar)).wellFormed hwf).call
    (c₂ := 7 * (args.tailLen - args.mp.K) + 1)
    (Set.subset_union_right.trans Set.subset_union_left)
    fun _ s₁ ⟨⟨_, hs₁⟩, hwf₁⟩ _ => ?_).mono (by omega) fun _ _ h => h
  subst hs₁
  have hfb₁ := extractFallback_writeOwnerBlk (mem := s₀.mem) hv hfb0 hbStar
  refine (fbShiftLeftProg_spec (args := ⟨args.mp, args.mp.K⟩)
    (count := args.tailLen - args.mp.K) hwf₁ hv hfr (by dsimp only; omega)).call
    (c₂ := 1) Set.subset_union_right fun _ s₂ ⟨_, ⟨hwf₂, hfr₂, hns₂, _, hob₂⟩, hot₂⟩ _ => ?_
  dsimp only [Fits] at hfrW hfr₂ hns₂ hob₂ hot₂
  refine ((Memory.FramedTriple.write (S := modSet) (a := args.mp.hdrBase + 1) (v := args.fb0 + 1)
    (Q := fun r t => r = () ∧
      t = ⟨Function.update s₂.mem (args.mp.hdrBase + 1) (args.fb0 + 1), s₂.frontier⟩)
    (by omega) (show args.fb0 + 1 < 2 ^ w by omega) (Or.inl (Or.inl rfl))
    ⟨rfl, rfl⟩).wellFormed hwf₂).mono le_rfl fun r s₃ ⟨⟨hr, hs₃⟩, hwf₃⟩ => ?_
  subst hs₃
  have hfb₃ := extractFallback_writeFullBlocks (mem := s₂.mem) (val := args.fb0 + 1) hv
  exact ⟨hr, hwf₃, hfr₂, hfb₃ ▸ by rw [hns₂, hfb₁], hfb₃ ▸ rfl,
    hfb₃ ▸ by rw [hob₂, hfb₁], fun i hi => hfb₃ ▸ by rw [hot₂ i hi, hfb₁]⟩

/-! ## Section 4: Guarded Single-Block Promotion (`fbPromoteOneBlockProg`) -/

private def fbPromoteCheckProg : BlockPoolSysLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (nSide, fb0)) =>
    let k := L.mp.K
    if fb0 ≤ nSide / k then
      let fbBase := fb0 * k
      let tailLen := nSide - fbBase
      if L.mp.M * k ≤ tailLen then do
        let bStar ← fbFindHeavyBktLoopProg (L.mp, tailLen)
        fbPartHeavyProg (⟨L, fbBase, tailLen, bStar⟩, k)
        fbPromoteFinishProg ⟨L.mp, fb0, tailLen, bStar⟩
      else pure ()
    else pure ()

private theorem frontier_fbPromoteCheckProg (L : BlockPoolSysLayout) (nSide fb0 : ℕ)
    (s : Memory.State) (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPromoteCheckProg (L, (nSide, fb0)))).frontier =
      s.frontier := by
  simp only [fbPromoteCheckProg, client_simps, clientState_fbFindHeavyBktLoopProg,
    frontier_fbPromoteFinishProg]
  split_ifs
  · exact frontier_fbPartHeavyProg _ L.mp.K s hw
  all_goals rfl

private theorem realizesBounded_fbPromoteCheck :
    RealizesBounded .exact fbPromoteCheckProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbFindHeavyBktLoop, realizesBounded_fbPartHeavy,
    realizesBounded_fbPromoteFinish] cases ⟨L, nSide, fb0⟩
  all_goals
    obtain ⟨hv, hmpFr, hioFr⟩ := h
    have hKpos := hv.mp_valid.K_pos
    have := hv.mp_valid.fit_tailOwner
    have : L.mp.M * L.mp.K ≤ 16 * L.mp.M * L.mp.K :=
      Nat.mul_le_mul_right _ (by omega : L.mp.M ≤ 16 * L.mp.M)
    have : nSide < 2 ^ w := hwords 27
    dsimp only [Fits] at *
    try rw [clientState_fbFindHeavyBktLoopProg] at *
    try rw [frontier_fbPartHeavyProg _ _ _ (hv.io_valid.hwEq ▸ hv.io_valid.hw)] at *
    first | exact hv.mp_valid | exact hmpFr | exact ⟨hmpFr, hioFr⟩ | exact hKpos.ne' |
      omega | stride_omega

/-- Promote one heavy bucket (`≥ L.mp.K` occurrences in `ownerTail`) into `ownerBlk[fullBlocks]`
and shift `ownerTail` left by `L.mp.K` whenever `L.mp.M * L.mp.K ≤ tailLen` (`¬ReadsWidth`,
frame `L.OwnsAddr`). -/
def fbPromoteOneBlockProg (L : BlockPoolSysLayout) : Memory.Prog Unit := do
  let nSide ← Memory.read L.mp.hdrBase
  let fb0 ← Memory.read (L.mp.hdrBase + 1)
  fbPromoteCheckProg (L, (nSide, fb0))

/-- `fbPromoteOneBlockProg` preserves `s.frontier`. -/
theorem frontier_fbPromoteOneBlockProg (L : BlockPoolSysLayout) (s : Memory.State)
    (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbPromoteOneBlockProg L)).frontier = s.frontier := by
  simp only [fbPromoteOneBlockProg, client_simps]
  exact frontier_fbPromoteCheckProg L _ _ s hw

/-- Parameter-free `RealizesBounded .exact` certificate for `fbPromoteOneBlockProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_fbPromoteOneBlock :
    RealizesBounded .exact fbPromoteOneBlockProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := Unit))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbPromoteCheck]
  all_goals
    have := (BlockPoolLayout.inFrontier_bounds h.2.1).1
    have := hmem.frontier_fits
    first | exact h.1 | exact h.2 | fits

private theorem owner_after_promote {mp : BlockPoolLayout} {m₀ m₁ m₂ : ℕ → ℕ} {bStar : ℕ}
    (hK : 0 < mp.K)
    (hfbP : (extractFallback mp m₁).fullBlocks = (extractFallback mp m₀).fullBlocks)
    (hfbF : (extractFallback mp m₂).fullBlocks = (extractFallback mp m₀).fullBlocks + 1)
    (hobF : (extractFallback mp m₂).ownerBlk =
      Function.update (extractFallback mp m₁).ownerBlk (extractFallback mp m₀).fullBlocks bStar)
    (hpref : ∀ i < mp.K, (extractFallback mp m₁).ownerTail i = bStar)
    (hshift : ∀ i < (extractFallback mp m₀).tailLen - mp.K,
      (extractFallback mp m₂).ownerTail i = (extractFallback mp m₁).ownerTail (i + mp.K))
    {p : ℕ} (hp : p < (extractFallback mp m₀).nSide) :
    (extractFallback mp m₂).owner p = (extractFallback mp m₁).owner p := by
  unfold FallbackState.owner
  rw [hfbF, hfbP, show (extractFallback mp m₂).K = mp.K from rfl,
    show (extractFallback mp m₁).K = mp.K from rfl, Nat.add_one_mul]
  split_ifs with h1 h2
  · rw [hobF]
    update_simp
  · rw [hobF, show p / mp.K = (extractFallback mp m₀).fullBlocks by stride_omega,
      Function.update_self]
    exact (hpref _ (by omega)).symm
  · omega
  · rw [hshift _ ((Nat.sub_sub ..).symm ▸ Nat.sub_lt_sub_right (Nat.le_of_not_lt h1) hp)]
    exact congrArg (extractFallback mp m₁).ownerTail (by omega)

private theorem validWith_after_promote {mp : BlockPoolLayout} {m₀ m₁ m₂ : ℕ → ℕ} {maxT bStar : ℕ}
    (hM : 1 ≤ mp.M) (hvalP : (extractFallback mp m₁).ValidWith maxT)
    (hnsP : (extractFallback mp m₁).nSide = (extractFallback mp m₀).nSide)
    (hfbP : (extractFallback mp m₁).fullBlocks = (extractFallback mp m₀).fullBlocks)
    (hnsF : (extractFallback mp m₂).nSide = (extractFallback mp m₀).nSide)
    (hfbF : (extractFallback mp m₂).fullBlocks = (extractFallback mp m₀).fullBlocks + 1)
    (hobF : (extractFallback mp m₂).ownerBlk =
      Function.update (extractFallback mp m₁).ownerBlk (extractFallback mp m₀).fullBlocks bStar)
    (hbStar : bStar < mp.M) (htlGe : mp.M * mp.K ≤ (extractFallback mp m₀).tailLen)
    (hshift : ∀ i < (extractFallback mp m₀).tailLen - mp.K,
      (extractFallback mp m₂).ownerTail i = (extractFallback mp m₁).ownerTail (i + mp.K)) :
    (extractFallback mp m₂).ValidWith maxT := by
  have hK : ∀ m, (extractFallback mp m).K = mp.K := fun _ => rfl
  have h1 := (Nat.le_mul_of_pos_left _ hM).trans htlGe
  have h2 := hvalP.blocks_le
  have h3 := hvalP.tail_le
  simp only [FallbackState.tailLen, hnsP, hfbP, hK] at h1 h2 h3
  refine ⟨by simp only [hnsF, hfbF, hK, Nat.add_one_mul]; omega,
    by simp only [FallbackState.tailLen, hnsF, hfbF, hK, Nat.add_one_mul]; omega,
    fun blk hblk => ?_, fun i hi => ?_⟩
  · rw [hobF]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (hfbF ▸ hblk)) with rfl | hlt
    · update_simp using hbStar
    · update_simp using hvalP.blk_lt blk (hfbP ▸ hlt)
  · simp only [FallbackState.tailLen, hnsF, hfbF, hK, Nat.add_one_mul] at hi
    rw [hshift i ((Nat.sub_sub ..).symm ▸ hi)]
    exact hvalP.tail_lt (i + mp.K) (by simp only [FallbackState.tailLen, hnsP, hfbP, hK]; omega)

private theorem finish_sub_footprint (mp : BlockPoolLayout) :
    {mp.hdrBase + 1} ∪ mp.blkReg ∪ mp.tailOwnerReg ⊆ mp.footprint := by
  rintro a ((rfl | h) | h)
  · exact mp.reg_sub_fp.1 ⟨by omega, by omega⟩
  · exact mp.reg_sub_fp.2.2.2.2.1 h
  · exact mp.reg_sub_fp.2.2.2.2.2 h

/-- `Memory.FramedTriple` specification for `fbPromoteOneBlockProg` (frame `L.OwnsAddr`). -/
theorem fbPromoteOneBlockProg_spec {U V bBits w slack maxT : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hfb : (extractFallback L.mp s₀.mem).ValidWith maxT)
    (hmaxT : maxT ≤ 8 * L.mp.M * L.mp.K)
    (hfbMb : (extractFallback L.mp s₀.mem).fullBlocks < L.mp.maxBlks)
    (hio : L.io.StateInvWithSlack s₀.mem (extractFallback L.mp s₀.mem).nSide slack)
    (href : PoolItemsRefines U V bBits hBkt (extractFallback L.mp s₀.mem).nSide
      (extractFallback L.mp s₀.mem).owner (slotIoPairAt L.io s₀.mem) s_abs)
    (htlGe : L.mp.M * L.mp.K ≤ (extractFallback L.mp s₀.mem).tailLen) :
    let fb := extractFallback L.mp s₀.mem
    let tl := fb.tailLen
    Memory.FramedTriple w s₀ (fbPromoteOneBlockProg L)
      ((3 * tl + 1) * L.mp.M + (3 * tl + 93) * L.mp.K + 7 * (tl - L.mp.K) + 7) L.OwnsAddr
      fun r t =>
        let fb' := extractFallback L.mp t.mem
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        fb'.nSide = fb.nSide ∧ fb'.fullBlocks = fb.fullBlocks + 1 ∧
        fb'.tailLen = tl - L.mp.K ∧ fb'.ValidWith maxT ∧
        L.io.StateInvWithSlack t.mem fb.nSide slack ∧
        PoolItemsRefines U V bBits hBkt fb.nSide fb'.owner (slotIoPairAt L.io t.mem) s_abs ∧
        (∀ p < fb.fullBlocks * L.mp.K,
          slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₀.mem p ∧ fb'.owner p = fb.owner p) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  dsimp only
  set fb := extractFallback L.mp s₀.mem
  set tl := fb.tailLen
  have hhdr := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have htlLe : tl ≤ 8 * L.mp.M * L.mp.K := hfb.tail_le.trans hmaxT
  unfold fbPromoteOneBlockProg fbPromoteCheckProg
  iterate 2 framed_triple_step
  dsimp only
  rw [ite_eq_left (show s₀.mem (L.mp.hdrBase + 1) ≤ s₀.mem L.mp.hdrBase / L.mp.K from
      (Nat.le_div_iff_mul_le hv.mp_valid.K_pos).mpr hfb.blocks_le),
    ite_eq_left (show L.mp.M * L.mp.K ≤ s₀.mem L.mp.hdrBase - s₀.mem (L.mp.hdrBase + 1) * L.mp.K
      from htlGe)]
  refine ((fbFindHeavyBktLoop_spec hv.mp_valid hfr.1 htlLe
      (FallbackState.exists_heavy_tail_bkt hv.mp_valid.hM htlGe hfb.tail_lt)).call
    (c₂ := (3 * tl + 93) * L.mp.K + 7 * (tl - L.mp.K) + 5) (Set.empty_subset _)
    fun bStar sB ⟨hsB, hbStar, hcnt⟩ _ => ?_).mono (by omega) fun _ _ h => h
  rw [hsB]
  refine (fbPartHeavyProg_spec (args := ⟨L, fb.fullBlocks * L.mp.K, tl, bStar⟩) (count := L.mp.K)
    hwf hv hfr rfl rfl hfb hmaxT hio href hcnt).call (c₂ := 7 * (tl - L.mp.K) + 5)
    (Set.union_subset_union_left _ L.mp.reg_sub_fp.2.2.2.2.2)
    fun _ s₁ ⟨_, hwf₁, hfr₁, hnsP, hfbP, hobP, hvalP, hpref, hioP, hrefP, hlowP, hpartP⟩ _ => ?_
  dsimp only at hnsP hfbP hobP hvalP hpref hioP hrefP hlowP hpartP
  refine (fbPromoteFinishProg_spec (args := ⟨L.mp, fb.fullBlocks, tl, bStar⟩) hwf₁ hv.mp_valid
    (hfr₁ ▸ hfr.1) hfbMb ((Nat.le_mul_of_pos_left _ hv.mp_valid.hM).trans htlGe) htlLe
    (hbStar.trans_le (ptr_bounds hv.mp_valid).2.1)).weaken
    ((finish_sub_footprint L.mp).trans Set.subset_union_left)
    fun r s₂ ⟨hr, hwf₂, hfr₂, hnsF, hfbF, hobF, hotF⟩ hmFin => ?_
  dsimp only at hnsF hfbF hobF hotF
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  have hioEq : ∀ a ∈ L.io.ownedSet, s₂.mem a = s₁.mem a := fun a ha =>
    (hmFin.mono (finish_sub_footprint L.mp)).2 a (hfr₁ ▸ hfr.2.mem_owned_lt ha)
      (Set.disjoint_right.mp hv.disjoint ha)
  obtain ⟨hioF, harrF⟩ := L.io.congr_of_outside hwIo hioP hioEq
  have hK : ∀ m, (extractFallback L.mp m).K = L.mp.K := fun _ => rfl
  have howF : ∀ p < fb.nSide,
      (extractFallback L.mp s₂.mem).owner p = (extractFallback L.mp s₁.mem).owner p := fun _ hp =>
    owner_after_promote hv.mp_valid.K_pos hfbP hfbF hobF hpref hotF hp
  refine ⟨hr, hwf₂, hfr₂.trans hfr₁, hnsF.trans hnsP, hfbF,
    by simp only [tl, fb, FallbackState.tailLen, hnsF.trans hnsP, hfbF, hK, Nat.add_one_mul,
      ← Nat.sub_sub],
    validWith_after_promote hv.mp_valid.hM hvalP hnsP hfbP (hnsF.trans hnsP) hfbF hobF hbStar
      htlGe hotF,
    hioF, hrefP.congr howF harrF, fun p hp => ?_, fun hnz =>
      L.io.partner_trans (hpartP hnz) (L.io.partner_congr_of_outside hwIo hioP hioEq hnz)⟩
  have hlt : p < fb.nSide := hp.trans_le (hfbP ▸ hnsP ▸ hvalP.blocks_le)
  refine ⟨(harrF p hlt).trans (hlowP p hp), (howF p hlt).trans ?_⟩
  simp only [FallbackState.owner, hfbP, hobP, fb, hK,
    ite_eq_left (show p < (extractFallback L.mp s₀.mem).fullBlocks * L.mp.K from hp)]

/-- Short-tail no-op specification for `fbPromoteOneBlockProg`: when `tailLen < L.mp.M * L.mp.K`,
reads the two header words in cost `2` and leaves `s₀` unchanged (`S = ∅`). -/
theorem fbPromoteOneBlockProg_noop_spec {w : ℕ} {L : BlockPoolSysLayout} {s₀ : Memory.State}
    (hfr : L.mp.inFrontier s₀.frontier)
    (htlLt : (extractFallback L.mp s₀.mem).tailLen < L.mp.M * L.mp.K) :
    Memory.FramedTriple w s₀ (fbPromoteOneBlockProg L) 2 ∅ fun r t => r = () ∧ t = s₀ := by
  have hhdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold fbPromoteOneBlockProg fbPromoteCheckProg
  iterate 2 framed_triple_step
  dsimp only
  split_ifs with _ hmk
  · exact absurd hmk (Nat.not_le_of_gt htlLt)
  all_goals exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
