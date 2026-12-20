/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackBaseProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Deterministic `1 · OPT` Fallback Pool Range Swap and Tail-Slot Primitives (`FallbackSwapProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024]), stacked on
`FallbackBaseProg`. Full fallback block promotion, demotion, deletion, and in-place transition from
`BlockPoolState` consume these primitives under `#3167` and `#5356`.

1. **Index-involution helper (`swapRangeIdx`):**
   Provides the range-swap involution `swapRangeIdx` (`swapRangeIdx_lt`, `swapRangeIdx_involutive`).
2. **Range-swap primitive (`FbSwapRangeArgs`, `fbSwapRangeProg`):**
   Swaps `len` consecutive virtual slots `[b₁, b₁ + len)` and `[b₂, b₂ + len)` in `sysL.io`
   (`RealizesBounded .exact`, `¬ReadsWidth`, upper-bound cost `81 * len`, frame `sysL.io.ownedSet`),
   preserving `SlotIoLayout.StateInvWithSlack` and partner state when paged.
3. **Read-only heavy-bucket and matching-slot scans (`fbFindHeavyBktLoopProg`,
   `FbFindMatchArgs`, `fbFindMatchLoopProg`):**
   Scans bucket indices `0 .. mp.M - 1` (upper-bound cost `(3 * tailLen + 1) * mp.M`, `S = ∅`) to
   locate a bucket with at least `mp.K` tail occurrences in `ownerTail[0 .. tailLen)` whenever one
   exists, and scans `[dst, min tailLen (8 * mp.M * mp.K))` (upper-bound cost
   `3 * (tailLen - dst)`, `S = ∅`) to locate a tail index `src ∈ [dst, tailLen)` owned by `bStar`
   whenever one exists and `tailLen ≤ 8 * mp.M * mp.K`.
4. **Simultaneous tail-slot swap (`FbSwapTailArgs`, `fbSwapTailSlotsProg`):**
   Swaps tail offsets `t₁, t₂` simultaneously in `sysL.io` at `(fbBase + t₁, fbBase + t₂)` and in
   the packed `tailOwnerReg` even lanes `(2 * t₁, 2 * t₂)` (upper-bound cost `92`, frame
   `sysL.mp.tailOwnerReg ∪ sysL.io.ownedSet`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.swapRangeIdx`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FbSwapRangeArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbSwapRangeProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbFindHeavyBktLoopProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FbFindMatchArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbFindMatchLoopProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FbSwapTailArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbSwapTailSlotsProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.iterationSafe_of_frontier`,
  `realizesBounded_iterate₀_frontier`, `tailOwner_eq_extract`, `meta_tail_step_bounds`:
  frontier-invariant loop iteration and packed tail-owner extraction helpers.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.swapRangeIdx_lt`,
  `swapRangeIdx_involutive`.
* `frontier_fbSwapRangeProg`, `realizesBounded_fbSwapRange`, `fbSwapRangeProg_spec`.
* `clientState_fbFindHeavyBktLoopProg`, `realizesBounded_fbFindHeavyBktLoop`,
  `fbFindHeavyBktLoop_spec`.
* `clientState_fbFindMatchLoopProg`, `realizesBounded_fbFindMatchLoop`, `fbFindMatchLoop_spec`.
* `frontier_fbSwapTailSlotsProg`, `realizesBounded_fbSwapTailSlots`, `fbSwapTailSlotsProg_spec`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.WordRAM.Resizable
open Finset

/-! ## Section 1: Frontier-Invariant Iteration and Index-Involution Helpers -/

/-- Frontier preservation implies `iterationSafe` and frontier invariance across `iterate`. -/
theorem iterationSafe_of_frontier {D A : Type}
    (step : D × A → Memory.Prog A) (P : ℕ → D → ℕ → Prop) {w : ℕ} {d : D}
    (hfr : ∀ a s, P w d s.frontier →
      ((Memory.spec 0).clientState s (step (d, a))).frontier = s.frontier)
    {s : Memory.State} (h0 : P w d s.frontier) (fuel : ℕ) (a : A) :
    iterationSafe step (fun w' (d', _) s' => P w' d' s'.frontier) w d fuel a s ∧
      ((Memory.spec 0).clientState s (iterate step d fuel a)).frontier = s.frontier :=
  ⟨iterationSafe_of_stepInv step (fun w' (d', _) s' => P w' d' s'.frontier) w d
      (fun _ _ s' => P w d s'.frontier)
      (fun _ _ t ht => ⟨ht, (hfr _ t ht).symm ▸ ht⟩) h0,
    iterate_invariant_of step d (fun _ _ t => t.frontier = s.frontier)
      (fun _ _ t ht => (hfr _ t (ht.symm ▸ h0)).trans ht) rfl⟩

/-- Parameter-free `RealizesBounded .exact` wrapper for `iterate` when `step` preserves
`s.frontier` and costs at least `1`. -/
theorem realizesBounded_iterate₀_frontier {D A : Type} [WordEncoding D] [WordEncoding A]
    (step : D × A → Memory.Prog A) (P : ℕ → D → ℕ → Prop)
    (hstep : RealizesBounded .exact step
      (WordEncoding.encode (α := D × A)) (WordEncoding.encode (α := A))
      (fun w (d, _) s => P w d s.frontier) (fun _ _ => 0))
    (hcost : ∀ x s, 1 ≤ memoryCost (step x) s)
    (hfr : ∀ w d a s, P w d s.frontier →
      ((Memory.spec 0).clientState s (step (d, a))).frontier = s.frontier) :
    RealizesBounded .exact (fun ((d, a), fuel) => iterate step d fuel a)
      (((((WordEncoding.encode (α := D)).prodMap (WordEncoding.encode (α := A))).trans
        (Fin.appendEquiv _ _).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans (Fin.appendEquiv _ 1).toEmbedding)
      (WordEncoding.encode (α := A))
      (fun w ((d, _), _) s => P w d s.frontier) (fun _ _ => 0) :=
  (RealizesBounded.iterate₀ (WordEncoding.encode (α := D)) (WordEncoding.encode (α := A))
    hstep hcost).consequence
    (safe' := fun w ((d, _), _) s => P w d s.frontier) (work' := fun _ _ => 0)
    (fun w ((d, cur), fuel) _ _ _ h => (iterationSafe_of_frontier step P (hfr w d) h fuel cur).1)
    (fun _ _ => le_rfl)

/-- Index involution swapping `[b₁, b₁ + len)` with `[b₂, b₂ + len)` when equal or disjoint. -/
@[expose] def swapRangeIdx (b₁ b₂ len p : ℕ) : ℕ :=
  if b₁ ≤ p ∧ p < b₁ + len then
    b₂ + (p - b₁)
  else if b₂ ≤ p ∧ p < b₂ + len then
    b₁ + (p - b₂)
  else
    p

/-- `swapRangeIdx b₁ b₂ len` maps `[0, nSide)` into itself when both intervals lie in `[0, nSide)`.
-/
theorem swapRangeIdx_lt {b₁ b₂ len nSide p : ℕ}
    (h₁ : b₁ + len ≤ nSide) (h₂ : b₂ + len ≤ nSide) (hp : p < nSide) :
    swapRangeIdx b₁ b₂ len p < nSide := by
  unfold swapRangeIdx
  split_ifs <;> omega

/-- `swapRangeIdx b₁ b₂ len` is an involution whenever the two intervals coincide or are disjoint.
-/
theorem swapRangeIdx_involutive {b₁ b₂ len p : ℕ}
    (hdisj : b₁ = b₂ ∨ b₁ + len ≤ b₂ ∨ b₂ + len ≤ b₁) :
    swapRangeIdx b₁ b₂ len (swapRangeIdx b₁ b₂ len p) = p := by
  unfold swapRangeIdx
  rcases hdisj with rfl | hle | hle <;> split_ifs <;> omega

private theorem swapRangeIdx_step {α : Type*} {b₁ b₂ k : ℕ} {arr : ℕ → α}
    (hdisj : b₁ = b₂ ∨ b₁ + (k + 1) ≤ b₂ ∨ b₂ + (k + 1) ≤ b₁) (p : ℕ) :
    (PhysSwap.mk (b₁ + k) (b₂ + k)).apply (fun q => arr (swapRangeIdx b₁ b₂ k q)) p =
      arr (swapRangeIdx b₁ b₂ (k + 1) p) := by
  rw [PhysSwap.apply_eq_swap]
  refine congrArg arr ?_
  unfold swapRangeIdx
  dsimp only [Equiv.swap_apply_def]
  rcases hdisj with rfl | _ | _ <;> split_ifs <;> omega

/-- Packed `tailOwner` read equals `(extractFallback mp mem).ownerTail t` for `t < 8 * M * K`. -/
theorem tailOwner_eq_extract {mp : BlockPoolLayout} {mem : ℕ → ℕ} {t : ℕ}
    (ht : t < 8 * mp.M * mp.K) :
    readPacked mp.tailOwnerBase mp.ptrBits mp.w mem (2 * t) =
      (extractFallback mp mem).ownerTail t := by
  dsimp only [extractFallback, BlockPoolLayout.rdTailOwnerBkt]
  rw [ite_eq_left ht]

/-- Word-size and packed-array arithmetic bounds shared by tail-owner traversal steps. -/
theorem meta_tail_step_bounds {mp : BlockPoolLayout} {w : ℕ} {s : Memory.State}
    (hv : mp.Valid w) (hfr : mp.inFrontier s.frontier) (hmem : Memory.WellFormed w s) :
    mp.hdrBase < s.frontier ∧ s.frontier < 2 ^ w ∧ 8 * mp.M * mp.K < 2 ^ w ∧
    8 * mp.M < 2 ^ w ∧ 1 < 2 ^ w ∧ 2 * (8 * mp.M * mp.K) < 2 ^ w ∧
    16 * mp.M * mp.K < 2 ^ w := by
  have : 2 * (8 * mp.M * mp.K) = 16 * mp.M * mp.K := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have := (BlockPoolLayout.inFrontier_bounds hfr).1
  have := hmem.frontier_fits
  have := hv.bounds_for_omega
  have := hv.eleven_le_w
  have : 8 * mp.M ≤ 8 * mp.M * mp.K := Nat.le_mul_of_pos_right _ hv.K_pos
  dsimp only [Fits] at *
  omega

/-! ## Section 2: Range-Swap Primitive (`FbSwapRangeArgs`, `fbSwapRangeProg`) -/

/-- 30-word argument bundle for `fbSwapRangeProg`. -/
structure FbSwapRangeArgs where
  /-- Underlying fallback `BlockPoolSysLayout` (`27` words). -/
  sysL : BlockPoolSysLayout
  /-- Start virtual index of the first slot range. -/
  b₁ : ℕ
  /-- Start virtual index of the second slot range. -/
  b₂ : ℕ
  /-- Number of consecutive virtual slots to swap. -/
  len : ℕ
  deriving DecidableEq

/-- Faithful 30-word register encoding of `FbSwapRangeArgs`. -/
word_enc_structure encFbSwapRangeArgs : FbSwapRangeArgs where
  sysL : encBlockPoolSysLayout, b₁ : wordWords, b₂ : wordWords, len : wordWords

instance : WordEncoding FbSwapRangeArgs := ⟨30, encFbSwapRangeArgs⟩

private def fbSwapRangeStepProg : FbSwapRangeArgs × ℕ → Memory.Prog ℕ
  | (⟨L, b₁, b₂, _⟩, cur) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read L.mp.hdrBase
    if cur < L.io.pgL.nCap then
      if b₁ < L.io.pgL.nCap - cur then
        if b₂ < L.io.pgL.nCap - cur then do
          slotIoSwapProg (L.io, (b₁ + cur, b₂ + cur))
          pure (cur + 1)
        else pure cur
      else pure cur
    else pure cur

private def FbSwapRangeStepPre (w : ℕ) : FbSwapRangeArgs × ℕ → Memory.State → Prop
  | (args, _), s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier

private theorem frontier_fbSwapRangeStep (args : FbSwapRangeArgs) (cur : ℕ)
    (s : Memory.State) (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbSwapRangeStepProg (args, cur))).frontier = s.frontier := by
  rcases args with ⟨L, b₁, b₂, _⟩
  simp only [fbSwapRangeStepProg, client_simps]
  split_ifs
  · exact (rwConfined_slotIoSwapProg (L := L.io) hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
      (w := 0)
  all_goals rfl

private theorem realizesBounded_fbSwapRangeStep :
    RealizesBounded .exact fbSwapRangeStepProg
      (WordEncoding.encode (α := FbSwapRangeArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      FbSwapRangeStepPre (fun _ _ => 0) := by
  realize [realizesBounded_slotIoSwap] cases ⟨⟨L, b₁, b₂, _⟩, cur⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := (BlockPoolLayout.inFrontier_bounds hfr.1).1
    have := hmem.frontier_fits
    have : L.io.pgL.nCap < 2 ^ w := hwords 21
    have : b₁ < 2 ^ w := hwords 27
    have : b₂ < 2 ^ w := hwords 28
    have : cur < 2 ^ w := hwords 30
    first | exact hv.io_valid | fits | omega

/-- Swap `args.len` consecutive virtual slots `[args.b₁, args.b₁ + args.len)` and
`[args.b₂, args.b₂ + args.len)` in `args.sysL.io` (`¬ReadsWidth`, upper-bound cost `81 * args.len`,
modifies at most `args.sysL.io.ownedSet`). -/
def fbSwapRangeProg : FbSwapRangeArgs → Memory.Prog Unit
  | args => do
    let _ ← iterate fbSwapRangeStepProg args args.len 0
    pure ()

/-- `fbSwapRangeProg` preserves `s.frontier`. -/
theorem frontier_fbSwapRangeProg (args : FbSwapRangeArgs) (s : Memory.State)
    (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbSwapRangeProg args)).frontier = s.frontier := by
  simp only [fbSwapRangeProg, client_simps]
  exact (iterationSafe_of_frontier fbSwapRangeStepProg
    (fun _ d _ => 0 < d.sysL.io.pgL.w) (w := 0)
    (fun cur s _ => frontier_fbSwapRangeStep args cur s hw) hw args.len 0).2

/-- Parameter-free `RealizesBounded .exact` certificate for `fbSwapRangeProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbSwapRange :
    RealizesBounded .exact fbSwapRangeProg
      (WordEncoding.encode (α := FbSwapRangeArgs))
      (WordEncoding.encode (α := Unit))
      (fun w args s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbSwapRangeStep]
  exact (iterationSafe_of_frontier fbSwapRangeStepProg
    (fun w' d' fr' => d'.sysL.Valid w' ∧ d'.sysL.inFrontier fr')
    (fun cur t ht => frontier_fbSwapRangeStep d cur t (ht.1.io_valid.hwEq ▸ ht.1.io_valid.hw))
    h d.len 0).1

/-- `Memory.FramedTriple` specification for `fbSwapRangeProg` (upper-bound cost `81 * args.len`,
modifies at most `args.sysL.io.ownedSet`). -/
theorem fbSwapRangeProg_spec {args : FbSwapRangeArgs} {w nSide slack : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : args.sysL.Valid w)
    (hfr : args.sysL.inFrontier s₀.frontier)
    (hinv : args.sysL.io.StateInvWithSlack s₀.mem nSide slack)
    (hb₁ : args.b₁ + args.len ≤ nSide) (hb₂ : args.b₂ + args.len ≤ nSide)
    (hdisj : args.b₁ = args.b₂ ∨ args.b₁ + args.len ≤ args.b₂ ∨ args.b₂ + args.len ≤ args.b₁) :
    let L := args.sysL
    Memory.FramedTriple w s₀ (fbSwapRangeProg args) (81 * args.len) L.io.ownedSet
      fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          slotIoPairAt L.io s₀.mem (swapRangeIdx args.b₁ args.b₂ args.len p)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  rcases args with ⟨L, b₁, b₂, len⟩
  dsimp only at *
  have hns_le := hinv.len_le_nCap
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  let P (k : ℕ) (t : Memory.State) : Prop :=
    Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
    L.io.StateInvWithSlack t.mem nSide slack ∧
    (∀ p < nSide, slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₀.mem (swapRangeIdx b₁ b₂ k p)) ∧
    (L.io.usePaged ≠ 0 →
      extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
      ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx)
  unfold fbSwapRangeProg
  refine (Memory.FramedTriple.iterate (safe := FbSwapRangeStepPre) (c := 81) (S := L.io.ownedSet)
    (Q := fun _ => P len) (fun k cur t => cur = k ∧ P k t)
    ⟨rfl, hwf, rfl, hinv, fun p _ => congrArg (slotIoPairAt L.io s₀.mem) (by
      unfold swapRangeIdx
      split_ifs <;> omega), fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    (fun k hk cur t ⟨hcur, hwft, hfrt, hiot, harrt, hpartt⟩ _ => ?_)
    fun _ _ h _ => h.2).2.call (c₂ := 0) Set.Subset.rfl
      fun _ _ h _ => Memory.FramedTriple.pure ⟨rfl, h⟩
  subst hcur
  refine ⟨⟨hv, hfrt ▸ hfr⟩, ?_⟩
  unfold fbSwapRangeStepProg
  framed_triple_step
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  refine (hv.io_valid.hwEq ▸ slotIoSwapProg_framedTriple
    (hv.io_valid.hwEq ▸ hwft) (hv.io_valid.hwEq ▸ hv.io_valid) (hfrt ▸ hfr.2) hiot
    (p₁ := b₁ + cur) (p₂ := b₂ + cur) (by omega) (by omega)).call (c₂ := 0) Set.Subset.rfl
    fun _ t₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpart₁⟩ _ =>
      Memory.FramedTriple.pure ⟨rfl, hwf₁, hfr₁.trans hfrt, hio₁, fun p hp => ?_,
        fun hnz => L.io.partner_trans (hpartt hnz) (hpart₁ hnz)⟩
  rw [harr₁ p hp, PhysSwap.apply_eq_swap,
    harrt _ (by dsimp only [Equiv.swap_apply_def]; split_ifs <;> omega), ← PhysSwap.apply_eq_swap
    ⟨b₁ + cur, b₂ + cur⟩ (fun q => slotIoPairAt L.io s₀.mem (swapRangeIdx b₁ b₂ cur q)) p]
  exact swapRangeIdx_step (by omega) p

/-! ## Section 3: Heavy-Bucket Tail Scan (`fbFindHeavyBktLoopProg`) -/

private def fbCountBktStepProg : (BlockPoolLayout × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((mp, (tailLen, b)), (t, cnt)) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read mp.hdrBase
    if t < tailLen then
      if t < 8 * mp.M * mp.K then
        if cnt < 8 * mp.M * mp.K then do
          let bt ← rdTailOwnerProg (mp, 2 * t)
          if bt = b then pure (t + 1, cnt + 1) else pure (t + 1, cnt)
        else pure (t, cnt)
      else pure (t, cnt)
    else pure (t, cnt)

private def FbMetaValidPre {α β : Type} (w : ℕ) : (BlockPoolLayout × α) × β → Memory.State → Prop
  | ((mp, _), _), s => mp.Valid w ∧ mp.inFrontier s.frontier

private theorem clientState_fbCountBktStep (x : (BlockPoolLayout × (ℕ × ℕ)) × (ℕ × ℕ))
    (s : Memory.State) : (Memory.spec 0).clientState s (fbCountBktStepProg x) = s := by
  rcases x with ⟨⟨mp, tailLen, b⟩, t, cnt⟩
  simp only [fbCountBktStepProg, StateTransitionSpec.clientState_bind, clientState_read,
    clientState_rdTailOwnerProg, StateTransitionSpec.clientState_pure,
    apply_ite ((Memory.spec 0).clientState s), ite_self]

private theorem realizesBounded_fbCountBktStep :
    RealizesBounded .exact fbCountBktStepProg
      (WordEncoding.encode (α := (BlockPoolLayout × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      FbMetaValidPre (fun _ _ => 0) := by
  realize [realizesBounded_rdTailOwner] cases ⟨⟨mp, tailLen, b⟩, t, cnt⟩
  all_goals
    have := meta_tail_step_bounds h.1 h.2 hmem
    dsimp only [Fits] at *
    first | exact (BlockPoolLayout.tailOwner_idx_lt ‹t < 8 * mp.M * mp.K›).1 | omega

private theorem fbCountBktLoop_framed {mp : BlockPoolLayout} {w tailLen b : ℕ} {s₀ : Memory.State}
    (hv : mp.Valid w) (hfr : mp.inFrontier s₀.frontier) (htl_le : tailLen ≤ 8 * mp.M * mp.K) :
    Memory.FramedTriple w s₀ (iterate fbCountBktStepProg (mp, (tailLen, b)) tailLen (0, 0))
      (3 * tailLen) ∅ fun r t =>
        t = s₀ ∧ r.2 = ((Finset.range tailLen).filter
          (fun i => (extractFallback mp s₀.mem).ownerTail i = b)).card := by
  set ot := (extractFallback mp s₀.mem).ownerTail
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  refine (Memory.FramedTriple.iterate (safe := FbMetaValidPre) (c := 3) (S := ∅)
    (fun k r t => t = s₀ ∧ r.1 = k ∧ r.2 = ((Finset.range k).filter (fun i => ot i = b)).card)
    ⟨rfl, rfl, rfl⟩ (fun k hk ⟨idx, cnt⟩ t ⟨ht_s, hidx, hcnt⟩ _ => ?_)
    fun _ _ ⟨ht_s, _, hcnt⟩ _ => ⟨ht_s, hcnt⟩).2
  dsimp only at hidx hcnt
  subst hidx ht_s
  have hcnt_le : cnt ≤ idx := hcnt ▸ (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hidx_8 : idx < 8 * mp.M * mp.K := hk.trans_le htl_le
  have hrd := ft_rdTailOwner hv hfr (BlockPoolLayout.tailOwner_idx_lt hidx_8).1
  refine ⟨⟨hv, hfr⟩, ?_⟩
  unfold fbCountBktStepProg
  framed_triple [ite_eq_left hk, ite_eq_left hidx_8, ite_eq_left (by omega : cnt < 8 * mp.M * mp.K),
    tailOwner_eq_extract hidx_8]
  all_goals
    refine ⟨rfl, rfl, ?_⟩
    rw [Finset.range_add_one, Finset.filter_insert, hcnt]
    first
    | rw [ite_eq_left ‹_›,
        Finset.card_insert_of_notMem fun hm => Finset.notMem_range_self (Finset.mem_filter.mp hm).1]
    | rw [ite_eq_right ‹_›]

private def fbFindHeavyBktStepProg : (BlockPoolLayout × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((mp, tailLen), (b, bStar)) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read mp.hdrBase
    if b < mp.M then do
      let tc ← iterate fbCountBktStepProg (mp, (tailLen, b)) tailLen (0, 0)
      if mp.K ≤ tc.2 then pure (b + 1, b) else pure (b + 1, bStar)
    else pure (b, bStar)

private theorem clientState_fbFindHeavyBktStep (x : (BlockPoolLayout × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : (Memory.spec 0).clientState s (fbFindHeavyBktStepProg x) = s := by
  rcases x with ⟨⟨mp, tailLen⟩, b, bStar⟩
  simp only [fbFindHeavyBktStepProg, client_simps,
    clientState_iterate_eq_of fbCountBktStepProg _ (fun _ _ => clientState_fbCountBktStep _ _),
    ite_self]

private theorem realizesBounded_fbFindHeavyBktStep :
    RealizesBounded .exact fbFindHeavyBktStepProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      FbMetaValidPre (fun _ _ => 0) := by
  have hiter := realizesBounded_iterate₀_frontier fbCountBktStepProg
    (fun w' (d' : BlockPoolLayout × (ℕ × ℕ)) fr' => d'.1.Valid w' ∧ d'.1.inFrontier fr')
    realizesBounded_fbCountBktStep
    (fun _ s => one_le_memoryCost_bind_left (le_rfl : 1 ≤ memoryCost (Memory.read _) s))
    (fun _ d' a' s' _ => congrArg Memory.State.frontier (clientState_fbCountBktStep (d', a') s'))
  realize [hiter] cases ⟨⟨mp, tailLen⟩, b, bStar⟩
  obtain ⟨hv, hfr⟩ := h
  have := (BlockPoolLayout.inFrontier_bounds hfr).1
  have := hmem.frontier_fits
  have := hv.bounds_for_omega
  have := hv.eleven_le_w
  dsimp only [Fits] at *
  omega

/-- Read-only outer scan over buckets `0 .. mp.M - 1` (`¬ReadsWidth`, upper-bound cost
`(3 * tailLen + 1) * mp.M`) returning a bucket occurring at least `mp.K` times in
`ownerTail[0 .. tailLen)` whenever one exists. -/
def fbFindHeavyBktLoopProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (mp, tailLen) => do
    let res ← iterate fbFindHeavyBktStepProg (mp, tailLen) mp.M (0, 0)
    pure res.2

/-- `fbFindHeavyBktLoopProg` leaves the memory state unchanged. -/
theorem clientState_fbFindHeavyBktLoopProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (fbFindHeavyBktLoopProg x) = s := by
  rcases x with ⟨mp, tailLen⟩
  simp only [fbFindHeavyBktLoopProg, client_simps]
  exact clientState_iterate_eq_of fbFindHeavyBktStepProg _
    (fun _ _ => clientState_fbFindHeavyBktStep _ _) ..

/-- Parameter-free `RealizesBounded .exact` certificate for `fbFindHeavyBktLoopProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_fbFindHeavyBktLoop :
    RealizesBounded .exact fbFindHeavyBktLoopProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (mp, _) s => mp.Valid w ∧ mp.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbFindHeavyBktStep] cases ⟨mp, tailLen⟩
  exact (iterationSafe_of_frontier fbFindHeavyBktStepProg
    (fun w' (d' : BlockPoolLayout × ℕ) fr' => d'.1.Valid w' ∧ d'.1.inFrontier fr')
    (fun _ _ _ => congrArg Memory.State.frontier (clientState_fbFindHeavyBktStep _ _))
    h mp.M (0, 0)).1

/-- Read-only `Memory.FramedTriple` specification for `fbFindHeavyBktLoopProg` (upper-bound cost
`(3 * tailLen + 1) * mp.M`, `S = ∅`). -/
theorem fbFindHeavyBktLoop_spec {mp : BlockPoolLayout} {w tailLen : ℕ} {s₀ : Memory.State}
    (hv : mp.Valid w) (hfr : mp.inFrontier s₀.frontier) (htl_le : tailLen ≤ 8 * mp.M * mp.K)
    (hex : ∃ b₀ < mp.M, mp.K ≤ ((Finset.range tailLen).filter
      (fun i => (extractFallback mp s₀.mem).ownerTail i = b₀)).card) :
    Memory.FramedTriple w s₀ (fbFindHeavyBktLoopProg (mp, tailLen))
      ((3 * tailLen + 1) * mp.M) ∅ fun bStar t =>
        t = s₀ ∧ bStar < mp.M ∧
        mp.K ≤ ((Finset.range tailLen).filter
          (fun i => (extractFallback mp s₀.mem).ownerTail i = bStar)).card := by
  set ot := (extractFallback mp s₀.mem).ownerTail
  obtain ⟨b₀, _, hb₀_cnt⟩ := hex
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  let Heavy (b : ℕ) : Prop :=
    b < mp.M ∧ mp.K ≤ ((Finset.range tailLen).filter (fun i => ot i = b)).card
  unfold fbFindHeavyBktLoopProg
  refine (Memory.FramedTriple.iterate (safe := FbMetaValidPre) (c := 3 * tailLen + 1) (S := ∅)
    (Q := fun r t => t = s₀ ∧ Heavy r.2)
    (fun k r t => t = s₀ ∧ r.1 = k ∧ (Heavy r.2 ∨ k ≤ b₀))
    ⟨rfl, rfl, Or.inr (Nat.zero_le _)⟩ (fun k hk ⟨b, bStar⟩ t ⟨ht_s, hb, hor⟩ _ => ?_)
    fun _ _ ⟨ht_s, _, hor⟩ _ => ⟨ht_s, hor.resolve_right (by omega)⟩).2.call (c₂ := 0)
      (Set.empty_subset _) fun _ _ h _ => Memory.FramedTriple.pure h
  dsimp only at hb hor
  subst hb ht_s
  refine ⟨⟨hv, hfr⟩, ?_⟩
  unfold fbFindHeavyBktStepProg
  framed_triple_step
  rw [ite_eq_left hk]
  refine (fbCountBktLoop_framed (b := b) hv hfr htl_le).call (c₂ := 0) (Set.empty_subset _)
    fun tc t₁ ⟨ht₁, hcnt⟩ _ => ?_
  rw [ht₁, hcnt]
  split_ifs with hge
  · exact Memory.FramedTriple.pure ⟨rfl, rfl, Or.inl ⟨hk, hge⟩⟩
  · exact Memory.FramedTriple.pure ⟨rfl, rfl, hor.imp id fun hle =>
      Nat.succ_le_of_lt (lt_of_le_of_ne hle fun heq => hge (heq ▸ hb₀_cnt))⟩

/-! ## Section 4: Matching Tail-Slot Scan (`FbFindMatchArgs`, `fbFindMatchLoopProg`) -/

/-- 16-word argument bundle for `fbFindMatchLoopProg`. -/
structure FbFindMatchArgs where
  /-- Fallback block-pool metadata layout (`13` words). -/
  mp : BlockPoolLayout
  /-- Active tail length `tailLen ≤ 8 * mp.M * mp.K`. -/
  tailLen : ℕ
  /-- Target bucket index to locate in `[dst, tailLen)`. -/
  bStar : ℕ
  /-- Inclusive starting tail offset `dst`. -/
  dst : ℕ
  deriving DecidableEq

/-- Faithful 16-word register encoding of `FbFindMatchArgs`. -/
word_enc_structure encFbFindMatchArgs : FbFindMatchArgs where
  mp : encBlockPoolLayout, tailLen : wordWords, bStar : wordWords, dst : wordWords

instance : WordEncoding FbFindMatchArgs := ⟨16, encFbFindMatchArgs⟩

/-- 3-word loop accumulator for `fbFindMatchStepProg`. -/
private structure FbFindMatchAcc where
  cur : ℕ
  found : ℕ
  src : ℕ

private word_enc_structure encFbFindMatchAcc : FbFindMatchAcc where
  cur : wordWords, found : wordWords, src : wordWords

private instance : WordEncoding FbFindMatchAcc := ⟨3, encFbFindMatchAcc⟩

private def fbFindMatchStepProg : FbFindMatchArgs × FbFindMatchAcc → Memory.Prog FbFindMatchAcc
  | (⟨mp, tailLen, bStar, _⟩, ⟨t, found, src⟩) => do
    -- Unconditional header read guarantees `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let _ ← Memory.read mp.hdrBase
    if t < tailLen then
      if t < 8 * mp.M * mp.K then do
        let bt ← rdTailOwnerProg (mp, 2 * t)
        if found = 0 ∧ bt = bStar then pure ⟨t + 1, 1, t⟩ else pure ⟨t + 1, found, src⟩
      else pure ⟨t, found, src⟩
    else pure ⟨t, found, src⟩

private def FbFindMatchStepPre (w : ℕ) : FbFindMatchArgs × FbFindMatchAcc → Memory.State → Prop
  | (args, _), s => args.mp.Valid w ∧ args.mp.inFrontier s.frontier

private theorem clientState_fbFindMatchStep (x : FbFindMatchArgs × FbFindMatchAcc)
    (s : Memory.State) : (Memory.spec 0).clientState s (fbFindMatchStepProg x) = s := by
  rcases x with ⟨⟨mp, tailLen, bStar, _⟩, ⟨t, found, src⟩⟩
  simp only [fbFindMatchStepProg, StateTransitionSpec.clientState_bind, clientState_read,
    clientState_rdTailOwnerProg, StateTransitionSpec.clientState_pure,
    apply_ite ((Memory.spec 0).clientState s), ite_self]

private theorem realizesBounded_fbFindMatchStep :
    RealizesBounded .exact fbFindMatchStepProg
      (WordEncoding.encode (α := FbFindMatchArgs × FbFindMatchAcc))
      (WordEncoding.encode (α := FbFindMatchAcc))
      FbFindMatchStepPre (fun _ _ => 0) := by
  realize [realizesBounded_rdTailOwner] cases ⟨⟨mp, tailLen, bStar, _⟩, ⟨t, found, src⟩⟩
  all_goals
    have := meta_tail_step_bounds h.1 h.2 hmem
    dsimp only [Fits] at *
    first | exact (BlockPoolLayout.tailOwner_idx_lt ‹t < 8 * mp.M * mp.K›).1 | omega

/-- Read-only scan over `[args.dst, min args.tailLen (8 * args.mp.M * args.mp.K))`
(`¬ReadsWidth`, upper-bound cost `3 * (args.tailLen - args.dst)`) returning a tail index
`src ∈ [args.dst, args.tailLen)` with `ownerTail src = args.bStar` whenever one exists and
`args.tailLen ≤ 8 * args.mp.M * args.mp.K`. -/
def fbFindMatchLoopProg : FbFindMatchArgs → Memory.Prog ℕ
  | args =>
    if args.dst ≤ args.tailLen then do
      let res ← iterate fbFindMatchStepProg args (args.tailLen - args.dst)
        ⟨args.dst, 0, args.dst⟩
      pure res.src
    else
      pure args.dst

/-- `fbFindMatchLoopProg` leaves the memory state unchanged. -/
theorem clientState_fbFindMatchLoopProg (args : FbFindMatchArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (fbFindMatchLoopProg args) = s := by
  simp only [fbFindMatchLoopProg, client_simps]
  split_ifs
  · exact clientState_iterate_eq_of fbFindMatchStepProg _
      (fun _ _ => clientState_fbFindMatchStep _ _) ..
  · rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbFindMatchLoopProg` (`¬ReadsWidth`).
-/
theorem realizesBounded_fbFindMatchLoop :
    RealizesBounded .exact fbFindMatchLoopProg
      (WordEncoding.encode (α := FbFindMatchArgs)) (WordEncoding.encode (α := ℕ))
      (fun w args s => args.mp.Valid w ∧ args.mp.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbFindMatchStep] cases ⟨mp, tailLen, bStar, dst⟩
  all_goals
    have := h.1.eleven_le_w
    first
    | exact (iterationSafe_of_frontier fbFindMatchStepProg
        (fun w' (d' : FbFindMatchArgs) fr' => d'.mp.Valid w' ∧ d'.mp.inFrontier fr')
        (fun _ _ _ => congrArg Memory.State.frontier (clientState_fbFindMatchStep _ _))
        h (tailLen - dst) ⟨dst, 0, dst⟩).1
    | omega

/-- Read-only `Memory.FramedTriple` specification for `fbFindMatchLoopProg` (upper-bound cost
`3 * (args.tailLen - args.dst)`, `S = ∅`). -/
theorem fbFindMatchLoop_spec {args : FbFindMatchArgs} {w : ℕ} {s₀ : Memory.State}
    (hv : args.mp.Valid w) (hfr : args.mp.inFrontier s₀.frontier)
    (htl_le : args.tailLen ≤ 8 * args.mp.M * args.mp.K)
    (hex : ∃ j, args.dst ≤ j ∧ j < args.tailLen ∧
      (extractFallback args.mp s₀.mem).ownerTail j = args.bStar) :
    Memory.FramedTriple w s₀ (fbFindMatchLoopProg args)
      (3 * (args.tailLen - args.dst)) ∅ fun src t =>
        t = s₀ ∧ args.dst ≤ src ∧ src < args.tailLen ∧
        (extractFallback args.mp s₀.mem).ownerTail src = args.bStar := by
  rcases args with ⟨mp, tailLen, bStar, dst⟩
  dsimp only at *
  set ot := (extractFallback mp s₀.mem).ownerTail
  obtain ⟨j₀, hj₀_ge, hj₀_lt, hj₀_eq⟩ := hex
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold fbFindMatchLoopProg
  dsimp only
  rw [ite_eq_left (by omega)]
  refine (Memory.FramedTriple.iterate (safe := FbFindMatchStepPre) (c := 3) (S := ∅)
    (Q := fun (r : FbFindMatchAcc) t => t = s₀ ∧ dst ≤ r.src ∧ r.src < tailLen ∧ ot r.src = bStar)
    (fun k (r : FbFindMatchAcc) t => t = s₀ ∧ r.cur = dst + k ∧
      ((r.found = 0 ∧ dst + k ≤ j₀) ∨
        (r.found = 1 ∧ dst ≤ r.src ∧ r.src < dst + k ∧ ot r.src = bStar)))
    ⟨rfl, (Nat.add_zero dst).symm, Or.inl ⟨rfl, by omega⟩⟩
    (fun k hk ⟨idx, found, src⟩ t ⟨ht_s, hidx, hor⟩ _ => ?_)
    fun r _ ⟨ht_s, _, hor⟩ _ => hor.elim (fun ⟨_, hle⟩ => by omega)
      fun ⟨_, hlo, hhi, heq⟩ => ⟨ht_s, hlo, by omega, heq⟩).2.call (c₂ := 0) (Set.empty_subset _)
        fun _ _ h _ => Memory.FramedTriple.pure h
  dsimp only at hidx hor
  subst hidx ht_s
  have hidx_lt : dst + k < tailLen := by omega
  have hidx_8 : dst + k < 8 * mp.M * mp.K := hidx_lt.trans_le htl_le
  have hrd := ft_rdTailOwner hv hfr (BlockPoolLayout.tailOwner_idx_lt hidx_8).1
  refine ⟨⟨hv, hfr⟩, ?_⟩
  unfold fbFindMatchStepProg
  framed_triple [ite_eq_left hidx_lt, ite_eq_left hidx_8, tailOwner_eq_extract hidx_8]
  · rename_i hhit
    dsimp only
    exact ⟨rfl, rfl, Or.inr ⟨rfl, Nat.le_add_right dst k, by omega, hhit.2⟩⟩
  · rename_i hhit
    dsimp only
    exact ⟨rfl, rfl, hor.imp
      (fun ⟨hf, hle⟩ => ⟨hf, lt_of_le_of_ne hle fun heq => hhit ⟨hf, heq ▸ hj₀_eq⟩⟩)
      fun ⟨hf, h1, h2, h3⟩ => ⟨hf, h1, by omega, h3⟩⟩

/-! ## Section 5: Simultaneous Tail-Slot Swap (`FbSwapTailArgs`, `fbSwapTailSlotsProg`) -/

/-- 30-word argument bundle for `fbSwapTailSlotsProg`. -/
structure FbSwapTailArgs where
  /-- Underlying fallback `BlockPoolSysLayout` (`27` words). -/
  sysL : BlockPoolSysLayout
  /-- Base virtual slot offset of the tail region (typically `fullBlocks * sysL.mp.K`). -/
  fbBase : ℕ
  /-- First tail offset to swap (`< 8 * sysL.mp.M * sysL.mp.K`). -/
  t₁ : ℕ
  /-- Second tail offset to swap (`< 8 * sysL.mp.M * sysL.mp.K`). -/
  t₂ : ℕ
  deriving DecidableEq

/-- Faithful 30-word register encoding of `FbSwapTailArgs`. -/
word_enc_structure encFbSwapTailArgs : FbSwapTailArgs where
  sysL : encBlockPoolSysLayout, fbBase : wordWords, t₁ : wordWords, t₂ : wordWords

instance : WordEncoding FbSwapTailArgs := ⟨30, encFbSwapTailArgs⟩

private theorem frontier_wrTailOwnerProg (mp : BlockPoolLayout) (idx val : ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (wrTailOwnerProg (mp, (idx, val)))).frontier = s.frontier :=
  rfl

private theorem update_swap_eq_physSwap {α : Type*} (f : ℕ → α) (i j : ℕ) :
    Function.update (Function.update f i (f j)) j (f i) = (PhysSwap.mk i j).apply f := by
  unfold PhysSwap.apply
  split_ifs with h
  · dsimp only at h
    rw [h, Function.update_eq_self, Function.update_eq_self]
  · rfl

/-- Swap tail offsets `args.t₁` and `args.t₂` simultaneously in `args.sysL.io` (at
`args.fbBase + args.t₁`, `args.fbBase + args.t₂`) and in `ownerTail` (`tailOwnerReg` even lanes
`2 * args.t₁`, `2 * args.t₂`) (`¬ReadsWidth`, upper-bound cost `92`, modifies at most
`args.sysL.mp.tailOwnerReg ∪ args.sysL.io.ownedSet`). -/
def fbSwapTailSlotsProg : FbSwapTailArgs → Memory.Prog Unit
  | ⟨L, fbBase, t₁, t₂⟩ =>
    if t₁ < L.io.pgL.nCap then
      if t₂ < L.io.pgL.nCap then
        if t₁ < 8 * L.mp.M * L.mp.K then
          if t₂ < 8 * L.mp.M * L.mp.K then
            if fbBase < L.io.pgL.nCap - t₁ then
              if fbBase < L.io.pgL.nCap - t₂ then do
                let b₁ ← rdTailOwnerProg (L.mp, 2 * t₁)
                let b₂ ← rdTailOwnerProg (L.mp, 2 * t₂)
                slotIoSwapProg (L.io, (fbBase + t₁, fbBase + t₂))
                wrTailOwnerProg (L.mp, (2 * t₁, b₂))
                wrTailOwnerProg (L.mp, (2 * t₂, b₁))
              else pure ()
            else pure ()
          else pure ()
        else pure ()
      else pure ()
    else pure ()

/-- `fbSwapTailSlotsProg` preserves `s.frontier`. -/
theorem frontier_fbSwapTailSlotsProg (args : FbSwapTailArgs) (s : Memory.State)
    (hw : 0 < args.sysL.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbSwapTailSlotsProg args)).frontier = s.frontier := by
  rcases args with ⟨L, fbBase, t₁, t₂⟩
  simp only [fbSwapTailSlotsProg, client_simps, frontier_wrTailOwnerProg]
  split_ifs
  · exact (rwConfined_slotIoSwapProg (L := L.io) hw Set.Subset.rfl Set.Subset.rfl).frontier_eq
      (w := 0)
  all_goals rfl

/-- Parameter-free `RealizesBounded .exact` certificate for `fbSwapTailSlotsProg` (`¬ReadsWidth`).
-/
theorem realizesBounded_fbSwapTailSlots :
    RealizesBounded .exact fbSwapTailSlotsProg
      (WordEncoding.encode (α := FbSwapTailArgs))
      (WordEncoding.encode (α := Unit))
      (fun w args s => args.sysL.Valid w ∧ args.sysL.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_rdTailOwner, realizesBounded_slotIoSwap, realizesBounded_wrTailOwner]
    cases ⟨L, fbBase, t₁, t₂⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := meta_tail_step_bounds hv.mp_valid hfr.1 hmem
    have : L.io.pgL.nCap < 2 ^ w := hwords 21
    have : fbBase < 2 ^ w := hwords 27
    have : t₁ < 2 ^ w := hwords 28
    have : t₂ < 2 ^ w := hwords 29
    first | exact hv.mp_valid | exact hv.io_valid | exact hfr.2 |
      exact hv.mp_valid.fits_readPacked_ptr |
      exact (BlockPoolLayout.tailOwner_idx_lt ‹t₁ < 8 * L.mp.M * L.mp.K›).1 |
      exact (BlockPoolLayout.tailOwner_idx_lt ‹t₂ < 8 * L.mp.M * L.mp.K›).1 |
      fits | omega

/-- `Memory.FramedTriple` specification for `fbSwapTailSlotsProg` (upper-bound cost `92`, modifies
at most `args.sysL.mp.tailOwnerReg ∪ args.sysL.io.ownedSet`). -/
theorem fbSwapTailSlotsProg_spec {args : FbSwapTailArgs} {w nSide slack : ℕ}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : args.sysL.Valid w)
    (hfr : args.sysL.inFrontier s₀.frontier)
    (hio : args.sysL.io.StateInvWithSlack s₀.mem nSide slack)
    (ht₁ : args.t₁ < 8 * args.sysL.mp.M * args.sysL.mp.K)
    (ht₂ : args.t₂ < 8 * args.sysL.mp.M * args.sysL.mp.K)
    (hp₁ : args.fbBase + args.t₁ < nSide) (hp₂ : args.fbBase + args.t₂ < nSide) :
    let L := args.sysL
    let fb := extractFallback L.mp s₀.mem
    Memory.FramedTriple w s₀ (fbSwapTailSlotsProg args) 92
      (L.mp.tailOwnerReg ∪ L.io.ownedSet) fun r t =>
        r = () ∧ Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        extractFallback L.mp t.mem =
          { fb with ownerTail := (PhysSwap.mk args.t₁ args.t₂).apply fb.ownerTail } ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          (PhysSwap.mk (args.fbBase + args.t₁) (args.fbBase + args.t₂)).apply
            (slotIoPairAt L.io s₀.mem) p) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  rcases args with ⟨L, fbBase, t₁, t₂⟩
  dsimp only at *
  set fb := extractFallback L.mp s₀.mem
  have hns_le := hio.len_le_nCap
  have hb₁ := tailOwner_eq_extract ht₁ ▸ readPacked_lt _ _ _ s₀.mem (2 * t₁)
  have hb₂ := tailOwner_eq_extract ht₂ ▸ readPacked_lt _ _ _ s₀.mem (2 * t₂)
  unfold fbSwapTailSlotsProg
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left ht₁, ite_eq_left ht₂,
    ite_eq_left (by omega), ite_eq_left (by omega)]
  refine ((ft_rdTailOwner hv.mp_valid hfr.1 (BlockPoolLayout.tailOwner_idx_lt ht₁).1).call_eq
    (Set.empty_subset _)
    ((ft_rdTailOwner hv.mp_valid hfr.1 (BlockPoolLayout.tailOwner_idx_lt ht₂).1).call_eq
    (Set.empty_subset _) ((hv.io_valid.hwEq ▸ slotIoSwapProg_framedTriple (hv.io_valid.hwEq ▸ hwf)
    (hv.io_valid.hwEq ▸ hv.io_valid) hfr.2 hio hp₁ hp₂).call (c₂ := 8) Set.subset_union_right
      fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpart₁⟩ hm₀ => ?_))).mono (by decide) fun _ _ h => h
  rw [tailOwner_eq_extract ht₁, tailOwner_eq_extract ht₂]
  have hfb₁ : extractFallback L.mp s₁.mem = fb := extractFallback_congr hv.mp_valid.w_pos
    fun a ha => hm₀.2 a (hfr.1 a ha) (Set.disjoint_left.mp hv.disjoint ha)
  have hto_fr := (BlockPoolLayout.inFrontier_bounds (hfr₁ ▸ hfr.1)).2.2.2.2.2
  refine ((ft_wrPacked hv.mp_valid hwf₁ hto_fr (BlockPoolLayout.tailOwner_idx_lt ht₁).1
    Set.Subset.rfl (val := fb.ownerTail t₂)).wellFormed hwf₁).call
    (c₂ := 4) Set.subset_union_left fun _ s₂ ⟨⟨_, hs₂⟩, hwf₂⟩ hm₁ => ?_
  subst hs₂
  refine ((ft_wrPacked hv.mp_valid hwf₂ hto_fr (BlockPoolLayout.tailOwner_idx_lt ht₂).1
    Set.Subset.rfl (val := fb.ownerTail t₁)).wellFormed hwf₂).weaken
    Set.subset_union_left fun r s₃ ⟨⟨hr, hs₃⟩, hwf₃⟩ hm₂ => ?_
  subst hs₃
  have hio_eq : ∀ a ∈ L.io.ownedSet, _ = s₁.mem a := fun a ha =>
    (hm₁.trans hm₂).2 a (hfr₁ ▸ hfr.2.mem_owned_lt ha)
      (Set.disjoint_right.mp (hv.disjoint.mono_left L.mp.reg_sub_fp.2.2.2.2.2) ha)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₃, harr₃⟩ := L.io.congr_of_outside hwIo hio₁ hio_eq
  refine ⟨hr, hwf₃, hfr₁, ?_, hio₃, fun p hp => (harr₃ p hp).trans (harr₁ p hp), fun hnz =>
    L.io.partner_trans (hpart₁ hnz) (L.io.partner_congr_of_outside hwIo hio₁ hio_eq hnz)⟩
  rw [extractFallback_writeOwnerTail hv.mp_valid ht₂ hb₁,
    extractFallback_writeOwnerTail hv.mp_valid ht₁ hb₂, hfb₁, update_swap_eq_physSwap]

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
