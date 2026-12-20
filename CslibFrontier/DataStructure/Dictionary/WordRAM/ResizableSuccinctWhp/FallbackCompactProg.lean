/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SmallEpochProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackSwapProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Pure-Slab Prefix Compaction (`FallbackCompactProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024], Sections
4–6), stacked on `FallbackSwapProg`. Downstream fallback transition routines consume
`fbCompactPureProg` under `#3167` and `#5356`.

Sweeps `[0, nSide / L.mp.K)` across packed block metadata and `L.io` virtual slots (`(curBlk,
sPure)` starting from `(0, 0)`), swapping each encountered pure slab (`blkTag = 1`) into prefix
position `sPure` across virtual slots and packed `blkReg` lanes `0, 1, 2`, returning `sPure`.
Establishes that `[0, sPure)` holds only pure slabs, `[sPure, bFull)` holds only non-pure blocks,
the remaining `[sPure * K, nSide)` tail has length `< 6 * M * K`, and `PoolItemsRefines` transfers
along the induced slot permutation.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.CompactPost`: postcondition record
  capturing the induced block permutation `π`, `[0, sPure)` / `[sPure, bFull)` partition, packed
  block lanes, `SlotIoLayout.StateInvWithSlack`, partner state, and `< 6 * M * K` tail bound.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbCompactPureProg`: deterministic
  width-oblivious (`¬ReadsWidth`) pure-slab prefix compaction routine (`BlockPoolSysLayout →
  Memory.Prog ℕ`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.frontier_fbCompactPureProg`:
  `s.frontier` preservation for `fbCompactPureProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_fbCompactPure`:
  parameter-free `RealizesBounded .exact` (`¬ReadsWidth`, zero auxiliary work) certificate for
  `fbCompactPureProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbCompactPureProg_spec`: end-to-end
  `Memory.FramedTriple` specification (cost `≤ (81 * L.mp.K + 39) * bp.bFull + 1`, frame
  `L.mp.blkReg ∪ L.io.ownedSet`) establishing `CompactPost` and `PoolItemsRefines` transport along
  the induced slot permutation via `PoolItemsRefines.comp_perm`.

## Implementation notes

`perm_lt_of_fix` is exported for downstream `CompactPost` consumers (`FallbackEnterProg`) to recover
`π B < bFull` for `B < bFull` from `CompactPost.fix_hi`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset

/-! ## Section 1: Private Pure-Slab Block Swap and Loop Step Primitives -/

private def fbSwapSlabLaneProg : (BlockPoolLayout × ℕ) × (ℕ × ℕ) → Memory.Prog Unit
  | ((mp, lane), (curBlk, sPure)) => do
    let v₁ ← rdBlkArrProg (mp, 4 * sPure + lane)
    let v₂ ← rdBlkArrProg (mp, 4 * curBlk + lane)
    wrBlkArrProg (mp, (4 * sPure + lane, v₂))
    wrBlkArrProg (mp, (4 * curBlk + lane, v₁))

private theorem swap_lt {a b c n : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    Equiv.swap a b c < n := by
  dsimp only [Equiv.swap_apply_def]
  split_ifs <;> assumption

private theorem realizesBounded_fbSwapSlabLane :
    RealizesBounded .exact fbSwapSlabLaneProg
      (WordEncoding.encode (α := (BlockPoolLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w ((mp, lane), (curBlk, sPure)) _ =>
        mp.Valid w ∧ lane < 4 ∧ curBlk < mp.maxBlks ∧ sPure < mp.maxBlks)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_wrBlkArr] cases ⟨⟨mp, lane⟩, ⟨curBlk, sPure⟩⟩
  all_goals
    obtain ⟨hv, hlane, hcur, hsp⟩ := h
    have hfit := hv.hfitBlk
    have h2w : 16 ≤ 2 ^ w :=
      (by decide : 16 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hv.eleven_le_w)
    dsimp only [Fits, StateTransitionSpec.clientState, StateTransitionSpec.clientResult] at *
    first | exact hv.fits_readPacked_ptr | omega

private theorem ft_fbSwapSlabLane {w lane curBlk sPure : ℕ} {mp : BlockPoolLayout}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : mp.Valid w)
    (hfr : mp.inFrontier s₀.frontier) (hlane : lane < 4)
    (hcur : curBlk < mp.maxBlks) (hsp : sPure < mp.maxBlks) :
    Memory.FramedTriple w s₀ (fbSwapSlabLaneProg ((mp, lane), (curBlk, sPure))) 12 mp.blkReg
      fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        ∀ b < mp.maxBlks, ∀ ln < 4,
          readPacked mp.blkBase mp.ptrBits mp.w t.mem (4 * b + ln) =
            readPacked mp.blkBase mp.ptrBits mp.w s₀.mem
              (4 * (if ln = lane then Equiv.swap sPure curBlk b else b) + ln) := by
  unfold fbSwapSlabLaneProg
  refine (ft_rdBlk hv hfr (idx := 4 * sPure + lane) (by omega)).call_eq (c₂ := 10)
    (Set.empty_subset _) ?_
  refine (ft_rdBlk hv hfr (idx := 4 * curBlk + lane) (by omega)).call_eq (c₂ := 8)
    (Set.empty_subset _) ?_
  refine (ft_wrBlk hv hwf hfr (idx := 4 * sPure + lane) (by omega)
    (readPacked_lt mp.blkBase mp.ptrBits mp.w s₀.mem _)).call (c₂ := 4) Set.Subset.rfl
    fun _ _ ⟨_, hfr₁, hwf₁, hself₁, hne₁⟩ _ =>
      (ft_wrBlk hv hwf₁ (hfr₁.symm ▸ hfr) (idx := 4 * curBlk + lane) (by omega)
        (readPacked_lt mp.blkBase mp.ptrBits mp.w s₀.mem _)).mono le_rfl
        fun _ _ ⟨_, hfr₂, hwf₂, hself₂, hne₂⟩ =>
          ⟨hwf₂, hfr₂.trans hfr₁, fun b _ ln hln => by
            split_ifs with hle
            · subst hle
              by_cases hbc : b = curBlk
              · rw [hbc, hself₂, Equiv.swap_apply_right]
              · rw [hne₂ _ (by omega)]
                by_cases hbs : b = sPure
                · rw [hbs, hself₁, Equiv.swap_apply_left]
                · rw [hne₁ _ (by omega), Equiv.swap_apply_of_ne_of_ne hbs hbc]
            · rw [hne₂ _ (by omega), hne₁ _ (by omega)]⟩

private def fbCompactSwapBlkProg : BlockPoolSysLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (curBlk, sPure)) => do
    let k := L.mp.K
    fbSwapRangeProg ⟨L, sPure * k, curBlk * k, k⟩
    fbSwapSlabLaneProg ((L.mp, 0), (curBlk, sPure))
    fbSwapSlabLaneProg ((L.mp, 1), (curBlk, sPure))
    fbSwapSlabLaneProg ((L.mp, 2), (curBlk, sPure))

private theorem frontier_fbCompactSwapBlkProg (x : BlockPoolSysLayout × (ℕ × ℕ))
    (s : Memory.State) (hw : 0 < x.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactSwapBlkProg x)).frontier = s.frontier := by
  rcases x with ⟨L, ⟨curBlk, sPure⟩⟩
  simp only [fbCompactSwapBlkProg, StateTransitionSpec.clientState_bind]
  exact frontier_fbSwapRangeProg _ s hw

private theorem realizesBounded_fbCompactSwapBlk :
    RealizesBounded .exact fbCompactSwapBlkProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (curBlk, sPure)) s =>
        L.Valid w ∧ L.inFrontier s.frontier ∧ curBlk * L.mp.K < 2 ^ w ∧
        sPure * L.mp.K < 2 ^ w ∧ curBlk < L.mp.maxBlks ∧ sPure < L.mp.maxBlks)
      (fun _ _ => 0) := by
  realize [realizesBounded_fbSwapRange, realizesBounded_fbSwapSlabLane] cases ⟨L, ⟨curBlk, sPure⟩⟩
  all_goals
    obtain ⟨hv, hfr, hcurK, hspK, hcur, hsp⟩ := h
    have h2w : 16 ≤ 2 ^ w :=
      (by decide : 16 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by decide) hv.mp_valid.eleven_le_w)
    dsimp only [Fits] at *
    first | exact hv.mp_valid | omega

private theorem ft_fbSwapThreeLanes {w curBlk sPure : ℕ} {mp : BlockPoolLayout}
    {s₁ : Memory.State} (hwf : Memory.WellFormed w s₁) (hv : mp.Valid w)
    (hfr : mp.inFrontier s₁.frontier) (hcur : curBlk < mp.maxBlks) (hsp : sPure < mp.maxBlks) :
    Memory.FramedTriple w s₁
      (do
        fbSwapSlabLaneProg ((mp, 0), (curBlk, sPure))
        fbSwapSlabLaneProg ((mp, 1), (curBlk, sPure))
        fbSwapSlabLaneProg ((mp, 2), (curBlk, sPure)))
      36 mp.blkReg fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧
        ∀ b < mp.maxBlks, ∀ ln < 4,
          readPacked mp.blkBase mp.ptrBits mp.w t.mem (4 * b + ln) =
            readPacked mp.blkBase mp.ptrBits mp.w s₁.mem
              (4 * (if ln < 3 then Equiv.swap sPure curBlk b else b) + ln) :=
  (ft_fbSwapSlabLane hwf hv hfr (by decide) hcur hsp).call
    (c₂ := 24) Set.Subset.rfl fun _ _ ⟨hwf₂, hfr₂, hl0⟩ _ =>
      (ft_fbSwapSlabLane hwf₂ hv (hfr₂.symm ▸ hfr) (by decide) hcur hsp).call
        (c₂ := 12) Set.Subset.rfl fun _ _ ⟨hwf₃, hfr₃, hl1⟩ _ =>
          (ft_fbSwapSlabLane hwf₃ hv (hfr₃.symm ▸ hfr₂.symm ▸ hfr) (by decide) hcur hsp).mono
            le_rfl fun _ _ ⟨hwf₄, hfr₄, hl2⟩ =>
              ⟨hwf₄, hfr₄.trans (hfr₃.trans hfr₂), fun b hb ln hln => by
                have hsb := swap_lt hsp hcur hb
                rcases (by omega : ln = 2 ∨ ln = 1 ∨ ln = 0 ∨ ln = 3) with rfl | rfl | rfl | rfl <;>
                  simp only [hl2 _ hb _ hln, hl1 _ hb _ hln, hl1 _ hsb _ hln, hl0 _ hb _ hln,
                    hl0 _ hsb _ hln, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                    Nat.reduceLT, Nat.not_lt_of_ge le_rfl]⟩

private theorem ft_fbCompactSwapBlk {w nSide slack curBlk sPure : ℕ} {L : BlockPoolSysLayout}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hio : L.io.StateInvWithSlack s₀.mem nSide slack)
    (hspLe : sPure ≤ curBlk) (hcurMb : curBlk < L.mp.maxBlks)
    (hcurNs : (curBlk + 1) * L.mp.K ≤ nSide) :
    Memory.FramedTriple w s₀ (fbCompactSwapBlkProg (L, (curBlk, sPure)))
      (81 * L.mp.K + 36) (L.mp.blkReg ∪ L.io.ownedSet) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
        L.io.StateInvWithSlack t.mem nSide slack ∧
        (∀ p < nSide, slotIoPairAt L.io t.mem p =
          slotIoPairAt L.io s₀.mem (swapRangeIdx (sPure * L.mp.K) (curBlk * L.mp.K) L.mp.K p)) ∧
        (∀ b < L.mp.maxBlks, ∀ ln < 4,
          readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem (4 * b + ln) =
            readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₀.mem
              (4 * (if ln < 3 then Equiv.swap sPure curBlk b else b) + ln)) ∧
        (L.io.usePaged ≠ 0 →
          extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
            slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx) := by
  rw [Nat.add_one_mul] at hcurNs
  have hdisj : sPure * L.mp.K = curBlk * L.mp.K ∨
      sPure * L.mp.K + L.mp.K ≤ curBlk * L.mp.K ∨ curBlk * L.mp.K + L.mp.K ≤ sPure * L.mp.K :=
    (eq_or_lt_of_le hspLe).elim (fun h => Or.inl (by rw [h]))
      fun _ => Or.inr (Or.inl (by stride_omega))
  have hspMb : sPure < L.mp.maxBlks := hspLe.trans_lt hcurMb
  have hblkSub : L.mp.blkReg ⊆ L.mp.footprint := fun _ ha => Or.inl (Or.inr ha)
  refine (fbSwapRangeProg_spec (args := ⟨L, sPure * L.mp.K, curBlk * L.mp.K, L.mp.K⟩)
    hwf hv hfr hio (by stride_omega) hcurNs hdisj).call (c₂ := 36) Set.subset_union_right
    fun _ s₁ ⟨_, hwf₁, hfr₁, hio₁, harr₁, hpg₁⟩ hm₁ =>
      (ft_fbSwapThreeLanes hwf₁ hv.mp_valid (hfr₁.symm ▸ hfr.1) hcurMb hspMb).weaken
        Set.subset_union_left fun _ t ⟨hwf₄, hfr₄, hlanes⟩ hm₂ => ?_
  have hblk₁ (b : ℕ) (hb : b < L.mp.maxBlks) (ln : ℕ) (hln : ln < 4) :=
    rdPacked_eq_of_modifies_disj hv.mp_valid hfr.1 hblkSub
      (hv.disjoint.symm.mono_right hblkSub) (idx := 4 * b + ln) (by omega) hm₁
  have hioEq (a : ℕ) (ha : a ∈ L.io.ownedSet) : t.mem a = s₁.mem a :=
    hm₂.2 a (hfr₁.symm ▸ hfr.2.mem_owned_lt ha)
      (Set.disjoint_right.mp (hv.disjoint.mono_left hblkSub) ha)
  have hwIo : 0 < L.io.pgL.w := hv.io_valid.hwEq ▸ hv.io_valid.hw
  obtain ⟨hio₄, harr₄⟩ := L.io.congr_of_outside hwIo hio₁ hioEq
  refine ⟨hwf₄, hfr₄.trans hfr₁, hio₄, fun p hp => (harr₄ p hp).trans (harr₁ p hp),
    fun b hb ln hln => ?_,
    fun hnz => L.io.partner_trans (hpg₁ hnz) (L.io.partner_congr_of_outside hwIo hio₁ hioEq hnz)⟩
  rw [hlanes _ hb _ hln]
  split_ifs
  · exact hblk₁ _ (swap_lt hspMb hcurMb hb) _ hln
  · exact hblk₁ _ hb _ hln

private def fbCompactPureStepProg : (BlockPoolSysLayout × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((L, bFull), (curBlk, sPure)) => do
    -- Unconditional header read ensures `1 ≤ memoryCost` for `RealizesBounded.iterate₀`.
    let nSide ← Memory.read L.mp.hdrBase
    if curBlk < bFull then
      if curBlk < L.mp.maxBlks then do
        let tag ← rdBlkArrProg (L.mp, 4 * curBlk)
        if tag = 1 then
          if sPure ≤ curBlk then
            if bFull ≤ nSide / L.mp.K then do
              fbCompactSwapBlkProg (L, (curBlk, sPure))
              pure (curBlk + 1, sPure + 1)
            else pure (curBlk + 1, sPure)
          else pure (curBlk + 1, sPure)
        else pure (curBlk + 1, sPure)
      else pure (curBlk, sPure)
    else pure (curBlk, sPure)

private theorem frontier_fbCompactPureStepProg (ctx : BlockPoolSysLayout × ℕ) (acc : ℕ × ℕ)
    (s : Memory.State) (hw : 0 < ctx.1.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactPureStepProg (ctx, acc))).frontier = s.frontier := by
  rcases ctx with ⟨L, bFull⟩
  rcases acc with ⟨curBlk, sPure⟩
  simp only [fbCompactPureStepProg, StateTransitionSpec.clientState_bind, clientState_read,
    clientState_rdBlkArrProg, StateTransitionSpec.clientState_pure,
    apply_ite ((Memory.spec 0).clientState s), apply_ite Memory.State.frontier,
    frontier_fbCompactSwapBlkProg (L, (curBlk, sPure)) s hw, ite_self]

private theorem realizesBounded_fbCompactPureStep :
    RealizesBounded .exact fbCompactPureStepProg
      (WordEncoding.encode (α := (BlockPoolSysLayout × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (ctx, _) s => ctx.1.Valid w ∧ ctx.1.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_fbCompactSwapBlk]
    cases ⟨⟨L, bFull⟩, ⟨curBlk, sPure⟩⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have hbd := meta_tail_step_bounds hv.mp_valid hfr.1 hmem
    have hnsW := hmem.mem_fits L.mp.hdrBase
    have hdivW : s.mem L.mp.hdrBase / L.mp.K < 2 ^ w := (Nat.div_le_self _ _).trans_lt hnsW
    have hK := hv.mp_valid.K_pos
    have hfitK := hv.mp_valid.fits_K
    have hfit := hv.mp_valid.hfitBlk
    have hspW : sPure < 2 ^ w := hwords 29
    dsimp only [Fits, StateTransitionSpec.clientState] at *
    first | exact hv.mp_valid | exact hfr | exact hK.ne' | stride_omega

private def fbCompactPureLoopProg : ((BlockPoolSysLayout × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((ctx, acc), fuel) => iterate fbCompactPureStepProg ctx fuel acc

private theorem realizesBounded_fbCompactPureLoop :
    RealizesBounded .exact fbCompactPureLoopProg
      (WordEncoding.encode (α := ((BlockPoolSysLayout × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((ctx, _), _) s => ctx.1.Valid w ∧ ctx.1.inFrontier s.frontier) (fun _ _ => 0) :=
  (realizesBounded_iterate₀_frontier fbCompactPureStepProg
    (fun w ctx fr => ctx.1.Valid w ∧ ctx.1.inFrontier fr) realizesBounded_fbCompactPureStep
    (fun ⟨⟨L, _⟩, _⟩ s =>
      one_le_memoryCost_bind_left (le_rfl : 1 ≤ memoryCost (Memory.read L.mp.hdrBase) s))
    (fun _ ctx a s h => frontier_fbCompactPureStepProg ctx a s
      (h.1.io_valid.hwEq ▸ h.1.io_valid.hw))).consequence
    (fun _ _ _ _ _ h => h) (fun _ _ => le_rfl)

/-! ## Section 2: Loop Invariant, Tail Bound, and `CompactPost` -/

private theorem swapRangeIdx_div_mod {b₁ b₂ K p : ℕ} (hK : 0 < K) :
    let σ := swapRangeIdx (b₁ * K) (b₂ * K) K
    σ p / K = Equiv.swap b₁ b₂ (p / K) ∧ σ p % K = p % K := by
  have hiff (b : ℕ) : (b * K ≤ p ∧ p < b * K + K) ↔ p / K = b :=
    ⟨fun ⟨hlo, hhi⟩ => Nat.div_eq_of_lt_le hlo (Nat.add_one_mul b K ▸ hhi),
     fun h => h ▸ ⟨Nat.div_mul_le_self p K, Nat.mul_comm K (p / K) ▸ Nat.lt_mul_div_succ p hK⟩⟩
  have hstep (a b : ℕ) (ha : p / K = a) :
      (b * K + (p - a * K)) / K = b ∧ (b * K + (p - a * K)) % K = p % K := by
    have hsub : p - a * K = p % K :=
      Nat.sub_eq_of_eq_add' (ha ▸ Nat.mul_comm K (p / K) ▸ (Nat.div_add_mod p K).symm)
    rw [hsub, Nat.mul_comm b K, Nat.mul_add_div hK, Nat.div_eq_of_lt (Nat.mod_lt p hK),
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt p hK)]
    exact ⟨rfl, rfl⟩
  dsimp only [swapRangeIdx]
  split_ifs with h1 h2
  · rw [(hiff b₁).mp h1, Equiv.swap_apply_left]
    exact hstep b₁ b₂ ((hiff b₁).mp h1)
  · rw [(hiff b₂).mp h2, Equiv.swap_apply_right]
    exact hstep b₂ b₁ ((hiff b₂).mp h2)
  · rw [Equiv.swap_apply_of_ne_of_ne (mt (hiff b₁).mpr h1) (mt (hiff b₂).mpr h2)]
    exact ⟨rfl, rfl⟩

/-- A permutation of `ℕ` fixing `[n, ∞)` preserves `[0, n)`. -/
theorem perm_lt_of_fix {n : ℕ} {π : Equiv.Perm ℕ} (hfix : ∀ B, n ≤ B → π B = B)
    {B : ℕ} (hB : B < n) : π B < n := by
  by_contra hge
  have heq : π B = B := π.injective (hfix (π B) (not_lt.mp hge))
  omega

private theorem perm_slot_lt {n K bFull : ℕ} {π : Equiv.Perm ℕ} (hK : 0 < K)
    (hbFull : bFull * K ≤ n) (hfix : ∀ B, bFull ≤ B → π B = B) {p : ℕ} (hp : p < n) :
    π (p / K) * K + p % K < n := by
  by_cases hB : p / K < bFull
  · have := perm_lt_of_fix hfix hB
    have := Nat.mod_lt p hK
    stride_omega
  · rw [hfix _ (Nat.le_of_not_lt hB), Nat.mul_comm, Nat.div_add_mod]
    exact hp

private structure CompactInv (w slack : ℕ) (L : BlockPoolSysLayout) (bp : BlockPoolState)
    (s₀ : Memory.State) (P sPure : ℕ) (π : Equiv.Perm ℕ) (st : Memory.State) : Prop where
  sPure_le : sPure ≤ P
  wf : Memory.WellFormed w st
  fr_eq : st.frontier = s₀.frontier
  fix_mid : ∀ B, P ≤ B → π B = B
  lo_pure : ∀ B < sPure, bp.blkTag (π B) = 1
  mid_nonpure : ∀ B, sPure ≤ B → B < P → bp.blkTag (π B) ≠ 1
  blkTag_eq : ∀ B ≤ bp.bFull, L.mp.rdBlkTag st.mem B = bp.blkTag (π B)
  blkMeta1_eq : ∀ B < bp.bFull, L.mp.rdBlkMeta1 st.mem B = bp.blkMeta1 (π B)
  blkMeta2_eq : ∀ B ≤ bp.bFull, L.mp.rdBlkMeta2 st.mem B = bp.blkMeta2 (π B)
  io_inv : L.io.StateInvWithSlack st.mem bp.nSide slack
  slot_eq : ∀ p < bp.nSide,
    slotIoPairAt L.io st.mem p = slotIoPairAt L.io s₀.mem (π (p / L.mp.K) * L.mp.K + p % L.mp.K)
  partner_eq : L.io.usePaged ≠ 0 →
    extractPageUnperm L.io.pgL st.mem = extractPageUnperm L.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
      slotIoPairAt L.io.partner st.mem idx = slotIoPairAt L.io.partner s₀.mem idx

private theorem compactInv_step_pure {w slack P sPure : ℕ} {L : BlockPoolSysLayout}
    {bp : BlockPoolState} {s₀ t s₂ : Memory.State} {π : Equiv.Perm ℕ}
    (hP : P < bp.bFull) (hK : 0 < L.mp.K) (hK₁ : bp.K = L.mp.K)
    (hi : CompactInv w slack L bp s₀ P sPure π t) (htag1 : bp.blkTag (π P) = 1)
    (hwf₂ : Memory.WellFormed w s₂) (hfr₂ : s₂.frontier = t.frontier)
    (hio₂ : L.io.StateInvWithSlack s₂.mem bp.nSide slack)
    (harr₂ : ∀ p < bp.nSide, slotIoPairAt L.io s₂.mem p =
      slotIoPairAt L.io t.mem (swapRangeIdx (sPure * L.mp.K) (P * L.mp.K) L.mp.K p))
    (hblk₂ : ∀ b < L.mp.maxBlks, ∀ ln < 4,
      readPacked L.mp.blkBase L.mp.ptrBits L.mp.w s₂.mem (4 * b + ln) =
        readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem
          (4 * (if ln < 3 then Equiv.swap sPure P b else b) + ln))
    (hpg₂ : L.io.usePaged ≠ 0 →
      extractPageUnperm L.io.pgL s₂.mem = extractPageUnperm L.io.pgL t.mem ∧
      ∀ idx < (extractPagePair L.io.pgL t.mem).virtLen L.io.partner.side,
        slotIoPairAt L.io.partner s₂.mem idx = slotIoPairAt L.io.partner t.mem idx)
    (hbfMb : bp.bFull < L.mp.maxBlks) :
    CompactInv w slack L bp s₀ (P + 1) (sPure + 1) ((Equiv.swap sPure P).trans π) s₂ := by
  have hspP := hi.sPure_le
  have hbfLe : bp.bFull * L.mp.K ≤ bp.nSide := hK₁ ▸ Nat.div_mul_le_self _ _
  have hblk_sw (B : ℕ) (hB : B ≤ bp.bFull) (ln : ℕ) (hln : ln < 3) :=
    ite_eq_left hln ▸ hblk₂ B (hB.trans_lt hbfMb) ln (by omega)
  have hswLe (B : ℕ) (hB : B ≤ bp.bFull) : Equiv.swap sPure P B ≤ bp.bFull :=
    Nat.lt_succ_iff.mp (swap_lt (by omega) (by omega) (Nat.lt_succ_of_le hB))
  refine
    { sPure_le := Nat.succ_le_succ hspP, wf := hwf₂, fr_eq := hfr₂.trans hi.fr_eq
      fix_mid := fun B hB =>
        (congrArg π (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))).trans
          (hi.fix_mid B (by omega))
      lo_pure := fun B hB => by
        rw [Equiv.trans_apply, Equiv.swap_apply_def]
        split_ifs <;> first | exact htag1 | omega | exact hi.lo_pure B (by omega)
      mid_nonpure := fun B h1 h2 => by
        rw [Equiv.trans_apply, Equiv.swap_apply_def]
        split_ifs <;> first
          | omega
          | exact hi.mid_nonpure sPure le_rfl (by omega)
          | exact hi.mid_nonpure B (by omega) (by omega)
      blkTag_eq := fun B hB => (hblk_sw B hB 0 (by decide)).trans (hi.blkTag_eq _ (hswLe B hB))
      blkMeta1_eq := fun B hB => (hblk_sw B hB.le 1 (by decide)).trans
        (hi.blkMeta1_eq _ (swap_lt (by omega) hP hB))
      blkMeta2_eq := fun B hB => (hblk_sw B hB 2 (by decide)).trans (hi.blkMeta2_eq _ (hswLe B hB))
      io_inv := hio₂
      slot_eq := fun p hp => by
        obtain ⟨hd, hm⟩ := swapRangeIdx_div_mod (b₁ := sPure) (b₂ := P) hK (p := p)
        rw [harr₂ p hp, hi.slot_eq _ (swapRangeIdx_lt (by stride_omega) (by stride_omega) hp),
          hd, hm, Equiv.trans_apply]
      partner_eq := fun hnz => L.io.partner_trans (hi.partner_eq hnz) (hpg₂ hnz) }

private theorem fbCompactPure_loop_step {w slack k sPure : ℕ} {L : BlockPoolSysLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} {π : Equiv.Perm ℕ}
    (hK : 0 < L.mp.K) (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L.mp bp s₀.mem)
    (hbfMb : bp.bFull < L.mp.maxBlks) (hbfNs : bp.bFull * L.mp.K ≤ bp.nSide)
    (hv : L.Valid w) (hk : k < bp.bFull) (hiT : CompactInv w slack L bp s₀ k sPure π t)
    (hframe : ∀ a < s₀.frontier, a ∉ L.mp.blkReg ∪ L.io.ownedSet → t.mem a = s₀.mem a) :
    Memory.FramedTriple w t (fbCompactPureStepProg ((L, bp.bFull), (k, sPure)))
      (81 * L.mp.K + 39) (L.mp.blkReg ∪ L.io.ownedSet) fun a t₂ =>
        ∃ π' : Equiv.Perm ℕ, a.1 = k + 1 ∧ CompactInv w slack L bp s₀ (k + 1) a.2 π' t₂ := by
  have hhdr := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have hnsT : t.mem L.mp.hdrBase = bp.nSide := (hframe L.mp.hdrBase (by omega) fun h => h.elim
    (Set.disjoint_left.mp hv.mp_valid.disj_pairs.1.2.2.2.1 ⟨le_rfl, by omega⟩)
    (Set.disjoint_left.mp hv.disjoint (L.mp.reg_sub_fp.1 ⟨le_rfl, by omega⟩))).trans hrep.hdr_nSide
  refine (Memory.FramedTriple.read_bind (c := 2 + (81 * L.mp.K + 36))
    (hiT.fr_eq ▸ by omega) ?_).mono (by omega) fun _ _ h => h
  rw [hnsT, ite_eq_left hk, ite_eq_left (hk.trans hbfMb)]
  refine (ft_rdBlk hv.mp_valid (hiT.fr_eq ▸ hfr.1) (idx := 4 * k) (by omega)).call_eq
    (Set.empty_subset _) (c₂ := 81 * L.mp.K + 36) ?_
  by_cases hp : L.mp.rdBlkTag t.mem k = 1
  · rw [show readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem (4 * k) =
      L.mp.rdBlkTag t.mem k from rfl, ite_eq_left hp, ite_eq_left hiT.sPure_le,
      ite_eq_left (by stride_omega : bp.bFull ≤ bp.nSide / L.mp.K)]
    exact (ft_fbCompactSwapBlk hiT.wf hv (hiT.fr_eq ▸ hfr) hiT.io_inv hiT.sPure_le
      (hk.trans hbfMb) ((Nat.mul_le_mul_right L.mp.K hk).trans hbfNs)).call (c₂ := 0) Set.Subset.rfl
      fun _ s₂ ⟨hwf₂, hfr₂, hio₂, harr₂, hblk₂, hpg₂⟩ _ => Memory.FramedTriple.pure
        ⟨(Equiv.swap sPure k).trans π, rfl, compactInv_step_pure hk hK hrep.K_eq hiT
          (hiT.blkTag_eq k hk.le ▸ hp) hwf₂ hfr₂ hio₂ harr₂ hblk₂ hpg₂ hbfMb⟩
  · rw [show readPacked L.mp.blkBase L.mp.ptrBits L.mp.w t.mem (4 * k) =
      L.mp.rdBlkTag t.mem k from rfl, ite_eq_right hp]
    exact (Memory.FramedTriple.pure ⟨π, rfl, { hiT with
      sPure_le := hiT.sPure_le.trans (Nat.le_succ k)
      fix_mid := fun B hB => hiT.fix_mid B (by omega)
      mid_nonpure := fun B h1 h2 => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2)).elim
        (hiT.mid_nonpure B h1) fun h => h ▸ hiT.blkTag_eq k hk.le ▸ hp }⟩).mono
      (Nat.zero_le _) fun _ _ h => h

private theorem compactPure_tail_le_six_MK {bp : BlockPoolState} {sPure : ℕ}
    {π : Equiv.Perm ℕ} (hcv : bp.CoreValid) (hsp_le : sPure ≤ bp.bFull)
    (hfix : ∀ B, bp.bFull ≤ B → π B = B)
    (hmid : ∀ B, sPure ≤ B → B < bp.bFull → bp.blkTag (π B) ≠ 1) :
    sPure * bp.K ≤ bp.nSide ∧ bp.nSide - sPure * bp.K < 6 * bp.M * bp.K := by
  have hK := hcv.K_pos
  have hn := bp.nSide_eq
  have hq_le : ∑ b ∈ Finset.range bp.M, bp.q b ≤ sPure := by
    simpa only [card_sigma, card_range] using Finset.card_le_card_of_injOn
      (s := (Finset.range bp.M).sigma (fun b => Finset.range (bp.q b)))
      (t := Finset.range sPure) (fun x => π.symm (bp.slabOf x.1 x.2))
      (fun x hx => by
        simp only [mem_coe, mem_sigma, mem_range] at hx ⊢
        obtain ⟨hP, htg, _, _⟩ := hcv.slab_fwd x.1 hx.1 x.2 hx.2
        exact lt_of_not_ge fun hge => hmid _ hge
          (perm_lt_of_fix (fun B hB => π.symm_apply_eq.mpr (hfix B hB).symm) hP)
          ((Equiv.apply_symm_apply π _).symm ▸ htg))
      fun x₁ hx₁ x₂ hx₂ heq => by
        simp only [mem_coe, mem_sigma, mem_range] at hx₁ hx₂
        obtain ⟨_, _, hb₁, hv₁⟩ := hcv.slab_fwd x₁.1 hx₁.1 x₁.2 hx₁.2
        obtain ⟨_, _, hb₂, hv₂⟩ := hcv.slab_fwd x₂.1 hx₂.1 x₂.2 hx₂.2
        rw [π.symm.injective heq] at hb₁ hv₁
        exact Sigma.ext (hb₁.symm.trans hb₂) (heq_of_eq (hv₁.symm.trans hv₂))
  have hsum := hcv.sum_bktCount_eq_nSide
  simp only [BlockPoolState.bktCount, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hsum_lt : ∑ b ∈ Finset.range bp.M, bp.r b < bp.M * (6 * bp.K) := by
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hcv.M_pos⟩
        fun b hb => (hcv.bkt_bounds b (mem_range.mp hb)).2.1
  have := Nat.mul_le_mul_right bp.K hq_le
  rw [show 6 * bp.M * bp.K = bp.M * (6 * bp.K) by ac_rfl]
  exact ⟨by stride_omega, by omega⟩

/-- Postcondition record for `fbCompactPureProg` after sweeping `[0, bp.bFull)`: `π` permutes
`[0, bp.bFull)` (fixing `[bp.bFull, ∞)`) to pack pure slabs (`blkTag = 1`) into `[0, sPure)` and
non-pure blocks into `[sPure, bp.bFull)`, preserving `L.mp` packed block lanes,
`SlotIoLayout.StateInvWithSlack`, partner state, and the `< 6 * M * K` tail bound. -/
structure CompactPost (w slack : ℕ) (L : BlockPoolSysLayout) (bp : BlockPoolState)
    (s₀ : Memory.State) (sPure : ℕ) (π : Equiv.Perm ℕ) (t : Memory.State) : Prop where
  /-- Number of compacted pure slabs `sPure ≤ bp.bFull`. -/
  sPure_le : sPure ≤ bp.bFull
  /-- Machine-word well-formedness of post-compaction state `t`. -/
  wf : Memory.WellFormed w t
  /-- Compaction leaves `s₀.frontier` unchanged. -/
  fr_eq : t.frontier = s₀.frontier
  /-- `π` fixes all blocks `bp.bFull ≤ B`. -/
  fix_hi : ∀ B, bp.bFull ≤ B → π B = B
  /-- All blocks in `[0, sPure)` are pure slabs (`blkTag = 1`). -/
  lo_pure : ∀ B < sPure, bp.blkTag (π B) = 1
  /-- All blocks in `[sPure, bp.bFull)` are non-pure (`blkTag ≠ 1`). -/
  mid_nonpure : ∀ B, sPure ≤ B → B < bp.bFull → bp.blkTag (π B) ≠ 1
  /-- Compacted `blkTag` lane `0` agrees with `bp.blkTag ∘ π`. -/
  blkTag_eq : ∀ B ≤ bp.bFull, L.mp.rdBlkTag t.mem B = bp.blkTag (π B)
  /-- Compacted `blkMeta1` lane `1` agrees with `bp.blkMeta1 ∘ π`. -/
  blkMeta1_eq : ∀ B < bp.bFull, L.mp.rdBlkMeta1 t.mem B = bp.blkMeta1 (π B)
  /-- Compacted `blkMeta2` lane `2` agrees with `bp.blkMeta2 ∘ π`. -/
  blkMeta2_eq : ∀ B ≤ bp.bFull, L.mp.rdBlkMeta2 t.mem B = bp.blkMeta2 (π B)
  /-- `SlotIoLayout.StateInvWithSlack` is preserved across compaction. -/
  io_inv : L.io.StateInvWithSlack t.mem bp.nSide slack
  /-- Virtual `(q, v)` pairs in `[0, bp.nSide)` are reindexed by block permutation `π`. -/
  slot_eq : ∀ p < bp.nSide,
    slotIoPairAt L.io t.mem p = slotIoPairAt L.io s₀.mem (π (p / L.mp.K) * L.mp.K + p % L.mp.K)
  /-- Partner page metadata and pairs are preserved when `usePaged ≠ 0`. -/
  partner_eq : L.io.usePaged ≠ 0 →
    extractPageUnperm L.io.pgL t.mem = extractPageUnperm L.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair L.io.pgL s₀.mem).virtLen L.io.partner.side,
      slotIoPairAt L.io.partner t.mem idx = slotIoPairAt L.io.partner s₀.mem idx
  /-- Remaining `[sPure * L.mp.K, bp.nSide)` tail satisfies `nSide - sPure * K < 6 * M * K`. -/
  tail_lt : sPure * L.mp.K ≤ bp.nSide ∧ bp.nSide - sPure * L.mp.K < 6 * L.mp.M * L.mp.K

/-! ## Section 3: Public `fbCompactPureProg` and Specifications -/

/-- Deterministic width-oblivious (`¬ReadsWidth`) pure-slab prefix compaction routine: sweeps
`[0, nSide / L.mp.K)`, swaps encountered pure slabs (`blkTag = 1`) into prefix blocks
`[0, sPure)` across `L.io` virtual slots and `L.mp.blkReg` lanes `0, 1, 2`, and returns
`sPure`, framing `L.mp.blkReg ∪ L.io.ownedSet`. -/
def fbCompactPureProg (L : BlockPoolSysLayout) : Memory.Prog ℕ := do
  let nSide ← Memory.read L.mp.hdrBase
  let res ← fbCompactPureLoopProg (((L, nSide / L.mp.K), (0, 0)), nSide / L.mp.K)
  pure res.2

/-- `fbCompactPureProg` leaves `s.frontier` unchanged when `0 < L.io.pgL.w`. -/
theorem frontier_fbCompactPureProg (L : BlockPoolSysLayout) (s : Memory.State)
    (hw : 0 < L.io.pgL.w) :
    ((Memory.spec 0).clientState s (fbCompactPureProg L)).frontier = s.frontier := by
  simp only [fbCompactPureProg, fbCompactPureLoopProg, client_simps]
  exact (@iterationSafe_of_frontier (BlockPoolSysLayout × ℕ) (ℕ × ℕ) fbCompactPureStepProg
    (fun _ _ _ => True) 0 (L, s.mem L.mp.hdrBase / L.mp.K)
    (fun _ _ _ => frontier_fbCompactPureStepProg _ _ _ hw) s trivial _ (0, 0)).2

/-- Parameter-free `RealizesBounded .exact` certificate for `fbCompactPureProg` (`¬ReadsWidth`,
zero auxiliary local work). -/
theorem realizesBounded_fbCompactPure :
    RealizesBounded .exact fbCompactPureProg
      (WordEncoding.encode (α := BlockPoolSysLayout)) (WordEncoding.encode (α := ℕ))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  set_option realize.tidy true in
  realize [realizesBounded_fbCompactPureLoop]
  obtain ⟨hv, hfr⟩ := h
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have hfrW := hmem.frontier_fits
  have hdivW : s.mem d.mp.hdrBase / d.mp.K < 2 ^ w :=
    (Nat.div_le_self _ _).trans_lt (hmem.mem_fits d.mp.hdrBase)
  have hKf := hv.mp_valid.fits_K
  have hKp := hv.mp_valid.K_pos
  dsimp only [Fits] at *
  omega

/-- End-to-end `Memory.FramedTriple` specification for `fbCompactPureProg` on a `CoreValid`
`BlockPoolState`: sweeps `bp.bFull` iterations in cost `≤ (81 * L.mp.K + 39) * bp.bFull + 1`
over frame `L.mp.blkReg ∪ L.io.ownedSet`, returning `sPure` and `π : Equiv.Perm ℕ` satisfying
`CompactPost`, and transferring `PoolItemsRefines` along the induced slot permutation
`p ↦ π (p / L.mp.K) * L.mp.K + p % L.mp.K`. -/
theorem fbCompactPureProg_spec {U V bBits w slack : ℕ} {hBkt : ℕ → ℕ}
    {s_abs : Fin U → Option (Fin V)} {L : BlockPoolSysLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hcv : bp.CoreValid)
    (hrep : BlockPoolRep L.mp bp s₀.mem) (hio : L.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines U V bBits hBkt bp.nSide (fun p => (bp.ownerOf p).1)
      (slotIoPairAt L.io s₀.mem) s_abs) :
    Memory.FramedTriple w s₀ (fbCompactPureProg L) ((81 * L.mp.K + 39) * bp.bFull + 1)
      (L.mp.blkReg ∪ L.io.ownedSet) fun sPure t =>
        ∃ π : Equiv.Perm ℕ, CompactPost w slack L bp s₀ sPure π t ∧
          PoolItemsRefines U V bBits hBkt bp.nSide
            (fun p => (bp.ownerOf (π (p / L.mp.K) * L.mp.K + p % L.mp.K)).1)
            (slotIoPairAt L.io t.mem) s_abs := by
  have hK := hv.mp_valid.K_pos
  have hbfMb := hcv.bFull_lt_maxBlks (maxBlks := L.mp.maxBlks) (hrep.K_eq ▸ hrep.nSide_lt)
  have hbfNs : bp.bFull * L.mp.K ≤ bp.nSide := hrep.K_eq ▸ Nat.div_mul_le_self _ _
  have hcp := (Memory.FramedTriple.iterate (a₀ := (0, 0)) (safe := fun _ _ _ => True)
    (fun (k : ℕ) (acc : ℕ × ℕ) (t : Memory.State) => ∃ π : Equiv.Perm ℕ,
      acc.1 = k ∧ CompactInv w slack L bp s₀ k acc.2 π t)
    ⟨Equiv.refl ℕ, rfl,
      { sPure_le := le_rfl, wf := hwf, fr_eq := rfl, fix_mid := fun _ _ => rfl,
        lo_pure := fun _ h => absurd h (Nat.not_lt_zero _),
        mid_nonpure := fun _ _ h => absurd h (Nat.not_lt_zero _), blkTag_eq := hrep.blkTag,
        blkMeta1_eq := hrep.blkMeta1, blkMeta2_eq := hrep.blkMeta2, io_inv := hio,
        partner_eq := fun _ => ⟨rfl, fun _ _ => rfl⟩,
        slot_eq := fun p _ => congrArg (slotIoPairAt L.io s₀.mem)
          (by rw [Equiv.refl_apply, Nat.mul_comm, Nat.div_add_mod]) }⟩
    (fun k hk ⟨k', sPure⟩ t ⟨π, hkEq, hiT⟩ hm => by
      cases hkEq
      exact ⟨trivial, fbCompactPure_loop_step hK hfr hrep hbfMb hbfNs hv hk hiT hm.2⟩)
    fun _ _ h _ => h).2
  refine Memory.FramedTriple.read_bind (c := (81 * L.mp.K + 39) * bp.bFull)
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8))
      (BlockPoolLayout.inFrontier_bounds hfr.1).1) ?_
  rw [show s₀.mem L.mp.hdrBase / L.mp.K = bp.bFull from
    (Nat.add_zero L.mp.hdrBase ▸ hrep.hdr_nSide) ▸ hrep.K_eq ▸ rfl]
  refine hcp.call (c₂ := 0) Set.Subset.rfl fun res t ⟨π, _, hi₂⟩ _ =>
    Memory.FramedTriple.pure (a := res.2) ?_
  have htl := compactPure_tail_le_six_MK hcv hi₂.sPure_le hi₂.fix_mid hi₂.mid_nonpure
  rw [hrep.K_eq, hrep.M_eq] at htl
  have hσ_dm (p : ℕ) :
      (π (p / L.mp.K) * L.mp.K + p % L.mp.K) / L.mp.K = π (p / L.mp.K) ∧
      (π (p / L.mp.K) * L.mp.K + p % L.mp.K) % L.mp.K = p % L.mp.K :=
    ⟨by rw [Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt (Nat.mod_lt p hK), Nat.add_zero],
     by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt p hK)]⟩
  exact ⟨π,
    { sPure_le := hi₂.sPure_le, wf := hi₂.wf, fr_eq := hi₂.fr_eq, fix_hi := hi₂.fix_mid,
      lo_pure := hi₂.lo_pure, mid_nonpure := hi₂.mid_nonpure, blkTag_eq := hi₂.blkTag_eq,
      blkMeta1_eq := hi₂.blkMeta1_eq, blkMeta2_eq := hi₂.blkMeta2_eq, io_inv := hi₂.io_inv,
      slot_eq := hi₂.slot_eq, partner_eq := hi₂.partner_eq, tail_lt := htl },
    href.comp_perm _ (fun _ => perm_slot_lt hK hbfNs hi₂.fix_mid) (fun p₁ _ p₂ _ heq => by
      rw [← Nat.div_add_mod p₁ L.mp.K, ← Nat.div_add_mod p₂ L.mp.K,
        π.injective ((hσ_dm p₁).1.symm.trans ((congrArg (· / L.mp.K) heq).trans (hσ_dm p₂).1)),
        (hσ_dm p₁).2.symm.trans ((congrArg (· % L.mp.K) heq).trans (hσ_dm p₂).2)])
      (fun _ _ => rfl) hi₂.slot_eq⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
