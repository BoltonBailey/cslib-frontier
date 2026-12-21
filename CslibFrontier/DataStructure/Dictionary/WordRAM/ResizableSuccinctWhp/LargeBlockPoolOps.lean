/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Logic.Function.UpdateKernel
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.SuccPred.Nat

/-!
# Deamortized Hysteresis, Top-Boundary Debt, and Bounded-Swap `BlockPoolState` Operations

All definitions and theorems in this module are **original**. They complete the pure mathematical
invariants and bounded-swap bucket append / pop-back operations of `BlockPoolState` as an
intermediate step toward `#3167` and `#5356` (motivated by
[BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6; no Word-RAM running-time, metadata-space,
or dictionary theorem is proved here).

## Main definitions

* `BlockPoolState.BktHyst`: per-bucket hysteresis invariant parameterized by remaining ticks
  `t ≤ 16`.
* `BlockPoolState.blkWork`: per-block evacuation work measure for an arbitrary physical block `P`
  (bounded by `2 * K` under `CoreValid` when `P < bFull`, vanishing iff `blkTag P = 0`).
* `BlockPoolState.topDebt`: top-boundary Lyapunov debt at `bFull - 2` (bounded by `3 * K` under
  `CoreValid`; under `StepInv b₀ 0`, each `topCleanOne` step decrements `topDebt` by `1` whenever
  `0 < topDebt`).
* `BlockPoolState.Balanced`, `BlockPoolState.StepInv`: full resting invariant (`CoreValid`,
  `BktHyst · 0`, `P + 2 ≤ bFull` on live full non-unreserved blocks `P < bFull` and active top-swap
  blocks without constraining dormant tags at `P > bFull`, `topDebt ≤ 16 * rem`, and
  `bktCount b ≤ maxSlabs * K`) and mid-operation single-bucket step invariant with `t ≤ 16`
  remaining rebalance ticks.
* `BlockPoolState.bktTickOne`, `BlockPoolState.runBktTicks`, `BlockPoolState.runTopCleanTicks`,
  `BlockPoolState.rawPostAppend`, `BlockPoolState.popEndCoord`, `BlockPoolState.popTopCoord`,
  `BlockPoolState.prepPopBktBack`, `BlockPoolState.commitPopBktBack`: staged sub-transitions and
  `Cslib.DataStructure.WordRAM.Resizable.iterSwaps`-backed tick loops for downstream Word-RAM
  refinement (with additive composition laws `BlockPoolState.runBktTicks_add`,
  `BlockPoolState.runTopCleanTicks_add`).
* `BlockPoolState.stepAppend`, `BlockPoolState.stepPopBack`: pure deamortized bucket append and
  pop-back transitions emitting explicit `PhysSwap` lists (with staging equations
  `BlockPoolState.stepAppend_eq`, `BlockPoolState.stepPopBack_eq`).

## Main results

* `BlockPoolState.empty_balanced`: `empty M K maxSlabs` is `Balanced`.
* `BlockPoolState.StepInv.bktTickOne_spec`, `BlockPoolState.StepInv.runBktTicks_spec`,
  `BlockPoolState.StepInv.topCleanOne_debt_spec`, `BlockPoolState.StepInv.runTopCleanTicks_spec`:
  single-tick and multi-tick invariant (separating tick count from starting budget), debt,
  swap-bound, and lookup preservation contracts.
* `BlockPoolState.Balanced.rawPostAppend_spec`, `BlockPoolState.Balanced.prepPopBktBack_spec`,
  `BlockPoolState.Balanced.commitPopBktBack_spec`: staged append and pop-back boundary contracts.
* `BlockPoolState.Balanced.stepAppend_spec`: end-to-end append contract (appending to bucket `b`
  with `b < M` and `bktCount b < maxSlabs * K` followed by `16` bucket ticks restores `Balanced`,
  preserves `M`, `K`, and `maxSlabs`, emits at most `16` swaps `< nSide + 1`, and preserves all
  live lookups).
* `BlockPoolState.Balanced.stepPopBack_spec`: end-to-end pop-back contract (popping the back of
  bucket `b` with `b < M` and `0 < bktCount b` followed by `16` bucket ticks and `16` top-clean
  ticks restores `Balanced`, preserves `M`, `K`, and `maxSlabs`, emits at most `33` swaps
  `< nSide`, preserves all remaining lookups, and leaves the popped item at slot `nSide - 1`).

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

open scoped BigOperators

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Finset
open Cslib.ForMathlib.Function (update_update_apply_of_ne)

namespace BlockPoolState

/-- Per-bucket hysteresis invariant with `t ≤ 16` remaining rebalance ticks (`t = 0` at rest). -/
@[expose] def BktHyst (bp : BlockPoolState) (b t : ℕ) : Prop :=
  if bp.actCode b = 0 then
    (bp.r b < 5 * bp.K ∨ (t = 16 ∧ bp.r b = 5 * bp.K)) ∧
    (0 < bp.q b →
      7 * bp.K < 2 * bp.r b ∨
      (t = 16 ∧ 7 * bp.K ≤ 2 * (bp.r b + 1) ∧ 2 * bp.r b ≤ 7 * bp.K))
  else if bp.actCode b ≤ bp.K then
    80 * bp.K ≤ 16 * bp.r b + bp.actCur b + t ∧
    16 * bp.r b ≤ 80 * bp.K + bp.actCur b + t
  else
    71 * bp.K + bp.actCur b ≤ 16 * bp.r b + t ∧
    16 * bp.r b + bp.actCur b ≤ 73 * bp.K + t

private theorem BktHyst.active_lower_bound {bp : BlockPoolState} {b t : ℕ}
    (hh : bp.BktHyst b t) (ht : t ≤ 16) (hc : bp.actCode b ≠ 0) :
    4 * bp.K ≤ bp.r b := by
  grind [BktHyst, actCur]

private theorem BktHyst.promote_cur_lt_r {bp : BlockPoolState} {b t : ℕ}
    (hh : bp.BktHyst b t) (ht : t ≤ 16)
    (hc_ne : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ bp.K) :
    bp.actCode b - 1 < bp.r b := by
  have := hh.active_lower_bound ht hc_ne
  lia

/-- A nonempty bucket at rest has a final tail slot at or beyond the active cursor. -/
theorem BktHyst.pos_r_and_actCur_lt {bp : BlockPoolState} {b : ℕ} (hh : bp.BktHyst b 0)
    (hcnt : 0 < bp.bktCount b) :
    1 ≤ bp.r b ∧ bp.actCur b ≤ bp.r b - 1 := by
  grind [BktHyst, actCur, bktCount]

private theorem bktHyst_of_unchanged {bp bp' : BlockPoolState} {b t : ℕ}
    (hK : bp'.K = bp.K) (hq : bp'.q b = bp.q b) (hr : bp'.r b = bp.r b)
    (hac : bp'.actCode b = bp.actCode b) (hh : bp.BktHyst b t) :
    bp'.BktHyst b t := by
  have hcur : bp'.actCur b = bp.actCur b := actCur_of_eq hK hac
  unfold BktHyst at hh ⊢
  rwa [hK, hq, hr, hac, hcur]

private theorem sum_r_act_ge {bp : BlockPoolState}
    (hact_ge : ∀ b < bp.M, bp.actCode b ≠ 0 → 4 * bp.K ≤ bp.r b) :
    bp.actBucketCount * (4 * bp.K) ≤
      ∑ b ∈ (Finset.range bp.M).filter (fun b => bp.actCode b ≠ 0), bp.r b := by
  unfold actBucketCount
  rw [← Finset.sum_const_nat (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun b hb => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hb
    exact hact_ge b (mem_range.mp h1) h2

private theorem CoreValid.unresLen_ge_of_idle_bucket {bp : BlockPoolState} (hv : bp.CoreValid)
    {b m : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hr : m * bp.K ≤ bp.r b)
    (hact_ge : ∀ b' < bp.M, bp.actCode b' ≠ 0 → 4 * bp.K ≤ bp.r b') :
    m ≤ bp.unresLen := by
  have hrem_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hv.K_pos
  set S_act := (Finset.range bp.M).filter (fun b' => bp.actCode b' ≠ 0)
  have hb_not : b ∉ S_act := fun hm => (mem_filter.mp hm).2 hc0
  have hsub : insert b S_act ⊆ Finset.range bp.M := fun x hx =>
    (mem_insert.mp hx).elim (fun h => h ▸ mem_range.mpr hb) (fun h => (mem_filter.mp h).1)
  have hsum_ge : m * bp.K + bp.actBucketCount * (4 * bp.K) ≤ ∑ x ∈ Finset.range bp.M, bp.r x :=
    (Nat.add_le_add hr (sum_r_act_ge hact_ge)).trans
      ((Finset.sum_insert hb_not).symm.le.trans (Finset.sum_le_sum_of_subset hsub))
  rw [hv.sum_r_eq_tail_supply] at hsum_ge
  stride_omega [Nat.add_mul bp.unresLen bp.actBucketCount bp.K,
    Nat.mul_left_comm bp.actBucketCount 4 bp.K]

private theorem CoreValid.unresLen_ge_five_of_promote {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hr5 : 5 * bp.K ≤ bp.r b)
    (hact : ∀ b' < bp.M, bp.actCode b' ≠ 0 → ∃ t' ≤ 16, bp.BktHyst b' t') :
    5 ≤ bp.unresLen :=
  hv.unresLen_ge_of_idle_bucket hb hc0 hr5 fun b' hb' hne => by
    obtain ⟨t', ht', hh'⟩ := hact b' hb' hne
    exact hh'.active_lower_bound ht' hne

private theorem CoreValid.unresLen_ge_three_of_slab {bp : BlockPoolState} (hv : bp.CoreValid)
    {P : ℕ} (hP : P < bp.bFull) (htag1 : bp.blkTag P = 1)
    (hhyst : ∀ b' < bp.M, bp.BktHyst b' 0) :
    3 ≤ bp.unresLen := by
  have hrem_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hv.K_pos
  obtain ⟨hb₀, hvp₀, _⟩ := hv.slab_bwd P hP htag1
  set b₀ := bp.blkMeta1 P
  have hq₀ : 0 < bp.q b₀ := Nat.zero_lt_of_lt hvp₀
  have hact_ge : ∀ b' < bp.M, bp.actCode b' ≠ 0 → 4 * bp.K ≤ bp.r b' := fun b' hb' hne =>
    (hhyst b' hb').active_lower_bound (Nat.zero_le 16) hne
  by_cases hc₀ : bp.actCode b₀ = 0
  · have hh₀ := hhyst b₀ hb₀
    unfold BktHyst at hh₀
    rw [ite_eq_left hc₀] at hh₀
    have hge := hh₀.2 hq₀
    exact hv.unresLen_ge_of_idle_bucket hb₀ hc₀ (by omega) hact_ge
  · have hpos_act : 1 ≤ bp.actBucketCount :=
      Finset.card_pos.mpr ⟨b₀, mem_filter.mpr ⟨mem_range.mpr hb₀, hc₀⟩⟩
    have hsum_ge : bp.actBucketCount * (4 * bp.K) ≤ ∑ x ∈ Finset.range bp.M, bp.r x :=
      (sum_r_act_ge hact_ge).trans (Finset.sum_le_sum_of_subset (filter_subset _ _))
    rw [hv.sum_r_eq_tail_supply, Nat.add_mul, Nat.mul_left_comm] at hsum_ge
    have h1 := Nat.le_mul_of_pos_left bp.K hpos_act
    exact Nat.lt_of_mul_lt_mul_right (show 2 * bp.K < bp.unresLen * bp.K by omega)

/-- Per-block evacuation work measure for an arbitrary physical block `P` (bounded by `2 * K`
under `CoreValid` when `P < bFull`, vanishing iff `blkTag P = 0`). -/
@[expose] def blkWork (bp : BlockPoolState) (P : ℕ) : ℕ :=
  if bp.blkTag P = 0 then 0
  else if bp.blkTag P = 1 then bp.K
  else
    let b := bp.blkMeta1 P
    if bp.K < bp.actCode b then bp.actCur b
    else (bp.K - bp.actCur b) + bp.K

private theorem blkWork_eq_of_unchanged {bp bp' : BlockPoolState} {Q : ℕ}
    (hK : bp'.K = bp.K) (htag : bp'.blkTag Q = bp.blkTag Q)
    (h2 : bp.blkTag Q ≠ 0 → bp.blkTag Q ≠ 1 →
      bp'.blkMeta1 Q = bp.blkMeta1 Q ∧
      bp'.actCode (bp.blkMeta1 Q) = bp.actCode (bp.blkMeta1 Q)) :
    bp'.blkWork Q = bp.blkWork Q := by
  rw [blkWork, blkWork, hK, htag]
  by_cases ht0 : bp.blkTag Q = 0
  · simp only [ht0, ↓reduceIte]
  by_cases ht1 : bp.blkTag Q = 1
  · simp only [ht1, ↓reduceIte]
  obtain ⟨hm, ha⟩ := h2 ht0 ht1
  simp only [hm, ha, actCur_of_eq hK ha]

private theorem CoreValid.blkWork_le_two_K {bp : BlockPoolState} (hv : bp.CoreValid) {P : ℕ}
    (hP : P < bp.bFull) : bp.blkWork P ≤ 2 * bp.K := by
  have := hv.blkTag_lt P hP
  have hcur (ht : bp.blkTag P = 2) :=
    actCur_le_K (hv.bkt_bounds _ (hv.act_bwd P hP ht).1).2.2.2.1
  grind [blkWork]

private theorem CoreValid.blkWork_eq_zero_iff {bp : BlockPoolState} (hv : bp.CoreValid) {P : ℕ} :
    bp.blkWork P = 0 ↔ bp.blkTag P = 0 := by
  have := hv.K_pos
  grind [blkWork, actCur]

/-- Top-boundary Lyapunov debt measuring remaining `topCleanOne` steps needed to clear
`P = bFull - 2` under the resting hysteresis invariant (bounded by `3 * K` under `CoreValid`). -/
@[expose] def topDebt (bp : BlockPoolState) : ℕ :=
  if bp.bFull < 2 then 0
  else
    let P := bp.bFull - 2
    if bp.topSwapAct = 0 then
      bp.blkWork P
    else if bp.topSwapSrc = P then
      bp.K - bp.topSwapCur
    else if bp.topSwapDst = P then
      (bp.K - bp.topSwapCur) + bp.blkWork bp.topSwapSrc
    else if bp.blkTag P = 0 then
      0
    else
      (bp.K - bp.topSwapCur) + bp.blkWork P

private theorem CoreValid.topDebt_le_three_K {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.topDebt ≤ 3 * bp.K := by
  have := hv.topSwap_act_le
  have hsrc (ha : bp.topSwapAct = 1) := hv.blkWork_le_two_K (hv.topSwap_valid ha).2.1
  have hp (h : 2 ≤ bp.bFull) := hv.blkWork_le_two_K (P := bp.bFull - 2) (by lia)
  grind [topDebt]

private theorem CoreValid.topDebt_eq_zero_iff {bp : BlockPoolState} (hv : bp.CoreValid) :
    bp.topDebt = 0 ↔
    (2 ≤ bp.bFull →
      bp.blkTag (bp.bFull - 2) = 0 ∧
      (bp.topSwapAct = 1 → bp.topSwapSrc ≠ bp.bFull - 2 ∧ bp.topSwapDst ≠ bp.bFull - 2)) := by
  have := hv.topSwap_act_le
  have hcur (ha : bp.topSwapAct = 1) := (hv.topSwap_valid ha).1
  have := hv.blkWork_eq_zero_iff (P := bp.bFull - 2)
  grind [topDebt]

/-- Full resting invariant of the deamortized `M`-bucket `BlockPoolState`. -/
structure Balanced (bp : BlockPoolState) : Prop where
  /-- Underlying `CoreValid` bijection and allocator invariant. -/
  core : bp.CoreValid
  /-- Every bucket stays within the configured `maxSlabs * K` capacity cap. -/
  bktCount_le : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K
  /-- Every bucket satisfies resting hysteresis (`t = 0`). -/
  hyst : ∀ b < bp.M, bp.BktHyst b 0
  /-- Every live full non-unreserved block (`P < bFull`) satisfies `P + 2 ≤ bFull`, excluding the
  top full block `bFull - 1` without constraining dormant tags at `P > bFull`. -/
  low_blk : ∀ P < bp.bFull, bp.blkTag P ≠ 0 → P + 2 ≤ bp.bFull
  /-- Any active top-boundary swap source and destination satisfy `P + 2 ≤ bFull`, excluding the
  top full block `bFull - 1` (and indices `≥ bFull`). -/
  low_swap : bp.topSwapAct = 1 →
    bp.topSwapSrc + 2 ≤ bp.bFull ∧ bp.topSwapDst + 2 ≤ bp.bFull
  /-- Top-boundary Lyapunov debt is covered by `16 * rem` remaining decrements. -/
  debt_le : bp.topDebt ≤ 16 * bp.rem

/-- The empty `BlockPoolState` is `Balanced` whenever `1 ≤ M` and `64 ≤ K`. -/
theorem empty_balanced {M K maxSlabs : ℕ} (hM : 1 ≤ M) (hK : 64 ≤ K) :
    (empty M K maxSlabs).Balanced where
  core := empty_coreValid hM hK
  bktCount_le := fun _ _ => by simp [bktCount, empty]
  hyst := fun _ _ => by
    unfold BktHyst
    simp [empty]
    omega
  low_blk := fun _ _ h => absurd rfl h
  low_swap := fun h => by simp [empty] at h
  debt_le := by simp [topDebt, empty, bFull]

/-- Under `CoreValid`, if `bktCount b ≤ maxSlabs * K` and `b` has either a large tail or
ready-for-promotion active block, `q b < maxSlabs`. -/
theorem CoreValid.prom_q_lt_of_bktCount_le {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hle : bp.bktCount b ≤ bp.maxSlabs * bp.K)
    (h_or : 5 * bp.K ≤ bp.r b ∨ bp.actCode b = bp.K) :
    bp.q b < bp.maxSlabs := by
  obtain ⟨_, _, _, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  have hr1 : 1 ≤ bp.r b := by
    have := hv.K_ge
    grind [actCur]
  unfold bktCount at hle
  clear * - hle hr1
  stride_omega

/-- Mid-operation step invariant allowing bucket `bTick` up to `t ≤ 16` remaining rebalance ticks
while every other bucket satisfies resting hysteresis (`t = 0`). -/
structure StepInv (bp : BlockPoolState) (bTick t : ℕ) : Prop where
  /-- Underlying `CoreValid` bijection and allocator invariant. -/
  core : bp.CoreValid
  /-- Every bucket stays within the configured `maxSlabs * K` capacity cap. -/
  bktCount_le : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K
  /-- Remaining tick budget for bucket `bTick` is at most `16`. -/
  t_le : t ≤ 16
  /-- Bucket `bTick` satisfies hysteresis with `t` remaining ticks. -/
  hyst_tick : bTick < bp.M → bp.BktHyst bTick t
  /-- Every bucket other than `bTick` satisfies resting hysteresis (`t = 0`). -/
  hyst_other : ∀ b < bp.M, b ≠ bTick → bp.BktHyst b 0
  /-- Every live full non-unreserved block (`P < bFull`) satisfies `P + 2 ≤ bFull`. -/
  low_blk : ∀ P < bp.bFull, bp.blkTag P ≠ 0 → P + 2 ≤ bp.bFull
  /-- Any active top-boundary swap source and destination satisfy `P + 2 ≤ bFull`. -/
  low_swap : bp.topSwapAct = 1 →
    bp.topSwapSrc + 2 ≤ bp.bFull ∧ bp.topSwapDst + 2 ≤ bp.bFull

/-- Single per-bucket rebalance tick: start an eligible promote/demote job if idle, then advance
bucket `b` by one step (emitting at most `1` physical swap). -/
@[expose] def bktTickOne (bp : BlockPoolState) (b : ℕ) : BlockPoolState × Option PhysSwap :=
  (bp.maybeStartBktJob b).actStepOne b

private theorem StepInv.of_preserved {bp bp' : BlockPoolState} {b t t' : ℕ}
    (hsi : bp.StepInv b t) (hcv' : bp'.CoreValid)
    (hbc : ∀ b', bp'.bktCount b' = bp.bktCount b')
    (ht' : t' ≤ 16) (hh_b : b < bp'.M → bp'.BktHyst b t')
    (hh_oth : ∀ b' < bp.M, b' ≠ b → bp'.BktHyst b' 0)
    (hlow_b : ∀ P < bp.bFull, bp'.blkTag P ≠ 0 → P + 2 ≤ bp.bFull)
    (hM : bp'.M = bp.M := by rfl) (hK : bp'.K = bp.K := by rfl)
    (hms : bp'.maxSlabs = bp.maxSlabs := by rfl) (hBf : bp'.bFull = bp.bFull := by rfl)
    (htsa : bp'.topSwapAct = bp.topSwapAct := by rfl)
    (htss : bp'.topSwapSrc = bp.topSwapSrc := by rfl)
    (htsd : bp'.topSwapDst = bp.topSwapDst := by rfl)
    (hlow_sw : bp'.topSwapAct = 1 →
      bp'.topSwapSrc + 2 ≤ bp'.bFull ∧ bp'.topSwapDst + 2 ≤ bp'.bFull := fun ha => by
      rw [hBf, htss, htsd]
      exact hsi.low_swap (htsa ▸ ha)) :
    bp'.StepInv b t' :=
  { core := hcv', t_le := ht', hyst_tick := hh_b
    bktCount_le := fun b' hb' => by
      rw [hbc b', hms, hK]
      exact hsi.bktCount_le b' (hM ▸ hb')
    hyst_other := fun b' hb' hne => hh_oth b' (hM ▸ hb') hne
    low_blk := fun P hP htag => hBf.symm ▸ hlow_b P (hBf ▸ hP) htag
    low_swap := hlow_sw }

private theorem blkWork_eq_of_act_other {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {b P : ℕ} (hP : P < bp.bFull) (hp : P ≠ bp.actBlk b) (hK : bp'.K = bp.K)
    (htag : bp'.blkTag P = bp.blkTag P) (hm1 : bp'.blkMeta1 P = bp.blkMeta1 P)
    (hac : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b') :
    bp'.blkWork P = bp.blkWork P :=
  blkWork_eq_of_unchanged hK htag fun ht0 ht1 => by
    have ht2 : bp.blkTag P = 2 := by
      have := hv.blkTag_lt P hP
      omega
    have hbe : bp.blkMeta1 P ≠ b :=
      fun he => hp ((hv.act_bwd P hP ht2).2.2.symm.trans (by rw [he]))
    exact ⟨hm1, hac _ hbe⟩

private theorem actStepOne_promote_fst {bp : BlockPoolState} {b : ℕ}
    (hc_ne : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ bp.K)
    (hcur_lt_r : bp.actCode b - 1 < bp.r b) :
    let bp₁ := (bp.swapTailCoords
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))).1
    (bp.actStepOne b).1 =
      if (bp.actCode b - 1) + 1 < bp.K then promoteMidState bp₁ b
      else promoteCommitState bp₁ b := by
  unfold actStepOne
  rw [ite_eq_right hc_ne, ite_eq_left hcK]
  dsimp only
  rw [ite_eq_right (not_le_of_gt hcur_lt_r)]
  split_ifs <;> rfl

private theorem blkWork_sub_one_at_act {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hK : bp'.K = bp.K)
    (hat : bp'.blkWork (bp.actBlk b) = bp.blkWork (bp.actBlk b) - 1)
    (ht_other : ∀ P < bp.bFull, P ≠ bp.actBlk b → bp'.blkTag P = bp.blkTag P)
    (hm1_other : ∀ P < bp.bFull, P ≠ bp.actBlk b → bp'.blkMeta1 P = bp.blkMeta1 P)
    (hac_other : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b') :
    ∀ P < bp.bFull,
      bp'.blkWork P = if P = bp.actBlk b then bp.blkWork P - 1 else bp.blkWork P :=
  fun P hP => if hp : P = bp.actBlk b then by
      subst hp
      rw [ite_eq_left rfl, hat]
    else by
      rw [ite_eq_right hp]
      exact blkWork_eq_of_act_other hv hP hp hK (ht_other P hP hp) (hm1_other P hP hp) hac_other

private theorem actStepOne_phase_cases {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_ne : bp.actCode b ≠ 0)
    (hcur_lt_r : bp.actCode b ≤ bp.K → bp.actCode b - 1 < bp.r b) :
    let bp' := (bp.actStepOne b).1
    (bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧ bp'.bFull = bp.bFull ∧
      bp'.topSwapAct = bp.topSwapAct ∧ bp'.topSwapSrc = bp.topSwapSrc ∧
      bp'.topSwapDst = bp.topSwapDst ∧ bp'.topSwapCur = bp.topSwapCur) ∧
    (∀ b' ≠ b, bp'.q b' = bp.q b' ∧ bp'.r b' = bp.r b' ∧ bp'.actCode b' = bp.actCode b') ∧
    (∀ P ≠ bp.actBlk b, bp'.blkTag P = bp.blkTag P ∧ bp'.blkMeta1 P = bp.blkMeta1 P) ∧
    ((bp.actCode b < bp.K ∧ bp'.r b = bp.r b ∧ bp'.actCode b = bp.actCode b + 1 ∧
        bp'.actCur b = bp.actCur b + 1 ∧
        bp'.blkTag (bp.actBlk b) = 2 ∧ bp'.blkMeta1 (bp.actBlk b) = b) ∨
      (bp.actCode b = bp.K ∧ bp'.r b = bp.r b - bp.K ∧ bp'.actCode b = 0 ∧
        bp'.blkTag (bp.actBlk b) = 1) ∨
      (bp.K + 1 < bp.actCode b ∧ bp'.r b = bp.r b ∧ bp'.actCode b = bp.actCode b - 1 ∧
        bp'.actCur b = bp.actCur b - 1 ∧
        bp'.blkTag (bp.actBlk b) = 2 ∧ bp'.blkMeta1 (bp.actBlk b) = b) ∨
      (bp.actCode b = bp.K + 1 ∧ bp'.r b = bp.r b ∧ bp'.actCode b = 0 ∧
        bp'.blkTag (bp.actBlk b) = 0)) := by
  have hK := hv.K_pos
  obtain ⟨_, hP_tag2, hP_m1⟩ := hv.act_fwd b hb hc_ne
  by_cases hcK : bp.actCode b ≤ bp.K
  · dsimp only
    rw [actStepOne_promote_fst hc_ne hcK (hcur_lt_r hcK)]
    set bp₁ := (bp.swapTailCoords
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))).1
    have huf := bp.swapTailCoords_unchanged
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))
    have hBf₁ : bp₁.bFull = bp.bFull := by simp only [bFull, bp₁, huf.nSide, huf.K]
    by_cases hmid : (bp.actCode b - 1) + 1 < bp.K
    · rw [ite_eq_left hmid]
      have hac'_val : (promoteMidState bp₁ b).actCode b = bp.actCode b + 1 :=
        (Function.update_self ..).trans (by rw [huf.actCode])
      have hK' : (promoteMidState bp₁ b).K = bp.K := huf.K
      exact ⟨⟨huf.M, huf.K, huf.maxSlabs, hBf₁, huf.topSwapAct, huf.topSwapSrc, huf.topSwapDst,
          huf.topSwapCur⟩,
        fun _ h => ⟨congrFun huf.q _, congrFun huf.r _,
          (Function.update_of_ne h ..).trans (congrFun huf.actCode _)⟩,
        fun _ _ => ⟨congrFun huf.blkTag _, congrFun huf.blkMeta1 _⟩,
        Or.inl ⟨by omega, congrFun huf.r b, hac'_val, by grind [actCur],
          (congrFun huf.blkTag _).trans hP_tag2, (congrFun huf.blkMeta1 _).trans hP_m1⟩⟩
    · rw [ite_eq_right hmid]
      have hbt' : (promoteCommitState bp₁ b).blkTag =
          Function.update bp.blkTag (bp.actBlk b) 1 := by
        dsimp only [promoteCommitState, freeTb]
        rw [huf.blkTag, huf.actBlk]
      exact ⟨⟨huf.M, huf.K, huf.maxSlabs, hBf₁, huf.topSwapAct, huf.topSwapSrc, huf.topSwapDst,
          huf.topSwapCur⟩,
        fun _ h => ⟨(Function.update_of_ne h ..).trans (congrFun huf.q _),
          (Function.update_of_ne h ..).trans (congrFun huf.r _),
          (Function.update_of_ne h ..).trans (congrFun huf.actCode _)⟩,
        fun _ hp => ⟨by rw [hbt', Function.update_of_ne hp], congrFun huf.blkMeta1 _⟩,
        Or.inr (Or.inl ⟨by omega,
          (Function.update_self ..).trans (congrArg₂ (· - ·) (congrFun huf.r b) huf.K),
          Function.update_self .., by rw [hbt', Function.update_self]⟩)⟩
  · unfold actStepOne
    rw [ite_eq_right hc_ne, ite_eq_right hcK]
    dsimp only
    split_ifs with hgt1
    · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ h => ⟨rfl, rfl, Function.update_of_ne h ..⟩, fun _ _ => ⟨rfl, rfl⟩,
        Or.inr (Or.inr (Or.inl ⟨by omega, rfl, Function.update_self .., ?_, hP_tag2, hP_m1⟩))⟩
      simp only [actCur, demoteStepBase, bindTailSlot, Function.update_self]
      split_ifs <;> omega
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ h => ⟨rfl, rfl, Function.update_of_ne h ..⟩,
        fun _ hp => ⟨Function.update_of_ne hp .., Function.update_of_ne hp ..⟩,
        Or.inr (Or.inr (Or.inr ⟨by omega, rfl, Function.update_self .., Function.update_self ..⟩))⟩

private theorem actStepOne_blkWork_and_hyst {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_ne : bp.actCode b ≠ 0)
    (hcur_lt_r : bp.actCode b ≤ bp.K → bp.actCode b - 1 < bp.r b) :
    let bp' := (bp.actStepOne b).1
    (∀ P < bp.bFull,
      bp'.blkWork P = if P = bp.actBlk b then bp.blkWork P - 1 else bp.blkWork P) ∧
    (∀ P, bp'.blkTag P ≠ 0 → bp.blkTag P ≠ 0) ∧
    bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧ bp'.bFull = bp.bFull ∧
    bp'.topSwapAct = bp.topSwapAct ∧ bp'.topSwapSrc = bp.topSwapSrc ∧
    bp'.topSwapDst = bp.topSwapDst ∧ bp'.topSwapCur = bp.topSwapCur ∧
    (∀ b' ≠ b, ∀ t', bp.BktHyst b' t' → bp'.BktHyst b' t') := by
  have hK := hv.K_pos
  obtain ⟨_, hP_tag2, hP_m1⟩ := hv.act_fwd b hb hc_ne
  obtain ⟨⟨hM', hK', hms', hBf', htsa', htss', htsd', htsc'⟩, hoth, hblk_ne, hcases⟩ :=
    actStepOne_phase_cases hv hb hc_ne hcur_lt_r
  have hbw_act : (bp.actStepOne b).1.blkWork (bp.actBlk b) = bp.blkWork (bp.actBlk b) - 1 := by
    grind [blkWork, actCur]
  exact ⟨blkWork_sub_one_at_act hv hK' hbw_act (fun P _ hp => (hblk_ne P hp).1)
      (fun P _ hp => (hblk_ne P hp).2) (fun b' hne => (hoth b' hne).2.2),
    fun P h => if hp : P = bp.actBlk b then by
        rw [hp, hP_tag2]
        decide
      else by rwa [(hblk_ne P hp).1] at h,
    hM', hK', hms', hBf', htsa', htss', htsd', htsc', fun b' hne t' hh =>
      bktHyst_of_unchanged hK' (hoth b' hne).1 (hoth b' hne).2.1 (hoth b' hne).2.2 hh⟩

private theorem CoreValid.topDebt_le_of_blkWork_le {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    (htag0 : 2 ≤ bp.bFull → bp'.blkTag (bp.bFull - 2) ≠ 0 → bp.blkTag (bp.bFull - 2) ≠ 0)
    (hbw : ∀ P < bp.bFull,
      (2 ≤ bp.bFull ∧ P = bp.bFull - 2 ∨ bp.topSwapAct ≠ 0 ∧ P = bp.topSwapSrc) →
      bp'.blkWork P ≤ bp.blkWork P)
    (hBf : bp'.bFull = bp.bFull := by rfl) (hK : bp'.K = bp.K := by rfl)
    (htsa : bp'.topSwapAct = bp.topSwapAct := by rfl)
    (htss : bp'.topSwapSrc = bp.topSwapSrc := by rfl)
    (htsd : bp'.topSwapDst = bp.topSwapDst := by rfl)
    (htsc : bp'.topSwapCur = bp.topSwapCur := by rfl) :
    bp'.topDebt ≤ bp.topDebt := by
  have := hv.topSwap_act_le
  have hsrc (ha : bp.topSwapAct = 1) :=
    hbw _ (hv.topSwap_valid ha).2.1 (Or.inr ⟨by lia, rfl⟩)
  have hp (h : 2 ≤ bp.bFull) :=
    hbw (bp.bFull - 2) (by lia) (Or.inl ⟨h, rfl⟩)
  clear hbw
  grind only [topDebt]

private theorem actStepOne_bktHyst {bp : BlockPoolState} (hv : bp.CoreValid)
    {b t : ℕ} (hb : b < bp.M) (hc_ne : bp.actCode b ≠ 0)
    (ht : t ≤ 16) (hh : bp.BktHyst b t) :
    (bp.actStepOne b).1.BktHyst b (t - 1) := by
  obtain ⟨⟨_, hK', _, _, _, _, _, _⟩, _, _, hcases⟩ :=
    actStepOne_phase_cases hv hb hc_ne (hh.promote_cur_lt_r ht hc_ne)
  have := hv.K_ge
  grind [BktHyst, actCur]

private theorem blkWork_eq_of_retag_idle {bp bp_m : BlockPoolState} (hv : bp.CoreValid)
    {b Q : ℕ} (hQ : Q < bp.bFull) (hc0 : bp.actCode b = 0)
    (hK : bp_m.K = bp.K) (hbt : bp_m.blkTag Q = bp.blkTag Q)
    (hm1 : bp.blkTag Q = 2 → bp_m.blkMeta1 Q = bp.blkMeta1 Q)
    (hac : ∀ b' ≠ b, bp_m.actCode b' = bp.actCode b') :
    bp_m.blkWork Q = bp.blkWork Q :=
  blkWork_eq_of_unchanged hK hbt fun ht0 ht1 => by
    have ht2 : bp.blkTag Q = 2 := by
      have := hv.blkTag_lt Q hQ
      omega
    have hbe : bp.blkMeta1 Q ≠ b := fun he => (hv.act_bwd Q hQ ht2).2.1 (he ▸ hc0)
    exact ⟨hm1 ht2, hac _ hbe⟩

private theorem StepInv.promote_guard_of_r5 {bp : BlockPoolState} {b t : ℕ}
    (hsi : bp.StepInv b t) (hb : b < bp.M) (hc0 : bp.actCode b = 0)
    (hr5 : 5 * bp.K ≤ bp.r b) :
    5 * bp.K ≤ bp.r b ∧ bp.q b < bp.maxSlabs ∧ 5 ≤ bp.unresLen :=
  ⟨hr5, hsi.core.prom_q_lt_of_bktCount_le hb (hsi.bktCount_le b hb) (Or.inl hr5),
    hsi.core.unresLen_ge_five_of_promote hb hc0 hr5 fun b' hb' hne =>
      ⟨0, Nat.zero_le 16, hsi.hyst_other b' hb' (fun he => hne (he ▸ hc0))⟩⟩

private theorem StepInv.maybeStartBktJob_step {bp : BlockPoolState} {b t : ℕ}
    (hsi : bp.StepInv b t) (hb : b < bp.M) :
    let bp_m := bp.maybeStartBktJob b
    bp_m.StepInv b t ∧ bp_m.M = bp.M ∧ bp_m.K = bp.K ∧ bp_m.maxSlabs = bp.maxSlabs ∧
    bp_m.nSide = bp.nSide ∧ (∀ b', bp_m.bktCount b' = bp.bktCount b') ∧
    bp_m.topDebt ≤ bp.topDebt ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp_m.toPhys b' loc' = bp.toPhys b' loc') := by
  have hv := hsi.core
  have hK64 := hv.K_ge
  obtain ⟨hcv_m, hn_m, hbc_m, htp_m⟩ := hv.maybeStartBktJob_spec hb
  dsimp only
  unfold maybeStartBktJob at hcv_m hn_m hbc_m htp_m ⊢
  split_ifs at hcv_m hn_m hbc_m htp_m ⊢ with hc hp hdem
  · exact ⟨hsi, rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ _ _ => rfl⟩
  · push Not at hc
    have hh_b := hsi.hyst_tick hb
    have hpf := hv.maybeStartPromote_frame hc hp.2.2
    have ha3 := hpf.blk_add_three_le
    set P₀ := bp.unresStack bp.findPromoteIdx
    set s := maybeStartPromoteState bp b
    have hcb : s.actCode b = 1 := Function.update_self ..
    have hKb : s.K = bp.K := rfl
    have hrb : s.r b = bp.r b := rfl
    refine ⟨hsi.of_preserved hcv_m hbc_m hsi.t_le
        (fun _ => by grind [BktHyst, actCur])
        (fun b' hb' hne => bktHyst_of_unchanged (bp := bp) rfl rfl rfl
          (Function.update_of_ne hne ..) (hsi.hyst_other b' hb' hne))
        (fun P hP ht =>
          if e : P = P₀ then by omega else hsi.low_blk P hP (by rwa [hpf.blkTag_ne P e] at ht)),
      rfl, rfl, rfl, hn_m, hbc_m, hv.topDebt_le_of_blkWork_le
        (fun _ h => by rwa [hpf.blkTag_ne _ (by omega)] at h) (fun Q hQ c =>
          (blkWork_eq_of_retag_idle (bp_m := s) hv hQ hc rfl
            (hpf.blkTag_ne Q (c.elim (fun h => by omega)
              fun ⟨h, e⟩ => e ▸ (hpf.avoids_topSwap.resolve_left h).2.symm))
            (fun ht => hpf.blkMeta1_ne_zero Q (ht ▸ by decide))
            fun _ e => Function.update_of_ne e ..).le),
      htp_m⟩
  · push Not at hc
    have hh_b := hsi.hyst_tick hb
    set P₀ := bp.slabOf b (bp.q b - 1)
    have ht1 := (hv.slab_fwd b hb (bp.q b - 1) (by omega)).2.1
    have hf := bp.allocTbFor_unchanged P₀
    set s := maybeStartDemoteState bp b
    have hK_m : s.K = bp.K := hf.K
    have hBf_m : s.bFull = bp.bFull := congrArg₂ Nat.div hn_m hf.K
    have hcb : s.actCode b = 2 * bp.K := Function.update_self ..
    have hrb : s.r b = bp.r b + bp.K := Function.update_self ..
    have hti : ∀ P, s.blkTag P ≠ 0 → bp.blkTag P ≠ 0 := fun P h =>
      if hp : P = P₀ then hp ▸ ht1 ▸ by decide
      else by
        rwa [show s.blkTag P = bp.blkTag P from
          (Function.update_of_ne hp ..).trans (congrFun hf.blkTag P)] at h
    refine ⟨hsi.of_preserved hcv_m hbc_m hsi.t_le
        (fun _ => by grind [BktHyst, actCur])
        (fun b' hb' hne => bktHyst_of_unchanged hK_m
          ((Function.update_of_ne hne ..).trans (congrFun hf.q b'))
          ((Function.update_of_ne hne ..).trans (congrFun hf.r b'))
          ((Function.update_of_ne hne ..).trans (congrFun hf.actCode b'))
          (hsi.hyst_other b' hb' hne))
        (fun P hP htag => hsi.low_blk P hP (hti P htag))
        hf.M hK_m hf.maxSlabs hBf_m hf.topSwapAct hf.topSwapSrc hf.topSwapDst,
      hf.M, hK_m, hf.maxSlabs, hn_m, hbc_m,
      hv.topDebt_le_of_blkWork_le (fun _ => hti _) (fun Q hQ _ =>
        (if hp : Q = P₀ then by
          subst hp
          have hts : s.blkTag P₀ = 2 := Function.update_self ..
          have hms : s.blkMeta1 P₀ = b := Function.update_self ..
          grind [blkWork, actCur]
        else blkWork_eq_of_retag_idle hv hQ hc hK_m
          ((Function.update_of_ne hp ..).trans (congrFun hf.blkTag Q))
          (fun _ => (Function.update_of_ne hp ..).trans (congrFun hf.blkMeta1 Q))
          fun _ hne => (Function.update_of_ne hne ..).trans (congrFun hf.actCode _)).le)
        hBf_m hK_m hf.topSwapAct hf.topSwapSrc hf.topSwapDst hf.topSwapCur, htp_m⟩
  · exact ⟨hsi, rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ _ _ => rfl⟩

private theorem StepInv.bktHyst_sub_of_idle {bp : BlockPoolState} {b t : ℕ}
    (hsi : bp.StepInv b t) (hb : b < bp.M) (hc0_m : (bp.maybeStartBktJob b).actCode b = 0) :
    (bp.maybeStartBktJob b).BktHyst b (t - 1) := by
  have := hsi.core.K_pos
  unfold maybeStartBktJob at hc0_m ⊢
  split_ifs at hc0_m ⊢ with hact hp hd
  · contradiction
  · rw [show (bp.maybeStartPromoteState b).actCode b = 1 from Function.update_self ..] at hc0_m
    contradiction
  · rw [show (bp.maybeStartDemoteState b).actCode b = 2 * bp.K from
      Function.update_self ..] at hc0_m
    lia
  · rw [BktHyst, ite_eq_left hc0_m]
    exact ⟨Or.inl (lt_of_not_ge fun hr => hp (hsi.promote_guard_of_r5 hb hc0_m hr)),
      fun hq => Or.inl (lt_of_not_ge fun h => hd ⟨hq, h⟩)⟩

/-- `bktTickOne` decrements bucket `b`'s tick budget by `1`, preserves `StepInv`, `M`, `K`,
`maxSlabs`, `nSide`, `bktCount`, never increases `topDebt`, emits at most `1` swap `< nSide`, and
preserves all live lookups across `applySwaps osw.toList`. -/
theorem StepInv.bktTickOne_spec {bp : BlockPoolState} {b t : ℕ}
    (hsi : bp.StepInv b t) (hb : b < bp.M) :
    let (bp', osw) := bp.bktTickOne b
    bp'.StepInv b (t - 1) ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt ≤ bp.topDebt ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  obtain ⟨hsi_m, hM_m, hK_m, hms_m, hn_m, hbc_m, hdebt_m, htp_m⟩ := hsi.maybeStartBktJob_step hb
  set bp_m := bp.maybeStartBktJob b
  have hv_m := hsi_m.core
  have hb_m : b < bp_m.M := hM_m.symm ▸ hb
  have hact_spec := hv_m.actStepOne_spec hb_m fun hcK =>
    hv_m.prom_q_lt_of_bktCount_le hb_m (hsi_m.bktCount_le b hb_m) (Or.inr hcK)
  rcases hstep : bp_m.actStepOne b with ⟨bp', osw⟩
  rw [hstep] at hact_spec
  obtain ⟨hcv', hn', hbc', hsw', harr'⟩ := hact_spec
  have hbp'_fst : bp' = (bp_m.actStepOne b).1 := by rw [hstep]
  have ht'_le : t - 1 ≤ 16 := (Nat.sub_le t 1).trans hsi_m.t_le
  rw [show bp.bktTickOne b = (bp', osw) from hstep]
  by_cases hc0_m : bp_m.actCode b = 0
  · unfold actStepOne at hstep
    rw [ite_eq_left hc0_m] at hstep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstep
    exact ⟨{ hsi_m with t_le := ht'_le, hyst_tick := fun _ => hsi.bktHyst_sub_of_idle hb hc0_m },
      hM_m, hK_m, hms_m, hn_m, hbc_m, hdebt_m, fun _ h => by simp at h,
      fun arr b' loc' hb' hloc' => congrArg arr (htp_m b' hb' loc' hloc')⟩
  · have hh_m := hsi_m.hyst_tick hb_m
    obtain ⟨hbw_step, htag_imp, hM', hK', hms', hBf', htsa', htss', htsd', htsc', hh_oth⟩ :=
      actStepOne_blkWork_and_hyst hv_m hb_m hc0_m (hh_m.promote_cur_lt_r hsi_m.t_le hc0_m)
    rw [← hbp'_fst] at hbw_step htag_imp hM' hK' hms' hBf' htsa' htss' htsd' htsc' hh_oth
    have hdebt' := hv_m.topDebt_le_of_blkWork_le (fun _ => htag_imp _)
      (fun P hP _ => by rw [hbw_step P hP]; split_ifs <;> omega)
      hBf' hK' htsa' htss' htsd' htsc'
    exact ⟨hsi_m.of_preserved hcv' hbc' ht'_le
        (fun _ => hbp'_fst ▸ actStepOne_bktHyst hv_m hb_m hc0_m hsi_m.t_le hh_m)
        (fun b' hb' hne => hh_oth b' hne 0 (hsi_m.hyst_other b' hb' hne))
        (fun P hP htag => hsi_m.low_blk P hP (htag_imp P htag))
        hM' hK' hms' hBf' htsa' htss' htsd',
      hM'.trans hM_m, hK'.trans hK_m, hms'.trans hms_m, hn'.trans hn_m,
      fun b' => (hbc' b').trans (hbc_m b'), hdebt'.trans hdebt_m,
      fun sw hsw => hn_m ▸ hsw' sw hsw, fun arr b' loc' hb' hloc' =>
        (harr' arr b' loc' (hM_m.symm ▸ hb') ((hbc_m b').symm ▸ hloc')).trans
          (congrArg arr (htp_m b' hb' loc' hloc'))⟩

private theorem iterSwaps_pool_spec.{u}
    {step : BlockPoolState → BlockPoolState × Option PhysSwap}
    {Inv : BlockPoolState → ℕ → Prop} (nextIdx : ℕ → ℕ)
    (hstep : ∀ {s k}, Inv s k →
      let (s₁, osw) := step s
      Inv s₁ (nextIdx k) ∧ s₁.M = s.M ∧ s₁.K = s.K ∧ s₁.maxSlabs = s.maxSlabs ∧
      s₁.nSide = s.nSide ∧ (∀ b', s₁.bktCount b' = s.bktCount b') ∧
      (∀ sw, osw = some sw → sw.p₁ < s.nSide ∧ sw.p₂ < s.nSide) ∧
      (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < s.M → loc' < s.bktCount b' →
        applySwaps osw.toList arr (s₁.toPhys b' loc') = arr (s.toPhys b' loc')))
    (t i₀ : ℕ) {bp : BlockPoolState} (hinv : Inv bp i₀) :
    let res := iterSwaps (fun s => let r := step s; (r.1, r.2.toList)) t bp
    Inv res.1 (nextIdx^[t] i₀) ∧ res.1.M = bp.M ∧ res.1.K = bp.K ∧ res.1.maxSlabs = bp.maxSlabs ∧
    res.1.nSide = bp.nSide ∧ (∀ b', res.1.bktCount b' = bp.bktCount b') ∧
    res.2.length ≤ t ∧ (∀ sw ∈ res.2, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps res.2 arr (res.1.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  obtain ⟨hinv', hinfo', _, hn', hlen', hsw', hvirt'⟩ := iterSwaps_spec.{u, 0, 0, 0, 0}
    (step := fun s => let r := step s; (r.1, r.2.toList))
    (Inv := Inv) (nextIdx := nextIdx)
    (info := fun s => (s.M, s.K, s.maxSlabs, s.bktCount))
    (vl := fun s b' => if b' < s.M then s.bktCount b' else 0)
    (ti := BlockPoolState.nSide) (vAt := fun s arr b' loc' => arr (s.toPhys b' loc'))
    (fun {s k} hk => by
      have hs := hstep hk
      rcases heq : step s with ⟨s₁, osw⟩
      rw [heq] at hs
      obtain ⟨hinv₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hsw₁, harr₁⟩ := hs
      exact ⟨hinv₁, by rw [hM₁, hK₁, hms₁, funext hbc₁],
        funext fun b' => by rw [hM₁, hbc₁ b'], hn₁,
        Option.length_toList_le, fun sw hm => hsw₁ sw (Option.mem_toList.mp hm),
        fun arr b' loc' hloc => by
          by_cases hb' : b' < s.M
          · exact harr₁ arr b' loc' hb' (by rwa [ite_eq_left hb'] at hloc)
          · rw [ite_eq_right hb'] at hloc
            exact absurd hloc (Nat.not_lt_zero _)⟩)
    t hinv
  simp only [Prod.mk.injEq] at hinfo'
  exact ⟨hinv', hinfo'.1, hinfo'.2.1, hinfo'.2.2.1, hn', congrFun hinfo'.2.2.2, hlen', hsw',
    fun arr b' loc' hb' hloc' => hvirt' arr b' loc' (by rwa [ite_eq_left hb'])⟩

/-- Run `t` per-bucket rebalance ticks on bucket `b` via `iterSwaps`, accumulating emitted swaps in
execution order. -/
@[expose] def runBktTicks (b t : ℕ) (bp : BlockPoolState) : BlockPoolState × List PhysSwap :=
  iterSwaps (fun s => let r := s.bktTickOne b; (r.1, r.2.toList)) t bp

/-- Additive loop-composition law for `runBktTicks` (supports binary-doubling compilation). -/
theorem runBktTicks_add (b t₁ t₂ : ℕ) (bp : BlockPoolState) :
    runBktTicks b (t₁ + t₂) bp =
      let r₁ := runBktTicks b t₁ bp
      let r₂ := runBktTicks b t₂ r₁.1
      (r₂.1, r₁.2 ++ r₂.2) :=
  iterSwaps_add _ t₁ t₂ bp

/-- `runBktTicks b t` advances bucket `b` by `t` rebalance ticks (reducing remaining budget from
`k` to `k - t`), preserves `StepInv`, `M`, `K`, `maxSlabs`, `nSide`, `bktCount`, never increases
`topDebt`, emits at most `t` swaps `< nSide`, and preserves all live lookups across
`applySwaps`. -/
theorem StepInv.runBktTicks_spec.{u} {b k : ℕ} (t : ℕ) {bp : BlockPoolState}
    (hb : b < bp.M) (hsi : bp.StepInv b k) :
    let (bp', sws) := runBktTicks b t bp
    bp'.StepInv b (k - t) ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt ≤ bp.topDebt ∧
    sws.length ≤ t ∧ (∀ sw ∈ sws, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps sws arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have h := iterSwaps_pool_spec.{u} (step := fun s => s.bktTickOne b)
    (Inv := fun s n => b < s.M ∧ s.StepInv b n ∧ s.topDebt ≤ bp.topDebt) Nat.pred
    (fun {s n} ⟨hb_s, hsi_s, hd_s⟩ => by
      have hs := hsi_s.bktTickOne_spec hb_s
      rcases heq : s.bktTickOne b with ⟨s₁, osw⟩
      rw [heq] at hs
      obtain ⟨hsi₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hd₁, hsw₁, harr₁⟩ := hs
      exact ⟨⟨hM₁.symm ▸ hb_s, hsi₁, hd₁.trans hd_s⟩, hM₁, hK₁, hms₁, hn₁, hbc₁, hsw₁, harr₁⟩)
    t k ⟨hb, hsi, le_rfl⟩
  rw [Nat.pred_iterate] at h
  rcases hr : runBktTicks b t bp with ⟨bp', sws⟩
  dsimp only [runBktTicks] at hr
  rw [hr] at h
  obtain ⟨⟨_, hsi', hd'⟩, hM', hK', hms', hn', hbc', hlen', hsw', harr'⟩ := h
  exact ⟨hsi', hM', hK', hms', hn', hbc', hd', hlen', hsw', harr'⟩

private theorem StepInv.topSwapStepOne_debt_and_inv {bp : BlockPoolState} {b₀ : ℕ}
    (hsi : bp.StepInv b₀ 0) (ha1 : bp.topSwapAct = 1) :
    let bp' := bp.topSwapStepOne.1
    bp'.StepInv b₀ 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    (2 ≤ bp.bFull →
      (bp.topSwapSrc = bp.bFull - 2 ∨ bp.topSwapDst = bp.bFull - 2 ∨
        bp.blkTag (bp.bFull - 2) ≠ 0) →
      bp'.topDebt = bp.topDebt - 1) := by
  have hv := hsi.core
  obtain ⟨hcur_lt, hS_lt, hD_lt, hD_tag0, hSD⟩ := hv.topSwap_valid ha1
  obtain ⟨_, hD_low⟩ := hsi.low_swap ha1
  have hcv_ts : bp.topSwapStepOne.1.CoreValid := (CoreValid.topSwapStepOne_spec.{0} hv).coreValid
  dsimp only
  unfold topSwapStepOne at hcv_ts ⊢
  rw [ite_eq_right (by omega : bp.topSwapAct ≠ 0)] at hcv_ts ⊢
  dsimp only at hcv_ts ⊢
  split_ifs at hcv_ts ⊢ with hmid
  · set bp' : BlockPoolState := { bp with topSwapCur := bp.topSwapCur + 1 }
    refine ⟨{ hsi with core := hcv_ts }, rfl, rfl, rfl, rfl, fun _ => rfl, fun hge2 hcond => ?_⟩
    have hwork : ∀ Q, bp'.blkWork Q = bp.blkWork Q := fun _ => rfl
    have hfull : bp'.bFull = bp.bFull := rfl
    simp only [topDebt, hfull, hwork]
    dsimp only [bp']
    grind
  · set S := bp.topSwapSrc
    set D := bp.topSwapDst
    set bp' := bp.commitTopSwap
    have hf : bp.CommitTopSwapFrame bp' := hv.commitTopSwap_fields_and_unres ha1
    have hBf' : bp'.bFull = bp.bFull := by simp only [bFull, hf.nSide, hf.K]
    have hbc' : ∀ b', bp'.bktCount b' = bp.bktCount b' := fun _ => by
      simp only [bktCount, hf.q, hf.K, hf.r]
    refine ⟨
      { core := hcv_ts, t_le := Nat.zero_le 16
        bktCount_le := fun b' hb' => by
          rw [hbc', hf.maxSlabs, hf.K]
          exact hsi.bktCount_le b' (hf.M ▸ hb')
        hyst_tick := fun hb0 => bktHyst_of_unchanged hf.K (congrFun hf.q b₀) (congrFun hf.r b₀)
          (congrFun hf.actCode b₀) (hsi.hyst_tick (hf.M ▸ hb0))
        hyst_other := fun b' hb' hne => bktHyst_of_unchanged hf.K (congrFun hf.q b')
          (congrFun hf.r b') (congrFun hf.actCode b') (hsi.hyst_other b' (hf.M ▸ hb') hne)
        low_blk := fun P hP htag => hBf'.symm ▸ by
          rw [hf.blkTag] at htag
          exact if ps : P = S then absurd (ps ▸ Equiv.swap_apply_left S D ▸ hD_tag0) htag
            else if pd : P = D then pd ▸ hD_low
            else hsi.low_blk P (hBf' ▸ hP) (by rwa [Equiv.swap_apply_of_ne_of_ne ps pd] at htag)
        low_swap := fun h1 => absurd (hf.topSwapAct.symm.trans h1) (by decide) },
      hf.M, hf.K, hf.maxSlabs, hf.nSide, hbc', fun hge2 hcond => ?_⟩
    have hwork (P : ℕ) : bp'.blkWork P = bp.blkWork (Equiv.swap S D P) := by
      simp only [blkWork, hf.K, hf.blkTag, hf.blkMeta1, hf.actCode, actCur, S, D]
    have hzero : bp.blkWork D = 0 := hv.blkWork_eq_zero_iff.mpr hD_tag0
    simp only [topDebt, hBf', hf.topSwapAct, hwork, ha1, ↓reduceIte]
    grind

private theorem StepInv.topClean_noop {bp bp' : BlockPoolState} {b₀ : ℕ} {osw : Option PhysSwap}
    (hsi : bp.StepInv b₀ 0) (heq : (bp, none) = (bp', osw)) (hd0 : bp.topDebt = 0) :
    bp'.StepInv b₀ 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt = bp.topDebt - 1 ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨hsi, rfl, rfl, rfl, rfl, fun _ => rfl, by rw [hd0], fun _ h => by simp at h,
    fun _ _ _ _ _ => rfl⟩

/-- When every bucket is at rest (`StepInv b₀ 0`), `topCleanOne` preserves `StepInv b₀ 0`, `M`,
`K`, `maxSlabs`, `nSide`, `bktCount`, decrements `topDebt` by `1`, emits at most `1` swap
`< nSide`, and preserves all live lookups across `applySwaps osw.toList`. -/
theorem StepInv.topCleanOne_debt_spec {bp : BlockPoolState} {b₀ : ℕ}
    (hsi : bp.StepInv b₀ 0) :
    let (bp', osw) := bp.topCleanOne
    bp'.StepInv b₀ 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt = bp.topDebt - 1 ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hv := hsi.core
  have hh_all : ∀ b' < bp.M, bp.BktHyst b' 0 := fun b' hb' =>
    if he : b' = b₀ then he ▸ hsi.hyst_tick (he ▸ hb') else hsi.hyst_other b' hb' he
  have htc_core := hv.topCleanOne_spec fun b hb hcK =>
    hv.prom_q_lt_of_bktCount_le hb (hsi.bktCount_le b hb) (Or.inr hcK)
  rcases htc0 : bp.topCleanOne with ⟨bp', osw⟩
  rw [htc0] at htc_core
  obtain ⟨hcv', hn', hbc', hsw', harr'⟩ := htc_core
  have htc := htc0
  have htsa_le := hv.topSwap_act_le
  unfold topCleanOne at htc
  dsimp only at htc
  split_ifs at htc with hlt2 ha1 hcond ht0 ht2 h3
  · exact hsi.topClean_noop htc (hv.topDebt_eq_zero_iff.mpr fun h => absurd h (not_le_of_gt hlt2))
  · obtain rfl : bp' = bp.topSwapStepOne.1 := by rw [htc]
    obtain ⟨hsi_s, hM_s, hK_s, hms_s, _, _, hdebt_s⟩ := hsi.topSwapStepOne_debt_and_inv ha1
    exact ⟨hsi_s, hM_s, hK_s, hms_s, hn', hbc', hdebt_s (by omega) hcond, hsw', harr'⟩
  · push Not at hcond
    exact hsi.topClean_noop htc
      (hv.topDebt_eq_zero_iff.mpr fun _ => ⟨hcond.2.2, fun _ => ⟨hcond.1, hcond.2.1⟩⟩)
  · exact hsi.topClean_noop htc (hv.topDebt_eq_zero_iff.mpr fun _ => ⟨ht0, fun h => absurd h ha1⟩)
  · obtain rfl : bp' = (bp.actStepOne (bp.blkMeta1 (bp.bFull - 2))).1 := by rw [htc]
    obtain ⟨hb_P, hc_ne_P, hab_P⟩ := hv.act_bwd (bp.bFull - 2) (by omega) ht2
    set b_P := bp.blkMeta1 (bp.bFull - 2)
    have hh_bP := hh_all b_P hb_P
    obtain ⟨hbw_step, htag_imp, hM', hK', hms', hBf', htsa', htss', htsd', _, hh_oth⟩ :=
      actStepOne_blkWork_and_hyst hv hb_P hc_ne_P (hh_bP.promote_cur_lt_r (Nat.zero_le 16) hc_ne_P)
    have hh_all' (b' : ℕ) (hb' : b' < bp.M) : (bp.actStepOne b_P).1.BktHyst b' 0 :=
      if he : b' = b_P then he ▸ actStepOne_bktHyst hv hb_P hc_ne_P (Nat.zero_le 16) hh_bP
      else hh_oth b' he 0 (hh_all b' hb')
    have hbwP := hbw_step (bp.bFull - 2) (by omega)
    exact ⟨hsi.of_preserved hcv' hbc' (Nat.zero_le 16) (fun hb0 => hh_all' b₀ (hM' ▸ hb0))
        (fun b' hb' _ => hh_all' b' hb') (fun Q hQ htag => hsi.low_blk Q hQ (htag_imp Q htag))
        hM' hK' hms' hBf' htsa' htss' htsd', hM', hK', hms', hn', hbc',
      by grind [topDebt], hsw', harr'⟩
  · have := hv.blkTag_lt (bp.bFull - 2) (by omega)
    have hs := hv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
    have hD_add3 := hs.dst_add_three_le
    set bp_s := bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx)
    have hsi_s : bp_s.StepInv b₀ 0 := { hsi with
      core := hs.coreValid, low_swap := fun _ => by grind [startTopSwap, bFull] }
    obtain rfl : bp' = bp_s.topSwapStepOne.1 := by rw [← hs.topCleanOne_eq, htc0]
    obtain ⟨hsi', hM', hK', hms', _, _, hdebt_s⟩ := hsi_s.topSwapStepOne_debt_and_inv rfl
    have hdebt_eq := hdebt_s (by grind [startTopSwap, bFull]) (Or.inl rfl)
    exact ⟨hsi', hM', hK', hms', hn', hbc', by grind [topDebt, blkWork, startTopSwap, bFull],
      hsw', harr'⟩
  · have := hv.blkTag_lt (bp.bFull - 2) (by omega)
    exact absurd (hv.unresLen_ge_three_of_slab (P := bp.bFull - 2) (by omega) (by omega) hh_all) h3

/-- Run `t` top-boundary cleaning steps via `iterSwaps`, accumulating emitted swaps in execution
order. -/
@[expose] def runTopCleanTicks (t : ℕ) (bp : BlockPoolState) : BlockPoolState × List PhysSwap :=
  iterSwaps (fun s => let r := s.topCleanOne; (r.1, r.2.toList)) t bp

/-- Additive loop-composition law for `runTopCleanTicks` (supports binary-doubling compilation). -/
theorem runTopCleanTicks_add (t₁ t₂ : ℕ) (bp : BlockPoolState) :
    runTopCleanTicks (t₁ + t₂) bp =
      let r₁ := runTopCleanTicks t₁ bp
      let r₂ := runTopCleanTicks t₂ r₁.1
      (r₂.1, r₁.2 ++ r₂.2) :=
  iterSwaps_add _ t₁ t₂ bp

/-- `runTopCleanTicks t` preserves `StepInv b₀ 0`, `M`, `K`, `maxSlabs`, `nSide`, `bktCount`,
decrements `topDebt` by `t` (clamped at `0`), emits at most `t` swaps `< nSide`, and preserves all
live lookups across `applySwaps`. -/
theorem StepInv.runTopCleanTicks_spec.{u} {b₀ : ℕ} (t : ℕ) {bp : BlockPoolState}
    (hsi : bp.StepInv b₀ 0) :
    let (bp', sws) := runTopCleanTicks t bp
    bp'.StepInv b₀ 0 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide ∧ (∀ b', bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt = bp.topDebt - t ∧
    sws.length ≤ t ∧ (∀ sw ∈ sws, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type u} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps sws arr (bp'.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have h := iterSwaps_pool_spec.{u} (step := BlockPoolState.topCleanOne)
    (Inv := fun s k => s.StepInv b₀ 0 ∧ s.topDebt = bp.topDebt - k) Nat.succ
    (fun {s k} ⟨hsi_s, hd_s⟩ => by
      have hs := hsi_s.topCleanOne_debt_spec
      rcases heq : s.topCleanOne with ⟨s₁, osw⟩
      rw [heq] at hs
      obtain ⟨hsi₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hd₁, hsw₁, harr₁⟩ := hs
      have hd_s' : s₁.topDebt = bp.topDebt - (k + 1) := by
        rw [hd₁, hd_s]
        omega
      exact ⟨⟨hsi₁, hd_s'⟩, hM₁, hK₁, hms₁, hn₁, hbc₁, hsw₁, harr₁⟩)
    t 0 ⟨hsi, (Nat.sub_zero _).symm⟩
  rw [Nat.succ_iterate, Nat.zero_add] at h
  rcases hr : runTopCleanTicks t bp with ⟨bp', sws⟩
  dsimp only [runTopCleanTicks] at hr
  rw [hr] at h
  obtain ⟨⟨hsi', hd'⟩, hM', hK', hms', hn', hbc', hlen', hsw', harr'⟩ := h
  exact ⟨hsi', hM', hK', hms', hn', hbc', hd', hlen', hsw', harr'⟩

attribute [local irreducible] runBktTicks runTopCleanTicks

private theorem topDebt_eq_of_same_meta {bp bp' : BlockPoolState}
    (hBf : bp'.bFull = bp.bFull) (hK : bp'.K = bp.K)
    (htsa : bp'.topSwapAct = bp.topSwapAct) (htss : bp'.topSwapSrc = bp.topSwapSrc)
    (htsd : bp'.topSwapDst = bp.topSwapDst) (htsc : bp'.topSwapCur = bp.topSwapCur)
    (hbt : bp'.blkTag = bp.blkTag) (hac : bp'.actCode = bp.actCode)
    (hm1 : ∀ Q, bp.blkTag Q ≠ 0 → bp'.blkMeta1 Q = bp.blkMeta1 Q) :
    bp'.topDebt = bp.topDebt := by
  have hbw : ∀ Q, bp'.blkWork Q = bp.blkWork Q := fun Q =>
    blkWork_eq_of_unchanged hK (congrFun hbt Q) fun ht0 _ => ⟨hm1 Q ht0, congrFun hac _⟩
  unfold topDebt
  simp only [hBf, hK, htsa, htss, htsd, htsc, hbt, hbw]

/-- Raw post-append metadata transition binding slot `bp.nSide` to the back of bucket `b` and
rolling the partial top block onto `unresStack` when `rem + 1 = K`. -/
@[expose] def rawPostAppend (bp : BlockPoolState) (b : ℕ) : BlockPoolState :=
  let t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
  let rk_new := (bp.head b + bp.r b) % (6 * bp.K)
  let bp₁ : BlockPoolState :=
    { bp.bindTailSlot b rk_new t_new with
      nSide := bp.nSide + 1
      r := Function.update bp.r b (bp.r b + 1) }
  if bp.rem + 1 < bp.K then bp₁
  else
    let bp_alloc := (bp₁.unresPush bp.bFull).allocTbFor (bp.bFull + 1)
    { bp_alloc with blkTag := Function.update bp_alloc.blkTag (bp.bFull + 1) 0 }

/-- The updated ring length and the new tail slot fit their respective capacities. -/
theorem Balanced.rawAppend_bounds {bp : BlockPoolState} (hbal : bp.Balanced) {b : ℕ}
    (hb : b < bp.M) :
    bp.r b + 1 < 6 * bp.K ∧ bp.blkMeta2 bp.bFull * bp.K + bp.rem < 8 * bp.M * bp.K := by
  have hv := hbal.core
  constructor
  · have := hv.K_ge
    have := hbal.hyst b hb
    grind [BktHyst, actCur]
  · rw [Nat.mul_comm (bp.blkMeta2 bp.bFull)]
    have htb := (hv.tbAlloc.tb_fwd bp.bFull le_rfl (Or.inl hv.blkTag_top)).1
    exact Nat.mul_add_lt_mul_of_lt_of_lt (htb.trans_le hv.tbAlloc.tbHighWater_le_max)
      (Nat.mod_lt bp.nSide hv.K_pos)

private theorem rawAppend_common_facts {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    let t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
    let rk_new := (bp.head b + bp.r b) % (6 * bp.K)
    t_new / bp.K = bp.blkMeta2 bp.bFull ∧
    t_new % bp.K = bp.rem ∧
    (∀ b' < bp.M, ∀ k, bp.actCur b' ≤ k → k < bp.r b' →
      bp.tailRing b' ((bp.head b' + k) % (6 * bp.K)) ≠ t_new) ∧
    (∀ k < bp.r b, (bp.head b + k) % (6 * bp.K) ≠ rk_new) ∧
    (∀ (bp_x : BlockPoolState), bp_x.actCode b = bp.actCode b → bp_x.K = bp.K →
      bp_x.q b = bp.q b → bp_x.r b = bp.r b + 1 → bp_x.BktHyst b 16) := by
  have hv := hbal.core
  have hK := hv.K_pos
  have hr_lt := (hv.bkt_bounds b hb).2.1
  have hh_b := hbal.hyst b hb
  have hoff_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hK
  obtain ⟨_, htb_top_eq⟩ := hv.tbAlloc.tb_fwd bp.bFull le_rfl (Or.inl hv.blkTag_top)
  have ht_div : (bp.blkMeta2 bp.bFull * bp.K + bp.rem) / bp.K = bp.blkMeta2 bp.bFull :=
    Nat.mul_add_div_of_lt _ hoff_lt
  have ht_mod : (bp.blkMeta2 bp.bFull * bp.K + bp.rem) % bp.K = bp.rem :=
    Nat.mul_add_mod_of_lt hoff_lt
  refine ⟨ht_div, ht_mod,
    fun b' hb' k hge hlt hte => by
      have htf := hv.tail_fwd b' hb' k hge hlt
      dsimp only at htf
      rw [hte, ht_div, ht_mod, htb_top_eq] at htf
      rcases htf.2.2.2.1 with ⟨_, h1 | h2⟩ | ⟨h1, _, _⟩ <;> omega,
    fun k hk hrke =>
      ne_of_lt hk (Nat.add_left_cancel (mod_inj_of_range (Nat.le_add_right _ _)
        (Nat.add_lt_add_left (hk.trans hr_lt) _) (Nat.le_add_right _ _)
        (Nat.add_lt_add_left hr_lt _) hrke)),
    fun bp_x hc_x hK_x hq_x hr_x => by
      have := actCur_of_eq hK_x hc_x
      grind [BktHyst]⟩

private def UnresTbInv (bp : BlockPoolState) : Prop :=
  (∀ i < bp.unresLen, bp.unresStack i < bp.bFull ∧ bp.blkTag (bp.unresStack i) = 0 ∧
    bp.blkMeta1 (bp.unresStack i) = i) ∧
  (∀ P < bp.bFull, bp.blkTag P = 0 →
    bp.blkMeta1 P < bp.unresLen ∧ bp.unresStack (bp.blkMeta1 P) = P) ∧
  bp.TbAllocInv

private theorem CoreValid.unresTb_of_same {bp bp' : BlockPoolState} (hv : bp.CoreValid)
    (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull) (hbt : bp'.blkTag = bp.blkTag)
    (hm1 : bp'.blkMeta1 = bp.blkMeta1) (hm2 : bp'.blkMeta2 = bp.blkMeta2)
    (huL : bp'.unresLen = bp.unresLen) (huS : bp'.unresStack = bp.unresStack)
    (hthw : bp'.tbHighWater = bp.tbHighWater) (hft : bp'.freeTbTop = bp.freeTbTop)
    (hfs : bp'.freeTbStack = bp.freeTbStack) (htpb : bp'.tbPhysBlk = bp.tbPhysBlk) :
    bp'.UnresTbInv :=
  ⟨fun i hi => by
    rw [huL] at hi
    rw [huS, hBf, hbt, hm1]
    exact hv.unres_fwd i hi,
   fun P hP ht => by
    rw [hBf] at hP
    rw [hbt] at ht
    rw [hm1, huL, huS]
    exact hv.unres_bwd P hP ht,
   hv.tb_inv_of_same_tag02 hM hBf hthw hft hfs htpb hm2 fun _ _ => by rw [hbt]⟩

/-- Filling the last slot advances the side length to the next block boundary. -/
theorem CoreValid.nSide_succ_of_last_slot {bp : BlockPoolState} (hv : bp.CoreValid)
    (hlast : ¬ bp.rem + 1 < bp.K) : bp.nSide + 1 = (bp.bFull + 1) * bp.K := by
  have hrem : bp.rem < bp.K := Nat.mod_lt bp.nSide hv.K_pos
  rw [← bp.nSide_eq, Nat.add_one_mul, Nat.add_assoc, show bp.rem + 1 = bp.K by lia]

private structure RawPostAppendFrame (bp bp' : BlockPoolState) (b : ℕ) : Prop where
  M : bp'.M = bp.M
  K : bp'.K = bp.K
  maxSlabs : bp'.maxSlabs = bp.maxSlabs
  nSide : bp'.nSide = bp.nSide + 1
  q : bp'.q = bp.q
  r : bp'.r = Function.update bp.r b (bp.r b + 1)
  head : bp'.head = bp.head
  actCode : bp'.actCode = bp.actCode
  actBlk : bp'.actBlk = bp.actBlk
  slabOf : bp'.slabOf = bp.slabOf
  tailRing : bp'.tailRing = Function.update bp.tailRing b
    (Function.update (bp.tailRing b) ((bp.head b + bp.r b) % (6 * bp.K))
      (bp.blkMeta2 bp.bFull * bp.K + bp.rem))
  tailOwnerBkt : bp'.tailOwnerBkt =
    Function.update bp.tailOwnerBkt (bp.blkMeta2 bp.bFull * bp.K + bp.rem) b
  tailOwnerRing : bp'.tailOwnerRing =
    Function.update bp.tailOwnerRing (bp.blkMeta2 bp.bFull * bp.K + bp.rem)
      ((bp.head b + bp.r b) % (6 * bp.K))
  topSwapAct : bp'.topSwapAct = bp.topSwapAct
  topSwapSrc : bp'.topSwapSrc = bp.topSwapSrc
  topSwapDst : bp'.topSwapDst = bp.topSwapDst
  topSwapCur : bp'.topSwapCur = bp.topSwapCur
  bFull_le : bp.bFull ≤ bp'.bFull
  blkTag_le : ∀ P ≤ bp.bFull, bp'.blkTag P = bp.blkTag P
  blkMeta2_le : ∀ P ≤ bp.bFull, bp'.blkMeta2 P = bp.blkMeta2 P
  blkMeta1_lt : ∀ P < bp.bFull, bp'.blkMeta1 P = bp.blkMeta1 P
  tbPhysBlk_le : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
    bp'.tbPhysBlk (bp.blkMeta2 P) = P
  dom_iff : ∀ P off, off < bp.K →
    ((P ≤ bp'.bFull ∧ (P < bp'.bFull ∨ off < bp'.rem)) ↔
      ((P ≤ bp.bFull ∧ (P < bp.bFull ∨ off < bp.rem)) ∨ (P = bp.bFull ∧ off = bp.rem)))
  unresTb : bp'.UnresTbInv
  blkTag_lt : ∀ P < bp'.bFull, bp'.blkTag P < 3
  blkTag_top : bp'.blkTag bp'.bFull = 0
  lt_of_tag_ne0 : ∀ P < bp'.bFull, bp'.blkTag P ≠ 0 → P < bp.bFull
  low_and_debt : bp.Balanced →
    (∀ P < bp'.bFull, bp'.blkTag P ≠ 0 → P + 2 ≤ bp'.bFull) ∧ bp'.topDebt ≤ 16 * bp'.rem

private theorem RawPostAppendFrame.actCur {bp bp' : BlockPoolState} {b : ℕ}
    (hf : RawPostAppendFrame bp bp' b) (x : ℕ) : bp'.actCur x = bp.actCur x :=
  actCur_of_eq hf.K (congrFun hf.actCode x)

private theorem RawPostAppendFrame.effBlk {bp bp' : BlockPoolState} {b : ℕ}
    (hf : RawPostAppendFrame bp bp' b) : bp'.effBlk = bp.effBlk := by
  ext E o
  unfold BlockPoolState.effBlk
  rw [hf.topSwapAct, hf.topSwapCur, hf.topSwapSrc, hf.topSwapDst]

private theorem RawPostAppendFrame.bktCount_b {bp bp' : BlockPoolState} {b : ℕ}
    (hf : RawPostAppendFrame bp bp' b) : bp'.bktCount b = bp.bktCount b + 1 := by
  unfold bktCount
  rw [hf.q, hf.K, hf.r, Function.update_self]
  omega

private theorem RawPostAppendFrame.bktCount_ne {bp bp' : BlockPoolState} {b b' : ℕ}
    (hf : RawPostAppendFrame bp bp' b) (hne : b' ≠ b) : bp'.bktCount b' = bp.bktCount b' := by
  unfold bktCount
  rw [hf.q, hf.K, hf.r, Function.update_of_ne hne]

private theorem rawPostAppend_frame {bp : BlockPoolState} (hv : bp.CoreValid) (b : ℕ) :
    RawPostAppendFrame bp (bp.rawPostAppend b) b := by
  have hK := hv.K_pos
  have hrem_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hK
  unfold rawPostAppend
  dsimp only
  split_ifs with hmid
  · set bp' : BlockPoolState := { bp.bindTailSlot b ((bp.head b + bp.r b) % (6 * bp.K))
        (bp.blkMeta2 bp.bFull * bp.K + bp.rem) with
      nSide := bp.nSide + 1, r := Function.update bp.r b (bp.r b + 1) }
    have hbr' : bp'.bFull = bp.bFull ∧ bp'.rem = bp.rem + 1 := by
      simp only [bFull, rem, bp', show bp.nSide + 1 = bp.bFull * bp.K + (bp.rem + 1) from by
        have := bp.nSide_eq
        omega]
      exact ⟨Nat.mul_add_div_of_lt _ hmid, Nat.mul_add_mod_of_lt hmid⟩
    exact
      { M := rfl, K := rfl, maxSlabs := rfl, nSide := rfl, q := rfl, r := rfl, head := rfl
        actCode := rfl, actBlk := rfl, slabOf := rfl, tailRing := rfl, tailOwnerBkt := rfl
        tailOwnerRing := rfl, topSwapAct := rfl, topSwapSrc := rfl, topSwapDst := rfl
        topSwapCur := rfl, bFull_le := hbr'.1.ge, blkTag_le := fun _ _ => rfl
        blkMeta2_le := fun _ _ => rfl, blkMeta1_lt := fun _ _ => rfl
        tbPhysBlk_le := fun P hP ht => (hv.tbAlloc.tb_fwd P hP ht).2
        dom_iff := fun _ _ _ => by grind
        unresTb := hv.unresTb_of_same rfl hbr'.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        blkTag_lt := fun P hP => hv.blkTag_lt P (hbr'.1 ▸ hP)
        blkTag_top := hbr'.1.symm ▸ hv.blkTag_top
        lt_of_tag_ne0 := fun _ hP _ => hbr'.1 ▸ hP
        low_and_debt := fun hbal =>
          ⟨fun P hP htag => hbr'.1 ▸ hbal.low_blk P (hbr'.1 ▸ hP) htag,
            (topDebt_eq_of_same_meta hbr'.1 rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl).symm ▸
              hbr'.2.symm ▸ hbal.debt_le.trans (by omega)⟩ }
  · set bp₁ : BlockPoolState := { bp.bindTailSlot b ((bp.head b + bp.r b) % (6 * bp.K))
        (bp.blkMeta2 bp.bFull * bp.K + bp.rem) with
      nSide := bp.nSide + 1, r := Function.update bp.r b (bp.r b + 1) }
    set bp_u := bp₁.unresPush bp.bFull
    have ha := bp_u.allocTbFor_unchanged (bp.bFull + 1)
    set bp' : BlockPoolState :=
      { bp_u.allocTbFor (bp.bFull + 1) with
        blkTag := Function.update (bp_u.allocTbFor (bp.bFull + 1)).blkTag (bp.bFull + 1) 0 }
    have hbr' : bp'.bFull = bp.bFull + 1 ∧ bp'.rem = 0 := by
      unfold bFull rem
      dsimp only [bp']
      rw [ha.nSide, ha.K]
      dsimp only [bp_u, unresPush, bp₁, bindTailSlot]
      rw [hv.nSide_succ_of_last_slot hmid]
      exact ⟨Nat.mul_div_cancel _ hK, Nat.mul_mod_left ..⟩
    have hbt' : bp'.blkTag = Function.update bp.blkTag (bp.bFull + 1) 0 := by
      have hself : Function.update bp.blkTag bp.bFull 0 = bp.blkTag :=
        Function.update_eq_self_iff.mpr hv.blkTag_top.symm
      dsimp only [bp']
      rw [ha.blkTag]
      dsimp only [bp_u, unresPush, bp₁, bindTailSlot]
      rw [hself]
    have hle_tag : ∀ P ≤ bp.bFull, bp'.blkTag P = bp.blkTag P := fun P hP =>
      (congrFun hbt' P).trans (Function.update_of_ne (by omega) ..)
    have htb_eq : bp'.tbHighWater = (bp.allocTbFor (bp.bFull + 1)).tbHighWater ∧
        bp'.freeTbTop = (bp.allocTbFor (bp.bFull + 1)).freeTbTop ∧
        bp'.freeTbStack = (bp.allocTbFor (bp.bFull + 1)).freeTbStack ∧
        bp'.tbPhysBlk = (bp.allocTbFor (bp.bFull + 1)).tbPhysBlk ∧
        bp'.blkMeta2 = (bp.allocTbFor (bp.bFull + 1)).blkMeta2 := by
      dsimp only [bp', allocTbFor, bp_u, unresPush, bp₁, bindTailSlot]
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact
      { M := ha.M, K := ha.K, maxSlabs := ha.maxSlabs, nSide := ha.nSide, q := ha.q, r := ha.r
        head := ha.head, actCode := ha.actCode, actBlk := ha.actBlk, slabOf := ha.slabOf
        tailRing := ha.tailRing, tailOwnerBkt := ha.tailOwnerBkt, tailOwnerRing := ha.tailOwnerRing
        topSwapAct := ha.topSwapAct, topSwapSrc := ha.topSwapSrc, topSwapDst := ha.topSwapDst
        topSwapCur := ha.topSwapCur, bFull_le := by omega, blkTag_le := hle_tag
        blkMeta2_le := fun P hP => ha.blkMeta2_ne P (by omega)
        blkMeta1_lt := fun P hP =>
          (congrFun ha.blkMeta1 P).trans (Function.update_of_ne (by omega) ..)
        tbPhysBlk_le := fun P hP ht => htb_eq.2.2.2.1 ▸ hv.allocTbFor_tbPhysBlk_pres hP ht
        dom_iff := fun _ _ _ => by
          rw [hbr'.1, hbr'.2]
          omega
        unresTb :=
          let hu := hv.unresPush_unres (bp' := bp') (P_add := bp.bFull) (by omega)
            ha.unresLen ha.unresStack (fun _ _ _ => congrFun ha.blkMeta1 _) fun P => by
              have := hv.blkTag_top
              rw [hbr'.1, hbt']
              grind [Function.update_apply]
          ⟨hu.1, hu.2, hv.allocTbFor_inv (bp' := bp') (P_in := bp.bFull + 1) (by omega)
            ha.M htb_eq.1 htb_eq.2.1 htb_eq.2.2.1 htb_eq.2.2.2.1
            (fun P _ _ => congrFun htb_eq.2.2.2.2 P) fun P => by
              rw [hbr'.1, hbt']
              grind [Function.update_apply]⟩
        blkTag_lt := fun P hP => by
          rw [hle_tag P (by omega)]
          exact if hp : P = bp.bFull then hp ▸ hv.blkTag_top ▸ by decide
            else hv.blkTag_lt P (by omega)
        blkTag_top := hbr'.1.symm ▸ (congrFun hbt' _).trans (Function.update_self ..)
        lt_of_tag_ne0 := fun P hP hne =>
          if hp : P = bp.bFull then absurd ((hle_tag P hp.le).trans (hp ▸ hv.blkTag_top)) hne
          else by omega
        low_and_debt := fun hbal =>
          ⟨fun P hP htag => by
            rw [hbr'.1] at hP ⊢
            by_cases hp : P = bp.bFull
            · exact absurd ((hle_tag P hp.le).trans (hp ▸ hv.blkTag_top)) htag
            · have := hbal.low_blk P (by omega) (hle_tag P (by omega) ▸ htag)
              omega, by
            have hlow_m1 (h : 2 ≤ bp'.bFull) : bp'.blkTag (bp'.bFull - 2) = 0 := by
              rw [hbr'.1, show bp.bFull + 1 - 2 = bp.bFull - 1 by omega,
                hle_tag (bp.bFull - 1) (by omega)]
              by_contra hne
              have := hbal.low_blk (bp.bFull - 1) (by omega) hne
              omega
            have hsw_m1 (ha1 : bp'.topSwapAct = 1) := hbal.low_swap (ha.topSwapAct ▸ ha1)
            have htsa : bp'.topSwapAct = bp.topSwapAct := ha.topSwapAct
            have htss : bp'.topSwapSrc = bp.topSwapSrc := ha.topSwapSrc
            have htsd : bp'.topSwapDst = bp.topSwapDst := ha.topSwapDst
            have := hv.topSwap_act_le
            grind [topDebt, blkWork]⟩ }

private theorem Balanced.rawPostAppend_tailInv {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    (bp.rawPostAppend b).TailInv := by
  have hv := hbal.core
  have hK := hv.K_pos
  obtain ⟨_, hr_lt, _, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  have ht_lt := (hbal.rawAppend_bounds hb).2
  obtain ⟨ht_div, ht_mod, ht_not_live, hrk_not_live, _⟩ := rawAppend_common_facts hbal hb
  have hf := rawPostAppend_frame hv b
  set bp' := bp.rawPostAppend b
  set t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
  set rk_new := (bp.head b + bp.r b) % (6 * bp.K)
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · rw [hf.M] at hb'
    rw [hf.actCur] at hge
    rw [hf.r] at hlt
    dsimp only
    rw [hf.M, hf.K, hf.head, hf.tailRing, hf.tailOwnerBkt, hf.tailOwnerRing]
    by_cases hnew : b' = b ∧ k = bp.r b
    · obtain ⟨rfl, rfl⟩ := hnew
      have hdm := (hf.dom_iff bp.bFull bp.rem (Nat.mod_lt bp.nSide hK)).mpr (Or.inr ⟨rfl, rfl⟩)
      rw [Function.update_self, Function.update_self, ht_div, ht_mod,
        hf.tbPhysBlk_le _ le_rfl (Or.inl hv.blkTag_top),
        hf.blkTag_le _ le_rfl, hf.blkMeta2_le _ le_rfl,
        Function.update_self, Function.update_self]
      exact ⟨ht_lt, hdm.1, rfl, Or.inl ⟨hv.blkTag_top, hdm.2⟩, rfl, rfl⟩
    · have hk_old : k < bp.r b' := by grind [Function.update_apply]
      rw [update_update_apply_of_ne fun ⟨he, hrke⟩ =>
        hrk_not_live k (he ▸ hk_old) (he ▸ hrke)]
      have htf := hv.tail_fwd b' hb' k hge hk_old
      have hne_t := ht_not_live b' hb' k hge hk_old
      have htb_e := htf.2.2.1 ▸ hf.tbPhysBlk_le _ htf.2.1
        (htf.2.2.2.1.elim (fun h => Or.inl h.1) fun h => Or.inr h.2.1)
      rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t, htb_e,
        hf.blkTag_le _ htf.2.1, hf.blkMeta2_le _ htf.2.1]
      refine ⟨htf.1, htf.2.1.trans hf.bFull_le, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
      rcases htf.2.2.2.1 with ⟨h0, hd⟩ | ⟨hPl, h2, hgm⟩
      · exact Or.inl ⟨h0, ((hf.dom_iff _ _ (Nat.mod_lt _ hK)).mpr (Or.inl ⟨htf.2.1, hd⟩)).2⟩
      · rw [hf.blkMeta1_lt _ hPl, hf.actCur]
        exact Or.inr ⟨hPl.trans_le hf.bFull_le, h2, hgm⟩
  · rw [hf.K] at hoff
    have hdom_old := (hf.dom_iff P off hoff).mp ⟨hP, hdom⟩
    have hP_le_old : P ≤ bp.bFull := hdom_old.elim And.left fun ⟨h, _⟩ => h.le
    dsimp only
    rw [hf.M, hf.K, hf.head, hf.tailRing, hf.tailOwnerBkt, hf.tailOwnerRing,
      hf.blkMeta2_le P hP_le_old, hf.actCur, hf.r]
    set t := bp.blkMeta2 P * bp.K + off
    by_cases hte : t = t_new
    · rw [hte, Function.update_self, Function.update_self, Function.update_self,
        Function.update_self, Function.update_self, circOffset_add_mod hr_lt]
      exact ⟨hb, Nat.mod_lt _ (by omega), hcur_le_r, Nat.lt_succ_self _, rfl⟩
    · have hdo : P < bp.bFull ∨ off < bp.rem :=
        hdom_old.elim And.right fun ⟨h1, h2⟩ => absurd (by simp only [t, t_new, h1, h2]) hte
      have hor_old : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) := by
        rw [hf.blkTag_le P hP_le_old] at hor
        exact hor.imp id fun ⟨h2, hge⟩ => by
          have hp0 : P < bp.bFull :=
            lt_of_le_of_ne hP_le_old fun he => by rw [he, hv.blkTag_top] at h2; omega
          rw [hf.blkMeta1_lt P hp0, hf.actCur] at hge
          exact ⟨h2, hge⟩
      obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd P hP_le_old off hoff hdo hor_old
      rw [Function.update_of_ne hte, Function.update_of_ne hte,
        update_update_apply_of_ne fun ⟨h1, h2⟩ =>
          hrk_not_live _ (h1 ▸ hlt') ((add_circOffset_mod hrko).trans h2)]
      exact ⟨hbo, hrko, hge, by grind [Function.update_apply], htr⟩

private theorem CoreValid.of_r_update {bp bp' : BlockPoolState} (hv : bp.CoreValid) {b : ℕ}
    (hM : bp'.M = bp.M) (hK : bp'.K = bp.K) (hms : bp'.maxSlabs = bp.maxSlabs)
    (hq : bp'.q = bp.q) (hhd : bp'.head = bp.head) (hac : bp'.actCode = bp.actCode)
    (hab : bp'.actBlk = bp.actBlk) (hsl : bp'.slabOf = bp.slabOf)
    (htsa : bp'.topSwapAct = bp.topSwapAct)
    (hr_b : bp'.r b < 6 * bp.K ∧ bp.actCur b ≤ bp'.r b)
    (hr_ne : ∀ b' ≠ b, bp'.r b' = bp.r b')
    (hbt_lt : ∀ P < bp'.bFull, bp'.blkTag P < 3) (hbt_top : bp'.blkTag bp'.bFull = 0)
    (hunres : bp'.UnresTbInv)
    (hnon0_fwd : ∀ P < bp.bFull, bp.blkTag P ≠ 0 →
      P < bp'.bFull ∧ bp'.blkTag P = bp.blkTag P ∧
      bp'.blkMeta1 P = bp.blkMeta1 P ∧ bp'.blkMeta2 P = bp.blkMeta2 P)
    (hnon0_bwd : ∀ P < bp'.bFull, bp'.blkTag P ≠ 0 → P < bp.bFull ∧ bp.blkTag P ≠ 0)
    (htop : bp'.topSwapAct = 1 → bp'.topSwapCur < bp'.K ∧ bp'.topSwapSrc < bp'.bFull ∧
      bp'.topSwapDst < bp'.bFull ∧ bp'.blkTag bp'.topSwapDst = 0 ∧
      bp'.topSwapSrc ≠ bp'.topSwapDst)
    (htail : bp'.TailInv) :
    bp'.CoreValid :=
  { M_pos := hM.symm ▸ hv.M_pos, K_ge := hK.symm ▸ hv.K_ge
    bkt_bounds := fun b' hb' => by
      obtain ⟨a1, _, a3, a4, _⟩ := hv.bkt_bounds b' (hM ▸ hb')
      rw [actCur_of_eq hK (congrFun hac b'), hms, hK, hq, hhd, hac]
      by_cases he : b' = b
      · subst he
        exact ⟨a1, hr_b.1, a3, a4, hr_b.2⟩
      · rw [hr_ne b' he]
        exact hv.bkt_bounds b' (hM ▸ hb')
    blkTag_lt := hbt_lt, blkTag_top := hbt_top
    unres_fwd := hunres.1, unres_bwd := hunres.2.1
    slab_fwd := fun b' hb' v hvp => by
      obtain ⟨a1, a2, a3, a4⟩ := hv.slab_fwd b' (hM ▸ hb') v (hq ▸ hvp)
      obtain ⟨hP, ht, hm1, hm2⟩ := hnon0_fwd _ a1 (a2 ▸ by decide)
      rw [hsl, ht, hm1, hm2]
      exact ⟨hP, a2, a3, a4⟩
    slab_bwd := fun P hP h1 => by
      obtain ⟨hPl, hne⟩ := hnon0_bwd P hP (h1 ▸ by decide)
      obtain ⟨_, ht, hm1, hm2⟩ := hnon0_fwd P hPl hne
      rw [hM, hq, hsl, hm1, hm2]
      exact hv.slab_bwd P hPl (ht.symm.trans h1)
    act_fwd := fun b' hb' hne => by
      obtain ⟨a1, a2, a3⟩ := hv.act_fwd b' (hM ▸ hb') (hac ▸ hne)
      obtain ⟨hP, ht, hm1, _⟩ := hnon0_fwd _ a1 (a2 ▸ by decide)
      rw [hab, ht, hm1]
      exact ⟨hP, a2, a3⟩
    act_bwd := fun P hP h2 => by
      obtain ⟨hPl, hne⟩ := hnon0_bwd P hP (h2 ▸ by decide)
      obtain ⟨_, ht, hm1, _⟩ := hnon0_fwd P hPl hne
      rw [hM, hac, hab, hm1]
      exact hv.act_bwd P hPl (ht.symm.trans h2)
    tbAlloc := hunres.2.2, topSwap_act_le := htsa.symm ▸ hv.topSwap_act_le
    topSwap_valid := htop, tail_fwd := htail.1, tail_bwd := htail.2 }

private theorem Balanced.stepInv16_of_r_update {bp bp' : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hcv' : bp'.CoreValid)
    (hM : bp'.M = bp.M) (hK : bp'.K = bp.K) (hms : bp'.maxSlabs = bp.maxSlabs)
    (hq : bp'.q = bp.q) (hac : bp'.actCode = bp.actCode)
    (hr_ne : ∀ b' ≠ b, bp'.r b' = bp.r b')
    (hbc_b_le : bp'.bktCount b ≤ bp.maxSlabs * bp.K)
    (hbc_ne : ∀ b' ≠ b, bp'.bktCount b' = bp.bktCount b')
    (hh_b : b < bp'.M → bp'.BktHyst b 16)
    (hlow_blk : ∀ P < bp'.bFull, bp'.blkTag P ≠ 0 → P + 2 ≤ bp'.bFull)
    (hlow_swap : bp'.topSwapAct = 1 →
      bp'.topSwapSrc + 2 ≤ bp'.bFull ∧ bp'.topSwapDst + 2 ≤ bp'.bFull) :
    bp'.StepInv b 16 :=
  { core := hcv', t_le := le_rfl, low_blk := hlow_blk, low_swap := hlow_swap, hyst_tick := hh_b
    bktCount_le := fun b' hb' => by
      rw [hms, hK]
      exact if he : b' = b then he ▸ hbc_b_le
        else by
          rw [hbc_ne b' he]
          exact hbal.bktCount_le b' (hM ▸ hb')
    hyst_other := fun b' hb' hne => bktHyst_of_unchanged hK (congrFun hq b') (hr_ne b' hne)
      (congrFun hac b') (hbal.hyst b' (hM ▸ hb')) }

private theorem Balanced.rawPostAppend_coreValid {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    (bp.rawPostAppend b).CoreValid := by
  have hv := hbal.core
  have hf := rawPostAppend_frame hv b
  exact hv.of_r_update hf.M hf.K hf.maxSlabs hf.q hf.head hf.actCode hf.actBlk hf.slabOf
    hf.topSwapAct
    ⟨by
      rw [hf.r, Function.update_self]
      exact (hbal.rawAppend_bounds hb).1,
     by
      rw [hf.r, Function.update_self]
      exact (hv.bkt_bounds b hb).2.2.2.2.trans (Nat.le_succ _)⟩
    (fun _ hne => by rw [hf.r, Function.update_of_ne hne]) hf.blkTag_lt hf.blkTag_top hf.unresTb
    (fun P hP _ => ⟨hP.trans_le hf.bFull_le, hf.blkTag_le P hP.le, hf.blkMeta1_lt P hP,
      hf.blkMeta2_le P hP.le⟩)
    (fun P hP hne =>
      have hPl := hf.lt_of_tag_ne0 P hP hne
      ⟨hPl, hf.blkTag_le P hPl.le ▸ hne⟩)
    (fun ha => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hv.topSwap_valid (hf.topSwapAct ▸ ha)
      rw [hf.K, hf.topSwapCur, hf.topSwapSrc, hf.topSwapDst, hf.blkTag_le _ a3.le]
      exact ⟨a1, a2.trans_le hf.bFull_le, a3.trans_le hf.bFull_le, a4, a5⟩)
    (hbal.rawPostAppend_tailInv hb)

/-- Staged boundary contract for `rawPostAppend`: transitions `Balanced` to `StepInv b 16`, binds
`(b, bp.bktCount b)` to physical slot `bp.nSide`, preserves all prior `toPhys` coordinates, and
keeps `topDebt ≤ 16 * rem`. -/
theorem Balanced.rawPostAppend_spec {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) (hcap : bp.bktCount b < bp.maxSlabs * bp.K) :
    let bp' := bp.rawPostAppend b
    bp'.StepInv b 16 ∧ bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧
    bp'.nSide = bp.nSide + 1 ∧ bp'.bktCount b = bp.bktCount b + 1 ∧
    (∀ b' ≠ b, bp'.bktCount b' = bp.bktCount b') ∧
    bp'.topDebt ≤ 16 * bp'.rem ∧ bp'.toPhys b (bp.bktCount b) = bp.nSide ∧
    (∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc') := by
  have hv := hbal.core
  obtain ⟨ht_div, ht_mod, _, hrk_not_live, hh_b16⟩ := rawAppend_common_facts hbal hb
  have hf := rawPostAppend_frame hv b
  have hcv' := hbal.rawPostAppend_coreValid hb
  have hlow_debt := hf.low_and_debt hbal
  set bp' := bp.rawPostAppend b
  have hsi' := hbal.stepInv16_of_r_update hcv' hf.M hf.K hf.maxSlabs hf.q hf.actCode
    (fun _ hne => by rw [hf.r, Function.update_of_ne hne]) (hf.bktCount_b.symm ▸ hcap)
    (fun _ => hf.bktCount_ne)
    (fun _ => hh_b16 bp' (congrFun hf.actCode b) hf.K (congrFun hf.q b)
      (by rw [hf.r, Function.update_self]))
    hlow_debt.1 (fun ha => by
      obtain ⟨hs2, hd2⟩ := hbal.low_swap (hf.topSwapAct ▸ ha)
      have := hf.bFull_le
      rw [hf.topSwapSrc, hf.topSwapDst]
      exact ⟨by omega, by omega⟩)
  refine ⟨hsi', hf.M, hf.K, hf.maxSlabs, hf.nSide, hf.bktCount_b, fun _ => hf.bktCount_ne,
    hlow_debt.2, ?_, fun b' hb' loc' hloc' => ?_⟩
  · have hloc_eq : bp.bktCount b = bp'.q b * bp'.K + bp.r b := by
      unfold bktCount
      rw [hf.q, hf.K]
    rw [hloc_eq, bp'.toPhys_tailRing ((hf.actCur b).symm ▸ (hv.bkt_bounds b hb).2.2.2.2),
      hf.head, hf.K, hf.tailRing, Function.update_self, Function.update_self]
    unfold physOfTail
    rw [hf.K, ht_div, ht_mod, hf.tbPhysBlk_le bp.bFull le_rfl (Or.inl hv.blkTag_top), hf.effBlk,
      hv.effBlk_bFull, bp.nSide_eq]
  · refine toPhys_eq_of_bkt_eq hf.K (congrFun hf.q b') (hf.actCur b')
      (fun _ => congrFun (congrFun hf.slabOf b') _) (fun _ _ => congrFun hf.actBlk b')
      (fun P o => congrFun (congrFun hf.effBlk P) o) fun h1 h2 => ?_
    set k := loc' - bp.q b' * bp.K
    have hk_r : k < bp.r b' := by
      unfold bktCount at hloc'
      omega
    rw [hf.head, hf.tailRing,
      update_update_apply_of_ne fun ⟨he, hrke⟩ => hrk_not_live k (he ▸ hk_r) (he ▸ hrke)]
    have htf := hv.tail_fwd b' hb' k (Nat.le_of_not_lt h2) hk_r
    dsimp only at htf
    unfold physOfTail
    rw [hf.K, hf.effBlk]
    have htb_e := hf.tbPhysBlk_le _ htf.2.1 (htf.2.2.2.1.imp And.left fun h => h.2.1)
    rw [htf.2.2.1] at htb_e
    rw [htb_e]

/-- Tail coordinate of the back item of bucket `b`. -/
@[expose] def popEndCoord (bp : BlockPoolState) (b : ℕ) : ℕ :=
  bp.tailRing b ((bp.head b + (bp.r b - 1)) % (6 * bp.K))

/-- Tail coordinate occupying the top physical slot `bp.nSide - 1`. -/
@[expose] def popTopCoord (bp : BlockPoolState) : ℕ :=
  if 0 < bp.rem then bp.blkMeta2 bp.bFull * bp.K + (bp.rem - 1)
  else bp.blkMeta2 (bp.bFull - 1) * bp.K + (bp.K - 1)

/-- Stage 1 of bucket pop-back: swap bucket `b`'s back tail coordinate with the top physical slot
`bp.nSide - 1` (emitting at most `1` physical swap). -/
@[expose] def prepPopBktBack (bp : BlockPoolState) (b : ℕ) : BlockPoolState × Option PhysSwap :=
  bp.swapTailCoords (bp.popEndCoord b) bp.popTopCoord

/-- When a nonempty pool ends on a block boundary, its last full block is unreserved
and is unaffected by the active swap. Its last slot has offset `K - 1`. -/
theorem Balanced.rem_zero_top_block {bp : BlockPoolState} (hbal : bp.Balanced)
    (hn_pos : 0 < bp.nSide) (hrem0 : bp.rem = 0) :
    1 ≤ bp.bFull ∧ bp.blkTag (bp.bFull - 1) = 0 ∧
    (∀ o, bp.effBlk (bp.bFull - 1) o = bp.bFull - 1) ∧
    bp.nSide - 1 = (bp.bFull - 1) * bp.K + (bp.K - 1) := by
  have hBf_pos : 1 ≤ bp.bFull := by
    have := bp.nSide_eq
    grind
  refine ⟨hBf_pos, ?_, fun o => ?_, ?_⟩
  · have := hbal.low_blk (bp.bFull - 1) (by lia)
    grind
  · have := hbal.low_swap
    grind [effBlk]
  · rw [← bp.nSide_eq, hrem0, add_zero, ← Nat.add_sub_assoc hbal.core.K_pos, ← Nat.add_one_mul,
      Nat.sub_add_cancel hBf_pos]

/-- The top coordinate is live and maps to the last physical slot in a nonempty pool. -/
theorem Balanced.popTopCoord_live_and_phys {bp : BlockPoolState} (hbal : bp.Balanced)
    (hn_pos : 0 < bp.nSide) :
    bp.LiveTail bp.popTopCoord ∧ bp.physOfTail bp.popTopCoord = bp.nSide - 1 := by
  have hv := hbal.core
  have hK := hv.K_pos
  unfold popTopCoord
  by_cases hrem : 0 < bp.rem
  · rw [ite_eq_left hrem]
    have hoff : bp.rem - 1 < bp.K := (Nat.sub_le _ _).trans_lt (Nat.mod_lt bp.nSide hK)
    obtain ⟨hbo, hrko, hk_ge, hk_lt, htr⟩ :=
      hv.tail_bwd bp.bFull le_rfl (bp.rem - 1) hoff (Or.inr (by omega)) (Or.inl hv.blkTag_top)
    refine ⟨⟨_, hbo, _, hk_ge, hk_lt, by rwa [add_circOffset_mod hrko]⟩, ?_⟩
    unfold physOfTail
    rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff,
      (hv.tbAlloc.tb_fwd bp.bFull le_rfl (Or.inl hv.blkTag_top)).2, hv.effBlk_bFull]
    have := bp.nSide_eq
    omega
  · rw [ite_eq_right hrem]
    have hrem0 : bp.rem = 0 := by omega
    obtain ⟨hBf_pos, hP_tag0, hP_eff, hlast⟩ := hbal.rem_zero_top_block hn_pos hrem0
    set P_prev := bp.bFull - 1
    have hP_lt : P_prev < bp.bFull := by omega
    have hoff : bp.K - 1 < bp.K := by omega
    obtain ⟨hbo, hrko, hk_ge, hk_lt, htr⟩ :=
      hv.tail_bwd P_prev hP_lt.le (bp.K - 1) hoff (Or.inl hP_lt) (Or.inl hP_tag0)
    refine ⟨⟨_, hbo, _, hk_ge, hk_lt, by rwa [add_circOffset_mod hrko]⟩, ?_⟩
    unfold physOfTail
    rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff,
      (hv.tbAlloc.tb_fwd P_prev hP_lt.le (Or.inl hP_tag0)).2, hP_eff]
    exact hlast.symm

private theorem CoreValid.nSide_pos_of_bktCount_pos {bp : BlockPoolState} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hcnt : 0 < bp.bktCount b) : 0 < bp.nSide := by
  have hsum := hv.sum_bktCount_eq_nSide
  have hle :=
    Finset.single_le_sum (f := bp.bktCount) (fun _ _ => Nat.zero_le _) (mem_range.mpr hb)
  omega

/-- Stage 1 pop-back contract: `prepPopBktBack` preserves `Balanced`, `M`, `K`, `maxSlabs`, `nSide`,
and `bktCount`, moves `(b, bp.bktCount b - 1)` to physical slot `bp.nSide - 1`, emits at most `1`
swap `< nSide`, and preserves all live lookups across `applySwaps osw.toList`. -/
theorem Balanced.prepPopBktBack_spec {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) (hcnt : 0 < bp.bktCount b) :
    let (bp₁, osw) := bp.prepPopBktBack b
    bp₁.Balanced ∧ bp₁.M = bp.M ∧ bp₁.K = bp.K ∧ bp₁.maxSlabs = bp.maxSlabs ∧
    bp₁.nSide = bp.nSide ∧ (∀ b', bp₁.bktCount b' = bp.bktCount b') ∧ 0 < bp.nSide ∧
    bp₁.toPhys b (bp.bktCount b - 1) = bp.nSide - 1 ∧
    (∀ sw, osw = some sw → sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α) (b' loc' : ℕ), b' < bp.M → loc' < bp.bktCount b' →
      applySwaps osw.toList arr (bp₁.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hv := hbal.core
  have hn_pos : 0 < bp.nSide := hv.nSide_pos_of_bktCount_pos hb hcnt
  obtain ⟨hr_pos, hcur_le_rm1⟩ := (hbal.hyst b hb).pos_r_and_actCur_lt hcnt
  have hlive_end : bp.LiveTail (bp.popEndCoord b) :=
    ⟨b, hb, bp.r b - 1, hcur_le_rm1, by omega, rfl⟩
  obtain ⟨hlive_top, hphys_top⟩ := hbal.popTopCoord_live_and_phys hn_pos
  unfold prepPopBktBack
  obtain ⟨hv₁, htr_live, _, _⟩ := hv.swapTailCoords_coreValid hlive_end hlive_top
  have huf := bp.swapTailCoords_unchanged (bp.popEndCoord b) bp.popTopCoord
  rcases hsw : bp.swapTailCoords (bp.popEndCoord b) bp.popTopCoord with ⟨bp₁, osw⟩
  rw [hsw] at hv₁ htr_live huf
  dsimp only at huf
  have hBf₁ : bp₁.bFull = bp.bFull := congrArg₂ Nat.div huf.nSide huf.K
  have hrem₁ : bp₁.rem = bp.rem := congrArg₂ Nat.mod huf.nSide huf.K
  have hbc₁ : ∀ b', bp₁.bktCount b' = bp.bktCount b' := fun _ => by
    simp only [bktCount, huf.q, huf.K, huf.r]
  have hbal₁ : bp₁.Balanced :=
    { core := hv₁
      bktCount_le := fun b' hb' => by
        rw [hbc₁, huf.maxSlabs, huf.K]
        exact hbal.bktCount_le b' (huf.M ▸ hb')
      hyst := fun b' hb' => bktHyst_of_unchanged huf.K (congrFun huf.q b') (congrFun huf.r b')
        (congrFun huf.actCode b') (hbal.hyst b' (huf.M ▸ hb'))
      low_blk := fun P hP htag => hBf₁.symm ▸ hbal.low_blk P (hBf₁ ▸ hP) (huf.blkTag ▸ htag)
      low_swap := fun ha => by
        rw [hBf₁, huf.topSwapSrc, huf.topSwapDst]
        exact hbal.low_swap (huf.topSwapAct ▸ ha)
      debt_le := by
        rw [topDebt_eq_of_same_meta hBf₁ huf.K huf.topSwapAct huf.topSwapSrc huf.topSwapDst
          huf.topSwapCur huf.blkTag huf.actCode (fun Q _ => congrFun huf.blkMeta1 Q), hrem₁]
        exact hbal.debt_le }
  refine ⟨hbal₁, huf.M, huf.K, huf.maxSlabs, huf.nSide, hbc₁, hn_pos, ?_,
    (hsw ▸ CoreValid.swapTailCoords_spec.{0} hv hlive_end hlive_top).2.1,
    fun arr b' loc' hb' hloc' =>
      (hsw ▸ CoreValid.swapTailCoords_spec.{_} hv hlive_end hlive_top).2.2 arr b' loc' hb' hloc'⟩
  have hloc_eq : bp.bktCount b - 1 = bp₁.q b * bp₁.K + (bp.r b - 1) := by
    unfold bktCount
    rw [huf.q, huf.K]
    omega
  have htr_e := htr_live b hb (bp.r b - 1) hcur_le_rm1 (by omega)
  dsimp only [popEndCoord] at htr_e
  rw [Equiv.swap_apply_left] at htr_e
  rw [hloc_eq, bp₁.toPhys_tailRing (actCur_of_eq huf.K (congrFun huf.actCode b) ▸ hcur_le_rm1),
    huf.head, huf.K, htr_e]
  simpa only [physOfTail, effBlk, huf.K, huf.tbPhysBlk, huf.topSwapAct, huf.topSwapCur,
    huf.topSwapSrc, huf.topSwapDst] using hphys_top

/-- Stage 2 of bucket pop-back: decrement `nSide` and `r b` by `1` after moving the popped back
item to `nSide - 1`, retiring the emptied top block when `rem = 0`. -/
@[expose] def commitPopBktBack (bp₁ : BlockPoolState) (b : ℕ) : BlockPoolState :=
  if 0 < bp₁.rem then
    { bp₁ with
      nSide := bp₁.nSide - 1
      r := Function.update bp₁.r b (bp₁.r b - 1) }
  else
    let bp₂ := (bp₁.freeTb (bp₁.blkMeta2 bp₁.bFull)).unresRemoveAt (bp₁.blkMeta1 (bp₁.bFull - 1))
    { bp₂ with
      nSide := bp₁.nSide - 1
      r := Function.update bp₂.r b (bp₁.r b - 1) }

private theorem pop_bktHyst16 {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (bp_x : BlockPoolState)
    (hc_x : bp_x.actCode b = bp₁.actCode b) (hk_x : bp_x.K = bp₁.K)
    (hq_x : bp_x.q b = bp₁.q b) (hr_x : bp_x.r b = bp₁.r b - 1) :
    bp_x.BktHyst b 16 := by
  have := hbal₁.hyst b hb
  have := actCur_of_eq hk_x hc_x
  grind [BktHyst]

private theorem pop_physOfTail_end {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    1 ≤ bp₁.r b ∧ bp₁.actCur b ≤ bp₁.r b - 1 ∧
    bp₁.physOfTail (bp₁.tailRing b ((bp₁.head b + (bp₁.r b - 1)) % (6 * bp₁.K))) =
      bp₁.nSide - 1 := by
  obtain ⟨hr_pos, hcur_le_rm1⟩ := (hbal₁.hyst b hb).pos_r_and_actCur_lt hcnt
  refine ⟨hr_pos, hcur_le_rm1, ?_⟩
  have hloc : bp₁.bktCount b - 1 = bp₁.q b * bp₁.K + (bp₁.r b - 1) := by
    unfold bktCount
    omega
  rw [hloc, bp₁.toPhys_tailRing hcur_le_rm1] at htp_end
  exact htp_end

private theorem pop_toPhys_lt {bp₁ bp' : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1)
    (hbc_b : bp'.bktCount b = bp₁.bktCount b - 1)
    (hbc_ne : ∀ b' ≠ b, bp'.bktCount b' = bp₁.bktCount b')
    (htp_eq : ∀ b' loc', bp'.toPhys b' loc' = bp₁.toPhys b' loc') :
    ∀ b' < bp₁.M, ∀ loc' < bp'.bktCount b',
      bp'.toPhys b' loc' = bp₁.toPhys b' loc' ∧ bp'.toPhys b' loc' < bp₁.nSide - 1 :=
  fun b' hb' loc' hloc' => by
    rw [htp_eq b' loc']
    have hloc1 : loc' < bp₁.bktCount b' := by
      by_cases hbe : b' = b
      · subst hbe
        rw [hbc_b] at hloc'
        omega
      · rwa [hbc_ne b' hbe] at hloc'
    have hlt_ns := hv₁.toPhys_lt hb' hloc1
    have hne_end : bp₁.toPhys b' loc' ≠ bp₁.nSide - 1 := fun heq => by
      rw [← htp_end] at heq
      obtain ⟨rfl, _⟩ := hv₁.toPhys_inj hb' hloc1 hb (by omega) heq
      rw [hbc_b] at hloc'
      omega
    exact ⟨rfl, by omega⟩

private theorem pop_tail_k_lt_pred {bp₁ : BlockPoolState} (hv₁ : bp₁.CoreValid)
    {b P off : ℕ} (hP : P ≤ bp₁.bFull) (hoff : off < bp₁.K)
    (htag : bp₁.blkTag P = 0 ∨ bp₁.blkTag P = 2)
    (hphys_end : bp₁.physOfTail (bp₁.tailRing b ((bp₁.head b + (bp₁.r b - 1)) % (6 * bp₁.K))) =
      bp₁.nSide - 1)
    (hlt_end : bp₁.effBlk P off * bp₁.K + off < bp₁.nSide - 1)
    (hrko : bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off) < 6 * bp₁.K)
    (hlt' : circOffset (6 * bp₁.K) (bp₁.head (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off)))
      (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) <
      bp₁.r (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off)))
    (htr : bp₁.tailRing (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off))
      (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) = bp₁.blkMeta2 P * bp₁.K + off) :
    circOffset (6 * bp₁.K) (bp₁.head (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off)))
      (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) <
      Function.update bp₁.r b (bp₁.r b - 1) (bp₁.tailOwnerBkt (bp₁.blkMeta2 P * bp₁.K + off)) := by
  set t := bp₁.blkMeta2 P * bp₁.K + off
  by_cases hbe : bp₁.tailOwnerBkt t = b
  · rw [hbe, Function.update_self]
    rw [hbe] at hlt' htr
    have hne_k : circOffset (6 * bp₁.K) (bp₁.head b) (bp₁.tailOwnerRing t) ≠ bp₁.r b - 1 :=
      fun hke => by
        have hrk_eq : bp₁.tailOwnerRing t = (bp₁.head b + (bp₁.r b - 1)) % (6 * bp₁.K) := by
          rw [← hke, add_circOffset_mod hrko]
        have hp_t : bp₁.physOfTail t = bp₁.effBlk P off * bp₁.K + off := by
          unfold physOfTail
          dsimp only [t]
          rw [Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff,
            (hv₁.tbAlloc.tb_fwd P hP htag).2]
        rw [← htr, hrk_eq, hphys_end] at hp_t
        omega
    omega
  · update_simp using hlt'

private theorem Balanced.rem_zero_low_shift {bp : BlockPoolState} (hbal : bp.Balanced)
    (hrem0 : bp.rem = 0) :
    (∀ P < bp.bFull, bp.blkTag P ≠ 0 → P + 2 ≤ bp.bFull - 1) ∧
    (bp.topSwapAct = 1 →
      bp.topSwapSrc + 2 ≤ bp.bFull - 1 ∧ bp.topSwapDst + 2 ≤ bp.bFull - 1) := by
  have hclean2 := hbal.core.topDebt_eq_zero_iff.mp (by
    have := hbal.debt_le
    omega)
  refine ⟨fun P hP htag => ?_, fun ha => ?_⟩
  · have := hbal.low_blk P hP htag
    exact if hge2 : 2 ≤ bp.bFull then
        have hne : P ≠ bp.bFull - 2 := fun he => htag (he ▸ (hclean2 hge2).1)
        by omega
      else by omega
  · obtain ⟨hs2, hd2⟩ := hbal.low_swap ha
    exact if hge2 : 2 ≤ bp.bFull then
        have ⟨hs_ne, hd_ne⟩ := (hclean2 hge2).2 ha
        ⟨by omega, by omega⟩
      else ⟨by omega, by omega⟩

private structure CommitPopFrame (bp₁ bp' : BlockPoolState) (b : ℕ) : Prop where
  M : bp'.M = bp₁.M
  K : bp'.K = bp₁.K
  maxSlabs : bp'.maxSlabs = bp₁.maxSlabs
  nSide : bp'.nSide = bp₁.nSide - 1
  q : bp'.q = bp₁.q
  r : bp'.r = Function.update bp₁.r b (bp₁.r b - 1)
  head : bp'.head = bp₁.head
  actCode : bp'.actCode = bp₁.actCode
  actBlk : bp'.actBlk = bp₁.actBlk
  slabOf : bp'.slabOf = bp₁.slabOf
  tailRing : bp'.tailRing = bp₁.tailRing
  blkTag : bp'.blkTag = bp₁.blkTag
  blkMeta2 : bp'.blkMeta2 = bp₁.blkMeta2
  tbPhysBlk : bp'.tbPhysBlk = bp₁.tbPhysBlk
  tailOwnerBkt : bp'.tailOwnerBkt = bp₁.tailOwnerBkt
  tailOwnerRing : bp'.tailOwnerRing = bp₁.tailOwnerRing
  topSwapAct : bp'.topSwapAct = bp₁.topSwapAct
  topSwapSrc : bp'.topSwapSrc = bp₁.topSwapSrc
  topSwapDst : bp'.topSwapDst = bp₁.topSwapDst
  topSwapCur : bp'.topSwapCur = bp₁.topSwapCur
  bFull_rem_eq : bp'.bFull * bp₁.K + bp'.rem = bp₁.nSide - 1
  bFull_le : bp'.bFull ≤ bp₁.bFull
  bFull_cases :
    (0 < bp₁.rem ∧ bp'.bFull = bp₁.bFull ∧ bp'.rem = bp₁.rem - 1) ∨
    (bp₁.rem = 0 ∧ bp'.bFull = bp₁.bFull - 1 ∧ bp'.rem = bp₁.K - 1)
  blkMeta1_ne0 : ∀ P, bp₁.blkTag P ≠ 0 → bp'.blkMeta1 P = bp₁.blkMeta1 P
  low_lt : ∀ P < bp₁.bFull, bp₁.blkTag P ≠ 0 → P < bp'.bFull
  effBlk_top : ∀ o, bp₁.effBlk bp'.bFull o = bp'.bFull
  front : ∀ P off, off < bp₁.K → P ≤ bp'.bFull → (P < bp'.bFull ∨ off < bp'.rem) →
    (P < bp₁.bFull ∨ off < bp₁.rem) ∧ bp₁.effBlk P off * bp₁.K + off < bp₁.nSide - 1
  unresTb : bp'.UnresTbInv
  blkTag_top : bp'.blkTag bp'.bFull = 0
  low_blk : ∀ P < bp'.bFull, bp'.blkTag P ≠ 0 → P + 2 ≤ bp'.bFull
  low_swap : bp'.topSwapAct = 1 →
    bp'.topSwapSrc + 2 ≤ bp'.bFull ∧ bp'.topSwapDst + 2 ≤ bp'.bFull
  topSwap_valid : bp'.topSwapAct = 1 → bp'.topSwapCur < bp'.K ∧ bp'.topSwapSrc < bp'.bFull ∧
    bp'.topSwapDst < bp'.bFull ∧ bp'.blkTag bp'.topSwapDst = 0 ∧
    bp'.topSwapSrc ≠ bp'.topSwapDst
  debt_le : bp'.CoreValid → bp'.topDebt ≤ 16 * bp'.rem + 16

private theorem CommitPopFrame.actCur {bp₁ bp' : BlockPoolState} {b : ℕ}
    (hf : CommitPopFrame bp₁ bp' b) (x : ℕ) : bp'.actCur x = bp₁.actCur x :=
  actCur_of_eq hf.K (congrFun hf.actCode x)

private theorem CommitPopFrame.bktCount_b {bp₁ bp' : BlockPoolState} {b : ℕ}
    (hf : CommitPopFrame bp₁ bp' b) (hr_pos : 1 ≤ bp₁.r b) :
    bp'.bktCount b = bp₁.bktCount b - 1 := by
  unfold bktCount
  rw [hf.q, hf.K, hf.r, Function.update_self]
  omega

private theorem CommitPopFrame.bktCount_ne {bp₁ bp' : BlockPoolState} {b b' : ℕ}
    (hf : CommitPopFrame bp₁ bp' b) (hne : b' ≠ b) : bp'.bktCount b' = bp₁.bktCount b' := by
  unfold bktCount
  rw [hf.q, hf.K, hf.r, Function.update_of_ne hne]

private theorem CommitPopFrame.toPhys {bp₁ bp' : BlockPoolState} {b : ℕ}
    (hf : CommitPopFrame bp₁ bp' b) (b' loc' : ℕ) : bp'.toPhys b' loc' = bp₁.toPhys b' loc' := by
  unfold BlockPoolState.toPhys physOfTail effBlk
  rw [hf.q, hf.K, hf.slabOf, hf.actCur, hf.actBlk, hf.head, hf.tailRing, hf.tbPhysBlk,
    hf.topSwapAct, hf.topSwapCur, hf.topSwapSrc, hf.topSwapDst]

private theorem commitPopBktBack_frame {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    (b : ℕ) (hn_pos : 0 < bp₁.nSide) :
    CommitPopFrame bp₁ (bp₁.commitPopBktBack b) b := by
  have hv₁ := hbal₁.core
  have hK := hv₁.K_pos
  have mk_front {bf' rm' : ℕ} (hns : bf' * bp₁.K + rm' = bp₁.nSide - 1)
      (hdom_sub : ∀ P off, P ≤ bf' → (P < bf' ∨ off < rm') → P < bp₁.bFull ∨ off < bp₁.rem)
      (heff_lt : ∀ P off, P < bf' → bp₁.effBlk P off < bf')
      (heff_top : ∀ o, bp₁.effBlk bf' o = bf') :
      ∀ P off, off < bp₁.K → P ≤ bf' → (P < bf' ∨ off < rm') →
        (P < bp₁.bFull ∨ off < bp₁.rem) ∧ bp₁.effBlk P off * bp₁.K + off < bp₁.nSide - 1 :=
    fun P off hoff hP hdom => ⟨hdom_sub P off hP hdom, by
      rw [← hns]
      by_cases hPl : P < bf'
      · stride_omega [heff_lt P off hPl]
      · rw [show P = bf' by omega, heff_top]
        have := hdom.resolve_left hPl
        omega⟩
  unfold commitPopBktBack
  dsimp only
  split_ifs with hrem
  · set bp' : BlockPoolState :=
      { bp₁ with nSide := bp₁.nSide - 1, r := Function.update bp₁.r b (bp₁.r b - 1) }
    have hbr' : bp'.bFull = bp₁.bFull ∧ bp'.rem = bp₁.rem - 1 := by
      simp only [bFull, rem, bp']
      unfold rem at hrem
      exact ⟨by stride_omega, by stride_omega⟩
    have hdebt_eq := topDebt_eq_of_same_meta hbr'.1 rfl rfl rfl rfl rfl rfl rfl fun _ _ => rfl
    exact
      { M := rfl, K := rfl, maxSlabs := rfl, nSide := rfl, q := rfl, r := rfl, head := rfl
        actCode := rfl, actBlk := rfl, slabOf := rfl, tailRing := rfl, blkTag := rfl
        blkMeta2 := rfl, tbPhysBlk := rfl, tailOwnerBkt := rfl, tailOwnerRing := rfl
        topSwapAct := rfl, topSwapSrc := rfl, topSwapDst := rfl, topSwapCur := rfl
        bFull_rem_eq := Nat.div_add_mod' .., bFull_le := hbr'.1.le
        bFull_cases := Or.inl ⟨hrem, hbr'.1, hbr'.2⟩, blkMeta1_ne0 := fun _ _ => rfl
        low_lt := fun _ hP _ => hbr'.1.symm ▸ hP
        effBlk_top := fun o => hbr'.1.symm ▸ hv₁.effBlk_bFull o
        front := mk_front (Nat.div_add_mod' ..)
          (fun _ _ _ hd => (hbr'.1 ▸ hbr'.2 ▸ hd).imp id (by omega))
          (fun _ o hPl => hbr'.1.symm ▸ hv₁.effBlk_lt_bFull (hbr'.1 ▸ hPl) o)
          (fun o => hbr'.1.symm ▸ hv₁.effBlk_bFull o)
        unresTb := hv₁.unresTb_of_same rfl hbr'.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        blkTag_top := hbr'.1.symm ▸ hv₁.blkTag_top
        low_blk := fun P hP ht => hbr'.1.symm ▸ hbal₁.low_blk P (hbr'.1 ▸ hP) ht
        low_swap := fun ha => hbr'.1.symm ▸ hbal₁.low_swap ha
        topSwap_valid := fun ha => hbr'.1.symm ▸ hv₁.topSwap_valid ha
        debt_le := fun _ => hdebt_eq.symm ▸ hbr'.2.symm ▸ by
          have := hbal₁.debt_le
          omega }
  · have hrem0 : bp₁.rem = 0 := by omega
    obtain ⟨hBf_pos, hP0, hP_eff, hns⟩ := hbal₁.rem_zero_top_block hn_pos hrem0
    obtain ⟨hshift_blk, hshift_swap⟩ := hbal₁.rem_zero_low_shift hrem0
    set bp' : BlockPoolState :=
      { (bp₁.freeTb (bp₁.blkMeta2 bp₁.bFull)).unresRemoveAt (bp₁.blkMeta1 (bp₁.bFull - 1)) with
        nSide := bp₁.nSide - 1, r := Function.update bp₁.r b (bp₁.r b - 1) }
    change CommitPopFrame bp₁ bp' b
    have hbr' : bp'.bFull = bp₁.bFull - 1 ∧ bp'.rem = bp₁.K - 1 := by
      simp only [bFull, rem, bp', unresRemoveAt, freeTb, hns]
      exact ⟨Nat.mul_add_div_of_lt _ (by omega), Nat.mul_add_mod_of_lt (by omega)⟩
    obtain ⟨hidx_lt, hidx_eq⟩ := hv₁.unres_bwd (bp₁.bFull - 1) (by omega) hP0
    obtain ⟨hu_f, hu_b⟩ := hv₁.unresRemoveAt_unres (bp' := bp') hidx_lt rfl rfl (fun _ _ _ => rfl)
      fun P => by
        rw [hbr'.1, hidx_eq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2, by omega⟩, fun ⟨h1, h2, h3⟩ => ⟨by omega, h2⟩⟩
    have htb_inv := hv₁.freeTb_inv (bp' := bp') (P_out := bp₁.bFull) le_rfl (Or.inl hv₁.blkTag_top)
      rfl rfl rfl rfl rfl (fun _ _ _ => rfl) fun P => by
        rw [hbr'.1]
        exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2, by omega⟩, fun ⟨h1, h2, h3⟩ => ⟨by omega, h2⟩⟩
    exact
      { M := rfl, K := rfl, maxSlabs := rfl, nSide := rfl, q := rfl, r := rfl, head := rfl
        actCode := rfl, actBlk := rfl, slabOf := rfl, tailRing := rfl, blkTag := rfl
        blkMeta2 := rfl, tbPhysBlk := rfl, tailOwnerBkt := rfl, tailOwnerRing := rfl
        topSwapAct := rfl, topSwapSrc := rfl, topSwapDst := rfl, topSwapCur := rfl
        bFull_rem_eq := Nat.div_add_mod' .., bFull_le := by omega
        bFull_cases := Or.inr ⟨hrem0, hbr'.1, hbr'.2⟩
        blkMeta1_ne0 := fun _ hne0 => hv₁.unresRemoveAt_blkMeta1_ne0 hne0
        low_lt := fun P hP hne => hbr'.1.symm ▸
          Nat.lt_sub_of_add_lt ((Nat.lt_succ_self _).trans_le (hbal₁.low_blk P hP hne))
        effBlk_top := fun o => hbr'.1.symm ▸ hP_eff o
        front := mk_front (Nat.div_add_mod' ..) (fun _ _ hP _ => Or.inl (by omega))
          (fun P off hPl => by
            unfold effBlk
            split_ifs with ha
            · have := hbal₁.low_swap ha.1
              rw [Equiv.swap_apply_def]
              split_ifs <;> omega
            · exact hPl)
          (fun o => hbr'.1.symm ▸ hP_eff o)
        unresTb := ⟨hu_f, hu_b, htb_inv⟩, blkTag_top := hbr'.1.symm ▸ hP0
        low_blk := fun P hP ht => hbr'.1.symm ▸ hshift_blk P (by omega) ht
        low_swap := fun ha => hbr'.1.symm ▸ hshift_swap ha
        topSwap_valid := fun ha =>
          let ⟨a1, _, _, a4, a5⟩ := hv₁.topSwap_valid ha
          let ⟨hs, hd⟩ := hshift_swap ha
          ⟨a1, hbr'.1.symm ▸ (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans_le hs,
            hbr'.1.symm ▸ (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans_le hd, a4, a5⟩
        debt_le := fun hcv' => by
          have := hcv'.topDebt_le_three_K
          have hK' : bp'.K = bp₁.K := rfl
          omega }

private theorem Balanced.commitPopBktBack_tailInv {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b) (hn_pos : 0 < bp₁.nSide)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    (bp₁.commitPopBktBack b).TailInv := by
  have hv₁ := hbal₁.core
  obtain ⟨hr_pos, _, hphys_end⟩ := pop_physOfTail_end hbal₁ hb hcnt htp_end
  have hf := commitPopBktBack_frame hbal₁ b hn_pos
  set bp' := bp₁.commitPopBktBack b
  have htp_lt := pop_toPhys_lt hv₁ hb hcnt htp_end (hf.bktCount_b hr_pos)
    (fun _ => hf.bktCount_ne) hf.toPhys
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · rw [hf.M] at hb'
    rw [hf.actCur] at hge
    rw [hf.r] at hlt
    dsimp only
    rw [hf.M, hf.K, hf.head, hf.tailRing, hf.tbPhysBlk, hf.blkMeta2, hf.blkTag,
      hf.tailOwnerBkt, hf.tailOwnerRing]
    have hk_old : k < bp₁.r b' := by grind [Function.update_apply]
    have htf := hv₁.tail_fwd b' hb' k hge hk_old
    set t' := bp₁.tailRing b' ((bp₁.head b' + k) % (6 * bp₁.K))
    set Pt := bp₁.tbPhysBlk (t' / bp₁.K)
    have hPt_le : Pt ≤ bp'.bFull := by
      rcases hf.bFull_cases with ⟨_, hBf', _⟩ | ⟨hrem0, hBf', _⟩
      · exact hBf'.symm ▸ htf.2.1
      · dsimp only [Pt, t']
        rcases htf.2.2.2.1 with ⟨_, hPl | hrm⟩ | ⟨hPl, _, _⟩ <;> omega
    refine ⟨htf.1, hPt_le, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
    rcases htf.2.2.2.1 with ⟨h0, _⟩ | ⟨hPl, h2, hgm⟩
    · refine Or.inl ⟨h0, ?_⟩
      by_cases hp_top : Pt = bp'.bFull
      · right
        have hloc_lt : bp₁.q b' * bp₁.K + k < bp'.bktCount b' := by
          simp only [bktCount, hf.q, hf.K, hf.r]
          omega
        have hp_lt := (htp_lt b' hb' (bp₁.q b' * bp₁.K + k) hloc_lt).2
        rw [hf.toPhys, bp₁.toPhys_tailRing hge] at hp_lt
        change bp₁.effBlk Pt (t' % bp₁.K) * bp₁.K + t' % bp₁.K < _ at hp_lt
        rw [hp_top, hf.effBlk_top, ← hf.bFull_rem_eq] at hp_lt
        omega
      · exact Or.inl (by omega)
    · have h2_ne : bp₁.blkTag Pt ≠ 0 := h2 ▸ by decide
      rw [hf.blkMeta1_ne0 Pt h2_ne, hf.actCur]
      exact Or.inr ⟨hf.low_lt Pt hPl h2_ne, h2, hgm⟩
  · rw [hf.K] at hoff
    rw [hf.blkTag] at hor
    dsimp only
    rw [hf.M, hf.K, hf.head, hf.tailRing, hf.blkMeta2, hf.tailOwnerBkt, hf.tailOwnerRing,
      hf.actCur, hf.r]
    have hor_old : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hge⟩ =>
        ⟨h2, by rwa [hf.blkMeta1_ne0 P (h2 ▸ by decide), hf.actCur] at hge⟩
    obtain ⟨hdom_old, hlt_end⟩ := hf.front P off hoff hP hdom
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ :=
      hv₁.tail_bwd P (hP.trans hf.bFull_le) off hoff hdom_old hor_old
    exact ⟨hbo, hrko, hge,
      pop_tail_k_lt_pred hv₁ (hP.trans hf.bFull_le) hoff (hor_old.imp id And.left) hphys_end hlt_end
        hrko hlt' htr, htr⟩

private theorem Balanced.commitPopBktBack_coreValid {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b) (hn_pos : 0 < bp₁.nSide)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    (bp₁.commitPopBktBack b).CoreValid := by
  have hv₁ := hbal₁.core
  obtain ⟨_, hr_lt, _, _, _⟩ := hv₁.bkt_bounds b hb
  obtain ⟨_, hcur_le_rm1, _⟩ := pop_physOfTail_end hbal₁ hb hcnt htp_end
  have hf := commitPopBktBack_frame hbal₁ b hn_pos
  exact hv₁.of_r_update hf.M hf.K hf.maxSlabs hf.q hf.head hf.actCode hf.actBlk hf.slabOf
    hf.topSwapAct
    ⟨by
      rw [hf.r, Function.update_self]
      omega,
     by
      rw [hf.r, Function.update_self]
      exact hcur_le_rm1⟩
    (fun _ hne => by rw [hf.r, Function.update_of_ne hne])
    (fun P hP => hf.blkTag.symm ▸ hv₁.blkTag_lt P (lt_of_lt_of_le hP hf.bFull_le))
    hf.blkTag_top hf.unresTb
    (fun P hP hne => ⟨hf.low_lt P hP hne, congrFun hf.blkTag P, hf.blkMeta1_ne0 P hne,
      congrFun hf.blkMeta2 P⟩)
    (fun P hP hne => ⟨lt_of_lt_of_le hP hf.bFull_le, by rwa [hf.blkTag] at hne⟩)
    hf.topSwap_valid (hbal₁.commitPopBktBack_tailInv hb hcnt hn_pos htp_end)

/-- Stage 2 pop-back contract: `commitPopBktBack` transitions `Balanced` (after `prepPopBktBack`
placed the back element at `nSide - 1`) to `StepInv b 16`, decrements `nSide` and `bktCount b` by
`1`, bounds `topDebt ≤ 16 * rem + 16`, and preserves remaining `toPhys` values `< nSide - 1`. -/
theorem Balanced.commitPopBktBack_spec {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    let bp' := bp₁.commitPopBktBack b
    bp'.StepInv b 16 ∧ bp'.M = bp₁.M ∧ bp'.K = bp₁.K ∧ bp'.maxSlabs = bp₁.maxSlabs ∧
    bp'.nSide = bp₁.nSide - 1 ∧ bp'.bktCount b = bp₁.bktCount b - 1 ∧
    (∀ b' ≠ b, bp'.bktCount b' = bp₁.bktCount b') ∧
    bp'.topDebt ≤ 16 * bp'.rem + 16 ∧
    (∀ b' < bp₁.M, ∀ loc' < bp'.bktCount b',
      bp'.toPhys b' loc' = bp₁.toPhys b' loc' ∧ bp'.toPhys b' loc' < bp₁.nSide - 1) := by
  have hv₁ := hbal₁.core
  have hn_pos : 0 < bp₁.nSide := hv₁.nSide_pos_of_bktCount_pos hb hcnt
  obtain ⟨hr_pos, _, _⟩ := pop_physOfTail_end hbal₁ hb hcnt htp_end
  have hf := commitPopBktBack_frame hbal₁ b hn_pos
  have hcv' := hbal₁.commitPopBktBack_coreValid hb hcnt hn_pos htp_end
  have hsi' := hbal₁.stepInv16_of_r_update hcv' hf.M hf.K hf.maxSlabs hf.q hf.actCode
    (fun _ hne => by rw [hf.r, Function.update_of_ne hne])
    ((hf.bktCount_b hr_pos).symm ▸ (Nat.sub_le _ 1).trans (hbal₁.bktCount_le b hb))
    (fun _ => hf.bktCount_ne)
    (fun _ => pop_bktHyst16 hbal₁ hb _ (congrFun hf.actCode b) hf.K (congrFun hf.q b)
      (by rw [hf.r, Function.update_self]))
    hf.low_blk hf.low_swap
  exact ⟨hsi', hf.M, hf.K, hf.maxSlabs, hf.nSide, hf.bktCount_b hr_pos, fun _ => hf.bktCount_ne,
    hf.debt_le hcv', pop_toPhys_lt hv₁ hb hcnt htp_end (hf.bktCount_b hr_pos)
      (fun _ => hf.bktCount_ne) hf.toPhys⟩

private theorem StepInv.toBalanced {bp : BlockPoolState} {b : ℕ}
    (hsi : bp.StepInv b 0) (hdebt : bp.topDebt ≤ 16 * bp.rem) :
    bp.Balanced :=
  { core := hsi.core
    bktCount_le := hsi.bktCount_le
    hyst := fun b' hb' =>
      if he : b' = b then he ▸ hsi.hyst_tick (he ▸ hb')
      else hsi.hyst_other b' hb' he
    low_blk := hsi.low_blk
    low_swap := hsi.low_swap
    debt_le := hdebt }

/-- Complete deamortized bucket append: binds physical slot `bp.nSide` to bucket `b` and runs `16`
bucket rebalance ticks, emitting the resulting `PhysSwap` list. -/
def stepAppend (bp : BlockPoolState) (b : ℕ) : BlockPoolState × List PhysSwap :=
  runBktTicks b 16 (bp.rawPostAppend b)

/-- Staging equation expanding `stepAppend` into `rawPostAppend` followed by `16` bucket ticks. -/
theorem stepAppend_eq (bp : BlockPoolState) (b : ℕ) :
    bp.stepAppend b = runBktTicks b 16 (bp.rawPostAppend b) := by
  unfold stepAppend
  rfl

/-- End-to-end `Balanced` specification for `stepAppend`: restores `Balanced` with at most `16`
physical swaps `< bp.nSide + 1`, preserves `M`, `K`, and `maxSlabs`, binds `(b, bp.bktCount b)` to
the newly appended payload at `bp.nSide`, and preserves every previously live lookup across
`applySwaps res.2`. -/
theorem Balanced.stepAppend_spec {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) (hcap : bp.bktCount b < bp.maxSlabs * bp.K) :
    let res := bp.stepAppend b
    res.1.Balanced ∧ res.1.M = bp.M ∧ res.1.K = bp.K ∧ res.1.maxSlabs = bp.maxSlabs ∧
    res.1.nSide = bp.nSide + 1 ∧ res.1.bktCount b = bp.bktCount b + 1 ∧
    (∀ b' ≠ b, res.1.bktCount b' = bp.bktCount b') ∧
    res.2.length ≤ 16 ∧ (∀ sw ∈ res.2, sw.p₁ < bp.nSide + 1 ∧ sw.p₂ < bp.nSide + 1) ∧
    (∀ {α : Type*} (arr : ℕ → α),
      applySwaps res.2 arr (res.1.toPhys b (bp.bktCount b)) = arr bp.nSide ∧
      ∀ b' < bp.M, ∀ loc' < bp.bktCount b',
        applySwaps res.2 arr (res.1.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  obtain ⟨hsi0, hM0, hK0, hms0, hn0, hbc_b0, hbc_ne0, hdebt0, htp_new0, htp_old0⟩ :=
    hbal.rawPostAppend_spec hb hcap
  have hrun := hsi0.runBktTicks_spec 16 (hM0.symm ▸ hb)
  unfold stepAppend
  rcases heq : runBktTicks b 16 (bp.rawPostAppend b) with ⟨bp', sws⟩
  rw [heq] at hrun
  obtain ⟨hsi', hM', hK', hms', hn', hbc', hdebt', hlen', hsw', harr'⟩ := hrun
  have hrem_eq : bp'.rem = (bp.rawPostAppend b).rem := by simp only [rem, hn', hK']
  refine ⟨hsi'.toBalanced (hrem_eq.symm ▸ hdebt'.trans hdebt0), hM'.trans hM0, hK'.trans hK0,
    hms'.trans hms0, hn'.trans hn0, (hbc' b).trans hbc_b0,
    fun b' hne => (hbc' b').trans (hbc_ne0 b' hne), hlen', fun sw hm => hn0 ▸ hsw' sw hm,
    fun arr => ⟨(harr' arr b (bp.bktCount b) (hM0.symm ▸ hb)
        (hbc_b0.symm ▸ Nat.lt_succ_self _)).trans (congrArg arr htp_new0),
      fun b' hb' loc' hloc' =>
        have hlt : loc' < (bp.rawPostAppend b).bktCount b' := by
          by_cases he : b' = b
          · subst he
            exact hbc_b0.symm ▸ Nat.lt_succ_of_lt hloc'
          · exact (hbc_ne0 b' he).symm ▸ hloc'
        (harr' arr b' loc' (hM0.symm ▸ hb') hlt).trans (congrArg arr (htp_old0 b' hb' loc' hloc'))⟩⟩

/-- Complete deamortized bucket pop-back: moves the back element of bucket `b` to physical slot
`bp.nSide - 1`, shrinks `nSide` by `1`, and runs `16` bucket rebalance ticks followed by `16`
top-boundary cleaning ticks. -/
def stepPopBack (bp : BlockPoolState) (b : ℕ) : BlockPoolState × List PhysSwap :=
  let (bp₁, osw₀) := bp.prepPopBktBack b
  let (bp₂, sws₁) := runBktTicks b 16 (bp₁.commitPopBktBack b)
  let (bp₃, sws₂) := runTopCleanTicks 16 bp₂
  (bp₃, osw₀.toList ++ sws₁ ++ sws₂)

/-- Staging equation expanding `stepPopBack` into `prepPopBktBack`, `commitPopBktBack`, `16` bucket
ticks, and `16` top-boundary cleaning ticks. -/
theorem stepPopBack_eq (bp : BlockPoolState) (b : ℕ) :
    bp.stepPopBack b =
      let (bp₁, osw₀) := bp.prepPopBktBack b
      let (bp₂, sws₁) := runBktTicks b 16 (bp₁.commitPopBktBack b)
      let (bp₃, sws₂) := runTopCleanTicks 16 bp₂
      (bp₃, osw₀.toList ++ sws₁ ++ sws₂) := by
  unfold stepPopBack
  rfl

/-- End-to-end `Balanced` specification for `stepPopBack`: restores `Balanced` with at most `33`
physical swaps `< bp.nSide`, preserves `M`, `K`, and `maxSlabs`, preserves every remaining lookup
across `applySwaps res.2`, and leaves the popped item at physical slot `bp.nSide - 1`. -/
theorem Balanced.stepPopBack_spec {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) (hcnt : 0 < bp.bktCount b) :
    let res := bp.stepPopBack b
    res.1.Balanced ∧ res.1.M = bp.M ∧ res.1.K = bp.K ∧ res.1.maxSlabs = bp.maxSlabs ∧
    0 < bp.nSide ∧ res.1.nSide = bp.nSide - 1 ∧ res.1.bktCount b = bp.bktCount b - 1 ∧
    (∀ b' ≠ b, res.1.bktCount b' = bp.bktCount b') ∧
    res.2.length ≤ 33 ∧ (∀ sw ∈ res.2, sw.p₁ < bp.nSide ∧ sw.p₂ < bp.nSide) ∧
    (∀ {α : Type*} (arr : ℕ → α),
      applySwaps res.2 arr (bp.nSide - 1) = arr (bp.toPhys b (bp.bktCount b - 1)) ∧
      ∀ b' < bp.M, ∀ loc' < res.1.bktCount b',
        applySwaps res.2 arr (res.1.toPhys b' loc') = arr (bp.toPhys b' loc')) := by
  have hprep := hbal.prepPopBktBack_spec hb hcnt
  unfold stepPopBack
  rcases hp : bp.prepPopBktBack b with ⟨bp₁, osw₀⟩
  rw [hp] at hprep
  obtain ⟨hbal₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hn_pos, htp_end, hsw₀, harr₀⟩ := hprep
  obtain ⟨hsi0, hM0, hK0, hms0, hn0, hbc_b0, hbc_ne0, hdebt0, htp0⟩ :=
    hbal₁.commitPopBktBack_spec (hM₁.symm ▸ hb) (hbc₁ b ▸ hcnt) (hbc₁ b ▸ hn₁ ▸ htp_end)
  have hb_run := hsi0.runBktTicks_spec 16 (hM0.symm ▸ hM₁.symm ▸ hb)
  rcases h1 : runBktTicks b 16 (bp₁.commitPopBktBack b) with ⟨bp₂, sws₁⟩
  rw [h1] at hb_run
  obtain ⟨hsi₂, hM₂, hK₂, hms₂, hn₂, hbc₂, hdebt₂, hlen₁, hsw₁, harr₁⟩ := hb_run
  have hc_run := hsi₂.runTopCleanTicks_spec 16
  rcases h2 : runTopCleanTicks 16 bp₂ with ⟨bp₃, sws₂⟩
  rw [h2] at hc_run
  obtain ⟨hsi₃, hM₃, hK₃, hms₃, hn₃, hbc₃, hdebt₃, hlen₂, hsw₂, harr₂⟩ := hc_run
  simp only [h1, h2]
  have hrem_eq : bp₃.rem = (bp₁.commitPopBktBack b).rem :=
    congrArg₂ Nat.mod (hn₃.trans hn₂) (hK₃.trans hK₂)
  have hsw1_lt : ∀ sw ∈ sws₁, sw.p₁ < bp.nSide - 1 ∧ sw.p₂ < bp.nSide - 1 :=
    fun sw hm => hn₁ ▸ hn0 ▸ hsw₁ sw hm
  have hsw2_lt : ∀ sw ∈ sws₂, sw.p₁ < bp.nSide - 1 ∧ sw.p₂ < bp.nSide - 1 :=
    fun sw hm => hn₁ ▸ hn0 ▸ hn₂ ▸ hsw₂ sw hm
  refine ⟨hsi₃.toBalanced (by grind),
    by rw [hM₃, hM₂, hM0, hM₁], by rw [hK₃, hK₂, hK0, hK₁], by rw [hms₃, hms₂, hms0, hms₁],
    hn_pos, by rw [hn₃, hn₂, hn0, hn₁], by rw [hbc₃ b, hbc₂ b, hbc_b0, hbc₁ b],
    fun b' hne => by rw [hbc₃ b', hbc₂ b', hbc_ne0 b' hne, hbc₁ b'],
    by
      have := Option.length_toList_le (o := osw₀)
      grind [List.length_append],
    fun sw hm => by
      simp only [List.mem_append, Option.mem_toList] at hm
      rcases hm with (h0 | h1') | h3
      · exact hsw₀ sw h0
      · have := hsw1_lt sw h1'
        omega
      · have := hsw2_lt sw h3
        omega,
    fun arr => ⟨?_, fun b' hb' loc' hloc' => ?_⟩⟩
  · rw [applySwaps_append, applySwaps_append,
      applySwaps_of_ne sws₂ _ (fun s hs => ⟨ne_of_gt (hsw2_lt s hs).1, ne_of_gt (hsw2_lt s hs).2⟩),
      applySwaps_of_ne sws₁ _ (fun s hs => ⟨ne_of_gt (hsw1_lt s hs).1, ne_of_gt (hsw1_lt s hs).2⟩),
      ← htp_end]
    exact harr₀ arr b (bp.bktCount b - 1) hb (by omega)
  · rw [applySwaps_append, applySwaps_append]
    have hloc0 : loc' < (bp₁.commitPopBktBack b).bktCount b' := hbc₂ b' ▸ hbc₃ b' ▸ hloc'
    have hloc_old : loc' < bp.bktCount b' := by
      by_cases he : b' = b
      · subst he
        rw [hbc_b0, hbc₁ b'] at hloc0
        omega
      · rw [hbc_ne0 b' he, hbc₁ b'] at hloc0
        exact hloc0
    exact (harr₂ _ b' loc' (hM₂.symm ▸ hM0.symm ▸ hM₁.symm ▸ hb') (hbc₃ b' ▸ hloc')).trans
      ((harr₁ _ b' loc' (hM0.symm ▸ hM₁.symm ▸ hb') hloc0).trans
        ((htp0 b' (hM₁.symm ▸ hb') loc' hloc0).1 ▸ harr₀ arr b' loc' hb' hloc_old))

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
