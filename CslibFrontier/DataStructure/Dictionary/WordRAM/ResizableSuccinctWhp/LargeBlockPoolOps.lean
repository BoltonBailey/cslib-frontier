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

private theorem blkWork_of_tag1 {bp : BlockPoolState} {P : ℕ} (ht1 : bp.blkTag P = 1) :
    bp.blkWork P = bp.K := by
  rw [blkWork, ht1, ite_eq_right (by decide), ite_eq_left rfl]

private theorem blkWork_of_tag2 {bp : BlockPoolState} {P : ℕ} (ht2 : bp.blkTag P = 2) :
    bp.blkWork P = if bp.K < bp.actCode (bp.blkMeta1 P) then bp.actCur (bp.blkMeta1 P)
      else (bp.K - bp.actCur (bp.blkMeta1 P)) + bp.K := by
  rw [blkWork, ht2, ite_eq_right (by decide), ite_eq_right (by decide)]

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
    (htsd : bp'.topSwapDst = bp.topSwapDst := by rfl) :
    bp'.StepInv b t' :=
  { core := hcv', t_le := ht', hyst_tick := hh_b
    bktCount_le := fun b' hb' => by
      rw [hM] at hb'
      rw [hbc b', hms, hK]
      exact hsi.bktCount_le b' hb'
    hyst_other := fun b' hb' hne => hh_oth b' (hM ▸ hb') hne
    low_blk := fun P hP htag => hBf.symm ▸ hlow_b P (hBf ▸ hP) htag
    low_swap := fun ha => by
      rw [hBf, htss, htsd]
      exact hsi.low_swap (htsa ▸ ha) }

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
  · have hcur_b : bp.actCur b = bp.actCode b - 1 := by
      rw [actCur_of_val rfl, ite_eq_right hc_ne, ite_eq_left hcK]
    dsimp only
    rw [actStepOne_promote_fst hc_ne hcK (hcur_lt_r hcK)]
    set bp₁ := (bp.swapTailCoords
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))).1
    have huf := bp.swapTailCoords_unchanged
      (bp.tailRing b ((bp.head b + (bp.actCode b - 1)) % (6 * bp.K)))
      (bp.blkMeta2 (bp.actBlk b) * bp.K + (bp.actCode b - 1))
    have hBf₁ : bp₁.bFull = bp.bFull := by
      unfold bFull
      rw [huf.nSide, huf.K]
    by_cases hmid : (bp.actCode b - 1) + 1 < bp.K
    · rw [ite_eq_left hmid]
      set bp' := promoteMidState bp₁ b
      have hac'_val : bp'.actCode b = bp.actCode b + 1 :=
        (Function.update_self ..).trans (by rw [huf.actCode])
      have hac'_b : bp'.actCur b = bp.actCur b + 1 := by
        rw [actCur_of_val hac'_val, show bp'.K = bp.K from huf.K, ite_eq_right (by omega),
          ite_eq_left (by omega), hcur_b]
        omega
      exact ⟨⟨huf.M, huf.K, huf.maxSlabs, hBf₁, huf.topSwapAct, huf.topSwapSrc, huf.topSwapDst,
          huf.topSwapCur⟩,
        fun _ h => ⟨congrFun huf.q _, congrFun huf.r _,
          (Function.update_of_ne h ..).trans (congrFun huf.actCode _)⟩,
        fun _ _ => ⟨congrFun huf.blkTag _, congrFun huf.blkMeta1 _⟩,
        Or.inl ⟨by omega, congrFun huf.r b, hac'_val, hac'_b,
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
          by
            dsimp only [promoteCommitState, freeTb]
            rw [Function.update_self, huf.r, huf.K],
          Function.update_self .., by rw [hbt', Function.update_self]⟩)⟩
  · have hc_gt : bp.K < bp.actCode b := lt_of_not_ge hcK
    have hcur_b : bp.actCur b = bp.actCode b - bp.K := by
      rw [actCur_of_val rfl, ite_eq_right hc_ne, ite_eq_right hcK]
    unfold actStepOne
    rw [ite_eq_right hc_ne, ite_eq_right hcK]
    dsimp only
    by_cases hgt1 : 1 < bp.actCode b - bp.K
    · rw [ite_eq_left hgt1]
      dsimp only
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun _ h => ⟨rfl, rfl, Function.update_of_ne h ..⟩, fun _ _ => ⟨rfl, rfl⟩,
        Or.inr (Or.inr (Or.inl ⟨by omega, rfl, Function.update_self .., ?_, hP_tag2, hP_m1⟩))⟩
      rw [actCur_of_val (Function.update_self ..), show (bp.demoteStepBase b).K = bp.K from rfl,
        ite_eq_right (by omega), ite_eq_right (by omega), hcur_b]
      omega
    · rw [ite_eq_right hgt1]
      dsimp only
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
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
  by_cases hc : bp.actCode b ≠ 0
  · rw [ite_eq_left hc]
    exact ⟨hsi, rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ _ _ => rfl⟩
  · push Not at hc
    rw [ite_eq_right (not_not.mpr hc)] at hcv_m hn_m hbc_m htp_m ⊢
    have hh_b := hsi.hyst_tick hb
    unfold BktHyst at hh_b
    rw [ite_eq_left hc] at hh_b
    by_cases hr5 : 5 * bp.K ≤ bp.r b
    · have ht16 := hh_b.1.resolve_left (by omega)
      have hp := hsi.promote_guard_of_r5 hb hc hr5
      have hpf := hv.maybeStartPromote_frame hc hp.2.2
      have ha3 := hpf.blk_add_three_le
      rw [ite_eq_left hp] at hcv_m hn_m hbc_m htp_m ⊢
      set P₀ := bp.unresStack bp.findPromoteIdx
      set s := maybeStartPromoteState bp b
      refine ⟨hsi.of_preserved hcv_m hbc_m hsi.t_le
          (fun _ => by
            simp only [BktHyst, show s.actCode b = 1 from Function.update_self ..,
              actCur, show s.K = bp.K from rfl, show s.r b = bp.r b from rfl, show 1 ≠ 0 by decide,
              show 1 ≤ bp.K by omega, ↓reduceIte, ht16.1, ht16.2]
            omega)
          (fun b' hb' hne => bktHyst_of_unchanged (bp := bp) rfl rfl rfl
            (Function.update_of_ne hne ..) (hsi.hyst_other b' hb' hne))
          (fun P hP t =>
            if e : P = P₀ then by omega else hsi.low_blk P hP (by rwa [hpf.blkTag_ne P e] at t)),
        rfl, rfl, rfl, hn_m, hbc_m, hv.topDebt_le_of_blkWork_le
          (fun _ h => by rwa [hpf.blkTag_ne _ (by omega)] at h) (fun Q hQ c =>
            (blkWork_eq_of_retag_idle (bp_m := s) hv hQ hc rfl
              (hpf.blkTag_ne Q (c.elim (fun h => by omega)
                fun ⟨h, e⟩ => e ▸ (hpf.avoids_topSwap.resolve_left h).2.symm))
              (fun t => hpf.blkMeta1_ne_zero Q (by
                rw [t]
                decide))
              fun _ e => Function.update_of_ne e ..).le),
        htp_m⟩
    · rw [ite_eq_right (fun h => hr5 h.1)] at hcv_m hn_m hbc_m htp_m ⊢
      by_cases hdem : 0 < bp.q b ∧ 2 * bp.r b ≤ 7 * bp.K
      · have ht16 := (hh_b.2 hdem.1).resolve_left (by omega)
        set P₀ := bp.slabOf b (bp.q b - 1)
        have ht1 := (hv.slab_fwd b hb (bp.q b - 1) (by omega)).2.1
        have hf := bp.allocTbFor_unchanged P₀
        rw [ite_eq_left hdem] at hcv_m hn_m hbc_m htp_m ⊢
        set s := maybeStartDemoteState bp b
        have hK_m : s.K = bp.K := hf.K
        have hBf_m : s.bFull = bp.bFull := by
          unfold bFull
          rw [hn_m, hK_m]
        have hcb : s.actCode b = 2 * bp.K := Function.update_self ..
        have hcur : s.actCur b = bp.K := by
          rw [actCur_of_val hcb, hK_m]
          split_ifs <;> omega
        have hti : ∀ P, s.blkTag P ≠ 0 → bp.blkTag P ≠ 0 := fun P h =>
          if hp : P = P₀ then by
            rw [hp, ht1]
            decide
          else by
            rwa [show s.blkTag P = bp.blkTag P from
              (Function.update_of_ne hp ..).trans (congrFun hf.blkTag P)] at h
        refine ⟨hsi.of_preserved hcv_m hbc_m hsi.t_le
            (fun _ => by
              unfold BktHyst
              rw [hcb, hcur, hK_m, show s.r b = bp.r b + bp.K from Function.update_self ..,
                ite_eq_right (by omega), ite_eq_right (by omega), ht16.1]
              omega)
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
              rw [blkWork_of_tag2 (Function.update_self ..), blkWork_of_tag1 ht1,
                show s.blkMeta1 P₀ = b from Function.update_self .., hcb, hcur, hK_m,
                ite_eq_left (by omega)]
            else blkWork_eq_of_retag_idle hv hQ hc hK_m
              ((Function.update_of_ne hp ..).trans (congrFun hf.blkTag Q))
              (fun _ => (Function.update_of_ne hp ..).trans (congrFun hf.blkMeta1 Q))
              fun _ hne => (Function.update_of_ne hne ..).trans (congrFun hf.actCode _)).le)
            hBf_m hK_m hf.topSwapAct hf.topSwapSrc hf.topSwapDst hf.topSwapCur, htp_m⟩
      · rw [ite_eq_right hdem]
        exact ⟨hsi, rfl, rfl, rfl, rfl, fun _ => rfl, le_rfl, fun _ _ _ _ => rfl⟩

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
  have hprom_q : bp_m.actCode b = bp_m.K → bp_m.q b < bp_m.maxSlabs := fun hcK =>
    hv_m.prom_q_lt_of_bktCount_le hb_m (hsi_m.bktCount_le b hb_m) (Or.inr hcK)
  have hact_spec := hv_m.actStepOne_spec hb_m hprom_q
  rcases hstep : bp_m.actStepOne b with ⟨bp', osw⟩
  rw [hstep] at hact_spec
  obtain ⟨hcv', hn', hbc', hsw', harr'⟩ := hact_spec
  have hbp'_fst : bp' = (bp_m.actStepOne b).1 := by rw [hstep]
  by_cases hc0_m : bp_m.actCode b = 0
  · have hbp'_eq : bp' = bp_m ∧ osw = none := by
      unfold actStepOne at hstep
      rw [ite_eq_left hc0_m] at hstep
      exact ⟨(Prod.mk.inj hstep).1.symm, (Prod.mk.inj hstep).2.symm⟩
    rw [show bp.bktTickOne b = (bp', osw) from hstep, hbp'_eq.1, hbp'_eq.2]
    have ht'_le : t - 1 ≤ 16 := by
      have := hsi_m.t_le
      omega
    refine ⟨{ hsi_m with t_le := ht'_le
                         hyst_tick := fun _ => hsi.bktHyst_sub_of_idle hb hc0_m },
      hM_m, hK_m, hms_m, hn_m, hbc_m, hdebt_m, fun _ h => by simp at h,
      fun arr b' loc' hb' hloc' => congrArg arr (htp_m b' hb' loc' hloc')⟩
  · rw [show bp.bktTickOne b = (bp', osw) from hstep]
    have hh_m := hsi_m.hyst_tick hb_m
    obtain ⟨hbw_step, htag_imp, hM', hK', hms', hBf', htsa', htss', htsd', htsc', hh_oth⟩ :=
      actStepOne_blkWork_and_hyst hv_m hb_m hc0_m
        (hh_m.promote_cur_lt_r hsi_m.t_le hc0_m)
    rw [← hbp'_fst] at hbw_step htag_imp hM' hK' hms' hBf' htsa' htss' htsd' htsc' hh_oth
    have hh_sub : bp'.BktHyst b (t - 1) := by
      rw [hbp'_fst]
      exact actStepOne_bktHyst hv_m hb_m hc0_m hsi_m.t_le hh_m
    have hdebt' : bp'.topDebt ≤ bp_m.topDebt :=
      hv_m.topDebt_le_of_blkWork_le (fun _ => htag_imp _)
        (fun P hP _ => by
          rw [hbw_step P hP]
          split_ifs <;> omega)
        hBf' hK' htsa' htss' htsd' htsc'
    have ht'_le : t - 1 ≤ 16 := by
      have := hsi_m.t_le
      omega
    have hsi' : bp'.StepInv b (t - 1) :=
      hsi_m.of_preserved hcv' hbc' ht'_le
        (fun _ => hh_sub) (fun b' hb' hne => hh_oth b' hne 0 (hsi_m.hyst_other b' hb' hne))
        (fun P hP htag => hsi_m.low_blk P hP (htag_imp P htag))
        hM' hK' hms' hBf' htsa' htss' htsd'
    refine ⟨hsi', hM'.trans hM_m, hK'.trans hK_m, hms'.trans hms_m, hn'.trans hn_m,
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
  have h := iterSwaps_spec.{u, 0, 0, 0, 0}
    (step := fun s => let r := step s; (r.1, r.2.toList))
    (Inv := Inv) (nextIdx := nextIdx)
    (info := fun s => (s.M, s.K, s.maxSlabs, s.bktCount))
    (vl := fun s b' => if b' < s.M then s.bktCount b' else 0)
    (ti := BlockPoolState.nSide)
    (vAt := fun s arr b' loc' => arr (s.toPhys b' loc'))
    (fun {s k} hk => by
      have hs := hstep hk
      rcases heq : step s with ⟨s₁, osw⟩
      rw [heq] at hs
      dsimp only
      obtain ⟨hinv₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hsw₁, harr₁⟩ := hs
      refine ⟨hinv₁, by rw [hM₁, hK₁, hms₁, funext hbc₁],
        funext fun b' => by rw [hM₁, hbc₁ b'], hn₁,
        Option.length_toList_le, fun sw hm => hsw₁ sw (Option.mem_toList.mp hm),
        fun arr b' loc' hloc => ?_⟩
      by_cases hb' : b' < s.M
      · rw [ite_eq_left hb'] at hloc
        exact harr₁ arr b' loc' hb' hloc
      · rw [ite_eq_right hb'] at hloc
        exact absurd hloc (Nat.not_lt_zero _))
    t hinv
  obtain ⟨hinv', hinfo', _, hn', hlen', hsw', hvirt'⟩ := h
  simp only [Prod.mk.injEq] at hinfo'
  obtain ⟨hM', hK', hms', hbc'⟩ := hinfo'
  exact ⟨hinv', hM', hK', hms', hn', congrFun hbc', hlen', hsw', fun arr b' loc' hb' hloc' =>
    hvirt' arr b' loc'
      (by
        rw [ite_eq_left hb']
        exact hloc')⟩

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
  rcases hts : bp.topSwapStepOne with ⟨bp_ts, osw_ts⟩
  rw [hts] at hcv_ts
  dsimp only
  unfold topSwapStepOne at hts
  rw [ite_eq_right (by omega : bp.topSwapAct ≠ 0)] at hts
  dsimp only at hts
  by_cases hmid : bp.topSwapCur + 1 < bp.K
  · rw [ite_eq_left hmid] at hts
    injection hts with hts_eq _
    rw [← hts_eq]
    set bp' : BlockPoolState := { bp with topSwapCur := bp.topSwapCur + 1 }
    refine ⟨{ hsi with core := { hv with
        tbAlloc := { hv.tbAlloc with }
        topSwap_valid := fun _ => ⟨hmid, hS_lt, hD_lt, hD_tag0, hSD⟩ } },
      rfl, rfl, rfl, rfl, fun _ => rfl, fun hge2 hcond => ?_⟩
    have hwork : ∀ Q, bp'.blkWork Q = bp.blkWork Q := fun _ => rfl
    have hfull : bp'.bFull = bp.bFull := rfl
    simp only [topDebt, hfull, hwork]
    dsimp only [bp']
    grind
  · rw [ite_eq_right hmid] at hts
    injection hts with hts_eq _
    rw [← hts_eq]
    set S := bp.topSwapSrc
    set D := bp.topSwapDst
    set bp' := bp.commitTopSwap
    have hf : bp.CommitTopSwapFrame bp' := hv.commitTopSwap_fields_and_unres ha1
    have hBf' : bp'.bFull = bp.bFull := by
      unfold bFull
      rw [hf.nSide, hf.K]
    have hbc' : ∀ b', bp'.bktCount b' = bp.bktCount b' := fun _ => by
      unfold bktCount
      rw [hf.q, hf.K, hf.r]
    refine ⟨{
        core := hts_eq ▸ hcv_ts, t_le := Nat.zero_le 16
        bktCount_le := fun b' hb' => by
          rw [hbc', hf.maxSlabs, hf.K]
          exact hsi.bktCount_le b' (hf.M ▸ hb')
        hyst_tick := fun hb0 => bktHyst_of_unchanged hf.K (congrFun hf.q b₀) (congrFun hf.r b₀)
          (congrFun hf.actCode b₀) (hsi.hyst_tick (hf.M ▸ hb0))
        hyst_other := fun b' hb' hne => bktHyst_of_unchanged hf.K (congrFun hf.q b')
          (congrFun hf.r b') (congrFun hf.actCode b') (hsi.hyst_other b' (hf.M ▸ hb') hne)
        low_blk := fun P hP htag => by
          rw [hBf'] at hP ⊢
          rw [hf.blkTag] at htag
          exact if ps : P = S then by
              rw [ps, Equiv.swap_apply_left, hD_tag0] at htag
              exact absurd rfl htag
            else if pd : P = D then pd ▸ hD_low
            else hsi.low_blk P hP (by rwa [Equiv.swap_apply_of_ne_of_ne ps pd] at htag)
        low_swap := fun h1 => by
          rw [hf.topSwapAct] at h1
          exact absurd h1 (by decide) },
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
  unfold topCleanOne at htc
  by_cases hlt2 : bp.bFull < 2
  · rw [ite_eq_left hlt2] at htc
    exact hsi.topClean_noop htc (hv.topDebt_eq_zero_iff.mpr fun h => absurd h (not_le_of_gt hlt2))
  · rw [ite_eq_right hlt2] at htc
    dsimp only at htc
    have hge2 : 2 ≤ bp.bFull := by omega
    set P := bp.bFull - 2
    by_cases ha1 : bp.topSwapAct = 1
    · rw [ite_eq_left ha1] at htc
      by_cases hcond : bp.topSwapSrc = P ∨ bp.topSwapDst = P ∨ bp.blkTag P ≠ 0
      · rw [ite_eq_left hcond] at htc
        obtain rfl : bp' = bp.topSwapStepOne.1 := by rw [htc]
        obtain ⟨hsi_s, hM_s, hK_s, hms_s, _, _, hdebt_s⟩ := hsi.topSwapStepOne_debt_and_inv ha1
        exact ⟨hsi_s, hM_s, hK_s, hms_s, hn', hbc', hdebt_s hge2 hcond, hsw', harr'⟩
      · rw [ite_eq_right hcond] at htc
        push Not at hcond
        exact hsi.topClean_noop htc
          (hv.topDebt_eq_zero_iff.mpr fun _ => ⟨hcond.2.2, fun _ => ⟨hcond.1, hcond.2.1⟩⟩)
    · rw [ite_eq_right ha1] at htc
      have ha0 : bp.topSwapAct = 0 := by
        have := hv.topSwap_act_le
        omega
      by_cases ht0 : bp.blkTag P = 0
      · rw [ite_eq_left ht0] at htc
        exact hsi.topClean_noop htc (hv.topDebt_eq_zero_iff.mpr fun _ => ⟨ht0, fun h => by omega⟩)
      · rw [ite_eq_right ht0] at htc
        by_cases ht2 : bp.blkTag P = 2
        · rw [ite_eq_left ht2] at htc
          obtain rfl : bp' = (bp.actStepOne (bp.blkMeta1 P)).1 := by rw [htc]
          obtain ⟨hb_P, hc_ne_P, hab_P⟩ := hv.act_bwd P (by omega) ht2
          set b_P := bp.blkMeta1 P
          have hh_bP := hh_all b_P hb_P
          obtain ⟨hbw_step, htag_imp, hM', hK', hms', hBf', htsa', htss', htsd', _, hh_oth⟩ :=
            actStepOne_blkWork_and_hyst hv hb_P hc_ne_P
              (hh_bP.promote_cur_lt_r (Nat.zero_le 16) hc_ne_P)
          have hh_all' (b' : ℕ) (hb' : b' < bp.M) : (bp.actStepOne b_P).1.BktHyst b' 0 :=
            if he : b' = b_P then he ▸ actStepOne_bktHyst hv hb_P hc_ne_P (Nat.zero_le 16) hh_bP
            else hh_oth b' he 0 (hh_all b' hb')
          exact ⟨hsi.of_preserved hcv' hbc' (Nat.zero_le 16) (fun hb0 => hh_all' b₀ (hM' ▸ hb0))
              (fun b' hb' _ => hh_all' b' hb') (fun Q hQ htag => hsi.low_blk Q hQ (htag_imp Q htag))
              hM' hK' hms' hBf' htsa' htss' htsd', hM', hK', hms', hn', hbc', by
                unfold topDebt
                rw [hBf', hK', htsa', ha0, ite_eq_right hlt2, ite_eq_right hlt2,
                  ite_eq_left rfl, ite_eq_left rfl, hbw_step P (by omega), ite_eq_left hab_P.symm],
            hsw', harr'⟩
        · have ht1 : bp.blkTag P = 1 := by
            have := hv.blkTag_lt P (by omega)
            omega
          have hs := hv.topClean_startSwap_spec hge2
            ha1 ht0 ht2 (hv.unresLen_ge_three_of_slab (by omega) ht1 hh_all)
          have hD_add3 := hs.dst_add_three_le
          set bp_s := bp.startTopSwap P (bp.unresStack bp.findTopSwapIdx)
          have hsi_s : bp_s.StepInv b₀ 0 := { hsi with core := hs.coreValid, low_swap := fun _ =>
            ⟨by
              change P + 2 ≤ bp.bFull
              omega,
            by
              change bp.unresStack bp.findTopSwapIdx + 2 ≤ bp.bFull
              omega⟩ }
          obtain rfl : bp' = bp_s.topSwapStepOne.1 := by rw [← hs.topCleanOne_eq, htc0]
          obtain ⟨hsi', hM', hK', hms', _, _, hdebt_s⟩ := hsi_s.topSwapStepOne_debt_and_inv rfl
          exact ⟨hsi', hM', hK', hms', hn', hbc', by
              rw [hdebt_s hge2 (Or.inl rfl)]
              unfold topDebt
              rw [show bp_s.bFull = bp.bFull from rfl, ite_eq_right hlt2, ite_eq_right hlt2, ha0,
                show bp_s.topSwapAct = 1 from rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
                ite_eq_left rfl, show bp_s.topSwapSrc = P from rfl, ite_eq_left rfl,
                blkWork_of_tag1 ht1]
              dsimp only [bp_s, startTopSwap]
              omega,
            hsw', harr'⟩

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

private theorem rawPostAppend_fields {bp : BlockPoolState} (hv : bp.CoreValid) (b : ℕ) :
    let bp' := bp.rawPostAppend b
    let t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
    let rk_new := (bp.head b + bp.r b) % (6 * bp.K)
    (bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧ bp'.nSide = bp.nSide + 1 ∧
      bp'.q = bp.q ∧ bp'.r = Function.update bp.r b (bp.r b + 1) ∧ bp'.head = bp.head ∧
      bp'.actCode = bp.actCode ∧ bp'.actBlk = bp.actBlk ∧ bp'.slabOf = bp.slabOf ∧
      bp'.tailRing = Function.update bp.tailRing b (Function.update (bp.tailRing b) rk_new t_new) ∧
      bp'.tailOwnerBkt = Function.update bp.tailOwnerBkt t_new b ∧
      bp'.tailOwnerRing = Function.update bp.tailOwnerRing t_new rk_new ∧
      bp'.topSwapAct = bp.topSwapAct ∧ bp'.topSwapSrc = bp.topSwapSrc ∧
      bp'.topSwapDst = bp.topSwapDst ∧ bp'.topSwapCur = bp.topSwapCur) ∧
    (bp.rem + 1 < bp.K → bp'.bFull = bp.bFull ∧ bp'.rem = bp.rem + 1 ∧
      bp'.blkTag = bp.blkTag ∧ bp'.blkMeta1 = bp.blkMeta1 ∧ bp'.blkMeta2 = bp.blkMeta2 ∧
      bp'.unresLen = bp.unresLen ∧ bp'.unresStack = bp.unresStack ∧
      bp'.tbHighWater = bp.tbHighWater ∧ bp'.freeTbTop = bp.freeTbTop ∧
      bp'.freeTbStack = bp.freeTbStack ∧ bp'.tbPhysBlk = bp.tbPhysBlk) ∧
    (¬bp.rem + 1 < bp.K → bp'.bFull = bp.bFull + 1 ∧ bp'.rem = 0 ∧
      bp'.blkTag = Function.update bp.blkTag (bp.bFull + 1) 0 ∧
      bp'.blkMeta1 = Function.update bp.blkMeta1 bp.bFull bp.unresLen ∧
      bp'.unresLen = bp.unresLen + 1 ∧
      bp'.unresStack = Function.update bp.unresStack bp.unresLen bp.bFull ∧
      bp'.tbHighWater = (bp.allocTbFor (bp.bFull + 1)).tbHighWater ∧
      bp'.freeTbTop = (bp.allocTbFor (bp.bFull + 1)).freeTbTop ∧
      bp'.freeTbStack = (bp.allocTbFor (bp.bFull + 1)).freeTbStack ∧
      bp'.tbPhysBlk = (bp.allocTbFor (bp.bFull + 1)).tbPhysBlk ∧
      bp'.blkMeta2 = (bp.allocTbFor (bp.bFull + 1)).blkMeta2) ∧
    bp.bFull ≤ bp'.bFull ∧
    (∀ P ≤ bp.bFull, bp'.blkTag P = bp.blkTag P ∧ bp'.blkMeta2 P = bp.blkMeta2 P) ∧
    (∀ P < bp.bFull, bp'.blkMeta1 P = bp.blkMeta1 P) ∧
    (∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → bp'.tbPhysBlk (bp.blkMeta2 P) = P) ∧
    (∀ P off, off < bp.K →
      ((P ≤ bp'.bFull ∧ (P < bp'.bFull ∨ off < bp'.rem)) ↔
        ((P ≤ bp.bFull ∧ (P < bp.bFull ∨ off < bp.rem)) ∨ (P = bp.bFull ∧ off = bp.rem)))) := by
  have hK := hv.K_pos
  have hrem_lt : bp.rem < bp.K := Nat.mod_lt bp.nSide hK
  set t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
  set rk_new := (bp.head b + bp.r b) % (6 * bp.K)
  set bp₁ : BlockPoolState :=
    { bp.bindTailSlot b rk_new t_new with
      nSide := bp.nSide + 1, r := Function.update bp.r b (bp.r b + 1) }
  by_cases hmid : bp.rem + 1 < bp.K
  · have hdef : bp.rawPostAppend b = bp₁ := by
      unfold rawPostAppend
      rw [ite_eq_left hmid]
    have hns1 : bp.nSide + 1 = bp.bFull * bp.K + (bp.rem + 1) := by
      have := bp.nSide_eq
      omega
    have hbr' : bp₁.bFull = bp.bFull ∧ bp₁.rem = bp.rem + 1 := by
      dsimp only [bp₁, bFull, rem, bindTailSlot]
      rw [hns1]
      exact ⟨Nat.mul_add_div_of_lt _ hmid, Nat.mul_add_mod_of_lt hmid⟩
    dsimp only
    rw [hdef, hbr'.1, hbr'.2]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun hn => absurd hmid hn, le_rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
      fun P hP ht => (hv.tbAlloc.tb_fwd P hP ht).2, fun P off _ => by omega⟩
  · set bp_u := bp₁.unresPush bp.bFull
    set bp₂ : BlockPoolState :=
      { bp_u.allocTbFor (bp.bFull + 1) with
        blkTag := Function.update (bp_u.allocTbFor (bp.bFull + 1)).blkTag (bp.bFull + 1) 0 }
    have hdef : bp.rawPostAppend b = bp₂ := by
      unfold rawPostAppend
      rw [ite_eq_right hmid]
    have hf := bp_u.allocTbFor_unchanged (bp.bFull + 1)
    have hbr' : bp₂.bFull = bp.bFull + 1 ∧ bp₂.rem = 0 := by
      have hn₂ : bp₂.nSide = bp.nSide + 1 := hf.nSide
      have hK₂ : bp₂.K = bp.K := hf.K
      unfold bFull rem
      rw [hn₂, hK₂, hv.nSide_succ_of_last_slot hmid]
      exact ⟨Nat.mul_div_cancel _ hK, Nat.mul_mod_left ..⟩
    have hbt' : bp₂.blkTag = Function.update bp.blkTag (bp.bFull + 1) 0 := by
      dsimp only [bp₂]
      rw [hf.blkTag]
      dsimp only [bp_u, unresPush, bp₁, bindTailSlot]
      rw [show Function.update bp.blkTag bp.bFull 0 = bp.blkTag from
        Function.update_eq_self_iff.mpr hv.blkTag_top.symm]
    have hal : bp₂.tbHighWater = (bp.allocTbFor (bp.bFull + 1)).tbHighWater ∧
        bp₂.freeTbTop = (bp.allocTbFor (bp.bFull + 1)).freeTbTop ∧
        bp₂.freeTbStack = (bp.allocTbFor (bp.bFull + 1)).freeTbStack ∧
        bp₂.tbPhysBlk = (bp.allocTbFor (bp.bFull + 1)).tbPhysBlk ∧
        bp₂.blkMeta2 = (bp.allocTbFor (bp.bFull + 1)).blkMeta2 := by
      dsimp only [bp₂, allocTbFor, bp_u, unresPush, bp₁, bindTailSlot]
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have htb_old : ∀ P ≤ bp.bFull, (bp.blkTag P = 0 ∨ bp.blkTag P = 2) →
        bp₂.tbPhysBlk (bp.blkMeta2 P) = P := fun P hP ht => by
      obtain ⟨htb_lt, htb_eq⟩ := hv.tbAlloc.tb_fwd P hP ht
      rw [hal.2.2.2.1]
      unfold allocTbFor
      split_ifs with hft
      · dsimp only
        rw [Function.update_of_ne ((hv.tbAlloc.freeTb_valid _ (by omega)).2 P hP ht), htb_eq]
      · dsimp only
        rw [Function.update_of_ne (ne_of_lt htb_lt), htb_eq]
    dsimp only
    rw [hdef, hbr'.1, hbr'.2]
    refine ⟨⟨hf.M, hf.K, hf.maxSlabs, hf.nSide, hf.q, hf.r, hf.head, hf.actCode, hf.actBlk,
        hf.slabOf, hf.tailRing, hf.tailOwnerBkt, hf.tailOwnerRing, hf.topSwapAct, hf.topSwapSrc,
        hf.topSwapDst, hf.topSwapCur⟩, fun h => absurd h hmid,
      fun _ => ⟨rfl, rfl, hbt', hf.blkMeta1, hf.unresLen, hf.unresStack, hal.1, hal.2.1, hal.2.2.1,
        hal.2.2.2.1, hal.2.2.2.2⟩,
      by omega,
      fun P hP => ⟨by rw [hbt', Function.update_of_ne (by omega)], hf.blkMeta2_ne P (by omega)⟩,
      fun P hP => (congrFun hf.blkMeta1 P).trans (Function.update_of_ne (by omega) ..),
      htb_old, fun P off _ => by omega⟩

private theorem Balanced.rawPostAppend_tailInv {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    (bp.rawPostAppend b).TailInv := by
  have hv := hbal.core
  have hK := hv.K_pos
  obtain ⟨_, hr_lt, _, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  have ht_lt := (hbal.rawAppend_bounds hb).2
  obtain ⟨ht_div, ht_mod, ht_not_live, hrk_not_live, _⟩ := rawAppend_common_facts hbal hb
  obtain ⟨hf, _, _, hBf_le, hle_tag_m2, hlt_m1, htb_old, hdom_iff⟩ := rawPostAppend_fields hv b
  obtain ⟨hM', hK', _, _, _, hr', hhd', hac', _, _, htr', hob', hor', _, _, _, _⟩ := hf
  set bp' := bp.rawPostAppend b
  set t_new := bp.blkMeta2 bp.bFull * bp.K + bp.rem
  set rk_new := (bp.head b + bp.r b) % (6 * bp.K)
  have hacur' : ∀ x, bp'.actCur x = bp.actCur x := fun x => actCur_of_eq hK' (congrFun hac' x)
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · rw [hM'] at hb'
    rw [hacur'] at hge
    rw [hr'] at hlt
    dsimp only
    rw [hM', hK', hhd', htr', hob', hor']
    by_cases hnew : b' = b ∧ k = bp.r b
    · obtain ⟨rfl, rfl⟩ := hnew
      rw [Function.update_self, Function.update_self, ht_div, ht_mod,
        htb_old _ le_rfl (Or.inl hv.blkTag_top),
        (hle_tag_m2 _ le_rfl).1, (hle_tag_m2 _ le_rfl).2,
        Function.update_self, Function.update_self]
      have hdm := (hdom_iff bp.bFull bp.rem (Nat.mod_lt bp.nSide hK)).mpr (Or.inr ⟨rfl, rfl⟩)
      exact ⟨ht_lt, hdm.1, rfl, Or.inl ⟨hv.blkTag_top, hdm.2⟩, rfl, rfl⟩
    · have hk_old : k < bp.r b' := by
        by_cases he : b' = b
        · subst he
          rw [Function.update_self] at hlt
          omega
        · rwa [Function.update_of_ne he] at hlt
      rw [Function.update_update_apply_of_ne fun ⟨he, hrke⟩ => by
        subst he
        exact hrk_not_live k hk_old hrke]
      have htf := hv.tail_fwd b' hb' k hge hk_old
      dsimp only at htf
      have hne_t := ht_not_live b' hb' k hge hk_old
      have htb_e := htb_old _ htf.2.1 (htf.2.2.2.1.imp And.left fun h => h.2.1)
      rw [htf.2.2.1] at htb_e
      rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t, htb_e,
        (hle_tag_m2 _ htf.2.1).1, (hle_tag_m2 _ htf.2.1).2]
      refine ⟨htf.1, htf.2.1.trans hBf_le, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
      rcases htf.2.2.2.1 with ⟨h0, hd⟩ | ⟨hPl, h2, hgm⟩
      · exact Or.inl ⟨h0, ((hdom_iff _ _ (Nat.mod_lt _ hK)).mpr (Or.inl ⟨htf.2.1, hd⟩)).2⟩
      · rw [hlt_m1 _ hPl, hacur']
        exact Or.inr ⟨hPl.trans_le hBf_le, h2, hgm⟩
  · rw [hK'] at hoff
    have hdom_old := (hdom_iff P off hoff).mp ⟨hP, hdom⟩
    have hP_le_old : P ≤ bp.bFull := hdom_old.elim And.left fun ⟨h, _⟩ => h.le
    dsimp only
    rw [hM', hK', hhd', htr', hob', hor', (hle_tag_m2 P hP_le_old).2, hacur', hr']
    set t := bp.blkMeta2 P * bp.K + off
    by_cases hte : t = t_new
    · rw [hte, Function.update_self, Function.update_self, Function.update_self,
        Function.update_self, Function.update_self, circOffset_add_mod hr_lt]
      exact ⟨hb, Nat.mod_lt _ (by omega), hcur_le_r, Nat.lt_succ_self _, rfl⟩
    · have hdo : P < bp.bFull ∨ off < bp.rem :=
        hdom_old.elim And.right fun ⟨h1, h2⟩ =>
          absurd (by
            dsimp [t, t_new]
            rw [h1, h2]) hte
      have hor_old : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) := by
        rw [(hle_tag_m2 P hP_le_old).1] at hor
        exact hor.imp id fun ⟨h2, hge⟩ => by
          have hp0 : P < bp.bFull :=
            lt_of_le_of_ne hP_le_old fun he => by
              rw [he, hv.blkTag_top] at h2
              omega
          rw [hlt_m1 P hp0, hacur'] at hge
          exact ⟨h2, hge⟩
      obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd P hP_le_old off hoff hdo hor_old
      rw [Function.update_of_ne hte, Function.update_of_ne hte,
        Function.update_update_apply_of_ne fun ⟨h1, h2⟩ => by
          rw [h1] at hlt'
          exact hrk_not_live _ hlt' ((add_circOffset_mod hrko).trans h2)]
      refine ⟨hbo, hrko, hge, ?_, htr⟩
      by_cases hbe : bp.tailOwnerBkt t = b
      · rw [hbe, Function.update_self]
        rw [hbe] at hlt'
        exact Nat.lt_succ_of_lt hlt'
      · update_simp using hlt'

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
    bp'.CoreValid := by
  have hacur' : ∀ x, bp'.actCur x = bp.actCur x := fun x => actCur_of_eq hK (congrFun hac x)
  exact
    { M_pos := hM.symm ▸ hv.M_pos
      K_ge := hK.symm ▸ hv.K_ge
      bkt_bounds := fun b' hb' => by
        rw [hM] at hb'
        obtain ⟨a1, _, a3, a4, _⟩ := hv.bkt_bounds b' hb'
        rw [hacur', hms, hK, hq, hhd, hac]
        by_cases he : b' = b
        · subst he
          exact ⟨a1, hr_b.1, a3, a4, hr_b.2⟩
        · rw [hr_ne b' he]
          exact hv.bkt_bounds b' hb'
      blkTag_lt := hbt_lt
      blkTag_top := hbt_top
      unres_fwd := hunres.1
      unres_bwd := hunres.2.1
      slab_fwd := fun b' hb' v hvp => by
        rw [hM] at hb'
        rw [hq] at hvp
        obtain ⟨a1, a2, a3, a4⟩ := hv.slab_fwd b' hb' v hvp
        have ha2_ne : bp.blkTag (bp.slabOf b' v) ≠ 0 := by
          rw [a2]
          decide
        obtain ⟨hP, ht, hm1, hm2⟩ := hnon0_fwd _ a1 ha2_ne
        rw [hsl, ht, hm1, hm2]
        exact ⟨hP, a2, a3, a4⟩
      slab_bwd := fun P hP h1 => by
        have h1_ne : bp'.blkTag P ≠ 0 := by
          rw [h1]
          decide
        obtain ⟨hPl, hne⟩ := hnon0_bwd P hP h1_ne
        obtain ⟨_, ht, hm1, hm2⟩ := hnon0_fwd P hPl hne
        rw [hM, hq, hsl, hm1, hm2]
        exact hv.slab_bwd P hPl (ht.symm.trans h1)
      act_fwd := fun b' hb' hne => by
        rw [hM] at hb'
        rw [hac] at hne
        obtain ⟨a1, a2, a3⟩ := hv.act_fwd b' hb' hne
        have ha2_ne : bp.blkTag (bp.actBlk b') ≠ 0 := by
          rw [a2]
          decide
        obtain ⟨hP, ht, hm1, _⟩ := hnon0_fwd _ a1 ha2_ne
        rw [hab, ht, hm1]
        exact ⟨hP, a2, a3⟩
      act_bwd := fun P hP h2 => by
        have h2_ne : bp'.blkTag P ≠ 0 := by
          rw [h2]
          decide
        obtain ⟨hPl, hne⟩ := hnon0_bwd P hP h2_ne
        obtain ⟨_, ht, hm1, _⟩ := hnon0_fwd P hPl hne
        rw [hM, hac, hab, hm1]
        exact hv.act_bwd P hPl (ht.symm.trans h2)
      tbAlloc := hunres.2.2
      topSwap_act_le := htsa.symm ▸ hv.topSwap_act_le
      topSwap_valid := htop
      tail_fwd := htail.1
      tail_bwd := htail.2 }

private theorem Balanced.rawPostAppend_coreValid {bp : BlockPoolState} (hbal : bp.Balanced)
    {b : ℕ} (hb : b < bp.M) :
    (bp.rawPostAppend b).CoreValid := by
  have hv := hbal.core
  obtain ⟨_, _, _, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  have hr_add_lt := (hbal.rawAppend_bounds hb).1
  obtain ⟨hf, hcase1, hcase2, hBf_le, hle_tag_m2, hlt_m1, _, _⟩ := rawPostAppend_fields hv b
  obtain ⟨hM', hK', hms', _, hq', hr', hhd', hac', hab', hsl', _, _, _,
    htsa', htss', htsd', htsc'⟩ := hf
  set bp' := bp.rawPostAppend b
  have hbranch : bp'.UnresTbInv ∧ ((∀ P < bp'.bFull, bp'.blkTag P < 3) ∧ bp'.blkTag bp'.bFull = 0) ∧
      (∀ P < bp'.bFull, bp'.blkTag P ≠ 0 → P < bp.bFull) := by
    by_cases hmid : bp.rem + 1 < bp.K
    · obtain ⟨hBf', _, hbt', hm1', hm2', huL', huS', hthw', hft', hfs', htpb'⟩ := hcase1 hmid
      refine ⟨hv.unresTb_of_same hM' hBf' hbt' hm1' hm2' huL' huS' hthw' hft' hfs' htpb',
        ⟨fun P hP => ?_, ?_⟩, fun P hP _ => hBf' ▸ hP⟩
      · rw [hbt']
        exact hv.blkTag_lt P (hBf' ▸ hP)
      · rw [hBf', hbt']
        exact hv.blkTag_top
    · obtain ⟨hBf', _, hbt', hm1', huL', huS', hthw', hft', hfs', htpb', hm2'⟩ := hcase2 hmid
      obtain ⟨hu_f, hu_b⟩ := hv.unresPush_unres (bp' := bp') (P_add := bp.bFull) (by omega)
        huL' huS' (fun _ _ _ => by
          rw [hm1']
          rfl) fun P => by
          rw [hBf', hbt']
          by_cases h1 : P = bp.bFull + 1
          · subst h1
            exact ⟨fun h => absurd h.1 (lt_irrefl _), fun h => h.elim (by omega) (by omega)⟩
          · rw [Function.update_of_ne h1]
            by_cases h2 : P = bp.bFull
            · subst h2
              simp only [Nat.lt_succ_self, hv.blkTag_top, and_self, or_true]
            · exact ⟨fun ⟨h, ht⟩ => Or.inl ⟨by omega, ht⟩,
                fun h => h.elim (fun ⟨h, ht⟩ => ⟨by omega, ht⟩) (absurd · h2)⟩
      refine ⟨⟨hu_f, hu_b, hv.allocTbFor_inv (bp' := bp') (P_in := bp.bFull + 1) (by omega)
          hM' hthw' hft' hfs' htpb' (fun P _ _ => congrFun hm2' P) fun P => by
            rw [hBf', hbt']
            by_cases h1 : P = bp.bFull + 1
            · subst h1
              simp only [le_refl, Function.update_self, true_or, and_self, or_true]
            · rw [Function.update_of_ne h1]
              exact ⟨fun ⟨h, ht⟩ => Or.inl ⟨by omega, ht⟩,
                fun h => h.elim (fun ⟨h, ht⟩ => ⟨by omega, ht⟩) (absurd · h1)⟩⟩,
        ⟨fun P hP => by
          rw [hBf'] at hP
          rw [hbt', Function.update_of_ne (ne_of_lt hP)]
          by_cases hp : P = bp.bFull
          · subst hp
            rw [hv.blkTag_top]
            decide
          · exact hv.blkTag_lt P (by omega),
          by rw [hBf', hbt', Function.update_self]⟩,
        fun P hP hne => by
          rw [hBf'] at hP
          by_cases hp : P = bp.bFull
          · exact absurd ((hle_tag_m2 P hp.le).1.trans (hp ▸ hv.blkTag_top)) hne
          · omega⟩
  obtain ⟨hunres, hbt_lt_top, hP_lt_of_tag⟩ := hbranch
  exact hv.of_r_update hM' hK' hms' hq' hhd' hac' hab' hsl' htsa'
    ⟨by
      rw [hr', Function.update_self]
      exact hr_add_lt,
    by
      rw [hr', Function.update_self]
      exact hcur_le_r.trans (Nat.le_succ _)⟩
    (fun _ hne => by rw [hr', Function.update_of_ne hne]) hbt_lt_top.1 hbt_lt_top.2 hunres
    (fun P hP _ => ⟨hP.trans_le hBf_le, (hle_tag_m2 P hP.le).1, hlt_m1 P hP,
      (hle_tag_m2 P hP.le).2⟩)
    (fun P hP hne =>
      have hPl := hP_lt_of_tag P hP hne
      have hne' : bp.blkTag P ≠ 0 := by
        rw [← (hle_tag_m2 P hPl.le).1]
        exact hne
      ⟨hPl, hne'⟩)
    (fun ha => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hv.topSwap_valid (htsa' ▸ ha)
      rw [hK', htsc', htss', htsd', (hle_tag_m2 _ a3.le).1]
      exact ⟨a1, a2.trans_le hBf_le, a3.trans_le hBf_le, a4, a5⟩)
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
  obtain ⟨_, _, _, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  obtain ⟨ht_div, ht_mod, _, hrk_not_live, hh_b16⟩ := rawAppend_common_facts hbal hb
  obtain ⟨hf, hcase1, hcase2, hBf_le, _, _, htb_old, _⟩ := rawPostAppend_fields hv b
  obtain ⟨hM', hK', hms', hn', hq', hr', hhd', hac', hab', hsl', htr', _, _,
    htsa', htss', htsd', htsc'⟩ := hf
  have hcv' := hbal.rawPostAppend_coreValid hb
  set bp' := bp.rawPostAppend b
  have hacur' : ∀ x, bp'.actCur x = bp.actCur x := fun x => actCur_of_eq hK' (congrFun hac' x)
  have heff' : bp'.effBlk = bp.effBlk := by
    ext E o
    unfold effBlk
    rw [htsa', htsc', htss', htsd']
  have hbc_b : bp'.bktCount b = bp.bktCount b + 1 := by
    unfold bktCount
    rw [hq', hK', hr', Function.update_self]
    omega
  have hbc_ne : ∀ b' ≠ b, bp'.bktCount b' = bp.bktCount b' := fun b' hne => by
    unfold bktCount
    rw [hq', hK', hr', Function.update_of_ne hne]
  have hlow_debt : (∀ P < bp'.bFull, bp'.blkTag P ≠ 0 → P + 2 ≤ bp'.bFull) ∧
      bp'.topDebt ≤ 16 * bp'.rem := by
    by_cases hmid : bp.rem + 1 < bp.K
    · obtain ⟨hBf', hrem', hbt', hm1', _⟩ := hcase1 hmid
      refine ⟨fun P hP htag => ?_, ?_⟩
      · rw [hBf'] at hP ⊢
        rw [hbt'] at htag
        exact hbal.low_blk P hP htag
      · rw [topDebt_eq_of_same_meta hBf' hK' htsa' htss' htsd' htsc' hbt' hac'
          (fun _ _ => congrFun hm1' _), hrem']
        exact hbal.debt_le.trans (by omega)
    · obtain ⟨hBf', _, hbt', _⟩ := hcase2 hmid
      refine ⟨fun P hP htag => ?_, ?_⟩
      · rw [hBf'] at hP ⊢
        rw [hbt', Function.update_of_ne (ne_of_lt hP)] at htag
        by_cases hp : P = bp.bFull
        · exact absurd (hp ▸ hv.blkTag_top) htag
        · have := hbal.low_blk P (by omega) htag
          omega
      · have hdebt0 : bp'.topDebt = 0 := hcv'.topDebt_eq_zero_iff.mpr fun hge2 => by
          refine ⟨?_, fun ha1 => ?_⟩
          · rw [hBf'] at hge2
            rw [hBf', hbt', Function.update_of_ne (by omega)]
            by_contra hne0
            have := hbal.low_blk _ (by omega) hne0
            omega
          · obtain ⟨hs2, hd2⟩ := hbal.low_swap (htsa' ▸ ha1)
            rw [hBf', htss', htsd']
            exact ⟨by omega, by omega⟩
        rw [hdebt0]
        exact Nat.zero_le _
  have hsi' : bp'.StepInv b 16 :=
    { core := hcv'
      t_le := le_rfl
      low_blk := hlow_debt.1
      bktCount_le := fun b' hb' => by
        rw [hM'] at hb'
        rw [hms', hK']
        by_cases he : b' = b
        · subst he
          rwa [hbc_b]
        · rw [hbc_ne b' he]
          exact hbal.bktCount_le b' hb'
      hyst_tick := fun _ => hh_b16 bp' (congrFun hac' b) hK' (congrFun hq' b)
        (by rw [hr', Function.update_self])
      hyst_other := fun b' hb' hne => bktHyst_of_unchanged hK' (congrFun hq' b')
        (by rw [hr', Function.update_of_ne hne]) (congrFun hac' b') (hbal.hyst b' (hM' ▸ hb'))
      low_swap := fun ha => by
        obtain ⟨hs2, hd2⟩ := hbal.low_swap (htsa' ▸ ha)
        rw [htss', htsd']
        exact ⟨by omega, by omega⟩ }
  refine ⟨hsi', hM', hK', hms', hn', hbc_b, hbc_ne, hlow_debt.2, ?_, fun b' hb' loc' hloc' => ?_⟩
  · have hloc_eq : bp.bktCount b = bp'.q b * bp'.K + bp.r b := by
      unfold bktCount
      rw [hq', hK']
    rw [hloc_eq, bp'.toPhys_tailRing ((hacur' b).symm ▸ hcur_le_r)]
    rw [hhd', hK', htr', Function.update_self, Function.update_self]
    unfold physOfTail
    rw [hK', ht_div, ht_mod, htb_old bp.bFull le_rfl (Or.inl hv.blkTag_top), heff',
      hv.effBlk_bFull, bp.nSide_eq]
  · unfold toPhys
    dsimp only
    rw [hK', hq', hsl', hacur', hab', hhd', htr', heff']
    split_ifs with h1 h2 <;> try rfl
    set k := loc' - bp.q b' * bp.K
    have hk_r : k < bp.r b' := by
      unfold bktCount at hloc'
      omega
    rw [Function.update_update_apply_of_ne fun ⟨he, hrke⟩ => hrk_not_live k (he ▸ hk_r) (he ▸ hrke)]
    have htf := hv.tail_fwd b' hb' k (Nat.le_of_not_lt h2) hk_r
    dsimp only at htf
    unfold physOfTail
    rw [hK', heff']
    have htb_e := htb_old _ htf.2.1 (htf.2.2.2.1.imp And.left fun h => h.2.1)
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
  dsimp only at hv₁ htr_live huf
  have hBf₁ : bp₁.bFull = bp.bFull := by
    unfold bFull
    rw [huf.nSide, huf.K]
  have hrem₁ : bp₁.rem = bp.rem := by
    unfold rem
    rw [huf.nSide, huf.K]
  have hdebt₁ : bp₁.topDebt = bp.topDebt :=
    topDebt_eq_of_same_meta hBf₁ huf.K huf.topSwapAct huf.topSwapSrc huf.topSwapDst
      huf.topSwapCur huf.blkTag huf.actCode (fun Q _ => congrFun huf.blkMeta1 Q)
  have hbal₁ : bp₁.Balanced :=
    { core := hv₁
      bktCount_le := fun b' hb' => by
        rw [huf.M] at hb'
        unfold bktCount
        rw [huf.q, huf.K, huf.r, huf.maxSlabs]
        exact hbal.bktCount_le b' hb'
      hyst := fun b' hb' => bktHyst_of_unchanged huf.K (congrFun huf.q b') (congrFun huf.r b')
        (congrFun huf.actCode b') (hbal.hyst b' (huf.M ▸ hb'))
      low_blk := fun P hP htag => by
        rw [hBf₁] at hP ⊢
        rw [huf.blkTag] at htag
        exact hbal.low_blk P hP htag
      low_swap := fun ha => by
        rw [hBf₁, huf.topSwapSrc, huf.topSwapDst]
        exact hbal.low_swap (huf.topSwapAct ▸ ha)
      debt_le := by
        rw [hdebt₁, hrem₁]
        exact hbal.debt_le }
  have htp₁_end : bp₁.toPhys b (bp.bktCount b - 1) = bp.nSide - 1 := by
    have hloc_eq : bp.bktCount b - 1 = bp₁.q b * bp₁.K + (bp.r b - 1) := by
      unfold bktCount
      rw [huf.q, huf.K]
      omega
    have hcur₁ : bp₁.actCur b ≤ bp.r b - 1 := by
      rw [actCur_of_eq huf.K (congrFun huf.actCode b)]
      exact hcur_le_rm1
    rw [hloc_eq, bp₁.toPhys_tailRing hcur₁, huf.head, huf.K]
    have htr_e := htr_live b hb (bp.r b - 1) hcur_le_rm1 (by omega)
    dsimp only [popEndCoord] at htr_e
    rw [Equiv.swap_apply_left] at htr_e
    rw [htr_e]
    have heff₁ : bp₁.effBlk = bp.effBlk := by
      ext E o
      unfold effBlk
      rw [huf.topSwapAct, huf.topSwapCur, huf.topSwapSrc, huf.topSwapDst]
    unfold physOfTail
    rw [huf.K, huf.tbPhysBlk, heff₁]
    exact hphys_top
  refine ⟨hbal₁, huf.M, huf.K, huf.maxSlabs, huf.nSide, fun b' => by
      unfold bktCount
      rw [huf.q, huf.K, huf.r],
    hn_pos, htp₁_end, ?_, ?_⟩
  · have hsp := CoreValid.swapTailCoords_spec.{0} hv hlive_end hlive_top
    rw [hsw] at hsp
    exact hsp.2.1
  · intro α arr b' loc' hb' hloc'
    have hsp := CoreValid.swapTailCoords_spec.{_} hv hlive_end hlive_top
    rw [hsw] at hsp
    exact hsp.2.2 arr b' loc' hb' hloc'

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

private theorem commitPopBktBack_unchanged (bp₁ : BlockPoolState) (b : ℕ) :
    let bp' := bp₁.commitPopBktBack b
    bp'.M = bp₁.M ∧ bp'.K = bp₁.K ∧ bp'.maxSlabs = bp₁.maxSlabs ∧ bp'.nSide = bp₁.nSide - 1 ∧
    bp'.q = bp₁.q ∧ bp'.r = Function.update bp₁.r b (bp₁.r b - 1) ∧ bp'.head = bp₁.head ∧
    bp'.actCode = bp₁.actCode ∧ bp'.actBlk = bp₁.actBlk ∧ bp'.slabOf = bp₁.slabOf ∧
    bp'.tailRing = bp₁.tailRing ∧ bp'.blkTag = bp₁.blkTag ∧ bp'.blkMeta2 = bp₁.blkMeta2 ∧
    bp'.tbPhysBlk = bp₁.tbPhysBlk ∧ bp'.tailOwnerBkt = bp₁.tailOwnerBkt ∧
    bp'.tailOwnerRing = bp₁.tailOwnerRing ∧ bp'.topSwapAct = bp₁.topSwapAct ∧
    bp'.topSwapSrc = bp₁.topSwapSrc ∧ bp'.topSwapDst = bp₁.topSwapDst ∧
    bp'.topSwapCur = bp₁.topSwapCur := by
  unfold commitPopBktBack
  split_ifs <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩

private theorem commitPopBktBack_fields {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hr_pos : 1 ≤ bp₁.r b) (hn_pos : 0 < bp₁.nSide) :
    let bp' := bp₁.commitPopBktBack b
    (bp'.bktCount b = bp₁.bktCount b - 1 ∧ (∀ b' ≠ b, bp'.bktCount b' = bp₁.bktCount b') ∧
      (∀ x, bp'.actCur x = bp₁.actCur x) ∧ (∀ b' loc', bp'.toPhys b' loc' = bp₁.toPhys b' loc')) ∧
    bp'.bFull * bp₁.K + bp'.rem = bp₁.nSide - 1 ∧ bp'.bFull ≤ bp₁.bFull ∧
    (∀ P, bp₁.blkTag P ≠ 0 → bp'.blkMeta1 P = bp₁.blkMeta1 P) ∧
    (∀ P < bp₁.bFull, bp₁.blkTag P ≠ 0 → P < bp'.bFull) ∧
    (∀ o, bp₁.effBlk bp'.bFull o = bp'.bFull) ∧
    (∀ P off, off < bp₁.K → P ≤ bp'.bFull → (P < bp'.bFull ∨ off < bp'.rem) →
      (P < bp₁.bFull ∨ off < bp₁.rem) ∧ bp₁.effBlk P off * bp₁.K + off < bp₁.nSide - 1) ∧
    (0 < bp₁.rem → bp'.bFull = bp₁.bFull ∧ bp'.rem = bp₁.rem - 1 ∧
      bp'.blkMeta1 = bp₁.blkMeta1 ∧ bp'.unresLen = bp₁.unresLen ∧
      bp'.unresStack = bp₁.unresStack ∧ bp'.tbHighWater = bp₁.tbHighWater ∧
      bp'.freeTbTop = bp₁.freeTbTop ∧ bp'.freeTbStack = bp₁.freeTbStack) ∧
    (bp₁.rem = 0 → 1 ≤ bp₁.bFull ∧ bp'.bFull = bp₁.bFull - 1 ∧ bp'.rem = bp₁.K - 1 ∧
      bp₁.blkTag (bp₁.bFull - 1) = 0 ∧
      bp'.unresLen = (bp₁.unresRemoveAt (bp₁.blkMeta1 (bp₁.bFull - 1))).unresLen ∧
      bp'.unresStack = (bp₁.unresRemoveAt (bp₁.blkMeta1 (bp₁.bFull - 1))).unresStack ∧
      bp'.blkMeta1 = (bp₁.unresRemoveAt (bp₁.blkMeta1 (bp₁.bFull - 1))).blkMeta1 ∧
      bp'.tbHighWater = bp₁.tbHighWater ∧ bp'.freeTbTop = bp₁.freeTbTop + 1 ∧
      bp'.freeTbStack =
        Function.update bp₁.freeTbStack bp₁.freeTbTop (bp₁.blkMeta2 bp₁.bFull)) := by
  have hv₁ := hbal₁.core
  have hK := hv₁.K_pos
  set bp' := bp₁.commitPopBktBack b
  obtain ⟨_, hK', _, hn', hq', hr', hhd', hac', hab', hsl', htr', _, _, htpb',
    _, _, htsa', htss', htsd', htsc'⟩ := bp₁.commitPopBktBack_unchanged b
  have hacur' : ∀ x, bp'.actCur x = bp₁.actCur x := fun x => actCur_of_eq hK' (congrFun hac' x)
  have hns_sub : bp'.bFull * bp₁.K + bp'.rem = bp₁.nSide - 1 := by
    unfold bFull rem
    rw [hn', hK']
    exact Nat.div_add_mod' _ _
  have hrem_pos : 0 < bp₁.rem → bp'.bFull = bp₁.bFull ∧ bp'.rem = bp₁.rem - 1 := fun hr => by
    unfold rem at hr
    unfold bFull rem
    rw [hn', hK']
    exact ⟨by stride_omega, by stride_omega⟩
  have hrem_zero : bp₁.rem = 0 → 1 ≤ bp₁.bFull ∧ bp'.bFull = bp₁.bFull - 1 ∧
      bp'.rem = bp₁.K - 1 ∧ bp₁.blkTag (bp₁.bFull - 1) = 0 := fun hr0 => by
    obtain ⟨hBf_pos, hP0, _, hns⟩ := hbal₁.rem_zero_top_block hn_pos hr0
    unfold bFull rem
    rw [hn', hK', hns]
    exact ⟨hBf_pos, Nat.mul_add_div_of_lt _ (by omega), Nat.mul_add_mod_of_lt (by omega), hP0⟩
  have heff_top : ∀ o, bp₁.effBlk bp'.bFull o = bp'.bFull := fun o =>
    if hr : 0 < bp₁.rem then (hrem_pos hr).1 ▸ hv₁.effBlk_bFull o
    else (hrem_zero (by omega)).2.1 ▸ (hbal₁.rem_zero_top_block hn_pos (by omega)).2.2.1 o
  have heff_lt : ∀ P < bp'.bFull, ∀ o, bp₁.effBlk P o < bp'.bFull := fun P hP o => by
    by_cases hr : 0 < bp₁.rem
    · rw [(hrem_pos hr).1] at hP ⊢
      exact hv₁.effBlk_lt_bFull hP o
    · rw [(hrem_zero (by omega)).2.1] at hP ⊢
      unfold effBlk
      split_ifs with ha
      · obtain ⟨hs2, hd2⟩ := hbal₁.low_swap ha.1
        rw [Equiv.swap_apply_def]
        split_ifs <;> omega
      · exact hP
  refine ⟨⟨?_, fun b' hne => ?_, hacur', fun b' loc' => ?_⟩, hns_sub, ?_, fun P hne0 => ?_,
    fun P hP hne => ?_, heff_top, fun P off hoff hP hdom => ⟨?_, ?_⟩, fun hr => ?_, fun hr0 => ?_⟩
  · unfold bktCount
    rw [hq', hK', hr', Function.update_self]
    omega
  · unfold bktCount
    rw [hq', hK', hr', Function.update_of_ne hne]
  · unfold toPhys physOfTail effBlk
    rw [hq', hK', hsl', hacur', hab', hhd', htr', htpb', htsa', htsc', htss', htsd']
  · by_cases hr : 0 < bp₁.rem
    · exact (hrem_pos hr).1.le
    · rw [(hrem_zero (by omega)).2.1]
      omega
  · dsimp only [bp']
    unfold commitPopBktBack
    split_ifs
    · rfl
    · exact hv₁.unresRemoveAt_blkMeta1_ne0 hne0
  · have := hbal₁.low_blk P hP hne
    by_cases hr : 0 < bp₁.rem
    · rw [(hrem_pos hr).1]
      omega
    · rw [(hrem_zero (by omega)).2.1]
      omega
  · by_cases hr : 0 < bp₁.rem
    · obtain ⟨hBf', hrem'⟩ := hrem_pos hr
      rw [hBf', hrem'] at hdom
      exact hdom.imp id (by omega)
    · obtain ⟨_, hBf', _, _⟩ := hrem_zero (by omega)
      exact Or.inl (by omega)
  · rw [← hns_sub]
    by_cases hPl : P < bp'.bFull
    · stride_omega [heff_lt P hPl off]
    · rw [show P = bp'.bFull by omega, heff_top]
      have := hdom.resolve_left hPl
      omega
  · obtain ⟨h1, h2⟩ := hrem_pos hr
    refine ⟨h1, h2, ?_⟩
    dsimp only [bp']
    unfold commitPopBktBack
    rw [ite_eq_left hr]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hrem_zero hr0
    refine ⟨h1, h2, h3, h4, ?_⟩
    dsimp only [bp']
    unfold commitPopBktBack
    rw [ite_eq_right (by omega : ¬0 < bp₁.rem)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Balanced.rem_zero_low_shift {bp : BlockPoolState} (hbal : bp.Balanced)
    (hrem0 : bp.rem = 0) :
    (∀ P < bp.bFull, bp.blkTag P ≠ 0 → P + 2 ≤ bp.bFull - 1) ∧
    (bp.topSwapAct = 1 →
      bp.topSwapSrc + 2 ≤ bp.bFull - 1 ∧ bp.topSwapDst + 2 ≤ bp.bFull - 1) := by
  have hdebt0 : bp.topDebt = 0 := by
    have hle := hbal.debt_le
    rw [hrem0] at hle
    omega
  have hclean2 := hbal.core.topDebt_eq_zero_iff.mp hdebt0
  refine ⟨fun P hP htag => ?_, fun ha => ?_⟩
  · have hlow := hbal.low_blk P hP htag
    by_cases hge2 : 2 ≤ bp.bFull
    · have hne : P ≠ bp.bFull - 2 := fun he => htag (he ▸ (hclean2 hge2).1)
      omega
    · omega
  · obtain ⟨hs2, hd2⟩ := hbal.low_swap ha
    by_cases hge2 : 2 ≤ bp.bFull
    · obtain ⟨hs_ne, hd_ne⟩ := (hclean2 hge2).2 ha
      exact ⟨by omega, by omega⟩
    · omega

private theorem Balanced.commitPopBktBack_tailInv {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b) (hn_pos : 0 < bp₁.nSide)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    (bp₁.commitPopBktBack b).TailInv := by
  have hv₁ := hbal₁.core
  obtain ⟨hr_pos, _, hphys_end⟩ := pop_physOfTail_end hbal₁ hb hcnt htp_end
  obtain ⟨⟨hbc_b, hbc_ne, hacur', htp_eq⟩, hns_sub, hBf_le, hm1_ne0, hlow_lt,
    heff_top, hfront, hrem_pos, hrem_zero⟩ := commitPopBktBack_fields hbal₁ hr_pos hn_pos
  obtain ⟨hM', hK', _, _, hq', hr', hhd', _, _, _, htr', hbt', hm2', htpb',
    hob', hor', _, _, _, _⟩ := bp₁.commitPopBktBack_unchanged b
  set bp' := bp₁.commitPopBktBack b
  have htp_lt := pop_toPhys_lt hv₁ hb hcnt htp_end hbc_b hbc_ne htp_eq
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · rw [hM'] at hb'
    rw [hacur'] at hge
    rw [hr'] at hlt
    dsimp only
    rw [hM', hK', hhd', htr', htpb', hm2', hbt', hob', hor']
    have hk_old : k < bp₁.r b' := by
      by_cases he : b' = b
      · subst he
        rw [Function.update_self] at hlt
        omega
      · rwa [Function.update_of_ne he] at hlt
    have htf := hv₁.tail_fwd b' hb' k hge hk_old
    dsimp only at htf
    set t' := bp₁.tailRing b' ((bp₁.head b' + k) % (6 * bp₁.K))
    set Pt := bp₁.tbPhysBlk (t' / bp₁.K)
    have hPt_le : Pt ≤ bp'.bFull := by
      by_cases hrem : 0 < bp₁.rem
      · rw [(hrem_pos hrem).1]
        exact htf.2.1
      · have hrem0 : bp₁.rem = 0 := by omega
        rw [(hrem_zero hrem0).2.1]
        rcases htf.2.2.2.1 with ⟨_, hPl | hrm⟩ | ⟨hPl, _, _⟩
        · omega
        · rw [hrem0] at hrm
          omega
        · omega
    refine ⟨htf.1, hPt_le, htf.2.2.1, ?_, htf.2.2.2.2.1, htf.2.2.2.2.2⟩
    rcases htf.2.2.2.1 with ⟨h0, _⟩ | ⟨hPl, h2, hgm⟩
    · refine Or.inl ⟨h0, ?_⟩
      by_cases hp_top : Pt = bp'.bFull
      · right
        have hloc_lt : bp₁.q b' * bp₁.K + k < bp'.bktCount b' := by
          unfold bktCount
          rw [hq', hK', hr']
          omega
        have hp_lt := (htp_lt b' hb' (bp₁.q b' * bp₁.K + k) hloc_lt).2
        rw [htp_eq, bp₁.toPhys_tailRing hge] at hp_lt
        unfold physOfTail at hp_lt
        change bp₁.effBlk Pt (t' % bp₁.K) * bp₁.K + t' % bp₁.K < _ at hp_lt
        rw [hp_top, heff_top, ← hns_sub] at hp_lt
        omega
      · exact Or.inl (by omega)
    · have h2_ne : bp₁.blkTag Pt ≠ 0 := by
        rw [h2]
        decide
      rw [hm1_ne0 Pt h2_ne, hacur']
      exact Or.inr ⟨hlow_lt Pt hPl h2_ne, h2, hgm⟩
  · rw [hK'] at hoff
    rw [hbt'] at hor
    dsimp only
    rw [hM', hK', hhd', htr', hm2', hob', hor', hacur', hr']
    have hor_old : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hge⟩ => by
        have h2_ne : bp₁.blkTag P ≠ 0 := by
          rw [h2]
          decide
        rw [hm1_ne0 P h2_ne, hacur'] at hge
        exact ⟨h2, hge⟩
    obtain ⟨hdom_old, hlt_end⟩ := hfront P off hoff hP hdom
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv₁.tail_bwd P (hP.trans hBf_le) off hoff hdom_old hor_old
    exact ⟨hbo, hrko, hge,
      pop_tail_k_lt_pred hv₁ (hP.trans hBf_le) hoff (hor_old.imp id And.left) hphys_end hlt_end
        hrko hlt' htr, htr⟩

private theorem Balanced.commitPopBktBack_coreValid {bp₁ : BlockPoolState} (hbal₁ : bp₁.Balanced)
    {b : ℕ} (hb : b < bp₁.M) (hcnt : 0 < bp₁.bktCount b) (hn_pos : 0 < bp₁.nSide)
    (htp_end : bp₁.toPhys b (bp₁.bktCount b - 1) = bp₁.nSide - 1) :
    (bp₁.commitPopBktBack b).CoreValid := by
  have hv₁ := hbal₁.core
  obtain ⟨_, hr_lt, _, _, _⟩ := hv₁.bkt_bounds b hb
  obtain ⟨hr_pos, hcur_le_rm1, _⟩ := pop_physOfTail_end hbal₁ hb hcnt htp_end
  obtain ⟨_, _, hBf_le, hm1_ne0, hlow_lt, _, _, hrem_pos, hrem_zero⟩ :=
    commitPopBktBack_fields hbal₁ hr_pos hn_pos
  obtain ⟨hM', hK', hms', _, hq', hr', hhd', hac', hab', hsl', _, hbt', hm2', htpb',
    _, _, htsa', htss', htsd', htsc'⟩ := bp₁.commitPopBktBack_unchanged b
  set bp' := bp₁.commitPopBktBack b
  have hunres_tb : bp'.UnresTbInv := by
    by_cases hrem : 0 < bp₁.rem
    · obtain ⟨hBf', _, hm1', huL', huS', hthw', hft', hfs'⟩ := hrem_pos hrem
      exact hv₁.unresTb_of_same hM' hBf' hbt' hm1' hm2' huL' huS' hthw' hft' hfs' htpb'
    · obtain ⟨hBf_pos, hBf', _, hP0, huL', huS', hm1', hthw', hft', hfs'⟩ := hrem_zero (by omega)
      obtain ⟨hidx_lt, hidx_eq⟩ := hv₁.unres_bwd (bp₁.bFull - 1) (by omega) hP0
      obtain ⟨hu_f, hu_b⟩ := hv₁.unresRemoveAt_unres (bp' := bp') hidx_lt huL' huS'
        (fun P _ _ => congrFun hm1' P) fun P => by
          rw [hBf', hidx_eq, hbt']
          exact ⟨fun ⟨h, ht⟩ => ⟨by omega, ht, by omega⟩, fun ⟨h, ht, _⟩ => ⟨by omega, ht⟩⟩
      exact ⟨hu_f, hu_b, hv₁.freeTb_inv (bp' := bp') (P_out := bp₁.bFull) le_rfl
        (Or.inl hv₁.blkTag_top) hM' hthw' hft' hfs' htpb' (fun P _ _ => congrFun hm2' P) fun P => by
          rw [hBf', hbt']
          exact ⟨fun ⟨h, ht⟩ => ⟨by omega, ht, by omega⟩, fun ⟨h, ht, _⟩ => ⟨by omega, ht⟩⟩⟩
  exact hv₁.of_r_update hM' hK' hms' hq' hhd' hac' hab' hsl' htsa'
    ⟨by
      rw [hr', Function.update_self]
      omega,
    by
      rw [hr', Function.update_self]
      exact hcur_le_rm1⟩
    (fun _ hne => by rw [hr', Function.update_of_ne hne])
    (fun P hP => by
      rw [hbt']
      exact hv₁.blkTag_lt P (lt_of_lt_of_le hP hBf_le))
    (by
      rw [hbt']
      by_cases hrem : 0 < bp₁.rem
      · rw [(hrem_pos hrem).1]
        exact hv₁.blkTag_top
      · obtain ⟨_, hBf', _, hP0, _⟩ := hrem_zero (by omega)
        rw [hBf']
        exact hP0)
    hunres_tb
    (fun P hP hne => ⟨hlow_lt P hP hne, congrFun hbt' P, hm1_ne0 P hne, congrFun hm2' P⟩)
    (fun P hP hne => ⟨lt_of_lt_of_le hP hBf_le, by rwa [hbt'] at hne⟩)
    (fun ha => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := hv₁.topSwap_valid (htsa' ▸ ha)
      rw [hK', htsc', htss', htsd', hbt']
      by_cases hrem : 0 < bp₁.rem
      · rw [(hrem_pos hrem).1]
        exact ⟨a1, a2, a3, a4, a5⟩
      · have hrem0 : bp₁.rem = 0 := by omega
        obtain ⟨_, hBf', _⟩ := hrem_zero hrem0
        obtain ⟨hs, hd⟩ := (hbal₁.rem_zero_low_shift hrem0).2 (htsa' ▸ ha)
        rw [hBf']
        exact ⟨a1, by omega, by omega, a4, a5⟩)
    (hbal₁.commitPopBktBack_tailInv hb hcnt hn_pos htp_end)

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
  obtain ⟨⟨hbc_b, hbc_ne, _, htp_eq⟩, _, hBf_le, hm1_ne0, _, _, _, hrem_pos, hrem_zero⟩ :=
    commitPopBktBack_fields hbal₁ hr_pos hn_pos
  obtain ⟨hM', hK', hms', hn', hq', hr', _, hac', _, _, _, hbt', _, _,
    _, _, htsa', htss', htsd', htsc'⟩ := bp₁.commitPopBktBack_unchanged b
  have hcv' := hbal₁.commitPopBktBack_coreValid hb hcnt hn_pos htp_end
  set bp' := bp₁.commitPopBktBack b
  have hsi' : bp'.StepInv b 16 :=
    { core := hcv'
      t_le := le_rfl
      bktCount_le := fun b' hb' => by
        rw [hM'] at hb'
        rw [hms', hK']
        by_cases he : b' = b
        · subst he
          rw [hbc_b]
          exact (Nat.sub_le _ 1).trans (hbal₁.bktCount_le b' hb')
        · rw [hbc_ne b' he]
          exact hbal₁.bktCount_le b' hb'
      hyst_tick := fun _ => pop_bktHyst16 hbal₁ hb bp' (congrFun hac' b) hK' (congrFun hq' b)
        (by rw [hr', Function.update_self])
      hyst_other := fun b' hb' hne => bktHyst_of_unchanged hK' (congrFun hq' b')
        (by rw [hr', Function.update_of_ne hne]) (congrFun hac' b') (hbal₁.hyst b' (hM' ▸ hb'))
      low_blk := fun P hP htag => by
        rw [hbt'] at htag
        by_cases hrem : 0 < bp₁.rem
        · rw [(hrem_pos hrem).1]
          exact hbal₁.low_blk P (lt_of_lt_of_le hP hBf_le) htag
        · have hrem0 : bp₁.rem = 0 := by omega
          rw [(hrem_zero hrem0).2.1]
          exact (hbal₁.rem_zero_low_shift hrem0).1 P (lt_of_lt_of_le hP hBf_le) htag
      low_swap := fun ha => by
        rw [htss', htsd']
        by_cases hrem : 0 < bp₁.rem
        · rw [(hrem_pos hrem).1]
          exact hbal₁.low_swap (htsa' ▸ ha)
        · have hrem0 : bp₁.rem = 0 := by omega
          rw [(hrem_zero hrem0).2.1]
          exact (hbal₁.rem_zero_low_shift hrem0).2 (htsa' ▸ ha) }
  have hdebt_bd : bp'.topDebt ≤ 16 * bp'.rem + 16 := by
    by_cases hrem : 0 < bp₁.rem
    · obtain ⟨hBf', hrem', _⟩ := hrem_pos hrem
      rw [topDebt_eq_of_same_meta hBf' hK' htsa' htss' htsd' htsc' hbt' hac' hm1_ne0, hrem']
      have := hbal₁.debt_le
      omega
    · obtain ⟨_, _, hrem', _⟩ := hrem_zero (by omega)
      rw [hrem']
      have h3k := hcv'.topDebt_le_three_K
      rw [hK'] at h3k
      omega
  exact ⟨hsi', hM', hK', hms', hn', hbc_b, hbc_ne, hdebt_bd,
    pop_toPhys_lt hv₁ hb hcnt htp_end hbc_b hbc_ne htp_eq⟩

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
  have hrem_eq : bp'.rem = (bp.rawPostAppend b).rem := by
    unfold rem
    rw [hn', hK']
  have hbal' : bp'.Balanced := hsi'.toBalanced (by
    rw [hrem_eq]
    exact hdebt'.trans hdebt0)
  refine ⟨hbal', hM'.trans hM0, hK'.trans hK0, hms'.trans hms0, hn'.trans hn0,
    (hbc' b).trans hbc_b0, fun b' hne => (hbc' b').trans (hbc_ne0 b' hne), hlen',
    fun sw hm => hn0 ▸ hsw' sw hm, fun arr => ⟨?_, fun b' hb' loc' hloc' => ?_⟩⟩
  · have hlt_b : bp.bktCount b < (bp.rawPostAppend b).bktCount b := by
      rw [hbc_b0]
      omega
    exact (harr' arr b (bp.bktCount b) (hM0.symm ▸ hb) hlt_b).trans
      (congrArg arr htp_new0)
  · have hlt : loc' < (bp.rawPostAppend b).bktCount b' := by
      by_cases he : b' = b
      · subst he
        rw [hbc_b0]
        omega
      · rw [hbc_ne0 b' he]
        exact hloc'
    exact (harr' arr b' loc' (hM0.symm ▸ hb') hlt).trans (congrArg arr (htp_old0 b' hb' loc' hloc'))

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
  dsimp only
  rcases hp : bp.prepPopBktBack b with ⟨bp₁, osw₀⟩
  rw [hp] at hprep
  dsimp only
  obtain ⟨hbal₁, hM₁, hK₁, hms₁, hn₁, hbc₁, hn_pos, htp_end, hsw₀, harr₀⟩ := hprep
  obtain ⟨hsi0, hM0, hK0, hms0, hn0, hbc_b0, hbc_ne0, hdebt0, htp0⟩ :=
    hbal₁.commitPopBktBack_spec (hM₁.symm ▸ hb) (hbc₁ b ▸ hcnt)
      (by
        rw [hbc₁ b, hn₁]
        exact htp_end)
  have hb_run := hsi0.runBktTicks_spec 16 (hM0.symm ▸ hM₁.symm ▸ hb)
  rcases h1 : runBktTicks b 16 (bp₁.commitPopBktBack b) with ⟨bp₂, sws₁⟩
  rw [h1] at hb_run
  dsimp only
  obtain ⟨hsi₂, hM₂, hK₂, hms₂, hn₂, hbc₂, hdebt₂, hlen₁, hsw₁, harr₁⟩ := hb_run
  have hc_run := hsi₂.runTopCleanTicks_spec 16
  rcases h2 : runTopCleanTicks 16 bp₂ with ⟨bp₃, sws₂⟩
  rw [h2] at hc_run
  dsimp only
  obtain ⟨hsi₃, hM₃, hK₃, hms₃, hn₃, hbc₃, hdebt₃, hlen₂, hsw₂, harr₂⟩ := hc_run
  have hrem_eq : bp₃.rem = (bp₁.commitPopBktBack b).rem := by
    unfold rem
    rw [hn₃, hn₂, hK₃, hK₂]
  have hbal₃ : bp₃.Balanced := hsi₃.toBalanced (by
    rw [hrem_eq, hdebt₃]
    have := hdebt₂.trans hdebt0
    omega)
  have hopt_len : osw₀.toList.length ≤ 1 := Option.length_toList_le
  have hsw1_lt : ∀ sw ∈ sws₁, sw.p₁ < bp.nSide - 1 ∧ sw.p₂ < bp.nSide - 1 := fun sw hm => by
    have := hsw₁ sw hm
    rwa [hn0, hn₁] at this
  have hsw2_lt : ∀ sw ∈ sws₂, sw.p₁ < bp.nSide - 1 ∧ sw.p₂ < bp.nSide - 1 := fun sw hm => by
    have := hsw₂ sw hm
    rwa [hn₂, hn0, hn₁] at this
  refine ⟨hbal₃, by rw [hM₃, hM₂, hM0, hM₁], by rw [hK₃, hK₂, hK0, hK₁],
    by rw [hms₃, hms₂, hms0, hms₁], hn_pos,
    by rw [hn₃, hn₂, hn0, hn₁], by rw [hbc₃ b, hbc₂ b, hbc_b0, hbc₁ b],
    fun b' hne => by rw [hbc₃ b', hbc₂ b', hbc_ne0 b' hne, hbc₁ b'],
    by
      simp only [List.length_append]
      omega,
    fun sw hm => ?_,
    fun arr => ⟨?_, fun b' hb' loc' hloc' => ?_⟩⟩
  · rcases List.mem_append.mp hm with h12 | h3
    · rcases List.mem_append.mp h12 with h0 | h1'
      · exact hsw₀ sw (Option.mem_toList.mp h0)
      · obtain ⟨a, c⟩ := hsw1_lt sw h1'
        exact ⟨by omega, by omega⟩
    · obtain ⟨a, c⟩ := hsw2_lt sw h3
      exact ⟨by omega, by omega⟩
  · rw [applySwaps_append, applySwaps_append,
      applySwaps_of_ne sws₂ _ (fun s hs =>
        let ⟨h1, h2⟩ := hsw2_lt s hs
        ⟨ne_of_gt h1, ne_of_gt h2⟩),
      applySwaps_of_ne sws₁ _ (fun s hs =>
        let ⟨h1, h2⟩ := hsw1_lt s hs
        ⟨ne_of_gt h1, ne_of_gt h2⟩), ← htp_end]
    exact harr₀ arr b (bp.bktCount b - 1) hb (by omega)
  · rw [applySwaps_append, applySwaps_append]
    have hloc2 : loc' < bp₂.bktCount b' := hbc₃ b' ▸ hloc'
    have hloc0 : loc' < (bp₁.commitPopBktBack b).bktCount b' := hbc₂ b' ▸ hloc2
    have hloc_old : loc' < bp.bktCount b' := by
      by_cases he : b' = b
      · subst he
        rw [hbc_b0, hbc₁ b'] at hloc0
        omega
      · rw [hbc_ne0 b' he, hbc₁ b'] at hloc0
        exact hloc0
    exact (harr₂ _ b' loc' (hM₂.symm ▸ hM0.symm ▸ hM₁.symm ▸ hb') hloc2).trans
      ((harr₁ _ b' loc' (hM0.symm ▸ hM₁.symm ▸ hb') hloc0).trans
        (by
          rw [(htp0 b' (hM₁.symm ▸ hb') loc' hloc0).1]
          exact harr₀ arr b' loc' hb' hloc_old))

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
