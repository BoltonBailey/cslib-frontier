/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModel.SelfHeal
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModelStep.MapRel

/-!
# Core and Pre-Tick Fast-Mode Invariants for `SuccinctWhpModel.State`

The fast-mode updates preserve `CoreFastInv` from `SuccinctWhpModel.Valid`. This module
relaxes the two extra fields of `ValidFastState` at the intermediate steps of `fastDelete`
and `fastInsert`, before `overmarsStep` and `epochTick` restore the full bounds.

## Main definitions

* `Cslib.DataStructure.Dictionary.SuccinctWhp.PreOvermarsBucketInv`: relaxed per-bucket Overmars
  invariant immediately prior to `overmarsStep`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.ValidEpochStagePreTick`: relaxed epoch-stage
  invariant between `fastDelete` / `fastInsert` and `epochTick`.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.OvermarsBucketInv.toPre`, `ValidEpochStage.toPreTick`:
  conversions between full and pre-step invariants.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.keyValAt_eq_of_fields`,
  `fpAt_eq_of_fields`, `rKeyAt_eq_of_fields`, `OvermarsBucketInv.of_eq_on`,
  `OvermarsBucketInv.of_eq_lt`: field-congruence helpers for `FastState`.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient

/-- Relaxed per-bucket Overmars invariant immediately prior to `overmarsStep` on bucket `b`. -/
@[expose] def PreOvermarsBucketInv (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) (b : ℕ) : Prop :=
  (fs.overmarsActive b = 0 ∧ fs.liveInsCount b ≤ 5 * (slabScale n_max) ^ 12) ∨
  (fs.overmarsActive b = 1 ∧
    16 ≤ fs.overmarsCursor b ∧
    fs.overmarsCursor b ≤ fs.bktCount b ∧
    16 * (fs.liveInsCount b - 5 * (slabScale n_max) ^ 12) ≤ fs.overmarsCursor b + 16 ∧
    16 * fs.overmarsInsCount b ≤ 17 * fs.overmarsCursor b ∧
    ∃ omMap,
      ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omMap ∧
      SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
        (min (fs.bktCount b) (fs.overmarsCursor b)) omMap)

/-- Stage invariant between `fastDelete` and `epochTick` (relaxing `rebScanCursor < bktCount b_cur`
to `≤` and removing the `+ 16` slack in `16 * rebInsCount ≤ 17 * rebScanCursor` until `epochTick`
scans the next `16` slots). -/
@[expose] def ValidEpochStagePreTick (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) : Prop :=
  let M := numBucketsWhp n_max
  let oldEp := fs.oldEp
  let oldTr := fs.buf oldEp
  if fs.rebStage = 0 then
    fs.stageCursor ≤ oldTr.itemAlloc ∧
    ∀ id < fs.stageCursor, ∀ b loc,
      bufCheckSlot oldTr id = some (b, loc) →
        fs.rebQueued b = 0 ∧ fs.rebDoneFlag b = 0
  else if fs.rebStage = 1 then
    fs.stageCursor ≤ oldTr.itemAlloc ∧
    fs.dirtyCount ≤ fs.stageCursor ∧
    (∀ j < fs.dirtyCount,
      fs.dirtyBuckets j < M ∧
      fs.rebQueued (fs.dirtyBuckets j) = 1 ∧
      fs.rebDoneFlag (fs.dirtyBuckets j) = 0) ∧
    (∀ j₁ < fs.dirtyCount, ∀ j₂ < fs.dirtyCount,
      fs.dirtyBuckets j₁ = fs.dirtyBuckets j₂ → j₁ = j₂) ∧
    (∀ id < oldTr.itemAlloc, ∀ b loc,
      bufCheckSlot oldTr id = some (b, loc) →
        (fs.rebQueued b = 0 ∧ fs.rebDoneFlag b = 0) ∨
        ∃ j < fs.dirtyCount, fs.dirtyBuckets j = b) ∧
    (∀ id < fs.stageCursor, ∀ b loc,
      bufCheckSlot oldTr id = some (b, loc) →
        ∃ j < fs.dirtyCount, fs.dirtyBuckets j = b)
  else if fs.rebStage = 2 then
    fs.dirtyCount ≤ 2 * sMaxWhp c n_max ∧
    fs.dirtyIdx < fs.dirtyCount ∧
    (∀ j < fs.dirtyCount, fs.dirtyBuckets j < M) ∧
    (∀ j₁ < fs.dirtyCount, ∀ j₂ < fs.dirtyCount,
      fs.dirtyBuckets j₁ = fs.dirtyBuckets j₂ → j₁ = j₂) ∧
    (∀ j < fs.dirtyCount,
      (j < fs.dirtyIdx → fs.rebDoneFlag (fs.dirtyBuckets j) = 1) ∧
      (fs.dirtyIdx ≤ j → fs.rebDoneFlag (fs.dirtyBuckets j) = 0)) ∧
    (∀ b < M, ∀ loc < fs.bktCount b, fs.locState b loc = 2 + oldEp →
      ∃ j < fs.dirtyCount, fs.dirtyBuckets j = b) ∧
    (fs.rebCandSalt < sMaxWhp c n_max →
      let b_cur := fs.dirtyBuckets fs.dirtyIdx
      ((fs.rebScanCursor = 0 ∧ fs.rebInsCount = 0) ∨
       (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor ≤ fs.bktCount b_cur ∧
        16 * fs.rebInsCount ≤ 17 * fs.rebScanCursor)) ∧
      (∀ l₁ < min (fs.bktCount b_cur) fs.rebScanCursor,
       ∀ l₂ < min (fs.bktCount b_cur) fs.rebScanCursor,
        (fs.locState b_cur l₁ = 1 ∨ fs.locState b_cur l₁ = 2 + oldEp) →
        (fs.locState b_cur l₂ = 1 ∨ fs.locState b_cur l₂ = 2 + oldEp) →
        fs.fpAt c U n_max θ fs.rebCandSalt b_cur l₁ =
          fs.fpAt c U n_max θ fs.rebCandSalt b_cur l₂ →
        l₁ = l₂) ∧
      ∃ rebMap,
        ValidWhpSlice n_max fs.rebInsCount (fs.slices (fs.rebSliceIdx b_cur)) rebMap ∧
        SliceMapRel (fs.fpAt c U n_max θ fs.rebCandSalt b_cur)
          (fun loc => fs.locState b_cur loc = 1 ∨ fs.locState b_cur loc = 2 + oldEp)
          (min (fs.bktCount b_cur) fs.rebScanCursor) rebMap)
  else if fs.rebStage = 3 then
    fs.stageCursor ≤ oldTr.itemAlloc ∧
    (∀ id < fs.stageCursor, bufCheckSlot oldTr id = none)
  else
    True

/-- The reconstructed keys distinguish the occupied coordinates of a bucket. -/
theorem CoreFastInv.injOn_keyValAt {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hc : CoreFastInv c U V n_max θ fs dict)
    {b : ℕ} (hb : b < numBucketsWhp n_max) :
    Set.InjOn (fs.keyValAt c U n_max θ.bkt b) (Set.Iio (fs.bktCount b)) := by
  intro i hi j hj heq
  exact hc.quot_inj b hb i hi j hj ((hc.active_item b hb i hi).2.2.1.symm.trans
    (heq ▸ (hc.active_item b hb j hj).2.2.1))

theorem OvermarsBucketInv.toPre {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {b : ℕ} (h : OvermarsBucketInv c U n_max θ fs b) :
    PreOvermarsBucketInv c U n_max θ fs b := by
  rcases h with ⟨h0, hlt⟩ | ⟨h1, h16, hcur, hlin, hins, omMap, hv, hrel⟩
  · exact Or.inl ⟨h0, hlt.le⟩
  · exact Or.inr ⟨h1, h16, hcur.le, by omega, by omega, omMap, hv,
      by rwa [Nat.min_eq_right hcur.le]⟩

theorem ValidEpochStage.toPreTick {c U n_max : ℕ} {θ : SeedWhp c U n_max} {fs : FastState}
    (h : ValidEpochStage c U n_max θ fs) : ValidEpochStagePreTick c U n_max θ fs := by
  dsimp only [ValidEpochStage, ValidEpochStagePreTick] at h ⊢
  split_ifs at h ⊢ with h0 h1 h2 h3 <;> try exact h
  rcases h with ⟨hd1, hd2, hd3, hd4, hd5, hd6, hs⟩
  refine ⟨hd1, hd2, hd3, hd4, hd5, hd6, fun hlt => ?_⟩
  obtain ⟨⟨hc0, hi0⟩ | ⟨h16, hc_lt, hins⟩, hinj, hmap⟩ := hs hlt
  · exact ⟨Or.inl ⟨hc0, hi0⟩, hinj, hmap⟩
  · exact ⟨Or.inr ⟨h16, hc_lt.le, by omega⟩, hinj, hmap⟩

theorem keyValAt_eq_of_fields {c U n_max : ℕ} {θ₁ : BktSeed c U n_max} {fs₁ fs₂ : FastState}
    (hq : fs₁.quotArr = fs₂.quotArr) (hbp : fs₁.backPtr = fs₂.backPtr) :
    fs₁.keyValAt c U n_max θ₁ = fs₂.keyValAt c U n_max θ₁ := by
  funext b loc
  simp [FastState.keyValAt, FastState.physSlot, hq, hbp]

theorem fpAt_eq_of_fields {c U n_max : ℕ} {θ : SeedWhp c U n_max} {fs₁ fs₂ : FastState}
    (hq : fs₁.quotArr = fs₂.quotArr) (hbp : fs₁.backPtr = fs₂.backPtr) (salt b : ℕ) :
    fs₁.fpAt c U n_max θ salt b = fs₂.fpAt c U n_max θ salt b := by
  funext loc
  simp [FastState.fpAt, keyValAt_eq_of_fields hq hbp]

theorem rKeyAt_eq_of_fields {c U n_max : ℕ} {θ : SeedWhp c U n_max} {fs₁ fs₂ : FastState}
    (hq : fs₁.quotArr = fs₂.quotArr) (hbp : fs₁.backPtr = fs₂.backPtr) :
    fs₁.rKeyAt c U n_max θ = fs₂.rKeyAt c U n_max θ := by
  funext b loc
  simp [FastState.rKeyAt, keyValAt_eq_of_fields hq hbp]

theorem OvermarsBucketInv.of_eq_on {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs fs' : FastState} {b : ℕ}
    (h : OvermarsBucketInv c U n_max θ fs b)
    (hfp : fs'.fpAt c U n_max θ (fs'.bktSalt b) b = fs.fpAt c U n_max θ (fs.bktSalt b) b)
    (hst : fs'.rebStage = fs.rebStage)
    (hep : fs'.curEp = fs.curEp)
    (hdn : fs'.rebDoneFlag b = fs.rebDoneFlag b)
    (hls : fs'.locState b = fs.locState b)
    (hcnt : fs'.bktCount b = fs.bktCount b)
    (hlic : fs'.liveInsCount b = fs.liveInsCount b)
    (hoa : fs'.overmarsActive b = fs.overmarsActive b)
    (hoc : fs'.overmarsCursor b = fs.overmarsCursor b)
    (hoi : fs'.overmarsInsCount b = fs.overmarsInsCount b)
    (hsl : fs'.slices (fs'.overmarsSliceIdx b) = fs.slices (fs.overmarsSliceIdx b)) :
    OvermarsBucketInv c U n_max θ fs' b := by
  have hold : fs'.oldEp = fs.oldEp := by simp [FastState.oldEp, hep]
  rcases h with ⟨h0, hlt⟩ | ⟨h1, h16, hcur, hlin, hins, omMap, hv, hrel⟩
  · exact Or.inl ⟨hoa.trans h0, hlic.symm ▸ hlt⟩
  · exact Or.inr ⟨hoa.trans h1, hoc.symm ▸ h16, by omega, by omega, by omega,
      omMap, by rwa [hoi, hsl], by rwa [hfp, hst, hold, hdn, hls, hoc]⟩

theorem OvermarsBucketInv.of_eq_lt {c U n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs fs' : FastState} {b : ℕ}
    (h : OvermarsBucketInv c U n_max θ fs b)
    (hsalt : fs'.bktSalt b = fs.bktSalt b)
    (hfp : ∀ loc < fs.bktCount b,
      fs'.fpAt c U n_max θ (fs.bktSalt b) b loc = fs.fpAt c U n_max θ (fs.bktSalt b) b loc)
    (hst : fs'.rebStage = fs.rebStage)
    (hep : fs'.curEp = fs.curEp)
    (hdn : fs'.rebDoneFlag b = fs.rebDoneFlag b)
    (hls : ∀ loc < fs.bktCount b, fs'.locState b loc = fs.locState b loc)
    (hcnt : fs.bktCount b ≤ fs'.bktCount b)
    (hlic : fs'.liveInsCount b = fs.liveInsCount b)
    (hoa : fs'.overmarsActive b = fs.overmarsActive b)
    (hoc : fs'.overmarsCursor b = fs.overmarsCursor b)
    (hoi : fs'.overmarsInsCount b = fs.overmarsInsCount b)
    (hsl : fs'.slices (fs'.overmarsSliceIdx b) = fs.slices (fs.overmarsSliceIdx b)) :
    OvermarsBucketInv c U n_max θ fs' b := by
  have hold : fs'.oldEp = fs.oldEp := by simp [FastState.oldEp, hep]
  rcases h with ⟨h0, hlt⟩ | ⟨h1, h16, hcur, hlin, hins, omMap, hv, hrel⟩
  · exact Or.inl ⟨hoa.trans h0, hlic.symm ▸ hlt⟩
  · refine Or.inr ⟨hoa.trans h1, hoc.symm ▸ h16, by omega, by omega, by omega,
      omMap, by rwa [hoi, hsl], ?_⟩
    rw [hsalt, hst, hold, hdn, hoc]
    exact hrel.congr (fun loc hlt => hfp loc (hlt.trans hcur))
      fun loc hlt => by rw [hls loc (hlt.trans hcur)]

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
