/-
Copyright (c) 2026 Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpModel.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Deamortized WHP Succinct Dynamic Dictionary: Invariants and Query Correctness

This module defines the fast-mode and whole-dictionary representation invariants
(`CoreFastInv`, `OvermarsBucketInv`, `ValidFastState`, `ValidWhpState`) and proves initialization
validity (`whpInitPure_spec`) and exact lookup correctness (`fastFindLoc_spec`, `fastQuery_spec`).

## Main definitions

* `Cslib.DataStructure.Dictionary.SuccinctWhp.CoreFastInv`: the fast-mode representation shared
  by intermediate and completed states.
* `OvermarsBucketInv`, `ValidFastState`, `ValidWhpState`: pure representation invariants across
  `.small`, `.fast`, and `.fallback` modes.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.whpInitPure_spec`: initial state validity.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.ValidFastState.fastFindLoc_spec`,
  `ValidFastState.fastQuery_spec`: exact fast-mode lookup correctness for all seeds.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset
open scoped BigOperators

/-! ## Section 4: `ValidFastState`, `ValidWhpState`, `whpInitPure_spec`, and `fastQuery_spec` -/

/-- Relational map characterization for a `BTreeSlice` indexing `{loc < X | P loc}` under `f`. -/
@[expose] def SliceMapRel (f : ℕ → ℕ) (P : ℕ → Prop) (X : ℕ) (m : ℕ → Option ℕ) : Prop :=
  (∀ fp, m fp = none ↔ ∀ loc < X, P loc → f loc ≠ fp) ∧
  (∀ fp loc, m fp = some loc ↔ loc < X ∧ P loc ∧ f loc = fp)

/-- Relational map characterization for a `BufTrie` indexing `{b < M, loc < bktCnt b | locSt = tag}`
under `rKeyOf`. -/
@[expose] def BufMapRel (M tag : ℕ) (bktCnt : ℕ → ℕ) (locSt rKeyOf : ℕ → ℕ → ℕ)
    (m : ℕ → Option (ℕ × ℕ)) : Prop :=
  (∀ rk, m rk = none ↔ ∀ b < M, ∀ loc < bktCnt b, locSt b loc = tag → rKeyOf b loc ≠ rk) ∧
  (∀ rk b loc, m rk = some (b, loc) ↔
    b < M ∧ loc < bktCnt b ∧ locSt b loc = tag ∧ rKeyOf b loc = rk)

theorem SliceMapRel.empty_of_not (f : ℕ → ℕ) (P : ℕ → Prop) (X : ℕ)
    (hnone : ∀ loc < X, ¬P loc) :
    SliceMapRel f P X (fun _ => none) :=
  ⟨fun _ => ⟨fun _ loc hlt hp => absurd hp (hnone loc hlt), fun _ => rfl⟩,
    fun _ _ => ⟨nofun, fun ⟨hlt, hp, _⟩ => absurd hp (hnone _ hlt)⟩⟩

theorem BufMapRel.empty_of_not (M tag : ℕ) (bktCnt : ℕ → ℕ) (locSt rKeyOf : ℕ → ℕ → ℕ)
    (hnone : ∀ b < M, ∀ loc < bktCnt b, locSt b loc ≠ tag) :
    BufMapRel M tag bktCnt locSt rKeyOf (fun _ => none) :=
  ⟨fun _ => ⟨fun _ b hb loc hloc hst => absurd hst (hnone b hb loc hloc), fun _ => rfl⟩,
    fun _ b loc => ⟨nofun, fun ⟨hb, hloc, hst, _⟩ => absurd hst (hnone b hb loc hloc)⟩⟩

/-- Global epoch stage invariant across Stages `0 .. 5`. -/
@[expose] def ValidEpochStage (c U n_max : ℕ) (θ : SeedWhp c U n_max)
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
       (16 ≤ fs.rebScanCursor ∧ fs.rebScanCursor < fs.bktCount b_cur ∧
        16 * fs.rebInsCount + 16 ≤ 17 * fs.rebScanCursor)) ∧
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

/-- Per-bucket Overmars shadow-rebuild invariant in `ValidFastState`. -/
@[expose] def OvermarsBucketInv (c U n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) (b : ℕ) : Prop :=
  (fs.overmarsActive b = 0 ∧ fs.liveInsCount b < 5 * (slabScale n_max) ^ 12) ∨
  (fs.overmarsActive b = 1 ∧
    16 ≤ fs.overmarsCursor b ∧
    fs.overmarsCursor b < fs.bktCount b ∧
    16 * (fs.liveInsCount b - 5 * (slabScale n_max) ^ 12) ≤ fs.overmarsCursor b ∧
    16 * fs.overmarsInsCount b + 16 ≤ 17 * fs.overmarsCursor b ∧
    ∃ omMap,
      ValidWhpSlice n_max (fs.overmarsInsCount b) (fs.slices (fs.overmarsSliceIdx b)) omMap ∧
      SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
        (fs.overmarsCursor b) omMap)

/-- The dictionary representation, memory layout and live lookups that remain valid even
between rebuilding a bucket and ticking the epoch clock. -/
structure CoreFastInv (c U V n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) (dict : State U) : Prop where
  hth : whpThreshold c ≤ n_max
  curEp_or : fs.curEp = 0 ∨ fs.curEp = 1
  epochClock_lt : fs.epochClock < qEpochWhp n_max
  rebStage_le : fs.rebStage ≤ 5
  rebCollision_zero : fs.rebCollision = 0
  qv_global : ∀ p, fs.quotArr p < 2 ^ quotBitsWhp U n_max ∧ fs.valArr p < max V 1
  bktCount_le : ∀ b < numBucketsWhp n_max, fs.bktCount b ≤ totalLocalCoordsWhp n_max
  bktCount_ge_zero : ∀ b, numBucketsWhp n_max ≤ b → fs.bktCount b = 0
  locState_active : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
    1 ≤ fs.locState b loc ∧ fs.locState b loc ≤ 3
  locState_inactive : ∀ b loc, ¬(b < numBucketsWhp n_max ∧ loc < fs.bktCount b) →
    fs.locState b loc = 0
  active_item : ∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b,
    let kv := fs.keyValAt c U n_max θ.bkt b loc
    kv < U ∧
    feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) kv = b ∧
    keyQuotient (bWhp n_max) kv = fs.quotArr (fs.physSlot n_max b loc) ∧
    fs.valArr (fs.physSlot n_max b loc) < V
  quot_inj : ∀ b < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b, ∀ l₂ < fs.bktCount b,
    fs.quotArr (fs.physSlot n_max b l₁) = fs.quotArr (fs.physSlot n_max b l₂) → l₁ = l₂
  dict_map : ∀ u : Fin U,
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let q := keyQuotient (bWhp n_max) u.val
    (dict u = none ↔ ∀ loc < fs.bktCount b, fs.quotArr (fs.physSlot n_max b loc) ≠ q) ∧
    (∀ v, dict u = some v ↔
      ∃ loc < fs.bktCount b,
        fs.quotArr (fs.physSlot n_max b loc) = q ∧
        fs.valArr (fs.physSlot n_max b loc) = v)
  poolFreeTop_le : fs.poolFreeTop ≤ poolSizeWhp n_max
  backPtr_valid : ∀ b < numBucketsWhp n_max, ∀ k < fs.bktCount b - capFrontWhp n_max,
    fs.backPtr b k < poolSizeWhp n_max ∧
    fs.poolOwner (fs.backPtr b k) = b * capBackWhp n_max + k
  freeStack_lt : ∀ j < fs.poolFreeTop, fs.poolFreeStack j < poolSizeWhp n_max
  backPtr_inj : ∀ b₁ < numBucketsWhp n_max, ∀ k₁ < fs.bktCount b₁ - capFrontWhp n_max,
    ∀ b₂ < numBucketsWhp n_max, ∀ k₂ < fs.bktCount b₂ - capFrontWhp n_max,
      fs.backPtr b₁ k₁ = fs.backPtr b₂ k₂ → b₁ = b₂ ∧ k₁ = k₂
  freeStack_inj : ∀ j₁ < fs.poolFreeTop, ∀ j₂ < fs.poolFreeTop,
    fs.poolFreeStack j₁ = fs.poolFreeStack j₂ → j₁ = j₂
  back_free_disj : ∀ b < numBucketsWhp n_max, ∀ k < fs.bktCount b - capFrontWhp n_max,
    ∀ j < fs.poolFreeTop, fs.backPtr b k ≠ fs.poolFreeStack j
  pool_conservation : fs.poolFreeTop +
    ∑ b ∈ range (numBucketsWhp n_max), (fs.bktCount b - capFrontWhp n_max) = poolSizeWhp n_max
  roles_valid : ∀ b < numBucketsWhp n_max,
    fs.liveRole b < 3 ∧ fs.overmarsRole b < 3 ∧ fs.liveRole b ≠ fs.overmarsRole b
  bktSalt_lt : ∀ b < numBucketsWhp n_max, fs.bktSalt b < sMaxWhp c n_max
  live_fp_inj : ∀ b < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b, ∀ l₂ < fs.bktCount b,
    inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b l₁) = true →
    inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b l₂) = true →
    fs.fpAt c U n_max θ (fs.bktSalt b) b l₁ = fs.fpAt c U n_max θ (fs.bktSalt b) b l₂ →
    l₁ = l₂
  live_valid : ∀ b < numBucketsWhp n_max,
    ∃ liveMap,
      ValidWhpSlice n_max (fs.liveInsCount b) (fs.slices (fs.liveSliceIdx b)) liveMap ∧
      SliceMapRel (fs.fpAt c U n_max θ (fs.bktSalt b) b)
        (fun loc => inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true)
        (fs.bktCount b) liveMap
  rKey_buf_inj : ∀ b₁ < numBucketsWhp n_max, ∀ l₁ < fs.bktCount b₁,
    ∀ b₂ < numBucketsWhp n_max, ∀ l₂ < fs.bktCount b₂,
      2 ≤ fs.locState b₁ l₁ → 2 ≤ fs.locState b₂ l₂ →
      fs.rKeyAt c U n_max θ b₁ l₁ = fs.rKeyAt c U n_max θ b₂ l₂ →
      b₁ = b₂ ∧ l₁ = l₂
  bufCur_valid :
    (fs.buf fs.curEp).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
    (fs.buf fs.curEp).nodeAlloc ≤ 1 + cTabWhp c * (fs.buf fs.curEp).itemAlloc ∧
    ∃ curMap,
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.curEp) curMap ∧
      BufMapRel (numBucketsWhp n_max) (2 + fs.curEp) fs.bktCount fs.locState
        (fs.rKeyAt c U n_max θ) curMap
  bufOld_valid :
    if fs.rebStage ≤ 3 then
      (fs.buf fs.oldEp).itemAlloc ≤ 2 * sMaxWhp c n_max ∧
      (fs.buf fs.oldEp).nodeAlloc ≤ 1 + cTabWhp c * (fs.buf fs.oldEp).itemAlloc ∧
      ∃ oldMap,
        ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) oldMap ∧
        BufMapRel (numBucketsWhp n_max) (2 + fs.oldEp) fs.bktCount fs.locState
          (fs.rKeyAt c U n_max θ) oldMap
    else if fs.rebStage = 4 then
      (∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b, fs.locState b loc ≠ 2 + fs.oldEp) ∧
      ClearableBufTrie (fs.buf fs.oldEp) ∧
      (fs.buf fs.oldEp).nodeAlloc ≤ 1 + cTabWhp c * (2 * sMaxWhp c n_max)
    else
      (∀ b < numBucketsWhp n_max, ∀ loc < fs.bktCount b, fs.locState b loc ≠ 2 + fs.oldEp) ∧
      ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) (fun _ => none) ∧
      (fs.buf fs.oldEp).nodeAlloc = 1 ∧
      (fs.buf fs.oldEp).itemAlloc = 0

/-- Complete deterministic invariant of `FastState` valid for **every** static seed `θ`. -/
structure ValidFastState (c U V n_max : ℕ) (θ : SeedWhp c U n_max)
    (fs : FastState) (dict : State U) : Prop
    extends toCore : CoreFastInv c U V n_max θ fs dict where
  /-- Each bucket satisfies the shadow-rebuild invariant after its update. -/
  overmars_valid : ∀ b < numBucketsWhp n_max, OvermarsBucketInv c U n_max θ fs b
  /-- The current epoch satisfies its stage-specific cursor and buffer bounds. -/
  stage_valid : ValidEpochStage c U n_max θ fs

/-- Combined representation invariant for `WhpDictState` across all `n_max`. -/
@[expose] def ValidWhpState (c U V n_max : ℕ) (θ : SeedWhp c U n_max)
    (st : WhpDictState) (dict : State U) : Prop :=
  match st with
  | .small sm => n_max < whpThreshold c ∧ ValidSmallState U V n_max sm dict
  | .fast fs => ValidFastState c U V n_max θ fs dict
  | .fallback csr =>
    whpThreshold c ≤ n_max ∧
    ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict ∧
    (∀ p, csr.qArr p < 2 ^ quotBitsWhp U n_max ∧ csr.vArr p < max V 1)

theorem validFastState_empty {c U V n_max : ℕ} (hth : whpThreshold c ≤ n_max)
    (θ : SeedWhp c U n_max) :
    ValidFastState c U V n_max θ (emptyFastState n_max) (Dictionary.empty U) := by
  have hq_pos : 0 < qEpochWhp n_max := by
    unfold qEpochWhp; have := slabScale_pos n_max; positivity
  refine
    { hth := hth
      curEp_or := Or.inl rfl
      epochClock_lt := hq_pos
      rebStage_le := le_rfl
      rebCollision_zero := rfl
      qv_global := fun _ => ⟨Nat.two_pow_pos _, by positivity⟩
      bktCount_le := fun _ _ => Nat.zero_le _
      bktCount_ge_zero := fun _ _ => rfl
      locState_active := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      locState_inactive := fun _ _ _ => rfl
      active_item := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      quot_inj := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      dict_map := fun u => ⟨by simp [Dictionary.empty, emptyFastState],
        fun v => by simp [Dictionary.empty, emptyFastState]⟩
      poolFreeTop_le := le_rfl
      backPtr_valid := fun _ _ _ h => by simp [emptyFastState] at h
      freeStack_lt := fun j hj => by
        dsimp only [emptyFastState] at hj ⊢; simp [hj]
      backPtr_inj := fun _ _ _ h => by simp [emptyFastState] at h
      freeStack_inj := fun j₁ hj₁ j₂ hj₂ heq => by
        dsimp only [emptyFastState] at hj₁ hj₂ heq
        simpa [hj₁, hj₂] using heq
      back_free_disj := fun _ _ _ h => by simp [emptyFastState] at h
      pool_conservation := by simp [emptyFastState]
      roles_valid := fun _ _ => by simp [emptyFastState]
      bktSalt_lt := fun _ _ => sMaxWhp_pos c n_max
      live_fp_inj := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      live_valid := fun _ _ => ⟨fun _ => none, validWhpSlice_zero _ 0 _,
        SliceMapRel.empty_of_not _ _ 0 fun _ h => absurd h (Nat.not_lt_zero _)⟩
      overmars_valid := fun _ _ => Or.inl ⟨rfl, by
        dsimp only [emptyFastState]; have := slabScale_pos n_max; positivity⟩
      rKey_buf_inj := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
      bufCur_valid := ⟨Nat.zero_le _, by simp [emptyFastState, emptyBufTrie],
        fun _ => none, validBufTrie_empty _ _,
        BufMapRel.empty_of_not _ _ _ _ _ fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      bufOld_valid := by
        simp +decide only [emptyFastState, FastState.oldEp, implies_true, and_true, true_and]
        exact validBufTrie_empty _ _
      stage_valid := by simp [ValidEpochStage, emptyFastState] }

/-- `whpInitPure` satisfies `ValidWhpState` for `Dictionary.empty U`. -/
theorem whpInitPure_spec (c U V n_max : ℕ) (θ : SeedWhp c U n_max) :
    ValidWhpState c U V n_max θ (whpInitPure c n_max) (Dictionary.empty U) := by
  unfold whpInitPure
  split_ifs with hsm
  · exact ⟨hsm, validSmallState_empty U V n_max⟩
  · exact validFastState_empty (Nat.le_of_not_lt hsm) θ

theorem ValidFastState.liveInsCount_le {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict)
    {b : ℕ} (hb : b < numBucketsWhp n_max) :
    fs.liveInsCount b ≤ 8 * (slabScale n_max) ^ 12 := by
  have hcf_le : capFrontWhp n_max ≤ 2 * (slabScale n_max) ^ 12 :=
    (Nat.sub_le _ _).trans (Nat.div_le_of_le_mul
      (by linarith [n_max_le_two_mul_numBuckets_scale_pow12 n_max]))
  have htot_le : totalLocalCoordsWhp n_max ≤ 3 * (slabScale n_max) ^ 12 := by
    have hcb_le : capBackWhp n_max ≤ (slabScale n_max) ^ 12 := by
      calc capBackWhp n_max = 2 * (slabScale n_max) ^ 11 := rfl
        _ ≤ slabScale n_max * (slabScale n_max) ^ 11 :=
          Nat.mul_le_mul_right _ (two_le_slabScale n_max)
        _ = (slabScale n_max) ^ 12 := by ring
    unfold totalLocalCoordsWhp
    omega
  rcases hv.overmars_valid b hb with ⟨_, hlt⟩ | ⟨_, _, hcur_lt, hlin, _⟩
  · omega
  · have := (hcur_lt.le.trans (hv.bktCount_le b hb)).trans htot_le
    omega

/-- Exact soundness and completeness of `fastFindLoc` for **every** seed `θ`:
* If `fastFindLoc` returns `some loc`, then `loc < fs.bktCount b` and `quotArr (physSlot b loc) =
  keyQuotient u.val`;
* If `fastFindLoc` returns `none`, then `dict u = none`. -/
theorem ValidFastState.fastFindLoc_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict) (u : Fin U) :
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val
    let q := keyQuotient (bWhp n_max) u.val
    match fastFindLoc c U n_max θ fs u with
    | some loc => loc < fs.bktCount b ∧ fs.quotArr (fs.physSlot n_max b loc) = q
    | none => dict u = none := by
  set h1 := bktHash c U n_max θ.bkt
  set b := feistelBucket (bWhp n_max) h1 u.val with hb_def
  set q := keyQuotient (bWhp n_max) u.val with hq_def
  set rKey := fpReducedKey c U n_max θ.fp u with hrk_def
  set fp := fpOfSalt c U n_max θ.fp (fs.bktSalt b) u with hfp_def
  have hb_lt : b < numBucketsWhp n_max := feistelBucket_lt (bWhp n_max) h1 u.val
  have hrk_lt : rKey < 2 ^ (cTabWhp c * bCharWhp n_max) := fpReducedKey_lt c U n_max θ.fp u
  obtain ⟨_, _, curMap, hcurV, hcurRel⟩ := hv.bufCur_valid
  obtain ⟨liveMap, hliveV, hliveRel⟩ := hv.live_valid b hb_lt
  have hmatch_iff (b' loc : ℕ) :
      fs.matchesKey n_max b q b' loc = true ↔
        b' = b ∧ loc < fs.bktCount b ∧ fs.quotArr (fs.physSlot n_max b loc) = q := by
    simp [FastState.matchesKey, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have key_from_quotient (loc : ℕ) (hquot : fs.quotArr (fs.physSlot n_max b loc) = q) :
      fs.keyValAt c U n_max θ.bkt b loc = u.val := by
    rw [FastState.keyValAt, hquot]
    exact feistelReconstruct_feistelBucket (bWhp n_max) h1 u.val
  let checked (entry : Option (ℕ × ℕ)) : Option ℕ := match entry with
    | some (b', loc) => if fs.matchesKey n_max b q b' loc then some loc else none
    | none => none
  let BufferCases (ep : ℕ) (candidate : Option ℕ) : Prop :=
    (∃ loc, candidate = some loc ∧ loc < fs.bktCount b ∧
      fs.quotArr (fs.physSlot n_max b loc) = q) ∨
    (candidate = none ∧ ∀ loc < fs.bktCount b, fs.quotArr (fs.physSlot n_max b loc) = q →
      fs.locState b loc ≠ 2 + ep)
  have check_buffer (ep : ℕ) (m : ℕ → Option (ℕ × ℕ))
      (hm : BufMapRel (numBucketsWhp n_max) (2 + ep) fs.bktCount fs.locState
        (fs.rKeyAt c U n_max θ) m) : BufferCases ep (checked (m rKey)) := by
    have reduced_key (loc : ℕ) (hquot : fs.quotArr (fs.physSlot n_max b loc) = q) :
        fs.rKeyAt c U n_max θ b loc = rKey := by
      simp [FastState.rKeyAt, key_from_quotient loc hquot, u.isLt, rKey]
    rcases hentry : m rKey with _ | ⟨b', loc'⟩
    · exact Or.inr ⟨rfl, fun loc hloc hquot hst =>
        ((hm.1 rKey).mp hentry b hb_lt loc hloc hst) (reduced_key loc hquot)⟩
    · by_cases hmatch : fs.matchesKey n_max b q b' loc' = true
      · exact Or.inl ⟨loc', by simp [checked, hmatch], ((hmatch_iff b' loc').mp hmatch).2⟩
      · refine Or.inr ⟨by simp [checked, hmatch], fun loc hloc hquot hst => ?_⟩
        obtain ⟨hb', hloc', hst', hrk'⟩ := (hm.2 rKey b' loc').mp hentry
        obtain ⟨rfl, rfl⟩ := hv.rKey_buf_inj b' hb' loc' hloc' b hb_lt loc hloc
          (hst' ▸ Nat.le_add_right 2 ep) (hst ▸ Nat.le_add_right 2 ep)
          (hrk'.trans (reduced_key loc hquot).symm)
        exact hmatch ((hmatch_iff b loc').mpr ⟨rfl, hloc, hquot⟩)
  have hstep1 : fastFindLoc c U n_max θ fs u =
      match checked (curMap rKey) with
      | some loc => some loc
      | none => match (if fs.rebStage ≤ 3 then
          checked (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey) else none) with
        | some loc => some loc
        | none => match liveMap fp with
          | some loc => if fs.matchesKey n_max b q b loc then some loc else none
          | none => none := by
    dsimp only [fastFindLoc, checked]
    rw [← hb_def, ← hq_def, ← hrk_def, hcurV.lookup_eq hrk_lt, ← hfp_def,
      hliveV.lookup_eq hv.hth (hv.liveInsCount_le hb_lt) (fpOfSalt_lt θ.fp _ u)]
    cases curMap rKey <;> cases bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey <;>
      cases liveMap fp <;> rfl
  rw [hstep1]
  rcases check_buffer fs.curEp curMap hcurRel with ⟨loc, hc1_eq, hlt, hqe⟩ | ⟨hc1_none, hnot_cur⟩
  · exact hc1_eq.symm ▸ ⟨hlt, hqe⟩
  · rw [hc1_none]
    have hc2_cases : BufferCases fs.oldEp (if fs.rebStage ≤ 3 then
        checked (bufLookup (cTabWhp c) (bCharWhp n_max) (fs.buf fs.oldEp) rKey) else none) := by
      have hold := hv.bufOld_valid
      by_cases hst3 : fs.rebStage ≤ 3
      · simp only [hst3, ↓reduceIte] at hold ⊢
        obtain ⟨_, _, oldMap, holdV, holdRel⟩ := hold
        rw [holdV.lookup_eq hrk_lt]
        exact check_buffer fs.oldEp oldMap holdRel
      · simp only [hst3, ↓reduceIte] at hold ⊢
        exact Or.inr ⟨rfl, fun loc hloc _ => by split_ifs at hold <;> exact hold.1 b hb_lt loc hloc⟩
    rcases hc2_cases with ⟨loc, hc2_eq, hlt, hqe⟩ | ⟨hc2_none, hnot_old⟩
    · exact hc2_eq.symm ▸ ⟨hlt, hqe⟩
    · rw [hc2_none]
      have live_entry (loc : ℕ) (hloc : loc < fs.bktCount b)
          (hq_eq : fs.quotArr (fs.physSlot n_max b loc) = q) :
          inLiveTree fs.rebStage fs.oldEp (fs.rebDoneFlag b) (fs.locState b loc) = true ∧
            fs.fpAt c U n_max θ (fs.bktSalt b) b loc = fp := by
        have hst1 : fs.locState b loc = 1 := by
          have := hv.locState_active b hb_lt loc hloc
          have := hnot_cur loc hloc hq_eq
          have := hnot_old loc hloc hq_eq
          rcases hv.curEp_or with hc | hc <;> simp only [FastState.oldEp, hc] at * <;> omega
        exact ⟨by simp [inLiveTree, hst1],
          by simp [FastState.fpAt, fp, fpOfSalt, hv.bktSalt_lt b hb_lt,
            key_from_quotient loc hq_eq, u.isLt]⟩
      cases hlm : liveMap fp with
      | none =>
        exact (hv.dict_map u).1.mpr fun loc hloc hq_eq =>
          let ⟨hinL, hfp_loc⟩ := live_entry loc hloc hq_eq
          (hliveRel.1 fp).mp hlm loc hloc hinL hfp_loc
      | some loc' =>
        dsimp only
        split_ifs with hm_ok
        · exact ((hmatch_iff b loc').mp hm_ok).2
        · obtain ⟨hloc', hinL', hfp'⟩ := (hliveRel.2 fp loc').mp hlm
          exact (hv.dict_map u).1.mpr fun loc hloc hq_eq =>
            let ⟨hinL, hfp_loc⟩ := live_entry loc hloc hq_eq
            hm_ok ((hv.live_fp_inj b hb_lt loc' hloc' loc hloc hinL' hinL
              (hfp'.trans hfp_loc.symm)).symm ▸ (hmatch_iff b loc).mpr ⟨rfl, hloc, hq_eq⟩)

/-- `fastQuery` returns `dict u` for **every** seed `θ` whenever `ValidFastState` holds. -/
theorem ValidFastState.fastQuery_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {dict : State U} (hv : ValidFastState c U V n_max θ fs dict) (u : Fin U) :
    fastQuery c U n_max θ fs u = dict u := by
  have hfl := hv.fastFindLoc_spec u
  unfold fastQuery
  cases h : fastFindLoc c U n_max θ fs u <;> rw [h] at hfl
  · exact hfl.symm
  · exact (((hv.dict_map u).2 _).mpr ⟨_, hfl.1, hfl.2, rfl⟩).symm


end Cslib.DataStructure.Dictionary.SuccinctWhp
