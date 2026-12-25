/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Promote
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Root Value Pool: Hysteresis Potentials, Init, and Amortized `O(1)` Push-Back

Completes the initialization and push-back side of the shared level-1 root value pool toward
`#5349` ([LiLiangYuZhou2024], Sections 5.2, 5.3, and 5.6, `arXiv:2310.20536v1`, stacked on
`RootPool.Promote`), leaving demotion and amortized pop-back to `RootPoolPop`:
* Zero-initial-value hysteresis potential `rootSlabPot` / `rootPoolPot` with single-step
  push/pop amortization inequalities (`rootSlabPot_push_no_promote`, `rootSlabPot_push_promote`,
  `rootSlabPot_pop_no_demote`, `rootSlabPot_pop_demote`, `rootSlabPot_le_count`).
* `O(N_1)` worst-case directory initialization `poolInitDirGenProg` (`cost ≤ 4 * e.numRoots + 8`),
  certified by `poolInitDir_framedTriple` (`Memory.FramedTriple`) and `realizes_poolInitDirGen`
  (`Realizes .exact`).
* Amortized `O(1)` push-back `poolPushBackGenProg` (`cost + 46 * pot' ≤ 46 * pot + 92`, worst-case
  `cost ≤ 46 * e.slabSize + 46`), appending directly when `t_b + 1 < 2 * K` and promoting via
  `promoteRootSlabGenProg` when `t_b + 1 = 2 * K`, certified by `poolPushBack_framedTriple` and
  `realizes_poolPushBackGen`.

## Main definitions

* `rootSlabPot`, `rootPoolPot`: zero-initial-value hysteresis potential for a single root and its
  sum across all `u₁ < e.numRoots`.
* `poolInitDirGenProg`, `PoolInitDirPre`: parameter-free (`¬ReadsWidth`) `O(N_1)` directory
  initializer and admissibility domain.
* `poolPushBackGenProg`, `PoolPushBackPre`: parameter-free (`¬ReadsWidth`) amortized `O(1)`
  push-back program and admissibility domain.

## Main results

* `rootSlabPot_push_no_promote`, `rootSlabPot_push_promote`, `rootSlabPot_pop_no_demote`,
  `rootSlabPot_pop_demote`, `rootSlabPot_le_count`: potential invariants.
* `RootPoolRep.preserveOldSlabs`, `RootPoolRep.preserveSlabs_of_tailOp`: representation
  preservation across old-slab directory and slot updates.
* `rootPoolPot_update_le`: single-root hysteresis potential lifting to `rootPoolPot`.
* `poolInitDir_framedTriple`, `realizes_poolInitDirGen`: `Memory.FramedTriple` and `Realizes .exact`
  certificates for `poolInitDirGenProg`.
* `poolPushBack_framedTriple`, `realizes_poolPushBackGen`: `Memory.FramedTriple` (including
  `cost + 46 * pot' ≤ 46 * pot + 92`) and `Realizes .exact` certificates for `poolPushBackGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Finset

/-! ## Section 1: Hysteresis Potentials (`rootSlabPot`, `rootPoolPot`) -/

/-- Zero-initial-value hysteresis potential for a single root's slab/tail split:
* `rootSlabPot K 0 0 = 0`,
* drops from `K - 1` to `0` on `2 * K` promotion (`t = 2 * K - 1 ↦ q + 1, t' = K`),
* drops from `K` to `≤ 1` (`Δ ≥ K - 1`) on `t = 0, q ≥ 1` demotion+pop (`q ↦ q - 1, t' = K - 1`),
* increases by at most `1` on any non-promoting push or non-demoting pop. -/
@[expose] def rootSlabPot (K count q : ℕ) : ℕ :=
  if q = 0 then count - K
  else (K - (count - q * K)) + ((count - q * K) - K)

/-- Empty root has zero slab/tail potential. -/
@[simp] theorem rootSlabPot_zero (K : ℕ) : rootSlabPot K 0 0 = 0 :=
  Nat.zero_sub K

/-- Non-promoting push increases `rootSlabPot` by at most `1`. -/
theorem rootSlabPot_push_no_promote {K count q : ℕ} :
    rootSlabPot K (count + 1) q ≤ rootSlabPot K count q + 1 := by
  by_cases hq : q = 0 <;> simp only [rootSlabPot, hq, ↓reduceIte] <;> omega

/-- Promoting push (`t = 2 * K - 1 ↦ q + 1, t' = K`) releases `K - 1` potential units. -/
theorem rootSlabPot_push_promote {K count q : ℕ} (hK : 1 ≤ K) (ht : count - q * K = 2 * K - 1) :
    rootSlabPot K (count + 1) (q + 1) + (K - 1) = rootSlabPot K count q := by
  have hcount : count + 1 = (q + 1) * K + K := Nat.add_one_mul q K ▸ by omega
  by_cases hq : q = 0 <;>
    simp only [rootSlabPot, hq, Nat.succ_ne_zero, ↓reduceIte, hcount, Nat.add_sub_cancel_left,
      Nat.zero_mul, Nat.sub_zero] at ht ⊢ <;> omega

/-- Non-demoting pop decreases `count` while increasing `rootSlabPot` by at most `1`. -/
theorem rootSlabPot_pop_no_demote {K count q : ℕ} :
    rootSlabPot K (count - 1) q ≤ rootSlabPot K count q + 1 := by
  by_cases hq : q = 0 <;> simp only [rootSlabPot, hq, ↓reduceIte] <;> omega

/-- Demoting pop (`q ≥ 1`, `t = 0`) releases at least `K - 1` potential units. -/
theorem rootSlabPot_pop_demote {K count q : ℕ} (hq1 : 1 ≤ q) (ht0 : count = q * K) :
    rootSlabPot K (count - 1) (q - 1) + (K - 1) ≤ rootSlabPot K count q := by
  have hq_mul : q * K = (q - 1) * K + K := Nat.sub_add_cancel hq1 ▸ Nat.add_one_mul (q - 1) K
  have hsub : (q - 1) * K + K - 1 - (q - 1) * K = K - 1 := by omega
  by_cases hq : q - 1 = 0 <;>
    simp only [rootSlabPot, hq, Nat.ne_of_gt hq1, ↓reduceIte, ht0, Nat.sub_self, Nat.sub_zero,
      hq_mul, hsub, Nat.zero_mul] <;> omega

/-- Single-root potential never exceeds its live element count. -/
theorem rootSlabPot_le_count {K count q : ℕ} (hqK : q * K ≤ count) :
    rootSlabPot K count q ≤ count := by
  by_cases hq : q = 0
  · simpa only [rootSlabPot, hq, ↓reduceIte] using Nat.sub_le count K
  · have := Nat.le_mul_of_pos_left K (Nat.pos_of_ne_zero hq)
    simp only [rootSlabPot, hq, ↓reduceIte]
    omega

/-- Sum of `rootSlabPot` across all `u₁ < e.numRoots`. -/
@[expose] def rootPoolPot (e : RootPoolEnv) (counts : ℕ → ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ u₁ ∈ range e.numRoots,
    rootSlabPot e.slabSize (counts u₁) (readDirField e mem (dirSlabCntIdx u₁))

/-- Zero counts and zero slab counts yield zero total root-pool potential. -/
@[simp] theorem rootPoolPot_zero (e : RootPoolEnv) (mem : ℕ → ℕ)
    (hq0 : ∀ u₁ < e.numRoots, readDirField e mem (dirSlabCntIdx u₁) = 0) :
    rootPoolPot e (fun _ => 0) mem = 0 :=
  Finset.sum_eq_zero fun u₁ hu₁ => by rw [hq0 u₁ (mem_range.mp hu₁), rootSlabPot_zero]

/-! ## Section 2: `O(N_1)` Directory Initialization (`poolInitDirGenProg`) -/

private def poolZeroDirStepGenProg : RootPoolEnv × ℕ → Memory.Prog Unit
  | (e, idx) => writeDirFieldGenProg (e, (idx, 0))

private def PoolZeroDirStepPre (w : ℕ) : RootPoolEnv × ℕ → Memory.State → Prop
  | (e, idx), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      idx < 2 + e.numRoots

private theorem realizes_poolZeroDirStepGen :
    Realizes .exact poolZeroDirStepGenProg WordEncoding.encode WordEncoding.encode
      PoolZeroDirStepPre (fun _ _ => 0) := by
  realize [realizes_writeDirFieldGen]
  rcases d with ⟨e, idx⟩
  obtain ⟨totalBits, V, hv, hfr, hidx⟩ := h
  exact ⟨totalBits, V, hv, hfr, by wram_omega, Nat.two_pow_pos e.ptrBits⟩

private theorem poolInitDirLoop_framed {w totalBits V : ℕ} {e : RootPoolEnv}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    forRangeSafe poolZeroDirStepGenProg PoolZeroDirStepPre w e (2 + e.numRoots) s ∧
      Memory.FramedTriple w s (forRangeProg poolZeroDirStepGenProg e (2 + e.numRoots))
        (4 * (2 + e.numRoots))
        (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        (∀ j < 2 + e.numRoots, readDirField e t.mem j = 0) ∧
        (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
          readBitsAt e.streamBase off width w t.mem =
            readBitsAt e.streamBase off width w s.mem) :=
  forRangeProg_framed
    (fun k t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < k, readDirField e t.mem j = 0) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem))
    ⟨rfl, hwf, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hfr_t, hwf_t, hz_k, hdis_k⟩ _ => ⟨⟨totalBits, V, hv, hfr_t ▸ hfr, hk⟩,
      ((writeDirField_framedTriple hv hwf_t (hfr_t ▸ hfr) (by wram_omega)
        (Nat.two_pow_pos e.ptrBits)).wellFormed hwf_t).mono le_rfl
        fun _ t' ⟨⟨hfr', hself, hoth, _, hdis'⟩, hwf'⟩ =>
          ⟨hfr'.trans hfr_t, hwf', fun j hj => (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
            (· ▸ hself) fun hlt => (hoth j hlt.ne).trans (hz_k j hlt),
            fun off width hd => (hdis' off width hd).trans (hdis_k off width hd)⟩⟩)
    fun _ hi _ => hi

/-- Zero the `2 + e.numRoots` header fields (`dirSUsed`, `dirTUsed`, `dirSlabCnt[0 .. N_1 - 1]`)
of `RootPoolEnv` in `O(N_1)` worst-case steps, establishing `RootPoolRep` and `rootPoolPot = 0`. -/
def poolInitDirGenProg : RootPoolEnv → Memory.Prog Unit
  | e => forRangeProg poolZeroDirStepGenProg e (2 + e.numRoots)

/-- Admissibility domain for `poolInitDirGenProg`. -/
@[expose] def PoolInitDirPre (w : ℕ) : RootPoolEnv → Memory.State → Prop
  | e, s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `poolInitDirGenProg` (`cost ≤ 4 * e.numRoots + 8`),
establishing `RootPoolRep V e (fun _ => 0) (fun _ _ => 0)` and `rootPoolPot = 0`. -/
theorem poolInitDir_framedTriple {w totalBits V : ℕ} {e : RootPoolEnv} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (poolInitDirGenProg e) (4 * e.numRoots + 8)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      RootPoolRep V e (fun _ => 0) (fun _ _ => 0) t.mem ∧
      rootPoolPot e (fun _ => 0) t.mem = 0 ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) :=
  (poolInitDirLoop_framed hv hwf hfr).2.mono (by omega) fun _ t ⟨hfr_t, hwf_t, hz, hdis⟩ =>
    let hq0 : ∀ u < e.numRoots, readDirField e t.mem (dirSlabCntIdx u) = 0 :=
      fun u hu => hz (2 + u) (Nat.add_lt_add_left hu 2)
    ⟨hfr_t, hwf_t,
      ⟨(sum_const_zero (M := ℕ)).symm ▸ Nat.zero_le _,
        by rw [hz dirSUsedIdx (by wram_omega), hz dirTUsedIdx (by wram_omega), Nat.zero_mul,
          Nat.add_zero, sum_const_zero],
        fun u hu => by
          rw [hq0 u hu, Nat.zero_mul, Nat.sub_zero]
          exact ⟨Nat.zero_le _, le_rfl, Nat.mul_pos zero_lt_two hv.hslab,
            fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        fun u hu _ hj => (Nat.not_lt_zero _ (hq0 u hu ▸ hj)).elim,
        fun _ hs => (Nat.not_lt_zero _ (hz 0 (by omega) ▸ hs)).elim,
        fun u hu _ hord => (Nat.not_lt_zero _ (Nat.zero_sub _ ▸ hq0 u hu ▸ hord)).elim,
        fun _ ht => (Nat.not_lt_zero _ (hz 1 (by omega) ▸ ht)).elim⟩,
      rootPoolPot_zero e t.mem hq0, hdis⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolInitDirGenProg`. -/
theorem realizes_poolInitDirGen :
    Realizes .exact poolInitDirGenProg WordEncoding.encode WordEncoding.encode
      PoolInitDirPre (fun _ _ => 0) := by
  have hlp := realizes_forRangeProg realizes_poolZeroDirStepGen fun ⟨e, idx⟩ s =>
    (memoryCost_writeDirFieldGenProg e idx 0 s).symm ▸ Nat.le_add_left 1 3
  realize [hlp]
  · obtain ⟨totalBits, V, hv, _⟩ := h
    wram_omega [rootPool_dirFields_lt_pow hv]
  · obtain ⟨totalBits, V, hv, hfr⟩ := h
    exact (poolInitDirLoop_framed hv hmem hfr).1

/-! ## Section 3: Amortized `O(1)` Push-Back (`poolPushBackGenProg`) -/

/-- Append `val < V` at logical index `count_b = counts u₁` of root `u₁` in the shared root value
pool, promoting `K` tail entries into a full slab whenever `t_b + 1 = 2 * K`. -/
def poolPushBackGenProg : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (u₁, (count_b, val))) => do
    let q_b ← readDirFieldGenProg (e, 2 + u₁)
    let t_b ← pure (count_b - q_b * e.slabSize)
    poolRawTailInsertGenProg (e, (u₁, (t_b, val)))
    if t_b + 1 = 2 * e.slabSize then
      promoteRootSlabGenProg (e, (u₁, q_b))
    else
      pure ()

/-- Admissibility domain for `poolPushBackGenProg` on root `u₁` with `count_b = counts u₁`. -/
@[expose] def PoolPushBackPre (w : ℕ) : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (u₁, (count_b, val))), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧
      count_b = counts u₁ ∧
      count_b + 1 ≤ e.tableCap1 ∧
      (∑ u ∈ range e.numRoots, counts u) + 1 ≤ e.poolCap ∧
      val < V

private theorem tailInsert_val_eq {u₁ count_b val K : ℕ} {q : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    (hqK : q u₁ * K ≤ count_b) (u o : ℕ) :
    Function.update (fun u o => vals u (q u * K + o)) u₁
      (Function.update (fun o => vals u₁ (q u₁ * K + o)) (count_b - q u₁ * K) val) u o =
      Function.update vals u₁ (Function.update (vals u₁) count_b val) u (q u * K + o) := by
  rcases eq_or_ne u u₁ with rfl | hu
  · rcases eq_or_ne o (count_b - q u * K) with rfl | ho
    · rw [Function.update_self, Function.update_self, Function.update_self,
        Nat.add_sub_of_le hqK, Function.update_self]
    · rw [Function.update_self, Function.update_of_ne ho, Function.update_self,
        Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne hu, Function.update_of_ne hu]

private theorem poolPushBack_insert_raw_eq {V u₁ count_b val : ℕ}
    {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hu : u₁ < e.numRoots) (hcnt_eq : count_b = counts u₁)
    (hs_eq : readDirField e mem₁ dirSUsedIdx = readDirField e mem₀ dirSUsedIdx)
    (hprom : count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize + 1 = 2 * e.slabSize)
    (hraw1 : PoolRawTailRep V e (readDirField e mem₀ dirSUsedIdx * e.slabSize)
      (fun u o => (u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) *
        e.slabSize) ∨ (u = u₁ ∧ o = count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize))
      (Function.update (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize
        + o)) u₁ (Function.update (fun o => vals u₁ (readDirField e mem₀ (dirSlabCntIdx u₁) *
        e.slabSize + o)) (count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize) val))
      mem₁) :
    let q_b := readDirField e mem₀ (dirSlabCntIdx u₁)
    let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
    PoolRawTailRep V e (readDirField e mem₁ dirSUsedIdx * e.slabSize)
      (fun u o => if u = u₁ then o < 2 * e.slabSize else
        u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then vals' u₁ (q_b * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₁ := by
  have hqK0 := hcnt_eq ▸ (hrep.root_bounds u₁ hu).2.1
  refine hs_eq.symm ▸ hraw1.relabel le_rfl (fun u o => ?_) fun u o _ => ?_
  · rcases eq_or_ne u u₁ with rfl | hne
    · simp only [↓reduceIte, hu, true_and, ← hcnt_eq]
      omega
    · simp only [hne, ↓reduceIte, false_and, or_false]
  · rcases eq_or_ne u u₁ with rfl | hne
    · simpa only [↓reduceIte] using
        tailInsert_val_eq (q := fun u => readDirField e mem₀ (dirSlabCntIdx u)) (vals := vals)
          (val := val) hqK0 u o
    · rw [ite_eq_right hne, Function.update_of_ne hne]

/-- Preserve old-slab directory and slot invariants `< sNew` across pool updates that leave
existing slab descriptors, owner headers, and lower pool slots unchanged. -/
theorem RootPoolRep.preserveOldSlabs {V sNew : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hs_def : sNew = readDirField e mem₀ dirSUsedIdx)
    (hq_lt : ∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      j < readDirField e mem' (dirSlabCntIdx u))
    (hs_le : sNew ≤ readDirField e mem' dirSUsedIdx)
    (hd_rs : ∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      readDirField e mem' (dirRootSlabIdx e u j) = readDirField e mem₀ (dirRootSlabIdx e u j))
    (hd_sr : ∀ s < sNew,
      readDirField e mem' (dirSlabOwnerRootIdx e s) =
        readDirField e mem₀ (dirSlabOwnerRootIdx e s))
    (hd_so : ∀ s < sNew,
      readDirField e mem' (dirSlabOwnerOrdIdx e s) =
        readDirField e mem₀ (dirSlabOwnerOrdIdx e s))
    (hp_low : ∀ p < sNew * e.slabSize, readPoolSlot e mem' p = readPoolSlot e mem₀ p)
    (hvals : ∀ u < e.numRoots, ∀ idx < readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize,
      vals' u idx = vals u idx) :
    (∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      let s := readDirField e mem' (dirRootSlabIdx e u j)
      s < readDirField e mem' dirSUsedIdx ∧
      readDirField e mem' (dirSlabOwnerRootIdx e s) = u ∧
      readDirField e mem' (dirSlabOwnerOrdIdx e s) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem' (s * e.slabSize + off) = vals' u (j * e.slabSize + off)) ∧
    (∀ s < sNew,
      let u := readDirField e mem' (dirSlabOwnerRootIdx e s)
      let j := readDirField e mem' (dirSlabOwnerOrdIdx e s)
      u < e.numRoots ∧ j < readDirField e mem' (dirSlabCntIdx u) ∧
      readDirField e mem' (dirRootSlabIdx e u j) = s) := by
  refine ⟨fun u hu j hj => ?_, fun s hs => ?_⟩
  · obtain ⟨hs_lt, hsr_eq, hso_eq, hp_eq⟩ := hrep.slab_fwd u hu j hj
    have hs' : readDirField e mem₀ (dirRootSlabIdx e u j) < sNew := hs_def ▸ hs_lt
    dsimp only
    rw [hd_rs u hu j hj, hd_sr _ hs', hd_so _ hs', hsr_eq, hso_eq]
    exact ⟨hs'.trans_le hs_le, rfl, rfl, fun off hoff =>
      (hp_low _ ((Nat.add_lt_add_left hoff _).trans_le
        (Nat.add_one_mul _ _ ▸ Nat.mul_le_mul_right _ hs'))).trans
        ((hp_eq off hoff).trans (hvals u hu _ ((Nat.add_lt_add_left hoff _).trans_le
          (Nat.add_one_mul _ _ ▸ Nat.mul_le_mul_right _ hj))).symm)⟩
  · obtain ⟨hu_b, hj_b, hr_b⟩ := hrep.slab_bwd s (hs_def ▸ hs)
    dsimp only
    rw [hd_sr s hs, hd_so s hs]
    exact ⟨hu_b, hq_lt _ hu_b _ hj_b, (hd_rs _ hu_b _ hj_b).trans hr_b⟩

/-- Preserve `dirSUsedIdx`, per-root `dirSlabCntIdx`, and slab invariants across a tail-only
update leaving directory fields `< dirRootTailPosOff e` (except `dirTUsedIdx`) and pool slots
`< readDirField e mem₀ dirSUsedIdx * e.slabSize` unchanged. -/
theorem RootPoolRep.preserveSlabs_of_tailOp {V : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hd1_oth : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e mem₁ fidx = readDirField e mem₀ fidx)
    (hp1_low : ∀ p < readDirField e mem₀ dirSUsedIdx * e.slabSize,
      readPoolSlot e mem₁ p = readPoolSlot e mem₀ p)
    (hvals : ∀ u < e.numRoots, ∀ idx < readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize,
      vals' u idx = vals u idx) :
    readDirField e mem₁ dirSUsedIdx = readDirField e mem₀ dirSUsedIdx ∧
    (∀ u < e.numRoots,
      readDirField e mem₁ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) ∧
    (∀ u < e.numRoots, ∀ j < readDirField e mem₁ (dirSlabCntIdx u),
      let s := readDirField e mem₁ (dirRootSlabIdx e u j)
      s < readDirField e mem₁ dirSUsedIdx ∧
      readDirField e mem₁ (dirSlabOwnerRootIdx e s) = u ∧
      readDirField e mem₁ (dirSlabOwnerOrdIdx e s) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem₁ (s * e.slabSize + off) = vals' u (j * e.slabSize + off)) ∧
    (∀ sb < readDirField e mem₁ dirSUsedIdx,
      let u := readDirField e mem₁ (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem₁ (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₁ (dirSlabCntIdx u) ∧
      readDirField e mem₁ (dirRootSlabIdx e u j) = sb) := by
  have hsu1 : readDirField e mem₁ dirSUsedIdx = readDirField e mem₀ dirSUsedIdx :=
    hd1_oth dirSUsedIdx (by wram_omega) Nat.zero_ne_one
  have hd1_q u (hu : u < e.numRoots) :=
    hd1_oth _ (dir_slabCnt_lt_rtOff hu).2 (dir_slabCnt_lt_rtOff hu).1
  have hmps := hrep.sUsed_lt_maxPoolSlabs
  have h_slabs := hrep.preserveOldSlabs (vals' := vals') rfl
    (fun u hu j hj => hd1_q u hu ▸ hj) hsu1.symm.le
    (fun u hu j hj =>
      have := dirRootSlabIdx_lt_slabOwnerRootOff hu (hj.trans (hrep.slabCnt_lt_maxRootSlabs hu))
      hd1_oth _ (by wram_omega) (by wram_omega))
    (fun _ _ => hd1_oth _ (by wram_omega) (by wram_omega))
    (fun _ _ => hd1_oth _ (by wram_omega) (by wram_omega))
    hp1_low hvals
  exact ⟨hsu1, hd1_q, fun u hu j hj => h_slabs.1 u hu j (hd1_q u hu ▸ hj),
    fun sb hsb => h_slabs.2 sb (hsu1 ▸ hsb)⟩

private theorem push_vals_eq_old {u₁ count_b val : ℕ} {vals : ℕ → ℕ → ℕ}
    {u idx : ℕ} (hidx : u = u₁ → idx < count_b) :
    Function.update vals u₁ (Function.update (vals u₁) count_b val) u idx = vals u idx := by
  rcases eq_or_ne u u₁ with rfl | h
  · rw [Function.update_self, Function.update_of_ne (hidx rfl).ne]
  · rw [Function.update_of_ne h]

private theorem push_vals_lt {V u₁ count_b val : ℕ} {e : RootPoolEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem₀ : ℕ → ℕ} (hrep : RootPoolRep V e counts vals mem₀)
    (hu : u₁ < e.numRoots) (hcnt_eq : count_b = counts u₁) (hval : val < V) :
    ∀ idx < count_b + 1,
      Function.update vals u₁ (Function.update (vals u₁) count_b val) u₁ idx < V := by
  obtain ⟨_, _, _, hv_bd⟩ := hrep.root_bounds u₁ hu
  intro idx hi
  rcases (Nat.lt_add_one_iff.mp hi).eq_or_lt with rfl | hlt
  · rwa [Function.update_self, Function.update_self]
  · exact (push_vals_eq_old fun _ => hlt).symm ▸ hv_bd idx (hcnt_eq ▸ hlt)

private theorem rootPoolRep_of_tailInsert {V u₁ count_b val : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots) (hcnt_eq : count_b = counts u₁)
    (hval : val < V) (hcap_root : count_b + 1 ≤ e.tableCap1)
    (hcap_pool : (∑ u ∈ range e.numRoots, counts u) + 1 ≤ e.poolCap)
    (hnoprom : count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize + 1 ≠ 2 * e.slabSize)
    (htu1 : readDirField e mem₁ dirTUsedIdx = readDirField e mem₀ dirTUsedIdx + 1)
    (hd1_oth : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e mem₁ fidx = readDirField e mem₀ fidx)
    (hp1_low : ∀ p < readDirField e mem₀ dirSUsedIdx * e.slabSize,
      readPoolSlot e mem₁ p = readPoolSlot e mem₀ p)
    (hraw1 : PoolRawTailRep V e (readDirField e mem₀ dirSUsedIdx * e.slabSize)
      (fun u o => (u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) *
        e.slabSize) ∨ (u = u₁ ∧ o = count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize))
      (Function.update (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o))
        u₁ (Function.update (fun o => vals u₁ (readDirField e mem₀ (dirSlabCntIdx u₁) *
          e.slabSize + o)) (count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize) val))
      mem₁) :
    let counts' := Function.update counts u₁ (count_b + 1)
    let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
    RootPoolRep V e counts' vals' mem₁ := by
  obtain ⟨_, hqK_u, htb_u, _⟩ := hrep.root_bounds u₁ hu
  obtain ⟨hs1_su, hd1_q, hslab_f, hslab_b⟩ := hrep.preserveSlabs_of_tailOp
    (vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val))
    hd1_oth hp1_low fun u _ idx hi => push_vals_eq_old fun h => (h ▸ hi).trans_le (hcnt_eq ▸ hqK_u)
  refine hrep.of_updateRoot hu (by omega)
    (by
      rw [hs1_su, htu1, ← hrep.st_eq]
      omega)
    (fun u hu_lt _ => hd1_q u hu_lt) (fun _ _ hne => Function.update_of_ne hne _ _)
    ⟨hcap_root, hd1_q u₁ hu ▸ by omega, hd1_q u₁ hu ▸ by omega,
      push_vals_lt hrep hu hcnt_eq hval⟩ hslab_f hslab_b hraw1
    (fun o => by
      simp only [hd1_q u₁ hu, hu, true_and, ← hcnt_eq]
      omega)
    (fun _ _ hne => by simp only [hne, false_and, or_false])
    (fun o _ => (hd1_q u₁ hu).symm ▸ tailInsert_val_eq (hcnt_eq ▸ hqK_u) u₁ o)
    fun _ _ hne _ => by rw [Function.update_of_ne hne]

private theorem rootPoolRep_of_promoteSlab {V u₁ count_b val : ℕ}
    {e : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₂ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hu : u₁ < e.numRoots) (hcnt_eq : count_b = counts u₁) (hval : val < V)
    (hcap_root : count_b + 1 ≤ e.tableCap1)
    (hcap_pool : (∑ u ∈ range e.numRoots, counts u) + 1 ≤ e.poolCap)
    (hprom : count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize + 1 = 2 * e.slabSize)
    (htu1 : readDirField e mem₁ dirTUsedIdx = readDirField e mem₀ dirTUsedIdx + 1)
    (hd1_oth : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e mem₁ fidx = readDirField e mem₀ fidx)
    (hp1_low : ∀ p < readDirField e mem₀ dirSUsedIdx * e.slabSize,
      readPoolSlot e mem₁ p = readPoolSlot e mem₀ p)
    (hs2 : readDirField e mem₂ dirSUsedIdx = readDirField e mem₀ dirSUsedIdx + 1)
    (htu2 : readDirField e mem₂ dirTUsedIdx + e.slabSize = readDirField e mem₁ dirTUsedIdx)
    (hq2 : readDirField e mem₂ (dirSlabCntIdx u₁) = readDirField e mem₀ (dirSlabCntIdx u₁) + 1)
    (hrs2 : readDirField e mem₂ (dirRootSlabIdx e u₁ (readDirField e mem₀ (dirSlabCntIdx u₁))) =
      readDirField e mem₀ dirSUsedIdx)
    (hsr2 : readDirField e mem₂ (dirSlabOwnerRootIdx e (readDirField e mem₀ dirSUsedIdx)) = u₁)
    (hso2 : readDirField e mem₂ (dirSlabOwnerOrdIdx e (readDirField e mem₀ dirSUsedIdx)) =
      readDirField e mem₀ (dirSlabCntIdx u₁))
    (hd2_oth : ∀ fidx, fidx ≠ dirSUsedIdx → fidx ≠ dirTUsedIdx → fidx ≠ dirSlabCntIdx u₁ →
      fidx ≠ dirRootSlabIdx e u₁ (readDirField e mem₀ (dirSlabCntIdx u₁)) →
      fidx ≠ dirSlabOwnerRootIdx e (readDirField e mem₀ dirSUsedIdx) →
      fidx ≠ dirSlabOwnerOrdIdx e (readDirField e mem₀ dirSUsedIdx) →
      fidx < dirRootTailPosOff e → readDirField e mem₂ fidx = readDirField e mem₁ fidx)
    (hp2_low : ∀ p < readDirField e mem₀ dirSUsedIdx * e.slabSize,
      readPoolSlot e mem₂ p = readPoolSlot e mem₁ p)
    (hp2_new : ∀ off < e.slabSize,
      readPoolSlot e mem₂ (readDirField e mem₀ dirSUsedIdx * e.slabSize + off) =
        Function.update vals u₁ (Function.update (vals u₁) count_b val) u₁
          (readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize + off))
    (hraw2 : PoolRawTailRep V e ((readDirField e mem₀ dirSUsedIdx + 1) * e.slabSize)
      (fun u o => if u = u₁ then o < e.slabSize
        else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then Function.update vals u₁ (Function.update (vals u₁) count_b val) u₁
          (readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize + (e.slabSize + o))
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₂) :
    let counts' := Function.update counts u₁ (count_b + 1)
    let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
    RootPoolRep V e counts' vals' mem₂ ∧
      (∀ u < e.numRoots, u ≠ u₁ →
        readDirField e mem₂ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) := by
  have hcnt1_eq : count_b + 1 =
      (readDirField e mem₀ (dirSlabCntIdx u₁) + 1) * e.slabSize + e.slabSize :=
    Nat.add_one_mul (readDirField e mem₀ (dirSlabCntIdx u₁)) e.slabSize ▸ by omega
  obtain ⟨hd_u, hd_rs, hd_ow⟩ := slabDir_congr_of_ne hu hu (hrep.slabCnt_lt_maxRootSlabs hu)
    hrep.sUsed_lt_maxPoolSlabs fun f h1 h2 h3 h4 h5 h6 hf =>
      (hd2_oth f h1 h2 h3 h4 h5 h6 hf).trans (hd1_oth f hf h2)
  have h_slabs := hrep.preserveOldSlabs
    (vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)) rfl
    (fun u hu_lt j hj => (eq_or_ne u u₁).elim
      (fun h => h.symm ▸ hq2.symm ▸ (h ▸ hj).trans (Nat.lt_succ_self _))
      fun hne => (hd_u u hu_lt hne).symm ▸ hj)
    (hs2 ▸ Nat.le_succ _)
    (fun u hu' j hj => hd_rs u hu' j (hj.trans (hrep.slabCnt_lt_maxRootSlabs hu'))
      fun ⟨h1, h2⟩ => Nat.lt_irrefl _ (h2 ▸ h1 ▸ hj))
    (fun s hs => (hd_ow s (hs.trans hrep.sUsed_lt_maxPoolSlabs) hs.ne).1)
    (fun s hs => (hd_ow s (hs.trans hrep.sUsed_lt_maxPoolSlabs) hs.ne).2)
    (fun p hp => (hp2_low p hp).trans (hp1_low p hp))
    fun u _ idx hi => push_vals_eq_old fun h => (h ▸ hi).trans_le (by omega)
  refine ⟨hrep.of_updateRoot hu (by omega)
    (by
      rw [hs2, Nat.add_one_mul, ← hrep.st_eq]
      omega)
    hd_u (fun _ _ hne => Function.update_of_ne hne _ _)
    ⟨hcap_root, hq2 ▸ by omega, hq2 ▸ by omega, push_vals_lt hrep hu hcnt_eq hval⟩
    (fun u hu_lt j hj => by
      rcases eq_or_ne u u₁ with rfl | hne
      · rcases (Nat.lt_add_one_iff.mp (hq2 ▸ hj)).eq_or_lt with rfl | hj'
        · exact ⟨hrs2.symm ▸ hs2.symm ▸ Nat.lt_succ_self _, hrs2.symm ▸ hsr2, hrs2.symm ▸ hso2,
            fun off hoff => hrs2.symm ▸ hp2_new off hoff⟩
        · exact h_slabs.1 u hu_lt j hj'
      · exact h_slabs.1 u hu_lt j (hd_u u hu_lt hne ▸ hj))
    (fun sb hsb => (Nat.lt_add_one_iff.mp (lt_of_lt_of_eq hsb hs2)).eq_or_lt.elim
      (fun (h : sb = readDirField e mem₀ dirSUsedIdx) => h.symm ▸ ⟨hsr2.symm ▸ hu,
        hsr2.symm ▸ hso2.symm ▸ hq2.symm ▸ Nat.lt_succ_self _, hsr2.symm ▸ hso2.symm ▸ hrs2⟩)
      (h_slabs.2 sb)) hraw2
    (fun o => by simp only [hq2, hcnt1_eq, Nat.add_sub_cancel_left, ↓reduceIte])
    (fun _ _ hne => (ite_eq_right hne).symm ▸ Iff.rfl)
    (fun o _ => by simp only [↓reduceIte, hq2, Nat.add_one_mul, Nat.add_assoc])
    fun _ _ hne _ => ite_eq_right hne, hd_u⟩

/-- Lift a single-root `rootSlabPot` amortized bound at updated count `newCount` to
`rootPoolPot e (Function.update counts u₁ newCount) mem'`. -/
theorem rootPoolPot_update_le {e : RootPoolEnv} {u₁ newCount cost coeff extra : ℕ}
    {counts : ℕ → ℕ} {mem₀ mem' : ℕ → ℕ} (hu : u₁ < e.numRoots)
    (hq_eq : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem' (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hstep : coeff * rootSlabPot e.slabSize newCount (readDirField e mem' (dirSlabCntIdx u₁)) +
        cost ≤ coeff * rootSlabPot e.slabSize (counts u₁) (readDirField e mem₀ (dirSlabCntIdx u₁)) +
        extra) :
    cost + coeff * rootPoolPot e (Function.update counts u₁ newCount) mem' ≤
      coeff * rootPoolPot e counts mem₀ + extra := by
  have hsum := Finset.sum_apply_update_add_of_mem (mem_range.mpr hu) (fun _ x => x)
    (fun u => rootSlabPot e.slabSize (counts u) (readDirField e mem₀ (dirSlabCntIdx u)))
    (rootSlabPot e.slabSize newCount (readDirField e mem' (dirSlabCntIdx u₁)))
  rw [sum_congr rfl (g := fun u => rootSlabPot e.slabSize (Function.update counts u₁ newCount u)
    (readDirField e mem' (dirSlabCntIdx u))) fun u hu' => (eq_or_ne u u₁).elim
      (fun h => h.symm ▸ by rw [Function.update_self, Function.update_self])
      fun hne => by rw [Function.update_of_ne hne, Function.update_of_ne hne,
        hq_eq u (mem_range.mp hu') hne]] at hsum
  have hmul := congrArg (coeff * ·) hsum
  simp only [Nat.mul_add] at hmul
  dsimp only [rootPoolPot]
  omega

/-- `Memory.FramedTriple` specification for `poolPushBackGenProg`: appends `val < V` at logical
index `count_b = counts u₁` in worst-case cost `46 * e.slabSize + 46` and amortized `O(1)` bound
`memoryCost prog s + 46 * rootPoolPot e counts' t.mem ≤ 46 * rootPoolPot e counts s.mem + 92`. -/
theorem poolPushBack_framedTriple {w totalBits V u₁ count_b val : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hcnt_eq : count_b = counts u₁) (hcap_root : count_b + 1 ≤ e.tableCap1)
    (hcap_pool : (∑ u ∈ range e.numRoots, counts u) + 1 ≤ e.poolCap) (hval : val < V) :
    let prog := poolPushBackGenProg (e, (u₁, (count_b, val)))
    let counts' := Function.update counts u₁ (count_b + 1)
    let vals' := Function.update vals u₁ (Function.update (vals u₁) count_b val)
    Memory.FramedTriple w s prog (46 * e.slabSize + 46)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      memoryCost prog s + 46 * rootPoolPot e counts' t.mem ≤
        46 * rootPoolPot e counts s.mem + 92 ∧
      RootPoolRep V e counts' vals' t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  intro prog counts' vals'
  let q₀ := readDirField e s.mem (dirSlabCntIdx u₁)
  have ⟨_, hqK_u', htb_lt, _⟩ := hrep.root_bounds u₁ hu
  have hqK_u : q₀ * e.slabSize ≤ count_b := hcnt_eq ▸ hqK_u'
  let prom := count_b - q₀ * e.slabSize + 1 = 2 * e.slabSize
  let c := 2 + (22 + if prom then 46 * e.slabSize + 22 else 0)
  refine (fun h : Memory.FramedTriple w s prog c _ (fun _ _ => memoryCost prog s ≤ c → _) =>
    h.mono (show 2 + (22 + if prom then 46 * e.slabSize + 22 else 0) ≤ _ by split_ifs <;> omega)
      fun _ _ hq => hq (memoryCost_eq_totalCost w prog s ▸ h.cost_le)) ?_
  dsimp only [prog, poolPushBackGenProg, c]
  refine framed_readDir (idx := dirSlabCntIdx u₁) hv hfr (dir_slabCnt_lt_poolDirFields hu) ?_
  rw [pure_bind]
  refine (((poolRawTailInsert_framedTriple (lowBound := readDirField e s.mem dirSUsedIdx *
    e.slabSize) hv hwf hfr hptr.tailDir_le (hrep.toPoolRawTailRep hcap_pool) hu
    (hcnt_eq.symm ▸ htb_lt) hval fun ⟨_, h⟩ => Nat.lt_irrefl _ (hcnt_eq ▸ h)).wellFormed
    hwf).mono le_rfl fun _ _ ⟨⟨hfr1, hraw1, htu1, hd1, hp1, hdis1⟩, hwf1⟩ => ?_).bind_same
  by_cases hprom : prom
  · rw [ite_eq_left hprom, ite_eq_left hprom]
    have hs1_su := hd1 dirSUsedIdx (by wram_omega) Nat.zero_ne_one
    have hqK1 : (q₀ + 1) * e.slabSize ≤ e.tableCap1 := Nat.add_one_mul q₀ e.slabSize ▸ by omega
    refine (promoteRootSlab_framedTriple hv hwf1 (hfr1 ▸ hfr) hptr hqK1
      (poolPushBack_insert_raw_eq hrep hu hcnt_eq hs1_su hprom hraw1)).mono le_rfl
      fun _ t ⟨hfr2, hwf2, hs2, htu2, hq2, hrs2, hsr2, hso2, hd2, hp2, hp_new2, hraw2,
        hdis2⟩ hmc => ?_
    rw [hs1_su] at hs2 hrs2 hsr2 hso2 hd2 hp2 hp_new2 hraw2
    have ⟨hrep2, hq_oth⟩ := rootPoolRep_of_promoteSlab hrep hu hcnt_eq hval hcap_root
      hcap_pool hprom htu1 hd1 hp1 hs2 htu2 hq2 hrs2 hsr2 hso2 hd2 hp2 hp_new2 hraw2
    exact ⟨hfr2.trans hfr1, hwf2, rootPoolPot_update_le hu hq_oth (hcnt_eq ▸ by
        dsimp only [prom, q₀] at hprom hq2
        have := rootSlabPot_push_promote (count := count_b)
          (q := readDirField e s.mem (dirSlabCntIdx u₁)) hv.hslab (by omega)
        rw [hq2]
        omega), hrep2, fun o w h => (hdis2 o w h).trans (hdis1 o w h)⟩
  · rw [ite_eq_right hprom, ite_eq_right hprom]
    exact Memory.FramedTriple.pure fun hmc => ⟨hfr1, hwf1, rootPoolPot_update_le hu
        (fun u hu_lt _ => hd1 _ (dir_slabCnt_lt_rtOff hu_lt).2 (dir_slabCnt_lt_rtOff hu_lt).1)
        (hcnt_eq ▸ by
          rw [hd1 _ (dir_slabCnt_lt_rtOff hu).2 (dir_slabCnt_lt_rtOff hu).1]
          have := rootSlabPot_push_no_promote (K := e.slabSize) (count := count_b)
            (q := readDirField e s.mem (dirSlabCntIdx u₁))
          omega),
      rootPoolRep_of_tailInsert hrep hu hcnt_eq hval hcap_root hcap_pool hprom htu1 hd1 hp1 hraw1,
      hdis1⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolPushBackGenProg`. -/
theorem realizes_poolPushBackGen :
    Realizes .exact poolPushBackGenProg WordEncoding.encode WordEncoding.encode
      PoolPushBackPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_poolRawTailInsertGen, realizes_promoteRootSlabGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, ⟨count_b, val⟩⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, hcnt_eq, hcap_root,
      hcap_pool, hval⟩ := h
    dsimp only at *
  · exact (dir_slabCnt_lt_poolDirFields hu).trans (rootPool_dirFields_lt_pow hv)
  · exact ⟨totalBits, V, hv, hfr, dir_slabCnt_lt_poolDirFields hu⟩
  · rw [clientResult_readDirFieldGenProg]
    exact hcnt_eq ▸ (hrep.root_bounds u₁ hu).2.1
  · rw [clientState_readDirFieldGenProg, clientResult_readDirFieldGenProg]
    have hraw0 := hrep.toPoolRawTailRep hcap_pool
    exact ⟨totalBits, V, hv, hfr, hptr.tailDir_le, hu,
      hcnt_eq.symm ▸ (hrep.root_bounds u₁ hu).2.2.1, hval,
      Nat.lt_of_succ_le ((Nat.le_add_left _ _).trans (Nat.add_right_comm _ 1 _ ▸ hraw0.low_le)),
      hraw0.tUsed_lt⟩
  · rw [Fits, clientResult_readDirFieldGenProg]
    exact (Nat.add_le_add_right (Nat.sub_le count_b _) 1).trans_lt
      (hcap_root.trans_lt (encRootPoolEnv_coord_5 e ▸ rootPool_coord_fit hwords 5 :
        wordWords e.tableCap1 0 < 2 ^ w))
  · wram_omega [rootPool_dirFields_lt_pow hv,
      Nat.le_mul_of_pos_left (2 * e.slabSize) (Nat.zero_lt_of_lt hu)]
  · rw [clientState_readDirFieldGenProg, clientResult_readDirFieldGenProg, ← clientState_width w]
    rw [clientResult_readDirFieldGenProg] at hc
    have hqK0 := hcnt_eq ▸ (hrep.root_bounds u₁ hu).2.1
    have ⟨hfr1, hraw1, _, hd1, _, _⟩ :=
      (poolRawTailInsert_framedTriple (lowBound := readDirField e s.mem dirSUsedIdx * e.slabSize)
        hv hmem hfr hptr.tailDir_le (hrep.toPoolRawTailRep hcap_pool) hu
        (hcnt_eq.symm ▸ (hrep.root_bounds u₁ hu).2.2.1) hval
        fun ⟨_, h⟩ => Nat.lt_irrefl _ (hcnt_eq ▸ h)).post
    exact ⟨totalBits, V, _, _, _, hv, hfr1 ▸ hfr, hptr,
      Nat.add_one_mul _ e.slabSize ▸ by omega,
      poolPushBack_insert_raw_eq hrep hu hcnt_eq (hd1 dirSUsedIdx (by wram_omega) Nat.zero_ne_one)
        hc hraw1⟩

/-! ## Section 4: Inline Non-Vacuity Witness -/

private def samplePushEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 200, numRoots := 1,
    tableCap1 := 4, poolCap := 4, slabSize := 2, ptrBits := 4, valBits := 4 }

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolInitDirPre 64 e s0 ∧ Memory.WellFormed 64 s0 ∧
        let s1 := (Memory.spec 64).clientState s0 (poolInitDirGenProg e)
        PoolPushBackPre 64 (e, (0, (0, 5))) s1 ∧
          let s2 := (Memory.spec 64).clientState s1 (poolPushBackGenProg (e, (0, (0, 5))))
          let s3 := (Memory.spec 64).clientState s2 (poolPushBackGenProg (e, (0, (1, 6))))
          let s4 := (Memory.spec 64).clientState s3 (poolPushBackGenProg (e, (0, (2, 7))))
          let s5 := (Memory.spec 64).clientState s4 (poolPushBackGenProg (e, (0, (3, 8))))
          s5.mem ≠ s0.mem ∧ s5.mem 12 = 77 ∧
          1 ≤ readDirField e s5.mem dirSUsedIdx ∧
          readDirField e s5.mem dirSUsedIdx * e.slabSize + readDirField e s5.mem dirTUsedIdx = 4 ∧
          readPoolSlot e s5.mem (readDirField e s5.mem (dirRootSlabIdx e 0 0) * e.slabSize) = 5 ∧
          readPoolSlot e s5.mem
            (readDirField e s5.mem (dirRootSlabIdx e 0 0) * e.slabSize + 1) = 6 := by
  let s0 : Memory.State := { mem := fun a => if a = 12 then 77 else 0, frontier := 10 }
  have hwf0 : Memory.WellFormed 64 s0 :=
    ⟨by decide, fun a => by by_cases h : a = 12 <;> simp only [s0, h, ↓reduceIte] <;> decide⟩
  have hv0 : RootPoolEnvValid 64 216 16 samplePushEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hfr0 : samplePushEnv.streamBase + packedWords 216 1 64 ≤ s0.frontier := by decide
  have hptr0 : RootPoolPtrBounds samplePushEnv := ⟨by decide, by decide, by decide⟩
  have h12 : (12 : ℕ) ∉ Set.Ico samplePushEnv.streamBase
      (samplePushEnv.streamBase + packedWords 216 1 64) := by decide
  have step {s' : Memory.State} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {c val : ℕ}
      (hwf : Memory.WellFormed 64 s') (hfr : s'.frontier = s0.frontier)
      (hrep : RootPoolRep 16 samplePushEnv counts vals s'.mem) (hc : c = counts 0)
      (hc4 : c + 1 ≤ 4) (hv : val < 16) :=
    poolPushBack_framedTriple hv0 hwf (hfr ▸ hfr0) hptr0 hrep Nat.zero_lt_one hc hc4
      (by
        rw [show samplePushEnv.numRoots = 1 from rfl, range_one, sum_singleton, ← hc]
        exact hc4) hv
  have fInit := poolInitDir_framedTriple hv0 hwf0 hfr0
  obtain ⟨hfr1, hwf1, hrep1, _, _⟩ := fInit.post
  have f1 := step (c := 0) (val := 5) hwf1 hfr1 hrep1 rfl (by decide) (by decide)
  obtain ⟨hfr2, hwf2, _, hrep2, _⟩ := f1.post
  have f2 := step (c := 1) (val := 6) hwf2 (hfr2.trans hfr1) hrep2 rfl (by decide) (by decide)
  obtain ⟨hfr3, hwf3, _, hrep3, _⟩ := f2.post
  have f3 := step (c := 2) (val := 7) hwf3 (hfr3.trans (hfr2.trans hfr1)) hrep3 rfl
    (by decide) (by decide)
  obtain ⟨hfr4, hwf4, _, hrep4, _⟩ := f3.post
  have f4 := step (c := 3) (val := 8) hwf4 (hfr4.trans (hfr3.trans (hfr2.trans hfr1))) hrep4 rfl
    (by decide) (by decide)
  obtain ⟨hfr5, _, _, hrep5, _⟩ := f4.post
  have hst5 := hrep5.st_eq
  rw [show samplePushEnv.numRoots = 1 from rfl, range_one, sum_singleton, Function.update_self]
    at hst5
  obtain ⟨hs0_lt, _, _, hslot0⟩ := hrep5.slab_fwd 0 Nat.zero_lt_one 0
    (Nat.pos_of_ne_zero fun h0 => by
      have h2K5 := (hrep5.root_bounds 0 Nat.zero_lt_one).2.2.1
      rw [Function.update_self, h0, Nat.zero_mul, Nat.sub_zero] at h2K5
      exact Nat.lt_irrefl 4 h2K5)
  refine ⟨samplePushEnv, s0, ⟨216, 16, hv0, hfr0⟩, hwf0,
    ⟨216, 16, _, _, hv0, hfr1 ▸ hfr0, hptr0, hrep1, Nat.zero_lt_one, rfl, by decide,
      (sum_const_zero (M := ℕ)).symm ▸ Nat.succ_le_succ (Nat.zero_le 3), by decide⟩,
    fun hm => Nat.not_lt_zero _
      (hs0_lt.trans_eq ((congrArg (readDirField samplePushEnv · dirSUsedIdx) hm).trans
        (by decide))),
    (f4.mem_eq_of_frontier_eq hfr5 12 h12).trans
      ((f3.mem_eq_of_frontier_eq hfr4 12 h12).trans
        ((f2.mem_eq_of_frontier_eq hfr3 12 h12).trans
          ((f1.mem_eq_of_frontier_eq hfr2 12 h12).trans
            (fInit.mem_eq_of_frontier_eq hfr1 12 h12)))),
    Nat.zero_lt_of_lt hs0_lt, hst5, hslot0 0 Nat.zero_lt_two, hslot0 1 Nat.one_lt_two⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
