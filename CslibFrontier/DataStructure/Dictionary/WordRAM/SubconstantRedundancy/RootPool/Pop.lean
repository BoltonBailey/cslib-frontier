/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Push
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Demote
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Root Value Pool: Amortized `O(1)` Pop-Back (`poolPopBackGenProg`)

Implements the amortized `O(1)` pop-back dispatcher for the shared opposite-ends root value pool
([LiLiangYuZhou2024], Sections 5.2, 5.3, and 5.6, built atop `RootPool.Push` and
`RootPool.Demote`):
* When `t_b = count_b - q_b * K ≥ 1`, pops the last entry from the shared raw tail in `O(1)` worst
  case (`poolRawTailRemoveGenProg`, `cost ≤ 34`), preserving `RootPoolRep` and increasing
  `rootPoolPot` by at most `1`.
* When `t_b = 0` (`q_b ≥ 1`), invokes `demoteAndPopSlabGenProg` (`cost ≤ 36 * K + 8`), releasing
  at least `K - 1` hysteresis potential units via `rootSlabPot_pop_demote` so the shared amortized
  bound
  `memoryCost prog s + 46 * rootPoolPot e counts' t.mem ≤ 46 * rootPoolPot e counts s.mem + 92`
  matches `poolPushBack_framedTriple` uniformly with `0` extra `valBits` slots.

## Main definitions

* `poolPopBackGenProg`, `PoolPopBackPre`: parameter-free (`¬ReadsWidth`) amortized `O(1)`
  pop-back program and admissibility domain.

## Main results

* `poolPopBack_framedTriple`, `realizes_poolPopBackGen`: `Memory.FramedTriple` (`cost ≤
  36 * e.slabSize + 8`, preserving `t.frontier = s.frontier`, `Memory.WellFormed w t`,
  `RootPoolRep`, disjoint bitstream slices, and amortized `46 * rootPoolPot` bound with additive
  constant `92`) and `Realizes .exact` certificates for `poolPopBackGenProg`.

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

/-! ## Section 1: Amortized `O(1)` Pop-Back (`poolPopBackGenProg`) -/

/-- Pop the last logical item `count_b - 1` (`1 ≤ count_b`, `count_b = counts u₁`) of root `u₁` in
`O(1)` amortized steps with `0` extra `valBits` slots, returning `vals u₁ (count_b - 1)`. -/
def poolPopBackGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, count_b)) => do
    let q_b ← readDirFieldGenProg (e, 2 + u₁)
    let t_b ← pure (count_b - q_b * e.slabSize)
    if 1 ≤ t_b then
      poolRawTailRemoveGenProg (e, (u₁, t_b - 1))
    else
      demoteAndPopSlabGenProg (e, (u₁, q_b - 1))

/-- Admissibility domain for `poolPopBackGenProg`. -/
@[expose] def PoolPopBackPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, count_b)), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧
      count_b = counts u₁ ∧
      1 ≤ count_b

private theorem pop_rep_of_tailRemove {V u₁ count_b : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀)
    (hu : u₁ < e.numRoots) (hcnt_eq : count_b = counts u₁)
    (htb : 1 ≤ count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize)
    (htu1 : readDirField e mem₁ dirTUsedIdx + 1 = readDirField e mem₀ dirTUsedIdx)
    (hd1_oth : ∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
      readDirField e mem₁ fidx = readDirField e mem₀ fidx)
    (hp1_low : ∀ p < readDirField e mem₀ dirSUsedIdx * e.slabSize + 1,
      readPoolSlot e mem₁ p = readPoolSlot e mem₀ p)
    (hraw1 : PoolRawTailRep V e (readDirField e mem₀ dirSUsedIdx * e.slabSize + 1)
      (fun u o => (u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) *
          e.slabSize) ∧
        ¬(u = u₁ ∧ o = count_b - readDirField e mem₀ (dirSlabCntIdx u₁) * e.slabSize - 1))
      (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₁) :
    RootPoolRep V e (Function.update counts u₁ (count_b - 1)) vals mem₁ := by
  obtain ⟨hsu1, hd1_q, hslab_f, hslab_b⟩ := hrep.preserveSlabs_of_tailOp hd1_oth
    (fun p hp => hp1_low p (Nat.lt_succ_of_lt hp)) fun _ _ _ _ => rfl
  obtain ⟨hc, hqK, h2K, hv_bd⟩ := hrep.root_bounds u₁ hu
  refine hrep.of_updateRoot hu (Nat.add_le_add hrep.sum_le (by omega))
    (by
      rw [hsu1, ← hrep.st_eq]
      omega)
    (fun u hu' _ => hd1_q u hu') (fun _ _ _ => rfl)
    ⟨by omega, hd1_q u₁ hu ▸ by omega, hd1_q u₁ hu ▸ by omega,
      fun idx hi => hv_bd idx (by omega)⟩ hslab_f hslab_b hraw1
    (fun o => by
      simp only [hd1_q u₁ hu, hu, true_and, ← hcnt_eq]
      omega)
    (fun _ _ hne => by simp only [hne, false_and, not_false_eq_true, and_true])
    (fun _ _ => by rw [hd1_q u₁ hu])
    fun _ _ _ _ => rfl

private theorem pop_demote_bounds {V u₁ count_b : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem) (hu : u₁ < e.numRoots)
    (hcnt_eq : count_b = counts u₁) (hc_pos : 1 ≤ count_b)
    (hntb : count_b ≤ readDirField e mem (dirSlabCntIdx u₁) * e.slabSize) :
    1 ≤ readDirField e mem (dirSlabCntIdx u₁) ∧
      count_b = readDirField e mem (dirSlabCntIdx u₁) * e.slabSize := by
  obtain ⟨_, hqK_u, _, _⟩ := hrep.root_bounds u₁ hu
  have hcnt_mul : count_b = readDirField e mem (dirSlabCntIdx u₁) * e.slabSize := by omega
  exact ⟨Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.zero_mul] at hcnt_mul
    omega, hcnt_mul⟩

/-- `Memory.FramedTriple` specification for `poolPopBackGenProg` (`cost ≤ 36 * e.slabSize + 8`):
returns `vals u₁ (count_b - 1)`, preserves `t.frontier = s.frontier`, `Memory.WellFormed w t`,
`RootPoolRep`, and disjoint bitstream slices, and satisfies the amortized `O(1)` potential bound
`memoryCost prog s + 46 * rootPoolPot e counts' t.mem ≤ 46 * rootPoolPot e counts s.mem + 92`. -/
theorem poolPopBack_framedTriple {w totalBits V u₁ count_b : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hcnt_eq : count_b = counts u₁) (hc_pos : 1 ≤ count_b) :
    let prog := poolPopBackGenProg (e, (u₁, count_b))
    let counts' := Function.update counts u₁ (count_b - 1)
    Memory.FramedTriple w s prog (36 * e.slabSize + 8)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = vals u₁ (count_b - 1) ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      memoryCost prog s + 46 * rootPoolPot e counts' t.mem ≤
        46 * rootPoolPot e counts s.mem + 92 ∧
      RootPoolRep V e counts' vals t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  intro prog counts'
  have hslab := hv.hslab
  let hasTail := 1 ≤ count_b - readDirField e s.mem (dirSlabCntIdx u₁) * e.slabSize
  let c := 2 + if hasTail then 32 else 36 * e.slabSize + 6
  refine (fun h : Memory.FramedTriple w s prog c _ (fun _ _ => memoryCost prog s ≤ c → _) =>
    h.mono (show 2 + (if hasTail then 32 else 36 * e.slabSize + 6) ≤ _ by split_ifs <;> omega)
      fun _ _ hq => hq (memoryCost_eq_totalCost w prog s ▸ h.cost_le)) ?_
  dsimp only [prog, poolPopBackGenProg, c]
  refine framed_readDir (idx := dirSlabCntIdx u₁) hv hfr (dir_slabCnt_lt_poolDirFields hu) ?_
  rw [pure_bind]
  by_cases htb : hasTail
  · rw [ite_eq_left htb, ite_eq_left htb]
    dsimp only [hasTail] at htb
    have hraw0 := hrep.toPoolRawTailRep (extraSlack := 0) (Nat.add_zero _ ▸ hrep.sum_le)
    dsimp only at hraw0
    obtain ⟨_, hqK_u, _, _⟩ := hrep.root_bounds u₁ hu
    refine ((poolRawTailRemove_framedTriple hv hwf hfr hptr.tailDir_le hraw0
      ⟨hu, by omega⟩).wellFormed hwf).mono le_rfl
      fun r t ⟨⟨hr, hfr1, hraw1, htu1, hd1, hp1, hdis1⟩, hwf1⟩ hmc => ?_
    exact ⟨hr.trans (congrArg (vals u₁) (by omega)), hfr1, hwf1,
      rootPoolPot_update_le hu
        (fun u hu' _ => hd1 _ (dir_slabCnt_lt_rtOff hu').2 (dir_slabCnt_lt_rtOff hu').1)
        (hcnt_eq ▸ by
          rw [hd1 _ (dir_slabCnt_lt_rtOff hu).2 (dir_slabCnt_lt_rtOff hu).1]
          have := rootSlabPot_pop_no_demote (K := e.slabSize) (count := count_b)
            (q := readDirField e s.mem (dirSlabCntIdx u₁))
          omega),
      pop_rep_of_tailRemove hrep hu hcnt_eq htb htu1 hd1 hp1 hraw1, hdis1⟩
  · rw [ite_eq_right htb, ite_eq_right htb]
    dsimp only [hasTail] at htb
    obtain ⟨hq1, hcnt_mul⟩ := pop_demote_bounds hrep hu hcnt_eq hc_pos (by omega)
    refine (demoteAndPopSlab_framedTriple (qPrev := readDirField e s.mem (dirSlabCntIdx u₁) - 1)
      hv hwf hfr hptr hrep hu (Nat.sub_add_cancel hq1)
      (by rw [← hcnt_eq, hcnt_mul, Nat.sub_add_cancel hq1])).mono le_rfl
      fun r t ⟨hr, hfr1, hwf1, hq_u1, hq_oth, hrep1, hdis1⟩ hmc => ?_
    exact ⟨hr.trans (congrArg (vals u₁) (by rw [hcnt_eq])), hfr1, hwf1,
      rootPoolPot_update_le hu hq_oth (hcnt_eq ▸ by
        have := rootSlabPot_pop_demote hq1 hcnt_mul
        rw [hq_u1]
        omega),
      by simpa only [counts', hcnt_eq] using hrep1, hdis1⟩

private theorem pop_demote_pre {w totalBits V u₁ count_b : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hcnt_eq : count_b = counts u₁) (hc_pos : 1 ≤ count_b)
    (hntb : count_b ≤ readDirField e s.mem (2 + u₁) * e.slabSize) :
    1 ≤ readDirField e s.mem (dirSlabCntIdx u₁) ∧
      DemoteAndPopSlabPre w (e, (u₁, readDirField e s.mem (dirSlabCntIdx u₁) - 1)) s := by
  obtain ⟨hq1, hcnt_mul⟩ := pop_demote_bounds hrep hu hcnt_eq hc_pos (by
    dsimp only [dirSlabCntIdx, dirSlabCntOff]
    exact hntb)
  exact ⟨hq1, ⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, Nat.sub_add_cancel hq1, by
    dsimp only [dirSlabCntIdx, dirSlabCntOff] at hq1 hcnt_mul ⊢
    rw [← hcnt_eq, hcnt_mul, Nat.sub_add_cancel hq1]⟩⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `poolPopBackGenProg`. -/
theorem realizes_poolPopBackGen :
    Realizes .exact poolPopBackGenProg WordEncoding.encode WordEncoding.encode
      PoolPopBackPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_poolRawTailRemoveGen, realizes_demoteAndPopSlabGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, count_b⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, hcnt_eq, hc_pos⟩ := h
    have hslab := hv.hslab
    have hpow := rootPool_dirFields_lt_pow hv
    have htc_w : e.tableCap1 < 2 ^ w := by
      have hk := rootPool_coord_fit hwords 5
      rwa [encRootPoolEnv_coord_5] at hk
    have h2_w := rootPool_two_lt_pow hv
    obtain ⟨hc_u, hqK_u, _, _⟩ := hrep.root_bounds u₁ hu
    have hq_idx := dir_slabCnt_lt_poolDirFields hu
    have hq_w : readDirField e s.mem (dirSlabCntIdx u₁) < 2 ^ w :=
      ((Nat.le_mul_of_pos_right _ hslab).trans hqK_u).trans_lt (hc_u.trans_lt htc_w)
    have hraw0 := hrep.toPoolRawTailRep (extraSlack := 0) (Nat.add_zero _ ▸ hrep.sum_le)
    dsimp only at hraw0
    dsimp only [ReadDirFieldPre, PoolRawTailRemovePre, dirSlabCntIdx, dirSlabCntOff] at *
    try rw [clientState_readDirFieldGenProg] at *
    try simp only [clientResult_readDirFieldGenProg] at *
    first
    | exact ⟨totalBits, V, hv, hfr, hq_idx⟩
    | exact ⟨totalBits, V, _, _, _, hv, hfr, hptr.tailDir_le, hraw0, ⟨hu, by omega⟩⟩
    | exact (pop_demote_pre hv hfr hptr hrep hu hcnt_eq hc_pos (by omega)).1
    | exact (pop_demote_pre hv hfr hptr hrep hu hcnt_eq hc_pos (by omega)).2
    | omega
    | wram_omega

/-! ## Section 2: Inline Non-Vacuity Witness -/

private def samplePopEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 140,
    numRoots := 1, tableCap1 := 4, poolCap := 4, slabSize := 2, ptrBits := 5, valBits := 4 }

private def samplePopVals : ℕ → ℕ → ℕ
  | 0, 0 => 5
  | 0, 1 => 6
  | 0, 2 => 11
  | _, _ => 0

private def samplePopMem (a : ℕ) : ℕ :=
  if a = 0 then 1 + (1 <<< 5) + (1 <<< 10)
  else if a = 2 then (5 <<< 12) + (6 <<< 16) + (11 <<< 24)
  else if a = 12 then 77
  else 0

private theorem samplePop_rep :
    RootPoolRep 16 samplePopEnv (fun _ => 3) samplePopVals samplePopMem := by
  refine RootPoolRep.of_rawTail (lowBound := 2) (by decide) (by decide) (fun u hu => ?_)
    (fun u hu j hj => ?_) (fun sb hsb => ?_) ⟨by decide, fun u o hao => ?_,
      fun u o hao => ?_, fun t ht => ?_⟩
  · obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
    refine ⟨by decide, by decide, by decide, fun idx hidx => ?_⟩
    rcases idx with _ | _ | _ | _ <;> first | decide | omega
  · obtain rfl : u = 0 := Nat.lt_one_iff.mp hu
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    refine ⟨by decide, by decide, by decide, fun off hoff => ?_⟩
    dsimp only [samplePopEnv] at hoff
    rcases off with _ | _ | _ <;> first | decide | omega
  · obtain rfl : sb = 0 := Nat.lt_one_iff.mp hsb
    exact ⟨by decide, by decide, rfl⟩
  · obtain rfl : u = 0 := Nat.lt_one_iff.mp hao.1
    obtain rfl : o = 0 := Nat.lt_one_iff.mp hao.2
    exact ⟨by decide, by decide, by decide⟩
  · obtain rfl : u = 0 := Nat.lt_one_iff.mp hao.1
    obtain rfl : o = 0 := Nat.lt_one_iff.mp hao.2
    exact ⟨by decide, by decide, by decide, by decide⟩
  · obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    exact ⟨⟨by decide, by decide⟩, by decide⟩

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolPopBackPre 64 (e, (0, 3)) s0 ∧ Memory.WellFormed 64 s0 ∧
      let r1 := (Memory.spec 64).clientResult s0 (poolPopBackGenProg (e, (0, 3)))
      let s1 := (Memory.spec 64).clientState s0 (poolPopBackGenProg (e, (0, 3)))
      PoolPopBackPre 64 (e, (0, 2)) s1 ∧
      let r2 := (Memory.spec 64).clientResult s1 (poolPopBackGenProg (e, (0, 2)))
      let s2 := (Memory.spec 64).clientState s1 (poolPopBackGenProg (e, (0, 2)))
      r1 = 11 ∧ r2 = 6 ∧ s2.mem ≠ s0.mem ∧ s2.mem 12 = 77 ∧
      readDirField e s2.mem (dirSlabCntIdx 0) = 0 ∧ readDirField e s2.mem dirSUsedIdx = 0 ∧
      readDirField e s2.mem dirTUsedIdx = 1 ∧
      readPoolSlot e s2.mem (poolSlotOf e s2.mem 0 0) = 5 := by
  let s0 : Memory.State := { mem := samplePopMem, frontier := 10 }
  have hwf0 : Memory.WellFormed 64 s0 := ⟨by decide, fun a => by
    dsimp only [s0, samplePopMem]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 156 16 samplePopEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide⟩
  have hfr0 : samplePopEnv.streamBase + packedWords 156 1 64 ≤ s0.frontier := by decide
  have hptr0 : RootPoolPtrBounds samplePopEnv := ⟨by decide, by decide, by decide⟩
  have f1 := poolPopBack_framedTriple hv0 hwf0 hfr0 hptr0 samplePop_rep (u₁ := 0) (count_b := 3)
    (by decide) rfl (by decide)
  obtain ⟨hr1, hfr1, hwf1, _, hrep1, _⟩ := f1.post
  let s1 := (Memory.spec 64).clientState s0 (poolPopBackGenProg (samplePopEnv, (0, 3)))
  have f2 := poolPopBack_framedTriple hv0 hwf1 (hfr1 ▸ hfr0) hptr0 hrep1 (u₁ := 0) (count_b := 2)
    (by decide) (by update_simp) (by decide)
  obtain ⟨hr2, hfr2, _, _, hrep2, _⟩ := f2.post
  let s2 := (Memory.spec 64).clientState s1 (poolPopBackGenProg (samplePopEnv, (0, 2)))
  obtain ⟨_, hqK2, _, _⟩ := hrep2.root_bounds 0 (by decide)
  have hst2 := hrep2.st_eq
  have hcnt_rw : samplePopEnv.numRoots = 1 := rfl
  have hslab_rw : samplePopEnv.slabSize = 2 := rfl
  simp only [hslab_rw] at hqK2
  update_simp at hqK2
  simp only [hcnt_rw, hslab_rw, range_one, sum_singleton] at hst2
  update_simp at hst2
  have hq2 : readDirField samplePopEnv s2.mem (dirSlabCntIdx 0) = 0 := by
    dsimp only [s2, s1]
    omega
  have hsu2 : readDirField samplePopEnv s2.mem dirSUsedIdx = 0 := by
    dsimp only [s2, s1]
    omega
  have htu2 : readDirField samplePopEnv s2.mem dirTUsedIdx = 1 := by
    dsimp only [s2, s1]
    omega
  obtain ⟨_, hslot0, _⟩ := poolSlotOf_spec hrep2 (u₁ := 0) (idx := 0) (by decide) (by
    update_simp
    decide)
  refine ⟨samplePopEnv, s0, ⟨156, 16, (fun _ => 3), samplePopVals, hv0, hfr0, hptr0,
      samplePop_rep, by decide, rfl, by decide⟩, hwf0,
    ⟨156, 16, _, samplePopVals, hv0, hfr1 ▸ hfr0, hptr0, hrep1, by decide, by update_simp,
      by decide⟩,
    hr1, hr2, fun hm => absurd
      ((congrArg (fun m => readDirField samplePopEnv m dirSUsedIdx) hm).symm.trans hsu2)
      (by decide), ?_, hq2, hsu2, htu2, hslot0⟩
  rw [Memory.FramedTriple.mem_eq_of_frontier_eq f2 hfr2 12 (by decide),
    Memory.FramedTriple.mem_eq_of_frontier_eq f1 hfr1 12 (by decide)]
  decide

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
