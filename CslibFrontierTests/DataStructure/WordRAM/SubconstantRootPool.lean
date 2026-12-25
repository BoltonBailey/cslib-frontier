/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Demote
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.DemoteSwap
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop

/-!
# Closed Non-Vacuity Tests for `RootPool`

Exercises the seven `SubconstantRedundancy.RootPool` modules (`Base`, `Tail`, `Promote`, `Push`,
`DemoteSwap`, `Demote`, and `Pop`, [LiLiangYuZhou2024], `arXiv:2310.20536v1`, Sections 5.2, 5.3,
and 5.6) on shared `64`-bit, `V = 16`, single-root fixtures with out-of-frame sentinel words `77`
at addresses `4` and `12` (`sampleEnv2` with `slabSize = 2`, `tableCap1 = poolCap = 4`,
`totalBits = 128` for six tests, and `sampleEnv1` with `slabSize = 1`, `tableCap1 = poolCap = 2`,
`totalBits = 108` for `test_rootPool_promote`):

* `test_rootPool_base_write_read`: overwrites a single tail-slot entry (`5` to `9`) via
  `poolWriteVal_framedTriple` and reads it back via `poolReadVal_framedTriple`.
* `test_rootPool_tail_insert_remove`: inserts and removes a raw tail entry (`9`) via
  `poolRawTailInsert_framedTriple` and `poolRawTailRemove_framedTriple`.
* `test_rootPool_promote`: inserts two raw tail entries (`5`, `6`) on `sampleEnv1` and promotes
  the first into physical slab `0` via `promoteRootSlab_framedTriple`.
* `test_rootPool_init_push`: initializes the directory via `poolInitDir_framedTriple` and pushes
  four items (`5`, `6`, `7`, `8`) via `poolPushBack_framedTriple`, triggering slab promotion.
* `test_rootPool_demote_swap`: swaps non-top slab `0` (`5`, `6`) with top slab `1` (`11`, `12`)
  via `demoteSwapIfLt_framedTriple`.
* `test_rootPool_demote`: demotes and pops non-top logical slab `1` (returning `12`, relocating
  slab `0` to physical slab `0`, and keeping `11` in the tail) via
  `demoteAndPopSlab_framedTriple`.
* `test_rootPool_pop`: runs two consecutive `poolPopBack_framedTriple` calls from count `3`
  (one tail pop returning `11`, then one demoting pop returning `6`), leaving `5` at index `0`.

These are source-level `Memory.FramedTriple` checks and do not invoke native compiled execution.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantRootPool

open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Finset

private def sampleEnv2 : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 112,
    numRoots := 1, tableCap1 := 4, poolCap := 4, slabSize := 2, ptrBits := 4, valBits := 4 }

private def sampleEnv1 : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 100,
    numRoots := 1, tableCap1 := 2, poolCap := 2, slabSize := 1, ptrBits := 4, valBits := 4 }

private def sampleVals : ℕ → ℕ → ℕ
  | 0, 0 => 5
  | 0, 1 => 6
  | 0, 2 => 11
  | 0, 3 => 12
  | _, _ => 0

private def mkSampleState (w0 w1 : ℕ) : Memory.State :=
  { mem := fun a => if a = 0 then w0 else if a = 1 then w1 else if a = 4 ∨ a = 12 then 77 else 0
    frontier := 10 }

private theorem sampleEnv2_valid : RootPoolEnvValid 64 128 16 sampleEnv2 := by
  constructor <;> decide

private theorem sampleEnv2_ptr : RootPoolPtrBounds sampleEnv2 := by
  constructor <;> decide

private theorem sampleEnv2_fr : sampleEnv2.streamBase + packedWords 128 1 64 ≤ 10 := by
  decide

private theorem sampleEnv2_not_mem_4 :
    (4 : ℕ) ∉ Set.Ico sampleEnv2.streamBase (sampleEnv2.streamBase + packedWords 128 1 64) := by
  decide

private theorem sampleEnv2_not_mem_12 :
    (12 : ℕ) ∉ Set.Ico sampleEnv2.streamBase (sampleEnv2.streamBase + packedWords 128 1 64) := by
  decide

private theorem sampleEnv2_st_eq {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hrep : RootPoolRep 16 sampleEnv2 counts vals mem) :
    readDirField sampleEnv2 mem dirSUsedIdx * 2 + readDirField sampleEnv2 mem dirTUsedIdx =
      counts 0 := by
  have hst := hrep.st_eq
  rwa [show sampleEnv2.numRoots = 1 from rfl, range_one, sum_singleton,
    show sampleEnv2.slabSize = 2 from rfl] at hst

private theorem mkSampleState_wf {w0 w1 : ℕ} (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64) :
    Memory.WellFormed 64 (mkSampleState w0 w1) :=
  ⟨show 10 < 2 ^ 64 by decide, fun _ => by
    dsimp only [mkSampleState]
    split_ifs
    · exact h0
    · exact h1
    · decide
    · decide⟩

private theorem emptyState_wf : Memory.WellFormed 64 (mkSampleState 0 0) :=
  mkSampleState_wf (by decide) (by decide)

private theorem empty_rawTailRep {e : RootPoolEnv} {lowBound : ℕ}
    (htu : readDirField e (mkSampleState 0 0).mem dirTUsedIdx = 0) (hlow : lowBound ≤ e.poolCap) :
    PoolRawTailRep 16 e lowBound (fun _ _ => False) (fun _ _ => 0) (mkSampleState 0 0).mem :=
  ⟨by omega, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ => by omega⟩

/-- Closed witness exercising `poolWriteVal_framedTriple` and `poolReadVal_framedTriple` on a
single tail-slot entry, overwriting `5` with `9` while preserving sentinel word `4`. -/
theorem test_rootPool_base_write_read :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolWriteValPre 64 (e, (0, (0, 9))) s0 ∧ Memory.WellFormed 64 s0 ∧
        ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9))))).mem ≠ s0.mem ∧
        ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9))))).mem 4 = 77 ∧
        (Memory.spec 64).clientResult
          ((Memory.spec 64).clientState s0 (poolWriteValGenProg (e, (0, (0, 9)))))
          (poolReadValGenProg (e, (0, 0))) = 9 := by
  let s0 := mkSampleState (1 <<< 4) (5 <<< 60)
  have hwf0 : Memory.WellFormed 64 s0 := mkSampleState_wf (by decide) (by decide)
  have hrep0 : RootPoolRep 16 sampleEnv2 (fun _ => 1) sampleVals s0.mem := by
    constructor <;> decide
  have hft := poolWriteVal_framedTriple sampleEnv2_valid hwf0 sampleEnv2_fr hrep0
    (u₁ := 0) (idx := 0) (newVal := 9) Nat.zero_lt_one Nat.zero_lt_one (by decide)
  obtain ⟨hfr1, hrep1, _⟩ := hft.post
  have hrd := poolReadVal_framedTriple sampleEnv2_valid (sampleEnv2_fr.trans_eq hfr1.symm) hrep1
    (u₁ := 0) (idx := 0) Nat.zero_lt_one Nat.zero_lt_one
  have h9 := hrd.post.1.trans (by rw [Function.update_self, Function.update_self])
  refine ⟨sampleEnv2, s0, ⟨128, 16, fun _ => 1, sampleVals, sampleEnv2_valid, sampleEnv2_fr, hrep0,
    Nat.zero_lt_one, Nat.zero_lt_one, by decide⟩, hwf0, fun hm => ?_,
    hft.mem_eq_of_frontier_eq hfr1 4 sampleEnv2_not_mem_4, h9⟩
  have hr0 := poolReadVal_framedTriple sampleEnv2_valid sampleEnv2_fr hrep0
    (u₁ := 0) (idx := 0) Nat.zero_lt_one Nat.zero_lt_one
  rw [Memory.State.ext hm hfr1] at h9
  exact absurd (h9.symm.trans hr0.post.1) (by decide)

/-- Closed witness exercising `poolRawTailInsert_framedTriple` followed by
`poolRawTailRemove_framedTriple` while preserving sentinel word `4`. -/
theorem test_rootPool_tail_insert_remove :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PoolRawTailInsertPre 64 (e, (0, (0, 9))) s0 ∧ Memory.WellFormed 64 s0 ∧
        let s1 := (Memory.spec 64).clientState s0 (poolRawTailInsertGenProg (e, (0, (0, 9))))
        PoolRawTailRemovePre 64 (e, (0, 0)) s1 ∧
          s1.mem ≠ s0.mem ∧
          ((Memory.spec 64).clientState s1 (poolRawTailRemoveGenProg (e, (0, 0)))).mem 4 = 77 ∧
          (Memory.spec 64).clientResult s1 (poolRawTailRemoveGenProg (e, (0, 0))) = 9 := by
  have hraw0 := empty_rawTailRep (e := sampleEnv2) (lowBound := 1) (by decide) (by decide)
  have hft_ins := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 0) (val := 9)
    sampleEnv2_valid emptyState_wf sampleEnv2_fr sampleEnv2_ptr.tailDir_le hraw0
    (by decide) (by decide) (by decide) id
  obtain ⟨hfr1, hraw1, htu1, _, _, _⟩ := hft_ins.post
  have hfr1_le := sampleEnv2_fr.trans_eq hfr1.symm
  have hft_rem := poolRawTailRemove_framedTriple sampleEnv2_valid
    (hft_ins.wellFormed emptyState_wf).post.2 hfr1_le sampleEnv2_ptr.tailDir_le hraw1
    (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hres, hfr2, _, _, _, _, _⟩ := hft_rem.post
  refine ⟨sampleEnv2, mkSampleState 0 0, ⟨128, 16, sampleEnv2_valid, sampleEnv2_fr,
      sampleEnv2_ptr.tailDir_le, by decide, by decide, by decide, by decide, by decide⟩,
    emptyState_wf, ⟨128, 16, 0, _, _, sampleEnv2_valid, hfr1_le, sampleEnv2_ptr.tailDir_le, hraw1,
      Or.inr ⟨rfl, rfl⟩⟩, fun hm => ?_,
    (hft_rem.mem_eq_of_frontier_eq hfr2 4 sampleEnv2_not_mem_4).trans
      (hft_ins.mem_eq_of_frontier_eq hfr1 4 sampleEnv2_not_mem_4),
    hres.trans (by rw [Function.update_self, Function.update_self])⟩
  rw [hm] at htu1
  omega

/-- Closed witness exercising `promoteRootSlab_framedTriple` after two raw tail inserts on
`sampleEnv1` (`slabSize = 1`), preserving sentinel word `4`. -/
theorem test_rootPool_promote :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PromoteRootSlabPre 64 (e, (0, 0)) s0 ∧ Memory.WellFormed 64 s0 ∧
        let s1 := (Memory.spec 64).clientState s0 (promoteRootSlabGenProg (e, (0, 0)))
        s1.mem ≠ s0.mem ∧ s1.mem 4 = 77 ∧
        readDirField e s1.mem dirSUsedIdx = 1 ∧ readDirField e s1.mem dirTUsedIdx = 1 ∧
        readPoolSlot e s1.mem 0 = 5 := by
  have hv0 : RootPoolEnvValid 64 108 16 sampleEnv1 := by constructor <;> decide
  have hfr0 : sampleEnv1.streamBase + packedWords 108 1 64 ≤ 10 := by decide
  have hptr0 : RootPoolPtrBounds sampleEnv1 := by constructor <;> decide
  have h4 : (4 : ℕ) ∉ Set.Ico sampleEnv1.streamBase
      (sampleEnv1.streamBase + packedWords 108 1 64) := by decide
  have hd0 : readDirField sampleEnv1 (mkSampleState 0 0).mem dirSUsedIdx = 0 := by decide
  have hd1 : readDirField sampleEnv1 (mkSampleState 0 0).mem dirTUsedIdx = 0 := by decide
  have f0 := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 0) (val := 5)
    hv0 emptyState_wf hfr0 hptr0.tailDir_le (empty_rawTailRep (lowBound := 2) hd1 le_rfl)
    (by decide) (by decide) (by decide) id
  obtain ⟨hfr_0, hraw_0, htu_0, hdir_0, _⟩ := f0.post
  let s1 := (Memory.spec 64).clientState (mkSampleState 0 0)
    (poolRawTailInsertGenProg (sampleEnv1, (0, (0, 5))))
  have hwf1 : Memory.WellFormed 64 s1 := (f0.wellFormed emptyState_wf).post.2
  have f1 := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 1) (val := 6)
    hv0 hwf1 (hfr0.trans_eq hfr_0.symm) hptr0.tailDir_le hraw_0
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hfr_1, hraw_1, htu_1, hdir_1, _⟩ := f1.post
  let s2 := (Memory.spec 64).clientState s1 (poolRawTailInsertGenProg (sampleEnv1, (0, (1, 6))))
  have hwf2 : Memory.WellFormed 64 s2 := (f1.wellFormed hwf1).post.2
  have hfr2 : sampleEnv1.streamBase + packedWords 108 1 64 ≤ s2.frontier :=
    hfr0.trans_eq (hfr_1.trans hfr_0).symm
  have hs2_su : readDirField sampleEnv1 s2.mem dirSUsedIdx = 0 :=
    (hdir_1 dirSUsedIdx (by decide) Nat.zero_ne_one).trans
      ((hdir_0 dirSUsedIdx (by decide) Nat.zero_ne_one).trans hd0)
  have hraw2 : PoolRawTailRep 16 sampleEnv1 (readDirField sampleEnv1 s2.mem dirSUsedIdx * 1)
      (fun u o => if u = 0 then o < 2 else False) (fun u o => if u = 0 then 5 + o else 0)
      s2.mem := by
    rw [hs2_su, Nat.zero_mul]
    refine hraw_1.relabel le_rfl (fun u o => ?_) fun u o hao => ?_
    · split_ifs with hu
      · simp only [hu, true_and, false_or]
        omega
      · simp only [hu, false_and, or_self]
    · split_ifs at hao ⊢ with hu
      subst u
      match o with
      | 0 | 1 => decide
      | _ + 2 => omega
  have fp := promoteRootSlab_framedTriple (u₁ := 0) (q_b := 0) hv0 hwf2 hfr2 hptr0 (by decide)
    hraw2
  obtain ⟨hfrP, _, hsP, htuP, _, _, _, _, _, _, hslotP, _, _⟩ := fp.post
  refine ⟨sampleEnv1, s2, ⟨108, 16, fun _ _ => False, fun _ _ => 0, fun o => 5 + o,
      hv0, hfr2, hptr0, by decide, hraw2⟩, hwf2, fun hm => ?_,
    (fp.mem_eq_of_frontier_eq hfrP 4 h4).trans
      ((f1.mem_eq_of_frontier_eq hfr_1 4 h4).trans (f0.mem_eq_of_frontier_eq hfr_0 4 h4)),
    hsP.trans (hs2_su ▸ rfl),
    Nat.add_right_cancel
      (htuP.trans (htu_1.trans (congrArg (· + 1) (htu_0.trans (congrArg (· + 1) hd1))))),
    by simpa only [hs2_su, Nat.zero_mul, Nat.zero_add] using hslotP 0 (by decide)⟩
  rw [hm] at hsP
  omega

/-- Closed witness exercising `poolInitDir_framedTriple` followed by four
`poolPushBack_framedTriple` calls that trigger slab promotion, preserving sentinel word `12`. -/
theorem test_rootPool_init_push :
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
  have step {s' : Memory.State} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {c val : ℕ}
      (hwf : Memory.WellFormed 64 s') (hfr : s'.frontier = 10)
      (hrep : RootPoolRep 16 sampleEnv2 counts vals s'.mem) (hc : c = counts 0)
      (hc4 : c + 1 ≤ 4) (hv : val < 16) :=
    poolPushBack_framedTriple sampleEnv2_valid hwf (sampleEnv2_fr.trans_eq hfr.symm)
      sampleEnv2_ptr hrep Nat.zero_lt_one hc hc4 (by
        rw [show sampleEnv2.numRoots = 1 from rfl, range_one, sum_singleton, ← hc]
        exact hc4) hv
  have fInit := poolInitDir_framedTriple sampleEnv2_valid emptyState_wf sampleEnv2_fr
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
  obtain ⟨hs0_lt, _, _, hslot0⟩ := hrep5.slab_fwd 0 Nat.zero_lt_one 0
    (Nat.pos_of_ne_zero fun h0 => by
      obtain ⟨_, _, h2K5, _⟩ := hrep5.root_bounds 0 Nat.zero_lt_one
      rw [Function.update_self, h0, Nat.zero_mul, Nat.sub_zero] at h2K5
      exact Nat.lt_irrefl 4 h2K5)
  refine ⟨sampleEnv2, mkSampleState 0 0, ⟨128, 16, sampleEnv2_valid, sampleEnv2_fr⟩, emptyState_wf,
    ⟨128, 16, _, _, sampleEnv2_valid, sampleEnv2_fr.trans_eq hfr1.symm, sampleEnv2_ptr, hrep1,
      Nat.zero_lt_one, rfl, by decide, by decide, by decide⟩,
    fun hm => Nat.not_lt_zero _
      (hs0_lt.trans_eq ((congrArg (readDirField sampleEnv2 · dirSUsedIdx) hm).trans (by decide))),
    (f4.mem_eq_of_frontier_eq hfr5 12 sampleEnv2_not_mem_12).trans
      ((f3.mem_eq_of_frontier_eq hfr4 12 sampleEnv2_not_mem_12).trans
        ((f2.mem_eq_of_frontier_eq hfr3 12 sampleEnv2_not_mem_12).trans
          ((f1.mem_eq_of_frontier_eq hfr2 12 sampleEnv2_not_mem_12).trans
            (fInit.mem_eq_of_frontier_eq hfr1 12 sampleEnv2_not_mem_12)))),
    Nat.zero_lt_of_lt hs0_lt, (sampleEnv2_st_eq hrep5).trans (Function.update_self _ _ _),
    hslot0 0 Nat.zero_lt_two, hslot0 1 Nat.one_lt_two⟩

/-- Closed witness exercising `demoteSwapIfLt_framedTriple` on the non-top swap branch
(`sRem = 0 < sTop = 1`), preserving sentinel word `12`. -/
theorem test_rootPool_demote_swap :
    ∃ (e : RootPoolEnv) (s1 : Memory.State),
      DemoteSwapIfLtPre 64 (e, (0, 0)) s1 ∧
      Memory.WellFormed 64 s1 ∧
      let r := (Memory.spec 64).clientResult s1 (demoteSwapIfLtGenProg (e, (0, 0)))
      let s2 := (Memory.spec 64).clientState s1 (demoteSwapIfLtGenProg (e, (0, 0)))
      r = 1 ∧ s2.mem ≠ s1.mem ∧ s2.mem 12 = 77 ∧
      readDirField e s2.mem dirSUsedIdx = 2 ∧
      readDirField e s2.mem (dirRootSlabIdx e 0 1) = 0 ∧
      readDirField e s2.mem (dirSlabOwnerRootIdx e 0) = 0 ∧
      readDirField e s2.mem (dirSlabOwnerOrdIdx e 0) = 1 ∧
      readPoolSlot e s2.mem 0 = 11 ∧ readPoolSlot e s2.mem 1 = 12 ∧
      readPoolSlot e s2.mem 2 = 5 ∧ readPoolSlot e s2.mem 3 = 6 := by
  let s1 := mkSampleState (2 + (2 <<< 8) + (1 <<< 16) + (1 <<< 40))
    ((5 <<< 48) + (6 <<< 52) + (11 <<< 56) + (12 <<< 60))
  have hwf1 : Memory.WellFormed 64 s1 := mkSampleState_wf (by decide) (by decide)
  have hrep1 : RootPoolRep 16 sampleEnv2 (fun _ => 4) sampleVals s1.mem := by
    constructor <;> decide
  have fSwap := demoteSwapIfLt_framedTriple sampleEnv2_valid hwf1 sampleEnv2_fr sampleEnv2_ptr
    hrep1 (u₁ := 0) (qPrev := 0) (by decide) (by decide)
  obtain ⟨hr2, hfr2, _, _, hsu2, _, _, htop2, hfwd2, _, _, _⟩ := fSwap.post
  obtain ⟨hlt1, hsr01, hso01, hp01⟩ := hfwd2 0 (by decide) 1 (by decide) fun ⟨_, h⟩ =>
    Nat.noConfusion h
  have hsu1 : readDirField sampleEnv2 s1.mem dirSUsedIdx = 2 := by decide
  have hrs01 : readDirField sampleEnv2 _ (dirRootSlabIdx sampleEnv2 0 1) = 0 :=
    Nat.lt_one_iff.mp (hsu1 ▸ hlt1)
  rw [hrs01] at hsr01 hso01 hp01
  rw [hsu1] at htop2
  refine ⟨sampleEnv2, s1, ⟨128, 16, fun _ => 4, sampleVals, sampleEnv2_valid, sampleEnv2_fr,
      sampleEnv2_ptr, hrep1, by decide, by decide⟩, hwf1,
    hr2.trans (by rw [hsu1]),
    fun hm => absurd ((congrArg (fun m => readPoolSlot sampleEnv2 m 0)
      hm).symm.trans (hp01 0 (by decide))) (by decide),
    fSwap.mem_eq_of_frontier_eq hfr2 12 sampleEnv2_not_mem_12,
    hsu2.trans (by rw [hsu1]), hrs01, hsr01, hso01, hp01 0 (by decide), hp01 1 (by decide),
    htop2 0 (by decide), htop2 1 (by decide)⟩

/-- Closed witness exercising `demoteAndPopSlab_framedTriple` on a two-slab pool whose top logical
slab sits at physical slab `0`, preserving sentinel word `12`. -/
theorem test_rootPool_demote :
    ∃ (e : RootPoolEnv) (s1 : Memory.State),
      DemoteAndPopSlabPre 64 (e, (0, 1)) s1 ∧
      Memory.WellFormed 64 s1 ∧
      let r := (Memory.spec 64).clientResult s1 (demoteAndPopSlabGenProg (e, (0, 1)))
      let s2 := (Memory.spec 64).clientState s1 (demoteAndPopSlabGenProg (e, (0, 1)))
      r = 12 ∧ s2.mem ≠ s1.mem ∧ s2.mem 12 = 77 ∧
      readDirField e s2.mem (dirSlabCntIdx 0) = 1 ∧
      readDirField e s2.mem dirSUsedIdx = 1 ∧
      readDirField e s2.mem dirTUsedIdx = 1 ∧
      readPoolSlot e s2.mem 0 = 5 ∧ readPoolSlot e s2.mem 1 = 6 ∧
      readPoolSlot e s2.mem (poolSlotOf e s2.mem 0 2) = 11 := by
  let s1 := mkSampleState (2 + (2 <<< 8) + (1 <<< 12) + (1 <<< 36))
    ((11 <<< 48) + (12 <<< 52) + (5 <<< 56) + (6 <<< 60))
  have hwf1 : Memory.WellFormed 64 s1 := mkSampleState_wf (by decide) (by decide)
  have hrep1 : RootPoolRep 16 sampleEnv2 (fun _ => 4) sampleVals s1.mem := by
    constructor <;> decide
  have fDem := demoteAndPopSlab_framedTriple sampleEnv2_valid hwf1 sampleEnv2_fr sampleEnv2_ptr
    hrep1 (u₁ := 0) (qPrev := 1) Nat.zero_lt_one (by decide) rfl
  obtain ⟨hr2, hfr2, _, hq2, _, hrep2, _⟩ := fDem.post
  have hst2 := (sampleEnv2_st_eq hrep2).trans (Function.update_self _ _ _)
  obtain ⟨hs_lt, _, _, hslab0⟩ := hrep2.slab_fwd 0 Nat.zero_lt_one 0 (hq2.symm ▸ Nat.zero_lt_one)
  have hsu2 : readDirField sampleEnv2
      ((Memory.spec 64).clientState s1 (demoteAndPopSlabGenProg (sampleEnv2, (0, 1)))).mem
      dirSUsedIdx = 1 := by omega
  have hps0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hs_lt hsu2)
  rw [hps0] at hslab0
  obtain ⟨_, hslot2, _⟩ := poolSlotOf_spec hrep2 (u₁ := 0) (idx := 2) Nat.zero_lt_one (by decide)
  refine ⟨sampleEnv2, s1, ⟨128, 16, fun _ => 4, sampleVals, sampleEnv2_valid, sampleEnv2_fr,
      sampleEnv2_ptr, hrep1, Nat.zero_lt_one, by decide, rfl⟩, hwf1, hr2,
    fun hm => absurd ((congrArg (fun m => readDirField sampleEnv2 m (dirSlabCntIdx 0))
      hm).symm.trans hq2) (by decide),
    fDem.mem_eq_of_frontier_eq hfr2 12 sampleEnv2_not_mem_12,
    hq2, hsu2, by omega, hslab0 0 Nat.zero_lt_two, hslab0 1 Nat.one_lt_two, hslot2⟩

/-- Closed witness exercising `poolPopBack_framedTriple` across both a tail pop (`3` to `2`) and a
demoting pop (`2` to `1`), preserving sentinel word `12`. -/
theorem test_rootPool_pop :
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
  let s0 := mkSampleState (1 + (1 <<< 4) + (1 <<< 8)) ((5 <<< 48) + (6 <<< 52) + (11 <<< 60))
  have hwf0 : Memory.WellFormed 64 s0 := mkSampleState_wf (by decide) (by decide)
  have hrep0 : RootPoolRep 16 sampleEnv2 (fun _ => 3) sampleVals s0.mem := by
    constructor <;> decide
  have f1 := poolPopBack_framedTriple sampleEnv2_valid hwf0 sampleEnv2_fr sampleEnv2_ptr hrep0
    (u₁ := 0) (count_b := 3) Nat.zero_lt_one rfl (by decide)
  obtain ⟨hr1, hfr1, hwf1, _, hrep1, _⟩ := f1.post
  have hfr1_le := sampleEnv2_fr.trans_eq hfr1.symm
  have f2 := poolPopBack_framedTriple sampleEnv2_valid hwf1 hfr1_le sampleEnv2_ptr hrep1
    (u₁ := 0) (count_b := 2) Nat.zero_lt_one rfl (by decide)
  obtain ⟨hr2, hfr2, _, _, hrep2, _⟩ := f2.post
  obtain ⟨_, hqK2, _, _⟩ := hrep2.root_bounds 0 Nat.zero_lt_one
  rw [Function.update_self, show sampleEnv2.slabSize = 2 from rfl] at hqK2
  have hst2 := (sampleEnv2_st_eq hrep2).trans (Function.update_self _ _ _)
  obtain ⟨_, hslot0, _⟩ := poolSlotOf_spec hrep2 (u₁ := 0) (idx := 0) Nat.zero_lt_one (by decide)
  refine ⟨sampleEnv2, s0, ⟨128, 16, fun _ => 3, sampleVals, sampleEnv2_valid, sampleEnv2_fr,
      sampleEnv2_ptr, hrep0, Nat.zero_lt_one, rfl, by decide⟩, hwf0,
    ⟨128, 16, _, sampleVals, sampleEnv2_valid, hfr1_le, sampleEnv2_ptr, hrep1,
      Nat.zero_lt_one, rfl, by decide⟩,
    hr1, hr2, fun hm => ?_,
    (f2.mem_eq_of_frontier_eq hfr2 12 sampleEnv2_not_mem_12).trans
      (f1.mem_eq_of_frontier_eq hfr1 12 sampleEnv2_not_mem_12),
    by omega, by omega, by omega, hslot0⟩
  rw [hm] at hqK2
  exact absurd hqK2 (by decide)

end CslibFrontierTests.DataStructure.WordRAM.SubconstantRootPool

end
