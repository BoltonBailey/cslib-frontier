/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.DataStructure.BTree.WordRAM.Rep
import CslibFrontier.DataStructure.BTree.WordRAM.InsertLoop
import CslibFrontier.DataStructure.BTree.WordRAM.LeafInsert
import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.DataStructure.BTree.WordRAM.SplitRoot
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.NatFarkas

/-!
# Word-RAM B-Tree Proactive Top-Down Insertion (`O(t log_t n)`)

Proactive top-down B-tree insertion code `insertCode` and halting flat program `insertProgram` over
`Cslib.WordRAM.Basis.standard` (`20` registers), following [CLRS2009], Section 18.2: splits a full
root via `splitRootCode` and descends through non-full nodes via `insertLoop`, realizing
`Cslib.SortedAssoc.insert k v tr.toList` in `O(t log_t n)` Word-RAM instructions while preserving
`Rep` (`BTree.IsWF t`) and outside memory.

## Main definitions

* `Cslib.DataStructure.BTree.WordRAM.insertCode`: structured proactive top-down B-tree insertion
  code over `Basis.standard`.
* `Cslib.DataStructure.BTree.WordRAM.insertProgram`: halting flat program
  (`insertCode.program rBase`).

## Main results

* `Cslib.DataStructure.BTree.WordRAM.insertCode_spec`,
  `Cslib.DataStructure.BTree.WordRAM.insertCode_log_spec`,
  `Cslib.DataStructure.BTree.WordRAM.insertProgram_spec`: `O(t * (tr.height + 1))` and
  `O(t log_t n)` Word-RAM instruction bounds, `Rep` preservation, `SortedAssoc.insert` correctness,
  node-allocation bound, and memory framing for `insertCode` and `insertProgram`.
* `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_insertCode`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_insertCode`,
  `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_insertProgram`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_insertProgram`: width-independence and
  determinism (`rand`-freedom) certificates.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 18.2][CLRS2009]
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

/-- Insert `(rKey, rVal)` into the B-tree arena at `rBase` of minimum degree `rDeg` using proactive
top-down node splitting ([CLRS2009], Section 18.2). -/
def insertCode : Code .standard 20 := ram[
  rZero ← #0;
  rOne ← #1;
  rTmp1 ← rBase + rOne;
  rCnt ← *rTmp1;
  if rCnt = rZero then [
    ⟪initSingleCode⟫
  ] else [
    rStride ← rDeg + rDeg;
    rTmp1 ← rStride + rStride;
    rStride ← rStride + rTmp1;
    rChild ← *rBase;
    rTmp1 ← rChild * rStride;
    rTmp1 ← rBase + rTmp1;
    rTmp1 ← rTmp1 + rOne;
    rTmp1 ← rTmp1 + rOne;
    rTmp1 ← rTmp1 + rOne;
    rNumK ← *rTmp1;
    rTmp1 ← rDeg + rDeg;
    rTmp1 ← rTmp1 - rOne;
    if rNumK = rTmp1 then [
      ⟪splitRootCode⟫
    ] else [
      rCur ← rChild
    ];
    rActive ← #1;
    ⟪insertLoop⟫
  ] ]

/-- `insertLoop_spec` started at the root `u = mem base` of the arena held in memory `mem`:
afterwards the tree read from `u` is again represented (`Rep`), with at most `l` nodes allocated. -/
private theorem insertLoop_root_spec {l w base capNodes t u cnt k v : ℕ} {mem : ℕ → ℕ}
    {x : Data 20} (ht : 2 ≤ t) (hfit : Fits w (base + arenaWords t capNodes))
    (hroot : mem base = u) (hv : ValidNode l base t mem u) (hs : SortedNode l base t mem u)
    (hnonfull : numKeys base t mem u ≤ 2 * t - 2)
    (hrange : readNodeSet l base t mem u ⊆ Finset.range cnt)
    (hcap : cnt + l ≤ capNodes) (hcnt_mem : mem (base + 1) = cnt)
    (hbdd : x.Bounded w) (hmem : x.mem = mem) (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t) (hstride : x.regs rStride = 6 * t)
    (hkey : x.regs rKey = k) (hval : x.regs rVal = v)
    (hcur : x.regs rCur = u) (hcnt_reg : x.regs rCnt = cnt) (hact : x.regs rActive = 1) :
    ∃ y, ExecWithin w insertLoop x y ((91 * t + 160) * (l + 1) + 2) ∧
      Rep base capNodes t w (readTree l base t y.mem u) y ∧
      (readTree l base t y.mem u).toList =
        Cslib.SortedAssoc.insert k v (readTree l base t mem u).toList ∧
      y.mem (base + 1) ≤ cnt + l ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint mem y.mem := by
  subst hmem
  obtain ⟨y, cnt', he, hby, hle, hle', hb0, hb1, hby_reg, hdy, hmod, -, hv', hs', -, hsub, htr⟩ :=
    insertLoop_spec ht hbdd hfit hv hs hnonfull hrange hcap hcnt_mem hz ho hbase hdeg hstride hkey
      hval hcur hcnt_reg hact
  have hu := Finset.mem_range.mp (hrange (self_mem_readNodeSet l base t x.mem u))
  have hyr : y.mem base = u := hb0.trans hroot
  have hrange' : readNodeSet l base t y.mem u ⊆ Finset.range cnt' :=
    hsub.trans <| Finset.union_subset (hrange.trans (Finset.range_subset_range.mpr hle))
      fun _ h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2
  exact ⟨y, he, ⟨hby, ht, hby_reg, hdy, hfit, by nat_farkas, Or.inr ⟨by nat_farkas, l, by rw [hyr],
    hyr ▸ hv', hyr ▸ hs', hyr ▸ hb1 ▸ hrange'⟩⟩, htr, by nat_farkas, hmod⟩

/-- `insertCode` inserts `(k, v)` into `tr` in at most
`(91 * t + 160) * (tr.height + 1) + (21 * t + 120)` standard Word-RAM instructions, preserving
`Rep` (`BTree.IsWF t tr'`), realizing `Cslib.SortedAssoc.insert k v tr.toList`, allocating at most
`tr.height + 2` arena nodes, and modifying only `[base, base + arenaWords t capNodes)`. -/
theorem insertCode_spec {w base capNodes t k v : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x)
    (hkey : x.regs rKey = k)
    (hval : x.regs rVal = v)
    (hcap : allocCount base x + tr.height + 2 ≤ capNodes) :
    ∃ y tr',
      ExecWithin w insertCode x y ((91 * t + 160) * (tr.height + 1) + (21 * t + 120)) ∧
      Rep base capNodes t w tr' y ∧
      tr'.toList = Cslib.SortedAssoc.insert k v tr.toList ∧
      allocCount base y ≤ allocCount base x + tr.height + 2 ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem := by
  dsimp only [allocCount] at hcap ⊢
  simp only [exists_and_left]
  have ⟨hbdd, ht, _, _, hfit, _, hspec⟩ := hr
  have h2 : 2 ≤ arenaWords t capNodes := Nat.le_add_right 2 _
  rcases hspec with ⟨hcnt0, rfl⟩ | ⟨hcnt_pos, l, rfl, hv, hs, hrange⟩
  · have hcap1 : 1 ≤ capNodes := by nat_farkas
    wram_exec * (disch := nat_farkas_disch) [insertCode, hcnt0]
    wram_call (initSingleCode_spec (capNodes := capNodes) ht hcap1)
      with y ⟨hby, hym, hmod, hb, hd⟩
    case hbdd => wram_bounded <;> nat_farkas [hbdd.2 (base + 1)]
    simp only [Data.set_mem] at hym hmod
    obtain ⟨hb0, hb1, hv', hs', htl, hset⟩ :=
      memInitSingle_spec (base := base) (k := k) (v := v) ht x.mem
    rw [← hym] at hb0 hb1 hv' hs' htl hset
    exact ⟨by nat_farkas, _, ⟨hby, ht, hb, hd, hfit, by nat_farkas, Or.inr ⟨by nat_farkas, 0,
      by rw [hb0], hb0 ▸ hv', hb0 ▸ hs',
      hb0.symm ▸ hset.symm ▸ hb1.symm ▸
        Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr Nat.zero_lt_one)⟩⟩,
      htl, by nat_farkas, hmod⟩
  · set cnt := x.mem (base + 1) with hcnt_def
    set oldRoot := x.mem base with holdRoot_def
    rw [hv.balanced_and_height.2] at hcap ⊢
    have hr_lt_cnt : oldRoot < cnt :=
      Finset.mem_range.mp (hrange (self_mem_readNodeSet l base t x.mem oldRoot))
    have har := nodeAddr_add_le_arena (base := base) (capNodes := capNodes) (u := oldRoot)
      (by nat_farkas) (o := 6 * t) le_rfl
    have hna_r := nodeAddr_eq_add base t oldRoot
    have hnk : x.mem (nodeAddr base t oldRoot + 1) = numKeys base t x.mem oldRoot := rfl
    wram_exec * -split (disch := nat_farkas_disch) [insertCode, ← holdRoot_def, ← hcnt_def, hna_r,
      id (by nat_farkas : t + t + (t + t + (t + t)) = 6 * t),
      id (by nat_farkas : t + t - 1 = 2 * t - 1)]
    refine WP.name fun y hy => ?_
    have hby : y.Bounded w := hy ▸ by
      wram_bounded <;>
        nat_farkas [hbdd.2 base, hbdd.2 (base + 1), hbdd.2 (nodeAddr base t oldRoot + 1)]
    subst hy
    wram_exec * (disch := nat_farkas_disch) []
    · have hcap2 : cnt + 2 ≤ capNodes := by nat_farkas
      wram_call (splitRootCode_spec (capNodes := capNodes) ht hr_lt_cnt hcap2)
        with x₂ ⟨hbx₂, hmem₂, hmod₂, hz₂, ho₂, hb₂, hd₂, hst₂, hk₂, hv₂, hcur₂, hcnt₂⟩
      simp only [Data.set_mem] at hmem₂ hmod₂
      obtain ⟨hmr_b0, hmr_b1, hv_r1, hs_r1, hnk_r1, hrange_r1, htr_r1⟩ :=
        memSplitRoot_spec ht hv hs hc hrange
      rw [← hmem₂] at hmr_b0 hmr_b1 hv_r1 hs_r1 hnk_r1 hrange_r1 htr_r1
      have ⟨hnf1, hcap_r1⟩ : numKeys base t x₂.mem (cnt + 1) ≤ 2 * t - 2 ∧
          cnt + 2 + (l + 1) ≤ capNodes := ⟨by nat_farkas, by nat_farkas⟩
      wram_exec * (disch := nat_farkas_disch) []
      wram_call (insertLoop_root_spec ht hfit hmr_b0 hv_r1 hs_r1 hnf1 hrange_r1 hcap_r1 hmr_b1)
        with y ⟨hrep, htr, hcnt', hmod⟩
      case hbdd =>
        wram_bounded
        nat_farkas
      exact ⟨by nat_farkas, _, hrep, htr.trans (by rw [htr_r1]), by nat_farkas,
        by simpa only [Finset.union_self] using hmod₂.trans hmod⟩
    · have := hv.numKeys_le
      have ⟨hnf0, hcap_r0⟩ : numKeys base t x.mem oldRoot ≤ 2 * t - 2 ∧ cnt + l ≤ capNodes :=
        ⟨by nat_farkas, by nat_farkas⟩
      wram_call (insertLoop_root_spec ht hfit holdRoot_def.symm hv hs hnf0 hrange hcap_r0
          hcnt_def.symm) with y ⟨hrep, htr, hcnt', hmod⟩
      case hbdd =>
        wram_bounded
        nat_farkas
      have := Nat.mul_le_mul_left (91 * t + 160) (by nat_farkas : l + 1 ≤ l + 1 + 1)
      exact ⟨by nat_farkas, _, hrep, htr, by nat_farkas, hmod⟩

/-- Logarithmic `O(t log_t n)` Word-RAM instruction bound for `insertCode`. -/
theorem insertCode_log_spec {w base capNodes t k v : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x)
    (hkey : x.regs rKey = k)
    (hval : x.regs rVal = v)
    (hcap : allocCount base x + tr.height + 2 ≤ capNodes) :
    ∃ y tr',
      ExecWithin w insertCode x y
        ((91 * t + 160) * (Nat.log t ((tr.size + 1) / 2) + 2) + (21 * t + 120)) ∧
      Rep base capNodes t w tr' y ∧
      tr'.toList = Cslib.SortedAssoc.insert k v tr.toList ∧
      allocCount base y ≤ allocCount base x + tr.height + 2 ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem := by
  obtain ⟨y, tr', he, hrep, htl, hcnt, hmod⟩ := insertCode_spec hr hkey hval hcap
  have := Nat.mul_le_mul_left (91 * t + 160)
    (show tr.height + 1 ≤ Nat.log t ((tr.size + 1) / 2) + 2 by have := hr.height_le_log; nat_farkas)
  exact ⟨y, tr', he.mono (by nat_farkas), hrep, htl, hcnt, hmod⟩

/-- Complete flat Word-RAM insertion program (`insertCode` followed by `halt rBase`). -/
def insertProgram : Program .standard 20 := insertCode.program rBase

/-- `insertCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_insertCode : ¬insertCode.ReadsWidth := by
  simp [insertCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_readsWidth_initSingleCode,
    not_readsWidth_splitRootCode, not_readsWidth_insertLoop]

/-- `insertCode` is deterministic (`rand`-free). -/
theorem isRandFree_insertCode : insertCode.IsRandFree := by
  simp [insertCode, Code.IsRandFree, isRandFree_initSingleCode,
    isRandFree_splitRootCode, isRandFree_insertLoop]

/-- `insertProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_insertProgram : ¬insertProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_insertCode rBase

/-- `insertProgram` is deterministic (`rand`-free). -/
theorem isRandFree_insertProgram : insertProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_insertCode

/-- Complete halting flat-program specification of `insertProgram`: runs in at most
`(91 * t + 160) * (Nat.log t ((tr.size + 1) / 2) + 2) + (21 * t + 121)` Word-RAM instructions
(charging the final `halt`), halting with `base` in `rBase` while preserving `Rep` on `tr'` with
`tr'.toList = Cslib.SortedAssoc.insert k v tr.toList`, bounding node allocation, and modifying only
`[base, base + arenaWords t capNodes)`. -/
theorem insertProgram_spec {w base capNodes t k v : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x)
    (hkey : x.regs rKey = k)
    (hval : x.regs rVal = v)
    (hcap : allocCount base x + tr.height + 2 ≤ capNodes) :
    ∃ y tr' steps,
      Runs w insertProgram ⟨0, x⟩ ⟨insertCode.size, y⟩ steps ∧
      step w insertProgram ⟨insertCode.size, y⟩ = .halt base ∧
      steps + 1 ≤ (91 * t + 160) * (Nat.log t ((tr.size + 1) / 2) + 2) + (21 * t + 121) ∧
      Rep base capNodes t w tr' y ∧
      tr'.toList = Cslib.SortedAssoc.insert k v tr.toList ∧
      allocCount base y ≤ allocCount base x + tr.height + 2 ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem := by
  obtain ⟨y, tr', ⟨steps, hle, hexec⟩, hrep, htl, hcnt, hmod⟩ :=
    insertCode_log_spec hr hkey hval hcap
  have hruns : Runs w insertProgram ⟨0, x⟩ ⟨insertCode.size, y⟩ steps := by
    simpa only [Nat.zero_add] using
      hexec.runs (pc := 0) (p := insertProgram) (Program.Contains.self _).append_left
  have hhalt : step w insertProgram ⟨0 + insertCode.size, y⟩ = .halt (y.regs rBase) :=
    step_halt (by simp [insertProgram, Code.program])
  rw [Nat.zero_add, hrep.base_eq] at hhalt
  exact ⟨y, tr', steps, hruns, hhalt, by nat_farkas, hrep, htl, hcnt, hmod⟩

end Cslib.DataStructure.BTree.WordRAM
