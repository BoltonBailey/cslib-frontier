/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.BaseCaseBSearch
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.CoordSort
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsCode
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsInvariant
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Structured

import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.DomDfsStep
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Per-Slab Permutation Loop and Naive Slab-1 Fallback for `[Chan2008]` Zero-Weight Triangle

This module verifies one complete middle-vertex slab iteration `chanDomSlabStepCode` of the
`[Chan2008]` unrestricted Zero-Weight Triangle solver:

* When the current slab width is `ds = 1`, it executes the direct `O(t^2)` fallback
  `chanDomSlab1Code` scanning all `(a, c)` pairs for the single middle vertex `b0`.
* When `ds ≥ 2`, it computes `ds!` (`computeFactCode`) and iterates over all `pIdx < ds!`
  (`chanDomSlabPermLoopCode`): decoding the permutation `π = fyDecode ds pIdx`, preparing and
  sorting the initial `2 * t` red/blue points on coordinate `0` (`chanDomSlabPermPrepCode`),
  pushing the root frame, and running `domDfsLoopCode`.
* Summing the base-case work across all `ds!` permutations uses the unique-permutation partition
  (`sum_card_domFramePairs_fyDecode`) to bound total base-case probes by `t^2`, yielding the
  per-slab cost `chanSlabStepBound t d = O(t^2 log d)`.

## Main definitions

* `chanSlabFootprint`: contiguous workspace footprint (`2 * d + 6 * t + d * (2 * t) + 3 * d * t`
  words starting at `work`) used during slab processing.
* `chanSlabStepBound`: per-slab instruction bound `t^2 (40 (⌊log₂ d⌋ + 1) + 1600) + 600 t + 600`.
* `ChanSlabRegs`: invariant structure bundling the 12 read-only slab-level registers.
* `chanDomSlabStepCode`: Word-RAM code processing one slab `[b0, b0 + min d (t - b0))` and
  advancing `zB0`.

## Main results

* `chanSlabSize_le_clog_add_one`: upper bound `chanSlabSize t ≤ ⌈log₂ (2 * t)⌉ + 1`.
* `not_readsWidth_chanDomSlabStepCode`, `isRandFree_chanDomSlabStepCode`: width-independence and
  determinism of `chanDomSlabStepCode`.
* `exec_chanDomSlabStep`: correctness, `chanSlabStepBound` time bound, and footprint/register
  preservation for a single slab iteration.

## Implementation notes

Named invariant (`PermLoopInv`) and step-bound definitions (`chanSlabFootprint`,
`chanPermStepBound`, `chanSlabStepBound`) replace nested tuple projections and repeated
`let`-bindings across slab-loop specifications.
`not_readsWidth_chanDomSlabStepCode` and `isRandFree_chanDomSlabStepCode` compose directly from
the leaf subroutine lemmas without unfolding `MergeSort` or `domDfsLoopCode`.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg

attribute [local wram_arith]
  chanKeyBase chanSortPermBase chanTmpPtsBase chanLevelBase chanStackBase

/-! ## Slab-Level Footprint, Step Bounds, and Read-Only Registers -/

/-- Workspace footprint modified during slab processing (`2 * d + 6 * t + d * (2 * t) + 3 * d * t`
words starting at `work`). -/
abbrev chanSlabFootprint (work d t : ℕ) : Finset ℕ :=
  (Block.mk work (2 * d + 6 * t + d * (2 * t) + 3 * d * t)).footprint

/-- Non-base-case per-permutation instruction budget for slab width `ds` and graph size `t`. -/
private abbrev chanPermStepBound (t ds : ℕ) : ℕ :=
  20 * ds + 10 + (10 * t + 12) +
    (90 * (2 * t) * (Nat.log 2 (2 * t) + 1) + 47 * (2 * t) + 56) + 17 +
    (90 * (Nat.log 2 (2 * t) + 1) + 150) * (2 * t) *
      domPot (ds - 1) (Nat.clog 2 (2 * t)) + 20

/-- Per-slab instruction bound for slab size `d` and graph size `t`. -/
abbrev chanSlabStepBound (t d : ℕ) : ℕ :=
  t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 600

/-- Read-only register bundle preserved across every slab iteration. -/
structure ChanSlabRegs (t bAB bBC bAC M work d : ℕ) (s : Data 44) : Prop where
  /-- Graph size `t`. -/
  rT : s.regs zT = t
  /-- Base address of matrix `wAB`. -/
  rAB : s.regs zBaseAB = bAB
  /-- Base address of matrix `wBC`. -/
  rBC : s.regs zBaseBC = bBC
  /-- Base address of matrix `wAC`. -/
  rAC : s.regs zBaseAC = bAC
  /-- Entry magnitude bound `M`. -/
  rM : s.regs zM = M
  /-- Workspace base address `work`. -/
  rWork : s.regs zWork = work
  /-- Slab size `d = chanSlabSize t`. -/
  rD : s.regs zD = d
  /-- Constant `0`. -/
  rZero : s.regs zZero = 0
  /-- Constant `1`. -/
  rOne : s.regs zOne = 1
  /-- Constant `2`. -/
  rTwo : s.regs zTwo = 2
  /-- Precomputed `2 * M`. -/
  rTwoM : s.regs zTwoM = 2 * M
  /-- Precomputed `3 * M`. -/
  rThreeM : s.regs zThreeM = 3 * M

/-! ## Slab-1 Fallback and Slab-Loop Code -/

private def chanDomSlab1CellCode : Code .standard 44 := ram[
  zS0 ← zI * zT; zS0 ← zS0 + zB0; zS0 ← zBaseAB + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS1 zS2 zS3 zZero zTwo zM⟫;
  zS0 ← zB0 * zT; zS0 ← zS0 + zJ; zS0 ← zBaseBC + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS4 zS2 zS3 zZero zTwo zM⟫;
  zS1 ← zS1 + zS4;
  zS0 ← zI * zT; zS0 ← zS0 + zJ; zS0 ← zBaseAC + zS0; zS0 ← *zS0;
  ⟪decodeShiftCode zS0 zS4 zS2 zS3 zZero zTwo zM⟫;
  zS1 ← zS1 + zS4;
  if zS1 = zThreeM then [ zAns ← zOne ] else [ zS0 ← zS0 ] ]

private def chanDomSlab1InnerCode : Code .standard 44 := ram[
  while zJ < zT do [
    ⟪chanDomSlab1CellCode⟫;
    zJ ← zJ + zOne ] ]

private def chanDomSlab1Code : Code .standard 44 := ram[
  zI ← #0;
  while zI < zT do [
    zJ ← #0;
    ⟪chanDomSlab1InnerCode⟫;
    zI ← zI + zOne ] ]

private def computeFactCode : Code .standard 44 := ram[
  zFact ← #1; zI ← #1;
  while zI < zDs do [ zI ← zI + zOne; zFact ← zFact * zI ];
  zMCoord ← zDs - zOne; zPIdx ← #0 ]

private def chanDomSlabPermPrepCode : Code .standard 44 := ram[
  ⟪fyDecodeCode⟫;
  zS0 ← zD + zD; zS1 ← zT + zT; zK ← zS1;
  zS2 ← zWork + zS0; zS2 ← zS2 + zS1; zS2 ← zS2 + zS1;
  ⟪fillRangeLoop zS2 zK zI zOne zS3⟫;
  zCoord ← #0;
  ⟪buildCoordKeysAndSortCode⟫ ]

private def chanDomSlabPermStepCode : Code .standard 44 := ram[
  ⟪chanDomSlabPermPrepCode⟫;
  zSp ← #0;
  ⟪domDfsPushCode zZero zZero zK⟫;
  ⟪domDfsLoopCode⟫;
  zPIdx ← zPIdx + zOne ]

private def chanDomSlabPermLoopCode : Code .standard 44 := ram[
  while zPIdx < zFact do [ ⟪chanDomSlabPermStepCode⟫ ] ]

/-- Word-RAM subroutine processing one middle-vertex slab `[zB0, zB0 + min zD (zT - zB0))` and
advancing `zB0` to the start of the next slab. -/
def chanDomSlabStepCode : Code .standard 44 := ram[
  zDs ← zT - zB0;
  if zD < zDs then [ zDs ← zD ] else [ zS0 ← zS0 ];
  if zDs = zOne then [ ⟪chanDomSlab1Code⟫ ] else [
    ⟪computeFactCode⟫;
    ⟪chanDomSlabPermLoopCode⟫ ];
  zB0 ← zB0 + zDs ]

/-- `chanDomSlabStepCode` never reads word width. -/
theorem not_readsWidth_chanDomSlabStepCode : ¬chanDomSlabStepCode.ReadsWidth := by
  simp only [chanDomSlabStepCode, chanDomSlab1Code, chanDomSlab1InnerCode, chanDomSlab1CellCode,
    chanDomSlabPermLoopCode, chanDomSlabPermStepCode, chanDomSlabPermPrepCode, computeFactCode,
    Code.ReadsWidth, not_readsWidth_decodeShiftCode, not_readsWidth_fyDecodeCode,
    not_readsWidth_fillRangeLoop, not_readsWidth_buildCoordKeysAndSortCode,
    not_readsWidth_domDfsPushCode, not_readsWidth_domDfsLoopCode, false_or, or_false]
  decide

/-- `chanDomSlabStepCode` is randomness-free. -/
theorem isRandFree_chanDomSlabStepCode : chanDomSlabStepCode.IsRandFree := by
  simp only [chanDomSlabStepCode, chanDomSlab1Code, chanDomSlab1InnerCode, chanDomSlab1CellCode,
    chanDomSlabPermLoopCode, chanDomSlabPermStepCode, chanDomSlabPermPrepCode, computeFactCode,
    Code.IsRandFree, isRandFree_decodeShiftCode, isRandFree_fyDecodeCode,
    isRandFree_fillRangeLoop, isRandFree_buildCoordKeysAndSortCode,
    isRandFree_domDfsPushCode, isRandFree_domDfsLoopCode, and_true]

/-! ## Slab-1 Direct Fallback Verification -/

private theorem exec_chanDomSlab1Cell {w bAB bBC bAC M : ℕ} {I : ZeroTriangleInstance}
    {a b c : Fin I.t} (u : Data 44) (hmat : MatrixMem I bAB bBC bAC M u.mem)
    (hT : u.regs zT = I.t) (hAB : u.regs zBaseAB = bAB) (hBC : u.regs zBaseBC = bBC)
    (hAC : u.regs zBaseAC = bAC) (hM : u.regs zM = M) (h3M : u.regs zThreeM = 3 * M)
    (hB0 : u.regs zB0 = b.val) (h0 : u.regs zZero = 0) (h1 : u.regs zOne = 1) (h2 : u.regs zTwo = 2)
    (hI : u.regs zI = a.val) (hJ : u.regs zJ = c.val) (hans : u.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ v, ExecWithin w chanDomSlab1CellCode u v 41 ∧
      v.mem = u.mem ∧ v.regs zAns ≤ 1 ∧
      (v.regs zAns = 1 ↔ u.regs zAns = 1 ∨ I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ r : Fin 44, r.val < 26 → r ≠ zAns → v.regs r = u.regs r := by
  have hfit2M : Fits w (2 * M) := by fits
  have := List.mul_add_lt_sq a.isLt b.isLt
  have := List.mul_add_lt_sq b.isLt c.isLt
  have := List.mul_add_lt_sq a.isLt c.isLt
  have := shiftSigned_le_two_mul (hmat.boundAB a b)
  have := shiftSigned_le_two_mul (hmat.boundBC b c)
  have := shiftSigned_le_two_mul (hmat.boundAC a c)
  have hsum_iff := shiftSigned_sum_three_iff (hmat.boundAB a b) (hmat.boundBC b c)
    (hmat.boundAC a c)
  refine WP.exists_execWithin ?_
  unfold chanDomSlab1CellCode
  wram_exec * [hmat.ab a b]
  wram_call (exec_decodeShiftCode (M := M) (z := I.wAB a b) (by decide))
    [hmat.boundAB a b, hfit2M] with v₁ ⟨hv1_sh, hv1_m, hv1_p⟩
  wram_exec * [hv1_m, hmat.bc b c]
  wram_call (exec_decodeShiftCode (M := M) (z := I.wBC b c) (by decide))
    [hmat.boundBC b c, hfit2M] with v₂ ⟨hv2_sh, hv2_m, hv2_p⟩
  wram_exec * [hv2_m, hv1_m, hmat.ac a c]
  wram_call (exec_decodeShiftCode (M := M) (z := I.wAC a c) (by decide))
    [hmat.boundAC a c, hfit2M] with v₃ ⟨hv3_sh, hv3_m, hv3_p⟩
  have hv3_r (r : Fin 44) (hr : r.val < 26) : v₃.regs r = u.regs r := by
    have hne (q : Fin 44) (hq : 26 ≤ q.val := by decide) : r ≠ q := ne_of_lt_26_le hr hq
    simp only [hv3_p r (hne zS4) (hne zS2) (hne zS3), hv2_p r (hne zS4) (hne zS2) (hne zS3),
      hv1_p r (hne zS1) (hne zS2) (hne zS3), Data.set_regs, Function.update_of_ne (hne zS0),
      Function.update_of_ne (hne zS1)]
  wram_exec *
  · exact ⟨by mem_frame, by wram_simp, by wram_simp [hsum_iff.mp hc, or_true],
      fun r hr hneA => by
        simp only [Data.set_regs, Function.update_of_ne hneA,
          Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS1.val)), hv3_r r hr]⟩
  · exact ⟨by mem_frame, by wram_simp * [hans],
      by wram_simp *; exact ⟨Or.inl, fun h => h.elim id fun h0 => absurd (hsum_iff.mpr h0) hc⟩,
      fun r hr _ => by
        simp only [Data.set_regs,
          Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS0.val)),
          Function.update_of_ne (ne_of_lt_26_le hr (by decide : 26 ≤ zS1.val)), hv3_r r hr]⟩

private theorem exec_chanDomSlab1Inner {w bAB bBC bAC M b0 : ℕ} {I : ZeroTriangleInstance}
    {a : Fin I.t} (s : Data 44) (hmat : MatrixMem I bAB bBC bAC M s.mem) (hb0 : b0 < I.t)
    (hT : s.regs zT = I.t) (hAB : s.regs zBaseAB = bAB) (hBC : s.regs zBaseBC = bBC)
    (hAC : s.regs zBaseAC = bAC) (hM : s.regs zM = M) (h3M : s.regs zThreeM = 3 * M)
    (hB0 : s.regs zB0 = b0) (h0 : s.regs zZero = 0) (h1 : s.regs zOne = 1) (h2 : s.regs zTwo = 2)
    (hI : s.regs zI = a.val) (hJ : s.regs zJ = 0) (hans : s.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ y, ExecWithin w chanDomSlab1InnerCode s y (44 * I.t + 2) ∧
      y.mem = s.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ c : Fin I.t, I.wAB a ⟨b0, hb0⟩ + I.wBC ⟨b0, hb0⟩ c + I.wAC a c = 0) ∧
      ∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zJ → y.regs r = s.regs r := by
  let b : Fin I.t := ⟨b0, hb0⟩
  let Pi (jj : ℕ) (u : Data 44) : Prop :=
    u.mem = s.mem ∧ (∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zJ → u.regs r = s.regs r) ∧
      u.regs zAns ≤ 1 ∧ (u.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ c : Fin I.t, c.val < jj ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0)
  obtain ⟨y, hy, ⟨hm, hregs, hans', hiff⟩, _⟩ := ExecWithin.loop_count (B := .standard) (w := w)
    (index := zJ) (limit := zT) (N := I.t) (T := 42)
    (body := ram[ ⟪chanDomSlab1CellCode⟫; zJ ← zJ + zOne ]) Pi
    (fun _ ⟨_, hr, _⟩ => by regs_frame) (by
      intro u ⟨hu_m, hu_r, hu_ans, hu_iff⟩ hltj
      set jj := u.regs zJ
      let c : Fin I.t := ⟨jj, hltj⟩
      refine WP.exists_execWithin ?_
      wram_call (exec_chanDomSlab1Cell (a := a) (b := b) (c := c))
        [hu_m, hmat, hu_ans, hfit_val, hfit_addr] with v ⟨hvm, hvans, hviff, hvr⟩
      wram_exec * [hvr zJ (by decide) (by decide), show u.regs zJ = jj from rfl]
      refine ⟨⟨hvm.trans hu_m, fun r hr hA hJ' => by
          rw [Data.set_regs, Function.update_of_ne hJ', hvr r hr hA, hu_r r hr hA hJ'],
        by wram_simp [hvans], ?_⟩, by wram_simp⟩
      wram_simp [hviff, hu_iff, or_assoc]
      refine or_congr_right ?_
      simp only [Nat.lt_succ_iff, le_iff_lt_or_eq, or_and_right, exists_or]
      exact or_congr_right ⟨fun h => ⟨c, rfl, h⟩, fun ⟨c', heq, h⟩ => (Fin.ext heq : c' = c) ▸ h⟩)
    (hJ ▸ Nat.zero_le I.t) ⟨rfl, fun _ _ _ _ => rfl, hans, by simp [hJ]⟩
  rw [hJ, Nat.sub_zero] at hy
  exact ⟨y, hy.mono (by omega), hm, hans',
    hiff.trans (or_congr_right ⟨fun ⟨c, _, h⟩ => ⟨c, h⟩, fun ⟨c, h⟩ => ⟨c, c.isLt, h⟩⟩), hregs⟩

private theorem exec_chanDomSlab1Code {w bAB bBC bAC M b0 : ℕ} {I : ZeroTriangleInstance}
    (x : Data 44) (hmat : MatrixMem I bAB bBC bAC M x.mem) (hb0 : b0 < I.t)
    (hT : x.regs zT = I.t) (hAB : x.regs zBaseAB = bAB) (hBC : x.regs zBaseBC = bBC)
    (hAC : x.regs zBaseAC = bAC) (hM : x.regs zM = M) (h3M : x.regs zThreeM = 3 * M)
    (hB0 : x.regs zB0 = b0) (h0 : x.regs zZero = 0) (h1 : x.regs zOne = 1) (h2 : x.regs zTwo = 2)
    (hans : x.regs zAns ≤ 1)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (max (max bAB bBC) bAC + I.t * I.t + I.t + 2)) :
    ∃ y, ExecWithin w chanDomSlab1Code x y (44 * I.t * I.t + 8 * I.t + 4) ∧
      y.mem = x.mem ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ a c : Fin I.t, I.wAB a ⟨b0, hb0⟩ + I.wBC ⟨b0, hb0⟩ c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zAns → i ≠ zI → i ≠ zJ → y.regs i = x.regs i := by
  let b : Fin I.t := ⟨b0, hb0⟩
  let Po (ii : ℕ) (s : Data 44) : Prop :=
    s.mem = x.mem ∧
      (∀ r : Fin 44, r.val < 26 → r ≠ zAns → r ≠ zI → r ≠ zJ → s.regs r = x.regs r) ∧
      s.regs zAns ≤ 1 ∧ (s.regs zAns = 1 ↔ x.regs zAns = 1 ∨
        ∃ a : Fin I.t, a.val < ii ∧ ∃ c : Fin I.t, I.wAB a b + I.wBC b c + I.wAC a c = 0)
  refine WP.exists_execWithin ?_
  unfold chanDomSlab1Code
  wram_exec *
  wram_call (ExecWithin.loop_count (index := zI) (limit := zT) (N := I.t) (T := 44 * I.t + 6) Po
    (fun _ ⟨_, hr, _⟩ => by regs_frame) (by
      intro s ⟨hs_m, hs_r, hs_ans, hs_iff⟩ hlt
      set ii := s.regs zI
      let a : Fin I.t := ⟨ii, hlt⟩
      refine WP.exists_execWithin ?_
      wram_exec *
      wram_call (exec_chanDomSlab1Inner (a := a) (b0 := b0))
        [hs_m, hmat, hb0, hs_ans, hfit_val, hfit_addr] with u₂ ⟨hu2m, hu2ans, hu2iff, hu2r⟩
      wram_exec * [hu2r zI (by decide) (by decide) (by decide), show s.regs zI = ii from rfl]
      refine ⟨⟨hu2m.trans hs_m, fun r hr hA hI' hJ' => by
          rw [Data.set_regs, Function.update_of_ne hI', hu2r r hr hA hJ', Data.set_regs,
            Function.update_of_ne hJ', hs_r r hr hA hI' hJ'],
        by wram_simp [hu2ans], ?_⟩, by wram_simp⟩
      wram_simp [hu2iff, hs_iff, or_assoc]
      refine or_congr_right ?_
      simp only [Nat.lt_succ_iff, le_iff_lt_or_eq, or_and_right, exists_or]
      exact or_congr_right ⟨fun h => ⟨a, rfl, h⟩, fun ⟨a', heq, h⟩ => (Fin.ext heq : a' = a) ▸ h⟩)
    (by wram_simp; exact Nat.zero_le I.t)
    ⟨rfl, fun r _ _ hI' _ => by simp only [Data.set_regs, Function.update_of_ne hI'],
      by wram_simp [hans], by wram_simp; simp⟩) with y ⟨⟨hm, hregs, hans', hiff⟩, _⟩
  have : I.t * (44 * I.t + 6 + 2) = 44 * I.t * I.t + 8 * I.t := by ring
  exact ⟨by wram_simp; omega, hm, hans',
    hiff.trans (or_congr_right ⟨fun ⟨a, _, c, h⟩ => ⟨a, c, h⟩, fun ⟨a, c, h⟩ => ⟨a, a.isLt, c, h⟩⟩),
    hregs⟩

/-! ## Permutation Partition and Per-Slab Cost Bound -/

private theorem sum_card_domFramePairs_fyDecode (I : ZeroTriangleInstance) (b0 ds : ℕ) :
    ∑ j ∈ Finset.range ds.factorial,
      (domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))).card = I.t * I.t := by
  have hmem_iff (j : ℕ) (p : Fin I.t × Fin I.t) :
      p ∈ domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t)) ↔
        SlabPairMatches I b0 ds (fyDecode ds j) p.1 p.2 := by
    have := p.1.isLt
    have := p.2.isLt
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_range]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨by omega, by omega, h⟩⟩
  have huniq_p (p : Fin I.t × Fin I.t) := existsUnique_fyDecode_slabPermMatches ds
    (fun k => if hk : b0 + k < I.t then I.wAB p.1 ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ p.2 else 0)
  have hdisj : ∀ j₁ ∈ Finset.range ds.factorial, ∀ j₂ ∈ Finset.range ds.factorial, j₁ ≠ j₂ →
      Disjoint (domFramePairs I b0 ds (fyDecode ds j₁) (List.range (2 * I.t)))
        (domFramePairs I b0 ds (fyDecode ds j₂) (List.range (2 * I.t))) := fun j₁ hj₁ j₂ hj₂ hne =>
    Finset.disjoint_left.2 fun p hp₁ hp₂ => by
      obtain ⟨_, _, huniq⟩ := huniq_p p
      exact hne ((huniq j₁ ⟨Finset.mem_range.mp hj₁, (hmem_iff _ _).1 hp₁⟩).trans
        (huniq j₂ ⟨Finset.mem_range.mp hj₂, (hmem_iff _ _).1 hp₂⟩).symm)
  rw [← Finset.card_biUnion hdisj]
  have huniv : (Finset.range ds.factorial).biUnion
      (fun j => domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))) = Finset.univ := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true, hmem_iff]
    obtain ⟨j, ⟨hj, hm⟩, _⟩ := huniq_p p
    exact ⟨j, hj, hm⟩
  rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Upper bound `chanSlabSize t ≤ ⌈log₂ (2 * t)⌉ + 1`. -/
theorem chanSlabSize_le_clog_add_one (t : ℕ) :
    chanSlabSize t ≤ Nat.clog 2 (2 * t) + 1 := by
  unfold chanSlabSize
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · decide
  · have h1 : t + 2 ≤ 2 ^ (Nat.clog 2 (2 * t) + 1) := by
      have := Nat.le_pow_clog Nat.one_lt_two (2 * t)
      rw [pow_succ]
      omega
    have hb : Nat.log 2 (t + 2) ≤ Nat.clog 2 (2 * t) + 1 :=
      (Nat.log_mono_right h1).trans (Nat.log_pow Nat.one_lt_two _).le
    exact max_le (by omega) ((Nat.div_le_self _ _).trans hb)

private theorem chanDomSlab_cost_le {t ds : ℕ} (ht : 1 ≤ t) (hds_ge2 : 2 ≤ ds)
    (hds_le : ds ≤ chanSlabSize t) :
    ds.factorial * chanPermStepBound t ds + (40 * (Nat.log 2 ds + 1) + 70) * (t * t) +
      4 * ds + 12 ≤ chanSlabStepBound t (chanSlabSize t) - 10 := by
  set d := chanSlabSize t
  set L := Nat.clog 2 (2 * t)
  set P := domPot (ds - 1) L
  have hwork_le := chanSlabSize_work_le (t := t) (le_trans hds_ge2 hds_le)
  have hlog_le : Nat.log 2 (2 * t) ≤ L := Nat.log_le_clog 2 (2 * t)
  have hlog_ds : Nat.log 2 ds ≤ Nat.log 2 d := Nat.log_mono_right hds_le
  have hd_le_L : ds - 1 ≤ L + 1 := (by omega : ds - 1 ≤ d).trans (chanSlabSize_le_clog_add_one t)
  have hpot_le : P + 1 ≤ (L + 2) ^ (ds - 1) * 2 ^ (ds - 1) :=
    domPot_add_one_le_chan hd_le_L le_rfl
  have hprod_le : ds.factorial * ((L + 2) * (P + 1) * 2) ≤ t + 2 := by
    have h1 : (L + 2) * (P + 1) * 2 ≤ (L + 2) ^ ds * 2 ^ ds := by
      calc (L + 2) * (P + 1) * 2
          ≤ (L + 2) * ((L + 2) ^ (ds - 1) * 2 ^ (ds - 1)) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ hpot_le)
        _ = (L + 2) ^ (ds - 1 + 1) * 2 ^ (ds - 1 + 1) := by rw [pow_succ, pow_succ]; ring
        _ = (L + 2) ^ ds * 2 ^ ds := by rw [Nat.sub_add_cancel (by omega)]
    have h2 : ds.factorial * ((L + 2) ^ ds * 2 ^ ds) ≤ d.factorial * (L + 2) ^ d * 2 ^ d := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le hds_le)
        (Nat.pow_le_pow_right (by omega) hds_le)) (Nat.pow_le_pow_right (by omega) hds_le)
    exact (Nat.mul_le_mul_left _ h1).trans (h2.trans hwork_le)
  have hfact_pos : 1 ≤ ds.factorial := Nat.factorial_pos ds
  have hlog_t : Nat.log 2 (2 * t) * t ≤ L * t := Nat.mul_le_mul_right t hlog_le
  have hlog_tP : Nat.log 2 (2 * t) * t * P ≤ L * t * P := Nat.mul_le_mul_right P hlog_t
  have hBperm_le : chanPermStepBound t ds ≤ 300 * t * ((L + 2) * (P + 1) * 2) + 20 * ds + 120 := by
    dsimp only [chanPermStepBound, L, P] at hlog_t hlog_tP ⊢
    nlinarith [Nat.zero_le (t * domPot (ds - 1) (Nat.clog 2 (2 * t))),
      Nat.zero_le (t * Nat.clog 2 (2 * t) * domPot (ds - 1) (Nat.clog 2 (2 * t)))]
  have hB_total := Nat.mul_le_mul_left ds.factorial hBperm_le
  have hfact_le : ds.factorial ≤ t + 2 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (L + 2) * (P + 1) * 2)).trans hprod_le
  have hds_prod : ds.factorial * ds ≤ t + 2 :=
    (Nat.mul_le_mul_left _ (by
      have : ds ≤ L + 2 := by omega
      nlinarith [Nat.zero_le (L * P)])).trans hprod_le
  have hprod_t : t * (ds.factorial * ((L + 2) * (P + 1) * 2)) ≤ t * (t + 2) :=
    Nat.mul_le_mul_left t hprod_le
  have hlog_ds_t : Nat.log 2 ds * (t * t) ≤ Nat.log 2 d * (t * t) :=
    Nat.mul_le_mul_right (t * t) hlog_ds
  have hsub : chanSlabStepBound t d - 10 =
      t * t * (40 * (Nat.log 2 d + 1) + 1600) + 600 * t + 590 := by
    dsimp only [chanSlabStepBound]; omega
  rw [hsub]
  nlinarith

/-! ## Permutation Prep, Step, Loop, and Factorial Subroutines -/

private theorem exec_chanDomSlabPermPrep {w bAB bBC bAC M work d b0 ds pIdx : ℕ}
    {I : ZeroTriangleInstance} {ufMem : ℕ → ℕ} (v : Data 44)
    (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t) (hlt_p : pIdx < ds.factorial)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work d I.t) ufMem m → MatrixMem I bAB bBC bAC M m)
    (hv_mod : Modifies (chanSlabFootprint work d I.t) ufMem v.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d v)
    (hvB0 : v.regs zB0 = b0) (hvDs : v.regs zDs = ds) (hvPIdx : v.regs zPIdx = pIdx)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4)) (hfit_fact : Fits w ds.factorial)
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    ∃ v₃, ExecWithin w chanDomSlabPermPrepCode v v₃
        (20 * ds + 10 + (10 * I.t + 12) +
          (90 * (2 * I.t) * (Nat.log 2 (2 * I.t) + 1) + 47 * (2 * I.t) + 56)) ∧
      ∃ pts0, Modifies (chanSlabFootprint work d I.t) ufMem v₃.mem ∧
        Block.HoldsList work (fyDecode ds pIdx) v₃.mem ∧
        Block.HoldsList (chanLevelBase work d I.t) pts0 v₃.mem ∧
        pts0.Perm (List.range (2 * I.t)) ∧
        pts0.Pairwise (fun p q =>
          domCoordKey I M b0 (fyDecode ds pIdx) 0 p ≤ domCoordKey I M b0 (fyDecode ds pIdx) 0 q) ∧
        v₃.regs zK = 2 * I.t ∧ ∀ i : Fin 44, i.val < 18 → v₃.regs i = v.regs i := by
  set Fsub := chanSlabFootprint work d I.t
  set π := fyDecode ds pIdx
  have hπ_perm : π.Perm (List.range ds) := fyDecode_perm ds pIdx
  have hπ_len : π.length = ds := hπ_perm.length_eq.trans List.length_range
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 4) := hfit_addr
  have h1_d2t : 2 * I.t ≤ d * (2 * I.t) := by
    have := Nat.mul_le_mul_right (2 * I.t) (show 1 ≤ d by omega)
    rwa [Nat.one_mul] at this
  refine WP.exists_execWithin ?_
  unfold chanDomSlabPermPrepCode
  wram_call (exec_fyDecodeCode (work := work) (d := d) (ds := ds) (idx := pIdx))
    [hreg.rWork, hreg.rD, hreg.rOne, hds_le, hfit_fact.of_le (le_of_lt hlt_p)]
    with v₁ ⟨hv1_mod, hv1_π, hv1_r⟩
  have hv1_r18 : ∀ i : Fin 44, i.val < 18 → v₁.regs i = v.regs i := fun i hi =>
    hv1_r i (by omega) (fun e => absurd (e ▸ hi) (by decide))
  wram_exec * [hreg.rD, hreg.rT, hreg.rWork]
  wram_call (exec_fillRangeLoop (base := chanTmpPtsBase work d I.t) (N := 2 * I.t) (by decide))
    [hreg.rOne, show work + (d + d) + (I.t + I.t) + (I.t + I.t) = chanTmpPtsBase work d I.t by
        wram_omega,
      show Fits w (chanTmpPtsBase work d I.t + 2 * I.t) from hfit_flat.of_le (by wram_omega)]
    with v₂' ⟨hmod2', hhold2', hr2'⟩
  wram_exec *
  have hv2_mod_F : Modifies Fsub ufMem v₂'.mem :=
    (hv_mod.trans_self (hv1_mod.of_block_subset (by omega) (by omega))).trans_self
      (hmod2'.of_block_subset (by wram_omega) (by wram_omega))
  have hv2_π : Block.HoldsList work π v₂'.mem :=
    hv1_π.keep (fun a ha => Modifies.block_iff.mp hmod2' a
      (by simp only [Set.mem_Ico] at ha; wram_omega)) Set.Subset.rfl
  have hv2_r18 (i : Fin 44) (hi : i.val < 18) : (v₂'.set zCoord 0).regs i = v.regs i := by
    have hne (q : Fin 44) (hq : 18 ≤ q.val := by decide) : i ≠ q :=
      fun e => absurd (e ▸ hi) (by omega)
    simp only [Data.set_regs, Function.update_of_ne (hne zCoord), hr2' i (hne zI) (hne zS3),
      Function.update_of_ne (hne zS0), Function.update_of_ne (hne zS1),
      Function.update_of_ne (hne zK), Function.update_of_ne (hne zS2), hv1_r18 i hi]
  wram_call (exec_buildCoordKeysAndSortCode (I := I) (M := M) (b0 := b0) (ds := ds) (c := 0)
      (sz := 2 * I.t))
    [hmat_of_mod hv2_mod_F, hv2_π, hπ_perm, hb0_ds, hds_le, List.length_range, hhold2', hdisj,
      hreg.rT, hreg.rAB, hreg.rBC, hreg.rM, hreg.rTwoM, hreg.rWork, hreg.rD, hvB0, hreg.rZero,
      hreg.rOne, hreg.rTwo, hfit_val, fun p hp => List.mem_range.mp hp]
    with v₃ ⟨pts0, hv3_mod, hv3_hold, hv3_perm, hv3_pw, hv3_r⟩
  exact ⟨by omega, pts0,
    hv2_mod_F.trans_self (hv3_mod.of_union_block_subset (by wram_omega) (by wram_omega)
      (by wram_omega) (by wram_omega)),
    hv2_π.keep (fun a ha => hv3_mod a (by
      simp only [Finset.mem_union, Block.mem_footprint, Block.Owns, Set.mem_Ico, not_or] at ha ⊢
      wram_omega)) Set.Subset.rfl,
    by simpa only [Nat.zero_mul, Nat.add_zero] using hv3_hold, hv3_perm, hv3_pw,
    by wram_simp [hv3_r zK (by decide), hr2' zK (by decide) (by decide)]; omega,
    fun i hi => (hv3_r i (by omega)).trans (hv2_r18 i hi)⟩

private theorem exec_chanDomSlabPermStep {w bAB bBC bAC M work d b0 ds pIdx : ℕ}
    {I : ZeroTriangleInstance} {ufMem : ℕ → ℕ} (v : Data 44)
    (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t) (hlt_p : pIdx < ds.factorial)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work d I.t) ufMem m → MatrixMem I bAB bBC bAC M m)
    (hv_mod : Modifies (chanSlabFootprint work d I.t) ufMem v.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d v)
    (hvB0 : v.regs zB0 = b0) (hvDs : v.regs zDs = ds) (hvFact : v.regs zFact = ds.factorial)
    (hvPIdx : v.regs zPIdx = pIdx) (hvMC : v.regs zMCoord = ds - 1) (hvans : v.regs zAns ≤ 1)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4)) (hfit_fact : Fits w ds.factorial)
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    ∃ v', ExecWithin w chanDomSlabPermStepCode v v'
        (chanPermStepBound I.t ds - 2 +
          chanDomBSearchCoeff ds *
            (domFramePairs I b0 ds (fyDecode ds pIdx) (List.range (2 * I.t))).card) ∧
      Modifies (chanSlabFootprint work d I.t) ufMem v'.mem ∧
      v'.regs zAns ≤ 1 ∧ v'.regs zPIdx = pIdx + 1 ∧
      (v'.regs zAns = 1 ↔ v.regs zAns = 1 ∨
        ∃ p ∈ domFramePairs I b0 ds (fyDecode ds pIdx) (List.range (2 * I.t)),
          SlabHasHit I b0 ds p.1 p.2) ∧
      ∀ i : Fin 44, i.val < 18 → i ≠ zAns → i ≠ zPIdx → v'.regs i = v.regs i := by
  set Fsub := chanSlabFootprint work d I.t
  set π := fyDecode ds pIdx
  have hπ_perm : π.Perm (List.range ds) := fyDecode_perm ds pIdx
  have hπ_len : π.length = ds := hπ_perm.length_eq.trans List.length_range
  have h3dt_ge3 : 3 ≤ 3 * d * I.t := by
    have : 1 ≤ d * I.t := Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_assoc]; omega
  have h1_d2t : 2 * I.t ≤ d * (2 * I.t) := by
    have := Nat.mul_le_mul_right (2 * I.t) (show 1 ≤ d by omega)
    rwa [Nat.one_mul] at this
  refine WP.exists_execWithin ?_
  unfold chanDomSlabPermStepCode
  wram_call (exec_chanDomSlabPermPrep v hds_ge2 hds_le hb0_ds hlt_p hmat_of_mod hv_mod hreg
      hvB0 hvDs hvPIdx hdisj hfit_val hfit_fact hfit_addr)
    with v₃ ⟨pts0, hv3_mod_F, hv3_π, hv3_hold, hv3_perm, hv3_pw, hv3_K, hv3_r⟩
  have hpts0_len : pts0.length = 2 * I.t := hv3_perm.length_eq.trans List.length_range
  wram_exec *
  wram_call (exec_domDfsPushCode (rc := zZero) (rl := zZero) (rr := zK) (sp := 0))
    [hreg.rT, hreg.rWork, hreg.rD, hreg.rOne, hreg.rZero, hv3_K]
    with v₄ ⟨hv4_mod, hsm0, hsm1, hsm2, hv4_sp, hv4_r⟩
  have hv4_r18 (i : Fin 44) (hi : i.val < 18) : v₄.regs i = v.regs i := by
    rw [hv4_r i (by omega) (fun e => absurd (e ▸ hi) (by decide)), Data.set_regs,
      Function.update_of_ne (fun e => absurd (e ▸ hi) (by decide)), hv3_r i hi]
  have hv4_mod_F : Modifies Fsub ufMem v₄.mem :=
    hv3_mod_F.trans_self (hv4_mod.of_block_subset (by wram_omega) (by wram_omega))
  have hv4_π : Block.HoldsList work π v₄.mem :=
    hv3_π.keep (fun a ha => Modifies.block_iff.mp hv4_mod a
      (by simp only [Set.mem_Ico] at ha; wram_omega)) Set.Subset.rfl
  have hv4_pts0 : Block.HoldsList (chanLevelBase work d I.t) pts0 v₄.mem :=
    hv3_hold.keep (fun a ha => Modifies.block_iff.mp hv4_mod a
      (by simp only [Set.mem_Ico] at ha; wram_omega)) Set.Subset.rfl
  have hv4_ctx : ChanDomCtx I bAB bBC bAC M work d b0 ds π v₄ := by
    refine ⟨hmat_of_mod hv4_mod_F, hv4_π, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, by rw [hv4_r18 zAns (by decide)]; exact hvans⟩ <;> regs_frame
  wram_call (exec_domDfsLoopCode (I := I) (bAB := bAB) (bBC := bBC) (bAC := bAC) (M := M)
      (work := work) (d := d) (b0 := b0) (ds := ds) (π := π) (pts0 := pts0))
    [hv4_ctx, hπ_perm, hb0_ds, hds_le, hds_ge2, hv4_pts0, hv3_perm, hv3_pw, by simpa using hv4_sp,
      by simpa using hsm0, by simpa using hsm1, by simpa using hsm2, hdisj, hfit_val, hfit_addr]
    with v₅ ⟨hv5_ctx, hv5_mod, hv5_ans, hv5_r⟩
  have hv5_pidx : v₅.regs zPIdx = pIdx :=
    (hv5_r zPIdx (by decide) (by decide)).trans ((hv4_r18 zPIdx (by decide)).trans hvPIdx)
  wram_exec * [hv5_ctx.rOne, hv5_pidx, show Fits w (pIdx + 1) from hfit_fact.of_le (by omega)]
  dsimp only [chanDfsFootprint] at hv5_mod
  refine ⟨by dsimp only [chanPermStepBound, chanDomRecCoeff]; omega,
    hv4_mod_F.trans_self (hv5_mod.of_block_subset (by wram_omega) (by wram_omega)),
    by wram_simp [hv5_ctx.ans_le], by wram_simp, by wram_simp [hv5_ans, hv4_r18 zAns (by decide)],
    fun i hi hneA hneP => by
      rw [Data.set_regs, Function.update_of_ne hneP, hv5_r i hi hneA, hv4_r18 i hi]⟩

private structure PermLoopInv (I : ZeroTriangleInstance) (work d b0 ds initAns : ℕ)
    (uf : Data 44) (pIdx : ℕ) (v : Data 44) : Prop where
  le : pIdx ≤ ds.factorial
  mod : Modifies (chanSlabFootprint work d I.t) uf.mem v.mem
  regs : ∀ i : Fin 44, i.val < 18 → i ≠ zAns → i ≠ zPIdx → v.regs i = uf.regs i
  rPIdx : v.regs zPIdx = pIdx
  ansLe : v.regs zAns ≤ 1
  ansIff : v.regs zAns = 1 ↔ initAns = 1 ∨
    ∃ j < pIdx, ∃ p ∈ domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t)),
      SlabHasHit I b0 ds p.1 p.2

private theorem exec_chanDomSlabPermLoop {w bAB bBC bAC M work d b0 ds initAns : ℕ}
    {I : ZeroTriangleInstance} (uf : Data 44)
    (hds_ge2 : 2 ≤ ds) (hds_le : ds ≤ d) (hb0_ds : b0 + ds ≤ I.t)
    (hfact_le : ds.factorial ≤ I.t + 2)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work d I.t) uf.mem m → MatrixMem I bAB bBC bAC M m)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work d uf)
    (hB0 : uf.regs zB0 = b0) (hDs : uf.regs zDs = ds) (hFact : uf.regs zFact = ds.factorial)
    (hPIdx : uf.regs zPIdx = 0) (hMC : uf.regs zMCoord = ds - 1)
    (hans : uf.regs zAns ≤ 1) (hans_eq : uf.regs zAns = initAns)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work d I.t + 3 * d * I.t + I.t * I.t + 2 * I.t + 4)) :
    ∃ u₁, ExecWithin w chanDomSlabPermLoopCode uf u₁
        (ds.factorial * chanPermStepBound I.t ds +
          chanDomBSearchCoeff ds * (I.t * I.t) + 2) ∧
      Modifies (chanSlabFootprint work d I.t) uf.mem u₁.mem ∧ u₁.regs zAns ≤ 1 ∧
      (u₁.regs zAns = 1 ↔ initAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧ I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 15 → i ≠ zAns → u₁.regs i = uf.regs i := by
  let μperm (pIdx : ℕ) : ℕ :=
    ∑ j ∈ Finset.Ico pIdx ds.factorial,
      (chanPermStepBound I.t ds + chanDomBSearchCoeff ds *
        (domFramePairs I b0 ds (fyDecode ds j) (List.range (2 * I.t))).card)
  let Pperm := PermLoopInv I work d b0 ds initAns uf
  obtain ⟨u₁, hu1_loop, ⟨pEnd, hu1_inv⟩, hstop_p⟩ :=
    loop_pot_state_spec (cond := Cond.lt zPIdx zFact) (body := chanDomSlabPermStepCode) Pperm μperm
      (fun pIdx v hv hlt_p => by
      have hvr := hv.regs
      have hv_fact : v.regs zFact = ds.factorial := by regs_frame
      simp only [Cond.holds_lt, hv.rPIdx, hv_fact] at hlt_p
      obtain ⟨v', hv'_ex, hv'_mod, hv'_ans, hv'_pidx, hv'_iff, hv'_r⟩ :=
        exec_chanDomSlabPermStep v hds_ge2 hds_le hb0_ds hlt_p hmat_of_mod hv.mod
          (by regs_frame) (by regs_frame) (by regs_frame) hv_fact hv.rPIdx (by regs_frame)
          hv.ansLe hdisj hfit_val (by dsimp only [chanStackBase] at hfit_addr; fits) hfit_addr
      refine ⟨pIdx + 1, v', _, hv'_ex, ⟨by omega, hv'_mod, fun i hi hA hP =>
        (hv'_r i hi hA hP).trans (hvr i hi hA hP), hv'_pidx, hv'_ans, ?_⟩, ?_⟩
      · rw [hv'_iff, hv.ansIff, or_assoc]
        refine or_congr_right ?_
        simp only [Nat.lt_succ_iff, le_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
      · dsimp only [μperm]
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt_p _]
        dsimp only [chanPermStepBound]
        omega)
      ⟨Nat.zero_le _, Modifies.refl _ _, fun _ _ _ _ => rfl, hPIdx, hans, by simp [hans_eq]⟩
  have hpEnd_eq : pEnd = ds.factorial := by
    have hu1r := hu1_inv.regs
    have hle := hu1_inv.le
    simp only [Cond.holds_lt, hu1_inv.rPIdx, show u₁.regs zFact = ds.factorial by regs_frame,
      not_lt] at hstop_p
    omega
  have hsum_eq : μperm 0 =
      ds.factorial * chanPermStepBound I.t ds + chanDomBSearchCoeff ds * (I.t * I.t) := by
    dsimp only [μperm]
    rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.mul_sum, sum_card_domFramePairs_fyDecode]
  rw [hsum_eq] at hu1_loop
  refine ⟨u₁, hu1_loop, hu1_inv.mod, hu1_inv.ansLe, ?_,
    fun i hi hne => hu1_inv.regs i (by omega) hne (fun e => absurd (e ▸ hi) (by decide))⟩
  rw [hu1_inv.ansIff, hpEnd_eq]
  refine or_congr_right ⟨fun ⟨_, _, ⟨a, c⟩, _, ⟨b, hlo, hhi, hsum⟩⟩ => ⟨a, b, c, hlo, hhi, hsum⟩,
    fun ⟨a, b, c, hlo, hhi, hsum⟩ => ?_⟩
  obtain ⟨j, ⟨hj, hmatch⟩, _⟩ := existsUnique_fyDecode_slabPermMatches ds
    (fun k => if hk : b0 + k < I.t then I.wAB a ⟨b0 + k, hk⟩ + I.wBC ⟨b0 + k, hk⟩ c else 0)
  have := a.isLt
  have := c.isLt
  exact ⟨j, hj, (a, c), by
    simp only [domFramePairs, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_range]
    exact ⟨by omega, by omega, hmatch⟩, ⟨b, hlo, hhi, hsum⟩⟩

private theorem exec_computeFactCode {w ds : ℕ} (u₀ : Data 44) (hds : 2 ≤ ds)
    (hu0_ds : u₀.regs zDs = ds) (hu0_1 : u₀.regs zOne = 1) (hfit_fact : Fits w ds.factorial) :
    ∃ uf, ExecWithin w computeFactCode u₀ uf (4 * ds + 8) ∧
      uf.mem = u₀.mem ∧ uf.regs zFact = ds.factorial ∧ uf.regs zMCoord = ds - 1 ∧
      uf.regs zPIdx = 0 ∧ ∀ i : Fin 44, i.val < 15 → uf.regs i = u₀.regs i := by
  have := Nat.self_le_factorial ds
  have h1 : ∃ uf, ExecWithin w computeFactCode u₀ uf (4 * ds + 8) ∧
      uf.mem = u₀.mem ∧ uf.regs zFact = ds.factorial ∧ uf.regs zMCoord = ds - 1 ∧
      uf.regs zPIdx = 0 := by
    refine WP.exists_execWithin ?_
    unfold computeFactCode
    wram_exec *
    wram_loop_count (fun k v => v.mem = u₀.mem ∧ v.regs zFact = k.factorial)
      limit ds cost 2 [hu0_ds]
    · exact rfl
    · intro k hlt _ _ hk ⟨hm, hf⟩
      have : k.factorial * (k + 1) ≤ ds.factorial := by
        rw [Nat.mul_comm, ← Nat.factorial_succ]
        exact Nat.factorial_le (by omega)
      wram_exec * [hk, hf]
      exact ⟨by wram_simp, by wram_simp [hm], by wram_simp [Nat.factorial_succ, Nat.mul_comm]⟩
    · intro _ _ _ ⟨hm, hf⟩
      wram_exec * [hu0_ds, hu0_1]
      exact ⟨by wram_simp [hm], by wram_simp [hf], by wram_simp, by wram_simp⟩
  obtain ⟨uf, he, hm, hf, hmc, hp⟩ := h1
  refine ⟨uf, he, hm, hf, hmc, hp, fun i hi => he.regs_eq ?_⟩
  simp only [computeFactCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    Fin.ext_iff, zFact, zI, zMCoord, zPIdx]
  omega

/-! ## Single-Slab Dispatch and Verification -/

private theorem exec_chanDomSlabBody {w bAB bBC bAC M work b0 : ℕ}
    {I : ZeroTriangleInstance} {xmem : ℕ → ℕ} (u₀ : Data 44) (hlt_b0 : b0 < I.t)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem m →
      MatrixMem I bAB bBC bAC M m)
    (hu0_mod : Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem u₀.mem)
    (hu0_reg : ChanSlabRegs I.t bAB bBC bAC M work (chanSlabSize I.t) u₀)
    (hu0_B0 : u₀.regs zB0 = b0) (hu0_ds : u₀.regs zDs = min (chanSlabSize I.t) (I.t - b0))
    (hu0_ans : u₀.regs zAns ≤ 1)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work (chanSlabSize I.t) I.t +
      3 * chanSlabSize I.t * I.t + I.t * I.t + 2 * I.t + 12)) :
    ∃ u₁, ExecWithin w (ram[
        if zDs = zOne then [ ⟪chanDomSlab1Code⟫ ] else [
          ⟪computeFactCode⟫; ⟪chanDomSlabPermLoopCode⟫ ] ] : Code .standard 44) u₀ u₁
        (chanSlabStepBound I.t (chanSlabSize I.t) - 10) ∧
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem u₁.mem ∧
      u₁.regs zAns ≤ 1 ∧
      (u₁.regs zAns = 1 ↔ u₀.regs zAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + min (chanSlabSize I.t) (I.t - b0) ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) ∧
      ∀ i : Fin 44, i.val < 15 → i ≠ zAns → u₁.regs i = u₀.regs i := by
  set d := chanSlabSize I.t
  set ds := min d (I.t - b0)
  have hd_pos : 1 ≤ d := chanSlabSize_pos I.t
  have hds_le_d : ds ≤ d := Nat.min_le_left _ _
  have hb0_ds : b0 + ds ≤ I.t := by dsimp only [ds]; omega
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 12) := hfit_addr
  refine WP.exists_execWithin ?_
  wram_exec * [hu0_ds, hu0_reg.rOne]
  · have := hdisj.ab; have := hdisj.bc; have := hdisj.ac
    wram_call (exec_chanDomSlab1Code (b0 := b0))
      [hmat_of_mod hu0_mod, hlt_b0, hu0_reg.rT, hu0_reg.rAB, hu0_reg.rBC, hu0_reg.rAC, hu0_reg.rM,
        hu0_reg.rThreeM, hu0_B0, hu0_reg.rZero, hu0_reg.rOne, hu0_reg.rTwo, hu0_ans, hfit_val]
      with u₁ ⟨hu1_m, hu1_ans, hu1_iff, hu1_r⟩
    have h44 : 44 * I.t * I.t ≤ I.t * I.t * (40 * (Nat.log 2 (chanSlabSize I.t) + 1) + 1600) := by
      nlinarith [Nat.zero_le (Nat.log 2 (chanSlabSize I.t))]
    refine ⟨by dsimp only [chanSlabStepBound, d]; omega, hu1_m.symm ▸ hu0_mod, hu1_ans, ?_,
      fun i hi hne => hu1_r i (by omega) hne (fun e => absurd (e ▸ hi) (by decide))
        (fun e => absurd (e ▸ hi) (by decide))⟩
    rw [hu1_iff]
    refine or_congr_right ⟨fun ⟨a, c, h0⟩ => ⟨a, ⟨b0, hlt_b0⟩, c, le_rfl, by dsimp only; omega, h0⟩,
      fun ⟨a, b, c, hlo, hhi, h0⟩ =>
        ⟨a, c, (show b = ⟨b0, hlt_b0⟩ from Fin.ext (by dsimp only at *; omega)) ▸ h0⟩⟩
  · have hds_ge2 : 2 ≤ ds := by dsimp only [ds]; omega
    have hfact_le : ds.factorial ≤ I.t + 2 := by
      have hwork := chanSlabSize_work_le (t := I.t) (by omega : 2 ≤ d)
      rw [Nat.mul_assoc] at hwork
      exact (Nat.factorial_le hds_le_d).trans
        ((Nat.le_mul_of_pos_right _ (by positivity)).trans hwork)
    wram_call (exec_computeFactCode (ds := ds)) [hds_ge2, hu0_ds, hu0_reg.rOne]
      with uf ⟨huf_m, huf_fact, huf_mc, huf_pidx, huf_r⟩
    have huf_reg : ChanSlabRegs I.t bAB bBC bAC M work d uf := by regs_frame
    have huf_ans : uf.regs zAns ≤ 1 := huf_r zAns (by decide) ▸ hu0_ans
    have huf_mat : ∀ {m : ℕ → ℕ}, Modifies (chanSlabFootprint work d I.t) uf.mem m →
        MatrixMem I bAB bBC bAC M m := fun hm => hmat_of_mod (by mem_frame)
    wram_call (exec_chanDomSlabPermLoop uf hds_ge2 hds_le_d hb0_ds hfact_le huf_mat huf_reg
        (by regs_frame) (by regs_frame) huf_fact huf_pidx huf_mc huf_ans (huf_r zAns (by decide))
        hdisj hfit_val (hfit_addr.of_le (by omega)))
      with u₁ ⟨hu1_mod_uf, hu1_ans, hu1_iff, hu1_r⟩
    have hcost := chanDomSlab_cost_le (t := I.t) (ds := ds) (by omega) hds_ge2 hds_le_d
    exact ⟨by dsimp only [chanDomBSearchCoeff, chanSlabStepBound, d] at hcost ⊢; omega,
      by mem_frame, hu1_ans, hu1_iff, fun i hi hne => (hu1_r i hi hne).trans (huf_r i hi)⟩

/-- Executing `chanDomSlabStepCode` checks all zero-weight triangles with middle vertex
`b ∈ [b0, b0 + min d (t - b0))`, advances `zB0` by `min d (t - b0)`, and finishes within
`chanSlabStepBound I.t (chanSlabSize I.t) - 4` steps. -/
theorem exec_chanDomSlabStep {w bAB bBC bAC M work b0 : ℕ}
    {I : ZeroTriangleInstance} {xmem : ℕ → ℕ} (s : Data 44) (hlt_b0 : b0 < I.t)
    (hmat_of_mod : ∀ {m : ℕ → ℕ},
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem m →
      MatrixMem I bAB bBC bAC M m)
    (hs_mod : Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem s.mem)
    (hreg : ChanSlabRegs I.t bAB bBC bAC M work (chanSlabSize I.t) s)
    (hsB0 : s.regs zB0 = b0) (hsans : s.regs zAns ≤ 1)
    (hdisj : MatrixBasesBefore I.t bAB bBC bAC work)
    (hfit_val : Fits w (8 * M + 4))
    (hfit_addr : Fits w (chanStackBase work (chanSlabSize I.t) I.t +
      3 * chanSlabSize I.t * I.t + I.t * I.t + 2 * I.t + 12)) :
    ∃ y, ExecWithin w chanDomSlabStepCode s y (chanSlabStepBound I.t (chanSlabSize I.t) - 4) ∧
      Modifies (chanSlabFootprint work (chanSlabSize I.t) I.t) xmem y.mem ∧
      ChanSlabRegs I.t bAB bBC bAC M work (chanSlabSize I.t) y ∧
      y.regs zB0 = b0 + min (chanSlabSize I.t) (I.t - b0) ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + min (chanSlabSize I.t) (I.t - b0) ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) := by
  set d := chanSlabSize I.t
  set ds := min d (I.t - b0)
  have hb0_ds : b0 + ds ≤ I.t := by dsimp only [ds]; omega
  have hfit_flat : Fits w (work + 2 * d + 6 * I.t + d * (2 * I.t) + 3 * d * I.t +
      I.t * I.t + 2 * I.t + 12) := hfit_addr
  obtain ⟨u₀, hu0_ex, hu0_m, hu0_ds, hu0_r⟩ : ∃ u₀, ExecWithin w (ram[
        zDs ← zT - zB0;
        if zD < zDs then [ zDs ← zD ] else [ zS0 ← zS0 ] ] : Code .standard 44) s u₀ 4 ∧
      u₀.mem = s.mem ∧ u₀.regs zDs = ds ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zDs → u₀.regs i = s.regs i := by
    wram_exec * [hreg.rT, hsB0, hreg.rD]
    · exact ⟨rfl, by wram_simp [ds, Nat.min_eq_left (le_of_lt hc)], fun i _ hne => by wram_simp⟩
    · exact ⟨rfl, by wram_simp [ds, Nat.min_eq_right (Nat.le_of_not_lt hc)],
        fun i hi hne => by
          have := ne_of_lt_26_le hi (by decide : 26 ≤ zS0.val)
          wram_simp⟩
  have hu0_reg : ChanSlabRegs I.t bAB bBC bAC M work d u₀ := by regs_frame
  have hu0_ans : u₀.regs zAns ≤ 1 := hu0_r zAns (by decide) (by decide) ▸ hsans
  obtain ⟨y, hy_ex, hy_mod, hy_reg, hy_b0, hy_ans, hy_iff⟩ : ∃ y, ExecWithin w (ram[
        if zDs = zOne then [ ⟪chanDomSlab1Code⟫ ] else [
          ⟪computeFactCode⟫; ⟪chanDomSlabPermLoopCode⟫ ];
        zB0 ← zB0 + zDs ] : Code .standard 44) u₀ y (chanSlabStepBound I.t d - 8) ∧
      Modifies (chanSlabFootprint work d I.t) xmem y.mem ∧ ChanSlabRegs I.t bAB bBC bAC M work d y ∧
      y.regs zB0 = b0 + ds ∧ y.regs zAns ≤ 1 ∧
      (y.regs zAns = 1 ↔ s.regs zAns = 1 ∨
        ∃ a b c : Fin I.t, b0 ≤ b.val ∧ b.val < b0 + ds ∧
          I.wAB a b + I.wBC b c + I.wAC a c = 0) := by
    refine WP.exists_execWithin ?_
    wram_call (exec_chanDomSlabBody u₀ hlt_b0 hmat_of_mod (hu0_m.symm ▸ hs_mod) hu0_reg
        (by regs_frame) hu0_ds hu0_ans hdisj hfit_val hfit_addr)
      with u₁ ⟨hu1_mod, hu1_ans, hu1_iff, hu1_r⟩
    wram_exec *
    exact ⟨by dsimp only [chanSlabStepBound, d]; omega, hu1_mod, by regs_frame, by wram_simp,
      by wram_simp [hu1_ans], by wram_simp [hu1_iff, hu0_r zAns (by decide) (by decide), ds, d]⟩
  exact ⟨y, (execWithin_append hu0_ex hy_ex).mono (by dsimp only [chanSlabStepBound, d]; omega),
    hy_mod, hy_reg, hy_b0, hy_ans, hy_iff⟩

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
