/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.WordRAM.PM1MicroTable

import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.DataStructure.RMQ.WordRAM.PM1Preproc
import CslibFrontier.Tactic.NatFarkas

/-!
# `O(1)` Word-RAM `±1` RMQ Query and Canonical `O(m + q)` Batch Program

This module implements the loop-free `O(1)` worst-case Word-RAM `±1` RMQ query routine
(`pm1QueryCode`, at most 64 instructions) and the end-to-end canonical batch `±1` RMQ program
(`pm1RmqCode` / `pm1RmqProgram`) running from `State.init` in `247 * m + 75 * q + 81`
instructions over `Cslib.WordRAM.Basis.standard`.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1QueryCode`: loop-free `O(1)` Word-RAM
  `±1` RMQ query subprogram.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1RmqCode`, `pm1RmqProgram`: canonical
  batch `±1` RMQ Word-RAM program returning decoded answers at `out`.

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1QueryCode_spec`: `O(1)` worst-case
  (`≤ 64` instructions) read-only `±1` RMQ query certificate.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1RmqCode_exec`,
  `pm1RmqProgram_computesListInTime`: end-to-end `O(m + q)` batch `±1` RMQ certificates from
  `State.init`, with `¬ReadsWidth` and `IsRandFree`.

## Implementation notes

* The two non-trivial query phases (`pm1QueryEndsCode` for the left/right partial micro-blocks
  and `pm1QueryMidCode` for the two overlapping macro sparse-table lookups) are specified against
  the named helper functions `pm1QueryEnds` and `pm1QueryMid` rather than inline `let` bindings
  in theorem statements.
* Preservation of persistent registers `0..17` across working-register updates uses
  `PM1Regs.of_eq_lt12` and `simp (discharger := decide) only [regs_set_of_lt18 hr18]`.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Cslib.DataStructure.RMQ Reg

/-! ### `O(1)` Word-RAM `±1` RMQ Query Subprograms -/

/-- Straight-line same-block lookup for `pm1QueryCode`. -/
private def pm1QuerySameCode : Code .standard 28 := ram[
  w7 ← typeBase + w3;
  w7 ← *w7;
  w7 ← w7 * blkSize;
  w7 ← w7 + w4;
  w7 ← w7 * blkSize;
  w7 ← w7 + w6;
  w7 ← microBase + w7;
  w7 ← *w7;
  w8 ← w3 * blkSize;
  w2 ← w8 + w7 ]

/-- Straight-line left/right partial-block lookups for `pm1QueryCode` when `bl < br`. -/
private def pm1QueryEndsCode : Code .standard 28 := ram[
  w7 ← typeBase + w3;
  w7 ← *w7;
  w7 ← w7 * blkSize;
  w7 ← w7 + w4;
  w7 ← w7 * blkSize;
  w8 ← blkSize - one;
  w7 ← w7 + w8;
  w7 ← microBase + w7;
  w7 ← *w7;
  w8 ← w3 * blkSize;
  w2 ← w8 + w7;
  w7 ← typeBase + w5;
  w7 ← *w7;
  w7 ← w7 * blkSq;
  w7 ← w7 + w6;
  w7 ← microBase + w7;
  w7 ← *w7;
  w8 ← w5 * blkSize;
  w4 ← w8 + w7;
  w7 ← padBase + w2;
  w7 ← *w7;
  w8 ← padBase + w4;
  w8 ← *w8;
  if w8 < w7 then [ w2 ← w4 ] else [ w2 ← w2 ] ]

/-- Straight-line macro sparse-table lookup for `pm1QueryCode` when `bl + 1 < br`. -/
private def pm1QueryMidCode : Code .standard 28 := ram[
  w4 ← w5 - w3;
  w6 ← logBase + w4;
  w6 ← *w6;
  w7 ← one <<< w6;
  w6 ← w6 * numBlk;
  w6 ← stBase + w6;
  w8 ← w6 + w3;
  w4 ← *w8;
  w8 ← padBase + w2;
  w8 ← *w8;
  w9 ← padBase + w4;
  w9 ← *w9;
  if w9 < w8 then [ w2 ← w4 ] else [ w2 ← w2 ];
  w8 ← w5 - w7;
  w8 ← w6 + w8;
  w4 ← *w8;
  w8 ← padBase + w2;
  w8 ← *w8;
  w9 ← padBase + w4;
  w9 ← *w9;
  if w9 < w8 then [ w2 ← w4 ] else [ w2 ← w2 ] ]

/-- Loop-free `O(1)` worst-case Farach-Colton–Bender `±1` RMQ query routine: reads `(l, r)` from
`(w0, w1)`, writes `pm1Query D m l r` to `w2`, leaves memory and registers `0..17` untouched. -/
def pm1QueryCode : Code .standard 28 := ram[
  w3 ← w0 / blkSize;
  w4 ← w0 % blkSize;
  w5 ← w1 / blkSize;
  w6 ← w1 % blkSize;
  if w3 = w5 then [
    ⟪pm1QuerySameCode⟫
  ] else [
    ⟪pm1QueryEndsCode⟫;
    w3 ← w3 + one;
    if w3 < w5 then [
      ⟪pm1QueryMidCode⟫
    ] else [
      w2 ← w2
    ]
  ] ]

/-- `pm1QueryCode` never reads physical word width. -/
theorem pm1QueryCode_not_readsWidth : ¬pm1QueryCode.ReadsWidth := by decide

/-- `pm1QueryCode` is deterministic (`rand`-free). -/
theorem pm1QueryCode_isRandFree : pm1QueryCode.IsRandFree := by decide

/-! ### Execution Specifications for `pm1QueryCode` -/

/-- Pure value computed by `pm1QueryEndsCode` on partial boundary blocks `(bl, il)` and
`(br, ir)`. -/
private def pm1QueryEnds (D : ℕ → ℕ) (m bl il br ir : ℕ) : ℕ :=
  let P := padDepth D m
  let b := blockSize m
  let pL := bl * b + microEntry b (blockMask P b (bl * b)) il (b - 1)
  let pR := br * b + microEntry b (blockMask P b (br * b)) 0 ir
  if P pR < P pL then pR else pL

/-- Pure value computed by `pm1QueryMidCode` combining `best0` with two overlapping sparse-table
lookups across blocks `[L, br)`. -/
private def pm1QueryMid (D : ℕ → ℕ) (m L br best0 : ℕ) : ℕ :=
  let P := padDepth D m
  let k := Nat.log 2 (br - L)
  let q1 := macroTable P m k L
  let q2 := macroTable P m k (br - 2 ^ k)
  let best1 := if P q1 < P best0 then q1 else best0
  if P q2 < P best1 then q2 else best1

private theorem pm1QueryEnds_lt_paddedLen {D : ℕ → ℕ} {m bl il br ir : ℕ}
    (hbl : bl < numBlocks m) (hbr : br < numBlocks m)
    (hil : il < blockSize m) (hir : ir < blockSize m) :
    pm1QueryEnds D m bl il br ir < paddedLen m := by
  have hbl_m := block_end_le_paddedLen hbl
  have hbr_m := block_end_le_paddedLen hbr
  have h1 := microEntry_lt (b := blockSize m)
    (mask := blockMask (padDepth D m) (blockSize m) (bl * blockSize m))
    (by nat_farkas : il ≤ blockSize m - 1) (by nat_farkas)
  have h2 := microEntry_lt (b := blockSize m)
    (mask := blockMask (padDepth D m) (blockSize m) (br * blockSize m))
    (Nat.zero_le ir) hir
  unfold pm1QueryEnds
  dsimp only
  split_ifs <;> nat_farkas

private theorem pm1QuerySameCode_spec {w m base bl il ir : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hbl : bl < numBlocks m) (hil : il ≤ ir) (hir : ir < blockSize m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (hmem : PM1IndexMem D m base x.mem) (hreg : PM1Regs m base x.regs)
    (hw3 : x.regs w3 = bl) (hw4 : x.regs w4 = il) (hw6 : x.regs w6 = ir) :
    ∃ y, ExecWithin w pm1QuerySameCode x y 10 ∧
      y.mem = x.mem ∧
      y.regs w2 = bl * blockSize m +
        microEntry (blockSize m) (blockMask (padDepth D m) (blockSize m) (bl * blockSize m))
          il ir ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  set P := padDepth D m
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set mb := base + paddedLen m + (nb + 1) + b
  set tb := mb + nm * (b * b)
  set mk := blockMask P b (bl * b)
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmic_le : nm * (b * b) ≤ m := microTableSize_le hm
  have hmk_lt : mk < nm := blockMask_lt P b (bl * b)
  have hbl_mul : bl * b + b ≤ paddedLen m := block_end_le_paddedLen hbl
  have hrow_lt : mk * b + il < nm * b := by
    have h1 : mk * b + b = (mk + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (mk + 1) * b ≤ nm * b := Nat.mul_le_mul_right b (by nat_farkas)
    nat_farkas
  have hnm_b_le : nm * b ≤ m :=
    le_trans (Nat.mul_le_mul_left nm (Nat.le_mul_self b)) hmic_le
  have hidx_lt : (mk * b + il) * b + ir < nm * (b * b) := microIdx_lt hmk_lt (by nat_farkas) hir
  have htype_bl : x.mem (tb + bl) = mk := hmem.type_eq bl hbl
  have hmic_read : x.mem (mb + ((mk * b + il) * b + ir)) = microEntry b mk il ir := by
    rw [← Nat.add_assoc]
    exact hmem.micro_eq mk hmk_lt il (by nat_farkas) ir hir hil
  have hoff_lt : microEntry b mk il ir < b := microEntry_lt hil hir
  have hrb : x.regs blkSize = b := hreg.hb
  have hrmb : x.regs microBase = mb := hreg.hmicro
  have hrtb : x.regs typeBase = tb := hreg.htype
  wram_exec * (disch := nat_farkas_disch) [pm1QuerySameCode, hrb, hrmb, hrtb, hw3, hw4, hw6,
    htype_bl, hmic_read]
  exact ⟨rfl, by wram_simp, fun reg hr18 => by
    simp (discharger := decide) only [regs_set_of_lt18 hr18]⟩

private theorem pm1QueryEndsCode_spec {w m base bl il br ir : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hbl : bl < numBlocks m) (hbr : br < numBlocks m)
    (hil : il < blockSize m) (hir : ir < blockSize m)
    (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (hmem : PM1IndexMem D m base x.mem) (hreg : PM1Regs m base x.regs)
    (hw3 : x.regs w3 = bl) (hw4 : x.regs w4 = il)
    (hw5 : x.regs w5 = br) (hw6 : x.regs w6 = ir) :
    ∃ y, ExecWithin w pm1QueryEndsCode x y 26 ∧
      y.mem = x.mem ∧
      y.regs w3 = bl ∧ y.regs w5 = br ∧
      y.regs w2 = pm1QueryEnds D m bl il br ir ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  set P := padDepth D m
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set mb := base + paddedLen m + (nb + 1) + b
  set tb := mb + nm * (b * b)
  set m1 := blockMask P b (bl * b)
  set m2 := blockMask P b (br * b)
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmic_le : nm * (b * b) ≤ m := microTableSize_le hm
  have hm1_lt : m1 < nm := blockMask_lt P b (bl * b)
  have hm2_lt : m2 < nm := blockMask_lt P b (br * b)
  have hbl_mul : bl * b + b ≤ paddedLen m := block_end_le_paddedLen hbl
  have hbr_mul : br * b + b ≤ paddedLen m := block_end_le_paddedLen hbr
  have hnm_b_le : nm * b ≤ m :=
    le_trans (Nat.mul_le_mul_left nm (Nat.le_mul_self b)) hmic_le
  have hrow1_lt : m1 * b + il < nm * b := by
    have h1 : m1 * b + b = (m1 + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : (m1 + 1) * b ≤ nm * b := Nat.mul_le_mul_right b (by nat_farkas)
    nat_farkas
  have hidx1_lt : (m1 * b + il) * b + (b - 1) < nm * (b * b) :=
    microIdx_lt hm1_lt hil (by nat_farkas)
  have hm2_eq : (m2 * b + 0) * b + ir = m2 * (b * b) + ir := by rw [Nat.add_zero, Nat.mul_assoc]
  have hidx2_lt : m2 * (b * b) + ir < nm * (b * b) := hm2_eq ▸ microIdx_lt hm2_lt hb_pos hir
  have htype1 : x.mem (tb + bl) = m1 := hmem.type_eq bl hbl
  have htype2 : x.mem (tb + br) = m2 := hmem.type_eq br hbr
  have hmic1 : x.mem (mb + ((m1 * b + il) * b + (b - 1))) = microEntry b m1 il (b - 1) := by
    rw [← Nat.add_assoc]
    exact hmem.micro_eq m1 hm1_lt il hil (b - 1) (by nat_farkas) (by nat_farkas)
  have hmic2 : x.mem (mb + (m2 * (b * b) + ir)) = microEntry b m2 0 ir := by
    rw [← hm2_eq, ← Nat.add_assoc]
    exact hmem.micro_eq m2 hm2_lt 0 hb_pos ir hir (Nat.zero_le ir)
  set pL := bl * b + microEntry b m1 il (b - 1)
  set pR := br * b + microEntry b m2 0 ir
  have hpL_lt : pL < paddedLen m := by
    have := microEntry_lt (b := b) (mask := m1) (by nat_farkas : il ≤ b - 1) (by nat_farkas)
    nat_farkas
  have hpR_lt : pR < paddedLen m := by
    have := microEntry_lt (b := b) (mask := m2) (Nat.zero_le ir) hir
    nat_farkas
  have hpad1 : x.mem (base + pL) = P pL := hmem.pad_eq pL hpL_lt
  have hpad2 : x.mem (base + pR) = P pR := hmem.pad_eq pR hpR_lt
  have hrb : x.regs blkSize = b := hreg.hb
  have hrbsq : x.regs blkSq = b * b := hreg.hbSq
  have hrmb : x.regs microBase = mb := hreg.hmicro
  have hrtb : x.regs typeBase = tb := hreg.htype
  wram_exec * (disch := nat_farkas_disch) [pm1QueryEndsCode, hreg.h1, hrb, hrbsq, hreg.hpad, hrmb,
    hrtb, hw3, hw4, hw5, hw6, htype1, htype2, hmic1, hmic2, hpad1, hpad2]
  all_goals
    refine ⟨rfl, by wram_simp [hw3], by wram_simp [hw5], ?_,
      fun reg hr18 => by simp (discharger := decide) only [regs_set_of_lt18 hr18]⟩
    wram_simp
    rw [hpad1, hpad2] at hc
    dsimp only [pL, pR, m1, m2, P, b] at hc ⊢
    simp only [pm1QueryEnds, hc, ↓reduceIte]

private theorem pm1QueryMidCode_spec {w m base L br best0 : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hL : L < br) (hbr : br < numBlocks m)
    (hb0 : best0 < paddedLen m) (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (hmem : PM1IndexMem D m base x.mem) (hreg : PM1Regs m base x.regs)
    (hw2 : x.regs w2 = best0) (hw3 : x.regs w3 = L) (hw5 : x.regs w5 = br) :
    ∃ y, ExecWithin w pm1QueryMidCode x y 26 ∧
      y.mem = x.mem ∧
      y.regs w2 = pm1QueryMid D m L br best0 ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  set P := padDepth D m
  set b := blockSize m
  set nb := numBlocks m
  set sb := pm1StBase base m
  set len := br - L
  set k := Nat.log 2 len
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hst_le : (maxLog m + 1) * nb ≤ 4 * m := sparseTableSize_le hm
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hsb_end : sb + (maxLog m + 1) * nb = base + pm1IndexSpace m := pm1StBase_add_table_eq base m
  have hlen_pos : 1 ≤ len := by nat_farkas
  have hlen_le_nb : len ≤ nb := by nat_farkas
  have hk_le_ml : k ≤ maxLog m := Nat.log_mono_right hlen_le_nb
  have hpow_le : 2 ^ k ≤ len := Nat.pow_log_le_self 2 (by nat_farkas)
  have hknb_le : k * nb + nb ≤ (maxLog m + 1) * nb := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right nb (by nat_farkas)
  set q1 := macroTable P m k L
  set q2 := macroTable P m k (br - 2 ^ k)
  set best1 := if P q1 < P best0 then q1 else best0
  have hq1_lt : q1 < paddedLen m := macroTable_lt_paddedLen hm hpm1 (by nat_farkas)
  have hq2_lt : q2 < paddedLen m := macroTable_lt_paddedLen hm hpm1 (by nat_farkas)
  have hb1_lt : best1 < paddedLen m := by
    dsimp only [best1]
    split_ifs
    · exact hq1_lt
    · exact hb0
  have hlog_read : x.mem (base + paddedLen m + (br - L)) = k := hmem.log_eq len hlen_le_nb
  have hshl_k : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  have hst1 : x.mem (sb + k * nb + L) = q1 := hmem.st_eq k hk_le_ml L (by nat_farkas)
  have hst2 : x.mem (sb + k * nb + (br - 2 ^ k)) = q2 :=
    hmem.st_eq k hk_le_ml (br - 2 ^ k) (by nat_farkas)
  have hpad0 : x.mem (base + best0) = P best0 := hmem.pad_eq best0 hb0
  have hpad1 : x.mem (base + q1) = P q1 := hmem.pad_eq q1 hq1_lt
  have hpad2 : x.mem (base + q2) = P q2 := hmem.pad_eq q2 hq2_lt
  have hrnb : x.regs numBlk = nb := hreg.hnb
  have hrst : x.regs stBase = sb := hreg.hst
  wram_exec * -split (disch := nat_farkas_disch) [pm1QueryMidCode, hreg.h1, hrnb, hreg.hpad,
    hreg.hlog, hrst, hw2, hw3, hw5, hlog_read, hshl_k, hst1, hpad0, hpad1]
  refine WP.cut (fun z1 T1 => T1 ≤ 3 ∧ z1.mem = x.mem ∧ z1.regs padBase = base ∧
      z1.regs w2 = best1 ∧ z1.regs w5 = br ∧ z1.regs w6 = sb + k * nb ∧ z1.regs w7 = 2 ^ k ∧
      ∀ reg : Fin 28, reg.val < 18 → z1.regs reg = x.regs reg) ?_ ?_
  · wram_exec * (disch := nat_farkas_disch) [hreg.hpad, hw5]
    all_goals
      refine ⟨rfl, by wram_simp [hreg.hpad], ?_, by wram_simp [hw5],
        by wram_simp, by wram_simp,
        fun reg hr18 => by simp (discharger := decide) only [regs_set_of_lt18 hr18]⟩
      wram_simp [best1, hc]
  · intro z1 T1 ⟨hT1, hz1m, hz1pad, hz1w2, hz1w5, hz1w6, hz1w7, hz1f⟩
    have hst2' : z1.mem (sb + k * nb + (br - 2 ^ k)) = q2 := hz1m ▸ hst2
    have hpadb1' : z1.mem (base + best1) = P best1 := hz1m ▸ hmem.pad_eq best1 hb1_lt
    have hpad2' : z1.mem (base + q2) = P q2 := hz1m ▸ hpad2
    wram_exec * (disch := nat_farkas_disch) [hz1pad, hz1w2, hz1w5, hz1w6, hz1w7, hst2', hpadb1',
      hpad2']
    all_goals
      refine ⟨hz1m, ?_, fun reg hr18 => (by
        simp (discharger := decide) only [regs_set_of_lt18 hr18] : _ = _).trans (hz1f reg hr18)⟩
      wram_simp
      dsimp only [P, k, len, q1, q2, best1] at hc ⊢
      simp only [pm1QueryMid, hc, ↓reduceIte]

/-- **`O(1)` worst-case Word-RAM `±1` RMQ query theorem:** given a preprocessed `PM1IndexMem` and
`PM1Regs` for `D` of length `m ≥ 1`, `pm1QueryCode` answers any valid query `(l, r)` (`l ≤ r < m`)
in at most **64 instructions** (independent of `m`!), leaving `pm1Query D m l r` in `w2`, memory
unchanged, and all metadata registers `0..17` unchanged. -/
theorem pm1QueryCode_spec {w m base l r : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hlr : l ≤ r) (hr : r < m)
    (hfit : Fits w (base + 10 * m + 2))
    {x : Data 28} (hmem : PM1IndexMem D m base x.mem) (hreg : PM1Regs m base x.regs)
    (hl : x.regs w0 = l) (hr_reg : x.regs w1 = r) :
    ∃ y, ExecWithin w pm1QueryCode x y 64 ∧
      y.mem = x.mem ∧
      y.regs w2 = pm1Query D m l r ∧
      (∀ reg : Fin 28, reg.val < 18 → y.regs reg = x.regs reg) := by
  set b := blockSize m
  set nb := numBlocks m
  set bl := l / b
  set il := l % b
  set br := r / b
  set ir := r % b
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hmp_ge : m ≤ paddedLen m := le_paddedLen hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hil : il < b := Nat.mod_lt l hb_pos
  have hir : ir < b := Nat.mod_lt r hb_pos
  have hbl_le_br : bl ≤ br := Nat.div_le_div_right hlr
  have hbr_lt : br < nb := by
    have : r < nb * b := lt_of_lt_of_le hr hmp_ge
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hbl_lt : bl < nb := lt_of_le_of_lt hbl_le_br hbr_lt
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hrb : x.regs blkSize = b := hreg.hb
  have hreg' : PM1Regs m base ((((x.set w3 bl).set w4 il).set w5 br).set w6 ir).regs :=
    hreg.of_eq_lt12 fun reg hr12 => by
      have hr18 : reg.val < 18 := by nat_farkas
      simp (discharger := decide) only [regs_set_of_lt18 hr18]
  wram_exec * (disch := nat_farkas_disch) [pm1QueryCode, hrb, hl, hr_reg]
  · have hsame : bl = br := hc
    have hil_le_ir : il ≤ ir := by
      have h1 : bl * b + il = l := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod l b
      have h2 : br * b + ir = r := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod r b
      rw [hsame] at h1
      nat_farkas
    refine WP.of_spec (pm1QuerySameCode_spec hm hbl_lt hil_le_ir hir hfit hmem hreg'
      (by wram_simp [bl]) (by wram_simp [il]) (by wram_simp [ir])) ?_
    rintro y ⟨hym, hyw2, hyf⟩
    refine ⟨by nat_farkas, hym, ?_, fun reg hr18 => (hyf reg hr18).trans (by
      simp (discharger := decide) only [regs_set_of_lt18 hr18])⟩
    rw [hyw2]
    unfold pm1Query
    dsimp only
    dsimp only [bl, br, b] at hsame
    simp only [hsame, ↓reduceIte]
    dsimp only [bl, il, ir, b]
    rw [hsame]
  · have hdiff : bl ≠ br := hc
    refine WP.of_spec (pm1QueryEndsCode_spec hm hbl_lt hbr_lt hil hir hfit hmem hreg'
      (by wram_simp [bl]) (by wram_simp [il]) (by wram_simp [br]) (by wram_simp [ir])) ?_
    rintro z ⟨hzm, hzw3, hzw5, hzw2, hzf⟩
    have hz1 : z.regs one = 1 := (hzf one (by decide)).trans (by wram_simp [hreg.h1])
    wram_exec * (disch := nat_farkas_disch) [hz1, hzw3, hzw5]
    · have hb0_lt : pm1QueryEnds D m bl il br ir < paddedLen m :=
        pm1QueryEnds_lt_paddedLen hbl_lt hbr_lt hil hir
      have hzreg : PM1Regs m base (z.set w3 (bl + 1)).regs :=
        hreg.of_eq_lt12 fun reg hr12 => by
          have hr18 : reg.val < 18 := by nat_farkas
          rw [regs_set_of_lt18 hr18 (by decide), hzf reg hr18]
          simp (discharger := decide) only [regs_set_of_lt18 hr18]
      have hmid : bl + 1 < br := by assumption
      refine WP.of_spec (pm1QueryMidCode_spec hm hpm1 hmid hbr_lt hb0_lt hfit
        (by
          rw [Data.set_mem, hzm]
          exact hmem)
        hzreg (by wram_simp [hzw2]) (by wram_simp) (by wram_simp [hzw5])) ?_
      rintro y ⟨hym, hyw2, hyf⟩
      refine ⟨by nat_farkas, hym.trans hzm, ?_, fun reg hr18 =>
        (hyf reg hr18).trans (by
          rw [regs_set_of_lt18 hr18 (by decide), hzf reg hr18]
          simp (discharger := decide) only [regs_set_of_lt18 hr18])⟩
      rw [hyw2]
      unfold pm1Query pm1QueryMid pm1QueryEnds
      dsimp only
      dsimp only [bl, br, b] at hdiff hmid
      simp only [hdiff, hmid, ↓reduceIte]
      rfl
    · have hnmid : ¬(bl + 1 < br) := by assumption
      refine ⟨hzm, ?_, fun reg hr18 => by
          rw [regs_set_of_lt18 hr18 (by decide), regs_set_of_lt18 hr18 (by decide), hzf reg hr18]
          simp (discharger := decide) only [regs_set_of_lt18 hr18]⟩
      wram_simp [hzw2]
      unfold pm1Query pm1QueryEnds
      dsimp only
      dsimp only [bl, br, b] at hdiff hnmid
      simp only [hdiff, hnmid, ↓reduceIte]
      rfl

/-! ### Canonical Batch `±1` RMQ Program (`O(m + q)` time from `State.init`) -/

/-- Batch `±1` RMQ structured Word-RAM program: reads `encodePM1Input inp` from `Data.init`,
runs `pm1PreprocCode` in `O(m)` time, answers all `q` queries in `O(1)` time each via
`pm1QueryCode`, and writes the length-prefixed answer list at `out`. -/
def pm1RmqCode : Code .standard 28 :=
  .seq (ram[
    zero ← #0;
    one ← #1;
    two ← #2;
    mLen ← *one;
    qCount ← *two;
    w0 ← #3;
    qBase ← w0 + mLen;
    w1 ← two * qCount;
    w1 ← qBase + w1 ]) <|
  .seq pm1PreprocCode <|
  .seq (ram[
    out ← w2;
    *out ← qCount;
    nVerts ← zero ]) <|
  .loop (.lt nVerts qCount) (ram[
    w3 ← two * nVerts;
    w3 ← qBase + w3;
    w0 ← *w3;
    w3 ← w3 + one;
    w1 ← *w3;
    ⟪pm1QueryCode⟫;
    w3 ← out + one;
    w3 ← w3 + nVerts;
    *w3 ← w2;
    nVerts ← nVerts + one ])

/-- Canonical flat Word-RAM program for batch `±1` RMQ returning the answer list at `out`. -/
def pm1RmqProgram : Program .standard 28 := pm1RmqCode.program out

/-- `pm1RmqCode` never reads physical word width. -/
theorem pm1RmqCode_not_readsWidth : ¬pm1RmqCode.ReadsWidth := by
  simp only [pm1RmqCode, Code.ReadsWidth, pm1PreprocCode_not_readsWidth,
    pm1QueryCode_not_readsWidth]
  decide

/-- `pm1RmqCode` is deterministic (`rand`-free). -/
theorem pm1RmqCode_isRandFree : pm1RmqCode.IsRandFree := by
  simp only [pm1RmqCode, Code.IsRandFree, pm1PreprocCode_isRandFree, pm1QueryCode_isRandFree]
  decide

/-- `pm1RmqProgram` never reads physical word width. -/
theorem pm1RmqProgram_not_readsWidth : ¬pm1RmqProgram.ReadsWidth :=
  Code.not_readsWidth_program pm1RmqCode_not_readsWidth out

/-- `pm1RmqProgram` is deterministic (`rand`-free). -/
theorem pm1RmqProgram_isRandFree : pm1RmqProgram.IsRandFree :=
  Code.isRandFree_program.mpr pm1RmqCode_isRandFree

/-- Helper: memory readback for `Data.init (encodePM1Input inp)`. -/
private theorem init_pm1_mem (inp : PM1RMQInput) :
    (Data.init (encodePM1Input inp) : Data 28).mem 1 = inp.len ∧
    (Data.init (encodePM1Input inp) : Data 28).mem 2 = inp.queries.length ∧
    (∀ i < inp.len, (Data.init (encodePM1Input inp) : Data 28).mem (3 + i) = inp.depthFn i) ∧
    (∀ j (hj : j < inp.queries.length),
      (Data.init (encodePM1Input inp) : Data 28).mem (3 + inp.len + 2 * j) = inp.queries[j].1 ∧
      (Data.init (encodePM1Input inp) : Data 28).mem (3 + inp.len + 2 * j + 1) =
        inp.queries[j].2) := by
  have henc1 : encodePM1Input inp = [inp.len, inp.queries.length] ++
      (List.ofFn inp.depth ++ inp.queries.flatMap fun p => [p.1, p.2]) := by
    simp [encodePM1Input]
  have henc2 : encodePM1Input inp = ([inp.len, inp.queries.length] ++ List.ofFn inp.depth) ++
      inp.queries.flatMap fun p => [p.1, p.2] := by
    simp [encodePM1Input]
  refine ⟨rfl, rfl, fun i hi => ?_, fun j hj => ?_⟩
  · have h := Data.init_mem_slice (r := 28) (encodePM1Input inp) [inp.len, inp.queries.length]
      (List.ofFn inp.depth) (inp.queries.flatMap fun p => [p.1, p.2]) henc1
      (by simpa using hi) rfl
    simpa [PM1RMQInput.depthFn, hi] using h
  · have h := Data.init_mem_flatMap_pair (r := 28)
      ([inp.len, inp.queries.length] ++ List.ofFn inp.depth) inp.queries Prod.fst Prod.snd hj
    simpa only [← henc2, List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
      show 2 + inp.len + 1 = 3 + inp.len by nat_farkas] using h

/-- **Structured batch `±1` RMQ execution certificate:** runs in `247 * m + 75 * q + 80`
Word-RAM instructions (`O(m + q)`), writing `pm1BatchAnswers inp` at `y.regs out`. -/
theorem pm1RmqCode_exec {w : ℕ} (inp : PM1RMQInput)
    (hw : Fits w (11 * inp.len + 3 * inp.queries.length + 10))
    (hDfit : Fits w (inp.depthFn (inp.len - 1) + blockSize inp.len)) :
    ∃ y, ExecWithin w pm1RmqCode (Data.init (encodePM1Input inp)) y
        (247 * inp.len + 75 * inp.queries.length + 80) ∧
      outputList y.mem (y.regs out) = pm1BatchAnswers inp ∧
      Fits w (y.regs out + (pm1BatchAnswers inp).length) := by
  set m := inp.len
  set q := inp.queries.length
  set workBase := 3 + m + 2 * q
  have hm : 1 ≤ m := inp.len_pos
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hfit_pre : Fits w (workBase + 10 * m + 2) := by nat_farkas
  obtain ⟨hm1, hq2, hmemD, hmemQ⟩ := init_pm1_mem inp
  wram_exec * (disch := nat_farkas_disch) [pm1RmqCode, hm1, hq2]
  wram_call (pm1PreprocCode_spec (D := inp.depthFn) (depthBase := 3) (base := workBase)
    hm inp.isPM1_depthFn (by nat_farkas) hfit_pre hDfit hmemD
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp [m]) (by wram_simp)
    (by wram_simp [workBase, m, q])) with y1 ⟨hpm1_mem, hpm1_reg, hy1_w2, hy1_hi, hy1_out⟩
  have hy1_qb : y1.regs qBase = 3 + m :=
    (hy1_hi qBase (by decide) (by decide)).trans (by wram_simp [m])
  have hy1_qc : y1.regs qCount = q :=
    (hy1_hi qCount (by decide) (by decide)).trans (by wram_simp [q])
  set outBase := workBase + pm1IndexSpace m
  wram_exec * (disch := nat_farkas_disch) [hpm1_reg.h0, hy1_w2, hy1_qc]
  wram_loop_count
    (fun j z => j ≤ q ∧ z.mem outBase = q ∧
      (∀ i (hi : i < q), i < j → z.mem (outBase + 1 + i) =
        pm1Query inp.depthFn m inp.queries[i].1 inp.queries[i].2) ∧
      (∀ a, a < outBase → z.mem a = y1.mem a))
    limit q cost 73 [hy1_qc, Nat.zero_le]
  · intro a ha
    wram_simp (disch := nat_farkas_disch)
  · intro j hj_lt vr mem hj ⟨hj_le, hzlen, hzans, hzlow⟩
    have hqv := inp.queries_valid inp.queries[j] (List.getElem_mem hj_lt)
    have hql : mem (3 + m + 2 * j) = inp.queries[j].1 := by
      rw [hzlow _ (by nat_farkas), hy1_out _ (by nat_farkas)]
      exact (hmemQ j hj_lt).1
    have hqr : mem (3 + m + 2 * j + 1) = inp.queries[j].2 := by
      rw [hzlow _ (by nat_farkas), hy1_out _ (by nat_farkas)]
      exact (hmemQ j hj_lt).2
    wram_exec * (disch := nat_farkas_disch) [hpm1_reg.h1, hpm1_reg.h2, hy1_qb, hj, hql, hqr]
    refine WP.of_spec (pm1QueryCode_spec hm inp.isPM1_depthFn hqv.1 hqv.2 hfit_pre
      (by simpa only [Data.set_mem, Data.havoc_mem] using hpm1_mem.of_eq_lt hzlow)
      (hpm1_reg.of_eq_lt12 fun reg hr12 => by
        have hr18 : reg.val < 18 := by nat_farkas
        simp (discharger := decide) only [regs_set_of_lt18 hr18]
        rw [Data.havoc_regs_of_preserves (by
          revert reg hr12
          decide +kernel)]
        have hne_nv : reg ≠ nVerts := Fin.ne_of_val_ne (by nat_farkas)
        have hne_out : reg ≠ out := Fin.ne_of_val_ne (by nat_farkas)
        wram_simp [hne_nv, hne_out])
      (by wram_simp) (by wram_simp)) ?_
    rintro z' ⟨hz'm, hz'w2, hz'f⟩
    have hz'1 : z'.regs one = 1 := (hz'f one (by decide)).trans (by wram_simp [hpm1_reg.h1])
    have hz'out : z'.regs out = outBase := (hz'f out (by decide)).trans (by wram_simp)
    have hz'nv : z'.regs nVerts = j := (hz'f nVerts (by decide)).trans (by wram_simp [hj])
    wram_exec * (disch := nat_farkas_disch) [hz'1, hz'out, hz'nv, hz'w2]
    refine ⟨by wram_simp, by nat_farkas, ?_, fun i hi hi' => ?_, fun a ha => ?_⟩
    · wram_simp (disch := nat_farkas_disch) [hz'm]
      exact hzlen
    · by_cases hie : i = j
      · subst hie
        wram_simp (disch := nat_farkas_disch)
      · wram_simp (disch := nat_farkas_disch) [hz'm]
        exact hzans i hi (by nat_farkas)
    · wram_simp (disch := nat_farkas_disch) [hz'm]
      exact hzlow a ha
  · intro vr mem _ ⟨_, hylen, hyans, _⟩
    refine ⟨by nat_farkas, ?_, by
        wram_simp [length_pm1BatchAnswers]
        nat_farkas⟩
    rw [outputList_eq_iff]
    refine ⟨by rw [hylen, length_pm1BatchAnswers], fun i => ?_⟩
    have hi : i.val < q := by simpa [length_pm1BatchAnswers] using i.isLt
    change mem (outBase + 1 + i.val) = (pm1BatchAnswers inp)[i.val]
    rw [hyans i.val hi hi]
    simp only [pm1BatchAnswers, List.getElem_map]
    rfl

/-- **Canonical Word-RAM `ComputesListInTime` certificate for `±1` RMQ:** `pm1RmqProgram` computes
`pm1BatchAnswers inp` from `State.init (encodePM1Input inp)` in `247 * m + 75 * q + 81`
instructions (`O(m + q)` time, `O(m + q)` space, `¬ReadsWidth`, `IsRandFree`). -/
theorem pm1RmqProgram_computesListInTime :
    pm1RmqProgram.ComputesListInTime (fun _ inp => encodePM1Input inp)
      (fun inp _ => 247 * inp.len + 75 * inp.queries.length + 81)
      (fun inp w =>
        Fits w (11 * inp.len + 3 * inp.queries.length + 10) ∧
        Fits w (inp.depthFn (inp.len - 1) + blockSize inp.len))
      pm1BatchAnswers :=
  pm1RmqCode.computesListInTime_program out fun inp _ hw _ =>
    pm1RmqCode_exec inp hw.1 hw.2

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
