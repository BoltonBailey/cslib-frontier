/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.RMQ.WordRAM.PM1MicroTable

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.NatFarkas

/-!
# Word-RAM `±1` RMQ Block-Type Masks, Macro Sparse Table, and Complete Preprocessing

This module completes the linear-time Word-RAM preprocessing for the Farach-Colton–Bender `±1`
RMQ index: computing each micro-block's `(b - 1)`-bit type mask and level-`0` block minima
(`pm1BlockTypeCode`), filling levels `1 .. maxLog m` of the macro sparse table
(`pm1SparseTableCode`), and composing them with `pm1MicroPreprocCode` into `pm1PreprocCode`.

## Main definitions

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1PreprocCode`: complete `O(m)`
  Farach-Colton–Bender `±1` RMQ preprocessing routine over `Basis.standard` (`Fin 28`).

## Main results

* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1PreprocCode_spec`: builds
  `PM1IndexMem` and `PM1Regs` in `247 * m + 65` instructions and `≤ 10 * m + 1` words.
* `Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender.pm1PreprocCode_not_readsWidth`,
  `pm1PreprocCode_isRandFree`: width-blindness and determinism of `pm1PreprocCode`.

## Implementation notes

* `pm1PreprocCode` chains `pm1MicroPreprocCode` (phases 5.1–5.4, `83 * m + 43` instructions)
  with `pm1BlockTypeCode` (`48 * m + 8`) and `pm1SparseTableCode` (`116 * m + 14`), preserving
  the exact `247 * m + 65` instruction bound.
* Sparse-table base arithmetic reuses `pm1StBase` and `pm1StBase_add_table_eq` from
  `PM1MicroTable`.
-/

public section

namespace Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender

open Cslib.WordRAM Cslib.DataStructure.RMQ Reg

/-! ### Block-Type and Macro Sparse-Table Subprograms -/

/-- Inner bit-loop of Phase 5.5: compute `(b - 1)`-bit block mask for block starting at `w1`. -/
private def pm1MaskBitLoop : Code .standard 28 := ram[
  w2 ← zero;
  w3 ← zero;
  while w3 < w9 do [
    w4 ← w1 + w3;
    w5 ← padBase + w4;
    w6 ← *w5;
    w5 ← w5 + one;
    w7 ← *w5;
    if w6 < w7 then [
      w8 ← one <<< w3;
      w2 ← w2 ||| w8
    ] else [
      w2 ← w2
    ];
    w3 ← w3 + one
  ] ]

/-- Phase 5.5: compute each block's `(b - 1)`-bit type mask at `typeBase` and initialize level `0`
of the macro sparse table at `stBase`. -/
private def pm1BlockTypeCode : Code .standard 28 := ram[
  stBase ← typeBase + numBlk;
  w0 ← zero;
  w1 ← zero;
  w9 ← blkSize - one;
  while w0 < numBlk do [
    ⟪pm1MaskBitLoop⟫;
    w4 ← typeBase + w0;
    *w4 ← w2;
    w5 ← w2 * blkSq;
    w5 ← w5 + w9;
    w5 ← microBase + w5;
    w5 ← *w5;
    w5 ← w1 + w5;
    w4 ← stBase + w0;
    *w4 ← w5;
    w1 ← w1 + blkSize;
    w0 ← w0 + one
  ] ]

/-- Inner column loop of Phase 5.6: fill one sparse-table level `k` (`rowCur` in `w6`). -/
private def pm1StColLoop : Code .standard 28 := ram[
  w8 ← zero;
  while w8 < w7 do [
    w9 ← w5 + w8;
    w0 ← *w9;
    w0 ← padBase + w0;
    w0 ← *w0;
    w9 ← w9 + w4;
    w2 ← *w9;
    w9 ← padBase + w2;
    w9 ← *w9;
    if w9 < w0 then [
      w9 ← w6 + w8;
      *w9 ← w2
    ] else [
      w9 ← w5 + w8;
      w2 ← *w9;
      w9 ← w6 + w8;
      *w9 ← w2
    ];
    w8 ← w8 + one
  ] ]

/-- Phase 5.6: build levels `1 .. maxLog` of the macro sparse table at `stBase`, leaving the end
address `pm1Base + pm1IndexSpace m` in `w2`. -/
private def pm1SparseTableCode : Code .standard 28 := ram[
  w0 ← logBase + numBlk;
  w0 ← *w0;
  w1 ← w0 + one;
  w3 ← one;
  w4 ← one;
  w5 ← stBase;
  w6 ← stBase + numBlk;
  while w3 < w1 do [
    w7 ← w4 + w4;
    w7 ← numBlk - w7;
    w7 ← w7 + one;
    ⟪pm1StColLoop⟫;
    w4 ← w4 + w4;
    w5 ← w6;
    w6 ← w6 + numBlk;
    w3 ← w3 + one
  ];
  w2 ← w6 ]

/-- Complete `O(m)` Farach-Colton–Bender `±1` RMQ preprocessing routine. -/
def pm1PreprocCode : Code .standard 28 :=
  .seq pm1MicroPreprocCode <|
  .seq pm1BlockTypeCode pm1SparseTableCode

/-- `pm1PreprocCode` never reads physical word width. -/
theorem pm1PreprocCode_not_readsWidth : ¬pm1PreprocCode.ReadsWidth := by
  simp only [pm1PreprocCode, Code.ReadsWidth, pm1MicroPreprocCode_not_readsWidth]
  decide

/-- `pm1PreprocCode` is deterministic (`rand`-free). -/
theorem pm1PreprocCode_isRandFree : pm1PreprocCode.IsRandFree :=
  ⟨pm1MicroPreprocCode_isRandFree, by decide, by decide⟩

/-! ### Execution Specifications -/

private theorem pm1MaskBitLoop_spec {w m base start : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hstart : start + blockSize m ≤ paddedLen m)
    (hfit : Fits w (base + 10 * m + 2)) {z : Data 28}
    (hz0 : z.regs zero = 0) (hz1 : z.regs one = 1) (hzpad : z.regs padBase = base)
    (hzw1 : z.regs w1 = start) (hzw9 : z.regs w9 = blockSize m - 1)
    (hpad : ∀ i < paddedLen m, z.mem (base + i) = padDepth D m i) :
    ∃ s, ExecWithin w pm1MaskBitLoop z s (14 * (blockSize m - 1) + 4) ∧
      s.mem = z.mem ∧
      (∀ r : Fin 28, r.val < 20 ∨ r = w9 → s.regs r = z.regs r) ∧
      s.regs w2 = blockMask (padDepth D m) (blockSize m) start := by
  set b := blockSize m
  set nm := numMasks m
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hnm_le : nm ≤ m :=
    le_trans (Nat.le_mul_of_pos_right nm (Nat.mul_pos hb_pos hb_pos)) (microTableSize_le hm)
  wram_exec * (disch := nat_farkas_disch) [pm1MaskBitLoop, hz0, hz1, hzpad, hzw1, hzw9]
  wram_loop_count
    (fun t s => t ≤ b - 1 ∧ s.mem = z.mem ∧ s.regs w2 = blockMaskAux (padDepth D m) start t)
    limit (b - 1) cost 12 [hzw9, blockMaskAux, Nat.zero_le]
  · intro t ht_lt vr mem ht ⟨ht_le, hsm, hsw2⟩
    have hmem1 : mem (base + (start + t)) = padDepth D m (start + t) := by
      rw [hsm]
      exact hpad _ (by nat_farkas)
    have hmem2 : mem (base + (start + t) + 1) = padDepth D m (start + t + 1) := by
      rw [hsm, Nat.add_assoc base (start + t) 1]
      exact hpad _ (by nat_farkas)
    have hpow_lt : 2 ^ t < nm := Nat.pow_lt_pow_right (by decide) (by nat_farkas)
    have hshl_t : 1 <<< t = 2 ^ t := by rw [Nat.shiftLeft_eq, one_mul]
    have hor_lt : blockMaskAux (padDepth D m) start t ||| 2 ^ t < nm :=
      Nat.or_lt_two_pow
        (lt_of_lt_of_le (blockMaskAux_lt _ _ t) (Nat.pow_le_pow_right (by decide) (by nat_farkas)))
        hpow_lt
    wram_exec * (disch := nat_farkas_disch) [hz1, hzpad, hzw1, ht, hsw2, hmem1, hmem2, hshl_t]
    · exact ⟨by wram_simp [ht], by nat_farkas, by wram_simp [hsm],
        by wram_simp [blockMaskAux, hc, hshl_t]⟩
    · exact ⟨by wram_simp [ht], by nat_farkas, by wram_simp [hsm], by wram_simp [blockMaskAux, hc]⟩
  · intro vr mem _ ⟨_, hsm, hsw2⟩
    refine ⟨by nat_farkas, hsm, fun r hr => ?_, hsw2⟩
    obtain ⟨h2, h3⟩ : r ≠ w2 ∧ r ≠ w3 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [h2, h3]

private theorem pm1BlockTypeCode_spec {w m base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hb : x.regs blkSize = blockSize m) (hbSq : x.regs blkSq = blockSize m * blockSize m)
    (hnb : x.regs numBlk = numBlocks m) (hpad : x.regs padBase = base)
    (hmicro : x.regs microBase = base + paddedLen m + (numBlocks m + 1) + blockSize m)
    (htype : x.regs typeBase = base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m))
    (hmem_pad : ∀ i < paddedLen m, x.mem (base + i) = padDepth D m i)
    (hmem_micro : ∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
      x.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
        (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j) :
    ∃ y, ExecWithin w pm1BlockTypeCode x y (48 * m + 8) ∧
      (∀ blk < numBlocks m,
        y.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + blk) =
          blockMask (padDepth D m) (blockSize m) (blk * blockSize m)) ∧
      (∀ blk < numBlocks m,
        y.mem (pm1StBase base m + blk) = macroTable (padDepth D m) m 0 blk) ∧
      (∀ a, ¬(base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) ≤ a ∧
        a < base + paddedLen m + (numBlocks m + 1) + blockSize m +
          numMasks m * (blockSize m * blockSize m) + 2 * numBlocks m) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r ≠ stBase → r.val < 18 → y.regs r = x.regs r) ∧
      y.regs stBase = pm1StBase base m := by
  set b := blockSize m
  set nb := numBlocks m
  set nm := numMasks m
  set mb := base + paddedLen m + (nb + 1) + b
  set tb := mb + nm * (b * b)
  set sb := pm1StBase base m
  have hsb_def : sb = tb + nb := rfl
  have hb_pos : 1 ≤ b := blockSize_pos m
  have hb_le : b ≤ m := blockSize_le hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hmicro_le : nm * (b * b) ≤ m := microTableSize_le hm
  wram_exec * (disch := nat_farkas_disch) [pm1BlockTypeCode, h0, h1, hb, hbSq, hnb, hpad, hmicro,
    htype]
  wram_loop_count
    (fun bk z => bk ≤ nb ∧ z.regs w1 = bk * b ∧
      (∀ i < bk, z.mem (tb + i) = blockMask (padDepth D m) b (i * b)) ∧
      (∀ i < bk, z.mem (sb + i) = macroTable (padDepth D m) m 0 i) ∧
      (∀ a, ¬(tb ≤ a ∧ a < tb + bk) → ¬(sb ≤ a ∧ a < sb + bk) → z.mem a = x.mem a))
    limit nb cost (14 * (b - 1) + 18) [hnb, Nat.zero_le]
  · intro bk hbk_lt vr mem hbk ⟨hbk_le, hzw1, hzt, hzs, hzout⟩
    have hbk1_mul : bk * b + b = (bk + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    have hbk1_le : bk * b + b ≤ paddedLen m := block_end_le_paddedLen hbk_lt
    have hz_pad : ∀ i < paddedLen m, mem (base + i) = padDepth D m i := fun i hi => by
      rw [hzout _ (by nat_farkas) (by nat_farkas)]
      exact hmem_pad i hi
    wram_call (pm1MaskBitLoop_spec (D := D) (start := bk * b) hm hbk1_le hfit
        (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [hpad])
        (by wram_simp [hzw1]) (by wram_simp [b])
        (by simpa only [Data.havoc_mem] using hz_pad)) with s1 ⟨hs1m, hs1f, hs1w2⟩
    set msk := blockMask (padDepth D m) b (bk * b)
    have hmsk_lt : msk < nm := blockMask_lt (padDepth D m) b (bk * b)
    have hs1_1 : s1.regs one = 1 := (hs1f one (by decide)).trans (by wram_simp [h1])
    have hs1_b : s1.regs blkSize = b := (hs1f blkSize (by decide)).trans (by wram_simp [hb])
    have hs1_bSq : s1.regs blkSq = b * b := (hs1f blkSq (by decide)).trans (by wram_simp [hbSq])
    have hs1_mb : s1.regs microBase = mb :=
      (hs1f microBase (by decide)).trans (by wram_simp [hmicro])
    have hs1_tb : s1.regs typeBase = tb := (hs1f typeBase (by decide)).trans (by wram_simp [htype])
    have hs1_sb : s1.regs stBase = sb := (hs1f stBase (by decide)).trans (by wram_simp [hsb_def])
    have hs1_w0 : s1.regs w0 = bk := (hs1f w0 (by decide)).trans (by wram_simp [hbk])
    have hs1_w1 : s1.regs w1 = bk * b := (hs1f w1 (by decide)).trans (by wram_simp [hzw1])
    have hs1_w9 : s1.regs w9 = b - 1 := (hs1f w9 (Or.inr rfl)).trans (by wram_simp)
    have hmsq_eq : (msk * b + 0) * b + (b - 1) = msk * (b * b) + (b - 1) := by
      rw [Nat.add_zero, Nat.mul_assoc]
    have hmsq_lt : msk * (b * b) + (b - 1) < nm * (b * b) :=
      hmsq_eq ▸ microIdx_lt hmsk_lt hb_pos (by nat_farkas)
    have hmicro_read_mem : mem (mb + (msk * (b * b) + (b - 1))) = microEntry b msk 0 (b - 1) := by
      rw [hzout _ (by nat_farkas) (by nat_farkas), ← hmsq_eq, ← Nat.add_assoc]
      exact hmem_micro msk hmsk_lt 0 hb_pos (b - 1) (by nat_farkas) (Nat.zero_le _)
    have hoff_lt : microEntry b msk 0 (b - 1) < b := microEntry_lt (Nat.zero_le _) (by nat_farkas)
    wram_exec * (disch := nat_farkas_disch) [hs1_1, hs1_b, hs1_bSq, hs1_mb, hs1_tb, hs1_sb, hs1_w0,
      hs1_w1, hs1_w9, hs1w2, hmicro_read_mem]
    refine ⟨by wram_simp, by nat_farkas, by wram_simp [hbk1_mul],
      fun i hi => ?_, fun i hi => ?_, fun a ha1 ha2 => ?_⟩
    · by_cases hie : i = bk
      · subst hie
        wram_simp (disch := nat_farkas_disch)
        rfl
      · wram_simp (disch := nat_farkas_disch) [hs1m]
        exact hzt i (by nat_farkas)
    · by_cases hie : i = bk
      · subst hie
        wram_simp (disch := nat_farkas_disch) [macroTable, b, msk]
      · wram_simp (disch := nat_farkas_disch) [hs1m]
        exact hzs i (by nat_farkas)
    · wram_simp (disch := nat_farkas_disch) [hs1m]
      exact hzout a (by nat_farkas) (by nat_farkas)
  · intro vr mem _ ⟨_, _, hyt, hys, hyout⟩
    have htime : nb * (14 * (b - 1) + 18 + 2) ≤ 20 * paddedLen m := by
      calc nb * (14 * (b - 1) + 18 + 2) ≤ nb * (20 * b) := Nat.mul_le_mul_left nb (by nat_farkas)
        _ = 20 * paddedLen m := by rw [Nat.mul_left_comm, paddedLen]
    refine ⟨by nat_farkas, hyt, hys, fun a ha => hyout a (by nat_farkas) (by nat_farkas),
      fun r hrs hr18 => ?_, hsb_def.symm⟩
    rw [Data.havoc_regs_of_preserves (by
      revert r hrs hr18
      decide +kernel)]
    obtain ⟨hw0, hw1, hw9⟩ : r ≠ w0 ∧ r ≠ w1 ∧ r ≠ w9 := by
      revert r hr18
      decide +kernel
    wram_simp [hw0, hw1, hw9, hrs]

private theorem pm1StColLoop_spec {w m base k : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hk1 : 1 ≤ k) (hk_le : k ≤ maxLog m)
    (hfit : Fits w (base + 10 * m + 2)) {z : Data 28}
    (hz0 : z.regs zero = 0) (hz1 : z.regs one = 1) (hzpad : z.regs padBase = base)
    (hzw4 : z.regs w4 = 2 ^ (k - 1))
    (hzw5 : z.regs w5 = pm1StBase base m + (k - 1) * numBlocks m)
    (hzw6 : z.regs w6 = pm1StBase base m + k * numBlocks m)
    (hzw7 : z.regs w7 = numBlocks m - 2 ^ k + 1)
    (hmem_pad : ∀ i < paddedLen m, z.mem (base + i) = padDepth D m i)
    (hmem_prev : ∀ i, i + 2 ^ (k - 1) ≤ numBlocks m →
      z.mem (pm1StBase base m + (k - 1) * numBlocks m + i) =
        macroTable (padDepth D m) m (k - 1) i) :
    ∃ s, ExecWithin w pm1StColLoop z s (20 * numBlocks m + 3) ∧
      (∀ r : Fin 28, r.val < 18 ∨ r = w3 ∨ r = w4 ∨ r = w6 → s.regs r = z.regs r) ∧
      (∀ i < numBlocks m - 2 ^ k + 1,
        s.mem (pm1StBase base m + k * numBlocks m + i) = macroTable (padDepth D m) m k i) ∧
      (∀ a, ¬(pm1StBase base m + k * numBlocks m ≤ a ∧
        a < pm1StBase base m + k * numBlocks m + (numBlocks m - 2 ^ k + 1)) →
        s.mem a = z.mem a) := by
  rcases k with _ | k'
  · exact absurd hk1 (by decide)
  simp only [Nat.add_sub_cancel] at hzw4 hzw5 hmem_prev
  set nb := numBlocks m
  set ml := maxLog m
  set sb := pm1StBase base m
  have hnb_pos : 1 ≤ nb := numBlocks_pos hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hsb_end : sb + (ml + 1) * nb = base + pm1IndexSpace m := pm1StBase_add_table_eq base m
  have h2k_eq : 2 ^ k' + 2 ^ k' = 2 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_two]
  have h2k_le_nb : 2 ^ (k' + 1) ≤ nb :=
    le_trans (Nat.pow_le_pow_right (by decide) hk_le) (Nat.pow_log_le_self 2 (by nat_farkas))
  have hkprev_eq : k' * nb + nb = (k' + 1) * nb := by rw [Nat.add_mul, Nat.one_mul]
  have hknb_le : (k' + 1) * nb + nb ≤ (ml + 1) * nb := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right nb (by nat_farkas)
  wram_exec * (disch := nat_farkas_disch) [pm1StColLoop, hz0, hz1, hzpad, hzw4, hzw5, hzw6, hzw7]
  wram_loop_count
    (fun ii s => ii ≤ nb - 2 ^ (k' + 1) + 1 ∧
      (∀ i' < ii, s.mem (sb + (k' + 1) * nb + i') = macroTable (padDepth D m) m (k' + 1) i') ∧
      (∀ a, ¬(sb + (k' + 1) * nb ≤ a ∧ a < sb + (k' + 1) * nb + ii) → s.mem a = z.mem a))
    limit (nb - 2 ^ (k' + 1) + 1) cost 18 [hzw7, Nat.zero_le]
  · intro ii hii_lt vr mem hii ⟨hii_le, hscol, hsout⟩
    have hp1_lt : macroTable (padDepth D m) m k' ii < paddedLen m :=
      macroTable_lt_paddedLen hm hpm1 (by nat_farkas)
    have hp2_lt : macroTable (padDepth D m) m k' (ii + 2 ^ k') < paddedLen m :=
      macroTable_lt_paddedLen hm hpm1 (by nat_farkas)
    have hread_p1 : mem (sb + k' * nb + ii) = macroTable (padDepth D m) m k' ii := by
      rw [hsout _ (by nat_farkas)]
      exact hmem_prev ii (by nat_farkas)
    have hread_p2 : mem (sb + k' * nb + ii + 2 ^ k') =
        macroTable (padDepth D m) m k' (ii + 2 ^ k') := by
      rw [hsout _ (by nat_farkas), Nat.add_assoc (sb + k' * nb) ii (2 ^ k')]
      exact hmem_prev (ii + 2 ^ k') (by nat_farkas)
    have hsb_ge_pad : base + paddedLen m ≤ sb := by
      unfold sb pm1StBase
      nat_farkas
    have hread_v1 : mem (base + macroTable (padDepth D m) m k' ii) =
        padDepth D m (macroTable (padDepth D m) m k' ii) := by
      rw [hsout _ (by nat_farkas)]
      exact hmem_pad _ hp1_lt
    have hread_v2 : mem (base + macroTable (padDepth D m) m k' (ii + 2 ^ k')) =
        padDepth D m (macroTable (padDepth D m) m k' (ii + 2 ^ k')) := by
      rw [hsout _ (by nat_farkas)]
      exact hmem_pad _ hp2_lt
    wram_exec * -split (disch := nat_farkas_disch) [hz1, hzpad, hzw4, hzw5, hzw6, hii, hread_p1,
      hread_p2, hread_v1, hread_v2]
    refine WP.cut (fun s1 T1 => T1 ≤ 6 ∧ s1.regs one = 1 ∧ s1.regs w8 = ii ∧
        s1.mem = Function.update mem (sb + (k' + 1) * nb + ii)
          (macroTable (padDepth D m) m (k' + 1) ii)) ?_ ?_
    · wram_exec * (disch := nat_farkas_disch) [hz1, hzpad, hzw4, hzw5, hzw6, hii, hread_p1,
        hread_p2, hread_v1, hread_v2]
      · refine ⟨by wram_simp [hz1], by wram_simp [hii], ?_⟩
        dsimp only [macroTable]
        simp only [hc, ↓reduceIte, Data.write_mem, Data.set_mem, Data.havoc_mem]
      · refine ⟨by wram_simp [hz1], by wram_simp [hii], ?_⟩
        dsimp only [macroTable]
        simp only [hc, ↓reduceIte, Data.write_mem, Data.set_mem, Data.havoc_mem]
    · intro s1 T1 ⟨hT1, hs1_1, hs1_w8, hs1m⟩
      wram_exec * (disch := nat_farkas_disch) [hs1_1, hs1_w8]
      obtain ⟨hm', hout'⟩ := prefix_write_step (m₀ := z.mem)
        (e := macroTable (padDepth D m) m (k' + 1)) (z := s1.mem) hscol hsout hs1m
      exact ⟨by wram_simp, by nat_farkas,
        by simpa only [Data.set_mem] using hm', by simpa only [Data.set_mem] using hout'⟩
  · intro vr mem _ ⟨_, hscol, hsout⟩
    refine ⟨by nat_farkas, fun r hr => ?_, hscol, hsout⟩
    have h8 : r ≠ w8 := by
      revert r hr
      decide +kernel
    rw [Data.havoc_regs_of_preserves (by
      revert r hr
      decide +kernel)]
    wram_simp [h8]

private theorem pm1SparseTableCode_spec {w m base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hfit : Fits w (base + 10 * m + 2)) {x : Data 28}
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1)
    (hnb : x.regs numBlk = numBlocks m)
    (hpad : x.regs padBase = base) (hlog : x.regs logBase = base + paddedLen m)
    (hst : x.regs stBase = pm1StBase base m)
    (hmem_pad : ∀ i < paddedLen m, x.mem (base + i) = padDepth D m i)
    (hmem_log : ∀ i ≤ numBlocks m, x.mem (base + paddedLen m + i) = Nat.log 2 i)
    (hmem_st0 : ∀ i < numBlocks m, x.mem (pm1StBase base m + i) = macroTable (padDepth D m) m 0 i) :
    ∃ y, ExecWithin w pm1SparseTableCode x y (116 * m + 14) ∧
      (∀ k ≤ maxLog m, ∀ i, i + 2 ^ k ≤ numBlocks m →
        y.mem (pm1StBase base m + k * numBlocks m + i) = macroTable (padDepth D m) m k i) ∧
      (∀ a, ¬(pm1StBase base m + numBlocks m ≤ a ∧ a < base + pm1IndexSpace m) →
        y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) ∧
      y.regs w2 = base + pm1IndexSpace m := by
  set nb := numBlocks m
  set ml := maxLog m
  set lb := base + paddedLen m
  set sb := pm1StBase base m
  have hnb_pos : 1 ≤ nb := numBlocks_pos hm
  have hnb_le : nb ≤ m := numBlocks_le hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hst_le : (ml + 1) * nb ≤ 4 * m := sparseTableSize_le hm
  have hsp_le : pm1IndexSpace m ≤ 10 * m + 1 := pm1IndexSpace_le hm
  have hsb_end : sb + (ml + 1) * nb = base + pm1IndexSpace m := pm1StBase_add_table_eq base m
  have hml_le : ml ≤ nb := le_of_lt (Nat.log_lt_self 2 (by nat_farkas))
  have hlog_nb : x.mem (lb + nb) = ml := hmem_log nb le_rfl
  have hnb_le_st : nb ≤ (ml + 1) * nb := Nat.le_mul_of_pos_left nb (Nat.succ_pos ml)
  wram_exec * (disch := nat_farkas_disch) [pm1SparseTableCode, h0, h1, hnb, hpad, hlog, hst,
    hlog_nb]
  wram_loop_count
    (fun k z => 1 ≤ k ∧ k ≤ ml + 1 ∧ z.regs w4 = 2 ^ (k - 1) ∧
      z.regs w5 = sb + (k - 1) * nb ∧ z.regs w6 = sb + k * nb ∧
      (∀ k' < k, ∀ i, i + 2 ^ k' ≤ nb →
        z.mem (sb + k' * nb + i) = macroTable (padDepth D m) m k' i) ∧
      (∀ a, ¬(sb + nb ≤ a ∧ a < sb + k * nb) → z.mem a = x.mem a))
    limit (ml + 1) cost (20 * nb + 10)
  · refine ⟨by decide, by nat_farkas, by nat_farkas, fun k' hk' i hi => ?_⟩
    have hk'0 : k' = 0 := by nat_farkas
    subst hk'0
    have hi_lt : i < nb := by simpa using hi
    simpa using hmem_st0 i hi_lt
  · intro k hk_lt vr mem hk ⟨hk1, hk_le, hzw4, hzw5, hzw6, hzst, hzout⟩
    have h2k_eq : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
      rcases k with _ | k'
      · exact absurd hk1 (by decide)
      rw [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_two]
    have h2k_le_nb : 2 ^ k ≤ nb :=
      le_trans (Nat.pow_le_pow_right (by decide) (by nat_farkas : k ≤ ml))
        (Nat.pow_log_le_self 2 (by nat_farkas))
    wram_exec * (disch := nat_farkas_disch) [h0, h1, hnb, hpad, hzw4, hzw5, hzw6]
    have hsb_ge_pad : base + paddedLen m ≤ sb := by
      unfold sb pm1StBase
      nat_farkas
    have hz_pad : ∀ i < paddedLen m, mem (base + i) = padDepth D m i := fun i hi => by
      rw [hzout _ (by nat_farkas)]
      exact hmem_pad i hi
    refine WP.of_spec (pm1StColLoop_spec hm hpm1 hk1 (by nat_farkas) hfit
        (by wram_simp [h0]) (by wram_simp [h1]) (by wram_simp [hpad])
        (by wram_simp [hzw4]) (by wram_simp [hzw5, sb, nb]) (by wram_simp [hzw6, sb, nb])
        (by wram_simp [h2k_eq, nb]) (by simpa only [Data.set_mem, Data.havoc_mem] using hz_pad)
        (fun i hi => by
          simpa only [Data.set_mem, Data.havoc_mem] using hzst (k - 1) (by nat_farkas) i hi)) ?_
    rintro s1 ⟨hs1f, hs1col, hs1out⟩
    change ∀ a, ¬(sb + k * nb ≤ a ∧ a < sb + k * nb + (nb - 2 ^ k + 1)) → _ at hs1out
    have hs1_1 : s1.regs one = 1 := (hs1f one (by decide)).trans (by wram_simp [h1])
    have hs1_nb : s1.regs numBlk = nb := (hs1f numBlk (by decide)).trans (by wram_simp [hnb])
    have hs1_w3 : s1.regs w3 = k := (hs1f w3 (by decide)).trans (by wram_simp [hk])
    have hs1_w4 : s1.regs w4 = 2 ^ (k - 1) := (hs1f w4 (by decide)).trans (by wram_simp [hzw4])
    have hs1_w6 : s1.regs w6 = sb + k * nb := (hs1f w6 (by decide)).trans (by wram_simp [hzw6])
    have hknb_next : sb + k * nb + nb = sb + (k + 1) * nb := by
      rw [Nat.add_assoc, ← Nat.succ_mul]
    have hknb_le : (k + 1) * nb ≤ (ml + 1) * nb := Nat.mul_le_mul_right nb (by nat_farkas)
    wram_exec * (disch := nat_farkas_disch) [hs1_1, hs1_nb, hs1_w3, hs1_w4, hs1_w6]
    refine ⟨by wram_simp, by nat_farkas, by wram_simp [h2k_eq], by wram_simp [hs1_w6],
      by wram_simp [hknb_next], fun k' hk' i hi => ?_, fun a ha => ?_⟩
    · wram_simp
      by_cases hke : k' = k
      · subst hke
        exact hs1col i (by nat_farkas)
      · have hk'lt : k' < k := by nat_farkas
        have h1 : k' * nb + nb ≤ k * nb := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right nb (by nat_farkas)
        rw [hs1out _ (by nat_farkas)]
        simpa only [Data.set_mem, Data.havoc_mem] using hzst k' hk'lt i hi
    · wram_simp
      have ha' : ¬(sb + nb ≤ a ∧ a < sb + k * nb + nb) := hknb_next ▸ ha
      have h1 : nb ≤ k * nb := Nat.le_mul_of_pos_left nb hk1
      rw [hs1out a (by nat_farkas)]
      simpa only [Data.set_mem, Data.havoc_mem] using hzout a (by nat_farkas)
  · intro vr mem _ ⟨_, _, _, hyw6, hyst, hyout⟩
    wram_exec * (disch := nat_farkas_disch) [hyw6]
    have htime : ml * (20 * nb + 10 + 2) = 20 * (ml * nb) + 12 * ml := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm ml 20 nb]
      nat_farkas
    have hmlnb : ml * nb ≤ (ml + 1) * nb := Nat.mul_le_mul_right nb (Nat.le_succ ml)
    refine ⟨by nat_farkas,
      fun k hk i hi => by
        simpa only [Data.set_mem, Data.havoc_mem] using hyst k (by nat_farkas) i hi,
      fun a ha => by simpa only [Data.set_mem, Data.havoc_mem] using hyout a (by nat_farkas),
      fun r hr18 => ?_, by wram_simp [hsb_end]⟩
    rw [regs_set_of_lt18 hr18 (by decide), Data.havoc_regs_of_preserves (by
      revert r hr18
      decide +kernel)]
    simp (discharger := decide) only [regs_set_of_lt18 hr18]

/-- **Linear-time `±1` RMQ preprocessing theorem:** from `D[0..m-1]` at `depthBase` (`m ≥ 1`),
`pm1PreprocCode` builds the complete Farach-Colton–Bender index in `[base, base + pm1IndexSpace m)`
within `247 * m + 65` instructions, leaving `PM1IndexMem` in memory, `PM1Regs` in registers `0..11`,
`base + pm1IndexSpace m` in `w2`, and preserving registers `12..17` and memory outside
`[base, base + pm1IndexSpace m)`. -/
theorem pm1PreprocCode_spec {w m depthBase base : ℕ} {D : ℕ → ℕ}
    (hm : 1 ≤ m) (hpm1 : IsPM1 D m) (hdisj : depthBase + m ≤ base)
    (hfit : Fits w (base + 10 * m + 2)) (hfitD : Fits w (D (m - 1) + blockSize m))
    {x : Data 28}
    (hD : ∀ i < m, x.mem (depthBase + i) = D i)
    (h0 : x.regs zero = 0) (h1 : x.regs one = 1) (h2 : x.regs two = 2)
    (hm_reg : x.regs mLen = m) (hw0 : x.regs w0 = depthBase) (hw1 : x.regs w1 = base) :
    ∃ y, ExecWithin w pm1PreprocCode x y (247 * m + 65) ∧
      PM1IndexMem D m base y.mem ∧
      PM1Regs m base y.regs ∧
      y.regs w2 = base + pm1IndexSpace m ∧
      (∀ r : Fin 28, 12 ≤ r.val → r.val < 18 → y.regs r = x.regs r) ∧
      (∀ a, ¬(base ≤ a ∧ a < base + pm1IndexSpace m) → y.mem a = x.mem a) := by
  obtain ⟨y4, he4, hpad4, hlog4, hmic4, hout4,
      hr4_0, hr4_1, hr4_2, hr4_m, hr4_b, hr4_bSq, hr4_nb, hr4_pad, hr4_log, hr4_mb, hr4_tb,
      hr4_hi⟩ :=
    pm1MicroPreprocCode_spec hm hdisj hfit hfitD hD h0 h1 h2 hm_reg hw0 hw1
  have hnb_pos : 1 ≤ numBlocks m := numBlocks_pos hm
  have hmp_lt : paddedLen m < 2 * m := paddedLen_lt_two_mul hm
  have hnb_le : numBlocks m ≤ m := numBlocks_le hm
  have hb_le : blockSize m ≤ m := blockSize_le hm
  have hmic_le : numMasks m * (blockSize m * blockSize m) ≤ m := microTableSize_le hm
  obtain ⟨y5, he5, htype5, hst05, hout5, hr5, hsb5⟩ :=
    pm1BlockTypeCode_spec hm hfit hr4_0 hr4_1 hr4_b hr4_bSq hr4_nb hr4_pad hr4_mb hr4_tb hpad4 hmic4
  have hpad5 : ∀ i < paddedLen m, y5.mem (base + i) = padDepth D m i := fun i hi => by
    rw [hout5 _ (by nat_farkas)]
    exact hpad4 i hi
  have hlog5 : ∀ i ≤ numBlocks m, y5.mem (base + paddedLen m + i) = Nat.log 2 i := fun i hi => by
    rw [hout5 _ (by nat_farkas)]
    exact hlog4 i hi
  have hmic5 : ∀ mask < numMasks m, ∀ i < blockSize m, ∀ j < blockSize m, i ≤ j →
      y5.mem (base + paddedLen m + (numBlocks m + 1) + blockSize m +
        (mask * blockSize m + i) * blockSize m + j) = microEntry (blockSize m) mask i j := by
    intro mask hmk i hi j hj hij
    have hlt_msz := microIdx_lt hmk hi hj
    rw [hout5 _ (by nat_farkas)]
    exact hmic4 mask hmk i hi j hj hij
  obtain ⟨y6, he6, hst6, hout6, hr6, hw26⟩ :=
    pm1SparseTableCode_spec hm hpm1 hfit
      ((hr5 zero (by decide) (by decide)).trans hr4_0)
      ((hr5 one (by decide) (by decide)).trans hr4_1)
      ((hr5 numBlk (by decide) (by decide)).trans hr4_nb)
      ((hr5 padBase (by decide) (by decide)).trans hr4_pad)
      ((hr5 logBase (by decide) (by decide)).trans hr4_log)
      hsb5 hpad5 hlog5 hst05
  have hsb_def : pm1StBase base m = base + paddedLen m + (numBlocks m + 1) + blockSize m +
      numMasks m * (blockSize m * blockSize m) + numBlocks m := rfl
  have hsp_ge : pm1StBase base m + numBlocks m ≤ base + pm1IndexSpace m := by
    have h1 : numBlocks m ≤ (maxLog m + 1) * numBlocks m :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    nat_farkas [h1, pm1StBase_add_table_eq base m]
  have hkeep56 : ∀ r : Fin 28, r ≠ stBase → r.val < 18 → y6.regs r = y4.regs r :=
    fun r hrs hr18 => (hr6 r hr18).trans (hr5 r hrs hr18)
  refine ⟨y6, (he4.seq (he5.seq he6)).mono (by nat_farkas),
    ⟨fun i hi => ?_, fun i hi => ?_, fun mask hmk i hi j hj hij => ?_, fun blk hblk => ?_, hst6⟩,
    ⟨(hkeep56 zero (by decide) (by decide)).trans hr4_0,
     (hkeep56 one (by decide) (by decide)).trans hr4_1,
     (hkeep56 two (by decide) (by decide)).trans hr4_2,
     (hkeep56 mLen (by decide) (by decide)).trans hr4_m,
     (hkeep56 blkSize (by decide) (by decide)).trans hr4_b,
     (hkeep56 blkSq (by decide) (by decide)).trans hr4_bSq,
     (hkeep56 numBlk (by decide) (by decide)).trans hr4_nb,
     (hkeep56 padBase (by decide) (by decide)).trans hr4_pad,
     (hkeep56 logBase (by decide) (by decide)).trans hr4_log,
     (hkeep56 microBase (by decide) (by decide)).trans hr4_mb,
     (hkeep56 typeBase (by decide) (by decide)).trans hr4_tb,
     (hr6 stBase (by decide)).trans hsb5⟩,
    hw26, fun r hr12 hr18 => ?_, fun a ha => ?_⟩
  · rw [hout6 _ (by nat_farkas)]
    exact hpad5 i hi
  · rw [hout6 _ (by nat_farkas)]
    exact hlog5 i hi
  · have hlt_msz := microIdx_lt hmk hi hj
    rw [hout6 _ (by nat_farkas)]
    exact hmic5 mask hmk i hi j hj hij
  · rw [hout6 _ (by nat_farkas)]
    exact htype5 blk hblk
  · have hrs : r ≠ stBase := Fin.ne_of_val_ne (by nat_farkas)
    exact (hkeep56 r hrs hr18).trans (hr4_hi r hr12 hr18)
  · rw [hout6 a (by nat_farkas), hout5 a (by nat_farkas), hout4 a (by nat_farkas)]

end Cslib.DataStructure.RMQ.WordRAM.FarachColtonBender
