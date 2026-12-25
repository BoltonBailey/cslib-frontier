/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowLane
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobLaneWriter
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowBounds

/-!
# The cost of the window records of the diagonal verifier

The diagonal verifier copies the window record `freeWindowForLane` of each lane into the jobs
it gathers. For each entry of a lane, the directory gather is charged `diagonalWindowCost`: the
steps `WriteLocalJobLane.seedTicks` of writing the entry and a conservative charge of 17 steps per
bit of the entry in the encoded lane for copying it.

`DiagonalWindowSizes` bounds the bits of a window record: its numbers have at most `wc + 1` bits
and it has at most `rV + 2` initial registers. `DiagonalWindowRoom` adds lengths linear in the
`2 ^ low` literals of a lane for its slices and query words, and `diagonal_window_bounds` proves
it for the record of every lane. Under the bit bounds, `diagonal_window_cost_le` bounds the charge
of one record by `(wc + 1) * (2968 * (wc + 1) + 562 * G + 149 * Q)`, for `G` advice rows and `Q`
query words.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalWindowCost`: the charge of the
  directory gather for one entry of a lane.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalWindowSizes`: the bit bounds of a
  window record.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalWindowRoom`: the bit and length
  bounds of a window record.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_window_bounds`: the window record
  of every lane has the room `DiagonalWindowRoom`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_window_cost_le`: the charge of one
  window record is linear in the advice rows and query words it reads.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

/-- The charge of the directory gather for one entry `ow` of a lane: the steps
`WriteLocalJobLane.seedTicks` of writing it, for `d` sorter rows and a shared prefix of `pref`
bits, and a conservative charge of 17 steps per bit of the entry in the encoded lane for copying
it, which has one bit for an empty entry and `2 * (eFreeWindowParamsBin win).length + 3` bits for
a window record `win`. -/
@[expose] def diagonalWindowCost (d pref : ℕ) (ow : Option FreeWindowParams) : ℕ :=
  WriteLocalJobLane.seedTicks d pref ow +
    match ow with
    | none => 17
    | some win => 34 * (eFreeWindowParamsBin win).length + 51

/-- The bit bounds of a window record `x` for `rV` registers and words of `wc` bits: `x.w` and
`x.wc` are at most `wc`, every number of `x` has at most `wc + 1` bits, and the initial registers
number at most `rV + 2`. -/
structure DiagonalWindowSizes (rV wc : ℕ) (x : FreeWindowParams) : Prop where
  /-- The word width `x.w` is at most `wc`. -/
  w_le : x.w ≤ wc
  /-- The lane word width `x.wc` is at most `wc`. -/
  wc_le : x.wc ≤ wc
  /-- `x.n` has at most `wc + 1` bits. -/
  n_size : x.n.size ≤ wc + 1
  /-- The clock `x.t` has at most `wc + 1` bits. -/
  t_size : x.t.size ≤ wc + 1
  /-- The program counter `x.pc` has at most `wc + 1` bits. -/
  pc_size : x.pc.size ≤ wc + 1
  /-- The advice length `x.adviceLen` has at most `wc + 1` bits. -/
  adviceLen_size : x.adviceLen.size ≤ wc + 1
  /-- The processor count `x.R` has at most `wc + 1` bits. -/
  R_size : x.R.size ≤ wc + 1
  /-- The size parameter `x.sz` has at most `wc + 1` bits. -/
  sz_size : x.sz.size ≤ wc + 1
  /-- The first literal `x.first` of the window has at most `wc + 1` bits. -/
  first_size : x.first.size ≤ wc + 1
  /-- The literal count `x.count` of the window has at most `wc + 1` bits. -/
  count_size : x.count.size ≤ wc + 1
  /-- The first row `x.baseL` of the link slice has at most `wc + 1` bits. -/
  baseL_size : x.baseL.size ≤ wc + 1
  /-- The first row `x.baseG` of the gate slice has at most `wc + 1` bits. -/
  baseG_size : x.baseG.size ≤ wc + 1
  /-- There are at most `rV + 2` initial registers. -/
  origStartRow_length : x.origStartRow.length ≤ rV + 2
  /-- Every initial register has at most `wc + 1` bits. -/
  origStartRow_size : ∀ z ∈ x.origStartRow, z.size ≤ wc + 1
  /-- Every address of the link slice has at most `wc + 1` bits. -/
  addrsL_size : ∀ z ∈ x.addrsL, z.size ≤ wc + 1
  /-- Every value of the link slice has at most `wc + 1` bits. -/
  valsL_size : ∀ z ∈ x.valsL, z.size ≤ wc + 1
  /-- Every address of the gate slice has at most `wc + 1` bits. -/
  addrsG_size : ∀ z ∈ x.addrsG, z.size ≤ wc + 1
  /-- Every value of the gate slice has at most `wc + 1` bits. -/
  valsG_size : ∀ z ∈ x.valsG, z.size ≤ wc + 1
  /-- Every query word has at most `wc + 1` bits. -/
  querySlice_size : ∀ z ∈ x.querySlice, z.size ≤ wc + 1

/-- The room of a window record `x` for `rV` registers, words of `wc` bits and lanes of
`2 ^ low` literals: the bit bounds `DiagonalWindowSizes rV wc x`, at most `2 ^ low / 4 + 8`
addresses and values in the link slice, at most `2 * 2 ^ low + 4` in the gate slice, and at most
`2 ^ low` query words. -/
structure DiagonalWindowRoom (rV wc low : ℕ) (x : FreeWindowParams) : Prop
    extends DiagonalWindowSizes rV wc x where
  /-- The link slice has at most `2 ^ low / 4 + 8` addresses. -/
  addrsL_length : x.addrsL.length ≤ 2 ^ low / 4 + 8
  /-- The link slice has at most `2 ^ low / 4 + 8` values. -/
  valsL_length : x.valsL.length ≤ 2 ^ low / 4 + 8
  /-- The gate slice has at most `2 * 2 ^ low + 4` addresses. -/
  addrsG_length : x.addrsG.length ≤ 2 * 2 ^ low + 4
  /-- The gate slice has at most `2 * 2 ^ low + 4` values. -/
  valsG_length : x.valsG.length ≤ 2 * 2 ^ low + 4
  /-- There are at most `2 ^ low` query words. -/
  querySlice_length : x.querySlice.length ≤ 2 ^ low

private theorem slice_size_le {α : Type*} (l : List α) (f : α → ℕ) (start count B : ℕ)
    (hf : ∀ a, f a < 2 ^ B) :
    ∀ z ∈ ((l.map f).drop start).take count, z.size ≤ B := by
  intro z hz
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  exact Nat.size_le.mpr (hf a)

section Lane

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)

/-- **The room of a window record.** If `w + 1 ≤ wc`, the numbers `n`, `t`, `pc`, `R`, `sz`,
`mLit`, the advice length, the initial registers and the query values fit `wc + 1` bits, and
there are at most `rV + 2` initial registers, then the window record of every lane `ℓ` has the
room `DiagonalWindowRoom rV wc low`. -/
theorem diagonal_window_bounds (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen R wc sz h low clock
      mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ) (hw : w + 1 ≤ wc)
    (hn : Fits (wc + 1) n) (ht : Fits (wc + 1) t) (hpc : Fits (wc + 1) pc)
    (ha : Fits (wc + 1) adviceV.length) (hR : Fits (wc + 1) R) (hsz : Fits (wc + 1) sz)
    (hm : Fits (wc + 1) mLit) (hrow : origStartRow.length ≤ rV + 2)
    (hrowFits : ∀ z ∈ origStartRow, Fits (wc + 1) z) (hν : ∀ a, Fits (wc + 1) (ν a)) :
    DiagonalWindowRoom rV wc low
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen
        R wc sz h low clock mLit ν ℓ) := by
  let x := freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
    headLen R wc sz h low clock mLit ν ℓ
  have size {z : ℕ} (hz : Fits (wc + 1) z) : z.size ≤ wc + 1 := Nat.size_le.mpr hz
  have hc : x.count ≤ 2 ^ low := LiteralSlices.count_le ..
  obtain ⟨hLb, hGb⟩ := windowRanges_len_le emit addr sel cmp family alu w n t p pc dst
    adviceV.length (R * (2 * n - 1) * 6) n headLen x.first x.count
  replace hLb := hLb.trans (Nat.add_le_add_right (Nat.div_le_div_right hc) 8)
  replace hGb := hGb.trans (by omega : 2 * x.count + 4 ≤ 2 * 2 ^ low + 4)
  have hS1 (a b) := slice_size_le adviceV (·.1.val) a b (wc + 1) fun q =>
    q.1.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hS2 (a b) := slice_size_le adviceV (·.2.val) a b (wc + 1) fun q =>
    q.2.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hbL : x.baseL ≤ adviceV.length := by
    simp only [x, freeWindowForLane, windowLinkRange, adviceLinkSliceRange, adviceSliceRange]
    exact min_le_left _ _
  have hbG : x.baseG ≤ adviceV.length := by
    simp only [x, freeWindowForLane, windowGateRange, adviceGateSliceRange, adviceSliceRange]
    exact min_le_left _ _
  refine ⟨⟨(by omega : w ≤ wc), le_rfl, size hn, size ht, size hpc, size ha, size hR, size hsz,
    size (hm.of_le (min_le_left _ _)), size (hm.of_le ((Nat.sub_le ..).trans (min_le_left _ _))),
    size (ha.of_le hbL), size (ha.of_le hbG), hrow, fun z hz => size (hrowFits z hz),
    hS1 _ _, hS2 _ _, hS1 _ _, hS2 _ _, fun z hz => ?_⟩,
    (List.length_take_le ..).trans hLb, (List.length_take_le ..).trans hLb,
    (List.length_take_le ..).trans hGb, (List.length_take_le ..).trans hGb,
    (by simp only [x, freeWindowForLane, List.length_map, List.length_range]; omega : _ ≤ _).trans
      hc⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
  dsimp only
  split
  · exact size (hν _)
  · exact Nat.size_zero.trans_le (Nat.zero_le _)

end Lane

/-- **The charge of one window record.** If `x` has the bit bounds `DiagonalWindowSizes rV wc x`,
`rV ≤ wc`, there are at most `wc + 1` sorter rows `d`, the prefix length `pref` is at most that of
`x`, and each slice of `x` has at most as many values as addresses, then the gather charges at
most `(wc + 1) * (2968 * (wc + 1) + 562 * G + 149 * Q)` for `x`, where `G` counts the addresses of
both slices and `Q` the query words. -/
theorem diagonal_window_cost_le {rV wc d pref : ℕ} {x : FreeWindowParams}
    (h : DiagonalWindowSizes rV wc x) (hr : rV ≤ wc) (hd : d ≤ wc + 1)
    (hf : pref ≤ (freeWindowConstPrefix x.w x.n x.t x.pc x.origStartRow x.adviceLen x.R x.sz
      x.wc).length)
    (hvl : x.valsL.length ≤ x.addrsL.length) (hvg : x.valsG.length ≤ x.addrsG.length) :
    diagonalWindowCost d pref (some x) ≤ (wc + 1) * (2968 * (wc + 1) +
      562 * (x.addrsL.length + x.addrsG.length) + 149 * x.querySlice.length) := by
  have b {z : ℕ} (hz : z.size ≤ wc + 1) : z.bits.length ≤ wc + 1 := Nat.size_eq_bits_len z ▸ hz
  have hlen : (x.addrsL ++ x.valsL ++ x.addrsG ++ x.valsG).length ≤
      2 * (x.addrsL.length + x.addrsG.length) := by
    simp only [List.length_append]
    omega
  have hbits : ∀ z ∈ x.addrsL ++ x.valsL ++ x.addrsG ++ x.valsG, z.bits.length ≤ wc + 1 := by
    simp only [List.mem_append]
    rintro z (((hz | hz) | hz) | hz)
    exacts [b (h.addrsL_size z hz), b (h.valsL_size z hz), b (h.addrsG_size z hz),
      b (h.valsG_size z hz)]
  have hq (z) (hz : z ∈ x.querySlice) := b (h.querySlice_size z hz)
  have hp := freeWindowConstPrefix_length_le x.w x.n x.t x.pc x.origStartRow x.adviceLen x.R x.sz
    x.wc (wc + 1) (b h.n_size) (b h.t_size) (b h.pc_size) (b h.adviceLen_size) (b h.R_size)
    (b h.sz_size) fun z hz => b (h.origStartRow_size z hz)
  have hb := eFreeWindowParamsBin_length_le x le_rfl (b h.first_size) (b h.count_size)
    (b h.baseL_size) (b h.baseG_size) hlen hbits le_rfl hq
  have hticks := writeFreeWindow_ticks_le d pref x (b h.first_size) (b h.count_size)
    (b h.baseL_size) (b h.baseG_size) hlen hbits le_rfl hq
  have hrow := Nat.mul_le_mul_right (4 * (wc + 1) + 2)
    (h.origStartRow_length.trans (Nat.add_le_add_right hr 2))
  have hp' : (freeWindowConstPrefix x.w x.n x.t x.pc x.origStartRow x.adviceLen x.R x.sz
      x.wc).length ≤ 4 * wc ^ 2 + 30 * wc + 33 := by
    nlinarith only [hp, hrow, h.w_le, h.wc_le]
  have hLG : (368 * (wc + 1) + 194) * (x.addrsL.length + x.addrsG.length) ≤
      (wc + 1) * 562 * (x.addrsL.length + x.addrsG.length) :=
    Nat.mul_le_mul_right _ (by omega)
  have hQ : (94 * (wc + 1) + 55) * x.querySlice.length ≤ (wc + 1) * 149 * x.querySlice.length :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [diagonalWindowCost, WriteLocalJobLane.seedTicks]
  nlinarith only [hb, hticks, hf, hp', hd, hLG, hQ]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
