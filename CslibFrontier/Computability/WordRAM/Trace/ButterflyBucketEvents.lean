/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Checking the event suffix of the butterfly source rows

The source of a memory sort carries the probe address, the time stamp,
the raw probe and a zero initial value. This program checks the stored
suffix one bit at a time against the chronological field and row number.
The comparisons leave memory unchanged, even after a mismatch.

## Main results

* `BucketEvents.exec` characterizes the verdict on the full rectangle
  and bounds the cost by 23 instructions per bit plus two.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketEvents

/-- Fixed dimensions and row bases for a cursor-zero event scan. -/
structure Layout where
  /-- Number of local rows. -/
  rows : ℕ
  /-- Base bit address of the occupied source port. -/
  source : ℕ
  /-- Absolute chronological row of the first local row. -/
  time : ℕ
  /-- Width of the chronological field. -/
  chron : ℕ
  /-- Offset of the chronological event within this field. -/
  raw : ℕ
  /-- Bit width of the memory address. -/
  address : ℕ
  /-- Bit width of the chronological index. -/
  depth : ℕ
  /-- Bit width of the observed word. -/
  word : ℕ

/-- The key consists of the address and timestamp, in that order. -/
@[expose] def Layout.key (L : Layout) : ℕ := L.address + L.depth
/-- The initial memory word starts after the raw probe. -/
@[expose] def Layout.blank (L : Layout) : ℕ := L.key + (L.address + L.word + 1)
/-- The width of the sorter suffix. -/
@[expose] def Layout.suffix (L : Layout) : ℕ := L.key + ((L.address + (L.word + L.word)) + 1)
/-- The complete source row includes its unchanged chronological field. -/
@[expose] def Layout.width (L : Layout) : ℕ := L.chron + L.suffix
/-- Address of a source row within the occupied physical port. -/
@[expose] def Layout.row (L : Layout) (i : ℕ) : ℕ := L.source + i * L.width

/-- The bit observation on the chronological word and physical row index that
must match the named bit of the routed suffix. -/
@[expose] def expected (L : Layout) (mem : ℕ → ℕ) (i b : ℕ) : ℕ :=
  if b < L.address then mem (L.row i + L.raw + (b + 1))
  else if b < L.key then ((L.time + i).testBit (L.key - (b + 1))).toNat
  else if b < L.blank then mem (L.row i + L.raw + (b - L.key))
  else 0

private abbrev index : Fin 19 := 0
private abbrev limit : Fin 19 := 1
private abbrev suffix : Fin 19 := 2
private abbrev width : Fin 19 := 3
private abbrev source : Fin 19 := 4
private abbrev time : Fin 19 := 5
private abbrev chron : Fin 19 := 6
private abbrev raw : Fin 19 := 7
private abbrev address : Fin 19 := 8
private abbrev key : Fin 19 := 9
private abbrev blank : Fin 19 := 10
private abbrev one : Fin 19 := 11
/-- Running one-bit verdict. -/
abbrev verdict : Fin 19 := 12
private abbrev row : Fin 19 := 13
private abbrev bit : Fin 19 := 14
private abbrev start : Fin 19 := 15
private abbrev actual : Fin 19 := 16
private abbrev reference : Fin 19 := 17
private abbrev tmp : Fin 19 := 18

private def readCode : Code .exact 19 :=
  ram_exact[reference ← start + raw; reference ← reference + tmp; reference ← *reference]

private def sourceBit : Code .exact 19 :=
  .branch (.lt bit address)
    (.seq (.op (.exactBin .add tmp bit one)) readCode) <|
  .branch (.lt bit key)
    (.seq (.op (.exactBin .sub tmp key one)) <|
     .seq (.op (.exactBin .sub tmp tmp bit)) <|
     .seq (.op (.exactBin .add reference time row)) <|
     .seq (.op (.exactBin .shiftRight reference reference tmp))
       (.op (.exactBin .and reference reference one))) <|
  .branch (.lt bit blank)
    (.seq (.op (.exactBin .sub tmp bit key)) readCode)
    (.op (.const reference 0))

private def loadCode : Code .exact 19 :=
  ram_exact[row ← index / suffix; bit ← index % suffix; start ← row * width;
    start ← source + start; actual ← start + chron; actual ← actual + bit;
    actual ← *actual]

private def body : Code .exact 19 :=
  .seq loadCode (.seq sourceBit <|
    .seq (.branch (.eq actual reference) (.op (.copy verdict verdict)) (.op (.const verdict 0)))
      (.op (.exactBin .add index index one)))

/-- A fixed native scan of every tied bit in the source rectangle. -/
def code : Code .exact 19 := .loop (.lt index limit) body

/-- The scan starts with the geometry and an accepting empty prefix. -/
@[expose] def initial (L : Layout) (mem : ℕ → ℕ) : Data 19 :=
  ⟨![0, L.rows * L.suffix, L.suffix, L.width, L.source, L.time, L.chron, L.raw, L.address,
    L.key, L.blank, 1, 1, 0, 0, 0, 0, 0, 0], mem⟩

/-- The scan reads only addressable bits of the source port and uses in-word times. -/
structure Ready (L : Layout) (w : ℕ) : Prop where
  /-- The chronological probe fits entirely within its source field. -/
  rawSpan : L.raw + (L.address + L.word + 1) ≤ L.chron
  /-- All source rows fit in the physical memory image. -/
  sourceEnd : L.source + L.rows * L.width ≤ 2 ^ w
  /-- The absolute row indices fit in a word. -/
  timeEnd : L.time + L.rows ≤ 2 ^ w

private def Fixed (L : Layout) (x : Data 19) : Prop :=
  ∀ j : Fin 19, 1 ≤ j.val → j.val ≤ 11 → x.regs j = (initial L x.mem).regs j

private theorem fixed_reg {L : Layout} {x : Data 19} (h : Fixed L x) (j : Fin 19)
    (hlo : 1 ≤ j.val := by decide) (hhi : j.val ≤ 11 := by decide) :
    x.regs j = (initial L x.mem).regs j := h j hlo hhi

private theorem fixed_frame : ∀ j : Fin 19, 1 ≤ j.val → j.val ≤ 11 → body.Preserves j :=
  by decide

/-- Exact arithmetic bounds for one scalar iteration of the native scan. -/
private theorem step {L : Layout} {w : ℕ} (ready : Ready L w) (x : Data 19) (hx : Fixed L x)
    (hi : x.regs index < L.rows * L.suffix) :
    let i := x.regs index / L.suffix
    let b := x.regs index % L.suffix
    ∃ y, ExecWithin w body x y 21 ∧ y.mem = x.mem ∧ y.regs index = x.regs index + 1 ∧
      y.regs verdict =
        if x.mem (L.row i + L.chron + b) = expected L x.mem i b then x.regs verdict else 0 := by
  intro i b
  have hpos : 0 < L.suffix := by unfold Layout.suffix; omega
  have hil := (Nat.div_lt_iff_lt_mul hpos).mpr hi
  have hbl := Nat.mod_lt (x.regs index) hpos
  have hNext : i * L.width + L.width ≤ L.rows * L.width :=
    (Nat.succ_mul ..) ▸ Nat.mul_le_mul_right _ hil
  have hDivLe : i ≤ x.regs index := Nat.div_le_self _ _
  have ⟨hRawSpan, hEnd, hTime⟩ := ready
  have hStamp : Fits w (L.time + i) := by unfold Fits; omega
  have hRoom : L.rows * L.suffix < 2 ^ w := by
    rw [Layout.width, Nat.mul_add] at hEnd
    have := Nat.mul_pos (Nat.zero_lt_of_lt hil) (show 0 < L.chron by omega)
    omega
  have hW : L.width = L.chron + L.suffix := rfl
  have hS : L.suffix = L.key + ((L.address + (L.word + L.word)) + 1) := rfl
  have hK : L.key = L.address + L.depth := rfl
  have hB : L.blank = L.key + (L.address + L.word + 1) := rfl
  unfold Fixed at hx
  apply WP.exists_execWithin
  unfold body
  wram_exec [loadCode, hx, initial, Matrix.cons_val, suffix, width, source, time, chron, raw,
    address, key, blank, one, hpos, i, b]
  -- The four branches classify a key address, timestamp, probe body, or blank cell.
  by_cases ha : b < L.address
  · wram_exec [sourceBit, readCode, hx, initial, Matrix.cons_val, address, one, raw, ha, i, b] <;>
      wram_simp [expected, ha, hc, i, b, Layout.row]
  · by_cases hk : b < L.key
    · have eqBit : ((L.time + i) >>> (L.key - 1 - b)) &&& 1 =
          ((L.time + i).testBit (L.key - (b + 1))).toNat := by
        rw [show L.key - 1 - b = L.key - (b + 1) by omega, Nat.shiftRight_and_one]
      have _ := Nat.shiftRight_le (L.time + i) (L.key - 1 - b)
      have _ : ((L.time + i) >>> (L.key - 1 - b)) &&& 1 ≤ 1 := eqBit ▸ Bool.toNat_le _
      wram_exec [sourceBit, hx, initial, Matrix.cons_val, address, key, time, one, ha, hk, i, b] <;>
        wram_simp [expected, ha, hk, hc, ← eqBit, i, b, Layout.row]
    · by_cases hp : b < L.blank
      · wram_exec [sourceBit, readCode, hx, initial, Matrix.cons_val, address, key, blank, raw,
          one, ha, hk, hp, i, b] <;>
          wram_simp [expected, ha, hk, hp, hc, i, b, Layout.row]
      · wram_exec [sourceBit, hx, initial, Matrix.cons_val, address, key, blank, one,
          ha, hk, hp, i, b] <;>
          wram_simp [expected, ha, hk, hp, hc, i, b, Layout.row]

/-- The native scan compares all event fields of every physical source row.
The program uses at most 23 instructions per bit plus two and leaves memory unchanged. -/
theorem exec {w : ℕ} (L : Layout) (ready : Ready L w) (mem : ℕ → ℕ) :
    ∃ y, ExecWithin w code (initial L mem) y (23 * (L.rows * L.suffix) + 2) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ i < L.rows, ∀ b < L.suffix,
        mem (L.row i + L.chron + b) = expected L mem i b) := by
  let ok (i b : ℕ) := mem (L.row i + L.chron + b) = expected L mem i b
  let check (k : Fin (L.rows * L.suffix)) := ok (k.val / L.suffix) (k.val % L.suffix)
  refine (ExecWithin.loop_checkRows (w := w) (ticks := 21) (width := 0) body index limit verdict
    (initial L mem) 0 (fun _ => Fin.elim0) check (Fixed L)
    (fun _ _ _ => rfl) rfl rfl (fun _ h => fixed_reg h limit) ?_).imp ?_
  · intro k z hk fixed hv frame
    have hm : z.mem = mem := funext fun j => frame j (by simp)
    obtain ⟨y, run, hy, hc, hb⟩ := step ready z fixed (hk.symm ▸ k.isLt)
    refine ⟨y, run, fun j lo up => (run.regs_eq (fixed_frame j lo up)).trans (fixed j lo up),
      by rw [hc, hk], ?_, ?_, fun j => j.elim0, fun j _ => congrFun hy j⟩
    · rw [hb]
      split
      · exact hv
      · exact Or.inl rfl
    · rw [hb, hk, hm]
      unfold check ok
      split <;> simp [*]
  · rintro y ⟨run, _, _, hv, result, _, hm⟩
    refine ⟨run, funext fun j => hm j (by simp), by omega, result.trans ?_⟩
    constructor
    · intro all i hi b hb
      simpa [check, ok, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb,
        Nat.mod_eq_of_lt hb] using all (finProdFinEquiv (⟨i, hi⟩, ⟨b, hb⟩))
    · exact fun all k => all _ (finProdFinEquiv.symm k).1.isLt _ (finProdFinEquiv.symm k).2.isLt

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketEvents
