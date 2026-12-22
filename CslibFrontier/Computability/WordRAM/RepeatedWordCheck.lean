/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RecordScan
import Mathlib.Tactic.FinCases

/-!
# Checking repeated copies of a memory block

The scan compares a contiguous range against a periodic source. The last copy
may be partial and the ranges may overlap. In the butterfly verifier the copies
hold carry bits and the source is the terminal row of a bucket.

## Main definitions

* `RepeatedWordCheck.code` reads the two words at each position and clears the
  accumulated verdict if they differ.
* `RepeatedWordCheck.initial` supplies the lengths and base addresses.

## Main results

* `RepeatedWordCheck.exec` identifies the verdict with equality at all visited
  positions and proves that memory is unchanged.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM

namespace RepeatedWordCheck

private abbrev cursor : Fin 9 := 0
private abbrev count : Fin 9 := 1
private abbrev span : Fin 9 := 2
private abbrev firstCopy : Fin 9 := 3
/-- Register holding the comparison source base. -/
abbrev finalRow : Fin 9 := 4
/-- Register holding the unit increment shared with the caller. -/
abbrev one : Fin 9 := 5
/-- The carry comparison verdict. -/
abbrev verdict : Fin 9 := 6
private abbrev launched : Fin 9 := 7
private abbrev terminal : Fin 9 := 8

private def body : Code .exact 9 :=
  .seq (.op (.exactBin .mod terminal cursor span)) <|
  .seq (.op (.exactBin .add terminal finalRow terminal)) <|
  .seq (.op (.exactBin .add launched firstCopy cursor)) <|
  .seq (.op (.load terminal terminal)) <|
  .seq (.op (.load launched launched)) <|
  .seq (.branch (.eq launched terminal) (.op (.copy verdict verdict)) (.op (.const verdict 0)))
    (.op (.exactBin .add cursor cursor one))

/-- Compare a contiguous range against repeated copies of a block of words. -/
def code : Code .exact 9 := .loop (.lt cursor count) body

/-- The caller can use the unit increment after the check. -/
theorem preserves_one : code.Preserves one := by decide

/-- Native runtime arguments, with an accepting empty prefix. -/
@[expose] def initial (length width carry last : ℕ) (mem : ℕ → ℕ) : Data 9 :=
  ⟨![0, length, width, carry, last, 1, 1, 0, 0], mem⟩

/-- Installing a new comparison source preserves every other argument register. -/
theorem initial_set_finalRow (length width carry before after : ℕ) (mem : ℕ → ℕ) :
    (initial length width carry before mem).set finalRow after =
      initial length width carry after mem :=
  Data.ext (funext fun j => by fin_cases j <;> rfl) rfl

private theorem step_exec {w i width carry last : ℕ} (x : Data 9)
    (hi : x.regs cursor = i) (hw : x.regs span = width)
    (hcarry : x.regs firstCopy = carry) (hl : x.regs finalRow = last) (hone : x.regs one = 1)
    (hpos : 0 < width) (fi : Fits w (i + 1)) (fa : Fits w (carry + i))
    (fb : Fits w (last + i % width)) :
    ∃ y, ExecWithin w body x y 9 ∧ y.mem = x.mem ∧ y.regs cursor = i + 1 ∧
      y.regs verdict =
        if x.mem (carry + i) = x.mem (last + i % width) then x.regs verdict else 0 := by
  have fr := fi.of_le (Nat.mod_le i width |>.trans (Nat.le_succ i))
  wram_exec [body, hi, hw, hcarry, hl, hone, hpos, fi, fa, fb, fr, fits_zero w] <;>
    wram_simp [hc]

/-- The loop makes exactly one comparison for each word and preserves all memory. -/
theorem exec {w length width carry last : ℕ} (mem : ℕ → ℕ)
    (hpos : 0 < length → 0 < width) (hLength : Fits w length)
    (hCarry : ∀ i < length, Fits w (carry + i))
    (hLast : ∀ i < length, Fits w (last + i % width)) :
    ∃ y, ExecWithin w code (initial length width carry last mem) y (11 * length + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∀ i < length, mem (carry + i) = mem (last + i % width)) := by
  let fixed (x : Data 9) := x.regs count = length ∧ x.regs span = width ∧
    x.regs firstCopy = carry ∧ x.regs finalRow = last ∧ x.regs one = 1
  let accepts (i : Fin length) := mem (carry + i.val) = mem (last + i.val % width)
  refine (ExecWithin.loop_checkRows (w := w) (ticks := 9) (width := 0) body cursor count verdict
    (initial length width carry last mem) 0 (fun _ => Fin.elim0) accepts fixed
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ h => h.1) ?_).imp
    fun _ ⟨run, _, _, hv, ha, _, hm⟩ =>
    ⟨run, funext fun j => hm j (by simp), by omega,
      by simpa [accepts, Fin.forall_iff] using ha⟩
  rintro i z hi ⟨zc, zw, zf, zl, zo⟩ hv frame
  have hm : z.mem = mem := funext fun j => frame j (by simp)
  obtain ⟨y, he, hy, hc, hb⟩ := step_exec z hi zw zf zl zo (hpos (Nat.zero_lt_of_lt i.isLt))
    (hLength.of_le i.isLt) (hCarry _ i.isLt) (hLast _ i.isLt)
  refine ⟨y, he, ⟨(he.regs_eq (by decide)).trans zc, (he.regs_eq (by decide)).trans zw,
    (he.regs_eq (by decide)).trans zf, (he.regs_eq (by decide)).trans zl,
    (he.regs_eq (by decide)).trans zo⟩, hc, ?_, ?_,
    fun j => j.elim0, fun j _ => congrFun hy j⟩
  · rw [hb]
    split
    · exact hv
    · exact Or.inl rfl
  · rw [hb, hm]
    unfold accepts
    split <;> simp [*]

end RepeatedWordCheck

end Cslib.WordRAM
