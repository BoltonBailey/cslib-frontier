/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ExactArithmetic
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native evaluation of the public arithmetic operation

The interpreter uses a wider word to compute the raw arithmetic result. It
clamps the left shift and returns the specified overflow value on undefined
operations, then separates the low word from the fault flag.

## Main results

* `exec_from` computes both outputs within 26 ticks, preserving memory and
  allowing arbitrary previous contents in all four scratch registers.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Arithmetic

private abbrev tag : Fin 24 := 0
private abbrev literal : Fin 24 := 1
private abbrev left : Fin 24 := 2
private abbrev right : Fin 24 := 3
private abbrev width : Fin 24 := 4
private abbrev top : Fin 24 := 5
private abbrev zero : Fin 24 := 6
private abbrev one : Fin 24 := 7
private abbrev two : Fin 24 := 8
private abbrev three : Fin 24 := 9
private abbrev four : Fin 24 := 10
private abbrev five : Fin 24 := 11
private abbrev six : Fin 24 := 12
private abbrev seven : Fin 24 := 13
private abbrev eight : Fin 24 := 14
private abbrev nine : Fin 24 := 15
private abbrev ten : Fin 24 := 16
private abbrev eleven : Fin 24 := 17
private abbrev twelve : Fin 24 := 18
private abbrev thirteen : Fin 24 := 19
private abbrev shift : Fin 24 := 20
private abbrev raw : Fin 24 := 21

/-- Low public word bits of the arithmetic output. -/
abbrev value : Fin 24 := 22

/-- Whether the raw arithmetic result overflows the public width. -/
abbrev fault : Fin 24 := 23

private def poison : Code .exact 24 := .op (.copy raw top)
private def alu (o : BinOp) : Code .exact 24 := .op (.exactBin o raw left right)
private def shifted : Code .exact 24 :=
  .seq (.branch (.lt right width) (.op (.copy shift right)) (.op (.copy shift width)))
    (.op (.exactBin .shiftLeft raw left shift))

private def high : Code .exact 24 :=
  .branch (.eq tag nine) (alu .and) <|
  .branch (.eq tag ten) (alu .or) <|
  .branch (.eq tag eleven) (alu .xor) <|
  .branch (.eq tag twelve) shifted <|
  .branch (.eq tag thirteen) (alu .shiftRight) poison

private def low : Code .exact 24 :=
  .branch (.eq tag one) (.op (.copy raw literal)) <|
  .branch (.eq tag two) (.op (.copy raw left)) <|
  .branch (.eq tag three) (.op (.copy raw width)) <|
  .branch (.eq tag four) (alu .add) <|
  .branch (.eq tag five) (.branch (.lt left right) poison (alu .sub)) <|
  .branch (.eq tag six) (alu .mul) <|
  .branch (.eq tag seven) (.branch (.eq right zero) poison (alu .div)) <|
  .branch (.eq tag eight) (.branch (.eq right zero) poison (alu .mod)) poison

private def evaluate : Code .exact 24 := .branch (.lt tag nine) low high

private def reduce : Code .exact 24 :=
  .seq (.branch (.lt raw top) (.op (.const fault 0)) (.op (.const fault 1)))
    (.op (.exactBin .mod value raw top))

/-- A fixed native arithmetic datapath, including the separate overflow output. -/
def code : Code .exact 24 := .seq evaluate reduce

/-- Geometry for the simulated word and the two selected, truncated register values. -/
@[expose] def initial (w : ℕ) (opcode : ℕ) (imm a b : ℕ) (mem : ℕ → ℕ) : Data 24 :=
  ⟨![opcode, imm, a, b, w, 2 ^ w, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 0, 0],
    mem⟩

/-- Output registers and shift scratch can have any previous values. -/
@[expose] def Ready (w : ℕ) (opcode : ℕ) (imm a b : ℕ) (x : Data 24) : Prop :=
  ∀ j : Fin 24, j.val < 20 → x.regs j = (initial w opcode imm a b x.mem).regs j

/-- The verifier has room for two public words and the width and opcode constants. -/
@[expose] def budget (w : ℕ) : ℕ := (2 ^ w) * (2 ^ w) + 2 * (2 ^ w) + w + 32

private theorem low_exec {m w imm a b : ℕ} (opcode : ℕ) (x : Data 24)
    (H : Ready w opcode imm a b x) (hTag : opcode < 9)
    (ha : Fits w a) (hb : Fits w b) (wide : Fits m (budget w)) :
    ∃ y, ExecWithin m low x y 20 ∧ y.mem = x.mem ∧
      y.regs raw = ExactArithmetic.result w opcode imm a b := by
  unfold Ready at H
  change a < 2 ^ w at ha
  change b < 2 ^ w at hb
  have hm (n : ℕ) (h : n ≤ 2 ^ w) : Fits m n := wide.of_le (by unfold budget; omega)
  have hAdd : Fits m (a + b) := wide.of_le (by unfold budget; omega)
  have hMul : Fits m (a * b) := wide.of_le
    ((Nat.mul_le_mul ha.le hb.le).trans (by unfold budget; omega))
  have hSub : Fits m (a - b) := hm _ ((Nat.sub_le ..).trans ha.le)
  have hDiv : Fits m (a / b) := hm _ ((Nat.div_le_self ..).trans ha.le)
  have hMod : Fits m (a % b) := hm _ ((Nat.mod_le ..).trans ha.le)
  have nt (n : ℕ) (hn : 9 ≤ n) : opcode ≠ n := by omega
  wram_exec (disch := first | decide | fits | omega) [low, alu, poison, H, initial,
    Matrix.cons_val, hAdd, hMul, hSub, hDiv, hMod, tag, literal, left, right, width, top,
    zero, one, two, three, four, five, six, seven, eight]
  all_goals
    wram_simp
    clear H hm
    simp_all [ExactArithmetic.result]

private theorem high_exec {m w imm a b : ℕ} (opcode : ℕ) (x : Data 24)
    (H : Ready w opcode imm a b x) (hTag : 9 ≤ opcode)
    (ha : Fits w a) (hb : Fits w b) (wide : Fits m (budget w)) :
    ∃ y, ExecWithin m high x y 15 ∧ y.mem = x.mem ∧
      y.regs raw = ExactArithmetic.result w opcode imm a b := by
  unfold Ready at H
  change a < 2 ^ w at ha
  change b < 2 ^ w at hb
  have hm (n : ℕ) (h : n ≤ 2 ^ w) : Fits m n := wide.of_le (by unfold budget; omega)
  have hAnd := hm _ (Nat.and_lt_two_pow a hb).le
  have hOr := hm _ (Nat.or_lt_two_pow ha hb).le
  have hXor := hm _ (Nat.xor_lt_two_pow ha hb).le
  have hRight : Fits m (a >>> b) := hm _ (by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self ..).trans ha.le)
  have hLeft (i : ℕ) (hi : i ≤ w) : Fits m (a <<< i) := wide.of_le (by
    rw [Nat.shiftLeft_eq]
    refine (Nat.mul_le_mul ha.le (Nat.pow_le_pow_right (by decide) hi)).trans ?_
    unfold budget
    omega)
  have nt (n : ℕ) (hn : n < 9) : opcode ≠ n := by omega
  wram_exec (disch := first | decide | fits | omega) [high, alu, poison, shifted, H, initial,
    Matrix.cons_val, hAnd, hOr, hXor, hRight, hLeft, tag, left, right, width, top, nine, ten,
    eleven, twelve, thirteen]
  all_goals
    wram_simp
    clear H hm
    simp_all [ExactArithmetic.result, Nat.shiftLeft_eq, Nat.min_def]

private theorem eval_exec {m w imm a b : ℕ} (opcode : ℕ) (x : Data 24)
    (H : Ready w opcode imm a b x) (ha : Fits w a) (hb : Fits w b) (wide : Fits m (budget w)) :
    ∃ y, ExecWithin m evaluate x y 22 ∧ y.mem = x.mem ∧
      y.regs raw = ExactArithmetic.result w opcode imm a b := by
  have rt : x.regs tag = opcode := H tag (by decide)
  have r9 : x.regs nine = 9 := H nine (by decide)
  by_cases ht : opcode < 9
  · obtain ⟨y, hy, hm, hv⟩ := low_exec opcode x H ht ha hb wide
    exact ⟨y, (ExecWithin.branch_pos (by simpa only [Cond.Holds, rt, r9] using ht) hy).mono
      (by decide), hm, hv⟩
  · obtain ⟨y, hy, hm, hv⟩ := high_exec opcode x H (Nat.le_of_not_gt ht) ha hb wide
    exact ⟨y, (ExecWithin.branch_neg (by simpa only [Cond.Holds, rt, r9] using ht) hy).mono
      (by decide), hm, hv⟩

/-- The native writeback returns the same low bits and overflow test used in the
public arithmetic circuit, including an undefined operation's canonical fault. -/
theorem exec_from {m w imm a b : ℕ} (opcode : ℕ) (x : Data 24)
    (H : Ready w opcode imm a b x) (ha : Fits w a) (hb : Fits w b) (wide : Fits m (budget w)) :
    let n := ExactArithmetic.result w opcode imm a b
    ∃ y, ExecWithin m code x y 26 ∧ y.mem = x.mem ∧
      y.regs value = n % 2 ^ w ∧ y.regs fault = (decide (2 ^ w ≤ n)).toNat := by
  intro n
  obtain ⟨t, ht, htm, hraw⟩ := eval_exec opcode x H ha hb wide
  have hTop : t.regs top = 2 ^ w := (ht.regs_eq (by decide)).trans (H top (by decide))
  have hp := Nat.two_pow_pos w
  have wf : Fits m (n % 2 ^ w) := wide.of_le (by have := Nat.mod_lt n hp; unfold budget; omega)
  have w1 : Fits m 1 := wide.of_le (by unfold budget; omega)
  obtain ⟨y, hy, hym, hv, hf⟩ : ∃ y, ExecWithin m reduce t y 4 ∧ y.mem = t.mem ∧
      y.regs value = n % 2 ^ w ∧ y.regs fault = (decide (2 ^ w ≤ n)).toNat := by
    wram_exec [reduce, hTop, show t.regs raw = n from hraw, wf, hp, w1, fits_zero m]
    · wram_simp [Nat.not_le_of_gt hc]; rfl
    · wram_simp [Nat.le_of_not_gt hc]; rfl
  exact ⟨y, ht.seq hy, hym.trans htm, hv, hf⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Arithmetic
