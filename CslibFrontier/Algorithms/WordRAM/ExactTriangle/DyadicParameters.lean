/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.ParameterChoice
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.NatLog
public import CslibFrontier.Computability.WordRAM.Power
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.NatLog

/-!
# Computed integer parameters for the native box solver

One fixed sixteen-register program computes 2394-bit logarithm blocks, matrix level `63b`,
groups `4^(2b)`, window `4^(63b)`, depth `21m` and the exact small/fast flag. Actual initialized
runs, charges, original-memory preservation and logarithmic width/polynomial prefixes are proved.
The first fast input size is `2^2394`; smaller inputs are marked for exhaustive solving.
Physical register names and embeddings remain the `DyadicParameters.Reg` API.

## Main definitions

* `program`: fixed sixteen-register program computing the dyadic parameters from `Reg.side`.
* `entryProgram`: initialized program loading `n` from memory cell `1` before running `program`.
* `wordBudget`: original-scalar word envelope covering constants and both power calls.
* `timeBound`: charged pre-halt execution budget for `program`.
* `admissionWidth`: positive physical width threshold admitting the input and computed values.

## Main results

* `exec`: charged execution of `program` computing all dyadic parameters and preserving memory.
* `timeBound_le`: logarithmic charge bound `timeBound n ≤ 16 * Nat.log 2 n + 33`.
* `runs_input`: initialized halting execution of `entryProgram` at every admitted physical width.
* `admissionWidth_le_log`: logarithmic width bound `admissionWidth n ≤ 13 * Nat.clog 2 (n + 2)`.
* `bounded_reachable_polynomial`: polynomial word and support bounds for all reachable prefixes
  independently of physical width.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.DyadicParameters

open Cslib.WordRAM

namespace Reg
/-- Original matrix dimension, preserved. -/
abbrev side : Fin 16 := 0
/-- Complete logarithm-block count. -/
abbrev blocks : Fin 16 := 1
/-- Matrix/tile exponent m. -/
abbrev level : Fin 16 := 2
/-- Actual window D. -/
abbrev window : Fin 16 := 3
/-- Actual group count g. -/
abbrev groups : Fin 16 := 4
/-- Actual tensor depth L. -/
abbrev tensorDepth : Fin 16 := 5
/-- Raw Boolean for the positive-block (fast geometry) regime. -/
abbrev fast : Fin 16 := 6
/-- Shared logarithm argument / power result. -/
abbrev workValue : Fin 16 := 7
/-- Shared logarithm result / power counter. -/
abbrev workCount : Fin 16 := 8
/-- Power base register. -/
abbrev workBase : Fin 16 := 9
/-- Power exponent register. -/
abbrev workExponent : Fin 16 := 10
/-- Power constant-one register. -/
abbrev workOne : Fin 16 := 11
/-- Logarithm block divisor. -/
abbrev divisor : Fin 16 := 12
/-- Matrix-level multiplier. -/
abbrev levelFactor : Fin 16 := 13
/-- Tensor-depth multiplier. -/
abbrev depthFactor : Fin 16 := 14
/-- Constant four. -/
abbrev four : Fin 16 := 15
end Reg

/-- The logarithm uses registers 7 through 10. -/
@[expose] def logRegisters (i : Fin 4) : Fin 16 := ⟨i.val + 7, by omega⟩

/-- The subsequent power calls reuse registers 7 through 11. -/
@[expose] def powerRegisters (i : Fin 5) : Fin 16 := ⟨i.val + 7, by omega⟩

/-- Compute the integer exponents from the actual logarithm and deliver the first power call. -/
@[expose] def prepare : Code .standard 16 := ram[
  Reg.divisor ← #2394; Reg.blocks ← Reg.workCount / Reg.divisor;
  Reg.levelFactor ← #63; Reg.level ← Reg.levelFactor * Reg.blocks;
  Reg.depthFactor ← #21; Reg.tensorDepth ← Reg.depthFactor * Reg.level;
  Reg.four ← #4; Reg.workBase ← Reg.four;
  Reg.workExponent ← Reg.blocks + Reg.blocks ]

/-- Preserve g and deliver the second actual power call. -/
@[expose] def nextPower : Code .standard 16 := ram[
  Reg.groups ← Reg.workValue;
  Reg.workBase ← Reg.four; Reg.workExponent ← Reg.level ]

/-- Copy D and compute the explicit fast/small flag. -/
@[expose] def finish : Code .standard 16 :=
  .seq (ram[ Reg.window ← Reg.workValue; Reg.fast ← #0 ])
    (.branch (.lt Reg.fast Reg.blocks) (ram[ Reg.fast ← #1 ]) (ram[ Reg.fast ← Reg.fast ]))

/-- One uniform standard program for all input dimensions. -/
@[expose] def program : Code .standard 16 :=
  .seq (ram[ Reg.workValue ← Reg.side ])
    (.seq (NatLog.program.rename logRegisters)
      (.seq prepare (.seq (Power.program.rename powerRegisters)
        (.seq nextPower (.seq (Power.program.rename powerRegisters) finish)))))

/-- The native parameter code is fixed and cannot inspect physical width. -/
theorem program_fixed : (program.program Reg.fast).length ≤ 128 ∧
    ¬(program.program Reg.fast).ReadsWidth := by decide +kernel

section ExecAndInput

open Cslib.Algorithms.ExactTriangle

/-- Original-scalar word envelope, including all fixed constants and both power calls. -/
@[expose] def wordBudget (n : ℕ) : ℕ := 2394 + 32 * (n + 1)

/-- Charged complete caller computation, before the final halt. -/
@[expose] def timeBound (n : ℕ) : ℕ :=
  4 * Nat.log 2 n + 8 * ParameterChoice.blocks n + 4 * ParameterChoice.level n + 33

/-- Computed dyadic parameters, original dimension and unchanged memory. -/
@[expose] def Post (n : ℕ) (x y : Data 16) : Prop :=
  y.regs Reg.side = n ∧ y.regs Reg.blocks = ParameterChoice.blocks n ∧
  y.regs Reg.level = ParameterChoice.level n ∧ y.regs Reg.window =
    ParameterChoice.window n ∧
  y.regs Reg.groups = ParameterChoice.groups n ∧
  y.regs Reg.tensorDepth = ParameterChoice.tensorDepth n ∧
  y.regs Reg.fast = (if 0 < ParameterChoice.blocks n then 1 else 0) ∧ y.mem = x.mem

/-- Execute the logarithm, rounded exponent arithmetic, two real powers and regime flag.
Memory and the original n are preserved. All fits follow from one original-scalar envelope. -/
theorem exec {w n : ℕ} (x : Data 16) (hn : x.regs Reg.side = n)
    (hfit : Fits w (wordBudget n)) :
    ∃ y, ExecWithin w program x y (timeBound n) ∧ Post n x y := by
  have ht : ParameterChoice.blocks n ≤ n :=
    (ParameterChoice.blocks_le_log n).trans (Nat.log_le_self 2 n)
  have hm : ParameterChoice.level n ≤ n :=
    (ParameterChoice.level_le_log n).trans (Nat.log_le_self 2 n)
  have hL : ParameterChoice.tensorDepth n ≤ 21 * n := Nat.mul_le_mul_left 21 hm
  have hg := (ParameterChoice.powers_le n).1
  have hD := (ParameterChoice.powers_le n).2
  have hlog := Nat.log_le_self 2 n
  have hblocks_eq : Nat.log 2 n / 2394 = ParameterChoice.blocks n := rfl
  have hlevel_eq : 63 * ParameterChoice.blocks n = ParameterChoice.level n := rfl
  have hdepth_eq : 21 * ParameterChoice.level n = ParameterChoice.tensorDepth n := rfl
  have hgroup_eq : 4 ^ (2 * ParameterChoice.blocks n) = ParameterChoice.groups n := rfl
  have hwin_eq : 4 ^ ParameterChoice.level n = ParameterChoice.window n := rfl
  dsimp only [wordBudget] at hfit
  unfold Post program
  wram_exec [hn]
  wram_call (NatLog.exec _ ..) canonical with b ⟨blog, bmem, -, -⟩
  wram_exec [prepare, blog, hblocks_eq, hlevel_eq, hdepth_eq]
  wram_call (Power.exec 4 (2 * ParameterChoice.blocks n) (by decide) _ ..) canonical
    [hgroup_eq] with d ⟨dg, -, -, dmem, -, -⟩
  wram_exec [nextPower, dg, hgroup_eq]
  wram_call (Power.exec 4 (ParameterChoice.level n) (by decide) _ ..) canonical
    [hwin_eq] with f ⟨fD, -, -, fmem, -, -⟩
  wram_exec [finish, fD, hwin_eq]
  all_goals exact ⟨by wram_simp [timeBound]; omega, by wram_simp [hn], by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hc], by wram_simp [fmem, dmem, bmem]⟩

/-- Actual execution is logarithmic, even using conservative bounds for both power calls. -/
theorem timeBound_le (n : ℕ) : timeBound n ≤ 16 * Nat.log 2 n + 33 := by
  have ht := ParameterChoice.blocks_le_log n
  have hm := ParameterChoice.level_le_log n
  unfold timeBound
  omega

/-- Positive physical width admitting the original scalar and every computed parameter. -/
@[expose] def admissionWidth (n : ℕ) : ℕ := Nat.clog 2 (wordBudget n + 1)

/-- The original scalar is loaded by two actual native instructions before parameter setup. -/
@[expose] def entryProgram : Code .standard 16 :=
  .seq (ram[ Reg.divisor ← #1; Reg.side ← *Reg.divisor ]) program

/-- The initialized code remains fixed, including halt, and cannot read physical width. -/
theorem entryProgram_fixed : (entryProgram.program Reg.fast).length ≤ 128 ∧
    ¬(entryProgram.program Reg.fast).ReadsWidth := by decide +kernel

/-- The original-input width threshold is always positive. -/
theorem admissionWidth_pos (n : ℕ) : 0 < admissionWidth n := by
  apply Nat.clog_pos (by decide)
  unfold wordBudget
  omega

/-- Actual initialized execution at every admitted width. All original memory is preserved. -/
theorem exec_input {W n : ℕ} (hW : admissionWidth n ≤ W) :
    InputFits W [n] ∧
    ∃ y, ExecWithin W entryProgram (.init [n]) y (timeBound n + 2) ∧
      y.regs Reg.side = n ∧ y.regs Reg.blocks = ParameterChoice.blocks n ∧
      y.regs Reg.level = ParameterChoice.level n ∧
      y.regs Reg.window = ParameterChoice.window n ∧
      y.regs Reg.groups = ParameterChoice.groups n ∧
      y.regs Reg.tensorDepth = ParameterChoice.tensorDepth n ∧
      y.regs Reg.fast = (if 0 < ParameterChoice.blocks n then 1 else 0) ∧
      y.Bounded W ∧ y.mem = (Data.init [n] : Data 16).mem := by
  have hfit : Fits W (wordBudget n) :=
    fits_of_lt_clog_le (Nat.lt_succ_self _) hW
  have h1 : Fits W 1 := hfit.of_le (by unfold wordBudget; omega)
  have hn : Fits W n := hfit.of_le (by unfold wordBudget; omega)
  have hi : InputFits W [n] := ⟨by simpa using h1, by simpa using hn⟩
  have hmem1 : (Data.init [n] : Data 16).mem 1 = n := by simp [Data.init]
  have hfull : ∃ y, ExecWithin W entryProgram (.init [n]) y (timeBound n + 2) ∧
      Post n (.init [n]) y := by
    wram_exec [entryProgram, hmem1]
    wram_call (exec _ (by wram_simp) hfit) with y hy
    exact ⟨by wram_simp; omega, by simpa only [Post, Data.set_mem] using hy⟩
  obtain ⟨y, full, hs, hb, hl, hd, hg, hL, hf, hm⟩ := hfull
  exact ⟨hi, y, full, hs, hb, hl, hd, hg, hL, hf, full.bounded (.init hi), hm⟩

/-- Same-state actual prefix and halt, with every output connected to the original dimension.
All instructions, including input loading and halt, have logarithmic total charge. -/
theorem runs_input {W n : ℕ} (hW : admissionWidth n ≤ W) :
    InputFits W [n] ∧
    ∃ y t, t + 1 ≤ 16 * Nat.log 2 n + 36 ∧
      Runs W (entryProgram.program Reg.fast) (State.init [n]) ⟨entryProgram.size, y⟩ t ∧
      Executes W (entryProgram.program Reg.fast) (State.init [n]) (y.regs Reg.fast) (t + 1) ∧
      y.regs Reg.side = n ∧ y.regs Reg.blocks = ParameterChoice.blocks n ∧
      y.regs Reg.level = ParameterChoice.level n ∧
      y.regs Reg.window = ParameterChoice.window n ∧
      y.regs Reg.groups = ParameterChoice.groups n ∧
      y.regs Reg.tensorDepth = ParameterChoice.tensorDepth n ∧
      y.regs Reg.fast = (if 0 < ParameterChoice.blocks n then 1 else 0) ∧
      y.Bounded W ∧ y.mem = (Data.init [n] : Data 16).mem := by
  obtain ⟨hi, y, ⟨t, ht, he⟩, hs, hb, hl, hd, hg, hL, hf, hy, hm⟩ := exec_input hW
  have budget := timeBound_le n
  refine ⟨hi, y, t, by omega, ?_, ?_, hs, hb, hl, hd, hg, hL, hf, hy, hm⟩
  · simpa only [State.init, Nat.zero_add] using he.runs (pc := 0)
      (p := entryProgram.program Reg.fast) (Program.Contains.self _).append_left
  · simpa only [State.init] using he.executes Reg.fast

/-- Every successful wider prefix has words and support controlled by original n rather than
that chosen physical width. -/
theorem bounded_reachable {W n : ℕ} (hW : admissionWidth n ≤ W)
    (s : State 16) (t : ℕ)
    (hr : Runs W (entryProgram.program Reg.fast) (State.init [n]) s t) :
    (∀ i, s.data.regs i < 2 ^ admissionWidth n) ∧
      (∀ a, s.data.mem a < 2 ^ admissionWidth n) ∧
      ∀ a, 2 ^ admissionWidth n ≤ a → s.data.mem a = 0 := by
  obtain ⟨hi, _, _, _, _, halt, _⟩ := runs_input (n := n) le_rfl
  exact hr.prefix_bounds_init entryProgram_fixed.2 hW hi halt le_rfl

end ExecAndInput

private theorem budget_le_pow (n : ℕ) : wordBudget n + 1 ≤ (n + 2) ^ 13 := by
  have : 2 ^ 1 ≤ n + 2 := by omega
  have : 2427 ≤ (n + 2) ^ 12 := by nat_log
  have : n + 2 ≤ (n + 2) ^ 1 := (pow_one _).symm.le
  have : wordBudget n + 1 ≤ 2427 * (n + 2) := by unfold wordBudget; omega
  nat_log

/-- A fixed multiple of the original input-size logarithm suffices at every dimension. -/
theorem admissionWidth_le_log (n : ℕ) : admissionWidth n ≤ 13 * Nat.clog 2 (n + 2) := by
  have := budget_le_pow n
  unfold admissionWidth
  nat_log

private theorem threshold_pow_le (n : ℕ) : 2 ^ admissionWidth n ≤ (n + 2) ^ 14 := by
  have : 2 ≤ (n + 2) ^ 1 := (pow_one (n + 2)).symm ▸ by omega
  unfold admissionWidth
  exact (by nat_log : 2 ^ Nat.clog 2 (wordBudget n + 1) ≤ 2 * (wordBudget n + 1)).trans
    ((Nat.mul_le_mul_left 2 (budget_le_pow n)).trans (by nat_log))

/-- All successful prefixes at every sufficiently wide physical width have polynomial words
and support independent of that width. The input is just the original raw dimension. -/
theorem bounded_reachable_polynomial {W n : ℕ}
    (hW : 13 * Nat.clog 2 (n + 2) ≤ W) (s : State 16) (t : ℕ)
    (hr : Runs W (entryProgram.program Reg.fast) (State.init [n]) s t) :
    (∀ i, s.data.regs i < (n + 2) ^ 14) ∧ (∀ a, s.data.mem a < (n + 2) ^ 14) ∧
      ∀ a, (n + 2) ^ 14 ≤ a → s.data.mem a = 0 := by
  obtain ⟨regs, mem, support⟩ := bounded_reachable ((admissionWidth_le_log n).trans hW) s t hr
  have hb := threshold_pow_le n
  exact ⟨fun i => (regs i).trans_le hb, fun a => (mem a).trans_le hb,
    fun a ha => support a (hb.trans ha)⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.DyadicParameters
