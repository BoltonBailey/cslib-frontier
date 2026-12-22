/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.SplitFieldStream
public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.RegisterRow
import CslibFrontier.Computability.WordRAM.ExactLog
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Tactic.FinCases

/-!
# Generate a register row for two packed field streams

## Main definitions

* `code` computes the bit width and two field counts before serializing a row.
* `initial` and `computed` describe the public registers before and after emission.

## Main results

* `exec` writes exactly the registers of `PackedFieldStream.splitInitial` and
  preserves every other memory cell. The length of the two streams can vary.
-/

public section

namespace Cslib.WordRAM.PackedFieldStream.Row

private abbrev bank : Fin 3 → Fin 18 := Fin.castAdd 15
private abbrev vol : Fin 18 := 3
private abbrev window : Fin 18 := 4
private abbrev gUnit : Fin 18 := 5
private abbrev iUnit : Fin 18 := 6
private abbrev scale : Fin 18 := 7
private abbrev mReg : Fin 18 := 8
private abbrev zReg : Fin 18 := 9
private abbrev source : Fin 18 := 10
private abbrev second : Fin 18 := 13
private abbrev bReg : Fin 18 := 1

private def setup : Code .exact 18 := ram_exact[
  scale ← vol / window; mReg ← scale * gUnit; zReg ← scale * iUnit;
  second ← mReg * bReg; second ← source + second]

private def cols : List (Fin 16) :=
  [10, 11, 8, 1, 14, 2, 14, 14, 14, 14, 14, 14, 14, 14,
    13, 12, 9, 1, 14, 2, 14, 14, 14, 14, 14, 14, 14, 14]

/-- Compute and serialize both banks, sharing the bit width. -/
def code : Code .exact 18 :=
  .seq (ExactLog.clog2Loop.rename bank) (.seq setup (RegisterRow.code cols))

/-- Seed, width increment, volume and count parameters followed by four cursors. -/
@[expose] def initial (q growth volume block ug ur src g raw dst : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  (Data.mk (![q, growth, 1] : Fin 3 → ℕ) mem).banks
    (![volume, block, ug, ur, 0, 0, 0, src, g, raw, 0, 0, 0, dst, 1] : Fin 15 → ℕ)

/-- Final registers, including the quotient, both counts and the second bit address. -/
@[expose] def computed (q b volume block ug ur src g raw dst : ℕ) (mem : ℕ → ℕ) : Data 18 :=
  let s := volume / block
  ⟨Fin.append (![q, b, 1, volume, block, ug, ur, s, s * ug, s * ur, src, g, raw,
    src + s * ug * b, 0, 0] : Fin 16 → ℕ) (![dst, 1] : Fin 2 → ℕ), mem⟩

private theorem computed_prefix (q b volume block ug ur src g raw dst dst' : ℕ) (mem : ℕ → ℕ)
    (i : Fin 16) :
    (computed q b volume block ug ur src g raw dst mem).regs (i.castAdd 2) =
      (computed q b volume block ug ur src g raw dst' mem).regs (i.castAdd 2) := by
  simp only [computed, Fin.append_left]

/-- The live row contains both native packing banks, with their actual lengths and pointer split. -/
theorem exec {w : ℕ} (q growth volume block ug ur src g raw dst : ℕ) (mem : ℕ → ℕ)
    (blockPos : 0 < block) (qRoom : Fits w (q + 1)) (bRoom : Fits w (growth + Nat.clog 2 q))
    (scaleRoom : Fits w (volume / block)) (gRoom : Fits w (volume / block * ug))
    (rRoom : Fits w (volume / block * ur))
    (bitRoom : Fits w (src + volume / block * ug * (growth + Nat.clog 2 q)))
    (rowRoom : Fits w (dst + 28)) :
    let b := growth + Nat.clog 2 q
    let m := volume / block * ug
    let z := volume / block * ur
    let row := (splitInitial src g raw m z b (fun _ => 0)).regs
    ∃ y, ExecWithin w code (initial q growth volume block ug ur src g raw dst mem) y
        (5 * Nat.clog 2 q + 64) ∧ (Block.mk dst 28).Realizes y.mem row ∧
      y.regs = (computed (if q = 0 then 0 else 1) b volume block ug ur src g raw
        (dst + 28) mem).regs ∧
      ∀ a, a < dst ∨ dst + 28 ≤ a → y.mem a = mem a := by
  intro b m z row
  let q' := if q = 0 then 0 else 1
  let after := initial q' b volume block ug ur src g raw dst mem
  let low : Data 3 := ⟨![q, growth, 1], mem⟩
  have mapped : ExecWithin w (ExactLog.clog2Loop.rename bank)
      (initial q growth volume block ug ur src g raw dst mem) after (5 * Nat.clog 2 q + 2) := by
    have h := (ExactLog.clog2Loop_exec q (x := low) (acc := growth)
      rfl rfl rfl qRoom bRoom).within
    have eq : ExactLog.clog2LoopData q growth low = (⟨![q', b, 1], mem⟩ : Data 3) :=
      Data.ext (funext fun i => by fin_cases i <;> rfl) rfl
    rw [eq] at h
    exact h.banks_left _
  let y := computed q' b volume block ug ur src g raw dst mem
  have prep : Exec w setup after y 5 := by
    apply WP.Exact.exec
    wram_exec [setup, after, initial, b]
    · exact Data.ext (funext fun i => by fin_cases i <;> rfl) rfl
    all_goals first
      | exact blockPos.ne'
      | exact scaleRoom
      | exact gRoom
      | exact rRoom
      | exact bitRoom.of_le (Nat.le_add_left ..)
      | exact bitRoom
  obtain ⟨endState, store, bytes, sameRegs, lastDst, lastOne⟩ :=
    RegisterRow.exec cols y rfl rowRoom
  have entries : RegisterRow.words y cols = List.ofFn row := rfl
  rw [entries] at bytes
  change endState.mem = ScratchInput.installPrefix mem ((List.ofFn row).getD · 0) dst 28 at bytes
  refine ⟨endState, (mapped.seq (prep.within.seq store)).mono (by
    change _ + (5 + (2 * 28 + 1)) ≤ _; omega),
    fun i => by
      change endState.mem (dst + i.val) = row i
      rw [bytes, ScratchInput.installPrefix_read i.isLt]
      exact List.getD_ofFn row i 0,
    funext (Fin.addCases (m := 16) (n := 2) (fun j => (sameRegs j).trans (computed_prefix ..))
      (fun j => by fin_cases j <;> assumption)),
    fun a ha => by rw [bytes, ScratchInput.installPrefix_outside ha]⟩

end Cslib.WordRAM.PackedFieldStream.Row
