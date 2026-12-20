/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
public import CslibFrontier.Computability.WordRAM.Notation

/-!
# A charged native integer square root

## Main definitions

* `NatSqrt.program`: successive squares.

## Main results

* `NatSqrt.exec`: integer square root in a square-root number of native instructions.
-/

@[expose] public section

namespace Cslib.WordRAM.NatSqrt

open Cslib.WordRAM

/-- Input integer, preserved. -/
abbrev arg : Fin 6 := 0
/-- Current root and output. -/
abbrev root : Fin 6 := 1
/-- Successor of the current root. -/
abbrev next : Fin 6 := 2
/-- Square of the successor. -/
abbrev square : Fin 6 := 3
/-- Constant one. -/
abbrev one : Fin 6 := 4
/-- Input plus one. -/
abbrev bound : Fin 6 := 5

/-- Advance the root and compute the next square. -/
def body : Code .standard 6 := ram[
  root ← next; next ← next + one; square ← next * next ]

/-- A fixed program for the integer square root, with all square computations charged. -/
def program : Code .standard 6 :=
  .seq (ram[ root ← #0; next ← #1; square ← #1; one ← #1; bound ← arg + one ])
    (.loop (.lt square bound) body)

/-- Compute `Nat.sqrt n` in at most `5 sqrt(n) + 7` instructions, preserving input and memory.
The linear bound `4n + 4` covers the final unsuccessful square as well as all counters. -/
theorem exec {w : ℕ} (x : Data 6) (hfit : Fits w (4 * x.regs arg + 4)) :
    ∃ y, ExecWithin w program x y (5 * Nat.sqrt (x.regs arg) + 7) ∧
      y.regs root = Nat.sqrt (x.regs arg) ∧ y.regs arg = x.regs arg ∧ y.mem = x.mem ∧
      y.regs one = 1 := by
  let n := x.regs arg
  wram_exec [program]
  let I (y : Data 6) : Prop :=
    y.regs next = y.regs root + 1 ∧ y.regs square = y.regs next * y.regs next ∧
    y.regs root ≤ Nat.sqrt n ∧ y.mem = x.mem
  wram_loop_invariant I measure (fun y => Nat.sqrt n - y.regs root) cost 3
  · rintro v m ⟨hn, hsq, hr, hm⟩ hc
    have hnext : v next ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by dsimp only [n]; omega)
    wram_exec [body]
    wram_simp [hnext, hm]
    omega
  · rintro v m ⟨hn, hsq, hr, hm⟩ hc
    have hlarge : n < (v root + 1) * (v root + 1) := by dsimp only [n]; rw [hsq, hn] at hc; omega
    have hout : v root = Nat.sqrt n := by have := Nat.sqrt_lt.mpr hlarge; omega
    exact ⟨by dsimp only [n]; omega, hout, hm⟩

/-- Run successive squares on any injectively chosen registers. -/
theorem exec_rename {r w : ℕ} (f : Fin 6 → Fin r) (hf : f.Injective) (x : Data r)
    (hfit : Fits w (4 * x.regs (f arg) + 4)) :
    ∃ y, ExecWithin w (program.rename f) x y (5 * Nat.sqrt (x.regs (f arg)) + 7) ∧
      y.regs (f root) = Nat.sqrt (x.regs (f arg)) ∧
      y.regs (f arg) = x.regs (f arg) ∧ y.mem = x.mem ∧ y.regs (f one) = 1 := by
  obtain ⟨y, hy, hpost, -⟩ := ExecWithin.rename_post hf (exec (x.comap f) hfit)
  exact ⟨y, hy, hpost⟩

end Cslib.WordRAM.NatSqrt
