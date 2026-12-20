/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactLog
import CslibFrontier.Computability.WordRAM.MapOp
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
public import CslibFrontier.Computability.WordRAM.Notation
public import Mathlib.Data.Nat.Log

/-!
# A charged native binary logarithm

## Main definitions

* `NatLog.program`: successive division by two.

## Main results

* `NatLog.exec_halving`: shared specification for four-register halving loops.
* `NatLog.exec`: the floor logarithm with a logarithmic charged instruction bound.
* `NatLog.shiftLoop_exec`: the same logarithm by right shifts, on any three registers.
-/

@[expose] public section

namespace Cslib.WordRAM.NatLog

open Cslib.WordRAM

/-- Quotient, initially the input. -/
abbrev arg : Fin 4 := 0
/-- Floor logarithm output. -/
abbrev result : Fin 4 := 1
/-- Constant one. -/
abbrev one : Fin 4 := 2
/-- Constant two. -/
abbrev two : Fin 4 := 3

/-- Divide the quotient by two and increment the answer. -/
def body : Code .standard 4 := ram[ arg ← arg / two; result ← result + one ]

/-- Fixed code for `Nat.log 2`, including its value zero at input zero. -/
def program : Code .standard 4 :=
  .seq (ram[ result ← #0; one ← #1; two ← #2 ]) (.loop (.lt one arg) body)

/-- Shared specification for halving loops initialized with `result ← #0; one ← #1; two ← #2`:
if each iteration from `1 < y.regs arg ≤ x.regs arg` executes `c` within `T` instructions while
advancing `result` by `1` and decreasing `f (y.regs arg)` by `1` (with `f a = 0` for `a ≤ 1`),
the program leaves `f (x.regs arg)` in `result` within `(T + 2) * f (x.regs arg) + 5`
instructions. -/
theorem exec_halving {w T : ℕ} (c : Code .standard 4) (f : ℕ → ℕ)
    (hf0 : ∀ a ≤ 1, f a = 0) (x : Data 4) (h2 : Fits w 2)
    (hstep : ∀ y : Data 4, 1 < y.regs arg → y.regs arg ≤ x.regs arg →
      y.regs one = 1 → y.regs two = 2 →
      y.regs result + f (y.regs arg) = f (x.regs arg) → y.mem = x.mem →
      ∃ z, ExecWithin w c y z T ∧ z.regs one = 1 ∧ z.regs two = 2 ∧
        z.regs arg ≤ x.regs arg ∧ z.regs result = y.regs result + 1 ∧
        f (y.regs arg) = f (z.regs arg) + 1 ∧ z.mem = x.mem) :
    ∃ y, ExecWithin w (.seq (ram[ result ← #0; one ← #1; two ← #2 ]) (.loop (.lt one arg) c)) x y
        ((T + 2) * f (x.regs arg) + 5) ∧
      y.regs result = f (x.regs arg) ∧ y.mem = x.mem ∧
      y.regs one = 1 ∧ y.regs two = 2 := by
  wram_exec
  let I (y : Data 4) : Prop := y.regs one = 1 ∧ y.regs two = 2 ∧ y.regs arg ≤ x.regs arg ∧
    y.regs result + f (y.regs arg) = f (x.regs arg) ∧ y.mem = x.mem
  refine WP.of_spec (ExecWithin.loop_invariant (T := T) I (fun y => f (y.regs arg)) ?_ ?_) ?_
  · rintro y ⟨ho, ht, harg, hsum, hm⟩ hc
    obtain ⟨z, he, z1, z2, zarg, zres, zf, zm⟩ :=
      hstep y (by simpa only [Cond.holds_lt, ho] using hc) harg ho ht hsum hm
    exact ⟨z, he, ⟨z1, z2, zarg, by omega, zm⟩, by omega⟩
  · dsimp only [I]; wram_simp [le_rfl]
  · rintro y ⟨⟨ho, ht, _, hsum, hm⟩, hc⟩
    have hzero : f (y.regs arg) = 0 := hf0 _ (by simp only [Cond.holds_lt, ho, not_lt] at hc; omega)
    exact ⟨by wram_simp [Nat.mul_comm (T + 2), le_rfl], by omega, hm, ho, ht⟩

/-- Compute the floor binary logarithm in at most `4 log₂ n + 5` instructions.
Memory is untouched and the input quotient is consumed. -/
theorem exec {w : ℕ} (x : Data 4) (h2 : Fits w 2) (hn : Fits w (x.regs arg))
    (hout : Fits w (Nat.log 2 (x.regs arg) + 1)) :
    ∃ y, ExecWithin w program x y (4 * Nat.log 2 (x.regs arg) + 5) ∧
      y.regs result = Nat.log 2 (x.regs arg) ∧ y.mem = x.mem ∧
      y.regs one = 1 ∧ y.regs two = 2 := by
  refine exec_halving body (Nat.log 2)
    (fun a ha => Nat.log_eq_zero_iff.mpr (.inl (by omega))) x h2 ?_
  intro y hgt harg ho ht hsum hm
  have hpos : 0 < Nat.log 2 (y.regs arg) := Nat.log_pos (by decide) hgt
  wram_exec [body, ho, ht]
  wram_simp [ho, ht, hm]
  exact ⟨(Nat.div_le_self _ _).trans harg, by rw [Nat.log_div_base]; omega⟩

/-- Run the routine on any injectively chosen registers. -/
theorem exec_rename {r w : ℕ} (f : Fin 4 → Fin r) (hf : f.Injective) (x : Data r)
    (h2 : Fits w 2) (hn : Fits w (x.regs (f arg)))
    (hout : Fits w (Nat.log 2 (x.regs (f arg)) + 1)) :
    ∃ y, ExecWithin w (program.rename f) x y (4 * Nat.log 2 (x.regs (f arg)) + 5) ∧
      y.regs (f result) = Nat.log 2 (x.regs (f arg)) ∧ y.mem = x.mem ∧
      y.regs (f one) = 1 ∧ y.regs (f two) = 2 := by
  obtain ⟨y, hy, hpost, -⟩ := ExecWithin.rename_post hf (exec (x.comap f) h2 hn hout)
  exact ⟨y, hy, hpost⟩

/-- Halving by right shifts on any three distinct registers: from `rem = n` and `idx = 0`,
`while one < rem do [rem ← rem >>> one; idx ← idx + one]` leaves `idx = Nat.log 2 n` within
`4 * Nat.log 2 n + 2` instructions. Memory and every register other than `rem` and `idx` are
unchanged. Delegates to `Cslib.WordRAM.ExactLog.log2Loop_exec` via `Basis.Simulates.exactStandard`
and `Code.rename`. -/
theorem shiftLoop_exec {r w n : ℕ} {one rem idx : Fin r} (hor : one ≠ rem) (hoi : one ≠ idx)
    (hri : rem ≠ idx) {x : Data r} (hone : x.regs one = 1) (hrem : x.regs rem = n)
    (hidx : x.regs idx = 0) (hn_fit : Fits w n) :
    ∃ y, ExecWithin (B := .standard) w
        (.loop (.lt one rem) ram[rem ← rem >>> one; idx ← idx + one]) x y
        (4 * Nat.log 2 n + 2) ∧
      y.mem = x.mem ∧ y.regs idx = Nat.log 2 n ∧
      ∀ i, i ≠ rem → i ≠ idx → y.regs i = x.regs i := by
  let g : Fin 3 → Fin r := ![rem, idx, one]
  have hg : g.Injective := by
    rintro ⟨_ | _ | _ | _, _⟩ ⟨_ | _ | _ | _, _⟩ h <;>
      first | omega | simp_all [g, hor.symm, hoi.symm, hri.symm]
  have hcode : (ExactLog.log2Loop.mapSimulates .exactStandard).rename g =
      .loop (.lt one rem) ram[rem ← rem >>> one; idx ← idx + one] := by
    change Code.loop (.lt (g 2) (g 0))
      (.seq (.op ((Op.bin .shiftRight 0 0 2).rename g)) (.op ((Op.bin .add 1 1 2).rename g))) = _
    simp only [Op.rename_bin, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hrun := ((ExactLog.log2Loop_exec n (x := x.comap g) hrem hidx hone hn_fit
    (by rw [zero_add]; exact hn_fit.of_le (Nat.log_le_self 2 n))).mapSimulates
      .exactStandard).rename hg
  rw [hcode, ExactLog.log2LoopData, Data.extend_set hg, Data.extend_set hg,
    Data.extend_comap hg, zero_add] at hrun
  exact ⟨_, hrun.within, rfl, by wram_simp [g], fun i hir hii => by wram_simp [g, hir, hii]⟩

end Cslib.WordRAM.NatLog
