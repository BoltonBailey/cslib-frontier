/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.SplitFieldRow
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Advance the register row generator for two packed streams

## Main definitions

* `initial` saves the seed and recurrence parameters above the row writer.
* `step` emits a row and updates the seed, volume, count and cursors.

## Main results

* `step_exec` returns the next initial state and preserves all memory outside
  the row. The logarithm loop consumes its seed, so the update uses the
  saved copy even when the seed is zero.
-/

public section

namespace Cslib.WordRAM.PackedFieldStream.Rows

private abbrev q : Fin 23 := 0
private abbrev b : Fin 23 := 1
private abbrev unit : Fin 23 := 2
private abbrev volume : Fin 23 := 3
private abbrev scale : Fin 23 := 7
private abbrev m : Fin 23 := 8
private abbrev z : Fin 23 := 9
private abbrev src : Fin 23 := 10
private abbrev g : Fin 23 := 11
private abbrev raw : Fin 23 := 12
private abbrev second : Fin 23 := 13
private abbrev zero : Fin 23 := 14
private abbrev saved : Fin 23 := 18
private abbrev growth : Fin 23 := 19
private abbrev factor : Fin 23 := 20
private abbrev divReg : Fin 23 := 21
private abbrev left : Fin 23 := 22

private def advance : Code .exact 23 := ram_exact[
  src ← z * b; src ← second + src; g ← g + m; raw ← raw + z;
  saved ← factor * saved; saved ← saved + unit; q ← saved; b ← growth;
  volume ← volume / divReg; scale ← zero; m ← zero; z ← zero; second ← zero; left ← left - unit]

/-- Write one 28-word configuration and prepare the next iteration. -/
def step : Code .exact 23 :=
  .seq (Row.code.rename (Fin.castAdd 5)) advance

/-- The saved seed, width increment, multiplier, volume divisor and remaining row count. -/
@[expose] def controls (q growth factor divide count : ℕ) : Fin 5 → ℕ :=
  ![q, growth, factor, divide, count]

/-- The row writer and the recurrence controls share memory. -/
@[expose] def initial (q growth volume block ug ur src g raw dst factor divide count : ℕ)
    (mem : ℕ → ℕ) : Data 23 :=
  (Row.initial q growth volume block ug ur src g raw dst mem).banks
    (controls q growth factor divide count)

private theorem advance_exec {w : ℕ}
    (consumed Q B G V block ug ur S A R dst f d k : ℕ) (mem : ℕ → ℕ)
    (pos : 0 < d) (nextQ : Fits w (f * Q + 1)) (volRoom : Fits w (V / d))
    (srcRoom : Fits w (S + (V / block * ug + V / block * ur) * B))
    (gRoom : Fits w (A + V / block * ug)) (rRoom : Fits w (R + V / block * ur))
    (countRoom : Fits w k) :
    let fromRow := (Row.computed consumed B V block ug ur S A R dst mem).banks
      (controls Q G f d (k + 1))
    let toRow := initial (f * Q + 1) G (V / d) block ug ur
      (S + (V / block * ug + V / block * ur) * B) (A + V / block * ug)
      (R + V / block * ur) dst f d k mem
    Exec w advance fromRow toRow 14 := by
  intro x y
  have addr : S + V / block * ug * B + V / block * ur * B =
      S + (V / block * ug + V / block * ur) * B := by rw [Nat.add_mul, Nat.add_assoc]
  have whole : Fits w (S + V / block * ug * B + V / block * ur * B) := addr ▸ srcRoom
  apply WP.Exact.exec
  wram_exec [advance]
  · exact Data.ext (funext fun i => by fin_cases i <;> first | rfl | exact addr) rfl
  all_goals first
    | exact pos.ne'
    | exact nextQ.of_le (Nat.le_succ _)
    | exact nextQ
    | exact whole
    | exact whole.of_le (Nat.le_add_left ..)
    | exact gRoom
    | exact rRoom
    | exact volRoom
    | exact countRoom
    | exact Nat.le_add_left 1 k

/-- Write the two stream configurations. Advance the bit cursor by the
combined bit length and each output cursor by its own word count. -/
theorem step_exec {w : ℕ} (Q G V block ug ur S A R dst f d k : ℕ) (mem : ℕ → ℕ)
    (blockPos : 0 < block) (pos : 0 < d) (qRoom : Fits w (Q + 1))
    (bRoom : Fits w (G + Nat.clog 2 Q)) (scaleRoom : Fits w (V / block))
    (nextQ : Fits w (f * Q + 1)) (volRoom : Fits w (V / d))
    (srcRoom : Fits w (S + (V / block * ug + V / block * ur) * (G + Nat.clog 2 Q)))
    (gRoom : Fits w (A + V / block * ug)) (rRoom : Fits w (R + V / block * ur))
    (rowRoom : Fits w (dst + 28)) (countRoom : Fits w k) :
    let b := G + Nat.clog 2 Q
    let m := V / block * ug
    let z := V / block * ur
    let row := (splitInitial S A R m z b 0).regs
    ∃ out, ExecWithin w step (initial Q G V block ug ur S A R dst f d (k + 1) mem)
        (initial (f * Q + 1) G (V / d) block ug ur (S + (m + z) * b)
          (A + m) (R + z) (dst + 28) f d k out) (5 * Nat.clog 2 Q + 78) ∧
      (Block.mk dst 28).Realizes out row ∧
      ∀ a, a < dst ∨ dst + 28 ≤ a → out a = mem a := by
  intro b m z row
  have bitRoom := srcRoom.of_le
    (Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_add_right m z)) S)
  obtain ⟨a, run, tape, regs, frame⟩ := Row.exec Q G V block ug ur S A R dst mem
    blockPos qRoom bRoom scaleRoom (gRoom.of_le (Nat.le_add_left ..))
    (rRoom.of_le (Nat.le_add_left ..)) bitRoom rowRoom
  have next := advance_exec (if Q = 0 then 0 else 1) Q b G V block ug ur S A R (dst + 28)
    f d k a.mem pos nextQ volRoom srcRoom gRoom rRoom countRoom
  have eq : a = Row.computed (if Q = 0 then 0 else 1) b V block ug ur S A R
      (dst + 28) a.mem := Data.ext regs rfl
  rw [← eq] at next
  exact ⟨a.mem, (run.banks_left (controls Q G f d (k + 1))).seq next.within, tape, frame⟩

end Cslib.WordRAM.PackedFieldStream.Rows
