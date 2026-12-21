/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySlotEnumeration
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Installing public subdivision counts for both shrinking layouts

The fixed degrees of a block determine sixteen constants. One program writes both
eight-column tables before the private payload chooses a layout.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeCutTable

open WordRAM Geometry

private abbrev ptr : Fin 3 := 0
private abbrev one : Fin 3 := 1
private abbrev word : Fin 3 := 2

private def push (v : ℕ) : Code .exact 3 :=
  ram_exact[⟪.op (.const word v)⟫; *ptr ← word; ptr ← ptr + one]

private def write : {k : ℕ} → (Fin k → ℕ) → Code .exact 3
  | 0, _ => .op (.copy word word)
  | k + 1, values => .seq (write (fun i : Fin k => values i.castSucc)) (push (values (Fin.last k)))

private theorem write_exec {w k base : ℕ} (values : Fin k → ℕ) (x : Data 3)
    (atBase : x.regs ptr = base) (unit : x.regs one = 1)
    (room : Fits w (base + k)) (fit : ∀ i, Fits w (values i)) :
    ∃ y, ExecWithin w (write values) x y (3 * k + 1) ∧ y.regs ptr = base + k ∧
      y.regs one = 1 ∧ y.mem = writeWords x.mem base values := by
  induction k with
  | zero =>
    apply WP.exists_execWithin
    wram_exec [write]
    exact ⟨atBase, unit, rfl⟩
  | succ k ih =>
    obtain ⟨z, run, p, u, stored⟩ := ih (fun i => values i.castSucc)
      (room.of_le (by omega)) (fun i => fit i.castSucc)
    let v := values (Fin.last k)
    have last : Fits w v := fit _
    have next : Fits w (base + k + 1) := room
    obtain ⟨y, emit, p', u', data⟩ : ∃ y, ExecWithin w (push v) z y 3 ∧
        y.regs ptr = base + k + 1 ∧ y.regs one = 1 ∧
        y.mem = Function.update z.mem (base + k) v := by
      apply WP.exists_execWithin
      wram_exec [push, p, u, next, last]
      exact ⟨rfl, u, rfl⟩
    exact ⟨y, (run.seq emit).mono (by omega), p', u', by rw [data, stored]; rfl⟩

/-- Install both eight-column count tables for the two public degrees. -/
def code (d out : ℕ) : Code .exact 3 :=
  .seq (write (cutCounts d out false)) (write (cutCounts d out true))

/-- All sixteen counts come from the two degrees, at a fixed fifty-tick cost. -/
theorem exec {w d out base : ℕ} (x : Data 3)
    (addr : x.regs 0 = base) (unit : x.regs 1 = 1)
    (room : Fits w (base + 16)) (degree : Fits w out) :
    ∃ y, ExecWithin w (code d out) x y 50 ∧
      (∀ first (c : Fin 8), y.mem (base + first.toNat * 8 + c.val) = cutCounts d out first c) ∧
      ∀ k, k < base ∨ base + 16 ≤ k → y.mem k = x.mem k := by
  have fit (first : Bool) (c : Fin 8) : Fits w (cutCounts d out first c) :=
    degree.of_le (keptCount_le_out out first _)
  obtain ⟨z, run, p, u, first⟩ := write_exec (cutCounts d out false) x addr unit
    (room.of_le (by omega)) (fit false)
  obtain ⟨y, more, _, _, second⟩ := write_exec (cutCounts d out true) z p u
    (room.of_le (by omega)) (fit true)
  refine ⟨y, run.seq more, ?_, ?_⟩
  · intro flag c
    cases flag
    · change y.mem (base + 0 * 8 + c.val) = _
      rw [Nat.zero_mul, Nat.add_zero, second, writeWords_of_not_owns (by
        change ¬(base + 8 ≤ base + c.val ∧ base + c.val < base + 8 + 8)
        have := c.isLt; omega), first, writeWords_add_fin]
    · change y.mem (base + 1 * 8 + c.val) = _
      rw [Nat.one_mul, second, writeWords_add_fin]
  · intro k gap
    rw [second, writeWords_of_not_owns (by change ¬(base + 8 ≤ k ∧ k < base + 8 + 8); omega),
      first, writeWords_of_not_owns (by change ¬(base ≤ k ∧ k < base + 8); omega)]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativeCutTable
