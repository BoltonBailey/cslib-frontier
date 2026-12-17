/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterDispatch
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native lookup in a fixed table of refresh directions

A port refresh admits a region only if every proposed width is at most the copy count times a
public bound, and that bound is read from a fixed table indexed by the vector of directions of
the old widths. The direction of a width is `width / head + 1` for a public divisor `head`, as in
`WireEnergyGrid.direction`. This file compiles such a table, with `k` coordinates and directions
in `Fin b`, into a fixed exact word-RAM program.

The program is a decision tree. For each coordinate in turn it loads the next old width,
computes its direction, and selects a subtree with `switch`, which compares the direction with
the constants `b - 1, …, 0` until one matches; the leaf it reaches writes its table entry to the
register `result`. Only one branch runs at each level, so the program runs within
`(4 + 3 * b) * k + 1` steps, linear in `k` although the table has `b ^ k` entries, and only the
selected entry has to fit a word.

## Main definitions

* `code` is the lookup program for a table, and `result` is the register holding its answer.

## Main results

* `exec` proves that `code` writes the table entry at the direction vector read from memory to
  `result` within `(4 + 3 * b) * k + 1` steps, and leaves memory unchanged.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeShapeLookup

open WordRAM

private abbrev ptr : Fin 6 := 0
private abbrev header : Fin 6 := 1
private abbrev one : Fin 6 := 2
private abbrev digit : Fin 6 := 3
private abbrev test : Fin 6 := 4
/-- Register holding the selected table entry. -/
abbrev result : Fin 6 := 5

private def advance : Code .exact 6 := ram_exact[
  digit ← *ptr; digit ← digit / header; digit ← digit + one; ptr ← ptr + one]

/-- The lookup program for `table`: for each coordinate in memory order, read the next word,
compute its direction `word / head + 1`, and branch on it among the `b` possible values; the
leaf writes the selected entry to `result`. Registers `0`, `1` and `2` hold the address of the
next word, the divisor `head` and the constant `1`. -/
def code (b : ℕ) : (k : ℕ) → ((Fin k → Fin b) → ℕ) → Code .exact 6
  | 0, table => .op (.const result (table Fin.elim0))
  | k + 1, table => .seq advance
      (switch digit test .skip b fun j =>
        code b k (fun tail => table (Fin.cons j tail)))

/-- If the `i`-th word from `base` on has direction `dir i`, then `code` writes `table dir` to
`result` within `(4 + 3 * b) * k + 1` steps and leaves memory unchanged. Neither the table nor
the direction vector is stored in memory, and only the selected entry has to fit a word. -/
theorem exec {k b w base head : ℕ} (table : (Fin k → Fin b) → ℕ) (dir : Fin k → Fin b)
    (x : Data 6) (addr : x.regs 0 = base) (cap : x.regs 1 = head) (unitAt : x.regs 2 = 1)
    (pos : 0 < head) (span : Fits w (base + k)) (digits : b ≤ 2 ^ w)
    (value : Fits w (table dir))
    (read : ∀ i, (dir i).val = x.mem (base + i.val) / head + 1) :
    ∃ y, ExecWithin w (code b k table) x y ((4 + 3 * b) * k + 1) ∧
      y.mem = x.mem ∧ y.regs result = table dir := by
  induction k generalizing base x with
  | zero =>
    obtain rfl : dir = Fin.elim0 := funext (·.elim0)
    exact ⟨_, ExecWithin.const value, rfl, rfl⟩
  | succ k ih =>
    let d := dir 0
    have room := span.of_le (show base + 1 ≤ base + (k + 1) by omega)
    have read₀ : x.mem base / head + 1 = d.val := by simpa [d] using (read 0).symm
    have plus : Fits w (x.mem base / head + 1) := read₀ ▸ d.isLt.trans_le digits
    have quotient := plus.of_le (Nat.le_add_right ..)
    obtain ⟨a, step, mem, p, h, oneAt, dAt⟩ : ∃ a, ExecWithin w advance x a 4 ∧
        a.mem = x.mem ∧ a.regs ptr = base + 1 ∧ a.regs header = head ∧
        a.regs one = 1 ∧ a.regs digit = d.val := by
      apply WP.exists_execWithin
      wram_exec [advance, addr, cap, unitAt, pos.ne', plus, quotient, room, read₀]
      exact ⟨rfl, rfl, cap, unitAt, rfl⟩
    have rebuild : Fin.cons d (dir ∘ Fin.succ) = dir := Fin.cons_self_tail dir
    let next (j : Fin b) := code b k fun tail => table (Fin.cons j tail)
    have keep (j) (ne : j ≠ test) : (a.set test d).regs j = a.regs j :=
      Function.update_of_ne ne ..
    obtain ⟨z, run, saved, out⟩ := ih (fun t => table (Fin.cons d t)) (dir ∘ Fin.succ)
      (a.set test d) ((keep ptr (by decide)).trans p) ((keep header (by decide)).trans h)
      ((keep one (by decide)).trans oneAt)
      (by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using span)
      (rebuild ▸ value) (fun i => by
        rw [show (a.set test d).mem = x.mem from mem,
          show base + 1 + i.val = base + i.succ.val by
            change base + 1 + i.val = base + (i.val + 1); omega]
        exact read i.succ)
    exact ⟨z, (step.seq (switch_exec (by decide) next d dAt digits run)).mono
      (by rw [Nat.mul_succ]; omega), saved.trans mem, out.trans (congrArg table rebuild)⟩

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeShapeLookup
