/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Execute a table of register rows

Each visit loads a fresh bank from the current memory. The cursor then
selects the terminal program exactly on the last row. The two programs
may coincide. Writes to later rows are visible when those rows are loaded.

## Main definitions

* `code` uses three control registers independently of the row count.
* `Chain` describes the shared memory and the sum of the individual time bounds.

## Main results

* `initial_bounded_iff` characterizes the input word bounds, including empty tables.
* `visit_exec` gives the register and memory effects of one visit.
* `exec` realizes a chain with at most five control ticks and two ticks
  per register per visit, followed by two exit ticks.
-/

public section

namespace Cslib.WordRAM.RegisterLoop

variable {r w : ℕ}

/-- Registers available to each row program. -/
abbrev bank : Fin r → Fin (r + 3) := Fin.castAdd 3
/-- Address of the next row. -/
abbrev ptr : Fin (r + 3) := Fin.natAdd r 0
/-- First address past the entire table. -/
abbrev stop : Fin (r + 3) := Fin.natAdd r 1
/-- Unit increment used by the loader. -/
abbrev one : Fin (r + 3) := Fin.natAdd r 2

/-- Load one bank and run the program selected by the advanced cursor. -/
def visit (link last : Code .exact r) : Code .exact (r + 3) :=
  .seq (RegisterLoad.code ptr one bank)
    (.branch (.lt ptr stop) (link.rename bank) (last.rename bank))

/-- The instruction tree and register count are independent of the number of rows. -/
def code (link last : Code .exact r) : Code .exact (r + 3) :=
  .loop (.lt ptr stop) (visit link last)

/-- The row endpoints are the only variable initial register words. -/
@[expose] def initial (base count : ℕ) (mem : ℕ → ℕ) : Data (r + 3) :=
  ⟨Fin.append (fun _ : Fin r => 0) ![base, base + r * count, 1], mem⟩

/-- A bounded input needs exactly the table endpoint, the unit increment and
bounded memory. Even an empty table initializes the increment register. -/
theorem initial_bounded_iff {base count : ℕ} {mem : ℕ → ℕ} :
    (initial (r := r) base count mem).Bounded w ↔
      Fits w (base + r * count) ∧ Fits w 1 ∧ ∀ a, Fits w (mem a) := by
  constructor
  · intro h
    have control (i : Fin 3) := h.1 (Fin.natAdd r i)
    simp only [initial, Fin.append_right] at control
    exact ⟨control 1, control 2, h.2⟩
  · rintro ⟨endFit, unit, memory⟩
    refine ⟨?_, memory⟩
    rw [Fin.forall_fin_add]
    simp only [initial, Fin.append_left, Fin.append_right]
    refine ⟨fun _ => fits_zero _, ?_⟩
    exact Fin.cases (endFit.of_le (Nat.le_add_right ..))
      (Fin.cases endFit (Fin.cases unit fun i => i.elim0))

/-- Execute successive rows on shared memory. The terminal program replaces the
regular program on the final row. The empty chain preserves memory. -/
inductive Chain (w : ℕ) (link last : Code .exact r) :
    ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | nil (base : ℕ) (mem : ℕ → ℕ) : Chain w link last base 0 0 mem mem
  | cons {base more cost tail : ℕ} {mem final : ℕ → ℕ} {y : Data r}
      (head : ExecWithin w (if more = 0 then last else link)
        ⟨fun i => mem (base + i.val), mem⟩ y cost)
      (rest : Chain w link last (base + r) more tail y.mem final) :
      Chain w link last base (more + 1) (cost + tail) mem final

/-- Advancing the row cursor and dropping one row leaves the table endpoint unchanged. -/
theorem tableEnd_succ (base r more : ℕ) :
    base + r * (more + 1) = base + r + r * more := by
  rw [Nat.mul_succ, Nat.add_comm (r * more), Nat.add_assoc]

/-- One visit returns the selected result in the low bank and advances the cursor. -/
theorem visit_exec (link last : Code .exact r) (x : Data (r + 3)) (base more cost : ℕ)
    {y : Data r} (hr : 0 < r) (hp : x.regs ptr = base)
    (hs : x.regs stop = base + r * (more + 1)) (ho : x.regs one = 1)
    (fit : Fits w (base + r))
    (head : ExecWithin w (if more = 0 then last else link)
      ⟨fun i => x.mem (base + i.val), x.mem⟩ y cost) :
    ∃ z, ExecWithin w (visit link last) x z (2 * r + 1 + (cost + 2)) ∧ z.mem = y.mem ∧
      z.regs ptr = base + r ∧ z.regs stop = x.regs stop ∧ z.regs one = 1 ∧
      ∀ i, z.regs (Fin.castAdd 3 i) = y.regs i := by
  have ne (a b : Fin 3) (h : a ≠ b) : Fin.natAdd r a ≠ Fin.natAdd r b :=
    fun eq => h (Fin.natAdd_injective _ _ eq)
  have inj := Fin.castAdd_injective r 3
  obtain ⟨u, load, mem, advance, loaded, keep⟩ := RegisterLoad.exec ptr one bank x inj
    (fun i => Fin.castAdd_ne_natAdd i 0) (fun i => Fin.castAdd_ne_natAdd i 2)
    (ne 0 2 (by decide)) ho
    (by rwa [hp])
  have view : u.comap bank = ⟨fun i => x.mem (base + i.val), x.mem⟩ :=
    Data.ext (funext fun i => (loaded i).trans (by rw [hp])) mem
  have step := (view.symm ▸ head).rename inj
  let z := y.extend bank u
  have save (j : Fin 3) : z.regs (Fin.natAdd r j) = u.regs (Fin.natAdd r j) :=
    Data.extend_regs_of_forall_ne y u _ (fun i => Fin.castAdd_ne_natAdd i j)
  have stopEq : u.regs stop = x.regs stop :=
    keep stop (ne 1 0 (by decide)) (fun i => Fin.castAdd_ne_natAdd i 1)
  have oneEq : u.regs one = x.regs one :=
    keep one (ne 2 0 (by decide)) (fun i => Fin.castAdd_ne_natAdd i 2)
  rw [hp] at advance
  refine ⟨z, load.seq ?_, rfl, (save 0).trans advance, (save 1).trans stopEq,
    (save 2).trans (oneEq.trans ho), fun i =>
      Data.extend_regs_of_eq inj y u i _ rfl⟩
  by_cases h : more = 0
  · simp only [h, ↓reduceIte] at step
    apply ExecWithin.branch_neg _ step
    change ¬u.regs ptr < u.regs stop
    simp [advance, stopEq, hs, h]
  · simp only [h, ↓reduceIte] at step
    apply (ExecWithin.branch_pos _ step).mono (by omega)
    change u.regs ptr < u.regs stop
    rw [advance, stopEq, hs, tableEnd_succ]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (Nat.pos_of_ne_zero h))

/-- Execute the entire shared-memory chain using a single fixed program and three control
registers. The cost includes every row load, branch, loop test and final exit. -/
theorem exec (link last : Code .exact r) {base count cost : ℕ} {mem final : ℕ → ℕ}
    (hr : 0 < r) (chain : Chain w link last base count cost mem final)
    (fit : Fits w (base + r * count)) :
    ∃ z, ExecWithin w (code link last) (initial base count mem) z
      (cost + (2 * r + 5) * count + 2) ∧ z.mem = final := by
  suffices loop : ∀ (x : Data (r + 3)), x.mem = mem → x.regs ptr = base →
      x.regs stop = base + r * count → x.regs one = 1 →
      ∃ z, ExecWithin w (code link last) x z (cost + (2 * r + 5) * count + 2) ∧
        z.mem = final by
    apply loop _ rfl <;> simp [initial, ptr, stop, one, Fin.append_right]
  induction chain with
  | nil base mem =>
    intro x hm hp hs _
    refine ⟨x, ExecWithin.loop_exit ?_, hm⟩
    change ¬x.regs ptr < x.regs stop
    simp [hp, hs]
  | @cons base more cost tail mem final y head rest ih =>
    intro x hm hp hs ho
    rw [tableEnd_succ] at fit
    have go : (Cond.lt ptr stop).Holds x := by
      change x.regs ptr < x.regs stop
      rw [hp, hs]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (Nat.zero_lt_succ _))
    obtain ⟨z, run, zm, zp, zs, zo, _⟩ :=
      visit_exec link last x base more cost hr hp hs ho
        (fit.of_le (Nat.le_add_right ..)) (hm.symm ▸ head)
    obtain ⟨u, later, um⟩ := ih fit z zm zp
      (zs.trans (hs.trans (tableEnd_succ ..))) zo
    refine ⟨u, (ExecWithin.loop_iter go run later).mono ?_, um⟩
    rw [Nat.mul_succ]
    omega

end Cslib.WordRAM.RegisterLoop
