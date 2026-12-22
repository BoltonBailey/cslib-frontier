/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterLoop
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Execute register rows until a program signals rejection

## Main definitions

* `code` tests one output register after each visit and skips all remaining rows on zero.
* `initial` sets the verdict to one before the first visit.
* `Chain` records the executed prefix, its time allowance, the final memory and verdict.

## Main results

* `exec` charges only the visited prefix. An empty table returns one.
* `exec_of_budget` uses a public bound on row work and the size of the whole table.
-/

public section

namespace Cslib.WordRAM.RegisterLoop.Decision

variable {r w : ℕ}

/-- Run a row and move the cursor to the end if its verdict is zero. -/
private def visit (link last : Code .exact r) (flag : Fin r) : Code .exact (r + 3) :=
  .seq (RegisterLoop.visit link last) (.branch (.lt (bank flag) one)
    (.op (.copy ptr stop)) .skip)

/-- The table driver uses the same three control registers for any number of rows. -/
def code (link last : Code .exact r) (flag : Fin r) : Code .exact (r + 3) :=
  .loop (.lt ptr stop) (visit link last flag)

/-- Start with the accepting verdict so that an empty table succeeds. -/
@[expose] def initial (base count : ℕ) (mem : ℕ → ℕ) : Data (r + 3) :=
  ⟨Fin.append (fun _ : Fin r => 1) ![base, base + r * count, 1], mem⟩

/-- Each visited row returns zero for rejection or one for acceptance.
An accepted row passes its memory to the next visit. A rejected row ends
the trace without any assumption on later rows. The four natural indices
are the table base, row count, time allowance and number of rows visited. -/
inductive Chain (w : ℕ) (link last : Code .exact r) (flag : Fin r) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Bool → Prop where
  | nil (base : ℕ) (mem : ℕ → ℕ) : Chain w link last flag base 0 0 0 mem mem true
  | reject {base more cost : ℕ} {mem : ℕ → ℕ} {y : Data r}
      (head : ExecWithin w (if more = 0 then last else link)
        ⟨fun j => mem (base + j.val), mem⟩ y cost) (no : y.regs flag = 0) :
      Chain w link last flag base (more + 1) cost 1 mem y.mem false
  | accept {base more cost tail used : ℕ} {mem final : ℕ → ℕ} {y : Data r} {answer : Bool}
      (head : ExecWithin w (if more = 0 then last else link)
        ⟨fun j => mem (base + j.val), mem⟩ y cost) (yes : y.regs flag = 1)
      (rest : Chain w link last flag (base + r) more tail used y.mem final answer) :
      Chain w link last flag base (more + 1) (cost + tail) (used + 1) mem final answer

/-- The driver clock and cursor fit bound use only the rows physically read.
The full table endpoint in `stop` need not fit. Callers seeking bounded
initial data must check it separately. The last memory and verdict are
those at rejection or at the end of the table. -/
theorem exec (link last : Code .exact r) (flag : Fin r) {base count cost used : ℕ}
    {mem final : ℕ → ℕ} {answer : Bool}
    (chain : Chain w link last flag base count cost used mem final answer)
    (fit : Fits w (base + r * used)) :
    ∃ z, ExecWithin w (code link last flag) (initial base count mem) z
        (cost + (2 * r + 7) * used + 2) ∧
      z.mem = final ∧ z.regs (bank flag) = answer.toNat := by
  have hr : 0 < r := Nat.zero_lt_of_lt flag.isLt
  suffices loop : ∀ (x : Data (r + 3)), x.mem = mem → x.regs ptr = base →
      x.regs stop = base + r * count → x.regs one = 1 → x.regs (bank flag) = 1 →
      ∃ z, ExecWithin w (code link last flag) x z (cost + (2 * r + 7) * used + 2) ∧
        z.mem = final ∧ z.regs (bank flag) = answer.toNat by
    apply loop _ rfl <;> simp [initial, ptr, stop, one, bank, Fin.append_right, Fin.append_left]
  have go {x : Data (r + 3)} {b k : ℕ} (hp : x.regs ptr = b)
      (hs : x.regs stop = b + r * (k + 1)) : (Cond.lt ptr stop).Holds x := by
    change x.regs ptr < x.regs stop
    rw [hp, hs]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hr (Nat.zero_lt_succ k))
  induction chain with
  | nil =>
    intro x hm hp hs _ ok
    refine ⟨x, ExecWithin.loop_exit ?_, hm, ok⟩
    change ¬x.regs ptr < x.regs stop
    simp [hp, hs]
  | @reject base more cost mem y head no =>
    intro x hm hp hs ho _
    obtain ⟨z, block, zm, _, _, zo, bankAt⟩ :=
      RegisterLoop.visit_exec link last x base more cost hr hp hs ho
        (by simpa using fit) (hm.symm ▸ head)
    have bit := (bankAt flag).trans no
    have rejected : (Cond.lt (bank flag) one).Holds z :=
      show z.regs (Fin.castAdd 3 flag) < z.regs one from bit.symm ▸ zo.symm ▸ Nat.zero_lt_one
    let halted := z.set ptr (z.regs stop)
    have hsp : (stop : Fin (r + 3)) ≠ ptr := fun h =>
      (by decide : (1 : Fin 3) ≠ 0) (Fin.natAdd_injective _ _ h)
    have done : ¬(Cond.lt ptr stop).Holds halted := by
      change ¬Function.update z.regs ptr (z.regs stop) ptr <
        Function.update z.regs ptr (z.regs stop) stop
      rw [Function.update_self, Function.update_of_ne hsp]
      exact Nat.lt_irrefl _
    refine ⟨halted, (ExecWithin.loop_iter (go hp hs) (block.seq (ExecWithin.branch_pos rejected
      (ExecWithin.copy (B := .exact)))) (ExecWithin.loop_exit done)).mono (by
        simp
        omega), zm, ?_⟩
    have hfp : bank flag ≠ ptr := Fin.castAdd_ne_natAdd flag 0
    exact (Function.update_of_ne hfp (z.regs stop) z.regs).trans bit
  | @accept base more cost tail used mem final y answer head yes rest ih =>
    intro x hm hp hs ho _
    rw [tableEnd_succ] at fit
    obtain ⟨z, block, zm, zp, zs, zo, bankAt⟩ :=
      RegisterLoop.visit_exec link last x base more cost hr hp hs ho
        (fit.of_le (Nat.le_add_right ..)) (hm.symm ▸ head)
    have bit := (bankAt flag).trans yes
    have admitted : ¬(Cond.lt (bank flag) one).Holds z :=
      show ¬z.regs (Fin.castAdd 3 flag) < z.regs one from bit.symm ▸ zo.symm ▸ Nat.lt_irrefl 1
    obtain ⟨u, later, image, verdict⟩ :=
      ih fit z zm zp (zs.trans (hs.trans (tableEnd_succ ..))) zo bit
    refine ⟨u, (ExecWithin.loop_iter (go hp hs) (block.seq (ExecWithin.branch_neg admitted
      (Cslib.Program.ExecWithin.skip (T := 0)))) later).mono ?_, image, verdict⟩
    rw [Nat.mul_succ]
    omega

/-- A public table bound suffices even if the stopping point depends on private data.
Only the sum of costs of visited rows needs to be bounded by `budget`. -/
theorem exec_of_budget {link last : Code .exact r} {flag : Fin r}
    {base count cost used budget : ℕ} {mem final : ℕ → ℕ} {answer : Bool}
    (chain : Chain w link last flag base count cost used mem final answer)
    (work : cost ≤ budget) (fit : Fits w (base + r * count)) :
    ∃ z, ExecWithin w (code link last flag) (initial base count mem) z
        (budget + (2 * r + 7) * count + 2) ∧
      z.mem = final ∧ z.regs (bank flag) = answer.toNat := by
  have visits : used ≤ count := by
    clear work fit
    induction chain with
    | nil => exact le_rfl
    | reject => exact Nat.succ_le_succ (Nat.zero_le _)
    | accept _ _ _ ih => exact Nat.succ_le_succ ih
  have stop := fit.of_le (Nat.add_le_add_left (Nat.mul_le_mul_left r visits) base)
  obtain ⟨z, run, result⟩ := exec link last flag chain stop
  have clock := Nat.add_le_add work (Nat.mul_le_mul_left (2 * r + 7) visits)
  exact ⟨z, run.mono (Nat.add_le_add_right clock 2), result⟩

end Cslib.WordRAM.RegisterLoop.Decision
