/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Native
public import CslibFrontier.Computability.GenericRAM.SparseMemory.FromList
public import CslibFrontier.Computability.WordRAM.UniformRecord
import Mathlib.Tactic.FinCases

/-!
# One step of an exact word-RAM program given as data

A program over the exact basis is recorded as four numbers per instruction: an opcode and
three operands (`Cslib.WordRAM.Uniform.record`). The step function below reads the record at
the current label from a sparse table and executes it on a state whose registers and memory
are both sparse. Neither the program nor the number of registers enters the type of the
state, so one machine can run this step for every program.

## Main definitions

* `Cslib.WordRAM.Uniform.State` and `Cslib.WordRAM.Uniform.Result`: the sparse machine state
  and the three possible step outcomes.
* `Cslib.WordRAM.Uniform.instr` and `Cslib.WordRAM.Uniform.step`: execute a single record
  or fetch and execute from a table.
* `Cslib.WordRAM.Uniform.denote` and `Cslib.WordRAM.Uniform.denoteResult`: views of the
  state and result in the generic RAM model.
* `Cslib.WordRAM.Uniform.table` and `Cslib.WordRAM.Uniform.Holds`: the table of a
  program and its readback specification.

## Main results

* `Cslib.WordRAM.Uniform.holds_table`: the constructed table holds the program.
* `Cslib.WordRAM.Uniform.denote_step`: on a table that holds a program, the step is the step
  of the generic RAM on the translated program, including every halt and fault.
-/

@[expose] public section

namespace Cslib.WordRAM.Uniform

open GenericRAM (SparseMemory)

/-- A state whose registers and memory are sparse: the instruction label, the written
registers, the value of an absent memory cell and the written memory cells. An absent
register reads zero. -/
structure State where
  /-- The current program label. -/
  pc : ℕ
  /-- The stored registers. -/
  registers : SparseMemory ℕ ℕ
  /-- The value of an absent memory cell. -/
  defaultWord : ℕ
  /-- The stored memory cells. -/
  memory : SparseMemory ℕ ℕ

/-- Read a register. -/
def getReg (u : State) (i : ℕ) : ℕ := SparseMemory.read 0 i u.registers

/-- Replace a register. -/
def setReg (u : State) (d v : ℕ) : State :=
  { u with registers := u.registers.insert d v }

/-- Replace a memory cell. -/
def writeMem (u : State) (a v : ℕ) : State := { u with memory := u.memory.insert a v }

/-- The generic RAM state on `r` registers. -/
def denote (r : ℕ) (u : State) : GenericRAM.State Basis.exact.genericModel r :=
  ⟨u.pc, ⟨fun i => getReg u i, fun a => SparseMemory.read u.defaultWord a u.memory⟩⟩

private theorem denote_setReg (r : ℕ) (u : State) (d : Fin r) (v : ℕ) :
    denote r (setReg u d v) = ⟨u.pc, (denote r u).data.set d v⟩ := by
  have regs : (fun i : Fin r => getReg (setReg u d v) i) =
      Function.update (fun i : Fin r => getReg u i) d v := by
    funext i
    have all := congrFun (SparseMemory.read_insert 0 d.val v u.registers) i.val
    by_cases same : i = d
    · subst same
      simpa [getReg, setReg] using all
    · have apart : i.val ≠ d.val := fun h => same (Fin.ext h)
      simpa [getReg, setReg, Function.update_of_ne same, Function.update_of_ne apart] using all
  simp only [denote, GenericRAM.Data.set]
  rw [regs]
  rfl

private theorem denote_writeMem (r : ℕ) (u : State) (a v : ℕ) :
    denote r (writeMem u a v) = ⟨u.pc, (denote r u).data.write a v⟩ := by
  simp only [denote, GenericRAM.Data.write, writeMem]
  rw [SparseMemory.read_insert]
  rfl

/-- Continue, halt with a value, or fault. -/
inductive Result where
  /-- Continue the program from the given state. -/
  | next (state : State)
  /-- Halt at the given state with the returned word. -/
  | halt (state : State) (value : ℕ)
  /-- Encounter an invalid operation or instruction label. -/
  | fault

/-- The generic outcome of a result. -/
def denoteResult (r : ℕ) : Result → GenericRAM.Outcome Basis.exact.genericModel r
  | .next u => .next (denote r u)
  | .halt _ v => .halt v
  | .fault => .fault

/-- Continue at a label. -/
def goto (u : State) (pc : ℕ) : Result := .next { u with pc := pc }

/-- Store a produced value and continue at the next label; fault without a value. -/
def produce (u : State) (d : ℕ) (value : Option ℕ) : Result :=
  value.elim .fault fun v => goto (setReg u d v) (u.pc + 1)

/-- Execute one record. -/
def instr (w : ℕ) (x : Record) (u : State) : Result :=
  match x.opcode with
  | 1 => produce u x.first (Basis.exact.genericModel.checkedConstant x.second w)
  | 2 => goto (setReg u x.first (getReg u x.second)) (u.pc + 1)
  | 3 => produce u x.first (Basis.exact.genericModel.checkedOp .width (w, Fin.elim0))
  | 14 => goto (setReg u x.first
      (SparseMemory.read u.defaultWord (getReg u x.second) u.memory)) (u.pc + 1)
  | 15 => goto (writeMem u (getReg u x.first) (getReg u x.second)) (u.pc + 1)
  | 16 => goto u x.first
  | 17 => goto u (if getReg u x.first = getReg u x.second then x.third else u.pc + 1)
  | 18 => goto u (if getReg u x.first < getReg u x.second then x.third else u.pc + 1)
  | 19 => .halt u (getReg u x.first)
  | op => (untag op).elim .fault fun f => produce u x.first
      (Basis.exact.genericModel.checkedOp (.bin f)
        (w, ![getReg u x.second, getReg u x.third]))

/-- One step on a table of records keyed by label. An absent label faults. -/
def step (w : ℕ) (prog : SparseMemory ℕ Record) (u : State) : Result :=
  instr w (SparseMemory.read noRecord u.pc prog) u

/-- A table reads the program record at each label and returns `noRecord` outside the program. -/
def Holds {r : ℕ} (prog : SparseMemory ℕ Record) (p : Program .exact r) : Prop :=
  ∀ pc, SparseMemory.read noRecord pc prog = (p[pc]?.map record).getD noRecord

/-- The table of a program. -/
def table {r : ℕ} (p : Program .exact r) : SparseMemory ℕ Record :=
  SparseMemory.tabulateFrom 0 (encode p)

theorem holds_table {r : ℕ} (p : Program .exact r) : Holds (table p) p := by
  intro pc
  rw [table, SparseMemory.read_tabulateFrom, ite_eq_right (Nat.not_lt_zero _), Nat.sub_zero, encode,
    List.getD_eq_getElem?_getD, List.getElem?_map]

/-- The outcome of a data instruction: continue at a label with the new data, or fault. -/
private def advance (r pc : ℕ) :
    Option (GenericRAM.Data Basis.exact.genericModel r) →
      GenericRAM.Outcome Basis.exact.genericModel r
  | some x => .next ⟨pc, x⟩
  | none => .fault

private theorem generic_step_op {r : ℕ} (w : ℕ) (p : GenericRAM.Program Basis.exact.genericModel r)
    (s : GenericRAM.State Basis.exact.genericModel r)
    (o : GenericRAM.Op Basis.exact.genericModel r) (at_ : p[s.pc]? = some (.op o)) :
    GenericRAM.step w p s = advance r (s.pc + 1) (o.eval w s.data) := by
  simp only [GenericRAM.step, at_, ite_true]
  cases o.eval w s.data <;> rfl

private theorem denote_produce (r : ℕ) (u : State) (d : Fin r) (value : Option ℕ) :
    denoteResult r (produce u d value) =
      advance r (u.pc + 1) (value.map ((denote r u).data.set d)) := by
  cases value with
  | none => rfl
  | some v =>
    exact congrArg GenericRAM.Outcome.next (denote_setReg r { u with pc := u.pc + 1 } d v)

private theorem denote_dataInstruction {r : ℕ} (w : ℕ) (u : State) (o : Op .exact r) :
    denoteResult r (instr w (record (.op o)) u) =
      advance r (u.pc + 1) (o.toGeneric.eval w (denote r u).data) := by
  cases o with
  | const d v =>
    change _ = advance r (u.pc + 1) ((GenericRAM.Op.const d v).eval w (denote r u).data)
    rw [GenericRAM.Model.eval_const_eq_map_checkedConstant]
    exact denote_produce r u d _
  | copy d s =>
    exact congrArg GenericRAM.Outcome.next
      (denote_setReg r { u with pc := u.pc + 1 } d (getReg u s))
  | alu f d args =>
    change _ = advance r (u.pc + 1) ((GenericRAM.Op.alu f d args).eval w (denote r u).data)
    rw [GenericRAM.Model.eval_alu_eq_map_checkedOp]
    cases f with
    | width =>
      have args_eq : (denote r u).data.regs ∘ args = Fin.elim0 := funext fun i => i.elim0
      rw [args_eq]
      exact denote_produce r u d _
    | bin f =>
      have tagged : instr w (record (.op (.alu (.bin f) d args))) u =
          produce u d (Basis.exact.genericModel.checkedOp (.bin f)
            (w, ![getReg u (args (0 : Fin 2)), getReg u (args (1 : Fin 2))])) := by
        cases f <;> rfl
      have args_eq : (denote r u).data.regs ∘ args =
          ![getReg u (args (0 : Fin 2)), getReg u (args (1 : Fin 2))] := by
        funext i
        fin_cases i <;> rfl
      rw [tagged, args_eq]
      exact denote_produce r u d _
  | load d a =>
    exact congrArg GenericRAM.Outcome.next
      (denote_setReg r { u with pc := u.pc + 1 } d
        (SparseMemory.read u.defaultWord (getReg u a) u.memory))
  | store a s =>
    exact congrArg GenericRAM.Outcome.next
      (denote_writeMem r { u with pc := u.pc + 1 } (getReg u a) (getReg u s))

/-- **The step on records is the generic step.** On a table that holds the records of a
program over the exact basis, one step denotes the step of the generic RAM on the
translated program from the denoted state, with every continuation, halt and fault. -/
theorem denote_step {r : ℕ} (w : ℕ) (p : Program .exact r) (prog : SparseMemory ℕ Record)
    (holds : Holds prog p) (u : State) :
    denoteResult r (step w prog u) = GenericRAM.step w p.toGeneric (denote r u) := by
  have here := holds u.pc
  have there : p.toGeneric[(denote r u).pc]? = p[u.pc]?.map Instr.toGeneric :=
    List.getElem?_map ..
  unfold step
  rw [here]
  cases at_ : p[u.pc]? with
  | none =>
    rw [at_] at there
    simp only [GenericRAM.step, there, ite_true]
    rfl
  | some i =>
    rw [at_, Option.map_some] at there
    simp only [Option.map_some, Option.getD_some]
    cases i with
    | op o =>
      rw [generic_step_op w p.toGeneric (denote r u) o.toGeneric there]
      exact denote_dataInstruction w u o
    | jump t =>
      simp only [GenericRAM.step, there, ite_true]
      rfl
    | branch c t =>
      simp only [GenericRAM.step, there, ite_true]
      cases c with
      | eq i j =>
        change denoteResult r (goto u (if getReg u i = getReg u j then t else u.pc + 1)) =
          GenericRAM.Outcome.next ⟨if decide (getReg u i = getReg u j) = true then t
            else u.pc + 1, (denote r u).data⟩
        by_cases same : getReg u i = getReg u j <;> simp only [same, ite_true, ite_false,
          decide_true, decide_false, Bool.false_eq_true] <;> rfl
      | lt i j =>
        change denoteResult r (goto u (if getReg u i < getReg u j then t else u.pc + 1)) =
          GenericRAM.Outcome.next ⟨if decide (getReg u i < getReg u j) = true then t
            else u.pc + 1, (denote r u).data⟩
        by_cases less : getReg u i < getReg u j <;> simp only [less, ite_true, ite_false,
          decide_true, decide_false, Bool.false_eq_true] <;> rfl
    | halt i =>
      simp only [GenericRAM.step, there, ite_true]
      rfl
    | rand d s =>
      simp only [GenericRAM.step, there, ite_true]
      rfl

end Cslib.WordRAM.Uniform
