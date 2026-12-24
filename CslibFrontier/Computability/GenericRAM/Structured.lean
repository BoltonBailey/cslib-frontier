/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Defs
public import CslibFrontier.Computability.Program.Assemble

/-!
# Structured Generic RAM programs

`Code` uses the shared structured control flow and its exact costs. A test has a true
outcome and a false outcome. A fault cannot justify either branch. Assembly reuses the
shared assembler and keeps the executed instruction count once the code labels fit.

## Main definitions

* `Code`: shared statements specialized to Generic RAM instructions and tests.
* `Code.program`: assemble a statement and append a halt.

## Main results

* `Exec.runs_program`: the assembled statement reaches its halt at the structured cost.
* `Exec.executes`: executing the halt adds one instruction.
* `Exec.mem_eq_of_no_store`: a statement with no stores preserves memory.
-/

public section

namespace Cslib.GenericRAM

variable {M : Model} {r : ℕ}

/-- The Generic RAM data semantics for shared structured programs. -/
abbrev instructionSet (k : M.Config) (r : ℕ) : Cslib.Program.InstructionSet where
  Data := Data M r
  Op := Op M r
  Test := Cond M r
  eval o x := o.eval k x
  Holds t x := t.eval k x = some true
  Rejects t x := t.eval k x = some false
  rejects_not_holds := by
    intro t x hf ht
    cases hf.symm.trans ht

/-- Structured statements with the Generic RAM's data instructions and tests. -/
abbrev Code (M : Model) (r : ℕ) := Cslib.Program.Code (Op M r) (Cond M r)

/-- Successful structured execution, with the exact assembled instruction count. -/
abbrev Exec (k : M.Config) (c : Code M r) :=
  Cslib.Program.Exec (instructionSet k r) c

/-- Successful structured execution within an instruction budget. -/
abbrev ExecWithin (k : M.Config) (c : Code M r) :=
  Cslib.Program.ExecWithin (instructionSet k r) c

private def TargetsWithin (limit : ℕ) : Instr M r → Prop
  | .jump target | .branch _ target => target ≤ limit
  | _ => True

private theorem TargetsWithin.mono {a b : ℕ} {i : Instr M r} (h : TargetsWithin a i)
    (hab : a ≤ b) : TargetsWithin b i := by
  cases i with
  | jump _ | branch _ _ => exact Nat.le_trans h hab
  | op _ | halt _ => trivial

private abbrev flatMachine (k : M.Config) : Cslib.Program.FlatMachine (instructionSet (M := M) k r)
    where
  Instr := Instr M r
  op := .op
  goto := .jump
  jumpIf := .branch
  Step p s t :=
    (∀ i ≤ p.length, M.validPC k i = true) →
    (∀ i ∈ p, TargetsWithin p.length i) →
    Next k p ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  step_op := by
    intro p pc o x y hp ho hpc _
    have h := (List.getElem?_eq_some_iff.mp hp).1
    have hhere : M.validPC k pc = true := hpc pc h.le
    change o.eval k x = some y at ho
    simp [Next, step, hhere, hp, ho, Outcome.continue, hpc (pc + 1) h]
  step_goto := by
    intro p pc label x hp hpc hj
    have h := (List.getElem?_eq_some_iff.mp hp).1
    have hhere : M.validPC k pc = true := hpc pc h.le
    have hl : label ≤ p.length := hj _ (List.mem_of_getElem? hp)
    simp [Next, step, hhere, hp, Outcome.continue, hpc label hl]
  step_jumpIf_pos := by
    intro p pc label t x hp ht hpc hj
    have h := (List.getElem?_eq_some_iff.mp hp).1
    have hhere : M.validPC k pc = true := hpc pc h.le
    have hl : label ≤ p.length := hj _ (List.mem_of_getElem? hp)
    change t.eval k x = some true at ht
    simp [Next, step, hhere, hp, ht, Outcome.continue, hpc label hl]
  step_jumpIf_neg := by
    intro p pc label t x hp ht hpc _
    have h := (List.getElem?_eq_some_iff.mp hp).1
    have hhere : M.validPC k pc = true := hpc pc h.le
    change t.eval k x = some false at ht
    simp [Next, step, hhere, hp, ht, Outcome.continue, hpc (pc + 1) h]

private abbrev assembleIS (M : Model) (r : ℕ) : Cslib.Program.InstructionSet where
  Data := Unit
  Op := Op M r
  Test := Cond M r
  eval _ _ := none
  Holds _ _ := False

private abbrev assembleMachine (M : Model) (r : ℕ) :
    Cslib.Program.FlatMachine (assembleIS M r) where
  Instr := Instr M r
  op := .op
  goto := .jump
  jumpIf := .branch
  Step _ _ _ := True
  step_op _ _ := trivial
  step_goto _ := trivial
  step_jumpIf_pos _ _ := trivial
  step_jumpIf_neg _ _ := trivial

/-- Assemble at a specified instruction label, independently of the execution configuration. -/
def Code.assemble (c : Code M r) (pc : ℕ) : Program M r :=
  Cslib.Program.Code.assemble (assembleMachine M r) c pc

private theorem Code.assemble_eq_flatMachine (c : Code M r) (pc : ℕ) (k : M.Config) :
    c.assemble pc = Cslib.Program.Code.assemble (flatMachine k) c pc := by
  induction c generalizing pc <;> simp_all [Code.assemble, Cslib.Program.Code.assemble]

@[simp] theorem Code.length_assemble (c : Code M r) (pc : ℕ) :
    (c.assemble pc).length = c.size := by
  unfold Code.assemble
  apply Cslib.Program.Code.length_assemble

/-- Assemble at label zero and append a halt returning the given register. -/
@[expose] def Code.program (c : Code M r) (out : Fin r) : Program M r :=
  c.assemble 0 ++ [.halt out]

/-- If jumps, tests, and halt satisfy `P`, then all instructions in `c.program out` satisfy `P`
exactly when the emissions of `c`'s primitive operations do. -/
theorem Code.forall_mem_program_iff (c : Code M r) (out : Fin r) (P : Instr M r → Prop)
    (hjump : ∀ l, P (.jump l)) (hbranch : ∀ t l, P (.branch t l)) (hhalt : P (.halt out)) :
    (∀ i ∈ c.program out, P i) ↔ ∀ o ∈ c.ops, P (.op o) := by
  simp only [Code.program, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq,
    hhalt, and_true]
  exact Cslib.Program.Code.forall_mem_assemble_iff (assembleMachine M r) c 0 P hjump hbranch

private theorem Code.targets_assemble (c : Code M r) (pc : ℕ)
    {i : Instr M r} (hi : i ∈ c.assemble pc) : TargetsWithin (pc + c.size) i := by
  induction c generalizing pc with
  | skip => simp [Code.assemble, Cslib.Program.Code.assemble] at hi
  | op o =>
    have he : i = .op o := by simpa [Code.assemble, Cslib.Program.Code.assemble] using hi
    subst i
    trivial
  | seq c d hc hd =>
    simp only [Code.assemble, Cslib.Program.Code.assemble, List.mem_append] at hi
    rcases hi with hi | hi
    · exact (hc _ hi).mono (by simp)
    · simpa only [Cslib.Program.Code.size, Nat.add_assoc] using hd _ hi
  | branch t pos neg hpos hneg =>
    simp only [Code.assemble, Cslib.Program.Code.assemble, List.mem_cons, List.mem_append] at hi
    rcases hi with (rfl | hn) | rfl | hp
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · exact (hneg _ hn).mono (by simp only [Cslib.Program.Code.size]; omega)
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · exact (hpos _ hp).mono (by simp only [Cslib.Program.Code.size]; omega)
  | loop t body ih =>
    simp only [Code.assemble, Cslib.Program.Code.assemble, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl | hb) | rfl
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · exact (ih _ hb).mono (by simp only [Cslib.Program.Code.size]; omega)
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
  | loopUntil t body ih =>
    simp only [Code.assemble, Cslib.Program.Code.assemble, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | hb) | rfl
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega
    · exact (ih _ hb).mono (by simp only [Cslib.Program.Code.size]; omega)
    · simp only [TargetsWithin, Cslib.Program.Code.size]; omega

private theorem Next.append {k : M.Config} {p : Program M r} {s t : State M r}
    (h : Next k p s t) (post : Program M r) : Next k (p ++ post) s t := by
  unfold Next step at h ⊢
  split at h
  · next hpc =>
    have hfetch : s.pc < p.length := by
      by_contra! hfetch
      rw [List.getElem?_eq_none hfetch] at h
      cases h
    rw [ite_eq_left hpc, List.getElem?_append_left hfetch]
    exact h
  · cases h

/-- Execute the assembled code up to its halt, using exactly the structured instruction count.
The valid label range ends at the halt itself. -/
theorem Exec.runs_program {k : M.Config} {c : Code M r} {x y : Data M r} {n : ℕ}
    (h : Exec k c x y n) (out : Fin r) (hpc : ∀ i ≤ c.size, M.validPC k i = true) :
    Runs k (c.program out) ⟨0, x⟩ ⟨c.size, y⟩ n := by
  have run := Cslib.Program.Exec.runs (flatMachine k) h [] []
  simp only [List.length_nil, Nat.zero_add, List.nil_append, List.append_nil] at run
  rw [← c.assemble_eq_flatMachine 0 k] at run
  change Relation.RelatesInSteps
    (fun s t : ℕ × Data M r =>
      (∀ i ≤ (c.assemble 0).length, M.validPC k i = true) →
      (∀ i ∈ c.assemble 0, TargetsWithin (c.assemble 0).length i) →
      Next k (c.assemble 0) ⟨s.1, s.2⟩ ⟨t.1, t.2⟩)
    (0, x) (c.size, y) n at run
  have hj : ∀ i ∈ c.assemble 0, TargetsWithin (c.assemble 0).length i := by
    intro i hi
    simpa only [Code.length_assemble, Nat.zero_add] using c.targets_assemble 0 hi
  exact run.map (fun s : ℕ × Data M r => (⟨s.1, s.2⟩ : State M r))
    (fun _ _ hstep => (hstep (by simpa only [Code.length_assemble] using hpc) hj).append _)

/-- The final instruction of a compiled program returns the chosen register when admissible. -/
theorem Code.step_halt (c : Code M r) {k : M.Config} (out : Fin r) (x : Data M r)
    (hpc : M.validPC k c.size = true) (hvalue : M.validMove k (x.regs out) = true) :
    step k (c.program out) ⟨c.size, x⟩ = .halt (x.regs out) := by
  have hp : (c.program out)[c.size]? = some (.halt out) := by
    simp [Code.program]
  simp [step, hpc, hp, hvalue]

/-- The compiled program returns the final register value, charging one more step for halt. -/
theorem Exec.executes {k : M.Config} {c : Code M r} {x y : Data M r} {n : ℕ}
    (h : Exec k c x y n) (out : Fin r) (hpc : ∀ i ≤ c.size, M.validPC k i = true)
    (hvalue : M.validMove k (y.regs out) = true) :
    Executes k (c.program out) ⟨0, x⟩ (y.regs out) (n + 1) :=
  Executes.of_runs (h.runs_program out hpc) (.halt (c.step_halt out y (hpc _ le_rfl) hvalue))

/-- A load updates the destination register and preserves memory. -/
theorem Exec.load {k : M.Config} {x : Data M r} {dst addr : Fin r} {a : M.Address}
    (ha : M.address k (x.regs addr) = some a) (hv : M.validMove k (x.mem a) = true) :
    Exec k (.op (.load dst addr)) x (x.set dst (x.mem a)) 1 :=
  .op (by simp [Op.eval, ha, Data.move, hv])

/-- A store writes the addressed cell, leaving registers and other cells alone. -/
theorem Exec.store {k : M.Config} {x : Data M r} {addr src : Fin r} {a : M.Address}
    (ha : M.address k (x.regs addr) = some a) (hv : M.validMove k (x.regs src) = true) :
    Exec k (.op (.store addr src)) x (x.write a (x.regs src)) 1 :=
  .op (by simp [Op.eval, ha, hv])

private theorem Data.mem_eq_of_put {k : M.Config} {x y : Data M r} {i : Fin r} {v : M.Value}
    (h : x.put k i v = some y) : y.mem = x.mem := by
  unfold Data.put at h
  split at h
  · cases h
    rfl
  · cases h

private theorem Data.mem_eq_of_move {k : M.Config} {x y : Data M r} {i : Fin r} {v : M.Value}
    (h : x.move k i v = some y) : y.mem = x.mem := by
  unfold Data.move at h
  split at h
  · cases h
    rfl
  · cases h

/-- Structured code with no store instruction preserves the whole memory. -/
theorem Exec.mem_eq_of_no_store {k : M.Config} {c : Code M r} {x y : Data M r} {n : ℕ}
    (h : Exec k c x y n) (hs : ∀ a b, Op.store a b ∉ c.ops) : y.mem = x.mem := by
  refine Cslib.Program.Exec.invariant_ops (I := instructionSet k r)
    (fun z : Data M r => z.mem = x.mem) h ?_ rfl
  intro o ho z z' he hz
  refine Eq.trans ?_ hz
  change o.eval k z = some z' at he
  cases o with
  | const d c =>
    obtain ⟨v, _, hp⟩ := Option.bind_eq_some_iff.mp he
    exact Data.mem_eq_of_put hp
  | copy d s => exact Data.mem_eq_of_move he
  | alu f d args =>
    obtain ⟨v, _, hp⟩ := Option.bind_eq_some_iff.mp he
    exact Data.mem_eq_of_put hp
  | load d a =>
    obtain ⟨u, _, hm⟩ := Option.bind_eq_some_iff.mp he
    exact Data.mem_eq_of_move hm
  | store a b => exact (hs a b ho).elim

end Cslib.GenericRAM
