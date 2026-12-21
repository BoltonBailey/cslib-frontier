/-
Copyright (c) 2026 lean-trominoes contributors, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate (based on edemaine/lean-trominoes @6d5b36c1)

public import CslibFrontier.Computability.Program.Assemble
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Computability.Program.Contains

/-!
# Compiling structured word-RAM programs

A structured program (`Cslib.WordRAM.Code`) assembles into a flat program
(`Cslib.WordRAM.Code.assemble`) whose conditionals and loops become branches and jumps to
absolute instruction indices:

* `branch c pos neg` at `pc` becomes a branch on `c` to `pos`, then `neg`, then a jump past `pos`;
* `loop c body` at `pc` becomes a branch on `c` to `body`, a jump past the loop, `body`, and a
  jump back to the branch.

`Code.assemble` specializes the generic assembler with `flatMachine`. It emits one data
instruction or random draw for each primitive operation.

Every structured execution is a run of the assembled program with exactly the same number of
instructions (`Cslib.WordRAM.Exec.runs`). A complete program ends with a `halt`
(`Cslib.WordRAM.Code.program`), so a structured proof that a program answers a question
(`Cslib.WordRAM.Code.Answers`) gives a flat program that answers it with one more instruction
(`Cslib.WordRAM.Code.Answers.program`), and a uniform decision procedure
(`Cslib.WordRAM.Code.decidesInTime_program`, `Cslib.WordRAM.UniformDecidableInTime.of_code`).

## Main definitions

* `Cslib.WordRAM.Code.assemble`, `Cslib.WordRAM.Code.program`: assembly at a given position, and
  the complete program halting with a given register.
* `Cslib.WordRAM.Program.Contains`: a program contains another at a given position.
* `Cslib.WordRAM.Code.Answers`: a structured program answers a question in a register.

## Main results

* `Cslib.WordRAM.Exec.runs`: structured executions are runs of the assembled program with the
  same instruction count.
* `Cslib.WordRAM.Exec.executes`: a structured execution followed by `halt` is a halting run.
* `Cslib.WordRAM.Code.decidesInTime_program`, `Cslib.WordRAM.UniformDecidableInTime.of_code`:
  structured decision procedures are uniform deciders. Width-indexed code with a uniform size bound
  gives `Cslib.WordRAM.DecidableInTime.of_code`.
* `Cslib.WordRAM.Code.not_readsWidth_program`: a compiled program reads the word size only if the
  structured program does.
* `Cslib.WordRAM.Code.isRandFree_assemble`, `Cslib.WordRAM.Code.isRandFree_program`: assembly and
  program compilation preserve `IsRandFree`.

## References

* [MIT–ULB CompGeom Group, *Undecidability of tiling with a tromino*][Tromino2025]; the assembly
  and its exact-cost correctness are adapted from its accompanying Lean formalization.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-! ## Assembly -/

/-- WordRAM instructions and deterministic step laws for generic assembly. -/
abbrev flatMachine (w : ℕ) (B : Basis) (r : ℕ) :
    Cslib.Program.FlatMachine (instructionSet w B r) where
  Instr := Instr B r
  op
    | .inl op => .op op
    | .inr (dst, src) => .rand dst src
  goto := .jump
  jumpIf := .branch
  Step p s t := Next w p ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  step_op := by
    intro p pc op x y hp h
    cases op with
    | inl op => exact step_op (s := ⟨pc, x⟩) hp h
    | inr regs => cases h
  step_goto hp := step_jump hp
  step_jumpIf_pos := by
    intro p pc target cond x hp h
    change cond.Holds x at h
    simpa only [Next, h, ↓reduceIte] using step_branch (w := w) (s := ⟨pc, x⟩) hp
  step_jumpIf_neg := by
    intro p pc target cond x hp h
    change ¬cond.Holds x at h
    simpa only [Next, h, ↓reduceIte] using step_branch (w := w) (s := ⟨pc, x⟩) hp

/-- Assemble shared structured Word-RAM code to be placed at instruction index `pc`. -/
def Code.assemble (c : Code B r) (pc : ℕ) : Program B r :=
  Cslib.Program.Code.assemble (flatMachine 0 B r) c pc

/-- Assembly uses the same instruction list at every word width. -/
theorem Code.assemble_width (w : ℕ) (c : Code B r) (pc : ℕ) :
    Cslib.Program.Code.assemble (flatMachine w B r) c pc = c.assemble pc := by
  induction c generalizing pc <;> simp_all [Code.assemble, Cslib.Program.Code.assemble, flatMachine]

/-- Assembling a structured program at any base gives its compiled size. -/
@[simp] theorem Code.length_assemble (c : Code B r) (pc : ℕ) :
    (c.assemble pc).length = c.size := Cslib.Program.Code.length_assemble _ _ _

/-- The complete program: the assembled structured program followed by `halt out`. -/
def Code.program (c : Code B r) (out : Fin r) : Program B r := c.assemble 0 ++ [.halt out]

/-- `p` contains the program `q` starting at instruction index `base`. -/
def Program.Contains (p : Program B r) (base : ℕ) (q : Program B r) : Prop :=
  Cslib.Program.Contains p base q

namespace Program.Contains

variable {p q q₁ q₂ : Program B r} {base : ℕ}

/-- Every program contains itself starting at instruction index `0`. -/
theorem self (p : Program B r) : p.Contains 0 p := ⟨[], [], by simp, rfl⟩

/-- If `p` contains `q₁ ++ q₂` at `base`, then `p` contains `q₁` at `base`. -/
theorem append_left (h : p.Contains base (q₁ ++ q₂)) : p.Contains base q₁ :=
  Cslib.Program.Contains.append_left h

/-- If `p` contains `q₁ ++ q₂` at `base`, then `p` contains `q₂` at `base + q₁.length`. -/
theorem append_right (h : p.Contains base (q₁ ++ q₂)) : p.Contains (base + q₁.length) q₂ :=
  Cslib.Program.Contains.append_right h

/-- If `p` contains `i :: q` at `base`, then `p` contains `q` at `base + 1`. -/
theorem cons_tail {i : Instr B r} (h : p.Contains base (i :: q)) : p.Contains (base + 1) q :=
  Cslib.Program.Contains.cons_tail h

/-- Indexing into `p` at `base + k` for `k < q.length` agrees with indexing into `q` at `k`. -/
theorem getElem? (h : p.Contains base q) {k : ℕ} (hk : k < q.length) :
    p[base + k]? = q[k]? :=
  Cslib.Program.Contains.fetch h k hk

/-- If `p` contains `i :: q` at `base`, then instruction `base` of `p` is `i`. -/
theorem head {i : Instr B r} (h : p.Contains base (i :: q)) : p[base]? = some i :=
  Cslib.Program.Contains.head h

end Program.Contains

/-! ## Correctness of assembly -/

section Runs

variable {w : ℕ} {p : Program B r} {x : Data r} {pc : ℕ}

/-- **Assembly is correct.** A structured execution is a run of any program containing the
assembled structured program, from its first instruction to the instruction after it, with
exactly the same number of instructions. -/
theorem Exec.runs {c : Code B r} {y : Data r} {n : ℕ} (h : Exec w c x y n)
    (hp : p.Contains pc (c.assemble pc)) : Runs w p ⟨pc, x⟩ ⟨pc + c.size, y⟩ n := by
  obtain ⟨pre, post, rfl, rfl⟩ := hp
  have run := Cslib.Program.Exec.runs (flatMachine w B r) h pre post
  rw [Code.assemble_width] at run
  exact run.map (r' := Next w (pre ++ c.assemble pre.length ++ post))
    (fun s : ℕ × Data r => (⟨s.1, s.2⟩ : State r)) (fun _ _ hstep => hstep)

/-- A structured execution followed by `halt out` is a halting run of the complete program, with
one more instruction. -/
theorem Exec.executes {c : Code B r} {y : Data r} {n : ℕ} (h : Exec w c x y n) (out : Fin r) :
    Executes w (c.program out) ⟨0, x⟩ (y.regs out) (n + 1) := by
  have hr := h.runs (pc := 0) (p := c.program out) (Program.Contains.self _).append_left
  have hh : step w (c.program out) ⟨0 + c.size, y⟩ = .halt (y.regs out) :=
    step_halt (by simp [Code.program])
  exact Executes.of_runs hr (Executes.halt hh)

end Runs

/-! ## Answering questions with structured programs -/

/-- The structured program `c`, run at word size `w` from the initial data on `input`, leaves
the answer to `b` in register `out` within `time` instructions: `1` if `b` holds and `0`
otherwise. -/
def Code.Answers (c : Code B r) (out : Fin r) (w : ℕ) (input : List ℕ) (b : Prop) (time : ℕ) :
    Prop :=
  ∃ y, ExecWithin w c (.init input) y time ∧ y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ b)

/-- A structured program that answers a question gives a flat program that answers it, with one
more instruction for the final `halt`. -/
theorem Code.Answers.program {c : Code B r} {out : Fin r} {w : ℕ} {input : List ℕ} {b : Prop}
    {time : ℕ} (h : c.Answers out w input b time) : (c.program out).Answers w input b (time + 1) :=
  let ⟨y, ⟨n, hn, he⟩, hv⟩ := h
  ⟨y.regs out, n + 1, he.executes out, Nat.add_le_add_right hn 1, hv⟩

/-- Structured answers give a fixed-program decision certificate, charging the final halt. -/
theorem Code.decidesInTime_program {α : Type*} {encode : ℕ → α → List ℕ} {A : Set α}
    {time : α → ℕ → ℕ} {allowed : α → ℕ → Prop} (c : Code B r) (out : Fin r)
    (h : ∀ a w, allowed a w → InputFits w (encode w a) →
      c.Answers out w (encode w a) (a ∈ A) (time a w)) :
    (c.program out).DecidesInTime encode A (fun a w => time a w + 1) allowed :=
  fun a w hw hi => (h a w hw hi).program

/-- Structured decision procedures are uniform deciders. -/
theorem UniformDecidableInTime.of_code {α : Type*} {encode : ℕ → α → List ℕ} {A : Set α}
    {time : α → ℕ → ℕ} {allowed : α → ℕ → Prop} (c : Code B r) (out : Fin r)
    (hadmit : InputAdmissible encode allowed)
    (h : ∀ a w, allowed a w → InputFits w (encode w a) →
      c.Answers out w (encode w a) (a ∈ A) (time a w)) :
    UniformDecidableInTime B A encode (fun a w => time a w + 1) allowed :=
  ⟨r, c.program out, c.decidesInTime_program out h, hadmit⟩

/-- Structured families with bounded compiled code give nonuniform deciders. -/
theorem DecidableInTime.of_code {α : Type*} {encode : ℕ → α → List ℕ} {A : Set α}
    {time : α → ℕ → ℕ} {allowed : α → ℕ → Prop} (c : ℕ → Code B r) (out : Fin r)
    (hc : ∃ L, ∀ w, (c w).size ≤ L)
    (hadmit : InputAdmissible encode allowed)
    (h : ∀ a w, allowed a w → InputFits w (encode w a) →
      (c w).Answers out w (encode w a) (a ∈ A) (time a w)) :
    DecidableInTime B A encode (fun a w => time a w + 1) allowed :=
  let ⟨L, hL⟩ := hc
  ⟨r, (fun w => (c w).program out), ⟨L + 1, fun w => by
    simpa only [Code.program, List.length_append, Code.length_assemble,
      List.length_cons, List.length_nil] using Nat.add_le_add_right (hL w) 1⟩,
    (fun a w hw hi => (h a w hw hi).program), hadmit⟩

/-! ## Static instruction properties -/

/-- A compiled program reads the word size only if the structured program does. -/
theorem Code.not_readsWidth_program {c : Code B r} (hc : ¬c.ReadsWidth) (out : Fin r) :
    ¬(c.program out).ReadsWidth := by
  have ops : ∀ o ∈ c.ops, ¬((flatMachine 0 B r).op o).ReadsWidth := by
    induction c <;> simp_all [Code.ReadsWidth, List.mem_append, forall_and, or_imp,
      Instr.ReadsWidth]
  have noWidth := (Cslib.Program.Code.forall_mem_assemble_iff (flatMachine 0 B r) c 0
    (fun i => ¬i.ReadsWidth) (fun _ => id) (fun _ _ => id)).2 ops
  rintro ⟨i, hi, hr⟩
  rcases List.mem_append.1 hi with hi | hi
  · exact noWidth _ hi hr
  · obtain rfl := List.mem_singleton.1 hi
    exact hr

/-- Assembling a structured program produces a `rand`-free flat program if and only if the
structured program is `rand`-free. -/
@[simp]
theorem Code.isRandFree_assemble {c : Code B r} {pc : ℕ} :
    (c.assemble pc).IsRandFree ↔ c.IsRandFree := by
  change (∀ i ∈ c.assemble pc, i.IsRandFree) ↔ _
  rw [Code.assemble, Cslib.Program.Code.forall_mem_assemble_iff (flatMachine 0 B r) c pc _
    (fun _ => trivial) (fun _ _ => trivial)]
  induction c <;> simp_all [Code.IsRandFree, List.mem_append, forall_and, or_imp,
    Instr.IsRandFree]

/-- A compiled complete program is `rand`-free if and only if the structured program is
`rand`-free. -/
@[simp]
theorem Code.isRandFree_program {c : Code B r} {out : Fin r} :
    (c.program out).IsRandFree ↔ c.IsRandFree := by
  simpa [Code.program, Program.IsRandFree, List.mem_append, or_imp, forall_and, Instr.IsRandFree]
    using (c.isRandFree_assemble (pc := 0))

end Cslib.WordRAM

end
