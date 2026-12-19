/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Assemble
public import CslibFrontier.Computability.Program.Map
public import CslibFrontier.Computability.WordRAM.AddressSpace.Defs

/-!
# Structured control flow for address-space-based word RAMs

This module instantiates `Cslib.Program.Code` with primitive address-space-machine atoms
(`Cslib.WordRAM.AddressSpace.Atom`, covering flat data operations and random sampling) and register
comparisons (`Cslib.WordRAM.Cond`). Assembly
(`Cslib.WordRAM.AddressSpace.Code.assemble`) and syntax translations
(`Cslib.WordRAM.AddressSpace.Code.mapPort`, `Cslib.WordRAM.AddressSpace.Code.weaken`,
`Cslib.WordRAM.AddressSpace.Code.mapSimulates`) delegate directly to `Cslib.Program.Code.assemble`
and `Cslib.Program.Code.map` without duplicating the structured syntax tree or layout logic.

Deterministic `rand`-free programs reuse `Cslib.Program.Exec` via
`Cslib.WordRAM.AddressSpace.instructionSet` and `Cslib.WordRAM.AddressSpace.flatMachine`, and are
verified compositionally with `Cslib.WordRAM.AddressSpace.CodeExecPeak`, matching the exact branch
and loop instruction layout of `Cslib.Program.Code.assemble` while tracking step bounds and
per-address-space peak frontiers.

This module is original infrastructure for tracking issue `#13293` and stays independent of
`Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Atom`, `Cslib.WordRAM.AddressSpace.Atom.ReadsWidth`,
  `Cslib.WordRAM.AddressSpace.Atom.toInstr`, `Cslib.WordRAM.AddressSpace.Atom.mapPort`,
  `Cslib.WordRAM.AddressSpace.Atom.weaken`, `Cslib.WordRAM.AddressSpace.Atom.mapSimulates`:
  primitive non-control address space instructions, width-read predicate, and translations.
* `Cslib.WordRAM.AddressSpace.Code`, `Cslib.WordRAM.AddressSpace.Code.ReadsWidth`: structured
  address space programs as an abbreviation for `Cslib.Program.Code` and their width-read predicate.
* `Cslib.WordRAM.AddressSpace.instructionSet`, `Cslib.WordRAM.AddressSpace.flatMachine`:
  deterministic adapters into `Cslib.Program.InstructionSet` and `Cslib.Program.FlatMachine`.
* `Cslib.WordRAM.AddressSpace.Code.assemble`, `Cslib.WordRAM.AddressSpace.Code.program`: assembly
  via `Cslib.Program.Code.assemble` on a syntax-only `Cslib.Program.FlatMachine` and complete
  program emission ending with `Instr.halt`.
* `Cslib.WordRAM.AddressSpace.Code.mapPort`, `Cslib.WordRAM.AddressSpace.Code.weaken`,
  `Cslib.WordRAM.AddressSpace.Code.mapSimulates`: port reindexing, capability weakening, and basis
  translation defined through `Cslib.Program.Code.map`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak`, `Cslib.WordRAM.AddressSpace.CodeExec`: compositional
  big-step deterministic structured execution tracking step bounds and per-address-space peak
  frontiers.

## Main results

* `Cslib.WordRAM.AddressSpace.Code.length_assemble`,
  `Cslib.WordRAM.AddressSpace.Code.assemble_eq_flatMachine`,
  `Cslib.WordRAM.AddressSpace.Code.assemble_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Code.program_mapSimulates`: assembled length equality, agreement with
  `Cslib.Program.Code.assemble` on `flatMachine w σ B r`, and commutation with basis simulation.
* `Cslib.WordRAM.AddressSpace.Code.readsWidth_assemble`,
  `Cslib.WordRAM.AddressSpace.Code.readsWidth_program`,
  `Cslib.WordRAM.AddressSpace.Atom.readsWidth_of_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Code.readsWidth_of_mapSimulates`: preservation of CPU-register-width
  reads across assembly and reflection along `Basis.Simulates`.
* `Cslib.WordRAM.AddressSpace.contains_seq_right`,
  `Cslib.WordRAM.AddressSpace.contains_branch_jump`,
  `Cslib.WordRAM.AddressSpace.contains_branch_pos`,
  `Cslib.WordRAM.AddressSpace.contains_loop_body`,
  `Cslib.WordRAM.AddressSpace.contains_loop_back`,
  `Cslib.WordRAM.AddressSpace.contains_loopUntil_back`: assembled-block layout projection lemmas.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.op_grow`: single-step forward rule for `Op.grow` with
  exact post-grow peak frontiers.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.frontier_le`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.frontier_eq`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.exists_post`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.post_bounded`: final-frontier dominance, frontier
  invariance on non-growable non-shrinkable ports, non-vacuity of postconditions, and boundedness
  preservation on `CodeExecPeak`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.assemble_sound`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.program_halts`,
  `Cslib.WordRAM.AddressSpace.DetReach.of_codeExecPeak`: sound embedding into any containing flat
  program with continuation composition, specialization to `Code.program`, and extraction of an
  exact-length `DetReach` trace.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.loop_invariant`: decreasing-measure `while`-loop rule
  with a per-address-space peak frontier bound checked when exiting immediately from the initial
  state.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.map`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.weaken`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.mapSimulates`: zero-overhead transport along atom,
  condition, state, and peak-frontier maps, specialized to pointwise `≤` on `AddressSpaceSig` and
  `Basis.Simulates`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_program_exec`: lifting `Cslib.Program.Exec`
  derivations for programs syntactically free of `Op.grow` (with `Atom.rand` excluded whenever
  executed by `instructionSet.eval`) into `CodeExecPeak` with exact initial peak frontiers.
-/

public section

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ σ₁ σ₂ : AddressSpaceSig ι} {B B' : Basis} {r : ℕ}

/-! ## Primitive atoms and structured syntax -/

/-- Primitive non-control instructions embedded inside `Cslib.Program.Code`. -/
inductive Atom {ι : Type*} (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) where
  /-- Execute a flat data instruction. -/
  | op (o : Op σ B r)
  /-- Sample uniformly from `[0, regs src]` into register `dst` under randomized semantics. -/
  | rand (dst src : Fin r)

namespace Atom

/-- The primitive atom reads the CPU register width `w`. -/
@[expose] def ReadsWidth : Atom σ B r → Prop
  | .op o => o.ReadsWidth
  | _ => False

/-- Decidability of `Atom.ReadsWidth`. -/
instance : DecidablePred (ReadsWidth (σ := σ) (B := B) (r := r)) := fun a =>
  match a with
  | .op o => inferInstanceAs (Decidable o.ReadsWidth)
  | .rand .. => isFalse id

/-- Lower a primitive atom to its flat `Instr`. -/
@[expose] def toInstr : Atom σ B r → Instr σ B r
  | .op o => .op o
  | .rand dst src => .rand dst src

/-- Reindex the address space ports referenced by a primitive structured atom along `f`. -/
@[expose] def mapPort {ι₁ : Type*} {ι₂ : Type*}
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂}
    (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i)) : Atom σ₁ B r → Atom σ₂ B r
  | .op o => .op (o.mapPort f hle)
  | .rand dst src => .rand dst src

/-- Weaken the address space capability signature of a primitive atom along `hσ`. -/
@[expose] def weaken (hσ : σ₁ ≤ σ₂) (a : Atom σ₁ B r) : Atom σ₂ B r :=
  a.mapPort id hσ

/-- Translate basis operations inside a primitive atom along basis simulation `φ`. -/
@[expose] def mapSimulates (φ : B.Simulates B') : Atom σ B r → Atom σ B' r
  | .op o => .op (o.mapSimulates φ)
  | .rand dst src => .rand dst src

/-- An atom translated along a simulation reads the CPU word width only if the original atom
does. -/
theorem readsWidth_of_mapSimulates (φ : B.Simulates B') {a : Atom σ B r}
    (h : (a.mapSimulates φ).ReadsWidth) : a.ReadsWidth := by
  cases a with
  | op o => exact Op.readsWidth_of_mapSimulates φ h
  | rand => exact h

end Atom

/-- Structured address-space-machine programs reusing `Cslib.Program.Code`. -/
abbrev Code {ι : Type*} (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) :=
  Cslib.Program.Code (Atom σ B r) (Cond r)

namespace Code

/-- Empty structured program emitting zero instructions. -/
@[match_pattern] abbrev skip : Code σ B r := Cslib.Program.Code.skip

/-- Execute a single flat data instruction `o`. -/
@[match_pattern] abbrev op (o : Op σ B r) : Code σ B r := Cslib.Program.Code.op (.op o)

/-- Sample uniformly from `[0, regs src]` into register `dst` under randomized semantics. -/
@[match_pattern] abbrev rand (dst src : Fin r) : Code σ B r :=
  Cslib.Program.Code.op (.rand dst src)

/-- Run `c₁` followed by `c₂`. -/
@[match_pattern] abbrev seq (c₁ c₂ : Code σ B r) : Code σ B r :=
  Cslib.Program.Code.seq c₁ c₂

/-- Run `pos` if register condition `c` holds and `neg` otherwise. -/
@[match_pattern] abbrev branch (c : Cond r) (pos neg : Code σ B r) : Code σ B r :=
  Cslib.Program.Code.branch c pos neg

/-- Repeatedly run `body` while register condition `c` holds. -/
@[match_pattern] abbrev loop (c : Cond r) (body : Code σ B r) : Code σ B r :=
  Cslib.Program.Code.loop c body

/-- Repeatedly run `body` until register condition `c` holds. -/
@[match_pattern] abbrev loopUntil (c : Cond r) (body : Code σ B r) : Code σ B r :=
  Cslib.Program.Code.loopUntil c body

/-- A structured program reads the CPU register width `w` if one of its atoms does. -/
@[expose] def ReadsWidth (c : Code σ B r) : Prop :=
  ∃ a ∈ c.ops, a.ReadsWidth

/-- Decidability of `Code.ReadsWidth`. -/
instance decidableReadsWidth (c : Code σ B r) : Decidable c.ReadsWidth :=
  inferInstanceAs (Decidable (∃ a ∈ c.ops, a.ReadsWidth))

/-- `Code.skip` does not read the CPU word width. -/
@[simp] theorem readsWidth_skip : ¬(skip : Code σ B r).ReadsWidth := by
  simp [ReadsWidth]

/-- `Code.op o` reads the CPU word width iff `o` does. -/
@[simp] theorem readsWidth_op (o : Op σ B r) : (op o).ReadsWidth ↔ o.ReadsWidth := by
  simp [ReadsWidth, Atom.ReadsWidth]

/-- `Code.rand` does not read the CPU word width. -/
@[simp] theorem readsWidth_rand (dst src : Fin r) :
    ¬(rand (σ := σ) (B := B) dst src).ReadsWidth := by
  simp [ReadsWidth, Atom.ReadsWidth]

/-- `Code.seq c₁ c₂` reads the CPU word width iff `c₁` or `c₂` does. -/
@[simp] theorem readsWidth_seq (c₁ c₂ : Code σ B r) :
    (seq c₁ c₂).ReadsWidth ↔ c₁.ReadsWidth ∨ c₂.ReadsWidth := by
  simp [ReadsWidth, or_and_right, exists_or]

/-- `Code.branch cond pos neg` reads the CPU word width iff `pos` or `neg` does. -/
@[simp] theorem readsWidth_branch (cond : Cond r) (pos neg : Code σ B r) :
    (branch cond pos neg).ReadsWidth ↔ pos.ReadsWidth ∨ neg.ReadsWidth := by
  simp [ReadsWidth, or_and_right, exists_or]

/-- `Code.loop cond body` reads the CPU word width iff `body` does. -/
@[simp] theorem readsWidth_loop (cond : Cond r) (body : Code σ B r) :
    (loop cond body).ReadsWidth ↔ body.ReadsWidth :=
  Iff.rfl

/-- `Code.loopUntil cond body` reads the CPU word width iff `body` does. -/
@[simp] theorem readsWidth_loopUntil (cond : Cond r) (body : Code σ B r) :
    (loopUntil cond body).ReadsWidth ↔ body.ReadsWidth :=
  Iff.rfl

/-- Reindex the address space ports referenced by a structured program along `f`. -/
@[expose] def mapPort {ι₁ : Type*} {ι₂ : Type*}
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂}
    (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i)) (c : Code σ₁ B r) : Code σ₂ B r :=
  c.map (Atom.mapPort f hle) id

/-- Weaken the address space capability signature of a structured program via `Code.mapPort`. -/
@[expose] def weaken (hσ : σ₁ ≤ σ₂) (c : Code σ₁ B r) : Code σ₂ B r :=
  c.mapPort id hσ

/-- Translate basis operations in a structured program along basis simulation `φ` via
`Cslib.Program.Code.map`. -/
@[expose] def mapSimulates (φ : B.Simulates B') (c : Code σ B r) : Code σ B' r :=
  c.map (Atom.mapSimulates φ) id

/-- Translating a structured program along a basis simulation preserves its assembled size. -/
@[simp] theorem size_mapSimulates (φ : B.Simulates B') (c : Code σ B r) :
    (c.mapSimulates φ).size = c.size :=
  Cslib.Program.Code.size_map _ _ _

/-- A structured program translated along a simulation reads the CPU word width only if the
original program does. -/
theorem readsWidth_of_mapSimulates (φ : B.Simulates B') {c : Code σ B r}
    (h : (c.mapSimulates φ).ReadsWidth) : c.ReadsWidth := by
  have hops : (c.mapSimulates φ).ops = c.ops.map (Atom.mapSimulates φ) := by
    clear h
    induction c <;> simp_all [mapSimulates, Cslib.Program.Code.map]
  obtain ⟨a, ha, hr⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hops ▸ ha)
  exact ⟨b, hb, Atom.readsWidth_of_mapSimulates φ hr⟩

end Code

/-! ## Generic `Cslib.Program` adapters and compilation -/

/-- Register-only `Cond.Holds` evaluation is independent of the backing memory function. -/
theorem cond_holds_congr_mem (c : Cond r) (regs : Fin r → ℕ) (mem : ℕ → ℕ) :
    c.Holds ⟨regs, fun _ => 0⟩ ↔ c.Holds ⟨regs, mem⟩ := by
  cases c <;> rfl

/-- Deterministic `Cslib.Program.InstructionSet` at CPU width `w`. Random atoms have no
deterministic transition and evaluate to `none`. -/
@[expose] def instructionSet [DecidableEq ι] (w : ℕ) (σ : AddressSpaceSig ι) (B : Basis) (r : ℕ) :
    Cslib.Program.InstructionSet where
  Data := Data ι r
  Op := Atom σ B r
  Test := Cond r
  eval
    | .op o, x => o.eval w x
    | .rand .., _ => none
  Holds c x := c.Holds ⟨x.regs, fun _ => 0⟩

/-- `Cslib.Program.FlatMachine` wiring `Atom.toInstr`, `Instr.jump`, and `Instr.branch` to
deterministic `step w` transitions. -/
@[expose] def flatMachine [DecidableEq ι] (w : ℕ) (σ : AddressSpaceSig ι) (B : Basis)
    (r : ℕ) : Cslib.Program.FlatMachine (instructionSet w σ B r) where
  Instr := Instr σ B r
  op := Atom.toInstr
  goto := .jump
  jumpIf := .branch
  Step p s t := step w p ⟨s.1, s.2⟩ = .next ⟨t.1, t.2⟩
  step_op := fun {p pc a x y} hp he => by
    cases a with
    | op o =>
      have ho : o.eval w x = some y := he
      simp only [Atom.toInstr] at hp
      simp [step, hp, ho]
    | rand => cases he
  step_goto := fun hp => by
    simp [step, hp]
  step_jumpIf_pos := fun {p pc label c x} hp hc => by
    have hc' : c.Holds ⟨x.regs, fun _ => 0⟩ := hc
    simp [step, hp, hc']
  step_jumpIf_neg := fun {p pc label c x} hp hc => by
    have hc' : ¬c.Holds ⟨x.regs, fun _ => 0⟩ := hc
    simp [step, hp, hc']

namespace Code

/-- Assemble structured code `c` for placement at program counter `pc` via
`Cslib.Program.Code.assemble`, using a syntax-only `Cslib.Program.FlatMachine`. -/
@[expose] def assemble (c : Code σ B r) (pc : ℕ) : Program σ B r :=
  Cslib.Program.Code.assemble
    (I := {
      Data := Unit
      Op := Atom σ B r
      Test := Cond r
      eval := fun _ _ => none
      Holds := fun _ _ => False })
    ⟨Instr σ B r, Atom.toInstr, .jump, .branch, fun _ _ _ => True,
      fun _ _ => trivial, fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
    c pc

/-- Assemble structured code `c` starting at address `0` and append a trailing `Instr.halt`. -/
@[expose] def program (c : Code σ B r) : Program σ B r :=
  c.assemble 0 ++ [.halt]

/-- Assembling `c` at any base address yields exactly `c.size` flat instructions. -/
@[simp] theorem length_assemble (c : Code σ B r) (pc : ℕ) :
    (c.assemble pc).length = c.size :=
  Cslib.Program.Code.length_assemble _ _ _

/-- `Code.assemble` produces the same instruction list as `Cslib.Program.Code.assemble` on
`flatMachine w σ B r` for every word width `w`. -/
theorem assemble_eq_flatMachine [DecidableEq ι] (w : ℕ) (c : Code σ B r) (pc : ℕ) :
    c.assemble pc = Cslib.Program.Code.assemble (flatMachine w σ B r) c pc := by
  induction c generalizing pc with
  | skip | op => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [assemble, Cslib.Program.Code.assemble] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
    rfl
  | branch _ _ _ ihp ihn =>
    simp only [assemble, Cslib.Program.Code.assemble, flatMachine] at ihp ihn ⊢
    rw [ihp, ihn]
    rfl
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [assemble, Cslib.Program.Code.assemble, flatMachine] at ih ⊢
    rw [ih]
    rfl

/-- Translating a structured program along a basis simulation commutes with assembly. -/
theorem assemble_mapSimulates (φ : B.Simulates B') (c : Code σ B r) (pc : ℕ) :
    (c.mapSimulates φ).assemble pc = (c.assemble pc).mapSimulates φ := by
  induction c generalizing pc with
  | skip => rfl
  | op a => cases a <;> rfl
  | _ =>
    simp_all [mapSimulates, Cslib.Program.Code.map, assemble, Cslib.Program.Code.assemble,
      Program.mapSimulates, Instr.mapSimulates]

/-- Translating a structured program along a basis simulation commutes with `Code.program`. -/
theorem program_mapSimulates (φ : B.Simulates B') (c : Code σ B r) :
    (c.mapSimulates φ).program = c.program.mapSimulates φ := by
  simp [program, assemble_mapSimulates, Program.mapSimulates, Instr.mapSimulates]

/-- An assembled structured program reads the CPU word width iff the structured program does. -/
theorem readsWidth_assemble (c : Code σ B r) (pc : ℕ) :
    (c.assemble pc).ReadsWidth ↔ c.ReadsWidth := by
  classical
  have hatom (a : Atom σ B r) : a.toInstr.ReadsWidth ↔ a.ReadsWidth := by
    cases a <;> rfl
  rw [Program.ReadsWidth, ReadsWidth, ← not_iff_not, assemble_eq_flatMachine 0]
  push Not
  exact (Cslib.Program.Code.forall_mem_assemble_iff (flatMachine 0 σ B r) c pc
    (fun i => ¬i.ReadsWidth) (fun _ => id) (fun _ _ => id)).trans
    (forall₂_congr fun a _ => (hatom a).not)

/-- A compiled halting structured program reads the CPU word width iff the structured program does.
-/
theorem readsWidth_program (c : Code σ B r) :
    c.program.ReadsWidth ↔ c.ReadsWidth := by
  simpa [program, Program.ReadsWidth, Instr.ReadsWidth] using c.readsWidth_assemble 0

end Code

/-! ## Compositional execution with peak frontiers -/

/-- Big-step deterministic execution of a structured address space program `c` from data `x` at CPU
width `w`, establishing `post` on the exit data and pointwise per-address-space peak frontiers
within `bound` flat instructions matching `Cslib.Program.Code.assemble`. -/
inductive CodeExecPeak [DecidableEq ι] (w : ℕ) :
    Code σ B r → Data ι r → (Data ι r → (ι → ℕ) → Prop) → ℕ → Prop where
  /-- Empty code finishes in `0` steps with current frontiers as peaks. -/
  | skip {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop} :
      post x (fun t => (x.addressSpaces t).frontier) →
      CodeExecPeak w .skip x post 0
  /-- A succeeding flat data operation finishes in `1` step with the pointwise maximum of pre-step
  and post-step frontiers as peaks. -/
  | op {o : Op σ B r} {x y : Data ι r} {post : Data ι r → (ι → ℕ) → Prop} :
      o.eval w x = some y →
      post y (fun t => max (x.addressSpaces t).frontier (y.addressSpaces t).frontier) →
      CodeExecPeak w (.op o) x post 1
  /-- Sequential composition adds step bounds and takes pointwise maxima of peak frontiers. -/
  | seq {c₁ c₂ : Code σ B r} {x : Data ι r}
      {mid post : Data ι r → (ι → ℕ) → Prop} {n₁ n₂ : ℕ} :
      CodeExecPeak w c₁ x mid n₁ →
      (∀ y peak₁, mid y peak₁ →
        CodeExecPeak w c₂ y (fun z peak₂ => post z (fun t => max (peak₁ t) (peak₂ t))) n₂) →
      CodeExecPeak w (.seq c₁ c₂) x post (n₁ + n₂)
  /-- Taking the true arm of a branch charges the conditional branch (`1` step). -/
  | branch_pos {c : Cond r} {pos neg : Code σ B r} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} {n : ℕ} :
      c.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecPeak w pos x post n →
      CodeExecPeak w (.branch c pos neg) x post (n + 1)
  /-- Taking the false arm of a branch charges the branch and trailing skip jump (`2` steps). -/
  | branch_neg {c : Cond r} {pos neg : Code σ B r} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} {n : ℕ} :
      ¬c.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecPeak w neg x post n →
      CodeExecPeak w (.branch c pos neg) x post (n + 2)
  /-- Exiting a `while` loop charges the branch fall-through and exit jump (`2` steps). -/
  | loop_exit {c : Cond r} {body : Code σ B r} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} :
      ¬c.Holds ⟨x.regs, fun _ => 0⟩ →
      post x (fun t => (x.addressSpaces t).frontier) →
      CodeExecPeak w (.loop c body) x post 2
  /-- One iteration of a `while` loop charges the guard branch, the body, the back jump, and the
  remaining loop execution (`n₁ + n₂ + 2` steps). -/
  | loop_iter {c : Cond r} {body : Code σ B r} {x : Data ι r}
      {mid post : Data ι r → (ι → ℕ) → Prop} {n₁ n₂ : ℕ} :
      c.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecPeak w body x mid n₁ →
      (∀ y peak₁, mid y peak₁ →
        CodeExecPeak w (.loop c body) y
          (fun z peak₂ => post z (fun t => max (peak₁ t) (peak₂ t))) n₂) →
      CodeExecPeak w (.loop c body) x post (n₁ + n₂ + 2)
  /-- Exiting an `until` loop charges the taken guard branch (`1` step). -/
  | loopUntil_exit {c : Cond r} {body : Code σ B r} {x : Data ι r}
      {post : Data ι r → (ι → ℕ) → Prop} :
      c.Holds ⟨x.regs, fun _ => 0⟩ →
      post x (fun t => (x.addressSpaces t).frontier) →
      CodeExecPeak w (.loopUntil c body) x post 1
  /-- One iteration of an `until` loop charges the guard branch, the body, the back jump, and the
  remaining loop execution (`n₁ + n₂ + 2` steps). -/
  | loopUntil_iter {c : Cond r} {body : Code σ B r} {x : Data ι r}
      {mid post : Data ι r → (ι → ℕ) → Prop} {n₁ n₂ : ℕ} :
      ¬c.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecPeak w body x mid n₁ →
      (∀ y peak₁, mid y peak₁ →
        CodeExecPeak w (.loopUntil c body) y
          (fun z peak₂ => post z (fun t => max (peak₁ t) (peak₂ t))) n₂) →
      CodeExecPeak w (.loopUntil c body) x post (n₁ + n₂ + 2)
  /-- Weaken the postcondition and enlarge the step budget. -/
  | mono {c : Code σ B r} {x : Data ι r}
      {post₁ post₂ : Data ι r → (ι → ℕ) → Prop} {b₁ b₂ : ℕ} :
      CodeExecPeak w c x post₁ b₁ →
      (∀ y peak, post₁ y peak → post₂ y peak) →
      b₁ ≤ b₂ →
      CodeExecPeak w c x post₂ b₂

/-- Compositional deterministic execution ignoring peak frontier bounds. -/
abbrev CodeExec [DecidableEq ι] (w : ℕ) (c : Code σ B r) (x : Data ι r)
    (post : Data ι r → Prop) (bound : ℕ) : Prop :=
  CodeExecPeak w c x (fun y _ => post y) bound

/-- Execute `Op.grow d t ht` when the incremented frontier of `t` fits in `w` bits, appending a
zero-initialized cell, writing the previous frontier to `d`, and recording the post-grow frontiers
as exact peaks. -/
theorem CodeExecPeak.op_grow [DecidableEq ι] {w : ℕ} {x : Data ι r} {d : Fin r} {t : ι}
    {ht : (σ t).canGrow = true} (hfit : Fits w ((x.addressSpaces t).frontier + 1)) :
    CodeExecPeak (σ := σ) (B := B) w (.op (.grow d t ht)) x
      (fun y peak =>
        y = (x.setAddressSpace t
          ⟨(x.addressSpaces t).width, (x.addressSpaces t).frontier + 1,
            Function.update (x.addressSpaces t).mem (x.addressSpaces t).frontier 0⟩).set d
          (x.addressSpaces t).frontier ∧
        ∀ i, peak i = (y.addressSpaces i).frontier) 1 :=
  .op (Op.eval_grow_eq_some.mpr ⟨hfit, _, AddressSpace.push?_eq_some.mpr ⟨fits_zero _, rfl⟩, rfl⟩)
    ⟨rfl, fun i => by by_cases hit : i = t <;> simp [Data.set, Data.setAddressSpace, hit]⟩

/-- Extract the right operand block from a contained assembled sequence. -/
theorem contains_seq_right {p : Program σ B r} {c₁ c₂ : Code σ B r} {pc : ℕ}
    (hp : Cslib.Program.Contains p pc ((Code.seq c₁ c₂).assemble pc)) :
    Cslib.Program.Contains p (pc + c₁.size) (c₂.assemble (pc + c₁.size)) := by
  have h := hp.append_right
  rwa [Cslib.Program.Code.length_assemble] at h

/-- Extract the jump instruction at the end of a contained `Code.branch` false arm. -/
theorem contains_branch_jump {p : Program σ B r} {cond : Cond r} {pos neg : Code σ B r} {pc : ℕ}
    (hp : Cslib.Program.Contains p pc ((Code.branch cond pos neg).assemble pc)) :
    p[pc + 1 + neg.size]? = some (.jump (pc + neg.size + pos.size + 2)) := by
  have h := hp.cons_tail.append_right.head
  rwa [Cslib.Program.Code.length_assemble] at h

/-- Extract the true-arm assembled block of a contained `Code.branch`. -/
theorem contains_branch_pos {p : Program σ B r} {cond : Cond r} {pos neg : Code σ B r} {pc : ℕ}
    (hp : Cslib.Program.Contains p pc ((Code.branch cond pos neg).assemble pc)) :
    Cslib.Program.Contains p (pc + neg.size + 2) (pos.assemble (pc + neg.size + 2)) := by
  have h := hp.cons_tail.append_right.cons_tail
  rwa [Cslib.Program.Code.length_assemble,
    show pc + 1 + neg.size + 1 = pc + neg.size + 2 by omega] at h

/-- Extract the loop-body assembled block of a contained `Code.loop`. -/
theorem contains_loop_body {p : Program σ B r} {cond : Cond r} {body : Code σ B r} {pc : ℕ}
    (hp : Cslib.Program.Contains p pc ((Code.loop cond body).assemble pc)) :
    Cslib.Program.Contains p (pc + 2) (body.assemble (pc + 2)) := by
  have h := hp.cons_tail.cons_tail.append_left
  rwa [Nat.add_assoc] at h

/-- Extract the backward jump instruction of a contained `Code.loop`. -/
theorem contains_loop_back {p : Program σ B r} {cond : Cond r} {body : Code σ B r} {pc : ℕ}
    (hp : Cslib.Program.Contains p pc ((Code.loop cond body).assemble pc)) :
    p[pc + 2 + body.size]? = some (.jump pc) := by
  have h := hp.cons_tail.cons_tail.append_right.head
  rwa [Cslib.Program.Code.length_assemble,
    show pc + 1 + 1 + body.size = pc + 2 + body.size by omega] at h

/-- Extract the backward jump instruction of a contained `Code.loopUntil`. -/
theorem contains_loopUntil_back {p : Program σ B r} {cond : Cond r} {body : Code σ B r} {pc : ℕ}
    (hp : Cslib.Program.Contains p pc ((Code.loopUntil cond body).assemble pc)) :
    p[pc + 1 + body.size]? = some (.jump pc) := by
  have h := hp.cons_tail.append_right.head
  rwa [Cslib.Program.Code.length_assemble] at h

private theorem branch_step [DecidableEq ι] {w pc target nextPc b₁ b₂ : ℕ} {p : Program σ B r}
    {cond : Cond r} {x : Data ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (hbr : p[pc]? = some (.branch cond target))
    (hnext : HaltsPeak w p ⟨nextPc, x⟩ post b₁)
    (hgo : (if cond.Holds ⟨x.regs, fun _ => 0⟩ then target else pc + 1) = nextPc)
    (hb : b₁ + 1 ≤ b₂) :
    HaltsPeak w p ⟨pc, x⟩ post b₂ :=
  (HaltsPeak.branch hbr (hgo ▸ hnext)).mono (fun _ _ h => h) hb

private theorem assemble_sound_iter [DecidableEq ι] {w pc bodyPc n₁ n₂ contBound bodySize : ℕ}
    {p : Program σ B r} {cond : Cond r} {target : ℕ} {x : Data ι r}
    {mid : Data ι r → (ι → ℕ) → Prop} {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (hbr : p[pc]? = some (.branch cond target))
    (hgo : (if cond.Holds ⟨x.regs, fun _ => 0⟩ then target else pc + 1) = bodyPc)
    (hback : p[bodyPc + bodySize]? = some (.jump pc))
    (ihb : ∀ {post' : AddressSpaceStore ι → (ι → ℕ) → Prop} {cb : ℕ},
      (∀ y peak₁, mid y peak₁ →
        HaltsPeak w p ⟨bodyPc + bodySize, y⟩
          (fun fin peak₂ => post' fin (fun t => max (peak₁ t) (peak₂ t))) cb) →
      HaltsPeak w p ⟨bodyPc, x⟩ post' (n₁ + cb))
    (ihl : ∀ y peak₁, mid y peak₁ →
      HaltsPeak w p ⟨pc, y⟩
        (fun fin peak₂ => post fin (fun t => max (peak₁ t) (peak₂ t))) (n₂ + contBound)) :
    HaltsPeak w p ⟨pc, x⟩ post (n₁ + n₂ + 2 + contBound) := by
  refine (HaltsPeak.branch hbr (bound := n₁ + (n₂ + contBound + 1)) ?_).mono
    (fun _ _ h => h) (by omega)
  rw [hgo]
  exact ihb fun y peak₁ hy => .jump hback (ihl y peak₁ hy)

/-- Strengthen a `CodeExecPeak` postcondition with per-address-space dominance of final frontiers
by `peak`. -/
theorem CodeExecPeak.frontier_le [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hc : CodeExecPeak w c x post bound) :
    CodeExecPeak w c x
      (fun y peak => post y peak ∧ ∀ t, (y.addressSpaces t).frontier ≤ peak t) bound := by
  induction hc with
  | skip h => exact .skip ⟨h, fun _ => le_rfl⟩
  | op heval h => exact .op heval ⟨h, fun _ => Nat.le_max_right _ _⟩
  | seq _ _ ih₁ ih₂ =>
    exact .seq ih₁ fun y peak₁ ⟨hy, _⟩ =>
      (ih₂ y peak₁ hy).mono (fun _ _ ⟨hz, hle⟩ =>
        ⟨hz, fun t => (hle t).trans (Nat.le_max_right _ _)⟩) le_rfl
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hc h => exact .loop_exit hc ⟨h, fun _ => le_rfl⟩
  | loop_iter hc _ _ ihb ihl =>
    exact .loop_iter hc ihb fun y peak₁ ⟨hy, _⟩ =>
      (ihl y peak₁ hy).mono (fun _ _ ⟨hz, hle⟩ =>
        ⟨hz, fun t => (hle t).trans (Nat.le_max_right _ _)⟩) le_rfl
  | loopUntil_exit hc h => exact .loopUntil_exit hc ⟨h, fun _ => le_rfl⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    exact .loopUntil_iter hc ihb fun y peak₁ ⟨hy, _⟩ =>
      (ihl y peak₁ hy).mono (fun _ _ ⟨hz, hle⟩ =>
        ⟨hz, fun t => (hle t).trans (Nat.le_max_right _ _)⟩) le_rfl
  | mono _ hpost hb ih => exact ih.mono (fun y peak ⟨hy, hle⟩ => ⟨hpost y peak hy, hle⟩) hb

/-- **Assembly soundness.** Any `CodeExecPeak` derivation for `c` embeds inside any flat program
`p` containing `c.assemble pc` at `pc`, composing with any continuation `HaltsPeak` starting at
`pc + c.size` by adding step bounds and taking pointwise peak maxima. -/
theorem CodeExecPeak.assemble_sound [DecidableEq ι] {w pc bound contBound : ℕ}
    {c : Code σ B r} {x : Data ι r} {p : Program σ B r}
    {mid : Data ι r → (ι → ℕ) → Prop} {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (hp : Cslib.Program.Contains p pc (c.assemble pc))
    (hc : CodeExecPeak w c x mid bound)
    (hcont : ∀ y peak₁, mid y peak₁ →
      HaltsPeak w p ⟨pc + c.size, y⟩
        (fun fin peak₂ => post fin (fun t => max (peak₁ t) (peak₂ t))) contBound) :
    HaltsPeak w p ⟨pc, x⟩ post (bound + contBound) := by
  induction hc generalizing pc post contBound with
  | skip h =>
    simpa only [Cslib.Program.Code.size, Nat.add_zero, Nat.zero_add] using
      HaltsPeak.max_init_frontier_iff.mp (hcont _ _ h)
  | @op _ x y _ heval h =>
    refine (HaltsPeak.op (bound := contBound) hp.head heval ?_).mono (fun _ _ h => h) (by omega)
    exact (HaltsPeak.max_init_frontier_iff
      (post := fun fin peak => post fin (fun t => max (x.addressSpaces t).frontier (peak t)))).mp
      (by simpa only [Cslib.Program.Code.size, Nat.max_assoc] using hcont y _ h)
  | @seq c₁ c₂ _ _ _ _ _ _ _ ih₁ ih₂ =>
    rw [Nat.add_assoc]
    exact ih₁ hp.append_left fun y peak₁ hy =>
      ih₂ y peak₁ hy (contains_seq_right hp) fun z peak₂ hz => by
        simpa only [Cslib.Program.Code.size, Nat.add_assoc, ← Nat.max_assoc] using hcont z _ hz
  | @branch_pos _ pos neg _ _ _ hcond _ ih =>
    exact branch_step hp.head (ih (contains_branch_pos hp) fun y peak hy => by
      simpa only [Cslib.Program.Code.size,
        show pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) by omega] using
        hcont y peak hy) (by simp [hcond]) (by omega)
  | @branch_neg _ _ _ _ _ _ hcond _ ih =>
    exact branch_step hp.head (ih hp.cons_tail.append_left fun y peak hy =>
      .jump (contains_branch_jump hp) (by
        simpa only [Cslib.Program.Code.size, Nat.add_assoc] using hcont y peak hy))
      (by simp [hcond]) (by omega)
  | loop_exit hcond h =>
    have hskip : HaltsPeak w p ⟨pc + _ + 3, _⟩ post contBound :=
      HaltsPeak.max_init_frontier_iff.mp
        (by simpa only [Cslib.Program.Code.size, Nat.add_assoc] using hcont _ _ h)
    exact branch_step hp.head (.jump hp.cons_tail.head hskip) (by simp [hcond]) (by omega)
  | @loop_iter _ body _ _ _ _ _ hcond _ _ ihb ihl =>
    exact assemble_sound_iter hp.head (by simp [hcond]) (contains_loop_back hp)
      (ihb (contains_loop_body hp)) fun y peak₁ hy => ihl y peak₁ hy hp fun z peak₂ hz => by
        simpa only [← Nat.max_assoc] using hcont z _ hz
  | loopUntil_exit hcond h =>
    have hskip : HaltsPeak w p ⟨pc + _ + 2, _⟩ post contBound :=
      HaltsPeak.max_init_frontier_iff.mp
        (by simpa only [Cslib.Program.Code.size, Nat.add_assoc] using hcont _ _ h)
    exact branch_step hp.head hskip (by simp [hcond]) (by omega)
  | @loopUntil_iter _ body _ _ _ _ _ hcond _ _ ihb ihl =>
    exact assemble_sound_iter hp.head (by simp [hcond]) (contains_loopUntil_back hp)
      (ihb hp.cons_tail.append_left) fun y peak₁ hy => ihl y peak₁ hy hp fun z peak₂ hz => by
        simpa only [← Nat.max_assoc] using hcont z _ hz
  | mono _ hpost hb ih =>
    exact (ih hp fun y peak hy => hcont y peak (hpost y peak hy)).mono
      (fun _ _ h => h) (Nat.add_le_add_right hb contBound)

/-- Specialize `CodeExecPeak.assemble_sound` to `c.program`, charging one extra step for the
trailing `Instr.halt`. -/
theorem CodeExecPeak.program_halts [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hc : CodeExecPeak w c x post bound) :
    HaltsPeak w c.program ⟨0, x⟩ (fun fin peak => ∃ y, y.addressSpaces = fin ∧ post y peak)
      (bound + 1) := by
  have hp : Cslib.Program.Contains c.program 0 (c.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  refine hc.frontier_le.assemble_sound hp fun y peak ⟨hy, hle⟩ => .halt (by simp [Code.program]) ?_
  exact ⟨y, rfl, by rwa [show (fun t => max (peak t) (y.addressSpaces t).frontier) = peak from
    funext fun t => Nat.max_eq_left (hle t)]⟩

private theorem detReach_iter [DecidableEq ι] {w n₁ n₂ pc bPc bSz lSz : ℕ}
    {p : Program σ B r} {x : Data ι r} {mid post : Data ι r → (ι → ℕ) → Prop}
    (hs : AddressSpace.step w p ⟨pc, x⟩ = .next ⟨bPc, x⟩)
    (hback : p[bPc + bSz]? = some (.jump pc))
    (hb : ∃ y p₁ k₁, k₁ ≤ n₁ ∧ mid y p₁ ∧ DetReach w p p₁ ⟨bPc, x⟩ ⟨bPc + bSz, y⟩ k₁)
    (hl : ∀ y p₁, mid y p₁ → ∃ z p₂ k₂, k₂ ≤ n₂ ∧ post z (fun t => max (p₁ t) (p₂ t)) ∧
      DetReach w p p₂ ⟨pc, y⟩ ⟨pc + lSz, z⟩ k₂) :
    ∃ z pk k, k ≤ n₁ + n₂ + 2 ∧ post z pk ∧ DetReach w p pk ⟨pc, x⟩ ⟨pc + lSz, z⟩ k := by
  obtain ⟨y, p₁, k₁, hk₁, hy, hr₁⟩ := hb
  obtain ⟨z, p₂, k₂, hk₂, hz, hr₂⟩ := hl y p₁ hy
  have htr := (hr₁.mono_peak (pk' := fun t => max (p₁ t) (p₂ t))
    fun _ => Nat.le_max_left _ _).trans ((DetReach.step (s := ⟨bPc + bSz, y⟩) hr₂.frontier_le_start
      (by simp [AddressSpace.step, hback]) hr₂).mono_peak fun _ => Nat.le_max_right _ _)
  exact ⟨z, _, k₁ + (k₂ + 1) + 1, by omega, hz, .step htr.frontier_le_start hs htr⟩

/-- Extract an exact-length `DetReach` trace from an assembled `CodeExecPeak` derivation, taking at
least one step whenever `c` assembles to a nonempty instruction block. -/
theorem DetReach.of_codeExecPeak [DecidableEq ι] {w pc T : ℕ} {c : Code σ B r} {x : Data ι r}
    {post : Data ι r → (ι → ℕ) → Prop} {p : Program σ B r}
    (h : CodeExecPeak w c x post T) (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    ∃ y pk k, k ≤ T ∧ (0 < c.size → 1 ≤ k) ∧ post y pk ∧
      DetReach w p pk ⟨pc, x⟩ ⟨pc + c.size, y⟩ k := by
  suffices ∃ y pk k, k ≤ T ∧ post y pk ∧ DetReach w p pk ⟨pc, x⟩ ⟨pc + c.size, y⟩ k by
    obtain ⟨y, pk, k, hk, hpost, hdr⟩ := this
    refine ⟨y, pk, k, hk, fun hsz => ?_, hpost, hdr⟩
    generalize hq : pc + c.size = q at hdr
    cases hdr <;> omega
  induction h generalizing pc with
  | skip hx => exact ⟨_, _, 0, le_rfl, hx, .refl le_rfl⟩
  | op heval hx =>
    exact ⟨_, _, 1, le_rfl, hx, .step (fun _ => Nat.le_max_left _ _)
      (by simp [AddressSpace.step, Atom.toInstr, hp.head, heval])
      (.refl fun _ => Nat.le_max_right _ _)⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨y, p₁, k₁, hk₁, hy, hr₁⟩ := ih₁ hp.append_left
    obtain ⟨z, p₂, k₂, hk₂, hz, hr₂⟩ := ih₂ y p₁ hy (contains_seq_right hp)
    exact ⟨z, _, k₁ + k₂, Nat.add_le_add hk₁ hk₂, hz, by
      simpa only [Cslib.Program.Code.size, Nat.add_assoc] using
        (hr₁.mono_peak (pk' := fun t => max (p₁ t) (p₂ t))
          fun _ => Nat.le_max_left _ _).trans (hr₂.mono_peak fun _ => Nat.le_max_right _ _)⟩
  | @branch_pos _ pos neg x _ _ hc _ ih =>
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    obtain ⟨y, pk, k, hk, hy, hr⟩ := ih (contains_branch_pos hp)
    exact ⟨y, pk, k + 1, Nat.add_le_add_right hk 1, hy,
      .step (s' := ⟨pc + neg.size + 2, x⟩) hr.frontier_le_start
        (by simp [AddressSpace.step, hp.head, hc])
        (by simpa only [Cslib.Program.Code.size, hpc] using hr)⟩
  | @branch_neg _ pos neg _ _ _ hc _ ih =>
    obtain ⟨y, pk, k, hk, hy, hr⟩ := ih hp.cons_tail.append_left
    have hj : DetReach w p pk ⟨pc + 1 + neg.size, y⟩ ⟨pc + (neg.size + pos.size + 2), y⟩ 1 :=
      .step hr.frontier_le_end (by
        simp only [AddressSpace.step, contains_branch_jump hp]
        simp [Nat.add_assoc]) (.refl hr.frontier_le_end)
    exact ⟨y, pk, k + 1 + 1, by omega, hy,
      .step hr.frontier_le_start (by simp [AddressSpace.step, hp.head, hc]) (hr.trans hj)⟩
  | loop_exit hc hx =>
    exact ⟨_, _, 2, le_rfl, hx,
      .step (s' := ⟨pc + 1, _⟩) le_rfl (by simp [AddressSpace.step, hp.head, hc])
        (.step le_rfl (by
          simp only [AddressSpace.step, hp.cons_tail.head, Cslib.Program.Code.size, Nat.add_assoc])
          (.refl le_rfl))⟩
  | loopUntil_exit hc hx =>
    exact ⟨_, _, 1, le_rfl, hx, .step le_rfl
      (by simp [AddressSpace.step, hp.head, hc, Cslib.Program.Code.size, Nat.add_assoc])
      (.refl le_rfl)⟩
  | loop_iter hc _ _ ihb ihl =>
    exact detReach_iter (by simp [AddressSpace.step, hp.head, hc]) (contains_loop_back hp)
      (ihb (contains_loop_body hp)) (fun y p₁ hy => ihl y p₁ hy hp)
  | loopUntil_iter hc _ _ ihb ihl =>
    exact detReach_iter (by simp [AddressSpace.step, hp.head, hc]) (contains_loopUntil_back hp)
      (ihb hp.cons_tail.append_left) (fun y p₁ hy => ihl y p₁ hy hp)
  | mono _ hpost hb ih =>
    obtain ⟨y, pk, k, hk, hy, hr⟩ := ih hp
    exact ⟨y, pk, k, hk.trans hb, hpost y pk hy, hr⟩

/-- A `CodeExecPeak` derivation whose postcondition pins the final state to `y` leaves the frontier
of any port `t` that can neither grow nor shrink unchanged. -/
theorem CodeExecPeak.frontier_eq [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x y : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hc : CodeExecPeak w c x post bound) (hy : ∀ z pk, post z pk → z = y)
    {t : ι} (hg : (σ t).canGrow = false) (hs : (σ t).canShrink = false) :
    (y.addressSpaces t).frontier = (x.addressSpaces t).frontier := by
  obtain ⟨_, _, ⟨⟨z, rfl, hz⟩, hle⟩, hge⟩ :=
    hc.program_halts.frontier_le_of_not_canGrow.le_frontier_of_not_canShrink.exists_post
  cases hy z _ hz
  exact le_antisymm (hle t hg).1 (hge t hs)

/-- Every `CodeExecPeak` derivation has a reachable post state and peak vector. -/
theorem CodeExecPeak.exists_post [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop} (h : CodeExecPeak w c x post bound) :
    ∃ y peak, post y peak := by
  induction h with
  | skip hp | op _ hp | loop_exit _ hp | loopUntil_exit _ hp => exact ⟨_, _, hp⟩
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    obtain ⟨y, peak, hy⟩ := ih₁
    obtain ⟨z, peak₂, hz⟩ := ih₂ y peak hy
    exact ⟨z, _, hz⟩
  | branch_pos _ _ ih | branch_neg _ _ ih => exact ih
  | mono _ hpost _ ih =>
    obtain ⟨y, peak, hy⟩ := ih
    exact ⟨y, peak, hpost y peak hy⟩

/-- Strengthen a `CodeExecPeak` postcondition with `Data.Bounded w` when the entry state `x` is
bounded. -/
theorem CodeExecPeak.post_bounded [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hx : x.Bounded w) (hc : CodeExecPeak w c x post bound) :
    CodeExecPeak w c x (fun y peak => post y peak ∧ y.Bounded w) bound := by
  induction hc with
  | skip hp => exact .skip ⟨hp, hx⟩
  | op he hp => exact .op he ⟨hp, Op.eval_bounded hx he⟩
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hx) fun y p ⟨hy, hby⟩ => ih₂ y p hy hby
  | branch_pos hc _ ih => exact .branch_pos hc (ih hx)
  | branch_neg hc _ ih => exact .branch_neg hc (ih hx)
  | loop_exit hc hp => exact .loop_exit hc ⟨hp, hx⟩
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc (ihb hx) fun y p ⟨hy, hby⟩ => ihl y p hy hby
  | loopUntil_exit hc hp => exact .loopUntil_exit hc ⟨hp, hx⟩
  | loopUntil_iter hc _ _ ihb ihl =>
    exact .loopUntil_iter hc (ihb hx) fun y p ⟨hy, hby⟩ => ihl y p hy hby
  | mono _ hpost hb ih => exact (ih hx).mono (fun y p ⟨hy, hby⟩ => ⟨hpost y p hy, hby⟩) hb

/-- Decreasing-measure invariant rule for `Code.loop` bounded pointwise by `peakBound`. -/
theorem CodeExecPeak.loop_invariant [DecidableEq ι] {w stepBound : ℕ}
    {cond : Cond r} {body : Code σ B r} {x : Data ι r}
    (inv : Data ι r → Prop) (peakBound : ι → ℕ) (μ : Data ι r → ℕ)
    (hfront : ¬cond.Holds ⟨x.regs, fun _ => 0⟩ → ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hbody : ∀ s, inv s → cond.Holds ⟨s.regs, fun _ => 0⟩ →
      CodeExecPeak w body s
        (fun y peak => inv y ∧ μ y < μ s ∧ ∀ t, peak t ≤ peakBound t) stepBound)
    (hx : inv x) :
    CodeExecPeak w (.loop cond body) x
      (fun y peak => inv y ∧ ¬cond.Holds ⟨y.regs, fun _ => 0⟩ ∧ ∀ t, peak t ≤ peakBound t)
      (μ x * (stepBound + 2) + 2) := by
  induction x using (measure μ).wf.induction with
  | h s ih =>
    by_cases hc : cond.Holds ⟨s.regs, fun _ => 0⟩
    · have hb := (hbody s hx hc).frontier_le
      obtain ⟨_, _, ⟨_, hμpos, _⟩, _⟩ := hb.exists_post
      refine (hb.loop_iter hc (n₂ := (μ s - 1) * (stepBound + 2) + 2)
        fun y peak₁ ⟨⟨hy, hμ, hp₁⟩, hfy⟩ =>
          (ih y hμ (fun _ t => (hfy t).trans (hp₁ t)) hy).mono
            (fun z peak₂ ⟨hz, hzc, hp₂⟩ =>
              ⟨hz, hzc, fun t => Nat.max_le.mpr ⟨hp₁ t, hp₂ t⟩⟩)
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2)).mono
        (fun _ _ h => h) ?_
      cases hm : μ s with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.succ_mul]
        omega
    · exact (CodeExecPeak.loop_exit
        (post := fun y peak => inv y ∧ ¬cond.Holds ⟨y.regs, fun _ => 0⟩ ∧ ∀ t, peak t ≤ peakBound t)
        hc ⟨hx, hc, hfront hc⟩).mono (fun _ _ hp => hp) (Nat.le_add_left _ _)

/-- Transport `CodeExecPeak` along atom, condition, state, and peak-frontier maps with zero step
overhead. -/
theorem CodeExecPeak.map {ι₁ : Type*} {ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {w bound r₁ r₂ : ℕ}
    {c : Code σ₁ B r₁} {x : Data ι₁ r₁} {post : Data ι₁ r₁ → (ι₁ → ℕ) → Prop}
    (fAtom : Atom σ₁ B r₁ → Atom σ₂ B' r₂) (fCond : Cond r₁ → Cond r₂)
    (state : Data ι₁ r₁ → Data ι₂ r₂) (peakMap : (ι₁ → ℕ) → (ι₂ → ℕ))
    (hfront : ∀ a, (fun j => ((state a).addressSpaces j).frontier) =
      peakMap (fun i => (a.addressSpaces i).frontier))
    (hmax : ∀ p₁ p₂, (fun j => max (peakMap p₁ j) (peakMap p₂ j)) =
      peakMap (fun i => max (p₁ i) (p₂ i)))
    (hop : ∀ (o : Op σ₁ B r₁) (a b : Data ι₁ r₁), o.eval w a = some b →
      ∃ o' : Op σ₂ B' r₂, fAtom (.op o) = .op o' ∧ o'.eval w (state a) = some (state b))
    (hcond : ∀ (cd : Cond r₁) (a : Data ι₁ r₁),
      (fCond cd).Holds ⟨(state a).regs, fun _ => 0⟩ ↔ cd.Holds ⟨a.regs, fun _ => 0⟩)
    (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.map fAtom fCond) (state x)
      (fun z peak => ∃ y peak₁, post y peak₁ ∧ z = state y ∧ peak = peakMap peak₁) bound := by
  have join {c₂ : Code σ₁ B r₁} {n₂ : ℕ} {mid post' : Data ι₁ r₁ → (ι₁ → ℕ) → Prop}
      (ih₂ : ∀ y₁ peak₁, mid y₁ peak₁ →
        CodeExecPeak w (c₂.map fAtom fCond) (state y₁)
          (fun z peak₂ => ∃ z₁ p₂, post' z₁ (fun i => max (peak₁ i) (p₂ i)) ∧
            z = state z₁ ∧ peak₂ = peakMap p₂) n₂) :
      ∀ y peak₁, (∃ y₁ p₁, mid y₁ p₁ ∧ y = state y₁ ∧ peak₁ = peakMap p₁) →
        CodeExecPeak w (c₂.map fAtom fCond) y
          (fun z peak₂ => ∃ z₁ p, post' z₁ p ∧
            z = state z₁ ∧ (fun j => max (peak₁ j) (peak₂ j)) = peakMap p) n₂ := by
    rintro _ _ ⟨y₁, p₁, hy₁, rfl, rfl⟩
    exact (ih₂ y₁ p₁ hy₁).mono
      (fun _ _ ⟨z₁, p₂, hz, hz_eq, hp₂⟩ => ⟨z₁, _, hz, hz_eq, hp₂ ▸ hmax p₁ p₂⟩) le_rfl
  induction h with
  | skip hp => exact .skip ⟨_, _, hp, rfl, hfront _⟩
  | @op o a b _ heval hp =>
    obtain ⟨o', hf, heval'⟩ := hop o a b heval
    simpa only [Cslib.Program.Code.map, hf] using
      CodeExecPeak.op heval' ⟨_, _, hp, rfl, by
        simpa only [← hfront a, ← hfront b] using
          hmax (fun i => (a.addressSpaces i).frontier) (fun i => (b.addressSpaces i).frontier)⟩
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ (join ih₂)
  | branch_pos hc _ ih => exact .branch_pos ((hcond _ _).mpr hc) ih
  | branch_neg hc _ ih => exact .branch_neg (mt (hcond _ _).mp hc) ih
  | loop_exit hc hp => exact .loop_exit (mt (hcond _ _).mp hc) ⟨_, _, hp, rfl, hfront _⟩
  | loop_iter hc _ _ ihb ihl => exact .loop_iter ((hcond _ _).mpr hc) ihb (join ihl)
  | loopUntil_exit hc hp => exact .loopUntil_exit ((hcond _ _).mpr hc) ⟨_, _, hp, rfl, hfront _⟩
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter (mt (hcond _ _).mp hc) ihb (join ihl)
  | mono _ hpost hb ih =>
    exact ih.mono (fun _ _ ⟨y, p, hy, hz, hpk⟩ => ⟨y, p, hpost y p hy, hz, hpk⟩) hb

/-- Weakening a structured program's address space signature preserves `CodeExecPeak` with zero step
overhead. -/
theorem CodeExecPeak.weaken [DecidableEq ι] {w bound : ℕ} {c : Code σ₁ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (hσ : σ₁ ≤ σ₂) (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.weaken hσ) x post bound :=
  (h.map (Atom.weaken hσ) id id id (fun _ => rfl) (fun _ _ => rfl)
    (fun o _ _ he => ⟨o.weaken hσ, rfl, by simpa using he⟩)
    (fun _ _ => Iff.rfl)).mono (fun _ _ ⟨_, _, hp, rfl, rfl⟩ => hp) le_rfl

/-- Translating a structured program along a basis simulation preserves `CodeExecPeak` with zero
step overhead. -/
theorem CodeExecPeak.mapSimulates [DecidableEq ι] {w bound : ℕ} {c : Code σ B r}
    {x : Data ι r} {post : Data ι r → (ι → ℕ) → Prop}
    (φ : B.Simulates B') (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.mapSimulates φ) x post bound :=
  (h.map (Atom.mapSimulates φ) id id id (fun _ => rfl) (fun _ _ => rfl)
    (fun o _ _ he => ⟨o.mapSimulates φ, rfl, Op.eval_mapSimulates_of_some φ he⟩)
    (fun _ _ => Iff.rfl)).mono (fun _ _ ⟨_, _, hp, rfl, rfl⟩ => hp) le_rfl

/-- Lift a `Cslib.Program.Exec` derivation for a program `c` syntactically free of `Op.grow`
(`∀ d t ht, Atom.op (.grow d t ht) ∉ c.ops`, including untaken branches and loop bodies) into
`CodeExecPeak`, preserving the initial per-address-space frontiers as exact peaks. `Atom.rand` is
excluded whenever executed by `instructionSet.eval`. -/
theorem CodeExecPeak.of_program_exec [DecidableEq ι] {w n : ℕ} {c : Code σ B r}
    {x y₀ : Data ι r} (hng : ∀ d t ht, Atom.op (.grow d t ht) ∉ c.ops)
    (h : Cslib.Program.Exec (instructionSet w σ B r) c x y₀ n) :
    CodeExecPeak w c x (fun y peak => y = y₀ ∧ peak = fun t => (x.addressSpaces t).frontier) n := by
  let P (a b y : Data ι r) (peak : ι → ℕ) : Prop :=
    y = b ∧ peak = (fun t => (a.addressSpaces t).frontier) ∧
      ∀ t, (y.addressSpaces t).frontier ≤ (a.addressSpaces t).frontier
  have join {a b d : Data ι r} {c₂ : Code σ B r} {n₂ : ℕ}
      (ih₂ : CodeExecPeak w c₂ b (P b d) n₂) :
      ∀ y peak₁, P a b y peak₁ →
        CodeExecPeak w c₂ y (fun z peak₂ => P a d z (fun t => max (peak₁ t) (peak₂ t))) n₂ := by
    rintro _ _ ⟨rfl, rfl, hle₁⟩
    exact ih₂.mono (fun _ _ ⟨hz, hpk, hle₂⟩ =>
      ⟨hz, hpk ▸ funext fun t => Nat.max_eq_left (hle₁ t),
        fun t => (hle₂ t).trans (hle₁ t)⟩) le_rfl
  have hmain : (∀ d t ht, Atom.op (.grow d t ht) ∉ c.ops) → CodeExecPeak w c x (P x y₀) n :=
    Cslib.Program.Exec.rec (I := instructionSet w σ B r)
      (motive := fun c a b n _ =>
        (∀ d t ht, Atom.op (.grow d t ht) ∉ c.ops) → CodeExecPeak w c a (P a b) n)
      (skip := fun _ => .skip ⟨rfl, rfl, fun _ => le_rfl⟩)
      (op := fun {a u v} ho hng' => by
        cases a with
        | rand => cases ho
        | op o =>
          have hle t := Op.eval_frontier_le_of_ne_grow ho fun d ht h =>
            hng' d t ht (h.symm ▸ List.mem_singleton_self _)
          exact .op ho ⟨rfl, funext fun t => Nat.max_eq_left (hle t), hle⟩)
      (seq := fun _ _ ih₁ ih₂ hng' =>
        (ih₁ fun d t ht hm => hng' d t ht (List.mem_append_left _ hm)).seq
          (join (ih₂ fun d t ht hm => hng' d t ht (List.mem_append_right _ hm))))
      (branch_pos := fun hc _ ih hng' =>
        (ih fun d t ht hm => hng' d t ht (List.mem_append_left _ hm)).branch_pos hc)
      (branch_neg := fun hc _ ih hng' =>
        (ih fun d t ht hm => hng' d t ht (List.mem_append_right _ hm)).branch_neg hc)
      (loop_exit := fun hc _ => .loop_exit hc ⟨rfl, rfl, fun _ => le_rfl⟩)
      (loop_iter := fun hc _ _ ihb ihl hng' => (ihb hng').loop_iter hc (join (ihl hng')))
      (loopUntil_exit := fun hc _ => .loopUntil_exit hc ⟨rfl, rfl, fun _ => le_rfl⟩)
      (loopUntil_iter := fun hc _ _ ihb ihl hng' => (ihb hng').loopUntil_iter hc (join (ihl hng')))
      h
  exact (hmain hng).mono (fun _ _ ⟨hy, hp, _⟩ => ⟨hy, hp⟩) le_rfl

end Cslib.WordRAM.AddressSpace

end
