/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.DataStructure.StateTransition

/-!
# Word-addressed memory as a state-transition specification

`Memory.spec w` is a memory oracle: the interface through which a data-structure implementation
reaches storage. Its state is the contents of every cell together with an allocation frontier.
Every address below the frontier is allocated, and allocation hands out the block that starts at
the frontier. The operations read a cell, write a cell, and allocate a block, either zeroed
(`alloc`, charged per cell) or with its old contents (`allocDirty`, charged one unit).

Admissibility carries the preconditions a word RAM needs. Accessed addresses must be allocated,
written values must fit a `w`-bit word, and the frontier after an allocation must fit. Under
these preconditions the frontier and every cell keep fitting a word (`WellFormed.step`), so an
allocated address fits too (`WellFormed.fits_of_lt_frontier`).

An implementation over this interface is an ordinary `Memory.Prog` program. Its correctness and
its operation charges are proved against `step` and `charge`, without registers or instruction
counts. `charge` is the memory-level currency; executing such a program on the word RAM is a
separate step that exchanges it into instructions. Allocation never reuses addresses, as in
`Cslib.WordRAM.alloc`, so blocks allocated at different times are disjoint
(`Cslib.WordRAM.Block.disjoint_of_le`). A program reuses memory by keeping a block it allocated.

## Main definitions

* `Memory.State`, `Memory.Op`, `Memory.step`, `Memory.valid`: cells and frontier, operations
  with their answers, the transition function and the admissibility preconditions.
* `Memory.spec`: the deterministic specification at word size `w`.
* `Memory.charge`: one unit per read, write and dirty allocation; `k + 1` for a zeroed block of
  `k` cells.
* `Memory.Prog`, `Memory.read`, `Memory.write`, `Memory.alloc`, `Memory.allocDirty`: programs
  over the oracle and its four one-call programs.
* `Memory.WellFormed`: the frontier and all cell contents fit a `w`-bit word.
* `Memory.ZeroAbove`: every cell at or above the frontier holds `0`.
* `Memory.State.init`: the word RAM's input convention as a memory state.

## Main results

* `Memory.WellFormed.write`, `Memory.WellFormed.clear`, `Memory.WellFormed.step`,
  `Memory.WellFormed.run`: cell writes, block clears, and admissible operations preserve
  well-formedness.
* `Memory.WellFormed.fits_of_lt_frontier`: allocated addresses fit a word.
* `Memory.one_le_charge`: every operation costs at least one unit.
* `Memory.frontier_le_step`, `Memory.frontier_le_run`: the frontier never decreases.
* `Memory.mem_step_of_lt_frontier`, `Memory.mem_step_of_frontier_le`: an operation changes an
  allocated cell only by writing it, and an admissible operation changes no cell at or above its
  resulting frontier.
* `Memory.invariant_run`, `Memory.invariant_clientState`: single-step state invariants lift to
  admissible histories and program runs.
* `Memory.ZeroAbove.write`, `Memory.ZeroAbove.clear`, `Memory.ZeroAbove.alloc`,
  `Memory.ZeroAbove.allocDirty`, `Memory.ZeroAbove.step`, `Memory.ZeroAbove.run`: preservation of
  zeroed memory above the frontier.
* `Memory.wellFormed_init`, `Memory.zeroAbove_init`: the input convention is well formed and zero
  above the frontier.
-/

@[expose] public section

namespace Cslib.DataStructure.Memory

open Cslib.WordRAM

/-- Memory: the contents of every cell, and the frontier below which cells are allocated. -/
@[ext]
structure State where
  /-- The contents of the cell at each address. -/
  mem : ℕ → ℕ
  /-- Every address below the frontier is allocated; the next block starts here. -/
  frontier : ℕ

/-- Operations on memory. Addresses are words computed by the caller. -/
inductive Op where
  /-- Read the cell at an address. -/
  | read (addr : ℕ)
  /-- Write a value to the cell at an address. -/
  | write (addr value : ℕ)
  /-- Allocate `count` zeroed cells at the frontier and return their base address. -/
  | alloc (count : ℕ)
  /-- Allocate `count` cells at the frontier without clearing them and return their base
  address. -/
  | allocDirty (count : ℕ)
  deriving DecidableEq

/-- The answer type of each operation: a read and an allocation return a word. -/
abbrev Op.Result : Op → Type
  | .read _ => ℕ
  | .write _ _ => Unit
  | .alloc _ => ℕ
  | .allocDirty _ => ℕ

/-- The transition of each operation. An allocation returns the old frontier. -/
def step (s : State) : (o : Op) → State × o.Result
  | .read a => (s, s.mem a)
  | .write a v => (⟨Function.update s.mem a v, s.frontier⟩, ())
  | .alloc k => (⟨clear s.mem s.frontier k, s.frontier + k⟩, s.frontier)
  | .allocDirty k => (⟨s.mem, s.frontier + k⟩, s.frontier)

/-- Admissibility at word size `w`: accessed addresses are allocated, written values fit a word,
and an allocation leaves a fitting frontier. -/
def valid (w : ℕ) (s : State) : Op → Prop
  | .read a => a < s.frontier
  | .write a v => a < s.frontier ∧ Fits w v
  | .alloc k => Fits w (s.frontier + k)
  | .allocDirty k => Fits w (s.frontier + k)

instance (w : ℕ) (s : State) (o : Op) : Decidable (valid w s o) := by
  cases o <;> unfold valid <;> infer_instance

/-- Word-addressed memory at word size `w`. -/
abbrev spec (w : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := State) (Op := Op) (Result := Op.Result) step (valid w)

/-- The memory-level currency: one unit per read, write and dirty allocation, and `k + 1` units
for a zeroed block of `k` cells. -/
def charge (_ : State) : Op → ℕ
  | .alloc k => k + 1
  | _ => 1

/-- Programs over the memory oracle. They are the clients of `Memory.spec w` at every word size. -/
abbrev Prog (α : Type) : Type := PFunctor.FreeM ⟨Op, Op.Result⟩ α

/-- Read the cell at address `a`. -/
abbrev read (a : ℕ) : Prog ℕ := PFunctor.FreeM.lift (P := ⟨Op, Op.Result⟩) (.read a)

/-- Write `v` to the cell at address `a`. -/
abbrev write (a v : ℕ) : Prog Unit := PFunctor.FreeM.lift (P := ⟨Op, Op.Result⟩) (.write a v)

/-- Allocate `k` zeroed cells and return their base address. -/
abbrev alloc (k : ℕ) : Prog ℕ := PFunctor.FreeM.lift (P := ⟨Op, Op.Result⟩) (.alloc k)

/-- Allocate `k` cells without clearing them and return their base address. -/
abbrev allocDirty (k : ℕ) : Prog ℕ :=
  PFunctor.FreeM.lift (P := ⟨Op, Op.Result⟩) (.allocDirty k)

@[simp] theorem step_read (s : State) (a : ℕ) : step s (.read a) = (s, s.mem a) := rfl

@[simp] theorem step_write (s : State) (a v : ℕ) :
    step s (.write a v) = (⟨Function.update s.mem a v, s.frontier⟩, ()) := rfl

@[simp] theorem step_alloc (s : State) (k : ℕ) :
    step s (.alloc k) = (⟨clear s.mem s.frontier k, s.frontier + k⟩, s.frontier) := rfl

@[simp] theorem step_allocDirty (s : State) (k : ℕ) :
    step s (.allocDirty k) = (⟨s.mem, s.frontier + k⟩, s.frontier) := rfl

@[simp] theorem valid_read (w : ℕ) (s : State) (a : ℕ) : valid w s (.read a) ↔ a < s.frontier :=
  Iff.rfl

@[simp] theorem valid_write (w : ℕ) (s : State) (a v : ℕ) :
    valid w s (.write a v) ↔ a < s.frontier ∧ Fits w v := Iff.rfl

@[simp] theorem valid_alloc (w : ℕ) (s : State) (k : ℕ) :
    valid w s (.alloc k) ↔ Fits w (s.frontier + k) := Iff.rfl

@[simp] theorem valid_allocDirty (w : ℕ) (s : State) (k : ℕ) :
    valid w s (.allocDirty k) ↔ Fits w (s.frontier + k) := Iff.rfl

@[simp] theorem charge_read (s : State) (a : ℕ) : charge s (.read a) = 1 := rfl

@[simp] theorem charge_write (s : State) (a v : ℕ) : charge s (.write a v) = 1 := rfl

@[simp] theorem charge_alloc (s : State) (k : ℕ) : charge s (.alloc k) = k + 1 := rfl

@[simp] theorem charge_allocDirty (s : State) (k : ℕ) : charge s (.allocDirty k) = 1 := rfl

/-- Every memory operation costs at least one unit, so the number of operations, hence the
glue run after them, is paid for by their charges. -/
theorem one_le_charge (s : State) (o : Op) : 1 ≤ charge s o := by
  cases o <;> simp

/-- Admissibility of a concrete history is decidable. -/
instance decidableValidHistory (w : ℕ) (s : State) (os : List Op) :
    Decidable ((spec w).ValidHistory s os) := by
  induction os generalizing s with
  | nil => exact isTrue trivial
  | cons o os ih =>
    exact decidable_of_iff (valid w s o ∧ (spec w).ValidHistory (step s o).1 os) Iff.rfl

/-! ## Frontier and frame -/

/-- No operation lowers the frontier. -/
theorem frontier_le_step (s : State) (o : Op) : s.frontier ≤ (step s o).1.frontier := by
  cases o <;> simp

/-- No sequence of operations lowers the frontier. -/
theorem frontier_le_run {w : ℕ} (s : State) (os : List Op) :
    s.frontier ≤ ((spec w).run s os).1.frontier := by
  induction os generalizing s with
  | nil => exact le_rfl
  | cons o os ih => exact (frontier_le_step s o).trans (ih _)

/-- An operation changes an allocated cell only by writing to it. Allocation clears cells at or
above the frontier only. -/
theorem mem_step_of_lt_frontier (s : State) (o : Op) {a : ℕ} (ha : a < s.frontier)
    (hw : ∀ v, o ≠ .write a v) : (step s o).1.mem a = s.mem a := by
  cases o with
  | read | allocDirty => rfl
  | write b v =>
    exact Function.update_of_ne (fun h => hw v (congrArg (Op.write · v) h.symm)) v s.mem
  | alloc k => exact clear_of_not_owns fun h => ha.not_ge h.1

/-- An admissible operation changes no cell at or above its resulting frontier: writes go below
the frontier, and an allocation clears only the block that it hands out. -/
theorem mem_step_of_frontier_le {w : ℕ} {s : State} {o : Op} (hv : valid w s o) {a : ℕ}
    (ha : (step s o).1.frontier ≤ a) : (step s o).1.mem a = s.mem a := by
  cases o with
  | read | allocDirty => rfl
  | write b v => exact Function.update_of_ne (hv.1.trans_le ha).ne' v s.mem
  | alloc k => exact clear_of_not_owns fun h => h.2.not_ge ha

/-- Any state invariant preserved by every admissible single operation is preserved by every
admissible history. -/
theorem invariant_run {w : ℕ} {P : State → Prop}
    (hstep : ∀ {s : State}, P s → ∀ {o : Op}, valid w s o → P (step s o).1)
    {s : State} (hs : P s) {os : List Op} (hv : (spec w).ValidHistory s os) :
    P ((spec w).run s os).1 := by
  induction os generalizing s with
  | nil => exact hs
  | cons o os ih => exact ih (hstep hs hv.1) hv.2

/-- Any state invariant preserved by every admissible single operation is preserved by every
admissible program run. -/
theorem invariant_clientState {w : ℕ} {P : State → Prop}
    (hstep : ∀ {s : State}, P s → ∀ {o : Op}, valid w s o → P (step s o).1)
    {α : Type} {s : State} (hs : P s) {p : Prog α}
    (hv : (spec w).ValidHistory s ((spec w).clientHistory s p)) :
    P ((spec w).clientState s p) :=
  (spec w).run_runClient p s ▸ invariant_run hstep hs hv

/-! ## Word fit -/

/-- The frontier and every cell fit a `w`-bit word. Admissible operations preserve this. -/
structure WellFormed (w : ℕ) (s : State) : Prop where
  /-- The frontier fits a word, hence so does every allocated address. -/
  frontier_fits : Fits w s.frontier
  /-- Every cell holds a word. -/
  mem_fits : ∀ a, Fits w (s.mem a)

/-- Allocated addresses fit a word. -/
theorem WellFormed.fits_of_lt_frontier {w : ℕ} {s : State} (h : WellFormed w s) {a : ℕ}
    (ha : a < s.frontier) : Fits w a :=
  h.frontier_fits.of_le ha.le

/-- Writing a `w`-bit word to any cell preserves well-formedness. -/
theorem WellFormed.write {w : ℕ} {s : State} (h : WellFormed w s) (a : ℕ) {v : ℕ}
    (hv : Fits w v) : WellFormed w ⟨Function.update s.mem a v, s.frontier⟩ :=
  ⟨h.frontier_fits, fun b => by
    rcases eq_or_ne b a with rfl | hb
    · simpa using hv
    · simpa [Function.update_of_ne hb] using h.mem_fits b⟩

/-- Clearing any block preserves well-formedness whenever the new frontier fits a word. -/
theorem WellFormed.clear {w : ℕ} {s : State} (h : WellFormed w s) {base k f' : ℕ}
    (hf : Fits w f') : WellFormed w ⟨Cslib.WordRAM.clear s.mem base k, f'⟩ :=
  ⟨hf, fun a => by
    change Fits w (if base ≤ a ∧ a < base + k then 0 else s.mem a)
    split
    · exact fits_zero w
    · exact h.mem_fits a⟩

/-- Admissible operations preserve well-formedness. -/
theorem WellFormed.step {w : ℕ} {s : State} (h : WellFormed w s) {o : Op} (hv : valid w s o) :
    WellFormed w (Memory.step s o).1 := by
  cases o with
  | read => exact h
  | write a v => exact h.write a hv.2
  | alloc k => exact h.clear hv
  | allocDirty k => exact ⟨hv, h.mem_fits⟩

/-- Admissible histories preserve well-formedness. -/
theorem WellFormed.run {w : ℕ} {s : State} (h : WellFormed w s) {os : List Op}
    (hv : (spec w).ValidHistory s os) : WellFormed w ((spec w).run s os).1 :=
  invariant_run WellFormed.step h hv

/-! ## Memory that is zero above the frontier -/

/-- Every cell at or above the frontier holds `0`, as in the word RAM's initial memory past the
input. A dirty allocation from such a state hands out a zeroed block at the cost of one unit. -/
def ZeroAbove (s : State) : Prop := ∀ a, s.frontier ≤ a → s.mem a = 0

/-- A dirty allocation keeps memory zero above the new frontier. -/
theorem ZeroAbove.allocDirty {s : State} (h : ZeroAbove s) (k : ℕ) :
    ZeroAbove ⟨s.mem, s.frontier + k⟩ :=
  fun a ha => h a ((Nat.le_add_right _ _).trans ha)

namespace ZeroAbove

/-- Writing below the frontier preserves `ZeroAbove`. -/
theorem write {s : State} (h : ZeroAbove s) {a v : ℕ} (ha : a < s.frontier) :
    ZeroAbove ⟨Function.update s.mem a v, s.frontier⟩ :=
  fun b hb => (Function.update_of_ne (ha.trans_le hb).ne' v s.mem).trans (h b hb)

/-- Clearing `[base, base + k)` preserves `ZeroAbove` at a new frontier `f'` whenever every cell
at or above `f'` either lies in the cleared block or was already at or above `s.frontier`. -/
theorem clear {s : State} (h : ZeroAbove s) {base k f' : ℕ}
    (hcov : ∀ a, f' ≤ a → (Block.mk base k).Owns a ∨ s.frontier ≤ a) :
    ZeroAbove ⟨Cslib.WordRAM.clear s.mem base k, f'⟩ := fun a ha =>
  if hown : base ≤ a ∧ a < base + k then clear_of_owns hown
  else (clear_of_not_owns hown).trans (h a ((hcov a ha).resolve_left hown))

/-- A zeroed allocation preserves `ZeroAbove`. -/
theorem alloc {s : State} (h : ZeroAbove s) (k : ℕ) :
    ZeroAbove ⟨Cslib.WordRAM.clear s.mem s.frontier k, s.frontier + k⟩ :=
  h.clear fun _ ha => .inr ((Nat.le_add_right _ _).trans ha)

/-- Every admissible single operation preserves `ZeroAbove`. -/
theorem step {w : ℕ} {s : State} (h : ZeroAbove s) {o : Op} (hv : valid w s o) :
    ZeroAbove (Memory.step s o).1 :=
  fun a ha => (mem_step_of_frontier_le hv ha).trans (h a ((frontier_le_step s o).trans ha))

/-- Every admissible history preserves `ZeroAbove`. -/
theorem run {w : ℕ} {s : State} (h : ZeroAbove s) {os : List Op}
    (hv : (spec w).ValidHistory s os) : ZeroAbove ((spec w).run s os).1 :=
  invariant_run ZeroAbove.step h hv

end ZeroAbove

/-! ## The input convention -/

/-- The word RAM's input convention (`Cslib.WordRAM.Data.init`) as a memory state: the input
length at address `0`, the input words at addresses `1, …, n`, and everything up to the input
allocated. -/
def State.init (input : List ℕ) : State :=
  ⟨(Data.init (r := 0) input).mem, input.length + 1⟩

/-- The input convention is well formed when the input and its frontier fit a word. -/
theorem wellFormed_init {w : ℕ} {input : List ℕ} (hin : InputFits w input)
    (hf : Fits w (input.length + 1)) : WellFormed w (State.init input) := by
  refine ⟨hf, fun a => ?_⟩
  change Fits w (if a = 0 then input.length else input.getD (a - 1) 0)
  split
  · exact hin.1
  · rw [List.getD_eq_getElem?_getD]
    cases hi : input[a - 1]? with
    | none => exact fits_zero w
    | some v => exact hin.2 v (List.mem_of_getElem? hi)

/-- The input convention is zero above the frontier. -/
theorem zeroAbove_init (input : List ℕ) : ZeroAbove (State.init input) :=
  fun a (ha : input.length + 1 ≤ a) => by
  change (if a = 0 then input.length else input.getD (a - 1) 0) = 0
  rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

end Cslib.DataStructure.Memory
