/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram
public import Mathlib.Algebra.Polynomial.Degree.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Tactic.Space
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases

/-!
# Clean-space catalytic step machines and catalytic counter programs

This module provides two reusable abstractions compiling directly into native deterministic
catalytic multi-tape Turing machines (`Cslib.Complexity.CSPACE` and `Cslib.Complexity.CL`,
defined in `CslibFrontier.Computability.Complexity.Classes.CatalyticSpace` with the `c ≤ 2 ^ s`
addressability bound).

1. **`Cslib.Complexity.CatalyticStepMachine`**: an abstract two-way machine with clean state `σ`
   whose macro-step inspects `(state, inSym, catSym)` and either halts with a Boolean answer or
   updates `state`, moves the read-only input head by `StepDir`, optionally flips the binary bit
   under the catalytic head, and moves the catalytic head by `StepDir`. Whenever the transition is
   computable in space linear in the encoded state and reachable states have encodings of length
   `O(log n)`, the decided language lies in `CL` (`CatalyticStepMachine.mem_CL`).
2. **`Cslib.Complexity.CatalyticCounterProgram`**: a register program reusing
   `Turing.CounterProgram.Expr` augmented with `inRead`, `catRead`, and `catFlip` instructions at
   arbitrary expression-addressed positions, together with block-placement (`codeAt_of_prefix`,
   `codeAt_append`) and reachability combinators (`Reaches.assign`, `Reaches.assign_bound`,
   `Reaches.assign_pair`, `Reaches.lt`, `Reaches.inRead`, `Reaches.catRead`, `Reaches.catFlip`,
   `Reaches.forLoop_init`, `Reaches.forLoop_or_rej`, `Reaches.forLoop_or_rej_init`,
   `Reaches.unaryRead`). Both heads
   advance only while the current cell is non-blank (`some _`), so head indices never exceed the
   tape length even when the catalytic tape has length `0` or an expression evaluates out of range
   (`CatalyticCounterProgram.mem_CL`).

Both compilers preserve `IsBinaryCatalytic` unconditionally by hardware: a flip maps `some b` to
`some (!b)` and leaves `none` unchanged.
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM CatalyticStep

/-! ### Directions, step inputs, step actions, and header encodings -/

/-- Single-cell head movement direction for a catalytic step machine. -/
inductive StepDir : Type where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Convert `StepDir` to `SignType` for `MultiTapeTM` head movements. -/
@[expose] def StepDir.toSign : StepDir → SignType
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Convert `StepDir` to `ℤ` (`-1`, `0`, or `1`). -/
@[expose] def StepDir.toInt : StepDir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- First bit of the 2-bit encoding of `StepDir`. -/
@[expose] def StepDir.bit0 : StepDir → Bool
  | .left => false
  | .stay => false
  | .right => true

/-- Second bit of the 2-bit encoding of `StepDir`. -/
@[expose] def StepDir.bit1 : StepDir → Bool
  | .left => true
  | .stay => false
  | .right => false

/-- Decode two header bits into `StepDir`. -/
@[expose] def StepDir.ofBits : Bool → Bool → StepDir
  | false, true => .left
  | true, false => .right
  | _, _ => .stay

@[simp] theorem StepDir.ofBits_bits (d : StepDir) :
    StepDir.ofBits d.bit0 d.bit1 = d := by
  cases d <;> rfl

/-- First bit of the fixed 2-bit encoding of `Option Bool` (`isSome`). -/
@[expose] def optBit0 : Option Bool → Bool
  | none => false
  | some _ => true

/-- Second bit of the fixed 2-bit encoding of `Option Bool` (`getD false`). -/
@[expose] def optBit1 : Option Bool → Bool
  | none => false
  | some b => b

/-- Decode two header bits into `Option Bool`. -/
@[expose] def optOfBits : Bool → Bool → Option Bool
  | false, _ => none
  | true, b => some b

@[simp] theorem optOfBits_bits (o : Option Bool) : optOfBits (optBit0 o) (optBit1 o) = o := by
  cases o <;> rfl

/-- Fixed 4-bit header encoding `(inSym, catSym)`. -/
@[expose] def headerBits (inSym catSym : Option Bool) : List Bool :=
  [optBit0 inSym, optBit1 inSym, optBit0 catSym, optBit1 catSym]

/-- Input passed to one macro-step of a catalytic step machine. -/
structure StepInput (σ : Type*) : Type _ where
  /-- Current clean state. -/
  state : σ
  /-- Current symbol under the read-only input head (`none` on endmarkers). -/
  inSym : Option Bool
  /-- Current symbol under the catalytic tape head (`none` outside `[0, c)`). -/
  catSym : Option Bool

/-- Output of one macro-step of a catalytic step machine. -/
inductive StepAction (σ : Type*) : Type _ where
  /-- Halt and emit `[accept]`. -/
  | halt (accept : Bool)
  /-- Move to `next`, shift the input head by `inDir`, flip the catalytic bit if `catFlip`, and
  shift the catalytic head by `catDir`. -/
  | cont (next : σ) (inDir : StepDir) (catFlip : Bool) (catDir : StepDir)

/-- Unframed encoding of `StepInput σ`: 4 fixed header bits followed by `encS state`. -/
@[expose] def encStepInput {σ : Type} (encS : σ ↪ List Bool) : StepInput σ ↪ List Bool where
  toFun x := headerBits x.inSym x.catSym ++ encS x.state
  inj' a b h := by
    rcases a with ⟨sa, ia, ca⟩
    rcases b with ⟨sb, ib, cb⟩
    simp only [headerBits, List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨h0, h1, h2, h3, hs⟩
    have hi : ia = ib := by
      rw [← optOfBits_bits ia, ← optOfBits_bits ib, h0, h1]
    have hc : ca = cb := by
      rw [← optOfBits_bits ca, ← optOfBits_bits cb, h2, h3]
    rw [encS.injective hs, hi, hc]

@[simp] theorem length_encStepInput {σ : Type} (encS : σ ↪ List Bool) (x : StepInput σ) :
    (encStepInput encS x).length = 4 + (encS x.state).length := by
  simp only [encStepInput, headerBits, Function.Embedding.coeFn_mk, List.length_append,
    List.length_cons, List.length_nil]

/-- Unframed encoding of `StepAction σ`: `[false, b]` for `.halt b`, and a fixed 6-bit header
`[true, id0, id1, flip, cd0, cd1]` followed by `encS next` for `.cont`. -/
@[expose] def encStepAction {σ : Type} (encS : σ ↪ List Bool) : StepAction σ ↪ List Bool where
  toFun
    | .halt b => [false, b]
    | .cont s idir flip cdir =>
      [true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ encS s
  inj' a b h := by
    cases a with
    | halt ba =>
      cases b with
      | halt bb =>
        simp only [List.cons.injEq, and_true, true_and] at h
        exact congrArg StepAction.halt h
      | cont _ _ _ _ => simp at h
    | cont sa ia fa ca =>
      cases b with
      | halt _ => simp at h
      | cont sb ib fb cb =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        rcases h with ⟨h0, h1, h2, h3, h4, hs⟩
        have hi : ia = ib := by rw [← StepDir.ofBits_bits ia, ← StepDir.ofBits_bits ib, h0, h1]
        have hc : ca = cb := by rw [← StepDir.ofBits_bits ca, ← StepDir.ofBits_bits cb, h3, h4]
        rw [encS.injective hs, hi, h2, hc]

@[simp] theorem length_encStepAction_halt {σ : Type} (encS : σ ↪ List Bool) (b : Bool) :
    (encStepAction encS (.halt b)).length = 2 := rfl

@[simp] theorem length_encStepAction_cont {σ : Type} (encS : σ ↪ List Bool) (s : σ)
    (idir : StepDir) (flip : Bool) (cdir : StepDir) :
    (encStepAction encS (.cont s idir flip cdir)).length = 6 + (encS s).length := by
  change ([true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ encS s).length =
    6 + (encS s).length
  simp only [List.length_append, List.length_cons, List.length_nil]

/-! ### `ComputableInSpaceWithOutput` combinators for `StepInput` and `StepAction` -/

private theorem stepInput_bits {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : StepInput σ => encStepInput encS x)
      (encStepInput encS) encBits fun x => (encStepInput encS x).length :=
  (ComputableInSpaceWithOutput.of_inO
    (ComputableInOWithOutput.id' (encMid := encStepInput encS))).of_enc_eq fun _ => rfl

private theorem stepInput_opt_inSpace {σ : Type} (encS : σ ↪ List Bool) (k : ℕ) :
    ComputableInSpaceWithOutput
      (fun x : StepInput σ =>
        if (encStepInput encS x).getD k false then
          some ((encStepInput encS x).getD (k + 1) false)
        else none)
      (encStepInput encS) (encOption encBool) fun x => (encStepInput encS x).length := by
  have := stepInput_bits encS
  space

/-- Extract `StepInput.state` in linear space. -/
theorem computableInSpace_stepInput_state {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : StepInput σ => x.state)
      (encStepInput encS) encS fun x => (encStepInput encS x).length := by
  refine (ComputableInSpaceWithOutput.budget_comp_linear ComputableInSpaceWithOutput.bitsDrop
    (ComputableInSpaceWithOutput.budget_prod (stepInput_bits encS)
      (ComputableInSpaceWithOutput.budget_const 4))).of_enc_eq fun x => ?_
  simp [encBits_apply, encStepInput, headerBits]

/-- Extract `StepInput.inSym` in linear space. -/
theorem computableInSpace_stepInput_inSym {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : StepInput σ => x.inSym)
      (encStepInput encS) (encOption encBool) fun x => (encStepInput encS x).length :=
  (stepInput_opt_inSpace encS 0).of_enc_eq fun ⟨_, o, _⟩ => by
    cases o <;> simp [encStepInput, headerBits, optBit0, optBit1]

/-- Extract `StepInput.catSym` in linear space. -/
theorem computableInSpace_stepInput_catSym {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : StepInput σ => x.catSym)
      (encStepInput encS) (encOption encBool) fun x => (encStepInput encS x).length :=
  (stepInput_opt_inSpace encS 2).of_enc_eq fun ⟨_, _, o⟩ => by
    cases o <;> simp [encStepInput, headerBits, optBit0, optBit1]

private theorem append_constBits_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (pfx : List Bool) {f : α → List Bool} (hf : ComputableInSpaceWithOutput f encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun a => pfx ++ f a) encIn encBits Bs :=
  ((ComputableInSpaceWithOutput.constZero pfx).append hf (encB := encBits) fun _ => rfl).mono_le
    fun _ => by simp

/-- Construct `StepAction.halt` in linear space. -/
theorem computableInSpace_stepAction_halt {α σ : Type} {encIn : α ↪ List Bool}
    (encS : σ ↪ List Bool) {Bs : α → ℕ} {f : α → Bool}
    (hf : ComputableInSpaceWithOutput f encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun a => StepAction.halt (σ := σ) (f a))
      encIn (encStepAction encS) Bs :=
  (append_constBits_inSpace [false]
    (hf.of_enc_eq (encC := encBits) (g := fun a => [f a]) fun _ => rfl)).of_enc_eq fun _ => by
    simp [encStepAction, encBits_apply]

/-- Construct `StepAction.cont` with constant directions and constant flip flag in linear space. -/
theorem computableInSpace_stepAction_cont_const {α σ : Type} {encIn : α ↪ List Bool}
    (encS : σ ↪ List Bool) {Bs : α → ℕ} {f : α → σ}
    (hf : ComputableInSpaceWithOutput f encIn encS Bs)
    (idir : StepDir) (flip : Bool) (cdir : StepDir) :
    ComputableInSpaceWithOutput (fun a => StepAction.cont (f a) idir flip cdir)
      encIn (encStepAction encS) Bs :=
  (append_constBits_inSpace [true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1]
    (hf.of_enc_eq (encC := encBits) (g := fun a => encS (f a)) fun _ => rfl)).of_enc_eq
    fun _ => by simp [encStepAction, encBits_apply]

/-- Construct `StepAction.cont` with dynamic directions and flip flag in linear space. -/
theorem computableInSpace_stepAction_cont {α σ : Type} {encIn : α ↪ List Bool}
    (encS : σ ↪ List Bool) {Bs : α → ℕ} {f : α → σ}
    (hf : ComputableInSpaceWithOutput f encIn encS Bs)
    {idir cdir : α → StepDir} {flip : α → Bool}
    (hid0 : ComputableInSpaceWithOutput (fun a => (idir a).bit0) encIn encBool Bs)
    (hid1 : ComputableInSpaceWithOutput (fun a => (idir a).bit1) encIn encBool Bs)
    (hflip : ComputableInSpaceWithOutput flip encIn encBool Bs)
    (hcd0 : ComputableInSpaceWithOutput (fun a => (cdir a).bit0) encIn encBool Bs)
    (hcd1 : ComputableInSpaceWithOutput (fun a => (cdir a).bit1) encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun a => StepAction.cont (f a) (idir a) (flip a) (cdir a))
      encIn (encStepAction encS) Bs := by
  have bcat {g : α → Bool} (hg : ComputableInSpaceWithOutput g encIn encBool Bs)
      {h : α → List Bool} (hh : ComputableInSpaceWithOutput h encIn encBits Bs) :
      ComputableInSpaceWithOutput (fun a => g a :: h a) encIn encBits Bs :=
    ((hg.of_enc_eq (encC := encBits) (g := fun a => [g a]) fun _ => rfl).append hh
      fun _ => rfl).weaken ⟨2, fun _ => by
        dsimp only
        omega⟩
  exact (bcat (ComputableInSpaceWithOutput.budget_const true) (bcat hid0 (bcat hid1 (bcat hflip
    (bcat hcd0 (bcat hcd1 (hf.of_enc_eq fun _ => rfl))))))).of_enc_eq fun _ => rfl

/-- Evaluate a fixed natural-number polynomial on a space-bounded natural-number output within
the same space budget `Bs`. -/
theorem budget_polyEval {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (p : Polynomial ℕ) {f : α → ℕ} (hf : ComputableInSpaceWithOutput f encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => p.eval (f x)) encIn encNat Bs := by
  have hsum : ∀ k : ℕ, ComputableInSpaceWithOutput
      (fun x => ∑ i ∈ Finset.range k, p.coeff i * f x ^ i) encIn encNat Bs := fun k => by
    induction k with
    | zero => simpa using (by space : ComputableInSpaceWithOutput (fun _ => 0) encIn encNat Bs)
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      space
  simpa only [Polynomial.eval_eq_sum_range] using hsum (p.natDegree + 1)

/-! ### Abstract `CatalyticStepMachine` semantics -/

/-- Flip cell `z` of a `ℤ`-indexed tape if it holds `some b`; leave `none` unchanged. -/
@[expose] def flipCell (tape : ℤ → Option Bool) (z : ℤ) : ℤ → Option Bool :=
  Function.update tape z ((tape z).map Bool.not)

theorem isBinaryCatalytic_flipCell {c : ℕ} {tape : ℤ → Option Bool} {pos : ℤ}
    (h : IsBinaryCatalytic c tape pos) : IsBinaryCatalytic c (flipCell tape pos) pos :=
  ⟨h.1, h.2.1, fun z => by
    by_cases hz : z = pos <;> cases htz : tape z <;> simpa [flipCell, hz, htz] using h.2.2 z⟩

/-- A two-way catalytic step machine with abstract clean state `σ`. -/
structure CatalyticStepMachine (σ : Type*) : Type _ where
  /-- Initial clean state. -/
  init : σ
  /-- Macro-step transition inspecting `(state, inSym, catSym)`. -/
  step : StepInput σ → StepAction σ

/-- Abstract configuration of a `CatalyticStepMachine` on input `w`. -/
structure CatalyticStepCfg (σ : Type*) (w : List Bool) : Type _ where
  /-- Current clean state, or `none` once halted. -/
  state : Option σ
  /-- Emitted output bit once halted (`none` while running). -/
  out : Option Bool
  /-- Input head position in `0, …, w.length + 1` (starts at `1`). -/
  inPos : Fin (w.length + 2)
  /-- Full catalytic tape contents. -/
  catTape : ℤ → Option Bool
  /-- Catalytic head position (starts at `0`). -/
  catPos : ℤ

/-- Initial abstract configuration on `(w, τ)`. -/
@[expose] def CatalyticStepMachine.initCfg {σ : Type*} (M : CatalyticStepMachine σ)
    (w τ : List Bool) : CatalyticStepCfg σ w where
  state := some M.init
  out := none
  inPos := ⟨1, by omega⟩
  catTape := catalyticTape τ
  catPos := 0

/-- Read input symbol at `p : Fin (w.length + 2)` matching `MultiTapeTM.Cfg.inputSymbol`. -/
@[expose] def inputSymAt (w : List Bool) (p : Fin (w.length + 2)) : Option Bool :=
  if h : 1 ≤ p.val ∧ p.val ≤ w.length then some (w[p.val - 1]'(by omega)) else none

/-- Apply one macro-step transition function `step` to abstract configuration `c` on input `w`. -/
@[expose] def CatalyticStepCfg.stepWith {σ : Type*} (w : List Bool)
    (step : StepInput σ → StepAction σ) (c : CatalyticStepCfg σ w) : CatalyticStepCfg σ w :=
  match c.state with
  | none => c
  | some s =>
    match step ⟨s, inputSymAt w c.inPos, c.catTape c.catPos⟩ with
    | .halt b => { c with state := none, out := some b }
    | .cont s' idir flip cdir =>
      { state := some s'
        out := none
        inPos := moveInputPos c.inPos idir.toSign
        catTape := if flip then flipCell c.catTape c.catPos else c.catTape
        catPos := c.catPos + cdir.toInt }

/-- One abstract macro-step of `M` on input `w`. -/
@[expose] def CatalyticStepMachine.macroStep {σ : Type*} (M : CatalyticStepMachine σ)
    (w : List Bool) (c : CatalyticStepCfg σ w) : CatalyticStepCfg σ w :=
  match c.state with
  | none => c
  | some s =>
    match M.step ⟨s, inputSymAt w c.inPos, c.catTape c.catPos⟩ with
    | .halt b => { c with state := none, out := some b }
    | .cont s' idir flip cdir =>
      { state := some s'
        out := none
        inPos := moveInputPos c.inPos idir.toSign
        catTape := if flip then flipCell c.catTape c.catPos else c.catTape
        catPos := c.catPos + cdir.toInt }

/-! ### Compositional `MultiTapeTM` compiler for `CatalyticStepMachine` -/

/-- `inputSymAt` agrees with `Turing.inputSymbolAt` (and hence `Turing.inputAt`). -/
theorem inputSymAt_eq_inputSymbolAt (w : List Bool) (p : Fin (w.length + 2)) :
    inputSymAt w p = inputSymbolAt w p := by
  dsimp only [inputSymAt, inputSymbolAt]
  split_ifs with h1 h0
  · omega
  · exact (List.getElem?_eq_getElem (by omega)).symm
  · rfl
  · exact (List.getElem?_eq_none (by omega)).symm

/-- Catalytic configuration holding clean words `ws` (heads at `0`) on tapes `Fin.castSucc` and
preloaded catalytic tape `(catTape, catPos)` on `Fin.last k`. -/
@[expose] def catCfg {k : ℕ} {State : Type*} (w : List Bool) (q : Option State)
    (inPos : Fin (w.length + 2)) (ws : Fin k → List Bool)
    (catTape : ℤ → Option Bool) (catPos : ℤ) (out : List Bool) :
    Cfg (k + 1) Bool State w where
  state := q
  inputPos := inPos
  workTapes := Fin.lastCases catTape fun i => tapeOfList (ws i)
  workTapePos := Fin.lastCases catPos fun _ => 0
  output := out

/-- Step-by-step catalytic safety invariant: clean heads in `[-s, s]` and tape `Fin.last k`
strictly binary on `[0, cb)` with head in `[-1, cb]`. -/
@[expose] def CatSafe {k : ℕ} {State : Type*} {w : List Bool} (s cb : ℕ)
    (cfg : Cfg (k + 1) Bool State w) : Prop :=
  CleanInWindow s cfg ∧
    IsBinaryCatalytic cb (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))

/-- Replacing the control state of a configuration preserves `CatSafe`. -/
theorem catSafe_withState {k : ℕ} {S₀ S₁ : Type*} {w : List Bool} {s cb : ℕ}
    {cfg : Cfg (k + 1) Bool S₀ w} {q : Option S₁} :
    CatSafe s cb (cfg.withState q) ↔ CatSafe s cb cfg := Iff.rfl

/-- A `catCfg` with all clean heads at `0` satisfies `CatSafe` whenever the catalytic tape does. -/
theorem catSafe_catCfg {k : ℕ} {State : Type*} {w : List Bool} {s cb : ℕ}
    {q : Option State} {inPos : Fin (w.length + 2)} {ws : Fin k → List Bool}
    {catTape : ℤ → Option Bool} {catPos : ℤ} {out : List Bool}
    (hbin : IsBinaryCatalytic cb catTape catPos) :
    CatSafe s cb (catCfg w q inPos ws catTape catPos out) :=
  ⟨fun i => by simp [catCfg], by simpa [catCfg] using hbin⟩

/-- Compositional catalytic run: started at `c.withState (some tm.q₀)`, `tm` halts by step `t`
at `c'.withState none` while maintaining `CatSafe s cb` at every step `r ≤ t`. -/
structure CatRuns {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    {w : List Bool} (s cb : ℕ) (c c' : Cfg (k + 1) Bool Unit w) (t : ℕ) : Prop where
  /-- Final configuration reached at step `t`. -/
  run_eq : tm.runFrom (c.withState (some tm.q₀)) t = c'.withState none
  /-- Catalytic safety holds at every intermediate step `r ≤ t`. -/
  safe : ∀ r ≤ t, CatSafe s cb (tm.runFrom (c.withState (some tm.q₀)) r)

/-- A halting `CatRuns` maintains `CatSafe` at all steps `r : ℕ`, including after halting. -/
theorem CatRuns.safe_all {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {w : List Bool} {s cb t : ℕ} {c c' : Cfg (k + 1) Bool Unit w}
    (h : CatRuns tm s cb c c' t) (r : ℕ) :
    CatSafe s cb (tm.runFrom (c.withState (some tm.q₀)) r) :=
  (le_or_gt r t).elim (h.safe r) fun hgt => by
    rw [runFrom_eq_of_halt _ _ hgt.le (h.run_eq ▸ rfl)]
    exact h.safe t le_rfl

/-- Sequential composition of two `CatRuns` executions. -/
theorem CatRuns.seq {k : ℕ} {S₀ S₁ : Type*}
    {tm₀ : MultiTapeTM (k + 1) Bool S₀} {tm₁ : MultiTapeTM (k + 1) Bool S₁}
    {w : List Bool} {s cb t₀ t₁ : ℕ} {c₀ c₁ c₂ : Cfg (k + 1) Bool Unit w}
    (h₀ : CatRuns tm₀ s cb c₀ c₁ t₀) (h₁ : CatRuns tm₁ s cb c₁ c₂ t₁) :
    CatRuns (tm₀.seq tm₁) s cb c₀ c₂ (t₀ + t₁) where
  run_eq := runFrom_seq h₀.run_eq rfl h₁.run_eq rfl
  safe r _ := (catSafe_withState (q := some ())).mp <|
    withState_runFrom_seq (P := CatSafe s cb) (tm₁ := tm₁) h₀.run_eq rfl
      (fun m hm => catSafe_withState.mpr (h₀.safe m hm.le))
      (fun n => catSafe_withState.mpr (h₁.safe_all n)) r

/-- Multi-step safe execution of a `(k + 1)`-tape catalytic machine between arbitrary
configurations (compositional building block for straight-line `CatRuns` proofs). -/
private structure CatSteps {k : ℕ} {State : Type*} (tm : MultiTapeTM (k + 1) Bool State)
    {w : List Bool} (s cb : ℕ) (c c' : Cfg (k + 1) Bool State w) (t : ℕ) : Prop where
  run_eq : tm.runFrom c t = c'
  safe : ∀ r ≤ t, CatSafe s cb (tm.runFrom c r)

private theorem CatSteps.refl {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {w : List Bool} {s cb : ℕ} {c : Cfg (k + 1) Bool State w} (hs : CatSafe s cb c) :
    CatSteps tm s cb c c 0 where
  run_eq := rfl
  safe _ hr := Nat.eq_zero_of_le_zero hr ▸ hs

private theorem CatSteps.step {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {w : List Bool} {s cb t : ℕ} {c₀ c₁ c₂ : Cfg (k + 1) Bool State w}
    (hstep : tm.step c₀ = c₁) (hs : CatSafe s cb c₀) (hrest : CatSteps tm s cb c₁ c₂ t) :
    CatSteps tm s cb c₀ c₂ (t + 1) where
  run_eq := by simpa only [runFrom, Function.iterate_succ_apply, hstep] using hrest.run_eq
  safe
    | 0, _ => hs
    | r + 1, hr => by
      simpa only [runFrom, Function.iterate_succ_apply, hstep] using hrest.safe r (by omega)

private theorem CatSteps.toCatRuns {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {w : List Bool} {s cb t : ℕ} {c c' : Cfg (k + 1) Bool Unit w}
    {c₀ c₁ : Cfg (k + 1) Bool State w}
    (hstart : c.withState (some tm.q₀) = c₀) (hend : c₁ = c'.withState none)
    (h : CatSteps tm s cb c₀ c₁ t) : CatRuns tm s cb c c' t where
  run_eq := by rw [hstart, h.run_eq, hend]
  safe r hr := hstart ▸ h.safe r hr

/-- Lift any clean `k`-tape `TransformsTapes` machine onto the `k` clean tapes `Fin.castSucc`
of a `(k + 1)`-tape catalytic machine via `freezeInput` + `extendTapes Fin.castSuccEmb`,
keeping `inputPos`, `catTape`, and `catPos` invariant at every step. -/
noncomputable abbrev liftClean {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) : MultiTapeTM (k + 1) Bool State :=
  tm.freezeInput.extendTapes Fin.castSuccEmb

/-- Lifting a clean `TransformsTapes` computation produces a safe `CatRuns` preserving the
input head and catalytic tape. -/
theorem CatRuns.of_clean {k : ℕ} {State : Type*} {tm : MultiTapeTM k Bool State}
    {P : List Bool → (Fin k → List Bool) → Prop}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    {t sc s cb : ℕ} (h : TransformsTapes tm P Q t sc) (hsc : sc ≤ s)
    {w : List Bool} {inPos : Fin (w.length + 2)} {ws : Fin k → List Bool} (hP : P [] ws)
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out : List Bool} :
    ∃ ws' emitted, Q [] ws ws' emitted ∧
      CatRuns (liftClean tm) s cb
        (catCfg w none inPos ws catTape catPos out)
        (catCfg w none inPos ws' catTape catPos (out ++ emitted)) t := by
  obtain ⟨ws', emitted, hrun, hQ, hsp⟩ := transformsTapes_iff_runFrom.mp h [] ws out hP
  have hview : viewCfg Fin.castSuccEmb
      ((catCfg (State := Unit) w none inPos ws catTape catPos out).withState
        (some (liftClean tm).q₀)) =
      FreezeInput.atPos inPos (wordsCfg [] (some tm.q₀) ws out) :=
    Cfg.ext rfl rfl
      (funext fun _ => by simp [viewCfg, catCfg, Cfg.withState, FreezeInput.atPos, wordsCfg])
      (funext fun _ => by simp [viewCfg, catCfg, Cfg.withState, FreezeInput.atPos, wordsCfg]) rfl
  refine ⟨ws', emitted, hQ, ?_, fun r hr => ?_⟩
  · rw [liftClean, runFrom_extendTapes, hview, FreezeInput.runFrom_atPos, hrun, embed_castSucc]
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      induction i using Fin.lastCases <;>
      simp [catCfg, Cfg.withState, FreezeInput.atPos, wordsCfg]
  · rw [liftClean, runFrom_extendTapes, hview, FreezeInput.runFrom_atPos, embed_castSucc]
    refine ⟨fun i => ?_, by simpa [catCfg, Cfg.withState] using hbin⟩
    have hicc := Finset.mem_Icc.mp (visitedByTapeHead_subset_Icc (tm := tm)
      (wordsCfg [] (some tm.q₀) ws out) (i := i) rfl hsp
      (MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨r, hr, rfl⟩))
    simp only [Fin.lastCases_castSucc, FreezeInput.atPos]
    omega

/-- Loop combinator for `CatRuns` using `whileCond` and `RunsBetweenWhileCond.step_check`,
preserving an explicit upper bound on the total step count. -/
private theorem CatRuns.whileLoop {k : ℕ} {State : Type*}
    {cond : Option Bool → (Fin (k + 1) → Option Bool) → Bool}
    {body : MultiTapeTM (k + 1) Bool State} {w : List Bool} {s cb : ℕ}
    (cfg : ℕ → Cfg (k + 1) Bool Unit w) (T B : ℕ) (tB : ℕ → ℕ)
    (hround : ∀ i < T, cond (cfg i).inputSymbol (cfg i).workTapeSymbols = true ∧
      CatRuns body s cb (cfg i) (cfg (i + 1)) (tB i) ∧ tB i ≤ B)
    (hend : cond (cfg T).inputSymbol (cfg T).workTapeSymbols = false)
    (hsafeT : CatSafe s cb (cfg T)) :
    ∃ Ttot ≤ T * (B + 1) + 1, CatRuns (whileCond cond body) s cb (cfg 0) (cfg T) Ttot := by
  let loop := whileCond cond body
  have hrec (n : ℕ) (hn : n ≤ T) : ∃ τ ≤ n * (B + 1),
      loop.runFrom ((cfg 0).withState (some (.inr ()))) τ = (cfg n).withState (some (.inr ())) ∧
      ∀ r ≤ τ, CatSafe s cb (loop.runFrom ((cfg 0).withState (some (.inr ()))) r) := by
    induction n with
    | zero =>
      refine ⟨0, Nat.zero_le _, rfl, fun r hr => ?_⟩
      obtain rfl := Nat.eq_zero_of_le_zero hr
      exact catSafe_withState.mpr (T.eq_zero_or_pos.elim (· ▸ hsafeT) fun h =>
        catSafe_withState.mp ((hround 0 h).2.1.safe 0 (Nat.zero_le _)))
    | succ n ih =>
      obtain ⟨τ, hτle, hτ, hsafe_pre⟩ := ih (by omega)
      obtain ⟨hcond, hbody, htBle⟩ := hround n (by omega)
      obtain ⟨u, hu, hhalt⟩ := exists_haltsAt (tm := body) (hbody.run_eq ▸ rfl :
        (body.runFrom ((cfg n).withState (some body.q₀)) (tB n)).Halted)
      have hstart : loop.step ((cfg n).withState (some (.inr ()))) =
          ((cfg n).withState (some body.q₀)).mapState (handOver ()) := by
        rw [RunsBetweenWhileCond.step_check, hcond]
        rfl
      refine ⟨τ + (1 + u), by nlinarith, ?_,
        fun r hr => (le_or_gt r τ).elim (hsafe_pre r) fun _ => ?_⟩
      · rw [runFrom_add, hτ, runFrom_add, runFrom_one, hstart,
          hhalt.runFrom_combine_left (handOver_some ()) le_rfl, ← hhalt.runFrom_eq hu,
          hbody.run_eq]
        rfl
      · rw [show r = τ + (1 + (r - τ - 1)) by omega, runFrom_add, hτ, runFrom_add, runFrom_one,
          hstart, hhalt.runFrom_combine_left (handOver_some ()) (by omega)]
        exact hbody.safe _ (by omega)
  obtain ⟨τ, hτle, hτ, hsafe⟩ := hrec T le_rfl
  have hfin : loop.runFrom ((cfg 0).withState (some (.inr ()))) (τ + 1) =
      (cfg T).withState none := by
    rw [runFrom_add, hτ, runFrom_one, RunsBetweenWhileCond.step_check, hend]
    rfl
  exact ⟨τ + 1, by omega, hfin, fun r hr => (lt_or_eq_of_le hr).elim
    (fun h1 => hsafe r (Nat.le_of_lt_succ h1))
    (fun h1 => h1 ▸ hfin.symm ▸ catSafe_withState.mpr hsafeT)⟩

/-! #### Clean word-writing and header-stripping machines -/

/-- Write a constant Boolean word `w₀` onto blank clean tape `t : Fin K`. -/
theorem exists_writeConstTape {K : ℕ} (w₀ : List Bool) (t : Fin K) :
    ∃ (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (tW : ℕ),
      TransformsTapes tm (fun inp ws => inp = [] ∧ ws t = [])
        (fun _ ws ws' e => ws' = Function.update ws t w₀ ∧ e = [])
        tW (2 * w₀.length + K + 4) := by
  obtain ⟨c, hconst⟩ :=
    computableInTimeAndSpace_of_const (α := List Bool) (β := List Bool)
      (encIn := encBits) (encOut := encBits) w₀
  obtain ⟨S, hFin, tm0, htm0⟩ := hconst.exists_no_work_tapes
  have htidy : (tm0.seq (rewindInput Bool)).ComputesTidilyInTimeAndSpace [] w₀ (2 * c + 2) 0 :=
    (htm0 []).computesTidily_seq_rewindInput
  refine ⟨_, inferInstance,
    (tm0.seq (rewindInput Bool)).outputToWord.extendTapes (tapeEmb t),
    2 * c + 2 + w₀.length + 2, ?_⟩
  exact (htidy.outputToWord_extendTapes (tapeEmb t)).imp
    (fun _ ws ⟨hin, ht⟩ => ⟨hin, fun j => by simpa [Fin.fin_one_eq_zero j] using ht⟩)
    (fun _ ws ws' e _ ⟨hws', he⟩ => ⟨by simpa [Fin.last] using hws', he⟩)
    le_rfl (by omega)

/-- Finite-state transducer dropping the 6-bit action header and prepending 4 slot zeros. -/
private def drop6Slot4T : Transducer Bool (Fin 7) where
  q₀ := 0
  step q b := match q.val with
    | 0 => (1, [])
    | 1 => (2, [])
    | 2 => (3, [])
    | 3 => (4, [])
    | 4 => (5, [false, false])
    | 5 => (6, [false, false])
    | _ => (6, [b])
  final _ := []
  length_step_le q b := by fin_cases q <;> simp
  length_final_le _ := by simp

private theorem drop6Slot4T_run_six : ∀ s : List Bool, drop6Slot4T.run 6 s = s
  | [] => rfl
  | b :: s => congrArg (b :: ·) (drop6Slot4T_run_six s)

private theorem drop6Slot4T_run_cont (b0 b1 b2 b3 b4 b5 : Bool) (s : List Bool) :
    drop6Slot4T.run 0 ([b0, b1, b2, b3, b4, b5] ++ s) =
      [false, false, false, false] ++ s := by
  simpa [Transducer.run_cons, drop6Slot4T] using drop6Slot4T_run_six s

private theorem drop6Slot4T_run_halt (b0 b1 : Bool) :
    drop6Slot4T.run 0 [b0, b1] = [] := by
  simp [drop6Slot4T, Transducer.run_cons]

private noncomputable def drop6Slot4TM {K : ℕ} (inT outT scratchT : Fin K)
    (hio : inT ≠ outT) (his : inT ≠ scratchT) (hos : outT ≠ scratchT) :=
  ((drop6Slot4T.toTM.seq (rewindInput Bool)).onWords true).extendTapes
    (threeTapes inT outT scratchT hio his hos)

private theorem transformsTapes_drop6Slot4 {K : ℕ} (inT outT scratchT : Fin K)
    (hio : inT ≠ outT) (his : inT ≠ scratchT) (hos : outT ≠ scratchT) (v : List Bool) :
    TransformsTapes (drop6Slot4TM inT outT scratchT hio his hos)
      (fun _ ws => ws outT = v ∧ ws inT = [] ∧ ws scratchT = [])
      (fun _ ws ws' em => ws' = Function.update ws inT (drop6Slot4T.run 0 v) ∧ em = [])
      (4 * v.length + 8 + (drop6Slot4T.run 0 v).length + 6)
      (2 * v.length + 2 * (drop6Slot4T.run 0 v).length + K + 18) := by
  let e := threeTapes inT outT scratchT hio his hos
  refine (((drop6Slot4T.computesTidily v).onWords true).extendTapes e).imp
    (fun _ ws ⟨h1, h0, h2⟩ => funext fun j => by fin_cases j <;> simp [e, threeTapes, h0, h1, h2])
    (fun _ ws ws' _ ⟨h1, h0, h2⟩ ⟨⟨hv, he⟩, hx⟩ => ⟨funext fun l => ?_, he⟩) le_rfl
    (by
      have hcard := Fintype.card_le_of_embedding e
      simp only [Fintype.card_fin, show drop6Slot4T.q₀ = 0 from rfl] at hcard ⊢
      omega)
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    have hj := congrFun hv j
    fin_cases j <;>
      simpa [e, threeTapes, show drop6Slot4T.q₀ = 0 from rfl, h1, h2, hio.symm, his.symm] using hj
  · rw [hx l hl, Function.update_of_ne (show l ≠ inT from fun h => hl ⟨0, h.symm⟩)]

/-! #### Minimal catalytic hardware primitives: `peekInAndCat` and `applyCatAction` -/

/-- Action updating only a single work tape `t` with write `w`, move `d`, and next state `q'`. -/
@[expose] def singleTapeAct {k : ℕ} {S : Type*} (t : Fin (k + 1)) (w : Option (Option Bool))
    (d : SignType) (q' : Option S) : Action (k + 1) Bool S where
  inputTape := 0
  workTapes := Function.update (fun _ => (none, 0)) t (w, d)
  output := none
  state := q'

/-- Catalytic configuration with arbitrary work-tape map `tp`, clean head `t` at position `p`,
all other clean heads at `0`, and catalytic head at `catPos`. -/
@[expose] def catWorkCfg {K : ℕ} {S : Type*} (w : List Bool) (q : Option S)
    (inPos : Fin (w.length + 2)) (tp : Fin (K + 1) → ℤ → Option Bool) (t : Fin K) (p : ℤ)
    (catPos : ℤ) (out : List Bool) : Cfg (K + 1) Bool S w where
  state := q
  inputPos := inPos
  workTapes := tp
  workTapePos := Function.update (Fin.lastCases catPos fun _ => 0) t.castSucc p
  output := out

/-- Rewriting a `catCfg` with control state `q₁` as a `catWorkCfg` with head `t` at `0`. -/
theorem catWorkCfg_zero {K : ℕ} {S₀ S₁ : Type*} (w : List Bool) (q₀ : Option S₀)
    (q₁ : Option S₁) (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool)
    (t : Fin K) (catTape : ℤ → Option Bool) (catPos : ℤ) (out : List Bool) :
    (catCfg w q₀ inPos ws catTape catPos out).withState q₁ =
      catWorkCfg w q₁ inPos (Fin.lastCases catTape fun i => tapeOfList (ws i)) t 0 catPos out := by
  refine Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl
  induction i using Fin.lastCases <;>
    simp [catCfg, Cfg.withState, catWorkCfg, Function.update_apply, (Fin.castSucc_ne_last _).symm]

/-- A `catWorkCfg` satisfies `CatSafe` when the single moving clean head `p` stays in `[-s, s]`
and the catalytic tape satisfies `IsBinaryCatalytic`. -/
theorem catSafe_catWorkCfg {K : ℕ} {S : Type*} {w : List Bool} {s cb : ℕ}
    {q : Option S} {inPos : Fin (w.length + 2)} {tp : Fin (K + 1) → ℤ → Option Bool}
    {t : Fin K} {p catPos : ℤ} {out : List Bool}
    (hp : p.natAbs ≤ s) (hbin : IsBinaryCatalytic cb (tp (Fin.last K)) catPos) :
    CatSafe s cb (catWorkCfg w q inPos tp t p catPos out) :=
  ⟨fun i => by by_cases hi : i = t <;> simp [catWorkCfg, Fin.castSucc_inj, hi, hp],
    by simpa [catWorkCfg, (Fin.castSucc_ne_last t).symm] using hbin⟩

private theorem step_singleTapeAct {K : ℕ} {S : Type*} {tm : MultiTapeTM (K + 1) Bool S}
    {w : List Bool} {q : S} {q' : Option S} {inPos : Fin (w.length + 2)}
    {tp tp' : Fin (K + 1) → ℤ → Option Bool} {t : Fin K} {p catPos : ℤ} {out : List Bool}
    {wCell : Option (Option Bool)} {d : SignType}
    (htp : (match wCell with
      | none => tp t.castSucc
      | some v => Function.update (tp t.castSucc) p v) = tp' t.castSucc)
    (hother : ∀ i ≠ t.castSucc, tp i = tp' i)
    (htr : tm.tr q (catWorkCfg w (some q) inPos tp t p catPos out).inputSymbol
      (catWorkCfg w (some q) inPos tp t p catPos out).workTapeSymbols =
      singleTapeAct t.castSucc wCell d q') :
    tm.step (catWorkCfg w (some q) inPos tp t p catPos out) =
      catWorkCfg w q' inPos tp' t (p + (d : ℤ)) catPos out := by
  rw [step_of_state rfl, htr]
  refine Cfg.ext rfl (by simp [Action.apply, singleTapeAct, catWorkCfg]) (funext fun i => ?_)
    (funext fun i => ?_) (by simp [Action.apply, singleTapeAct, catWorkCfg])
  · by_cases hi : i = t.castSucc
    · subst hi
      simp only [Action.apply, singleTapeAct, catWorkCfg, Function.update_self]
      cases wCell <;> exact htp
    · simp [Action.apply, singleTapeAct, catWorkCfg, hi, hother i hi]
  · by_cases hi : i = t.castSucc <;> simp [Action.apply, singleTapeAct, catWorkCfg, hi]

private def catCleanCfg {K : ℕ} {S : Type*} (w : List Bool) (q : Option S)
    (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool) (catTape : ℤ → Option Bool)
    (t : Fin K) (f : ℤ → Option Bool) (p catPos : ℤ) (out : List Bool) : Cfg (K + 1) Bool S w :=
  catWorkCfg w q inPos
    (Function.update (Fin.lastCases catTape fun i => tapeOfList (ws i)) t.castSucc f)
    t p catPos out

private theorem CatSteps.cleanAct {K : ℕ} {S : Type*} {tm : MultiTapeTM (K + 1) Bool S}
    {w : List Bool} {s cb n : ℕ} {q : S} {q' : Option S}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {catTape : ℤ → Option Bool}
    {t : Fin K} {f : ℤ → Option Bool} {p catPos : ℤ} {out : List Bool}
    {wCell : Option (Option Bool)} {d : SignType} {fin : Cfg (K + 1) Bool S w}
    (htr : tm.tr q (catCleanCfg w (some q) inPos ws catTape t f p catPos out).inputSymbol
      (catCleanCfg w (some q) inPos ws catTape t f p catPos out).workTapeSymbols =
      singleTapeAct t.castSucc wCell d q')
    (p' : ℤ) (hp : p.natAbs ≤ s) (hbin : IsBinaryCatalytic cb catTape catPos)
    (hp' : p + (d : ℤ) = p')
    (hrest : CatSteps tm s cb
      (catCleanCfg w q' inPos ws catTape t (wCell.elim f (Function.update f p)) p' catPos out)
      fin n) :
    CatSteps tm s cb (catCleanCfg w (some q) inPos ws catTape t f p catPos out) fin (n + 1) := by
  refine .step ?_
    (catSafe_catWorkCfg hp (by simpa [(Fin.castSucc_ne_last t).symm] using hbin)) hrest
  dsimp only [catCleanCfg] at htr ⊢
  rw [← hp']
  refine step_singleTapeAct ?_ (fun i hi => by simp [hi]) htr
  cases wCell <;> simp

private theorem CatSteps.cleanMove {K : ℕ} {S : Type*} {tm : MultiTapeTM (K + 1) Bool S}
    {w : List Bool} {s cb n : ℕ} {q : S} {q' : Option S}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {catTape : ℤ → Option Bool}
    {t : Fin K} {f : ℤ → Option Bool} {p catPos : ℤ} {out : List Bool}
    {d : SignType} {fin : Cfg (K + 1) Bool S w}
    (htr : tm.tr q (catCleanCfg w (some q) inPos ws catTape t f p catPos out).inputSymbol
      (catCleanCfg w (some q) inPos ws catTape t f p catPos out).workTapeSymbols =
      singleTapeAct t.castSucc none d q')
    (p' : ℤ) (hp : p.natAbs ≤ s) (hbin : IsBinaryCatalytic cb catTape catPos)
    (hp' : p + (d : ℤ) = p')
    (hrest : CatSteps tm s cb (catCleanCfg w q' inPos ws catTape t f p' catPos out) fin n) :
    CatSteps tm s cb (catCleanCfg w (some q) inPos ws catTape t f p catPos out) fin (n + 1) :=
  .cleanAct htr p' hp hbin hp' hrest

private theorem catCleanCfg_update_zero {K : ℕ} {S₀ S₁ : Type*} (w : List Bool) (q₀ : Option S₀)
    (q₁ : Option S₁) (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool)
    (t : Fin K) (v : List Bool) (catTape : ℤ → Option Bool) (catPos : ℤ) (out : List Bool) :
    catCleanCfg w q₁ inPos ws catTape t (tapeOfList v) 0 catPos out =
      (catCfg w q₀ inPos (Function.update ws t v) catTape catPos out).withState q₁ := by
  rw [catWorkCfg_zero (t := t)]
  refine congrArg (catWorkCfg w q₁ inPos · t 0 catPos out) (funext fun i => ?_)
  induction i using Fin.lastCases with
  | last => simp [(Fin.castSucc_ne_last t).symm]
  | cast i => by_cases hi : i = t <;> simp [Fin.castSucc_inj, hi]

private theorem catCleanCfg_zero {K : ℕ} {S₀ S₁ : Type*} (w : List Bool) (q₀ : Option S₀)
    (q₁ : Option S₁) (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool)
    (t : Fin K) (catTape : ℤ → Option Bool) (catPos : ℤ) (out : List Bool) :
    (catCfg w q₀ inPos ws catTape catPos out).withState q₁ =
      catCleanCfg w q₁ inPos ws catTape t (tapeOfList (ws t)) 0 catPos out := by
  simpa using (catCleanCfg_update_zero w q₀ q₁ inPos ws t (ws t) catTape catPos out).symm

private theorem update4_tapeOfList (b0 b1 b2 b3 : Bool) (w : List Bool) :
    Function.update (Function.update (Function.update (Function.update (tapeOfList w)
      0 (some b0)) 1 (some b1)) 2 (some b2)) 3 (some b3) =
      tapeOfList ([b0, b1, b2, b3] ++ w.drop 4) := by
  funext z
  match z with
  | Int.ofNat 0 | Int.ofNat 1 | Int.ofNat 2 | Int.ofNat 3 | Int.negSucc _ => simp [tapeOfList]
  | Int.ofNat (n + 4) =>
    rw [Int.ofNat_eq_natCast]
    update_simp
    simp [tapeOfList, Nat.add_comm 4]

private abbrev PeekCatState : Type := Fin 6 × Bool × Bool × Bool

private noncomputable def peekInAndCat {K : ℕ} (t : Fin K) :
    MultiTapeTM (K + 1) Bool PeekCatState :=
  MultiTapeTM.ofTr (0, false, false, false) fun q inp work =>
    let tC : Fin (K + 1) := t.castSucc
    let catC : Fin (K + 1) := Fin.last K
    match q.1.val, q.2 with
    | 0, _ =>
      singleTapeAct tC (some (some (optBit0 inp))) 1
        (some (1, optBit1 inp, optBit0 (work catC), optBit1 (work catC)))
    | 1, (b1, b2, b3) => singleTapeAct tC (some (some b1)) 1 (some (2, b2, b3, false))
    | 2, (b2, b3, _) => singleTapeAct tC (some (some b2)) 1 (some (3, b3, false, false))
    | 3, (b3, _, _) => singleTapeAct tC (some (some b3)) (-1) (some (4, false, false, false))
    | 4, _ => singleTapeAct tC none (-1) (some (5, false, false, false))
    | _, _ => singleTapeAct tC none (-1) none

private theorem catRuns_peekInAndCat {K : ℕ} (t : Fin K) {w : List Bool} {s cb : ℕ}
    (hs : 3 ≤ s) {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool}
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out : List Bool} :
    CatRuns (peekInAndCat t) s cb
      (catCfg w none inPos ws catTape catPos out)
      (catCfg w none inPos
        (Function.update ws t (headerBits (inputSymAt w inPos) (catTape catPos) ++ (ws t).drop 4))
        catTape catPos out) 6 := by
  refine CatSteps.toCatRuns (catCleanCfg_zero (t := t) ..)
    ((congrArg (catCleanCfg w none inPos ws catTape t · 0 catPos out)
      (update4_tapeOfList ..)).trans (catCleanCfg_update_zero ..)) ?_
  refine .cleanAct (by
      rw [peekInAndCat, tr_ofTr]
      simp only [catCleanCfg, inputSymbol_eq_inputSymbolAt, ← inputSymAt_eq_inputSymbolAt,
        Cfg.workTapeSymbols, catWorkCfg, Function.update_of_ne (Fin.castSucc_ne_last t).symm,
        Fin.lastCases_last]
      rfl) 1 (by omega) hbin rfl ?_
  exact .cleanAct (tr_ofTr ..) 2 (by omega) hbin rfl <|
    .cleanAct (tr_ofTr ..) 3 (by omega) hbin rfl <|
    .cleanAct (tr_ofTr ..) 2 (by omega) hbin rfl <|
    .cleanMove (tr_ofTr ..) 1 (by omega) hbin rfl <|
    .cleanMove (tr_ofTr ..) 0 (by omega) hbin rfl <|
    .refl (catSafe_catWorkCfg (by omega) (by simpa [(Fin.castSucc_ne_last t).symm] using hbin))

private abbrev ApplyCatState : Type := Fin 11 × Bool × Bool × Bool × Bool × Bool

private def applyCatActionTr {K : ℕ} (outT flagT : Fin K) (q : ApplyCatState)
    (outSym catSym : Option Bool) : Action (K + 1) Bool ApplyCatState :=
  let outC : Fin (K + 1) := outT.castSucc
  let flagC : Fin (K + 1) := flagT.castSucc
  let catC : Fin (K + 1) := Fin.last K
  let b := outSym.getD false
  match q.1.val, q.2 with
  | 0, _ =>
    singleTapeAct outC none 1 (some (if b then 2 else 1, false, false, false, false, false))
  | 1, _ =>
    { inputTape := 0
      workTapes := Function.update (Function.update (fun _ => (none, 0))
        flagC (some none, 0)) outC (none, -1)
      output := some b
      state := none }
  | 2, _ => singleTapeAct outC none 1 (some (3, b, false, false, false, false))
  | 3, (a, _, _, _, _) => singleTapeAct outC none 1 (some (4, a, b, false, false, false))
  | 4, (a, c, _, _, _) => singleTapeAct outC none 1 (some (5, a, c, b, false, false))
  | 5, (a, c, d, _, _) => singleTapeAct outC none 1 (some (6, a, c, d, b, false))
  | 6, (a, c, d, e, _) => singleTapeAct outC none (-1) (some (7, a, c, d, e, b))
  | 7, (id0, id1, flip, cd0, cd1) =>
    let catW : Option (Option Bool) := if flip then catSym.map (some ∘ Bool.not) else none
    { inputTape := (StepDir.ofBits id0 id1).toSign
      workTapes := Function.update (Function.update (fun _ => (none, 0))
        catC (catW, (StepDir.ofBits cd0 cd1).toSign)) outC (none, -1)
      output := none
      state := some (8, false, false, false, false, false) }
  | 8, _ => singleTapeAct outC none (-1) (some (9, false, false, false, false, false))
  | 9, _ => singleTapeAct outC none (-1) (some (10, false, false, false, false, false))
  | _, _ => singleTapeAct outC none (-1) none

private noncomputable def applyCatAction {K : ℕ} (outT flagT : Fin K) :
    MultiTapeTM (K + 1) Bool ApplyCatState :=
  MultiTapeTM.ofTr (0, false, false, false, false, false) fun q _ work =>
    applyCatActionTr outT flagT q (work outT.castSucc) (work (Fin.last K))

private theorem applyCatAction_read {K : ℕ} {outT flagT : Fin K}
    {w : List Bool} {s cb n : ℕ} {q : ApplyCatState} {q' : Option ApplyCatState}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {catTape : ℤ → Option Bool}
    (idx : ℕ) (b : Bool) {d : SignType} (p' : ℤ) {catPos : ℤ} {out : List Bool}
    {fin : Cfg (K + 1) Bool ApplyCatState w}
    (htr : ∀ cs, applyCatActionTr outT flagT q (some b) cs = singleTapeAct outT.castSucc none d q')
    (hb : (ws outT)[idx]? = some b) (hp : idx ≤ s)
    (hbin : IsBinaryCatalytic cb catTape catPos) (hp' : (idx : ℤ) + (d : ℤ) = p')
    (hrest : CatSteps (applyCatAction outT flagT) s cb
      (catCleanCfg w q' inPos ws catTape outT (tapeOfList (ws outT)) p' catPos out) fin n) :
    CatSteps (applyCatAction outT flagT) s cb
      (catCleanCfg w (some q) inPos ws catTape outT (tapeOfList (ws outT)) idx catPos out) fin
      (n + 1) :=
  .cleanMove (by
      rw [applyCatAction, tr_ofTr, show (catCleanCfg w (some q) inPos ws catTape outT
        (tapeOfList (ws outT)) idx catPos out).workTapeSymbols outT.castSucc = some b by
          simp [Cfg.workTapeSymbols, catCleanCfg, catWorkCfg, tapeOfList, hb]]
      exact htr _)
    p' (by simpa using hp) hbin hp' hrest

private theorem catRuns_applyCatAction_halt {K : ℕ} {outT flagT : Fin K} (hne : outT ≠ flagT)
    {w : List Bool} {s cb : ℕ} (hs : 1 ≤ s) {inPos : Fin (w.length + 2)}
    {ws : Fin K → List Bool} {b : Bool} (hout : ws outT = [false, b])
    (hflag : ws flagT = [true]) {catTape : ℤ → Option Bool} {catPos : ℤ}
    (hbin : IsBinaryCatalytic cb catTape catPos) {out : List Bool} :
    CatRuns (applyCatAction outT flagT) s cb
      (catCfg w none inPos ws catTape catPos out)
      (catCfg w none inPos (Function.update ws flagT []) catTape catPos (out ++ [b])) 2 := by
  let c1 := catCleanCfg (S := ApplyCatState) w (some (1, false, false, false, false, false))
    inPos ws catTape outT (tapeOfList (ws outT)) 1 catPos out
  have hupd0 : Function.update (tapeOfList [true]) 0 none = tapeOfList [] := funext fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [tapeOfList]
    · rw [Function.update_of_ne hz]
      rcases z with (_ | _) | _ <;> simp_all [tapeOfList, Int.ofNat_eq_natCast]
  have hstep2 : (applyCatAction outT flagT).step c1 =
      catCfg w none inPos (Function.update ws flagT []) catTape catPos (out ++ [b]) := by
    rw [step_of_state rfl, applyCatAction, tr_ofTr]
    simp only [applyCatActionTr, show (1 : Fin 11).val = 1 from rfl,
      show c1.workTapeSymbols outT.castSucc = some b by
        simp [Cfg.workTapeSymbols, c1, catCleanCfg, catWorkCfg, hout, tapeOfList], Option.getD_some]
    refine Cfg.ext rfl (by simp [Action.apply, c1, catCleanCfg, catWorkCfg, catCfg])
      (funext fun i => ?_) (funext fun i => ?_)
      (by simp [Action.apply, c1, catCleanCfg, catWorkCfg, catCfg]) <;>
      induction i using Fin.lastCases
    · simp [Action.apply, c1, catCleanCfg, catWorkCfg, catCfg, (Fin.castSucc_ne_last _).symm]
    · rename_i i
      by_cases hif : i = flagT <;> by_cases hio : i = outT <;>
        simp [Action.apply, c1, catCleanCfg, catWorkCfg, catCfg, Fin.castSucc_inj,
          hif, hio, hne, hne.symm, hflag, hupd0]
    · simp [Action.apply, c1, catCleanCfg, catWorkCfg, catCfg, (Fin.castSucc_ne_last _).symm]
    · rename_i i
      by_cases hio : i = outT <;> by_cases hif : i = flagT <;>
        simp [Action.apply, c1, catCleanCfg, catWorkCfg, catCfg, Fin.castSucc_inj,
          hio, hif, hne.symm]
  exact (applyCatAction_read 0 false 1 (fun _ => rfl) (by simp [hout]) (Nat.zero_le _) hbin rfl
      (.step hstep2 (catSafe_catWorkCfg (by omega)
        (by simpa [(Fin.castSucc_ne_last outT).symm] using hbin))
        (.refl (catSafe_catCfg hbin)))).toCatRuns (catCleanCfg_zero ..) rfl

private theorem catRuns_applyCatAction_cont {K : ℕ} (outT flagT : Fin K)
    {w : List Bool} {s cb : ℕ} (hs : 5 ≤ s) {inPos : Fin (w.length + 2)}
    {ws : Fin K → List Bool} {idir cdir : StepDir} {flip : Bool} {rest : List Bool}
    (hout : ws outT = [true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ rest)
    {catTape : ℤ → Option Bool} {catPos : ℤ}
    (hbin : IsBinaryCatalytic cb catTape catPos)
    (hbin' : IsBinaryCatalytic cb
      (if flip then flipCell catTape catPos else catTape) (catPos + cdir.toInt))
    {out : List Bool} :
    CatRuns (applyCatAction outT flagT) s cb
      (catCfg w none inPos ws catTape catPos out)
      (catCfg w none (moveInputPos inPos idir.toSign) ws
        (if flip then flipCell catTape catPos else catTape) (catPos + cdir.toInt) out) 10 := by
  let catTape' := if flip then flipCell catTape catPos else catTape
  let f0 := tapeOfList (ws outT)
  have hs7 : (applyCatAction outT flagT).step
      (catCleanCfg w (some (7, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1))
        inPos ws catTape outT f0 4 catPos out) =
      catCleanCfg w (some (8, false, false, false, false, false)) (moveInputPos inPos idir.toSign)
        ws catTape' outT f0 3 (catPos + cdir.toInt) out := by
    rw [step_of_state rfl, applyCatAction, tr_ofTr]
    have htoInt : (cdir.toSign : ℤ) = cdir.toInt := by cases cdir <;> rfl
    simp only [applyCatActionTr, show (7 : Fin 11).val = 7 from rfl, StepDir.ofBits_bits]
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_)
      (by simp [Action.apply, catCleanCfg, catWorkCfg]) <;>
      induction i using Fin.lastCases
    · cases flip <;> cases hct : catTape catPos <;>
        simp [Action.apply, Cfg.workTapeSymbols, catCleanCfg, catWorkCfg, catTape', flipCell,
          (Fin.castSucc_ne_last outT).symm, hct]
    · rename_i i
      by_cases hi : i = outT <;>
        simp [Action.apply, catCleanCfg, catWorkCfg, Fin.castSucc_inj, hi, Fin.castSucc_ne_last]
    · simp [Action.apply, catCleanCfg, catWorkCfg, (Fin.castSucc_ne_last outT).symm, htoInt]
    · rename_i i
      by_cases hi : i = outT <;>
        simp [Action.apply, catCleanCfg, catWorkCfg, Fin.castSucc_inj, hi, Fin.castSucc_ne_last]
  exact CatSteps.toCatRuns (catCleanCfg_zero (t := outT) ..) (catCleanCfg_zero (t := outT) ..).symm
    (applyCatAction_read 0 true 1 (fun _ => rfl) (by simp [hout]) (by omega) hbin rfl <|
      applyCatAction_read 1 idir.bit0 2 (fun _ => rfl) (by simp [hout]) (by omega) hbin rfl <|
      applyCatAction_read 2 idir.bit1 3 (fun _ => rfl) (by simp [hout]) (by omega) hbin rfl <|
      applyCatAction_read 3 flip 4 (fun _ => rfl) (by simp [hout]) (by omega) hbin rfl <|
      applyCatAction_read 4 cdir.bit0 5 (fun _ => rfl) (by simp [hout]) (by omega) hbin rfl <|
      applyCatAction_read 5 cdir.bit1 4 (fun _ => rfl) (by simp [hout]) (by omega) hbin rfl <|
      .step hs7 (catSafe_catWorkCfg (by omega)
        (by simpa [(Fin.castSucc_ne_last outT).symm] using hbin)) <|
      .cleanMove (tr_ofTr ..) 2 (by omega) hbin' rfl <|
      .cleanMove (tr_ofTr ..) 1 (by omega) hbin' rfl <|
      .cleanMove (tr_ofTr ..) 0 (by omega) hbin' rfl <|
      .refl (catSafe_catWorkCfg (by omega)
        (by simpa [(Fin.castSucc_ne_last outT).symm] using hbin')))

/-- Replace an arbitrary time bound on a tidy computation by the configuration-counting bound
`(input.length + 2) * storageBound Bool State k s`. -/
private theorem computesTidily_of_card {k : ℕ} {State : Type*} [Fintype State]
    {tm : MultiTapeTM k Bool State} {input output : List Bool} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace input output t s) :
    tm.ComputesTidilyInTimeAndSpace input output
      ((input.length + 2) * storageBound Bool State k s) s := by
  have hinit : wordsCfg input (some tm.q₀) (fun _ => []) [] = tm.initCfg input :=
    Cfg.ext rfl rfl (funext fun _ => funext fun z => by
      cases z <;> simp [wordsCfg, MultiTapeNTM.initCfg]) rfl rfl
  rw [computesTidily_iff_runFrom, hinit] at h ⊢
  obtain ⟨hrun, hsp⟩ := h
  have hhalt_t : (tm.runFrom (tm.initCfg input) t).Halted := hrun ▸ rfl
  have hsp_le (r : ℕ) : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) r).space ≤ s :=
    le_trans (Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => by
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic] at hz ⊢
      obtain ⟨j, _, rfl⟩ := hz
      exact (le_or_gt j t).elim (fun hjt => ⟨j, hjt, rfl⟩) fun hgt =>
        ⟨t, le_rfl, congrArg (·.workTapePos i)
          (runFrom_eq_of_halt tm (tm.initCfg input) (τ := t) (t := j) hgt.le hhalt_t).symm⟩) hsp
  obtain ⟨u, hu_le, hu⟩ := exists_haltsAt hhalt_t
  exact ⟨by rw [hu.runFrom_eq (haltsAt_le_card (fun p => p.eq_ofDeterministic ▸ hsp_le p.time) hu),
    ← hu.runFrom_eq hu_le, hrun], hsp_le _⟩

/-- Compile a linear-space `ComputableInSpaceWithOutput` function into a word-level `MultiTapeTM`
with an explicit configuration-counting time bound and linear output length bound. -/
theorem exists_onWords_of_computableInSpaceWithOutput {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInSpaceWithOutput f encA encB fun x => (encA x).length) :
    ∃ (cN k0 k1 : ℕ) (State0 : Type) (_ : Fintype State0) (StateW : Type) (_ : Finite StateW)
      (tmW : MultiTapeTM (k1 + 1 + 2) Bool StateW) (inT outT : Fin (k1 + 1 + 2)),
      inT ≠ outT ∧
      (∀ x, (encB (f x)).length ≤ cN * ((encA x).length + 1)) ∧
      (∀ x, TransformsTapes tmW
        (fun _ ws => ws = Function.update (fun _ => []) inT (encA x))
        (fun _ ws ws' em => ws' = Function.update ws outT (encB (f x)) ∧ em = [])
        (((encA x).length + 2) *
          storageBound Bool State0 k0 (cN * ((encA x).length + 1)) +
          (encB (f x)).length + 6)
        (cN * ((encA x).length + 1) + 2 * (encA x).length +
          2 * (encB (f x)).length + 3 * k1 + 18)) := by
  obtain ⟨_, cN, ⟨k0, State0, _, tm0, htm0⟩, hlen0⟩ := Internal.NormalForm.space hf
  let _ : Fintype State0 := Fintype.ofFinite State0
  obtain ⟨k1, StateW, _, tmW, inT, outT, hne, htrW⟩ :=
    ComputableTidilyInTimeAndSpace.exists_onWords
      ⟨k0, State0, inferInstance, tm0, fun x => computesTidily_of_card (htm0 x)⟩
  exact ⟨cN, k0, k1, State0, inferInstance, StateW, inferInstance, tmW, inT, outT, hne, hlen0, htrW⟩

/-- Round time-bound arithmetic helper for
`CatalyticStepMachine.exists_decider_in_time_and_space`. -/
private theorem stepMachine_round_card_bound {State0 : Type*} [Fintype State0]
    {k0 cN Llen inLen actLen tT : ℕ}
    (hin : inLen ≤ Llen + 4) (hact : actLen ≤ cN * (Llen + 5)) (htT : tT ≤ 8 * actLen + 39) :
    let C1 := 6 * storageBoundBase Bool State0 k0 + 50 * cN + 80
    let C2 := 5 * cN * storageBoundExp Bool k0 + 2
    ((inLen + 2) * storageBound Bool State0 k0 (cN * (inLen + 1)) + actLen + 6) +
      (3 * (inLen + 1) + tT) ≤ C1 * 2 ^ (C2 * (Llen + 1)) - 1 := by
  intro C1 C2
  have hpow_big : Llen + 1 ≤ 2 ^ (C2 * (Llen + 1)) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hexp : storageBoundExp Bool k0 * (cN * (inLen + 1)) ≤
      5 * cN * storageBoundExp Bool k0 * (Llen + 1) := by
    nlinarith [Nat.mul_le_mul_left (storageBoundExp Bool k0 * cN)
      (show inLen + 1 ≤ 5 * (Llen + 1) by omega)]
  have hcard : (inLen + 2) * storageBound Bool State0 k0 (cN * (inLen + 1)) ≤
      6 * storageBoundBase Bool State0 k0 * 2 ^ (C2 * (Llen + 1)) := by
    refine (Nat.mul_le_mul ((show inLen + 2 ≤ 6 * (Llen + 1) by omega).trans
      (Nat.mul_le_mul_left 6 Nat.lt_two_pow_self.le))
      ((storageBound_le_base_mul_pow (Symbol := Bool) (State := State0) (k := k0)
        (s := cN * (inLen + 1))).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) hexp)))).trans ?_
    rw [mul_assoc 6, mul_left_comm (2 ^ _), ← mul_assoc 6, ← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by nlinarith [show C2 = 5 * cN * storageBoundExp Bool k0 + 2 from rfl]))
  have := (hact.trans (by nlinarith : _ ≤ 5 * cN * (Llen + 1))).trans
    (Nat.mul_le_mul_left _ hpow_big)
  have : C1 * 2 ^ (C2 * (Llen + 1)) = 6 * storageBoundBase Bool State0 k0 * 2 ^ (C2 * (Llen + 1)) +
      10 * (5 * cN * 2 ^ (C2 * (Llen + 1))) + 80 * 2 ^ (C2 * (Llen + 1)) := by ring
  have := Nat.two_pow_pos (C2 * (Llen + 1))
  omega

/-- Clean work-tape word map placing `wIn` on `inT'` and `wFlag` on `flagT` (blank elsewhere). -/
@[expose] def stepMachineMkWs {K : ℕ} (inT' flagT : Fin K)
    (wIn wFlag : List Bool) : Fin K → List Bool :=
  Function.update (Function.update (fun _ => []) flagT wFlag) inT' wIn

private def stepMachineLoopCfg {σ : Type} {K : ℕ} (encS : σ ↪ List Bool)
    (inT' flagT : Fin K) (w : List Bool) (cfg : CatalyticStepCfg σ w) : Cfg (K + 1) Bool Unit w :=
  catCfg w none cfg.inPos
    (stepMachineMkWs inT' flagT
      (match cfg.state with
       | some s' => encStepInput encS ⟨s', inputSymAt w cfg.inPos, cfg.catTape cfg.catPos⟩
       | none => headerBits (inputSymAt w cfg.inPos) (cfg.catTape cfg.catPos))
      (if cfg.state.isSome then [true] else []))
    cfg.catTape cfg.catPos cfg.out.toList

private noncomputable abbrev stepMachineRoundTM {k1 : ℕ} {StateW : Type}
    (tmW : MultiTapeTM (k1 + 1 + 2) Bool StateW)
    (inT' outT' flagT scratchT : Fin ((k1 + 1 + 2) + 2))
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT) :=
  (liftClean (tmW.extendTapes (Fin.castAddEmb 2))).seq
    ((liftClean ((clearWork Bool).extendTapes (tapeEmb inT'))).seq
      ((applyCatAction outT' flagT).seq
        ((liftClean (drop6Slot4TM inT' outT' scratchT hio his hos)).seq
          ((liftClean ((clearWork Bool).extendTapes (tapeEmb outT'))).seq
            (peekInAndCat inT')))))

private theorem stepMachine_isBinaryCatalytic_all {σ : Type}
    (M : CatalyticStepMachine σ) (w τ : List Bool) (cb T : ℕ) (hlen : τ.length = cb)
    (hpre : ∀ t < T, ∃ st, ((M.macroStep w)^[t] (M.initCfg w τ)).state = some st)
    (hpos : ∀ t ≤ T,
      -1 ≤ ((M.macroStep w)^[t] (M.initCfg w τ)).catPos ∧
      ((M.macroStep w)^[t] (M.initCfg w τ)).catPos ≤ cb) :
    ∀ t ≤ T, IsBinaryCatalytic cb
      (((M.macroStep w)^[t] (M.initCfg w τ)).catTape)
      (((M.macroStep w)^[t] (M.initCfg w τ)).catPos)
  | 0, _ => by simpa [CatalyticStepMachine.initCfg, ← hlen] using isBinaryCatalytic_catalyticTape τ
  | t + 1, ht => by
    have hprev := stepMachine_isBinaryCatalytic_all M w τ cb T hlen hpre hpos t (by omega)
    have hp := hpos (t + 1) ht
    obtain ⟨st, hst⟩ := hpre t (by omega)
    rw [Function.iterate_succ_apply'] at hp ⊢
    simp only [CatalyticStepMachine.macroStep, hst] at hp ⊢
    rcases hact : M.step ⟨st, inputSymAt w _, _⟩ with _ | ⟨_, _, _ | _, _⟩ <;>
      simp only [hact, ↓reduceIte, Bool.false_eq_true] at hp ⊢
    · exact ⟨hp.1, hp.2, hprev.2.2⟩
    · exact ⟨hp.1, hp.2, hprev.2.2⟩
    · exact ⟨hp.1, hp.2, (isBinaryCatalytic_flipCell hprev).2.2⟩

private theorem stepMachine_init_runs {σ : Type} {encS : σ ↪ List Bool}
    {K : ℕ} {Sw1 Sw2 : Type} {writeInitTM : MultiTapeTM K Bool Sw1}
    {writeFlagTM : MultiTapeTM K Bool Sw2} {tW1 tW2 s cb : ℕ}
    {inT' flagT : Fin K} (hif : inT' ≠ flagT) (initState : σ) (w τ : List Bool)
    (hW1 : TransformsTapes writeInitTM (fun inp ws => inp = [] ∧ ws inT' = [])
      (fun _ ws ws' e => ws' = Function.update ws inT'
        ([false, false, false, false] ++ encS initState) ∧ e = [])
      tW1 (2 * ([false, false, false, false] ++ encS initState).length + K + 4))
    (hW2 : TransformsTapes writeFlagTM (fun inp ws => inp = [] ∧ ws flagT = [])
      (fun _ ws ws' e => ws' = Function.update ws flagT [true] ∧ e = [])
      tW2 (2 * ([true] : List Bool).length + K + 4))
    (hs1 : 2 * ([false, false, false, false] ++ encS initState).length + K + 4 ≤ s)
    (hs2 : 2 + K + 4 ≤ s) (hs3 : 4 ≤ s)
    (hbin0 : IsBinaryCatalytic cb (catalyticTape τ) 0) :
    CatRuns ((liftClean writeInitTM).seq ((liftClean writeFlagTM).seq (peekInAndCat inT'))) s cb
      (catCfg w none ⟨1, by omega⟩ (fun _ => []) (catalyticTape τ) 0 [])
      (catCfg w none ⟨1, by omega⟩
        (stepMachineMkWs inT' flagT
          (encStepInput encS ⟨initState, inputSymAt w ⟨1, by omega⟩, catalyticTape τ 0⟩) [true])
        (catalyticTape τ) 0 [])
      (tW1 + (tW2 + 6)) := by
  let initWord := [false, false, false, false] ++ encS initState
  obtain ⟨_, _, ⟨rfl, rfl⟩, h1⟩ := CatRuns.of_clean hW1 (s := s) hs1 (ws := fun _ => [])
    ⟨rfl, rfl⟩ hbin0 (w := w) (inPos := ⟨1, by omega⟩) (out := [])
  obtain ⟨_, _, ⟨rfl, rfl⟩, h2⟩ := CatRuns.of_clean hW2 (s := s) hs2
    (ws := Function.update (fun _ => []) inT' initWord) ⟨rfl, by simp [hif.symm]⟩ hbin0
    (w := w) (inPos := ⟨1, by omega⟩) (out := [])
  have h3 := catRuns_peekInAndCat inT' (w := w) (s := s) (cb := cb) (by omega)
    (inPos := ⟨1, by omega⟩)
    (ws := Function.update (Function.update (fun _ => []) inT' initWord) flagT [true])
    hbin0 (out := [])
  rw [List.append_nil] at h1 h2
  rw [Function.update_of_ne hif, Function.update_self] at h3
  nth_rw 2 [Function.update_comm hif] at h3
  rw [Function.update_idem] at h3
  exact h1.seq (h2.seq h3)

/-- Shared step-machine round prefix: run the transition machine `tmW` from `inT'` to `outT'`
and clear `inT'`. -/
theorem stepMachine_round_prefix {k1 : ℕ} {StateW : Type}
    {tmW : MultiTapeTM (k1 + 1 + 2) Bool StateW} {inT outT : Fin (k1 + 1 + 2)}
    (hne : inT ≠ outT) {inW actW : List Bool} {tStep sStep s cb : ℕ}
    (htrW : TransformsTapes tmW
      (fun _ ws => ws = Function.update (fun _ => []) inT inW)
      (fun _ ws ws' em => ws' = Function.update ws outT actW ∧ em = [])
      tStep sStep)
    (w : List Bool) (inPos : Fin (w.length + 2))
    (catTape : ℤ → Option Bool) (catPos : ℤ)
    (hbin : IsBinaryCatalytic cb catTape catPos)
    (hs1 : sStep + ((k1 + 1 + 2 + 2) - (k1 + 1 + 2)) ≤ s)
    (hs2 : inW.length + (k1 + 1 + 2 + 2) + 2 ≤ s) :
    let K := (k1 + 1 + 2) + 2
    let inT' : Fin K := inT.castAdd 2
    let outT' : Fin K := outT.castAdd 2
    let flagT : Fin K := Fin.natAdd (k1 + 1 + 2) 0
    let ws1' := Function.update (stepMachineMkWs inT' flagT inW [true]) outT' actW
    let ws2' := Function.update (Function.update (fun _ => []) flagT [true]) outT' actW
    CatRuns (liftClean (tmW.extendTapes (Fin.castAddEmb 2))) s cb
      (catCfg w none inPos (stepMachineMkWs inT' flagT inW [true]) catTape catPos [])
      (catCfg w none inPos ws1' catTape catPos []) tStep ∧
    CatRuns (liftClean ((clearWork Bool).extendTapes (tapeEmb inT'))) s cb
      (catCfg w none inPos ws1' catTape catPos [])
      (catCfg w none inPos ws2' catTape catPos []) (3 * (inW.length + 1)) := by
  intro K inT' outT' flagT ws1' ws2'
  have hio : inT' ≠ outT' := (Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne
  have hif : inT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  have hP1 : (fun j => stepMachineMkWs inT' flagT inW [true] (Fin.castAddEmb 2 j)) =
      Function.update (fun _ => []) inT inW := funext fun j => by
    by_cases hj : j = inT <;>
      simp +zetaDelta [stepMachineMkWs, hj, (Fin.castAdd_injective _ 2).ne, Fin.castAdd_ne_natAdd]
  obtain ⟨ws1, _, ⟨⟨hws1_cast, rfl⟩, hws1_ext⟩, hr1⟩ :=
    CatRuns.of_clean (htrW.extendTapes (Fin.castAddEmb 2)) hs1 hP1 hbin
      (w := w) (inPos := inPos) (out := [])
  have hws1_eq : ws1 = ws1' := funext fun i => by
    by_cases hi : i ∈ Set.range (Fin.castAddEmb 2)
    · obtain ⟨j, rfl⟩ := hi
      by_cases hj : j = outT <;>
        simpa +zetaDelta [hj, (Fin.castAdd_injective _ 2).ne] using congrFun hws1_cast j
    · exact (hws1_ext i hi).trans (Function.update_of_ne (fun h => hi ⟨outT, h.symm⟩) ..).symm
  rw [hws1_eq, List.append_nil] at hr1
  obtain ⟨_, _, ⟨rfl, rfl⟩, hr2⟩ := CatRuns.of_clean
    (transformsTapes_clearWork_tapeEmb inT' inW) (s := s) (by omega)
    (ws := ws1') (by simp [ws1', stepMachineMkWs, hio]) hbin (w := w) (inPos := inPos) (out := [])
  rw [List.append_nil, show Function.update ws1' inT' [] = ws2' from funext fun i => by
    by_cases h1 : i = inT' <;>
      simp [ws1', ws2', stepMachineMkWs, Function.update_apply, h1, hio, hif]] at hr2
  exact ⟨hr1, hr2⟩

/-- Shared post-`applyCatAction` cleanup: strip the 6-bit action header onto `inT'`, clear
`outT'`, and refill the 4-bit `(inSym, catSym)` header on `inT'`. -/
private theorem stepMachine_round_cleanup {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    (w : List Bool) (s cb : ℕ) (inPos : Fin (w.length + 2))
    (catTape : ℤ → Option Bool) (catPos : ℤ) (actW wFlag out : List Bool)
    (hdrop_len : (drop6Slot4T.run 0 actW).length ≤ actW.length)
    (hs : 4 * actW.length + K + 18 ≤ s) (hbin : IsBinaryCatalytic cb catTape catPos) :
    let wsStart := Function.update (Function.update (fun _ => []) flagT wFlag) outT' actW
    let cleanupTM := (liftClean (drop6Slot4TM inT' outT' scratchT hio his hos)).seq
      ((liftClean ((clearWork Bool).extendTapes (tapeEmb outT'))).seq (peekInAndCat inT'))
    CatRuns cleanupTM s cb
      (catCfg w none inPos wsStart catTape catPos out)
      (catCfg w none inPos
        (stepMachineMkWs inT' flagT
          (headerBits (inputSymAt w inPos) (catTape catPos) ++ (drop6Slot4T.run 0 actW).drop 4)
          wFlag)
        catTape catPos out)
      (4 * actW.length + 8 + (drop6Slot4T.run 0 actW).length + 6 +
        (3 * (actW.length + 1) + 6)) := by
  intro wsStart cleanupTM
  obtain ⟨_, _, ⟨rfl, rfl⟩, hr4⟩ := CatRuns.of_clean
    (transformsTapes_drop6Slot4 inT' outT' scratchT hio his hos actW) (s := s) (by omega)
    (ws := wsStart)
    ⟨by simp [wsStart], by simp [wsStart, hio, hif], by simp [wsStart, hos.symm, hfs.symm]⟩
    hbin (w := w) (inPos := inPos) (out := out)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hr5⟩ := CatRuns.of_clean
    (transformsTapes_clearWork_tapeEmb outT' actW) (s := s) (by omega)
    (ws := Function.update wsStart inT' (drop6Slot4T.run 0 actW))
    (by simp [wsStart, hio.symm]) hbin (w := w) (inPos := inPos) (out := out)
  rw [List.append_nil] at hr4
  rw [List.append_nil, show Function.update (Function.update wsStart inT' _) outT' [] =
      stepMachineMkWs inT' flagT (drop6Slot4T.run 0 actW) wFlag from funext fun i => by
    by_cases h1 : i = outT' <;>
      simp [wsStart, stepMachineMkWs, Function.update_apply, h1, hio.symm, hof]] at hr5
  have hr6 := catRuns_peekInAndCat inT' (w := w) (s := s) (cb := cb) (by omega) (inPos := inPos)
    (ws := stepMachineMkWs inT' flagT (drop6Slot4T.run 0 actW) wFlag) hbin (out := out)
  simp only [stepMachineMkWs, Function.update_self, Function.update_idem] at hr6
  exact hr4.seq (hr5.seq hr6)

private theorem stepMachine_single_round {σ : Type} {encS : σ ↪ List Bool}
    (stepFn : StepInput σ → StepAction σ) {k0 k1 cN : ℕ} {State0 StateW : Type} [Fintype State0]
    (tmW : MultiTapeTM (k1 + 1 + 2) Bool StateW) (inT outT : Fin (k1 + 1 + 2))
    (hne : inT ≠ outT)
    (hlen0 : ∀ x, (encStepAction encS (stepFn x)).length ≤ cN * ((encStepInput encS x).length + 1))
    (htrW : ∀ x, TransformsTapes tmW
      (fun _ ws => ws = Function.update (fun _ => []) inT (encStepInput encS x))
      (fun _ ws ws' em => ws' = Function.update ws outT (encStepAction encS (stepFn x)) ∧ em = [])
      (((encStepInput encS x).length + 2) *
        storageBound Bool State0 k0 (cN * ((encStepInput encS x).length + 1)) +
        (encStepAction encS (stepFn x)).length + 6)
      (cN * ((encStepInput encS x).length + 1) + 2 * (encStepInput encS x).length +
        2 * (encStepAction encS (stepFn x)).length + 3 * k1 + 18))
    (w : List Bool) (Llen cb s : ℕ)
    (hBs : 5 * cN * (Llen + 5) + 4 * (Llen + 4) + 6 * ((k1 + 1 + 2) + 2) + 3 * k1 + 40 ≤ s)
    (c : CatalyticStepCfg σ w) {st : σ}
    (hst : c.state = some st) (hout : c.out = none) (hlen_st : (encS st).length ≤ Llen)
    (hbin : IsBinaryCatalytic cb c.catTape c.catPos)
    (hbin' : IsBinaryCatalytic cb (c.stepWith w stepFn).catTape (c.stepWith w stepFn).catPos) :
    let K := (k1 + 1 + 2) + 2
    let inT' : Fin K := inT.castAdd 2
    let outT' : Fin K := outT.castAdd 2
    let flagT : Fin K := Fin.natAdd (k1 + 1 + 2) 0
    let scratchT : Fin K := Fin.natAdd (k1 + 1 + 2) 1
    let catRound := stepMachineRoundTM tmW inT' outT' flagT scratchT
      ((Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne)
      (Fin.castAdd_ne_natAdd _ _) (Fin.castAdd_ne_natAdd _ _)
    let mkLoop := stepMachineLoopCfg encS inT' flagT w
    let C1 := 6 * storageBoundBase Bool State0 k0 + 50 * cN + 80
    let C2 := 5 * cN * storageBoundExp Bool k0 + 2
    ((mkLoop c).workTapeSymbols flagT.castSucc).isSome = true ∧
    ∃ tR ≤ C1 * 2 ^ (C2 * (Llen + 1)) - 1,
      CatRuns catRound s cb (mkLoop c) (mkLoop (c.stepWith w stepFn)) tR := by
  intro K inT' outT' flagT scratchT catRound mkLoop C1 C2
  have hof : outT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  have hif : inT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  let x : StepInput σ := ⟨st, inputSymAt w c.inPos, c.catTape c.catPos⟩
  let actW := encStepAction encS (stepFn x)
  have hx_len : (encStepInput encS x).length ≤ Llen + 4 := by
    simpa only [x, length_encStepInput, Nat.add_comm 4] using Nat.add_le_add_right hlen_st 4
  have hact_len : (encStepAction encS (stepFn x)).length ≤ cN * (Llen + 5) :=
    (hlen0 x).trans (Nat.mul_le_mul_left cN (Nat.add_le_add_right hx_len 1))
  have hsp_in : cN * ((encStepInput encS x).length + 1) +
      2 * (encStepAction encS (stepFn x)).length ≤ 5 * cN * (Llen + 5) := by
    nlinarith [Nat.mul_le_mul_left cN (show (encStepInput encS x).length + 1 ≤ Llen + 5 by omega)]
  rw [show mkLoop c = catCfg w none c.inPos (stepMachineMkWs inT' flagT (encStepInput encS x)
      [true]) c.catTape c.catPos [] by simp [mkLoop, stepMachineLoopCfg, hst, hout, x]]
  refine ⟨by simp [Cfg.workTapeSymbols, catCfg, stepMachineMkWs, hif.symm, tapeOfList], ?_⟩
  obtain ⟨hr1, hr2⟩ := stepMachine_round_prefix hne (htrW x) w c.inPos c.catTape c.catPos
    (s := s) (cb := cb) hbin (by omega) (by omega)
  let ws2 := Function.update (Function.update (fun _ => []) flagT [true]) outT' actW
  have hcl_apply (ip) (ct) (cp) (wf outL) (hd) (hb : IsBinaryCatalytic cb ct cp) :=
    stepMachine_round_cleanup inT' outT' flagT scratchT ((Fin.castAdd_injective _ 2).ne hne)
      (Fin.castAdd_ne_natAdd _ _) (Fin.castAdd_ne_natAdd _ _) hof hif
      (Fin.ext_iff.not.mpr (by simp [flagT, scratchT])) w s cb ip ct cp actW wf outL hd
      (by nlinarith [show actW.length ≤ cN * (Llen + 5) from hact_len, show K = k1 + 5 from rfl]) hb
  have hdone {tT} (hrT : CatRuns _ s cb (catCfg w none c.inPos ws2 c.catTape c.catPos [])
      (mkLoop (c.stepWith w stepFn)) tT) (htT : tT ≤ 8 * actW.length + 39) :=
    (⟨_, stepMachine_round_card_bound hx_len hact_len htT, hr1.seq (hr2.seq hrT)⟩ :
      ∃ tR ≤ C1 * 2 ^ (C2 * (Llen + 1)) - 1, CatRuns catRound s cb _ _ tR)
  cases hact : stepFn x with
  | halt b =>
    have hactW : actW = [false, b] := by simp [actW, hact, encStepAction]
    have hdrop : drop6Slot4T.run 0 actW = [] := hactW ▸ drop6Slot4T_run_halt false b
    have hr3 := catRuns_applyCatAction_halt hof (s := s) (b := b) (by omega) (ws := ws2)
      (by simp [ws2, hactW]) (by simp [ws2, hof.symm]) hbin (w := w) (inPos := c.inPos) (out := [])
    rw [List.nil_append, show Function.update ws2 flagT [] =
        Function.update (Function.update (fun _ => []) flagT []) outT' actW by
      simp [ws2, Function.update_comm hof]] at hr3
    have hcl := hdrop ▸ hcl_apply c.inPos c.catTape c.catPos [] [b] (hdrop ▸ Nat.zero_le _) hbin
    exact hdone (hr3.seq (by simpa [mkLoop, stepMachineLoopCfg, CatalyticStepCfg.stepWith, hst, x,
      hact] using hcl)) (by simp [hactW])
  | cont s' idir flip cdir =>
    have hactW : actW = [true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ encS s' := by
      simp [actW, hact, encStepAction]
    have hdrop : drop6Slot4T.run 0 actW = [false, false, false, false] ++ encS s' :=
      hactW ▸ drop6Slot4T_run_cont ..
    have hbin_next : IsBinaryCatalytic cb
        (if flip then flipCell c.catTape c.catPos else c.catTape) (c.catPos + cdir.toInt) := by
      simpa only [CatalyticStepCfg.stepWith, hst, x, hact] using hbin'
    have hr3 := catRuns_applyCatAction_cont outT' flagT (s := s) (idir := idir) (cdir := cdir)
      (flip := flip) (rest := encS s') (by omega) (ws := ws2) (by simp [ws2, hactW]) hbin
      hbin_next (w := w) (inPos := c.inPos) (out := [])
    have hcl := hdrop ▸ hcl_apply (moveInputPos c.inPos idir.toSign) _ _ [true] []
      (hdrop.symm ▸ by simp [hactW]) hbin_next
    exact hdone (hr3.seq (by
      simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.nil_append] at hcl
      simp only [mkLoop, stepMachineLoopCfg, CatalyticStepCfg.stepWith, ws2, hst, x, hact,
        Option.isSome_some, ↓reduceIte, Option.toList]
      exact hcl)) (by
      simp only [hactW, List.cons_append, List.nil_append, List.length_cons]
      omega)

private theorem alignOnWords {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {k0 k1 kMax cN : ℕ} {State0 StateW : Type} [Fintype State0]
    (hk : k1 ≤ kMax) (tmW : MultiTapeTM (k1 + 1 + 2) Bool StateW)
    (inT outT : Fin (k1 + 1 + 2)) (hne : inT ≠ outT)
    (htrW : ∀ x, TransformsTapes tmW
      (fun _ ws => ws = Function.update (fun _ => []) inT (encA x))
      (fun _ ws ws' em => ws' = Function.update ws outT (encB (f x)) ∧ em = [])
      (((encA x).length + 2) *
        storageBound Bool State0 k0 (cN * ((encA x).length + 1)) + (encB (f x)).length + 6)
      (cN * ((encA x).length + 1) + 2 * (encA x).length + 2 * (encB (f x)).length +
        3 * k1 + 18)) :
    ∃ (tmW' : MultiTapeTM (kMax + 1 + 2) Bool StateW),
      ∀ x, TransformsTapes tmW'
        (fun _ ws => ws = Function.update (fun _ => []) ⟨0, by omega⟩ (encA x))
        (fun _ ws ws' em => ws' = Function.update ws ⟨1, by omega⟩ (encB (f x)) ∧ em = [])
        (((encA x).length + 2) *
          storageBound Bool State0 k0 (cN * ((encA x).length + 1)) + (encB (f x)).length + 6)
        (cN * ((encA x).length + 1) + 2 * (encA x).length + 2 * (encB (f x)).length +
          3 * kMax + 18) := by
  let embLE : Fin (k1 + 1 + 2) ↪ Fin (kMax + 1 + 2) := Fin.castLEEmb (by omega)
  let p1 := Equiv.swap (embLE inT) ⟨0, by omega⟩
  let e := embLE.trans (p1.trans (Equiv.swap (p1 (embLE outT)) ⟨1, by omega⟩)).toEmbedding
  have hp1_out : p1 (embLE outT) ≠ ⟨0, by omega⟩ := fun h =>
    hne (embLE.injective (p1.injective (h.trans (Equiv.swap_apply_left _ _).symm))).symm
  have he_in : e inT = ⟨0, by omega⟩ := by
    change Equiv.swap _ _ (p1 (embLE inT)) = _
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp1_out.symm (by simp)]
  have he_out : e outT = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
  refine ⟨tmW.extendTapes e, fun x => ((htrW x).extendTapes e).imp
    (fun _ ws hws => funext fun j => ?_)
    (fun _ ws ws' em _ ⟨⟨hsub, hem⟩, hrest⟩ => ⟨funext fun i => ?_, hem⟩) le_rfl (by omega)⟩
  · by_cases hj : j = inT <;>
      simp [hws, hj, ← he_in, e.injective.eq_iff]
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      by_cases hj : j = outT <;>
        simpa [hj, ← he_out, e.injective.eq_iff] using congrFun hsub j
    · rw [hrest i hi, Function.update_of_ne (fun h => hi ⟨outT, he_out.trans h.symm⟩)]

/-- Compile an initial state and two linear-space catalytic macro-step transitions (`stepFalse`,
`stepTrue`) onto a shared `(K + 1)`-tape binary machine layout `(initTM, roundF, roundT)` with
uniform clean space bound `D * (L + 1)` and round step bound `C1 * 2 ^ (C2 * (L + 1)) - 1`. -/
theorem exists_catInit_and_dualRounds {σ : Type} {encS : σ ↪ List Bool}
    (initState : σ) (stepFalse stepTrue : StepInput σ → StepAction σ)
    (hF : ComputableInSpaceWithOutput stepFalse (encStepInput encS) (encStepAction encS)
      fun x => (encStepInput encS x).length)
    (hT : ComputableInSpaceWithOutput stepTrue (encStepInput encS) (encStepAction encS)
      fun x => (encStepInput encS x).length) :
    ∃ (D C0 C1 C2 K : ℕ) (inT flagT : Fin K) (SInit SF ST : Type)
      (_ : Finite SInit) (_ : Finite SF) (_ : Finite ST)
      (initTM : MultiTapeTM (K + 1) Bool SInit)
      (roundF : MultiTapeTM (K + 1) Bool SF)
      (roundT : MultiTapeTM (K + 1) Bool ST),
      inT ≠ flagT ∧
      (∀ (w τ : List Bool) (L cb : ℕ), τ.length = cb →
        CatRuns initTM (D * (L + 1)) cb
          (catCfg w none ⟨1, by omega⟩ (fun _ => []) (catalyticTape τ) 0 [])
          (catCfg w none ⟨1, by omega⟩
            (stepMachineMkWs inT flagT
              (encStepInput encS ⟨initState, inputSymAt w ⟨1, by omega⟩, catalyticTape τ 0⟩)
              [true])
            (catalyticTape τ) 0 [])
          C0) ∧
      (∀ (b : Bool) (w : List Bool) (L cb : ℕ) (c : CatalyticStepCfg σ w) (st : σ),
        c.state = some st → c.out = none → (encS st).length ≤ L →
        IsBinaryCatalytic cb c.catTape c.catPos →
        let stepFn := if b then stepTrue else stepFalse
        IsBinaryCatalytic cb (c.stepWith w stepFn).catTape (c.stepWith w stepFn).catPos →
        let mkLoop (cfg : CatalyticStepCfg σ w) : Cfg (K + 1) Bool Unit w :=
          catCfg w none cfg.inPos
            (stepMachineMkWs inT flagT
              (match cfg.state with
               | some s' => encStepInput encS ⟨s', inputSymAt w cfg.inPos, cfg.catTape cfg.catPos⟩
               | none => headerBits (inputSymAt w cfg.inPos) (cfg.catTape cfg.catPos))
              (if cfg.state.isSome then [true] else []))
            cfg.catTape cfg.catPos cfg.out.toList
        ∃ tR ≤ C1 * 2 ^ (C2 * (L + 1)) - 1,
          (if b then CatRuns roundT (D * (L + 1)) cb (mkLoop c) (mkLoop (c.stepWith w stepFn)) tR
           else CatRuns roundF (D * (L + 1)) cb (mkLoop c) (mkLoop (c.stepWith w stepFn)) tR)) := by
  obtain ⟨cNF, k0F, k1F, S0F, _, SWF, _, tmWF, inTF, outTF, hneF, hlenF, htrWF⟩ :=
    exists_onWords_of_computableInSpaceWithOutput hF
  obtain ⟨cNT, k0T, k1T, S0T, _, SWT, _, tmWT, inTT, outTT, hneT, hlenT, htrWT⟩ :=
    exists_onWords_of_computableInSpaceWithOutput hT
  let kMax := max k1F k1T
  obtain ⟨tmWF', htrWF'⟩ := alignOnWords (le_max_left k1F k1T) tmWF inTF outTF hneF htrWF
  obtain ⟨tmWT', htrWT'⟩ := alignOnWords (le_max_right k1F k1T) tmWT inTT outTT hneT htrWT
  let K := (kMax + 1 + 2) + 2
  let inT0 : Fin (kMax + 1 + 2) := ⟨0, by omega⟩
  let outT0 : Fin (kMax + 1 + 2) := ⟨1, by omega⟩
  have h01 : inT0 ≠ outT0 := by simp [inT0, outT0]
  let inT' : Fin K := inT0.castAdd 2
  let flagT : Fin K := Fin.natAdd (kMax + 1 + 2) 0
  let scratchT : Fin K := Fin.natAdd (kMax + 1 + 2) 1
  let initWord := [false, false, false, false] ++ encS initState
  obtain ⟨_, _, writeInitTM, tW1, hW1⟩ := exists_writeConstTape (K := K) initWord inT'
  obtain ⟨_, _, writeFlagTM, tW2, hW2⟩ := exists_writeConstTape (K := K) [true] flagT
  let mkRound {SW : Type} (tmW : MultiTapeTM (kMax + 1 + 2) Bool SW) :=
    stepMachineRoundTM tmW inT' (outT0.castAdd 2) flagT scratchT
      ((Fin.castAdd_injective _ 2).ne h01) (Fin.castAdd_ne_natAdd _ _) (Fin.castAdd_ne_natAdd _ _)
  let D := 2 * initWord.length + 5 * max cNF cNT * 6 + 6 * K + 3 * kMax + 60
  let C1 := max (6 * storageBoundBase Bool S0F k0F + 50 * cNF + 80)
    (6 * storageBoundBase Bool S0T k0T + 50 * cNT + 80)
  let C2 := max (5 * cNF * storageBoundExp Bool k0F + 2) (5 * cNT * storageBoundExp Bool k0T + 2)
  refine ⟨D, tW1 + (tW2 + 6), C1, C2, K, inT', flagT, _, _, _, inferInstance, inferInstance,
    inferInstance, (liftClean writeInitTM).seq ((liftClean writeFlagTM).seq (peekInAndCat inT')),
    mkRound tmWF', mkRound tmWT', Fin.castAdd_ne_natAdd _ _, fun w τ L cb hlen => ?_,
    fun b w L cb c st hst hout hlen hbin hbin' => ?_⟩
  · have hD : 2 * ([false, false, false, false] ++ encS initState).length + K + 6 ≤ D := by
      dsimp only [D, initWord]
      omega
    have hBs : 2 * ([false, false, false, false] ++ encS initState).length + K + 6 ≤ D * (L + 1) :=
      hD.trans (Nat.le_mul_of_pos_right D (Nat.succ_pos L))
    exact stepMachine_init_runs (Fin.castAdd_ne_natAdd _ _) initState w τ hW1 hW2
      (by omega) (by omega) (by omega) (by simpa [hlen] using isBinaryCatalytic_catalyticTape τ)
  · have hBs : 5 * max cNF cNT * (L + 5) + 4 * (L + 4) + 6 * K + 3 * kMax + 40 ≤ D * (L + 1) := by
      dsimp only [D]
      nlinarith [Nat.mul_le_mul_left (5 * max cNF cNT) (show L + 5 ≤ 6 * (L + 1) by omega),
        Nat.le_mul_of_pos_right (6 * K + 3 * kMax) (Nat.succ_pos L),
        show (5 * max cNF cNT) * (6 * (L + 1)) = (5 * max cNF cNT * 6) * (L + 1) by ring]
    have hcap {c1 c2 tR : ℕ} (h1 : c1 ≤ C1) (h2 : c2 ≤ C2) (ht : tR ≤ c1 * 2 ^ (c2 * (L + 1)) - 1) :
        tR ≤ C1 * 2 ^ (C2 * (L + 1)) - 1 :=
      ht.trans (Nat.sub_le_sub_right
        (Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h2))) 1)
    cases b
    · have := Nat.mul_le_mul_right (L + 5) (Nat.mul_le_mul_left 5 (le_max_left cNF cNT))
      obtain ⟨_, tR, htR, hrun⟩ := stepMachine_single_round stepFalse tmWF' inT0 outT0 h01 hlenF
        htrWF' w L cb (D * (L + 1)) (by omega) c hst hout hlen hbin hbin'
      exact ⟨tR, hcap (le_max_left _ _) (le_max_left _ _) htR, hrun⟩
    · have := Nat.mul_le_mul_right (L + 5) (Nat.mul_le_mul_left 5 (le_max_right cNF cNT))
      obtain ⟨_, tR, htR, hrun⟩ := stepMachine_single_round stepTrue tmWT' inT0 outT0 h01 hlenT
        htrWT' w L cb (D * (L + 1)) (by omega) c hst hout hlen hbin hbin'
      exact ⟨tR, hcap (le_max_right _ _) (le_max_right _ _) htR, hrun⟩

private theorem macroStep_out_eq_none_of_state_eq_some {σ : Type*} (M : CatalyticStepMachine σ)
    (w τ : List Bool) : ∀ {t : ℕ} {st : σ},
      ((M.macroStep w)^[t] (M.initCfg w τ)).state = some st →
      ((M.macroStep w)^[t] (M.initCfg w τ)).out = none
  | 0, _, _ => rfl
  | t + 1, _, hst => by
    rw [Function.iterate_succ_apply'] at hst ⊢
    unfold CatalyticStepMachine.macroStep at hst ⊢
    split at hst
    · exact macroStep_out_eq_none_of_state_eq_some M w τ hst
    · split at hst <;> simp_all

private theorem macroStep_state_eq_none_of_out_eq_some {σ : Type*} (M : CatalyticStepMachine σ)
    (w τ : List Bool) {t : ℕ} {b : Bool}
    (hout : ((M.macroStep w)^[t] (M.initCfg w τ)).out = some b) :
    ((M.macroStep w)^[t] (M.initCfg w τ)).state = none := by
  cases hst : ((M.macroStep w)^[t] (M.initCfg w τ)).state with
  | none => rfl
  | some _ => nomatch (macroStep_out_eq_none_of_state_eq_some M w τ hst).symm.trans hout

private theorem macroStep_catPos_bound_le {σ : Type*} (M : CatalyticStepMachine σ)
    (w τ : List Bool) {cb T : ℕ}
    (hpos : ∀ t < T,
      -1 ≤ ((M.macroStep w)^[t] (M.initCfg w τ)).catPos ∧
      ((M.macroStep w)^[t] (M.initCfg w τ)).catPos ≤ cb)
    (hhalt : ((M.macroStep w)^[T] (M.initCfg w τ)).state = none)
    {t : ℕ} (ht : t ≤ T) :
    -1 ≤ ((M.macroStep w)^[t] (M.initCfg w τ)).catPos ∧
    ((M.macroStep w)^[t] (M.initCfg w τ)).catPos ≤ cb := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact hpos t hlt
  · rcases t with _ | k
    · nomatch hhalt
    · rw [Function.iterate_succ_apply'] at hhalt ⊢
      rcases hprev : ((M.macroStep w)^[k] (M.initCfg w τ)).state with _ | s
      · simpa only [CatalyticStepMachine.macroStep, hprev] using hpos k (Nat.lt_succ_self k)
      · simp only [CatalyticStepMachine.macroStep, hprev] at hhalt ⊢
        cases hact : M.step _ <;> simp_all [hpos k (Nat.lt_succ_self k)]

private theorem macroStep_first_halt {σ : Type*} {encS : σ ↪ List Bool}
    (M : CatalyticStepMachine σ) (w τ : List Bool) {L T : ℕ}
    (hpre : ∀ t < T, ∀ st, ((M.macroStep w)^[t] (M.initCfg w τ)).state = some st →
      (encS st).length ≤ L)
    (hhalt : ((M.macroStep w)^[T] (M.initCfg w τ)).state = none) :
    ∃ T₀ ≤ T,
      (∀ t < T₀, ∃ st, ((M.macroStep w)^[t] (M.initCfg w τ)).state = some st ∧
        ((M.macroStep w)^[t] (M.initCfg w τ)).out = none ∧ (encS st).length ≤ L) ∧
      ((M.macroStep w)^[T₀] (M.initCfg w τ)).state = none ∧
      (M.macroStep w)^[T] (M.initCfg w τ) = (M.macroStep w)^[T₀] (M.initCfg w τ) := by
  classical
  have hEx : ∃ t, ((M.macroStep w)^[t] (M.initCfg w τ)).state = none := ⟨T, hhalt⟩
  refine ⟨Nat.find hEx, Nat.find_min' hEx hhalt, fun t ht => ?_, Nat.find_spec hEx, ?_⟩
  · rcases hst : ((M.macroStep w)^[t] (M.initCfg w τ)).state with _ | st
    · exact absurd hst (Nat.find_min hEx ht)
    · exact ⟨st, rfl, macroStep_out_eq_none_of_state_eq_some M w τ hst,
        hpre t (lt_of_lt_of_le ht (Nat.find_min' hEx hhalt)) st hst⟩
  · rw [← Nat.sub_add_cancel (Nat.find_min' hEx hhalt), Function.iterate_add_apply,
      Function.iterate_fixed (by simp [CatalyticStepMachine.macroStep, Nat.find_spec hEx])]

/-- **Time-and-space compiling of a `CatalyticStepMachine` into a native `MultiTapeTM`**:
if `M.step` runs in space linear in `encStepInput`, then there exist uniform constants
`D, C0, C1, C2` and a single finite-state binary `(K + 1)`-tape machine `tm` (depending only on
`M`, `encS`, and `hstep`) such that for every input type `α`, encoding `enc`, language `A`, and
schedule `(L, c)`, whenever active states reached before `T` have encodings of length
`≤ L |enc a|`, the catalytic head stays in `[-1, c |enc a|]` at every step `t < T`, and at step
`T` the machine has emitted the decision bit for `A` (which forces halting and the endpoint head
bound) while restoring the catalytic tape identically, `tm` decides `A` catalytically in clean space
`D * (L n + 1)`, catalytic space `c n`, and total steps at most
`C0 + T * (C1 * 2 ^ (C2 * (L n + 1)))`. -/
theorem CatalyticStepMachine.exists_decider_in_time_and_space {σ : Type}
    {encS : σ ↪ List Bool} (M : CatalyticStepMachine σ)
    (hstep : ComputableInSpaceWithOutput M.step (encStepInput encS) (encStepAction encS)
      fun x => (encStepInput encS x).length) :
    ∃ (D C0 C1 C2 K : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeTM (K + 1) Bool State),
      ∀ {α : Type} {enc : α ↪ List Bool} {A : Set α} (L c : ℕ → ℕ)
        (a : α) (τ : List Bool), τ.length = c (enc a).length →
        ∀ (T : ℕ),
          (∀ t < T, ∀ st, ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).state = some st →
            (encS st).length ≤ L (enc a).length) →
          (∀ t < T,
            -1 ≤ ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).catPos ∧
            ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).catPos ≤ c (enc a).length) →
          ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).catTape = catalyticTape τ →
          ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).out =
            some (open scoped Classical in decide (a ∈ A)) →
          (∀ t, CleanInWindow (D * (L (enc a).length + 1))
            (tm.step^[t] (catalyticInit tm (enc a) τ))) ∧
          (∀ t, IsBinaryCatalytic (c (enc a).length)
            ((tm.step^[t] (catalyticInit tm (enc a) τ)).workTapes (Fin.last K))
            ((tm.step^[t] (catalyticInit tm (enc a) τ)).workTapePos (Fin.last K))) ∧
          ∃ Ttm ≤ C0 + T * (C1 * 2 ^ (C2 * (L (enc a).length + 1))),
            (tm.step^[Ttm] (catalyticInit tm (enc a) τ)).Halted ∧
            (tm.step^[Ttm] (catalyticInit tm (enc a) τ)).workTapes (Fin.last K) =
              catalyticTape τ ∧
            (tm.step^[Ttm] (catalyticInit tm (enc a) τ)).output =
              [open scoped Classical in decide (a ∈ A)] := by
  obtain ⟨D, C0, C1, C2, K, inT, flagT, _, _, _, _, _, _, initTM, roundF, _, hif, hInit, hDual⟩ :=
    exists_catInit_and_dualRounds M.init M.step M.step hstep hstep
  let tm := initTM.seq (whileCond (fun _ wk => (wk flagT.castSucc).isSome) roundF)
  refine ⟨D, C0 + 1, C1 + 1, C2, K, _, inferInstance, tm,
    fun {α} {enc} {A} L c a τ hlen T hpre hpos hrest hout => ?_⟩
  let w := enc a
  have hhalt := macroStep_state_eq_none_of_out_eq_some M w τ hout
  obtain ⟨T₀, hT₀_le, hpre₀, hhalt₀, hT_eq⟩ := macroStep_first_halt M w τ hpre hhalt
  rw [hT_eq] at hrest hout
  have hbin_all := stepMachine_isBinaryCatalytic_all M w τ (c w.length) T₀ hlen
    (fun t ht => ⟨_, (hpre₀ t ht).choose_spec.1⟩)
    (fun _ ht => macroStep_catPos_bound_le M w τ hpos hhalt (ht.trans hT₀_le))
  let loopCfg (t : ℕ) := stepMachineLoopCfg encS inT flagT w ((M.macroStep w)^[t] (M.initCfg w τ))
  let Bround := (C1 + 1) * 2 ^ (C2 * (L w.length + 1)) - 1
  have hRound (t : ℕ) (ht : t < T₀) : ∃ tR ≤ Bround,
      CatRuns roundF (D * (L w.length + 1)) (c w.length) (loopCfg t) (loopCfg (t + 1)) tR := by
    obtain ⟨st, hst, hout_t, hlen_st⟩ := hpre₀ t ht
    have hnext : (((M.macroStep w)^[t] (M.initCfg w τ)).stepWith w M.step) =
        (M.macroStep w)^[t + 1] (M.initCfg w τ) :=
      (Function.iterate_succ_apply' (M.macroStep w) t (M.initCfg w τ)).symm
    obtain ⟨tR, htR, hr⟩ := hDual false w (L w.length) (c w.length) _ st hst hout_t hlen_st
      (hbin_all t ht.le)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, hnext] using hbin_all (t + 1) (by omega))
    simp only [Bool.false_eq_true, ↓reduceIte, hnext] at hr
    exact ⟨tR, htR.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.le_succ C1)) 1), hr⟩
  choose tR htRle hRoundRuns using hRound
  obtain ⟨tLoop, htLoop_le, hLoopRun⟩ := CatRuns.whileLoop
    (cond := fun _ wk => (wk flagT.castSucc).isSome) loopCfg T₀ Bround
    (fun i => if h : i < T₀ then tR i h else 0)
    (fun i hi => ⟨by
      obtain ⟨_, hst, _, _⟩ := hpre₀ i hi
      simp [loopCfg, stepMachineLoopCfg, hst, Cfg.workTapeSymbols, catCfg, stepMachineMkWs,
        hif.symm, tapeOfList], by simpa [hi] using hRoundRuns i hi,
      by simpa [hi] using htRle i hi⟩)
    (by simp [loopCfg, stepMachineLoopCfg, hhalt₀, Cfg.workTapeSymbols, catCfg, stepMachineMkWs,
      hif.symm, tapeOfList]) (catSafe_catCfg (hbin_all T₀ le_rfl))
  have hFull := (hInit w τ (L w.length) (c w.length) hlen).seq hLoopRun
  have hinit_eq : (catCfg w (none : Option Unit) ⟨1, by omega⟩ (fun _ => [])
      (catalyticTape τ) 0 []).withState (some tm.q₀) = catalyticInit tm w τ := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      induction i using Fin.lastCases <;> simp [catCfg, Cfg.withState, catalyticInit]
  have hfin_eq : tm.step^[C0 + tLoop] (catalyticInit tm w τ) = (loopCfg T₀).withState none :=
    hinit_eq ▸ hFull.run_eq
  rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos C1) (Nat.two_pow_pos _))] at htLoop_le
  have hT_le := htLoop_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hT₀_le) 1)
  simp only [w, Nat.succ_eq_add_one] at hT_le
  exact ⟨fun t => (hinit_eq ▸ hFull.safe_all t).1, fun t => (hinit_eq ▸ hFull.safe_all t).2,
    C0 + tLoop, by omega, hfin_eq.symm ▸ rfl,
    by simpa [hfin_eq, loopCfg, stepMachineLoopCfg, catCfg, Cfg.withState, w] using hrest,
    by simp [hfin_eq, loopCfg, stepMachineLoopCfg, catCfg, Cfg.withState, w, hout]⟩

/-- **Compiling a `CatalyticStepMachine` into `CSPACE`**: if `M.step` runs in space linear in
`encStepInput`, the catalyst length satisfies `c n ≤ 2 ^ (D₀ * (L n + 1))` for some `D₀`,
reachable states have encodings of length `≤ L |enc a|`, catalytic head stays in
`[-1, c |enc a|]`, and `M` halts deciding `A` while restoring the catalytic tape identically, then
`A ∈ CSPACE enc (fun n => D * (L n + 1)) c` for an explicit constant `D`. -/
theorem CatalyticStepMachine.mem_CSPACE {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : CatalyticStepMachine σ) {A : Set α}
    (hstep : ComputableInSpaceWithOutput M.step (encStepInput encS) (encStepAction encS)
      fun x => (encStepInput encS x).length)
    (L c : ℕ → ℕ)
    (haddr : ∃ D₀ : ℕ, ∀ n, c n ≤ 2 ^ (D₀ * (L n + 1)))
    (hrun : ∀ (a : α) (τ : List Bool), τ.length = c (enc a).length →
      ∃ T,
        (∀ t < T, ∃ st, ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).state = some st ∧
          ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).out = none ∧
          (encS st).length ≤ L (enc a).length) ∧
        (∀ t ≤ T,
          -1 ≤ ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).catPos ∧
          ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).catPos ≤ c (enc a).length) ∧
        ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).state = none ∧
        ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).catTape = catalyticTape τ ∧
        ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).out =
          some (open scoped Classical in decide (a ∈ A))) :
    ∃ D : ℕ, A ∈ CSPACE enc (fun n => D * (L n + 1)) c := by
  obtain ⟨D₀, hD₀⟩ := haddr
  obtain ⟨D, _, _, _, K, State, hFin, tm, htm⟩ := M.exists_decider_in_time_and_space hstep
  refine ⟨max D D₀, fun n => (hD₀ n).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (le_max_right D D₀))),
    K, State, hFin, tm, fun a τ hlen => ?_⟩
  obtain ⟨T, hpre, hpos, _, hrest, hout⟩ := hrun a τ hlen
  obtain ⟨hclean, hcat, Ttm, _, hTtm⟩ := htm (A := A) L c a τ hlen T
    (fun t ht _ hst => Option.some.inj ((hpre t ht).choose_spec.1.symm.trans hst) ▸
      (hpre t ht).choose_spec.2.2)
    (fun t ht => hpos t ht.le) hrest hout
  exact ⟨fun t i => (hclean t i).trans (Nat.mul_le_mul_right _ (le_max_left D D₀)),
    hcat, Ttm, hTtm⟩

/-- Logarithmic-space corollary: `CatalyticStepMachine` with `O(log n)` state length and
polynomial catalytic tape length places `A ∈ CL enc`. -/
theorem CatalyticStepMachine.mem_CL {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : CatalyticStepMachine σ) {A : Set α}
    (hstep : ComputableInSpaceWithOutput M.step (encStepInput encS) (encStepAction encS)
      fun x => (encStepInput encS x).length)
    (cL : ℕ) (p : Polynomial ℕ)
    (hrun : ∀ (a : α) (τ : List Bool), τ.length = p.eval (enc a).length →
      ∃ T,
        (∀ t < T, ∃ st, ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).state = some st ∧
          ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).out = none ∧
          (encS st).length ≤ cL * (Nat.log2 (enc a).length + 1)) ∧
        (∀ t ≤ T,
          -1 ≤ ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).catPos ∧
          ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).catPos ≤ p.eval (enc a).length) ∧
        ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).state = none ∧
        ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).catTape = catalyticTape τ ∧
        ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).out =
          some (open scoped Classical in decide (a ∈ A))) :
    A ∈ CL enc := by
  obtain ⟨d₀, hd₀⟩ := (Cslib.PolynomiallyBounded.polynomial_eval p).exists_clog_le_mul_log
  have haddr : ∃ D₀ : ℕ, ∀ n, p.eval n ≤ 2 ^ (D₀ * ((cL + 1) * (Nat.log2 n + 1) + 1)) :=
    ⟨d₀, fun n => ((Nat.clog_le_iff_le_pow one_lt_two).1 (Nat.log2_eq_log_two ▸ hd₀ n)).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left d₀ (by nlinarith)))⟩
  obtain ⟨D, hA⟩ := M.mem_CSPACE hstep (fun n => (cL + 1) * (Nat.log2 n + 1))
    (fun n => p.eval n) haddr fun a τ hτ => by
      obtain ⟨T, hpre, hpos, hhalt, hrest, hout⟩ := hrun a τ hτ
      exact ⟨T, fun t ht => let ⟨st, h1, h2, h3⟩ := hpre t ht
        ⟨st, h1, h2, h3.trans (Nat.mul_le_mul_right _ (Nat.le_succ cL))⟩, hpos, hhalt, hrest, hout⟩
  exact ⟨D * (cL + 2), p, CSPACE_mono_space (fun _ => by nlinarith) hA⟩

/-! ### Catalytic counter programs with random access to input and catalytic tapes -/

/-- Instruction set of a `CatalyticCounterProgram`, reusing `Turing.CounterProgram.Expr`. -/
inductive CatInstr : Type where
  /-- Assign `rhs.eval regs` to register `dst` and jump to `next`. -/
  | assign (dst : ℕ) (rhs : CounterProgram.Expr) (next : ℕ)
  /-- Branch to `onTrue` if `a.eval regs < b.eval regs`, else `onFalse`. -/
  | lt (a b : CounterProgram.Expr) (onTrue onFalse : ℕ)
  /-- Read input bit at `addr.eval regs`, branching on `some true`, `some false`, or `none`. -/
  | inRead (addr : CounterProgram.Expr) (onTrue onFalse onNone : ℕ)
  /-- Read catalytic bit at `addr.eval regs`, branching on `some true`, `some false`, or `none`. -/
  | catRead (addr : CounterProgram.Expr) (onTrue onFalse onNone : ℕ)
  /-- Flip catalytic bit at `addr.eval regs` (no-op if out of bounds) and jump to `next`. -/
  | catFlip (addr : CounterProgram.Expr) (next : ℕ)
  /-- Halt with Boolean answer `accept`. -/
  | halt (accept : Bool)
  deriving Inhabited

/-- A finite list of `CatInstr` over `registers` natural-number registers. -/
structure CatalyticCounterProgram : Type where
  /-- Instruction sequence; labels outside `code` default to `.halt false`. -/
  code : List CatInstr
  /-- Number of registers initialized to `0`. -/
  registers : ℕ

/-- Instruction at `label`, defaulting to `.halt false` out of range. -/
@[expose] def CatalyticCounterProgram.instr (P : CatalyticCounterProgram) (label : ℕ) : CatInstr :=
  P.code.getD label (.halt false)

/-- High-level configuration of a `CatalyticCounterProgram`: `(label, regs, catBits)`. -/
structure CatCounterCfg : Type where
  /-- Program counter. -/
  label : ℕ
  /-- Clean natural-number registers. -/
  regs : List ℕ
  /-- Current binary catalytic tape contents. -/
  cat : List Bool

/-- Initial high-level configuration with `P.registers` zeroed registers and catalytic word `τ`. -/
@[expose] def CatalyticCounterProgram.initCfg (P : CatalyticCounterProgram) (τ : List Bool) :
    CatCounterCfg where
  label := 0
  regs := List.replicate P.registers 0
  cat := τ

/-- Flip bit `j` of a `List Bool` if `j < cat.length`; leave unchanged otherwise. -/
@[expose] def flipBitList (cat : List Bool) (j : ℕ) : List Bool :=
  match cat[j]? with
  | none => cat
  | some b => cat.set j (!b)

@[simp] theorem length_flipBitList (cat : List Bool) (j : ℕ) :
    (flipBitList cat j).length = cat.length := by
  unfold flipBitList
  cases cat[j]? <;> simp

/-- Reading bit `j` of `flipBitList cat idx` with default `d` when `idx < cat.length`. -/
theorem getD_flipBitList {cat : List Bool} {idx j : ℕ} {d : Bool} (hidx : idx < cat.length) :
    (flipBitList cat idx).getD j d =
      if j = idx then !(cat.getD idx d) else cat.getD j d := by
  simp only [flipBitList, List.getElem?_eq_getElem hidx]
  by_cases hj : j = idx
  · subst hj
    simp [List.getD_eq_getElem?_getD, hidx]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), hj]

theorem catalyticTape_flipBitList (cat : List Bool) (j : ℕ) :
    catalyticTape (flipBitList cat j) = flipCell (catalyticTape cat) (j : ℤ) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    simp only [catalyticTape, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, flipCell,
      Function.update_self, flipBitList]
    cases h : cat[j]? with
    | none => simp [h]
    | some _ => simp [(List.getElem?_eq_some_iff.mp h).1]
  · rw [flipCell, Function.update_of_ne hz]
    by_cases h0 : 0 ≤ z
    · cases h : cat[j]? <;>
        simp [catalyticTape, h0, flipBitList, h, List.getElem?_set_ne (show j ≠ z.toNat by omega)]
    · simp [catalyticTape, h0]

/-- Reading `catalyticTape cat` at an in-range natural index returns `some (cat.getD j false)`. -/
theorem catalyticTape_at_nat {cat : List Bool} {j : ℕ} (hj : j < cat.length) :
    catalyticTape cat (j : ℤ) = some (cat.getD j false) := by
  simp [catalyticTape, List.getD_eq_getElem?_getD, hj]

/-- Conditionally flipping one bit preserves the length of a catalytic tape list. -/
theorem length_ite_flipBitList (cat : List Bool) (j : ℕ) (fl : Bool) :
    (if fl then flipBitList cat j else cat).length = cat.length := by
  cases fl <;> simp

/-- Reading bit `j` after conditionally flipping `idx < cat.length` XORs index `idx` by `fl`. -/
theorem getD_ite_flipBitList {cat : List Bool} {idx j : ℕ} {fl : Bool} (hidx : idx < cat.length) :
    (if fl then flipBitList cat idx else cat).getD j false =
      if j = idx then (cat.getD j false) ^^ fl else cat.getD j false := by
  cases fl
  · simp
  · simp only [↓reduceIte, getD_flipBitList hidx]
    by_cases h : j = idx <;> simp [h]

/-- Two equal-length lists agree if their defaulted lookups with `d` agree on all valid indices. -/
theorem list_eq_of_length_and_getD {α : Type*} (d : α) {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length)
    (hget : ∀ j < l₁.length, l₁.getD j d = l₂.getD j d) : l₁ = l₂ :=
  List.ext_getElem hlen fun i hi₁ hi₂ => by
    simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using hget i hi₁

/-- Flipping the same index twice restores the catalytic tape list. -/
theorem flipBitList_flipBitList (cat : List Bool) (idx : ℕ) :
    flipBitList (flipBitList cat idx) idx = cat := by
  by_cases hidx : idx < cat.length
  · refine list_eq_of_length_and_getD false (by simp) fun j _ => ?_
    simp only [getD_flipBitList (length_flipBitList cat idx ▸ hidx), getD_flipBitList hidx]
    by_cases h : j = idx <;> simp [h]
  · simp [flipBitList, List.getElem?_eq_none (Nat.le_of_not_lt hidx)]

/-- One high-level step of `P` on read-only input word `w`. -/
@[expose] def CatalyticCounterProgram.exec (P : CatalyticCounterProgram) (w : List Bool)
    (c : CatCounterCfg) : CatCounterCfg :=
  match P.instr c.label with
  | .assign dst rhs next => ⟨next, c.regs.set dst (rhs.eval c.regs), c.cat⟩
  | .lt a b onT onF => ⟨if a.eval c.regs < b.eval c.regs then onT else onF, c.regs, c.cat⟩
  | .inRead addr onT onF onN =>
    let next := match w[addr.eval c.regs]? with
      | some true => onT
      | some false => onF
      | none => onN
    ⟨next, c.regs, c.cat⟩
  | .catRead addr onT onF onN =>
    let next := match c.cat[addr.eval c.regs]? with
      | some true => onT
      | some false => onF
      | none => onN
    ⟨next, c.regs, c.cat⟩
  | .catFlip addr next => ⟨next, c.regs, flipBitList c.cat (addr.eval c.regs)⟩
  | .halt _ => c

/-- Inductively generated reachability keeping all intermediate configurations inside invariant
`Inv`. -/
inductive CatalyticCounterProgram.Reaches (P : CatalyticCounterProgram) (w : List Bool)
    (Inv : CatCounterCfg → Prop) : CatCounterCfg → CatCounterCfg → Prop where
  | refl (c : CatCounterCfg) : P.Reaches w Inv c c
  | step {c c' : CatCounterCfg} (hInv : Inv c)
      (h : P.Reaches w Inv (P.exec w c) c') : P.Reaches w Inv c c'

theorem CatalyticCounterProgram.Reaches.trans {P : CatalyticCounterProgram} {w : List Bool}
    {Inv : CatCounterCfg → Prop} {c₁ c₂ c₃ : CatCounterCfg}
    (h1 : P.Reaches w Inv c₁ c₂) (h2 : P.Reaches w Inv c₂ c₃) :
    P.Reaches w Inv c₁ c₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hInv _ ih => exact .step hInv (ih h2)

theorem CatalyticCounterProgram.Reaches.mono {P : CatalyticCounterProgram} {w : List Bool}
    {Inv₁ Inv₂ : CatCounterCfg → Prop} (hImp : ∀ c, Inv₁ c → Inv₂ c)
    {c₁ c₂ : CatCounterCfg} (h : P.Reaches w Inv₁ c₁ c₂) : P.Reaches w Inv₂ c₁ c₂ := by
  induction h with
  | refl c => exact .refl c
  | step hInv _ ih => exact .step (hImp _ hInv) ih

/-- Predicate that a list of instructions appears consecutively at base label `base`. -/
@[expose] def CatalyticCounterProgram.CodeAt (P : CatalyticCounterProgram) (base : ℕ)
    (block : List CatInstr) : Prop :=
  ∀ (i : ℕ) (hi : i < block.length), P.instr (base + i) = block[i]'hi

/-- `block` appears at `base` when `P.code.drop base` starts with `block`. For programs whose
`code` is `List.flatten` of fixed-length blocks, `codeAt_of_prefix ⟨_, rfl⟩` places any block. -/
theorem CatalyticCounterProgram.codeAt_of_prefix {P : CatalyticCounterProgram} {base : ℕ}
    {block : List CatInstr} (h : block <+: P.code.drop base) : P.CodeAt base block := fun i hi => by
  have hlt := Nat.lt_of_lt_of_le hi h.length_le
  rw [List.length_drop] at hlt
  rw [CatalyticCounterProgram.instr, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some, h.getElem hi, List.getElem_drop]

/-- A concatenated block appears at `base` iff its prefix appears at `base` and its suffix appears
at `base + l₁.length`. -/
theorem CatalyticCounterProgram.codeAt_append {P : CatalyticCounterProgram} {base : ℕ}
    {l₁ l₂ : List CatInstr} :
    P.CodeAt base (l₁ ++ l₂) ↔ P.CodeAt base l₁ ∧ P.CodeAt (base + l₁.length) l₂ :=
  ⟨fun h => ⟨fun i hi => (h i (List.length_append ▸ Nat.lt_add_right _ hi)).trans
        (List.getElem_append_left hi), fun i hi => by
        rw [Nat.add_assoc, h _ (List.length_append ▸ Nat.add_lt_add_left hi l₁.length),
          List.getElem_append_right (Nat.le_add_right _ _)]
        simp⟩,
    fun ⟨h₁, h₂⟩ i hi => (lt_or_ge i l₁.length).elim
      (fun hlt => (h₁ i hlt).trans (List.getElem_append_left hlt).symm)
      fun hge => by
        rw [List.getElem_append_right hge,
          ← h₂ (i - l₁.length) (Nat.sub_lt_left_of_lt_add hge (List.length_append ▸ hi))]
        exact congrArg P.instr (by omega)⟩

/-- Clean state of the compiled `CatalyticStepMachine`: `(label, regs, curInPos, curCatPos)`. -/
structure CatSimState : Type where
  /-- Program counter. -/
  label : ℕ
  /-- Register file. -/
  regs : List ℕ
  /-- Current input tape offset `inputPos - 1` in `0, …, |w|`. -/
  inOff : ℕ
  /-- Current catalytic tape head position in `0, …, |τ|`. -/
  catOff : ℕ

/-- Encoding of `CatSimState` via nested `encProd` / `encList` / `encNat`. -/
@[expose] def encCatSimState : CatSimState ↪ List Bool :=
  (⟨fun s => ((s.label, s.regs), (s.inOff, s.catOff)),
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl⟩ :
    CatSimState ↪ (ℕ × List ℕ) × (ℕ × ℕ)).trans
    (encProd (encProd encNat (encList encNat)) (encProd encNat encNat))

/-- Single-instruction step of the compiled `CatalyticStepMachine`. -/
@[expose] def CatInstr.simStep (ins : CatInstr) (x : StepInput CatSimState) :
    StepAction CatSimState :=
  let s := x.state
  match ins with
  | .assign dst rhs next =>
    .cont ⟨next, s.regs.set dst (rhs.eval s.regs), s.inOff, s.catOff⟩ .stay false .stay
  | .lt a b onT onF =>
    let next := if a.eval s.regs < b.eval s.regs then onT else onF
    .cont ⟨next, s.regs, s.inOff, s.catOff⟩ .stay false .stay
  | .inRead addr onT onF onN =>
    let target := addr.eval s.regs
    if s.inOff < target && x.inSym.isSome then
      .cont ⟨s.label, s.regs, s.inOff + 1, s.catOff⟩ .right false .stay
    else if target < s.inOff then
      .cont ⟨s.label, s.regs, s.inOff - 1, s.catOff⟩ .left false .stay
    else
      let next := match x.inSym with
        | some true => onT
        | some false => onF
        | none => onN
      .cont ⟨next, s.regs, s.inOff, s.catOff⟩ .stay false .stay
  | .catRead addr onT onF onN =>
    let target := addr.eval s.regs
    if s.catOff < target && x.catSym.isSome then
      .cont ⟨s.label, s.regs, s.inOff, s.catOff + 1⟩ .stay false .right
    else if target < s.catOff then
      .cont ⟨s.label, s.regs, s.inOff, s.catOff - 1⟩ .stay false .left
    else
      let next := match x.catSym with
        | some true => onT
        | some false => onF
        | none => onN
      .cont ⟨next, s.regs, s.inOff, s.catOff⟩ .stay false .stay
  | .catFlip addr next =>
    let target := addr.eval s.regs
    if s.catOff < target && x.catSym.isSome then
      .cont ⟨s.label, s.regs, s.inOff, s.catOff + 1⟩ .stay false .right
    else if target < s.catOff then
      .cont ⟨s.label, s.regs, s.inOff, s.catOff - 1⟩ .stay false .left
    else
      .cont ⟨next, s.regs, s.inOff, s.catOff⟩ .stay (decide (s.catOff = target)) .stay
  | .halt accept => .halt accept

/-- Compile a `CatalyticCounterProgram` into a `CatalyticStepMachine`. -/
@[expose] def CatalyticCounterProgram.toStepMachine (P : CatalyticCounterProgram) :
    CatalyticStepMachine CatSimState where
  init := ⟨0, List.replicate P.registers 0, 0, 0⟩
  step x := (P.instr x.state.label).simStep x

private theorem catSimState_fields_inSpace :
    ComputableInSpaceWithOutput (fun x : StepInput CatSimState => x.state.label)
      (encStepInput encCatSimState) encNat (fun x => (encStepInput encCatSimState x).length) ∧
    ComputableInSpaceWithOutput (fun x : StepInput CatSimState => x.state.regs)
      (encStepInput encCatSimState) (encList encNat)
      (fun x => (encStepInput encCatSimState x).length) ∧
    ComputableInSpaceWithOutput (fun x : StepInput CatSimState => x.state.inOff)
      (encStepInput encCatSimState) encNat (fun x => (encStepInput encCatSimState x).length) ∧
    ComputableInSpaceWithOutput (fun x : StepInput CatSimState => x.state.catOff)
      (encStepInput encCatSimState) encNat (fun x => (encStepInput encCatSimState x).length) := by
  have hf : ComputableInSpaceWithOutput
      (fun x : StepInput CatSimState =>
        ((x.state.label, x.state.regs), (x.state.inOff, x.state.catOff)))
      (encStepInput encCatSimState)
      (encProd (encProd encNat (encList encNat)) (encProd encNat encNat))
      (fun x => (encStepInput encCatSimState x).length) :=
    (computableInSpace_stepInput_state encCatSimState).of_enc_eq fun _ => rfl
  exact ⟨hf.fst'.fst', hf.fst'.snd', hf.snd'.fst', hf.snd'.snd'⟩

@[local fun_prop]
private theorem mkCatSimState_inSpace {lbl inO catO : StepInput CatSimState → ℕ}
    {rg : StepInput CatSimState → List ℕ}
    (hl : ComputableInSpaceWithOutput lbl (encStepInput encCatSimState) encNat
      fun x => (encStepInput encCatSimState x).length)
    (hr : ComputableInSpaceWithOutput rg (encStepInput encCatSimState) (encList encNat)
      fun x => (encStepInput encCatSimState x).length)
    (hi : ComputableInSpaceWithOutput inO (encStepInput encCatSimState) encNat
      fun x => (encStepInput encCatSimState x).length)
    (hc : ComputableInSpaceWithOutput catO (encStepInput encCatSimState) encNat
      fun x => (encStepInput encCatSimState x).length) :
    ComputableInSpaceWithOutput (fun x => (⟨lbl x, rg x, inO x, catO x⟩ : CatSimState))
      (encStepInput encCatSimState) encCatSimState
      fun x => (encStepInput encCatSimState x).length :=
  (by space : ComputableInSpaceWithOutput
    (fun x => ((lbl x, rg x), (inO x, catO x))) (encStepInput encCatSimState)
    (encProd (encProd encNat (encList encNat)) (encProd encNat encNat))
    fun x => (encStepInput encCatSimState x).length).of_enc_eq fun _ => rfl

attribute [local fun_prop] computableInSpace_stepAction_cont_const computableInSpace_stepAction_halt
  computableInSpace_stepInput_inSym computableInSpace_stepInput_catSym

private theorem catInstr_simStep_inSpace (ins : CatInstr) :
    ComputableInSpaceWithOutput ins.simStep (encStepInput encCatSimState)
      (encStepAction encCatSimState)
      fun x => (encStepInput encCatSimState x).length := by
  obtain ⟨hl, hr, hi, hc⟩ := catSimState_fields_inSpace
  have evalE (e : CounterProgram.Expr) :=
    ComputableInSpaceWithOutput.budget_comp_lin (CounterProgram.Expr.eval_inSpace e) (.refl _) hr
  have matchOpt {symFn : StepInput CatSimState → Option Bool}
      (hsym : ComputableInSpaceWithOutput symFn (encStepInput encCatSimState) (encOption encBool)
        fun x => (encStepInput encCatSimState x).length) (onT onF onN : ℕ) :
      ComputableInSpaceWithOutput
        (fun x => match symFn x with | some true => onT | some false => onF | none => onN)
        (encStepInput encCatSimState) encNat fun x => (encStepInput encCatSimState x).length :=
    (by space : ComputableInSpaceWithOutput (fun x =>
      if (symFn x).isSome then if (symFn x).getD false then onT else onF else onN) _ _ _).of_enc_eq
      fun x => by rcases symFn x with _ | (_ | _) <;> rfl
  cases ins with
  | assign _ rhs _ =>
    have := evalE rhs
    space [CatInstr.simStep]
  | lt a b _ _ =>
    have := evalE a
    have := evalE b
    space [CatInstr.simStep]
  | inRead addr onT onF onN =>
    have := evalE addr
    have := matchOpt (computableInSpace_stepInput_inSym encCatSimState) onT onF onN
    space [CatInstr.simStep]
  | catRead addr onT onF onN =>
    have := evalE addr
    have := matchOpt (computableInSpace_stepInput_catSym encCatSimState) onT onF onN
    space [CatInstr.simStep]
  | catFlip addr next =>
    have := evalE addr
    have := computableInSpace_stepAction_cont encCatSimState
      (f := fun x : StepInput CatSimState => ⟨next, x.state.regs, x.state.inOff, x.state.catOff⟩)
      (idir := fun _ => .stay) (cdir := fun _ => .stay)
      (flip := fun x => decide (x.state.catOff = addr.eval x.state.regs))
      (by space) (by space) (by space) (by space) (by space) (by space)
    space [CatInstr.simStep]
  | halt _ => space [CatInstr.simStep]

private theorem toStepMachine_step_inSpace (P : CatalyticCounterProgram) :
    ComputableInSpaceWithOutput P.toStepMachine.step (encStepInput encCatSimState)
      (encStepAction encCatSimState) fun x => (encStepInput encCatSimState x).length :=
  ComputableInSpaceWithOutput.dispatch P.code (.halt false) (fun ins x => ins.simStep x)
    (fun ins _ => catInstr_simStep_inSpace ins) catSimState_fields_inSpace.1

private theorem inputSymAt_succ {w : List Bool} {i : ℕ} (hi : i ≤ w.length) :
    inputSymAt w ⟨i + 1, by omega⟩ = w[i]? := by
  dsimp only [inputSymAt]
  split_ifs with hcond
  · exact (List.getElem?_eq_getElem (by omega)).symm
  · exact (List.getElem?_eq_none (by omega)).symm

private theorem moveInputPos_right_succ {w : List Bool} {i : ℕ} (hi : i < w.length) :
    moveInputPos (n := w.length) ⟨i + 1, by omega⟩ (1 : SignType) = ⟨i + 2, by omega⟩ :=
  Fin.ext (by simp only [moveInputPos, SignType.coe_one,
    show (((i + 1 : ℕ) : ℤ) + 1).toNat = i + 2 by omega, show i + 2 < w.length + 2 by omega,
    ↓reduceDIte])

private theorem moveInputPos_left_succ {w : List Bool} {i : ℕ} (hi : i ≤ w.length) (hpos : 0 < i) :
    moveInputPos (n := w.length) ⟨i + 1, by omega⟩ (-1 : SignType) = ⟨i, by omega⟩ :=
  Fin.ext (by simp only [moveInputPos, SignType.coe_neg_one,
    show (((i + 1 : ℕ) : ℤ) + -1).toNat = i by omega, show i < w.length + 2 by omega,
    ↓reduceDIte])

private theorem length_encCatSimState_le (s : CatSimState) {B lblB lenR inB catB : ℕ}
    (hl : s.label ≤ lblB) (hrlen : s.regs.length = lenR) (hr : ∀ x ∈ s.regs, x ≤ B)
    (hi : s.inOff ≤ inB) (hc : s.catOff ≤ catB) :
    (encCatSimState s).length ≤
      4 * (Nat.log2 lblB + 1) + 4 * (lenR * (2 * (Nat.log2 B + 1) + 2) + 1) +
        2 * (Nat.log2 inB + 1) + (Nat.log2 catB + 1) + 12 := by
  have hlist (l : List ℕ) (hmem : ∀ x ∈ l, x ≤ B) :
      (encList encNat l).length ≤ l.length * (2 * (Nat.log2 B + 1) + 2) + 1 := by
    induction l with
    | nil => simp [encList_nil]
    | cons a l ih =>
      have := length_encNat_le_log2 (hmem a List.mem_cons_self)
      have := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
      simp only [encList_cons, List.length_append, List.length_cons, length_delimit]
      nlinarith
  have : (encCatSimState s).length =
      2 * (2 * (encNat s.label).length + 1 + (encList encNat s.regs).length) + 1 +
        (2 * (encNat s.inOff).length + 1 + (encNat s.catOff).length) := by
    change (encProd (encProd encNat (encList encNat)) (encProd encNat encNat)
      ((s.label, s.regs), (s.inOff, s.catOff))).length = _
    simp only [length_encProd]
  linarith [hrlen ▸ hlist s.regs hr, length_encNat_le_log2 hl, length_encNat_le_log2 hi,
    length_encNat_le_log2 hc]

/-- Generic 1D head-walk lemma: iterating `f` from index `i` toward `goal ≤ bound` reaches `goal`
in `|i - goal|` steps while keeping every intermediate index within `[0, bound]`. -/
theorem iterate_walk_to_goal {α : Type*} (f : α → α) {bound goal : ℕ} (hgoal : goal ≤ bound)
    (cfg : (i : ℕ) → i ≤ bound → α)
    (hright : ∀ i (hi : i ≤ bound) (hlt : i < goal), f (cfg i hi) = cfg (i + 1) (by omega))
    (hleft : ∀ i (hi : i ≤ bound) (hgt : goal < i), f (cfg i hi) = cfg (i - 1) (by omega)) :
    ∀ (d i : ℕ) (hi : i ≤ bound), (if i ≤ goal then goal - i else i - goal) = d →
      f^[d] (cfg i hi) = cfg goal hgoal ∧
      ∀ r ≤ d, ∃ (i' : ℕ) (hi' : i' ≤ bound), f^[r] (cfg i hi) = cfg i' hi'
  | 0, i, hi, hd => by
    obtain rfl : i = goal := by split_ifs at hd <;> omega
    exact ⟨rfl, fun r hr => ⟨i, hi, Nat.eq_zero_of_le_zero hr ▸ rfl⟩⟩
  | d + 1, i, hi, hd => by
    let j := if i < goal then i + 1 else i - 1
    have hj : j ≤ bound := by
      dsimp only [j]
      split_ifs <;> omega
    have hst : f (cfg i hi) = cfg j hj := by
      dsimp only [j]
      split_ifs with hlt
      · exact hright i hi hlt
      · exact hleft i hi (by split_ifs at hd <;> omega)
    obtain ⟨hend, hpre⟩ := iterate_walk_to_goal f hgoal cfg hright hleft d j hj (by
      dsimp only [j]
      split_ifs at hd ⊢ <;> omega)
    refine ⟨by rw [Function.iterate_succ_apply, hst, hend], fun r hr => ?_⟩
    rcases r with _ | r
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨i', hi', hri'⟩ := hpre r (by omega)
      exact ⟨i', hi', by rw [Function.iterate_succ_apply, hst, hri']⟩

/-- Running abstract configuration of `P.toStepMachine` representing `(c, inOff, catOff)`. -/
private def catSimCfg (w : List Bool) (c : CatCounterCfg) (i j : ℕ) (hi : i ≤ w.length) :
    CatalyticStepCfg CatSimState w :=
  ⟨some ⟨c.label, c.regs, i, j⟩, none, ⟨i + 1, by omega⟩, catalyticTape c.cat, (j : ℤ)⟩

/-- Shared catalytic-head walking action for `catRead` and `catFlip`. -/
private def catWalkAction (target : ℕ) (atGoal : StepInput CatSimState → StepAction CatSimState)
    (x : StepInput CatSimState) : StepAction CatSimState :=
  let s := x.state
  if s.catOff < target && x.catSym.isSome then
    .cont ⟨s.label, s.regs, s.inOff, s.catOff + 1⟩ .stay false .right
  else if target < s.catOff then
    .cont ⟨s.label, s.regs, s.inOff, s.catOff - 1⟩ .stay false .left
  else atGoal x

private theorem sim_walk_step (P : CatalyticCounterProgram) (w : List Bool) (c : CatCounterCfg)
    {bound goal idx₀ : ℕ} (hgoal : goal ≤ bound) (h₀ : idx₀ ≤ bound)
    (cfgAt : (k : ℕ) → k ≤ bound → CatalyticStepCfg CatSimState w)
    (hwit : ∀ k (hk : k ≤ bound),
      ∃ (i' j' : ℕ) (hi' : i' ≤ w.length),
        j' ≤ c.cat.length ∧ cfgAt k hk = catSimCfg w c i' j' hi')
    (hright : ∀ k (hk : k ≤ bound) (_ : k < goal),
      P.toStepMachine.macroStep w (cfgAt k hk) = cfgAt (k + 1) (by omega))
    (hleft : ∀ k (hk : k ≤ bound) (_ : goal < k),
      P.toStepMachine.macroStep w (cfgAt k hk) = cfgAt (k - 1) (by omega))
    (inOff' catOff' : ℕ) (hi' : inOff' ≤ w.length) (hc' : catOff' ≤ (P.exec w c).cat.length)
    (hfin : P.toStepMachine.macroStep w (cfgAt goal hgoal) =
      catSimCfg w (P.exec w c) inOff' catOff' hi') :
    ∃ (t i' j' : ℕ) (hri' : i' ≤ w.length),
      0 < t ∧ j' ≤ (P.exec w c).cat.length ∧
      (P.toStepMachine.macroStep w)^[t] (cfgAt idx₀ h₀) = catSimCfg w (P.exec w c) i' j' hri' ∧
      ∀ r < t, ∃ (i'' j'' : ℕ) (hri'' : i'' ≤ w.length), j'' ≤ c.cat.length ∧
        (P.toStepMachine.macroStep w)^[r] (cfgAt idx₀ h₀) = catSimCfg w c i'' j'' hri'' := by
  obtain ⟨hw_end, hw_pre⟩ := iterate_walk_to_goal (P.toStepMachine.macroStep w) hgoal cfgAt
    hright hleft _ idx₀ h₀ rfl
  refine ⟨_ + 1, inOff', catOff', hi', Nat.succ_pos _, hc',
    by rw [Function.iterate_succ_apply', hw_end, hfin], fun r hr => ?_⟩
  obtain ⟨k, hk, hrk⟩ := hw_pre r (Nat.le_of_lt_succ hr)
  obtain ⟨i'', j'', hi'', hj'', hcfg⟩ := hwit k hk
  exact ⟨i'', j'', hi'', hj'', hrk.trans hcfg⟩

private theorem sim_catWalk (P : CatalyticCounterProgram) (w : List Bool) (c : CatCounterCfg)
    {inOff catOff : ℕ} (hin : inOff ≤ w.length) (hcat : catOff ≤ c.cat.length)
    (addr : CounterProgram.Expr) (atGoal : StepInput CatSimState → StepAction CatSimState)
    (hsim : ∀ x, (P.instr c.label).simStep x = catWalkAction (addr.eval x.state.regs) atGoal x)
    (hc' : min (addr.eval c.regs) c.cat.length ≤ (P.exec w c).cat.length)
    (hfin : P.toStepMachine.macroStep w
        (catSimCfg w c inOff (min (addr.eval c.regs) c.cat.length) hin) =
      catSimCfg w (P.exec w c) inOff (min (addr.eval c.regs) c.cat.length) hin) :
    ∃ (t i' j' : ℕ) (hri' : i' ≤ w.length),
      0 < t ∧ j' ≤ (P.exec w c).cat.length ∧
      (P.toStepMachine.macroStep w)^[t] (catSimCfg w c inOff catOff hin) =
        catSimCfg w (P.exec w c) i' j' hri' ∧
      ∀ r < t, ∃ (i'' j'' : ℕ) (hri'' : i'' ≤ w.length), j'' ≤ c.cat.length ∧
        (P.toStepMachine.macroStep w)^[r] (catSimCfg w c inOff catOff hin) =
          catSimCfg w c i'' j'' hri'' :=
  sim_walk_step P w c (Nat.min_le_right _ _) hcat (fun j _ => catSimCfg w c inOff j hin)
    (fun j hj => ⟨inOff, j, hin, hj, rfl⟩)
    (fun j _ hlt => by
      simp [CatalyticStepMachine.macroStep, CatalyticCounterProgram.toStepMachine, catSimCfg,
        hsim, catWalkAction, catalyticTape,
        List.getElem?_eq_getElem (show j < c.cat.length by omega),
        show j < addr.eval c.regs by omega, StepDir.toSign, StepDir.toInt])
    (fun j _ hgt => by
      simp [CatalyticStepMachine.macroStep, CatalyticCounterProgram.toStepMachine, catSimCfg,
        hsim, catWalkAction, show ¬(j < addr.eval c.regs) by omega,
        show addr.eval c.regs < j by omega, StepDir.toSign, StepDir.toInt,
        show (j : ℤ) + (-1 : ℤ) = ((j - 1 : ℕ) : ℤ) by omega])
    inOff (min (addr.eval c.regs) c.cat.length) hin hc' hfin

/-- Simulate one high-level `P.exec` step by a sequence of macro-steps of `P.toStepMachine`,
keeping `inOff ≤ w.length`, `catOff ≤ cat.length`, and preserving `regs` and `label` during any
head walk. -/
private theorem sim_one_catInstr (P : CatalyticCounterProgram) (w : List Bool)
    (c : CatCounterCfg) (inOff catOff : ℕ) (hin : inOff ≤ w.length) (hcat : catOff ≤ c.cat.length)
    (hnotHalt : ∀ b, P.instr c.label ≠ .halt b) :
    ∃ (t inOff' catOff' : ℕ) (hi' : inOff' ≤ w.length),
      0 < t ∧ catOff' ≤ (P.exec w c).cat.length ∧
      (P.toStepMachine.macroStep w)^[t] (catSimCfg w c inOff catOff hin) =
        catSimCfg w (P.exec w c) inOff' catOff' hi' ∧
      ∀ r < t, ∃ (i' j' : ℕ) (hri' : i' ≤ w.length), j' ≤ c.cat.length ∧
        (P.toStepMachine.macroStep w)^[r] (catSimCfg w c inOff catOff hin) =
          catSimCfg w c i' j' hri' := by
  cases hins : P.instr c.label with
  | assign _ _ _ | lt _ _ _ _ =>
    exact ⟨1, inOff, catOff, hin, Nat.one_pos, by simp [CatalyticCounterProgram.exec, hins, hcat],
      by simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep, StepDir.toSign,
        StepDir.toInt], fun r hr => ⟨inOff, catOff, hin, hcat, Nat.lt_one_iff.mp hr ▸ rfl⟩⟩
  | inRead addr onT onF onN =>
    refine sim_walk_step P w c (Nat.min_le_right (addr.eval c.regs) w.length) hin
      (fun i hi => catSimCfg w c i catOff hi) (fun i hi => ⟨i, catOff, hi, hcat, rfl⟩)
      (fun i hi hlt => by
        have hiw : i < w.length := by omega
        simp [CatalyticStepMachine.macroStep, CatalyticCounterProgram.toStepMachine, catSimCfg,
          hins, CatInstr.simStep, inputSymAt_succ hi, List.getElem?_eq_getElem hiw,
          show i < addr.eval c.regs by omega, StepDir.toSign, StepDir.toInt,
          moveInputPos_right_succ hiw])
      (fun i hi hgt => by
        simp [CatalyticStepMachine.macroStep, CatalyticCounterProgram.toStepMachine, catSimCfg,
          hins, CatInstr.simStep, show ¬(i < addr.eval c.regs) by omega,
          show addr.eval c.regs < i by omega, StepDir.toSign, StepDir.toInt,
          show moveInputPos (n := w.length) ⟨i + 1, by omega⟩ (-1 : SignType) =
            ⟨i - 1 + 1, by omega⟩ by
              simpa [show i - 1 + 1 = i by omega] using moveInputPos_left_succ hi (by omega)])
      (min (addr.eval c.regs) w.length) catOff (Nat.min_le_right _ _)
      (by simp [CatalyticCounterProgram.exec, hins, hcat]) ?_
    rcases lt_or_ge (addr.eval c.regs) w.length with htw | hge
    · simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep,
        Nat.min_eq_left htw.le, inputSymAt_succ htw.le, StepDir.toSign, StepDir.toInt]
    · simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep,
        Nat.min_eq_right hge, inputSymAt_succ le_rfl, not_lt_of_ge hge, StepDir.toSign,
        StepDir.toInt]
  | catRead addr onT onF onN =>
    refine sim_catWalk P w c hin hcat addr _ (congrFun (congrArg CatInstr.simStep hins))
      (by simp [CatalyticCounterProgram.exec, hins]) ?_
    rcases lt_or_ge (addr.eval c.regs) c.cat.length with htc | hge <;>
      simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, CatInstr.simStep, catalyticTape,
        StepDir.toSign, StepDir.toInt, *, not_lt.mpr, le_of_lt]
  | catFlip addr next =>
    refine sim_catWalk P w c hin hcat addr _ (congrFun (congrArg CatInstr.simStep hins))
      (by simp [CatalyticCounterProgram.exec, hins]) ?_
    rcases le_or_gt (addr.eval c.regs) c.cat.length with hle | hgt
    · simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep, catalyticTape,
        Nat.min_eq_left hle, catalyticTape_flipBitList, StepDir.toSign, StepDir.toInt]
    · simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep, catalyticTape,
        Nat.min_eq_right hgt.le, not_lt_of_gt hgt, ne_of_lt hgt, flipBitList, StepDir.toSign,
        StepDir.toInt]
  | halt b => exact absurd hins (hnotHalt b)

/-- Running invariant for a `CatalyticCounterProgram`: register values at most `B`, register count
unchanged, label at most `P.code.length`, and current instruction is not `.halt`. -/
@[expose] def CatalyticCounterProgram.Running (P : CatalyticCounterProgram) (B : ℕ)
    (c : CatCounterCfg) : Prop :=
  (∀ x ∈ c.regs, x ≤ B) ∧ c.regs.length = P.registers ∧ c.label ≤ P.code.length ∧
    ∀ b, P.instr c.label ≠ .halt b

/-- Every natural-number polynomial is bounded by `(C + 1) * (n + 1) ^ p.natDegree` for some `C`. -/
theorem exists_natPoly_eval_le_mul_pow (p : Polynomial ℕ) :
    ∃ C : ℕ, ∀ n, p.eval n ≤ (C + 1) * (n + 1) ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Nat.add_mul, one_mul, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ _)
  exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- **Catalytic counter programs with polynomially bounded registers decide languages in `CL`.** -/
theorem CatalyticCounterProgram.mem_CL {α : Type} {enc : α ↪ List Bool}
    (P : CatalyticCounterProgram) {A : Set α} (deg : ℕ) (p : Polynomial ℕ)
    (hreach : ∀ (a : α) (τ : List Bool), τ.length = p.eval (enc a).length →
      ∃ cEnd, P.Reaches (enc a) (P.Running (((enc a).length + 1) ^ deg))
        (P.initCfg τ) cEnd ∧
        (∀ x ∈ cEnd.regs, x ≤ ((enc a).length + 1) ^ deg) ∧
        cEnd.regs.length = P.registers ∧
        cEnd.label ≤ P.code.length ∧
        cEnd.cat = τ ∧
        P.instr cEnd.label = .halt (open scoped Classical in decide (a ∈ A))) :
    A ∈ CL enc := by
  obtain ⟨pCoeff, hp_le⟩ := exists_natPoly_eval_le_mul_pow p
  have hlog_pow (C k n : ℕ) :
      ((C + 1) * (n + 1) ^ k).log2 + 1 ≤ ((C + 1).log2 + k + 2) * (n.log2 + 1) := by
    nlinarith [(Nat.log2_lt (by positivity)).mpr ((pow_add 2 ((C + 1).log2 + 1) _).trans
      (congrArg _ (pow_mul 2 (n.log2 + 1) k)) ▸ Nat.mul_lt_mul_of_lt_of_le
        Nat.lt_log2_self (Nat.pow_le_pow_left Nat.lt_log2_self k) (by positivity))]
  let K := 4 * P.code.length.log2 + 4 * P.registers * (2 * deg + 6) +
    (pCoeff + 1).log2 + p.natDegree + 32
  refine P.toStepMachine.mem_CL (toStepMachine_step_inSpace P) K p fun a τ hlen => ?_
  obtain ⟨cEnd, hr, hEndR, hEndLen, hEndLbl, hEndCat, hEndHalt⟩ := hreach a τ hlen
  let w := enc a
  let StepOk (cfg : CatalyticStepCfg CatSimState w) :=
    (∃ st, cfg.state = some st ∧ cfg.out = none ∧
      (encCatSimState st).length ≤ K * (w.length.log2 + 1)) ∧
    -1 ≤ cfg.catPos ∧ cfg.catPos ≤ p.eval w.length
  have hok (c : CatCounterCfg) {i j} (hi : i ≤ w.length) (hj : j ≤ p.eval w.length)
      (hl : c.label ≤ P.code.length) (hrl : c.regs.length = P.registers)
      (hrg : ∀ x ∈ c.regs, x ≤ (w.length + 1) ^ deg) : StepOk (catSimCfg w c i j hi) :=
    ⟨⟨_, rfl, rfl, by
      dsimp only [K]
      nlinarith [(mul_assoc P.registers _ _).symm ▸ Nat.mul_le_mul_left P.registers
        (show 2 * (((w.length + 1) ^ deg).log2 + 1) + 2 ≤ (2 * deg + 6) * (w.length.log2 + 1) by
          nlinarith [show ((w.length + 1) ^ deg).log2 + 1 ≤ (deg + 2) * (w.length.log2 + 1) by
            simpa using hlog_pow 0 deg w.length]),
        length_encCatSimState_le ⟨c.label, c.regs, i, j⟩ hl hrl hrg hi (hj.trans (hp_le _)),
        hlog_pow pCoeff p.natDegree w.length]⟩,
      by simp [catSimCfg], Int.ofNat_le.mpr hj⟩
  have hchain {c₁ c₂ i₁ j₁} (hrc : P.Reaches w (P.Running ((w.length + 1) ^ deg)) c₁ c₂) :
      ∀ (hi₁ : i₁ ≤ w.length), j₁ ≤ c₁.cat.length → c₁.cat.length = p.eval w.length →
        ∃ (t i₂ j₂ : ℕ) (hi₂ : i₂ ≤ w.length), j₂ ≤ c₂.cat.length ∧
          (P.toStepMachine.macroStep w)^[t] (catSimCfg w c₁ i₁ j₁ hi₁) = catSimCfg w c₂ i₂ j₂ hi₂ ∧
          ∀ r < t, StepOk ((P.toStepMachine.macroStep w)^[r] (catSimCfg w c₁ i₁ j₁ hi₁)) := by
    induction hrc generalizing i₁ j₁ with
    | refl _ => exact fun hi₁ hj₁ _ => ⟨0, _, _, hi₁, hj₁, rfl, fun _ h => by omega⟩
    | @step c _ hI _ ih =>
      intro hi₁ hj₁ hlen₁
      obtain ⟨t1, iM, jM, hiM, _, hjM, h1e, h1p⟩ := sim_one_catInstr P w c i₁ j₁ hi₁ hj₁ hI.2.2.2
      obtain ⟨t2, i₂, j₂, hi₂, hj₂, h2e, h2p⟩ := ih hiM hjM
        (by cases h : P.instr c.label <;> simp [CatalyticCounterProgram.exec, h, hlen₁])
      exact ⟨t1 + t2, i₂, j₂, hi₂, hj₂,
        by rw [Nat.add_comm, Function.iterate_add_apply, h1e, h2e], fun r hr =>
        (lt_or_ge r t1).elim (fun hlt => let ⟨_, _, hi', hj', heq⟩ := h1p r hlt
          heq ▸ hok c hi' (hlen₁ ▸ hj') hI.2.2.1 hI.2.1 hI.1)
          (fun hge => Nat.sub_add_cancel hge ▸ Function.iterate_add_apply _ (r - t1) t1 _ ▸
            h1e ▸ h2p _ (by omega))⟩
  obtain ⟨tRun, iE, jE, hiE, hjE, hrunE, hrunP⟩ := hchain hr (Nat.zero_le _) (Nat.zero_le _) hlen
  have hpre_all (t) (ht : t < tRun + 1) := (lt_or_eq_of_le (Nat.lt_succ_iff.mp ht)).elim (hrunP t)
    fun h => h ▸ hrunE ▸ hok cEnd hiE (hlen ▸ hEndCat ▸ hjE) hEndLbl hEndLen hEndR
  have hfinal : (P.toStepMachine.macroStep (enc a))^[tRun + 1] (P.toStepMachine.initCfg (enc a) τ) =
      ⟨none, some (open scoped Classical in decide (a ∈ A)),
        ⟨iE + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hiE)⟩, catalyticTape τ, jE⟩ :=
    (Function.iterate_succ_apply' _ _ _).trans ((congrArg (P.toStepMachine.macroStep (enc a))
      hrunE).trans (by simp [CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hEndHalt, CatInstr.simStep, hEndCat]))
  exact ⟨tRun + 1, fun t ht => (hpre_all t ht).1, fun t ht => (lt_or_eq_of_le ht).elim
    (fun h => (hpre_all t h).2) fun h =>
      by simpa [h, hfinal] using Int.ofNat_le.mpr (hlen ▸ hEndCat ▸ hjE),
    by simp [hfinal], by simp [hfinal], by simp [hfinal]⟩

/-! #### Generic `CatalyticCounterProgram` reachability combinators -/

private theorem CatalyticCounterProgram.lt_code_length_of_instr_ne_halt
    {P : CatalyticCounterProgram} {lbl : ℕ} (h : P.instr lbl ≠ .halt false) :
    lbl < P.code.length := by
  exact Classical.byContradiction fun hge => h (by simp [CatalyticCounterProgram.instr,
    List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)])

private theorem CatalyticCounterProgram.Reaches.step_ne_halt {P : CatalyticCounterProgram}
    {w : List Bool} {B : ℕ} (lbl : ℕ) {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hne : ∀ b, P.instr lbl ≠ .halt b) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩ (P.exec w ⟨lbl, regs, cat⟩) :=
  .step ⟨hB, hlen, (P.lt_code_length_of_instr_ne_halt (hne false)).le, hne⟩ (.refl _)

/-- Single `.assign` step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.assign {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl dst next : ℕ} {rhs : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .assign dst rhs next) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩ ⟨next, regs.set dst (rhs.eval regs), cat⟩ := by
  have h := Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])
  simpa [CatalyticCounterProgram.exec, hi] using h

/-- Single `.assign` step with evaluated value `v ≤ B`, bundling the updated register-file bounds,
length, and frame equations. -/
theorem CatalyticCounterProgram.Reaches.assign_bound {P : CatalyticCounterProgram}
    {w : List Bool} {B lbl dst next v : ℕ} {rhs : CounterProgram.Expr}
    {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .assign dst rhs next) (he : rhs.eval regs = v) (hv : v ≤ B) :
    let regs' := regs.set dst v
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩ ⟨next, regs', cat⟩ ∧
    (∀ x ∈ regs', x ≤ B) ∧ regs'.length = P.registers ∧
    (∀ i, i ≠ dst → regs'.getD i 0 = regs.getD i 0) ∧
    (dst < P.registers → regs'.getD dst 0 = v) :=
  ⟨by simpa only [he] using Reaches.assign hB hlen hi, List.forall_mem_set_of_forall_mem hB hv,
    by simp [hlen], fun _ hne => getD_set_ne hne.symm, fun _ => getD_set_self (by omega)⟩

/-- Two consecutive `.assign` steps with evaluated values `v₁, v₂ ≤ B`, bundling the updated
register-file bounds, length, and frame equations. -/
theorem CatalyticCounterProgram.Reaches.assign_pair {P : CatalyticCounterProgram}
    {w : List Bool} {B l₁ l₂ l₃ r₁ r₂ v₁ v₂ : ℕ} {e₁ e₂ : CounterProgram.Expr}
    {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi₁ : P.instr l₁ = .assign r₁ e₁ l₂) (hi₂ : P.instr l₂ = .assign r₂ e₂ l₃)
    (he₁ : e₁.eval regs = v₁) (hv₁ : v₁ ≤ B)
    (he₂ : e₂.eval (regs.set r₁ v₁) = v₂) (hv₂ : v₂ ≤ B) :
    let regs' := (regs.set r₁ v₁).set r₂ v₂
    P.Reaches w (P.Running B) ⟨l₁, regs, cat⟩ ⟨l₃, regs', cat⟩ ∧
    (∀ x ∈ regs', x ≤ B) ∧ regs'.length = P.registers ∧
    (∀ i, i ≠ r₁ → i ≠ r₂ → regs'.getD i 0 = regs.getD i 0) ∧
    (r₁ ≠ r₂ → r₁ < P.registers → regs'.getD r₁ 0 = v₁) ∧
    (r₂ < P.registers → regs'.getD r₂ 0 = v₂) := by
  obtain ⟨s1, B1, l1, n1, e1⟩ := Reaches.assign_bound (w := w) (cat := cat) hB hlen hi₁ he₁ hv₁
  obtain ⟨s2, B2, l2, n2, e2⟩ := Reaches.assign_bound (w := w) (cat := cat) B1 l1 hi₂ he₂ hv₂
  exact ⟨s1.trans s2, B2, l2, fun i h1 h2 => (n2 i h2).trans (n1 i h1),
    fun h12 hr1 => (n2 r₁ h12).trans (e1 hr1), e2⟩

/-- Single `.lt` comparison branch step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.lt {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl onT onF : ℕ} {a b : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .lt a b onT onF) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨if a.eval regs < b.eval regs then onT else onF, regs, cat⟩ := by
  simpa [CatalyticCounterProgram.exec, hi] using
    Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])

/-- Single `.inRead` input-bit branch step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.inRead {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl onT onF onN : ℕ} {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .inRead addr onT onF onN) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨match w[addr.eval regs]? with | some true => onT | some false => onF | none => onN,
        regs, cat⟩ := by
  simpa only [CatalyticCounterProgram.exec, hi] using
    Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])

/-- Single `.catRead` catalytic-bit branch step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.catRead {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl onT onF onN : ℕ} {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .catRead addr onT onF onN) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨match cat[addr.eval regs]? with | some true => onT | some false => onF | none => onN,
        regs, cat⟩ := by
  simpa only [CatalyticCounterProgram.exec, hi] using
    Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])

/-- Single `.catFlip` catalytic-bit flip step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.catFlip {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl next : ℕ} {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .catFlip addr next) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨next, regs, flipBitList cat (addr.eval regs)⟩ := by
  simpa [CatalyticCounterProgram.exec, hi] using
    Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])

/-- Indexed counting loop starting at `lInit` (`idxReg := 0`), iterating `idxReg = 0, …, bound - 1`
while maintaining a step-indexed invariant `Inv : ℕ → List ℕ → List Bool → Prop`. -/
theorem CatalyticCounterProgram.Reaches.forLoop_init {P : CatalyticCounterProgram}
    {w : List Bool} {B lInit lHead lBody lInc lExit idxReg bound : ℕ}
    {boundE : CounterProgram.Expr}
    (hInit : P.instr lInit = .assign idxReg (.const 0) lHead)
    (hHead : P.instr lHead = .lt (.reg idxReg) boundE lBody lExit)
    (hInc : P.instr lInc = .assign idxReg (.add (.reg idxReg) (.const 1)) lHead)
    (hidx : idxReg < P.registers) (hboundB : bound ≤ B)
    (Inv : ℕ → List ℕ → List Bool → Prop)
    (hInv_set : ∀ k ≤ bound, ∀ rg ct, Inv k rg ct → Inv k (rg.set idxReg k) ct)
    (hBound : ∀ k ≤ bound, ∀ rg ct, Inv k rg ct → boundE.eval rg = bound)
    (hbody : ∀ k < bound, ∀ rg ct,
      (∀ x ∈ rg, x ≤ B) → rg.length = P.registers → rg.getD idxReg 0 = k → Inv k rg ct →
      ∃ rg1 ct1,
        P.Reaches w (P.Running B) ⟨lBody, rg, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers ∧
        rg1.getD idxReg 0 = k ∧ Inv (k + 1) rg1 ct1)
    (rg : List ℕ) (ct : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = P.registers) (hI : Inv 0 rg ct) :
    ∃ rg' ct',
      P.Reaches w (P.Running B) ⟨lInit, rg, ct⟩ ⟨lExit, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧ Inv bound rg' ct' := by
  have hloop (rem : ℕ) : ∀ k rg0 ct0, k + rem = bound → (∀ x ∈ rg0, x ≤ B) →
      rg0.length = P.registers → rg0.getD idxReg 0 = k → Inv k rg0 ct0 →
      ∃ rg' ct', P.Reaches w (P.Running B) ⟨lHead, rg0, ct0⟩ ⟨lExit, rg', ct'⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧ Inv bound rg' ct' := by
    induction rem with
    | zero =>
      rintro k rg0 ct0 rfl hB0 hlen0 hix0 hI0
      exact ⟨rg0, ct0,
        by simpa only [Nat.add_zero, CounterProgram.Expr.eval_reg, hix0,
            hBound _ le_rfl rg0 ct0 hI0, lt_irrefl, ↓reduceIte] using
          Reaches.lt (w := w) (cat := ct0) hB0 hlen0 hHead, hB0, hlen0, hI0⟩
    | succ rem ih =>
      intro k rg0 ct0 hk hB0 hlen0 hix0 hI0
      have hlt : k < bound := by omega
      have hsH : P.Reaches w (P.Running B) ⟨lHead, rg0, ct0⟩ ⟨lBody, rg0, ct0⟩ := by
        simpa only [CounterProgram.Expr.eval_reg, hix0, hBound k hlt.le rg0 ct0 hI0, hlt,
          ↓reduceIte] using Reaches.lt (w := w) (cat := ct0) hB0 hlen0 hHead
      obtain ⟨rg1, ct1, hrunB, hB1, hlen1, hix1, hI1⟩ := hbody k hlt rg0 ct0 hB0 hlen0 hix0 hI0
      obtain ⟨hsI, hB2, hlen2, _, hself2⟩ := Reaches.assign_bound (w := w) (cat := ct1) (v := k + 1)
        hB1 hlen1 hInc (congrArg (· + 1) hix1) (by omega)
      obtain ⟨rg', ct', htail, hB', hlen', hI'⟩ := ih (k + 1) (rg1.set idxReg (k + 1)) ct1
        (by omega) hB2 hlen2 (hself2 hidx) (hInv_set (k + 1) (by omega) rg1 ct1 hI1)
      exact ⟨rg', ct', ((hsH.trans hrunB).trans hsI).trans htail, hB', hlen', hI'⟩
  obtain ⟨hs0, hB0, hlen0, _, hself0⟩ := Reaches.assign_bound (w := w) (cat := ct) (v := 0)
    hB hlen hInit rfl (Nat.zero_le _)
  exact (hloop bound 0 (rg.set idxReg 0) ct (Nat.zero_add _) hB0 hlen0 (hself0 hidx)
    (hInv_set 0 (Nat.zero_le _) rg ct hI)).imp fun _ => Exists.imp fun _ h => ⟨hs0.trans h.1, h.2⟩

/-- Fail-fast indexed counting loop starting at `lHead` from `k ≤ bound`, carrying a step-indexed
register invariant `Inv : ℕ → List ℕ → Prop` and checking `StepProp j` for each `k ≤ j < bound`
without modifying `cat`. Exits to `lExit` with `∀ j, k ≤ j → j < bound → StepProp j` and
`Inv bound rg'`, or early-exits to `lRej` refuting it. -/
theorem CatalyticCounterProgram.Reaches.forLoop_or_rej {P : CatalyticCounterProgram}
    {w : List Bool} {B lHead lBody lInc lExit lRej idxReg bound k : ℕ}
    {lhsE rhsE : CounterProgram.Expr}
    (hHead : P.instr lHead = .lt lhsE rhsE lBody lExit)
    (hInc : P.instr lInc = .assign idxReg (.add (.reg idxReg) (.const 1)) lHead)
    (hidx : idxReg < P.registers) (hboundB : bound ≤ B) (hk : k ≤ bound)
    (Inv : ℕ → List ℕ → Prop)
    (hInv_set : ∀ j, k < j → j ≤ bound → ∀ rg, Inv j rg → Inv j (rg.set idxReg j))
    (hCond : ∀ j, k ≤ j → j ≤ bound → ∀ rg, rg.getD idxReg 0 = j → Inv j rg →
      (lhsE.eval rg < rhsE.eval rg ↔ j < bound))
    (StepProp : ℕ → Prop) (cat : List Bool)
    (hbody : ∀ j, k ≤ j → j < bound → ∀ rg,
      (∀ x ∈ rg, x ≤ B) → rg.length = P.registers → rg.getD idxReg 0 = j → Inv j rg →
      (StepProp j ∧ ∃ rg1,
          P.Reaches w (P.Running B) ⟨lBody, rg, cat⟩ ⟨lInc, rg1, cat⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers ∧
          rg1.getD idxReg 0 = j ∧ Inv (j + 1) rg1) ∨
      (¬ StepProp j ∧ ∃ rg1,
          P.Reaches w (P.Running B) ⟨lBody, rg, cat⟩ ⟨lRej, rg1, cat⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers))
    (rg : List ℕ) (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = P.registers)
    (hix : rg.getD idxReg 0 = k) (hI : Inv k rg) :
    ((∀ j, k ≤ j → j < bound → StepProp j) ∧ ∃ rg',
        P.Reaches w (P.Running B) ⟨lHead, rg, cat⟩ ⟨lExit, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧ Inv bound rg') ∨
    ((¬ ∀ j, k ≤ j → j < bound → StepProp j) ∧ ∃ rg',
        P.Reaches w (P.Running B) ⟨lHead, rg, cat⟩ ⟨lRej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers) := by
  generalize hrem : bound - k = rem
  induction rem generalizing k rg with
  | zero =>
    obtain rfl : k = bound := by omega
    exact Or.inl ⟨fun _ h1 h2 => by omega, rg,
      by simpa [(hCond k le_rfl le_rfl rg hix hI).not.mpr (by omega)] using
        Reaches.lt (w := w) (cat := cat) hB hlen hHead, hB, hlen, hI⟩
  | succ rem ih =>
    have hlt : k < bound := by omega
    have hsH : P.Reaches w (P.Running B) ⟨lHead, rg, cat⟩ ⟨lBody, rg, cat⟩ := by
      simpa [(hCond k le_rfl hlt.le rg hix hI).mpr hlt] using
        Reaches.lt (w := w) (cat := cat) hB hlen hHead
    rcases hbody k le_rfl hlt rg hB hlen hix hI with
      ⟨hPk, rg1, hrunB, hB1, hlen1, hix1, hI1⟩ | ⟨hnPk, rg1, hrunB, hB1, hlen1⟩
    · obtain ⟨hsI, hB2, hlen2, _, hself2⟩ := Reaches.assign_bound (w := w) (cat := cat)
        (v := k + 1) hB1 hlen1 hInc (congrArg (· + 1) hix1) (by omega)
      exact (ih (k := k + 1) (by omega) (fun j hj => hInv_set j (Nat.lt_of_succ_lt hj))
        (fun j hj => hCond j (Nat.le_of_succ_le hj)) (fun j hj => hbody j (Nat.le_of_succ_le hj))
        (rg1.set idxReg (k + 1)) hB2 hlen2 (hself2 hidx)
        (hInv_set (k + 1) (Nat.lt_succ_self k) hlt rg1 hI1) (by omega)).imp
        (fun ⟨hAll, rg', htail, hB', hlen', hI'⟩ =>
          ⟨fun j' h1 h2 => (eq_or_lt_of_le h1).elim (· ▸ hPk) (hAll j' · h2),
            rg', ((hsH.trans hrunB).trans hsI).trans htail, hB', hlen', hI'⟩)
        (fun ⟨hnAll, rg', htail, hB', hlen'⟩ =>
          ⟨fun h => hnAll fun j' h1 => h j' (by omega),
            rg', ((hsH.trans hrunB).trans hsI).trans htail, hB', hlen'⟩)
    · exact Or.inr ⟨fun h => hnPk (h k le_rfl hlt), rg1, hsH.trans hrunB, hB1, hlen1⟩

/-- Fail-fast indexed counting loop with `idxReg := 0` entry at `lInit`. -/
theorem CatalyticCounterProgram.Reaches.forLoop_or_rej_init {P : CatalyticCounterProgram}
    {w : List Bool} {B lInit lHead lBody lInc lExit lRej idxReg bound : ℕ}
    {lhsE rhsE : CounterProgram.Expr}
    (hInit : P.instr lInit = .assign idxReg (.const 0) lHead)
    (hHead : P.instr lHead = .lt lhsE rhsE lBody lExit)
    (hInc : P.instr lInc = .assign idxReg (.add (.reg idxReg) (.const 1)) lHead)
    (hidx : idxReg < P.registers) (hboundB : bound ≤ B)
    (Inv : ℕ → List ℕ → Prop)
    (hInv_set : ∀ j ≤ bound, ∀ rg, Inv j rg → Inv j (rg.set idxReg j))
    (hCond : ∀ j ≤ bound, ∀ rg, rg.getD idxReg 0 = j → Inv j rg →
      (lhsE.eval rg < rhsE.eval rg ↔ j < bound))
    (StepProp : ℕ → Prop) (cat : List Bool)
    (hbody : ∀ j < bound, ∀ rg,
      (∀ x ∈ rg, x ≤ B) → rg.length = P.registers → rg.getD idxReg 0 = j → Inv j rg →
      (StepProp j ∧ ∃ rg1,
          P.Reaches w (P.Running B) ⟨lBody, rg, cat⟩ ⟨lInc, rg1, cat⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers ∧
          rg1.getD idxReg 0 = j ∧ Inv (j + 1) rg1) ∨
      (¬ StepProp j ∧ ∃ rg1,
          P.Reaches w (P.Running B) ⟨lBody, rg, cat⟩ ⟨lRej, rg1, cat⟩ ∧
          (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = P.registers))
    (rg : List ℕ) (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = P.registers) (hI : Inv 0 rg) :
    ((∀ j < bound, StepProp j) ∧ ∃ rg',
        P.Reaches w (P.Running B) ⟨lInit, rg, cat⟩ ⟨lExit, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧ Inv bound rg') ∨
    ((¬ ∀ j < bound, StepProp j) ∧ ∃ rg',
        P.Reaches w (P.Running B) ⟨lInit, rg, cat⟩ ⟨lRej, rg', cat⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers) := by
  obtain ⟨hs0, hB0, hlen0, _, hself0⟩ := Reaches.assign_bound (w := w) (cat := cat) (v := 0)
    hB hlen hInit rfl (Nat.zero_le _)
  exact (Reaches.forLoop_or_rej hHead hInc hidx hboundB (Nat.zero_le bound) Inv
    (fun j _ => hInv_set j) (fun j _ => hCond j) StepProp cat (fun j _ => hbody j)
    (rg.set idxReg 0) hB0 hlen0 (hself0 hidx) (hInv_set 0 (Nat.zero_le _) rg hI)).imp
    (fun ⟨hA, rg', hr, hB', hl, hI'⟩ => ⟨fun j => hA j (Nat.zero_le _), rg', hs0.trans hr, hB',
      hl, hI'⟩)
    (fun ⟨hn, rg', hr, hB', hl⟩ => ⟨fun h => hn fun j _ => h j, rg', hs0.trans hr, hB', hl⟩)

/-- Unary counter loop starting at `lRead` with `rg.getD dstReg 0 = 0`: scans consecutive `true`
bits of `w` from `off` until `false` (exiting to `lNext` with `dstReg := u`) or end-of-input `none`
(exiting to `lRej` with `dstReg := w.length - off`). -/
theorem CatalyticCounterProgram.Reaches.unaryRead {P : CatalyticCounterProgram} {w : List Bool}
    {B lRead lInc lNext lRej dstReg off : ℕ} {addrE : CounterProgram.Expr}
    (hRead : P.instr lRead = .inRead addrE lInc lNext lRej)
    (hInc : P.instr lInc = .assign dstReg (.add (.reg dstReg) (.const 1)) lRead)
    (hdst : dstReg < P.registers) (hLB : w.length - off ≤ B)
    (RegInv : List ℕ → Prop)
    (hRegInv : ∀ rg v, RegInv rg → RegInv (rg.set dstReg v))
    (hAddr : ∀ rg, RegInv rg → addrE.eval rg = off + rg.getD dstReg 0)
    (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = P.registers)
    (h0 : rg.getD dstReg 0 = 0) (hRI : RegInv rg) :
    (∃ u, off + u < w.length ∧ (∀ t < u, w[off + t]? = some true) ∧
        w[off + u]? = some false ∧
        P.Reaches w (P.Running B) ⟨lRead, rg, cat⟩ ⟨lNext, rg.set dstReg u, cat⟩ ∧
        (∀ x ∈ rg.set dstReg u, x ≤ B)) ∨
    ((∀ t, off + t < w.length → w[off + t]? = some true) ∧
      P.Reaches w (P.Running B) ⟨lRead, rg, cat⟩ ⟨lRej, rg.set dstReg (w.length - off), cat⟩ ∧
      (∀ x ∈ rg.set dstReg (w.length - off), x ≤ B)) := by
  have hloop (rem : ℕ) : ∀ j, j + rem = w.length - off → (∀ t < j, w[off + t]? = some true) →
      (∃ u, off + u < w.length ∧ (∀ t < u, w[off + t]? = some true) ∧ w[off + u]? = some false ∧
        P.Reaches w (P.Running B) ⟨lRead, rg.set dstReg j, cat⟩ ⟨lNext, rg.set dstReg u, cat⟩ ∧
        (∀ x ∈ rg.set dstReg u, x ≤ B)) ∨
      ((∀ t, off + t < w.length → w[off + t]? = some true) ∧
        P.Reaches w (P.Running B) ⟨lRead, rg.set dstReg j, cat⟩
          ⟨lRej, rg.set dstReg (w.length - off), cat⟩ ∧
        (∀ x ∈ rg.set dstReg (w.length - off), x ≤ B)) := by
    induction rem with
    | zero =>
      intro j hj hprev
      obtain rfl : j = w.length - off := by omega
      have hBj := List.forall_mem_set_of_forall_mem (i := dstReg) hB hLB
      have hs := Reaches.inRead (w := w) (cat := cat) hBj (by simp [hlen]) hRead
      rw [hAddr _ (hRegInv rg _ hRI), getD_set_self (by omega), List.getElem?_eq_none (by omega)]
        at hs
      exact Or.inr ⟨fun t ht => hprev t (by omega), hs, hBj⟩
    | succ rem ih =>
      intro j hj hprev
      have hlt : off + j < w.length := by omega
      have hBj := List.forall_mem_set_of_forall_mem (i := dstReg) hB (by omega : j ≤ B)
      have hjd : (rg.set dstReg j).getD dstReg 0 = j := getD_set_self (by omega)
      have hs := Reaches.inRead (w := w) (cat := cat) hBj (by simp [hlen]) hRead
      rw [hAddr _ (hRegInv rg j hRI), hjd, List.getElem?_eq_getElem hlt] at hs
      cases hb : w[off + j] with
      | false => exact Or.inl ⟨j, hlt, hprev, by simp [hlt, hb], by simpa only [hb] using hs, hBj⟩
      | true =>
        obtain ⟨hsI, _, _, _, _⟩ := Reaches.assign_bound (w := w) (cat := cat) (v := j + 1)
          hBj (by simp [hlen]) hInc (congrArg (· + 1) hjd) (by omega)
        rw [List.set_set] at hsI
        have hstep := (by simpa only [hb] using hs : P.Reaches w _ _ _).trans hsI
        exact (ih (j + 1) (by omega) fun t ht => (lt_or_eq_of_le (Nat.lt_succ_iff.mp ht)).elim
          (hprev t) fun h => by simp [h, hlt, hb]).imp
          (fun ⟨u, hu, hpt, hpf, hr, hBu⟩ => ⟨u, hu, hpt, hpf, hstep.trans hr, hBu⟩)
          (fun ⟨hall, hr, hBu⟩ => ⟨hall, hstep.trans hr, hBu⟩)
  have hrg0 : rg.set dstReg 0 = rg := list_eq_of_length_and_getD 0 (by simp) fun i _ =>
    (eq_or_ne i dstReg).elim (fun h => h.symm ▸ (getD_set_self (by omega)).trans h0.symm)
      fun hne => getD_set_ne hne.symm
  simpa only [hrg0] using hloop (w.length - off) 0 (Nat.zero_add _) (fun _ h => by omega)

end Cslib.Complexity
