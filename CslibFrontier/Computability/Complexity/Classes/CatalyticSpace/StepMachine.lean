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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OnWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelZeroSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import CslibFrontier.Tactic.Space
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileCond
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileInput
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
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
    (ComputableInOWithOutput.id' (encMid := encStepInput encS))).of_enc_eq
    fun _ => rfl

private theorem stepInput_bit_inSpace {σ : Type} (encS : σ ↪ List Bool) (k : ℕ) :
    ComputableInSpaceWithOutput (fun x : StepInput σ => (encStepInput encS x).getD k false)
      (encStepInput encS) encBool fun x => (encStepInput encS x).length :=
  ComputableInSpaceWithOutput.budget_comp_linear (ComputableInSpaceWithOutput.bitsGetD false)
    (ComputableInSpaceWithOutput.budget_prod (stepInput_bits encS)
      (ComputableInSpaceWithOutput.budget_const k))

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
      (encStepInput encS) (encOption encBool) fun x => (encStepInput encS x).length := by
  have h0 := stepInput_bit_inSpace encS 0
  have h1 := stepInput_bit_inSpace encS 1
  refine
    (ComputableInSpaceWithOutput.budget_ite h0 (ComputableInSpaceWithOutput.budget_optionSome h1)
    (ComputableInSpaceWithOutput.budget_const none)).of_enc_eq fun x => ?_
  rcases x with ⟨s, _ | b, c⟩ <;> simp [encStepInput, headerBits, optBit0, optBit1]

/-- Extract `StepInput.catSym` in linear space. -/
theorem computableInSpace_stepInput_catSym {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun x : StepInput σ => x.catSym)
      (encStepInput encS) (encOption encBool) fun x => (encStepInput encS x).length := by
  have h2 := stepInput_bit_inSpace encS 2
  have h3 := stepInput_bit_inSpace encS 3
  refine
    (ComputableInSpaceWithOutput.budget_ite h2 (ComputableInSpaceWithOutput.budget_optionSome h3)
    (ComputableInSpaceWithOutput.budget_const none)).of_enc_eq fun x => ?_
  rcases x with ⟨s, i, _ | b⟩ <;> simp [encStepInput, headerBits, optBit0, optBit1]

private theorem append_constBits_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (pfx : List Bool) {f : α → List Bool} (hf : ComputableInSpaceWithOutput f encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun a => pfx ++ f a) encIn encBits Bs := by
  refine
    ((ComputableInSpaceWithOutput.constZero pfx).append hf (encB := encBits) fun _ => rfl).mono_le
    fun a => ?_
  simp

/-- Construct `StepAction.halt` in linear space. -/
theorem computableInSpace_stepAction_halt {α σ : Type} {encIn : α ↪ List Bool}
    (encS : σ ↪ List Bool) {Bs : α → ℕ} {f : α → Bool}
    (hf : ComputableInSpaceWithOutput f encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun a => StepAction.halt (σ := σ) (f a))
      encIn (encStepAction encS) Bs := by
  refine (append_constBits_inSpace [false]
    (hf.of_enc_eq (encC := encBits) (g := fun a => [f a]) fun _ => rfl)).of_enc_eq fun a => ?_
  simp [encStepAction, encBits_apply]

/-- Construct `StepAction.cont` with constant directions and constant flip flag in linear space. -/
theorem computableInSpace_stepAction_cont_const {α σ : Type} {encIn : α ↪ List Bool}
    (encS : σ ↪ List Bool) {Bs : α → ℕ} {f : α → σ}
    (hf : ComputableInSpaceWithOutput f encIn encS Bs)
    (idir : StepDir) (flip : Bool) (cdir : StepDir) :
    ComputableInSpaceWithOutput (fun a => StepAction.cont (f a) idir flip cdir)
      encIn (encStepAction encS) Bs := by
  refine (append_constBits_inSpace
    [true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1]
    (hf.of_enc_eq (encC := encBits) (g := fun a => encS (f a)) fun _ => rfl)).of_enc_eq
    fun a => ?_
  simp [encStepAction, encBits_apply]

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
  have boolBits {g : α → Bool} (hg : ComputableInSpaceWithOutput g encIn encBool Bs) :
      ComputableInSpaceWithOutput (fun a => [g a]) encIn encBits Bs :=
    hg.of_enc_eq fun _ => rfl
  have hcat {g h : α → List Bool} (hg : ComputableInSpaceWithOutput g encIn encBits Bs)
      (hh : ComputableInSpaceWithOutput h encIn encBits Bs) :
      ComputableInSpaceWithOutput (fun a => g a ++ h a) encIn encBits Bs :=
    (hg.append hh fun _ => rfl).weaken ⟨2, fun a => by dsimp only; omega⟩
  have htail : ComputableInSpaceWithOutput (fun a => encS (f a)) encIn encBits Bs :=
    hf.of_enc_eq fun _ => rfl
  have h6 := hcat (boolBits (ComputableInSpaceWithOutput.budget_const true))
    (hcat (boolBits hid0) (hcat (boolBits hid1) (hcat (boolBits hflip)
      (hcat (boolBits hcd0) (hcat (boolBits hcd1) htail)))))
  refine h6.of_enc_eq fun a => ?_
  rfl

/-- Evaluate a fixed natural-number polynomial on a space-bounded natural-number output within
the same space budget `Bs`. -/
theorem budget_polyEval {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (p : Polynomial ℕ) {f : α → ℕ} (hf : ComputableInSpaceWithOutput f encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => p.eval (f x)) encIn encNat Bs := by
  have hsum : ∀ k : ℕ, ComputableInSpaceWithOutput
      (fun x => ∑ i ∈ Finset.range k, p.coeff i * f x ^ i) encIn encNat Bs := by
    intro k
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
    (h : IsBinaryCatalytic c tape pos) : IsBinaryCatalytic c (flipCell tape pos) pos := by
  refine ⟨h.1, h.2.1, fun z => ?_⟩
  by_cases hz : z = pos
  · subst hz
    have h0 := h.2.2 z
    by_cases hcond : 0 ≤ z ∧ z < c
    · simp only [hcond, and_self, ↓reduceIte] at h0 ⊢
      simp only [flipCell, Function.update_self]
      cases htz : tape z with
      | none => simp [htz] at h0
      | some b => simp
    · simp only [hcond, ↓reduceIte] at h0 ⊢
      simp [flipCell, h0]
  · simpa [flipCell, hz] using h.2.2 z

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
  by_cases h0 : p.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hle : p.val ≤ w.length
    · have h1 : 1 ≤ p.val ∧ p.val ≤ w.length := ⟨by omega, hle⟩
      simp only [h1]
      exact (List.getElem?_eq_getElem (by omega)).symm
    · have h1 : ¬(1 ≤ p.val ∧ p.val ≤ w.length) := by omega
      simp only [h1]
      exact (List.getElem?_eq_none (by omega)).symm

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
    CatSafe s cb (tm.runFrom (c.withState (some tm.q₀)) r) := by
  by_cases hr : r ≤ t
  · exact h.safe r hr
  · have hhalt : (tm.runFrom (c.withState (some tm.q₀)) t).Halted := by rw [h.run_eq]; rfl
    rw [runFrom_eq_of_halt _ _ (by omega) hhalt]
    exact h.safe t le_rfl

/-- Sequential composition of two `CatRuns` executions. -/
theorem CatRuns.seq {k : ℕ} {S₀ S₁ : Type*}
    {tm₀ : MultiTapeTM (k + 1) Bool S₀} {tm₁ : MultiTapeTM (k + 1) Bool S₁}
    {w : List Bool} {s cb t₀ t₁ : ℕ} {c₀ c₁ c₂ : Cfg (k + 1) Bool Unit w}
    (h₀ : CatRuns tm₀ s cb c₀ c₁ t₀) (h₁ : CatRuns tm₁ s cb c₁ c₂ t₁) :
    CatRuns (tm₀.seq tm₁) s cb c₀ c₂ (t₀ + t₁) where
  run_eq := by
    have hl : c₀.withState (some (tm₀.seq tm₁).q₀) =
        (c₀.withState (some tm₀.q₀)).mapState (handOver tm₁.q₀) := rfl
    rw [hl, runFrom_seq h₀.run_eq rfl h₁.run_eq rfl]
    rfl
  safe r _ := by
    have hl : c₀.withState (some (tm₀.seq tm₁).q₀) =
        (c₀.withState (some tm₀.q₀)).mapState (handOver tm₁.q₀) := rfl
    rw [hl, ← catSafe_withState (q := some ())]
    exact withState_runFrom_seq (P := CatSafe s cb) h₀.run_eq rfl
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
  safe r hr := by obtain rfl := Nat.eq_zero_of_le_zero hr; exact hs

private theorem CatSteps.step {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {w : List Bool} {s cb t : ℕ} {c₀ c₁ c₂ : Cfg (k + 1) Bool State w}
    (hstep : tm.step c₀ = c₁) (hs : CatSafe s cb c₀) (hrest : CatSteps tm s cb c₁ c₂ t) :
    CatSteps tm s cb c₀ c₂ (t + 1) where
  run_eq := by rw [runFrom, Function.iterate_succ_apply, hstep]; exact hrest.run_eq
  safe r hr := by
    cases r with
    | zero => exact hs
    | succ r => rw [runFrom, Function.iterate_succ_apply, hstep]; exact hrest.safe r (by omega)

private theorem CatSteps.toCatRuns {k : ℕ} {State : Type*} {tm : MultiTapeTM (k + 1) Bool State}
    {w : List Bool} {s cb t : ℕ} {c c' : Cfg (k + 1) Bool Unit w}
    {c₀ c₁ : Cfg (k + 1) Bool State w}
    (hstart : c.withState (some tm.q₀) = c₀) (hend : c₁ = c'.withState none)
    (h : CatSteps tm s cb c₀ c₁ t) : CatRuns tm s cb c c' t where
  run_eq := by rw [hstart, h.run_eq, hend]
  safe r hr := by rw [hstart]; exact h.safe r hr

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
      FreezeInput.atPos inPos (wordsCfg [] (some tm.q₀) ws out) := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      simp [viewCfg, catCfg, Cfg.withState, FreezeInput.atPos, wordsCfg]
  refine ⟨ws', emitted, hQ, ?_, fun r hr => ?_⟩
  · rw [liftClean, runFrom_extendTapes, hview, FreezeInput.runFrom_atPos, hrun, embed_castSucc]
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      induction i using Fin.lastCases <;>
      simp [catCfg, Cfg.withState, FreezeInput.atPos, wordsCfg]
  · rw [liftClean, runFrom_extendTapes, hview, FreezeInput.runFrom_atPos, embed_castSucc]
    refine ⟨fun i => ?_, by simpa [catCfg, Cfg.withState] using hbin⟩
    have hmem : (tm.runFrom (wordsCfg [] (some tm.q₀) ws out) r).workTapePos i ∈
        (MultiTapeNTM.RunPath.ofDeterministic tm
          (wordsCfg [] (some tm.q₀) ws out) t).visitedByTapeHead i :=
      MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic.mpr ⟨r, hr, rfl⟩
    have hicc := visitedByTapeHead_subset_Icc (tm := tm) (wordsCfg [] (some tm.q₀) ws out)
      (i := i) rfl hsp hmem
    simp only [Finset.mem_Icc] at hicc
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
  have hrec : ∀ n ≤ T, ∃ τ ≤ n * (B + 1),
      loop.runFrom ((cfg 0).withState (some (.inr ()))) τ = (cfg n).withState (some (.inr ())) ∧
      ∀ r ≤ τ, CatSafe s cb (loop.runFrom ((cfg 0).withState (some (.inr ()))) r) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨0, Nat.zero_le _, rfl, fun r hr => ?_⟩
      obtain rfl : r = 0 := by omega
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · exact hsafeT
      · exact (hround 0 hTpos).2.1.safe 0 (Nat.zero_le _)
    | succ n ih =>
      obtain ⟨τ, hτle, hτ, hsafe_pre⟩ := ih (by omega)
      obtain ⟨hcond, hbody, htBle⟩ := hround n (by omega)
      obtain ⟨u, hu, hhalt⟩ := exists_haltsAt (tm := body)
        (show (body.runFrom ((cfg n).withState (some body.q₀)) (tB n)).Halted by
          rw [hbody.run_eq]; rfl)
      have hstart : loop.step ((cfg n).withState (some (.inr ()))) =
          ((cfg n).withState (some body.q₀)).mapState (handOver ()) := by
        rw [RunsBetweenWhileCond.step_check, hcond]; rfl
      have hone : loop.runFrom ((cfg n).withState (some (.inr ()))) (1 + u) =
          (cfg (n + 1)).withState (some (.inr ())) := by
        rw [runFrom_add, runFrom_one, hstart,
          hhalt.runFrom_combine_left (handOver_some ()) le_rfl,
          ← hhalt.runFrom_eq hu, hbody.run_eq]
        rfl
      refine ⟨τ + (1 + u), ?_, by rw [runFrom_add, hτ, hone], fun r hr => ?_⟩
      · have : (n + 1) * (B + 1) = n * (B + 1) + (B + 1) := by ring
        omega
      · by_cases h1 : r ≤ τ
        · exact hsafe_pre r h1
        · rw [show r = τ + (r - τ) by omega, runFrom_add, hτ]
          obtain ⟨m, hm⟩ : ∃ m, r - τ = 1 + m := ⟨r - τ - 1, by omega⟩
          rw [hm, runFrom_add, runFrom_one, hstart,
            hhalt.runFrom_combine_left (handOver_some ()) (by omega)]
          exact hbody.safe m (by omega)
  obtain ⟨τ, hτle, hτ, hsafe⟩ := hrec T le_rfl
  refine ⟨τ + 1, by omega, ?_, fun r hr => ?_⟩
  · change loop.runFrom ((cfg 0).withState (some (.inr ()))) (τ + 1) = (cfg T).withState none
    rw [runFrom_add, hτ, runFrom_one, RunsBetweenWhileCond.step_check, hend]
    rfl
  · by_cases h1 : r ≤ τ
    · exact hsafe r h1
    · obtain rfl : r = τ + 1 := by omega
      change CatSafe s cb (loop.runFrom ((cfg 0).withState (some (.inr ()))) (τ + 1))
      rw [runFrom_add, hτ, runFrom_one, RunsBetweenWhileCond.step_check, hend]
      exact hsafeT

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

private theorem drop6Slot4T_run_six (s : List Bool) : drop6Slot4T.run 6 s = s := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [Transducer.run_cons]; exact congrArg (List.cons b) ih

private theorem drop6Slot4T_run_cont (b0 b1 b2 b3 b4 b5 : Bool) (s : List Bool) :
    drop6Slot4T.run 0 ([b0, b1, b2, b3, b4, b5] ++ s) =
      [false, false, false, false] ++ s := by
  have h0 : drop6Slot4T.step 0 b0 = (1, []) := rfl
  have h1 : drop6Slot4T.step 1 b1 = (2, []) := rfl
  have h2 : drop6Slot4T.step 2 b2 = (3, []) := rfl
  have h3 : drop6Slot4T.step 3 b3 = (4, []) := rfl
  have h4 : drop6Slot4T.step 4 b4 = (5, [false, false]) := rfl
  have h5 : drop6Slot4T.step 5 b5 = (6, [false, false]) := rfl
  simp only [List.cons_append, List.nil_append, Transducer.run_cons, h0, h1, h2, h3, h4, h5,
    drop6Slot4T_run_six]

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
  have hq0 : drop6Slot4T.q₀ = 0 := rfl
  refine (((drop6Slot4T.computesTidily v).onWords true).extendTapes e).imp
    (fun _ ws ⟨h1, h0, h2⟩ => ?_)
    (fun _ ws ws' _ ⟨h1, h0, h2⟩ ⟨⟨hv, he⟩, hx⟩ => ⟨?_, he⟩) le_rfl
    (by
      have hcard := Fintype.card_le_of_embedding e
      simp only [Fintype.card_fin] at hcard
      rw [hq0]
      omega)
  · funext j
    fin_cases j <;> simp [e, threeTapes, h0, h1, h2]
  · funext l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      have := congrFun hv j
      fin_cases j <;> simpa [e, threeTapes, hq0, h1, h2, hio.symm, his.symm] using this
    · have hne0 : l ≠ inT := fun h => hl ⟨0, h.symm⟩
      rw [hx l hl, Function.update_of_ne hne0]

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
    CatSafe s cb (catWorkCfg w q inPos tp t p catPos out) := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i = t
    · subst hi; simp only [catWorkCfg, Function.update_self]; exact hp
    · simp [catWorkCfg, Function.update_of_ne ((Fin.castSucc_injective K).ne hi)]
  · simpa [catWorkCfg, (Fin.castSucc_ne_last t).symm] using hbin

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
  · by_cases hi : i = t.castSucc
    · subst hi; simp [Action.apply, singleTapeAct, catWorkCfg]
    · simp [Action.apply, singleTapeAct, catWorkCfg, hi]

private theorem CatSteps.singleTapeMove {K : ℕ} {S : Type*} {tm : MultiTapeTM (K + 1) Bool S}
    {w : List Bool} {s cb n : ℕ} {q : S} {q' : Option S}
    {inPos : Fin (w.length + 2)} {tp : Fin (K + 1) → ℤ → Option Bool}
    {t : Fin K} {p catPos : ℤ} {out : List Bool} {d : SignType}
    {fin : Cfg (K + 1) Bool S w} (p' : ℤ)
    (hp : p.natAbs ≤ s) (hbin : IsBinaryCatalytic cb (tp (Fin.last K)) catPos)
    (hp' : p + (d : ℤ) = p')
    (htr : tm.tr q (catWorkCfg w (some q) inPos tp t p catPos out).inputSymbol
      (catWorkCfg w (some q) inPos tp t p catPos out).workTapeSymbols =
      singleTapeAct t.castSucc none d q')
    (hrest : CatSteps tm s cb (catWorkCfg w q' inPos tp t p' catPos out) fin n) :
    CatSteps tm s cb (catWorkCfg w (some q) inPos tp t p catPos out) fin (n + 1) :=
  .step (by rw [← hp']; exact step_singleTapeAct rfl (fun _ _ => rfl) htr)
    (catSafe_catWorkCfg hp hbin) hrest

private theorem CatSteps.singleTapeWrite {K : ℕ} {S : Type*} {tm : MultiTapeTM (K + 1) Bool S}
    {w : List Bool} {s cb n : ℕ} {q : S} {q' : Option S}
    {inPos : Fin (w.length + 2)} {tp : Fin (K + 1) → ℤ → Option Bool}
    {t : Fin K} {p catPos : ℤ} {out : List Bool} {v : Option Bool} {d : SignType}
    {fin : Cfg (K + 1) Bool S w} (p' : ℤ)
    (hp : p.natAbs ≤ s) (hbin : IsBinaryCatalytic cb (tp (Fin.last K)) catPos)
    (hp' : p + (d : ℤ) = p')
    (htr : tm.tr q (catWorkCfg w (some q) inPos tp t p catPos out).inputSymbol
      (catWorkCfg w (some q) inPos tp t p catPos out).workTapeSymbols =
      singleTapeAct t.castSucc (some v) d q')
    (hrest : CatSteps tm s cb
      (catWorkCfg w q' inPos
        (Function.update tp t.castSucc (Function.update (tp t.castSucc) p v))
        t p' catPos out) fin n) :
    CatSteps tm s cb (catWorkCfg w (some q) inPos tp t p catPos out) fin (n + 1) :=
  .step (by rw [← hp']; exact step_singleTapeAct (by simp) (fun i hi => by simp [hi]) htr)
    (catSafe_catWorkCfg hp hbin) hrest

private theorem update4_tapeOfList (b0 b1 b2 b3 : Bool) (w : List Bool)
    (hw : w = [] ∨ 4 ≤ w.length) :
    Function.update (Function.update (Function.update (Function.update (tapeOfList w)
      0 (some b0)) 1 (some b1)) 2 (some b2)) 3 (some b3) =
      tapeOfList ([b0, b1, b2, b3] ++ w.drop 4) := by
  funext z
  rcases z with (_ | _ | _ | _ | n) | n
  · simp [tapeOfList]
  · simp [tapeOfList]
  · simp [tapeOfList]
  · simp [tapeOfList]
  · rw [Int.ofNat_eq_natCast]
    update_simp
    simp only [tapeOfList]
    rcases hw with rfl | h4w
    · simp
    · change w[n + 4]? = ([b0, b1, b2, b3] ++ w.drop 4)[n + 4]?
      rw [List.getElem?_append_right (by simp), List.getElem?_drop]
      simp [Nat.add_comm]
  · simp [tapeOfList]

/-- States of the 6-step `peekInAndCat` primitive writing `headerBits inp catSym` into cells `0..3`
of clean tape `t` and rewinding back to `0`. -/
private inductive PeekCatState : Type where
  | s0
  | s1 (b1 b2 b3 : Bool)
  | s2 (b2 b3 : Bool)
  | s3 (b3 : Bool)
  | r2
  | r1

private instance : Finite PeekCatState := by
  let e : PeekCatState → Fin 6 × Bool × Bool × Bool := fun
    | .s0 => (0, false, false, false)
    | .s1 a b c => (1, a, b, c)
    | .s2 b c => (2, false, b, c)
    | .s3 c => (3, false, false, c)
    | .r2 => (4, false, false, false)
    | .r1 => (5, false, false, false)
  let d : Fin 6 × Bool × Bool × Bool → PeekCatState := fun (k, a, b, c) =>
    match k.val with
    | 0 => .s0 | 1 => .s1 a b c | 2 => .s2 b c | 3 => .s3 c | 4 => .r2 | _ => .r1
  exact Finite.of_injective e (Function.LeftInverse.injective (g := d) fun x => by cases x <;> rfl)

private noncomputable def peekInAndCat {K : ℕ} (t : Fin K) :
    MultiTapeTM (K + 1) Bool PeekCatState :=
  MultiTapeTM.ofTr .s0 fun q inp work =>
    let tC : Fin (K + 1) := t.castSucc
    let catC : Fin (K + 1) := Fin.last K
    match q with
    | .s0 =>
      singleTapeAct tC (some (some (optBit0 inp))) 1
        (some (.s1 (optBit1 inp) (optBit0 (work catC)) (optBit1 (work catC))))
    | .s1 b1 b2 b3 => singleTapeAct tC (some (some b1)) 1 (some (.s2 b2 b3))
    | .s2 b2 b3 => singleTapeAct tC (some (some b2)) 1 (some (.s3 b3))
    | .s3 b3 => singleTapeAct tC (some (some b3)) (-1) (some .r2)
    | .r2 => singleTapeAct tC none (-1) (some .r1)
    | .r1 => singleTapeAct tC none (-1) none

private theorem catRuns_peekInAndCat {K : ℕ} (t : Fin K) {w : List Bool} {s cb : ℕ}
    (hs : 3 ≤ s) {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool}
    (hw : ws t = [] ∨ 4 ≤ (ws t).length)
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out : List Bool} :
    CatRuns (peekInAndCat t) s cb
      (catCfg w none inPos ws catTape catPos out)
      (catCfg w none inPos
        (Function.update ws t (headerBits (inputSymAt w inPos) (catTape catPos) ++ (ws t).drop 4))
        catTape catPos out) 6 := by
  let tm := peekInAndCat t
  let tC : Fin (K + 1) := t.castSucc
  let b0 := optBit0 (inputSymAt w inPos); let b1 := optBit1 (inputSymAt w inPos)
  let b2 := optBit0 (catTape catPos); let b3 := optBit1 (catTape catPos)
  let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape (fun i => tapeOfList (ws i))
  let tp4 := Function.update tp0 tC (Function.update (Function.update (Function.update
    (Function.update (tapeOfList (ws t)) 0 (some b0)) 1 (some b1)) 2 (some b2)) 3 (some b3))
  have hne : tC ≠ Fin.last K := Fin.castSucc_ne_last t
  have hbin0 : IsBinaryCatalytic cb (tp0 (Fin.last K)) catPos := by simpa [tp0] using hbin
  have hbinU (f : ℤ → Option Bool) :
      IsBinaryCatalytic cb (Function.update tp0 tC f (Fin.last K)) catPos := by
    simpa [tp0, hne.symm] using hbin
  have hin : (catWorkCfg (S := PeekCatState) w (some .s0) inPos tp0 t 0 catPos out).inputSymbol =
      inputSymAt w inPos := by
    rw [inputSymbol_eq_inputSymbolAt, ← inputSymAt_eq_inputSymbolAt]; rfl
  have hcat : (catWorkCfg (S := PeekCatState) w (some .s0) inPos tp0 t 0 catPos out).workTapeSymbols
      (Fin.last K) = catTape catPos := by
    simp [Cfg.workTapeSymbols, catWorkCfg, tp0, (Fin.castSucc_ne_last t).symm]
  have hstepW {q : PeekCatState} {q' : Option PeekCatState} {p : ℤ} {f : ℤ → Option Bool}
      {v : Option Bool} {d : SignType} {n : ℕ} (p' : ℤ) (hp : p.natAbs ≤ s)
      (hp' : p + (d : ℤ) = p')
      (htr : tm.tr q
        (catWorkCfg w (some q) inPos (Function.update tp0 tC f) t p catPos out).inputSymbol
        (catWorkCfg w (some q) inPos (Function.update tp0 tC f) t p catPos out).workTapeSymbols =
        singleTapeAct tC (some v) d q')
      (hrest : CatSteps tm s cb
        (catWorkCfg w q' inPos (Function.update tp0 tC (Function.update f p v)) t p' catPos out)
        (catWorkCfg w none inPos tp4 t 0 catPos out) n) :
      CatSteps tm s cb (catWorkCfg w (some q) inPos (Function.update tp0 tC f) t p catPos out)
        (catWorkCfg w none inPos tp4 t 0 catPos out) (n + 1) :=
    .singleTapeWrite p' hp (hbinU f) hp' htr
      (by simpa only [tC, Function.update_idem, Function.update_self] using hrest)
  have hsteps : CatSteps tm s cb (catWorkCfg w (some .s0) inPos tp0 t 0 catPos out)
      (catWorkCfg w none inPos tp4 t 0 catPos out) 6 := by
    refine .singleTapeWrite 1 (by omega) hbin0 rfl
      (by dsimp only [tm, peekInAndCat]; rw [tr_ofTr, hin, hcat]) ?_
    simp only [tp0, Fin.lastCases_castSucc]
    exact hstepW 2 (by omega) rfl (by dsimp only [tm, peekInAndCat]; rw [tr_ofTr]) <|
      hstepW 3 (by omega) rfl (by dsimp only [tm, peekInAndCat]; rw [tr_ofTr]) <|
      hstepW 2 (by omega) rfl (by dsimp only [tm, peekInAndCat]; rw [tr_ofTr]) <|
      .singleTapeMove 1 (by omega) (hbinU _) rfl (by dsimp only [tm, peekInAndCat]; rw [tr_ofTr]) <|
      .singleTapeMove 0 (by omega) (hbinU _) rfl (by dsimp only [tm, peekInAndCat]; rw [tr_ofTr]) <|
      .refl (catSafe_catWorkCfg (by omega) (hbinU _))
  refine hsteps.toCatRuns (catWorkCfg_zero ..) ?_
  rw [catWorkCfg_zero (t := t)]
  refine Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl
  induction i using Fin.lastCases with
  | last => simp [catWorkCfg, tp4, tp0, hne.symm]
  | cast i =>
    by_cases hi : i = t
    · subst hi
      simp only [catWorkCfg, tp4, tC, Function.update_self, Fin.lastCases_castSucc]
      exact update4_tapeOfList b0 b1 b2 b3 (ws i) hw
    · simp [catWorkCfg, tp4, tp0, tC,
        Function.update_of_ne ((Fin.castSucc_injective K).ne hi), Function.update_of_ne hi]

/-- States of the straight-line `applyCatAction` primitive decoding the 6-bit action header on
`outT`: emits `[b]` and clears `flagT` in 2 steps on `.halt b`, or applies `(idir, flip, cdir)`
and rewinds `outT` in 10 steps on `.cont`. -/
private inductive ApplyCatState : Type where
  | readTag
  | readHalt
  | readId0
  | readId1 (id0 : Bool)
  | readFlip (id0 id1 : Bool)
  | readCd0 (id0 id1 flip : Bool)
  | readCd1 (id0 id1 flip cd0 : Bool)
  | applyPhys (idir : StepDir) (flip : Bool) (cdir : StepDir)
  | rew3
  | rew2
  | rew1

private instance : Finite ApplyCatState := by
  let f3 : StepDir → Fin 3 | .left => 0 | .stay => 1 | .right => 2
  let g3 : Fin 3 → StepDir | ⟨0, _⟩ => .left | ⟨1, _⟩ => .stay | ⟨2, _⟩ => .right
  let e : ApplyCatState → Fin 11 × Bool × Bool × Bool × Bool × Fin 3 × Fin 3 := fun
    | .readTag => (0, false, false, false, false, 0, 0)
    | .readHalt => (1, false, false, false, false, 0, 0)
    | .readId0 => (2, false, false, false, false, 0, 0)
    | .readId1 a => (3, a, false, false, false, 0, 0)
    | .readFlip a b => (4, a, b, false, false, 0, 0)
    | .readCd0 a b c => (5, a, b, c, false, 0, 0)
    | .readCd1 a b c d => (6, a, b, c, d, 0, 0)
    | .applyPhys id f cd => (7, f, false, false, false, f3 id, f3 cd)
    | .rew3 => (8, false, false, false, false, 0, 0)
    | .rew2 => (9, false, false, false, false, 0, 0)
    | .rew1 => (10, false, false, false, false, 0, 0)
  let d : Fin 11 × Bool × Bool × Bool × Bool × Fin 3 × Fin 3 → ApplyCatState :=
    fun (k, a, b, c, dd, d1, d2) => match k.val with
      | 0 => .readTag | 1 => .readHalt | 2 => .readId0 | 3 => .readId1 a
      | 4 => .readFlip a b | 5 => .readCd0 a b c | 6 => .readCd1 a b c dd
      | 7 => .applyPhys (g3 d1) a (g3 d2) | 8 => .rew3 | 9 => .rew2 | _ => .rew1
  refine Finite.of_injective e (Function.LeftInverse.injective (g := d) fun x => ?_)
  cases x with
  | applyPhys id f cd => cases id <;> cases cd <;> rfl
  | _ => rfl

private noncomputable def applyCatAction {K : ℕ} (outT flagT : Fin K) :
    MultiTapeTM (K + 1) Bool ApplyCatState :=
  MultiTapeTM.ofTr .readTag fun q _ work =>
    let outC : Fin (K + 1) := outT.castSucc
    let flagC : Fin (K + 1) := flagT.castSucc
    let catC : Fin (K + 1) := Fin.last K
    match q with
    | .readTag =>
      match work outC with
      | some true => singleTapeAct outC none 1 (some .readId0)
      | _ => singleTapeAct outC none 1 (some .readHalt)
    | .readHalt =>
      { inputTape := 0
        workTapes := Function.update (Function.update (fun _ => (none, 0))
          flagC (some none, 0)) outC (none, -1)
        output := some ((work outC).getD false)
        state := none }
    | .readId0 => singleTapeAct outC none 1 (some (.readId1 ((work outC).getD false)))
    | .readId1 a => singleTapeAct outC none 1 (some (.readFlip a ((work outC).getD false)))
    | .readFlip a b => singleTapeAct outC none 1 (some (.readCd0 a b ((work outC).getD false)))
    | .readCd0 a b c => singleTapeAct outC none 1 (some (.readCd1 a b c ((work outC).getD false)))
    | .readCd1 a b c d =>
      singleTapeAct outC none (-1)
        (some (.applyPhys (StepDir.ofBits a b) c (StepDir.ofBits d ((work outC).getD false))))
    | .applyPhys idir flip cdir =>
      let catW : Option (Option Bool) :=
        if flip then (work catC).map (fun b => some (!b)) else none
      { inputTape := idir.toSign
        workTapes := Function.update (Function.update (fun _ => (none, 0))
          catC (catW, cdir.toSign)) outC (none, -1)
        output := none
        state := some .rew3 }
    | .rew3 => singleTapeAct outC none (-1) (some .rew2)
    | .rew2 => singleTapeAct outC none (-1) (some .rew1)
    | .rew1 => singleTapeAct outC none (-1) none

private theorem catRuns_applyCatAction_halt {K : ℕ} {outT flagT : Fin K} (hne : outT ≠ flagT)
    {w : List Bool} {s cb : ℕ} (hs : 1 ≤ s) {inPos : Fin (w.length + 2)}
    {ws : Fin K → List Bool} {b : Bool} (hout : ws outT = [false, b])
    (hflag : ws flagT = [true]) {catTape : ℤ → Option Bool} {catPos : ℤ}
    (hbin : IsBinaryCatalytic cb catTape catPos) {out : List Bool} :
    CatRuns (applyCatAction outT flagT) s cb
      (catCfg w none inPos ws catTape catPos out)
      (catCfg w none inPos (Function.update ws flagT []) catTape catPos (out ++ [b])) 2 := by
  let tm := applyCatAction outT flagT
  let outC : Fin (K + 1) := outT.castSucc
  let flagC : Fin (K + 1) := flagT.castSucc
  let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape (fun i => tapeOfList (ws i))
  let c1 := catWorkCfg (S := ApplyCatState) w (some .readHalt) inPos tp0 outT 1 catPos out
  let c2 : Cfg (K + 1) Bool ApplyCatState w :=
    catCfg w none inPos (Function.update ws flagT []) catTape catPos (out ++ [b])
  have hneC : outC ≠ flagC := (Fin.castSucc_injective K).ne hne
  have hneL : outC ≠ Fin.last K := Fin.castSucc_ne_last outT
  have hneFL : flagC ≠ Fin.last K := Fin.castSucc_ne_last flagT
  have hbin0 : IsBinaryCatalytic cb (tp0 (Fin.last K)) catPos := by simpa [tp0] using hbin
  have hstep2 : tm.step c1 = c2 := by
    rw [step_of_state rfl]
    have hread : c1.workTapeSymbols outT.castSucc = some b := by
      simp [Cfg.workTapeSymbols, c1, catWorkCfg, tp0, hout, tapeOfList]
    dsimp only [tm, applyCatAction]; rw [tr_ofTr, hread]
    refine Cfg.ext rfl (by simp [Action.apply, c1, c2, catWorkCfg, catCfg])
      (funext fun i => ?_) (funext fun i => ?_)
      (by simp [Action.apply, c1, c2, catWorkCfg, catCfg])
    · induction i using Fin.lastCases with
      | last =>
        simp [Action.apply, c1, c2, catWorkCfg, tp0, catCfg, outC, flagC,
          hneL.symm, hneFL.symm]
      | cast i =>
        by_cases hif : i = flagT
        · subst hif
          simp only [Action.apply, c1, c2, catWorkCfg, tp0, flagC, outC, catCfg,
            Fin.lastCases_castSucc, Function.update_of_ne hneC.symm, Function.update_self, hflag]
          funext z; cases z with
          | ofNat n =>
            cases n with
            | zero => simp [tapeOfList]
            | succ n =>
              rw [Int.ofNat_eq_natCast, Function.update_of_ne (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)]
              simp [tapeOfList]
          | negSucc _ => simp [tapeOfList]
        · have hifC : i.castSucc ≠ flagC := (Fin.castSucc_injective K).ne hif
          by_cases hio : i = outT
          · subst hio
            simp [Action.apply, c1, c2, catWorkCfg, tp0, catCfg,
              Function.update_of_ne hif]
          · simp [Action.apply, c1, c2, catWorkCfg, tp0, flagC, catCfg,
              (Fin.castSucc_injective K).ne hio, hifC, hif]
    · induction i using Fin.lastCases with
      | last =>
        simp [Action.apply, c1, c2, catWorkCfg, catCfg, outC, flagC,
          hneL.symm, hneFL.symm]
      | cast i =>
        by_cases hio : i = outT
        · subst hio; simp [Action.apply, c1, c2, catWorkCfg, catCfg]
        · have hioC : i.castSucc ≠ outC := (Fin.castSucc_injective K).ne hio
          by_cases hif : i = flagT
          · subst hif; simp [Action.apply, c1, c2, catWorkCfg, outC, hioC, catCfg]
          · simp [Action.apply, c1, c2, catWorkCfg, outC, hioC,
              (Fin.castSucc_injective K).ne hif, catCfg]
  have hsteps :
      CatSteps tm s cb (catWorkCfg w (some .readTag) inPos tp0 outT 0 catPos out) c2 2 := by
    refine .singleTapeMove (q' := some .readHalt) (d := 1) 1 (by omega) hbin0 rfl ?_
      (.step hstep2 (catSafe_catWorkCfg (by omega) hbin0) (.refl (catSafe_catCfg hbin)))
    have hread :
        (catWorkCfg (S := ApplyCatState) w (some .readTag) inPos tp0 outT 0
          catPos out).workTapeSymbols outT.castSucc = some false := by
      simp [Cfg.workTapeSymbols, catWorkCfg, tp0, hout, tapeOfList]
    dsimp only [tm, applyCatAction]; rw [tr_ofTr]; dsimp only; rw [hread]
  exact hsteps.toCatRuns (catWorkCfg_zero ..) rfl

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
  let tm := applyCatAction outT flagT
  let outC : Fin (K + 1) := outT.castSucc
  let catC : Fin (K + 1) := Fin.last K
  let catTape' := if flip then flipCell catTape catPos else catTape
  let catPos' := catPos + cdir.toInt
  let inPos' := moveInputPos inPos idir.toSign
  let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape (fun i => tapeOfList (ws i))
  let tp' : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape' (fun i => tapeOfList (ws i))
  let mk0 q p := catWorkCfg (S := ApplyCatState) w q inPos tp0 outT p catPos out
  let mk1 q p := catWorkCfg (S := ApplyCatState) w q inPos' tp' outT p catPos' out
  have hneL : outC ≠ catC := Fin.castSucc_ne_last outT
  have hbin0 : IsBinaryCatalytic cb (tp0 (Fin.last K)) catPos := by simpa [tp0] using hbin
  have hbin1 : IsBinaryCatalytic cb (tp' (Fin.last K)) catPos' := by simpa [tp'] using hbin'
  have hread (p : ℤ) (idx : ℕ) (hp : p = idx) (hidx : idx < 6) (q : Option ApplyCatState) :
      (catWorkCfg w q inPos tp0 outT p catPos out).workTapeSymbols outT.castSucc =
        some (([true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ rest)[idx]'(by
          simp; omega)) := by
    subst hp
    simp only [Cfg.workTapeSymbols, catWorkCfg, tp0, Function.update_self,
      Fin.lastCases_castSucc, hout, tapeOfList]
    exact List.getElem?_eq_getElem (by simp; omega)
  have hs7 : tm.step (mk0 (some (.applyPhys idir flip cdir)) 4) = mk1 (some .rew3) 3 := by
    rw [step_of_state rfl]
    have hcatSym : (mk0 (some (.applyPhys idir flip cdir)) 4).workTapeSymbols catC =
        catTape catPos := by
      simp [Cfg.workTapeSymbols, mk0, catWorkCfg, tp0, catC, (Fin.castSucc_ne_last outT).symm]
    dsimp only [tm, applyCatAction]; rw [tr_ofTr, hcatSym]
    have htoInt : (cdir.toSign : ℤ) = cdir.toInt := by cases cdir <;> rfl
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_)
      (by simp [Action.apply, mk0, mk1, catWorkCfg])
    · induction i using Fin.lastCases with
      | last =>
        simp only [Action.apply, mk0, mk1, catWorkCfg, tp0, tp', catC, outC,
          Function.update_of_ne hneL.symm, Function.update_self, Fin.lastCases_last]
        cases flip
        · simp [catTape']
        · simp only [catTape', ↓reduceIte, flipCell]
          cases hct : catTape catPos <;> simp [hct]
      | cast i =>
        by_cases hi : i = outT
        · subst hi; simp [Action.apply, mk0, mk1, catWorkCfg, tp0, tp']
        · simp [Action.apply, mk0, mk1, catWorkCfg, tp0, tp',
            (Fin.castSucc_injective K).ne hi, Fin.castSucc_ne_last i]
    · induction i using Fin.lastCases with
      | last =>
        simp only [Action.apply, mk0, mk1, catWorkCfg, catC, outC,
          Function.update_of_ne hneL.symm, Function.update_self, Fin.lastCases_last, htoInt,
          catPos']
      | cast i =>
        by_cases hi : i = outT
        · subst hi; simp [Action.apply, mk0, mk1, catWorkCfg]
        · simp [Action.apply, mk0, mk1, catWorkCfg,
            (Fin.castSucc_injective K).ne hi, Fin.castSucc_ne_last i]
  have hsteps : CatSteps tm s cb (mk0 (some .readTag) 0) (mk1 none 0) 10 := by
    refine .singleTapeMove (q' := some .readId0) (d := 1) 1 (by omega) hbin0 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]; dsimp only
          rw [hread 0 0 rfl (by decide)]; rfl) ?_
    refine .singleTapeMove (q' := some (.readId1 idir.bit0)) 2 (by omega) hbin0 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]; dsimp only
          rw [hread 1 1 rfl (by decide)]; rfl) ?_
    refine .singleTapeMove (q' := some (.readFlip idir.bit0 idir.bit1)) 3 (by omega) hbin0 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]; dsimp only
          rw [hread 2 2 rfl (by decide)]; rfl) ?_
    refine .singleTapeMove (q' := some (.readCd0 idir.bit0 idir.bit1 flip)) 4 (by omega) hbin0 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]; dsimp only
          rw [hread 3 3 rfl (by decide)]; rfl) ?_
    refine .singleTapeMove (q' := some (.readCd1 idir.bit0 idir.bit1 flip cdir.bit0))
      5 (by omega) hbin0 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]; dsimp only
          rw [hread 4 4 rfl (by decide)]; rfl) ?_
    refine .singleTapeMove (q' := some (.applyPhys idir flip cdir)) (d := -1) 4 (by omega) hbin0 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]; dsimp only
          rw [hread 5 5 rfl (by decide)]
          simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero,
            Option.getD_some, StepDir.ofBits_bits]) ?_
    refine .step hs7 (catSafe_catWorkCfg (by omega) hbin0) ?_
    refine .singleTapeMove 2 (by omega) hbin1 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]) ?_
    refine .singleTapeMove 1 (by omega) hbin1 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]) ?_
    refine .singleTapeMove 0 (by omega) hbin1 rfl
      (by dsimp only [tm, applyCatAction]; rw [tr_ofTr]) ?_
    exact .refl (catSafe_catWorkCfg (by omega) hbin1)
  exact hsteps.toCatRuns (catWorkCfg_zero ..) (catWorkCfg_zero ..).symm

/-- Replace an arbitrary time bound on a tidy computation by the configuration-counting bound
`(input.length + 2) * storageBound Bool State k s`. -/
private theorem computesTidily_of_card {k : ℕ} {State : Type*} [Fintype State]
    {tm : MultiTapeTM k Bool State} {input output : List Bool} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace input output t s) :
    tm.ComputesTidilyInTimeAndSpace input output
      ((input.length + 2) * storageBound Bool State k s) s := by
  have hinit : wordsCfg input (some tm.q₀) (fun _ => []) [] = tm.initCfg input := by
    refine Cfg.ext rfl rfl (funext fun _ => funext fun z => ?_) rfl rfl
    cases z with
    | ofNat n => simp [wordsCfg, MultiTapeNTM.initCfg]
    | negSucc n => simp [wordsCfg, MultiTapeNTM.initCfg]
  rw [computesTidily_iff_runFrom, hinit] at h ⊢
  obtain ⟨hrun, hsp⟩ := h
  have hhalt_t : (tm.runFrom (tm.initCfg input) t).Halted := by rw [hrun]; rfl
  have hsp_le : ∀ r : ℕ,
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) r).space ≤ s := by
    intro r
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => ?_) hsp
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic] at hz ⊢
    obtain ⟨j, hj, rfl⟩ := hz
    by_cases hjt : j ≤ t
    · exact ⟨j, hjt, rfl⟩
    · refine ⟨t, le_rfl, ?_⟩
      exact congrArg (fun c => c.workTapePos i)
        (runFrom_eq_of_halt tm (tm.initCfg input) (τ := t) (t := j) (by omega) hhalt_t).symm
  have hRunsSp : tm.RunsInSpace input s := by
    intro p
    rw [p.eq_ofDeterministic]
    exact hsp_le p.time
  obtain ⟨u, hu_le, hu⟩ := exists_haltsAt hhalt_t
  have hu_card : u ≤ (input.length + 2) * storageBound Bool State k s :=
    haltsAt_le_card hRunsSp hu
  refine ⟨?_, hsp_le _⟩
  rw [hu.runFrom_eq hu_card, ← hu.runFrom_eq hu_le, hrun]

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
  have htidy : ComputableTidilyInTimeAndSpace f encA encB
      (fun x => ((encA x).length + 2) *
        storageBound Bool State0 k0 (cN * ((encA x).length + 1)))
      (fun x => cN * ((encA x).length + 1)) :=
    ⟨k0, State0, inferInstance, tm0, fun x => computesTidily_of_card (htm0 x)⟩
  obtain ⟨k1, StateW, _, tmW, inT, outT, hne, htrW⟩ := htidy.exists_onWords
  exact ⟨cN, k0, k1, State0, inferInstance, StateW, inferInstance, tmW, inT, outT, hne, hlen0, htrW⟩

/-- Round time-bound arithmetic helper for
`CatalyticStepMachine.exists_decider_in_time_and_space`. -/
private theorem stepMachine_round_card_bound {State0 : Type*} [Fintype State0]
    {k0 cN Llen inLen actLen : ℕ}
    (hin : inLen ≤ Llen + 4) (hact : actLen ≤ cN * (Llen + 5)) :
    let Bbase := storageBoundBase Bool State0 k0
    let Bexp := storageBoundExp Bool k0
    let C2 := 5 * cN * Bexp + 2
    (inLen + 2) * storageBound Bool State0 k0 (cN * (inLen + 1)) ≤
      6 * Bbase * 2 ^ (C2 * (Llen + 1)) ∧
    actLen ≤ 5 * cN * 2 ^ (C2 * (Llen + 1)) ∧
    Llen + 1 ≤ 2 ^ (C2 * (Llen + 1)) ∧
    1 ≤ 2 ^ (C2 * (Llen + 1)) := by
  intro Bbase Bexp C2
  have hpow_ge : Llen + 1 ≤ 2 ^ (Llen + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow_big : Llen + 1 ≤ 2 ^ (C2 * (Llen + 1)) :=
    hpow_ge.trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_mul_of_pos_left _ (by dsimp only [C2]; omega)))
  have hcard_le : (inLen + 2) * storageBound Bool State0 k0 (cN * (inLen + 1)) ≤
      6 * Bbase * 2 ^ (C2 * (Llen + 1)) := by
    have hsb := storageBound_le_base_mul_pow (Symbol := Bool) (State := State0) (k := k0)
      (s := cN * (inLen + 1))
    have hexp : Bexp * (cN * (inLen + 1)) ≤ 5 * cN * Bexp * (Llen + 1) := by
      have h5 : inLen + 1 ≤ 5 * (Llen + 1) := by omega
      calc Bexp * (cN * (inLen + 1))
        _ ≤ Bexp * (cN * (5 * (Llen + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
        _ = 5 * cN * Bexp * (Llen + 1) := by ring
    have hlin : inLen + 2 ≤ 6 * 2 ^ (Llen + 1) :=
      (show inLen + 2 ≤ 6 * (Llen + 1) by omega).trans (Nat.mul_le_mul_left 6 hpow_ge)
    calc (inLen + 2) * storageBound Bool State0 k0 (cN * (inLen + 1))
      _ ≤ (6 * 2 ^ (Llen + 1)) * (Bbase * 2 ^ (5 * cN * Bexp * (Llen + 1))) :=
        Nat.mul_le_mul hlin (hsb.trans (Nat.mul_le_mul_left Bbase
          (Nat.pow_le_pow_right (by norm_num) hexp)))
      _ = 6 * Bbase * 2 ^ ((5 * cN * Bexp + 1) * (Llen + 1)) := by
        rw [Nat.add_mul, one_mul, pow_add]; ring
      _ ≤ 6 * Bbase * 2 ^ (C2 * (Llen + 1)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right _ (by dsimp only [C2]; omega)))
  have hact_le : actLen ≤ 5 * cN * 2 ^ (C2 * (Llen + 1)) := by
    have : actLen ≤ 5 * cN * (Llen + 1) := by
      have h5 : Llen + 5 ≤ 5 * (Llen + 1) := by omega
      calc actLen ≤ cN * (Llen + 5) := hact
        _ ≤ cN * (5 * (Llen + 1)) := Nat.mul_le_mul_left _ h5
        _ = 5 * cN * (Llen + 1) := by ring
    exact this.trans (Nat.mul_le_mul_left _ hpow_big)
  exact ⟨hcard_le, hact_le, hpow_big, Nat.two_pow_pos _⟩

/-- Clean work-tape word map placing `wIn` on `inT'` and `wFlag` on `flagT` (blank elsewhere). -/
@[expose] def stepMachineMkWs {K : ℕ} (inT' flagT : Fin K)
    (wIn wFlag : List Bool) : Fin K → List Bool :=
  Function.update (Function.update (fun _ => []) flagT wFlag) inT' wIn

private theorem stepMachine_isBinaryCatalytic_all {σ : Type}
    (M : CatalyticStepMachine σ) (w τ : List Bool) (cb T : ℕ) (hlen : τ.length = cb)
    (hpre : ∀ t < T, ∃ st, ((M.macroStep w)^[t] (M.initCfg w τ)).state = some st)
    (hpos : ∀ t ≤ T,
      -1 ≤ ((M.macroStep w)^[t] (M.initCfg w τ)).catPos ∧
      ((M.macroStep w)^[t] (M.initCfg w τ)).catPos ≤ cb) :
    ∀ t ≤ T, IsBinaryCatalytic cb
      (((M.macroStep w)^[t] (M.initCfg w τ)).catTape)
      (((M.macroStep w)^[t] (M.initCfg w τ)).catPos) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa only [Function.iterate_zero_apply, CatalyticStepMachine.initCfg, ← hlen] using
      isBinaryCatalytic_catalyticTape τ
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hp := hpos (t + 1) ht
    rw [Function.iterate_succ_apply'] at hp ⊢
    obtain ⟨st, hst⟩ := hpre t (by omega)
    dsimp only [CatalyticStepMachine.macroStep] at hp ⊢
    rw [hst] at hp ⊢
    dsimp only at hp ⊢
    cases hact : M.step ⟨st, inputSymAt w _, _⟩ with
    | halt b =>
      rw [hact] at hp
      exact ⟨hp.1, hp.2, hprev.2.2⟩
    | cont s' idir flip cdir =>
      rw [hact] at hp
      refine ⟨hp.1, hp.2, ?_⟩
      cases flip
      · exact hprev.2.2
      · exact (isBinaryCatalytic_flipCell hprev).2.2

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
  obtain ⟨ws1, em1, ⟨rfl, rfl⟩, h1⟩ := CatRuns.of_clean hW1 (s := s)
    hs1 (ws := fun _ => []) ⟨rfl, rfl⟩ hbin0 (w := w) (inPos := ⟨1, by omega⟩) (out := [])
  obtain ⟨ws2, em2, ⟨rfl, rfl⟩, h2⟩ := CatRuns.of_clean hW2 (s := s)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (ws := Function.update (fun _ => []) inT' initWord)
    ⟨rfl, by simp [hif.symm]⟩ hbin0 (w := w) (inPos := ⟨1, by omega⟩) (out := [])
  have h3 := catRuns_peekInAndCat inT' (w := w) (s := s) (cb := cb) (by omega)
    (inPos := ⟨1, by omega⟩)
    (ws := Function.update (Function.update (fun _ => []) inT' initWord) flagT [true])
    (Or.inr (by simp [hif, initWord])) hbin0 (out := [])
  have hws_eq : Function.update
      (Function.update (Function.update (fun _ => []) inT' initWord) flagT [true]) inT'
      (headerBits (inputSymAt w ⟨1, by omega⟩) (catalyticTape τ 0) ++
        (Function.update (Function.update (fun _ => []) inT' initWord)
          flagT [true] inT').drop 4) =
      stepMachineMkWs inT' flagT
        (encStepInput encS ⟨initState, inputSymAt w ⟨1, by omega⟩, catalyticTape τ 0⟩) [true] := by
    rw [Function.update_comm hif.symm, Function.update_idem, Function.update_of_ne hif,
      Function.update_self, Function.update_comm hif]
    rfl
  rw [List.append_nil] at h1 h2
  rw [hws_eq] at h3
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
      Function.update (fun _ => []) inT inW := by
    funext j
    by_cases hj : j = inT
    · subst hj; simp [stepMachineMkWs, inT']
    · have h1 : j.castAdd 2 ≠ inT' := (Fin.castAdd_injective _ 2).ne hj
      have h2 : j.castAdd 2 ≠ flagT := Fin.castAdd_ne_natAdd _ _
      simp [stepMachineMkWs, h1, h2, hj]
  obtain ⟨ws1, em1, ⟨⟨hws1_cast, rfl⟩, hws1_ext⟩, hr1⟩ :=
    CatRuns.of_clean (htrW.extendTapes (Fin.castAddEmb 2)) hs1 hP1 hbin
      (w := w) (inPos := inPos) (out := [])
  have hws1_eq : ws1 = ws1' := by
    funext i
    by_cases hi : i ∈ Set.range (Fin.castAddEmb 2)
    · obtain ⟨j, rfl⟩ := hi
      have hvj := congrFun hws1_cast j
      by_cases hj : j = outT
      · subst hj
        simp only [ws1', outT', Fin.castAddEmb_apply, Function.update_self] at hvj ⊢
        exact hvj
      · have hj' : j.castAdd 2 ≠ outT' := (Fin.castAdd_injective _ 2).ne hj
        simp only [ws1', Fin.castAddEmb_apply, Function.update_of_ne hj,
          Function.update_of_ne hj'] at hvj ⊢
        exact hvj
    · have hneOut : i ≠ outT' := fun h => hi ⟨outT, h.symm⟩
      dsimp only [ws1']
      rw [hws1_ext i hi, Function.update_of_ne hneOut]
  rw [hws1_eq, List.append_nil] at hr1
  obtain ⟨ws2, em2, ⟨rfl, rfl⟩, hr2⟩ := CatRuns.of_clean
    (transformsTapes_clearWork_tapeEmb inT' inW) (s := s) (by omega)
    (ws := ws1') (by simp [ws1', stepMachineMkWs, hio]) hbin (w := w) (inPos := inPos) (out := [])
  rw [List.append_nil] at hr2
  have hws2_eq : Function.update ws1' inT' [] = ws2' := by
    funext i; dsimp only [ws1', ws2', stepMachineMkWs]; simp only [Function.update_apply]
    by_cases h1 : i = inT'
    · subst h1; simp [hio, hif]
    · simp [h1]
  rw [hws2_eq] at hr2
  exact ⟨hr1, hr2⟩

/-- Shared post-`applyCatAction` cleanup: strip the 6-bit action header onto `inT'`, clear
`outT'`, and refill the 4-bit `(inSym, catSym)` header on `inT'`. -/
private theorem stepMachine_round_cleanup {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    (w : List Bool) (s cb : ℕ) (inPos : Fin (w.length + 2))
    (catTape : ℤ → Option Bool) (catPos : ℤ) (actW wFlag out : List Bool)
    (hdrop_len : (drop6Slot4T.run 0 actW).length ≤ actW.length)
    (hdrop_shape : drop6Slot4T.run 0 actW = [] ∨ 4 ≤ (drop6Slot4T.run 0 actW).length)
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
  obtain ⟨ws4, em4, ⟨rfl, rfl⟩, hr4⟩ := CatRuns.of_clean
    (transformsTapes_drop6Slot4 inT' outT' scratchT hio his hos actW) (s := s) (by omega)
    (ws := wsStart)
    ⟨by simp [wsStart], by simp [wsStart, hio, hif], by simp [wsStart, hos.symm, hfs.symm]⟩
    hbin (w := w) (inPos := inPos) (out := out)
  rw [List.append_nil] at hr4
  obtain ⟨ws5, em5, ⟨rfl, rfl⟩, hr5⟩ := CatRuns.of_clean
    (transformsTapes_clearWork_tapeEmb outT' actW) (s := s) (by omega)
    (ws := Function.update wsStart inT' (drop6Slot4T.run 0 actW))
    (by simp [wsStart, hio.symm]) hbin (w := w) (inPos := inPos) (out := out)
  rw [List.append_nil] at hr5
  have hws5_eq : Function.update (Function.update wsStart inT' (drop6Slot4T.run 0 actW)) outT' [] =
      stepMachineMkWs inT' flagT (drop6Slot4T.run 0 actW) wFlag := by
    funext i; dsimp only [wsStart, stepMachineMkWs]; simp only [Function.update_apply]
    by_cases h1 : i = outT'
    · subst h1; simp [hio.symm, hof]
    · simp [h1]
  rw [hws5_eq] at hr5
  have hr6 := catRuns_peekInAndCat inT' (w := w) (s := s) (cb := cb) (by omega) (inPos := inPos)
    (ws := stepMachineMkWs inT' flagT (drop6Slot4T.run 0 actW) wFlag)
    (by simpa [stepMachineMkWs] using hdrop_shape) hbin (out := out)
  have hfin_eq : Function.update
      (stepMachineMkWs inT' flagT (drop6Slot4T.run 0 actW) wFlag) inT'
      (headerBits (inputSymAt w inPos) (catTape catPos) ++
        (stepMachineMkWs inT' flagT (drop6Slot4T.run 0 actW) wFlag inT').drop 4) =
      stepMachineMkWs inT' flagT
        (headerBits (inputSymAt w inPos) (catTape catPos) ++ (drop6Slot4T.run 0 actW).drop 4)
        wFlag := by
    simp only [stepMachineMkWs, Function.update_self, Function.update_idem]
  rw [hfin_eq] at hr6
  exact hr4.seq (hr5.seq hr6)

private theorem stepMachine_round_tail_halt {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    (w : List Bool) (s cb : ℕ) (inPos : Fin (w.length + 2))
    (catTape : ℤ → Option Bool) (catPos : ℤ) (b : Bool)
    (hs : 4 * 2 + K + 18 ≤ s) (hbin : IsBinaryCatalytic cb catTape catPos) :
    let ws2' := Function.update (Function.update (fun _ => []) flagT [true]) outT' [false, b]
    let tailTM := (applyCatAction outT' flagT).seq
      ((liftClean (drop6Slot4TM inT' outT' scratchT hio his hos)).seq
        ((liftClean ((clearWork Bool).extendTapes (tapeEmb outT'))).seq (peekInAndCat inT')))
    CatRuns tailTM s cb
      (catCfg w none inPos ws2' catTape catPos [])
      (catCfg w none inPos
        (stepMachineMkWs inT' flagT (headerBits (inputSymAt w inPos) (catTape catPos)) [])
        catTape catPos [b])
      (2 + (4 * ([false, b] : List Bool).length + 8 + ([] : List Bool).length + 6 +
        (3 * (([false, b] : List Bool).length + 1) + 6))) := by
  intro ws2' tailTM
  have hr3 := catRuns_applyCatAction_halt hof (s := s) (b := b) (by omega)
    (ws := ws2') (by simp [ws2']) (by simp [ws2', hof.symm]) hbin
    (w := w) (inPos := inPos) (out := [])
  have hws3 : Function.update ws2' flagT [] =
      Function.update (Function.update (fun _ => []) flagT []) outT' [false, b] := by
    dsimp only [ws2']
    rw [Function.update_comm hof.symm, Function.update_idem, Function.update_comm hof]
  rw [List.nil_append, hws3] at hr3
  have hclean := stepMachine_round_cleanup inT' outT' flagT scratchT hio his hos hof hif hfs
    w s cb inPos catTape catPos [false, b] [] [b]
    (by rw [drop6Slot4T_run_halt]; simp) (Or.inl (drop6Slot4T_run_halt false b)) hs hbin
  rw [drop6Slot4T_run_halt, List.drop_nil, List.append_nil] at hclean
  exact hr3.seq hclean

private theorem stepMachine_round_tail_cont {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    (w : List Bool) (s cb : ℕ) (inPos : Fin (w.length + 2))
    (catTape : ℤ → Option Bool) (catPos : ℤ)
    (idir cdir : StepDir) (flip : Bool) (rest : List Bool)
    (hs : 4 * ([true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ rest).length +
      K + 18 ≤ s)
    (hbin : IsBinaryCatalytic cb catTape catPos)
    (hbin' : IsBinaryCatalytic cb
      (if flip then flipCell catTape catPos else catTape) (catPos + cdir.toInt)) :
    let actW := [true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ rest
    let ws2' := Function.update (Function.update (fun _ => []) flagT [true]) outT' actW
    let inPos' := moveInputPos inPos idir.toSign
    let catTape' := if flip then flipCell catTape catPos else catTape
    let catPos' := catPos + cdir.toInt
    let tailTM := (applyCatAction outT' flagT).seq
      ((liftClean (drop6Slot4TM inT' outT' scratchT hio his hos)).seq
        ((liftClean ((clearWork Bool).extendTapes (tapeEmb outT'))).seq (peekInAndCat inT')))
    CatRuns tailTM s cb
      (catCfg w none inPos ws2' catTape catPos [])
      (catCfg w none inPos'
        (stepMachineMkWs inT' flagT
          (headerBits (inputSymAt w inPos') (catTape' catPos') ++ rest) [true])
        catTape' catPos' [])
      (10 + (4 * actW.length + 8 + ([false, false, false, false] ++ rest).length + 6 +
        (3 * (actW.length + 1) + 6))) := by
  intro actW ws2' inPos' catTape' catPos' tailTM
  have hr3 := catRuns_applyCatAction_cont outT' flagT (s := s)
    (idir := idir) (cdir := cdir) (flip := flip) (rest := rest)
    (by omega) (ws := ws2') (by simp [ws2', actW]) hbin hbin'
    (w := w) (inPos := inPos) (out := [])
  have hclean := stepMachine_round_cleanup inT' outT' flagT scratchT hio his hos hof hif hfs
    w s cb inPos' catTape' catPos' actW [true] []
    (by dsimp only [actW]; rw [drop6Slot4T_run_cont]; simp)
    (Or.inr (by dsimp only [actW]; rw [drop6Slot4T_run_cont]; simp)) hs hbin'
  dsimp only [actW] at hclean
  rw [drop6Slot4T_run_cont] at hclean
  exact hr3.seq hclean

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
    let hio : inT' ≠ outT' := (Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne
    let his : inT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
    let hos : outT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
    let catRound :=
      (liftClean (tmW.extendTapes (Fin.castAddEmb 2))).seq
        ((liftClean ((clearWork Bool).extendTapes (tapeEmb inT'))).seq
          ((applyCatAction outT' flagT).seq
            ((liftClean (drop6Slot4TM inT' outT' scratchT hio his hos)).seq
              ((liftClean ((clearWork Bool).extendTapes (tapeEmb outT'))).seq
                (peekInAndCat inT')))))
    let mkLoop (cfg : CatalyticStepCfg σ w) : Cfg (K + 1) Bool Unit w :=
      catCfg w none cfg.inPos
        (stepMachineMkWs inT' flagT
          (match cfg.state with
           | some s' => encStepInput encS ⟨s', inputSymAt w cfg.inPos, cfg.catTape cfg.catPos⟩
           | none => headerBits (inputSymAt w cfg.inPos) (cfg.catTape cfg.catPos))
          (if cfg.state.isSome then [true] else []))
        cfg.catTape cfg.catPos cfg.out.toList
    let C1 := 6 * storageBoundBase Bool State0 k0 + 50 * cN + 80
    let C2 := 5 * cN * storageBoundExp Bool k0 + 2
    let Bround := C1 * 2 ^ (C2 * (Llen + 1)) - 1
    ((mkLoop c).workTapeSymbols flagT.castSucc).isSome = true ∧
    ∃ tR ≤ Bround, CatRuns catRound s cb (mkLoop c) (mkLoop (c.stepWith w stepFn)) tR := by
  intro K inT' outT' flagT scratchT hio his hos catRound mkLoop C1 C2 Bround
  have hof : outT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  have hif : inT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  have hfs : flagT ≠ scratchT := fun h => by
    have := congrArg Fin.val h
    simp [flagT, scratchT] at this
  let c_next := c.stepWith w stepFn
  let x : StepInput σ := ⟨st, inputSymAt w c.inPos, c.catTape c.catPos⟩
  let inW := encStepInput encS x
  let actW := encStepAction encS (stepFn x)
  have hx_len : inW.length ≤ Llen + 4 := by
    dsimp only [inW]
    rw [length_encStepInput]
    dsimp only [x]
    omega
  have hact_len : actW.length ≤ cN * (Llen + 5) :=
    (hlen0 x).trans (Nat.mul_le_mul_left cN (Nat.add_le_add_right hx_len 1))
  have hloop_eq : mkLoop c =
      catCfg w none c.inPos (stepMachineMkWs inT' flagT inW [true]) c.catTape c.catPos [] := by
    simp [mkLoop, hst, hout, inW, x]
  refine ⟨by
    rw [hloop_eq]
    simp [Cfg.workTapeSymbols, catCfg, stepMachineMkWs, hif.symm, tapeOfList], ?_⟩
  have hmul_in : cN * (inW.length + 1) ≤ cN * (Llen + 5) := Nat.mul_le_mul_left cN (by omega)
  have h5cN : 5 * cN * (Llen + 5) = 5 * (cN * (Llen + 5)) := by ring
  obtain ⟨hr1, hr2⟩ := stepMachine_round_prefix hne (htrW x) w c.inPos c.catTape c.catPos
    (s := s) (cb := cb) hbin
    (by
      dsimp only [inW, actW] at hx_len hact_len hmul_in
      omega)
    (by
      dsimp only [inW] at hx_len
      omega)
  obtain ⟨hcard_le, hact_le, hpow_big, hpow_pos⟩ :=
    stepMachine_round_card_bound (State0 := State0) (k0 := k0) (cN := cN)
      (Llen := Llen) (inLen := inW.length) (actLen := actW.length) (by omega) hact_len
  have hC1_eq : C1 * 2 ^ (C2 * (Llen + 1)) =
      6 * storageBoundBase Bool State0 k0 * 2 ^ (C2 * (Llen + 1)) +
      10 * (5 * cN * 2 ^ (C2 * (Llen + 1))) + 80 * 2 ^ (C2 * (Llen + 1)) := by
    dsimp only [C1]
    ring
  cases hact : stepFn x with
  | halt b =>
    have hcnext : c_next = { c with state := none, out := some b } := by
      have hact' : stepFn ⟨st, inputSymAt w c.inPos, c.catTape c.catPos⟩ = .halt b := hact
      simp only [c_next, CatalyticStepCfg.stepWith, hst, hact']
    have hactW : actW = [false, b] := by simp [actW, hact, encStepAction]
    have htail := stepMachine_round_tail_halt inT' outT' flagT scratchT hio his hos hof hif hfs
      w s cb c.inPos c.catTape c.catPos b (by omega) hbin
    rw [← hactW] at htail
    have hfin : catCfg w none c.inPos (stepMachineMkWs inT' flagT
        (headerBits (inputSymAt w c.inPos) (c.catTape c.catPos)) [])
        c.catTape c.catPos [b] = mkLoop c_next := by simp [mkLoop, hcnext]
    rw [hfin] at htail
    rw [hloop_eq]
    refine ⟨_, ?_, hr1.seq (hr2.seq htail)⟩
    simp only [List.length_nil]
    dsimp only [Bround, C2, inW, actW] at hC1_eq hcard_le hact_le hx_len ⊢
    omega
  | cont s' idir flip cdir =>
    have hcnext : c_next = ⟨some s', none, moveInputPos c.inPos idir.toSign,
        if flip then flipCell c.catTape c.catPos else c.catTape, c.catPos + cdir.toInt⟩ := by
      have hact' : stepFn ⟨st, inputSymAt w c.inPos, c.catTape c.catPos⟩ =
          .cont s' idir flip cdir := hact
      simp only [c_next, CatalyticStepCfg.stepWith, hst, hact']
    have hactW : actW = [true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ encS s' := by
      simp [actW, hact, encStepAction]
    have hbin_next' : IsBinaryCatalytic cb
        (if flip then flipCell c.catTape c.catPos else c.catTape) (c.catPos + cdir.toInt) := by
      simpa [c_next, hcnext] using hbin'
    have htail := stepMachine_round_tail_cont inT' outT' flagT scratchT hio his hos hof hif hfs
      w s cb c.inPos c.catTape c.catPos idir cdir flip (encS s') (by rw [← hactW]; omega)
      hbin hbin_next'
    rw [← hactW] at htail
    have hfin : catCfg w none (moveInputPos c.inPos idir.toSign)
        (stepMachineMkWs inT' flagT (headerBits (inputSymAt w (moveInputPos c.inPos idir.toSign))
          ((if flip then flipCell c.catTape c.catPos else c.catTape)
            (c.catPos + cdir.toInt)) ++ encS s') [true])
        (if flip then flipCell c.catTape c.catPos else c.catTape)
        (c.catPos + cdir.toInt) [] = mkLoop c_next := by
      simp only [mkLoop, hcnext, encStepInput]
      rfl
    dsimp only at htail
    rw [hfin] at htail
    rw [hloop_eq]
    refine ⟨_, ?_, hr1.seq (hr2.seq htail)⟩
    have hlen_c2 : ([false, false, false, false] ++ encS s').length ≤ actW.length := by
      rw [hactW]
      simp
    dsimp only [Bround, C2, inW, actW] at hC1_eq hcard_le hact_le hx_len hlen_c2 ⊢
    omega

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
  let N := kMax + 1 + 2
  let t0 : Fin N := ⟨0, by omega⟩
  let t1 : Fin N := ⟨1, by omega⟩
  let embLE : Fin (k1 + 1 + 2) ↪ Fin N := Fin.castLEEmb (by omega)
  let p1 : Equiv.Perm (Fin N) := Equiv.swap (embLE inT) t0
  let p2 : Equiv.Perm (Fin N) := Equiv.swap (p1 (embLE outT)) t1
  let e : Fin (k1 + 1 + 2) ↪ Fin N := embLE.trans (p1.trans p2).toEmbedding
  have hp1_out : p1 (embLE outT) ≠ t0 := by
    intro h
    have : p1 (embLE outT) = p1 (embLE inT) := h.trans (Equiv.swap_apply_left _ _).symm
    exact hne (embLE.injective (p1.injective this)).symm
  have he_in : e inT = t0 := by
    change p2 (p1 (embLE inT)) = t0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp1_out.symm (by simp [t0, t1])]
  have he_out : e outT = t1 := Equiv.swap_apply_left _ _
  refine ⟨tmW.extendTapes e, fun x => ((htrW x).extendTapes e).imp (fun _ ws hws => ?_)
    (fun _ ws ws' em _ ⟨⟨hsub, hem⟩, hrest⟩ => ⟨?_, hem⟩) le_rfl (by omega)⟩
  · funext j
    rw [hws]
    by_cases hj : j = inT
    · subst hj
      rw [he_in, Function.update_self, Function.update_self]
    · have hj' : e j ≠ t0 := by rw [← he_in]; exact e.injective.ne hj
      rw [Function.update_of_ne hj', Function.update_of_ne hj]
  · funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      have hv := congrFun hsub j
      by_cases hj : j = outT
      · subst hj
        rw [he_out, Function.update_self]
        simpa [he_out] using hv
      · have hj' : e j ≠ t1 := by rw [← he_out]; exact e.injective.ne hj
        rw [Function.update_of_ne hj']
        simpa [hj] using hv
    · have hi' : i ≠ t1 := fun h => hi ⟨outT, he_out.trans h.symm⟩
      rw [hrest i hi, Function.update_of_ne hi']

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
  let outT' : Fin K := outT0.castAdd 2
  let flagT : Fin K := Fin.natAdd (kMax + 1 + 2) 0
  let scratchT : Fin K := Fin.natAdd (kMax + 1 + 2) 1
  have hio : inT' ≠ outT' := (Fin.castAdd_injective _ 2).ne h01
  have his : inT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
  have hos : outT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
  have hif : inT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  let initWord := [false, false, false, false] ++ encS initState
  obtain ⟨Sw1, _, writeInitTM, tW1, hW1⟩ := exists_writeConstTape (K := K) initWord inT'
  obtain ⟨Sw2, _, writeFlagTM, tW2, hW2⟩ := exists_writeConstTape (K := K) [true] flagT
  let initTM := (liftClean writeInitTM).seq ((liftClean writeFlagTM).seq (peekInAndCat inT'))
  let mkRound {SW : Type} (tmW : MultiTapeTM (kMax + 1 + 2) Bool SW) :=
    (liftClean (tmW.extendTapes (Fin.castAddEmb 2))).seq
      ((liftClean ((clearWork Bool).extendTapes (tapeEmb inT'))).seq
        ((applyCatAction outT' flagT).seq
          ((liftClean (drop6Slot4TM inT' outT' scratchT hio his hos)).seq
            ((liftClean ((clearWork Bool).extendTapes (tapeEmb outT'))).seq (peekInAndCat inT')))))
  let cN := max cNF cNT
  let D := 2 * initWord.length + 5 * cN * 6 + 6 * K + 3 * kMax + 60
  let C1F := 6 * storageBoundBase Bool S0F k0F + 50 * cNF + 80
  let C1T := 6 * storageBoundBase Bool S0T k0T + 50 * cNT + 80
  let C2F := 5 * cNF * storageBoundExp Bool k0F + 2
  let C2T := 5 * cNT * storageBoundExp Bool k0T + 2
  let C1 := max C1F C1T
  let C2 := max C2F C2T
  refine ⟨D, tW1 + (tW2 + 6), C1, C2, K, inT', flagT, _, _, _, inferInstance, inferInstance,
    inferInstance, initTM, mkRound tmWF', mkRound tmWT', hif, ?_, ?_⟩
  · intro w τ L cb hlen
    have hBs : 2 * initWord.length + K + 6 ≤ D * (L + 1) :=
      le_trans (by dsimp only [D]; omega) (Nat.le_mul_of_pos_right D (Nat.succ_pos L))
    exact stepMachine_init_runs hif initState w τ hW1 hW2 (by dsimp only [initWord] at hBs; omega)
      (by omega) (by omega) (by simpa [hlen] using isBinaryCatalytic_catalyticTape τ)
  · intro b w L cb c st hst hout hlen hbin stepFn hbin' mkLoop
    have hBs : 5 * cN * (L + 5) + 4 * (L + 4) + 6 * K + 3 * kMax + 40 ≤ D * (L + 1) := by
      have h1 : 5 * cN * (L + 5) ≤ 25 * cN * (L + 1) :=
        (Nat.mul_le_mul_left _ (by omega : L + 5 ≤ 5 * (L + 1))).trans_eq (by ring)
      have h2 : 6 * K + 3 * kMax + 40 ≤ (6 * K + 3 * kMax + 40) * (L + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
      have h3 : (6 * K + 3 * kMax + 40) * (L + 1) + 25 * cN * (L + 1) + 16 * (L + 1) ≤
          D * (L + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
      omega
    have hbranch {S0 SW : Type} [Fintype S0] {k0 cNb : ℕ} {stepB : StepInput σ → StepAction σ}
        {tmW : MultiTapeTM (kMax + 1 + 2) Bool SW} (hcNb : cNb ≤ cN)
        (hlenB : ∀ x, (encStepAction encS (stepB x)).length ≤
          cNb * ((encStepInput encS x).length + 1))
        (htrB : ∀ x, TransformsTapes tmW
          (fun _ ws => ws = Function.update (fun _ => []) inT0 (encStepInput encS x))
          (fun _ ws ws' em =>
            ws' = Function.update ws outT0 (encStepAction encS (stepB x)) ∧ em = [])
          (((encStepInput encS x).length + 2) *
            storageBound Bool S0 k0 (cNb * ((encStepInput encS x).length + 1)) +
            (encStepAction encS (stepB x)).length + 6)
          (cNb * ((encStepInput encS x).length + 1) + 2 * (encStepInput encS x).length +
            2 * (encStepAction encS (stepB x)).length + 3 * kMax + 18))
        (hC1 : 6 * storageBoundBase Bool S0 k0 + 50 * cNb + 80 ≤ C1)
        (hC2 : 5 * cNb * storageBoundExp Bool k0 + 2 ≤ C2)
        (hbinB : IsBinaryCatalytic cb (c.stepWith w stepB).catTape (c.stepWith w stepB).catPos) :
        ∃ tR ≤ C1 * 2 ^ (C2 * (L + 1)) - 1,
          CatRuns (mkRound tmW) (D * (L + 1)) cb (mkLoop c) (mkLoop (c.stepWith w stepB)) tR := by
      have h5 : 5 * cNb * (L + 5) ≤ 5 * cN * (L + 5) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hcNb)
      obtain ⟨_, tR, htR, hrun⟩ := stepMachine_single_round stepB tmW inT0 outT0 h01 hlenB htrB
        w L cb (D * (L + 1)) (by omega) c hst hout hlen hbin hbinB
      have hle : (6 * storageBoundBase Bool S0 k0 + 50 * cNb + 80) *
          2 ^ ((5 * cNb * storageBoundExp Bool k0 + 2) * (L + 1)) ≤ C1 * 2 ^ (C2 * (L + 1)) :=
        Nat.mul_le_mul hC1 (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hC2))
      exact ⟨tR, by omega, hrun⟩
    cases b with
    | false =>
      exact hbranch (le_max_left cNF cNT) hlenF htrWF' (le_max_left _ _) (le_max_left _ _) hbin'
    | true =>
      exact hbranch (le_max_right cNF cNT) hlenT htrWT' (le_max_right _ _) (le_max_right _ _) hbin'

private theorem stepMachine_round_step {σ : Type} {encS : σ ↪ List Bool}
    (M : CatalyticStepMachine σ) {k0 k1 cN : ℕ} {State0 StateW : Type} [Fintype State0]
    (tmW : MultiTapeTM (k1 + 1 + 2) Bool StateW) (inT outT : Fin (k1 + 1 + 2))
    (hne : inT ≠ outT)
    (hlen0 : ∀ x, (encStepAction encS (M.step x)).length ≤ cN * ((encStepInput encS x).length + 1))
    (htrW : ∀ x, TransformsTapes tmW
      (fun _ ws => ws = Function.update (fun _ => []) inT (encStepInput encS x))
      (fun _ ws ws' em => ws' = Function.update ws outT (encStepAction encS (M.step x)) ∧ em = [])
      (((encStepInput encS x).length + 2) *
        storageBound Bool State0 k0 (cN * ((encStepInput encS x).length + 1)) +
        (encStepAction encS (M.step x)).length + 6)
      (cN * ((encStepInput encS x).length + 1) + 2 * (encStepInput encS x).length +
        2 * (encStepAction encS (M.step x)).length + 3 * k1 + 18))
    (w τ : List Bool) (Llen cb s T : ℕ)
    (hBs : 5 * cN * (Llen + 5) + 4 * (Llen + 4) + 6 * ((k1 + 1 + 2) + 2) + 3 * k1 + 40 ≤ s)
    (hbin_all : ∀ t ≤ T, IsBinaryCatalytic cb
      (((M.macroStep w)^[t] (M.initCfg w τ)).catTape)
      (((M.macroStep w)^[t] (M.initCfg w τ)).catPos))
    {t : ℕ} (ht : t < T) {st : σ}
    (hst : ((M.macroStep w)^[t] (M.initCfg w τ)).state = some st)
    (hout_t : ((M.macroStep w)^[t] (M.initCfg w τ)).out = none)
    (hlen_st : (encS st).length ≤ Llen) :
    let K := (k1 + 1 + 2) + 2
    let inT' : Fin K := inT.castAdd 2
    let outT' : Fin K := outT.castAdd 2
    let flagT : Fin K := Fin.natAdd (k1 + 1 + 2) 0
    let scratchT : Fin K := Fin.natAdd (k1 + 1 + 2) 1
    let hio : inT' ≠ outT' := (Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne
    let his : inT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
    let hos : outT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
    let catRound :=
      (liftClean (tmW.extendTapes (Fin.castAddEmb 2))).seq
        ((liftClean ((clearWork Bool).extendTapes (tapeEmb inT'))).seq
          ((applyCatAction outT' flagT).seq
            ((liftClean (drop6Slot4TM inT' outT' scratchT hio his hos)).seq
              ((liftClean ((clearWork Bool).extendTapes (tapeEmb outT'))).seq
                (peekInAndCat inT')))))
    let roundInWord (r : ℕ) : List Bool :=
      let c_r := (M.macroStep w)^[r] (M.initCfg w τ)
      match c_r.state with
      | some s' => encStepInput encS ⟨s', inputSymAt w c_r.inPos, c_r.catTape c_r.catPos⟩
      | none => headerBits (inputSymAt w c_r.inPos) (c_r.catTape c_r.catPos)
    let loopCfg (r : ℕ) : Cfg (K + 1) Bool Unit w :=
      let c_r := (M.macroStep w)^[r] (M.initCfg w τ)
      catCfg w none c_r.inPos
        (stepMachineMkWs inT' flagT (roundInWord r) (if c_r.state.isSome then [true] else []))
        c_r.catTape c_r.catPos (c_r.out.toList)
    let C1 := 6 * storageBoundBase Bool State0 k0 + 50 * cN + 80
    let C2 := 5 * cN * storageBoundExp Bool k0 + 2
    let Bround := C1 * 2 ^ (C2 * (Llen + 1)) - 1
    ((loopCfg t).workTapeSymbols flagT.castSucc).isSome = true ∧
    ∃ tR ≤ Bround, CatRuns catRound s cb (loopCfg t) (loopCfg (t + 1)) tR := by
  have hnext : (M.macroStep w)^[t + 1] (M.initCfg w τ) =
      ((M.macroStep w)^[t] (M.initCfg w τ)).stepWith w M.step :=
    Function.iterate_succ_apply' (M.macroStep w) t (M.initCfg w τ)
  have hbin' : IsBinaryCatalytic cb
      (((M.macroStep w)^[t] (M.initCfg w τ)).stepWith w M.step).catTape
      (((M.macroStep w)^[t] (M.initCfg w τ)).stepWith w M.step).catPos := by
    rw [← hnext]; exact hbin_all (t + 1) (by omega)
  simpa only [← hnext] using stepMachine_single_round M.step tmW inT outT hne hlen0 htrW w Llen cb
    s hBs ((M.macroStep w)^[t] (M.initCfg w τ)) hst hout_t hlen_st (hbin_all t ht.le) hbin'

/-- **Time-and-space compiling of a `CatalyticStepMachine` into a native `MultiTapeTM`**:
if `M.step` runs in space linear in `encStepInput`, reachable states have encodings of length
`≤ L |enc a|`, catalytic head stays in `[-1, c |enc a|]`, and `M` halts within `T` macro-steps
deciding `A` while restoring the catalytic tape identically, then a single finite-state binary
`(K + 1)`-tape machine decides `A` catalytically in clean space `D * (L n + 1)`, catalytic space
`c n`, and total steps at most `C0 + T * (C1 * 2 ^ (C2 * (L n + 1)))` (where `D, C0, C1, C2` depend
only on `M` and `hstep`). -/
theorem CatalyticStepMachine.exists_decider_in_time_and_space {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : CatalyticStepMachine σ) {A : Set α}
    (hstep : ComputableInSpaceWithOutput M.step (encStepInput encS) (encStepAction encS)
      fun x => (encStepInput encS x).length)
    (L c : ℕ → ℕ) :
    ∃ (D C0 C1 C2 K : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeTM (K + 1) Bool State),
      ∀ (a : α) (τ : List Bool), τ.length = c (enc a).length →
        ∀ (T : ℕ),
          (∀ t < T, ∃ st, ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).state = some st ∧
            ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).out = none ∧
            (encS st).length ≤ L (enc a).length) →
          (∀ t ≤ T,
            -1 ≤ ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).catPos ∧
            ((M.macroStep (enc a))^[t] (M.initCfg (enc a) τ)).catPos ≤ c (enc a).length) →
          ((M.macroStep (enc a))^[T] (M.initCfg (enc a) τ)).state = none →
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
  obtain ⟨cN, k0, k1, State0, _, StateW, _, tmW, inT, outT, hne, hlen0, htrW⟩ :=
    exists_onWords_of_computableInSpaceWithOutput hstep
  let K := (k1 + 1 + 2) + 2
  let inT' : Fin K := inT.castAdd 2; let outT' : Fin K := outT.castAdd 2
  let flagT : Fin K := Fin.natAdd (k1 + 1 + 2) 0; let scratchT : Fin K := Fin.natAdd (k1 + 1 + 2) 1
  have hio : inT' ≠ outT' := (Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne
  have his : inT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
  have hos : outT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
  have hif : inT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  let initWord := [false, false, false, false] ++ encS M.init
  obtain ⟨Sw1, _, writeInitTM, tW1, hW1⟩ := exists_writeConstTape (K := K) initWord inT'
  obtain ⟨Sw2, _, writeFlagTM, tW2, hW2⟩ := exists_writeConstTape (K := K) [true] flagT
  let initCat := (liftClean writeInitTM).seq ((liftClean writeFlagTM).seq (peekInAndCat inT'))
  let catRound :=
    (liftClean (tmW.extendTapes (Fin.castAddEmb 2))).seq
      ((liftClean ((clearWork Bool).extendTapes (tapeEmb inT'))).seq
        ((applyCatAction outT' flagT).seq
          ((liftClean (drop6Slot4TM inT' outT' scratchT hio his hos)).seq
            ((liftClean ((clearWork Bool).extendTapes (tapeEmb outT'))).seq (peekInAndCat inT')))))
  let tm := initCat.seq (whileCond (fun _ wk => (wk flagT.castSucc).isSome) catRound)
  let D := 2 * initWord.length + 5 * cN * 6 + 6 * K + 3 * k1 + 60
  let C0 := tW1 + tW2 + 7
  let C1 := 6 * storageBoundBase Bool State0 k0 + 50 * cN + 80
  let C2 := 5 * cN * storageBoundExp Bool k0 + 2
  refine ⟨D, C0, C1, C2, K, _, inferInstance, tm, fun a τ hlen T hpre hpos hhalt hrest hout => ?_⟩
  let w := enc a; let cb := c w.length; let s := D * (L w.length + 1)
  have hBs : 2 * initWord.length + 5 * cN * (L w.length + 5) + 4 * (L w.length + 4) +
      6 * K + 3 * k1 + 40 ≤ s := by
    have h1 : 5 * cN * (L w.length + 5) ≤ 25 * cN * (L w.length + 1) := by
      calc 5 * cN * (L w.length + 5)
        _ ≤ 5 * cN * (5 * (L w.length + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 25 * cN * (L w.length + 1) := by ring
    have h3 : 2 * initWord.length + 6 * K + 3 * k1 + 40 ≤
        (2 * initWord.length + 6 * K + 3 * k1 + 40) * (L w.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h4 : (2 * initWord.length + 6 * K + 3 * k1 + 40) * (L w.length + 1) +
        25 * cN * (L w.length + 1) + 16 * (L w.length + 1) ≤ s := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by dsimp only [D]; omega)
    omega
  have hbin_all := stepMachine_isBinaryCatalytic_all M w τ cb T hlen
    (fun t ht => let ⟨st, hst, _, _⟩ := hpre t ht; ⟨st, hst⟩) hpos
  have hInit := stepMachine_init_runs hif M.init w τ (s := s) (cb := cb) hW1 hW2
    (by dsimp only [initWord] at hBs; omega) (by omega) (by omega) (hbin_all 0 (Nat.zero_le T))
  let roundInWord (t : ℕ) : List Bool :=
    let c_t := (M.macroStep w)^[t] (M.initCfg w τ)
    match c_t.state with
    | some st => encStepInput encS ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos⟩
    | none => headerBits (inputSymAt w c_t.inPos) (c_t.catTape c_t.catPos)
  let loopCfg (t : ℕ) : Cfg (K + 1) Bool Unit w :=
    let c_t := (M.macroStep w)^[t] (M.initCfg w τ)
    catCfg w none c_t.inPos
      (stepMachineMkWs inT' flagT (roundInWord t) (if c_t.state.isSome then [true] else []))
      c_t.catTape c_t.catPos (c_t.out.toList)
  let Bround := C1 * 2 ^ (C2 * (L w.length + 1)) - 1
  have hBround_add : Bround + 1 = C1 * 2 ^ (C2 * (L w.length + 1)) := by
    have : 1 ≤ C1 * 2 ^ (C2 * (L w.length + 1)) :=
      Nat.mul_pos (by dsimp only [C1]; omega) (Nat.two_pow_pos _)
    dsimp only [Bround]; omega
  have hRound : ∀ t < T, ((loopCfg t).workTapeSymbols flagT.castSucc).isSome = true ∧
      ∃ tR ≤ Bround, CatRuns catRound s cb (loopCfg t) (loopCfg (t + 1)) tR := fun t ht => by
    obtain ⟨st, hst, hout_t, hlen_st⟩ := hpre t ht
    exact stepMachine_round_step M tmW inT outT hne hlen0 htrW w τ (L w.length) cb s T
      (by omega) hbin_all ht hst hout_t hlen_st
  choose tR htRle hRoundRuns using fun i (hi : i < T) => (hRound i hi).2
  obtain ⟨tLoop, htLoop_le, hLoopRun⟩ := CatRuns.whileLoop
    (cond := fun _ wk => (wk flagT.castSucc).isSome) loopCfg T Bround
    (fun i => if h : i < T then tR i h else 0)
    (fun i hi => ⟨(hRound i hi).1, by simpa [hi] using hRoundRuns i hi,
      by simpa [hi] using htRle i hi⟩)
    (by simp [loopCfg, w, hhalt, Cfg.workTapeSymbols, catCfg, stepMachineMkWs, hif.symm,
      tapeOfList])
    (catSafe_catCfg (hbin_all T le_rfl))
  rw [show loopCfg 0 = catCfg w none ⟨1, by omega⟩
      (stepMachineMkWs inT' flagT
        (encStepInput encS ⟨M.init, inputSymAt w ⟨1, by omega⟩, catalyticTape τ 0⟩) [true])
      (catalyticTape τ) 0 [] by simp [loopCfg, roundInWord, CatalyticStepMachine.initCfg]]
    at hLoopRun
  have hFull := hInit.seq hLoopRun
  have hinit_eq : (catCfg w (none : Option Unit) ⟨1, by omega⟩ (fun _ => [])
      (catalyticTape τ) 0 []).withState (some tm.q₀) = catalyticInit tm w τ := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl <;>
      induction i using Fin.lastCases <;> simp [catCfg, Cfg.withState, catalyticInit]
  refine ⟨fun t => ?_, fun t => ?_, tW1 + (tW2 + 6) + tLoop, ?_, ?_, ?_, ?_⟩
  · have := hFull.safe_all t; rw [hinit_eq] at this; exact this.1
  · have := hFull.safe_all t; rw [hinit_eq] at this; exact this.2
  · rw [hBround_add] at htLoop_le; dsimp only [C0, w] at htLoop_le ⊢; omega
  · change (tm.runFrom (catalyticInit tm w τ) (tW1 + (tW2 + 6) + tLoop)).Halted
    rw [← hinit_eq, hFull.run_eq]; rfl
  · change (tm.runFrom (catalyticInit tm w τ) (tW1 + (tW2 + 6) + tLoop)).workTapes (Fin.last K) = _
    rw [← hinit_eq, hFull.run_eq]; simp [loopCfg, w, catCfg, Cfg.withState, hrest]
  · change (tm.runFrom (catalyticInit tm w τ) (tW1 + (tW2 + 6) + tLoop)).output = _
    rw [← hinit_eq, hFull.run_eq]; simp [loopCfg, w, catCfg, Cfg.withState, hout]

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
  obtain ⟨D, _, _, _, K, State, hFin, tm, htm⟩ :=
    M.exists_decider_in_time_and_space (A := A) hstep L c
  refine ⟨max D D₀, fun n => (hD₀ n).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (le_max_right D D₀))),
    K, State, hFin, tm, fun a τ hlen => ?_⟩
  obtain ⟨T, hpre, hpos, hhalt, hrest, hout⟩ := hrun a τ hlen
  obtain ⟨hclean, hcat, Ttm, _, hTtm⟩ := htm a τ hlen T hpre hpos hhalt hrest hout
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
    ⟨d₀, fun n => by
      have hpow : p.eval n ≤ 2 ^ (d₀ * (Nat.log2 n + 1)) := by
        rw [Nat.log2_eq_log_two]
        exact (Nat.clog_le_iff_le_pow one_lt_two).1 (hd₀ n)
      exact hpow.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left d₀ (by nlinarith)))⟩
  obtain ⟨D, hA⟩ := M.mem_CSPACE hstep (fun n => (cL + 1) * (Nat.log2 n + 1))
    (fun n => p.eval n) haddr fun a τ hτ => by
      obtain ⟨T, hpre, hpos, hhalt, hrest, hout⟩ := hrun a τ hτ
      refine ⟨T, fun t ht => ?_, hpos, hhalt, hrest, hout⟩
      obtain ⟨st, hst, hout_t, hlen⟩ := hpre t ht
      exact ⟨st, hst, hout_t, hlen.trans (Nat.mul_le_mul_right _ (Nat.le_succ cL))⟩
  refine ⟨D * (cL + 2), p, CSPACE_mono_space (fun n => ?_) hA⟩
  nlinarith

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
    | some b =>
      have hj : j < cat.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at h
        cases h
      simp [hj]
  · rw [flipCell, Function.update_of_ne hz]
    simp only [catalyticTape]
    split_ifs with h0
    · have hne : z.toNat ≠ j := by omega
      unfold flipBitList
      cases cat[j]? with
      | none => rfl
      | some b => simp [List.getElem?_set_ne hne.symm]
    · rfl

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
    by_cases h : j = idx
    · subst h
      simp
    · simp [h]

/-- Two equal-length lists agree if their defaulted lookups with `d` agree on all valid indices. -/
theorem list_eq_of_length_and_getD {α : Type*} (d : α) {l₁ l₂ : List α}
    (hlen : l₁.length = l₂.length)
    (hget : ∀ j < l₁.length, l₁.getD j d = l₂.getD j d) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := hget i hi₁
  simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using h

/-- Flipping the same index twice restores the catalytic tape list. -/
theorem flipBitList_flipBitList (cat : List Bool) (idx : ℕ) :
    flipBitList (flipBitList cat idx) idx = cat := by
  by_cases hidx : idx < cat.length
  · refine list_eq_of_length_and_getD false (by simp) fun j _ => ?_
    rw [getD_flipBitList (by simpa using hidx)]
    by_cases h : j = idx
    · subst h
      rw [ite_eq_left rfl, getD_flipBitList hidx, ite_eq_left rfl]
      simp
    · rw [ite_eq_right h, getD_flipBitList hidx, ite_eq_right h]
  · have hge : cat.length ≤ idx := Nat.le_of_not_lt hidx
    simp [flipBitList, List.getElem?_eq_none hge]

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
    P.CodeAt base (l₁ ++ l₂) ↔ P.CodeAt base l₁ ∧ P.CodeAt (base + l₁.length) l₂ := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by simp only [List.length_append]; omega), List.getElem_append_left]
    · rw [Nat.add_assoc, h _ (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      simp
  · rintro ⟨h₁, h₂⟩ i hi
    rcases lt_or_ge i l₁.length with hlt | hge
    · rw [List.getElem_append_left hlt]
      exact h₁ i hlt
    · rw [List.getElem_append_right hge,
        ← h₂ (i - l₁.length) (by simp only [List.length_append] at hi; omega)]
      congr 1
      omega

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

private theorem catSimState_pair_inSpace :
    ComputableInSpaceWithOutput
      (fun x : StepInput CatSimState =>
        ((x.state.label, x.state.regs), (x.state.inOff, x.state.catOff)))
      (encStepInput encCatSimState)
      (encProd (encProd encNat (encList encNat)) (encProd encNat encNat))
      (fun x => (encStepInput encCatSimState x).length) :=
  (computableInSpace_stepInput_state encCatSimState).of_enc_eq fun _ => rfl

private theorem catSimState_fields_inSpace :
    ComputableInSpaceWithOutput (fun x : StepInput CatSimState => x.state.label)
      (encStepInput encCatSimState) encNat (fun x => (encStepInput encCatSimState x).length) ∧
    ComputableInSpaceWithOutput (fun x : StepInput CatSimState => x.state.regs)
      (encStepInput encCatSimState) (encList encNat)
      (fun x => (encStepInput encCatSimState x).length) ∧
    ComputableInSpaceWithOutput (fun x : StepInput CatSimState => x.state.inOff)
      (encStepInput encCatSimState) encNat (fun x => (encStepInput encCatSimState x).length) ∧
    ComputableInSpaceWithOutput (fun x : StepInput CatSimState => x.state.catOff)
      (encStepInput encCatSimState) encNat (fun x => (encStepInput encCatSimState x).length) :=
  ⟨catSimState_pair_inSpace.fst'.fst', catSimState_pair_inSpace.fst'.snd',
    catSimState_pair_inSpace.snd'.fst', catSimState_pair_inSpace.snd'.snd'⟩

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
  ((ComputableInSpaceWithOutput.budget_prod (ComputableInSpaceWithOutput.budget_prod hl hr)
    (ComputableInSpaceWithOutput.budget_prod hi hc)).of_enc_eq fun _ => rfl)

attribute [local fun_prop] computableInSpace_stepAction_cont_const computableInSpace_stepAction_halt

private theorem catInstr_simStep_inSpace (ins : CatInstr) :
    ComputableInSpaceWithOutput ins.simStep (encStepInput encCatSimState)
      (encStepAction encCatSimState)
      fun x => (encStepInput encCatSimState x).length := by
  let InS {β : Type} (f : StepInput CatSimState → β) (encB : β ↪ List Bool) :=
    ComputableInSpaceWithOutput f (encStepInput encCatSimState) encB
      fun x => (encStepInput encCatSimState x).length
  obtain ⟨hl, hr, hi, hc⟩ := catSimState_fields_inSpace
  have hinSym : InS (fun x => x.inSym) (encOption encBool) :=
    computableInSpace_stepInput_inSym encCatSimState
  have hcatSym : InS (fun x => x.catSym) (encOption encBool) :=
    computableInSpace_stepInput_catSym encCatSimState
  have evalE (e : CounterProgram.Expr) : InS (fun x => e.eval x.state.regs) encNat :=
    ComputableInSpaceWithOutput.budget_comp_lin (CounterProgram.Expr.eval_inSpace e) (.refl _) hr
  have readBranch {symFn : StepInput CatSimState → Option Bool}
      (hsym : InS symFn (encOption encBool)) (onT onF onN : ℕ) :
      InS (fun x => match symFn x with | some true => onT | some false => onF | none => onN)
        encNat :=
    (by dsimp only [InS]; space : InS (fun x =>
      if (symFn x).isSome then if (symFn x).getD false then onT else onF else onN) encNat).of_enc_eq
      fun x => by
        rcases symFn x with _ | b
        · simp
        · cases b <;> simp
  cases ins with
  | assign dst rhs next =>
    have := evalE rhs
    space [CatInstr.simStep]
  | lt a b onT onF =>
    have := evalE a
    have := evalE b
    space [CatInstr.simStep]
  | inRead addr onT onF onN =>
    have := evalE addr
    have := readBranch hinSym onT onF onN
    space [CatInstr.simStep]
  | catRead addr onT onF onN =>
    have := evalE addr
    have := readBranch hcatSym onT onF onN
    space [CatInstr.simStep]
  | catFlip addr next =>
    have := evalE addr
    have : InS (fun x => StepAction.cont ⟨next, x.state.regs, x.state.inOff, x.state.catOff⟩
        .stay (decide (x.state.catOff = addr.eval x.state.regs)) .stay)
        (encStepAction encCatSimState) :=
      (by dsimp only [InS]; space : InS (fun x =>
        if x.state.catOff = addr.eval x.state.regs then
          StepAction.cont ⟨next, x.state.regs, x.state.inOff, x.state.catOff⟩ .stay true .stay
        else
          StepAction.cont ⟨next, x.state.regs, x.state.inOff, x.state.catOff⟩ .stay false .stay)
        (encStepAction encCatSimState)).of_enc_eq fun x => by
        by_cases h : x.state.catOff = addr.eval x.state.regs <;> simp [h]
    space [CatInstr.simStep]
  | halt accept => space [CatInstr.simStep]

private theorem toStepMachine_step_inSpace (P : CatalyticCounterProgram) :
    ComputableInSpaceWithOutput P.toStepMachine.step (encStepInput encCatSimState)
      (encStepAction encCatSimState) fun x => (encStepInput encCatSimState x).length :=
  ComputableInSpaceWithOutput.dispatch P.code (.halt false) (fun ins x => ins.simStep x)
    (fun ins _ => catInstr_simStep_inSpace ins) catSimState_fields_inSpace.1

private theorem inputSymAt_succ {w : List Bool} {i : ℕ} (hi : i ≤ w.length) :
    inputSymAt w ⟨i + 1, by omega⟩ = w[i]? := by
  simp only [inputSymAt]
  by_cases hlt : i < w.length
  · have hcond : 1 ≤ i + 1 ∧ i + 1 ≤ w.length := by omega
    simp [hcond, List.getElem?_eq_getElem hlt]
  · have hge : w.length ≤ i := by omega
    have hcond : ¬ (1 ≤ i + 1 ∧ i + 1 ≤ w.length) := by omega
    rw [dite_eq_right_iff.mpr (fun h => absurd h hcond), List.getElem?_eq_none hge]

private theorem moveInputPos_right_succ {w : List Bool} {i : ℕ} (hi : i < w.length) :
    moveInputPos (n := w.length) ⟨i + 1, by omega⟩ (1 : SignType) = ⟨i + 2, by omega⟩ := by
  apply Fin.ext
  have hp : (((i + 1 : ℕ) : ℤ) + ((1 : SignType).cast : ℤ)).toNat = i + 2 := by
    have : ((1 : SignType).cast : ℤ) = 1 := rfl
    rw [this]; omega
  simp only [moveInputPos, hp, show i + 2 < w.length + 2 by omega, ↓reduceDIte]

private theorem moveInputPos_left_succ {w : List Bool} {i : ℕ} (hi : i ≤ w.length) (hpos : 0 < i) :
    moveInputPos (n := w.length) ⟨i + 1, by omega⟩ (-1 : SignType) = ⟨i, by omega⟩ := by
  apply Fin.ext
  have hp : (((i + 1 : ℕ) : ℤ) + ((-1 : SignType).cast : ℤ)).toNat = i := by
    have : ((-1 : SignType).cast : ℤ) = -1 := rfl
    rw [this]; omega
  simp only [moveInputPos, hp, show i < w.length + 2 by omega, ↓reduceDIte]

private theorem length_encCatSimState_le (s : CatSimState) {B lblB lenR inB catB : ℕ}
    (hl : s.label ≤ lblB) (hrlen : s.regs.length = lenR) (hr : ∀ x ∈ s.regs, x ≤ B)
    (hi : s.inOff ≤ inB) (hc : s.catOff ≤ catB) :
    (encCatSimState s).length ≤
      4 * (Nat.log2 lblB + 1) + 4 * (lenR * (2 * (Nat.log2 B + 1) + 2) + 1) +
        2 * (Nat.log2 inB + 1) + (Nat.log2 catB + 1) + 12 := by
  have hnl : ∀ {x y : ℕ}, x ≤ y → (encNat x).length ≤ Nat.log2 y + 1 := fun h =>
    length_encNat_le_log2 h
  have hlist : ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) →
      (encList encNat l).length ≤ l.length * (2 * (Nat.log2 B + 1) + 2) + 1 := by
    intro l
    induction l with
    | nil => intro _; simp [encList_nil]
    | cons a l ih =>
      intro hmem
      have ha := hnl (hmem a (by simp))
      have hl' := ih fun x hx => hmem x (by simp [hx])
      simp only [encList_cons, List.length_append, List.length_cons, length_delimit]
      nlinarith
  have hregs := hlist s.regs hr
  rw [hrlen] at hregs
  have h1 := hnl hl
  have h2 := hnl hi
  have h3 := hnl hc
  have hp : (encCatSimState s).length =
      2 * (2 * (encNat s.label).length + 1 + (encList encNat s.regs).length) + 1 +
        (2 * (encNat s.inOff).length + 1 + (encNat s.catOff).length) := by
    change (encProd (encProd encNat (encList encNat)) (encProd encNat encNat)
      ((s.label, s.regs), (s.inOff, s.catOff))).length = _
    simp only [length_encProd]
  omega

/-- Generic 1D head-walk lemma: iterating `f` from index `i` toward `goal ≤ bound` reaches `goal`
in `|i - goal|` steps while keeping every intermediate index within `[0, bound]`. -/
theorem iterate_walk_to_goal {α : Type*} (f : α → α) {bound goal : ℕ} (hgoal : goal ≤ bound)
    (cfg : (i : ℕ) → i ≤ bound → α)
    (hright : ∀ i (hi : i ≤ bound) (hlt : i < goal), f (cfg i hi) = cfg (i + 1) (by omega))
    (hleft : ∀ i (hi : i ≤ bound) (hgt : goal < i), f (cfg i hi) = cfg (i - 1) (by omega)) :
    ∀ (d i : ℕ) (hi : i ≤ bound), (if i ≤ goal then goal - i else i - goal) = d →
      f^[d] (cfg i hi) = cfg goal hgoal ∧
      ∀ r ≤ d, ∃ (i' : ℕ) (hi' : i' ≤ bound), f^[r] (cfg i hi) = cfg i' hi' := by
  intro d
  induction d with
  | zero =>
    intro i hi hd
    have heq : i = goal := by split_ifs at hd <;> omega
    subst heq
    exact ⟨rfl, fun r hr => by obtain rfl : r = 0 := (by omega); exact ⟨i, hi, rfl⟩⟩
  | succ d ih =>
    intro i hi hd
    have hstep_rec : ∀ (j : ℕ) (hj : j ≤ bound),
        (if j ≤ goal then goal - j else j - goal) = d →
        f (cfg i hi) = cfg j hj →
        f^[d + 1] (cfg i hi) = cfg goal hgoal ∧
        ∀ r ≤ d + 1, ∃ (i' : ℕ) (hi' : i' ≤ bound), f^[r] (cfg i hi) = cfg i' hi' := by
      intro j hj hdj hst
      obtain ⟨hend, hpre⟩ := ih j hj hdj
      refine ⟨by rw [Function.iterate_succ_apply, hst]; exact hend, fun r hr => ?_⟩
      cases r with
      | zero => exact ⟨i, hi, rfl⟩
      | succ r =>
        obtain ⟨i', hi', hri'⟩ := hpre r (by omega)
        exact ⟨i', hi', by rw [Function.iterate_succ_apply, hst]; exact hri'⟩
    by_cases hlt : i < goal
    · exact hstep_rec (i + 1) (by omega) (by split_ifs at hd ⊢ <;> omega) (hright i hi hlt)
    · exact hstep_rec (i - 1) (by omega) (by split_ifs at hd ⊢ <;> omega)
        (hleft i hi (by split_ifs at hd <;> omega))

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
  let M := P.toStepMachine
  have walkCat_finish (addr : CounterProgram.Expr)
      (atGoal : StepInput CatSimState → StepAction CatSimState)
      (hsim : ∀ x, (P.instr c.label).simStep x = catWalkAction (addr.eval x.state.regs) atGoal x)
      (hfin : M.macroStep w (catSimCfg w c inOff (min (addr.eval c.regs) c.cat.length) hin) =
        catSimCfg w (P.exec w c) inOff (min (addr.eval c.regs) c.cat.length) hin)
      (hgoal_le' : min (addr.eval c.regs) c.cat.length ≤ (P.exec w c).cat.length) :
      ∃ (t inOff' catOff' : ℕ) (hi' : inOff' ≤ w.length),
        0 < t ∧ catOff' ≤ (P.exec w c).cat.length ∧
        (M.macroStep w)^[t] (catSimCfg w c inOff catOff hin) =
          catSimCfg w (P.exec w c) inOff' catOff' hi' ∧
        ∀ r < t, ∃ (i' j' : ℕ) (hri' : i' ≤ w.length), j' ≤ c.cat.length ∧
          (M.macroStep w)^[r] (catSimCfg w c inOff catOff hin) = catSimCfg w c i' j' hri' := by
    let goal := min (addr.eval c.regs) c.cat.length
    let d := if catOff ≤ goal then goal - catOff else catOff - goal
    obtain ⟨hw_end, hw_pre⟩ := iterate_walk_to_goal (M.macroStep w) (Nat.min_le_right _ _)
      (fun j _ => catSimCfg w c inOff j hin)
      (fun j hj hlt => by
        simp [CatalyticStepMachine.macroStep, M, CatalyticCounterProgram.toStepMachine, catSimCfg,
          hsim, catWalkAction, catalyticTape,
          List.getElem?_eq_getElem (show j < c.cat.length by omega),
          show j < addr.eval c.regs by omega, StepDir.toSign, StepDir.toInt])
      (fun j hj hgt => by
        have hgt' : addr.eval c.regs < j := by omega
        have hnlt : ¬ (j < addr.eval c.regs) := by omega
        simp [CatalyticStepMachine.macroStep, M, CatalyticCounterProgram.toStepMachine, catSimCfg,
          hsim, catWalkAction, hnlt, hgt', StepDir.toSign, StepDir.toInt,
          show (j : ℤ) + (-1 : ℤ) = ((j - 1 : ℕ) : ℤ) by omega])
      d catOff hcat rfl
    refine ⟨d + 1, inOff, goal, hin, by omega, hgoal_le', ?_, fun r hr => ?_⟩
    · rw [Function.iterate_succ_apply', hw_end]; exact hfin
    · obtain ⟨j', hj', hrj'⟩ := hw_pre r (by omega)
      exact ⟨inOff, j', hin, hj', hrj'⟩
  cases hins : P.instr c.label with
  | assign _ _ _ | lt _ _ _ _ =>
    refine ⟨1, inOff, catOff, hin, by omega, by simp [CatalyticCounterProgram.exec, hins, hcat],
      ?_, fun r hr => by obtain rfl : r = 0 := (by omega); exact ⟨inOff, catOff, hin, hcat, rfl⟩⟩
    simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
      CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep,
      StepDir.toSign, StepDir.toInt]
  | inRead addr onT onF onN =>
    let goal := min (addr.eval c.regs) w.length
    let d := if inOff ≤ goal then goal - inOff else inOff - goal
    have hgoal_le : goal ≤ w.length := Nat.min_le_right _ _
    obtain ⟨hw_end, hw_pre⟩ := iterate_walk_to_goal (M.macroStep w) hgoal_le
      (fun i hi => catSimCfg w c i catOff hi)
      (fun i hi hlt => by
        have hiw : i < w.length := by omega
        have hit : i < addr.eval c.regs := by omega
        simp [CatalyticStepMachine.macroStep, M, CatalyticCounterProgram.toStepMachine, catSimCfg,
          hins, CatInstr.simStep, inputSymAt_succ hi, List.getElem?_eq_getElem hiw, hit,
          StepDir.toSign, StepDir.toInt, moveInputPos_right_succ hiw])
      (fun i hi hgt => by
        have hgt' : addr.eval c.regs < i := by omega
        have hnlt : ¬ (i < addr.eval c.regs) := by omega
        have hmv : moveInputPos (n := w.length) ⟨i + 1, by omega⟩ (-1 : SignType) =
            ⟨i - 1 + 1, by omega⟩ := by
          simpa [show i - 1 + 1 = i by omega] using moveInputPos_left_succ hi (by omega)
        simp [CatalyticStepMachine.macroStep, M, CatalyticCounterProgram.toStepMachine, catSimCfg,
          hins, CatInstr.simStep, hnlt, hgt', StepDir.toSign, StepDir.toInt, hmv])
      d inOff hin rfl
    have hfin : M.macroStep w (catSimCfg w c goal catOff hgoal_le) =
        catSimCfg w (P.exec w c) goal catOff hgoal_le := by
      dsimp only [M, goal]
      by_cases htw : addr.eval c.regs < w.length
      · simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
          CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep,
          Nat.min_eq_left htw.le, inputSymAt_succ htw.le, StepDir.toSign, StepDir.toInt]
      · have hge : w.length ≤ addr.eval c.regs := by omega
        simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
          CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep,
          Nat.min_eq_right hge, inputSymAt_succ le_rfl, not_lt_of_ge hge,
          StepDir.toSign, StepDir.toInt]
    refine ⟨d + 1, goal, catOff, hgoal_le, by omega,
      by simp [CatalyticCounterProgram.exec, hins, hcat], ?_, fun r hr => ?_⟩
    · rw [Function.iterate_succ_apply', hw_end]; exact hfin
    · obtain ⟨i', hi', hri'⟩ := hw_pre r (by omega)
      exact ⟨i', catOff, hi', hcat, hri'⟩
  | catRead addr onT onF onN =>
    refine walkCat_finish addr _ (fun _ => by rw [hins]; rfl) ?_
      (by simp [CatalyticCounterProgram.exec, hins])
    dsimp only [M]
    by_cases htc : addr.eval c.regs < c.cat.length
    · simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep, catalyticTape,
        Nat.min_eq_left htc.le, StepDir.toSign, StepDir.toInt]
    · have hge : c.cat.length ≤ addr.eval c.regs := by omega
      simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep, catalyticTape,
        Nat.min_eq_right hge, not_lt_of_ge hge, StepDir.toSign, StepDir.toInt]
  | catFlip addr next =>
    refine walkCat_finish addr _ (fun _ => by rw [hins]; rfl) ?_
      (by simp [CatalyticCounterProgram.exec, hins])
    dsimp only [M]
    by_cases hle : addr.eval c.regs ≤ c.cat.length
    · simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep, catalyticTape,
        Nat.min_eq_left hle, catalyticTape_flipBitList, StepDir.toSign, StepDir.toInt]
    · have hgt : c.cat.length < addr.eval c.regs := by omega
      simp [CatalyticCounterProgram.exec, CatalyticStepMachine.macroStep,
        CatalyticCounterProgram.toStepMachine, catSimCfg, hins, CatInstr.simStep, catalyticTape,
        Nat.min_eq_right hgt.le, not_lt_of_gt hgt, ne_of_lt hgt, flipBitList,
        StepDir.toSign, StepDir.toInt]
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
  have hlog_pow : ∀ (C k n : ℕ), Nat.log2 ((C + 1) * (n + 1) ^ k) + 1 ≤
      (Nat.log2 (C + 1) + k + 2) * (Nat.log2 n + 1) := by
    intro C k n
    have hlt : (C + 1) * (n + 1) ^ k < 2 ^ ((Nat.log2 (C + 1) + 1) + k * (Nat.log2 n + 1)) := by
      rw [pow_add, Nat.mul_comm k, pow_mul]
      exact Nat.mul_lt_mul_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_log2_self) k)
        (Nat.pow_pos (Nat.two_pow_pos _))
    have hlog := (Nat.log2_lt (by positivity)).mpr hlt
    nlinarith
  let K : ℕ :=
    4 * (Nat.log2 P.code.length + 1) +
      4 * (P.registers * (2 * (deg + 2) + 2) + 1) +
      2 + (Nat.log2 (pCoeff + 1) + p.natDegree + 2) + 16
  refine P.toStepMachine.mem_CL (toStepMachine_step_inSpace P) K p fun a τ hlen => ?_
  obtain ⟨cEnd, hr, hEndR, hEndLen, hEndLbl, hEndCat, hEndHalt⟩ := hreach a τ hlen
  let w := enc a
  let B := (w.length + 1) ^ deg
  have hstate_len : ∀ (s : CatSimState),
      s.label ≤ P.code.length → s.regs.length = P.registers →
      (∀ x ∈ s.regs, x ≤ B) → s.inOff ≤ w.length → s.catOff ≤ p.eval w.length →
      (encCatSimState s).length ≤ K * (Nat.log2 w.length + 1) := by
    intro s hl hrlen hrg hi hc
    have h1 := length_encCatSimState_le s hl hrlen hrg hi (hc.trans (hp_le w.length))
    have hB : Nat.log2 B + 1 ≤ (deg + 2) * (Nat.log2 w.length + 1) := by
      simpa using hlog_pow 0 deg w.length
    have hP := hlog_pow pCoeff p.natDegree w.length
    dsimp only [K]
    nlinarith
  have hchain : ∀ c₁ c₂, P.Reaches w (P.Running B) c₁ c₂ →
      ∀ (i₁ j₁ : ℕ) (hi₁ : i₁ ≤ w.length), j₁ ≤ c₁.cat.length → c₁.cat.length = p.eval w.length →
        ∃ (t i₂ j₂ : ℕ) (hi₂ : i₂ ≤ w.length), j₂ ≤ c₂.cat.length ∧
          c₂.cat.length = p.eval w.length ∧
          (P.toStepMachine.macroStep w)^[t] (catSimCfg w c₁ i₁ j₁ hi₁) =
            catSimCfg w c₂ i₂ j₂ hi₂ ∧
          ∀ r < t, ∃ st,
            let cfg_r := (P.toStepMachine.macroStep w)^[r] (catSimCfg w c₁ i₁ j₁ hi₁)
            cfg_r.state = some st ∧ cfg_r.out = none ∧
              (encCatSimState st).length ≤ K * (Nat.log2 w.length + 1) ∧
              0 ≤ cfg_r.catPos ∧ cfg_r.catPos ≤ p.eval w.length := by
    intro c₁ c₂ hrc
    induction hrc with
    | refl c =>
      intro i₁ j₁ hi₁ hj₁ hlen₁
      exact ⟨0, i₁, j₁, hi₁, hj₁, hlen₁, rfl, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
    | @step c c' hInv _ ih =>
      obtain ⟨hInvR, hInvLen, hInvLbl, hInvNH⟩ := hInv
      intro i₁ j₁ hi₁ hj₁ hlen₁
      obtain ⟨t1, iM, jM, hiM, _, hjM, h1_end, h1_pre⟩ :=
        sim_one_catInstr P w c i₁ j₁ hi₁ hj₁ hInvNH
      have hlenM : (P.exec w c).cat.length = p.eval w.length := by
        cases h : P.instr c.label <;> simp [CatalyticCounterProgram.exec, h, hlen₁]
      obtain ⟨t2, i₂, j₂, hi₂, hj₂, hlen₂, h2_end, h2_pre⟩ := ih iM jM hiM hjM hlenM
      refine ⟨t1 + t2, i₂, j₂, hi₂, hj₂, hlen₂, ?_, fun r hr => ?_⟩
      · rw [Nat.add_comm t1 t2, Function.iterate_add_apply, h1_end, h2_end]
      · by_cases hlt : r < t1
        · obtain ⟨i', j', hi', hj', hr_eq⟩ := h1_pre r hlt
          have hj'_le : j' ≤ p.eval w.length := hlen₁ ▸ hj'
          refine ⟨⟨c.label, c.regs, i', j'⟩, ?_⟩
          dsimp only; rw [hr_eq]
          exact ⟨rfl, rfl, hstate_len _ hInvLbl hInvLen hInvR hi' hj'_le,
            Int.natCast_nonneg _, Int.ofNat_le.mpr hj'_le⟩
        · dsimp only
          rw [show r = (r - t1) + t1 by omega, Function.iterate_add_apply, h1_end]
          exact h2_pre (r - t1) (by omega)
  have hr' : P.Reaches w (P.Running B) (P.initCfg τ) cEnd := by simpa [B, w] using hr
  obtain ⟨tRun, iEnd, jEnd, hiEnd, hjEnd, hlenEnd, hrun_end, hrun_pre⟩ :=
    hchain (P.initCfg τ) cEnd hr' 0 0 (Nat.zero_le _) (Nat.zero_le _) hlen
  have hinit_cfg : P.toStepMachine.initCfg w τ = catSimCfg w (P.initCfg τ) 0 0 (Nat.zero_le _) :=
    rfl
  have hhalt_step : P.toStepMachine.macroStep w (catSimCfg w cEnd iEnd jEnd hiEnd) =
      ⟨none, some (open scoped Classical in decide (a ∈ A)),
        ⟨iEnd + 1, by omega⟩, catalyticTape cEnd.cat, (jEnd : ℤ)⟩ := by
    simp [CatalyticStepMachine.macroStep, CatalyticCounterProgram.toStepMachine, catSimCfg,
      hEndHalt, CatInstr.simStep]
  have hjEnd_le : jEnd ≤ p.eval w.length := hlenEnd ▸ hjEnd
  have hfinal : (P.toStepMachine.macroStep w)^[tRun + 1] (P.toStepMachine.initCfg w τ) =
      ⟨none, some (open scoped Classical in decide (a ∈ A)),
        ⟨iEnd + 1, by omega⟩, catalyticTape cEnd.cat, (jEnd : ℤ)⟩ := by
    rw [Function.iterate_succ_apply', hinit_cfg, hrun_end, hhalt_step]
  refine ⟨tRun + 1, fun t ht => ?_, fun t ht => ?_, by rw [show enc a = w from rfl, hfinal],
    by rw [show enc a = w from rfl, hfinal, hEndCat], by rw [show enc a = w from rfl, hfinal]⟩
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
    · obtain ⟨st, hst, hout, hlen_s, _, _⟩ := hrun_pre t hlt
      exact ⟨st, by rwa [hinit_cfg], by rwa [hinit_cfg], hlen_s⟩
    · rw [show enc a = w from rfl, hinit_cfg, hrun_end]
      exact ⟨⟨cEnd.label, cEnd.regs, iEnd, jEnd⟩, rfl, rfl,
        hstate_len _ hEndLbl hEndLen hEndR hiEnd hjEnd_le⟩
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
      · obtain ⟨_, _, _, _, hlo, hhi⟩ := hrun_pre t hlt'
        rw [show enc a = w from rfl, hinit_cfg]
        exact ⟨by omega, hhi⟩
      · rw [show enc a = w from rfl, hinit_cfg, hrun_end]
        exact ⟨by dsimp only [catSimCfg]; omega, Int.ofNat_le.mpr hjEnd_le⟩
    · rw [show enc a = w from rfl, hfinal]
      exact ⟨by dsimp only; omega, Int.ofNat_le.mpr hjEnd_le⟩

/-! #### Generic `CatalyticCounterProgram` reachability combinators -/

private theorem CatalyticCounterProgram.lt_code_length_of_instr_ne_halt
    {P : CatalyticCounterProgram} {lbl : ℕ} (h : P.instr lbl ≠ .halt false) :
    lbl < P.code.length := by
  by_contra hge
  exact h (by simp [CatalyticCounterProgram.instr, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (Nat.le_of_not_lt hge)])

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
  ⟨by simpa only [he] using Reaches.assign hB hlen hi,
   List.forall_mem_set_of_forall_mem hB hv, by simp [hlen],
   fun _ hne => getD_set_ne hne.symm,
   fun hr => getD_set_self (by omega)⟩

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
  obtain ⟨hs1, hB1, hlen1, hne1, hself1⟩ :=
    Reaches.assign_bound (w := w) (cat := cat) hB hlen hi₁ he₁ hv₁
  obtain ⟨hs2, hB2, hlen2, hne2, hself2⟩ :=
    Reaches.assign_bound (w := w) (cat := cat) hB1 hlen1 hi₂ he₂ hv₂
  exact ⟨hs1.trans hs2, hB2, hlen2, fun i h1 h2 => (hne2 i h2).trans (hne1 i h1),
    fun h12 hr1 => (hne2 r₁ h12).trans (hself1 hr1), hself2⟩

/-- Single `.lt` comparison branch step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.lt {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl onT onF : ℕ} {a b : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .lt a b onT onF) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨if a.eval regs < b.eval regs then onT else onF, regs, cat⟩ := by
  have h := Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])
  simpa [CatalyticCounterProgram.exec, hi] using h

/-- Single `.inRead` input-bit branch step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.inRead {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl onT onF onN : ℕ} {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .inRead addr onT onF onN) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨match w[addr.eval regs]? with | some true => onT | some false => onF | none => onN,
        regs, cat⟩ := by
  have h := Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])
  rw [CatalyticCounterProgram.exec, hi] at h
  exact h

/-- Single `.catRead` catalytic-bit branch step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.catRead {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl onT onF onN : ℕ} {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .catRead addr onT onF onN) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨match cat[addr.eval regs]? with | some true => onT | some false => onF | none => onN,
        regs, cat⟩ := by
  have h := Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])
  rw [CatalyticCounterProgram.exec, hi] at h
  exact h

/-- Single `.catFlip` catalytic-bit flip step under `P.Running B`. -/
theorem CatalyticCounterProgram.Reaches.catFlip {P : CatalyticCounterProgram} {w : List Bool}
    {B lbl next : ℕ} {addr : CounterProgram.Expr} {regs : List ℕ} {cat : List Bool}
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = P.registers)
    (hi : P.instr lbl = .catFlip addr next) :
    P.Reaches w (P.Running B) ⟨lbl, regs, cat⟩
      ⟨next, regs, flipBitList cat (addr.eval regs)⟩ := by
  have h := Reaches.step_ne_halt (w := w) (cat := cat) lbl hB hlen (by simp [hi])
  simpa [CatalyticCounterProgram.exec, hi] using h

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
  have hloop : ∀ (rem k : ℕ) (rg0 : List ℕ) (ct0 : List Bool),
      k + rem = bound → (∀ x ∈ rg0, x ≤ B) → rg0.length = P.registers →
      rg0.getD idxReg 0 = k → Inv k rg0 ct0 →
      ∃ rg' ct',
        P.Reaches w (P.Running B) ⟨lHead, rg0, ct0⟩ ⟨lExit, rg', ct'⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧ Inv bound rg' ct' := by
    intro rem
    induction rem with
    | zero =>
      intro k rg0 ct0 hk hB0 hlen0 hix0 hI0
      have hkb : k = bound := by omega
      rw [hkb] at hix0 hI0
      have hs := Reaches.lt (w := w) (cat := ct0) hB0 hlen0 hHead
      simp only [CounterProgram.Expr.eval_reg, hix0, hBound bound le_rfl rg0 ct0 hI0,
        Nat.lt_irrefl, ↓reduceIte] at hs
      exact ⟨rg0, ct0, hs, hB0, hlen0, hI0⟩
    | succ rem ih =>
      intro k rg0 ct0 hk hB0 hlen0 hix0 hI0
      have hlt : k < bound := by omega
      have hsH := Reaches.lt (w := w) (cat := ct0) hB0 hlen0 hHead
      simp only [CounterProgram.Expr.eval_reg, hix0, hBound k hlt.le rg0 ct0 hI0,
        hlt, ↓reduceIte] at hsH
      obtain ⟨rg1, ct1, hrunB, hB1, hlen1, hix1, hI1⟩ :=
        hbody k hlt rg0 ct0 hB0 hlen0 hix0 hI0
      obtain ⟨hsI, hB2, hlen2, _, hself2⟩ := Reaches.assign_bound (w := w) (cat := ct1) (v := k + 1)
        hB1 hlen1 hInc (by simp only [CounterProgram.Expr.eval_add, CounterProgram.Expr.eval_reg,
          CounterProgram.Expr.eval_const, hix1]) (by omega)
      obtain ⟨rg', ct', htail, hB', hlen', hI'⟩ :=
        ih (k + 1) (rg1.set idxReg (k + 1)) ct1 (by omega) hB2 hlen2 (hself2 hidx)
          (hInv_set (k + 1) (by omega) rg1 ct1 hI1)
      exact ⟨rg', ct', ((hsH.trans hrunB).trans hsI).trans htail, hB', hlen', hI'⟩
  obtain ⟨hs0, hB0, hlen0, _, hself0⟩ := Reaches.assign_bound (w := w) (cat := ct) (v := 0)
    hB hlen hInit rfl (Nat.zero_le _)
  obtain ⟨rg', ct', hrun, hB', hlen', hI'⟩ := hloop bound 0 (rg.set idxReg 0) ct
    (Nat.zero_add bound) hB0 hlen0 (hself0 hidx) (hInv_set 0 (Nat.zero_le _) rg ct hI)
  exact ⟨rg', ct', hs0.trans hrun, hB', hlen', hI'⟩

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
  have hloop : ∀ (rem j : ℕ) (rg0 : List ℕ),
      k ≤ j → j + rem = bound → (∀ x ∈ rg0, x ≤ B) → rg0.length = P.registers →
      rg0.getD idxReg 0 = j → Inv j rg0 →
      ((∀ j', j ≤ j' → j' < bound → StepProp j') ∧ ∃ rg',
          P.Reaches w (P.Running B) ⟨lHead, rg0, cat⟩ ⟨lExit, rg', cat⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers ∧ Inv bound rg') ∨
      ((¬ ∀ j', j ≤ j' → j' < bound → StepProp j') ∧ ∃ rg',
          P.Reaches w (P.Running B) ⟨lHead, rg0, cat⟩ ⟨lRej, rg', cat⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = P.registers) := by
    intro rem
    induction rem with
    | zero =>
      intro j rg0 hkj hj hB0 hlen0 hix0 hI0
      have hjb : j = bound := by omega
      rw [hjb] at hkj hix0 hI0
      have hs := Reaches.lt (w := w) (cat := cat) hB0 hlen0 hHead
      have hcond := (hCond bound hkj le_rfl rg0 hix0 hI0).not.mpr (Nat.lt_irrefl _)
      simp only [hcond, ↓reduceIte] at hs
      exact Or.inl ⟨fun j' h1 h2 => by omega, rg0, hs, hB0, hlen0, hI0⟩
    | succ rem ih =>
      intro j rg0 hkj hj hB0 hlen0 hix0 hI0
      have hlt : j < bound := by omega
      have hsH := Reaches.lt (w := w) (cat := cat) hB0 hlen0 hHead
      have hcond := (hCond j hkj hlt.le rg0 hix0 hI0).mpr hlt
      simp only [hcond, ↓reduceIte] at hsH
      rcases hbody j hkj hlt rg0 hB0 hlen0 hix0 hI0 with
        ⟨hPj, rg1, hrunB, hB1, hlen1, hix1, hI1⟩ | ⟨hnPj, rg1, hrunB, hB1, hlen1⟩
      · obtain ⟨hsI, hB2, hlen2, _, hself2⟩ := Reaches.assign_bound (w := w) (cat := cat)
          (v := j + 1) hB1 hlen1 hInc (by simp only [CounterProgram.Expr.eval_add,
            CounterProgram.Expr.eval_reg, CounterProgram.Expr.eval_const, hix1]) (by omega)
        rcases ih (j + 1) (rg1.set idxReg (j + 1)) (by omega) (by omega) hB2 hlen2 (hself2 hidx)
            (hInv_set (j + 1) (by omega) (by omega) rg1 hI1) with
          ⟨hAll, rg', htail, hB', hlen', hI'⟩ | ⟨hnAll, rg', htail, hB', hlen'⟩
        · refine Or.inl ⟨fun j' hjj' hj' => ?_, rg', ((hsH.trans hrunB).trans hsI).trans htail,
            hB', hlen', hI'⟩
          rcases eq_or_lt_of_le hjj' with rfl | hgt
          · exact hPj
          · exact hAll j' (by omega) hj'
        · exact Or.inr ⟨fun h => hnAll fun j' h1 h2 => h j' (by omega) h2, rg',
            ((hsH.trans hrunB).trans hsI).trans htail, hB', hlen'⟩
      · exact Or.inr ⟨fun h => hnPj (h j le_rfl hlt), rg1, hsH.trans hrunB, hB1, hlen1⟩
  exact hloop (bound - k) k rg le_rfl (by omega) hB hlen hix hI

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
  rcases Reaches.forLoop_or_rej hHead hInc hidx hboundB (Nat.zero_le bound) Inv
      (fun j _ hj => hInv_set j hj) (fun j _ hj => hCond j hj) StepProp cat
      (fun j _ hj => hbody j hj) (rg.set idxReg 0) hB0 hlen0 (hself0 hidx)
      (hInv_set 0 (Nat.zero_le _) rg hI) with
    ⟨hAll, rg', hrun, hB', hlen', hI'⟩ | ⟨hnAll, rg', hrun, hB', hlen'⟩
  · exact Or.inl ⟨fun j hj => hAll j (Nat.zero_le _) hj, rg', hs0.trans hrun, hB', hlen', hI'⟩
  · exact Or.inr ⟨fun h => hnAll fun j _ hj => h j hj, rg', hs0.trans hrun, hB', hlen'⟩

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
  have hset_self : ∀ {rg0 : List ℕ} {j : ℕ}, rg0.length = P.registers → rg0.getD dstReg 0 = j →
      rg0.set dstReg j = rg0 := fun {rg0 j} hlen0 hjd => by
    rw [← hjd]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    by_cases hi : i = dstReg
    · subst hi; simp [List.getD_eq_getElem?_getD, h2]
    · rw [List.getElem_set_ne (Ne.symm hi)]
  have hloop : ∀ (rem j : ℕ) (rg0 : List ℕ),
      j + rem = w.length - off →
      (∀ x ∈ rg0, x ≤ B) → rg0.length = P.registers → rg0.getD dstReg 0 = j → RegInv rg0 →
      (∀ t < j, w[off + t]? = some true) →
      (∃ u, off + u < w.length ∧ (∀ t < u, w[off + t]? = some true) ∧
          w[off + u]? = some false ∧
          P.Reaches w (P.Running B) ⟨lRead, rg0, cat⟩ ⟨lNext, rg0.set dstReg u, cat⟩ ∧
          (∀ x ∈ rg0.set dstReg u, x ≤ B)) ∨
      ((∀ t, off + t < w.length → w[off + t]? = some true) ∧
        P.Reaches w (P.Running B) ⟨lRead, rg0, cat⟩ ⟨lRej, rg0.set dstReg (w.length - off), cat⟩ ∧
        (∀ x ∈ rg0.set dstReg (w.length - off), x ≤ B)) := by
    intro rem
    induction rem with
    | zero =>
      intro j rg0 hj hB0 hlen0 hjd hRI0 hprev
      have hj_eq : j = w.length - off := by omega
      have hs := Reaches.inRead (w := w) (cat := cat) hB0 hlen0 hRead
      rw [hAddr rg0 hRI0, hjd, List.getElem?_eq_none (by omega)] at hs
      have hset : rg0.set dstReg (w.length - off) = rg0 := hj_eq ▸ hset_self hlen0 hjd
      exact Or.inr ⟨fun t ht => hprev t (by omega), hset.symm ▸ hs, hset.symm ▸ hB0⟩
    | succ rem ih =>
      intro j rg0 hj hB0 hlen0 hjd hRI0 hprev
      have hlt : off + j < w.length := by omega
      have hs := Reaches.inRead (w := w) (cat := cat) hB0 hlen0 hRead
      rw [hAddr rg0 hRI0, hjd, List.getElem?_eq_getElem hlt] at hs
      cases hb : w[off + j] with
      | false =>
        simp only [hb] at hs
        have hset := hset_self hlen0 hjd
        exact Or.inl ⟨j, hlt, hprev, by rw [List.getElem?_eq_getElem hlt, hb],
          hset.symm ▸ hs, hset.symm ▸ hB0⟩
      | true =>
        simp only [hb] at hs
        obtain ⟨hsI, hB1, hlen1, _, hself1⟩ := Reaches.assign_bound (w := w) (cat := cat)
          (v := j + 1) hB0 hlen0 hInc
          (by simp only [CounterProgram.Expr.eval_add, CounterProgram.Expr.eval_reg,
            CounterProgram.Expr.eval_const, hjd]) (by omega)
        have hprev1 : ∀ t < j + 1, w[off + t]? = some true := fun t ht => by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | rfl
          · exact hprev t h
          · rw [List.getElem?_eq_getElem hlt, hb]
        rcases ih (j + 1) (rg0.set dstReg (j + 1)) (by omega) hB1 hlen1 (hself1 hdst)
            (hRegInv rg0 (j + 1) hRI0) hprev1 with
          ⟨u, hu, hpt, hpf, hrun, hBu⟩ | ⟨hall, hrun, hBu⟩
        · rw [List.set_set] at hrun hBu
          exact Or.inl ⟨u, hu, hpt, hpf, (hs.trans hsI).trans hrun, hBu⟩
        · rw [List.set_set] at hrun hBu
          exact Or.inr ⟨hall, (hs.trans hsI).trans hrun, hBu⟩
  exact hloop (w.length - off) 0 rg (Nat.zero_add _) hB hlen h0 hRI (fun _ h => absurd h (by omega))

end Cslib.Complexity
