/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.EncodedTree
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.GateVectorCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ImplicitPathCorrect
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ImplicitPathLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.NormalizePoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputationProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontierTests.Machines.Turing.MultiTape.QueryReplayGate
import Mathlib.Tactic.NormNum

/-! # Tests for HPV block computation, encoded trees, and gate evaluators -/

set_option linter.privateModule false

/-! ## Machines/Turing/MultiTape/BlockComputation.lean -/

section
namespace CslibFrontierTests.BlockComputation

open Turing MultiTapePTM.BlockComputation

/-- Emit one bit while keeping the input head fixed, then halt. -/
def emit : MultiTapeTM 0 Bool Unit := MultiTapeTM.ofTr () fun _ _ _ =>
  { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

noncomputable def machine : MultiTapePTM 0 Bool Unit := MultiTapePTM.ofDeterministic emit
noncomputable def actual : MultiTapePTM.Schedule 0 2 := actualSchedule machine [] 1

def wrong : MultiTapePTM.Schedule 0 2 := fun i _ => if i = 0 then 1 else 0

example : value machine [] 1 actual 2 = some (trueView machine [] 1 actual 2) :=
  (value_final_eq_some_iff machine [] 1 actual _).mpr ⟨rfl, rfl⟩

private theorem initial_input_fixed :
    (emit.runFrom (Cfg.init () []) 1).headPos none = 0 := by
  rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := ()) rfl]
  simp [emit, Action.apply, Cfg.headPos]

private theorem actual_first : (actual 0 none : ℤ) = 0 := by
  change ((machine.schedule 1 2 (List.replicate (2 * 1) false)
    (Cfg.init machine.initial [])) 0 none : ℤ) = 0
  rw [MultiTapePTM.coe_schedule machine (by decide)]
  change ((boundary machine [] 1 (q := 2) 1).headPos none / 1 -
    (boundary machine [] 1 (q := 2) 0).headPos none / 1) = 0
  rw [machine]
  rw [boundary_ofDeterministic [] 1 emit (by decide),
    boundary_ofDeterministic [] 1 emit (by decide)]
  change (emit.runFrom (Cfg.init () []) 1).headPos none / 1 -
    (Cfg.init () []).headPos none / 1 = 0
  rw [initial_input_fixed, Cfg.headPos_init]
  norm_num

private theorem wrong_schedule : actual ≠ wrong := by
  intro h
  have hi := congrArg (fun σ : MultiTapePTM.Schedule 0 2 => (σ 0 none : ℤ)) h
  rw [actual_first] at hi
  norm_num [wrong] at hi

example : value machine [] 1 wrong 2 = none :=
  (value_final_eq_none_iff machine [] 1 wrong).mpr wrong_schedule

example : value machine [] 1 wrong 3 = none :=
  value_succ_eq_none machine [] 1 wrong
    ((value_final_eq_none_iff machine [] 1 wrong).mpr wrong_schedule)

/-- Empty schedules validate at the initial source without making a replay step. -/
example (σ : MultiTapePTM.Schedule 0 0) :
    value machine [] 1 σ 0 = some (initialView machine 1) := by simp only [value.eq_def]

example : boundary machine [] 1 (q := 2) 2 = emit.runFrom (Cfg.init () []) 2 :=
  boundary_ofDeterministic [] 1 emit le_rfl

end CslibFrontierTests.BlockComputation
end

/-! ## Machines/Turing/MultiTape/EncodedBlockTree.lean -/

section
namespace CslibFrontierTests.EncodedBlockTree

open Turing MultiTapePTM.BlockComputation Cslib.TreeEval

noncomputable def controlEquiv : Unit ≃ Fin 1 := Fintype.equivFin Unit

/-- The window contains blanks, written zeros and written ones. -/
def view : View 1 Unit 2 :=
  ⟨⟨some (), fun _ => 1, .accept⟩, fun _ port residue =>
    if port = 0 then none else if residue = 0 then some false else some true⟩

private def unitEquiv : Unit ≃ Fin 1 :=
  { toFun := fun _ => 0, invFun := fun _ => (),
    left_inv := fun _ => rfl, right_inv := fun i => (Fin.eq_zero i).symm }

-- Executable round-trip of `View` through `Encoding.encode`/`decode` and `acceptingView`.
example :
    (Encoding.decode unitEquiv (Encoding.encode unitEquiv (some view))).map
      (fun v => (v.control.state, v.control.track)) = some (some (), .accept) ∧
    (Encoding.decode unitEquiv (Encoding.encode unitEquiv (some view))).map
      (fun v => ((v.control.offsets none).val, (v.control.offsets (some 0)).val)) =
      some (1, 1) ∧
    (Encoding.decode unitEquiv (Encoding.encode unitEquiv (some view))).map
      (fun v => [v.window 0 0 0, v.window 0 1 0, v.window 0 2 1]) =
      some [none, some false, some true] := by
  decide

example :
    (Encoding.decode (k := 1) (b := 2) unitEquiv
      (Encoding.encode unitEquiv none)).isNone = true := by
  decide

example :
    acceptingView view = false ∧
      acceptingView
        { view with control := { view.control with state := (none : Option Unit) } } = true ∧
      acceptingView
        { view with
          control := { view.control with state := (none : Option Unit), track := .other } } =
        false := by
  decide

example : Encoding.width 1 1 2 = 21 := by
  rw [Encoding.width_eq]
  decide

example : Encoding.decode controlEquiv (Encoding.encode controlEquiv (some view)) = some view :=
  Encoding.decode_encode _ _

example : Encoding.decode (k := 1) (b := 2) controlEquiv (Encoding.encode controlEquiv none) =
    none := Encoding.decode_encode _ _

example : Encoding.encodeCell none ≠ Encoding.encodeCell (some false) := by
  intro h
  have hd := congrArg Encoding.decodeCell h
  simp only [Encoding.decodeCell_encodeCell] at hd
  cases hd

private theorem emitted :
    let cfg := BlockComputation.emit.runFrom (Cfg.init () []) 2
    cfg.state = none ∧ cfg.output = [true] := by
  have hh : (BlockComputation.emit.step (Cfg.init () [])).state = none := by
    rw [MultiTapeTM.step_of_state (q := ()) rfl]
    simp [BlockComputation.emit, Action.apply]
  have ho : (BlockComputation.emit.step (Cfg.init () [])).output = [true] := by
    rw [MultiTapeTM.step_of_state (q := ()) rfl]
    simp [BlockComputation.emit, Action.apply]
  change (BlockComputation.emit.step (BlockComputation.emit.step (Cfg.init () []))).state =
    none ∧ (BlockComputation.emit.step (BlockComputation.emit.step (Cfg.init () []))).output = _
  rw [MultiTapeTM.step_of_halt hh]
  exact ⟨hh, ho⟩

/-- The actual schedule gives a halted accepting decoded root of an existing Ary.Tree. -/
example :
    (Encoding.decode controlEquiv
      (encodedTree BlockComputation.machine [] 1 BlockComputation.actual controlEquiv).eval).elim
        false acceptingView = true := by
  change (Encoding.decode controlEquiv
    (encodedTree (MultiTapePTM.ofDeterministic BlockComputation.emit) [] 1
      BlockComputation.actual controlEquiv).eval).elim false acceptingView = true
  rw [accepting_eval_encodedTree_ofDeterministic_iff]
  exact ⟨rfl, emitted⟩

private def source : Fin 1 → Bool := fun _ => false
private def child (i : ℕ) (_ : Fin 2) : ℕ := i - 1
private def gates (_ : ℕ) : Ary.Gate 2 1 := fun values _ => !(values 0 0)

example : (Ary.Descending.tree source child gates 4 2).eval = source := rfl

-- The computation reaches its source after two edges and pads to height four.
example : (Ary.Descending.tree source child gates 4 2).nodeAt [1, 0] =
    .gate (fun _ => source) := rfl

example : (Ary.Descending.tree source child gates 4 2).nodeAt [1, 0, 1, 0] =
    .leaf source := rfl

example : (Ary.Descending.tree source child gates 4 2).nodeAt [1, 0, 1, 0, 0] =
    .none := rfl

end CslibFrontierTests.EncodedBlockTree
end

/-! ## Machines/Turing/MultiTape/BlockComputationProgram.lean -/

section
namespace CslibFrontierTests.BlockComputationProgram

open Turing MultiTapePTM.BlockComputation Cslib.Circuits Cslib.Pebbling

-- The mandatory control edge from each interval to the next.
example {k q : ℕ} (σ : MultiTapePTM.Schedule k q) {n : ℕ} (hn : n < q) :
    (program σ).dag.Adj (Descending.node q n) (Descending.node q (n + 1)) :=
  (Descending.dag_adj_node (child σ) (child_lt σ) hn).2 ⟨0, by simp [child, hn]⟩

/- A window edge. Under the one-tape schedule `380` with three intervals (rows `(2,0)`, `(0,2)`,
`(1,1)`), the third window entry of interval `3` was last provided by interval `1`, so the DAG has
the edge `1 → 3` besides the control edge `2 → 3`. -/
example :
    (program (MultiTapePTM.scheduleOfNat 1 3 380)).dag.Adj (Descending.node 3 1)
      (Descending.node 3 3) :=
  (Descending.dag_adj_node _ (child_lt _) (by decide)).2
    ⟨3, congrArg (Descending.node 3) (by rw [← ImplicitPath.child_eq]; decide)⟩

-- On one work tape, every vertex reads at most four earlier vertices.
example (σ : MultiTapePTM.Schedule 1 2) (v : Wire 1 2) :
    {u | (program σ).dag.Adj u v}.ncard ≤ 4 :=
  ncard_dag_adj_program_le σ v

/-- A pebbling evaluation whose root register holds a view validates the guessed schedule, and the
view is the true final view. -/
example {k q b s : ℕ} {State : Type} [NeZero b] (machine : MultiTapePTM k Bool State)
    (input : List Bool) (σ : MultiTapePTM.Schedule k q)
    (h : BlackPebblable (program σ).dag s (Descending.node q q))
    (r₀ : Wire 1 q → Option (View k State b)) :
    ∃ ms c, ((program σ).registerLTS (interpretation machine input b σ)
        (fun _ => some (initialView machine b)) s).MTr (∅, r₀) ms c ∧
      Descending.node q q ∈ c.1 ∧ ∀ v, c.2 (Descending.node q q) = some v →
        actualSchedule machine input b (q := q) = σ ∧ v = trueView machine input b σ q := by
  obtain ⟨ms, c, hc, hmem, hval⟩ := exists_registerLTS_value machine input b σ le_rfl h r₀
  exact ⟨ms, c, hc, hmem, fun v hv =>
    (value_final_eq_some_iff machine input b σ v).1 (hval ▸ hv)⟩

-- One pebble per vertex always suffices.
example {k q : ℕ} (σ : MultiTapePTM.Schedule k q) :
    BlackPebblable (program σ).dag (1 + q) (Descending.node q q) := by
  simpa using blackPebblable_fintypeCard (program σ).wellFounded_dag (Descending.node q q)

end CslibFrontierTests.BlockComputationProgram
end

/-! ## Machines/Turing/MultiTape/BlockTrace.lean -/

section
open Turing
namespace BlockTraceTests

/-- A one-step native machine that writes and emits zero, then halts. -/
def writeZero : MultiTapeTM 1 Bool Unit := MultiTapeTM.ofTr () fun _ _ _ =>
  { inputTape := 0
    workTapes := fun _ => (some (some false), -1)
    output := some false
    state := none }

/-- A blank native tape with negative head position and an existing output prefix. -/
def start : Cfg 1 Bool Unit [] :=
  { state := some ()
    inputPos := 0
    workTapes := fun _ _ => none
    workTapePos := fun _ => -2
    output := [true, true] }

-- The zero-radius window stores the real blank marker, not a default Boolean zero.
example : start.workWindow 0 0 0 = none := rfl
example : start.workWindow 0 0 0 ≠ some false := by decide

/-- The native write changes the scanned negative cell into a written zero. -/
theorem writtenZero : (writeZero.runFrom start 1).workTapes 0 (-2) = some false := by
  rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (show start.state = some () from rfl)]
  simp [writeZero, Action.apply, start]

example : (writeZero.runFrom start 1).workTapePos 0 = -3 := by
  rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (show start.state = some () from rfl)]
  simp [writeZero, Action.apply, start]

-- A genuinely exterior negative cell remains blank.
example : (writeZero.runFrom start 1).workTapes 0 (-4) = none := by
  have hout : (1 : ℤ) < |(-4 : ℤ) - start.workTapePos 0| := by norm_num [start]
  exact writeZero.workTapes_runFrom_eq_of_outside_window start 1 0 (-4) hout

-- New output contains no copy of the old prefix.
example : writeZero.blockEmitted start 1 = [false] := by
  unfold MultiTapeTM.blockEmitted
  rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (show start.state = some () from rfl)]
  simp [writeZero, Action.apply, start]

example : (writeZero.runFrom start 1).output = [true, true, false] := by
  rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (show start.state = some () from rfl)]
  simp [writeZero, Action.apply, start]

private theorem haltedAfterOne : (writeZero.runFrom start 1).Halted := by
  rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (show start.state = some () from rfl)]
  simp [writeZero, Action.apply, Cfg.Halted]

-- All later blocks retain the ENTIRE halted native configuration.
example (width index : ℕ) : writeZero.blockStart (writeZero.runFrom start 1) width index =
    writeZero.runFrom start 1 :=
  writeZero.blockStart_eq_of_halted _ haltedAfterOne width index

-- Zero and clipped-final cases use real native runs, not an assumed halting computation.
example : MultiTapeTM.blockDuration 10 4 2 = 2 := rfl
example : MultiTapeTM.blockDuration 10 4 3 = 0 := rfl
example (horizon index : ℕ) : MultiTapeTM.blockDuration horizon 0 index = 0 := by simp
example : writeZero.runFrom (writeZero.blockStart start 4 2)
    (MultiTapeTM.blockDuration 10 4 2) = writeZero.runFrom start 10 := by
  simpa using writeZero.runFrom_blockDuration start 10 4 2 (by decide)

-- No finite-control or halting premise: any native machine's local head stays in its window.
example {k : ℕ} {State : Type} {input : List Bool} (tm : MultiTapeTM k Bool State)
    (cfg : Cfg k Bool State input) (duration : ℕ) (tape : Fin k) :
    |(tm.runFrom cfg duration).workTapePos tape - cfg.workTapePos tape| ≤ (duration : ℤ) :=
  tm.workTapePos_runFrom_abs_sub_le cfg duration tape

-- With no work tapes the snapshot has no hidden work-tape payload.
example {State : Type} {input : List Bool} (cfg : Cfg 0 Bool State input) (radius : ℕ)
    (i : Fin 0) : cfg.workWindow radius i = fun _ => none := i.elim0

end BlockTraceTests
end

/-! ## Machines/Turing/MultiTape/ConcreteEvaluator.lean -/

section
namespace CslibFrontierTests.ConcreteEvaluator

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open Cslib.TreeEval.Ary.Packed

/-- A singleton control-state encoding. -/
abbrev code : Fin 1 ≃ Fin 1 := Equiv.refl _

/-- The computation used by the implicit tree has no work tapes and halts in one step. -/
def control : MultiTapeTM 0 Bool (Fin 1) := MultiTapeTM.ofTr 0 fun _ _ _ =>
  { inputTape := .zero, workTapes := fun _ => (none, .zero), output := none, state := none }

/-- A zero bank with paid assignment capacity and a coefficient-one root request. -/
def initial : ConcreteEvaluator.State 0 (Fin 1) :=
  .inl ⟨⟨1, 1, 0, 0, 1, 2, 8192⟩, ⟨17, 1, 13⟩, ⟨List.replicate 26 17, [], some (1, 0)⟩⟩

-- `ConcreteSupplier.encContext` preserves the exact encoded words of the former 7-tuple encoding.
example (c : ConcreteSupplier.Context) :
    ConcreteSupplier.encContext c =
      encProd encNat (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encNat encNat)))))
        (c.inputLength, c.blockWidth, c.schedule, c.horizon, c.chunkWidth, c.alphabet, c.limit) :=
  rfl

/-- Observe the physical bank only while the evaluator caller is active. -/
def observe : ConcreteEvaluator.State 0 (Fin 1) → Option (List ℕ) :=
  Sum.elim (fun q => some q.state.bank) (fun _ => none)

example : (ConcreteEvaluator.machine control code).halted
    (ConcreteEvaluator.machine control code).init = true := by decide

example : (ConcreteEvaluator.machine control code).halted initial = false := by decide

example : observe ((ConcreteEvaluator.machine control code).runFrom [true] initial 2) =
    some ([18, 18] ++ List.replicate 24 17) := by decide

example : (ConcreteEvaluator.machine control code).halted
    ((ConcreteEvaluator.machine control code).runFrom [true] initial 2) = true := by decide

example : RawController.Output.decode ⟨⟨13, 1, 17, 13, 0⟩, [18, 18] ++ List.replicate 24 17⟩ =
    [true, true] ++ List.replicate 11 false := by decide

end CslibFrontierTests.ConcreteEvaluator
end

/-! ## Machines/Turing/MultiTape/GateInterpolation.lean -/

section
namespace CslibFrontierTests.GateInterpolation

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open MultiTapePTM.BlockComputation.QueryReplay
open Cslib.TreeEval.Ary.Packed

abbrev code : Fin 1 ≃ Fin 1 := Equiv.refl _

def haltedControl : MultiTapeTM 0 Bool (Fin 1) := MultiTapeTM.ofTr 0 fun _ _ _ =>
  { inputTape := .zero, workTapes := fun _ => (none, .zero), output := none, state := none }

def params : QueryGate.Params Interpolation.Context :=
  ⟨⟨1, 1, 2, 0, 1, 0, 13⟩, ⟨17, 2, 13⟩, List.replicate 13 0, 8192⟩

/-- The named context retains the former right-nested seven-binary-register word. -/
example (N b σ i m chunk stride : ℕ) :
    Interpolation.encContext ⟨N, b, σ, i, m, chunk, stride⟩ =
      encProd encNat (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encNat encNat))))) (N, b, σ, i, m, chunk, stride) := rfl

def observe : Interpolation.State 0 (Fin 1) → Option (ℕ × ℕ) :=
  Sum.elim (fun q => some (q.counter, q.acc)) (fun _ => none)

example : (Interpolation.machine haltedControl code).halted
    (Interpolation.machine haltedControl code).init = true := by decide
example : (Interpolation.machine haltedControl code).halted
    (Interpolation.initial params) = false := by decide
example : observe ((Interpolation.machine haltedControl code).runFrom [true]
    (Interpolation.initial params) 2) = some (1, 0) := by decide
example : observe ((Interpolation.machine haltedControl code).runFrom [true]
    (Interpolation.initial params) 5) = some (2, 0) := by decide
example : (Interpolation.start (k := 0) code ⟨params, 1, 0⟩).context = ⟨1, 0⟩ := rfl

end CslibFrontierTests.GateInterpolation
end

/-! ## Machines/Turing/MultiTape/GateReply.lean -/

section
namespace CslibFrontierTests.GateReply

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open MultiTapePTM.BlockComputation.QueryReplay

/-- The singleton control-state encoding. -/
abbrev code : Fin 1 ≃ Fin 1 := Equiv.refl _

/-- A one-step reader with one work tape and the existing packed source layout. -/
def reader : MultiTapeTM 1 Bool (Fin 1) := MultiTapeTM.ofTr 0 fun _ input _ =>
  { inputTape := .pos, workTapes := fun _ => (some input, .neg), output := some true,
    state := none }

/-- Paid seven-coordinate parameters with deliberately padded raw point coordinates. -/
def params : GateVector.Params :=
  ⟨⟨⟨1, 1, 99, 99, 2, 99, 14⟩, ⟨17, 4, 28⟩, [17, 18, 33], 2 ^ 14⟩, 7⟩

-- `GateReply.encArgs` preserves the exact encoded words of the former tuple encoding.
example (a : GateReply.Args) :
    GateReply.encArgs a =
      encProd ImplicitPath.encWalkArgs GateVector.encParams (a.address, a.params) :=
  rfl

/-- Observe completed immediate replies without collapsing active interpolation states. -/
def immediate : GateReply.State 1 (Fin 1) → Option Cslib.TreeEval.Ary.Packed.RawController.Reply :=
  Sum.elim some (fun _ => none)

example : immediate (GateReply.initial reader code ⟨⟨0, 2, [4]⟩, params⟩) =
    some ⟨0, []⟩ := by decide

example : immediate (GateReply.initial reader code ⟨⟨0, 1, [0]⟩, params⟩) =
    some ⟨0, []⟩ := by decide

example : ImplicitPath.walk 1 ⟨0, 2, [1]⟩ = 0 := by decide

example : immediate (GateReply.initial reader code ⟨⟨0, 2, [1]⟩, params⟩) =
    some ⟨0, [3, 0, 0, 0, 0, 0, 0]⟩ := by decide

example : immediate (GateReply.initial reader code ⟨⟨0, 2, []⟩, params⟩) =
    none := by decide

example : GateReply.prepare 1 ⟨⟨0, 2, []⟩, params⟩ =
    ⟨⟨⟨1, 1, 0, 1, 2, 0, 14⟩, ⟨17, 4, 28⟩, [0, 1, 16], 2 ^ 14⟩, 7⟩ := rfl

example : (GateReply.machine reader code).halted
    (GateReply.initial reader code ⟨⟨0, 2, [1]⟩, params⟩) = true := by decide

end CslibFrontierTests.GateReply
end

/-! ## Machines/Turing/MultiTape/GateVector.lean -/

section
namespace CslibFrontierTests.GateVector

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open MultiTapePTM.BlockComputation.QueryReplay
open Cslib.TreeEval.Ary.Packed

/-- The singleton control-state encoding. -/
abbrev code : Fin 1 ≃ Fin 1 := Equiv.refl _

/-- A deterministic machine that halts after one transition. -/
def haltedControl : MultiTapeTM 0 Bool (Fin 1) := MultiTapeTM.ofTr 0 fun _ _ _ =>
  { inputTape := .zero, workTapes := fun _ => (none, .zero), output := none, state := none }

/-- Three requested coordinates with an empty interpolation assignment range. -/
def params : GateVector.Params :=
  ⟨⟨⟨1, 1, 2, 0, 1, 0, 13⟩, ⟨17, 2, 13⟩, List.replicate 13 0, 0⟩, 3⟩

/-- Observe completed prefixes while distinguishing an active interpolation call. -/
def observe : GateVector.State 0 (Fin 1) → Option (ℕ × List ℕ) :=
  Sum.elim (fun st => some (st.chunk, st.values)) (fun _ => none)

example : (GateVector.machine haltedControl code).halted
    (GateVector.initial ⟨params.gate, 0⟩) = true := by decide

example : (GateVector.machine haltedControl code).halted
    (GateVector.initial params) = false := by decide

example : observe ((GateVector.machine haltedControl code).runFrom [true]
    (GateVector.initial params) 2) = some (1, [0]) := by decide

example : observe ((GateVector.machine haltedControl code).runFrom [true]
    (GateVector.initial params) 6) = some (3, [0, 0, 0]) := by decide

example : (GateVector.machine haltedControl code).halted
    ((GateVector.machine haltedControl code).runFrom [true]
      (GateVector.initial params) 6) = true := by decide

-- `GateVector.encParams` and `GateVector.encCaller` preserve the exact former tuple encodings.
example (p : GateVector.Params) :
    GateVector.encParams p =
      encProd (QueryGate.encParams Interpolation.encContext) encNat (p.gate, p.count) :=
  rfl

example (s : GateVector.CallerState) :
    GateVector.encCaller s =
      encProd GateVector.encParams (encProd encNat (encList encNat))
        (s.params, s.chunk, s.values) :=
  rfl

example : GateVector.resume ⟨params, 1, [4]⟩
    (.inl ⟨params.gate, 0, 35⟩ : Interpolation.State 0 (Fin 1)) =
      ⟨params, 2, [4, 1]⟩ := rfl

example : NormalizePoint.normalize 17 [17, 18, 33] = [0, 1, 16] := by decide

example : NormalizePoint.normalize 17 [34, 0, 52, 100] = [0, 0, 1, 15] := by decide

end CslibFrontierTests.GateVector
end

/-! ## Machines/Turing/MultiTape/ImplicitBlockPath.lean -/

section
namespace CslibFrontierTests.ImplicitBlockPath

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open NativeBlockCodec

-- `ImplicitPath.encChildArgs` and `ImplicitPath.encWalkArgs` preserve the former tuple encodings.
example (a : ImplicitPath.Args) :
    ImplicitPath.encChildArgs a =
      encProd encNat (encProd encNat (encProd encNat encNat))
        (a.schedule, a.horizon, a.index, a.child) :=
  rfl

example (a : ImplicitPath.WalkArgs) :
    ImplicitPath.encWalkArgs a =
      encProd encNat (encProd encNat (encList encNat))
        (a.schedule, a.horizon, a.path) :=
  rfl

-- The nonstationary two-head schedule has rows (2,0), (0,2), (1,1).
def schedule : ℕ := 380

example : ImplicitPath.child 1 ⟨schedule, 3, 3, 0⟩ = 2 := by decide
example : ImplicitPath.child 1 ⟨schedule, 3, 3, 3⟩ = 1 := by decide
example : ImplicitPath.child 1 ⟨0, 3, 3, 1⟩ = 0 := by decide
example : ImplicitPath.child 1 ⟨schedule, 3, 4, 0⟩ = 0 := by decide
example : ImplicitPath.child 1 ⟨schedule, 3, 3, 4⟩ = 0 := by decide
example : ImplicitPath.walk 1 ⟨schedule, 3, [3, 0]⟩ = 0 := by decide
example : ImplicitPath.walk 1 ⟨schedule, 3, [0, 3]⟩ = 1 := by decide
example : ImplicitPath.walk 0 ⟨0, 4, [0, 0, 0, 0]⟩ = 0 := by decide
example : ImplicitPath.walk 1 ⟨schedule, 3, []⟩ = 3 := rfl

example : ImplicitPath.lookupIndex 1 ⟨schedule, 3, [3, 0]⟩ = some 0 := by decide
example : ImplicitPath.lookupIndex 1 ⟨schedule, 3, [0, 3]⟩ = some 1 := by decide
example : ImplicitPath.lookupIndex 1 ⟨schedule, 3, [4]⟩ = none := by decide
example : ImplicitPath.lookupIndex 1 ⟨schedule, 3, [0, 0, 0, 0]⟩ = none := by decide
example : ImplicitPath.lookupIndex 0 ⟨0, 0, []⟩ = some 0 := rfl
example : ImplicitPath.lookupIndex 0 ⟨0, 0, [0]⟩ = none := by decide

-- `InitialChunk.encArgs` preserves the exact encoded words of the former tuple encoding.
example (a : InitialChunk.Args) :
    InitialChunk.encArgs a = encProd encNat encNat (a.chunkWidth, a.chunk) :=
  rfl

example : (InitialChunk.headerWord QueryReplayGate.reader code).length = 3 := by decide
example : InitialChunk.chunk QueryReplayGate.reader code ⟨2, 0⟩ = 3 := by decide
example : InitialChunk.chunk QueryReplayGate.reader code ⟨1, 1⟩ = 1 := by decide
example : InitialChunk.chunk QueryReplayGate.reader code ⟨2, 6⟩ = 0 := by decide
example : InitialChunk.chunk QueryReplayGate.reader code ⟨1000000000, 0⟩ = 3 := by decide
example : InitialChunk.chunk QueryReplayGate.reader code ⟨1000000000, 1⟩ = 0 := by decide

end CslibFrontierTests.ImplicitBlockPath
end

/-! ## Machines/Turing/MultiTape/InitializedEvaluator.lean -/

section
namespace CslibFrontierTests.InitializedEvaluator

open Turing MultiTapeTM MultiTapePTM.BlockComputation
open Cslib.TreeEval.Ary.Packed

-- Named records retain the former binary field order and all framing bit-for-bit.
example (m : Initializer.Metadata) : Initializer.encMetadata m =
    encProd ScheduleSearch.encStartArgs encParameters (m.args, m.parameters) := rfl

example (s : Initializer.State) : Initializer.encState s =
    encProd Initializer.encMetadata (encProd encNat (encProd (encList encNat) encNat))
      (s.metadata, s.cursor, s.bank, s.limit) := rfl

/-- A small generic initializer with two child cells and four total bank cells. -/
def seed : Initializer.State := ⟨⟨⟨1, 1, 0, 0⟩, (1, 2, 2, 17)⟩, 0, [], 1⟩

example : (Initializer.machine 0).runFrom [] seed 1 =
    ⟨⟨⟨1, 1, 0, 0⟩, (1, 2, 2, 17)⟩, 1, [17], 2⟩ := by decide

example : (Initializer.machine 0).runFrom [] seed 3 =
    ⟨⟨⟨1, 1, 0, 0⟩, (1, 2, 2, 17)⟩, 3, [17, 17, 17], 4⟩ := by decide

example : (Initializer.machine 0).runFrom [] seed 4 =
    ⟨⟨⟨1, 1, 0, 0⟩, (1, 2, 2, 17)⟩, 4, [17, 17, 17, 17], 4⟩ := by decide

example : (Initializer.machine 0).halted
    ⟨⟨⟨1, 1, 0, 0⟩, (0, 0, 0, 0)⟩, 0, [], 1⟩ = true := by decide

example : Initializer.step 0 ⟨⟨⟨0, 0, 0, 0⟩, (0, 1, 0, 0)⟩, 0, [], 1⟩ =
    ⟨⟨⟨0, 0, 0, 0⟩, (0, 1, 0, 0)⟩, 1, [0], 0⟩ := by decide

/-- The singleton source-machine control encoding. -/
abbrev code : Fin 1 ≃ Fin 1 := Equiv.refl _

/-- A source machine with no work tapes. -/
def control : MultiTapeTM 0 Bool (Fin 1) := MultiTapeTM.ofTr 0 fun _ _ _ =>
  { inputTape := .zero, workTapes := fun _ => (none, .zero), output := none, state := none }

/-- Observe the physical bank only after entering the concrete evaluator caller. -/
def observe : InitializedEvaluator.State 0 (Fin 1) → Option (List ℕ) :=
  Sum.elim (fun _ => none)
    (Sum.elim (fun q => some q.state.bank) (fun _ => none))

/-- The actual selected prime for six-bit values and fan-in one. -/
theorem selected_prime : fieldModulus 1 6 = 17 := by
  rw [fieldModulus_eq_boundedFirstPrime]
  rfl

/-- Actual metadata selection agrees with the small concrete execution below. -/
theorem prepared : Initializer.prepare 0 1 ⟨1, 1, 0, 0⟩ =
    ⟨⟨⟨1, 1, 0, 0⟩, (3, 2, 8, 17)⟩, 0, [], 1⟩ := by
  simp only [Initializer.prepare, parameters]
  change (⟨⟨⟨1, 1, 0, 0⟩, (3, 2, 8, fieldModulus 1 6)⟩, 0, [], 1⟩ : Initializer.State) = _
  rw [selected_prime]

example : observe ((InitializedEvaluator.machine control code).runFrom [true]
    (InitializedEvaluator.start 0 1 ⟨1, 1, 0, 0⟩) 7) =
      some ([20] ++ List.replicate 3 17) := by
  rw [InitializedEvaluator.start, prepared]
  decide

example : (InitializedEvaluator.machine control code).halted
    ((InitializedEvaluator.machine control code).runFrom [true]
      (InitializedEvaluator.start 0 1 ⟨1, 1, 0, 0⟩) 7) = true := by
  rw [InitializedEvaluator.start, prepared]
  decide

example : RawController.Output.decode ⟨⟨6, 3, 17, 2, 0⟩, [20] ++ List.replicate 3 17⟩ =
    [true, true] ++ List.replicate 4 false := by decide

end CslibFrontierTests.InitializedEvaluator
end
