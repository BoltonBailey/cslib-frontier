/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Reader.Encode

/-!
# The Tree Evaluation read machine on tuples

The halting test, the address and the step of `Cslib.TreeEval.Reader.machine`, written on the
tuples of `Cslib.TreeEval.Reader.State.toTuple` as chains of tests on finite tags. In this form
they are built from basic functions, which is how their work space is bounded.

## Main definitions

* `Cslib.TreeEval.Reader.haltT`, `Cslib.TreeEval.Reader.addrT`, `Cslib.TreeEval.Reader.stepT`.

## Main results

* `Cslib.TreeEval.Reader.haltT_toTuple`, `Cslib.TreeEval.Reader.addrT_toTuple`,
  `Cslib.TreeEval.Reader.stepT_toTuple`: they agree with the machine.
-/

@[expose] public section

namespace Cslib.TreeEval

namespace Reader

open Iter

namespace Tuple

/-- A state record with a replaced unpacked control state. -/
abbrev withCtl (x : Tuple) (c : CtlTuple) : Tuple := { x with ctl := c }

/-- A state record with replaced registers, stack, mode, and unpacked control state. -/
abbrev «with» (x : Tuple) (R : Regs) (st : List Frame) (m : Mode) (c : CtlTuple) : Tuple :=
  { x with regs := R, stack := st, mode := m, ctl := c }

end Tuple

/-- The control record of `run`. -/
abbrev runCtl : CtlTuple := ⟨3, 0, 0, []⟩

/-- The offset in the encoding of the node at the path of a stack. -/
def offsetT (x : Tuple) (st : List Frame) : ℕ :=
  x.ell + x.height + 2 + pathOffset x.ell x.height (path st)

/-- The halting test on unpacked state records. -/
def haltT (x : Tuple) : Bool := decide (x.ctl.tag = 6)

/-- The address on unpacked state records. -/
def addrT (x : Tuple) : Option ℕ :=
  if x.ctl.tag = 0 then some x.ctl.n₁
  else if x.ctl.tag = 1 then some (x.ell + 1 + x.ctl.n₁)
  else if x.ctl.tag = 4 then some (offsetT x x.stack + x.ctl.n₁)
  else if x.ctl.tag = 5 then some (offsetT x x.stack.tail + x.ctl.n₁)
  else none

/-- Whether a mode is a call. -/
def _root_.Cslib.TreeEval.Iter.Mode.isCall : Mode → Bool
  | .call _ _ => true
  | .ret => false

/-- The sign of a call. -/
def _root_.Cslib.TreeEval.Iter.Mode.neg : Mode → Bool
  | .call neg _ => neg
  | .ret => false

/-- The target of a call. -/
def _root_.Cslib.TreeEval.Iter.Mode.target : Mode → Fin 3
  | .call _ t => t
  | .ret => 0

/-- The default frame, standing for the top of an empty stack. -/
abbrev dfr : Frame := ⟨0, 0, false, 0⟩

/-- The steps of the iterative procedure on unpacked state records. -/
def runStepT (x : Tuple) : Tuple × List Bool :=
  let fr := x.stack.headD dfr
  let st := x.stack.tail
  let t := x.mode.target
  if x.mode.isCall then
    if x.stack.length = x.height then (x.withCtl ⟨4, 0, 0, []⟩, [])
    else (x.with (x.regs.scale x.p (t + 1) (unitVal 0)) (⟨0, 0, x.mode.neg, t⟩ :: x.stack)
      (.call false (t + 1)) runCtl, [])
  else if x.stack.isEmpty then (x.withCtl ⟨6, 0, 0, []⟩, (x.regs.get 2).map (· == 1))
  else if fr.phase = 0 then
    (x.with (x.regs.scale x.p (fr.target + 2) (unitVal fr.round)) ({ fr with phase := 1 } :: st)
      (.call false (fr.target + 2)) runCtl, [])
  else if fr.phase = 1 then (x.withCtl ⟨5, 0, 0, List.replicate x.ell 0⟩, [])
  else if fr.phase = 2 then
    (x.with (x.regs.scale x.p (fr.target + 1) (unitInv x.p fr.round)) ({ fr with phase := 3 } :: st)
      (.call true (fr.target + 2)) runCtl, [])
  else if fr.round + 1 < x.p - 1 then
    (x.with ((x.regs.scale x.p (fr.target + 2) (unitInv x.p fr.round)).scale x.p (fr.target + 1)
      (unitVal (fr.round + 1))) (⟨fr.round + 1, 0, fr.neg, fr.target⟩ :: st)
      (.call false (fr.target + 1)) runCtl, [])
  else (x.with (x.regs.scale x.p (fr.target + 2) (unitInv x.p fr.round)) st .ret runCtl, [])

/-- The step on unpacked state records, given the bit read. -/
def stepT (y : Tuple × Bool) : Tuple × List Bool :=
  let x := y.1
  let b := y.2
  let fr := x.stack.headD dfr
  if x.ctl.tag = 0 then
    if b then (x.withCtl ⟨0, x.ctl.n₁ + 1, 0, []⟩, [])
    else ({ x with ell := x.ctl.n₁, ctl := ⟨1, 0, 0, []⟩ }, [])
  else if x.ctl.tag = 1 then
    if b then (x.withCtl ⟨1, x.ctl.n₁ + 1, 0, []⟩, [])
    else ({ x with height := x.ctl.n₁, ctl := ⟨2, 2 * x.ell + 2, 2, []⟩ }, [])
  else if x.ctl.tag = 2 then
    if x.ctl.n₂ < x.ctl.n₁ then
      if x.ctl.n₁ % x.ctl.n₂ = 0 then (x.withCtl ⟨2, x.ctl.n₁ + 1, 2, []⟩, [])
      else (x.withCtl ⟨2, x.ctl.n₁, x.ctl.n₂ + 1, []⟩, [])
    else
      ({ x with
          p := x.ctl.n₁
          regs := (List.replicate x.ell 0, List.replicate x.ell 0, List.replicate x.ell 0)
          stack := []
          mode := .call false 2
          ctl := runCtl }, [])
  else if x.ctl.tag = 3 then runStepT x
  else if x.ctl.tag = 4 then
    if x.mode.isCall then
      if x.ctl.n₁ < x.ell then
        (x.with (x.regs.set x.mode.target (modifyAt (x.regs.get x.mode.target) x.ctl.n₁
          (addMod x.p (if b then sgnVal x.p x.mode.neg else 0)))) x.stack x.mode
          ⟨4, x.ctl.n₁ + 1, 0, []⟩, [])
      else (x.with x.regs x.stack .ret runCtl, [])
    else (x, [])
  else if x.ctl.tag = 5 then
    if x.stack.isEmpty then (x, [])
    else if x.ctl.n₁ < tableLength x.ell then
      if b then
        (x.withCtl ⟨5, x.ctl.n₁ + 1, 0, modifyAt x.ctl.acc (x.ctl.n₁ % x.ell) (addMod x.p
          (weight x.p x.ell (x.ctl.n₁ / x.ell) (x.regs.get (fr.target + 1))
            (x.regs.get (fr.target + 2))))⟩, [])
      else (x.withCtl ⟨5, x.ctl.n₁ + 1, 0, x.ctl.acc⟩, [])
    else (x.with (subtractSums x.p (sgnVal x.p fr.neg) fr.target x.ctl.acc x.regs)
      ({ fr with phase := 2 } :: x.stack.tail) (.call true (fr.target + 1)) runCtl, [])
  else (x, [])

/-- On the unpacked record of a state, `haltT` is the halting test of `machine`. -/
theorem haltT_toTuple (s : State) : haltT s.toTuple = machine.halt s := by
  obtain ⟨_, _, _, _, _, _, c⟩ := s
  cases c <;> rfl

/-- On the unpacked record of a state, `addrT` is the address `addr` of the state. -/
theorem addrT_toTuple (s : State) : addrT s.toTuple = addr s := by
  obtain ⟨_, _, _, _, _, _, c⟩ := s
  cases c <;> rfl

/-- On the unpacked record of a state, `stepT` is the step of `machine`: it gives the unpacked
record of the next state and the same output. -/
theorem stepT_toTuple (s : State) (b : Bool) :
    stepT (s.toTuple, b) = ((machine.step s b).1.toTuple, (machine.step s b).2) := by
  obtain ⟨e, h, p, R, st, m, c⟩ := s
  cases c with
  | hdrLength n => cases b <;> rfl
  | hdrHeight n => cases b <;> rfl
  | prime q d =>
    by_cases h₁ : d < q <;> by_cases h₂ : q % d = 0 <;>
      simp [Tuple.withCtl, stepT, machine, step, State.toTuple, Ctl.toTuple, h₁, h₂]
  | run =>
    rcases m with ⟨neg, t⟩ | _
    · by_cases h₁ : st.length = h <;>
        simp [Tuple.withCtl, Mode.isCall, Mode.target, Mode.neg, stepT, runStepT, machine, step,
          runStep, State.toTuple, Ctl.toTuple, h₁]
    · rcases st with _ | ⟨⟨j, ph, ng, tg⟩, st⟩
      · rfl
      · fin_cases ph <;> try rfl
        by_cases h₁ : j + 1 < p - 1 <;>
          simp [Mode.isCall, stepT, runStepT, machine, step, runStep, State.toTuple, Ctl.toTuple,
            h₁]
  | leaf i =>
    rcases m with ⟨neg, t⟩ | _
    · by_cases h₁ : i < e <;> cases b <;>
        simp [Mode.isCall, Mode.target, Mode.neg, stepT, machine, step, State.toTuple, Ctl.toTuple,
          h₁]
    · rfl
  | scan k acc =>
    rcases st with _ | ⟨fr, st⟩
    · rfl
    · by_cases h₁ : k < tableLength e <;> cases b <;>
        simp [Tuple.withCtl, stepT, machine, step, State.toTuple, Ctl.toTuple, h₁]
  | done => rfl

end Reader

end Cslib.TreeEval
