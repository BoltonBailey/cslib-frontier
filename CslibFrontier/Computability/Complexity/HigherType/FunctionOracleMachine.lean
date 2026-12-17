/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.HigherType.SecondOrderPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Deterministic function-oracle machines with output-length-dependent costs

This module formalizes deterministic function-oracle machines querying total type-1 oracles
`f : ℕ → ℕ` with output-length-dependent query costs, following the Kapron–Cook [KapronCook1996]
and Kawamura–Cook [KawamuraCook2012] machine model for type-2 polynomial-time feasibility. Each
machine `Cslib.Complexity.HigherType.FunctionOracleMachine` carries a binary-encoded state space
`State` whose initialization, transition, and oracle-resumption maps are certified polynomial-time
multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`).

During execution, internal transitions charge current and successor encoding lengths, and every
oracle query `arg` returning `ans = f arg` incurs the output-length-dependent charge `ans.size + 1`
together with the query and state encoding lengths. This operational cost model is bounded within a
second-order polynomial `Cslib.Complexity.HigherType.SecondOrderPoly` evaluated at `(|f|, |x|)` and
implies a second-order polynomial upper bound on the summed macro-step multi-tape Turing subroutine
execution time (for certified `Turing.MultiTapeTM` realizations extracted from `init_poly`,
`step_poly`, and `resume_poly`) plus query-writing, inter-subroutine tape-copying, and
output-length-dependent oracle charges
(`FunctionOracleMachine.ComputesInCost.exists_turingTime_secondOrderPoly`). Compiling a
`FunctionOracleMachine` into a single canonical `Turing.MultiTapeMachine` and proving a two-way
equivalence with arbitrary multi-tape oracle Turing machines are outside the scope of this module.

## Main definitions

* `Cslib.Complexity.HigherType.OracleAction`, `Cslib.Complexity.HigherType.encOracleAction`:
  transition outcomes (halt, internal step, oracle query) and their binary encoding.
* `Cslib.Complexity.HigherType.FunctionOracleMachine`: deterministic function-oracle machines with
  polynomial-time multi-tape Turing certificates.
* `Cslib.Complexity.HigherType.RunState`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.stepRunState`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.runFrom`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.run`: clocked operational execution.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.ComputesInCost`: type-2 computation within a
  second-order polynomial cost bound `P(|f|, |x|)`.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.turingInitCharge`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.turingStepCharge`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.turingCostFrom`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.turingTotalCost`: initialization,
  single-transition, and summed macro-step multi-tape Turing subroutine costs plus query-writing,
  inter-subroutine tape-copying, and output-length-dependent oracle charges along a run.

## Main results

* `Cslib.Complexity.HigherType.computableInPolyTime_oracleAction_elim`: polynomial-time case
  elimination on `OracleAction` preserving a captured context.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.computesInCost_iff_run_at_bound`: running with
  fuel `P(|f|, |x|)` suffices to halt within the same cost bound.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.ComputesInCost.dynamic_bound`: dynamic
  first-order polynomial cost bound in terms of the maximum oracle answer length seen so far.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.cost_le_turingTotalCost`,
  `Cslib.Complexity.HigherType.FunctionOracleMachine.turingTotalCost_eq_of_halted`: domination of
  operational run cost by macro-step subroutine cost and stabilization after halting.
* `Cslib.Complexity.HigherType.FunctionOracleMachine.ComputesInCost`:
  certified `Turing.MultiTapeTM` time/space bounds from `init_poly`, `step_poly`, and `resume_poly`
  whose total macro-step subroutine cost dominates the operational cost and is bounded above by an
  explicit `SecondOrderPoly` (`exists_turingTime_secondOrderPoly`).

## References

* [B. M. Kapron and S. A. Cook, *A New Characterization of Type-2 Feasibility*][KapronCook1996]
* [A. Kawamura and S. A. Cook, *Complexity Theory for Operators in Analysis*][KawamuraCook2012]
-/

public section

namespace Cslib.Complexity.HigherType

open Turing Turing.MultiTapeTM

/-- Transition outcome of a deterministic function-oracle machine. -/
inductive OracleAction (State : Type) where
  /-- Halt and output a natural number. -/
  | halt (output : ℕ)
  /-- Perform an internal transition to `next`. -/
  | compute (next : State)
  /-- Query the oracle on `arg` and suspend in state `resume` until the reply arrives. -/
  | query (arg : ℕ) (resume : State)
  deriving DecidableEq

/-- Binary encoding of `OracleAction State` via its tagged-sum representation
`ℕ ⊕ (State ⊕ (ℕ × State))`: `.halt out` encodes as `false :: encNat out`, `.compute next` as
`true :: false :: encState next`, and `.query arg r` as
`true :: true :: encProd encNat encState (arg, r)`. -/
@[expose] def encOracleAction {State : Type} (encState : State ↪ List Bool) :
    OracleAction State ↪ List Bool where
  toFun
    | .halt out => false :: encNat out
    | .compute next => true :: false :: encState next
    | .query arg r => true :: true :: encProd encNat encState (arg, r)
  inj' a b h := by
    cases a <;> cases b <;> simp_all

@[simp]
theorem encOracleAction_halt {State : Type} (encState : State ↪ List Bool) (out : ℕ) :
    encOracleAction encState (.halt out) = false :: encNat out := rfl

@[simp]
theorem encOracleAction_compute {State : Type} (encState : State ↪ List Bool) (next : State) :
    encOracleAction encState (.compute next) = true :: false :: encState next := rfl

@[simp]
theorem encOracleAction_query {State : Type} (encState : State ↪ List Bool) (arg : ℕ)
    (r : State) :
    encOracleAction encState (.query arg r) =
      true :: true :: encProd encNat encState (arg, r) := rfl

/-- Sum representation of `OracleAction State` used for polynomial-time encoding proofs. -/
private def OracleAction.toSum {State : Type} : OracleAction State → ℕ ⊕ (State ⊕ (ℕ × State))
  | .halt out => .inl out
  | .compute next => .inr (.inl next)
  | .query arg r => .inr (.inr (arg, r))

/-- Inverse of `OracleAction.toSum`. -/
private def OracleAction.ofSum {State : Type} : ℕ ⊕ (State ⊕ (ℕ × State)) → OracleAction State
  | .inl out => .halt out
  | .inr (.inl next) => .compute next
  | .inr (.inr (arg, r)) => .query arg r

private theorem computableInPolyTime_oracleAction_toSum {State : Type}
    (encState : State ↪ List Bool) :
    ComputableInPolyTime (OracleAction.toSum (State := State))
      (encOracleAction encState) (encSum encNat (encSum encState (encProd encNat encState))) :=
  ComputableInPolyTime.of_eq fun a => by cases a <;> rfl

private theorem computableInPolyTime_oracleAction_ofSum {State : Type}
    (encState : State ↪ List Bool) :
    ComputableInPolyTime (OracleAction.ofSum (State := State))
      (encSum encNat (encSum encState (encProd encNat encState))) (encOracleAction encState) :=
  ComputableInPolyTime.of_eq fun x => by rcases x with _ | _ | ⟨_, _⟩ <;> rfl

theorem computableInPolyTime_oracleAction_halt {α State : Type} {encIn : α ↪ List Bool}
    {encState : State ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a => OracleAction.halt (State := State) (f a))
      encIn (encOracleAction encState) :=
  (computableInPolyTime_oracleAction_ofSum encState).comp
    ((ComputableInPolyTime.sumInl encNat (encSum encState (encProd encNat encState))).comp hf)

theorem computableInPolyTime_oracleAction_compute {α State : Type} {encIn : α ↪ List Bool}
    {encState : State ↪ List Bool} {f : α → State}
    (hf : ComputableInPolyTime f encIn encState) :
    ComputableInPolyTime (fun a => OracleAction.compute (f a))
      encIn (encOracleAction encState) :=
  (computableInPolyTime_oracleAction_ofSum encState).comp
    (g := fun a => Sum.inr (Sum.inl (f a))) (by polytime)

theorem computableInPolyTime_oracleAction_query {α State : Type} {encIn : α ↪ List Bool}
    {encState : State ↪ List Bool} {arg : α → ℕ} {res : α → State}
    (harg : ComputableInPolyTime arg encIn encNat)
    (hres : ComputableInPolyTime res encIn encState) :
    ComputableInPolyTime (fun a => OracleAction.query (arg a) (res a))
      encIn (encOracleAction encState) :=
  (computableInPolyTime_oracleAction_ofSum encState).comp
    (g := fun a => Sum.inr (Sum.inr (arg a, res a))) (by polytime)

/-- Eliminate a computed `OracleAction State` while retaining a captured input `γ` in polynomial
time. -/
theorem computableInPolyTime_oracleAction_elim {γ State δ : Type}
    {encIn : γ ↪ List Bool} {encState : State ↪ List Bool} {encOut : δ ↪ List Bool}
    {act : γ → OracleAction State}
    {onHalt : γ → ℕ → δ} {onCompute : γ → State → δ} {onQuery : γ → ℕ → State → δ}
    (hact : ComputableInPolyTime act encIn (encOracleAction encState))
    (hhalt : ComputableInPolyTime (fun p : γ × ℕ => onHalt p.1 p.2)
      (encProd encIn encNat) encOut)
    (hcomp : ComputableInPolyTime (fun p : γ × State => onCompute p.1 p.2)
      (encProd encIn encState) encOut)
    (hquery : ComputableInPolyTime (fun p : γ × (ℕ × State) => onQuery p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encNat encState)) encOut) :
    ComputableInPolyTime
      (fun g => match act g with
        | .halt out => onHalt g out
        | .compute next => onCompute g next
        | .query q r => onQuery g q r)
      encIn encOut := by
  have hsum := (computableInPolyTime_oracleAction_toSum encState).comp hact
  let rightFn : γ → State ⊕ (ℕ × State) → δ :=
    fun g s => s.elim (onCompute g) (fun qr => onQuery g qr.1 qr.2)
  have hinner : ComputableInPolyTime (fun p : γ × (State ⊕ (ℕ × State)) => rightFn p.1 p.2)
      (encProd encIn (encSum encState (encProd encNat encState))) encOut :=
    ComputableInPolyTime.sumElimSnd
      (left := onCompute) (right := fun g (qr : ℕ × State) => onQuery g qr.1 qr.2) hcomp hquery
  have houter := ComputableInPolyTime.sumElimWithInput
    (left := onHalt) (right := rightFn) hsum hhalt hinner
  refine houter.of_enc_eq fun g => ?_
  cases h : act g <;>
    simp only [Function.comp_def, h, rightFn, OracleAction.toSum, Sum.elim_inl, Sum.elim_inr]

/-- A deterministic function-oracle machine querying a total oracle `f : ℕ → ℕ` [KapronCook1996],
[KawamuraCook2012]. Its initialization, transition, and oracle-resumption functions are certified
polynomial-time multi-tape Turing machines over `encState`. -/
structure FunctionOracleMachine (State : Type) where
  /-- Binary encoding of machine configurations. -/
  encState : State ↪ List Bool
  /-- Map an input `x : ℕ` to the initial machine state. -/
  init : ℕ → State
  /-- Deterministic transition from a state: halt, internal step, or oracle query. -/
  step : State → OracleAction State
  /-- Incorporate an oracle answer `ans : ℕ` into a suspended state `resume`. -/
  resume : State → ℕ → State
  /-- Polynomial-time multi-tape Turing certificate for `init`. -/
  init_poly : ComputableInPolyTime init encNat encState
  /-- Polynomial-time multi-tape Turing certificate for `step`. -/
  step_poly : ComputableInPolyTime step encState (encOracleAction encState)
  /-- Polynomial-time multi-tape Turing certificate for `resume`. -/
  resume_poly : ComputableInPolyTime (fun p : State × ℕ => resume p.1 p.2)
    (encProd encState encNat) encState

/-- Execution trace record of a `FunctionOracleMachine`: active state or halted output, transition
count, accumulated operational cost, and chronological list of oracle queries issued. -/
structure RunState (State : Type) where
  /-- Active machine state (`Sum.inl s`) or halted output value (`Sum.inr out`). -/
  current : State ⊕ ℕ
  /-- Number of machine transitions executed so far. -/
  steps : ℕ
  /-- Accumulated operational cost (charging state/query sizes and `(f q).size + 1` per query). -/
  cost : ℕ
  /-- Chronological list of oracle queries issued so far. -/
  queries : List ℕ
  deriving DecidableEq

namespace FunctionOracleMachine

variable {State : Type}

/-- Initial execution state of `M` on input `x`, charging `x.size + |init x| + 1`. -/
@[expose] def initialRunState (M : FunctionOracleMachine State) (x : ℕ) : RunState State :=
  { current := .inl (M.init x)
    steps := 0
    cost := x.size + (M.encState (M.init x)).length + 1
    queries := [] }

/-- Execute one transition of `M` with oracle `f`. Ordinary steps charge state and successor
lengths; oracle queries `q` additionally incur the output-length-dependent charge `(f q).size + 1`
plus the resumed state length [KapronCook1996]. Halted configurations are fixed points. -/
@[expose] def stepRunState (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : RunState State :=
  match rs.current with
  | .inr _ => rs
  | .inl s =>
    let slen := (M.encState s).length
    match M.step s with
    | .halt out =>
      { current := .inr out
        steps := rs.steps + 1
        cost := rs.cost + slen + out.size + 1
        queries := rs.queries }
    | .compute next =>
      { current := .inl next
        steps := rs.steps + 1
        cost := rs.cost + slen + (M.encState next).length + 1
        queries := rs.queries }
    | .query arg r =>
      let ans := f arg
      let next := M.resume r ans
      { current := .inl next
        steps := rs.steps + 1
        cost := rs.cost + slen + arg.size + (M.encState r).length + ans.size +
          (M.encState next).length + 1
        queries := rs.queries ++ [arg] }

/-- Run `M` against oracle `f` for `fuel` steps starting from `rs`. -/
@[expose] def runFrom (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel : ℕ)
    (rs : RunState State) : RunState State :=
  (M.stepRunState f)^[fuel] rs

/-- Run `M` against oracle `f` on input `x` for `fuel` steps. -/
@[expose] def run (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel x : ℕ) : RunState State :=
  M.runFrom f fuel (M.initialRunState x)

@[simp]
theorem runFrom_zero (M : FunctionOracleMachine State) (f : ℕ → ℕ) (rs : RunState State) :
    M.runFrom f 0 rs = rs := by rfl

theorem runFrom_succ (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel : ℕ)
    (rs : RunState State) :
    M.runFrom f (fuel + 1) rs = M.stepRunState f (M.runFrom f fuel rs) := by
  simp only [runFrom, Function.iterate_succ_apply']

theorem runFrom_succ' (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel : ℕ)
    (rs : RunState State) :
    M.runFrom f (fuel + 1) rs = M.runFrom f fuel (M.stepRunState f rs) := by
  simp only [runFrom, Function.iterate_succ_apply]

theorem runFrom_add (M : FunctionOracleMachine State) (f : ℕ → ℕ) (a b : ℕ)
    (rs : RunState State) :
    M.runFrom f (a + b) rs = M.runFrom f b (M.runFrom f a rs) := by
  rw [runFrom, runFrom, runFrom, Nat.add_comm, Function.iterate_add_apply]

theorem run_succ (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel x : ℕ) :
    M.run f (fuel + 1) x = M.stepRunState f (M.run f fuel x) :=
  M.runFrom_succ f fuel (M.initialRunState x)

@[simp]
theorem stepRunState_halted (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {rs : RunState State} {out : ℕ} (h : rs.current = .inr out) :
    M.stepRunState f rs = rs := by
  simp only [stepRunState, h]

theorem stepRunState_halt (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {rs : RunState State} {s : State} {out : ℕ}
    (hcur : rs.current = .inl s) (hact : M.step s = .halt out) :
    M.stepRunState f rs =
      { current := .inr out
        steps := rs.steps + 1
        cost := rs.cost + (M.encState s).length + out.size + 1
        queries := rs.queries } := by
  simp only [stepRunState, hcur, hact]

theorem stepRunState_compute (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {rs : RunState State} {s next : State}
    (hcur : rs.current = .inl s) (hact : M.step s = .compute next) :
    M.stepRunState f rs =
      { current := .inl next
        steps := rs.steps + 1
        cost := rs.cost + (M.encState s).length + (M.encState next).length + 1
        queries := rs.queries } := by
  simp only [stepRunState, hcur, hact]

theorem stepRunState_query (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {rs : RunState State} {s r : State} {arg : ℕ}
    (hcur : rs.current = .inl s) (hact : M.step s = .query arg r) :
    M.stepRunState f rs =
      { current := .inl (M.resume r (f arg))
        steps := rs.steps + 1
        cost := rs.cost + (M.encState s).length + arg.size + (M.encState r).length +
          (f arg).size + (M.encState (M.resume r (f arg))).length + 1
        queries := rs.queries ++ [arg] } := by
  simp only [stepRunState, hcur, hact]

theorem runFrom_halted (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel : ℕ)
    {rs : RunState State} {out : ℕ} (h : rs.current = .inr out) :
    M.runFrom f fuel rs = rs := by
  induction fuel with
  | zero => rfl
  | succ k ih => rw [runFrom_succ, ih, stepRunState_halted M f h]

theorem run_eq_of_halted (M : FunctionOracleMachine State) (f : ℕ → ℕ) {x fuel₁ fuel₂ out : ℕ}
    (h₁ : (M.run f fuel₁ x).current = .inr out) (hle : fuel₁ ≤ fuel₂) :
    M.run f fuel₂ x = M.run f fuel₁ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [run, runFrom_add, ← run, runFrom_halted M f k h₁]

theorem cost_le_stepRunState (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : rs.cost ≤ (M.stepRunState f rs).cost := by
  cases hcur : rs.current with
  | inr _ => rw [stepRunState_halted M f hcur]
  | inl s =>
    cases hact : M.step s <;> simp only [stepRunState, hcur, hact] <;> omega

theorem cost_mono_runFrom (M : FunctionOracleMachine State) (f : ℕ → ℕ) {a b : ℕ}
    (hab : a ≤ b) (rs : RunState State) :
    (M.runFrom f a rs).cost ≤ (M.runFrom f b rs).cost := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact le_rfl
  | succ _ ih =>
    rw [← Nat.add_assoc, runFrom_succ]
    exact ih.trans (cost_le_stepRunState M f _)

private theorem queries_prefix_stepRunState (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : rs.queries <+: (M.stepRunState f rs).queries := by
  cases hcur : rs.current with
  | inr _ => rw [stepRunState_halted M f hcur]
  | inl s =>
    cases hact : M.step s with
    | halt _ => rw [stepRunState_halt M f hcur hact]
    | compute _ => rw [stepRunState_compute M f hcur hact]
    | query _ _ => rw [stepRunState_query M f hcur hact]; exact List.prefix_append _ _

private theorem queries_prefix_runFrom (M : FunctionOracleMachine State) (f : ℕ → ℕ) {a b : ℕ}
    (hab : a ≤ b) (rs : RunState State) :
    (M.runFrom f a rs).queries <+: (M.runFrom f b rs).queries := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => exact List.prefix_refl _
  | succ _ ih =>
    rw [← Nat.add_assoc, runFrom_succ]
    exact ih.trans (queries_prefix_stepRunState M f _)

/-- Operational cost invariants preserved across every step of `M.run f fuel x`. -/
private structure CostInvariant (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    (rs : RunState State) : Prop where
  /-- Current active state or halted output has bit-length at most `rs.cost`. -/
  current_le : rs.current.elim (fun s => (M.encState s).length) Nat.size ≤ rs.cost
  /-- `rs.steps + 1 ≤ rs.cost`. -/
  steps_le : rs.steps + 1 ≤ rs.cost
  /-- Every query issued so far has bit-length at most `rs.cost`. -/
  query_size_le : ∀ q ∈ rs.queries, q.size ≤ rs.cost
  /-- Sum of output-length-dependent query costs `(f q).size + 1` is at most `rs.cost`. -/
  sum_answer_costs_le : (rs.queries.map fun q => (f q).size + 1).sum ≤ rs.cost
  /-- Number of queries is at most the number of transitions. -/
  queries_length_le : rs.queries.length ≤ rs.steps

private theorem costInvariant_initial (M : FunctionOracleMachine State) (f : ℕ → ℕ) (x : ℕ) :
    M.CostInvariant f (M.initialRunState x) where
  current_le := by simp only [initialRunState, Sum.elim_inl]; omega
  steps_le := by simp only [initialRunState]; omega
  query_size_le := by simp [initialRunState]
  sum_answer_costs_le := by simp [initialRunState]
  queries_length_le := by simp [initialRunState]

private theorem costInvariant_nonquery {M : FunctionOracleMachine State} {f : ℕ → ℕ}
    {rs : RunState State} (h : M.CostInvariant f rs) (cur : State ⊕ ℕ) (extra : ℕ)
    (hcur : cur.elim (fun s => (M.encState s).length) Nat.size ≤ rs.cost + extra + 1) :
    M.CostInvariant f
      { current := cur, steps := rs.steps + 1, cost := rs.cost + extra + 1,
        queries := rs.queries } :=
  ⟨hcur, Nat.succ_le_succ (h.steps_le.trans (Nat.le_add_right _ _)),
    fun q hq => (h.query_size_le q hq).trans (by dsimp only; omega),
    h.sum_answer_costs_le.trans (by dsimp only; omega),
    h.queries_length_le.trans (Nat.le_succ _)⟩

private theorem CostInvariant.step {M : FunctionOracleMachine State} {f : ℕ → ℕ}
    {rs : RunState State} (h : M.CostInvariant f rs) :
    M.CostInvariant f (M.stepRunState f rs) := by
  cases hcur : rs.current with
  | inr _ =>
    rw [stepRunState_halted M f hcur]
    exact h
  | inl s =>
    cases hact : M.step s with
    | halt out =>
      rw [stepRunState_halt M f hcur hact]
      simpa only [Nat.add_assoc] using
        costInvariant_nonquery h (.inr out) ((M.encState s).length + out.size)
          (by simp only [Sum.elim_inr]; omega)
    | compute next =>
      rw [stepRunState_compute M f hcur hact]
      simpa only [Nat.add_assoc] using
        costInvariant_nonquery h (.inl next) ((M.encState s).length + (M.encState next).length)
          (by simp only [Sum.elim_inl]; omega)
    | query arg r =>
      rw [stepRunState_query M f hcur hact]
      refine ⟨by simp only [Sum.elim_inl]; omega,
        by dsimp only; have := h.steps_le; omega, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact (h.query_size_le q hq).trans (by dsimp only; omega)
        · rw [List.mem_singleton.mp hq]; dsimp only; omega
      · simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have := h.sum_answer_costs_le
        omega
      · simp only [List.length_append, List.length_singleton]
        exact Nat.succ_le_succ h.queries_length_le

private theorem costInvariant_run (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel x : ℕ) :
    M.CostInvariant f (M.run f fuel x) := by
  induction fuel with
  | zero => exact costInvariant_initial M f x
  | succ _ ih => rw [run_succ]; exact ih.step

theorem steps_run_eq_of_not_halted (M : FunctionOracleMachine State) (f : ℕ → ℕ)
    {fuel x : ℕ} (h : (M.run f fuel x).current.isLeft) :
    (M.run f fuel x).steps = fuel := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    cases hcur : (M.run f k x).current with
    | inr _ =>
      rw [run_succ, stepRunState_halted M f hcur, hcur] at h
      simp at h
    | inl s =>
      have hk : (M.run f k x).steps = k := ih (by simp [hcur])
      rw [run_succ]
      cases hact : M.step s <;> simp only [stepRunState, hcur, hact, hk]

theorem output_size_le_cost (M : FunctionOracleMachine State) (f : ℕ → ℕ) {fuel x out : ℕ}
    (h : (M.run f fuel x).current = .inr out) : out.size ≤ (M.run f fuel x).cost := by
  simpa only [h, Sum.elim_inr] using (M.costInvariant_run f fuel x).current_le

theorem state_length_le_cost (M : FunctionOracleMachine State) (f : ℕ → ℕ) {fuel x : ℕ}
    {s : State} (h : (M.run f fuel x).current = .inl s) :
    (M.encState s).length ≤ (M.run f fuel x).cost := by
  simpa only [h, Sum.elim_inl] using (M.costInvariant_run f fuel x).current_le

theorem steps_succ_le_cost (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel x : ℕ) :
    (M.run f fuel x).steps + 1 ≤ (M.run f fuel x).cost :=
  (M.costInvariant_run f fuel x).steps_le

theorem queries_length_le_cost (M : FunctionOracleMachine State) (f : ℕ → ℕ) (fuel x : ℕ) :
    (M.run f fuel x).queries.length ≤ (M.run f fuel x).cost := by
  have h := M.costInvariant_run f fuel x
  have := h.queries_length_le
  have := h.steps_le
  omega

/-- **Oracle locality**: if `g` agrees with `f` on every query issued during `M.runFrom f fuel rs`,
then executing `M` against `g` produces the exact same trace, cost, query list, and output. -/
private theorem runFrom_congr (M : FunctionOracleMachine State) {f g : ℕ → ℕ} {fuel : ℕ}
    {rs : RunState State} (h : ∀ q ∈ (M.runFrom f fuel rs).queries, g q = f q) :
    M.runFrom g fuel rs = M.runFrom f fuel rs := by
  induction fuel generalizing rs with
  | zero => rfl
  | succ k ih =>
    rw [runFrom_succ', runFrom_succ']
    have hstep : M.stepRunState g rs = M.stepRunState f rs := by
      cases hcur : rs.current with
      | inr _ => rw [stepRunState_halted M g hcur, stepRunState_halted M f hcur]
      | inl s =>
        cases hact : M.step s with
        | halt _ => rw [stepRunState_halt M g hcur hact, stepRunState_halt M f hcur hact]
        | compute _ =>
          rw [stepRunState_compute M g hcur hact, stepRunState_compute M f hcur hact]
        | query arg r =>
          rw [stepRunState_query M g hcur hact, stepRunState_query M f hcur hact]
          have hmem : arg ∈ (M.stepRunState f rs).queries := by
            rw [stepRunState_query M f hcur hact]
            simp only [List.mem_append, List.mem_singleton, or_true]
          have hpref := M.queries_prefix_runFrom f (Nat.zero_le k) (M.stepRunState f rs)
          have harg : arg ∈ (M.runFrom f (k + 1) rs).queries := by
            rw [runFrom_succ']
            exact hpref.subset hmem
          rw [h arg harg]
    rw [hstep]
    exact ih fun q hq => h q (by rwa [runFrom_succ'])

/-- `M` computes the type-2 functional `Φ` within second-order polynomial cost bound `P`
[KapronCook1996]: for every oracle `f : ℕ → ℕ` and input `x : ℕ`, `M` halts with `Φ f x` at total
operational cost at most `P.eval (oracleLength f) x.size`. -/
@[expose] def ComputesInCost (M : FunctionOracleMachine State) (Φ : (ℕ → ℕ) → ℕ → ℕ)
    (P : SecondOrderPoly) : Prop :=
  ∀ f x, ∃ fuel,
    (M.run f fuel x).current = .inr (Φ f x) ∧
    (M.run f fuel x).cost ≤ P.eval (oracleLength f) x.size

/-- Running `M` with fuel equal to the cost bound `P.eval (oracleLength f) x.size` suffices to
halt with `Φ f x` and the same cost bound. -/
theorem computesInCost_iff_run_at_bound (M : FunctionOracleMachine State)
    (Φ : (ℕ → ℕ) → ℕ → ℕ) (P : SecondOrderPoly) :
    M.ComputesInCost Φ P ↔
      ∀ f x,
        let B := P.eval (oracleLength f) x.size
        (M.run f B x).current = .inr (Φ f x) ∧ (M.run f B x).cost ≤ B := by
  refine ⟨fun h f x => ?_, fun h f x => ⟨P.eval (oracleLength f) x.size, h f x⟩⟩
  dsimp only
  obtain ⟨fuel, hcur, hcost⟩ := h f x
  set B := P.eval (oracleLength f) x.size
  by_cases hle : fuel ≤ B
  · rw [M.run_eq_of_halted f hcur hle]
    exact ⟨hcur, hcost⟩
  · have hlt : B < fuel := Nat.lt_of_not_ge hle
    cases hBcur : (M.run f B x).current with
    | inl _ =>
      have hsteps := M.steps_run_eq_of_not_halted f (by rw [hBcur]; rfl)
      have hstep_cost := (M.costInvariant_run f B x).steps_le
      have hmono : (M.run f B x).cost ≤ (M.run f fuel x).cost :=
        M.cost_mono_runFrom f hlt.le (M.initialRunState x)
      omega
    | inr _ =>
      rw [M.run_eq_of_halted f hBcur hlt.le] at hcur hcost
      exact ⟨hBcur.symm.trans hcur, hcost⟩

private theorem le_foldl_max_size (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc q => max acc (f q).size) init ∧
      ∀ q ∈ l, (f q).size ≤ l.foldl (fun acc q => max acc (f q).size) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons a t ih =>
    obtain ⟨hinit, hmem⟩ := ih (max init (f a).size)
    refine ⟨(le_max_left _ _).trans hinit, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (le_max_right _ _).trans hinit
    · exact hmem q hq

/-- **Dynamic step-cost bound**: if `M` computes `Φ` in second-order polynomial cost `P`, then
there exist constants `c, d` (depending only on `P`) such that at every step `fuel` of any run on
`(f, x)`, the accumulated cost is bounded by `c * (max maxAns x.size + 1) ^ d`, where `maxAns` is
the maximum bit-length of oracle answers received during those `fuel` steps. -/
theorem ComputesInCost.dynamic_bound {M : FunctionOracleMachine State}
    {Φ : (ℕ → ℕ) → ℕ → ℕ} {P : SecondOrderPoly}
    (hM : M.ComputesInCost Φ P) :
    ∃ c d : ℕ, ∀ f x fuel,
      let rs := M.run f fuel x
      let maxAns := rs.queries.foldl (fun acc q => max acc (f q).size) 0
      rs.cost ≤ c * (max maxAns x.size + 1) ^ d := by
  obtain ⟨c, d, hP⟩ := P.exists_poly_bound_const
  refine ⟨c, d, fun f x fuel => ?_⟩
  set rs := M.run f fuel x
  set maxAns := rs.queries.foldl (fun acc q => max acc (f q).size) 0
  let f' : ℕ → ℕ := fun q => if q ∈ rs.queries then f q else 0
  have hcongr : M.run f' fuel x = rs :=
    M.runFrom_congr (f := f) (g := f') fun q hq => by
      have hq' : q ∈ rs.queries := hq
      simp only [f', hq', ↓reduceIte]
  have hmax_ge : ∀ q ∈ rs.queries, (f q).size ≤ maxAns := (le_foldl_max_size f rs.queries 0).2
  have hlen : ∀ m, oracleLength f' m ≤ maxAns := fun m =>
    (oracleLength_le_iff f' m maxAns).mpr fun q _ => by
      dsimp only [f']
      split_ifs with hq
      · exact hmax_ge q hq
      · simp
  obtain ⟨fuel', hcur', hcost'⟩ := hM f' x
  have hcost_le : rs.cost ≤ (M.run f' fuel' x).cost := by
    rw [← hcongr]
    by_cases hle : fuel ≤ fuel'
    · exact M.cost_mono_runFrom f' hle (M.initialRunState x)
    · rw [M.run_eq_of_halted f' hcur' (Nat.le_of_not_ge hle)]
  calc rs.cost
      ≤ (M.run f' fuel' x).cost := hcost_le
    _ ≤ P.eval (oracleLength f') x.size := hcost'
    _ ≤ P.eval (fun _ => maxAns) x.size :=
        P.eval_mono_oracle monotone_const hlen x.size
    _ ≤ c * (max maxAns x.size + 1) ^ d := hP maxAns x.size

/-- Initialization charge for executing `M.init` on `x` under a multi-tape Turing time bound
`tInit`: the `tInit x.size` subroutine steps plus input-length and initial-state transfer overhead
`x.size + (M.encState (M.init x)).length + 1`. -/
@[expose] def turingInitCharge (M : FunctionOracleMachine State) (tInit : ℕ → ℕ) (x : ℕ) : ℕ :=
  tInit x.size + x.size + (M.encState (M.init x)).length + 1

/-- Single-transition macro-step charge for `M` under transition and resumption multi-tape Turing
time bounds `tStep` and `tResume`. Halted states incur `0`; active transitions charge `tStep` on
the encoded state length plus inter-subroutine state-copying and output-handoff overhead, and
`.query arg r` additionally charges query writing (`arg.size`), output-length-dependent oracle
reply reading (`(f arg).size + 1`, which dominates `max 1 (f arg).size`), framing `(r, f arg)`
into `encProd M.encState encNat`, `tResume` on that pair encoding, and copying the resumed state.
-/
@[expose] def turingStepCharge (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) (rs : RunState State) : ℕ :=
  match rs.current with
  | .inr _ => 0
  | .inl s =>
    let slen := (M.encState s).length
    match M.step s with
    | .halt out => tStep slen + slen + out.size + 1
    | .compute next => tStep slen + slen + (M.encState next).length + 1
    | .query arg r =>
      let ans := f arg
      let next := M.resume r ans
      let pairLen := (encProd M.encState encNat (r, ans)).length
      tStep slen + slen + arg.size + (ans.size + 1) + pairLen +
        tResume pairLen + (M.encState next).length + 1

/-- Summed macro-step multi-tape Turing subroutine execution cost plus query-writing,
inter-subroutine tape-copying, and output-length-dependent oracle charges along `fuel` transitions
of `M` from `rs`. -/
@[expose] def turingCostFrom (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) : ℕ → RunState State → ℕ
  | 0, _ => 0
  | fuel + 1, rs =>
    M.turingStepCharge tStep tResume f rs +
      M.turingCostFrom tStep tResume f fuel (M.stepRunState f rs)

/-- Total macro-step multi-tape Turing subroutine cost for `fuel` transitions of `M` on `(f, x)`:
the initialization charge `turingInitCharge` plus `turingCostFrom` starting from
`initialRunState x`. -/
@[expose] def turingTotalCost (M : FunctionOracleMachine State)
    (tInit tStep tResume : ℕ → ℕ) (f : ℕ → ℕ) (fuel x : ℕ) : ℕ :=
  M.turingInitCharge tInit x + M.turingCostFrom tStep tResume f fuel (M.initialRunState x)

@[simp]
theorem turingStepCharge_halted (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) {rs : RunState State} {out : ℕ} (h : rs.current = .inr out) :
    M.turingStepCharge tStep tResume f rs = 0 := by
  simp only [turingStepCharge, h]

@[simp, scoped grind =]
theorem turingCostFrom_zero (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) (rs : RunState State) :
    M.turingCostFrom tStep tResume f 0 rs = 0 := rfl

@[simp, scoped grind =]
theorem turingCostFrom_succ (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) (fuel : ℕ) (rs : RunState State) :
    M.turingCostFrom tStep tResume f (fuel + 1) rs =
      M.turingStepCharge tStep tResume f rs +
        M.turingCostFrom tStep tResume f fuel (M.stepRunState f rs) := rfl

private theorem turingCostFrom_add (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) (a b : ℕ) (rs : RunState State) :
    M.turingCostFrom tStep tResume f (a + b) rs =
      M.turingCostFrom tStep tResume f a rs +
        M.turingCostFrom tStep tResume f b (M.runFrom f a rs) := by
  induction a generalizing rs with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, turingCostFrom_succ, turingCostFrom_succ, ih, M.runFrom_succ',
      Nat.add_assoc]

private theorem turingCostFrom_halted (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) (fuel : ℕ) {rs : RunState State} {out : ℕ} (h : rs.current = .inr out) :
    M.turingCostFrom tStep tResume f fuel rs = 0 := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [turingCostFrom_succ, M.turingStepCharge_halted tStep tResume f h,
      M.stepRunState_halted f h, ih, Nat.zero_add]

/-- Once `M` has halted, additional fuel adds zero macro-step subroutine cost. -/
theorem turingTotalCost_eq_of_halted (M : FunctionOracleMachine State)
    (tInit tStep tResume : ℕ → ℕ) (f : ℕ → ℕ) {x fuel₁ fuel₂ out : ℕ}
    (h₁ : (M.run f fuel₁ x).current = .inr out) (hle : fuel₁ ≤ fuel₂) :
    M.turingTotalCost tInit tStep tResume f fuel₂ x =
      M.turingTotalCost tInit tStep tResume f fuel₁ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [turingTotalCost, turingTotalCost, M.turingCostFrom_add, ← run,
    M.turingCostFrom_halted tStep tResume f k h₁, Nat.add_zero]

private theorem cost_stepRunState_le (M : FunctionOracleMachine State) (tStep tResume : ℕ → ℕ)
    (f : ℕ → ℕ) (rs : RunState State) :
    (M.stepRunState f rs).cost ≤ rs.cost + M.turingStepCharge tStep tResume f rs := by
  cases hcur : rs.current with
  | inr _ =>
    rw [stepRunState_halted M f hcur, turingStepCharge_halted M tStep tResume f hcur]
    omega
  | inl s =>
    cases hact : M.step s with
    | halt out =>
      rw [stepRunState_halt M f hcur hact]
      simp only [turingStepCharge, hcur, hact]
      omega
    | compute next =>
      rw [stepRunState_compute M f hcur hact]
      simp only [turingStepCharge, hcur, hact]
      omega
    | query arg r =>
      rw [stepRunState_query M f hcur hact]
      simp only [turingStepCharge, hcur, hact, length_encProd, encNat_apply,
        Nat.size_eq_bits_len]
      omega

/-- The macro-step subroutine cost dominates the operational run cost at every step. -/
theorem cost_le_turingTotalCost (M : FunctionOracleMachine State)
    (tInit tStep tResume : ℕ → ℕ) (f : ℕ → ℕ) (fuel x : ℕ) :
    (M.run f fuel x).cost ≤ M.turingTotalCost tInit tStep tResume f fuel x := by
  have hfrom : ∀ rs, (M.runFrom f fuel rs).cost ≤
      rs.cost + M.turingCostFrom tStep tResume f fuel rs := by
    induction fuel with
    | zero => intro rs; simp
    | succ k ih =>
      intro rs
      rw [runFrom_succ', turingCostFrom_succ]
      have hstep := M.cost_stepRunState_le tStep tResume f rs
      have hk := ih (M.stepRunState f rs)
      omega
  have h0 := hfrom (M.initialRunState x)
  dsimp only [run, turingTotalCost, turingInitCharge, initialRunState] at h0 ⊢
  omega

private theorem poly_at_le_pow {t : ℕ → ℕ} {c d n U D : ℕ}
    (ht : ∀ m, t m ≤ c * (m + 1) ^ d) (hn : n + 1 ≤ U) (hU : 1 ≤ U) (hd : d ≤ D) :
    t n ≤ c * U ^ D :=
  calc t n ≤ c * (n + 1) ^ d := ht n
    _ ≤ c * U ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn d)
    _ ≤ c * U ^ D := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hU hd)

private theorem turingStepCharge_le_of_halted_at {M : FunctionOracleMachine State}
    {tStep tResume : ℕ → ℕ} {cS dS cR dR : ℕ}
    (hS : ∀ n, tStep n ≤ cS * (n + 1) ^ dS)
    (hR : ∀ n, tResume n ≤ cR * (n + 1) ^ dR)
    {f : ℕ → ℕ} {x B out k : ℕ}
    (hhalt : (M.run f B x).current = .inr out) (hcostB : (M.run f B x).cost ≤ B) (hk : k ≤ B) :
    M.turingStepCharge tStep tResume f (M.run f k x) ≤
      (cS + cR + 1) * (3 * B + 2) ^ (max dS dR + 1) := by
  set D := max dS dR + 1
  set U := 3 * B + 2
  have hU1 : 1 ≤ U := by omega
  have hUpow : U ≤ U ^ D := by
    simpa only [pow_one] using Nat.pow_le_pow_right hU1 (Nat.succ_pos (max dS dR))
  have hsum : cS * U ^ D + cR * U ^ D + U ^ D = (cS + cR + 1) * U ^ D := by ring
  cases hcur : (M.run f k x).current with
  | inr _ => simp only [turingStepCharge, hcur, Nat.zero_le]
  | inl s =>
    have hk1 : k + 1 ≤ B := Nat.lt_of_le_of_ne hk fun h => by
      subst h
      rw [hhalt] at hcur
      cases hcur
    have hnext : (M.stepRunState f (M.run f k x)).cost ≤ B := by
      rw [← M.run_succ f k x]
      exact (M.cost_mono_runFrom f hk1 (M.initialRunState x)).trans hcostB
    have hs_le : (M.encState s).length ≤ B :=
      (M.state_length_le_cost f hcur).trans
        ((M.cost_mono_runFrom f hk (M.initialRunState x)).trans hcostB)
    have hS_le : tStep (M.encState s).length ≤ cS * U ^ D :=
      poly_at_le_pow hS (by omega) hU1 (Nat.le_succ_of_le (le_max_left dS dR))
    cases hact : M.step s with
    | halt out' =>
      rw [stepRunState_halt M f hcur hact] at hnext
      simp only [turingStepCharge, hcur, hact]
      dsimp only at hnext
      omega
    | compute next =>
      rw [stepRunState_compute M f hcur hact] at hnext
      simp only [turingStepCharge, hcur, hact]
      dsimp only at hnext
      omega
    | query arg r =>
      rw [stepRunState_query M f hcur hact] at hnext
      simp only [turingStepCharge, hcur, hact]
      dsimp only at hnext
      have hpair_len : (encProd M.encState encNat (r, f arg)).length =
          2 * (M.encState r).length + 1 + (f arg).size := by
        rw [length_encProd, encNat_apply, Nat.size_eq_bits_len]
      have hR_le : tResume (encProd M.encState encNat (r, f arg)).length ≤ cR * U ^ D :=
        poly_at_le_pow hR (by omega) hU1 (Nat.le_succ_of_le (le_max_right dS dR))
      omega

/-- **Subroutine multi-tape Turing cost upper bound**: if `M` computes `Φ` within second-order
polynomial operational cost `P`, then the polynomial-time multi-tape Turing certificates
`M.init_poly`, `M.step_poly`, and `M.resume_poly` yield certified time and space bounds
`(tInit, sInit)`, `(tStep, sStep)`, and `(tResume, sResume)` together with an explicit
`SecondOrderPoly` `Q` such that on every oracle `f` and input `x`, running `M` at fuel
`B = P(|f|, |x|)` halts with `Φ f x` and its total macro-step subroutine cost `turingTotalCost`
(summing the certified `MultiTapeTM` subroutine time bounds, query-writing, inter-subroutine
tape-copying, and output-length-dependent oracle charges) dominates the operational cost
`(M.run f B x).cost` and is bounded above by `Q(|f|, |x|)`.

This theorem bounds the macro-step sum of the three certified `Turing.MultiTapeTM` subroutines plus
transfer and oracle charges; it does not compile `M` into a single canonical
`Turing.MultiTapeMachine` or establish a converse reduction from arbitrary multi-tape oracle Turing
machines. -/
theorem ComputesInCost.exists_turingTime_secondOrderPoly {M : FunctionOracleMachine State}
    {Φ : (ℕ → ℕ) → ℕ → ℕ} {P : SecondOrderPoly}
    (hM : M.ComputesInCost Φ P) :
    ∃ (tInit sInit tStep sStep tResume sResume : ℕ → ℕ) (Q : SecondOrderPoly),
      Cslib.PolynomiallyBounded tInit ∧
      Cslib.PolynomiallyBounded sInit ∧
      Cslib.PolynomiallyBounded tStep ∧
      Cslib.PolynomiallyBounded sStep ∧
      Cslib.PolynomiallyBounded tResume ∧
      Cslib.PolynomiallyBounded sResume ∧
      ComputableInTimeAndSpaceOfLength M.init encNat M.encState tInit sInit ∧
      ComputableInTimeAndSpaceOfLength M.step M.encState (encOracleAction M.encState)
        tStep sStep ∧
      ComputableInTimeAndSpaceOfLength (fun p : State × ℕ => M.resume p.1 p.2)
        (encProd M.encState encNat) M.encState tResume sResume ∧
      ∀ f x,
        let B := P.eval (oracleLength f) x.size
        (M.run f B x).current = .inr (Φ f x) ∧
        (M.run f B x).cost ≤ M.turingTotalCost tInit tStep tResume f B x ∧
        M.turingTotalCost tInit tStep tResume f B x ≤ Q.eval (oracleLength f) x.size := by
  obtain ⟨tInit, sInit, htInit, hsInit, hInit⟩ := M.init_poly.exists_bounds
  obtain ⟨tStep, sStep, htStep, hsStep, hStep⟩ := M.step_poly.exists_bounds
  obtain ⟨tResume, sResume, htResume, hsResume, hResume⟩ := M.resume_poly.exists_bounds
  obtain ⟨cI, dI, hI⟩ := Cslib.polynomiallyBounded_iff_le.mp htInit
  obtain ⟨cS, dS, hS⟩ := Cslib.polynomiallyBounded_iff_le.mp htStep
  obtain ⟨cR, dR, hR⟩ := Cslib.polynomiallyBounded_iff_le.mp htResume
  set C := cS + cR + 1
  set D := max dS dR + 1
  let pInit : SecondOrderPoly := .mul (.const cI) (.pow (.add .var (.const 1)) dI)
  let pStep : SecondOrderPoly :=
    .mul (.const C) (.pow (.add (.mul (.const 3) P) (.const 2)) D)
  refine ⟨tInit, sInit, tStep, sStep, tResume, sResume,
    .add (.add pInit P) (.mul P pStep),
    htInit, hsInit, htStep, hsStep, htResume, hsResume, hInit, hStep, hResume, fun f x => ?_⟩
  set B := P.eval (oracleLength f) x.size
  obtain ⟨hhalt, hcostB⟩ := (computesInCost_iff_run_at_bound M Φ P).mp hM f x
  refine ⟨hhalt, M.cost_le_turingTotalCost tInit tStep tResume f B x, ?_⟩
  have hloop : ∀ m k, k + m = B →
      M.turingCostFrom tStep tResume f m (M.run f k x) ≤ m * (C * (3 * B + 2) ^ D) := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro k hkm
      rw [turingCostFrom_succ, ← M.run_succ f k x]
      have hhead := turingStepCharge_le_of_halted_at hS hR hhalt hcostB (by omega : k ≤ B)
      calc M.turingStepCharge tStep tResume f (M.run f k x) +
            M.turingCostFrom tStep tResume f m (M.run f (k + 1) x)
          ≤ C * (3 * B + 2) ^ D + m * (C * (3 * B + 2) ^ D) :=
            Nat.add_le_add hhead (ih (k + 1) (by omega))
        _ = (m + 1) * (C * (3 * B + 2) ^ D) := by ring
  have htotal : M.turingCostFrom tStep tResume f B (M.initialRunState x) ≤
      B * (C * (3 * B + 2) ^ D) := by
    simpa only [run, runFrom_zero] using hloop B 0 (Nat.zero_add B)
  have hinit_cost : (M.initialRunState x).cost ≤ B :=
    (M.cost_mono_runFrom f (Nat.zero_le B) (M.initialRunState x)).trans hcostB
  have hinit_le : M.turingInitCharge tInit x ≤ pInit.eval (oracleLength f) x.size + B := by
    have hI' : tInit x.size ≤ pInit.eval (oracleLength f) x.size := by
      simpa only [pInit, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_const,
        SecondOrderPoly.eval_pow, SecondOrderPoly.eval_add, SecondOrderPoly.eval_var] using
        hI x.size
    dsimp only [turingInitCharge, initialRunState] at hinit_cost ⊢
    omega
  have hmul_eq : B * (C * (3 * B + 2) ^ D) =
      (SecondOrderPoly.mul P pStep).eval (oracleLength f) x.size := by
    simp only [pStep, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_const,
      SecondOrderPoly.eval_pow, SecondOrderPoly.eval_add, B]
  rw [turingTotalCost, SecondOrderPoly.eval_add, SecondOrderPoly.eval_add, ← hmul_eq]
  exact Nat.add_le_add hinit_le htotal

end FunctionOracleMachine

end Cslib.Complexity.HigherType
