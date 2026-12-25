/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutRun
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPredSearch
import CslibFrontier.Foundations.Logic.Function.Iterate

/-!
# A frame-stack machine for the budgeted predicate search on a circuit DAG

`Dag.argPrevPredDesc` looks for the last argument slot before a cutoff of a `Dag` node that
reads an input wire satisfying a first-order predicate. It recurses into the children of the
node. After a miss in the later part of an append, a parallel pair or a composition, or in the
last eligible copy of a replicated node, it retries the earlier part or copies with one less
fallback budget. This file runs the same search as a machine whose state carries an explicit
stack of frames, so that the search becomes an iterated step function.

A state `.desc q frames` runs the search `q` and then passes the answer to the frames. A descent
step either answers at the node, or descends into one child, possibly after pushing a
`PredFrame`. A state `.unwind res frames` passes the answer `res` to the top frame, which shifts a
hit and runs a lower-budget search after a miss. The lower-budget searches are parameters of the
machine, so the search at budget `b` is defined by recursion on `b`. Output steps of the
predicate are traced with the output-descent machine `outDescBounded`.

## Main definitions

* `evalPredStepBounded`, `evalPredBounded`: `Dag.evalPredStep` and `Dag.evalPred` with every
  output step traced by `outDescBounded`.
* `PredPar`, `PredQuery`, `RepQuery`: the parameters of the search, a search on one node, and a
  loop over the copies of a replicated node.
* `PredFrame`, `PredState`: the frames and states of the machine.
* `predDescStep`, `predUnwindStep`, `predMachineStep`: a descent step, an unwinding step, and
  one step of the machine.
* `predRunWith`, `repRunWith`: a run of the machine and the loop over the copies of a replicated
  node, given the searches at the lower budget.
* `argPrevPredPair`, `argPrevPredBounded`: the fallback searches of a search at budget `b`, and
  the search at budget `b`.

## Main results

* `argPrevPredBounded_eq`: on a `Dag` whose children precede their parents, with bounded wires, a
  valid cache and an output-descent budget of at least `dagOutSteps D j` steps at every node
  `j < outFuel`, the machine answers as `Dag.argPrevPredDesc` for every node `i ≤ outFuel` and
  every predicate whose output steps go through nodes below `outFuel`.
* `predRunWith_hit_lt`, `repRunWith_hit_lt`, `argPrevPredBounded_hit_lt`: on every `Dag`, every
  hit of a run, of the loop over copies and of the search lies below the slots of its query.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-! ### The machine -/

/-- Parameters of the predicate search. -/
structure PredPar (F : Type*) where
  /-- The circuit DAG. -/
  dag : Dag WireExpr SubstExpr F
  /-- The cache of `dag`. -/
  cache : DagCache
  /-- The `Dag.allGates` table of `dag`. -/
  allGates : List Bool
  /-- The step budget of each output descent. -/
  outSteps : ℕ
  /-- The node fuel of each output descent. -/
  outFuel : ℕ

/-- A search for the last of the first `limit` argument slots of node `node` that reads an input
wire in `[lo, hi)` satisfying the predicate `(steps, target)`. -/
structure PredQuery where
  /-- The fuel of the search. -/
  fuel : ℕ
  /-- The node searched. -/
  node : ℕ
  /-- The steps of the predicate. -/
  steps : List PredStep
  /-- The target of the predicate. -/
  target : ℕ
  /-- The lower end of the wire interval. -/
  lo : ℕ
  /-- The upper end of the wire interval. -/
  hi : ℕ
  /-- The number of slots searched. -/
  limit : ℕ

/-- A search over the copies `copy, copy - 1, …, qLo` of node `node`, with `arity` slots on
`inputs` inputs, replicated with the wire interval `[lo, hi)` and the predicate
`(steps, target)`. -/
structure RepQuery where
  /-- The number of inputs of each copy. -/
  inputs : ℕ
  /-- The number of slots of each copy. -/
  arity : ℕ
  /-- The lower end of the wire interval of the replicated node. -/
  lo : ℕ
  /-- The upper end of the wire interval of the replicated node. -/
  hi : ℕ
  /-- The first eligible copy. -/
  qLo : ℕ
  /-- The fuel of each search in a copy. -/
  fuel : ℕ
  /-- The node that is replicated. -/
  node : ℕ
  /-- The steps of the predicate. -/
  steps : List PredStep
  /-- The target of the predicate. -/
  target : ℕ
  /-- The copy searched first. -/
  copy : ℕ

/-- Frames of the predicate-search machine. A frame turns the answer of a search in a child into
the answer for its parent. -/
inductive PredFrame
  /-- Shift a hit by `off`. -/
  | shift (off : ℕ)
  /-- Shift a hit by `q.limit`. After a miss, run the search `q` at the lower budget. -/
  | fallback (q : PredQuery)
  /-- Shift a hit by `rq.copy * rq.arity`. After a miss, search the copies below `rq.copy` at the
  lower budget. -/
  | repFallback (rq : RepQuery)

/-- States of the predicate-search machine. -/
inductive PredState
  /-- Run the search `q`, then pass the answer to the frames. -/
  | desc (q : PredQuery) (frames : List PredFrame)
  /-- Pass the answer `res` to the frames. -/
  | unwind (res : PrevResult) (frames : List PredFrame)

section Unwind

variable {F : Type*}

/-- One unwinding step: pass the answer `res` to the top frame. A miss under a fallback frame runs
the lower-budget search `lowerPred` or `lowerRep`. The empty stack is left as it is. -/
def predUnwindStep (lowerPred : PredPar F → PredQuery → PrevResult)
    (lowerRep : PredPar F → RepQuery → PrevResult) (par : PredPar F) (res : PrevResult) :
    List PredFrame → PredState
  | [] => .unwind res []
  | .shift off :: frames => .unwind (res.shift off) frames
  | .fallback q :: frames =>
    match res with
    | .hit j => .unwind (.hit (q.limit + j)) frames
    | .unknown => .unwind .unknown frames
    | .miss => .unwind (lowerPred par q) frames
  | .repFallback rq :: frames =>
    match res with
    | .hit j => .unwind (.hit (rq.copy * rq.arity + j)) frames
    | .unknown => .unwind .unknown frames
    | .miss => .unwind (lowerRep par { rq with copy := rq.copy - 1 }) frames

/-- Search the copy `rq.copy` of a replicated node with `search`. A hit is shifted to its copy,
and a miss with an earlier eligible copy runs `retry` on the copies below it. -/
def repRunWith (search : PredPar F → PredQuery → PrevResult)
    (retry : PredPar F → RepQuery → PrevResult) (par : PredPar F) (rq : RepQuery) : PrevResult :=
  let q := rq.copy
  let n := rq.inputs
  let lo := if q = rq.qLo then rq.lo - q * n else 0
  match search par ⟨rq.fuel, rq.node, .shift (q * n) :: rq.steps, rq.target, lo,
      min n (rq.hi - q * n), rq.arity⟩ with
  | .hit j => .hit (q * rq.arity + j)
  | .unknown => .unknown
  | .miss => if q ≤ rq.qLo then .miss else retry par { rq with copy := q - 1 }

end Unwind

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-- `Dag.evalPredStep` with the output step traced by `outDescBounded`, with `outSteps` steps and
node fuel `outFuel`. A run that does not finish fails the step. -/
def evalPredStepBounded (D : Dag WireExpr SubstExpr F) (K : DagCache) (outSteps outFuel : ℕ) :
    PredStep → ℕ → Option ℕ
  | .shift off, u => some (off + u)
  | .out c lim, u =>
    match outDescBounded D K outSteps outFuel c u with
    | some (some w) =>
      match lim with
      | none => some w
      | some n => if w < n then some w else none
    | _ => none

/-- `Dag.evalPred` with every step evaluated by `evalPredStepBounded`. -/
def evalPredBounded (D : Dag WireExpr SubstExpr F) (K : DagCache) (outSteps outFuel : ℕ) :
    List PredStep → ℕ → ℕ → Bool
  | [], target, u => u == target
  | s :: rest, target, u =>
    match evalPredStepBounded D K outSteps outFuel s u with
    | some v => evalPredBounded D K outSteps outFuel rest target v
    | none => false

/-- One descent step on the search `q`, as in `Dag.argPrevPredDesc` on node `q.node`.

* With no fuel left, or at a `pi`, `balanced` or `propagate` node, the answer is unknown. A limit
  `0`, an empty interval, a missing node and a wiring or substitution node give a miss. A leaf or
  generated member answers from its argument wires.
* At an append, a parallel pair or a composition whose eligible slots all lie in the first child,
  the step descends into that child. Otherwise it pushes a frame that shifts a hit and, if the
  first child has slots, falls back to them after a miss. Then it descends into the second child.
  At a composition whose child support image is empty, it unwinds instead through the frame, with
  a miss, or with unknown if no fuel is left.
* At a replicated node with no eligible copy, the answer is a miss. Otherwise the step pushes a
  frame that shifts a hit to the last eligible copy and, if earlier copies are eligible, falls
  back to them after a miss. Then it descends into that copy. -/
def predDescStep (par : PredPar F) (q : PredQuery) (frames : List PredFrame) : PredState :=
  let D := par.dag
  let K := par.cache
  let AG := par.allGates
  let i := q.node
  let steps := q.steps
  let target := q.target
  let lo := q.lo
  let hi := q.hi
  let k := q.limit
  match q.fuel with
  | 0 => .unwind .unknown frames
  | f + 1 =>
    if k = 0 ∨ hi ≤ lo then .unwind .miss frames
    else match D.nodes[i]? with
    | none | some (.wire ..) | some (.subst ..) => .unwind .miss frames
    | some (.leaf n cd) =>
      .unwind (PrevResult.ofOption (listPrevIdx? (argWires cd)
        (fun u => decide (u < n) && evalPredBounded D K par.outSteps par.outFuel steps target u)
        k)) frames
    | some (.gen n fam t) =>
      .unwind (PrevResult.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam t))
        (fun u => decide (u < n) && evalPredBounded D K par.outSteps par.outFuel steps target u)
        k)) frames
    | some (.append _ c d) =>
      let Ac := K.arity c
      if k ≤ Ac then .desc ⟨f, c, steps, target, lo, hi, k⟩ frames
      else
        let fr := if Ac = 0 then .shift 0 else .fallback ⟨f, c, steps, target, lo, hi, Ac⟩
        .desc ⟨f, d, steps, target, lo, hi, k - Ac⟩ (fr :: frames)
    | some (.parallel n _ a b) =>
      let Aa := K.arity a
      if k ≤ Aa ∨ hi ≤ n then .desc ⟨f, a, steps, target, lo, min hi n, min k Aa⟩ frames
      else
        let fr := if n ≤ lo then .shift Aa else .fallback ⟨f, a, steps, target, lo, min hi n, Aa⟩
        .desc ⟨f, b, .shift n :: steps, target, lo - n, hi - n, k - Aa⟩ (fr :: frames)
    | some (.comp n d c) =>
      let Ac := K.arity c
      if k ≤ Ac ∨ AG.getD c false then .desc ⟨f, c, steps, target, lo, hi, min k Ac⟩ frames
      else
        let sup := D.childSupportImage K c lo hi
        let fr := if Ac = 0 then .shift 0 else .fallback ⟨f, c, steps, target, lo, hi, Ac⟩
        if sup.2 ≤ sup.1 then
          if f = 0 then .unwind .unknown (fr :: frames) else .unwind .miss (fr :: frames)
        else .desc ⟨f, d, .out c (some n) :: steps, target, sup.1, sup.2, k - Ac⟩ (fr :: frames)
    | some (.replicate n m c) =>
      let Ac := K.arity c
      if Ac = 0 ∨ m = 0 ∨ n = 0 then .unwind .miss frames
      else
        let qLo := lo / n
        let qHi := min m ((hi + n - 1) / n)
        if qHi ≤ qLo then .unwind .miss frames
        else
          let qMax := min (qHi - 1) ((k - 1) / Ac)
          if qMax < qLo then .unwind .miss frames
          else
            let lim := min Ac (k - qMax * Ac)
            let lo' := if qMax = qLo then lo - qMax * n else 0
            let hi' := min n (hi - qMax * n)
            let fr := if qMax ≤ qLo then .shift (qMax * Ac)
              else .repFallback ⟨n, Ac, lo, hi, qLo, f, c, steps, target, qMax⟩
            .desc ⟨f, c, .shift (qMax * n) :: steps, target, lo', hi', lim⟩ (fr :: frames)
    | some (.pi ..) | some (.balanced ..) | some (.propagate ..) => .unwind .unknown frames

/-- One step of the machine, with the lower-budget searches `lowerPred` and `lowerRep`. -/
def predMachineStep (lowerPred : PredPar F → PredQuery → PrevResult)
    (lowerRep : PredPar F → RepQuery → PrevResult) (par : PredPar F) : PredState → PredState
  | .desc q frames => predDescStep par q frames
  | .unwind res frames => predUnwindStep lowerPred lowerRep par res frames

/-- Run the machine for `2 * q.fuel + 1` steps from the search `q`. The answer is the result once
the frames are empty, and unknown otherwise. -/
def predRunWith (lowerPred : PredPar F → PredQuery → PrevResult)
    (lowerRep : PredPar F → RepQuery → PrevResult) (par : PredPar F) (q : PredQuery) :
    PrevResult :=
  match (predMachineStep lowerPred lowerRep par)^[2 * q.fuel + 1] (.desc q []) with
  | .unwind res [] => res
  | _ => .unknown

/-- The fallback searches of a search at budget `b`, and the loop over copies built on them. At
budget `0` they are unknown, and at budget `b + 1` they are the searches at budget `b`. -/
def argPrevPredPair :
    ℕ → (PredPar F → PredQuery → PrevResult) × (PredPar F → RepQuery → PrevResult)
  | 0 => (fun _ _ => .unknown, fun _ _ => .unknown)
  | b + 1 =>
    let (pred, rep) := argPrevPredPair b
    let search := predRunWith pred rep
    (search, repRunWith search rep)

/-- The search `Dag.argPrevPredDesc` at fallback budget `b`, run by the machine, with output
steps traced by `outDescBounded` with `outSteps` steps and node fuel `outFuel`.
`argPrevPredBounded_eq` gives conditions under which the two agree. -/
def argPrevPredBounded (b : ℕ) (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (outSteps outFuel fuel i : ℕ) (steps : List PredStep) (target lo hi k : ℕ) : PrevResult :=
  (argPrevPredPair (b + 1)).1 ⟨D, K, AG, outSteps, outFuel⟩ ⟨fuel, i, steps, target, lo, hi, k⟩

/-! ### Agreement with `Dag.argPrevPredDesc` -/

/-- Every output step of `steps` traces through a node below `m`. -/
private def OutsBelow (m : ℕ) (steps : List PredStep) : Prop :=
  ∀ c lim, .out c lim ∈ steps → c < m

private theorem OutsBelow.shift {m off : ℕ} {steps : List PredStep} (h : OutsBelow m steps) :
    OutsBelow m (.shift off :: steps) :=
  fun c lim hc => h c lim (by simpa using hc)

private theorem OutsBelow.out {m c : ℕ} {lim : Option ℕ} {steps : List PredStep} (hc : c < m)
    (h : OutsBelow m steps) : OutsBelow m (.out c lim :: steps) := fun c' lim' h' => by
  rcases List.mem_cons.mp h' with h' | h'
  · cases h'
    exact hc
  · exact h c' lim' h'

section Agreement

variable {D : Dag WireExpr SubstExpr F} {K : DagCache} {AG : List Bool} {outSteps outFuel : ℕ}

/-- With a budget of at least `dagOutSteps D j` steps at every node `j < outFuel`,
`evalPredBounded` agrees with `Dag.evalPred` on predicates whose output steps go through nodes
below `outFuel`. -/
private theorem evalPredBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hOS : ∀ j < outFuel, dagOutSteps D j ≤ outSteps) :
    ∀ steps : List PredStep, OutsBelow outFuel steps → ∀ target u : ℕ,
      evalPredBounded D K outSteps outFuel steps target u = D.evalPred K outFuel steps target u
  | [], _, _, _ => rfl
  | s :: rest, hSt, target, u => by
    have hs : evalPredStepBounded D K outSteps outFuel s u = D.evalPredStep K outFuel s u := by
      cases s with
      | shift => rfl
      | out c lim =>
        have hc := hSt c lim (by simp)
        simp only [evalPredStepBounded, Dag.evalPredStep, outDescBounded_eq hD hB hK hc (hOS c hc)]
        cases D.outDesc K outFuel c u <;> rfl
    simp only [evalPredBounded, Dag.evalPred, hs]
    cases D.evalPredStep K outFuel s u with
    | none => rfl
    | some v =>
      exact evalPredBounded_eq hD hB hK hOS rest (fun c lim h => hSt c lim (by simp [h])) target v

/-- The search `pred` is the fallback of a search at budget `b`: it answers as unknown when
`b = 0`, and as `Dag.argPrevPredDesc` at budget `b - 1` otherwise. The `match b` is the fallback
budget match of `Dag.argPrevPredDesc`. -/
private def PredOk (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (outSteps outFuel b : ℕ) (pred : PredPar F → PredQuery → PrevResult) : Prop :=
  ∀ fuel i steps target lo hi k, i ≤ outFuel → OutsBelow outFuel steps →
    pred ⟨D, K, AG, outSteps, outFuel⟩ ⟨fuel, i, steps, target, lo, hi, k⟩ =
      match b with
      | 0 => .unknown
      | t + 1 => D.argPrevPredDesc K AG outFuel fuel t i steps target lo hi k

/-- The loop `rep` over copies is the fallback of a loop at budget `b`: it answers as unknown when
`b = 0`, and as `replicatePrevLoop` over `Dag.argPrevPredDesc` at budget `b - 1` otherwise. The
`match b` is the fallback budget match of `replicatePrevLoop`. -/
private def RepOk (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool)
    (outSteps outFuel b : ℕ) (rep : PredPar F → RepQuery → PrevResult) : Prop :=
  ∀ n Ac lo hi qLo fuel c steps target q, c ≤ outFuel → OutsBelow outFuel steps →
    rep ⟨D, K, AG, outSteps, outFuel⟩ ⟨n, Ac, lo, hi, qLo, fuel, c, steps, target, q⟩ =
      match b with
      | 0 => .unknown
      | t + 1 => replicatePrevLoop n Ac lo hi qLo
        (fun b' q' lo' hi' lim' =>
          D.argPrevPredDesc K AG outFuel fuel b' c (.shift (q' * n) :: steps) target lo' hi' lim')
        t q Ac

variable {b : ℕ} {lp : PredPar F → PredQuery → PrevResult} {lr : PredPar F → RepQuery → PrevResult}

/-- A step into a child followed by a run of the child within `2 * f + 1` steps is a run within
`2 * (f + 1) + 1` steps. -/
private theorem run_push {α : Type*} {step : α → α} {start child out : α} {f : ℕ}
    (push : step start = child) (run : ∃ s ≤ 2 * f + 1, step^[s] child = out) :
    ∃ s ≤ 2 * (f + 1) + 1, step^[s] start = out := by
  obtain ⟨s, hs, hrun⟩ := run
  exact ⟨s + 1, by omega, by rw [Function.iterate_succ_apply, push, hrun]⟩

/-- Descending into a child under a frame that shifts by `off` and, unless `skip`, falls back to
the first `off` slots of `left`, then unwinding the frame, gives the answer of the parent. -/
private theorem run_frame (hlp : PredOk D K AG outSteps outFuel b lp) {f left lo stop off : ℕ}
    {steps : List PredStep} {target : ℕ} (hl : left ≤ outFuel) (hSt : OutsBelow outFuel steps)
    (skip : Prop) [Decidable skip] {fr : PredFrame}
    (hfr : fr = if skip then .shift off else .fallback ⟨f, left, steps, target, lo, stop, off⟩)
    {start child : PredState} {r : PrevResult} {frames : List PredFrame}
    (push : predMachineStep lp lr ⟨D, K, AG, outSteps, outFuel⟩ start = child)
    (run : ∃ s ≤ 2 * f + 1, (predMachineStep lp lr ⟨D, K, AG, outSteps, outFuel⟩)^[s] child =
      .unwind r (fr :: frames)) :
    ∃ s ≤ 2 * (f + 1) + 1,
      (predMachineStep lp lr ⟨D, K, AG, outSteps, outFuel⟩)^[s] start =
        .unwind (match (generalizing := false) r with
          | .hit j => .hit (off + j)
          | .unknown => .unknown
          | .miss => if skip then .miss else match (generalizing := false) b with
            | 0 => .unknown
            | t + 1 => D.argPrevPredDesc K AG outFuel f t left steps target lo stop off)
          frames := by
  obtain ⟨s, hs, hrun⟩ := run
  refine ⟨s + 1 + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply, push, hrun]
  subst hfr
  by_cases h : skip <;> cases r <;>
    simp [predMachineStep, predUnwindStep, PrevResult.shift, h,
      hlp f left steps target lo stop off hl hSt]

/-- At a replicated node, the machine descends into the last eligible copy and unwinds the copy
frame as the loop over copies does. -/
private theorem run_replicate (hlr : RepOk D K AG outSteps outFuel b lr) {f i n m c : ℕ}
    {steps : List PredStep} {target lo hi k : ℕ} {frames : List PredFrame}
    (hx : D.nodes[i]? = some (.replicate n m c)) (hc : c < outFuel) (hSt : OutsBelow outFuel steps)
    (hbase : ¬(k = 0 ∨ hi ≤ lo))
    (ih : ∀ steps' lo' hi' k' frames', OutsBelow outFuel steps' →
      ∃ s ≤ 2 * f + 1, (predMachineStep lp lr ⟨D, K, AG, outSteps, outFuel⟩)^[s]
          (.desc ⟨f, c, steps', target, lo', hi', k'⟩ frames') =
        .unwind (D.argPrevPredDesc K AG outFuel f b c steps' target lo' hi' k') frames') :
    ∃ s ≤ 2 * (f + 1) + 1, (predMachineStep lp lr ⟨D, K, AG, outSteps, outFuel⟩)^[s]
        (.desc ⟨f + 1, i, steps, target, lo, hi, k⟩ frames) =
      .unwind (D.argPrevPredDesc K AG outFuel (f + 1) b i steps target lo hi k) frames := by
  generalize hnext : predMachineStep lp lr ⟨D, K, AG, outSteps, outFuel⟩
    (.desc ⟨f + 1, i, steps, target, lo, hi, k⟩ frames) = next
  have step := hnext.symm
  simp only [predMachineStep, predDescStep, hbase, ↓reduceIte, hx] at step
  rw [Dag.argPrevPredDesc, ite_eq_right hbase, hx]
  unfold replicatePrevSearch
  simp only [show k ≠ 0 from fun h => hbase (Or.inl h), false_or]
  set Ac := K.arity c
  set qLo := lo / n
  set qHi := min m ((hi + n - 1) / n)
  set qMax := min (qHi - 1) ((k - 1) / Ac)
  by_cases hzero : Ac = 0 ∨ m = 0 ∨ n = 0 <;> simp only [hzero, ↓reduceIte] at step ⊢
  · exact ⟨1, by omega, hnext.trans step⟩
  by_cases hq1 : qHi ≤ qLo <;> simp only [hq1, ↓reduceIte] at step ⊢
  · exact ⟨1, by omega, hnext.trans step⟩
  by_cases hq2 : qMax < qLo <;> simp only [hq2, ↓reduceIte] at step ⊢
  · exact ⟨1, by omega, hnext.trans step⟩
  set lim := min Ac (k - qMax * Ac)
  set lo' := if qMax = qLo then lo - qMax * n else 0
  set hi' := min n (hi - qMax * n)
  set fr := if qMax ≤ qLo then PredFrame.shift (qMax * Ac)
    else .repFallback ⟨n, Ac, lo, hi, qLo, f, c, steps, target, qMax⟩
  obtain ⟨s, hs, hrun⟩ := ih (.shift (qMax * n) :: steps) lo' hi' lim (fr :: frames) hSt.shift
  refine ⟨s + 1 + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hnext.trans step, hrun]
  unfold replicatePrevLoop
  dsimp only
  cases D.argPrevPredDesc K AG outFuel f b c (.shift (qMax * n) :: steps) target lo' hi' lim <;>
    by_cases hqle : qMax ≤ qLo <;>
    simp only [fr, hqle, ↓reduceIte, predMachineStep, predUnwindStep, PrevResult.shift, qMax, qLo,
      qHi, Ac]
  exact congrArg (PredState.unwind · frames)
    (hlr n Ac lo hi qLo f c steps target (qMax - 1) hc.le hSt)

/-- From a search with fuel `fuel` on a node `i ≤ outFuel`, the machine unwinds to the answer of
`Dag.argPrevPredDesc` at budget `b` within `2 * fuel + 1` steps, when the lower-budget searches
are the fallbacks of a search at budget `b`. -/
private theorem predRun_steps (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hOS : ∀ j < outFuel, dagOutSteps D j ≤ outSteps)
    (hlp : PredOk D K AG outSteps outFuel b lp) (hlr : RepOk D K AG outSteps outFuel b lr) :
    ∀ fuel i steps target lo hi k frames, i ≤ outFuel → OutsBelow outFuel steps →
      ∃ s ≤ 2 * fuel + 1, (predMachineStep lp lr ⟨D, K, AG, outSteps, outFuel⟩)^[s]
          (.desc ⟨fuel, i, steps, target, lo, hi, k⟩ frames) =
        .unwind (D.argPrevPredDesc K AG outFuel fuel b i steps target lo hi k) frames
  | 0, _, _, _, _, _, _, _, _, _ => ⟨1, by omega, rfl⟩
  | f + 1, i, steps, target, lo, hi, k, frames, hiF, hSt => by
    have ih := predRun_steps hD hB hK hOS hlp hlr f
    by_cases hbase : k = 0 ∨ hi ≤ lo
    · exact ⟨1, by omega, by simp [predMachineStep, predDescStep, Dag.argPrevPredDesc, hbase]⟩
    rcases hx : D.nodes[i]? with _ | node
    · exact ⟨1, by omega, by simp [predMachineStep, predDescStep, Dag.argPrevPredDesc, hbase, hx]⟩
    have hch : ∀ j ∈ node.children, j < i := fun j hj => hD.lt hx hj
    cases node
    case replicate n m c =>
      have hc := hch c (by simp [DagNode.children])
      exact run_replicate hlr hx (by omega) hSt hbase
        fun steps' lo' hi' k' frames' hSt' => ih c steps' target lo' hi' k' frames' (by omega) hSt'
    all_goals
      generalize hnext : predMachineStep lp lr ⟨D, K, AG, outSteps, outFuel⟩
        (.desc ⟨f + 1, i, steps, target, lo, hi, k⟩ frames) = next
      have step := hnext.symm
      simp only [predMachineStep, predDescStep, hbase, ↓reduceIte, hx] at step
      rw [Dag.argPrevPredDesc, ite_eq_right hbase, hx]
    case wire | subst | pi | balanced | propagate => exact ⟨1, by omega, hnext.trans step⟩
    case leaf | gen =>
      refine ⟨1, by omega, hnext.trans (step.trans ?_)⟩
      congr 2
      exact listPrevIdx?_congr fun u _ => by rw [evalPredBounded_eq hD hB hK hOS steps hSt target u]
    case append n c d =>
      have hc := hch c (by simp [DagNode.children])
      have hd := hch d (by simp [DagNode.children])
      by_cases hkA : k ≤ K.arity c <;> simp only [hkA, ↓reduceIte] at step ⊢
      · exact run_push (hnext.trans step) (ih c steps target lo hi k frames (by omega) hSt)
      · exact run_frame hlp (by omega) hSt (K.arity c = 0) (by split_ifs with h <;> simp [h])
          (hnext.trans step) (ih d steps target lo hi (k - K.arity c) _ (by omega) hSt)
    case parallel n p a bNode =>
      have ha := hch a (by simp [DagNode.children])
      have hb := hch bNode (by simp [DagNode.children])
      by_cases hkA : k ≤ K.arity a ∨ hi ≤ n <;> simp only [hkA, ↓reduceIte] at step ⊢
      · exact run_push (hnext.trans step)
          (ih a steps target lo (min hi n) (min k (K.arity a)) frames (by omega) hSt)
      · exact run_frame hlp (by omega) hSt (n ≤ lo) rfl (hnext.trans step)
          (ih bNode (.shift n :: steps) target (lo - n) (hi - n) (k - K.arity a) _ (by omega)
            hSt.shift)
    case comp n d c =>
      have hc := hch c (by simp [DagNode.children])
      have hd := hch d (by simp [DagNode.children])
      by_cases hkA : k ≤ K.arity c ∨ AG.getD c false = true <;>
        simp only [hkA, ↓reduceIte] at step ⊢
      · exact run_push (hnext.trans step)
          (ih c steps target lo hi (min k (K.arity c)) frames (by omega) hSt)
      set sup := D.childSupportImage K c lo hi
      set fr := if K.arity c = 0 then PredFrame.shift 0
        else .fallback ⟨f, c, steps, target, lo, hi, K.arity c⟩
      refine run_frame hlp (by omega) hSt (K.arity c = 0) (fr := fr) ?_ hnext ?_
      · simp only [fr]
        split_ifs with h <;> simp [h]
      by_cases hsup : sup.2 ≤ sup.1 <;> simp only [hsup, ↓reduceIte] at step <;> rw [step]
      · exact ⟨0, Nat.zero_le _, by cases f <;> simp [Dag.argPrevPredDesc, hsup]⟩
      · exact ih d (.out c (some n) :: steps) target sup.1 sup.2 (k - K.arity c) _
          (by omega) (hSt.out (by omega))

/-- If the lower-budget searches are the fallbacks of a search at budget `b`, the machine and the
loop over copies built on them are the fallbacks of a search at budget `b + 1`. -/
private theorem predPair_succ (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hOS : ∀ j < outFuel, dagOutSteps D j ≤ outSteps)
    (hlp : PredOk D K AG outSteps outFuel b lp) (hlr : RepOk D K AG outSteps outFuel b lr) :
    PredOk D K AG outSteps outFuel (b + 1) (predRunWith lp lr) ∧
      RepOk D K AG outSteps outFuel (b + 1) (repRunWith (predRunWith lp lr) lr) := by
  have hf : PredOk D K AG outSteps outFuel (b + 1) (predRunWith lp lr) := by
    intro fuel i steps target lo hi k hi' hSt
    obtain ⟨s, hs, hrun⟩ :=
      predRun_steps hD hB hK hOS hlp hlr fuel i steps target lo hi k [] hi' hSt
    unfold predRunWith
    dsimp only
    rw [← Nat.sub_add_cancel hs, Function.iterate_trans hrun (Function.iterate_fixed rfl _)]
  refine ⟨hf, fun n Ac lo hi qLo fuel c steps target q hc hSt => ?_⟩
  have h1 := hf fuel c (.shift (q * n) :: steps) target (if q = qLo then lo - q * n else 0)
    (min n (hi - q * n)) Ac hc hSt.shift
  dsimp only at h1 ⊢
  unfold replicatePrevLoop
  dsimp only [repRunWith]
  rw [h1]
  cases D.argPrevPredDesc K AG outFuel fuel b c (.shift (q * n) :: steps) target _ _ Ac
  · rfl
  · cases b <;> split_ifs <;>
      first | rfl | exact hlr n Ac lo hi qLo fuel c steps target (q - 1) hc hSt
  · rfl

private theorem argPrevPredPair_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hOS : ∀ j < outFuel, dagOutSteps D j ≤ outSteps) :
    ∀ b, PredOk D K AG outSteps outFuel b (argPrevPredPair b).1 ∧
      RepOk D K AG outSteps outFuel b (argPrevPredPair b).2
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | b + 1 =>
    have ih := argPrevPredPair_eq hD hB hK hOS b
    predPair_succ hD hB hK hOS ih.1 ih.2

end Agreement

/-- On a `Dag` whose children precede their parents, with bounded wires and a valid cache `K`,
`argPrevPredBounded` answers as `Dag.argPrevPredDesc` for every fallback budget and fuel, on a node
`i ≤ outFuel` and a predicate whose output steps go through nodes below `outFuel`, when the budget
`outSteps` of each output descent is at least `dagOutSteps D j` at every node `j < outFuel`. -/
theorem argPrevPredBounded_eq {D : Dag WireExpr SubstExpr F} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D) {AG : List Bool}
    {outSteps outFuel b fuel i : ℕ} {steps : List PredStep} {target lo hi k : ℕ}
    (hOS : ∀ j < outFuel, dagOutSteps D j ≤ outSteps) (hiO : i ≤ outFuel)
    (hSt : ∀ c lim, .out c lim ∈ steps → c < outFuel) :
    argPrevPredBounded b D K AG outSteps outFuel fuel i steps target lo hi k =
      D.argPrevPredDesc K AG outFuel fuel b i steps target lo hi k :=
  (argPrevPredPair_eq hD hB hK hOS (b + 1)).1 fuel i steps target lo hi k hiO hSt

/-! ### Hits lie below the cutoff -/

/-- After the frames, the slot count `kCur` of the top search stays within the run's `kTop`. -/
private def PredFramesHitOk (kTop : ℕ) : ℕ → List PredFrame → Prop
  | kCur, [] => kCur ≤ kTop
  | kCur, fr :: frs =>
    match fr with
    | .shift off => PredFramesHitOk kTop (off + kCur) frs
    | .fallback q => PredFramesHitOk kTop (q.limit + kCur) frs
    | .repFallback rq => 1 ≤ rq.copy ∧ PredFramesHitOk kTop (rq.copy * rq.arity + kCur) frs

private theorem PredFramesHitOk.mono {kTop k1 k2 : ℕ} {frs : List PredFrame}
    (hle : k1 ≤ k2) (h : PredFramesHitOk kTop k2 frs) : PredFramesHitOk kTop k1 frs := by
  induction frs generalizing k1 k2 with
  | nil => exact hle.trans h
  | cons fr tl ih =>
    cases fr with
    | shift | fallback => exact ih (by omega) h
    | repFallback => exact ⟨h.1, ih (by omega) h.2⟩

/-- The slots that an answer needs: those up to its index for a hit, and none otherwise. -/
private def hitSlots : PrevResult → ℕ
  | .hit j => j + 1
  | _ => 0

/-- A descent needs the slots of its query, and an unwinding state those of its answer. -/
private def PredHitOk (kTop : ℕ) : PredState → Prop
  | .desc q frs => PredFramesHitOk kTop q.limit frs
  | .unwind res frs => PredFramesHitOk kTop (hitSlots res) frs

private theorem predDescStep_hitOk {kTop : ℕ} (par : PredPar F) {q : PredQuery}
    {frs : List PredFrame} (h : PredFramesHitOk kTop q.limit frs) :
    PredHitOk kTop (predDescStep par q frs) := by
  obtain ⟨D, K, AG, os, ofuel⟩ := par
  obtain ⟨_ | f, i, steps, target, lo, hi, k⟩ := q
  · exact PredFramesHitOk.mono (Nat.zero_le _) h
  dsimp only [predDescStep] at h ⊢
  split
  · exact PredFramesHitOk.mono (Nat.zero_le _) h
  rcases D.nodes[i]? with _ | node
  · exact PredFramesHitOk.mono (Nat.zero_le _) h
  have lookup (ws : List ℕ) (test : ℕ → Bool) :
      PredHitOk kTop (.unwind (PrevResult.ofOption (listPrevIdx? ws test k)) frs) := by
    rcases hl : listPrevIdx? ws test k with _ | j
    · exact PredFramesHitOk.mono (Nat.zero_le _) h
    · exact PredFramesHitOk.mono (listPrevIdx?_eq_some_iff.mp hl).1 h
  cases node with dsimp only
  | leaf | gen => exact lookup _ _
  | replicate n m c =>
    have hqMul : min (min m ((hi + n - 1) / n) - 1) ((k - 1) / K.arity c) * K.arity c ≤ k - 1 :=
      (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    have := Nat.zero_le (lo / n)
    repeat' split
    all_goals dsimp only [PredHitOk, PredFramesHitOk, hitSlots]
    all_goals first
      | exact PredFramesHitOk.mono (by omega) h
      | exact ⟨by omega, PredFramesHitOk.mono (by omega) h⟩
  | _ =>
    repeat' split
    all_goals dsimp only [PredHitOk, PredFramesHitOk, hitSlots]
    all_goals exact PredFramesHitOk.mono (by omega) h

omit [DagCodeFamily F] [DagCodeFamilySums F] in
private theorem predUnwindStep_hitOk {lp : PredPar F → PredQuery → PrevResult}
    {lr : PredPar F → RepQuery → PrevResult} (hlp : ∀ par q j, lp par q = .hit j → j < q.limit)
    (hlr : ∀ par rq j, lr par rq = .hit j → j < (rq.copy + 1) * rq.arity)
    {kTop : ℕ} (par : PredPar F) {res : PrevResult} {frs : List PredFrame}
    (h : PredFramesHitOk kTop (hitSlots res) frs) :
    PredHitOk kTop (predUnwindStep lp lr par res frs) := by
  rcases frs with _ | ⟨_ | q | rq, tl⟩
  · exact h
  · refine PredFramesHitOk.mono ?_ h
    cases res <;> simp [hitSlots, PrevResult.shift, Nat.add_assoc]
  · cases res with
    | hit => exact h
    | unknown => exact PredFramesHitOk.mono (Nat.zero_le _) h
    | miss =>
      refine PredFramesHitOk.mono ?_ h
      rcases hfn : lp par q with j | _ | _ <;> dsimp only [hitSlots] <;>
        first | omega | have := hlp par q j hfn; omega
  · obtain ⟨hq, tail⟩ := h
    cases res with
    | hit => exact tail
    | unknown => exact PredFramesHitOk.mono (Nat.zero_le _) tail
    | miss =>
      refine PredFramesHitOk.mono ?_ tail
      rcases hfn : lr par { rq with copy := rq.copy - 1 } with j | _ | _ <;>
        dsimp only [hitSlots] <;> first | omega |
          have := hlr par _ j hfn; dsimp only at this; rw [Nat.sub_add_cancel hq] at this; omega

/-- Given lower-budget searches whose hits lie below the slot count of their query, every hit of
`predRunWith` lies below the slot count `q.limit` of its query. -/
theorem predRunWith_hit_lt {lp : PredPar F → PredQuery → PrevResult}
    {lr : PredPar F → RepQuery → PrevResult} (hlp : ∀ par q j, lp par q = .hit j → j < q.limit)
    (hlr : ∀ par rq j, lr par rq = .hit j → j < (rq.copy + 1) * rq.arity) :
    ∀ par q j, predRunWith lp lr par q = .hit j → j < q.limit := by
  intro par q j hj
  have hfin := Function.Iterate.rec (PredHitOk q.limit) (f := predMachineStep lp lr par)
    (a := .desc q []) (le_rfl : PredFramesHitOk q.limit q.limit []) (fun st h => by
      cases st with
      | desc q' frs => exact predDescStep_hitOk par h
      | unwind res frs => exact predUnwindStep_hitOk hlp hlr par h) (2 * q.fuel + 1)
  unfold predRunWith at hj
  split at hj
  · rename_i heq
    rwa [heq, hj] at hfin
  · cases hj

omit [DagCodeFamily F] [DagCodeFamilySums F] in
/-- Given a search and a retry loop whose hits lie below the slots of their queries, every hit of
`repRunWith` lies below the slots `(rq.copy + 1) * rq.arity` of the copies up to `rq.copy`. -/
theorem repRunWith_hit_lt {search : PredPar F → PredQuery → PrevResult}
    {retry : PredPar F → RepQuery → PrevResult}
    (hs : ∀ par q j, search par q = .hit j → j < q.limit)
    (hr : ∀ par rq j, retry par rq = .hit j → j < (rq.copy + 1) * rq.arity) :
    ∀ par rq j, repRunWith search retry par rq = .hit j → j < (rq.copy + 1) * rq.arity := by
  rintro par ⟨n, Ac, lo, hi, qLo, fuel, c, steps, target, q⟩ j hj
  dsimp only [repRunWith] at hj ⊢
  split at hj
  · rename_i i h
    cases hj
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (hs par _ i h) _
  · contradiction
  · split at hj
    · contradiction
    · exact (hr par _ j hj).trans_le (Nat.mul_le_mul_right Ac (Nat.succ_le_succ (Nat.sub_le q 1)))

private theorem argPrevPredPair_hit_lt : ∀ b,
    (∀ par q j, (argPrevPredPair (F := F) b).1 par q = .hit j → j < q.limit) ∧
      ∀ par rq j, (argPrevPredPair (F := F) b).2 par rq = .hit j → j < (rq.copy + 1) * rq.arity
  | 0 => by constructor <;> intro _ _ _ h <;> cases h
  | b + 1 =>
    have ih := argPrevPredPair_hit_lt b
    have h := predRunWith_hit_lt ih.1 ih.2
    ⟨h, repRunWith_hit_lt h ih.2⟩

/-- Every hit of `argPrevPredBounded` lies before the cutoff `k`, on every `Dag`. -/
theorem argPrevPredBounded_hit_lt {b : ℕ} {D : Dag WireExpr SubstExpr F} {K : DagCache}
    {AG : List Bool} {outSteps outFuel fuel i : ℕ} {steps : List PredStep} {target lo hi k j : ℕ}
    (h : argPrevPredBounded b D K AG outSteps outFuel fuel i steps target lo hi k = .hit j) :
    j < k :=
  (argPrevPredPair_hit_lt (b + 1)).1 _ _ j h

end Cslib.Circuits.Boolean
