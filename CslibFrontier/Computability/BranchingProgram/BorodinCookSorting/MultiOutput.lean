/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Basic

/-!
# Multi-output deterministic `R`-way branching programs

Defines multi-output deterministic `R`-way branching programs emitting a sequential write-only
output stream (`MultiOutputBranchingProgram`), together with:
* topological node sequences (`MultiOutputBranchingProgram.Nodes`), output evaluation (`eval`),
  query-time semantics (`evalTime`, `RunsInTime`), queried-coordinate locality (`queriedCoords`),
  and single-bit `BranchingProgram` embedding (`ofBranchingProgram`);
* step-indexed phase stepping with once-only sink emission (`iterState`, `emitFromState`);
* time-bounded compilation from finite ranked acyclic graphs
  (`Graph`, `Graph.exists_program_runsInTime`).

## Main definitions

* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Step`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Nodes`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram`: multi-output deterministic `R`-way
  branching programs with sequential write-only output streams.
* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.eval`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.evalTime`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.RunsInTime`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.ofBranchingProgram`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.iterState`,
  `Cslib.BranchingPrograms.MultiOutputBranchingProgram.emitFromState`: output stream, query
  time, single-bit `BranchingProgram` embedding, and step-indexed phase-stepping semantics.
* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Graph`: ranked graph representation.

## Main results

* `Cslib.BranchingPrograms.MultiOutputBranchingProgram.Graph.exists_program_runsInTime`:
  time-bounded compilation of ranked graphs to `MultiOutputBranchingProgram`.

## References

* [A. Borodin, S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*, *SIAM J. Comput.* 11(2):287–297][BorodinCook1982]
-/

public section

namespace Cslib.BranchingPrograms

/-- The action at a node of a multi-output deterministic branching program over inputs `ι → α`
emitting symbols in `Out` and transitioning to `Node`: either a sink emitting a final list of
outputs, or a query reading coordinate `i`, emitting `emit (x i)`, and moving to `next (x i)`. -/
inductive MultiOutputBranchingProgram.Step (ι α Out Node : Type*) where
  /-- A sink emitting `emit` and halting. -/
  | sink (emit : List Out)
  /-- A query reading `i`, emitting `emit (x i)`, and moving to `next (x i)`. -/
  | branch (i : ι) (emit : α → List Out) (next : α → Node)

namespace MultiOutputBranchingProgram

variable {ι α Out Node : Type*}

/-- A topologically ordered sequence of `n` nodes of a multi-output branching program: every branch
node moves only to strictly earlier nodes. -/
inductive Nodes (ι α Out : Type*) : ℕ → Type _ where
  /-- The empty sequence. -/
  | empty : Nodes ι α Out 0
  /-- Appending a node acting by `step` to `P`. -/
  | node {n : ℕ} (P : Nodes ι α Out n) (step : Step ι α Out (Fin n)) : Nodes ι α Out (n + 1)

namespace Nodes

/-- The output stream emitted starting from node `v` on input `x`. -/
@[expose]
def eval (x : ι → α) : {n : ℕ} → Nodes ι α Out n → Fin n → List Out
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink out => out
        | .branch i em next => em (x i) ++ P.eval x (next (x i)))
      (P.eval x) v

/-- The number of input queries made from node `v` on input `x` before reaching a sink. -/
@[expose]
def evalTime (x : ι → α) : {n : ℕ} → Nodes ι α Out n → Fin n → ℕ
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink _ => 0
        | .branch i _ next => P.evalTime x (next (x i)) + 1)
      (P.evalTime x) v

/-- The action at node `v`, with successors lifted into `Fin n`. -/
@[expose]
def stepOf : {n : ℕ} → Nodes ι α Out n → Fin n → Step ι α Out (Fin n)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink out => .sink out
        | .branch i em next => .branch i em fun a => (next a).castSucc)
      (fun u => match P.stepOf u with
        | .sink out => .sink out
        | .branch i em next => .branch i em fun a => (next a).castSucc)
      v

/-- Build a node sequence from a step function indexing into strictly earlier nodes. -/
@[expose]
def ofFn : {n : ℕ} → ((k : ℕ) → k < n → Step ι α Out (Fin k)) → Nodes ι α Out n
  | 0, _ => .empty
  | n + 1, f => .node (ofFn fun k hk => f k (Nat.lt_succ_of_lt hk)) (f n (Nat.lt_succ_self n))

/-- Lifting a step's successors by `Fin.castLE` (used to characterize `stepOf` on `ofFn`). -/
private def Step.mapNode {Node₁ Node₂ : Type*} (g : Node₁ → Node₂) :
    Step ι α Out Node₁ → Step ι α Out Node₂
  | .sink out => .sink out
  | .branch i em next => .branch i em (g ∘ next)

@[simp]
theorem eval_node_castSucc {n : ℕ} (P : Nodes ι α Out n) (step : Step ι α Out (Fin n))
    (x : ι → α) (v : Fin n) : (P.node step).eval x v.castSucc = P.eval x v := by
  simp only [eval, Fin.lastCases_castSucc]

@[simp]
theorem eval_node_last_sink {n : ℕ} (P : Nodes ι α Out n) (out : List Out) (x : ι → α) :
    (P.node (.sink out)).eval x (Fin.last n) = out := by
  simp only [eval, Fin.lastCases_last]

@[simp]
theorem eval_node_last_branch {n : ℕ} (P : Nodes ι α Out n) (i : ι) (em : α → List Out)
    (next : α → Fin n) (x : ι → α) :
    (P.node (.branch i em next)).eval x (Fin.last n) = em (x i) ++ P.eval x (next (x i)) := by
  simp only [eval, Fin.lastCases_last]

@[simp]
theorem evalTime_node_castSucc {n : ℕ} (P : Nodes ι α Out n) (step : Step ι α Out (Fin n))
    (x : ι → α) (v : Fin n) : (P.node step).evalTime x v.castSucc = P.evalTime x v := by
  simp only [evalTime, Fin.lastCases_castSucc]

@[simp]
theorem evalTime_node_last_sink {n : ℕ} (P : Nodes ι α Out n) (out : List Out) (x : ι → α) :
    (P.node (.sink out)).evalTime x (Fin.last n) = 0 := by
  simp only [evalTime, Fin.lastCases_last]

@[simp]
theorem evalTime_node_last_branch {n : ℕ} (P : Nodes ι α Out n) (i : ι) (em : α → List Out)
    (next : α → Fin n) (x : ι → α) :
    (P.node (.branch i em next)).evalTime x (Fin.last n) = P.evalTime x (next (x i)) + 1 := by
  simp only [evalTime, Fin.lastCases_last]

private theorem eval_and_evalTime_of_stepOf {n : ℕ} (P : Nodes ι α Out n) (x : ι → α) (v : Fin n) :
    match P.stepOf v with
    | .sink out => P.eval x v = out ∧ P.evalTime x v = 0
    | .branch i em next =>
        P.eval x v = em (x i) ++ P.eval x (next (x i)) ∧
        P.evalTime x v = P.evalTime x (next (x i)) + 1 := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last => cases step <;> simp [stepOf]
    | cast u =>
      specialize ih u
      simp only [stepOf, Fin.lastCases_castSucc]
      cases hsu : P.stepOf u <;>
        simpa only [hsu, eval_node_castSucc, evalTime_node_castSucc] using ih

/-- At a sink of `P.stepOf v`, `P.eval x v` emits the sink list and `P.evalTime x v = 0`. -/
theorem eval_of_stepOf_sink {n : ℕ} (P : Nodes ι α Out n) (x : ι → α)
    {v : Fin n} {out : List Out} (h : P.stepOf v = .sink out) :
    P.eval x v = out ∧ P.evalTime x v = 0 := by
  simpa only [h] using P.eval_and_evalTime_of_stepOf x v

/-- At a branch of `P.stepOf v`, `P.eval x v` prepends `em (x i)` and `P.evalTime` increments
by one. -/
theorem eval_of_stepOf_branch {n : ℕ} (P : Nodes ι α Out n) (x : ι → α)
    {v : Fin n} {i : ι} {em : α → List Out} {next : α → Fin n}
    (h : P.stepOf v = .branch i em next) :
    P.eval x v = em (x i) ++ P.eval x (next (x i)) ∧
      P.evalTime x v = P.evalTime x (next (x i)) + 1 := by
  simpa only [h] using P.eval_and_evalTime_of_stepOf x v

private theorem stepOf_ofFn :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n),
      (ofFn f).stepOf ⟨k, hk⟩ = Step.mapNode (Fin.castLE hk.le) (f k hk)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · have ih := stepOf_ofFn (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt
      change (ofFn _ |>.node _).stepOf (Fin.castSucc ⟨k, hlt⟩) = _
      simp only [stepOf, Fin.lastCases_castSucc, ih]
      cases f k (Nat.lt_succ_of_lt hlt) <;> rfl
    · change (ofFn _ |>.node (f k _)).stepOf (Fin.last k) = _
      simp only [stepOf, Fin.lastCases_last]
      cases f k (Nat.lt_succ_self k) <;> rfl

/-- A sink of `ofFn f` emits its output list. -/
theorem eval_ofFn_sink (x : ι → α) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n) {out : List Out},
      f k hk = .sink out → (ofFn f).eval x ⟨k, hk⟩ = out := fun {_} f k hk {_} hf =>
  (eval_of_stepOf_sink (ofFn f) x ((stepOf_ofFn f k hk).trans (congrArg _ hf))).1

/-- A query node of `ofFn f` emits `em (x i)` followed by the output from `next (x i)`. -/
theorem eval_ofFn_branch (x : ι → α) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n) {i : ι}
      {em : α → List Out} {next : α → Fin k}, f k hk = .branch i em next →
        (ofFn f).eval x ⟨k, hk⟩ = em (x i) ++ (ofFn f).eval x ((next (x i)).castLE hk.le) :=
  fun {_} f k hk {_ _ _} hf =>
    (eval_of_stepOf_branch (ofFn f) x ((stepOf_ofFn f k hk).trans (congrArg _ hf))).1

/-- A sink of `ofFn f` makes `0` queries. -/
theorem evalTime_ofFn_sink (x : ι → α) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n) {out : List Out},
      f k hk = .sink out → (ofFn f).evalTime x ⟨k, hk⟩ = 0 := fun {_} f k hk {_} hf =>
  (eval_of_stepOf_sink (ofFn f) x ((stepOf_ofFn f k hk).trans (congrArg _ hf))).2

/-- A query node of `ofFn f` makes one query plus the queries from `next (x i)`. -/
theorem evalTime_ofFn_branch (x : ι → α) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → Step ι α Out (Fin k)) (k : ℕ) (hk : k < n) {i : ι}
      {em : α → List Out} {next : α → Fin k}, f k hk = .branch i em next →
        (ofFn f).evalTime x ⟨k, hk⟩ = (ofFn f).evalTime x ((next (x i)).castLE hk.le) + 1 :=
  fun {_} f k hk {_ _ _} hf =>
    (eval_of_stepOf_branch (ofFn f) x ((stepOf_ofFn f k hk).trans (congrArg _ hf))).2

/-- Set of input coordinates queried when executing `P` from node `v` on input `x`. -/
@[expose]
def queriedCoords [DecidableEq ι] (x : ι → α) :
    {n : ℕ} → Nodes ι α Out n → Fin n → Finset ι
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink _ => ∅
        | .branch i _ next => insert i (P.queriedCoords x (next (x i))))
      (P.queriedCoords x) v

/-- The number of queried coordinates starting from `v` is at most `P.evalTime x v`. -/
theorem card_queriedCoords_le [DecidableEq ι] (x : ι → α) :
    ∀ {n : ℕ} (P : Nodes ι α Out n) (v : Fin n), (P.queriedCoords x v).card ≤ P.evalTime x v
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink _ => simp [queriedCoords]
      | branch i _ next =>
        simp only [queriedCoords, Fin.lastCases_last, evalTime_node_last_branch]
        exact (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (P.card_queriedCoords_le x _) 1)
    | cast u =>
      simp only [queriedCoords, Fin.lastCases_castSucc, evalTime_node_castSucc]
      exact P.card_queriedCoords_le x u

/-- Two inputs agreeing on every coordinate in `P.queriedCoords x v` produce the same output from
node `v`. -/
theorem eval_eq_of_eq_on_queriedCoords [DecidableEq ι] {x y : ι → α} :
    ∀ {n : ℕ} (P : Nodes ι α Out n) (v : Fin n),
      (∀ i ∈ P.queriedCoords x v, y i = x i) → P.eval y v = P.eval x v
  | _, .empty, v, _ => v.elim0
  | _, .node P step, v, h => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink _ => simp
      | branch i em next =>
        simp only [queriedCoords, Fin.lastCases_last, Finset.mem_insert] at h
        simp only [eval_node_last_branch, h i (Or.inl rfl)]
        exact congrArg (em (x i) ++ ·)
          (P.eval_eq_of_eq_on_queriedCoords (next (x i)) fun j hj => h j (Or.inr hj))
    | cast u =>
      simp only [queriedCoords, Fin.lastCases_castSucc] at h
      simpa only [eval_node_castSucc] using P.eval_eq_of_eq_on_queriedCoords u h

private theorem evalTime_lt {n : ℕ} (P : Nodes ι α Out n) (x : ι → α) (v : Fin n) :
    P.evalTime x v < n := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink _ => simp
      | branch i _ next =>
        rw [evalTime_node_last_branch]
        exact Nat.succ_lt_succ (ih (next (x i)))
    | cast u =>
      rw [evalTime_node_castSucc]
      exact (ih u).trans (Nat.lt_succ_self _)

/-- Lift single-bit `BranchingProgram.Nodes` into `MultiOutputBranchingProgram.Nodes` emitting
`[b]` at each `.sink b`. -/
private def ofBranchingProgramNodes : {n : ℕ} → BranchingProgram.Nodes ι α n → Nodes ι α Bool n
  | _, .empty => .empty
  | _, .node P (.sink b) => .node (ofBranchingProgramNodes P) (.sink [b])
  | _, .node P (.branch i next) => .node (ofBranchingProgramNodes P) (.branch i (fun _ => []) next)

private theorem eval_ofBranchingProgramNodes (x : ι → α) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n),
      (ofBranchingProgramNodes P).eval x v = [P.eval x v]
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [ofBranchingProgramNodes]
      | branch i next =>
        simp [ofBranchingProgramNodes, eval_ofBranchingProgramNodes x P]
    | cast u =>
      cases step <;> simp [ofBranchingProgramNodes, eval_ofBranchingProgramNodes x P]

end Nodes

end MultiOutputBranchingProgram

/-- A *multi-output deterministic `R`-way branching program* over inputs `ι → α` emitting a
sequential write-only output stream in `List Out`: a topologically ordered DAG of `size` nodes with
a start node (an ordered write-only variant of the multi-output `R`-way branching-program model of
[BorodinCook1982]). -/
structure MultiOutputBranchingProgram (ι α Out : Type*) where
  /-- Number of nodes in the branching program. -/
  {size : ℕ}
  /-- Nodes in topological order. -/
  nodes : MultiOutputBranchingProgram.Nodes ι α Out size
  /-- Start node. -/
  start : Fin size

namespace MultiOutputBranchingProgram

variable {ι α Out Node : Type*}

/-- The output stream produced by `P` on input `x`. -/
@[expose]
def eval (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) : List Out :=
  P.nodes.eval x P.start

/-- The number of input queries made by `P` on input `x`. -/
@[expose]
def evalTime (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) : ℕ :=
  P.nodes.evalTime x P.start

/-- `P` runs in time `T` when it makes at most `T` input queries on every input; canonical
`Turing.MultiTapeTM` machines lower directly to this bound via
`Turing.MultiTapeTM.exists_multiOutputBranchingProgram_runsInTime`. -/
@[expose]
def RunsInTime (P : MultiOutputBranchingProgram ι α Out) (T : ℕ) : Prop :=
  ∀ x, P.evalTime x ≤ T

/-- Every execution of a DAG branching program makes strictly fewer than `P.size` queries. -/
theorem evalTime_lt_size (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) :
    P.evalTime x < P.size :=
  P.nodes.evalTime_lt x P.start

/-- Canonical embedding of a single-bit `BranchingProgram` as a `MultiOutputBranchingProgram`. -/
def ofBranchingProgram (P : BranchingProgram ι α) : MultiOutputBranchingProgram ι α Bool where
  nodes := Nodes.ofBranchingProgramNodes P.nodes
  start := P.start

@[simp]
theorem size_ofBranchingProgram (P : BranchingProgram ι α) :
    (ofBranchingProgram P).size = P.size := by rfl

@[simp]
theorem eval_ofBranchingProgram (P : BranchingProgram ι α) (x : ι → α) :
    (ofBranchingProgram P).eval x = [P.eval x] :=
  Nodes.eval_ofBranchingProgramNodes x P.nodes P.start

/-! #### Phase stepping with once-only sink emission -/

/-- Advance execution state `(v, done)` by one step on input `x`. Reaching a sink for the first
time flips `done` to `true` so its output is emitted exactly once. -/
private def oneStepState (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (st : Fin P.size × Bool) : Fin P.size × Bool :=
  if st.2 then st
  else match P.nodes.stepOf st.1 with
    | .sink _ => (st.1, true)
    | .branch i _ next => (next (x i), false)

/-- Iterated execution state after `t` steps. -/
def iterState (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) (t : ℕ)
    (st : Fin P.size × Bool) : Fin P.size × Bool :=
  (P.oneStepState x)^[t] st

/-- Output symbols emitted during `t` steps starting from state `st`. -/
def emitFromState (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) :
    Fin P.size × Bool → ℕ → List Out
  | _, 0 => []
  | (_, true), _ + 1 => []
  | (v, false), t + 1 =>
    match P.nodes.stepOf v with
    | .sink out => out
    | .branch i em next => em (x i) ++ P.emitFromState x (next (x i), false) t

@[local simp]
private theorem iterState_true (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (v : Fin P.size) (t : ℕ) : P.iterState x t (v, true) = (v, true) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterState, Function.iterate_succ_apply, oneStepState]
    exact ih

/-- Zero steps emit nothing from any execution state. -/
@[simp]
theorem emitFromState_zero (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (st : Fin P.size × Bool) : P.emitFromState x st 0 = [] := by
  unfold emitFromState
  rfl

/-- Once a sink has been emitted (`done = true`), no further symbols are emitted. -/
theorem emitFromState_true (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (v : Fin P.size) (t : ℕ) : P.emitFromState x (v, true) t = [] := by
  cases t <;> rfl

/-- Executing one or more steps from an active sink node emits its sink output once. -/
theorem emitFromState_sink (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    {v : Fin P.size} {out : List Out} (q : ℕ) (h : P.nodes.stepOf v = .sink out) :
    P.emitFromState x (v, false) (q + 1) = out := by
  simp only [emitFromState, h]

/-- Executing `q + 1` steps from an active branch node emits `em (x i)` and continues for `q`
steps from the chosen successor. -/
theorem emitFromState_branch (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    {v : Fin P.size} {i : ι} {em : α → List Out} {next : α → Fin P.size} (q : ℕ)
    (h : P.nodes.stepOf v = .branch i em next) :
    P.emitFromState x (v, false) (q + 1) =
      em (x i) ++ P.emitFromState x (next (x i), false) q := by
  simp only [emitFromState, h]

/-- Output emitted over `t₁ + t₂` steps splits at the state reached after `t₁` steps. -/
theorem emitFromState_add (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) :
    ∀ (t₁ t₂ : ℕ) (st : Fin P.size × Bool),
      P.emitFromState x st (t₁ + t₂) =
        P.emitFromState x st t₁ ++ P.emitFromState x (P.iterState x t₁ st) t₂
  | 0, _, _ => by simp [iterState]
  | t₁ + 1, t₂, (v, true) => by simp [emitFromState_true]
  | t₁ + 1, t₂, (v, false) => by
    rw [Nat.succ_add]
    cases h : P.nodes.stepOf v with
    | sink out =>
      rw [P.emitFromState_sink x _ h, P.emitFromState_sink x _ h]
      have hst : P.iterState x (t₁ + 1) (v, false) = (v, true) := by
        rw [iterState, Function.iterate_succ_apply]
        simpa only [iterState, oneStepState, h, Bool.false_eq_true, ↓reduceIte] using
          iterState_true P x v t₁
      rw [hst, emitFromState_true, List.append_nil]
    | branch i em next =>
      rw [P.emitFromState_branch x _ h, P.emitFromState_branch x _ h, List.append_assoc]
      have hst : P.iterState x (t₁ + 1) (v, false) = P.iterState x t₁ (next (x i), false) := by
        simp [iterState, Function.iterate_succ_apply, oneStepState, h]
      rw [hst]
      exact congrArg (em (x i) ++ ·) (emitFromState_add P x t₁ t₂ (next (x i), false))

/-- Running for strictly more than `P.nodes.evalTime x v` steps produces the full output
`P.nodes.eval x v`. -/
theorem emitFromState_eq_eval_of_evalTime_lt (P : MultiOutputBranchingProgram ι α Out)
    (x : ι → α) :
    ∀ (t : ℕ) (v : Fin P.size), P.nodes.evalTime x v < t →
      P.emitFromState x (v, false) t = P.nodes.eval x v
  | 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | t + 1, v, ht => by
    cases h : P.nodes.stepOf v with
    | sink out =>
      rw [P.emitFromState_sink x t h, (P.nodes.eval_of_stepOf_sink x h).1]
    | branch i em next =>
      obtain ⟨heval, htime⟩ := P.nodes.eval_of_stepOf_branch x h
      rw [P.emitFromState_branch x t h, heval]
      exact congrArg (em (x i) ++ ·)
        (emitFromState_eq_eval_of_evalTime_lt P x t (next (x i)) (by omega))

/-- Output emitted across `r` consecutive phases of `q` steps equals the concatenation of each
phase's emitted slice. -/
theorem emitFromState_mul_eq_flatMap (P : MultiOutputBranchingProgram ι α Out) (x : ι → α)
    (q : ℕ) :
    ∀ (r : ℕ) (st : Fin P.size × Bool),
      P.emitFromState x st (r * q) =
        ((List.range r).map fun p => P.emitFromState x (P.iterState x (p * q) st) q).flatten
  | 0, _ => by simp
  | r + 1, st => by
    rw [Nat.succ_mul, emitFromState_add, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, emitFromState_mul_eq_flatMap P x q r st]

/-! #### Ranked graph compilation (`Graph`) -/

/-- A multi-output branching program described as a ranked acyclic graph on `Node`. -/
structure Graph (ι α Out Node : Type*) where
  /-- Start node. -/
  start : Node
  /-- Action at each node. -/
  node : Node → Step ι α Out Node
  /-- Rank strictly decreasing along every branch edge. -/
  rank : Node → ℕ
  /-- Every branch edge strictly decreases `rank`. -/
  rank_lt : ∀ v i em next a, node v = .branch i em next → rank (next a) < rank v

namespace Graph

/-- Evaluate a ranked graph starting from node `v` by well-founded recursion on `G.rank v`. -/
@[expose]
def evalNode (G : Graph ι α Out Node) (x : ι → α) (v : Node) : List Out :=
  match _h : G.node v with
  | .sink out => out
  | .branch i em next => em (x i) ++ G.evalNode x (next (x i))
termination_by G.rank v
decreasing_by exact G.rank_lt v i em next (x i) _h

theorem evalNode_sink (G : Graph ι α Out Node) (x : ι → α) {v : Node} {out : List Out}
    (h : G.node v = .sink out) : G.evalNode x v = out := by
  rw [evalNode]
  split <;> simp_all

theorem evalNode_branch (G : Graph ι α Out Node) (x : ι → α) {v : Node} {i : ι}
    {em : α → List Out} {next : α → Node} (h : G.node v = .branch i em next) :
    G.evalNode x v = em (x i) ++ G.evalNode x (next (x i)) := by
  rw [evalNode]
  split <;> simp_all

@[instance_reducible]
private noncomputable def rankOrder [Fintype Node] (G : Graph ι α Out Node) : LinearOrder Node :=
  LinearOrder.lift' (fun v => toLex (G.rank v, Fintype.equivFin Node v)) fun _ _ h =>
    (Fintype.equivFin Node).injective (congrArg (fun p => (ofLex p).2) h)

private noncomputable def index [Fintype Node] (G : Graph ι α Out Node) :
    Node ≃ Fin (Fintype.card Node) :=
  letI := G.rankOrder
  (monoEquivOfFin Node rfl).symm.toEquiv

private theorem index_lt_index [Fintype Node] (G : Graph ι α Out Node) {u v : Node}
    (h : G.rank u < G.rank v) : G.index u < G.index v := by
  let := G.rankOrder
  exact (monoEquivOfFin Node rfl).symm.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

private noncomputable def stepAt [Fintype Node] (G : Graph ι α Out Node)
    (k : ℕ) (hk : k < Fintype.card Node) : Step ι α Out (Fin k) :=
  match h : G.node (G.index.symm ⟨k, hk⟩) with
  | .sink out => .sink out
  | .branch i em next => .branch i em fun a =>
    ⟨G.index (next a), by
      have hlt := G.index_lt_index (G.rank_lt _ i em next a h)
      rw [Equiv.apply_symm_apply] at hlt
      exact hlt⟩

private theorem eval_and_evalTime_stepAt [Fintype Node] (G : Graph ι α Out Node) (x : ι → α)
    (v : Node) :
    (Nodes.ofFn G.stepAt).eval x (G.index v) = G.evalNode x v ∧
    (Nodes.ofFn G.stepAt).evalTime x (G.index v) ≤ G.rank v := by
  have hk : G.node (G.index.symm ⟨(G.index v).val, (G.index v).isLt⟩) = G.node v := by
    rw [Fin.eta, Equiv.symm_apply_apply]
  cases hnv : G.node v with
  | sink out =>
    have hst : G.stepAt (G.index v).val (G.index v).isLt = .sink out := by
      unfold stepAt
      split <;> rename_i heq <;> rw [hk, hnv] at heq <;> cases heq
      rfl
    exact ⟨(Nodes.eval_ofFn_sink x G.stepAt _ _ hst).trans (G.evalNode_sink x hnv).symm,
      (Nodes.evalTime_ofFn_sink x G.stepAt _ _ hst).trans_le (Nat.zero_le _)⟩
  | branch i em next =>
    have hst : G.stepAt (G.index v).val (G.index v).isLt =
        .branch i em
          (fun a => ⟨(G.index (next a)).val, G.index_lt_index (G.rank_lt v i em next a hnv)⟩) := by
      unfold stepAt
      split <;> rename_i heq <;> rw [hk, hnv] at heq <;> cases heq
      rfl
    have hlt : G.rank (next (x i)) < G.rank v := G.rank_lt v i em next (x i) hnv
    obtain ⟨heval, htime⟩ := G.eval_and_evalTime_stepAt x (next (x i))
    refine ⟨?_, ?_⟩
    · rw [G.evalNode_branch x hnv, ← heval]
      exact Nodes.eval_ofFn_branch x G.stepAt _ _ hst
    · rw [Nodes.evalTime_ofFn_branch x G.stepAt _ _ hst]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt htime hlt)
termination_by G.rank v

/-- **Time-bounded compilation of a ranked graph**: any finite ranked graph compiles to a
`MultiOutputBranchingProgram` of size `Fintype.card Node` computing `G.evalNode · G.start` in time
at most `G.rank G.start`. -/
theorem exists_program_runsInTime [Fintype Node]
    (G : Graph ι α Out Node) :
    ∃ P : MultiOutputBranchingProgram ι α Out,
      P.size = Fintype.card Node ∧
      (∀ x, P.eval x = G.evalNode x G.start) ∧
      P.RunsInTime (G.rank G.start) :=
  ⟨⟨Nodes.ofFn G.stepAt, G.index G.start⟩, rfl,
    fun x => (G.eval_and_evalTime_stepAt x G.start).1,
    fun x => (G.eval_and_evalTime_stepAt x G.start).2⟩

end Graph

end MultiOutputBranchingProgram

end Cslib.BranchingPrograms
