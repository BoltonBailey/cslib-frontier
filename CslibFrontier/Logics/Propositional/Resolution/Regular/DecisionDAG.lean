/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DAG
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Regular resolution and read-once clause search

A decision DAG can have arbitrary leaf labels. For clause search, `FindsFalsifiedClause`
requires a leaf to return a clause of the formula that the input falsifies. The translations in
`CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG` preserve the size bound.
Pruning the search tree of a tree-like derivation gives the inclusion in regular resolution.
-/

public section

namespace Cslib.Logic.PL

/-! ### 3. Read-Once Decision DAGs, Exact Equivalence, and `Tree-Like ⊆ Regular` -/

section DecisionDAGSection

variable {V : Type*}

/-- A single node in a bottom-up decision DAG over variables `V` with leaf labels in `α`: either a
leaf `a : α` or a Boolean variable branch on `v` pointing to `zero, one : Fin m`. Unlike
`Cslib.BranchingPrograms.BranchingProgram` (which outputs `Bool`), leaves carry arbitrary search
labels `α` (instantiated to `Clause V` for `Search(φ)`). -/
inductive DecisionStep (V α : Type*) (m : ℕ) : Type _
  | leaf (a : α) : DecisionStep V α m
  | branch (v : V) (zero one : Fin m) : DecisionStep V α m

/-- Evaluation of a decision DAG starting from node `i` on Boolean assignment `σ`. -/
def decisionDAGEval {α : Type*} {n : ℕ} (step : (i : Fin n) → DecisionStep V α i.val)
    (i : Fin n) (σ : V → Bool) : α :=
  match step i with
  | .leaf a => a
  | .branch v zero one =>
      if σ v then decisionDAGEval step ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ σ
      else decisionDAGEval step ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ σ
termination_by i.val

@[simp] theorem decisionDAGEval_leaf {α : Type*} {n : ℕ}
    (step : (i : Fin n) → DecisionStep V α i.val) {i : Fin n} {a : α}
    (h : step i = .leaf a) (σ : V → Bool) : decisionDAGEval step i σ = a := by
  rw [decisionDAGEval, h]

theorem decisionDAGEval_branch {α : Type*} {n : ℕ}
    (step : (i : Fin n) → DecisionStep V α i.val) {i : Fin n} {v : V} {zero one : Fin i.val}
    (h : step i = .branch v zero one) (σ : V → Bool) :
    decisionDAGEval step i σ =
      if σ v then decisionDAGEval step ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ σ
      else decisionDAGEval step ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ σ := by
  rw [decisionDAGEval, h]

/-- A bottom-up **Decision DAG** (search branching program) over variables `V` with outputs in `α`.
Differs from `Cslib.BranchingPrograms.BranchingProgram` and the read-once variants in
`ReadOnce.lean` by carrying arbitrary leaf outputs `α` (used here with `α = Clause V` to represent
`Search(φ)` witnesses) and enforcing topological acyclicity directly via `Fin i.val` indices. -/
structure DecisionDAG (V α : Type*) where
  /-- Number of nodes in the DAG. -/
  size : ℕ
  /-- Node instructions, topologically ordered so branches point strictly below `< i`. -/
  step : (i : Fin size) → DecisionStep V α i.val
  /-- Entry (root) node of the DAG. -/
  start : Fin size

namespace DecisionDAG

variable {α : Type*}

/-- Evaluate `D` starting from node `i` on assignment `σ`. -/
abbrev evalFrom (D : DecisionDAG V α) (i : Fin D.size) (σ : V → Bool) : α :=
  decisionDAGEval D.step i σ

/-- Output of `D` on assignment `σ`, starting from `D.start`. -/
abbrev eval (D : DecisionDAG V α) (σ : V → Bool) : α :=
  D.evalFrom D.start σ

/-- Sequence of variables queried along a path from node `i` down to a leaf of `D`. -/
inductive Path (D : DecisionDAG V α) : Fin D.size → List V → Prop
  | leaf {i : Fin D.size} {a : α} : D.step i = .leaf a → Path D i []
  | branch_zero {i : Fin D.size} {v : V} {zero one : Fin i.val} {vs : List V} :
      D.step i = .branch v zero one →
      Path D ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ vs →
      Path D i (v :: vs)
  | branch_one {i : Fin D.size} {v : V} {zero one : Fin i.val} {vs : List V} :
      D.step i = .branch v zero one →
      Path D ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ vs →
      Path D i (v :: vs)

/-- `D` is **read-once** (an ROBP / FBDD) if no path from `D.start` to a leaf queries any
variable more than once. -/
@[expose] def IsReadOnce (D : DecisionDAG V α) : Prop :=
  ∀ vs, Path D D.start vs → vs.Nodup

/-- `D` solves the falsified-clause search problem `Search(φ)` if for every assignment `σ`, `D`
outputs a clause `c ∈ φ` falsified by `σ`. -/
@[expose] def FindsFalsifiedClause (D : DecisionDAG V (Clause V)) (φ : CNF V) : Prop :=
  ∀ σ : V → Bool, D.eval σ ∈ φ ∧ (D.eval σ).eval σ = false

end DecisionDAG

/-- Every node admits a path to a leaf, since branch indices strictly decrease. -/
theorem DecisionDAG.exists_path_from {α : Type*} (D : DecisionDAG V α) (i : Fin D.size) :
    ∃ vs, D.Path i vs := by
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    cases hs : D.step i with
    | leaf _ => exact ⟨[], .leaf hs⟩
    | branch v zero one =>
      obtain ⟨vs, hvs⟩ := ih ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ zero.isLt
      exact ⟨v :: vs, .branch_zero hs hvs⟩

namespace CNF

variable {φ : CNF V}

section ResolutionToDecision

variable [DecidableEq V]

/-- Convert a Resolution DAG refutation of `φ` into a Decision DAG of the exact same size. -/
@[expose] def ResolutionDAG.toDecisionDAG (P : ResolutionDAG φ) : DecisionDAG V (Clause V) where
  size := P.size
  step i := match P.step i with
    | .mem c => .leaf c
    | .resolve v l r => .branch v l r
  start := P.root

/-- The clause-search translation preserves the sequence of pivot variables on every path. -/
theorem ResolutionDAG.dagPath_iff_toDecisionDAG_path (P : ResolutionDAG φ) :
    ∀ (i : Fin P.size) (vs : List V),
      P.DAGPath i vs ↔ P.toDecisionDAG.Path i vs := by
  have hres {k : Fin P.toDecisionDAG.size} {v : V} {zero one : Fin k.val}
      (hm : P.toDecisionDAG.step k = .branch v zero one) : P.step k = .resolve v zero one := by
    cases hs : P.step k with
    | mem _ => simp only [ResolutionDAG.toDecisionDAG, hs, reduceCtorEq] at hm
    | resolve _ _ _ =>
      rcases DecisionStep.branch.inj (by simpa only [ResolutionDAG.toDecisionDAG, hs] using hm) with
        ⟨rfl, rfl, rfl⟩
      rfl
  have bwd (j : Fin P.toDecisionDAG.size) (vs : List V) (h : P.toDecisionDAG.Path j vs) :
      P.DAGPath j vs := by
    induction h with
    | @leaf k _ hm =>
      cases hs : P.step k with
      | mem _ => exact .mem hs
      | resolve _ _ _ => simp only [ResolutionDAG.toDecisionDAG, hs, reduceCtorEq] at hm
    | branch_zero hm _ ih => exact .resolve_left (hres hm) ih
    | branch_one hm _ ih => exact .resolve_right (hres hm) ih
  refine fun i vs => ⟨fun h => ?_, bwd i vs⟩
  induction h with
  | @mem _ c hm => exact .leaf (a := c) (by simp only [ResolutionDAG.toDecisionDAG, hm])
  | @resolve_left _ _ _ r _ hm _ ih =>
    exact .branch_zero (one := r) (by simp only [ResolutionDAG.toDecisionDAG, hm]) ih
  | @resolve_right _ _ l _ _ hm _ ih =>
    exact .branch_one (zero := l) (by simp only [ResolutionDAG.toDecisionDAG, hm]) ih

theorem ResolutionDAG.isReadOnce_toDecisionDAG {P : ResolutionDAG φ} (hreg : P.IsRegular) :
    P.toDecisionDAG.IsReadOnce := fun vs h =>
  hreg vs ((P.dagPath_iff_toDecisionDAG_path P.root vs).2 h)

theorem ResolutionDAG.findsFalsifiedClause_toDecisionDAG (P : ResolutionDAG φ) :
    P.toDecisionDAG.FindsFalsifiedClause φ := fun σ => by
  have hspec : ∀ (i : Fin P.toDecisionDAG.size), (P.clause i).eval σ = false →
      P.toDecisionDAG.evalFrom i σ ∈ φ ∧ (P.toDecisionDAG.evalFrom i σ).eval σ = false := by
    intro i
    induction i using Fin.strong_induction_on with
    | _ i ih =>
      intro hfalse
      cases hs : P.step i with
      | mem c =>
        simp only [DecisionDAG.evalFrom, decisionDAGEval_leaf P.toDecisionDAG.step
          (show P.toDecisionDAG.step i = .leaf c by simp [ResolutionDAG.toDecisionDAG, hs])]
        simp only [ResolutionDAG.clause, dagClause_mem P.step hs] at hfalse
        exact ⟨by simpa only [DAGStepValid, hs] using P.valid i, hfalse⟩
      | resolve v l r =>
        simp only [DecisionDAG.evalFrom, decisionDAGEval_branch P.toDecisionDAG.step
          (show P.toDecisionDAG.step i = .branch v l r by simp [ResolutionDAG.toDecisionDAG, hs])]
        simp only [ResolutionDAG.clause, dagClause_resolve P.step hs,
          Clause.eval_eq_false_iff] at hfalse
        cases hσv : σ v <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact ih ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ l.isLt
            ((Clause.eval_eq_false_iff _ _).2 fun lit hlit =>
              if h : lit = (v, true) then by simp [h, hσv]
              else hfalse lit (Clause.mem_resolvent.2 (Or.inl ⟨hlit, h⟩)))
        · exact ih ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ r.isLt
            ((Clause.eval_eq_false_iff _ _).2 fun lit hlit =>
              if h : lit = (v, false) then by simp [h, hσv]
              else hfalse lit (Clause.mem_resolvent.2 (Or.inr ⟨hlit, h⟩)))
  exact hspec P.root (by simp [ResolutionDAG.clause, P.root_eq_nil, Clause.eval])

end ResolutionToDecision

section DecisionToResolution

private inductive DecisionPrefix {α : Type*} (D : DecisionDAG V α) :
    Fin D.size → List (V × Bool) → Prop
  | start : DecisionPrefix D D.start []
  | branch_zero {i : Fin D.size} {v : V} {zero one : Fin i.val} {ctx : List (V × Bool)} :
      DecisionPrefix D i ctx →
      D.step i = .branch v zero one →
      DecisionPrefix D ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ (ctx ++ [(v, false)])
  | branch_one {i : Fin D.size} {v : V} {zero one : Fin i.val} {ctx : List (V × Bool)} :
      DecisionPrefix D i ctx →
      D.step i = .branch v zero one →
      DecisionPrefix D ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ (ctx ++ [(v, true)])

private def DecisionReachable {α : Type*} (D : DecisionDAG V α) (i : Fin D.size) : Prop :=
  ∃ ctx, DecisionPrefix D i ctx

private theorem decisionPrefix_append_path {α : Type*} {D : DecisionDAG V α}
    {i : Fin D.size} {ctx : List (V × Bool)} (hpre : DecisionPrefix D i ctx)
    {vs : List V} (hpath : D.Path i vs) :
    D.Path D.start (ctx.map Prod.fst ++ vs) := by
  induction hpre generalizing vs with
  | start => simpa using hpath
  | branch_zero _ hs ih =>
    simpa [List.map_append, List.append_assoc] using ih (.branch_zero hs hpath)
  | branch_one _ hs ih =>
    simpa [List.map_append, List.append_assoc] using ih (.branch_one hs hpath)

private theorem evalFrom_eq_of_decisionPrefix {α : Type*} {D : DecisionDAG V α}
    {i : Fin D.size} {ctx : List (V × Bool)}
    (hpre : DecisionPrefix D i ctx) (σ : V → Bool)
    (hag : ∀ p ∈ ctx, σ p.1 = p.2) :
    D.eval σ = D.evalFrom i σ := by
  induction hpre with
  | start => rfl
  | @branch_zero _ v _ _ _ _ hs ih =>
    rw [ih fun p hp => hag p (List.mem_append_left _ hp), DecisionDAG.evalFrom,
      decisionDAGEval_branch _ hs]
    simp [hag (v, false) (by simp)]
  | @branch_one _ v _ _ _ _ hs ih =>
    rw [ih fun p hp => hag p (List.mem_append_left _ hp), DecisionDAG.evalFrom,
      decisionDAGEval_branch _ hs]
    simp [hag (v, true) (by simp)]

private def assignFromList [DecidableEq V] : List (V × Bool) → V → Bool
  | [], _ => false
  | (v, b) :: rest, w => if w = v then b else assignFromList rest w

private theorem assignFromList_agrees [DecidableEq V] {ctx : List (V × Bool)}
    (hnd : (ctx.map Prod.fst).Nodup) :
    ∀ p ∈ ctx, assignFromList ctx p.1 = p.2 := by
  induction ctx with
  | nil => exact fun _ hp => nomatch hp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hptl
    · simp [assignFromList]
    · have hne : p.1 ≠ hd.1 := fun heq => hnd.1 ⟨p, hptl, heq⟩
      simp only [assignFromList, hne, ↓reduceIte]
      exact ih hnd.2 p hptl

private theorem prefix_nodup_and_notMem {α : Type*} {D : DecisionDAG V α}
    (hro : D.IsReadOnce) {i : Fin D.size} {ctx : List (V × Bool)}
    (hpre : DecisionPrefix D i ctx) {v : V} {zero one : Fin i.val}
    (hs : D.step i = .branch v zero one) :
    (ctx.map Prod.fst).Nodup ∧ v ∉ ctx.map Prod.fst := by
  obtain ⟨vs, hvs⟩ := D.exists_path_from ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
  have hnd := List.nodup_append.1 (hro _ (decisionPrefix_append_path hpre (.branch_zero hs hvs)))
  exact ⟨hnd.1, fun hv => hnd.2.2 v hv v List.mem_cons_self rfl⟩

private theorem prefix_nodup {α : Type*} {D : DecisionDAG V α}
    (hro : D.IsReadOnce) {i : Fin D.size} {ctx : List (V × Bool)}
    (hpre : DecisionPrefix D i ctx) :
    (ctx.map Prod.fst).Nodup := by
  obtain ⟨vs, hvs⟩ := D.exists_path_from i
  exact (List.nodup_append.1 (hro _ (decisionPrefix_append_path hpre hvs))).1

private theorem clause_eval_update_false [DecidableEq V] (c : Clause V) (σ : V → Bool)
    (v : V) (b : Bool) (hnt : (v, true) ∉ c) (hnf : (v, false) ∉ c) :
    c.eval (Function.update σ v b) = c.eval σ := by
  rw [Clause.eval, Clause.eval, Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  refine exists_congr fun lit => and_congr_right fun hlit => ?_
  have hnv : lit.1 ≠ v := fun h => by cases h2 : lit.2 <;> grind
  simp [Literal.eval, Function.update_of_ne hnv]

private theorem clause_eq_nil_of_forall_eval_false {c : Clause V}
    (h : ∀ σ : V → Bool, c.eval σ = false) : c = [] := by
  classical
  cases c with
  | nil => rfl
  | cons lit _ =>
    have hf := h (fun v => if v = lit.1 then lit.2 else false)
    simp [Clause.eval, Literal.eval] at hf

open scoped Classical in
private noncomputable def buildStepAndTarget [DecidableEq V] (D : DecisionDAG V (Clause V))
    (c₀ : Clause V) (i : Fin D.size) :
    DAGStep V i.val × { t : Fin D.size // t.val ≤ i.val } × Clause V :=
  if _hreach : DecisionReachable D i then
    match D.step i with
    | .leaf a => (.mem a, ⟨i, le_rfl⟩, a)
    | .branch v zero one =>
        let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
        let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
        let rz := buildStepAndTarget D c₀ iz
        let ro := buildStepAndTarget D c₀ io
        let tz := rz.2.1
        let to_ := ro.2.1
        let cz := rz.2.2
        let co := ro.2.2
        if _hvz : (v, true) ∉ cz then
          (.mem c₀, ⟨tz.val, Nat.le_trans tz.property (Nat.le_of_lt zero.isLt)⟩, cz)
        else if _hvo : (v, false) ∉ co then
          (.mem c₀, ⟨to_.val, Nat.le_trans to_.property (Nat.le_of_lt one.isLt)⟩, co)
        else
          (.resolve v ⟨tz.val.val, Nat.lt_of_le_of_lt tz.property zero.isLt⟩
              ⟨to_.val.val, Nat.lt_of_le_of_lt to_.property one.isLt⟩,
            ⟨i, le_rfl⟩, cz.resolvent co v)
  else
    (.mem c₀, ⟨i, le_rfl⟩, c₀)
termination_by i.val

private theorem build_eq_notReach [DecidableEq V] (D : DecisionDAG V (Clause V)) (c₀ : Clause V)
    {i : Fin D.size} (hreach : ¬ DecisionReachable D i) :
    buildStepAndTarget D c₀ i = (.mem c₀, ⟨i, le_rfl⟩, c₀) := by
  rw [buildStepAndTarget, dite_eq_right hreach]

private theorem build_eq_leaf [DecidableEq V] (D : DecisionDAG V (Clause V)) (c₀ : Clause V)
    {i : Fin D.size} (hreach : DecisionReachable D i) {a : Clause V} (hst : D.step i = .leaf a) :
    buildStepAndTarget D c₀ i = (.mem a, ⟨i, le_rfl⟩, a) := by
  rw [buildStepAndTarget, dite_eq_left hreach]
  simp only [hst]

private theorem build_eq_branch_left [DecidableEq V] (D : DecisionDAG V (Clause V)) (c₀ : Clause V)
    {i : Fin D.size} (hreach : DecisionReachable D i) {v : V} {zero one : Fin i.val}
    (hst : D.step i = .branch v zero one)
    (hvz : (v, true) ∉ (buildStepAndTarget D c₀ ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2.2) :
    let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
    let rz := buildStepAndTarget D c₀ iz
    buildStepAndTarget D c₀ i =
      (.mem c₀, ⟨rz.2.1.val, Nat.le_trans rz.2.1.property (Nat.le_of_lt zero.isLt)⟩, rz.2.2) := by
  rw [buildStepAndTarget, dite_eq_left hreach]
  simp only [hst, dite_eq_left hvz]

private theorem build_eq_branch_right [DecidableEq V] (D : DecisionDAG V (Clause V)) (c₀ : Clause V)
    {i : Fin D.size} (hreach : DecisionReachable D i) {v : V} {zero one : Fin i.val}
    (hst : D.step i = .branch v zero one)
    (hvz : ¬ (v, true) ∉ (buildStepAndTarget D c₀ ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2.2)
    (hvo : (v, false) ∉ (buildStepAndTarget D c₀ ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2.2) :
    let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
    let ro := buildStepAndTarget D c₀ io
    buildStepAndTarget D c₀ i =
      (.mem c₀, ⟨ro.2.1.val, Nat.le_trans ro.2.1.property (Nat.le_of_lt one.isLt)⟩, ro.2.2) := by
  rw [buildStepAndTarget, dite_eq_left hreach]
  simp only [hst, dite_eq_right hvz, dite_eq_left hvo]

private theorem build_eq_branch_resolve [DecidableEq V] (D : DecisionDAG V (Clause V))
    (c₀ : Clause V) {i : Fin D.size} (hreach : DecisionReachable D i) {v : V} {zero one : Fin i.val}
    (hst : D.step i = .branch v zero one)
    (hvz : ¬ (v, true) ∉ (buildStepAndTarget D c₀ ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2.2)
    (hvo : ¬ (v, false) ∉ (buildStepAndTarget D c₀ ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2.2) :
    let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
    let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
    let tz := (buildStepAndTarget D c₀ iz).2.1
    let to_ := (buildStepAndTarget D c₀ io).2.1
    let cz := (buildStepAndTarget D c₀ iz).2.2
    let co := (buildStepAndTarget D c₀ io).2.2
    buildStepAndTarget D c₀ i =
      (.resolve v ⟨tz.val.val, Nat.lt_of_le_of_lt tz.property zero.isLt⟩
          ⟨to_.val.val, Nat.lt_of_le_of_lt to_.property one.isLt⟩,
        ⟨i, le_rfl⟩, cz.resolvent co v) := by
  rw [buildStepAndTarget, dite_eq_left hreach]
  simp only [hst, dite_eq_right hvz, dite_eq_right hvo]

private theorem DecisionReachable.branch_zero {α : Type*} {D : DecisionDAG V α} {i : Fin D.size}
    {v : V} {zero one : Fin i.val} (h : DecisionReachable D i)
    (hst : D.step i = .branch v zero one) :
    DecisionReachable D ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ :=
  let ⟨ctx, hctx⟩ := h; ⟨ctx ++ [(v, false)], .branch_zero hctx hst⟩

private theorem DecisionReachable.branch_one {α : Type*} {D : DecisionDAG V α} {i : Fin D.size}
    {v : V} {zero one : Fin i.val} (h : DecisionReachable D i)
    (hst : D.step i = .branch v zero one) :
    DecisionReachable D ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ :=
  let ⟨ctx, hctx⟩ := h; ⟨ctx ++ [(v, true)], .branch_one hctx hst⟩

private theorem build_clause_eq [DecidableEq V] (D : DecisionDAG V (Clause V)) (c₀ : Clause V)
    (i : Fin D.size) :
    (buildStepAndTarget D c₀ i).2.2 =
      dagClause (fun j => (buildStepAndTarget D c₀ j).1) (buildStepAndTarget D c₀ i).2.1.val := by
  let step : (j : Fin D.size) → DAGStep V j.val := fun j => (buildStepAndTarget D c₀ j).1
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    by_cases hreach : DecisionReachable D i
    · cases hst : D.step i with
      | leaf a =>
        have hb := build_eq_leaf D c₀ hreach hst
        rw [hb, dagClause_mem step (congrArg Prod.fst hb)]
      | branch v zero one =>
        let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
        let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
        by_cases hvz : (v, true) ∉ (buildStepAndTarget D c₀ iz).2.2
        · simpa only [build_eq_branch_left D c₀ hreach hst hvz] using ih iz zero.isLt
        · by_cases hvo : (v, false) ∉ (buildStepAndTarget D c₀ io).2.2
          · simpa only [build_eq_branch_right D c₀ hreach hst hvz hvo] using ih io one.isLt
          · have hb := build_eq_branch_resolve D c₀ hreach hst hvz hvo
            dsimp only at hb
            rw [hb, dagClause_resolve step (congrArg Prod.fst hb), ih iz zero.isLt, ih io one.isLt]
    · have hb := build_eq_notReach D c₀ hreach
      rw [hb, dagClause_mem step (congrArg Prod.fst hb)]

private theorem clause_eval_false_of_update_branch [DecidableEq V]
    {D : DecisionDAG V (Clause V)} (hro : D.IsReadOnce) {i j : Fin D.size}
    {v : V} {zero one : Fin i.val} {b : Bool} {c : Clause V}
    (hst : D.step i = .branch v zero one)
    (hpref : ∀ ctx, DecisionPrefix D i ctx → DecisionPrefix D j (ctx ++ [(v, b)]))
    (hchild : ∀ ctx, DecisionPrefix D j ctx → ∀ σ : V → Bool,
      (∀ p ∈ ctx, σ p.1 = p.2) → c.eval σ = false)
    (hreach : DecisionReachable D i) :
    (∀ ctx, DecisionPrefix D i ctx → ∀ σ : V → Bool,
      (∀ p ∈ ctx, σ p.1 = p.2) → c.eval (Function.update σ v b) = false) ∧ (v, b) ∉ c := by
  have hev : ∀ ctx, DecisionPrefix D i ctx → ∀ σ : V → Bool,
      (∀ p ∈ ctx, σ p.1 = p.2) → c.eval (Function.update σ v b) = false := fun ctx hpre σ hag =>
    hchild _ (hpref ctx hpre) _ fun p hp => (List.mem_append.1 hp).elim
      (fun hp' => by
        have hpne : p.1 ≠ v := fun heq =>
          (prefix_nodup_and_notMem hro hpre hst).2 (heq ▸ List.mem_map.2 ⟨p, hp', rfl⟩)
        rw [Function.update_of_ne hpne]
        exact hag p hp')
      (fun hp' => by rw [List.mem_singleton.1 hp']; simp)
  refine ⟨hev, fun hvb => ?_⟩
  obtain ⟨ctx, hpre⟩ := hreach
  have hf := hev ctx hpre (assignFromList ctx) (assignFromList_agrees (prefix_nodup hro hpre))
  have htr : c.eval (Function.update (assignFromList ctx) v b) = true :=
    (Clause.eval_eq_true_iff _ _).2 ⟨(v, b), hvb, by simp⟩
  exact Bool.noConfusion (htr.symm.trans hf)

private theorem literal_eval_false_of_update_branch [DecidableEq V] {c : Clause V} {σ : V → Bool}
    {v : V} {b : Bool} {lit : Literal V}
    (hev : c.eval (Function.update σ v b) = false) (hlit : lit ∈ c) (hne : lit ≠ (v, !b)) :
    σ lit.1 = !lit.2 := by
  have hf := (Clause.eval_eq_false_iff _ _).1 hev lit hlit
  have hnv : lit.1 ≠ v := fun h => by
    rw [h, Function.update_self] at hf
    exact hne (Prod.ext h (by cases hb : b <;> cases hc' : lit.2 <;> simp_all))
  rwa [Function.update_of_ne hnv] at hf

private theorem build_valid_and_falsified [DecidableEq V]
    {D : DecisionDAG V (Clause V)} (hro : D.IsReadOnce) (hfind : D.FindsFalsifiedClause φ)
    (i : Fin D.size) :
    let c₀ := D.eval (fun _ => false)
    let step : (j : Fin D.size) → DAGStep V j.val := fun j => (buildStepAndTarget D c₀ j).1
    DAGStepValid φ step i ∧
    (DecisionReachable D i → ∀ ctx, DecisionPrefix D i ctx → ∀ σ : V → Bool,
      (∀ p ∈ ctx, σ p.1 = p.2) → ((buildStepAndTarget D c₀ i).2.2).eval σ = false) := by
  classical
  have hc₀ : D.eval (fun _ => false) ∈ φ := (hfind (fun _ => false)).1
  intro c₀ step
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    by_cases hreach : DecisionReachable D i
    · cases hst : D.step i with
      | leaf a =>
        have hb := build_eq_leaf D c₀ hreach hst
        obtain ⟨ctx₀, hctx₀⟩ := hreach
        have hev {ctx} (hpre : DecisionPrefix D i ctx) {σ} (hag : ∀ p ∈ ctx, σ p.1 = p.2) :
            D.eval σ = a := by
          rw [evalFrom_eq_of_decisionPrefix hpre σ hag, DecisionDAG.evalFrom,
            decisionDAGEval_leaf _ hst]
        exact ⟨by simpa only [DAGStepValid, step, congrArg Prod.fst hb,
              ← hev hctx₀ (assignFromList_agrees (prefix_nodup hro hctx₀))] using (hfind _).1,
          fun _ _ hpre σ hag => by
            simpa only [congrArg (fun x => x.2.2) hb, ← hev hpre hag] using (hfind σ).2⟩
      | branch v zero one =>
        let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
        let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
        let cz := (buildStepAndTarget D c₀ iz).2.2
        let co := (buildStepAndTarget D c₀ io).2.2
        obtain ⟨hzf, hzv⟩ := clause_eval_false_of_update_branch hro hst
          (fun _ h => .branch_zero h hst) ((ih iz zero.isLt).2 (hreach.branch_zero hst)) hreach
        obtain ⟨hot, hov⟩ := clause_eval_false_of_update_branch hro hst
          (fun _ h => .branch_one h hst) ((ih io one.isLt).2 (hreach.branch_one hst)) hreach
        by_cases hvz : (v, true) ∉ cz
        · have hb := build_eq_branch_left D c₀ hreach hst hvz
          exact ⟨by simpa only [DAGStepValid, step, congrArg Prod.fst hb] using hc₀,
            fun _ ctx hpre σ hag => by
              simpa only [congrArg (fun x => x.2.2) hb,
                ← clause_eval_update_false cz σ v false hvz hzv, cz, iz] using hzf _ hpre _ hag⟩
        · by_cases hvo : (v, false) ∉ co
          · have hb := build_eq_branch_right D c₀ hreach hst hvz hvo
            exact ⟨by simpa only [DAGStepValid, step, congrArg Prod.fst hb] using hc₀,
              fun _ ctx hpre σ hag => by
                simpa only [congrArg (fun x => x.2.2) hb,
                  ← clause_eval_update_false co σ v true hov hvo, co, io] using hot _ hpre _ hag⟩
          · have hb := build_eq_branch_resolve D c₀ hreach hst hvz hvo
            dsimp only at hb
            have hcl : (buildStepAndTarget D c₀ i).2.2 = cz.resolvent co v :=
              congrArg (fun x => x.2.2) hb
            refine ⟨by
              simp only [DAGStepValid, step, congrArg Prod.fst hb]
              rw [← build_clause_eq D c₀ iz, ← build_clause_eq D c₀ io]
              exact ⟨not_not.1 hvz, not_not.1 hvo⟩,
              fun _ ctx hpre σ hag => (Clause.eval_eq_false_iff _ _).2 fun lit hlit =>
                (Clause.mem_resolvent.1 (hcl ▸ hlit)).elim
                  (fun ⟨h, hne⟩ => literal_eval_false_of_update_branch (hzf ctx hpre σ hag) h hne)
                  (fun ⟨h, hne⟩ => literal_eval_false_of_update_branch (hot ctx hpre σ hag) h hne)⟩
    · exact ⟨by simpa only [DAGStepValid, step,
        congrArg Prod.fst (build_eq_notReach D c₀ hreach)] using hc₀, fun hr => absurd hr hreach⟩

private theorem build_dagPath_sublist [DecidableEq V]
    {D : DecisionDAG V (Clause V)} (c₀ : Clause V)
    (hvalid : ∀ i : Fin D.size, DAGStepValid φ (fun j => (buildStepAndTarget D c₀ j).1) i)
    (root : Fin D.size) (hroot : dagClause (fun j => (buildStepAndTarget D c₀ j).1) root = [])
    (i : Fin D.size) (vs : List V) (hreach : DecisionReachable D i)
    (hpath : (ResolutionDAG.mk D.size (fun j => (buildStepAndTarget D c₀ j).1) hvalid root hroot :
        ResolutionDAG φ).DAGPath (buildStepAndTarget D c₀ i).2.1.val vs) :
    ∃ ws, D.Path i ws ∧ List.Sublist vs ws := by
  let P : ResolutionDAG φ :=
    ⟨D.size, fun j => (buildStepAndTarget D c₀ j).1, hvalid, root, hroot⟩
  change P.DAGPath (buildStepAndTarget D c₀ i).2.1.val vs at hpath
  induction i using Fin.strong_induction_on generalizing vs with
  | _ i ih =>
    cases hst : D.step i with
    | leaf a =>
      have hb := build_eq_leaf D c₀ hreach hst
      have hsi : P.step i = .mem a := congrArg Prod.fst hb
      match (show P.DAGPath i vs from (show (buildStepAndTarget D c₀ i).2.1.val = i from
          congrArg (fun x => x.2.1.val) hb) ▸ hpath) with
      | .mem _ => exact ⟨[], .leaf hst, List.nil_sublist _⟩
      | .resolve_left hm _ | .resolve_right hm _ => exact nomatch hsi.symm.trans hm
    | branch v zero one =>
      let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
      let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
      by_cases hvz : (v, true) ∉ (buildStepAndTarget D c₀ iz).2.2
      · obtain ⟨ws, hws, hsub⟩ := ih iz zero.isLt vs (hreach.branch_zero hst)
          (congrArg (fun x => x.2.1.val) (build_eq_branch_left D c₀ hreach hst hvz) ▸ hpath)
        exact ⟨v :: ws, .branch_zero hst hws, List.sublist_cons_of_sublist v hsub⟩
      · by_cases hvo : (v, false) ∉ (buildStepAndTarget D c₀ io).2.2
        · obtain ⟨ws, hws, hsub⟩ := ih io one.isLt vs (hreach.branch_one hst)
            (congrArg (fun x => x.2.1.val) (build_eq_branch_right D c₀ hreach hst hvz hvo) ▸ hpath)
          exact ⟨v :: ws, .branch_one hst hws, List.sublist_cons_of_sublist v hsub⟩
        · have hb := build_eq_branch_resolve D c₀ hreach hst hvz hvo
          dsimp only at hb
          have hsi : P.step i = _ := congrArg Prod.fst hb
          match (show P.DAGPath i vs from (show (buildStepAndTarget D c₀ i).2.1.val = i from
              congrArg (fun x => x.2.1.val) hb) ▸ hpath) with
          | .mem hm => exact nomatch hsi.symm.trans hm
          | .resolve_left hm hsubp =>
            rcases DAGStep.resolve.inj (hsi.symm.trans hm) with ⟨rfl, rfl, _⟩
            obtain ⟨ws, hws, hsub⟩ := ih iz zero.isLt _ (hreach.branch_zero hst) hsubp
            exact ⟨v :: ws, .branch_zero hst hws, List.Sublist.cons_cons v hsub⟩
          | .resolve_right hm hsubp =>
            rcases DAGStep.resolve.inj (hsi.symm.trans hm) with ⟨rfl, _, rfl⟩
            obtain ⟨ws, hws, hsub⟩ := ih io one.isLt _ (hreach.branch_one hst) hsubp
            exact ⟨v :: ws, .branch_one hst hws, List.Sublist.cons_cons v hsub⟩

/-- **Completeness of Regular Resolution w.r.t. Read-Once Decision DAGs**: every Read-Once Decision
DAG solving `Search(φ)` yields a Regular Resolution refutation of size at most `D.size`. -/
theorem exists_regular_resolutionDAG_of_decisionDAG [DecidableEq V]
    {D : DecisionDAG V (Clause V)} (hro : D.IsReadOnce) (hfind : D.FindsFalsifiedClause φ) :
    ∃ P : ResolutionDAG φ, P.IsRegular ∧ P.size ≤ D.size := by
  let c₀ := D.eval (fun _ => false)
  let root : Fin D.size := (buildStepAndTarget D c₀ D.start).2.1.val
  have hroot_nil : dagClause (fun j => (buildStepAndTarget D c₀ j).1) root = [] := by
    rw [← build_clause_eq D c₀ D.start]
    exact clause_eq_nil_of_forall_eval_false fun σ =>
      (build_valid_and_falsified hro hfind D.start).2 ⟨[], .start⟩ [] .start σ fun _ h => nomatch h
  have hvalid : ∀ i : Fin D.size, DAGStepValid φ (fun j => (buildStepAndTarget D c₀ j).1) i :=
    fun i => (build_valid_and_falsified hro hfind i).1
  refine ⟨⟨D.size, fun j => (buildStepAndTarget D c₀ j).1, hvalid, root, hroot_nil⟩,
    fun vs hpath => ?_, le_rfl⟩
  obtain ⟨ws, hws, hsub'⟩ :=
    build_dagPath_sublist c₀ hvalid root hroot_nil D.start vs ⟨[], .start⟩ hpath
  exact hsub'.nodup (hro ws hws)

/-- **Exact size equivalence between Regular Resolution and Read-Once Decision DAGs**:
`φ` has a Regular Resolution refutation of size at most `s` iff there is a Read-Once Decision DAG
of size at most `s` solving `Search(φ)`. -/
theorem regularRefutableInSize_iff_exists_readOnce_decisionDAG [DecidableEq V]
    (φ : CNF V) (s : ℕ) :
    φ.RegularRefutableInSize s ↔
      ∃ D : DecisionDAG V (Clause V), D.IsReadOnce ∧ D.FindsFalsifiedClause φ ∧ D.size ≤ s :=
  ⟨fun ⟨P, hreg, hsize⟩ => ⟨P.toDecisionDAG, P.isReadOnce_toDecisionDAG hreg,
      P.findsFalsifiedClause_toDecisionDAG, hsize⟩,
   fun ⟨_, hro, hfind, hsize⟩ =>
    let ⟨P, hreg, hP⟩ := exists_regular_resolutionDAG_of_decisionDAG hro hfind
    ⟨P, hreg, hP.trans hsize⟩⟩

end DecisionToResolution

section TreeLikeToRegular

open Cslib.DecisionTree Cslib.BitString

private def shiftDecisionStep {α : Type*} {n m : ℕ} (off : ℕ) (h : off + n = m) :
    DecisionStep V α n → DecisionStep V α m
  | .leaf a => .leaf a
  | .branch w z o => .branch w ⟨off + z.val, by omega⟩ ⟨off + o.val, by omega⟩

private def branchDAG {α : Type*} (v : V) (Dl Dr : DecisionDAG V α) :
    DecisionDAG V α :=
  let nl := Dl.size
  let nr := Dr.size
  let step : (i : Fin (nl + nr + 1)) → DecisionStep V α i.val := fun i =>
    if hi : i.val < nl then
      shiftDecisionStep 0 (Nat.zero_add i.val) (Dl.step ⟨i.val, hi⟩)
    else if hj : i.val < nl + nr then
      shiftDecisionStep nl (Nat.add_sub_of_le (Nat.not_lt.1 hi)) (Dr.step ⟨i.val - nl, by omega⟩)
    else
      .branch v ⟨Dl.start.val, by have := Dl.start.isLt; omega⟩
        ⟨nl + Dr.start.val, by have := Dr.start.isLt; omega⟩
  ⟨nl + nr + 1, step, ⟨nl + nr, Nat.lt_succ_self _⟩⟩

private theorem step_shift_spec {α : Type*} (D D' : DecisionDAG V α) (off : ℕ)
    (hoff : off + D'.size ≤ D.size)
    (hstep : ∀ (j : Fin D'.size) (hi : off + j.val < D.size),
      ∃ (k : ℕ) (hk : k = j.val) (h : off + k = off + j.val),
        D.step ⟨off + j.val, hi⟩ = shiftDecisionStep off h (D'.step ⟨k, hk ▸ j.isLt⟩))
    (j : Fin D'.size) :
    (∀ σ, D.evalFrom ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ σ =
      D'.evalFrom j σ) ∧
    (∀ vs, D.Path ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ vs →
      D'.Path j vs) := by
  induction j using Fin.strong_induction_on with
  | _ j ih =>
    obtain ⟨k, rfl, _, hdj⟩ := hstep j (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff)
    cases hst : D'.step j with
    | leaf a =>
      have hd : D.step ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ =
          .leaf a := by
        simpa only [hst, shiftDecisionStep] using hdj
      refine ⟨fun σ => by
        simp only [DecisionDAG.evalFrom, decisionDAGEval_leaf _ hd, decisionDAGEval_leaf _ hst],
        fun vs hp => ?_⟩
      cases hp with
      | leaf _ => exact .leaf hst
      | branch_zero hm | branch_one hm => exact nomatch hd.symm.trans hm
    | branch w z o =>
      have hd : D.step ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ =
          .branch w ⟨off + z.val, Nat.add_lt_add_left z.isLt off⟩
            ⟨off + o.val, Nat.add_lt_add_left o.isLt off⟩ := by
        simpa only [hst, shiftDecisionStep] using hdj
      refine ⟨fun σ => by
        simp only [DecisionDAG.evalFrom, decisionDAGEval_branch _ hd, decisionDAGEval_branch _ hst]
        cases σ w
        · exact (ih ⟨z.val, Nat.lt_trans z.isLt j.isLt⟩ z.isLt).1 σ
        · exact (ih ⟨o.val, Nat.lt_trans o.isLt j.isLt⟩ o.isLt).1 σ, fun vs hp => ?_⟩
      cases hp with
      | leaf hm => exact nomatch hd.symm.trans hm
      | branch_zero hm hsub =>
        rcases DecisionStep.branch.inj (hd.symm.trans hm) with ⟨rfl, rfl, _⟩
        exact .branch_zero hst ((ih ⟨z.val, Nat.lt_trans z.isLt j.isLt⟩ z.isLt).2 _ hsub)
      | branch_one hm hsub =>
        rcases DecisionStep.branch.inj (hd.symm.trans hm) with ⟨rfl, _, rfl⟩
        exact .branch_one hst ((ih ⟨o.val, Nat.lt_trans o.isLt j.isLt⟩ o.isLt).2 _ hsub)

/-- **`Tree-Like ⊆ Regular`**: every tree-like Resolution refutation of size `s` yields a
Regular Resolution refutation of size at most `s`. -/
theorem Derivation.exists_regularRefutableInSize [DecidableEq V]
    (d : φ.Derivation []) : φ.RegularRefutableInSize d.size := by
  have hbuild : ∀ (t : DecisionTree V (Clause V)) (ρ : PartialAssignment V),
      ∃ D : DecisionDAG V (Clause V), D.size + 1 ≤ 2 * t.leafCount ∧
        (∀ σ, D.eval σ = (t.prune ρ).eval σ) ∧
        ∀ vs, D.Path D.start vs → vs.Nodup ∧ ∀ v ∈ vs, ρ v = none := fun t => by
    induction t with
    | leaf a => exact fun _ => ⟨⟨1, fun _ => .leaf a, ⟨0, Nat.zero_lt_one⟩⟩, by simp [leafCount],
      fun _ => by simp [DecisionDAG.eval, DecisionDAG.evalFrom, prune], fun _ hp => match hp with
        | .leaf _ => ⟨List.nodup_nil, fun _ hv => nomatch hv⟩
        | .branch_zero hm _ | .branch_one hm _ => nomatch hm⟩
    | node v l r ihl ihr =>
      intro ρ
      match hρ : ρ v with
      | some false =>
        obtain ⟨D, hsz, e, p⟩ := ihl ρ
        exact ⟨D, by simp only [leafCount]; omega, fun σ => by simpa only [prune, hρ] using e σ, p⟩
      | some true =>
        obtain ⟨D, hsz, e, p⟩ := ihr ρ
        exact ⟨D, by simp only [leafCount]; omega, fun σ => by simpa only [prune, hρ] using e σ, p⟩
      | none =>
        let upd b := Function.update ρ v (some b)
        obtain ⟨Dl, hszl, hevl, hpathl⟩ := ihl (upd false)
        obtain ⟨Dr, hszr, hevr, hpathr⟩ := ihr (upd true)
        let D := branchDAG v Dl Dr
        have hroot : D.step D.start = .branch v ⟨Dl.start.val, Nat.lt_add_right _ Dl.start.isLt⟩
            ⟨Dl.size + Dr.start.val, Nat.add_lt_add_left Dr.start.isLt _⟩ := by
          simp only [D, branchDAG, Nat.lt_irrefl, Nat.not_lt.2 (Nat.le_add_right _ _), ↓reduceDIte]
        have hl := step_shift_spec D Dl 0 (by simp only [D, branchDAG]; omega) (fun j _ =>
          ⟨0 + j.val, Nat.zero_add _, Nat.zero_add _,
          by simp only [D, branchDAG, dite_eq_left ((Nat.zero_add j.val).symm ▸ j.isLt)]⟩) Dl.start
        have hr := step_shift_spec D Dr Dl.size (Nat.le_succ _) (fun j _ =>
          ⟨Dl.size + j.val - Dl.size, Nat.add_sub_cancel_left _ _,
            Nat.add_sub_of_le (Nat.le_add_right _ _),
            by simp only [D, branchDAG, dite_eq_right (Nat.not_lt.2 (Nat.le_add_right _ _)),
              dite_eq_left (Nat.add_lt_add_left j.isLt _)]⟩) Dr.start
        refine ⟨D, by simp only [D, branchDAG, leafCount]; omega, fun σ => ?_, fun vs hpath =>
          have hfin {b : Bool} {vs' : List V} (h : vs'.Nodup ∧ ∀ w ∈ vs', upd b w = none) :
              (v :: vs').Nodup ∧ ∀ w ∈ v :: vs', ρ w = none :=
            have hnv : v ∉ vs' := fun hv => by simpa [upd] using h.2 v hv
            ⟨List.nodup_cons.2 ⟨hnv, h.1⟩, fun w hw => (List.mem_cons.1 hw).elim (· ▸ hρ) fun h' =>
              by simpa [upd, Function.update_of_ne fun e : w = v => hnv (e ▸ h')] using h.2 w h'⟩
          match hpath with
          | .leaf hm => nomatch hroot.symm.trans hm
          | .branch_zero hm hsub => match DecisionStep.branch.inj (hroot.symm.trans hm) with
            | ⟨rfl, rfl, _⟩ => hfin (hpathl _ (hl.2 _ (by simpa only [Nat.zero_add] using hsub)))
          | .branch_one hm hsub => match DecisionStep.branch.inj (hroot.symm.trans hm) with
            | ⟨rfl, _, rfl⟩ => hfin (hpathr _ (hr.2 _ hsub))⟩
        rw [DecisionDAG.eval, DecisionDAG.evalFrom, decisionDAGEval_branch _ hroot]
        cases hσ : σ v <;> simp only [prune, hρ, eval_node, hσ, Bool.false_eq_true, ↓reduceIte,
          Bool.cond_false, Bool.cond_true]
        · simpa only [Nat.zero_add, ← hevl, upd] using hl.1 σ
        · simpa only [← hevr, upd] using hr.1 σ
  obtain ⟨D, hsz, hev, hpath⟩ := hbuild d.toDecisionTree PartialAssignment.empty
  exact (regularRefutableInSize_iff_exists_readOnce_decisionDAG φ d.size).2
    ⟨D, fun vs h => (hpath vs h).1, fun σ => by
      simpa only [hev σ, eval_prune_empty] using d.findsFalsifiedClause_toDecisionTree σ,
      by grind [d.two_mul_leafCount_toDecisionTree]⟩

end TreeLikeToRegular

end CNF

end DecisionDAGSection

end Cslib.Logic.PL
