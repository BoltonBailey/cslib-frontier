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
import Mathlib.Data.Fin.Basic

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
  have fwd : ∀ (j : Fin P.size) (vs : List V),
      P.DAGPath j vs → P.toDecisionDAG.Path j vs := by
    intro j vs h
    induction h with
    | @mem k c hm => exact .leaf (a := c) (by simp [ResolutionDAG.toDecisionDAG, hm])
    | @resolve_left k v l r vs hm _ ih =>
      exact .branch_zero (one := r) (by simp [ResolutionDAG.toDecisionDAG, hm]) ih
    | @resolve_right k v l r vs hm _ ih =>
      exact .branch_one (zero := l) (by simp [ResolutionDAG.toDecisionDAG, hm]) ih
  have bwd : ∀ (j : Fin P.toDecisionDAG.size) (vs : List V),
      P.toDecisionDAG.Path j vs → P.DAGPath j vs := by
    intro j vs h
    induction h with
    | @leaf k a hm =>
      cases hs : P.step k with
      | mem c =>
        simp only [ResolutionDAG.toDecisionDAG, hs] at hm
        exact .mem hs
      | resolve _ _ _ => simp [ResolutionDAG.toDecisionDAG, hs] at hm
    | @branch_zero k v zero one vs hm _ ih =>
      cases hs : P.step k with
      | mem _ => simp [ResolutionDAG.toDecisionDAG, hs] at hm
      | resolve w l r =>
        simp only [ResolutionDAG.toDecisionDAG, hs, DecisionStep.branch.injEq] at hm
        rcases hm with ⟨rfl, rfl, _⟩
        exact .resolve_left hs ih
    | @branch_one k v zero one vs hm _ ih =>
      cases hs : P.step k with
      | mem _ => simp only [ResolutionDAG.toDecisionDAG, hs] at hm; cases hm
      | resolve w l r =>
        simp only [ResolutionDAG.toDecisionDAG, hs, DecisionStep.branch.injEq] at hm
        rcases hm with ⟨rfl, _, rfl⟩
        exact .resolve_right hs ih
  intro i vs
  exact ⟨fwd i vs, bwd i vs⟩

theorem ResolutionDAG.isReadOnce_toDecisionDAG {P : ResolutionDAG φ} (hreg : P.IsRegular) :
    P.toDecisionDAG.IsReadOnce := fun vs h =>
  hreg vs ((P.dagPath_iff_toDecisionDAG_path P.root vs).2 h)

theorem ResolutionDAG.findsFalsifiedClause_toDecisionDAG (P : ResolutionDAG φ) :
    P.toDecisionDAG.FindsFalsifiedClause φ := by
  have hspec : ∀ (i : Fin P.toDecisionDAG.size) (σ : V → Bool),
      (P.clause i).eval σ = false →
      P.toDecisionDAG.evalFrom i σ ∈ φ ∧ (P.toDecisionDAG.evalFrom i σ).eval σ = false := by
    intro i
    induction i using Fin.strong_induction_on with
    | _ i ih =>
      intro σ hfalse
      cases hs : P.step i with
      | mem c =>
        have hvalid : c ∈ φ := by simpa only [DAGStepValid, hs] using P.valid i
        have hd : P.toDecisionDAG.step i = .leaf c := by
          simp [ResolutionDAG.toDecisionDAG, hs]
        dsimp only [DecisionDAG.evalFrom]
        rw [decisionDAGEval_leaf P.toDecisionDAG.step hd]
        dsimp only [ResolutionDAG.clause] at hfalse
        rw [dagClause_mem P.step hs] at hfalse
        exact ⟨hvalid, hfalse⟩
      | resolve v l r =>
        have hd : P.toDecisionDAG.step i = .branch v l r := by
          simp [ResolutionDAG.toDecisionDAG, hs]
        dsimp only [DecisionDAG.evalFrom]
        rw [decisionDAGEval_branch P.toDecisionDAG.step hd]
        dsimp only [ResolutionDAG.clause] at hfalse
        rw [dagClause_resolve P.step hs] at hfalse
        by_cases hσv : σ v = true
        · simp only [hσv, ↓reduceIte]
          refine ih ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ r.isLt σ ?_
          rw [Clause.eval_eq_false_iff] at hfalse ⊢
          intro lit hlit
          by_cases hveq : lit = (v, false)
          · subst hveq; simp [hσv]
          · exact hfalse lit ((Clause.mem_resolvent).2 (Or.inr ⟨hlit, hveq⟩))
        · have hσf : σ v = false := Bool.eq_false_iff.2 hσv
          simp only [hσf, Bool.false_eq_true, ↓reduceIte]
          refine ih ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ l.isLt σ ?_
          rw [Clause.eval_eq_false_iff] at hfalse ⊢
          intro lit hlit
          by_cases hveq : lit = (v, true)
          · subst hveq; simp [hσf]
          · exact hfalse lit ((Clause.mem_resolvent).2 (Or.inl ⟨hlit, hveq⟩))
  intro σ
  refine hspec P.root σ ?_
  have hroot : P.clause P.root = [] := P.root_eq_nil
  rw [hroot]
  rfl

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
  | @branch_zero i v zero one ctx _ hs ih =>
    have hprev := ih fun p hp => hag p (List.mem_append_left _ hp)
    have hσv : σ v = false := hag (v, false) (by simp)
    rw [hprev, DecisionDAG.evalFrom, decisionDAGEval_branch _ hs]
    simp [hσv]
  | @branch_one i v zero one ctx _ hs ih =>
    have hprev := ih fun p hp => hag p (List.mem_append_left _ hp)
    have hσv : σ v = true := hag (v, true) (by simp)
    rw [hprev, DecisionDAG.evalFrom, decisionDAGEval_branch _ hs]
    simp [hσv]

private def assignFromList [DecidableEq V] : List (V × Bool) → V → Bool
  | [], _ => false
  | (v, b) :: rest, w => if w = v then b else assignFromList rest w

private theorem assignFromList_agrees [DecidableEq V] {ctx : List (V × Bool)}
    (hnd : (ctx.map Prod.fst).Nodup) :
    ∀ p ∈ ctx, assignFromList ctx p.1 = p.2 := by
  induction ctx with
  | nil => intro _ hp; simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨v, b⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists] at hnd
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hptl
    · simp [assignFromList]
    · have hne : p.1 ≠ v := fun heq => hnd.1 p.2 (heq ▸ hptl)
      simp only [assignFromList, hne, ↓reduceIte]
      exact ih hnd.2 p hptl

private theorem prefix_nodup_and_notMem {α : Type*} {D : DecisionDAG V α}
    (hro : D.IsReadOnce) {i : Fin D.size} {ctx : List (V × Bool)}
    (hpre : DecisionPrefix D i ctx) {v : V} {zero one : Fin i.val}
    (hs : D.step i = .branch v zero one) :
    (ctx.map Prod.fst).Nodup ∧ v ∉ ctx.map Prod.fst := by
  obtain ⟨vs, hvs⟩ := D.exists_path_from ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
  have hfull := decisionPrefix_append_path hpre (.branch_zero hs hvs)
  have hnd := hro _ hfull
  rw [List.nodup_append] at hnd
  refine ⟨hnd.1, fun hv => hnd.2.2 v hv v List.mem_cons_self rfl⟩

private theorem prefix_nodup {α : Type*} {D : DecisionDAG V α}
    (hro : D.IsReadOnce) {i : Fin D.size} {ctx : List (V × Bool)}
    (hpre : DecisionPrefix D i ctx) :
    (ctx.map Prod.fst).Nodup := by
  obtain ⟨vs, hvs⟩ := D.exists_path_from i
  have hnd := hro _ (decisionPrefix_append_path hpre hvs)
  exact (List.nodup_append.1 hnd).1

private theorem clause_eval_update_false [DecidableEq V] (c : Clause V) (σ : V → Bool)
    (v : V) (b : Bool) (hnt : (v, true) ∉ c) (hnf : (v, false) ∉ c) :
    c.eval (Function.update σ v b) = c.eval σ := by
  rw [Clause.eval, Clause.eval, Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨lit, hlit, hev⟩
    have hnv : lit.1 ≠ v := fun heq => by
      rcases lit with ⟨u, c'⟩; dsimp only at heq; subst heq
      cases c'
      · exact hnf hlit
      · exact hnt hlit
    refine ⟨lit, hlit, ?_⟩
    simpa [Literal.eval, Function.update_of_ne hnv] using hev
  · rintro ⟨lit, hlit, hev⟩
    have hnv : lit.1 ≠ v := fun heq => by
      rcases lit with ⟨u, c'⟩; dsimp only at heq; subst heq
      cases c'
      · exact hnf hlit
      · exact hnt hlit
    refine ⟨lit, hlit, ?_⟩
    simpa [Literal.eval, Function.update_of_ne hnv] using hev

private theorem clause_eq_nil_of_forall_eval_false {c : Clause V}
    (h : ∀ σ : V → Bool, c.eval σ = false) : c = [] := by
  classical
  cases c with
  | nil => rfl
  | cons lit rest =>
    exfalso
    let σ : V → Bool := fun v => if v = lit.1 then lit.2 else false
    have ht : Clause.eval σ (lit :: rest) = true := by
      rw [Clause.eval, List.any_cons, Bool.or_eq_true]
      exact Or.inl (by simp [Literal.eval, σ])
    have hf := h σ
    rw [ht] at hf
    exact Bool.noConfusion hf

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
  dsimp only
  rw [hst]

private theorem build_eq_branch_left [DecidableEq V] (D : DecisionDAG V (Clause V)) (c₀ : Clause V)
    {i : Fin D.size} (hreach : DecisionReachable D i) {v : V} {zero one : Fin i.val}
    (hst : D.step i = .branch v zero one)
    (hvz : (v, true) ∉ (buildStepAndTarget D c₀ ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2.2) :
    let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
    let rz := buildStepAndTarget D c₀ iz
    buildStepAndTarget D c₀ i =
      (.mem c₀, ⟨rz.2.1.val, Nat.le_trans rz.2.1.property (Nat.le_of_lt zero.isLt)⟩, rz.2.2) := by
  rw [buildStepAndTarget, dite_eq_left hreach]
  dsimp only
  rw [hst]
  dsimp only
  rw [dite_eq_left hvz]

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
  dsimp only
  rw [hst]
  dsimp only
  rw [dite_eq_right hvz, dite_eq_left hvo]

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
  dsimp only
  rw [hst]
  dsimp only
  rw [dite_eq_right hvz, dite_eq_right hvo]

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
  change (buildStepAndTarget D c₀ i).2.2 = dagClause step (buildStepAndTarget D c₀ i).2.1.val
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    by_cases hreach : DecisionReachable D i
    · cases hst : D.step i with
      | leaf a =>
        have hb := build_eq_leaf D c₀ hreach hst
        rw [hb]
        exact (dagClause_mem step (congrArg Prod.fst hb)).symm
      | branch v zero one =>
        let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
        let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
        have ihz := ih iz zero.isLt
        have iho := ih io one.isLt
        by_cases hvz : (v, true) ∉ (buildStepAndTarget D c₀ iz).2.2
        · have hb := build_eq_branch_left D c₀ hreach hst hvz
          dsimp only at hb
          rw [hb]; dsimp only
          exact ihz
        · by_cases hvo : (v, false) ∉ (buildStepAndTarget D c₀ io).2.2
          · have hb := build_eq_branch_right D c₀ hreach hst hvz hvo
            dsimp only at hb
            rw [hb]; dsimp only
            exact iho
          · have hb := build_eq_branch_resolve D c₀ hreach hst hvz hvo
            dsimp only at hb
            have hs : step i =
                .resolve v
                  ⟨(buildStepAndTarget D c₀ iz).2.1.val.val,
                    Nat.lt_of_le_of_lt (buildStepAndTarget D c₀ iz).2.1.property zero.isLt⟩
                  ⟨(buildStepAndTarget D c₀ io).2.1.val.val,
                    Nat.lt_of_le_of_lt (buildStepAndTarget D c₀ io).2.1.property one.isLt⟩ :=
              congrArg Prod.fst hb
            rw [hb]; dsimp only
            rw [dagClause_resolve step hs, ihz, iho]
    · have hb := build_eq_notReach D c₀ hreach
      have hs : step i = .mem c₀ := congrArg Prod.fst hb
      rw [hb]; dsimp only
      rw [dagClause_mem step hs]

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
      (∀ p ∈ ctx, σ p.1 = p.2) → c.eval (Function.update σ v b) = false := by
    intro ctx hpre σ hag
    have hnv := (prefix_nodup_and_notMem hro hpre hst).2
    refine hchild _ (hpref ctx hpre) _ fun p hp => ?_
    rcases List.mem_append.1 hp with hp' | hp'
    · have hpne : p.1 ≠ v := fun heq => hnv (heq ▸ List.mem_map.2 ⟨p, hp', rfl⟩)
      rw [Function.update_of_ne hpne]
      exact hag p hp'
    · rw [List.mem_singleton.1 hp']
      simp
  refine ⟨hev, fun hvb => ?_⟩
  obtain ⟨ctx, hpre⟩ := hreach
  have hf := hev ctx hpre (assignFromList ctx) (assignFromList_agrees (prefix_nodup hro hpre))
  have htr : c.eval (Function.update (assignFromList ctx) v b) = true :=
    (Clause.eval_eq_true_iff _ _).2 ⟨(v, b), hvb, by simp⟩
  rw [htr] at hf
  exact Bool.noConfusion hf

private theorem literal_eval_false_of_update_branch [DecidableEq V] {c : Clause V} {σ : V → Bool}
    {v : V} {b : Bool} {lit : Literal V}
    (hev : c.eval (Function.update σ v b) = false) (hlit : lit ∈ c) (hne : lit ≠ (v, !b)) :
    σ lit.1 = !lit.2 := by
  have hf := (Clause.eval_eq_false_iff _ _).1 hev lit hlit
  by_cases hσv : σ v = b
  · rwa [Function.update_eq_self_iff.2 hσv.symm] at hf
  · have hnv : lit.1 ≠ v := fun heq => by
      rcases lit with ⟨u, c'⟩
      dsimp only at heq
      subst heq
      cases hb : b <;> cases hc' : c'
      · simp [hb, hc'] at hf
      · exact hne (by simp [hb, hc'])
      · exact hne (by simp [hb, hc'])
      · simp [hb, hc'] at hf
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
        have hs : step i = .mem a := congrArg Prod.fst hb
        have hc_eq : (buildStepAndTarget D c₀ i).2.2 = a := congrArg (fun x => x.2.2) hb
        obtain ⟨ctx₀, hctx₀⟩ := hreach
        let σ₀ : V → Bool := assignFromList ctx₀
        have hev₀ : D.eval σ₀ = a := by
          rw [evalFrom_eq_of_decisionPrefix hctx₀ σ₀
                (assignFromList_agrees (prefix_nodup hro hctx₀)),
            DecisionDAG.evalFrom, decisionDAGEval_leaf _ hst]
        refine ⟨by rw [DAGStepValid, hs, ← hev₀]; exact (hfind σ₀).1, fun _ ctx hpre σ hag => ?_⟩
        have hev : D.eval σ = a := by
          rw [evalFrom_eq_of_decisionPrefix hpre σ hag, DecisionDAG.evalFrom,
            decisionDAGEval_leaf _ hst]
        rw [hc_eq, ← hev]
        exact (hfind σ).2
      | branch v zero one =>
        let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
        let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
        let cz := (buildStepAndTarget D c₀ iz).2.2
        let co := (buildStepAndTarget D c₀ io).2.2
        obtain ⟨hcz_false, hcz_vf⟩ := clause_eval_false_of_update_branch hro hst
          (fun _ h => .branch_zero h hst) ((ih iz zero.isLt).2 (hreach.branch_zero hst)) hreach
        obtain ⟨hco_true, hco_vt⟩ := clause_eval_false_of_update_branch hro hst
          (fun _ h => .branch_one h hst) ((ih io one.isLt).2 (hreach.branch_one hst)) hreach
        by_cases hvz : (v, true) ∉ cz
        · have hb := build_eq_branch_left D c₀ hreach hst hvz
          dsimp only at hb
          refine ⟨by rw [DAGStepValid, show step i = .mem c₀ from congrArg Prod.fst hb]; exact hc₀,
            fun _ ctx hpre σ hag => ?_⟩
          rw [congrArg (fun x => x.2.2) hb, ← clause_eval_update_false cz σ v false hvz hcz_vf]
          exact hcz_false ctx hpre σ hag
        · by_cases hvo : (v, false) ∉ co
          · have hb := build_eq_branch_right D c₀ hreach hst hvz hvo
            dsimp only at hb
            refine ⟨by
              rw [DAGStepValid, show step i = .mem c₀ from congrArg Prod.fst hb]
              exact hc₀, fun _ ctx hpre σ hag => ?_⟩
            rw [congrArg (fun x => x.2.2) hb, ← clause_eval_update_false co σ v true hco_vt hvo]
            exact hco_true ctx hpre σ hag
          · have hb := build_eq_branch_resolve D c₀ hreach hst hvz hvo
            dsimp only at hb
            refine ⟨?_, fun _ ctx hpre σ hag => ?_⟩
            · dsimp only [DAGStepValid, step]
              rw [congrArg Prod.fst hb]
              dsimp only
              rw [← build_clause_eq D c₀ iz, ← build_clause_eq D c₀ io]
              exact ⟨not_not.1 hvz, not_not.1 hvo⟩
            · rw [congrArg (fun x => x.2.2) hb, Clause.eval_eq_false_iff]
              intro lit hlit
              rcases Clause.mem_resolvent.1 hlit with ⟨hlz, hne⟩ | ⟨hlo, hne⟩
              · exact literal_eval_false_of_update_branch (hcz_false ctx hpre σ hag) hlz hne
              · exact literal_eval_false_of_update_branch (hco_true ctx hpre σ hag) hlo hne
    · have hs : step i = .mem c₀ := congrArg Prod.fst (build_eq_notReach D c₀ hreach)
      exact ⟨by rw [DAGStepValid, hs]; exact hc₀, fun hr => absurd hr hreach⟩

private theorem build_dagPath_sublist [DecidableEq V]
    {D : DecisionDAG V (Clause V)} (c₀ : Clause V)
    (P : ResolutionDAG φ) (hsize : P.size = D.size)
    (hstep : ∀ j : Fin D.size, P.step ⟨j.val, hsize.symm ▸ j.isLt⟩ = (buildStepAndTarget D c₀ j).1)
    (i : Fin D.size) (k : Fin P.size)
    (hk : k.val = (buildStepAndTarget D c₀ i).2.1.val.val) (vs : List V)
    (hreach : DecisionReachable D i) (hpath : P.DAGPath k vs) :
    ∃ ws, D.Path i ws ∧ List.Sublist vs ws := by
  induction i using Fin.strong_induction_on generalizing k vs with
  | _ i ih =>
    cases hst : D.step i with
    | leaf a =>
      have hb := build_eq_leaf D c₀ hreach hst
      have hki : k.val = i.val := hk.trans (congrArg (fun x => x.2.1.val.val) hb)
      have hsi : P.step k = .mem a := by
        have hk' : k = ⟨i.val, hsize.symm ▸ i.isLt⟩ := Fin.ext hki
        subst hk'
        exact (hstep i).trans (congrArg Prod.fst hb)
      cases hpath with
      | mem _ => exact ⟨[], .leaf hst, List.nil_sublist _⟩
      | resolve_left hm => exact nomatch hsi.symm.trans hm
      | resolve_right hm => exact nomatch hsi.symm.trans hm
    | branch v zero one =>
      let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
      let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
      have hskip : ∀ {ic : Fin D.size} (hlt : ic.val < i.val) (hr : DecisionReachable D ic),
          (buildStepAndTarget D c₀ i).2.1.val.val = (buildStepAndTarget D c₀ ic).2.1.val.val →
          (∀ ws, D.Path ic ws → D.Path i (v :: ws)) →
          ∃ ws, D.Path i ws ∧ List.Sublist vs ws := fun hlt hr hti hmk => by
        obtain ⟨ws, hws, hsub'⟩ := ih _ hlt k (hk.trans hti) vs hr hpath
        exact ⟨v :: ws, hmk ws hws, List.sublist_cons_of_sublist v hsub'⟩
      by_cases hvz : (v, true) ∉ (buildStepAndTarget D c₀ iz).2.2
      · have hb := build_eq_branch_left D c₀ hreach hst hvz
        exact hskip zero.isLt (hreach.branch_zero hst) (congrArg (fun x => x.2.1.val.val) hb)
          (fun _ => .branch_zero hst)
      · by_cases hvo : (v, false) ∉ (buildStepAndTarget D c₀ io).2.2
        · have hb := build_eq_branch_right D c₀ hreach hst hvz hvo
          exact hskip one.isLt (hreach.branch_one hst) (congrArg (fun x => x.2.1.val.val) hb)
            (fun _ => .branch_one hst)
        · have hb := build_eq_branch_resolve D c₀ hreach hst hvz hvo
          dsimp only at hb
          have hki : k.val = i.val := hk.trans (congrArg (fun x => x.2.1.val.val) hb)
          let tz := (buildStepAndTarget D c₀ iz).2.1
          let to_ := (buildStepAndTarget D c₀ io).2.1
          have hsk : P.step k = .resolve v
              ⟨tz.val.val, hki.symm ▸ Nat.lt_of_le_of_lt tz.property zero.isLt⟩
              ⟨to_.val.val, hki.symm ▸ Nat.lt_of_le_of_lt to_.property one.isLt⟩ := by
            have hk' : k = ⟨i.val, hsize.symm ▸ i.isLt⟩ := Fin.ext hki
            subst hk'
            exact (hstep i).trans (congrArg Prod.fst hb)
          have hres : ∀ {ic : Fin D.size} {c : Fin k.val} {vs' : List V},
              ic.val < i.val → c.val = (buildStepAndTarget D c₀ ic).2.1.val.val →
              DecisionReachable D ic → P.DAGPath ⟨c.val, Nat.lt_trans c.isLt k.isLt⟩ vs' →
              (∀ ws, D.Path ic ws → D.Path i (v :: ws)) →
              ∃ ws, D.Path i ws ∧ List.Sublist (v :: vs') ws := fun hlt hcv hr hsubp hmk => by
            obtain ⟨ws, hws, hsub'⟩ := ih _ hlt _ hcv _ hr hsubp
            exact ⟨v :: ws, hmk ws hws, List.Sublist.cons_cons v hsub'⟩
          cases hpath with
          | mem hm => exact nomatch hsk.symm.trans hm
          | @resolve_left _ w l r vs' hm hsubp =>
            injection hsk.symm.trans hm with hveq hleq _
            subst hveq
            exact hres zero.isLt (congrArg Fin.val hleq).symm (hreach.branch_zero hst) hsubp
              (fun _ => .branch_zero hst)
          | @resolve_right _ w l r vs' hm hsubp =>
            injection hsk.symm.trans hm with hveq _ hreq
            subst hveq
            exact hres one.isLt (congrArg Fin.val hreq).symm (hreach.branch_one hst) hsubp
              (fun _ => .branch_one hst)

/-- **Completeness of Regular Resolution w.r.t. Read-Once Decision DAGs**: every Read-Once Decision
DAG solving `Search(φ)` yields a Regular Resolution refutation of size at most `D.size`. -/
theorem exists_regular_resolutionDAG_of_decisionDAG [DecidableEq V]
    {D : DecisionDAG V (Clause V)} (hro : D.IsReadOnce) (hfind : D.FindsFalsifiedClause φ) :
    ∃ P : ResolutionDAG φ, P.IsRegular ∧ P.size ≤ D.size := by
  let c₀ := D.eval (fun _ => false)
  let step : (i : Fin D.size) → DAGStep V i.val := fun i => (buildStepAndTarget D c₀ i).1
  let root : Fin D.size := (buildStepAndTarget D c₀ D.start).2.1.val
  have hroot_nil : dagClause step root = [] := by
    rw [← build_clause_eq D c₀ D.start]
    refine clause_eq_nil_of_forall_eval_false fun σ => ?_
    exact (build_valid_and_falsified hro hfind D.start).2 ⟨[], .start⟩ [] .start σ fun _ hp => by
      simp at hp
  let P : ResolutionDAG φ :=
    { size := D.size
      step := step
      valid := fun i => (build_valid_and_falsified hro hfind i).1
      root := root
      root_eq_nil := hroot_nil }
  refine ⟨P, fun vs hpath => ?_, le_rfl⟩
  obtain ⟨ws, hws, hsub'⟩ :=
    build_dagPath_sublist c₀ P rfl (fun _ => rfl) D.start P.root rfl vs ⟨[], .start⟩ hpath
  exact hsub'.nodup (hro ws hws)

/-- **Exact size equivalence between Regular Resolution and Read-Once Decision DAGs**:
`φ` has a Regular Resolution refutation of size at most `s` iff there is a Read-Once Decision DAG
of size at most `s` solving `Search(φ)`. -/
theorem regularRefutableInSize_iff_exists_readOnce_decisionDAG [DecidableEq V]
    (φ : CNF V) (s : ℕ) :
    φ.RegularRefutableInSize s ↔
      ∃ D : DecisionDAG V (Clause V), D.IsReadOnce ∧ D.FindsFalsifiedClause φ ∧ D.size ≤ s := by
  constructor
  · rintro ⟨P, hreg, hsize⟩
    exact ⟨P.toDecisionDAG, P.isReadOnce_toDecisionDAG hreg,
      P.findsFalsifiedClause_toDecisionDAG, hsize⟩
  · rintro ⟨D, hro, hfind, hsize⟩
    obtain ⟨P, hreg, hP⟩ := exists_regular_resolutionDAG_of_decisionDAG hro hfind
    exact ⟨P, hreg, hP.trans hsize⟩

end DecisionToResolution

section TreeLikeToRegular

open Cslib.DecisionTree Cslib.BitString

private def dtTotalNodes {ι β : Type*} : DecisionTree ι β → ℕ
  | .leaf _ => 1
  | .node _ l r => 1 + dtTotalNodes l + dtTotalNodes r

private theorem dtTotalNodes_eq {ι β : Type*} (t : DecisionTree ι β) :
    dtTotalNodes t + 1 = 2 * t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ l r ihl ihr =>
    simp only [dtTotalNodes, DecisionTree.leafCount]
    omega

private theorem dtTotalNodes_prune_le [DecidableEq V] {α : Type*}
    (t : DecisionTree V α) (ρ : PartialAssignment V) :
    dtTotalNodes (t.prune ρ) ≤ dtTotalNodes t := by
  induction t generalizing ρ with
  | leaf _ => simp [DecisionTree.prune, dtTotalNodes]
  | node i l r ihl ihr =>
    cases hρ : ρ i with
    | some b =>
      cases b with
      | false =>
        simp only [DecisionTree.prune, hρ, dtTotalNodes]
        exact (ihl ρ).trans (by omega)
      | true =>
        simp only [DecisionTree.prune, hρ, dtTotalNodes]
        exact (ihr ρ).trans (by omega)
    | none =>
      simp only [DecisionTree.prune, hρ, dtTotalNodes]
      have hl := ihl (Function.update ρ i (some false))
      have hr := ihr (Function.update ρ i (some true))
      omega

private def leafDecisionDAG {α : Type*} (a : α) : DecisionDAG V α :=
  ⟨1, fun _ => .leaf a, ⟨0, Nat.zero_lt_one⟩⟩

private def branchDecisionDAG {α : Type*} (v : V) (Dl Dr : DecisionDAG V α) :
    DecisionDAG V α :=
  let nl := Dl.size
  let nr := Dr.size
  let step : (i : Fin (nl + nr + 1)) → DecisionStep V α i.val := fun i =>
    if hi : i.val < nl then
      match Dl.step ⟨i.val, hi⟩ with
      | .leaf a => .leaf a
      | .branch w z o => .branch w ⟨z.val, z.isLt⟩ ⟨o.val, o.isLt⟩
    else if hj : i.val < nl + nr then
      let k : Fin Dr.size := ⟨i.val - nl, by omega⟩
      (match Dr.step k with
        | .leaf a => .leaf a
        | .branch w z o =>
            .branch w ⟨nl + z.val, by have hz : z.val < i.val - nl := z.isLt; omega⟩
              ⟨nl + o.val, by have ho : o.val < i.val - nl := o.isLt; omega⟩ :
        DecisionStep V α i.val)
    else
      .branch v ⟨Dl.start.val, by have := Dl.start.isLt; omega⟩
        ⟨nl + Dr.start.val, by have := Dr.start.isLt; omega⟩
  ⟨nl + nr + 1, step, ⟨nl + nr, Nat.lt_succ_self _⟩⟩

private def decisionDAGOfTree {α : Type*} : DecisionTree V α → DecisionDAG V α
  | .leaf a => leafDecisionDAG a
  | .node v l r => branchDecisionDAG v (decisionDAGOfTree l) (decisionDAGOfTree r)

private theorem decisionDAGOfTree_size {α : Type*} (t : DecisionTree V α) :
    (decisionDAGOfTree t).size = dtTotalNodes t := by
  induction t with
  | leaf _ => rfl
  | node _ l r ihl ihr =>
    change (decisionDAGOfTree l).size + (decisionDAGOfTree r).size + 1 =
      1 + dtTotalNodes l + dtTotalNodes r
    omega

private def shiftDecisionStep {α : Type*} {n : ℕ} (off : ℕ) :
    DecisionStep V α n → DecisionStep V α (off + n)
  | .leaf a => .leaf a
  | .branch w z o =>
      .branch w ⟨off + z.val, Nat.add_lt_add_left z.isLt off⟩
        ⟨off + o.val, Nat.add_lt_add_left o.isLt off⟩

private theorem decisionDAGOfTree_step_left_zero {α : Type*} {v : V} {l r : DecisionTree V α}
    (j : Fin (decisionDAGOfTree l).size) :
    (decisionDAGOfTree (.node v l r)).step
        ⟨0 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 0)
          (by change 0 + (decisionDAGOfTree l).size ≤
                (decisionDAGOfTree l).size + (decisionDAGOfTree r).size + 1; omega)⟩ =
      shiftDecisionStep 0 ((decisionDAGOfTree l).step j) := by
  rcases j with ⟨j, hj⟩
  have hj0 : 0 + j < (decisionDAGOfTree l).size := by omega
  dsimp only [decisionDAGOfTree, branchDecisionDAG]
  rw [dite_eq_left hj0]
  have hcongr : ∀ (m : ℕ) (hm : m = j) (hm_lt : m < (decisionDAGOfTree l).size),
      (match (decisionDAGOfTree l).step ⟨m, hm_lt⟩ with
        | .leaf a => .leaf a
        | .branch w z o => .branch w z o : DecisionStep V α m) =
      (match (decisionDAGOfTree l).step ⟨j, hj⟩ with
        | .leaf a => .leaf a
        | .branch w z o =>
            .branch w ⟨0 + z.val, by simp [hm]⟩
              ⟨0 + o.val, by simp [hm]⟩) := by
    rintro m rfl _
    cases (decisionDAGOfTree l).step ⟨m, hj⟩ with
    | leaf a => rfl
    | branch w z o => simp
  refine (Eq.trans ?_ (hcongr (0 + j) (Nat.zero_add j) hj0)).trans ?_
  · cases (decisionDAGOfTree l).step ⟨0 + j, hj0⟩ <;> rfl
  · cases (decisionDAGOfTree l).step ⟨j, hj⟩ <;> rfl

private theorem decisionDAGOfTree_step_right {α : Type*} {v : V} {l r : DecisionTree V α}
    (j : Fin (decisionDAGOfTree r).size) :
    (decisionDAGOfTree (.node v l r)).step
        ⟨(decisionDAGOfTree l).size + j.val, by
          change (decisionDAGOfTree l).size + j.val <
            (decisionDAGOfTree l).size + (decisionDAGOfTree r).size + 1
          have := j.isLt; omega⟩ =
      shiftDecisionStep (decisionDAGOfTree l).size ((decisionDAGOfTree r).step j) := by
  have hi : ¬ (decisionDAGOfTree l).size + j.val < (decisionDAGOfTree l).size := by omega
  have hj : (decisionDAGOfTree l).size + j.val <
      (decisionDAGOfTree l).size + (decisionDAGOfTree r).size := by have := j.isLt; omega
  dsimp only [decisionDAGOfTree, branchDecisionDAG]
  rw [dite_eq_right hi, dite_eq_left hj]
  have hcongr : ∀ (k : Fin (decisionDAGOfTree r).size) (hk : k = j),
      (match (decisionDAGOfTree r).step k with
        | .leaf a => .leaf a
        | .branch w z o =>
            .branch w ⟨(decisionDAGOfTree l).size + z.val,
                by subst hk; exact Nat.add_lt_add_left z.isLt _⟩
              ⟨(decisionDAGOfTree l).size + o.val,
                by subst hk; exact Nat.add_lt_add_left o.isLt _⟩ :
        DecisionStep V α ((decisionDAGOfTree l).size + j.val)) =
      shiftDecisionStep (decisionDAGOfTree l).size ((decisionDAGOfTree r).step j) := by
    rintro k rfl; cases (decisionDAGOfTree r).step k <;> rfl
  let k0 : Fin (decisionDAGOfTree r).size :=
    ⟨(decisionDAGOfTree l).size + j.val - (decisionDAGOfTree l).size, by have := j.isLt; omega⟩
  convert hcongr k0 (Fin.ext (by simp [k0]))
  cases (decisionDAGOfTree r).step k0 <;> rfl

private theorem decisionDAGOfTree_step_root {α : Type*} (v : V) (l r : DecisionTree V α) :
    (decisionDAGOfTree (.node v l r)).step (decisionDAGOfTree (.node v l r)).start =
      .branch v
        ⟨(decisionDAGOfTree l).start.val, by
          change (decisionDAGOfTree l).start.val <
            (decisionDAGOfTree l).size + (decisionDAGOfTree r).size
          have := (decisionDAGOfTree l).start.isLt; omega⟩
        ⟨(decisionDAGOfTree l).size + (decisionDAGOfTree r).start.val, by
          change (decisionDAGOfTree l).size + (decisionDAGOfTree r).start.val <
            (decisionDAGOfTree l).size + (decisionDAGOfTree r).size
          have := (decisionDAGOfTree r).start.isLt; omega⟩ := by
  have h1 : ¬ (decisionDAGOfTree l).size + (decisionDAGOfTree r).size <
      (decisionDAGOfTree l).size := by omega
  have h2 : ¬ (decisionDAGOfTree l).size + (decisionDAGOfTree r).size <
      (decisionDAGOfTree l).size + (decisionDAGOfTree r).size := Nat.lt_irrefl _
  dsimp only [decisionDAGOfTree, branchDecisionDAG]
  rw [dite_eq_right h1, dite_eq_right h2]

private theorem evalFrom_of_step_shift {α : Type*} {D D' : DecisionDAG V α} {off : ℕ}
    (hoff : off + D'.size ≤ D.size)
    (hstep : ∀ j : Fin D'.size,
      D.step ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ =
        shiftDecisionStep off (D'.step j))
    (σ : V → Bool) (j : Fin D'.size) :
    D.evalFrom ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ σ =
      D'.evalFrom j σ := by
  induction j using Fin.strong_induction_on with
  | _ j ih =>
    cases hst : D'.step j with
    | leaf a =>
      rw [DecisionDAG.evalFrom,
        decisionDAGEval_leaf _ (by simpa [hst, shiftDecisionStep] using hstep j),
        DecisionDAG.evalFrom, decisionDAGEval_leaf _ hst]
    | branch w z o =>
      rw [DecisionDAG.evalFrom,
        decisionDAGEval_branch _ (by simpa [hst, shiftDecisionStep] using hstep j),
        DecisionDAG.evalFrom, decisionDAGEval_branch _ hst]
      cases σ w
      · exact ih ⟨z.val, Nat.lt_trans z.isLt j.isLt⟩ z.isLt
      · exact ih ⟨o.val, Nat.lt_trans o.isLt j.isLt⟩ o.isLt

private theorem path_of_step_shift {α : Type*} {D D' : DecisionDAG V α} {off : ℕ}
    (hoff : off + D'.size ≤ D.size)
    (hstep : ∀ j : Fin D'.size,
      D.step ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ =
        shiftDecisionStep off (D'.step j))
    (j : Fin D'.size) (vs : List V)
    (hp : D.Path ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ vs) :
    D'.Path j vs := by
  induction j using Fin.strong_induction_on generalizing vs with
  | _ j ih =>
    cases hst : D'.step j with
    | leaf a =>
      have hd : D.step ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ =
          .leaf a := by simpa [hst, shiftDecisionStep] using hstep j
      cases hp with
      | leaf _ => exact .leaf hst
      | branch_zero hm => rw [hd] at hm; cases hm
      | branch_one hm => rw [hd] at hm; cases hm
    | branch w z o =>
      have hd : D.step ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩ =
          .branch w ⟨off + z.val, Nat.add_lt_add_left z.isLt off⟩
            ⟨off + o.val, Nat.add_lt_add_left o.isLt off⟩ := by
        simpa [hst, shiftDecisionStep] using hstep j
      cases hp with
      | leaf hm => rw [hd] at hm; cases hm
      | branch_zero hm hsub =>
        rw [hd] at hm
        injection hm with hveq hzeq _
        subst hveq
        rw [← hzeq] at hsub
        exact .branch_zero hst (ih ⟨z.val, Nat.lt_trans z.isLt j.isLt⟩ z.isLt _ hsub)
      | branch_one hm hsub =>
        rw [hd] at hm
        injection hm with hveq _ hoeq
        subst hveq
        rw [← hoeq] at hsub
        exact .branch_one hst (ih ⟨o.val, Nat.lt_trans o.isLt j.isLt⟩ o.isLt _ hsub)

private theorem decisionDAGOfTree_left_le {α : Type*} (v : V) (l r : DecisionTree V α) :
    0 + (decisionDAGOfTree l).size ≤ (decisionDAGOfTree (.node v l r)).size := by
  change 0 + (decisionDAGOfTree l).size ≤
    (decisionDAGOfTree l).size + (decisionDAGOfTree r).size + 1
  omega

private theorem decisionDAGOfTree_right_le {α : Type*} (v : V) (l r : DecisionTree V α) :
    (decisionDAGOfTree l).size + (decisionDAGOfTree r).size ≤
      (decisionDAGOfTree (.node v l r)).size := by
  change (decisionDAGOfTree l).size + (decisionDAGOfTree r).size ≤
    (decisionDAGOfTree l).size + (decisionDAGOfTree r).size + 1
  omega

private theorem eval_decisionDAGOfTree {α : Type*} (t : DecisionTree V α) (σ : V → Bool) :
    (decisionDAGOfTree t).eval σ = t.eval σ := by
  induction t with
  | leaf a =>
    simp [decisionDAGOfTree, leafDecisionDAG, DecisionDAG.eval, DecisionDAG.evalFrom,
      DecisionTree.eval]
  | node v l r ihl ihr =>
    have hl := evalFrom_of_step_shift (decisionDAGOfTree_left_le v l r)
      (decisionDAGOfTree_step_left_zero (v := v) (l := l) (r := r)) σ (decisionDAGOfTree l).start
    have hr := evalFrom_of_step_shift (decisionDAGOfTree_right_le v l r)
      (decisionDAGOfTree_step_right (v := v) (l := l) (r := r)) σ (decisionDAGOfTree r).start
    rw [DecisionDAG.eval, DecisionDAG.evalFrom,
      decisionDAGEval_branch _ (decisionDAGOfTree_step_root v l r), DecisionTree.eval_node]
    cases hσv : σ v
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
      simpa only [Nat.zero_add, ← ihl] using hl
    · simp only [↓reduceIte, Bool.cond_true]
      simpa only [← ihr] using hr

private theorem path_decisionDAGOfTree_prune [DecidableEq V] {α : Type*}
    (t : DecisionTree V α) (ρ : PartialAssignment V) :
    ∀ vs, (decisionDAGOfTree (t.prune ρ)).Path (decisionDAGOfTree (t.prune ρ)).start vs →
      vs.Nodup ∧ ∀ v ∈ vs, ρ v = none := by
  induction t generalizing ρ with
  | leaf a =>
    intro vs hpath
    simp only [DecisionTree.prune] at hpath
    cases hpath with
    | leaf _ => exact ⟨List.nodup_nil, fun _ hv => by simp at hv⟩
    | branch_zero hm => simp [decisionDAGOfTree, leafDecisionDAG] at hm
    | branch_one hm => simp [decisionDAGOfTree, leafDecisionDAG] at hm
  | node v l r ihl ihr =>
    intro vs hpath
    have hpr : (DecisionTree.node v l r).prune ρ =
        match ρ v with
        | some false => l.prune ρ
        | some true => r.prune ρ
        | none =>
            .node v (l.prune (Function.update ρ v (some false)))
              (r.prune (Function.update ρ v (some true))) := rfl
    cases hρ : ρ v with
    | some b =>
      rw [hpr, hρ] at hpath
      cases b
      · exact ihl ρ vs hpath
      · exact ihr ρ vs hpath
    | none =>
      let tl := l.prune (Function.update ρ v (some false))
      let tr := r.prune (Function.update ρ v (some true))
      have hfinish : ∀ {b : Bool} {vs' : List V},
          vs'.Nodup → (∀ w ∈ vs', Function.update ρ v (some b) w = none) →
          (v :: vs').Nodup ∧ ∀ w ∈ v :: vs', ρ w = none := by
        intro b vs' hnd hfree
        have hnv : v ∉ vs' := fun hv => by
          have := hfree v hv
          simp at this
        refine ⟨List.nodup_cons.2 ⟨hnv, hnd⟩, fun w hw => ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hρ
        · have hne : w ≠ v := fun heq => hnv (heq ▸ hw')
          simpa [Function.update_of_ne hne] using hfree w hw'
      rw [hpr, hρ] at hpath
      change (decisionDAGOfTree (.node v tl tr)).Path
        (decisionDAGOfTree (.node v tl tr)).start vs at hpath
      have hroot := decisionDAGOfTree_step_root v tl tr
      cases hpath with
      | leaf hm => rw [hroot] at hm; simp at hm
      | branch_zero hm hsub =>
        rw [hroot] at hm
        injection hm with hveq hst0 _
        subst hveq
        rw [← hst0] at hsub
        have hsub' := path_of_step_shift (decisionDAGOfTree_left_le v tl tr)
          (decisionDAGOfTree_step_left_zero (v := v) (l := tl) (r := tr))
          (decisionDAGOfTree tl).start _ (by simpa only [Nat.zero_add] using hsub)
        obtain ⟨hnd, hfree⟩ := ihl _ _ hsub'
        exact hfinish hnd hfree
      | branch_one hm hsub =>
        rw [hroot] at hm
        injection hm with hveq _ hst1
        subst hveq
        rw [← hst1] at hsub
        have hsub' := path_of_step_shift (decisionDAGOfTree_right_le v tl tr)
          (decisionDAGOfTree_step_right (v := v) (l := tl) (r := tr))
          (decisionDAGOfTree tr).start _ hsub
        obtain ⟨hnd, hfree⟩ := ihr _ _ hsub'
        exact hfinish hnd hfree

/-- **`Tree-Like ⊆ Regular`**: every tree-like Resolution refutation of size `s` yields a
Regular Resolution refutation of size at most `s`. -/
theorem Derivation.exists_regularRefutableInSize [DecidableEq V]
    (d : φ.Derivation []) : φ.RegularRefutableInSize d.size := by
  let D := decisionDAGOfTree (d.toDecisionTree.prune PartialAssignment.empty)
  have hro : D.IsReadOnce := fun vs h =>
    (path_decisionDAGOfTree_prune d.toDecisionTree PartialAssignment.empty vs h).1
  have hfind : D.FindsFalsifiedClause φ := fun σ => by
    have hev : D.eval σ = d.toDecisionTree.eval σ := by
      rw [eval_decisionDAGOfTree, DecisionTree.eval_prune_empty]
    rw [hev]
    exact d.findsFalsifiedClause_toDecisionTree σ
  have hsize : D.size ≤ d.size := by
    have h1 : D.size = dtTotalNodes (d.toDecisionTree.prune PartialAssignment.empty) :=
      decisionDAGOfTree_size _
    have h2 := dtTotalNodes_prune_le d.toDecisionTree PartialAssignment.empty
    have h3 := dtTotalNodes_eq d.toDecisionTree
    have h4 := d.two_mul_leafCount_toDecisionTree
    omega
  exact (regularRefutableInSize_iff_exists_readOnce_decisionDAG φ d.size).2
    ⟨D, hro, hfind, hsize⟩

end TreeLikeToRegular

end CNF

end DecisionDAGSection

end Cslib.Logic.PL
