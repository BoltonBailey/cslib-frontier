/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Constraints
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph
import Mathlib.Basic.Finite.Sigma

/-!
# Ranked graphs for principal STLC typing

The signature uses a nullary symbol per rigid base type and a binary arrow symbol.
An equation becomes a request, with a constructor vertex for an arrow. The context
contributes rigid type trees attached to the shared ports for its free variables.

## Main results

* `typing_iff_compiled_graph_model` characterizes schematic CSLib typing.
* `Typing.exists_acyclic_compilation` gives a well-founded quotient from a closed typing.
* `TypeProblem.principalTypes_factor` factors every solution through the principal
  readback at all source ports by one simultaneous substitution.
* `compiled_closed_height_sup_eq` equates solver height with the maximum principal
  arrow depth on closed input.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open FirstOrder
open TermRewriting
open Untyped

universe u v w z

/-- The rigid atoms and binary arrow of the first-order STLC signature. -/
inductive TypeSymbol (Base : Type v) : ℕ → Type v
  /-- A rigid base type. -/
  | atom (a : Base) : TypeSymbol Base 0
  /-- The ordered domain and codomain of a function type. -/
  | arrow : TypeSymbol Base 2

/-- The first-order signature of types with rigid base types and metavariables. -/
@[expose] def typeLanguage (Base : Type v) : Language.{v, 0} where
  Functions := TypeSymbol Base
  Relations _ := Empty

variable {Base : Type v} {X : Type w} {Y : Type z}

private def toTypeTerm : Ty (Base ⊕ X) → (typeLanguage Base).Term X
  | .base (.inl a) => .func (.atom a) Fin.elim0
  | .base (.inr x) => .var x
  | .arrow a b => .func .arrow (Fin.cases (toTypeTerm a) (fun _ => toTypeTerm b))

private def fromTypeTerm : (typeLanguage Base).Term X → Ty (Base ⊕ X)
  | .var x => .base (.inr x)
  | .func (.atom a) _ => .base (.inl a)
  | .func .arrow ts => .arrow (fromTypeTerm (ts 0)) (fromTypeTerm (ts 1))

/-- STLC types over a sum, distinguishing rigid atoms on the left from substitutable
metavariables on the right, are terms of the first-order type signature. -/
def typeTermEquiv : Ty (Base ⊕ X) ≃ (typeLanguage Base).Term X where
  toFun := toTypeTerm
  invFun := fromTypeTerm
  left_inv t := by
    induction t with
    | base a => cases a <;> rfl
    | arrow a b ha hb =>
      change Ty.arrow (fromTypeTerm (toTypeTerm a)) (fromTypeTerm (toTypeTerm b)) = .arrow a b
      rw [ha, hb]
  right_inv t := by
    induction t with
    | var x => rfl
    | @func n f ts ih =>
      change TypeSymbol Base n at f
      cases f with
      | atom a =>
        change Language.Term.func (L := typeLanguage Base) (TypeSymbol.atom a) Fin.elim0 = _
        exact congrArg (Language.Term.func (L := typeLanguage Base) (TypeSymbol.atom a))
          (Subsingleton.elim _ _)
      | arrow =>
        simp only [fromTypeTerm, toTypeTerm, ih]
        congr 1
        exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

@[simp] theorem typeTermEquiv_atom (a : Base) :
    typeTermEquiv (.base (.inl a) : Ty (Base ⊕ X)) = .func (.atom a) Fin.elim0 := by
  unfold typeTermEquiv
  rfl

@[simp] theorem typeTermEquiv_meta (x : X) :
    typeTermEquiv (.base (.inr x) : Ty (Base ⊕ X)) = .var x := by
  unfold typeTermEquiv
  rfl

@[simp] theorem typeTermEquiv_arrow (a b : Ty (Base ⊕ X)) :
    typeTermEquiv (.arrow a b) =
      .func .arrow (Fin.cases (typeTermEquiv a) (fun _ => typeTermEquiv b)) := by
  unfold typeTermEquiv
  rfl

/-- Substituting for the metavariables commutes with reading types into graph terms. -/
theorem typeTermEquiv_subst (σ : X → Ty (Base ⊕ Y)) (t : Ty (Base ⊕ X)) :
    (typeTermEquiv t).subst (fun x => typeTermEquiv (σ x)) =
      typeTermEquiv (t.liftTypes (Sum.elim (fun a => .base (.inl a)) σ)) := by
  induction t with
  | base a =>
    cases a with
    | inl b =>
      simp only [typeTermEquiv_atom, Ty.liftTypes, Sum.elim_inl, Language.Term.subst]
      exact congrArg (Language.Term.func (L := typeLanguage Base) (TypeSymbol.atom b))
        (Subsingleton.elim _ _)
    | inr x => simp only [typeTermEquiv_meta, Ty.liftTypes, Sum.elim_inr, Language.Term.subst]
  | arrow a b ha hb =>
    simp only [Ty.liftTypes, typeTermEquiv_arrow, Language.Term.subst]
    congr 1
    exact funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

/-- An occurrence of a subtree in a rigid context type, indexed by its root and its subtree. -/
inductive TypePosition : Ty Base → Ty Base → Type v
  /-- The subtree at the root. -/
  | root (A : Ty Base) : TypePosition A A
  /-- A subtree in the domain of an arrow. -/
  | domain {A B C} : TypePosition A C → TypePosition (.arrow A B) C
  /-- A subtree in the codomain of an arrow. -/
  | codomain {A B C} : TypePosition B C → TypePosition (.arrow A B) C

namespace TypePosition

/-- Concatenate a path to a subtree with a path within that subtree. -/
private def thenInside {A B C : Ty Base}
    (outer : TypePosition A B) (inner : TypePosition B C) : TypePosition A C :=
  match outer with
  | .root _ => inner
  | .domain p => .domain (p.thenInside inner)
  | .codomain p => .codomain (p.thenInside inner)

instance (A : Ty Base) : Finite (Σ B, TypePosition A B) := by
  induction A with
  | base x =>
    refine Finite.of_surjective (fun _ : Unit => ⟨_, TypePosition.root (.base x)⟩) ?_
    rintro ⟨_, p⟩
    cases p
    exact ⟨(), rfl⟩
  | arrow a b _ _ =>
    let extend : Option ((Σ B, TypePosition a B) ⊕ (Σ B, TypePosition b B)) →
        Σ B, TypePosition (.arrow a b) B
      | none => ⟨_, .root _⟩
      | some (.inl ⟨_, p⟩) => ⟨_, .domain p⟩
      | some (.inr ⟨_, p⟩) => ⟨_, .codomain p⟩
    apply Finite.of_surjective extend
    rintro ⟨_, p⟩
    cases p with
    | root => exact ⟨none, rfl⟩
    | domain p => exact ⟨some (.inl ⟨_, p⟩), rfl⟩
    | codomain p => exact ⟨some (.inr ⟨_, p⟩), rfl⟩

end TypePosition

/-- An externally declared rigid type and its port in the program. -/
structure RigidDeclaration (Base : Type v) (Port : Type u) where
  /-- The shared port for occurrences of the declared variable. -/
  port : Port
  /-- The declared type, with rigid base leaves. -/
  type : Ty Base

/-- The local type equations together with the rigid types of the supplied context. -/
structure TypeProblem (Base : Type v) (Port : Type u) where
  /-- The type equations generated from the source syntax. -/
  equations : List (TypeConstraint Port)
  /-- The context roots and their rigid types. -/
  declarations : List (RigidDeclaration Base Port)

namespace TypeProblem

variable {Port : Type u} (problem : TypeProblem Base Port)

/-- Source ports, one helper per equation, and the occurrences of supplied rigid types. -/
inductive Vertex
  /-- The type port of a source occurrence or binder, or a shared context port. -/
  | port (p : Port)
  /-- A helper for the right side of an equation. -/
  | equation (i : Fin problem.equations.length)
  /-- A node in a rigid type supplied by the context. -/
  | rigid (i : Fin problem.declarations.length) {subtree : Ty Base}
      (p : TypePosition (problem.declarations.get i).type subtree)

instance [Finite Port] : Finite problem.Vertex := by
  let vertex : Port ⊕ (Fin problem.equations.length ⊕
      Σ i : Fin problem.declarations.length,
        Σ B, TypePosition (problem.declarations.get i).type B) →
      problem.Vertex
    | .inl p => .port p
    | .inr (.inl i) => .equation i
    | .inr (.inr ⟨i, _, p⟩) => .rigid i p
  apply Finite.of_surjective vertex
  intro v
  cases v with
  | port p => exact ⟨.inl p, rfl⟩
  | equation i => exact ⟨.inr (.inl i), rfl⟩
  | rigid i p => exact ⟨.inr (.inr ⟨i, _, p⟩), rfl⟩

/-- The descriptor graph for the type equations. Source ports have variable descriptors.
Equation helpers describe an arrow or stand for a variable alias. -/
def graph : RankedTermGraph (typeLanguage Base) problem.Vertex where
  node
    | .port _ => .var
    | .equation i =>
      match problem.equations[i.val] with
      | .same _ _ => .var
      | .arrow _ a b => .app .arrow (Fin.cases (.port a) (fun _ => .port b))
    | .rigid _ (subtree := .base a) _ => .app (.atom a) Fin.elim0
    | .rigid i (subtree := .arrow A B) p =>
      .app .arrow
        (Fin.cases (.rigid i (p.thenInside (.domain (.root A))))
          (fun _ => .rigid i (p.thenInside (.codomain (.root B)))))

/-- Without rigid declarations every constructor is an arrow. -/
theorem clashFree_of_no_declarations (closed : problem.declarations = [])
    (r : Setoid problem.Vertex) : problem.graph.ClashFree r := by
  apply problem.graph.clashFree_of_single_symbol TypeSymbol.arrow
  intro v
  cases v with
  | port => exact .inl rfl
  | equation i =>
    simp only [TypeProblem.graph]
    cases problem.equations[i.val] with
    | same => exact .inl rfl
    | arrow => exact .inr ⟨_, rfl⟩
  | rigid i _ =>
    exact (Nat.not_lt_zero _ (by simpa only [closed, List.length_nil] using i.isLt)).elim

private def equationRequests (i : Fin problem.equations.length) :
    List (problem.Vertex × problem.Vertex) :=
  match problem.equations[i.val] with
  | .same a b => [(.equation i, .port a), (.port a, .port b)]
  | .arrow a _ _ => [(.equation i, .port a)]

/-- Attach each equation helper to its left side, enforce variable aliases, and
attach each rigid type root to its context port. -/
def requests : List (problem.Vertex × problem.Vertex) :=
  (List.ofFn problem.equationRequests).flatten ++ List.ofFn fun i =>
    (.rigid i (.root (problem.declarations.get i).type), .port (problem.declarations.get i).port)

/-- The classes in the least downward quotient of a type problem. -/
abbrev Classes := Quotient (problem.graph.closure problem.requests)

/-- The ranked graph obtained by identifying the classes forced by the equations. -/
noncomputable abbrev quotient : RankedTermGraph (typeLanguage Base) problem.Classes :=
  problem.graph.quotientGraph (problem.graph.closure problem.requests)

private theorem mem_requests (u v : problem.Vertex) :
    (u, v) ∈ problem.requests ↔
      (∃ i, (u, v) ∈ problem.equationRequests i) ∨
      ∃ i : Fin problem.declarations.length,
        (.rigid i (.root (problem.declarations.get i).type),
          .port (problem.declarations.get i).port) = (u, v) := by
  simp [requests, List.mem_flatten, List.mem_ofFn]

/-- For an empty context, every quotient class has a source term or binder port.
In particular, equation helpers cannot introduce a deeper unreported class. -/
theorem exists_port_in_class (closed : problem.declarations = []) (vertex : problem.Vertex) :
    ∃ port, problem.graph.closure problem.requests vertex (.port port) := by
  cases vertex with
  | port p => exact ⟨p, .refl _⟩
  | equation i =>
    cases h : problem.equations[i.val] with
    | same a _ | arrow a _ _ =>
      exact ⟨a, .request ((problem.mem_requests ..).2
        (.inl ⟨i, by simp [equationRequests, h]⟩))⟩
  | rigid i _ =>
    exact (Nat.not_lt_zero _ (by simpa only [closed, List.length_nil] using i.isLt)).elim

/-- Satisfaction of the equations and the rigid types of the context. -/
@[expose] def Satisfies (τ : Port → Ty (Base ⊕ X)) : Prop :=
  (∀ e ∈ problem.equations, e.Holds τ) ∧
    ∀ d ∈ problem.declarations, τ d.port = d.type.liftTypes (fun a => .base (.inl a))

private def valueAt (τ : Port → Ty (Base ⊕ X)) : problem.Vertex → Ty (Base ⊕ X)
  | .port p => τ p
  | .equation i =>
    match problem.equations[i.val] with
    | .same a _ | .arrow a _ _ => τ a
  | .rigid _ (subtree := t) _ => t.liftTypes (fun a => .base (.inl a))

/-- Each solution of the type equations has a ranked-graph model with the same
value at every source port. -/
theorem exists_isModel_of_satisfies {τ : Port → Ty (Base ⊕ X)}
    (h : problem.Satisfies τ) :
    ∃ value : problem.Vertex → (typeLanguage Base).Term X,
      problem.graph.IsModel problem.requests value ∧
      ∀ port, value (.port port) = typeTermEquiv (τ port) := by
  refine ⟨typeTermEquiv ∘ problem.valueAt τ, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro vertex n symbol children he
    cases vertex with
    | port p => cases he
    | equation i =>
      cases hi : problem.equations[i.val] with
      | same a b => simp [graph, hi] at he
      | arrow a b c =>
        simp only [graph, hi] at he
        cases he
        have hs := h.1 _ (List.getElem_mem (l := problem.equations) i.isLt)
        rw [hi, TypeConstraint.Holds] at hs
        simp only [Function.comp_apply, valueAt, hi, hs, typeTermEquiv_arrow]
        congr 1
        exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    | rigid i p =>
      rename_i t
      cases t with
      | base a =>
        cases he
        simp only [Function.comp_apply, valueAt, Ty.liftTypes, typeTermEquiv_atom]
        exact congrArg (Language.Term.func (L := typeLanguage Base) (TypeSymbol.atom a))
          (Subsingleton.elim _ _)
      | arrow A B =>
        cases he
        simp only [Function.comp_apply, valueAt, Ty.liftTypes, typeTermEquiv_arrow]
        congr 1
        exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  · intro a b he
    rcases (problem.mem_requests a b).mp he with ⟨i, hm⟩ | ⟨i, hm⟩
    · cases hi : problem.equations[i.val] with
      | same x y =>
        simp only [equationRequests, hi, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · cases hm
          simp [valueAt, hi]
        · cases hm
          have hs := h.1 _ (List.getElem_mem (l := problem.equations) i.isLt)
          rw [hi, TypeConstraint.Holds] at hs
          exact congrArg typeTermEquiv hs
      | arrow x y z =>
        simp only [equationRequests, hi, List.mem_singleton] at hm
        cases hm
        simp [valueAt, hi]
    · cases hm
      exact congrArg typeTermEquiv (h.2 _ (List.get_mem problem.declarations i)).symm

private theorem rigid_value {value : problem.Vertex → (typeLanguage Base).Term X}
    (h : problem.graph.IsModel problem.requests value) (i : Fin problem.declarations.length)
    (A : Ty Base) (p : TypePosition (problem.declarations.get i).type A) :
    value (.rigid i p) = typeTermEquiv (A.liftTypes (fun b => .base (.inl b))) := by
  induction A with
  | base b =>
    rw [h.app (parent := .rigid i p) (symbol := .atom b) (children := Fin.elim0) rfl]
    simp only [Ty.liftTypes, typeTermEquiv_atom]
    exact congrArg (Language.Term.func (L := typeLanguage Base) (TypeSymbol.atom b))
      (Subsingleton.elim _ _)
  | arrow A B ihA ihB =>
    let lhs := p.thenInside (.domain (.root A))
    let rhs := p.thenInside (.codomain (.root B))
    rw [h.app (parent := .rigid i p) (symbol := .arrow)
      (children := Fin.cases (.rigid i lhs) (fun _ => .rigid i rhs)) rfl]
    simp only [Ty.liftTypes, typeTermEquiv_arrow]
    congr 1
    exact funext (Fin.forall_fin_two.mpr ⟨ihA lhs, ihB rhs⟩)

/-- Restrict a ranked-graph model to the source ports to solve the original
type equations and agree with the context. -/
theorem satisfies_of_isModel {value : problem.Vertex → (typeLanguage Base).Term X}
    (h : problem.graph.IsModel problem.requests value) :
    problem.Satisfies (fun p => typeTermEquiv.symm (value (.port p))) := by
  constructor
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
    change TypeConstraint.Holds _ problem.equations[i.val]
    cases hi : problem.equations[i.val] with
    | same a b =>
      rw [TypeConstraint.Holds]
      have he := h.request ((problem.mem_requests (.port a) (.port b)).2
        (.inl ⟨i, by simp [equationRequests, hi]⟩))
      exact congrArg typeTermEquiv.symm he
    | arrow a b c =>
      rw [TypeConstraint.Holds]
      have he := h.request ((problem.mem_requests (.equation i) (.port a)).2
        (.inl ⟨i, by simp [equationRequests, hi]⟩))
      have hn : problem.graph.node (.equation i) = .app .arrow
          (Fin.cases (.port b) (fun _ => .port c)) := by simp [graph, hi]
      rw [h.app hn] at he
      apply typeTermEquiv.injective
      simp only [Equiv.apply_symm_apply, typeTermEquiv_arrow]
      refine he.symm.trans (congrArg
        (Language.Term.func (L := typeLanguage Base) (α := X) TypeSymbol.arrow) ?_)
      exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
    have he := h.request ((problem.mem_requests (.rigid i (.root (problem.declarations.get i).type))
      (.port (problem.declarations.get i).port)).2 (.inr ⟨i, rfl⟩))
    apply typeTermEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact he.symm.trans (rigid_value problem h i _ _)

end TypeProblem

variable {Var : Type u} [DecidableEq Var]

/-- A context whose declared base types remain rigid under metavariable substitution. -/
@[expose] def schematicContext (Γ : Context Var (Ty Base)) (X : Type w) :
    Context Var (Ty (Base ⊕ X)) :=
  Γ.map (Sigma.map id fun _ => Ty.liftTypes (fun a => .base (.inl a)))

private theorem schematic_lookup (Γ : Context Var (Ty Base)) (x : Var) :
    (schematicContext Γ X).dlookup x =
      (Γ.dlookup x).map (Ty.liftTypes (fun a => .base (Sum.inl a : Base ⊕ X))) :=
  List.dlookup_map₂ x

omit [DecidableEq Var] in
private theorem schematic_wf {Γ : Context Var (Ty Base)}
    (wf : HasWellFormed.wf Γ) : HasWellFormed.wf (schematicContext Γ X) :=
  List.NodupKeys.map₂ _ _ wf

private def declarationsOf (Γ : Context Var (Ty Base)) (t : Term Var) :
    List (RigidDeclaration Base (InferencePort Γ t)) :=
  Γ.attach.map fun ⟨entry, h⟩ =>
    ⟨.inr ⟨entry.1, List.mem_toFinset.mpr (List.mem_keys_of_mem h)⟩, entry.2⟩

private theorem declaration_mem {Γ : Context Var (Ty Base)} (t : Term Var)
    {x : Var} {T : Ty Base} (h : (⟨x, T⟩ : (_ : Var) × Ty Base) ∈ Γ) :
    (⟨.inr ⟨x, List.mem_toFinset.mpr (List.mem_keys_of_mem h)⟩, T⟩ :
      RigidDeclaration Base (InferencePort Γ t)) ∈ declarationsOf Γ t :=
  List.mem_map_of_mem (List.mem_attach Γ ⟨⟨x, T⟩, h⟩)

private theorem lookup_of_declarations {Γ : Context Var (Ty Base)} {t : Term Var}
    (τ : InferencePort Γ t → Ty (Base ⊕ X))
    (decl : ∀ d ∈ declarationsOf Γ t, τ d.port = d.type.liftTypes (fun a => .base (.inl a)))
    (x : Var) : (freePort Γ t x).map τ = (schematicContext Γ X).dlookup x := by
  rw [schematic_lookup]
  by_cases hx : x ∈ Γ.dom
  · have hs := List.dlookup_isSome.mpr (show x ∈ Γ.keys from List.mem_toFinset.mp hx)
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp hs
    rw [hA]
    simp only [freePort, dite_eq_left hx, Option.map_some, Option.some.injEq]
    exact decl _ (declaration_mem t (List.of_mem_dlookup hA))
  · have hm : x ∉ Γ.keys := fun hk => hx (List.mem_toFinset.mpr hk)
    rw [List.dlookup_eq_none.mpr hm]
    simp only [freePort, dite_eq_right hx, Option.map_none]

/-- Compile syntax to a finite type problem, or reject an unresolved occurrence. -/
def compileTypingProblem (Γ : Context Var (Ty Base)) (t : Term Var) :
    Option (TypeProblem Base (InferencePort Γ t)) :=
  (typingConstraints Γ t).map fun equations => ⟨equations, declarationsOf Γ t⟩

/-- Successful compilation of a closed term introduces no context declarations. -/
theorem declarations_of_compile_closed {t : Term Var}
    {problem : TypeProblem Base (InferencePort [] t)}
    (hc : compileTypingProblem [] t = some problem) : problem.declarations = [] := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc
  rfl

/-- A valuation solves the compiled problem exactly when its declaration
ports have the prescribed types and its source ports form a valid assignment. -/
theorem compiled_satisfies_iff {Γ : Context Var (Ty Base)} {t : Term Var}
    {problem : TypeProblem Base (InferencePort Γ t)}
    (hc : compileTypingProblem Γ t = some problem) (τ : InferencePort Γ t → Ty (Base ⊕ X)) :
    problem.Satisfies τ ↔
      (∀ d ∈ problem.declarations, τ d.port = d.type.liftTypes (fun a => .base (.inl a))) ∧
        (TypeAssignment.ofSlots t (τ ∘ Sum.inl)).Satisfies (schematicContext Γ X) [] := by
  obtain ⟨equations, he, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [TypeProblem.Satisfies, and_comm]
  refine and_congr_right fun decl => ?_
  have hs := solvesTypeConstraints_iff_satisfies τ (lookup_of_declarations τ decl) t [] Sum.inl
  change SolvesTypeConstraints τ (typingConstraints Γ t) ↔ _ at hs
  rw [he] at hs
  simpa [SolvesTypeConstraints] using hs

/-- Closing the context removes all declaration constraints. -/
theorem compiled_closed_satisfies_iff {t : Term Var}
    {problem : TypeProblem Base (InferencePort [] t)}
    (hc : compileTypingProblem [] t = some problem) (τ : InferencePort [] t → Ty (Base ⊕ X)) :
    problem.Satisfies τ ↔ (TypeAssignment.ofSlots t (τ ∘ Sum.inl)).Satisfies [] [] := by
  rw [compiled_satisfies_iff hc, declarations_of_compile_closed hc]
  simp [schematicContext]

/-- Every valid schematic assignment extends to a solution of the compiled problem
with the same types at all source occurrences and binders. -/
theorem TypeAssignment.Satisfies.exists_compiled_solution {Γ : Context Var (Ty Base)}
    {t : Term Var} {ann : TypeAssignment (Base ⊕ X) t}
    (valid : ann.Satisfies (schematicContext Γ X) []) (wf : HasWellFormed.wf Γ) :
    ∃ (problem : TypeProblem Base (InferencePort Γ t)) (τ : InferencePort Γ t → Ty (Base ⊕ X)),
      compileTypingProblem Γ t = some problem ∧ problem.Satisfies τ ∧
        ∀ i, τ (.inl i) = ann.atSlot i := by
  let tyAt (x : {x // x ∈ Γ.dom}) : Ty (Base ⊕ X) :=
    ((Γ.dlookup x.val).get (List.dlookup_isSome.mpr
      (List.mem_toFinset.mp x.property))).liftTypes (fun a => .base (.inl a))
  let τ : InferencePort Γ t → Ty (Base ⊕ X) := Sum.elim ann.atSlot tyAt
  have hdecl : ∀ d ∈ declarationsOf Γ t,
      τ d.port = d.type.liftTypes (fun a => .base (.inl a)) := by
    intro d hd
    unfold declarationsOf at hd
    obtain ⟨⟨⟨x, A⟩, hm⟩, _, rfl⟩ := List.mem_map.mp hd
    have hA := List.mem_dlookup wf hm
    change ((Γ.dlookup x).get _).liftTypes _ = _
    congr 1
    exact Option.get_of_eq_some _ hA
  have htyping :
      (TypeAssignment.ofSlots t (τ ∘ Sum.inl)).Satisfies (schematicContext Γ X) [] := by
    simpa only [τ, Function.comp_def, Sum.elim_inl, TypeAssignment.ofSlots_atSlot] using valid
  obtain ⟨eqs, he, hsol⟩ := (solvesTypeConstraints_iff_satisfies τ
    (lookup_of_declarations τ hdecl) t [] Sum.inl).mpr htyping
  change typingConstraints Γ t = some eqs at he
  refine ⟨⟨eqs, declarationsOf Γ t⟩, τ, ?_, ⟨hsol, hdecl⟩, fun _ => rfl⟩
  rw [compileTypingProblem, he]
  rfl

/-- Assignment solutions of the finite type problem give exactly the scoped CSLib typings
over the schematic base carrier. -/
theorem typing_iff_compiled_solution [HasFresh Var] {Γ : Context Var (Ty Base)}
    {t : Term Var} {A : Ty (Base ⊕ X)} (wf : HasWellFormed.wf Γ) :
    Typing (schematicContext Γ X) t A ↔
      ∃ (problem : TypeProblem Base (InferencePort Γ t))
        (τ : InferencePort Γ t → Ty (Base ⊕ X)),
        compileTypingProblem Γ t = some problem ∧
          τ (.inl .result) = A ∧ problem.Satisfies τ := by
  rw [typing_iff_exists_assignment (schematic_wf wf)]
  constructor
  · rintro ⟨ann, rfl, valid⟩
    obtain ⟨problem, τ, hc, solved, hτ⟩ := valid.exists_compiled_solution wf
    exact ⟨problem, τ, hc, (hτ _).trans ann.atSlot_result, solved⟩
  · rintro ⟨problem, τ, hcomp, hroot, hsol⟩
    exact ⟨TypeAssignment.ofSlots t (τ ∘ Sum.inl),
      (TypeAssignment.ofSlots_root t _).trans hroot,
      ((compiled_satisfies_iff hcomp τ).mp hsol).2⟩

/-- The type graph recognizes CSLib typing and puts the inferred type at the root port. -/
theorem typing_iff_compiled_graph_model [HasFresh Var] {Γ : Context Var (Ty Base)}
    {t : Term Var} {A : Ty (Base ⊕ X)} (wf : HasWellFormed.wf Γ) :
    Typing (schematicContext Γ X) t A ↔
      ∃ (problem : TypeProblem Base (InferencePort Γ t))
        (value : problem.Vertex → (typeLanguage Base).Term X),
        compileTypingProblem Γ t = some problem ∧
          value (.port (.inl .result)) = typeTermEquiv A ∧
          problem.graph.IsModel problem.requests value := by
  rw [typing_iff_compiled_solution wf]
  constructor
  · rintro ⟨problem, τ, hc, hroot, hτ⟩
    obtain ⟨value, hval, hport⟩ := problem.exists_isModel_of_satisfies hτ
    exact ⟨problem, value, hc, (hport _).trans (congrArg typeTermEquiv hroot), hval⟩
  · rintro ⟨problem, value, hc, hroot, hmodel⟩
    exact ⟨problem, fun p => typeTermEquiv.symm (value (.port p)), hc,
      (congrArg typeTermEquiv.symm hroot).trans (Equiv.symm_apply_apply _ _),
      problem.satisfies_of_isModel hmodel⟩

/-- A closed typing gives a successful compilation with a well-founded quotient.
No rigid declarations occur, so the compiler can use any carrier of rigid atoms. -/
theorem Typing.exists_acyclic_compilation [HasFresh Var] {t : Term Var} {A : Ty Base}
    (typed : Typing [] t A) (B : Type w) :
    ∃ problem : TypeProblem B (InferencePort [] t), compileTypingProblem [] t = some problem ∧
      WellFounded problem.quotient.Child := by
  have ht : Typing (schematicContext ([] : Context Var (Ty B)) Base) t
      (A.liftTypes fun a => .base (.inr a)) :=
    typed.liftTypes (fun a => .base (.inr a : B ⊕ Base))
  obtain ⟨problem, _, hc, _, model⟩ :=
    (typing_iff_compiled_graph_model List.nodupKeys_nil).mp ht
  exact ⟨problem, hc, RankedTermGraph.wellFounded_child model.closure_clashFree_acyclic.2⟩

/-- Every quotient class of the compiled graph of a closed program contains a source
occurrence or a binder. Thus the solver cannot spend rounds on a deeper unreported type. -/
theorem compiled_closed_class_covered {t : Term Var}
    {problem : TypeProblem Base (InferencePort [] t)}
    (hc : compileTypingProblem [] t = some problem)
    (v : problem.Classes) :
    ∃ slot : TypeSlot t, Quotient.mk _ (TypeProblem.Vertex.port (Sum.inl slot)) = v := by
  induction v using Quotient.ind with
  | _ x =>
    obtain ⟨port, he⟩ := problem.exists_port_in_class (declarations_of_compile_closed hc) x
    cases port with
    | inl slot => exact ⟨slot, (Quotient.sound he).symm⟩
    | inr f => exact False.elim (by simpa [Context.dom] using f.property)

/-- First-order term depth is exactly arrow depth in the STLC signature. -/
theorem termDepth_typeTermEquiv (t : Ty (Base ⊕ X)) :
    RankedTermGraph.termDepth (typeTermEquiv t) = t.arrowDepth := by
  induction t with
  | base a =>
    cases a with
    | inl b => simp [typeTermEquiv_atom, RankedTermGraph.termDepth, Ty.arrowDepth]
    | inr x => rfl
  | arrow a b ha hb =>
    rw [typeTermEquiv_arrow]
    simp only [RankedTermGraph.termDepth, Ty.arrowDepth, Finset.univ_fin2, Finset.sup_insert,
      Finset.sup_singleton]
    change max (RankedTermGraph.termDepth (typeTermEquiv a) + 1)
      (RankedTermGraph.termDepth (typeTermEquiv b) + 1) = 1 + max a.arrowDepth b.arrowDepth
    rw [ha, hb]
    omega

section Generic

variable {Base : Type v} {V : Type u} {Port : Type w} {X : Type z}
  (G : RankedTermGraph (typeLanguage Base) V) (requests : List (V × V)) (port : Port → V)

/-- The type read back at each port of the least quotient. -/
@[expose] noncomputable def portTypes
    (h : WellFounded (G.quotientGraph (G.closure requests)).Child) :
    Port → Ty (Base ⊕ Quotient (G.closure requests)) :=
  fun p => typeTermEquiv.symm
    ((G.quotientGraph (G.closure requests)).readback h (Quotient.mk _ (port p)))

variable {G requests}

/-- Every model is one substitution instance of the port types, at all ports at once. -/
theorem portTypes_factor (h : WellFounded (G.quotientGraph (G.closure requests)).Child)
    {value : V → (typeLanguage Base).Term X} (model : G.IsModel requests value) :
    ∃ σ : Quotient (G.closure requests) → Ty (Base ⊕ X), ∀ p,
      typeTermEquiv ((portTypes G requests port h p).liftTypes
        (Sum.elim (fun a => .base (.inl a)) σ)) = value (port p) := by
  obtain ⟨σ, factors⟩ := model.factors_quotient h
  refine ⟨fun x => typeTermEquiv.symm (σ x), fun p => ?_⟩
  rw [← typeTermEquiv_subst]
  simp only [portTypes, Equiv.apply_symm_apply]
  exact factors (port p)

/-- Height of a port's class is the arrow depth of its type. -/
theorem height_eq_arrowDepth_portTypes
    (h : WellFounded (G.quotientGraph (G.closure requests)).Child) (p : Port) :
    (G.quotientGraph (G.closure requests)).height h (Quotient.mk _ (port p)) =
      (portTypes G requests port h p).arrowDepth := by
  rw [← termDepth_typeTermEquiv, portTypes, Equiv.apply_symm_apply, RankedTermGraph.height]

/-- If every constructor class contains a port, the maximum height is the maximum arrow
depth over the ports. -/
theorem height_sup_eq_portTypes [Fintype Port] [Fintype (Quotient (G.closure requests))]
    (h : WellFounded (G.quotientGraph (G.closure requests)).Child)
    (covered : ∀ q {arity} {symbol : (typeLanguage Base).Functions arity} {children},
      (G.quotientGraph (G.closure requests)).node q = .app symbol children →
        ∃ p, Quotient.mk _ (port p) = q) :
    Finset.univ.sup ((G.quotientGraph (G.closure requests)).height h) =
      Finset.univ.sup (fun p => (portTypes G requests port h p).arrowDepth) := by
  apply le_antisymm <;> apply Finset.sup_le
  · intro q _
    cases hn : (G.quotientGraph (G.closure requests)).node q with
    | var =>
      rw [RankedTermGraph.height_var hn]
      exact Nat.zero_le _
    | app symbol children =>
      obtain ⟨p, rfl⟩ := covered q hn
      rw [height_eq_arrowDepth_portTypes]
      exact Finset.le_sup (f := fun p => (portTypes G requests port h p).arrowDepth)
        (Finset.mem_univ p)
  · intro p _
    rw [← height_eq_arrowDepth_portTypes]
    exact Finset.le_sup (f := (G.quotientGraph (G.closure requests)).height h) (Finset.mem_univ _)

end Generic

namespace TypeProblem

variable {Port : Type u} (problem : TypeProblem Base Port)

/-- The type at each source port, read back from the shared quotient. Residual
metavariables are identified by their quotient classes. -/
noncomputable def principalTypes
    (h : WellFounded problem.quotient.Child) :
    Port → Ty (Base ⊕ problem.Classes) :=
  portTypes problem.graph problem.requests TypeProblem.Vertex.port h

/-- Reading back a clash-free, acyclic type quotient solves the compiled equations. -/
theorem principalTypes_satisfies
    (hc : problem.graph.ClashFree (problem.graph.closure problem.requests))
    (h : WellFounded problem.quotient.Child) :
    problem.Satisfies (problem.principalTypes h) :=
  problem.satisfies_of_isModel (RankedTermGraph.isModel_quotient_readback hc h)

/-- Every solution factors through the principal quotient by one metavariable substitution,
simultaneously at every node, binder, and context port. -/
theorem principalTypes_factor {τ : Port → Ty (Base ⊕ X)} (hτ : problem.Satisfies τ)
    (h : WellFounded problem.quotient.Child) :
    ∃ σ : problem.Classes → Ty (Base ⊕ X), ∀ port,
      (problem.principalTypes h port).liftTypes (Sum.elim (fun a => .base (.inl a)) σ) =
        τ port := by
  obtain ⟨valuation, hmodel, hport⟩ := problem.exists_isModel_of_satisfies hτ
  obtain ⟨σ, hσ⟩ := portTypes_factor (port := TypeProblem.Vertex.port) h hmodel
  exact ⟨σ, fun p => typeTermEquiv.injective ((hσ p).trans (hport p))⟩

end TypeProblem

/-- The principal types of a successfully solved compilation give a CSLib typing. -/
theorem typing_of_compiled_principalTypes {Γ : Context Var (Ty Base)}
    {t : Term Var} {problem : TypeProblem Base (InferencePort Γ t)}
    (wf : HasWellFormed.wf Γ) (hc : compileTypingProblem Γ t = some problem)
    (hclash : problem.graph.ClashFree (problem.graph.closure problem.requests))
    (h : WellFounded problem.quotient.Child) :
    Typing (schematicContext Γ problem.Classes) t (problem.principalTypes h (.inl .result)) := by
  have valid := ((compiled_satisfies_iff hc _).mp (problem.principalTypes_satisfies hclash h)).2
  simpa only [TypeAssignment.ofSlots_root, Function.comp_apply] using valid.typing (schematic_wf wf)

/-- The height of a port's quotient class is the arrow depth of its principal type. -/
theorem TypeProblem.height_eq_arrowDepth_principalTypes {Port : Type u}
    (problem : TypeProblem Base Port)
    (h : WellFounded problem.quotient.Child)
    (port : Port) :
    problem.quotient.height h (Quotient.mk _ (.port port)) =
      (problem.principalTypes h port).arrowDepth := by
  exact height_eq_arrowDepth_portTypes TypeProblem.Vertex.port h port

/-- On closed input the maximum solver height is exactly the maximum arrow depth
over the reported principal node and binder types. -/
theorem compiled_closed_height_sup_eq {t : Term Var}
    {problem : TypeProblem Base (InferencePort [] t)}
    (hc : compileTypingProblem [] t = some problem)
    (h : WellFounded problem.quotient.Child)
    [Fintype problem.Classes] [Fintype (TypeSlot t)] :
    Finset.univ.sup (problem.quotient.height h) =
      Finset.univ.sup (fun slot : TypeSlot t =>
        (problem.principalTypes h (.inl slot)).arrowDepth) := by
  exact height_sup_eq_portTypes (fun slot : TypeSlot t => TypeProblem.Vertex.port (.inl slot))
    h (by
      intro c arity symbol children hn
      exact compiled_closed_class_covered hc c)

-- The domain atom is rigid, even when graph models can contain metavariables.
private example (b : Bool) :
    let Γ : Context ℕ (Ty Bool) := [⟨0, .arrow (.base false) (.base false)⟩, ⟨1, .base b⟩]
    let t : Term ℕ := .app (.fvar 0) (.fvar 1)
    (∃ (p : TypeProblem Bool (InferencePort Γ t)) (value : p.Vertex → (typeLanguage Bool).Term X),
      compileTypingProblem Γ t = some p ∧ p.graph.IsModel p.requests value) ↔ b = false := by
  intro Γ t
  let a : Ty (Bool ⊕ X) := .base (.inl false)
  constructor
  · rintro ⟨p, value, hc, model⟩
    have valid := ((compiled_satisfies_iff hc _).mp (p.satisfies_of_isModel model)).2
    simp only [t, TypeAssignment.ofSlots, TypeAssignment.Satisfies, TypeAssignment.root] at valid
    obtain ⟨arrow, fn, arg⟩ := valid
    change some (Ty.arrow a a) = _ at fn
    change some (.base (.inl b) : Ty (Bool ⊕ X)) = _ at arg
    rw [← Option.some.inj fn, ← Option.some.inj arg] at arrow
    exact (Sum.inl.inj (Ty.base.inj (Ty.arrow.inj arrow).1)).symm
  · rintro rfl
    have wf : HasWellFormed.wf Γ := by
      change ([0, 1] : List ℕ).Nodup
      decide
    let ann : TypeAssignment (Bool ⊕ X) t := .app a (.fvar (.arrow a a)) (.fvar a)
    have valid : ann.Satisfies (schematicContext Γ X) [] := ⟨rfl, rfl, rfl⟩
    obtain ⟨p, _, hc, hs, _⟩ := valid.exists_compiled_solution wf
    obtain ⟨value, model, _⟩ := p.exists_isModel_of_satisfies hs
    exact ⟨p, value, hc, model⟩

end Cslib.LambdaCalculus.LocallyNameless.Stlc
