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

/-!
# Ranked graphs for principal STLC typing

The signature uses a nullary symbol per atom and a binary arrow symbol.
The closed syntax compiler contributes a port per slot and one helper per equation.
Every helper is equated to a source port, so no class escapes the reported depth.
The same signature and generic port readback also serve indexed input.

## Main results

* `Typing.exists_acyclic_compilation` gives a well-founded quotient from a closed typing.
* `TypeProblem.principalTypes_factor` factors every solution through the principal
  readback at all source ports by one simultaneous substitution.
* `TypeProblem.height_sup_eq` equates solver height with the maximum principal arrow depth.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open FirstOrder
open TermRewriting
open Untyped

universe u v w z

/-- The atoms and binary arrow of the first-order STLC signature. -/
inductive TypeSymbol (Base : Type v) : ℕ → Type v
  /-- A fixed atom. -/
  | atom (a : Base) : TypeSymbol Base 0
  /-- The ordered domain and codomain of a function type. -/
  | arrow : TypeSymbol Base 2

/-- The first-order signature of atoms and arrows. -/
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

/-- Types with atoms on the left and unknowns on the right of a sum
are terms of the first-order type signature. -/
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

/-- Substituting for unknowns commutes with reading types into graph terms. -/
theorem typeTermEquiv_subst (σ : X → Ty (Base ⊕ Y)) (t : Ty (Base ⊕ X)) :
    (typeTermEquiv t).subst (fun x => typeTermEquiv (σ x)) =
      typeTermEquiv (t.subst σ) := by
  unfold Ty.subst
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

/-- A system of equations on type ports. -/
abbrev TypeProblem (Port : Type u) := List (TypeConstraint Port)

namespace TypeProblem

variable {Port : Type u} (problem : TypeProblem Port) (Base : Type v)

/-- One vertex per source port and one helper per equation. -/
inductive Vertex
  /-- The type port of a source occurrence or binder. -/
  | port (p : Port)
  /-- A helper for the right side of an equation. -/
  | equation (i : Fin problem.length)

instance [Finite Port] : Finite problem.Vertex := by
  let vertex : Port ⊕ Fin problem.length → problem.Vertex
    | .inl p => .port p
    | .inr i => .equation i
  apply Finite.of_surjective vertex
  rintro (_ | i)
  · exact ⟨.inl _, rfl⟩
  · exact ⟨.inr i, rfl⟩

/-- The descriptor graph for the type equations. Source ports have variable descriptors.
Equation helpers describe an arrow or stand for a variable alias. -/
def graph (Base : Type v) : RankedTermGraph (typeLanguage Base) problem.Vertex where
  node
    | .port _ => .var
    | .equation i =>
      match problem[i.val] with
      | .same _ _ => .var
      | .arrow _ a b => .app .arrow (Fin.cases (.port a) (fun _ => .port b))

/-- All constructors in an equation graph are arrows. -/
private theorem clashFree (r : Setoid problem.Vertex) : (problem.graph Base).ClashFree r := by
  apply (problem.graph Base).clashFree_of_single_symbol TypeSymbol.arrow
  intro v
  cases v with
  | port => exact .inl rfl
  | equation i =>
    simp only [TypeProblem.graph]
    cases problem[i.val] with
    | same => exact .inl rfl
    | arrow => exact .inr ⟨_, rfl⟩

private def equationRequests (i : Fin problem.length) :
    List (problem.Vertex × problem.Vertex) :=
  match problem[i.val] with
  | .same a b => [(.equation i, .port a), (.port a, .port b)]
  | .arrow a _ _ => [(.equation i, .port a)]

/-- Attach each equation helper to its left side and enforce aliases. -/
def requests : List (problem.Vertex × problem.Vertex) :=
  (List.ofFn problem.equationRequests).flatten

/-- Classes of the least downward quotient. -/
abbrev Classes (Base : Type v) := Quotient ((problem.graph Base).closure problem.requests)

/-- Identify the classes forced by the equations. -/
noncomputable abbrev quotient (Base : Type v) :
    RankedTermGraph (typeLanguage Base) (problem.Classes Base) :=
  (problem.graph Base).quotientGraph ((problem.graph Base).closure problem.requests)

private theorem mem_requests (u v : problem.Vertex) :
    (u, v) ∈ problem.requests ↔ ∃ i, (u, v) ∈ problem.equationRequests i := by
  simp [requests, List.mem_flatten, List.mem_ofFn]

private theorem exists_port_in_class (vertex : problem.Vertex) :
    ∃ port, (problem.graph Base).closure problem.requests vertex (.port port) := by
  cases vertex with
  | port p => exact ⟨p, .refl _⟩
  | equation i =>
    cases h : problem[i.val] with
    | same a _ | arrow a _ _ =>
      exact ⟨a, .request ((problem.mem_requests ..).2 ⟨i, by simp [equationRequests, h]⟩)⟩

variable {Base}

private def valueAt (τ : Port → Ty (Base ⊕ X)) : problem.Vertex → Ty (Base ⊕ X)
  | .port p => τ p
  | .equation i =>
    match problem[i.val] with
    | .same a _ | .arrow a _ _ => τ a

/-- Each solution of the type equations has a ranked-graph model with the same
value at every source port. -/
theorem exists_isModel_of_satisfies {τ : Port → Ty (Base ⊕ X)}
    (h : ∀ e ∈ problem, e.Holds τ) :
    ∃ value : problem.Vertex → (typeLanguage Base).Term X,
      (problem.graph Base).IsModel problem.requests value ∧
      ∀ port, value (.port port) = typeTermEquiv (τ port) := by
  refine ⟨typeTermEquiv ∘ problem.valueAt τ, ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro vertex n symbol children he
    cases vertex with
    | port p => cases he
    | equation i =>
      cases hi : problem[i.val] with
      | same a b => simp [graph, hi] at he
      | arrow a b c =>
        simp only [graph, hi] at he
        cases he
        have hs := h _ (List.getElem_mem (l := problem) i.isLt)
        rw [hi, TypeConstraint.Holds] at hs
        simp only [Function.comp_apply, valueAt, hi, hs, typeTermEquiv_arrow]
        congr 1
        exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  · intro a b he
    obtain ⟨i, hm⟩ := (problem.mem_requests a b).mp he
    cases hi : problem[i.val] with
    | same x y =>
      simp only [equationRequests, hi, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm
      · cases hm
        simp [valueAt, hi]
      · cases hm
        have hs := h _ (List.getElem_mem (l := problem) i.isLt)
        rw [hi, TypeConstraint.Holds] at hs
        exact congrArg typeTermEquiv hs
    | arrow x y z =>
      simp only [equationRequests, hi, List.mem_singleton] at hm
      cases hm
      simp [valueAt, hi]

private theorem satisfies_of_isModel {value : problem.Vertex → (typeLanguage Base).Term X}
    (h : (problem.graph Base).IsModel problem.requests value) :
    ∀ e ∈ problem, e.Holds (fun p => typeTermEquiv.symm (value (.port p))) := by
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  change TypeConstraint.Holds _ problem[i.val]
  cases hi : problem[i.val] with
  | same a b =>
    rw [TypeConstraint.Holds]
    have he := h.request ((problem.mem_requests (.port a) (.port b)).2
      ⟨i, by simp [equationRequests, hi]⟩)
    exact congrArg typeTermEquiv.symm he
  | arrow a b c =>
    rw [TypeConstraint.Holds]
    have he := h.request ((problem.mem_requests (.equation i) (.port a)).2
      ⟨i, by simp [equationRequests, hi]⟩)
    have hn : (problem.graph Base).node (.equation i) = .app .arrow
        (Fin.cases (.port b) (fun _ => .port c)) := by simp [graph, hi]
    rw [h.app hn] at he
    apply typeTermEquiv.injective
    simp only [Equiv.apply_symm_apply, typeTermEquiv_arrow]
    refine he.symm.trans (congrArg
      (Language.Term.func (L := typeLanguage Base) (α := X) TypeSymbol.arrow) ?_)
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

end TypeProblem

variable {Var : Type u} [DecidableEq Var]

/-- Generate the equations at the slots of a closed term. -/
abbrev closedConstraints (t : Term Var) : Option (TypeProblem (TypeSlot t)) :=
  compileTypeConstraints (fun _ => none) [] t id

/-- The closed equations check exactly the node and binder assignment. -/
theorem solves_closed_iff {t : Term Var} (τ : TypeSlot t → Ty Base) :
    SolvesTypeConstraints τ (closedConstraints t) ↔
      (TypeAssignment.ofSlots t τ).Satisfies [] [] :=
  solvesTypeConstraints_iff_satisfies τ (Γ := []) (free := fun _ => none) (fun _ => rfl) t [] id

omit [DecidableEq Var] in
/-- A closed typing gives a successful compilation with a well-founded quotient
over any choice of base types. -/
theorem Typing.exists_acyclic_compilation [HasFresh Var] {t : Term Var} {A : Ty Base}
    (typed : Typing [] t A) (B : Type w) :
    ∃ problem : TypeProblem (TypeSlot t), closedConstraints t = some problem ∧
      WellFounded (problem.quotient B).Child := by
  classical
  obtain ⟨a, _, valid⟩ := (typing_iff_exists_assignment List.nodupKeys_nil).mp typed
  have solved := (solves_closed_iff a.atSlot).mpr (by rwa [TypeAssignment.ofSlots_atSlot])
  obtain ⟨problem, hc, ok⟩ := solved.liftTypes (fun b => .base (.inr b : B ⊕ Base))
  obtain ⟨_, model, _⟩ := TypeProblem.exists_isModel_of_satisfies problem ok
  exact ⟨problem, hc, RankedTermGraph.wellFounded_child model.closure_clashFree_acyclic.2⟩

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
      typeTermEquiv ((portTypes G requests port h p).subst σ) = value (port p) := by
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

variable {Port : Type u} (problem : TypeProblem Port) {Base : Type v}

/-- The type at each source port, read back from the shared quotient. Unknowns
are identified by their quotient classes. -/
noncomputable def principalTypes
    (h : WellFounded (problem.quotient Base).Child) :
    Port → Ty (Base ⊕ problem.Classes Base) :=
  portTypes (problem.graph Base) problem.requests TypeProblem.Vertex.port h

/-- Acyclicity suffices to read a solution from the quotient. -/
theorem principalTypes_satisfies (h : WellFounded (problem.quotient Base).Child) :
    ∀ e ∈ problem, e.Holds (problem.principalTypes h) :=
  problem.satisfies_of_isModel (RankedTermGraph.isModel_quotient_readback
    (problem.clashFree Base _) h)

/-- Every solution factors through the readback simultaneously at every port. -/
theorem principalTypes_factor {τ : Port → Ty (Base ⊕ X)} (hτ : ∀ e ∈ problem, e.Holds τ)
    (h : WellFounded (problem.quotient Base).Child) :
    ∃ σ : problem.Classes Base → Ty (Base ⊕ X), ∀ port,
      (problem.principalTypes h port).subst σ =
        τ port := by
  obtain ⟨valuation, hmodel, hport⟩ := problem.exists_isModel_of_satisfies hτ
  obtain ⟨σ, hσ⟩ := portTypes_factor (port := TypeProblem.Vertex.port) h hmodel
  exact ⟨σ, fun p => typeTermEquiv.injective ((hσ p).trans (hport p))⟩

/-- The maximum solver height equals the maximum reported arrow depth. -/
theorem height_sup_eq [Fintype Port] (h : WellFounded (problem.quotient Base).Child)
    [Fintype (problem.Classes Base)] :
    Finset.univ.sup ((problem.quotient Base).height h) =
      Finset.univ.sup (fun p => (problem.principalTypes h p).arrowDepth) := by
  apply height_sup_eq_portTypes TypeProblem.Vertex.port
  intro c arity symbol children _
  induction c using Quotient.ind with
  | _ x =>
    obtain ⟨p, eq⟩ := problem.exists_port_in_class Base x
    exact ⟨p, (Quotient.sound eq).symm⟩

end TypeProblem

end Cslib.LambdaCalculus.LocallyNameless.Stlc
