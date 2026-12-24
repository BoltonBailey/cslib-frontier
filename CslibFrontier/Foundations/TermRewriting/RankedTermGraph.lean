/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.Unification
public import Cslib.Foundations.Relation.Defs
import CslibFrontier.Foundations.Relation.Acyclic
import CslibFrontier.Foundations.TermRewriting.TermGraph

/-!
# Ranked term graphs and finite models

A vertex is a variable or a constructor with one ordered child per argument.
Variable identity is vertex identity. The graph itself may have sharing or cycles.
The vertex type and ranked alphabet are parameters, so the same representation
can describe both input graphs and graphs on quotient classes.

A finite model assigns a first-order term to every vertex. It respects constructor
applications at vertices and the equations in the request list. A well-founded graph
has a readback to first-order syntax, and its finite models are exactly the substitutions
satisfying the corresponding list of syntactic equations.

The least downward equivalence contains the requested equalities and decomposes
equal constructor vertices into pairwise equal children. On a finite graph, a
finite solution exists exactly when this equivalence is clash-free and the
quotient is acyclic. Its readback factors every model at all vertices at once.

Our graph formulation is motivated by [DworkKanellakisMitchell1984], §2.2,
Proposition 1, p. 39. There the input is a pair of vertices in a labelled DAG
and the witness is a homogeneous correspondence equivalence, acyclic in the
finite case. Here we construct the least downward equivalence for a list of
equations and require a solution at every vertex of a possibly cyclic graph.

## Main results

* `RankedTermGraph.exists_isModel_iff`: the graph-model and syntactic unifier formulations agree.
* `RankedTermGraph.exists_isModel_iff_clashFree_acyclic`: the finite solvability criterion.
* `RankedTermGraph.IsModel.factors_quotient`: joint factoring through the quotient's readback.
-/

public section

namespace Cslib.TermRewriting

open FirstOrder FirstOrder.Language
open Cslib.ForMathlib.Relation (acyclic_of_rank)
open Cslib.ForMathlib.Relation.Acyclic (exists_rank)

universe u v w z

/-- One vertex of a ranked term graph, including the ordered children of a constructor. -/
inductive RankedTermGraph.Node (L : Language.{u, v}) (V : Type w) where
  | var
  | app {arity : ℕ} (symbol : L.Functions arity) (children : Fin arity → V)

/-- The number of ordered child slots in a descriptor. -/
@[expose] def RankedTermGraph.Node.arity {L : Language.{u, v}} {V : Type w} :
    RankedTermGraph.Node L V → ℕ
  | .var => 0
  | .app (arity := n) _ _ => n

/-- A ranked graph with vertices in `V`. Each occurrence of a variable uses the same vertex. -/
structure RankedTermGraph (L : Language.{u, v}) (V : Type w) where
  /-- The descriptor at a vertex. -/
  node : V → RankedTermGraph.Node L V

namespace RankedTermGraph

variable {L : Language.{u, v}} {V : Type w} {X : Type z}

/-- The total number of ordered child slots in a finite input graph. -/
@[expose] def childSlots [Fintype V] (G : RankedTermGraph L V) : ℕ :=
  ∑ vertex, (G.node vertex).arity

/-- Edges oriented from a child to its parent, for well-founded recursion. -/
@[expose] def Child (G : RankedTermGraph L V) (child parent : V) : Prop :=
  ∃ (arity : ℕ) (symbol : L.Functions arity) (children : Fin arity → V),
    G.node parent = .app symbol children ∧ ∃ i, children i = child

/-- Interpret the constructors and satisfy the requested equations. The same equations
make sense for finite terms and for possibly infinite trees. -/
structure Realizes (G : RankedTermGraph L V) (requests : List (V × V))
    (apply : ∀ {n}, L.Functions n → (Fin n → X) → X) (value : V → X) : Prop where
  /-- At a constructor vertex, the value is the symbol applied to the child values. -/
  app {parent arity symbol children} :
    G.node parent = Node.app (arity := arity) symbol children →
      value parent = apply symbol (value ∘ children)
  /-- The two endpoints of each request have the same value. -/
  request {left right} : (left, right) ∈ requests → value left = value right

/-- A finite model interprets constructors by first-order term formation. -/
abbrev IsModel (G : RankedTermGraph L V) (requests : List (V × V)) (value : V → L.Term X) :=
  G.Realizes requests Term.func value

/-- A finite acyclic term graph admits recursion along its child edges. -/
theorem wellFounded_child [Finite V] {G : RankedTermGraph L V} (h : Relation.Acyclic G.Child) :
    WellFounded G.Child := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨rank, _, hRank⟩ := exists_rank h Finset.univ (by simp)
  exact (measure rank).wf.mono hRank

/-- Unfold a well-founded graph into terms, using each variable vertex as a variable name. -/
noncomputable def readback (G : RankedTermGraph L V) (h : WellFounded G.Child) : V → L.Term V :=
  h.fix fun parent recur =>
    match hn : G.node parent with
    | .var => .var parent
    | .app symbol children =>
      .func symbol fun i => recur (children i) ⟨_, symbol, children, hn, i, rfl⟩

@[simp] theorem readback_var {G : RankedTermGraph L V} {h : WellFounded G.Child} {vertex : V}
    (hn : G.node vertex = .var) : G.readback h vertex = .var vertex := by
  unfold readback
  rw [WellFounded.fix_eq]
  split
  · rfl
  · rename_i arity symbol children he
    rw [hn] at he
    cases he

theorem readback_app {G : RankedTermGraph L V} {h : WellFounded G.Child}
    {vertex : V} {arity : ℕ} {symbol : L.Functions arity} {children : Fin arity → V}
    (hn : G.node vertex = .app symbol children) :
    G.readback h vertex = .func symbol (G.readback h ∘ children) := by
  unfold readback
  rw [WellFounded.fix_eq]
  split
  · rename_i he
    rw [hn] at he
    cases he
  · rename_i arity' symbol' children' he
    rw [hn] at he
    cases he
    rfl

/-- Maximum number of constructor edges on a branch of a first-order term.
Variables and nullary constructor terms both have depth zero. -/
@[expose] def termDepth : L.Term X → ℕ
  | .var _ => 0
  | .func _ children => Finset.univ.sup fun i => termDepth (children i) + 1

/-- Height of a vertex in a well-founded term graph. -/
@[expose] noncomputable def height (G : RankedTermGraph L V) (h : WellFounded G.Child)
    (v : V) : ℕ :=
  termDepth (G.readback h v)

@[simp] theorem height_var {G : RankedTermGraph L V} {h : WellFounded G.Child} {vertex : V}
    (hn : G.node vertex = .var) : G.height h vertex = 0 := by
  rw [height, readback_var hn]
  rfl

theorem height_app {G : RankedTermGraph L V} {h : WellFounded G.Child}
    {vertex : V} {arity : ℕ} {symbol : L.Functions arity} {children : Fin arity → V}
    (hn : G.node vertex = .app symbol children) :
    G.height h vertex = Finset.univ.sup fun i => G.height h (children i) + 1 := by
  rw [height, readback_app hn]
  rfl

/-- The maximum branch length drops strictly at every child edge. -/
theorem height_lt_of_child {G : RankedTermGraph L V} (h : WellFounded G.Child)
    {child parent : V} (he : G.Child child parent) :
    G.height h child < G.height h parent := by
  obtain ⟨arity, symbol, children, hn, i, rfl⟩ := he
  rw [height_app hn]
  exact Nat.lt_of_succ_le (Finset.le_sup (f := fun i => G.height h (children i) + 1)
    (Finset.mem_univ i))

/-- Substituting a model's values for the variable vertices recovers its value at every vertex. -/
theorem IsModel.readback_subst {G : RankedTermGraph L V} {requests : List (V × V)}
    {value : V → L.Term X} (model : G.IsModel requests value) (h : WellFounded G.Child)
    (vertex : V) : (G.readback h vertex).subst value = value vertex := by
  induction vertex using h.induction with
  | h vertex ih =>
    cases hn : G.node vertex with
    | var => simp [readback_var hn, Term.subst]
    | app symbol children =>
      rw [readback_app hn, model.app hn]
      simp only [Term.subst]
      congr 1
      funext i
      exact ih (children i) ⟨_, symbol, children, hn, i, rfl⟩

/-- The syntactic equations obtained by reading back the endpoints of the requests. -/
@[expose] noncomputable def readbackRequests (G : RankedTermGraph L V) (h : WellFounded G.Child)
    (requests : List (V × V)) : List (L.Term V × L.Term V) :=
  requests.map fun (left, right) => (G.readback h left, G.readback h right)

/-- Substituting into the readback yields a graph model exactly when it solves the
corresponding list of syntactic equations. -/
theorem isModel_readback_iff {G : RankedTermGraph L V} (h : WellFounded G.Child)
    (requests : List (V × V)) (σ : V → L.Term X) :
    G.IsModel requests (fun vertex => (G.readback h vertex).subst σ) ↔
      IsUnifierList σ (G.readbackRequests h requests) := by
  constructor
  · intro model _ hp
    obtain ⟨⟨left, right⟩, hmem, rfl⟩ := List.mem_map.mp hp
    exact model.request hmem
  · intro unifies
    constructor
    · intro vertex arity symbol children hn
      rw [readback_app hn]
      rfl
    · intro left right hmem
      exact unifies _ (List.mem_map_of_mem hmem)

/-- On a well-founded graph, finite model existence agrees with syntactic unifiability. -/
theorem exists_isModel_iff {G : RankedTermGraph L V} (h : WellFounded G.Child)
    (requests : List (V × V)) :
    (∃ value : V → L.Term X, G.IsModel requests value) ↔
      ∃ σ : V → L.Term X, IsUnifierList σ (G.readbackRequests h requests) := by
  constructor
  · rintro ⟨value, model⟩
    exact ⟨value, (isModel_readback_iff h requests value).mp (by
      simpa only [model.readback_subst h] using model)⟩
  · rintro ⟨σ, unifies⟩
    exact ⟨_, (isModel_readback_iff h requests σ).mpr unifies⟩

/-- A quotient is clash-free if constructor vertices in each class have the same
ranked symbol. Variables in the class impose no restriction. -/
@[expose] def ClashFree (G : RankedTermGraph L V) (s : Setoid V) : Prop :=
  ∀ ⦃left right arity arity'⦄ ⦃f : L.Functions arity⦄ ⦃g : L.Functions arity'⦄
    ⦃xs ys⦄, G.node left = .app f xs → G.node right = .app g ys → s left right →
      (⟨arity, f⟩ : Σ n, L.Functions n) = ⟨arity', g⟩

/-- Graphs with a single ranked constructor have homogeneous classes in every partition. -/
theorem clashFree_of_single_symbol (G : RankedTermGraph L V) {arity : ℕ}
    (symbol : L.Functions arity)
    (nodes : ∀ i, G.node i = .var ∨ ∃ args, G.node i = .app symbol args)
    (partition : Setoid V) : G.ClashFree partition := by
  intro i j ar ar' f g xs ys hi hj _
  rcases nodes i with hv | ⟨args, ha⟩
  · rw [hi] at hv
    cases hv
  · rcases nodes j with hv | ⟨args', ha'⟩
    · rw [hj] at hv
      cases hv
    · cases hi.symm.trans ha
      cases hj.symm.trans ha'
      rfl

/-- A downward-closed equivalence identifies corresponding children of equivalent
vertices carrying the same constructor. -/
@[expose] def ChildClosed (G : RankedTermGraph L V) (s : Setoid V) : Prop :=
  ∀ ⦃left right arity⦄ ⦃f : L.Functions arity⦄ ⦃xs ys⦄,
    G.node left = .app f xs → G.node right = .app f ys → s left right →
      ∀ i, s (xs i) (ys i)

/-- The relation generated by requests, equivalence, and corresponding children. -/
inductive Identifies (G : RankedTermGraph L V) (requests : List (V × V)) : V → V → Prop
  | request {left right} (h : (left, right) ∈ requests) : Identifies G requests left right
  | refl (vertex) : Identifies G requests vertex vertex
  | symm {left right} (h : Identifies G requests left right) : Identifies G requests right left
  | trans {left middle right} (h₁ : Identifies G requests left middle)
      (h₂ : Identifies G requests middle right) : Identifies G requests left right
  | child {left right arity} {f : L.Functions arity} {xs ys}
      (h₁ : G.node left = .app f xs) (h₂ : G.node right = .app f ys)
      (he : Identifies G requests left right) (i) : Identifies G requests (xs i) (ys i)

/-- The least equivalence containing the requests and closed under corresponding children. -/
@[expose] def closure (G : RankedTermGraph L V) (requests : List (V × V)) : Setoid V where
  r := G.Identifies requests
  iseqv := ⟨Identifies.refl, Identifies.symm, Identifies.trans⟩

theorem closure_request {G : RankedTermGraph L V} {requests : List (V × V)} {left right : V}
    (h : (left, right) ∈ requests) : G.closure requests left right :=
  .request h

theorem closure_childClosed (G : RankedTermGraph L V) (requests : List (V × V)) :
    G.ChildClosed (G.closure requests) :=
  fun {_ _ _ _ _ _} h₁ h₂ he i => .child h₁ h₂ he i

/-- Every closed equivalence containing the requests contains their downward closure. -/
theorem closure_le {G : RankedTermGraph L V} {requests : List (V × V)} {s : Setoid V}
    (hreq : ∀ ⦃a b⦄, (a, b) ∈ requests → s a b) (hchild : G.ChildClosed s) :
    ∀ ⦃a b⦄, G.closure requests a b → s a b := by
  intro a b h
  induction h with
  | request h => exact hreq h
  | refl a => exact s.refl a
  | symm _ ih => exact s.symm ih
  | trans _ _ ih₁ ih₂ => exact s.trans ih₁ ih₂
  | child h₁ h₂ _ i ih => exact hchild h₁ h₂ ih i

/-- If constructor applications determine their ranked symbol and arguments, every
solution identifies the least downward equivalence and rules out a clash in it. -/
theorem Realizes.closure_spec {G : RankedTermGraph L V} {requests : List (V × V)}
    {apply : ∀ {n}, L.Functions n → (Fin n → X) → X} {value : V → X}
    (model : G.Realizes requests apply value)
    (inj : ∀ {n m} {f : L.Functions n} {g : L.Functions m} {xs ys},
      apply f xs = apply g ys → HEq f g ∧ ∃ h : n = m, ∀ i, xs i = ys (i.cast h)) :
    G.ClashFree (G.closure requests) ∧ G.closure requests ≤ Setoid.ker value := by
  have closed : G.ChildClosed (Setoid.ker value) := by
    intro a b _ f xs ys ha hb he i
    obtain ⟨_, h, args⟩ := inj ((model.app ha).symm.trans (he.trans (model.app hb)))
    exact args i
  have sub : G.closure requests ≤ Setoid.ker value :=
    fun _ _ h => closure_le (fun {_ _} he => model.request he) closed h
  refine ⟨?_, sub⟩
  intro a b n m f g xs ys ha hb hab
  have eq : value a = value b := sub hab
  obtain ⟨hf, rfl, _⟩ := inj ((model.app ha).symm.trans (eq.trans (model.app hb)))
  rw [eq_of_heq hf]

/-- Every model identifies the vertices of a closure class and rules out a
constructor clash. No finiteness assumption on the vertex type is needed. -/
theorem IsModel.closure_spec {G : RankedTermGraph L V} {requests : List (V × V)}
    {value : V → L.Term X} (model : G.IsModel requests value) :
    G.ClashFree (G.closure requests) ∧ G.closure requests ≤ Setoid.ker value := by
  apply Realizes.closure_spec model
  intro _ _ _ _ _ _ eq
  obtain ⟨rfl, hf, hargs⟩ := Term.func.inj eq
  exact ⟨hf, rfl, congrFun (eq_of_heq hargs)⟩

private def carriesApp (G : RankedTermGraph L V) (s : Setoid V) (vertex : Quotient s)
    (descriptor : Node L (Quotient s)) : Prop :=
  ∃ (parent : V) (arity : ℕ) (symbol : L.Functions arity) (children : Fin arity → V),
    G.node parent = .app symbol children ∧ Quotient.mk s parent = vertex ∧
      descriptor = .app symbol (Quotient.mk s ∘ children)

open Classical in
/-- Choose a constructor descriptor per quotient class, mapping its children to classes.
A class of variables gets a variable descriptor. For a clash-free, downward-closed
equivalence, every constructor in a class gives the same descriptor. -/
noncomputable def quotientGraph (G : RankedTermGraph L V) (s : Setoid V) :
    RankedTermGraph L (Quotient s) where
  node vertex :=
    if h : ∃ descriptor, G.carriesApp s vertex descriptor then h.choose else .var

private theorem carriesApp_unique {G : RankedTermGraph L V} {s : Setoid V}
    (hclash : G.ClashFree s) (hclosed : G.ChildClosed s)
    {vertex : Quotient s} {d d' : Node L (Quotient s)}
    (hd : G.carriesApp s vertex d) (hd' : G.carriesApp s vertex d') : d = d' := by
  obtain ⟨a, arity, f, xs, ha, hva, rfl⟩ := hd
  obtain ⟨b, arity', g, ys, hb, hvb, rfl⟩ := hd'
  have he : s a b := Quotient.exact (hva.trans hvb.symm)
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj (hclash ha hb he)
  congr 1
  funext i
  exact Quotient.sound (hclosed ha hb he i)

/-- Quotienting a constructor vertex preserves its symbol and quotients each child. -/
theorem quotientGraph_app {G : RankedTermGraph L V} {s : Setoid V}
    (hclash : G.ClashFree s) (hclosed : G.ChildClosed s)
    {parent : V} {arity : ℕ} {symbol : L.Functions arity} {children : Fin arity → V}
    (hn : G.node parent = .app symbol children) :
    (G.quotientGraph s).node (Quotient.mk s parent) =
      .app symbol (Quotient.mk s ∘ children) := by
  have hc : G.carriesApp s (Quotient.mk s parent)
      (.app symbol (Quotient.mk s ∘ children)) :=
    ⟨parent, arity, symbol, children, hn, rfl, rfl⟩
  unfold quotientGraph
  dsimp only
  split
  · rename_i h
    exact carriesApp_unique hclash hclosed h.choose_spec hc
  · rename_i h
    exact (h ⟨_, hc⟩).elim

/-- Every quotient constructor comes from a constructor vertex in its class. -/
theorem app_of_quotientGraph_app {G : RankedTermGraph L V} {s : Setoid V}
    {vertex : Quotient s} {arity : ℕ} {symbol : L.Functions arity}
    {children : Fin arity → Quotient s}
    (hn : (G.quotientGraph s).node vertex = .app symbol children) :
    ∃ (parent : V) (args : Fin arity → V),
      G.node parent = .app symbol args ∧ Quotient.mk s parent = vertex ∧
        Quotient.mk s ∘ args = children := by
  classical
  unfold quotientGraph at hn
  dsimp only at hn
  split at hn
  · rename_i h
    obtain ⟨parent, n, f, args, hp, hq, hd⟩ := h.choose_spec
    cases hd.symm.trans hn
    exact ⟨parent, args, hp, hq, rfl⟩
  · cases hn

/-- In a finite model, the term at each child has smaller size than the term at its parent. -/
theorem IsModel.acyclic_child {G : RankedTermGraph L V} {requests : List (V × V)}
    {value : V → L.Term X} (model : G.IsModel requests value) : Relation.Acyclic G.Child := by
  apply acyclic_of_rank (f := termSize ∘ value)
  rintro child parent ⟨arity, f, children, hp, i, rfl⟩
  simp only [Function.comp_apply]
  rw [model.app hp]
  exact termSize_lt_of_mem_children (by
    simp only [children_func, List.mem_ofFn]
    exact ⟨i, rfl⟩)

/-- A model that is constant on an equivalence descends to the quotient graph. -/
theorem IsModel.exists_quotientModel {G : RankedTermGraph L V} {requests : List (V × V)}
    {value : V → L.Term X} (model : G.IsModel requests value) (s : Setoid V)
    (hs : ∀ ⦃a b⦄, s a b → value a = value b) :
    ∃ val : Quotient s → L.Term X, (G.quotientGraph s).IsModel [] val ∧
      ∀ vertex, val (Quotient.mk s vertex) = value vertex := by
  refine ⟨Quotient.lift value (fun _ _ he => hs he), ⟨?_, by simp⟩, fun _ => rfl⟩
  intro vertex arity symbol children hv
  obtain ⟨parent, args, hnode, rfl, rfl⟩ := app_of_quotientGraph_app hv
  exact model.app hnode

/-- A clash-free, acyclic least downward quotient gives a simultaneous solution by
reading back each class. -/
theorem isModel_quotient_readback {G : RankedTermGraph L V} {requests : List (V × V)}
    (hclash : G.ClashFree (G.closure requests))
    (h : WellFounded (G.quotientGraph (G.closure requests)).Child) :
    G.IsModel requests ((G.quotientGraph (G.closure requests)).readback h ∘
      Quotient.mk (G.closure requests)) := by
  constructor
  · intro parent arity symbol children hp
    simp only [Function.comp_apply]
    rw [readback_app (quotientGraph_app hclash (G.closure_childClosed _) hp)]
    rfl
  · intro a b he
    exact congrArg ((G.quotientGraph (G.closure requests)).readback h)
      (Quotient.sound (closure_request he))

/-- A model over any variable carrier makes the least quotient clash-free and acyclic. -/
theorem IsModel.closure_clashFree_acyclic {G : RankedTermGraph L V} {requests : List (V × V)}
    {value : V → L.Term X} (model : G.IsModel requests value) :
    G.ClashFree (G.closure requests) ∧
      Relation.Acyclic (G.quotientGraph (G.closure requests)).Child := by
  obtain ⟨free, sub⟩ := model.closure_spec
  obtain ⟨_, hquot, _⟩ := model.exists_quotientModel (G.closure requests)
    (fun {_ _} he => sub he)
  exact ⟨free, hquot.acyclic_child⟩

/-- Finite solvability is precisely clash freedom and acyclicity of the least downward quotient.
The input graph may contain cycles. Quotient classes name the variables of the
simultaneous solution. -/
theorem exists_isModel_iff_clashFree_acyclic [Finite V] (G : RankedTermGraph L V)
    (requests : List (V × V)) :
    (∃ value : V → L.Term (Quotient (G.closure requests)), G.IsModel requests value) ↔
      G.ClashFree (G.closure requests) ∧
      Relation.Acyclic (G.quotientGraph (G.closure requests)).Child := by
  constructor
  · rintro ⟨value, model⟩
    exact model.closure_clashFree_acyclic
  · rintro ⟨hclash, hacyclic⟩
    exact ⟨_, isModel_quotient_readback hclash (wellFounded_child hacyclic)⟩

/-- One substitution on quotient variables simultaneously factors every value of a finite
model through the quotient readback. -/
theorem IsModel.factors_quotient {G : RankedTermGraph L V} {requests : List (V × V)}
    {value : V → L.Term X} (model : G.IsModel requests value)
    (h : WellFounded (G.quotientGraph (G.closure requests)).Child) :
    ∃ σ : Quotient (G.closure requests) → L.Term X, ∀ vertex,
      ((G.quotientGraph (G.closure requests)).readback h
        (Quotient.mk (G.closure requests) vertex)).subst σ = value vertex := by
  obtain ⟨σ, hmodel, hval⟩ := model.exists_quotientModel (G.closure requests)
    (fun {_ _} he => model.closure_spec.2 he)
  exact ⟨σ, fun vertex => (hmodel.readback_subst h _).trans (hval vertex)⟩

private def sharingExample : RankedTermGraph (TermGraph.language Bool) (Fin 4) where
  node v :=
    if v = 2 then .app (arity := 2) true (fun _ => 0)
    else if v = 3 then .app (arity := 2) true (fun i => if i = 0 then 0 else 1)
    else .var

-- Equating the parents forces the second child of the shared vertex to equal vertex 1.
private example : sharingExample.closure [(2, 3)] 0 1 := by
  have he : sharingExample.closure [(2, 3)] 2 3 := closure_request (by simp)
  exact sharingExample.closure_childClosed [(2, 3)]
    (xs := fun _ : Fin 2 => 0) (ys := fun i => if i = 0 then 0 else 1) rfl rfl he 1

private def clashExample : RankedTermGraph (TermGraph.language Bool) (Fin 2) where
  node v := .app (arity := 0) (decide (v = 0)) Fin.elim0

private example : ¬clashExample.ClashFree (clashExample.closure [(0, 1)]) := by
  intro h
  have he : clashExample.closure [(0, 1)] 0 1 := closure_request (by simp)
  have hs := h (f := true) (g := false) rfl rfl he
  exact Bool.noConfusion (eq_of_heq (Sigma.mk.inj hs).2)

private def cycleExample : RankedTermGraph (TermGraph.language Bool) (Fin 2) where
  node v := if v = 0 then .var else .app (arity := 1) true (fun _ => 0)

-- Identifying a constructor with its own child makes a finite model impossible.
private example : ¬∃ value : Fin 2 → (TermGraph.language Bool).Term Unit,
    cycleExample.IsModel [(0, 1)] value := by
  rintro ⟨_, model⟩
  obtain ⟨free, acyclic⟩ := model.closure_clashFree_acyclic
  have loop := quotientGraph_app free (cycleExample.closure_childClosed [(0, 1)])
    (parent := 1) (symbol := true) (children := fun _ : Fin 1 => 0) rfl
  have eq : cycleExample.closure [(0, 1)] 0 1 := closure_request (by simp)
  exact acyclic.irrefl _ (.single ⟨1, true, _, loop, 0, Quotient.sound eq⟩)

end RankedTermGraph
end Cslib.TermRewriting
