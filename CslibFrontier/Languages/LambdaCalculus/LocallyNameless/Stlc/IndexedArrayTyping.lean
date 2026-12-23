/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ArrayCompiler
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.RankedTermGraph

/-!
# Indexed graphs for closed STLC type constraints

This is the closed, declaration-free case of the construction in `TypeProblem.graph`.
Here each vertex and request slot has a fixed numerical address for the PRAM.

The first two vertices per source row are its result type and potential binder type.
The final block has one helper vertex per source row. Every row contributes two
request slots. The first attaches its helper to the left side of its equation.
The second carries an equality alias or a reflexive request.

## Main results

* `IndexedTypeGraph.numeric_iff_model` identifies numerical solutions with
  restrictions of graph models to the type ports.
* `IndexedTypeGraph.graph_binary` and `IndexedTypeGraph.graph_clashFree` give
  the arity and compatibility properties used by the binary solver.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open FirstOrder TermRewriting

universe v w

namespace IndexedTypeGraph

variable {n : ℕ} {Base : Type v} {Meta : Type w}

/-- The numerical type ports followed by one helper vertex per source row. -/
@[expose] def vertexEquiv (n : ℕ) : Fin (2 * n) ⊕ Fin n ≃ Fin (3 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- An existing type port keeps its numerical address. -/
@[expose] def port (p : Fin (2 * n)) : Fin (3 * n) :=
  vertexEquiv n (.inl p)

/-- An equation helper occupies the block after all type ports. -/
@[expose] def helper (i : Fin n) : Fin (3 * n) :=
  vertexEquiv n (.inr i)

@[simp] theorem port_val (p : Fin (2 * n)) : (port p).val = p.val := by
  simp [port, vertexEquiv]

@[simp] theorem helper_val (i : Fin n) : (helper i).val = 2 * n + i.val := by
  simp [helper, vertexEquiv]

/-- Read the two request slots of each row in order. -/
@[expose] def requestEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

@[simp] theorem requestEquiv_val (i : Fin n) (slot : Fin 2) :
    (requestEquiv n (i, slot)).val = i.val * 2 + slot.val := by
  change slot.val + 2 * i.val = _
  omega

/-- The descriptor of a finite numeric vertex. Source ports are variables.
An equality helper is a variable and an arrow helper is a binary constructor. -/
@[expose] def graph (Base : Type v) (rows : Fin n → ScopedRow n) :
    RankedTermGraph (typeLanguage Base) (Fin (3 * n)) where
  node vertex :=
    match (vertexEquiv n).symm vertex with
    | .inl _ => .var
    | .inr i =>
      match (rows i).constraint i with
      | .same _ _ => .var
      | .arrow _ a b => .app .arrow (Fin.cases (port a) (fun _ => port b))

@[simp] theorem node_port (rows : Fin n → ScopedRow n) (p : Fin (2 * n)) :
    (graph Base rows).node (port p) = .var := by
  simp [graph, port]

/-- The descriptor on an equation helper is the descriptor prescribed by its row. -/
theorem node_helper (rows : Fin n → ScopedRow n) (i : Fin n) :
    (graph Base rows).node (helper i) =
      match (rows i).constraint i with
      | .same _ _ => .var
      | .arrow _ a b => .app .arrow (Fin.cases (port a) (fun _ => port b)) := by
  simp [graph, helper]

/-- First attach the helper to its equation's left side. Use the second slot
for the alias of an equality, or a reflexive request for an arrow. -/
@[expose] def request (rows : Fin n → ScopedRow n) (i : Fin n) :
    Fin 2 → Fin (3 * n) × Fin (3 * n) :=
  match (rows i).constraint i with
  | .same a b => Fin.cases (helper i, port a) (fun _ => (port a, port b))
  | .arrow a _ _ => Fin.cases (helper i, port a) (fun _ => (helper i, helper i))

/-- The indexed request at a numerical slot, shared by both endpoint columns. -/
@[expose] def requestAt (rows : Fin n → ScopedRow n) (k : Fin (2 * n)) :
    Fin (3 * n) × Fin (3 * n) :=
  let address := (requestEquiv n).symm k
  request rows address.1 address.2

/-- The row-major list of request slots. Its length is `2 * n`. -/
@[expose] def requests (rows : Fin n → ScopedRow n) : List (Fin (3 * n) × Fin (3 * n)) :=
  List.ofFn (requestAt rows)

/-- Membership in the request list is occurrence in one of the two slots of a row. -/
theorem mem_requests_iff (rows : Fin n → ScopedRow n) (p : Fin (3 * n) × Fin (3 * n)) :
    p ∈ requests rows ↔ ∃ i slot, request rows i slot = p := by
  rw [requests, List.mem_ofFn]
  constructor
  · rintro ⟨address, he⟩
    exact ⟨_, _, he⟩
  · rintro ⟨i, slot, he⟩
    exact ⟨requestEquiv n (i, slot), by simpa only [requestAt, Equiv.symm_apply_apply] using he⟩

private def extendTypes (rows : Fin n → ScopedRow n) (τ : Fin (2 * n) → Ty (Base ⊕ Meta)) :
    Fin (3 * n) → Ty (Base ⊕ Meta) :=
  fun vertex =>
    match (vertexEquiv n).symm vertex with
    | .inl p => τ p
    | .inr i =>
      match (rows i).constraint i with
      | .same lhs _ | .arrow lhs _ _ => τ lhs

private theorem extendTypes_port (rows : Fin n → ScopedRow n)
    (τ : Fin (2 * n) → Ty (Base ⊕ Meta)) (p : Fin (2 * n)) :
    extendTypes rows τ (port p) = τ p := by
  simp [extendTypes, port]

/-- Each graph vertex is flexible or has the unique binary arrow descriptor. -/
theorem graph_binary (Base : Type v) (rows : Fin n → ScopedRow n) (i : Fin (3 * n)) :
    (graph Base rows).node i = .var ∨
      ∃ args, (graph Base rows).node i = .app TypeSymbol.arrow args := by
  obtain ⟨p | j, rfl⟩ := (vertexEquiv n).surjective i
  · exact .inl (node_port rows p)
  · change (graph Base rows).node (helper j) = .var ∨
      ∃ args, (graph Base rows).node (helper j) = .app TypeSymbol.arrow args
    rw [node_helper]
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩

/-- A graph from this compiler has no conflicting ranked heads in any partition. -/
theorem graph_clashFree (Base : Type v) (rows : Fin n → ScopedRow n)
    (s : Setoid (Fin (3 * n))) : (graph Base rows).ClashFree s := by
  exact (graph Base rows).clashFree_of_single_symbol TypeSymbol.arrow (graph_binary Base rows) s

private theorem extendTypes_helper (rows : Fin n → ScopedRow n)
    (τ : Fin (2 * n) → Ty (Base ⊕ Meta)) (i : Fin n) :
    extendTypes rows τ (helper i) =
      match (rows i).constraint i with
      | .same lhs _ | .arrow lhs _ _ => τ lhs := by
  simp [extendTypes, helper]

/-- Solutions to the numeric equations extend to models of the indexed graph.
The value at each original port is preserved. -/
private theorem model_of_numeric (rows : Fin n → ScopedRow n)
    (τ : Fin (2 * n) → Ty (Base ⊕ Meta))
    (hτ : ∀ i, ((rows i).constraint i).Holds τ) :
    ∃ value : Fin (3 * n) → (typeLanguage Base).Term Meta,
      (graph Base rows).IsModel (requests rows) value ∧
      ∀ p, value (port p) = typeTermEquiv (τ p) := by
  refine ⟨typeTermEquiv ∘ extendTypes rows τ, ⟨?_, ?_⟩, ?_⟩
  · intro v arity symbol children hv
    obtain ⟨p | i, rfl⟩ := (vertexEquiv n).surjective v
    · have hn : (graph Base rows).node (port p) = .var := node_port ..
      change (graph Base rows).node (port p) = .app symbol children at hv
      rw [hn] at hv
      cases hv
    · change (graph Base rows).node (helper i) = .app symbol children at hv
      cases hc : (rows i).constraint i with
      | same a b =>
        rw [node_helper, hc] at hv
        cases hv
      | arrow a b c =>
        rw [node_helper, hc] at hv
        cases hv
        have he := hτ i
        rw [hc, TypeConstraint.Holds] at he
        change typeTermEquiv (extendTypes rows τ (helper i)) = _
        rw [extendTypes_helper, hc]
        change typeTermEquiv (τ a) = _
        rw [he, typeTermEquiv_arrow]
        congr 1
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;>
          simp only [Function.comp_apply, Fin.cases_zero, Fin.cases_succ, extendTypes_port]
  · intro l r hm
    obtain ⟨i, slot, he⟩ := (mem_requests_iff rows (l, r)).mp hm
    have eq : extendTypes rows τ (request rows i slot).1 =
        extendTypes rows τ (request rows i slot).2 := by
      cases hc : (rows i).constraint i with
      | same a b =>
        have ht := hτ i
        rw [hc, TypeConstraint.Holds] at ht
        induction slot using Fin.cases <;>
          simp [request, hc, extendTypes_port, extendTypes_helper, ht]
      | arrow a b c =>
        induction slot using Fin.cases <;> simp [request, hc, extendTypes_port, extendTypes_helper]
    exact congrArg typeTermEquiv (by simpa only [he] using eq)
  · intro p
    exact congrArg typeTermEquiv (extendTypes_port rows τ p)

/-- Restrict an indexed graph model to its source type ports. -/
theorem numeric_of_model (rows : Fin n → ScopedRow n)
    {value : Fin (3 * n) → (typeLanguage Base).Term Meta}
    (h : (graph Base rows).IsModel (requests rows) value) :
    ∀ i, ((rows i).constraint i).Holds (fun p => typeTermEquiv.symm (value (port p))) := by
  intro i
  cases hc : (rows i).constraint i with
  | same a b =>
    have hm : (port a, port b) ∈ requests rows := by
      refine (mem_requests_iff rows _).mpr ⟨i, (0 : Fin 1).succ, ?_⟩
      rw [request, hc]
      rfl
    exact congrArg typeTermEquiv.symm (h.request hm)
  | arrow a b c =>
    have hm : (helper i, port a) ∈ requests rows :=
      (mem_requests_iff rows _).mpr ⟨i, 0, by simp [request, hc]⟩
    have ha : (graph Base rows).node (helper i) = .app .arrow
        (Fin.cases (port b) (fun _ => port c)) := by
      rw [node_helper, hc]
    apply typeTermEquiv.injective
    simp only [Equiv.apply_symm_apply, typeTermEquiv_arrow]
    rw [← h.request hm, h.app ha]
    congr 1
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

/-- The numerical equations have exactly the valuations induced by indexed
graph models on the type-port block. -/
theorem numeric_iff_model (rows : Fin n → ScopedRow n)
    (τ : Fin (2 * n) → Ty (Base ⊕ Meta)) :
    (∀ i, ((rows i).constraint i).Holds τ) ↔
      ∃ value : Fin (3 * n) → (typeLanguage Base).Term Meta,
        (graph Base rows).IsModel (requests rows) value ∧
        ∀ p, value (port p) = typeTermEquiv (τ p) := by
  refine ⟨model_of_numeric rows τ, ?_⟩
  rintro ⟨value, model, hp⟩
  have e : (fun p => typeTermEquiv.symm (value (port p))) = τ := by
    funext p
    rw [hp, Equiv.symm_apply_apply]
  simpa only [e] using numeric_of_model rows model

end IndexedTypeGraph

end Cslib.LambdaCalculus.LocallyNameless.Stlc
