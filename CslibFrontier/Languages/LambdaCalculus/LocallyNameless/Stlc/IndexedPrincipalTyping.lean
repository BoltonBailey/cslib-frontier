/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.IndexedArrayTyping
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.PrincipalDepth

/-!
# Principal types and depth for the indexed STLC graph

For a closed layout whose preorder visits every row exactly once, readback
from the acyclic quotient gives a joint principal type assignment. The
maximum quotient height equals the principal depth of the source term.
Coverage matters because rows outside the term can constrain its ports.

## Main results

* `principalTypes_solves` and `principalTypes_factor` give one solution at all
  type ports and one substitution for each other solution.
* `ResolvedLayout.indexedGraph_height_sup_eq` identifies the maximum quotient
  height with `principalDepth`, including all occurrence and binder slots.
* `typing_of_indexed_principalTypes` and `indexed_principalTypes_factor_typing`
  give the principal typing and its factorization property at the result port.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open FirstOrder TermRewriting Untyped

universe u v w

namespace IndexedTypeGraph

variable {n : ℕ} {Base : Type v} {Meta : Type w}

/-- The classes of the least downward quotient on indexed vertices. -/
abbrev Classes (Base : Type v) (rows : Fin n → ScopedRow n) :=
  Quotient ((graph Base rows).closure (requests rows))

/-- The indexed graph quotiented by the least downward equivalence. -/
noncomputable abbrev quotient (Base : Type v) (rows : Fin n → ScopedRow n) :=
  (graph Base rows).quotientGraph ((graph Base rows).closure (requests rows))

/-- The principal type at each numerical port, with quotient classes as metavariables. -/
@[expose] noncomputable def principalTypes (Base : Type v) (rows : Fin n → ScopedRow n)
    (h : WellFounded (quotient Base rows).Child) :
    Fin (2 * n) → Ty (Base ⊕ Classes Base rows) :=
  portTypes (graph Base rows) (requests rows) port h

/-- Readback of a clash-free acyclic quotient satisfies all numerical constraints. -/
theorem principalTypes_solves (rows : Fin n → ScopedRow n)
    (h : WellFounded (quotient Base rows).Child) :
    ∀ i, ((rows i).constraint i).Holds (principalTypes Base rows h) :=
  numeric_of_model rows (RankedTermGraph.isModel_quotient_readback (graph_clashFree Base rows _) h)

/-- Every valuation of the numerical equations is a substitution instance of the
principal assignment, with the same substitution at all type ports. -/
theorem principalTypes_factor (rows : Fin n → ScopedRow n)
    (h : WellFounded (quotient Base rows).Child) {τ : Fin (2 * n) → Ty (Base ⊕ Meta)}
    (solves : ∀ i, ((rows i).constraint i).Holds τ) :
    ∃ σ : Classes Base rows → Ty (Base ⊕ Meta), ∀ p,
      (principalTypes Base rows h p).liftTypes (Sum.elim (fun a => .base (.inl a)) σ) = τ p := by
  obtain ⟨value, model, portValue⟩ := (numeric_iff_model rows τ).mp solves
  obtain ⟨σ, factors⟩ := portTypes_factor (port := port) h model
  exact ⟨σ, fun p => typeTermEquiv.injective ((factors p).trans (portValue p))⟩

end IndexedTypeGraph

namespace ResolvedLayout

open IndexedTypeGraph

variable {Var : Type u} {Base : Type v} {Meta : Type w} {n : ℕ}
  {rows : Fin n → ScopedRow n} {row : Fin n} {t : Term Var}

/-- The result of each row traversed by a resolved layout is a reported source port. -/
private theorem result_port_of_mem_preorder {scope : List (Fin n)}
    (layout : ResolvedLayout rows scope row t) {i : Fin n} (hi : i ∈ layout.preorder) :
    ∃ slot, layout.ports slot = ScopedRow.resultPort i := by
  induction layout with
  | bound =>
    rw [preorder, List.mem_singleton] at hi
    subst i
    exact ⟨.result, rfl⟩
  | abs atRow body ih =>
    rw [preorder, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨.result, rfl⟩
    · obtain ⟨slot, hs⟩ := ih hi
      exact ⟨.body slot, hs⟩
  | app atRow fn arg ihFn ihArg =>
    rw [preorder, List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · exact ⟨.result, rfl⟩
    · obtain ⟨slot, hs⟩ := ihFn hi
      exact ⟨.function slot, hs⟩
    · obtain ⟨slot, hs⟩ := ihArg hi
      exact ⟨.argument slot, hs⟩

/-- Every constructor in the closed quotient has a source occurrence in its class.
The first request connects its arrow helper to the reported output type of the equation. -/
private theorem indexedGraph_app_covered (layout : ResolvedLayout rows [] row t)
    (covers : List.finRange n ⊆ layout.preorder)
    {q : Classes Base rows} {arity : ℕ} {symbol : (typeLanguage Base).Functions arity}
    {children : Fin arity → Classes Base rows}
    (node : (quotient Base rows).node q = .app symbol children) :
    ∃ slot, Quotient.mk _ (port (layout.ports slot)) = q := by
  obtain ⟨vertex, args, hGraph, hq, _⟩ := RankedTermGraph.app_of_quotientGraph_app node
  obtain ⟨p | i, rfl⟩ := (vertexEquiv n).surjective vertex
  · change (graph Base rows).node (port p) = .app symbol args at hGraph
    rw [node_port] at hGraph
    cases hGraph
  · change (graph Base rows).node (helper i) = .app symbol args at hGraph
    obtain ⟨lhsRow, hRequest⟩ :
        ∃ j, (helper i, port (ScopedRow.resultPort j)) ∈ requests rows := by
      cases he : rows i with
      | bound owner =>
        rw [node_helper, he, ScopedRow.constraint] at hGraph
        cases hGraph
      | abs body =>
        exact ⟨i, (mem_requests_iff rows _).mpr ⟨i, 0, by rw [request, he]; rfl⟩⟩
      | app fn arg =>
        exact ⟨fn, (mem_requests_iff rows _).mpr ⟨i, 0, by rw [request, he]; rfl⟩⟩
    obtain ⟨slot, hslot⟩ := layout.result_port_of_mem_preorder
      (covers (List.mem_finRange lhsRow))
    refine ⟨slot, ?_⟩
    rw [hslot, ← hq]
    exact (Quotient.sound (RankedTermGraph.closure_request hRequest)).symm

/-- A simultaneous typing of all occurrences and binders factors through the indexed
principal types by a single substitution fixing the rigid atoms. -/
theorem indexed_principalTypes_factor_assignment [DecidableEq Var]
    (layout : ResolvedLayout rows [] row t)
    (covers : layout.preorder.Perm (List.finRange n))
    (h : WellFounded (quotient Base rows).Child) {a : TypeAssignment (Base ⊕ Meta) t}
    (valid : a.Satisfies [] []) :
    ∃ σ : Classes Base rows → Ty (Base ⊕ Meta), ∀ s,
      (principalTypes Base rows h (layout.ports s)).liftTypes
        (Sum.elim (fun b => .base (.inl b)) σ) = a.atSlot s := by
  obtain ⟨_, atSlot, solved⟩ := layout.numericSolution_of_assignment covers a valid
  obtain ⟨σ, factor⟩ := principalTypes_factor rows h solved
  exact ⟨σ, fun s => (factor _).trans (atSlot s)⟩

/-- In a fully covered closed layout with acyclic quotient, the maximum arrow
depth over the original occurrence and binder ports is the term's principal depth. -/
theorem indexed_principalDepth_eq (layout : ResolvedLayout rows [] row t)
    (covers : layout.preorder.Perm (List.finRange n))
    (h : WellFounded (quotient Base rows).Child) [Fintype (TypeSlot t)] :
    principalDepth t = ↑(Finset.univ.sup fun slot : TypeSlot t =>
      (principalTypes Base rows h (layout.ports slot)).arrowDepth) := by
  classical
  have valid := (layout.satisfies_ofSlots_iff_constraints covers.symm.subset _).mpr
    (principalTypes_solves rows h)
  rw [principalDepth_eq_of_factor (Base := Base ⊕ Unit) valid]
  · simp only [TypeAssignment.atSlot_ofSlots, Function.comp_apply]
  intro a ha
  obtain ⟨σ, factor⟩ := layout.indexed_principalTypes_factor_assignment covers h ha
  refine ⟨Sum.elim (fun b => .base (.inl b)) σ, ?_⟩
  simpa only [TypeAssignment.atSlot_ofSlots, Function.comp_apply] using factor

/-- The height of the indexed quotient is an invariant of the source term. -/
theorem indexedGraph_height_sup_eq (layout : ResolvedLayout rows [] row t)
    (covers : layout.preorder.Perm (List.finRange n))
    (h : WellFounded (quotient Base rows).Child) [Fintype (Classes Base rows)] :
    ↑(Finset.univ.sup ((quotient Base rows).height h)) = principalDepth t := by
  let : Fintype (TypeSlot t) := Fintype.ofFinite _
  rw [layout.indexed_principalDepth_eq covers h]
  congr 1
  exact height_sup_eq_portTypes (port ∘ layout.ports) h
    (by
      intro q arity symbol children hn
      exact layout.indexedGraph_app_covered covers.symm.subset hn)

/-- Acyclicity gives a CSLib typing at the result port of any closed traversal.
Rows outside the traversal may specialize this type further. -/
theorem typing_of_indexed_principalTypes (layout : ResolvedLayout rows [] row t)
    (h : WellFounded (quotient Base rows).Child) :
    Typing [] t (principalTypes Base rows h (ScopedRow.resultPort row)) :=
  layout.typing_of_numericSolution (fun i _ => principalTypes_solves rows h i)

variable [HasFresh Var]

/-- Every CSLib typing of the closed term is an instance of the indexed principal result type. -/
theorem indexed_principalTypes_factor_typing (layout : ResolvedLayout rows [] row t)
    (covers : layout.preorder.Perm (List.finRange n))
    (h : WellFounded (quotient Base rows).Child) {A : Ty (Base ⊕ Meta)}
    (typing : Typing [] t A) :
    ∃ σ : Classes Base rows → Ty (Base ⊕ Meta),
      (principalTypes Base rows h (ScopedRow.resultPort row)).liftTypes
        (Sum.elim (fun a => .base (.inl a)) σ) = A := by
  obtain ⟨τ, hroot, hτ⟩ := (layout.typing_iff_numericSolution covers A).mp typing
  obtain ⟨σ, hσ⟩ := principalTypes_factor rows h hτ
  exact ⟨σ, (hσ (ScopedRow.resultPort row)).trans hroot⟩

end ResolvedLayout

end Cslib.LambdaCalculus.LocallyNameless.Stlc
