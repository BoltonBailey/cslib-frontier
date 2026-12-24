/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph

/-!
# Fixing variable classes to distinct constants

Given a list of equality requests, some input vertices must additionally
take prescribed, pairwise distinct constant values. Call those vertices pins.
If no input constructor is nullary, a pin must still be a variable in
the quotient. Otherwise it could already have the required constant.

## Main results

* `exists_isModel_pinned_iff` characterizes solvability for finite graphs.
* `DistinctLeaves.principal` proves sufficiency for a clash-free acyclic quotient
  and factors all models fixing the pins through one readback.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph

open FirstOrder FirstOrder.Language

variable {L : Language} {V I X : Type*} {G : RankedTermGraph L V}
  {requests : List (V × V)} {pin : I → V}

/-- The pins occupy distinct variable classes in the least quotient. -/
@[expose] def DistinctLeaves (G : RankedTermGraph L V) (requests : List (V × V))
    (pin : I → V) : Prop :=
  Function.Injective (Quotient.mk (G.closure requests) ∘ pin) ∧
    ∀ i, (G.quotientGraph (G.closure requests)).node (Quotient.mk _ (pin i)) = .var

/-- If constructors have positive arity, a model taking distinct constant
values at the pins forces their classes to be distinct leaves. -/
theorem IsModel.distinctLeaves {value : V → L.Term X} (model : G.IsModel requests value)
    (positive : ∀ v {n} {f : L.Functions n} {xs}, G.node v = .app f xs → n ≠ 0)
    (names : I ↪ L.Constants) (fixed : ∀ i, value (pin i) = (names i).term) :
    G.DistinctLeaves requests pin := by
  obtain ⟨_, quotient, atClass⟩ := model.exists_quotientModel (G.closure requests)
    (fun {_ _} he => model.closure_spec.2 he)
  have atPin (i) := (atClass (pin i)).trans (fixed i)
  constructor
  · intro i j eq
    have hi := atPin i
    rw [Function.comp_apply, Function.comp_apply] at eq
    rw [eq, atPin j] at hi
    exact names.injective (constants_term_inj.mp hi.symm)
  · intro i
    cases he : (G.quotientGraph (G.closure requests)).node (Quotient.mk _ (pin i)) with
    | var => rfl
    | app f xs =>
      obtain ⟨v, _, hv, _, _⟩ := app_of_quotientGraph_app he
      have hi := atPin i
      rw [quotient.app he, Constants.term] at hi
      exact (positive v hv (Term.func.inj hi).1).elim

/-- Override a default name exactly at the pinned classes. The construction
works both for first-order terms and for the leaf names of a target language. -/
theorem DistinctLeaves.exists_naming (ok : G.DistinctLeaves requests pin)
    (fixed : I → X) (other : Quotient (G.closure requests) → X) :
    ∃ name : Quotient (G.closure requests) → X,
      (∀ i, name (Quotient.mk _ (pin i)) = fixed i) ∧
      ∀ c, name c = other c ∨ ∃ i, Quotient.mk _ (pin i) = c := by
  let pinned := Quotient.mk (G.closure requests) ∘ pin
  refine ⟨Function.extend pinned fixed other, ok.1.extend_apply _ _, fun c => ?_⟩
  by_cases found : ∃ i, pinned i = c
  · exact .inr found
  · exact .inl (Function.extend_apply' _ _ _ found)

/-- Name the pinned classes by constants and all remaining classes by
distinct vertex addresses. Readback then gives one model from which all
models fixing the pins are obtained by substitution. -/
theorem DistinctLeaves.principal (ok : G.DistinctLeaves requests pin)
    (free : G.ClashFree (G.closure requests))
    (h : WellFounded (G.quotientGraph (G.closure requests)).Child)
    (names : I → L.Constants) (addr : Quotient (G.closure requests) ↪ V)
    (name : Quotient (G.closure requests) → L.Term V)
    (fixed : ∀ i, name (Quotient.mk _ (pin i)) = (names i).term)
    (rest : ∀ c, name c = .var (addr c) ∨
      ∃ i, Quotient.mk _ (pin i) = c) (Y : Type*) :
    let val := fun v => ((G.quotientGraph (G.closure requests)).readback h
      (Quotient.mk _ v)).subst name
    G.IsModel requests val ∧ (∀ i, val (pin i) = (names i).term) ∧
      ∀ value : V → L.Term Y, G.IsModel requests value →
        (∀ i, value (pin i) = (names i).term) →
          ∃ σ : V → L.Term Y, ∀ v, (val v).subst σ = value v := by
  let model := isModel_quotient_readback free h
  intro val
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro v n f xs hv
    have eq := model.app hv
    simp only [Function.comp_apply] at eq
    unfold val
    rw [eq]
    rfl
  · intro a b eq
    exact congrArg (fun t => t.subst name) (model.request eq)
  · intro i
    unfold val
    rw [readback_var (ok.2 i), Term.subst, fixed]
  · intro value other atPin
    obtain ⟨τ, factor⟩ := other.factors_quotient h
    let σ := Function.extend addr τ value
    have sub : substComp σ name = τ := by
      funext c
      rw [substComp_apply]
      rcases rest c with eq | ⟨i, rfl⟩
      · rw [eq, Term.subst]
        exact addr.injective.extend_apply _ _ c
      · have hi := factor (pin i)
        rw [readback_var (ok.2 i), Term.subst, atPin] at hi
        rw [fixed, subst_constants_term, hi]
    refine ⟨σ, fun v => ?_⟩
    unfold val
    rw [subst_subst, sub, factor]

/-- With distinct prescribed constants and no nullary input constructors,
a finite graph has a model fixing the pins exactly when the quotient is
clash-free and acyclic and the pins occupy distinct variable classes.
An input vertex suffices to name each remaining unknown. -/
theorem exists_isModel_pinned_iff [Finite V] (G : RankedTermGraph L V)
    (requests : List (V × V)) (pin : I → V) (names : I ↪ L.Constants)
    (positive : ∀ v {n} {f : L.Functions n} {xs}, G.node v = .app f xs → n ≠ 0) :
    (∃ value : V → L.Term V, G.IsModel requests value ∧
      ∀ i, value (pin i) = (names i).term) ↔
      G.ClashFree (G.closure requests) ∧
        Relation.Acyclic (G.quotientGraph (G.closure requests)).Child ∧
        G.DistinctLeaves requests pin := by
  constructor
  · rintro ⟨_, model, fixed⟩
    obtain ⟨free, acyclic⟩ := model.closure_clashFree_acyclic
    exact ⟨free, acyclic, model.distinctLeaves positive names fixed⟩
  · rintro ⟨free, acyclic, good⟩
    let addr : Quotient (G.closure requests) ↪ V := ⟨Quotient.out, Quotient.out_injective⟩
    obtain ⟨name, fixed, rest⟩ := good.exists_naming (fun i => (names i).term) (Term.var ∘ addr)
    obtain ⟨model, atPin, _⟩ :=
      good.principal free (wellFounded_child acyclic) names addr name fixed rest V
    exact ⟨_, model, atPin⟩

end Cslib.TermRewriting.RankedTermGraph
