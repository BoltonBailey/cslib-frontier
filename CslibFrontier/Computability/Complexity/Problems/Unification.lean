/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.TermRewriting.InfiniteTerm
public import CslibFrontier.Foundations.TermRewriting.Unification
public import Mathlib.ModelTheory.Encoding

/-!
# Unifiability of finite first-order terms

An equation is solvable if one substitution makes its two sides equal.
[DworkKanellakisMitchell1984], §2.2, distinguishes finite substitutions from
those whose images can be infinite. In either case the inputs are finite and
only variables occurring in the equation need to move.

## Main definitions

* `UnificationInstance` is a pair of terms over any first-order language.
* `Unifiable` requires finite images. `UnrestrictedUnifiable` also allows infinite images.
* `Cslib.Complexity.Unification.termCode` and `Cslib.Complexity.Unification.encTerm` encode
  a term in prefix order using a supplied numbering of variables and function symbols.
* `Cslib.Complexity.encUnificationInstance` encodes an equation as two binary prefix traversals.

## Main results

* `Cslib.Complexity.mem_unifiable_of_isUnifier` accepts a unifier over another variable type.
* `unifiable_subset_unrestrictedUnifiable` transfers finite solutions.
* `cyclic_mem_unrestrictedUnifiable_diff_unifiable` separates the two notions on
  `x = f(x, …, x)` for any symbol of positive arity. Hence the inclusion is strict
  when such a symbol and a variable exist (`unifiable_ssubset_unrestrictedUnifiable`).
* `mem_unifiable_iff_finite_support` and `mem_unrestrictedUnifiable_iff_finite_support`
  recover the paper's finite support convention.
* `Cslib.Complexity.mem_unifiable_iff_unify` relates membership to the library unifier.
-/

public section

open Cslib.TermRewriting FirstOrder Turing.MultiTapeTM

namespace Cslib.Complexity

/-- A finite first-order equation over a language `L`, with variables in `α`. -/
structure UnificationInstance (L : FirstOrder.Language) (α : Type*) where
  /-- Left side of the equation. -/
  lhs : L.Term α
  /-- Right side of the equation. -/
  rhs : L.Term α

/-- Equations whose two sides become equal under a substitution by finite terms. -/
@[expose] def Unifiable (L : FirstOrder.Language) (α : Type*) : Set (UnificationInstance L α) :=
  {p | ∃ σ : α → L.Term α, IsUnifier σ p.lhs p.rhs}

/-- Equations solved by a single substitution into possibly infinite trees. -/
@[expose] def UnrestrictedUnifiable (L : FirstOrder.Language) (α : Type*) :
    Set (UnificationInstance L α) :=
  {p | ∃ σ : α → InfiniteTerm L α, IsUnrestrictedUnifier σ p.lhs p.rhs}

section

open scoped InfiniteTerm

variable {L : FirstOrder.Language} {α : Type*}

/-- A unifier may use a different variable type in its images. A most general unifier
witnesses solvability over the original variables. -/
theorem mem_unifiable_of_isUnifier {β : Type*} {s t : L.Term α}
    {σ : α → L.Term β} (h : IsUnifier σ s t) :
    ⟨s, t⟩ ∈ Unifiable L α := by
  obtain ⟨μ, hm, _⟩ := exists_isMGU_of_isUnifier h
  exact ⟨μ, hm.1⟩

/-- A finite solution still solves the equation when infinite images are allowed. -/
theorem unifiable_subset_unrestrictedUnifiable : Unifiable L α ⊆ UnrestrictedUnifiable L α := by
  rintro p ⟨σ, h⟩
  refine ⟨fun x => (σ x).realize (M := InfiniteTerm L α) InfiniteTerm.var, ?_⟩
  rw [IsUnrestrictedUnifier, ← Language.Term.realize_subst, ← Language.Term.realize_subst]
  exact congrArg (Language.Term.realize InfiniteTerm.var) h

-- Both kinds of evaluation depend only on the variables in the input terms.
-- Reset the assignment everywhere else to the corresponding variable leaf.
private theorem finite_support_iff [DecidableEq α] {β : Type*} (p : UnificationInstance L α)
    (leaf : α → β) (eval : L.Term α → (α → β) → β)
    (agree : ∀ (t : L.Term α) {σ τ}, (∀ x ∈ t.varFinset, σ x = τ x) → eval t σ = eval t τ) :
    (∃ σ, eval p.lhs σ = eval p.rhs σ) ↔
      ∃ σ, eval p.lhs σ = eval p.rhs σ ∧ Set.Finite {x | σ x ≠ leaf x} := by
  constructor
  · rintro ⟨σ, hσ⟩
    let vars := p.lhs.varFinset ∪ p.rhs.varFinset
    let τ x := if x ∈ vars then σ x else leaf x
    have keep (t : L.Term α) (h : t.varFinset ⊆ vars) : eval t τ = eval t σ :=
      agree t fun _ hx => ite_eq_left (h hx)
    refine ⟨τ, ?_, vars.finite_toSet.subset ?_⟩
    · rwa [keep _ Finset.subset_union_left, keep _ Finset.subset_union_right]
    · intro x hx
      by_contra h
      exact hx (ite_eq_right h)
  · rintro ⟨σ, hσ, _⟩
    exact ⟨σ, hσ⟩

/-- Solvability is unchanged if a substitution must fix all but finitely many variables. -/
theorem mem_unifiable_iff_finite_support (p : UnificationInstance L α) :
    p ∈ Unifiable L α ↔ ∃ σ : α → L.Term α, IsUnifier σ p.lhs p.rhs ∧
      Set.Finite {x | σ x ≠ Language.Term.var x} := by
  classical
  refine finite_support_iff p Language.Term.var (fun t σ => t.subst σ) ?_
  exact fun t _ _ h => subst_eq_of_eq_on_termVars fun x hx =>
    h x ((mem_termVars_iff_mem_varFinset t x).mp hx)

/-- Infinite images are compatible with the finite support convention of
[DworkKanellakisMitchell1984], §2.2. Only variables in the two inputs need to move. -/
theorem mem_unrestrictedUnifiable_iff_finite_support (p : UnificationInstance L α) :
    p ∈ UnrestrictedUnifiable L α ↔
      ∃ σ : α → InfiniteTerm L α, IsUnrestrictedUnifier σ p.lhs p.rhs ∧
        Set.Finite {x | σ x ≠ InfiniteTerm.var x} := by
  classical
  refine finite_support_iff p InfiniteTerm.var (fun t σ => t.realize σ) ?_
  intro t σ τ h
  have eq := Language.Term.realize_restrictVar (t := t) (f := Subtype.val)
    (v := σ) σ (fun _ => rfl)
  exact eq.symm.trans (Language.Term.realize_restrictVar τ fun a => h a a.prop)

/-- The tree labelled `f` at every node solves the cyclic equation `x = f(x, …, x)`.
No finite term solves it, since applying `f` increases the size. -/
theorem cyclic_mem_unrestrictedUnifiable_diff_unifiable {n : ℕ} (f : L.Functions (n + 1))
    (x : α) : (⟨.var x, .func f fun _ => .var x⟩ : UnificationInstance L α) ∈
      UnrestrictedUnifiable L α \ Unifiable L α := by
  let step : Unit → (InfiniteTerm.shape L α) Unit :=
    fun _ => .mk (.inr ⟨n + 1, f⟩) (fun _ => ())
  refine ⟨⟨fun _ => PFunctor.M.corec step (), PFunctor.M.corec_def step ()⟩, ?_⟩
  rintro ⟨σ, eq⟩
  have grows := termSize_lt_termSize_subst_of_mem_termVars_of_not_isVar
    (σ := σ) (t := .func f fun _ => .var x) (x := x) (by simp [termVars]) rfl
  exact grows.ne (congrArg termSize eq)

/-- With a variable and a symbol of positive arity, the inclusion is strict. -/
theorem unifiable_ssubset_unrestrictedUnifiable [Nonempty α] {n : ℕ}
    (f : L.Functions (n + 1)) : Unifiable L α ⊂ UnrestrictedUnifiable L α := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact (Set.ssubset_iff_of_subset unifiable_subset_unrestrictedUnifiable).mpr
    ⟨_, cyclic_mem_unrestrictedUnifiable_diff_unifiable f x⟩

variable [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]

/-- The unification algorithm succeeds exactly on the solvable equations. -/
theorem mem_unifiable_iff_unify (p : UnificationInstance L α) :
    p ∈ Unifiable L α ↔ (unify p.lhs p.rhs).isSome := by
  simp [Unifiable, Option.isSome_iff_ne_none, unify_eq_none_iff]

instance (p : UnificationInstance L α) : Decidable (p ∈ Unifiable L α) :=
  decidable_of_iff _ (mem_unifiable_iff_unify p).symm

end

namespace Unification

variable {L : FirstOrder.Language} {α : Type*}

/-- Number the variables and function symbols in a term's prefix traversal. -/
@[expose] def termCode (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ) (t : L.Term α) : List ℕ :=
  t.listEncode.map code

/-- Prefix traversal with each symbol number framed in little-endian binary. -/
@[expose] def encTerm (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ) : L.Term α ↪ List Bool :=
  ⟨fun t => encList encNat (termCode code t), fun _ _ h =>
    Language.Term.listEncode_injective (code.injective.list_map
      ((encList encNat).injective h))⟩

end Unification

/-- Binary prefix encoding of an equation. Frame the left term and append the right. -/
enc_structure encUnificationInstance (L : FirstOrder.Language.{0, _}) (α : Type)
    (code : α ⊕ (Σ n, L.Functions n) ↪ ℕ) : UnificationInstance L α where
  lhs : (Unification.encTerm code), rhs : (Unification.encTerm code)

end Cslib.Complexity
