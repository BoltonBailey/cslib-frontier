/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.Position
import Mathlib.Algebra.BigOperators.Fin

/-!
# First-Order Unification and Most General Unifiers

This module develops syntactic first-order unification for Mathlib's `FirstOrder.Language.Term` via
a computable Martelli–Montanari unification algorithm [Baader1998, Jantzen1997].

## Main definitions

* `Cslib.TermRewriting.IsUnifier`, `Cslib.TermRewriting.IsUnifierList`: syntactic unifiers of a
  pair or list of term equations.
* `Cslib.TermRewriting.IsMGU`: most general unifiers (MGUs) of two terms.
* `Cslib.TermRewriting.singleSubst`: single-variable substitution.
* `Cslib.TermRewriting.unifyList`, `Cslib.TermRewriting.unify`: computable Martelli–Montanari
  unification returning an idempotent MGU when one exists.

## Main results

* `Cslib.TermRewriting.unify_sound`, `Cslib.TermRewriting.unify_mgu_general`,
  `Cslib.TermRewriting.unify_isMGU`, `Cslib.TermRewriting.unify_idempotent`: soundness, universal
  factoring across arbitrary target variable types, MGU property, and idempotence of `unify`.
* `Cslib.TermRewriting.unify_complete`, `Cslib.TermRewriting.unify_eq_none_iff`: completeness and
  decidability of syntactic unifiability.
* `Cslib.TermRewriting.exists_isMGU_of_isUnifier`, `Cslib.TermRewriting.IsMGU.exists_factor`:
  unconditional (classical, `DecidableEq`-free) MGU existence and cross-type factoring.
* `Cslib.TermRewriting.unifyList_func_func_same`, `Cslib.TermRewriting.unifyList_func_func_ne`,
  `Cslib.TermRewriting.unifyList_func_func_arity_ne`, and fixed-arity `Constants.term`,
  `Functions.apply₁`, and `Functions.apply₂` substitution, relabeling, `varFinset`, position, and
  `unifyList` step equations.

## References

* [F. Baader, T. Nipkow, *Term Rewriting and All That*][Baader1998]
* [M. Jantzen, *Basics of Term Rewriting*][Jantzen1997]
-/

public section

namespace Cslib.TermRewriting

open FirstOrder FirstOrder.Language

universe u v w w'

variable {L : FirstOrder.Language.{u, v}} {α : Type w} {β : Type w'}

/-! ### Unifiers and Most General Unifiers -/

/-- A substitution `σ` unifies `s` and `t` if substituting `σ` makes them equal. -/
@[expose] def IsUnifier (σ : α → L.Term β) (s t : L.Term α) : Prop :=
  s.subst σ = t.subst σ

/-- A substitution `σ` unifies a list of equations if it unifies every pair in the list. -/
@[expose] def IsUnifierList (σ : α → L.Term β) (eqs : List (L.Term α × L.Term α)) : Prop :=
  ∀ p ∈ eqs, p.1.subst σ = p.2.subst σ

/-- `μ` is a most general unifier (MGU) of `s` and `t` when `μ` unifies `s` and `t` and every
unifier `σ : α → L.Term α` factors through `μ`. -/
@[expose] def IsMGU (μ : α → L.Term α) (s t : L.Term α) : Prop :=
  IsUnifier μ s t ∧
    ∀ σ : α → L.Term α, IsUnifier σ s t → ∃ τ : α → L.Term α, ∀ x, σ x = (μ x).subst τ

/-- Substitution sending `x` to `t` and fixing all other variables. -/
@[expose] def singleSubst [DecidableEq α] (x : α) (t : L.Term α) : α → L.Term α :=
  Function.update Term.var x t

@[simp] theorem singleSubst_self [DecidableEq α] (x : α) (t : L.Term α) :
    singleSubst x t x = t := by
  simp [singleSubst]

theorem singleSubst_of_ne [DecidableEq α] {x y : α} (h : y ≠ x) (t : L.Term α) :
    singleSubst x t y = .var y := by
  simp [singleSubst, h]

/-- `singleSubst x t` acts as the identity on terms not containing `x`. -/
theorem subst_singleSubst_of_not_mem [DecidableEq α] {x : α} {t u : L.Term α}
    (hx : x ∉ u.varFinset) : u.subst (singleSubst x t) = u := by
  conv_rhs => rw [← subst_var u]
  refine subst_eq_of_eq_on_termVars fun y hy => ?_
  have hyx : y ≠ x := fun h => hx (h ▸ (mem_termVars_iff_mem_varFinset u y).mp hy)
  exact singleSubst_of_ne hyx t

private theorem subst_singleSubst_eq_of_subst_eq [DecidableEq α] {x : α} {t : L.Term α}
    {σ : α → L.Term β} (h : σ x = t.subst σ) (z : α) :
    (singleSubst x t z).subst σ = σ z := by
  by_cases hzx : z = x
  · subst hzx
    simp [h]
  · simp [singleSubst_of_ne hzx]

private theorem varFinset_subst_singleSubst_subset [DecidableEq α] {x : α} {t : L.Term α}
    (hx : x ∉ t.varFinset) (u : L.Term α) :
    (u.subst (singleSubst x t)).varFinset ⊆ (u.varFinset ∪ t.varFinset).erase x := by
  induction u with
  | var y =>
    intro z hz
    by_cases hyx : y = x
    · subst hyx
      simp only [Term.subst, singleSubst_self] at hz
      have hzx : z ≠ y := fun h => hx (h ▸ hz)
      exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_union_right _ hz⟩
    · simp only [Term.subst, singleSubst_of_ne hyx, Term.varFinset, Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
  | func f ts ih =>
    intro z hz
    simp only [Term.subst, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
    obtain ⟨i, hi⟩ := hz
    have hmem := ih i hi
    rw [Finset.mem_erase, Finset.mem_union] at hmem ⊢
    refine ⟨hmem.1, ?_⟩
    rcases hmem.2 with h1 | h2
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1⟩)
    · exact Or.inr h2

/-! ### Termination Measures for Equation Lists -/

private def eqVars [DecidableEq α] : List (L.Term α × L.Term α) → Finset α
  | [] => ∅
  | (s, t) :: rest => s.varFinset ∪ t.varFinset ∪ eqVars rest

private def eqSize : List (L.Term α × L.Term α) → ℕ
  | [] => 0
  | (s, t) :: rest => termSize s + termSize t + eqSize rest

private theorem eqVars_append [DecidableEq α] (l₁ l₂ : List (L.Term α × L.Term α)) :
    eqVars (l₁ ++ l₂) = eqVars l₁ ∪ eqVars l₂ := by
  induction l₁ with
  | nil => simp [eqVars]
  | cons p l₁ ih => simp [eqVars, ih, Finset.union_assoc]

private theorem eqSize_append (l₁ l₂ : List (L.Term α × L.Term α)) :
    eqSize (l₁ ++ l₂) = eqSize l₁ + eqSize l₂ := by
  induction l₁ with
  | nil => simp [eqSize]
  | cons p l₁ ih =>
    simp only [List.cons_append, eqSize, ih]
    omega

private theorem mem_eqVars_iff [DecidableEq α] (eqs : List (L.Term α × L.Term α)) (x : α) :
    x ∈ eqVars eqs ↔ ∃ p ∈ eqs, x ∈ p.1.varFinset ∨ x ∈ p.2.varFinset := by
  induction eqs with
  | nil => simp [eqVars]
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp only [eqVars, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private def substEqs (θ : α → L.Term α) (eqs : List (L.Term α × L.Term α)) :
    List (L.Term α × L.Term α) :=
  eqs.map fun p => (p.1.subst θ, p.2.subst θ)

private theorem eqVars_substEqs_singleSubst_subset [DecidableEq α] {x : α} {t : L.Term α}
    (hx : x ∉ t.varFinset) (rest : List (L.Term α × L.Term α)) :
    eqVars (substEqs (singleSubst x t) rest) ⊆ (t.varFinset ∪ eqVars rest).erase x := by
  induction rest with
  | nil => simp [substEqs, eqVars]
  | cons p rest ih =>
    intro z hz
    simp only [substEqs, List.map_cons, eqVars, Finset.mem_union] at hz
    rcases hz with (h1 | h2) | h3
    · have hm := varFinset_subst_singleSubst_subset hx p.1 h1
      rw [Finset.mem_erase, Finset.mem_union] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rcases hm.2 with hp | ht
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      · exact Or.inl ht
    · have hm := varFinset_subst_singleSubst_subset hx p.2 h2
      rw [Finset.mem_erase, Finset.mem_union] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rcases hm.2 with hp | ht
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
      · exact Or.inl ht
    · have hm := ih h3
      rw [Finset.mem_erase, Finset.mem_union] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rcases hm.2 with ht | hr
      · exact Or.inl ht
      · exact Or.inr (Finset.mem_union_right _ hr)

private theorem eqVars_singleSubst_card_lt [DecidableEq α] {x : α} {t : L.Term α}
    (hx : x ∉ t.varFinset) (rest : List (L.Term α × L.Term α)) :
    (eqVars (substEqs (singleSubst x t) rest)).card <
      (eqVars ((.var x, t) :: rest)).card := by
  have hsub : eqVars (substEqs (singleSubst x t) rest) ⊆
      (eqVars ((.var x, t) :: rest)).erase x :=
    (eqVars_substEqs_singleSubst_subset hx rest).trans <|
      Finset.erase_subset_erase x <| by
        simp only [eqVars]
        exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
          Finset.subset_union_right
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem (by simp [eqVars]))

private theorem eqSize_ofFn {m : ℕ} (ts us : Fin m → L.Term α) :
    eqSize (List.ofFn fun i : Fin m => (ts i, us i)) =
      (∑ i, termSize (ts i)) + ∑ i, termSize (us i) := by
  induction m with
  | zero => simp [eqSize]
  | succ m ih =>
    simp only [List.ofFn_succ, eqSize, ih, Fin.sum_univ_succ]
    omega

private theorem eqVars_ofFn_subset [DecidableEq α] {m n : ℕ} (hmn : m = n)
    (f : L.Functions m) (g : L.Functions n)
    (ts : Fin m → L.Term α) (us : Fin n → L.Term α)
    (rest : List (L.Term α × L.Term α)) :
    eqVars ((List.ofFn fun i : Fin m => (ts i, us (Fin.cast hmn i))) ++ rest) ⊆
      eqVars ((.func f ts, .func g us) :: rest) := by
  subst hmn
  intro z hz
  rw [eqVars_append, Finset.mem_union] at hz
  simp only [eqVars, Finset.mem_union]
  rcases hz with h1 | h2
  · rw [mem_eqVars_iff] at h1
    obtain ⟨p, hp, hpz⟩ := h1
    rw [List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    left
    rcases hpz with hts | hus
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hts⟩)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hus⟩)
  · exact Or.inr h2

/-! ### Martelli–Montanari Unification Algorithm -/

/-- Computable Martelli–Montanari unification algorithm for a list of first-order term equations.
Returns `some μ` with an idempotent MGU when unifiable, and `none` otherwise. -/
def unifyList [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (eqs : List (L.Term α × L.Term α)) : Option (α → L.Term α) :=
  match eqs with
  | [] => some Term.var
  | (.var x, .var y) :: rest =>
    if x = y then
      unifyList rest
    else
      (unifyList (substEqs (singleSubst x (.var y)) rest)).map
        (substComp · (singleSubst x (.var y)))
  | (.var x, .func f ts) :: rest =>
    if x ∈ (Term.func f ts).varFinset then
      none
    else
      (unifyList (substEqs (singleSubst x (.func f ts)) rest)).map
        (substComp · (singleSubst x (.func f ts)))
  | (.func f ts, .var x) :: rest =>
    if x ∈ (Term.func f ts).varFinset then
      none
    else
      (unifyList (substEqs (singleSubst x (.func f ts)) rest)).map
        (substComp · (singleSubst x (.func f ts)))
  | (@Term.func _ _ m f ts, @Term.func _ _ n g us) :: rest =>
    if hmn : m = n then
      if f = hmn ▸ g then
        unifyList ((List.ofFn fun i : Fin m => (ts i, us (Fin.cast hmn i))) ++ rest)
      else
        none
    else
      none
termination_by ((eqVars eqs).card, eqSize eqs)
decreasing_by
  · exact Prod.lex_iff.mpr
      ((lt_or_eq_of_le (Finset.card_le_card Finset.subset_union_right)).imp_right fun h =>
        ⟨h, by simp [eqSize]⟩)
  · exact Prod.Lex.left _ _ (eqVars_singleSubst_card_lt (by simp [‹x ≠ y›]) rest)
  · exact Prod.Lex.left _ _ (eqVars_singleSubst_card_lt ‹_› rest)
  · refine Prod.Lex.left _ _ ?_
    simpa only [eqVars, Finset.union_comm (Term.varFinset (.func f ts))] using
      eqVars_singleSubst_card_lt ‹_› rest
  · refine Prod.lex_iff.mpr
      ((lt_or_eq_of_le (Finset.card_le_card (eqVars_ofFn_subset hmn f g ts us rest))).imp_right
        fun h => ⟨h, ?_⟩)
    subst hmn
    simp only [Fin.cast_refl, id_eq, eqSize_append, eqSize_ofFn, eqSize, termSize_func]
    omega

/-- Unifying an empty list of equations succeeds with the identity substitution. -/
@[simp] theorem unifyList_nil [DecidableEq α] [∀ n, DecidableEq (L.Functions n)] :
    unifyList (L := L) (α := α) [] = some Term.var := by
  rw [unifyList]

/-- Step equation of `unifyList` on a variable–variable equation. -/
theorem unifyList_var_var [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (x y : α) (rest : List (L.Term α × L.Term α)) :
    unifyList (L := L) ((.var x, .var y) :: rest) =
      if x = y then
        unifyList rest
      else
        (unifyList (rest.map fun p =>
            (p.1.subst (singleSubst x (.var y)), p.2.subst (singleSubst x (.var y))))).map
          (substComp · (singleSubst x (.var y))) := by
  conv_lhs => rw [unifyList]
  rfl

/-- Step equation of `unifyList` on a variable–application equation (with occurs check). -/
theorem unifyList_var_func [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (x : α) {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α)
    (rest : List (L.Term α × L.Term α)) :
    unifyList ((.var x, .func f ts) :: rest) =
      if x ∈ (Term.func f ts).varFinset then
        none
      else
        (unifyList (rest.map fun p =>
            (p.1.subst (singleSubst x (.func f ts)), p.2.subst (singleSubst x (.func f ts))))).map
          (substComp · (singleSubst x (.func f ts))) := by
  conv_lhs => rw [unifyList]
  rfl

/-- Step equation of `unifyList` on an application–variable equation (with occurs check). -/
theorem unifyList_func_var [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (x : α)
    (rest : List (L.Term α × L.Term α)) :
    unifyList ((.func f ts, .var x) :: rest) =
      if x ∈ (Term.func f ts).varFinset then
        none
      else
        (unifyList (rest.map fun p =>
            (p.1.subst (singleSubst x (.func f ts)), p.2.subst (singleSubst x (.func f ts))))).map
          (substComp · (singleSubst x (.func f ts))) := by
  conv_lhs => rw [unifyList]
  rfl

/-- Step equation of `unifyList` on two function applications (arity/symbol check and
decomposition). -/
theorem unifyList_func_func [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {m n : ℕ} (f : L.Functions m) (ts : Fin m → L.Term α)
    (g : L.Functions n) (us : Fin n → L.Term α)
    (rest : List (L.Term α × L.Term α)) :
    unifyList ((.func f ts, .func g us) :: rest) =
      if hmn : m = n then
        if f = hmn ▸ g then
          unifyList ((List.ofFn fun i : Fin m => (ts i, us (Fin.cast hmn i))) ++ rest)
        else
          none
      else
        none := by
  conv_lhs => rw [unifyList]

/-- Unifying two applications of the same `n`-ary function symbol decomposes pairwise across
arguments. -/
theorem unifyList_func_func_same [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {n : ℕ} (f : L.Functions n) (ts us : Fin n → L.Term α)
    (rest : List (L.Term α × L.Term α)) :
    unifyList ((.func f ts, .func f us) :: rest) =
      unifyList ((List.ofFn fun i : Fin n => (ts i, us i)) ++ rest) := by
  rw [unifyList_func_func]
  simp

/-- Unifying two applications of distinct function symbols of the same arity fails. -/
theorem unifyList_func_func_ne [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {n : ℕ} {f g : L.Functions n} (hfg : f ≠ g)
    (ts us : Fin n → L.Term α) (rest : List (L.Term α × L.Term α)) :
    unifyList ((.func f ts, .func g us) :: rest) = none := by
  rw [unifyList_func_func]
  simp [hfg]

/-- Unifying two function applications of different arities fails. -/
theorem unifyList_func_func_arity_ne [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {m n : ℕ} (hmn : m ≠ n) (f : L.Functions m) (ts : Fin m → L.Term α)
    (g : L.Functions n) (us : Fin n → L.Term α)
    (rest : List (L.Term α × L.Term α)) :
    unifyList ((.func f ts, .func g us) :: rest) = none := by
  rw [unifyList_func_func]
  simp [hmn]

/-! ### Fixed-Arity Term Operations and Unification Steps -/

/-- A variable has no non-variable positions. -/
@[simp] theorem nonVarPositions_var (x : α) :
    nonVarPositions (L := L) (.var x) = [] := rfl

/-- Distinct constant symbols yield distinct constant terms. -/
@[simp] theorem constants_term_inj {c d : L.Constants} :
    (c.term : L.Term α) = d.term ↔ c = d := by
  simp [Constants.term]

/-- Substituting into a constant term leaves it unchanged. -/
@[simp] theorem subst_constants_term (c : L.Constants) (σ : α → L.Term β) :
    (c.term : L.Term α).subst σ = c.term :=
  congrArg (Term.func c) (Subsingleton.elim _ _)

/-- Relabelling a constant term leaves it unchanged. -/
@[simp] theorem relabel_constants_term (c : L.Constants) (g : α → β) :
    (c.term : L.Term α).relabel g = c.term :=
  congrArg (Term.func c) (Subsingleton.elim _ _)

/-- A constant term contains no variables. -/
@[simp] theorem varFinset_constants_term [DecidableEq α] (c : L.Constants) :
    (c.term : L.Term α).varFinset = ∅ := by
  simp [Constants.term]

/-- Every non-root position of a constant term is out of bounds. -/
@[simp] theorem atPos?_constants_term_cons (c : L.Constants) (i : ℕ) (p : Position) :
    atPos? (c.term : L.Term α) (i :: p) = none := by
  simp [Constants.term, atPos?_func_cons]

/-- The only non-variable position of a constant term is the root. -/
@[simp] theorem nonVarPositions_constants_term (c : L.Constants) :
    nonVarPositions (c.term : L.Term α) = [ [] ] := by
  simp [Constants.term, nonVarPositions]

/-- Unifying a variable on the left with a constant term unconditionally binds the variable. -/
theorem unifyList_var_constants_term [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (x : α) (c : L.Constants) (rest : List (L.Term α × L.Term α)) :
    unifyList ((.var x, c.term) :: rest) =
      (unifyList (rest.map fun p =>
          (p.1.subst (singleSubst x c.term), p.2.subst (singleSubst x c.term)))).map
        (substComp · (singleSubst x c.term)) := by
  rw [Constants.term, unifyList_var_func, ← Constants.term, varFinset_constants_term]
  simp

/-- Unifying a constant term on the left with a variable unconditionally binds the variable. -/
theorem unifyList_constants_term_var [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (c : L.Constants) (x : α) (rest : List (L.Term α × L.Term α)) :
    unifyList ((c.term, .var x) :: rest) =
      (unifyList (rest.map fun p =>
          (p.1.subst (singleSubst x c.term), p.2.subst (singleSubst x c.term)))).map
        (substComp · (singleSubst x c.term)) := by
  rw [Constants.term, unifyList_func_var, ← Constants.term, varFinset_constants_term]
  simp

/-- Unifying two distinct constant terms fails. -/
theorem unifyList_constants_term_ne [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {c d : L.Constants} (hcd : c ≠ d) (rest : List (L.Term α × L.Term α)) :
    unifyList ((c.term, d.term) :: rest) = none :=
  unifyList_func_func_ne hcd _ _ rest

/-- Substitution distributes over unary function application. -/
@[simp] theorem subst_apply₁ (f : L.Functions 1) (t : L.Term α) (σ : α → L.Term β) :
    (f.apply₁ t).subst σ = f.apply₁ (t.subst σ) :=
  congrArg (Term.func f) (funext (Fin.cases rfl fun i => i.elim0))

/-- Relabelling distributes over unary function application. -/
@[simp] theorem relabel_apply₁ (f : L.Functions 1) (t : L.Term α) (g : α → β) :
    (f.apply₁ t).relabel g = f.apply₁ (t.relabel g) :=
  congrArg (Term.func f) (funext (Fin.cases rfl fun i => i.elim0))

/-- The variable set of a unary application is the variable set of its argument. -/
@[simp] theorem varFinset_apply₁ [DecidableEq α] (f : L.Functions 1) (t : L.Term α) :
    (f.apply₁ t).varFinset = t.varFinset := by
  simp [Functions.apply₁]

/-- Step equation of `unifyList` on a variable–unary-application equation. -/
theorem unifyList_var_apply₁ [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (x : α) (f : L.Functions 1) (t : L.Term α) (rest : List (L.Term α × L.Term α)) :
    unifyList ((.var x, f.apply₁ t) :: rest) =
      if x ∈ t.varFinset then
        none
      else
        (unifyList (rest.map fun p =>
            (p.1.subst (singleSubst x (f.apply₁ t)),
              p.2.subst (singleSubst x (f.apply₁ t))))).map
          (substComp · (singleSubst x (f.apply₁ t))) := by
  rw [Functions.apply₁, unifyList_var_func, ← Functions.apply₁, varFinset_apply₁]

/-- Unifying a constant term with a unary application fails by arity mismatch. -/
theorem unifyList_constants_term_apply₁ [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (c : L.Constants) (f : L.Functions 1) (t : L.Term α) (rest : List (L.Term α × L.Term α)) :
    unifyList ((c.term, f.apply₁ t) :: rest) = none :=
  unifyList_func_func_arity_ne (by decide) c default f ![t] rest

/-- Substitution distributes over binary function application. -/
@[simp] theorem subst_apply₂ (f : L.Functions 2) (s t : L.Term α) (σ : α → L.Term β) :
    (f.apply₂ s t).subst σ = f.apply₂ (s.subst σ) (t.subst σ) :=
  congrArg (Term.func f) (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

/-- Relabelling distributes over binary function application. -/
@[simp] theorem relabel_apply₂ (f : L.Functions 2) (s t : L.Term α) (g : α → β) :
    (f.apply₂ s t).relabel g = f.apply₂ (s.relabel g) (t.relabel g) :=
  congrArg (Term.func f) (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))

/-- The variable set of a binary application is the union of the variable sets of its arguments. -/
@[simp] theorem varFinset_apply₂ [DecidableEq α] (f : L.Functions 2) (s t : L.Term α) :
    (f.apply₂ s t).varFinset = s.varFinset ∪ t.varFinset := by
  simp [Functions.apply₂, Fin.univ_succ]

/-- Extracting at position `0 :: p` in a binary application descends into the first argument. -/
@[simp] theorem atPos?_apply₂_zero (f : L.Functions 2) (s t : L.Term α) (p : Position) :
    atPos? (f.apply₂ s t) (0 :: p) = atPos? s p := rfl

/-- Extracting at position `1 :: p` in a binary application descends into the second argument. -/
@[simp] theorem atPos?_apply₂_one (f : L.Functions 2) (s t : L.Term α) (p : Position) :
    atPos? (f.apply₂ s t) (1 :: p) = atPos? t p := rfl

/-- Replacing at position `0 :: p` in a binary application replaces inside its first argument. -/
@[simp] theorem replaceAt?_apply₂_zero (f : L.Functions 2) (s t u : L.Term α) (p : Position) :
    replaceAt? (f.apply₂ s t) (0 :: p) u = (replaceAt? s p u).map (f.apply₂ · t) := by
  have hup (w : L.Term α) : Function.update ![s, t] ⟨0, Nat.zero_lt_two⟩ w = ![w, t] :=
    funext (Fin.cases (Function.update_self ..)
      (Fin.cases (Function.update_of_ne (Fin.succ_ne_zero 0) ..) fun i => i.elim0))
  simp only [Functions.apply₂, replaceAt?_func_cons, Nat.zero_lt_two, ↓reduceDIte,
    Matrix.cons_val_zero', hup]

/-- Non-variable positions of a binary application are the root together with those of each
child. -/
@[simp] theorem nonVarPositions_apply₂ (f : L.Functions 2) (s t : L.Term α) :
    nonVarPositions (f.apply₂ s t) =
      [] :: ((nonVarPositions s).map (0 :: ·) ++ (nonVarPositions t).map (1 :: ·)) := by
  simp [Functions.apply₂, nonVarPositions, List.finRange_succ]

/-- Unifying two binary applications of the same function symbol decomposes pairwise. -/
theorem unifyList_apply₂_apply₂_same [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (f : L.Functions 2) (s₁ t₁ s₂ t₂ : L.Term α) (rest : List (L.Term α × L.Term α)) :
    unifyList ((f.apply₂ s₁ t₁, f.apply₂ s₂ t₂) :: rest) =
      unifyList ((s₁, s₂) :: (t₁, t₂) :: rest) := by
  rw [Functions.apply₂, Functions.apply₂, unifyList_func_func_same]
  simp [List.ofFn_succ]

/-- Step equation of `unifyList` on a variable–binary-application equation. -/
theorem unifyList_var_apply₂ [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (x : α) (f : L.Functions 2) (s t : L.Term α) (rest : List (L.Term α × L.Term α)) :
    unifyList ((.var x, f.apply₂ s t) :: rest) =
      if x ∈ s.varFinset ∪ t.varFinset then
        none
      else
        (unifyList (rest.map fun p =>
            (p.1.subst (singleSubst x (f.apply₂ s t)),
              p.2.subst (singleSubst x (f.apply₂ s t))))).map
          (substComp · (singleSubst x (f.apply₂ s t))) := by
  rw [Functions.apply₂, unifyList_var_func, ← Functions.apply₂, varFinset_apply₂]

/-- Step equation of `unifyList` on a binary-application–variable equation. -/
theorem unifyList_apply₂_var [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (f : L.Functions 2) (s t : L.Term α) (x : α) (rest : List (L.Term α × L.Term α)) :
    unifyList ((f.apply₂ s t, .var x) :: rest) =
      if x ∈ s.varFinset ∪ t.varFinset then
        none
      else
        (unifyList (rest.map fun p =>
            (p.1.subst (singleSubst x (f.apply₂ s t)),
              p.2.subst (singleSubst x (f.apply₂ s t))))).map
          (substComp · (singleSubst x (f.apply₂ s t))) := by
  rw [Functions.apply₂, unifyList_func_var, ← Functions.apply₂, varFinset_apply₂]

/-- Unifying a binary application with a constant term fails by arity mismatch. -/
theorem unifyList_apply₂_constants_term [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (f : L.Functions 2) (s t : L.Term α) (c : L.Constants) (rest : List (L.Term α × L.Term α)) :
    unifyList ((f.apply₂ s t, c.term) :: rest) = none :=
  unifyList_func_func_arity_ne (by decide) f ![s, t] c default rest

/-- Unifying a constant term with a binary application fails by arity mismatch. -/
theorem unifyList_constants_term_apply₂ [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (c : L.Constants) (f : L.Functions 2) (s t : L.Term α) (rest : List (L.Term α × L.Term α)) :
    unifyList ((c.term, f.apply₂ s t) :: rest) = none :=
  unifyList_func_func_arity_ne (by decide) c default f ![s, t] rest

/-- Computable unification of two first-order terms. -/
@[expose] def unify [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    (s t : L.Term α) : Option (α → L.Term α) :=
  unifyList [(s, t)]

private theorem isUnifierList_substEqs_singleSubst [DecidableEq α] {x : α} {t : L.Term α}
    {rest : List (L.Term α × L.Term α)} {σ : α → L.Term β}
    (hx : σ x = t.subst σ) (hrest : IsUnifierList σ rest) :
    IsUnifierList σ (substEqs (singleSubst x t) rest) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simp only [subst_subst]
  have heq : substComp σ (singleSubst x t) = σ :=
    funext (subst_singleSubst_eq_of_subst_eq hx)
  rw [heq]
  exact hrest q hq

private theorem unifyList_elim_sound [DecidableEq α] {x : α} {t : L.Term α}
    (hx : x ∉ t.varFinset) {rest : List (L.Term α × L.Term α)} {μ' : α → L.Term α}
    (h1 : IsUnifierList μ' (substEqs (singleSubst x t) rest)) :
    t.subst (substComp μ' (singleSubst x t)) =
      (Term.var x).subst (substComp μ' (singleSubst x t)) ∧
    IsUnifierList (substComp μ' (singleSubst x t)) rest := by
  refine ⟨?_, ?_⟩
  · rw [← subst_subst, subst_singleSubst_of_not_mem hx]
    simp
  · intro p hp
    rw [← subst_subst, ← subst_subst]
    exact h1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem unifyList_elim_mgu [DecidableEq α] {x : α} {t : L.Term α}
    {rest : List (L.Term α × L.Term α)} {μ' : α → L.Term α}
    {σ : α → L.Term β} (hσx : σ x = t.subst σ) (hσrest : IsUnifierList σ rest)
    (h2 : IsUnifierList σ (substEqs (singleSubst x t) rest) → ∀ z, (μ' z).subst σ = σ z)
    (z : α) :
    (substComp μ' (singleSubst x t) z).subst σ = σ z := by
  rw [substComp_apply, subst_subst]
  have hcomp : substComp σ μ' = σ :=
    funext (h2 (isUnifierList_substEqs_singleSubst hσx hσrest))
  rw [hcomp]
  exact subst_singleSubst_eq_of_subst_eq hσx z

/-- Soundness of `unifyList`: any returned substitution unifies all equations in `eqs`. -/
theorem unifyList_sound [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {eqs : List (L.Term α × L.Term α)} {μ : α → L.Term α} (h : unifyList eqs = some μ) :
    IsUnifierList μ eqs := by
  fun_induction unifyList eqs generalizing μ with
  | case1 =>
    cases h
    intro p hp
    cases hp
  | case2 x rest ih =>
    have hu := ih h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · rfl
    · exact hu p hmem
  | case3 x y rest hxy ih =>
    obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
    have hstep := unifyList_elim_sound (x := x) (t := .var y) (by simp [hxy]) (ih hμ')
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hstep.1.symm
    · exact hstep.2 p hmem
  | case4 => cases h
  | case5 x n f ts rest hx ih =>
    obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
    have hstep := unifyList_elim_sound (x := x) (t := .func f ts) hx (ih hμ')
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hstep.1.symm
    · exact hstep.2 p hmem
  | case6 => cases h
  | case7 n f ts x rest hx ih =>
    obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
    have hstep := unifyList_elim_sound (x := x) (t := .func f ts) hx (ih hμ')
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hstep.1
    · exact hstep.2 p hmem
  | case8 n g us rest ts ih =>
    have hu := ih h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp only [Term.subst]
      congr 1
      funext i
      exact hu (ts i, us i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · exact hu p (List.mem_append_right _ hmem)
  | case9 => cases h
  | case10 => cases h

/-- Universal MGU factoring for `unifyList`: for every variable type `β` and unifier
`σ : α → L.Term β` of `eqs`, `σ` absorbs the returned MGU `μ` on the left. -/
theorem unifyList_mgu_general [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {eqs : List (L.Term α × L.Term α)} {μ : α → L.Term α} (h : unifyList eqs = some μ)
    {σ : α → L.Term β} (hσ : IsUnifierList σ eqs) : ∀ z, (μ z).subst σ = σ z := by
  fun_induction unifyList eqs generalizing μ with
  | case1 =>
    cases h
    intro z
    rfl
  | case2 x rest ih =>
    exact ih h fun p hp => hσ p (List.mem_cons_of_mem _ hp)
  | case3 x y rest hxy ih =>
    obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
    exact unifyList_elim_mgu (hσ _ (List.mem_cons_self ..))
      (fun p hp => hσ p (List.mem_cons_of_mem _ hp)) (ih hμ')
  | case4 => cases h
  | case5 x n f ts rest hx ih =>
    obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
    exact unifyList_elim_mgu (hσ _ (List.mem_cons_self ..))
      (fun p hp => hσ p (List.mem_cons_of_mem _ hp)) (ih hμ')
  | case6 => cases h
  | case7 n f ts x rest hx ih =>
    obtain ⟨μ', hμ', rfl⟩ := Option.map_eq_some_iff.mp h
    exact unifyList_elim_mgu (hσ _ (List.mem_cons_self ..)).symm
      (fun p hp => hσ p (List.mem_cons_of_mem _ hp)) (ih hμ')
  | case8 n g us rest ts ih =>
    refine ih h fun p hp => ?_
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h1
      have hhead := hσ _ (List.mem_cons_self ..)
      simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at hhead
      exact congrFun hhead i
    · exact hσ p (List.mem_cons_of_mem _ h2)
  | case9 => cases h
  | case10 => cases h

/-- Completeness of `unifyList`: if any substitution into any variable type `β` unifies `eqs`,
then `unifyList eqs` succeeds. -/
theorem unifyList_complete [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {eqs : List (L.Term α × L.Term α)} {σ : α → L.Term β} (hσ : IsUnifierList σ eqs) :
    (unifyList eqs).isSome := by
  fun_induction unifyList eqs with
  | case1 => rfl
  | case2 x rest ih =>
    exact ih fun p hp => hσ p (List.mem_cons_of_mem _ hp)
  | case3 x y rest hxy ih =>
    have hrec := ih (isUnifierList_substEqs_singleSubst (hσ _ (List.mem_cons_self ..))
      (fun p hp => hσ p (List.mem_cons_of_mem _ hp)))
    simpa [Option.isSome_map] using hrec
  | case4 x n f ts rest hx =>
    have hhead : σ x = (Term.func f ts).subst σ := hσ _ (List.mem_cons_self ..)
    have hlt := termSize_lt_termSize_subst_of_mem_termVars_of_not_isVar (σ := σ)
      ((mem_termVars_iff_mem_varFinset _ x).mpr hx) rfl
    rw [← hhead] at hlt
    exact (Nat.lt_irrefl _ hlt).elim
  | case5 x n f ts rest hx ih =>
    have hrec := ih (isUnifierList_substEqs_singleSubst (hσ _ (List.mem_cons_self ..))
      (fun p hp => hσ p (List.mem_cons_of_mem _ hp)))
    simpa [Option.isSome_map] using hrec
  | case6 n f ts x rest hx =>
    have hhead : (Term.func f ts).subst σ = σ x := hσ _ (List.mem_cons_self ..)
    have hlt := termSize_lt_termSize_subst_of_mem_termVars_of_not_isVar (σ := σ)
      ((mem_termVars_iff_mem_varFinset _ x).mpr hx) rfl
    rw [hhead] at hlt
    exact (Nat.lt_irrefl _ hlt).elim
  | case7 n f ts x rest hx ih =>
    have hrec := ih (isUnifierList_substEqs_singleSubst (hσ _ (List.mem_cons_self ..)).symm
      (fun p hp => hσ p (List.mem_cons_of_mem _ hp)))
    simpa [Option.isSome_map] using hrec
  | case8 n g us rest ts ih =>
    refine ih fun p hp => ?_
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h1
      have hhead := hσ _ (List.mem_cons_self ..)
      simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at hhead
      exact congrFun hhead i
    · exact hσ p (List.mem_cons_of_mem _ h2)
  | case9 m f ts g us rest hfg =>
    have hhead := hσ _ (List.mem_cons_self ..)
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at hhead
    exact (hfg hhead.1).elim
  | case10 m f ts n g us rest hmn =>
    have hhead := hσ _ (List.mem_cons_self ..)
    simp only [Term.subst, Term.func.injEq] at hhead
    exact (hmn hhead.1).elim

/-! ### Pairwise Unification Corollaries -/

/-- Soundness of `unify`: any returned substitution unifies `s` and `t`. -/
theorem unify_sound [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {s t : L.Term α} {μ : α → L.Term α} (h : unify s t = some μ) :
    IsUnifier μ s t :=
  unifyList_sound h (s, t) (List.mem_cons_self ..)

/-- Universal factoring of `unify`: for every variable type `β` and unifier `σ : α → L.Term β`,
`σ` absorbs `μ` on the left (`(μ x).subst σ = σ x`). -/
theorem unify_mgu_general [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {s t : L.Term α} {μ : α → L.Term α} (h : unify s t = some μ)
    {σ : α → L.Term β} (hσ : IsUnifier σ s t) (x : α) :
    (μ x).subst σ = σ x :=
  unifyList_mgu_general h (fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hnil
    · exact hσ
    · cases hnil) x

/-- Every substitution returned by `unify` is a most general unifier. -/
theorem unify_isMGU [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {s t : L.Term α} {μ : α → L.Term α} (h : unify s t = some μ) :
    IsMGU μ s t :=
  ⟨unify_sound h, fun σ hσ => ⟨σ, fun x => (unify_mgu_general h hσ x).symm⟩⟩

/-- Every substitution returned by `unify` is idempotent. -/
theorem unify_idempotent [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {s t : L.Term α} {μ : α → L.Term α} (h : unify s t = some μ) (x : α) :
    (μ x).subst μ = μ x :=
  unify_mgu_general h (unify_sound h) x

/-- Completeness of `unify`: whenever `s` and `t` admit a unifier into any variable type `β`,
`unify s t` returns `some μ`. -/
theorem unify_complete [DecidableEq α] [∀ n, DecidableEq (L.Functions n)]
    {s t : L.Term α} {σ : α → L.Term β} (hσ : IsUnifier σ s t) :
    (unify s t).isSome :=
  unifyList_complete (eqs := [(s, t)]) (σ := σ) fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hnil
    · exact hσ
    · cases hnil

/-- `unify s t = none` iff `s` and `t` have no unifier. -/
theorem unify_eq_none_iff [DecidableEq α] [∀ n, DecidableEq (L.Functions n)] (s t : L.Term α) :
    unify s t = none ↔ ∀ σ : α → L.Term α, ¬ IsUnifier σ s t := by
  constructor
  · intro hnone σ hσ
    have hsome := unify_complete hσ
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases hu : unify s t with
    | none => rfl
    | some μ => exact (hno μ (unify_sound hu)).elim

/-- Classical (decidability-free) MGU existence: any two terms unified by some substitution
`σ : α → L.Term β` possess a most general unifier `μ : α → L.Term α` absorbed by `σ`. -/
theorem exists_isMGU_of_isUnifier {s t : L.Term α} {σ : α → L.Term β} (hσ : IsUnifier σ s t) :
    ∃ μ : α → L.Term α, IsMGU μ s t ∧ ∀ x, (μ x).subst σ = σ x := by
  classical
  obtain ⟨μ, hμ⟩ := Option.isSome_iff_exists.mp (unify_complete hσ)
  exact ⟨μ, unify_isMGU hμ, unify_mgu_general hμ hσ⟩

/-- Any MGU of `s` and `t` factors every unifier `σ : α → L.Term β` into any variable type `β`. -/
theorem IsMGU.exists_factor {s t : L.Term α} {μ : α → L.Term α} (hμ : IsMGU μ s t)
    {σ : α → L.Term β} (hσ : IsUnifier σ s t) :
    ∃ τ : α → L.Term β, ∀ x, σ x = (μ x).subst τ := by
  obtain ⟨μ₀, hμ₀, habsorb⟩ := exists_isMGU_of_isUnifier hσ
  obtain ⟨τ₀, hτ₀⟩ := hμ.2 μ₀ hμ₀.1
  refine ⟨substComp σ τ₀, fun x => ?_⟩
  rw [← subst_subst, ← hτ₀ x, habsorb x]

end Cslib.TermRewriting
