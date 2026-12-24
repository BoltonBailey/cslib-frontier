/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ResolvedRows
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.OpenTyping

/-!
# Scope-resolved terms with a shared table of enclosing types

An input consists of source occurrences and a finite graph of the types
in the enclosing stack. Each atom and each unknown has one row. The atoms form
the initial prefix. An arrow uses the binder ports of its two children.
Distinct stack entries may refer to the same row. The indexing of the
remaining rows and the sharing of arrows are arbitrary.

The layout witnesses the representation of an input. It does not assume
typability. A solution must solve the ordinary binary equations and keep
the atom ports fixed. Its equations impose a single substitution on the
whole stack.

## Main results

* `ContextLayout.extend` extends a source assignment to a solution.
* `ContextLayout.satisfies` recovers the entire source assignment from a solution.
* `ContextLayout.typing_iff_solution` characterizes named typing at a prescribed
  result type for a fixed context.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped ScopedRow

universe u v w f

variable {Var : Type u} {Base : Type v} {X : Type w} {F : Type f}
  {k n : ℕ} {rows : Fin n → ScopedRow n} {scope : List (Fin n)}
  {root : Fin n} {t : Term Var} {names : Fin k ↪ Base} {Δ : List (Ty (Base ⊕ F))}

/-- Preorder traversal of a type tree, counting repeated subtrees separately. -/
@[expose] def Ty.subtrees : Ty Base → List (Ty Base)
  | .base b => [.base b]
  | .arrow A B => .arrow A B :: (A.subtrees ++ B.subtrees)

/-- Every type occurs at the root of its subtree traversal. -/
theorem Ty.mem_subtrees (A : Ty Base) : A ∈ A.subtrees := by
  cases A <;> exact List.mem_cons_self ..

private theorem Ty.liftTypes_subtrees_subset {A B : Ty Base} (h : B ∈ A.subtrees)
    (f : Base → Ty X) : (B.liftTypes f).subtrees ⊆ (A.liftTypes f).subtrees := by
  induction A with
  | base b =>
    rw [Ty.subtrees, List.mem_singleton] at h
    exact h ▸ List.Subset.refl _
  | arrow A C ha hc =>
    rw [Ty.subtrees, List.mem_cons, List.mem_append] at h
    rcases h with rfl | left | right
    · exact List.Subset.refl _
    · exact fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ (ha left hx))
    · exact fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ (hc right hx))

/-- The traversal includes every descendant of a visited node. -/
theorem Ty.subtrees_subset {A B : Ty Base} (h : B ∈ A.subtrees) :
    B.subtrees ⊆ A.subtrees := by
  simpa only [Ty.liftTypes_id] using Ty.liftTypes_subtrees_subset h Ty.base

/-- The depth of any subtree is bounded by the depth of the full type. -/
theorem Ty.arrowDepth_le_of_mem_subtrees {A B : Ty Base} (h : B ∈ A.subtrees) :
    B.arrowDepth ≤ A.arrowDepth := by
  induction A with
  | base b =>
    rw [Ty.subtrees, List.mem_singleton] at h
    exact (congrArg Ty.arrowDepth h).le
  | arrow A C ha hc =>
    rw [Ty.subtrees, List.mem_cons, List.mem_append] at h
    rcases h with rfl | left | right
    · exact le_rfl
    · exact (ha left).trans ((le_max_left ..).trans (Nat.le_add_left ..))
    · exact (hc right).trans ((le_max_right ..).trans (Nat.le_add_left ..))

/-- The distinguished port of an interned atom in the initial prefix. -/
@[expose] def atomPort (fit : k ≤ n) (a : Fin k) : Fin (2 * n) :=
  binderPort (a.castLE fit)

/-- A representation of the stack and source. Every type row denotes a
subtree of an input type. An arrow can have multiple rows, and all of
them count towards the cost. -/
structure ContextLayout (source : ResolvedLayout rows scope root t)
    (names : Fin k ↪ Base) (Δ : List (Ty (Base ⊕ F))) where
  /-- Number of rows for the enclosing type graph. -/
  count : ℕ
  /-- Location of each type node in the combined array. -/
  row : Fin count ↪ Fin n
  /-- Each context row represents a prescribed type. -/
  type : Fin count → Ty (Base ⊕ F)
  /-- Context roots in de Bruijn order, possibly repeated. -/
  roots : List (Fin count)
  /-- Every binder reference into the stack points at the corresponding root. -/
  owners : roots.map row = scope
  /-- The types at the roots recover the supplied stack. -/
  stack : roots.map type = Δ
  /-- Every physical row is accounted for once. -/
  partition : (source.preorder ++ (List.finRange count).map row).Perm (List.finRange n)
  /-- Each stored type occurs in the stack, possibly as a subtree. -/
  subtree (i : Fin count) : type i ∈ Δ.flatMap Ty.subtrees
  /-- The atom prefix fits in the array. -/
  fit : k ≤ n
  /-- Each prefix row represents a distinct atom of the input. -/
  atomRow (a : Fin k) : ∃ i, row i = a.castLE fit ∧ type i = .base (.inl (names a))
  /-- Each atom or unknown has a unique row. -/
  leaf (i : Fin count) {b} : type i = .base b →
    rows (row i) = .leaf (row i) ∧ ∀ j, type j = .base b → j = i
  /-- Every atom occurs in the prefix. -/
  atom (i : Fin count) {b} : type i = .base (.inl b) → ∃ a, row i = a.castLE fit ∧ names a = b
  /-- Each arrow points at rows for its domain and codomain, in that order. -/
  arrow (i : Fin count) {A B} : type i = .arrow A B →
    ∃ j l, rows (row i) = .arrow (row j) (row l) ∧ type j = A ∧ type l = B

/-- Numerical solutions of the binary equations with fixed atoms. -/
structure ContextSolution (rows : Fin n → ScopedRow n) (names : Fin k ↪ Base)
    (fit : k ≤ n) (τ : Fin (2 * n) → Ty (Base ⊕ X)) : Prop where
  /-- The usual equality and arrow constraints. -/
  solves (i : Fin n) : ((rows i).constraint i).Holds τ
  /-- Each atom port retains the prescribed atom. -/
  fixed (a : Fin k) : τ (atomPort fit a) = .base (.inl (names a))

namespace ContextLayout

variable {source : ResolvedLayout rows scope root t}
  (ctx : ContextLayout source names Δ)

/-- Cost counts occurrences and all stored type nodes, including unused entries. -/
theorem row_count : n = t.nodeCount + ctx.count := by
  simpa only [List.length_append, List.length_map, List.length_finRange, source.preorder_length]
    using ctx.partition.length_eq.symm

private theorem stack_eq {f : Fin n → Ty (Base ⊕ X)} {g : F → Ty (Base ⊕ X)}
    (typed : ∀ i, f (ctx.row i) = (ctx.type i).subst g) :
    scope.map f = Δ.map (Ty.subst g) := by
  conv_lhs => rw [← ctx.owners, List.map_map]
  conv_rhs => rw [← ctx.stack, List.map_map]
  exact List.map_congr_left fun i _ => typed i

/-- Read the entire stack from its physical roots. Every occurrence of a
shared unknown receives the same type, even across different entries. -/
theorem instance_of_solution {τ : Fin (2 * n) → Ty (Base ⊕ X)}
    (ok : ContextSolution rows names ctx.fit τ) :
    StackInstance Δ (scope.map (τ ∘ binderPort)) := by
  classical
  let g (x : F) := Function.extend ctx.type (fun i => τ (binderPort (ctx.row i)))
    (fun _ => τ (resultPort root)) (.base (.inr x))
  refine ⟨g, (ctx.stack_eq (g := g) (f := τ ∘ binderPort) ?_).symm⟩
  intro i
  simp only [Function.comp_apply]
  generalize eq : ctx.type i = A
  induction A generalizing i with
  | base b =>
    cases b with
    | inl b =>
      obtain ⟨a, ha, rfl⟩ := ctx.atom i eq
      rw [ha]
      exact ok.fixed a
    | inr x =>
      have h : ∃ i, ctx.type i = .base (.inr x) := ⟨i, eq⟩
      change _ = g x
      simp only [g, Function.extend_def, dite_eq_left h,
        (ctx.leaf i eq).2 _ (Classical.choose_spec h)]
  | arrow A B ihA ihB =>
    obtain ⟨j, l, hl, hj, hk⟩ := ctx.arrow i eq
    have solved := ok.solves (ctx.row i)
    rw [hl, ScopedRow.constraint, TypeConstraint.Holds] at solved
    rw [solved, ihA j hj, ihB l hk]
    rfl

variable [DecidableEq Var]

/-- Restrict a numerical solution to the occurrence and binder ports. -/
theorem satisfies {τ : Fin (2 * n) → Ty (Base ⊕ X)}
    (ok : ContextSolution rows names ctx.fit τ) :
    (TypeAssignment.ofSlots t (τ ∘ source.ports)).Satisfies [] (scope.map (τ ∘ binderPort)) :=
  (source.satisfies_iff_source_solves τ).mpr fun i _ => ok.solves i

/-- Extend the chosen stack instance and source assignment to every port of
the table. Spare source ports are filled from the root. -/
theorem extend {stack : List (Ty (Base ⊕ X))} (inst : StackInstance Δ stack)
    {a : TypeAssignment (Base ⊕ X) t} (valid : a.Satisfies [] stack) :
    ∃ τ, ContextSolution rows names ctx.fit (X := X) τ ∧
      scope.map (τ ∘ binderPort) = stack ∧ (∀ s, τ (source.ports s) = a.atSlot s) ∧
      ∀ p, (∃ s, τ p = a.atSlot s) ∨ ∃ A ∈ stack, τ p ∈ A.subtrees := by
  classical
  obtain ⟨g, rfl⟩ := inst
  let ty (i : Fin ctx.count) := (ctx.type i).subst g
  let outer := Function.extend ctx.row ty (fun _ => a.root)
  have owners : scope ⊆ (List.finRange ctx.count).map ctx.row := by
    conv_lhs => rw [← ctx.owners]
    exact List.map_subset _ (fun {_} _ => List.mem_finRange _)
  have stack : scope.map outer = Δ.map (Ty.subst g) :=
    ctx.stack_eq fun i => ctx.row.injective.extend_apply ty (fun _ => a.root) i
  rw [← stack] at valid
  obtain ⟨unique, _, apart⟩ := List.nodup_append'.mp
    (ctx.partition.nodup_iff.mpr (List.nodup_finRange n))
  obtain ⟨τ, atSource, atType, solved, remaining⟩ :=
    source.extend_assignment unique apart owners outer a valid
  have typed (i : Fin ctx.count) :
      τ (resultPort (ctx.row i)) = ty i ∧ τ (binderPort (ctx.row i)) = ty i := by
    rw [← ctx.row.injective.extend_apply ty (fun _ => a.root) i]
    exact atType _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
  refine ⟨τ, ⟨?_, ?_⟩, ctx.stack_eq (g := g) fun i => (typed i).2, atSource, ?_⟩
  · intro r
    rcases List.mem_append.mp (ctx.partition.mem_iff.mpr (List.mem_finRange r)) with h | h
    · exact solved r h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    cases eq : ctx.type i with
    | base b =>
      rw [(ctx.leaf i eq).1, ScopedRow.leaf, ScopedRow.constraint, TypeConstraint.Holds,
        (typed i).1, (typed i).2]
    | arrow A B =>
      obtain ⟨j, l, hl, hj, hk⟩ := ctx.arrow i eq
      rw [hl, ScopedRow.constraint, TypeConstraint.Holds, (typed i).2, (typed j).2,
        (typed l).2]
      simp only [ty, eq, hj, hk, Ty.subst, Ty.liftTypes]
  · intro b
    obtain ⟨i, hi, hty⟩ := ctx.atomRow b
    rw [atomPort, ← hi, (typed i).2]
    simp only [ty, hty, Ty.subst, Ty.liftTypes, Sum.elim_inl]
  · intro p
    refine (remaining p).imp_right ?_
    rintro ⟨r, hr, eq⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨A, mem, sub⟩ := List.mem_flatMap.mp (ctx.subtree i)
    rw [eq, show outer (ctx.row i) = ty i from ctx.row.injective.extend_apply _ _ i]
    exact ⟨_, List.mem_map_of_mem mem,
      Ty.liftTypes_subtrees_subset sub (Ty.subst g ∘ Ty.base) (Ty.mem_subtrees _)⟩

omit [DecidableEq Var] in
/-- For a fixed context, a named typing is exactly a solution of the rows
with the prescribed type at the result port. Other unknowns in the result
are allowed even though every input type is fixed. -/
theorem typing_iff_solution [HasFresh Var] {Γ : Context Var (Ty Base)}
    (ctx : ContextLayout source names (schematicStack (stackOf Γ) Empty))
    (wf : HasWellFormed.wf Γ) {A : Ty (Base ⊕ X)} :
    Typing (schematicContext Γ X) (openStack 0 Γ.keys t) A ↔
      ∃ τ, ContextSolution rows names ctx.fit τ ∧ τ (resultPort root) = A := by
  classical
  have valid : HasWellFormed.wf (schematicContext Γ X) := List.NodupKeys.map₂ _ _ wf
  have opened : Typing (schematicContext Γ X) (openStack 0 Γ.keys t) A ↔
      HasAssignment [] (schematicStack (stackOf Γ) X) t A := by
    simpa only [schematicContext, List.keys, stackOf, schematicStack, List.map_map,
      Function.comp_def, Sigma.map, id_eq] using typing_openStack_iff (A := A) valid source.no_free
  rw [opened]
  constructor
  · rintro ⟨a, rfl, ok⟩
    obtain ⟨τ, solved, _, atSlot, _⟩ := ctx.extend (stackInstance_fixed.mpr rfl) ok
    refine ⟨τ, solved, ?_⟩
    simpa only [source.ports_result, TypeAssignment.atSlot_result] using atSlot .result
  · rintro ⟨τ, ok, atRoot⟩
    have sat := ctx.satisfies ok
    rw [stackInstance_fixed.mp (ctx.instance_of_solution ok)] at sat
    refine ⟨_, ?_, sat⟩
    rw [TypeAssignment.ofSlots_root, Function.comp_apply, source.ports_result, atRoot]

end ContextLayout

end Cslib.LambdaCalculus.LocallyNameless.Stlc
