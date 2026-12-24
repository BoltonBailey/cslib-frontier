/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Logics.Propositional.Resolution.Interpolation
import CslibFrontier.Logics.Propositional.Resolution.SemanticDerivation

/-!
# Tests: resolution as a client of interpolation for semantic derivations

* Krajíček's first proof of Theorem 6.1: the clause bound
  `Clause.monotoneCommComplexity_setOf_eval_le` and Theorem 5.1 give an interpolant of a
  resolution refutation of `A(x, y) ∧ B(x, z)` with `s` lines, and a monotone one when the shared
  variables occur only positively in `A`, with at most `(s · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` gates
  for `t = ⌈log₂ n⌉ + 2`.
* On a seven-line refutation with two shared variables, this gives at most `57472` gates, while the
  direct construction `CNF.IsProof.exists_interpolant` gives at most `28`.
* Without shared variables (`n = 0`), task 3 is vacuously solved by `.output none` at depth `0`,
  so the clause bound `monotoneCommComplexity ≤ ⌈log₂ n⌉ + 2` holds even at `n = 0`.
-/

namespace CslibFrontierTests.ResolutionSemanticInterpolation

open Cslib Cslib.Communication Cslib.Circuits Cslib.Logic.PL Cslib.Logic.PL.SemanticDerivation

section General

variable {n : ℕ} {Y Z : Type*} [DecidableEq Y] [DecidableEq Z] {A : CNF (Fin n ⊕ Y)}
  {B : CNF (Fin n ⊕ Z)} {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}

/-- The sets of models of the clauses of `φ`. -/
private def clauseSets {V : Type*} (φ : CNF V) : Set (Set (V → Bool)) :=
  (fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ}

private theorem mem_models_clauseSets {V W : Type*} {φ : CNF (V ⊕ W)} {a : V → Bool}
    {w : W → Bool} : (a, w) ∈ Models (clauseSets φ) ↔ φ.eval (Sum.elim a w) = true := by
  simp [Models, clauseSets, CNF.eval_eq_true_iff]

private theorem isSemanticRefutation_clauseSets (h : (A.appendShared B).IsProof ls)
    (hnil : [] ∈ ls) :
    IsSemanticRefutation (initSets (clauseSets A) (clauseSets B))
      fun j : Fin ls.reverse.length => {σ | ls.reverse[j].eval σ = true} := by
  refine h.isSemanticRefutation (fun c hc => ?_) hnil
  rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
  · exact Or.inl ⟨_, ⟨d, hd, rfl⟩, Set.ext fun _ => by simp [leftCylinder]⟩
  · exact Or.inr ⟨_, ⟨d, hd, rfl⟩, Set.ext fun _ => by simp [rightCylinder]⟩

omit [DecidableEq Y] [DecidableEq Z] in
private theorem monotoneCommComplexity_clause_le (c : Clause (Fin n ⊕ (Y ⊕ Z))) :
    monotoneCommComplexity {σ | c.eval σ = true} ≤ (Nat.clog 2 n + 2 : ℕ) := by
  simpa only [Fintype.card_fin] using c.monotoneCommComplexity_setOf_eval_le

/-- **Theorem 6.1, first proof**, through Theorem 5.1. -/
private theorem exists_interpolant_semantic (h : (A.appendShared B).IsProof ls)
    (hnil : [] ∈ ls) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * (Nat.clog 2 n + 2)) + 1) * 2 ^ (2 * (Nat.clog 2 n + 2) + 1) ∧
      A.IsInterpolant B fun a => C.eval Boolean.interpretation a 0 := by
  obtain ⟨C, hsize, hU, hV⟩ :=
    (isSemanticRefutation_clauseSets h hnil).exists_circuit_of_commComplexity_le
      (t := Nat.clog 2 n + 2) fun _ =>
        (commComplexity_le_monotoneCommComplexity _).trans (monotoneCommComplexity_clause_le _)
  rw [List.length_reverse] at hsize
  exact ⟨C, hsize, fun a y hA => hU a y (mem_models_clauseSets.2 hA),
    fun a z hB => hV a z (mem_models_clauseSets.2 hB)⟩

/-- **Theorem 6.1, first proof**, the monotone case for shared variables occurring only positively
in `A`. -/
private theorem exists_monotone_interpolant_semantic
    (h : (A.appendShared B).IsProof ls) (hnil : [] ∈ ls)
    (hpos : ∀ d ∈ A, ∀ i b, (.inl i, b) ∈ d → b = true) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * (Nat.clog 2 n + 2)) + 1) * 2 ^ (2 * (Nat.clog 2 n + 2) + 1) ∧
      A.IsInterpolant B fun a => C.eval Monotone.interpretation a 0 := by
  have hmono (u u' : Fin n → Bool) (q : Y → Bool) (hu : (u, q) ∈ Models (clauseSets A))
      (hle : u ≤ u') : (u', q) ∈ Models (clauseSets A) := by
    rw [mem_models_clauseSets, CNF.eval_eq_true_iff] at hu ⊢
    intro d hd
    obtain ⟨⟨i | j, b⟩, hl, he⟩ := (Clause.eval_eq_true_iff _ _).1 (hu d hd)
    · obtain rfl := hpos d hd i b hl
      exact (Clause.eval_eq_true_iff _ _).2 ⟨_, hl, Bool.le_iff_imp.1 (hle i) he⟩
    · exact (Clause.eval_eq_true_iff _ _).2 ⟨_, hl, he⟩
  obtain ⟨C, hsize, hU, hV⟩ :=
    (isSemanticRefutation_clauseSets h hnil).exists_monotone_circuit_of_monotoneCommComplexity_le
      hmono (t := Nat.clog 2 n + 2) fun _ => monotoneCommComplexity_clause_le _
  rw [List.length_reverse] at hsize
  exact ⟨C, hsize, fun a y hA => hU a y (mem_models_clauseSets.2 hA),
    fun a z hB => hV a z (mem_models_clauseSets.2 hB)⟩

end General

/-! ### A refutation, compared with the direct construction -/

/-- `A = y ∧ (¬y ∨ x₀ ∨ x₁)`, satisfiable. -/
private def cnfA : CNF (Fin 2 ⊕ Unit) :=
  [[(.inr (), true)], [(.inr (), false), (.inl 0, true), (.inl 1, true)]]

/-- `B = ¬x₀ ∧ ¬x₁`, satisfiable, with no private variable. -/
private def cnfB : CNF (Fin 2 ⊕ Empty) :=
  [[(.inl 0, false)], [(.inl 1, false)]]

private abbrev Var := Fin 2 ⊕ (Unit ⊕ Empty)

private def cy : Clause Var := [(.inr (.inl ()), true)]

private def cyx : Clause Var := [(.inr (.inl ()), false), (.inl 0, true), (.inl 1, true)]

private def cx : Clause Var := cy.resolvent cyx (.inr (.inl ()))

private def cnx₀ : Clause Var := [(.inl 0, false)]

private def cx₁ : Clause Var := cx.resolvent cnx₀ (.inl 0)

private def cnx₁ : Clause Var := [(.inl 1, false)]

/-- A seven-line refutation of `A ∧ B`, newest line first. -/
private def refutation : List (Clause Var) :=
  [cx₁.resolvent cnx₁ (.inl 1), cnx₁, cx₁, cnx₀, cx, cyx, cy]

private theorem isProof_refutation : (cnfA.appendShared cnfB).IsProof refutation := by
  have h₁ : (cnfA.appendShared cnfB).IsProof [cy] := CNF.IsProof.nil.mem (by decide)
  have h₂ := h₁.mem (c := cyx) (by decide)
  have h₃ := h₂.resolvent (c₁ := cy) (c₂ := cyx) (.inr (.inl ())) (by decide) (by decide)
    (by decide) (by decide)
  have h₄ := h₃.mem (c := cnx₀) (by decide)
  have h₅ := h₄.resolvent (c₁ := cx) (c₂ := cnx₀) (.inl 0) (List.mem_cons_of_mem _
    List.mem_cons_self) List.mem_cons_self (by decide) (by decide)
  have h₆ := h₅.mem (c := cnx₁) (by decide)
  exact h₆.resolvent (c₁ := cx₁) (c₂ := cnx₁) (.inl 1) (List.mem_cons_of_mem _
    List.mem_cons_self) List.mem_cons_self (by decide) (by decide)

/-- The semantic route gives a monotone interpolant with at most `57472` gates. It is true at
`x = (1, 0)`, which extends to a model of `A`, and false at `x = (0, 0)`, a model of `B`. -/
example : ∃ C : Circuit Monotone.signature 2 1, C.size ≤ 57472 ∧
    C.eval Monotone.interpretation ![true, false] 0 = true ∧
    C.eval Monotone.interpretation ![false, false] 0 = false := by
  obtain ⟨C, hsize, hC⟩ :=
    exists_monotone_interpolant_semantic isProof_refutation (by decide) (by decide)
  exact ⟨C, hsize.trans (by decide), hC.1 ![true, false] (fun _ => true) (by decide),
    hC.2 ![false, false] Empty.elim (by decide)⟩

/-- The general semantic route has the same bound; the direct construction of
`CNF.IsProof.exists_interpolant` gives `4 · 7 = 28` gates. -/
example : (∃ C : Circuit Boolean.signature 2 1, C.size ≤ 57472 ∧
      cnfA.IsInterpolant cnfB fun a => C.eval Boolean.interpretation a 0) ∧
    ∃ C : Circuit Boolean.signature 2 1, C.size ≤ 28 ∧
      cnfA.IsInterpolant cnfB fun a => C.eval Boolean.interpretation a 0 := by
  obtain ⟨C, hsize, hC⟩ := exists_interpolant_semantic isProof_refutation (by decide)
  exact ⟨⟨C, hsize.trans (by decide), hC⟩, isProof_refutation.exists_interpolant (by decide)⟩

/-- With no shared variable (`X = Empty`), task 3 is vacuously solved by `.output none` at depth
`0`, so every clause satisfies the `n = 0` bound `commComplexity ≤ monotoneCommComplexity ≤ 2`. -/
example (c : Clause (Empty ⊕ (Unit ⊕ Unit))) :
    commComplexity {σ | c.eval σ = true} ≤ 2 ∧
    monotoneCommComplexity {σ | c.eval σ = true} ≤ 2 := by
  have hm : monotoneCommComplexity {σ | c.eval σ = true} ≤ 2 := by
    simpa using c.monotoneCommComplexity_setOf_eval_le
  exact ⟨(commComplexity_le_monotoneCommComplexity _).trans hm, hm⟩

end CslibFrontierTests.ResolutionSemanticInterpolation
