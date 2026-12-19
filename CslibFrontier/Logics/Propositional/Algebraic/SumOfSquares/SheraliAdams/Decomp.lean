/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Internal Sherali–Adams polynomial decomposition calculus for CNFs

Shared internal scaffolding (`SheraliAdams.Decomp` and its algebraic closure combinators) imported
privately by `SheraliAdams.Completeness`, `SheraliAdams.Resolution`, and `SheraliAdams.Pigeonhole`,
and never re-exported by the public `SheraliAdams` barrel.
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open MvPolynomial Finset SOS.Psatz

variable {σ R : Type*} [CommRing R] [LinearOrder R] [DecidableEq σ]

/-- Representation of a polynomial modulo `booleanAxioms` and Sherali–Adams terms of `φ` within
degree `d`. -/
def Decomp (φ : CNF σ) (d : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∃ (eqTerms : List (MvPolynomial σ R × MvPolynomial σ R)) (terms : List (Term σ R)),
    (∀ e ∈ eqTerms, e.2 ∈ booleanAxioms σ R ∧ (e.1 * e.2).totalDegree ≤ d) ∧
    (∀ t ∈ terms, (∀ f ∈ t.factor, f ∈ cnfIneqs φ) ∧ 0 ≤ t.weight ∧ t.degree ≤ d) ∧
    (eqTerms.map fun e => e.1 * e.2).sum + (terms.map Term.toPoly).sum = p

/-- Zero belongs to `Decomp φ d`. -/
theorem decomp_zero (φ : CNF σ) (d : ℕ) : Decomp (R := R) φ d 0 :=
  ⟨[], [], by simp, by simp, by simp⟩

/-- `Decomp φ d` is closed under addition. -/
theorem decomp_add {φ : CNF σ} {d : ℕ} {p q : MvPolynomial σ R}
    (hp : Decomp (R := R) φ d p) (hq : Decomp (R := R) φ d q) :
    Decomp (R := R) φ d (p + q) := by
  obtain ⟨e₁, t₁, he₁, ht₁, hsum₁⟩ := hp
  obtain ⟨e₂, t₂, he₂, ht₂, hsum₂⟩ := hq
  refine ⟨e₁ ++ e₂, t₁ ++ t₂,
    fun e he => (List.mem_append.1 he).elim (he₁ e) (he₂ e),
    fun t ht => (List.mem_append.1 ht).elim (ht₁ t) (ht₂ t), ?_⟩
  simp only [List.map_append, List.sum_append]
  linear_combination hsum₁ + hsum₂

/-- `Decomp φ d` is closed under finite sums. -/
theorem decomp_sum {ι : Type*} {φ : CNF σ} {d : ℕ} (s : Finset ι)
    (p : ι → MvPolynomial σ R) (hp : ∀ i ∈ s, Decomp (R := R) φ d (p i)) :
    Decomp (R := R) φ d (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using decomp_zero φ d
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact decomp_add (hp a (mem_insert_self a s)) (ih fun i hi => hp i (mem_insert_of_mem hi))

/-- A decomposition of `-1` witnesses a degree-`d` static Sherali–Adams refutation of `φ`. -/
theorem decomp_of_neg_one {φ : CNF σ} {d : ℕ} (h : Decomp (R := R) φ d (-1)) :
    RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d := by
  obtain ⟨eqT, terms, he, ht, hsum⟩ := h
  exact RefutableInDegree.of_list eqT terms (fun p hp => (he p hp).1)
    (fun p hp => (he p hp).2) (fun t ht' f hf => (ht t ht').1 f hf)
    (fun t ht' => (ht t ht').2.1) (fun t ht' => (ht t ht').2.2) hsum

/-- Any degree-`≤ d` multiple of a Boolean axiom `X v ^ 2 - X v` belongs to `Decomp φ d`. -/
theorem decomp_eqTerm {φ : CNF σ} {d : ℕ} (h : MvPolynomial σ R) (v : σ)
    (hd : (h * (X v ^ 2 - X v)).totalDegree ≤ d) :
    Decomp (R := R) φ d (h * (X v ^ 2 - X v)) :=
  ⟨[(h, X v ^ 2 - X v)], [], by simp [X_sq_sub_X_mem_booleanAxioms v, hd], by simp, by simp⟩

/-- A single unit-weight Sherali–Adams term `juntaPoly pos neg * factor.elim 1 id` within
degree `d` belongs to `Decomp φ d`. -/
theorem decomp_juntaPoly_factor [IsOrderedRing R] {φ : CNF σ} {d : ℕ}
    {pos neg : Finset σ} (hdisj : Disjoint pos neg)
    (factor : Option (MvPolynomial σ R)) (hf : ∀ f ∈ factor, f ∈ cnfIneqs φ)
    (hdeg : #pos + #neg + factor.elim 0 MvPolynomial.totalDegree ≤ d) :
    Decomp (R := R) φ d (juntaPoly pos neg * factor.elim 1 id) :=
  ⟨[], [⟨pos, neg, hdisj, factor, 1⟩], by simp,
    fun _ ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      exact ⟨hf, zero_le_one, by simpa [Term.degree_def] using hdeg⟩,
    by simp [Term.toPoly_def]⟩

end Cslib.Logic.PL.SheraliAdams
