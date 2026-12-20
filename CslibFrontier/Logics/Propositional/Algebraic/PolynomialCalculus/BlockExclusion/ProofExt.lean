/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import CslibFrontier.Foundations.Data.MvPolynomial.Support -- shake: keep
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Shared Polynomial Calculus proof-extension combinators

Lightweight existential extension helpers for constructing explicit Polynomial Calculus / `PCR`
refutations while simultaneously tracking `PC.IsProof`, `PC.size`, `PC.degree`, and `List.length`.
Shared by `TuranClique.lean` and `LOPDynamicDegree.lean`.
-/

public section

namespace Cslib.Logic.PL.PC.BlockExclusion

open MvPolynomial

variable {W R : Type*}

/-! ### Support cardinality and degree bounds -/

/-- Multiplying a polynomial by `X v` cannot increase its monomial support size. -/
theorem card_support_X_mul_le [CommRing R] (v : W) (p : MvPolynomial W R) :
    (X v * p).support.card ≤ p.support.card :=
  card_support_monomial_mul_le (Finsupp.single v 1) 1 p

/-- Multiplying by a scalar `C a` cannot increase monomial support size. -/
theorem card_support_C_mul_le [CommSemiring R] (a : R) (p : MvPolynomial W R) :
    (C a * p).support.card ≤ p.support.card :=
  C_apply (a := a) ▸ card_support_monomial_mul_le 0 a p

/-- Subtracting two polynomials has support size at most the sum of their support sizes. -/
theorem card_support_sub_le [CommRing R] (p q : MvPolynomial W R) :
    (p - q).support.card ≤ p.support.card + q.support.card := by
  simpa only [sub_eq_add_neg, support_neg] using card_support_add_le p (-q)

/-- Multiplying a polynomial by a list of variables cannot increase its support size. -/
theorem card_support_listProd_X_mul_le [CommSemiring R] (vs : List W) (p : MvPolynomial W R) :
    ((vs.map X).prod * p).support.card ≤ p.support.card := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact (card_support_monomial_mul_le (Finsupp.single v 1) 1 _).trans ih

/-- A list product of variables has support size at most `1`. -/
theorem card_support_listProd_X_le_one [CommRing R] (vs : List W) :
    ((vs.map X).prod : MvPolynomial W R).support.card ≤ 1 := by
  simpa only [mul_one] using
    (card_support_listProd_X_mul_le vs (1 : MvPolynomial W R)).trans
      (card_support_monomial_le_one 0 1)

/-- A finite product of variables has support size at most `1`. -/
theorem card_support_finsetProd_X_le_one [CommSemiring R] (S : Finset W) :
    (∏ v ∈ S, (X v : MvPolynomial W R)).support.card ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact card_support_monomial_le_one 0 1
  | insert v S hv ih =>
    rw [Finset.prod_insert hv]
    exact (card_support_monomial_mul_le (Finsupp.single v 1) 1 _).trans ih

/-- Total degree of a list product of variables times `p` is at most `p.totalDegree + vs.length`. -/
theorem totalDegree_listProd_X_mul_le [CommSemiring R] (vs : List W) (p : MvPolynomial W R) :
    ((vs.map X).prod * p).totalDegree ≤ p.totalDegree + vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simpa only [List.map_cons, List.prod_cons, mul_assoc, List.length_cons, Nat.add_comm 1,
      Nat.add_assoc] using totalDegree_mul_le (totalDegree_X_le (R := R) v) ih

/-- Support cardinality of a finite sum is bounded by the sum of support cardinalities. -/
theorem card_support_finsetSum_le [CommRing R] {α : Type*} (S : Finset α)
    (f : α → MvPolynomial W R) :
    (∑ a ∈ S, f a).support.card ≤ ∑ a ∈ S, (f a).support.card := by
  classical
  exact (Finset.card_le_card support_sum).trans Finset.card_biUnion_le

/-! ### Atomic `PC.IsProof` step combinators -/

variable [CommRing R]

/-- Extend `ls` with `p + q` (`p, q ∈ ls`) in 1 line. -/
theorem isProof_add_cons {F ls : List (MvPolynomial W R)} {p q : MvPolynomial W R}
    (hls : PC.IsProof F ls) (hp : p ∈ ls) (hq : q ∈ ls) :
    PC.IsProof F ((p + q) :: ls) := by
  simpa using hls.linear 1 1 hp hq

/-- Extend `ls` with `p - q` (`p, q ∈ ls`) in 1 line. -/
theorem isProof_sub_cons {F ls : List (MvPolynomial W R)} {p q : MvPolynomial W R}
    (hls : PC.IsProof F ls) (hp : p ∈ ls) (hq : q ∈ ls) :
    PC.IsProof F ((p - q) :: ls) := by
  simpa [sub_eq_add_neg] using hls.linear 1 (-1) hp hq

/-- Extend `ls` with `-p` (`p ∈ ls`) in 1 line. -/
theorem isProof_neg_cons {F ls : List (MvPolynomial W R)} {p : MvPolynomial W R}
    (hls : PC.IsProof F ls) (hp : p ∈ ls) :
    PC.IsProof F ((-p) :: ls) := by
  simpa using hls.linear (-1) 0 hp hp

/-- Extend `ls` by multiplying `p ∈ ls` sequentially by each variable in `vs : List W`.
Adds `vs.length` lines, at most `vs.length * p.support.card` monomials, and degree at most
`max (PC.degree ls) (p.totalDegree + vs.length)`. -/
theorem extend_mulList {F ls : List (MvPolynomial W R)} {p : MvPolynomial W R}
    (hls : PC.IsProof F ls) (hp : p ∈ ls) (vs : List W) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ ((vs.map X).prod * p) ∈ ls' ∧
      ls'.length = ls.length + vs.length ∧
      PC.size ls' ≤ PC.size ls + vs.length * p.support.card ∧
      PC.degree ls' ≤ max (PC.degree ls) (p.totalDegree + vs.length) := by
  induction vs with
  | nil => exact ⟨ls, List.Subset.refl _, hls, by simpa using hp, by simp, by simp, by simp⟩
  | cons v vs ih =>
    obtain ⟨ls₁, hsub₁, hpf₁, hmem₁, hlen₁, hsize₁, hdeg₁⟩ := ih
    refine ⟨(X v * ((vs.map X).prod * p)) :: ls₁, hsub₁.trans (List.subset_cons_self _ _),
      hpf₁.mulVar v hmem₁, by simp [mul_assoc], by simp [hlen₁, Nat.add_assoc], ?_, ?_⟩
    · have := (card_support_X_mul_le v _).trans (card_support_listProd_X_mul_le vs p)
      simp only [PC.size_cons, List.length_cons, Nat.add_mul, one_mul]
      omega
    · have := totalDegree_listProd_X_mul_le (v :: vs) p
      simp only [PC.degree_cons, List.map_cons, List.prod_cons, mul_assoc,
        List.length_cons] at this ⊢
      omega

/-- Generic list-fold proof extension: given a per-element extension step preserving a monotone
invariant, iterates over `xs : List α` accumulating size, length, and degree bounds cleanly. -/
theorem extend_for_list {α : Type*} {F : List (MvPolynomial W R)}
    (Q : α → List (MvPolynomial W R) → Prop)
    (hQ_mono : ∀ {a ls₁ ls₂}, ls₁ ⊆ ls₂ → Q a ls₁ → Q a ls₂)
    (c l : α → ℕ) (d : ℕ)
    (hstep : ∀ (a : α) (ls : List (MvPolynomial W R)), PC.IsProof F ls →
      ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ Q a ls' ∧
        ls'.length ≤ ls.length + l a ∧
        PC.size ls' ≤ PC.size ls + c a ∧
        PC.degree ls' ≤ max (PC.degree ls) d)
    (xs : List α) {ls₀ : List (MvPolynomial W R)} (hls₀ : PC.IsProof F ls₀) :
    ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof F ls' ∧ (∀ a ∈ xs, Q a ls') ∧
      ls'.length ≤ ls₀.length + (xs.map l).sum ∧
      PC.size ls' ≤ PC.size ls₀ + (xs.map c).sum ∧
      PC.degree ls' ≤ max (PC.degree ls₀) d := by
  induction xs generalizing ls₀ with
  | nil => exact ⟨ls₀, List.Subset.refl _, hls₀, by simp, by simp, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨ls₁, hsub₁, hpf₁, hQa, hlen₁, hsize₁, hdeg₁⟩ := hstep a ls₀ hls₀
    obtain ⟨ls₂, hsub₂, hpf₂, hQxs, hlen₂, hsize₂, hdeg₂⟩ := ih hpf₁
    exact ⟨ls₂, hsub₁.trans hsub₂, hpf₂, List.forall_mem_cons.mpr ⟨hQ_mono hsub₂ hQa, hQxs⟩,
      by grind, by grind, by omega⟩

end Cslib.Logic.PL.PC.BlockExclusion
