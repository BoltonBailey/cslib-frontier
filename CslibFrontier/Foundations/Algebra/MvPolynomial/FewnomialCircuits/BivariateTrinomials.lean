/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.BetaTrinomial
import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.RolleBounds
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp `≤ 5` Positive-Zero Bound for Bivariate Real-Exponent Trinomial Systems

This module proves that any pair of real-exponent trinomials in two positive variables
`(x₀, x₁) ∈ ℝ_{>0}^2` has at most `5` Jacobian-nondegenerate common zeros, independent of all
exponents.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.bivariateTrinomialEval`: evaluation of a bivariate real-exponent
  trinomial on `ℝ_{>0}^2`.
* `Cslib.ForMathlib.MvPolynomial.bivariateTrinomialJacDet`: formal Jacobian determinant of a pair
  of bivariate real-exponent trinomials on `ℝ_{>0}^2`.
* `Cslib.ForMathlib.MvPolynomial.bivariateTrinomialNondegPosZeros`: set of strictly positive
  Jacobian-nondegenerate common zeros of a pair of bivariate real-exponent trinomials.

## Main results

* `Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_bivariateTrinomials_le`: sharp `≤ 5`
  nondegenerate positive zero bound for bivariate real-exponent trinomial systems in `ℝ_{>0}^2`.

## Implementation notes

Passing to logarithmic coordinates `(u₀, u₁) = (log (x 0), log (x 1))` converts the system to two
bivariate exponential trinomials (`expTrin`) with Jacobian determinant `detLogJac`. After moving an
active monomial of the first equation to index `0`:

* **Case 1 (degenerate exponent triangle or vanishing trailing coefficient):** the first equation
  factors along a 1D direction `(v₀, v₁)` into an exponential trinomial with at most `2` roots, and
  each orthogonal fiber carries at most `2` nondegenerate roots of the second equation, giving at
  most `2 * 2 = 4 ≤ 5` solutions (`ncard_logZeros_case1_le`).
* **Case 2 (nondegenerate exponent triangle and all coefficients nonzero):** after permuting the
  minority-sign term to index `0`, the zero locus of the first equation is parametrized smoothly on
  `(0, 1)` by `(φ₀(w), φ₁(w))`, substituting into the second equation to produce an
  identically-nonzero Beta trinomial bounded by `≤ 5` via `ncard_zeros_betaTrinomial_le`
  (`ncard_logZeros_case2_le`).

## References

* T.-Y. Li, J. M. Rojas, and X. Wang, *Discrete Comput. Geom.* 30 (2003), 379-414
  (arXiv:math/0212178, Theorem 1 p. 2, Lemma 2 p. 11, pp. 13-16).
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open Finset
open scoped BigOperators

/-- Evaluation of a 3-term bivariate real-exponent trinomial on `Fin 2 → ℝ`. -/
noncomputable abbrev bivariateTrinomialEval (c a b : Fin 3 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ j : Fin 3, c j * (x 0) ^ (a j) * (x 1) ^ (b j)

/-- Formal Jacobian determinant on `ℝ_{>0}^2` of a pair of bivariate real-exponent trinomials. -/
noncomputable abbrev bivariateTrinomialJacDet (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  (∑ j, c₀ j * a₀ j * (x 0)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
    (∑ j, c₁ j * b₁ j * (x 1)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)) -
  (∑ j, c₀ j * b₀ j * (x 1)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
    (∑ j, c₁ j * a₁ j * (x 0)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j))

/-- Strictly positive Jacobian-nondegenerate common zero set of a pair of bivariate real-exponent
trinomials. -/
noncomputable abbrev bivariateTrinomialNondegPosZeros (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ) :
    Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧
    bivariateTrinomialEval c₀ a₀ b₀ x = 0 ∧
    bivariateTrinomialEval c₁ a₁ b₁ x = 0 ∧
    bivariateTrinomialJacDet c₀ a₀ b₀ c₁ a₁ b₁ x ≠ 0}

/-! ### Univariate exponential trinomials and fiber counting -/

section ExpTrinomialAndFibers

private lemma finite_ncard_of_injOn {α β : Type*} {s : Set α} {t : Set β} {k : ℕ}
    (f : α → β) (hmap : ∀ x ∈ s, f x ∈ t) (hinj : Set.InjOn f s)
    (htf : t.Finite) (htc : t.ncard ≤ k) :
    s.Finite ∧ s.ncard ≤ k :=
  ⟨htf.finite_of_encard_le (Set.encard_le_encard_of_injOn hmap hinj),
    (Set.ncard_le_ncard_of_injOn f hmap hinj htf).trans htc⟩

private lemma ncard_zeros_expTrinomial_of_deriv_ne_le (γ μ : Fin 3 → ℝ) {t₀ : ℝ}
    (ht₀ : ∑ j : Fin 3, γ j * Real.exp (μ j * t₀) = 0)
    (hd₀ : ∑ j : Fin 3, γ j * μ j * Real.exp (μ j * t₀) ≠ 0) :
    {t : ℝ | ∑ j : Fin 3, γ j * Real.exp (μ j * t) = 0}.Finite ∧
      {t : ℝ | ∑ j : Fin 3, γ j * Real.exp (μ j * t) = 0}.ncard ≤ 2 := by
  let p₁ := μ 1 - μ 0
  let p₂ := μ 2 - μ 0
  let h₁ := fun t : ℝ => γ 0 + γ 1 * Real.exp (p₁ * t) + γ 2 * Real.exp (p₂ * t)
  let A₁ := γ 1 * p₁
  let B₁ := γ 2 * p₂
  let h₁' := fun t : ℝ => A₁ * Real.exp (p₁ * t) + B₁ * Real.exp (p₂ * t)
  have hexp_shift : ∀ (α β t : ℝ),
      Real.exp (α * t) * Real.exp ((β - α) * t) = Real.exp (β * t) := fun α β t => by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfac : ∀ t : ℝ, ∑ j : Fin 3, γ j * Real.exp (μ j * t) =
      Real.exp (μ 0 * t) * h₁ t := by
    intro t
    rw [Fin.sum_univ_three]
    dsimp only [h₁, p₁, p₂]
    calc
      γ 0 * Real.exp (μ 0 * t) + γ 1 * Real.exp (μ 1 * t) + γ 2 * Real.exp (μ 2 * t)
          = γ 0 * Real.exp (μ 0 * t) +
            γ 1 * (Real.exp (μ 0 * t) * Real.exp ((μ 1 - μ 0) * t)) +
            γ 2 * (Real.exp (μ 0 * t) * Real.exp ((μ 2 - μ 0) * t)) := by
          rw [hexp_shift (μ 0) (μ 1) t, hexp_shift (μ 0) (μ 2) t]
      _ = Real.exp (μ 0 * t) *
          (γ 0 + γ 1 * Real.exp ((μ 1 - μ 0) * t) + γ 2 * Real.exp ((μ 2 - μ 0) * t)) := by ring
  have hd_h₁ : ∀ t : ℝ, HasDerivAt h₁ (h₁' t) t := by
    intro t
    have hd1 := (((hasDerivAt_id' t).const_mul p₁).exp).const_mul (γ 1)
    have hd2 := (((hasDerivAt_id' t).const_mul p₂).exp).const_mul (γ 2)
    convert (hd1.const_add (γ 0)).fun_add hd2 using 1
    dsimp only [h₁', A₁, B₁]
    ring
  have hh₁'_ne : h₁' t₀ ≠ 0 := by
    intro hh₁'0
    apply hd₀
    have hid : ∑ j : Fin 3, γ j * μ j * Real.exp (μ j * t₀) =
        μ 0 * (∑ j : Fin 3, γ j * Real.exp (μ j * t₀)) + Real.exp (μ 0 * t₀) * h₁' t₀ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [h₁', A₁, B₁, p₁, p₂]
      calc
        γ 0 * μ 0 * Real.exp (μ 0 * t₀) + γ 1 * μ 1 * Real.exp (μ 1 * t₀) +
            γ 2 * μ 2 * Real.exp (μ 2 * t₀)
            = γ 0 * μ 0 * Real.exp (μ 0 * t₀) +
              γ 1 * μ 1 * (Real.exp (μ 0 * t₀) * Real.exp ((μ 1 - μ 0) * t₀)) +
              γ 2 * μ 2 * (Real.exp (μ 0 * t₀) * Real.exp ((μ 2 - μ 0) * t₀)) := by
          rw [hexp_shift (μ 0) (μ 1) t₀, hexp_shift (μ 0) (μ 2) t₀]
        _ = μ 0 * (γ 0 * Real.exp (μ 0 * t₀) +
              γ 1 * (Real.exp (μ 0 * t₀) * Real.exp ((μ 1 - μ 0) * t₀)) +
              γ 2 * (Real.exp (μ 0 * t₀) * Real.exp ((μ 2 - μ 0) * t₀))) +
            Real.exp (μ 0 * t₀) * (γ 1 * (μ 1 - μ 0) * Real.exp ((μ 1 - μ 0) * t₀) +
              γ 2 * (μ 2 - μ 0) * Real.exp ((μ 2 - μ 0) * t₀)) := by ring
        _ = μ 0 * (γ 0 * Real.exp (μ 0 * t₀) + γ 1 * Real.exp (μ 1 * t₀) +
              γ 2 * Real.exp (μ 2 * t₀)) +
            Real.exp (μ 0 * t₀) * (γ 1 * (μ 1 - μ 0) * Real.exp ((μ 1 - μ 0) * t₀) +
              γ 2 * (μ 2 - μ 0) * Real.exp ((μ 2 - μ 0) * t₀)) := by
          rw [hexp_shift (μ 0) (μ 1) t₀, hexp_shift (μ 0) (μ 2) t₀]
    rw [hid, ht₀, hh₁'0, mul_zero, mul_zero, add_zero]
  -- Bound zeros of `h₁'` by `≤ 1` via a second exponential factorization and Rolle's theorem.
  let r := p₂ - p₁
  let g := fun t : ℝ => A₁ + B₁ * Real.exp (r * t)
  have hh₁'_fac : ∀ t : ℝ, h₁' t = Real.exp (p₁ * t) * g t := by
    intro t
    dsimp only [h₁', g, r]
    calc
      A₁ * Real.exp (p₁ * t) + B₁ * Real.exp (p₂ * t)
          = A₁ * Real.exp (p₁ * t) + B₁ * (Real.exp (p₁ * t) * Real.exp ((p₂ - p₁) * t)) := by
        rw [hexp_shift p₁ p₂ t]
      _ = Real.exp (p₁ * t) * (A₁ + B₁ * Real.exp ((p₂ - p₁) * t)) := by ring
  have hg_t₀ : g t₀ ≠ 0 := fun hg0 => hh₁'_ne (by rw [hh₁'_fac t₀, hg0, mul_zero])
  have hbd_h₁' : {t ∈ (Set.univ : Set ℝ) | h₁' t = 0}.Finite ∧
      {t ∈ (Set.univ : Set ℝ) | h₁' t = 0}.ncard ≤ 1 := by
    have hsub_g : {t ∈ (Set.univ : Set ℝ) | h₁' t = 0} ⊆
        {t ∈ (Set.univ : Set ℝ) | g t = 0} := by
      rintro t ⟨_, hz⟩
      rw [hh₁'_fac t, mul_eq_zero] at hz
      exact ⟨trivial, hz.resolve_left (Real.exp_ne_zero _)⟩
    rcases eq_or_ne (B₁ * r) 0 with hBr | hBr
    · have hemp : {t ∈ (Set.univ : Set ℝ) | g t = 0} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
        intro hgt
        apply hg_t₀
        dsimp only [g] at hgt ⊢
        rcases mul_eq_zero.mp hBr with hB0 | hr0
        · rw [hB0, zero_mul] at hgt ⊢
          exact hgt
        · rw [hr0, zero_mul] at hgt ⊢
          exact hgt
      exact finite_ncard_subset_le hsub_g (hemp ▸ Set.finite_empty) (by
        rw [hemp, Set.ncard_empty]
        exact Nat.zero_le 1)
    · let g' := fun t : ℝ => B₁ * r * Real.exp (r * t)
      have hdg : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt g (g' t) t := by
        intro t _
        have hd := ((((hasDerivAt_id' t).const_mul r).exp).const_mul B₁).const_add A₁
        convert hd using 1
        dsimp only [g']
        ring
      have hg'_emp : {t ∈ (Set.univ : Set ℝ) | g' t = 0} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
        exact mul_ne_zero hBr (Real.exp_ne_zero _)
      rcases rolle_zeros_le_succ (k := 0) Set.ordConnected_univ hdg (hg'_emp ▸ Set.finite_empty)
        (by rw [hg'_emp, Set.ncard_empty]) with ⟨hgf, hgc⟩
      exact finite_ncard_subset_le hsub_g hgf hgc
  rcases rolle_zeros_le_succ Set.ordConnected_univ (fun t _ => hd_h₁ t) hbd_h₁'.1 hbd_h₁'.2
    with ⟨hh₁f, hh₁c⟩
  refine finite_ncard_subset_le ?_ hh₁f hh₁c
  intro t ht
  rw [Set.mem_ofPred_eq, hfac t, mul_eq_zero] at ht
  exact ⟨trivial, ht.resolve_left (Real.exp_ne_zero _)⟩

private lemma finite_ncard_fst_fibers_aux (W : Set (ℝ × ℝ)) (k : ℕ) :
    ∀ (S : Set ℝ), S.Finite →
      (∀ s ∈ S, {τ : ℝ | (s, τ) ∈ W}.Finite ∧ {τ : ℝ | (s, τ) ∈ W}.ncard ≤ k) →
      {p ∈ W | p.fst ∈ S}.Finite ∧ {p ∈ W | p.fst ∈ S}.ncard ≤ S.ncard * k := by
  intro S hSf
  induction S, hSf using Set.Finite.induction_on with
  | empty =>
    intro _
    have hemp : {p ∈ W | p.fst ∈ (∅ : Set ℝ)} = ∅ := by
      ext p
      simp
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩
  | @insert a t hat ht ih =>
    intro hfib
    have hsub : {p ∈ W | p.fst ∈ insert a t} ⊆
        {p ∈ W | p.fst = a} ∪ {p ∈ W | p.fst ∈ t} := by
      rintro p ⟨hpW, hpfst⟩
      rcases Set.mem_insert_iff.mp hpfst with hpa | hpt
      · exact Or.inl ⟨hpW, hpa⟩
      · exact Or.inr ⟨hpW, hpt⟩
    rcases hfib a (Set.mem_insert a t) with ⟨hfaf, hfac⟩
    rcases finite_ncard_of_injOn (s := {p ∈ W | p.fst = a}) Prod.snd
      (fun ⟨_, _⟩ ⟨hpW, h1⟩ => h1 ▸ hpW)
      (fun ⟨_, _⟩ ⟨_, h1⟩ ⟨_, _⟩ ⟨_, h2⟩ hτ => Prod.ext (h1.trans h2.symm) hτ)
      hfaf hfac with ⟨hbd_af, hbd_ac⟩
    rcases ih (fun s hs => hfib s (Set.mem_insert_of_mem a hs)) with ⟨hbd_tf, hbd_tc⟩
    rcases finite_ncard_union_le hbd_af hbd_ac hbd_tf hbd_tc with ⟨huf, huc⟩
    rcases finite_ncard_subset_le hsub huf huc with ⟨hf, hc⟩
    rw [Set.ncard_insert_of_notMem hat ht]
    exact ⟨hf, by nlinarith⟩

private lemma finite_ncard_fst_fibers_le {W : Set (ℝ × ℝ)} {S₀ : Set ℝ} {m k : ℕ}
    (hS₀f : S₀.Finite) (hS₀c : S₀.ncard ≤ m)
    (hfst : ∀ p ∈ W, p.fst ∈ S₀)
    (hfib : ∀ s ∈ S₀, {τ : ℝ | (s, τ) ∈ W}.Finite ∧ {τ : ℝ | (s, τ) ∈ W}.ncard ≤ k) :
    W.Finite ∧ W.ncard ≤ m * k := by
  rcases finite_ncard_fst_fibers_aux W k S₀ hS₀f hfib with ⟨hf, hc⟩
  have hsub : W ⊆ {p ∈ W | p.fst ∈ S₀} := fun p hp => ⟨hp, hfst p hp⟩
  exact finite_ncard_subset_le hsub hf (hc.trans (Nat.mul_le_mul_right k hS₀c))

end ExpTrinomialAndFibers

/-! ### Logarithmic-coordinate exponential trinomials and Jacobian determinant -/

section LogCoordinates

private noncomputable def expTrin (c a b : Fin 3 → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  ∑ j : Fin 3, c j * Real.exp (a j * u₀ + b j * u₁)

private noncomputable def d0ExpTrin (c a b : Fin 3 → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  ∑ j : Fin 3, c j * a j * Real.exp (a j * u₀ + b j * u₁)

private noncomputable def d1ExpTrin (c a b : Fin 3 → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  ∑ j : Fin 3, c j * b j * Real.exp (a j * u₀ + b j * u₁)

private noncomputable def detLogJac (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  d0ExpTrin c₀ a₀ b₀ u₀ u₁ * d1ExpTrin c₁ a₁ b₁ u₀ u₁ -
    d1ExpTrin c₀ a₀ b₀ u₀ u₁ * d0ExpTrin c₁ a₁ b₁ u₀ u₁

private noncomputable def logZeroSet (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | expTrin c₀ a₀ b₀ u.fst u.snd = 0 ∧
    expTrin c₁ a₁ b₁ u.fst u.snd = 0 ∧
    detLogJac c₀ a₀ b₀ c₁ a₁ b₁ u.fst u.snd ≠ 0}

private lemma logZeroSet_perm0 (σ : Equiv.Perm (Fin 3)) (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ) :
    logZeroSet (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) c₁ a₁ b₁ =
      logZeroSet c₀ a₀ b₀ c₁ a₁ b₁ := by
  ext ⟨u₀, u₁⟩
  have he : expTrin (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) u₀ u₁ =
      expTrin c₀ a₀ b₀ u₀ u₁ :=
    Equiv.sum_comp σ (fun j => c₀ j * Real.exp (a₀ j * u₀ + b₀ j * u₁))
  have hd0 : d0ExpTrin (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) u₀ u₁ =
      d0ExpTrin c₀ a₀ b₀ u₀ u₁ :=
    Equiv.sum_comp σ (fun j => c₀ j * a₀ j * Real.exp (a₀ j * u₀ + b₀ j * u₁))
  have hd1 : d1ExpTrin (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) u₀ u₁ =
      d1ExpTrin c₀ a₀ b₀ u₀ u₁ :=
    Equiv.sum_comp σ (fun j => c₀ j * b₀ j * Real.exp (a₀ j * u₀ + b₀ j * u₁))
  simp only [logZeroSet, Set.mem_ofPred_eq, detLogJac, he, hd0, hd1]

private lemma hasDerivAt_expTrin_comp (c a b : Fin 3 → ℝ) {φ₀ φ₁ : ℝ → ℝ} {φ₀' φ₁' t : ℝ}
    (hd0 : HasDerivAt φ₀ φ₀' t) (hd1 : HasDerivAt φ₁ φ₁' t) :
    HasDerivAt (fun s => expTrin c a b (φ₀ s) (φ₁ s))
      (d0ExpTrin c a b (φ₀ t) (φ₁ t) * φ₀' + d1ExpTrin c a b (φ₀ t) (φ₁ t) * φ₁') t := by
  have hterm : ∀ j : Fin 3, HasDerivAt
      (fun s => c j * Real.exp (a j * φ₀ s + b j * φ₁ s))
      (c j * (Real.exp (a j * φ₀ t + b j * φ₁ t) * (a j * φ₀' + b j * φ₁'))) t := fun j =>
    (((hd0.const_mul (a j)).fun_add (hd1.const_mul (b j))).exp).const_mul (c j)
  have heq : (fun s => expTrin c a b (φ₀ s) (φ₁ s)) = fun s =>
      c 0 * Real.exp (a 0 * φ₀ s + b 0 * φ₁ s) +
        c 1 * Real.exp (a 1 * φ₀ s + b 1 * φ₁ s) +
        c 2 * Real.exp (a 2 * φ₀ s + b 2 * φ₁ s) := by
    ext s
    simp only [expTrin, Fin.sum_univ_three]
  rw [heq]
  convert ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2) using 1
  simp only [d0ExpTrin, d1ExpTrin, Fin.sum_univ_three]
  ring

private lemma det_eq_zero_of_common_ker {d₀₀ d₀₁ d₁₀ d₁₁ v₀ v₁ : ℝ}
    (hk0 : d₀₀ * v₀ + d₀₁ * v₁ = 0) (hk1 : d₁₀ * v₀ + d₁₁ * v₁ = 0)
    (hv : v₀ ≠ 0 ∨ v₁ ≠ 0) : d₀₀ * d₁₁ - d₀₁ * d₁₀ = 0 := by
  rcases hv with hv0 | hv1
  · have hmul : (d₀₀ * d₁₁ - d₀₁ * d₁₀) * v₀ =
        (d₀₀ * v₀ + d₀₁ * v₁) * d₁₁ - (d₁₀ * v₀ + d₁₁ * v₁) * d₀₁ := by ring
    rw [hk0, hk1, zero_mul, zero_mul, sub_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hv0
  · have hmul : (d₀₀ * d₁₁ - d₀₁ * d₁₀) * v₁ =
        (d₁₀ * v₀ + d₁₁ * v₁) * d₀₀ - (d₀₀ * v₀ + d₀₁ * v₁) * d₁₀ := by ring
    rw [hk0, hk1, zero_mul, zero_mul, sub_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hv1

private lemma deriv_eq_zero_of_eq_zero_on_Ioo {F : ℝ → ℝ} {f' w₀ : ℝ}
    (hw₀0 : 0 < w₀) (hw₀1 : w₀ < 1)
    (hd : HasDerivAt F f' w₀) (hz : ∀ w ∈ Set.Ioo (0 : ℝ) 1, F w = 0) : f' = 0 := by
  have hev : F =ᶠ[nhds w₀] fun _ : ℝ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hw₀0 hw₀1) hz
  exact hd.unique ((hasDerivAt_const w₀ (0 : ℝ)).congr_of_eventuallyEq hev)

private lemma exp_linear_shift (a₀ b₀ a₁ b₁ u₀ u₁ : ℝ) :
    Real.exp (a₀ * u₀ + b₀ * u₁) * Real.exp ((a₁ - a₀) * u₀ + (b₁ - b₀) * u₁) =
      Real.exp (a₁ * u₀ + b₁ * u₁) := by
  rw [← Real.exp_add]
  congr 1
  ring

end LogCoordinates

/-! ### Case 1 (rank-1 / degenerate first trinomial) and Case 2 (rank-2 first trinomial) -/

section BivariateCases

variable (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ)

private lemma ncard_logZeros_case1_le
    (hdeg : c₀ 1 = 0 ∨ c₀ 2 = 0 ∨
      (a₀ 1 - a₀ 0) * (b₀ 2 - b₀ 0) - (a₀ 2 - a₀ 0) * (b₀ 1 - b₀ 0) = 0)
    (hneZ : (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Nonempty) :
    (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Finite ∧ (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).ncard ≤ 5 := by
  let α₁ := a₀ 1 - a₀ 0
  let β₁ := b₀ 1 - b₀ 0
  let α₂ := a₀ 2 - a₀ 0
  let β₂ := b₀ 2 - b₀ 0
  obtain ⟨⟨u₀₀, u₀₁⟩, hu₀_f0, hu₀_f1, hu₀_det⟩ := hneZ
  -- Phase 1: extract a nonzero direction `(v₀, v₁)` along which the first trinomial varies.
  have h_has_dir : (c₀ 1 ≠ 0 ∧ (α₁ ≠ 0 ∨ β₁ ≠ 0)) ∨ (c₀ 2 ≠ 0 ∧ (α₂ ≠ 0 ∨ β₂ ≠ 0)) := by
    by_contra! hnone
    rcases hnone with ⟨h1, h2⟩
    have h1_c : c₀ 1 = 0 ∨ (a₀ 1 = a₀ 0 ∧ b₀ 1 = b₀ 0) := by
      by_cases hc1 : c₀ 1 = 0
      · exact Or.inl hc1
      · obtain ⟨ha, hb⟩ := h1 hc1
        exact Or.inr ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
    have h2_c : c₀ 2 = 0 ∨ (a₀ 2 = a₀ 0 ∧ b₀ 2 = b₀ 0) := by
      by_cases hc2 : c₀ 2 = 0
      · exact Or.inl hc2
      · obtain ⟨ha, hb⟩ := h2 hc2
        exact Or.inr ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
    have hd0_eq : d0ExpTrin c₀ a₀ b₀ u₀₀ u₀₁ = a₀ 0 * expTrin c₀ a₀ b₀ u₀₀ u₀₁ := by
      simp only [d0ExpTrin, expTrin, Fin.sum_univ_three]
      rcases h1_c with hc1 | ⟨ha1, hb1⟩ <;> rcases h2_c with hc2 | ⟨ha2, hb2⟩
      · simp only [hc1, hc2, zero_mul, add_zero]
        ring
      · simp only [hc1, zero_mul, add_zero, ha2, hb2]
        ring
      · simp only [hc2, zero_mul, add_zero, ha1, hb1]
        ring
      · simp only [ha1, hb1, ha2, hb2]
        ring
    have hd1_eq : d1ExpTrin c₀ a₀ b₀ u₀₀ u₀₁ = b₀ 0 * expTrin c₀ a₀ b₀ u₀₀ u₀₁ := by
      simp only [d1ExpTrin, expTrin, Fin.sum_univ_three]
      rcases h1_c with hc1 | ⟨ha1, hb1⟩ <;> rcases h2_c with hc2 | ⟨ha2, hb2⟩
      · simp only [hc1, hc2, zero_mul, add_zero]
        ring
      · simp only [hc1, zero_mul, add_zero, ha2, hb2]
        ring
      · simp only [hc2, zero_mul, add_zero, ha1, hb1]
        ring
      · simp only [ha1, hb1, ha2, hb2]
        ring
    apply hu₀_det
    simp only [detLogJac, hd0_eq, hd1_eq, hu₀_f0, mul_zero, zero_mul, sub_self]
  have hex_dir : ∃ v₀ v₁ lam₁ lam₂ : ℝ, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧
      (∀ u₀ u₁ : ℝ, c₀ 1 * Real.exp (α₁ * u₀ + β₁ * u₁) =
        c₀ 1 * Real.exp (lam₁ * (v₀ * u₀ + v₁ * u₁))) ∧
      (∀ u₀ u₁ : ℝ, c₀ 2 * Real.exp (α₂ * u₀ + β₂ * u₁) =
        c₀ 2 * Real.exp (lam₂ * (v₀ * u₀ + v₁ * u₁))) := by
    by_cases h1 : c₀ 1 ≠ 0 ∧ (α₁ ≠ 0 ∨ β₁ ≠ 0)
    · rcases h1 with ⟨hc1, hαβ1⟩
      rcases eq_or_ne (c₀ 2) 0 with hc2 | hc2
      · refine ⟨α₁, β₁, 1, 0, hαβ1, fun _ _ => by rw [one_mul], fun _ _ => ?_⟩
        rw [hc2, zero_mul, zero_mul]
      · have hδ0 : α₁ * β₂ - α₂ * β₁ = 0 := (hdeg.resolve_left hc1).resolve_left hc2
        let lam₂ : ℝ := if α₁ ≠ 0 then α₂ / α₁ else β₂ / β₁
        have hlam₂ : α₂ = lam₂ * α₁ ∧ β₂ = lam₂ * β₁ := by
          rcases eq_or_ne α₁ 0 with hα1 | hα1
          · have hβ1 : β₁ ≠ 0 := hαβ1.resolve_left (not_not.mpr hα1)
            have hα2 : α₂ = 0 := by
              have hq : 0 * β₂ - α₂ * β₁ = 0 := by simpa only [hα1] using hδ0
              exact (mul_eq_zero.mp (by linarith)).resolve_right hβ1
            refine ⟨by simp [hα1, hα2], ?_⟩
            simp only [lam₂, hα1, ne_eq, not_true_eq_false, ↓reduceIte]
            exact (div_mul_cancel₀ β₂ hβ1).symm
          · simp only [lam₂, hα1, ne_eq, not_false_eq_true, ↓reduceIte]
            refine ⟨(div_mul_cancel₀ α₂ hα1).symm, ?_⟩
            have hq : α₁ * β₂ = α₂ * β₁ := sub_eq_zero.mp hδ0
            calc
              β₂ = (α₁ * β₂) / α₁ := (mul_div_cancel_left₀ β₂ hα1).symm
              _ = (α₂ * β₁) / α₁ := by rw [hq]
              _ = α₂ / α₁ * β₁ := by ring
        refine ⟨α₁, β₁, 1, lam₂, hαβ1, fun _ _ => by rw [one_mul], fun _ _ => ?_⟩
        congr 2
        rw [hlam₂.1, hlam₂.2]
        ring
    · rcases h_has_dir.resolve_left h1 with ⟨_, hαβ2⟩
      refine ⟨α₂, β₂, 0, 1, hαβ2, fun _ _ => ?_, fun _ _ => by rw [one_mul]⟩
      rcases eq_or_ne (c₀ 1) 0 with hc1 | hc1
      · rw [hc1, zero_mul, zero_mul]
      · have h00 : α₁ = 0 ∧ β₁ = 0 := by
          by_contra hne0
          exact h1 ⟨hc1, by tauto⟩
        rw [h00.1, h00.2]
        simp only [zero_mul, add_zero]
  obtain ⟨v₀, v₁, lam₁, lam₂, hv_ne, hterm1, hterm2⟩ := hex_dir
  -- Phase 2: rotate to orthogonal coordinates `(s, τ) = (v₀ u₀ + v₁ u₁, -v₁ u₀ + v₀ u₁)`.
  let μ₀ : Fin 3 → ℝ
    | 0 => 0
    | 1 => lam₁
    | 2 => lam₂
  let g₀ := fun s : ℝ => ∑ j : Fin 3, c₀ j * Real.exp (μ₀ j * s)
  have hexp0_fac : ∀ u₀ u₁ : ℝ, expTrin c₀ a₀ b₀ u₀ u₁ =
      Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * g₀ (v₀ * u₀ + v₁ * u₁) := by
    intro u₀ u₁
    simp only [expTrin, g₀, Fin.sum_univ_three, μ₀, zero_mul, Real.exp_zero, mul_one]
    have ht1 := hterm1 u₀ u₁
    have ht2 := hterm2 u₀ u₁
    calc
      c₀ 0 * Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) + c₀ 1 * Real.exp (a₀ 1 * u₀ + b₀ 1 * u₁) +
          c₀ 2 * Real.exp (a₀ 2 * u₀ + b₀ 2 * u₁)
          = c₀ 0 * Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) +
            Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * (c₀ 1 * Real.exp (α₁ * u₀ + β₁ * u₁)) +
            Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * (c₀ 2 * Real.exp (α₂ * u₀ + β₂ * u₁)) := by
        rw [← exp_linear_shift (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) u₀ u₁,
          ← exp_linear_shift (a₀ 0) (b₀ 0) (a₀ 2) (b₀ 2) u₀ u₁]
        ring
      _ = Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) *
          (c₀ 0 + c₀ 1 * Real.exp (lam₁ * (v₀ * u₀ + v₁ * u₁)) +
            c₀ 2 * Real.exp (lam₂ * (v₀ * u₀ + v₁ * u₁))) := by
        rw [ht1, ht2]
        ring
  let N := v₀ ^ 2 + v₁ ^ 2
  have hN_pos : 0 < N := by
    rcases hv_ne with hv0 | hv1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv0) (sq_nonneg v₁)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg v₀) (sq_pos_of_ne_zero hv1)
  have hN_ne : N ≠ 0 := hN_pos.ne'
  let U₀ := fun s τ : ℝ => (v₀ * s - v₁ * τ) / N
  let U₁ := fun s τ : ℝ => (v₁ * s + v₀ * τ) / N
  let toST := fun u : ℝ × ℝ => (v₀ * u.fst + v₁ * u.snd, -v₁ * u.fst + v₀ * u.snd)
  have hU_toST : ∀ u₀ u₁ : ℝ,
      U₀ (v₀ * u₀ + v₁ * u₁) (-v₁ * u₀ + v₀ * u₁) = u₀ ∧
        U₁ (v₀ * u₀ + v₁ * u₁) (-v₁ * u₀ + v₀ * u₁) = u₁ := by
    intro u₀ u₁
    dsimp only [U₀, U₁]
    refine ⟨?_, ?_⟩ <;>
    · field_simp [hN_ne]
      dsimp only [N]
      ring
  have hv_U : ∀ s τ : ℝ, v₀ * U₀ s τ + v₁ * U₁ s τ = s := by
    intro s τ
    dsimp only [U₀, U₁]
    field_simp [hN_ne]
    dsimp only [N]
    ring
  let W : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (U₀ p.fst p.snd, U₁ p.fst p.snd) ∈ logZeroSet c₀ a₀ b₀ c₁ a₁ b₁}
  have hW_ker0 : ∀ s τ : ℝ, (s, τ) ∈ W →
      g₀ s = 0 ∧
        d0ExpTrin c₀ a₀ b₀ (U₀ s τ) (U₁ s τ) * (-v₁) +
          d1ExpTrin c₀ a₀ b₀ (U₀ s τ) (U₁ s τ) * v₀ = 0 := by
    rintro s τ ⟨hf0, _, _⟩
    dsimp only at hf0
    have hg0_s : g₀ s = 0 := by
      rw [hexp0_fac (U₀ s τ) (U₁ s τ), hv_U s τ, mul_eq_zero] at hf0
      exact hf0.resolve_left (Real.exp_ne_zero _)
    refine ⟨hg0_s, ?_⟩
    have hconst_τ : ∀ τ' : ℝ, expTrin c₀ a₀ b₀ (U₀ s τ') (U₁ s τ') = 0 := fun τ' => by
      rw [hexp0_fac (U₀ s τ') (U₁ s τ'), hv_U s τ', hg0_s, mul_zero]
    have hdU₀ : HasDerivAt (fun τ' => U₀ s τ') (-v₁ / N) τ := by
      dsimp only [U₀]
      convert ((hasDerivAt_const τ (v₀ * s)).fun_sub
        ((hasDerivAt_id' τ).const_mul v₁)).div_const N using 1
      ring
    have hdU₁ : HasDerivAt (fun τ' => U₁ s τ') (v₀ / N) τ := by
      dsimp only [U₁]
      convert ((hasDerivAt_const τ (v₁ * s)).fun_add
        ((hasDerivAt_id' τ).const_mul v₀)).div_const N using 1
      ring
    have hd_comp := hasDerivAt_expTrin_comp c₀ a₀ b₀ hdU₀ hdU₁
    rw [funext hconst_τ] at hd_comp
    have h0 := hd_comp.unique (hasDerivAt_const τ (0 : ℝ))
    field_simp [hN_ne] at h0
    linarith
  -- Phase 3: nondegeneracy at `(s₀, τ₀)` gives `g₀'(s₀) ≠ 0`, bounding base `s` by `≤ 2`.
  let s₀ := v₀ * u₀₀ + v₁ * u₀₁
  let τ₀ := -v₁ * u₀₀ + v₀ * u₀₁
  have hmem_W₀ : (s₀, τ₀) ∈ W := by
    dsimp only [W, s₀, τ₀]
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [(hU_toST u₀₀ u₀₁).1, (hU_toST u₀₀ u₀₁).2]
    exact ⟨hu₀_f0, hu₀_f1, hu₀_det⟩
  rcases hW_ker0 s₀ τ₀ hmem_W₀ with ⟨hg₀_s₀, hker0_s₀⟩
  have hg₀'_s₀ : ∑ j : Fin 3, c₀ j * μ₀ j * Real.exp (μ₀ j * s₀) ≠ 0 := by
    intro hg0'
    have hdU₀ : HasDerivAt (fun s' => U₀ s' τ₀) (v₀ / N) s₀ := by
      dsimp only [U₀]
      convert (((hasDerivAt_id' s₀).const_mul v₀).fun_sub
        (hasDerivAt_const s₀ (v₁ * τ₀))).div_const N using 1
      ring
    have hdU₁ : HasDerivAt (fun s' => U₁ s' τ₀) (v₁ / N) s₀ := by
      dsimp only [U₁]
      convert (((hasDerivAt_id' s₀).const_mul v₁).fun_add
        (hasDerivAt_const s₀ (v₀ * τ₀))).div_const N using 1
      ring
    have hd_lhs := hasDerivAt_expTrin_comp c₀ a₀ b₀ hdU₀ hdU₁
    have hd_exp : HasDerivAt (fun s' => Real.exp (a₀ 0 * U₀ s' τ₀ + b₀ 0 * U₁ s' τ₀))
        (Real.exp (a₀ 0 * U₀ s₀ τ₀ + b₀ 0 * U₁ s₀ τ₀) *
          (a₀ 0 * (v₀ / N) + b₀ 0 * (v₁ / N))) s₀ :=
      (((hdU₀.const_mul (a₀ 0)).fun_add (hdU₁.const_mul (b₀ 0))).exp)
    have hd_g₀ : HasDerivAt g₀ (∑ j : Fin 3, c₀ j * μ₀ j * Real.exp (μ₀ j * s₀)) s₀ := by
      have hterm : ∀ j : Fin 3, HasDerivAt (fun s' => c₀ j * Real.exp (μ₀ j * s'))
          (c₀ j * (Real.exp (μ₀ j * s₀) * (μ₀ j * 1))) s₀ := fun j =>
        (((hasDerivAt_id' s₀).const_mul (μ₀ j)).exp).const_mul (c₀ j)
      have heq : g₀ = fun s' => c₀ 0 * Real.exp (μ₀ 0 * s') +
          c₀ 1 * Real.exp (μ₀ 1 * s') + c₀ 2 * Real.exp (μ₀ 2 * s') := by
        ext s'
        simp only [g₀, Fin.sum_univ_three]
      rw [heq]
      convert ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2) using 1
      rw [Fin.sum_univ_three]
      ring
    have hd_rhs := hd_exp.fun_mul hd_g₀
    have heq_fn : (fun s' => expTrin c₀ a₀ b₀ (U₀ s' τ₀) (U₁ s' τ₀)) =
        fun s' => Real.exp (a₀ 0 * U₀ s' τ₀ + b₀ 0 * U₁ s' τ₀) * g₀ s' := by
      ext s'
      rw [hexp0_fac (U₀ s' τ₀) (U₁ s' τ₀), hv_U s' τ₀]
    rw [heq_fn] at hd_lhs
    have h_eq_d := hd_lhs.unique hd_rhs
    rw [hg₀_s₀, hg0', mul_zero, mul_zero, add_zero] at h_eq_d
    field_simp [hN_ne] at h_eq_d
    have hd0_zero : d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) = 0 := by
      have hsq : d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * N = 0 := by
        have hid : d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * N =
            v₀ * (d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₀ +
              d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₁) -
            v₁ * (d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * (-v₁) +
              d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₀) := by
          dsimp only [N]
          ring
        rw [hid, h_eq_d, hker0_s₀]
        ring
      exact (mul_eq_zero.mp hsq).resolve_right hN_ne
    have hd1_zero : d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) = 0 := by
      have hsq : d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * N = 0 := by
        have hid : d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * N =
            v₁ * (d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₀ +
              d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₁) +
            v₀ * (d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * (-v₁) +
              d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₀) := by
          dsimp only [N]
          ring
        rw [hid, h_eq_d, hker0_s₀]
        ring
      exact (mul_eq_zero.mp hsq).resolve_right hN_ne
    dsimp only [s₀, τ₀] at hd0_zero hd1_zero
    rw [(hU_toST u₀₀ u₀₁).1, (hU_toST u₀₀ u₀₁).2] at hd0_zero hd1_zero
    apply hu₀_det
    simp only [detLogJac, hd0_zero, hd1_zero, zero_mul, sub_self]
  rcases ncard_zeros_expTrinomial_of_deriv_ne_le c₀ μ₀ hg₀_s₀ hg₀'_s₀ with ⟨hS₀f, hS₀c⟩
  -- Phase 4: each `τ`-fiber over `s` is a nondegenerate exponential trinomial with `≤ 2` roots.
  have hfib_bd : ∀ s ∈ {s : ℝ | g₀ s = 0},
      {τ : ℝ | (s, τ) ∈ W}.Finite ∧ {τ : ℝ | (s, τ) ∈ W}.ncard ≤ 2 := by
    intro s _
    by_cases hfib_ne : {τ : ℝ | (s, τ) ∈ W}.Nonempty
    · obtain ⟨τs, hτs⟩ := hfib_ne
      rw [Set.mem_ofPred_eq] at hτs
      rcases hW_ker0 s τs hτs with ⟨_, hker0_st⟩
      rcases hτs with ⟨_, hf1_st, hdet_st⟩
      dsimp only at hf1_st hdet_st
      let γ₁ : Fin 3 → ℝ := fun j =>
        c₁ j * Real.exp (((a₁ j * v₀ + b₁ j * v₁) * s) / N)
      let μ₁ : Fin 3 → ℝ := fun j => (-a₁ j * v₁ + b₁ j * v₀) / N
      have hf1_eq : ∀ τ' : ℝ, expTrin c₁ a₁ b₁ (U₀ s τ') (U₁ s τ') =
          ∑ j : Fin 3, γ₁ j * Real.exp (μ₁ j * τ') := by
        intro τ'
        dsimp only [expTrin, γ₁, μ₁]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [U₀, U₁]
        field_simp [hN_ne]
        ring
      have hd1_eq : ∑ j : Fin 3, γ₁ j * μ₁ j * Real.exp (μ₁ j * τs) =
          (d0ExpTrin c₁ a₁ b₁ (U₀ s τs) (U₁ s τs) * (-v₁) +
            d1ExpTrin c₁ a₁ b₁ (U₀ s τs) (U₁ s τs) * v₀) / N := by
        have hterm_eq : ∀ j : Fin 3, γ₁ j * μ₁ j * Real.exp (μ₁ j * τs) =
            c₁ j * ((-a₁ j * v₁ + b₁ j * v₀) / N) *
              Real.exp (a₁ j * U₀ s τs + b₁ j * U₁ s τs) := by
          intro j
          dsimp only [γ₁, μ₁]
          have hexp_j : Real.exp (((a₁ j * v₀ + b₁ j * v₁) * s) / N) * Real.exp (
              ((-a₁ j * v₁ + b₁ j * v₀) / N) * τs) =
              Real.exp (a₁ j * U₀ s τs + b₁ j * U₁ s τs) := by
            rw [← Real.exp_add]
            congr 1
            dsimp only [U₀, U₁]
            field_simp [hN_ne]
            ring
          calc
            c₁ j * Real.exp (((a₁ j * v₀ + b₁ j * v₁) * s) / N) *
                ((-a₁ j * v₁ + b₁ j * v₀) / N) *
                Real.exp (((-a₁ j * v₁ + b₁ j * v₀) / N) * τs)
                = c₁ j * ((-a₁ j * v₁ + b₁ j * v₀) / N) *
                  (Real.exp (((a₁ j * v₀ + b₁ j * v₁) * s) / N) *
                    Real.exp (((-a₁ j * v₁ + b₁ j * v₀) / N) * τs)) := by ring
            _ = c₁ j * ((-a₁ j * v₁ + b₁ j * v₀) / N) *
                Real.exp (a₁ j * U₀ s τs + b₁ j * U₁ s τs) := by rw [hexp_j]
        simp only [Fin.sum_univ_three, hterm_eq, d0ExpTrin, d1ExpTrin]
        field_simp [hN_ne]
        ring
      have hd1_ne : ∑ j : Fin 3, γ₁ j * μ₁ j * Real.exp (μ₁ j * τs) ≠ 0 := by
        rw [hd1_eq]
        intro h0
        have hker1 : d0ExpTrin c₁ a₁ b₁ (U₀ s τs) (U₁ s τs) * (-v₁) +
            d1ExpTrin c₁ a₁ b₁ (U₀ s τs) (U₁ s τs) * v₀ = 0 := by
          field_simp [hN_ne] at h0
          linarith
        have hv_perp : -v₁ ≠ 0 ∨ v₀ ≠ 0 := by
          rcases hv_ne with hv0 | hv1
          · exact Or.inr hv0
          · exact Or.inl (neg_ne_zero.mpr hv1)
        exact hdet_st (det_eq_zero_of_common_ker hker0_st hker1 hv_perp)
      have hf1_τs : ∑ j : Fin 3, γ₁ j * Real.exp (μ₁ j * τs) = 0 := by
        rw [← hf1_eq τs]
        exact hf1_st
      rcases ncard_zeros_expTrinomial_of_deriv_ne_le γ₁ μ₁ hf1_τs hd1_ne with ⟨htf, htc⟩
      refine finite_ncard_subset_le ?_ htf htc
      intro τ' hτ'
      rcases hτ' with ⟨_, hf1_τ', _⟩
      rw [Set.mem_ofPred_eq, ← hf1_eq τ']
      exact hf1_τ'
    · rw [Set.not_nonempty_iff_eq_empty.mp hfib_ne]
      exact ⟨Set.finite_empty, by simp⟩
  rcases finite_ncard_fst_fibers_le hS₀f hS₀c (fun p hp => (hW_ker0 p.fst p.snd hp).1) hfib_bd
    with ⟨hWf, hWc⟩
  rcases finite_ncard_of_injOn toST
    (fun u hu => by
      dsimp only [W, toST]
      rw [Set.mem_ofPred_eq]
      dsimp only
      rw [(hU_toST u.fst u.snd).1, (hU_toST u.fst u.snd).2]
      exact hu)
    (fun u₁ _ u₂ _ heq => by
      have h1 := (hU_toST u₁.fst u₁.snd).1
      have h2 := (hU_toST u₁.fst u₁.snd).2
      have h3 := (hU_toST u₂.fst u₂.snd).1
      have h4 := (hU_toST u₂.fst u₂.snd).2
      have heq1 : (toST u₁).fst = (toST u₂).fst := congrArg Prod.fst heq
      have heq2 : (toST u₁).snd = (toST u₂).snd := congrArg Prod.snd heq
      dsimp only [toST] at heq1 heq2
      rw [heq1, heq2] at h1 h2
      exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
    hWf hWc with ⟨hf, hc⟩
  exact ⟨hf, by omega⟩

private lemma ncard_logZeros_case2_minority_le
    (hc₀0 : c₀ 0 ≠ 0) (hr1 : c₀ 1 / c₀ 0 < 0) (hr2 : c₀ 2 / c₀ 0 < 0)
    (hδ₀ : (a₀ 1 - a₀ 0) * (b₀ 2 - b₀ 0) - (a₀ 2 - a₀ 0) * (b₀ 1 - b₀ 0) ≠ 0)
    (hneZ : (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Nonempty) :
    (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Finite ∧ (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).ncard ≤ 5 := by
  let α₁ := a₀ 1 - a₀ 0
  let β₁ := b₀ 1 - b₀ 0
  let α₂ := a₀ 2 - a₀ 0
  let β₂ := b₀ 2 - b₀ 0
  let δ₀ := α₁ * β₂ - α₂ * β₁
  have hδ₀' : δ₀ ≠ 0 := hδ₀
  let p₁_c := -(c₀ 1 / c₀ 0)
  let p₂_c := -(c₀ 2 / c₀ 0)
  have hp₁_pos : 0 < p₁_c := neg_pos.mpr hr1
  have hp₂_pos : 0 < p₂_c := neg_pos.mpr hr2
  have hf0_iff : ∀ u₀ u₁ : ℝ, expTrin c₀ a₀ b₀ u₀ u₁ = 0 ↔
      p₁_c * Real.exp (α₁ * u₀ + β₁ * u₁) + p₂_c * Real.exp (α₂ * u₀ + β₂ * u₁) = 1 := by
    intro u₀ u₁
    have hfac : expTrin c₀ a₀ b₀ u₀ u₁ = c₀ 0 * Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) *
        (1 - p₁_c * Real.exp (α₁ * u₀ + β₁ * u₁) - p₂_c * Real.exp (α₂ * u₀ + β₂ * u₁)) := by
      simp only [expTrin, Fin.sum_univ_three, p₁_c, p₂_c]
      rw [← exp_linear_shift (a₀ 0) (b₀ 0) (a₀ 1) (b₀ 1) u₀ u₁,
        ← exp_linear_shift (a₀ 0) (b₀ 0) (a₀ 2) (b₀ 2) u₀ u₁]
      field_simp [hc₀0]
      ring
    rw [hfac, mul_eq_zero]
    have hlead_ne : c₀ 0 * Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) ≠ 0 :=
      mul_ne_zero hc₀0 (Real.exp_ne_zero _)
    refine ⟨fun h => ?_, fun h => Or.inr (by linarith)⟩
    have hsub := h.resolve_left hlead_ne
    linarith
  -- Phase 1: smooth parametrization `φ : (0, 1) → ℝ × ℝ` of `{expTrin c₀ a₀ b₀ = 0}`.
  let p₀₁ := β₂ / δ₀
  let q₀₁ := -β₁ / δ₀
  let μ₀ := (-β₂ * Real.log p₁_c + β₁ * Real.log p₂_c) / δ₀
  let p₁₁ := -α₂ / δ₀
  let q₁₁ := α₁ / δ₀
  let μ₁ := (α₂ * Real.log p₁_c - α₁ * Real.log p₂_c) / δ₀
  let φ₀ := fun w : ℝ => μ₀ + p₀₁ * Real.log w + q₀₁ * Real.log (1 - w)
  let φ₁ := fun w : ℝ => μ₁ + p₁₁ * Real.log w + q₁₁ * Real.log (1 - w)
  have hlin1 : ∀ w : ℝ, α₁ * φ₀ w + β₁ * φ₁ w = Real.log w - Real.log p₁_c := by
    intro w
    dsimp only [φ₀, φ₁, μ₀, p₀₁, q₀₁, μ₁, p₁₁, q₁₁]
    field_simp [hδ₀']
    dsimp only [δ₀]
    ring
  have hlin2 : ∀ w : ℝ, α₂ * φ₀ w + β₂ * φ₁ w = Real.log (1 - w) - Real.log p₂_c := by
    intro w
    dsimp only [φ₀, φ₁, μ₀, p₀₁, q₀₁, μ₁, p₁₁, q₁₁]
    field_simp [hδ₀']
    dsimp only [δ₀]
    ring
  have hφ_f0 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, expTrin c₀ a₀ b₀ (φ₀ w) (φ₁ w) = 0 := by
    rintro w ⟨hw0, hw1⟩
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    rw [hf0_iff (φ₀ w) (φ₁ w), hlin1 w, hlin2 w, Real.exp_sub, Real.exp_sub,
      Real.exp_log hw0, Real.exp_log hp₁_pos, Real.exp_log h1w, Real.exp_log hp₂_pos]
    field_simp [hp₁_pos.ne', hp₂_pos.ne']
    ring
  let wMap := fun u : ℝ × ℝ => p₁_c * Real.exp (α₁ * u.fst + β₁ * u.snd)
  have hwMap_inv : ∀ u₀ u₁ : ℝ, expTrin c₀ a₀ b₀ u₀ u₁ = 0 →
      0 < wMap (u₀, u₁) ∧ wMap (u₀, u₁) < 1 ∧
        φ₀ (wMap (u₀, u₁)) = u₀ ∧ φ₁ (wMap (u₀, u₁)) = u₁ := by
    intro u₀ u₁ hf0
    have hsum1 := (hf0_iff u₀ u₁).mp hf0
    have hw0 : 0 < wMap (u₀, u₁) := mul_pos hp₁_pos (Real.exp_pos _)
    have h1w_eq : 1 - wMap (u₀, u₁) = p₂_c * Real.exp (α₂ * u₀ + β₂ * u₁) := by
      dsimp only [wMap]
      linarith
    have h1w_pos : 0 < 1 - wMap (u₀, u₁) := by
      rw [h1w_eq]
      exact mul_pos hp₂_pos (Real.exp_pos _)
    have hw1 : wMap (u₀, u₁) < 1 := by linarith
    have hlog_w : Real.log (wMap (u₀, u₁)) = Real.log p₁_c + (α₁ * u₀ + β₁ * u₁) := by
      dsimp only [wMap]
      rw [Real.log_mul hp₁_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    have hlog_1w : Real.log (1 - wMap (u₀, u₁)) = Real.log p₂_c + (α₂ * u₀ + β₂ * u₁) := by
      rw [h1w_eq, Real.log_mul hp₂_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    refine ⟨hw0, hw1, ?_, ?_⟩
    · dsimp only [φ₀, μ₀, p₀₁, q₀₁]
      rw [hlog_w, hlog_1w]
      field_simp [hδ₀']
      dsimp only [δ₀]
      ring
    · dsimp only [φ₁, μ₁, p₁₁, q₁₁]
      rw [hlog_w, hlog_1w]
      field_simp [hδ₀']
      dsimp only [δ₀]
      ring
  -- Phase 2: substitute `φ(w)` into the second equation to obtain a Beta trinomial `H(w)`.
  let C₁ : Fin 3 → ℝ := fun j => c₁ j * Real.exp (a₁ j * μ₀ + b₁ j * μ₁)
  let A₁ : Fin 3 → ℝ := fun j => a₁ j * p₀₁ + b₁ j * p₁₁
  let B₁ : Fin 3 → ℝ := fun j => a₁ j * q₀₁ + b₁ j * q₁₁
  have hH_eq : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      ∑ j : Fin 3, C₁ j * w ^ (A₁ j) * (1 - w) ^ (B₁ j) =
        expTrin c₁ a₁ b₁ (φ₀ w) (φ₁ w) := by
    rintro w ⟨hw0, hw1⟩
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    dsimp only [expTrin, C₁, A₁, B₁, φ₀, φ₁]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos h1w, mul_assoc, ← Real.exp_add,
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  -- Phase 3: nondegeneracy at `u₀ ∈ logZeroSet` rules out `H ≡ 0`, enabling the `≤ 5` Beta bound.
  obtain ⟨⟨u₀₀, u₀₁⟩, hu₀_f0, _, hu₀_det⟩ := hneZ
  rcases hwMap_inv u₀₀ u₀₁ hu₀_f0 with ⟨hw₀0, hw₀1, hφ₀_u₀, hφ₁_u₀⟩
  let w₀ := wMap (u₀₀, u₀₁)
  have hne_H : ∃ w' : ℝ, 0 < w' ∧ w' < 1 ∧
      ∑ j : Fin 3, C₁ j * w' ^ (A₁ j) * (1 - w') ^ (B₁ j) ≠ 0 := by
    by_contra! hH_zero
    have h1w₀ : 0 < 1 - w₀ := sub_pos.mpr hw₀1
    let φ₀' := p₀₁ * w₀⁻¹ + q₀₁ * ((-1) / (1 - w₀))
    let φ₁' := p₁₁ * w₀⁻¹ + q₁₁ * ((-1) / (1 - w₀))
    have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) w₀ := by
      convert (hasDerivAt_const w₀ (1 : ℝ)).fun_sub (hasDerivAt_id' w₀) using 1
      ring
    have hdφ₀ : HasDerivAt φ₀ φ₀' w₀ := by
      have hd_w := (Real.hasDerivAt_log hw₀0.ne').const_mul p₀₁
      have hd_1w := (hd_sub.log h1w₀.ne').const_mul q₀₁
      exact (hd_w.const_add μ₀).fun_add hd_1w
    have hdφ₁ : HasDerivAt φ₁ φ₁' w₀ := by
      have hd_w := (Real.hasDerivAt_log hw₀0.ne').const_mul p₁₁
      have hd_1w := (hd_sub.log h1w₀.ne').const_mul q₁₁
      exact (hd_w.const_add μ₁).fun_add hd_1w
    have htan_ne : φ₀' ≠ 0 ∨ φ₁' ≠ 0 := by
      by_contra! h0
      have hcomb : α₁ * φ₀' + β₁ * φ₁' = w₀⁻¹ := by
        dsimp only [φ₀', φ₁', p₀₁, q₀₁, p₁₁, q₁₁]
        field_simp [hδ₀', hw₀0.ne', h1w₀.ne']
        dsimp only [δ₀]
        ring
      rw [h0.1, h0.2, mul_zero, mul_zero, add_zero] at hcomb
      exact (inv_pos.mpr hw₀0).ne hcomb
    have hker0 : d0ExpTrin c₀ a₀ b₀ u₀₀ u₀₁ * φ₀' +
        d1ExpTrin c₀ a₀ b₀ u₀₀ u₀₁ * φ₁' = 0 := by
      have hd := hasDerivAt_expTrin_comp c₀ a₀ b₀ hdφ₀ hdφ₁
      rw [hφ₀_u₀, hφ₁_u₀] at hd
      exact deriv_eq_zero_of_eq_zero_on_Ioo hw₀0 hw₀1 hd hφ_f0
    have hker1 : d0ExpTrin c₁ a₁ b₁ u₀₀ u₀₁ * φ₀' +
        d1ExpTrin c₁ a₁ b₁ u₀₀ u₀₁ * φ₁' = 0 := by
      have hd := hasDerivAt_expTrin_comp c₁ a₁ b₁ hdφ₀ hdφ₁
      rw [hφ₀_u₀, hφ₁_u₀] at hd
      exact deriv_eq_zero_of_eq_zero_on_Ioo hw₀0 hw₀1 hd fun w ⟨hw0, hw1⟩ => by
        rw [← hH_eq w ⟨hw0, hw1⟩]
        exact hH_zero w hw0 hw1
    exact hu₀_det (det_eq_zero_of_common_ker hker0 hker1 htan_ne)
  rcases ncard_zeros_betaTrinomial_le C₁ A₁ B₁ hne_H with ⟨hbf, hbc⟩
  refine finite_ncard_of_injOn wMap ?_ ?_ hbf hbc
  · rintro ⟨u₀, u₁⟩ ⟨hf0, hf1, _⟩
    rcases hwMap_inv u₀ u₁ hf0 with ⟨hw0, hw1, hφ0, hφ1⟩
    refine ⟨hw0, hw1, ?_⟩
    rw [hH_eq (wMap (u₀, u₁)) ⟨hw0, hw1⟩, hφ0, hφ1]
    exact hf1
  · rintro ⟨u₀, u₁⟩ ⟨hf0, _, _⟩ ⟨v₀', v₁'⟩ ⟨hf0', _, _⟩ hw_eq
    rcases hwMap_inv u₀ u₁ hf0 with ⟨_, _, hφ0, hφ1⟩
    rcases hwMap_inv v₀' v₁' hf0' with ⟨_, _, hφ0', hφ1'⟩
    rw [hw_eq] at hφ0 hφ1
    exact Prod.ext (hφ0.symm.trans hφ0') (hφ1.symm.trans hφ1')

private lemma ncard_logZeros_case2_le
    (hc₀0 : c₀ 0 ≠ 0) (hc₀1 : c₀ 1 ≠ 0) (hc₀2 : c₀ 2 ≠ 0)
    (hδ₀ : (a₀ 1 - a₀ 0) * (b₀ 2 - b₀ 0) - (a₀ 2 - a₀ 0) * (b₀ 1 - b₀ 0) ≠ 0)
    (hneZ : (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Nonempty) :
    (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Finite ∧ (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).ncard ≤ 5 := by
  have hperm : ∀ σ : Equiv.Perm (Fin 3), c₀ (σ 0) ≠ 0 → c₀ (σ 1) / c₀ (σ 0) < 0 →
      c₀ (σ 2) / c₀ (σ 0) < 0 →
      (a₀ (σ 1) - a₀ (σ 0)) * (b₀ (σ 2) - b₀ (σ 0)) -
        (a₀ (σ 2) - a₀ (σ 0)) * (b₀ (σ 1) - b₀ (σ 0)) ≠ 0 →
      (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Finite ∧ (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).ncard ≤ 5 :=
    fun σ hc hr1 hr2 hδ => by
      rw [← logZeroSet_perm0 σ c₀ a₀ b₀ c₁ a₁ b₁] at hneZ ⊢
      exact ncard_logZeros_case2_minority_le
        (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) c₁ a₁ b₁ hc hr1 hr2 hδ hneZ
  have hr1_ne : c₀ 1 / c₀ 0 ≠ 0 := div_ne_zero hc₀1 hc₀0
  have hr2_ne : c₀ 2 / c₀ 0 ≠ 0 := div_ne_zero hc₀2 hc₀0
  rcases lt_or_gt_of_ne hr1_ne with hr1_neg | hr1_pos <;>
    rcases lt_or_gt_of_ne hr2_ne with hr2_neg | hr2_pos
  · exact ncard_logZeros_case2_minority_le c₀ a₀ b₀ c₁ a₁ b₁ hc₀0 hr1_neg hr2_neg hδ₀ hneZ
  · refine hperm (Equiv.swap 0 1) (by simpa using hc₀1) ?_ ?_ ?_
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [← inv_div]
      exact inv_lt_zero.mpr hr1_neg
    · simp only [Equiv.swap_apply_left, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
      have hquot : c₀ 2 / c₀ 1 = (c₀ 2 / c₀ 0) / (c₀ 1 / c₀ 0) := by field_simp [hc₀0, hc₀1]
      rw [hquot]
      exact div_neg_of_pos_of_neg hr2_pos hr1_neg
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
      intro h0
      exact hδ₀ (by linarith)
  · refine hperm (Equiv.swap 0 2) (by simpa using hc₀2) ?_ ?_ ?_
    · simp only [Equiv.swap_apply_left, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]
      have hquot : c₀ 1 / c₀ 2 = (c₀ 1 / c₀ 0) / (c₀ 2 / c₀ 0) := by field_simp [hc₀0, hc₀2]
      rw [hquot]
      exact div_neg_of_pos_of_neg hr1_pos hr2_neg
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [← inv_div]
      exact inv_lt_zero.mpr hr2_neg
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]
      intro h0
      exact hδ₀ (by linarith)
  · -- All three coefficients have the same sign, contradicting existence of a root.
    obtain ⟨⟨u₀₀, u₀₁⟩, hu₀_f0, _, _⟩ := hneZ
    exfalso
    have hdiv : expTrin c₀ a₀ b₀ u₀₀ u₀₁ / c₀ 0 =
        Real.exp (a₀ 0 * u₀₀ + b₀ 0 * u₀₁) +
          (c₀ 1 / c₀ 0) * Real.exp (a₀ 1 * u₀₀ + b₀ 1 * u₀₁) +
          (c₀ 2 / c₀ 0) * Real.exp (a₀ 2 * u₀₀ + b₀ 2 * u₀₁) := by
      simp only [expTrin, Fin.sum_univ_three]
      field_simp [hc₀0]
    rw [hu₀_f0, zero_div] at hdiv
    have hpos0 : 0 < Real.exp (a₀ 0 * u₀₀ + b₀ 0 * u₀₁) := Real.exp_pos _
    have hpos1 : 0 < (c₀ 1 / c₀ 0) * Real.exp (a₀ 1 * u₀₀ + b₀ 1 * u₀₁) :=
      mul_pos hr1_pos (Real.exp_pos _)
    have hpos2 : 0 < (c₀ 2 / c₀ 0) * Real.exp (a₀ 2 * u₀₀ + b₀ 2 * u₀₁) :=
      mul_pos hr2_pos (Real.exp_pos _)
    linarith

/-- Sharp `≤ 5` bivariate real-exponent trinomial theorem in `ℝ_{>0}^2`: any two real-exponent
trinomials in two positive variables have at most `5` Jacobian-nondegenerate common zeros in
`ℝ_{>0}^2`, independent of all exponents (after Li–Rojas–Wang, *Discrete Comput. Geom.* 30 (2003),
379-414; arXiv:math/0212178, Theorem 1 p. 2, Lemma 2 p. 11, pp. 13-16). -/
theorem ncard_nondegPosZeros_bivariateTrinomials_le :
    (bivariateTrinomialNondegPosZeros c₀ a₀ b₀ c₁ a₁ b₁).Finite ∧
      (bivariateTrinomialNondegPosZeros c₀ a₀ b₀ c₁ a₁ b₁).ncard ≤ 5 := by
  let Z := bivariateTrinomialNondegPosZeros c₀ a₀ b₀ c₁ a₁ b₁
  -- Phase 1: map `Z` injectively into `logZeroSet` via `(log (x 0), log (x 1))`.
  let logMap := fun x : Fin 2 → ℝ => (Real.log (x 0), Real.log (x 1))
  have hterm_log : ∀ (x : Fin 2 → ℝ), 0 < x 0 → 0 < x 1 → ∀ (a b : ℝ),
      (x 0) ^ a * (x 1) ^ b = Real.exp (a * Real.log (x 0) + b * Real.log (x 1)) := by
    intro x hx0 hx1 a b
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx1, ← Real.exp_add]
    congr 1
    ring
  have hmap_Z : ∀ x ∈ Z, logMap x ∈ logZeroSet c₀ a₀ b₀ c₁ a₁ b₁ := by
    rintro x ⟨hx0, hx1, hf0x, hf1x, hdetJx⟩
    have h0_eq : bivariateTrinomialEval c₀ a₀ b₀ x =
        expTrin c₀ a₀ b₀ (Real.log (x 0)) (Real.log (x 1)) := by
      dsimp only [bivariateTrinomialEval, expTrin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, hterm_log x hx0 hx1 (a₀ j) (b₀ j)]
    have h1_eq : bivariateTrinomialEval c₁ a₁ b₁ x =
        expTrin c₁ a₁ b₁ (Real.log (x 0)) (Real.log (x 1)) := by
      dsimp only [bivariateTrinomialEval, expTrin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, hterm_log x hx0 hx1 (a₁ j) (b₁ j)]
    have hdet_eq : bivariateTrinomialJacDet c₀ a₀ b₀ c₁ a₁ b₁ x = (x 0)⁻¹ * (x 1)⁻¹ *
        detLogJac c₀ a₀ b₀ c₁ a₁ b₁ (Real.log (x 0)) (Real.log (x 1)) := by
      sum_ring [bivariateTrinomialJacDet, detLogJac, d0ExpTrin, d1ExpTrin, mul_assoc,
        hterm_log x hx0 hx1]
    refine ⟨h0_eq ▸ hf0x, h1_eq ▸ hf1x, fun h0 => hdetJx ?_⟩
    rw [hdet_eq, h0, mul_zero]
  have hinj_Z : Set.InjOn logMap Z := by
    rintro x ⟨hx0, hx1, _⟩ y ⟨hy0, hy1, _⟩ heq
    have heq0 : Real.log (x 0) = Real.log (y 0) := congrArg Prod.fst heq
    have heq1 : Real.log (x 1) = Real.log (y 1) := congrArg Prod.snd heq
    funext r
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · rw [← Real.exp_log hx0, ← Real.exp_log hy0, heq0]
    · rw [← Real.exp_log hx1, ← Real.exp_log hy1, heq1]
  -- Phase 2: dispatch on nonemptiness and permute an active term of the first trinomial to `0`.
  by_cases hZne : Z.Nonempty
  · obtain ⟨x₀, hx₀Z⟩ := hZne
    have hlog_ne : (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Nonempty := ⟨logMap x₀, hmap_Z x₀ hx₀Z⟩
    have hex_active : ∃ j : Fin 3, c₀ j ≠ 0 := by
      by_contra! hall0
      rcases hmap_Z x₀ hx₀Z with ⟨_, _, hdet0⟩
      apply hdet0
      simp only [detLogJac, d0ExpTrin, d1ExpTrin, hall0, zero_mul, Finset.sum_const_zero, sub_self]
    obtain ⟨jstar, hjstar⟩ := hex_active
    let σ := Equiv.swap (0 : Fin 3) jstar
    let c₀' := fun j => c₀ (σ j)
    let a₀' := fun j => a₀ (σ j)
    let b₀' := fun j => b₀ (σ j)
    have hc₀'0 : c₀' 0 ≠ 0 := by
      dsimp only [c₀', σ]
      rw [Equiv.swap_apply_left]
      exact hjstar
    have hlog_eq := logZeroSet_perm0 σ c₀ a₀ b₀ c₁ a₁ b₁
    rw [← hlog_eq] at hlog_ne
    have hlog_bd : (logZeroSet c₀' a₀' b₀' c₁ a₁ b₁).Finite ∧
        (logZeroSet c₀' a₀' b₀' c₁ a₁ b₁).ncard ≤ 5 := by
      by_cases hcase2 : c₀' 1 ≠ 0 ∧ c₀' 2 ≠ 0 ∧
          (a₀' 1 - a₀' 0) * (b₀' 2 - b₀' 0) - (a₀' 2 - a₀' 0) * (b₀' 1 - b₀' 0) ≠ 0
      · rcases hcase2 with ⟨hc1, hc2, hδ⟩
        exact ncard_logZeros_case2_le c₀' a₀' b₀' c₁ a₁ b₁ hc₀'0 hc1 hc2 hδ hlog_ne
      · have hdeg : c₀' 1 = 0 ∨ c₀' 2 = 0 ∨
            (a₀' 1 - a₀' 0) * (b₀' 2 - b₀' 0) - (a₀' 2 - a₀' 0) * (b₀' 1 - b₀' 0) = 0 := by
          tauto
        exact ncard_logZeros_case1_le c₀' a₀' b₀' c₁ a₁ b₁ hdeg hlog_ne
    rw [hlog_eq] at hlog_bd
    exact finite_ncard_of_injOn logMap hmap_Z hinj_Z hlog_bd.1 hlog_bd.2
  · change Z.Finite ∧ Z.ncard ≤ 5
    rw [Set.not_nonempty_iff_eq_empty.mp hZne]
    exact ⟨Set.finite_empty, by simp⟩

end BivariateCases

end Cslib.ForMathlib.MvPolynomial

end
