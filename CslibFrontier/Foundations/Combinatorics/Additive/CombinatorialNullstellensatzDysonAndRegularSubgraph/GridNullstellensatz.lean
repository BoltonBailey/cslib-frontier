/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Span

import CslibFrontier.Tactic.TotalDegree
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Groebner

/-!
# Alon's Combinatorial Nullstellensatz and the Schauz–Lasoń Grid Formula

Strictly zero-`Real` and zero-`Complex` formalization of Alon's (1999) two-part Combinatorial
Nullstellensatz [Alon1999] and the Schauz–Lasoń exact multivariate Lagrange grid coefficient
formula [Schauz2008] [Lason2010]:

* `mvPoly_grid_div_rem`: all-`CommRing` degree-bounded multivariate monic division by coordinate
  grid polynomials `g_i(X) = ∏_{s ∈ S_i} (X_i - s)` via `MonomialOrder.degLex.div`.
* `alon_nullstellensatz_ideal_iff`: exact grid vanishing-ideal membership `iff` and degree-bounded
  cofactor expansion over every integral domain.
* `schauz_lason_grid_coeff`: exact support-maximal multivariate Lagrange coefficient formula over
  every field.

## Main definitions

* `Cslib.Combinatorics.CombinatorialNullstellensatz.gridAxisPoly`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.gridVanishingIdeal`

## Main results

* `Cslib.Combinatorics.CombinatorialNullstellensatz.mvPoly_grid_div_rem`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.alon_nullstellensatz_ideal_iff`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.schauz_lason_grid_coeff`

## References

* [N. Alon, *Combinatorial Nullstellensatz*][Alon1999]
* [U. Schauz, *Algebraically solvable problems: describing polynomials as equivalent to explicit
  solutions*][Schauz2008]
* [M. Lasoń, *A generalization of Combinatorial Nullstellensatz*][Lason2010]
* [R. N. Karasev, F. V. Petrov, *Partitions of nonzero elements of a finite field into
  pairs*][KarasevPetrov2012]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.CombinatorialNullstellensatz

open scoped BigOperators

universe u

/-- Univariate coordinate grid polynomial `g_i(X) = ∏_{s ∈ S_i} (X_i - s)`. -/
@[expose] noncomputable def gridAxisPoly {R : Type u} [CommRing R] {n : ℕ}
    (S : Fin n → Finset R) (i : Fin n) : MvPolynomial (Fin n) R :=
  ∏ s ∈ S i, (MvPolynomial.X i - MvPolynomial.C s)

/-- Ideal spanned by the coordinate grid polynomials `{g_i | i : Fin n}`. -/
@[expose] noncomputable def gridVanishingIdeal {R : Type u} [CommRing R] {n : ℕ}
    (S : Fin n → Finset R) : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span {g | ∃ i : Fin n, g = gridAxisPoly S i}

@[local simp]
private theorem eval_gridAxisPoly_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    (S : Fin n → Finset R) (i : Fin n) {x : Fin n → R} (hx : x i ∈ S i) :
    MvPolynomial.eval x (gridAxisPoly S i) = 0 := by
  rw [gridAxisPoly, map_prod]
  exact Finset.prod_eq_zero hx (by simp)

private theorem degLex_monic_gridAxisPoly {R : Type u} [CommRing R] {n : ℕ}
    (S : Fin n → Finset R) (i : Fin n) :
    (MonomialOrder.degLex (σ := Fin n)).Monic (gridAxisPoly S i) :=
  MonomialOrder.Monic.prod fun s _ => MonomialOrder.degLex.monic_X_sub_C i s

private theorem degLex_degree_gridAxisPoly {R : Type u} [CommRing R] [Nontrivial R] {n : ℕ}
    (S : Fin n → Finset R) (i : Fin n) :
    (MonomialOrder.degLex (σ := Fin n)).degree (gridAxisPoly S i) =
      Finsupp.single i (S i).card := by
  rw [gridAxisPoly, MonomialOrder.degree_prod_of_regular fun s _ => by
    rw [(MonomialOrder.degLex.monic_X_sub_C i s).leadingCoeff_eq_one]
    exact isRegular_one]
  simp [MonomialOrder.degLex.degree_X_sub_C]

/-- All-`CommRing` degree-bounded multivariate monic division by coordinate grid polynomials. -/
theorem mvPoly_grid_div_rem {R : Type u} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (S : Fin n → Finset R) (hS : ∀ i : Fin n, (S i).Nonempty) :
    ∃ (h : Fin n → MvPolynomial (Fin n) R) (rem : MvPolynomial (Fin n) R),
      f = (∑ i : Fin n, h i * gridAxisPoly S i) + rem ∧
      (∀ i : Fin n,
        (h i = 0 ∨ (h i).totalDegree + (S i).card ≤ f.totalDegree) ∧
        (h i * gridAxisPoly S i).totalDegree ≤ f.totalDegree) ∧
      rem.totalDegree ≤ f.totalDegree ∧
      ∀ i : Fin n, rem.degreeOf i < (S i).card := by
  by_cases hR : Nontrivial R
  · let m : MonomialOrder (Fin n) := MonomialOrder.degLex
    have hunit : ∀ i : Fin n, IsUnit (m.leadingCoeff (gridAxisPoly S i)) := fun i => by
      rw [(degLex_monic_gridAxisPoly S i).leadingCoeff_eq_one]
      exact isUnit_one
    obtain ⟨g, rem, hdiv, hdeg_g, hrem_supp⟩ := m.div hunit f
    have hsum : f = (∑ i : Fin n, g i * gridAxisPoly S i) + rem := by
      rw [hdiv, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      · simp only [smul_eq_mul]
      · intro i
        simp only [zero_smul]
    have hmul_deg : ∀ i : Fin n, (g i * gridAxisPoly S i).totalDegree ≤ f.totalDegree := fun i =>
      mul_comm (g i) _ ▸ MvPolynomial.degLex_totalDegree_monotone (hdeg_g i)
    have hadd_deg : ∀ i : Fin n,
        g i = 0 ∨ (g i).totalDegree + (S i).card ≤ f.totalDegree := fun i => by
      by_cases hgi : g i = 0
      · exact Or.inl hgi
      · right
        have hdeg_mul : m.degree (gridAxisPoly S i * g i) =
            m.degree (gridAxisPoly S i) + m.degree (g i) := by
          rw [mul_comm, MonomialOrder.degree_mul_of_isRegular_right hgi (hunit i).isRegular,
            add_comm]
        have hle : (m.degree (gridAxisPoly S i * g i)).degree ≤ (m.degree f).degree :=
          Finsupp.DegLex.monotone_degree (hdeg_g i)
        rw [hdeg_mul, degLex_degree_gridAxisPoly S i, map_add, Finsupp.degree_single,
          MvPolynomial.degree_degLexDegree, MvPolynomial.degree_degLexDegree, add_comm] at hle
        exact hle
    have hrem_tot : rem.totalDegree ≤ f.totalDegree := by
      have hrem_eq : rem = f - ∑ i : Fin n, g i * gridAxisPoly S i := by
        rw [hsum, add_sub_cancel_left]
      total_degree [hrem_eq]
    have hrem_deg : ∀ i : Fin n, rem.degreeOf i < (S i).card := fun i => by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (hS i).card_pos]
      intro c hc
      have hnotle := hrem_supp c hc i
      rw [degLex_degree_gridAxisPoly S i, Finsupp.single_le_iff] at hnotle
      exact lt_of_not_ge hnotle
    exact ⟨fun i => g i, rem, hsum, fun i => ⟨hadd_deg i, hmul_deg i⟩, hrem_tot, hrem_deg⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    refine ⟨0, 0, Subsingleton.elim _ _, fun _ => ⟨Or.inl rfl, by simp⟩, by simp, fun i => ?_⟩
    simpa using (hS i).card_pos

/-- N. Alon's (1999) Combinatorial Nullstellensatz, Theorem 1.1 [Alon1999]: exact grid ideal
membership `iff` and explicit total-degree-bounded cofactor expansion over every integral domain. -/
theorem alon_nullstellensatz_ideal_iff {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) (S : Fin n → Finset R) (hS : ∀ i : Fin n, (S i).Nonempty) :
    ((∀ x : Fin n → R, (∀ i : Fin n, x i ∈ S i) → MvPolynomial.eval x f = 0) ↔
      f ∈ gridVanishingIdeal S) ∧
    ((∀ x : Fin n → R, (∀ i : Fin n, x i ∈ S i) → MvPolynomial.eval x f = 0) ↔
      ∃ h : Fin n → MvPolynomial (Fin n) R,
        f = ∑ i : Fin n, h i * gridAxisPoly S i ∧
        ∀ i : Fin n,
          (h i = 0 ∨ (h i).totalDegree + (S i).card ≤ f.totalDegree) ∧
          (h i * gridAxisPoly S i).totalDegree ≤ f.totalDegree) := by
  have hmem_to_eval : f ∈ gridVanishingIdeal S →
      ∀ x : Fin n → R, (∀ i : Fin n, x i ∈ S i) → MvPolynomial.eval x f = 0 := by
    intro hf x hx
    refine Submodule.span_induction ?_ (map_zero _)
      (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun _ _ _ hb => by simp [hb]) hf
    rintro _ ⟨i, rfl⟩
    simp [hx i]
  have heval_to_exp :
      (∀ x : Fin n → R, (∀ i : Fin n, x i ∈ S i) → MvPolynomial.eval x f = 0) →
      ∃ h : Fin n → MvPolynomial (Fin n) R,
        f = ∑ i : Fin n, h i * gridAxisPoly S i ∧
        ∀ i : Fin n,
          (h i = 0 ∨ (h i).totalDegree + (S i).card ≤ f.totalDegree) ∧
          (h i * gridAxisPoly S i).totalDegree ≤ f.totalDegree := by
    intro heval
    obtain ⟨h, rem, hdiv, hdeg, _, hrem_deg⟩ := mvPoly_grid_div_rem f S hS
    have hrem_zero : rem = 0 :=
      MvPolynomial.eq_zero_of_eval_zero_at_prod_finset rem S hrem_deg fun x hx => by
        have h0 := heval x hx
        rw [hdiv, map_add, map_sum, Finset.sum_eq_zero fun i _ => by simp [hx i], zero_add] at h0
        exact h0
    exact ⟨h, by simpa [hrem_zero] using hdiv, hdeg⟩
  have hexp_to_mem :
      (∃ h : Fin n → MvPolynomial (Fin n) R,
        f = ∑ i : Fin n, h i * gridAxisPoly S i ∧
        ∀ i : Fin n,
          (h i = 0 ∨ (h i).totalDegree + (S i).card ≤ f.totalDegree) ∧
          (h i * gridAxisPoly S i).totalDegree ≤ f.totalDegree) →
      f ∈ gridVanishingIdeal S := by
    rintro ⟨h, rfl, _⟩
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (h i) (Ideal.subset_span ⟨i, rfl⟩)
  exact ⟨⟨fun h => hexp_to_mem (heval_to_exp h), hmem_to_eval⟩,
    ⟨heval_to_exp, fun h => hmem_to_eval (hexp_to_mem h)⟩⟩

private theorem sum_pow_div_prod_erase {K : Type u} [Field K] [DecidableEq K]
    (T : Finset K) {d k : ℕ} (hcard : T.card = d + 1) (hk : k ≤ d) :
    ∑ x ∈ T, x ^ k / ∏ b ∈ T.erase x, (x - b) = if k = d then (1 : K) else 0 := by
  have hdeg_lt : (Polynomial.X ^ k : Polynomial K).degree < T.card := by
    rw [Polynomial.degree_X_pow, hcard]
    exact_mod_cast Nat.lt_succ_of_le hk
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff d)
    (Lagrange.eq_interpolate (v := id) (s := T) (f := (Polynomial.X ^ k : Polynomial K))
      (Set.injOn_id _) hdeg_lt)
  rw [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  have hrhs : ∀ x ∈ T,
      (Polynomial.C ((Polynomial.X ^ k : Polynomial K).eval (id x)) *
        Lagrange.basis T id x).coeff d = x ^ k / ∏ b ∈ T.erase x, (x - b) := fun x hx => by
    have hnd : (Lagrange.basis T id x).natDegree = d := by
      rw [Lagrange.natDegree_basis (Set.injOn_id _) hx, hcard, Nat.add_sub_cancel]
    have hlc : (Lagrange.basis T id x).coeff d = (∏ b ∈ T.erase x, (x - b))⁻¹ := by
      rw [← hnd, ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis (Set.injOn_id _) hx]
      rfl
    rw [Polynomial.coeff_C_mul, id, Polynomial.eval_pow, Polynomial.eval_X, hlc, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hrhs] at hcoeff
  simpa only [eq_comm] using hcoeff.symm

/-- Exact multivariate Lagrange grid coefficient formula over every field `K` under
support-maximality of `d` ([Schauz2008], Theorem 3.2; [Lason2010], Theorem 3; specializing to the
total-degree case of [KarasevPetrov2012], Theorem 4). -/
theorem schauz_lason_grid_coeff {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (d : Fin n →₀ ℕ) (S : Fin n → Finset K)
    (hmax : ∀ m ∈ f.support, d ≤ m → m = d) (hcard : ∀ i : Fin n, (S i).card = d i + 1) :
    f.coeff d =
      ∑ x ∈ Fintype.piFinset S,
        MvPolynomial.eval x f / ∏ i : Fin n, ∏ s ∈ (S i).erase (x i), (x i - s) := by
  have hmon : ∀ (m : Fin n →₀ ℕ), (d ≤ m → m = d) →
      (MvPolynomial.monomial m (1 : K)).coeff d =
        ∑ x ∈ Fintype.piFinset S,
          MvPolynomial.eval x (MvPolynomial.monomial m (1 : K)) /
            ∏ i : Fin n, ∏ s ∈ (S i).erase (x i), (x i - s) := fun m hm => by
    have hfactor :
        ∑ x ∈ Fintype.piFinset S,
          MvPolynomial.eval x (MvPolynomial.monomial m (1 : K)) /
            ∏ i : Fin n, ∏ s ∈ (S i).erase (x i), (x i - s) =
        ∏ i : Fin n, ∑ s ∈ S i, s ^ m i / ∏ b ∈ (S i).erase s, (s - b) := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finset.prod_div_distrib]
    rw [hfactor, MvPolynomial.coeff_monomial]
    by_cases hmd : m = d
    · rw [ite_eq_left hmd.symm]
      exact (Finset.prod_eq_one fun i _ => by
        rw [hmd, sum_pow_div_prod_erase (S i) (hcard i) le_rfl, ite_eq_left rfl]).symm
    · rw [ite_eq_right (Ne.symm hmd)]
      have ⟨i₀, hi₀⟩ : ∃ i : Fin n, m i < d i := by
        by_contra hall
        push Not at hall
        exact hmd (hm (Finsupp.le_def.mpr hall))
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [sum_pow_div_prod_erase (S i₀) (hcard i₀) (Nat.le_of_lt hi₀),
          ite_eq_right (Nat.ne_of_lt hi₀)])).symm
  conv_lhs => rw [f.as_sum]
  conv_rhs =>
    arg 2
    ext x
    rw [f.as_sum, map_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [MvPolynomial.coeff_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmul : MvPolynomial.monomial m (f.coeff m) =
      MvPolynomial.C (f.coeff m) * MvPolynomial.monomial m (1 : K) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmul, MvPolynomial.coeff_C_mul, hmon m (hmax m hm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, MvPolynomial.eval_C, div_eq_mul_inv, mul_assoc]

end Cslib.Combinatorics.CombinatorialNullstellensatz
