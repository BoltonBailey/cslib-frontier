/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.TranslatedMonomial

/-!
# Characteristic-Free Multivariate Hasse Derivatives

This module defines multivariate Hasse derivatives over any commutative semiring (in arbitrary
characteristic) via `MvPolynomial.shift` without factorial division, and establishes their core
algebraic identities: the Taylor-shift identity, linearity, Leibniz rule, coefficient and monomial
formulas, degree drop, composition rule, shift commutation, and compatibility with homogeneous
components [DvirKoppartySarafSudan2013].

## Main definitions

* `Cslib.Combinatorics.Kakeya.mvHasseDeriv`: multivariate Hasse derivative of order `α`.

## Main results

* `Cslib.Combinatorics.Kakeya.coeff_shift_eq_eval_mvHasseDeriv`: Taylor-shift identity.
* `Cslib.Combinatorics.Kakeya.mvHasseDeriv_mul`: multivariate Hasse Leibniz rule.
* `Cslib.Combinatorics.Kakeya.coeff_mvHasseDeriv`: explicit coefficient formula.
* `Cslib.Combinatorics.Kakeya.mvHasseDeriv_monomial`: explicit monomial formula.
* `Cslib.Combinatorics.Kakeya.totalDegree_mvHasseDeriv_le`: total-degree drop bound.
* `Cslib.Combinatorics.Kakeya.mvHasseDeriv_mvHasseDeriv`: composition rule in all characteristics.
* `Cslib.Combinatorics.Kakeya.shift_mvHasseDeriv`: commutation with variable shifts.
* `Cslib.Combinatorics.Kakeya.homogeneousComponent_mvHasseDeriv`: compatibility with homogeneous
  components.

## References

* [Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
-/

public section

namespace Cslib.Combinatorics.Kakeya

open scoped BigOperators
open Finset
open Cslib.ForMathlib.MvPolynomial (coeff_prod_X_add_C_pow)

section HasseDeriv

variable {σ R : Type*} [CommSemiring R]

/-- Multivariate Hasse derivative of order `α` over any commutative semiring (all characteristics),
defined via `MvPolynomial.shift` as the `α`-coefficient of `P(X + Y)`. -/
@[expose] noncomputable def mvHasseDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  (MvPolynomial.shift (fun i => (MvPolynomial.X i : MvPolynomial σ R)) P).coeff α

/-- Fundamental Taylor-shift identity: the `α`-coefficient of `MvPolynomial.shift a P` equals the
evaluation of `mvHasseDeriv α P` at `a`. -/
theorem coeff_shift_eq_eval_mvHasseDeriv (a : σ → R) (P : MvPolynomial σ R) (α : σ →₀ ℕ) :
    (MvPolynomial.shift a P).coeff α = MvPolynomial.eval a (mvHasseDeriv α P) := by
  have h := MvPolynomial.map_shift (MvPolynomial.aeval a)
    (fun i => (MvPolynomial.X i : MvPolynomial σ R)) P
  have hev : (MvPolynomial.aeval a : MvPolynomial σ R →ₐ[R] R).toRingHom = MvPolynomial.eval a :=
    MvPolynomial.ringHom_ext (fun _ => by simp) (fun _ => by simp)
  rw [mvHasseDeriv, ← MvPolynomial.coeff_map, ← hev]
  simpa only [AlgHom.toRingHom_eq_coe, MvPolynomial.aeval_X] using
    congrArg (fun q => q.coeff α) h.symm

@[simp]
theorem mvHasseDeriv_zero (α : σ →₀ ℕ) : mvHasseDeriv α (0 : MvPolynomial σ R) = 0 := by
  simp only [mvHasseDeriv, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply]

theorem mvHasseDeriv_add (α : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    mvHasseDeriv α (P + Q) = mvHasseDeriv α P + mvHasseDeriv α Q := by
  simp only [mvHasseDeriv, map_add, AddMonoidAlgebra.coeff_add, add_apply]

theorem mvHasseDeriv_smul (α : σ →₀ ℕ) (r : R) (P : MvPolynomial σ R) :
    mvHasseDeriv α (r • P) = r • mvHasseDeriv α P := by
  simp only [mvHasseDeriv, map_smul, AddMonoidAlgebra.coeff_smul, smul_apply]

@[simp]
theorem mvHasseDeriv_zero_order (P : MvPolynomial σ R) :
    mvHasseDeriv (0 : σ →₀ ℕ) P = P := by
  rw [mvHasseDeriv, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  exact RingHom.congr_fun
    (show (MvPolynomial.eval (0 : σ → MvPolynomial σ R)).comp
        (MvPolynomial.shift (fun i => (MvPolynomial.X i : MvPolynomial σ R))).toRingHom =
        RingHom.id (MvPolynomial σ R) from
      MvPolynomial.ringHom_ext (fun _ => by simp [MvPolynomial.shift])
        (fun _ => by simp [MvPolynomial.shift_X])) P

/-- Multivariate Hasse Leibniz rule over any commutative semiring. -/
theorem mvHasseDeriv_mul [DecidableEq σ] (α : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    mvHasseDeriv α (P * Q) =
      ∑ x ∈ Finset.antidiagonal α, mvHasseDeriv x.fst P * mvHasseDeriv x.snd Q := by
  rw [mvHasseDeriv, map_mul, MvPolynomial.coeff_mul]
  rfl

private theorem prod_choose_subset {α : σ →₀ ℕ} {s : Finset σ}
    (hs : α.support ⊆ s) (f : σ → ℕ) :
    ∏ i ∈ α.support, Nat.choose (f i) (α i) = ∏ i ∈ s, Nat.choose (f i) (α i) :=
  Finset.prod_subset hs fun i _ hi => by
    rw [Finsupp.notMem_support_iff.mp hi, Nat.choose_zero_right]

/-- Explicit monomial formula for `mvHasseDeriv`. -/
theorem mvHasseDeriv_monomial (α β : σ →₀ ℕ) (r : R) :
    mvHasseDeriv α (MvPolynomial.monomial β r) =
      MvPolynomial.monomial (β - α)
        (((∏ i ∈ α.support, Nat.choose (β i) (α i) : ℕ) : R) * r) := by
  classical
  have hshift : MvPolynomial.shift (fun i => (MvPolynomial.X i : MvPolynomial σ R))
        (MvPolynomial.monomial β r) =
      MvPolynomial.C (MvPolynomial.C r) *
        ∏ i ∈ β.support, (MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X i)) ^ β i := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    congr 1
    · simp [MvPolynomial.shift, IsScalarTower.algebraMap_apply R (MvPolynomial σ R),
        MvPolynomial.algebraMap_eq]
    · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, MvPolynomial.shift_X]
  rw [mvHasseDeriv, hshift, MvPolynomial.coeff_C_mul, coeff_prod_X_add_C_pow]
  split_ifs with hsub
  · rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← prod_choose_subset hsub,
      ← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _), ← mul_assoc,
      mul_comm (MvPolynomial.C r), ← map_mul, MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    simp_rw [← Finsupp.tsub_apply]
    exact (Finset.prod_subset (Finsupp.support_mono (tsub_le_self : β - α ≤ β)) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
  · obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hsub
    have hlt : β i < α i := by
      have := Finsupp.mem_support_iff.mp hi
      have := Finsupp.notMem_support_iff.mp hni
      omega
    rw [Finset.prod_eq_zero hi (Nat.choose_eq_zero_of_lt hlt), Nat.cast_zero, zero_mul,
      map_zero, mul_zero]

/-- Coefficient formula for `mvHasseDeriv`. -/
theorem coeff_mvHasseDeriv (α γ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (mvHasseDeriv α P).coeff γ =
      ((∏ i ∈ α.support, Nat.choose (γ i + α i) (α i) : ℕ) : R) * P.coeff (γ + α) := by
  classical
  have hsum : mvHasseDeriv α P =
      ∑ β ∈ P.support, mvHasseDeriv α (MvPolynomial.monomial β (P.coeff β)) := by
    conv_lhs => rw [P.as_sum]
    rw [mvHasseDeriv, map_sum, MvPolynomial.coeff_sum]
    rfl
  rw [hsum, MvPolynomial.coeff_sum]
  simp_rw [mvHasseDeriv_monomial, MvPolynomial.coeff_monomial]
  have hcongr : ∑ β ∈ P.support,
        (if γ = β - α then ((∏ i ∈ α.support, Nat.choose (β i) (α i) : ℕ) : R) * P.coeff β
          else 0) =
      ∑ β ∈ P.support,
        if β = γ + α then
          ((∏ i ∈ α.support, Nat.choose (γ i + α i) (α i) : ℕ) : R) * P.coeff β
        else 0 := Finset.sum_congr rfl fun β _ => by
    by_cases hβ : β = γ + α
    · subst hβ
      simp [add_tsub_cancel_right]
    · rw [ite_eq_right hβ]
      split_ifs with hsub
      · obtain ⟨i, hi⟩ : ∃ i, β i < α i := by
          by_contra hall
          push Not at hall
          exact hβ (Finsupp.ext fun i => by
            have h1 := congrArg (fun f : σ →₀ ℕ => f i) hsub
            simp only [Finsupp.tsub_apply, add_apply] at h1 ⊢
            have := hall i
            omega)
        have hzero : ∏ j ∈ α.support, Nat.choose (β j) (α j) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (by omega)) (Nat.choose_eq_zero_of_lt hi)
        rw [hzero, Nat.cast_zero, zero_mul]
      · rfl
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]

/-- Degree bound for `mvHasseDeriv`: differentiating by `α` drops total degree by at least
`α.sum (fun _ k => k)`. -/
theorem totalDegree_mvHasseDeriv_le (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (mvHasseDeriv α P).totalDegree ≤ P.totalDegree - α.sum (fun _ k => k) := by
  refine Finset.sup_le fun γ hγ => ?_
  have hne : (mvHasseDeriv α P).coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
  rw [coeff_mvHasseDeriv] at hne
  have hle :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hle
  omega

/-- If `P.totalDegree < α.sum (fun _ k => k)`, then `mvHasseDeriv α P = 0`. -/
theorem mvHasseDeriv_eq_zero_of_totalDegree_lt {α : σ →₀ ℕ} {P : MvPolynomial σ R}
    (h : P.totalDegree < α.sum (fun _ k => k)) : mvHasseDeriv α P = 0 := by
  ext γ
  rw [coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_zero, zero_apply]
  have hnot : γ + α ∉ P.support := fun hmem => by
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hle
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]

/-- Composition rule for multivariate Hasse derivatives (all characteristics). -/
theorem mvHasseDeriv_mvHasseDeriv (β α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    mvHasseDeriv β (mvHasseDeriv α P) =
      ((∏ i ∈ (α + β).support, Nat.choose (α i + β i) (α i) : ℕ) : R) •
        mvHasseDeriv (α + β) P := by
  ext γ
  rw [coeff_mvHasseDeriv, coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_smul, smul_apply,
    smul_eq_mul, coeff_mvHasseDeriv, ← mul_assoc, ← mul_assoc, add_assoc, add_comm β α]
  congr 1
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  congr 1
  rw [prod_choose_subset (Finsupp.support_mono le_add_self),
    prod_choose_subset (Finsupp.support_mono le_self_add),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_apply, add_apply, mul_comm (Nat.choose (γ i + β i) (β i))]
  have hcm := Nat.choose_mul (n := γ i + (α i + β i)) (k := α i + β i) (s := α i) (by omega)
  rw [show γ i + (α i + β i) - α i = γ i + β i by omega,
    show α i + β i - α i = β i by omega] at hcm
  rw [show γ i + β i + α i = γ i + (α i + β i) by omega, ← hcm, mul_comm]

/-- Shifting commutes with multivariate Hasse derivatives. -/
theorem shift_mvHasseDeriv (a : σ → R) (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.shift a (mvHasseDeriv α P) = mvHasseDeriv α (MvPolynomial.shift a P) := by
  ext γ
  rw [coeff_shift_eq_eval_mvHasseDeriv, mvHasseDeriv_mvHasseDeriv, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, coeff_mvHasseDeriv, coeff_shift_eq_eval_mvHasseDeriv,
    add_comm γ α]
  congr 2
  rw [prod_choose_subset (Finsupp.support_mono le_self_add)]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm]

/-- The `(D - |α|)`-homogeneous component of `mvHasseDeriv α P` equals `mvHasseDeriv α` of the
`D`-homogeneous component of `P`. -/
theorem homogeneousComponent_mvHasseDeriv (α : σ →₀ ℕ) (P : MvPolynomial σ R) {D : ℕ}
    (hα : α.sum (fun _ k => k) ≤ D) :
    MvPolynomial.homogeneousComponent (D - α.sum (fun _ k => k)) (mvHasseDeriv α P) =
      mvHasseDeriv α (MvPolynomial.homogeneousComponent D P) := by
  ext γ
  rw [MvPolynomial.coeff_homogeneousComponent, coeff_mvHasseDeriv, coeff_mvHasseDeriv,
    MvPolynomial.coeff_homogeneousComponent]
  have hiff : γ.degree = D - α.sum (fun _ k => k) ↔ (γ + α).degree = D := by
    change γ.sum (fun _ k => k) = D - α.sum (fun _ k => k) ↔ (γ + α).sum (fun _ k => k) = D
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [mul_zero]

/-- If `P` is homogeneous of degree `D` and `α.sum = D`, then `mvHasseDeriv α P = C (P.coeff α)`. -/
theorem mvHasseDeriv_homogeneous_eq_C {D : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous D) {α : σ →₀ ℕ} (hα : α.sum (fun _ k => k) = D) :
    mvHasseDeriv α P = MvPolynomial.C (P.coeff α) := by
  have h := homogeneousComponent_mvHasseDeriv α P hα.le
  rw [MvPolynomial.homogeneousComponent_eq_self hP, hα, Nat.sub_self,
    MvPolynomial.homogeneousComponent_zero, coeff_mvHasseDeriv] at h
  simpa using h.symm

end HasseDeriv

end Cslib.Combinatorics.Kakeya
