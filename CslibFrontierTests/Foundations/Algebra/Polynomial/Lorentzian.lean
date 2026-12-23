/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
-- `import all` so `#print axioms` resolves Mathlib's private `dist_nonneg'` leaked through
-- `PseudoMetricSpace.edist` under `backward.privateInPublic` in Lean 4.38.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep

public section

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian`

Concrete non-vacuous witnesses for Lorentzian signature, bivariate Lorentzian characterization
(positive and negative examples), operator closures (`pderiv`, `dirDeriv`, `linearSubst`,
`rename`, `mul`), Newton's ultra-log-concavity on `(X + 1) ^ 3`, and axiom hygiene checks for
every public theorem.
-/

namespace Cslib.Lorentzian.Tests

open Cslib.Lorentzian

/-- Concrete Lorentzian degree-2 polynomial `X 0 * X 1` via `bivHomog`. -/
private noncomputable def prodPoly : MvPolynomial (Fin 2) ℝ :=
  bivHomog 2 (fun k => if k = 1 then 1 else 0)

/-- Concrete non-Lorentzian degree-2 polynomial `X 0 ^ 2 + X 1 ^ 2` via `bivHomog`. -/
private noncomputable def sumSqPoly : MvPolynomial (Fin 2) ℝ :=
  bivHomog 2 (fun k => if k = 0 ∨ k = 2 then 1 else 0)

private lemma prodPoly_isLorentzian : IsLorentzian 2 prodPoly := by
  unfold prodPoly
  rw [isLorentzian_bivHomog_iff]
  refine ⟨fun k _ => by split_ifs <;> norm_num,
    fun i k j hik hkj hjd hai haj => by
      have hi1 : i = 1 := by
        by_contra h
        simp only [h, ↓reduceIte] at hai
        exact lt_irrefl 0 hai
      have hj1 : j = 1 := by
        by_contra h
        simp only [h, ↓reduceIte] at haj
        exact lt_irrefl 0 haj
      omega,
    fun k hk1 hkd => ?_⟩
  have hk : k = 1 := by omega
  subst hk
  norm_num

/-- Witness that `X 0 * X 1` is Lorentzian of degree 2. -/
example : IsLorentzian 2 prodPoly := prodPoly_isLorentzian

/-- Witness that `X 0 ^ 2 + X 1 ^ 2` is NOT Lorentzian of degree 2 (internal zero & ULC). -/
example : ¬ IsLorentzian 2 sumSqPoly := by
  unfold sumSqPoly
  rw [isLorentzian_bivHomog_iff]
  rintro ⟨_, hnozero, _⟩
  have h1 := hnozero 0 1 2 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  norm_num at h1

private lemma prodPoly_ne_zero : prodPoly ≠ 0 := by
  intro h0
  have hc := congrArg (fun P : MvPolynomial (Fin 2) ℝ =>
    P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h0
  have h1 : prodPoly.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
    unfold prodPoly
    rw [coeff_bivHomog]
    simp
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  linarith

/-- Witness for `isLorentzian_iff_isStronglyLogConcave` and `concaveOn_log_and_hessian` on a
nonzero Lorentzian polynomial (`X 0 * X 1`), resolving the `P = 0 ∨ ConcaveOn ...` disjunct via
`prodPoly_ne_zero`. -/
example : IsStronglyLogConcave 2 prodPoly ∧
    ConcaveOn ℝ (posOrthant (Fin 2)) (fun x => Real.log (MvPolynomial.eval x prodPoly)) ∧
    (∀ w ∈ posOrthant (Fin 2), HasAtMostOnePosEig (MvPolynomial.hessian w prodPoly)) :=
  ⟨isLorentzian_iff_isStronglyLogConcave.mp prodPoly_isLorentzian,
    prodPoly_isLorentzian.concaveOn_log_and_hessian.1.resolve_left prodPoly_ne_zero,
    prodPoly_isLorentzian.concaveOn_log_and_hessian.2⟩

/-- Zero-polynomial boundary witness: `IsLorentzian.concaveOn_log_and_hessian` preserves the
positive-orthant Hessian signature unconditionally at `P = 0`, and `prodPoly` has a vanishing
degree-`≤ 2` iterated partial derivative `∂_0^2 (X 0 * X 1) = 0`. -/
example (d : ℕ) :
    (∀ w ∈ posOrthant (Fin 2),
      HasAtMostOnePosEig (MvPolynomial.hessian w (0 : MvPolynomial (Fin 2) ℝ))) ∧
    iterPDeriv (Finsupp.single (0 : Fin 2) 2) prodPoly = 0 := by
  refine ⟨(IsLorentzian.zero d).concaveOn_log_and_hessian.2, ?_⟩
  have hprod : prodPoly = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    unfold prodPoly bivHomog
    simp
  rw [show Finsupp.single (0 : Fin 2) 2 = Finsupp.single 0 1 + Finsupp.single 0 1 by
      rw [← Finsupp.single_add],
    iterPDeriv_add, iterPDeriv_single, iterPDeriv_single, hprod]
  simp [MvPolynomial.pderiv_X]

/-- Witness for `isLorentzian_iff_inStrictLorentzianClosure` and operator closures. -/
example : InStrictLorentzianClosure 2 prodPoly ∧
    IsLorentzian 1 (MvPolynomial.pderiv 0 prodPoly) ∧
    IsLorentzian 1 (dirDeriv (fun _ => 1) prodPoly) ∧
    IsLorentzian 2
      (Cslib.ForMathlib.MvPolynomial.linearSubst (1 : Matrix (Fin 2) (Fin 2) ℝ) prodPoly) ∧
    IsLorentzian 2 (MvPolynomial.rename (fun i : Fin 2 => i) prodPoly) ∧
    IsLorentzian 4 (prodPoly * prodPoly) :=
  ⟨isLorentzian_iff_inStrictLorentzianClosure.mp prodPoly_isLorentzian,
    prodPoly_isLorentzian.pderiv 0,
    prodPoly_isLorentzian.dirDeriv (fun _ => zero_le_one),
    prodPoly_isLorentzian.linearSubst (fun i j => by rw [Matrix.one_apply]; split_ifs <;> norm_num),
    prodPoly_isLorentzian.rename id,
    prodPoly_isLorentzian.mul prodPoly_isLorentzian⟩

/-- Concrete Newton ULC witness on `(X + 1) ^ 3`. -/
example : IsLorentzian 3 (bivHomog 3 ((Polynomial.X + 1 : Polynomial ℝ) ^ 3).coeff) := by
  have hsplit : ((Polynomial.X + 1 : Polynomial ℝ) ^ 3).Splits :=
    (Polynomial.Splits.X_add_C (1 : ℝ)).pow 3
  have hdeg : ((Polynomial.X + 1 : Polynomial ℝ) ^ 3).natDegree ≤ 3 := by
    calc ((Polynomial.X + 1 : Polynomial ℝ) ^ 3).natDegree
        ≤ 3 * (Polynomial.X + 1 : Polynomial ℝ).natDegree := Polynomial.natDegree_pow_le
      _ ≤ 3 * 1 := Nat.mul_le_mul_left 3 (by
          have h1 : (1 : Polynomial ℝ) = Polynomial.C 1 := rfl
          rw [h1, Polynomial.natDegree_X_add_C])
      _ = 3 := Nat.mul_one 3
  have hnn : ∀ k, 0 ≤ ((Polynomial.X + 1 : Polynomial ℝ) ^ 3).coeff k := by
    intro k
    have hexp : (Polynomial.X + 1 : Polynomial ℝ) ^ 3 =
        Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2 +
          Polynomial.C 3 * Polynomial.X + Polynomial.C 1 := by
      rw [map_ofNat, map_one]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> norm_num
  exact (newton_ultraLogConcave_of_splits hsplit hdeg hnn).1

/-- Concrete padded (`p.natDegree < d`) witness for `newton_ultraLogConcave_of_splits` on
`X + 1` padded to degree 3. -/
example : IsLorentzian 3 (bivHomog 3 ((Polynomial.X + 1 : Polynomial ℝ)).coeff) := by
  have hsplit : (Polynomial.X + 1 : Polynomial ℝ).Splits :=
    Polynomial.Splits.X_add_C (1 : ℝ)
  have hdeg : (Polynomial.X + 1 : Polynomial ℝ).natDegree ≤ 3 := by
    have h1 : (1 : Polynomial ℝ) = Polynomial.C 1 := rfl
    rw [h1, Polynomial.natDegree_X_add_C]
    omega
  have hnn : ∀ k, 0 ≤ (Polynomial.X + 1 : Polynomial ℝ).coeff k := by
    intro k
    have h1 : (1 : Polynomial ℝ) = Polynomial.C 1 := rfl
    rw [h1]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> norm_num
  exact (newton_ultraLogConcave_of_splits hsplit hdeg hnn).1

/-- Concrete strictly Lorentzian degree-2 witness `X 0 ^ 2 + 4 * X 0 * X 1 + X 1 ^ 2`. -/
example : IsStrictlyLorentzian 2 (bivHomog 2 (fun k => if k = 1 then 4 else 1)) := by
  let P := bivHomog 2 (fun k => if k = 1 then 4 else 1)
  have hP_eq : P = MvPolynomial.X 0 ^ 2 + MvPolynomial.C 4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 1 ^ 2 := by
    unfold P bivHomog
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hpos : IsAllPosCoeff 2 P := by
    refine ⟨bivHomog_isHomogeneous 2 _, fun α hα => ?_⟩
    rw [coeff_bivHomog]
    have hsum : α 0 + α 1 = 2 := by simpa only [Fin.sum_univ_two] using hα
    simp only [hsum, ↓reduceIte]
    split_ifs <;> norm_num
  have hH00 : MvPolynomial.hessian 0 P 0 0 = 2 := by
    rw [hP_eq]
    simp [MvPolynomial.hessian, MvPolynomial.pderiv_X, map_ofNat]
  have hH01 : MvPolynomial.hessian 0 P 0 1 = 4 := by
    rw [hP_eq]
    simp [MvPolynomial.hessian, MvPolynomial.pderiv_X]
  have hH10 : MvPolynomial.hessian 0 P 1 0 = 4 := by
    rw [hP_eq]
    simp [MvPolynomial.hessian, MvPolynomial.pderiv_X]
  have hH11 : MvPolynomial.hessian 0 P 1 1 = 2 := by
    rw [hP_eq]
    simp [MvPolynomial.hessian, MvPolynomial.pderiv_X, map_ofNat]
  refine ⟨hpos, fun u v hu huv => ?_⟩
  have hdet : dotProduct u ((MvPolynomial.hessian 0 P).mulVec u) *
      dotProduct v ((MvPolynomial.hessian 0 P).mulVec v) -
      (dotProduct u ((MvPolynomial.hessian 0 P).mulVec v)) ^ 2 =
      -12 * (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hH00, hH01, hH10, hH11]
    ring
  have hne : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro hzero
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := by
        intro hu1
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hu0, hu1, zero_mul, add_zero] at hu
        exact lt_irrefl 0 hu
      apply huv (v 1 / u 1)
      ext i
      match i with
      | 0 =>
        simp only [Pi.smul_apply, smul_eq_mul, hu0, mul_zero]
        have : u 1 * v 0 = 0 := by
          rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hzero
          exact hzero
        exact (mul_eq_zero.mp this).resolve_left hu1
      | 1 =>
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ (v 1) hu1).symm
    · apply huv (v 0 / u 0)
      ext i
      match i with
      | 0 =>
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (div_mul_cancel₀ (v 0) hu0).symm
      | 1 =>
        simp only [Pi.smul_apply, smul_eq_mul]
        have hv1 : u 0 * v 1 = v 0 * u 1 := by linarith
        rw [div_mul_eq_mul_div, ← hv1, mul_div_cancel_left₀ _ hu0]
  have hsq : 0 < (u 0 * v 1 - u 1 * v 0) ^ 2 := sq_pos_of_ne_zero hne
  linarith

/-- Degree-3 multivariate Lorentzian witness `X 0 * X 1 * X 2` on `Fin 3` exercising the public
`iterPDeriv` API (`IsLorentzian.iterPDeriv`, `iterPDeriv_add`, `iterPDeriv_single`,
`coeff_iterPDeriv`, `isHomogeneous_iterPDeriv`). -/
example :
    let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    IsLorentzian 3 P ∧
      IsLorentzian 1 (iterPDeriv α P) ∧
      (iterPDeriv α P).IsHomogeneous 1 ∧
      iterPDeriv α P = MvPolynomial.X 2 ∧
      (iterPDeriv α P).coeff (Finsupp.single 2 1) = 1 := by
  have hX1 : MvPolynomial.pderiv 0 prodPoly = MvPolynomial.X (1 : Fin 2) := by
    unfold prodPoly bivHomog
    simp [MvPolynomial.pderiv_X]
  have hX_lor : ∀ i : Fin 3, IsLorentzian 1 (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) := by
    intro i
    have h1 : IsLorentzian 1 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) := by
      rw [← hX1]
      exact prodPoly_isLorentzian.pderiv 0
    simpa only [MvPolynomial.rename_X] using h1.rename (fun _ : Fin 2 => i)
  have hP : IsLorentzian 3
      (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2) :=
    ((hX_lor 0).mul (hX_lor 1)).mul (hX_lor 2)
  let P : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hsum : ∑ i : Fin 3, α i = 2 := by
    simp [α, Fin.sum_univ_three]
  have hiter_eq : iterPDeriv α P = MvPolynomial.X 2 := by
    dsimp only [P, α]
    rw [iterPDeriv_add, iterPDeriv_single, iterPDeriv_single]
    simp [MvPolynomial.pderiv_X]
  have hiter_lor : IsLorentzian 1 (iterPDeriv α P) := by
    simpa only [hsum] using hP.iterPDeriv α (by omega)
  have hiter_hom : (iterPDeriv α P).IsHomogeneous 1 := by
    simpa only [hsum] using isHomogeneous_iterPDeriv hP.isHomogeneous α (by omega)
  have hcoeff : (iterPDeriv α P).coeff (Finsupp.single 2 1) = 1 := by
    rw [hiter_eq, MvPolynomial.coeff_X]
    simp only [↓reduceIte]
  exact ⟨hP, hiter_lor, hiter_hom, hiter_eq, hcoeff⟩

/-! ### Axiom Checks -/

/--
info: 'Cslib.Lorentzian.HasAtMostOnePosEig.transpose_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.HasAtMostOnePosEig.transpose_mul

/--
info: 'Cslib.Lorentzian.HasAtMostOnePosEig.sub_of_quad_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.HasAtMostOnePosEig.sub_of_quad_nonneg

/--
info: 'Cslib.Lorentzian.HasAtMostOnePosEig.strict_sub_of_quad_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.HasAtMostOnePosEig.strict_sub_of_quad_pos

/--
info: 'Cslib.Lorentzian.hasAtMostOnePosEig_of_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.hasAtMostOnePosEig_of_tendsto

/--
info: 'Cslib.Lorentzian.IsLorentzian.zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsLorentzian.zero

/--
info: 'Cslib.Lorentzian.IsStrictlyLorentzian.isLorentzian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsStrictlyLorentzian.isLorentzian

/--
info: 'Cslib.Lorentzian.isLorentzian_iff_isStronglyLogConcave' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.isLorentzian_iff_isStronglyLogConcave

/--
info: 'Cslib.Lorentzian.isLorentzian_iff_inStrictLorentzianClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.isLorentzian_iff_inStrictLorentzianClosure

/--
info: 'Cslib.Lorentzian.IsLorentzian.concaveOn_log_and_hessian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsLorentzian.concaveOn_log_and_hessian

/--
info: 'Cslib.Lorentzian.IsLorentzian.pderiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsLorentzian.pderiv

/--
info: 'Cslib.Lorentzian.IsLorentzian.dirDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsLorentzian.dirDeriv

/--
info: 'Cslib.Lorentzian.IsLorentzian.linearSubst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsLorentzian.linearSubst

/--
info: 'Cslib.Lorentzian.IsLorentzian.rename' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsLorentzian.rename

/--
info: 'Cslib.Lorentzian.IsLorentzian.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsLorentzian.mul

/--
info: 'Cslib.Lorentzian.isLorentzian_bivHomog_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.isLorentzian_bivHomog_iff

/--
info: 'Cslib.Lorentzian.coeff_iterPDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.coeff_iterPDeriv

/--
info: 'Cslib.Lorentzian.iterPDeriv_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.iterPDeriv_zero

/--
info: 'Cslib.Lorentzian.iterPDeriv_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.iterPDeriv_single

/--
info: 'Cslib.Lorentzian.iterPDeriv_add_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.iterPDeriv_add_single

/--
info: 'Cslib.Lorentzian.iterPDeriv_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.iterPDeriv_add

/--
info: 'Cslib.Lorentzian.iterPDeriv_pderiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.iterPDeriv_pderiv

/--
info: 'Cslib.Lorentzian.iterPDeriv_zero_poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.iterPDeriv_zero_poly

/--
info: 'Cslib.Lorentzian.isHomogeneous_iterPDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.isHomogeneous_iterPDeriv

/--
info: 'Cslib.Lorentzian.IsLorentzian.iterPDeriv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.IsLorentzian.iterPDeriv

/--
info: 'Cslib.Lorentzian.coeff_bivHomog' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.coeff_bivHomog

/--
info: 'Cslib.Lorentzian.bivHomog_isHomogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.bivHomog_isHomogeneous

/--
info: 'Cslib.Lorentzian.newton_ultraLogConcave_of_splits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Lorentzian.newton_ultraLogConcave_of_splits

end Cslib.Lorentzian.Tests
