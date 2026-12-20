/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Polynomial/MahlerMeasure.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Root Magnitude and Separation Bounds

This module connects Cauchy's root magnitude bound to explicit rational coefficient bounds on
`ℚ[X]`, relates polynomial discriminants to squared Vandermonde determinants, and establishes
Mignotte-type root-separation lower bounds for squarefree integer and rational polynomials.

## Main definitions

* `Polynomial.coeffSqNorm`: the sum of squares of the integer coefficients of `p : ℤ[X]`.

## Main results

* `Polynomial.norm_lt_cauchyBound_of_forall_coeff_le` and
  `Polynomial.abs_lt_cauchyBound_of_forall_coeff_le`: rational Cauchy root-magnitude bounds for
  complex and real roots of `p : ℚ[X]`.
* `Polynomial.discr_eq_leadingCoeff_pow_mul_det_vandermonde_sq`: discriminant expressed via the
  leading coefficient and squared Vandermonde determinant over any field where `p` splits.
* `Polynomial.mignotte_sep_mahler_complex`, `Polynomial.mignotte_sep_sqNorm_complex`,
  `Polynomial.mignotte_sep_sqNorm_real`, and `Polynomial.mignotte_sep_sqNorm_rat`: Mignotte-type
  root-separation lower bounds via Mahler's measure and Landau's coefficient `ℓ²` inequality.

## References

* [Mahler1964], pp. 257–262 (root-separation lower bound via discriminant, Hadamard's determinant
  inequality, and Mahler's measure; internal lemma/theorem numbers unverified).
* [Mignotte1982], pp. 259–263 (coefficient `ℓ²` root-separation specialization via Landau's
  inequality; internal theorem number unverified).
* [BasuPollackRoy2006] (locator unverified; `Polynomial.mignotte_sep_sqNorm_rat` packages the
  cleared-denominator rational `ℓ²` form for this library).
-/

public section

namespace Polynomial

/-- Sum of squares of the integer coefficients of `p : ℤ[X]`. -/
@[expose] noncomputable def coeffSqNorm (p : ℤ[X]) : ℕ :=
  ∑ i ∈ p.support, (p.coeff i).natAbs ^ 2

/-- `coeffSqNorm p` expressed as a sum over `Finset.range (p.natDegree + 1)`. -/
theorem coeffSqNorm_eq_sum_range (p : ℤ[X]) :
    coeffSqNorm p = ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs ^ 2 :=
  Finset.sum_subset
    (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi)))
    fun _ _ hi => by simp [notMem_support_iff.mp hi]

/-- Real cast of `coeffSqNorm p`. -/
theorem coeffSqNorm_cast_real (p : ℤ[X]) :
    (coeffSqNorm p : ℝ) = ∑ i ∈ p.support, ((p.coeff i : ℝ)) ^ 2 := by
  simp [coeffSqNorm]

/-- If every lower coefficient of `p : ℚ[X]` satisfies `|p.coeff i| ≤ M` (`0 ≤ M`), then every
complex root `z` of `p` satisfies `‖z‖ < M / |p.leadingCoeff| + 1`. -/
theorem norm_lt_cauchyBound_of_forall_coeff_le {p : ℚ[X]} (hp : p ≠ 0) {M : ℚ} (hM0 : 0 ≤ M)
    (hM : ∀ i < p.natDegree, |p.coeff i| ≤ M) {z : ℂ}
    (hz : (p.map (algebraMap ℚ ℂ)).IsRoot z) :
    ‖z‖ < ((M / |p.leadingCoeff| + 1 : ℚ) : ℝ) := by
  have hinj := (algebraMap ℚ ℂ).injective
  refine (NNReal.coe_lt_coe.mpr
    (hz.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff hinj).mpr hp))).trans_le ?_
  simp only [cauchyBound, leadingCoeff_map_of_injective hinj, natDegree_map_eq_of_injective hinj,
    coeff_map, eq_ratCast, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnNorm,
    Complex.norm_ratCast, Rat.cast_add, Rat.cast_div, Rat.cast_abs, Rat.cast_one]
  gcongr
  refine NNReal.coe_le_coe.mpr
    (Finset.sup_le (a := ⟨(M : ℝ), by exact_mod_cast hM0⟩) fun i hi => ?_)
  change ‖((p.coeff i : ℚ) : ℂ)‖ ≤ (M : ℝ)
  rw [Complex.norm_ratCast]
  exact_mod_cast hM i (Finset.mem_range.mp hi)

private theorem map_map_eq {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (p : R[X]) :
    (p.map (algebraMap R S)).map (algebraMap S T) = p.map (algebraMap R T) := by
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- Real-root specialization of `norm_lt_cauchyBound_of_forall_coeff_le`. -/
theorem abs_lt_cauchyBound_of_forall_coeff_le {p : ℚ[X]} (hp : p ≠ 0) {M : ℚ} (hM0 : 0 ≤ M)
    (hM : ∀ i < p.natDegree, |p.coeff i| ≤ M) {r : ℝ}
    (hr : (p.map (algebraMap ℚ ℝ)).IsRoot r) :
    |r| < ((M / |p.leadingCoeff| + 1 : ℚ) : ℝ) := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    norm_lt_cauchyBound_of_forall_coeff_le hp hM0 hM (z := (r : ℂ))
      (map_map_eq (S := ℝ) (T := ℂ) p ▸ hr.map (algebraMap ℝ ℂ))

/-- Under an injective leading-coefficient homomorphism into a domain, polynomial discriminant
commutes with `Polynomial.map`. -/
theorem discr_map_of_leadingCoeff_ne_zero {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {f : R[X]} (hf : 0 < f.degree) (hφ : φ f.leadingCoeff ≠ 0) :
    (f.map φ).discr = φ f.discr := by
  have hdeg := natDegree_map_eq_iff.mpr (Or.inl hφ)
  have hres := resultant_map_map f f.derivative f.natDegree (f.natDegree - 1) φ
  rw [resultant_deriv hf, ← derivative_map, ← hdeg,
    resultant_deriv (degree_map_eq_of_leadingCoeff_ne_zero φ hφ ▸ hf), hdeg,
    leadingCoeff_map_of_leadingCoeff_ne_zero φ hφ] at hres
  simp only [map_mul, map_pow, map_neg, map_one] at hres
  exact mul_left_cancel₀ (by simp [hφ]) hres

/-- Combinatorial identity for the Vandermonde difference product over all ordered pairs `i ≠ j` of
`Fin d`: it equals `(-1) ^ (d * (d - 1) / 2) * (Matrix.vandermonde r).det ^ 2`. -/
private theorem prod_sub_erase_eq_vandermonde_sq {K : Type*} [CommRing K] (d : ℕ)
    (r : Fin d → K) :
    (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, (r i - r j)) =
      (-1 : K) ^ (d * (d - 1) / 2) * (Matrix.vandermonde r).det ^ 2 := by
  have herase (i : Fin d) : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i :=
    Finset.ext fun _ => by simp
  simp_rw [herase, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_Iio.mp h1).asymm (Finset.mem_Ioi.mp h2)), Finset.prod_mul_distrib]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := Finset.Ioi) (fun _ _ => by simp),
    ← Matrix.det_vandermonde]
  have hneg : ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (r i - r j) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, -(r j - r i) :=
    Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => (neg_sub _ _).symm
  simp only [hneg, Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Matrix.det_vandermonde, Fin.card_Ioi, Fin.sum_univ_eq_sum_range (fun k => d - 1 - k),
    Finset.sum_range_reflect (fun k => k), Finset.sum_range_id]
  ring

/-- Discriminant of a splitting polynomial `p : K[X]` of positive degree `d = p.natDegree` in terms
of its leading coefficient and the Vandermonde determinant of its roots `r : Fin d → K`. -/
theorem discr_eq_leadingCoeff_pow_mul_det_vandermonde_sq {K : Type*} [Field K]
    {p : K[X]} (hp : p.Splits) (hd : 0 < p.natDegree) (r : Fin p.natDegree → K)
    (hr : (Finset.univ.val.map r) = p.roots) :
    p.discr = p.leadingCoeff ^ (2 * p.natDegree - 2) * (Matrix.vandermonde r).det ^ 2 := by
  have hp_prod : p = C p.leadingCoeff * ∏ j : Fin p.natDegree, (X - C (r j)) := by
    simpa only [← hr, Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
      hp.eq_prod_roots
  have hderiv_eval (i : Fin p.natDegree) :
      p.derivative.eval (r i) = p.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    conv_lhs => rw [hp_prod, derivative_C_mul, derivative_prod_finset]
    rw [eval_mul, eval_C, eval_finsetSum, Finset.sum_eq_single i]
    · simp only [eval_prod, derivative_X_sub_C, mul_one, eval_sub, eval_X, eval_C]
    · intro a _ hai
      rw [eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ _⟩) (by simp),
        zero_mul]
    · simp
  have hres := resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)
  rw [resultant_eq_prod_eval p p.derivative (p.natDegree - 1) (natDegree_derivative_le p) hp,
    ← hr, Multiset.map_map, ← Finset.prod_eq_multiset_prod] at hres
  simp only [Function.comp_apply, hderiv_eval, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, prod_sub_erase_eq_vandermonde_sq] at hres
  refine (mul_left_cancel₀ (a := (-1 : K) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.leadingCoeff)
    (by simp [leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)]) ?_).symm
  have hpow : p.leadingCoeff * p.leadingCoeff ^ (2 * p.natDegree - 2) =
      p.leadingCoeff ^ (p.natDegree - 1) * p.leadingCoeff ^ p.natDegree := by
    rw [← pow_succ', ← pow_add,
      show 2 * p.natDegree - 2 + 1 = p.natDegree - 1 + p.natDegree by omega]
  rw [← hres]
  linear_combination ((-1 : K) ^ (p.natDegree * (p.natDegree - 1) / 2) *
    (Matrix.vandermonde r).det ^ 2) * hpow

/-- Difference of powers norm bound when `‖y‖ ≤ ‖x‖` and `k < d`. -/
private theorem norm_pow_sub_pow_le {x y : ℂ} (hxy : ‖y‖ ≤ ‖x‖) {k d : ℕ} (hkd : k < d) :
    ‖x ^ k - y ^ k‖ ≤ ‖x - y‖ * (k : ℝ) * (max 1 ‖x‖) ^ (d - 1) := by
  rw [← geom_sum₂_mul x y k, norm_mul, mul_comm ‖_‖ ‖x - y‖, mul_assoc]
  gcongr
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ ((max 1 ‖x‖) ^ (d - 1)) fun m hm => ?_).trans_eq (by simp))
  rw [norm_mul, norm_pow, norm_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖x‖) _)
    (pow_le_pow_left₀ (norm_nonneg _) (hxy.trans (le_max_right 1 ‖x‖)) _) (by positivity)
    (by positivity)).trans (pow_add (max 1 ‖x‖) m (k - 1 - m) ▸ pow_le_pow_right₀
    (le_max_left 1 ‖x‖) (by simp only [Finset.mem_range] at hm; omega))

/-- Bound on `‖(Matrix.vandermonde r).det‖ ^ 2` isolating a pair `r i₀`, `r j₀` of roots. -/
private theorem norm_det_vandermonde_sq_le {d : ℕ} (hd : 2 ≤ d) (r : Fin d → ℂ)
    {i₀ j₀ : Fin d} (hne : i₀ ≠ j₀) :
    ‖(Matrix.vandermonde r).det‖ ^ 2 ≤
      ‖r i₀ - r j₀‖ ^ 2 * ((d : ℝ) ^ (d + 2) / 3) *
        (∏ i : Fin d, max 1 ‖r i‖) ^ (2 * (d - 1)) := by
  wlog hnorm : ‖r i₀‖ ≤ ‖r j₀‖ generalizing i₀ j₀
  · simpa only [norm_sub_rev] using this hne.symm (le_of_not_ge hnorm)
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.vandermonde r
  let W : Matrix (Fin d) (Fin d) ℂ := V.updateRow j₀ (V j₀ + (-1 : ℂ) • V i₀)
  have hhad := Matrix.det_updateRow_add_smul_self V hne.symm (-1 : ℂ) ▸ Matrix.hadamard_det_sq_le W
  have hrow_other (i : Fin d) (hij : i ≠ j₀) :
      ∑ k : Fin d, ‖W i k‖ ^ 2 ≤ (d : ℝ) * (max 1 ‖r i‖) ^ (2 * (d - 1)) :=
    (Finset.sum_le_card_nsmul _ _ ((max 1 ‖r i‖) ^ (2 * (d - 1))) fun k _ => by
      simp only [W, Matrix.updateRow_ne hij, V, Matrix.vandermonde_apply, norm_pow, ← pow_mul,
        mul_comm (k : ℕ) 2]
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖r i‖) _).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖r i‖) (by omega))).trans_eq (by simp)
  have hrow_j0 :
      ∑ k : Fin d, ‖W j₀ k‖ ^ 2 ≤
        ‖r i₀ - r j₀‖ ^ 2 * ((d : ℝ) ^ 3 / 3) * (max 1 ‖r j₀‖) ^ (2 * (d - 1)) := by
    refine (Finset.sum_le_sum
      (g := fun k : Fin d => ‖r i₀ - r j₀‖ ^ 2 * (k : ℝ) ^ 2 * (max 1 ‖r j₀‖) ^ (2 * (d - 1)))
      fun k _ => ?_).trans ?_
    · have hWj : W j₀ k = r j₀ ^ (k : ℕ) - r i₀ ^ (k : ℕ) := by simp [W, V, sub_eq_add_neg]
      rw [hWj, mul_comm 2 (d - 1), pow_mul, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_rev (r j₀) (r i₀) ▸ norm_pow_sub_pow_le hnorm k.isLt) 2
    · simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      gcongr
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) ^ 2)]
      suffices ∀ n : ℕ, ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 from this d
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)] at hhad
  refine hhad.trans ((mul_le_mul hrow_j0 (Finset.prod_le_prod₀
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    fun i hi => hrow_other i (Finset.mem_erase.mp hi).1) (by positivity) (by positivity)).trans_eq
      ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow,
    ← Finset.mul_prod_erase Finset.univ (fun i => max 1 ‖r i‖) (Finset.mem_univ j₀),
    mul_pow, show d + 2 = 3 + (d - 1) by omega, pow_add]
  ring

/-- Mignotte-type root-separation lower bound in terms of the Mahler measure of `p : ℤ[X]`:
any two distinct complex roots `α ≠ β` of `p` (`2 ≤ p.natDegree`,
`(p.map (algebraMap ℤ ℚ)).Separable`) satisfy
`3 ≤ ‖α - β‖ ^ 2 * d ^ (d + 2) * mahlerMeasure (p.map (algebraMap ℤ ℂ)) ^ (2 * (d - 1))`. -/
theorem mignotte_sep_mahler_complex {p : ℤ[X]} (hd : 2 ≤ p.natDegree)
    (hsep : (p.map (algebraMap ℤ ℚ)).Separable) {α β : ℂ}
    (hα : (p.map (algebraMap ℤ ℂ)).IsRoot α) (hβ : (p.map (algebraMap ℤ ℂ)).IsRoot β)
    (hne : α ≠ β) :
    (3 : ℝ) ≤
      ‖α - β‖ ^ 2 * (p.natDegree : ℝ) ^ (p.natDegree + 2) *
        (p.map (algebraMap ℤ ℂ)).mahlerMeasure ^ (2 * (p.natDegree - 1)) := by
  let pC : ℂ[X] := p.map (algebraMap ℤ ℂ)
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hdegC : pC.natDegree = p.natDegree := natDegree_map_eq_of_injective Int.cast_injective p
  have hpC0 : pC ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).mpr hp0
  have hsplits : pC.Splits := IsAlgClosed.splits pC
  let s : Finset ℂ := ⟨pC.roots, nodup_roots
    (map_map_eq (S := ℚ) (T := ℂ) p ▸ hsep.map : (p.map (algebraMap ℤ ℂ)).Separable)⟩
  let e := (s.equivFinOfCardEq hsplits.natDegree_eq_card_roots.symm).symm
  let r : Fin pC.natDegree → ℂ := fun i => (e i).val
  have hr_inj : Function.Injective r := Subtype.val_injective.comp e.injective
  have hr_roots : Finset.univ.val.map r = pC.roots :=
    congrArg Finset.val (a₁ := Finset.univ.map ⟨r, hr_inj⟩) (a₂ := s) (Finset.ext fun x => by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [r]⟩⟩)
  have hvand := norm_det_vandermonde_sq_le (hdegC.symm ▸ hd) r
    (i₀ := e.symm ⟨α, (mem_roots hpC0).mpr hα.eq_zero⟩)
    (j₀ := e.symm ⟨β, (mem_roots hpC0).mpr hβ.eq_zero⟩)
    (fun h => hne (by simpa [r] using congrArg r h))
  simp only [r, Equiv.apply_symm_apply] at hvand
  have hdiscr_vand := discr_eq_leadingCoeff_pow_mul_det_vandermonde_sq hsplits (by omega) r hr_roots
  have hdiscr_ge1 : (1 : ℝ) ≤ ‖pC.discr‖ := by
    have hdiscr_map : pC.discr = ((p.discr : ℤ) : ℂ) :=
      discr_map_of_leadingCoeff_ne_zero (algebraMap ℤ ℂ)
        (natDegree_pos_iff_degree_pos.mp (by omega))
        (by simpa only [eq_intCast, Int.cast_ne_zero] using leadingCoeff_ne_zero.mpr hp0)
    have hne0 : pC.discr ≠ 0 := hdiscr_vand ▸ mul_ne_zero
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hpC0))
      (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hr_inj))
    rw [hdiscr_map, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs fun hz => hne0 (by rw [hdiscr_map, hz, Int.cast_zero])
  rw [hdiscr_vand, norm_mul, norm_pow, norm_pow,
    show 2 * pC.natDegree - 2 = 2 * (pC.natDegree - 1) by omega] at hdiscr_ge1
  suffices (1 : ℝ) ≤ ‖α - β‖ ^ 2 * ((p.natDegree : ℝ) ^ (p.natDegree + 2) / 3) *
      pC.mahlerMeasure ^ (2 * (p.natDegree - 1)) by linarith
  refine hdiscr_ge1.trans ?_
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, ← hr_roots, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod, mul_pow, ← hdegC]
  dsimp only [Function.comp_apply, r]
  exact (mul_le_mul_of_nonneg_left hvand (by positivity)).trans_eq (by ring)

/-- Mignotte-type root-separation lower bound over `ℂ` using the integer coefficient squared norm
`coeffSqNorm p` via Landau's inequality `mahlerMeasure p ≤ √(coeffSqNorm p)`. -/
theorem mignotte_sep_sqNorm_complex {p : ℤ[X]} (hd : 2 ≤ p.natDegree)
    (hsep : (p.map (algebraMap ℤ ℚ)).Separable) {α β : ℂ}
    (hα : (p.map (algebraMap ℤ ℂ)).IsRoot α) (hβ : (p.map (algebraMap ℤ ℂ)).IsRoot β)
    (hne : α ≠ β) :
    (3 : ℝ) ≤
      ‖α - β‖ ^ 2 *
        ((p.natDegree ^ (p.natDegree + 2) * coeffSqNorm p ^ (p.natDegree - 1) : ℕ) : ℝ) := by
  refine (mignotte_sep_mahler_complex hd hsep hα hβ hne).trans ?_
  push_cast
  rw [← mul_assoc, pow_mul]
  gcongr
  refine ((pow_le_pow_left₀ (mahlerMeasure_nonneg _)
    (mahlerMeasure_le_sqrt_sum_sq_norm_coeff _) 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans_eq ?_
  simp [coeffSqNorm_cast_real,
    support_map_of_injective p (f := Int.castRingHom ℂ) Int.cast_injective]

/-- Mignotte-type root-separation lower bound for real roots of `p : ℤ[X]`. -/
theorem mignotte_sep_sqNorm_real {p : ℤ[X]} (hd : 2 ≤ p.natDegree)
    (hsep : (p.map (algebraMap ℤ ℚ)).Separable) {α β : ℝ}
    (hα : (p.map (algebraMap ℤ ℝ)).IsRoot α) (hβ : (p.map (algebraMap ℤ ℝ)).IsRoot β)
    (hne : α ≠ β) :
    (3 : ℝ) ≤
      |α - β| ^ 2 *
        ((p.natDegree ^ (p.natDegree + 2) * coeffSqNorm p ^ (p.natDegree - 1) : ℕ) : ℝ) := by
  have hmap := map_map_eq (S := ℝ) (T := ℂ) p
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    mignotte_sep_sqNorm_complex hd hsep (hmap ▸ hα.map (algebraMap ℝ ℂ))
      (hmap ▸ hβ.map (algebraMap ℝ ℂ)) (fun h => hne (Complex.ofReal_injective h))

/-- Mignotte-type root-separation lower bound for a separable rational polynomial `q : ℚ[X]`
witnessed by a nonzero rational multiple `p.map (algebraMap ℤ ℚ) = C c * q` with `p : ℤ[X]`. -/
theorem mignotte_sep_sqNorm_rat {q : ℚ[X]} {p : ℤ[X]} (hd : 2 ≤ q.natDegree) (hsep : q.Separable)
    {c : ℚ} (hc : c ≠ 0) (hpq : p.map (algebraMap ℤ ℚ) = C c * q) {α β : ℝ}
    (hα : (q.map (algebraMap ℚ ℝ)).IsRoot α) (hβ : (q.map (algebraMap ℚ ℝ)).IsRoot β)
    (hne : α ≠ β) :
    (3 : ℝ) ≤
      |α - β| ^ 2 *
        ((q.natDegree ^ (q.natDegree + 2) * coeffSqNorm p ^ (q.natDegree - 1) : ℕ) : ℝ) := by
  have hdeg_eq : p.natDegree = q.natDegree := by
    rw [← natDegree_map_eq_of_injective (f := algebraMap ℤ ℚ) Int.cast_injective p, hpq,
      natDegree_C_mul hc]
  have hp_sep : (p.map (algebraMap ℤ ℚ)).Separable :=
    hpq ▸ ((separable_C c).mpr hc.isUnit).mul hsep ⟨C c⁻¹, 0, by simp [← C_mul, hc]⟩
  have hroot {r : ℝ} (hr : (q.map (algebraMap ℚ ℝ)).IsRoot r) :
      (p.map (algebraMap ℤ ℝ)).IsRoot r := by
    rw [← map_map_eq (S := ℚ), hpq, Polynomial.map_mul, IsRoot.def, eval_mul, hr.eq_zero, mul_zero]
  simpa only [hdeg_eq] using
    mignotte_sep_sqNorm_real (hdeg_eq.symm ▸ hd) hp_sep (hroot hα) (hroot hβ) hne

end Polynomial
