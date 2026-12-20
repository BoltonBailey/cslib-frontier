/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate (Mathlib, directional preprocessing and multivariate Hensel lifting)

public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateImplicitRoot
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.Units
import CslibFrontier.Foundations.RingTheory.Polynomial.FractionRingCoprime
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Directional Preprocessing and Multivariate Power-Series Factorization

This module establishes directional affine preprocessing of multivariate polynomials, UFD
irreducible power/product decompositions, existence of valid preprocessing parameters preserving
degree, separability, and coprimality, and multivariate Hensel lifting with linear factorization
$P_h(x, y) = \prod_{\alpha \in Z} (y - \varphi_\alpha(x))$ in $(L\llbracket x \rrbracket)[y]$
inside `namespace Cslib.RingTheory.PowerSeries`.

## Main definitions

* `Cslib.RingTheory.PowerSeries.preprocPoly`, `Cslib.RingTheory.PowerSeries.unpreprocPoly`,
  `Cslib.RingTheory.PowerSeries.specZeroPoly`: directional preprocessing $f(x + a y + b)$, left
  inverse $P(x - b, 0)$, and specialization $P(0, y)$.
* `Cslib.RingTheory.PowerSeries.mvPolyToPowerSeriesPoly`,
  `Cslib.RingTheory.PowerSeries.mvHenselRoot`: embedding into $(L\llbracket x \rrbracket)[Y]$ and
  lifted formal power-series root $\varphi_\alpha(x)$.

## Main results

* `Cslib.RingTheory.PowerSeries.exists_pow_mul_not_dvd_of_irreducible`,
  `Cslib.RingTheory.PowerSeries.exists_prod_irreducible_of_ne_zero`,
  `Cslib.RingTheory.PowerSeries.exists_pderiv_ne_zero_of_natCast_ne_zero`,
  `Cslib.RingTheory.PowerSeries.exists_expand_of_forall_pderiv_eq_zero`,
  `Cslib.RingTheory.PowerSeries.exists_pderiv_ne_zero_of_irreducible_perfectField`: irreducible
  decompositions, `p`-th power expansion under vanishing derivatives, and nonvanishing partial
  derivatives.
* `Cslib.RingTheory.PowerSeries.exists_valid_preproc_finset`,
  `Cslib.RingTheory.PowerSeries.exists_valid_preproc_infinite`,
  `Cslib.RingTheory.PowerSeries.exists_valid_preproc_infinite_ext`: quantitative, infinite-field,
  and infinite-extension valid preprocessing parameters.
* `Cslib.RingTheory.PowerSeries.existsUnique_mvPowerSeries_root`,
  `Cslib.RingTheory.PowerSeries.mvHenselRoot_map_algHom`,
  `Cslib.RingTheory.PowerSeries.prod_X_sub_C_mvHenselRoot`,
  `Cslib.RingTheory.PowerSeries.prod_mvHenselRoot_preprocPoly`,
  `Cslib.RingTheory.PowerSeries.truncTotal_prod_eq_truncateTotalDegree`,
  `Cslib.RingTheory.PowerSeries.shift_neg_truncateTotalDegree_of_map_eq_prod_mvHenselRoot`,
  `Cslib.RingTheory.PowerSeries.mvPoly_taylor_factor_pow`,
  `Cslib.RingTheory.PowerSeries.pderiv_hasseDeriv_at_mvHenselRoot`: multivariate Hensel
  factorization, homomorphism functoriality, Vieta-shift and truncated-product factor
  reconstruction, and exact multiplicity reduction via Hasse derivatives.

## References

* [J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013].
* [E. Kaltofen, *Polynomial-time reductions from multivariate to bi- and univariate integral
  polynomial factorization*][Kaltofen1985].
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (homogeneousComponent_totalDegree_ne_zero
  isUnit_iff_totalDegree_eq_zero_of_ne_zero)
open Cslib.ForMathlib.Polynomial (isCoprime_map_fractionRing_of_isRelPrime)

/-! ### Directional affine preprocessing and specialization at $x = 0$ -/

section Preprocessing

/-- Invertible directional shear `x_i ↦ x_i + a_i * y`, `y ↦ y`. -/
private noncomputable def lineShiftAlgEquiv {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  AlgEquiv.ofAlgHom
    (aeval (Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc + C (a i) * X (Fin.last n)))
    (aeval (Fin.lastCases (X (Fin.last n)) fun i => X i.castSucc - C (a i) * X (Fin.last n)))
    (algHom_ext fun k => Fin.lastCases (by simp) (fun i => by simp) k)
    (algHom_ext fun k => Fin.lastCases (by simp) (fun i => by simp) k)

/-- Directional affine preprocessing `f ↦ f(x + a * y + b)` from `n` to `n + 1` variables. -/
@[expose] noncomputable def preprocPoly {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  aeval fun i => X i.castSucc + C (a i) * X (Fin.last n) + C (b i)

/-- Left inverse `P(x, y) ↦ P(x - b, 0)` to `preprocPoly a b`. -/
@[expose] noncomputable def unpreprocPoly {R : Type*} [CommRing R] {n : ℕ} (b : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  aeval (Fin.lastCases 0 fun i => X i - C (b i))

/-- Univariate specialization `P(0, y) ∈ R[y]` of `P : MvPolynomial (Fin (n + 1)) R` as an
`R`-algebra homomorphism. -/
@[expose] noncomputable def specZeroPoly {R : Type*} [CommSemiring R] {n : ℕ} :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] Polynomial R :=
  aeval (Fin.lastCases Polynomial.X fun _ => 0)

@[simp] theorem preprocPoly_X {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) (i : Fin n) :
    preprocPoly a b (X i) = X i.castSucc + C (a i) * X (Fin.last n) + C (b i) := by
  simp [preprocPoly]

theorem specZeroPoly_eq_map_constantCoeff {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) :
    specZeroPoly P = (lastVariableEquiv R n P).map MvPolynomial.constantCoeff := by
  have h : (specZeroPoly : MvPolynomial (Fin (n + 1)) R →ₐ[R] Polynomial R).toRingHom =
      (Polynomial.mapRingHom (MvPolynomial.constantCoeff : MvPolynomial (Fin n) R →+* R)).comp
        (lastVariableEquiv R n).toRingHom :=
    ringHom_ext (fun c => by simp [specZeroPoly, lastVariableEquiv_C]) fun k =>
      Fin.lastCases (by simp [specZeroPoly, lastVariableEquiv_X_last])
        (fun i => by simp [specZeroPoly, lastVariableEquiv_X_castSucc]) k
  exact RingHom.congr_fun h P

@[simp] theorem coeff_specZeroPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    (specZeroPoly P).coeff k = MvPolynomial.constantCoeff ((lastVariableEquiv R n P).coeff k) := by
  rw [specZeroPoly_eq_map_constantCoeff, Polynomial.coeff_map]

private theorem preprocPoly_eq_lineShift_shift {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) : preprocPoly a b f =
      lineShiftAlgEquiv a (MvPolynomial.rename Fin.castSucc (MvPolynomial.shift b f)) := by
  have h : preprocPoly a b = (lineShiftAlgEquiv a).toAlgHom.comp
      ((MvPolynomial.rename Fin.castSucc).comp (MvPolynomial.shift b)) :=
    algHom_ext fun i => by simp [lineShiftAlgEquiv, MvPolynomial.shift, add_right_comm]
  exact AlgHom.congr_fun h f

@[simp] theorem unpreprocPoly_preprocPoly {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) : unpreprocPoly b (preprocPoly a b f) = f := by
  have h : (unpreprocPoly b).comp (preprocPoly a b) = AlgHom.id R (MvPolynomial (Fin n) R) :=
    algHom_ext fun i => by simp [unpreprocPoly]
  exact AlgHom.congr_fun h f

theorem preprocPoly_injective {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    Function.Injective (preprocPoly a b) :=
  Function.LeftInverse.injective (unpreprocPoly_preprocPoly a b)

theorem totalDegree_preprocPoly_le {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    (preprocPoly a b f).totalDegree ≤ f.totalDegree :=
  Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun _ => by total_degree) f

theorem specZeroPoly_map {R S : Type*} [CommSemiring R] [CommSemiring S] {n : ℕ}
    (f : R →+* S) (P : MvPolynomial (Fin (n + 1)) R) :
    specZeroPoly (MvPolynomial.map f P) = (specZeroPoly P).map f := by
  have h : (specZeroPoly : MvPolynomial (Fin (n + 1)) S →ₐ[S] Polynomial S).toRingHom.comp
      (MvPolynomial.map f) =
      (Polynomial.mapRingHom f).comp
        (specZeroPoly : MvPolynomial (Fin (n + 1)) R →ₐ[R] Polynomial R).toRingHom :=
    ringHom_ext (fun c => by simp [specZeroPoly]) fun k =>
      Fin.lastCases (by simp [specZeroPoly]) (fun i => by simp [specZeroPoly]) k
  exact RingHom.congr_fun h P

theorem specZeroPoly_preprocPoly {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (f : MvPolynomial (Fin n) R) :
    specZeroPoly (preprocPoly a b f) =
      aeval (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) f := by
  have h := comp_aeval (R := R)
    (f := fun i : Fin n => X i.castSucc + C (a i) * X (Fin.last n) + C (b i))
    (specZeroPoly : MvPolynomial (Fin (n + 1)) R →ₐ[R] Polynomial R)
  simpa [specZeroPoly, preprocPoly] using DFunLike.congr_fun h f

/-- Directional chain rule for `preprocPoly`: differentiating `f(x + a y + b)` with respect to `y`
equals preprocessing the directional derivative `∑ i, a i * ∂_i f`. -/
theorem pderiv_last_preprocPoly {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (g : MvPolynomial (Fin n) R) :
    MvPolynomial.pderiv (Fin.last n) (preprocPoly a b g) =
      preprocPoly a b (∑ i : Fin n, C (a i) * pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [preprocPoly]
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, ← map_add]
    congr 1
    simp [mul_add, sum_add_distrib]
  | mul_X g₁ j ih =>
    have hC (r : R) : preprocPoly a b (C r) = C r := aeval_C _ r
    have hXj : MvPolynomial.pderiv (Fin.last n) (preprocPoly a b (X j)) = C (a j) := by
      simp [preprocPoly, pderiv_X, Derivation.leibniz]
    have hrhs : preprocPoly a b (∑ i : Fin n, C (a i) * pderiv i (g₁ * X j)) =
        C (a j) * preprocPoly a b g₁ +
          preprocPoly a b (X j) * preprocPoly a b (∑ i : Fin n, C (a i) * pderiv i g₁) := by
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, mul_add,
        sum_add_distrib, map_add, map_sum, map_mul, hC]
      have hs : (∑ x : Fin n, C (a x) *
          (preprocPoly a b g₁ * preprocPoly a b (if j = x then 1 else 0))) =
          C (a j) * preprocPoly a b g₁ := by
        rw [sum_eq_single j (fun k _ hkj => by simp [hkj.symm])
          (fun hnot => False.elim (hnot (mem_univ j)))]
        simp
      rw [hs]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hXj, ih, hrhs]
    ring

/-- Evaluating the `x`-coefficients of `preprocPoly a 0 g` at `b` recovers
`specZeroPoly (preprocPoly a b g)`. -/
theorem specZeroPoly_preprocPoly_eq_map_eval {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)
    (g : MvPolynomial (Fin n) R) :
    specZeroPoly (preprocPoly a b g) =
      (lastVariableEquiv R n (preprocPoly a 0 g)).map (eval b) := by
  rw [specZeroPoly_preprocPoly]
  have hhom : (Polynomial.mapRingHom (eval b)).comp
      ((lastVariableEquiv R n).toRingHom.comp (preprocPoly a 0).toRingHom) =
      (aeval (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i))).toRingHom :=
    ringHom_ext (fun c => by simp [lastVariableEquiv_C]) fun i => by
      simp [preprocPoly, lastVariableEquiv_X_castSucc, lastVariableEquiv_X_last, add_comm]
  exact (RingHom.congr_fun hhom g).symm

theorem coeff_last_preprocPoly_of_totalDegree_le {R : Type*} [CommRing R] {n m : ℕ}
    (a b : Fin n → R) {f : MvPolynomial (Fin n) R} (hf : f.totalDegree ≤ m) :
    (lastVariableEquiv R n (preprocPoly a b f)).coeff m =
      MvPolynomial.C (eval a (homogeneousComponent m f)) := by
  classical
  let factor (i : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
    Polynomial.C (X i + C (b i)) + Polynomial.C (C (a i)) * Polynomial.X
  have hfac_deg (i : Fin n) : (factor i).natDegree ≤ 1 := by
    dsimp only [factor]
    nat_degree
  have hfac_c1 (i : Fin n) : (factor i).coeff 1 = C (a i) := by simp [factor]
  have hpow (i : Fin n) (k : ℕ) :
      (factor i ^ k).natDegree ≤ k ∧ (factor i ^ k).coeff k = C (a i ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 (hfac_deg i)), ?_⟩
      rw [pow_succ, Polynomial.coeff_mul_add_eq_of_natDegree_le ih.1 (hfac_deg i), ih.2,
        hfac_c1 i, pow_succ, map_mul]
  have hprod (s : Fin n →₀ ℕ) (t : Finset (Fin n)) :
      (∏ i ∈ t, factor i ^ s i).natDegree ≤ ∑ i ∈ t, s i ∧
        (∏ i ∈ t, factor i ^ s i).coeff (∑ i ∈ t, s i) = C (∏ i ∈ t, a i ^ s i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hit ih =>
      rw [prod_insert hit, sum_insert hit, prod_insert hit]
      exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hpow i (s i)).1 ih.1),
        by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (hpow i (s i)).1 ih.1,
          (hpow i (s i)).2, ih.2, map_mul]⟩
  have hmon (s : Fin n →₀ ℕ) (hs : s ∈ f.support) :
      (lastVariableEquiv R n (preprocPoly a b (monomial s (f.coeff s)))).coeff m =
        if s.degree = m then C (f.coeff s * ∏ i ∈ s.support, a i ^ s i) else 0 := by
    have hdeg_s : s.degree ≤ m := (le_totalDegree hs).trans hf
    have hmap : lastVariableEquiv R n (preprocPoly a b (monomial s (f.coeff s))) =
        Polynomial.C (C (f.coeff s)) * ∏ i ∈ s.support, factor i ^ s i := by
      rw [preprocPoly, aeval_monomial, algebraMap_eq, map_mul, lastVariableEquiv_C, map_finsuppProd]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      dsimp only
      rw [map_pow]
      congr 1
      simp only [factor, map_add, map_mul, lastVariableEquiv_X_castSucc, lastVariableEquiv_C,
        lastVariableEquiv_X_last]
      ring
    rw [hmap, Polynomial.coeff_C_mul]
    have hp := hprod s s.support
    rw [← Finsupp.degree_apply] at hp
    split_ifs with heq
    · rw [← heq, hp.2, map_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (by omega)), mul_zero]
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr rfl fun s hs => hmon s hs]
  have hhom : eval a (homogeneousComponent m f) =
      ∑ s ∈ f.support, if s.degree = m then f.coeff s * ∏ i ∈ s.support, a i ^ s i else 0 := by
    rw [eval_eq]
    have hsub : (homogeneousComponent m f).support ⊆ f.support := fun s hs => by
      rw [mem_support_iff, coeff_homogeneousComponent] at hs
      by_contra hns
      rw [notMem_support_iff.mp hns, ite_self] at hs
      exact hs rfl
    rw [sum_subset hsub (fun s _ hns => by rw [notMem_support_iff.mp hns, zero_mul])]
    refine sum_congr rfl fun s _ => ?_
    rw [coeff_homogeneousComponent]
    split_ifs <;> simp
  rw [hhom, map_sum]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

end Preprocessing

/-! ### Positive-degree irreducible factorizations and nonvanishing derivatives -/

section IrreducibleDecomposition

/-- Exact multiplicity extraction for an irreducible factor `h` of `f ≠ 0`. -/
theorem exists_pow_mul_not_dvd_of_irreducible {F : Type*} [Field F] {n : ℕ}
    {h f : MvPolynomial (Fin n) F} (hh : Irreducible h) (hf0 : f ≠ 0) (hdvd : h ∣ f) :
    ∃ (e : ℕ) (q : MvPolynomial (Fin n) F),
      1 ≤ e ∧ e * h.totalDegree ≤ f.totalDegree ∧ q ≠ 0 ∧ ¬ h ∣ q ∧ f = h ^ e * q := by
  have hh0 : h ≠ 0 := hh.ne_zero
  have hh_deg : 1 ≤ h.totalDegree := by
    have hnu := hh.not_isUnit
    rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero hh0] at hnu
    omega
  suffices ∀ D (f : MvPolynomial (Fin n) F), f.totalDegree ≤ D → f ≠ 0 → h ∣ f →
      ∃ (e : ℕ) (q : MvPolynomial (Fin n) F),
        1 ≤ e ∧ e * h.totalDegree ≤ f.totalDegree ∧ q ≠ 0 ∧ ¬ h ∣ q ∧ f = h ^ e * q from
    this f.totalDegree f le_rfl hf0 hdvd
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro f hD hf0 hdvd
    obtain ⟨f₁, rfl⟩ := hdvd
    have hf₁0 : f₁ ≠ 0 := right_ne_zero_of_mul hf0
    have hdeg_mul : (h * f₁).totalDegree = h.totalDegree + f₁.totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hh0 hf₁0
    by_cases hdvd₁ : h ∣ f₁
    · obtain ⟨e₁, q, he₁, hdeg₁, hq0, hndvd, rfl⟩ :=
        ih f₁.totalDegree (by omega) f₁ le_rfl hf₁0 hdvd₁
      refine ⟨e₁ + 1, q, by omega, ?_, hq0, hndvd, by ring⟩
      rw [hdeg_mul, Nat.succ_mul, add_comm]
      exact Nat.add_le_add_left hdeg₁ _
    · refine ⟨1, f₁, le_rfl, ?_, hf₁0, hdvd₁, by ring⟩
      rw [one_mul, hdeg_mul]
      omega

/-- Bounded-length decomposition of any `g ≠ 0` over a field into a nonzero scalar and at most
`g.totalDegree` positive-degree irreducible factors. -/
theorem exists_prod_irreducible_of_ne_zero {F : Type*} [Field F] {n : ℕ}
    {g : MvPolynomial (Fin n) F} (hg0 : g ≠ 0) :
    ∃ (c : F) (k : ℕ) (hs : Fin k → MvPolynomial (Fin n) F),
      c ≠ 0 ∧ k ≤ g.totalDegree ∧ g = C c * ∏ j : Fin k, hs j ∧
        ∀ j : Fin k, Irreducible (hs j) ∧ 1 ≤ (hs j).totalDegree ∧ hs j ∣ g := by
  suffices ∀ D (g : MvPolynomial (Fin n) F), g.totalDegree = D → g ≠ 0 →
      ∃ (c : F) (k : ℕ) (hs : Fin k → MvPolynomial (Fin n) F),
        c ≠ 0 ∧ k ≤ g.totalDegree ∧ g = C c * ∏ j : Fin k, hs j ∧
          ∀ j : Fin k, Irreducible (hs j) ∧ 1 ≤ (hs j).totalDegree ∧ hs j ∣ g from
    this g.totalDegree g rfl hg0
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro g hD hg0
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · have hgC : g = C (g.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD
      have hc0 : g.coeff 0 ≠ 0 := fun hc => hg0 (hgC.trans (by rw [hc, map_zero]))
      exact ⟨g.coeff 0, 0, Fin.elim0, hc0, Nat.zero_le _, by simp [← hgC], fun j => Fin.elim0 j⟩
    · have hnu : ¬ IsUnit g := by
        rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero hg0]
        omega
      by_cases hirr : Irreducible g
      · exact ⟨1, 1, fun _ => g, one_ne_zero, hD.symm ▸ hDpos, by simp,
          fun _ => ⟨hirr, hD.symm ▸ hDpos, dvd_rfl⟩⟩
      · rw [irreducible_iff, not_and_or] at hirr
        rcases hirr with hnu' | hfac
        · exact False.elim (hnu' hnu)
        · push Not at hfac
          obtain ⟨a, b, rfl, hna, hnb⟩ := hfac
          have ha0 : a ≠ 0 := left_ne_zero_of_mul hg0
          have hb0 : b ≠ 0 := right_ne_zero_of_mul hg0
          have hadeg : 1 ≤ a.totalDegree := by
            rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero ha0] at hna
            omega
          have hbdeg : 1 ≤ b.totalDegree := by
            rw [isUnit_iff_totalDegree_eq_zero_of_ne_zero hb0] at hnb
            omega
          have hsum : (a * b).totalDegree = a.totalDegree + b.totalDegree :=
            MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
          obtain ⟨c₁, k₁, hs₁, hc₁, hk₁, ha_eq, hspec₁⟩ :=
            ih a.totalDegree (by omega) a rfl ha0
          obtain ⟨c₂, k₂, hs₂, hc₂, hk₂, hb_eq, hspec₂⟩ :=
            ih b.totalDegree (by omega) b rfl hb0
          refine ⟨c₁ * c₂, k₁ + k₂, Fin.append hs₁ hs₂, mul_ne_zero hc₁ hc₂, by omega, ?_, ?_⟩
          · rw [Fin.prod_univ_add]
            simp only [Fin.append_left, Fin.append_right]
            conv_lhs => rw [ha_eq, hb_eq]
            rw [map_mul]
            ring
          · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_)
            · rw [Fin.append_left]
              exact ⟨(hspec₁ j₁).1, (hspec₁ j₁).2.1, dvd_mul_of_dvd_left (hspec₁ j₁).2.2 b⟩
            · rw [Fin.append_right]
              exact ⟨(hspec₂ j₂).1, (hspec₂ j₂).2.1, dvd_mul_of_dvd_right (hspec₂ j₂).2.2 a⟩

private theorem coeff_pderiv_sub_single_one {σ R : Type*} [CommRing R]
    (h : MvPolynomial σ R) (s : σ →₀ ℕ) (i : σ) (hsi : 1 ≤ s i) :
    (pderiv i h).coeff (s - Finsupp.single i 1) = h.coeff s * (s i : R) := by
  classical
  let m₀ : σ →₀ ℕ := s - Finsupp.single i 1
  have hsplit : m₀ + Finsupp.single i 1 = s := by
    ext j
    rcases eq_or_ne j i with rfl | hji <;> simp [m₀, *, Nat.sub_add_cancel hsi]
  have h_nat : m₀ i + 1 = s i := by
    simpa using congrArg (fun u : σ →₀ ℕ => u i) hsplit
  rw [show s - Finsupp.single i 1 = m₀ from rfl, coeff_pderiv, hsplit, ← h_nat, Nat.cast_add,
    Nat.cast_one]

/-- If `1 ≤ h.totalDegree` and positive integers up to `h.totalDegree` do not vanish in `F`, then
some partial derivative `pderiv i h` is nonzero. -/
theorem exists_pderiv_ne_zero_of_natCast_ne_zero {F : Type*} [Field F] {n : ℕ}
    {h : MvPolynomial (Fin n) F} (hh1 : 1 ≤ h.totalDegree)
    (hchar : ∀ k, 1 ≤ k → k ≤ h.totalDegree → (k : F) ≠ 0) :
    ∃ i : Fin n, pderiv i h ≠ 0 := by
  classical
  have hh0 : h ≠ 0 := fun h0 => by simp [h0] at hh1
  obtain ⟨s, hs, hs_sup⟩ := exists_mem_eq_sup h.support (support_nonempty.mpr hh0)
    fun u => u.sum fun _ e => e
  have hs_deg : s.degree = h.totalDegree := hs_sup.symm
  have hs0 : s ≠ 0 := fun h0 => by
    simp [h0] at hs_deg
    omega
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs0
  have hsi1 : 1 ≤ s i := Nat.pos_of_ne_zero hi
  have hsi_le : s i ≤ h.totalDegree := by
    rw [← hs_deg, Finsupp.degree_apply]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  refine ⟨i, fun hp0 => ?_⟩
  have hc : (pderiv i h).coeff (s - Finsupp.single i 1) = 0 := by simp [hp0]
  rw [coeff_pderiv_sub_single_one h s i hsi1] at hc
  exact mul_ne_zero (mem_support_iff.mp hs) (hchar (s i) hsi1 hsi_le) hc

/-- Over a commutative ring without zero divisors of characteristic `p`, if every partial derivative
of `h` vanishes, then `h` lies in the image of `MvPolynomial.expand p`. -/
theorem exists_expand_of_forall_pderiv_eq_zero {σ R : Type*} [CommRing R] [NoZeroDivisors R]
    {p : ℕ} [CharP R p] {h : MvPolynomial σ R} (hall : ∀ i : σ, pderiv i h = 0) :
    ∃ g : MvPolynomial σ R, MvPolynomial.expand p g = h := by
  classical
  have hp_dvd : ∀ s ∈ h.support, ∀ i : σ, p ∣ s i := fun s hs i => by
    rcases Nat.eq_zero_or_pos (s i) with h0 | hpos
    · exact h0 ▸ dvd_zero p
    · have hc : (pderiv i h).coeff (s - Finsupp.single i 1) = 0 := by simp [hall i]
      rw [coeff_pderiv_sub_single_one h s i hpos] at hc
      exact (CharP.cast_eq_zero_iff R p (s i)).mp
        ((mul_eq_zero.mp hc).resolve_left (mem_support_iff.mp hs))
  refine ⟨∑ s ∈ h.support, monomial (s.mapRange (· / p) (Nat.zero_div p)) (h.coeff s), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← h.support_sum_monomial_coeff]
  refine sum_congr rfl fun s hs => ?_
  rw [expand_monomial]
  refine congrArg (fun u => monomial u (h.coeff s)) ?_
  ext i
  simp [Nat.mul_div_cancel' (hp_dvd s hs i)]

/-- Over any perfect field `F`, every irreducible multivariate polynomial `h` has at least one
nonzero partial derivative. -/
theorem exists_pderiv_ne_zero_of_irreducible_perfectField {F : Type*} [Field F] [PerfectField F]
    {n : ℕ} {h : MvPolynomial (Fin n) F} (hh : Irreducible h) :
    ∃ i : Fin n, pderiv i h ≠ 0 := by
  have hh1 : 1 ≤ h.totalDegree := by
    have hnu := (isUnit_iff_totalDegree_eq_zero_of_ne_zero hh.ne_zero).not.mp hh.not_isUnit
    omega
  obtain ⟨p, _⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    have : ExpChar F p := ExpChar.prime hp
    have : PerfectRing F p := PerfectField.toPerfectRing p
    by_contra! hall
    obtain ⟨g₁, hg₁⟩ := exists_expand_of_forall_pderiv_eq_zero hall
    let g : MvPolynomial (Fin n) F := MvPolynomial.map (frobeniusEquiv F p).symm g₁
    have hgp : g ^ p = h := by
      rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.map_expand, MvPolynomial.map_map]
      have hcomp : (frobenius F p).comp (↑(frobeniusEquiv F p).symm : F →+* F) = RingHom.id F :=
        RingHom.ext fun c => frobenius_apply_frobeniusEquiv_symm F p c
      rw [hcomp, MvPolynomial.map_id, hg₁]
    exact not_irreducible_pow hp.ne_one (hgp ▸ hh)
  · have : CharZero F := CharP.charP_to_charZero F
    exact exists_pderiv_ne_zero_of_natCast_ne_zero hh1 fun k _ _ =>
      Nat.cast_ne_zero.mpr (by omega)

end IrreducibleDecomposition

/-! ### Existence of valid directional preprocessing -/

section ValidPreprocessing

private theorem totalDegree_resultant_le {σ R : Type*} [CommRing R]
    (P Q : Polynomial (MvPolynomial σ R)) (d₁ d₂ e₁ e₂ : ℕ)
    (hP : ∀ i ≤ d₁, (P.coeff i).totalDegree ≤ e₁)
    (hQ : ∀ j ≤ d₂, (Q.coeff j).totalDegree ≤ e₂) :
    (Polynomial.resultant P Q d₁ d₂).totalDegree ≤ d₂ * e₁ + d₁ * e₂ := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine totalDegree_finsetSum_le fun π _ => ?_
  have hz (u : ℤˣ) (r : MvPolynomial σ R) : (u • r).totalDegree ≤ r.totalDegree := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  refine (hz (Equiv.Perm.sign π) _).trans ((totalDegree_finsetProd _ _).trans ?_)
  rw [Fin.sum_univ_add]
  have hleft : ∑ j₁ : Fin d₁,
      (Polynomial.sylvester P Q d₁ d₂ (π (Fin.castAdd d₂ j₁)) (Fin.castAdd d₂ j₁)).totalDegree ≤
      d₁ * e₂ :=
    (sum_le_sum fun j₁ _ => by
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with hmem
      · exact hQ _ (by omega)
      · simp).trans_eq (by simp)
  have hright : ∑ j₂ : Fin d₂,
      (Polynomial.sylvester P Q d₁ d₂ (π (Fin.natAdd d₁ j₂)) (Fin.natAdd d₁ j₂)).totalDegree ≤
      d₂ * e₁ :=
    (sum_le_sum fun j₂ _ => by
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs with hmem
      · exact hP _ (by omega)
      · simp).trans_eq (by simp)
  omega

private theorem irreducible_C_polynomial {D : Type*} [CommRing D] [IsDomain D] {h : D}
    (hh : Irreducible h) : Irreducible (Polynomial.C h : Polynomial D) := by
  refine ⟨fun hu => hh.not_isUnit (Polynomial.isUnit_C.mp hu), fun A B hab => ?_⟩
  have hA0 : A ≠ 0 := fun h0 => by simp [h0, hh.ne_zero] at hab
  have hB0 : B ≠ 0 := fun h0 => by simp [h0, hh.ne_zero] at hab
  have hdeg := congrArg Polynomial.natDegree hab
  rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hA0 hB0] at hdeg
  rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : A.natDegree = 0),
    Polynomial.eq_C_of_natDegree_eq_zero (by omega : B.natDegree = 0)] at hab ⊢
  rw [← Polynomial.C_mul] at hab
  exact (hh.isUnit_or_isUnit (Polynomial.C_inj.mp hab)).imp
    Polynomial.isUnit_C.mpr Polynomial.isUnit_C.mpr

private theorem monic_natDegree_C_inv_preprocPoly {F : Type*} [Field F] {n : ℕ}
    (a b : Fin n → F) {h : MvPolynomial (Fin n) F} {c_m : F}
    (hc_eq : c_m = eval a (homogeneousComponent h.totalDegree h)) (hc_m : c_m ≠ 0) :
    let P := C c_m⁻¹ * preprocPoly a b h
    (lastVariableEquiv F n P).Monic ∧ (lastVariableEquiv F n P).natDegree = h.totalDegree := by
  intro P
  set m := h.totalDegree
  have hdeg_le : (lastVariableEquiv F n P).natDegree ≤ m := by
    rw [natDegree_lastVariableEquiv]
    have hpre : (preprocPoly a b h).totalDegree ≤ m := totalDegree_preprocPoly_le a b h
    exact (degreeOf_le_totalDegree _ _).trans (by
      dsimp only [P]
      total_degree)
  have htop : (lastVariableEquiv F n P).coeff m = 1 := by
    dsimp only [P]
    rw [map_mul, lastVariableEquiv_C, Polynomial.coeff_C_mul,
      coeff_last_preprocPoly_of_totalDegree_le a b (le_rfl : h.totalDegree ≤ m),
      ← hc_eq, ← map_mul C, inv_mul_cancel₀ hc_m, map_one]
  have hdeg : (lastVariableEquiv F n P).natDegree = m :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [htop]
      exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

private theorem irreducible_C_inv_preprocPoly {F : Type*} [Field F] {n : ℕ}
    (a b : Fin n → F) {h : MvPolynomial (Fin n) F} (hh : Irreducible h)
    {c_m : F} (hc_m : c_m ≠ 0) : Irreducible (C c_m⁻¹ * preprocPoly a b h) := by
  rw [preprocPoly_eq_lineShift_shift]
  let σ_b : MvPolynomial (Fin n) F ≃ₐ[F] MvPolynomial (Fin n) F :=
    AlgEquiv.ofAlgHom (MvPolynomial.shift b) (MvPolynomial.shift (-b))
      (algHom_ext fun i => by simp [MvPolynomial.shift])
      (algHom_ext fun i => by simp [MvPolynomial.shift])
  have hshift_irr : Irreducible (MvPolynomial.shift b h) :=
    (MulEquiv.irreducible_iff σ_b.toMulEquiv).mpr hh
  have hren_eq : (lastVariableEquiv F n).symm (Polynomial.C (MvPolynomial.shift b h)) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.shift b h) := by
    apply (lastVariableEquiv F n).injective
    rw [AlgEquiv.apply_symm_apply]
    have hhom : (lastVariableEquiv F n).toRingHom.comp
        (MvPolynomial.rename Fin.castSucc : MvPolynomial (Fin n) F →ₐ[F] _).toRingHom =
        Polynomial.C :=
      ringHom_ext (fun c => by simp) (fun i => by simp [lastVariableEquiv_X_castSucc])
    exact (RingHom.congr_fun hhom _).symm
  have hren_irr : Irreducible (MvPolynomial.rename Fin.castSucc (MvPolynomial.shift b h) :
      MvPolynomial (Fin (n + 1)) F) := by
    rw [← hren_eq]
    exact (MulEquiv.irreducible_iff (lastVariableEquiv F n).symm.toMulEquiv).mpr
      (irreducible_C_polynomial hshift_irr)
  have hls_irr := (MulEquiv.irreducible_iff (lineShiftAlgEquiv a).toMulEquiv).mpr hren_irr
  exact (associated_unit_mul_left
    ((lineShiftAlgEquiv a) (MvPolynomial.rename Fin.castSucc (MvPolynomial.shift b h)))
    (C c_m⁻¹) ((inv_ne_zero hc_m).isUnit.map C)).symm.irreducible hls_irr

private theorem resultant_ne_zero_of_isCoprime_map_fractionRing {R : Type*} [CommRing R]
    [IsDomain R] {p g : Polynomial R}
    (hcop : IsCoprime (p.map (algebraMap R (FractionRing R)))
      (g.map (algebraMap R (FractionRing R)))) :
    Polynomial.resultant p g ≠ 0 := by
  intro h0
  have hinj := IsFractionRing.injective R (FractionRing R)
  exact (Polynomial.resultant_eq_zero_iff.mp (by
    rw [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.resultant_map_map, h0, map_zero])).2 hcop

private theorem isCoprime_map_of_eval_resultant_ne_zero {R F : Type*} [CommRing R] [Field F]
    (φ : R →+* F) {p g : Polynomial R} (hLp : φ p.leadingCoeff ≠ 0) (hLg : φ g.leadingCoeff ≠ 0)
    (hRg : φ (Polynomial.resultant p g) ≠ 0) :
    IsCoprime (p.map φ) (g.map φ) := by
  by_contra hnot
  have hp_ne : p.map φ ≠ 0 := fun h0 => hLp (by
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero])
  have hres0 := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp_ne, hnot⟩
  rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hLp,
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ hLg,
    Polynomial.resultant_map_map] at hres0
  exact hRg hres0

/-- Quantitative existence of a non-degenerate direction `a : Fin n → F` in a finite subset `S`:
given a polynomial `h` of degree `m ≤ d` with some `pderiv i₀ h ≠ 0`, any `S` with `d + 1 < #S`
contains `a` with `c_m := eval a (homogeneousComponent m h) ≠ 0` and
`(lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a 0 h)).derivative ≠ 0`. -/
theorem exists_preproc_direction_finset {F : Type*} [Field F] {n d : ℕ}
    {h : MvPolynomial (Fin n) F} (hd : h.totalDegree ≤ d)
    (hpderiv : ∃ i₀ : Fin n, pderiv i₀ h ≠ 0) (S : Finset F) (hS : d + 1 < #S) :
    ∃ a : Fin n → F, (∀ i, a i ∈ S) ∧
      let c_m := eval a (homogeneousComponent h.totalDegree h)
      c_m ≠ 0 ∧ (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a 0 h)).derivative ≠ 0 := by
  classical
  set m := h.totalDegree
  obtain ⟨i₀, hi₀⟩ := hpderiv
  have hh0 : h ≠ 0 := fun h0 => hi₀ (by simp [h0])
  have hdeg_pd : (pderiv i₀ h).totalDegree < #S :=
    (MvPolynomial.totalDegree_pderiv_lt hi₀).trans (hd.trans_lt (by omega))
  obtain ⟨x₀, -, hx₀⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hi₀ hdeg_pd
  let P₁ : MvPolynomial (Fin n) F := homogeneousComponent m h
  have hP₁0 : P₁ ≠ 0 := homogeneousComponent_totalDegree_ne_zero hh0
  let P₂ : MvPolynomial (Fin n) F := ∑ i : Fin n, C (eval x₀ (pderiv i h)) * X i
  have hP₂0 : P₂ ≠ 0 := fun h0 => hx₀ (by
    simpa [P₂, Pi.single_apply] using congrArg (eval (Pi.single i₀ 1)) h0)
  have hP₁_deg : P₁.totalDegree ≤ m := (homogeneousComponent_isHomogeneous m h).totalDegree_le
  have hP₂_deg : P₂.totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => by total_degree
  have hP₁₂_deg : (P₁ * P₂).totalDegree < #S :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hP₁_deg hP₂_deg) |>.trans_lt (by omega)
  obtain ⟨a, haS, ha_ne⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card
      (mul_ne_zero hP₁0 hP₂0) hP₁₂_deg
  rw [map_mul] at ha_ne
  refine ⟨a, haS, left_ne_zero_of_mul ha_ne, ?_⟩
  set c_m := eval a P₁
  have hc_m : c_m ≠ 0 := left_ne_zero_of_mul ha_ne
  have haP₂ : eval a P₂ ≠ 0 := right_ne_zero_of_mul ha_ne
  have hdir_ne : (∑ i : Fin n, C (a i) * pderiv i h) ≠ 0 := by
    intro h0
    apply haP₂
    have hev := congrArg (eval x₀) h0
    simp only [P₂, map_sum, map_mul, eval_C, eval_X, map_zero] at hev ⊢
    rw [← hev]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hder_eq : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a 0 h)).derivative =
      Polynomial.C (C c_m⁻¹) *
        lastVariableEquiv F n (preprocPoly a 0 (∑ i : Fin n, C (a i) * pderiv i h)) := by
    rw [map_mul, lastVariableEquiv_C, Polynomial.derivative_C_mul, ← Polynomial.hasseDeriv_one,
      ← lastVariableEquiv_polyHasseDerivLast, polyHasseDerivLast_one, pderiv_last_preprocPoly]
  rw [hder_eq]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero hc_m)))
    (fun h0 => hdir_ne (preprocPoly_injective a 0
      ((lastVariableEquiv F n).injective (by simpa using h0))))

/-- Quantitative existence of valid preprocessing parameters `(a, b)` in a finite subset `S`.
Given an irreducible polynomial `h` of degree `m ≤ d` with some `pderiv i₀ h ≠ 0` and a polynomial
`q` of degree `≤ D_q` with `¬ h ∣ q`, any subset `S : Finset F` of cardinality strictly greater
than `2 * d * (d + D_q) + d + D_q` contains vectors `a, b : Fin n → F` such that
`P_h := C c_m⁻¹ * preprocPoly a b h` is monic of degree `m` in `y`, irreducible, and its
specialization `specZeroPoly P_h` is monic of degree `m`, separable, and coprime to
`specZeroPoly (preprocPoly a b q)`. -/
theorem exists_valid_preproc_finset {F : Type*} [Field F] {n d D_q : ℕ}
    {h q : MvPolynomial (Fin n) F} (hh : Irreducible h) (hd : h.totalDegree ≤ d)
    (hqd : q.totalDegree ≤ D_q) (hndvd : ¬ h ∣ q)
    (hpderiv : ∃ i₀ : Fin n, pderiv i₀ h ≠ 0)
    (S : Finset F) (hS : 2 * d * (d + D_q) + d + D_q < #S) :
    ∃ (a b : Fin n → F) (c_m : F),
      (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ S) ∧
      c_m = eval a (homogeneousComponent h.totalDegree h) ∧ c_m ≠ 0 ∧
      let P_h := C c_m⁻¹ * preprocPoly a b h
      let P_q := preprocPoly a b q
      (lastVariableEquiv F n P_h).Monic ∧ (lastVariableEquiv F n P_h).natDegree = h.totalDegree ∧
      Irreducible P_h ∧ (specZeroPoly P_h).Monic ∧ (specZeroPoly P_h).natDegree = h.totalDegree ∧
      (specZeroPoly P_h).Separable ∧ specZeroPoly P_q ≠ 0 ∧
      IsCoprime (specZeroPoly P_h) (specZeroPoly P_q) := by
  classical
  set m := h.totalDegree
  have hm_ne : m ≠ 0 := (isUnit_iff_totalDegree_eq_zero_of_ne_zero hh.ne_zero).not.mp hh.not_isUnit
  have hq0 : q ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero h)
  obtain ⟨a, haS, hc_m, hp_h_der_ne⟩ :=
    exists_preproc_direction_finset hd hpderiv S (by nlinarith [Nat.pos_of_ne_zero hm_ne])
  set c_m := eval a (homogeneousComponent m h)
  let R_x := MvPolynomial (Fin n) F
  let K_x := FractionRing R_x
  let H₀ := C c_m⁻¹ * preprocPoly a 0 h
  let Q₀ := preprocPoly a 0 q
  let p_h : Polynomial R_x := lastVariableEquiv F n H₀
  let p_q : Polynomial R_x := lastVariableEquiv F n Q₀
  change p_h.derivative ≠ 0 at hp_h_der_ne
  have hQ₀_deg : Q₀.totalDegree ≤ D_q := (totalDegree_preprocPoly_le a 0 q).trans hqd
  obtain ⟨hp_h_mon, hp_h_deg⟩ := monic_natDegree_C_inv_preprocPoly a 0 rfl hc_m
  have hp_hK_irr : Irreducible (p_h.map (algebraMap R_x K_x)) :=
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hp_h_mon).mp
      ((MulEquiv.irreducible_iff (lastVariableEquiv F n).toMulEquiv).mpr
        (irreducible_C_inv_preprocPoly a 0 hh hc_m))
  have hp_q_ne : p_q ≠ 0 := fun h0 =>
    hq0 (preprocPoly_injective a 0
      ((lastVariableEquiv F n).injective (by simpa [p_q, Q₀] using h0)))
  have hcop_derK : IsCoprime (p_h.map (algebraMap R_x K_x))
      (p_h.derivative.map (algebraMap R_x K_x)) := by
    refine (Irreducible.coprime_iff_not_dvd hp_hK_irr).mpr fun hdvd => ?_
    have hinj := IsFractionRing.injective R_x K_x
    have hle := Polynomial.natDegree_le_of_dvd hdvd fun h0 =>
      hp_h_der_ne (Polynomial.map_injective _ hinj (by simpa using h0))
    rw [hp_h_mon.natDegree_map, Polynomial.natDegree_map_eq_of_injective hinj] at hle
    exact (Polynomial.natDegree_derivative_lt (hp_h_deg.symm ▸ hm_ne)).not_ge hle
  have hcop_qK : IsCoprime (p_h.map (algebraMap R_x K_x)) (p_q.map (algebraMap R_x K_x)) := by
    refine (Irreducible.coprime_iff_not_dvd hp_hK_irr).mpr fun hdvdK => ?_
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hp_h_mon.map _),
      ← Polynomial.map_modByMonic _ hp_h_mon] at hdvdK
    obtain ⟨u, hu⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hp_h_mon).mp
      (Polynomial.map_injective _ (IsFractionRing.injective R_x K_x) (by simpa using hdvdK))
    have h2 := congrArg (fun w => unpreprocPoly 0 ((lastVariableEquiv F n).symm w)) hu
    dsimp only [p_q, p_h, Q₀, H₀] at h2
    simp only [AlgEquiv.symm_apply_apply, map_mul, unpreprocPoly_preprocPoly] at h2
    rw [show unpreprocPoly 0 (C c_m⁻¹ : MvPolynomial (Fin (n + 1)) F) = C c_m⁻¹ by
      simp [unpreprocPoly]] at h2
    exact hndvd ⟨C c_m⁻¹ * unpreprocPoly 0 ((lastVariableEquiv F n).symm u),
      by linear_combination h2⟩
  have hp_h_coeff_deg (i : ℕ) : (p_h.coeff i).totalDegree ≤ d :=
    (totalDegree_coeff_lastVariableEquiv_le H₀ i).trans
      (((totalDegree_mul _ _).trans (by simpa using totalDegree_preprocPoly_le a 0 h)).trans hd)
  have hp_der_coeff_deg (j : ℕ) : (p_h.derivative.coeff j).totalDegree ≤ d := by
    rw [Polynomial.coeff_derivative, show ((j : R_x) + 1) = C ((j : F) + 1) by simp]
    have := hp_h_coeff_deg (j + 1)
    total_degree
  have hp_q_coeff_deg (j : ℕ) : (p_q.coeff j).totalDegree ≤ D_q :=
    (totalDegree_coeff_lastVariableEquiv_le Q₀ j).trans hQ₀_deg
  have hR₁_deg : (Polynomial.resultant p_h p_h.derivative).totalDegree ≤ 2 * d * d :=
    (totalDegree_resultant_le p_h p_h.derivative p_h.natDegree p_h.derivative.natDegree d d
      (fun i _ => hp_h_coeff_deg i) (fun j _ => hp_der_coeff_deg j)).trans
      (by nlinarith [hp_h_deg.le.trans hd,
        (Polynomial.natDegree_derivative_le p_h).trans (Nat.sub_le _ _)])
  have hR₂_deg : (Polynomial.resultant p_h p_q).totalDegree ≤ 2 * d * D_q :=
    (totalDegree_resultant_le p_h p_q p_h.natDegree p_q.natDegree d D_q
      (fun i _ => hp_h_coeff_deg i) (fun j _ => hp_q_coeff_deg j)).trans
      (by nlinarith [hp_h_deg.le.trans hd,
        (natDegree_lastVariableEquiv Q₀).symm ▸ (degreeOf_le_totalDegree _ _).trans hQ₀_deg])
  have hBad_ne : Polynomial.resultant p_h p_h.derivative * Polynomial.resultant p_h p_q *
      p_h.derivative.leadingCoeff * p_q.leadingCoeff ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Polynomial.leadingCoeff_eq_zero, not_or]
    exact ⟨⟨⟨resultant_ne_zero_of_isCoprime_map_fractionRing hcop_derK,
      resultant_ne_zero_of_isCoprime_map_fractionRing hcop_qK⟩, hp_h_der_ne⟩, hp_q_ne⟩
  have hBad_deg : (Polynomial.resultant p_h p_h.derivative * Polynomial.resultant p_h p_q *
      p_h.derivative.leadingCoeff * p_q.leadingCoeff).totalDegree < #S := by
    have : p_h.derivative.leadingCoeff.totalDegree ≤ d := hp_der_coeff_deg _
    have : p_q.leadingCoeff.totalDegree ≤ D_q := hp_q_coeff_deg _
    exact (show _ ≤ 2 * d * d + 2 * d * D_q + d + D_q by total_degree).trans_lt (by nlinarith)
  obtain ⟨b, hbS, hb_ne⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hBad_ne hBad_deg
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hb_ne
  obtain ⟨⟨⟨hbR₁, hbR₂⟩, hbL₁⟩, hbL₂⟩ := hb_ne
  refine ⟨a, b, c_m, haS, hbS, rfl, hc_m, ?_⟩
  have hspec_Ph : specZeroPoly (C c_m⁻¹ * preprocPoly a b h) = p_h.map (eval b) := by
    rw [map_mul, specZeroPoly_preprocPoly_eq_map_eval]
    simp [specZeroPoly, p_h, H₀, lastVariableEquiv_C, Polynomial.map_mul]
  obtain ⟨hPh_mon, hPh_deg⟩ := monic_natDegree_C_inv_preprocPoly a b rfl hc_m
  have hp_h_L : eval b p_h.leadingCoeff ≠ 0 := by
    rw [show p_h.leadingCoeff = 1 from hp_h_mon.leadingCoeff, map_one]
    exact one_ne_zero
  exact ⟨hPh_mon, hPh_deg, irreducible_C_inv_preprocPoly a b hh hc_m,
    hspec_Ph ▸ hp_h_mon.map (eval b),
    by rw [hspec_Ph, hp_h_mon.natDegree_map, hp_h_deg],
    by rw [Polynomial.Separable, hspec_Ph, Polynomial.derivative_map]
       exact isCoprime_map_of_eval_resultant_ne_zero (eval b) hp_h_L hbL₁ hbR₁,
    fun h0 => hbL₂ (by
      simpa [specZeroPoly_preprocPoly_eq_map_eval, p_q, Q₀] using
        congrArg (fun p => p.coeff p_q.natDegree) h0),
    hspec_Ph ▸ (specZeroPoly_preprocPoly_eq_map_eval a b q) ▸
      isCoprime_map_of_eval_resultant_ne_zero (eval b) hp_h_L hbL₂ hbR₂⟩

/-- Infinite-field corollary of `exists_valid_preproc_finset` (independent of `q.totalDegree`). -/
theorem exists_valid_preproc_infinite {F : Type*} [Field F] [Infinite F] {n : ℕ}
    {h q : MvPolynomial (Fin n) F} (hh : Irreducible h) (hndvd : ¬ h ∣ q)
    (hpderiv : ∃ i₀ : Fin n, pderiv i₀ h ≠ 0) :
    ∃ (a b : Fin n → F) (c_m : F),
      c_m = eval a (homogeneousComponent h.totalDegree h) ∧ c_m ≠ 0 ∧
      let P_h := C c_m⁻¹ * preprocPoly a b h
      let P_q := preprocPoly a b q
      (lastVariableEquiv F n P_h).Monic ∧ (lastVariableEquiv F n P_h).natDegree = h.totalDegree ∧
      Irreducible P_h ∧ (specZeroPoly P_h).Monic ∧ (specZeroPoly P_h).natDegree = h.totalDegree ∧
      (specZeroPoly P_h).Separable ∧ specZeroPoly P_q ≠ 0 ∧
      IsCoprime (specZeroPoly P_h) (specZeroPoly P_q) := by
  let B := 2 * h.totalDegree * (h.totalDegree + q.totalDegree) + h.totalDegree + q.totalDegree + 1
  let S := (range B).map (Infinite.natEmbedding F)
  obtain ⟨a, b, c_m, -, -, hrest⟩ :=
    exists_valid_preproc_finset hh le_rfl le_rfl hndvd hpderiv S (by simp [S, B])
  exact ⟨a, b, c_m, hrest⟩

/-- Generic shear equivalence mapping `MvPolynomial (Option (Fin n ⊕ Fin n)) F` to
`Polynomial (MvPolynomial (Fin n ⊕ Fin n) F)` so that `X (some (Sum.inr i))` becomes
`C (X (Sum.inr i)) + C (X (Sum.inl i)) * X`. -/
private noncomputable def genericPreprocEquiv (F : Type*) [CommRing F] (n : ℕ) :
    MvPolynomial (Option (Fin n ⊕ Fin n)) F ≃ₐ[F] Polynomial (MvPolynomial (Fin n ⊕ Fin n) F) :=
  let σ_big := Option (Fin n ⊕ Fin n)
  let shearHom : MvPolynomial σ_big F →ₐ[F] MvPolynomial σ_big F :=
    aeval fun v => Option.elim v (X none) (Sum.elim (fun i => X (some (Sum.inl i)))
      fun i => X (some (Sum.inr i)) + X (some (Sum.inl i)) * X none)
  let unshearHom : MvPolynomial σ_big F →ₐ[F] MvPolynomial σ_big F :=
    aeval fun v => Option.elim v (X none) (Sum.elim (fun i => X (some (Sum.inl i)))
      fun i => X (some (Sum.inr i)) - X (some (Sum.inl i)) * X none)
  let shearEquiv : MvPolynomial σ_big F ≃ₐ[F] MvPolynomial σ_big F :=
    AlgEquiv.ofAlgHom shearHom unshearHom
      (algHom_ext fun v => by cases v with
        | none => simp [shearHom, unshearHom]
        | some s => cases s <;> simp [shearHom, unshearHom])
      (algHom_ext fun v => by cases v with
        | none => simp [shearHom, unshearHom]
        | some s => cases s <;> simp [shearHom, unshearHom])
  shearEquiv.trans (MvPolynomial.optionEquivLeft F (Fin n ⊕ Fin n))

private theorem genericPreprocEquiv_rename_inr {F : Type*} [CommRing F] {n : ℕ}
    (f₀ : MvPolynomial (Fin n) F) :
    genericPreprocEquiv F n (MvPolynomial.rename (fun i => some (Sum.inr i)) f₀) =
      aeval (fun i => Polynomial.C (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) +
        Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) F) * Polynomial.X) f₀ := by
  have hhom : ((genericPreprocEquiv F n).toAlgHom.comp
      (MvPolynomial.rename (fun i => some (Sum.inr i)))) =
      aeval (fun i => Polynomial.C (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) +
        Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) F) * Polynomial.X) :=
    algHom_ext fun i => by
      simp only [genericPreprocEquiv, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
        Function.comp_apply, rename_X, AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply,
        aeval_X, Option.elim_some, Sum.elim_inr, map_add, map_mul]
      rw [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_some,
        MvPolynomial.optionEquivLeft_X_none]
  exact AlgHom.congr_fun hhom f₀

private theorem map_genericPreprocEquiv_eq_specZeroPoly {F L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} (a b : Fin n → L) (f₀ : MvPolynomial (Fin n) F) :
    (genericPreprocEquiv F n (MvPolynomial.rename (fun i => some (Sum.inr i)) f₀)).map
        ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L))) =
      specZeroPoly (preprocPoly a b (MvPolynomial.map (algebraMap F L) f₀)) := by
  let ι : F →+* L := algebraMap F L
  let φ_ab : MvPolynomial (Fin n ⊕ Fin n) F →+* L := (eval (Sum.elim a b)).comp (MvPolynomial.map ι)
  rw [genericPreprocEquiv_rename_inr, specZeroPoly_preprocPoly]
  have hΛ : (Polynomial.mapRingHom φ_ab).comp
      (aeval (fun i => Polynomial.C (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) F) +
        Polynomial.C (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) F) * Polynomial.X)).toRingHom =
      (aeval (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)) :
        MvPolynomial (Fin n) L →ₐ[L] _).toRingHom.comp (MvPolynomial.map ι) :=
    ringHom_ext (fun c => by simp [φ_ab, Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq])
      fun i => by
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, aeval_X, MvPolynomial.map_X]
        change Polynomial.map φ_ab
            (Polynomial.C (X (Sum.inr i)) + Polynomial.C (X (Sum.inl i)) * Polynomial.X) =
          Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)
        simp [φ_ab, add_comm]
  exact RingHom.congr_fun hΛ f₀

private theorem valid_preproc_of_generic_eval_ne_zero {F L : Type*} [Field F] [Field L]
    [Algebra F L] {n : ℕ} {g q : MvPolynomial (Fin n) F}
    {P_G P_Q : Polynomial (MvPolynomial (Fin n ⊕ Fin n) F)}
    (hPG_def : P_G = genericPreprocEquiv F n (MvPolynomial.rename (fun i => some (Sum.inr i)) g))
    (hPQ_def : P_Q = genericPreprocEquiv F n (MvPolynomial.rename (fun i => some (Sum.inr i)) q))
    (hPG_deg : P_G.natDegree = g.totalDegree) (a b : Fin n → L)
    (hφR₁ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L)))
      (Polynomial.resultant P_G P_G.derivative) ≠ 0)
    (hφR₂ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L)))
      (Polynomial.resultant P_G P_Q) ≠ 0)
    (hφL₀ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L))) P_G.leadingCoeff ≠ 0)
    (hφL₁ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L)))
      P_G.derivative.leadingCoeff ≠ 0)
    (hφL₂ : ((eval (Sum.elim a b)).comp (MvPolynomial.map (algebraMap F L))) P_Q.leadingCoeff ≠ 0) :
    let g_L := MvPolynomial.map (algebraMap F L) g
    let q_L := MvPolynomial.map (algebraMap F L) q
    let c_m := eval a (homogeneousComponent g.totalDegree g_L)
    let P_g := C c_m⁻¹ * preprocPoly a b g_L
    let P_q := preprocPoly a b q_L
    c_m = eval a (homogeneousComponent g.totalDegree g_L) ∧ c_m ≠ 0 ∧
    (lastVariableEquiv L n P_g).Monic ∧ (lastVariableEquiv L n P_g).natDegree = g.totalDegree ∧
    (specZeroPoly P_g).Monic ∧ (specZeroPoly P_g).natDegree = g.totalDegree ∧
    (specZeroPoly P_g).Separable ∧ IsCoprime (specZeroPoly P_g) (specZeroPoly P_q) := by
  let ι : F →+* L := algebraMap F L
  let φ_ab : MvPolynomial (Fin n ⊕ Fin n) F →+* L := (eval (Sum.elim a b)).comp (MvPolynomial.map ι)
  set g_L := MvPolynomial.map ι g
  set m := g.totalDegree
  have hgL_deg : g_L.totalDegree = m := by
    simp only [g_L, m, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ ι.injective]
  set c_m : L := eval a (homogeneousComponent m g_L)
  have hmap_g : P_G.map φ_ab = specZeroPoly (preprocPoly a b g_L) :=
    hPG_def ▸ map_genericPreprocEquiv_eq_specZeroPoly a b g
  have hmap_q : P_Q.map φ_ab = specZeroPoly (preprocPoly a b (MvPolynomial.map ι q)) :=
    hPQ_def ▸ map_genericPreprocEquiv_eq_specZeroPoly a b q
  have hPG_lc : P_G.coeff m = P_G.leadingCoeff := by
    rw [← hPG_deg]
    rfl
  have hc_m_eq_L₀ : c_m = φ_ab P_G.leadingCoeff := by
    have h1 := congrArg (fun P => P.coeff m) hmap_g
    rw [Polynomial.coeff_map, hPG_lc, coeff_specZeroPoly,
      coeff_last_preprocPoly_of_totalDegree_le a b hgL_deg.le, constantCoeff_C] at h1
    exact h1.symm
  have hc_m_ne : c_m ≠ 0 := hc_m_eq_L₀ ▸ hφL₀
  set P_g := C c_m⁻¹ * preprocPoly a b g_L
  have hc_eq : c_m = eval a (homogeneousComponent g_L.totalDegree g_L) := by rw [hgL_deg]
  obtain ⟨hPg_mon, hPg_deg⟩ := monic_natDegree_C_inv_preprocPoly a b hc_eq hc_m_ne
  rw [hgL_deg] at hPg_deg
  have hspec_Pg_eq : specZeroPoly P_g = Polynomial.C c_m⁻¹ * P_G.map φ_ab := by
    rw [show P_g = C c_m⁻¹ * preprocPoly a b g_L from rfl, map_mul,
      show specZeroPoly (C c_m⁻¹) = Polynomial.C c_m⁻¹ by simp [specZeroPoly], ← hmap_g]
  have hspec_deg : (specZeroPoly P_g).natDegree = m := by
    rw [hspec_Pg_eq, Polynomial.natDegree_C_mul (inv_ne_zero hc_m_ne),
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ_ab hφL₀, hPG_deg]
  have hu : IsUnit (Polynomial.C c_m⁻¹ : Polynomial L) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero hc_m_ne).isUnit
  have hPG_sep : (P_G.map φ_ab).Separable := by
    rw [Polynomial.Separable, Polynomial.derivative_map]
    exact isCoprime_map_of_eval_resultant_ne_zero φ_ab hφL₀ hφL₁ hφR₁
  refine ⟨rfl, hc_m_ne, hPg_mon, hPg_deg, ?_, hspec_deg, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hspec_deg, hspec_Pg_eq,
      Polynomial.coeff_C_mul, Polynomial.coeff_map, hPG_lc, ← hc_m_eq_L₀, inv_mul_cancel₀ hc_m_ne]
  · rw [hspec_Pg_eq, Polynomial.Separable, Polynomial.derivative_C_mul]
    exact (isCoprime_mul_unit_left_left hu _ _).mpr
      ((isCoprime_mul_unit_left_right hu _ _).mpr hPG_sep)
  · rw [hspec_Pg_eq, ← hmap_q]
    exact (isCoprime_mul_unit_left_left hu _ _).mpr
      (isCoprime_map_of_eval_resultant_ne_zero φ_ab hφL₀ hφL₂ hφR₂)

/-- Over any field `F` (possibly finite) and any infinite extension `L / F`, an irreducible
polynomial `g ∈ F[X]` with some nonzero partial derivative and `q ∈ F[X]` with `¬ g ∣ q` admit
affine preprocessing parameters `a, b : Fin n → L` over `L` preserving degree, separability, and
coprimality. -/
theorem exists_valid_preproc_infinite_ext {F L : Type*} [Field F] [Field L] [Infinite L]
    [Algebra F L] {n : ℕ} {g q : MvPolynomial (Fin n) F} (hg_irr : Irreducible g)
    (hndvd : ¬ g ∣ q) (hpderiv : ∃ i₀ : Fin n, pderiv i₀ g ≠ 0) :
    ∃ (a b : Fin n → L) (c_m : L),
      let g_L := MvPolynomial.map (algebraMap F L) g
      let q_L := MvPolynomial.map (algebraMap F L) q
      let P_g := C c_m⁻¹ * preprocPoly a b g_L
      let P_q := preprocPoly a b q_L
      c_m = eval a (homogeneousComponent g.totalDegree g_L) ∧ c_m ≠ 0 ∧
      (lastVariableEquiv L n P_g).Monic ∧ (lastVariableEquiv L n P_g).natDegree = g.totalDegree ∧
      (specZeroPoly P_g).Monic ∧ (specZeroPoly P_g).natDegree = g.totalDegree ∧
      (specZeroPoly P_g).Separable ∧ IsCoprime (specZeroPoly P_g) (specZeroPoly P_q) := by
  classical
  let ι : F →+* L := algebraMap F L
  set g_L := MvPolynomial.map ι g
  set m := g.totalDegree
  have hm_ne : m ≠ 0 := (isUnit_iff_totalDegree_eq_zero_of_ne_zero hg_irr.ne_zero).not.mp
    hg_irr.not_isUnit
  have hq0 : q ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero g)
  have hgL_deg : g_L.totalDegree = m := by
    simp only [g_L, m, totalDegree, support_map_of_injective _ ι.injective]
  have hgL_ne : g_L ≠ 0 := (map_injective ι ι.injective).ne_iff' (map_zero _) |>.mpr hg_irr.ne_zero
  obtain ⟨i₀, hi₀⟩ := hpderiv
  let R_AX := MvPolynomial (Fin n ⊕ Fin n) F
  let embVar : Fin n → Option (Fin n ⊕ Fin n) := fun i => some (Sum.inr i)
  let eqS : Fin n ≃ Set.range embVar :=
    Equiv.ofInjective embVar ((Option.some_injective _).comp Sum.inr_injective)
  have hg_emb_irr : Irreducible (rename embVar g) := by
    rw [show rename embVar g =
      rename ((↑) : Set.range embVar → Option (Fin n ⊕ Fin n)) (rename eqS g) by
        rw [rename_rename]
        rfl]
    exact ((prime_rename_iff _).mpr ((MulEquiv.prime_iff (renameEquiv F eqS).toMulEquiv).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr))).irreducible
  let retractHom : MvPolynomial (Option (Fin n ⊕ Fin n)) F →ₐ[F] MvPolynomial (Fin n) F :=
    aeval fun v => Option.elim v 0 (Sum.elim 0 X)
  have hretract (f₀ : MvPolynomial (Fin n) F) : retractHom (rename embVar f₀) = f₀ :=
    AlgHom.congr_fun (show retractHom.comp (rename embVar) = AlgHom.id F _ from
      algHom_ext fun i => by simp [retractHom, embVar]) f₀
  let P_G : Polynomial R_AX := genericPreprocEquiv F n (rename embVar g)
  let P_Q : Polynomial R_AX := genericPreprocEquiv F n (rename embVar q)
  have hPG_irr : Irreducible P_G :=
    (MulEquiv.irreducible_iff (genericPreprocEquiv F n).toMulEquiv).mpr hg_emb_irr
  have hPQ_ne : P_Q ≠ 0 := fun h0 =>
    hq0 (by rw [← hretract q, (genericPreprocEquiv F n).injective (h0.trans (map_zero _).symm),
      map_zero])
  have hndvd_PQ : ¬ (P_G ∣ P_Q) := fun ⟨u, hu⟩ =>
    hndvd ⟨retractHom ((genericPreprocEquiv F n).symm u), by
      simpa [P_Q, P_G, hretract] using
        congrArg (fun x => retractHom ((genericPreprocEquiv F n).symm x)) hu⟩
  have hPG_deg_le : P_G.natDegree ≤ m := by
    change (genericPreprocEquiv F n (rename embVar g)).natDegree ≤ m
    rw [genericPreprocEquiv_rename_inr, ← g.support_sum_monomial_coeff, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    rw [aeval_monomial, IsScalarTower.algebraMap_apply F R_AX (Polynomial R_AX),
      Polynomial.algebraMap_eq, algebraMap_eq]
    refine (?_ : _ ≤ s.degree).trans (le_totalDegree hs)
    rw [Finsupp.prod, Finsupp.degree_apply]
    nat_degree
  have hPG_cm_ne : P_G.coeff m ≠ 0 := fun hcm0 => by
    obtain ⟨a₀, ha₀⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero
      (hgL_deg ▸ homogeneousComponent_totalDegree_ne_zero hgL_ne : homogeneousComponent m g_L ≠ 0)
    have h1 := congrArg (fun P => P.coeff m) (map_genericPreprocEquiv_eq_specZeroPoly a₀ 0 g)
    rw [Polynomial.coeff_map, show (genericPreprocEquiv F n _).coeff m = P_G.coeff m from rfl,
      hcm0, map_zero, coeff_specZeroPoly, coeff_last_preprocPoly_of_totalDegree_le a₀ 0 hgL_deg.le,
      constantCoeff_C] at h1
    exact ha₀ h1.symm
  have hPG_deg : P_G.natDegree = m :=
    le_antisymm hPG_deg_le (Polynomial.le_natDegree_of_ne_zero hPG_cm_ne)
  have hPG_der_ne : P_G.derivative ≠ 0 := by
    let a₁ : Fin n → F := Pi.single i₀ 1
    let ψ : R_AX →+* MvPolynomial (Fin n) F := (aeval (Sum.elim (fun i => C (a₁ i)) X)).toRingHom
    have hmap_PG : P_G.map ψ = lastVariableEquiv F n (preprocPoly a₁ 0 g) := by
      rw [show P_G = genericPreprocEquiv F n (rename embVar g) from rfl,
        genericPreprocEquiv_rename_inr]
      exact RingHom.congr_fun (show (Polynomial.mapRingHom ψ).comp
          (aeval (fun i => Polynomial.C (X (Sum.inr i) : R_AX) +
            Polynomial.C (X (Sum.inl i) : R_AX) * Polynomial.X)).toRingHom =
          (lastVariableEquiv F n).toRingHom.comp (preprocPoly a₁ 0).toRingHom from
        ringHom_ext (fun c => by simp [ψ, lastVariableEquiv_C, algebraMap_eq])
          fun i => by simp [ψ, R_AX, lastVariableEquiv_X_castSucc, lastVariableEquiv_X_last,
            lastVariableEquiv_C]) g
    intro hder0
    have h0 := congrArg (Polynomial.map ψ) hder0
    rw [Polynomial.map_zero, ← Polynomial.derivative_map, hmap_PG, ← Polynomial.hasseDeriv_one,
      ← lastVariableEquiv_polyHasseDerivLast, polyHasseDerivLast_one, pderiv_last_preprocPoly,
      show ∑ i : Fin n, C (a₁ i) * pderiv i g = pderiv i₀ g by
        rw [sum_eq_single i₀ (fun k _ hki => by simp [a₁, Pi.single_eq_of_ne hki])
          (fun h => absurd (mem_univ i₀) h)]
        simp [a₁]] at h0
    exact hi₀ (preprocPoly_injective a₁ 0
      (((lastVariableEquiv F n).injective (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hres {Q : Polynomial R_AX} (h : ¬ P_G ∣ Q) : Polynomial.resultant P_G Q ≠ 0 :=
    resultant_ne_zero_of_isCoprime_map_fractionRing <|
      isCoprime_map_fractionRing_of_isRelPrime (hPG_irr.isRelPrime_iff_not_dvd.mpr h)
  have hR₁_ne : Polynomial.resultant P_G P_G.derivative ≠ 0 := hres fun hdvd =>
    (Polynomial.natDegree_derivative_lt (hPG_deg.symm ▸ hm_ne)).not_ge
      (Polynomial.natDegree_le_of_dvd hdvd hPG_der_ne)
  let Bad : R_AX := Polynomial.resultant P_G P_G.derivative * Polynomial.resultant P_G P_Q *
    P_G.leadingCoeff * P_G.derivative.leadingCoeff * P_Q.leadingCoeff
  have hBadL_ne : MvPolynomial.map ι Bad ≠ 0 :=
    ((map_injective ι ι.injective).ne_iff' (map_zero _)).mpr <| by
      simp only [Bad, ne_eq, mul_eq_zero, Polynomial.leadingCoeff_eq_zero, not_or]
      exact ⟨⟨⟨⟨hR₁_ne, hres hndvd_PQ⟩, hPG_irr.ne_zero⟩, hPG_der_ne⟩, hPQ_ne⟩
  obtain ⟨ab, hab_ne⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero hBadL_ne
  rw [← Sum.elim_comp_inl_inr ab] at hab_ne
  simp only [Bad, map_mul, ne_eq, mul_eq_zero, not_or] at hab_ne
  obtain ⟨⟨⟨⟨hR₁, hR₂⟩, hL₀⟩, hL₁⟩, hL₂⟩ := hab_ne
  exact ⟨ab ∘ Sum.inl, ab ∘ Sum.inr, eval (ab ∘ Sum.inl) (homogeneousComponent m g_L),
    valid_preproc_of_generic_eval_ne_zero rfl rfl hPG_deg _ _ hR₁ hR₂ hL₀ hL₁ hL₂⟩

end ValidPreprocessing

/-! ### Multivariate Hensel lifting and linear power-series factorization -/

section MultivariateHensel

/-- Embed `P : MvPolynomial (Fin (n + 1)) K` into `(MvPowerSeries (Fin n) L)[Y]` as a ring
homomorphism. -/
noncomputable def mvPolyToPowerSeriesPoly {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    {n : ℕ} :
    MvPolynomial (Fin (n + 1)) K →+* Polynomial (MvPowerSeries (Fin n) L) :=
  ((Polynomial.mapRingHom MvPolynomial.coeToMvPowerSeries.ringHom).comp
    (Polynomial.mapRingHom (MvPolynomial.map (algebraMap K L)))).comp
    (lastVariableEquiv K n).toRingHom

theorem mvPolyToPowerSeriesPoly_apply {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) :
    mvPolyToPowerSeriesPoly (L := L) P =
      ((lastVariableEquiv K n P).map (MvPolynomial.map (algebraMap K L))).map
        MvPolynomial.coeToMvPowerSeries.ringHom := by
  rfl

@[simp] theorem coeff_mvPolyToPowerSeriesPoly {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    (mvPolyToPowerSeriesPoly (L := L) P).coeff k =
      (MvPolynomial.map (algebraMap K L) ((lastVariableEquiv K n P).coeff k) :
        MvPowerSeries (Fin n) L) := by
  simp [mvPolyToPowerSeriesPoly_apply]

@[simp] theorem map_constantCoeff_mvPolyToPowerSeriesPoly {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) :
    (mvPolyToPowerSeriesPoly (L := L) P).map MvPowerSeries.constantCoeff =
      (specZeroPoly P).map (algebraMap K L) := by
  ext k
  simp only [Polynomial.coeff_map, coeff_mvPolyToPowerSeriesPoly, coeff_specZeroPoly,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, coeff_map,
    constantCoeff_eq]

theorem eval_mvPolyToPowerSeriesPoly_eq_aeval {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (φ : MvPowerSeries (Fin n) L) :
    (mvPolyToPowerSeriesPoly (L := L) P).eval φ =
      aeval (Fin.lastCases φ MvPowerSeries.X) (MvPolynomial.map (algebraMap K L) P) := by
  let Φ₁ : MvPolynomial (Fin (n + 1)) K →+* MvPowerSeries (Fin n) L :=
    (Polynomial.evalRingHom φ).comp (mvPolyToPowerSeriesPoly (L := L))
  let Φ₂ : MvPolynomial (Fin (n + 1)) K →+* MvPowerSeries (Fin n) L :=
    (aeval (Fin.lastCases φ MvPowerSeries.X) :
      MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
      (MvPolynomial.map (algebraMap K L))
  change Φ₁ P = Φ₂ P
  have hhom : Φ₁ = Φ₂ :=
    ringHom_ext
      (fun c => by simp [Φ₁, Φ₂, mvPolyToPowerSeriesPoly_apply, lastVariableEquiv_C,
        MvPowerSeries.algebraMap_apply])
      fun k => Fin.lastCases (by simp [Φ₁, Φ₂, mvPolyToPowerSeriesPoly_apply,
        lastVariableEquiv_X_last])
        (fun i => by simp [Φ₁, Φ₂, mvPolyToPowerSeriesPoly_apply,
          lastVariableEquiv_X_castSucc]) k
  exact RingHom.congr_fun hhom P

private theorem eval_ne_zero_of_isCoprime_eval_zero {L : Type*} [Field L]
    {A B : Polynomial L} (hcop : IsCoprime A B) {α : L} (hroot : A.eval α = 0) :
    B.eval α ≠ 0 := by
  intro hB0
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hB0
  exact Polynomial.not_isUnit_X_sub_C α
    (IsUnit.of_mul_eq_one (u * q₁ + v * q₂) (by
      rw [hq₂, hq₁] at huv
      linear_combination huv))

private noncomputable def henselStep {L : Type*} [Field L] {n : ℕ} (c : L)
    (G : Polynomial (MvPolynomial (Fin n) L)) (q : MvPolynomial (Fin n) L) :
    MvPolynomial (Fin n) L :=
  q - C c⁻¹ * G.eval q

private noncomputable def henselApprox {L : Type*} [Field L] {n : ℕ} (c : L)
    (G : Polynomial (MvPolynomial (Fin n) L)) : ℕ → MvPolynomial (Fin n) L
  | 0 => 0
  | k + 1 => henselStep c G (henselApprox c G k)

private theorem henselStep_contr {L : Type*} [Field L] {n : ℕ} {c : L}
    {G : Polynomial (MvPolynomial (Fin n) L)} (hc : c ≠ 0)
    (hG1 : constantCoeff (G.coeff 1) = c)
    {q₁ q₂ : MvPolynomial (Fin n) L} (hq₁ : q₁ ∈ MvPolynomial.idealOfVars (Fin n) L)
    (hq₂ : q₂ ∈ MvPolynomial.idealOfVars (Fin n) L) {k : ℕ}
    (hdiff : q₁ - q₂ ∈ MvPolynomial.idealOfVars (Fin n) L ^ k) :
    henselStep c G q₁ - henselStep c G q₂ ∈ MvPolynomial.idealOfVars (Fin n) L ^ (k + 1) := by
  set I := MvPolynomial.idealOfVars (Fin n) L
  obtain ⟨w, hw⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add G q₂ (q₁ - q₂)
  rw [add_sub_cancel] at hw
  have h1_sub : 1 - C c⁻¹ * G.derivative.eval q₂ ∈ I := by
    rw [mem_idealOfVars_iff_constantCoeff, map_sub, map_one, map_mul, constantCoeff_C,
      ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id,
      mem_idealOfVars_iff_constantCoeff.mp hq₂, ← Polynomial.eval_map,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_derivative]
    simp [hG1, inv_mul_cancel₀ hc]
  have hdecomp : henselStep c G q₁ - henselStep c G q₂ =
      (1 - C c⁻¹ * G.derivative.eval q₂) * (q₁ - q₂) -
        C c⁻¹ * w * ((q₁ - q₂) * (q₁ - q₂)) := by
    dsimp only [henselStep]
    linear_combination C c⁻¹ * hw
  rw [hdecomp, pow_succ']
  exact Submodule.sub_mem _ (Submodule.mul_mem_mul h1_sub hdiff)
    (Ideal.mul_mem_left _ _ (Submodule.mul_mem_mul (Submodule.sub_mem I hq₁ hq₂) hdiff))

private theorem henselApprox_mem_idealOfVars {L : Type*} [Field L] {n : ℕ} {c : L}
    {G : Polynomial (MvPolynomial (Fin n) L)} (hG0 : G.coeff 0 ∈ MvPolynomial.idealOfVars (Fin n) L)
    (k : ℕ) : henselApprox c G k ∈ MvPolynomial.idealOfVars (Fin n) L := by
  set I := MvPolynomial.idealOfVars (Fin n) L
  induction k with
  | zero => exact Submodule.zero_mem I
  | succ k ih =>
    rw [henselApprox, henselStep, mem_idealOfVars_iff_constantCoeff,
      map_sub, map_mul, constantCoeff_C, mem_idealOfVars_iff_constantCoeff.mp ih,
      ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id,
      mem_idealOfVars_iff_constantCoeff.mp ih, ← Polynomial.eval_map,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      mem_idealOfVars_iff_constantCoeff.mp hG0, mul_zero, sub_zero]

/-- Existence and uniqueness of multivariate Hensel power-series root lifting.
If `P : MvPolynomial (Fin (n + 1)) K` satisfies `((specZeroPoly P).map (algebraMap K L)).eval α = 0`
and `((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0`, then there exists a unique
`φ : MvPowerSeries (Fin n) L` with `constantCoeff φ = α` and
`(mvPolyToPowerSeriesPoly P).eval φ = 0`. -/
theorem existsUnique_mvPowerSeries_root {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) {α : L}
    (hroot0 : ((specZeroPoly P).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0) :
    ∃! φ : MvPowerSeries (Fin n) L,
      MvPowerSeries.constantCoeff φ = α ∧ (mvPolyToPowerSeriesPoly (L := L) P).eval φ = 0 := by
  classical
  let I := MvPolynomial.idealOfVars (Fin n) L
  let P_L := (lastVariableEquiv K n P).map (MvPolynomial.map (algebraMap K L))
  let G := Polynomial.taylor (C α) P_L
  have hspec_eq : (specZeroPoly P).map (algebraMap K L) = P_L.map MvPolynomial.constantCoeff := by
    ext k; simp [P_L]
  have hcc_eval (R : Polynomial (MvPolynomial (Fin n) L)) :
      constantCoeff (R.eval (C α)) = (R.map MvPolynomial.constantCoeff).eval α := by
    rw [Polynomial.eval_map, ← Polynomial.eval₂_hom MvPolynomial.constantCoeff (C α)]; simp
  have hG0 : G.coeff 0 ∈ I := mem_idealOfVars_iff_constantCoeff.mpr (by
    simp only [G, Polynomial.taylor_coeff_zero, hcc_eval, ← hspec_eq, hroot0])
  set c : L := ((specZeroPoly P).map (algebraMap K L)).derivative.eval α
  have hG1 : constantCoeff (G.coeff 1) = c := by
    simp only [G, c, Polynomial.taylor_coeff_one, hcc_eval, ← Polynomial.derivative_map, ← hspec_eq]
  have happrox_diff (k : ℕ) : henselApprox c G (k + 1) - henselApprox c G k ∈ I ^ (k + 1) := by
    induction k with
    | zero => simpa [henselApprox] using henselApprox_mem_idealOfVars (c := c) hG0 1
    | succ k ih =>
      exact henselStep_contr hderiv0 hG1 (henselApprox_mem_idealOfVars hG0 (k + 1))
        (henselApprox_mem_idealOfVars hG0 k) ih
  have happrox_eval (k : ℕ) : G.eval (henselApprox c G k) ∈ I ^ (k + 1) := by
    have heq : G.eval (henselApprox c G k) =
        C c * -(henselApprox c G (k + 1) - henselApprox c G k) := by
      simp [henselApprox, henselStep, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hderiv0]
    exact heq ▸ Ideal.mul_mem_left _ _ (Submodule.neg_mem _ (happrox_diff k))
  have happrox_stable {k m : ℕ} (hkm : k ≤ m) :
      henselApprox c G m - henselApprox c G k ∈ I ^ (k + 1) := by
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hsub := Submodule.add_mem _
        (Ideal.pow_le_pow_right (by omega : k + 1 ≤ m + 1) (happrox_diff m)) ih
      rwa [sub_add_sub_cancel] at hsub
  let ψ : MvPowerSeries (Fin n) L := fun s => (henselApprox c G s.degree).coeff s
  have hψ_agree (k : ℕ) (s : Fin n →₀ ℕ) (hs : s.degree ≤ k) :
      MvPowerSeries.coeff s ψ = (henselApprox c G k).coeff s := by
    have h0 := (mem_pow_idealOfVars_iff' _ _).mp (happrox_stable hs) s (Nat.lt_succ_self s.degree)
    change (henselApprox c G s.degree).coeff s = _
    exact (sub_eq_zero.mp (by simpa using h0)).symm
  have hψ0 : MvPowerSeries.constantCoeff ψ = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hψ_agree 0 0 (by simp)]
    simp [henselApprox]
  have hψ_eval : (G.map MvPolynomial.coeToMvPowerSeries.ringHom).eval ψ = 0 := by
    ext s
    let k := s.degree
    let π := MvPowerSeries.truncTotalAlgHom (Fin n) L (k + 1)
    let mk := Ideal.Quotient.mk (I ^ (k + 1))
    have hπ_ψ : π ψ = mk (henselApprox c G k) := by
      rw [MvPowerSeries.truncTotalAlgHom_apply, Ideal.Quotient.eq, mem_pow_idealOfVars_iff']
      exact fun u hu => by
        simp [MvPowerSeries.coeff_truncTotal ψ hu, hψ_agree k u (Nat.lt_succ_iff.mp hu)]
    have hπ0 : π.toRingHom ((G.map MvPolynomial.coeToMvPowerSeries.ringHom).eval ψ) = 0 := by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂ G _ π.toRingHom ψ,
        show π.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom = mk from
          RingHom.ext fun p => π.commutes p]
      change G.eval₂ mk (π ψ) = 0
      rw [hπ_ψ, Polynomial.eval₂_hom mk, Ideal.Quotient.eq_zero_iff_mem]
      exact happrox_eval k
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.truncTotalAlgHom_apply,
      Ideal.Quotient.eq_zero_iff_mem] at hπ0
    simpa [MvPowerSeries.coeff_truncTotal _ (Nat.lt_succ_self k)] using
      (mem_pow_idealOfVars_iff' _ _).mp hπ0 s (Nat.lt_succ_self k)
  have hsol_ev : (mvPolyToPowerSeriesPoly (L := L) P).eval (ψ + MvPowerSeries.C α) = 0 := by
    rw [← Polynomial.taylor_eval (MvPowerSeries.C α),
      show Polynomial.taylor (MvPowerSeries.C α) (mvPolyToPowerSeriesPoly (L := L) P) =
        G.map MvPolynomial.coeToMvPowerSeries.ringHom by
        simp [G, mvPolyToPowerSeriesPoly_apply, P_L, Polynomial.map_taylor]]
    exact hψ_eval
  refine ⟨ψ + MvPowerSeries.C α, ⟨by simp [hψ0], hsol_ev⟩, fun φ ⟨hφ0, hφ_ev⟩ => ?_⟩
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hφ_ev hsol_ev ?_ ?_
  · rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, hφ0, map_add, hψ0,
      MvPowerSeries.constantCoeff_C, zero_add, sub_self]
    exact not_isUnit_zero
  · rw [MvPowerSeries.isUnit_iff_constantCoeff, ← Polynomial.eval₂_id, Polynomial.hom_eval₂,
      RingHom.comp_id, ← Polynomial.eval_map, ← Polynomial.derivative_map,
      map_constantCoeff_mvPolyToPowerSeriesPoly, hφ0]
    exact hderiv0.isUnit

/-- Canonical multivariate Hensel power-series root `φ_α(x) ∈ MvPowerSeries (Fin n) L` attached to
`P : MvPolynomial (Fin (n + 1)) K` and `α ∈ L`. -/
noncomputable def mvHenselRoot {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) (α : L) : MvPowerSeries (Fin n) L :=
  @dite _ (((specZeroPoly P).map (algebraMap K L)).eval α = 0 ∧
      ((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0)
    (Classical.dec _)
    (fun h => (existsUnique_mvPowerSeries_root P h.1 h.2).choose)
    (fun _ => MvPowerSeries.C α)

theorem mvHenselRoot_spec {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) {α : L}
    (hroot0 : ((specZeroPoly P).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0) :
    MvPowerSeries.constantCoeff (mvHenselRoot P α) = α ∧
      (mvPolyToPowerSeriesPoly (L := L) P).eval (mvHenselRoot P α) = 0 := by
  unfold mvHenselRoot
  rw [dite_eq_left ⟨hroot0, hderiv0⟩]
  exact (existsUnique_mvPowerSeries_root P hroot0 hderiv0).choose_spec.1

theorem mvHenselRoot_unique {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) {α : L}
    (hroot0 : ((specZeroPoly P).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((specZeroPoly P).map (algebraMap K L)).derivative.eval α ≠ 0)
    {φ : MvPowerSeries (Fin n) L} (hφ0 : MvPowerSeries.constantCoeff φ = α)
    (hφ_ev : (mvPolyToPowerSeriesPoly (L := L) P).eval φ = 0) :
    φ = mvHenselRoot P α := by
  unfold mvHenselRoot
  rw [dite_eq_left ⟨hroot0, hderiv0⟩]
  exact (existsUnique_mvPowerSeries_root P hroot0 hderiv0).choose_spec.2 φ ⟨hφ0, hφ_ev⟩

/-- `F`-algebra homomorphisms between fields transport `mvHenselRoot` unconditionally. -/
theorem mvHenselRoot_map_algHom {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] {n : ℕ} (P_h : MvPolynomial (Fin (n + 1)) F)
    (lift : E →ₐ[F] L) (α : E) :
    (mvHenselRoot P_h α).map lift.toRingHom = mvHenselRoot P_h (lift α) := by
  have hev (q : Polynomial F) :
      (q.map (algebraMap F L)).eval (lift α) = lift ((q.map (algebraMap F E)).eval α) := by
    rw [Polynomial.eval_map, Polynomial.eval_map]
    change _ = lift.toRingHom _
    rw [Polynomial.hom_eval₂]
    simp
  have hev_eq0 (q : Polynomial F) :
      (q.map (algebraMap F L)).eval (lift α) = 0 ↔ (q.map (algebraMap F E)).eval α = 0 := by
    rw [hev q, map_eq_zero_iff lift lift.injective]
  have hder_eq0 :
      ((specZeroPoly P_h).map (algebraMap F L)).derivative.eval (lift α) = 0 ↔
        ((specZeroPoly P_h).map (algebraMap F E)).derivative.eval α = 0 := by
    rw [Polynomial.derivative_map, Polynomial.derivative_map]
    exact hev_eq0 (specZeroPoly P_h).derivative
  by_cases hcond : ((specZeroPoly P_h).map (algebraMap F E)).eval α = 0 ∧
      ((specZeroPoly P_h).map (algebraMap F E)).derivative.eval α ≠ 0
  · obtain ⟨hα0, hα_root'⟩ := mvHenselRoot_spec P_h hcond.1 hcond.2
    refine mvHenselRoot_unique P_h ((hev_eq0 _).mpr hcond.1) (mt hder_eq0.mp hcond.2)
      (by simpa only [MvPowerSeries.constantCoeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        using congrArg lift hα0) ?_
    have hmap_ev : (mvPolyToPowerSeriesPoly (L := L) P_h).eval
        ((mvHenselRoot P_h α).map lift.toRingHom) =
        ((mvPolyToPowerSeriesPoly (L := E) P_h).eval (mvHenselRoot P_h α)).map lift.toRingHom := by
      rw [eval_mvPolyToPowerSeriesPoly_eq_aeval, eval_mvPolyToPowerSeriesPoly_eq_aeval]
      have hhom : (MvPowerSeries.map lift.toRingHom).comp
          ((aeval (Fin.lastCases (mvHenselRoot P_h α) MvPowerSeries.X) :
            MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp
              (MvPolynomial.map (algebraMap F E))) =
          (aeval (Fin.lastCases ((mvHenselRoot P_h α).map lift.toRingHom) MvPowerSeries.X) :
            MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
              (MvPolynomial.map (algebraMap F L)) :=
        MvPolynomial.ringHom_ext
          (fun c => by simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C])
          (fun k => Fin.lastCases (by simp) (fun j => by simp [MvPowerSeries.map_X]) k)
      exact (RingHom.congr_fun hhom P_h).symm
    rw [hmap_ev, hα_root', map_zero]
  · have hcond' : ¬(((specZeroPoly P_h).map (algebraMap F L)).eval (lift α) = 0 ∧
        ((specZeroPoly P_h).map (algebraMap F L)).derivative.eval (lift α) ≠ 0) :=
      fun h => hcond ⟨(hev_eq0 _).mp h.1, mt hder_eq0.mpr h.2⟩
    unfold mvHenselRoot
    rw [dite_eq_right hcond, dite_eq_right hcond', MvPowerSeries.map_C]
    rfl

/-- Complete multivariate linear power-series factorization.
If `P : MvPolynomial (Fin (n + 1)) K` is monic in `y` (`(lastVariableEquiv K n P).Monic`) and
`specZeroPoly P` is separable over `K`, then over any algebraically closed extension `L` of `K`,
`mvPolyToPowerSeriesPoly P` factors in `(MvPowerSeries (Fin n) L)[Y]` as
`∏ α ∈ Z, (Y - C (mvHenselRoot P α))`, where `Z` is the root set of `specZeroPoly P` in `L`. -/
theorem prod_X_sub_C_mvHenselRoot {K L : Type*} [Field K] [Field L] [IsAlgClosed L] [Algebra K L]
    {n : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hmon : (lastVariableEquiv K n P).Monic) (hsep : (specZeroPoly P).Separable) :
    let Z := @Multiset.toFinset L (Classical.decEq L) ((specZeroPoly P).map (algebraMap K L)).roots
    mvPolyToPowerSeriesPoly (L := L) P =
      ∏ α ∈ Z, (Polynomial.X -
        Polynomial.C (mvHenselRoot P α) : Polynomial (MvPowerSeries (Fin n) L)) := by
  classical
  intro Z
  set f₀ := specZeroPoly P
  set f₀L := f₀.map (algebraMap K L)
  have hf₀_mon : f₀.Monic := by
    rw [show f₀ = (lastVariableEquiv K n P).map MvPolynomial.constantCoeff from
      specZeroPoly_eq_map_constantCoeff P]
    exact hmon.map MvPolynomial.constantCoeff
  have hf₀L_mon : f₀L.Monic := hf₀_mon.map (algebraMap K L)
  have hf₀L_sep : f₀L.Separable := hsep.map
  have hF_mon : (mvPolyToPowerSeriesPoly (L := L) P).Monic :=
    (hmon.map (MvPolynomial.map (algebraMap K L))).map MvPolynomial.coeToMvPowerSeries.ringHom
  have hF_deg : (mvPolyToPowerSeriesPoly (L := L) P).natDegree =
      (lastVariableEquiv K n P).natDegree :=
    ((hmon.map (MvPolynomial.map (algebraMap K L))).natDegree_map
      MvPolynomial.coeToMvPowerSeries.ringHom).trans (hmon.natDegree_map _)
  have hf₀L_deg : f₀L.natDegree = (lastVariableEquiv K n P).natDegree := by
    rw [hf₀_mon.natDegree_map (algebraMap K L), show f₀ = (lastVariableEquiv K n P).map
      MvPolynomial.constantCoeff from specZeroPoly_eq_map_constantCoeff P,
      hmon.natDegree_map MvPolynomial.constantCoeff]
  have hZ_card : Z.card = (lastVariableEquiv K n P).natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf₀L_sep),
      (IsAlgClosed.splits f₀L).natDegree_eq_card_roots.symm, hf₀L_deg]
  have hZ_spec : ∀ α ∈ Z, f₀L.eval α = 0 ∧ f₀L.derivative.eval α ≠ 0 := fun α hα =>
    let hev := (Polynomial.mem_roots hf₀L_mon.ne_zero).mp (Multiset.mem_toFinset.mp hα)
    ⟨hev, eval_ne_zero_of_isCoprime_eval_zero hf₀L_sep hev⟩
  have hdvd : ∀ S ⊆ Z,
      (∏ α ∈ S, (Polynomial.X - Polynomial.C (mvHenselRoot P α) :
        Polynomial (MvPowerSeries (Fin n) L))) ∣ mvPolyToPowerSeriesPoly (L := L) P := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S hαS ih =>
      intro hSZ
      have hαZ : α ∈ Z := hSZ (mem_insert_self α S)
      have hS_sub : S ⊆ Z := fun x hx => hSZ (mem_insert_of_mem hx)
      obtain ⟨Q, hQ⟩ := ih hS_sub
      have hα_root := (mvHenselRoot_spec P (hZ_spec α hαZ).1 (hZ_spec α hαZ).2).2
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hα_root
      have hunit : IsUnit (∏ β ∈ S, (mvHenselRoot P α - mvHenselRoot P β)) :=
        IsUnit.prod_iff.mpr fun β hβ => MvPowerSeries.isUnit_iff_constantCoeff.mpr <| by
          rw [map_sub, (mvHenselRoot_spec P (hZ_spec α hαZ).1 (hZ_spec α hαZ).2).1,
            (mvHenselRoot_spec P (hZ_spec β (hS_sub hβ)).1 (hZ_spec β (hS_sub hβ)).2).1]
          exact (sub_ne_zero.mpr (show α ≠ β from fun heq => hαS (heq ▸ hβ))).isUnit
      have hprod_eq : (∏ j ∈ S,
          (Polynomial.X - Polynomial.C (mvHenselRoot P j)).eval (mvHenselRoot P α)) =
          ∏ β ∈ S, (mvHenselRoot P α - mvHenselRoot P β) :=
        prod_congr rfl fun _ _ => by simp
      rw [hprod_eq] at hα_root
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr (hunit.mul_right_eq_zero.mp hα_root)
      rw [prod_insert hαS, hQ, hR]
      exact ⟨R, by ring⟩
  obtain ⟨U, hU⟩ := hdvd Z Subset.rfl
  have hprod_mon : (∏ α ∈ Z, (Polynomial.X - Polynomial.C (mvHenselRoot P α) :
      Polynomial (MvPowerSeries (Fin n) L))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ α ∈ Z, (Polynomial.X - Polynomial.C (mvHenselRoot P α) :
      Polynomial (MvPowerSeries (Fin n) L))).natDegree = Z.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  have hU_mon : U.Monic := hprod_mon.of_mul_monic_left (hU ▸ hF_mon)
  have hU_deg : U.natDegree = 0 := by
    have hd := hF_deg
    rw [hU, Polynomial.natDegree_mul hprod_mon.ne_zero hU_mon.ne_zero, hprod_deg, hZ_card] at hd
    omega
  rw [hU, Polynomial.eq_one_of_monic_natDegree_zero hU_mon hU_deg, mul_one]

/-- Truncating a finite product of multivariate power series at total degree `≤ d` agrees with
truncating each factor first and then truncating the resulting polynomial product at `≤ d`. -/
theorem truncTotal_prod_eq_truncateTotalDegree {ι R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (s : Finset ι) (φ : ι → MvPowerSeries (Fin n) R) :
    MvPowerSeries.truncTotal (d + 1) (∏ i ∈ s, φ i) =
      truncateTotalDegree d (∏ i ∈ s, MvPowerSeries.truncTotal (d + 1) (φ i)) := by
  have hmem : MvPowerSeries.truncTotal (d + 1) (∏ i ∈ s, φ i) -
      ∏ i ∈ s, MvPowerSeries.truncTotal (d + 1) (φ i) ∈
      MvPolynomial.idealOfVars (Fin n) R ^ (d + 1) := by
    have hq := map_prod (MvPowerSeries.truncTotalAlgHom (Fin n) R (d + 1)) φ s
    simp_rw [MvPowerSeries.truncTotalAlgHom_apply] at hq
    rw [← map_prod] at hq
    exact Ideal.Quotient.eq.mp hq
  ext u
  rw [coeff_truncateTotalDegree]
  by_cases hu : u.degree ≤ d
  · rw [ite_eq_left hu, ← sub_eq_zero]
    have h0 := (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hmem u (Nat.lt_succ_of_le hu)
    rwa [AddMonoidAlgebra.coeff_sub, sub_apply] at h0
  · rw [ite_eq_right hu, MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_right (by omega)]

/-- Vieta constant-term identity for multivariate Hensel roots of a preprocessed polynomial:
multiplying the lifted roots over all roots of `(specZeroPoly P_h).map (algebraMap F L)` in an
algebraically closed extension `L / F` recovers `C (ι c_m⁻¹) * shift (ι ∘ b) (map ι h)`. -/
theorem prod_mvHenselRoot_preprocPoly {F L : Type*} [Field F] [Field L] [IsAlgClosed L]
    [Algebra F L] {n : ℕ} (a b : Fin n → F) (c_m : F) (h : MvPolynomial (Fin n) F)
    (hPh_mon : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).Separable) :
    let ι : F →+* L := algebraMap F L
    let P_h := C c_m⁻¹ * preprocPoly a b h
    let Z := @Multiset.toFinset L (Classical.decEq L) ((specZeroPoly P_h).map ι).roots
    MvPowerSeries.C ((-1 : L) ^ #Z) * ∏ x ∈ Z, mvHenselRoot (L := L) P_h x =
      (((MvPolynomial.C (ι c_m⁻¹) : MvPolynomial (Fin n) L) *
        MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h)) :
          MvPowerSeries (Fin n) L) := by
  classical
  intro ι P_h Z
  have hcoeff0 :=
    congrArg (fun P => P.coeff 0) (prod_X_sub_C_mvHenselRoot (L := L) hPh_mon hspec_sep)
  have hlhs0 : (mvPolyToPowerSeriesPoly (L := L) P_h).coeff 0 =
      (((MvPolynomial.C (ι c_m⁻¹) : MvPolynomial (Fin n) L) *
        MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h)) :
          MvPowerSeries (Fin n) L) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_mvPolyToPowerSeriesPoly_eq_aeval,
      show MvPolynomial.map ι P_h =
        MvPolynomial.C (ι c_m⁻¹) * MvPolynomial.map ι (preprocPoly a b h) by simp [P_h],
      map_mul, aeval_C, MvPowerSeries.algebraMap_apply, MvPolynomial.coe_C]
    congr 1
    exact RingHom.congr_fun (show ((aeval (Fin.lastCases (0 : MvPowerSeries (Fin n) L)
        MvPowerSeries.X) : MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
        ((MvPolynomial.map ι).comp (preprocPoly a b).toRingHom)) =
        MvPolynomial.coeToMvPowerSeries.ringHom.comp
          ((MvPolynomial.shift (fun i => ι (b i))).toRingHom.comp (MvPolynomial.map ι)) from
      ringHom_ext (fun _ => by simp [MvPolynomial.shift, MvPowerSeries.algebraMap_apply])
        fun _ => by simp [MvPolynomial.shift, MvPowerSeries.algebraMap_apply]) h
  rw [hlhs0, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] at hcoeff0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
    prod_neg] at hcoeff0
  rw [show (-1 : MvPowerSeries (Fin n) L) ^ #Z = MvPowerSeries.C ((-1 : L) ^ #Z) by simp] at hcoeff0
  exact hcoeff0.symm

open scoped Classical in
private theorem truncateTotalDegree_prod_mvHenselRoot {F L : Type*} [Field F] [Field L]
    [IsAlgClosed L] [Algebra F L] {n d m : ℕ}
    {h : MvPolynomial (Fin n) F} (hh_deg_le : h.totalDegree ≤ d) {a b : Fin n → F} {c_m : F}
    (hPh_mon : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).Separable)
    (hspec_deg : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).natDegree = m) :
    let ι : F →+* L := algebraMap F L
    let P_h := C c_m⁻¹ * preprocPoly a b h
    MvPolynomial.C ((-1 : L) ^ m) * truncateTotalDegree d
        (∏ x ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
          MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h x)) =
      MvPolynomial.C (ι c_m⁻¹) * MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h) := by
  classical
  intro ι P_h
  have hZ_card : #((specZeroPoly P_h).map ι).roots.toFinset = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hspec_sep.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective ι.injective, hspec_deg]
  have hcoeff0 := prod_mvHenselRoot_preprocPoly (L := L) a b c_m h hPh_mon hspec_sep
  dsimp only at hcoeff0
  rw [show @Multiset.toFinset L (Classical.decEq L) ((specZeroPoly P_h).map ι).roots =
      ((specZeroPoly P_h).map ι).roots.toFinset by congr, hZ_card] at hcoeff0
  have hsh : (MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h)).totalDegree ≤ d :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun _ => by total_degree) _).trans
      ((MvPolynomial.totalDegree_map_le ι h).trans hh_deg_le)
  have htrunc := congrArg (MvPowerSeries.truncTotal (d + 1)) hcoeff0
  rw [← MvPolynomial.coe_mul,
    (MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero d)).mpr
      (Nat.lt_succ_of_le (by total_degree)),
    ← MvPowerSeries.smul_eq_C_mul, LinearMap.map_smul, MvPolynomial.smul_eq_C_mul,
    truncTotal_prod_eq_truncateTotalDegree] at htrunc
  exact htrunc

open scoped Classical in
/-- Reconstructing `h` over `F` by unshifting and rescaling `truncateTotalDegree d Φ` whenever
`map (algebraMap F L) Φ` equals a nonzero scalar multiple of the product of truncated multivariate
Hensel roots of `C c_m⁻¹ * preprocPoly a b h` over an algebraically closed extension `L`. -/
theorem shift_neg_truncateTotalDegree_of_map_eq_prod_mvHenselRoot {F L : Type*} [Field F]
    [Field L] [IsAlgClosed L] [Algebra F L] {n d m : ℕ}
    {h Φ : MvPolynomial (Fin n) F} (hh_deg_le : h.totalDegree ≤ d) {a b : Fin n → F}
    {c_m c_den : F} (hc_m : c_m ≠ 0) (hc_den : c_den ≠ 0)
    (hPh_mon : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).Separable)
    (hspec_deg : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).natDegree = m)
    (hΦ : MvPolynomial.map (algebraMap F L) Φ =
      MvPolynomial.C (algebraMap F L c_den) *
        ∏ x ∈ ((specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).map
          (algebraMap F L)).roots.toFinset,
          MvPowerSeries.truncTotal (d + 1) (mvHenselRoot (C c_m⁻¹ * preprocPoly a b h) x)) :
    MvPolynomial.shift (-b)
      (MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) * truncateTotalDegree d Φ) = h := by
  let ι : F →+* L := algebraMap F L
  apply MvPolynomial.map_injective ι ι.injective
  have hvieta :=
    truncateTotalDegree_prod_mvHenselRoot (L := L) hh_deg_le hPh_mon hspec_sep hspec_deg
  rw [MvPolynomial.map_shift_ringHom,
    show ι ∘ (-b) = fun i => -(ι (b i)) from funext fun i => map_neg ι (b i)]
  conv_lhs =>
    arg 2
    rw [map_mul, map_C, map_truncateTotalDegree, hΦ, truncateTotalDegree_C_mul, ← mul_assoc,
      ← C_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ hc_den, mul_one, map_mul, map_pow, map_neg,
      map_one, mul_comm ((-1 : L) ^ m), C_mul, mul_assoc, hvieta, ← mul_assoc, ← C_mul, ← map_mul,
      mul_inv_cancel₀ hc_m, map_one, map_one, one_mul]
  exact MvPolynomial.shift_neg_shift (fun i => ι (b i)) (MvPolynomial.map ι h)

/-- Exact power-series factorization of `P_f(x, w + α)` at a simple root `α` of `specZeroPoly P_h`
when `P_f = P_h ^ M * P_q`. -/
theorem mvPoly_taylor_factor_pow {F L : Type*} [Field F] [Field L] [Algebra F L] {n M : ℕ}
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ M * P_q)
    (hsep : (specZeroPoly P_h).Separable) (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    {α : L} (hroot0 : ((specZeroPoly P_h).map (algebraMap F L)).eval α = 0) :
    let ψ : MvPowerSeries (Fin n) L := mvHenselRoot P_h α - MvPowerSeries.C α
    let P_f_shift : MvPolynomial (Fin (n + 1)) L :=
      aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
        (MvPolynomial.map (algebraMap F L) P_f)
    ∃ Q : MvPowerSeries (Fin (n + 1)) L,
      MvPowerSeries.constantCoeff ψ = 0 ∧
      MvPowerSeries.constantCoeff Q =
        (((specZeroPoly P_h).map (algebraMap F L)).derivative.eval α) ^ M *
          ((specZeroPoly P_q).map (algebraMap F L)).eval α ∧
      MvPowerSeries.constantCoeff Q ≠ 0 ∧
      (P_f_shift : MvPowerSeries (Fin (n + 1)) L) =
        (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ M * Q := by
  intro ψ P_f_shift
  set h₀L := (specZeroPoly P_h).map (algebraMap F L)
  set q₀L := (specZeroPoly P_q).map (algebraMap F L)
  have hderiv0 : h₀L.derivative.eval α ≠ 0 :=
    eval_ne_zero_of_isCoprime_eval_zero hsep.map hroot0
  have hq0_ne : q₀L.eval α ≠ 0 :=
    eval_ne_zero_of_isCoprime_eval_zero (hcop.map (Polynomial.mapRingHom (algebraMap F L))) hroot0
  have hφ_spec := mvHenselRoot_spec P_h hroot0 hderiv0
  have hψ0 : MvPowerSeries.constantCoeff ψ = 0 := by simp [ψ, hφ_spec.1]
  let S_poly : Polynomial (MvPowerSeries (Fin n) L) :=
    Polynomial.taylor (MvPowerSeries.C α) (mvPolyToPowerSeriesPoly (L := L) P_h)
  have hS_root : S_poly.eval ψ = 0 := by
    simp only [S_poly, Polynomial.taylor_eval, ψ, sub_add_cancel, hφ_spec.2]
  obtain ⟨R_h, hR_h⟩ := Polynomial.dvd_iff_isRoot.mpr hS_root
  let emb : Polynomial (MvPowerSeries (Fin n) L) →+* MvPowerSeries (Fin (n + 1)) L :=
    Polynomial.eval₂RingHom
      (MvPowerSeries.rename Fin.castSucc : MvPowerSeries (Fin n) L →ₐ[L] _).toRingHom
      (MvPowerSeries.X (Fin.last n))
  have hemb_cc (U : Polynomial (MvPowerSeries (Fin n) L)) :
      MvPowerSeries.constantCoeff (emb U) = MvPowerSeries.constantCoeff (U.coeff 0) := by
    change MvPowerSeries.constantCoeff (U.eval₂ _ _) = _
    rw [Polynomial.eval₂_eq_sum_range, map_sum, sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X, zero_pow hj0, mul_zero]
    · intro hnot
      exact False.elim (hnot (mem_range.mpr (Nat.succ_pos _)))
  have hRh_cc : MvPowerSeries.constantCoeff (R_h.coeff 0) = h₀L.derivative.eval α := by
    have h1 := congrArg (fun p => MvPowerSeries.constantCoeff (p.coeff 1)) hR_h
    have hS1 : MvPowerSeries.constantCoeff (S_poly.coeff 1) = h₀L.derivative.eval α := by
      dsimp only [S_poly]
      rw [Polynomial.taylor_coeff_one]
      have hder_cc (W : Polynomial (MvPowerSeries (Fin n) L)) :
          MvPowerSeries.constantCoeff (W.derivative.eval (MvPowerSeries.C α)) =
            (W.map MvPowerSeries.constantCoeff).derivative.eval α := by
        rw [Polynomial.derivative_map, Polynomial.eval_map,
          ← Polynomial.eval₂_hom MvPowerSeries.constantCoeff (MvPowerSeries.C α)]
        simp
      rw [hder_cc, map_constantCoeff_mvPolyToPowerSeriesPoly]
    have hmul1 : ((Polynomial.X - Polynomial.C ψ) * R_h).coeff 1 =
        R_h.coeff 0 - ψ * R_h.coeff 1 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hS1, hmul1, map_sub, map_mul, hψ0, zero_mul, sub_zero] at h1
    exact h1.symm
  let S_q : Polynomial (MvPowerSeries (Fin n) L) :=
    Polynomial.taylor (MvPowerSeries.C α) (mvPolyToPowerSeriesPoly (L := L) P_q)
  have hSq_cc : MvPowerSeries.constantCoeff (S_q.coeff 0) = q₀L.eval α := by
    dsimp only [S_q]
    rw [Polynomial.taylor_coeff_zero, ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id,
      show MvPowerSeries.constantCoeff (MvPowerSeries.C α) = α by simp, ← Polynomial.eval_map,
      map_constantCoeff_mvPolyToPowerSeriesPoly]
  have hemb_shift (W : MvPolynomial (Fin (n + 1)) F) :
      ((aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
        (MvPolynomial.map (algebraMap F L) W)) : MvPowerSeries (Fin (n + 1)) L) =
      emb (Polynomial.taylor (MvPowerSeries.C α) (mvPolyToPowerSeriesPoly (L := L) W)) := by
    let Ψ₁ : MvPolynomial (Fin (n + 1)) F →+* MvPowerSeries (Fin (n + 1)) L :=
      MvPolynomial.coeToMvPowerSeries.ringHom.comp
        ((aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc) :
          MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp (MvPolynomial.map (algebraMap F L)))
    let Ψ₂ : MvPolynomial (Fin (n + 1)) F →+* MvPowerSeries (Fin (n + 1)) L :=
      emb.comp ((Polynomial.taylorAlgHom (MvPowerSeries.C α)).toRingHom.comp
        (mvPolyToPowerSeriesPoly (L := L)))
    change Ψ₁ W = Ψ₂ W
    have hhom : Ψ₁ = Ψ₂ := ringHom_ext
      (fun c => by simp [Ψ₁, Ψ₂, emb, mvPolyToPowerSeriesPoly_apply, lastVariableEquiv_C])
      fun k => Fin.lastCases (by simp [Ψ₁, Ψ₂, emb, mvPolyToPowerSeriesPoly_apply,
        lastVariableEquiv_X_last])
        (fun i => by simp [Ψ₁, Ψ₂, emb, mvPolyToPowerSeriesPoly_apply,
          lastVariableEquiv_X_castSucc]) k
    exact RingHom.congr_fun hhom W
  let Q : MvPowerSeries (Fin (n + 1)) L := emb (R_h ^ M * S_q)
  have hQ_cc : MvPowerSeries.constantCoeff Q = (h₀L.derivative.eval α) ^ M * q₀L.eval α := by
    simp only [Q, map_mul, map_pow, hemb_cc, hRh_cc, hSq_cc]
  refine ⟨Q, hψ0, hQ_cc, hQ_cc ▸ mul_ne_zero (pow_ne_zero M hderiv0) hq0_ne, ?_⟩
  have hPf : (P_f_shift : MvPowerSeries (Fin (n + 1)) L) = emb (S_poly ^ M * S_q) := by
    dsimp only [P_f_shift]
    rw [hemb_shift P_f, hfac, map_mul, map_pow, Polynomial.taylor_mul, Polynomial.taylor_pow]
  rw [hPf, hR_h, mul_pow, mul_assoc, map_mul, map_pow,
    show emb (Polynomial.X - Polynomial.C ψ) =
      MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ by simp [emb]]

/-- Exact multiplicity reduction via `(e - 1)`-th Hasse differentiation in `y`: if
`P_f = P_h ^ e * P_q` (`1 ≤ e`), then `H := polyHasseDerivLast (e - 1) P_f` still vanishes along
`mvHenselRoot P_h α`, while `((specZeroPoly H).map (algebraMap F L)).derivative.eval α` equals
`(e : L) * (((specZeroPoly P_h).map (algebraMap F L)).derivative.eval α) ^ e *
((specZeroPoly P_q).map (algebraMap F L)).eval α`. -/
theorem pderiv_hasseDeriv_at_mvHenselRoot {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n e : ℕ} (he1 : 1 ≤ e) {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q) (hsep : (specZeroPoly P_h).Separable)
    {α : L} (hroot0 : ((specZeroPoly P_h).map (algebraMap F L)).eval α = 0) :
    let H := polyHasseDerivLast (e - 1) P_f
    let ψ := mvHenselRoot P_h α - MvPowerSeries.C α
    let H_α := aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
      (MvPolynomial.map (algebraMap F L) H)
    MvPowerSeries.constantCoeff ψ = 0 ∧ aeval (Fin.lastCases ψ MvPowerSeries.X) H_α = 0 ∧
      constantCoeff (MvPolynomial.pderiv (Fin.last n) H_α) =
        ((specZeroPoly H).map (algebraMap F L)).derivative.eval α ∧
      ((specZeroPoly H).map (algebraMap F L)).derivative.eval α =
        (e : L) * (((specZeroPoly P_h).map (algebraMap F L)).derivative.eval α) ^ e *
          ((specZeroPoly P_q).map (algebraMap F L)).eval α := by
  intro H ψ H_α
  have hφ_spec := mvHenselRoot_spec P_h hroot0 (eval_ne_zero_of_isCoprime_eval_zero hsep.map hroot0)
  have hψ0 : MvPowerSeries.constantCoeff ψ = 0 := by simp [ψ, hφ_spec.1]
  have hspec_H : specZeroPoly H = Polynomial.hasseDeriv (e - 1) (specZeroPoly P_f) := by
    simp only [specZeroPoly_eq_map_constantCoeff, H, lastVariableEquiv_polyHasseDerivLast,
      Polynomial.hasseDeriv_map]
  have hder_val : ((specZeroPoly H).map (algebraMap F L)).derivative.eval α =
      (e : L) * (((specZeroPoly P_h).map (algebraMap F L)).derivative.eval α) ^ e *
        ((specZeroPoly P_q).map (algebraMap F L)).eval α := by
    rw [hspec_H, ← Polynomial.hasseDeriv_map, hfac, map_mul, map_pow, Polynomial.map_mul,
      Polynomial.map_pow]
    set h₀L := (specZeroPoly P_h).map (algebraMap F L)
    set q₀L := (specZeroPoly P_q).map (algebraMap F L)
    obtain ⟨u_h, hu_h⟩ := Polynomial.dvd_iff_isRoot.mpr hroot0
    have hu_h_val : u_h.eval α = h₀L.derivative.eval α := by
      have hd := congrArg (fun p => p.derivative.eval α) hu_h
      simpa [Polynomial.derivative_mul] using hd.symm
    have hcomp := LinearMap.congr_fun (Polynomial.hasseDeriv_comp 1 (e - 1)) (h₀L ^ e * q₀L)
    simp only [LinearMap.comp_apply, Polynomial.hasseDeriv_one', LinearMap.smul_apply,
      show 1 + (e - 1) = e by omega, Nat.choose_one_right] at hcomp
    rw [hcomp, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
      (Polynomial.taylor_coeff (r := α) (f := h₀L ^ e * q₀L) e).symm]
    conv_lhs => rw [hu_h, mul_pow, mul_assoc]
    rw [Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X_sub_C,
      Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.taylor_eval, zero_add, Polynomial.eval_mul,
      Polynomial.eval_pow, hu_h_val, mul_assoc]
  have hcc_pderiv : constantCoeff (MvPolynomial.pderiv (Fin.last n) H_α) =
      ((specZeroPoly H).map (algebraMap F L)).derivative.eval α := by
    have hshift_eq : (aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc) :
        MvPolynomial (Fin (n + 1)) L →ₐ[L] MvPolynomial (Fin (n + 1)) L) =
        MvPolynomial.shift (Fin.lastCases α 0) :=
      algHom_ext fun k => Fin.lastCases (by simp [MvPolynomial.shift])
        (fun i => by simp [MvPolynomial.shift]) k
    have hhom : MvPolynomial.constantCoeff.comp
        (MvPolynomial.shift (Fin.lastCases α 0) :
          MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom =
        (Polynomial.evalRingHom α).comp
          (specZeroPoly : MvPolynomial (Fin (n + 1)) L →ₐ[L] Polynomial L).toRingHom :=
      ringHom_ext (fun c => by simp [MvPolynomial.shift, specZeroPoly]) fun k =>
        Fin.lastCases (by simp [MvPolynomial.shift, specZeroPoly])
          (fun i => by simp [MvPolynomial.shift, specZeroPoly]) k
    rw [show H_α = MvPolynomial.shift (Fin.lastCases α 0) (MvPolynomial.map (algebraMap F L) H) from
      AlgHom.congr_fun hshift_eq _, MvPolynomial.pderiv_shift]
    have h2 := RingHom.congr_fun hhom
      (MvPolynomial.pderiv (Fin.last n) (MvPolynomial.map (algebraMap F L) H))
    change constantCoeff (MvPolynomial.shift (Fin.lastCases α 0) _) = (specZeroPoly _).eval α at h2
    rw [h2, ← polyHasseDerivLast_one, specZeroPoly_eq_map_constantCoeff,
      lastVariableEquiv_polyHasseDerivLast, Polynomial.hasseDeriv_one, ← Polynomial.derivative_map,
      ← specZeroPoly_eq_map_constantCoeff, specZeroPoly_map]
  have hH_root : aeval (Fin.lastCases ψ MvPowerSeries.X) H_α = 0 := by
    have hH_ps : (mvPolyToPowerSeriesPoly (L := L) H).eval (mvHenselRoot P_h α) = 0 := by
      have hH_eq : mvPolyToPowerSeriesPoly (L := L) H =
          Polynomial.hasseDeriv (e - 1) (mvPolyToPowerSeriesPoly (L := L) P_f) := by
        simp [mvPolyToPowerSeriesPoly_apply, H, Polynomial.hasseDeriv_map]
      obtain ⟨U_h, hU_h⟩ := Polynomial.dvd_iff_isRoot.mpr hφ_spec.2
      rw [hH_eq, hfac, map_mul, map_pow, hU_h, mul_pow, mul_assoc,
        (Polynomial.taylor_coeff (r := mvHenselRoot P_h α) (f := _) (e - 1)).symm,
        Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X_sub_C,
        Polynomial.coeff_X_pow_mul']
      exact ite_eq_right (by omega : ¬ e ≤ e - 1)
    have haev_eq : aeval (Fin.lastCases ψ MvPowerSeries.X) H_α =
        (mvPolyToPowerSeriesPoly (L := L) H).eval (mvHenselRoot P_h α) := by
      rw [eval_mvPolyToPowerSeriesPoly_eq_aeval]
      dsimp only [H_α]
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 1
      ext k
      refine Fin.lastCases ?_ (fun i => by simp) k
      simp [ψ, MvPowerSeries.algebraMap_apply]
    rw [haev_eq, hH_ps]
  exact ⟨hψ0, hH_root, hcc_pderiv, hder_val⟩

end MultivariateHensel

section SanityChecks

private example {F : Type*} [Field F] :
    ∃! φ : MvPowerSeries (Fin 1) F,
      MvPowerSeries.constantCoeff φ = 0 ∧
        (mvPolyToPowerSeriesPoly (L := F)
          (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F)).eval φ = 0 := by
  have hspec :
      specZeroPoly (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F) =
        Polynomial.X := by
    have hx1 : (1 : Fin 2) = Fin.last 1 := rfl
    have hx0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    rw [specZeroPoly_eq_map_constantCoeff, map_sub, hx1, MvPolynomial.lastVariableEquiv_X_last,
      hx0, MvPolynomial.lastVariableEquiv_X_castSucc]
    simp
  exact existsUnique_mvPowerSeries_root (K := F) (L := F)
    (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F) (α := 0)
    (by simp [hspec]) (by simp [hspec])

private example {F : Type*} [Field F] [Infinite F] :
    ∃ (a b : Fin 1 → F) (c_m : F),
      c_m ≠ 0 ∧
      (specZeroPoly (MvPolynomial.C c_m⁻¹ *
        preprocPoly a b (MvPolynomial.X 0 : MvPolynomial (Fin 1) F))).Separable := by
  have hh : Irreducible (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) := by
    let e := (MvPolynomial.finSuccEquiv F 0).toMulEquiv
    have hX : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    exact (MulEquiv.irreducible_iff e).mp (hX ▸ Polynomial.irreducible_X)
  have hndvd : ¬ (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) ∣ 1 :=
    fun hdvd ↦ hh.not_isUnit (isUnit_of_dvd_one hdvd)
  have hpd : ∃ i₀ : Fin 1, MvPolynomial.pderiv i₀ (MvPolynomial.X 0 : MvPolynomial (Fin 1) F) ≠ 0 :=
    ⟨0, by simp⟩
  obtain ⟨a, b, c_m, -, hc, -, -, -, -, -, hsep, -, -⟩ :=
    exists_valid_preproc_infinite hh hndvd hpd
  exact ⟨a, b, c_m, hc, hsep⟩

private example {F L : Type*} [Field F] [Field L] [IsAlgClosed L] [Algebra F L] :
    let P : MvPolynomial (Fin 2) F := MvPolynomial.X 1 - MvPolynomial.X 0
    let Z := @Multiset.toFinset L (Classical.decEq L) ((specZeroPoly P).map (algebraMap F L)).roots
    mvPolyToPowerSeriesPoly (L := L) P =
      ∏ α ∈ Z, (Polynomial.X -
        Polynomial.C (mvHenselRoot P α) : Polynomial (MvPowerSeries (Fin 1) L)) := by
  have hx1 : (1 : Fin 2) = Fin.last 1 := rfl
  have hx0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have hmon : (MvPolynomial.lastVariableEquiv F 1
      (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F)).Monic := by
    rw [map_sub, hx1, MvPolynomial.lastVariableEquiv_X_last, hx0,
      MvPolynomial.lastVariableEquiv_X_castSucc]
    exact Polynomial.monic_X_sub_C _
  have hsep : (specZeroPoly
      (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F)).Separable := by
    have hspec : specZeroPoly (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F) =
        Polynomial.X := by
      rw [specZeroPoly_eq_map_constantCoeff, map_sub, hx1, MvPolynomial.lastVariableEquiv_X_last,
        hx0, MvPolynomial.lastVariableEquiv_X_castSucc]
      simp
    rw [hspec]
    exact Polynomial.separable_X
  exact prod_X_sub_C_mvHenselRoot hmon hsep

end SanityChecks

end Cslib.RingTheory.PowerSeries
