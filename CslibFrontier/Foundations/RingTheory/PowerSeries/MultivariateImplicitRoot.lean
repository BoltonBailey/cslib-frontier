/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate (Mathlib, multivariate implicit power-series root truncation formulas)

public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.Trunc

import CslibFrontier.Foundations.RingTheory.PowerSeries.ImplicitRootSeries
import Mathlib.Tactic.FinCases

/-!
# Multivariate Implicit Power-Series Root Truncation Formulas

This module lifts the univariate/bivariate arbitrary-field and positive-characteristic Hasse
implicit root series from `CslibFrontier.Foundations.RingTheory.PowerSeries.ImplicitRootSeries` to
arbitrary multivariate formal power series `φ ∈ F⟦x_1, …, x_n⟧` via homogeneous scaling
`x_i ↦ t x_i` over the rational function field `FractionRing (MvPolynomial (Fin n) F)`, inside
`namespace Cslib.RingTheory.PowerSeries`.

## Main definitions

* `Cslib.RingTheory.PowerSeries.homogeneousComponentPolynomial`: the degree-$k$ homogeneous
  component of a multivariate formal power series as a multivariate polynomial.
* `Cslib.RingTheory.PowerSeries.scaleHomog`, `Cslib.RingTheory.PowerSeries.scaleBivar`: the
  homogeneous scaling homomorphisms $x_i \mapsto t x_i$ into univariate and bivariate formal power
  series over `FractionRing (MvPolynomial (Fin n) F)`.
* `Cslib.RingTheory.PowerSeries.polyHasseDerivLast`: the $j$-th Hasse derivative in the last
  variable of a multivariate polynomial `P : MvPolynomial (Fin (n + 1)) R`.

## Main results

* `Cslib.RingTheory.PowerSeries.polyHasseDerivLast_one`: the first Hasse derivative coincides with
  `MvPolynomial.pderiv (Fin.last n)`.
* `Cslib.RingTheory.PowerSeries.totalDegree_polyHasseDerivLast_le`: total-degree bound
  `(polyHasseDerivLast q P).totalDegree ≤ P.totalDegree - q`.
* `Cslib.RingTheory.PowerSeries.truncTotal_implicit_root_eq_sum`: degree-$\le d$ truncation formula
  for multivariate simple implicit power-series roots over an arbitrary field.
* `Cslib.RingTheory.PowerSeries.truncTotal_implicit_root_charP_eq_sum`: positive-characteristic
  degree-$\le d$ truncation formula for $\varphi^{p^\ell}$ at roots of multiplicity $p^\ell e$
  ($\gcd(p, e) = 1$).

## References

* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
* [I. M. Gessel, *Lagrange inversion*][Gessel2016].
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset MvPolynomial
open scoped _root_.PowerSeries

/-! ### Multivariate homogeneous scaling and implicit root truncation -/

section MultivariateImplicitRoots

/-- The degree-`k` homogeneous component of a multivariate power series, as a polynomial. -/
noncomputable def homogeneousComponentPolynomial {σ R : Type*} [Finite σ]
    [CommSemiring R] (k : ℕ) (f : MvPowerSeries σ R) : MvPolynomial σ R :=
  MvPolynomial.homogeneousComponent k (MvPowerSeries.truncTotal (k + 1) f)

/-- Coercing `homogeneousComponentPolynomial k f` to `MvPowerSeries` recovers
`MvPowerSeries.homogeneousComponent k f`. -/
@[simp]
theorem coe_homogeneousComponentPolynomial {σ R : Type*} [Finite σ] [CommSemiring R]
    (k : ℕ) (f : MvPowerSeries σ R) :
    (homogeneousComponentPolynomial k f : MvPowerSeries σ R) =
      MvPowerSeries.homogeneousComponent k f := by
  ext d
  rw [MvPolynomial.coeff_coe, homogeneousComponentPolynomial,
    MvPolynomial.coeff_homogeneousComponent, MvPowerSeries.coeff_homogeneousComponent]
  split_ifs with hd
  · exact MvPowerSeries.coeff_truncTotal f (by omega)
  · rfl

private theorem truncTotal_eq_sum_homogeneousComponentPolynomial {σ R : Type*} [Finite σ]
    [CommSemiring R] (n : ℕ) (f : MvPowerSeries σ R) :
    MvPowerSeries.truncTotal n f = ∑ k ∈ range n, homogeneousComponentPolynomial k f := by
  apply MvPolynomial.coe_inj.mp
  rw [MvPowerSeries.truncTotal_eq_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, coe_homogeneousComponentPolynomial]

private theorem homogeneousComponent_zero {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries σ R) :
    MvPowerSeries.homogeneousComponent 0 f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  classical
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_C]
  split_ifs with hd1 hd2 hd2
  · rw [hd2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · exfalso
    apply hd2
    ext i
    simp only [FunLike.coe_zero, Pi.zero_apply]
    by_contra hi
    have hle : d i ≤ d.degree :=
      Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
    omega
  · exfalso
    exact hd1 (by simp [hd2])
  · rfl

private theorem homogeneousComponent_C_of_ne_zero {σ R : Type*} [CommSemiring R] {k : ℕ}
    (hk : k ≠ 0) (r : R) :
    MvPowerSeries.homogeneousComponent k (MvPowerSeries.C r : MvPowerSeries σ R) = 0 := by
  classical
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_C, map_zero]
  split_ifs with hd1 hd2
  · exfalso
    exact hk (by simpa [hd2] using hd1.symm)
  · rfl
  · rfl

private noncomputable def snocIdx {n : ℕ} (d : Fin n →₀ ℕ) (b : ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.snoc d b)

@[simp]
private theorem snocIdx_castSucc {n : ℕ} (d : Fin n →₀ ℕ) (b : ℕ) (k : Fin n) :
    snocIdx d b k.castSucc = d k := by
  simp [snocIdx]

@[simp]
private theorem snocIdx_last {n : ℕ} (d : Fin n →₀ ℕ) (b : ℕ) :
    snocIdx d b (Fin.last n) = b := by
  simp [snocIdx]

private theorem eq_snocIdx {n : ℕ} (e : Fin (n + 1) →₀ ℕ) :
    e = snocIdx (Finsupp.equivFunOnFinite.symm (fun k => e k.castSucc)) (e (Fin.last n)) := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp

private theorem snocIdx_add {n : ℕ} (d₁ d₂ : Fin n →₀ ℕ) (b₁ b₂ : ℕ) :
    snocIdx (d₁ + d₂) (b₁ + b₂) = snocIdx d₁ b₁ + snocIdx d₂ b₂ := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp

private noncomputable def mvCoeffLast {R : Type*} [Semiring R] {n : ℕ} (b : ℕ)
    (P : MvPowerSeries (Fin (n + 1)) R) : MvPowerSeries (Fin n) R :=
  fun d => MvPowerSeries.coeff (snocIdx d b) P

@[simp]
private theorem coeff_mvCoeffLast {R : Type*} [Semiring R] {n : ℕ} (b : ℕ)
    (P : MvPowerSeries (Fin (n + 1)) R) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (mvCoeffLast b P) = MvPowerSeries.coeff (snocIdx d b) P :=
  rfl

private theorem mvCoeffLast_mul {R : Type*} [Semiring R] {n : ℕ} (b : ℕ)
    (P Q : MvPowerSeries (Fin (n + 1)) R) :
    mvCoeffLast b (P * Q) =
      ∑ ij ∈ antidiagonal b, mvCoeffLast ij.1 P * mvCoeffLast ij.2 Q := by
  ext d
  rw [coeff_mvCoeffLast, MvPowerSeries.coeff_mul, map_sum]
  simp_rw [MvPowerSeries.coeff_mul]
  let proj : (Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ) → ℕ × ℕ :=
    fun uv => (uv.1 (Fin.last n), uv.2 (Fin.last n))
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := antidiagonal b) (fun uv huv => by
    rw [HasAntidiagonal.mem_antidiagonal] at huv ⊢
    have := congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) huv
    simpa [proj] using this)]
  refine sum_congr rfl fun ij hij => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  refine Finset.sum_bij
    (fun uv _ => (Finsupp.equivFunOnFinite.symm (fun k => uv.1 k.castSucc),
      Finsupp.equivFunOnFinite.symm (fun k => uv.2 k.castSucc)))
    (fun uv huv => by
      obtain ⟨huv_d, _⟩ := mem_filter.mp huv
      rw [HasAntidiagonal.mem_antidiagonal] at huv_d ⊢
      ext k
      have := congrArg (fun f : Fin (n + 1) →₀ ℕ => f k.castSucc) huv_d
      simpa using this)
    (fun u hu v hv heq => by
      obtain ⟨_, hu_p⟩ := mem_filter.mp hu
      obtain ⟨_, hv_p⟩ := mem_filter.mp hv
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      ext i
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · exact (Prod.mk.inj hu_p).1.trans (Prod.mk.inj hv_p).1.symm
        · simpa using congrArg (fun f : Fin n →₀ ℕ => f k) h1
      · refine Fin.lastCases ?_ (fun k => ?_) i
        · exact (Prod.mk.inj hu_p).2.trans (Prod.mk.inj hv_p).2.symm
        · simpa using congrArg (fun f : Fin n →₀ ℕ => f k) h2)
    (fun pq hpq => by
      rw [HasAntidiagonal.mem_antidiagonal] at hpq
      refine ⟨(snocIdx pq.1 ij.1, snocIdx pq.2 ij.2), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [HasAntidiagonal.mem_antidiagonal, ← snocIdx_add, hpq, hij]
      · simp [proj]
      · ext k <;> simp)
    (fun uv huv => by
      obtain ⟨_, huv_p⟩ := mem_filter.mp huv
      obtain ⟨hu1, hu2⟩ := Prod.mk.inj huv_p
      conv_lhs => rw [eq_snocIdx uv.1, eq_snocIdx uv.2, hu1, hu2]
      rfl)

private theorem homogeneousComponentPolynomial_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (f g : MvPowerSeries (Fin n) R) (k : ℕ) :
    homogeneousComponentPolynomial k (f * g) =
      ∑ ij ∈ antidiagonal k,
        homogeneousComponentPolynomial ij.1 f *
          homogeneousComponentPolynomial ij.2 g := by
  apply MvPolynomial.coe_inj.mp
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  simp_rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    coe_homogeneousComponentPolynomial]
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, map_sum]
  simp_rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_homogeneousComponent]
  split_ifs with hd
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun uv : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
      (uv.1.degree, uv.2.degree)) (t := antidiagonal k) (fun uv huv => by
        rw [HasAntidiagonal.mem_antidiagonal] at huv ⊢
        rw [← map_add, huv, hd])]
    refine sum_congr rfl fun ij _ => ?_
    rw [Finset.sum_filter]
    refine sum_congr rfl fun uv _ => ?_
    by_cases h1 : uv.1.degree = ij.1 <;> by_cases h2 : uv.2.degree = ij.2 <;>
      simp [Prod.ext_iff, h1, h2]
  · symm
    refine sum_eq_zero fun ij hij => sum_eq_zero fun uv huv => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij huv
    by_cases h1 : uv.1.degree = ij.1
    · have h2 : uv.2.degree ≠ ij.2 := fun h2 => hd (by rw [← huv, map_add, h1, h2, hij])
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Homogeneous scaling `x_i ↦ t x_i` sending `MvPowerSeries (Fin n) F` into univariate formal
power series over `FractionRing (MvPolynomial (Fin n) F)`. -/
noncomputable def scaleHomog (F : Type*) [Field F] (n : ℕ) :
    MvPowerSeries (Fin n) F →+* (FractionRing (MvPolynomial (Fin n) F))⟦X⟧ where
  toFun φ := PowerSeries.mk fun k =>
    algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
      (homogeneousComponentPolynomial k φ)
  map_one' := PowerSeries.ext fun k => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases eq_or_ne k 0 with rfl | hk
    · have h0 : homogeneousComponentPolynomial 0 (1 : MvPowerSeries (Fin n) F) =
          1 := by
        apply MvPolynomial.coe_inj.mp
        simp [homogeneousComponent_zero]
      simp [h0]
    · have hk0 : homogeneousComponentPolynomial k
          (1 : MvPowerSeries (Fin n) F) = 0 := by
        apply MvPolynomial.coe_inj.mp
        simpa using homogeneousComponent_C_of_ne_zero hk (1 : F)
      simp [hk, hk0]
  map_mul' φ ψ := PowerSeries.ext fun k => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, homogeneousComponentPolynomial_mul, map_sum]
    refine sum_congr rfl fun ij _ => ?_
    rw [map_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  map_zero' := PowerSeries.ext fun k => by
    have h0 : homogeneousComponentPolynomial k (0 : MvPowerSeries (Fin n) F) = 0 := by
      apply MvPolynomial.coe_inj.mp
      simp
    simp [PowerSeries.coeff_mk, h0]
  map_add' φ ψ := PowerSeries.ext fun k => by
    have hadd : homogeneousComponentPolynomial k (φ + ψ) =
        homogeneousComponentPolynomial k φ +
          homogeneousComponentPolynomial k ψ := by
      apply MvPolynomial.coe_inj.mp
      simp [map_add]
    simp [PowerSeries.coeff_mk, hadd]

/-- The `k`-th coefficient of `scaleHomog F n φ` is the image of
`homogeneousComponentPolynomial k φ` in the fraction field. -/
@[simp]
theorem coeff_scaleHomog (F : Type*) [Field F] (n k : ℕ) (φ : MvPowerSeries (Fin n) F) :
    PowerSeries.coeff k (scaleHomog F n φ) =
      algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
        (homogeneousComponentPolynomial k φ) := by
  simp [scaleHomog]

private noncomputable def scaleBivarFun (F : Type*) [Field F] (n : ℕ)
    (P : MvPowerSeries (Fin (n + 1)) F) :
    MvPowerSeries (Fin 2) (FractionRing (MvPolynomial (Fin n) F)) :=
  fun ab => PowerSeries.coeff (ab 0) (scaleHomog F n (mvCoeffLast (ab 1) P))

@[simp]
private theorem coeff_scaleBivarFun (F : Type*) [Field F] (n : ℕ)
    (P : MvPowerSeries (Fin (n + 1)) F) (ab : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff ab (scaleBivarFun F n P) =
      PowerSeries.coeff (ab 0) (scaleHomog F n (mvCoeffLast (ab 1) P)) :=
  rfl

private theorem snocIdx_zero_eq_zero_iff {n : ℕ} (d : Fin n →₀ ℕ) :
    snocIdx d 0 = 0 ↔ d = 0 :=
  ⟨fun h => Finsupp.ext fun (k : Fin n) => by
      simpa using congrArg (fun f : Fin (n + 1) →₀ ℕ => f k.castSucc) h,
   fun h => by
     subst h
     ext i
     refine Fin.lastCases (by simp) (fun k => by simp) i⟩

private theorem coeff_scaleBivarFun_monomial_ne {F : Type*} [Field F] {n : ℕ}
    (e : Fin (n + 1) →₀ ℕ) (c : F) (ab : Fin 2 →₀ ℕ) (hb : ab 1 ≠ e (Fin.last n)) :
    MvPowerSeries.coeff ab (scaleBivarFun F n (MvPowerSeries.monomial e c)) = 0 := by
  rw [coeff_scaleBivarFun]
  have hm : mvCoeffLast (ab 1) (MvPowerSeries.monomial e c) = 0 := by
    ext d
    rw [coeff_mvCoeffLast, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_zero, ite_eq_right]
    intro h
    exact hb (by simpa using congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) h)
  simp [hm]

/-- Constant coefficient of `scaleHomog F n φ`. -/
theorem constantCoeff_scaleHomog {F : Type*} [Field F] {n : ℕ}
    (φ : MvPowerSeries (Fin n) F) :
    PowerSeries.constantCoeff (scaleHomog F n φ) =
      algebraMap F (FractionRing (MvPolynomial (Fin n) F)) (MvPowerSeries.constantCoeff φ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_scaleHomog]
  have h0 : homogeneousComponentPolynomial 0 φ =
      MvPolynomial.C (MvPowerSeries.constantCoeff φ) := by
    apply MvPolynomial.coe_inj.mp
    simp [homogeneousComponent_zero]
  rw [h0, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n) F)]

private theorem scaleHomog_C {F : Type*} [Field F] {n : ℕ} (c : F) :
    scaleHomog F n (MvPowerSeries.C c) =
      PowerSeries.C (algebraMap F (FractionRing (MvPolynomial (Fin n) F)) c) := by
  ext k
  rw [PowerSeries.coeff_C]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_scaleHomog,
      MvPowerSeries.constantCoeff_C]
  · have hk0 : homogeneousComponentPolynomial k
        (MvPowerSeries.C c : MvPowerSeries (Fin n) F) = 0 := by
      apply MvPolynomial.coe_inj.mp
      simpa using homogeneousComponent_C_of_ne_zero hk c
    rw [coeff_scaleHomog, hk0, map_zero, ite_eq_right hk]

private theorem scaleBivarFun_C {F : Type*} [Field F] {n : ℕ} (c : F) :
    scaleBivarFun F n (MvPowerSeries.C c) =
      MvPowerSeries.C (algebraMap F (FractionRing (MvPolynomial (Fin n) F)) c) := by
  ext ab
  rcases eq_or_ne (ab 1) 0 with hb0 | hb0
  · rw [coeff_scaleBivarFun]
    have hm : mvCoeffLast 0 (MvPowerSeries.C c : MvPowerSeries (Fin (n + 1)) F) =
        MvPowerSeries.C c := by
      ext d
      rw [coeff_mvCoeffLast, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
      exact if_congr (snocIdx_zero_eq_zero_iff d) rfl rfl
    rw [hb0, hm, scaleHomog_C, PowerSeries.coeff_C]
    conv_rhs => rw [eq_bivarIdx ab, hb0, MvPowerSeries.coeff_C]
    have hiff : ab 0 = 0 ↔ bivarIdx (ab 0) 0 = 0 :=
      ⟨fun h => by rw [h, bivarIdx_zero_zero],
       fun h => by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h⟩
    exact if_congr hiff rfl rfl
  · rw [show (MvPowerSeries.C c : MvPowerSeries (Fin (n + 1)) F) = MvPowerSeries.monomial 0 c from
        rfl,
      coeff_scaleBivarFun_monomial_ne 0 c ab (by simpa using hb0), MvPowerSeries.coeff_C,
      ite_eq_right]
    intro h
    exact hb0 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h)

private theorem scaleBivarFun_map_one (F : Type*) [Field F] (n : ℕ) :
    scaleBivarFun F n 1 = 1 := by
  simpa using scaleBivarFun_C (F := F) (n := n) 1

private theorem scaleBivarFun_map_mul (F : Type*) [Field F] (n : ℕ)
    (P Q : MvPowerSeries (Fin (n + 1)) F) :
    scaleBivarFun F n (P * Q) = scaleBivarFun F n P * scaleBivarFun F n Q := by
  ext ab
  rw [coeff_scaleBivarFun, mvCoeffLast_mul, map_sum, map_sum]
  simp_rw [map_mul, PowerSeries.coeff_mul]
  rw [MvPowerSeries.coeff_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun uv : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) =>
    (uv.1 1, uv.2 1)) (t := antidiagonal (ab 1)) (fun uv huv => by
      rw [HasAntidiagonal.mem_antidiagonal] at huv ⊢
      simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) huv)]
  refine sum_congr rfl fun b₁b₂ hb => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hb
  refine Finset.sum_bij (fun a₁a₂ _ => (bivarIdx a₁a₂.1 b₁b₂.1, bivarIdx a₁a₂.2 b₁b₂.2))
    (fun a₁a₂ ha => by
      rw [HasAntidiagonal.mem_antidiagonal] at ha
      refine mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr ?_, by simp⟩
      rw [← bivarIdx_add, ha, hb, ← eq_bivarIdx ab])
    (fun u _ v _ h => by
      ext
      · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) (Prod.mk.inj h).1
      · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) (Prod.mk.inj h).2)
    (fun uv huv => by
      obtain ⟨huv_eq, huv_1⟩ := mem_filter.mp huv
      obtain ⟨hu1, hv1⟩ := Prod.mk.inj huv_1
      rw [HasAntidiagonal.mem_antidiagonal] at huv_eq
      refine ⟨(uv.1 0, uv.2 0), HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
      · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) huv_eq
      · exact Prod.ext (by rw [← hu1, ← eq_bivarIdx uv.1])
          (by rw [← hv1, ← eq_bivarIdx uv.2]))
    (fun a₁a₂ _ => by simp [coeff_scaleBivarFun, -coeff_scaleHomog])

private theorem scaleBivarFun_map_zero (F : Type*) [Field F] (n : ℕ) :
    scaleBivarFun F n 0 = 0 := by
  ext ab
  have hm0 : mvCoeffLast (ab 1) (0 : MvPowerSeries (Fin (n + 1)) F) = 0 := by
    ext
    rfl
  rw [coeff_scaleBivarFun, hm0, RingHom.map_zero, map_zero (PowerSeries.coeff (ab 0)),
    MvPowerSeries.coeff_zero]

private theorem scaleBivarFun_map_add (F : Type*) [Field F] (n : ℕ)
    (P Q : MvPowerSeries (Fin (n + 1)) F) :
    scaleBivarFun F n (P + Q) = scaleBivarFun F n P + scaleBivarFun F n Q := by
  ext ab
  have hma : mvCoeffLast (ab 1) (P + Q) = mvCoeffLast (ab 1) P + mvCoeffLast (ab 1) Q := by
    ext
    rfl
  rw [coeff_scaleBivarFun, hma, RingHom.map_add, map_add, map_add, coeff_scaleBivarFun,
    coeff_scaleBivarFun]

/-- Bivariate homogeneous scaling `x_i ↦ t x_i, y ↦ y` sending `MvPowerSeries (Fin (n + 1)) F`
into `MvPowerSeries (Fin 2) (FractionRing (MvPolynomial (Fin n) F))`. -/
noncomputable def scaleBivar (F : Type*) [Field F] (n : ℕ) :
    MvPowerSeries (Fin (n + 1)) F →+*
      MvPowerSeries (Fin 2) (FractionRing (MvPolynomial (Fin n) F)) where
  toFun := scaleBivarFun F n
  map_one' := scaleBivarFun_map_one F n
  map_mul' := scaleBivarFun_map_mul F n
  map_zero' := scaleBivarFun_map_zero F n
  map_add' := scaleBivarFun_map_add F n

@[simp]
private theorem coeff_scaleBivar {F : Type*} [Field F] {n : ℕ}
    (P : MvPowerSeries (Fin (n + 1)) F) (ab : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff ab (scaleBivar F n P) =
      PowerSeries.coeff (ab 0) (scaleHomog F n (mvCoeffLast (ab 1) P)) :=
  rfl

private theorem bivarCoeffY_scaleBivar {F : Type*} [Field F] {n : ℕ} (b : ℕ)
    (P : MvPowerSeries (Fin (n + 1)) F) :
    bivarCoeffY b (scaleBivar F n P) = scaleHomog F n (mvCoeffLast b P) := by
  ext a
  simp [coeff_bivarCoeffY]

/-- Constant coefficient of `scaleBivar F n P`. -/
theorem constantCoeff_scaleBivar {F : Type*} [Field F] {n : ℕ}
    (P : MvPowerSeries (Fin (n + 1)) F) :
    MvPowerSeries.constantCoeff (scaleBivar F n P) =
      algebraMap F (FractionRing (MvPolynomial (Fin n) F)) (MvPowerSeries.constantCoeff P) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_scaleBivar]
  have h00 : (0 : Fin 2 →₀ ℕ) 0 = 0 := rfl
  have h01 : (0 : Fin 2 →₀ ℕ) 1 = 0 := rfl
  rw [h00, h01, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_scaleHomog]
  congr 1
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mvCoeffLast]
  have hs00 : (snocIdx 0 0 : Fin (n + 1) →₀ ℕ) = 0 := by
    ext i
    refine Fin.lastCases (by simp) (fun k => by simp) i
  rw [hs00]

/-- `scaleBivar` maps scalar power series to scalar power series. -/
theorem scaleBivar_C {F : Type*} [Field F] {n : ℕ} (c : F) :
    scaleBivar F n (MvPowerSeries.C c) =
      MvPowerSeries.C (algebraMap F (FractionRing (MvPolynomial (Fin n) F)) c) :=
  scaleBivarFun_C c

/-- `scaleBivar` maps the last variable `X (Fin.last n)` to `X 1`. -/
theorem scaleBivar_X_last (F : Type*) [Field F] (n : ℕ) :
    scaleBivar F n (MvPowerSeries.X (Fin.last n)) = MvPowerSeries.X 1 := by
  ext ab
  rcases eq_or_ne (ab 1) 1 with hb1 | hb1
  · rw [coeff_scaleBivar]
    have hm1 : mvCoeffLast 1 (MvPowerSeries.X (Fin.last n) : MvPowerSeries (Fin (n + 1)) F) =
        1 := by
      ext d
      rw [coeff_mvCoeffLast, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one]
      have hiff : snocIdx d 1 = Finsupp.single (Fin.last n) 1 ↔ d = 0 :=
        ⟨fun h => Finsupp.ext fun (k : Fin n) => by
          simpa [Fin.castSucc_ne_last] using congrArg (fun f : Fin (n + 1) →₀ ℕ => f k.castSucc) h,
         fun h => by
          subst h
          ext i
          refine Fin.lastCases (by simp) (fun k => by simp [Fin.castSucc_ne_last]) i⟩
      exact if_congr hiff rfl rfl
    rw [hb1, hm1, map_one, PowerSeries.coeff_one]
    conv_rhs => rw [eq_bivarIdx ab, hb1, MvPowerSeries.coeff_X]
    have hiff : ab 0 = 0 ↔ bivarIdx (ab 0) 1 = Finsupp.single 1 1 :=
      ⟨fun h => by
        rw [h]
        ext i
        fin_cases i <;> simp,
       fun h => by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h⟩
    exact if_congr hiff rfl rfl
  · rw [show scaleBivar F n (MvPowerSeries.X (Fin.last n)) =
        scaleBivarFun F n (MvPowerSeries.monomial (Finsupp.single (Fin.last n) 1) 1) from rfl,
      coeff_scaleBivarFun_monomial_ne (Finsupp.single (Fin.last n) 1) 1 ab (by simpa using hb1),
      MvPowerSeries.coeff_X, ite_eq_right]
    intro h
    exact hb1 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h)

/-- `scaleBivar` embeds `n`-variable power series via `scaleHomog` in the `t` variable (`0`). -/
theorem scaleBivar_rename_castSucc {F : Type*} [Field F] {n : ℕ}
    (φ : MvPowerSeries (Fin n) F) :
    scaleBivar F n (MvPowerSeries.rename Fin.castSucc φ) =
      (scaleHomog F n φ).toMvPowerSeries (0 : Fin 2) := by
  ext ab
  rw [coeff_scaleBivar]
  conv_rhs => rw [eq_bivarIdx ab, coeff_toMvPowerSeries_zero]
  split_ifs with hb0
  · rw [hb0]
    refine congrArg (PowerSeries.coeff (ab 0)) (congrArg (scaleHomog F n) ?_)
    ext d
    rw [coeff_mvCoeffLast, MvPowerSeries.coeff_rename]
    rw [Finset.sum_eq_single d]
    · intro u hu hud
      exfalso
      apply hud
      ext k
      have hmap : Finsupp.mapDomain (Fin.castSucc : Fin n → Fin (n + 1)) u = snocIdx d 0 := by
        simpa using hu
      have hk := congrArg (fun f : Fin (n + 1) →₀ ℕ => f k.castSucc) hmap
      rwa [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n), snocIdx_castSucc] at hk
    · intro hd_not
      exfalso
      apply hd_not
      simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
      ext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [snocIdx_last, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨k, hk⟩
        exact Fin.castSucc_ne_last k hk
      · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n), snocIdx_castSucc]
  · have hm0 : mvCoeffLast (ab 1) (MvPowerSeries.rename Fin.castSucc φ) = 0 := by
      ext d
      rw [coeff_mvCoeffLast, MvPowerSeries.coeff_zero, MvPowerSeries.coeff_rename]
      refine Finset.sum_eq_zero fun u hu => ?_
      exfalso
      have hmap : Finsupp.mapDomain Fin.castSucc u = snocIdx d (ab 1) := by simpa using hu
      have hlast := congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) hmap
      rw [snocIdx_last, Finsupp.mapDomain_of_notMem_range] at hlast
      · exact hb0 hlast.symm
      · rintro ⟨k, hk⟩
        exact Fin.castSucc_ne_last k hk
    rw [hm0, RingHom.map_zero, map_zero (PowerSeries.coeff (ab 0))]

/-- `j`-th Hasse derivative in the last variable of `P : MvPolynomial (Fin (n + 1)) R`. -/
@[expose] noncomputable def polyHasseDerivLast {R : Type*} [CommSemiring R] {n : ℕ} (j : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) : MvPolynomial (Fin (n + 1)) R :=
  (lastVariableEquiv R n).symm (Polynomial.hasseDeriv j (lastVariableEquiv R n P))

@[simp]
theorem lastVariableEquiv_polyHasseDerivLast {R : Type*} [CommSemiring R] {n : ℕ} (j : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) :
    lastVariableEquiv R n (polyHasseDerivLast j P) =
      Polynomial.hasseDeriv j (lastVariableEquiv R n P) :=
  (lastVariableEquiv R n).apply_symm_apply _

private theorem coeff_lastVariableEquiv_eq_mvCoeffLast {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (b : ℕ) :
    (((lastVariableEquiv R n P).coeff b : MvPolynomial (Fin n) R) : MvPowerSeries (Fin n) R) =
      mvCoeffLast b (P : MvPowerSeries (Fin (n + 1)) R) := by
  induction P using MvPolynomial.induction_on generalizing b with
  | C a =>
    ext d
    rw [MvPolynomial.coeff_coe, coeff_mvCoeffLast, MvPolynomial.coeff_coe,
      lastVariableEquiv_C, Polynomial.coeff_C, _root_.MvPolynomial.coeff_C]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp only [↓reduceIte, _root_.MvPolynomial.coeff_C]
      refine if_congr ?_ rfl rfl
      exact (snocIdx_zero_eq_zero_iff d).symm
    · rw [ite_eq_right hb0, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
        eq_comm, ite_eq_right]
      intro h
      have h0b : b = 0 := by simpa using congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) h
      exact hb0 h0b
  | add p q hp hq =>
    ext d
    have h1 := congrArg (MvPowerSeries.coeff d) (hp b)
    have h2 := congrArg (MvPowerSeries.coeff d) (hq b)
    simpa [map_add, coeff_mvCoeffLast] using congrArg₂ (· + ·) h1 h2
  | mul_X p i ih =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · cases b with
      | zero =>
        ext d
        rw [MvPolynomial.coeff_coe, coeff_mvCoeffLast, MvPolynomial.coeff_coe,
          map_mul, lastVariableEquiv_X_last, Polynomial.coeff_mul_X_zero,
          AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
          _root_.MvPolynomial.coeff_mul_X']
        simp
      | succ b =>
        rw [map_mul, lastVariableEquiv_X_last, Polynomial.coeff_mul_X, ih b]
        ext d
        rw [coeff_mvCoeffLast, coeff_mvCoeffLast, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
          _root_.MvPolynomial.coeff_mul_X', ite_eq_left (by simp)]
        congr 1
        ext j
        refine Fin.lastCases (by simp) (fun m => by simp [Fin.castSucc_ne_last]) j
    · rw [map_mul, lastVariableEquiv_X_castSucc, mul_comm, Polynomial.coeff_C_mul, mul_comm]
      ext d
      rw [MvPolynomial.coeff_coe, coeff_mvCoeffLast, MvPolynomial.coeff_coe,
        _root_.MvPolynomial.coeff_mul_X', _root_.MvPolynomial.coeff_mul_X']
      have hcond : k.castSucc ∈ (snocIdx d b).support ↔ k ∈ d.support := by simp
      by_cases h1 : k ∈ d.support
      · rw [ite_eq_left h1, ite_eq_left (hcond.mpr h1)]
        have hib := congrArg (MvPowerSeries.coeff (d - Finsupp.single k 1)) (ih b)
        rw [MvPolynomial.coeff_coe, coeff_mvCoeffLast, MvPolynomial.coeff_coe] at hib
        refine hib.trans (congrArg p.coeff ?_)
        ext j
        refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun m => ?_) j
        rcases eq_or_ne m k with rfl | hne
        · simp
        · simp [hne, Fin.castSucc_inj.not.mpr hne]
      · rw [ite_eq_right h1, ite_eq_right (mt hcond.mp h1)]

private theorem coeff_polyHasseDerivLast {K : Type*} [CommSemiring K] {n : ℕ}
    (q : ℕ) (P : MvPolynomial (Fin (n + 1)) K) (e : Fin (n + 1) →₀ ℕ) :
    (polyHasseDerivLast q P).coeff e =
      ((e (Fin.last n) + q).choose q : K) * P.coeff (e + Finsupp.single (Fin.last n) q) := by
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => e k.castSucc
  have he : e = snocIdx d (e (Fin.last n)) := by
    ext i
    refine Fin.lastCases (by simp [snocIdx]) (fun k => by simp [d, snocIdx]) i
  have heq : e + Finsupp.single (Fin.last n) q = snocIdx d (e (Fin.last n) + q) := by
    ext i
    refine Fin.lastCases (by simp [snocIdx])
      (fun k => by simp [d, snocIdx, Fin.castSucc_ne_last]) i
  have h1 := congrArg (MvPowerSeries.coeff d)
    (coeff_lastVariableEquiv_eq_mvCoeffLast (polyHasseDerivLast q P) (e (Fin.last n)))
  have h2 := congrArg (MvPowerSeries.coeff d)
    (coeff_lastVariableEquiv_eq_mvCoeffLast P (e (Fin.last n) + q))
  rw [lastVariableEquiv_polyHasseDerivLast, Polynomial.hasseDeriv_coeff, MvPolynomial.coeff_coe,
    coeff_mvCoeffLast, MvPolynomial.coeff_coe, ← he, ← MvPolynomial.C_eq_natCast,
    MvPolynomial.coeff_C_mul] at h1
  rw [MvPolynomial.coeff_coe, coeff_mvCoeffLast, MvPolynomial.coeff_coe, ← heq] at h2
  rw [← h1, h2]

/-- The first Hasse derivative in the last variable coincides with `MvPolynomial.pderiv`. -/
theorem polyHasseDerivLast_one {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) :
    polyHasseDerivLast 1 P = MvPolynomial.pderiv (Fin.last n) P := by
  ext e
  rw [coeff_polyHasseDerivLast, coeff_pderiv, Nat.choose_one_right, Nat.cast_add, Nat.cast_one,
    mul_comm]

/-- Total-degree bound for `polyHasseDerivLast`. -/
theorem totalDegree_polyHasseDerivLast_le {K : Type*} [CommSemiring K] {n : ℕ}
    (q : ℕ) (P : MvPolynomial (Fin (n + 1)) K) :
    (polyHasseDerivLast q P).totalDegree ≤ P.totalDegree - q := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun e he => ?_
  have hc : P.coeff (e + Finsupp.single (Fin.last n) q) ≠ 0 := fun h0 =>
    mem_support_iff.mp he (by rw [coeff_polyHasseDerivLast, h0, mul_zero])
  have hd := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hd
  omega

private theorem scaleBivar_polyHasseDerivLast {F : Type*} [Field F] {n : ℕ} (j : ℕ)
    (P : MvPolynomial (Fin (n + 1)) F) :
    scaleBivar F n (polyHasseDerivLast j P : MvPowerSeries (Fin (n + 1)) F) =
      bivarHasseDerivY j (scaleBivar F n (P : MvPowerSeries (Fin (n + 1)) F)) := by
  ext ab
  rw [eq_bivarIdx ab]
  have h1 : MvPowerSeries.coeff (bivarIdx (ab 0) (ab 1))
      (scaleBivar F n (polyHasseDerivLast j P : MvPowerSeries (Fin (n + 1)) F)) =
      PowerSeries.coeff (ab 0) (bivarCoeffY (ab 1)
        (scaleBivar F n (polyHasseDerivLast j P : MvPowerSeries (Fin (n + 1)) F))) := by
    rw [coeff_bivarCoeffY]
  have h2 : MvPowerSeries.coeff (bivarIdx (ab 0) (ab 1))
      (bivarHasseDerivY j (scaleBivar F n (P : MvPowerSeries (Fin (n + 1)) F))) =
      ((ab 1 + j).choose j : FractionRing (MvPolynomial (Fin n) F)) *
        PowerSeries.coeff (ab 0) (bivarCoeffY (ab 1 + j)
          (scaleBivar F n (P : MvPowerSeries (Fin (n + 1)) F))) := by
    rw [coeff_bivarHasseDerivY, bivarIdx_apply_one, coeff_bivarCoeffY]
    have hb_add : bivarIdx (ab 0) (ab 1) + Finsupp.single 1 j = bivarIdx (ab 0) (ab 1 + j) := by
      ext i
      fin_cases i <;> simp
    rw [hb_add]
  rw [h1, h2, bivarCoeffY_scaleBivar, bivarCoeffY_scaleBivar,
    ← coeff_lastVariableEquiv_eq_mvCoeffLast, ← coeff_lastVariableEquiv_eq_mvCoeffLast,
    polyHasseDerivLast, AlgEquiv.apply_symm_apply, Polynomial.hasseDeriv_coeff]
  have hnsmul : (((ab 1 + j).choose j * (lastVariableEquiv F n P).coeff (ab 1 + j) :
      MvPolynomial (Fin n) F) : MvPowerSeries (Fin n) F) =
      (((ab 1 + j).choose j : ℕ) : MvPowerSeries (Fin n) F) *
        (((lastVariableEquiv F n P).coeff (ab 1 + j) : MvPolynomial (Fin n) F) :
          MvPowerSeries (Fin n) F) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul, map_natCast,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  rw [hnsmul, map_mul, map_natCast, ← map_natCast PowerSeries.C,
    PowerSeries.coeff_C_mul]

/-- `scaleBivar` intertwines `MvPolynomial.pderiv (Fin.last n)` with `MvPowerSeries.pderiv 1`. -/
theorem scaleBivar_pderiv_last {F : Type*} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) :
    MvPowerSeries.pderiv 1 (scaleBivar F n (P : MvPowerSeries (Fin (n + 1)) F)) =
      scaleBivar F n (MvPolynomial.pderiv (Fin.last n) P : MvPowerSeries (Fin (n + 1)) F) := by
  rw [← polyHasseDerivLast_one, scaleBivar_polyHasseDerivLast, bivarHasseDerivY_one]

private theorem subst_scaleBivar_coe {F : Type*} [Field F] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) {φ : MvPowerSeries (Fin n) F}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0) :
    (scaleBivar F n (P : MvPowerSeries (Fin (n + 1)) F)).subst
      ![PowerSeries.X, scaleHomog F n φ] =
      scaleHomog F n (MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) P) := by
  have hφK0 : PowerSeries.constantCoeff (scaleHomog F n φ) = 0 := by
    rw [constantCoeff_scaleHomog, hφ0, map_zero]
  have hsub : MvPowerSeries.HasSubst
      ![(PowerSeries.X : (FractionRing (MvPolynomial (Fin n) F))⟦X⟧), scaleHomog F n φ] :=
    hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφK0)
  let Φ₁ : MvPolynomial (Fin (n + 1)) F →+* (FractionRing (MvPolynomial (Fin n) F))⟦X⟧ :=
    ((MvPowerSeries.substAlgHom hsub).toRingHom.comp (scaleBivar F n)).comp
      MvPolynomial.coeToMvPowerSeries.ringHom
  let Φ₂ : MvPolynomial (Fin (n + 1)) F →+* (FractionRing (MvPolynomial (Fin n) F))⟦X⟧ :=
    (scaleHomog F n).comp
      (MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) :
        MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPowerSeries (Fin n) F).toRingHom
  rw [← MvPowerSeries.substAlgHom_apply hsub]
  change Φ₁ P = Φ₂ P
  have hhom : Φ₁ = Φ₂ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [Φ₁, Φ₂, RingHom.coe_comp, Function.comp_apply,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, scaleBivar_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, MvPowerSeries.algebraMap_apply]
      have h1 : (MvPowerSeries.substAlgHom hsub)
          (MvPowerSeries.C (algebraMap F (FractionRing (MvPolynomial (Fin n) F)) c)) =
          PowerSeries.C (algebraMap F (FractionRing (MvPolynomial (Fin n) F)) c) :=
        (MvPowerSeries.substAlgHom hsub).commutes _
      rw [h1, Algebra.algebraMap_self, RingHom.id_apply, scaleHomog_C]
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · simp only [Φ₁, Φ₂, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
          scaleBivar_X_last, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          Fin.lastCases_last, MvPowerSeries.substAlgHom_apply,
          MvPowerSeries.subst_X hsub (1 : Fin 2), Matrix.cons_val_one, Matrix.cons_val_zero]
      · simp only [Φ₁, Φ₂, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Fin.lastCases_castSucc]
        have hxk : (MvPowerSeries.X k.castSucc : MvPowerSeries (Fin (n + 1)) F) =
            MvPowerSeries.rename Fin.castSucc (MvPowerSeries.X k) := by
          rw [MvPowerSeries.rename_X]
        rw [hxk, scaleBivar_rename_castSucc, MvPowerSeries.substAlgHom_apply,
          PowerSeries.subst_toMvPowerSeries hsub, Matrix.cons_val_zero, PowerSeries.X_subst]
  exact RingHom.congr_fun hhom P

private theorem truncTotal_eq_truncateTotalDegree_of_trunc_scaleHomog {F : Type*} [Field F]
    {n d : ℕ} {φ : MvPowerSeries (Fin n) F} {R_poly : MvPolynomial (Fin n) F}
    (htr : PowerSeries.trunc (d + 1) (scaleHomog F n φ) =
      PowerSeries.trunc (d + 1) (scaleHomog F n (R_poly : MvPowerSeries (Fin n) F))) :
    MvPowerSeries.truncTotal (d + 1) φ = truncateTotalDegree d R_poly := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) F)
    (FractionRing (MvPolynomial (Fin n) F))
  have hhom_eq (k : ℕ) (hk : k < d + 1) :
      homogeneousComponentPolynomial k φ =
        MvPolynomial.homogeneousComponent k R_poly := by
    have hc := congrArg (fun q => q.coeff k) htr
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk,
      coeff_scaleHomog, coeff_scaleHomog] at hc
    have hR : homogeneousComponentPolynomial k (R_poly : MvPowerSeries (Fin n) F) =
        MvPolynomial.homogeneousComponent k R_poly := by
      ext s
      rw [← MvPolynomial.coeff_coe, coe_homogeneousComponentPolynomial,
        MvPowerSeries.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
        MvPolynomial.coeff_coe]
    exact hinj (hc.trans (congrArg (algebraMap (MvPolynomial (Fin n) F) _) hR))
  rw [truncTotal_eq_sum_homogeneousComponentPolynomial]
  ext s
  rw [_root_.MvPolynomial.coeff_sum, coeff_truncateTotalDegree]
  have hcongr : ∑ k ∈ range (d + 1), (homogeneousComponentPolynomial k φ).coeff s =
      ∑ k ∈ range (d + 1), (MvPolynomial.homogeneousComponent k R_poly).coeff s :=
    sum_congr rfl fun k hk => congrArg (fun p => p.coeff s) (hhom_eq k (mem_range.mp hk))
  rw [hcongr]
  simp_rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hs
  · rw [Finset.sum_eq_single s.degree]
    · simp
    · intro k _ hks
      exact ite_eq_right hks.symm
    · intro hnot
      exact False.elim (hnot (mem_range_succ_iff.mpr hs))
  · refine Finset.sum_eq_zero fun k hk => ite_eq_right ?_
    intro heq
    exact hs (heq ▸ mem_range_succ_iff.mp hk)

/-- Multivariate implicit power-series root truncation formula (arbitrary field):
if `P ∈ F[x_1, …, x_n, y]` and `φ ∈ F⟦x_1, …, x_n⟧` satisfy `φ(0) = 0`, `P(x, φ(x)) = 0`, and
`(∂_y P)(0, 0) = α ≠ 0`, then for any `N ≥ 2 * d`, `truncTotal (d + 1) φ` equals the degree-`≤ d`
truncation of `∑_{m=1}^{N} α^{-(m+1)} [y^{m-1}] (∂_y P · (α y - P) ^ m)`. -/
theorem truncTotal_implicit_root_eq_sum {F : Type*} [Field F] {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) F} {φ : MvPowerSeries (Fin n) F} {α : F}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hroot : MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) P = 0)
    (hα_eq : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) P) = α)
    (hα : α ≠ 0) {d N : ℕ} (hN : 2 * d ≤ N) :
    MvPowerSeries.truncTotal (d + 1) φ =
      truncateTotalDegree d (∑ m ∈ Icc 1 N,
        MvPolynomial.C ((α ^ (m + 1))⁻¹) *
          (lastVariableEquiv F n
            (MvPolynomial.pderiv (Fin.last n) P *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) - P) ^ m)).coeff (m - 1)) := by
  let K := FractionRing (MvPolynomial (Fin n) F)
  have hφK0 : PowerSeries.constantCoeff (scaleHomog F n φ) = 0 := by
    rw [constantCoeff_scaleHomog, hφ0, map_zero]
  have hrootK : (scaleBivar F n (P : MvPowerSeries (Fin (n + 1)) F)).subst
      ![PowerSeries.X, scaleHomog F n φ] = 0 := by
    rw [subst_scaleBivar_coe P hφ0, hroot, map_zero]
  have hcc_coe (q : MvPolynomial (Fin (n + 1)) F) :
      MvPowerSeries.constantCoeff (q : MvPowerSeries (Fin (n + 1)) F) =
        MvPolynomial.constantCoeff q := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      MvPolynomial.constantCoeff_eq]
  have hαK_eq : MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv 1 (scaleBivar F n (P : MvPowerSeries (Fin (n + 1)) F))) =
      algebraMap F K α := by
    rw [scaleBivar_pderiv_last, constantCoeff_scaleBivar, hcc_coe, hα_eq]
  have hαK_ne : (algebraMap F K α) ≠ 0 := by
    simpa using (algebraMap F K).injective.ne hα
  have htr := trunc_implicit_root_eq_sum hφK0 hrootK hαK_eq hαK_ne (d := d) (N := N) hN
  refine truncTotal_eq_truncateTotalDegree_of_trunc_scaleHomog (htr.trans ?_)
  congr 1
  conv_rhs => rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_mul, MvPolynomial.coe_C,
    map_mul, coeff_lastVariableEquiv_eq_mvCoeffLast, ← bivarCoeffY_scaleBivar, scaleHomog_C,
    map_inv₀, map_pow, PowerSeries.smul_eq_C_mul]
  congr 2
  rw [MvPolynomial.coe_mul, map_mul, ← scaleBivar_pderiv_last]
  congr 1
  rw [MvPolynomial.coe_pow, map_pow]
  congr 1
  conv_rhs =>
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul, map_sub, map_mul,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
      scaleBivar_C, scaleBivar_X_last]
  rfl

/-- Positive-characteristic multivariate implicit root truncation formula:
over a field `F` of characteristic `p > 0`, if `P(x, y) = (y - φ(x)) ^ (p ^ ℓ * e) * Q(x, y)` in
`MvPowerSeries (Fin (n + 1)) F` with `Nat.Coprime p e`, `φ(0) = 0`, and `Q(0, 0) = α ≠ 0`,
then for any `N ≥ 2 * e * (d + p ^ ℓ)`, `truncTotal (d + 1) (φ ^ (p ^ ℓ))` equals the degree-`≤ d`
truncation of the finite Hasse sum up to `m = N`. -/
theorem truncTotal_implicit_root_charP_eq_sum {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {n : ℕ} {P : MvPolynomial (Fin (n + 1)) F}
    {Q : MvPowerSeries (Fin (n + 1)) F} {φ : MvPowerSeries (Fin n) F} {ℓ e : ℕ} {α : F}
    (hpe : Nat.Coprime p e)
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : (P : MvPowerSeries (Fin (n + 1)) F) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc φ) ^ (p ^ ℓ * e) * Q)
    {d N : ℕ} (hN : 2 * e * (d + p ^ ℓ) ≤ N) :
    MvPowerSeries.truncTotal (d + 1) (φ ^ (p ^ ℓ)) =
      truncateTotalDegree d (∑ m ∈ range (N + 1),
        let z : ℤ := (p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C ((e : F)⁻¹ * (α ^ (m + 1))⁻¹) *
          (lastVariableEquiv F n
            (polyHasseDerivLast (p ^ ℓ) P *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (p ^ ℓ * e) - P) ^ m)).coeff
                z.toNat) := by
  let K := FractionRing (MvPolynomial (Fin n) F)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hφK0 : PowerSeries.constantCoeff (scaleHomog F n φ) = 0 := by
    rw [constantCoeff_scaleHomog, hφ0, map_zero]
  have hQK0 : MvPowerSeries.constantCoeff (scaleBivar F n Q) = algebraMap F K α := by
    rw [constantCoeff_scaleBivar, hQ0]
  have hαK_ne : (algebraMap F K α) ≠ 0 := by
    simpa using (algebraMap F K).injective.ne hα
  have hfacK : scaleBivar F n (P : MvPowerSeries (Fin (n + 1)) F) =
      (MvPowerSeries.X 1 - (scaleHomog F n φ).toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) *
        scaleBivar F n Q := by
    have := congrArg (scaleBivar F n) hfac
    simpa [map_mul, map_pow, map_sub, scaleBivar_X_last, scaleBivar_rename_castSucc] using this
  have htr := trunc_implicit_root_charP_eq_sum hp hpe hφK0 hQK0 hαK_ne hfacK (d := d) (N := N) hN
  rw [← map_pow] at htr
  refine truncTotal_eq_truncateTotalDegree_of_trunc_scaleHomog (htr.trans ?_)
  congr 1
  conv_rhs => rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  set z : ℤ := (p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
  rcases lt_or_ge z 0 with hz | hz
  · rw [bivarCoeffYInt_of_lt_zero hz, smul_zero, ite_eq_left hz, MvPolynomial.coe_zero, map_zero]
  · rw [ite_eq_right (not_lt.mpr hz), ← Int.toNat_of_nonneg hz, bivarCoeffYInt_natCast]
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, map_mul,
      coeff_lastVariableEquiv_eq_mvCoeffLast, ← bivarCoeffY_scaleBivar, scaleHomog_C,
      map_mul, map_inv₀, map_natCast, map_inv₀, map_pow, PowerSeries.smul_eq_C_mul]
    congr 2
    rw [MvPolynomial.coe_mul, map_mul, scaleBivar_polyHasseDerivLast]
    congr 1
    rw [MvPolynomial.coe_pow, map_pow]
    congr 1
    conv_rhs =>
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul, map_pow,
        map_sub, map_mul, map_pow,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
        scaleBivar_C, scaleBivar_X_last]
    rfl

end MultivariateImplicitRoots

section SanityChecks

private example {F : Type*} [Field F] :
    MvPowerSeries.truncTotal 3 (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) F) =
      MvPolynomial.truncateTotalDegree 2 (∑ m ∈ Finset.Icc 1 4,
        MvPolynomial.C (((1 : F) ^ (m + 1))⁻¹) *
          (MvPolynomial.lastVariableEquiv F 1
            (MvPolynomial.pderiv (Fin.last 1)
              (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F) *
              (MvPolynomial.C (1 : F) * MvPolynomial.X (Fin.last 1) -
                (MvPolynomial.X 1 - MvPolynomial.X 0)) ^ m)).coeff (m - 1)) := by
  have hx1 : (1 : Fin 2) = Fin.last 1 := rfl
  have hx0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have hroot :
      MvPolynomial.aeval (Fin.lastCases (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) F)
        MvPowerSeries.X) (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F) = 0 := by
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hx1, hx0, Fin.lastCases_last,
      Fin.lastCases_castSucc, sub_self]
  have hα : MvPolynomial.constantCoeff
      (MvPolynomial.pderiv (Fin.last 1)
        (MvPolynomial.X 1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) F)) = 1 := by
    simp [Fin.last]
  exact truncTotal_implicit_root_eq_sum (P := MvPolynomial.X 1 - MvPolynomial.X 0)
    (φ := MvPowerSeries.X 0) (α := 1) (MvPowerSeries.constantCoeff_X 0) hroot hα one_ne_zero
    (d := 2) (N := 4) le_rfl

end SanityChecks

end Cslib.RingTheory.PowerSeries
