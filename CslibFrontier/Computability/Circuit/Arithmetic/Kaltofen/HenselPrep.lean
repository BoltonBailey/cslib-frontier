/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic

import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.RingTheory.MvPolynomial.Line
import CslibFrontier.Foundations.RingTheory.Polynomial.FractionRingCoprime
import CslibFrontier.Tactic.TotalDegree
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring

/-!
# Affine Monicization, Coprime Specialization, and Homogenization for Hensel Lifting

This module prepares a multivariate polynomial factorization $f = g^e h$ in $F[X_0, \dots, X_m]$
over an infinite field $F$ (with $\mathrm{IsRelPrime}\ g\ h$ and $g \ne 0$) for
single-factor bivariate Hensel lifting:

1. A linear shear $X_{i+1} \mapsto X_{i+1} + \alpha_i X_0$ monicizes $g$ in $Y = X_0$ to degree
   $d = \deg g$.
2. Gauss's lemma over the UFD $F[X_1, \dots, X_m]$ and nonvanishing of the Sylvester resultant
   produce a translation point $\beta \in F^m$ where the specialized univariate factors
   $g_0(Y), h_0(Y) \in F[Y]$ remain coprime.
3. Homogenizing $X_i \mapsto \beta_i + t X_i$ yields bivariate polynomials $G, H \in (R[t])[Y]$
   with $G$ monic of $Y$-degree $d$, $t$-degree at most $d$, Bézout inverse $u_0 \in F[Y]$ modulo
   $(t, G)$, and explicit affine recovery of $g$ from $G|_{t=1}$.

## Main definitions

* `Cslib.Circuits.Arithmetic.affineShiftFwd`, `Cslib.Circuits.Arithmetic.affineShiftInv`: mutually
  inverse affine changes of variables $(Y, X_i) \leftrightarrow (Y, \beta_i + \alpha_i Y + X_i)$.
* `Cslib.Circuits.Arithmetic.bivarHomLift`: the $F$-algebra homomorphism
  $F[X_0, \dots, X_m] \to (F[X_1, \dots, X_m][t])[Y]$ sending $X_0 \mapsto Y$ and
  $X_{i+1} \mapsto \beta_i + \alpha_i Y + t X_i$.

## Main results

* `Cslib.Circuits.Arithmetic.exists_eval_isCoprime_of_isRelPrime`: Sylvester resultant coprime
  specialization over an infinite field.
* `Cslib.Circuits.Arithmetic.exists_bivar_hensel_prep`: existence of $(\alpha, \beta, c, G, H, u_0)$
  satisfying all monicity, degree, factorization, coprimality, and affine-recovery properties.

## References

* [E. Kaltofen, *Single-Factor Hensel Lifting and Its Application to the Straight-Line Complexity
  of Certain Polynomials*][Kaltofen1987]
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open scoped BigOperators
open Cslib.ForMathlib.Polynomial (isCoprime_map_fractionRing_of_isRelPrime)
open Cslib.ForMathlib.MvPolynomial (line coeff_line)

/-! ### Affine variable changes and bivariate homogenization map -/

/-- Forward affine change of variables on `Fin (m + 1)`:
`X 0 ↦ X 0` and `X i.succ ↦ C (β i) + C (α i) * X 0 + X i.succ`. -/
noncomputable def affineShiftFwd {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
  Fin.cases (MvPolynomial.X 0) fun i ↦
    MvPolynomial.C (β i) + MvPolynomial.C (α i) * MvPolynomial.X 0 + MvPolynomial.X i.succ

/-- `affineShiftFwd α β 0 = X 0`. -/
@[simp]
theorem affineShiftFwd_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) :
    affineShiftFwd α β 0 = MvPolynomial.X 0 := by
  simp [affineShiftFwd]

/-- `affineShiftFwd α β i.succ = C (β i) + C (α i) * X 0 + X i.succ`. -/
@[simp]
theorem affineShiftFwd_succ {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) (i : Fin m) :
    affineShiftFwd α β i.succ =
      MvPolynomial.C (β i) + MvPolynomial.C (α i) * MvPolynomial.X 0 + MvPolynomial.X i.succ := by
  simp [affineShiftFwd]

/-- Inverse affine change of variables on `Fin (m + 1)`:
`X 0 ↦ X 0` and `X i.succ ↦ X i.succ - C (α i) * X 0 - C (β i)`. -/
noncomputable def affineShiftInv {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
  Fin.cases (MvPolynomial.X 0) fun i ↦
    MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0 - MvPolynomial.C (β i)

/-- `affineShiftInv α β 0 = X 0`. -/
@[simp]
theorem affineShiftInv_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) :
    affineShiftInv α β 0 = MvPolynomial.X 0 := by
  simp [affineShiftInv]

/-- `affineShiftInv α β i.succ = X i.succ - C (α i) * X 0 - C (β i)`. -/
@[simp]
theorem affineShiftInv_succ {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) (i : Fin m) :
    affineShiftInv α β i.succ =
      MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0 - MvPolynomial.C (β i) := by
  simp [affineShiftInv]

/-- `aeval (affineShiftInv α β)` is a left inverse to `aeval (affineShiftFwd α β)`. -/
theorem aeval_affineShiftInv_fwd {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    MvPolynomial.aeval (affineShiftInv α β) (MvPolynomial.aeval (affineShiftFwd α β) p) = p := by
  have hcomp :
      (MvPolynomial.aeval (affineShiftInv α β)).comp (MvPolynomial.aeval (affineShiftFwd α β)) =
        AlgHom.id F (MvPolynomial (Fin (m + 1)) F) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [affineShiftFwd, affineShiftInv]
    · intro j
      simp [affineShiftFwd, affineShiftInv]
      ring
  exact AlgHom.congr_fun hcomp p

/-- Bivariate homogenization homomorphism
`F[X₀, …, Xₘ] →ₐ[F] (F[X₁, …, Xₘ][t])[Y]` sending
`X 0 ↦ Y` and `X i.succ ↦ β i + α i * Y + t * X i`. -/
noncomputable def bivarHomLift {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) :
    MvPolynomial (Fin (m + 1)) F →ₐ[F] Polynomial (Polynomial (MvPolynomial (Fin m) F)) :=
  MvPolynomial.aeval (Fin.cases Polynomial.X fun i ↦
    Polynomial.C (Polynomial.C (MvPolynomial.C (β i)) + Polynomial.monomial 1 (MvPolynomial.X i)) +
      Polynomial.C (Polynomial.C (MvPolynomial.C (α i))) * Polynomial.X)

@[simp]
theorem bivarHomLift_X_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) :
    bivarHomLift α β (MvPolynomial.X 0) = Polynomial.X := by
  simp [bivarHomLift]

@[simp]
theorem bivarHomLift_X_succ {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F) (i : Fin m) :
    bivarHomLift α β (MvPolynomial.X i.succ) =
      Polynomial.C (Polynomial.C (MvPolynomial.C (β i)) +
        Polynomial.monomial 1 (MvPolynomial.X i)) +
        Polynomial.C (Polynomial.C (MvPolynomial.C (α i))) * Polynomial.X := by
  simp [bivarHomLift]

/-- Evaluating `bivarHomLift α β p` at `t = 1` and `Y = X 0` recovers
`MvPolynomial.aeval (affineShiftFwd α β) p`. -/
theorem eval₂_one_bivarHomLift {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F)
    (p : MvPolynomial (Fin (m + 1)) F) :
    Polynomial.eval₂RingHom
      ((MvPolynomial.rename Fin.succ).toRingHom.comp (Polynomial.evalRingHom 1))
      (MvPolynomial.X 0) (bivarHomLift α β p) = MvPolynomial.aeval (affineShiftFwd α β) p := by
  let ev1Y : Polynomial (Polynomial (MvPolynomial (Fin m) F)) →+* MvPolynomial (Fin (m + 1)) F :=
    Polynomial.eval₂RingHom
      ((MvPolynomial.rename Fin.succ).toRingHom.comp (Polynomial.evalRingHom 1))
      (MvPolynomial.X 0)
  exact RingHom.congr_fun (show ev1Y.comp (bivarHomLift α β).toRingHom =
      (MvPolynomial.aeval (affineShiftFwd α β)).toRingHom from
    MvPolynomial.ringHom_ext (fun _ ↦ by simp [ev1Y, bivarHomLift])
      (Fin.cases (by simp [ev1Y, bivarHomLift, affineShiftFwd])
        fun j ↦ by
          simp [ev1Y, bivarHomLift, affineShiftFwd, add_assoc, add_comm, add_left_comm])) p

/-- Expanding `eval₂` at `t = 1` and `Y = X 0` as a finite double sum for a bivariate polynomial
of `Y`-degree and `t`-degree at most `d`. -/
theorem eval₂_one_eq_double_sum {F : Type*} [CommRing F] {m d : ℕ}
    {G : Polynomial (Polynomial (MvPolynomial (Fin m) F))}
    (hY : ∀ j > d, G.coeff j = 0) (ht : ∀ j i, d < i → (G.coeff j).coeff i = 0) :
    Polynomial.eval₂RingHom
      ((MvPolynomial.rename Fin.succ).toRingHom.comp (Polynomial.evalRingHom 1))
      (MvPolynomial.X 0) G =
      ∑ j ∈ Finset.range (d + 1),
        (∑ i ∈ Finset.range (d + 1), MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)) *
          (MvPolynomial.X 0) ^ j := by
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hY))]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * MvPolynomial.X 0 ^ j) ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (ht j))),
    one_pow, mul_one, map_sum]

/-! ### Private shear helpers, Gauss's lemma, and resultant coprime specialization -/

private lemma exists_shear_top_ne_zero {F : Type*} [Field F] [Infinite F] {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) F} (hp : p ≠ 0) :
    ∃ α : Fin m → F,
      MvPolynomial.eval (Fin.cons 1 α)
        (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0 := by
  obtain ⟨v, hv⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero
    (mul_ne_zero (MvPolynomial.X_ne_zero 0)
      (Cslib.ForMathlib.MvPolynomial.homogeneousComponent_totalDegree_ne_zero hp))
  rw [map_mul, MvPolynomial.eval_X] at hv
  refine ⟨fun i ↦ (v 0)⁻¹ * v i.succ, ?_⟩
  rw [show Fin.cons (1 : F) (fun i ↦ (v 0)⁻¹ * v i.succ) = (v 0)⁻¹ • v from
      funext (Fin.cases (by simp [inv_mul_cancel₀ (left_ne_zero_of_mul hv)]) fun _ ↦ rfl),
    (MvPolynomial.homogeneousComponent_isHomogeneous p.totalDegree p).eval_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (left_ne_zero_of_mul hv)))
    (right_ne_zero_of_mul hv)

/-- Sylvester resultant coprime specialization over an infinite field: given relatively prime
polynomials `G₁, H₁ ∈ F[X₁, …, Xₘ][Y]`, there exists a specialization point `β : Fin m → F`
preserving both `Y`-degrees such that `G₁(β, Y)` and `H₁(β, Y)` are coprime in `F[Y]`. -/
theorem exists_eval_isCoprime_of_isRelPrime {F : Type*} [Field F] [Infinite F] {m : ℕ}
    {G₁ H₁ : Polynomial (MvPolynomial (Fin m) F)} (hrel : IsRelPrime G₁ H₁) :
    ∃ β : Fin m → F,
      (G₁.map (MvPolynomial.eval β)).natDegree = G₁.natDegree ∧
      (H₁.map (MvPolynomial.eval β)).natDegree = H₁.natDegree ∧
      IsCoprime (G₁.map (MvPolynomial.eval β)) (H₁.map (MvPolynomial.eval β)) := by
  by_cases hG0 : G₁ = 0
  · subst hG0
    have hu : IsUnit H₁ := hrel (dvd_zero _) dvd_rfl
    have hu0 : IsUnit (H₁.map (MvPolynomial.eval (0 : Fin m → F))) :=
      hu.map (Polynomial.mapRingHom _)
    exact ⟨0, by simp, by rw [Polynomial.natDegree_eq_zero_of_isUnit hu0,
        Polynomial.natDegree_eq_zero_of_isUnit hu], by simpa using isCoprime_zero_left.mpr hu0⟩
  by_cases hH0 : H₁ = 0
  · subst hH0
    have hu : IsUnit G₁ := hrel dvd_rfl (dvd_zero _)
    have hu0 : IsUnit (G₁.map (MvPolynomial.eval (0 : Fin m → F))) :=
      hu.map (Polynomial.mapRingHom _)
    exact ⟨0, by rw [Polynomial.natDegree_eq_zero_of_isUnit hu0,
        Polynomial.natDegree_eq_zero_of_isUnit hu], by simp,
      by simpa using isCoprime_zero_right.mpr hu0⟩
  let R := MvPolynomial (Fin m) F
  let ι := algebraMap R (FractionRing R)
  have hres_map {S : Type _} [CommRing S] (φ : R →+* S)
      (hGφ : (G₁.map φ).natDegree = G₁.natDegree) (hHφ : (H₁.map φ).natDegree = H₁.natDegree) :
      Polynomial.resultant (G₁.map φ) (H₁.map φ) = φ (Polynomial.resultant G₁ H₁) := by
    rw [hGφ, hHφ, Polynomial.resultant_map_map]
  have hres_ne : Polynomial.resultant G₁ H₁ ≠ 0 := fun hzero ↦
    (Polynomial.resultant_eq_zero_iff.mp (by
      rw [hres_map ι
        (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)) G₁)
        (Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)) H₁),
        hzero, map_zero])).2 (isCoprime_map_fractionRing_of_isRelPrime hrel)
  obtain ⟨β, hβ⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero
    (mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hG0)
      (Polynomial.leadingCoeff_ne_zero.mpr hH0)) hres_ne)
  rw [map_mul, map_mul] at hβ
  have hβG : MvPolynomial.eval β G₁.leadingCoeff ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hβ).1).1
  have hβH : MvPolynomial.eval β H₁.leadingCoeff ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hβ).1).2
  have hβ_res : MvPolynomial.eval β (Polynomial.resultant G₁ H₁) ≠ 0 := (mul_ne_zero_iff.mp hβ).2
  have hmap_deg (P : Polynomial R) (hP : MvPolynomial.eval β P.leadingCoeff ≠ 0) :
      (P.map (MvPolynomial.eval β)).natDegree = P.natDegree :=
    le_antisymm Polynomial.natDegree_map_le
      (Polynomial.le_natDegree_of_ne_zero (by rwa [Polynomial.coeff_map]))
  have hGβ_deg := hmap_deg G₁ hβG
  have hHβ_deg := hmap_deg H₁ hβH
  refine ⟨β, hGβ_deg, hHβ_deg, ?_⟩
  by_contra hnot
  exact hβ_res ((hres_map (MvPolynomial.eval β) hGβ_deg hHβ_deg).symm.trans
    (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl fun h0 ↦ hβG (by
      have hlc := congrArg (fun p : Polynomial F ↦ p.coeff G₁.natDegree) h0
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff, Polynomial.coeff_zero] at hlc
      exact hlc), hnot⟩))

private noncomputable def shearRingEquiv {F : Type*} [CommRing F] {m : ℕ}
    (α : Fin m → F) : MvPolynomial (Fin (m + 1)) F ≃+* MvPolynomial (Fin (m + 1)) F :=
  let sh : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
    Fin.cases (MvPolynomial.X 0) fun i ↦
      MvPolynomial.X i.succ + MvPolynomial.C (α i) * MvPolynomial.X 0
  let shInv : Fin (m + 1) → MvPolynomial (Fin (m + 1)) F :=
    Fin.cases (MvPolynomial.X 0) fun i ↦
      MvPolynomial.X i.succ - MvPolynomial.C (α i) * MvPolynomial.X 0
  have hlr : (MvPolynomial.aeval (R := F) shInv).toRingHom.comp
      (MvPolynomial.aeval (R := F) sh).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp)
      (Fin.cases (by simp [sh, shInv]) fun _ ↦ by simp [sh, shInv])
  have hrl : (MvPolynomial.aeval (R := F) sh).toRingHom.comp
      (MvPolynomial.aeval (R := F) shInv).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp)
      (Fin.cases (by simp [sh, shInv]) fun _ ↦ by simp [sh, shInv])
  { toFun := MvPolynomial.aeval sh
    invFun := MvPolynomial.aeval shInv
    left_inv := RingHom.congr_fun hlr
    right_inv := RingHom.congr_fun hrl
    map_mul' := map_mul _
    map_add' := map_add _ }

private lemma totalDegree_shearRingEquiv_le {F : Type*} [CommRing F] {m : ℕ}
    (α : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    (shearRingEquiv α p).totalDegree ≤ p.totalDegree :=
  Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le
    (Fin.cases (by simp only [Fin.cases_zero]; total_degree) fun _ ↦ by
      simp only [Fin.cases_succ]; total_degree) p

private noncomputable def homShiftR {F : Type*} [CommRing F] {m : ℕ} (β : Fin m → F) :
    MvPolynomial (Fin m) F →+* Polynomial (MvPolynomial (Fin m) F) :=
  (MvPolynomial.aeval (fun i : Fin m ↦
    Polynomial.C (MvPolynomial.C (β i)) + Polynomial.monomial 1 (MvPolynomial.X i))).toRingHom

private lemma bivarHomLift_eq_map_finSuccEquiv {F : Type*} [CommRing F] {m : ℕ}
    (α β : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    bivarHomLift α β p =
      (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).map (homShiftR β) := by
  have hfinC (a : F) : MvPolynomial.finSuccEquiv F m (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by simp [MvPolynomial.finSuccEquiv_apply]
  have hhomC (a : F) : homShiftR β (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) :=
    (MvPolynomial.aeval_C _ a).trans rfl
  exact RingHom.congr_fun (show (bivarHomLift α β).toRingHom =
      (Polynomial.mapRingHom (homShiftR β)).comp
        ((MvPolynomial.finSuccEquiv F m).toRingHom.comp (shearRingEquiv α).toRingHom) from
    MvPolynomial.ringHom_ext
      (fun a ↦ by simp [bivarHomLift, shearRingEquiv, hfinC, hhomC])
      (Fin.cases (by simp [bivarHomLift, shearRingEquiv, MvPolynomial.finSuccEquiv_X_zero])
        fun j ↦ by
          simp [bivarHomLift, shearRingEquiv, MvPolynomial.finSuccEquiv_X_succ,
            MvPolynomial.finSuccEquiv_X_zero, hfinC, homShiftR, MvPolynomial.aeval_X,
            MvPolynomial.algebraMap_eq])) p

private lemma eval_zero_comp_homShiftR {F : Type*} [CommRing F] {m : ℕ} (β : Fin m → F) :
    (Polynomial.evalRingHom 0).comp (homShiftR β) =
      (MvPolynomial.C : F →+* MvPolynomial (Fin m) F).comp (MvPolynomial.eval β) :=
  MvPolynomial.ringHom_ext
    (fun a ↦ by simp [homShiftR])
    (fun j ↦ by simp [homShiftR])

private lemma coeff_zero_map_homShiftR_eq_C {F : Type*} [CommRing F] {m : ℕ} (β : Fin m → F)
    (P₁ : Polynomial (MvPolynomial (Fin m) F)) (j : ℕ) :
    ((P₁.map (homShiftR β)).coeff j).coeff 0 =
      MvPolynomial.C (MvPolynomial.eval (0 : Fin m → F)
        (((P₁.map (homShiftR β)).coeff j).coeff 0)) := by
  rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero,
    show Polynomial.eval 0 (homShiftR β (P₁.coeff j)) =
        MvPolynomial.C (MvPolynomial.eval β (P₁.coeff j))
      from RingHom.congr_fun (eval_zero_comp_homShiftR β) (P₁.coeff j), MvPolynomial.eval_C]

private lemma coeff_homShiftR_eq_zero_of_lt {F : Type*} [CommRing F] {m : ℕ} (β : Fin m → F)
    (p : MvPolynomial (Fin m) F) {i : ℕ} (hi : p.totalDegree < i) :
    (homShiftR β p).coeff i = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hi)
  have h1 : (homShiftR β p).natDegree ≤ p.totalDegree * 1 :=
    MvPolynomial.natDegree_aeval_le_mul (fun j ↦
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_monomial_le _))) p
  simpa using h1

private lemma coeff_top_shear {F : Type*} [Field F] {m : ℕ}
    (α : Fin m → F) (p : MvPolynomial (Fin (m + 1)) F) :
    (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff p.totalDegree =
      MvPolynomial.C (MvPolynomial.eval (Fin.cons 1 α)
        (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  have hQ_const :
      ((MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff p.totalDegree).totalDegree =
        0 := by
    by_cases h0 : (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff p.totalDegree = 0
    · simp [h0]
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le
        (shearRingEquiv α p) p.totalDegree h0
      have := totalDegree_shearRingEquiv_le α p
      omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQ_const]
  congr 1
  have hcomp :
      (Polynomial.mapRingHom (MvPolynomial.eval (0 : Fin m → F))).comp
        ((MvPolynomial.finSuccEquiv F m).toRingHom.comp (shearRingEquiv α).toRingHom) =
      (line (Fin.cons (1 : F) α)).toRingHom :=
    MvPolynomial.ringHom_ext
      (fun _ ↦ by simp [shearRingEquiv, MvPolynomial.finSuccEquiv_apply, Polynomial.map_C])
      (Fin.cases (by simp [shearRingEquiv, MvPolynomial.finSuccEquiv_X_zero]) fun _ ↦ by
        simp [shearRingEquiv, MvPolynomial.finSuccEquiv_apply, Polynomial.map_C])
  simpa [Polynomial.coeff_map, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
    coeff_line] using
    congrArg (fun q : Polynomial F ↦ q.coeff p.totalDegree) (RingHom.congr_fun hcomp p)

/-! ### Main preparation theorem for single-factor bivariate Hensel lifting -/

/-- For any `p`, `(bivarHomLift α β p).coeff j = 0` for `j > p.totalDegree` and
`((bivarHomLift α β p).coeff j).coeff i = 0` for `i > p.totalDegree`. -/
theorem coeff_bivarHomLift_eq_zero {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → F)
    (p : MvPolynomial (Fin (m + 1)) F) :
    (∀ j > p.totalDegree, (bivarHomLift α β p).coeff j = 0) ∧
    (∀ j i, p.totalDegree < i → ((bivarHomLift α β p).coeff j).coeff i = 0) := by
  have hdeg := totalDegree_shearRingEquiv_le α p
  refine ⟨fun j hj ↦ ?_, fun j i hi ↦ ?_⟩
  · rw [bivarHomLift_eq_map_finSuccEquiv, Polynomial.coeff_map]
    have h0 : (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff j = 0 := by
      by_contra hnz
      have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (shearRingEquiv α p) j hnz
      omega
    rw [h0, map_zero]
  · rw [bivarHomLift_eq_map_finSuccEquiv, Polynomial.coeff_map]
    by_cases h0 : (MvPolynomial.finSuccEquiv F m (shearRingEquiv α p)).coeff j = 0
    · simp [h0]
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (shearRingEquiv α p) j h0
      exact coeff_homShiftR_eq_zero_of_lt β _ (by omega)

/-- **Bivariate Hensel-lifting preparation**: over an infinite field `F`, given
`f = g ^ e * h` in `MvPolynomial (Fin (m + 1)) F` with `g ≠ 0` and
`IsRelPrime g h`, there exist affine parameters `α β : Fin m → F`, a nonzero scalar `c : F`,
bivariate lifts `G H : Polynomial (Polynomial (MvPolynomial (Fin m) F))`, and a univariate
Bézout inverse `u₀ : Polynomial F` such that:
1. `bivarHomLift α β f = G ^ e * H`;
2. `G` is monic of `Y`-degree `d = g.totalDegree` (`G.coeff d = 1` and `∀ j > d, G.coeff j = 0`);
3. every `Y`-coefficient of `G` has `t`-degree `≤ d`;
4. `u₀` has degree `< d` and satisfies `u₀ * H|_{t=0} ≡ 1 (mod G|_{t=0})` in `F[Y]`;
5. `aeval (affineShiftFwd α β) g` is recovered from `G` by summing `t`-coefficients `0..d` and
   evaluating in `Y = X 0`. -/
theorem exists_bivar_hensel_prep {F : Type*} [Field F] [Infinite F] {m : ℕ}
    {f g h : MvPolynomial (Fin (m + 1)) F} {e : ℕ}
    (hg0 : g ≠ 0) (hrel : IsRelPrime g h) (hfe : f = g ^ e * h) :
    let d := g.totalDegree
    ∃ (α β : Fin m → F) (c : F)
      (G H : Polynomial (Polynomial (MvPolynomial (Fin m) F)))
      (u₀ : Polynomial F),
      c ≠ 0 ∧
      bivarHomLift α β f = G ^ e * H ∧
      (∀ j > d, G.coeff j = 0) ∧
      G.coeff d = 1 ∧
      (∀ j i, d < i → (G.coeff j).coeff i = 0) ∧
      (∀ j, (G.coeff j).coeff 0 =
        MvPolynomial.C (MvPolynomial.eval (0 : Fin m → F) ((G.coeff j).coeff 0))) ∧
      (∀ j, (H.coeff j).coeff 0 =
        MvPolynomial.C (MvPolynomial.eval (0 : Fin m → F) ((H.coeff j).coeff 0))) ∧
      (∀ j ≥ d, u₀.coeff j = 0) ∧
      (∃ v₀ : Polynomial F,
        u₀ * H.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) +
        v₀ * G.map ((MvPolynomial.eval (0 : Fin m → F)).comp (Polynomial.evalRingHom 0)) = 1) ∧
      MvPolynomial.aeval (affineShiftFwd α β) g =
        MvPolynomial.C c * ∑ j ∈ Finset.range (d + 1),
          (∑ i ∈ Finset.range (d + 1), MvPolynomial.rename Fin.succ ((G.coeff j).coeff i)) *
            (MvPolynomial.X 0) ^ j := by
  classical
  intro d
  obtain ⟨α, hc_ne⟩ := exists_shear_top_ne_zero hg0
  set c := MvPolynomial.eval (Fin.cons 1 α) (MvPolynomial.homogeneousComponent d g)
  let G₁ := MvPolynomial.finSuccEquiv F m (MvPolynomial.C c⁻¹ * shearRingEquiv α g)
  let H₁ := MvPolynomial.finSuccEquiv F m (MvPolynomial.C (c ^ e) * shearRingEquiv α h)
  have hG₁_eq : G₁ = Polynomial.C (MvPolynomial.C c⁻¹) *
      MvPolynomial.finSuccEquiv F m (shearRingEquiv α g) := by
    simp [G₁, MvPolynomial.finSuccEquiv_apply]
  have hG₁_top : G₁.coeff d = 1 := by
    rw [hG₁_eq, Polynomial.coeff_C_mul, coeff_top_shear α g, ← map_mul, inv_mul_cancel₀ hc_ne,
      map_one]
  have hG₁_natDeg : G₁.natDegree = d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      have h0 : (MvPolynomial.finSuccEquiv F m (shearRingEquiv α g)).coeff j = 0 := by
        by_contra hnz
        have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (shearRingEquiv α g) j hnz
        have := totalDegree_shearRingEquiv_le α g
        omega
      rw [hG₁_eq, Polynomial.coeff_C_mul, h0, mul_zero])
      (Polynomial.le_natDegree_of_ne_zero (hG₁_top ▸ one_ne_zero))
  have hrel₁ : IsRelPrime G₁ H₁ := fun x hxG hxH ↦ by
    let efs := (MvPolynomial.finSuccEquiv F m).toRingEquiv
    have hdvd {a : F} {p : MvPolynomial (Fin (m + 1)) F} (ha : a ≠ 0)
        (hx : x ∣ efs (MvPolynomial.C a * shearRingEquiv α p)) :
        (shearRingEquiv α).symm (efs.symm x) ∣ p := by
      have h1 : efs.symm x ∣ shearRingEquiv α p :=
        ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C).dvd_mul_left.mp
          (by simpa [efs] using map_dvd efs.symm hx)
      simpa using map_dvd (shearRingEquiv α).symm h1
    simpa using ((hrel (hdvd (inv_ne_zero hc_ne) hxG)
      (hdvd (pow_ne_zero e hc_ne) hxH)).map (shearRingEquiv α)).map efs
  obtain ⟨β, hGβ_deg, _, vRaw, uRaw, huv⟩ := exists_eval_isCoprime_of_isRelPrime hrel₁
  let G := Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹)) * bivarHomLift α β g
  let H := Polynomial.C (Polynomial.C (MvPolynomial.C (c ^ e))) * bivarHomLift α β h
  have hG_map : G = G₁.map (homShiftR β) := by
    simp [G, G₁, MvPolynomial.finSuccEquiv_apply, bivarHomLift_eq_map_finSuccEquiv, homShiftR]
  have hH_map : H = H₁.map (homShiftR β) := by
    simp [H, H₁, MvPolynomial.finSuccEquiv_apply, bivarHomLift_eq_map_finSuccEquiv, homShiftR]
  let G₀ : Polynomial F := G₁.map (MvPolynomial.eval β)
  let H₀ : Polynomial F := H₁.map (MvPolynomial.eval β)
  have hG₀_monic : G₀.Monic :=
    (Polynomial.Monic.def.mpr (by rw [Polynomial.leadingCoeff, hG₁_natDeg, hG₁_top])).map _
  have hu₀_deg : ∀ j ≥ d, (uRaw %ₘ G₀).coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_degree_lt <|
      (Polynomial.degree_modByMonic_lt uRaw hG₀_monic).trans_le <| by
        rw [Polynomial.degree_eq_natDegree hG₀_monic.ne_zero, hGβ_deg, hG₁_natDeg]
        exact_mod_cast hj
  have hGY_deg : ∀ j > d, G.coeff j = 0 := fun j hj ↦ by
    simp [G, Polynomial.coeff_C_mul, (coeff_bivarHomLift_eq_zero α β g).1 j hj]
  have hGt_deg : ∀ j i, d < i → (G.coeff j).coeff i = 0 := fun j i hi ↦ by
    simp [G, Polynomial.coeff_C_mul, (coeff_bivarHomLift_eq_zero α β g).2 j i hi]
  refine ⟨α, β, c, G, H, uRaw %ₘ G₀, hc_ne, ?_, hGY_deg,
    by rw [hG_map, Polynomial.coeff_map, hG₁_top, map_one], hGt_deg,
    fun j ↦ hG_map ▸ coeff_zero_map_homShiftR_eq_C β G₁ j,
    fun j ↦ hH_map ▸ coeff_zero_map_homShiftR_eq_C β H₁ j, hu₀_deg,
    ⟨vRaw + (uRaw /ₘ G₀) * H₀, ?_⟩, ?_⟩
  · rw [hfe, map_mul, map_pow]
    have hinv : (Polynomial.C (Polynomial.C (MvPolynomial.C c⁻¹)) :
        Polynomial (Polynomial (MvPolynomial (Fin m) F))) ^ e *
        Polynomial.C (Polynomial.C (MvPolynomial.C (c ^ e))) = 1 := by
      simp only [← map_pow, ← map_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero e hc_ne), map_one]
    calc bivarHomLift α β g ^ e * bivarHomLift α β h
        = 1 * (bivarHomLift α β g ^ e * bivarHomLift α β h) := (one_mul _).symm
      _ = G ^ e * H := by rw [← hinv]; dsimp only [G, H]; ring
  · rw [hG_map, hH_map, Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc,
      eval_zero_comp_homShiftR, ← RingHom.comp_assoc,
      show (MvPolynomial.eval (0 : Fin m → F)).comp MvPolynomial.C = RingHom.id F from
        RingHom.ext MvPolynomial.eval_C, RingHom.id_comp]
    calc (uRaw %ₘ G₀) * H₀ + (vRaw + (uRaw /ₘ G₀) * H₀) * G₀
        = (uRaw %ₘ G₀ + G₀ * (uRaw /ₘ G₀)) * H₀ + vRaw * G₀ := by ring
      _ = 1 := by rw [Polynomial.modByMonic_add_div uRaw G₀, add_comm]; exact huv
  · rw [← eval₂_one_bivarHomLift α β g, ← eval₂_one_eq_double_sum hGY_deg hGt_deg]
    simp [G, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne]

/-- Non-degenerate concrete check for `exists_bivar_hensel_prep`:
`g = X₁^2 - X₀` (total degree `2`, not already monic in `X₀`), `h = X₁^2 - X₀ + 1` (non-constant,
relatively prime to `g`), and `f = g^2 * h` over `ℚ`. -/
private example :
    let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0
    let h : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 + 1
    ∃ (α β : Fin 1 → ℚ) (c : ℚ)
      (G H : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ))) (u₀ v₀ : Polynomial ℚ),
      c ≠ 0 ∧ bivarHomLift α β (g ^ 2 * h) = G ^ 2 * H ∧
      G.coeff 2 = 1 ∧ (∀ j > 2, G.coeff j = 0) ∧
      u₀ * H.map ((MvPolynomial.eval (0 : Fin 1 → ℚ)).comp (Polynomial.evalRingHom 0)) +
        v₀ * G.map ((MvPolynomial.eval (0 : Fin 1 → ℚ)).comp (Polynomial.evalRingHom 0)) = 1 := by
  intro g h
  have hg_deg : g.totalDegree = 2 := by
    refine le_antisymm (by dsimp only [g]; total_degree) ?_
    have hcoeff : g.coeff (Finsupp.single 1 2) = 1 := by
      simp [g, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_X,
        Finsupp.single_eq_single_iff]
    have hmem : Finsupp.single 1 2 ∈ g.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ one_ne_zero)
    simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem
  have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg_deg
  have hrel : IsRelPrime g h := IsCoprime.isRelPrime ⟨-1, 1, by dsimp only [g, h]; ring⟩
  obtain ⟨α, β, c, G, H, u₀, hc, hfac, hgt, htop, _, _, _, _, ⟨v₀, hbez⟩, _⟩ :=
    exists_bivar_hensel_prep (f := g ^ 2 * h) (e := 2) hg0 hrel rfl
  exact ⟨α, β, c, G, H, u₀, v₀, hc, hfac, hg_deg ▸ htop, hg_deg ▸ hgt, hbez⟩

/-- Boundary check for `exists_bivar_hensel_prep` at degree `0` (`g = C 2`, `h = 0`). -/
private example :
    ∃ (α β : Fin 1 → ℚ) (c : ℚ)
      (G H : Polynomial (Polynomial (MvPolynomial (Fin 1) ℚ))) (u₀ : Polynomial ℚ),
      c ≠ 0 ∧ bivarHomLift α β (0 : MvPolynomial (Fin 2) ℚ) = G * H ∧
      G.coeff 0 = 1 ∧ (∀ j > 0, G.coeff j = 0) ∧ ∀ j, u₀.coeff j = 0 := by
  let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.C 2
  have hrel : IsRelPrime g 0 := IsCoprime.isRelPrime
    ⟨MvPolynomial.C (2 : ℚ)⁻¹, 0, by simp [g, ← map_mul]⟩
  obtain ⟨α, β, c, G, H, u₀, hc, hfac, hgt, htop, _, _, _, hu0, _, _⟩ :=
    exists_bivar_hensel_prep (f := 0) (g := g) (h := 0) (e := 1) (by simp [g]) hrel (by simp)
  have hd : g.totalDegree = 0 := MvPolynomial.totalDegree_C 2
  exact ⟨α, β, c, G, H, u₀, hc, by simpa using hfac, hd ▸ htop, hd ▸ hgt,
    fun j ↦ hu0 j (by omega)⟩

end Cslib.Circuits.Arithmetic
