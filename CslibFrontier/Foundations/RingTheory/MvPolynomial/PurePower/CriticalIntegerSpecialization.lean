/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate (Mathlib, critical equations in pure-power quotients)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.ParameterExclusion
public import CslibFrontier.Foundations.Data.MvPolynomial.CoeffNorm1
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.CriticalValueCoeffNorm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.CriticalValueParameterDegree
import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.SeparatedCriticalValues
import CslibFrontier.Foundations.RingTheory.Polynomial.ResultantSpecialization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Separability, parameter exclusion, and integer specialization of critical values

At parameter zero, tuples of roots of unity give distinct values of the separated potential,
proving separability over `ℂ` (`parametricValuePolynomial_at_zero_separable`). Consequently
the symbolic derivative resultant is nonzero
(`parametricValuePolynomial_resultant_derivative_ne_zero`), so an explicit power-of-two parameter
yields a separable real polynomial avoiding the value cutoff
(`parametricValuePolynomial_at_parameterExclusion`).

Specializing the symbolic critical-value polynomial gives the actual integer quotient
characteristic polynomial. Its coefficient norm at a power of two is bounded in terms of
the input coefficient-norm exponent and the exponent of that power. At the parameter chosen
from the symbolic norm bound, its real image is separable and avoids the value cutoff
(`valuePolynomial_at_integerParameterExclusion`).

Adapted from `InitialCriticalSeparable`, `ParametricCriticalSpecialization`,
`ParametricCriticalDiscriminant`, `LargeSpecializationBounds`, `BoundedCriticalFeasibility`,
and `IntegerCriticalSpecialization` in lean-canny at `970f28a5ecefc1327402ade16c068aa4b1b2c183`.
This uses the arbitrary-ring specialization identity for the actual quotient and the
coefficient-dependent parameter-degree estimate.
-/

public section

namespace MvPolynomial.CriticalSystem

open Cslib.ForMathlib.Polynomial (parameterExclusionExponent
  eval₂_ne_zero_at_parameterExclusion)
open Cslib.ForMathlib.Polynomial.Monic (separable_map_iff_resultant_derivative_ne_zero)

section InitialSeparability

open PurePower

/-- The symbolic critical-value characteristic polynomial specializes at zero to a
separable complex polynomial. -/
theorem parametricValuePolynomial_at_zero_separable {n ell : ℕ} (hell : 1 ≤ ell)
    (F : MvPolynomial (Fin n) ℤ) (hF : F.totalDegree ≤ ell) :
    ((parametricValuePolynomial hell F hF).map
      (Polynomial.eval₂RingHom (Int.castRingHom ℂ) 0)).Separable := by
  classical
  rw [parametricValuePolynomial_map_eval₂]
  let a (i : Fin n) : ℂ := separatedCenters ell i
  let G := F.map (Int.castRingHom ℂ)
  have hG : G.totalDegree ≤ ell := (totalDegree_map_le _ F).trans hF
  let r := criticalLower ell a 0 G
  let q := valuePolynomial hell a 0 G hG
  change q.Separable
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ell)
  have hζ : IsPrimitiveRoot ζ ell := Complex.isPrimitiveRoot_exp ell (by omega)
  let z (b : NormalIndex n ell) (i : Fin n) := ζ ^ (b i).val
  let x (b : NormalIndex n ell) (i : Fin n) := a i * z b i
  let v (b : NormalIndex n ell) := eval (x b) (potentialPolynomial ell a)
  have hz (b : NormalIndex n ell) (i : Fin n) : z b i ^ ell = 1 := by
    rw [show z b i = ζ ^ (b i).val from rfl, pow_right_comm, hζ.pow_eq_one, one_pow]
  have hv : Function.Injective v := by
    intro b c hbc
    have heq := eq_of_eval_potentialPolynomial_eq_of_pow_eq_one hell (hz b) (hz c) hbc
    exact funext fun i => Fin.ext (hζ.pow_inj (b i).isLt (c i).isLt (congrFun heq i))
  have hroot (b : NormalIndex n ell) : q.IsRoot (v b) := by
    simpa [q, valuePolynomial, v, deformedPolynomial, aeval_eq_eval] using
      isRoot_charpoly_multiplicationMatrix_of_aeval_eq hell r
        (criticalLower_degree ell hell a 0 G hG) (deformedPolynomial ell a 0 G) (x b) fun i => by
          simp [r, criticalLower, x, mul_pow, hz]
  have hq : q ≠ 0 := (valuePolynomial_monic hell a 0 G hG).ne_zero
  have hle : q.natDegree ≤ q.roots.toFinset.card := by
    simpa [q, valuePolynomial_natDegree, NormalIndex, Finset.card_image_of_injective _ hv] using
      Finset.card_le_card (s := Finset.univ.image v) fun _ hx => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr (hroot b))
  apply (Polynomial.nodup_roots_iff_of_splits hq (IsAlgClosed.splits q)).mp
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm (Multiset.toFinset_card_le q.roots) ((Polynomial.card_roots' q).trans hle))

end InitialSeparability

/-- The symbolic derivative resultant is nonzero because the specialization at zero is
separable over the complex numbers. -/
theorem parametricValuePolynomial_resultant_derivative_ne_zero {n ell : ℕ} (hell : 1 ≤ ell)
    (F : MvPolynomial (Fin n) ℤ) (hF : F.totalDegree ≤ ell) :
    let q := parametricValuePolynomial hell F hF
    q.resultant q.derivative ≠ 0 := by
  intro q
  let φ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) 0
  have hm : q.Monic := parametricValuePolynomial_monic hell F hF
  have hn := (separable_map_iff_resultant_derivative_ne_zero hm φ).mp
    (parametricValuePolynomial_at_zero_separable hell F hF)
  intro h
  exact hn (by rw [h, map_zero])

/-- From a logarithmic norm bound, choose a parameter at which the actual critical-value
polynomial specializes to a separable polynomial with no root at the chosen value cutoff. -/
theorem parametricValuePolynomial_at_parameterExclusion {n ell H : ℕ} (hell : 1 ≤ ell)
    (F : MvPolynomial (Fin n) ℤ) (hF : F.totalDegree ≤ ell)
    (hH : (parametricValuePolynomial hell F hF).bivariateCoeffNorm1 ≤ 2 ^ H) :
    let q := parametricValuePolynomial hell F hF
    let a : ℤ := 2 ^ (H + 1)
    let u : ℝ := 2 ^ parameterExclusionExponent (ell ^ n) H
    let q' := q.map (Polynomial.eval₂RingHom (Int.castRingHom ℝ) u)
    q'.Separable ∧ q'.eval (a : ℝ) ≠ 0 := by
  intro q a u q'
  let φ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) u
  have hm : q.Monic := parametricValuePolynomial_monic hell F hF
  have hd : q.natDegree ≤ ell ^ n := (parametricValuePolynomial_natDegree hell F hF).le
  have ⟨hvalue, hres⟩ := eval₂_ne_zero_at_parameterExclusion hm.ne_zero
    (parametricValuePolynomial_resultant_derivative_ne_zero hell F hF) hd hH
  refine ⟨(separable_map_iff_resultant_derivative_ne_zero hm φ).mpr hres, ?_⟩
  have ha : φ (Polynomial.C a) = (a : ℝ) := Polynomial.eval₂_C _ _
  change (q.map φ).eval (a : ℝ) ≠ 0
  rw [← ha, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  exact hvalue

/-- The power-of-two parameter exponent derived from arity, pure-power degree, and an input
coefficient-norm bound of `2 ^ b`. -/
@[expose] def criticalParameterExponent (n ell b : ℕ) : ℕ :=
  parameterExclusionExponent (ell ^ n) (parametricValueCoeffNormExponent n ell b)

/-- At parameter `2 ^ s`, the specialized lower relations and deformed objective share
the symbolic coefficient norm allowance plus `s` bits. This is the specialization step
of `FiniteCriticalMassBounds` in the pinned lean-canny revision above. -/
theorem criticalSystem_coeffNorm1_at_pow_two_le {n ell b : ℕ} (hell : 1 ≤ ell)
    (F : MvPolynomial (Fin n) ℤ) (hF : F.totalDegree ≤ ell) (hb : F.coeffNorm1 ≤ 2 ^ b)
    (s : ℕ) :
    let a : Fin n → ℤ := fun i => separatedCenters ell i
    let u : ℤ := 2 ^ s
    let bound := 2 ^ (criticalSystemCoeffNormExponent n ell b + s)
    (∀ i, (criticalLower ell a u F i).coeffNorm1 ≤ bound) ∧
      (deformedPolynomial ell a u F).coeffNorm1 ≤ bound := by
  intro a u bound
  let R := criticalSystemCoeffNormExponent n ell b
  have hu : u.natAbs = 2 ^ s := Int.natAbs_pow 2 s
  have hcomp : (Polynomial.evalRingHom u).comp Polynomial.C = RingHom.id ℤ := by
    ext
    simp
  have specialize (p : MvPolynomial (Fin n) (Polynomial ℤ))
      (hp : HasParameterDegree p 1) (hn : ParameterCoeffNorm.norm p ≤ 2 ^ R) :
      (p.map (Polynomial.evalRingHom u)).coeffNorm1 ≤ bound := by
    have h := ParameterCoeffNorm.coeffNorm1_map_evalRingHom_le p u
      (hu.symm ▸ Nat.one_le_two_pow) hp
    rw [hu, pow_one] at h
    exact h.trans ((Nat.mul_le_mul_right _ hn).trans_eq (pow_add 2 _ _).symm)
  obtain ⟨hrdeg, hvdeg⟩ := criticalSystem_hasParameterDegree ell F
  obtain ⟨hrnorm, hvnorm⟩ := criticalSystem_norm_le hell F hF hb
  exact ⟨fun i => by
      simpa only [criticalLower_map, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, MvPolynomial.map_map, hcomp, MvPolynomial.map_id, a] using
        specialize _ (hrdeg i) (hrnorm i),
    by simpa only [deformedPolynomial_map, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_X, MvPolynomial.map_map, hcomp, MvPolynomial.map_id, a] using
        specialize _ hvdeg hvnorm⟩

/-- Bound the integer characteristic polynomial's coefficient norm at parameter `2 ^ s`.
The exponent includes the symbolic norm allowance and `s` times the parameter-degree bound. -/
theorem coeffNorm1_valuePolynomial_at_pow_two_le {n ell b : ℕ} (hell : 2 ≤ ell)
    (F : MvPolynomial (Fin n) ℤ) (hF : F.totalDegree ≤ ell) (hb : F.coeffNorm1 ≤ 2 ^ b) (s : ℕ) :
    (valuePolynomial (by omega : 1 ≤ ell) (fun i => (separatedCenters ell i : ℤ))
      (2 ^ s) F hF).coeffNorm1 ≤
        2 ^ (parametricValueCoeffNormExponent n ell b + s * (ell ^ n * (ell + 2 + n * ell))) := by
  let q := parametricValuePolynomial (by omega : 1 ≤ ell) F hF
  let D := ell ^ n * (ell + 2 + n * ell)
  have hd (k : ℕ) : (q.coeff k).natDegree ≤ D :=
    (natDegree_parametricValuePolynomial_coeff_le hell F hF k).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have ha : ((2 : ℤ) ^ s).natAbs = 2 ^ s := Int.natAbs_pow 2 s
  rw [← parametricValuePolynomial_map_evalRingHom]
  have h := Polynomial.coeffNorm1_map_evalRingHom_le q ((2 : ℤ) ^ s)
    (ha.symm ▸ Nat.one_le_two_pow) hd
  rw [ha] at h
  exact h.trans ((Nat.mul_le_mul_right _ (parametricValuePolynomial_bivariateCoeffNorm1_le
    hell F hF hb)).trans_eq (by rw [← pow_mul, ← pow_add]))

/-- The quotient characteristic polynomial at the chosen integer parameter becomes
separable over the reals and does not vanish at the cutoff. -/
theorem valuePolynomial_at_integerParameterExclusion {n ell b : ℕ} (hell : 2 ≤ ell)
    (F : MvPolynomial (Fin n) ℤ) (hF : F.totalDegree ≤ ell) (hb : F.coeffNorm1 ≤ 2 ^ b) :
    let H := parametricValueCoeffNormExponent n ell b
    let a : ℤ := 2 ^ (H + 1)
    let u : ℤ := 2 ^ criticalParameterExponent n ell b
    let q := valuePolynomial (by omega : 1 ≤ ell) (fun i => (separatedCenters ell i : ℤ)) u F hF
    let q' := q.map (Int.castRingHom ℝ)
    q'.Separable ∧ q'.eval (a : ℝ) ≠ 0 := by
  intro H a u q q'
  have hφ : (Int.castRingHom ℝ).comp (Polynomial.evalRingHom u) =
      Polynomial.eval₂RingHom (Int.castRingHom ℝ) (u : ℝ) := by
    ext <;> simp [Polynomial.coe_evalRingHom, Polynomial.coe_eval₂RingHom]
  dsimp only [q', q]
  rw [← parametricValuePolynomial_map_evalRingHom, Polynomial.map_map, hφ]
  simpa only [u, H, a, criticalParameterExponent, Int.cast_pow, Int.cast_ofNat] using
    parametricValuePolynomial_at_parameterExclusion (by omega : 1 ≤ ell) F hF
      (parametricValuePolynomial_bivariateCoeffNorm1_le hell F hF hb)

end MvPolynomial.CriticalSystem
