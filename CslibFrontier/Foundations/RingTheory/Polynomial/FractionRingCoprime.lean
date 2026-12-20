/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Gauss's lemma for coprimality over fraction rings)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring

/-!
# Gauss's Lemma for Coprimality over Fraction Rings

Transfers relative primality `IsRelPrime P Q` of polynomials over a unique factorization domain `R`
to Bézout coprimality `IsCoprime` over `FractionRing R`
(`Cslib.ForMathlib.Polynomial.isCoprime_map_fractionRing_of_isRelPrime`).
-/

public section

namespace Cslib.ForMathlib.Polynomial

/-- Gauss's lemma transferring `IsRelPrime` in `R[X]` (over a unique factorization domain `R`) to
`IsCoprime` over `FractionRing R`. -/
theorem isCoprime_map_fractionRing_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P Q : Polynomial R} (hrel : IsRelPrime P Q) :
    IsCoprime (P.map (algebraMap R (FractionRing R))) (Q.map (algebraMap R (FractionRing R))) := by
  classical
  let _ : NormalizationMonoid R :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)).toNormalizationMonoid
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  by_cases hP0 : P = 0
  · subst hP0
    rw [Polynomial.map_zero]
    exact isCoprime_zero_left.mpr ((hrel (dvd_zero Q) dvd_rfl).map (Polynomial.mapRingHom ι))
  rw [← isRelPrime_iff_isCoprime]
  intro d hdP hdQ
  have hPK0 : P.map ι ≠ 0 := fun h0 ↦
    hP0 (Polynomial.map_injective ι (IsFractionRing.injective R K) (by simpa using h0))
  have hd0 : d ≠ 0 := fun h ↦ hPK0 (by simpa [h] using hdP)
  let r := IsLocalization.integerNormalization (nonZeroDivisors R) d
  obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) d
  have hcK0 : ι c ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hc0
    (IsFractionRing.injective R K (h0.trans (map_zero ι).symm))
  have hr_map : r.map ι = Polynomial.C (ι c) * d := by
    simpa [Algebra.smul_def, Polynomial.algebraMap_apply, ι] using hc
  have hp_dvd_d : r.primPart.map ι ∣ d := by
    refine ⟨Polynomial.C ((ι c)⁻¹ * ι r.content),
      mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcK0) ?_⟩
    calc Polynomial.C (ι c) * d = r.map ι := hr_map.symm
      _ = Polynomial.C (ι r.content) * r.primPart.map ι := by
          rw [← Polynomial.map_C, ← Polynomial.map_mul, ← r.eq_C_content_mul_primPart]
      _ = Polynomial.C (ι c * ((ι c)⁻¹ * ι r.content)) * r.primPart.map ι := by
          rw [← mul_assoc, mul_inv_cancel₀ hcK0, one_mul]
      _ = Polynomial.C (ι c) * (r.primPart.map ι * Polynomial.C ((ι c)⁻¹ * ι r.content)) := by
          rw [Polynomial.C_mul]; ring
  have hp_prim : r.primPart.IsPrimitive := r.isPrimitive_primPart
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0
    (hrel (hp_prim.dvd_of_fraction_map_dvd_fraction_map (hp_dvd_d.trans hdP))
      (hp_prim.dvd_of_fraction_map_dvd_fraction_map (hp_dvd_d.trans hdQ)))

/-- Concrete non-vacuity check over the non-field UFD `ℤ`: `X` and `X + 1` in `ℤ[X]` map to
coprime polynomials over `FractionRing ℤ`. -/
private example :
    IsCoprime ((Polynomial.X : Polynomial ℤ).map (algebraMap ℤ (FractionRing ℤ)))
      (((Polynomial.X : Polynomial ℤ) + 1).map (algebraMap ℤ (FractionRing ℤ))) :=
  isCoprime_map_fractionRing_of_isRelPrime (IsCoprime.isRelPrime ⟨-1, 1, by ring⟩)

end Cslib.ForMathlib.Polynomial
