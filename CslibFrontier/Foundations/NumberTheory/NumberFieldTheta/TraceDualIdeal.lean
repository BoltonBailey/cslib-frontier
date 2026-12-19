/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm

import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Trace dual fractional ideals

The trace dual ideal unit `I ↦ (I : FractionalIdeal (𝓞 K)⁰ K)* = (𝔇 * I)⁻¹` (`1 / (𝔇 a)` in
[Hecke1917Zeta, §1, pp. 81–82]), together with its involutivity and norm identity
`N(1 / (𝔇 a)) = |d_K|⁻¹ * N(a)⁻¹`.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.traceDualIdealUnit`: the trace dual of a
  nonzero fractional ideal as an element of `(FractionalIdeal (𝓞 K)⁰ K)ˣ`.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.traceDualIdealUnit_traceDualIdealUnit`:
  the trace dual is an involution on nonzero fractional ideals.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.coe_traceDualIdealUnit_eq_dual_one_mul_inv`:
  the Landsberg–Dedekind identity `I* = 1* * I⁻¹` ([Hecke1917Zeta, §1, p. 82]).
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.absNorm_traceDualIdealUnit` and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.absNorm_traceDual_one`:
  `absNorm (traceDualIdealUnit K I) = |discr K|⁻¹ * (absNorm I)⁻¹`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §1,
  pp. 81–82 (crediting G. Landsberg, *Über das Analogon des Riemann-Rochschen Satzes in der Theorie
  der algebraischen Zahlen*, Math. Ann. 50, 1898).
* Ported from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`TraceDualIdeal.lean`, derived from
  `LeanPool/lean-pool` commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`, Apache-2.0).
-/

public section

noncomputable section

open scoped nonZeroDivisors

open NumberField

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

variable (K : Type*) [Field K] [NumberField K]

/-- The trace dual `(I : FractionalIdeal (𝓞 K)⁰ K)* = (differentIdeal ℤ (𝓞 K) * I)⁻¹`
([Hecke1917Zeta, §1, p. 82]) as a unit in the group of nonzero fractional ideals. -/
@[expose] def traceDualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))

/-- Coercion of `traceDualIdealUnit K I` to `FractionalIdeal (𝓞 K)⁰ K` is `FractionalIdeal.dual`. -/
@[simp]
theorem coe_traceDualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  rfl

/-- Applying `traceDualIdealUnit` twice returns the original fractional ideal. -/
@[simp]
theorem traceDualIdealUnit_traceDualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceDualIdealUnit K (traceDualIdealUnit K I) = I := by
  ext
  simp

/-- Landsberg–Dedekind formula `I* = 1* * I⁻¹` ([Hecke1917Zeta, §1, p. 82]). -/
theorem coe_traceDualIdealUnit_eq_dual_one_mul_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) *
        (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
  rw [coe_traceDualIdealUnit, FractionalIdeal.dual_eq_mul_inv]

/-- The absolute norm of the trace dual ideal factors as `absNorm (1*) * (absNorm I)⁻¹`. -/
theorem absNorm_traceDualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    FractionalIdeal.absNorm (traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
  rw [coe_traceDualIdealUnit_eq_dual_one_mul_inv, map_mul, map_inv₀]

/-- The trace dual of `(1 : FractionalIdeal (𝓞 K)⁰ K)` has norm `|discr K|⁻¹`
([Hecke1917Zeta, §1, p. 82]). -/
theorem absNorm_traceDual_one :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) =
      ((|(discr K : ℤ)| : ℚ))⁻¹ := by
  have hdifferent :=
    congrArg FractionalIdeal.absNorm (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K))
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm,
    NumberField.absNorm_differentIdeal K] at hdifferent
  simp_all

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
