/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ValuedSync
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Characteristic
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter

/-!
# Valued spectral lifts and the matrix multiplication perimeter

Combining the maximum-perimeter characterization
`Cslib.Circuits.Arithmetic.MatrixMultiplication.isGreatest_perimeter` with valued spectral lifting
(`Cslib.PartyTensor.AdditiveSpectralPoint.exists_valued_lift`) shows that over any infinite field
`E` embedded in a rationally valued field `(K, v)` with `constants E K ≤ integralRing v`, the
division-free matrix multiplication exponent `omega E` is the **greatest** base-pullback perimeter
over all valued integral spectral points of prescribed positive slope `b`
(`isGreatest_valued_perimeter`).

In particular, over any field `F` (including finite fields via `AlgebraicClosure F` and
`omega_eq_of_algebra`), `omega F` is attained by a valued integral spectral point over a rational
Hahn-series extension (`exists_hahn_valued_lift_attaining_omega`).

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.isGreatest_valued_perimeter`: `omega E` is the
  maximum base-pullback perimeter over valued integral spectral points of any positive slope `b`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.exists_hahn_valued_lift_attaining_omega`: over
  any field `F`, `omega F` is attained by a slope-`b` integral spectral point on
  `HahnSeries ℚ (AlgebraicClosure F)`.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.PartyTensor

/-- The division-free matrix multiplication exponent over an infinite field `E` is the greatest
base-pullback perimeter over all valued integral spectral points of positive slope `b` on any
rationally valued extension `(K, v)` with `constants E K ≤ integralRing v`. -/
theorem isGreatest_valued_perimeter {E K : Type*} [Field E] [Infinite E] [Field K] [Algebra E K]
    (v : AddValuation K (WithTop ℚ)) (hv : constants E K ≤ integralRing v) {b : ℝ} (hb : 0 < b) :
    IsGreatest {r : ℝ | ∃ G : IntegralSpectralPoint (integralRing v) (Fin 3),
      (∀ (c : K) (q : ℚ), v c = ↑q →
        (G (PartyTensor.scalar K (Fin 3) c) : ℝ) = Real.exp (-(q : ℝ) * b)) ∧
      (G.comapBase hv).toSpectralPoint.wireExponent 0 2 +
        (G.comapBase hv).toSpectralPoint.wireExponent 0 1 +
        (G.comapBase hv).toSpectralPoint.wireExponent 1 2 = r} (omega E) := by
  constructor
  · obtain ⟨F, hF⟩ := (isGreatest_perimeter E).1
    obtain ⟨G, hGF, hval⟩ := F.exists_valued_lift v hv hb
    exact ⟨G, hval, by simpa only [hGF] using hF⟩
  · rintro _ ⟨G, -, rfl⟩
    exact (isGreatest_perimeter E).2 ⟨G.comapBase hv, rfl⟩

/-- Over any field `F` (finite or infinite), `omega F` is attained as the base-pullback perimeter
of a slope-`b` valued integral spectral point on the rational Hahn-series field over
`AlgebraicClosure F`. -/
theorem exists_hahn_valued_lift_attaining_omega (F : Type*) [Field F] {b : ℝ} (hb : 0 < b) :
    ∃ G : IntegralSpectralPoint (HahnValRing (AlgebraicClosure F)) (Fin 3),
      (∀ (c : HahnSeries ℚ (AlgebraicClosure F)) (q : ℚ),
        HahnSeries.addVal ℚ (AlgebraicClosure F) c = ↑q →
          (G (PartyTensor.scalar _ (Fin 3) c) : ℝ) = Real.exp (-(q : ℝ) * b)) ∧
      (G.comapBase constants_le_hahnValRing).toSpectralPoint.wireExponent 0 2 +
        (G.comapBase constants_le_hahnValRing).toSpectralPoint.wireExponent 0 1 +
        (G.comapBase constants_le_hahnValRing).toSpectralPoint.wireExponent 1 2 = omega F := by
  obtain ⟨G, hval, hperim⟩ :=
    (isGreatest_valued_perimeter (E := AlgebraicClosure F)
      (HahnSeries.addVal ℚ (AlgebraicClosure F)) constants_le_hahnValRing hb).1
  refine ⟨G, hval, hperim.trans (omega_eq_of_algebra F (AlgebraicClosure F))⟩

end Cslib.Circuits.Arithmetic.MatrixMultiplication
