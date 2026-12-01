/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization

/-! Concrete checks of homogenization: the component of degree one of `x₀ x₁ + x₀`, and the
component of degree zero of a product with nonzero constants. -/

public section

namespace CslibFrontierTests.Homogenization

open Cslib.Circuits.Arithmetic MvPolynomial

/-- The component of degree one of `x₀ x₁ + x₀` is `x₀`. -/
theorem homogeneousComponent_one_example :
    homogeneousComponent 1 (X 0 * X 1 + X 0 : MvPolynomial (Fin 2) ℚ) = X 0 := by
  rw [map_add, homogeneousComponent_of_mem ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)),
    homogeneousComponent_of_mem (isHomogeneous_X ℚ 0)]
  simp

/-- `x₀ x₁ + x₀` is computed within `5` nodes, so homogenization computes its component of degree
one, `x₀`, within `1 + 3 · 2² · 5 = 61` nodes. -/
example : ComputedWithin (X 0 : MvPolynomial (Fin 2) ℚ) 61 := by
  have h := (((computedWithin_X (K := ℚ) (0 : Fin 2)).mul (computedWithin_X 1)).add
    (computedWithin_X 0)).homogeneousComponent 1
  rwa [homogeneousComponent_one_example] at h

/-- The component of degree zero of `(x₀ + 2) (x₁ + 3)` is the constant `6`: the boundary case of a
circuit with nonzero constants and a product, where only the constant terms survive. -/
theorem homogeneousComponent_zero_example :
    homogeneousComponent 0 ((X 0 + C 2) * (X 1 + C 3) : MvPolynomial (Fin 2) ℚ) = C 6 := by
  rw [homogeneousComponent_zero, ← constantCoeff_eq]
  norm_num

/-- `(x₀ + 2) (x₁ + 3)` is computed within `7` nodes, so homogenization computes its component of
degree zero, the constant `6`, within `1 + 3 · 1² · 7 = 22` nodes. -/
example : ComputedWithin (C 6 : MvPolynomial (Fin 2) ℚ) 22 := by
  have h := (((computedWithin_X (K := ℚ) (0 : Fin 2)).add (computedWithin_C 2)).mul
    ((computedWithin_X 1).add (computedWithin_C 3))).homogeneousComponent 0
  rwa [homogeneousComponent_zero_example] at h

end CslibFrontierTests.Homogenization
