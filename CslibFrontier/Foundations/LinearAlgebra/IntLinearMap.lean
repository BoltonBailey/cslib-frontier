/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Coordinate Expansions of Integer Linear Maps

Provides basis-expansion identities for integer `AddMonoidHom` maps on `Fin d → ℤ`, both for
scalar-valued functionals (`addMonoidHom_fin_to_int_apply`) and coordinate-valued maps
(`addMonoidHom_fin_apply`).

## Main results

* `Cslib.addMonoidHom_fin_to_int_apply`: basis expansion of `φ : (Fin d → ℤ) →+ ℤ`.
* `Cslib.addMonoidHom_fin_apply`: coordinatewise basis expansion of
  `B : (Fin d → ℤ) →+ (Fin k → ℤ)`.
-/

public section

namespace Cslib

/-- Basis expansion of a scalar-valued integer linear functional `φ : (Fin d → ℤ) →+ ℤ`. -/
theorem addMonoidHom_fin_to_int_apply {d : ℕ} (φ : (Fin d → ℤ) →+ ℤ) (y : Fin d → ℤ) :
    φ y = ∑ i : Fin d, φ (Pi.single i 1) * y i := by
  conv_lhs => rw [← LinearMap.sum_single_apply (φ := fun _ : Fin d ↦ ℤ) y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : (Pi.single i (y i) : Fin d → ℤ) = y i • Pi.single i (1 : ℤ) := by
    simpa only [smul_eq_mul, mul_one] using Pi.single_smul' i (y i) (1 : ℤ)
  rw [hsingle, map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]

/-- Expansion of an integer linear map `B : (Fin d → ℤ) →+ (Fin k → ℤ)` in coordinates. -/
theorem addMonoidHom_fin_apply {d k : ℕ} (B : (Fin d → ℤ) →+ (Fin k → ℤ))
    (y : Fin d → ℤ) (j : Fin k) :
    B y j = ∑ i : Fin d, B (Pi.single i 1) j * y i :=
  addMonoidHom_fin_to_int_apply ((Pi.evalAddMonoidHom (fun _ ↦ ℤ) j).comp B) y

end Cslib
