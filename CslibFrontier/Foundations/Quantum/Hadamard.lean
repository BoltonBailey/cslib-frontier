/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Real.Sqrt

/-!
# Single-qubit Hadamard matrix

The single-qubit Hadamard matrix `H = (1 / √2) [[1, 1], [1, -1]]`
(`Cslib.Quantum.Gate.hadamardMatrix`), indexed by `Bool`, together with unitarity
(`Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup`) and self-adjointness
(`Cslib.Quantum.Gate.star_hadamardMatrix`).

## Main definitions

* `Cslib.Quantum.Gate.hadamardMatrix`: the `Bool × Bool` Hadamard matrix.

## Main results

* `Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup`: `hadamardMatrix` is unitary.
* `Cslib.Quantum.Gate.star_hadamardMatrix`: `hadamardMatrix` is self-adjoint.
-/

@[expose] public section

namespace Cslib.Quantum.Gate

open Matrix

/-- The Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]`, indexed by one bit. -/
noncomputable def hadamardMatrix : Matrix Bool Bool ℂ :=
  fun b c => (if b && c then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ)

theorem hadamardMatrix_mem_unitaryGroup : hadamardMatrix ∈ unitaryGroup Bool ℂ := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h1 : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [hadamardMatrix, Matrix.mul_apply, star_eq_conjTranspose, Complex.conj_ofReal, h2, h1]

theorem star_hadamardMatrix : star hadamardMatrix = hadamardMatrix := by
  ext b c
  cases b <;> cases c <;> simp [hadamardMatrix, Complex.conj_ofReal]

end Cslib.Quantum.Gate
