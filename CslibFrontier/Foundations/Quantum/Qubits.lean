/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Qubit registers and unitary operators

The state space `ℂ^{{0,1}^n}` of an `n`-qubit register (`Cslib.Quantum.Qubits`), together with the
action of unitary matrices on finite-dimensional Euclidean spaces as linear isometric equivalences
(`Cslib.Quantum.unitaryEquiv`).

## Main definitions

* `Cslib.Quantum.Qubits`: the `n`-qubit state space `ℂ^{{0,1}^n}`.
* `Cslib.Quantum.unitaryEquiv`: a unitary matrix as a linear isometric equivalence.

## Main results

* `Cslib.Quantum.unitaryEquiv_apply`, `Cslib.Quantum.unitaryEquiv_mul`,
  `Cslib.Quantum.unitaryEquiv_one`: action, multiplicativity, and identity law for
  `Cslib.Quantum.unitaryEquiv`.
-/

@[expose] public section

namespace Cslib.Quantum

open Matrix

/-- The state space `ℂ^{{0,1}^n}` of an `n`-qubit register, whose computational basis is indexed by
bit strings `Fin n → Bool`. -/
abbrev Qubits (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

/-- A unitary matrix, as a linear isometric equivalence of Euclidean space. -/
noncomputable def unitaryEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Unitary.linearIsometryEquiv
    ⟨toEuclideanCLM (n := ι) (𝕜 := ℂ) (U : Matrix ι ι ℂ), Unitary.map_mem _ U.property⟩

/-- Applying `unitaryEquiv U` acts on underlying vectors by matrix-vector multiplication. -/
@[simp] theorem unitaryEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (unitaryEquiv U ψ).ofLp = (U : Matrix ι ι ℂ) *ᵥ ψ.ofLp :=
  rfl

/-- `unitaryEquiv` is multiplicative in the unitary matrix. -/
theorem unitaryEquiv_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) : unitaryEquiv (U * V) ψ = unitaryEquiv U (unitaryEquiv V ψ) := by
  ext y
  simp [mulVec_mulVec]

/-- `unitaryEquiv` sends the identity matrix to the identity map. -/
@[simp] theorem unitaryEquiv_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv 1 ψ = ψ := by
  ext y
  simp

end Cslib.Quantum
