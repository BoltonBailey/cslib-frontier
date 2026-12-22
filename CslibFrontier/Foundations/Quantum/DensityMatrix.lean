/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Bell
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Order

/-!
# Density matrices and the partial trace

A **density matrix** on `ℂ^ι` is a positive semidefinite matrix of trace one
(`Cslib.Quantum.IsDensityMatrix`), the general (mixed) state of a quantum system; a unit vector
`ψ` gives the pure state `|ψ⟩⟨ψ|` (`Cslib.Quantum.pureState`) ([de Wolf][deWolf2019], §15.1).
For a bipartite system `ℂ^{ι × κ}`, the **partial trace** over the first system
(`Cslib.Quantum.partialTraceLeft`) gives the reduced state of the second,
`(Tr_A ρ)_{k k'} = ∑ᵢ ρ_{(i, k), (i, k')}`, and symmetrically `Cslib.Quantum.partialTraceRight`
gives the reduced state of the first ([de Wolf][deWolf2019], §18.3, where `Tr_B` is defined on
product matrices by `Tr_B (C ⊗ D) = C · Tr D` and extended linearly).

The partial trace preserves the trace and positive semidefiniteness, so it maps density matrices
to density matrices; on a Kronecker product it is `Tr_A (A ⊗ₖ B) = tr A • B`. An operator `A` on
the traced-out system can be moved cyclically under `Tr_A`, which gives **no-signalling**
(`Cslib.Quantum.partialTraceLeft_kraus`): whatever Alice does to her system, as a Kraus family
`{Kⱼ}` with `∑ⱼ Kⱼᴴ Kⱼ = 1` (a unitary, a measurement whose outcome is discarded, ...), Bob's
reduced state is unchanged. This generalizes [de Wolf][deWolf2019], Chapter 18, Exercise 7
("Alice cannot give information to Bob by doing a unitary operation on her part of an entangled
pure state") from unitaries on pure states to Kraus families on mixed states.

## Main definitions

* `Cslib.Quantum.IsDensityMatrix`: positive semidefinite with trace one.
* `Cslib.Quantum.pureState`: the projector `|ψ⟩⟨ψ|`.
* `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.partialTraceRight`: the partial traces over
  the first and the second system.
* `Cslib.Quantum.partialTraceLeftLinearMap`: the partial trace over the first system bundled as a
  complex-linear map.
* `Cslib.Quantum.productDensity`: the tensor product of a finite tuple of density matrices.

## Main results

* `Cslib.Quantum.nonempty_of_isDensityMatrix`: any register carrying a density matrix is nonempty.
* `Cslib.Quantum.isDensityMatrix_pureState`: `|ψ⟩⟨ψ|` is a density matrix for a unit vector `ψ`.
* `Cslib.Quantum.isDensityMatrix_invCard_smul_one`: `(1 / |ι|) • 1` is a density matrix on a
  nonempty finite register.
* `Cslib.Quantum.IsDensityMatrix.conj_isometry`, `.conj_unitary`: rectangular isometries and
  unitary evolution preserve density matrices.
* `Cslib.Quantum.IsDensityMatrix.submatrix_equiv`, `.kronecker`,
  `Cslib.Quantum.posSemidef_productDensity`, `Cslib.Quantum.isDensityMatrix_productDensity`: basis
  relabeling, Kronecker products, and finite tensor products preserve positive semidefiniteness and
  density matrices.
* `Cslib.Quantum.IsDensityMatrix.partialTraceLeft`,
  `Cslib.Quantum.IsDensityMatrix.partialTraceRight`: reduced states are density matrices.
* `Cslib.Quantum.partialTraceLeft_kronecker`, `Cslib.Quantum.partialTraceRight_kronecker`: the
  partial traces of a Kronecker product.
* `Cslib.Quantum.partialTraceLeft_pureState_maxEntangled`,
  `Cslib.Quantum.partialTraceRight_pureState_maxEntangled`: either half of the maximally entangled
  state is maximally mixed.
* `Cslib.Quantum.partialTraceLeft_kraus`: no-signalling for a Kraus family on the first system,
  with the special cases `Cslib.Quantum.partialTraceLeft_conj_unitary` (a unitary) and
  `Cslib.Quantum.partialTraceLeft_measure` (a computational-basis measurement whose outcome is
  discarded).

## References

* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Kronecker ComplexOrder

variable {ι ι' κ : Type*}

/-! ### Density matrices -/

/-- A **density matrix**: positive semidefinite with trace one. -/
structure IsDensityMatrix [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop where
  /-- A density matrix is positive semidefinite. -/
  posSemidef : ρ.PosSemidef
  /-- A density matrix has trace one. -/
  trace_eq_one : ρ.trace = 1

/-- Any register carrying a density matrix is nonempty. -/
theorem nonempty_of_isDensityMatrix [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    Nonempty ι :=
  not_isEmpty_iff.mp fun _ => by simpa [Matrix.trace] using hρ.trace_eq_one

/-- The **pure state** `|ψ⟩⟨ψ|`, with entries `ψᵢ conj ψⱼ`. -/
noncomputable def pureState (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  vecMulVec ψ.ofLp (star ψ.ofLp)

@[simp] theorem pureState_apply (ψ : EuclideanSpace ℂ ι) (i j : ι) :
    pureState ψ i j = ψ.ofLp i * star (ψ.ofLp j) := by
  rfl

theorem posSemidef_pureState (ψ : EuclideanSpace ℂ ι) : (pureState ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem trace_pureState [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    (pureState ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  simp [EuclideanSpace.norm_sq_eq, trace, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `|ψ⟩⟨ψ|` is a density matrix for a unit vector `ψ`. -/
theorem isDensityMatrix_pureState [Fintype ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (pureState ψ) :=
  ⟨posSemidef_pureState ψ, by rw [trace_pureState, hψ]; norm_num⟩

/-- The **maximally mixed state** `(1 / |ι|) • 1` on a nonempty finite register is a density
matrix. -/
theorem isDensityMatrix_invCard_smul_one [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) :=
  ⟨by simpa [Complex.real_smul] using PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _)),
   by simp [trace_smul, trace_one]⟩

/-- Conjugation by a possibly rectangular isometry preserves density matrices. -/
theorem IsDensityMatrix.conj_isometry [Fintype ι] [Fintype ι'] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {V : Matrix ι' ι ℂ}
    (hV : Vᴴ * V = 1) : IsDensityMatrix (V * ρ * Vᴴ) :=
  ⟨hρ.posSemidef.mul_mul_conjTranspose_same V,
    by rw [trace_mul_cycle, hV, one_mul, hρ.trace_eq_one]⟩

/-- **Unitary evolution** `ρ ↦ U ρ Uᴴ` preserves density matrices. -/
theorem IsDensityMatrix.conj_unitary [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    IsDensityMatrix (U * ρ * Uᴴ) :=
  hρ.conj_isometry (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU)

/-! ### The partial trace -/

variable {R : Type*}

/-- The **partial trace over the first system**: the reduced state `Tr_A ρ` of the second system,
`(Tr_A ρ)_{k k'} = ∑ᵢ ρ_{(i, k), (i, k')}`. -/
def partialTraceLeft [Fintype ι] [AddCommMonoid R] (ρ : Matrix (ι × κ) (ι × κ) R) :
    Matrix κ κ R :=
  fun k k' => ∑ i, ρ (i, k) (i, k')

/-- The **partial trace over the second system**: the reduced state `Tr_B ρ` of the first system,
`(Tr_B ρ)_{i i'} = ∑ₖ ρ_{(i, k), (i', k)}`. -/
def partialTraceRight [Fintype κ] [AddCommMonoid R] (ρ : Matrix (ι × κ) (ι × κ) R) :
    Matrix ι ι R :=
  fun i i' => ∑ k, ρ (i, k) (i', k)

@[simp] theorem partialTraceLeft_apply [Fintype ι] [AddCommMonoid R]
    (ρ : Matrix (ι × κ) (ι × κ) R) (k k' : κ) :
    partialTraceLeft ρ k k' = ∑ i, ρ (i, k) (i, k') := by
  rfl

@[simp] theorem partialTraceRight_apply [Fintype κ] [AddCommMonoid R]
    (ρ : Matrix (ι × κ) (ι × κ) R) (i i' : ι) :
    partialTraceRight ρ i i' = ∑ k, ρ (i, k) (i', k) := by
  rfl

theorem partialTraceLeft_add [Fintype ι] [AddCommMonoid R] (ρ σ : Matrix (ι × κ) (ι × κ) R) :
    partialTraceLeft (ρ + σ) = partialTraceLeft ρ + partialTraceLeft σ := by
  ext k k'; simp [sum_add_distrib]

theorem partialTraceLeft_sum [Fintype ι] [AddCommMonoid R] {α : Type*} (s : Finset α)
    (ρ : α → Matrix (ι × κ) (ι × κ) R) :
    partialTraceLeft (∑ a ∈ s, ρ a) = ∑ a ∈ s, partialTraceLeft (ρ a) := by
  ext k k'; simp only [partialTraceLeft_apply, Matrix.sum_apply]; exact sum_comm

theorem partialTraceLeft_smul [Fintype ι] [Semiring R] (c : R) (ρ : Matrix (ι × κ) (ι × κ) R) :
    partialTraceLeft (c • ρ) = c • partialTraceLeft ρ := by
  ext k k'; simp [mul_sum]

theorem partialTraceRight_add [Fintype κ] [AddCommMonoid R] (ρ σ : Matrix (ι × κ) (ι × κ) R) :
    partialTraceRight (ρ + σ) = partialTraceRight ρ + partialTraceRight σ := by
  ext i i'; simp [sum_add_distrib]

theorem partialTraceRight_sum [Fintype κ] [AddCommMonoid R] {α : Type*} (s : Finset α)
    (ρ : α → Matrix (ι × κ) (ι × κ) R) :
    partialTraceRight (∑ a ∈ s, ρ a) = ∑ a ∈ s, partialTraceRight (ρ a) := by
  ext i i'; simp only [partialTraceRight_apply, Matrix.sum_apply]; exact sum_comm

theorem partialTraceRight_smul [Fintype κ] [Semiring R] (c : R) (ρ : Matrix (ι × κ) (ι × κ) R) :
    partialTraceRight (c • ρ) = c • partialTraceRight ρ := by
  ext i i'; simp [mul_sum]

/-- The partial trace over the first system preserves the trace. -/
theorem trace_partialTraceLeft [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (ρ : Matrix (ι × κ) (ι × κ) R) : (partialTraceLeft ρ).trace = ρ.trace := by
  simpa only [trace, diag_apply, partialTraceLeft_apply, Fintype.sum_prod_type] using sum_comm

/-- The partial trace over the second system preserves the trace. -/
theorem trace_partialTraceRight [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (ρ : Matrix (ι × κ) (ι × κ) R) : (partialTraceRight ρ).trace = ρ.trace := by
  simp only [trace, diag_apply, partialTraceRight_apply, Fintype.sum_prod_type]

/-- `Tr_A (A ⊗ₖ B) = tr A • B`. -/
theorem partialTraceLeft_kronecker [Fintype ι] [CommSemiring R] (A : Matrix ι ι R)
    (B : Matrix κ κ R) : partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext k k'; simp [trace, sum_mul]

/-- `Tr_B (A ⊗ₖ B) = tr B • A`. -/
theorem partialTraceRight_kronecker [Fintype κ] [CommSemiring R] (A : Matrix ι ι R)
    (B : Matrix κ κ R) : partialTraceRight (A ⊗ₖ B) = B.trace • A := by
  ext i i'; simp [trace, mul_sum, mul_comm]

/-- The partial trace over the first system is a sum of compressions `ρ ↦ ρ_{(i, ·), (i, ·)}`. -/
theorem partialTraceLeft_eq_sum_submatrix [Fintype ι] [AddCommMonoid R]
    (ρ : Matrix (ι × κ) (ι × κ) R) :
    partialTraceLeft ρ = ∑ i, ρ.submatrix (fun k => (i, k)) (fun k => (i, k)) := by
  ext k k'; simp [Matrix.sum_apply]

theorem partialTraceRight_eq_sum_submatrix [Fintype κ] [AddCommMonoid R]
    (ρ : Matrix (ι × κ) (ι × κ) R) :
    partialTraceRight ρ = ∑ k, ρ.submatrix (fun i => (i, k)) (fun i => (i, k)) := by
  ext i i'; simp [Matrix.sum_apply]

/-- The partial trace over the first system preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceLeft [Fintype ι] {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) : (partialTraceLeft ρ).PosSemidef :=
  partialTraceLeft_eq_sum_submatrix ρ ▸ posSemidef_sum _ fun _ _ => hρ.submatrix _

/-- The partial trace over the second system preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceRight [Fintype κ] {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) : (partialTraceRight ρ).PosSemidef :=
  partialTraceRight_eq_sum_submatrix ρ ▸ posSemidef_sum _ fun _ _ => hρ.submatrix _

/-- The reduced state `Tr_A ρ` of a density matrix is a density matrix. -/
theorem IsDensityMatrix.partialTraceLeft [Fintype ι] [Fintype κ] {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (partialTraceLeft ρ) :=
  ⟨posSemidef_partialTraceLeft hρ.posSemidef, by rw [trace_partialTraceLeft, hρ.trace_eq_one]⟩

/-- The reduced state `Tr_B ρ` of a density matrix is a density matrix. -/
theorem IsDensityMatrix.partialTraceRight [Fintype ι] [Fintype κ] {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (partialTraceRight ρ) :=
  ⟨posSemidef_partialTraceRight hρ.posSemidef, by rw [trace_partialTraceRight, hρ.trace_eq_one]⟩

/-- The reduced state of either half of the maximally entangled state is maximally mixed:
`Tr_A |Φ⟩⟨Φ| = 1 / |ι|` ([de Wolf][deWolf2019], §18.3, for the EPR pair). -/
theorem partialTraceLeft_pureState_maxEntangled [Fintype ι] [DecidableEq ι] :
    partialTraceLeft (pureState (maxEntangled ι)) =
      (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  ext k k'
  simp [maxEntangled_apply, Matrix.one_apply, ite_mul, mul_ite, apply_ite star,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), eq_comm (a := k')]

/-- `Tr_B |Φ⟩⟨Φ| = 1 / |ι|` for the maximally entangled state. -/
theorem partialTraceRight_pureState_maxEntangled [Fintype ι] [DecidableEq ι] :
    partialTraceRight (pureState (maxEntangled ι)) =
      (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  rw [← partialTraceLeft_pureState_maxEntangled]
  ext i i'
  exact sum_congr rfl fun k _ => by simp [maxEntangled_apply, eq_comm (a := k)]

/-! ### No-signalling -/

/-- A possibly rectangular operator on the traced-out first system moves cyclically under the
partial trace. The two sides trace out the respective output and input systems. -/
theorem partialTraceLeft_kronecker_one_mul [Fintype ι] [Fintype ι'] [Fintype κ]
    [DecidableEq κ] [CommSemiring R]
    (A : Matrix ι' ι R) (ρ : Matrix (ι × κ) (ι' × κ) R) :
    partialTraceLeft ((A ⊗ₖ (1 : Matrix κ κ R)) * ρ) =
      partialTraceLeft (ρ * (A ⊗ₖ (1 : Matrix κ κ R))) := by
  ext k k'
  simpa only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, sum_ite_eq,
    sum_ite_eq', mem_univ, ite_true, mul_comm (A _ _)] using
    sum_comm (s := (univ : Finset ι')) (t := (univ : Finset ι))
      (f := fun i j => ρ (j, k) (i, k') * A i j)

/-- **No-signalling** for a Kraus family on the first system, with possibly different input and
output dimensions: if Alice applies the operation
`ρ ↦ ∑ⱼ (Kⱼ ⊗ 1) ρ (Kⱼ ⊗ 1)ᴴ` with `∑ⱼ Kⱼᴴ Kⱼ = 1`, Bob's reduced state `Tr_A ρ` is unchanged.
This generalizes [de Wolf][deWolf2019], Chapter 18, Exercise 7, from a unitary on a pure state to
a Kraus family on a mixed state. -/
theorem partialTraceLeft_kraus [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {α : Type*} (s : Finset α) (K : α → Matrix ι' ι ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft (∑ j ∈ s, (K j ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ * (K j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
      partialTraceLeft ρ := by
  rw [partialTraceLeft_sum]
  simp_rw [Matrix.mul_assoc, partialTraceLeft_kronecker_one_mul, conjTranspose_kronecker,
    conjTranspose_one, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  rw [← partialTraceLeft_sum, ← Finset.mul_sum]
  suffices ∑ j ∈ s, ((K j)ᴴ * K j) ⊗ₖ (1 : Matrix κ κ ℂ) = 1 by rw [this, Matrix.mul_one]
  rw [← one_kronecker_one, ← hK]
  ext p q
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- **No-signalling for a local unitary** ([de Wolf][deWolf2019], Chapter 18, Exercise 7, for
mixed states): a unitary `U` applied by Alice leaves Bob's reduced state unchanged. -/
theorem partialTraceLeft_conj_unitary [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft ((U ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ * (U ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) =
      partialTraceLeft ρ := by
  simpa only [sum_singleton] using partialTraceLeft_kraus {()} (fun _ => U)
    (by rw [sum_singleton, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU]) ρ

/-- **No-signalling for a measurement**: if Alice measures her system in the computational basis
and the outcome is discarded, `ρ ↦ ∑ᵢ (|i⟩⟨i| ⊗ 1) ρ (|i⟩⟨i| ⊗ 1)`, Bob's reduced state is
unchanged. -/
theorem partialTraceLeft_measure [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft (∑ i, (single i i (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
      (single i i (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) = partialTraceLeft ρ := by
  refine partialTraceLeft_kraus univ (fun i => single i i (1 : ℂ)) ?_ ρ
  simp only [conjTranspose_single, star_one, single_mul_single_same, mul_one, sum_single_one]

end Cslib.Quantum

namespace Cslib.Quantum

open scoped Kronecker ComplexOrder

/-! ### Linear partial trace -/

/-- The existing partial trace over the first factor, bundled with its established linearity. -/
noncomputable def partialTraceLeftLinearMap (ι κ : Type*) [Fintype ι] :
    Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun := partialTraceLeft
  map_add' := partialTraceLeft_add
  map_smul' := partialTraceLeft_smul

/-- Bundling changes no partial-trace entries. -/
@[simp] theorem partialTraceLeftLinearMap_apply (ι κ : Type*) [Fintype ι]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeftLinearMap ι κ ρ = partialTraceLeft ρ := by rfl

/-! ### Tensor products of density matrices -/

/-- Relabeling both indices by the same equivalence preserves a density matrix. -/
theorem IsDensityMatrix.submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (e : κ ≃ ι) :
    IsDensityMatrix (ρ.submatrix e e) :=
  ⟨hρ.posSemidef.submatrix e, (e.sum_comp fun i => ρ i i).trans hρ.trace_eq_one⟩

/-- The Kronecker product represents two independent quantum states. -/
theorem IsDensityMatrix.kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) :=
  ⟨hρ.posSemidef.kronecker hσ.posSemidef, by rw [Matrix.trace_kronecker, hρ.trace_eq_one,
    hσ.trace_eq_one, one_mul]⟩

/-- The density-matrix tensor product over independent registers with the same basis type. -/
def productDensity {ι : Type*} {k : ℕ} (ρ : Fin k → Matrix ι ι ℂ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun x y => ∏ i, ρ i (x i) (y i)

@[simp] theorem productDensity_apply {ι : Type*} {k : ℕ} (ρ : Fin k → Matrix ι ι ℂ)
    (x y : Fin k → ι) :
    productDensity ρ x y = ∏ i, ρ i (x i) (y i) := by
  rfl

/-- Finite tensor products of positive semidefinite matrices are positive semidefinite. -/
theorem posSemidef_productDensity {ι : Type*} [Finite ι] :
    ∀ {k : ℕ} (A : Fin k → Matrix ι ι ℂ),
      (∀ i, (A i).PosSemidef) → (productDensity A).PosSemidef
  | 0, A, _ => by
    have heq : productDensity A = 1 := by
      ext x y
      simp [Subsingleton.elim x y, productDensity_apply, Matrix.one_apply]
    rw [heq]
    exact Matrix.PosSemidef.one
  | k + 1, A, hA => by
    cases nonempty_fintype ι
    let e := (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).symm
    have ht := ((hA 0).kronecker (posSemidef_productDensity (fun i => A i.succ)
      (fun i => hA i.succ))).submatrix e
    convert ht using 1
    ext x y
    simp [productDensity_apply, Fin.prod_univ_succ, Fin.tail, e]

/-- Tensor products of finite tuples of density matrices are density matrices. -/
theorem isDensityMatrix_productDensity {ι : Type*} [Fintype ι] {k : ℕ}
    (ρ : Fin k → Matrix ι ι ℂ) (hρ : ∀ i, IsDensityMatrix (ρ i)) :
    IsDensityMatrix (productDensity ρ) := by
  induction k with
  | zero =>
    classical
    convert isDensityMatrix_invCard_smul_one (ι := Fin 0 → ι)
    ext x y
    simp [Subsingleton.elim x y]
  | succ k ih =>
    convert ((hρ 0).kronecker (ih (fun i => ρ i.succ) fun i => hρ i.succ)).submatrix_equiv
      (Fin.consEquiv fun _ => ι).symm using 1
    ext x y
    simp [Fin.prod_univ_succ, Fin.tail]

end Cslib.Quantum
