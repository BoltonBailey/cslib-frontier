/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Crypto.Computational.Lattice.BDD
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPFromBDD
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-!
# Exact Scaled Integer Dual-Lattice Basis and Scaling Transport

For a full-rank integer lattice `intLattice B` (`B : Matrix (Fin n) (Fin n) ℤ`, `B.det ≠ 0`),
the inner-product dual `(intLattice B)*` is spanned by the columns of the rational matrix
`(matR B)⁻¹ᵀ`. Scaling by `B.det` yields the exact integer matrix `scaledDualBasis B = B.adjugateᵀ`,
whose columns span `intLattice (scaledDualBasis B) = (B.det : ℝ) • (intLattice B)*` with
determinant `B.det ^ (n - 1)`, and whose dual recovers `(B.det : ℝ)⁻¹ • intLattice B`.

This scaling bridge lets integer-basis `BDD`, `GapSVP`, `SVP`, and discrete-Gaussian modules
operate directly on `(intLattice B)*` (and via the double-dual bridge back onto `intLattice B`),
together with native multi-tape Turing-machine `ComputableInPolyTime` routines computing `B.det`,
`B.adjugateᵀ`, and scaled `BDDInput` instances.

## Main definitions

* `Cslib.Crypto.scaledDualBasis`: exact integer scaled dual basis `B.adjugateᵀ`.
* `Cslib.Crypto.scaledDualEquiv`: additive isomorphism `(intLattice B)* ≃+ intLattice B.adjugateᵀ`
  given by scaling by `B.det`.
* `Cslib.Crypto.dualScaledDualEquiv`: double-dual additive isomorphism
  `intLattice B ≃+ (intLattice B.adjugateᵀ)*` given by scaling by `(B.det : ℝ)⁻¹`.
* `Cslib.Crypto.detIntTable`: executable integer matrix determinant on `IntTable`.
* `Cslib.Crypto.scaledDualIntTable`: executable integer scaled dual basis `B.adjugateᵀ` on
  `IntTable`.
* `Cslib.Crypto.scaleBDDInputToDual`: executable transformation mapping a `BDDInput` on
  `(B, t, d²)` to `(B.adjugateᵀ, det B • t, (det B)² * d²)`.

## Main results

* `Cslib.Crypto.det_scaledDualBasis`, `Cslib.Crypto.det_scaledDualBasis_ne_zero`,
  `Cslib.Crypto.matR_scaledDualBasis`, `Cslib.Crypto.inv_matR_scaledDualBasis`,
  `Cslib.Crypto.toVecℤ_scaledDualBasis_mulVec`,
  `Cslib.Crypto.intLattice_scaledDualBasis_eq`, `Cslib.Crypto.dual_intLattice_scaledDualBasis_eq`,
  `Cslib.Crypto.mem_intLattice_scaledDualBasis_iff`,
  `Cslib.Crypto.mem_dual_intLattice_scaledDualBasis_iff`: algebraic and lattice identities for
  `scaledDualBasis` and its dual.
* `Cslib.Crypto.minimum_intLattice_scaledDualBasis`,
  `Cslib.Crypto.minimum_dual_intLattice_scaledDualBasis`,
  `Cslib.Crypto.covolume_intLattice_scaledDualBasis`,
  `Cslib.Crypto.covolume_dual_intLattice_scaledDualBasis`: first-minimum and covolume scaling laws.
* `Cslib.Crypto.gaussianMass_intLattice_scaledDualBasis`,
  `Cslib.Crypto.gaussianMass_dual_intLattice_scaledDualBasis`,
* `Cslib.Crypto.smoothingParameter_intLattice_scaledDualBasis`,
  `Cslib.Crypto.smoothingParameter_dual_intLattice_scaledDualBasis`,
  `Cslib.Crypto.half_lt_smoothingParameter_intLattice`,
  `Cslib.Crypto.discreteGaussian_map_scaledDualEquiv`,
  `Cslib.Crypto.discreteGaussian_map_scaledDualEquiv_symm`,
  `Cslib.Crypto.discreteGaussian_map_dualScaledDualEquiv`,
  `Cslib.Crypto.discreteGaussian_map_dualScaledDualEquiv_symm`,
  `Cslib.Crypto.closeTo_map_scaledDualEquiv_symm_iff`,
  `Cslib.Crypto.closeTo_map_dualScaledDualEquiv_symm_iff`: Gaussian mass, smoothing-parameter,
  discrete-Gaussian pushforward, and `CloseTo` transport.
* `Cslib.Crypto.bdd_isSolution_scaledDual_iff`, `Cslib.Crypto.bdd_isSolution_dual_scaledDual_iff`,
  `Cslib.Crypto.bdd_isValidInstance_scaledDual_iff`,
  `Cslib.Crypto.bdd_isValidInstance_dual_scaledDual_iff`,
  `Cslib.Crypto.svp_isSolution_scaledDual_iff`, `Cslib.Crypto.gapSVP_isYes_scaledDual_iff`,
  `Cslib.Crypto.gapSVP_isNo_scaledDual_iff`, `Cslib.Crypto.gapSVP_isCorrect_scaledDual_iff`:
  `BDD`, `SVP`, and `GapSVP` scaling equivalences.
* `Cslib.Crypto.detIntTable_of_entry`, `Cslib.Crypto.detIntTable_ofMatrix`,
  `Cslib.Crypto.scaledDualIntTable_wellFormed`, `Cslib.Crypto.scaledDualIntTable_of_entry`,
  `Cslib.Crypto.scaledDualIntTable_ofMatrix`, `Cslib.Crypto.scaleBDDInputToDual_ofMatrix`,
  `Cslib.Crypto.bdd_isSolution_scaleBDDInputToDual_iff`,
  `Cslib.Crypto.bdd_isValidInstance_scaleBDDInputToDual_iff`,
  `Cslib.Crypto.computableInPolyTime_detIntTable`,
  `Cslib.Crypto.computableInPolyTime_scaledDualIntTable`,
  `Cslib.Crypto.computableInPolyTime_scaleBDDInputToDual`: exact soundness and native multi-tape
  Turing-machine `ComputableInPolyTime` certificates.

## Implementation notes

Because `Cslib.Crypto.scaledDualEquiv` and `Cslib.Crypto.dualScaledDualEquiv` are not `@[expose]`,
their underlying vectors are exposed through the `@[simp]` coercion interface lemmas
`Cslib.Crypto.coe_scaledDualEquiv_apply`, `Cslib.Crypto.coe_scaledDualEquiv_symm_apply`,
`Cslib.Crypto.coe_dualScaledDualEquiv_apply`, and `Cslib.Crypto.coe_dualScaledDualEquiv_symm_apply`.

## References

Cited as general background on lattice dual scaling in worst-case to average-case reductions (this
module is an independent finite-parameter formulation and claims no specific theorem-level
correspondence):

* [D. Micciancio and O. Regev, *Worst-Case to Average-Case Reductions Based on Gaussian
  Measures*][MicciancioRegev2007]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability
open Cslib.Circuits.Rational Module ZLattice
open Cslib.ForMathlib.ZLattice (smulSubmoduleEquiv gaussianMass_smul_eq
  discreteGaussian_map_smul_eq discreteGaussian_map_symm_smul_eq)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped _root_.Matrix BigOperators ENNReal Pointwise RealInnerProductSpace IntTable BDDInput

/-! ### 1. Exact Scaled Dual-Lattice Basis & Double-Dual Equivalence -/

section Algebraic

variable {n : ℕ}

/-- Exact integer scaled dual basis `B.adjugateᵀ` of a square integer matrix `B`. When
`B.det ≠ 0`, it equals `det(B) · (B⁻¹)ᵀ` over `ℝ` (or `ℚ`), and its columns generate
`(B.det : ℝ) • (intLattice B)*`. -/
@[expose] def scaledDualBasis (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  B.adjugateᵀ

/-- The determinant of `scaledDualBasis B` equals `B.det ^ (n - 1)` (in particular `1` at
`n = 0` and `n = 1`). -/
theorem det_scaledDualBasis (B : Matrix (Fin n) (Fin n) ℤ) :
    (scaledDualBasis B).det = B.det ^ (n - 1) := by
  rw [scaledDualBasis, Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin]

/-- A full-rank integer matrix has a full-rank scaled dual basis. -/
theorem det_scaledDualBasis_ne_zero {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    (scaledDualBasis B).det ≠ 0 :=
  det_scaledDualBasis B ▸ pow_ne_zero (n - 1) hB

/-- Over `ℝ`, the scaled dual basis equals `B.det • (matR B)⁻¹ᵀ`. -/
theorem matR_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    matR (scaledDualBasis B) = (B.det : ℝ) • (matR B)⁻¹ᵀ := by
  have hadj : (matR B).adjugate = (B.det : ℝ) • (matR B)⁻¹ := by
    calc
      (matR B).adjugate = ((matR B)⁻¹ * matR B) * (matR B).adjugate := by
        rw [matR_inv_mul hB, Matrix.one_mul]
      _ = (matR B)⁻¹ * (matR B * (matR B).adjugate) := Matrix.mul_assoc _ _ _
      _ = (B.det : ℝ) • (matR B)⁻¹ := by
        rw [Matrix.mul_adjugate, show (matR B).det = (B.det : ℝ) from
          ((Int.castRingHom ℝ).map_det B).symm, Matrix.mul_smul, Matrix.mul_one]
  have hmap : matR (scaledDualBasis B) = (matR B).adjugateᵀ := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i)
      ((Int.castRingHom ℝ).map_adjugate B)
    simpa [scaledDualBasis, matR] using h
  rw [hmap, hadj, Matrix.transpose_smul]

/-- Over `ℝ`, the inverse of `matR (scaledDualBasis B)` equals `(B.det : ℝ)⁻¹ • (matR B)ᵀ`. -/
theorem inv_matR_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    (matR (scaledDualBasis B))⁻¹ = (B.det : ℝ)⁻¹ • (matR B)ᵀ :=
  Matrix.inv_eq_right_inv <| by
    rw [matR_scaledDualBasis hB, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (Int.cast_ne_zero.mpr hB), one_smul, ← Matrix.transpose_mul,
      matR_mul_inv hB, Matrix.transpose_one]

/-- Integer combinations `scaledDualBasis B *ᵥ c` embed into `EuclideanSpace ℝ (Fin n)` as
`(B.det : ℝ) • ((matR B)⁻¹ᵀ *ᵥ c)` with the exact same coordinate vector `c`. -/
theorem toVecℤ_scaledDualBasis_mulVec {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (c : Fin n → ℤ) :
    toVecℤ (scaledDualBasis B *ᵥ c) =
      (B.det : ℝ) • WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ)) := by
  ext i
  have h := congrFun (ofLp_toVecℤ_mulVec (scaledDualBasis B) c) i
  rw [matR_scaledDualBasis hB, Matrix.smul_mulVec] at h
  exact h

/-- `intLattice (scaledDualBasis B)` is the exact `B.det`-scaling of the inner-product dual
lattice `(intLattice B)*`. -/
theorem intLattice_scaledDualBasis_eq {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    intLattice (scaledDualBasis B) =
      (B.det : ℝ) •
        LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) := by
  ext x
  rw [mem_intLattice_iff, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 ((matR B)⁻¹ᵀ *ᵥ fun j => (c j : ℝ)),
      (mem_dual_intLattice_iff hB _).2 ⟨c, rfl⟩, ?_⟩
    exact (toVecℤ_scaledDualBasis_mulVec hB c).symm
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨c, hcw⟩ := (mem_dual_intLattice_iff hB w).1 hw
    refine ⟨c, ?_⟩
    change (B.det : ℝ) • w = toVecℤ (scaledDualBasis B *ᵥ c)
    rw [toVecℤ_scaledDualBasis_mulVec hB c]
    congr 1
    ext i
    exact congrFun hcw i

/-- Double-dual scaling bridge: the inner-product dual of `intLattice (scaledDualBasis B)` is
`(B.det : ℝ)⁻¹ • intLattice B`. -/
theorem dual_intLattice_scaledDualBasis_eq {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice (scaledDualBasis B)) =
      (B.det : ℝ)⁻¹ • intLattice B := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  rw [intLattice_scaledDualBasis_eq hB,
    ZLattice.dualSubmodule_smul _ (Int.cast_ne_zero.mpr hB),
    ZLattice.dualSubmodule_dualSubmodule]

/-- Membership characterization for `intLattice (scaledDualBasis B)` in terms of
`(intLattice B)*`. -/
theorem mem_intLattice_scaledDualBasis_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (w : EuclideanSpace ℝ (Fin n)) :
    w ∈ intLattice (scaledDualBasis B) ↔
      (B.det : ℝ)⁻¹ • w ∈
        LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) := by
  have hd : (B.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  rw [intLattice_scaledDualBasis_eq hB, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨u, hu, huw⟩ => by rwa [← huw, inv_smul_smul₀ hd],
    fun hw => ⟨(B.det : ℝ)⁻¹ • w, hw, smul_inv_smul₀ hd w⟩⟩

/-- Double-dual membership characterization: `v ∈ (intLattice (scaledDualBasis B))*` iff
`(B.det : ℝ) • v ∈ intLattice B`. -/
theorem mem_dual_intLattice_scaledDualBasis_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice (scaledDualBasis B)) ↔
      (B.det : ℝ) • v ∈ intLattice B := by
  have hd : (B.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  rw [dual_intLattice_scaledDualBasis_eq hB, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨u, hu, huv⟩ => by rwa [← huv, smul_inv_smul₀ hd],
    fun hv => ⟨(B.det : ℝ) • v, hv, inv_smul_smul₀ hd v⟩⟩

/-- Additive isomorphism `(intLattice B)* ≃+ intLattice (scaledDualBasis B)` multiplying by
`(B.det : ℝ)`. -/
noncomputable def scaledDualEquiv {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) ≃+
      intLattice (scaledDualBasis B) :=
  smulSubmoduleEquiv _ _ (Int.cast_ne_zero.mpr hB) (intLattice_scaledDualBasis_eq hB)

/-- Underlying vector of `scaledDualEquiv hB w`. -/
@[simp] theorem coe_scaledDualEquiv_apply {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (w : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :
    ((scaledDualEquiv hB w : intLattice (scaledDualBasis B)) : EuclideanSpace ℝ (Fin n)) =
      (B.det : ℝ) • (w : EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- Underlying vector of `(scaledDualEquiv hB).symm v`. -/
@[simp] theorem coe_scaledDualEquiv_symm_apply {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (v : intLattice (scaledDualBasis B)) :
    (((scaledDualEquiv hB).symm v :
        LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :
        EuclideanSpace ℝ (Fin n)) =
      (B.det : ℝ)⁻¹ • (v : EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- Double-dual additive isomorphism `intLattice B ≃+ (intLattice (scaledDualBasis B))*`
multiplying by `(B.det : ℝ)⁻¹`. -/
noncomputable def dualScaledDualEquiv {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    intLattice B ≃+
      LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice (scaledDualBasis B)) :=
  smulSubmoduleEquiv _ _ (inv_ne_zero (Int.cast_ne_zero.mpr hB))
    (dual_intLattice_scaledDualBasis_eq hB)

/-- Underlying vector of `dualScaledDualEquiv hB v`. -/
@[simp] theorem coe_dualScaledDualEquiv_apply {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (v : intLattice B) :
    ((dualScaledDualEquiv hB v :
        LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B))) : EuclideanSpace ℝ (Fin n)) =
      (B.det : ℝ)⁻¹ • (v : EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- Underlying vector of `(dualScaledDualEquiv hB).symm w`. -/
@[simp] theorem coe_dualScaledDualEquiv_symm_apply {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0)
    (w : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
      (intLattice (scaledDualBasis B))) :
    (((dualScaledDualEquiv hB).symm w : intLattice B) : EuclideanSpace ℝ (Fin n)) =
      (B.det : ℝ) • (w : EuclideanSpace ℝ (Fin n)) := by
  change ((B.det : ℝ)⁻¹)⁻¹ • (w : EuclideanSpace ℝ (Fin n)) = _
  rw [inv_inv]

end Algebraic

/-! ### 2. Metric, Gaussian, `CloseTo`, `BDD`, `SVP`, and `GapSVP` Scaling Transport -/

section Transport

variable {n : ℕ}

/-- First minimum scaling: `λ₁(intLattice (scaledDualBasis B)) = |det B| · λ₁((intLattice B)*)`. -/
theorem minimum_intLattice_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    ZLattice.minimum (intLattice (scaledDualBasis B)) =
      |(B.det : ℝ)| * ZLattice.minimum
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) := by
  rw [intLattice_scaledDualBasis_eq hB,
    ZLattice.minimum_smul _ (Int.cast_ne_zero.mpr hB)]

/-- Double-dual first minimum scaling:
`λ₁((intLattice (scaledDualBasis B))*) = |det B|⁻¹ · λ₁(intLattice B)`. -/
theorem minimum_dual_intLattice_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    ZLattice.minimum
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B))) =
      |(B.det : ℝ)|⁻¹ * ZLattice.minimum (intLattice B) := by
  rw [dual_intLattice_scaledDualBasis_eq hB,
    ZLattice.minimum_smul _ (inv_ne_zero (Int.cast_ne_zero.mpr hB)), abs_inv]

/-- Covolume of `intLattice (scaledDualBasis B)` equals `|det B| ^ (n - 1)`. -/
theorem covolume_intLattice_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    ZLattice.covolume (intLattice (scaledDualBasis B)) = |(B.det : ℝ)| ^ (n - 1) := by
  rw [covolume_intLattice (det_scaledDualBasis_ne_zero hB), det_scaledDualBasis,
    Int.cast_pow, abs_pow]

/-- Covolume of `(intLattice (scaledDualBasis B))*` equals `(|det B| ^ (n - 1))⁻¹`. -/
theorem covolume_dual_intLattice_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    ZLattice.covolume
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B))) =
      (|(B.det : ℝ)| ^ (n - 1))⁻¹ := by
  have : IsZLattice ℝ (intLattice (scaledDualBasis B)) :=
    isZLattice_intLattice (det_scaledDualBasis_ne_zero hB)
  rw [ZLattice.covolume_dualSubmodule, covolume_intLattice_scaledDualBasis hB]

/-- Shifted Gaussian mass scaling on `intLattice (scaledDualBasis B)` at width `|det B| * r` and
center `det B • c`. -/
theorem gaussianMass_intLattice_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (r : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    ZLattice.gaussianMass (intLattice (scaledDualBasis B)) (|(B.det : ℝ)| * r)
        ((B.det : ℝ) • c) =
      ZLattice.gaussianMass
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        r c :=
  gaussianMass_smul_eq _ _ (Int.cast_ne_zero.mpr hB) (scaledDualEquiv hB).toEquiv
    (coe_scaledDualEquiv_apply hB) r c

/-- Shifted Gaussian mass scaling on `(intLattice (scaledDualBasis B))*` at width `r / |det B|` and
center `(det B)⁻¹ • c`. -/
theorem gaussianMass_dual_intLattice_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (r : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    ZLattice.gaussianMass
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B)))
        (r / |(B.det : ℝ)|) ((B.det : ℝ)⁻¹ • c) =
      ZLattice.gaussianMass (intLattice B) r c := by
  rw [← inv_mul_eq_div, ← abs_inv]
  exact gaussianMass_smul_eq _ _ (inv_ne_zero (Int.cast_ne_zero.mpr hB))
    (dualScaledDualEquiv hB).toEquiv (coe_dualScaledDualEquiv_apply hB) r c

/-- Smoothing-parameter scaling:
`η_ε(intLattice (scaledDualBasis B)) = |det B| * η_ε((intLattice B)*)` for every `ε > 0`. -/
theorem smoothingParameter_intLattice_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ZLattice.smoothingParameter (intLattice (scaledDualBasis B)) ε =
      |(B.det : ℝ)| *
        ZLattice.smoothingParameter
          (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
          ε := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : DiscreteTopology
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
    ZLattice.discreteTopology_dualSubmodule _
  have : IsZLattice ℝ
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) :=
    ZLattice.isZLattice_dualSubmodule _
  rw [intLattice_scaledDualBasis_eq hB,
    ZLattice.smoothingParameter_smul _ (Int.cast_ne_zero.mpr hB) hε]

/-- Double-dual smoothing-parameter scaling:
`η_ε((intLattice (scaledDualBasis B))*) = |det B|⁻¹ * η_ε(intLattice B)` for `ε > 0`. -/
theorem smoothingParameter_dual_intLattice_scaledDualBasis {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ZLattice.smoothingParameter
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B)))
        ε =
      |(B.det : ℝ)|⁻¹ * ZLattice.smoothingParameter (intLattice B) ε := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  rw [dual_intLattice_scaledDualBasis_eq hB,
    ZLattice.smoothingParameter_smul _ (inv_ne_zero (Int.cast_ne_zero.mpr hB)) hε, abs_inv]

/-- Smoothing-parameter lower bound `(1 / 2 : ℝ) < η_ε(intLattice B)` for every full-rank integer
lattice in positive dimension and every `0 < ε ≤ 1 / 2`. -/
theorem half_lt_smoothingParameter_intLattice (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (1 / 2 : ℝ) < ZLattice.smoothingParameter (intLattice B) ε := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin] using hn)
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
  have : IsZLattice ℝ D := isZLattice_dualSubmodule (intLattice B)
  let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
  have he0_mem : e0 ∈ D := by
    refine (mem_dual_intLattice_iff hB e0).mpr ⟨fun j => B ⟨0, hn⟩ j, ?_⟩
    have hrow : (fun j : Fin n => (B ⟨0, hn⟩ j : ℝ)) = (matR B)ᵀ *ᵥ e0.ofLp := funext fun j => by
      simp [e0, Matrix.mulVec, dotProduct, matR, Pi.single_apply]
    have hinvT : (matR B)⁻¹ᵀ * (matR B)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, matR_mul_inv hB, Matrix.transpose_one]
    rw [hrow, Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Pi.single_apply]
  have hmin_le : ZLattice.minimum D ≤ 1 :=
    he0_norm ▸ minimum_le_norm he0_mem (norm_ne_zero_iff.mp (by linarith))
  have h4 : (4 : ℝ) ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog : (1 : ℝ) < Real.log (2 / ε) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hhalf : (1 / 2 : ℝ) < √(Real.log (2 / ε) / Real.pi) :=
    (Real.lt_sqrt (by norm_num)).mpr
      ((lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four]))
  have hsm := (div_le_iff₀ (minimum_pos (ne_bot D))).mp
    (ZLattice.sqrt_log_div_minimum_dual_le_smoothingParameter (intLattice B) hε0)
  nlinarith [smoothingParameter_nonneg (intLattice B) ε]

/-- Pushforward of the dual discrete Gaussian under `scaledDualEquiv` is the discrete Gaussian on
`intLattice (scaledDualBasis B)` at width `|det B| * r` and center `det B • c`. -/
theorem discreteGaussian_map_scaledDualEquiv {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    [DiscreteTopology
      ↥(LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))]
    {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin n)) :
    (ZLattice.discreteGaussian
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        r hr c).map (scaledDualEquiv hB) =
      ZLattice.discreteGaussian (intLattice (scaledDualBasis B))
        (|(B.det : ℝ)| * r) (mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) hr)
        ((B.det : ℝ) • c) :=
  discreteGaussian_map_smul_eq _ _ (Int.cast_ne_zero.mpr hB) (scaledDualEquiv hB).toEquiv
    (coe_scaledDualEquiv_apply hB) hr c

/-- Pulling back a discrete Gaussian on `intLattice (scaledDualBasis B)` at width `|det B| * r`
along `(scaledDualEquiv hB).symm` recovers `discreteGaussian (intLattice B)* r c`. -/
theorem discreteGaussian_map_scaledDualEquiv_symm {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    [DiscreteTopology
      ↥(LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))]
    {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin n)) :
    (ZLattice.discreteGaussian (intLattice (scaledDualBasis B))
        (|(B.det : ℝ)| * r) (mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) hr)
        ((B.det : ℝ) • c)).map (scaledDualEquiv hB).symm =
      ZLattice.discreteGaussian
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        r hr c :=
  discreteGaussian_map_symm_smul_eq _ _ (Int.cast_ne_zero.mpr hB) (scaledDualEquiv hB).toEquiv
    (coe_scaledDualEquiv_apply hB) hr c

/-- Pushforward of `discreteGaussian (intLattice B) r c` under `dualScaledDualEquiv` is the
discrete Gaussian on `(intLattice (scaledDualBasis B))*` at width `r / |det B|` and center
`(det B)⁻¹ • c`. -/
theorem discreteGaussian_map_dualScaledDualEquiv {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    [DiscreteTopology
      ↥(LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice (scaledDualBasis B)))]
    {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin n)) :
    (ZLattice.discreteGaussian (intLattice B) r hr c).map (dualScaledDualEquiv hB) =
      ZLattice.discreteGaussian
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B)))
        (r / |(B.det : ℝ)|) (div_pos hr (abs_pos.mpr (Int.cast_ne_zero.mpr hB)))
        ((B.det : ℝ)⁻¹ • c) := by
  convert discreteGaussian_map_smul_eq _ _ (inv_ne_zero (Int.cast_ne_zero.mpr hB))
    (dualScaledDualEquiv hB).toEquiv (coe_dualScaledDualEquiv_apply hB) hr c using 2
  rw [abs_inv, inv_mul_eq_div]

/-- Pulling back a discrete Gaussian on `(intLattice (scaledDualBasis B))*` at width `r / |det B|`
along `(dualScaledDualEquiv hB).symm` recovers `discreteGaussian (intLattice B) r c`. -/
theorem discreteGaussian_map_dualScaledDualEquiv_symm {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0)
    [DiscreteTopology
      ↥(LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice (scaledDualBasis B)))]
    {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin n)) :
    (ZLattice.discreteGaussian
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B)))
        (r / |(B.det : ℝ)|) (div_pos hr (abs_pos.mpr (Int.cast_ne_zero.mpr hB)))
        ((B.det : ℝ)⁻¹ • c)).map (dualScaledDualEquiv hB).symm =
      ZLattice.discreteGaussian (intLattice B) r hr c := by
  convert discreteGaussian_map_symm_smul_eq _ _ (inv_ne_zero (Int.cast_ne_zero.mpr hB))
    (dualScaledDualEquiv hB).toEquiv (coe_dualScaledDualEquiv_apply hB) hr c using 3
  · rfl
  · rw [abs_inv, inv_mul_eq_div]

private theorem closeTo_map_symm_iff {α β : Type*} (e : α ≃ β) {μ : PMF β} {ν : PMF α}
    {ε : ℝ≥0∞} :
    CloseTo (μ.map e.symm) ν ε ↔ CloseTo μ (ν.map e) ε := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [PMF.map_comp, Equiv.self_comp_symm, PMF.map_id] using h.map e
  · simpa only [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id] using h.map e.symm

/-- Statistical-closeness transport for an approximate sampler `μ` on
`intLattice (scaledDualBasis B)` at width `|det B| * r` vs. `(intLattice B)*` at width `r`. -/
theorem closeTo_map_scaledDualEquiv_symm_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    [DiscreteTopology
      ↥(LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))]
    (μ : PMF (intLattice (scaledDualBasis B))) {r : ℝ} (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin n)) (ε : ℝ≥0∞) :
    CloseTo (μ.map (scaledDualEquiv hB).symm)
        (ZLattice.discreteGaussian
          (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
          r hr c)
        ε ↔
      CloseTo μ
        (ZLattice.discreteGaussian (intLattice (scaledDualBasis B))
          (|(B.det : ℝ)| * r) (mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hB)) hr)
          ((B.det : ℝ) • c))
        ε := by
  rw [← discreteGaussian_map_scaledDualEquiv hB hr c]
  exact closeTo_map_symm_iff (scaledDualEquiv hB).toEquiv

/-- Double-dual statistical-closeness transport for an approximate sampler `μ` on
`(intLattice (scaledDualBasis B))*` at width `r / |det B|` vs. `intLattice B` at width `r`. -/
theorem closeTo_map_dualScaledDualEquiv_symm_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    [DiscreteTopology
      ↥(LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice (scaledDualBasis B)))]
    (μ : PMF
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
        (intLattice (scaledDualBasis B))))
    {r : ℝ} (hr : 0 < r) (c : EuclideanSpace ℝ (Fin n)) (ε : ℝ≥0∞) :
    CloseTo (μ.map (dualScaledDualEquiv hB).symm)
        (ZLattice.discreteGaussian (intLattice B) r hr c) ε ↔
      CloseTo μ
        (ZLattice.discreteGaussian
          (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
            (intLattice (scaledDualBasis B)))
          (r / |(B.det : ℝ)|) (div_pos hr (abs_pos.mpr (Int.cast_ne_zero.mpr hB)))
          ((B.det : ℝ)⁻¹ • c))
        ε := by
  rw [← discreteGaussian_map_dualScaledDualEquiv hB hr c]
  exact closeTo_map_symm_iff (dualScaledDualEquiv hB).toEquiv

/-- `BDD.IsSolution` transport between `(intLattice B)*` and `intLattice (scaledDualBasis B)`. -/
theorem bdd_isSolution_scaledDual_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (d : ℝ) (t w : EuclideanSpace ℝ (Fin n)) :
    BDD.IsSolution (intLattice (scaledDualBasis B)) (|(B.det : ℝ)| * d)
        ((B.det : ℝ) • t) ((B.det : ℝ) • w) ↔
      BDD.IsSolution
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        d t w := by
  rw [intLattice_scaledDualBasis_eq hB]
  exact BDD.isSolution_smul_iff _ (Int.cast_ne_zero.mpr hB) d t w

/-- Double-dual `BDD.IsSolution` transport between `intLattice B` and
`(intLattice (scaledDualBasis B))*`. -/
theorem bdd_isSolution_dual_scaledDual_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (d : ℝ) (t v : EuclideanSpace ℝ (Fin n)) :
    BDD.IsSolution
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B)))
        (d / |(B.det : ℝ)|) ((B.det : ℝ)⁻¹ • t) ((B.det : ℝ)⁻¹ • v) ↔
      BDD.IsSolution (intLattice B) d t v := by
  rw [dual_intLattice_scaledDualBasis_eq hB, ← inv_mul_eq_div, ← abs_inv]
  exact BDD.isSolution_smul_iff _ (inv_ne_zero (Int.cast_ne_zero.mpr hB)) d t v

/-- `BDD.IsValidInstance` transport between `(intLattice B)*` and
`intLattice (scaledDualBasis B)`. -/
theorem bdd_isValidInstance_scaledDual_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (d : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    BDD.IsValidInstance (intLattice (scaledDualBasis B)) (|(B.det : ℝ)| * d) ((B.det : ℝ) • t) ↔
      BDD.IsValidInstance
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        d t := by
  rw [intLattice_scaledDualBasis_eq hB]
  exact BDD.isValidInstance_smul_iff _ (Int.cast_ne_zero.mpr hB) d t

/-- Double-dual `BDD.IsValidInstance` transport between `intLattice B` and
`(intLattice (scaledDualBasis B))*`. -/
theorem bdd_isValidInstance_dual_scaledDual_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (d : ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    BDD.IsValidInstance
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
          (intLattice (scaledDualBasis B)))
        (d / |(B.det : ℝ)|) ((B.det : ℝ)⁻¹ • t) ↔
      BDD.IsValidInstance (intLattice B) d t := by
  rw [dual_intLattice_scaledDualBasis_eq hB, ← inv_mul_eq_div, ← abs_inv]
  exact BDD.isValidInstance_smul_iff _ (inv_ne_zero (Int.cast_ne_zero.mpr hB)) d t

/-- Search `SVP_γ` transport between `(intLattice B)*` and `intLattice (scaledDualBasis B)`. -/
theorem svp_isSolution_scaledDual_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (γ : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    SVP.IsSolution γ (intLattice (scaledDualBasis B)) ((B.det : ℝ) • w) ↔
      SVP.IsSolution γ
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        w := by
  have hd : (B.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hmem : (B.det : ℝ) • w ∈ intLattice (scaledDualBasis B) ↔
      w ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B) :=
    (mem_intLattice_scaledDualBasis_iff hB _).trans (by rw [inv_smul_smul₀ hd])
  have hne : (B.det : ℝ) • w ≠ 0 ↔ w ≠ 0 := smul_ne_zero_iff.trans (and_iff_right hd)
  have hnorm : ‖(B.det : ℝ) • w‖ ≤ γ * ZLattice.minimum (intLattice (scaledDualBasis B)) ↔
      ‖w‖ ≤ γ * ZLattice.minimum
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) := by
    rw [minimum_intLattice_scaledDualBasis hB, norm_smul, Real.norm_eq_abs, mul_left_comm,
      mul_le_mul_iff_right₀ (abs_pos.mpr hd)]
  exact ⟨fun h => ⟨hmem.mp h.mem, hne.mp h.ne_zero, hnorm.mp h.norm_le⟩,
    fun h => ⟨hmem.mpr h.mem, hne.mpr h.ne_zero, hnorm.mpr h.norm_le⟩⟩

/-- `GapSVP.IsYes` scaling between `(intLattice B)*` and `intLattice (scaledDualBasis B)`. -/
theorem gapSVP_isYes_scaledDual_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (d : ℝ) :
    GapSVP.IsYes (intLattice (scaledDualBasis B)) (|(B.det : ℝ)| * d) ↔
      GapSVP.IsYes
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        d := by
  unfold GapSVP.IsYes
  rw [minimum_intLattice_scaledDualBasis hB,
    mul_le_mul_iff_right₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hB))]

/-- `GapSVP.IsNo` scaling between `(intLattice B)*` and `intLattice (scaledDualBasis B)`. -/
theorem gapSVP_isNo_scaledDual_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (γ d : ℝ) :
    GapSVP.IsNo γ (intLattice (scaledDualBasis B)) (|(B.det : ℝ)| * d) ↔
      GapSVP.IsNo γ
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        d := by
  unfold GapSVP.IsNo
  rw [minimum_intLattice_scaledDualBasis hB, mul_left_comm,
    mul_lt_mul_iff_right₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hB))]

/-- `GapSVP.IsCorrect` scaling between `(intLattice B)*` and `intLattice (scaledDualBasis B)`. -/
theorem gapSVP_isCorrect_scaledDual_iff {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0)
    (γ d : ℝ) (b : Bool) :
    GapSVP.IsCorrect γ (intLattice (scaledDualBasis B)) (|(B.det : ℝ)| * d) b ↔
      GapSVP.IsCorrect γ
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        d b := by
  unfold GapSVP.IsCorrect
  rw [gapSVP_isYes_scaledDual_iff hB d, gapSVP_isNo_scaledDual_iff hB γ d]

end Transport

/-! ### 3. Executable Determinant, Scaled Dual Basis, `BDDInput` Scaling, and Polytime -/

section Executable

/-- Executable division-free integer determinant on an `IntTable` (squared to `T.numRows`),
reusing the certified Bird-stage algorithm `Cslib.Circuits.Rational.detRows`. -/
def detIntTable (T : IntTable) : ℤ :=
  detRows (tabulateTable T.numRows T.numRows (rowEntry T.rows))

/-- Executable integer scaled dual basis `B.adjugateᵀ` on an `IntTable` (squared to
`T.numRows`), computing entry `(i, j)` as the determinant of `B` with row `i` replaced by the
`j`-th standard basis vector. -/
def scaledDualIntTable (T : IntTable) : IntTable :=
  RowTable.tabulate T.numRows T.numRows fun i j =>
    detRows (tabulateTable T.numRows T.numRows fun r c =>
      if r = i then if c = j then 1 else 0 else rowEntry T.rows r c)

/-- Scale a `BDDInput` `(κ, B, t, d²)` to the dual integer basis instance
`(κ, B.adjugateᵀ, det B • t, (det B)² * d²)`. -/
@[expose] def scaleBDDInputToDual (inp : BDDInput) : BDDInput :=
  let d := detIntTable inp.basisB
  { secParam := inp.secParam
    basisB := scaledDualIntTable inp.basisB
    target := inp.target.map fun q => (d : ℚ) * q
    distSq := (d : ℚ) ^ 2 * inp.distSq }

/-- Exactness of `detIntTable T` on any table agreeing with `B : Matrix (Fin n) (Fin n) ℤ` on
`Fin n × Fin n` with `T.numRows = n`. -/
theorem detIntTable_of_entry {n : ℕ} {T : IntTable} (hr : T.numRows = n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : ∀ i j : Fin n, T.entry i.val j.val = B i j) :
    detIntTable T = B.det := by
  unfold detIntTable
  refine detRows_eq_det_of_rowEntry B (by simp [hr]) fun i j => ?_
  rw [rowEntry_tabulateTable_of_lt _ (hr ▸ i.isLt) (hr ▸ j.isLt)]
  exact hB i j

/-- Exact determinant on `RowTable.ofMatrix B`, including `n = 0` and `n = 1`. -/
@[simp] theorem detIntTable_ofMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    detIntTable (RowTable.ofMatrix B) = B.det :=
  detIntTable_of_entry rfl fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt

/-- `scaledDualIntTable T` is unconditionally a well-formed table. -/
theorem scaledDualIntTable_wellFormed (T : IntTable) : (scaledDualIntTable T).WellFormed :=
  RowTable.wellFormed_tabulate _ _ _

/-- Exactness of `scaledDualIntTable T` on any table agreeing with `B : Matrix (Fin n) (Fin n) ℤ`
on `Fin n × Fin n` with `T.numRows = n`. -/
theorem scaledDualIntTable_of_entry {n : ℕ} {T : IntTable} (hr : T.numRows = n)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : ∀ i j : Fin n, T.entry i.val j.val = B i j) :
    scaledDualIntTable T = RowTable.ofMatrix (scaledDualBasis B) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq (scaledDualIntTable_wellFormed T)
    (RowTable.wellFormed_ofMatrix _) hr hr fun i hi j hj => ?_
  have hi_n : i < n := hr ▸ hi
  have hj_n : j < n := hr ▸ hj
  have hi' : i < T.numRows := hi
  have hj' : j < T.numRows := hj
  have h1 : (scaledDualIntTable T).entry i j =
      detRows (tabulateTable T.numRows T.numRows fun r c =>
        if r = i then if c = j then 1 else 0 else rowEntry T.rows r c) :=
    RowTable.entry_tabulate_of_lt _ hi' hj'
  have h2 : (RowTable.ofMatrix (scaledDualBasis B)).entry i j =
      (scaledDualBasis B) ⟨i, hi_n⟩ ⟨j, hj_n⟩ :=
    RowTable.entry_ofMatrix_of_lt _ hi_n hj_n
  rw [h1, h2, scaledDualBasis, Matrix.transpose_apply, Matrix.adjugate_apply]
  refine detRows_eq_det_of_rowEntry _ (by simp [hr]) fun r c => ?_
  rw [rowEntry_tabulateTable_of_lt _ (hr ▸ r.isLt) (hr ▸ c.isLt)]
  by_cases hri : r.val = i
  · have hr' : r = ⟨i, hi_n⟩ := Fin.ext hri
    subst hr'
    simp only [↓reduceIte, Matrix.updateRow_self]
    by_cases hcj : c.val = j
    · have hc' : c = ⟨j, hj_n⟩ := Fin.ext hcj
      subst hc'
      simp
    · have hc' : c ≠ ⟨j, hj_n⟩ := fun h => hcj (congrArg Fin.val h)
      simp [hcj, Pi.single_eq_of_ne hc']
  · have hr' : r ≠ ⟨i, hi_n⟩ := fun h => hri (congrArg Fin.val h)
    simp only [hri, ↓reduceIte, Matrix.updateRow_ne hr']
    exact hB r c

/-- Exactness of `scaledDualIntTable` on `RowTable.ofMatrix B`, including `n = 0` and `n = 1`. -/
@[simp] theorem scaledDualIntTable_ofMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    scaledDualIntTable (RowTable.ofMatrix B) = RowTable.ofMatrix (scaledDualBasis B) :=
  scaledDualIntTable_of_entry rfl fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt

/-- Exact output of `scaleBDDInputToDual` on a matrix-backed `BDDInput`. -/
theorem scaleBDDInputToDual_ofMatrix {n : ℕ} (κ : ℕ) (B : Matrix (Fin n) (Fin n) ℤ)
    (target : List ℚ) (distSq : ℚ) :
    scaleBDDInputToDual ⟨κ, RowTable.ofMatrix B, target, distSq⟩ =
      ⟨κ, RowTable.ofMatrix (scaledDualBasis B),
        target.map fun q => (B.det : ℚ) * q, (B.det : ℚ) ^ 2 * distSq⟩ := by
  simp [scaleBDDInputToDual]

private theorem scaleBDDInput_target_distSq {n : ℕ} (κ : ℕ) (B : Matrix (Fin n) (Fin n) ℤ)
    (target : List ℚ) (distSq : ℚ) :
    let scaled := scaleBDDInputToDual ⟨κ, RowTable.ofMatrix B, target, distSq⟩
    (WithLp.toLp 2 fun i : Fin n => (scaled.target.getD i.val 0 : ℝ)) =
        (B.det : ℝ) • WithLp.toLp 2 (fun i : Fin n => (target.getD i.val 0 : ℝ)) ∧
      Real.sqrt (scaled.distSq : ℝ) = |(B.det : ℝ)| * Real.sqrt (distSq : ℝ) := by
  intro scaled
  refine ⟨?_, ?_⟩
  · ext i
    change ((scaled.target.getD i.val 0 : ℚ) : ℝ) = (B.det : ℝ) * (target.getD i.val 0 : ℝ)
    simp only [scaled, scaleBDDInputToDual_ofMatrix]
    by_cases hi : i.val < target.length
    · have hi' : i.val < (target.map fun q => (B.det : ℚ) * q).length := by simpa using hi
      rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getD_eq_getElem _ _ hi,
        Rat.cast_mul, Rat.cast_intCast]
    · have hi' : (target.map fun q => (B.det : ℚ) * q).length ≤ i.val := by
        simpa using not_lt.mp hi
      rw [List.getD_eq_default _ _ hi', List.getD_eq_default _ _ (not_lt.mp hi)]
      simp
  · simp only [scaled, scaleBDDInputToDual_ofMatrix, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_intCast]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Soundness of `scaleBDDInputToDual`: a vector `wVec` solves the scaled `BDD` instance on
`intLattice (scaledDualBasis B)` iff `(B.det : ℝ)⁻¹ • wVec` solves `BDD` on `(intLattice B)*`
at the original target and radius. -/
theorem bdd_isSolution_scaleBDDInputToDual_iff {n : ℕ} (κ : ℕ)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (target : List ℚ) (distSq : ℚ)
    (w : List ℤ) :
    let inp : BDDInput := ⟨κ, RowTable.ofMatrix B, target, distSq⟩
    let scaled := scaleBDDInputToDual inp
    let tVec : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)
    let tScaled : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n => (scaled.target.getD i.val 0 : ℝ)
    let wVec : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n => (w.getD i.val 0 : ℝ)
    BDD.IsSolution (intLattice (scaledDualBasis B)) (Real.sqrt (scaled.distSq : ℝ))
        tScaled wVec ↔
      BDD.IsSolution
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (Real.sqrt (distSq : ℝ)) tVec ((B.det : ℝ)⁻¹ • wVec) := by
  intro inp scaled tVec tScaled wVec
  obtain ⟨ht, hdist⟩ := scaleBDDInput_target_distSq κ B target distSq
  have hw : wVec = (B.det : ℝ) • ((B.det : ℝ)⁻¹ • wVec) :=
    (smul_inv_smul₀ (Int.cast_ne_zero.mpr hB) wVec).symm
  dsimp only [tScaled, scaled, inp]
  rw [hdist, ht]
  conv_lhs => rw [hw]
  exact bdd_isSolution_scaledDual_iff hB (Real.sqrt (distSq : ℝ)) tVec ((B.det : ℝ)⁻¹ • wVec)

/-- Valid-instance equivalence under `scaleBDDInputToDual`. -/
theorem bdd_isValidInstance_scaleBDDInputToDual_iff {n : ℕ} (κ : ℕ)
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) (target : List ℚ) (distSq : ℚ) :
    let inp : BDDInput := ⟨κ, RowTable.ofMatrix B, target, distSq⟩
    let scaled := scaleBDDInputToDual inp
    let tVec : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)
    let tScaled : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n => (scaled.target.getD i.val 0 : ℝ)
    BDD.IsValidInstance (intLattice (scaledDualBasis B)) (Real.sqrt (scaled.distSq : ℝ))
        tScaled ↔
      BDD.IsValidInstance
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (Real.sqrt (distSq : ℝ)) tVec := by
  intro inp scaled tVec tScaled
  obtain ⟨ht, hdist⟩ := scaleBDDInput_target_distSq κ B target distSq
  dsimp only [tScaled, scaled, inp]
  rw [hdist, ht]
  exact bdd_isValidInstance_scaledDual_iff hB (Real.sqrt (distSq : ℝ)) tVec

section PolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc BDDInput.enc

/-- `detIntTable` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_detIntTable :
    ComputableInPolyTime detIntTable IntTable.enc encIntBin := by
  unfold detIntTable
  have htab : ComputableInPolyTime
      (fun T : IntTable => tabulateTable T.numRows T.numRows (rowEntry T.rows))
      IntTable.enc encIntTable :=
    computableInPolyTime_tabulateTable (by fun_prop) (by fun_prop) (by fun_prop)
  exact detRows_polytime.comp htab

/-- `scaledDualIntTable` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_scaledDualIntTable :
    ComputableInPolyTime scaledDualIntTable IntTable.enc IntTable.enc := by
  have hinner : ComputableInPolyTime
      (fun p : TableIndex IntTable =>
        tabulateTable p.ctx.numRows p.ctx.numRows fun r c =>
          if r = p.row then if c = p.col then 1 else 0 else rowEntry p.ctx.rows r c)
      (encTableIndex IntTable.enc) encIntTable :=
    computableInPolyTime_tabulateTable (by fun_prop) (by fun_prop) (by polytime)
  have hent : ComputableInPolyTime
      (fun p : TableIndex IntTable =>
        detRows (tabulateTable p.ctx.numRows p.ctx.numRows fun r c =>
          if r = p.row then if c = p.col then 1 else 0 else rowEntry p.ctx.rows r c))
      (encTableIndex IntTable.enc) encIntBin :=
    detRows_polytime.comp hinner
  have hrows : ComputableInPolyTime
      (fun T : IntTable =>
        (RowTable.tabulate T.numRows T.numRows fun i j =>
          detRows (tabulateTable T.numRows T.numRows fun r c =>
            if r = i then if c = j then 1 else 0 else rowEntry T.rows r c)).rows)
      IntTable.enc encIntTable := by
    change ComputableInPolyTime
      (fun T : IntTable => tabulateTable T.numRows T.numRows _)
      IntTable.enc encIntTable
    exact computableInPolyTime_tabulateTable (by fun_prop) (by fun_prop) hent
  unfold scaledDualIntTable
  exact IntTable.enc_mk_polyTime (by fun_prop) (by fun_prop) hrows

/-- `scaleBDDInputToDual` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_scaleBDDInputToDual :
    ComputableInPolyTime scaleBDDInputToDual BDDInput.enc BDDInput.enc := by
  have _ := rat_intCast
  polytime [scaleBDDInputToDual]

end PolyTime

end Executable

/-! ### 4. Unconditional Boundary and Skewed-Lattice Witnesses -/

section Examples

private example :
    let B : Matrix (Fin 0) (Fin 0) ℤ := default
    detIntTable (RowTable.ofMatrix B) = 1 ∧
    scaledDualIntTable (RowTable.ofMatrix B) = RowTable.ofMatrix (scaledDualBasis B) ∧
    (scaledDualBasis B).det = 1 :=
  ⟨by decide, rfl, by decide⟩

private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![(-3 : ℤ)]
    detIntTable (RowTable.ofMatrix B) = -3 ∧
    scaledDualIntTable (RowTable.ofMatrix B) = RowTable.ofMatrix !![(1 : ℤ)] ∧
    (scaledDualBasis B).det = 1 ∧
    BDD.IsSolution (intLattice (scaledDualBasis B)) (3 * (1 / 6))
        ((-3 : ℝ) • WithLp.toLp 2 ![1 / 6]) ((-3 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1))) := by
  have hB : (!![(-3 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det = -3 := Matrix.det_fin_one _
  have hB0 : (!![(-3 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ).det ≠ 0 := by decide
  have hadj : scaledDualBasis !![(-3 : ℤ)] = !![(1 : ℤ)] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [scaledDualBasis, Matrix.adjugate_fin_one]
  have hdet1 : (scaledDualBasis !![(-3 : ℤ)]).det = 1 := by simp [hadj]
  refine ⟨by decide, (scaledDualIntTable_ofMatrix _).trans (by rw [hadj]), hdet1, ?_⟩
  have hbdd : BDD.IsSolution
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (intLattice !![(-3 : ℤ)]))
      (1 / 6) (WithLp.toLp 2 ![1 / 6]) 0 := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    have hsq : ‖(WithLp.toLp 2 ![1 / 6] : EuclideanSpace ℝ (Fin 1)) - 0‖ ^ 2 = (1 / 6 : ℝ) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![1 / 6] : EuclideanSpace ℝ (Fin 1)) - 0)]
  have htr := (bdd_isSolution_scaledDual_iff hB0 (1 / 6) (WithLp.toLp 2 ![1 / 6]) 0).mpr hbdd
  simpa only [hB, abs_neg, show |(3 : ℝ)| = 3 by norm_num, Int.cast_neg, Int.cast_ofNat] using htr

private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), 2; 3, 0]
    let hB : B.det ≠ 0 := by decide
    letI : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
    letI : DiscreteTopology
        ↥(LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) (intLattice B)) :=
      ZLattice.discreteTopology_dualSubmodule _
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 6, 1 / 3]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 3]
    detIntTable (RowTable.ofMatrix B) = -6 ∧
    scaledDualIntTable (RowTable.ofMatrix B) = RowTable.ofMatrix !![(0 : ℤ), -3; -2, 1] ∧
    scaleBDDInputToDual ⟨3, RowTable.ofMatrix B, [1 / 2, 1 / 3], 1 / 36⟩ =
      ⟨3, RowTable.ofMatrix !![(0 : ℤ), -3; -2, 1], [-3, -2], 1⟩ ∧
    BDD.IsSolution (intLattice (scaledDualBasis B)) 1 ((-6 : ℝ) • t) ((-6 : ℝ) • w) ∧
    ZLattice.minimum (intLattice (scaledDualBasis B)) =
      6 * ZLattice.minimum
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) (intLattice B)) ∧
    ZLattice.smoothingParameter (intLattice (scaledDualBasis B)) (1 / 2) =
      6 * ZLattice.smoothingParameter
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) (intLattice B))
        (1 / 2) ∧
    (ZLattice.discreteGaussian (intLattice (scaledDualBasis B)) 6 (by norm_num) 0).map
        (scaledDualEquiv hB).symm =
      ZLattice.discreteGaussian
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) (intLattice B))
        1 zero_lt_one 0 := by
  dsimp only
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), 2; 3, 0]
  have hBdet : B.det = -6 := by decide
  have hB : B.det ≠ 0 := by decide
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : DiscreteTopology
      ↥(LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) (intLattice B)) :=
    ZLattice.discreteTopology_dualSubmodule _
  have hadj : scaledDualBasis B = !![(0 : ℤ), -3; -2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaledDualBasis, B, Matrix.adjugate_fin_two]
  have hscale : scaleBDDInputToDual ⟨3, RowTable.ofMatrix B, [1 / 2, 1 / 3], 1 / 36⟩ =
      ⟨3, RowTable.ofMatrix !![(0 : ℤ), -3; -2, 1], [-3, -2], 1⟩ := by
    rw [scaleBDDInputToDual_ofMatrix, hadj, hBdet]
    have htar : List.map (fun q : ℚ => ((-6 : ℤ) : ℚ) * q) [1 / 2, 1 / 3] = [-3, -2] := by
      norm_num
    have hdsq : ((-6 : ℤ) : ℚ) ^ 2 * (1 / 36 : ℚ) = 1 := by norm_num
    rw [htar, hdsq]
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 6, 1 / 3]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 3]
  have hw_mem : w ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (intLattice B) := by
    rw [mem_dual_intLattice_iff hB]
    refine ⟨![1, 0], ?_⟩
    have hmul : matR B * !![(0 : ℝ), 1 / 3; 1 / 2, -1 / 6] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matR, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hinv : (matR B)⁻¹ = !![(0 : ℝ), 1 / 3; 1 / 2, -1 / 6] :=
      Matrix.inv_eq_right_inv hmul
    ext i
    fin_cases i <;> simp [w, hinv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbdd : BDD.IsSolution
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 2))) (intLattice B))
      (1 / 6) t w := by
    refine ⟨hw_mem, ?_⟩
    have hsq : ‖t - w‖ ^ 2 = (1 / 6 : ℝ) ^ 2 := by
      simp [t, w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (t - w)]
  have hbdd_scaled := (bdd_isSolution_scaledDual_iff hB (1 / 6) t w).mpr hbdd
  have hdg := discreteGaussian_map_scaledDualEquiv_symm hB (r := 1) zero_lt_one 0
  refine ⟨by decide, (scaledDualIntTable_ofMatrix B).trans (by rw [hadj]), hscale, ?_, ?_, ?_, ?_⟩
  · simpa only [hBdet, Int.cast_neg, Int.cast_ofNat, abs_neg,
      show |(6 : ℝ)| * (1 / 6) = 1 by norm_num] using hbdd_scaled
  · simpa only [hBdet, Int.cast_neg, Int.cast_ofNat, abs_neg,
      show |(6 : ℝ)| = 6 by norm_num] using minimum_intLattice_scaledDualBasis hB
  · simpa only [hBdet, Int.cast_neg, Int.cast_ofNat, abs_neg,
      show |(6 : ℝ)| = 6 by norm_num] using
      smoothingParameter_intLattice_scaledDualBasis hB (ε := 1 / 2) (by norm_num)
  · simpa only [hBdet, Int.cast_neg, Int.cast_ofNat, abs_neg,
      show |(6 : ℝ)| = 6 by norm_num, mul_one, smul_zero] using hdg

end Examples

end Cslib.Crypto
