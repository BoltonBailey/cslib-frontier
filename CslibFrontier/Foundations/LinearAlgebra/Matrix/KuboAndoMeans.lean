/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockCFC
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.OperatorJensen
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Ring

/-!
# Matrix Parallel Sum and Weighted Geometric Mean

This module formalizes parallel addition, the operator geometric mean, and the weighted geometric
mean ([KuboAndo1980], §§2–4) on positive definite finite matrices `Matrix n n 𝕜` over any
`[RCLike 𝕜]` (covering both `ℝ` and `ℂ` uniformly) under the Loewner partial order (`MatrixOrder`).
It does not formalize general axiomatic Kubo–Ando connections, the operator-monotone
representation correspondence (Theorems 3.2 and 3.4), or the continuity axiom `(III)` semidefinite
limit:

1. **Parallel addition** (`Cslib.ForMathlib.Matrix.parallelSum`):
   `parallelSum A B := (A⁻¹ + B⁻¹)⁻¹` ([KuboAndo1980], §2, Eq. (2.4)), establishing positive
   definiteness, the Anderson–Duffin Schur-complement identity `A - A * (A + B)⁻¹ * A`,
   commutativity, associativity, positive homogeneity, the `2 × 2` block variational
   characterization `Z ≤ parallelSum A B ↔ fromBlocks Z Z Z Z ≤ fromBlocks A 0 0 B`, Loewner
   monotonicity, joint superadditivity and concavity, and the transformer inequality/identity.
2. **Weighted geometric mean** (`Cslib.ForMathlib.Matrix.geomMeanWeighted`):
   `geomMeanWeighted t A B := S * CFC.rpow (S⁻¹ * B * S⁻¹) t * S` where `S := CFC.sqrt A`
   ([KuboAndo1980], §3 Eq. (3.8) on p. 210 specialized to the representing functions `x^t`
   in §4 p. 213 for `0 < t < 1`, extended here to all `t : ℝ`), establishing endpoint
   specializations (`t = 0, 1, 1/2`), idempotence, weight-reversal symmetry
   `geomMeanWeighted (1 - t) B A = geomMeanWeighted t A B`, self-adjointness (Eq. (4.1)),
   invertible congruence invariance, and the weighted HM–GM–AM inequality for `t ∈ [0, 1]`
   (proved directly via scalar Young's inequality). Monotonicity and concavity are proved here
   only for `t = 1 / 2`, so `geomMeanWeighted t` is not shown to be a connection for general
   `t ∈ (0, 1)`.
3. **Operator geometric mean** (`Cslib.ForMathlib.Matrix.geomMean`):
   `geomMean A B := S * CFC.sqrt (S⁻¹ * B * S⁻¹) * S` where `S := CFC.sqrt A`
   ([KuboAndo1980], §2, Eq. (2.6); equal to `geomMeanWeighted (1 / 2) A B`), establishing positive
   (semi)definiteness, the Riccati characterization `X * A⁻¹ * X = B` and its uniqueness among
   positive semidefinite matrices, `2 × 2` block Schur maximality
   `IsGreatest {X | (fromBlocks A X X B).PosSemidef} (geomMean A B)`, symmetry `A # B = B # A`,
   self-adjointness `(A # B)⁻¹ = A⁻¹ # B⁻¹` ([KuboAndo1980], §4 Eq. (4.1) and Corollary 4.3),
   idempotence, homogeneity, Loewner monotonicity, the transformer inequality/identity, joint
   superadditivity and concavity, the operator harmonic–geometric–arithmetic mean inequality
   `2 • (A : B) ≤ A # B ≤ (1 / 2 : ℝ) • (A + B)` ([KuboAndo1980], §2 p. 207 and Theorem 4.5),
   the parallel-sum/geometric-mean interchange inequality `(A : C) # (B : D) ≤ (A # B) : (C # D)`
   ([KuboAndo1980], Theorem 4.8), and `ε • 1` positive-semidefinite regularizations.

## Main definitions

* `Cslib.ForMathlib.Matrix.parallelSum`: parallel sum `(A⁻¹ + B⁻¹)⁻¹`.
* `Cslib.ForMathlib.Matrix.geomMeanWeighted`: weighted operator geometric mean
  `S * CFC.rpow (S⁻¹ * B * S⁻¹) t * S`.
* `Cslib.ForMathlib.Matrix.geomMean`: operator geometric mean `S * CFC.sqrt (S⁻¹ * B * S⁻¹) * S`.

## Main results

* `Cslib.ForMathlib.Matrix.parallelSum_eq_sub`,
  `Cslib.ForMathlib.Matrix.le_parallelSum_iff`, `Cslib.ForMathlib.Matrix.parallelSum_mono`,
  `Cslib.ForMathlib.Matrix.parallelSum_superadd`, `Cslib.ForMathlib.Matrix.parallelSum_concave`,
  `Cslib.ForMathlib.Matrix.parallelSum_conj_le`, `Cslib.ForMathlib.Matrix.parallelSum_conj_eq`,
  `Cslib.ForMathlib.Matrix.parallelSum_conj_le_add_smul_one`.
* `Cslib.ForMathlib.Matrix.geomMeanWeighted_symm`,
  `Cslib.ForMathlib.Matrix.geomMeanWeighted_inv`,
  `Cslib.ForMathlib.Matrix.geomMeanWeighted_conj_eq`,
  `Cslib.ForMathlib.Matrix.operator_weighted_hm_gm_am_ineq`.
* `Cslib.ForMathlib.Matrix.geomMean_mul_inv_mul_eq`,
  `Cslib.ForMathlib.Matrix.eq_geomMean_of_posSemidef_mul_inv_mul_eq`,
  `Cslib.ForMathlib.Matrix.isGreatest_fromBlocks_geomMean`,
  `Cslib.ForMathlib.Matrix.geomMean_smul_smul`, `Cslib.ForMathlib.Matrix.geomMean_mono`,
  `Cslib.ForMathlib.Matrix.geomMean_conj_le`, `Cslib.ForMathlib.Matrix.geomMean_superadd`,
  `Cslib.ForMathlib.Matrix.geomMean_concave`, `Cslib.ForMathlib.Matrix.operator_hm_gm_am_ineq`,
  `Cslib.ForMathlib.Matrix.geomMean_parallelSum_le_parallelSum_geomMean`,
  `Cslib.ForMathlib.Matrix.le_geomMean_add_smul_one_of_posSemidef_fromBlocks`,
  `Cslib.ForMathlib.Matrix.geomMean_conj_le_add_smul_one`.

## References

* [F. Kubo and T. Ando, *Means of Positive Linear Operators*][KuboAndo1980]
-/

public section

open _root_.Matrix
open scoped MatrixOrder ComplexOrder

namespace Cslib.ForMathlib.Matrix

/-! ### Private order, congruence, inversion, and square-root helpers -/

section Aux

section AuxNoDec

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n]

private theorem sqrt_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (open scoped Classical in CFC.sqrt A).PosDef := by
  classical
  exact isStrictlyPositive_iff_posDef.mp hA.isStrictlyPositive.sqrt

private theorem sqrt_eq_self_sq {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    open scoped Classical in CFC.sqrt A * CFC.sqrt A = A := by
  classical
  exact CFC.sqrt_mul_sqrt_self A hA.nonneg

private theorem fromBlocks_diag_conj_mul (X Y Z W : Matrix n n 𝕜) (C : Matrix n m 𝕜) :
    (fromBlocks C 0 0 C)ᴴ * fromBlocks X Y Z W * fromBlocks C 0 0 C =
      fromBlocks (Cᴴ * X * C) (Cᴴ * Y * C) (Cᴴ * Z * C) (Cᴴ * W * C) := by
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]

private theorem fromBlocks_diag_conj_le {X₁ Y₁ Z₁ W₁ X₂ Y₂ Z₂ W₂ : Matrix n n 𝕜}
    (h : fromBlocks X₁ Y₁ Z₁ W₁ ≤ fromBlocks X₂ Y₂ Z₂ W₂) (C : Matrix n m 𝕜) :
    fromBlocks (Cᴴ * X₁ * C) (Cᴴ * Y₁ * C) (Cᴴ * Z₁ * C) (Cᴴ * W₁ * C) ≤
      fromBlocks (Cᴴ * X₂ * C) (Cᴴ * Y₂ * C) (Cᴴ * Z₂ * C) (Cᴴ * W₂ * C) := by
  simpa only [fromBlocks_diag_conj_mul] using conj_le_conj h (fromBlocks C 0 0 C)

private theorem fromBlocks_diag_conj_posSemidef {X Y Z W : Matrix n n 𝕜}
    (hM : (fromBlocks X Y Z W).PosSemidef) (C : Matrix n m 𝕜) :
    (fromBlocks (Cᴴ * X * C) (Cᴴ * Y * C) (Cᴴ * Z * C) (Cᴴ * W * C)).PosSemidef := by
  simpa only [fromBlocks_diag_conj_mul] using hM.conjTranspose_mul_mul_same (fromBlocks C 0 0 C)

private theorem isHermitian_le_sqrt_sq {Y : Matrix n n 𝕜} (hY : Y.IsHermitian) :
    open scoped Classical in Y ≤ CFC.sqrt (Y * Y) := by
  classical
  have hY2 : (Y * Y).PosSemidef := by
    simpa only [hY.eq] using posSemidef_conjTranspose_mul_self Y
  have hcont : ContinuousOn (fun x : ℝ => Real.sqrt (x * x)) (spectrum ℝ Y) :=
    (continuousOn_id.mul continuousOn_id).sqrt
  have hcfc : CFC.sqrt (Y * Y) = cfc (fun x : ℝ => Real.sqrt (x * x)) Y := by
    refine (CFC.sqrt_eq_iff (Y * Y) _ hY2.nonneg
      (cfc_nonneg fun x _ => Real.sqrt_nonneg _)).mpr ?_
    rw [← cfc_mul _ _ Y hcont hcont,
      cfc_congr fun x _ => Real.mul_self_sqrt (mul_self_nonneg x),
      cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) Y continuousOn_id continuousOn_id,
      cfc_id' ℝ Y hY.isSelfAdjoint]
  rw [hcfc]
  conv_lhs => rw [← cfc_id' ℝ Y hY.isSelfAdjoint]
  refine hY.cfc_le_cfc_iff.mpr fun i => ?_
  rw [← sq, Real.sqrt_sq_eq_abs]
  exact le_abs_self _

end AuxNoDec

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

private theorem conj_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) {C : Matrix n n 𝕜}
    (hC : IsUnit C.det) : (Cᴴ * A * C).PosDef :=
  ((isUnit_iff_isUnit_det C).mpr hC).posDef_star_left_conjugate_iff.mpr hA

private theorem inv_inv_of_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) : A⁻¹⁻¹ = A :=
  nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit)

private theorem smul_inv_real {c : ℝ} (hc : c ≠ 0) (M : Matrix n n 𝕜) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hck : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc
  let _ : Invertible (c : 𝕜) := invertibleOfNonzero hck
  rw [← algebraMap_smul 𝕜 c M, RCLike.algebraMap_eq_ofReal]
  by_cases hM : IsUnit M.det
  · rw [Matrix.inv_smul M (c : 𝕜) hM, invOf_eq_inv, ← RCLike.ofReal_inv,
      ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
  · have hcM : ¬IsUnit ((c : 𝕜) • M).det := by
      rw [det_smul, IsUnit.mul_iff]
      exact fun h => hM h.2
    rw [nonsing_inv_apply_not_isUnit _ hM, nonsing_inv_apply_not_isUnit _ hcM, smul_zero]

private theorem sqrt_conj_aux {A : Matrix n n 𝕜} (hA : A.PosDef) :
    let S := CFC.sqrt A
    S.PosDef ∧ Sᴴ = S ∧ S⁻¹ᴴ = S⁻¹ ∧ S * S = A ∧ S⁻¹ * A * S⁻¹ = 1 ∧ S * S⁻¹ = 1 ∧
      S⁻¹ * S = 1 ∧ S⁻¹ * S⁻¹ = A⁻¹ := by
  set S : Matrix n n 𝕜 := CFC.sqrt A
  have hS : S.PosDef := sqrt_posDef hA
  have hSH : Sᴴ = S := hS.isHermitian.eq
  have hSinvH : S⁻¹ᴴ = S⁻¹ := hS.inv.isHermitian.eq
  have hSS : S * S = A := sqrt_eq_self_sq hA.posSemidef
  have hu : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hu
  have hSinvA : S⁻¹ * A * S⁻¹ = 1 := by
    rw [← hSS, ← Matrix.mul_assoc, hSinvS, Matrix.one_mul, hSSinv]
  have hSinv2 : S⁻¹ * S⁻¹ = A⁻¹ := by
    rw [← hSS, Matrix.mul_inv_rev]
  exact ⟨hS, hSH, hSinvH, hSS, hSinvA, hSSinv, hSinvS, hSinv2⟩

private theorem conj_unitary_rpow {U M : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (hM : 0 ≤ M) (t : ℝ) : CFC.rpow (U * M * Uᴴ) t = U * CFC.rpow M t * Uᴴ := by
  have hM' : 0 ≤ U * M * Uᴴ :=
    nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp hM).mul_mul_conjTranspose_same U)
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hM', CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hM]
  simpa only [conjTranspose_conjTranspose] using (cfc_unitary_conj Uᴴ
    (by simpa only [conjTranspose_conjTranspose, star_eq_conjTranspose] using
      mem_unitaryGroup_iff.mp hU)
    (by simpa only [conjTranspose_conjTranspose, star_eq_conjTranspose] using
      mem_unitaryGroup_iff'.mp hU)
    (fun x : ℝ => x ^ t) (nonneg_iff_posSemidef.mp hM).isHermitian).symm

end Aux

/-! ### Parallel sum -/

section ParallelSum

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n]

/-- The **parallel sum** of matrices `A` and `B` ([KuboAndo1980], §2, Eq. (2.4)):
`parallelSum A B = (A⁻¹ + B⁻¹)⁻¹`.
Matches [KuboAndo1980] on positive definite matrices `A.PosDef`, `B.PosDef`; outside this domain
it falls back to `Matrix.inv` (`nonsing_inv`), which returns `0` on singular inputs. -/
@[expose] noncomputable def parallelSum (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (A⁻¹ + B⁻¹)⁻¹

/-- The parallel sum of two positive definite matrices is positive definite. -/
theorem parallelSum_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (parallelSum A B).PosDef :=
  (hA.inv.add hB.inv).inv

/-- **Anderson–Duffin Schur-complement identity** for the parallel sum:
`parallelSum A B = A - A * (A + B)⁻¹ * A` for positive definite `A` and `B`. -/
theorem parallelSum_eq_sub {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    parallelSum A B = A - A * (A + B)⁻¹ * A := by
  have huA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have huB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB.isUnit
  have huAB : IsUnit (A + B).det := (isUnit_iff_isUnit_det (A + B)).mp (hA.add hB).isUnit
  refine Matrix.inv_eq_right_inv ?_
  have h1AB : 1 + B⁻¹ * A = B⁻¹ * (A + B) := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul B huB, add_comm]
  calc
    (A⁻¹ + B⁻¹) * (A - A * (A + B)⁻¹ * A)
        = A⁻¹ * A + B⁻¹ * A - (A⁻¹ * A) * (A + B)⁻¹ * A - (B⁻¹ * A) * (A + B)⁻¹ * A := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
    _ = 1 + B⁻¹ * A - (1 + B⁻¹ * A) * (A + B)⁻¹ * A := by
          rw [Matrix.nonsing_inv_mul A huA, Matrix.one_mul, Matrix.add_mul, Matrix.one_mul,
            Matrix.add_mul]
          simp only [Matrix.mul_assoc]
          abel
    _ = 1 + B⁻¹ * A - B⁻¹ * ((A + B) * (A + B)⁻¹) * A := by
          rw [h1AB]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ huAB, Matrix.mul_one, add_sub_cancel_right]

/-- Commutativity of the parallel sum: `parallelSum A B = parallelSum B A`. -/
theorem parallelSum_comm (A B : Matrix n n 𝕜) : parallelSum A B = parallelSum B A := by
  simp only [parallelSum, add_comm]

/-- Associativity of the parallel sum on positive definite matrices. -/
theorem parallelSum_assoc {A B C : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hC : C.PosDef) :
    parallelSum (parallelSum A B) C = parallelSum A (parallelSum B C) := by
  simp only [parallelSum, inv_inv_of_posDef (hA.inv.add hB.inv),
    inv_inv_of_posDef (hB.inv.add hC.inv), add_assoc]

/-- Positive (and general real) homogeneity of the parallel sum:
`parallelSum (α • A) (α • B) = α • parallelSum A B`. -/
theorem parallelSum_smul (α : ℝ) (A B : Matrix n n 𝕜) :
    parallelSum (α • A) (α • B) = α • parallelSum A B := by
  by_cases hα : α = 0
  · subst hα
    simp [parallelSum]
  · simp only [parallelSum, smul_inv_real hα, ← smul_add, smul_inv_real (inv_ne_zero hα), inv_inv]

/-- Self-parallel-sum identity (equivalently, idempotence of the harmonic mean `2 • parallelSum`):
`parallelSum A A = (1 / 2 : ℝ) • A` for positive definite `A`. -/
theorem parallelSum_self {A : Matrix n n 𝕜} (hA : A.PosDef) :
    parallelSum A A = (1 / 2 : ℝ) • A := by
  simp only [parallelSum, ← two_smul ℝ A⁻¹, smul_inv_real (by norm_num : (2 : ℝ) ≠ 0),
    inv_inv_of_posDef hA, one_div]

/-- **Variational `2 × 2` block characterization of parallel addition**: for positive definite
`A, B` and any `Z`, `Z ≤ parallelSum A B ↔ fromBlocks Z Z Z Z ≤ fromBlocks A 0 0 B`. -/
theorem le_parallelSum_iff {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (Z : Matrix n n 𝕜) :
    Z ≤ parallelSum A B ↔ fromBlocks Z Z Z Z ≤ fromBlocks A 0 0 B := by
  let P : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks 1 (-1) 1 0
  let Q : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks 0 1 (-1) 1
  have hPQ : P * Q = 1 := by
    simp only [P, Q, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
      neg_neg, add_zero, zero_add, neg_zero, add_neg_cancel, ← fromBlocks_one]
  have hQP : Q * P = 1 := by
    simp only [P, Q, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
      neg_neg, add_zero, zero_add, neg_zero, neg_add_cancel, ← fromBlocks_one]
  have hPunit : IsUnit P := isUnit_iff_exists.mpr ⟨Q, hPQ, hQP⟩
  have hPconj : P * (fromBlocks A 0 0 B - fromBlocks Z Z Z Z) * star P =
      fromBlocks (A + B) A A (A - Z) := by
    have hPstar : star P = fromBlocks 1 1 (-1) 0 := by
      rw [star_eq_conjTranspose, fromBlocks_conjTranspose]
      simp only [conjTranspose_one, conjTranspose_neg, conjTranspose_zero]
    have hsub : fromBlocks A 0 0 B - fromBlocks Z Z Z Z =
        fromBlocks (A - Z) (-Z) (-Z) (B - Z) := by
      ext (i | i) (j | j) <;> simp
    rw [hsub, hPstar]
    simp only [P, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero]
    congr 1 <;> abel
  have hAB : (A + B).PosDef := hA.add hB
  let _ := hAB.isUnit.invertible
  rw [Matrix.le_iff, Matrix.le_iff, ← hPunit.posSemidef_star_right_conjugate_iff, hPconj]
  have hfrom := PosDef.fromBlocks₁₁ A (A - Z) hAB
  rw [hA.isHermitian.eq] at hfrom
  rw [hfrom, parallelSum_eq_sub hA hB]
  have hdiff : A - Z - A * (A + B)⁻¹ * A = A - A * (A + B)⁻¹ * A - Z := by abel
  rw [hdiff]

/-- Loewner monotonicity of the parallel sum ([KuboAndo1980], §2, property (I)). -/
theorem parallelSum_mono {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    parallelSum A₁ B₁ ≤ parallelSum A₂ B₂ := by
  have hA₂ : A₂.PosDef := posDef_of_le hA₁ hA
  have hB₂ : B₂.PosDef := posDef_of_le hB₁ hB
  exact inv_le_inv_of_le (hA₂.inv.add hB₂.inv)
    (add_le_add (inv_le_inv_of_le hA₁ hA) (inv_le_inv_of_le hB₁ hB))

/-- Joint superadditivity of the parallel sum ([KuboAndo1980], Theorem 3.5, property (I')). -/
theorem parallelSum_superadd {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hA₂ : A₂.PosDef) (hB₂ : B₂.PosDef) :
    parallelSum A₁ B₁ + parallelSum A₂ B₂ ≤ parallelSum (A₁ + A₂) (B₁ + B₂) := by
  rw [le_parallelSum_iff (hA₁.add hA₂) (hB₁.add hB₂)]
  have h1 := (le_parallelSum_iff hA₁ hB₁ (parallelSum A₁ B₁)).mp le_rfl
  have h2 := (le_parallelSum_iff hA₂ hB₂ (parallelSum A₂ B₂)).mp le_rfl
  simpa only [fromBlocks_add, add_zero] using add_le_add h1 h2

/-- Joint concavity of the parallel sum under nonnegative real weights. -/
theorem parallelSum_concave {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hA₂ : A₂.PosDef) (hB₂ : B₂.PosDef) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s • parallelSum A₁ B₁ + t • parallelSum A₂ B₂ ≤
      parallelSum (s • A₁ + t • A₂) (s • B₁ + t • B₂) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [zero_smul, zero_add, parallelSum_smul, le_refl]
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp only [zero_smul, add_zero, parallelSum_smul, le_refl]
    · rw [← parallelSum_smul s A₁ B₁, ← parallelSum_smul t A₂ B₂]
      exact parallelSum_superadd (hA₁.smul hs_pos) (hB₁.smul hs_pos)
        (hA₂.smul ht_pos) (hB₂.smul ht_pos)

/-- **Transformer inequality** for the parallel sum ([KuboAndo1980], Theorem 3.5, property (II'))
for rectangular `C : Matrix n m 𝕜` preserving positive definiteness. -/
theorem parallelSum_conj_le [Fintype m] [DecidableEq m] {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (C : Matrix n m 𝕜) (hCA : (Cᴴ * A * C).PosDef) :
    Cᴴ * parallelSum A B * C ≤ parallelSum (Cᴴ * A * C) (Cᴴ * B * C) := by
  have hCB : (Cᴴ * B * C).PosDef := hB.conjTranspose_mul_mul_same fun x y hxy =>
    hCA.mulVec_injective (by simp only [Matrix.mul_assoc, ← mulVec_mulVec, hxy])
  rw [le_parallelSum_iff hCA hCB]
  have h1 := (le_parallelSum_iff hA hB (parallelSum A B)).mp le_rfl
  simpa only [Matrix.mul_zero, Matrix.zero_mul] using fromBlocks_diag_conj_le h1 C

/-- **Transformer identity** for the parallel sum ([KuboAndo1980], §2, property `(II)₀`) under
invertible square congruence `IsUnit C.det`. -/
theorem parallelSum_conj_eq {A B C : Matrix n n 𝕜} (hC : IsUnit C.det) :
    Cᴴ * parallelSum A B * C = parallelSum (Cᴴ * A * C) (Cᴴ * B * C) := by
  have hCstar : IsUnit Cᴴ.det := by
    rw [det_conjTranspose]
    exact hC.map (starRingEnd 𝕜)
  have hAinv : (Cᴴ * A * C)⁻¹ = C⁻¹ * A⁻¹ * (Cᴴ)⁻¹ := by
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hBinv : (Cᴴ * B * C)⁻¹ = C⁻¹ * B⁻¹ * (Cᴴ)⁻¹ := by
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hsum : (Cᴴ * A * C)⁻¹ + (Cᴴ * B * C)⁻¹ = C⁻¹ * (A⁻¹ + B⁻¹) * (Cᴴ)⁻¹ := by
    rw [hAinv, hBinv, ← Matrix.add_mul, ← Matrix.mul_add]
  calc
    Cᴴ * parallelSum A B * C
        = (Cᴴ⁻¹)⁻¹ * (A⁻¹ + B⁻¹)⁻¹ * C⁻¹⁻¹ := by
          rw [nonsing_inv_nonsing_inv C hC, nonsing_inv_nonsing_inv Cᴴ hCstar]
          rfl
    _ = (C⁻¹ * (A⁻¹ + B⁻¹) * Cᴴ⁻¹)⁻¹ := by
          simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
    _ = parallelSum (Cᴴ * A * C) (Cᴴ * B * C) := by
          rw [← hsum]
          rfl

/-- Positive-semidefinite regularization of the transformer inequality for the parallel sum:
holds for arbitrary (possibly singular) `C : Matrix n m 𝕜` after adding `ε • 1`. -/
theorem parallelSum_conj_le_add_smul_one [Fintype m] [DecidableEq m] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (C : Matrix n m 𝕜) {ε : ℝ} (hε : 0 < ε) :
    Cᴴ * parallelSum A B * C ≤ parallelSum (Cᴴ * A * C + ε • 1) (Cᴴ * B * C + ε • 1) := by
  have hCAε : (Cᴴ * A * C + ε • 1).PosDef :=
    (PosDef.one.smul hε).posSemidef_add (hA.posSemidef.conjTranspose_mul_mul_same C)
  have hCBε : (Cᴴ * B * C + ε • 1).PosDef :=
    (PosDef.one.smul hε).posSemidef_add (hB.posSemidef.conjTranspose_mul_mul_same C)
  rw [le_parallelSum_iff hCAε hCBε]
  have hconj : fromBlocks (Cᴴ * parallelSum A B * C) (Cᴴ * parallelSum A B * C)
        (Cᴴ * parallelSum A B * C) (Cᴴ * parallelSum A B * C) ≤
      fromBlocks (Cᴴ * A * C) 0 0 (Cᴴ * B * C) := by
    have h1 := (le_parallelSum_iff hA hB (parallelSum A B)).mp le_rfl
    simpa only [Matrix.mul_zero, Matrix.zero_mul] using fromBlocks_diag_conj_le h1 C
  have hadd : fromBlocks (Cᴴ * A * C) 0 0 (Cᴴ * B * C) ≤
      fromBlocks (Cᴴ * A * C + ε • 1) 0 0 (Cᴴ * B * C + ε • 1) := by
    have hsub : fromBlocks (Cᴴ * A * C + ε • 1) 0 0 (Cᴴ * B * C + ε • 1) -
        fromBlocks (Cᴴ * A * C) 0 0 (Cᴴ * B * C) = fromBlocks (ε • 1) 0 0 (ε • 1) := by
      ext (i | i) (j | j) <;> simp
    rw [Matrix.le_iff, hsub]
    exact fromBlocks_posSemidef_diagonal _ _ (PosDef.one.posSemidef.smul hε.le)
      (PosDef.one.posSemidef.smul hε.le)
  exact hconj.trans hadd

end ParallelSum

/-! ### Weighted operator geometric mean -/

section GeomMeanWeighted

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The **weighted operator geometric mean** `A #_t B = S * (S⁻¹ * B * S⁻¹)^t * S` where
`S := CFC.sqrt A` ([KuboAndo1980], §3 Eq. (3.8) on p. 210 specialized to the self-adjoint means
with representing functions `x^t` in §4 p. 213 for `0 < t < 1`, distinct from the "power means"
`{½(Aᵖ + Bᵖ)}^{1/p}` mentioned on p. 205). This algebraic formula and its finite-matrix identities
below extend cleanly to all `t : ℝ`. Matches [KuboAndo1980] for `A.PosDef` and `B.PosSemidef`
(`B.PosDef` when `t ≤ 0` or inverting); outside this domain `S⁻¹` falls back to `Matrix.inv`
(`0` on singular `A`). -/
@[expose] noncomputable def geomMeanWeighted (t : ℝ) (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  let S := CFC.sqrt A
  S * CFC.rpow (S⁻¹ * B * S⁻¹) t * S

private theorem geomMeanWeighted_mid_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosDef := by
  have hS : (CFC.sqrt A).PosDef := sqrt_posDef hA
  have h1 := hS.inv.isUnit.posDef_star_left_conjugate_iff.mpr hB
  simpa only [star_eq_conjTranspose, hS.inv.isHermitian.eq] using h1

/-- Positive definiteness of `geomMeanWeighted t A B` for positive definite `A` and `B`. -/
theorem geomMeanWeighted_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    (geomMeanWeighted t A B).PosDef := by
  have hS : (CFC.sqrt A).PosDef := sqrt_posDef hA
  have hM : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosDef := geomMeanWeighted_mid_posDef hA hB
  have hMr : (CFC.rpow ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) t).PosDef := by
    rw [CFC.rpow_eq_pow]
    exact isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow _ t hM.isStrictlyPositive)
  dsimp only [geomMeanWeighted]
  simpa only [star_eq_conjTranspose, hS.isHermitian.eq] using
    hS.isUnit.posDef_star_left_conjugate_iff.mpr hMr

/-- Endpoint `t = 0`: `geomMeanWeighted 0 A B = A` for `A.PosDef` and `B.PosSemidef`. -/
theorem geomMeanWeighted_zero {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) :
    geomMeanWeighted 0 A B = A := by
  have hSinvH : (CFC.sqrt A)⁻¹ᴴ = (CFC.sqrt A)⁻¹ := (sqrt_posDef hA).inv.isHermitian.eq
  have hM : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosSemidef := by
    simpa only [hSinvH] using hB.conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹
  dsimp only [geomMeanWeighted]
  rw [CFC.rpow_eq_pow, CFC.rpow_zero _ hM.nonneg, Matrix.mul_one,
    sqrt_eq_self_sq hA.posSemidef]

/-- Endpoint `t = 1`: `geomMeanWeighted 1 A B = B` for `A.PosDef` and `B.PosSemidef`. -/
theorem geomMeanWeighted_one {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) :
    geomMeanWeighted 1 A B = B := by
  obtain ⟨_, _, hSinvH, _, _, hSSinv, hSinvS, _⟩ := sqrt_conj_aux hA
  have hM : ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosSemidef := by
    simpa only [hSinvH] using hB.conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹
  dsimp only [geomMeanWeighted]
  rw [CFC.rpow_eq_pow, CFC.rpow_one _ hM.nonneg]
  calc
    CFC.sqrt A * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A
        = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * B * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
          simp only [Matrix.mul_assoc]
    _ = B := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]

/-- Idempotence of the weighted geometric mean ([KuboAndo1980], Theorem 3.3 specialized to `#_t`):
`geomMeanWeighted t A A = A`. -/
theorem geomMeanWeighted_self {A : Matrix n n 𝕜} (hA : A.PosDef) (t : ℝ) :
    geomMeanWeighted t A A = A := by
  obtain ⟨_, _, _, hSS, hSinvA, _, _, _⟩ := sqrt_conj_aux hA
  dsimp only [geomMeanWeighted]
  rw [hSinvA, CFC.rpow_eq_pow, CFC.one_rpow, Matrix.mul_one, hSS]

private theorem rpow_inv_eq_rpow_neg {M : Matrix n n 𝕜} (hM : M.PosDef) (s : ℝ) :
    CFC.rpow M⁻¹ s = CFC.rpow M (-s) := by
  let mu : (Matrix n n 𝕜)ˣ := hM.isUnit.unit
  simp only [CFC.rpow_eq_pow]
  rw [← show (↑mu⁻¹ : Matrix n n 𝕜) = M⁻¹ from Matrix.coe_units_inv mu,
    ← show (↑mu : Matrix n n 𝕜) = M from rfl, CFC.rpow_neg mu s hM.posSemidef.nonneg]

/-- Symmetry under weight reversal ([KuboAndo1980], §4 Corollary 4.2 for `0 < t < 1`, extended
here to all `t : ℝ`): `geomMeanWeighted (1 - t) B A = geomMeanWeighted t A B` for positive
definite `A` and `B`. -/
theorem geomMeanWeighted_symm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    geomMeanWeighted (1 - t) B A = geomMeanWeighted t A B := by
  obtain ⟨hS, _, hSinvH, _, _, hSSinv, hSinvS, hSinv2⟩ := sqrt_conj_aux hA
  obtain ⟨hT, hTH, _, hTT, _, _, _, _⟩ := sqrt_conj_aux hB
  set S : Matrix n n 𝕜 := CFC.sqrt A
  set T : Matrix n n 𝕜 := CFC.sqrt B
  set K : Matrix n n 𝕜 := S⁻¹ * T
  have hKK_pos : (Kᴴ * K).PosDef :=
    PosDef.conjTranspose_mul_self K (mulVec_injective_of_isUnit (hS.inv.isUnit.mul hT.isUnit))
  set P : Matrix n n 𝕜 := CFC.sqrt (Kᴴ * K)
  have hP : P.PosDef := sqrt_posDef hKK_pos
  have hPP : P * P = Kᴴ * K := sqrt_eq_self_sq hKK_pos.posSemidef
  set U : Matrix n n 𝕜 := K * P⁻¹
  have hPu : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
  have hU_mem : U ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff']
    simp only [U, star_eq_conjTranspose, conjTranspose_mul, hP.inv.isHermitian.eq]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kᴴ K P⁻¹, ← hPP, ← Matrix.mul_assoc P⁻¹ (P * P) P⁻¹,
      ← Matrix.mul_assoc P⁻¹ P P, Matrix.nonsing_inv_mul P hPu, Matrix.one_mul,
      Matrix.mul_nonsing_inv P hPu]
  have hUP : U * P = K := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPu, Matrix.mul_one]
  have hPU : P * Uᴴ = Kᴴ := by
    rw [← conjTranspose_conjTranspose P, ← conjTranspose_mul, hP.isHermitian.eq, hUP]
  have hKH : Kᴴ = T * S⁻¹ := by simp only [K, conjTranspose_mul, hTH, hSinvH]
  have hUK : U * (Kᴴ * K) * Uᴴ = S⁻¹ * B * S⁻¹ := by
    rw [← hPP]
    calc
      U * (P * P) * Uᴴ = (U * P) * (P * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (T * T) * S⁻¹ := by simp only [hUP, hPU, K, hKH, Matrix.mul_assoc]
      _ = S⁻¹ * B * S⁻¹ := by rw [hTT]
  have hN_inv : T⁻¹ * A * T⁻¹ = (Kᴴ * K)⁻¹ := by
    have hKK_eq : Kᴴ * K = T * A⁻¹ * T := by
      rw [hKH, Matrix.mul_assoc T S⁻¹ (S⁻¹ * T), ← Matrix.mul_assoc S⁻¹ S⁻¹ T, hSinv2]
      simp only [Matrix.mul_assoc]
    simp only [hKK_eq, Matrix.mul_inv_rev, inv_inv_of_posDef hA, Matrix.mul_assoc]
  have hP_mid : K * CFC.rpow (Kᴴ * K) (t - 1) * Kᴴ = U * CFC.rpow (Kᴴ * K) t * Uᴴ := by
    have hPr : P = CFC.rpow (Kᴴ * K) (1 / 2) := by
      simpa only [CFC.rpow_eq_pow] using CFC.sqrt_eq_rpow (a := Kᴴ * K)
    have hmid : P * CFC.rpow (Kᴴ * K) (t - 1) * P = CFC.rpow (Kᴴ * K) t := by
      rw [hPr]
      simp only [CFC.rpow_eq_pow]
      rw [← CFC.rpow_add hKK_pos.isUnit, ← CFC.rpow_add hKK_pos.isUnit]
      ring_nf
    rw [← hmid]
    calc
      K * CFC.rpow (Kᴴ * K) (t - 1) * Kᴴ
          = (U * P) * CFC.rpow (Kᴴ * K) (t - 1) * (P * Uᴴ) := by rw [hUP, hPU]
      _ = U * (P * CFC.rpow (Kᴴ * K) (t - 1) * P) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hT_eq1 : T = S * K := by simp only [K, ← Matrix.mul_assoc, hSSinv, Matrix.one_mul]
  have hT_eq2 : T = Kᴴ * S := by rw [hKH, Matrix.mul_assoc, hSinvS, Matrix.mul_one]
  dsimp only [geomMeanWeighted]
  rw [hN_inv, rpow_inv_eq_rpow_neg hKK_pos (1 - t), neg_sub]
  calc
    T * CFC.rpow (Kᴴ * K) (t - 1) * T
        = S * (K * CFC.rpow (Kᴴ * K) (t - 1) * Kᴴ) * S := by
          nth_rw 1 [hT_eq1]
          rw [hT_eq2]
          simp only [Matrix.mul_assoc]
    _ = S * CFC.rpow (S⁻¹ * B * S⁻¹) t * S := by
          rw [hP_mid, ← conj_unitary_rpow hU_mem hKK_pos.posSemidef.nonneg t, hUK]

/-- Self-adjointness of the weighted operator geometric mean ([KuboAndo1980], §4, Eq. (4.1),
p. 213 for `0 < t < 1`, extended here to all `t : ℝ`):
`(geomMeanWeighted t A B)⁻¹ = geomMeanWeighted t A⁻¹ B⁻¹`. -/
theorem geomMeanWeighted_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    (geomMeanWeighted t A B)⁻¹ = geomMeanWeighted t A⁻¹ B⁻¹ := by
  obtain ⟨hS, _, _, _, _, _, _, _⟩ := sqrt_conj_aux hA
  set S : Matrix n n 𝕜 := CFC.sqrt A
  have hM : (S⁻¹ * B * S⁻¹).PosDef := geomMeanWeighted_mid_posDef hA hB
  have hMrpow_inv : (CFC.rpow (S⁻¹ * B * S⁻¹) t)⁻¹ = CFC.rpow (S⁻¹ * B * S⁻¹)⁻¹ t := by
    have hri := CFC.inverse_rpow (S⁻¹ * B * S⁻¹) t hM.isStrictlyPositive
    have hrpow_pd : (CFC.rpow (S⁻¹ * B * S⁻¹) t).PosDef := by
      rw [CFC.rpow_eq_pow]
      exact isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.rpow _ t hM.isStrictlyPositive)
    let _ := hrpow_pd.isUnit.invertible
    rw [Ring.inverse_invertible, invOf_eq_nonsing_inv] at hri
    rw [rpow_inv_eq_rpow_neg hM t]
    simpa only [CFC.rpow_eq_pow] using hri
  have hMinv : (S⁻¹ * B * S⁻¹)⁻¹ = S * B⁻¹ * S := by
    simp only [Matrix.mul_inv_rev, inv_inv_of_posDef hS, Matrix.mul_assoc]
  dsimp only [geomMeanWeighted]
  rw [← hA.posSemidef.inv_sqrt, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    inv_inv_of_posDef hS, hMrpow_inv, hMinv]
  simp only [Matrix.mul_assoc]

/-- Invertible congruence identity for the weighted geometric mean ([KuboAndo1980], §2 `(II)₀`):
`Cᴴ * geomMeanWeighted t A B * C = geomMeanWeighted t (Cᴴ * A * C) (Cᴴ * B * C)`. -/
theorem geomMeanWeighted_conj_eq {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef)
    {C : Matrix n n 𝕜} (hC : IsUnit C.det) (t : ℝ) :
    Cᴴ * geomMeanWeighted t A B * C = geomMeanWeighted t (Cᴴ * A * C) (Cᴴ * B * C) := by
  have hCA : (Cᴴ * A * C).PosDef := conj_posDef hA hC
  obtain ⟨_, hSH, hSinvH, _, _, hSSinv, hSinvS, _⟩ := sqrt_conj_aux hA
  obtain ⟨_, _, hS'invH, _, hS'invA', hS'S'inv, hS'invS', _⟩ := sqrt_conj_aux hCA
  set S : Matrix n n 𝕜 := CFC.sqrt A
  set S' : Matrix n n 𝕜 := CFC.sqrt (Cᴴ * A * C)
  set U : Matrix n n 𝕜 := S'⁻¹ * Cᴴ * S
  have hU_mem : U ∈ unitaryGroup n 𝕜 := by
    rw [mem_unitaryGroup_iff]
    calc
      U * star U = S'⁻¹ * Cᴴ * (S * S) * C * S'⁻¹ := by
            simp only [U, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
              hSH, hS'invH, Matrix.mul_assoc]
      _ = S'⁻¹ * (Cᴴ * A * C) * S'⁻¹ := by
            rw [sqrt_eq_self_sq hA.posSemidef]
            simp only [Matrix.mul_assoc]
      _ = 1 := hS'invA'
  have hM : (S⁻¹ * B * S⁻¹).PosSemidef := by
    simpa only [hSinvH] using hB.conjTranspose_mul_mul_same S⁻¹
  have hU_conj : U * (S⁻¹ * B * S⁻¹) * Uᴴ = S'⁻¹ * (Cᴴ * B * C) * S'⁻¹ := by
    have hUS : U * S⁻¹ = S'⁻¹ * Cᴴ := by
      simp only [U, Matrix.mul_assoc, hSSinv, Matrix.mul_one]
    have hSU : S⁻¹ * Uᴴ = C * S'⁻¹ := by
      simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, hSH, hS'invH,
        ← Matrix.mul_assoc, hSinvS, Matrix.one_mul]
    calc
      U * (S⁻¹ * B * S⁻¹) * Uᴴ = (U * S⁻¹) * B * (S⁻¹ * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = S'⁻¹ * (Cᴴ * B * C) * S'⁻¹ := by
            rw [hUS, hSU]
            simp only [Matrix.mul_assoc]
  have hS'U : S' * U = Cᴴ * S := by
    simp only [U, ← Matrix.mul_assoc, hS'S'inv, Matrix.one_mul]
  have hUS' : Uᴴ * S' = S * C := by
    simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, hSH, hS'invH, Matrix.mul_assoc,
      hS'invS', Matrix.mul_one]
  dsimp only [geomMeanWeighted]
  rw [← hU_conj, conj_unitary_rpow hU_mem hM.nonneg t]
  calc
    Cᴴ * (S * CFC.rpow (S⁻¹ * B * S⁻¹) t * S) * C
        = (Cᴴ * S) * CFC.rpow (S⁻¹ * B * S⁻¹) t * (S * C) := by simp only [Matrix.mul_assoc]
    _ = (S' * U) * CFC.rpow (S⁻¹ * B * S⁻¹) t * (Uᴴ * S') := by rw [hS'U, hUS']
    _ = S' * (U * CFC.rpow (S⁻¹ * B * S⁻¹) t * Uᴴ) * S' := by simp only [Matrix.mul_assoc]

private theorem geomMeanWeighted_le_affine {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    geomMeanWeighted t A B ≤ (1 - t) • A + t • B := by
  obtain ⟨_, hSH, _, hSS, _, hSSinv, hSinvS, _⟩ := sqrt_conj_aux hA
  set S : Matrix n n 𝕜 := CFC.sqrt A
  set M : Matrix n n 𝕜 := S⁻¹ * B * S⁻¹
  have hM : M.PosDef := geomMeanWeighted_mid_posDef hA hB
  have hM_rpow : CFC.rpow M t = cfc (fun x : ℝ => x ^ t) M := by
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hM.posSemidef.nonneg]
  have hle_M : CFC.rpow M t ≤ (1 - t) • 1 + t • M := by
    rw [hM_rpow, show (1 - t) • (1 : Matrix n n 𝕜) + t • M = cfc (fun x : ℝ => (1 - t) + t * x) M
      from (hM.isHermitian.cfc_affine (1 - t) t).symm, hM.isHermitian.cfc_le_cfc_iff]
    intro i
    have hi : 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos i
    have hyoung := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht1) ht0 zero_le_one
      hi.le (sub_add_cancel 1 t)
    simpa only [Real.one_rpow, one_mul, mul_one] using hyoung
  have hconj := conj_le_conj hle_M S
  rw [hSH] at hconj
  have hright : S * ((1 - t) • (1 : Matrix n n 𝕜) + t • M) * S = (1 - t) • A + t • B := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hSS]
    have hSMS : S * M * S = B := by
      calc
        S * M * S = (S * S⁻¹) * B * (S⁻¹ * S) := by simp only [M, Matrix.mul_assoc]
        _ = B := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
    rw [hSMS]
  rwa [hright] at hconj

/-- **Weighted operator HM–GM–AM inequality** for `t ∈ [0, 1]`:
`((1 - t) • A⁻¹ + t • B⁻¹)⁻¹ ≤ geomMeanWeighted t A B ≤ (1 - t) • A + t • B`
(proved directly from scalar Young's inequality; distinct from [KuboAndo1980] Theorem 4.5, which
applies to symmetric means such as `t = 1 / 2`). -/
theorem operator_weighted_hm_gm_am_ineq {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • A⁻¹ + t • B⁻¹)⁻¹ ≤ geomMeanWeighted t A B ∧
      geomMeanWeighted t A B ≤ (1 - t) • A + t • B := by
  refine ⟨?_, geomMeanWeighted_le_affine hA hB ht0 ht1⟩
  have hdual := geomMeanWeighted_le_affine hA.inv hB.inv ht0 ht1
  have hinv := inv_le_inv_of_le (geomMeanWeighted_posDef hA.inv hB.inv t) hdual
  rwa [← geomMeanWeighted_inv hA hB t, inv_inv_of_posDef (geomMeanWeighted_posDef hA hB t)] at hinv

end GeomMeanWeighted

/-! ### Operator geometric mean -/

section GeomMean

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [DecidableEq n]

/-- The **operator geometric mean** of matrices `A` and `B` ([KuboAndo1980], §2, Eq. (2.6)):
`geomMean A B = S * CFC.sqrt (S⁻¹ * B * S⁻¹) * S` where `S := CFC.sqrt A`.
Matches [KuboAndo1980] for `A.PosDef` and `B.PosSemidef`; outside this domain `S⁻¹` falls back to
`Matrix.inv` (`nonsing_inv`), which returns `0` on singular `A`. -/
@[expose] noncomputable def geomMean (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  let S := CFC.sqrt A
  S * CFC.sqrt (S⁻¹ * B * S⁻¹) * S

/-- Midpoint `t = 1 / 2`: `geomMeanWeighted (1 / 2) A B = geomMean A B`. -/
theorem geomMeanWeighted_half {A B : Matrix n n 𝕜} :
    geomMeanWeighted (1 / 2) A B = geomMean A B := by
  simp only [geomMeanWeighted, geomMean, CFC.rpow_eq_pow, CFC.sqrt_eq_rpow]

/-- The geometric mean of a positive definite matrix and a positive semidefinite matrix is
positive semidefinite. -/
theorem geomMean_posSemidef {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) :
    (geomMean A B).PosSemidef := by
  obtain ⟨_, hSH, hSinvH, _, _, _, _, _⟩ := sqrt_conj_aux hA
  set S : Matrix n n 𝕜 := CFC.sqrt A
  -- Keep `hB` active so callers do not rely on `CFC.sqrt` outside the PSD domain.
  have _ : (S⁻¹ * B * S⁻¹).PosSemidef := by
    simpa only [hSinvH] using hB.conjTranspose_mul_mul_same S⁻¹
  have hR : (CFC.sqrt (S⁻¹ * B * S⁻¹)).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  simpa only [geomMean, hSH] using hR.conjTranspose_mul_mul_same S

/-- The geometric mean of two positive definite matrices is positive definite. -/
theorem geomMean_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B).PosDef := by
  simpa only [geomMeanWeighted_half] using geomMeanWeighted_posDef hA hB (1 / 2)

/-- **Riccati equation** for the operator geometric mean:
`geomMean A B * A⁻¹ * geomMean A B = B` for `A.PosDef` and `B.PosSemidef`. -/
theorem geomMean_mul_inv_mul_eq {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) :
    geomMean A B * A⁻¹ * geomMean A B = B := by
  obtain ⟨_, _, hSinvH, _, _, hSSinv, hSinvS, hSinv2⟩ := sqrt_conj_aux hA
  set S : Matrix n n 𝕜 := CFC.sqrt A
  have hM : (S⁻¹ * B * S⁻¹).PosSemidef := by
    simpa only [hSinvH] using hB.conjTranspose_mul_mul_same S⁻¹
  set R : Matrix n n 𝕜 := CFC.sqrt (S⁻¹ * B * S⁻¹)
  have hRR : R * R = S⁻¹ * B * S⁻¹ := sqrt_eq_self_sq hM
  calc
    geomMean A B * A⁻¹ * geomMean A B
        = (S * R * S) * (S⁻¹ * S⁻¹) * (S * R * S) := by rw [geomMean, ← hSinv2]
    _ = S * R * (S * S⁻¹) * (S⁻¹ * S) * R * S := by simp only [Matrix.mul_assoc]
    _ = S * (R * R) * S := by
          rw [hSSinv, hSinvS, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (S * S⁻¹) * B * (S⁻¹ * S) := by
          rw [hRR]
          simp only [Matrix.mul_assoc]
    _ = B := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]

/-- **Riccati uniqueness** for the operator geometric mean: if `A.PosDef`, `X.PosSemidef`, and
`X * A⁻¹ * X = B`, then `X = geomMean A B`. -/
theorem eq_geomMean_of_posSemidef_mul_inv_mul_eq {A B X : Matrix n n 𝕜} (hA : A.PosDef)
    (hX : X.PosSemidef) (h : X * A⁻¹ * X = B) : X = geomMean A B := by
  obtain ⟨_, _, hSinvH, _, _, hSSinv, hSinvS, hSinv2⟩ := sqrt_conj_aux hA
  set S : Matrix n n 𝕜 := CFC.sqrt A
  have hY : (S⁻¹ * X * S⁻¹).PosSemidef := by
    simpa only [hSinvH] using hX.conjTranspose_mul_mul_same S⁻¹
  have hYY : (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹) = S⁻¹ * B * S⁻¹ := by
    calc
      (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹)
          = S⁻¹ * (X * (S⁻¹ * S⁻¹) * X) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * B * S⁻¹ := by rw [hSinv2, h]
  have hsqrt : CFC.sqrt (S⁻¹ * B * S⁻¹) = S⁻¹ * X * S⁻¹ :=
    CFC.sqrt_unique hYY hY.nonneg
  dsimp only [geomMean]
  rw [hsqrt]
  calc
    X = (S * S⁻¹) * X * (S⁻¹ * S) := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
    _ = S * (S⁻¹ * X * S⁻¹) * S := by simp only [Matrix.mul_assoc]

/-- **`2 × 2` Block Schur Maximality**: for `A.PosDef` and `B.PosSemidef`, `geomMean A B` is the
greatest matrix `X` in the Loewner order such that the `2 × 2` block matrix `fromBlocks A X X B`
is positive semidefinite (an algebraic Schur-complement characterization proved directly here). -/
theorem isGreatest_fromBlocks_geomMean {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosSemidef) :
    IsGreatest {X : Matrix n n 𝕜 | (fromBlocks A X X B).PosSemidef} (geomMean A B) := by
  let _ := hA.isUnit.invertible
  refine ⟨?_, fun X hX => ?_⟩
  · have hfrom := PosDef.fromBlocks₁₁ (geomMean A B) B hA
    have hgmH : (geomMean A B).IsHermitian := (geomMean_posSemidef hA hB).isHermitian
    rw [hgmH.eq] at hfrom
    refine hfrom.mpr ?_
    rw [geomMean_mul_inv_mul_eq hA hB, sub_self]
    exact PosSemidef.zero
  · have hX_herm : X.IsHermitian := by
      have hh : (fromBlocks A X X B)ᴴ = fromBlocks A X X B := hX.isHermitian.eq
      rw [fromBlocks_conjTranspose, fromBlocks_inj] at hh
      exact hh.2.1
    have hfrom := (PosDef.fromBlocks₁₁ X B hA).mp (by rwa [hX_herm.eq])
    rw [hX_herm.eq] at hfrom
    have hXAX : X * A⁻¹ * X ≤ B := Matrix.le_iff.mpr hfrom
    obtain ⟨_, hSH, hSinvH, _, _, hSSinv, hSinvS, hSinv2⟩ := sqrt_conj_aux hA
    set S : Matrix n n 𝕜 := CFC.sqrt A
    have hY_herm : (S⁻¹ * X * S⁻¹).IsHermitian := by
      simpa only [hSinvH] using isHermitian_conjTranspose_mul_mul S⁻¹ hX_herm
    have hY2_le : (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹) ≤ S⁻¹ * B * S⁻¹ := by
      have hconj := conj_le_conj hXAX S⁻¹
      rw [hSinvH] at hconj
      calc
        (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹)
            = S⁻¹ * (X * (S⁻¹ * S⁻¹) * X) * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = S⁻¹ * (X * A⁻¹ * X) * S⁻¹ := by rw [hSinv2]
        _ ≤ S⁻¹ * B * S⁻¹ := hconj
    have hM : (S⁻¹ * B * S⁻¹).PosSemidef := by
      simpa only [hSinvH] using hB.conjTranspose_mul_mul_same S⁻¹
    have hY2 : ((S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹)).PosSemidef := by
      simpa only [hY_herm.eq] using posSemidef_conjTranspose_mul_self (S⁻¹ * X * S⁻¹)
    have hY_le : S⁻¹ * X * S⁻¹ ≤ CFC.sqrt (S⁻¹ * B * S⁻¹) :=
      (isHermitian_le_sqrt_sq hY_herm).trans (loewnerHeinz_sqrt hY2.nonneg hY2_le)
    have hback := conj_le_conj hY_le S
    rw [hSH] at hback
    have hleft : S * (S⁻¹ * X * S⁻¹) * S = X := by
      calc
        S * (S⁻¹ * X * S⁻¹) * S = (S * S⁻¹) * X * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
    rwa [hleft] at hback

/-- Symmetry of the operator geometric mean ([KuboAndo1980], §2, p. 207):
`geomMean A B = geomMean B A`. -/
theorem geomMean_comm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    geomMean A B = geomMean B A := by
  simpa only [geomMeanWeighted_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    (geomMeanWeighted_symm hA hB (1 / 2)).symm

/-- Self-adjointness of the operator geometric mean ([KuboAndo1980], §4, Eq. (4.1); by symmetry
of `#`, this also matches self-duality in Eq. (4.2) and Corollary 4.3):
`(geomMean A B)⁻¹ = geomMean A⁻¹ B⁻¹`. -/
theorem geomMean_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B)⁻¹ = geomMean A⁻¹ B⁻¹ := by
  simpa only [geomMeanWeighted_half] using geomMeanWeighted_inv hA hB (1 / 2)

/-- Idempotence of the operator geometric mean ([KuboAndo1980], Theorem 3.3):
`geomMean A A = A` for positive definite `A`. -/
theorem geomMean_self {A : Matrix n n 𝕜} (hA : A.PosDef) : geomMean A A = A := by
  simpa only [geomMeanWeighted_half] using geomMeanWeighted_self hA (1 / 2)

/-- Bilinear positive scaling of the operator geometric mean:
`geomMean (α • A) (β • B) = Real.sqrt (α * β) • geomMean A B` for `0 < α` and `0 ≤ β`. -/
theorem geomMean_smul_smul {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    geomMean (α • A) (β • B) = Real.sqrt (α * β) • geomMean A B := by
  obtain ⟨hS, _, hSinvH, hSS, _, _, _, _⟩ := sqrt_conj_aux hA
  set S : Matrix n n 𝕜 := CFC.sqrt A
  have hSα : CFC.sqrt (α • A) = Real.sqrt α • S := by
    refine CFC.sqrt_unique ?_ (hS.posSemidef.smul (Real.sqrt_nonneg α)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hα.le, hSS]
  have hM : (S⁻¹ * B * S⁻¹).PosSemidef := by
    simpa only [hSinvH] using hB.conjTranspose_mul_mul_same S⁻¹
  have hM_conj : (Real.sqrt α • S)⁻¹ * (β • B) * (Real.sqrt α • S)⁻¹ =
      (β / α) • (S⁻¹ * B * S⁻¹) := by
    rw [smul_inv_real (Real.sqrt_pos.mpr hα).ne' S]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc
      (Real.sqrt α)⁻¹ * (β * (Real.sqrt α)⁻¹)
          = β * (Real.sqrt α * Real.sqrt α)⁻¹ := by ring
      _ = β / α := by rw [Real.mul_self_sqrt hα.le, div_eq_mul_inv]
  have hR : CFC.sqrt ((β / α) • (S⁻¹ * B * S⁻¹)) =
      Real.sqrt (β / α) • CFC.sqrt (S⁻¹ * B * S⁻¹) := by
    refine CFC.sqrt_unique ?_ ((CFC.sqrt_nonneg _).posSemidef.smul (Real.sqrt_nonneg _)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (div_nonneg hβ hα.le), sqrt_eq_self_sq hM]
  dsimp only [geomMean]
  rw [hSα, hM_conj, hR]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Real.sqrt_div hβ, Real.sqrt_mul hα.le]
  have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  field_simp

/-- Positive homogeneity of the operator geometric mean ([KuboAndo1980], §2, Eq. (2.1)):
`geomMean (α • A) (α • B) = α • geomMean A B` for `0 < α`. -/
theorem geomMean_smul {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) {α : ℝ}
    (hα : 0 < α) : geomMean (α • A) (α • B) = α • geomMean A B := by
  rw [geomMean_smul_smul hA hB hα hα.le, Real.sqrt_mul_self hα.le]

/-- Loewner monotonicity of the operator geometric mean ([KuboAndo1980], §2, property (I)). -/
theorem geomMean_mono {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hB₁ : B₁.PosSemidef)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : geomMean A₁ B₁ ≤ geomMean A₂ B₂ := by
  have hA₂ : A₂.PosDef := posDef_of_le hA₁ hA
  have hB₂ : B₂.PosSemidef := by
    simpa only [add_sub_cancel] using hB₁.add (Matrix.le_iff.mp hB)
  have hmem := (isGreatest_fromBlocks_geomMean hA₁ hB₁).1
  have hdiag : (fromBlocks (A₂ - A₁) 0 0 (B₂ - B₁)).PosSemidef :=
    fromBlocks_posSemidef_diagonal _ _ (Matrix.le_iff.mp hA) (Matrix.le_iff.mp hB)
  have hsum : (fromBlocks A₂ (geomMean A₁ B₁) (geomMean A₁ B₁) B₂).PosSemidef := by
    have heq : fromBlocks A₂ (geomMean A₁ B₁) (geomMean A₁ B₁) B₂ =
        fromBlocks A₁ (geomMean A₁ B₁) (geomMean A₁ B₁) B₁ +
          fromBlocks (A₂ - A₁) 0 0 (B₂ - B₁) := by
      simp only [fromBlocks_add, add_zero, add_sub_cancel]
    rw [heq]
    exact hmem.add hdiag
  exact (isGreatest_fromBlocks_geomMean hA₂ hB₂).2 hsum

/-- **Transformer inequality** for the operator geometric mean ([KuboAndo1980], Theorem 3.5,
property (II')) for rectangular `C : Matrix n m 𝕜` with `(Cᴴ * A * C).PosDef`. -/
theorem geomMean_conj_le [Fintype m] [DecidableEq m] {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosSemidef) (C : Matrix n m 𝕜) (hCA : (Cᴴ * A * C).PosDef) :
    Cᴴ * geomMean A B * C ≤ geomMean (Cᴴ * A * C) (Cᴴ * B * C) := by
  have hCB : (Cᴴ * B * C).PosSemidef := hB.conjTranspose_mul_mul_same C
  have hconj := fromBlocks_diag_conj_posSemidef (isGreatest_fromBlocks_geomMean hA hB).1 C
  exact (isGreatest_fromBlocks_geomMean hCA hCB).2 hconj

/-- **Transformer identity** for the operator geometric mean ([KuboAndo1980], §2, property
`(II)₀`) under invertible square congruence `IsUnit C.det`. -/
theorem geomMean_conj_eq {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosSemidef)
    {C : Matrix n n 𝕜} (hC : IsUnit C.det) :
    Cᴴ * geomMean A B * C = geomMean (Cᴴ * A * C) (Cᴴ * B * C) := by
  simpa only [geomMeanWeighted_half] using geomMeanWeighted_conj_eq hA hB hC (1 / 2)

/-- Joint superadditivity of the operator geometric mean ([KuboAndo1980], Theorem 3.5,
property (I')). -/
theorem geomMean_superadd {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hB₁ : B₁.PosSemidef)
    (hA₂ : A₂.PosDef) (hB₂ : B₂.PosSemidef) :
    geomMean A₁ B₁ + geomMean A₂ B₂ ≤ geomMean (A₁ + A₂) (B₁ + B₂) := by
  have h1 := (isGreatest_fromBlocks_geomMean hA₁ hB₁).1
  have h2 := (isGreatest_fromBlocks_geomMean hA₂ hB₂).1
  have hsum : (fromBlocks (A₁ + A₂) (geomMean A₁ B₁ + geomMean A₂ B₂)
      (geomMean A₁ B₁ + geomMean A₂ B₂) (B₁ + B₂)).PosSemidef := by
    simpa only [fromBlocks_add] using h1.add h2
  exact (isGreatest_fromBlocks_geomMean (hA₁.add hA₂) (hB₁.add hB₂)).2 hsum

/-- Joint concavity of the operator geometric mean under nonnegative real weights. -/
theorem geomMean_concave {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hB₁ : B₁.PosSemidef)
    (hA₂ : A₂.PosDef) (hB₂ : B₂.PosSemidef) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s • geomMean A₁ B₁ + t • geomMean A₂ B₂ ≤ geomMean (s • A₁ + t • A₂) (s • B₁ + t • B₂) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp only [zero_smul, add_zero, geomMean, CFC.sqrt_zero, Matrix.zero_mul, le_refl]
    · simp only [zero_smul, zero_add, geomMean_smul hA₂ hB₂ ht_pos, le_refl]
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp only [zero_smul, add_zero, geomMean_smul hA₁ hB₁ hs_pos, le_refl]
    · rw [← geomMean_smul hA₁ hB₁ hs_pos, ← geomMean_smul hA₂ hB₂ ht_pos]
      exact geomMean_superadd (hA₁.smul hs_pos) (hB₁.smul hs_pos.le)
        (hA₂.smul ht_pos) (hB₂.smul ht_pos.le)

/-- **Operator AM–GM–HM inequality** ([KuboAndo1980], §2 p. 207 and Theorem 4.5 for `#`):
for positive definite `A` and `B`,
`(2 : ℝ) • parallelSum A B ≤ geomMean A B` and `geomMean A B ≤ (1 / 2 : ℝ) • (A + B)`. -/
theorem operator_hm_gm_am_ineq {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (2 : ℝ) • parallelSum A B ≤ geomMean A B ∧ geomMean A B ≤ (1 / 2 : ℝ) • (A + B) := by
  have hw := operator_weighted_hm_gm_am_ineq hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hL : ((1 / 2 : ℝ) • (A⁻¹ + B⁻¹))⁻¹ = (2 : ℝ) • parallelSum A B := by
    rw [smul_inv_real (by norm_num : (1 / 2 : ℝ) ≠ 0), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
    rfl
  rw [hhalf, ← smul_add, hL, ← smul_add, geomMeanWeighted_half] at hw
  exact hw

/-- **Parallel-sum / geometric-mean interchange inequality** ([KuboAndo1980], Theorem 4.8,
property `(I'')` specialized to `#`):
`geomMean (parallelSum A C) (parallelSum B D) ≤ parallelSum (geomMean A B) (geomMean C D)`. -/
theorem geomMean_parallelSum_le_parallelSum_geomMean {A B C D : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hC : C.PosDef) (hD : D.PosDef) :
    geomMean (parallelSum A C) (parallelSum B D) ≤ parallelSum (geomMean A B) (geomMean C D) := by
  have h1 : (geomMean A B)⁻¹ + (geomMean C D)⁻¹ ≤ geomMean (A⁻¹ + C⁻¹) (B⁻¹ + D⁻¹) := by
    rw [geomMean_inv hA hB, geomMean_inv hC hD]
    exact geomMean_superadd hA.inv hB.inv.posSemidef hC.inv hD.inv.posSemidef
  have hinv := inv_le_inv_of_le ((geomMean_posDef hA hB).inv.add (geomMean_posDef hC hD).inv) h1
  rwa [geomMean_inv (hA.inv.add hC.inv) (hB.inv.add hD.inv)] at hinv

/-- Positive-semidefinite block-Schur upper bound for the geometric mean: for
`(fromBlocks A X X B).PosSemidef`, `X ≤ geomMean (A + ε • 1) (B + ε • 1)` for every `ε > 0`. -/
theorem le_geomMean_add_smul_one_of_posSemidef_fromBlocks {A B X : Matrix n n 𝕜}
    (hM : (fromBlocks A X X B).PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    X ≤ geomMean (A + ε • 1) (B + ε • 1) := by
  have hA : A.PosSemidef := by
    simpa only [show (fromBlocks A X X B).submatrix Sum.inl Sum.inl = A by ext i j; rfl] using
      hM.submatrix Sum.inl
  have hB : B.PosSemidef := by
    simpa only [show (fromBlocks A X X B).submatrix Sum.inr Sum.inr = B by ext i j; rfl] using
      hM.submatrix Sum.inr
  have hAε : (A + ε • 1).PosDef := (PosDef.one.smul hε).posSemidef_add hA
  have hBε : (B + ε • 1).PosSemidef := hB.add (PosDef.one.posSemidef.smul hε.le)
  have hMε : (fromBlocks (A + ε • 1) X X (B + ε • 1)).PosSemidef := by
    have heq : fromBlocks (A + ε • 1) X X (B + ε • 1) =
        fromBlocks A X X B + fromBlocks (ε • 1) 0 0 (ε • 1) := by
      simp only [fromBlocks_add, add_zero]
    rw [heq]
    exact hM.add (fromBlocks_posSemidef_diagonal _ _
      (PosDef.one.posSemidef.smul hε.le) (PosDef.one.posSemidef.smul hε.le))
  exact (isGreatest_fromBlocks_geomMean hAε hBε).2 hMε

/-- Positive-semidefinite regularization of the transformer inequality for the geometric mean:
holds for arbitrary (possibly singular) `C : Matrix n m 𝕜` after adding `ε • 1`. -/
theorem geomMean_conj_le_add_smul_one [Fintype m] [DecidableEq m] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) (C : Matrix n m 𝕜) {ε : ℝ} (hε : 0 < ε) :
    Cᴴ * geomMean A B * C ≤ geomMean (Cᴴ * A * C + ε • 1) (Cᴴ * B * C + ε • 1) := by
  have hconj := fromBlocks_diag_conj_posSemidef (isGreatest_fromBlocks_geomMean hA hB).1 C
  exact le_geomMean_add_smul_one_of_posSemidef_fromBlocks hconj hε

end GeomMean

section Examples

private example :
    geomMean !![(4 : ℝ), 0; 0, 9] !![(9 : ℝ), 0; 0, 4] = (6 : ℝ) • 1 ∧
      geomMean !![(1 : ℝ), 1; 1, 2] !![(2 : ℝ), -2; -2, 4] = !![(1 : ℝ), 0; 0, 2] := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 9]
    let X : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • 1
    have hA : A.PosDef := by
      rw [show A = diagonal ![4, 9] by ext i j; fin_cases i <;> fin_cases j <;> rfl]
      exact PosDef.diagonal fun i => by fin_cases i <;> norm_num
    have hAinv : A⁻¹ = !![(1 / 4 : ℝ), 0; 0, 1 / 9] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    have hX : X.PosSemidef := PosDef.one.posSemidef.smul (by norm_num)
    refine (eq_geomMean_of_posSemidef_mul_inv_mul_eq hA hX ?_).symm
    rw [hAinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X]
  · let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 2]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    have hEA : Eᴴ * 1 * E = A := by
      rw [Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, E, A]
    have hA : A.PosDef := by
      rw [← hEA]
      exact conj_posDef PosDef.one (by simp [E])
    have hAinv : A⁻¹ = !![(2 : ℝ), -1; -1, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    have hX : X.PosSemidef := by
      rw [show X = diagonal ![1, 2] by ext i j; fin_cases i <;> fin_cases j <;> rfl]
      exact (PosDef.diagonal fun i => by fin_cases i <;> norm_num).posSemidef
    refine (eq_geomMean_of_posSemidef_mul_inv_mul_eq hA hX ?_).symm
    rw [hAinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X]

private example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; -Complex.I, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; Complex.I, 2]
    parallelSum A B = !![(1 / 4 : ℂ), 0; 0, 1 / 2] ∧
      geomMean A !![(2 : ℂ), -2 * Complex.I; 2 * Complex.I, 4] = !![(1 : ℂ), 0; 0, 2] := by
  intro A B
  have hAinv : A⁻¹ = !![(2 : ℂ), -Complex.I; Complex.I, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, A, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.isValue,
      Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    all_goals norm_num [Complex.I_mul_I]
    ring
  have hBinv : B⁻¹ = !![(2 : ℂ), Complex.I; -Complex.I, 1] := by
    have hBA : B = Aᵀ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hBA, ← Matrix.transpose_nonsing_inv, hAinv]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_, ?_⟩
  · dsimp only [parallelSum]
    rw [hAinv, hBinv]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · let E : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 0, 1]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    have hEA : Eᴴ * 1 * E = A := by
      rw [Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, E, A, of_apply,
          cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.isValue,
          Fin.reduceFinMk, RCLike.star_def, Complex.conj_I] <;>
        norm_num [Complex.I_mul_I]
    have hA : A.PosDef := by
      rw [← hEA]
      exact conj_posDef PosDef.one (by simp [E])
    have hX : X.PosSemidef := by
      rw [show X = diagonal ![1, 2] by ext i j; fin_cases i <;> fin_cases j <;> rfl]
      exact (PosDef.diagonal fun i => by fin_cases i <;> norm_num).posSemidef
    refine (eq_geomMean_of_posSemidef_mul_inv_mul_eq hA hX ?_).symm
    rw [hAinv]
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp only [Matrix.mul_apply, Fin.sum_univ_two, X, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, Fin.reduceFinMk]
    all_goals norm_num [Complex.I_mul_I]
    ring

end Examples

end Cslib.ForMathlib.Matrix
