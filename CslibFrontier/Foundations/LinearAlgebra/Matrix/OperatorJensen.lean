/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, Hansen–Pedersen operator Jensen and Loewner–Heinz inequalities)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockCFC
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonal
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hansen's Inequality, Hansen–Pedersen's Operator Jensen Inequality, and Löwner–Heinz

This module formalizes Hansen's operator inequality [Hansen1980], the Hansen–Pedersen operator
Jensen characterizations and inequalities [HansenPedersen1982], and the Löwner–Heinz theorem for
finite-dimensional matrices over any `RCLike` scalar field `𝕜` (covering both `ℝ` and `ℂ`
uniformly) using Mathlib's Loewner order (`MatrixOrder`) and continuous functional calculus (`cfc`,
`CFC.sqrt`).

## Main results

1. **Resolvent kernel:**
   * `Cslib.ForMathlib.Matrix.add_smul_one_inv_le_add_smul_one_inv`,
     `Cslib.ForMathlib.Matrix.cfc_div_add_le`: for `0 ≤ A ≤ B` and `0 < s`,
     `(B + s • 1)⁻¹ ≤ (A + s • 1)⁻¹` and
     `cfc (fun t => t / (t + s)) A ≤ cfc (fun t => t / (t + s)) B` (using
     `Cslib.ForMathlib.Matrix.inv_le_inv_of_le` from
     `CslibFrontier.Foundations.LinearAlgebra.Matrix.Order`).
   * `Cslib.ForMathlib.Matrix.hansen_div_add`: rectangular `2 × 2` block Schur-complement proof of
     `Aᴴ * cfc (fun t => t / (t + s)) T * A ≤ cfc (fun t => t / (t + s)) (Aᴴ * T * A)` for
     `0 ≤ T`, `Aᴴ * A ≤ 1`, and `0 < s`.
2. **Hansen–Pedersen operator Jensen characterizations ([Hansen1980], [HansenPedersen1982]):**
   * `Cslib.ForMathlib.Matrix.hansenPedersen_concave_tfae` and
     `Cslib.ForMathlib.Matrix.hansenPedersen_convex_tfae`: finite-matrix generalization of
     Theorem 2.1 of [HansenPedersen1982] (for any `I ⊆ ℝ` with `0 ∈ I`, placing `0 ≤ f 0`,
     resp. `f 0 ≤ 0`, inside clause 1 just as Theorem 2.1(i) places `f(0) ≤ 0`): operator
     concavity (resp. operator convexity) on `I` together with `0 ≤ f 0` (resp. `f 0 ≤ 0`), the
     single-contraction inequality `Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A)`, finite contractions
     `∑ (A i)ᴴ * A i ≤ 1`, and orthogonal projections `P * P = P` are equivalent. In finite matrix
     dimensions `cfc f T` is defined for all `f : ℝ → ℝ` without continuity, so these four-way
     equivalences hold for arbitrary `f : ℝ → ℝ`.
   * `Cslib.ForMathlib.Matrix.hansenPedersen_isometry_tfae`: the same equivalence on any `I ⊆ ℝ`,
     without a sign constraint at `0`, under isometric weights `∑ (A i)ᴴ * A i = 1`.
   * `Cslib.ForMathlib.Matrix.hansenPedersen_monotone_iff`: two-way equivalence `(i) ↔ (vi)` of
     Theorem 2.5 of [HansenPedersen1982] (applied to `-f`) linking operator monotonicity and
     operator concavity for continuous `f ≥ 0` on `[0, ∞)`.
   * `Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone_smul`,
     `Cslib.ForMathlib.Matrix.hansen_of_operatorMonotone`: Hansen's inequality [Hansen1980] for
     operator monotone `f` on `[0, ∞)` with `0 ≤ f 0` (necessary; Theorem 2.5 of
     [HansenPedersen1982] assumes `f ≤ 0` and uses `f(0) ≤ 0` in `(vi) ⇒ (ii)` while noting that
     [Hansen1980] tacitly assumes `f(0) = 0`), first for `cfc f (c • (Aᴴ * T * A))` with `1 < c`
     and no continuity, then in the limit `c → 1` for continuous `f`.
   * `Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcave`,
     `Cslib.ForMathlib.Matrix.operatorJensen_of_operatorConcaveOn_eq_one`: rectangular
     arbitrary finite-index lifts, via block-diagonal stacking.
3. **Integral representations (via `cfc_setIntegral`):**
   * `Cslib.ForMathlib.Matrix.cfc_rpow_eq_setIntegral`: `t ^ p` for `p ∈ (0, 1)` as a resolvent
     Bochner integral of `t ↦ t / (t + s)`.
   * `Cslib.ForMathlib.Matrix.cfc_log_eq_setIntegral`: `Real.log` as a Bochner integral of
     `(1 + s)⁻¹ • 1 - (A + s • 1)⁻¹`.
4. **Power, square-root, and logarithm inequalities:**
   * `Cslib.ForMathlib.Matrix.hansen_rpow`, `Cslib.ForMathlib.Matrix.hansen_sqrt`,
     `Cslib.ForMathlib.Matrix.hansen_log`: Hansen's contraction/isometry inequalities for `t ^ p`
     (`p ∈ [0, 1]`), `CFC.sqrt`, and `Real.log`.
   * `Cslib.ForMathlib.Matrix.operatorJensen_rpow`, `Cslib.ForMathlib.Matrix.operatorJensen_sqrt`,
     `Cslib.ForMathlib.Matrix.operatorJensen_log`: Hansen–Pedersen operator Jensen inequalities.
   * `Cslib.ForMathlib.Matrix.concaveOn_cfc_rpow`, `Cslib.ForMathlib.Matrix.concaveOn_sqrt`,
     `Cslib.ForMathlib.Matrix.concaveOn_cfc_log`: operator concavity.
   * `Cslib.ForMathlib.Matrix.loewnerHeinz_rpow`, `Cslib.ForMathlib.Matrix.loewnerHeinz_sqrt`,
     `Cslib.ForMathlib.Matrix.loewnerHeinz_log`: the Löwner–Heinz theorem for `t ^ p`, `CFC.sqrt`,
     and `Real.log`.

## Implementation notes

* `Cslib.ForMathlib.Matrix.instMatrixNormedAlgebraReal` provides `NormedAlgebra ℝ (Matrix n n 𝕜)`
  under `open scoped Matrix.Norms.L2Operator Cslib.ForMathlib.Matrix`; callers of
  `cfc_rpow_eq_setIntegral` and `cfc_log_eq_setIntegral` must open both scopes.

## References

* [F. Hansen, *An Operator Inequality*][Hansen1980]
* [F. Hansen and G. K. Pedersen, *Jensen's Inequality for Operators and Löwner's
  Theorem*][HansenPedersen1982]
-/

public section

open _root_.Matrix Finset Filter MeasureTheory Topology
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Cslib.ForMathlib.Matrix

/-- Scoped `NormedAlgebra ℝ (Matrix n n 𝕜)` instance induced by the `L2Operator` norm.
Callers of `cfc_rpow_eq_setIntegral` and `cfc_log_eq_setIntegral` need
`open scoped Matrix.Norms.L2Operator Cslib.ForMathlib.Matrix`. -/
noncomputable scoped instance (priority := 100) instMatrixNormedAlgebraReal
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] :
    NormedAlgebra ℝ (Matrix n n 𝕜) where
  norm_smul_le r A := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

/-! ### Private spectral, block-diagonal, unitary, and integral helpers -/

section Helpers

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

/-- The real-linear congruence map `T ↦ Aᴴ * T * A`. -/
private def conjLinearMap (A : Matrix m n 𝕜) : Matrix m m 𝕜 →ₗ[ℝ] Matrix n n 𝕜 where
  toFun T := Aᴴ * T * A
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private theorem conjTranspose_mul_setIntegral_mul (A : Matrix m n 𝕜) {F : ℝ → Matrix m m 𝕜}
    {S : Set ℝ} {μ : Measure ℝ} (hF : IntegrableOn F S μ) :
    Aᴴ * (∫ s in S, F s ∂μ) * A = ∫ s in S, (Aᴴ * F s * A) ∂μ :=
  (ContinuousLinearMap.integral_comp_comm
    ⟨conjLinearMap A, (conjLinearMap A).continuous_of_finiteDimensional⟩ hF).symm

private theorem integrableOn_conjTranspose_mul_mul (A : Matrix m n 𝕜) {F : ℝ → Matrix m m 𝕜}
    {S : Set ℝ} {μ : Measure ℝ} (hF : IntegrableOn F S μ) :
    IntegrableOn (fun s => Aᴴ * F s * A) S μ :=
  (⟨conjLinearMap A, (conjLinearMap A).continuous_of_finiteDimensional⟩ :
    Matrix m m 𝕜 →L[ℝ] Matrix n n 𝕜).integrable_comp hF

end Helpers

/-! ### Resolvent kernel -/

section Resolvent

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

omit [Fintype m] [DecidableEq m] in
/-- Monotonicity of the resolvent inverse kernel: for `0 ≤ A ≤ B` and `0 < s`,
`(B + s • 1)⁻¹ ≤ (A + s • 1)⁻¹`. -/
theorem add_smul_one_inv_le_add_smul_one_inv {A B : Matrix n n 𝕜}
    (hA : 0 ≤ A) (hAB : A ≤ B) {s : ℝ} (hs : 0 < s) :
    (B + s • (1 : Matrix n n 𝕜))⁻¹ ≤ (A + s • (1 : Matrix n n 𝕜))⁻¹ :=
  inv_le_inv_of_le
    (PosDef.posSemidef_add (Matrix.nonneg_iff_posSemidef.mp hA) (PosDef.one.smul hs))
    (add_le_add_left hAB _)

omit [Fintype m] [DecidableEq m] in
/-- Operator monotonicity of `t ↦ t / (t + s)` on positive semidefinite matrices for `0 < s`. -/
theorem cfc_div_add_le {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) {s : ℝ} (hs : 0 < s) :
    cfc (fun t : ℝ => t / (t + s)) A ≤ cfc (fun t : ℝ => t / (t + s)) B := by
  have hB : 0 ≤ B := hA.trans hAB
  rw [cfc_div_add_eq hA hs, cfc_div_add_eq hB hs]
  exact sub_le_sub_left
    (smul_le_smul_of_nonneg_left (add_smul_one_inv_le_add_smul_one_inv hA hAB hs) hs.le) 1

/-- Hansen's inequality [Hansen1980] for the resolvent kernel `t ↦ t / (t + s)` (`0 < s`) and a
contraction `Aᴴ * A ≤ 1`, proved directly by a `2 × 2` block Schur complement without taking
square roots. -/
theorem hansen_div_add {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    Aᴴ * cfc (fun t : ℝ => t / (t + s)) T * A ≤
      cfc (fun t : ℝ => t / (t + s)) (Aᴴ * T * A) := by
  have hATA : 0 ≤ Aᴴ * T * A := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same A)
  have hTs : (T + s • (1 : Matrix m m 𝕜)).PosDef :=
    PosDef.posSemidef_add (Matrix.nonneg_iff_posSemidef.mp hT) (PosDef.one.smul hs)
  have hBs : (Aᴴ * T * A + s • (1 : Matrix n n 𝕜)).PosDef :=
    PosDef.posSemidef_add (Matrix.nonneg_iff_posSemidef.mp hATA) (PosDef.one.smul hs)
  let : Invertible (T + s • (1 : Matrix m m 𝕜)) := hTs.isUnit.invertible
  let : Invertible (Aᴴ * T * A + s • (1 : Matrix n n 𝕜)) := hBs.isUnit.invertible
  let M1 : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
    (fromBlocks A 0 0 A)ᴴ *
      fromBlocks (T + s • (1 : Matrix m m 𝕜)) 1 1 (T + s • (1 : Matrix m m 𝕜))⁻¹ *
      fromBlocks A 0 0 A
  have hM1 : M1.PosSemidef := PosSemidef.conjTranspose_mul_mul_same
    (by
      simpa only [conjTranspose_one] using
        (PosDef.fromBlocks₁₁ (1 : Matrix m m 𝕜) (T + s • (1 : Matrix m m 𝕜))⁻¹ hTs).mpr (by
          simp only [conjTranspose_one, one_mul, mul_one, sub_self, PosSemidef.zero]))
    (fromBlocks A 0 0 A)
  let H : Matrix n n 𝕜 := 1 - Aᴴ * A
  let P2 : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fromBlocks (s • (1 : Matrix n n 𝕜)) 1 0 0
  let M2 : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := s⁻¹ • (P2ᴴ * fromBlocks H 0 0 0 * P2)
  have hM2 : M2.PosSemidef := Matrix.nonneg_iff_posSemidef.mp <| smul_nonneg (inv_nonneg.mpr hs.le)
    (Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.fromBlocks_posSemidef_diagonal _ _ (Matrix.le_iff.mp hA)
        (PosSemidef.zero : (0 : Matrix n n 𝕜).PosSemidef)).conjTranspose_mul_mul_same P2))
  have hsum : M1 + M2 = fromBlocks (Aᴴ * T * A + s • 1) 1 1
      (Aᴴ * (T + s • 1)⁻¹ * A + s⁻¹ • H) := by
    have hM1_blk : M1 = fromBlocks (Aᴴ * T * A + s • (Aᴴ * A)) (Aᴴ * A) (Aᴴ * A)
        (Aᴴ * (T + s • 1)⁻¹ * A) := by
      simp only [M1, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
        Matrix.one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, smul_zero]
    have hM2_blk : M2 = fromBlocks (s • H) H H (s⁻¹ • H) := by
      simp only [M2, P2, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_zero, conjTranspose_one, conjTranspose_smul, star_trivial,
        Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.fromBlocks_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
        inv_mul_cancel_left₀ hs.ne']
    rw [hM1_blk, hM2_blk, fromBlocks_add]
    congr 1 <;> simp only [H, smul_sub, add_assoc, add_sub_cancel]
  have hschur := (PosDef.fromBlocks₁₁ (1 : Matrix n n 𝕜)
    (Aᴴ * (T + s • 1)⁻¹ * A + s⁻¹ • H) hBs).mp <| by
      simpa only [conjTranspose_one] using hsum ▸ hM1.add hM2
  simp only [conjTranspose_one, one_mul, mul_one] at hschur
  have hsmul := smul_le_smul_of_nonneg_left (Matrix.le_iff.mpr hschur) hs.le
  rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at hsmul
  rw [cfc_div_add_eq hT hs, cfc_div_add_eq hATA hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.le_iff] at hsmul ⊢
  have heq : 1 - s • (Aᴴ * T * A + s • (1 : Matrix n n 𝕜))⁻¹ -
      (Aᴴ * A - s • (Aᴴ * (T + s • 1)⁻¹ * A)) =
      s • (Aᴴ * (T + s • 1)⁻¹ * A) + H - s • (Aᴴ * T * A + s • 1)⁻¹ := by
    simp only [H]
    abel
  simpa only [heq] using hsmul

end Resolvent

/-! ### Private helpers for Hansen–Pedersen characterizations -/

section HansenPedersenHelpers

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] in
/-- Transfer of operator concavity from all `Fin d` dimensions to an arbitrary finite type. -/
private theorem concave_of_fin {I : Set ℝ} {f : ℝ → ℝ}
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    ⦃A B : Matrix n n 𝕜⦄ (hA : A.IsHermitian) (hB : B.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    (hBI : spectrum ℝ B ⊆ I) ⦃a b : ℝ⦄ (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B) := by
  let e := Fintype.equivFin n
  have hA' : (A.reindex e e).IsHermitian := hA.submatrix e.symm
  have hB' : (B.reindex e e).IsHermitian := hB.submatrix e.symm
  have h := hconc _ hA' hB'
    (by rwa [spectrum_reindex]) (by rwa [spectrum_reindex]) ha hb hab
  rw [cfc_reindex e f hA, cfc_reindex e f hB,
    show a • A.reindex e e + b • B.reindex e e = (a • A + b • B).reindex e e from rfl,
    cfc_reindex e f ((hA.smul (IsSelfAdjoint.all a)).add (hB.smul (IsSelfAdjoint.all b)))] at h
  exact (reindex_le_reindex_iff e).mp h

omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] in
/-- Transfer of operator monotonicity from all `Fin d` dimensions to an arbitrary finite type. -/
private theorem cfc_le_cfc_of_fin {f : ℝ → ℝ}
    (hfmon : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, 0 ≤ A → A ≤ B → cfc f A ≤ cfc f B)
    {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) : cfc f A ≤ cfc f B := by
  let e := Fintype.equivFin n
  have h := hfmon _ (by simpa using (reindex_le_reindex_iff e).mpr hA)
    ((reindex_le_reindex_iff e).mpr hAB)
  rwa [cfc_reindex e f (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian,
    cfc_reindex e f (Matrix.nonneg_iff_posSemidef.mp (hA.trans hAB)).isHermitian,
    reindex_le_reindex_iff] at h

omit [Fintype k] [DecidableEq k] in
/-- Reflection argument adapting the paired unitary conjugations in (i) ⇒ (ii) of Theorem 2.1
of [HansenPedersen1982] (printed p. 230): operator concavity on `I` at the ambient type `m`
gives `Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V)` for every isometry `V`, using the unitary
reflection `R = 2 • (V * Vᴴ) - 1` and no condition on `0 ∈ I` or `f 0`. -/
private theorem isometry_of_concave {I : Set ℝ} {f : ℝ → ℝ}
    (hconc : ∀ ⦃A B : Matrix m m 𝕜⦄, A.IsHermitian → B.IsHermitian → spectrum ℝ A ⊆ I →
      spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    {T : Matrix m m 𝕜} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I) {V : Matrix m n 𝕜}
    (hV : Vᴴ * V = 1) : Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V) := by
  let R : Matrix m m 𝕜 := (2 : ℝ) • (V * Vᴴ) - 1
  have hRh : Rᴴ = R := by
    simp only [R, conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_one]
  have hP : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have hRR : Rᴴ * R = 1 := by
    simp only [hRh, R, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hP]
    module
  have hRV : R * V = V := by
    simp only [R, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hV, Matrix.mul_one,
      Matrix.one_mul]
    module
  have hVR : Vᴴ * R = Vᴴ := by
    simpa only [conjTranspose_mul, hRh] using congrArg conjTranspose hRV
  have hR2 : R * Rᴴ = 1 := by simpa only [hRh] using hRR
  have hRT := isHermitian_conjTranspose_mul_mul R hT
  have h := hconc hT hRT hTI ((spectrum_unitary_conj R hRR hR2 T).symm ▸ hTI)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [← cfc_unitary_conj R hRR hR2 f hT] at h
  have hcomp (X : Matrix m m 𝕜) :
      Vᴴ * ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (Rᴴ * X * R)) * V = Vᴴ * X * V := by
    simp only [hRh, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, hVR]
    simp only [Matrix.mul_assoc, hRV]
    module
  have hQV : ((1 / 2 : ℝ) • T + (1 / 2 : ℝ) • (Rᴴ * T * R)) * V = V * (Vᴴ * T * V) := by
    simp only [hRh, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hRV]
    simp only [R, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    module
  have h' := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub, Matrix.sub_mul, hcomp, conjTranspose_mul_cfc_mul_of_mul_eq f hV
    ((hT.smul (IsSelfAdjoint.all _)).add (hRT.smul (IsSelfAdjoint.all _))) hQV] at h'
  exact Matrix.le_iff.mpr h'

omit [Fintype k] [DecidableEq k] in
/-- The projection inequality in all `Fin d` dimensions gives the isometry inequality, by
compressing along `P = V * Vᴴ`. -/
private theorem isometry_of_proj {I : Set ℝ} {f : ℝ → ℝ}
    (hproj : ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
      P.IsHermitian → P * P = P → P * cfc f T * P ≤ cfc f (P * T * P))
    {T : Matrix m m 𝕜} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I) {V : Matrix m n 𝕜}
    (hV : Vᴴ * V = 1) : Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V) := by
  let e := Fintype.equivFin m
  have hPTP : (V * Vᴴ * T * (V * Vᴴ)).IsHermitian := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      isHermitian_conjTranspose_mul_mul (V * Vᴴ) hT
  have hmul (X Y : Matrix m m 𝕜) :
      (X * Y).reindex e e = X.reindex e e * Y.reindex e e := by
    simp only [reindex_apply, Matrix.submatrix_mul_equiv]
  have hT' : (T.reindex e e).IsHermitian := hT.submatrix e.symm
  have hV' : ((V * Vᴴ).reindex e e).IsHermitian :=
    (isHermitian_mul_conjTranspose_self V).submatrix e.symm
  have h := hproj _ hT' (by rwa [spectrum_reindex]) hV'
    (by rw [← hmul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul])
  simp only [cfc_reindex e f hT, ← hmul] at h
  rw [cfc_reindex e f hPTP, reindex_le_reindex_iff] at h
  have hc (X : Matrix m m 𝕜) : Vᴴ * (V * Vᴴ * X * (V * Vᴴ)) * V = Vᴴ * X * V := by
    simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hMV : (V * Vᴴ * T * (V * Vᴴ)) * V = V * (Vᴴ * T * V) := by
    simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
  have h' := (Matrix.le_iff.mp h).conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub, Matrix.sub_mul, hc, conjTranspose_mul_cfc_mul_of_mul_eq f hV hPTP hMV] at h'
  exact Matrix.le_iff.mpr h'

omit [Fintype k] [DecidableEq k] in
/-- Transfer of the isometry inequality from all `Fin` dimensions to arbitrary finite types. -/
private theorem isometry_of_fin {I : Set ℝ} {f : ℝ → ℝ}
    (hiso : ∀ d₁ d₂ : ℕ, ∀ ⦃T : Matrix (Fin d₁) (Fin d₁) 𝕜⦄ ⦃V : Matrix (Fin d₁) (Fin d₂) 𝕜⦄,
      T.IsHermitian → spectrum ℝ T ⊆ I → Vᴴ * V = 1 → Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V))
    {T : Matrix m m 𝕜} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I) {V : Matrix m n 𝕜}
    (hV : Vᴴ * V = 1) : Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V) := by
  let em := Fintype.equivFin m
  let en := Fintype.equivFin n
  have hT' : (T.reindex em em).IsHermitian := hT.submatrix em.symm
  have hc (M : Matrix m m 𝕜) : (V.reindex em en)ᴴ * M.reindex em em * V.reindex em en =
      (Vᴴ * M * V).reindex en en := by
    simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  have h := hiso _ _ hT' (by rwa [spectrum_reindex]) (V := V.reindex em en)
    (by simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv, hV,
      submatrix_one_equiv])
  rwa [cfc_reindex em f hT, hc, hc, cfc_reindex en f (isHermitian_conjTranspose_mul_mul V hT),
    reindex_le_reindex_iff] at h

omit [Fintype k] [DecidableEq k] in
/-- The isometry inequality at the ambient type `m ⊕ n` gives the rectangular contraction
inequality when `0 ∈ I` and `0 ≤ f 0`, by stacking `A` over `CFC.sqrt (1 - Aᴴ * A)`. -/
private theorem contraction_of_isometry {I : Set ℝ} (h0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ}
    (hf0 : 0 ≤ f 0)
    (hiso : ∀ ⦃T : Matrix (m ⊕ n) (m ⊕ n) 𝕜⦄ ⦃V : Matrix (m ⊕ n) n 𝕜⦄, T.IsHermitian →
      spectrum ℝ T ⊆ I → Vᴴ * V = 1 → Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V))
    {T : Matrix m m 𝕜} (hT : T.IsHermitian) (hTI : spectrum ℝ T ⊆ I) {A : Matrix m n 𝕜}
    (hA : Aᴴ * A ≤ 1) : Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A) := by
  let Y := CFC.sqrt (1 - Aᴴ * A)
  have hYh : Y.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᴴ * A))).isHermitian
  have hYY : Y * Y = 1 - Aᴴ * A := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hA)
  have h := hiso (hT.fromBlocks conjTranspose_zero isHermitian_zero)
    ((spectrum_fromBlocks_diagonal_subset T 0).trans (Set.union_subset hTI
      (by
        have hs := CFC.spectrum_algebraMap_subset (R := ℝ) (A := Matrix n n 𝕜) (0 : ℝ)
        rw [map_zero] at hs
        exact hs.trans (Set.singleton_subset_iff.mpr h0)))) (V := fromRows A Y)
    (by rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, hYh.eq, hYY,
      add_sub_cancel])
  rw [cfc_fromBlocks_diagonal f hT isHermitian_zero, cfc_apply_zero,
    Algebra.algebraMap_eq_smul_one] at h
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hYh.eq,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hYY] at h
  exact (le_add_of_nonneg_right (smul_nonneg hf0 (sub_nonneg.mpr hA))).trans h

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma stackedIsometry_mul_blockDiagonal (A : k → Matrix m n 𝕜) (X : k → Matrix m m 𝕜) :
    let V : Matrix (m × k) n 𝕜 := Matrix.of fun p c => A p.2 p.1 c
    Vᴴ * V = ∑ i, (A i)ᴴ * A i ∧ Vᴴ * blockDiagonal X * V = ∑ i, (A i)ᴴ * X i * A i := by
  let V : Matrix (m × k) n 𝕜 := Matrix.of fun p c => A p.2 p.1 c
  refine ⟨?_, ?_⟩
  · ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_comm
  · ext c₁ c₂
    calc (Vᴴ * blockDiagonal X * V) c₁ c₂
        = ∑ p : m × k, (∑ q : m × k, (star (A q.2 q.1 c₁) *
            (if q.2 = p.2 then X q.2 q.1 p.1 else 0))) * A p.2 p.1 c₂ := by
          simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, blockDiagonal_apply]
      _ = ∑ i : k, ∑ r : m, (∑ q : m, star (A i q c₁) * X i q r) * A i r c₂ := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
          congr 1
          rw [Fintype.sum_prod_type_right, Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [hji]
          · simp
      _ = (∑ i : k, (A i)ᴴ * X i * A i) c₁ c₂ := by
          simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Block-diagonal stacking: a single-conjugation inequality for the stacked column
`V = (A i)ᵢ` and `blockDiagonal T` gives the finite-sum operator Jensen inequality. -/
private theorem fin_jensen_of_stacked {I : Set ℝ} {f : ℝ → ℝ} {c : Matrix n n 𝕜 → Prop}
    (h : ∀ ⦃S : Matrix (m × k) (m × k) 𝕜⦄ ⦃V : Matrix (m × k) n 𝕜⦄, S.IsHermitian →
      spectrum ℝ S ⊆ I → c (Vᴴ * V) → Vᴴ * cfc f S * V ≤ cfc f (Vᴴ * S * V))
    (T : k → Matrix m m 𝕜) (A : k → Matrix m n 𝕜) (hT : ∀ i, (T i).IsHermitian)
    (hTI : ∀ i, spectrum ℝ (T i) ⊆ I) (hA : c (∑ i, (A i)ᴴ * A i)) :
    ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) := by
  obtain ⟨hVV, hVT⟩ := stackedIsometry_mul_blockDiagonal A T
  obtain ⟨-, hVc⟩ := stackedIsometry_mul_blockDiagonal A fun i => cfc f (T i)
  have hle := h ((blockDiagonal_conjTranspose T).trans (congrArg blockDiagonal (funext hT)))
    ((spectrum_blockDiagonal_subset T).trans (Set.iUnion_subset hTI))
    (V := Matrix.of fun p c => A p.2 p.1 c) (by rwa [hVV])
  rwa [cfc_blockDiagonal f T hT, hVc, hVT] at hle

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] in
private lemma fin2_sqrt_smul_sum_isometry {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let C : Fin 2 → Matrix n n 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
    ∑ i, (C i)ᴴ * C i = 1 := by
  intro C
  have hsq (x : ℝ) (hx : 0 ≤ x) :
      ((Real.sqrt x : ℝ) • (1 : Matrix n n 𝕜))ᴴ * ((Real.sqrt x : ℝ) • 1) = x • 1 := by
    simp only [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, Real.mul_self_sqrt hx]
  rw [Fin.sum_univ_two]
  simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, hsq a ha, hsq b hb, ← add_smul, hab,
    one_smul]

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] in
private lemma fin2_sqrt_smul_sum_conj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (X : Fin 2 → Matrix n n 𝕜) :
    let C : Fin 2 → Matrix n n 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
    ∑ i, (C i)ᴴ * X i * C i = a • X 0 + b • X 1 := by
  intro C
  have hsq (x : ℝ) (hx : 0 ≤ x) (M : Matrix n n 𝕜) :
      ((Real.sqrt x : ℝ) • (1 : Matrix n n 𝕜))ᴴ * M * ((Real.sqrt x : ℝ) • 1) = x • M := by
    simp only [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Real.mul_self_sqrt hx]
  rw [Fin.sum_univ_two]
  simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, hsq a ha, hsq b hb]

private theorem fin_jensen_implies_concave {I : Set ℝ} (f : ℝ → ℝ) {d : ℕ}
    (hjensen : ∀ (T A : Fin 2 → Matrix (Fin d) (Fin d) 𝕜),
      (∀ i, (T i).IsHermitian) → (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i = 1 →
      ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i))
    {A B : Matrix (Fin d) (Fin d) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAI : spectrum ℝ A ⊆ I) (hBI : spectrum ℝ B ⊆ I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B) := by
  let T : Fin 2 → Matrix (Fin d) (Fin d) 𝕜 := ![A, B]
  have hres := hjensen T ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fin2_sqrt_smul_sum_isometry ha hb hab)
  rwa [fin2_sqrt_smul_sum_conj ha hb (fun i => cfc f (T i)), fin2_sqrt_smul_sum_conj ha hb T]
    at hres

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] in
private theorem re_star_dotProduct_cfc_smul_tendsto {A : Matrix n n 𝕜} (hA : 0 ≤ A)
    {f : ℝ → ℝ} (hfcont : ContinuousOn f (Set.Ici 0)) (v : n → 𝕜)
    {l : Filter ℝ} (hl : ∀ᶠ c in l, 0 ≤ c) (htend : Tendsto id l (𝓝 1)) :
    Tendsto (fun c => RCLike.re (star v ⬝ᵥ (cfc f (c • A) *ᵥ v))) l
      (𝓝 (RCLike.re (star v ⬝ᵥ (cfc f A *ᵥ v)))) := by
  have hAh : A.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
  have hev : ∀ᶠ c in l, RCLike.re (star v ⬝ᵥ (cfc f (c • A) *ᵥ v)) =
      ∑ i : n, f (c * hAh.eigenvalues i) * ‖(hAh.eigenvectorUnitaryᴴ *ᵥ v) i‖ ^ 2 := by
    filter_upwards [hl] with c hc
    rw [← cfc_comp_const_mul c f A (hfcont.mono fun _ ⟨t, ht, h⟩ =>
      h ▸ mul_nonneg hc (spectrum_nonneg_of_nonneg hA ht)) hAh.isSelfAdjoint]
    exact hAh.re_star_dotProduct_cfc_mulVec (fun t => f (c * t)) v
  rw [tendsto_congr' hev, hAh.re_star_dotProduct_cfc_mulVec f v]
  refine tendsto_finsetSum Finset.univ fun i _ => Tendsto.mul_const _ ?_
  have hlam : hAh.eigenvalues i ∈ Set.Ici 0 :=
    (Matrix.nonneg_iff_posSemidef.mp hA).eigenvalues_nonneg i
  have hmul : Tendsto (fun c => c * hAh.eigenvalues i) l (𝓝[Set.Ici 0] hAh.eigenvalues i) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [one_mul, id_eq] using htend.mul_const (hAh.eigenvalues i), ?_⟩
    filter_upwards [hl] with c hc
    exact mul_nonneg hc hlam
  exact (hfcont (hAh.eigenvalues i) hlam).tendsto.comp hmul

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] in
/-- Limit step shared by the monotone and concave arguments: if `X c ≤ cfc f (c • A)` eventually
along a filter `l` with `c → 1` and `X c → X₀`, then `X₀ ≤ cfc f A`. -/
private theorem le_cfc_of_tendsto {A : Matrix n n 𝕜} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ c in l, 0 ≤ c)
    (htend : Tendsto id l (𝓝 1)) {X : ℝ → Matrix n n 𝕜} {X₀ : Matrix n n 𝕜}
    (hX₀ : X₀.IsHermitian) (hX : Tendsto X l (𝓝 X₀)) (h : ∀ᶠ c in l, X c ≤ cfc f (c • A)) :
    X₀ ≤ cfc f A := by
  refine Matrix.le_iff.mpr (PosSemidef.of_re_dotProduct_mulVec_nonneg
    ((cfc_predicate f A).sub hX₀) fun v => ?_)
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
  have hq : Continuous fun M : Matrix n n 𝕜 => RCLike.re (star v ⬝ᵥ (M *ᵥ v)) :=
    RCLike.continuous_re.comp (continuous_const.dotProduct (continuous_id.matrix_mulVec
      continuous_const))
  refine le_of_tendsto_of_tendsto ((hq.tendsto X₀).comp hX)
    (re_star_dotProduct_cfc_smul_tendsto hA hfcont v hl htend) ?_
  filter_upwards [h] with c hc
  have hdiff := (Matrix.le_iff.mp hc).re_dotProduct_nonneg v
  rwa [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hdiff

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] in
/-- Theorem 2.5 of [HansenPedersen1982], direction (i) ⇒ (vi) applied to `-f`: a continuous
operator concave `f ≥ 0` on `[0, ∞)` is operator monotone. -/
private theorem concave_implies_monotone {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) (hfnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ f t)
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ Set.Ici 0 → spectrum ℝ B ⊆ Set.Ici 0 →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) : cfc f A ≤ cfc f B := by
  have htend : Tendsto id (𝓝[<] (1 : ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_cfc_of_tendsto (hA.trans hAB) hfcont
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc using hc.1.le) htend
    (cfc_predicate f A) (X := fun c => c • cfc f A)
    (by simpa only [id_eq, one_smul] using htend.smul_const (cfc f A)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with lam ⟨hl0, hl1⟩
  let C : Matrix n n 𝕜 := (lam / (1 - lam)) • (B - A)
  have hC : 0 ≤ C := smul_nonneg (div_nonneg hl0.le (sub_nonneg.mpr hl1.le))
    (Matrix.le_iff.mp hAB).nonneg
  have h := concave_of_fin hconc (Matrix.nonneg_iff_posSemidef.mp hA).isHermitian
    (Matrix.nonneg_iff_posSemidef.mp hC).isHermitian (fun _ ht => spectrum_nonneg_of_nonneg hA ht)
    (fun _ ht => spectrum_nonneg_of_nonneg hC ht) hl0.le (sub_nonneg.mpr hl1.le)
    (add_sub_cancel lam 1)
  have hcomb : lam • A + (1 - lam) • C = lam • B := by
    simp only [C, smul_smul, mul_div_cancel₀ _ (sub_ne_zero.mpr hl1.ne'), smul_sub]
    abel
  rw [hcomb] at h
  refine (le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr hl1.le) ?_)).trans h
  exact cfc_nonneg fun t ht => hfnonneg t (spectrum_nonneg_of_nonneg hC ht)

omit [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] in
private lemma nonneg_eval_zero_of_zero_le_cfc {f : ℝ → ℝ}
    (h : (0 : Matrix (Fin 1) (Fin 1) 𝕜) ≤ cfc f (0 : Matrix (Fin 1) (Fin 1) 𝕜)) :
    0 ≤ f 0 := by
  rw [cfc_apply_zero, Algebra.algebraMap_eq_smul_one] at h
  have hv := (Matrix.le_iff.mp h).re_dotProduct_nonneg ![1]
  simpa only [sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
    Pi.star_apply, Pi.smul_apply, Matrix.cons_val_zero, star_one, one_mul, RCLike.smul_re,
    RCLike.one_re, mul_one] using hv

end HansenPedersenHelpers

/-! ### Hansen–Pedersen operator Jensen characterizations -/

section HansenPedersen

/-- Finite-matrix generalization of Theorem 2.1 of [HansenPedersen1982] (concave form), over
`[RCLike 𝕜]`. The paper treats continuous `f` on `[0, α)`, bounded Hilbert-space operators, and a
two-term condition (iii). Here, for finite matrices over `[RCLike 𝕜]`, `cfc f T` needs no continuity
on `f`, and `0 ≤ f 0` sits inside clause 1 (matching Theorem 2.1(i)): for any `I ⊆ ℝ` with `0 ∈ I`
and any `f : ℝ → ℝ`, operator concavity on `I` together with `0 ≤ f 0`, the single-contraction
Hansen inequality `Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A)`, the finite-sum contraction operator
Jensen inequality, and the orthogonal projection inequality are all equivalent (across all finite
dimensions `d : ℕ`). -/
theorem hansenPedersen_concave_tfae (𝕜 : Type*) [RCLike 𝕜] {I : Set ℝ}
    (h0 : (0 : ℝ) ∈ I) (f : ℝ → ℝ) :
    List.TFAE
      [ (∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B)) ∧ 0 ≤ f 0,
        ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          Aᴴ * A ≤ 1 → Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A),
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
          ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i),
        ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          P.IsHermitian → P * P = P → P * cfc f T * P ≤ cfc f (P * T * P) ] := by
  tfae_have 1 → 2 := fun ⟨hconc, hf0⟩ _ _ _ hT hTI hA => contraction_of_isometry h0 hf0
    (fun _ _ hT' hT'I hV => isometry_of_concave (concave_of_fin hconc) hT' hT'I hV) hT hTI hA
  tfae_have 2 → 4 := fun hcontr d _ P hT hTI hP hPP => by
    have h1P : 1 - Pᴴ * P = (1 - P)ᴴ * (1 - P) := by
      simp only [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero]
    have hle : Pᴴ * P ≤ 1 := Matrix.le_iff.mpr (h1P ▸ posSemidef_conjTranspose_mul_self _)
    simpa only [hP.eq] using hcontr d hT hTI hle
  tfae_have 4 → 3 := fun hproj _ _ T A hT hTI hA => by
    have hspec0 : spectrum ℝ (0 : Matrix (Fin 1) (Fin 1) 𝕜) ⊆ I := by
      have hs := CFC.spectrum_algebraMap_subset (R := ℝ) (A := Matrix (Fin 1) (Fin 1) 𝕜) (0 : ℝ)
      rw [map_zero] at hs
      exact hs.trans (Set.singleton_subset_iff.mpr h0)
    have hf0 : 0 ≤ f 0 := nonneg_eval_zero_of_zero_le_cfc (𝕜 := 𝕜) <| by
      simpa only [Matrix.zero_mul, Matrix.mul_zero] using
        hproj 1 isHermitian_zero hspec0 isHermitian_zero (Matrix.mul_zero 0)
    exact fin_jensen_of_stacked (c := (· ≤ 1))
      (fun _ _ hS hSI hV => contraction_of_isometry h0 hf0
        (fun _ _ hT' hT'I hW => isometry_of_proj hproj hT' hT'I hW) hS hSI hV) T A hT hTI hA
  tfae_have 3 → 1 := fun hjensen => by
    have hf0 : 0 ≤ f 0 := nonneg_eval_zero_of_zero_le_cfc (𝕜 := 𝕜) <| by
      simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
        hjensen 1 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
          (by simp only [Finset.univ_eq_empty, Finset.sum_empty,
            Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one])
    exact ⟨fun d _ _ hA hB hAI hBI _ _ ha hb hab =>
      fin_jensen_implies_concave f (fun T A hT hTI hC => hjensen d 2 T A hT hTI hC.le)
        hA hB hAI hBI ha hb hab, hf0⟩
  tfae_finish

/-- Finite-matrix generalization of Theorem 2.1 of [HansenPedersen1982] (convex form, the form
stated in the paper) for finite matrices over `[RCLike 𝕜]`, with `f 0 ≤ 0` inside clause (i): for
any `I ⊆ ℝ` with `0 ∈ I` and any `f : ℝ → ℝ`, operator convexity on `I` together with `f 0 ≤ 0`,
the single-contraction inequality `cfc f (Aᴴ * T * A) ≤ Aᴴ * cfc f T * A`, the finite-sum
contraction operator Jensen inequality, and the orthogonal projection inequality are all equivalent
(reduced directly to `hansenPedersen_concave_tfae` applied to `-f`). -/
theorem hansenPedersen_convex_tfae (𝕜 : Type*) [RCLike 𝕜] {I : Set ℝ}
    (h0 : (0 : ℝ) ∈ I) (f : ℝ → ℝ) :
    List.TFAE
      [ (∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B) ∧ f 0 ≤ 0,
        ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          Aᴴ * A ≤ 1 → cfc f (Aᴴ * T * A) ≤ Aᴴ * cfc f T * A,
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
          cfc f (∑ i, (A i)ᴴ * T i * A i) ≤ ∑ i, (A i)ᴴ * cfc f (T i) * A i,
        ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          P.IsHermitian → P * P = P → cfc f (P * T * P) ≤ P * cfc f T * P ] := by
  have hneg := hansenPedersen_concave_tfae 𝕜 h0 (-f)
  have heq :
      [ (∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • cfc (-f) A + b • cfc (-f) B ≤ cfc (-f) (a • A + b • B)) ∧ 0 ≤ (-f) 0,
        ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          Aᴴ * A ≤ 1 → Aᴴ * cfc (-f) T * A ≤ cfc (-f) (Aᴴ * T * A),
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
          ∑ i, (A i)ᴴ * cfc (-f) (T i) * A i ≤ cfc (-f) (∑ i, (A i)ᴴ * T i * A i),
        ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          P.IsHermitian → P * P = P → P * cfc (-f) T * P ≤ cfc (-f) (P * T * P) ] =
      [ (∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B) ∧ f 0 ≤ 0,
        ∀ d : ℕ, ∀ ⦃T A : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          Aᴴ * A ≤ 1 → cfc f (Aᴴ * T * A) ≤ Aᴴ * cfc f T * A,
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i ≤ 1 →
          cfc f (∑ i, (A i)ᴴ * T i * A i) ≤ ∑ i, (A i)ᴴ * cfc f (T i) * A i,
        ∀ d : ℕ, ∀ ⦃T P : Matrix (Fin d) (Fin d) 𝕜⦄, T.IsHermitian → spectrum ℝ T ⊆ I →
          P.IsHermitian → P * P = P → cfc f (P * T * P) ≤ P * cfc f T * P ] := by
    simp only [Pi.neg_apply, cfc_neg, smul_neg, ← neg_add, neg_le_neg_iff, Matrix.mul_neg,
      Matrix.neg_mul, Finset.sum_neg_distrib, neg_nonneg]
  rwa [heq] at hneg

/-- Isometric-weight variant of Theorem 2.1 of [HansenPedersen1982] (not stated in the paper; the
reflection `2P - 1` adapts the paired unitary conjugations in (i) ⇒ (ii), printed p. 230, while
the proof of (iv) ⇒ (i) on p. 231 uses a block rotation and the projection inequality): for any
`I ⊆ ℝ` and any `f : ℝ → ℝ`, with no condition on `0 ∈ I` or `f 0`, operator concavity on `I`,
the rectangular isometry inequality (`Vᴴ * V = 1`), and the isometric finite-sum operator Jensen
inequality (`∑ (A i)ᴴ * A i = 1`) are equivalent. -/
theorem hansenPedersen_isometry_tfae (𝕜 : Type*) [RCLike 𝕜] {I : Set ℝ} (f : ℝ → ℝ) :
    List.TFAE
      [ ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
          spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B),
        ∀ d₁ d₂ : ℕ, ∀ ⦃T : Matrix (Fin d₁) (Fin d₁) 𝕜⦄ ⦃V : Matrix (Fin d₁) (Fin d₂) 𝕜⦄,
          T.IsHermitian → spectrum ℝ T ⊆ I → Vᴴ * V = 1 →
          Vᴴ * cfc f T * V ≤ cfc f (Vᴴ * T * V),
        ∀ d k : ℕ, ∀ (T A : Fin k → Matrix (Fin d) (Fin d) 𝕜), (∀ i, (T i).IsHermitian) →
          (∀ i, spectrum ℝ (T i) ⊆ I) → ∑ i, (A i)ᴴ * A i = 1 →
          ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) ] := by
  tfae_have 1 → 2 := fun hconc _ _ _ _ hT hTI hV =>
    isometry_of_concave (concave_of_fin hconc) hT hTI hV
  tfae_have 2 → 3 := fun hiso _ _ T A hT hTI hA => fin_jensen_of_stacked (c := (· = 1))
    (fun _ _ hS hSI hV => isometry_of_fin hiso hS hSI hV) T A hT hTI hA
  tfae_have 3 → 1 := fun hjensen d _ _ hA hB hAI hBI _ _ ha hb hab =>
    fin_jensen_implies_concave f (fun T C hT hTI hC => hjensen d 2 T C hT hTI hC)
      hA hB hAI hBI ha hb hab
  tfae_finish

section RectangularLifts

variable {m n ι 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype ι]
  [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

/-- Quantitative form of Hansen's dilation argument [Hansen1980], without continuity of `f`: for
`f` operator monotone on `[0, ∞)` with `0 ≤ f 0`, `0 ≤ T`, a contraction `Aᴴ * A ≤ 1`, and any
`1 < c`, `Aᴴ * cfc f T * A ≤ cfc f (c • (Aᴴ * T * A))`. Theorem 2.5 of [HansenPedersen1982]
assumes `f ≤ 0` throughout and uses `f(0) ≤ 0` in `(vi) ⇒ (ii)` (equivalently `(-f)(0) ≥ 0` for
operator monotone `-f`), noting that [Hansen1980] tacitly assumes `f(0) = 0`. -/
theorem hansen_of_operatorMonotone_smul {f : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hfmon : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, 0 ≤ A → A ≤ B → cfc f A ≤ cfc f B)
    {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) {c : ℝ} (hc : 1 < c) :
    Aᴴ * cfc f T * A ≤ cfc f (c • (Aᴴ * T * A)) := by
  have hTh : T.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp hT).isHermitian
  let X := CFC.sqrt (1 - A * Aᴴ)
  let Y := CFC.sqrt (1 - Aᴴ * A)
  let U : Matrix (m ⊕ n) (n ⊕ m) 𝕜 := fromBlocks A X Y (-Aᴴ)
  obtain ⟨hU1, hU2⟩ := fromBlocks_dilation_unitary hA
  have hYh : Y.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᴴ * A))).isHermitian
  have hYY : Y * Y = 1 - Aᴴ * A := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hA)
  have hZ0 : 0 ≤ fromBlocks T 0 0 (0 : Matrix n n 𝕜) := Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.fromBlocks_posSemidef_diagonal _ _ (Matrix.nonneg_iff_posSemidef.mp hT) .zero)
  have hZ : Uᴴ * fromBlocks T 0 0 0 * U =
      fromBlocks (Aᴴ * T * A) (Aᴴ * T * X) (Xᴴ * T * A) (Xᴴ * T * X) := by
    simp only [U, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero]
  have hle := fromBlocks_conj_le_smul_diagonal hT A X (sub_pos.mpr hc)
  rw [add_sub_cancel, ← hZ] at hle
  have hmon := cfc_le_cfc_of_fin hfmon (Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hZ0).conjTranspose_mul_mul_same U)) hle
  rw [← cfc_unitary_conj U hU1 hU2 f (hTh.fromBlocks conjTranspose_zero isHermitian_zero),
    cfc_fromBlocks_diagonal f hTh isHermitian_zero, cfc_apply_zero, Algebra.algebraMap_eq_smul_one,
    cfc_fromBlocks_diagonal f ((isHermitian_conjTranspose_mul_mul A hTh).smul (IsSelfAdjoint.all _))
      ((isHermitian_conjTranspose_mul_mul X hTh).smul (IsSelfAdjoint.all _))] at hmon
  have h11 : (Uᴴ * fromBlocks (cfc f T) 0 0 (f 0 • 1) * U).toBlocks₁₁ ≤ cfc f (c • (Aᴴ * T * A)) :=
    Matrix.le_iff.mpr ((Matrix.le_iff.mp hmon).submatrix Sum.inl)
  simp only [U, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₁₁,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hYh.eq, hYY] at h11
  exact (le_add_of_nonneg_right (smul_nonneg hf0 (sub_nonneg.mpr hA))).trans h11

/-- Rectangular Hansen inequality [Hansen1980] for a continuous operator monotone function `f` on
`[0, ∞)` with `0 ≤ f 0`: `0 ≤ T` and `Aᴴ * A ≤ 1` imply `Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A)` for
arbitrary rectangular `A : Matrix m n 𝕜`. The side condition `0 ≤ f 0` is necessary (take `A = 0`
and `f = -1`); Theorem 2.5 of [HansenPedersen1982] assumes `f ≤ 0` throughout and uses
`f(0) ≤ 0` in `(vi) ⇒ (ii)` (equivalently `(-f)(0) ≥ 0` for operator monotone `-f`), noting that
[Hansen1980] tacitly assumes `f(0) = 0`. -/
theorem hansen_of_operatorMonotone {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) (hf0 : 0 ≤ f 0)
    (hfmon : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, 0 ≤ A → A ≤ B → cfc f A ≤ cfc f B)
    {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    Aᴴ * cfc f T * A ≤ cfc f (Aᴴ * T * A) :=
  le_cfc_of_tendsto (Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same A)) hfcont
    (l := 𝓝[>] 1) (eventually_nhdsWithin_of_forall fun _ hc => (zero_lt_one.trans hc).le)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (isHermitian_conjTranspose_mul_mul A (cfc_predicate f T)) tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun _ hc => hansen_of_operatorMonotone_smul hf0 hfmon hT hA hc)

/-- Rectangular Hansen–Pedersen operator Jensen inequality [HansenPedersen1982] for contraction
sums `∑ i, (A i)ᴴ * A i ≤ 1` over any finite index type `ι` when `0 ∈ I`, `0 ≤ f 0`, and `f`
is operator concave on `I`. -/
theorem operatorJensen_of_operatorConcave {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    {f : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜) (hT : ∀ i, (T i).IsHermitian)
    (hTI : ∀ i, spectrum ℝ (T i) ⊆ I) (hA : ∑ i, (A i)ᴴ * A i ≤ 1) :
    ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  exact fin_jensen_of_stacked (c := (· ≤ 1)) (fun _ _ hS hSI hV => contraction_of_isometry h0 hf0
    (fun _ _ hT' hT'I hW => isometry_of_concave (concave_of_fin hconc) hT' hT'I hW) hS hSI hV)
    T A hT hTI hA

/-- Rectangular Hansen–Pedersen operator Jensen inequality [HansenPedersen1982] for isometric
weights `∑ i, (A i)ᴴ * A i = 1` over any finite index type `ι` and any `I ⊆ ℝ`
(without requiring `0 ∈ I` or `0 ≤ f 0`). -/
theorem operatorJensen_of_operatorConcaveOn_eq_one {I : Set ℝ} {f : ℝ → ℝ}
    (hconc : ∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
      spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B))
    (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜) (hT : ∀ i, (T i).IsHermitian)
    (hTI : ∀ i, spectrum ℝ (T i) ⊆ I) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i, (A i)ᴴ * cfc f (T i) * A i ≤ cfc f (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  exact fin_jensen_of_stacked (c := (· = 1))
    (fun _ _ hS hSI hV => isometry_of_concave (concave_of_fin hconc) hS hSI hV) T A hT hTI hA

end RectangularLifts

/-- Theorem 2.5 of [HansenPedersen1982] applied to `-f`: a continuous function `f ≥ 0` on
`[0, ∞)` is operator monotone on `[0, ∞)` (across all finite matrix dimensions) if and only if it
is operator concave on `[0, ∞)`. -/
theorem hansenPedersen_monotone_iff (𝕜 : Type*) [RCLike 𝕜] {f : ℝ → ℝ}
    (hfcont : ContinuousOn f (Set.Ici 0)) (hfnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ f t) :
    (∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, 0 ≤ A → A ≤ B → cfc f A ≤ cfc f B) ↔
      (∀ d : ℕ, ∀ ⦃A B : Matrix (Fin d) (Fin d) 𝕜⦄, A.IsHermitian → B.IsHermitian →
        spectrum ℝ A ⊆ Set.Ici 0 → spectrum ℝ B ⊆ Set.Ici 0 →
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B)) := by
  have hf0 : 0 ≤ f 0 := hfnonneg 0 (Set.mem_Ici.mpr le_rfl)
  refine ⟨fun hfmon => ?_, fun hconc _ _ _ hA hAB => concave_implies_monotone hfcont hfnonneg
    hconc hA hAB⟩
  have htfae := (hansenPedersen_concave_tfae 𝕜 (Set.mem_Ici.mpr le_rfl) f).out 2 1
  exact (htfae.mp fun _ T _ hT hTI hA => hansen_of_operatorMonotone hfcont hf0 hfmon
    ((StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) T hT.isSelfAdjoint).mpr hTI) hA).1

end HansenPedersen

/-! ### Private scalar integral representations -/

section ScalarIntegralHelpers

private lemma integrableOn_one_add_sq_inv :
    IntegrableOn (fun s : ℝ => (1 + s) ^ (-2 : ℝ)) (Set.Ioi 0) := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(1 + x)⁻¹) ((1 + s) ^ (-2 : ℝ)) s := by
    intro s hs
    have hpos : (1 + s) ≠ 0 := by linarith [hs.out]
    have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id' s).const_add 1
    convert (hd.inv hpos).neg using 1
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by linarith [hs.out]),
      Real.rpow_natCast]
    ring
  have hnonneg : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 + s) ^ (-2 : ℝ) := fun s hs =>
    Real.rpow_nonneg (by linarith [hs.out]) (-2)
  have htend : Tendsto (fun x : ℝ => -(1 + x)⁻¹) atTop (nhds 0) := by
    have ht : Tendsto (fun x : ℝ => (1 : ℝ) + x) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    simpa only [Function.comp_def, neg_zero] using (tendsto_inv_atTop_zero.comp ht).neg
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend

private lemma betaIntegral_rpow_eq_pi_div_sin {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ↑(∫ x in Set.Ioo (0 : ℝ) 1, x ^ (p - 1) * (1 - x) ^ (-p)) =
      (↑(Real.pi / Real.sin (Real.pi * p)) : ℂ) := by
  have hbeta : Complex.betaIntegral (p : ℂ) (1 - p : ℂ) =
      ↑(Real.pi / Real.sin (Real.pi * p)) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (p : ℂ) (1 - p : ℂ) (by simpa using hp.1)
      (by simpa using sub_pos.mpr hp.2), add_sub_cancel, Complex.Gamma_one, div_one,
      Complex.Gamma_mul_Gamma_one_sub]
    push_cast
    rfl
  rw [← hbeta, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn
      (fun x : ℝ => (x : ℂ) ^ ((p : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 - (p : ℂ)) - 1))
      (fun x : ℝ => ((x ^ (p - 1) * (1 - x) ^ (-p) : ℝ) : ℂ))
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [show (p : ℂ) - 1 = ↑(p - 1) by simp, show (1 - (p : ℂ)) - 1 = ↑(-p) by simp,
      show (1 : ℂ) - (x : ℂ) = ↑(1 - x) by simp, ← Complex.ofReal_cpow hx.1.le,
      ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le), ← Complex.ofReal_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
  exact (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (-p))).symm

private lemma rpowIntegrand₀₁_change_of_variables {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (p - 1) * (1 - x) ^ (-p) =
      ∫ t in Set.Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t 1 := by
  let g : ℝ → ℝ := fun t => t / (t + 1)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g ((t + 1)⁻¹ ^ 2) (Set.Ioi 0) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    refine (hd1.div (hd1.add_const 1) (by linarith [ht.out])).hasDerivWithinAt.congr_deriv ?_
    rw [one_mul, mul_one, add_sub_cancel_left, one_div, inv_pow]
  have hinj : Set.InjOn g (Set.Ioi 0) := by
    intro a ha b hb hab
    rw [div_eq_div_iff (by linarith [ha.out]) (by linarith [hb.out])] at hab
    linarith
  have himg : g '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext x
    refine ⟨?_, fun hx => ⟨x / (1 - x), div_pos hx.1 (sub_pos.mpr hx.2), ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨div_pos ht.out (by linarith [ht.out]),
        (div_lt_one (by linarith [ht.out])).mpr (by linarith [ht.out])⟩
    · have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
      simp only [g]
      field_simp
      ring
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht.out
  have ht1 : 0 < t + 1 := by linarith
  have h1g : (1 : ℝ) - g t = (t + 1)⁻¹ := by
    simp only [g]
    field_simp
    ring
  have hpow : 0 < (t + 1) ^ p := Real.rpow_pos_of_pos ht1 p
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht0.le zero_le_one, smul_eq_mul,
    abs_of_nonneg (by positivity), Real.div_rpow ht0.le ht1.le, h1g, Real.inv_rpow ht1.le,
    Real.rpow_neg ht1.le, inv_inv, Real.rpow_sub_one ht1.ne']
  field_simp

/-- Scalar integral representation `t ^ p = (sin (π p) / π) ∫₀^∞ s ^ (p - 1) (t / (t + s)) ds`
for `p ∈ (0, 1)` and `0 ≤ t`. -/
private theorem rpow_eq_const_mul_setIntegral_div_add {p t : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (ht : 0 ≤ t) :
    t ^ p = (Real.sin (Real.pi * p) / Real.pi) *
      ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) * (t / (t + s)) := by
  rw [Real.rpow_eq_const_mul_integral hp ht, ← rpowIntegrand₀₁_change_of_variables hp,
    Complex.ofReal_injective (betaIntegral_rpow_eq_pi_div_sin hp), inv_div]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp hs.out.le ht, add_comm s t, mul_div_assoc]

/-- `‖(1 + s)⁻¹ - (t + s)⁻¹‖ ≤ |t - 1| * c⁻¹ * (1 + s) ^ (-2)` for `0 < c ≤ min 1 t` and
`0 < s`. -/
private lemma norm_inv_sub_inv_le {c t s : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hct : c ≤ t)
    (hs : 0 < s) : ‖(1 + s)⁻¹ - (t + s)⁻¹‖ ≤ |t - 1| * c⁻¹ * (1 + s) ^ (-2 : ℝ) := by
  have h1s : 0 < 1 + s := by linarith
  have hts : 0 < t + s := by linarith
  have hmin : c * (1 + s) ≤ t + s := by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hs.le]
  have heq : (1 + s)⁻¹ - (t + s)⁻¹ = (t - 1) / ((1 + s) * (t + s)) := by
    field_simp
    ring
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (mul_pos h1s hts),
    show (1 + s) ^ (-2 : ℝ) = ((1 + s) * (1 + s))⁻¹ by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h1s.le, Real.rpow_natCast, sq]]
  calc |t - 1| / ((1 + s) * (t + s))
      ≤ |t - 1| / ((1 + s) * (c * (1 + s))) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos h1s (mul_pos hc h1s))
          (mul_le_mul_of_nonneg_left hmin h1s.le)
    _ = |t - 1| * c⁻¹ * ((1 + s) * (1 + s))⁻¹ := by field_simp

private lemma integrableOn_inv_sub_inv {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (1 + s)⁻¹ - (t + s)⁻¹) (Set.Ioi 0) := by
  let c : ℝ := min 1 t
  have hc : 0 < c := lt_min one_pos ht
  refine (integrableOn_one_add_sq_inv.const_mul (|t - 1| * c⁻¹)).mono' ?_ ?_
  · refine AEStronglyMeasurable.sub ?_ ?_
    · exact (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
        fun (s : ℝ) hs => show (1 : ℝ) + s ≠ 0 by linarith [hs.out]).aestronglyMeasurable
          measurableSet_Ioi
    · exact (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id)
        fun (s : ℝ) hs => show t + s ≠ 0 by linarith [hs.out]).aestronglyMeasurable
          measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_inv_sub_inv_le hc (min_le_left 1 t) (min_le_right 1 t) hs.out

private lemma tendsto_log_one_add_div {t : ℝ} :
    Tendsto (fun s : ℝ => Real.log ((1 + s) / (t + s))) atTop (nhds 0) := by
  have hdiv : Tendsto (fun s : ℝ => (1 + s) / (t + s)) atTop (nhds 1) := by
    have hrew : ∀ᶠ s : ℝ in atTop, (1 + s) / (t + s) = (s⁻¹ + 1) / (t * s⁻¹ + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hs0 : s ≠ 0 := hs.ne'
      field_simp
    rw [tendsto_congr' hrew]
    have h1 : Tendsto (fun s : ℝ => s⁻¹ + 1) atTop (nhds (0 + 1)) :=
      tendsto_inv_atTop_zero.add_const 1
    have h2 : Tendsto (fun s : ℝ => t * s⁻¹ + 1) atTop (nhds (t * 0 + 1)) :=
      (tendsto_inv_atTop_zero.const_mul t).add_const 1
    simpa only [Pi.div_def, zero_add, mul_zero, div_one] using h1.div h2 (by norm_num)
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv

/-- Scalar integral representation `Real.log t = ∫₀^∞ ((1 + s)⁻¹ - (t + s)⁻¹) ds` for `0 < t`. -/
private theorem log_eq_setIntegral_inv_sub {t : ℝ} (ht : 0 < t) :
    Real.log t = ∫ s in Set.Ioi (0 : ℝ), ((1 + s)⁻¹ - (t + s)⁻¹) := by
  let F : ℝ → ℝ := fun s => Real.log ((1 + s) / (t + s))
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F ((1 + s)⁻¹ - (t + s)⁻¹) s := by
    intro s hs
    have h1 : 0 < 1 + s := by linarith [hs.out]
    have ht' : 0 < t + s := by linarith [hs.out]
    have hdiv : HasDerivAt (fun x : ℝ => (1 + x) / (t + x))
        ((1 * (t + s) - (1 + s) * 1) / (t + s) ^ 2) s :=
      ((hasDerivAt_id' s).const_add 1).div ((hasDerivAt_id' s).const_add t) ht'.ne'
    convert hdiv.log (div_pos h1 ht').ne' using 1
    field_simp
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_inv_sub_inv ht) tendsto_log_one_add_div
  have hF0 : F 0 = -Real.log t := by simp [F, Real.log_inv]
  linarith

end ScalarIntegralHelpers

/-! ### Matrix integral representations via `cfc_setIntegral` -/

section IntegralRepresentations

private lemma continuousOn_rpow_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} :
    ContinuousOn (fun q : ℝ × ℝ => q.1 ^ (p - 1) * (q.2 / (q.2 + q.1)))
      (Set.Ioi 0 ×ˢ spectrum ℝ A) := by
  refine ContinuousOn.mul
    (ContinuousOn.rpow_const continuousOn_fst fun q hq => Or.inl hq.1.out.ne') ?_
  refine ContinuousOn.div continuousOn_snd (continuousOn_snd.add continuousOn_fst) ?_
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  exact (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hA ht) hs.out).ne'

private lemma bound_rpow_resolvent_ae {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∀ᵐ (s : ℝ) ∂volume.restrict (Set.Ioi 0),
      ∀ t ∈ spectrum ℝ A, ‖s ^ (p - 1) * (t / (t + s))‖ ≤ Real.rpowIntegrand₀₁ p s (max ‖A‖ 1) := by
  have hR : 0 ≤ max ‖A‖ 1 := by positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
  have hs0 : 0 < s := hs.out
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
  have htR : t ≤ max ‖A‖ 1 := (le_abs_self t).trans <|
    ((Real.norm_eq_abs t).symm.trans_le (spectrum.norm_le_norm_of_mem ht)).trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _)
    (div_nonneg ht0 (add_nonneg ht0 hs0.le))),
    ← mul_div_assoc, add_comm t s, ← Real.rpowIntegrand₀₁_eq_pow_div hp hs0.le ht0]
  exact Real.rpowIntegrand₀₁_monotoneOn hp hs0.le ht0 hR htR

/-- The integrability and the `cfc_setIntegral` interchange for the `t ^ p` resolvent integrand,
proved from one set of `cfc` integral hypotheses. -/
private lemma cfc_rpow_resolvent_integral {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IntegrableOn (fun s : ℝ => s ^ (p - 1) • cfc (fun t : ℝ => t / (t + s)) A) (Set.Ioi 0) ∧
      cfc (fun t : ℝ => ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) * (t / (t + s))) A =
        ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) • cfc (fun t : ℝ => t / (t + s)) A := by
  have hb := (Real.integrableOn_rpowIntegrand₀₁_Ioi hp (by positivity : 0 ≤ max ‖A‖ 1))
  have hsa : IsSelfAdjoint A := IsSelfAdjoint.of_nonneg hA
  have hcongr (s : ℝ) : cfc (fun t : ℝ => s ^ (p - 1) * (t / (t + s))) A =
      s ^ (p - 1) • cfc (fun t : ℝ => t / (t + s)) A :=
    cfc_const_mul (s ^ (p - 1)) _ A (continuousOn_spectrum_matrix A _)
  simp only [← hcongr]
  exact ⟨integrableOn_cfc measurableSet_Ioi _ _ A (continuousOn_rpow_resolvent hA)
    (bound_rpow_resolvent_ae hA hp) hb.hasFiniteIntegral hsa,
    cfc_setIntegral measurableSet_Ioi _ _ A (continuousOn_rpow_resolvent hA)
    (bound_rpow_resolvent_ae hA hp) hb.hasFiniteIntegral hsa⟩

private lemma integrableOn_cfc_rpow_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IntegrableOn (fun s : ℝ => s ^ (p - 1) • cfc (fun t : ℝ => t / (t + s)) A) (Set.Ioi 0) :=
  (cfc_rpow_resolvent_integral hA hp).1

/-- Matrix Bochner integral representation via `cfc_setIntegral` for `t ^ p` (`p ∈ (0, 1)`):
`cfc (fun t => t ^ p) A = (sin (π p) / π) • ∫₀^∞ s ^ (p - 1) • cfc (fun t => t / (t + s)) A ds`.
Requires `open scoped Matrix.Norms.L2Operator Cslib.ForMathlib.Matrix` for the `L2Operator` norm
and `instMatrixNormedAlgebraReal`. -/
theorem cfc_rpow_eq_setIntegral {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    cfc (fun t : ℝ => t ^ p) A =
      (Real.sin (Real.pi * p) / Real.pi) •
        ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) • cfc (fun t : ℝ => t / (t + s)) A := by
  have hcongr : cfc (fun t : ℝ => t ^ p) A =
      cfc (fun t : ℝ => (Real.sin (Real.pi * p) / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (p - 1) * (t / (t + s))) A :=
    cfc_congr fun t ht =>
      rpow_eq_const_mul_setIntegral_div_add hp (spectrum_nonneg_of_nonneg hA ht)
  rw [hcongr, cfc_const_mul _ _ A (continuousOn_spectrum_matrix A _),
    (cfc_rpow_resolvent_integral hA hp).2]

private lemma continuousOn_log_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ContinuousOn (fun q : ℝ × ℝ => (1 + q.1)⁻¹ - (q.2 + q.1)⁻¹) (Set.Ioi 0 ×ˢ spectrum ℝ A) := by
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_fst) ?_
    rintro ⟨s, t⟩ ⟨hs, _⟩
    change 1 + s ≠ 0
    exact (add_pos one_pos hs.out).ne'
  · refine ContinuousOn.inv₀ (continuousOn_snd.add continuousOn_fst) ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    change t + s ≠ 0
    exact (add_pos (hA.isStrictlyPositive.spectrum_pos ht) hs.out).ne'

private lemma bound_log_resolvent_ae {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    let c : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues)
    ∀ᵐ (s : ℝ) ∂volume.restrict (Set.Ioi 0),
      ∀ t ∈ spectrum ℝ A, ‖(1 + s)⁻¹ - (t + s)⁻¹‖ ≤ (max ‖A‖ 1 + 1) * c⁻¹ * (1 + s) ^ (-2 : ℝ) := by
  have hAh : A.IsHermitian := hA.isHermitian
  let c : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty hAh.eigenvalues)
  have hc : 0 < c := lt_min one_pos <|
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hA.eigenvalues_pos i
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs t ht
  have hs0 : 0 < s := hs.out
  have hct : c ≤ t := by
    rw [hAh.spectrum_real_eq_range_eigenvalues] at ht
    rcases ht with ⟨i, rfl⟩
    exact min_le_of_right_le (Finset.inf'_le _ (Finset.mem_univ i))
  have ht1 : |t - 1| ≤ max ‖A‖ 1 + 1 := by
    have htn : |t| ≤ max ‖A‖ 1 :=
      ((Real.norm_eq_abs t).symm.trans_le (spectrum.norm_le_norm_of_mem ht)).trans (le_max_left _ _)
    exact (abs_sub t 1).trans (add_le_add htn (by norm_num))
  refine (norm_inv_sub_inv_le hc (min_le_left _ _) hct hs0).trans ?_
  gcongr

private lemma cfc_log_integrand_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {s : ℝ} (hs : 0 < s) :
    cfc (fun t : ℝ => (1 + s)⁻¹ - (t + s)⁻¹) A =
      (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹ := by
  have hAh : A.IsHermitian := hA.isHermitian
  have hinv := add_smul_one_inv_eq_cfc hAh fun i => (add_pos (hA.eigenvalues_pos i) hs).ne'
  rw [hinv, cfc_sub _ _ A (continuousOn_spectrum_matrix A _) (continuousOn_spectrum_matrix A _),
    cfc_const (1 + s)⁻¹ A hAh.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- The integrability and the `cfc_setIntegral` interchange for the `Real.log` resolvent
integrand, proved from one set of `cfc` integral hypotheses. -/
private lemma cfc_log_resolvent_integral {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    IntegrableOn (fun s : ℝ => (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹)
        (Set.Ioi 0) ∧
      cfc (fun t : ℝ => ∫ s in Set.Ioi (0 : ℝ), ((1 + s)⁻¹ - (t + s)⁻¹)) A =
        ∫ s in Set.Ioi (0 : ℝ),
          ((1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹) := by
  by_cases hn : Nonempty n
  · let c : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues)
    have hb : HasFiniteIntegral (fun s : ℝ => (max ‖A‖ 1 + 1) * c⁻¹ * (1 + s) ^ (-2 : ℝ))
        (volume.restrict (Set.Ioi 0)) :=
      (integrableOn_one_add_sq_inv.const_mul ((max ‖A‖ 1 + 1) * c⁻¹)).hasFiniteIntegral
    have hcongr : Set.EqOn (fun s : ℝ => cfc (fun t : ℝ => (1 + s)⁻¹ - (t + s)⁻¹) A)
        (fun s => (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹) (Set.Ioi 0) :=
      fun s hs => cfc_log_integrand_eq hA hs.out
    exact ⟨(integrableOn_cfc measurableSet_Ioi _ _ A (continuousOn_log_resolvent hA)
      (bound_log_resolvent_ae hA) hb hA.isHermitian.isSelfAdjoint).congr_fun hcongr
        measurableSet_Ioi,
      (cfc_setIntegral measurableSet_Ioi _ _ A (continuousOn_log_resolvent hA)
        (bound_log_resolvent_ae hA) hb hA.isHermitian.isSelfAdjoint).trans
        (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr)⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨integrableOn_zero.congr_fun (fun _ _ => Subsingleton.elim _ _) measurableSet_Ioi,
      Subsingleton.elim _ _⟩

private lemma integrableOn_cfc_log_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    IntegrableOn
      (fun s : ℝ => (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹)
      (Set.Ioi 0) :=
  (cfc_log_resolvent_integral hA).1

/-- Matrix Bochner integral representation via `cfc_setIntegral` for `Real.log` on `A.PosDef`:
`cfc Real.log A = ∫₀^∞ ((1 + s)⁻¹ • 1 - (A + s • 1)⁻¹) ds`.
Requires `open scoped Matrix.Norms.L2Operator Cslib.ForMathlib.Matrix` for the `L2Operator` norm
and `instMatrixNormedAlgebraReal`. -/
theorem cfc_log_eq_setIntegral {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) :
    cfc Real.log A = ∫ s in Set.Ioi (0 : ℝ),
      ((1 + s)⁻¹ • (1 : Matrix n n 𝕜) - (A + s • (1 : Matrix n n 𝕜))⁻¹) := by
  rw [cfc_congr fun t ht => log_eq_setIntegral_inv_sub (hA.isStrictlyPositive.spectrum_pos ht)]
  exact (cfc_log_resolvent_integral hA).2

end IntegralRepresentations

/-! ### Power, square-root, and logarithm Hansen / Hansen–Pedersen / Löwner–Heinz inequalities -/

section PowerSqrtLogInequalities

variable {m n ι 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype ι]
  [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

/-- Hansen's inequality for fractional powers `t ^ p` (`p ∈ [0, 1]`): for `0 ≤ T` and any
contraction `Aᴴ * A ≤ 1`, `Aᴴ * cfc (fun t => t ^ p) T * A ≤ cfc (fun t => t ^ p) (Aᴴ * T * A)`. -/
theorem hansen_rpow {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Aᴴ * cfc (fun t : ℝ => t ^ p) T * A ≤ cfc (fun t : ℝ => t ^ p) (Aᴴ * T * A) := by
  have hATA : 0 ≤ Aᴴ * T * A := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same A)
  rcases hp.1.eq_or_lt with rfl | hp0
  · have hc0 : (fun t : ℝ => t ^ (0 : ℝ)) = 1 := funext fun _ => Real.rpow_zero _
    rw [hc0, cfc_one ℝ T, cfc_one ℝ (Aᴴ * T * A), Matrix.mul_one]
    exact hA
  · rcases hp.2.eq_or_lt with rfl | hp1
    · have hc1 : (fun t : ℝ => t ^ (1 : ℝ)) = id := funext fun _ => Real.rpow_one _
      rw [hc1, cfc_id ℝ T, cfc_id ℝ (Aᴴ * T * A)]
    · have hp' : p ∈ Set.Ioo 0 1 := ⟨hp0, hp1⟩
      rw [cfc_rpow_eq_setIntegral hT hp', cfc_rpow_eq_setIntegral hATA hp',
        Matrix.mul_smul, Matrix.smul_mul,
        conjTranspose_mul_setIntegral_mul A (integrableOn_cfc_rpow_resolvent hT hp')]
      have hcoef : 0 ≤ Real.sin (Real.pi * p) / Real.pi := div_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp0.le)
          (mul_le_of_le_one_right Real.pi_pos.le hp1.le))
        Real.pi_pos.le
      refine smul_le_smul_of_nonneg_left ?_ hcoef
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_conjTranspose_mul_mul A (integrableOn_cfc_rpow_resolvent hT hp'))
        (integrableOn_cfc_rpow_resolvent hATA hp') measurableSet_Ioi fun s hs => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact smul_le_smul_of_nonneg_left (hansen_div_add hT hA hs.out)
        (Real.rpow_nonneg hs.out.le _)

/-- Hansen's inequality for `Real.log` on positive definite matrices and isometric `V`
(`Vᴴ * V = 1`): `Vᴴ * cfc Real.log T * V ≤ cfc Real.log (Vᴴ * T * V)`. -/
theorem hansen_log {T : Matrix m m 𝕜} (hT : T.PosDef) {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) :
    Vᴴ * cfc Real.log T * V ≤ cfc Real.log (Vᴴ * T * V) := by
  have hT0 : 0 ≤ T := Matrix.nonneg_iff_posSemidef.mpr hT.posSemidef
  have hVTV : (Vᴴ * T * V).PosDef := hT.conjTranspose_mul_mul_same fun x y h => by
    simpa only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] using congrArg (Vᴴ *ᵥ ·) h
  rw [cfc_log_eq_setIntegral hT, cfc_log_eq_setIntegral hVTV,
    conjTranspose_mul_setIntegral_mul V (integrableOn_cfc_log_resolvent hT)]
  refine MeasureTheory.setIntegral_mono_on
    (integrableOn_conjTranspose_mul_mul V (integrableOn_cfc_log_resolvent hT))
    (integrableOn_cfc_log_resolvent hVTV) measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs.out
  have hdiv := hansen_div_add hT0 hV.le hs0
  have hVTV0 : 0 ≤ Vᴴ * T * V := Matrix.nonneg_iff_posSemidef.mpr hVTV.posSemidef
  rw [cfc_div_add_eq hT0 hs0, cfc_div_add_eq hVTV0 hs0, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hV] at hdiv
  have hinv_le : (Vᴴ * T * V + s • (1 : Matrix n n 𝕜))⁻¹ ≤
      Vᴴ * (T + s • (1 : Matrix m m 𝕜))⁻¹ * V := by
    have hsmul : s • (Vᴴ * T * V + s • (1 : Matrix n n 𝕜))⁻¹ ≤
        s • (Vᴴ * (T + s • (1 : Matrix m m 𝕜))⁻¹ * V) := by
      have h1 := sub_le_sub_left hdiv 1
      simpa only [sub_sub_cancel] using h1
    simpa only [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul] using
      smul_le_smul_of_nonneg_left hsmul (inv_nonneg.mpr hs0.le)
  have hconj1 : Vᴴ * ((1 + s)⁻¹ • (1 : Matrix m m 𝕜) - (T + s • 1)⁻¹) * V =
      (1 + s)⁻¹ • (1 : Matrix n n 𝕜) - Vᴴ * (T + s • 1)⁻¹ * V := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]
  rw [hconj1]
  exact sub_le_sub_left hinv_le _

/-- Hansen–Pedersen operator Jensen inequality for fractional powers `t ^ p` (`p ∈ [0, 1]`). -/
theorem operatorJensen_rpow (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜) (hT : ∀ i, 0 ≤ T i)
    (hA : ∑ i, (A i)ᴴ * A i ≤ 1) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∑ i, (A i)ᴴ * cfc (fun t : ℝ => t ^ p) (T i) * A i ≤
      cfc (fun t : ℝ => t ^ p) (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  let Tbig : Matrix (m × ι) (m × ι) 𝕜 := blockDiagonal T
  let V : Matrix (m × ι) n 𝕜 := Matrix.of fun q c => A q.2 q.1 c
  have hTbig : 0 ≤ Tbig := Matrix.nonneg_iff_posSemidef.mpr <|
    Matrix.posSemidef_blockDiagonal fun i => Matrix.nonneg_iff_posSemidef.mp (hT i)
  have hTh : ∀ i, (T i).IsHermitian := fun i => (Matrix.nonneg_iff_posSemidef.mp (hT i)).isHermitian
  obtain ⟨hVV, hVblock⟩ := stackedIsometry_mul_blockDiagonal A T
  obtain ⟨_, hVc⟩ := stackedIsometry_mul_blockDiagonal A (fun i => cfc (fun t : ℝ => t ^ p) (T i))
  have hle := hansen_rpow hTbig (hVV.le.trans hA) hp
  rwa [cfc_blockDiagonal (fun t : ℝ => t ^ p) T hTh, hVc, hVblock] at hle

/-- Hansen–Pedersen operator Jensen inequality for `Real.log` on positive definite matrices and
isometric weights `∑ i, (A i)ᴴ * A i = 1`. -/
theorem operatorJensen_log (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜)
    (hT : ∀ i, (T i).PosDef) (hA : ∑ i, (A i)ᴴ * A i = 1) :
    ∑ i, (A i)ᴴ * cfc Real.log (T i) * A i ≤ cfc Real.log (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  let Tbig : Matrix (m × ι) (m × ι) 𝕜 := blockDiagonal T
  let V : Matrix (m × ι) n 𝕜 := Matrix.of fun q c => A q.2 q.1 c
  have hTbig : Tbig.PosDef := posDef_blockDiagonal hT
  have hTh : ∀ i, (T i).IsHermitian := fun i => (hT i).isHermitian
  obtain ⟨hVV, hVblock⟩ := stackedIsometry_mul_blockDiagonal A T
  obtain ⟨_, hVc⟩ := stackedIsometry_mul_blockDiagonal A (fun i => cfc Real.log (T i))
  have hle := hansen_log hTbig (hVV.trans hA)
  rwa [cfc_blockDiagonal Real.log T hTh, hVc, hVblock] at hle

/-- Operator concavity of `t ↦ t ^ p` (`p ∈ [0, 1]`) on positive semidefinite matrices. -/
theorem concaveOn_cfc_rpow {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    a • cfc (fun t : ℝ => t ^ p) A + b • cfc (fun t : ℝ => t ^ p) B ≤
      cfc (fun t : ℝ => t ^ p) (a • A + b • B) := by
  let T : Fin 2 → Matrix n n 𝕜 := ![A, B]
  let C : Fin 2 → Matrix n n 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
  have hle := operatorJensen_rpow T C (fun i => by fin_cases i <;> assumption)
    (fin2_sqrt_smul_sum_isometry ha hb hab).le hp
  rwa [fin2_sqrt_smul_sum_conj ha hb (fun i => cfc (fun t : ℝ => t ^ p) (T i)),
    fin2_sqrt_smul_sum_conj ha hb T] at hle

/-- Operator concavity of `Real.log` on positive definite matrices. -/
theorem concaveOn_cfc_log {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cfc Real.log A + b • cfc Real.log B ≤ cfc Real.log (a • A + b • B) := by
  let T : Fin 2 → Matrix n n 𝕜 := ![A, B]
  let C : Fin 2 → Matrix n n 𝕜 := ![(Real.sqrt a : ℝ) • 1, (Real.sqrt b : ℝ) • 1]
  have hle := operatorJensen_log T C (fun i => by fin_cases i <;> assumption)
    (fin2_sqrt_smul_sum_isometry ha hb hab)
  rwa [fin2_sqrt_smul_sum_conj ha hb (fun i => cfc Real.log (T i)),
    fin2_sqrt_smul_sum_conj ha hb T] at hle

/-- The Löwner–Heinz inequality for fractional powers `t ^ p` (`p ∈ [0, 1]`):
`0 ≤ A ≤ B` implies `cfc (fun t => t ^ p) A ≤ cfc (fun t => t ^ p) B`. -/
theorem loewnerHeinz_rpow {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    cfc (fun t : ℝ => t ^ p) A ≤ cfc (fun t : ℝ => t ^ p) B := by
  have hB : 0 ≤ B := hA.trans hAB
  rcases hp.1.eq_or_lt with rfl | hp0
  · have hc0 : (fun t : ℝ => t ^ (0 : ℝ)) = 1 := funext fun _ => Real.rpow_zero _
    rw [hc0, cfc_one ℝ A, cfc_one ℝ B]
  · rcases hp.2.eq_or_lt with rfl | hp1
    · have hc1 : (fun t : ℝ => t ^ (1 : ℝ)) = id := funext fun _ => Real.rpow_one _
      rwa [hc1, cfc_id ℝ A, cfc_id ℝ B]
    · have hp' : p ∈ Set.Ioo 0 1 := ⟨hp0, hp1⟩
      rw [cfc_rpow_eq_setIntegral hA hp', cfc_rpow_eq_setIntegral hB hp']
      have hcoef : 0 ≤ Real.sin (Real.pi * p) / Real.pi := div_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp0.le)
          (mul_le_of_le_one_right Real.pi_pos.le hp1.le))
        Real.pi_pos.le
      refine smul_le_smul_of_nonneg_left ?_ hcoef
      refine MeasureTheory.setIntegral_mono_on (integrableOn_cfc_rpow_resolvent hA hp')
        (integrableOn_cfc_rpow_resolvent hB hp') measurableSet_Ioi fun s hs => ?_
      exact smul_le_smul_of_nonneg_left (cfc_div_add_le hA hAB hs.out)
        (Real.rpow_nonneg hs.out.le _)

/-- Operator monotonicity of `Real.log` on positive definite matrices:
`0 ≺ A ≤ B` implies `cfc Real.log A ≤ cfc Real.log B`. -/
theorem loewnerHeinz_log {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : A ≤ B) :
    cfc Real.log A ≤ cfc Real.log B := by
  have hB : B.PosDef := posDef_of_le hA hAB
  rw [cfc_log_eq_setIntegral hA, cfc_log_eq_setIntegral hB]
  refine MeasureTheory.setIntegral_mono_on (integrableOn_cfc_log_resolvent hA)
    (integrableOn_cfc_log_resolvent hB) measurableSet_Ioi fun s hs => ?_
  exact sub_le_sub_left (add_smul_one_inv_le_add_smul_one_inv
    (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef) hAB hs.out) _

end PowerSqrtLogInequalities

section SqrtInequalities

variable {m n ι 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype ι] [RCLike 𝕜]

open scoped Classical in
/-- Hansen's inequality for `CFC.sqrt`: for `0 ≤ T` and any contraction `Aᴴ * A ≤ 1`,
`Aᴴ * CFC.sqrt T * A ≤ CFC.sqrt (Aᴴ * T * A)`. -/
theorem hansen_sqrt [DecidableEq n] {T : Matrix m m 𝕜} (hT : 0 ≤ T) {A : Matrix m n 𝕜}
    (hA : Aᴴ * A ≤ 1) : Aᴴ * CFC.sqrt T * A ≤ CFC.sqrt (Aᴴ * T * A) := by
  classical
  have hATA : 0 ≤ Aᴴ * T * A := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hT).conjTranspose_mul_mul_same A)
  rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hT, CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hATA]
  exact hansen_rpow hT hA ⟨by norm_num, by norm_num⟩

open scoped Classical in
/-- Hansen–Pedersen operator Jensen inequality for `CFC.sqrt`. -/
theorem operatorJensen_sqrt [DecidableEq n] (T : ι → Matrix m m 𝕜) (A : ι → Matrix m n 𝕜)
    (hT : ∀ i, 0 ≤ T i) (hA : ∑ i, (A i)ᴴ * A i ≤ 1) :
    ∑ i, (A i)ᴴ * CFC.sqrt (T i) * A i ≤ CFC.sqrt (∑ i, (A i)ᴴ * T i * A i) := by
  classical
  have hsum : 0 ≤ ∑ i, (A i)ᴴ * T i * A i :=
    Finset.sum_nonneg fun i _ => Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp (hT i)).conjTranspose_mul_mul_same (A i))
  have hterm : ∀ i, cfc (fun t : ℝ => t ^ ((1 : ℝ) / 2)) (T i) = CFC.sqrt (T i) := fun i =>
    (CFC.sqrt_eq_rpow.trans (CFC.rpow_eq_cfc_real (hT i))).symm
  rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hsum]
  simpa only [← hterm] using operatorJensen_rpow T A hT hA ⟨by norm_num, by norm_num⟩

open scoped Classical in
/-- Operator concavity of `CFC.sqrt` on positive semidefinite matrices. -/
theorem concaveOn_sqrt {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • CFC.sqrt A + b • CFC.sqrt B ≤ CFC.sqrt (a • A + b • B) := by
  classical
  have hsum : 0 ≤ a • A + b • B := add_nonneg (smul_nonneg ha hA) (smul_nonneg hb hB)
  rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hA, CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hB,
    CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hsum]
  exact concaveOn_cfc_rpow hA hB ha hb hab ⟨by norm_num, by norm_num⟩

open scoped Classical in
/-- The Löwner–Heinz inequality for `CFC.sqrt`: `0 ≤ A ≤ B` implies `CFC.sqrt A ≤ CFC.sqrt B`. -/
theorem loewnerHeinz_sqrt {A B : Matrix n n 𝕜} (hA : 0 ≤ A) (hAB : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B := by
  classical
  rw [CFC.sqrt_eq_rpow, CFC.rpow_eq_cfc_real hA, CFC.sqrt_eq_rpow,
    CFC.rpow_eq_cfc_real (hA.trans hAB)]
  exact loewnerHeinz_rpow hA hAB ⟨by norm_num, by norm_num⟩

end SqrtInequalities

/-! ### Boundary and strictness counterexamples -/

section BoundaryCounterexamples

/-- Counterexample showing `p = 2` fails Löwner monotonicity even for `2 × 2` positive
semidefinite real matrices (`A = !![1, 1; 1, 1] ≤ !![2, 1; 1, 1] = B`, yet `¬ (A^2 ≤ B^2)`). -/
private example :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, 0 ≤ A ∧ A ≤ B ∧
      ¬ (cfc (fun t : ℝ => t ^ (2 : ℝ)) A ≤ cfc (fun t : ℝ => t ^ (2 : ℝ)) B) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [Matrix.nonneg_iff_posSemidef]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      fun v => ?_
    simp only [A, dotProduct, Fin.sum_univ_two, mulVec, star_trivial, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0 + v 1)]
  · rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [A, B]) fun v => ?_
    simp only [A, B, Matrix.sub_apply, dotProduct, Fin.sum_univ_two, mulVec, star_trivial,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0)]
  · have hAh : A.IsHermitian := IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
    have hBh : B.IsHermitian := IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
    have hfun : (fun t : ℝ => t ^ (2 : ℝ)) = fun t => id t ^ 2 := funext fun t => Real.rpow_two t
    have hcA : cfc (fun t : ℝ => t ^ (2 : ℝ)) A = A * A := by
      rw [hfun, cfc_pow id 2 A continuousOn_id hAh.isSelfAdjoint, cfc_id ℝ A, pow_two]
    have hcB : cfc (fun t : ℝ => t ^ (2 : ℝ)) B = B * B := by
      rw [hfun, cfc_pow id 2 B continuousOn_id hBh.isSelfAdjoint, cfc_id ℝ B, pow_two]
    rw [hcA, hcB, Matrix.le_iff]
    intro hpos
    have hv := hpos.dotProduct_mulVec_nonneg ![1, -4]
    simp only [A, B, dotProduct, Fin.sum_univ_two, mulVec, star_trivial, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at hv
    norm_num at hv

/-- Strict contraction witness for `hansen_sqrt` where `Aᴴ * A ≤ 1` with `Aᴴ * A ≠ 1`. -/
private example :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ),
      0 ≤ T ∧ Aᴴ * A ≤ 1 ∧ Aᴴ * A ≠ 1 ∧ Aᴴ * CFC.sqrt T * A ≤ CFC.sqrt (Aᴴ * T * A) := by
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
  let A : Matrix (Fin 2) (Fin 1) ℝ := !![(1 / 2 : ℝ); 0]
  have hT : 0 ≤ T := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
      fun v => ?_
    simp only [T, dotProduct, Fin.sum_univ_two, mulVec, star_trivial, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hA : Aᴴ * A ≤ 1 := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.ext fun i j => by rw [Subsingleton.elim i j, star_trivial])
      fun v => ?_
    simp only [A, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, mulVec, star_trivial,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]
    nlinarith [sq_nonneg (v 0)]
  have hAne : Aᴴ * A ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  exact ⟨T, A, hT, hA, hAne, hansen_sqrt hT hA⟩

/-- Witness showing `hansen_log` fails for a strict contraction `Aᴴ * A ≤ 1` (`Aᴴ * A ≠ 1`):
for `T = !![2]` (`T.PosDef`) and `A = !![1 / 2]`, `Aᴴ * log T * A > 0 > log (Aᴴ * T * A)`. -/
private example :
    ∃ (T A : Matrix (Fin 1) (Fin 1) ℝ), T.PosDef ∧ Aᴴ * A ≤ 1 ∧
      ¬ (Aᴴ * cfc Real.log T * A ≤ cfc Real.log (Aᴴ * T * A)) := by
  let T : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  have hT : T.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨IsHermitian.ext fun i j => by rw [Subsingleton.elim i j, star_trivial], fun v hv => ?_⟩
    have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by rwa [Fin.fin_one_eq_zero i])
    simp only [T, dotProduct, Fin.sum_univ_one, mulVec, star_trivial, Matrix.of_apply,
      Matrix.cons_val_zero]
    nlinarith [sq_pos_iff.mpr hv0]
  have hA : Aᴴ * A ≤ 1 := by
    rw [Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.ext fun i j => by rw [Subsingleton.elim i j, star_trivial])
      fun v => ?_
    simp only [A, dotProduct, Fin.sum_univ_one, mulVec, star_trivial, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, ite_true]
    nlinarith [sq_nonneg (v 0)]
  refine ⟨T, A, hT, hA, ?_⟩
  have hT_eq : T = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    simp [T, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  have hATA_eq : Aᴴ * T * A = ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j
    simp [T, A, Matrix.mul_apply, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  have hlogT : cfc Real.log T = Real.log 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hT_eq, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  have hlogATA : cfc Real.log (Aᴴ * T * A) =
      Real.log (1 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hATA_eq, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  rw [hlogT, hlogATA, Matrix.le_iff]
  intro hpos
  have hv := hpos.dotProduct_mulVec_nonneg ![1]
  simp only [A, dotProduct, Fin.sum_univ_one, mulVec, star_trivial, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, ↓reduceIte, mul_one] at hv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloghalf : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num at hv
  linarith

end BoundaryCounterexamples

end Cslib.ForMathlib.Matrix
