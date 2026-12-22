/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Normalize
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Gentle Measurement Lemma and Quantum Union Bound

This module establishes the finite-dimensional trace-distance disturbance bounds for gentle
quantum measurements and sequential quantum hypothesis testing:

1. **Exact rank-2 trace-norm identity (`traceNorm_pureState_sub_pureState`):** for any two
   vectors `u, v : EuclideanSpace ℂ ι` (not necessarily unit),
   `‖|u⟩⟨u| - |v⟩⟨v|‖₁ = √((‖u‖² + ‖v‖²)² - 4 |⟨u, v⟩|²)`.
2. **Gentle Measurement Lemma (`traceNorm_sub_sqrt_mul_sqrt_le`,
   `traceDistance_postMeasurement_le`):** sharpening Winter's original `√(8ε)` (`2√(2ε)`) bound
   [Winter1999], the unnormalized bound `‖ρ - S ρ S‖₁ ≤ 2 √ε` (`S = √Λ`, [OgawaNagaoka2007]) holds
   for any density matrix `ρ` and POVM effect `0 ≤ Λ ≤ 1` with `Re Tr(Λ ρ) ≥ 1 - ε`, and whenever
   `Re Tr(Λ ρ) > 0`, the normalized post-measurement density matrix
   `ρ' = normalizeDensity (S ρ S)` satisfies `traceDistance ρ ρ' ≤ √ε` (`‖ρ - ρ'‖₁ ≤ 2 √ε`),
   refining both [Winter1999] and [OgawaNagaoka2007]. The normalized bound `√ε` is attained with
   exact equality on a single qubit (`ρ = |0⟩⟨0|`, `Λ = |+⟩⟨+|`, `ε = 1 / 2`), whereas the
   unnormalized constant `2 √ε` is asymptotically sharp as `ε → 0⁺` (for a pure qubit state and
   rank-1 projector of overlap `1 - ε`, `‖ρ - Λ ρ Λ‖₁ = √(4ε - 3ε²) < 2 √ε` for all `ε > 0`, with
   ratio `→ 1`).
3. **Quadratically sharp general-POVM and projective Quantum Union Bounds
   (`quantumUnionBound_sqrt_le`, `quantumUnionBound_le`, `quantumUnionBound_projector_le`):**
   strengthening [Aaronson2006] (where the naive iterative gentle-measurement union bound scales
   linearly in `√εᵢ`) and generalizing Gao's projective bound [Gao2015] to arbitrary POVM effects
   `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for any density matrix `ρ` and any list `Λs` of POVM effects (not
   necessarily commuting or projective), setting `M = (Λs.map CFC.sqrt).prod` (right-to-left
   `List.prod` composition: the last element acts first and the head acts last, while the failure
   sum on the right-hand side is permutation-invariant),
   `1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - √Λ) ρ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ)`.
   For orthogonal projectors `P` (`Pᴴ = P`, `P * P = P`), `√P = P`, recovering [Gao2015]:
   `1 - Re Tr(Ps.prod * ρ * Ps.prodᴴ) ≤ 4 ∑_{P ∈ Ps} Re Tr((1 - P) ρ)`. The proof proceeds via
   a pure-vector telescoping identity that simultaneously controls post-measurement vector drift
   (`norm_sub_prod_sqrt_mulVec_sq_add_half_le`).

4. **Sequential Gentle Measurement Composition and Post-Selection (`postMeasureSeq`,
   `seqAcceptProb`, `traceDistance_postMeasureSeq_le_sum`,
   `traceDistance_postMeasureSeq_le_of_initial`, `postSelectSeq_rounds_le`):**
   extending the single-step Gentle Measurement Lemma to sequential left-to-right two-outcome
   measurements `postMeasureSeq`:
   - adaptive cumulative drift `traceDistance ρ (postMeasureSeq Λs ρ) ≤ ∑ t, √(ε t)`
     ([Aaronson2006], [Aaronson2018]);
   - non-adaptive Quantum Union Bound acceptance and trace-distance disturbance
     `1 - 2 M √ε ≤ 1 - 4 M ε ≤ seqAcceptProb Λs ρ` and
     `traceDistance ρ (postMeasureSeq Λs ρ) ≤ (√2 + 2) √S ≤ 4 √(M ε)` ([Aaronson2018],
     Lemma 12, p. 13);
   - maximally-mixed post-selection lower bound and iteration cap `T ≤ log(2 |ι|) / η`
     ([Aaronson2018], §5, pp. 17–18).

## Scope

This module covers finite-dimensional gentle measurement disturbance bounds, sequential gentle
composition, and quantum union / post-selection bounds for general POVM effects and orthogonal
projectors. Infinite-dimensional von Neumann algebras and adaptive binary-search tomography
algorithms live downstream.

## Main results

* `Cslib.Quantum.traceNorm_pureState_sub_pureState`: exact trace norm of `|u⟩⟨u| - |v⟩⟨v|`.
* `Cslib.Quantum.traceNorm_sub_sqrt_mul_sqrt_le`: unnormalized Gentle Measurement Lemma
  (`≤ 2 √ε`, asymptotically sharp as `ε → 0⁺`).
* `Cslib.Quantum.isDensityMatrix_postMeasurement`: normalized post-measurement state is a
  density matrix whenever `0 < Re Tr(Λ ρ)`.
* `Cslib.Quantum.traceDistance_postMeasurement_le`: normalized sharp Gentle Measurement Lemma
  (`traceDistance ≤ √ε`, attained on a single qubit).
* `Cslib.Quantum.norm_sub_prod_sqrt_mulVec_sq_add_half_le`: simultaneous pure-vector drift and
  failure-probability telescoping bound.
* `Cslib.Quantum.quantumUnionBound_sqrt_le`, `Cslib.Quantum.quantumUnionBound_le`,
  `Cslib.Quantum.quantumUnionBound_projector_le`: Gao's quadratically sharp Quantum Union Bound
  for general POVMs and orthogonal projectors.
* `Cslib.Quantum.postMeasureStep`, `Cslib.Quantum.seqKraus`, `Cslib.Quantum.postMeasureSeq`,
  `Cslib.Quantum.seqAcceptProb`: sequential two-outcome POVM post-measurement state and joint
  acceptance probability.
* `Cslib.Quantum.traceDistance_postMeasureSeq_le_sum`: adaptive sequential gentle composition
  bound.
* `Cslib.Quantum.seqAcceptProb_ge_one_sub_two_mul_sqrt`,
  `Cslib.Quantum.traceDistance_postMeasureSeq_le_of_initial`,
  `Cslib.Quantum.traceDistance_postMeasureSeq_le_of_gentleThreshold`: Aaronson (2018) Lemma 12
  sequential acceptance and trace-distance disturbance bounds.
* `Cslib.Quantum.seqAcceptProb_invCard_smul_one_ge`, `Cslib.Quantum.postSelectSeq_rounds_le`:
  post-selection maximally-mixed lower bound and iteration cap.

## References

* [S. Aaronson, *QMA/qpoly Is Contained in PSPACE/poly: De-Merlinizing Quantum
  Protocols*][Aaronson2006].
* [S. Aaronson, *Shadow Tomography of Quantum States*][Aaronson2018].
* [J. Gao, *Quantum Union Bounds for Sequential Projective Measurements*][Gao2015].
* [T. Ogawa, H. Nagaoka, *Making Good Codes for Classical--Quantum Channel Coding via Quantum
  Hypothesis Testing*][OgawaNagaoka2007].
* [A. Winter, *Coding Theorem and Strong Converse for Quantum Channels*][Winter1999].
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped MatrixOrder ComplexOrder

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helper lemmas for Hermitian spectral calculus and `CFC.sqrt` -/

private theorem trace_eq_sum_eigenvalues_re {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H.trace.re = ∑ i : ι, hH.eigenvalues i := by
  simpa [Complex.re_sum] using congrArg Complex.re hH.trace_eq_sum_eigenvalues

private theorem traceNorm_pureState (u : EuclideanSpace ℂ ι) :
    (pureState u).traceNorm = ‖u‖ ^ 2 := by
  rw [(posSemidef_pureState u).traceNorm_eq_trace_re, trace_pureState]
  norm_cast

private theorem eigenvalues_le_one {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) (i : ι) :
    hΛ.isHermitian.eigenvalues i ≤ 1 :=
  hΛ.isHermitian.le_smul_one_iff_eigenvalues_le.mp (by simpa [one_smul, Matrix.le_iff] using hΛ1) i

private theorem posSemidef_one_sub_sqrt {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    (1 - CFC.sqrt Λ).PosSemidef := by
  rw [← Matrix.le_iff, CFC.sqrt_eq_real_sqrt Λ hΛ.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    ← cfc_const_one ℝ Λ (ha := hΛ.isHermitian.isSelfAdjoint)]
  exact hΛ.isHermitian.cfc_le_cfc_iff.mpr fun i =>
    (Real.sqrt_le_sqrt (eigenvalues_le_one hΛ hΛ1 i)).trans_eq Real.sqrt_one

private theorem posSemidef_sqrt_sub_self {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    (CFC.sqrt Λ - Λ).PosSemidef := by
  rw [← Matrix.le_iff, CFC.sqrt_eq_real_sqrt Λ hΛ.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  conv_lhs => rw [← cfc_id ℝ Λ (ha := hΛ.isHermitian.isSelfAdjoint)]
  refine hΛ.isHermitian.cfc_le_cfc_iff.mpr fun i => ?_
  have hnn := hΛ.eigenvalues_nonneg i
  have hle := eigenvalues_le_one hΛ hΛ1 i
  conv_lhs => rw [id, ← Real.sqrt_mul_self hnn]
  exact Real.sqrt_le_sqrt (by nlinarith)

private theorem sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-! ### Section 1: Exact rank-2 trace-norm identity -/

private theorem traceNorm_pureState_sub_pureState_fin2 (u v : EuclideanSpace ℂ (Fin 2)) :
    (pureState u - pureState v).traceNorm =
      Real.sqrt ((‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 - 4 * ‖inner ℂ u v‖ ^ 2) := by
  let D := pureState u - pureState v
  have hD : D.IsHermitian :=
    (posSemidef_pureState u).isHermitian.sub (posSemidef_pureState v).isHermitian
  rw [hD.traceNorm_eq_sum_abs_eigenvalues, Fin.sum_univ_two]
  set l0 : ℝ := hD.eigenvalues 0
  set l1 : ℝ := hD.eigenvalues 1
  have hsum : l0 + l1 = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
    have h := trace_eq_sum_eigenvalues_re hD
    rw [Fin.sum_univ_two] at h
    rw [← h]
    simp [D, trace_pureState, -Complex.ofReal_pow]
  have hsq : l0 ^ 2 + l1 ^ 2 = ‖u‖ ^ 4 + ‖v‖ ^ 4 - 2 * ‖inner ℂ u v‖ ^ 2 := by
    have h : (D * D).trace.re = ∑ i, hD.eigenvalues i ^ 2 :=
      hD.re_trace_mul_self_eq_sum_eigenvalues_sq
    rw [Fin.sum_univ_two] at h
    rw [← h]
    have hDD : (D * D).trace = (pureState u * pureState u).trace -
        (pureState u * pureState v).trace - (pureState v * pureState u).trace +
        (pureState v * pureState v).trace := by
      simp only [D, sub_mul, mul_sub, trace_sub]
      ring
    rw [hDD, trace_pureState_mul_pureState, trace_pureState_mul_pureState,
      trace_pureState_mul_pureState, trace_pureState_mul_pureState,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_inner_symm v u]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, RCLike.ofReal_eq_complex_ofReal,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    ring
  have hcs : ‖inner ℂ u v‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u v) 2
  have h2prod : 2 * (l0 * l1) = 2 * (‖inner ℂ u v‖ ^ 2 - ‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    linear_combination (l0 + l1 + (‖u‖ ^ 2 - ‖v‖ ^ 2)) * hsum - hsq
  have hprod_le : l0 * l1 ≤ 0 := by linarith
  have habs_sq : (|l0| + |l1|) ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 - 4 * ‖inner ℂ u v‖ ^ 2 := by
    have hprod_abs : |l0| * |l1| = -(l0 * l1) := by rw [← abs_mul, abs_of_nonpos hprod_le]
    linear_combination sq_abs l0 + sq_abs l1 + 2 * hprod_abs + hsq - h2prod
  rw [← habs_sq, Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]

omit [DecidableEq ι] in
private theorem isometry_orthonormal_pair {e₀ e₁ : EuclideanSpace ℂ ι}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : inner ℂ e₀ e₁ = 0) :
    let V : Matrix ι (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then e₀.ofLp i else e₁.ofLp i
    Vᴴ * V = 1 := by
  intro V
  have hdot (x y : EuclideanSpace ℂ ι) :
      ∑ i : ι, starRingEnd ℂ (x.ofLp i) * y.ofLp i = inner ℂ x y := by
    simpa [dotProduct, mul_comm] using (EuclideanSpace.inner_eq_star_dotProduct x y).symm
  ext a b
  rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases b
  · simp [V, conjTranspose_apply, hdot, inner_self_eq_norm_sq_to_K, h0]
  · simpa [V, conjTranspose_apply, hdot] using h01
  · have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
    simpa [V, conjTranspose_apply, hdot] using h10
  · simp [V, conjTranspose_apply, hdot, inner_self_eq_norm_sq_to_K, h1]

omit [DecidableEq ι] in
private theorem inner_isometry_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1) (x y : EuclideanSpace ℂ κ) :
    inner ℂ (WithLp.toLp 2 (V *ᵥ x.ofLp)) (WithLp.toLp 2 (V *ᵥ y.ofLp)) = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm (v := V *ᵥ y.ofLp),
    dotProduct_comm (w := star x.ofLp), star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV,
    vecMul_one]

omit [DecidableEq ι] in
private theorem exists_unit_smul {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    ∃ e : EuclideanSpace ℂ ι, ‖e‖ = 1 ∧ x = ((‖x‖ : ℝ) : ℂ) • e := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  · simp only [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
      one_smul]

/-- Exact trace norm of the difference of two (not necessarily normalized) rank-1 operators
`|u⟩⟨u| - |v⟩⟨v|`:
`‖|u⟩⟨u| - |v⟩⟨v|‖₁ = √((‖u‖² + ‖v‖²)² - 4 |⟨u, v⟩|²)`. -/
theorem traceNorm_pureState_sub_pureState (u v : EuclideanSpace ℂ ι) :
    (pureState u - pureState v).traceNorm =
      Real.sqrt ((‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 - 4 * ‖inner ℂ u v‖ ^ 2) := by
  by_cases hu : u = 0
  · subst hu
    rw [pureState_zero, zero_sub, traceNorm_neg, traceNorm_pureState v]
    simp [Real.sqrt_sq (sq_nonneg _)]
  obtain ⟨e₀, he₀, hu_eq⟩ := exists_unit_smul hu
  let α : ℂ := inner ℂ e₀ v
  let w : EuclideanSpace ℂ ι := v - α • e₀
  have hw_perp : inner ℂ e₀ w = 0 := by
    simp [w, α, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀]
  by_cases hw : w = 0
  · have hc (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hu_eq, sub_eq_zero.mp hw, pureState_smul, pureState_smul, hc, hc, ← sub_smul,
      ← Complex.ofReal_sub, traceNorm_smul, traceNorm_pureState e₀, he₀, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_smul, norm_smul, he₀,
      mul_one, mul_one, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀]
    simp only [one_pow, RCLike.ofReal_one, mul_one, norm_mul, Complex.norm_conj]
    exact congrArg Real.sqrt (by ring)
  obtain ⟨e₁, he₁, hw_eq⟩ := exists_unit_smul hw
  have he01 : inner ℂ e₀ e₁ = 0 :=
    (mul_eq_zero.mp (by rw [← inner_smul_right, ← hw_eq, hw_perp])).resolve_left
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
  let V : Matrix ι (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then e₀.ofLp i else e₁.ofLp i
  have hV : Vᴴ * V = 1 := isometry_orthonormal_pair he₀ he₁ he01
  have hVlin (a b : ℂ) : V.toEuclideanLin (WithLp.toLp 2 ![a, b]) = a • e₀ + b • e₁ := by
    ext i
    simp only [V, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hVu : V.toEuclideanLin (WithLp.toLp 2 ![((‖u‖ : ℝ) : ℂ), 0]) = u := by
    rw [hVlin, zero_smul, add_zero, ← hu_eq]
  have hVv : V.toEuclideanLin (WithLp.toLp 2 ![α, ((‖w‖ : ℝ) : ℂ)]) = v := by
    rw [hVlin, ← hw_eq, add_sub_cancel]
  rw [← hVu, ← hVv, ← densityConj_pureState, ← densityConj_pureState, densityConj_apply,
    densityConj_apply, ← Matrix.sub_mul, ← Matrix.mul_sub, traceNorm_isometry_conj hV,
    traceNorm_pureState_sub_pureState_fin2]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, inner_isometry_mulVec hV,
    Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hV]

/-! ### Section 2: Winter / Ogawa–Nagaoka Gentle Measurement Lemma -/

private theorem gentle_purification_identities {ρ Λ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    let Φ := matrixPurification (CFC.sqrt ρ)
    let Ψ := matrixPurification (CFC.sqrt Λ * CFC.sqrt ρ)
    partialTraceRight (pureState Φ) = ρ ∧
      partialTraceRight (pureState Ψ) = CFC.sqrt Λ * ρ * CFC.sqrt Λ ∧
      ‖Φ‖ ^ 2 = 1 ∧
      ‖Ψ‖ ^ 2 = (Λ * ρ).trace.re ∧
      inner ℂ Φ Ψ = (CFC.sqrt Λ * ρ).trace ∧
      (Λ * ρ).trace.re ≤ (CFC.sqrt Λ * ρ).trace.re := by
  let R := CFC.sqrt ρ
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hR_herm : Rᴴ = R := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
  let S := CFC.sqrt Λ
  have hSS : S * S = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have hS_herm : Sᴴ = S := (CFC.sqrt_nonneg Λ).posSemidef.isHermitian.eq
  refine ⟨partialTraceRight_pureState_sqrtPurification hρ.posSemidef, ?_,
    by rw [norm_sqrtPurification hρ, one_pow], ?_, ?_, ?_⟩
  · rw [partialTraceRight_pureState_matrixPurification, conjTranspose_mul, hR_herm, hS_herm,
      Matrix.mul_assoc, ← Matrix.mul_assoc R R S, hRR, ← Matrix.mul_assoc]
  · rw [norm_sq_matrixPurification, conjTranspose_mul, hR_herm, hS_herm]
    congr 1
    calc (R * S * (S * R)).trace = (R * (S * S * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * S * R * R).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
      _ = (Λ * ρ).trace := by rw [hSS, Matrix.mul_assoc, hRR]
  · rw [inner_matrixPurification, hR_herm, trace_mul_comm, Matrix.mul_assoc, hRR]
  · have h1 : 0 ≤ ((CFC.sqrt Λ - Λ) * ρ).trace.re :=
      (posSemidef_sqrt_sub_self hΛ hΛ1).re_trace_mul_nonneg hρ.posSemidef
    rw [sub_mul, trace_sub, Complex.sub_re] at h1
    linarith

/-- **Unnormalized Gentle Measurement Lemma** [OgawaNagaoka2007]: sharpening [Winter1999]
(`√(8ε)`), for any density matrix `ρ` and any POVM effect `0 ≤ Λ ≤ 1` with
`1 - ε ≤ Re Tr(Λ ρ)`, the unnormalized post-measurement operator `√Λ · ρ · √Λ` satisfies
`‖ρ - √Λ · ρ · √Λ‖₁ ≤ 2 √ε`. -/
theorem traceNorm_sub_sqrt_mul_sqrt_le {ρ Λ : Matrix ι ι ℂ} {ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (hε : 1 - ε ≤ (Λ * ρ).trace.re) :
    (ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ).traceNorm ≤ 2 * Real.sqrt ε := by
  let Φ := matrixPurification (CFC.sqrt ρ)
  let Ψ := matrixPurification (CFC.sqrt Λ * CFC.sqrt ρ)
  obtain ⟨hptΦ, hptΨ, hnormΦ, hnormΨ, hinner, ht_le_S⟩ :=
    gentle_purification_identities hρ hΛ hΛ1
  set t : ℝ := (Λ * ρ).trace.re
  have ht_nonneg : 0 ≤ t := hΛ.re_trace_mul_nonneg hρ.posSemidef
  have ht_le_norm : t ≤ ‖inner ℂ Φ Ψ‖ := hinner ▸ ht_le_S.trans (Complex.re_le_norm _)
  have hstep1 : (ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ).traceNorm ≤
      (pureState Φ - pureState Ψ).traceNorm :=
    (by rw [partialTraceRight_sub, hptΦ, hptΨ] :
      partialTraceRight (pureState Φ - pureState Ψ) = _) ▸
      traceNorm_partialTraceRight_le (pureState Φ - pureState Ψ)
  rw [traceNorm_pureState_sub_pureState, hnormΦ, hnormΨ] at hstep1
  have hsq_le : (1 + t) ^ 2 - 4 * ‖inner ℂ Φ Ψ‖ ^ 2 ≤ 4 * ε := by
    have h1 : 0 ≤ ((1 - Λ) * ρ).trace.re := hΛ1.re_trace_mul_nonneg hρ.posSemidef
    rw [sub_mul, Matrix.one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re] at h1
    nlinarith
  exact hstep1.trans ((Real.sqrt_le_sqrt hsq_le).trans_eq (sqrt_four_mul ε))

-- Keep `[DecidableEq ι]` uniformly with `traceDistance_postMeasurement_le` so `CFC.sqrt Λ`
-- synthesizes the same instance without `open scoped Classical in`.
set_option linter.unusedDecidableInType false in
/-- Whenever `0 < Re Tr(Λ ρ)`, the normalized post-measurement state
`normalizeDensity (√Λ · ρ · √Λ)` is a density matrix. -/
theorem isDensityMatrix_postMeasurement {ρ Λ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (ht : 0 < (Λ * ρ).trace.re) :
    IsDensityMatrix (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) := by
  have hS_herm : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ := (CFC.sqrt_nonneg Λ).posSemidef.isHermitian.eq
  have hpos : (CFC.sqrt Λ * ρ * CFC.sqrt Λ).PosSemidef := by
    simpa only [hS_herm] using hρ.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt Λ)
  have htr : (CFC.sqrt Λ * ρ * CFC.sqrt Λ).trace = (Λ * ρ).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg]
  exact isDensityMatrix_normalizeDensity hpos (by rwa [htr])

/-- **Normalized Gentle Measurement Lemma**: refining [Winter1999] and [OgawaNagaoka2007] via
canonical purification, for any density matrix `ρ` and any POVM effect `0 ≤ Λ ≤ 1` with
`0 < Re Tr(Λ ρ)` and `1 - ε ≤ Re Tr(Λ ρ)`, the normalized post-measurement state
`ρ' = normalizeDensity (√Λ · ρ · √Λ)` satisfies `traceDistance ρ ρ' ≤ √ε`. -/
theorem traceDistance_postMeasurement_le {ρ Λ : Matrix ι ι ℂ} {ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (ht : 0 < (Λ * ρ).trace.re) (hε : 1 - ε ≤ (Λ * ρ).trace.re) :
    traceDistance ρ (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) ≤ Real.sqrt ε := by
  let Φ := matrixPurification (CFC.sqrt ρ)
  let Ψ := matrixPurification (CFC.sqrt Λ * CFC.sqrt ρ)
  obtain ⟨hptΦ, hptΨ, hnormΦ, hnormΨ, hinnerΨ, ht_le_S⟩ :=
    gentle_purification_identities hρ hΛ hΛ1
  set t : ℝ := (Λ * ρ).trace.re
  have htr_S : (CFC.sqrt Λ * ρ * CFC.sqrt Λ).trace.re = t := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg]
  let r : ℝ := (Real.sqrt t)⁻¹
  let Ψ' : EuclideanSpace ℂ (ι × ι) := r • Ψ
  have hptΨ' : partialTraceRight (pureState Ψ') =
      normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ) := by
    rw [pureState_real_smul, show r ^ 2 = t⁻¹ by rw [inv_pow, Real.sq_sqrt ht.le],
      partialTraceRight_real_smul, hptΨ, normalizeDensity_apply, htr_S]
  have hnormΨ' : ‖Ψ'‖ ^ 2 = 1 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt ht.le, hnormΨ,
      inv_mul_cancel₀ ht.ne']
  have hsqrt_le_norm : Real.sqrt t ≤ ‖inner ℂ Φ Ψ'‖ := by
    have hinner : inner ℂ Φ Ψ' = (r : ℂ) * (CFC.sqrt Λ * ρ).trace := by
      rw [show Ψ' = (r : ℂ) • Ψ from (Complex.coe_smul r Ψ).symm, inner_smul_right, hinnerΨ]
    rw [hinner, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t))]
    calc Real.sqrt t = r * t := by
          conv_rhs => rw [← Real.mul_self_sqrt ht.le]
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_mul]
      _ ≤ r * ‖(CFC.sqrt Λ * ρ).trace‖ :=
          mul_le_mul_of_nonneg_left (ht_le_S.trans (Complex.re_le_norm _))
            (inv_nonneg.mpr (Real.sqrt_nonneg t))
  have hstep := traceDistance_partialTraceRight_le (pureState Φ) (pureState Ψ')
  rw [hptΦ, hptΨ'] at hstep
  refine hstep.trans ?_
  unfold traceDistance
  rw [traceNorm_pureState_sub_pureState, hnormΦ, hnormΨ']
  have ht_le_sq : t ≤ ‖inner ℂ Φ Ψ'‖ ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg t) hsqrt_le_norm
    rwa [Real.mul_self_sqrt ht.le, ← sq] at h
  calc Real.sqrt ((1 + 1) ^ 2 - 4 * ‖inner ℂ Φ Ψ'‖ ^ 2) / 2
      ≤ Real.sqrt (4 * ε) / 2 :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    _ = Real.sqrt ε := by rw [sqrt_four_mul]; ring

/-! ### Section 3: Gao's Quadratically Sharp General-POVM & Projective Quantum Union Bound -/

omit [DecidableEq ι] in
private theorem inner_mulVec_of_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℂ ι) :
    inner ℂ (WithLp.toLp 2 (A.mulVec u.ofLp)) v =
      inner ℂ u (WithLp.toLp 2 (A.mulVec v.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm (v := v.ofLp),
    dotProduct_comm (w := star u.ofLp), star_mulVec, hA.eq, dotProduct_mulVec]

omit [DecidableEq ι] in
private theorem trace_mul_pureState_eq_inner (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * pureState ψ).trace = inner ℂ ψ (WithLp.toLp 2 (A.mulVec ψ.ofLp)) := by
  rw [trace_mul_pureState, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq ι] in
private theorem re_inner_mulVec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℂ ι) :
    0 ≤ (inner ℂ u (WithLp.toLp 2 (A.mulVec u.ofLp))).re := by
  rw [← trace_mul_pureState_eq_inner A u]
  exact hA.re_trace_mul_nonneg (posSemidef_pureState u)

omit [DecidableEq ι] in
private theorem norm_sq_mulVec_of_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ^ 2 =
      (inner ℂ x (WithLp.toLp 2 ((A * A).mulVec x.ofLp))).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_mulVec_of_hermitian hA x]
  congr 2
  ext i
  simp [mulVec_mulVec]

private theorem gao_one_step_ident {Λ : Matrix ι ι ℂ} (hΛ : Λ.PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    let S := CFC.sqrt Λ
    let R := 1 - S
    let Q := 1 - Λ
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 (S.mulVec φ.ofLp)
    ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 =
        2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re -
          (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re ∧
      ‖φ‖ ^ 2 - ‖φ'‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
  intro S R Q φ'
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian
  have hR_herm : R.IsHermitian := isHermitian_one.sub hS_herm
  have hSS : S * S = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have h2R : (2 : ℂ) • R - R * R = Q := by
    simp only [R, Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hSS, two_smul]
    abel
  let Rφ : EuclideanSpace ℂ ι := WithLp.toLp 2 (R.mulVec φ.ofLp)
  have hdiff : ψ - φ' = (ψ - φ) + Rφ := by
    ext i
    change ψ.ofLp i - (S.mulVec φ.ofLp) i = (ψ.ofLp i - φ.ofLp i) + (R.mulVec φ.ofLp) i
    simp only [R, sub_mulVec, one_mulVec, Pi.sub_apply]
    ring
  have hstep_norm : ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 = 2 * (inner ℂ (ψ - φ) Rφ).re + ‖Rφ‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (ψ - φ) Rφ
    rw [← hdiff, RCLike.re_to_complex] at h
    linarith
  have hdrop : ‖φ‖ ^ 2 - ‖φ'‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) φ, RCLike.re_to_complex,
      norm_sq_mulVec_of_hermitian hS_herm φ, hSS, ← Complex.sub_re, ← inner_sub_right]
    congr 2
    ext i
    simp [Q, sub_mulVec, one_mulVec]
  refine ⟨?_, hdrop⟩
  rw [hstep_norm, inner_sub_left, Complex.sub_re, norm_sq_mulVec_of_hermitian hR_herm φ]
  have h2R_re : 2 * (inner ℂ φ Rφ).re -
      (inner ℂ φ (WithLp.toLp 2 ((R * R).mulVec φ.ofLp))).re =
      (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
    have hvec : (2 : ℂ) • Rφ - WithLp.toLp 2 ((R * R).mulVec φ.ofLp) =
        WithLp.toLp 2 (Q.mulVec φ.ofLp) := by
      ext i
      rw [← h2R]
      simp [Rφ, sub_mulVec, smul_mulVec]
    rw [← hvec, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re]
    norm_num
  linarith

omit [DecidableEq ι] in
private theorem gao_one_step_young {R : Matrix ι ι ℂ} (hR : R.PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re ≤
      2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec ψ.ofLp))).re +
        (1 / 2 : ℝ) * (inner ℂ φ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re := by
  classical
  let SR := CFC.sqrt R
  have hSR_herm : SR.IsHermitian := (CFC.sqrt_nonneg R).posSemidef.isHermitian
  have hSR_sq : SR * SR = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 (SR.mulVec ψ.ofLp)
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (SR.mulVec φ.ofLp)
  have huv : inner ℂ u v = inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp)) := by
    rw [inner_mulVec_of_hermitian hSR_herm ψ v]
    congr 1
    ext i
    simp [v, mulVec_mulVec, hSR_sq]
  have hu_sq : ‖u‖ ^ 2 = (inner ℂ ψ (WithLp.toLp 2 (R.mulVec ψ.ofLp))).re := by
    rw [norm_sq_mulVec_of_hermitian hSR_herm ψ, hSR_sq]
  have hv_sq : ‖v‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re := by
    rw [norm_sq_mulVec_of_hermitian hSR_herm φ, hSR_sq]
  have hcs : (inner ℂ u v).re ≤ ‖u‖ * ‖v‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u v)
  rw [huv] at hcs
  nlinarith [sq_nonneg (2 * ‖u‖ - ‖v‖), hu_sq, hv_sq]

private theorem gao_one_step {Λ : Matrix ι ι ℂ} (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 ((CFC.sqrt Λ).mulVec φ.ofLp)
    ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 + (1 / 2 : ℝ) * (‖φ‖ ^ 2 - ‖φ'‖ ^ 2) ≤
      2 * (inner ℂ ψ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec ψ.ofLp))).re := by
  intro φ'
  obtain ⟨hident, hdrop⟩ := gao_one_step_ident hΛ ψ φ
  have hcs := gao_one_step_young (posSemidef_one_sub_sqrt hΛ hΛ1) ψ φ
  have hnn := re_inner_mulVec_nonneg (posSemidef_sqrt_sub_self hΛ hΛ1) φ
  have hvec : WithLp.toLp 2 ((CFC.sqrt Λ - Λ).mulVec φ.ofLp) =
      WithLp.toLp 2 ((1 - Λ).mulVec φ.ofLp) - WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec φ.ofLp) := by
    apply PiLp.ext
    intro i
    have : CFC.sqrt Λ - Λ = (1 - Λ) - (1 - CFC.sqrt Λ) := by abel
    rw [this]
    simp [sub_mulVec]
  rw [hvec, inner_sub_right, Complex.sub_re] at hnn
  linarith

/-- **Pure-vector telescoping bound for sequential POVM measurements**: generalizing the
projective telescoping step of [Gao2015] to arbitrary POVM effects `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for
any list `Λs` of POVM effects and any vector `ψ`, setting `ψ_out = (Λs.map CFC.sqrt).prod *ᵥ ψ`
(with right-to-left `List.prod` order: the last effect acts first and the head acts last, while
the right-hand sum is permutation-invariant),
`‖ψ - ψ_out‖² + (1/2)(‖ψ‖² - ‖ψ_out‖²) ≤ 2 ∑_{Λ ∈ Λs} Re ⟨ψ, (1 - √Λ) ψ⟩`. -/
theorem norm_sub_prod_sqrt_mulVec_sq_add_half_le (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) (ψ : EuclideanSpace ℂ ι) :
    let ψ_out : EuclideanSpace ℂ ι :=
      WithLp.toLp 2 (((Λs.map CFC.sqrt).prod).mulVec ψ.ofLp)
    ‖ψ - ψ_out‖ ^ 2 + (1 / 2 : ℝ) * (‖ψ‖ ^ 2 - ‖ψ_out‖ ^ 2) ≤
      2 * (Λs.map fun Λ =>
        (inner ℂ ψ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec ψ.ofLp))).re).sum := by
  induction Λs with
  | nil => simp [one_mulVec]
  | cons Λ rest ih =>
    dsimp only
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have hrest := ih fun M hM => hΛs M (List.mem_cons_of_mem Λ hM)
    dsimp only at hrest
    let φ : EuclideanSpace ℂ ι := WithLp.toLp 2 (((rest.map CFC.sqrt).prod).mulVec ψ.ofLp)
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 ((CFC.sqrt Λ).mulVec φ.ofLp)
    have hφ'_eq : WithLp.toLp 2 ((((Λ :: rest).map CFC.sqrt).prod).mulVec ψ.ofLp) = φ' := by
      apply PiLp.ext; intro i
      simp [φ', φ, List.map_cons, List.prod_cons, mulVec_mulVec]
    have hstep := gao_one_step hΛ.1 hΛ.2 ψ φ
    dsimp only at hstep
    rw [hφ'_eq]
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem re_trace_mul_density_mul_conjTranspose {A ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    let hH := hρ.posSemidef.isHermitian
    (A * ρ * Aᴴ).trace.re =
      ∑ i : ι, hH.eigenvalues i * ‖WithLp.toLp 2 (A.mulVec (hH.eigenvectorBasis i).ofLp)‖ ^ 2 := by
  intro hH
  conv_lhs => rw [hermitian_eq_sum_pureState hH]
  rw [Finset.mul_sum, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    mul_pureState_mul_conjTranspose, trace_pureState, Complex.ofReal_re]

private theorem sum_re_trace_one_sub_sqrt_eq {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) :
    let hH := hρ.posSemidef.isHermitian
    (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum =
      ∑ i : ι, hH.eigenvalues i * (Λs.map fun Λ =>
        (inner ℂ (hH.eigenvectorBasis i)
          (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (hH.eigenvectorBasis i).ofLp))).re).sum := by
  intro hH
  have hterm : ∀ Λ : Matrix ι ι ℂ, ((1 - CFC.sqrt Λ) * ρ).trace.re =
      ∑ i : ι, hH.eigenvalues i * (inner ℂ (hH.eigenvectorBasis i)
        (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (hH.eigenvectorBasis i).ofLp))).re := fun Λ => by
    conv_lhs => rw [hermitian_eq_sum_pureState hH]
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      trace_mul_pureState_eq_inner]
  induction Λs with
  | nil => simp
  | cons Λ rest ih =>
    simp only [List.map_cons, List.sum_cons, hterm Λ, ih, mul_add, Finset.sum_add_distrib]

private theorem sum_re_trace_one_sub_sqrt_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum ≤
      (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  induction Λs with
  | nil => simp
  | cons Λ rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have hle : ((1 - CFC.sqrt Λ) * ρ).trace.re ≤ ((1 - Λ) * ρ).trace.re := by
      have hnn : 0 ≤ ((CFC.sqrt Λ - Λ) * ρ).trace.re :=
        (posSemidef_sqrt_sub_self hΛ.1 hΛ.2).re_trace_mul_nonneg hρ.posSemidef
      have hsub : (1 - Λ) * ρ - (1 - CFC.sqrt Λ) * ρ = (CFC.sqrt Λ - Λ) * ρ := by
        rw [← sub_mul]; congr 1; abel
      rw [← hsub, trace_sub, Complex.sub_re] at hnn
      linarith
    exact add_le_add hle (ih fun M hM => hΛs M (List.mem_cons_of_mem Λ hM))

private theorem one_sub_re_trace_mul_density_mul_conjTranspose {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (M : Matrix ι ι ℂ) :
    let hH := hρ.posSemidef.isHermitian
    1 - (M * ρ * Mᴴ).trace.re =
      ∑ i : ι, hH.eigenvalues i *
        (‖hH.eigenvectorBasis i‖ ^ 2 -
          ‖WithLp.toLp 2 (M.mulVec (hH.eigenvectorBasis i).ofLp)‖ ^ 2) := by
  intro hH
  have hsum_e : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [← trace_eq_sum_eigenvalues_re hH, hρ.trace_eq_one, Complex.one_re]
  have hMρ := re_trace_mul_density_mul_conjTranspose (A := M) hρ
  simp_rw [hMρ, mul_sub, Finset.sum_sub_distrib, hH.eigenvectorBasis.orthonormal.1, one_pow,
    mul_one, hsum_e]

/-- **Quadratically sharp General-POVM Quantum Union Bound (square-root form)**: generalizing the
projective bound [Gao2015] to arbitrary POVM effects `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for any density
matrix `ρ` and any list `Λs` of POVM effects, setting `M = (Λs.map CFC.sqrt).prod` (right-to-left
`List.prod` order; the failure sum on the right-hand side is permutation-invariant),
`1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - √Λ) ρ)`. -/
theorem quantumUnionBound_sqrt_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    let M := (Λs.map CFC.sqrt).prod
    1 - (M * ρ * Mᴴ).trace.re ≤
      4 * (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum := by
  intro M
  let hH := hρ.posSemidef.isHermitian
  let v : ι → EuclideanSpace ℂ ι := fun i => hH.eigenvectorBasis i
  have hLHS : 1 - (M * ρ * Mᴴ).trace.re =
      ∑ i : ι, hH.eigenvalues i * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2) :=
    one_sub_re_trace_mul_density_mul_conjTranspose hρ M
  rw [hLHS, sum_re_trace_one_sub_sqrt_eq hρ Λs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpure := norm_sub_prod_sqrt_mulVec_sq_add_half_le Λs hΛs (v i)
  have hbound : ‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2 ≤
      4 * (Λs.map fun Λ =>
        (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re).sum := by
    nlinarith [sq_nonneg ‖v i - WithLp.toLp 2 (M.mulVec (v i).ofLp)‖]
  linarith [mul_le_mul_of_nonneg_left hbound (hρ.posSemidef.eigenvalues_nonneg i)]

/-- **Quadratically sharp General-POVM Quantum Union Bound**: strengthening [Aaronson2006] and
generalizing [Gao2015] from orthogonal projectors to arbitrary POVM effects `0 ≤ Λ ≤ 1` via
`CFC.sqrt`, for any density matrix `ρ` and any list `Λs` of POVM effects, setting
`M = (Λs.map CFC.sqrt).prod` (right-to-left `List.prod` order: the last element acts first and the
head acts last, while the right-hand sum is permutation-invariant),
`1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ)`. -/
theorem quantumUnionBound_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    let M := (Λs.map CFC.sqrt).prod
    1 - (M * ρ * Mᴴ).trace.re ≤
      4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  have h1 := quantumUnionBound_sqrt_le hρ Λs hΛs
  have h2 := sum_re_trace_one_sub_sqrt_le hρ Λs hΛs
  linarith

/-- **Projective Quantum Union Bound** [Gao2015]: for any density matrix `ρ` and any list `Ps` of
orthogonal projectors (`Pᴴ = P`, `P * P = P`), where `Ps.prod` composes operators right-to-left
(the last projector acts first and the head acts last, while the failure sum is
permutation-invariant), `1 - Re Tr(Ps.prod * ρ * Ps.prodᴴ) ≤ 4 ∑_{P ∈ Ps} Re Tr((1 - P) ρ)`. -/
theorem quantumUnionBound_projector_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Ps : List (Matrix ι ι ℂ)) (hPs : ∀ P ∈ Ps, P.IsHermitian ∧ P * P = P) :
    1 - (Ps.prod * ρ * Ps.prodᴴ).trace.re ≤
      4 * (Ps.map fun P => ((1 - P) * ρ).trace.re).sum := by
  have hpos : ∀ P ∈ Ps, P.PosSemidef ∧ (1 - P).PosSemidef := fun P hP => by
    obtain ⟨hH, hidem⟩ := hPs P hP
    refine ⟨(show P = Pᴴ * P by rw [hH.eq, hidem]) ▸ posSemidef_conjTranspose_mul_self P, ?_⟩
    have h1 : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [conjTranspose_sub, conjTranspose_one, hH.eq, sub_mul, mul_sub, mul_sub, Matrix.one_mul,
        Matrix.one_mul, Matrix.mul_one, hidem]
      abel
    exact h1 ▸ posSemidef_conjTranspose_mul_self (1 - P)
  have hmap : Ps.map CFC.sqrt = Ps :=
    (List.map_congr_left fun P hP => CFC.sqrt_unique (hPs P hP).2 (hpos P hP).1.nonneg).trans
      (List.map_id Ps)
  simpa only [hmap] using quantumUnionBound_le hρ Ps hpos

/-! ### Section 4: Sequential Gentle-Measurement Composition and Post-Selection -/

/-- Normalized post-measurement state `normalizeDensity (√Λ · ρ · √Λ)` after observing acceptance
for a two-outcome POVM effect `0 ≤ Λ ≤ 1`. -/
noncomputable def postMeasureStep (Λ ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)

/-- Equation specification for `postMeasureStep`. -/
@[simp] theorem postMeasureStep_eq (Λ ρ : Matrix ι ι ℂ) :
    postMeasureStep Λ ρ = normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ) := by rfl

/-- Ordered Kraus product `(Λs.reverse.map CFC.sqrt).prod` applying `Λs` from left (head) to
right (last). -/
noncomputable def seqKraus (Λs : List (Matrix ι ι ℂ)) : Matrix ι ι ℂ :=
  (Λs.reverse.map CFC.sqrt).prod

/-- `seqKraus` on the empty list is the identity matrix. -/
@[simp] theorem seqKraus_nil : seqKraus ([] : List (Matrix ι ι ℂ)) = 1 := by
  simp [seqKraus]

/-- Left-to-right composition law for `seqKraus`: `Λ` acts first, then `rest`. -/
theorem seqKraus_cons (Λ : Matrix ι ι ℂ) (rest : List (Matrix ι ι ℂ)) :
    seqKraus (Λ :: rest) = seqKraus rest * CFC.sqrt Λ := by
  simp [seqKraus]

/-- Normalized state after sequentially post-selecting on acceptance of each POVM effect in `Λs`
from left to right. -/
noncomputable def postMeasureSeq (Λs : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Λs.foldl (fun σ Λ => postMeasureStep Λ σ) ρ

/-- Base case of `postMeasureSeq`. -/
@[simp] theorem postMeasureSeq_nil (ρ : Matrix ι ι ℂ) :
    postMeasureSeq [] ρ = ρ := by rfl

/-- Inductive step of `postMeasureSeq`. -/
theorem postMeasureSeq_cons (Λ : Matrix ι ι ℂ) (rest : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) :
    postMeasureSeq (Λ :: rest) ρ = postMeasureSeq rest (postMeasureStep Λ ρ) := by rfl

/-- Concatenation composition law for `postMeasureSeq`. -/
theorem postMeasureSeq_append (Λs₁ Λs₂ : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) :
    postMeasureSeq (Λs₁ ++ Λs₂) ρ = postMeasureSeq Λs₂ (postMeasureSeq Λs₁ ρ) :=
  List.foldl_append

/-- Joint probability `Re Tr(M ρ Mᴴ)` that every measurement in `Λs` accepts in sequence on `ρ`. -/
noncomputable def seqAcceptProb (Λs : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) : ℝ :=
  (seqKraus Λs * ρ * (seqKraus Λs)ᴴ).trace.re

/-- Joint acceptance probability on an empty sequence is `Re Tr(ρ)`. -/
@[simp] theorem seqAcceptProb_nil (ρ : Matrix ι ι ℂ) :
    seqAcceptProb [] ρ = ρ.trace.re := by
  simp [seqAcceptProb]

/-- Joint acceptance probability is nonnegative for every positive semidefinite operator. -/
theorem seqAcceptProb_nonneg {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (Λs : List (Matrix ι ι ℂ)) :
    0 ≤ seqAcceptProb Λs ρ :=
  (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same (seqKraus Λs)).trace_nonneg).1

omit [DecidableEq ι] in
private theorem trace_mul_density_mul_of_sq_eq {S Λ ρ : Matrix ι ι ℂ} (hS : S * S = Λ) :
    (S * ρ * S).trace = (Λ * ρ).trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hS]

omit [DecidableEq ι] in
private theorem posSemidef_herm_mul_density_mul_herm {S ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hS : Sᴴ = S) : (S * ρ * S).PosSemidef := by
  simpa only [hS] using hρ.mul_mul_conjTranspose_same S

/-- Chain rule for `seqAcceptProb`:
`seqAcceptProb (Λ :: rest) ρ = Tr(Λ ρ) * seqAcceptProb rest (postMeasureStep Λ ρ)`. -/
theorem seqAcceptProb_cons {ρ Λ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hΛ : Λ.PosSemidef)
    (rest : List (Matrix ι ι ℂ)) :
    seqAcceptProb (Λ :: rest) ρ =
      (Λ * ρ).trace.re * seqAcceptProb rest (postMeasureStep Λ ρ) := by
  let B := CFC.sqrt Λ * ρ * CFC.sqrt Λ
  have hS_herm : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian.eq
  have hB_psd : B.PosSemidef := posSemidef_herm_mul_density_mul_herm hρ hS_herm
  have hB_tr : B.trace.re = (Λ * ρ).trace.re := congrArg Complex.re
    (trace_mul_density_mul_of_sq_eq (CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg))
  have hB_eq : B = (Λ * ρ).trace.re • postMeasureStep Λ ρ := by
    rw [postMeasureStep_eq, ← hB_tr]
    exact (trace_smul_normalizeDensity hB_psd).symm
  have hmul : seqKraus (Λ :: rest) * ρ * (seqKraus (Λ :: rest))ᴴ =
      (Λ * ρ).trace.re • (seqKraus rest * postMeasureStep Λ ρ * (seqKraus rest)ᴴ) := by
    rw [seqKraus_cons, conjTranspose_mul, hS_herm]
    calc (seqKraus rest * CFC.sqrt Λ) * ρ * (CFC.sqrt Λ * (seqKraus rest)ᴴ)
        = seqKraus rest * B * (seqKraus rest)ᴴ := by simp only [B, Matrix.mul_assoc]
      _ = (Λ * ρ).trace.re • (seqKraus rest * postMeasureStep Λ ρ * (seqKraus rest)ᴴ) := by
          conv_lhs => rw [hB_eq]
          rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [seqAcceptProb, hmul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

private theorem re_trace_effect_mul_le_trace {Λ ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    (Λ * ρ).trace.re ≤ ρ.trace.re := by
  have hnn : 0 ≤ ((1 - Λ) * ρ).trace.re := hΛ1.re_trace_mul_nonneg hρ
  rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hnn
  linarith

/-- `seqAcceptProb Λs ρ ≤ Re Tr(ρ)` for any positive semidefinite operator `ρ` and POVM sequence. -/
theorem seqAcceptProb_le_trace {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    seqAcceptProb Λs ρ ≤ ρ.trace.re := by
  induction Λs generalizing ρ with
  | nil => simp
  | cons Λ rest ih =>
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    rw [seqAcceptProb_cons hρ hΛ.1 rest]
    have ht_nn : 0 ≤ (Λ * ρ).trace.re := hΛ.1.re_trace_mul_nonneg hρ
    rcases ht_nn.eq_or_lt with ht0 | ht_pos
    · rw [← ht0, zero_mul]
      exact (Complex.nonneg_iff.mp hρ.trace_nonneg).1
    · have hS_herm : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian.eq
      have hB_tr : (CFC.sqrt Λ * ρ * CFC.sqrt Λ).trace.re = (Λ * ρ).trace.re := congrArg Complex.re
        (trace_mul_density_mul_of_sq_eq (CFC.sqrt_mul_sqrt_self Λ hΛ.1.nonneg))
      have hstep : IsDensityMatrix (postMeasureStep Λ ρ) := by
        rw [postMeasureStep_eq]
        exact isDensityMatrix_normalizeDensity (posSemidef_herm_mul_density_mul_herm hρ hS_herm)
          (hB_tr ▸ ht_pos)
      have ih' := ih hstep.posSemidef fun M hM => hΛs M (List.mem_cons_of_mem Λ hM)
      rw [hstep.trace_eq_one, Complex.one_re] at ih'
      calc (Λ * ρ).trace.re * seqAcceptProb rest (postMeasureStep Λ ρ)
          ≤ (Λ * ρ).trace.re * 1 := mul_le_mul_of_nonneg_left ih' ht_nn
        _ ≤ ρ.trace.re := by rw [mul_one]; exact re_trace_effect_mul_le_trace hρ hΛ.2

/-- Joint sequential acceptance probability is at most `1` on any density matrix. -/
theorem seqAcceptProb_le_one {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    seqAcceptProb Λs ρ ≤ 1 := by
  have h := seqAcceptProb_le_trace hρ.posSemidef Λs hΛs
  rwa [hρ.trace_eq_one, Complex.one_re] at h

private theorem postMeasureSeq_zero (Λs : List (Matrix ι ι ℂ)) :
    postMeasureSeq Λs (0 : Matrix ι ι ℂ) = 0 := by
  induction Λs with
  | nil => rfl
  | cons Λ rest ih =>
    simpa only [postMeasureSeq_cons, postMeasureStep_eq, Matrix.mul_zero, Matrix.zero_mul,
      normalizeDensity_apply, smul_zero] using ih

/-- Iterative step-by-step normalization `postMeasureSeq Λs ρ` equals
`normalizeDensity (seqKraus Λs * ρ * (seqKraus Λs)ᴴ)` (with both sides equal to `0` on
zero-probability branches). -/
theorem postMeasureSeq_eq_normalizeDensity {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef) :
    postMeasureSeq Λs ρ = normalizeDensity (seqKraus Λs * ρ * (seqKraus Λs)ᴴ) := by
  induction Λs generalizing ρ with
  | nil =>
    rw [postMeasureSeq_nil, seqKraus_nil, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
      normalizeDensity_apply, hρ.trace_eq_one, Complex.one_re, inv_one, one_smul]
  | cons Λ rest ih =>
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have hS_herm : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian.eq
    let B := CFC.sqrt Λ * ρ * CFC.sqrt Λ
    have hB_psd : B.PosSemidef := posSemidef_herm_mul_density_mul_herm hρ.posSemidef hS_herm
    have htr_B : B.trace.re = (Λ * ρ).trace.re := congrArg Complex.re
      (trace_mul_density_mul_of_sq_eq (CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg))
    have ht_nn : 0 ≤ (Λ * ρ).trace.re := hΛ.re_trace_mul_nonneg hρ.posSemidef
    rcases ht_nn.eq_or_lt with ht0 | hstep_pos
    · have hB_tr0 : B.trace = 0 :=
        Complex.ext (htr_B.trans ht0.symm) (Complex.nonneg_iff.mp hB_psd.trace_nonneg).2.symm
      have hB0 : B = 0 := hB_psd.trace_eq_zero_iff.mp hB_tr0
      have hstep0 : postMeasureStep Λ ρ = 0 := by
        change normalizeDensity B = 0
        rw [hB0, normalizeDensity_apply, smul_zero]
      have hkraus0 : seqKraus (Λ :: rest) * ρ * (seqKraus (Λ :: rest))ᴴ = 0 := by
        rw [seqKraus_cons, conjTranspose_mul, hS_herm]
        calc (seqKraus rest * CFC.sqrt Λ) * ρ * (CFC.sqrt Λ * (seqKraus rest)ᴴ)
            = seqKraus rest * B * (seqKraus rest)ᴴ := by simp only [B, Matrix.mul_assoc]
          _ = 0 := by rw [hB0, Matrix.mul_zero, Matrix.zero_mul]
      rw [postMeasureSeq_cons, hstep0, postMeasureSeq_zero, hkraus0, normalizeDensity_apply,
        smul_zero]
    · have hstep_dm : IsDensityMatrix (postMeasureStep Λ ρ) :=
        isDensityMatrix_postMeasurement hρ hΛ hstep_pos
      rw [postMeasureSeq_cons, ih hstep_dm (fun M hM => hΛs M (List.mem_cons_of_mem Λ hM))]
      have hsc : seqKraus rest * postMeasureStep Λ ρ * (seqKraus rest)ᴴ =
          (Λ * ρ).trace.re⁻¹ • (seqKraus (Λ :: rest) * ρ * (seqKraus (Λ :: rest))ᴴ) := by
        rw [postMeasureStep_eq, normalizeDensity_apply, htr_B, seqKraus_cons, conjTranspose_mul,
          hS_herm, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      rw [hsc, normalizeDensity_smul (inv_ne_zero hstep_pos.ne')]

/-- Whenever `0 < seqAcceptProb Λs ρ`, `postMeasureSeq Λs ρ` is a valid density matrix. -/
theorem isDensityMatrix_postMeasureSeq {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef)
    (hpos : 0 < seqAcceptProb Λs ρ) :
    IsDensityMatrix (postMeasureSeq Λs ρ) := by
  rw [postMeasureSeq_eq_normalizeDensity hρ Λs hΛs]
  exact isDensityMatrix_normalizeDensity
    (hρ.posSemidef.mul_mul_conjTranspose_same (seqKraus Λs)) hpos

/-- **Adaptive Sequential Gentle Measurement Composition** ([Aaronson2006], [Aaronson2018] §3):
if along the trajectory `ρ_i = postMeasureSeq (Λs.take i) ρ`, each POVM effect `0 ≤ Λs[i] ≤ 1`
satisfies `0 < Re Tr(Λs[i] ρ_i)` and `1 - ε i ≤ Re Tr(Λs[i] ρ_i)`, then `postMeasureSeq Λs ρ` is a
density matrix within trace distance `∑ i, √(ε i)` of `ρ`, and joint acceptance probability is at
least `1 - ∑ i, ε i`. -/
theorem traceDistance_postMeasureSeq_le_sum {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (ε : Fin Λs.length → ℝ)
    (hstep : ∀ i : Fin Λs.length,
      0 < (Λs[i] * postMeasureSeq (Λs.take i) ρ).trace.re ∧
        1 - ε i ≤ (Λs[i] * postMeasureSeq (Λs.take i) ρ).trace.re) :
    IsDensityMatrix (postMeasureSeq Λs ρ) ∧
      traceDistance ρ (postMeasureSeq Λs ρ) ≤ ∑ i : Fin Λs.length, Real.sqrt (ε i) ∧
      1 - ∑ i : Fin Λs.length, ε i ≤ seqAcceptProb Λs ρ := by
  induction Λs generalizing ρ with
  | nil =>
    refine ⟨hρ, ?_, ?_⟩
    · simp [traceDistance]
    · simp [hρ.trace_eq_one]
  | cons Λ rest ih =>
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have h0 := hstep 0
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, List.take_zero,
      postMeasureSeq_nil] at h0
    let ρ₁ := postMeasureStep Λ ρ
    have hρ₁ : IsDensityMatrix ρ₁ := isDensityMatrix_postMeasurement hρ hΛ.1 h0.1
    have hd₁ : traceDistance ρ ρ₁ ≤ Real.sqrt (ε 0) :=
      traceDistance_postMeasurement_le hρ hΛ.1 hΛ.2 h0.1 h0.2
    have hrest_step : ∀ j : Fin rest.length,
        0 < (rest[j] * postMeasureSeq (rest.take j) ρ₁).trace.re ∧
          1 - ε j.succ ≤ (rest[j] * postMeasureSeq (rest.take j) ρ₁).trace.re := fun j => by
      simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
        postMeasureSeq_cons] using hstep j.succ
    obtain ⟨hρ_fin, hd_rest, hp_rest⟩ :=
      ih hρ₁ (fun M hM => hΛs M (List.mem_cons_of_mem Λ hM)) (fun j => ε j.succ) hrest_step
    have hsum_sqrt : ∑ i : Fin (Λ :: rest).length, Real.sqrt (ε i) =
        Real.sqrt (ε 0) + ∑ j : Fin rest.length, Real.sqrt (ε j.succ) := Fin.sum_univ_succ _
    have hsum_eps : ∑ i : Fin (Λ :: rest).length, ε i =
        ε 0 + ∑ j : Fin rest.length, ε j.succ := Fin.sum_univ_succ _
    refine ⟨hρ_fin, ?_, ?_⟩
    · rw [postMeasureSeq_cons, hsum_sqrt]
      exact (traceDistance_triangle ρ ρ₁ (postMeasureSeq rest ρ₁)).trans (add_le_add hd₁ hd_rest)
    · rw [seqAcceptProb_cons hρ.posSemidef hΛ.1 rest, hsum_eps]
      have hp1_le : (Λ * ρ).trace.re ≤ 1 := by
        simpa only [hρ.trace_eq_one, Complex.one_re] using
          re_trace_effect_mul_le_trace hρ.posSemidef hΛ.2
      have hp2_le : seqAcceptProb rest ρ₁ ≤ 1 :=
        seqAcceptProb_le_one hρ₁ rest (fun M hM => hΛs M (List.mem_cons_of_mem Λ hM))
      have hmul : (Λ * ρ).trace.re * (1 - seqAcceptProb rest ρ₁) ≤
          1 - seqAcceptProb rest ρ₁ :=
        mul_le_of_le_one_left (sub_nonneg.mpr hp2_le) hp1_le
      linarith

/-- **Quantum Union Bound on `seqAcceptProb`** ([Gao2015], [Aaronson2018] Lemma 12, p. 13):
for any density matrix `ρ` and POVM effects `Λs`,
`1 - 4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ) ≤ seqAcceptProb Λs ρ`. -/
theorem seqAcceptProb_ge_one_sub_four_sum {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    1 - 4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum ≤ seqAcceptProb Λs ρ := by
  have h := quantumUnionBound_le hρ Λs.reverse fun Λ hΛ => hΛs Λ (List.mem_reverse.mp hΛ)
  have hsum : (Λs.reverse.map fun Λ => ((1 - Λ) * ρ).trace.re).sum =
      (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
    rw [List.map_reverse, List.sum_reverse]
  rw [hsum] at h
  change 1 - seqAcceptProb Λs ρ ≤ _ at h
  linarith

private theorem sum_re_trace_one_sub_le_mul {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) {ε : ℝ} (hε : ∀ Λ ∈ Λs, 1 - ε ≤ (Λ * ρ).trace.re) :
    (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum ≤ (Λs.length : ℝ) * ε := by
  have hle : ∀ x ∈ Λs.map fun Λ => ((1 - Λ) * ρ).trace.re, x ≤ ε := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨Λ, hΛ, rfl⟩
    rw [sub_mul, Matrix.one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
    linarith [hε Λ hΛ]
  simpa only [List.length_map, nsmul_eq_mul] using List.sum_le_length_nsmul _ ε hle

/-- Uniform-`ε` Quantum Union Bound on `seqAcceptProb`: if `1 - ε ≤ Re Tr(Λ ρ)` for all `Λ ∈ Λs`,
then `1 - 4 * Λs.length * ε ≤ seqAcceptProb Λs ρ`. -/
theorem seqAcceptProb_ge_one_sub_four_mul {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    {ε : ℝ} (hε : ∀ Λ ∈ Λs, 1 - ε ≤ (Λ * ρ).trace.re) :
    1 - 4 * (Λs.length : ℝ) * ε ≤ seqAcceptProb Λs ρ := by
  have hsum := sum_re_trace_one_sub_le_mul hρ Λs hε
  linarith [seqAcceptProb_ge_one_sub_four_sum hρ Λs hΛs]

/-- Aaronson (2018) Lemma 12 (`p. 13`) `1 - 2 M √ε` acceptance lower bound: for any list
`Λs` of POVM effects with `1 - ε ≤ Re Tr(Λ ρ)`,
`1 - 2 * Λs.length * √ε ≤ seqAcceptProb Λs ρ`. -/
theorem seqAcceptProb_ge_one_sub_two_mul_sqrt {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    {ε : ℝ} (hε : ∀ Λ ∈ Λs, 1 - ε ≤ (Λ * ρ).trace.re) :
    1 - 2 * (Λs.length : ℝ) * Real.sqrt ε ≤ seqAcceptProb Λs ρ := by
  cases Λs with
  | nil => simp [hρ.trace_eq_one]
  | cons Λ rest =>
    have hM : (1 : ℝ) ≤ ((Λ :: rest).length : ℝ) := by simp
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have hε_Λ := hε Λ (List.mem_cons_self ..)
    have htr_le : (Λ * ρ).trace.re ≤ 1 := by
      simpa only [hρ.trace_eq_one, Complex.one_re] using
        re_trace_effect_mul_le_trace hρ.posSemidef hΛ.2
    have hε_nn : 0 ≤ ε := by linarith
    rcases le_total ε (1 / 4) with hsmall | hlarge
    · have hmul : 2 * ε ≤ Real.sqrt ε := by
        rw [Real.le_sqrt (by positivity) hε_nn]
        nlinarith
      have h4 := seqAcceptProb_ge_one_sub_four_mul hρ (Λ :: rest) hΛs hε
      have hle : 4 * ((Λ :: rest).length : ℝ) * ε ≤
          2 * ((Λ :: rest).length : ℝ) * Real.sqrt ε := by
        nlinarith
      linarith
    · have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ε := by
        rw [Real.le_sqrt (by norm_num) hε_nn]
        linarith
      have hneg : 1 - 2 * ((Λ :: rest).length : ℝ) * Real.sqrt ε ≤ 0 := by nlinarith
      exact hneg.trans (seqAcceptProb_nonneg hρ.posSemidef (Λ :: rest))

open scoped Classical in
omit [DecidableEq ι] in
private theorem norm_sq_matrixPurification_mul_of_sq_eq {A R ρ : Matrix ι ι ℂ}
    (hR_herm : Rᴴ = R) (hRR : R * R = ρ) :
    ‖matrixPurification (A * R)‖ ^ 2 = (A * ρ * Aᴴ).trace.re := by
  rw [norm_sq_matrixPurification, conjTranspose_mul, hR_herm, Matrix.mul_assoc]
  have htr : (R * (Aᴴ * (A * R))).trace = (A * ρ * Aᴴ).trace := by
    calc (R * (Aᴴ * (A * R))).trace = (Aᴴ * (A * R) * R).trace := trace_mul_comm _ _
      _ = (Aᴴ * (A * ρ)).trace := by simp only [Matrix.mul_assoc, hRR]
      _ = (A * ρ * Aᴴ).trace := trace_mul_comm _ _
  rw [htr]

private theorem norm_sq_matrixPurification_sub_seqKraus_le {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    let M := seqKraus Λs
    ‖matrixPurification (CFC.sqrt ρ) - matrixPurification (M * CFC.sqrt ρ)‖ ^ 2 ≤
      2 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  intro M
  let hH := hρ.posSemidef.isHermitian
  let v : ι → EuclideanSpace ℂ ι := fun i => hH.eigenvectorBasis i
  have hR_herm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hRR : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hexpand : ‖matrixPurification (CFC.sqrt ρ) - matrixPurification (M * CFC.sqrt ρ)‖ ^ 2 =
      ∑ i : ι, hH.eigenvalues i * ‖v i - WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2 := by
    rw [show matrixPurification (CFC.sqrt ρ) - matrixPurification (M * CFC.sqrt ρ) =
          matrixPurification ((1 - M) * CFC.sqrt ρ) from by
        ext p
        simp [matrixPurification, sub_mul],
      norm_sq_matrixPurification_mul_of_sq_eq hR_herm hRR,
      re_trace_mul_density_mul_conjTranspose (A := 1 - M) hρ]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 3
    ext k
    simp [v, sub_mulVec, one_mulVec]
  have hacc : 1 - seqAcceptProb Λs ρ =
      ∑ i : ι, hH.eigenvalues i * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2) :=
    one_sub_re_trace_mul_density_mul_conjTranspose hρ M
  have hterm (i : ι) := mul_le_mul_of_nonneg_left
    (show ‖v i - WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2 +
        (1 / 2 : ℝ) * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2) ≤
      2 * (Λs.reverse.map fun Λ =>
        (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re).sum from
      norm_sub_prod_sqrt_mulVec_sq_add_half_le Λs.reverse
        (fun Λ hΛ => hΛs Λ (List.mem_reverse.mp hΛ)) (v i))
    (hρ.posSemidef.eigenvalues_nonneg i)
  have hpure_sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  simp only [mul_add] at hpure_sum
  have hhalf : ∑ i : ι, hH.eigenvalues i *
      ((1 / 2 : ℝ) * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2)) =
      (1 / 2 : ℝ) * (1 - seqAcceptProb Λs ρ) := by
    rw [hacc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have htwo : ∑ i : ι, hH.eigenvalues i * (2 * (Λs.reverse.map fun Λ =>
      (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re).sum) =
      2 * (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum := by
    rw [← List.sum_reverse, ← List.map_reverse, sum_re_trace_one_sub_sqrt_eq hρ Λs.reverse,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_add_distrib, ← hexpand, hhalf, htwo] at hpure_sum
  linarith [sum_re_trace_one_sub_sqrt_le hρ Λs hΛs, seqAcceptProb_le_one hρ Λs hΛs]

/-- Pure-state trace distance is bounded above by the Euclidean norm difference `‖Φ - Ψ‖`. -/
private theorem traceDistance_pureState_le_norm_sub {Φ Ψ : EuclideanSpace ℂ ι}
    (hΦ : ‖Φ‖ = 1) (hΨ : ‖Ψ‖ = 1) :
    traceDistance (pureState Φ) (pureState Ψ) ≤ ‖Φ - Ψ‖ := by
  have hnorm_sq : ‖Φ - Ψ‖ ^ 2 = 2 - 2 * (inner ℂ Φ Ψ).re := by
    have h := norm_sub_sq (𝕜 := ℂ) Φ Ψ
    rw [RCLike.re_to_complex, hΦ, hΨ] at h
    linarith
  have hinner_sq : (1 + 1) ^ 2 - 4 * ‖inner ℂ Φ Ψ‖ ^ 2 ≤ 4 * ‖Φ - Ψ‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - ‖inner ℂ Φ Ψ‖), Complex.re_le_norm (inner ℂ Φ Ψ)]
  unfold traceDistance
  rw [traceNorm_pureState_sub_pureState, hΦ, hΨ, one_pow]
  exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hinner_sq) (by norm_num)).trans_eq
    (by rw [sqrt_four_mul, Real.sqrt_sq (norm_nonneg _)]; ring)

/-- **Quadratically Sharp Sequential Gentle Measurement Bound** ([Aaronson2018], Lemma 12, p. 13):
for any density matrix `ρ`, any list `Λs` of POVM effects `0 ≤ Λ ≤ 1`, and
`S = ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ)`, whenever `0 < seqAcceptProb Λs ρ`, the conditioned state
satisfies `traceDistance ρ (postMeasureSeq Λs ρ) ≤ (√2 + 2) * √S` (hence `≤ 4 * √S`). -/
theorem traceDistance_postMeasureSeq_le_of_initial {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (hpos : 0 < seqAcceptProb Λs ρ) :
    traceDistance ρ (postMeasureSeq Λs ρ) ≤
      (Real.sqrt 2 + 2) * Real.sqrt (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  let M := seqKraus Λs
  let R := CFC.sqrt ρ
  let Φ := matrixPurification R
  let Ψ := matrixPurification (M * R)
  let p := seqAcceptProb Λs ρ
  let S := (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum
  have hR_herm : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hptΨ : partialTraceRight (pureState Ψ) = M * ρ * Mᴴ := by
    rw [partialTraceRight_pureState_matrixPurification, conjTranspose_mul, hR_herm,
      Matrix.mul_assoc, ← Matrix.mul_assoc R R Mᴴ, hRR, ← Matrix.mul_assoc]
  have hnormΨ : ‖Ψ‖ ^ 2 = p := by
    simpa [Ψ, R, p, seqAcceptProb] using norm_sq_matrixPurification_mul_of_sq_eq hR_herm hRR
  have hΨ_pos : 0 < ‖Ψ‖ := by nlinarith [norm_nonneg Ψ]
  let Ψ' : EuclideanSpace ℂ (ι × ι) := ‖Ψ‖⁻¹ • Ψ
  have hptΨ' : partialTraceRight (pureState Ψ') = postMeasureSeq Λs ρ := by
    rw [postMeasureSeq_eq_normalizeDensity hρ Λs (fun Λ hΛ => (hΛs Λ hΛ).1), ← hptΨ,
      normalizeDensity_partialTraceRight_pureState]
  have hnormΨ'1 : ‖Ψ'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hΨ_pos.le),
      inv_mul_cancel₀ hΨ_pos.ne']
  have hdist1 : ‖Φ - Ψ‖ ≤ Real.sqrt 2 * Real.sqrt S := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le (norm_sq_matrixPurification_sub_seqKraus_le hρ Λs hΛs)
  have hdist2 : ‖Ψ - Ψ'‖ ≤ 2 * Real.sqrt S := by
    have hΨ_le1 : ‖Ψ‖ ≤ 1 := by nlinarith [norm_nonneg Ψ, seqAcceptProb_le_one hρ Λs hΛs]
    have hnorm_diff : ‖Ψ - Ψ'‖ = 1 - ‖Ψ‖ := by
      have hΨ_eq : Ψ = ‖Ψ‖ • Ψ' := by
        dsimp only [Ψ']
        rw [smul_smul, mul_inv_cancel₀ hΨ_pos.ne', one_smul]
      calc ‖Ψ - Ψ'‖ = ‖(‖Ψ‖ - 1) • Ψ'‖ := by rw [sub_smul, one_smul, ← hΨ_eq]
        _ = 1 - ‖Ψ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hΨ_le1),
            hnormΨ'1, mul_one, neg_sub]
    have hsq_le : (1 - ‖Ψ‖) ^ 2 ≤ 4 * S := by
      have hqub : 1 - p ≤ 4 * S := by linarith [seqAcceptProb_ge_one_sub_four_sum hρ Λs hΛs]
      nlinarith [norm_nonneg Ψ]
    rw [hnorm_diff, show 2 * Real.sqrt S = Real.sqrt (4 * S) from (sqrt_four_mul S).symm]
    exact Real.le_sqrt_of_sq_le hsq_le
  have hpt_step := traceDistance_partialTraceRight_le (pureState Φ) (pureState Ψ')
  rw [partialTraceRight_pureState_sqrtPurification hρ.posSemidef, hptΨ'] at hpt_step
  exact hpt_step.trans <|
    (traceDistance_pureState_le_norm_sub (norm_sqrtPurification hρ) hnormΨ'1).trans
      (by linarith [norm_sub_le_norm_sub_add_norm_sub Φ Ψ Ψ'])

/-- Gentle-threshold version of Aaronson (2018) Lemma 12 (`p. 13`): whenever
`4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ) < 1`, sequential post-selection succeeds with strictly positive
probability `1 - 4 S ≤ seqAcceptProb Λs ρ`, yields a valid density matrix `postMeasureSeq Λs ρ`,
and satisfies `traceDistance ρ (postMeasureSeq Λs ρ) ≤ 4 √S`. -/
theorem traceDistance_postMeasureSeq_le_of_gentleThreshold {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (hgentle : 4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum < 1) :
    0 < seqAcceptProb Λs ρ ∧
      IsDensityMatrix (postMeasureSeq Λs ρ) ∧
      1 - 4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum ≤ seqAcceptProb Λs ρ ∧
      traceDistance ρ (postMeasureSeq Λs ρ) ≤
        4 * Real.sqrt (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  have hprob := seqAcceptProb_ge_one_sub_four_sum hρ Λs hΛs
  have hpos : 0 < seqAcceptProb Λs ρ := by linarith
  have hdm := isDensityMatrix_postMeasureSeq hρ Λs (fun Λ hΛ => (hΛs Λ hΛ).1) hpos
  have htd := traceDistance_postMeasureSeq_le_of_initial hρ Λs hΛs hpos
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have htd4 : traceDistance ρ (postMeasureSeq Λs ρ) ≤
      4 * Real.sqrt (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum :=
    htd.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  exact ⟨hpos, hdm, hprob, htd4⟩

/-- Uniform-`ε` gentle-threshold form of Aaronson (2018) Lemma 12 (`p. 13`): if every `Λ ∈ Λs`
accepts `ρ` with probability at least `1 - ε` and `4 * Λs.length * ε < 1`, then sequential
post-selection succeeds with probability at least `1 - 4 * Λs.length * ε` and disturbs `ρ` in
trace distance by at most `4 * √(Λs.length * ε)`. -/
theorem traceDistance_postMeasureSeq_le_of_uniform_gentle {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    {ε : ℝ} (hε : ∀ Λ ∈ Λs, 1 - ε ≤ (Λ * ρ).trace.re)
    (hgentle : 4 * (Λs.length : ℝ) * ε < 1) :
    0 < seqAcceptProb Λs ρ ∧
      IsDensityMatrix (postMeasureSeq Λs ρ) ∧
      1 - 4 * (Λs.length : ℝ) * ε ≤ seqAcceptProb Λs ρ ∧
      traceDistance ρ (postMeasureSeq Λs ρ) ≤ 4 * Real.sqrt ((Λs.length : ℝ) * ε) := by
  have hsum := sum_re_trace_one_sub_le_mul hρ Λs hε
  obtain ⟨hpos, hdm, hprob, htd⟩ := traceDistance_postMeasureSeq_le_of_gentleThreshold hρ Λs hΛs
    (by linarith)
  exact ⟨hpos, hdm, by linarith, htd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum)
    (by norm_num))⟩

/-! ### Post-selection maximally-mixed lower bound and iteration cap (Aaronson 2018 §5) -/

/-- **Maximally-mixed post-selection lower bound** ([Aaronson2018], §5, p. 18): for any density
matrix `ρ` on `ℂ^ι` and any sequence `Λs` of measurements, running `Λs` sequentially on
`(|ι|⁻¹) • 1` accepts with probability at least `|ι|⁻¹ * seqAcceptProb Λs ρ`. -/
theorem seqAcceptProb_invCard_smul_one_ge {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) :
    (Fintype.card ι : ℝ)⁻¹ * seqAcceptProb Λs ρ ≤
      seqAcceptProb Λs ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) := by
  have h1ρ : ((1 : Matrix ι ι ℂ) - ρ).PosSemidef := isDensityMatrix_posSemidef_one_sub hρ
  have hnonneg : 0 ≤ seqAcceptProb Λs (1 - ρ) := seqAcceptProb_nonneg h1ρ Λs
  have hadd : seqAcceptProb Λs (1 : Matrix ι ι ℂ) =
      seqAcceptProb Λs ρ + seqAcceptProb Λs (1 - ρ) := by
    simp only [seqAcceptProb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub,
      Complex.sub_re]
    ring
  have hle1 : seqAcceptProb Λs ρ ≤ seqAcceptProb Λs (1 : Matrix ι ι ℂ) := by linarith
  have hsmul : seqAcceptProb Λs ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
      (Fintype.card ι : ℝ)⁻¹ * seqAcceptProb Λs (1 : Matrix ι ι ℂ) := by
    simp only [seqAcceptProb, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hsmul]
  exact mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Post-selection iteration cap** ([Aaronson2018], §5, pp. 17–18): if a sequence `Λs` of length
`T` reduces the maximally-mixed acceptance probability by at least `(1 - η)` per step (`0 < η ≤ 1`),
so `seqAcceptProb Λs (|ι|⁻¹ • 1) ≤ (1 - η) ^ T`, while on a target state `ρ` each `Λ ∈ Λs` fails
with probability at most `γ` satisfying `4 * T * γ ≤ 1 / 2`, then
`T ≤ Real.log (2 * Fintype.card ι) / η`. -/
theorem postSelectSeq_rounds_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    {η γ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hupper : seqAcceptProb Λs ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) ≤
      (1 - η) ^ Λs.length)
    (hγ : ∀ Λ ∈ Λs, 1 - γ ≤ (Λ * ρ).trace.re)
    (hbound : 4 * (Λs.length : ℝ) * γ ≤ 1 / 2) :
    (Λs.length : ℝ) ≤ Real.log (2 * (Fintype.card ι : ℝ)) / η := by
  have : Nonempty ι := nonempty_of_isDensityMatrix hρ
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hreal : (1 / 2 : ℝ) ≤ seqAcceptProb Λs ρ := by
    linarith [seqAcceptProb_ge_one_sub_four_mul hρ Λs hΛs hγ]
  have hlow : (2 * (Fintype.card ι : ℝ))⁻¹ ≤
      seqAcceptProb Λs ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) := by
    have hinv := seqAcceptProb_invCard_smul_one_ge hρ Λs
    calc (2 * (Fintype.card ι : ℝ))⁻¹ = (Fintype.card ι : ℝ)⁻¹ * (1 / 2 : ℝ) := by ring
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * seqAcceptProb Λs ρ :=
        mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hd.le)
      _ ≤ _ := hinv
  have hexp_step : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hexp_pow : (1 - η) ^ Λs.length ≤ Real.exp (-(η * Λs.length)) := by
    calc (1 - η) ^ Λs.length ≤ (Real.exp (-η)) ^ Λs.length :=
          pow_le_pow_left₀ (by linarith) hexp_step Λs.length
      _ = Real.exp (-(η * Λs.length)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hcomb : (2 * (Fintype.card ι : ℝ))⁻¹ ≤ Real.exp (-(η * Λs.length)) :=
    hlow.trans (hupper.trans hexp_pow)
  have hlog := Real.log_le_log (inv_pos.mpr (by positivity)) hcomb
  rw [Real.log_inv, Real.log_exp] at hlog
  exact (le_div_iff₀ hη).mpr (by linarith)

end

end Cslib.Quantum
