/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GramLeverage
import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric-Operator Recovery, Flat Directions, and Rank-One Determinant Potential

Abstract linear-algebraic and matrix-potential steps toward the noise-adjustment procedure of
[AnthropicLattices2026P04], Section 4 (Lemma 4.9, p. 20) and Section 5.2 (Algorithm 5.5 and
Proposition 5.6, pp. 20–23), formulated over finite real symmetric and positive-definite matrices
(the probabilistic Lemma 4.9 expansion and full adaptive LWE reduction live in downstream layers
tracked in #16720):

1. **First-order PSD expansion and finite-difference operator recovery (steps toward §4 Lemma 4.9,
   Algorithm 5.5 Step 3, and Proposition 5.6 Step 1):** for any function `B` on finite real square
   matrices satisfying `|B Δ - B 0 - tr(Θ Δ)| ≤ C (tr Δ)²` on positive semidefinite `Δ`
   (`Matrix.HasFirstOrderExpansion`), the symmetric operator `Θ` is unique
   (`Matrix.HasFirstOrderExpansion.unique`). Given `2ε`-accurate estimates of `B 0` and
   `B (δ z zᵀ)` on standard basis vectors `u_i` and sums `u_i + u_j` (`i < j`), the polarization
   estimator `Matrix.symmEstimator` recovers `Θ` to entrywise error `6 C δ + 6 ε / δ` and
   Euclidean operator-norm error `|ι| * (6 C δ + 6 ε / δ)`
   (`Matrix.HasFirstOrderExpansion.opNorm_symmEstimator_sub_le`).
2. **Spectral definiteness, flat-direction existence, and noise-step drift (steps toward
   Algorithm 5.5 Step 4 and Proposition 5.6(a)–(b) Step 1):** operator-norm perturbation transfers
   `±τ`-definiteness of `Θ̂` to `±(τ - η)`-definiteness of `Θ`
   (`Matrix.IsSymm.smul_one_le_of_opNorm_sub_le`,
   `Matrix.IsSymm.le_neg_smul_one_of_opNorm_sub_le`). Whenever a symmetric matrix `A` is neither
   `τ • 1 ≤ A` nor `A ≤ -(τ • 1)`, there exists a nonzero vector `z` with `|zᵀ A z| ≤ τ ‖z‖²`
   (`Matrix.IsSymm.exists_flat_direction_of_not_definite`), and a scaled rank-one step `c z zᵀ`
   with `c ‖z‖² ≤ ω` changes `B` by at most `(α + η) ω + C ω²`
   (`Matrix.HasFirstOrderExpansion.abs_noiseStep_sub_le`).
3. **Rank-one Gram determinant potential (steps toward Proposition 5.6 Step 3):** conjugated
   rank-one updates `N + Φ (c z zᵀ) Φᵀ` satisfy the determinant formula
   `Matrix.det_add_rankOne_conj`, `log det` is Loewner-monotone (`Matrix.PosDef.log_det_le_of_le`
   in `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus`), each flat-direction update
   with `Φᵀ N⁻¹ Φ ⪰ α I` and `c ‖z‖² ≥ ω / 2` increases `log det` by at least `log (1 + α ω / 2)`
   (and at least `0.4 ω` for `α = 0.99`, `ω ≤ 1 / 10`, `Matrix.PosDef.log_det_rankOne_gain_linear`),
   and telescoping bounds the number of noise additions inside any bounded potential interval
   (`Cslib.NoiseAdjustment.noiseAdditions_count_le`).

## Main definitions

* `Matrix.HasFirstOrderExpansion`: interface capturing a symmetric first-order trace expansion on
  PSD perturbations.
* `Matrix.unitSum`: basis vectors `u_i` and pair sums `u_i + u_j` for polarization queries.
* `Matrix.symmEstimator`: symmetric matrix reconstructed from quadratic evaluations on `unitSum`.

## Main results

* `Matrix.HasFirstOrderExpansion.nonneg_const`, `Matrix.HasFirstOrderExpansion.rankOne`,
  `Matrix.HasFirstOrderExpansion.unique`: nonnegativity of the error constant, rank-one
  specialization, and uniqueness of the symmetric first-order operator `Θ`.
* `Matrix.unitSum_comm`, `Matrix.dotProduct_unitSum_self_le`, `Matrix.quad_unitSum`,
  `Matrix.isSymm_symmEstimator`, `Matrix.quad_symmEstimator_unitSum`,
  `Matrix.abs_entry_le_of_quad_unitSum`, `Matrix.abs_quad_le_of_abs_entry`,
  `Matrix.HasFirstOrderExpansion.opNorm_symmEstimator_sub_le`: coordinate-pair polarization
  identity, entrywise-to-quadratic bounds, and finite-difference operator-norm recovery step.
* `Matrix.IsSymm.smul_one_le_of_opNorm_sub_le`,
  `Matrix.IsSymm.le_neg_smul_one_of_opNorm_sub_le`,
  `Matrix.IsSymm.exists_flat_direction_of_not_definite`,
  `Matrix.HasFirstOrderExpansion.abs_noiseStep_sub_le`: spectral stability, flat-direction
  existence, and noise-step drift bound.
* `Matrix.det_add_rankOne_conj`, `Matrix.PosDef.log_det_add_posSemidef_ge`,
  `Matrix.PosDef.log_det_rankOne_gain`, `Matrix.PosDef.log_det_rankOne_gain_linear`,
  `Cslib.NoiseAdjustment.noiseAdditions_count_le`: rank-one determinant potential gain and
  telescoping round bound.

## References

* [Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction
  to decision LWE in dimension kn with exponential modulus*][AnthropicLattices2026P04], Section 4
  (Lemma 4.9, p. 20) and Section 5.2 (Algorithm 5.5 and Proposition 5.6, pp. 20–23).
-/

public section

open scoped MatrixOrder

namespace Matrix

/-! ### 1. First-Order PSD Expansion and Symmetric-Operator Recovery -/

section FirstOrderRecovery

/-- Abstract interface capturing the first-order PSD trace expansion of
[AnthropicLattices2026P04], Lemma 4.9 (p. 20): a function `B` on finite real square matrices admits
a symmetric operator `Θ` and quadratic error constant `C` on positive semidefinite perturbations `Δ`
when `|B Δ - B 0 - tr(Θ Δ)| ≤ C (tr Δ)²`. -/
@[expose] def HasFirstOrderExpansion {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ → ℝ)
    (Θ : Matrix ι ι ℝ) (C : ℝ) : Prop :=
  Θ.IsSymm ∧ ∀ Δ : Matrix ι ι ℝ, Δ.PosSemidef →
    |B Δ - B 0 - (Θ * Δ).trace| ≤ C * Δ.trace ^ 2

private theorem single_dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
  simp [dotProduct, mulVec, Pi.single_apply]

/-- On any nonempty finite index type, the quadratic error constant `C` of a first-order PSD
expansion is nonnegative. -/
theorem HasFirstOrderExpansion.nonneg_const {ι : Type*} [Fintype ι] [Nonempty ι]
    {B : Matrix ι ι ℝ → ℝ} {Θ : Matrix ι ι ℝ} {C : ℝ} (h : HasFirstOrderExpansion B Θ C) :
    0 ≤ C := by
  have h1 := (abs_nonneg _).trans (h.2 (vecMulVec (fun _ => 1) (fun _ => 1))
    (by simpa only [star_trivial] using posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ))))
  rw [Matrix.trace_vecMulVec, show ((fun _ : ι => (1 : ℝ)) ⬝ᵥ fun _ => 1) = Fintype.card ι by
    simp [dotProduct]] at h1
  exact nonneg_of_mul_nonneg_left h1 (by positivity)

/-- Specialization of a first-order PSD expansion to scaled rank-one perturbations `c • z zᵀ`. -/
theorem HasFirstOrderExpansion.rankOne {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ → ℝ}
    {Θ : Matrix ι ι ℝ} {C : ℝ} (h : HasFirstOrderExpansion B Θ C)
    {c : ℝ} (hc : 0 ≤ c) (z : ι → ℝ) :
    |B (c • vecMulVec z z) - B 0 - c * (z ⬝ᵥ (Θ *ᵥ z))| ≤ C * (c * (z ⬝ᵥ z)) ^ 2 := by
  have h1 := h.2 (c • vecMulVec z z)
    (by simpa only [star_trivial] using (posSemidef_vecMulVec_self_star z).smul hc)
  rwa [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    Matrix.trace_mul_vecMulVec_self, Matrix.trace_vecMulVec] at h1

private theorem isSymm_eq_of_quad_eq {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hquad : ∀ z : ι → ℝ, z ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (B *ᵥ z)) : A = B := by
  classical
  ext i j
  have hdiag (k : ι) : A k k = B k k := by
    simpa only [single_dotProduct_mulVec_single] using hquad (Pi.single k 1)
  have hsum := hquad (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct_mulVec_single,
    hA.apply i j, hB.apply i j] at hsum
  linarith [hdiag i, hdiag j]

/-- Step toward [AnthropicLattices2026P04], Section 5.2 (p. 20): uniqueness of the symmetric
first-order operator `Θ` assuming `HasFirstOrderExpansion`. -/
theorem HasFirstOrderExpansion.unique {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ → ℝ}
    {Θ Θ' : Matrix ι ι ℝ} {C₁ C₂ : ℝ}
    (h₁ : HasFirstOrderExpansion B Θ C₁) (h₂ : HasFirstOrderExpansion B Θ' C₂) :
    Θ = Θ' := by
  refine isSymm_eq_of_quad_eq h₁.1 h₂.1 fun z => ?_
  have hle {A₁ A₂ : Matrix ι ι ℝ} {K₁ K₂ : ℝ}
      (hA₁ : HasFirstOrderExpansion B A₁ K₁) (hA₂ : HasFirstOrderExpansion B A₂ K₂) :
      z ⬝ᵥ (A₁ *ᵥ z) ≤ z ⬝ᵥ (A₂ *ᵥ z) := by
    let err : ℝ := (|K₁| + |K₂|) * (z ⬝ᵥ z) ^ 2 + 1
    have herr : 0 < err := by positivity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set c : ℝ := ε / err
    have hc : 0 < c := div_pos hε herr
    have hstep : c * (z ⬝ᵥ (A₁ *ᵥ z) - z ⬝ᵥ (A₂ *ᵥ z)) ≤ c * (c * err) := by
      nlinarith [(abs_le.mp (hA₁.rankOne hc.le z)).1, (abs_le.mp (hA₂.rankOne hc.le z)).2,
        mul_le_mul_of_nonneg_right (le_abs_self K₁) (sq_nonneg (c * (z ⬝ᵥ z))),
        mul_le_mul_of_nonneg_right (le_abs_self K₂) (sq_nonneg (c * (z ⬝ᵥ z))), sq_nonneg c]
    linarith [le_of_mul_le_mul_left hstep hc, div_mul_cancel₀ ε herr.ne']
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

/-- Standard basis vector `u_i` when `i = j`, and pair sum `u_i + u_j` when `i ≠ j`. -/
@[expose] def unitSum {ι : Type*} [DecidableEq ι] (i j : ι) : ι → ℝ :=
  if i = j then Pi.single i 1 else Pi.single i 1 + Pi.single j 1

/-- `unitSum` is symmetric in its two coordinate indices. -/
theorem unitSum_comm {ι : Type*} [DecidableEq ι] (i j : ι) :
    unitSum i j = unitSum j i := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · simp only [unitSum, h, h.symm, ↓reduceIte, add_comm]

/-- Reconstruct a symmetric matrix from quadratic evaluations `ψ i j ≈ (unitSum i j)ᵀ Θ
(unitSum i j)` (abstracting [AnthropicLattices2026P04], Algorithm 5.5 Step 3, p. 22). -/
@[expose] noncomputable def symmEstimator {ι : Type*} [LinearOrder ι] (ψ : ι → ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    if i = j then ψ i i else (ψ (min i j) (max i j) - ψ i i - ψ j j) / 2

/-- `symmEstimator ψ` is always symmetric. -/
theorem isSymm_symmEstimator {ι : Type*} [LinearOrder ι] (ψ : ι → ι → ℝ) :
    (symmEstimator ψ).IsSymm := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · rfl
  · simp only [transpose_apply, symmEstimator, of_apply, h, h.symm, ↓reduceIte, min_comm, max_comm]
    ring

/-- Every coordinate unit vector or coordinate-pair sum has squared Euclidean norm at most `2`. -/
theorem dotProduct_unitSum_self_le {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    unitSum i j ⬝ᵥ unitSum i j ≤ 2 := by
  unfold unitSum
  split_ifs with h
  · simp
  · simp only [add_dotProduct, dotProduct_add, single_dotProduct, Pi.single_apply, h, Ne.symm h,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    norm_num

/-- Polarization formula for a symmetric matrix evaluated on `unitSum i j`: equals `E i i` when
`i = j` and `E i i + 2 * E i j + E j j` when `i ≠ j`. -/
theorem quad_unitSum {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℝ}
    (hE : E.IsSymm) (i j : ι) :
    unitSum i j ⬝ᵥ (E *ᵥ unitSum i j) =
      if i = j then E i i else E i i + 2 * E i j + E j j := by
  unfold unitSum
  split_ifs with h
  · exact single_dotProduct_mulVec_single E i i
  · simp only [mulVec_add, dotProduct_add, add_dotProduct,
      single_dotProduct_mulVec_single, hE.apply i j]
    ring

/-- The quadratic form of `symmEstimator ψ` on `unitSum i j` (`i ≤ j`) equals `ψ i j` exactly. -/
theorem quad_symmEstimator_unitSum {ι : Type*} [Fintype ι] [LinearOrder ι] (ψ : ι → ι → ℝ)
    {i j : ι} (hij : i ≤ j) :
    unitSum i j ⬝ᵥ (symmEstimator ψ *ᵥ unitSum i j) = ψ i j := by
  rw [quad_unitSum (isSymm_symmEstimator ψ)]
  rcases eq_or_ne i j with rfl | h
  · simp [symmEstimator]
  · simp only [h, ↓reduceIte, symmEstimator, of_apply, min_eq_left hij, max_eq_right hij]
    ring

/-- Entrywise bound on a symmetric matrix from its quadratic evaluations on all coordinate pairs
`unitSum i j` (no linear order on `ι` required). -/
theorem abs_entry_le_of_quad_unitSum {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℝ}
    (hE : E.IsSymm) {b : ℝ}
    (h : ∀ i j : ι, |unitSum i j ⬝ᵥ (E *ᵥ unitSum i j)| ≤ b) (i j : ι) :
    |E i j| ≤ 3 / 2 * b := by
  have hdiag (k : ι) : |E k k| ≤ b := by
    simpa [quad_unitSum hE] using h k k
  rcases eq_or_ne i j with rfl | hij
  · linarith [hdiag i, abs_nonneg (E i i)]
  · have hsum := h i j
    simp only [quad_unitSum hE, hij, ↓reduceIte, abs_le] at hsum
    have hi := abs_le.mp (hdiag i)
    have hj := abs_le.mp (hdiag j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Entrywise bound on a symmetric matrix from its upper-triangular quadratic evaluations on
`unitSum i j` (`i ≤ j`). -/
private theorem abs_entry_le_of_quad_unitSum_of_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    {E : Matrix ι ι ℝ} (hE : E.IsSymm) {b : ℝ}
    (h : ∀ i j : ι, i ≤ j → |unitSum i j ⬝ᵥ (E *ᵥ unitSum i j)| ≤ b) (i j : ι) :
    |E i j| ≤ 3 / 2 * b :=
  abs_entry_le_of_quad_unitSum hE (fun a c =>
    (le_total a c).elim (h a c) fun hca => unitSum_comm a c ▸ h c a hca) i j

/-- Abstract finite-difference operator-recovery step toward [AnthropicLattices2026P04],
Proposition 5.6 Step 1 (pp. 22–23; conditional on `HasFirstOrderExpansion`, leaving #16720 open):
from `2ε`-accurate estimates of `B 0` and `B (δ • unitSum i j (unitSum i j)ᵀ)` for `i ≤ j`,
`symmEstimator` recovers `Θ` to Euclidean operator-norm error at most
`|ι| * (6 * C * δ + 6 * ε / δ)`. -/
theorem HasFirstOrderExpansion.opNorm_symmEstimator_sub_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    {B : Matrix ι ι ℝ → ℝ} {Θ : Matrix ι ι ℝ} {C δ ε b₀ : ℝ}
    (hB : HasFirstOrderExpansion B Θ C) (hδ : 0 < δ)
    (hb₀ : |b₀ - B 0| ≤ 2 * ε) {b : ι → ι → ℝ}
    (hb : ∀ i j : ι, i ≤ j →
      |b i j - B (δ • vecMulVec (unitSum i j) (unitSum i j))| ≤ 2 * ε) :
    let Θhat := symmEstimator fun i j => (b i j - b₀) / δ
    (∀ i j : ι, |(Θhat - Θ) i j| ≤ 6 * C * δ + 6 * ε / δ) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Θhat - Θ)‖ ≤
        (Fintype.card ι : ℝ) * (6 * C * δ + 6 * ε / δ) := by
  intro Θhat
  have hquad (i j : ι) (hij : i ≤ j) :
      |unitSum i j ⬝ᵥ ((Θhat - Θ) *ᵥ unitSum i j)| ≤ 4 * C * δ + 4 * ε / δ := by
    have hC : 0 ≤ C := @HasFirstOrderExpansion.nonneg_const _ _ ⟨i⟩ _ _ _ hB
    rw [sub_mulVec, dotProduct_sub, quad_symmEstimator_unitSum _ hij, div_sub' hδ.ne',
      abs_div, abs_of_pos hδ]
    have hCsq : C * (δ * (unitSum i j ⬝ᵥ unitSum i j)) ^ 2 ≤ C * (δ * 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
        (mul_le_mul_of_nonneg_left (dotProduct_unitSum_self_le i j) hδ.le) 2) hC
    have hnum : |b i j - b₀ - δ * (unitSum i j ⬝ᵥ (Θ *ᵥ unitSum i j))| ≤ C * (δ * 2) ^ 2 + 4 * ε :=
      abs_le.mpr
        ⟨by linarith [(abs_le.mp (hb i j hij)).1, (abs_le.mp hb₀).2,
            (abs_le.mp (hB.rankOne hδ.le (unitSum i j))).1],
         by linarith [(abs_le.mp (hb i j hij)).2, (abs_le.mp hb₀).1,
            (abs_le.mp (hB.rankOne hδ.le (unitSum i j))).2]⟩
    exact (div_le_div_of_nonneg_right hnum hδ.le).trans_eq (by
      field_simp
      ring)
  have hentry (i j : ι) : |(Θhat - Θ) i j| ≤ 6 * C * δ + 6 * ε / δ :=
    (abs_entry_le_of_quad_unitSum_of_le ((isSymm_symmEstimator _).sub hB.1) hquad i j).trans_eq
      (by ring)
  exact ⟨hentry, opNorm_toEuclideanCLM_le_of_abs_entry hentry⟩

end FirstOrderRecovery

/-! ### 2. Spectral Definiteness, Flat-Direction Existence, and Noise-Step Drift -/

section SpectralAndFlat

/-- Entrywise bound to quadratic-form bound: if `|E i j| ≤ b` for all `i, j`, then
`|z ⬝ᵥ (E *ᵥ z)| ≤ |ι| * b * (z ⬝ᵥ z)`. -/
theorem abs_quad_le_of_abs_entry {ι : Type*} [Fintype ι]
    {E : Matrix ι ι ℝ} {b : ℝ} (h : ∀ i j : ι, |E i j| ≤ b) (z : ι → ℝ) :
    |z ⬝ᵥ (E *ᵥ z)| ≤ (Fintype.card ι : ℝ) * b * (z ⬝ᵥ z) :=
  open scoped Classical in
  (abs_quad_le_opNorm_mul_dotProduct E z).trans
    (mul_le_mul_of_nonneg_right (opNorm_toEuclideanCLM_le_of_abs_entry h)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

/-- Extract the Rayleigh-quotient lower bound `α * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z)` from `α • 1 ≤ M`. -/
private theorem smul_dotProduct_le_of_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {α : ℝ} (h : α • (1 : Matrix ι ι ℝ) ≤ M) (z : ι → ℝ) :
    α * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z) := by
  have hpsd := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg z
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hpsd
  exact hpsd

/-- Step for [AnthropicLattices2026P04], Proposition 5.6(a) (p. 22): lower definiteness transfer
under Euclidean operator-norm perturbation. -/
theorem IsSymm.smul_one_le_of_opNorm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θhat Θ : Matrix ι ι ℝ} (hΘ : Θ.IsSymm) {τ η : ℝ}
    (herr : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Θhat - Θ)‖ ≤ η)
    (hdef : τ • (1 : Matrix ι ι ℝ) ≤ Θhat) :
    (τ - η) • (1 : Matrix ι ι ℝ) ≤ Θ := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_iff_isSymm.mpr hΘ).sub (isHermitian_one.smul (IsSelfAdjoint.all _)))
    fun z => ?_
  have h1 := smul_dotProduct_le_of_smul_one_le hdef z
  have h3 := (abs_le.mp (abs_quad_le_opNorm_mul_dotProduct (Θhat - Θ) z)).2.trans
    (mul_le_mul_of_nonneg_right herr (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at h3 ⊢
  linarith

/-- Step for [AnthropicLattices2026P04], Proposition 5.6(a) (p. 22): upper definiteness transfer
under Euclidean operator-norm perturbation. -/
theorem IsSymm.le_neg_smul_one_of_opNorm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θhat Θ : Matrix ι ι ℝ} (hΘ : Θ.IsSymm) {τ η : ℝ}
    (herr : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Θhat - Θ)‖ ≤ η)
    (hdef : Θhat ≤ -(τ • (1 : Matrix ι ι ℝ))) :
    Θ ≤ -((τ - η) • (1 : Matrix ι ι ℝ)) := by
  have herr' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((-Θhat) - (-Θ))‖ ≤ η := by
    rwa [show (-Θhat) - (-Θ) = -(Θhat - Θ) by abel, map_neg, norm_neg]
  have hres := hΘ.neg.smul_one_le_of_opNorm_sub_le herr' (by
    rw [Matrix.le_iff] at hdef ⊢
    rwa [show -Θhat - τ • (1 : Matrix ι ι ℝ) = -(τ • (1 : Matrix ι ι ℝ)) - Θhat by abel])
  rw [Matrix.le_iff] at hres ⊢
  rwa [show -((τ - η) • (1 : Matrix ι ι ℝ)) - Θ = -Θ - (τ - η) • (1 : Matrix ι ι ℝ) by abel]

/-- Step for [AnthropicLattices2026P04], Algorithm 5.5 Step 4 (p. 22): existence of a flat
direction when a symmetric matrix is neither `τ`-positive-definite nor `τ`-negative-definite
(either an eigenvalue lies in `[-τ, τ]` or eigenvalues of both signs exist, giving a linear
combination whose Rayleigh quotient vanishes). -/
theorem IsSymm.exists_flat_direction_of_not_definite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {τ : ℝ} (hτ : 0 ≤ τ)
    (hnot : ¬(τ • (1 : Matrix ι ι ℝ) ≤ A ∨ A ≤ -(τ • (1 : Matrix ι ι ℝ)))) :
    ∃ z : ι → ℝ, z ≠ 0 ∧ |z ⬝ᵥ (A *ᵥ z)| ≤ τ * (z ⬝ᵥ z) := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let v (i : ι) : ι → ℝ := (hH.eigenvectorBasis i).ofLp
  have hv_orth (p q : ι) : v p ⬝ᵥ v q = if p = q then 1 else 0 := by
    simpa only [v, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal p q
  have hmul (p : ι) : A *ᵥ v p = hH.eigenvalues p • v p := hH.mulVec_eigenvectorBasis p
  by_cases hmid : ∃ i : ι, |hH.eigenvalues i| ≤ τ
  · obtain ⟨i, hi⟩ := hmid
    refine ⟨v i, fun hz => by simpa [hz] using hv_orth i i, ?_⟩
    simpa [hmul i, dotProduct_smul, smul_eq_mul, hv_orth i i] using hi
  · push Not at hmid
    obtain ⟨j, hj⟩ : ∃ j, ¬ τ ≤ hH.eigenvalues j :=
      not_forall.mp fun hall => hnot (Or.inl (hH.smul_one_le_iff_le_eigenvalues.mpr hall))
    obtain ⟨i, hi⟩ : ∃ i, ¬ hH.eigenvalues i ≤ -τ :=
      not_forall.mp fun hall => hnot (Or.inr (by
        rw [← neg_smul]
        exact hH.le_smul_one_iff_eigenvalues_le.mpr hall))
    have hlamj : hH.eigenvalues j < -τ := by rcases lt_abs.mp (hmid j) with _ | _ <;> linarith
    have hlami : τ < hH.eigenvalues i := by rcases lt_abs.mp (hmid i) with _ | _ <;> linarith
    have hij : i ≠ j := fun h => by linarith [h ▸ hlami]
    let a : ℝ := Real.sqrt (-hH.eigenvalues j)
    let b : ℝ := Real.sqrt (hH.eigenvalues i)
    have hlin (c d : ℝ) : (a • v i + b • v j) ⬝ᵥ (c • v i + d • v j) = c * a + d * b := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv_orth, hij, hij.symm, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
    have ha : a * a = -hH.eigenvalues j := Real.mul_self_sqrt (by linarith)
    have hb : b * b = hH.eigenvalues i := Real.mul_self_sqrt (by linarith)
    have hzz :
        (a • v i + b • v j) ⬝ᵥ (a • v i + b • v j) = -hH.eigenvalues j + hH.eigenvalues i := by
      rw [hlin, ha, hb]
    have hquad : (a • v i + b • v j) ⬝ᵥ (A *ᵥ (a • v i + b • v j)) = 0 := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, hmul, hmul, smul_smul, smul_smul, hlin]
      nlinarith
    refine ⟨a • v i + b • v j, fun hz => ?_,
      by simpa only [hquad, abs_zero] using mul_nonneg hτ (show 0 ≤ _ by linarith)⟩
    rw [hz, dotProduct_zero] at hzz
    linarith

/-- Abstract drift step toward [AnthropicLattices2026P04], Proposition 5.6 Step 1 (p. 23;
conditional on `HasFirstOrderExpansion`): if `‖Θ̂ - Θ‖ ≤ η`, `|zᵀ Θ̂ z| ≤ α ‖z‖²`, and
`0 ≤ c ‖z‖² ≤ ω`, then `|B (c z zᵀ) - B 0| ≤ (α + η) ω + C ω²`. -/
theorem HasFirstOrderExpansion.abs_noiseStep_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ → ℝ} {Θ Θhat : Matrix ι ι ℝ}
    {C α η c ω : ℝ} (hB : HasFirstOrderExpansion B Θ C) (hC : 0 ≤ C)
    (herr : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Θhat - Θ)‖ ≤ η) (hαη : 0 ≤ α + η)
    {z : ι → ℝ} (hflat : |z ⬝ᵥ (Θhat *ᵥ z)| ≤ α * (z ⬝ᵥ z))
    (hc : 0 ≤ c) (hω : c * (z ⬝ᵥ z) ≤ ω) :
    |B (c • vecMulVec z z) - B 0| ≤ (α + η) * ω + C * ω ^ 2 := by
  have hnn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hdiff := abs_le.mp ((abs_quad_le_opNorm_mul_dotProduct (Θhat - Θ) z).trans
    (mul_le_mul_of_nonneg_right herr hnn))
  simp only [sub_mulVec, dotProduct_sub] at hdiff
  have hcΘ : |c * (z ⬝ᵥ (Θ *ᵥ z))| ≤ (α + η) * ω := by
    rw [abs_mul, abs_of_nonneg hc]
    have hΘz : |z ⬝ᵥ (Θ *ᵥ z)| ≤ (α + η) * (z ⬝ᵥ z) :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hflat).1], by linarith [(abs_le.mp hflat).2]⟩
    nlinarith [mul_le_mul_of_nonneg_left hΘz hc, mul_le_mul_of_nonneg_left hω hαη]
  have hsq : C * (c * (z ⬝ᵥ z)) ^ 2 ≤ C * ω ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hω 2) hC
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hB.rankOne hc z)).1, (abs_le.mp hcΘ).1],
    by linarith [(abs_le.mp (hB.rankOne hc z)).2, (abs_le.mp hcΘ).2]⟩

end SpectralAndFlat

/-! ### 3. Rank-One Gram Determinant Potential and Round Bound -/

section DeterminantPotential

/-- Conjugated matrix determinant lemma (used in [AnthropicLattices2026P04], Proposition 5.6
Step 3, p. 23): `det(N + Φ (c z zᵀ) Φᵀ) = det(N) (1 + c zᵀ Φᵀ N⁻¹ Φ z)`. -/
theorem det_add_rankOne_conj {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {N : Matrix ι ι R} (hN : IsUnit N.det) (Φ : Matrix ι ι R) (c : R) (z : ι → R) :
    (N + Φ * (c • vecMulVec z z) * Φᵀ).det =
      N.det * (1 + c * (z ⬝ᵥ ((Φᵀ * N⁻¹ * Φ) *ᵥ z))) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    vecMul_transpose, Cslib.ForMathlib.Matrix.det_add_smul_vecMulVec hN]
  congr 3
  simpa only [vecMul_transpose, mulVec_mulVec, Matrix.mul_assoc] using
    (dotProduct_mulVec z Φᵀ (N⁻¹ *ᵥ (Φ *ᵥ z))).symm

/-- Step for [AnthropicLattices2026P04], Proposition 5.6 Step 3 (p. 23): adding any conjugated
positive-semidefinite noise matrix `Φ Δ Φᵀ` never decreases `log det N`. -/
theorem PosDef.log_det_add_posSemidef_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N Δ : Matrix ι ι ℝ} (hN : N.PosDef) (Φ : Matrix ι ι ℝ) (hΔ : Δ.PosSemidef) :
    Real.log N.det ≤ Real.log (N + Φ * Δ * Φᵀ).det := by
  refine hN.log_det_le_of_le ?_
  rw [Matrix.le_iff, add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hΔ.mul_mul_conjTranspose_same Φ

/-- Step for [AnthropicLattices2026P04], Proposition 5.6 Step 3 (p. 23): logarithmic determinant
gain from a rank-one noise addition `N + Φ (c z zᵀ) Φᵀ` under an approximate square-root lower
bound `α • 1 ≤ Φᵀ N⁻¹ Φ` and scale `ω / 2 ≤ c ‖z‖²`. -/
theorem PosDef.log_det_rankOne_gain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N Φ : Matrix ι ι ℝ} (hN : N.PosDef) {α : ℝ} (hα : 0 ≤ α)
    (hΦ : α • (1 : Matrix ι ι ℝ) ≤ Φᵀ * N⁻¹ * Φ) {c ω : ℝ} (hω : 0 ≤ ω)
    {z : ι → ℝ} (hz : ω / 2 ≤ c * (z ⬝ᵥ z)) :
    Real.log N.det + Real.log (1 + α * ω / 2) ≤
      Real.log (N + Φ * (c • vecMulVec z z) * Φᵀ).det := by
  have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases hzz.eq_or_lt with hzz0 | hzz_pos
  · have hz0 : z = 0 := dotProduct_self_eq_zero.mp hzz0.symm
    have hω0 : ω = 0 := by
      rw [← hzz0, mul_zero] at hz
      linarith
    subst hz0
    subst hω0
    simp
  · have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (by linarith) hzz_pos
    have hgain : α * ω / 2 ≤ c * (z ⬝ᵥ ((Φᵀ * N⁻¹ * Φ) *ᵥ z)) := by
      nlinarith [mul_le_mul_of_nonneg_left hz hα,
        mul_le_mul_of_nonneg_left (smul_dotProduct_le_of_smul_one_le hΦ z) hc]
    rw [det_add_rankOne_conj hN.det_pos.ne'.isUnit,
      Real.log_mul hN.det_pos.ne' (by linarith [mul_nonneg hα hω])]
    gcongr

/-- Step for [AnthropicLattices2026P04], Proposition 5.6 Step 3 (p. 23): when
`0.99 • 1 ≤ Φᵀ N⁻¹ Φ`, `0 ≤ ω ≤ 1 / 10`, and `ω / 2 ≤ c ‖z‖²`, a single rank-one noise addition
increases `log det N` by at least `0.4 * ω`. -/
theorem PosDef.log_det_rankOne_gain_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N Φ : Matrix ι ι ℝ} (hN : N.PosDef)
    (hΦ : (0.99 : ℝ) • (1 : Matrix ι ι ℝ) ≤ Φᵀ * N⁻¹ * Φ) {c ω : ℝ}
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1 / 10) {z : ι → ℝ} (hz : ω / 2 ≤ c * (z ⬝ᵥ z)) :
    Real.log N.det + 0.4 * ω ≤ Real.log (N + Φ * (c • vecMulVec z z) * Φᵀ).det := by
  have hpos : 0 < 1 + (0.99 : ℝ) * ω / 2 := by linarith
  have hinv : (1 + (0.99 : ℝ) * ω / 2)⁻¹ ≤ 1 - 0.4 * ω :=
    (inv_le_iff_one_le_mul₀ hpos).mpr (by nlinarith)
  linarith [hN.log_det_rankOne_gain (α := 0.99) (by norm_num) hΦ hω0 hz,
    Real.one_sub_inv_le_log_of_pos hpos]

end DeterminantPotential

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `Fin 2`:
1. `A = !![2, 0; 0, -2]` is symmetric and indefinite at `τ = 1`, with explicit flat vector
   `z = ![1, 1] ≠ 0` satisfying `z ⬝ᵥ (A *ᵥ z) = 0`.
2. Rank-one update at `N = 1`, `Φ = 1`, `ω = 1 / 10`, `c = 1 / 20` achieves the `0.4 * ω`
   logarithmic determinant gain (`det = 11 / 10`, `log (11 / 10) ≥ 0.04`).
3. `symmEstimator` recovers `Θ = !![3, 1; 1, -2]` exactly from its `unitSum` evaluations. -/
private example :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, -2]
     let z : Fin 2 → ℝ := ![1, 1]
     A.IsSymm ∧ z ≠ 0 ∧ |z ⬝ᵥ (A *ᵥ z)| ≤ 1 * (z ⬝ᵥ z) ∧
     Real.log (1 : Matrix (Fin 2) (Fin 2) ℝ).det + 0.4 * (1 / 10) ≤
       Real.log ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
         (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((1 / 20 : ℝ) • vecMulVec z z) *
         (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).det) ∧
    (let Θ : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, -2]
     symmEstimator (fun i j => unitSum i j ⬝ᵥ (Θ *ᵥ unitSum i j)) = Θ) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hΦ : (0.99 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
        (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [transpose_one, inv_one, Matrix.one_mul, Matrix.one_mul, Matrix.le_iff,
        show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (0.99 : ℝ) • 1 = (0.01 : ℝ) • 1 by
          ext i j
          fin_cases i <;> fin_cases j <;> norm_num]
      exact PosSemidef.one.smul (by norm_num)
    refine ⟨?_, fun h => absurd (congrFun h 0) (by norm_num),
      by norm_num [dotProduct, mulVec, Fin.sum_univ_two],
      PosDef.one.log_det_rankOne_gain_linear hΦ (by norm_num) (by norm_num)
        (by norm_num [dotProduct, Fin.sum_univ_two])⟩
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · dsimp only
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [symmEstimator, unitSum, dotProduct, mulVec, Fin.sum_univ_two, Pi.single_apply]

end Matrix

namespace Cslib.NoiseAdjustment

/-- Step for [AnthropicLattices2026P04], Proposition 5.6 Step 3 (p. 23): potential telescoping
bound on the number of noise-addition steps inside a fixed-sublattice epoch. If a sequence
`φ 0, …, φ T` satisfies `L ≤ φ 0`, `φ T ≤ U`, every step is monotone (`φ t ≤ φ (t + 1)`), and
each step in a set `S ⊆ Finset.range T` gains at least `g`, then `S.card * g ≤ U - L`. -/
theorem noiseAdditions_count_le {T : ℕ} (φ : ℕ → ℝ) (S : Finset ℕ) (hS : S ⊆ Finset.range T)
    {L U g : ℝ} (hL : L ≤ φ 0) (hU : φ T ≤ U)
    (hmono : ∀ t < T, φ t ≤ φ (t + 1))
    (hgain : ∀ t ∈ S, φ t + g ≤ φ (t + 1)) :
    (S.card : ℝ) * g ≤ U - L := by
  have hstep : (S.card : ℝ) * g ≤ φ T - φ 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_range_sub φ T]
    exact (Finset.sum_le_sum fun t ht => by linarith [hgain t ht]).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS fun t ht _ =>
        sub_nonneg.mpr (hmono t (Finset.mem_range.mp ht)))
  linarith

end Cslib.NoiseAdjustment
