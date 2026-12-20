/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.MetricMedianOfMeans
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SpectralCut
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Score-matrix geometry, direction extraction, and probabilistic decoding for lattices

This module formalizes the mathematical core of the Gaussian score-matrix decoder from Section 21
of the second paper of `anthropics/formal-math/lattices` (*Approximate search SVP reduces to SIS
and SIVP and, quantumly, to LWE and GapSVP*), restated natively on Mathlib's `EuclideanSpace`,
`Matrix.Norms.Frobenius`, `intervalIntegral`, and
`Cslib.ForMathlib.ProbabilityTheory.metricMedianOfMeans`:

1. **Score-matrix geometry and regression (Section 20.4, Eq. (20.2))**: the augmented embedding
   `matJ u` (`(I_n, -uᵀ)`), projection `matK n = matJ 0`, scale factor `cOf u = √(1 + ‖u‖²)`,
   symmetric regression identity `scoreRegression`, and column-perturbation bound
   `abs_inner_col_le`.
2. **Segment score matrix and Lemma 21.3 (a)–(e)**: for a continuous score curve `Γ` on `[0, h]`,
   `segQ h Γ = (1 / h) ∫₀ʰ tr(Γ μ) Γ μ dμ`, `trace_segQ`, `Decodable.read` (Lemma 21.3(a)),
   `decodable_or` (Lemma 21.3(b)), `flat_segment` (Lemma 21.3(c)), `norm_segQ_toEuclideanLin_le`
   (Lemma 21.3(d)), and `decodable_of_blind` (Lemma 21.3(e)).
3. **Near-orthogonal direction extraction (Proposition 21.12)**: `direction_one` (Case 1, steep
   segment matrix), `trace_lt_of_not` (bridge to Case 2), and `direction_two` (Case 2, large-trace
   path matrix), outputting a nonzero column `a` satisfying `1 / (8 n)`-near-orthogonality to `W`.
4. **Probabilistic decoding via geometric median-of-means**: isometric Frobenius vectorization
   `ofFrobVec` composing
   `Cslib.ForMathlib.ProbabilityTheory.prob_metricMedian_far_le_of_tvDist` with
   `Decodable.read` (`prob_decodable_read_of_tvDist`) and `direction_one`
   (`prob_direction_one_of_tvDist`).

## Main definitions

* `Cslib.Crypto.ScoreDecoder.matJ`, `Cslib.Crypto.ScoreDecoder.matK`: augmented score-space maps.
* `Cslib.Crypto.ScoreDecoder.cOf`, `Cslib.Crypto.ScoreDecoder.zPart`: scale factor and spatial
  projection.
* `Cslib.Crypto.ScoreDecoder.varpi`, `Cslib.Crypto.ScoreDecoder.theta0`: Paper 2 Convention 21.1
  thresholds `3 δ / 8` and `(ϖ / (2 h))²`.
* `Cslib.Crypto.ScoreDecoder.segQ`, `Cslib.Crypto.ScoreDecoder.Decodable`: segment score matrix
  and decodability predicate (Definition 21.2).
* `Cslib.Crypto.ScoreDecoder.ofFrobVec`: isometric reshaping from `EuclideanSpace ℝ (Fin m × Fin n)`
  to `Matrix (Fin m) (Fin n) ℝ` under the Frobenius norm.

## Main results

* `Cslib.Crypto.ScoreDecoder.scoreRegression`: symmetric score-matrix regression (Eq. (20.2)).
* `Cslib.Crypto.ScoreDecoder.abs_inner_col_le`: column inner-product perturbation bound.
* `Cslib.Crypto.ScoreDecoder.Decodable.read`: Lemma 21.3(a), recovering `u` within `< 1 / 4`.
* `Cslib.Crypto.ScoreDecoder.decodable_or`: Lemma 21.3(b), decodable / flat / steep trichotomy.
* `Cslib.Crypto.ScoreDecoder.flat_segment`: Lemma 21.3(c), endpoint discrepancy on flat segments.
* `Cslib.Crypto.ScoreDecoder.norm_segQ_toEuclideanLin_le`: Lemma 21.3(d), smoothing blindness on
  `segQ`.
* `Cslib.Crypto.ScoreDecoder.decodable_of_blind`: Lemma 21.3(e), decodability from blindness.
* `Cslib.Crypto.ScoreDecoder.direction_one`, `Cslib.Crypto.ScoreDecoder.trace_lt_of_not`,
  `Cslib.Crypto.ScoreDecoder.direction_two`: Proposition 21.12 Cases 1 and 2.
* `Cslib.Crypto.ScoreDecoder.prob_decodable_read_of_tvDist`,
  `Cslib.Crypto.ScoreDecoder.prob_direction_one_of_tvDist`: TV-approximate probabilistic score
  decoding and Case-1 direction extraction via
  `Cslib.ForMathlib.ProbabilityTheory.metricMedianOfMeans`.

## References

* Anthropic, *Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP*
  (`anthropics/formal-math`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`, Paper 2,
  Section 20.4 and Section 21).
-/

public section

open scoped BigOperators ENNReal NNReal Matrix.Norms.Frobenius
open Matrix Cslib.ForMathlib.Matrix MeasureTheory ProbabilityTheory
  Cslib.ForMathlib.ProbabilityTheory Real Set Submodule

namespace Cslib.Crypto.ScoreDecoder

/-! ### 1. Frobenius norm helpers and score-matrix geometry (Section 20.4, Eq. (20.2)) -/

section MatrixGeometry

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Each column Euclidean norm is at most the Frobenius norm of the matrix. -/
private theorem norm_col_le_frob (A : Matrix α β ℝ) (j : β) :
    ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ α)‖ ≤ ‖A‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [col_apply, Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (f := fun k => ‖A i k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- The trace of a square real matrix is bounded by `√|α| · ‖A‖_F`. -/
private theorem abs_trace_le_frob [DecidableEq α] (A : Matrix α α ℝ) :
    |A.trace| ≤ √(Fintype.card α) * ‖A‖ := by
  have h1 : ‖(1 : Matrix α α ℝ)‖ = √(Fintype.card α) := by
    have := congrArg NNReal.toReal (Matrix.frobenius_nnNorm_one (n := α) (α := ℝ))
    simpa [NNReal.sqrt_eq_rpow, Real.sqrt_eq_rpow] using this
  simpa only [Matrix.mul_one, Real.norm_eq_abs, h1, mul_comm] using
    Matrix.norm_trace_mul_le_frobenius_norm A (1 : Matrix α α ℝ)

private theorem frob_sq_eq_sum_col (A : Matrix α β ℝ) :
    ‖A‖ ^ 2 = ∑ j : β, ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ α)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [col_apply, Real.norm_eq_abs, sq_abs]

private theorem frob_le_sqrt_mul_max_col (A : Matrix α β ℝ) {j : β}
    (hbest : ∀ i : β, ‖(WithLp.toLp 2 (A.col i) : EuclideanSpace ℝ α)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ α)‖ ^ 2) :
    ‖A‖ ≤ √(Fintype.card β) * ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ α)‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frob_sq_eq_sum_col]
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hbest i

private theorem frob_mul_le_of_mulVec_le [DecidableEq β] (B : Matrix α β ℝ) (A : Matrix β γ ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ w : EuclideanSpace ℝ β, ‖B.toEuclideanLin w‖ ≤ c * ‖w‖) :
    ‖B * A‖ ≤ c * ‖A‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [frob_sq_eq_sum_col, mul_pow, frob_sq_eq_sum_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcol : (WithLp.toLp 2 ((B * A).col j) : EuclideanSpace ℝ α) =
      B.toEuclideanLin (WithLp.toLp 2 (A.col j)) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

private theorem frob_le_of_mulVec_le [DecidableEq β] (A : Matrix α β ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : EuclideanSpace ℝ β, ‖A.toEuclideanLin w‖ ≤ c * ‖w‖) :
    ‖A‖ ≤ √(Fintype.card β) * c := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [frob_sq_eq_sum_col, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcol (j : β) : ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ α)‖ ^ 2 ≤ c ^ 2 := by
    have heq : (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ α) =
        A.toEuclideanLin (EuclideanSpace.single j 1) := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [heq]
    have h1 := h (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ (c ^ 2) fun j _ => hcol j

/-- The augmented score-space matrix `J_u : ℝ^n → ℝ^(n+1)` sending `w ↦ (w, -⟨u, w⟩)`. -/
@[expose] def matJ {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j => Fin.lastCases (-u j) (fun i' => if i' = j then 1 else 0) i

/-- The spatial inclusion `K = J_0 : ℝ^n → ℝ^(n+1)` sending `w ↦ (w, 0)`. -/
@[expose] def matK (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ := matJ 0

/-- The scale factor `c_u = √(1 + ‖u‖²)` from Paper 2 Definition 20.8. -/
@[expose] noncomputable def cOf {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(1 + ‖u‖ ^ 2)

/-- The first `n` coordinates of a vector in `ℝ^(n+1)`. -/
@[expose] def zPart {n : ℕ} (y : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => y i.castSucc

@[simp] theorem matJ_castSucc {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) :
    matJ u i.castSucc j = if i = j then 1 else 0 := by
  simp [matJ]

@[simp] theorem matJ_last {n : ℕ} (u : Fin n → ℝ) (j : Fin n) :
    matJ u (.last n) j = -u j := by
  simp [matJ]

theorem matJ_mulVec {n : ℕ} (u w : Fin n → ℝ) :
    matJ u *ᵥ w = Fin.snoc (α := fun _ => ℝ) w (-(u ⬝ᵥ w)) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [mulVec, dotProduct]
  | cast i => simp [mulVec, dotProduct]

theorem matJ_transpose_mul_apply {α' : Type*} {n : ℕ} (u : Fin n → ℝ)
    (A : Matrix (Fin (n + 1)) α' ℝ) (i : Fin n) (j : α') :
    ((matJ u)ᵀ * A) i j = A i.castSucc j - A (.last n) j * u i := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, Fin.sum_univ_castSucc, matJ_castSucc, matJ_last, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem mul_matK_apply {α' : Type*} {n : ℕ} (A : Matrix α' (Fin (n + 1)) ℝ) (i : α') (j : Fin n) :
    (A * matK n) i j = A i j.castSucc := by
  rw [Matrix.mul_apply]
  simp only [matK, Fin.sum_univ_castSucc, matJ_castSucc, matJ_last, Pi.zero_apply, neg_zero,
    mul_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem cOf_sq {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : cOf u ^ 2 = 1 + ‖u‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_cOf {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : 1 ≤ cOf u :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem cOf_le {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ ≤ 1) : cOf u ≤ √2 :=
  Real.sqrt_le_sqrt (by nlinarith [norm_nonneg u])

/-- `‖w‖ ≤ ‖J_u w‖ ≤ c_u ‖w‖` (Paper 2 Section 20.4). -/
theorem norm_matJ_mem {n : ℕ} (u w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ≤ ‖(matJ u.ofLp).toEuclideanLin w‖ ∧
      ‖(matJ u.ofLp).toEuclideanLin w‖ ≤ cOf u * ‖w‖ := by
  have hsq : ‖(matJ u.ofLp).toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 + inner ℝ u w ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, matJ_mulVec, Fin.snoc_castSucc,
      Fin.snoc_last, neg_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hcs : inner ℝ u w ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u w) 2
  constructor
  · exact le_of_sq_le_sq (by linarith [sq_nonneg (inner ℝ u w)]) (norm_nonneg _)
  · refine le_of_sq_le_sq ?_ (mul_nonneg (zero_le_one.trans (one_le_cOf u)) (norm_nonneg w))
    rw [mul_pow, cOf_sq, hsq]
    nlinarith [mul_pow ‖u‖ ‖w‖ 2]

/-- Multiplying on the left by `J_uᵀ` scales Frobenius norm by at most `c_u`. -/
theorem frob_matJ_transpose_mul_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin (n + 1)) α ℝ) :
    ‖(matJ u.ofLp)ᵀ * A‖ ≤ cOf u * ‖A‖ := by
  refine frob_mul_le_of_mulVec_le (matJ u.ofLp)ᵀ A (zero_le_one.trans (one_le_cOf u)) fun v => ?_
  set w := (matJ u.ofLp)ᵀ.toEuclideanLin v
  rcases eq_or_ne ‖w‖ 0 with hw | hw
  · rw [hw]
    exact mul_nonneg (zero_le_one.trans (one_le_cOf u)) (norm_nonneg v)
  · have hinner : inner ℝ w w = inner ℝ ((matJ u.ofLp).toEuclideanLin w) v := by
      simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_mulVec, vecMul_transpose,
        dotProduct_comm]
    have hle : ‖w‖ * ‖w‖ ≤ (cOf u * ‖v‖) * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = inner ℝ ((matJ u.ofLp).toEuclideanLin w) v := by
            rw [← hinner, real_inner_self_eq_norm_mul_norm]
        _ ≤ ‖(matJ u.ofLp).toEuclideanLin w‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (cOf u * ‖w‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_matJ_mem u w).2 (norm_nonneg v)
        _ = (cOf u * ‖v‖) * ‖w‖ := by ring
    exact le_of_mul_le_mul_right hle (lt_of_le_of_ne (norm_nonneg w) hw.symm)

/-- Multiplying on the right by `K = J_0` does not increase Frobenius norm. -/
theorem frob_mul_matK_le {n : ℕ} (A : Matrix α (Fin (n + 1)) ℝ) :
    ‖A * matK n‖ ≤ ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * matK n), transpose_mul,
    ← Matrix.frobenius_norm_transpose A]
  have h := frob_matJ_transpose_mul_le (0 : EuclideanSpace ℝ (Fin n)) Aᵀ
  simpa only [matK, cOf, WithLp.ofLp_zero, norm_zero, zero_pow two_ne_zero, add_zero,
    Real.sqrt_one, one_mul] using h

/-- Score-matrix regression (Paper 2, Eq. (20.2)): for any symmetric `(n + 1) × (n + 1)` matrix
`A` and direction `u ∈ ℝ^n`, both the last-column residual `zPart (A.col last) - A_{last,last} u`
and `tr(A)` decompose cleanly through `(J_u)ᵀ A`. -/
theorem scoreRegression {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) (u : EuclideanSpace ℝ (Fin n)) :
    zPart (A.col (.last n)) - A (.last n) (.last n) • u =
        WithLp.toLp 2 (((matJ u.ofLp)ᵀ * A).col (.last n)) ∧
      A.trace = cOf u ^ 2 * A (.last n) (.last n) +
        u.ofLp ⬝ᵥ ((matJ u.ofLp)ᵀ * A).col (.last n) +
        ((matJ u.ofLp)ᵀ * A * matK n).trace := by
  refine ⟨?_, ?_⟩
  · ext i
    simp [zPart, matJ_transpose_mul_apply]
  rw [cOf_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [trace, diag, mul_matK_apply, matJ_transpose_mul_apply, hA.apply _ (.last n),
    dotProduct, col_apply, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib, sq, mul_comm (A _ _), mul_assoc]
  ring

/-- Inner product of a column of a perturbed matrix `A'` with `w`, in terms of `Aᵀ w` and
`‖A' - A‖_F` (Paper 2, Proposition 21.12). -/
theorem abs_inner_col_le {n : ℕ} (A A' : Matrix (Fin n) α ℝ) (j : α)
    (w : EuclideanSpace ℝ (Fin n)) :
    |inner ℝ (WithLp.toLp 2 (A'.col j)) w| ≤ ‖Aᵀ.toEuclideanLin w‖ + ‖A' - A‖ * ‖w‖ := by
  have hsplit : inner ℝ (WithLp.toLp 2 (A'.col j)) w =
      Aᵀ.toEuclideanLin w j + inner ℝ (WithLp.toLp 2 ((A' - A).col j)) w := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, mulVec, dotProduct,
      transpose_apply, col_apply, Matrix.sub_apply, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have herr : |inner ℝ (WithLp.toLp 2 ((A' - A).col j)) w| ≤ ‖A' - A‖ * ‖w‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_col_le_frob _ j) (norm_nonneg _))
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (PiLp.norm_apply_le (Aᵀ.toEuclideanLin w) j) herr)

end MatrixGeometry

/-! ### 2. Segment score matrix and Lemma 21.3 (a)–(e) (Paper 2, Section 21.1) -/

section SegmentGeometry

/-- Paper 2 Convention 21.1 margin `ϖ(δ) = 3 δ / 8`. -/
@[expose] noncomputable def varpi (δ : ℝ) : ℝ := 3 / 8 * δ

/-- Paper 2 Convention 21.1 trace threshold `θ₀(δ, h) = (ϖ(δ) / (2 h))²`. -/
@[expose] noncomputable def theta0 (δ h : ℝ) : ℝ := (varpi δ / (2 * h)) ^ 2

/-- Paper 2 Definition 21.2 segment score matrix
`𝔔 = (1 / h) ∫₀ʰ tr(Γ μ) · Γ μ dμ`. -/
@[expose] noncomputable def segQ {n : ℕ} (h : ℝ)
    (Γ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => (1 / h) * ∫ μ in (0 : ℝ)..h, (Γ μ).trace * Γ μ i j

/-- Paper 2 Definition 21.2 decodability predicate on a segment matrix `Q`. -/
@[expose] def Decodable {n : ℕ} (δ h : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  let y := Q.col (.last n)
  0.4 * theta0 δ h ≤ y (.last n) ∧ ‖zPart y - y (.last n) • u‖ ≤ 1 / 8 * y (.last n)

private theorem integral_abs_le_sqrt_integral_sq {t : ℝ → ℝ} (ht : Continuous t)
    {h : ℝ} (hh : 0 < h) :
    ∫ μ in (0 : ℝ)..h, |t μ| ≤ h * √(1 / h * ∫ μ in (0 : ℝ)..h, t μ ^ 2) := by
  have hcs := MeasureTheory.sq_integral_mul_le (P := volume.restrict (Ioc (0 : ℝ) h))
    (f := fun μ => |t μ|) (g := fun _ => (1 : ℝ))
    ((ht.abs.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ht.abs.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [mul_one, sq_abs, one_pow, ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcs
  have hI₂_nn : 0 ≤ ∫ μ in (0 : ℝ)..h, t μ ^ 2 :=
    intervalIntegral.integral_nonneg hh.le fun _ _ => sq_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc (∫ μ in (0 : ℝ)..h, |t μ|) ^ 2 ≤ (∫ μ in (0 : ℝ)..h, t μ ^ 2) * h := hcs
    _ = h ^ 2 * (1 / h * ∫ μ in (0 : ℝ)..h, t μ ^ 2) := by field_simp [hh.ne']

private theorem continuous_trace {n : ℕ} {Γ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΓ : Continuous Γ) : Continuous fun μ => (Γ μ).trace :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hΓ)

/-- The trace of `segQ h Γ` is `(1 / h) ∫₀ʰ tr(Γ μ)² dμ`. -/
theorem trace_segQ {n : ℕ} {h : ℝ} {Γ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hΓ : Continuous Γ) :
    (segQ h Γ).trace = 1 / h * ∫ μ in (0 : ℝ)..h, (Γ μ).trace ^ 2 := by
  simp only [segQ, trace, diag, Matrix.of_apply, ← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun μ _ => ?_
    rw [← Finset.mul_sum, sq]
  · intro i _
    exact ((continuous_trace hΓ).mul
      (((continuous_apply i).comp ((continuous_apply i).comp hΓ)))).intervalIntegrable 0 h

/-- Paper 2, Lemma 21.3(a): if `Q` is decodable and `y` approximates the last column of `Q`
within `θ₀(δ, h) / 80`, then `y_{last} > 0` and `(y_{last})⁻¹ • zPart y` lies within `< 1 / 4` of
`u`. -/
theorem Decodable.read {n : ℕ} {δ h : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hu : ‖u‖ ≤ 1) (hδ : 0 < δ) (hh : 0 < h) (hd : Decodable δ h u Q)
    {y : Fin (n + 1) → ℝ}
    (hy : ‖(WithLp.toLp 2 (y - Q.col (.last n)) : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤
      theta0 δ h / 80) :
    0 < y (.last n) ∧ ‖(y (.last n))⁻¹ • zPart y - u‖ < 1 / 4 := by
  obtain ⟨hlarge, haligned⟩ := hd
  set y₀ := Q.col (.last n)
  set Δz := ‖zPart (y - y₀)‖
  set Δe := |y (.last n) - y₀ (.last n)|
  have hθ : 0 < theta0 δ h := pow_pos (div_pos (mul_pos (by norm_num) hδ) (by positivity)) 2
  have hpyth : ‖(WithLp.toLp 2 (y - y₀) : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 =
      Δz ^ 2 + Δe ^ 2 := by
    simp [Δz, Δe, zPart, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  have hsmall : Δz ^ 2 + Δe ^ 2 ≤ (y₀ (.last n) / 32) ^ 2 := by
    rw [← hpyth]
    exact pow_le_pow_left₀ (norm_nonneg _) (hy.trans (by linarith)) 2
  have hlast_pos : 0 < y₀ (.last n) := by linarith
  have hlast_le : Δe ≤ y₀ (.last n) / 32 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg Δz]) (by linarith)
  have hsum_le : Δz + Δe ≤ √2 * (y₀ (.last n) / 32) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith [sq_nonneg (Δz - Δe)]
  have hlower : 31 / 32 * y₀ (.last n) ≤ y (.last n) := by linarith [(abs_le.mp hlast_le).1]
  have hpos : 0 < y (.last n) := by linarith
  have hsplit : zPart y - y (.last n) • u =
      zPart y₀ - y₀ (.last n) • u + zPart (y - y₀) - (y (.last n) - y₀ (.last n)) • u := by
    ext i
    simp [zPart]
    ring
  have hclose : ‖zPart y - y (.last n) • u‖ ≤ 1 / 8 * y₀ (.last n) + Δz + Δe := by
    rw [hsplit]
    refine norm_sub_le_of_le (norm_add_le_of_le haligned le_rfl) ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  have hsqrt2 : √2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨hpos, ?_⟩
  rw [← inv_smul_smul₀ hpos.ne' u, ← smul_sub, norm_smul, norm_inv,
    Real.norm_of_nonneg hpos.le, inv_mul_lt_iff₀ hpos]
  nlinarith

/-- Paper 2, Lemma 21.3(b): every symmetric `(n + 1) × (n + 1)` matrix (`0 < n`, `‖u‖ ≤ 1`,
`0 < h`) is either decodable, has small trace `< θ₀(δ, h)`, or has large
`‖J_uᵀ Q‖_F > tr(Q) / (40 √n)`. -/
theorem decodable_or {n : ℕ} {δ h : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hn : 0 < n) (hu : ‖u‖ ≤ 1) (hh : 0 < h) (hQ : Q.IsSymm) :
    Decodable δ h u Q ∨ Q.trace < theta0 δ h ∨
      Q.trace / (40 * √n) < ‖(matJ u.ofLp)ᵀ * Q‖ := by
  have _ := hh
  rw [or_iff_not_imp_right, not_or, not_lt, not_lt]
  rintro ⟨hlarge, hflat⟩
  obtain ⟨hcol_eq, htrace_eq⟩ := scoreRegression hQ u
  set c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col (.last n))
  have hθ : 0 ≤ theta0 δ h := sq_nonneg _
  have h1n : (1 : ℝ) ≤ √n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  have hblock : |((matJ u.ofLp)ᵀ * Q * matK n).trace| ≤ Q.trace / 40 :=
    calc |((matJ u.ofLp)ᵀ * Q * matK n).trace|
        ≤ √n * ‖(matJ u.ofLp)ᵀ * Q * matK n‖ :=
          (abs_trace_le_frob _).trans_eq (by rw [Fintype.card_fin])
      _ ≤ √n * (Q.trace / (40 * √n)) := by
          gcongr
          exact (frob_mul_matK_le _).trans hflat
      _ = Q.trace / 40 := by
          have hsn : √n ≠ 0 := by linarith
          field_simp [hsn]
  have hcol : ‖c‖ ≤ Q.trace / 40 := by
    have h1 : ‖c‖ ≤ Q.trace / (40 * √n) := (norm_col_le_frob _ _).trans hflat
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hinner : |u.ofLp ⬝ᵥ c.ofLp| ≤ ‖c‖ := by
    rw [← star_trivial c.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
    exact (abs_real_inner_le_norm u c).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hweighted : 0.95 * Q.trace ≤ cOf u ^ 2 * Q (.last n) (.last n) := by
    linarith [(abs_le.mp hblock).2, (abs_le.mp hinner).2]
  have hc2 : cOf u ^ 2 ≤ 2 := by nlinarith [cOf_sq u, norm_nonneg u]
  have hlast_nn : 0 ≤ Q (.last n) (.last n) :=
    nonneg_of_mul_nonneg_right (by linarith) (pow_pos (zero_lt_one.trans_le (one_le_cOf u)) 2)
  have hlast_ge : 0.475 * Q.trace ≤ Q (.last n) (.last n) := by nlinarith
  simp only [Decodable, col_apply]
  refine ⟨by linarith, ?_⟩
  rw [show zPart (Q.col (.last n)) - Q (.last n) (.last n) • u = c from hcol_eq]
  linarith

/-- Paper 2, Lemma 21.3(c): if `(segQ h Γ).trace < θ₀(δ, h)` along a curve where
`(logF)'(μ) = tr(Γ μ)`, then `logF` cannot match a reference curve `logF₀` within `ϖ(δ) / 4` at
both endpoints `μ₁, μ₂ ∈ [0, h]` whenever `|logF₀ μ₂ - logF₀ μ₁| ≥ ϖ(δ)`. -/
theorem flat_segment {n : ℕ} {δ h : ℝ} {Γ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {logF logF₀ : ℝ → ℝ} (hh : 0 < h) (hδ : 0 < δ) (hΓ : Continuous Γ)
    (hderiv : ∀ μ ∈ Icc (0 : ℝ) h, HasDerivAt logF (Γ μ).trace μ)
    (hlt : (segQ h Γ).trace < theta0 δ h)
    {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ Icc (0 : ℝ) h) (hμ₂ : μ₂ ∈ Icc (0 : ℝ) h)
    (hfar : varpi δ ≤ |logF₀ μ₂ - logF₀ μ₁|) :
    ∃ μ ∈ ({μ₁, μ₂} : Set ℝ), varpi δ / 4 ≤ |logF μ - logF₀ μ| := by
  wlog hle : μ₁ ≤ μ₂ generalizing μ₁ μ₂
  · simpa only [Set.pair_comm] using
      this hμ₂ hμ₁ (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  by_contra hclose
  push Not at hclose
  have h1 := abs_lt.mp (hclose μ₁ (.inl rfl))
  have h2 := abs_lt.mp (hclose μ₂ (.inr rfl))
  have hθ : 0 < theta0 δ h := pow_pos (div_pos (mul_pos (by norm_num) hδ) (by positivity)) 2
  have hftc : logF μ₂ - logF μ₁ = ∫ μ in μ₁..μ₂, (Γ μ).trace := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ hμ => hderiv μ ?_)
      ((continuous_trace hΓ).intervalIntegrable μ₁ μ₂)
    rw [uIcc_of_le hle] at hμ
    exact ⟨hμ₁.1.trans hμ.1, hμ.2.trans hμ₂.2⟩
  have hchange : |logF μ₂ - logF μ₁| < varpi δ / 2 :=
    calc |logF μ₂ - logF μ₁|
        = |∫ μ in μ₁..μ₂, (Γ μ).trace| := by rw [hftc]
      _ ≤ ∫ μ in μ₁..μ₂, |(Γ μ).trace| := intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ μ in (0 : ℝ)..h, |(Γ μ).trace| :=
          intervalIntegral.integral_mono_interval hμ₁.1 hle hμ₂.2
            (.of_forall fun _ => abs_nonneg _) ((continuous_trace hΓ).abs.intervalIntegrable 0 h)
      _ ≤ h * √(segQ h Γ).trace := by
          rw [trace_segQ hΓ]
          exact integral_abs_le_sqrt_integral_sq (continuous_trace hΓ) hh
      _ < h * √(theta0 δ h) :=
          mul_lt_mul_of_pos_left ((Real.sqrt_lt_sqrt_iff_of_pos hθ).mpr hlt) hh
      _ = varpi δ / 2 := by
          have hϖ : 0 < varpi δ := mul_pos (by norm_num) hδ
          rw [theta0, Real.sqrt_sq (by positivity)]
          field_simp [hh.ne']
  have hch := abs_lt.mp hchange
  rcases le_abs.mp hfar with hpos | hneg <;> linarith

/-- Paper 2, Lemma 21.3(d): pointwise blindness `‖(Γ μ).toEuclideanLin v‖ ≤ B` on `[0, h]`
implies `‖(segQ h Γ).toEuclideanLin v‖ ≤ B · √(tr(segQ h Γ))`. -/
theorem norm_segQ_toEuclideanLin_le {n : ℕ} {h B : ℝ}
    {Γ : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hh : 0 < h) (hΓ : Continuous Γ)
    (v : EuclideanSpace ℝ (Fin (n + 1)))
    (hblind : ∀ μ ∈ Icc (0 : ℝ) h, ‖(Γ μ).toEuclideanLin v‖ ≤ B) :
    ‖(segQ h Γ).toEuclideanLin v‖ ≤ B * √(segQ h Γ).trace := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hblind 0 ⟨le_rfl, hh.le⟩)
  have hcont_v : Continuous fun μ => (Γ μ).toEuclideanLin v := by
    change Continuous fun μ => WithLp.toLp 2 fun i => ∑ j, Γ μ i j * v.ofLp j
    exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i =>
      continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp hΓ)).mul continuous_const
  have hcont : Continuous fun μ => (Γ μ).trace • (Γ μ).toEuclideanLin v :=
    (continuous_trace hΓ).smul hcont_v
  have hint_eq : (segQ h Γ).toEuclideanLin v =
      (1 / h) • ∫ μ in (0 : ℝ)..h, (Γ μ).trace • (Γ μ).toEuclideanLin v := by
    ext i
    have heval := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) i) (hcont.intervalIntegrable (μ := volume) 0 h)
    have hsum_int : (∫ μ in (0 : ℝ)..h, ((Γ μ).trace • (Γ μ).toEuclideanLin v) i) =
        ∑ j : Fin (n + 1), (∫ μ in (0 : ℝ)..h, (Γ μ).trace * Γ μ i j) * v j := by
      simp only [PiLp.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct,
        smul_eq_mul, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← mul_assoc]
        exact intervalIntegral.integral_mul_const (v j) _
      · intro j _
        exact ((continuous_trace hΓ).mul
          (((continuous_apply j).comp ((continuous_apply i).comp hΓ)).mul
            continuous_const)).intervalIntegrable (μ := volume) 0 h
    have hlhs : ((segQ h Γ).toEuclideanLin v).ofLp i =
        1 / h * ∑ j, (∫ μ in (0 : ℝ)..h, (Γ μ).trace * Γ μ i j) * v.ofLp j := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, segQ, Matrix.of_apply, mulVec,
        dotProduct, mul_assoc, ← Finset.mul_sum]
    rw [hlhs, PiLp.smul_apply, smul_eq_mul, ← hsum_int]
    exact congrArg (1 / h * ·) heval
  rw [hint_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 1 / h * ‖∫ μ in (0 : ℝ)..h, (Γ μ).trace • (Γ μ).toEuclideanLin v‖
      ≤ 1 / h * ∫ μ in (0 : ℝ)..h, |(Γ μ).trace| * B := by
        gcongr
        refine intervalIntegral.norm_integral_le_of_norm_le hh.le ?_
          (((continuous_trace hΓ).abs.mul continuous_const).intervalIntegrable 0 h)
        exact Filter.Eventually.of_forall fun μ hμ =>
          (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left
            (hblind μ ⟨hμ.1.le, hμ.2⟩) (abs_nonneg _))
    _ = 1 / h * ((∫ μ in (0 : ℝ)..h, |(Γ μ).trace|) * B) := by
        rw [intervalIntegral.integral_mul_const]
    _ ≤ 1 / h * ((h * √(segQ h Γ).trace) * B) := by
        gcongr
        rw [trace_segQ hΓ]
        exact integral_abs_le_sqrt_integral_sq (continuous_trace hΓ) hh
    _ = B * √(segQ h Γ).trace := by field_simp [hh.ne']

/-- Paper 2, Lemma 21.3(e): if `Q` is symmetric, has trace `≥ θ₀(δ, h)`, vanishes on `Vᗮ`
through `J_u`, and is `B`-blind on `V` with `40 · n · B ≤ ϖ(δ) / (2 h)`, then `Q` is decodable. -/
theorem decodable_of_blind {n : ℕ} {δ h B : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : ‖u‖ ≤ 1) (hδ : 0 < δ) (hh : 0 < h) (hQ : Q.IsSymm)
    (hlarge : theta0 δ h ≤ Q.trace)
    (hperp : ∀ w ∈ Vᗮ, Q.toEuclideanLin ((matJ u.ofLp).toEuclideanLin w) = 0)
    (hblind : ∀ w ∈ V, ‖Q.toEuclideanLin ((matJ u.ofLp).toEuclideanLin w)‖ ≤ B * √Q.trace * ‖w‖)
    (hsmall : 40 * n * B ≤ varpi δ / (2 * h)) :
    Decodable δ h u Q := by
  have hθ : 0 < theta0 δ h := pow_pos (div_pos (mul_pos (by norm_num) hδ) (by positivity)) 2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have htr : Q.trace = Q (.last 0) (.last 0) := by
      simp [Matrix.trace, Matrix.diag, Fin.last]
    refine ⟨?_, ?_⟩
    · simp only [col_apply]
      linarith
    · rw [Subsingleton.elim (zPart (Q.col (.last 0)) - Q.col (.last 0) (.last 0) • u) 0, norm_zero]
      simp only [col_apply]
      linarith
  refine (decodable_or hn hu hh hQ).resolve_right (not_or.mpr ⟨hlarge.not_gt, not_lt.mpr ?_⟩)
  set B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hsmall₀ : 40 * n * B₀ ≤ varpi δ / (2 * h) := by
    rcases le_total B 0 with hle | hge
    · simp only [B₀, max_eq_right hle, mul_zero]
      exact div_nonneg (mul_nonneg (by norm_num) hδ.le) (by positivity)
    · simpa only [B₀, max_eq_left hge] using hsmall
  have hfrob : ‖(matJ u.ofLp)ᵀ * Q‖ ≤ √n * (B₀ * √Q.trace) := by
    rw [← Matrix.frobenius_norm_transpose, transpose_mul, transpose_transpose, hQ.eq]
    refine (frob_le_of_mulVec_le (Q * matJ u.ofLp) (mul_nonneg hB₀ (Real.sqrt_nonneg _))
      fun w => ?_).trans_eq (by rw [Fintype.card_fin])
    have hproj : Q.toEuclideanLin ((matJ u.ofLp).toEuclideanLin w) =
        Q.toEuclideanLin ((matJ u.ofLp).toEuclideanLin (V.starProjection w)) := by
      have h0 := hperp (w - V.starProjection w) (V.sub_starProjection_mem_orthogonal w)
      rw [map_sub, map_sub, sub_eq_zero] at h0
      exact h0
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      ← Matrix.toEuclideanLin, ← Matrix.toEuclideanLin, hproj]
    have hb := (hblind _ (V.starProjection_apply_mem w)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.sqrt_nonneg _)) (norm_nonneg _))
    exact hb.trans (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le w)
      (mul_nonneg hB₀ (Real.sqrt_nonneg _)))
  have hϖ : 0 < varpi δ := mul_pos (by norm_num) hδ
  have hroot : varpi δ / (2 * h) ≤ √Q.trace := by
    rw [← Real.sqrt_sq (div_nonneg hϖ.le (by positivity))]
    exact Real.sqrt_le_sqrt hlarge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : (0 : ℝ) < √n := Real.sqrt_pos.mpr hn_pos
  calc ‖(matJ u.ofLp)ᵀ * Q‖
      ≤ √n * (B₀ * √Q.trace) := hfrob
    _ = (40 * n * B₀) * √Q.trace / (40 * √n) := by
        rw [eq_div_iff (by positivity)]
        calc √n * (B₀ * √Q.trace) * (40 * √n)
            = 40 * (√n * √n) * B₀ * √Q.trace := by ring
          _ = 40 * n * B₀ * √Q.trace := by rw [Real.mul_self_sqrt hn_pos.le]
    _ ≤ √Q.trace * √Q.trace / (40 * √n) := by
        gcongr
        exact hsmall₀.trans hroot
    _ = Q.trace / (40 * √n) := by rw [Real.mul_self_sqrt (hθ.le.trans hlarge)]

end SegmentGeometry

/-! ### 3. Near-orthogonal direction extraction (Paper 2, Proposition 21.12) -/

section DirectionExtraction

private theorem sqrt_succ_le {n : ℕ} (hn : 0 < n) : √(n + 1 : ℝ) ≤ √2 * √n := by
  rw [← Real.sqrt_mul zero_le_two]
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact Real.sqrt_le_sqrt (by linarith)

private theorem sqrt_two_le : √2 ≤ 1.42 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

private theorem abs_trace_sub_le {n : ℕ} (Q Q₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    |Q.trace - Q₀.trace| ≤ √(n + 1 : ℝ) * ‖Q - Q₀‖ := by
  simpa only [← Matrix.trace_sub, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    abs_trace_le_frob (Q - Q₀)

private theorem trace_div_le_max_col {n : ℕ} {M : Matrix (Fin n) (Fin (n + 1)) ℝ} {t : ℝ}
    (hn : 0 < n) (hsteep : t / (50 * √n) ≤ ‖M‖) {j : Fin (n + 1)}
    (hbest : ∀ i : Fin (n + 1),
      ‖(WithLp.toLp 2 (M.col i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (M.col j) : EuclideanSpace ℝ (Fin n))‖ ^ 2) :
    t / (71 * n) ≤ ‖(WithLp.toLp 2 (M.col j) : EuclideanSpace ℝ (Fin n))‖ := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hstep2 : ‖M‖ ≤ √(n + 1 : ℝ) * ‖(WithLp.toLp 2 (M.col j) : EuclideanSpace ℝ (Fin n))‖ := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using frob_le_sqrt_mul_max_col M hbest
  have hprod : 50 * √n * √(n + 1 : ℝ) ≤ 71 * n := by
    nlinarith [(sqrt_succ_le hn).trans (mul_le_mul_of_nonneg_right sqrt_two_le
      (Real.sqrt_nonneg _)), Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n), Real.sqrt_nonneg n]
  exact (div_le_iff₀ (by positivity)).mpr <| by
    nlinarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 50 * √n)).mp (hsteep.trans hstep2),
      norm_nonneg (WithLp.toLp 2 (M.col j) : EuclideanSpace ℝ (Fin n))]

/-- Paper 2, Proposition 21.12, Case 1: given a symmetric segment matrix `Q₀` that is
`B`-blind on `W` (with `3 B h / ϖ(δ) ≤ 0.00091 / n²`) and an estimate `Q` within
`θ₀(δ, h) / (8000 n²)` satisfying `θ₀ / 2 ≤ tr(Q)` and `tr(Q) / (50 √n) ≤ ‖J_uᵀ Q‖_F`, the
longest column `a` of `J_uᵀ Q` is nonzero and `1 / (8 n)`-nearly orthogonal to `W`. -/
theorem direction_one {n : ℕ} {δ h B : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {Q₀ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hu : ‖u‖ ≤ 1) (hδ : 0 < δ) (hh : 0 < h) (hQ₀ : Q₀.IsSymm)
    (hblind : ∀ w ∈ W, ‖Q₀.toEuclideanLin ((matJ u.ofLp).toEuclideanLin w)‖ ≤ B * √Q₀.trace * ‖w‖)
    (hB_small : 3 * B * h / varpi δ ≤ 0.00091 / n ^ 2)
    (hnear : ‖Q - Q₀‖ ≤ theta0 δ h / (8000 * n ^ 2))
    (hlarge : theta0 δ h / 2 ≤ Q.trace)
    (hsteep : Q.trace / (50 * √n) ≤ ‖(matJ u.ofLp)ᵀ * Q‖)
    {j : Fin (n + 1)}
    (hbest : ∀ i : Fin (n + 1),
      ‖(WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col j) : EuclideanSpace ℝ (Fin n))‖ ^ 2) :
    let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col j)
    0 < ‖a‖ ∧ ∀ w ∈ W, |inner ℝ a w| ≤ 1 / (8 * n) * ‖a‖ * ‖w‖ := by
  intro a
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hϖ : 0 < varpi δ := mul_pos (by norm_num) hδ
  have hQ_pos : 0 < Q.trace :=
    lt_of_lt_of_le (div_pos (pow_pos (div_pos hϖ (by positivity)) 2) two_pos) hlarge
  have herr : ‖Q - Q₀‖ ≤ Q.trace / (4000 * n ^ 2) :=
    hnear.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))
  have htr_le : Q₀.trace ≤ 1.01 * Q.trace := by
    have hmul : √(n + 1 : ℝ) * ‖Q - Q₀‖ ≤ 0.01 * Q.trace :=
      (mul_le_mul (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩) herr (norm_nonneg _)
        (by linarith : (0 : ℝ) ≤ 2 * n)).trans <| by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [show (n : ℝ) ≤ n ^ 2 by nlinarith, hQ_pos]
    linarith [(abs_le.mp (abs_trace_sub_le Q Q₀)).1]
  have hlong : Q.trace / (71 * n) ≤ ‖a‖ := trace_div_le_max_col hn hsteep hbest
  refine ⟨lt_of_lt_of_le (by positivity) hlong, fun w hw => ?_⟩
  have hB₀_small : max B 0 * (3 * h / varpi δ) ≤ 0.00091 / n ^ 2 :=
    (max_mul_of_nonneg B 0 (by positivity)).trans_le <|
      max_le (by linarith [show B * (3 * h / varpi δ) = 3 * B * h / varpi δ by ring])
        ((zero_mul _).trans_le (by positivity))
  have hroot_Q₀ : √Q₀.trace ≤ 3 * h / varpi δ * Q.trace :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have hsq : (3 * h / varpi δ * Q.trace) ^ 2 * theta0 δ h = 9 / 4 * Q.trace ^ 2 := by
        rw [theta0]
        field_simp [hϖ.ne', hh.ne']
        ring
      nlinarith [hsq, htr_le, hlarge]⟩
  have hmargin : max B 0 * √Q₀.trace + √2 * ‖Q - Q₀‖ ≤ 1 / (8 * n) * ‖a‖ := by
    have hfac : max B 0 * (3 * h / varpi δ) + √2 / (4000 * n ^ 2) ≤ 1 / (568 * n ^ 2) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 568 * n ^ 2)).mpr <| by
        nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < n ^ 2)).mp hB₀_small, sqrt_two_le,
          show √2 / (4000 * (n : ℝ) ^ 2) * (568 * n ^ 2) = 568 / 4000 * √2 by
            field_simp [show (n : ℝ) ≠ 0 by linarith]]
    linarith [mul_le_mul_of_nonneg_left hroot_Q₀ (le_max_right B 0),
      mul_le_mul_of_nonneg_left herr (Real.sqrt_nonneg (2 : ℝ)),
      mul_le_mul_of_nonneg_right hfac hQ_pos.le,
      mul_le_mul_of_nonneg_left hlong (by positivity : (0 : ℝ) ≤ 1 / (8 * n)),
      show max B 0 * (3 * h / varpi δ * Q.trace) + √2 * (Q.trace / (4000 * n ^ 2)) =
        (max B 0 * (3 * h / varpi δ) + √2 / (4000 * n ^ 2)) * Q.trace by ring,
      show (1 : ℝ) / (568 * n ^ 2) * Q.trace = 1 / (8 * n) * (Q.trace / (71 * n)) by ring]
  have hsymm : ((matJ u.ofLp)ᵀ * Q₀)ᵀ.toEuclideanLin w =
      Q₀.toEuclideanLin ((matJ u.ofLp).toEuclideanLin w) := by
    simp only [transpose_mul, transpose_transpose, hQ₀.eq, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  calc |inner ℝ a w|
      ≤ ‖Q₀.toEuclideanLin ((matJ u.ofLp).toEuclideanLin w)‖ +
          ‖(matJ u.ofLp)ᵀ * (Q - Q₀)‖ * ‖w‖ := by
        rw [← hsymm, Matrix.mul_sub]
        exact abs_inner_col_le _ _ j w
    _ ≤ (max B 0 * √Q₀.trace + √2 * ‖Q - Q₀‖) * ‖w‖ := by
        rw [add_mul]
        gcongr
        · exact (hblind w hw).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.sqrt_nonneg _)) (norm_nonneg _))
        · exact (frob_matJ_transpose_mul_le u (Q - Q₀)).trans
            (mul_le_mul_of_nonneg_right (cOf_le hu) (norm_nonneg _))
    _ ≤ 1 / (8 * n) * ‖a‖ * ‖w‖ := by gcongr

/-- Paper 2, Proposition 21.12, bridge to Case 2: if `Q₀` is not decodable, `Q` estimates `Q₀`
within `θ₀(δ, h) / (8000 n²)`, and Case 1's test fails, then `tr(Q₀) < θ₀(δ, h)`. -/
theorem trace_lt_of_not {n : ℕ} {δ h : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {Q₀ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hn : 0 < n) (hu : ‖u‖ ≤ 1) (hδ : 0 < δ) (hh : 0 < h) (hQ₀ : Q₀.IsSymm)
    (hstuck : ¬Decodable δ h u Q₀)
    (hnear : ‖Q - Q₀‖ ≤ theta0 δ h / (8000 * n ^ 2))
    (hno : ¬(theta0 δ h / 2 ≤ Q.trace ∧ Q.trace / (50 * √n) ≤ ‖(matJ u.ofLp)ᵀ * Q‖)) :
    Q₀.trace < theta0 δ h := by
  by_contra hlarge
  push Not at hlarge
  have hsteep : Q₀.trace / (40 * √n) < ‖(matJ u.ofLp)ᵀ * Q₀‖ :=
    ((decodable_or hn hu hh hQ₀).resolve_left hstuck).resolve_left hlarge.not_gt
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hθ : 0 < theta0 δ h := pow_pos (div_pos (mul_pos (by norm_num) hδ) (by positivity)) 2
  set ε₂ := theta0 δ h / (8000 * n ^ 2)
  have htr_near : |Q.trace - Q₀.trace| ≤ √(n + 1 : ℝ) * ε₂ :=
    (abs_trace_sub_le Q Q₀).trans (mul_le_mul_of_nonneg_left hnear (Real.sqrt_nonneg _))
  have hsn_le_n : √n ≤ n := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hsucc : √(n + 1 : ℝ) ≤ 1.42 * √n :=
    (sqrt_succ_le hn).trans (mul_le_mul_of_nonneg_right sqrt_two_le (Real.sqrt_nonneg _))
  have hn2 : (n : ℝ) ≤ n ^ 2 := by nlinarith
  have hhalf : √(n + 1 : ℝ) * ε₂ ≤ theta0 δ h / 2 := by
    have h1 : √(n + 1 : ℝ) ≤ 1.42 * n := hsucc.trans (by linarith)
    simp only [ε₂]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hn2, hθ]
  have hroom : 2 * ε₂ ≤ Q₀.trace / (200 * √n) := by
    simp only [ε₂]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hn2, hsn_le_n, hθ, hlarge]
  have htail : √(n + 1 : ℝ) * ε₂ / (50 * √n) ≤ (2 - √2) * ε₂ := by
    have h1 : √(n + 1 : ℝ) / (50 * √n) ≤ 1.42 / 50 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (1.42 : ℝ) / 50 ≤ 2 - √2 := by linarith [sqrt_two_le]
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  have htri : ‖(matJ u.ofLp)ᵀ * Q₀‖ - ‖(matJ u.ofLp)ᵀ * (Q₀ - Q)‖ ≤ ‖(matJ u.ofLp)ᵀ * Q‖ := by
    have heq : (matJ u.ofLp)ᵀ * Q₀ = (matJ u.ofLp)ᵀ * Q + (matJ u.ofLp)ᵀ * (Q₀ - Q) := by
      rw [Matrix.mul_sub]
      abel
    linarith [norm_add_le ((matJ u.ofLp)ᵀ * Q) ((matJ u.ofLp)ᵀ * (Q₀ - Q)),
      congrArg (fun M => ‖M‖) heq]
  have herr_J : ‖(matJ u.ofLp)ᵀ * (Q₀ - Q)‖ ≤ √2 * ε₂ := by
    calc ‖(matJ u.ofLp)ᵀ * (Q₀ - Q)‖
        ≤ cOf u * ‖Q₀ - Q‖ := frob_matJ_transpose_mul_le u (Q₀ - Q)
      _ ≤ √2 * ε₂ := by
          rw [norm_sub_rev]
          exact mul_le_mul (cOf_le hu) hnear (norm_nonneg _) (Real.sqrt_nonneg _)
  refine hno ⟨by linarith [(abs_le.mp htr_near).1], ?_⟩
  calc Q.trace / (50 * √n)
      ≤ (Q₀.trace + √(n + 1 : ℝ) * ε₂) / (50 * √n) :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp htr_near).2]) (by positivity)
    _ = Q₀.trace / (50 * √n) + √(n + 1 : ℝ) * ε₂ / (50 * √n) := add_div _ _ _
    _ ≤ Q₀.trace / (40 * √n) - √2 * ε₂ := by
        have hsplit : Q₀.trace / (40 * √n) = Q₀.trace / (50 * √n) + Q₀.trace / (200 * √n) := by
          ring
        linarith
    _ ≤ ‖(matJ u.ofLp)ᵀ * Q₀‖ - ‖(matJ u.ofLp)ᵀ * (Q₀ - Q)‖ := by linarith
    _ ≤ ‖(matJ u.ofLp)ᵀ * Q‖ := htri

/-- Paper 2, Proposition 21.12, Case 2: given a path matrix `G₀` that is `B`-blind on `W`
(`B ≤ 0.001 · ϖ(δ) / n²`) and an estimate `G` within `ϖ(δ) / (100 n²)` with
`|G.trace| ≥ 0.249 · ϖ(δ)`, choosing `j` maximizing `|G i i|` yields a nonzero column `a = G.col j`
that is `1 / (8 n)`-nearly orthogonal to `W`. -/
theorem direction_two {n : ℕ} {δ B : ℝ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {G₀ G : Matrix (Fin n) (Fin n) ℝ}
    (hδ : 0 < δ)
    (hB_small : B ≤ 0.001 * varpi δ / n ^ 2)
    (hblind : ∀ w ∈ W, ‖G₀ᵀ.toEuclideanLin w‖ ≤ B * ‖w‖)
    (hnear : ‖G - G₀‖ ≤ varpi δ / (100 * n ^ 2))
    (hlarge : 0.249 * varpi δ ≤ |G.trace|)
    {j : Fin n} (hdiag : ∀ i : Fin n, |G i i| ≤ |G j j|) :
    let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (G.col j)
    0 < ‖a‖ ∧ ∀ w ∈ W, |inner ℝ a w| ≤ 1 / (8 * n) * ‖a‖ * ‖w‖ := by
  intro a
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Fin.pos j)
  have hϖ : 0 < varpi δ := mul_pos (by norm_num) hδ
  have hlong : 0.24 * varpi δ ≤ n * ‖a‖ :=
    calc 0.24 * varpi δ
        ≤ 0.249 * varpi δ := by linarith
      _ ≤ |G.trace| := hlarge
      _ ≤ ∑ i : Fin n, |G i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ n * ‖a‖ := by
          have hle (i : Fin n) : |G i i| ≤ ‖a‖ :=
            (hdiag i).trans (by simpa only [a, col_apply, Real.norm_eq_abs] using
              PiLp.norm_apply_le a j)
          simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
            Finset.sum_le_card_nsmul Finset.univ _ ‖a‖ fun i _ => hle i
  refine ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hlong) (Nat.cast_nonneg n),
    fun w hw => ?_⟩
  have htotal : B + varpi δ / (100 * n ^ 2) ≤ 0.011 * varpi δ / n ^ 2 := by
    have h1 : varpi δ / (100 * (n : ℝ) ^ 2) = 0.01 * varpi δ / n ^ 2 := by ring
    have h2 : 0.001 * varpi δ / (n : ℝ) ^ 2 + 0.01 * varpi δ / n ^ 2 =
        0.011 * varpi δ / n ^ 2 := by ring
    linarith
  have hmargin : 0.011 * varpi δ / n ^ 2 ≤ 1 / (8 * n) * ‖a‖ := by
    rw [div_le_iff₀ (by positivity)]
    have heq : 1 / (8 * (n : ℝ)) * ‖a‖ * (n : ℝ) ^ 2 = (n : ℝ) * ‖a‖ / 8 := by
      field_simp [show (n : ℝ) ≠ 0 by linarith]
    rw [heq]
    linarith
  calc |inner ℝ a w|
      ≤ ‖G₀ᵀ.toEuclideanLin w‖ + ‖G - G₀‖ * ‖w‖ := abs_inner_col_le _ _ j w
    _ ≤ B * ‖w‖ + varpi δ / (100 * n ^ 2) * ‖w‖ :=
        add_le_add (hblind w hw) (mul_le_mul_of_nonneg_right hnear (norm_nonneg w))
    _ = (B + varpi δ / (100 * n ^ 2)) * ‖w‖ := by ring
    _ ≤ 0.011 * varpi δ / n ^ 2 * ‖w‖ := mul_le_mul_of_nonneg_right htotal (norm_nonneg w)
    _ ≤ 1 / (8 * n) * ‖a‖ * ‖w‖ := mul_le_mul_of_nonneg_right hmargin (norm_nonneg w)

end DirectionExtraction

/-! ### 4. Probabilistic score-matrix decoding via geometric median-of-means -/

section ProbabilisticDecoding

/-- Isometric reshaping of a vectorized real matrix in `EuclideanSpace ℝ (Fin m × Fin n)` into a
`Matrix (Fin m) (Fin n) ℝ` under the Frobenius norm. -/
@[expose] def ofFrobVec {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => v (i, j)

private theorem norm_ofFrobVec_sub {m n : ℕ} (x y : EuclideanSpace ℝ (Fin m × Fin n)) :
    ‖ofFrobVec x - ofFrobVec y‖ = dist x y := by
  refine (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp ?_
  rw [frobenius_norm_sq_eq_sum, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [ofFrobVec, Real.norm_eq_abs]

/-- Probabilistic score-matrix decoding (Paper 2, Lemmas 21.3(a) & 21.5): if `Q₀` is decodable
and each batch `β i` lies within `tvDist ≤ 1 / 4` of `N ≥ 5 v / (θ₀(δ, h) / 240)²` i.i.d. draws
from an unbiased Frobenius-vector estimator `ζ` of `Q₀` with second moment `≤ v`, then
`a ≥ 32 · log (1 / p)` batches recover `u` within `< 1 / 4` via the last column of the geometric
median-of-means estimate except with probability `≤ p`. -/
theorem prob_decodable_read_of_tvDist {n a N : ℕ} {δ h v p : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {Q₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))]
    [BorelSpace (EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))]
    (hu : ‖u‖ ≤ 1) (hδ : 0 < δ) (hh : 0 < h) (hd : Decodable δ h u Q₀)
    {ζ : Measure (EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))} [IsProbabilityMeasure ζ]
    (hmean : ofFrobVec (∫ z, z ∂ζ) = Q₀)
    (hint : Integrable (fun z => ‖z‖ ^ 2) ζ) (hle : ∫ z, ‖z‖ ^ 2 ∂ζ ≤ v)
    (hN : 5 * v / (theta0 δ h / 240) ^ 2 ≤ N)
    (hp : 0 < p) (ha : 32 * Real.log (1 / p) ≤ a)
    (β : Fin a → Measure (Fin N → EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))))
    [∀ i, IsProbabilityMeasure (β i)]
    (htv : ∀ i, tvDist (β i) (Measure.pi fun _ : Fin N => ζ) ≤ 1 / 4) :
    (Measure.pi β).real
        {x | let y := (ofFrobVec (metricMedianOfMeans (theta0 δ h / 240) x)).col (.last n)
             ¬(0 < y (.last n) ∧ ‖(y (.last n))⁻¹ • zPart y - u‖ < 1 / 4)} ≤ p := by
  have hθ : 0 < theta0 δ h := pow_pos (div_pos (mul_pos (by norm_num) hδ) (by positivity)) 2
  have hv : 0 < v := by
    have hlast : 0 < (∫ z, z ∂ζ) (.last n, .last n) := by
      have h0 : 0 < Q₀ (.last n) (.last n) := lt_of_lt_of_le (by positivity) hd.1
      rwa [← hmean, ofFrobVec, Matrix.of_apply] at h0
    have hμ_pos : 0 < ‖∫ z, z ∂ζ‖ :=
      hlast.trans_le ((le_abs_self _).trans <| by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (∫ z, z ∂ζ) (.last n, .last n))
    have hL2 : MemLp (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) => z) 2 ζ :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hint
    have hcs := MeasureTheory.sq_integral_mul_le (P := ζ) (f := fun z => ‖z‖) (g := fun _ => 1)
      hint (integrable_const _) (by simpa using (hL2.integrable one_le_two).norm)
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
    exact lt_of_lt_of_le (pow_pos hμ_pos 2)
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
        (hcs.trans hle))
  have hsub : {x : Fin a → Fin N → EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) |
      let y := (ofFrobVec (metricMedianOfMeans (theta0 δ h / 240) x)).col (.last n)
      ¬(0 < y (.last n) ∧ ‖(y (.last n))⁻¹ • zPart y - u‖ < 1 / 4)} ⊆
      {x : Fin a → Fin N → EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) |
        3 * (theta0 δ h / 240) <
          dist (metricMedianOfMeans (theta0 δ h / 240) x) (∫ z, z ∂ζ)} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    by_contra hle_dist
    push Not at hle_dist
    set Q := ofFrobVec (metricMedianOfMeans (theta0 δ h / 240) x)
    have hcol_le :
        ‖(WithLp.toLp 2 (Q.col (.last n) - Q₀.col (.last n)) : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤
          theta0 δ h / 80 := by
      have hcol : Q.col (.last n) - Q₀.col (.last n) = (Q - Q₀).col (.last n) := by
        ext i
        simp [col_apply]
      rw [hcol]
      calc ‖(WithLp.toLp 2 ((Q - Q₀).col (.last n)) : EuclideanSpace ℝ (Fin (n + 1)))‖
          ≤ ‖Q - Q₀‖ := norm_col_le_frob (Q - Q₀) (.last n)
        _ = dist (metricMedianOfMeans (theta0 δ h / 240) x) (∫ z, z ∂ζ) := by
            rw [← hmean, norm_ofFrobVec_sub]
        _ ≤ theta0 δ h / 80 := by linarith
    exact hx (hd.read hu hδ hh hcol_le)
  exact (measureReal_mono hsub).trans
    (prob_metricMedian_far_le_of_tvDist hint hle hv (by positivity) hN hp ha β htv)

/-- Probabilistic Case-1 direction extraction (Paper 2, Lemma 21.5 & Proposition 21.12): if
`Q₀` is symmetric and `B`-blind on `W`, and each batch `β i` lies within `tvDist ≤ 1 / 4` of
`N ≥ 5 v / (θ₀(δ, h) / (24000 n²))²` i.i.d. draws from an unbiased Frobenius-vector estimator `ζ`
of `Q₀` with second moment `≤ v`, then across `a ≥ 32 · log (1 / p)` batches the probability that
the geometric median-of-means estimate `Q` passes the Case-1 trace/steepness test while a longest
column `v` of `J_uᵀ Q` fails `0 < ‖v‖` or `1 / (8 n)`-near-orthogonality to `W` is at most `p`. -/
theorem prob_direction_one_of_tvDist {n a N : ℕ} {δ h B v p : ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {Q₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    [MeasurableSpace (EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))]
    [BorelSpace (EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))]
    (hn : 0 < n) (hu : ‖u‖ ≤ 1) (hδ : 0 < δ) (hh : 0 < h) (hQ₀ : Q₀.IsSymm)
    (hblind : ∀ w ∈ W, ‖Q₀.toEuclideanLin ((matJ u.ofLp).toEuclideanLin w)‖ ≤ B * √Q₀.trace * ‖w‖)
    (hB_small : 3 * B * h / varpi δ ≤ 0.00091 / n ^ 2)
    {ζ : Measure (EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)))} [IsProbabilityMeasure ζ]
    (hmean : ofFrobVec (∫ z, z ∂ζ) = Q₀)
    (hint : Integrable (fun z => ‖z‖ ^ 2) ζ) (hle : ∫ z, ‖z‖ ^ 2 ∂ζ ≤ v)
    (hv : 0 < v) (hN : 5 * v / (theta0 δ h / (24000 * n ^ 2)) ^ 2 ≤ N)
    (hp : 0 < p) (ha : 32 * Real.log (1 / p) ≤ a)
    (β : Fin a → Measure (Fin N → EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1))))
    [∀ i, IsProbabilityMeasure (β i)]
    (htv : ∀ i, tvDist (β i) (Measure.pi fun _ : Fin N => ζ) ≤ 1 / 4) :
    (Measure.pi β).real
        {x | let Q := ofFrobVec (metricMedianOfMeans (theta0 δ h / (24000 * n ^ 2)) x)
             theta0 δ h / 2 ≤ Q.trace ∧ Q.trace / (50 * √n) ≤ ‖(matJ u.ofLp)ᵀ * Q‖ ∧
               ∃ j : Fin (n + 1),
                 let dir : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col j)
                 (∀ i : Fin (n + 1),
                   ‖(WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
                     ‖dir‖ ^ 2) ∧
                 ¬(0 < ‖dir‖ ∧ ∀ w ∈ W, |inner ℝ dir w| ≤ 1 / (8 * n) * ‖dir‖ * ‖w‖)} ≤ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hθ : 0 < theta0 δ h := pow_pos (div_pos (mul_pos (by norm_num) hδ) (by positivity)) 2
  set e := theta0 δ h / (24000 * n ^ 2)
  have he : 0 < e := by positivity
  have hsub : {x : Fin a → Fin N → EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) |
      let Q := ofFrobVec (metricMedianOfMeans e x)
      theta0 δ h / 2 ≤ Q.trace ∧ Q.trace / (50 * √n) ≤ ‖(matJ u.ofLp)ᵀ * Q‖ ∧
        ∃ j : Fin (n + 1),
          let dir : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col j)
          (∀ i : Fin (n + 1),
            ‖(WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
              ‖dir‖ ^ 2) ∧
          ¬(0 < ‖dir‖ ∧ ∀ w ∈ W, |inner ℝ dir w| ≤ 1 / (8 * n) * ‖dir‖ * ‖w‖)} ⊆
      {x : Fin a → Fin N → EuclideanSpace ℝ (Fin (n + 1) × Fin (n + 1)) |
        3 * e < dist (metricMedianOfMeans e x) (∫ z, z ∂ζ)} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    obtain ⟨hlarge, hsteep, j, hbest, hbad⟩ := hx
    by_contra hle_dist
    push Not at hle_dist
    have hnear : ‖ofFrobVec (metricMedianOfMeans e x) - Q₀‖ ≤ theta0 δ h / (8000 * n ^ 2) := by
      rw [← hmean, norm_ofFrobVec_sub]
      calc dist (metricMedianOfMeans e x) (∫ z, z ∂ζ) ≤ 3 * e := hle_dist
        _ = theta0 δ h / (8000 * n ^ 2) := by
            simp only [e]
            ring
    exact hbad (direction_one hn hu hδ hh hQ₀ hblind hB_small hnear hlarge hsteep hbest)
  exact (measureReal_mono hsub).trans
    (prob_metricMedian_far_le_of_tvDist hint hle hv he hN hp ha β htv)

end ProbabilisticDecoding

/-! ### 5. Concrete non-vacuity witnesses -/

/-- Concrete `n = 1` witness of `Decodable` and `Decodable.read`: the unit last-coordinate matrix
`e_{last} e_{last}ᵀ` at `u = 0, δ = 1, h = 1` is decodable and recovers `u = 0` within `< 1 / 4`
under perturbation by `0`. -/
private example :
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j => if i = Fin.last 1 ∧ j = Fin.last 1 then 1 else 0
    let y : Fin 2 → ℝ := Q.col (Fin.last 1)
    Decodable (n := 1) 1 1 0 Q ∧ 0 < y (Fin.last 1) ∧
      ‖(y (Fin.last 1))⁻¹ • zPart y - 0‖ < 1 / 4 := by
  intro Q y
  have hdec : Decodable (n := 1) 1 1 0 Q := by
    refine ⟨?_, ?_⟩
    · simp only [Q, col_apply, Matrix.of_apply, and_self, ↓reduceIte, theta0, varpi]
      norm_num
    · have hz : zPart (Q.col (Fin.last 1)) = 0 := by
        ext i
        fin_cases i
        simp [zPart, Q]
      rw [hz]
      simp [Q]
  have hread := hdec.read (by simp) one_pos one_pos (y := y) (by
    simp only [y, sub_self, WithLp.toLp_zero, norm_zero, theta0, varpi]
    positivity)
  exact ⟨hdec, hread⟩

/-- Concrete `n = 2` witness of `direction_two`: with nonzero subspace `W = ℝ ∙ e₁` and
`G = diag(1, 0)` (`δ = 1`, `B = 0`), choosing column `0` yields a nonzero vector `1 / 16`-nearly
orthogonal to `W`. -/
private example :
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single 1 (1 : ℝ)}
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (G.col 0)
    0 < ‖a‖ ∧ ∀ w ∈ W, |inner ℝ a w| ≤ 1 / (8 * (2 : ℕ)) * ‖a‖ * ‖w‖ := by
  intro G W a
  refine direction_two (n := 2) (δ := 1) (B := 0) (G₀ := G) (G := G)
    one_pos (by norm_num [varpi]) (fun w hw => ?_) (by norm_num [varpi]) ?_ (j := 0) ?_
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hzero : Gᵀ.toEuclideanLin (t • EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      ext i
      fin_cases i <;>
        simp [G, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [hzero, norm_zero, zero_mul, le_rfl]
  · simp only [G, varpi, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro i
    fin_cases i <;> simp [G]

end Cslib.Crypto.ScoreDecoder
