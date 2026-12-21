/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Grothendieck
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rank
import CslibFrontier.Computability.Communication.DirectProductDiscrepancy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Spectral, `γ₂`-Rank, and Universal Discrepancy Lower Bounds

This module establishes the real spectral and factorization-norm lower bounds on discrepancy
for low-rank Boolean matrices:

1. **Real singular value decomposition** (`RealSVD`, `realSVD`): extracts positive singular values,
   unit left/right singular vectors, bilinear evaluation, Frobenius identity, and the nuclear-norm
   Cauchy–Schwarz bound from the spectral theorem on `M * Mᵀ`.
2. **Spectral and `γ₂`/margin rank bounds** (`card_mul_card_le_rank_mul_l2_opNorm_sq`,
   `gamma2Norm_le_sqrt_rank`, `marginComplexity_le_sqrt_rank`): proves
   `|X| * |Y| ≤ rank (signMatrix ℝ f) * ‖signMatrix ℝ f‖²` and `γ₂(A) ≤ √(rank A)` for real
   matrices with entries in `[-1, 1]` (after [LinialShraibman2009]).
3. **Universal discrepancy lower bounds and 2-bit weak-advantage protocol**
   (`one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy`,
   `one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy`,
   `exists_heavy_biased_rectangle_of_discrepancy`, `exists_heavy_biased_rectangle_of_rank`,
   `PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank`): combines `mc(f) ≤ √(rank M_±)` with
   Grothendieck's inequality and Yao's minimax principle to extract a `c`-heavy biased rectangle
   and a 2-bit public-coin protocol with advantage `(16 * √(r + 1))⁻¹`.

## Implementation notes

* `RealSVD` packages the positive singular values and singular vectors of a real matrix `M` as a
  named-field structure, constructed once via `realSVD` and shared by `gamma2Norm_le_sqrt_rank`,
  `card_mul_card_le_rank_mul_l2_opNorm_sq`, and the Gaussian rounding submodule.
* `gamma2Norm_le_sqrt_rank` combines SDP duality (`exists_gamma2Dual_le_one_lt_abs_sum`,
  `exists_posSemidef_of_gamma2Dual_le`) with diagonal rescaling, nuclear-norm duality on `realSVD`,
  and an AM–GM Frobenius bound.

## Main definitions

* `Cslib.Communication.RealSVD`, `Cslib.Communication.realSVD`: real singular value decomposition
  of a finite matrix via `M * Mᵀ`.

## Main results

* `Cslib.Communication.card_mul_card_le_rank_mul_l2_opNorm_sq`
* `Cslib.Communication.gamma2Norm_le_sqrt_rank`
* `Cslib.Communication.marginComplexity_le_sqrt_rank`
* `Cslib.Communication.one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy`
* `Cslib.Communication.one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy`
* `Cslib.Communication.exists_heavy_biased_rectangle_of_discrepancy`
* `Cslib.Communication.exists_heavy_biased_rectangle_of_rank`
* `Cslib.Communication.PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank`

## References

* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/

public section

namespace Cslib.Communication

open Finset BitString Probability
open Cslib.ForMathlib.Matrix (krivineConstant krivineConstant_eq krivineConstant_pos)
open scoped BigOperators Matrix RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Real singular value decomposition -/

section RealSVD

/-- A real singular value decomposition of `M : Matrix X Y ℝ` indexed by the `Finset X` of
strictly positive singular values, together with its Frobenius and Cauchy–Schwarz bounds. -/
structure RealSVD {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) where
  /-- Index set of strictly positive singular values. -/
  indices : Finset X
  /-- Singular values `σ k`. -/
  singularValue : X → ℝ
  /-- Left singular vectors `u k : X → ℝ`. -/
  leftVec : X → X → ℝ
  /-- Right singular vectors `v k : Y → ℝ`. -/
  rightVec : X → Y → ℝ
  /-- Number of positive singular values equals `M.rank`. -/
  card_indices : #indices = M.rank
  /-- Every retained singular value is strictly positive. -/
  singularValue_pos : ∀ k ∈ indices, 0 < singularValue k
  /-- Left singular vectors have unit Euclidean norm. -/
  leftVec_norm_sq : ∀ k ∈ indices, ∑ x, leftVec k x ^ 2 = 1
  /-- Right singular vectors have unit Euclidean norm. -/
  rightVec_norm_sq : ∀ k ∈ indices, ∑ y, rightVec k y ^ 2 = 1
  /-- Entrywise reconstruction `M x y = ∑ k ∈ indices, σ k * u k x * v k y`. -/
  reconstruct : ∀ x y, M x y = ∑ k ∈ indices, singularValue k * leftVec k x * rightVec k y
  /-- Bilinear evaluation `u_kᵀ M v_k = σ_k`. -/
  bilinear_eq : ∀ k ∈ indices, ∑ x, ∑ y, leftVec k x * M x y * rightVec k y = singularValue k
  /-- Frobenius identity `∑ k ∈ indices, σ_k² = ∑_{x, y} M_{x,y}²`. -/
  sum_sq_eq_frob : ∑ k ∈ indices, singularValue k ^ 2 = ∑ x, ∑ y, M x y ^ 2
  /-- Cauchy–Schwarz nuclear-norm bound `(∑ k ∈ indices, σ_k)² ≤ rank M * ‖M‖_F²`. -/
  sq_sum_le_rank_mul_frob :
    (∑ k ∈ indices, singularValue k) ^ 2 ≤ (M.rank : ℝ) * ∑ x, ∑ y, M x y ^ 2

/-- Existence of a real SVD via the spectral theorem on `M * Mᵀ`. -/
private theorem nonempty_realSVD {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) : Nonempty (RealSVD M) := by
  classical
  have hG_psd : (M * Mᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose M
  let hG := hG_psd.isHermitian
  let ev := hG.eigenvalues
  have hev_nonneg : ∀ k, 0 ≤ ev k := hG_psd.eigenvalues_nonneg
  let P : Finset X := Finset.univ.filter fun k => 0 < ev k
  let u : X → X → ℝ := fun k x => (hG.eigenvectorBasis k : EuclideanSpace ℝ X) x
  let σ : X → ℝ := fun k => √(ev k)
  let v : X → Y → ℝ := fun k => (σ k)⁻¹ • (Mᵀ *ᵥ u k)
  have hu_norm (k : X) : ∑ x, u k x ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hG.eigenvectorBasis.orthonormal.1 k, one_pow]
  have hMTu_sq (k : X) : ∑ y, (Mᵀ *ᵥ u k) y ^ 2 = ev k := by
    have heig : (M * Mᵀ) *ᵥ u k = ev k • u k := by simpa [u, ev] using hG.mulVec_eigenvectorBasis k
    simpa only [dotProduct, ← sq, hu_norm, mul_one] using
      (by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, heig,
        smul_dotProduct, smul_eq_mul] :
        (Mᵀ *ᵥ u k) ⬝ᵥ (Mᵀ *ᵥ u k) = ev k * (u k ⬝ᵥ u k))
  have hP_card : #P = M.rank := by
    rw [show P = Finset.univ.filter fun k => ev k ≠ 0 from Finset.filter_congr fun k _ =>
        ⟨ne_of_gt, fun h => lt_of_le_of_ne (hev_nonneg k) h.symm⟩,
      ← Fintype.card_subtype, ← hG.rank_eq_card_non_zero_eigs,
      show M * Mᵀ = Mᵀᵀ * Mᵀ by simp, Matrix.rank_transpose_mul_self, Matrix.rank_transpose]
  have htrace : ∑ k ∈ P, σ k ^ 2 = ∑ x, ∑ y, M x y ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hev_nonneg k),
      Finset.sum_subset (Finset.subset_univ P) fun k _ hk =>
        le_antisymm (by simpa [P] using hk) (hev_nonneg k),
      ← show (M * Mᵀ).trace = ∑ k, ev k by simpa [ev] using hG.trace_eq_sum_eigenvalues]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  refine ⟨⟨P, σ, u, v, hP_card, fun k hk => Real.sqrt_pos.mpr (Finset.mem_filter.mp hk).2,
    fun k _ => hu_norm k, fun k hk => ?_, fun x y => ?_, fun k hk => ?_, htrace, by
      simpa only [hP_card, htrace] using sq_sum_le_card_mul_sum_sq (s := P) (f := σ)⟩⟩
  · have hpos : 0 < ev k := (Finset.mem_filter.mp hk).2
    simp only [v, σ, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, ← Finset.mul_sum,
      hMTu_sq k, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [show M x y = ∑ k, (Mᵀ *ᵥ u k) y * u k x by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, u] using
          congrArg (fun w : EuclideanSpace ℝ X => w x)
            (hG.eigenvectorBasis.sum_repr' (WithLp.toLp 2 (M.col y))).symm,
      ← Finset.sum_subset (Finset.subset_univ P) fun k _ hk => mul_eq_zero_of_left
        (sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          ((hMTu_sq k).trans (le_antisymm (by simpa [P] using hk) (hev_nonneg k))) y
            (Finset.mem_univ y)) _]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [v, σ, Pi.smul_apply, smul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr (Finset.mem_filter.mp hk).2).ne']
  · have hpos : 0 < ev k := (Finset.mem_filter.mp hk).2
    have h1 (y : Y) : (Mᵀ *ᵥ u k) y ^ 2 = (∑ x, M x y * u k x) * (Mᵀ *ᵥ u k) y := sq _
    rw [show ∑ x, ∑ y, u k x * M x y * v k y = (σ k)⁻¹ * ∑ y, (Mᵀ *ᵥ u k) y ^ 2 by
        sum_ring [h1, v, Pi.smul_apply, smul_eq_mul],
      hMTu_sq k, ← Real.sq_sqrt hpos.le, sq, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hpos).ne']

/-- Canonical real singular value decomposition of a finite matrix `M : Matrix X Y ℝ`. -/
noncomputable def realSVD {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : RealSVD M :=
  Classical.choice (nonempty_realSVD M)

end RealSVD

/-! ### Spectral, `γ₂`-rank, and universal discrepancy lower bounds -/

section SpectralDiscrepancy

variable {X Y : Type*}

/-- **Spectral lower bound on the sign matrix**: the Frobenius energy `|X| * |Y|` of a `±1`
sign matrix is at most its rank times the square of its Euclidean operator norm. -/
theorem card_mul_card_le_rank_mul_l2_opNorm_sq
    [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y → Bool) :
    ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
      ((signMatrix ℝ f).rank : ℝ) * ‖signMatrix ℝ f‖ ^ 2 := by
  let svd := realSVD (signMatrix ℝ f)
  calc ((Fintype.card X * Fintype.card Y : ℕ) : ℝ)
      = ∑ x : X, ∑ y : Y, (signMatrix ℝ f x y) ^ 2 := by
          have hsq (x : X) (y : Y) : (signMatrix ℝ f x y) ^ 2 = 1 := by
            cases hf : f x y <;> simp [hf]
          simp only [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_mul]
    _ = ∑ k ∈ svd.indices, svd.singularValue k ^ 2 := svd.sum_sq_eq_frob.symm
    _ ≤ ∑ _k ∈ svd.indices, ‖signMatrix ℝ f‖ ^ 2 := Finset.sum_le_sum fun k hk =>
          pow_le_pow_left₀ (svd.singularValue_pos k hk).le (by
            simpa only [svd.bilinear_eq k hk, abs_of_pos (svd.singularValue_pos k hk),
              svd.leftVec_norm_sq k hk, svd.rightVec_norm_sq k hk, Real.sqrt_one, mul_one] using
              Matrix.abs_sum_mul_le_l2_opNorm (signMatrix ℝ f) (svd.leftVec k) (svd.rightVec k)) 2
    _ = ((signMatrix ℝ f).rank : ℝ) * ‖signMatrix ℝ f‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, svd.card_indices]

/-- **Rank upper bound on the factorization norm `γ₂`** (after [LinialShraibman2009]): every
finite real matrix `A` with entries in `[-1, 1]` satisfies `γ₂(A) ≤ √(rank A)`. -/
theorem gamma2Norm_le_sqrt_rank [Finite X] [Finite Y]
    (A : Matrix X Y ℝ) (hA : ∀ x y, |A x y| ≤ 1) :
    gamma2Norm A ≤ √(A.rank : ℝ) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  set r := A.rank
  by_cases hr0 : r = 0
  · rw [Matrix.rank_eq_zero_iff.mp hr0, gamma2Norm_zero]
    exact Real.sqrt_nonneg _
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
  by_contra hlt
  push Not at hlt
  obtain ⟨W, hW_le, hW_sum⟩ := exists_gamma2Dual_le_one_lt_abs_sum A hlt
  obtain ⟨p, q, hp0, hq0, hpq_sum, hG_psd⟩ := exists_posSemidef_of_gamma2Dual_le W hW_le
  set N : ℝ := Fintype.card X + Fintype.card Y + 1
  set ε : ℝ := (|∑ x : X, ∑ y : Y, A x y * W x y| - √(r : ℝ)) / (N * √(r : ℝ))
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  let p' : X → ℝ := fun x => p x + ε
  let q' : Y → ℝ := fun y => q y + ε
  have hp'_pos (x : X) : 0 < p' x := by linarith [hp0 x]
  have hq'_pos (y : Y) : 0 < q' y := by linarith [hq0 y]
  let B : Matrix X Y ℝ := Matrix.of fun x y => √(p' x) * A x y * √(q' y)
  let C : Matrix X Y ℝ := Matrix.of fun x y => (√(p' x))⁻¹ * W x y * (√(q' y))⁻¹
  have hB_rank : B.rank ≤ r :=
    (show B = Matrix.diagonal (fun x => √(p' x)) * A * Matrix.diagonal (fun y => √(q' y)) from
      Matrix.ext fun x y => by simp only [B, Matrix.of_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul]) ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  let svd := realSVD B
  have hC_unit (k : X) (hk : k ∈ svd.indices) :
      |∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y| ≤ 1 := by
    have hdiag (d w : ℝ) (hd : 0 ≤ d) : d * ((√(d + ε))⁻¹ * w) ^ 2 ≤ w ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith), ← mul_assoc, ← div_eq_mul_inv]
      exact mul_le_of_le_one_left (sq_nonneg w) ((div_le_one (by linarith)).mpr (by linarith))
    have heval (s : ℝ) (hs : s ^ 2 = 1) :
        2 * s * ∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y ≤ 2 := by
      have hquad : 0 ≤ (∑ x : X, p x * ((√(p' x))⁻¹ * svd.leftVec k x) ^ 2) +
          (∑ y : Y, q y * ((√(q' y))⁻¹ * svd.rightVec k y) ^ 2) -
          2 * s * ∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y := by
        refine ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hG_psd).2 <|
          Sum.elim (fun x => (√(p' x))⁻¹ * svd.leftVec k x)
            (fun y => s * (√(q' y))⁻¹ * svd.rightVec k y)).trans_eq ?_
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
          Matrix.neg_apply, Matrix.transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, C, Matrix.of_apply]
        have hs' (a b c : ℝ) : s * a * b * (c * (s * a * b)) = c * (a * b) ^ 2 := by
          linear_combination c * a ^ 2 * b ^ 2 * hs
        sum_ring [hs']
      linarith [(Finset.sum_le_sum fun x _ => hdiag (p x) (svd.leftVec k x) (hp0 x)).trans_eq
          (svd.leftVec_norm_sq k hk),
        (Finset.sum_le_sum fun y _ => hdiag (q y) (svd.rightVec k y) (hq0 y)).trans_eq
          (svd.rightVec_norm_sq k hk)]
    exact abs_le.mpr ⟨by linarith [heval (-1) (by norm_num)], by linarith [heval 1 (by norm_num)]⟩
  set M : ℝ := 1 + (Fintype.card X + Fintype.card Y) * ε / 2
  have hB_frob : ∑ x : X, ∑ y : Y, B x y ^ 2 ≤ M ^ 2 := by
    have h1 : ∑ x : X, ∑ y : Y, B x y ^ 2 ≤ (∑ x : X, p' x) * (∑ y : Y, q' y) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      simp only [B, Matrix.of_apply, mul_pow, Real.sq_sqrt (hp'_pos x).le,
        Real.sq_sqrt (hq'_pos y).le]
      rw [mul_right_comm]
      exact mul_le_of_le_one_right (mul_pos (hp'_pos x) (hq'_pos y)).le
        (by nlinarith [abs_le.mp (hA x y)])
    have hsum' : (∑ x : X, p' x) + (∑ y : Y, q' y) ≤ 2 * M := by
      simp only [p', q', sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, M]
      linarith
    nlinarith [sq_nonneg (∑ x : X, p' x - ∑ y : Y, q' y),
      Finset.sum_nonneg (s := Finset.univ) fun x _ => (hp'_pos x).le,
      Finset.sum_nonneg (s := Finset.univ) fun y _ => (hq'_pos y).le]
  have hbound : |∑ x : X, ∑ y : Y, A x y * W x y| ≤ √(r : ℝ) * M := calc
    |∑ x : X, ∑ y : Y, A x y * W x y|
        = |∑ k ∈ svd.indices, svd.singularValue k *
            ∑ x : X, ∑ y : Y, svd.leftVec k x * C x y * svd.rightVec k y| := congrArg abs <| by
          rw [show ∑ x : X, ∑ y : Y, A x y * W x y = ∑ x : X, ∑ y : Y, B x y * C x y from
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              simp only [B, C, Matrix.of_apply]
              field_simp [(Real.sqrt_pos.mpr (hp'_pos x)).ne', (Real.sqrt_pos.mpr (hq'_pos y)).ne']]
          sum_ring [svd.reconstruct]
    _ ≤ ∑ k ∈ svd.indices, svd.singularValue k := (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun k hk => by
            rw [abs_mul, abs_of_pos (svd.singularValue_pos k hk)]
            exact mul_le_of_le_one_right (svd.singularValue_pos k hk).le (hC_unit k hk)
    _ ≤ √((r : ℝ) * M ^ 2) := (Real.le_sqrt_of_sq_le svd.sq_sum_le_rank_mul_frob).trans <| by gcongr
    _ = √(r : ℝ) * M := by rw [Real.sqrt_mul hr_pos.le, Real.sqrt_sq (by positivity)]
  have hNε : N * √(r : ℝ) * ε = |∑ x : X, ∑ y : Y, A x y * W x y| - √(r : ℝ) :=
    mul_div_cancel₀ _ (by positivity)
  dsimp only [M, N] at hbound hNε
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X), Nat.cast_nonneg (α := ℝ) (Fintype.card Y)]

/-- **Rank upper bound on margin complexity**: every finite Boolean function `f` satisfies
`mc(f) ≤ √(rank (signMatrix ℝ f))`. -/
theorem marginComplexity_le_sqrt_rank [Finite X] [Finite Y] (f : X → Y → Bool) :
    marginComplexity f ≤ √((signMatrix ℝ f).rank : ℝ) :=
  marginComplexity_le_gamma2Norm_signMatrix.trans
    (gamma2Norm_le_sqrt_rank (signMatrix ℝ f) fun x y => by
      simp only [signMatrix_apply]
      cases f x y <;> norm_num)

/-- Elementary numeric bound: Krivine's constant satisfies `krivineConstant < 2`. -/
private theorem krivineConstant_lt_two : krivineConstant < 2 := by
  have hexp : Real.exp 4 < (1 + √2) ^ 5 := calc
    Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one]
    _ < (2.72 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (by positivity) (by norm_num)
    _ < (2.4 : ℝ) ^ 5 := by norm_num
    _ < (1 + √2) ^ 5 := pow_lt_pow_left₀
          (by linarith [Real.lt_sqrt_of_sq_lt (show (1.4 : ℝ) ^ 2 < 2 by norm_num)])
          (by norm_num) (by norm_num)
  have hlog : (4 : ℝ) < 5 * Real.log (1 + √2) := by
    simpa [Real.log_exp, Real.log_pow] using Real.log_lt_log (Real.exp_pos 4) hexp
  rw [krivineConstant_eq, div_lt_iff₀ (by linarith)]
  linarith [Real.pi_lt_d2]

/-- **Universal discrepancy lower bound for low-rank Boolean matrices**: for every finite Boolean
function `f` and every probability distribution `ν` on `X × Y`,
`1 ≤ 4 * K_Kriv * √(rank (signMatrix ℝ f)) * disc_ν(f)`. -/
theorem one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy
    [Finite X] [Finite Y] (f : X → Y → Bool) (ν : PMF (X × Y)) :
    1 ≤ 4 * krivineConstant * √((signMatrix ℝ f).rank : ℝ) * discrepancy ν f :=
  (one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy ν f).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (marginComplexity_le_sqrt_rank f)
        (by linarith [krivineConstant_pos])) discrepancy_nonneg

/-- **Explicit rational-constant universal discrepancy lower bound**: for every finite Boolean
function `f` and every distribution `ν` on `X × Y`,
`1 ≤ 8 * √(rank (communicationMatrix ℝ f) + 1) * disc_ν(f)`. -/
theorem one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy
    [Finite X] [Finite Y] (f : X → Y → Bool) (ν : PMF (X × Y)) :
    1 ≤ 8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ) * discrepancy ν f :=
  (one_le_four_mul_krivineConstant_mul_sqrt_rank_mul_discrepancy f ν).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith [krivineConstant_lt_two])
        (Real.sqrt_le_sqrt (by exact_mod_cast rank_signMatrix_le (R := ℝ) f))
        (Real.sqrt_nonneg _) (by norm_num)) discrepancy_nonneg

/-- **`c`-heavy biased rectangle from uniform discrepancy**: if the uniform discrepancy of `f`
is at least `c`, there is a rectangle `A × B` and color `b` with area at least `c * |X| * |Y|`
and signed `b`-advantage at least `c * |X| * |Y|`. -/
theorem exists_heavy_biased_rectangle_of_discrepancy
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) {c : ℝ}
    (hdisc : c ≤ discrepancy (PMF.uniformOfFintype (X × Y)) f) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ) ∧
      c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) := by
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy (PMF.uniformOfFintype (X × Y)) f
  have hNpos : (0 : ℝ) < ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  set Ssum : ℝ := ∑ q ∈ A ×ˢ B, signVal (f q.1 q.2)
  have hS_ge : c * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ |Ssum| := by
    refine (mul_le_mul_of_nonneg_right hdisc hNpos.le).trans_eq ?_
    rw [← hAB, show Ssum = ∑ x ∈ A, ∑ y ∈ B, signVal (f x y) from Finset.sum_product ..]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, ← Finset.mul_sum, abs_mul, abs_inv, abs_of_pos hNpos, mul_right_comm,
      inv_mul_cancel₀ hNpos.ne', one_mul]
  let b : Bool := decide (Ssum < 0)
  refine ⟨A, B, b, hS_ge.trans <| (Finset.abs_sum_le_sum_abs _ _).trans_eq <| by
      simp only [abs_signVal, Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one],
    hS_ge.trans_eq ?_⟩
  have hdiff : ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
      ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) = signVal b * Ssum := by
    rw [Finset.mul_sum]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by cases f q.1 q.2 <;> cases b <;> norm_num [signVal]
  rw [hdiff]
  rcases lt_or_ge Ssum 0 with hneg | hnn
  · simp [b, hneg, signVal, abs_of_neg hneg]
  · simp [b, not_lt.mpr hnn, signVal, abs_of_nonneg hnn]

/-- **Unconditional `c`-heavy biased rectangle from real rank**: every finite nonempty Boolean
matrix of real rank `r` contains a rectangle `A × B` and color `b` of area and signed advantage
at least `|X| * |Y| / (8 * √(r + 1))`. -/
theorem exists_heavy_biased_rectangle_of_rank
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ *
          ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ ((#A * #B : ℕ) : ℝ) ∧
      (8 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ *
          ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 = b) : ℕ) : ℝ) -
        ((#((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) : ℕ) : ℝ) :=
  exists_heavy_biased_rectangle_of_discrepancy f <|
    (inv_le_iff_one_le_mul₀' (by positivity)).mpr
      (one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy f (PMF.uniformOfFintype (X × Y)))

/-- **2-bit weak-advantage public-coin protocol from real rank**: combining the universal
discrepancy lower bound with Yao's minimax principle yields a 2-bit public-coin protocol computing
any finite Boolean function `f` with error at most `1 / 2 - (16 * √(rank M_f + 1))⁻¹`. -/
theorem PublicCoin.ecomplexityFun_weak_advantage_le_two_of_rank
    [Finite X] [Finite Y] (f : X → Y → Bool) :
    PublicCoin.ecomplexityFun
      (1 / 2 - (16 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹) f ≤ 2 := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine PublicCoin.ecomplexity_le_of_forall_distributionalComplexity_le fun ν _ => ?_
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy ν f
  let w : X × Y → ℝ := fun q => (ν q).toReal * signVal (f q.1 q.2)
  set S_in : ℝ := ∑ q ∈ A ×ˢ B, w q
  set S_out : ℝ := ∑ q ∈ (A ×ˢ B)ᶜ, w q
  let p : Protocol X Y Bool :=
    Protocol.alice (fun x => decide (x ∈ A))
      (Protocol.output (decide (S_out < 0)))
      (Protocol.bob (fun y => decide (y ∈ B))
        (Protocol.output (decide (S_out < 0))) (Protocol.output (decide (S_in < 0))))
  have hrun (x : X) (y : Y) :
      p.run x y = if (x, y) ∈ A ×ˢ B then decide (S_in < 0) else decide (S_out < 0) := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [p, hx, hy]
  have hsign (z : ℝ) : signVal (decide (z < 0)) * z = |z| := by
    rcases lt_or_ge z 0 with hz | hz
    · simp [hz, signVal, abs_of_neg hz]
    · simp [not_lt.mpr hz, signVal, abs_of_nonneg hz]
  have hsplit : ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (f x y) * signVal (p.run x y) =
      |S_in| + |S_out| := by
    rw [← hsign S_in, ← hsign S_out, ← Fintype.sum_prod_type',
      ← Finset.sum_add_sum_compl (A ×ˢ B), Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun q hq => by simp only [hrun, hq, ↓reduceIte, w, mul_comm]
    · exact Finset.sum_congr rfl fun q hq => by
        simp only [hrun, Finset.mem_compl.mp hq, ↓reduceIte, w, mul_comm]
  have hdisc_lb : 2 * (16 * √(((communicationMatrix ℝ f).rank + 1 : ℕ) : ℝ))⁻¹ ≤ |S_in| := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity),
      show |S_in| = discrepancy ν f by simpa only [S_in, w, Finset.sum_product] using hAB]
    linarith [one_le_eight_mul_sqrt_rank_add_one_mul_discrepancy f ν]
  refine (Protocol.distributionalComplexity_le_depth (p := p) ?_).trans (by simp [p])
  linarith [p.sum_mul_signVal_eq ν f, abs_nonneg S_out]

end SpectralDiscrepancy

end Cslib.Communication
