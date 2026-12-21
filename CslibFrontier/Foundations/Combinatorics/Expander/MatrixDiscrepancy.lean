/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteRotation
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Tactic.SumRing

/-!
# Matrix discrepancy, second singular value, and the biregular expander mixing lemma

For any finite real rectangular matrix `M : Matrix X Y ℝ`, its **doubly-centered projection**
`Cslib.MatrixDiscrepancy.centerMatrix M` (`P_L M P_R`) subtracts the column means and row means
and adds back the grand mean:

`(centerMatrix M) x y = M x y - (∑ x', M x' y) / |X| - (∑ y', M x y') / |Y| + grandMean`,
where `grandMean = (∑ x' y', M x' y') / (|X| |Y|)`.

This annihilates constant vectors on both sides (`centerMatrix_mulVec_const`,
`transpose_centerMatrix_mulVec_const`) and restricts `M` to the subspaces orthogonal to the
all-ones vectors (`sum_mul_centerMatrix_mul_eq_centered`). Its Euclidean operator norm
`‖centerMatrix M‖` is characterized variationally (`l2_opNorm_centerMatrix_le_iff`): for `σ₂ ≥ 0`,
`‖centerMatrix M‖ ≤ σ₂` holds iff `|u ⬝ᵥ (M *ᵥ v)| ≤ σ₂ ‖u‖₂ ‖v‖₂` for all mean-zero
`u : X → ℝ` and `v : Y → ℝ`.

Applying `Matrix.abs_sum_mul_le_l2_opNorm` to `centerMatrix M` yields:

* **General bilinear discrepancy bound** (`abs_sum_centerMatrix_mul_le_l2_opNorm`) and its
  variational form (`abs_sum_centerMatrix_mul_le_of_bilinear`) for arbitrary matrices—including
  signed matrices with non-constant row/column sums and rectangular matrices with `|X| ≠ |Y|`—as
  well as the sharp subset/rectangle discrepancy bound (`abs_sum_centerMatrix_sub_le_l2_opNorm`).
* **Constant row/column sum & biregular expander mixing lemma** (`abs_sum_biregular_sub_le`,
  `sq_sum_biregular_sub_le`, `abs_card_interedges_biregular_sub_le`,
  `abs_card_interedges_biregular_sub_le_mul_sqrt`), generalizing the regular expander mixing
  lemma (`Cslib.RotationMap.abs_card_interedges_sub_le`,
  `Cslib.BipartiteRotationMap.abs_card_interedges_sub_le`;
  [Hoory, Linial and Wigderson, Lemma 2.5][HooryLinialWigderson2006]) to `(c, d)`-biregular
  graphs `Cslib.Bipartite.IsBiregular G c d` [Chung1997] [AlonSpencer2016].
* **Bridge to `BipartiteRotationMap`** (`l2_opNorm_centerMatrix_biadjMatrix`): for any `D`-regular
  bipartite rotation map `B`, `‖centerMatrix (biadjMatrix B)‖ = |D| · σ₂(B)`.

## Main definitions

* `Cslib.MatrixDiscrepancy.centerMatrix`: doubly-centered projection `P_L M P_R`.
* `Cslib.MatrixDiscrepancy.bipartiteAdjMatrix`: real `0/1` biadjacency matrix of a bipartite
  relation `G : ι → κ → Prop`.
* `Cslib.MatrixDiscrepancy.biadjMatrix`: real biadjacency matrix of a `BipartiteRotationMap`,
  counting parallel edges.

## Main results

* `Cslib.MatrixDiscrepancy.centerMatrix_mulVec_const`,
  `Cslib.MatrixDiscrepancy.transpose_centerMatrix_mulVec_const`: `centerMatrix M` annihilates
  constants on both sides.
* `Cslib.MatrixDiscrepancy.sum_mul_centerMatrix_mul_eq_centered`: bilinear centering identity.
* `Cslib.MatrixDiscrepancy.l2_opNorm_centerMatrix_le_iff`: variational characterization of the
  second singular value `‖centerMatrix M‖`.
* `Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_mul_le_l2_opNorm`,
  `Cslib.MatrixDiscrepancy.abs_sum_centerMatrix_sub_le_l2_opNorm`: general bilinear and
  rectangle discrepancy bounds.
* `Cslib.MatrixDiscrepancy.abs_sum_biregular_sub_le`,
  `Cslib.MatrixDiscrepancy.sq_sum_biregular_sub_le`,
  `Cslib.MatrixDiscrepancy.abs_card_interedges_biregular_sub_le`,
  `Cslib.MatrixDiscrepancy.abs_card_interedges_biregular_sub_le_mul_sqrt`: biregular expander
  mixing lemma.
* `Cslib.MatrixDiscrepancy.l2_opNorm_centerMatrix_biadjMatrix`:
  `‖centerMatrix (biadjMatrix B)‖ = Fintype.card D * B.nontrivialSingularValue`.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [F. R. K. Chung, *Spectral Graph Theory*][Chung1997]
* [N. Alon, J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016]
-/

public section

namespace Cslib.MatrixDiscrepancy

open Finset Matrix
open scoped BigOperators

section CenterMatrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Doubly-centered projection `P_L M P_R` of a real rectangular matrix `M : Matrix X Y ℝ`,
obtained by subtracting column means and row means and adding back the grand mean. -/
@[expose] noncomputable def centerMatrix (M : Matrix X Y ℝ) : Matrix X Y ℝ :=
  let nX : ℝ := Fintype.card X
  let nY : ℝ := Fintype.card Y
  let total : ℝ := ∑ x, ∑ y, M x y
  Matrix.of fun x y =>
    M x y - (∑ x', M x' y) / nX - (∑ y', M x y') / nY + total / (nX * nY)

/-- Pointwise formula for `centerMatrix M`. -/
@[simp]
theorem centerMatrix_apply (M : Matrix X Y ℝ) (x : X) (y : Y) :
    centerMatrix M x y =
      M x y - (∑ x', M x' y) / Fintype.card X - (∑ y', M x y') / Fintype.card Y +
        (∑ x', ∑ y', M x' y') / (Fintype.card X * Fintype.card Y) :=
  rfl

private theorem sum_sub_div_card_eq_zero (f : X → ℝ) :
    ∑ x, (f x - (∑ x', f x') / Fintype.card X) = 0 := by
  simp only [← Fintype.expect_eq_sum_div_card, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_mul_expect, sub_self]

private theorem centerMatrix_transpose (M : Matrix X Y ℝ) :
    centerMatrix Mᵀ = (centerMatrix M)ᵀ := by
  ext y x
  sum_ring [centerMatrix_apply, transpose_apply]

/-- Every row of `centerMatrix M` sums to zero. -/
theorem sum_centerMatrix_row (M : Matrix X Y ℝ) (x : X) :
    ∑ y, centerMatrix M x y = 0 := by
  have h : ∑ y, centerMatrix M x y =
      ∑ y, (M x y - (∑ y', M x y') / Fintype.card Y) -
        ∑ y, ((∑ x', M x' y) / Fintype.card X -
          (∑ y', (∑ x', M x' y') / Fintype.card X) / Fintype.card Y) := by
    sum_ring [centerMatrix_apply, div_eq_mul_inv, mul_inv]
  rw [h, sum_sub_div_card_eq_zero, sum_sub_div_card_eq_zero, sub_self]

/-- Every column of `centerMatrix M` sums to zero. -/
theorem sum_centerMatrix_col (M : Matrix X Y ℝ) (y : Y) :
    ∑ x, centerMatrix M x y = 0 := by
  simpa only [centerMatrix_transpose, transpose_apply] using sum_centerMatrix_row Mᵀ y

/-- `centerMatrix M` annihilates constant column vectors on the right. -/
@[simp]
theorem centerMatrix_mulVec_const (M : Matrix X Y ℝ) (c : ℝ) :
    centerMatrix M *ᵥ (fun _ => c) = 0 := by
  ext x
  simp only [mulVec, dotProduct, Pi.zero_apply, ← sum_mul, sum_centerMatrix_row, zero_mul]

/-- `(centerMatrix M)ᵀ` annihilates constant vectors on the right (equivalently, `centerMatrix M`
annihilates constant row vectors on the left). -/
@[simp]
theorem transpose_centerMatrix_mulVec_const (M : Matrix X Y ℝ) (c : ℝ) :
    (centerMatrix M)ᵀ *ᵥ (fun _ => c) = 0 := by
  rw [← centerMatrix_transpose]
  exact centerMatrix_mulVec_const Mᵀ c

/-- Expanded 4-term discrepancy identity for `∑ x, ∑ y, f x * centerMatrix M x y * g y`. -/
theorem sum_mul_centerMatrix_mul_eq_sub (M : Matrix X Y ℝ) (f : X → ℝ) (g : Y → ℝ) :
    ∑ x, ∑ y, f x * centerMatrix M x y * g y =
      ∑ x, ∑ y, f x * M x y * g y
        - ((∑ x', f x') / Fintype.card X) * ∑ x, ∑ y, M x y * g y
        - ((∑ y', g y') / Fintype.card Y) * ∑ x, ∑ y, f x * M x y
        + ((∑ x', f x') / Fintype.card X) * ((∑ y', g y') / Fintype.card Y) *
            ∑ x, ∑ y, M x y := by
  simp only [centerMatrix_apply]
  generalize ∑ x, ∑ y, M x y = c
  sum_ring [div_eq_mul_inv, mul_inv]

/-- The bilinear form of `centerMatrix M` equals the bilinear form of `M` on centered vectors. -/
theorem sum_mul_centerMatrix_mul_eq_centered (M : Matrix X Y ℝ) (f : X → ℝ) (g : Y → ℝ) :
    ∑ x, ∑ y, f x * centerMatrix M x y * g y =
      ∑ x, ∑ y, (f x - (∑ x', f x') / Fintype.card X) * M x y *
        (g y - (∑ y', g y') / Fintype.card Y) := by
  rw [sum_mul_centerMatrix_mul_eq_sub]
  sum_ring [mul_sub, sub_mul]

/-- On mean-zero vectors, `centerMatrix M` agrees with `M` as a bilinear form. -/
theorem sum_mul_centerMatrix_mul_of_sum_eq_zero (M : Matrix X Y ℝ) {u : X → ℝ} {v : Y → ℝ}
    (hu : ∑ x, u x = 0) (hv : ∑ y, v y = 0) :
    ∑ x, ∑ y, u x * centerMatrix M x y * v y = ∑ x, ∑ y, u x * M x y * v y := by
  rw [sum_mul_centerMatrix_mul_eq_centered, hu, hv]
  simp only [zero_div, sub_zero]

private theorem sum_sub_div_card_sq_le (f : X → ℝ) :
    ∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2 ≤ ∑ x, f x ^ 2 := by
  rw [← Fintype.card_mul_expect (fun x => (f x - _) ^ 2),
    ← Fintype.card_mul_expect (fun x => f x ^ 2)]
  simp only [← Fintype.expect_eq_sum_div_card, Fintype.expect_sub_expect_sq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)

end CenterMatrix

section SecondSingularValue

variable {X Y : Type*} [Fintype X] [Fintype Y]

open scoped Matrix.Norms.L2Operator

/-- If a real matrix `M : Matrix X Y ℝ` satisfies the mean-zero bilinear bound
`∑ x, ∑ y, u x * M x y * v y ≤ σ₂ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)` for `σ₂ ≥ 0`, then
`‖centerMatrix M‖ ≤ σ₂`. -/
theorem l2_opNorm_centerMatrix_le_of_bilinear [DecidableEq Y] (M : Matrix X Y ℝ)
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂)
    (h : ∀ u : X → ℝ, ∀ v : Y → ℝ, (∑ x, u x = 0) → (∑ y, v y = 0) →
      ∑ x, ∑ y, u x * M x y * v y ≤ σ₂ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)) :
    ‖centerMatrix M‖ ≤ σ₂ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hσ₂ fun v u hv hu => ?_
  change inner ℝ (WithLp.toLp 2 (centerMatrix M *ᵥ v.ofLp)) u ≤ σ₂
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mulVec,
    mul_sum, ← mul_assoc]
  rw [sum_mul_centerMatrix_mul_eq_centered]
  refine (h _ _ (sum_sub_div_card_eq_zero u.ofLp) (sum_sub_div_card_eq_zero v.ofLp)).trans ?_
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at hu hv
  have := sum_sub_div_card_sq_le u.ofLp
  have := sum_sub_div_card_sq_le v.ofLp
  calc _ ≤ σ₂ * √(∑ x, u.ofLp x ^ 2) * √(∑ y, v.ofLp y ^ 2) := by gcongr
    _ = σ₂ := by rw [hu, hv, mul_one, mul_one]

/-- **Variational characterization of the second singular value (`‖centerMatrix M‖`)**:
for `σ₂ ≥ 0`, `‖centerMatrix M‖ ≤ σ₂` holds iff `|u ⬝ᵥ (M *ᵥ v)| ≤ σ₂ ‖u‖₂ ‖v‖₂` on all
mean-zero vectors `u : X → ℝ` and `v : Y → ℝ`. -/
theorem l2_opNorm_centerMatrix_le_iff [DecidableEq Y] (M : Matrix X Y ℝ)
    {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂) :
    ‖centerMatrix M‖ ≤ σ₂ ↔
      ∀ u : X → ℝ, ∀ v : Y → ℝ, (∑ x, u x = 0) → (∑ y, v y = 0) →
        |∑ x, ∑ y, u x * M x y * v y| ≤ σ₂ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2) := by
  refine ⟨fun hnorm u v hu hv => ?_, fun h =>
    l2_opNorm_centerMatrix_le_of_bilinear M hσ₂ fun u v hu hv =>
      (le_abs_self _).trans (h u v hu hv)⟩
  rw [← sum_mul_centerMatrix_mul_of_sum_eq_zero M hu hv]
  exact (Matrix.abs_sum_mul_le_l2_opNorm (centerMatrix M) u v).trans (by gcongr)

/-- **General bilinear discrepancy bound (2nd singular value)**: for any finite real matrix
`M : Matrix X Y ℝ` and arbitrary functions `f : X → ℝ`, `g : Y → ℝ`, the centered bilinear form
`|∑ x, ∑ y, f x * centerMatrix M x y * g y|` is at most `‖centerMatrix M‖` times the centered
`ℓ²` norms of `f` and `g`. -/
theorem abs_sum_centerMatrix_mul_le_l2_opNorm [DecidableEq Y] (M : Matrix X Y ℝ)
    (f : X → ℝ) (g : Y → ℝ) :
    |∑ x, ∑ y, f x * centerMatrix M x y * g y| ≤
      ‖centerMatrix M‖ *
        √(∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2) *
        √(∑ y, (g y - (∑ y', g y') / Fintype.card Y) ^ 2) := by
  rw [sum_mul_centerMatrix_mul_eq_centered,
    ← sum_mul_centerMatrix_mul_of_sum_eq_zero M (sum_sub_div_card_eq_zero f)
      (sum_sub_div_card_eq_zero g)]
  exact Matrix.abs_sum_mul_le_l2_opNorm (centerMatrix M) _ _

/-- **Variational bilinear discrepancy bound**: if `M : Matrix X Y ℝ` satisfies the second
singular value bound `σ₂ ≥ 0` on mean-zero vectors, then for any `f : X → ℝ` and `g : Y → ℝ`,
the expanded 4-term discrepancy is at most `σ₂` times the centered `ℓ²` norms of `f` and `g`. -/
theorem abs_sum_centerMatrix_mul_le_of_bilinear (M : Matrix X Y ℝ) {σ₂ : ℝ} (hσ₂ : 0 ≤ σ₂)
    (hspec : ∀ u : X → ℝ, ∀ v : Y → ℝ, (∑ x, u x = 0) → (∑ y, v y = 0) →
      ∑ x, ∑ y, u x * M x y * v y ≤ σ₂ * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2))
    (f : X → ℝ) (g : Y → ℝ) :
    |∑ x, ∑ y, f x * M x y * g y
        - ((∑ x', f x') / Fintype.card X) * ∑ x, ∑ y, M x y * g y
        - ((∑ y', g y') / Fintype.card Y) * ∑ x, ∑ y, f x * M x y
        + ((∑ x', f x') / Fintype.card X) * ((∑ y', g y') / Fintype.card Y) *
            ∑ x, ∑ y, M x y| ≤
      σ₂ * √(∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2) *
        √(∑ y, (g y - (∑ y', g y') / Fintype.card Y) ^ 2) := by
  classical
  rw [← sum_mul_centerMatrix_mul_eq_sub]
  have := l2_opNorm_centerMatrix_le_of_bilinear M hσ₂ hspec
  exact (abs_sum_centerMatrix_mul_le_l2_opNorm M f g).trans (by gcongr)

private theorem sum_boole_sub_div_card_sq [DecidableEq X] (U : Finset X) :
    ∑ x, ((if x ∈ U then (1 : ℝ) else 0) - (#U : ℝ) / Fintype.card X) ^ 2 =
      (#U : ℝ) * #Uᶜ / Fintype.card X := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [Subsingleton.elim U ∅]
  rw [Fintype.sum_sq_boole_mem_sub_card_div_card, card_compl, Nat.cast_sub (card_le_univ U)]
  have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

private theorem sqrt_mul_compl_div_le_sqrt [DecidableEq X] [DecidableEq Y]
    (U : Finset X) (W : Finset Y) :
    √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) / √(Fintype.card X * Fintype.card Y) ≤ √((#U : ℝ) * #W) := by
  rcases (Real.sqrt_nonneg ((Fintype.card X : ℝ) * Fintype.card Y)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact Real.sqrt_nonneg _
  rw [div_le_iff₀ hpos, ← Real.sqrt_mul (by positivity),
    show (#U : ℝ) * #Uᶜ * #W * #Wᶜ = (#U * #W) * (#Uᶜ * #Wᶜ) by ring]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_le.mpr (card_le_univ _))
      (by positivity) (by positivity)) (by positivity))

/-- **Sharp subset discrepancy bound for arbitrary matrices**: for any `M : Matrix X Y ℝ`
(including signed or unbalanced matrices) and `U : Finset X`, `W : Finset Y`, the centered
rectangle sum is bounded by `‖centerMatrix M‖ * √(|U| |Uᶜ| |W| |Wᶜ|) / √(|X| |Y|)`. -/
theorem abs_sum_centerMatrix_sub_le_l2_opNorm [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) (U : Finset X) (W : Finset Y) :
    |∑ x ∈ U, ∑ y ∈ W, M x y
        - (#U : ℝ) / Fintype.card X * ∑ x, ∑ y ∈ W, M x y
        - (#W : ℝ) / Fintype.card Y * ∑ x ∈ U, ∑ y, M x y
        + (#U : ℝ) * #W / (Fintype.card X * Fintype.card Y) * ∑ x, ∑ y, M x y| ≤
      ‖centerMatrix M‖ * √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) /
        √(Fintype.card X * Fintype.card Y) := by
  have h := abs_sum_centerMatrix_mul_le_l2_opNorm M
    (fun x => if x ∈ U then 1 else 0) (fun y => if y ∈ W then 1 else 0)
  rw [sum_mul_centerMatrix_mul_eq_sub] at h
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_boole, sum_ite_mem,
    sum_ite_irrel, sum_const_zero, filter_mem_eq_inter, univ_inter, div_mul_div_comm,
    sum_boole_sub_div_card_sq, Real.sqrt_div (by positivity : 0 ≤ (#U : ℝ) * #Uᶜ),
    Real.sqrt_div (by positivity : 0 ≤ (#W : ℝ) * #Wᶜ)] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card X : ℝ)),
    show (#U : ℝ) * #Uᶜ * #W * #Wᶜ = (#U * #Uᶜ) * (#W * #Wᶜ) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ (#U : ℝ) * #Uᶜ)]
  ring

/-- **Standard subset discrepancy bound for arbitrary matrices**, bounded by
`‖centerMatrix M‖ * √(|U| |W|)`. -/
theorem abs_sum_centerMatrix_sub_le_l2_opNorm_mul_sqrt [DecidableEq Y]
    (M : Matrix X Y ℝ) (U : Finset X) (W : Finset Y) :
    |∑ x ∈ U, ∑ y ∈ W, M x y
        - (#U : ℝ) / Fintype.card X * ∑ x, ∑ y ∈ W, M x y
        - (#W : ℝ) / Fintype.card Y * ∑ x ∈ U, ∑ y, M x y
        + (#U : ℝ) * #W / (Fintype.card X * Fintype.card Y) * ∑ x, ∑ y, M x y| ≤
      ‖centerMatrix M‖ * √((#U : ℝ) * #W) := by
  classical
  refine (abs_sum_centerMatrix_sub_le_l2_opNorm M U W).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_mul_compl_div_le_sqrt U W) (norm_nonneg _)

end SecondSingularValue

section Biregular

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Double counting for matrices with constant row sum `r` and constant column sum `c`:
`|X| * r = |Y| * c`. -/
theorem card_mul_rowSum_eq_card_mul_colSum (M : Matrix X Y ℝ) {r c : ℝ}
    (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c) :
    (Fintype.card X : ℝ) * r = Fintype.card Y * c := by
  calc (Fintype.card X : ℝ) * r = ∑ x, ∑ y, M x y := by simp [hrow]
    _ = ∑ y, ∑ x, M x y := Finset.sum_comm
    _ = Fintype.card Y * c := by simp [hcol]

/-- When `M` has constant row sum `r` and constant column sum `c`, `centerMatrix M` equals
`M x y - r / |Y|`. -/
theorem centerMatrix_eq_sub_of_row_col_sum (M : Matrix X Y ℝ) {r c : ℝ}
    (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c) (x : X) (y : Y) :
    centerMatrix M x y = M x y - r / Fintype.card Y := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨y⟩).ne'
  have hbal := card_mul_rowSum_eq_card_mul_colSum M hrow hcol
  simp only [centerMatrix_apply, hrow, hcol, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  linear_combination hbal

/-- For a matrix with constant column sum `c`, `centerMatrix M *ᵥ g` agrees with `M *ᵥ g` on every
mean-zero vector `g`. -/
theorem centerMatrix_mulVec_of_sum_eq_zero (M : Matrix X Y ℝ) {c : ℝ}
    (hcol : ∀ y, ∑ x, M x y = c) {g : Y → ℝ} (hg : ∑ y, g y = 0) :
    centerMatrix M *ᵥ g = M *ᵥ g := by
  ext x
  simp only [mulVec, dotProduct, centerMatrix_apply, hcol, sub_mul, add_mul,
    sum_sub_distrib, sum_add_distrib, ← mul_sum, hg, mul_zero, sub_zero, add_zero]

open scoped Matrix.Norms.L2Operator in
/-- **Biregular bilinear expander mixing lemma**: for any matrix `M : Matrix X Y ℝ` with constant
row sum `r` and constant column sum `c`, and any functions `f : X → ℝ`, `g : Y → ℝ`,
`|∑ x y, f x * M x y * g y - (r / |Y|) * (∑ x, f x) * (∑ y, g y)|` is at most
`‖centerMatrix M‖` times the centered `ℓ²` norms of `f` and `g`. -/
theorem abs_sum_biregular_sub_le [DecidableEq Y] (M : Matrix X Y ℝ) {r c : ℝ}
    (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c) (f : X → ℝ) (g : Y → ℝ) :
    |∑ x, ∑ y, f x * M x y * g y - (r / Fintype.card Y) * (∑ x, f x) * (∑ y, g y)| ≤
      ‖centerMatrix M‖ *
        √(∑ x, (f x - (∑ x', f x') / Fintype.card X) ^ 2) *
        √(∑ y, (g y - (∑ y', g y') / Fintype.card Y) ^ 2) := by
  rw [show ∑ x, ∑ y, f x * M x y * g y - (r / Fintype.card Y) * (∑ x, f x) * (∑ y, g y) =
      ∑ x, ∑ y, f x * centerMatrix M x y * g y by
    sum_ring [centerMatrix_eq_sub_of_row_col_sum M hrow hcol, mul_sub, sub_mul]]
  exact abs_sum_centerMatrix_mul_le_l2_opNorm M f g

open scoped Matrix.Norms.L2Operator in
/-- **Sharp squared rectangle discrepancy bound** for matrices with constant row sum `r` and
constant column sum `c` (including unbalanced biregular graphs with `|X| ≠ |Y|`). -/
theorem sq_sum_biregular_sub_le [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) {r c : ℝ} (hrow : ∀ x, ∑ y, M x y = r) (hcol : ∀ y, ∑ x, M x y = c)
    (U : Finset X) (W : Finset Y) :
    (∑ x ∈ U, ∑ y ∈ W, M x y - r * #U * #W / Fintype.card Y) ^ 2 *
        (Fintype.card X * Fintype.card Y) ≤
      ‖centerMatrix M‖ ^ 2 * ((#U : ℝ) * #Uᶜ * #W * #Wᶜ) := by
  rcases (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    positivity
  have hX : (Fintype.card X : ℝ) ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hY : (Fintype.card Y : ℝ) ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h := abs_sum_biregular_sub_le M hrow hcol
    (fun x => if x ∈ U then 1 else 0) (fun y => if y ∈ W then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_boole,
    sum_ite_mem, sum_ite_irrel, sum_const_zero, filter_mem_eq_inter, univ_inter,
    sum_boole_sub_div_card_sq] at h
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2) hpos.le
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  convert hsq using 1 <;> field_simp

/-- The real `0/1` biadjacency matrix of a decidable bipartite relation `G : ι → κ → Prop`. -/
@[expose] def bipartiteAdjMatrix {ι κ : Type*} (G : ι → κ → Prop) [∀ i j, Decidable (G i j)] :
    Matrix ι κ ℝ :=
  Matrix.of fun i j => if G i j then 1 else 0

/-- Pointwise entry of `bipartiteAdjMatrix G`. -/
@[simp]
theorem bipartiteAdjMatrix_apply {ι κ : Type*} (G : ι → κ → Prop) [∀ i j, Decidable (G i j)]
    (i : ι) (j : κ) :
    bipartiteAdjMatrix G i j = if G i j then 1 else 0 :=
  rfl

private theorem card_bipartite_interedges_eq_sum {ι κ : Type*} (G : ι → κ → Prop)
    [∀ i j, Decidable (G i j)] (U : Finset ι) (W : Finset κ) :
    (#({p ∈ U ×ˢ W | G p.1 p.2}) : ℝ) = ∑ i ∈ U, ∑ j ∈ W, bipartiteAdjMatrix G i j := by
  rw [← sum_product' (f := fun i j => bipartiteAdjMatrix G i j)]
  simp only [bipartiteAdjMatrix_apply, sum_boole]

private theorem rowSum_bipartiteAdjMatrix_of_isBiregular {ι κ : Type*} [Fintype ι] [Fintype κ]
    {G : ι → κ → Prop} [∀ i j, Decidable (G i j)] {c d : ℕ}
    (hG : Cslib.Bipartite.IsBiregular G c d) (i : ι) :
    ∑ j, bipartiteAdjMatrix G i j = c := by
  simpa [bipartiteAdjMatrix_apply, sum_boole, Finset.bipartiteAbove] using
    congrArg ((↑) : ℕ → ℝ) (hG.left i)

private theorem colSum_bipartiteAdjMatrix_of_isBiregular {ι κ : Type*} [Fintype ι] [Fintype κ]
    {G : ι → κ → Prop} [∀ i j, Decidable (G i j)] {c d : ℕ}
    (hG : Cslib.Bipartite.IsBiregular G c d) (j : κ) :
    ∑ i, bipartiteAdjMatrix G i j = d := by
  simpa [bipartiteAdjMatrix_apply, sum_boole, Finset.bipartiteBelow] using
    congrArg ((↑) : ℕ → ℝ) (hG.right j)

open scoped Matrix.Norms.L2Operator in
/-- **Biregular expander mixing lemma** (sharp complement form, generalizing
[Hoory, Linial and Wigderson, Lemma 2.5][HooryLinialWigderson2006]): for a `(c, d)`-biregular
bipartite graph `G : ι → κ → Prop` on `(|ι|, |κ|)` vertices, the number of edges between `U ⊆ ι`
and `W ⊆ κ` differs from `c |U| |W| / |κ|` by at most
`‖centerMatrix (bipartiteAdjMatrix G)‖ * √(|U| |Uᶜ| |W| |Wᶜ|) / √(|ι| |κ|)`. -/
theorem abs_card_interedges_biregular_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {G : ι → κ → Prop} [∀ i j, Decidable (G i j)] {c d : ℕ}
    (hG : Cslib.Bipartite.IsBiregular G c d) (U : Finset ι) (W : Finset κ) :
    |(#({p ∈ U ×ˢ W | G p.1 p.2}) : ℝ) - c * #U * #W / Fintype.card κ| ≤
      ‖centerMatrix (bipartiteAdjMatrix G)‖ * √((#U : ℝ) * #Uᶜ * #W * #Wᶜ) /
        √(Fintype.card ι * Fintype.card κ) := by
  rw [card_bipartite_interedges_eq_sum]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim U ∅]
  rcases isEmpty_or_nonempty κ with _ | _
  · simp [Subsingleton.elim W ∅]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    le_div_iff₀ (by positivity)]
  exact sq_sum_biregular_sub_le (bipartiteAdjMatrix G)
    (rowSum_bipartiteAdjMatrix_of_isBiregular hG)
    (colSum_bipartiteAdjMatrix_of_isBiregular hG) U W

open scoped Matrix.Norms.L2Operator in
/-- **Biregular expander mixing lemma** (standard `√(|U| |W|)` form): for a `(c, d)`-biregular
bipartite graph `G : ι → κ → Prop`,
`|e(U, W) - c |U| |W| / |κ|| ≤ ‖centerMatrix (bipartiteAdjMatrix G)‖ * √(|U| |W|)`. -/
theorem abs_card_interedges_biregular_sub_le_mul_sqrt {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {G : ι → κ → Prop} [∀ i j, Decidable (G i j)] {c d : ℕ}
    (hG : Cslib.Bipartite.IsBiregular G c d) (U : Finset ι) (W : Finset κ) :
    |(#({p ∈ U ×ˢ W | G p.1 p.2}) : ℝ) - c * #U * #W / Fintype.card κ| ≤
      ‖centerMatrix (bipartiteAdjMatrix G)‖ * √((#U : ℝ) * #W) := by
  classical
  refine (abs_card_interedges_biregular_sub_le hG U W).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_mul_compl_div_le_sqrt U W) (norm_nonneg _)

end Biregular

section BipartiteRotationBridge

variable {L R D : Type*} [Fintype D] [DecidableEq R]

/-- The real biadjacency matrix of a `D`-regular bipartite rotation map `B`, counting parallel
edges from left vertex `u` to right vertex `v`. -/
@[expose] noncomputable def biadjMatrix (B : BipartiteRotationMap L R D) : Matrix L R ℝ :=
  Matrix.of fun u v => #{i : D | B.neighborRight u i = v}

/-- Pointwise entry of `biadjMatrix B`. -/
@[simp]
theorem biadjMatrix_apply (B : BipartiteRotationMap L R D) (u : L) (v : R) :
    biadjMatrix B u v = #{i : D | B.neighborRight u i = v} :=
  rfl

/-- Every row of `biadjMatrix B` sums to `|D|`. -/
theorem rowSum_biadjMatrix [Fintype R] (B : BipartiteRotationMap L R D) (u : L) :
    ∑ v, biadjMatrix B u v = Fintype.card D := by
  simp only [biadjMatrix_apply, ← Nat.cast_sum]
  exact_mod_cast (card_eq_sum_card_fiberwise (f := B.neighborRight u) (t := univ)
    fun _ _ => mem_univ _).symm.trans card_univ

/-- Every column of `biadjMatrix B` sums to `|D|`. -/
theorem colSum_biadjMatrix [Fintype L] (B : BipartiteRotationMap L R D) (v : R) :
    ∑ u, biadjMatrix B u v = Fintype.card D := by
  simp only [biadjMatrix_apply, ← Nat.cast_sum, card_filter]
  norm_cast
  rw [← Fintype.sum_prod_type', ← card_filter, ← card_univ]
  refine card_nbij' (fun p => (B.toRight p).snd) (fun j => B.toRight.symm (v, j))
    (fun _ _ => mem_univ _) (fun j _ => by simp [BipartiteRotationMap.neighborRight])
    (fun p hp => (Equiv.symm_apply_eq B.toRight).mpr
      (Prod.ext (mem_filter.mp (mem_coe.mp hp)).right.symm rfl))
    (fun j _ => by simp)

/-- Multiplying `biadjMatrix B` by `g` equals `|D|` times `B.walkLeft g`. -/
theorem biadjMatrix_mulVec [Fintype R] (B : BipartiteRotationMap L R D) (g : R → ℝ) (u : L) :
    (biadjMatrix B *ᵥ g) u = Fintype.card D * B.walkLeft g u := by
  rw [BipartiteRotationMap.walkLeft_apply, Fintype.card_mul_expect]
  simp only [mulVec, dotProduct, biadjMatrix_apply, ← sum_boole, sum_mul, ite_mul, one_mul,
    zero_mul]
  rw [sum_comm]
  simp

open scoped Matrix.Norms.L2Operator in
/-- **Bridge to `BipartiteRotationMap`**: for any `D`-regular bipartite rotation map `B`,
the Euclidean operator norm of `centerMatrix (biadjMatrix B)` equals
`|D| * B.nontrivialSingularValue`. -/
theorem l2_opNorm_centerMatrix_biadjMatrix [Fintype L] [Fintype R]
    (B : BipartiteRotationMap L R D) :
    ‖centerMatrix (biadjMatrix B)‖ = Fintype.card D * B.nontrivialSingularValue := by
  rcases isEmpty_or_nonempty D with _ | _
  · simp [show centerMatrix (biadjMatrix B) = 0 from Matrix.ext fun _ _ => by simp]
  have hLR : Fintype.card L = Fintype.card R := B.card_left_eq_card_right
  have hDpos : (0 : ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have hsig_nn := B.nontrivialSingularValue_nonneg
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_centerMatrix_le_of_bilinear (biadjMatrix B) (by positivity) fun u v hu hv => ?_
    have hbd := B.expect_mul_walkLeft_sq_le
      (by rw [Fintype.expect_eq_sum_div_card, hu, zero_div])
      (by rw [Fintype.expect_eq_sum_div_card, hv, zero_div])
    have hsum_eq : ∑ x, ∑ y, u x * biadjMatrix B x y * v y =
        Fintype.card L * Fintype.card D * 𝔼 x, u x * B.walkLeft v x := by
      have hrow (x) : ∑ y, biadjMatrix B x y * v y = Fintype.card D * B.walkLeft v x :=
        biadjMatrix_mulVec B v x
      simp only [mul_assoc, ← mul_sum, hrow]
      simp only [mul_left_comm (u _), ← mul_sum, ← Fintype.card_mul_expect]
      ring
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsum_eq]
    simp only [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [← Fintype.card_mul_expect, ← hLR]
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)
  · rw [← le_div_iff₀' hDpos]
    refine (B.nontrivialSingularValue_le_iff (by positivity)).mpr fun g hg => ?_
    rcases isEmpty_or_nonempty R with _ | _
    · have : IsEmpty L := Fintype.card_eq_zero_iff.mp (hLR.trans Fintype.card_eq_zero)
      simp
    have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    have hg0 : ∑ y, g y = 0 := by simpa [Fintype.expect_eq_sum_div_card, hRpos.ne'] using hg
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.l2_opNorm_mulVec (centerMatrix (biadjMatrix B)) (WithLp.toLp 2 g)) 2
    simp only [centerMatrix_mulVec_of_sum_eq_zero _ (colSum_biadjMatrix B) hg0,
      funext (biadjMatrix_mulVec B g), mul_pow, EuclideanSpace.real_norm_sq_eq, ← mul_sum,
      ← Fintype.card_mul_expect, hLR] at hsq
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hDpos)]
    exact le_of_mul_le_mul_left (by linarith) hRpos

end BipartiteRotationBridge

end Cslib.MatrixDiscrepancy
