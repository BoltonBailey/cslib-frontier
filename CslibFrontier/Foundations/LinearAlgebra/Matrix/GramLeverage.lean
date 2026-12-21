/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

import CslibFrontier.Foundations.LinearAlgebra.Matrix.IsotropicPosition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Gram Matrices and Leverage Scores

Unified weighted feature Gram-matrix and leverage-score API over arbitrary finite coordinate
types `ι` and finite sample spaces `X`:

* `Matrix.gramMatrix`: weighted Gram matrix `∑ x, μ x • vecMulVec (φ x) (φ x)`.
* `Matrix.leverageScore`: unweighted leverage score `φ x ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ φ x)`.
* `Matrix.weightedLeverage`: weighted leverage score `w x * leverageScore φ w x`.

## Main results

* `Matrix.gramMatrix_isHermitian`, `Matrix.gramMatrix_posSemidef`,
  `Matrix.gramMatrix_posDef_of_spanning`, `Matrix.dotProduct_gramMatrix_mulVec`,
  `Matrix.trace_mul_gramMatrix`, `Matrix.continuous_gramMatrix`, `Matrix.gramMatrix_mulVec`:
  algebraic, positivity, trace, continuity, and `GL(ι, ℝ)` transformation laws for `gramMatrix`.
* `Matrix.sq_dotProduct_le_leverageScore_mul`: pointwise leverage Cauchy–Schwarz inequality.
* `Matrix.sum_mul_leverageScore_eq_card`, `Matrix.sum_weightedLeverage_eq_card`: exact Foster /
  trace-leverage identity `∑ x, μ x * leverageScore φ μ x = Fintype.card ι`.
* `Matrix.sum_filter_ge_le_div_of_leverageScore`: Markov trace-leverage tail bound.
* `Matrix.leverageScore_convexComb_le`: monotonicity under positive-weight `ε`-smoothing.
* `Matrix.weightedLeverage_le_one`, `Matrix.weightedLeverage_mulVec`: upper bound `τ_x ≤ 1` and
  `GL(ι, ℝ)` invariance of weighted leverage scores.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

public section

namespace Matrix

open Cslib.ForMathlib.Matrix (posDef_sum_smul_vecMulVec dotProduct_sum_smul_vecMulVec_mulVec)

variable {X ι : Type*}

/-- Trace of `M * (u uᵀ)` equals the quadratic form `u ⬝ᵥ M *ᵥ u`. -/
theorem trace_mul_vecMulVec_self [Fintype ι] (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    (M * vecMulVec u u).trace = u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- Quadratic-form invariance under invertible congruence `T⁻¹ᵀ * M * T⁻¹`. -/
theorem dotProduct_invTranspose_mul_mul_inv_mulVec [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsUnit T.det) (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    (T *ᵥ u) ⬝ᵥ ((T⁻¹ᵀ * M * T⁻¹) *ᵥ (T *ᵥ u)) = u ⬝ᵥ (M *ᵥ u) := by
  have hTinv : T⁻¹ * T = 1 := nonsing_inv_mul T hT
  calc (T *ᵥ u) ⬝ᵥ ((T⁻¹ᵀ * M * T⁻¹) *ᵥ (T *ᵥ u))
      = (T *ᵥ u) ⬝ᵥ (((T⁻¹ᵀ * M * T⁻¹) * T) *ᵥ u) := by rw [mulVec_mulVec]
    _ = (T *ᵥ u) ⬝ᵥ (T⁻¹ᵀ *ᵥ (M *ᵥ u)) := by
        rw [Matrix.mul_assoc (T⁻¹ᵀ * M), hTinv, Matrix.mul_one, ← mulVec_mulVec]
    _ = (T⁻¹ *ᵥ (T *ᵥ u)) ⬝ᵥ (M *ᵥ u) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    _ = u ⬝ᵥ (M *ᵥ u) := by rw [mulVec_mulVec, hTinv, one_mulVec]

section GramLeverage

variable [Fintype X]

/-- Weighted feature Gram matrix `∑ x, μ x • φ(x) φ(x)ᵀ` over a coordinate type `ι`. -/
@[expose] noncomputable def gramMatrix (φ : X → ι → ℝ) (μ : X → ℝ) : Matrix ι ι ℝ :=
  ∑ x : X, μ x • vecMulVec (φ x) (φ x)

/-- Unweighted leverage score `φ(x)ᵀ G(μ)⁻¹ φ(x)` at `x : X`. -/
@[expose] noncomputable def leverageScore [Fintype ι] [DecidableEq ι]
    (φ : X → ι → ℝ) (μ : X → ℝ) (x : X) : ℝ :=
  φ x ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ φ x)

/-- Weighted leverage score `w x * leverageScore φ w x`. -/
@[expose] noncomputable def weightedLeverage [Fintype ι] [DecidableEq ι]
    (φ : X → ι → ℝ) (w : X → ℝ) (x : X) : ℝ :=
  w x * leverageScore φ w x

theorem gramMatrix_apply (φ : X → ι → ℝ) (μ : X → ℝ) (i j : ι) :
    gramMatrix φ μ i j = ∑ x : X, μ x * φ x i * φ x j := by
  simp only [gramMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    mul_assoc]

theorem gramMatrix_isHermitian (φ : X → ι → ℝ) (μ : X → ℝ) :
    (gramMatrix φ μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrix_apply]
  exact sum_congr rfl fun x _ => by ring

theorem gramMatrix_posSemidef (φ : X → ι → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    (gramMatrix φ μ).PosSemidef := by
  refine posSemidef_sum Finset.univ fun x _ => ?_
  simpa using (posSemidef_vecMulVec_self_star (φ x)).smul (hμ x)

theorem gramMatrix_posDef_of_spanning [Fintype ι] (φ : X → ι → ℝ) {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    (hspan : ∀ v : ι → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0) :
    (gramMatrix φ μ).PosDef :=
  posDef_sum_smul_vecMulVec Finset.univ μ (fun x _ => hμ x) φ fun v hv =>
    hspan v fun x => hv x (Finset.mem_univ x)

theorem gramMatrix_add (φ : X → ι → ℝ) (w₁ w₂ : X → ℝ) :
    gramMatrix φ (w₁ + w₂) = gramMatrix φ w₁ + gramMatrix φ w₂ := by
  simp only [gramMatrix, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem gramMatrix_smul (φ : X → ι → ℝ) (c : ℝ) (w : X → ℝ) :
    gramMatrix φ (c • w) = c • gramMatrix φ w := by
  simp only [gramMatrix, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem gramMatrix_single [DecidableEq X] (φ : X → ι → ℝ) (x : X) (c : ℝ) :
    gramMatrix φ (Pi.single x c) = c • vecMulVec (φ x) (φ x) := by
  simp only [gramMatrix]
  rw [Finset.sum_eq_single x]
  · simp only [Pi.single_eq_same]
  · intro y _ hy; simp only [Pi.single_eq_of_ne hy, zero_smul]
  · intro hx; exact (hx (mem_univ x)).elim

theorem dotProduct_gramMatrix_mulVec [Fintype ι] (φ : X → ι → ℝ) (μ : X → ℝ) (c : ι → ℝ) :
    c ⬝ᵥ (gramMatrix φ μ *ᵥ c) = ∑ x : X, μ x * (φ x ⬝ᵥ c) ^ 2 := by
  rw [gramMatrix, dotProduct_sum_smul_vecMulVec_mulVec]
  exact sum_congr rfl fun x _ => by ring

theorem trace_mul_gramMatrix [Fintype ι] (M : Matrix ι ι ℝ) (φ : X → ι → ℝ) (w : X → ℝ) :
    (M * gramMatrix φ w).trace = ∑ x, w x * (φ x ⬝ᵥ (M *ᵥ φ x)) := by
  simp only [gramMatrix, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, trace_mul_vecMulVec_self]

theorem continuous_gramMatrix (φ : X → ι → ℝ) : Continuous (gramMatrix φ) := by
  unfold gramMatrix; fun_prop

/-- `GL(ι, ℝ)` transformation law for `gramMatrix`. -/
theorem gramMatrix_mulVec [Fintype ι] (T : Matrix ι ι ℝ) (φ : X → ι → ℝ) (w : X → ℝ) :
    gramMatrix (fun x => T *ᵥ φ x) w = T * gramMatrix φ w * Tᵀ := by
  simp only [gramMatrix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun x _ => congrArg (w x • ·) ?_
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem leverageScore_nonneg [Fintype ι] [DecidableEq ι] {φ : X → ι → ℝ} {μ : X → ℝ}
    (hG : (gramMatrix φ μ).PosDef) (x : X) : 0 ≤ leverageScore φ μ x := by
  simpa only [leverageScore, star_trivial] using hG.inv.posSemidef.dotProduct_mulVec_nonneg (φ x)

/-- **Pointwise leverage inequality**: for every vector `c : ι → ℝ` and point `x : X`,
`(c ⬝ᵥ φ x) ^ 2 ≤ leverageScore φ μ x * (c ⬝ᵥ (gramMatrix φ μ *ᵥ c))`. -/
theorem sq_dotProduct_le_leverageScore_mul [Fintype ι] [DecidableEq ι] {φ : X → ι → ℝ} {μ : X → ℝ}
    (hG : (gramMatrix φ μ).PosDef) (c : ι → ℝ) (x : X) :
    (c ⬝ᵥ φ x) ^ 2 ≤ leverageScore φ μ x * (c ⬝ᵥ (gramMatrix φ μ *ᵥ c)) := by
  have hcs := hG.inv.star_dotProduct_mulVec_mul_le (gramMatrix φ μ *ᵥ c) (φ x)
  have hunit : IsUnit (gramMatrix φ μ).det := hG.det_pos.ne'.isUnit
  have h1 : (gramMatrix φ μ *ᵥ c) ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ φ x) = c ⬝ᵥ φ x := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hG.isHermitian.isSymm.eq, mulVec_mulVec,
      mul_nonsing_inv _ hunit, one_mulVec]
  have h2 : (gramMatrix φ μ *ᵥ c) ⬝ᵥ ((gramMatrix φ μ)⁻¹ *ᵥ (gramMatrix φ μ *ᵥ c)) =
      c ⬝ᵥ (gramMatrix φ μ *ᵥ c) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, dotProduct_comm]
  simp only [star_trivial, h1, h2] at hcs
  rw [sq]
  exact hcs.trans_eq (mul_comm _ _)

/-- **Exact trace-leverage identity**: whenever `gramMatrix φ μ` is invertible, the `μ`-weighted
sum of leverage scores equals `Fintype.card ι`. -/
theorem sum_mul_leverageScore_eq_card [Fintype ι] [DecidableEq ι] {φ : X → ι → ℝ} {μ : X → ℝ}
    (hG : IsUnit (gramMatrix φ μ).det) :
    ∑ x : X, μ x * leverageScore φ μ x = Fintype.card ι := by
  have htr : ∑ x : X, μ x * leverageScore φ μ x = ((gramMatrix φ μ)⁻¹ * gramMatrix φ μ).trace := by
    rw [trace_mul_gramMatrix]
    rfl
  rw [htr, nonsing_inv_mul _ hG, trace_one]

/-- **Trace-leverage Markov tail bound**: for any nonnegative weight function `μ` with positive
definite Gram matrix and threshold `t > 0`, the total `μ`-mass on `{x | t ≤ leverageScore φ μ x}`
is at most `Fintype.card ι / t`. -/
theorem sum_filter_ge_le_div_of_leverageScore [Fintype ι] [DecidableEq ι] {φ : X → ι → ℝ}
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hG : (gramMatrix φ μ).PosDef) {t : ℝ} (ht : 0 < t) :
    ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x), μ x ≤
      (Fintype.card ι : ℝ) / t := by
  classical
  have htr := sum_mul_leverageScore_eq_card hG.det_pos.ne'.isUnit
  have hle : t * ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x), μ x ≤
      Fintype.card ι := by
    calc
      t * ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x), μ x
        = ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x), μ x * t := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => t ≤ leverageScore φ μ x),
            μ x * leverageScore φ μ x :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (hμ x)
      _ ≤ ∑ x : X, μ x * leverageScore φ μ x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
            mul_nonneg (hμ x) (leverageScore_nonneg hG x)
      _ = Fintype.card ι := htr
  exact (le_div_iff₀ ht).mpr (by linarith)

/-- **Convex-combination smoothing preserves bounded leverage**: for any `0 ≤ ε < 1`, nonnegative
`ν₀ : X → ℝ`, and `μ : X → ℝ` with `(gramMatrix φ μ).PosDef`, the smoothed weight
`μ_ε = (1 - ε) • μ + ε • ν₀` has positive definite Gram matrix and obeys
`leverageScore φ μ_ε x ≤ (1 - ε)⁻¹ * leverageScore φ μ x`. -/
theorem leverageScore_convexComb_le [Fintype ι] [DecidableEq ι] (φ : X → ι → ℝ)
    {μ ν₀ : X → ℝ} (hν : ∀ x, 0 ≤ ν₀ x)
    (hG : (gramMatrix φ μ).PosDef) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (x : X) :
    let με := (1 - ε) • μ + ε • ν₀
    (gramMatrix φ με).PosDef ∧
      leverageScore φ με x ≤ (1 - ε)⁻¹ * leverageScore φ μ x := by
  intro με
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hadd : gramMatrix φ με = (1 - ε) • gramMatrix φ μ + ε • gramMatrix φ ν₀ := by
    rw [gramMatrix_add, gramMatrix_smul, gramMatrix_smul]
  have hpsd : (ε • gramMatrix φ ν₀).PosSemidef := (gramMatrix_posSemidef φ hν).smul hε0
  have hGε_pd : (gramMatrix φ με).PosDef := by
    rw [hadd]; exact (hG.smul h1ε).add_posSemidef hpsd
  refine ⟨hGε_pd, ?_⟩
  set P := (1 - ε) • gramMatrix φ μ
  set Q := gramMatrix φ με
  have hP_pd : P.PosDef := hG.smul h1ε
  have hP_unit : IsUnit P.det := hP_pd.det_pos.ne'.isUnit
  have hQ_unit : IsUnit Q.det := hGε_pd.det_pos.ne'.isUnit
  have hPQ : ∀ v : ι → ℝ, v ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := fun v => by
    have hnn : 0 ≤ v ⬝ᵥ ((ε • gramMatrix φ ν₀) *ᵥ v) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
    have hqv : v ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (P *ᵥ v) + v ⬝ᵥ ((ε • gramMatrix φ ν₀) *ᵥ v) := by
      rw [show Q = P + ε • gramMatrix φ ν₀ from hadd, add_mulVec, dotProduct_add]
    linarith
  set y := φ x
  set v := Q⁻¹ *ᵥ y
  have hcs := hP_pd.star_dotProduct_mulVec_mul_le (P⁻¹ *ᵥ y) v
  have h1 : (P⁻¹ *ᵥ y) ⬝ᵥ (P *ᵥ v) = y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hP_pd.inv.isHermitian.isSymm.eq,
      mulVec_mulVec, nonsing_inv_mul _ hP_unit, one_mulVec]
  have h2 : (P⁻¹ *ᵥ y) ⬝ᵥ (P *ᵥ (P⁻¹ *ᵥ y)) = y ⬝ᵥ (P⁻¹ *ᵥ y) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hP_unit, one_mulVec, dotProduct_comm]
  have h3 : v ⬝ᵥ (P *ᵥ v) ≤ y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
    refine (hPQ v).trans_eq ?_
    simp only [v, mulVec_mulVec, mul_nonsing_inv _ hQ_unit, one_mulVec, dotProduct_comm]
  have hq_nn : 0 ≤ y ⬝ᵥ (Q⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using hGε_pd.inv.posSemidef.dotProduct_mulVec_nonneg y
  have hp_nn : 0 ≤ y ⬝ᵥ (P⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using hP_pd.inv.posSemidef.dotProduct_mulVec_nonneg y
  simp only [star_trivial, h1, h2] at hcs
  have hle_inv : y ⬝ᵥ (Q⁻¹ *ᵥ y) ≤ y ⬝ᵥ (P⁻¹ *ᵥ y) := by
    rcases hq_nn.eq_or_lt with hq0 | hq_pos
    · rwa [← hq0]
    · have hmul : (y ⬝ᵥ (Q⁻¹ *ᵥ y)) ^ 2 ≤ (y ⬝ᵥ (P⁻¹ *ᵥ y)) * (y ⬝ᵥ (Q⁻¹ *ᵥ y)) := by
        rw [sq]
        exact hcs.trans (mul_le_mul_of_nonneg_left h3 hp_nn)
      nlinarith
  have hPinv : P⁻¹ = (1 - ε)⁻¹ • (gramMatrix φ μ)⁻¹ := by
    refine inv_eq_left_inv ?_
    simp only [P, smul_mul_smul_comm, inv_mul_cancel₀ h1ε.ne', one_smul,
      nonsing_inv_mul _ hG.det_pos.ne'.isUnit]
  simpa only [leverageScore, Q, y, hPinv, smul_mulVec, dotProduct_smul, smul_eq_mul] using hle_inv

/-- **Foster's leverage trace identity** (Foster, 1949): weighted leverage scores sum to `|ι|`. -/
theorem sum_weightedLeverage_eq_card [Fintype ι] [DecidableEq ι] (φ : X → ι → ℝ) {w : X → ℝ}
    (hG : IsUnit (gramMatrix φ w).det) :
    ∑ x, weightedLeverage φ w x = Fintype.card ι :=
  sum_mul_leverageScore_eq_card hG

/-- Every nonnegative-weight leverage score is at most `1`. -/
theorem weightedLeverage_le_one [Fintype ι] [DecidableEq ι] (φ : X → ι → ℝ) {w : X → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hG : (gramMatrix φ w).PosDef) (x : X) :
    weightedLeverage φ w x ≤ 1 := by
  set G := gramMatrix φ w
  set u := G⁻¹ *ᵥ φ x
  set q := φ x ⬝ᵥ u
  have hq : 0 ≤ q := leverageScore_nonneg hG x
  have hGinv : G *ᵥ u = φ x := by
    rw [show u = G⁻¹ *ᵥ φ x from rfl, mulVec_mulVec,
      mul_nonsing_inv _ hG.det_pos.ne'.isUnit, one_mulVec]
  have hterm : w x * q ^ 2 ≤ q := by
    calc w x * q ^ 2
        ≤ ∑ y, w y * (φ y ⬝ᵥ u) ^ 2 := Finset.single_le_sum
            (f := fun y => w y * (φ y ⬝ᵥ u) ^ 2)
            (fun y _ => mul_nonneg (hw y) (sq_nonneg _)) (mem_univ x)
      _ = u ⬝ᵥ (G *ᵥ u) := (dotProduct_gramMatrix_mulVec φ w u).symm
      _ = q := by rw [hGinv, dotProduct_comm]
  rcases hq.eq_or_lt with hqz | hqpos
  · rw [weightedLeverage, leverageScore, ← show q = φ x ⬝ᵥ ((gramMatrix φ w)⁻¹ *ᵥ φ x) from rfl,
      ← hqz, mul_zero]
    exact zero_le_one
  · rw [weightedLeverage, leverageScore]; nlinarith

/-- `GL(ι, ℝ)` invariance of `weightedLeverage`. -/
theorem weightedLeverage_mulVec [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hT : IsUnit T.det) (φ : X → ι → ℝ) (w : X → ℝ) (x : X) :
    weightedLeverage (fun y => T *ᵥ φ y) w x = weightedLeverage φ w x := by
  simp only [weightedLeverage, leverageScore, gramMatrix_mulVec,
    Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc,
    dotProduct_invTranspose_mul_mul_inv_mulVec hT]

end GramLeverage

end Matrix
