/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GramLeverage
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KieferWolfowitz
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosDefCalculus
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional `ℓ_p` Lewis Weights: Existence, Uniqueness, and Duality

This module formalizes the finite-dimensional `ℓ_p` Lewis-weight theory (Lewis, 1978, Theorem 1;
Cohen and Peng, 2015) for **all** real exponents `p ∈ (0, ∞)` using purely finite-dimensional
compactness, Jacobi's formula, weighted AM–GM, and Cauchy–Binet convexity—with zero
infinite-dimensional Banach machinery or KKT constraint qualifications.

Special care is taken with the two classical boundary hazards:
1. **Zero rows for `p ∈ (0, 2)`:** `Cslib.ForMathlib.Matrix.lewisRowWeight` explicitly assigns `0`
   when `v x = 0`, so negative exponents `1 - 2 / p < 0` never rely on `0 ^ (neg) = 0`.
2. **Primal non-concavity for `p ∈ (0, 2)`:** `M ↦ (p/2) log det M - ∑ (v_xᵀ M v_x)^{p/2}` is
   *not* concave when `p < 2`. Existence still follows from compactness + 1D Fermat stationarity
   of the unconstrained scale-invariant functional `Ψ_p(M)`. Uniqueness is split into three clean
   regimes:
   * `p > 2`: exact primal–dual strong duality via Young's inequality and `log det` trace bounds;
   * `p = 2`: direct reduction to ordinary leverage scores `M = (gramMatrix v 1)⁻¹`;
   * `0 < p < 2`: strict global minimality in log-weight coordinates `y_x = log w_x` for
     `lewisLogDualObj`, proved strictly convex via
     `Cslib.ForMathlib.Matrix.convexOn_log_det_gramMatrix_exp` (Cauchy–Binet + weighted AM–GM) plus
     `strictConvexOn_exp`.

## Main definitions

* `Cslib.ForMathlib.Matrix.lewisRowWeight`: zero-row-safe weight
  `if v x = 0 then 0 else (w x) ^ (1 - 2 / p)`.
* `Cslib.ForMathlib.Matrix.IsLewisPair`: exact `ℓ_p` Lewis ellipsoid and weight pair `(M, w)`.
* `Cslib.ForMathlib.Matrix.lewisPrimalObj`, `Cslib.ForMathlib.Matrix.lewisDualObj`: primal and dual
  objectives for `p > 2`.
* `Cslib.ForMathlib.Matrix.lewisLogDualObj`: strictly convex log-weight dual objective for
  `0 < p < 2`.

## Main results

* `Cslib.ForMathlib.Matrix.IsLewisPair.eq_weightedLeverage`,
  `Cslib.ForMathlib.Matrix.IsLewisPair.sum_weights_eq_card`,
  `Cslib.ForMathlib.Matrix.IsLewisPair.weight_le_one`: fixed-point leverage characterization
  `w_x = τ_x`, trace normalization `∑ x, w x = |ι|`, and `0 ≤ w x ≤ 1`.
* `Cslib.ForMathlib.Matrix.IsLewisPair.map_mulVec`,
  `Cslib.ForMathlib.Matrix.IsLewisPair.smul_scale`: `GL(ι, ℝ)` and uniform scaling invariance.
* `Cslib.ForMathlib.Matrix.exists_lewisPair`: existence of `(M, w)` for every `p > 0` and spanning
  `v`, with `M` globally maximizing `det` on `{N ⪰ 0 | ∑ (v_xᵀ N v_x)^{p/2} ≤ |ι|}`.
* `Cslib.ForMathlib.Matrix.lewis_weak_duality_of_two_lt`,
  `Cslib.ForMathlib.Matrix.IsLewisPair.strong_duality_of_two_lt`: exact weak and strong primal–dual
  inequality for `p > 2`.
* `Cslib.ForMathlib.Matrix.strictConvexOn_lewisLogDualObj_of_lt_two`,
  `Cslib.ForMathlib.Matrix.IsLewisPair.log_dual_strict_min_of_lt_two`: strict convexity and unique
  global minimality of `y_x = log w_x` for `0 < p < 2`.
* `Cslib.ForMathlib.Matrix.IsLewisPair.unique`, `Cslib.ForMathlib.Matrix.existsUnique_lewisPair`:
  full-range uniqueness (`p > 0`).
* `Cslib.ForMathlib.Matrix.isLewisPair_two_iff`: identification at `p = 2` with ordinary leverage
  scores.
* `Cslib.ForMathlib.Matrix.approx_lewis_bm_of_two_le`,
  `Cslib.ForMathlib.Matrix.approx_lewis_bm_of_le_two`: quantitative multiplicative approximate
  Lewis Banach–Mazur & `ℓ_p` sensitivity certificates.
* `Cslib.ForMathlib.Matrix.IsLewisPair.bm_of_two_le`,
  `Cslib.ForMathlib.Matrix.IsLewisPair.bm_of_le_two`: exact Lewis (1978) `ℓ_p ↔ ℓ_2`
  change-of-measure and Cohen–Peng (2015) `ℓ_p` sensitivity bounds.
* `Cslib.ForMathlib.Matrix.exists_lewis_weights_general`: rank-deficient extension via projection
  onto `Submodule.span ℝ (Set.range v)` with `∑ x, w x = rank(v)`.
-/

open Finset Filter Topology Matrix
open scoped BigOperators

public section

namespace Cslib.ForMathlib.Matrix

section Definitions

/-- Zero-row-safe Lewis reweighting `if v x = 0 then 0 else (w x) ^ (1 - 2 / p)`.
Explicitly returning `0` on zero rows prevents evaluating `0 ^ (neg)` when `0 < p < 2`. -/
@[expose] noncomputable def lewisRowWeight {X ι : Type*} (v : X → ι → ℝ) (p : ℝ)
    (w : X → ℝ) (x : X) : ℝ :=
  open Classical in if v x = 0 then 0 else (w x) ^ (1 - 2 / p)

/-- `(M, w)` is an **`ℓ_p` Lewis pair** (`0 < p`) for a finite family `v : X → ι → ℝ`
(Lewis, 1978, Theorem 1; Cohen and Peng, 2015) if `M ≻ 0`,
`M⁻¹ = ∑_{v x ≠ 0} (w x) ^ (1 - 2 / p) • v x (v x)ᵀ`, and `w x = (v x ⬝ᵥ M v x) ^ (p / 2)`. -/
structure IsLewisPair {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (v : X → ι → ℝ) (p : ℝ) (M : Matrix ι ι ℝ) (w : X → ℝ) : Prop where
  posDef : M.PosDef
  inv_eq : M⁻¹ = gramMatrix v (lewisRowWeight v p w)
  weight_eq : ∀ x, w x = (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2)

/-- Primal objective `L_p(M) = (p / 2) log det M - ∑ x, (v x ⬝ᵥ M v x) ^ (p / 2)` for `p > 2`. -/
@[expose] noncomputable def lewisPrimalObj {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (v : X → ι → ℝ) (p : ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  (p / 2) * Real.log M.det - ∑ x, (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2)

/-- Dual objective `D_p(u) = -(p / 2) log det G(u) + ((p - 2) / 2) ∑ x, u_x^{p/(p-2)} - p|ι|/2`
for `p > 2`. -/
@[expose] noncomputable def lewisDualObj {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (v : X → ι → ℝ) (p : ℝ) (u : X → ℝ) : ℝ :=
  -(p / 2) * Real.log (gramMatrix v u).det +
    ((p - 2) / 2) * ∑ x, (u x) ^ (p / (p - 2)) - (p * Fintype.card ι) / 2

/-- Log-weight dual objective on nonzero rows `y : {x // v x ≠ 0} → ℝ` for `0 < p < 2`:
`log det (∑_{v x ≠ 0} exp ((1 - 2 / p) y_x) v_x v_xᵀ) + (2 / p - 1) ∑_{v x ≠ 0} exp (y_x)`. -/
@[expose] noncomputable def lewisLogDualObj {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]
    (v : X → ι → ℝ) (p : ℝ) (y : {x : X // v x ≠ 0} → ℝ) : ℝ :=
  open Classical in
  Real.log (gramMatrix (fun x : {x : X // v x ≠ 0} => v x.val)
    (fun x => Real.exp ((1 - 2 / p) * y x))).det +
    (2 / p - 1) * ∑ x : {x : X // v x ≠ 0}, Real.exp (y x)

end Definitions

section BasicProperties

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

omit [Fintype X] [Fintype ι] [DecidableEq ι] in
lemma lewisRowWeight_of_eq_zero (v : X → ι → ℝ) (p : ℝ) (w : X → ℝ) {x : X} (hx : v x = 0) :
    lewisRowWeight v p w x = 0 := by
  classical simp [lewisRowWeight, hx]

omit [Fintype X] [Fintype ι] [DecidableEq ι] in
lemma lewisRowWeight_of_ne_zero (v : X → ι → ℝ) (p : ℝ) (w : X → ℝ) {x : X} (hx : v x ≠ 0) :
    lewisRowWeight v p w x = (w x) ^ (1 - 2 / p) := by
  classical simp [lewisRowWeight, hx]

omit [Fintype X] [Fintype ι] [DecidableEq ι] in
lemma lewisRowWeight_nonneg (v : X → ι → ℝ) (p : ℝ) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (x : X) :
    0 ≤ lewisRowWeight v p w x := by
  by_cases hx : v x = 0
  · rw [lewisRowWeight_of_eq_zero v p w hx]
  · exact lewisRowWeight_of_ne_zero v p w hx ▸ Real.rpow_nonneg (hw x) _

omit [Fintype X] [DecidableEq ι] in
private lemma quad_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u : ι → ℝ) :
    0 ≤ u ⬝ᵥ (M *ᵥ u) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg u

omit [Fintype X] [DecidableEq ι] in
private lemma quad_pos {M : Matrix ι ι ℝ} (hM : M.PosDef) {u : ι → ℝ} (hu : u ≠ 0) :
    0 < u ⬝ᵥ (M *ᵥ u) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hu

omit [DecidableEq ι] in
private lemma sum_filter_row_ne_zero {M : Type*} [AddCommMonoid M] (v : X → ι → ℝ) (f : X → M)
    (hf : ∀ x, v x = 0 → f x = 0) :
    (open Classical in ∑ x ∈ univ.filter fun x => v x ≠ 0, f x) = ∑ x, f x := by
  classical
  exact Finset.sum_subset (subset_univ _) fun x _ hx =>
    hf x (not_not.mp fun h => hx (Finset.mem_filter.mpr ⟨mem_univ x, h⟩))

omit [DecidableEq ι] in
private lemma sum_subtype_row_ne_zero {M : Type*} [AddCommMonoid M] (v : X → ι → ℝ) (f : X → M)
    (hf : ∀ x, v x = 0 → f x = 0) :
    (open Classical in ∑ x : {x : X // v x ≠ 0}, f x.val) = ∑ x, f x := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun x => v x ≠ 0) (fun x => by simp)]
  exact sum_filter_row_ne_zero v f hf

namespace IsLewisPair

private lemma gramMatrix_inv {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) :
    (gramMatrix v (lewisRowWeight v p w))⁻¹ = M := by
  rw [← h.inv_eq, nonsing_inv_nonsing_inv _ h.posDef.det_pos.ne'.isUnit]

theorem eq_zero_of_row_zero {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) {x : X} (hx : v x = 0) : w x = 0 := by
  rw [h.weight_eq x, hx, mulVec_zero, dotProduct_zero, Real.zero_rpow (by positivity)]

theorem pos_of_row_ne_zero {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) {x : X} (hx : v x ≠ 0) : 0 < w x :=
  h.weight_eq x ▸ Real.rpow_pos_of_pos (quad_pos h.posDef hx) _

theorem pos_iff {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) (x : X) : 0 < w x ↔ v x ≠ 0 :=
  ⟨fun hpos h0 => by linarith [h.eq_zero_of_row_zero hp h0], h.pos_of_row_ne_zero⟩

theorem nonneg {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) (x : X) : 0 ≤ w x := by
  by_cases hx : v x = 0
  · rw [h.eq_zero_of_row_zero hp hx]
  · exact (h.pos_of_row_ne_zero hx).le

theorem quadForm_eq_rpow {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) {x : X} (hx : v x ≠ 0) :
    v x ⬝ᵥ (M *ᵥ v x) = (w x) ^ (2 / p) := by
  have hq := quad_pos h.posDef hx
  rw [h.weight_eq x]
  real_log

/-- Fixed-point leverage characterization (Cohen and Peng, 2015):
`w x = weightedLeverage v (lewisRowWeight v p w) x`. -/
theorem eq_weightedLeverage {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) (x : X) :
    w x = weightedLeverage v (lewisRowWeight v p w) x := by
  rw [weightedLeverage, leverageScore, h.gramMatrix_inv]
  by_cases hx : v x = 0
  · rw [h.eq_zero_of_row_zero hp hx, lewisRowWeight_of_eq_zero v p w hx, zero_mul]
  · rw [lewisRowWeight_of_ne_zero v p w hx, h.quadForm_eq_rpow hp hx]
    have := h.pos_of_row_ne_zero hx
    real_log

/-- Trace normalization: `ℓ_p` Lewis weights sum to `|ι|`. -/
theorem sum_weights_eq_card {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) :
    ∑ x, w x = Fintype.card ι := by
  have hcov_pd : (gramMatrix v (lewisRowWeight v p w)).PosDef := h.inv_eq ▸ h.posDef.inv
  rw [Finset.sum_congr rfl fun x _ => h.eq_weightedLeverage hp x]
  exact sum_weightedLeverage_eq_card v hcov_pd.det_pos.ne'.isUnit

/-- Every `ℓ_p` Lewis weight satisfies `w x ≤ 1`. -/
theorem weight_le_one {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) (x : X) : w x ≤ 1 :=
  h.eq_weightedLeverage hp x ▸ weightedLeverage_le_one v
    (lewisRowWeight_nonneg v p (h.nonneg hp)) (h.inv_eq ▸ h.posDef.inv) x

/-- `GL(ι, ℝ)` invariance of `ℓ_p` Lewis weights: transforming `v x ↦ T *ᵥ v x` transforms
`M ↦ T⁻¹ᵀ * M * T⁻¹` and leaves `w` unchanged. -/
theorem map_mulVec {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) {T : Matrix ι ι ℝ} (hT : IsUnit T.det) :
    IsLewisPair (fun x => T *ᵥ v x) p (T⁻¹ᵀ * M * T⁻¹) w := by
  have hTinvT_unit : IsUnit T⁻¹ᵀ := (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
    exact hT.inv
  have hM'pd : (T⁻¹ᵀ * M * T⁻¹).PosDef := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      using (IsUnit.posDef_star_right_conjugate_iff hTinvT_unit).mpr h.posDef
  have hrow : lewisRowWeight (fun x => T *ᵥ v x) p w = lewisRowWeight v p w := funext fun x => by
    have hiff : T *ᵥ v x = 0 ↔ v x = 0 :=
      ⟨fun h0 => by
        simpa only [mulVec_mulVec, nonsing_inv_mul T hT, one_mulVec, mulVec_zero] using
          congrArg (T⁻¹ *ᵥ ·) h0,
       fun h0 => by rw [h0, mulVec_zero]⟩
    classical
    simp only [lewisRowWeight, hiff]
    split_ifs <;> rfl
  refine ⟨hM'pd, ?_, fun x => ?_⟩
  · rw [hrow, gramMatrix_mulVec, ← h.inv_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      ← Matrix.transpose_nonsing_inv, nonsing_inv_nonsing_inv T hT, ← Matrix.mul_assoc]
  · rw [h.weight_eq x, dotProduct_invTranspose_mul_mul_inv_mulVec hT]

/-- Uniform row-scaling invariance: scaling every vector by `c ≠ 0` scales `M` by `(c ^ 2)⁻¹`
and leaves `w` unchanged. -/
theorem smul_scale {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) {c : ℝ} (hc : c ≠ 0) :
    IsLewisPair (fun x => c • v x) p ((c ^ 2)⁻¹ • M) w := by
  have hT : IsUnit (c • (1 : Matrix ι ι ℝ)).det := by
    rw [det_smul, det_one, mul_one]
    exact (pow_ne_zero _ hc).isUnit
  have hinv : (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := inv_eq_right_inv <| by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]
  have h1 : (fun x => (c • (1 : Matrix ι ι ℝ)) *ᵥ v x) = fun x => c • v x :=
    funext fun x => by rw [smul_mulVec, one_mulVec]
  have h2 : (c • (1 : Matrix ι ι ℝ))⁻¹ᵀ * M * (c • (1 : Matrix ι ι ℝ))⁻¹ = (c ^ 2)⁻¹ • M := by
    rw [hinv, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq, inv_pow]
  exact h1 ▸ h2 ▸ h.map_mulVec hT

end IsLewisPair

/-- At `p = 2`, `IsLewisPair` reduces directly to the inverse unweighted Gram matrix and ordinary
leverage scores. -/
theorem isLewisPair_two_iff (v : X → ι → ℝ) (M : Matrix ι ι ℝ) (w : X → ℝ) :
    IsLewisPair v 2 M w ↔
      (gramMatrix v 1).PosDef ∧ M = (gramMatrix v 1)⁻¹ ∧
      ∀ x, w x = weightedLeverage v 1 x := by
  have hcov2 : gramMatrix v (lewisRowWeight v 2 w) = gramMatrix v 1 :=
    Finset.sum_congr rfl fun x _ => by
      by_cases hx : v x = 0
      · simp [hx]
      · simp [lewisRowWeight_of_ne_zero v 2 w hx]
  constructor
  · intro h
    have hMeq : M = (gramMatrix v 1)⁻¹ := hcov2 ▸ h.gramMatrix_inv.symm
    refine ⟨(h.inv_eq.trans hcov2) ▸ h.posDef.inv, hMeq, fun x => ?_⟩
    simp [h.weight_eq x, hMeq, weightedLeverage, leverageScore]
  · rintro ⟨hGpd, rfl, hw⟩
    refine ⟨hGpd.inv, ?_, fun x => ?_⟩
    · rw [nonsing_inv_nonsing_inv _ hGpd.det_pos.ne'.isUnit, hcov2]
    · simp [hw x, weightedLeverage, leverageScore]

end BasicProperties

section Existence

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Continuity of the quadratic form `M ↦ u ⬝ᵥ (M *ᵥ u)`. -/
private theorem continuous_quadForm (u : ι → ℝ) :
    Continuous fun M : Matrix ι ι ℝ => u ⬝ᵥ (M *ᵥ u) :=
  continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

omit [DecidableEq ι] in
/-- Compactness of the Lewis feasible cone slice
`{N ⪰ 0 | ∑ x, (v x ⬝ᵥ N v x) ^ (p / 2) ≤ |ι|}` for spanning `v` and `p > 0`. -/
private theorem isCompact_lewisConstraint [Nonempty ι] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) {p : ℝ} (hp : 0 < p) :
    IsCompact {N : Matrix ι ι ℝ | N.PosSemidef ∧
      ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) ≤ Fintype.card ι} := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ)
  have hcont : Continuous fun N : Matrix ι ι ℝ => ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) := by
    have : ∀ x : X, Continuous fun N : Matrix ι ι ℝ => (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) := fun x =>
      (continuous_quadForm (v x)).rpow_const fun _ => Or.inr (by positivity)
    fun_prop
  obtain ⟨lamMin, hlamMin_pos, hG₀_sub⟩ :=
    (gramMatrix_posDef_of_spanning v (fun _ => one_pos) hv).exists_sub_smul_one_posSemidef
  set R : ℝ := (Fintype.card X * d ^ (2 / p)) / lamMin
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    (isClosed_setOfPred_posSemidef.inter (isClosed_le hcont continuous_const))
    fun (N : Matrix ι ι ℝ) ⟨hNpsd, hNsum⟩ i _ j _ => ?_
  have htrG : (gramMatrix v (fun _ => 1) * N).trace ≤ Fintype.card X * d ^ (2 / p) := by
    rw [Matrix.trace_mul_comm, trace_mul_gramMatrix]
    refine (Finset.sum_le_sum (g := fun _ => d ^ (2 / p)) fun x _ => ?_).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hqnn := quad_nonneg hNpsd (v x)
    have hterm := (Finset.single_le_sum (f := fun y => (v y ⬝ᵥ (N *ᵥ v y)) ^ (p / 2))
      (fun y _ => Real.rpow_nonneg (quad_nonneg hNpsd (v y)) _) (mem_univ x)).trans hNsum
    rw [one_mul, ← Real.rpow_one (v x ⬝ᵥ (N *ᵥ v x)),
      show (1 : ℝ) = p / 2 * (2 / p) by field_simp, Real.rpow_mul hqnn]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hqnn _) hterm (by positivity)
  have htr_le : N.trace ≤ R := by
    have h0 := hG₀_sub.trace_mul_nonneg hNpsd
    simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul] at h0
    exact (le_div_iff₀ hlamMin_pos).mpr (by linarith)
  have hdiag_le : ∀ k : ι, N k k ≤ R := fun k =>
    (Finset.single_le_sum (f := fun a => N a a) (fun a _ => hNpsd.diag_nonneg) (mem_univ k)).trans
      htr_le
  have hR_nn : 0 ≤ R := by positivity
  have hsq : (N i j) ^ 2 ≤ R ^ 2 := (hNpsd.sq_le_diag_mul_diag i j).trans <|
    by nlinarith [hNpsd.diag_nonneg (i := i), hNpsd.diag_nonneg (i := j), hdiag_le i, hdiag_le j]
  exact abs_le.mp (by nlinarith [abs_nonneg (N i j), sq_abs (N i j)])

omit [DecidableEq ι] in
/-- Positive-homogeneity scaling of any positive semidefinite matrix with positive `p/2`-moment sum
onto the boundary `∑ (v x ⬝ᵥ N v x) ^ (p / 2) = |ι|`. -/
private theorem lewisSum_scale_eq [Nonempty ι] (v : X → ι → ℝ) {p : ℝ} (hp : 0 < p)
    {N : Matrix ι ι ℝ} (hNpsd : N.PosSemidef)
    (hSN : 0 < ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2)) :
    let α : ℝ := ((Fintype.card ι : ℝ) / ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2)) ^ (2 / p)
    0 < α ∧ (α • N).PosSemidef ∧
      ∑ x, (v x ⬝ᵥ ((α • N) *ᵥ v x)) ^ (p / 2) = Fintype.card ι := by
  intro α
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hd hSN) _
  refine ⟨hα_pos, hNpsd.smul hα_pos.le, ?_⟩
  rw [Finset.sum_congr rfl fun x _ => by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul,
        Real.mul_rpow hα_pos.le (quad_nonneg hNpsd (v x))],
    ← Finset.mul_sum, show α ^ (p / 2) = Fintype.card ι / ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) by
      real_log [α],
    div_mul_cancel₀ _ hSN.ne']

omit [DecidableEq ι] in
/-- 1D directional derivative of `t ↦ ∑ x, (v x ⬝ᵥ (M + t • H) v x) ^ (p / 2)` at `t = 0`. -/
private theorem hasDerivAt_lewisSum_add_smul (v : X → ι → ℝ) {p : ℝ} (hp : 0 < p)
    {M : Matrix ι ι ℝ} (hMpd : M.PosDef) (H : Matrix ι ι ℝ) :
    let w : X → ℝ := fun x => (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2)
    HasDerivAt
      (fun t : ℝ => ∑ x, (v x ⬝ᵥ ((M + t • H) *ᵥ v x)) ^ (p / 2))
      ((p / 2) * (gramMatrix v (lewisRowWeight v p w) * H).trace) 0 := by
  classical
  intro w
  rw [show (fun t : ℝ => ∑ x, (v x ⬝ᵥ ((M + t • H) *ᵥ v x)) ^ (p / 2)) =
      fun t => ∑ x ∈ univ.filter fun x => v x ≠ 0, (v x ⬝ᵥ ((M + t • H) *ᵥ v x)) ^ (p / 2) from
    funext fun _ => (sum_filter_row_ne_zero v _ fun x hx => by
      rw [hx, mulVec_zero, dotProduct_zero, Real.zero_rpow (by positivity)]).symm]
  have hterm : ∀ x ∈ univ.filter fun x => v x ≠ 0, HasDerivAt
      (fun t : ℝ => (v x ⬝ᵥ ((M + t • H) *ᵥ v x)) ^ (p / 2))
      ((p / 2) * (lewisRowWeight v p w x * (v x ⬝ᵥ (H *ᵥ v x)))) 0 := fun x hx => by
    have hvx : v x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hqx := quad_pos hMpd hvx
    have hlin : HasDerivAt (fun t : ℝ => v x ⬝ᵥ ((M + t • H) *ᵥ v x)) (v x ⬝ᵥ (H *ᵥ v x)) 0 := by
      rw [show (fun t : ℝ => v x ⬝ᵥ ((M + t • H) *ᵥ v x)) =
          fun t => v x ⬝ᵥ (M *ᵥ v x) + t * (v x ⬝ᵥ (H *ᵥ v x)) from funext fun _ => by
        simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]]
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (v x ⬝ᵥ (H *ᵥ v x))).const_add (v x ⬝ᵥ (M *ᵥ v x))
    convert hlin.rpow_const (p := p / 2)
      (Or.inl (by simpa only [zero_smul, add_zero] using hqx.ne')) using 1
    simp only [zero_smul, add_zero]
    rw [lewisRowWeight_of_ne_zero v p w hvx,
      show (w x) ^ (1 - 2 / p) = (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2 - 1) by real_log [w]]
    ring
  convert HasDerivAt.fun_sum hterm using 1
  rw [Matrix.trace_mul_comm, trace_mul_gramMatrix, Finset.mul_sum]
  exact (sum_filter_row_ne_zero v _ fun x hx => by
    rw [lewisRowWeight_of_eq_zero v p w hx, zero_mul, mul_zero]).symm

/-- **Existence of `ℓ_p` Lewis weights** (Lewis, 1978, Theorem 1) for every `0 < p` and every
spanning finite vector family `v : X → ι → ℝ`. Moreover, `M` maximizes `det` over the compact
set `{N ⪰ 0 | ∑ x, (v x ⬝ᵥ N v x) ^ (p / 2) ≤ |ι|}`. -/
theorem exists_lewisPair (v : X → ι → ℝ) (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0)
    {p : ℝ} (hp : 0 < p) :
    ∃ (M : Matrix ι ι ℝ) (w : X → ℝ), IsLewisPair v p M w ∧
      ∀ N : Matrix ι ι ℝ, N.PosSemidef →
        ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) ≤ Fintype.card ι → N.det ≤ M.det := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, 0, ⟨PosDef.of_dotProduct_mulVec_pos (Subsingleton.elim _ _)
      fun _ hu => (hu (Subsingleton.elim _ _)).elim, Subsingleton.elim _ _,
      fun x => by simp [dotProduct, Real.zero_rpow (by positivity : p / 2 ≠ 0)]⟩,
      fun _ _ _ => by simp⟩
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hnz_ex : ∃ x₀ : X, v x₀ ≠ 0 := by_contra fun h => by
    obtain ⟨i₀⟩ := hι
    have h0 := congrFun (hv (Pi.single i₀ (1 : ℝ)) fun x => by
      rw [not_not.mp fun hx => h ⟨x, hx⟩, zero_dotProduct]) i₀
    simp at h0
  have hS_pos : ∀ N : Matrix ι ι ℝ, N.PosDef → 0 < ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) := fun N hN =>
    let ⟨x₀, hx₀⟩ := hnz_ex
    Finset.sum_pos' (fun x _ => Real.rpow_nonneg (quad_nonneg hN.posSemidef (v x)) _)
      ⟨x₀, mem_univ x₀, Real.rpow_pos_of_pos (quad_pos hN hx₀) _⟩
  obtain ⟨hc₀_pos, hM₀_psd, hM₀_sum⟩ := lewisSum_scale_eq v hp PosDef.one.posSemidef (hS_pos 1 .one)
  obtain ⟨M, ⟨hMpsd, hMsum⟩, hMmax⟩ :=
    (isCompact_lewisConstraint v hv hp).exists_isMaxOn ⟨_, ⟨hM₀_psd, hM₀_sum.le⟩⟩
      continuous_id.matrix_det.continuousOn
  have hMdet_pos : 0 < M.det :=
    lt_of_lt_of_le (PosDef.one.smul hc₀_pos).det_pos (hMmax ⟨hM₀_psd, hM₀_sum.le⟩)
  have hMpd : M.PosDef := hMpsd.posDef_iff_det_ne_zero.mpr hMdet_pos.ne'
  let Ψ : Matrix ι ι ℝ → ℝ := fun N =>
    Real.log N.det - (2 * d / p) * Real.log (∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2))
  have hscale : ∀ N : Matrix ι ι ℝ, N.PosDef → Ψ N ≤ Real.log M.det - (2 * d / p) * Real.log d :=
    fun N hN => by
      set SN := ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2)
      have hSN_pos : 0 < SN := hS_pos N hN
      obtain ⟨_, hα_psd, hα_sum⟩ := lewisSum_scale_eq v hp hN.posSemidef hSN_pos
      have hle : (((d / SN) ^ (2 / p)) • N).det ≤ M.det := hMmax ⟨hα_psd, hα_sum.le⟩
      rw [det_smul] at hle
      have hNpos : 0 < N.det := hN.det_pos
      change Real.log N.det - 2 * d / p * Real.log SN ≤ Real.log M.det - 2 * d / p * Real.log d
      real_log [d, hle]
  have hSM_pos : 0 < ∑ x, (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) := hS_pos M hMpd
  have hSM_eq : ∑ x, (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) = d := le_antisymm hMsum <|
    (Real.log_le_log_iff hd hSM_pos).mp
      (by nlinarith [hscale M hMpd, show 0 < 2 * d / p by positivity])
  let w : X → ℝ := fun x => (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2)
  set Rmat : Matrix ι ι ℝ := M⁻¹ - gramMatrix v (lewisRowWeight v p w)
  have hRsym : Rmatᵀ = Rmat := by
    rw [transpose_sub, hMpd.inv.isHermitian.isSymm.eq,
      (gramMatrix_isHermitian v (lewisRowWeight v p w)).isSymm.eq]
  have hloc : IsLocalMax (fun t : ℝ => Ψ (M + t • Rmat)) 0 :=
    (hMpd.eventually_posDef_add_smul hRsym).mono fun t ht => by
      simpa only [zero_smul, add_zero, Ψ, hSM_eq] using hscale (M + t • Rmat) ht
  have hderiv_Ψ : HasDerivAt (fun t : ℝ => Ψ (M + t • Rmat)) (Rmat * Rmat).trace 0 := by
    convert (hasDerivAt_log_det_add_smul hMpd.det_pos.ne'.isUnit Rmat).fun_sub
      (((hasDerivAt_lewisSum_add_smul v hp hMpd Rmat).log
        (by simpa only [zero_smul, add_zero] using hSM_pos.ne')).const_mul (2 * d / p)) using 1
    simp only [zero_smul, add_zero, hSM_eq, Rmat, Matrix.sub_mul, Matrix.trace_sub]
    congr 1
    field_simp
    rfl
  have hR0 : Rmat = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp <| by
    rw [conjTranspose_eq_transpose_of_trivial, hRsym]
    exact hloc.hasDerivAt_eq_zero hderiv_Ψ
  exact ⟨M, w, ⟨hMpd, sub_eq_zero.mp hR0, fun _ => rfl⟩, fun N hNpsd hNsum => hMmax ⟨hNpsd, hNsum⟩⟩

end Existence

section DualityAndUniqueness

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- **Weak duality for `ℓ_p` Lewis weights (`p > 2`)**: for every `M ≻ 0` and nonnegative
`u : X → ℝ` with `gramMatrix v u ≻ 0`, `lewisPrimalObj v p M ≤ lewisDualObj v p u`.
Moreover, equality forces `M = (gramMatrix v u)⁻¹`. -/
theorem lewis_weak_duality_of_two_lt (v : X → ι → ℝ) {p : ℝ} (hp : 2 < p)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {u : X → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hG : (gramMatrix v u).PosDef) :
    lewisPrimalObj v p M ≤ lewisDualObj v p u ∧
      (lewisPrimalObj v p M = lewisDualObj v p u → M = (gramMatrix v u)⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  have hlog := hG.inv.log_det_sub_log_det_le_trace hM
  have hiff := hG.inv.log_det_sub_log_det_eq_trace_iff hM
  rw [nonsing_inv_nonsing_inv _ hG.det_pos.ne'.isUnit, Matrix.trace_mul_comm,
    trace_mul_gramMatrix, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv,
    sub_neg_eq_add] at hlog hiff
  have hpq : (p / 2).HolderConjugate (p / (p - 2)) :=
    ⟨by
      field_simp
      ring, by positivity, by positivity⟩
  have hsum_y : (p / 2) * ∑ x, u x * (v x ⬝ᵥ (M *ᵥ v x)) ≤
      ∑ x, (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) + ((p - 2) / 2) * ∑ x, (u x) ^ (p / (p - 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hy := mul_le_mul_of_nonneg_left
      (Real.young_inequality_of_nonneg (quad_nonneg hM.posSemidef (v x)) (hu x) hpq)
      (show 0 ≤ p / 2 by positivity)
    have hrhs : p / 2 * ((v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) / (p / 2) +
        (u x) ^ (p / (p - 2)) / (p / (p - 2))) =
        (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) + (p - 2) / 2 * (u x) ^ (p / (p - 2)) := by field_simp
    linarith
  have hle : lewisPrimalObj v p M ≤ lewisDualObj v p u := by
    dsimp only [lewisPrimalObj, lewisDualObj]
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ p / 2 by positivity)]
  refine ⟨hle, fun heq => ?_⟩
  dsimp only [lewisPrimalObj, lewisDualObj] at heq
  have hp2 : 0 < p / 2 := by positivity
  exact (hiff.mp (by nlinarith)).symm

/-- **Strong duality for `ℓ_p` Lewis weights (`p > 2`)**: every Lewis pair `(M, w)` attains
zero primal–dual gap `lewisPrimalObj v p M = lewisDualObj v p (lewisRowWeight v p w)`. -/
theorem IsLewisPair.strong_duality_of_two_lt {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ}
    {w : X → ℝ} (h : IsLewisPair v p M w) (hp : 2 < p) :
    lewisPrimalObj v p M = lewisDualObj v p (lewisRowWeight v p w) := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  dsimp only [lewisPrimalObj, lewisDualObj]
  rw [← h.inv_eq, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv,
    Finset.sum_congr rfl fun x _ => (h.weight_eq x).symm,
    Finset.sum_congr rfl fun x _ => show (lewisRowWeight v p w x) ^ (p / (p - 2)) = w x by
      by_cases hx : v x = 0
      · rw [lewisRowWeight_of_eq_zero v p w hx, h.eq_zero_of_row_zero hp0 hx,
          Real.zero_rpow (by positivity)]
      · rw [lewisRowWeight_of_ne_zero v p w hx, ← Real.rpow_mul (h.pos_of_row_ne_zero hx).le,
          show (1 - 2 / p) * (p / (p - 2)) = 1 by field_simp, Real.rpow_one],
    h.sum_weights_eq_card hp0]
  ring

/-- **Strict convexity of the log-weight dual objective** `lewisLogDualObj` for `0 < p < 2`. -/
theorem strictConvexOn_lewisLogDualObj_of_lt_two (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    StrictConvexOn ℝ Set.univ (lewisLogDualObj v p) := by
  classical
  have hnegθ : 0 < 2 / p - 1 := by
    rw [sub_pos, one_lt_div hp]
    exact hp2
  refine ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab => ?_⟩
  have h1 := (convexOn_log_det_gramMatrix_exp (fun x : {x : X // v x ≠ 0} => v x.val)
    fun u hu => hv u fun x => by
      by_cases hx : v x = 0
      · rw [hx, zero_dotProduct]
      · exact hu ⟨x, hx⟩).2
    (Set.mem_univ ((1 - 2 / p) • y₁)) (Set.mem_univ ((1 - 2 / p) • y₂)) ha.le hb.le hab
  rw [← smul_comm (1 - 2 / p) a y₁, ← smul_comm (1 - 2 / p) b y₂, ← smul_add] at h1
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have hsum_lt : ∑ x : {x : X // v x ≠ 0}, Real.exp ((a • y₁ + b • y₂) x) <
      a * ∑ x, Real.exp (y₁ x) + b * ∑ x, Real.exp (y₂ x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun x _ => by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        convexOn_exp.2 (Set.mem_univ (y₁ x)) (Set.mem_univ (y₂ x)) ha.le hb.le hab)
      ⟨x₀, mem_univ x₀, by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          strictConvexOn_exp.2 (Set.mem_univ (y₁ x₀)) (Set.mem_univ (y₂ x₀)) hx₀ ha hb hab⟩
  simp only [lewisLogDualObj, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  nlinarith

/-- A 1D strictly convex function with zero derivative at `0` satisfies `h 0 < h 1`. -/
private theorem strict_min_of_strictConvexOn_hasDerivAt_zero {h : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ Set.univ h) (hd : HasDerivAt h 0 0) : h 0 < h 1 := by
  have hlim : (0 : ℝ) ≤ 2 * (h (2⁻¹ : ℝ) - h 0) := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ hx =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2⁻¹ by norm_num)] with t ⟨ht0, ht1⟩
    have hc := hconv.convexOn.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2⁻¹ : ℝ))
      (by linarith : 0 ≤ 1 - 2 * t) (by linarith : 0 ≤ 2 * t) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hc
    rw [show 2 * t * 2⁻¹ = t by ring] at hc
    rw [slope_def_field, sub_zero, div_le_iff₀ ht0]
    linarith
  have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one
    (show (0 : ℝ) < 2⁻¹ by norm_num) (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hmid
  linarith

/-- Log-coordinate Gram matrix and objective value at `y* x = Real.log (w x.val)`. -/
private theorem IsLewisPair.gramMatrix_exp_log_eq_inv {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ}
    {w : X → ℝ} (h : IsLewisPair v p M w) (hp : 0 < p) :
    let ystar : {x : X // v x ≠ 0} → ℝ := fun x => Real.log (w x.val)
    (open Classical in
      gramMatrix (fun x : {x : X // v x ≠ 0} => v x.val)
        (fun x => Real.exp ((1 - 2 / p) * ystar x)) = M⁻¹) ∧
    lewisLogDualObj v p ystar = -Real.log M.det + (2 / p - 1) * Fintype.card ι := by
  classical
  let ystar : {x : X // v x ≠ 0} → ℝ := fun x => Real.log (w x.val)
  have hexp_star : ∀ x : {x : X // v x ≠ 0}, Real.exp (ystar x) = w x.val := fun x =>
    Real.exp_log (h.pos_of_row_ne_zero x.property)
  have hcov_star : gramMatrix (fun x : {x : X // v x ≠ 0} => v x.val)
      (fun x => Real.exp ((1 - 2 / p) * ystar x)) = M⁻¹ := by
    rw [h.inv_eq]
    simp only [gramMatrix]
    rw [← sum_subtype_row_ne_zero v
      (fun x => lewisRowWeight v p w x • vecMulVec (v x) (v x))
      (fun x hx => by rw [lewisRowWeight_of_eq_zero v p w hx, zero_smul])]
    refine Finset.sum_congr rfl fun x _ => congrArg (· • vecMulVec (v x.val) (v x.val)) ?_
    rw [lewisRowWeight_of_ne_zero v p w x.property, mul_comm (1 - 2 / p), Real.exp_mul, hexp_star x]
  refine ⟨hcov_star, ?_⟩
  dsimp only [lewisLogDualObj]
  rw [hcov_star, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv,
    Finset.sum_congr rfl fun x _ => hexp_star x,
    sum_subtype_row_ne_zero v w fun x hx => h.eq_zero_of_row_zero hp hx,
    h.sum_weights_eq_card hp]

/-- First-order stationarity of `lewisLogDualObj` along any direction `z` at `y* = log w`. -/
private theorem IsLewisPair.hasDerivAt_lewisLogDualObj_line {v : X → ι → ℝ} {p : ℝ}
    {M : Matrix ι ι ℝ} {w : X → ℝ} (h : IsLewisPair v p M w) (hp : 0 < p)
    (z : {x : X // v x ≠ 0} → ℝ) :
    HasDerivAt (fun t : ℝ => lewisLogDualObj v p ((fun x => Real.log (w x.val)) + t • z)) 0 0 := by
  classical
  let A : ℝ → Matrix ι ι ℝ := fun t => gramMatrix (fun x : {x : X // v x ≠ 0} => v x.val)
    fun x => Real.exp ((1 - 2 / p) * (Real.log (w x.val) + t * z x))
  have hA0 : A 0 = M⁻¹ := by
    simpa only [A, zero_mul, add_zero] using (h.gramMatrix_exp_log_eq_inv hp).1
  have hlin_y : ∀ x : {x : X // v x ≠ 0},
      HasDerivAt (fun t : ℝ => Real.log (w x.val) + t * z x) (z x) 0 := fun x => by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (z x)).const_add (Real.log (w x.val))
  have hAdiff : ∀ i j, HasDerivAt (fun t => A t i j)
      (gramMatrix (fun x : {x : X // v x ≠ 0} => v x.val)
        (fun x => (1 - 2 / p) * z x * Real.exp ((1 - 2 / p) * Real.log (w x.val))) i j) 0 :=
    fun i j => by
      simp only [A, gramMatrix_apply]
      exact HasDerivAt.fun_sum fun x _ => by
        simpa only [zero_mul, add_zero, mul_comm (Real.exp _) ((1 - 2 / p) * z x)] using
          (((hlin_y x).const_mul (1 - 2 / p)).exp.mul_const (v x.val i)).mul_const (v x.val j)
  change HasDerivAt (fun t : ℝ => Real.log (A t).det +
    (2 / p - 1) * ∑ x : {x : X // v x ≠ 0}, Real.exp (Real.log (w x.val) + t * z x)) 0 0
  convert (hasDerivAt_log_det_of_entries (hA0 ▸ h.posDef.inv.det_pos.ne'.isUnit) hAdiff).fun_add
    (HasDerivAt.const_mul (2 / p - 1) <| HasDerivAt.fun_sum fun x _ => by
      simpa only [zero_mul, add_zero, mul_comm (Real.exp _) (z x)] using (hlin_y x).exp) using 1
  rw [hA0, nonsing_inv_nonsing_inv _ h.posDef.det_pos.ne'.isUnit, trace_mul_gramMatrix,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.sum_eq_zero fun x _ => by
    have hwx := h.pos_of_row_ne_zero x.property
    have heq_w : Real.exp ((1 - 2 / p) * Real.log (w x.val)) * (v x.val ⬝ᵥ (M *ᵥ v x.val)) =
        Real.exp (Real.log (w x.val)) := by
      rw [h.quadForm_eq_rpow hp x.property]
      real_log
    linear_combination (1 - 2 / p) * z x * heq_w).symm

/-- **Log-weight dual optimality for `0 < p < 2`**: for any Lewis pair `(M, w)` and spanning `v`,
`y* x = Real.log (w x.val)` is the **unique strict global minimizer** of `lewisLogDualObj v p`,
with exact optimal value `-Real.log M.det + (2 / p - 1) * |ι|`. -/
theorem IsLewisPair.log_dual_strict_min_of_lt_two {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ}
    {w : X → ℝ} (h : IsLewisPair v p M w) (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0)
    (hp : 0 < p) (hp2 : p < 2) :
    let ystar : {x : X // v x ≠ 0} → ℝ := fun x => Real.log (w x.val)
    lewisLogDualObj v p ystar = -Real.log M.det + (2 / p - 1) * Fintype.card ι ∧
      ∀ y : {x : X // v x ≠ 0} → ℝ, y ≠ ystar →
        lewisLogDualObj v p ystar < lewisLogDualObj v p y := by
  let ystar : {x : X // v x ≠ 0} → ℝ := fun x => Real.log (w x.val)
  refine ⟨(h.gramMatrix_exp_log_eq_inv hp).2, fun y hy => ?_⟩
  let z : {x : X // v x ≠ 0} → ℝ := y - ystar
  let φ : ℝ → ℝ := fun t => lewisLogDualObj v p (ystar + t • z)
  have hφ_sconv : StrictConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun s _ t _ hst a b ha hb hab => ?_⟩
    have harg : ystar + (a * s + b * t) • z = a • (ystar + s • z) + b • (ystar + t • z) :=
      funext fun x => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination ystar x * hab.symm
    have hneq : ystar + s • z ≠ ystar + t • z := fun heq => hy <| funext fun x => by
      have h0 := congrFun heq x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (s - t) * z x = 0)).resolve_left
        (sub_ne_zero.mpr hst))
    simpa only [φ, smul_eq_mul, harg] using (strictConvexOn_lewisLogDualObj_of_lt_two v hv hp hp2).2
      (Set.mem_univ _) (Set.mem_univ _) hneq ha hb hab
  simpa only [φ, zero_smul, add_zero, one_smul, z, add_sub_cancel] using
    strict_min_of_strictConvexOn_hasDerivAt_zero hφ_sconv (h.hasDerivAt_lewisLogDualObj_line hp z)

/-- **Uniqueness of `ℓ_p` Lewis pairs across all `p ∈ (0, ∞)`** (Lewis, 1978, Theorem 1). -/
theorem IsLewisPair.unique {v : X → ι → ℝ} {p : ℝ} {M₁ M₂ : Matrix ι ι ℝ} {w₁ w₂ : X → ℝ}
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) (hp : 0 < p)
    (h₁ : IsLewisPair v p M₁ w₁) (h₂ : IsLewisPair v p M₂ w₂) :
    M₁ = M₂ ∧ w₁ = w₂ := by
  suffices hM : M₁ = M₂ from
    ⟨hM, funext fun x => by rw [h₁.weight_eq x, h₂.weight_eq x, hM]⟩
  rcases lt_trichotomy p 2 with hlt | rfl | hgt
  · have hy : (fun x : {x : X // v x ≠ 0} => Real.log (w₁ x.val)) =
        fun x => Real.log (w₂ x.val) := by
      by_contra hne
      linarith [(h₁.log_dual_strict_min_of_lt_two hv hp hlt).2 _ (Ne.symm hne),
        (h₂.log_dual_strict_min_of_lt_two hv hp hlt).2 _ hne]
    have hw : w₁ = w₂ := funext fun x => by
      by_cases hx : v x = 0
      · rw [h₁.eq_zero_of_row_zero hp hx, h₂.eq_zero_of_row_zero hp hx]
      · exact Real.log_injOn_pos (h₁.pos_of_row_ne_zero hx) (h₂.pos_of_row_ne_zero hx)
          (congrFun hy ⟨x, hx⟩)
    rw [← h₁.gramMatrix_inv, hw, h₂.gramMatrix_inv]
  · rw [((isLewisPair_two_iff v M₁ w₁).mp h₁).2.1, ((isLewisPair_two_iff v M₂ w₂).mp h₂).2.1]
  · have hw₁₂ := lewis_weak_duality_of_two_lt v hgt h₁.posDef
      (lewisRowWeight_nonneg v p (h₂.nonneg hp)) (h₂.inv_eq ▸ h₂.posDef.inv)
    have hw₂₁ := lewis_weak_duality_of_two_lt v hgt h₂.posDef
      (lewisRowWeight_nonneg v p (h₁.nonneg hp)) (h₁.inv_eq ▸ h₁.posDef.inv)
    have h1 := hw₁₂.2
      (by linarith [h₁.strong_duality_of_two_lt hgt, h₂.strong_duality_of_two_lt hgt])
    rwa [h₂.gramMatrix_inv] at h1

/-- **Existence and uniqueness** of the `ℓ_p` Lewis pair `(M, w)` for every `p > 0` and
spanning `v : X → ι → ℝ`. -/
theorem existsUnique_lewisPair (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) {p : ℝ} (hp : 0 < p) :
    ∃! pair : Matrix ι ι ℝ × (X → ℝ), IsLewisPair v p pair.fst pair.snd := by
  obtain ⟨M, w, h, _⟩ := exists_lewisPair v hv hp
  exact ⟨(M, w), h, fun ⟨M', w'⟩ h' => Prod.ext (h'.unique hv hp h).1 (h'.unique hv hp h).2⟩

/-- Any `ℓ_p` Lewis matrix `M` globally maximizes `det` over
`{N ⪰ 0 | ∑ x, (v x ⬝ᵥ N v x) ^ (p / 2) ≤ |ι|}`. -/
theorem IsLewisPair.isMax_det {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) (hp : 0 < p)
    {N : Matrix ι ι ℝ} (hN : N.PosSemidef)
    (hsum : ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) ≤ Fintype.card ι) :
    N.det ≤ M.det := by
  obtain ⟨Mopt, wopt, hopt, hmax⟩ := exists_lewisPair v hv hp
  exact (h.unique hv hp hopt).1.symm ▸ hmax N hN hsum

end DualityAndUniqueness

section BanachMazurAndSensitivity

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Shared pointwise approximate Lewis bound for all `p > 0`:
`|v x ⬝ᵥ u| ^ p ≤ c * w x * (u ⬝ᵥ G *ᵥ u) ^ (p / 2)` for every `x`. -/
private theorem approx_lewis_pointwise_bound (v : X → ι → ℝ) {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hG : (gramMatrix v (lewisRowWeight v p w)).PosDef)
    (hres : ∀ x, v x ≠ 0 →
      (v x ⬝ᵥ ((gramMatrix v (lewisRowWeight v p w))⁻¹ *ᵥ v x)) ^ (p / 2) ≤ c * w x)
    (u : ι → ℝ) (x : X) :
    |v x ⬝ᵥ u| ^ p ≤ c * w x * (u ⬝ᵥ (gramMatrix v (lewisRowWeight v p w) *ᵥ u)) ^ (p / 2) := by
  set G := gramMatrix v (lewisRowWeight v p w)
  set E := u ⬝ᵥ (G *ᵥ u)
  have hE_nn : 0 ≤ E := quad_nonneg hG.posSemidef u
  rcases (abs_nonneg (v x ⬝ᵥ u)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hp.ne']
    exact mul_nonneg (mul_nonneg hc.le (hw x)) (Real.rpow_nonneg hE_nn _)
  · have hx : v x ≠ 0 := fun h => by simp [h] at hpos
    have hcs := sq_dotProduct_le_leverageScore_mul hG u x
    rw [dotProduct_comm u (v x), ← sq_abs (v x ⬝ᵥ u)] at hcs
    have hq_pos : 0 < v x ⬝ᵥ (G⁻¹ *ᵥ v x) :=
      pos_of_mul_pos_left ((pow_pos hpos 2).trans_le hcs) hE_nn
    have hE_pos : 0 < E :=
      pos_of_mul_pos_right ((pow_pos hpos 2).trans_le hcs) (leverageScore_nonneg hG x)
    have hres' : (v x ⬝ᵥ (G⁻¹ *ᵥ v x)) ^ (p / 2) ≤ c * w x := hres x hx
    have hwx_pos : 0 < w x :=
      pos_of_mul_pos_right ((Real.rpow_pos_of_pos hq_pos _).trans_le hres') hc.le
    change |v x ⬝ᵥ u| ^ 2 ≤ (v x ⬝ᵥ (G⁻¹ *ᵥ v x)) * E at hcs
    change |v x ⬝ᵥ u| ^ p ≤ c * w x * E ^ (p / 2)
    real_log [hcs, hres']

/-- Shared `p = 2` boundary case for `approx_lewis_bm_of_two_le` and `approx_lewis_bm_of_le_two`. -/
private theorem approx_lewis_bm_two (v : X → ι → ℝ) {c : ℝ} (hc : 0 < c)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hG : (gramMatrix v (lewisRowWeight v 2 w)).PosDef)
    (hres : ∀ x, v x ≠ 0 →
      (v x ⬝ᵥ ((gramMatrix v (lewisRowWeight v 2 w))⁻¹ *ᵥ v x)) ^ ((2 : ℝ) / 2) ≤ c * w x)
    (u : ι → ℝ) :
    (u ⬝ᵥ (gramMatrix v (lewisRowWeight v 2 w) *ᵥ u) = ∑ x, |v x ⬝ᵥ u| ^ (2 : ℝ)) ∧
    (∀ x, |v x ⬝ᵥ u| ^ (2 : ℝ) ≤ c * w x * ∑ y, |v y ⬝ᵥ u| ^ (2 : ℝ)) := by
  have hE_eq : u ⬝ᵥ (gramMatrix v (lewisRowWeight v 2 w) *ᵥ u) = ∑ x, |v x ⬝ᵥ u| ^ (2 : ℝ) := by
    rw [dotProduct_gramMatrix_mulVec]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : v x = 0
    · simp [hx]
    · simp [lewisRowWeight_of_ne_zero v 2 w hx]
  refine ⟨hE_eq, fun x => ?_⟩
  simpa only [div_self (two_ne_zero (α := ℝ)), Real.rpow_one, hE_eq] using
    approx_lewis_pointwise_bound v two_pos hc hw hG hres u x

/-- **Approximate multiplicative Lewis Banach–Mazur & sensitivity certificate (`p ≥ 2`)**:
for nonnegative `w` (`w x > 0` whenever `v x ≠ 0`) with `G = gramMatrix v (lewisRowWeight v p w)`
positive definite and multiplicative upper residual `(v x ⬝ᵥ G⁻¹ v x) ^ (p / 2) ≤ c * w x`
(`c > 0`, for all `v x ≠ 0`), every `u : ι → ℝ` satisfies (with `E = u ⬝ᵥ G *ᵥ u` and
`S = ∑ x, w x`):
1. `∑ x, |v x ⬝ᵥ u| ^ p ≤ c ^ (1 - 2 / p) * E ^ (p / 2)`;
2. `E ^ (p / 2) ≤ S ^ (p / 2 - 1) * ∑ x, |v x ⬝ᵥ u| ^ p`;
3. `|v x ⬝ᵥ u| ^ p ≤ c * w x * S ^ (p / 2 - 1) * ∑ y, |v y ⬝ᵥ u| ^ p` for every `x`. -/
theorem approx_lewis_bm_of_two_le (v : X → ι → ℝ) {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hw_pos : ∀ x, v x ≠ 0 → 0 < w x)
    (hG : (gramMatrix v (lewisRowWeight v p w)).PosDef)
    (hres : ∀ x, v x ≠ 0 →
      (v x ⬝ᵥ ((gramMatrix v (lewisRowWeight v p w))⁻¹ *ᵥ v x)) ^ (p / 2) ≤ c * w x)
    (u : ι → ℝ) :
    let G := gramMatrix v (lewisRowWeight v p w)
    let E := u ⬝ᵥ (G *ᵥ u)
    let S := ∑ x, w x
    (∑ x, |v x ⬝ᵥ u| ^ p ≤ c ^ (1 - 2 / p) * E ^ (p / 2)) ∧
    (E ^ (p / 2) ≤ S ^ (p / 2 - 1) * ∑ x, |v x ⬝ᵥ u| ^ p) ∧
    (∀ x, |v x ⬝ᵥ u| ^ p ≤ c * w x * S ^ (p / 2 - 1) * ∑ y, |v y ⬝ᵥ u| ^ p) := by
  intro G E S
  have hp0 : 0 < p := by linarith
  have hE_nn : 0 ≤ E := quad_nonneg hG.posSemidef u
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ => hw x
  have hpoint : ∀ x, |v x ⬝ᵥ u| ^ p ≤ c * w x * E ^ (p / 2) :=
    approx_lewis_pointwise_bound v hp0 hc hw hG hres u
  rcases hp.eq_or_lt with rfl | hpgt
  · obtain ⟨hE_eq, hsens⟩ := approx_lewis_bm_two v hc hw hG hres u
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, sub_self, Real.rpow_zero, Real.rpow_one,
      one_mul, mul_one]
    exact ⟨hE_eq.ge, hE_eq.le, hsens⟩
  · have h1 : ∑ x, |v x ⬝ᵥ u| ^ p ≤ c ^ (1 - 2 / p) * E ^ (p / 2) := by
      refine (Finset.sum_le_sum (g := fun x => c ^ (1 - 2 / p) * E ^ (p / 2 - 1) *
          (lewisRowWeight v p w x * (v x ⬝ᵥ u) ^ 2)) fun x _ => ?_).trans_eq <| by
        rw [← Finset.mul_sum, ← dotProduct_gramMatrix_mulVec, mul_assoc,
          ← Real.rpow_add_one' hE_nn (by linarith : p / 2 - 1 + 1 ≠ 0), sub_add_cancel]
      rcases (abs_nonneg (v x ⬝ᵥ u)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp0.ne']
        exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hE_nn _))
          (mul_nonneg (lewisRowWeight_nonneg v p hw x) (sq_nonneg _))
      · have hx : v x ≠ 0 := fun h => by simp [h] at hpos
        have hwx : 0 < w x := hw_pos x hx
        have hpt := hpoint x
        have hEpos : 0 < E := hE_nn.lt_of_ne' fun h => by
          rw [h, Real.zero_rpow (by positivity), mul_zero] at hpt
          linarith [Real.rpow_pos_of_pos hpos p]
        rw [lewisRowWeight_of_ne_zero v p w hx, ← sq_abs (v x ⬝ᵥ u)]
        real_log [hpt]
    have h2 : E ^ (p / 2) ≤ S ^ (p / 2 - 1) * ∑ x, |v x ⬝ᵥ u| ^ p := by
      have hsum_nn : 0 ≤ ∑ x, |v x ⬝ᵥ u| ^ p := Finset.sum_nonneg fun _ _ => by positivity
      have hE_le : E ≤ S ^ (1 - 2 / p) * (∑ x, |v x ⬝ᵥ u| ^ p) ^ (2 / p) := by
        rw [show E = ∑ x, lewisRowWeight v p w x * (v x ⬝ᵥ u) ^ 2 from
          dotProduct_gramMatrix_mulVec v _ u]
        refine (Finset.sum_le_sum fun x _ => ?_).trans (Finset.sum_rpow_mul_rpow_le univ (f := w)
          (g := fun x => |v x ⬝ᵥ u| ^ p) (fun x _ => hw x) (fun _ _ => by positivity)
          (a := 1 - 2 / p) (b := 2 / p) (sub_pos.mpr ((div_lt_one hp0).mpr hpgt))
          (by positivity) (by ring))
        by_cases hx : v x = 0
        · rw [hx, zero_dotProduct, zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg (Real.rpow_nonneg (hw x) _) (Real.rpow_nonneg (by positivity) _)
        · rw [lewisRowWeight_of_ne_zero v p w hx, ← Real.rpow_mul (abs_nonneg _),
            show p * (2 / p) = 2 by field_simp, Real.rpow_two, sq_abs]
      exact (Real.rpow_le_rpow hE_nn hE_le (by positivity)).trans_eq <| by
        rw [Real.mul_rpow (Real.rpow_nonneg hS_nn _) (Real.rpow_nonneg hsum_nn _),
          ← Real.rpow_mul hS_nn, ← Real.rpow_mul hsum_nn,
          show (1 - 2 / p) * (p / 2) = p / 2 - 1 by field_simp,
          show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]
    exact ⟨h1, h2, fun x => (hpoint x).trans <| by
      rw [mul_assoc (c * w x)]
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le (hw x))⟩

/-- **Approximate multiplicative Lewis Banach–Mazur & sensitivity certificate (`0 < p ≤ 2`)**:
for nonnegative `w` (`w x > 0` whenever `v x ≠ 0`) with `G = gramMatrix v (lewisRowWeight v p w)`
positive definite and multiplicative upper residual `(v x ⬝ᵥ G⁻¹ v x) ^ (p / 2) ≤ c * w x`
(`c > 0`, for all `v x ≠ 0`), every `u : ι → ℝ` satisfies (with `E = u ⬝ᵥ G *ᵥ u` and
`S = ∑ x, w x`):
1. `E ^ (p / 2) ≤ c ^ (2 / p - 1) * ∑ x, |v x ⬝ᵥ u| ^ p`;
2. `∑ x, |v x ⬝ᵥ u| ^ p ≤ S ^ (1 - p / 2) * E ^ (p / 2)`;
3. `|v x ⬝ᵥ u| ^ p ≤ c ^ (2 / p) * w x * ∑ y, |v y ⬝ᵥ u| ^ p` for every `x`. -/
theorem approx_lewis_bm_of_le_two (v : X → ι → ℝ) {p c : ℝ} (hp : 0 < p) (hp2 : p ≤ 2)
    (hc : 0 < c) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hw_pos : ∀ x, v x ≠ 0 → 0 < w x)
    (hG : (gramMatrix v (lewisRowWeight v p w)).PosDef)
    (hres : ∀ x, v x ≠ 0 →
      (v x ⬝ᵥ ((gramMatrix v (lewisRowWeight v p w))⁻¹ *ᵥ v x)) ^ (p / 2) ≤ c * w x)
    (u : ι → ℝ) :
    let G := gramMatrix v (lewisRowWeight v p w)
    let E := u ⬝ᵥ (G *ᵥ u)
    let S := ∑ x, w x
    (E ^ (p / 2) ≤ c ^ (2 / p - 1) * ∑ x, |v x ⬝ᵥ u| ^ p) ∧
    (∑ x, |v x ⬝ᵥ u| ^ p ≤ S ^ (1 - p / 2) * E ^ (p / 2)) ∧
    (∀ x, |v x ⬝ᵥ u| ^ p ≤ c ^ (2 / p) * w x * ∑ y, |v y ⬝ᵥ u| ^ p) := by
  intro G E S
  have hE_nn : 0 ≤ E := quad_nonneg hG.posSemidef u
  have hpoint : ∀ x, |v x ⬝ᵥ u| ^ p ≤ c * w x * E ^ (p / 2) :=
    approx_lewis_pointwise_bound v hp hc hw hG hres u
  rcases hp2.eq_or_lt with rfl | hplt
  · obtain ⟨hE_eq, hsens⟩ := approx_lewis_bm_two v hc hw hG hres u
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
    exact ⟨hE_eq.le, hE_eq.ge, hsens⟩
  · have h1 : E ^ (p / 2) ≤ c ^ (2 / p - 1) * ∑ x, |v x ⬝ᵥ u| ^ p := by
      rcases hE_nn.eq_or_lt with hE0 | hEpos
      · rw [← hE0, Real.zero_rpow (by positivity)]
        exact mul_nonneg (Real.rpow_nonneg hc.le _) (Finset.sum_nonneg fun _ _ => by positivity)
      have hE_le : E ≤ c ^ (2 / p - 1) * E ^ (1 - p / 2) * ∑ x, |v x ⬝ᵥ u| ^ p := by
        conv_lhs => rw [show E = ∑ x, lewisRowWeight v p w x * (v x ⬝ᵥ u) ^ 2 from
          dotProduct_gramMatrix_mulVec v _ u]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rcases (abs_nonneg (v x ⬝ᵥ u)).eq_or_lt with h0 | hpos
        · rw [← sq_abs, ← h0, zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hEpos.le _))
            (by positivity)
        · have hx : v x ≠ 0 := fun h => by simp [h] at hpos
          have hwx : 0 < w x := hw_pos x hx
          rw [lewisRowWeight_of_ne_zero v p w hx, ← sq_abs (v x ⬝ᵥ u)]
          real_log [hpoint x]
      have hsum_pos : 0 < ∑ x, |v x ⬝ᵥ u| ^ p :=
        pos_of_mul_pos_right (hEpos.trans_le hE_le) (by positivity)
      real_log [hE_le]
    have h2 : ∑ x, |v x ⬝ᵥ u| ^ p ≤ S ^ (1 - p / 2) * E ^ (p / 2) := by
      refine (Finset.sum_le_sum fun x _ => ?_).trans <| by
        simpa only [← dotProduct_gramMatrix_mulVec] using Finset.sum_rpow_mul_rpow_le univ (f := w)
          (g := fun x => lewisRowWeight v p w x * (v x ⬝ᵥ u) ^ 2) (fun x _ => hw x)
          (fun x _ => mul_nonneg (lewisRowWeight_nonneg v p hw x) (sq_nonneg _))
          (a := 1 - p / 2) (b := p / 2) (by linarith) (by positivity) (by ring)
      rcases (abs_nonneg (v x ⬝ᵥ u)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp.ne']
        exact mul_nonneg (Real.rpow_nonneg (hw x) _)
          (Real.rpow_nonneg (mul_nonneg (lewisRowWeight_nonneg v p hw x) (sq_nonneg _)) _)
      · have hx : v x ≠ 0 := fun h => by simp [h] at hpos
        have hwx : 0 < w x := hw_pos x hx
        rw [lewisRowWeight_of_ne_zero v p w hx, ← sq_abs (v x ⬝ᵥ u)]
        exact (by real_log : |v x ⬝ᵥ u| ^ p = _).le
    exact ⟨h1, h2, fun x => (hpoint x).trans <|
      (mul_le_mul_of_nonneg_left h1 (mul_nonneg hc.le (hw x))).trans_eq
        (by linear_combination w x * (∑ y, |v y ⬝ᵥ u| ^ p) *
          (by real_log : c * c ^ (2 / p - 1) = c ^ (2 / p)))⟩

/-- **Lewis (1978) `ℓ_p ↔ ℓ_2` change-of-measure & Cohen–Peng (2015) sensitivity (`p ≥ 2`)**:
for an exact `ℓ_p` Lewis pair `(M, w)` and every `u : ι → ℝ`, letting `E = u ⬝ᵥ M⁻¹ *ᵥ u`:
* `∑ x, |v x ⬝ᵥ u| ^ p ≤ E ^ (p / 2) ≤ |ι| ^ (p / 2 - 1) * ∑ x, |v x ⬝ᵥ u| ^ p`;
* `|v x ⬝ᵥ u| ^ p ≤ |ι| ^ (p / 2 - 1) * w x * ∑ y, |v y ⬝ᵥ u| ^ p`. -/
theorem IsLewisPair.bm_of_two_le {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 2 ≤ p) (u : ι → ℝ) :
    (∑ x, |v x ⬝ᵥ u| ^ p ≤ (u ⬝ᵥ (M⁻¹ *ᵥ u)) ^ (p / 2)) ∧
    ((u ⬝ᵥ (M⁻¹ *ᵥ u)) ^ (p / 2) ≤ (Fintype.card ι : ℝ) ^ (p / 2 - 1) * ∑ x, |v x ⬝ᵥ u| ^ p) ∧
    (∀ x, |v x ⬝ᵥ u| ^ p ≤ (Fintype.card ι : ℝ) ^ (p / 2 - 1) * w x * ∑ y, |v y ⬝ᵥ u| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hres := approx_lewis_bm_of_two_le v hp one_pos (h.nonneg hp0)
    (fun _ => h.pos_of_row_ne_zero) (h.inv_eq ▸ h.posDef.inv)
    (fun x _ => by rw [h.gramMatrix_inv, ← h.weight_eq x, one_mul]) u
  simp only [← h.inv_eq, h.sum_weights_eq_card hp0, Real.one_rpow, one_mul] at hres
  exact ⟨hres.1, hres.2.1, fun x => by linarith [hres.2.2 x]⟩

/-- **Lewis (1978) `ℓ_p ↔ ℓ_2` change-of-measure & Cohen–Peng (2015) sensitivity (`0 < p ≤ 2`)**:
for an exact `ℓ_p` Lewis pair `(M, w)` and every `u : ι → ℝ`, letting `E = u ⬝ᵥ M⁻¹ *ᵥ u`:
* `E ^ (p / 2) ≤ ∑ x, |v x ⬝ᵥ u| ^ p ≤ |ι| ^ (1 - p / 2) * E ^ (p / 2)`;
* `|v x ⬝ᵥ u| ^ p ≤ w x * ∑ y, |v y ⬝ᵥ u| ^ p` (no dimension factor for `p ≤ 2`). -/
theorem IsLewisPair.bm_of_le_two {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) (hp2 : p ≤ 2) (u : ι → ℝ) :
    ((u ⬝ᵥ (M⁻¹ *ᵥ u)) ^ (p / 2) ≤ ∑ x, |v x ⬝ᵥ u| ^ p) ∧
    (∑ x, |v x ⬝ᵥ u| ^ p ≤ (Fintype.card ι : ℝ) ^ (1 - p / 2) * (u ⬝ᵥ (M⁻¹ *ᵥ u)) ^ (p / 2)) ∧
    (∀ x, |v x ⬝ᵥ u| ^ p ≤ w x * ∑ y, |v y ⬝ᵥ u| ^ p) := by
  have hres := approx_lewis_bm_of_le_two v hp hp2 one_pos (h.nonneg hp)
    (fun _ => h.pos_of_row_ne_zero) (h.inv_eq ▸ h.posDef.inv)
    (fun x _ => by rw [h.gramMatrix_inv, ← h.weight_eq x, one_mul]) u
  simpa only [← h.inv_eq, h.sum_weights_eq_card hp, Real.one_rpow, one_mul] using hres

omit [DecidableEq ι] in
/-- **Rank-general `ℓ_p` Lewis weights** (no full-column-rank assumption): for *any* finite family
`v : X → ι → ℝ` with `r = Module.finrank ℝ (Submodule.span ℝ (Set.range v))` and any `p > 0`,
there exist weights `w : X → ℝ` with `0 ≤ w x`, `0 < w x ↔ v x ≠ 0`, `∑ x, w x = r`, and exact
`ℓ_p ↔ ℓ_2` sensitivity bounds (parameterized by `r` instead of `|ι|`). -/
theorem exists_lewis_weights_general (v : X → ι → ℝ) {p : ℝ} (hp : 0 < p) :
    let r := Module.finrank ℝ (Submodule.span ℝ (Set.range v))
    ∃ w : X → ℝ,
      (∀ x, 0 ≤ w x) ∧
      (∀ x, 0 < w x ↔ v x ≠ 0) ∧
      (∑ x, w x = r) ∧
      (∀ x, w x ≤ 1) ∧
      (∀ (u : ι → ℝ) (x : X),
        |v x ⬝ᵥ u| ^ p ≤
          (if p ≤ 2 then 1 else (r : ℝ) ^ (p / 2 - 1)) * w x * ∑ y, |v y ⬝ᵥ u| ^ p) := by
  set S := Submodule.span ℝ (Set.range v)
  set r := Module.finrank ℝ S
  let b : Module.Basis (Fin r) ℝ S := Module.finBasis ℝ S
  let v' : X → Fin r → ℝ := fun x => (b.repr ⟨v x, Submodule.subset_span ⟨x, rfl⟩⟩ : Fin r → ℝ)
  have hv'_zero : ∀ x, v' x = 0 ↔ v x = 0 := fun x =>
    ⟨fun h0 => congrArg Subtype.val
       ((map_eq_zero_iff _ b.repr.injective).mp (Finsupp.ext (congrFun h0))),
     fun h0 => funext fun i => by
       simp only [v', show (⟨v x, Submodule.subset_span ⟨x, rfl⟩⟩ : S) = 0 from Subtype.ext h0,
         map_zero, FunLike.coe_zero, Pi.zero_apply]⟩
  have hv'_span : ∀ u' : Fin r → ℝ, (∀ x, v' x ⬝ᵥ u' = 0) → u' = 0 := fun u' hu' => by
    let φ : S →ₗ[ℝ] ℝ :=
      { toFun := fun s => (b.repr s : Fin r → ℝ) ⬝ᵥ u'
        map_add' := fun s t => by simp [map_add, add_dotProduct]
        map_smul' := fun c s => by simp [map_smul, smul_dotProduct] }
    have hφ0 : ∀ s : S, φ s = 0 := fun ⟨y, hy⟩ =>
      Submodule.span_induction (p := fun y hy => φ ⟨y, hy⟩ = 0)
        (fun _ ⟨x, hx⟩ => hx ▸ hu' x) (map_zero φ)
        (fun a c ha_mem hc_mem ha hc => by
          rw [show (⟨a + c, Submodule.add_mem _ ha_mem hc_mem⟩ : S) =
              ⟨a, ha_mem⟩ + ⟨c, hc_mem⟩ from rfl,
            map_add, ha, hc, add_zero])
        (fun c a ha_mem ha => by
          rw [show (⟨c • a, Submodule.smul_mem _ c ha_mem⟩ : S) = c • ⟨a, ha_mem⟩ from rfl,
            map_smul, ha, smul_zero]) hy
    funext i
    simpa [φ, dotProduct, Finsupp.single_apply] using hφ0 (b i)
  obtain ⟨M', w, hL, _⟩ := exists_lewisPair v' hv'_span hp
  refine ⟨w, hL.nonneg hp, fun x => (hL.pos_iff hp x).trans (not_congr (hv'_zero x)),
    by simpa only [Fintype.card_fin] using hL.sum_weights_eq_card hp,
    hL.weight_le_one hp, fun u x => ?_⟩
  let u' : Fin r → ℝ := fun i => (b i : ι → ℝ) ⬝ᵥ u
  have hdot : ∀ y : X, v y ⬝ᵥ u = v' y ⬝ᵥ u' := fun y => by
    rw [show v y = ∑ i : Fin r, v' y i • (b i : ι → ℝ) by
        simpa only [v', Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr ⟨v y, Submodule.subset_span ⟨y, rfl⟩⟩).symm,
      sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, u', Finset.mul_sum, mul_assoc]
  simp_rw [hdot]
  split_ifs with hle
  · rw [one_mul]
    exact (hL.bm_of_le_two hp hle u').2.2 x
  · simpa only [Fintype.card_fin] using (hL.bm_of_two_le (le_of_not_ge hle) u').2.2 x

end BanachMazurAndSensitivity

end Cslib.ForMathlib.Matrix
