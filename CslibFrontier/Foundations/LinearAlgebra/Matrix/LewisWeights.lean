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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Finite-Dimensional `ℓ_p` Lewis Weights: Existence, Uniqueness, and Duality

This module formalizes the finite-dimensional `ℓ_p` Lewis-weight theory (Lewis, 1978, Theorem 1;
Cohen and Peng, 2015) for **all** real exponents `p ∈ (0, ∞)` using purely finite-dimensional
compactness, Jacobi's formula, weighted AM–GM, and Cauchy–Binet convexity—with zero
infinite-dimensional Banach machinery or KKT constraint qualifications.

Special care is taken with the two classical boundary hazards:
1. **Zero rows for `p ∈ (0, 2)`:** `Matrix.lewisRowWeight` explicitly assigns `0` when `v x = 0`,
   so negative exponents `1 - 2 / p < 0` never rely on `0 ^ (neg) = 0`.
2. **Primal non-concavity for `p ∈ (0, 2)`:** `M ↦ (p/2) log det M - ∑ (v_xᵀ M v_x)^{p/2}` is
   *not* concave when `p < 2`. Existence still follows from compactness + 1D Fermat stationarity
   of the unconstrained scale-invariant functional `Ψ_p(M)`. Uniqueness is split into three clean
   regimes:
   * `p > 2`: exact primal–dual strong duality via Young's inequality and `log det` trace bounds;
   * `p = 2`: direct reduction to ordinary leverage scores `M = (gramMatrix v 1)⁻¹`;
   * `0 < p < 2`: strict global minimality in log-weight coordinates `y_x = log w_x` for
     `lewisLogDualObj`, proved strictly convex via `Matrix.convexOn_log_det_gramMatrix_exp`
     (Cauchy–Binet + weighted AM–GM) plus `strictConvexOn_exp`.

## Main definitions

* `Matrix.lewisRowWeight`: zero-row-safe weight `if v x = 0 then 0 else (w x) ^ (1 - 2 / p)`.
* `Matrix.IsLewisPair`: exact `ℓ_p` Lewis ellipsoid and weight pair `(M, w)`.
* `Matrix.lewisPrimalObj`, `Matrix.lewisDualObj`: primal and dual objectives for `p > 2`.
* `Matrix.lewisLogDualObj`: strictly convex log-weight dual objective for `0 < p < 2`.

## Main results

* `Matrix.IsLewisPair.eq_weightedLeverage`, `Matrix.IsLewisPair.sum_weights_eq_card`,
  `Matrix.IsLewisPair.weight_le_one`: fixed-point leverage characterization `w_x = τ_x`,
  trace normalization `∑ x, w x = |ι|`, and `0 ≤ w x ≤ 1`.
* `Matrix.IsLewisPair.map_mulVec`, `Matrix.IsLewisPair.smul_scale`: `GL(ι, ℝ)` and uniform
  scaling invariance.
* `Matrix.exists_lewisPair`: existence of `(M, w)` for every `p > 0` and spanning `v`, with
  `M` globally maximizing `det` on `{N ⪰ 0 | ∑ (v_xᵀ N v_x)^{p/2} ≤ |ι|}`.
* `Matrix.lewis_weak_duality_of_two_lt`, `Matrix.IsLewisPair.strong_duality_of_two_lt`:
  exact weak and strong primal–dual inequality for `p > 2`.
* `Matrix.strictConvexOn_lewisLogDualObj_of_lt_two`,
  `Matrix.IsLewisPair.log_dual_strict_min_of_lt_two`: strict convexity and unique global
  minimality of `y_x = log w_x` for `0 < p < 2`.
* `Matrix.IsLewisPair.unique`, `Matrix.existsUnique_lewisPair`: full-range uniqueness (`p > 0`).
* `Matrix.isLewisPair_two_iff`: identification at `p = 2` with ordinary leverage scores.
* `Matrix.approx_lewis_bm_of_two_le`, `Matrix.approx_lewis_bm_of_le_two`: quantitative
  multiplicative approximate Lewis Banach–Mazur & `ℓ_p` sensitivity certificates.
* `Matrix.IsLewisPair.bm_of_two_le`, `Matrix.IsLewisPair.bm_of_le_two`:
  exact Lewis (1978) `ℓ_p ↔ ℓ_2` change-of-measure and Cohen–Peng (2015) `ℓ_p` sensitivity bounds.
* `Matrix.exists_lewis_weights_general`: rank-deficient extension via projection onto
  `Submodule.span ℝ (Set.range v)` with `∑ x, w x = rank(v)`.
-/

open Finset Filter Topology
open scoped BigOperators

public section

namespace Matrix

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
  classical dsimp only [lewisRowWeight]; split_ifs; rfl

omit [Fintype X] [Fintype ι] [DecidableEq ι] in
lemma lewisRowWeight_of_ne_zero (v : X → ι → ℝ) (p : ℝ) (w : X → ℝ) {x : X} (hx : v x ≠ 0) :
    lewisRowWeight v p w x = (w x) ^ (1 - 2 / p) := by
  classical dsimp only [lewisRowWeight]; split_ifs with h
  · exact (hx h).elim
  · rfl

omit [Fintype X] [Fintype ι] [DecidableEq ι] in
lemma lewisRowWeight_nonneg (v : X → ι → ℝ) (p : ℝ) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (x : X) :
    0 ≤ lewisRowWeight v p w x := by
  by_cases hx : v x = 0
  · rw [lewisRowWeight_of_eq_zero v p w hx]
  · rw [lewisRowWeight_of_ne_zero v p w hx]; exact Real.rpow_nonneg (hw x) _

namespace IsLewisPair

theorem eq_zero_of_row_zero {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) {x : X} (hx : v x = 0) : w x = 0 := by
  rw [h.weight_eq x, hx, mulVec_zero, dotProduct_zero, Real.zero_rpow (by positivity)]

theorem pos_of_row_ne_zero {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) {x : X} (hx : v x ≠ 0) : 0 < w x := by
  rw [h.weight_eq x]
  have hq : 0 < v x ⬝ᵥ (M *ᵥ v x) := by
    simpa only [star_trivial] using h.posDef.dotProduct_mulVec_pos hx
  exact Real.rpow_pos_of_pos hq _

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
  have hq : 0 < v x ⬝ᵥ (M *ᵥ v x) := by
    simpa only [star_trivial] using h.posDef.dotProduct_mulVec_pos hx
  rw [h.weight_eq x]
  real_log

/-- Fixed-point leverage characterization (Cohen and Peng, 2015):
`w x = weightedLeverage v (lewisRowWeight v p w) x`. -/
theorem eq_weightedLeverage {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) (x : X) :
    w x = weightedLeverage v (lewisRowWeight v p w) x := by
  rw [weightedLeverage, leverageScore, ← h.inv_eq,
    nonsing_inv_nonsing_inv _ h.posDef.det_pos.ne'.isUnit]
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
  calc ∑ x, w x = ∑ x, weightedLeverage v (lewisRowWeight v p w) x :=
        Finset.sum_congr rfl fun x _ => h.eq_weightedLeverage hp x
    _ = Fintype.card ι := sum_weightedLeverage_eq_card v hcov_pd.det_pos.ne'.isUnit

/-- Every `ℓ_p` Lewis weight satisfies `w x ≤ 1`. -/
theorem weight_le_one {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) (hp : 0 < p) (x : X) : w x ≤ 1 := by
  rw [h.eq_weightedLeverage hp x]
  exact weightedLeverage_le_one v (lewisRowWeight_nonneg v p (h.nonneg hp))
    (h.inv_eq ▸ h.posDef.inv) x

/-- `GL(ι, ℝ)` invariance of `ℓ_p` Lewis weights: transforming `v x ↦ T *ᵥ v x` transforms
`M ↦ T⁻¹ᵀ * M * T⁻¹` and leaves `w` unchanged. -/
theorem map_mulVec {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ} {w : X → ℝ}
    (h : IsLewisPair v p M w) {T : Matrix ι ι ℝ} (hT : IsUnit T.det) :
    IsLewisPair (fun x => T *ᵥ v x) p (T⁻¹ᵀ * M * T⁻¹) w := by
  have hTinv_unit : IsUnit T⁻¹ := (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact hT.inv
  have hTinvT_unit : IsUnit T⁻¹ᵀ := (isUnit_iff_isUnit_det _).mpr <| by
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']; exact hT.inv
  have hM'pd : (T⁻¹ᵀ * M * T⁻¹).PosDef := by
    have hstar : star T⁻¹ᵀ = T⁻¹ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    simpa only [hstar] using (IsUnit.posDef_star_right_conjugate_iff hTinvT_unit).mpr h.posDef
  have hrow : lewisRowWeight (fun x => T *ᵥ v x) p w = lewisRowWeight v p w := by
    funext x
    have hiff : T *ᵥ v x = 0 ↔ v x = 0 :=
      ⟨fun h0 => by
        have := congrArg (T⁻¹ *ᵥ ·) h0
        rwa [mulVec_mulVec, nonsing_inv_mul T hT, one_mulVec, mulVec_zero] at this,
       fun h0 => by rw [h0, mulVec_zero]⟩
    by_cases hx : v x = 0
    · rw [lewisRowWeight_of_eq_zero (fun y => T *ᵥ v y) p w (hiff.mpr hx),
        lewisRowWeight_of_eq_zero v p w hx]
    · rw [lewisRowWeight_of_ne_zero (fun y => T *ᵥ v y) p w (fun h => hx (hiff.mp h)),
        lewisRowWeight_of_ne_zero v p w hx]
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
  have hmap := h.map_mulVec hT
  have hinv : (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]
  have hv' : (fun x => (c • (1 : Matrix ι ι ℝ)) *ᵥ v x) = fun x => c • v x := by
    funext x; rw [smul_mulVec, one_mulVec]
  have hM' : (c • (1 : Matrix ι ι ℝ))⁻¹ᵀ * M * (c • (1 : Matrix ι ι ℝ))⁻¹ = (c ^ 2)⁻¹ • M := by
    rw [hinv, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← mul_inv, ← sq]
  rwa [hv', hM'] at hmap

end IsLewisPair

/-- At `p = 2`, `IsLewisPair` reduces directly to the inverse unweighted Gram matrix and ordinary
leverage scores. -/
theorem isLewisPair_two_iff (v : X → ι → ℝ) (M : Matrix ι ι ℝ) (w : X → ℝ) :
    IsLewisPair v 2 M w ↔
      (gramMatrix v 1).PosDef ∧ M = (gramMatrix v 1)⁻¹ ∧
      ∀ x, w x = weightedLeverage v 1 x := by
  have hcov2 : gramMatrix v (lewisRowWeight v 2 w) = gramMatrix v 1 := by
    simp only [gramMatrix, Pi.one_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : v x = 0
    · rw [hx]; ext i j; simp
    · rw [lewisRowWeight_of_ne_zero v 2 w hx, show (1 - 2 / (2 : ℝ)) = 0 by norm_num,
        Real.rpow_zero]
  constructor
  · intro h
    have hinv : M⁻¹ = gramMatrix v 1 := h.inv_eq.trans hcov2
    have hGpd : (gramMatrix v 1).PosDef := hinv ▸ h.posDef.inv
    have hMeq : M = (gramMatrix v 1)⁻¹ := by
      rw [← hinv, nonsing_inv_nonsing_inv _ h.posDef.det_pos.ne'.isUnit]
    refine ⟨hGpd, hMeq, fun x => ?_⟩
    rw [h.weight_eq x, hMeq, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      weightedLeverage, leverageScore, Pi.one_apply, one_mul]
  · rintro ⟨hGpd, rfl, hw⟩
    refine ⟨hGpd.inv, ?_, fun x => ?_⟩
    · rw [nonsing_inv_nonsing_inv _ hGpd.det_pos.ne'.isUnit, hcov2]
    · rw [hw x, weightedLeverage, leverageScore, Pi.one_apply, one_mul,
        show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

end BasicProperties

section Existence

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Continuity of the quadratic form `M ↦ u ⬝ᵥ (M *ᵥ u)`. -/
private theorem continuous_quadForm (u : ι → ℝ) :
    Continuous fun M : Matrix ι ι ℝ => u ⬝ᵥ (M *ᵥ u) := by
  simp only [dotProduct, mulVec]; fun_prop

omit [DecidableEq ι] in
/-- Compactness of the Lewis feasible cone slice
`{N ⪰ 0 | ∑ x, (v x ⬝ᵥ N v x) ^ (p / 2) ≤ |ι|}` for spanning `v` and `p > 0`. -/
private theorem isCompact_lewisConstraint [Nonempty ι] (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) {p : ℝ} (hp : 0 < p) :
    IsCompact {N : Matrix ι ι ℝ | N.PosSemidef ∧
      ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) ≤ Fintype.card ι} := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ)
  set Ipos : Finset X := univ.filter fun x => v x ≠ 0
  have hnot_Ipos : ∀ x, x ∉ Ipos → v x = 0 := fun x hx => by
    by_contra hne; exact hx (Finset.mem_filter.mpr ⟨mem_univ x, hne⟩)
  have hK_closed : IsClosed {N : Matrix ι ι ℝ | N.PosSemidef ∧
      ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) ≤ d} := by
    have hcont : Continuous fun N : Matrix ι ι ℝ =>
        ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) := by
      have : ∀ x : X, Continuous fun N : Matrix ι ι ℝ => (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) :=
        fun x => (continuous_quadForm (v x)).rpow_const fun _ => Or.inr (by positivity)
      fun_prop
    exact isClosed_setOfPred_posSemidef.inter (isClosed_le hcont continuous_const)
  set G₀ : Matrix ι ι ℝ := gramMatrix v 1
  have hG₀ : G₀.PosDef := gramMatrix_posDef_of_spanning v (fun _ => one_pos) hv
  obtain ⟨lamMin, hlamMin_pos, hG₀_sub⟩ := hG₀.exists_sub_smul_one_posSemidef
  set R : ℝ := (Ipos.card * d ^ (2 / p)) / lamMin
  have hR_nn : 0 ≤ R := by positivity
  have hK_sub : {N : Matrix ι ι ℝ | N.PosSemidef ∧
      ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) ≤ d} ⊆
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R := by
    intro N ⟨hNpsd, hNsum⟩ i _ j _
    have hq_le : ∀ x ∈ Ipos, v x ⬝ᵥ (N *ᵥ v x) ≤ d ^ (2 / p) := fun x _ => by
      have hqnn : 0 ≤ v x ⬝ᵥ (N *ᵥ v x) := by
        simpa only [star_trivial] using hNpsd.dotProduct_mulVec_nonneg (v x)
      have hterm : (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) ≤ d :=
        (Finset.single_le_sum (f := fun y => (v y ⬝ᵥ (N *ᵥ v y)) ^ (p / 2))
          (fun y _ => Real.rpow_nonneg
            (by simpa only [star_trivial] using hNpsd.dotProduct_mulVec_nonneg (v y)) _)
          (mem_univ x)).trans hNsum
      calc v x ⬝ᵥ (N *ᵥ v x) = ((v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2)) ^ (2 / p) := by
            rw [← Real.rpow_mul hqnn, show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
        _ ≤ d ^ (2 / p) := Real.rpow_le_rpow (Real.rpow_nonneg hqnn _) hterm (by positivity)
    have htrG : (G₀ * N).trace ≤ Ipos.card * d ^ (2 / p) := by
      rw [Matrix.trace_mul_comm, trace_mul_gramMatrix]
      simp only [Pi.one_apply, one_mul]
      calc ∑ x, v x ⬝ᵥ (N *ᵥ v x) = ∑ x ∈ Ipos, v x ⬝ᵥ (N *ᵥ v x) :=
            (Finset.sum_subset (subset_univ Ipos) fun x _ hx => by
              rw [hnot_Ipos x hx, mulVec_zero, dotProduct_zero]).symm
        _ ≤ ∑ _x ∈ Ipos, d ^ (2 / p) := Finset.sum_le_sum hq_le
        _ = Ipos.card * d ^ (2 / p) := by simp only [Finset.sum_const, nsmul_eq_mul]
    have htr_le : N.trace ≤ R := by
      have h0 : 0 ≤ ((G₀ - lamMin • 1) * N).trace := hG₀_sub.trace_mul_nonneg hNpsd
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul] at h0
      exact (le_div_iff₀ hlamMin_pos).mpr (by linarith)
    have hdiag_le : ∀ k : ι, N k k ≤ R := fun k =>
      (Finset.single_le_sum (f := fun a => N a a) (fun a _ => hNpsd.diag_nonneg)
        (mem_univ k)).trans htr_le
    have hsq : (N i j) ^ 2 ≤ R ^ 2 :=
      (hNpsd.sq_le_diag_mul_diag i j).trans <| by
        nlinarith [hNpsd.diag_nonneg (i := i), hNpsd.diag_nonneg (i := j), hdiag_le i, hdiag_le j]
    exact abs_le.mp (by nlinarith [abs_nonneg (N i j), sq_abs (N i j)])
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    hK_closed hK_sub

omit [DecidableEq ι] in
/-- Positive-homogeneity scaling of any positive semidefinite matrix with positive `p/2`-moment sum
onto the boundary `∑ (v x ⬝ᵥ N v x) ^ (p / 2) = |ι|`. -/
private theorem lewisSum_scale_eq [Nonempty ι] (v : X → ι → ℝ) {p : ℝ} (hp : 0 < p)
    {N : Matrix ι ι ℝ} (hNpsd : N.PosSemidef)
    (hSN : 0 < ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2)) :
    let α : ℝ := ((Fintype.card ι : ℝ) / ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2)) ^ (2 / p)
    0 < α ∧ (α • N).PosSemidef ∧
      ∑ x, (v x ⬝ᵥ ((α • N) *ᵥ v x)) ^ (p / 2) = Fintype.card ι := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set SN := ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2)
  set α := (d / SN) ^ (2 / p)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hd hSN) _
  refine ⟨hα_pos, hNpsd.smul hα_pos.le, ?_⟩
  have hterm : ∀ x : X, (v x ⬝ᵥ ((α • N) *ᵥ v x)) ^ (p / 2) =
      α ^ (p / 2) * (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) := fun x => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact Real.mul_rpow hα_pos.le
      (by simpa only [star_trivial] using hNpsd.dotProduct_mulVec_nonneg (v x))
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Finset.mul_sum,
    show α ^ (p / 2) = d / SN by real_log [α], div_mul_cancel₀ _ hSN.ne']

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
  set Ipos : Finset X := univ.filter fun x => v x ≠ 0
  have hnot_Ipos : ∀ x, x ∉ Ipos → v x = 0 := fun x hx => by
    by_contra hne; exact hx (Finset.mem_filter.mpr ⟨mem_univ x, hne⟩)
  have hfun : (fun t : ℝ => ∑ x, (v x ⬝ᵥ ((M + t • H) *ᵥ v x)) ^ (p / 2)) =
      fun t => ∑ x ∈ Ipos, (v x ⬝ᵥ ((M + t • H) *ᵥ v x)) ^ (p / 2) := funext fun t =>
    (Finset.sum_subset (subset_univ Ipos) fun x _ hx => by
      rw [hnot_Ipos x hx, mulVec_zero, dotProduct_zero, Real.zero_rpow (by positivity)]).symm
  rw [hfun]
  have hterm : ∀ x ∈ Ipos, HasDerivAt
      (fun t : ℝ => (v x ⬝ᵥ ((M + t • H) *ᵥ v x)) ^ (p / 2))
      ((p / 2) * lewisRowWeight v p w x * (v x ⬝ᵥ (H *ᵥ v x))) 0 := fun x hx => by
    have hvx : v x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hqx : 0 < v x ⬝ᵥ (M *ᵥ v x) := by
      simpa only [star_trivial] using hMpd.dotProduct_mulVec_pos hvx
    have hlin : HasDerivAt (fun t : ℝ => v x ⬝ᵥ ((M + t • H) *ᵥ v x))
        (v x ⬝ᵥ (H *ᵥ v x)) 0 := by
      have heq : (fun t : ℝ => v x ⬝ᵥ ((M + t • H) *ᵥ v x)) =
          fun t => v x ⬝ᵥ (M *ᵥ v x) + t * (v x ⬝ᵥ (H *ᵥ v x)) := by
        funext t; simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [heq]
      have h1 := (hasDerivAt_const (0 : ℝ) (v x ⬝ᵥ (M *ᵥ v x))).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v x ⬝ᵥ (H *ᵥ v x)))
      simpa only [id_eq, zero_add, one_mul] using h1
    have hrp := hlin.rpow_const (p := p / 2) (Or.inl (by simpa only [zero_smul, add_zero]
      using hqx.ne'))
    simp only [zero_smul, add_zero] at hrp
    convert hrp using 1
    rw [lewisRowWeight_of_ne_zero v p w hvx]
    have hpow : (w x) ^ (1 - 2 / p) = (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2 - 1) := by real_log [w]
    rw [hpow]; ring
  have hs := HasDerivAt.fun_sum hterm
  convert hs using 1
  rw [Matrix.trace_mul_comm, trace_mul_gramMatrix, Finset.mul_sum]
  symm
  calc ∑ x ∈ Ipos, p / 2 * lewisRowWeight v p w x * (v x ⬝ᵥ (H *ᵥ v x))
      = ∑ x ∈ Ipos, p / 2 * (lewisRowWeight v p w x * (v x ⬝ᵥ (H *ᵥ v x))) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, p / 2 * (lewisRowWeight v p w x * (v x ⬝ᵥ (H *ᵥ v x))) :=
        Finset.sum_subset (subset_univ Ipos) fun x _ hx => by
          rw [lewisRowWeight_of_eq_zero v p w (hnot_Ipos x hx), zero_mul, mul_zero]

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
  · refine ⟨0, 0, ⟨?_, ?_, fun x => ?_⟩, fun N _ _ => ?_⟩
    · exact PosDef.of_dotProduct_mulVec_pos (by ext i; exact isEmptyElim i)
        fun u hu => (hu (funext fun i => isEmptyElim i)).elim
    · ext i; exact isEmptyElim i
    · have : v x ⬝ᵥ ((0 : Matrix ι ι ℝ) *ᵥ v x) = 0 := by simp [dotProduct]
      rw [Pi.zero_apply, this, Real.zero_rpow (by positivity)]
    · rw [Matrix.det_isEmpty, Matrix.det_isEmpty]
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hnz_ex : ∃ x₀ : X, v x₀ ≠ 0 := by
    by_contra! hall
    obtain ⟨i₀⟩ := hι
    have h0 := hv (Pi.single i₀ (1 : ℝ)) fun x => by rw [hall x, zero_dotProduct]
    exact one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h0 i₀)
  have hS_pos : ∀ N : Matrix ι ι ℝ, N.PosDef → 0 < ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2) := fun N hN =>
    let ⟨x₀, hx₀⟩ := hnz_ex
    Finset.sum_pos' (fun x _ => Real.rpow_nonneg
      (by simpa only [star_trivial] using hN.posSemidef.dotProduct_mulVec_nonneg (v x)) _)
      ⟨x₀, mem_univ x₀, Real.rpow_pos_of_pos (by
        simpa only [star_trivial] using hN.dotProduct_mulVec_pos hx₀) _⟩
  obtain ⟨hc₀_pos, hM₀_psd, hM₀_sum⟩ := lewisSum_scale_eq v hp PosDef.one.posSemidef (hS_pos 1 .one)
  set c₀ := (d / ∑ x, (v x ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ v x)) ^ (p / 2)) ^ (2 / p)
  have hM₀_pd : (c₀ • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hc₀_pos
  obtain ⟨M, ⟨hMpsd, hMsum⟩, hMmax⟩ :=
    (isCompact_lewisConstraint v hv hp).exists_isMaxOn ⟨c₀ • 1, ⟨hM₀_psd, hM₀_sum.le⟩⟩
      continuous_id.matrix_det.continuousOn
  have hMdet_pos : 0 < M.det := lt_of_lt_of_le hM₀_pd.det_pos (hMmax ⟨hM₀_psd, hM₀_sum.le⟩)
  have hMpd : M.PosDef := hMpsd.posDef_iff_det_ne_zero.mpr hMdet_pos.ne'
  set SM : ℝ := ∑ x, (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2)
  have hSM_pos : 0 < SM := hS_pos M hMpd
  have hSM_eq : SM = d := le_antisymm hMsum <| by
    by_contra! hlt
    obtain ⟨_, hα_psd, hα_sum⟩ := lewisSum_scale_eq v hp hMpsd hSM_pos
    have hα_gt : 1 < (d / SM) ^ (2 / p) :=
      Real.one_lt_rpow ((one_lt_div hSM_pos).mpr hlt) (by positivity)
    have hle : (((d / SM) ^ (2 / p)) • M).det ≤ M.det := hMmax ⟨hα_psd, hα_sum.le⟩
    rw [det_smul] at hle
    have hpow_gt : 1 < ((d / SM) ^ (2 / p)) ^ Fintype.card ι :=
      one_lt_pow₀ hα_gt Fintype.card_pos.ne'
    nlinarith [hMdet_pos]
  let Ψ : Matrix ι ι ℝ → ℝ := fun N =>
    Real.log N.det - (2 * d / p) * Real.log (∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2))
  have hΨ_max : ∀ N : Matrix ι ι ℝ, N.PosDef → Ψ N ≤ Ψ M := fun N hN => by
    set SN := ∑ x, (v x ⬝ᵥ (N *ᵥ v x)) ^ (p / 2)
    have hSN_pos : 0 < SN := hS_pos N hN
    obtain ⟨hα_pos, hα_psd, hα_sum⟩ := lewisSum_scale_eq v hp hN.posSemidef hSN_pos
    have hle : (((d / SN) ^ (2 / p)) • N).det ≤ M.det := hMmax ⟨hα_psd, hα_sum.le⟩
    rw [det_smul] at hle
    have hNpos : 0 < N.det := hN.det_pos
    change Real.log N.det - 2 * d / p * Real.log SN ≤ Real.log M.det - 2 * d / p * Real.log SM
    rw [hSM_eq]
    real_log [d, hle]
  let w : X → ℝ := fun x => (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2)
  set Rmat : Matrix ι ι ℝ := M⁻¹ - gramMatrix v (lewisRowWeight v p w)
  have hRsym : Rmatᵀ = Rmat := by
    rw [transpose_sub, hMpd.inv.isHermitian.isSymm.eq,
      (gramMatrix_isHermitian v (lewisRowWeight v p w)).isSymm.eq]
  have hloc : IsLocalMax (fun t : ℝ => Ψ (M + t • Rmat)) 0 := by
    filter_upwards [hMpd.eventually_posDef_add_smul hRsym] with t ht
    simpa only [zero_smul, add_zero] using hΨ_max (M + t • Rmat) ht
  have hderiv_Ψ : HasDerivAt (fun t : ℝ => Ψ (M + t • Rmat)) (Rmat * Rmat).trace 0 := by
    have h1 := hasDerivAt_log_det_add_smul hMpd.det_pos.ne'.isUnit Rmat
    have h2 := ((hasDerivAt_lewisSum_add_smul v hp hMpd Rmat).log
      (by simpa only [zero_smul, add_zero] using hSM_pos.ne')).const_mul (2 * d / p)
    convert h1.fun_sub h2 using 1
    simp only [zero_smul, add_zero, show ∑ x, (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) = d from hSM_eq,
      Rmat, Matrix.sub_mul, Matrix.trace_sub]
    congr 1; field_simp; rfl
  have htr0 : (Rmat * Rmat).trace = 0 := hloc.hasDerivAt_eq_zero hderiv_Ψ
  have hR0 : Rmat = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp <| by
    rwa [conjTranspose_eq_transpose_of_trivial, hRsym]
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
  rw [nonsing_inv_nonsing_inv _ hG.det_pos.ne'.isUnit, Matrix.trace_mul_comm,
    trace_mul_gramMatrix, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv,
    sub_neg_eq_add] at hlog
  -- Young's inequality on each term with weights `2/p` and `(p-2)/p`
  have hyoung : ∀ x, (p / 2) * (u x * (v x ⬝ᵥ (M *ᵥ v x))) ≤
      (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) + ((p - 2) / 2) * (u x) ^ (p / (p - 2)) := fun x => by
    have hqnn : 0 ≤ v x ⬝ᵥ (M *ᵥ v x) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (v x)
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 / p) (w₂ := (p - 2) / p)
      (p₁ := (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2)) (p₂ := (u x) ^ (p / (p - 2)))
      (by positivity) (by positivity)
      (Real.rpow_nonneg hqnn _) (Real.rpow_nonneg (hu x) _) (by field_simp; ring)
    have h1 : ((v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2)) ^ (2 / p) = v x ⬝ᵥ (M *ᵥ v x) := by
      rw [← Real.rpow_mul hqnn, show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
    have h2 : ((u x) ^ (p / (p - 2))) ^ ((p - 2) / p) = u x := by
      rw [← Real.rpow_mul (hu x), show p / (p - 2) * ((p - 2) / p) = 1 by field_simp,
        Real.rpow_one]
    rw [h1, h2] at hgm
    have hmul := mul_le_mul_of_nonneg_left hgm (show 0 ≤ p / 2 by positivity)
    have hlhs : p / 2 * ((v x ⬝ᵥ (M *ᵥ v x)) * u x) = p / 2 * (u x * (v x ⬝ᵥ (M *ᵥ v x))) := by
      ring
    have hrhs : p / 2 * (2 / p * (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) +
        (p - 2) / p * (u x) ^ (p / (p - 2))) =
        (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) + (p - 2) / 2 * (u x) ^ (p / (p - 2)) := by
      field_simp
    linarith
  have hsum_y : (p / 2) * ∑ x, u x * (v x ⬝ᵥ (M *ᵥ v x)) ≤
      ∑ x, (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) + ((p - 2) / 2) * ∑ x, (u x) ^ (p / (p - 2)) := by
    rw [Finset.mul_sum]
    calc ∑ x, p / 2 * (u x * (v x ⬝ᵥ (M *ᵥ v x)))
        ≤ ∑ x, ((v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) + (p - 2) / 2 * (u x) ^ (p / (p - 2))) :=
          Finset.sum_le_sum fun x _ => hyoung x
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle : lewisPrimalObj v p M ≤ lewisDualObj v p u := by
    dsimp only [lewisPrimalObj, lewisDualObj]
    nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ p / 2 by positivity)]
  refine ⟨hle, fun heq => ?_⟩
  dsimp only [lewisPrimalObj, lewisDualObj] at heq
  have hlog_eq : Real.log M.det + Real.log (gramMatrix v u).det =
      ∑ x, u x * (v x ⬝ᵥ (M *ᵥ v x)) - Fintype.card ι := by
    have hp2 : 0 < p / 2 := by positivity
    nlinarith
  have hiff := hG.inv.log_det_sub_log_det_eq_trace_iff hM
  rw [nonsing_inv_nonsing_inv _ hG.det_pos.ne'.isUnit, Matrix.trace_mul_comm,
    trace_mul_gramMatrix, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv,
    sub_neg_eq_add] at hiff
  exact (hiff.mp hlog_eq).symm

/-- **Strong duality for `ℓ_p` Lewis weights (`p > 2`)**: every Lewis pair `(M, w)` attains
zero primal–dual gap `lewisPrimalObj v p M = lewisDualObj v p (lewisRowWeight v p w)`. -/
theorem IsLewisPair.strong_duality_of_two_lt {v : X → ι → ℝ} {p : ℝ} {M : Matrix ι ι ℝ}
    {w : X → ℝ} (h : IsLewisPair v p M w) (hp : 2 < p) :
    lewisPrimalObj v p M = lewisDualObj v p (lewisRowWeight v p w) := by
  have hp0 : 0 < p := by linarith
  have hpm2 : 0 < p - 2 := by linarith
  dsimp only [lewisPrimalObj, lewisDualObj]
  rw [← h.inv_eq, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  have hs1 : ∑ x, (v x ⬝ᵥ (M *ᵥ v x)) ^ (p / 2) = Fintype.card ι := by
    simp_rw [← h.weight_eq]; exact h.sum_weights_eq_card hp0
  have hs2 : ∑ x, (lewisRowWeight v p w x) ^ (p / (p - 2)) = Fintype.card ι := by
    have heq : ∀ x, (lewisRowWeight v p w x) ^ (p / (p - 2)) = w x := fun x => by
      by_cases hx : v x = 0
      · rw [lewisRowWeight_of_eq_zero v p w hx, h.eq_zero_of_row_zero hp0 hx,
          Real.zero_rpow (by positivity)]
      · rw [lewisRowWeight_of_ne_zero v p w hx, ← Real.rpow_mul (h.pos_of_row_ne_zero hx).le,
          show (1 - 2 / p) * (p / (p - 2)) = 1 by field_simp, Real.rpow_one]
    simp_rw [heq]; exact h.sum_weights_eq_card hp0
  rw [hs1, hs2]; ring

/-- **Strict convexity of the log-weight dual objective** `lewisLogDualObj` for `0 < p < 2`. -/
theorem strictConvexOn_lewisLogDualObj_of_lt_two (v : X → ι → ℝ)
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    StrictConvexOn ℝ Set.univ (lewisLogDualObj v p) := by
  classical
  let vpos : {x : X // v x ≠ 0} → ι → ℝ := fun x => v x.val
  have hvpos : ∀ u : ι → ℝ, (∀ x, vpos x ⬝ᵥ u = 0) → u = 0 := fun u hu =>
    hv u fun x => by
      by_cases hx : v x = 0
      · rw [hx, zero_dotProduct]
      · exact hu ⟨x, hx⟩
  set θ : ℝ := 1 - 2 / p
  have hnegθ : 0 < 2 / p - 1 := by rw [sub_pos, one_lt_div hp]; exact hp2
  have hconv1 : ConvexOn ℝ Set.univ (fun y : {x : X // v x ≠ 0} → ℝ =>
      Real.log (gramMatrix vpos (fun x => Real.exp (θ * y x))).det) := by
    have hbase := convexOn_log_det_gramMatrix_exp vpos hvpos
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab => ?_⟩
    have hstep := hbase.2 (Set.mem_univ (fun x => θ * y₁ x)) (Set.mem_univ (fun x => θ * y₂ x))
      ha hb hab
    have hlin : (fun x => Real.exp (θ * (a • y₁ + b • y₂) x)) =
        fun x => Real.exp ((a • (fun z => θ * y₁ z) + b • (fun z => θ * y₂ z)) x) := by
      funext x; congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    change Real.log (gramMatrix vpos (fun x => Real.exp (θ * (a • y₁ + b • y₂) x))).det ≤ _
    rw [hlin]
    exact hstep
  refine ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab => ?_⟩
  have h1 := hconv1.2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha.le hb.le hab
  obtain ⟨x₀, hx₀⟩ : ∃ x : {x : X // v x ≠ 0}, y₁ x ≠ y₂ x := by
    by_contra! h; exact hne (funext h)
  have hsum_lt : ∑ x : {x : X // v x ≠ 0}, Real.exp ((a • y₁ + b • y₂) x) <
      a * ∑ x, Real.exp (y₁ x) + b * ∑ x, Real.exp (y₂ x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₀, mem_univ x₀, ?_⟩
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        convexOn_exp.2 (Set.mem_univ (y₁ x)) (Set.mem_univ (y₂ x)) ha.le hb.le hab
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        strictConvexOn_exp.2 (Set.mem_univ (y₁ x₀)) (Set.mem_univ (y₂ x₀)) hx₀ ha hb hab
  simp only [lewisLogDualObj, smul_eq_mul] at h1 ⊢
  nlinarith

/-- A 1D strictly convex function with zero derivative at `0` satisfies `h 0 < h 1`. -/
private theorem strict_min_of_strictConvexOn_hasDerivAt_zero {h : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ Set.univ h) (hd : HasDerivAt h 0 0) : h 0 < h 1 := by
  have hhalf_le : h 0 ≤ h (2⁻¹ : ℝ) := by
    by_contra! hlt
    have hδ : 0 < h 0 - h (2⁻¹ : ℝ) := sub_pos.mpr hlt
    have htend : Tendsto (fun t : ℝ => (h t - h 0) / t) (𝓝[>] 0) (𝓝 0) := by
      have h0 := hasDerivAt_iff_tendsto_slope.mp hd
      have h1 : Tendsto (slope h 0) (𝓝[>] 0) (𝓝 0) :=
        h0.mono_left (nhdsWithin_mono 0 fun x hx => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))
      have heq : slope h 0 = fun t : ℝ => (h t - h 0) / t := by
        funext t; rw [slope_def_field, sub_zero]
      rwa [heq] at h1
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (h t - h 0) / t ≤ -2 * (h 0 - h (2⁻¹ : ℝ)) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2⁻¹ by norm_num)] with t ⟨ht0, ht1⟩
      have hc := hconv.convexOn.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2⁻¹ : ℝ))
        (by linarith : 0 ≤ 1 - 2 * t) (by linarith : 0 ≤ 2 * t) (by ring)
      have hcomb : (1 - 2 * t) • (0 : ℝ) + (2 * t) • (2⁻¹ : ℝ) = t := by
        simp only [smul_eq_mul]; ring
      rw [hcomb] at hc
      simp only [smul_eq_mul] at hc
      rw [div_le_iff₀ ht0]; linarith
    have hlim_le : (0 : ℝ) ≤ -2 * (h 0 - h (2⁻¹ : ℝ)) := le_of_tendsto htend hev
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
  let vpos : {x : X // v x ≠ 0} → ι → ℝ := fun x => v x.val
  let ystar : {x : X // v x ≠ 0} → ℝ := fun x => Real.log (w x.val)
  set θ : ℝ := 1 - 2 / p
  have hexp_star : ∀ x : {x : X // v x ≠ 0}, Real.exp (ystar x) = w x.val := fun x =>
    Real.exp_log (h.pos_of_row_ne_zero x.property)
  have hcov_star : gramMatrix vpos (fun x => Real.exp (θ * ystar x)) = M⁻¹ := by
    rw [h.inv_eq]
    calc gramMatrix vpos (fun x => Real.exp (θ * ystar x))
        = ∑ x : {x : X // v x ≠ 0},
            lewisRowWeight v p w x.val • vecMulVec (v x.val) (v x.val) := by
          refine Finset.sum_congr rfl fun x _ => congrArg (· • vecMulVec (v x.val) (v x.val)) ?_
          dsimp only
          rw [lewisRowWeight_of_ne_zero v p w x.property, mul_comm θ, Real.exp_mul, hexp_star x]
      _ = ∑ x ∈ univ.filter (fun x : X => v x ≠ 0),
            lewisRowWeight v p w x • vecMulVec (v x) (v x) :=
          (Finset.sum_subtype (univ.filter fun x : X => v x ≠ 0) (fun x => by simp)
            fun x => lewisRowWeight v p w x • vecMulVec (v x) (v x)).symm
      _ = gramMatrix v (lewisRowWeight v p w) :=
          Finset.sum_subset (subset_univ _) fun x _ hx => by
            have hvx : v x = 0 := by
              by_contra hne; exact hx (Finset.mem_filter.mpr ⟨mem_univ x, hne⟩)
            rw [lewisRowWeight_of_eq_zero v p w hvx, zero_smul]
  refine ⟨hcov_star, ?_⟩
  dsimp only [lewisLogDualObj]
  rw [show gramMatrix (fun x : {x : X // v x ≠ 0} => v x.val)
    (fun x => Real.exp ((1 - 2 / p) * ystar x)) = M⁻¹ from hcov_star,
    det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  congr 2
  calc ∑ x : {x : X // v x ≠ 0}, Real.exp (ystar x)
      = ∑ x : {x : X // v x ≠ 0}, w x.val := Finset.sum_congr rfl fun x _ => hexp_star x
    _ = ∑ x ∈ univ.filter (fun x : X => v x ≠ 0), w x :=
        (Finset.sum_subtype (univ.filter fun x : X => v x ≠ 0) (fun x => by simp) w).symm
    _ = ∑ x, w x := Finset.sum_subset (subset_univ _) fun x _ hx => by
        have hvx : v x = 0 := by
          by_contra hne; exact hx (Finset.mem_filter.mpr ⟨mem_univ x, hne⟩)
        exact h.eq_zero_of_row_zero hp hvx
    _ = Fintype.card ι := h.sum_weights_eq_card hp

/-- First-order stationarity of `lewisLogDualObj` along any direction `z` at `y* = log w`. -/
private theorem IsLewisPair.hasDerivAt_lewisLogDualObj_line {v : X → ι → ℝ} {p : ℝ}
    {M : Matrix ι ι ℝ} {w : X → ℝ} (h : IsLewisPair v p M w) (hp : 0 < p)
    (z : {x : X // v x ≠ 0} → ℝ) :
    HasDerivAt (fun t : ℝ => lewisLogDualObj v p ((fun x => Real.log (w x.val)) + t • z)) 0 0 := by
  classical
  let A : ℝ → Matrix ι ι ℝ := fun t =>
    gramMatrix (fun x : {x : X // v x ≠ 0} => v x.val)
      fun x => Real.exp ((1 - 2 / p) * (Real.log (w x.val) + t * z x))
  let B : Matrix ι ι ℝ :=
    gramMatrix (fun x : {x : X // v x ≠ 0} => v x.val)
      fun x => (1 - 2 / p) * z x * Real.exp ((1 - 2 / p) * Real.log (w x.val))
  have hA0 : A 0 = M⁻¹ := by
    simpa only [A, zero_mul, add_zero] using (h.gramMatrix_exp_log_eq_inv hp).1
  have hlin_y : ∀ x : {x : X // v x ≠ 0},
      HasDerivAt (fun t : ℝ => Real.log (w x.val) + t * z x) (z x) 0 := fun x => by
    simpa only [id_eq, zero_add, one_mul] using
      (hasDerivAt_const (0 : ℝ) (Real.log (w x.val))).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (z x))
  have hAdiff : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0 := fun i j => by
    have heq : (fun t => A t i j) = fun t =>
        ∑ x : {x : X // v x ≠ 0},
          Real.exp ((1 - 2 / p) * (Real.log (w x.val) + t * z x)) * (v x.val i * v x.val j) := by
      funext t; simp only [A, gramMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul]
    rw [heq]
    simp only [B, gramMatrix, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    refine HasDerivAt.fun_sum fun x _ => ?_
    have hex := ((hlin_y x).const_mul (1 - 2 / p)).exp.mul_const (v x.val i * v x.val j)
    simpa only [zero_mul, add_zero, mul_comm (Real.exp _) ((1 - 2 / p) * z x)] using hex
  have hd1 := hasDerivAt_log_det_of_entries (hA0 ▸ h.posDef.inv.det_pos.ne'.isUnit) hAdiff
  have hd2 : HasDerivAt
      (fun t : ℝ => (2 / p - 1) * ∑ x : {x : X // v x ≠ 0}, Real.exp (Real.log (w x.val) + t * z x))
      ((2 / p - 1) * ∑ x : {x : X // v x ≠ 0}, z x * Real.exp (Real.log (w x.val))) 0 := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun x _ => ?_)
    simpa only [zero_mul, add_zero, mul_comm (Real.exp _) (z x)] using (hlin_y x).exp
  have hsum := hd1.fun_add hd2
  have hφeq : (fun t : ℝ => lewisLogDualObj v p ((fun x => Real.log (w x.val)) + t • z)) =
      fun t => Real.log (A t).det +
        (2 / p - 1) * ∑ x : {x : X // v x ≠ 0}, Real.exp (Real.log (w x.val) + t * z x) :=
    funext fun _ => rfl
  rw [hφeq]
  convert hsum using 1
  rw [hA0, nonsing_inv_nonsing_inv _ h.posDef.det_pos.ne'.isUnit, trace_mul_gramMatrix,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  symm
  refine Finset.sum_eq_zero fun x _ => ?_
  have heq_w : Real.exp ((1 - 2 / p) * Real.log (w x.val)) * (v x.val ⬝ᵥ (M *ᵥ v x.val)) =
      Real.exp (Real.log (w x.val)) := by
    rw [mul_comm (1 - 2 / p), Real.exp_mul, Real.exp_log (h.pos_of_row_ne_zero x.property),
      h.quadForm_eq_rpow hp x.property, ← Real.rpow_add (h.pos_of_row_ne_zero x.property),
      show (1 - 2 / p) + 2 / p = 1 by ring, Real.rpow_one]
  calc (1 - 2 / p) * z x * Real.exp ((1 - 2 / p) * Real.log (w x.val)) *
          (v x.val ⬝ᵥ (M *ᵥ v x.val)) +
        (2 / p - 1) * (z x * Real.exp (Real.log (w x.val)))
      = (1 - 2 / p) * z x * (Real.exp ((1 - 2 / p) * Real.log (w x.val)) *
          (v x.val ⬝ᵥ (M *ᵥ v x.val)) - Real.exp (Real.log (w x.val))) := by ring
    _ = 0 := by rw [heq_w, sub_self, mul_zero]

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
  have hφ0 : φ 0 = lewisLogDualObj v p ystar := by simp [φ]
  have hφ1 : φ 1 = lewisLogDualObj v p y := by simp [φ, z]
  rw [← hφ0, ← hφ1]
  have hφ_sconv : StrictConvexOn ℝ Set.univ φ := by
    have hsc := strictConvexOn_lewisLogDualObj_of_lt_two v hv hp hp2
    refine ⟨convex_univ, fun s _ t _ hst a b ha hb hab => ?_⟩
    have harg : ystar + (a * s + b * t) • z =
        a • (ystar + s • z) + b • (ystar + t • z) := by
      funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ystar x + (a * s + b * t) * z x
          = (a + b) * ystar x + (a * s + b * t) * z x := by rw [hab, one_mul]
        _ = _ := by ring
    have hneq : ystar + s • z ≠ ystar + t • z := by
      intro heq
      apply hy; funext x
      have h0 : (s - t) * z x = 0 := by
        have := congrFun heq x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linarith
      have hzx : z x = 0 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hst)
      simpa only [z, Pi.sub_apply, sub_eq_zero] using hzx
    simpa only [φ, smul_eq_mul, harg] using hsc.2 (Set.mem_univ _) (Set.mem_univ _) hneq ha hb hab
  exact strict_min_of_strictConvexOn_hasDerivAt_zero hφ_sconv
    (h.hasDerivAt_lewisLogDualObj_line hp z)

/-- **Uniqueness of `ℓ_p` Lewis pairs across all `p ∈ (0, ∞)`** (Lewis, 1978, Theorem 1). -/
theorem IsLewisPair.unique {v : X → ι → ℝ} {p : ℝ} {M₁ M₂ : Matrix ι ι ℝ} {w₁ w₂ : X → ℝ}
    (hv : ∀ u : ι → ℝ, (∀ x, v x ⬝ᵥ u = 0) → u = 0) (hp : 0 < p)
    (h₁ : IsLewisPair v p M₁ w₁) (h₂ : IsLewisPair v p M₂ w₂) :
    M₁ = M₂ ∧ w₁ = w₂ := by
  suffices hM : M₁ = M₂ by
    refine ⟨hM, funext fun x => ?_⟩
    rw [h₁.weight_eq x, h₂.weight_eq x, hM]
  rcases lt_trichotomy p 2 with hlt | rfl | hgt
  · -- `0 < p < 2`: strict minimality of `lewisLogDualObj`
    let y₁ : {x : X // v x ≠ 0} → ℝ := fun x => Real.log (w₁ x.val)
    let y₂ : {x : X // v x ≠ 0} → ℝ := fun x => Real.log (w₂ x.val)
    have hy : y₁ = y₂ := by
      by_contra hne
      have h12 := (h₁.log_dual_strict_min_of_lt_two hv hp hlt).2 y₂ (Ne.symm hne)
      have h21 := (h₂.log_dual_strict_min_of_lt_two hv hp hlt).2 y₁ hne
      linarith
    have hw : w₁ = w₂ := funext fun x => by
      by_cases hx : v x = 0
      · rw [h₁.eq_zero_of_row_zero hp hx, h₂.eq_zero_of_row_zero hp hx]
      · exact Real.log_injOn_pos (h₁.pos_of_row_ne_zero hx) (h₂.pos_of_row_ne_zero hx)
          (congrFun hy ⟨x, hx⟩)
    have hinv : M₁⁻¹ = M₂⁻¹ := by rw [h₁.inv_eq, h₂.inv_eq, hw]
    rw [← nonsing_inv_nonsing_inv M₁ h₁.posDef.det_pos.ne'.isUnit, hinv,
      nonsing_inv_nonsing_inv M₂ h₂.posDef.det_pos.ne'.isUnit]
  · -- `p = 2`: ordinary inverse Gram matrix
    rw [((isLewisPair_two_iff v M₁ w₁).mp h₁).2.1, ((isLewisPair_two_iff v M₂ w₂).mp h₂).2.1]
  · -- `p > 2`: exact strong duality equality case
    have hG₁ : (gramMatrix v (lewisRowWeight v p w₁)).PosDef := h₁.inv_eq ▸ h₁.posDef.inv
    have hG₂ : (gramMatrix v (lewisRowWeight v p w₂)).PosDef := h₂.inv_eq ▸ h₂.posDef.inv
    have hw₁₂ := lewis_weak_duality_of_two_lt v hgt h₁.posDef
      (lewisRowWeight_nonneg v p (h₂.nonneg hp)) hG₂
    have hw₂₁ := lewis_weak_duality_of_two_lt v hgt h₂.posDef
      (lewisRowWeight_nonneg v p (h₁.nonneg hp)) hG₁
    have hs₁ := h₁.strong_duality_of_two_lt hgt
    have hs₂ := h₂.strong_duality_of_two_lt hgt
    have heq : lewisPrimalObj v p M₁ = lewisDualObj v p (lewisRowWeight v p w₂) := by linarith
    have h1 := hw₁₂.2 heq
    rwa [← h₂.inv_eq, nonsing_inv_nonsing_inv _ h₂.posDef.det_pos.ne'.isUnit] at h1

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
  have hMeq : M = Mopt := (h.unique hv hp hopt).1
  rw [hMeq]; exact hmax N hN hsum

end DualityAndUniqueness

section BanachMazurAndSensitivity

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Shared pointwise approximate Lewis bound for all `p > 0`:
`|v x ⬝ᵥ u| ^ p ≤ c * w x * (u ⬝ᵥ G *ᵥ u) ^ (p / 2)` for every nonzero row `v x ≠ 0`. -/
private theorem approx_lewis_pointwise_bound (v : X → ι → ℝ) {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hG : (gramMatrix v (lewisRowWeight v p w)).PosDef)
    (hres : ∀ x, v x ≠ 0 →
      (v x ⬝ᵥ ((gramMatrix v (lewisRowWeight v p w))⁻¹ *ᵥ v x)) ^ (p / 2) ≤ c * w x)
    (u : ι → ℝ) {x : X} (hx : v x ≠ 0) :
    |v x ⬝ᵥ u| ^ p ≤ c * w x * (u ⬝ᵥ (gramMatrix v (lewisRowWeight v p w) *ᵥ u)) ^ (p / 2) := by
  set G := gramMatrix v (lewisRowWeight v p w)
  set E := u ⬝ᵥ (G *ᵥ u)
  have hE_nn : 0 ≤ E := by simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg u
  have hcs := sq_dotProduct_le_leverageScore_mul hG u x
  rw [dotProduct_comm u (v x)] at hcs
  have hqnn : 0 ≤ v x ⬝ᵥ (G⁻¹ *ᵥ v x) := leverageScore_nonneg hG x
  rcases (abs_nonneg (v x ⬝ᵥ u)).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hp.ne']
    exact mul_nonneg (mul_nonneg hc.le (hw x)) (Real.rpow_nonneg hE_nn _)
  · rw [← sq_abs (v x ⬝ᵥ u)] at hcs
    have hq_pos : 0 < v x ⬝ᵥ (G⁻¹ *ᵥ v x) :=
      pos_of_mul_pos_left ((pow_pos hpos 2).trans_le hcs) hE_nn
    have hE_pos : 0 < E := pos_of_mul_pos_right ((pow_pos hpos 2).trans_le hcs) hqnn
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
    · rw [lewisRowWeight_of_ne_zero v 2 w hx, show 1 - 2 / (2 : ℝ) = 0 by norm_num,
        Real.rpow_zero, one_mul, Real.rpow_two, sq_abs]
  refine ⟨hE_eq, fun x => ?_⟩
  by_cases hx : v x = 0
  · rw [hx, zero_dotProduct, abs_zero, Real.zero_rpow (by norm_num)]
    exact mul_nonneg (mul_nonneg hc.le (hw x)) (Finset.sum_nonneg fun y _ => by positivity)
  · have hpt := approx_lewis_pointwise_bound v two_pos hc hw hG hres u hx
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, hE_eq] using hpt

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
  have hp0 : 0 < p := by linarith
  set G := gramMatrix v (lewisRowWeight v p w)
  set E := u ⬝ᵥ (G *ᵥ u)
  set S := ∑ x, w x
  have hE_nn : 0 ≤ E := by simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg u
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ => hw x
  have hpoint : ∀ x, v x ≠ 0 → |v x ⬝ᵥ u| ^ p ≤ c * w x * E ^ (p / 2) :=
    fun x hx => approx_lewis_pointwise_bound v hp0 hc hw hG hres u hx
  rcases hp.eq_or_lt with rfl | hpgt
  · -- `p = 2`
    obtain ⟨hE_eq, hsens⟩ := approx_lewis_bm_two v hc hw hG hres u
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
      Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
    exact ⟨hE_eq.ge, hE_eq.le, hsens⟩
  · -- `p > 2`
    have h1 : ∑ x, |v x ⬝ᵥ u| ^ p ≤ c ^ (1 - 2 / p) * E ^ (p / 2) := by
      calc ∑ x, |v x ⬝ᵥ u| ^ p
          ≤ ∑ x, c ^ (1 - 2 / p) * E ^ (p / 2 - 1) *
              (lewisRowWeight v p w x * (v x ⬝ᵥ u) ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : v x = 0
            · rw [hx, zero_dotProduct, abs_zero, Real.zero_rpow hp0.ne',
                lewisRowWeight_of_eq_zero v p w hx]; simp
            · have hwx : 0 < w x := hw_pos x hx
              have hpt := hpoint x hx
              rw [lewisRowWeight_of_ne_zero v p w hx, ← sq_abs (v x ⬝ᵥ u)]
              rcases (abs_nonneg (v x ⬝ᵥ u)).eq_or_lt with h0 | hpos
              · rw [← h0, Real.zero_rpow hp0.ne']
                exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hE_nn _))
                  (by positivity)
              · have hEpos : 0 < E := hE_nn.lt_of_ne' fun h => by
                  rw [h, Real.zero_rpow (by positivity), mul_zero] at hpt
                  linarith [Real.rpow_pos_of_pos hpos p]
                real_log [hpt]
        _ = c ^ (1 - 2 / p) * E ^ (p / 2 - 1) * E := by
            rw [← Finset.mul_sum, ← dotProduct_gramMatrix_mulVec]
        _ = c ^ (1 - 2 / p) * E ^ (p / 2) := by
            rw [mul_assoc, ← Real.rpow_add_one' hE_nn (by linarith : p / 2 - 1 + 1 ≠ 0),
              sub_add_cancel]
    have h2 : E ^ (p / 2) ≤ S ^ (p / 2 - 1) * ∑ x, |v x ⬝ᵥ u| ^ p := by
      have hhold := Finset.sum_rpow_mul_rpow_le univ (f := w) (g := fun x => |v x ⬝ᵥ u| ^ p)
        (fun x _ => hw x) (fun x _ => Real.rpow_nonneg (abs_nonneg _) _) (a := 1 - 2 / p)
        (b := 2 / p) (by rw [sub_pos, div_lt_one hp0]; exact hpgt) (by positivity) (by ring)
      have hE_le : E ≤ S ^ (1 - 2 / p) * (∑ x, |v x ⬝ᵥ u| ^ p) ^ (2 / p) := by
        refine le_trans ?_ hhold
        rw [show E = u ⬝ᵥ (G *ᵥ u) from rfl, dotProduct_gramMatrix_mulVec]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : v x = 0
        · rw [hx, zero_dotProduct, zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg (Real.rpow_nonneg (hw x) _) (Real.rpow_nonneg (by positivity) _)
        · rw [lewisRowWeight_of_ne_zero v p w hx, ← Real.rpow_mul (abs_nonneg _),
            show p * (2 / p) = 2 by field_simp, Real.rpow_two, sq_abs]
      calc E ^ (p / 2)
          ≤ (S ^ (1 - 2 / p) * (∑ x, |v x ⬝ᵥ u| ^ p) ^ (2 / p)) ^ (p / 2) :=
            Real.rpow_le_rpow hE_nn hE_le (by positivity)
        _ = S ^ (p / 2 - 1) * ∑ x, |v x ⬝ᵥ u| ^ p := by
            rw [Real.mul_rpow (Real.rpow_nonneg hS_nn _)
                (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => by positivity) _),
              ← Real.rpow_mul hS_nn,
              ← Real.rpow_mul (Finset.sum_nonneg fun x _ => by positivity),
              show (1 - 2 / p) * (p / 2) = p / 2 - 1 by field_simp,
              show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]
    refine ⟨h1, h2, fun x => ?_⟩
    by_cases hx : v x = 0
    · rw [hx, zero_dotProduct, abs_zero, Real.zero_rpow hp0.ne']
      exact mul_nonneg (mul_nonneg (mul_nonneg hc.le (hw x)) (Real.rpow_nonneg hS_nn _))
        (Finset.sum_nonneg fun y _ => by positivity)
    · calc |v x ⬝ᵥ u| ^ p ≤ c * w x * E ^ (p / 2) := hpoint x hx
        _ ≤ c * w x * (S ^ (p / 2 - 1) * ∑ y, |v y ⬝ᵥ u| ^ p) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le (hw x))
        _ = _ := by ring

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
  set G := gramMatrix v (lewisRowWeight v p w)
  set E := u ⬝ᵥ (G *ᵥ u)
  set S := ∑ x, w x
  have hE_nn : 0 ≤ E := by simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg u
  have hpoint : ∀ x, v x ≠ 0 → |v x ⬝ᵥ u| ^ p ≤ c * w x * E ^ (p / 2) :=
    fun x hx => approx_lewis_pointwise_bound v hp hc hw hG hres u hx
  rcases hp2.eq_or_lt with rfl | hplt
  · -- `p = 2`
    obtain ⟨hE_eq, hsens⟩ := approx_lewis_bm_two v hc hw hG hres u
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
      Real.rpow_zero, Real.rpow_one, one_mul]
    exact ⟨hE_eq.le, hE_eq.ge, hsens⟩
  · -- `0 < p < 2`
    have h1 : E ^ (p / 2) ≤ c ^ (2 / p - 1) * ∑ x, |v x ⬝ᵥ u| ^ p := by
      rcases hE_nn.eq_or_lt with hE0 | hEpos
      · rw [← hE0, Real.zero_rpow (by positivity)]
        exact mul_nonneg (Real.rpow_nonneg hc.le _) (Finset.sum_nonneg fun x _ => by positivity)
      have hE_sum : E = ∑ x, lewisRowWeight v p w x * (v x ⬝ᵥ u) ^ 2 :=
        dotProduct_gramMatrix_mulVec v _ u
      have hE_le : E ≤ c ^ (2 / p - 1) * E ^ (1 - p / 2) * ∑ x, |v x ⬝ᵥ u| ^ p := by
        conv_lhs => rw [hE_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : v x = 0
        · rw [lewisRowWeight_of_eq_zero v p w hx, zero_mul]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hEpos.le _))
            (Real.rpow_nonneg (abs_nonneg _) _)
        · have hwx : 0 < w x := hw_pos x hx
          rw [lewisRowWeight_of_ne_zero v p w hx, ← sq_abs (v x ⬝ᵥ u)]
          rcases (abs_nonneg (v x ⬝ᵥ u)).eq_or_lt with h0 | hpos
          · rw [← h0, zero_pow two_ne_zero, mul_zero]; positivity
          · real_log [hpoint x hx]
      have hsum_pos : 0 < ∑ x, |v x ⬝ᵥ u| ^ p :=
        pos_of_mul_pos_right (hEpos.trans_le hE_le) (by positivity)
      real_log [hE_le]
    have h2 : ∑ x, |v x ⬝ᵥ u| ^ p ≤ S ^ (1 - p / 2) * E ^ (p / 2) := by
      have hhold := Finset.sum_rpow_mul_rpow_le univ (f := w)
        (g := fun x => lewisRowWeight v p w x * (v x ⬝ᵥ u) ^ 2) (fun x _ => hw x)
        (fun x _ => mul_nonneg (lewisRowWeight_nonneg v p hw x) (sq_nonneg _))
        (a := 1 - p / 2) (b := p / 2) (by linarith) (by positivity) (by ring)
      rw [← dotProduct_gramMatrix_mulVec] at hhold
      refine le_trans ?_ hhold
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : v x = 0
      · rw [hx, zero_dotProduct, abs_zero, Real.zero_rpow hp.ne']
        exact mul_nonneg (Real.rpow_nonneg (hw x) _) (Real.rpow_nonneg
          (mul_nonneg (lewisRowWeight_nonneg v p hw x) (sq_nonneg _)) _)
      · have hwx : 0 < w x := hw_pos x hx
        rw [lewisRowWeight_of_ne_zero v p w hx, ← sq_abs (v x ⬝ᵥ u)]
        rcases (abs_nonneg (v x ⬝ᵥ u)).eq_or_lt with h0 | hpos
        · simp only [← h0, zero_pow two_ne_zero, mul_zero, Real.zero_rpow hp.ne',
            Real.zero_rpow (by positivity : p / 2 ≠ 0), le_rfl]
        · exact (by real_log : |v x ⬝ᵥ u| ^ p = _).le
    refine ⟨h1, h2, fun x => ?_⟩
    by_cases hx : v x = 0
    · rw [hx, zero_dotProduct, abs_zero, Real.zero_rpow hp.ne']
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (hw x))
        (Finset.sum_nonneg fun y _ => by positivity)
    · have hc_eq : c * c ^ (2 / p - 1) = c ^ (2 / p) := by real_log
      calc |v x ⬝ᵥ u| ^ p ≤ c * w x * E ^ (p / 2) := hpoint x hx
        _ ≤ c * w x * (c ^ (2 / p - 1) * ∑ y, |v y ⬝ᵥ u| ^ p) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hc.le (hw x))
        _ = (c * c ^ (2 / p - 1)) * w x * ∑ y, |v y ⬝ᵥ u| ^ p := by ring
        _ = c ^ (2 / p) * w x * ∑ y, |v y ⬝ᵥ u| ^ p := by rw [hc_eq]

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
    (fun x hx => h.pos_of_row_ne_zero hx) (h.inv_eq ▸ h.posDef.inv)
    (fun x _ => by
      rw [← h.inv_eq, nonsing_inv_nonsing_inv _ h.posDef.det_pos.ne'.isUnit, ← h.weight_eq x,
        one_mul]) u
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
    (fun x hx => h.pos_of_row_ne_zero hx) (h.inv_eq ▸ h.posDef.inv)
    (fun x _ => by
      rw [← h.inv_eq, nonsing_inv_nonsing_inv _ h.posDef.det_pos.ne'.isUnit, ← h.weight_eq x,
        one_mul]) u
  simp only [← h.inv_eq, h.sum_weights_eq_card hp, Real.one_rpow, one_mul] at hres
  exact hres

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
  have hv'_zero : ∀ x, v' x = 0 ↔ v x = 0 := fun x => by
    constructor
    · intro h0
      have h1 : b.repr ⟨v x, Submodule.subset_span ⟨x, rfl⟩⟩ = 0 := Finsupp.ext (congrFun h0)
      exact congrArg Subtype.val ((map_eq_zero_iff _ b.repr.injective).mp h1)
    · intro h0; funext i
      have h1 : (⟨v x, Submodule.subset_span ⟨x, rfl⟩⟩ : S) = 0 := Subtype.ext h0
      simp only [v', h1, map_zero, FunLike.coe_zero, Pi.zero_apply]
  have hv'_span : ∀ u' : Fin r → ℝ, (∀ x, v' x ⬝ᵥ u' = 0) → u' = 0 := fun u' hu' => by
    let φ : S →ₗ[ℝ] ℝ :=
      { toFun := fun s => (b.repr s : Fin r → ℝ) ⬝ᵥ u'
        map_add' := fun s t => by simp [map_add, add_dotProduct]
        map_smul' := fun c s => by simp [map_smul, smul_dotProduct] }
    have hφ0 : ∀ s : S, φ s = 0 := fun ⟨y, hy⟩ => by
      induction hy using Submodule.span_induction with
      | mem z hz => rcases hz with ⟨x, rfl⟩; exact hu' x
      | zero => exact map_zero φ
      | add a c ha hc iha ihc =>
        have : (⟨a + c, Submodule.add_mem _ ha hc⟩ : S) = ⟨a, ha⟩ + ⟨c, hc⟩ := rfl
        rw [this, map_add, iha, ihc, add_zero]
      | smul c a ha iha =>
        have : (⟨c • a, Submodule.smul_mem _ c ha⟩ : S) = c • ⟨a, ha⟩ := rfl
        rw [this, map_smul, iha, smul_zero]
    funext i
    have hi := hφ0 (b i)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.repr_self, dotProduct] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa only [Finsupp.single_eq_same, one_mul, Pi.zero_apply] using hi
    · intro j _ hj; simp [hj.symm]
    · intro hi'; exact (hi' (mem_univ i)).elim
  obtain ⟨M', w, hL, _⟩ := exists_lewisPair v' hv'_span hp
  refine ⟨w, hL.nonneg hp, fun x => (hL.pos_iff hp x).trans (not_congr (hv'_zero x)),
    by simpa only [Fintype.card_fin] using hL.sum_weights_eq_card hp,
    hL.weight_le_one hp, fun u x => ?_⟩
  let u' : Fin r → ℝ := fun i => (b i : ι → ℝ) ⬝ᵥ u
  have hdot : ∀ y : X, v y ⬝ᵥ u = v' y ⬝ᵥ u' := fun y => by
    have hrep : (⟨v y, Submodule.subset_span ⟨y, rfl⟩⟩ : S) = ∑ i : Fin r, v' y i • b i := by
      simpa only [v'] using (b.sum_repr ⟨v y, Submodule.subset_span ⟨y, rfl⟩⟩).symm
    have hval : v y = ∑ i : Fin r, v' y i • (b i : ι → ℝ) := by
      have := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at this
      exact this
    conv_lhs => rw [hval]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, u', Finset.mul_sum, mul_assoc]
  simp_rw [hdot]
  split_ifs with hle
  · rw [one_mul]; exact (hL.bm_of_le_two hp hle u').2.2 x
  · simpa only [Fintype.card_fin] using (hL.bm_of_two_le (le_of_not_ge hle) u').2.2 x

end BanachMazurAndSensitivity

end Matrix
