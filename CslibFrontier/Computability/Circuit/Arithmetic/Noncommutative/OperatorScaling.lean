/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GGOW2016 Operator Scaling: Gurvits' Criterion, Algorithm G Progress, and Capacity Steps

This module formalizes the real analytic core of operator scaling for the
Garg–Gurvits–Oliveira–Wigderson deterministic polynomial-time `ncRANK` algorithm
[GargGurvitsOliveiraWigderson2020], building on [Gurvits2004] and
[LinialSamorodnitskyWigderson1998]:

## Main definitions

* `cpOp` and `cpDual`: completely positive operator `X ↦ ∑ i, A i * X * (A i)ᵀ` and its dual
  `X ↦ ∑ i, (A i)ᵀ * X * A i` (polymorphic over `[CommSemiring R]` for reuse over `ℤ`, `ℚ`, `ℝ`).
* `IsRankDecreasing`: existence of `X.PosSemidef` with `(cpOp A X).rank + c ≤ X.rank`.
* `capacity`: Gurvits operator capacity `sInf { (cpOp A X).det | X.PosDef ∧ X.det = 1 }`.
* `dsDist`: doubly-stochastic distance `((cpOp A 1 - 1) ^ 2).trace + ((cpDual A 1 - 1) ^ 2).trace`.
* `rightNorm`, `leftNorm`, `exactIter`: right/left spectral normalizations and alternating exact
  Algorithm `G` iteration.

## Main results

* `capacity_scale`, `capacity_le_one_of_cpOp_one`, `capacity_le_one_of_cpDual_one`,
  `capacity_leftNorm`, `capacity_rightNorm` (multiplicativity and unit upper bound,
  [Gurvits2004]; [GargGurvitsOliveiraWigderson2020, Sec. 2.1, Propositions 2.7–2.8, pp. 20–21]).
* `trace_sum_kronecker_mul_transpose_le`: matrix Cauchy–Schwarz inequality
  ([GargGurvitsOliveiraWigderson2020, Sec. 2.3, Lemma 2.17, p. 25]).
* `isRankDecreasing_one_iff_transpose`, `not_isRankDecreasing_of_dsDist_lt`, and
  `not_isRankDecreasing_of_dsDist_le_inv_succ`: orthogonal-complement rank-decrease duality and
  Gurvits' doubly-stochastic rank non-decrease theorem for both left- and right-normalized
  operators ([Gurvits2004]; [GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.12, pp. 22–23]).
* `prod_le_exp_neg_min_div_six`, `exp_mul_capacity_le_leftNorm`,
  `exp_mul_capacity_le_rightNorm`, and `exists_exactIter_dsDist_lt`: global clipped exponential
  robust AM-GM matching [GargGurvitsOliveiraWigderson2020, Sec. 5, Lemma 5.1, pp. 45–46] (whereas
  [LinialSamorodnitskyWigderson1998], Combinatorica 20(4) Lemma 3.10, p. 557, gives the local
  expansion `1 - Δ/2 + O(Δ^(3/2))`), per-step exponential capacity progress (Lemma 5.2), and the
  common analytic step of the capacity-growth argument in
  [GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24; Sec. 5, Theorem 5.3,
  pp. 47–48]: Theorem 2.14 uses a lower bound in the integer-input rank decision analysis,
  Theorem 5.3 concludes a multiplicative approximation to capacity, and Lean derives that an exact
  iterate enters the target distance under the stated initial-capacity inequality (unconditional
  capacity lower bounds are tracked in #11594; [Gurvits2004, Theorem 4.6] is the related
  qualitative convergence result).

## Conditional steps (not the cited unconditional theorems)

* `inv_pow_le_capacity_of_blowup_witness` and `inv_pow_le_capacity_rightNorm_of_blowup`:
  conditional capacity lower-bound steps (not [GargGurvitsOliveiraWigderson2020, Theorems 2.18 &
  2.20]): given an explicit small-norm nonnegative-integer blow-up witness `D`, prove
  `((n : ℝ) ^ (2 * n))⁻¹ ≤ capacity A` and
  `((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤ capacity (rightNorm A)` with the blow-up dimension cancelling;
  constructing `D` from `¬ IsRankDecreasing A 1` to obtain unconditional Theorems 2.18 & 2.20
  is tracked in #11594.

## Design note

This module is self-contained over real matrices and completely positive operators, parameterized
over explicit integer blow-up witnesses without depending on a specific noncommutative rank
interface.

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Foundations of Computational Mathematics 20(2),
  2020, pp. 223–290 (preliminary version FOCS 2016; arXiv:1511.03730v4).
* [L. Gurvits, *Classical complexity and quantum entanglement*][Gurvits2004], Journal of Computer
  and System Sciences 69(3), 2004, pp. 448–484.
* [N. Linial, A. Samorodnitsky, and A. Wigderson, *A deterministic strongly polynomial algorithm
  for matrix scaling and approximate permanents*][LinialSamorodnitskyWigderson1998] (journal
  version: Combinatorica 20(4), 2000, Lemma 3.10).
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling

open Finset Matrix
open scoped BigOperators Kronecker MatrixOrder

/-! ### Core definitions -/

/-- Completely positive operator `X ↦ ∑ i, A i * X * (A i)ᵀ` induced by Kraus matrices `A`. -/
@[expose] def cpOp {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  ∑ i : Fin m, A i * X * (A i)ᵀ

/-- Dual completely positive operator `X ↦ ∑ i, (A i)ᵀ * X * A i`. -/
@[expose] def cpDual {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  ∑ i : Fin m, (A i)ᵀ * X * A i

/-- `A` is `c`-rank-decreasing if some PSD `X` satisfies `(cpOp A X).rank + c ≤ X.rank`. -/
@[expose] def IsRankDecreasing {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (c : ℕ) : Prop :=
  ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ (cpOp A X).rank + c ≤ X.rank

/-- Gurvits operator capacity `inf { det (cpOp A X) | X ≻ 0, det X = 1 }`. -/
@[expose] noncomputable def capacity {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { r : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧ X.det = 1 ∧ (cpOp A X).det = r }

/-- Doubly-stochastic distance `tr((T(I) - I)²) + tr((T*(I) - I)²)`. -/
@[expose] def dsDist {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((cpOp A 1 - 1) ^ 2).trace + ((cpDual A 1 - 1) ^ 2).trace

/-- Right spectral normalization `A_i ↦ A_i * T*(I)^{-1/2}`. -/
@[expose] noncomputable def rightNorm {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Fin m → Matrix (Fin n) (Fin n) ℝ :=
  fun i => A i * (CFC.sqrt (cpDual A 1))⁻¹

/-- Left spectral normalization `A_i ↦ T(I)^{-1/2} * A_i`. -/
@[expose] noncomputable def leftNorm {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Fin m → Matrix (Fin n) (Fin n) ℝ :=
  fun i => (CFC.sqrt (cpOp A 1))⁻¹ * A i

/-- Exact alternating Algorithm `G` sequence starting from `rightNorm A` (`j = 0`). -/
@[expose] noncomputable def exactIter {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ℕ → (Fin m → Matrix (Fin n) (Fin n) ℝ)
  | 0 => rightNorm A
  | j + 1 => if j % 2 = 0 then leftNorm (exactIter A j) else rightNorm (exactIter A j)

/-! ### Basic operator, trace, PSD, and spectral-square-root identities -/

theorem cpDual_eq_cpOp_transpose {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    cpDual A X = cpOp (fun i => (A i)ᵀ) X := by
  simp only [cpDual, cpOp, transpose_transpose]

theorem dsDist_transpose {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    dsDist (fun i => (A i)ᵀ) = dsDist A := by
  simp only [dsDist, cpDual_eq_cpOp_transpose, transpose_transpose, add_comm]

theorem cpOp_scale {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (B C X : Matrix (Fin n) (Fin n) R) :
    cpOp (fun i => B * A i * C) X = B * cpOp A (C * X * Cᵀ) * Bᵀ := by
  simp only [cpOp, Finset.mul_sum, Finset.sum_mul, transpose_mul, Matrix.mul_assoc]

theorem cpOp_smul {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (a : R) (X : Matrix (Fin n) (Fin n) R) :
    cpOp A (a • X) = a • cpOp A X := by
  simp only [cpOp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

theorem trace_cpOp_mul {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    (cpOp A X * Y).trace = (X * cpDual A Y).trace := by
  simp only [cpOp, cpDual, Finset.sum_mul, Finset.mul_sum, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem trace_cpOp_one_eq_trace_cpDual_one {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) :
    (cpOp A 1).trace = (cpDual A 1).trace := by
  simpa only [mul_one, one_mul] using trace_cpOp_mul A 1 1

theorem cpOp_posSemidef {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    (cpOp A X).PosSemidef := by
  classical
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ => PosSemidef.add) PosSemidef.zero
    fun i _ => by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same (A i)

theorem cpDual_posSemidef {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    (cpDual A X).PosSemidef := by
  rw [cpDual_eq_cpOp_transpose]
  exact cpOp_posSemidef _ hX

private theorem trace_mul_transpose_eq_sum_sq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : (M * Mᵀ).trace = ∑ i : p, ∑ j : q, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private theorem trace_mul_transpose_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : 0 ≤ (M * Mᵀ).trace := by
  rw [trace_mul_transpose_eq_sum_sq]
  positivity

private theorem det_inv_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M⁻¹.det = M.det⁻¹ := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv']

private theorem transpose_sqrt_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M :=
  (CFC.sqrt_nonneg M).posSemidef.isHermitian.isSymm.eq

private theorem det_inv_sqrt_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ((CFC.sqrt M)⁻¹).det ^ 2 = M.det⁻¹ := by
  rw [det_inv_real, show (CFC.sqrt M).det = Real.sqrt M.det by simpa using hM.posSemidef.det_sqrt,
    inv_pow, Real.sq_sqrt hM.det_pos.le]

theorem cpOp_leftNorm_one {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : (cpOp A 1).PosDef) : cpOp (leftNorm A) 1 = 1 := by
  let S := CFC.sqrt (cpOp A 1)
  have hS_unit : IsUnit S.det := h.isStrictlyPositive.sqrt.posDef.det_pos.ne'.isUnit
  have hS_t : S⁻¹ᵀ = S⁻¹ := by
    rw [transpose_nonsing_inv, transpose_sqrt_eq]
  have hsc : cpOp (leftNorm A) 1 = S⁻¹ * cpOp A 1 * S⁻¹ := by
    rw [show leftNorm A = fun i => S⁻¹ * A i * 1 from funext fun i => (mul_one _).symm, cpOp_scale]
    simp only [mul_one, transpose_one, hS_t]
  rw [hsc, ← CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg]
  calc S⁻¹ * (S * S) * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hS_unit, mul_nonsing_inv _ hS_unit, one_mul]

theorem cpDual_rightNorm_one {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : (cpDual A 1).PosDef) : cpDual (rightNorm A) 1 = 1 := by
  rw [cpDual_eq_cpOp_transpose,
    show (fun i => (rightNorm A i)ᵀ) = leftNorm (fun i => (A i)ᵀ) from funext fun i => by
      simp only [rightNorm, leftNorm, transpose_mul, transpose_nonsing_inv, transpose_sqrt_eq,
        ← cpDual_eq_cpOp_transpose]]
  exact cpOp_leftNorm_one (by rwa [← cpDual_eq_cpOp_transpose])

private theorem posDef_of_posSemidef_of_rank_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hr : M.rank = n) : M.PosDef := by
  have hne : ∀ k : Fin n, hM.isHermitian.eigenvalues k ≠ 0 := by
    rw [hM.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hr
    have hfilt := Finset.eq_univ_of_card (univ.filter (hM.isHermitian.eigenvalues · ≠ 0))
      (by rw [hr, Fintype.card_fin])
    intro k
    exact Finset.filter_eq_self.mp hfilt k (mem_univ k)
  refine hM.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr ?_)
  rw [show M.det = ∏ k : Fin n, hM.isHermitian.eigenvalues k by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.isHermitian.det_eq_prod_eigenvalues]
  exact (Finset.prod_ne_zero_iff.mpr fun k _ => hne k).isUnit

theorem cpOp_posDef_of_not_isRankDecreasing {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hnd : ¬ IsRankDecreasing A 1) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    (cpOp A X).PosDef := by
  have hXrank : X.rank = n := by
    rw [hX.isHermitian.rank_eq_card_non_zero_eigs,
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun k => (hX.eigenvalues_pos k).ne'),
      Fintype.card_fin]
  have hTX_ge : n ≤ (cpOp A X).rank := by
    by_contra hlt
    exact hnd ⟨X, hX.posSemidef, by omega⟩
  have hTX_le : (cpOp A X).rank ≤ n := by
    simpa only [Fintype.card_fin] using rank_le_card_height (cpOp A X)
  exact posDef_of_posSemidef_of_rank_eq (cpOp_posSemidef A hX.posSemidef) (by omega)

/-- AM-GM determinant-trace inequality `det M ≤ (tr M / n) ^ n` for any `n × n` real PSD matrix. -/
private theorem det_le_trace_div_pow_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 1 ≤ Fintype.card ι) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M.det ≤ (M.trace / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  let k : ℝ := Fintype.card ι
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hcard
  have hw_sum : ∑ _i ∈ (univ : Finset ι), (1 / k) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    dsimp only [k]
    field_simp [hk_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ (fun _ => 1 / k)
    hM.isHermitian.eigenvalues (fun _ _ => by positivity) hw_sum fun i _ => hM.eigenvalues_nonneg i
  have hpow := pow_le_pow_left₀
    (prod_nonneg fun i _ => Real.rpow_nonneg (hM.eigenvalues_nonneg i) _) hamgm (Fintype.card ι)
  have hlhs : (∏ i : ι, hM.isHermitian.eigenvalues i ^ (1 / k)) ^ Fintype.card ι = M.det := by
    rw [← Finset.prod_pow, hM.isHermitian.det_eq_prod_eigenvalues]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hM.eigenvalues_nonneg i),
      show (1 / k) * (Fintype.card ι : ℝ) = 1 from by
        dsimp only [k]
        field_simp [hk_pos.ne'],
      Real.rpow_one, RCLike.ofReal_real_eq_id]
    rfl
  have hrhs : ∑ i : ι, (1 / k) * hM.isHermitian.eigenvalues i = M.trace / k := by
    rw [← Finset.mul_sum, hM.isHermitian.trace_eq_sum_eigenvalues, one_div_mul_eq_div]
    rfl
  rwa [hlhs, hrhs] at hpow

/-! ### Capacity properties, scaling, and upper bound -/

private theorem capacity_set_nonempty {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    { r : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        X.PosDef ∧ X.det = 1 ∧ (cpOp A X).det = r }.Nonempty :=
  ⟨(cpOp A 1).det, 1, PosDef.one, det_one, rfl⟩

private theorem capacity_set_bddBelow {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    BddBelow
      { r : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧ X.det = 1 ∧ (cpOp A X).det = r } := by
  refine ⟨0, ?_⟩
  rintro r ⟨X, hX, -, rfl⟩
  exact (cpOp_posSemidef A hX.posSemidef).det_nonneg

theorem capacity_nonneg {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : 0 ≤ capacity A :=
  le_csInf (capacity_set_nonempty A) fun _ ⟨_, hX, _, hr⟩ =>
    hr ▸ (cpOp_posSemidef A hX.posSemidef).det_nonneg

theorem capacity_le_det {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (hdet : X.det = 1) :
    capacity A ≤ (cpOp A X).det :=
  csInf_le (capacity_set_bddBelow A) ⟨X, hX, hdet, rfl⟩

theorem le_capacity {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {r : ℝ}
    (hr : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → X.det = 1 → r ≤ (cpOp A X).det) :
    r ≤ capacity A :=
  le_csInf (capacity_set_nonempty A) fun _ ⟨X, hX, hdet, hEq⟩ => hEq ▸ hr X hX hdet

private theorem capacity_scale_ge {m n : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {B C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.det ≠ 0) :
    B.det ^ 2 * C.det ^ 2 * capacity A ≤ capacity (fun i => B * A i * C) := by
  refine le_capacity _ fun X hX hXdet => ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2_pos : 0 < C.det ^ 2 := sq_pos_of_ne_zero hC
  let α : ℝ := (C.det ^ 2) ^ (-(1 / (n : ℝ)))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hc2_pos _
  have hα_pow : α ^ n = (C.det ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc2_pos.le]
    have : -(1 / (n : ℝ)) * (n : ℝ) = -1 := by field_simp [hn_pos.ne']
    rw [this, Real.rpow_neg_one]
  let Y : Matrix (Fin n) (Fin n) ℝ := α • (C * X * Cᵀ)
  have hCinj : Function.Injective C.vecMul := by
    intro u v huv
    have := congrArg (· ᵥ* C⁻¹) huv
    simpa only [vecMul_vecMul, mul_nonsing_inv _ hC.isUnit, vecMul_one] using this
  have hCXC : (C * X * Cᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hX.mul_mul_conjTranspose_same hCinj
  have hY : Y.PosDef := hCXC.smul hα_pos
  have hYdet : Y.det = 1 := by
    simp only [Y, det_smul, Fintype.card_fin, det_mul, det_transpose, hXdet, mul_one, ← sq,
      hα_pow, inv_mul_cancel₀ hc2_pos.ne']
  have hdet_eq : (cpOp (fun i => B * A i * C) X).det =
      B.det ^ 2 * C.det ^ 2 * (cpOp A Y).det := by
    rw [cpOp_scale, det_mul, det_mul, det_transpose]
    have hY_op : (cpOp A Y).det = α ^ n * (cpOp A (C * X * Cᵀ)).det := by
      simp only [Y, cpOp_smul, det_smul, Fintype.card_fin]
    rw [hY_op, hα_pow]
    field_simp [hc2_pos.ne']
  rw [hdet_eq]
  exact mul_le_mul_of_nonneg_left (capacity_le_det A hY hYdet) (by positivity)

/-- **Capacity multiplicativity under invertible scaling** ([Gurvits2004];
[GargGurvitsOliveiraWigderson2020, Sec. 2.1, Proposition 2.7, p. 20]). -/
theorem capacity_scale {m n : ℕ} (hn : 1 ≤ n)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {B C : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    capacity (fun i => B * A i * C) = B.det ^ 2 * C.det ^ 2 * capacity A := by
  refine le_antisymm ?_ (capacity_scale_ge hn A hC)
  have hBi : B⁻¹.det ≠ 0 := by rw [det_inv_real]; exact inv_ne_zero hB
  have hCi : C⁻¹.det ≠ 0 := by rw [det_inv_real]; exact inv_ne_zero hC
  have hrev := capacity_scale_ge hn (fun i => B * A i * C) (B := B⁻¹) (C := C⁻¹) hCi
  have hback : (fun i => B⁻¹ * (B * A i * C) * C⁻¹) = A := by
    funext i
    calc B⁻¹ * (B * A i * C) * C⁻¹
        = (B⁻¹ * B) * A i * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A i := by rw [nonsing_inv_mul _ hB.isUnit, mul_nonsing_inv _ hC.isUnit, one_mul, mul_one]
  rw [hback, det_inv_real, det_inv_real, inv_pow, inv_pow] at hrev
  have hpos : 0 < B.det ^ 2 * C.det ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrev hpos.le
  calc capacity (fun i => B * A i * C)
      = (B.det ^ 2 * C.det ^ 2) * ((B.det ^ 2)⁻¹ * (C.det ^ 2)⁻¹ *
          capacity (fun i => B * A i * C)) := by field_simp [hB, hC]
    _ ≤ B.det ^ 2 * C.det ^ 2 * capacity A := hmul

theorem capacity_leftNorm {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : (cpOp A 1).PosDef) :
    capacity (leftNorm A) = (cpOp A 1).det⁻¹ * capacity A := by
  have hSi : ((CFC.sqrt (cpOp A 1))⁻¹).det ≠ 0 := by
    rw [det_inv_real]
    exact inv_ne_zero h.isStrictlyPositive.sqrt.posDef.det_pos.ne'
  rw [show leftNorm A = fun i => (CFC.sqrt (cpOp A 1))⁻¹ * A i * 1 from
      funext fun i => (mul_one _).symm,
    capacity_scale hn A hSi (by simp), det_inv_sqrt_sq h, det_one, one_pow, mul_one]

theorem capacity_rightNorm {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : (cpDual A 1).PosDef) :
    capacity (rightNorm A) = (cpDual A 1).det⁻¹ * capacity A := by
  have hSi : ((CFC.sqrt (cpDual A 1))⁻¹).det ≠ 0 := by
    rw [det_inv_real]
    exact inv_ne_zero h.isStrictlyPositive.sqrt.posDef.det_pos.ne'
  rw [show rightNorm A = fun i => 1 * A i * (CFC.sqrt (cpDual A 1))⁻¹ from
      funext fun i => by simp only [rightNorm, one_mul],
    capacity_scale hn A (by simp) hSi, det_inv_sqrt_sq h, det_one, one_pow, one_mul]

/-- **Capacity upper bound (`≤ 1`) for left-normalized operators**
([GargGurvitsOliveiraWigderson2020, Sec. 2.1, Proposition 2.8, p. 21]). -/
theorem capacity_le_one_of_cpOp_one {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : cpOp A 1 = 1) : capacity A ≤ 1 := by
  simpa only [h, det_one] using capacity_le_det A PosDef.one det_one

/-- **Capacity upper bound (`≤ 1`) for right-normalized operators**
([GargGurvitsOliveiraWigderson2020, Sec. 2.1, Proposition 2.8, p. 21]). -/
theorem capacity_le_one_of_cpDual_one {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : cpDual A 1 = 1) : capacity A ≤ 1 := by
  have htr : (cpOp A 1).trace = (n : ℝ) := by
    rw [trace_cpOp_one_eq_trace_cpDual_one, h, trace_one, Fintype.card_fin]
  have hamgm := det_le_trace_div_pow_of_posSemidef (by simpa only [Fintype.card_fin] using hn)
    (cpOp_posSemidef A PosDef.one.posSemidef)
  rw [Fintype.card_fin, htr, div_self (Nat.cast_pos.mpr hn).ne', one_pow] at hamgm
  exact (capacity_le_det A PosDef.one det_one).trans hamgm

/-! ### Matrix Cauchy–Schwarz (Lemma 2.17) -/

/-- **Matrix Cauchy–Schwarz inequality**
([GargGurvitsOliveiraWigderson2020, Sec. 2.3, Lemma 2.17, p. 25]). -/
theorem trace_sum_kronecker_mul_transpose_le {m d₁ d₂ : ℕ}
    (C : Fin m → Matrix (Fin d₁) (Fin d₁) ℝ)
    (D : Fin m → Matrix (Fin d₂) (Fin d₂) ℝ) :
    ((∑ i : Fin m, C i ⊗ₖ D i) * (∑ j : Fin m, C j ⊗ₖ D j)ᵀ).trace ≤
      (∑ i : Fin m, (C i * (C i)ᵀ).trace) * (∑ j : Fin m, (D j * (D j)ᵀ).trace) := by
  have hterm : ∀ i j : Fin m,
      2 * ((C i * (C j)ᵀ).trace * (D i * (D j)ᵀ).trace) ≤
        (C i * (C i)ᵀ).trace * (D j * (D j)ᵀ).trace +
          (C j * (C j)ᵀ).trace * (D i * (D i)ᵀ).trace := fun i j => by
    let M := C i ⊗ₖ D j - C j ⊗ₖ D i
    have hnn : 0 ≤ (M * Mᵀ).trace := trace_mul_transpose_nonneg M
    have hD_sym : (D j * (D i)ᵀ).trace = (D i * (D j)ᵀ).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose]
    have hC_sym : (C j * (C i)ᵀ).trace = (C i * (C j)ᵀ).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose]
    have hexp : (M * Mᵀ).trace =
        (C i * (C i)ᵀ).trace * (D j * (D j)ᵀ).trace +
          (C j * (C j)ᵀ).trace * (D i * (D i)ᵀ).trace -
          2 * ((C i * (C j)ᵀ).trace * (D i * (D j)ᵀ).trace) := by
      dsimp only [M]
      rw [transpose_sub, mul_sub, sub_mul, sub_mul, trace_sub, trace_sub, trace_sub]
      simp only [← kroneckerMap_transpose, ← mul_kronecker_mul, trace_kronecker, hD_sym, hC_sym]
      ring
    linarith only [hnn, hexp]
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hterm i j
  have hlhs : ((∑ i : Fin m, C i ⊗ₖ D i) * (∑ j : Fin m, C j ⊗ₖ D j)ᵀ).trace =
      ∑ i : Fin m, ∑ j : Fin m, (C i * (C j)ᵀ).trace * (D i * (D j)ᵀ).trace := by
    rw [transpose_sum, Finset.sum_mul, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, trace_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, trace_kronecker]
  rw [hlhs]
  simp only [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul] at hsum
  linarith only [hsum]

/-! ### Blow-up-witness conditional capacity lower-bound steps -/

private theorem ker_cpOp_eq_iInter {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (w : Fin n → ℝ) :
    cpOp A X *ᵥ w = 0 ↔ ∀ i : Fin m, X *ᵥ ((A i)ᵀ *ᵥ w) = 0 := by
  rw [← (cpOp_posSemidef A hX).dotProduct_mulVec_zero_iff, star_trivial]
  have hsum : w ⬝ᵥ (cpOp A X *ᵥ w) = ∑ i : Fin m, ((A i)ᵀ *ᵥ w) ⬝ᵥ (X *ᵥ ((A i)ᵀ *ᵥ w)) := by
    simp only [cpOp, sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun i _ => by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hsum, sum_eq_zero_iff_of_nonneg fun i _ => by
    simpa only [star_trivial] using hX.dotProduct_mulVec_nonneg ((A i)ᵀ *ᵥ w)]
  exact forall_congr' fun i => by
    simpa only [mem_univ, true_implies, star_trivial] using
      hX.dotProduct_mulVec_zero_iff (x := (A i)ᵀ *ᵥ w)

private theorem sum_kronecker_map_int {m n d : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ) (D : Fin m → Matrix (Fin d) (Fin d) ℕ) :
    (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℝ) ⊗ₖ (A i).map (Int.cast : ℤ → ℝ)) =
      (Int.castRingHom ℝ).mapMatrix (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i) := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sum_apply, kroneckerMap_apply,
    Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

/-- Shared kernel-lift helper: if `det (∑ i, DR i ⊗ₖ AR i) ≠ 0` for `d ≥ 1` and `X.PosDef`, then
`(cpOp AR X).PosDef`. -/
private theorem posDef_cpOp_of_kron_det_ne {m n d : ℕ} (hd : 1 ≤ d)
    {AR : Fin m → Matrix (Fin n) (Fin n) ℝ} {DR : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hdet : (∑ i : Fin m, DR i ⊗ₖ AR i).det ≠ 0)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    (cpOp AR X).PosDef := by
  refine (cpOp_posSemidef AR hX.posSemidef).posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr ?_)
  by_contra hnu
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr (by_contra fun h => hnu (Ne.isUnit h))
  have hAtv : ∀ i : Fin m, (AR i)ᵀ *ᵥ v = 0 := fun i => by
    have h0 := congrArg (X⁻¹ *ᵥ ·) ((ker_cpOp_eq_iInter AR hX.posSemidef v).mp hv i)
    rw [mulVec_mulVec, nonsing_inv_mul _ hX.det_pos.ne'.isUnit, one_mulVec, mulVec_zero] at h0
    exact h0
  let k0 : Fin d := ⟨0, hd⟩
  let w : Fin d × Fin n → ℝ := fun p => if p.1 = k0 then v p.2 else 0
  have hw0 : w ≠ 0 := fun hw => hv0 <| funext fun j => by
    simpa only [w, ↓reduceIte, Pi.zero_apply] using congrFun hw (k0, j)
  have hker : (∑ i : Fin m, DR i ⊗ₖ AR i)ᵀ *ᵥ w = 0 := by
    ext ⟨r₁, r₂⟩
    rw [transpose_sum, sum_mulVec, Finset.sum_apply, Pi.zero_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [← kroneckerMap_transpose, mulVec, dotProduct, Fintype.sum_prod_type]
    calc ∑ x₁ : Fin d, ∑ x₂ : Fin n, ((DR i)ᵀ ⊗ₖ (AR i)ᵀ) (r₁, r₂) (x₁, x₂) * w (x₁, x₂)
        = ∑ x₂ : Fin n, (DR i)ᵀ r₁ k0 * (AR i)ᵀ r₂ x₂ * v x₂ := by
          rw [Fintype.sum_eq_single k0]
          · simp only [w, ↓reduceIte, kroneckerMap_apply]
          · intro x₁ hx₁
            exact sum_eq_zero fun _ _ => by simp only [w, hx₁, ↓reduceIte, mul_zero]
      _ = (DR i)ᵀ r₁ k0 * ((AR i)ᵀ *ᵥ v) r₂ := by
          simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [hAtv i, Pi.zero_apply, mul_zero]
  exact hdet ((det_transpose _).symm.trans (exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hker⟩))

/-- Conditional step (not [GargGurvitsOliveiraWigderson2020, Sec. 2.3, Theorem 2.18, pp. 26–27]):
given an explicit small-norm nonnegative-integer blow-up witness
`D : Fin m → Matrix (Fin d) (Fin d) ℕ` (`d ≥ 1`) with `det (∑ i, D i ⊗ₖ A i) ≠ 0`, proves
`((n : ℝ) ^ (2 * n))⁻¹ ≤ capacity A` with `d` cancelling. Constructing `D` from
`¬ IsRankDecreasing A 1` for the unconditional Theorem 2.18 is tracked in #11594. -/
theorem inv_pow_le_capacity_of_blowup_witness {m n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (D : Fin m → Matrix (Fin d) (Fin d) ℕ)
    (hdet_ne : (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0)
    (hnorm : ∑ i : Fin m, ∑ k : Fin d, ∑ l : Fin d, (D i k l) ^ 2 ≤ n ^ 2 * d) :
    ((n : ℝ) ^ (2 * n))⁻¹ ≤ capacity (fun i => (A i).map (Int.cast : ℤ → ℝ)) := by
  let AR : Fin m → Matrix (Fin n) (Fin n) ℝ := fun i => (A i).map (Int.cast : ℤ → ℝ)
  let DR : Fin m → Matrix (Fin d) (Fin d) ℝ := fun i => (D i).map (Nat.cast : ℕ → ℝ)
  have hdet_ge_one : (1 : ℝ) ≤ |(∑ i : Fin m, DR i ⊗ₖ AR i).det| := by
    rw [sum_kronecker_map_int, ← RingHom.map_det, Int.coe_castRingHom]
    exact_mod_cast Int.one_le_abs hdet_ne
  have hdetR : (∑ i : Fin m, DR i ⊗ₖ AR i).det ≠ 0 := by
    rwa [sum_kronecker_map_int, ← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero]
  have hDR_tr : ∑ i : Fin m, (DR i * (DR i)ᵀ).trace ≤ (n : ℝ) ^ 2 * (d : ℝ) := by
    simpa only [trace_mul_transpose_eq_sum_sq, DR, map_apply, Nat.cast_sum, Nat.cast_pow,
      Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnorm
  refine le_capacity AR fun X hX hXdet => ?_
  have hTX_pos : (cpOp AR X).PosDef := posDef_cpOp_of_kron_det_ne hd hdetR hX
  let S_X := CFC.sqrt X
  let S_T := (CFC.sqrt (cpOp AR X))⁻¹
  let C : Fin m → Matrix (Fin n) (Fin n) ℝ := fun i => S_T * AR i * S_X
  have hB1 : cpOp (fun i => AR i * S_X) 1 = cpOp AR X := by
    simpa only [S_X, one_mul, mul_one, transpose_one, transpose_sqrt_eq,
      CFC.sqrt_mul_sqrt_self _ hX.posSemidef.nonneg] using cpOp_scale AR 1 S_X 1
  have hC_sum : ∑ i : Fin m, C i * (C i)ᵀ = 1 := by
    have hCeq : C = leftNorm (fun i => AR i * S_X) :=
      funext fun i => by simp only [C, leftNorm, S_T, hB1, Matrix.mul_assoc]
    simpa only [cpOp, mul_one, hCeq] using cpOp_leftNorm_one (hB1.symm ▸ hTX_pos)
  let Y : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ := ∑ i : Fin m, DR i ⊗ₖ C i
  have hY_fac : Y = (1 ⊗ₖ S_T) * (∑ i : Fin m, DR i ⊗ₖ AR i) * (1 ⊗ₖ S_X) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
  have hdet_YYt_ge : (cpOp AR X).det⁻¹ ^ d ≤ (Y * Yᵀ).det := by
    have hSX_sq : S_X.det ^ 2 = 1 := by
      rw [show S_X.det = Real.sqrt X.det by simpa using hX.posSemidef.det_sqrt, hXdet,
        Real.sqrt_one, one_pow]
    rw [det_mul, det_transpose, ← sq, hY_fac, det_mul, det_mul, det_kronecker, det_kronecker,
      det_one, one_pow, one_mul, one_mul, Fintype.card_fin, mul_pow, mul_pow, ← pow_mul,
      ← pow_mul, mul_comm d 2, pow_mul, pow_mul, det_inv_sqrt_sq hTX_pos, hSX_sq, one_pow, mul_one]
    exact le_mul_of_one_le_right (pow_nonneg (inv_nonneg.mpr hTX_pos.det_pos.le) d) <| by
      rw [← sq_abs]
      exact one_le_pow₀ hdet_ge_one
  have htr_YYt_le : (Y * Yᵀ).trace ≤ (n : ℝ) ^ 3 * (d : ℝ) := by
    have hCtr : ∑ i : Fin m, (C i * (C i)ᵀ).trace = (n : ℝ) := by
      rw [← trace_sum, hC_sum, trace_one, Fintype.card_fin]
    calc (Y * Yᵀ).trace
        ≤ (∑ i : Fin m, (DR i * (DR i)ᵀ).trace) * (n : ℝ) :=
          hCtr ▸ trace_sum_kronecker_mul_transpose_le DR C
      _ ≤ ((n : ℝ) ^ 2 * (d : ℝ)) * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 * (d : ℝ) := by ring
  have hdet_YYt_le : (Y * Yᵀ).det ≤ ((n : ℝ) ^ (2 * n)) ^ d := by
    have hcard : 1 ≤ Fintype.card (Fin d × Fin n) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_pos hd hn
    have hamgm := det_le_trace_div_pow_of_posSemidef hcard (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Y)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hamgm
    have hdiv : (Y * Yᵀ).trace / ((d : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [htr_YYt_le]
    calc (Y * Yᵀ).det
        ≤ ((Y * Yᵀ).trace / ((d : ℝ) * (n : ℝ))) ^ (d * n) := hamgm
      _ ≤ ((n : ℝ) ^ 2) ^ (d * n) :=
          pow_le_pow_left₀ (div_nonneg (trace_mul_transpose_nonneg Y) (by positivity)) hdiv _
      _ = ((n : ℝ) ^ (2 * n)) ^ d := by
          rw [← pow_mul, ← pow_mul, mul_comm d n, mul_assoc]
  have hinv_le : (cpOp AR X).det⁻¹ ≤ (n : ℝ) ^ (2 * n) :=
    (pow_le_pow_iff_left₀ (inv_nonneg.mpr hTX_pos.det_pos.le) (by positivity)
      (by omega : d ≠ 0)).mp (hdet_YYt_ge.trans hdet_YYt_le)
  exact (inv_le_comm₀ hTX_pos.det_pos (by positivity)).mp hinv_le

/-- Conditional step (not [GargGurvitsOliveiraWigderson2020, Sec. 2.3, Theorem 2.20, p. 28]):
given an explicit small-norm nonnegative-integer blow-up witness `D` and entry bound `M`, proves
`((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤ capacity (rightNorm A)`. Constructing `D` from
`¬ IsRankDecreasing A 1` for the unconditional Theorem 2.20 is tracked in #11594. -/
theorem inv_pow_le_capacity_rightNorm_of_blowup {m n d M : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (A : Fin m → Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i r c, |A i r c| ≤ (M : ℤ))
    (D : Fin m → Matrix (Fin d) (Fin d) ℕ)
    (hdet_ne : (∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i).det ≠ 0)
    (hnorm : ∑ i : Fin m, ∑ k : Fin d, ∑ l : Fin d, (D i k l) ^ 2 ≤ n ^ 2 * d) :
    ((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤
      capacity (rightNorm (fun i => (A i).map (Int.cast : ℤ → ℝ))) := by
  let AR : Fin m → Matrix (Fin n) (Fin n) ℝ := fun i => (A i).map (Int.cast : ℤ → ℝ)
  let DR : Fin m → Matrix (Fin d) (Fin d) ℝ := fun i => (D i).map (Nat.cast : ℕ → ℝ)
  have hdetR_t : (∑ i : Fin m, (DR i)ᵀ ⊗ₖ (AR i)ᵀ).det ≠ 0 := by
    have ht_eq : (∑ i : Fin m, (DR i)ᵀ ⊗ₖ (AR i)ᵀ) = (∑ i : Fin m, DR i ⊗ₖ AR i)ᵀ := by
      rw [transpose_sum]
      exact sum_congr rfl fun i _ => kroneckerMap_transpose _ _ _
    rw [ht_eq, det_transpose, sum_kronecker_map_int, ← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr hdet_ne
  have hTstar_pos : (cpDual AR 1).PosDef := by
    rw [cpDual_eq_cpOp_transpose]
    exact posDef_cpOp_of_kron_det_ne hd hdetR_t PosDef.one
  have htr_le : (cpDual AR 1).trace ≤ (M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) ^ 2 := by
    rw [← trace_cpOp_one_eq_trace_cpDual_one]
    simp only [cpOp, mul_one, trace_sum, trace_mul_transpose_eq_sum_sq, AR, map_apply]
    calc ∑ i : Fin m, ∑ r : Fin n, ∑ c : Fin n, ((A i r c : ℝ)) ^ 2
        ≤ ∑ _i : Fin m, ∑ _r : Fin n, ∑ _c : Fin n, (M : ℝ) ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun r _ => sum_le_sum fun c _ => by
            have habs : |(A i r c : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hA i r c
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hdet_le : (cpDual AR 1).det ≤ ((M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ)) ^ n := by
    have hamgm := det_le_trace_div_pow_of_posSemidef (by simpa only [Fintype.card_fin] using hn)
      hTstar_pos.posSemidef
    rw [Fintype.card_fin] at hamgm
    have htr_nn : 0 ≤ (cpDual AR 1).trace := by
      rw [hTstar_pos.isHermitian.trace_eq_sum_eigenvalues]
      exact sum_nonneg fun i _ => (hTstar_pos.eigenvalues_pos i).le
    have hdiv : (cpDual AR 1).trace / (n : ℝ) ≤ (M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [htr_le]
    exact hamgm.trans (pow_le_pow_left₀ (by positivity) hdiv n)
  rw [capacity_rightNorm hn hTstar_pos]
  have hprod_le : (cpDual AR 1).det * (n : ℝ) ^ (2 * n) ≤ ((M * m * n : ℝ)) ^ (3 * n) := by
    have hbase : (M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) ^ 3 ≤ ((M : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3 := by
      have h1 : M ^ 2 ≤ M ^ 3 := by
        rw [sq, pow_succ']
        exact Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) M)
      have h2 : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
      exact_mod_cast (by calc M ^ 2 * m * n ^ 3 ≤ M ^ 3 * m ^ 3 * n ^ 3 := by gcongr
        _ = (M * m * n) ^ 3 := by ring : M ^ 2 * m * n ^ 3 ≤ (M * m * n) ^ 3)
    calc (cpDual AR 1).det * (n : ℝ) ^ (2 * n)
        ≤ ((M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ)) ^ n * ((n : ℝ) ^ 2) ^ n := by
          rw [← pow_mul]
          gcongr
      _ = ((M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) ^ 3) ^ n := by
          rw [← mul_pow]
          congr 1
          ring
      _ ≤ (((M : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3) ^ n := by gcongr
      _ = ((M * m * n : ℝ)) ^ (3 * n) := by rw [← pow_mul]
  have h1 : ((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤ (cpDual AR 1).det⁻¹ * ((n : ℝ) ^ (2 * n))⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hTstar_pos.det_pos (by positivity)) hprod_le
  exact h1.trans (mul_le_mul_of_nonneg_left
    (inv_pow_le_capacity_of_blowup_witness hn hd A D hdet_ne hnorm)
    (inv_nonneg.mpr hTstar_pos.det_pos.le))

/-! ### Rank-Decrease Duality & Gurvits' Criterion (Theorem 2.12) -/

private theorem trace_le_rank_of_posSemidef_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (h1mM : (1 - M).PosSemidef) : M.trace ≤ (M.rank : ℝ) := by
  classical
  let ev := hM.isHermitian.eigenvalues
  have hev_le1 : ∀ k : Fin n, ev k ≤ 1 :=
    hM.isHermitian.le_smul_one_iff_eigenvalues_le.mp (by simpa [one_smul, Matrix.le_iff] using h1mM)
  rw [hM.isHermitian.trace_eq_sum_eigenvalues, hM.isHermitian.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← Finset.sum_filter_add_sum_filter_not univ (ev · ≠ 0)]
  have h0 : ∑ k ∈ univ.filter (fun k => ¬ ev k ≠ 0), ev k = 0 :=
    sum_eq_zero fun k hk => not_not.mp (mem_filter.mp hk).2
  rw [h0, add_zero]
  calc ∑ k ∈ univ.filter (ev · ≠ 0), ev k
      ≤ ∑ _k ∈ univ.filter (ev · ≠ 0), (1 : ℝ) := sum_le_sum fun k _ => hev_le1 k
    _ = ((univ.filter (ev · ≠ 0)).card : ℝ) := by simp

/-- Every real PSD matrix `X` has an orthogonal range projection `P` (`P ≽ 0`, `1 - P ≽ 0`,
`P² = P`, `tr P = rank X`) with the same kernel as `X`. -/
private theorem exists_rangeProj_of_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      P.PosSemidef ∧ (1 - P).PosSemidef ∧ P * P = P ∧
      P.trace = (X.rank : ℝ) ∧ ∀ v : Fin n → ℝ, X *ᵥ v = 0 ↔ P *ᵥ v = 0 := by
  classical
  let f : ℝ → ℝ := fun x => if 0 < x then 1 else 0
  let P : Matrix (Fin n) (Fin n) ℝ := cfc f X
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp <|
    cfc_nonneg fun x _ => by
      dsimp only [f]
      split_ifs <;> norm_num
  have h1mP_psd : (1 - P).PosSemidef := by
    refine Matrix.le_iff.mp ?_
    rw [← cfc_const_one ℝ X (ha := hX.isHermitian.isSelfAdjoint)]
    refine hX.isHermitian.cfc_le_cfc_iff.mpr fun _ => ?_
    dsimp only [f]
    split_ifs <;> norm_num
  have hP_sq : P * P = P := by
    rw [← cfc_mul f f X (Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix X f)
      (Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix X f)]
    refine cfc_congr fun _ _ => ?_
    dsimp only [f]
    split_ifs <;> norm_num
  have hP_trace : P.trace = (X.rank : ℝ) := by
    have htr := hX.isHermitian.re_trace_cfc f
    rw [RCLike.re_to_real] at htr
    rw [htr, hX.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Finset.card_filter,
      Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [f, (hX.eigenvalues_nonneg i).lt_iff_ne', ne_eq]
    split_ifs <;> norm_num
  have hker_XP : ∀ v : Fin n → ℝ, X *ᵥ v = 0 ↔ P *ᵥ v = 0 := fun v => by
    rw [← hX.dotProduct_mulVec_zero_iff, ← hP_psd.dotProduct_mulVec_zero_iff]
    have hXq := hX.isHermitian.re_star_dotProduct_cfc_mulVec id v
    rw [cfc_id ℝ X hX.isHermitian.isSelfAdjoint] at hXq
    simp only [RCLike.re_to_real, id_eq] at hXq
    have hPq := hX.isHermitian.re_star_dotProduct_cfc_mulVec f v
    rw [RCLike.re_to_real] at hPq
    have hf_nn : ∀ i : Fin n, 0 ≤ f (hX.isHermitian.eigenvalues i) := fun _ => by
      dsimp only [f]
      split_ifs <;> norm_num
    rw [hXq, hPq,
      sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hX.eigenvalues_nonneg i) (sq_nonneg _),
      sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hf_nn i) (sq_nonneg _)]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    rcases (hX.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
    · simp [f, ← h0]
    · simp [f, hpos, hpos.ne']
  exact ⟨P, hP_psd, h1mP_psd, hP_sq, hP_trace, hker_XP⟩

private theorem isRankDecreasing_one_transpose {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : IsRankDecreasing A 1) : IsRankDecreasing (fun i => (A i)ᵀ) 1 := by
  obtain ⟨X, hX, hr⟩ := h
  obtain ⟨P, hP_psd, h1mP_psd, hP_sq, hP_trace, hker_YP⟩ :=
    exists_rangeProj_of_posSemidef (cpOp_posSemidef A hX)
  let Q := 1 - P
  have hPQ : P * Q = 0 := by
    dsimp only [Q]
    rw [mul_sub, mul_one, hP_sq, sub_self]
  have hsub : LinearMap.range (cpOp (fun i => (A i)ᵀ) Q).mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
    simp only [cpOp, transpose_transpose, sum_mulVec, mulVec_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    exact (ker_cpOp_eq_iInter A hX _).mp
      ((hker_YP _).mpr (by rw [mulVec_mulVec, hPQ, zero_mulVec])) i
  have hle_ker : (cpOp (fun i => (A i)ᵀ) Q).rank ≤ n - X.rank := by
    have hnull := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at hnull
    have hfin := Submodule.finrank_mono hsub
    rw [Matrix.finrank_range_mulVecLin] at hfin
    omega
  have hQ_tr : Q.trace ≤ (Q.rank : ℝ) :=
    trace_le_rank_of_posSemidef_le_one h1mP_psd (by simpa only [Q, sub_sub_cancel] using hP_psd)
  have hQ_tr_eq : Q.trace = (n : ℝ) - ((cpOp A X).rank : ℝ) := by
    simp only [Q, trace_sub, trace_one, Fintype.card_fin, hP_trace]
  have hQ_ge : n ≤ Q.rank + (cpOp A X).rank := by
    cast_linarith only [hQ_tr, hQ_tr_eq]
  have hXle : X.rank ≤ n := by simpa only [Fintype.card_fin] using rank_le_card_height X
  exact ⟨Q, h1mP_psd, by omega⟩

/-- **Rank-decrease duality**: `A` is `1`-rank-decreasing iff `Aᵀ` is `1`-rank-decreasing. -/
theorem isRankDecreasing_one_iff_transpose {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsRankDecreasing A 1 ↔ IsRankDecreasing (fun i => (A i)ᵀ) 1 :=
  ⟨isRankDecreasing_one_transpose, fun h => by
    simpa only [transpose_transpose] using isRankDecreasing_one_transpose h⟩

private theorem not_isRankDecreasing_of_cpOp_one_of_dsDist_lt {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h1 : cpOp A 1 = 1) (hds : dsDist A < 1 / (n : ℝ)) :
    ¬ IsRankDecreasing A 1 := by
  rintro ⟨X, hX, hrank⟩
  by_cases hr0 : X.rank = 0
  · omega
  obtain ⟨P, hP_psd, h1mP_psd, hP_sq, hP_trace, hker_XP⟩ := exists_rangeProj_of_posSemidef hX
  have hTP_rank_eq : (cpOp A P).rank = (cpOp A X).rank := by
    have hker_eq : LinearMap.ker (cpOp A X).mulVecLin = LinearMap.ker (cpOp A P).mulVecLin := by
      ext w
      change cpOp A X *ᵥ w = 0 ↔ cpOp A P *ᵥ w = 0
      rw [ker_cpOp_eq_iInter A hX, ker_cpOp_eq_iInter A hP_psd]
      exact forall_congr' fun _ => hker_XP _
    have h1n := LinearMap.finrank_range_add_finrank_ker (cpOp A X).mulVecLin
    have h2n := LinearMap.finrank_range_add_finrank_ker (cpOp A P).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hker_eq] at h1n
    rw [Matrix.finrank_range_mulVecLin] at h2n
    omega
  have h1mTP_psd : (1 - cpOp A P).PosSemidef := by
    have heq : 1 - cpOp A P = cpOp A (1 - P) := by
      nth_rw 1 [← h1]
      simp only [cpOp, mul_sub, sub_mul, sum_sub_distrib]
    rw [heq]
    exact cpOp_posSemidef A h1mP_psd
  have hTP_tr_le_rank : (cpOp A P).trace ≤ ((cpOp A P).rank : ℝ) :=
    trace_le_rank_of_posSemidef_le_one (cpOp_posSemidef A hP_psd) h1mTP_psd
  let Δ := cpDual A 1 - 1
  have hΔ_sym : Δᵀ = Δ := by
    rw [transpose_sub, transpose_one,
      (cpDual_posSemidef A PosDef.one.posSemidef).isHermitian.isSymm.eq]
  have htr_id : (cpOp A P).trace = (X.rank : ℝ) + (P * Δ).trace := by
    rw [show (cpOp A P).trace = (cpOp A P * 1).trace by rw [mul_one], trace_cpOp_mul,
      show cpDual A 1 = 1 + Δ by dsimp only [Δ]; abel, mul_add, mul_one, trace_add, hP_trace]
  have hfrob : (P * Δ).trace ^ 2 ≤ (X.rank : ℝ) * (Δ ^ 2).trace := by
    simpa only [RCLike.re_to_real, conjTranspose_eq_transpose_of_trivial,
      hP_psd.isHermitian.isSymm.eq, hΔ_sym, sq, hP_sq, hP_trace] using
      sq_re_trace_mul_conjTranspose_le P Δ
  have hΔ2_le : (Δ ^ 2).trace ≤ dsDist A := by
    simp only [dsDist, Δ, h1, sub_self, zero_pow (by decide : 2 ≠ 0), trace_zero, zero_add, le_rfl]
  have hr_le_n : (X.rank : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using rank_le_card_height X : X.rank ≤ n)
  have hsq_lt : (P * Δ).trace ^ 2 < 1 := by
    have hr_pos : (0 : ℝ) < X.rank := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    calc (P * Δ).trace ^ 2 ≤ (X.rank : ℝ) * (Δ ^ 2).trace := hfrob
      _ ≤ (X.rank : ℝ) * dsDist A := by gcongr
      _ < (X.rank : ℝ) * (1 / (n : ℝ)) := by gcongr
      _ ≤ (n : ℝ) * (1 / (n : ℝ)) := by gcongr
      _ = 1 := by field_simp [(Nat.cast_pos.mpr hn).ne']
  have hgt : -1 < (P * Δ).trace := by nlinarith only [hsq_lt]
  rw [hTP_rank_eq] at hTP_tr_le_rank
  cast_linarith only [htr_id, hTP_tr_le_rank, hgt, hrank]

/-- **Gurvits' doubly-stochastic rank non-decrease theorem** ([Gurvits2004];
[GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.12, pp. 22–23]): any left- or
right-normalized operator with `dsDist A < 1 / n` (in particular `dsDist A ≤ 1 / (n + 1)`) is rank
non-decreasing. -/
theorem not_isRankDecreasing_of_dsDist_lt {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hnorm : cpOp A 1 = 1 ∨ cpDual A 1 = 1)
    (hds : dsDist A < 1 / (n : ℝ)) : ¬ IsRankDecreasing A 1 := by
  rcases hnorm with hL | hR
  · exact not_isRankDecreasing_of_cpOp_one_of_dsDist_lt hn hL hds
  · rw [isRankDecreasing_one_iff_transpose]
    refine not_isRankDecreasing_of_cpOp_one_of_dsDist_lt hn ?_ ?_
    · rwa [← cpDual_eq_cpOp_transpose]
    · rwa [dsDist_transpose]

/-- Standard `1 / (n + 1)` threshold form of Gurvits' doubly-stochastic rank non-decrease theorem
([GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.12, pp. 22–23]). -/
theorem not_isRankDecreasing_of_dsDist_le_inv_succ {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hnorm : cpOp A 1 = 1 ∨ cpDual A 1 = 1)
    (hds : dsDist A ≤ 1 / ((n : ℝ) + 1)) : ¬ IsRankDecreasing A 1 := by
  refine not_isRankDecreasing_of_dsDist_lt hn hnorm (hds.trans_lt ?_)
  exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hn) (by linarith)

/-! ### Robust AM-GM & Quantitative Capacity Progress -/

/-- **Robust AM-GM** ([GargGurvitsOliveiraWigderson2020, Sec. 5, Lemma 5.1, pp. 45–46]):
for positive reals `x : Fin n → ℝ` with `∑ i, x i = n` and `η := ∑ i, (x i - 1) ^ 2`,
`∏ i, x i ≤ Real.exp (-min η 1 / 6)`. This global clipped exponential bound matches GGOW Lemma 5.1
(the precursor [LinialSamorodnitskyWigderson1998], Combinatorica 20(4) Lemma 3.10, p. 557, states
the local expansion `1 - Δ/2 + O(Δ^(3/2))`). -/
theorem prod_le_exp_neg_min_div_six {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hsum : ∑ i : Fin n, x i = (n : ℝ)) :
    ∏ i : Fin n, x i ≤ Real.exp (-min (∑ i : Fin n, (x i - 1) ^ 2) 1 / 6) := by
  have hsum_sub : ∀ y : Fin n → ℝ, ∑ i : Fin n, y i = (n : ℝ) → ∑ i : Fin n, (y i - 1) = 0 :=
    fun y hys => by simp [sum_sub_distrib, hys]
  have hcase1 : ∀ y : Fin n → ℝ, (∀ i, 0 < y i) → ∑ i : Fin n, y i = (n : ℝ) →
      ∑ i : Fin n, (y i - 1) ^ 2 ≤ 1 →
      ∏ i : Fin n, y i ≤ Real.exp (-(∑ i : Fin n, (y i - 1) ^ 2) / 6) := by
    intro y hy hysum hy1
    have hcube : ∑ i : Fin n, (y i - 1) ^ 3 ≤ ∑ i : Fin n, (y i - 1) ^ 2 :=
      sum_le_sum fun i _ => by
        have hle1 : (y i - 1) ^ 2 ≤ 1 :=
          (single_le_sum (fun j _ => sq_nonneg (y j - 1)) (mem_univ i)).trans hy1
        have hyl : y i - 1 ≤ 1 := by nlinarith only [hle1]
        nlinarith only [hyl, sq_nonneg (y i - 1)]
    calc ∏ i : Fin n, y i
        = ∏ i : Fin n, (1 + (y i - 1)) := prod_congr rfl fun _ _ => by ring
      _ ≤ ∏ i : Fin n, Real.exp ((y i - 1) - (y i - 1) ^ 2 / 2 + (y i - 1) ^ 3 / 3) :=
          prod_le_prod₀ (fun i _ => by linarith [hy i]) fun i _ =>
            Real.one_add_le_exp_sub_sq_div_two_add_cube_div_three _
      _ = Real.exp (∑ i : Fin n, ((y i - 1) - (y i - 1) ^ 2 / 2 + (y i - 1) ^ 3 / 3)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(∑ i : Fin n, (y i - 1) ^ 2) / 6) := by
          apply Real.exp_le_exp.mpr
          simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, hsum_sub y hysum]
          linarith only [hcube]
  let η := ∑ i : Fin n, (x i - 1) ^ 2
  by_cases hη : η ≤ 1
  · rw [min_eq_left hη]
    exact hcase1 x hx hsum hη
  · push Not at hη
    rw [min_eq_right hη.le]
    let lam := (Real.sqrt η)⁻¹
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt1 : lam < 1 := inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by linarith))
    let y : Fin n → ℝ := fun i => 1 + lam * (x i - 1)
    have hpos_s : ∀ s ∈ Set.Icc lam 1, ∀ i : Fin n, 0 < 1 + s * (x i - 1) := fun s hs i => by
      nlinarith only [hlam_pos.trans_le hs.1, hs.2, hx i]
    have hy_pos : ∀ i, 0 < y i := hpos_s lam ⟨le_rfl, hlam_lt1.le⟩
    have hy_sum : ∑ i : Fin n, y i = (n : ℝ) := by
      simp only [y, sum_add_distrib, ← Finset.mul_sum, hsum_sub x hsum, mul_zero, add_zero,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hy_var : ∑ i : Fin n, (y i - 1) ^ 2 = 1 := by
      simp only [y, add_sub_cancel_left, mul_pow, ← Finset.mul_sum, lam, inv_pow,
        Real.sq_sqrt (by linarith : 0 ≤ η)]
      exact inv_mul_cancel₀ (by linarith)
    have hprod_xy : ∏ i : Fin n, x i ≤ ∏ i : Fin n, y i := by
      let h : ℝ → ℝ := fun s => ∑ i : Fin n, Real.log (1 + s * (x i - 1))
      have hderiv : ∀ s ∈ Set.Icc lam 1,
          HasDerivAt h (∑ i : Fin n, (x i - 1) / (1 + s * (x i - 1))) s := fun s hs =>
        HasDerivAt.fun_sum fun i _ =>
          (by simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (x i - 1)).const_add 1 :
            HasDerivAt (fun t : ℝ => 1 + t * (x i - 1)) (x i - 1) s).log (hpos_s s hs i).ne'
      have hlog : ∑ i : Fin n, Real.log (x i) ≤ ∑ i : Fin n, Real.log (y i) := by
        simpa only [h, y, one_mul, add_sub_cancel] using
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc lam 1)
            (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hderiv s (interior_subset hs)).hasDerivWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              have hs0 : 0 ≤ s := hlam_pos.le.trans hs.1.le
              refine (sum_le_sum fun i _ => ?_).trans_eq (hsum_sub x hsum)
              rw [div_le_iff₀ (hpos_s s (Set.Ioo_subset_Icc_self hs) i)]
              nlinarith only [hs0, sq_nonneg (x i - 1)])
            ⟨le_rfl, hlam_lt1.le⟩ ⟨hlam_lt1.le, le_rfl⟩ hlam_lt1.le
      rw [← Real.exp_le_exp, Real.exp_sum, Real.exp_sum] at hlog
      simpa only [fun i => Real.exp_log (hx i), fun i => Real.exp_log (hy_pos i)] using hlog
    exact hprod_xy.trans (by simpa only [hy_var] using hcase1 y hy_pos hy_sum hy_var.le)

private theorem det_le_exp_neg_min_div_six_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (htr : M.trace = (n : ℝ)) :
    M.det ≤ Real.exp (-min (((M - 1) ^ 2).trace) 1 / 6) := by
  have hev_sum : ∑ i : Fin n, hM.isHermitian.eigenvalues i = (n : ℝ) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, htr] using
      hM.isHermitian.trace_eq_sum_eigenvalues.symm
  have hvar : ∑ i : Fin n, (hM.isHermitian.eigenvalues i - 1) ^ 2 = ((M - 1) ^ 2).trace := by
    have hM2 : (M ^ 2).trace = ∑ i : Fin n, hM.isHermitian.eigenvalues i ^ 2 := by
      simpa only [sq, RCLike.re_to_real] using
        hM.isHermitian.re_trace_mul_self_eq_sum_eigenvalues_sq
    have hsub : ((M - 1) ^ 2).trace = (M ^ 2).trace - 2 * M.trace + (n : ℝ) := by
      have : (M - 1) ^ 2 = M ^ 2 - (2 : ℝ) • M + 1 := by
        rw [sq, sq, sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, two_smul]
        abel
      rw [this, trace_add, trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin]
    have hexp : ∑ i : Fin n, (hM.isHermitian.eigenvalues i - 1) ^ 2 =
        (∑ i : Fin n, hM.isHermitian.eigenvalues i ^ 2) -
          2 * (∑ i : Fin n, hM.isHermitian.eigenvalues i) + (n : ℝ) := by
      simp only [sub_sq, one_pow, mul_one, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hsub, hM2, hev_sum, htr]
  rw [show M.det = ∏ i : Fin n, hM.isHermitian.eigenvalues i by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.isHermitian.det_eq_prod_eigenvalues,
    ← hvar]
  exact prod_le_exp_neg_min_div_six hM.eigenvalues_pos hev_sum

private theorem exp_min_div_six_le_det_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (hM : M.PosDef) (htr : M.trace = (n : ℝ)) (hds : ((M - 1) ^ 2).trace = d) :
    Real.exp (min d 1 / 6) ≤ M.det⁻¹ := by
  have hdet := det_le_exp_neg_min_div_six_of_posDef hM htr
  rw [hds, neg_div, Real.exp_neg] at hdet
  simpa only [inv_inv] using inv_anti₀ hM.det_pos hdet

/-- **Quantitative capacity progress (right → left normalization)**
([GargGurvitsOliveiraWigderson2020, Sec. 5, Lemma 5.2, pp. 46–47]). -/
theorem exp_mul_capacity_le_leftNorm {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hR : cpDual A 1 = 1) (hLpos : (cpOp A 1).PosDef) :
    Real.exp (min (dsDist A) 1 / 6) * capacity A ≤ capacity (leftNorm A) := by
  have htr : (cpOp A 1).trace = (n : ℝ) := by
    rw [trace_cpOp_one_eq_trace_cpDual_one, hR, trace_one, Fintype.card_fin]
  have hds : ((cpOp A 1 - 1) ^ 2).trace = dsDist A := by
    simp only [dsDist, hR, sub_self, zero_pow (by decide : 2 ≠ 0), trace_zero, add_zero]
  rw [capacity_leftNorm hn hLpos]
  exact mul_le_mul_of_nonneg_right (exp_min_div_six_le_det_inv hLpos htr hds) (capacity_nonneg A)

/-- **Quantitative capacity progress (left → right normalization)**
([GargGurvitsOliveiraWigderson2020, Sec. 5, Lemma 5.2, pp. 46–47]). -/
theorem exp_mul_capacity_le_rightNorm {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hL : cpOp A 1 = 1) (hRpos : (cpDual A 1).PosDef) :
    Real.exp (min (dsDist A) 1 / 6) * capacity A ≤ capacity (rightNorm A) := by
  have htr : (cpDual A 1).trace = (n : ℝ) := by
    rw [← trace_cpOp_one_eq_trace_cpDual_one, hL, trace_one, Fintype.card_fin]
  have hds : ((cpDual A 1 - 1) ^ 2).trace = dsDist A := by
    simp only [dsDist, hL, sub_self, zero_pow (by decide : 2 ≠ 0), trace_zero, zero_add]
  rw [capacity_rightNorm hn hRpos]
  exact mul_le_mul_of_nonneg_right (exp_min_div_six_le_det_inv hRpos htr hds) (capacity_nonneg A)

private theorem isRankDecreasing_scale_iff {m n c : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {B C : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    IsRankDecreasing (fun i => B * A i * C) c ↔ IsRankDecreasing A c := by
  have hrank_conj : ∀ {M P : Matrix (Fin n) (Fin n) ℝ}, P.det ≠ 0 →
      (P * M * Pᵀ).rank = M.rank := fun {M P} hP => by
    rw [rank_mul_eq_left_of_isUnit_det _ _ (by rw [det_transpose]; exact hP.isUnit),
      rank_mul_eq_right_of_isUnit_det _ _ hP.isUnit]
  have hfwd : ∀ (F : Fin m → Matrix (Fin n) (Fin n) ℝ) {P Q : Matrix (Fin n) (Fin n) ℝ},
      P.det ≠ 0 → Q.det ≠ 0 →
      IsRankDecreasing (fun i => P * F i * Q) c → IsRankDecreasing F c := by
    rintro F P Q hP hQ ⟨X, hX, hr⟩
    refine ⟨Q * X * Qᵀ, ?_, ?_⟩
    · simpa only [conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same Q
    · rw [cpOp_scale, hrank_conj hP] at hr
      rwa [hrank_conj hQ]
  refine ⟨hfwd A hB hC, fun h => ?_⟩
  have hback : (fun i => B⁻¹ * (B * A i * C) * C⁻¹) = A := funext fun i => by
    calc B⁻¹ * (B * A i * C) * C⁻¹ = (B⁻¹ * B) * A i * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A i := by rw [nonsing_inv_mul _ hB.isUnit, mul_nonsing_inv _ hC.isUnit, one_mul, mul_one]
  have hBi : B⁻¹.det ≠ 0 := by
    rw [det_inv_real]
    exact inv_ne_zero hB
  have hCi : C⁻¹.det ≠ 0 := by
    rw [det_inv_real]
    exact inv_ne_zero hC
  exact hfwd (fun i => B * A i * C) hBi hCi (hback.symm ▸ h)

private theorem not_isRankDecreasing_leftNorm {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hnd : ¬ IsRankDecreasing A 1) :
    ¬ IsRankDecreasing (leftNorm A) 1 ∧ cpOp (leftNorm A) 1 = 1 := by
  have hLpos : (cpOp A 1).PosDef := cpOp_posDef_of_not_isRankDecreasing hnd PosDef.one
  have hSi : ((CFC.sqrt (cpOp A 1))⁻¹).det ≠ 0 := by
    rw [det_inv_real]
    exact inv_ne_zero hLpos.isStrictlyPositive.sqrt.posDef.det_pos.ne'
  refine ⟨?_, cpOp_leftNorm_one hLpos⟩
  rw [show leftNorm A = fun i => (CFC.sqrt (cpOp A 1))⁻¹ * A i * 1 from
      funext fun i => (mul_one _).symm, isRankDecreasing_scale_iff A hSi (by simp)]
  exact hnd

private theorem cpDual_posDef_of_not_isRankDecreasing {m n : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hnd : ¬ IsRankDecreasing A 1) :
    (cpDual A 1).PosDef := by
  rw [cpDual_eq_cpOp_transpose]
  exact cpOp_posDef_of_not_isRankDecreasing
    (fun h => hnd ((isRankDecreasing_one_iff_transpose A).mpr h)) PosDef.one

private theorem not_isRankDecreasing_rightNorm {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hnd : ¬ IsRankDecreasing A 1) :
    ¬ IsRankDecreasing (rightNorm A) 1 ∧ cpDual (rightNorm A) 1 = 1 := by
  have hRpos := cpDual_posDef_of_not_isRankDecreasing hnd
  have hSi : ((CFC.sqrt (cpDual A 1))⁻¹).det ≠ 0 := by
    rw [det_inv_real]
    exact inv_ne_zero hRpos.isStrictlyPositive.sqrt.posDef.det_pos.ne'
  refine ⟨?_, cpDual_rightNorm_one hRpos⟩
  rw [show rightNorm A = fun i => 1 * A i * (CFC.sqrt (cpDual A 1))⁻¹ from
      funext fun i => by simp only [rightNorm, one_mul], isRankDecreasing_scale_iff A (by simp) hSi]
  exact hnd

/-- **Exact Algorithm `G` convergence (capacity-growth step)**: if `A` is rank non-decreasing,
`γ ≤ 1`, and `Real.exp (-(t : ℝ) * γ / 6) < capacity (rightNorm A)` (which automatically implies
`0 < γ`), then some exact scaling iterate `j ≤ t` satisfies `dsDist (exactIter A j) < γ`.
[GargGurvitsOliveiraWigderson2020, Sec. 2.2, Theorem 2.14, p. 24; Sec. 5, Theorem 5.3, pp. 47–48]
are sources for this capacity-growth argument: Theorem 2.14 uses a lower bound in the integer-input
rank decision analysis, Theorem 5.3 concludes a multiplicative approximation to capacity, and this
theorem proves the common analytic step that an exact iterate enters the target distance under the
stated initial-capacity inequality (unconditional capacity lower bounds are tracked in #11594;
[Gurvits2004, Sec. 4, Theorem 4.6, pp. 12–15] is the related qualitative convergence result). -/
theorem exists_exactIter_dsDist_lt {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (hnd : ¬ IsRankDecreasing A 1)
    {γ : ℝ} (hγ1 : γ ≤ 1) {t : ℕ}
    (ht : Real.exp (-(t : ℝ) * γ / 6) < capacity (rightNorm A)) :
    ∃ j ≤ t, dsDist (exactIter A j) < γ := by
  have hinv : ∀ j : ℕ, ¬ IsRankDecreasing (exactIter A j) 1 ∧
      (if j % 2 = 0 then cpDual (exactIter A j) 1 = 1 else cpOp (exactIter A j) 1 = 1) := by
    intro j
    induction j with
    | zero =>
      simpa only [exactIter, Nat.zero_mod, ↓reduceIte] using not_isRankDecreasing_rightNorm hnd
    | succ j ih =>
      by_cases hmod : j % 2 = 0
      · simpa only [exactIter, hmod, show (j + 1) % 2 ≠ 0 by omega, ↓reduceIte] using
          not_isRankDecreasing_leftNorm ih.1
      · simpa only [exactIter, hmod, show (j + 1) % 2 = 0 by omega, ↓reduceIte] using
          not_isRankDecreasing_rightNorm ih.1
  by_contra hall
  push Not at hall
  have hgrow : ∀ j ≤ t, Real.exp ((j : ℝ) * γ / 6) * capacity (rightNorm A) ≤
      capacity (exactIter A j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [exactIter, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero, one_mul, le_rfl]
    | succ j ih =>
      intro hjt
      have hexp_le : Real.exp (γ / 6) ≤ Real.exp (min (dsDist (exactIter A j)) 1 / 6) :=
        Real.exp_le_exp.mpr (by linarith [le_min (hall j (by omega)) hγ1])
      rcases hinv j with ⟨hndj, hnormj⟩
      have hstep : Real.exp (γ / 6) * capacity (exactIter A j) ≤
          capacity (exactIter A (j + 1)) := by
        by_cases hmod : j % 2 = 0
        · simp only [exactIter, hmod, ↓reduceIte] at hnormj ⊢
          exact (mul_le_mul_of_nonneg_right hexp_le (capacity_nonneg _)).trans
            (exp_mul_capacity_le_leftNorm hn hnormj
              (cpOp_posDef_of_not_isRankDecreasing hndj PosDef.one))
        · simp only [exactIter, hmod, ↓reduceIte] at hnormj ⊢
          exact (mul_le_mul_of_nonneg_right hexp_le (capacity_nonneg _)).trans
            (exp_mul_capacity_le_rightNorm hn hnormj (cpDual_posDef_of_not_isRankDecreasing hndj))
      calc Real.exp (((j + 1 : ℕ) : ℝ) * γ / 6) * capacity (rightNorm A)
          = Real.exp (γ / 6) * (Real.exp ((j : ℝ) * γ / 6) * capacity (rightNorm A)) := by
            rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, ← Real.exp_add]
            congr 2
            ring
        _ ≤ Real.exp (γ / 6) * capacity (exactIter A j) := by
            gcongr
            exact ih (by omega)
        _ ≤ capacity (exactIter A (j + 1)) := hstep
  have hcap_le1 : capacity (exactIter A t) ≤ 1 := by
    have hnormt := (hinv t).2
    split_ifs at hnormt
    · exact capacity_le_one_of_cpDual_one hn hnormt
    · exact capacity_le_one_of_cpOp_one hnormt
  have h1_lt : 1 < Real.exp ((t : ℝ) * γ / 6) * capacity (rightNorm A) := by
    calc (1 : ℝ) = Real.exp ((t : ℝ) * γ / 6) * Real.exp (-(t : ℝ) * γ / 6) := by
          rw [← Real.exp_add]
          simp [neg_div]
      _ < Real.exp ((t : ℝ) * γ / 6) * capacity (rightNorm A) := by gcongr
  linarith only [(hgrow t le_rfl).trans hcap_le1, h1_lt]

end Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling
