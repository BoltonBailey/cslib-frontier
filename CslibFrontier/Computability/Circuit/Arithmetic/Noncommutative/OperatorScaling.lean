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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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
  unfold dsDist
  have h1 : cpOp (fun i => (A i)ᵀ) 1 = cpDual A 1 := (cpDual_eq_cpOp_transpose A 1).symm
  have h2 : cpDual (fun i => (A i)ᵀ) 1 = cpOp A 1 := by
    rw [cpDual_eq_cpOp_transpose]
    exact congrArg (fun F => cpOp F 1) (funext fun i => transpose_transpose (A i))
  rw [h1, h2]
  exact add_comm _ _

theorem cpOp_scale {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (B C X : Matrix (Fin n) (Fin n) R) :
    cpOp (fun i => B * A i * C) X = B * cpOp A (C * X * Cᵀ) * Bᵀ := by
  simp only [cpOp, Finset.mul_sum, Finset.sum_mul, transpose_mul, Matrix.mul_assoc]

theorem cpOp_smul {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (a : R) (X : Matrix (Fin n) (Fin n) R) :
    cpOp A (a • X) = a • cpOp A X := by
  simp only [cpOp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]

theorem trace_cpOp_mul {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    (cpOp A X * Y).trace = (X * cpDual A Y).trace := by
  simp only [cpOp, cpDual, Finset.sum_mul, Finset.mul_sum, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  calc (A i * X * (A i)ᵀ * Y).trace
      = (A i * (X * (A i)ᵀ * Y)).trace := by simp only [Matrix.mul_assoc]
    _ = ((X * (A i)ᵀ * Y) * A i).trace := trace_mul_comm _ _
    _ = (X * ((A i)ᵀ * Y * A i)).trace := by simp only [Matrix.mul_assoc]

theorem trace_cpOp_one_eq_trace_cpDual_one {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) :
    (cpOp A 1).trace = (cpDual A 1).trace := by
  simpa only [mul_one, one_mul] using trace_cpOp_mul A 1 1

theorem cpOp_posSemidef {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    (cpOp A X).PosSemidef := by
  classical
  have hterm : ∀ i : Fin m, (A i * X * (A i)ᵀ).PosSemidef := fun i => by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same (A i)
  unfold cpOp
  exact Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℝ => M.PosSemidef)
    (fun _ _ h₁ h₂ => h₁.add h₂) PosSemidef.zero (fun i _ => hterm i)

theorem cpDual_posSemidef {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    (cpDual A X).PosSemidef := by
  rw [cpDual_eq_cpOp_transpose]; exact cpOp_posSemidef _ hX

private theorem trace_mul_transpose_eq_sum_sq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : (M * Mᵀ).trace = ∑ i : p, ∑ j : q, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private theorem trace_mul_transpose_nonneg {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) : 0 ≤ (M * Mᵀ).trace := by
  rw [trace_mul_transpose_eq_sum_sq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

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
  have hS : (CFC.sqrt (cpOp A 1)).PosDef := h.isStrictlyPositive.sqrt.posDef
  have hS_unit : IsUnit (CFC.sqrt (cpOp A 1)).det := hS.det_pos.ne'.isUnit
  have hS_t : ((CFC.sqrt (cpOp A 1))⁻¹)ᵀ = (CFC.sqrt (cpOp A 1))⁻¹ := by
    rw [transpose_nonsing_inv, transpose_sqrt_eq]
  have hsc : cpOp (leftNorm A) 1 =
      (CFC.sqrt (cpOp A 1))⁻¹ * cpOp A 1 * ((CFC.sqrt (cpOp A 1))⁻¹)ᵀ := by
    rw [show leftNorm A = fun i => (CFC.sqrt (cpOp A 1))⁻¹ * A i * 1 from
      funext fun i => (mul_one _).symm, cpOp_scale]
    simp only [mul_one, transpose_one]
  rw [hsc, hS_t]
  let S := CFC.sqrt (cpOp A 1)
  calc S⁻¹ * cpOp A 1 * S⁻¹
      = S⁻¹ * (S * S) * S⁻¹ := by rw [CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hS_unit, mul_nonsing_inv _ hS_unit, one_mul]

theorem cpDual_rightNorm_one {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : (cpDual A 1).PosDef) : cpDual (rightNorm A) 1 = 1 := by
  have hS_t : ((CFC.sqrt (cpDual A 1))⁻¹)ᵀ = (CFC.sqrt (cpDual A 1))⁻¹ := by
    rw [transpose_nonsing_inv, transpose_sqrt_eq]
  have hrew : (fun i => (rightNorm A i)ᵀ) = leftNorm (fun i => (A i)ᵀ) := by
    funext i
    simp only [rightNorm, leftNorm, transpose_mul, hS_t, ← cpDual_eq_cpOp_transpose]
  rw [cpDual_eq_cpOp_transpose, hrew]
  exact cpOp_leftNorm_one (by rwa [← cpDual_eq_cpOp_transpose])

private theorem posDef_of_posSemidef_of_rank_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hr : M.rank = n) : M.PosDef := by
  refine hM.posDef_iff_isUnit.mpr ?_
  rw [isUnit_iff_isUnit_det]
  have hsurj : Function.Surjective M.mulVecLin := by
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by simpa only [← Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] using hr)
    exact LinearMap.range_eq_top.mp htop
  have hinj : Function.Injective M.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hinj (by simpa only [mulVecLin_apply, map_zero] using hv))
  exact hdet_ne.isUnit

theorem cpOp_posDef_of_not_isRankDecreasing {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hnd : ¬ IsRankDecreasing A 1) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    (cpOp A X).PosDef := by
  have hXrank : X.rank = n := by
    have hle : X.rank ≤ n := by
      simpa only [Fintype.card_fin] using rank_le_card_height X
    have hge : n ≤ X.rank := by
      have hu : IsUnit X := hX.isUnit
      have hbij : Function.Bijective X.mulVecLin := by
        refine ⟨fun u v huv => ?_, fun y => ⟨X⁻¹ *ᵥ y, ?_⟩⟩
        · have := congrArg (X⁻¹ *ᵥ ·) huv
          simpa only [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ hX.det_pos.ne'.isUnit,
            one_mulVec] using this
        · simp only [mulVecLin_apply, mulVec_mulVec, mul_nonsing_inv _ hX.det_pos.ne'.isUnit,
            one_mulVec]
      have htop : LinearMap.range X.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hbij.2
      have := congrArg (fun S : Submodule ℝ (Fin n → ℝ) => Module.finrank ℝ S) htop
      simpa only [Matrix.finrank_range_mulVecLin, finrank_top,
        Module.finrank_fin_fun] using this.ge
    omega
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
  have hw_nn : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ 1 / k := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ (univ : Finset ι), (1 / k) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]; dsimp only [k]; field_simp [hk_pos.ne']
  have hev_nn : ∀ i ∈ (univ : Finset ι), 0 ≤ hM.isHermitian.eigenvalues i :=
    fun i _ => hM.eigenvalues_nonneg i
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ (fun _ => 1 / k)
    hM.isHermitian.eigenvalues hw_nn hw_sum hev_nn
  have hpow := pow_le_pow_left₀ (prod_nonneg fun i hi => Real.rpow_nonneg (hev_nn i hi) _)
    hamgm (Fintype.card ι)
  have hlhs : (∏ i : ι, hM.isHermitian.eigenvalues i ^ (1 / k)) ^ Fintype.card ι = M.det := by
    rw [← Finset.prod_pow, hM.isHermitian.det_eq_prod_eigenvalues]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hM.eigenvalues_nonneg i)]
    have : (1 / k) * (Fintype.card ι : ℝ) = 1 := by dsimp only [k]; field_simp [hk_pos.ne']
    rw [this, Real.rpow_one, RCLike.ofReal_real_eq_id]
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
  have hS := h.isStrictlyPositive.sqrt.posDef
  have hSi : ((CFC.sqrt (cpOp A 1))⁻¹).det ≠ 0 := by
    rw [det_inv_real]; exact inv_ne_zero hS.det_pos.ne'
  have heq : leftNorm A = fun i => (CFC.sqrt (cpOp A 1))⁻¹ * A i * 1 := by
    funext i; simp only [leftNorm, mul_one]
  rw [heq, capacity_scale hn A hSi (by simp only [det_one, ne_eq, one_ne_zero, not_false_eq_true]),
    det_inv_sqrt_sq h, det_one, one_pow, mul_one]

theorem capacity_rightNorm {m n : ℕ} (hn : 1 ≤ n)
    {A : Fin m → Matrix (Fin n) (Fin n) ℝ} (h : (cpDual A 1).PosDef) :
    capacity (rightNorm A) = (cpDual A 1).det⁻¹ * capacity A := by
  have hS := h.isStrictlyPositive.sqrt.posDef
  have hSi : ((CFC.sqrt (cpDual A 1))⁻¹).det ≠ 0 := by
    rw [det_inv_real]; exact inv_ne_zero hS.det_pos.ne'
  have heq : rightNorm A = fun i => 1 * A i * (CFC.sqrt (cpDual A 1))⁻¹ := by
    funext i; simp only [rightNorm, one_mul]
  rw [heq, capacity_scale hn A (by simp only [det_one, ne_eq, one_ne_zero, not_false_eq_true]) hSi,
    det_inv_sqrt_sq h, det_one, one_pow, one_mul]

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
  simp only [Fintype.card_fin, htr] at hamgm
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [div_self hn_ne, one_pow] at hamgm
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

/-- Shared kernel-lift helper: if `det (∑ i, DR i ⊗ₖ AR i) ≠ 0` for `d ≥ 1` and `X.PosDef`, then
`(cpOp AR X).PosDef`. -/
private theorem posDef_cpOp_of_kron_det_ne {m n d : ℕ} (hd : 1 ≤ d)
    {AR : Fin m → Matrix (Fin n) (Fin n) ℝ} {DR : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hdet : (∑ i : Fin m, DR i ⊗ₖ AR i).det ≠ 0)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    (cpOp AR X).PosDef := by
  refine (cpOp_posSemidef AR hX.posSemidef).posDef_iff_isUnit.mpr ?_
  rw [isUnit_iff_isUnit_det]
  by_contra hnu
  have hdet0 : (cpOp AR X).det = 0 := by_contra fun h => hnu (Ne.isUnit h)
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hdet0
  have hquad : ∑ i : Fin m, ((AR i)ᵀ *ᵥ v) ⬝ᵥ (X *ᵥ ((AR i)ᵀ *ᵥ v)) = 0 := by
    have h0 : v ⬝ᵥ (cpOp AR X *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    rw [← h0]
    simp only [cpOp, sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
  have hAtv : ∀ i : Fin m, (AR i)ᵀ *ᵥ v = 0 := fun i => by
    have hterm0 : ((AR i)ᵀ *ᵥ v) ⬝ᵥ (X *ᵥ ((AR i)ᵀ *ᵥ v)) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ =>
        by simpa only [star_trivial] using
          hX.posSemidef.dotProduct_mulVec_nonneg ((AR j)ᵀ *ᵥ v)).mp hquad i (mem_univ i)
    by_contra hne
    have hpos := (posDef_iff_dotProduct_mulVec.mp hX).2 hne
    simp only [star_trivial] at hpos
    linarith only [hterm0, hpos]
  let k0 : Fin d := ⟨0, hd⟩
  let w : Fin d × Fin n → ℝ := fun p => if p.1 = k0 then v p.2 else 0
  have hw0 : w ≠ 0 := by
    intro hw
    apply hv0
    ext j
    have := congrFun hw (k0, j)
    simpa only [w, ↓reduceIte, Pi.zero_apply] using this
  have hker : (∑ i : Fin m, DR i ⊗ₖ AR i)ᵀ *ᵥ w = 0 := by
    ext ⟨r₁, r₂⟩
    rw [transpose_sum, sum_mulVec, Finset.sum_apply, Pi.zero_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [← kroneckerMap_transpose, mulVec, dotProduct]
    calc ∑ x : Fin d × Fin n, ((DR i)ᵀ ⊗ₖ (AR i)ᵀ) (r₁, r₂) x * w x
        = ∑ x₁ : Fin d, ∑ x₂ : Fin n, (DR i)ᵀ r₁ x₁ * (AR i)ᵀ r₂ x₂ *
            (if x₁ = k0 then v x₂ else 0) := by
              rw [Fintype.sum_prod_type]
              refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => rfl
      _ = ∑ x₂ : Fin n, (DR i)ᵀ r₁ k0 * (AR i)ᵀ r₂ x₂ * v x₂ := by
          rw [Fintype.sum_eq_single k0]
          · simp only [↓reduceIte]
          · intro x₁ hx₁
            exact sum_eq_zero fun _ _ => by simp only [hx₁, ↓reduceIte, mul_zero]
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
  let Mℤ : Matrix (Fin d × Fin n) (Fin d × Fin n) ℤ :=
    ∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i
  have hdet_ge_one : (1 : ℝ) ≤ |(∑ i : Fin m, DR i ⊗ₖ AR i).det| := by
    have hm : (∑ i : Fin m, DR i ⊗ₖ AR i) = (Int.castRingHom ℝ).mapMatrix Mℤ := by
      ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      simp only [Mℤ, RingHom.mapMatrix_apply, map_apply, Matrix.sum_apply, kroneckerMap_apply,
        DR, AR, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [hm, ← RingHom.map_det, Int.coe_castRingHom]
    exact_mod_cast Int.one_le_abs hdet_ne
  have hdetR : (∑ i : Fin m, DR i ⊗ₖ AR i).det ≠ 0 :=
    fun h0 => by rw [h0, abs_zero] at hdet_ge_one; linarith only [hdet_ge_one]
  have hDR_tr : ∑ i : Fin m, (DR i * (DR i)ᵀ).trace ≤ (n : ℝ) ^ 2 * (d : ℝ) := by
    simpa only [trace_mul_transpose_eq_sum_sq, DR, map_apply, Nat.cast_sum, Nat.cast_pow,
      Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnorm
  refine le_capacity AR fun X hX hXdet => ?_
  have hTX_pos : (cpOp AR X).PosDef := posDef_cpOp_of_kron_det_ne hd hdetR hX
  -- Scale `C_i := T(X)^{-1/2} * A_i * X^{1/2}` so `∑ C_i C_iᵀ = 1`.
  let S_X := CFC.sqrt X
  let S_T := (CFC.sqrt (cpOp AR X))⁻¹
  let C : Fin m → Matrix (Fin n) (Fin n) ℝ := fun i => S_T * AR i * S_X
  have hC_sum : ∑ i : Fin m, C i * (C i)ᵀ = 1 := by
    have hST_t : S_Tᵀ = S_T := by dsimp only [S_T]; rw [transpose_nonsing_inv, transpose_sqrt_eq]
    have hST_unit : IsUnit (CFC.sqrt (cpOp AR X)).det :=
      hTX_pos.isStrictlyPositive.sqrt.posDef.det_pos.ne'.isUnit
    have hsc : ∑ i : Fin m, C i * (C i)ᵀ = S_T * cpOp AR X * S_T := by
      have h1 : cpOp C 1 = ∑ i : Fin m, C i * (C i)ᵀ := by simp only [cpOp, mul_one]
      rw [← h1]
      dsimp only [C]
      rw [cpOp_scale, mul_one, transpose_sqrt_eq, CFC.sqrt_mul_sqrt_self _ hX.posSemidef.nonneg,
        hST_t]
    rw [hsc, ← CFC.sqrt_mul_sqrt_self _ hTX_pos.posSemidef.nonneg]
    let ST0 := CFC.sqrt (cpOp AR X)
    calc ST0⁻¹ * (ST0 * ST0) * ST0⁻¹ = (ST0⁻¹ * ST0) * (ST0 * ST0⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ hST_unit, mul_nonsing_inv _ hST_unit, one_mul]
  let Y : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ := ∑ i : Fin m, DR i ⊗ₖ C i
  have hY_fac : Y = (1 ⊗ₖ S_T) * (∑ i : Fin m, DR i ⊗ₖ AR i) * (1 ⊗ₖ S_X) := by
    dsimp only [Y, C]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
  have hdet_YYt_ge : (cpOp AR X).det⁻¹ ^ d ≤ (Y * Yᵀ).det := by
    have hdetY : Y.det = (S_T.det ^ d) * (∑ i : Fin m, DR i ⊗ₖ AR i).det * (S_X.det ^ d) := by
      rw [hY_fac, det_mul, det_mul, det_kronecker, det_kronecker, det_one, one_pow, one_mul,
        one_mul, Fintype.card_fin]
    rw [det_mul, det_transpose, ← sq, hdetY, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm d 2, pow_mul, pow_mul, det_inv_sqrt_sq hTX_pos]
    have hSX_sq : S_X.det ^ 2 = 1 := by
      rw [show S_X.det = Real.sqrt X.det by simpa using hX.posSemidef.det_sqrt, hXdet,
        Real.sqrt_one, one_pow]
    have hDA_sq : (1 : ℝ) ≤ (∑ i : Fin m, DR i ⊗ₖ AR i).det ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ hdet_ge_one
    rw [hSX_sq, one_pow, mul_one]
    exact le_mul_of_one_le_right (pow_nonneg (inv_nonneg.mpr hTX_pos.det_pos.le) d) hDA_sq
  have htr_YYt_le : (Y * Yᵀ).trace ≤ (n : ℝ) ^ 3 * (d : ℝ) := by
    have hcs := trace_sum_kronecker_mul_transpose_le DR C
    have hCtr : ∑ i : Fin m, (C i * (C i)ᵀ).trace = (n : ℝ) := by
      rw [← trace_sum, hC_sum, trace_one, Fintype.card_fin]
    rw [hCtr] at hcs
    calc (Y * Yᵀ).trace ≤ (∑ i : Fin m, (DR i * (DR i)ᵀ).trace) * (n : ℝ) := hcs
      _ ≤ ((n : ℝ) ^ 2 * (d : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hDR_tr (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 3 * (d : ℝ) := by ring
  have hdet_YYt_le : (Y * Yᵀ).det ≤ ((n : ℝ) ^ (2 * n)) ^ d := by
    have hcard : 1 ≤ Fintype.card (Fin d × Fin n) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_pos hd hn
    have hpsd : (Y * Yᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Y
    have hamgm := det_le_trace_div_pow_of_posSemidef hcard hpsd
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at hamgm
    have hnd_pos : (0 : ℝ) < (d : ℝ) * (n : ℝ) := by positivity
    have hdiv : (Y * Yᵀ).trace / ((d : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hnd_pos]; linarith only [htr_YYt_le]
    have hpow := pow_le_pow_left₀ (div_nonneg (trace_mul_transpose_nonneg Y) hnd_pos.le) hdiv
      (d * n)
    calc (Y * Yᵀ).det ≤ ((n : ℝ) ^ 2) ^ (d * n) := hamgm.trans hpow
      _ = ((n : ℝ) ^ (2 * n)) ^ d := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hinv_le : (cpOp AR X).det⁻¹ ≤ (n : ℝ) ^ (2 * n) :=
    (pow_le_pow_iff_left₀ (inv_nonneg.mpr hTX_pos.det_pos.le) (by positivity)
      (by omega : d ≠ 0)).mp (hdet_YYt_ge.trans hdet_YYt_le)
  rw [inv_le_iff_one_le_mul₀' (by positivity : (0 : ℝ) < (n : ℝ) ^ (2 * n))]
  rw [inv_le_iff_one_le_mul₀' hTX_pos.det_pos] at hinv_le
  linarith only [hinv_le]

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
  have hcapA := inv_pow_le_capacity_of_blowup_witness hn hd A D hdet_ne hnorm
  have hdetR_t : (∑ i : Fin m, (DR i)ᵀ ⊗ₖ (AR i)ᵀ).det ≠ 0 := by
    let Mℤ : Matrix (Fin d × Fin n) (Fin d × Fin n) ℤ :=
      ∑ i : Fin m, (D i).map (Nat.cast : ℕ → ℤ) ⊗ₖ A i
    have hm_eq : (∑ i : Fin m, DR i ⊗ₖ AR i) = (Int.castRingHom ℝ).mapMatrix Mℤ := by
      ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
      simp only [Mℤ, RingHom.mapMatrix_apply, map_apply, Matrix.sum_apply, kroneckerMap_apply, DR,
        AR, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have ht_eq : (∑ i : Fin m, (DR i)ᵀ ⊗ₖ (AR i)ᵀ) = (∑ i : Fin m, DR i ⊗ₖ AR i)ᵀ := by
      rw [transpose_sum]
      exact sum_congr rfl fun i _ => kroneckerMap_transpose _ _ _
    rw [ht_eq, det_transpose, hm_eq, ← RingHom.map_det, Int.coe_castRingHom]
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
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv : (cpDual AR 1).trace / (n : ℝ) ≤ (M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      linarith only [htr_le]
    exact hamgm.trans (pow_le_pow_left₀ (div_nonneg (by
      rw [← trace_cpOp_one_eq_trace_cpDual_one]
      simp only [cpOp, mul_one, trace_sum]
      exact sum_nonneg fun _ _ => trace_mul_transpose_nonneg _) hn_pos.le) hdiv n)
  rw [capacity_rightNorm hn hTstar_pos]
  have hprod_le : (cpDual AR 1).det * (n : ℝ) ^ (2 * n) ≤ ((M * m * n : ℝ)) ^ (3 * n) := by
    have hbase : (M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) ^ 3 ≤ ((M : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3 := by
      have h1 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
        exact_mod_cast (show M ^ 2 ≤ M ^ 3 by
          rcases M with _ | k
          · simp
          · exact Nat.pow_le_pow_right (Nat.succ_pos k) (by decide))
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
        exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) m
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc (M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) ^ 3
          ≤ ((M : ℝ) ^ 3 * (m : ℝ) ^ 3) * (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = ((M : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3 := by ring
    calc (cpDual AR 1).det * (n : ℝ) ^ (2 * n)
        ≤ ((M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ)) ^ n * ((n : ℝ) ^ 2) ^ n := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right hdet_le (by positivity)
      _ = ((M : ℝ) ^ 2 * (m : ℝ) * (n : ℝ) ^ 3) ^ n := by
          rw [← mul_pow]
          congr 1
          ring
      _ ≤ (((M : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase n
      _ = ((M * m * n : ℝ)) ^ (3 * n) := by rw [← pow_mul]
  have h1 : ((M * m * n : ℝ) ^ (3 * n))⁻¹ ≤ (cpDual AR 1).det⁻¹ * ((n : ℝ) ^ (2 * n))⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hTstar_pos.det_pos (by positivity)) hprod_le
  exact h1.trans (mul_le_mul_of_nonneg_left hcapA (inv_nonneg.mpr hTstar_pos.det_pos.le))

/-! ### Rank-Decrease Duality & Gurvits' Criterion (Theorem 2.12) -/

/-- Orthogonal-projection matrix `∑ j, (e j) (e j)ᵀ` from an orthonormal family `e`. -/
private def orthoProjMat {n k : ℕ} (e : Fin k → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin k, vecMulVec (e j) (e j)

private theorem orthoProjMat_posSemidef {n k : ℕ} (e : Fin k → Fin n → ℝ) :
    (orthoProjMat e).PosSemidef := by
  classical
  unfold orthoProjMat
  refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℝ => M.PosSemidef)
    (fun _ _ h₁ h₂ => h₁.add h₂) PosSemidef.zero fun j _ => ?_
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext r c; simp only [conjTranspose_apply, vecMulVec_apply, star_trivial, mul_comm],
    fun v => ?_⟩
  simp only [star_trivial, mulVec, dotProduct, vecMulVec_apply]
  have hsq : ∑ r : Fin n, v r * ∑ c : Fin n, e j r * e j c * v c =
      (∑ r : Fin n, e j r * v r) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun c _ => by ring
  rw [hsq]
  exact sq_nonneg _

private theorem orthoProjMat_mulVec {n k : ℕ} (e : Fin k → Fin n → ℝ) (v : Fin n → ℝ) :
    orthoProjMat e *ᵥ v = ∑ j : Fin k, (e j ⬝ᵥ v) • e j := by
  ext r
  rw [orthoProjMat, sum_mulVec, Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  refine sum_congr rfl fun c _ => by simp only [vecMulVec_apply]; ring

private theorem linearIndependent_of_dotProduct_ite {n k : ℕ} {e : Fin k → Fin n → ℝ}
    (hortho : ∀ i j : Fin k, e i ⬝ᵥ e j = if i = j then 1 else 0) :
    LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrArg (fun v => e j ⬝ᵥ v) hg
  simp only [dotProduct_zero, dotProduct_sum, dotProduct_smul, smul_eq_mul] at h0
  rw [Fintype.sum_eq_single j] at h0
  · rw [hortho j j] at h0
    simpa only [↓reduceIte, mul_one] using h0
  · intro l hl
    rw [hortho j l, ite_eq_right hl.symm, mul_zero]

private theorem orthoProjMat_rank {n k : ℕ} {e : Fin k → Fin n → ℝ}
    (hortho : ∀ i j : Fin k, e i ⬝ᵥ e j = if i = j then 1 else 0) :
    (orthoProjMat e).rank = k := by
  have hrange : LinearMap.range (orthoProjMat e).mulVecLin = Submodule.span ℝ (Set.range e) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [mulVecLin_apply, orthoProjMat_mulVec]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨e j, ?_⟩
      rw [mulVecLin_apply, orthoProjMat_mulVec, Fintype.sum_eq_single j]
      · rw [hortho j j]
        simp only [↓reduceIte, one_smul]
      · intro l hl
        rw [hortho l j, ite_eq_right hl, zero_smul]
  rw [← Matrix.finrank_range_mulVecLin, hrange,
    finrank_span_eq_card (linearIndependent_of_dotProduct_ite hortho), Fintype.card_fin]

private theorem orthoProjMat_trace {n k : ℕ} {e : Fin k → Fin n → ℝ}
    (hortho : ∀ i j : Fin k, e i ⬝ᵥ e j = if i = j then 1 else 0) :
    (orthoProjMat e).trace = (k : ℝ) := by
  simp only [orthoProjMat, trace_sum]
  calc ∑ j : Fin k, (vecMulVec (e j) (e j)).trace
      = ∑ _j : Fin k, (1 : ℝ) := sum_congr rfl fun j _ => by
        have := hortho j j
        simp only [↓reduceIte] at this
        simpa only [trace, Matrix.diag_apply, vecMulVec_apply, dotProduct] using this
    _ = (k : ℝ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem orthoProjMat_sq {n k : ℕ} {e : Fin k → Fin n → ℝ}
    (hortho : ∀ i j : Fin k, e i ⬝ᵥ e j = if i = j then 1 else 0) :
    orthoProjMat e * orthoProjMat e = orthoProjMat e := by
  ext r c
  have hmul : ∀ v : Fin n → ℝ, (orthoProjMat e * orthoProjMat e) *ᵥ v = orthoProjMat e *ᵥ v :=
    fun v => by
      rw [← mulVec_mulVec, orthoProjMat_mulVec, orthoProjMat_mulVec]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [Fintype.sum_eq_single j]
      · rw [hortho j j]
        simp only [↓reduceIte, mul_one]
      · intro l hl
        rw [hortho j l, ite_eq_right hl.symm, mul_zero]
  have := congrFun (hmul (Pi.single c 1)) r
  simpa only [mulVec_single_one, col_apply] using this

private theorem trace_le_rank_of_posSemidef_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (h1mM : (1 - M).PosSemidef) : M.trace ≤ (M.rank : ℝ) := by
  classical
  let evT := hM.isHermitian.eigenvalues
  let bT := hM.isHermitian.eigenvectorBasis
  have hev_le1 : ∀ k : Fin n, evT k ≤ 1 := fun k =>
    hM.isHermitian.le_smul_one_iff_eigenvalues_le.mp (by simpa [one_smul, Matrix.le_iff] using h1mM)
      k
  let ST : Finset (Fin n) := univ.filter fun k => 0 < evT k
  have htr_le_ST : M.trace ≤ (ST.card : ℝ) := by
    rw [hM.isHermitian.trace_eq_sum_eigenvalues]
    calc ∑ k : Fin n, evT k
        = ∑ k ∈ ST, evT k + ∑ k ∈ STᶜ, evT k := (sum_add_sum_compl ST _).symm
      _ ≤ ∑ _k ∈ ST, (1 : ℝ) + 0 := by
          refine add_le_add (sum_le_sum fun k _ => hev_le1 k) ?_
          refine le_of_eq (sum_eq_zero fun k hk => ?_)
          have hnot : ¬ 0 < evT k := by
            simpa only [ST, mem_compl, mem_filter, mem_univ, true_and] using hk
          exact le_antisymm (not_lt.mp hnot) (hM.eigenvalues_nonneg k)
      _ = (ST.card : ℝ) := by rw [add_zero, sum_const, nsmul_eq_mul, mul_one]
  have hST_le_rank : ST.card ≤ M.rank := by
    let fST : Fin ST.card → Fin n → ℝ := fun j => (bT (ST.equivFin.symm j).val).ofLp
    have hli : LinearIndependent ℝ fST := linearIndependent_of_dotProduct_ite fun i j => by
      have hinner := orthonormal_iff_ite.mp bT.orthonormal
        (ST.equivFin.symm i).val (ST.equivFin.symm j).val
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
      have hiff : (ST.equivFin.symm i).val = (ST.equivFin.symm j).val ↔ i = j :=
        ⟨fun h => ST.equivFin.symm.injective (Subtype.ext h), fun h => h ▸ rfl⟩
      simpa only [fST, hiff] using hinner
    have hsub : Submodule.span ℝ (Set.range fST) ≤ LinearMap.range M.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hpos : 0 < evT (ST.equivFin.symm j).val :=
        (mem_filter.mp (ST.equivFin.symm j).property).2
      refine ⟨(evT (ST.equivFin.symm j).val)⁻¹ • fST j, ?_⟩
      rw [mulVecLin_apply, mulVec_smul, hM.isHermitian.mulVec_eigenvectorBasis,
        smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    have hfin := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin, Matrix.finrank_range_mulVecLin] at hfin
    exact hfin
  exact htr_le_ST.trans (by exact_mod_cast hST_le_rank)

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
  refine forall_congr' fun i => ?_
  simpa only [mem_univ, true_implies, star_trivial] using
    hX.dotProduct_mulVec_zero_iff (x := (A i)ᵀ *ᵥ w)

private theorem isRankDecreasing_one_transpose {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (h : IsRankDecreasing A 1) : IsRankDecreasing (fun i => (A i)ᵀ) 1 := by
  classical
  obtain ⟨X, hX, hr⟩ := h
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (LinearMap.ker (cpOp A X).mulVecLin).map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have hdimW : Module.finrank ℝ W = n - (cpOp A X).rank := by
    rw [LinearEquiv.finrank_map_eq]
    have hnull := LinearMap.finrank_range_add_finrank_ker (cpOp A X).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at hnull
    omega
  let k := Module.finrank ℝ W
  let b := stdOrthonormalBasis ℝ W
  let e : Fin k → Fin n → ℝ := fun j => (b j : EuclideanSpace ℝ (Fin n)).ofLp
  have hortho : ∀ i j : Fin k, e i ⬝ᵥ e j = if i = j then 1 else 0 := fun i j => by
    have hinner := orthonormal_iff_ite.mp b.orthonormal i j
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at hinner
    exact hinner
  have heW : ∀ j : Fin k, cpOp A X *ᵥ e j = 0 := fun j => by
    obtain ⟨u, hu, hu_eq⟩ := (b j).property
    have heu : e j = u := (congrArg (WithLp.ofLp (p := 2)) hu_eq).symm
    rw [heu]
    exact LinearMap.mem_ker.mp hu
  let P := orthoProjMat e
  have hPrank : P.rank = k := orthoProjMat_rank hortho
  have hsub : LinearMap.range (cpOp (fun i => (A i)ᵀ) P).mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply]
    simp only [cpOp, transpose_transpose, sum_mulVec, mulVec_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, orthoProjMat_mulVec,
      mulVec_sum, mulVec_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [mulVec_smul, mulVec_smul, (ker_cpOp_eq_iInter A hX (e j)).mp (heW j) i, smul_zero]
  have hle_ker : (cpOp (fun i => (A i)ᵀ) P).rank ≤ n - X.rank := by
    have hnull := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at hnull
    have hfin := Submodule.finrank_mono hsub
    rw [Matrix.finrank_range_mulVecLin] at hfin
    omega
  have hXle : X.rank ≤ n := by simpa only [Fintype.card_fin] using rank_le_card_height X
  exact ⟨P, orthoProjMat_posSemidef e, by omega⟩

/-- **Rank-decrease duality**: `A` is `1`-rank-decreasing iff `Aᵀ` is `1`-rank-decreasing. -/
theorem isRankDecreasing_one_iff_transpose {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsRankDecreasing A 1 ↔ IsRankDecreasing (fun i => (A i)ᵀ) 1 :=
  ⟨isRankDecreasing_one_transpose, fun h => by
    simpa only [transpose_transpose] using isRankDecreasing_one_transpose h⟩

/-- Every real PSD matrix `X` has an orthogonal range projection `P` (`P ≽ 0`, `1 - P ≽ 0`,
`P² = P`, `tr P = rank X`) with the same kernel as `X`. -/
private theorem exists_rangeProj_of_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      P.PosSemidef ∧ (1 - P).PosSemidef ∧ P * P = P ∧
      P.trace = (X.rank : ℝ) ∧ ∀ v : Fin n → ℝ, X *ᵥ v = 0 ↔ P *ᵥ v = 0 := by
  classical
  let ev := hX.isHermitian.eigenvalues
  let b := hX.isHermitian.eigenvectorBasis
  let u : Fin n → Fin n → ℝ := fun k => (b k).ofLp
  have hortho : ∀ k l : Fin n, u k ⬝ᵥ u l = if k = l then 1 else 0 := fun k l => by
    have hinner := orthonormal_iff_ite.mp b.orthonormal k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
    exact hinner
  have hX_mulVec : ∀ k : Fin n, X *ᵥ u k = ev k • u k := fun k =>
    hX.isHermitian.mulVec_eigenvectorBasis k
  have hrepr : ∀ v : Fin n → ℝ, v = ∑ k : Fin n, (u k ⬝ᵥ v) • u k := fun v => by
    have hr := (b.sum_repr (WithLp.toLp 2 v)).symm
    ext j
    have hpt := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp j) hr
    rw [WithLp.ofLp_sum, Finset.sum_apply] at hpt
    rw [Finset.sum_apply]
    refine hpt.trans (sum_congr rfl fun k _ => ?_)
    rw [WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, b.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hX_expand : ∀ v : Fin n → ℝ, v ⬝ᵥ (X *ᵥ v) = ∑ k : Fin n, ev k * (u k ⬝ᵥ v) ^ 2 := by
    intro v
    conv_lhs => rw [hrepr v]
    simp only [mulVec_sum, mulVec_smul, hX_mulVec, dotProduct_sum, sum_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_eq_single k]
    · rw [hortho k k]
      simp only [↓reduceIte]
      ring
    · intro l hl
      rw [hortho l k, ite_eq_right hl]
      ring
  let S : Finset (Fin n) := univ.filter fun k => 0 < ev k
  let Sc : Finset (Fin n) := Sᶜ
  let eS : Fin S.card → Fin n → ℝ := fun j => u (S.equivFin.symm j).val
  let eSc : Fin Sc.card → Fin n → ℝ := fun j => u (Sc.equivFin.symm j).val
  let P : Matrix (Fin n) (Fin n) ℝ := orthoProjMat eS
  let Pc : Matrix (Fin n) (Fin n) ℝ := orthoProjMat eSc
  have heS_ortho : ∀ i j : Fin S.card, eS i ⬝ᵥ eS j = if i = j then 1 else 0 := fun i j => by
    have hiff : (S.equivFin.symm i).val = (S.equivFin.symm j).val ↔ i = j :=
      ⟨fun h => S.equivFin.symm.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    simpa only [eS, hiff] using hortho (S.equivFin.symm i).val (S.equivFin.symm j).val
  have hP_quad : ∀ v : Fin n → ℝ, v ⬝ᵥ (P *ᵥ v) = ∑ k ∈ S, (u k ⬝ᵥ v) ^ 2 := by
    intro v
    rw [orthoProjMat_mulVec, dotProduct_sum]
    have hpt : ∑ j : Fin S.card, v ⬝ᵥ ((eS j ⬝ᵥ v) • eS j) =
        ∑ j : Fin S.card, (eS j ⬝ᵥ v) ^ 2 :=
      sum_congr rfl fun j _ => by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm v, sq]
    rw [hpt]
    exact (Fintype.sum_equiv S.equivFin.symm _ (fun k : S => (u k.val ⬝ᵥ v) ^ 2)
      (fun _ => rfl)).trans (Finset.sum_coe_sort S fun k => (u k ⬝ᵥ v) ^ 2)
  have hP_add_Pc : P + Pc = 1 := by
    ext r c
    have hmul : ∀ v : Fin n → ℝ, (P + Pc) *ᵥ v = v := fun v => by
      rw [add_mulVec, orthoProjMat_mulVec, orthoProjMat_mulVec]
      have h1' : ∑ j : Fin S.card, (eS j ⬝ᵥ v) • eS j = ∑ k ∈ S, (u k ⬝ᵥ v) • u k :=
        (Fintype.sum_equiv S.equivFin.symm _ (fun k : S => (u k.val ⬝ᵥ v) • u k.val)
          (fun _ => rfl)).trans (Finset.sum_coe_sort S fun k => (u k ⬝ᵥ v) • u k)
      have h2' : ∑ j : Fin Sc.card, (eSc j ⬝ᵥ v) • eSc j = ∑ k ∈ Sc, (u k ⬝ᵥ v) • u k :=
        (Fintype.sum_equiv Sc.equivFin.symm _ (fun k : Sc => (u k.val ⬝ᵥ v) • u k.val)
          (fun _ => rfl)).trans (Finset.sum_coe_sort Sc fun k => (u k ⬝ᵥ v) • u k)
      rw [h1', h2', Finset.sum_add_sum_compl, ← hrepr v]
    have h1 := congrFun (hmul (Pi.single c 1)) r
    rw [mulVec_single_one, col_apply, Pi.single_apply] at h1
    exact h1.trans Matrix.one_apply.symm
  have hP_psd : P.PosSemidef := orthoProjMat_posSemidef eS
  have hker_XP : ∀ v : Fin n → ℝ, X *ᵥ v = 0 ↔ P *ᵥ v = 0 := fun v => by
    rw [← hX.dotProduct_mulVec_zero_iff, ← hP_psd.dotProduct_mulVec_zero_iff, star_trivial,
      hX_expand v, hP_quad v,
      sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hX.eigenvalues_nonneg k) (sq_nonneg _),
      sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _]
    refine ⟨fun h k hk => (mul_eq_zero.mp (h k (mem_univ k))).resolve_left (mem_filter.mp hk).2.ne',
      fun h k _ => ?_⟩
    by_cases hk : 0 < ev k
    · rw [h k (mem_filter.mpr ⟨mem_univ k, hk⟩), mul_zero]
    · exact mul_eq_zero_of_left (le_antisymm (not_lt.mp hk) (hX.eigenvalues_nonneg k)) _
  have hP_rank_eq : P.rank = X.rank := by
    have hker_eq : LinearMap.ker X.mulVecLin = LinearMap.ker P.mulVecLin := Submodule.ext hker_XP
    have h1n := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
    have h2n := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hker_eq] at h1n
    rw [Matrix.finrank_range_mulVecLin] at h2n
    omega
  refine ⟨P, hP_psd, ?_, orthoProjMat_sq heS_ortho, ?_, hker_XP⟩
  · have : 1 - P = Pc := (eq_sub_of_add_eq' hP_add_Pc).symm
    exact this ▸ orthoProjMat_posSemidef eSc
  · rw [orthoProjMat_trace heS_ortho, ← orthoProjMat_rank heS_ortho, hP_rank_eq]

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
      exact forall_congr' fun i => hker_XP _
    have h1n := LinearMap.finrank_range_add_finrank_ker (cpOp A X).mulVecLin
    have h2n := LinearMap.finrank_range_add_finrank_ker (cpOp A P).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hker_eq] at h1n
    rw [Matrix.finrank_range_mulVecLin] at h2n
    omega
  have h1mTP_psd : (1 - cpOp A P).PosSemidef := by
    have heq : 1 - cpOp A P = cpOp A (1 - P) := by
      have hadd : cpOp A P + cpOp A (1 - P) = cpOp A (P + (1 - P)) := by
        simp only [cpOp, ← sum_add_distrib, mul_add, add_mul]
      rw [add_sub_cancel, h1] at hadd
      exact (eq_sub_of_add_eq' hadd).symm
    rw [heq]
    exact cpOp_posSemidef A h1mP_psd
  have hTP_tr_le_rank : (cpOp A P).trace ≤ ((cpOp A P).rank : ℝ) :=
    trace_le_rank_of_posSemidef_le_one (cpOp_posSemidef A hP_psd) h1mTP_psd
  let Δ := cpDual A 1 - 1
  have hΔ_sym : Δᵀ = Δ := by
    dsimp only [Δ]
    have h := (cpDual_posSemidef A PosDef.one.posSemidef).isHermitian
    simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
    rw [transpose_sub, transpose_one, h]
  have hP_sym : Pᵀ = P := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP_psd.isHermitian
  have htr_id : (cpOp A P).trace = (X.rank : ℝ) + (P * Δ).trace := by
    rw [show (cpOp A P).trace = (cpOp A P * 1).trace by rw [mul_one], trace_cpOp_mul,
      show cpDual A 1 = 1 + Δ by dsimp only [Δ]; abel, mul_add, mul_one, trace_add, hP_trace]
  have hfrob : (P * Δ).trace ^ 2 ≤ (P ^ 2).trace * (Δ ^ 2).trace := by
    simpa only [RCLike.re_to_real, conjTranspose_eq_transpose_of_trivial, hP_sym, hΔ_sym, sq] using
      sq_re_trace_mul_conjTranspose_le P Δ
  have hΔ2_le : (Δ ^ 2).trace ≤ dsDist A := by
    dsimp only [dsDist, Δ]
    rw [h1, sub_self, zero_pow (by decide : 2 ≠ 0), trace_zero, zero_add]
  have hP2_eq : (P ^ 2).trace = (X.rank : ℝ) := by rw [sq, hP_sq, hP_trace]
  have hr_le_n : (X.rank : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using rank_le_card_height X : X.rank ≤ n)
  have hsq_lt : (P * Δ).trace ^ 2 < 1 := by
    rw [hP2_eq] at hfrob
    have hr_pos : (0 : ℝ) < X.rank := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    calc (P * Δ).trace ^ 2 ≤ (X.rank : ℝ) * (Δ ^ 2).trace := hfrob
      _ ≤ (X.rank : ℝ) * dsDist A := mul_le_mul_of_nonneg_left hΔ2_le hr_pos.le
      _ < (X.rank : ℝ) * (1 / (n : ℝ)) := mul_lt_mul_of_pos_left hds hr_pos
      _ ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_right hr_le_n (by positivity)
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
  have hcase1 : ∀ y : Fin n → ℝ, (∀ i, 0 < y i) → ∑ i : Fin n, y i = (n : ℝ) →
      ∑ i : Fin n, (y i - 1) ^ 2 ≤ 1 →
      ∏ i : Fin n, y i ≤ Real.exp (-(∑ i : Fin n, (y i - 1) ^ 2) / 6) := by
    intro y hy hysum hy1
    let α := ∑ i : Fin n, (y i - 1) ^ 2
    have hα_nn : 0 ≤ α := sum_nonneg fun _ _ => sq_nonneg _
    have hcube : ∑ i : Fin n, (y i - 1) ^ 3 ≤ α := by
      refine sum_le_sum fun i _ => ?_
      have hle1 : (y i - 1) ^ 2 ≤ 1 :=
        (single_le_sum (fun j _ => sq_nonneg (y j - 1)) (mem_univ i)).trans hy1
      have hyl : y i - 1 ≤ 1 := by nlinarith only [hle1]
      nlinarith only [hyl, sq_nonneg (y i - 1)]
    have hsum0 : ∑ i : Fin n, (y i - 1) = 0 := by
      rw [sum_sub_distrib, hysum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        sub_self]
    calc ∏ i : Fin n, y i
        = ∏ i : Fin n, (1 + (y i - 1)) := prod_congr rfl fun _ _ => by ring
      _ ≤ ∏ i : Fin n, Real.exp ((y i - 1) - (y i - 1) ^ 2 / 2 + (y i - 1) ^ 3 / 3) :=
          prod_le_prod₀ (fun i _ => by linarith [hy i]) fun i _ =>
            Real.one_add_le_exp_sub_sq_div_two_add_cube_div_three _
      _ = Real.exp (∑ i : Fin n, ((y i - 1) - (y i - 1) ^ 2 / 2 + (y i - 1) ^ 3 / 3)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-α / 6) := by
          apply Real.exp_le_exp.mpr
          simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, hsum0]
          linarith only [hcube]
  let η := ∑ i : Fin n, (x i - 1) ^ 2
  by_cases hη : η ≤ 1
  · rw [min_eq_left hη]; exact hcase1 x hx hsum hη
  · push Not at hη
    rw [min_eq_right hη.le]
    let lam := (Real.sqrt η)⁻¹
    have hsη_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr (by linarith)
    have hsη_gt1 : 1 < Real.sqrt η := by
      nlinarith only [hη, Real.sq_sqrt (by linarith : 0 ≤ η), hsη_pos]
    have hlam_pos : 0 < lam := inv_pos.mpr hsη_pos
    have hlam_lt1 : lam < 1 := inv_lt_one_of_one_lt₀ hsη_gt1
    let y : Fin n → ℝ := fun i => 1 + lam * (x i - 1)
    have hpos_s : ∀ s ∈ Set.Icc lam 1, ∀ i : Fin n, 0 < 1 + s * (x i - 1) := fun s hs i => by
      have hs_pos : 0 < s := hlam_pos.trans_le hs.1
      have hs1 : s ≤ 1 := hs.2
      nlinarith only [hs_pos, hs1, hx i]
    have hy_pos : ∀ i, 0 < y i := hpos_s lam ⟨le_rfl, hlam_lt1.le⟩
    have hsum0 : ∑ i : Fin n, (x i - 1) = 0 := by
      rw [sum_sub_distrib, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        sub_self]
    have hy_sum : ∑ i : Fin n, y i = (n : ℝ) := by
      simp only [y, sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero, add_zero, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hy_var : ∑ i : Fin n, (y i - 1) ^ 2 = 1 := by
      have : ∀ i : Fin n, (y i - 1) ^ 2 = lam ^ 2 * (x i - 1) ^ 2 := fun i => by
        dsimp only [y]; ring
      simp only [this, ← Finset.mul_sum]
      dsimp only [lam]; rw [inv_pow, Real.sq_sqrt (by linarith : 0 ≤ η)]
      exact inv_mul_cancel₀ (by linarith)
    have hprod_xy : ∏ i : Fin n, x i ≤ ∏ i : Fin n, y i := by
      have hlog : ∑ i : Fin n, Real.log (x i) ≤ ∑ i : Fin n, Real.log (y i) := by
        let h : ℝ → ℝ := fun s => ∑ i : Fin n, Real.log (1 + s * (x i - 1))
        have hderiv : ∀ s ∈ Set.Icc lam 1,
            HasDerivAt h (∑ i : Fin n, (x i - 1) / (1 + s * (x i - 1))) s := fun s hs => by
          refine HasDerivAt.fun_sum fun i _ => ?_
          have h1 : HasDerivAt (fun t : ℝ => 1 + t * (x i - 1)) (x i - 1) s := by
            simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (x i - 1)).const_add 1
          exact h1.log (hpos_s s hs i).ne'
        have hanti : AntitoneOn h (Set.Icc lam 1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc lam 1)
            (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              exact (hderiv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [interior_Icc] at hs
              rw [(hderiv s (Set.Ioo_subset_Icc_self hs)).deriv]
              have hs0 : 0 ≤ s := hlam_pos.le.trans hs.1.le
              have hterm : ∀ i : Fin n, (x i - 1) / (1 + s * (x i - 1)) ≤ x i - 1 := fun i => by
                have hp := hpos_s s (Set.Ioo_subset_Icc_self hs) i
                rw [div_le_iff₀ hp]
                nlinarith only [hs0, sq_nonneg (x i - 1)]
              exact (sum_le_sum fun i _ => hterm i).trans_eq hsum0)
        have h1_le := hanti ⟨le_rfl, hlam_lt1.le⟩ ⟨hlam_lt1.le, le_rfl⟩ hlam_lt1.le
        simpa only [h, y, one_mul, add_sub_cancel] using h1_le
      rw [← Real.exp_le_exp, Real.exp_sum, Real.exp_sum] at hlog
      simpa only [fun i => Real.exp_log (hx i), fun i => Real.exp_log (hy_pos i)] using hlog
    exact hprod_xy.trans (by simpa only [hy_var] using hcase1 y hy_pos hy_sum hy_var.le)

private theorem det_le_exp_neg_min_div_six_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (htr : M.trace = (n : ℝ)) :
    M.det ≤ Real.exp (-min (((M - 1) ^ 2).trace) 1 / 6) := by
  have hev_pos : ∀ i : Fin n, 0 < hM.isHermitian.eigenvalues i := hM.eigenvalues_pos
  have hev_sum : ∑ i : Fin n, hM.isHermitian.eigenvalues i = (n : ℝ) := by
    have htr' := hM.isHermitian.trace_eq_sum_eigenvalues
    simpa only [RCLike.ofReal_real_eq_id, id_eq, htr] using htr'.symm
  have hvar : ∑ i : Fin n, (hM.isHermitian.eigenvalues i - 1) ^ 2 = ((M - 1) ^ 2).trace := by
    have hM2 : (M ^ 2).trace = ∑ i : Fin n, hM.isHermitian.eigenvalues i ^ 2 := by
      have hspec := hM.isHermitian.spectral_theorem
      have hU := hM.isHermitian.eigenvectorUnitary.property
      let U : Matrix (Fin n) (Fin n) ℝ := hM.isHermitian.eigenvectorUnitary
      let D : Matrix (Fin n) (Fin n) ℝ := diagonal hM.isHermitian.eigenvalues
      have hMU : M = U * D * Uᴴ := by
        simpa only [U, D, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
          Function.id_comp, Matrix.star_eq_conjTranspose] using hspec
      have hUU : Uᴴ * U = 1 := hU.1
      calc (M ^ 2).trace = ((U * D * Uᴴ) * (U * D * Uᴴ)).trace := by rw [sq, hMU]
        _ = (U * (D * (Uᴴ * U) * D) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (U * (D * D) * Uᴴ).trace := by rw [hUU, mul_one]
        _ = (Uᴴ * (U * (D * D))).trace := trace_mul_comm _ _
        _ = ((Uᴴ * U) * (D * D)).trace := by simp only [Matrix.mul_assoc]
        _ = (D * D).trace := by rw [hUU, one_mul]
        _ = ∑ i : Fin n, hM.isHermitian.eigenvalues i ^ 2 := by
            simp only [D, diagonal_mul_diagonal, trace_diagonal, sq]
    have hsub : ((M - 1) ^ 2).trace = (M ^ 2).trace - 2 * M.trace + (n : ℝ) := by
      have : (M - 1) ^ 2 = M ^ 2 - (2 : ℝ) • M + 1 := by
        rw [sq, sq, sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, two_smul]; abel
      rw [this, trace_add, trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin]
    have hexp : ∑ i : Fin n, (hM.isHermitian.eigenvalues i - 1) ^ 2 =
        (∑ i : Fin n, hM.isHermitian.eigenvalues i ^ 2) -
          2 * (∑ i : Fin n, hM.isHermitian.eigenvalues i) + (n : ℝ) := by
      have hpt : ∀ i : Fin n, (hM.isHermitian.eigenvalues i - 1) ^ 2 =
          hM.isHermitian.eigenvalues i ^ 2 - 2 * hM.isHermitian.eigenvalues i + 1 :=
        fun _ => by ring
      simp only [hpt, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hexp, hsub, hM2, hev_sum, htr]
  have hdet_eq : M.det = ∏ i : Fin n, hM.isHermitian.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.isHermitian.det_eq_prod_eigenvalues
  rw [hdet_eq, ← hvar]
  exact prod_le_exp_neg_min_div_six hev_pos hev_sum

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

private theorem isRankDecreasing_scale_iff {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) {B C : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    IsRankDecreasing (fun i => B * A i * C) 1 ↔ IsRankDecreasing A 1 := by
  have hrank_conj : ∀ {M P : Matrix (Fin n) (Fin n) ℝ}, P.det ≠ 0 →
      (P * M * Pᵀ).rank = M.rank := fun {M P} hP => by
    rw [rank_mul_eq_left_of_isUnit_det _ _ (by rw [det_transpose]; exact hP.isUnit),
      rank_mul_eq_right_of_isUnit_det _ _ hP.isUnit]
  have hfwd : ∀ (F : Fin m → Matrix (Fin n) (Fin n) ℝ) {P Q : Matrix (Fin n) (Fin n) ℝ},
      P.det ≠ 0 → Q.det ≠ 0 →
      IsRankDecreasing (fun i => P * F i * Q) 1 → IsRankDecreasing F 1 := by
    rintro F P Q hP hQ ⟨X, hX, hr⟩
    refine ⟨Q * X * Qᵀ, ?_, ?_⟩
    · simpa only [conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same Q
    · rw [cpOp_scale, hrank_conj hP] at hr
      rwa [hrank_conj hQ]
  refine ⟨hfwd A hB hC, fun h => ?_⟩
  have hBi : B⁻¹.det ≠ 0 := by rw [det_inv_real]; exact inv_ne_zero hB
  have hCi : C⁻¹.det ≠ 0 := by rw [det_inv_real]; exact inv_ne_zero hC
  refine hfwd (fun i => B * A i * C) hBi hCi ?_
  have hback : (fun i => B⁻¹ * (B * A i * C) * C⁻¹) = A := by
    funext i
    calc B⁻¹ * (B * A i * C) * C⁻¹ = (B⁻¹ * B) * A i * (C * C⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A i := by rw [nonsing_inv_mul _ hB.isUnit, mul_nonsing_inv _ hC.isUnit, one_mul, mul_one]
  rwa [hback]

private theorem not_isRankDecreasing_leftNorm {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hnd : ¬ IsRankDecreasing A 1) :
    ¬ IsRankDecreasing (leftNorm A) 1 ∧ cpOp (leftNorm A) 1 = 1 := by
  have hLpos : (cpOp A 1).PosDef := cpOp_posDef_of_not_isRankDecreasing hnd PosDef.one
  have hSi : ((CFC.sqrt (cpOp A 1))⁻¹).det ≠ 0 := by
    rw [det_inv_real]
    exact inv_ne_zero hLpos.isStrictlyPositive.sqrt.posDef.det_pos.ne'
  refine ⟨?_, cpOp_leftNorm_one hLpos⟩
  have heq : leftNorm A = fun i => (CFC.sqrt (cpOp A 1))⁻¹ * A i * 1 := by
    funext i
    simp only [leftNorm, mul_one]
  rw [heq, isRankDecreasing_scale_iff A hSi (by simp)]
  exact hnd

private theorem not_isRankDecreasing_rightNorm {m n : ℕ} {A : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hnd : ¬ IsRankDecreasing A 1) :
    ¬ IsRankDecreasing (rightNorm A) 1 ∧ cpDual (rightNorm A) 1 = 1 := by
  have hRpos : (cpDual A 1).PosDef := by
    rw [cpDual_eq_cpOp_transpose]
    exact cpOp_posDef_of_not_isRankDecreasing
      (fun h => hnd ((isRankDecreasing_one_iff_transpose A).mpr h)) PosDef.one
  have hSi : ((CFC.sqrt (cpDual A 1))⁻¹).det ≠ 0 := by
    rw [det_inv_real]
    exact inv_ne_zero hRpos.isStrictlyPositive.sqrt.posDef.det_pos.ne'
  refine ⟨?_, cpDual_rightNorm_one hRpos⟩
  have heq : rightNorm A = fun i => 1 * A i * (CFC.sqrt (cpDual A 1))⁻¹ := by
    funext i
    simp only [rightNorm, one_mul]
  rw [heq, isRankDecreasing_scale_iff A (by simp) hSi]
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
      · have hmod' : (j + 1) % 2 ≠ 0 := by omega
        simpa only [exactIter, hmod, hmod', ↓reduceIte] using not_isRankDecreasing_leftNorm ih.1
      · have hmod' : (j + 1) % 2 = 0 := by omega
        simpa only [exactIter, hmod, hmod', ↓reduceIte] using not_isRankDecreasing_rightNorm ih.1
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
      have hge : γ ≤ dsDist (exactIter A j) := hall j (by omega)
      have hmin : γ ≤ min (dsDist (exactIter A j)) 1 := le_min hge hγ1
      have hexp_le : Real.exp (γ / 6) ≤ Real.exp (min (dsDist (exactIter A j)) 1 / 6) :=
        Real.exp_le_exp.mpr (by linarith)
      rcases hinv j with ⟨hndj, hnormj⟩
      have hstep : Real.exp (γ / 6) * capacity (exactIter A j) ≤
          capacity (exactIter A (j + 1)) := by
        by_cases hmod : j % 2 = 0
        · simp only [hmod, ↓reduceIte] at hnormj
          simp only [exactIter, hmod, ↓reduceIte]
          exact (mul_le_mul_of_nonneg_right hexp_le (capacity_nonneg _)).trans
            (exp_mul_capacity_le_leftNorm hn hnormj
              (cpOp_posDef_of_not_isRankDecreasing hndj PosDef.one))
        · simp only [hmod, ↓reduceIte] at hnormj
          simp only [exactIter, hmod, ↓reduceIte]
          have hRpos : (cpDual (exactIter A j) 1).PosDef := by
            rw [cpDual_eq_cpOp_transpose]
            exact cpOp_posDef_of_not_isRankDecreasing
              (fun h => hndj ((isRankDecreasing_one_iff_transpose _).mpr h)) PosDef.one
          exact (mul_le_mul_of_nonneg_right hexp_le (capacity_nonneg _)).trans
            (exp_mul_capacity_le_rightNorm hn hnormj hRpos)
      calc Real.exp (((j + 1 : ℕ) : ℝ) * γ / 6) * capacity (rightNorm A)
          = Real.exp (γ / 6) * (Real.exp ((j : ℝ) * γ / 6) * capacity (rightNorm A)) := by
            rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, ← Real.exp_add]
            congr 2
            ring
        _ ≤ Real.exp (γ / 6) * capacity (exactIter A j) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le
        _ ≤ capacity (exactIter A (j + 1)) := hstep
  have hcap_le1 : capacity (exactIter A t) ≤ 1 := by
    have hnormt := (hinv t).2
    by_cases hmod : t % 2 = 0
    · simp only [hmod, ↓reduceIte] at hnormt
      exact capacity_le_one_of_cpDual_one hn hnormt
    · simp only [hmod, ↓reduceIte] at hnormt
      exact capacity_le_one_of_cpOp_one hnormt
  have hprod_le : Real.exp ((t : ℝ) * γ / 6) * capacity (rightNorm A) ≤ 1 :=
    (hgrow t le_rfl).trans hcap_le1
  have h1_lt : 1 < Real.exp ((t : ℝ) * γ / 6) * capacity (rightNorm A) := by
    have := mul_lt_mul_of_pos_left ht (Real.exp_pos ((t : ℝ) * γ / 6))
    rw [← Real.exp_add] at this
    have hz : (t : ℝ) * γ / 6 + -(t : ℝ) * γ / 6 = 0 := by ring
    rwa [hz, Real.exp_zero] at this
  linarith only [hprod_le, h1_lt]

end Cslib.Circuits.Arithmetic.Noncommutative.OperatorScaling
