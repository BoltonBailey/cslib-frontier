/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Sam Schlesinger, Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticForm
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import CslibFrontier.Computability.Communication.InnerProductRank
import CslibFrontier.Computability.Communication.QuadFormSignRank
import CslibFrontier.Foundations.Analysis.RealSInf
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorization Norm (`γ₂`) and Matrix Lower Bounds

Defines the factorization norm certificate `Cslib.Communication.HasFactorNorm` and the `γ₂` norm
`Cslib.Communication.gamma2Norm`, proves their closure properties (scaling, negation, addition,
finite sums, transposition, submatrices, row branching, and Hadamard products), and establishes
Grothendieck-discrepancy, bilinear/`L2Operator` spectral, Hadamard, `IP_n`, and `GF(2)`
quadratic-form lower bounds.

## Main definitions

- `Cslib.Communication.HasFactorNorm`: factorization-norm certificate `γ₂(F) ≤ B`.
- `Cslib.Communication.gamma2Norm`: the `γ₂` factorization norm `sInf {B | HasFactorNorm B F}`.

## Main results

- `Cslib.Communication.HasFactorNorm.of_innerProductSpace`
- `Cslib.Communication.cutNorm_weighted_signMatrix_eq_discrepancy`
- `Cslib.Communication.margin_le_four_mul_krivineConstant_mul_discrepancy`
- `Cslib.Communication.HasFactorNorm.mul_sqrt_card_le_l2_opNorm`
-/

namespace Cslib.Communication

open scoped BigOperators RealInnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise
open Cslib
open Cslib.ForMathlib.Matrix (abs_sum_inner_le_four_mul_krivineConstant_cutNorm abs_sum_le_cutNorm
  cutNorm cutNorm_le_iff krivineConstant)

public section

/-! ### Section 1: `HasFactorNorm`, Dimension Reduction, and Closure Properties -/

/-- Factorization norm certificate `γ₂(F) ≤ B`: `0 ≤ B` and `F x y = ⟪u x, v y⟫`
for vectors `u : X → EuclideanSpace ℝ (Fin d)` with `‖u x‖ ≤ 1` and
`v : Y → EuclideanSpace ℝ (Fin d)` with `‖v y‖ ≤ B`. -/
@[expose] def HasFactorNorm {X Y : Type*} (B : ℝ) (F : Matrix X Y ℝ) : Prop :=
  0 ≤ B ∧
    ∃ (d : ℕ) (u : X → EuclideanSpace ℝ (Fin d)) (v : Y → EuclideanSpace ℝ (Fin d)),
      (∀ x : X, ‖u x‖ ≤ 1) ∧
      (∀ y : Y, ‖v y‖ ≤ B) ∧
      ∀ (x : X) (y : Y), F x y = @inner ℝ _ _ (u x) (v y)

theorem HasFactorNorm.nonneg {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) : 0 ≤ B :=
  h.1

theorem HasFactorNorm.mono {X Y : Type*} {B B' : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) (hBB' : B ≤ B') : HasFactorNorm B' F := by
  rcases h with ⟨hB, d, u, v, hu, hv, hF⟩
  exact ⟨hB.trans hBB', d, u, v, hu, fun y => (hv y).trans hBB', hF⟩

theorem HasFactorNorm.abs_apply_le {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) (x : X) (y : Y) : |F x y| ≤ B := by
  rcases h with ⟨_, d, u, v, hu, hv, hF⟩
  rw [hF x y]
  calc |@inner ℝ _ _ (u x) (v y)|
      ≤ ‖u x‖ * ‖v y‖ := abs_real_inner_le_norm (u x) (v y)
    _ ≤ 1 * B := mul_le_mul (hu x) (hv y) (norm_nonneg _) zero_le_one
    _ = B := one_mul B

theorem HasFactorNorm.eq_zero_of_bound_zero {X Y : Type*} {F : Matrix X Y ℝ}
    (h : HasFactorNorm 0 F) : F = 0 := by
  ext x y
  exact abs_nonpos_iff.mp (h.abs_apply_le x y)

/-- The zero matrix has factorization norm `0` (witnessed in dimension `d = 0`). -/
theorem HasFactorNorm.zero {X Y : Type*} : HasFactorNorm 0 (0 : Matrix X Y ℝ) := by
  refine ⟨le_rfl, 0, fun _ => 0, fun _ => 0, fun _ => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · simp only [norm_zero, zero_le_one]
  · simp only [norm_zero, le_rfl]
  · simp only [Matrix.zero_apply, inner_zero_left]

/-- Any factorization `F x y = ⟪u x, v y⟫` in an arbitrary real inner product space `H`
with `Finite X` projects cleanly into `EuclideanSpace ℝ (Fin d)` (including `d = 0`, `Empty`,
and `B = 0`) without increasing the factorization bound `B`. -/
theorem HasFactorNorm.of_innerProductSpace {X Y : Type*} [Finite X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : ℝ} {F : Matrix X Y ℝ} (hB : 0 ≤ B)
    (u : X → H) (v : Y → H)
    (hu : ∀ x : X, ‖u x‖ ≤ 1) (hv : ∀ y : Y, ‖v y‖ ≤ B)
    (hF : ∀ (x : X) (y : Y), F x y = inner ℝ (u x) (v y)) :
    HasFactorNorm B F := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range u)
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let : FiniteDimensional ℝ S := hfin
  let : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  let e : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) :=
    (stdOrthonormalBasis ℝ S).repr
  have huS : ∀ x : X, u x ∈ S := fun x => Submodule.subset_span ⟨x, rfl⟩
  let u' : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) := fun x => e ⟨u x, huS x⟩
  let v' : Y → EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) :=
    fun y => e (S.orthogonalProjectionOnto (v y))
  refine ⟨hB, Module.finrank ℝ S, u', v', ?_, ?_, ?_⟩
  · intro x
    change ‖e ⟨u x, huS x⟩‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact hu x
  · intro y
    change ‖e (S.orthogonalProjectionOnto (v y))‖ ≤ B
    rw [LinearIsometryEquiv.norm_map]
    exact (S.norm_orthogonalProjectionOnto_apply_le (v y)).trans (hv y)
  · intro x y
    rw [hF x y]
    change inner ℝ (u x) (v y) = inner ℝ (e ⟨u x, huS x⟩) (e (S.orthogonalProjectionOnto (v y)))
    rw [LinearIsometryEquiv.inner_map_map]
    have hproj : (S.orthogonalProjectionOnto (v y) : H) = S.starProjection (v y) :=
      S.coe_orthogonalProjectionOnto_apply (v y)
    have horth : v y - (S.orthogonalProjectionOnto (v y) : H) ∈ Sᗮ := by
      rw [hproj]
      have hmem := (Sᗮ.orthogonalProjectionOnto (v y)).property
      rw [S.orthogonalProjectionOnto_orthogonal (v y)] at hmem
      exact hmem
    have hzero : inner ℝ (u x) (v y - (S.orthogonalProjectionOnto (v y) : H)) = 0 :=
      (Submodule.mem_orthogonal S _).mp horth (u x) (huS x)
    rw [inner_sub_right] at hzero
    exact sub_eq_zero.mp hzero

/-- Symmetric transposition of `HasFactorNorm`: swapping rows and columns preserves `B`. -/
theorem HasFactorNorm.transpose {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) : HasFactorNorm B Fᵀ := by
  rcases h with ⟨hB, d, u, v, hu, hv, hF⟩
  by_cases hB0 : B = 0
  · subst hB0
    have hF0 : F = 0 := HasFactorNorm.eq_zero_of_bound_zero ⟨le_rfl, d, u, v, hu, hv, hF⟩
    rw [hF0, Matrix.transpose_zero]
    exact HasFactorNorm.zero
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    refine ⟨hB, d, fun y => B⁻¹ • v y, fun x => B • u x, ?_, ?_, ?_⟩
    · intro y
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hBpos]
      calc B⁻¹ * ‖v y‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hv y) (inv_nonneg.mpr hB)
        _ = 1 := inv_mul_cancel₀ hB0
    · intro x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hBpos]
      calc B * ‖u x‖ ≤ B * 1 := mul_le_mul_of_nonneg_left (hu x) hB
        _ = B := mul_one B
    · intro y x
      rw [Matrix.transpose_apply, hF x y, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      rw [real_inner_comm, ← mul_assoc, inv_mul_cancel₀ hB0, one_mul]

/-- Every matrix on finite index types admits a finite factorization norm certificate. -/
theorem exists_hasFactorNorm {X Y : Type*} [Finite X] [Finite Y]
    (F : Matrix X Y ℝ) : ∃ B : ℝ, HasFactorNorm B F := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let u : X → EuclideanSpace ℝ (Fin (Fintype.card X)) :=
    fun x => WithLp.toLp 2 (fun i : Fin (Fintype.card X) => if i = e x then (1 : ℝ) else 0)
  let v : Y → EuclideanSpace ℝ (Fin (Fintype.card X)) :=
    fun y => WithLp.toLp 2 (fun i : Fin (Fintype.card X) => F (e.symm i) y)
  let B : ℝ := ∑ y : Y, ‖v y‖
  refine ⟨B, Finset.sum_nonneg fun y _ => norm_nonneg (v y), Fintype.card X, u, v, ?_, ?_, ?_⟩
  · intro x
    have hsq : ‖u x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ i : Fin (Fintype.card X), ‖if i = e x then (1 : ℝ) else 0‖ ^ 2 = 1
      simp only [apply_ite norm, norm_one, norm_zero, apply_ite (· ^ 2), one_pow,
        zero_pow (by norm_num : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    nlinarith [norm_nonneg (u x)]
  · intro y
    exact Finset.single_le_sum (fun y' _ => norm_nonneg (v y')) (Finset.mem_univ y)
  · intro x y
    change F x y = inner ℝ (u x) (v y)
    rw [PiLp.inner_apply]
    change F x y = ∑ i : Fin (Fintype.card X),
      inner ℝ (if i = e x then (1 : ℝ) else 0) (F (e.symm i) y)
    have hterm : ∀ i : Fin (Fintype.card X),
        inner ℝ (if i = e x then (1 : ℝ) else 0) (F (e.symm i) y) =
          if i = e x then F (e.symm i) y else 0 := by
      intro i
      split_ifs
      · simp only [RCLike.inner_apply, conj_trivial, mul_one]
      · simp only [inner_zero_left]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]

/-- Norm of a 1-dimensional Euclidean vector `WithLp.toLp 2 (fun _ : Fin 1 => c)` equals `|c|`. -/
private theorem norm_toLp_fin_one (c : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 => c) : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
  have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 => c) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |c| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => c) : EuclideanSpace ℝ (Fin 1)),
    abs_nonneg c]

/-- Any rank-one matrix `(x, y) ↦ a x * b y` with `|a x| ≤ A` and `|b y| ≤ B` has
factorization norm at most `A * B`. -/
theorem HasFactorNorm.rankOne {X Y : Type*} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x : X, |a x| ≤ A) (hb : ∀ y : Y, |b y| ≤ B) :
    HasFactorNorm (A * B) (Matrix.of fun x y => a x * b y) := by
  by_cases hA0 : A = 0
  · subst hA0
    have h0 : Matrix.of (fun x y => a x * b y) = 0 := by
      ext x y
      have hax : a x = 0 := abs_nonpos_iff.mp (ha x)
      simp only [Matrix.of_apply, hax, zero_mul, Matrix.zero_apply]
    rw [zero_mul, h0]
    exact HasFactorNorm.zero
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    refine ⟨mul_nonneg hA hB, 1,
      fun x => WithLp.toLp 2 (fun _ : Fin 1 => a x / A),
      fun y => WithLp.toLp 2 (fun _ : Fin 1 => A * b y), ?_, ?_, ?_⟩
    · intro x
      rw [norm_toLp_fin_one, abs_div, abs_of_pos hApos]
      exact (div_le_one hApos).mpr (ha x)
    · intro y
      rw [norm_toLp_fin_one, abs_mul, abs_of_pos hApos]
      exact mul_le_mul_of_nonneg_left (hb y) hA
    · intro x y
      rw [Matrix.of_apply, PiLp.inner_apply]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      field_simp [hA0]

/-- Unit-bounded rank-one matrices have factorization norm at most `1`. -/
theorem HasFactorNorm.rankOne_unit {X Y : Type*}
    (a : X → ℝ) (b : Y → ℝ) (ha : ∀ x : X, |a x| ≤ 1) (hb : ∀ y : Y, |b y| ≤ 1) :
    HasFactorNorm 1 (Matrix.of fun x y => a x * b y) := by
  simpa only [one_mul] using HasFactorNorm.rankOne zero_le_one zero_le_one a b ha hb

/-- Constant matrices have factorization norm at most `|c|`. -/
theorem HasFactorNorm.const {X Y : Type*} (c : ℝ) :
    HasFactorNorm |c| (Matrix.of fun (_ : X) (_ : Y) => c) := by
  have h := HasFactorNorm.rankOne zero_le_one (abs_nonneg c)
    (fun _ : X => (1 : ℝ)) (fun _ : Y => c)
    (fun _ => by norm_num) (fun _ => le_rfl)
  simpa only [one_mul] using h

/-- Scalar multiplication scales the factorization norm bound by `|c|`. -/
theorem HasFactorNorm.smul {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (c : ℝ) (h : HasFactorNorm B F) : HasFactorNorm (|c| * B) (c • F) := by
  rcases h with ⟨hB, d, u, v, hu, hv, hF⟩
  refine ⟨mul_nonneg (abs_nonneg c) hB, d, u, fun y => c • v y, hu, ?_, ?_⟩
  · intro y
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv y) (abs_nonneg c)
  · intro x y
    rw [Matrix.smul_apply, smul_eq_mul, hF x y, inner_smul_right]

/-- Negation preserves the factorization norm bound. -/
theorem HasFactorNorm.neg {X Y : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) : HasFactorNorm B (-F) := by
  have h1 := h.smul (-1 : ℝ)
  simpa only [abs_neg, abs_one, one_mul, neg_one_smul] using h1

/-- Submatrix restriction preserves the factorization norm bound. -/
theorem HasFactorNorm.submatrix {X Y X' Y' : Type*} {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) (g : X' → X) (k : Y' → Y) :
    HasFactorNorm B (F.submatrix g k) := by
  rcases h with ⟨hB, d, u, v, hu, hv, hF⟩
  exact ⟨hB, d, fun x => u (g x), fun y => v (k y), fun x => hu (g x), fun y => hv (k y),
    fun x y => hF (g x) (k y)⟩

/-- Direct-sum concatenation of two Euclidean vectors in `Fin (d₁ + d₂)`. -/
private def appendVec {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.append a.ofLp b.ofLp)

private theorem norm_sq_appendVec {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    ‖appendVec a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin (d₁ + d₂), ‖Fin.append a.ofLp b.ofLp i‖ ^ 2 =
    (∑ i : Fin d₁, ‖a.ofLp i‖ ^ 2) + ∑ j : Fin d₂, ‖b.ofLp j‖ ^ 2
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp only [Fin.append_left]
  · exact Finset.sum_congr rfl fun j _ => by simp only [Fin.append_right]

private theorem inner_appendVec {d₁ d₂ : ℕ}
    (a₁ : EuclideanSpace ℝ (Fin d₁)) (b₁ : EuclideanSpace ℝ (Fin d₂))
    (a₂ : EuclideanSpace ℝ (Fin d₁)) (b₂ : EuclideanSpace ℝ (Fin d₂)) :
    inner ℝ (appendVec a₁ b₁) (appendVec a₂ b₂) = inner ℝ a₁ a₂ + inner ℝ b₁ b₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  change ∑ i : Fin (d₁ + d₂), inner ℝ (Fin.append a₁.ofLp b₁.ofLp i)
      (Fin.append a₂.ofLp b₂.ofLp i) =
    (∑ i : Fin d₁, inner ℝ (a₁.ofLp i) (a₂.ofLp i)) +
      ∑ j : Fin d₂, inner ℝ (b₁.ofLp j) (b₂.ofLp j)
  rw [Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp only [Fin.append_left]
  · exact Finset.sum_congr rfl fun j _ => by simp only [Fin.append_right]

private theorem norm_le_of_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {v : E} {B : ℝ} (hB : 0 ≤ B) (hsq : ‖v‖ ^ 2 ≤ B ^ 2) : ‖v‖ ≤ B := by
  nlinarith [norm_nonneg v]

/-- Per-summand norm-square bound for the weighted direct-sum construction in
`HasFactorNorm.add`. -/
private theorem add_scale_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {B S : ℝ} {v : E} (hB : 0 ≤ B) (hS : 0 < S) (hv : ‖v‖ ≤ B) :
    (if B = 0 then (0 : ℝ) else Real.sqrt (S / B)) ^ 2 * ‖v‖ ^ 2 ≤ S * B := by
  by_cases hBz : B = 0
  · simp only [hBz, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, mul_zero, le_rfl]
  · simp only [hBz, ↓reduceIte, Real.sq_sqrt (div_nonneg hS.le hB)]
    have hvsq : ‖v‖ ^ 2 ≤ B ^ 2 := by nlinarith [hv, norm_nonneg v]
    calc S / B * ‖v‖ ^ 2
        ≤ S / B * B ^ 2 := mul_le_mul_of_nonneg_left hvsq (div_nonneg hS.le hB)
      _ = S * B := by field_simp [hBz]

/-- Per-summand inner-product cancellation for the weighted direct-sum construction in
`HasFactorNorm.add`. -/
private theorem add_scale_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B S : ℝ} (u v : E) (hB : 0 ≤ B) (hS : 0 < S) (hv : ‖v‖ ≤ B) :
    inner ℝ (Real.sqrt (B / S) • u)
      ((if B = 0 then (0 : ℝ) else Real.sqrt (S / B)) • v) = inner ℝ u v := by
  rw [inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  by_cases hBz : B = 0
  · have hv0 : v = 0 := norm_le_zero_iff.mp (hBz ▸ hv)
    simp only [hv0, inner_zero_right, mul_zero]
  · simp only [hBz, ↓reduceIte]
    rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hB hS.le)]
    have hprod : B / S * (S / B) = 1 := by field_simp [hBz, hS.ne']
    rw [hprod, Real.sqrt_one, one_mul]

/-- Subadditivity of `HasFactorNorm` (via optimally weighted direct sum in `ℝ^{d₁ + d₂}`). -/
theorem HasFactorNorm.add {X Y : Type*} {B₁ B₂ : ℝ} {F₁ F₂ : Matrix X Y ℝ}
    (h₁ : HasFactorNorm B₁ F₁) (h₂ : HasFactorNorm B₂ F₂) :
    HasFactorNorm (B₁ + B₂) (F₁ + F₂) := by
  by_cases hsum0 : B₁ + B₂ = 0
  · have h1z : B₁ = 0 := by linarith [h₁.nonneg, h₂.nonneg]
    have h2z : B₂ = 0 := by linarith [h₁.nonneg, h₂.nonneg]
    have hF1z : F₁ = 0 := HasFactorNorm.eq_zero_of_bound_zero (h1z ▸ h₁)
    have hF2z : F₂ = 0 := HasFactorNorm.eq_zero_of_bound_zero (h2z ▸ h₂)
    rw [hsum0, hF1z, hF2z, add_zero]
    exact HasFactorNorm.zero
  · rcases h₁ with ⟨hB₁, d₁, u₁, v₁, hu₁, hv₁, hF₁⟩
    rcases h₂ with ⟨hB₂, d₂, u₂, v₂, hu₂, hv₂, hF₂⟩
    have hS : 0 < B₁ + B₂ := lt_of_le_of_ne (add_nonneg hB₁ hB₂) (Ne.symm hsum0)
    let t₁ : ℝ := Real.sqrt (B₁ / (B₁ + B₂))
    let t₂ : ℝ := Real.sqrt (B₂ / (B₁ + B₂))
    let s₁ : ℝ := if B₁ = 0 then 0 else Real.sqrt ((B₁ + B₂) / B₁)
    let s₂ : ℝ := if B₂ = 0 then 0 else Real.sqrt ((B₁ + B₂) / B₂)
    refine ⟨hS.le, d₁ + d₂,
      fun x => appendVec (t₁ • u₁ x) (t₂ • u₂ x),
      fun y => appendVec (s₁ • v₁ y) (s₂ • v₂ y), ?_, ?_, ?_⟩
    · intro x
      refine norm_le_of_sq_le zero_le_one ?_
      rw [norm_sq_appendVec, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sq_sqrt (div_nonneg hB₁ hS.le), Real.sq_sqrt (div_nonneg hB₂ hS.le)]
      have h1 : ‖u₁ x‖ ^ 2 ≤ 1 := by nlinarith [hu₁ x, norm_nonneg (u₁ x)]
      have h2 : ‖u₂ x‖ ^ 2 ≤ 1 := by nlinarith [hu₂ x, norm_nonneg (u₂ x)]
      calc B₁ / (B₁ + B₂) * ‖u₁ x‖ ^ 2 + B₂ / (B₁ + B₂) * ‖u₂ x‖ ^ 2
          ≤ B₁ / (B₁ + B₂) * 1 + B₂ / (B₁ + B₂) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg hB₁ hS.le))
              (mul_le_mul_of_nonneg_left h2 (div_nonneg hB₂ hS.le))
        _ = 1 ^ 2 := by field_simp [hsum0]
    · intro y
      refine norm_le_of_sq_le hS.le ?_
      rw [norm_sq_appendVec, norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      linarith [add_scale_norm_sq_le hB₁ hS (hv₁ y), add_scale_norm_sq_le hB₂ hS (hv₂ y)]
    · intro x y
      rw [Matrix.add_apply, hF₁ x y, hF₂ x y, inner_appendVec,
        add_scale_inner_eq (u₁ x) (v₁ y) hB₁ hS (hv₁ y),
        add_scale_inner_eq (u₂ x) (v₂ y) hB₂ hS (hv₂ y)]

/-- Difference of two factorized matrices satisfies the triangle inequality. -/
theorem HasFactorNorm.sub {X Y : Type*} {B₁ B₂ : ℝ} {F₁ F₂ : Matrix X Y ℝ}
    (h₁ : HasFactorNorm B₁ F₁) (h₂ : HasFactorNorm B₂ F₂) :
    HasFactorNorm (B₁ + B₂) (F₁ - F₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Finite sums of factorized matrices satisfy the triangle inequality. -/
theorem HasFactorNorm.finset_sum {X Y ι : Type*} (s : Finset ι)
    (B : ι → ℝ) (F : ι → Matrix X Y ℝ)
    (h : ∀ i ∈ s, HasFactorNorm (B i) (F i)) :
    HasFactorNorm (∑ i ∈ s, B i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasFactorNorm.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))


/-- Row-branch factorization glue: combining `F₀` (when `cond x = false`, bound `B₀`) and
`F₁` (when `cond x = true`, bound `B₁`) yields factorization bound `√(B₀ ^ 2 + B₁ ^ 2)`. -/
theorem HasFactorNorm.rowBranch {X Y : Type*}
    (cond : X → Bool) {F₀ F₁ : Matrix X Y ℝ} {B₀ B₁ : ℝ}
    (h₀ : HasFactorNorm B₀ F₀) (h₁ : HasFactorNorm B₁ F₁) :
    HasFactorNorm (Real.sqrt (B₀ ^ 2 + B₁ ^ 2))
      (Matrix.of fun x y => if cond x then F₁ x y else F₀ x y) := by
  rcases h₀ with ⟨hB₀, d₀, u₀, v₀, hu₀, hv₀, hinner₀⟩
  rcases h₁ with ⟨hB₁, d₁, u₁, v₁, hu₁, hv₁, hinner₁⟩
  refine ⟨Real.sqrt_nonneg _, d₀ + d₁,
    fun x => if cond x then appendVec 0 (u₁ x) else appendVec (u₀ x) 0,
    fun y => appendVec (v₀ y) (v₁ y), ?_, ?_, ?_⟩
  · intro x
    refine norm_le_of_sq_le zero_le_one ?_
    cases h : cond x
    · simp only [h, Bool.false_eq_true, ↓reduceIte, norm_sq_appendVec, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow]
      nlinarith [hu₀ x, norm_nonneg (u₀ x)]
    · simp only [h, ↓reduceIte, norm_sq_appendVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, one_pow]
      nlinarith [hu₁ x, norm_nonneg (u₁ x)]
  · intro y
    refine norm_le_of_sq_le (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (by positivity), norm_sq_appendVec]
    have h0 : ‖v₀ y‖ ^ 2 ≤ B₀ ^ 2 := by nlinarith [hv₀ y, norm_nonneg (v₀ y), hB₀]
    have h1 : ‖v₁ y‖ ^ 2 ≤ B₁ ^ 2 := by nlinarith [hv₁ y, norm_nonneg (v₁ y), hB₁]
    linarith
  · intro x y
    rw [Matrix.of_apply]
    cases h : cond x
    · simp only [h, Bool.false_eq_true, ↓reduceIte, inner_appendVec, inner_zero_left, add_zero]
      exact hinner₀ x y
    · simp only [h, ↓reduceIte, inner_appendVec, inner_zero_left, zero_add]
      exact hinner₁ x y

/-- Tensor (Kronecker) product of two Euclidean vectors in `Fin (d₁ * d₂)`. -/
private def kronVec {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ * d₂)) :=
  WithLp.toLp 2 (fun p : Fin (d₁ * d₂) =>
    a (finProdFinEquiv.symm p).1 * b (finProdFinEquiv.symm p).2)

private theorem norm_sq_kronVec {d₁ d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
    ‖kronVec a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change ∑ p : Fin (d₁ * d₂),
      ‖a (finProdFinEquiv.symm p).1 * b (finProdFinEquiv.symm p).2‖ ^ 2 =
    (∑ i : Fin d₁, ‖a i‖ ^ 2) * ∑ j : Fin d₂, ‖b j‖ ^ 2
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  sum_ring [Equiv.symm_apply_apply, norm_mul, mul_pow]

/-- Hadamard (entrywise) product of factorized matrices multiplies the factorization bounds. -/
theorem HasFactorNorm.hadamard {X Y : Type*} {B₁ B₂ : ℝ} {F₁ F₂ : Matrix X Y ℝ}
    (h₁ : HasFactorNorm B₁ F₁) (h₂ : HasFactorNorm B₂ F₂) :
    HasFactorNorm (B₁ * B₂) (Matrix.of fun x y => F₁ x y * F₂ x y) := by
  rcases h₁ with ⟨hB₁, d₁, u₁, v₁, hu₁, hv₁, hF₁⟩
  rcases h₂ with ⟨hB₂, d₂, u₂, v₂, hu₂, hv₂, hF₂⟩
  refine ⟨mul_nonneg hB₁ hB₂, d₁ * d₂,
    fun x => kronVec (u₁ x) (u₂ x), fun y => kronVec (v₁ y) (v₂ y), ?_, ?_, ?_⟩
  · intro x
    refine norm_le_of_sq_le zero_le_one ?_
    rw [norm_sq_kronVec]
    have h1 : ‖u₁ x‖ ^ 2 ≤ 1 := by nlinarith [hu₁ x, norm_nonneg (u₁ x)]
    have h2 : ‖u₂ x‖ ^ 2 ≤ 1 := by nlinarith [hu₂ x, norm_nonneg (u₂ x)]
    nlinarith [sq_nonneg ‖u₁ x‖, sq_nonneg ‖u₂ x‖]
  · intro y
    refine norm_le_of_sq_le (mul_nonneg hB₁ hB₂) ?_
    rw [norm_sq_kronVec, mul_pow]
    exact mul_le_mul (by nlinarith [hv₁ y, norm_nonneg (v₁ y)])
      (by nlinarith [hv₂ y, norm_nonneg (v₂ y)]) (sq_nonneg _) (sq_nonneg _)
  · intro x y
    rw [Matrix.of_apply, hF₁ x y, hF₂ x y, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    change (∑ i : Fin d₁, inner ℝ (u₁ x i) (v₁ y i)) *
        (∑ j : Fin d₂, inner ℝ (u₂ x j) (v₂ y j)) =
      ∑ p : Fin (d₁ * d₂),
        inner ℝ (u₁ x (finProdFinEquiv.symm p).1 * u₂ x (finProdFinEquiv.symm p).2)
          (v₁ y (finProdFinEquiv.symm p).1 * v₂ y (finProdFinEquiv.symm p).2)
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    sum_ring [Equiv.symm_apply_apply, RCLike.inner_apply, conj_trivial]

/-! ### Section 2: `gamma2Norm` -/

/-- The `γ₂` factorization norm of a finite real matrix `F`: infimum of all valid `HasFactorNorm`
bounds `B`. Finiteness of `X` and `Y` ensures that the feasible set is always nonempty
(`exists_hasFactorNorm`), avoiding Lean's `Real.sInf ∅ = 0` junk value on infinite matrices. -/
-- Finiteness restricts the public domain; `sInf` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def gamma2Norm {X Y : Type*} [Finite X] [Finite Y] (F : Matrix X Y ℝ) : ℝ :=
  sInf {B : ℝ | HasFactorNorm B F}

theorem gamma2Norm_nonneg {X Y : Type*} [Finite X] [Finite Y] (F : Matrix X Y ℝ) :
    0 ≤ gamma2Norm F :=
  Real.sInf_nonneg fun _ h => h.nonneg

theorem gamma2Norm_le {X Y : Type*} [Finite X] [Finite Y] {B : ℝ} {F : Matrix X Y ℝ}
    (h : HasFactorNorm B F) : gamma2Norm F ≤ B :=
  csInf_le ⟨0, fun _ h' => h'.nonneg⟩ h


/-- Scaling lower bound into `gamma2Norm F`: if every `B` with `HasFactorNorm B F` obeys
`a ≤ B * c`, then `a ≤ gamma2Norm F * c`. -/
theorem le_gamma2Norm_mul {X Y : Type*} [Finite X] [Finite Y] {a c : ℝ}
    (F : Matrix X Y ℝ) (h : ∀ B : ℝ, HasFactorNorm B F → a ≤ B * c) :
    a ≤ gamma2Norm F * c := by
  rcases le_or_gt 0 c with hc | hc
  · exact le_sInf_mul (S := {B : ℝ | HasFactorNorm B F}) (exists_hasFactorNorm F) hc h
  · rcases exists_hasFactorNorm F with ⟨B, hB⟩
    exact (h B hB).trans (mul_le_mul_of_nonpos_right (gamma2Norm_le hB) hc.le)

theorem le_gamma2Norm {X Y : Type*} [Finite X] [Finite Y] {C : ℝ} {F : Matrix X Y ℝ}
    (hC : ∀ B : ℝ, HasFactorNorm B F → C ≤ B) :
    C ≤ gamma2Norm F :=
  le_csInf (exists_hasFactorNorm F) hC

theorem gamma2Norm_zero {X Y : Type*} [Finite X] [Finite Y] :
    gamma2Norm (0 : Matrix X Y ℝ) = 0 :=
  le_antisymm (gamma2Norm_le HasFactorNorm.zero) (gamma2Norm_nonneg _)

theorem abs_apply_le_gamma2Norm {X Y : Type*} [Finite X] [Finite Y] {F : Matrix X Y ℝ}
    (x : X) (y : Y) : |F x y| ≤ gamma2Norm F :=
  le_gamma2Norm fun _ h => h.abs_apply_le x y

theorem gamma2Norm_neg {X Y : Type*} [Finite X] [Finite Y] (F : Matrix X Y ℝ) :
    gamma2Norm (-F) = gamma2Norm F := by
  have hset : {B : ℝ | HasFactorNorm B (-F)} = {B : ℝ | HasFactorNorm B F} := by
    ext B
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => by simpa only [neg_neg] using h.neg, HasFactorNorm.neg⟩
  simp only [gamma2Norm, hset]

theorem gamma2Norm_transpose {X Y : Type*} [Finite X] [Finite Y] (F : Matrix X Y ℝ) :
    gamma2Norm Fᵀ = gamma2Norm F := by
  have hset : {B : ℝ | HasFactorNorm B Fᵀ} = {B : ℝ | HasFactorNorm B F} := by
    ext B
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => by simpa only [Matrix.transpose_transpose] using h.transpose,
      HasFactorNorm.transpose⟩
  simp only [gamma2Norm, hset]

theorem gamma2Norm_smul {X Y : Type*} [Finite X] [Finite Y] (c : ℝ) (F : Matrix X Y ℝ) :
    gamma2Norm (c • F) = |c| * gamma2Norm F := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, gamma2Norm_zero, abs_zero, zero_mul]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hset : {B : ℝ | HasFactorNorm B (c • F)} =
        (|c| : ℝ) • {B : ℝ | HasFactorNorm B F} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
      constructor
      · intro h
        refine ⟨|c|⁻¹ * B, ?_, by field_simp [hc_pos.ne']⟩
        have h' := h.smul c⁻¹
        rw [inv_smul_smul₀ hc, abs_inv] at h'
        exact h'
      · rintro ⟨B', hB', rfl⟩
        exact hB'.smul c
    rw [gamma2Norm, hset, Real.sInf_smul_of_nonneg (abs_nonneg c) {B : ℝ | HasFactorNorm B F}]
    rfl

theorem gamma2Norm_add_le {X Y : Type*} [Finite X] [Finite Y] {F₁ F₂ : Matrix X Y ℝ} :
    gamma2Norm (F₁ + F₂) ≤ gamma2Norm F₁ + gamma2Norm F₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hne1 : ({B : ℝ | HasFactorNorm B F₁}).Nonempty := exists_hasFactorNorm F₁
  have hne2 : ({B : ℝ | HasFactorNorm B F₂}).Nonempty := exists_hasFactorNorm F₂
  rcases exists_lt_of_csInf_lt hne1 (by linarith : gamma2Norm F₁ < gamma2Norm F₁ + ε / 2) with
    ⟨B₁, hB₁, hB₁_lt⟩
  rcases exists_lt_of_csInf_lt hne2 (by linarith : gamma2Norm F₂ < gamma2Norm F₂ + ε / 2) with
    ⟨B₂, hB₂, hB₂_lt⟩
  calc gamma2Norm (F₁ + F₂)
      ≤ B₁ + B₂ := gamma2Norm_le (hB₁.add hB₂)
    _ ≤ gamma2Norm F₁ + gamma2Norm F₂ + ε := by linarith

theorem gamma2Norm_submatrix_le {X Y X' Y' : Type*} [Finite X] [Finite Y] [Finite X'] [Finite Y']
    {F : Matrix X Y ℝ} (g : X' → X) (k : Y' → Y) :
    gamma2Norm (F.submatrix g k) ≤ gamma2Norm F :=
  le_gamma2Norm fun _ h => gamma2Norm_le (h.submatrix g k)

theorem gamma2Norm_hadamard_le {X Y : Type*} [Finite X] [Finite Y] {F₁ F₂ : Matrix X Y ℝ} :
    gamma2Norm (Matrix.of fun x y => F₁ x y * F₂ x y) ≤ gamma2Norm F₁ * gamma2Norm F₂ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M := gamma2Norm F₁ + gamma2Norm F₂ + 1
  have hM_pos : 0 < M := by linarith [gamma2Norm_nonneg F₁, gamma2Norm_nonneg F₂]
  set δ := min 1 (ε / M)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hM_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδM : δ * M ≤ ε := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  have hne1 : ({B : ℝ | HasFactorNorm B F₁}).Nonempty := exists_hasFactorNorm F₁
  have hne2 : ({B : ℝ | HasFactorNorm B F₂}).Nonempty := exists_hasFactorNorm F₂
  rcases exists_lt_of_csInf_lt hne1 (by linarith : gamma2Norm F₁ < gamma2Norm F₁ + δ) with
    ⟨B₁, hB₁, hB₁_lt⟩
  rcases exists_lt_of_csInf_lt hne2 (by linarith : gamma2Norm F₂ < gamma2Norm F₂ + δ) with
    ⟨B₂, hB₂, hB₂_lt⟩
  have hmul : B₁ * B₂ ≤ (gamma2Norm F₁ + δ) * (gamma2Norm F₂ + δ) :=
    mul_le_mul hB₁_lt.le hB₂_lt.le hB₂.nonneg (by linarith [gamma2Norm_nonneg F₁])
  calc gamma2Norm (Matrix.of fun x y => F₁ x y * F₂ x y)
      ≤ B₁ * B₂ := gamma2Norm_le (hB₁.hadamard hB₂)
    _ ≤ (gamma2Norm F₁ + δ) * (gamma2Norm F₂ + δ) := hmul
    _ = gamma2Norm F₁ * gamma2Norm F₂ + δ * (gamma2Norm F₁ + gamma2Norm F₂ + δ) := by ring
    _ ≤ gamma2Norm F₁ * gamma2Norm F₂ + δ * M := by nlinarith
    _ ≤ gamma2Norm F₁ * gamma2Norm F₂ + ε := by linarith

theorem gamma2Norm_finset_sum_le {X Y ι : Type*} [Finite X] [Finite Y]
    (s : Finset ι) (F : ι → Matrix X Y ℝ) :
    gamma2Norm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, gamma2Norm (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, gamma2Norm_zero, le_rfl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact gamma2Norm_add_le.trans (add_le_add le_rfl ih)


/-! ### Section 3: Grothendieck–Discrepancy Inequality ([LinialShraibman2009]) -/

/-- The matrix cut norm of the distribution-weighted sign matrix
`M x y = (ν (x, y)).toReal * signMatrix ℝ f x y` equals the canonical communication discrepancy
`Cslib.Communication.discrepancy ν f`. -/
theorem cutNorm_weighted_signMatrix_eq_discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) :
    cutNorm (Matrix.of fun x y => (ν (x, y)).toReal * signMatrix ℝ f x y) =
      discrepancy ν f := by
  apply le_antisymm
  · rw [cutNorm_le_iff]
    intro S T
    simpa only [Matrix.of_apply, signMatrix_apply_eq_signVal] using abs_sum_le_discrepancy ν f S T
  · rcases exists_abs_sum_eq_discrepancy ν f with ⟨S, T, hST⟩
    rw [← hST]
    simpa only [Matrix.of_apply, signMatrix_apply_eq_signVal] using abs_sum_le_cutNorm
      (Matrix.of fun x y => (ν (x, y)).toReal * signMatrix ℝ f x y) S T

/-- Grothendieck cut-norm inner-product bound for a factorized matrix `F`:
`|∑ x, ∑ y, A x y * F x y| ≤ 4 * krivineConstant * B * cutNorm A`. -/
private theorem abs_sum_mul_le_four_mul_krivineConstant_cutNorm {X Y : Type*}
    [Fintype X] [Fintype Y] {B : ℝ} {F : Matrix X Y ℝ} (A : Matrix X Y ℝ)
    (hF : HasFactorNorm B F) :
    |∑ x : X, ∑ y : Y, A x y * F x y| ≤ 4 * krivineConstant * B * cutNorm A := by
  rcases hF with ⟨hB0, d, u, v, hu, hv, hinner⟩
  rcases eq_or_lt_of_le hB0 with rfl | hBpos
  · have hzero : ∑ x : X, ∑ y : Y, A x y * F x y = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have hv0 : v y = 0 := norm_le_zero_iff.mp (hv y)
      rw [hinner x y, hv0, inner_zero_right, mul_zero]
    simp only [hzero, abs_zero, mul_zero, zero_mul, le_rfl]
  · let v' : Y → EuclideanSpace ℝ (Fin d) := fun y => B⁻¹ • v y
    have hv' : ∀ y : Y, ‖v' y‖ ≤ 1 := fun y => by
      dsimp only [v']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBpos)]
      calc B⁻¹ * ‖v y‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hv y) (inv_nonneg.mpr hB0)
        _ = 1 := inv_mul_cancel₀ hBpos.ne'
    have hscale : ∑ x : X, ∑ y : Y, A x y * F x y =
        B * ∑ x : X, ∑ y : Y, A x y * @inner ℝ _ _ (u x) (v' y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hvy : v y = B • v' y := by
        dsimp only [v']
        rw [smul_smul, mul_inv_cancel₀ hBpos.ne', one_smul]
      rw [hinner x y, hvy, inner_smul_right]
      ring
    rw [hscale, abs_mul, abs_of_pos hBpos]
    calc B * |∑ x : X, ∑ y : Y, A x y * @inner ℝ _ _ (u x) (v' y)|
        ≤ B * (4 * krivineConstant * cutNorm A) :=
          mul_le_mul_of_nonneg_left
            (abs_sum_inner_le_four_mul_krivineConstant_cutNorm A u v' hu hv') hB0
      _ = 4 * krivineConstant * B * cutNorm A := by ring

/-- **Grothendieck–Discrepancy Inequality** (following [LinialShraibman2009]; here
`4 * Cslib.ForMathlib.Matrix.krivineConstant` combines Krivine's constant [Krivine1979] with
Alon–Naor's factor-4 cut-norm bound [AlonNaor2006] via
`Cslib.ForMathlib.Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm`):
if `HasFactorNorm B F` and `F` achieves margin `α` on `f`
(`∀ x y, α ≤ F x y * signMatrix ℝ f x y`), then for every distribution `ν : PMF (X × Y)`,
`α ≤ 4 * krivineConstant * B * discrepancy ν f`. -/
theorem margin_le_four_mul_krivineConstant_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (F : Matrix X Y ℝ) (B α : ℝ)
    (hF : HasFactorNorm B F)
    (hmargin : ∀ x y, α ≤ F x y * signMatrix ℝ f x y) :
    α ≤ 4 * krivineConstant * B * discrepancy ν f := by
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let A : Matrix X Y ℝ := Matrix.of fun x y => (ν (x, y)).toReal * signMatrix ℝ f x y
  have hsum_le : α ≤ ∑ x : X, ∑ y : Y, A x y * F x y := by
    rw [← Fintype.sum_prod_type']
    refine (Cslib.Probability.PMF.le_sum_toReal_mul_of_support ν fun p _ =>
      hmargin p.1 p.2).trans_eq (Finset.sum_congr rfl fun p _ => ?_)
    simp only [A, Matrix.of_apply]
    ring
  calc α ≤ ∑ x : X, ∑ y : Y, A x y * F x y := hsum_le
    _ ≤ |∑ x : X, ∑ y : Y, A x y * F x y| := le_abs_self _
    _ ≤ 4 * krivineConstant * B * cutNorm A :=
        abs_sum_mul_le_four_mul_krivineConstant_cutNorm A hF
    _ = 4 * krivineConstant * B * discrepancy ν f := by
        rw [cutNorm_weighted_signMatrix_eq_discrepancy ν f]

/-- Infimum form of Linial–Shraibman in terms of `gamma2Norm F`. -/
theorem margin_le_four_mul_krivineConstant_mul_gamma2Norm_mul_discrepancy
    {X Y : Type*} [Finite X] [Finite Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (F : Matrix X Y ℝ) (α : ℝ)
    (hmargin : ∀ x y, α ≤ F x y * signMatrix ℝ f x y) :
    α ≤ 4 * krivineConstant * gamma2Norm F * discrepancy ν f := by
  calc α ≤ gamma2Norm F * (4 * krivineConstant * discrepancy ν f) :=
        le_gamma2Norm_mul F fun B hB =>
          (margin_le_four_mul_krivineConstant_mul_discrepancy ν f F B α hB hmargin).trans_eq
            (by ring)
    _ = 4 * krivineConstant * gamma2Norm F * discrepancy ν f := by ring

/-! ### Section 4: Division-Free Bilinear and `L2Operator` Spectral Lower Bounds -/

/-- Sum of squared coordinate `ℓ²` norms equals the sum of squared vector norms. -/
private theorem sum_sq_sqrt_sum_ofLp_sq {X : Type*} [Fintype X] {d : ℕ}
    (u : X → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, (Real.sqrt (∑ x : X, (u x).ofLp k ^ 2)) ^ 2 = ∑ x : X, ‖u x‖ ^ 2 := by
  calc ∑ k : Fin d, (Real.sqrt (∑ x : X, (u x).ofLp k ^ 2)) ^ 2
      = ∑ k : Fin d, ∑ x : X, (u x).ofLp k ^ 2 :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ x : X, ∑ k : Fin d, (u x).ofLp k ^ 2 := Finset.sum_comm
    _ = ∑ x : X, ‖u x‖ ^ 2 := Finset.sum_congr rfl fun x _ => by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]

/-- **Division-free bilinear spectral factorization bound**: if `HasFactorNorm B F` and `M`
satisfies the bilinear spectral bound with constant `lam ≥ 0`, then
`|∑ x, ∑ y, F x y * M x y| ≤ B * √(|X| * |Y|) * lam`.
Valid uniformly at `0`, `Empty`, `d = 0`, and `B = 0`. -/
theorem HasFactorNorm.abs_sum_mul_le_of_bilinear
    {X Y : Type*} [Fintype X] [Fintype Y]
    {B lam : ℝ} {F M : Matrix X Y ℝ}
    (hF : HasFactorNorm B F) (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x : X, ∑ y : Y, p x * M x y * q y| ≤
        lam * Real.sqrt (∑ x : X, p x ^ 2) * Real.sqrt (∑ y : Y, q y ^ 2)) :
    |∑ x : X, ∑ y : Y, F x y * M x y| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * lam := by
  rcases hF with ⟨hB0, d, u, v, hu, hv, hinner⟩
  have hdecomp : ∑ x : X, ∑ y : Y, F x y * M x y =
      ∑ k : Fin d, ∑ x : X, ∑ y : Y, (u x).ofLp k * M x y * (v y).ofLp k := by
    sum_ring [hinner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hspec_sum :
      ∑ k : Fin d, |∑ x : X, ∑ y : Y, (u x).ofLp k * M x y * (v y).ofLp k| ≤
        lam * ∑ k : Fin d,
          Real.sqrt (∑ x : X, (u x).ofLp k ^ 2) * Real.sqrt (∑ y : Y, (v y).ofLp k ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [hspec (fun x => (u x).ofLp k) (fun y => (v y).ofLp k)]
  have hu_sum : ∑ k : Fin d, (Real.sqrt (∑ x : X, (u x).ofLp k ^ 2)) ^ 2 ≤
      (Fintype.card X : ℝ) := by
    rw [sum_sq_sqrt_sum_ofLp_sq]
    calc ∑ x : X, ‖u x‖ ^ 2 ≤ ∑ _x : X, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hu x, norm_nonneg (u x)]
      _ = (Fintype.card X : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hv_sum : ∑ k : Fin d, (Real.sqrt (∑ y : Y, (v y).ofLp k ^ 2)) ^ 2 ≤
      (Fintype.card Y : ℝ) * B ^ 2 := by
    rw [sum_sq_sqrt_sum_ofLp_sq]
    calc ∑ y : Y, ‖v y‖ ^ 2 ≤ ∑ _y : Y, B ^ 2 :=
          Finset.sum_le_sum fun y _ => by nlinarith [hv y, norm_nonneg (v y)]
      _ = (Fintype.card Y : ℝ) * B ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsqrt_prod :
      Real.sqrt (∑ k : Fin d, (Real.sqrt (∑ x : X, (u x).ofLp k ^ 2)) ^ 2) *
        Real.sqrt (∑ k : Fin d, (Real.sqrt (∑ y : Y, (v y).ofLp k ^ 2)) ^ 2) ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hmul := mul_le_mul (Real.sqrt_le_sqrt hu_sum) (Real.sqrt_le_sqrt hv_sum)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrhs : Real.sqrt (Fintype.card X : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * B ^ 2) =
        B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB0, Real.sqrt_mul (Nat.cast_nonneg _)]
      ring
    linarith
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun k : Fin d => Real.sqrt (∑ x : X, (u x).ofLp k ^ 2))
    (fun k : Fin d => Real.sqrt (∑ y : Y, (v y).ofLp k ^ 2))
  rw [hdecomp]
  calc |∑ k : Fin d, ∑ x : X, ∑ y : Y, (u x).ofLp k * M x y * (v y).ofLp k|
      ≤ ∑ k : Fin d, |∑ x : X, ∑ y : Y, (u x).ofLp k * M x y * (v y).ofLp k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ lam * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
        hspec_sum.trans (mul_le_mul_of_nonneg_left (hcs.trans hsqrt_prod) hlam)
    _ = B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * lam := by ring

/-- **Division-free bilinear margin spectral lower bound**:
if `HasFactorNorm B F`, `∀ x y, α ≤ F x y * M x y`, and `M` satisfies the bilinear
spectral bound with constant `lam ≥ 0`, then `α * √(|X| * |Y|) ≤ B * lam`. -/
theorem HasFactorNorm.mul_sqrt_card_le_of_bilinear
    {X Y : Type*} [Fintype X] [Fintype Y]
    {B α lam : ℝ} {F M : Matrix X Y ℝ}
    (hF : HasFactorNorm B F) (hlam : 0 ≤ lam)
    (hspec : ∀ (p : X → ℝ) (q : Y → ℝ),
      |∑ x : X, ∑ y : Y, p x * M x y * q y| ≤
        lam * Real.sqrt (∑ x : X, p x ^ 2) * Real.sqrt (∑ y : Y, q y ^ 2))
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * M x y) :
    α * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ B * lam := by
  by_cases hα : 0 ≤ α
  · have hN_nonneg : (0 : ℝ) ≤ (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hN0 : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) = 0
    · rw [hN0, Real.sqrt_zero, mul_zero]
      exact mul_nonneg hF.nonneg hlam
    · have hsqrt_pos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne hN_nonneg (Ne.symm hN0))
      have hlower :
          α * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
            |∑ x : X, ∑ y : Y, F x y * M x y| := by
        calc α * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
            = ∑ _x : X, ∑ _y : Y, α := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
          _ ≤ ∑ x : X, ∑ y : Y, F x y * M x y :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hmargin x y
          _ ≤ |∑ x : X, ∑ y : Y, F x y * M x y| := le_abs_self _
      have hupper := hF.abs_sum_mul_le_of_bilinear hlam hspec
      have hsq := Real.mul_self_sqrt hN_nonneg
      exact le_of_mul_le_mul_right (by nlinarith [hlower, hupper, hsq, hα]) hsqrt_pos
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hα) (Real.sqrt_nonneg _)).trans
      (mul_nonneg hF.nonneg hlam)


/-- Uniform `ε`-approximation to `signMatrix ℝ f` implies margin at least `1 - ε`. -/
theorem one_sub_le_mul_signMatrix_of_abs_sub_le
    {X Y : Type*} {ε : ℝ} {f : X → Y → Bool} {F : Matrix X Y ℝ}
    (happrox : ∀ (x : X) (y : Y), |F x y - signMatrix ℝ f x y| ≤ ε)
    (x : X) (y : Y) :
    1 - ε ≤ F x y * signMatrix ℝ f x y := by
  have h := happrox x y
  rw [signMatrix_apply] at h ⊢
  cases hf : f x y
  · rw [hf, abs_le] at h
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h ⊢
    linarith
  · rw [hf, abs_le] at h
    simp only [↓reduceIte, mul_neg, mul_one] at h ⊢
    linarith

/-- **Division-free spectral factorization bound (`L2Operator` norm)**:
`|∑ x, ∑ y, F x y * M x y| ≤ B * √(|X| * |Y|) * ‖M‖`.
Valid uniformly at `0`, `Empty`, `d = 0`, and `B = 0`. -/
theorem HasFactorNorm.abs_sum_mul_le_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {B : ℝ} {F M : Matrix X Y ℝ}
    (hF : HasFactorNorm B F) :
    |∑ x : X, ∑ y : Y, F x y * M x y| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * ‖M‖ :=
  hF.abs_sum_mul_le_of_bilinear (norm_nonneg M) (Matrix.abs_sum_mul_le_l2_opNorm M)

/-- **Division-free margin spectral lower bound (`L2Operator` norm)**:
`HasFactorNorm B F → (∀ x y, α ≤ F x y * M x y) → α * √(|X| * |Y|) ≤ B * ‖M‖`. -/
theorem HasFactorNorm.mul_sqrt_card_le_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {B α : ℝ} {F M : Matrix X Y ℝ}
    (hF : HasFactorNorm B F)
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * M x y) :
    α * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ B * ‖M‖ :=
  hF.mul_sqrt_card_le_of_bilinear (norm_nonneg M) (Matrix.abs_sum_mul_le_l2_opNorm M) hmargin

/-- `gamma2Norm` margin spectral lower bound (`L2Operator` norm):
`α * √(|X| * |Y|) ≤ gamma2Norm F * ‖M‖`. -/
theorem mul_sqrt_card_le_gamma2Norm_mul_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {α : ℝ} (F M : Matrix X Y ℝ)
    (hmargin : ∀ (x : X) (y : Y), α ≤ F x y * M x y) :
    α * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ gamma2Norm F * ‖M‖ :=
  le_gamma2Norm_mul F fun _ hB => hB.mul_sqrt_card_le_l2_opNorm hmargin

/-- `gamma2Norm` `L2Operator` spectral lower bound for `ε`-approximating matrices:
`(1 - ε) * √(|X| * |Y|) ≤ gamma2Norm F * ‖signMatrix ℝ f‖`. -/
theorem approx_mul_sqrt_card_le_gamma2Norm_mul_l2_opNorm
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {ε : ℝ} (f : X → Y → Bool) (F : Matrix X Y ℝ)
    (happrox : ∀ (x : X) (y : Y), |F x y - signMatrix ℝ f x y| ≤ ε) :
    (1 - ε) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      gamma2Norm F * ‖signMatrix ℝ f‖ :=
  mul_sqrt_card_le_gamma2Norm_mul_l2_opNorm F (signMatrix ℝ f)
    (one_sub_le_mul_signMatrix_of_abs_sub_le happrox)

/-! ### Section 5: Hadamard, Inner Product (`IP_n`), and Quadratic-Form Cut-Rank Bounds -/

/-- Every real Hadamard matrix `H : Matrix X X ℝ` has `L2Operator` norm at most `√|X|`. -/
theorem l2_opNorm_le_sqrt_card_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {H : Matrix X X ℝ} (hH : H.IsHadamard) :
    ‖H‖ ≤ Real.sqrt (Fintype.card X : ℝ) := by
  have hsq : ‖H‖ * ‖H‖ = ‖H.conjTranspose * H‖ := (Matrix.l2_opNorm_conjTranspose_mul_self H).symm
  rw [hH.conjTranspose_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at hsq
  have h1 : ‖(1 : Matrix X X ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hx : (Matrix.toEuclideanLin (1 : Matrix X X ℝ)) x = x := by
      ext i
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec]
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', hx, one_mul]
  have hle : ‖H‖ ^ 2 ≤ (Real.sqrt (Fintype.card X : ℝ)) ^ 2 := by
    rw [sq, hsq, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc (Fintype.card X : ℝ) * ‖(1 : Matrix X X ℝ)‖
        ≤ (Fintype.card X : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (Fintype.card X : ℝ) := mul_one _
  nlinarith [norm_nonneg H, Real.sqrt_nonneg (Fintype.card X : ℝ)]

/-- One-sided factorization-norm lower bound against any real Hadamard matrix `H`:
`α * √|X| ≤ B`. -/
theorem HasFactorNorm.mul_sqrt_card_le_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {B α : ℝ} {F H : Matrix X X ℝ}
    (hH : H.IsHadamard) (hF : HasFactorNorm B F)
    (hmargin : ∀ (x y : X), α ≤ F x y * H x y) :
    α * Real.sqrt (Fintype.card X : ℝ) ≤ B := by
  by_cases hX0 : Fintype.card X = 0
  · rw [hX0, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact hF.nonneg
  · have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card X : ℝ) := Real.sqrt_pos.mpr hXpos
    have hspec := hF.mul_sqrt_card_le_l2_opNorm hmargin
    rw [Real.sqrt_mul_self hXpos.le] at hspec
    have hmul : (α * Real.sqrt (Fintype.card X : ℝ)) * Real.sqrt (Fintype.card X : ℝ) ≤
        B * Real.sqrt (Fintype.card X : ℝ) := by
      calc (α * Real.sqrt (Fintype.card X : ℝ)) * Real.sqrt (Fintype.card X : ℝ)
          = α * (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ)) := by ring
        _ = α * (Fintype.card X : ℝ) := by rw [Real.mul_self_sqrt hXpos.le]
        _ ≤ B * ‖H‖ := hspec
        _ ≤ B * Real.sqrt (Fintype.card X : ℝ) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_le_sqrt_card_of_isHadamard hH) hF.nonneg
    exact le_of_mul_le_mul_right hmul hsqrt_pos

/-- One-sided `gamma2Norm` lower bound against any real Hadamard matrix `H`:
`α * √|X| ≤ gamma2Norm F`. -/
theorem mul_sqrt_card_le_gamma2Norm_of_isHadamard {X : Type*} [Fintype X] [DecidableEq X]
    {α : ℝ} (F : Matrix X X ℝ) {H : Matrix X X ℝ}
    (hH : H.IsHadamard) (hmargin : ∀ (x y : X), α ≤ F x y * H x y) :
    α * Real.sqrt (Fintype.card X : ℝ) ≤ gamma2Norm F :=
  le_csInf (exists_hasFactorNorm F) fun _ hB => hB.mul_sqrt_card_le_of_isHadamard hH hmargin


/-- One-sided factorization-norm lower bound for canonical mod-2 inner product `IP_n`
(`dotProduct`): `α * √(2 ^ |ι|) ≤ B`. -/
theorem HasFactorNorm.mul_sqrt_two_pow_le_of_dotProduct {ι : Type*} [Fintype ι]
    {B α : ℝ} {F : Matrix (ι → Bool) (ι → Bool) ℝ}
    (hF : HasFactorNorm B F)
    (hmargin : ∀ (x y : ι → Bool), α ≤ F x y * signMatrix ℝ (fun a b => a ⬝ᵥ b) x y) :
    α * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ B := by
  classical
  have h := hF.mul_sqrt_card_le_of_isHadamard (isHadamard_signMatrix_dotProduct (ι := ι) ℝ) hmargin
  have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  rwa [hcard] at h

/-- One-sided `gamma2Norm` lower bound for canonical mod-2 inner product `IP_n`:
`α * √(2 ^ |ι|) ≤ gamma2Norm F`. -/
theorem mul_sqrt_two_pow_le_gamma2Norm_of_dotProduct {ι : Type*} [Fintype ι]
    {α : ℝ} (F : Matrix (ι → Bool) (ι → Bool) ℝ)
    (hmargin : ∀ (x y : ι → Bool), α ≤ F x y * signMatrix ℝ (fun a b => a ⬝ᵥ b) x y) :
    α * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ gamma2Norm F :=
  le_csInf (exists_hasFactorNorm F) fun _ hB => hB.mul_sqrt_two_pow_le_of_dotProduct hmargin


/-- `ε`-approximation `gamma2Norm` lower bound for canonical mod-2 inner product `IP_n`:
`(1 - ε) * √(2 ^ |ι|) ≤ gamma2Norm F`. -/
theorem approx_mul_sqrt_two_pow_le_gamma2Norm_dotProduct {ι : Type*} [Fintype ι]
    {ε : ℝ} (F : Matrix (ι → Bool) (ι → Bool) ℝ)
    (happrox : ∀ (x y : ι → Bool), |F x y - signMatrix ℝ (fun a b => a ⬝ᵥ b) x y| ≤ ε) :
    (1 - ε) * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤ gamma2Norm F :=
  mul_sqrt_two_pow_le_gamma2Norm_of_dotProduct F
    (one_sub_le_mul_signMatrix_of_abs_sub_le happrox)


open scoped Classical in
/-- One-sided factorization-norm lower bound for a `GF(2)` quadratic form `BitString.quadForm Q`
across an arbitrary cut `(X, Xᶜ)`: `α * √(2 ^ (Q + Qᵀ).cutRank X) ≤ B`. -/
theorem HasFactorNorm.mul_sqrt_two_pow_cutRank_le_of_quadForm {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    {B α : ℝ} {F : Matrix (↥X → Bool) (↥Xᶜ → Bool) ℝ}
    (hF : HasFactorNorm B F)
    (hmargin : ∀ (a : ↥X → Bool) (b : ↥Xᶜ → Bool),
      α ≤ F a b * signMatrix ℝ (fun a' b' =>
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm (a', b'))) a b) :
    α * Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) ≤ B := by
  have hspec := hF.mul_sqrt_card_le_of_bilinear
    (Real.sqrt_nonneg _) (abs_sum_mul_signMatrix_quadForm_le Q X) hmargin
  have hcard_prod :
      (Fintype.card (↥X → Bool) : ℝ) * (Fintype.card (↥Xᶜ → Bool) : ℝ) =
        (2 : ℝ) ^ Fintype.card ι := by
    have hcongr :
        Fintype.card ((↥X → Bool) × (↥Xᶜ → Bool)) = Fintype.card (ι → Bool) :=
      Fintype.card_congr (Equiv.piEquivPiSubtypeProd (fun x => x ∈ X) fun _ => Bool).symm
    have heq : Fintype.card (↥X → Bool) * Fintype.card (↥Xᶜ → Bool) = 2 ^ Fintype.card ι := by
      rw [← Fintype.card_prod, hcongr, Fintype.card_fun, Fintype.card_bool]
    exact_mod_cast heq
  rw [hcard_prod, Real.sqrt_div (by positivity)] at hspec
  have hsqrt_n_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ Fintype.card ι) := by positivity
  have hsqrt_r_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) := by positivity
  have hmul :
      (α * Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) ≤
        B * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) := by
    have h1 := mul_le_mul_of_nonneg_right hspec hsqrt_r_pos.le
    have hcancel :
        B * (Real.sqrt ((2 : ℝ) ^ Fintype.card ι) /
            Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) *
          Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) =
        B * Real.sqrt ((2 : ℝ) ^ Fintype.card ι) := by
      rw [mul_assoc, div_mul_cancel₀ _ hsqrt_r_pos.ne']
    linarith
  exact le_of_mul_le_mul_right hmul hsqrt_n_pos


end

end Cslib.Communication
