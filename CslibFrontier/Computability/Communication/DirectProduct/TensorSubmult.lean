/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.DirectProduct.Gamma2Dual
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Computability.Communication.FactorizationNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor-Product Multiplicativity of `γ₂` and `γ₂*`

Proves Kronecker-product submultiplicativity for `HasFactorNorm` and `gamma2Norm`, exact
Kronecker-product multiplicativity `gamma2Dual (W₁ ⊗ₖ W₂) = gamma2Dual W₁ * gamma2Dual W₂` and
`gamma2Norm (A ⊗ₖ B) = gamma2Norm A * gamma2Norm B` ([LeeShraibmanSpalek2008]), and `k`-fold
tensor-power multiplicativity for `tensorProdMat` and `tensorPow`.
-/

public section

namespace Cslib.Communication

open Finset Matrix
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator Kronecker

/-- Real-analysis limit helper: if `x ≤ y + ε * a + ε ^ 2 * b` for all `ε > 0` with `a, b ≥ 0`,
then `x ≤ y`. -/
private theorem le_of_forall_pos_le_add_quad {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * a + ε ^ 2 * b) : x ≤ y := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hK : 0 < a + b + 1 := by linarith
  let ε := min 1 (δ / (a + b + 1))
  have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hδ hK)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : ε * (a + b + 1) ≤ δ := (le_div_iff₀ hK).mp (min_le_right _ _)
  have h1 := h ε hε0
  have hsq : ε ^ 2 * b ≤ ε * b := mul_le_mul_of_nonneg_right (by nlinarith) hb
  nlinarith

/-- Real-analysis product-limit helper: if `c ≤ t₁ * t₂` for all `t₁ > a` and `t₂ > b` with
`a, b ≥ 0`, then `c ≤ a * b`. -/
private theorem le_mul_of_forall_lt_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t₁ t₂ : ℝ, a < t₁ → b < t₂ → c ≤ t₁ * t₂) : c ≤ a * b := by
  refine le_of_forall_pos_le_add_quad (add_nonneg ha hb) zero_le_one fun ε hε => ?_
  have h1 := h (a + ε) (b + ε) (by linarith) (by linarith)
  linarith

/-- Real-analysis lower product-limit helper: if `t₁ * t₂ ≤ c` for all `0 < t₁ < a` and
`0 < t₂ < b` with `a, b, c ≥ 0`, then `a * b ≤ c`. -/
private theorem mul_le_of_forall_lt_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < a → 0 < t₂ → t₂ < b → t₁ * t₂ ≤ c) : a * b ≤ c := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa using hc
  rcases hb.eq_or_lt with rfl | hb_pos
  · simpa using hc
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M := a + b + 1
  have hM : 0 < M := by linarith
  set δ := min (min (a / 2) (b / 2)) (ε / M)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hM)
  have hδa : δ ≤ a / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδM : δ * M ≤ ε := (le_div_iff₀ hM).mp (min_le_right _ _)
  have h1 := h (a - δ) (b - δ) (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith [sq_nonneg δ]

/-- Norm of the flattened Kronecker product of two Euclidean vectors. -/
private theorem norm_vecTensor_le {d₁ d₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂))
    {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hu : ‖u‖ ≤ R₁) (hv : ‖v‖ ≤ R₂) :
    ‖(WithLp.toLp 2 fun k : Fin (d₁ * d₂) =>
        u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2 :
      EuclideanSpace ℝ (Fin (d₁ * d₂)))‖ ≤ R₁ * R₂ := by
  have hsq : ‖(WithLp.toLp 2 fun k : Fin (d₁ * d₂) =>
      u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2 :
      EuclideanSpace ℝ (Fin (d₁ * d₂)))‖ ^ 2 ≤ (R₁ * R₂) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hrew : ∑ k : Fin (d₁ * d₂),
        (u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2) ^ 2 =
        (∑ i : Fin d₁, u.ofLp i ^ 2) * (∑ j : Fin d₂, v.ofLp j ^ 2) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      sum_ring [Equiv.symm_apply_apply]
    change ∑ k : Fin (d₁ * d₂),
        (u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2) ^ 2 ≤ (R₁ * R₂) ^ 2
    rw [hrew, ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2)
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (sq_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 fun k : Fin (d₁ * d₂) =>
      u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2 :
      EuclideanSpace ℝ (Fin (d₁ * d₂))), mul_nonneg hR₁ hR₂]

/-- `HasFactorNorm` is submultiplicative under the Kronecker product `A ⊗ₖ B`. -/
theorem HasFactorNorm.kronecker {X₁ Y₁ X₂ Y₂ : Type*} {B₁ B₂ : ℝ}
    {A : Matrix X₁ Y₁ ℝ} {B : Matrix X₂ Y₂ ℝ}
    (hA : HasFactorNorm B₁ A) (hB : HasFactorNorm B₂ B) :
    HasFactorNorm (B₁ * B₂) (A ⊗ₖ B) := by
  rcases hA with ⟨hB₁, d₁, u₁, v₁, hu₁, hv₁, hA_eq⟩
  rcases hB with ⟨hB₂, d₂, u₂, v₂, hu₂, hv₂, hB_eq⟩
  let u : X₁ × X₂ → EuclideanSpace ℝ (Fin (d₁ * d₂)) := fun x =>
    WithLp.toLp 2 fun k =>
      (u₁ x.1).ofLp (finProdFinEquiv.symm k).1 * (u₂ x.2).ofLp (finProdFinEquiv.symm k).2
  let v : Y₁ × Y₂ → EuclideanSpace ℝ (Fin (d₁ * d₂)) := fun y =>
    WithLp.toLp 2 fun k =>
      (v₁ y.1).ofLp (finProdFinEquiv.symm k).1 * (v₂ y.2).ofLp (finProdFinEquiv.symm k).2
  refine ⟨mul_nonneg hB₁ hB₂, d₁ * d₂, u, v,
    fun x => by
      simpa [u] using norm_vecTensor_le (u₁ x.1) (u₂ x.2) zero_le_one zero_le_one
        (hu₁ x.1) (hu₂ x.2),
    fun y => norm_vecTensor_le (v₁ y.1) (v₂ y.2) hB₁ hB₂ (hv₁ y.1) (hv₂ y.2),
    fun x y => ?_⟩
  rw [Matrix.kroneckerMap_apply, hA_eq x.1 y.1, hB_eq x.2 y.2,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, dotProduct,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  sum_ring [u, v, Equiv.symm_apply_apply, star_trivial]

/-- Submultiplicativity of `gamma2Norm` under the Kronecker product:
`gamma2Norm (A ⊗ₖ B) ≤ gamma2Norm A * gamma2Norm B`. -/
theorem gamma2Norm_kronecker_le {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (A : Matrix X₁ Y₁ ℝ) (B : Matrix X₂ Y₂ ℝ) :
    gamma2Norm (A ⊗ₖ B) ≤ gamma2Norm A * gamma2Norm B := by
  refine le_mul_of_forall_lt_mul (gamma2Norm_nonneg A) (gamma2Norm_nonneg B) fun t₁ t₂ ht₁ ht₂ => ?_
  rcases exists_lt_of_csInf_lt
      (show {B₁ : ℝ | HasFactorNorm B₁ A}.Nonempty from exists_hasFactorNorm A) ht₁ with
    ⟨B₁, hB₁, hB₁_lt⟩
  rcases exists_lt_of_csInf_lt
      (show {B₂ : ℝ | HasFactorNorm B₂ B}.Nonempty from exists_hasFactorNorm B) ht₂ with
    ⟨B₂, hB₂, hB₂_lt⟩
  exact (gamma2Norm_le (hB₁.kronecker hB₂)).trans
    (mul_le_mul hB₁_lt.le hB₂_lt.le hB₂.nonneg (le_trans (gamma2Norm_nonneg A) ht₁.le))

/-- Frobenius inner product factors over the Kronecker product:
`⟨A₁ ⊗ₖ A₂, B₁ ⊗ₖ B₂⟩ = ⟨A₁, B₁⟩ * ⟨A₂, B₂⟩`. -/
private theorem sum_kronecker_mul {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (A₁ : Matrix X₁ Y₁ ℝ) (A₂ : Matrix X₂ Y₂ ℝ)
    (B₁ : Matrix X₁ Y₁ ℝ) (B₂ : Matrix X₂ Y₂ ℝ) :
    ∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂, (A₁ ⊗ₖ A₂) x y * (B₁ ⊗ₖ B₂) x y =
      (∑ x₁ : X₁, ∑ y₁ : Y₁, A₁ x₁ y₁ * B₁ x₁ y₁) *
        (∑ x₂ : X₂, ∑ y₂ : Y₂, A₂ x₂ y₂ * B₂ x₂ y₂) := by
  simp only [Fintype.sum_prod_type]
  sum_ring [Matrix.kroneckerMap_apply]

/-- `gamma2Dual` is supermultiplicative under the Kronecker product:
`gamma2Dual W₁ * gamma2Dual W₂ ≤ gamma2Dual (W₁ ⊗ₖ W₂)`. -/
private theorem gamma2Dual_mul_le_gamma2Dual_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) :
    gamma2Dual W₁ * gamma2Dual W₂ ≤ gamma2Dual (W₁ ⊗ₖ W₂) := by
  refine mul_le_of_forall_lt_mul (gamma2Dual_nonneg W₁) (gamma2Dual_nonneg W₂)
    (gamma2Dual_nonneg _) fun t₁ t₂ ht₁0 ht₁ ht₂0 ht₂ => ?_
  have hne₁ : {r : ℝ | ∃ F : Matrix X₁ Y₁ ℝ, HasFactorNorm 1 F ∧
      r = |∑ x : X₁, ∑ y : Y₁, W₁ x y * F x y|}.Nonempty :=
    ⟨0, 0, HasFactorNorm.zero.mono zero_le_one, by simp⟩
  have hne₂ : {r : ℝ | ∃ F : Matrix X₂ Y₂ ℝ, HasFactorNorm 1 F ∧
      r = |∑ x : X₂, ∑ y : Y₂, W₂ x y * F x y|}.Nonempty :=
    ⟨0, 0, HasFactorNorm.zero.mono zero_le_one, by simp⟩
  obtain ⟨_, ⟨F₁, hF₁, rfl⟩, hr₁⟩ := exists_lt_of_lt_csSup hne₁ ht₁
  obtain ⟨_, ⟨F₂, hF₂, rfl⟩, hr₂⟩ := exists_lt_of_lt_csSup hne₂ ht₂
  have hkr : HasFactorNorm 1 (F₁ ⊗ₖ F₂) := by simpa using hF₁.kronecker hF₂
  have hle := abs_sum_mul_le_gamma2Dual (W₁ ⊗ₖ W₂) hkr
  rw [sum_kronecker_mul W₁ W₂ F₁ F₂, abs_mul] at hle
  exact (mul_le_mul hr₁.le hr₂.le ht₂0.le (abs_nonneg _)).trans hle

private theorem sum_mul_div_sqrt_add_le {ι : Type*} [Fintype ι] (p v : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) {ε : ℝ} (hε : 0 < ε) :
    ∑ i : ι, p i * (v i / Real.sqrt (p i + ε)) ^ 2 ≤ ∑ i : ι, v i ^ 2 := by
  refine sum_le_sum fun i _ => ?_
  have hden : 0 < p i + ε := by linarith [hp0 i]
  rw [div_pow, Real.sq_sqrt hden.le]
  calc p i * (v i ^ 2 / (p i + ε))
      ≤ (p i + ε) * (v i ^ 2 / (p i + ε)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) hden.le)
    _ = v i ^ 2 := mul_div_cancel₀ _ hden.ne'

/-- Helper: any PSD block witness `fromBlocks (diagonal p) (-W) (-Wᵀ) (diagonal q) ≽ 0` yields for
every `ε > 0` a rescaled real contraction `C` (`‖C‖ ≤ 1`) with `W = diag(√(p+ε)) C diag(√(q+ε))`. -/
private theorem posSemidef_to_contraction {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (W : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ y, 0 ≤ q y)
    (hpsd : (Matrix.fromBlocks (Matrix.diagonal p) (-W) (-Wᵀ) (Matrix.diagonal q)).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    let a : X → ℝ := fun x => Real.sqrt (p x + ε)
    let b : Y → ℝ := fun y => Real.sqrt (q y + ε)
    let C : Matrix X Y ℝ := Matrix.of fun x y => W x y / (a x * b y)
    (∀ x y, W x y = a x * b y * C x y) ∧ ‖C‖ ≤ 1 := by
  intro a b C
  have ha_pos (x : X) : 0 < a x := Real.sqrt_pos.mpr (by linarith [hp0 x])
  have hb_pos (y : Y) : 0 < b y := Real.sqrt_pos.mpr (by linarith [hq0 y])
  refine ⟨fun x y => ?_, ?_⟩
  · simp only [C, Matrix.of_apply]
    field_simp [(ha_pos x).ne', (hb_pos y).ne']
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  rw [one_mul]
  let η : X → ℝ := fun x => (C *ᵥ ξ.ofLp) x
  let z : X ⊕ Y → ℝ := Sum.elim (fun x => η x / a x) (fun y => ξ.ofLp y / b y)
  have hq_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 z
  have hquad :
      star z ⬝ᵥ ((Matrix.fromBlocks (Matrix.diagonal p) (-W) (-Wᵀ)
        (Matrix.diagonal q)) *ᵥ z) =
      (∑ x : X, p x * (η x / a x) ^ 2) + (∑ y : Y, q y * (ξ.ofLp y / b y) ^ 2) -
        2 * ∑ x : X, η x ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, star_trivial,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, Matrix.neg_apply,
      Matrix.transpose_apply, z, Sum.elim_inl, Sum.elim_inr]
    have hdiagX :
        ∑ x : X, (η x / a x) * (∑ x' : X, (if x = x' then p x else 0) * (η x' / a x')) =
          ∑ x : X, p x * (η x / a x) ^ 2 :=
      sum_congr rfl fun x _ => by
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
        ring
    have hdiagY :
        ∑ y : Y, (ξ.ofLp y / b y) * (∑ y' : Y, (if y = y' then q y else 0) * (ξ.ofLp y' / b y')) =
          ∑ y : Y, q y * (ξ.ofLp y / b y) ^ 2 :=
      sum_congr rfl fun y _ => by
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
        ring
    have hcross1 :
        ∑ x : X, (η x / a x) * (∑ y : Y, -W x y * (ξ.ofLp y / b y)) = -∑ x : X, η x ^ 2 := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hη : η x = ∑ y : Y, (W x y / (a x * b y)) * ξ.ofLp y := rfl
      calc (η x / a x) * (∑ y : Y, -W x y * (ξ.ofLp y / b y))
          = -(η x * ∑ y : Y, (W x y / (a x * b y)) * ξ.ofLp y) := by
              rw [mul_sum, mul_sum, ← sum_neg_distrib]
              exact sum_congr rfl fun y _ => by field_simp [(ha_pos x).ne', (hb_pos y).ne']
        _ = -η x ^ 2 := by rw [← hη, sq]
    have hcross2 :
        ∑ y : Y, (ξ.ofLp y / b y) * (∑ x : X, -W x y * (η x / a x)) = -∑ x : X, η x ^ 2 := by
      rw [show ∑ y : Y, (ξ.ofLp y / b y) * (∑ x : X, -W x y * (η x / a x)) =
          ∑ x : X, (η x / a x) * (∑ y : Y, -W x y * (ξ.ofLp y / b y)) from by sum_ring, hcross1]
    simp_rw [mul_add, sum_add_distrib, hdiagX, hdiagY, hcross1, hcross2]
    ring
  rw [hquad] at hq_nn
  have hX_le := sum_mul_div_sqrt_add_le p η hp0 hε
  have hY_le := sum_mul_div_sqrt_add_le q ξ.ofLp hq0 hε
  have hsq :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap C) ξ‖ ^ 2 ≤
        ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ x : X,
        (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap C) ξ).ofLp x =
          η x := fun _ => rfl
    simp_rw [hcoord]
    linarith
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
    LinearMap.toContinuousLinearMap C) ξ), norm_nonneg ξ]

private theorem sum_prod_mul_sqrt_sq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (p₁ : ι₁ → ℝ) (p₂ : ι₂ → ℝ) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₂ : ∀ j, 0 ≤ p₂ j)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ p : ι₁ × ι₂, (Real.sqrt (p₁ p.1 + ε) * Real.sqrt (p₂ p.2 + ε)) ^ 2 =
      (∑ i : ι₁, (p₁ i + ε)) * (∑ j : ι₂, (p₂ j + ε)) := by
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [mul_pow, Real.sq_sqrt (by linarith [hp₁ i]), Real.sq_sqrt (by linarith [hp₂ j])]

private theorem sqrt_sum_mul_sqrt_sum_le_add_eps {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    {t ε : ℝ} (hs : (∑ x : X, p x) + (∑ y : Y, q y) ≤ 2 * t) (hε : 0 < ε) :
    Real.sqrt (∑ x : X, (p x + ε)) * Real.sqrt (∑ y : Y, (q y + ε)) ≤
      t + (Fintype.card X + Fintype.card Y : ℝ) * ε / 2 := by
  have hP : 0 ≤ ∑ x : X, (p x + ε) := sum_nonneg fun x _ => by linarith [hp x]
  have hQ : 0 ≤ ∑ y : Y, (q y + ε) := sum_nonneg fun y _ => by linarith [hq y]
  have ham : Real.sqrt (∑ x : X, (p x + ε)) * Real.sqrt (∑ y : Y, (q y + ε)) ≤
      ((∑ x : X, (p x + ε)) + (∑ y : Y, (q y + ε))) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (∑ x : X, (p x + ε)) - Real.sqrt (∑ y : Y, (q y + ε))),
      Real.sq_sqrt hP, Real.sq_sqrt hQ]
  have hsum : (∑ x : X, (p x + ε)) + (∑ y : Y, (q y + ε)) =
      (∑ x : X, p x) + (∑ y : Y, q y) + (Fintype.card X + Fintype.card Y : ℝ) * ε := by
    sum_ring [card_univ]
  linarith

/-- Strict upper bound step for `gamma2Dual_kronecker`: `gamma2Dual (W₁ ⊗ₖ W₂) ≤ t₁ * t₂`
whenever `gamma2Dual W₁ < t₁` and `gamma2Dual W₂ < t₂`. -/
private theorem gamma2Dual_kronecker_le_of_lt {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) {t₁ t₂ : ℝ}
    (ht₁ : gamma2Dual W₁ < t₁) (ht₂ : gamma2Dual W₂ < t₂) :
    gamma2Dual (W₁ ⊗ₖ W₂) ≤ t₁ * t₂ := by
  classical
  obtain ⟨p₁, q₁, hp₁, hq₁, hs₁, hpsd₁⟩ := exists_posSemidef_of_gamma2Dual_le W₁ ht₁.le
  obtain ⟨p₂, q₂, hp₂, hq₂, hs₂, hpsd₂⟩ := exists_posSemidef_of_gamma2Dual_le W₂ ht₂.le
  have ht₁_pos : 0 < t₁ := lt_of_le_of_lt (gamma2Dual_nonneg W₁) ht₁
  have ht₂_pos : 0 < t₂ := lt_of_le_of_lt (gamma2Dual_nonneg W₂) ht₂
  have heps : ∀ ε : ℝ, 0 < ε →
      gamma2Dual (W₁ ⊗ₖ W₂) ≤
        (t₁ + (Fintype.card X₁ + Fintype.card Y₁ : ℝ) * ε / 2) *
        (t₂ + (Fintype.card X₂ + Fintype.card Y₂ : ℝ) * ε / 2) := by
    intro ε hε
    obtain ⟨hW₁_eq, hC₁_le⟩ := posSemidef_to_contraction W₁ p₁ q₁ hp₁ hq₁ hpsd₁ hε
    obtain ⟨hW₂_eq, hC₂_le⟩ := posSemidef_to_contraction W₂ p₂ q₂ hp₂ hq₂ hpsd₂ hε
    let a₁ : X₁ → ℝ := fun x => Real.sqrt (p₁ x + ε)
    let b₁ : Y₁ → ℝ := fun y => Real.sqrt (q₁ y + ε)
    let C₁ : Matrix X₁ Y₁ ℝ := Matrix.of fun x y => W₁ x y / (a₁ x * b₁ y)
    let a₂ : X₂ → ℝ := fun x => Real.sqrt (p₂ x + ε)
    let b₂ : Y₂ → ℝ := fun y => Real.sqrt (q₂ y + ε)
    let C₂ : Matrix X₂ Y₂ ℝ := Matrix.of fun x y => W₂ x y / (a₂ x * b₂ y)
    have hkron_eq : W₁ ⊗ₖ W₂ =
        Matrix.of fun (x : X₁ × X₂) (y : Y₁ × Y₂) =>
          (a₁ x.1 * a₂ x.2) * (b₁ y.1 * b₂ y.2) * (C₁ ⊗ₖ C₂) x y := by
      ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.of_apply]
      have h1 := hW₁_eq x₁ y₁
      have h2 := hW₂_eq x₂ y₂
      dsimp only [a₁, b₁, C₁, a₂, b₂, C₂] at h1 h2 ⊢
      rw [h1, h2]
      ring
    have hC_norm : ‖C₁ ⊗ₖ C₂‖ ≤ 1 :=
      (Cslib.ForMathlib.Matrix.l2_opNorm_kronecker_le C₁ C₂).trans
        ((mul_le_mul hC₁_le hC₂_le (norm_nonneg C₂) zero_le_one).trans_eq (one_mul 1))
    have hspec := gamma2Dual_weighted_le_l2_opNorm
      (fun x : X₁ × X₂ => a₁ x.1 * a₂ x.2) (fun y : Y₁ × Y₂ => b₁ y.1 * b₂ y.2) (C₁ ⊗ₖ C₂)
    rw [← hkron_eq] at hspec
    have hP₁ : 0 ≤ ∑ x₁ : X₁, (p₁ x₁ + ε) := sum_nonneg fun x _ => by linarith [hp₁ x]
    have hQ₁ : 0 ≤ ∑ y₁ : Y₁, (q₁ y₁ + ε) := sum_nonneg fun y _ => by linarith [hq₁ y]
    calc gamma2Dual (W₁ ⊗ₖ W₂)
        ≤ Real.sqrt (∑ x : X₁ × X₂, (a₁ x.1 * a₂ x.2) ^ 2) *
            Real.sqrt (∑ y : Y₁ × Y₂, (b₁ y.1 * b₂ y.2) ^ 2) * 1 :=
          hspec.trans (mul_le_mul_of_nonneg_left hC_norm (by positivity))
      _ = (Real.sqrt (∑ x₁ : X₁, (p₁ x₁ + ε)) * Real.sqrt (∑ y₁ : Y₁, (q₁ y₁ + ε))) *
            (Real.sqrt (∑ x₂ : X₂, (p₂ x₂ + ε)) * Real.sqrt (∑ y₂ : Y₂, (q₂ y₂ + ε))) := by
          rw [mul_one, sum_prod_mul_sqrt_sq p₁ p₂ hp₁ hp₂ hε,
            sum_prod_mul_sqrt_sq q₁ q₂ hq₁ hq₂ hε, Real.sqrt_mul hP₁, Real.sqrt_mul hQ₁]
          ring
      _ ≤ (t₁ + (Fintype.card X₁ + Fintype.card Y₁ : ℝ) * ε / 2) *
            (t₂ + (Fintype.card X₂ + Fintype.card Y₂ : ℝ) * ε / 2) :=
          mul_le_mul (sqrt_sum_mul_sqrt_sum_le_add_eps p₁ q₁ hp₁ hq₁ hs₁ hε)
            (sqrt_sum_mul_sqrt_sum_le_add_eps p₂ q₂ hp₂ hq₂ hs₂ hε)
            (by positivity) (by positivity)
  set c₁ : ℝ := (Fintype.card X₁ + Fintype.card Y₁ : ℝ) / 2
  set c₂ : ℝ := (Fintype.card X₂ + Fintype.card Y₂ : ℝ) / 2
  refine le_of_forall_pos_le_add_quad (by positivity : 0 ≤ t₁ * c₂ + t₂ * c₁)
    (by positivity : 0 ≤ c₁ * c₂) fun ε hε => ?_
  have h1 := heps ε hε
  have hrew : (t₁ + (Fintype.card X₁ + Fintype.card Y₁ : ℝ) * ε / 2) *
      (t₂ + (Fintype.card X₂ + Fintype.card Y₂ : ℝ) * ε / 2) =
      t₁ * t₂ + ε * (t₁ * c₂ + t₂ * c₁) + ε ^ 2 * (c₁ * c₂) := by
    dsimp only [c₁, c₂]
    ring
  linarith

/-- Exact tensor-product multiplicativity of `gamma2Dual` ([LeeShraibmanSpalek2008]):
`gamma2Dual (W₁ ⊗ₖ W₂) = gamma2Dual W₁ * gamma2Dual W₂`. -/
theorem gamma2Dual_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) :
    gamma2Dual (W₁ ⊗ₖ W₂) = gamma2Dual W₁ * gamma2Dual W₂ := by
  classical
  exact le_antisymm
    (le_mul_of_forall_lt_mul (gamma2Dual_nonneg W₁) (gamma2Dual_nonneg W₂)
      fun _ _ ht₁ ht₂ => gamma2Dual_kronecker_le_of_lt W₁ W₂ ht₁ ht₂)
    (gamma2Dual_mul_le_gamma2Dual_kronecker W₁ W₂)

/-- **Exact tensor-product multiplicativity of `gamma2Norm`** ([LeeShraibmanSpalek2008]):
for all real matrices `A : Matrix X₁ Y₁ ℝ` and `B : Matrix X₂ Y₂ ℝ` on finite index sets,
`gamma2Norm (A ⊗ₖ B) = gamma2Norm A * gamma2Norm B`. -/
theorem gamma2Norm_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (A : Matrix X₁ Y₁ ℝ) (B : Matrix X₂ Y₂ ℝ) :
    gamma2Norm (A ⊗ₖ B) = gamma2Norm A * gamma2Norm B := by
  have := Fintype.ofFinite X₁
  have := Fintype.ofFinite Y₁
  have := Fintype.ofFinite X₂
  have := Fintype.ofFinite Y₂
  refine le_antisymm (gamma2Norm_kronecker_le A B) ?_
  refine mul_le_of_forall_lt_mul (gamma2Norm_nonneg A) (gamma2Norm_nonneg B)
    (gamma2Norm_nonneg _) fun t₁ t₂ ht₁0 ht₁ ht₂0 ht₂ => ?_
  obtain ⟨W₁, hW₁_le, hW₁_gt⟩ := exists_gamma2Dual_le_one_lt_abs_sum A ht₁
  obtain ⟨W₂, hW₂_le, hW₂_gt⟩ := exists_gamma2Dual_le_one_lt_abs_sum B ht₂
  have hW_dual : gamma2Dual (W₁ ⊗ₖ W₂) ≤ 1 := by
    rw [gamma2Dual_kronecker]
    exact (mul_le_mul hW₁_le hW₂_le (gamma2Dual_nonneg W₂) zero_le_one).trans_eq (one_mul 1)
  have hsum :
      ∑ x : X₁ × X₂, ∑ y : Y₁ × Y₂, (W₁ ⊗ₖ W₂) x y * (A ⊗ₖ B) x y =
        (∑ x₁ : X₁, ∑ y₁ : Y₁, A x₁ y₁ * W₁ x₁ y₁) *
          (∑ x₂ : X₂, ∑ y₂ : Y₂, B x₂ y₂ * W₂ x₂ y₂) := by
    rw [sum_kronecker_mul W₁ W₂ A B]
    congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have hle := abs_sum_mul_le_gamma2Norm_mul_gamma2Dual (W₁ ⊗ₖ W₂) (A ⊗ₖ B)
  rw [hsum, abs_mul] at hle
  calc t₁ * t₂
      ≤ |∑ x₁ : X₁, ∑ y₁ : Y₁, A x₁ y₁ * W₁ x₁ y₁| *
          |∑ x₂ : X₂, ∑ y₂ : Y₂, B x₂ y₂ * W₂ x₂ y₂| :=
        mul_le_mul hW₁_gt.le hW₂_gt.le ht₂0.le (abs_nonneg _)
    _ ≤ gamma2Norm (A ⊗ₖ B) * gamma2Dual (W₁ ⊗ₖ W₂) := hle
    _ ≤ gamma2Norm (A ⊗ₖ B) * 1 := mul_le_mul_of_nonneg_left hW_dual (gamma2Norm_nonneg _)
    _ = gamma2Norm (A ⊗ₖ B) := mul_one _

/-! ### `k`-Fold Tensor Products and Powers -/

/-- The `k`-fold tensor product matrix `(x, y) ↦ ∏ i : Fin k, M i (x i) (y i)`. -/
@[expose] def tensorProdMat {X Y : Type*} {k : ℕ} (M : Fin k → Matrix X Y ℝ) :
    Matrix (Fin k → X) (Fin k → Y) ℝ :=
  Matrix.of fun x y => ∏ i : Fin k, M i (x i) (y i)

/-- The `k`-fold tensor power `A^{⊗k}` of a real matrix `A`. -/
@[expose] def tensorPow {X Y : Type*} (A : Matrix X Y ℝ) (k : ℕ) :
    Matrix (Fin k → X) (Fin k → Y) ℝ :=
  tensorProdMat fun _ : Fin k => A

/-- Splitting a `(k + 1)`-fold `tensorProdMat` into a Kronecker product via `Fin.consEquiv`. -/
private theorem tensorProdMat_submatrix_consEquiv {X Y : Type*} {k : ℕ}
    (M : Fin (k + 1) → Matrix X Y ℝ) :
    (tensorProdMat M).submatrix (Fin.consEquiv fun _ => X) (Fin.consEquiv fun _ => Y) =
      (M 0) ⊗ₖ tensorProdMat (fun i : Fin k => M i.succ) := by
  ext ⟨x₀, x'⟩ ⟨y₀, y'⟩
  simp [tensorProdMat, Matrix.kroneckerMap_apply, Fin.prod_univ_succ]

/-- Exact `k`-fold multiplicativity of `gamma2Dual` on `tensorProdMat`. -/
theorem gamma2Dual_tensorProdMat {X Y : Type*} [Fintype X] [Fintype Y] :
    ∀ {k : ℕ} (M : Fin k → Matrix X Y ℝ),
      gamma2Dual (tensorProdMat M) = ∏ i : Fin k, gamma2Dual (M i)
  | 0, M => by
    have h1 : tensorProdMat M = Matrix.of fun _ _ => (1 : ℝ) := Matrix.ext fun _ _ => by
      simp [tensorProdMat]
    rw [h1, Fin.prod_univ_zero]
    apply le_antisymm
    · exact (gamma2Dual_le_sum_abs _).trans (by simp)
    · have hF : HasFactorNorm 1 (Matrix.of fun (_ : Fin 0 → X) (_ : Fin 0 → Y) => (1 : ℝ)) := by
        simpa using HasFactorNorm.const (X := Fin 0 → X) (Y := Fin 0 → Y) (1 : ℝ)
      simpa using abs_sum_mul_le_gamma2Dual
        (Matrix.of fun (_ : Fin 0 → X) (_ : Fin 0 → Y) => (1 : ℝ)) hF
  | k + 1, M => by
    rw [← gamma2Dual_submatrix_equiv (tensorProdMat M) (Fin.consEquiv _) (Fin.consEquiv _),
      tensorProdMat_submatrix_consEquiv, gamma2Dual_kronecker,
      gamma2Dual_tensorProdMat (fun i : Fin k => M i.succ), Fin.prod_univ_succ]

/-- Exact `k`-fold multiplicativity of `gamma2Dual` on `tensorPow`. -/
theorem gamma2Dual_tensorPow {X Y : Type*} [Fintype X] [Fintype Y]
    (W : Matrix X Y ℝ) (k : ℕ) :
    gamma2Dual (tensorPow W k) = gamma2Dual W ^ k := by
  simp [tensorPow, gamma2Dual_tensorProdMat]

/-- Exact `k`-fold multiplicativity of `gamma2Norm` on `tensorProdMat`. -/
theorem gamma2Norm_tensorProdMat {X Y : Type*} [Finite X] [Finite Y] :
    ∀ {k : ℕ} (M : Fin k → Matrix X Y ℝ),
      gamma2Norm (tensorProdMat M) = ∏ i : Fin k, gamma2Norm (M i)
  | 0, M => by
    have h1 : tensorProdMat M = Matrix.of fun _ _ => (1 : ℝ) := Matrix.ext fun _ _ => by
      simp [tensorProdMat]
    rw [h1, Fin.prod_univ_zero]
    apply le_antisymm
    · refine gamma2Norm_le ?_
      simpa using HasFactorNorm.const (X := Fin 0 → X) (Y := Fin 0 → Y) (1 : ℝ)
    · simpa using abs_apply_le_gamma2Norm
        (F := Matrix.of fun (_ : Fin 0 → X) (_ : Fin 0 → Y) => (1 : ℝ)) Fin.elim0 Fin.elim0
  | k + 1, M => by
    rw [← gamma2Norm_submatrix_equiv (tensorProdMat M) (Fin.consEquiv _) (Fin.consEquiv _),
      tensorProdMat_submatrix_consEquiv, gamma2Norm_kronecker,
      gamma2Norm_tensorProdMat (fun i : Fin k => M i.succ), Fin.prod_univ_succ]

/-- Exact `k`-fold multiplicativity of `gamma2Norm` on `tensorPow`:
`gamma2Norm (tensorPow A k) = gamma2Norm A ^ k`. -/
theorem gamma2Norm_tensorPow {X Y : Type*} [Finite X] [Finite Y]
    (A : Matrix X Y ℝ) (k : ℕ) :
    gamma2Norm (tensorPow A k) = gamma2Norm A ^ k := by
  simp [tensorPow, gamma2Norm_tensorProdMat]

end Cslib.Communication
