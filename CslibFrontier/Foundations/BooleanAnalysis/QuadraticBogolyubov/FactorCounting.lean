/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import CslibFrontier.Foundations.Analysis.Fourier.GowersProperties
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.VarietyCounts
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Gowers–Cauchy–Schwarz and Quadratic-Factor Seven-Point Counting

This module establishes the weighted Gowers–Cauchy–Schwarz inequality (Proposition D.10 /
`prop:adapted-gcs`), `GL₃(𝔽₂)` transitivity on nonzero vectors in `𝔽₂³`, and the Appendix F
seven-point counting lemmas over `𝔽₂ⁿ` from Castro-Silva, Golovnev, Gur, and Wolf (Dec 2026),
*A Quadratic Bogolyubov Theorem and Quantum Worst-Case to Average-Case Reductions*
(ECCC TR26-360 / arXiv:2612.09000):

* `weighted_gowers_cauchy_schwarz` (Proposition D.10 / `prop:adapted-gcs`):
  `‖𝒜(F)‖⁸ ≤ M₁₂⁴ M₁₃² M₂₃ ℬ(F)` for arbitrary finite weighted trilinear averages.
* `exists_gl3_zmod2_apply_ones`: `GL₃(𝔽₂)` acts transitively on `(Fin 3 → ZMod 2) \ {0}`.
* `norm_cubeDualOn_le_gowersNorm`, `norm_cubeDualDiagOn_sub_le_seven_u3`
  (Lemma F.3 / `lem:vn`): `U³(V)` control of the 7-point cube-dual operator `T_w`.
* `card_factorAtom_sub_le` (Lemma F.4 / `lem:atoms`): size of atoms of a high-rank quadratic
  factor on an affine subspace `t + V`.
* `atomKernel`, `expect_atomKernel_eq_pow_seven`, `norm_cubeDualDiagOn_factor_sub_kernel_le`
  (Lemma F.5 / `lem:counting`): counting 7-point configurations across high-rank quadratic atoms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### Weighted Gowers–Cauchy–Schwarz Inequality (Proposition D.10 / `prop:adapted-gcs`) -/

/-- Weighted Cauchy–Schwarz inequality for finite expectations:
if `0 ≤ w x` and `‖u x‖ ≤ 1`, then `‖𝔼 x, w x * u x * v x‖² ≤ (𝔼 x, w x) * (𝔼 x, w x * ‖v x‖²)`. -/
private theorem norm_expect_weighted_sq_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x) (u v : ι → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖𝔼 x : ι, (w x : ℂ) * u x * v x‖ ^ 2 ≤
      (𝔼 x : ι, w x) * 𝔼 x : ι, w x * ‖v x‖ ^ 2 := by
  have h1 : ‖𝔼 x : ι, (w x : ℂ) * u x * v x‖ ≤ 𝔼 x : ι, w x * ‖v x‖ := by
    refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun x _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hu x)) (hw x)
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun x => Real.sqrt (w x)) (fun x => Real.sqrt (w x) * ‖v x‖)
  simp only [← mul_assoc, mul_pow, Real.mul_self_sqrt, Real.sq_sqrt, hw] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

/-- Complex cast of `‖𝔼 x, f x‖²` expanded as `𝔼 x₀, 𝔼 x₁, f x₀ * conj (f x₁)`. -/
private theorem ofReal_norm_expect_sq {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ((‖𝔼 x : ι, f x‖ ^ 2 : ℝ) : ℂ) = 𝔼 x₀ : ι, 𝔼 x₁ : ι, f x₀ * conj (f x₁) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hconj : conj (𝔼 x : ι, f x) = 𝔼 x : ι, conj (f x) := by
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]
  rw [hconj, Finset.expect_mul]
  exact Finset.expect_congr rfl fun _ _ => Finset.mul_expect ..

/-- Weighted trilinear average `𝒜(F)` of Proposition D.10 (`prop:adapted-gcs`). -/
@[expose] noncomputable def weightedTrilinearAvg {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃] [AddCommGroup G]
    (ι₁ : D₁ → G) (ι₂ : D₂ → G) (ι₃ : D₃ → G)
    (ρ₁₂ : D₁ → D₂ → ℝ) (ρ₁₃ : D₁ → D₃ → ℝ) (ρ₂₃ : D₂ → D₃ → ℝ)
    (P : D₁ → D₂ → ℂ) (Q : D₁ → D₃ → ℂ) (R : D₂ → D₃ → ℂ) (F : G → ℂ) : ℂ :=
  𝔼 a : D₁, 𝔼 b : D₂, 𝔼 c : D₃,
    (ρ₁₂ a b : ℂ) * (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) *
      P a b * Q a c * R b c * F (ι₁ a + ι₂ b + ι₃ c)

/-- Doubled cube average `ℬ(F)` of Proposition D.10 (`prop:adapted-gcs`). -/
@[expose] noncomputable def weightedCubeAvg {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃] [AddCommGroup G]
    (ι₁ : D₁ → G) (ι₂ : D₂ → G) (ι₃ : D₃ → G)
    (ρ₁₂ : D₁ → D₂ → ℝ) (ρ₁₃ : D₁ → D₃ → ℝ) (ρ₂₃ : D₂ → D₃ → ℝ) (F : G → ℂ) : ℂ :=
  𝔼 a₀ : D₁, 𝔼 a₁ : D₁, 𝔼 b₀ : D₂, 𝔼 b₁ : D₂, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃,
    ((ρ₁₂ a₀ b₀ * ρ₁₂ a₀ b₁ * ρ₁₂ a₁ b₀ * ρ₁₂ a₁ b₁ *
      ρ₁₃ a₀ c₀ * ρ₁₃ a₀ c₁ * ρ₁₃ a₁ c₀ * ρ₁₃ a₁ c₁ *
      ρ₂₃ b₀ c₀ * ρ₂₃ b₀ c₁ * ρ₂₃ b₁ c₀ * ρ₂₃ b₁ c₁ : ℝ) : ℂ) *
    (F (ι₁ a₀ + ι₂ b₀ + ι₃ c₀) * conj (F (ι₁ a₁ + ι₂ b₀ + ι₃ c₀)) *
     conj (F (ι₁ a₀ + ι₂ b₁ + ι₃ c₀)) * F (ι₁ a₁ + ι₂ b₁ + ι₃ c₀) *
     conj (F (ι₁ a₀ + ι₂ b₀ + ι₃ c₁)) * F (ι₁ a₁ + ι₂ b₀ + ι₃ c₁) *
     F (ι₁ a₀ + ι₂ b₁ + ι₃ c₁) * conj (F (ι₁ a₁ + ι₂ b₁ + ι₃ c₁)))

/-- Step 1 of Proposition D.10: eliminating `P(a, b)` by Cauchy–Schwarz over `(a, b)`. -/
private theorem weighted_gcs_step1 {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃]
    [AddCommGroup G] (ι₁ : D₁ → G) (ι₂ : D₂ → G) (ι₃ : D₃ → G)
    (ρ₁₂ : D₁ → D₂ → ℝ) (ρ₁₃ : D₁ → D₃ → ℝ) (ρ₂₃ : D₂ → D₃ → ℝ)
    (hρ₁₂ : ∀ a b, 0 ≤ ρ₁₂ a b)
    (P : D₁ → D₂ → ℂ) (Q : D₁ → D₃ → ℂ) (R : D₂ → D₃ → ℂ) (F : G → ℂ)
    (hP : ∀ a b, ‖P a b‖ ≤ 1) :
    ‖weightedTrilinearAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ P Q R F‖ ^ 2 ≤
      (𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b) *
        𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b *
          ‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
            F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2 := by
  let v : D₁ × D₂ → ℂ := fun p =>
    𝔼 c : D₃, (ρ₁₃ p.1 c : ℂ) * (ρ₂₃ p.2 c : ℂ) * Q p.1 c * R p.2 c *
      F (ι₁ p.1 + ι₂ p.2 + ι₃ c)
  have hrew : weightedTrilinearAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ P Q R F =
      𝔼 p : D₁ × D₂, (ρ₁₂ p.1 p.2 : ℂ) * P p.1 p.2 * v p := by
    simp only [weightedTrilinearAvg, Fintype.expect_prod_type, v, Finset.mul_expect]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ =>
      Finset.expect_congr rfl fun c _ => by ring
  simpa only [← hrew, Fintype.expect_prod_type, v] using norm_expect_weighted_sq_le
    (fun p : D₁ × D₂ => ρ₁₂ p.1 p.2) (fun p => hρ₁₂ p.1 p.2)
    (fun p => P p.1 p.2) v (fun p => hP p.1 p.2)

/-- Step 2 of Proposition D.10: eliminating `Q(a, c₀) conj(Q(a, c₁))` by Cauchy–Schwarz over
`(a, c₀, c₁)`. -/
private theorem weighted_gcs_step2 {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃]
    [AddCommGroup G] (ι₁ : D₁ → G) (ι₂ : D₂ → G) (ι₃ : D₃ → G)
    (ρ₁₂ : D₁ → D₂ → ℝ) (ρ₁₃ : D₁ → D₃ → ℝ) (ρ₂₃ : D₂ → D₃ → ℝ)
    (hρ₁₂ : ∀ a b, 0 ≤ ρ₁₂ a b) (hρ₁₃ : ∀ a c, 0 ≤ ρ₁₃ a c)
    (Q : D₁ → D₃ → ℂ) (R : D₂ → D₃ → ℂ) (F : G → ℂ) (hQ : ∀ a c, ‖Q a c‖ ≤ 1) :
    (𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b *
      ‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
        F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2) ^ 2 ≤
    (𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, ρ₁₃ a c₀ * ρ₁₃ a c₁) *
      𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, (ρ₁₃ a c₀ * ρ₁₃ a c₁) *
        ‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
          R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
          conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2 := by
  let v : D₁ × D₃ × D₃ → ℂ := fun p =>
    𝔼 b : D₂, (ρ₁₂ p.1 b : ℂ) * (ρ₂₃ b p.2.1 : ℂ) * (ρ₂₃ b p.2.2 : ℂ) *
      R b p.2.1 * conj (R b p.2.2) *
      F (ι₁ p.1 + ι₂ b + ι₃ p.2.1) * conj (F (ι₁ p.1 + ι₂ b + ι₃ p.2.2))
  have hT1_eq :
      ((𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b *
        ‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
          F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 p : D₁ × D₃ × D₃,
        ((ρ₁₃ p.1 p.2.1 * ρ₁₃ p.1 p.2.2 : ℝ) : ℂ) *
          (Q p.1 p.2.1 * conj (Q p.1 p.2.2)) * v p := by
    simp only [Complex.ofReal_expect, Complex.ofReal_mul, ofReal_norm_expect_sq,
      Fintype.expect_prod_type, v, Finset.mul_expect, map_mul, Complex.conj_ofReal]
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun c₀ _ => ?_
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun c₁ _ => Finset.expect_congr rfl fun b _ => by ring
  have hcs := norm_expect_weighted_sq_le
    (fun p : D₁ × D₃ × D₃ => ρ₁₃ p.1 p.2.1 * ρ₁₃ p.1 p.2.2)
    (fun p => mul_nonneg (hρ₁₃ _ _) (hρ₁₃ _ _))
    (fun p => Q p.1 p.2.1 * conj (Q p.1 p.2.2)) v
    (fun p => by
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hQ _ _)).trans (hQ _ _))
  simpa only [← hT1_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => mul_nonneg (hρ₁₂ _ _) (sq_nonneg _)),
    Fintype.expect_prod_type, v] using hcs

/-- Exact squared-norm representation of `weightedCubeAvg` showing it is real and nonnegative. -/
private theorem weightedCubeAvg_eq_expect_norm_sq {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃] [AddCommGroup G]
    (ι₁ : D₁ → G) (ι₂ : D₂ → G) (ι₃ : D₃ → G)
    (ρ₁₂ : D₁ → D₂ → ℝ) (ρ₁₃ : D₁ → D₃ → ℝ) (ρ₂₃ : D₂ → D₃ → ℝ) (F : G → ℂ) :
    weightedCubeAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ F =
      ((𝔼 p : (D₂ × D₂) × (D₃ × D₃),
        (ρ₂₃ p.1.1 p.2.1 * ρ₂₃ p.1.1 p.2.2 * ρ₂₃ p.1.2 p.2.1 * ρ₂₃ p.1.2 p.2.2) *
        ‖𝔼 a : D₁, (ρ₁₂ a p.1.1 : ℂ) * (ρ₁₂ a p.1.2 : ℂ) *
          (ρ₁₃ a p.2.1 : ℂ) * (ρ₁₃ a p.2.2 : ℂ) *
          F (ι₁ a + ι₂ p.1.1 + ι₃ p.2.1) * conj (F (ι₁ a + ι₂ p.1.1 + ι₃ p.2.2)) *
          conj (F (ι₁ a + ι₂ p.1.2 + ι₃ p.2.1)) *
            F (ι₁ a + ι₂ p.1.2 + ι₃ p.2.2)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [weightedCubeAvg, Complex.ofReal_expect, Complex.ofReal_mul, ofReal_norm_expect_sq,
    Finset.mul_expect, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  symm
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a₀ _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a₁ _ => ?_
  simp only [Fintype.expect_prod_type]
  refine Finset.expect_congr rfl fun b₀ _ => Finset.expect_congr rfl fun b₁ _ =>
    Finset.expect_congr rfl fun c₀ _ => Finset.expect_congr rfl fun c₁ _ => by ring

/-- Step 3 of Proposition D.10: eliminating `R` by Cauchy–Schwarz over `(b₀, b₁, c₀, c₁)` and
matching the doubled cube average `ℬ(F)`. -/
private theorem weighted_gcs_step3 {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃]
    [AddCommGroup G] (ι₁ : D₁ → G) (ι₂ : D₂ → G) (ι₃ : D₃ → G)
    (ρ₁₂ : D₁ → D₂ → ℝ) (ρ₁₃ : D₁ → D₃ → ℝ) (ρ₂₃ : D₂ → D₃ → ℝ)
    (hρ₁₃ : ∀ a c, 0 ≤ ρ₁₃ a c) (hρ₂₃ : ∀ b c, 0 ≤ ρ₂₃ b c)
    (R : D₂ → D₃ → ℂ) (F : G → ℂ) (hR : ∀ b c, ‖R b c‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧
      weightedCubeAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ F = (B : ℂ) ∧
      (𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, (ρ₁₃ a c₀ * ρ₁₃ a c₁) *
        ‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
          R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
          conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2) ^ 2 ≤
      (𝔼 b₀ : D₂, 𝔼 b₁ : D₂, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃,
        ρ₂₃ b₀ c₀ * ρ₂₃ b₀ c₁ * ρ₂₃ b₁ c₀ * ρ₂₃ b₁ c₁) * B := by
  let v : (D₂ × D₂) × (D₃ × D₃) → ℂ := fun p =>
    𝔼 a : D₁, (ρ₁₂ a p.1.1 : ℂ) * (ρ₁₂ a p.1.2 : ℂ) * (ρ₁₃ a p.2.1 : ℂ) * (ρ₁₃ a p.2.2 : ℂ) *
      F (ι₁ a + ι₂ p.1.1 + ι₃ p.2.1) * conj (F (ι₁ a + ι₂ p.1.1 + ι₃ p.2.2)) *
      conj (F (ι₁ a + ι₂ p.1.2 + ι₃ p.2.1)) * F (ι₁ a + ι₂ p.1.2 + ι₃ p.2.2)
  let w : (D₂ × D₂) × (D₃ × D₃) → ℝ := fun p =>
    ρ₂₃ p.1.1 p.2.1 * ρ₂₃ p.1.1 p.2.2 * ρ₂₃ p.1.2 p.2.1 * ρ₂₃ p.1.2 p.2.2
  let B : ℝ := 𝔼 p : (D₂ × D₂) × (D₃ × D₃), w p * ‖v p‖ ^ 2
  have hw_nn : ∀ p, 0 ≤ w p := fun _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hρ₂₃ _ _) (hρ₂₃ _ _)) (hρ₂₃ _ _)) (hρ₂₃ _ _)
  have hB_nn : 0 ≤ B := Finset.expect_nonneg fun p _ => mul_nonneg (hw_nn p) (sq_nonneg _)
  have hT2_eq :
      ((𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, (ρ₁₃ a c₀ * ρ₁₃ a c₁) *
        ‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
          R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
          conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2 : ℝ) : ℂ) =
      𝔼 p : (D₂ × D₂) × (D₃ × D₃), (w p : ℂ) *
        (R p.1.1 p.2.1 * conj (R p.1.1 p.2.2) *
         conj (R p.1.2 p.2.1) * R p.1.2 p.2.2) * v p := by
    simp only [Complex.ofReal_expect, Complex.ofReal_mul, ofReal_norm_expect_sq, v, w,
      Finset.mul_expect, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    symm
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [Fintype.expect_prod_type, Finset.expect_comm]
    simp only [Fintype.expect_prod_type]
    refine Finset.expect_congr rfl fun c₀ _ => Finset.expect_congr rfl fun c₁ _ =>
      Finset.expect_congr rfl fun b₀ _ => Finset.expect_congr rfl fun b₁ _ => by ring
  have hcs := norm_expect_weighted_sq_le w hw_nn
    (fun p => R p.1.1 p.2.1 * conj (R p.1.1 p.2.2) * conj (R p.1.2 p.2.1) * R p.1.2 p.2.2) v
    (fun p => by
      simp only [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _)
          ((mul_le_of_le_one_left (norm_nonneg _) (hR _ _)).trans (hR _ _))).trans
          (hR _ _))).trans (hR _ _))
  rw [← hT2_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hρ₁₃ _ _) (hρ₁₃ _ _)) (sq_nonneg _))] at hcs
  exact ⟨B, hB_nn, weightedCubeAvg_eq_expect_norm_sq ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ F,
    by simpa only [B, Fintype.expect_prod_type, w] using hcs⟩

/-- **Proposition D.10 (`prop:adapted-gcs`) of TR26-360 — Weighted Gowers–Cauchy–Schwarz**:
`ℬ(F)` is real nonnegative and `‖𝒜(F)‖⁸ ≤ M₁₂⁴ · M₁₃² · M₂₃ · ℬ(F)`. -/
-- `[Nonempty Dᵢ]` are retained to preserve the existing public signature.
@[nolint unusedArguments]
theorem weighted_gowers_cauchy_schwarz {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃] [Nonempty D₁] [Nonempty D₂] [Nonempty D₃]
    [AddCommGroup G] (ι₁ : D₁ → G) (ι₂ : D₂ → G) (ι₃ : D₃ → G)
    (ρ₁₂ : D₁ → D₂ → ℝ) (ρ₁₃ : D₁ → D₃ → ℝ) (ρ₂₃ : D₂ → D₃ → ℝ)
    (hρ₁₂ : ∀ a b, 0 ≤ ρ₁₂ a b) (hρ₁₃ : ∀ a c, 0 ≤ ρ₁₃ a c) (hρ₂₃ : ∀ b c, 0 ≤ ρ₂₃ b c)
    (P : D₁ → D₂ → ℂ) (Q : D₁ → D₃ → ℂ) (R : D₂ → D₃ → ℂ) (F : G → ℂ)
    (hP : ∀ a b, ‖P a b‖ ≤ 1) (hQ : ∀ a c, ‖Q a c‖ ≤ 1) (hR : ∀ b c, ‖R b c‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧
      weightedCubeAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ F = (B : ℂ) ∧
      ‖weightedTrilinearAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ P Q R F‖ ^ 8 ≤
        (𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b) ^ 4 *
        (𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, ρ₁₃ a c₀ * ρ₁₃ a c₁) ^ 2 *
        (𝔼 b₀ : D₂, 𝔼 b₁ : D₂, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃,
          ρ₂₃ b₀ c₀ * ρ₂₃ b₀ c₁ * ρ₂₃ b₁ c₀ * ρ₂₃ b₁ c₁) * B := by
  have h1 := pow_le_pow_left₀ (sq_nonneg _)
    (weighted_gcs_step1 ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ hρ₁₂ P Q R F hP) 4
  have h2 := pow_le_pow_left₀ (sq_nonneg _)
    (weighted_gcs_step2 ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ hρ₁₂ hρ₁₃ Q R F hQ) 2
  obtain ⟨B, hB_nn, hB_eq, h3⟩ := weighted_gcs_step3 ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ hρ₁₃ hρ₂₃ R F hR
  refine ⟨B, hB_nn, hB_eq, ?_⟩
  rw [← pow_mul, mul_pow] at h1
  rw [← pow_mul, mul_pow] at h2
  have h12 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [← mul_assoc] at h12
  exact h12.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (mul_assoc _ _ _).symm)

/-! ### `GL₃(𝔽₂)` Transitivity on Nonzero Vectors -/

/-- The 7 nonzero binary vectors of `𝔽₂³` in canonical cube-slot order. -/
@[expose] def nonzeroFin3Vecs : Fin 7 → Fin 3 → ZMod 2
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 0]
  | 4 => ![1, 0, 1]
  | 5 => ![0, 1, 1]
  | 6 => ![1, 1, 1]

/-- Every nonzero vector in `𝔽₂³` appears in `nonzeroFin3Vecs`. -/
private theorem exists_nonzeroFin3Vecs (v : Fin 3 → ZMod 2) (hv : v ≠ 0) :
    ∃ s : Fin 7, v = nonzeroFin3Vecs s := by
  revert v hv
  decide

/-- `GL₃(𝔽₂)` acts transitively on nonzero vectors in `𝔽₂³`: for every nonzero `ν : Fin 3 → ZMod 2`,
there exists an invertible `3 × 3` matrix `A` over `ZMod 2` with `Aᵀ (1, 1, 1) = ν`. -/
theorem exists_gl3_zmod2_apply_ones (ν : Fin 3 → ZMod 2) (hν : ν ≠ 0) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2),
      A.val.transpose.mulVec ![1, 1, 1] = ν := by
  obtain ⟨s, rfl⟩ := exists_nonzeroFin3Vecs ν hν
  let M : Fin 7 → Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    ![![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]], ![![1, 0, 0], ![1, 1, 1], ![0, 0, 1]],
      ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]], ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]],
      ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]], ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]],
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]]
  have hM : ∀ s : Fin 7, M s * M s = 1 ∧ (M s).transpose.mulVec ![1, 1, 1] = nonzeroFin3Vecs s := by
    dsimp only [M]
    decide
  exact ⟨⟨M s, M s, (hM s).1, (hM s).1⟩, (hM s).2⟩

/-- Every invertible `A ∈ GL₃(𝔽₂)` with `Aᵀ (1, 1, 1) = nonzeroFin3Vecs s` induces a permutation
`σ : Fin 7 ≃ Fin 7` satisfying `Aᵀ (nonzeroFin3Vecs k) = nonzeroFin3Vecs (σ k)` and `σ 6 = s`. -/
theorem gl3_permutes_nonzeroFin3Vecs (A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) (s : Fin 7)
    (hA : A.val.transpose.mulVec ![1, 1, 1] = nonzeroFin3Vecs s) :
    ∃ σ : Fin 7 ≃ Fin 7,
      (∀ k : Fin 7, A.val.transpose.mulVec (nonzeroFin3Vecs k) = nonzeroFin3Vecs (σ k)) ∧
      σ 6 = s := by
  have hcancel : ∀ v, A.inv.transpose.mulVec (A.val.transpose.mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one,
      Matrix.one_mulVec]
  have hbij_nz : ∀ k : Fin 7, ∃ j : Fin 7,
      A.val.transpose.mulVec (nonzeroFin3Vecs k) = nonzeroFin3Vecs j := fun k =>
    exists_nonzeroFin3Vecs _ fun h0 => by
      have hk := hcancel (nonzeroFin3Vecs k)
      rw [h0, Matrix.mulVec_zero] at hk
      exact (by decide : ∀ k : Fin 7, nonzeroFin3Vecs k ≠ 0) k hk.symm
  choose σ hσ using hbij_nz
  have hinj : Function.Injective nonzeroFin3Vecs := by decide
  have hσ_inj : Function.Injective σ := fun k₁ k₂ heq => hinj <| by
    rw [← hcancel (nonzeroFin3Vecs k₁), ← hcancel (nonzeroFin3Vecs k₂), hσ k₁, hσ k₂, heq]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), hσ,
    hinj ((hσ 6).symm.trans hA)⟩

/-! ### Appendix F Lemmas F.3, F.4, and F.5 (`lem:vn`, `lem:atoms`, `lem:counting`) -/

/-- The 7-point cube-dual operator `T_w(f₁, …, f₇)` relative to a subspace `V ≤ 𝔽₂ⁿ`
(Appendix F of TR26-360). -/
@[expose] noncomputable def cubeDualOn {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → ZMod 2) → ℂ) (w : Fin n → ZMod 2) : ℂ :=
  𝔼 x : Fin 3 → V,
    f₁ (w + (x 0).val) * f₂ (w + (x 1).val) * f₃ (w + (x 2).val) *
    f₄ (w + (x 0).val + (x 1).val) * f₅ (w + (x 0).val + (x 2).val) *
    f₆ (w + (x 1).val + (x 2).val) * f₇ (w + (x 0).val + (x 1).val + (x 2).val)

/-- Diagonal 7-point cube-dual operator `T_w(f) := T_w(f, …, f)` on `V`. -/
@[expose] noncomputable def cubeDualDiagOn {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] (f : (Fin n → ZMod 2) → ℂ) (w : Fin n → ZMod 2) : ℂ :=
  cubeDualOn V f f f f f f f w

/-- Uniform average over `Fin 3 → α` as a triple average over `α`. -/
private theorem expect_fin3 {α M : Type*} [Fintype α] [AddCommMonoid M] [Module ℚ≥0 M]
    (f : (Fin 3 → α) → M) :
    (𝔼 x : Fin 3 → α, f x) = 𝔼 a : α, 𝔼 b : α, 𝔼 c : α, f ![a, b, c] := by
  simp only [Fin.expect_univ_cons, Fintype.expect_unique]
  refine Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
    Finset.expect_congr rfl fun _ _ => congrArg f (funext fun i => by fin_cases i <;> rfl)

/-- Unweighted `weightedCubeAvg` on a finite abelian group `V` equals `gowersNormPow 3 F`. -/
private theorem weightedCubeAvg_one_eq_gowersNormPow {V : Type*} [AddCommGroup V] [Fintype V]
    (F : V → ℂ) :
    weightedCubeAvg (id : V → V) id id (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) F =
      gowersNormPow 3 F := by
  have hgn : gowersNormPow 3 F = 𝔼 h : Fin 3 → V, 𝔼 u : V, iterMulDeriv h F u := by
    simp only [gowersNormPow_eq, Fintype.expect_eq_sum_div_card, div_div,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Finset.sum_div, ← pow_succ']
  rw [weightedCubeAvg, hgn]
  simp only [id_eq, mul_one, Complex.ofReal_one, one_mul, expect_fin3]
  trans (𝔼 _a₀ : V, 𝔼 h₁ : V, 𝔼 _b₀ : V, 𝔼 h₂ : V, 𝔼 u : V, 𝔼 h₃ : V,
    iterMulDeriv ![h₁, h₂, h₃] F u)
  · refine Finset.expect_congr rfl fun a₀ _ => ?_
    rw [← Fintype.expect_add_left _ a₀]
    refine Finset.expect_congr rfl fun h₁ _ => Finset.expect_congr rfl fun b₀ _ => ?_
    rw [← Fintype.expect_add_left _ b₀]
    refine Finset.expect_congr rfl fun h₂ _ => ?_
    rw [Finset.expect_comm, ← Fintype.expect_add_left _ (-(a₀ + b₀))]
    refine Finset.expect_congr rfl fun u _ => ?_
    rw [← Fintype.expect_add_left _ (-(a₀ + b₀) + u)]
    refine Finset.expect_congr rfl fun h₃ _ => ?_
    simp only [iterMulDeriv_succ, iterMulDeriv_zero, mulDeriv_apply, Matrix.cons_val_zero,
      map_mul, Complex.conj_conj]
    abel_nf
    rw [add_left_comm h₃ h₁ h₂, add_comm h₃ h₁, add_comm h₃ h₂]
    ring
  · simp only [Fintype.expect_const]
    exact Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
      Finset.expect_comm _ _ _

/-- `U³(V)` control of the seventh slot `f₇` in `cubeDualOn` (via Proposition D.10). -/
private theorem norm_cubeDualOn_le_gowersNorm_seven {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → ZMod 2) → ℂ) (w : Fin n → ZMod 2)
    (h1 : ∀ v : V, ‖f₁ (w + v.val)‖ ≤ 1) (h2 : ∀ v : V, ‖f₂ (w + v.val)‖ ≤ 1)
    (h3 : ∀ v : V, ‖f₃ (w + v.val)‖ ≤ 1) (h4 : ∀ v : V, ‖f₄ (w + v.val)‖ ≤ 1)
    (h5 : ∀ v : V, ‖f₅ (w + v.val)‖ ≤ 1) (h6 : ∀ v : V, ‖f₆ (w + v.val)‖ ≤ 1) :
    ‖cubeDualOn V f₁ f₂ f₃ f₄ f₅ f₆ f₇ w‖ ≤ gowersNorm 3 (fun v : V => f₇ (w + v.val)) := by
  let P : V → V → ℂ := fun a b => f₄ (w + a.val + b.val)
  let Q : V → V → ℂ := fun a c => f₁ (w + a.val) * f₃ (w + c.val) * f₅ (w + a.val + c.val)
  let R : V → V → ℂ := fun b c => f₂ (w + b.val) * f₆ (w + b.val + c.val)
  let F : V → ℂ := fun v => f₇ (w + v.val)
  have hP : ∀ a b : V, ‖P a b‖ ≤ 1 := fun a b => by simpa [P, add_assoc] using h4 (a + b)
  have hQ : ∀ a c : V, ‖Q a c‖ ≤ 1 := fun a c => by
    simp only [Q, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (h1 a)).trans (h3 c))).trans
      (by simpa [add_assoc] using h5 (a + c))
  have hR : ∀ b c : V, ‖R b c‖ ≤ 1 := fun b c => by
    simp only [R, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h2 b)).trans
      (by simpa [add_assoc] using h6 (b + c))
  have hrew : cubeDualOn V f₁ f₂ f₃ f₄ f₅ f₆ f₇ w =
      weightedTrilinearAvg (id : V → V) id id (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
        P Q R F := by
    simp only [cubeDualOn, weightedTrilinearAvg, expect_fin3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, id_eq,
      Complex.ofReal_one, one_mul, P, Q, R, F, Submodule.coe_add, add_assoc]
    refine Finset.expect_congr rfl fun _ _ => Finset.expect_congr rfl fun _ _ =>
      Finset.expect_congr rfl fun _ _ => by ring
  obtain ⟨B, hB_nn, hB_eq, hbound⟩ := weighted_gowers_cauchy_schwarz (id : V → V) id id
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) P Q R F hP hQ hR
  simp only [← hrew, Fintype.expect_const, mul_one, one_pow, one_mul] at hbound
  have hB_gn : B = gowersNorm 3 F ^ 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, gowersNorm_pow_two_pow 3 F,
      ← weightedCubeAvg_one_eq_gowersNormPow F, hB_eq, Complex.norm_real,
      Real.norm_of_nonneg hB_nn]
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (gowersNorm_nonneg 3 F) (hB_gn ▸ hbound)

/-- **Lemma F.3 (`lem:vn`, part 1) of TR26-360**: for any `1`-bounded `f₁, …, f₇` on `w + V`,
`‖T_w(f₁, …, f₇)‖` is bounded by `‖f_s|_{w+V}‖_{U³(V)}` for EVERY slot `s ∈ Fin 7`. -/
theorem norm_cubeDualOn_le_gowersNorm {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] (fs : Fin 7 → (Fin n → ZMod 2) → ℂ) (w : Fin n → ZMod 2)
    (hfs : ∀ i : Fin 7, ∀ v : V, ‖fs i (w + v.val)‖ ≤ 1) (s : Fin 7) :
    ‖cubeDualOn V (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6) w‖ ≤
      gowersNorm 3 (fun v : V => fs s (w + v.val)) := by
  have hν : nonzeroFin3Vecs s ≠ 0 := by fin_cases s <;> decide
  obtain ⟨A, hA⟩ := exists_gl3_zmod2_apply_ones (nonzeroFin3Vecs s) hν
  obtain ⟨σ, hσ, hσ6⟩ := gl3_permutes_nonzeroFin3Vecs A s hA
  have hinv : ∀ (M N : Matrix (Fin 3) (Fin 3) (ZMod 2)), M * N = 1 → ∀ z : Fin 3 → V,
      (fun i => ∑ j, M i j • ∑ k, N j k • z k) = z := fun M N hMN z => funext fun i => by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, ← Matrix.mul_apply, hMN, Matrix.one_apply]
  let mapA : (Fin 3 → V) ≃ (Fin 3 → V) :=
    ⟨fun y i => ∑ j, A.inv i j • y j, fun x i => ∑ j, A.val i j • x j,
      hinv A.val A.inv A.val_inv, hinv A.inv A.val A.inv_val⟩
  let gs : Fin 7 → (Fin n → ZMod 2) → ℂ := fun k => fs (σ k)
  have hprod_form : ∀ (hs : Fin 7 → (Fin n → ZMod 2) → ℂ) (z : Fin 3 → V),
      (hs 0 (w + (z 0).val) * hs 1 (w + (z 1).val) * hs 2 (w + (z 2).val) *
       hs 3 (w + (z 0).val + (z 1).val) * hs 4 (w + (z 0).val + (z 2).val) *
       hs 5 (w + (z 1).val + (z 2).val) * hs 6 (w + (z 0).val + (z 1).val + (z 2).val)) =
      ∏ k : Fin 7, hs k (w + (∑ i : Fin 3, nonzeroFin3Vecs k i • z i).val) := fun hs z => by
    rw [Fin.prod_univ_seven]
    change _ = hs 0 (w + (∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ZMod 2) i • z i).val) *
      hs 1 (w + (∑ i : Fin 3, (![0, 1, 0] : Fin 3 → ZMod 2) i • z i).val) *
      hs 2 (w + (∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ZMod 2) i • z i).val) *
      hs 3 (w + (∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ZMod 2) i • z i).val) *
      hs 4 (w + (∑ i : Fin 3, (![1, 0, 1] : Fin 3 → ZMod 2) i • z i).val) *
      hs 5 (w + (∑ i : Fin 3, (![0, 1, 1] : Fin 3 → ZMod 2) i • z i).val) *
      hs 6 (w + (∑ i : Fin 3, (![1, 1, 1] : Fin 3 → ZMod 2) i • z i).val)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_smul, one_smul, add_zero, zero_add,
      Submodule.coe_add, add_assoc]
  have hrelabel : cubeDualOn V (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6) w =
      cubeDualOn V (gs 0) (gs 1) (gs 2) (gs 3) (gs 4) (gs 5) (gs 6) w := by
    unfold cubeDualOn
    refine (Fintype.expect_equiv mapA _ _ fun y => ?_).symm
    rw [hprod_form fs (mapA y), hprod_form gs y]
    conv_rhs => rw [← Fintype.prod_equiv σ _ _ fun _ => rfl]
    refine Finset.prod_congr rfl fun k _ => congrArg (fs (σ k)) (congrArg (w + ·)
      (congrArg Subtype.val ?_))
    simp_rw [mapA, Equiv.coe_fn_mk, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs => rw [← Matrix.one_mulVec (nonzeroFin3Vecs k), ← Matrix.transpose_one,
      ← A.val_inv, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hσ k]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Finset.sum_smul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  rw [hrelabel]
  simpa only [gs, hσ6] using norm_cubeDualOn_le_gowersNorm_seven V
    (gs 0) (gs 1) (gs 2) (gs 3) (gs 4) (gs 5) (gs 6) w
    (hfs (σ 0)) (hfs (σ 1)) (hfs (σ 2)) (hfs (σ 3)) (hfs (σ 4)) (hfs (σ 5))

/-- **Lemma F.3 (`lem:vn`, part 2) of TR26-360 — Telescoping `U³` control**:
for `f, g : 𝔽₂ⁿ → ℂ` with `‖f‖, ‖g‖ ≤ 1` on `t + V` and any `w ∈ t + V`,
`‖T_w(f) - T_w(g)‖ ≤ 7 * ‖(f - g)|_{t + V}‖_{U³(V)}`. -/
theorem norm_cubeDualDiagOn_sub_le_seven_u3 {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] {f g : (Fin n → ZMod 2) → ℂ} {t w : Fin n → ZMod 2} (hw : w + t ∈ V)
    (hf : ∀ v : V, ‖f (t + v.val)‖ ≤ 1) (hg : ∀ v : V, ‖g (t + v.val)‖ ≤ 1) :
    ‖cubeDualDiagOn V f w - cubeDualDiagOn V g w‖ ≤
      7 * gowersNorm 3 (fun v : V => f (t + v.val) - g (t + v.val)) := by
  let wt : V := ⟨w + t, hw⟩
  have hwt : ∀ v : V, w + v.val = t + (v + wt).val := fun v => funext fun i => by
    simp only [Submodule.coe_add, wt, Pi.add_apply]
    linear_combination -CharTwo.add_self_eq_zero (t i)
  have hf_w : ∀ v : V, ‖f (w + v.val)‖ ≤ 1 := fun v => hwt v ▸ hf (v + wt)
  have hg_w : ∀ v : V, ‖g (w + v.val)‖ ≤ 1 := fun v => hwt v ▸ hg (v + wt)
  have hgn_eq : gowersNorm 3 (fun v : V => f (w + v.val) - g (w + v.val)) =
      gowersNorm 3 (fun v : V => f (t + v.val) - g (t + v.val)) := by
    simpa only [hwt] using gowersNorm_translate 3 (fun u : V => f (t + u.val) - g (t + u.val)) wt
  let h : Fin 8 → ℂ := fun k =>
    cubeDualOn V
      (if (0 : ℕ) < k.val then f else g) (if (1 : ℕ) < k.val then f else g)
      (if (2 : ℕ) < k.val then f else g) (if (3 : ℕ) < k.val then f else g)
      (if (4 : ℕ) < k.val then f else g) (if (5 : ℕ) < k.val then f else g)
      (if (6 : ℕ) < k.val then f else g) w
  have htele : cubeDualDiagOn V f w - cubeDualDiagOn V g w =
      ∑ k : Fin 7, (h k.succ - h k.castSucc) := by
    change h 7 - h 0 = _
    simp [Fin.sum_univ_seven]
    ring
  have hstep : ∀ k : Fin 7,
      ‖h k.succ - h k.castSucc‖ ≤
        gowersNorm 3 (fun v : V => f (w + v.val) - g (w + v.val)) := fun k => by
    let fs' : Fin 7 → (Fin n → ZMod 2) → ℂ := fun i =>
      if i = k then (fun x => (2 : ℂ)⁻¹ * (f x - g x)) else if i.val < k.val then f else g
    have hdiff : h k.succ - h k.castSucc =
        (2 : ℂ) * cubeDualOn V (fs' 0) (fs' 1) (fs' 2) (fs' 3) (fs' 4) (fs' 5) (fs' 6) w := by
      unfold h cubeDualOn
      rw [← Finset.expect_sub_distrib, Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      fin_cases k <;> simp [fs'] <;> ring
    have hfs'_bdd : ∀ i : Fin 7, ∀ v : V, ‖fs' i (w + v.val)‖ ≤ 1 := fun i v => by
      dsimp only [fs']
      split_ifs
      · rw [norm_mul, norm_inv, Complex.norm_ofNat]
        linarith [norm_sub_le (f (w + v.val)) (g (w + v.val)), hf_w v, hg_w v]
      · exact hf_w v
      · exact hg_w v
    have hgn_scale : gowersNorm 3 (fun v : V => fs' k (w + v.val)) =
        (2 : ℝ)⁻¹ * gowersNorm 3 (fun v : V => f (w + v.val) - g (w + v.val)) := by
      simpa only [fs', ite_true, Pi.smul_def, smul_eq_mul, norm_inv, Complex.norm_ofNat] using
        gowersNorm_const_smul 3 ((2 : ℂ)⁻¹) (fun v : V => f (w + v.val) - g (w + v.val))
    rw [hdiff, norm_mul, Complex.norm_ofNat]
    linarith [norm_cubeDualOn_le_gowersNorm V fs' w hfs'_bdd k, hgn_scale]
  rw [htele, ← hgn_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hstep k).trans ?_)
  simp [Finset.sum_const]

/-- **Lemma F.4 (`lem:atoms`) of TR26-360**: atom size of a high-rank pure quadratic factor
`(Φ₁, …, Φ_q)` on an affine subspace `t + V`. -/
theorem card_factorAtom_sub_le {n q r : ℕ} (t : Fin n → ZMod 2)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (Φ : Fin q → (Fin n → ZMod 2) → ZMod 2) (hΦ : ∀ j, boolAlgDeg (Φ j) ≤ 2)
    (hr : ∀ c : Fin q → ZMod 2, c ≠ 0 →
      r ≤ quadRankOn V (fun x => ∑ j, c j * Φ j x) (boolAlgDeg_linComb_le_two Φ hΦ c))
    (b : Fin q → ZMod 2) :
    |((QuadraticVariety.mk t V q Φ hΦ b).carrier.card : ℝ) /
        (2 ^ Module.finrank (ZMod 2) V : ℝ) - (2 : ℝ) ^ (-(q : ℝ))| ≤
      (2 : ℝ) ^ (-(r : ℝ) / 2) :=
  QuadraticVariety.card_carrier_sub_le (QuadraticVariety.mk t V q Φ hΦ b) hr

/-- Configuration-space kernel `K(b)` of Lemma F.5 (`lem:counting`, Eq. `eq:kernel`) over `𝔽₂^q`. -/
noncomputable def atomKernel {q : ℕ} (F : (Fin q → ZMod 2) → ℝ)
    (b : Fin q → ZMod 2) : ℝ :=
  𝔼 t : Fin 6 → (Fin q → ZMod 2),
    (∏ s : Fin 6, F (t s)) * F (b + ∑ s : Fin 6, t s)

/-- Mean value of `atomKernel` (Eq. `eq:kernelmean` of Lemma F.5):
`𝔼 b, atomKernel F b = (𝔼 b, F b) ^ 7`. -/
theorem expect_atomKernel_eq_pow_seven {q : ℕ} (F : (Fin q → ZMod 2) → ℝ) :
    (𝔼 b : Fin q → ZMod 2, atomKernel F b) = (𝔼 b : Fin q → ZMod 2, F b) ^ 7 := by
  unfold atomKernel
  rw [Finset.expect_comm]
  have hinner : ∀ t : Fin 6 → (Fin q → ZMod 2),
      (𝔼 b : Fin q → ZMod 2, (∏ s : Fin 6, F (t s)) * F (b + ∑ s : Fin 6, t s)) =
        (∏ s : Fin 6, F (t s)) * 𝔼 b : Fin q → ZMod 2, F b := fun t => by
    rw [← Finset.mul_expect]
    exact congrArg _ (Fintype.expect_equiv (Equiv.addRight (∑ s : Fin 6, t s)) _ _ fun _ => rfl)
  simp_rw [hinner, ← Finset.expect_mul]
  rw [pow_succ, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  congr 2
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin 6) b => F b)).symm

/-- Six-coordinate quadratic/bilinear trace map on `(x₀, x₁, x₂) ∈ V³` relative to `w` for a
quadratic factor `Φ`. -/
private def factorCubeTrace {n q : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (Φ : Fin q → (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2) (x : Fin 3 → V) :
    Fin 6 → Fin q → ZMod 2
  | 0 => fun j => Φ j (w + (x 0).val) + Φ j w
  | 1 => fun j => Φ j (w + (x 1).val) + Φ j w
  | 2 => fun j => Φ j (w + (x 2).val) + Φ j w
  | 3 => fun j => quadPolarForm (Φ j) (x 0).val (x 1).val
  | 4 => fun j => quadPolarForm (Φ j) (x 0).val (x 2).val
  | 5 => fun j => quadPolarForm (Φ j) (x 1).val (x 2).val

/-- Character-sum representation of the joint distribution of `factorCubeTrace` on `V³`. -/
private theorem card_factorCubeTrace_div_eq_expect {n q : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] (Φ : Fin q → (Fin n → ZMod 2) → ZMod 2) (w : Fin n → ZMod 2)
    (t : Fin 6 → Fin q → ZMod 2) :
    (((univ.filter fun x : Fin 3 → V => factorCubeTrace V Φ w x = t).card : ℝ) /
      (Fintype.card (Fin 3 → V) : ℝ) : ℂ) =
    𝔼 c : Fin 6 → Fin q → ZMod 2, 𝔼 x : Fin 3 → V,
      zmod2SignC (∑ a : Fin 6, ∑ j : Fin q, c a j * (factorCubeTrace V Φ w x a j + t a j)) := by
  classical
  rw [Finset.expect_comm]
  have hpt : ∀ x : Fin 3 → V,
      (𝔼 c : Fin 6 → Fin q → ZMod 2,
        zmod2SignC (∑ a : Fin 6, ∑ j : Fin q, c a j * (factorCubeTrace V Φ w x a j + t a j))) =
      if factorCubeTrace V Φ w x = t then (1 : ℂ) else 0 := fun x => by
    rw [QuadraticVariety.expect_zmod2SignC_block_system]
    exact if_congr (by simp only [funext_iff, CharTwo.add_eq_zero]) rfl rfl
  simp only [hpt, Fintype.expect_eq_sum_div_card, Finset.sum_boole, Complex.ofReal_natCast]

/-- Joint equidistribution of `(u₁, u₂, u₃, v₁₂, v₁₃, v₂₃)` for a rank-`≥ r` quadratic factor `Φ`
on `V` (Eq. `eq:joint` of Lemma F.5). -/
private theorem factor_joint_equidist_sub_le {n q r : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype V] (Φ : Fin q → (Fin n → ZMod 2) → ZMod 2) (hΦ : ∀ j, boolAlgDeg (Φ j) ≤ 2)
    (hr : ∀ c : Fin q → ZMod 2, c ≠ 0 →
      r ≤ quadRankOn V (fun x => ∑ j, c j * Φ j x) (boolAlgDeg_linComb_le_two Φ hΦ c))
    (w : Fin n → ZMod 2) (t : Fin 6 → Fin q → ZMod 2) :
    |((univ.filter fun x : Fin 3 → V => factorCubeTrace V Φ w x = t).card : ℝ) /
      (Fintype.card (Fin 3 → V) : ℝ) - (2 : ℝ) ^ (-(6 * (q : ℝ)))| ≤
      (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let W : QuadraticVariety n :=
    ⟨0, V, q, fun j x => Φ j (x + w), fun j => (boolAlgDeg_translate_le (Φ j) w).trans (hΦ j), 0⟩
  have hrW : W.RankAtLeast r := fun c hc =>
    (quadRankOn_translate V (boolAlgDeg_linComb_le_two Φ hΦ c) w).symm ▸ hr c hc
  have hW : ∀ j u, W.quads j u = Φ j (w + u) := fun j u => congrArg (Φ j) (add_comm u w)
  have hpolW : ∀ j u v, quadPolarForm (W.quads j) u v = quadPolarForm (Φ j) u v :=
    fun j u v => quadPolarForm_translate (hΦ j) w u v
  let P : (Fin 6 → Fin q → ZMod 2) → (Fin 3 → W.dir) → ZMod 2 := fun c x =>
    ∑ a : Fin 6, ∑ j : Fin q, c a j * (factorCubeTrace V Φ w x a j + t a j)
  have hsys := QuadraticVariety.norm_expect_block_system_sub_le (s := 6) (m := 3) W hrW P
    (fun _ => by simp [P]) (fun c hc => by
      let cOff : Fin 3 → Fin 3 → Fin q → ZMod 2 := fun i j =>
        if i = 0 ∧ j = 1 then c 3 else if i = 0 ∧ j = 2 then c 4
        else if i = 1 ∧ j = 2 then c 5 else 0
      refine ⟨![c 0, c 1, c 2], cOff, 0,
        (∑ j, c 0 j * (Φ j w + t 0 j)) + (∑ j, c 1 j * (Φ j w + t 1 j)) +
        (∑ j, c 2 j * (Φ j w + t 2 j)) + (∑ j, c 3 j * t 3 j) +
        (∑ j, c 4 j * t 4 j) + (∑ j, c 5 j * t 5 j), ?_, fun x => ?_⟩
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp hc
        fin_cases k
        · exact Or.inl ⟨0, hk⟩
        · exact Or.inl ⟨1, hk⟩
        · exact Or.inl ⟨2, hk⟩
        · exact Or.inr ⟨0, 1, by decide, by simpa [cOff] using hk⟩
        · exact Or.inr ⟨0, 2, by decide, by simpa [cOff] using hk⟩
        · exact Or.inr ⟨1, 2, by decide, by simpa [cOff] using hk⟩
      · have hf0 : (univ.filter fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
        have hf1 : (univ.filter fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
        have hf2 : (univ.filter fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
        simp only [P, Fin.sum_univ_six, factorCubeTrace, blockQuadPoly, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, hf0, hf1, hf2, LinearMap.zero_apply, add_zero, Finset.sum_insert,
          Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.sum_singleton,
          Finset.sum_empty, cOff, true_and, false_and, ite_true, ite_false, hW, hpolW,
          mul_add, Finset.sum_add_distrib]
        ring)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    card_factorCubeTrace_div_eq_expect]
  simpa [W] using hsys

/-- Affine-shift bijection on `(Fin 6 → Fin q → ZMod 2)` mapping `factorCubeTrace` to the six
non-maximal cube vertices of Eq. (3321) in Lemma F.5. -/
private def factorCubeRelabel {q : ℕ} (wΦ : Fin q → ZMod 2) :
    (Fin 6 → Fin q → ZMod 2) ≃ (Fin 6 → Fin q → ZMod 2) where
  toFun t
    | 0 => wΦ + t 0
    | 1 => wΦ + t 1
    | 2 => wΦ + t 2
    | 3 => wΦ + t 0 + t 1 + t 3
    | 4 => wΦ + t 0 + t 2 + t 4
    | 5 => wΦ + t 1 + t 2 + t 5
  invFun b
    | 0 => b 0 + wΦ
    | 1 => b 1 + wΦ
    | 2 => b 2 + wΦ
    | 3 => b 3 + b 0 + b 1 + wΦ
    | 4 => b 4 + b 0 + b 2 + wΦ
    | 5 => b 5 + b 1 + b 2 + wΦ
  left_inv t := funext fun i => funext fun j => by
    fin_cases i
    all_goals dsimp only [Pi.add_apply]
    all_goals ring_nf
    all_goals simp [show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide]
  right_inv b := funext fun i => funext fun j => by
    fin_cases i
    all_goals dsimp only [Pi.add_apply]
    all_goals ring_nf
    all_goals simp [show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide]

/-- Evaluating a factor function `F ∘ Φ` on the 7 cube vertices equals the relabeled kernel
integrand evaluated at `factorCubeTrace V Φ w x`. -/
private theorem factorCube_prod_eq_relabel {n q : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (Φ : Fin q → (Fin n → ZMod 2) → ZMod 2) (hΦ : ∀ j, boolAlgDeg (Φ j) ≤ 2)
    (F : (Fin q → ZMod 2) → ℝ) (w : Fin n → ZMod 2) (x : Fin 3 → V) :
    F (fun j => Φ j (w + (x 0).val)) * F (fun j => Φ j (w + (x 1).val)) *
    F (fun j => Φ j (w + (x 2).val)) * F (fun j => Φ j (w + (x 0).val + (x 1).val)) *
    F (fun j => Φ j (w + (x 0).val + (x 2).val)) * F (fun j => Φ j (w + (x 1).val + (x 2).val)) *
    F (fun j => Φ j (w + (x 0).val + (x 1).val + (x 2).val)) =
    (∏ s : Fin 6, F (factorCubeRelabel (fun j => Φ j w) (factorCubeTrace V Φ w x) s)) *
      F ((fun j => Φ j w) + ∑ s : Fin 6,
        factorCubeRelabel (fun j => Φ j w) (factorCubeTrace V Φ w x) s) := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hsingle : ∀ u : Fin n → ZMod 2,
      (fun j => Φ j w) + (fun j => Φ j (w + u) + Φ j w) = fun j => Φ j (w + u) := fun u =>
    funext fun j => by
      dsimp only [Pi.add_apply]
      linear_combination Φ j w * h2z
  have hpair : ∀ u v : Fin n → ZMod 2,
      (fun j => Φ j (w + u)) + (fun j => Φ j (w + v) + Φ j w) +
        (fun j => quadPolarForm (Φ j) u v) = fun j => Φ j (w + u + v) := fun u v =>
    funext fun j => by
      dsimp only [Pi.add_apply]
      linear_combination -quad_second_deriv_eq_polar (hΦ j) w u v +
        (Φ j (w + u) + Φ j (w + v) + Φ j w) * h2z
  simp only [Fin.prod_univ_six, Fin.sum_univ_six, factorCubeRelabel, factorCubeTrace,
    Equiv.coe_fn_mk, hsingle, hpair]
  congr 2
  funext j
  simp only [Pi.add_apply]
  linear_combination -quad_cube_sum_eq_zero (hΦ j) w (x 0).val (x 1).val (x 2).val +
    Φ j (w + (x 0).val + (x 1).val + (x 2).val) * h2z

/-- **Lemma F.5 (`lem:counting`) of TR26-360**: for any `[0, 1]`-valued function `F` on the
atoms of a rank-`≥ r` quadratic factor `Φ : 𝔽₂ⁿ → 𝔽₂^q` on `V`,
`‖T_w(F ∘ Φ) - K(Φ(w))‖ ≤ 2 ^ (6 q - r / 2)`. -/
theorem norm_cubeDualDiagOn_factor_sub_kernel_le {n q r : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype V]
    (Φ : Fin q → (Fin n → ZMod 2) → ZMod 2) (hΦ : ∀ j, boolAlgDeg (Φ j) ≤ 2)
    (hr : ∀ c : Fin q → ZMod 2, c ≠ 0 →
      r ≤ quadRankOn V (fun x => ∑ j, c j * Φ j x) (boolAlgDeg_linComb_le_two Φ hΦ c))
    (F : (Fin q → ZMod 2) → ℝ) (hF : ∀ b, 0 ≤ F b ∧ F b ≤ 1) (w : Fin n → ZMod 2) :
    ‖cubeDualDiagOn V (fun z => (F (fun j => Φ j z) : ℂ)) w -
      (atomKernel F (fun j => Φ j w) : ℂ)‖ ≤
      (2 : ℝ) ^ (6 * (q : ℝ) - (r : ℝ) / 2) := by
  classical
  let wΦ : Fin q → ZMod 2 := fun j => Φ j w
  let e := factorCubeRelabel wΦ
  let g : (Fin 6 → Fin q → ZMod 2) → ℝ := fun t =>
    (∏ s : Fin 6, F (e t s)) * F (wΦ + ∑ s : Fin 6, e t s)
  have hcard : (Fintype.card (Fin 6 → Fin q → ZMod 2) : ℝ) = (2 : ℝ) ^ (6 * (q : ℝ)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm q 6,
      Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul]
  have hg_bdd : ∀ t, |g t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (hF _).1) (hF _).1)]
    exact (mul_le_of_le_one_left (hF _).1
      (Finset.prod_le_one₀ (fun _ _ => (hF _).1) (fun _ _ => (hF _).2))).trans (hF _).2
  have hT_real : cubeDualDiagOn V (fun z => (F (fun j => Φ j z) : ℂ)) w =
      ((∑ t : Fin 6 → Fin q → ZMod 2,
        g t * ((univ.filter fun x : Fin 3 → V => factorCubeTrace V Φ w x = t).card : ℝ) /
          (Fintype.card (Fin 3 → V) : ℝ) : ℝ) : ℂ) := by
    simp only [cubeDualDiagOn, cubeDualOn, Fintype.expect_eq_sum_div_card, ← Complex.ofReal_mul,
      factorCube_prod_eq_relabel V Φ hΦ F w, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_fiberwise_of_maps_to (g := factorCubeTrace V Φ w)
      (t := univ) (fun _ _ => mem_univ _)]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hK_eq : atomKernel F wΦ =
      ∑ t : Fin 6 → Fin q → ZMod 2, g t * (2 : ℝ) ^ (-(6 * (q : ℝ))) := by
    rw [atomKernel, ← Fintype.expect_equiv e _ _ fun _ => rfl, Fintype.expect_eq_sum_div_card,
      Finset.sum_div, hcard]
    simp only [div_eq_mul_inv, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), g]
  rw [hT_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hK_eq,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ => (2 : ℝ) ^ (-(r : ℝ) / 2)) fun t _ => ?_).trans_eq ?_)
  · rw [mul_div_assoc, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg_bdd t)).trans
      (factor_joint_equidist_sub_le V Φ hΦ hr w t)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Real.rpow_add (by positivity),
      neg_div, ← sub_eq_add_neg]

end Cslib.BooleanAnalysis.QuadraticBogolyubov
