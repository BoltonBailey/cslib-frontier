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
import CslibFrontier.Foundations.Data.ZMod.Two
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
private theorem norm_expect_weighted_sq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (hw : ∀ x, 0 ≤ w x) (u v : ι → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖𝔼 x : ι, (w x : ℂ) * u x * v x‖ ^ 2 ≤
      (𝔼 x : ι, w x) * 𝔼 x : ι, w x * ‖v x‖ ^ 2 := by
  have h1 : ‖𝔼 x : ι, (w x : ℂ) * u x * v x‖ ≤ 𝔼 x : ι, w x * ‖v x‖ := by
    refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun x _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x)]
    have huv : ‖u x‖ * ‖v x‖ ≤ ‖v x‖ := mul_le_of_le_one_left (norm_nonneg _) (hu x)
    calc w x * ‖u x‖ * ‖v x‖ = w x * (‖u x‖ * ‖v x‖) := by ring
      _ ≤ w x * ‖v x‖ := mul_le_mul_of_nonneg_left huv (hw x)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun x => Real.sqrt (w x)) (fun x => Real.sqrt (w x) * ‖v x‖)
  have hL : ∀ x : ι, Real.sqrt (w x) * (Real.sqrt (w x) * ‖v x‖) = w x * ‖v x‖ := fun x => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw x)]
  have hR1 : ∀ x : ι, Real.sqrt (w x) ^ 2 = w x := fun x => Real.sq_sqrt (hw x)
  have hR2 : ∀ x : ι, (Real.sqrt (w x) * ‖v x‖) ^ 2 = w x * ‖v x‖ ^ 2 := fun x => by
    rw [mul_pow, Real.sq_sqrt (hw x)]
  simp only [hL, hR1, hR2] at hcs
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  simp only [Fintype.expect_eq_sum_div_card, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (by positivity)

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
    [Fintype D₁] [Fintype D₂] [Fintype D₃] [Nonempty D₁] [Nonempty D₂]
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
    𝔼 c : D₃, (ρ₁₃ p.fst c : ℂ) * (ρ₂₃ p.snd c : ℂ) * Q p.fst c * R p.snd c *
      F (ι₁ p.fst + ι₂ p.snd + ι₃ c)
  have hrew : weightedTrilinearAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ P Q R F =
      𝔼 p : D₁ × D₂, (ρ₁₂ p.fst p.snd : ℂ) * P p.fst p.snd * v p := by
    unfold weightedTrilinearAvg
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [v, Fintype.expect_eq_sum_div_card, Finset.mul_sum, Finset.sum_div, div_div,
      mul_div_assoc]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hcs := norm_expect_weighted_sq_le (fun p : D₁ × D₂ => ρ₁₂ p.fst p.snd)
    (fun p => hρ₁₂ p.fst p.snd) (fun p => P p.fst p.snd) v (fun p => hP p.fst p.snd)
  rw [← hrew] at hcs
  refine hcs.trans_eq ?_
  congr 1
  · simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · dsimp only [v]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Step 2 of Proposition D.10: eliminating `Q(a, c₀) conj(Q(a, c₁))` by Cauchy–Schwarz over
`(a, c₀, c₁)`. -/
private theorem weighted_gcs_step2 {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃] [Nonempty D₁] [Nonempty D₃]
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
    𝔼 b : D₂, (ρ₁₂ p.fst b : ℂ) * (ρ₂₃ b p.snd.fst : ℂ) * (ρ₂₃ b p.snd.snd : ℂ) *
      R b p.snd.fst * conj (R b p.snd.snd) *
      F (ι₁ p.fst + ι₂ b + ι₃ p.snd.fst) * conj (F (ι₁ p.fst + ι₂ b + ι₃ p.snd.snd))
  have hT1_eq :
      ((𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b *
        ‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
          F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 p : D₁ × D₃ × D₃,
        ((ρ₁₃ p.fst p.snd.fst * ρ₁₃ p.fst p.snd.snd : ℝ) : ℂ) *
          (Q p.fst p.snd.fst * conj (Q p.fst p.snd.snd)) * v p := by
    have hsq : ∀ (a : D₁) (b : D₂),
        ((‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
          F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2 : ℝ) : ℂ) =
        𝔼 c₀ : D₃, 𝔼 c₁ : D₃,
          ((ρ₁₃ a c₀ * ρ₁₃ a c₁ : ℝ) : ℂ) * (Q a c₀ * conj (Q a c₁)) *
          ((ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) * R b c₀ * conj (R b c₁) *
            F (ι₁ a + ι₂ b + ι₃ c₀) * conj (F (ι₁ a + ι₂ b + ι₃ c₁))) := fun a b => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have hconj :
          conj (𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
            F (ι₁ a + ι₂ b + ι₃ c)) =
          𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * conj (Q a c) * conj (R b c) *
            conj (F (ι₁ a + ι₂ b + ι₃ c)) := by
        simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_natCast,
          Complex.conj_ofReal]
      rw [hconj, Finset.expect_mul]
      refine Finset.expect_congr rfl fun c₀ _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun c₁ _ => by push_cast; ring
    have hpush :
        ((𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b *
          ‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
            F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2 : ℝ) : ℂ) =
        𝔼 a : D₁, 𝔼 b : D₂, (ρ₁₂ a b : ℂ) *
          ((‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
            F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hpush]
    simp_rw [hsq, Finset.mul_expect]
    have hswap : ∀ a : D₁,
        (𝔼 b : D₂, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃,
          (ρ₁₂ a b : ℂ) * (((ρ₁₃ a c₀ * ρ₁₃ a c₁ : ℝ) : ℂ) * (Q a c₀ * conj (Q a c₁)) *
            ((ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) * R b c₀ * conj (R b c₁) *
              F (ι₁ a + ι₂ b + ι₃ c₀) * conj (F (ι₁ a + ι₂ b + ι₃ c₁))))) =
        𝔼 c₀ : D₃, 𝔼 c₁ : D₃,
          ((ρ₁₃ a c₀ * ρ₁₃ a c₁ : ℝ) : ℂ) * (Q a c₀ * conj (Q a c₁)) * v (a, c₀, c₁) :=
      fun a => by
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun c₀ _ => ?_
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun c₁ _ => ?_
        simp only [v, Finset.mul_expect]
        refine Finset.expect_congr rfl fun b _ => by ring
    simp_rw [hswap]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c₀ _ =>
      Finset.sum_congr rfl fun c₁ _ => by ring
  have hT1_nn : 0 ≤ 𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b *
      ‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c *
        F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2 :=
    Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun b _ =>
      mul_nonneg (hρ₁₂ a b) (sq_nonneg _)
  have hcs := norm_expect_weighted_sq_le
    (fun p : D₁ × D₃ × D₃ => ρ₁₃ p.fst p.snd.fst * ρ₁₃ p.fst p.snd.snd)
    (fun p => mul_nonneg (hρ₁₃ _ _) (hρ₁₃ _ _))
    (fun p => Q p.fst p.snd.fst * conj (Q p.fst p.snd.snd)) v
    (fun p => by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖Q p.fst p.snd.fst‖ * ‖Q p.fst p.snd.snd‖ ≤ 1 * 1 :=
            mul_le_mul (hQ _ _) (hQ _ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  rw [← hT1_eq, Complex.norm_real, Real.norm_of_nonneg hT1_nn] at hcs
  refine hcs.trans_eq ?_
  congr 1
  · simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c₀ _ =>
      Finset.sum_congr rfl fun c₁ _ => by ring
  · dsimp only [v]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c₀ _ =>
      Finset.sum_congr rfl fun c₁ _ => by ring

/-- Exact squared-norm representation of `weightedCubeAvg` showing it is real and nonnegative. -/
private theorem weightedCubeAvg_eq_expect_norm_sq {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃] [AddCommGroup G]
    (ι₁ : D₁ → G) (ι₂ : D₂ → G) (ι₃ : D₃ → G)
    (ρ₁₂ : D₁ → D₂ → ℝ) (ρ₁₃ : D₁ → D₃ → ℝ) (ρ₂₃ : D₂ → D₃ → ℝ) (F : G → ℂ) :
    weightedCubeAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ F =
      ((𝔼 p : (D₂ × D₂) × (D₃ × D₃),
        match p with
        | ((b₀, b₁), (c₀, c₁)) =>
          (ρ₂₃ b₀ c₀ * ρ₂₃ b₀ c₁ * ρ₂₃ b₁ c₀ * ρ₂₃ b₁ c₁) *
          ‖𝔼 a : D₁, (ρ₁₂ a b₀ : ℂ) * (ρ₁₂ a b₁ : ℂ) *
            (ρ₁₃ a c₀ : ℂ) * (ρ₁₃ a c₁ : ℂ) *
            F (ι₁ a + ι₂ b₀ + ι₃ c₀) * conj (F (ι₁ a + ι₂ b₀ + ι₃ c₁)) *
            conj (F (ι₁ a + ι₂ b₁ + ι₃ c₀)) * F (ι₁ a + ι₂ b₁ + ι₃ c₁)‖ ^ 2 : ℝ) : ℂ) := by
  let v : (D₂ × D₂) × (D₃ × D₃) → ℂ := fun ((b₀, b₁), (c₀, c₁)) =>
    𝔼 a : D₁, (ρ₁₂ a b₀ : ℂ) * (ρ₁₂ a b₁ : ℂ) * (ρ₁₃ a c₀ : ℂ) * (ρ₁₃ a c₁ : ℂ) *
      F (ι₁ a + ι₂ b₀ + ι₃ c₀) * conj (F (ι₁ a + ι₂ b₀ + ι₃ c₁)) *
      conj (F (ι₁ a + ι₂ b₁ + ι₃ c₀)) * F (ι₁ a + ι₂ b₁ + ι₃ c₁)
  let w : (D₂ × D₂) × (D₃ × D₃) → ℝ := fun ((b₀, b₁), (c₀, c₁)) =>
    ρ₂₃ b₀ c₀ * ρ₂₃ b₀ c₁ * ρ₂₃ b₁ c₀ * ρ₂₃ b₁ c₁
  have hvsq : ∀ p : (D₂ × D₂) × (D₃ × D₃),
      ((‖v p‖ ^ 2 : ℝ) : ℂ) =
      𝔼 a₀ : D₁, 𝔼 a₁ : D₁,
        ((ρ₁₂ a₀ p.fst.fst * ρ₁₂ a₀ p.fst.snd * ρ₁₂ a₁ p.fst.fst * ρ₁₂ a₁ p.fst.snd *
          ρ₁₃ a₀ p.snd.fst * ρ₁₃ a₀ p.snd.snd * ρ₁₃ a₁ p.snd.fst * ρ₁₃ a₁ p.snd.snd : ℝ) : ℂ) *
        (F (ι₁ a₀ + ι₂ p.fst.fst + ι₃ p.snd.fst) *
         conj (F (ι₁ a₁ + ι₂ p.fst.fst + ι₃ p.snd.fst)) *
         conj (F (ι₁ a₀ + ι₂ p.fst.snd + ι₃ p.snd.fst)) *
         F (ι₁ a₁ + ι₂ p.fst.snd + ι₃ p.snd.fst) *
         conj (F (ι₁ a₀ + ι₂ p.fst.fst + ι₃ p.snd.snd)) *
         F (ι₁ a₁ + ι₂ p.fst.fst + ι₃ p.snd.snd) *
         F (ι₁ a₀ + ι₂ p.fst.snd + ι₃ p.snd.snd) *
         conj (F (ι₁ a₁ + ι₂ p.fst.snd + ι₃ p.snd.snd))) := fun ((b₀, b₁), (c₀, c₁)) => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : conj (v ((b₀, b₁), (c₀, c₁))) =
        𝔼 a : D₁, (ρ₁₂ a b₀ : ℂ) * (ρ₁₂ a b₁ : ℂ) * (ρ₁₃ a c₀ : ℂ) * (ρ₁₃ a c₁ : ℂ) *
          conj (F (ι₁ a + ι₂ b₀ + ι₃ c₀)) * F (ι₁ a + ι₂ b₀ + ι₃ c₁) *
          F (ι₁ a + ι₂ b₁ + ι₃ c₀) * conj (F (ι₁ a + ι₂ b₁ + ι₃ c₁)) := by
      simp only [v, Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_natCast,
        Complex.conj_ofReal, Complex.conj_conj]
    rw [hconj, Finset.expect_mul]
    refine Finset.expect_congr rfl fun a₀ _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun a₁ _ => by push_cast; ring
  have hpush :
      ((𝔼 p : (D₂ × D₂) × (D₃ × D₃), w p * ‖v p‖ ^ 2 : ℝ) : ℂ) =
      𝔼 p : (D₂ × D₂) × (D₃ × D₃), (w p : ℂ) * ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  have hmatch :
      ((𝔼 p : (D₂ × D₂) × (D₃ × D₃),
        match p with
        | ((b₀, b₁), (c₀, c₁)) =>
          (ρ₂₃ b₀ c₀ * ρ₂₃ b₀ c₁ * ρ₂₃ b₁ c₀ * ρ₂₃ b₁ c₁) *
          ‖𝔼 a : D₁, (ρ₁₂ a b₀ : ℂ) * (ρ₁₂ a b₁ : ℂ) *
            (ρ₁₃ a c₀ : ℂ) * (ρ₁₃ a c₁ : ℂ) *
            F (ι₁ a + ι₂ b₀ + ι₃ c₀) * conj (F (ι₁ a + ι₂ b₀ + ι₃ c₁)) *
            conj (F (ι₁ a + ι₂ b₁ + ι₃ c₀)) * F (ι₁ a + ι₂ b₁ + ι₃ c₁)‖ ^ 2 : ℝ) : ℂ) =
      ((𝔼 p : (D₂ × D₂) × (D₃ × D₃), w p * ‖v p‖ ^ 2 : ℝ) : ℂ) := rfl
  rw [hmatch, hpush]
  simp_rw [hvsq, Finset.mul_expect]
  rw [Finset.expect_comm]
  symm
  unfold weightedCubeAvg
  refine Finset.expect_congr rfl fun a₀ _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a₁ _ => ?_
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Finset.sum_div, div_div]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ =>
    Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ => by
      simp only [w, Complex.ofReal_mul]; ring

/-- Four-fold finite sum commutation swapping two outer indices with two inner indices. -/
private theorem sum_swap_two_two {A B C D M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid M] (G : A → B → C → D → M) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, G a b c d) =
      ∑ c : C, ∑ d : D, ∑ a : A, ∑ b : B, G a b c d := by
  calc (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, G a b c d)
      = ∑ a : A, ∑ c : C, ∑ b : B, ∑ d : D, G a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : C, ∑ a : A, ∑ b : B, ∑ d : D, G a b c d := Finset.sum_comm
    _ = ∑ c : C, ∑ a : A, ∑ d : D, ∑ b : B, G a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : C, ∑ d : D, ∑ a : A, ∑ b : B, G a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Step 3 of Proposition D.10: eliminating `R` by Cauchy–Schwarz over `(b₀, b₁, c₀, c₁)` and
matching the doubled cube average `ℬ(F)`. -/
private theorem weighted_gcs_step3 {D₁ D₂ D₃ G : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃] [Nonempty D₂] [Nonempty D₃]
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
  let v : (D₂ × D₂) × (D₃ × D₃) → ℂ := fun ((b₀, b₁), (c₀, c₁)) =>
    𝔼 a : D₁, (ρ₁₂ a b₀ : ℂ) * (ρ₁₂ a b₁ : ℂ) * (ρ₁₃ a c₀ : ℂ) * (ρ₁₃ a c₁ : ℂ) *
      F (ι₁ a + ι₂ b₀ + ι₃ c₀) * conj (F (ι₁ a + ι₂ b₀ + ι₃ c₁)) *
      conj (F (ι₁ a + ι₂ b₁ + ι₃ c₀)) * F (ι₁ a + ι₂ b₁ + ι₃ c₁)
  let w : (D₂ × D₂) × (D₃ × D₃) → ℝ := fun ((b₀, b₁), (c₀, c₁)) =>
    ρ₂₃ b₀ c₀ * ρ₂₃ b₀ c₁ * ρ₂₃ b₁ c₀ * ρ₂₃ b₁ c₁
  let B : ℝ := 𝔼 p : (D₂ × D₂) × (D₃ × D₃), w p * ‖v p‖ ^ 2
  have hw_nn : ∀ p, 0 ≤ w p := fun ((b₀, b₁), (c₀, c₁)) =>
    mul_nonneg (mul_nonneg (mul_nonneg (hρ₂₃ _ _) (hρ₂₃ _ _)) (hρ₂₃ _ _)) (hρ₂₃ _ _)
  have hB_nn : 0 ≤ B := Finset.expect_nonneg fun p _ => mul_nonneg (hw_nn p) (sq_nonneg _)
  have hB_eq : weightedCubeAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ F = (B : ℂ) :=
    weightedCubeAvg_eq_expect_norm_sq ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ F
  have hT2_eq :
      ((𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, (ρ₁₃ a c₀ * ρ₁₃ a c₁) *
        ‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
          R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
          conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2 : ℝ) : ℂ) =
      𝔼 p : (D₂ × D₂) × (D₃ × D₃), (w p : ℂ) *
        (R p.fst.fst p.snd.fst * conj (R p.fst.fst p.snd.snd) *
         conj (R p.fst.snd p.snd.fst) * R p.fst.snd p.snd.snd) * v p := by
    have hsq : ∀ (a : D₁) (c₀ c₁ : D₃),
        ((‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
          R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
          conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2 : ℝ) : ℂ) =
        𝔼 b₀ : D₂, 𝔼 b₁ : D₂,
          (w ((b₀, b₁), (c₀, c₁)) : ℂ) *
          (R b₀ c₀ * conj (R b₀ c₁) * conj (R b₁ c₀) * R b₁ c₁) *
          ((ρ₁₂ a b₀ : ℂ) * (ρ₁₂ a b₁ : ℂ) *
            F (ι₁ a + ι₂ b₀ + ι₃ c₀) * conj (F (ι₁ a + ι₂ b₀ + ι₃ c₁)) *
            conj (F (ι₁ a + ι₂ b₁ + ι₃ c₀)) * F (ι₁ a + ι₂ b₁ + ι₃ c₁)) := fun a c₀ c₁ => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have hconj :
          conj (𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
            R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
            conj (F (ι₁ a + ι₂ b + ι₃ c₁))) =
          𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
            conj (R b c₀) * R b c₁ * conj (F (ι₁ a + ι₂ b + ι₃ c₀)) *
            F (ι₁ a + ι₂ b + ι₃ c₁) := by
        simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_natCast,
          Complex.conj_ofReal, Complex.conj_conj]
      rw [hconj, Finset.expect_mul]
      refine Finset.expect_congr rfl fun b₀ _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun b₁ _ => by simp only [w, Complex.ofReal_mul]; ring
    have hpush :
        ((𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, (ρ₁₃ a c₀ * ρ₁₃ a c₁) *
          ‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
            R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
            conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2 : ℝ) : ℂ) =
        𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, ((ρ₁₃ a c₀ * ρ₁₃ a c₁ : ℝ) : ℂ) *
          ((‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
            R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
            conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hpush]
    simp_rw [hsq, Finset.mul_expect]
    symm
    simp_rw [v, Finset.mul_expect]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun a _ => ?_
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div]
    rw [sum_swap_two_two]
    refine Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ =>
      Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ => by
        push_cast
        ring
  have hT2_nn : 0 ≤ 𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, (ρ₁₃ a c₀ * ρ₁₃ a c₁) *
      ‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
        R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
        conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2 :=
    Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun c₀ _ =>
      Finset.expect_nonneg fun c₁ _ => mul_nonneg (mul_nonneg (hρ₁₃ _ _) (hρ₁₃ _ _)) (sq_nonneg _)
  have hcs := norm_expect_weighted_sq_le w hw_nn
    (fun p => R p.fst.fst p.snd.fst * conj (R p.fst.fst p.snd.snd) *
      conj (R p.fst.snd p.snd.fst) * R p.fst.snd p.snd.snd) v
    (fun p => by
      simp only [norm_mul, RCLike.norm_conj]
      have h12 : ‖R p.fst.fst p.snd.fst‖ * ‖R p.fst.fst p.snd.snd‖ ≤ 1 :=
        (mul_le_mul (hR _ _) (hR _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h34 : ‖R p.fst.snd p.snd.fst‖ * ‖R p.fst.snd p.snd.snd‖ ≤ 1 :=
        (mul_le_mul (hR _ _) (hR _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc _ = (‖R p.fst.fst p.snd.fst‖ * ‖R p.fst.fst p.snd.snd‖) *
              (‖R p.fst.snd p.snd.fst‖ * ‖R p.fst.snd p.snd.snd‖) := by ring
        _ ≤ 1 := (mul_le_mul h12 h34 (by positivity) zero_le_one).trans_eq (one_mul 1))
  rw [← hT2_eq, Complex.norm_real, Real.norm_of_nonneg hT2_nn] at hcs
  refine ⟨B, hB_nn, hB_eq, hcs.trans_eq ?_⟩
  congr 1
  simp only [w, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Finset.sum_div, div_div]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ =>
    Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ => by ring

/-- **Proposition D.10 (`prop:adapted-gcs`) of TR26-360 — Weighted Gowers–Cauchy–Schwarz**:
`ℬ(F)` is real nonnegative and `‖𝒜(F)‖⁸ ≤ M₁₂⁴ · M₁₃² · M₂₃ · ℬ(F)`. -/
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
  have h1 := weighted_gcs_step1 ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ hρ₁₂ P Q R F hP
  have h2 := weighted_gcs_step2 ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ hρ₁₂ hρ₁₃ Q R F hQ
  obtain ⟨B, hB_nn, hB_eq, h3⟩ := weighted_gcs_step3 ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ hρ₁₃ hρ₂₃ R F hR
  refine ⟨B, hB_nn, hB_eq, ?_⟩
  set M₁₂ := 𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b
  set M₁₃ := 𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, ρ₁₃ a c₀ * ρ₁₃ a c₁
  set M₂₃ := 𝔼 b₀ : D₂, 𝔼 b₁ : D₂, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃,
    ρ₂₃ b₀ c₀ * ρ₂₃ b₀ c₁ * ρ₂₃ b₁ c₀ * ρ₂₃ b₁ c₁
  set T₁ := 𝔼 a : D₁, 𝔼 b : D₂, ρ₁₂ a b *
    ‖𝔼 c : D₃, (ρ₁₃ a c : ℂ) * (ρ₂₃ b c : ℂ) * Q a c * R b c * F (ι₁ a + ι₂ b + ι₃ c)‖ ^ 2
  set T₂ := 𝔼 a : D₁, 𝔼 c₀ : D₃, 𝔼 c₁ : D₃, (ρ₁₃ a c₀ * ρ₁₃ a c₁) *
    ‖𝔼 b : D₂, (ρ₁₂ a b : ℂ) * (ρ₂₃ b c₀ : ℂ) * (ρ₂₃ b c₁ : ℂ) *
      R b c₀ * conj (R b c₁) * F (ι₁ a + ι₂ b + ι₃ c₀) *
      conj (F (ι₁ a + ι₂ b + ι₃ c₁))‖ ^ 2
  have hM₁₂ : 0 ≤ M₁₂ := Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => hρ₁₂ _ _
  have hM₁₃ : 0 ≤ M₁₃ := Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => mul_nonneg (hρ₁₃ _ _) (hρ₁₃ _ _)
  have hT₁ : 0 ≤ T₁ := Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    mul_nonneg (hρ₁₂ _ _) (sq_nonneg _)
  have hT₂ : 0 ≤ T₂ := Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (hρ₁₃ _ _) (hρ₁₃ _ _)) (sq_nonneg _)
  calc ‖weightedTrilinearAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ P Q R F‖ ^ 8
      = ((‖weightedTrilinearAvg ι₁ ι₂ ι₃ ρ₁₂ ρ₁₃ ρ₂₃ P Q R F‖ ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ ((M₁₂ * T₁) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (sq_nonneg _) h1 2) 2
    _ = M₁₂ ^ 4 * (T₁ ^ 2) ^ 2 := by ring
    _ ≤ M₁₂ ^ 4 * (M₁₃ * T₂) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) h2 2) (by positivity)
    _ = M₁₂ ^ 4 * M₁₃ ^ 2 * T₂ ^ 2 := by ring
    _ ≤ M₁₂ ^ 4 * M₁₃ ^ 2 * (M₂₃ * B) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = M₁₂ ^ 4 * M₁₃ ^ 2 * M₂₃ * B := by ring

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

/-- `GL₃(𝔽₂)` acts transitively on nonzero vectors in `𝔽₂³`: for every nonzero `ν : Fin 3 → ZMod 2`,
there exists an invertible `3 × 3` matrix `A` over `ZMod 2` with `Aᵀ (1, 1, 1) = ν`. -/
theorem exists_gl3_zmod2_apply_ones (ν : Fin 3 → ZMod 2) (hν : ν ≠ 0) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2),
      A.val.transpose.mulVec ![1, 1, 1] = ν := by
  have hunit : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2), ∀ N : Matrix (Fin 3) (Fin 3) (ZMod 2),
      M * N = 1 → N * M = 1 → M.transpose.mulVec ![1, 1, 1] = ν →
      ∃ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2), A.val.transpose.mulVec ![1, 1, 1] = ν :=
    fun M N hMN hNM hvec => ⟨⟨M, N, hMN, hNM⟩, hvec⟩
  have hcases : ∃ s : Fin 7, ν = nonzeroFin3Vecs s := by
    rcases ZMod.eq_zero_or_one (ν 0) with h0 | h0 <;>
      rcases ZMod.eq_zero_or_one (ν 1) with h1 | h1 <;>
      rcases ZMod.eq_zero_or_one (ν 2) with h2 | h2
    · exact absurd (funext fun i => by fin_cases i <;> assumption) hν
    · exact ⟨2, funext fun i => by fin_cases i <;> assumption⟩
    · exact ⟨1, funext fun i => by fin_cases i <;> assumption⟩
    · exact ⟨5, funext fun i => by fin_cases i <;> assumption⟩
    · exact ⟨0, funext fun i => by fin_cases i <;> assumption⟩
    · exact ⟨4, funext fun i => by fin_cases i <;> assumption⟩
    · exact ⟨3, funext fun i => by fin_cases i <;> assumption⟩
    · exact ⟨6, funext fun i => by fin_cases i <;> assumption⟩
  obtain ⟨s, rfl⟩ := hcases
  fin_cases s
  · exact hunit ![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]] ![![1, 1, 1], ![0, 1, 0], ![0, 0, 1]]
      (by decide) (by decide) (by decide)
  · exact hunit ![![1, 0, 0], ![1, 1, 1], ![0, 0, 1]] ![![1, 0, 0], ![1, 1, 1], ![0, 0, 1]]
      (by decide) (by decide) (by decide)
  · exact hunit ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]] ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1]]
      (by decide) (by decide) (by decide)
  · exact hunit ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]] ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]
      (by decide) (by decide) (by decide)
  · exact hunit ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]] ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
      (by decide) (by decide) (by decide)
  · exact hunit ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]] ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
      (by decide) (by decide) (by decide)
  · exact hunit ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
      (by decide) (by decide) (by decide)

/-- Every invertible `A ∈ GL₃(𝔽₂)` with `Aᵀ (1, 1, 1) = nonzeroFin3Vecs s` induces a permutation
`σ : Fin 7 ≃ Fin 7` satisfying `Aᵀ (nonzeroFin3Vecs k) = nonzeroFin3Vecs (σ k)` and `σ 6 = s`. -/
theorem gl3_permutes_nonzeroFin3Vecs (A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) (s : Fin 7)
    (hA : A.val.transpose.mulVec ![1, 1, 1] = nonzeroFin3Vecs s) :
    ∃ σ : Fin 7 ≃ Fin 7,
      (∀ k : Fin 7, A.val.transpose.mulVec (nonzeroFin3Vecs k) = nonzeroFin3Vecs (σ k)) ∧
      σ 6 = s := by
  have hbij_nz : ∀ k : Fin 7, ∃ j : Fin 7,
      A.val.transpose.mulVec (nonzeroFin3Vecs k) = nonzeroFin3Vecs j := fun k => by
    have hnz : A.val.transpose.mulVec (nonzeroFin3Vecs k) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun v => A.inv.transpose.mulVec v) h0
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have hk0 : nonzeroFin3Vecs k ≠ 0 := by fin_cases k <;> decide
      exact hk0 h1
    have hcases : ∀ v : Fin 3 → ZMod 2, v ≠ 0 → ∃ j : Fin 7, v = nonzeroFin3Vecs j := fun v hv => by
      rcases ZMod.eq_zero_or_one (v 0) with h0 | h0 <;>
        rcases ZMod.eq_zero_or_one (v 1) with h1 | h1 <;>
        rcases ZMod.eq_zero_or_one (v 2) with h2 | h2
      · exact absurd (funext fun i => by fin_cases i <;> assumption) hv
      · exact ⟨2, funext fun i => by fin_cases i <;> assumption⟩
      · exact ⟨1, funext fun i => by fin_cases i <;> assumption⟩
      · exact ⟨5, funext fun i => by fin_cases i <;> assumption⟩
      · exact ⟨0, funext fun i => by fin_cases i <;> assumption⟩
      · exact ⟨4, funext fun i => by fin_cases i <;> assumption⟩
      · exact ⟨3, funext fun i => by fin_cases i <;> assumption⟩
      · exact ⟨6, funext fun i => by fin_cases i <;> assumption⟩
    exact hcases _ hnz
  choose σ hσ using hbij_nz
  have hσ_inj : Function.Injective σ := fun k₁ k₂ heq => by
    have h1 : A.val.transpose.mulVec (nonzeroFin3Vecs k₁) =
        A.val.transpose.mulVec (nonzeroFin3Vecs k₂) := by rw [hσ k₁, hσ k₂, heq]
    have h2 := congrArg (fun v => A.inv.transpose.mulVec v) h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A.val_inv,
      Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd h2 (by decide)
  have hσ6 : σ 6 = s := by
    have h1 : nonzeroFin3Vecs (σ 6) = nonzeroFin3Vecs s := (hσ 6).symm.trans hA
    fin_cases s <;> (generalize hm : σ 6 = m at h1 ⊢; fin_cases m <;>
      first | rfl | exact absurd h1 (by decide))
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), hσ, hσ6⟩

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

/-- Unweighted `weightedCubeAvg` on a finite abelian group `V` equals `gowersNormPow 3 F`. -/
private theorem weightedCubeAvg_one_eq_gowersNormPow {V : Type*} [AddCommGroup V] [Fintype V]
    (F : V → ℂ) :
    weightedCubeAvg (id : V → V) id id (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) F =
      gowersNormPow 3 F := by
  rw [weightedCubeAvg, gowersNormPow_eq]
  have hiter : ∀ (u h₁ h₂ h₃ : V),
      iterMulDeriv ![h₁, h₂, h₃] F u =
      conj (F u) * F (u + h₁) * F (u + h₂) * conj (F (u + h₁ + h₂)) *
      F (u + h₃) * conj (F (u + h₁ + h₃)) * conj (F (u + h₂ + h₃)) *
      F (u + h₁ + h₂ + h₃) := by
    intro u h₁ h₂ h₃
    simp only [iterMulDeriv_succ, iterMulDeriv_zero, mulDeriv_apply, Matrix.cons_val_zero,
      map_mul, Complex.conj_conj]
    have ht1 : (![h₁, h₂, h₃] : Fin 3 → V) (Fin.succ 0) = h₂ := rfl
    have ht2 : (![h₁, h₂, h₃] : Fin 3 → V) (Fin.succ 0).succ = h₃ := rfl
    rw [ht1, ht2]
    ring
  have hshift :
      (𝔼 a₀ : V, 𝔼 a₁ : V, 𝔼 b₀ : V, 𝔼 b₁ : V, 𝔼 c₀ : V, 𝔼 c₁ : V,
        F (a₀ + b₀ + c₀) * conj (F (a₁ + b₀ + c₀)) * conj (F (a₀ + b₁ + c₀)) * F (a₁ + b₁ + c₀) *
        conj (F (a₀ + b₀ + c₁)) * F (a₁ + b₀ + c₁) * F (a₀ + b₁ + c₁) * conj (F (a₁ + b₁ + c₁))) =
      𝔼 a₀ : V, 𝔼 b₀ : V, 𝔼 u : V, 𝔼 h₁ : V, 𝔼 h₂ : V, 𝔼 h₃ : V,
        iterMulDeriv ![h₁, h₂, h₃] F u := by
    symm
    refine Finset.expect_congr rfl fun a₀ _ => ?_
    have hreord :
        (𝔼 b₀ : V, 𝔼 u : V, 𝔼 h₁ : V, 𝔼 h₂ : V, 𝔼 h₃ : V, iterMulDeriv ![h₁, h₂, h₃] F u) =
        𝔼 h₁ : V, 𝔼 b₀ : V, 𝔼 h₂ : V, 𝔼 u : V, 𝔼 h₃ : V, iterMulDeriv ![h₁, h₂, h₃] F u := by
      calc (𝔼 b₀ : V, 𝔼 u : V, 𝔼 h₁ : V, 𝔼 h₂ : V, 𝔼 h₃ : V, iterMulDeriv ![h₁, h₂, h₃] F u)
          = 𝔼 b₀ : V, 𝔼 h₁ : V, 𝔼 u : V, 𝔼 h₂ : V, 𝔼 h₃ : V, iterMulDeriv ![h₁, h₂, h₃] F u :=
              Finset.expect_congr rfl fun _ _ => by rw [Finset.expect_comm]
        _ = 𝔼 h₁ : V, 𝔼 b₀ : V, 𝔼 u : V, 𝔼 h₂ : V, 𝔼 h₃ : V, iterMulDeriv ![h₁, h₂, h₃] F u := by
              rw [Finset.expect_comm]
        _ = 𝔼 h₁ : V, 𝔼 b₀ : V, 𝔼 h₂ : V, 𝔼 u : V, 𝔼 h₃ : V, iterMulDeriv ![h₁, h₂, h₃] F u :=
              Finset.expect_congr rfl fun _ _ =>
                Finset.expect_congr rfl fun _ _ => by rw [Finset.expect_comm]
    rw [hreord]
    refine Fintype.expect_equiv (Equiv.addLeft a₀) _ _ fun h₁ => ?_
    refine Finset.expect_congr rfl fun b₀ _ => ?_
    refine Fintype.expect_equiv (Equiv.addLeft b₀) _ _ fun h₂ => ?_
    rw [show (𝔼 c₀ : V, 𝔼 c₁ : V,
        F (a₀ + b₀ + c₀) * conj (F ((Equiv.addLeft a₀) h₁ + b₀ + c₀)) *
        conj (F (a₀ + (Equiv.addLeft b₀) h₂ + c₀)) *
        F ((Equiv.addLeft a₀) h₁ + (Equiv.addLeft b₀) h₂ + c₀) *
        conj (F (a₀ + b₀ + c₁)) * F ((Equiv.addLeft a₀) h₁ + b₀ + c₁) *
        F (a₀ + (Equiv.addLeft b₀) h₂ + c₁) *
        conj (F ((Equiv.addLeft a₀) h₁ + (Equiv.addLeft b₀) h₂ + c₁))) =
      𝔼 c₁ : V, 𝔼 c₀ : V,
        F (a₀ + b₀ + c₀) * conj (F ((Equiv.addLeft a₀) h₁ + b₀ + c₀)) *
        conj (F (a₀ + (Equiv.addLeft b₀) h₂ + c₀)) *
        F ((Equiv.addLeft a₀) h₁ + (Equiv.addLeft b₀) h₂ + c₀) *
        conj (F (a₀ + b₀ + c₁)) * F ((Equiv.addLeft a₀) h₁ + b₀ + c₁) *
        F (a₀ + (Equiv.addLeft b₀) h₂ + c₁) *
        conj (F ((Equiv.addLeft a₀) h₁ + (Equiv.addLeft b₀) h₂ + c₁)) by rw [Finset.expect_comm]]
    refine Fintype.expect_equiv (Equiv.addRight (-(a₀ + b₀))) _ _ fun u => ?_
    refine Fintype.expect_equiv (Equiv.addLeft (u + -(a₀ + b₀))) _ _ fun h₃ => ?_
    simp only [Equiv.coe_addLeft, Equiv.coe_addRight, hiter]
    have e0 : a₀ + b₀ + (u + -(a₀ + b₀)) = u := by abel
    have e1 : a₀ + h₁ + b₀ + (u + -(a₀ + b₀)) = u + h₁ := by abel
    have e2 : a₀ + (b₀ + h₂) + (u + -(a₀ + b₀)) = u + h₂ := by abel
    have e3 : a₀ + h₁ + (b₀ + h₂) + (u + -(a₀ + b₀)) = u + h₁ + h₂ := by abel
    have e4 : a₀ + b₀ + (u + -(a₀ + b₀) + h₃) = u + h₃ := by abel
    have e5 : a₀ + h₁ + b₀ + (u + -(a₀ + b₀) + h₃) = u + h₁ + h₃ := by abel
    have e6 : a₀ + (b₀ + h₂) + (u + -(a₀ + b₀) + h₃) = u + h₂ + h₃ := by abel
    have e7 : a₀ + h₁ + (b₀ + h₂) + (u + -(a₀ + b₀) + h₃) = u + h₁ + h₂ + h₃ := by abel
    rw [e0, e1, e2, e3, e4, e5, e6, e7]; ring
  simp only [id_eq, mul_one, Complex.ofReal_one, one_mul]
  rw [hshift, Finset.expect_const Finset.univ_nonempty, Finset.expect_const Finset.univ_nonempty]
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card, Finset.sum_div, div_div]
  simp_rw [← Finset.sum_div]
  have hsum : (∑ u : V, ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, iterMulDeriv ![h₁, h₂, h₃] F u) =
      ∑ h : Fin 3 → V, ∑ u : V, iterMulDeriv h F u := by
    rw [Finset.sum_comm]
    have h1 : (∑ h₁ : V, ∑ u : V, ∑ h₂ : V, ∑ h₃ : V, iterMulDeriv ![h₁, h₂, h₃] F u) =
        ∑ h₁ : V, ∑ h₂ : V, ∑ h₃ : V, ∑ u : V, iterMulDeriv ![h₁, h₂, h₃] F u := by
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_comm
    rw [h1]
    let e : (V × V × V) ≃ (Fin 3 → V) :=
      { toFun := fun p => ![p.fst, p.snd.fst, p.snd.snd]
        invFun := fun h => (h 0, h 1, h 2)
        left_inv := fun _ => rfl
        right_inv := fun h => funext fun i => by fin_cases i <;> rfl }
    symm
    rw [← Fintype.sum_equiv e
      (fun p : V × V × V => ∑ u : V, iterMulDeriv ![p.fst, p.snd.fst, p.snd.snd] F u)
      (fun h : Fin 3 → V => ∑ u : V, iterMulDeriv h F u) fun _ => rfl]
    simp only [Fintype.sum_prod_type]
  rw [hsum]; congr 1; ring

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
  have hP : ∀ a b : V, ‖P a b‖ ≤ 1 := fun a b => by
    simpa [P, add_assoc] using h4 (a + b)
  have hQ : ∀ a c : V, ‖Q a c‖ ≤ 1 := fun a c => by
    simp only [Q, norm_mul]
    have ha := h1 a; have hc := h3 c
    have hac : ‖f₅ (w + a.val + c.val)‖ ≤ 1 := by simpa [add_assoc] using h5 (a + c)
    have h13 : ‖f₁ (w + a.val)‖ * ‖f₃ (w + c.val)‖ ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul ha hc (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc _ ≤ 1 * 1 := mul_le_mul h13 hac (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hR : ∀ b c : V, ‖R b c‖ ≤ 1 := fun b c => by
    simp only [R, norm_mul]
    have hb := h2 b
    have hbc : ‖f₆ (w + b.val + c.val)‖ ≤ 1 := by simpa [add_assoc] using h6 (b + c)
    calc _ ≤ 1 * 1 := mul_le_mul hb hbc (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hrew : cubeDualOn V f₁ f₂ f₃ f₄ f₅ f₆ f₇ w =
      weightedTrilinearAvg (id : V → V) id id (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
        P Q R F := by
    unfold cubeDualOn weightedTrilinearAvg
    let e : (Fin 3 → V) ≃ (V × V × V) :=
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun p => ![p.fst, p.snd.fst, p.snd.snd]
        left_inv := fun x => funext fun i => by fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    refine (Fintype.expect_equiv e _ (fun p =>
      f₁ (w + p.fst.val) * f₂ (w + p.snd.fst.val) * f₃ (w + p.snd.snd.val) *
      f₄ (w + p.fst.val + p.snd.fst.val) * f₅ (w + p.fst.val + p.snd.snd.val) *
      f₆ (w + p.snd.fst.val + p.snd.snd.val) *
      f₇ (w + p.fst.val + p.snd.fst.val + p.snd.snd.val)) fun _ => rfl).trans ?_
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div, id_eq, Complex.ofReal_one, one_mul, P, Q, R, F,
      Submodule.coe_add, add_assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  obtain ⟨B, hB_nn, hB_eq, hbound⟩ := weighted_gowers_cauchy_schwarz (id : V → V) id id
    (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) P Q R F hP hQ hR
  rw [← hrew] at hbound
  simp only [Finset.expect_const Finset.univ_nonempty, mul_one, one_pow, one_mul] at hbound
  have hB_gn : B = gowersNorm 3 F ^ 8 := by
    have hpow := gowersNorm_pow_two_pow 3 F
    rw [show (2 : ℕ) ^ 3 = 8 by decide] at hpow
    rw [hpow, ← weightedCubeAvg_one_eq_gowersNormPow F, hB_eq, Complex.norm_real,
      Real.norm_of_nonneg hB_nn]
  rw [hB_gn] at hbound
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (gowersNorm_nonneg 3 F) hbound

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
  let mapA : (Fin 3 → V) ≃ (Fin 3 → V) :=
    { toFun := fun y i => ∑ j : Fin 3, A.inv i j • y j
      invFun := fun x i => ∑ j : Fin 3, A.val i j • x j
      left_inv := fun y => funext fun i => by
        have hmul : A.val * A.inv = 1 := A.val_inv
        calc ∑ j : Fin 3, A.val i j • ∑ k : Fin 3, A.inv j k • y k
            = ∑ k : Fin 3, (∑ j : Fin 3, A.val i j * A.inv j k) • y k := by
              simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; rw [Finset.sum_comm]
          _ = ∑ k : Fin 3, (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i k • y k := by
              refine Finset.sum_congr rfl fun k _ => ?_; rw [← Matrix.mul_apply, hmul]
          _ = y i := by simp [Matrix.one_apply]
      right_inv := fun x => funext fun i => by
        have hmul : A.inv * A.val = 1 := A.inv_val
        calc ∑ j : Fin 3, A.inv i j • ∑ k : Fin 3, A.val j k • x k
            = ∑ k : Fin 3, (∑ j : Fin 3, A.inv i j * A.val j k) • x k := by
              simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; rw [Finset.sum_comm]
          _ = ∑ k : Fin 3, (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i k • x k := by
              refine Finset.sum_congr rfl fun k _ => ?_; rw [← Matrix.mul_apply, hmul]
          _ = x i := by simp [Matrix.one_apply] }
  let gs : Fin 7 → (Fin n → ZMod 2) → ℂ := fun k => fs (σ k)
  have hprod_form : ∀ (hs : Fin 7 → (Fin n → ZMod 2) → ℂ) (z : Fin 3 → V),
      (hs 0 (w + (z 0).val) * hs 1 (w + (z 1).val) * hs 2 (w + (z 2).val) *
       hs 3 (w + (z 0).val + (z 1).val) * hs 4 (w + (z 0).val + (z 2).val) *
       hs 5 (w + (z 1).val + (z 2).val) * hs 6 (w + (z 0).val + (z 1).val + (z 2).val)) =
      ∏ k : Fin 7, hs k (w + (∑ i : Fin 3, nonzeroFin3Vecs k i • z i).val) := fun hs z => by
    rw [Fin.prod_univ_seven]
    have hv0 : nonzeroFin3Vecs 0 = ![1, 0, 0] := rfl
    have hv1 : nonzeroFin3Vecs 1 = ![0, 1, 0] := rfl
    have hv2 : nonzeroFin3Vecs 2 = ![0, 0, 1] := rfl
    have hv3 : nonzeroFin3Vecs 3 = ![1, 1, 0] := rfl
    have hv4 : nonzeroFin3Vecs 4 = ![1, 0, 1] := rfl
    have hv5 : nonzeroFin3Vecs 5 = ![0, 1, 1] := rfl
    have hv6 : nonzeroFin3Vecs 6 = ![1, 1, 1] := rfl
    simp only [hv0, hv1, hv2, hv3, hv4, hv5, hv6, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_smul,
      one_smul, add_zero, zero_add, Submodule.coe_add, add_assoc]
  have hrelabel : cubeDualOn V (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6) w =
      cubeDualOn V (gs 0) (gs 1) (gs 2) (gs 3) (gs 4) (gs 5) (gs 6) w := by
    unfold cubeDualOn
    refine (Fintype.expect_equiv mapA _ _ fun y => ?_).symm
    rw [hprod_form fs (mapA y), hprod_form gs y]
    conv_rhs => rw [← Fintype.prod_equiv σ _ _ fun _ => rfl]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only [gs]
    congr 2; congr 1
    have hlin : ∑ i : Fin 3, nonzeroFin3Vecs (σ k) i • (∑ j : Fin 3, A.inv i j • y j) =
        ∑ j : Fin 3, (A.inv.transpose.mulVec (nonzeroFin3Vecs (σ k)) j) • y j := by
      simp_rw [Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    change ∑ i : Fin 3, nonzeroFin3Vecs k i • y i =
      ∑ i : Fin 3, nonzeroFin3Vecs (σ k) i • ∑ j : Fin 3, A.inv i j • y j
    rw [hlin, ← hσ k, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A.val_inv,
      Matrix.transpose_one, Matrix.one_mulVec]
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
  have hshift_mem : ∀ v : V, ∃ u : V, w + v.val = t + u.val := fun v =>
    ⟨⟨w + t, hw⟩ + v, funext fun i => by
      simp only [Submodule.coe_add, Pi.add_apply]
      linear_combination -CharTwo.add_self_eq_zero (t i)⟩
  have hf_w : ∀ v : V, ‖f (w + v.val)‖ ≤ 1 := fun v => by
    obtain ⟨u, hu⟩ := hshift_mem v
    exact hu.symm ▸ hf u
  have hg_w : ∀ v : V, ‖g (w + v.val)‖ ≤ 1 := fun v => by
    obtain ⟨u, hu⟩ := hshift_mem v
    exact hu.symm ▸ hg u
  have hgn_eq : gowersNorm 3 (fun v : V => f (w + v.val) - g (w + v.val)) =
      gowersNorm 3 (fun v : V => f (t + v.val) - g (t + v.val)) := by
    let wt : V := ⟨w + t, hw⟩
    have hfun : (fun v : V => f (w + v.val) - g (w + v.val)) =
        fun v : V => (fun u : V => f (t + u.val) - g (t + u.val)) (v + wt) := funext fun v => by
      have heq : t + (v + wt).val = w + v.val := funext fun i => by
        simp only [Submodule.coe_add, wt, Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (t i)
      exact congrArg (fun z => f z - g z) heq.symm
    rw [hfun, gowersNorm_translate 3 (fun u : V => f (t + u.val) - g (t + u.val)) wt]
  let h : Fin 8 → ℂ := fun k =>
    cubeDualOn V
      (if (0 : ℕ) < k.val then f else g) (if (1 : ℕ) < k.val then f else g)
      (if (2 : ℕ) < k.val then f else g) (if (3 : ℕ) < k.val then f else g)
      (if (4 : ℕ) < k.val then f else g) (if (5 : ℕ) < k.val then f else g)
      (if (6 : ℕ) < k.val then f else g) w
  have htele : cubeDualDiagOn V f w - cubeDualDiagOn V g w =
      ∑ k : Fin 7, (h k.succ - h k.castSucc) := by
    have h7 : h 7 - h 0 = ∑ k : Fin 7, (h k.succ - h k.castSucc) := by
      simp [Fin.sum_univ_seven]
      ring
    exact h7
  have hstep : ∀ k : Fin 7,
      ‖h k.succ - h k.castSucc‖ ≤
        gowersNorm 3 (fun v : V => f (w + v.val) - g (w + v.val)) := fun k => by
    let fs : Fin 7 → (Fin n → ZMod 2) → ℂ := fun i =>
      if i = k then (fun x => f x - g x) else if i.val < k.val then f else g
    have hdiff : h k.succ - h k.castSucc =
        cubeDualOn V (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6) w := by
      unfold h cubeDualOn
      rw [← Finset.expect_sub_distrib]
      refine Finset.expect_congr rfl fun x _ => ?_
      fin_cases k <;> simp [fs] <;> ring
    rw [hdiff]
    let fs' : Fin 7 → (Fin n → ZMod 2) → ℂ := fun i =>
      if i = k then (fun x => (2 : ℂ)⁻¹ * (f x - g x)) else fs i
    have hfs'_bdd : ∀ i : Fin 7, ∀ v : V, ‖fs' i (w + v.val)‖ ≤ 1 := fun i v => by
      by_cases hi : i = k
      · subst hi
        simp only [fs', ite_true, norm_mul, norm_inv, Complex.norm_ofNat]
        have hfg : ‖f (w + v.val) - g (w + v.val)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hf_w v, hg_w v])
        linarith
      · simp only [fs', fs, hi, ite_false]
        split_ifs
        · exact hf_w v
        · exact hg_w v
    have hscale : cubeDualOn V (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6) w =
        (2 : ℂ) * cubeDualOn V (fs' 0) (fs' 1) (fs' 2) (fs' 3) (fs' 4) (fs' 5) (fs' 6) w := by
      unfold cubeDualOn
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun x _ => ?_
      fin_cases k <;> simp [fs', fs] <;> ring
    have hgn_scale : gowersNorm 3 (fun v : V => fs' k (w + v.val)) =
        (2 : ℝ)⁻¹ * gowersNorm 3 (fun v : V => f (w + v.val) - g (w + v.val)) := by
      have hfn : (fun v : V => fs' k (w + v.val)) =
          ((2 : ℝ)⁻¹ : ℂ) • (fun v : V => f (w + v.val) - g (w + v.val)) := funext fun v => by
        simp [fs']
      rw [hfn, gowersNorm_const_smul 3 ((2 : ℝ)⁻¹ : ℂ)]
      simp
    rw [hscale, norm_mul, Complex.norm_ofNat]
    have hb := norm_cubeDualOn_le_gowersNorm V fs' w hfs'_bdd k
    rw [hgn_scale] at hb
    linarith
  rw [htele, ← hgn_eq]
  calc ‖∑ k : Fin 7, (h k.succ - h k.castSucc)‖
      ≤ ∑ k : Fin 7, ‖h k.succ - h k.castSucc‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 7, gowersNorm 3 (fun v : V => f (w + v.val) - g (w + v.val)) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = 7 * gowersNorm 3 (fun v : V => f (w + v.val) - g (w + v.val)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_cast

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
    congr 1
    exact Fintype.expect_equiv (Equiv.addRight (∑ s : Fin 6, t s)) _ _ fun _ => rfl
  simp_rw [hinner, ← Finset.expect_mul]
  have hprod6 : (𝔼 t : Fin 6 → (Fin q → ZMod 2), ∏ s : Fin 6, F (t s)) =
      (𝔼 b : Fin q → ZMod 2, F b) ^ 6 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp_rw [Fintype.expect_eq_sum_div_card]
    have hcard : Fintype.card (Fin 6 → Fin q → ZMod 2) = Fintype.card (Fin q → ZMod 2) ^ 6 := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [div_pow, hcard, Nat.cast_pow]; congr 1
    rw [show (∑ b : Fin q → ZMod 2, F b) ^ 6 = ∏ _s : Fin 6, ∑ b : Fin q → ZMod 2, F b by simp,
      Fintype.prod_sum]
  rw [hprod6]; ring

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
    rw [show _ = _ from QuadraticVariety.expect_zmod2SignC_block_system
      (fun a j => factorCubeTrace V Φ w x a j + t a j)]
    refine if_congr ?_ rfl rfl
    simp only [funext_iff, CharTwo.add_eq_zero]
  simp_rw [hpt, Fintype.expect_eq_sum_div_card]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast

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
    { origin := 0
      dir := V
      quadCount := q
      quads := fun j x => Φ j (x + w)
      quads_deg := fun j => (boolAlgDeg_translate_le (Φ j) w).trans (hΦ j)
      rhs := fun _ => 0 }
  have hrW : W.RankAtLeast r := fun c hc =>
    (quadRankOn_translate V (boolAlgDeg_linComb_le_two Φ hΦ c) w).symm ▸ hr c hc
  have hpolW : ∀ j (u v : Fin n → ZMod 2),
      quadPolarForm (W.quads j) u v = quadPolarForm (Φ j) u v :=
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
      · by_cases h0c : c 0 ≠ 0
        · exact Or.inl ⟨0, h0c⟩
        · by_cases h1c : c 1 ≠ 0
          · exact Or.inl ⟨1, h1c⟩
          · by_cases h2c : c 2 ≠ 0
            · exact Or.inl ⟨2, h2c⟩
            · by_cases h3c : c 3 ≠ 0
              · exact Or.inr ⟨0, 1, by decide, by simp [cOff, h3c]⟩
              · by_cases h4c : c 4 ≠ 0
                · exact Or.inr ⟨0, 2, by decide, by simp [cOff, h4c]⟩
                · push Not at h0c h1c h2c h3c h4c
                  have h5c : c 5 ≠ 0 := fun h5 => hc (funext fun i => by
                    fin_cases i
                    · exact h0c
                    · exact h1c
                    · exact h2c
                    · exact h3c
                    · exact h4c
                    · exact h5)
                  exact Or.inr ⟨1, 2, by decide, by simpa [cOff] using h5c⟩
      · have hf0 : (univ.filter fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
        have hf1 : (univ.filter fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
        have hf2 : (univ.filter fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
        have hsum6 : ∀ f : Fin 6 → ZMod 2, (∑ a : Fin 6, f a) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by rw [Fin.sum_univ_six]
        have ht0 : factorCubeTrace V Φ w x 0 = fun j => W.quads j (x 0).val + Φ j w :=
          funext fun j => by simp [factorCubeTrace, W, add_comm w]
        have ht1 : factorCubeTrace V Φ w x 1 = fun j => W.quads j (x 1).val + Φ j w :=
          funext fun j => by simp [factorCubeTrace, W, add_comm w]
        have ht2 : factorCubeTrace V Φ w x 2 = fun j => W.quads j (x 2).val + Φ j w :=
          funext fun j => by simp [factorCubeTrace, W, add_comm w]
        have ht3 : factorCubeTrace V Φ w x 3 =
            fun j => quadPolarForm (W.quads j) (x 0).val (x 1).val :=
          funext fun j => by simp [factorCubeTrace, hpolW]
        have ht4 : factorCubeTrace V Φ w x 4 =
            fun j => quadPolarForm (W.quads j) (x 0).val (x 2).val :=
          funext fun j => by simp [factorCubeTrace, hpolW]
        have ht5 : factorCubeTrace V Φ w x 5 =
            fun j => quadPolarForm (W.quads j) (x 1).val (x 2).val :=
          funext fun j => by simp [factorCubeTrace, hpolW]
        have hc0 : (![c 0, c 1, c 2] : Fin 3 → Fin q → ZMod 2) 0 = c 0 := rfl
        have hc1 : (![c 0, c 1, c 2] : Fin 3 → Fin q → ZMod 2) 1 = c 1 := rfl
        have hc2 : (![c 0, c 1, c 2] : Fin 3 → Fin q → ZMod 2) 2 = c 2 := rfl
        simp only [P, hsum6, ht0, ht1, ht2, ht3, ht4, ht5, blockQuadPoly, Fin.sum_univ_three,
          hc0, hc1, hc2, hf0, hf1, hf2, LinearMap.zero_apply, add_zero, Finset.sum_insert,
          Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.sum_singleton,
          Finset.sum_empty, cOff, true_and, false_and, ite_true, ite_false,
          mul_add, Finset.sum_add_distrib]
        ring)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  have hcast :
      ((((univ.filter fun x : Fin 3 → V => factorCubeTrace V Φ w x = t).card : ℝ) /
        (Fintype.card (Fin 3 → V) : ℝ) - (2 : ℝ) ^ (-(6 * (q : ℝ))) : ℝ) : ℂ) =
      (𝔼 c : Fin 6 → Fin q → ZMod 2, 𝔼 x : Fin 3 → W.dir, zmod2SignC (P c x)) -
        (((2 : ℝ) ^ (-(6 * (q : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, card_factorCubeTrace_div_eq_expect]
  rw [hcast]; simpa [W] using hsys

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
    have h2z : (2 : ZMod 2) = 0 := by decide
    fin_cases i
    · change wΦ j + t 0 j + wΦ j = t 0 j
      linear_combination wΦ j * h2z
    · change wΦ j + t 1 j + wΦ j = t 1 j
      linear_combination wΦ j * h2z
    · change wΦ j + t 2 j + wΦ j = t 2 j
      linear_combination wΦ j * h2z
    · change (wΦ j + t 0 j + t 1 j + t 3 j) + (wΦ j + t 0 j) + (wΦ j + t 1 j) + wΦ j = t 3 j
      linear_combination (2 * wΦ j + t 0 j + t 1 j) * h2z
    · change (wΦ j + t 0 j + t 2 j + t 4 j) + (wΦ j + t 0 j) + (wΦ j + t 2 j) + wΦ j = t 4 j
      linear_combination (2 * wΦ j + t 0 j + t 2 j) * h2z
    · change (wΦ j + t 1 j + t 2 j + t 5 j) + (wΦ j + t 1 j) + (wΦ j + t 2 j) + wΦ j = t 5 j
      linear_combination (2 * wΦ j + t 1 j + t 2 j) * h2z
  right_inv b := funext fun i => funext fun j => by
    have h2z : (2 : ZMod 2) = 0 := by decide
    fin_cases i
    · change wΦ j + (b 0 j + wΦ j) = b 0 j
      linear_combination wΦ j * h2z
    · change wΦ j + (b 1 j + wΦ j) = b 1 j
      linear_combination wΦ j * h2z
    · change wΦ j + (b 2 j + wΦ j) = b 2 j
      linear_combination wΦ j * h2z
    · change wΦ j + (b 0 j + wΦ j) + (b 1 j + wΦ j) + (b 3 j + b 0 j + b 1 j + wΦ j) = b 3 j
      linear_combination (2 * wΦ j + b 0 j + b 1 j) * h2z
    · change wΦ j + (b 0 j + wΦ j) + (b 2 j + wΦ j) + (b 4 j + b 0 j + b 2 j + wΦ j) = b 4 j
      linear_combination (2 * wΦ j + b 0 j + b 2 j) * h2z
    · change wΦ j + (b 1 j + wΦ j) + (b 2 j + wΦ j) + (b 5 j + b 1 j + b 2 j + wΦ j) = b 5 j
      linear_combination (2 * wΦ j + b 1 j + b 2 j) * h2z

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
  let wΦ : Fin q → ZMod 2 := fun j => Φ j w
  have hsingle : ∀ (u : Fin n → ZMod 2) (j : Fin q), wΦ j + (Φ j (w + u) + Φ j w) = Φ j (w + u) :=
    fun u j => by
      dsimp only [wΦ]
      linear_combination Φ j w * h2z
  have hpair : ∀ (u v : Fin n → ZMod 2) (j : Fin q),
      wΦ j + (Φ j (w + u) + Φ j w) + (Φ j (w + v) + Φ j w) + quadPolarForm (Φ j) u v =
        Φ j (w + u + v) := fun u v j => by
    have hp := quad_second_deriv_eq_polar (hΦ j) w u v
    dsimp only [wΦ]
    linear_combination -hp + (Φ j (w + u) + Φ j (w + v) + 2 * Φ j w) * h2z
  have h0 : factorCubeRelabel wΦ (factorCubeTrace V Φ w x) 0 =
      fun j => Φ j (w + (x 0).val) := funext (hsingle (x 0).val)
  have h1 : factorCubeRelabel wΦ (factorCubeTrace V Φ w x) 1 =
      fun j => Φ j (w + (x 1).val) := funext (hsingle (x 1).val)
  have h2 : factorCubeRelabel wΦ (factorCubeTrace V Φ w x) 2 =
      fun j => Φ j (w + (x 2).val) := funext (hsingle (x 2).val)
  have h3 : factorCubeRelabel wΦ (factorCubeTrace V Φ w x) 3 =
      fun j => Φ j (w + (x 0).val + (x 1).val) := funext (hpair (x 0).val (x 1).val)
  have h4 : factorCubeRelabel wΦ (factorCubeTrace V Φ w x) 4 =
      fun j => Φ j (w + (x 0).val + (x 2).val) := funext (hpair (x 0).val (x 2).val)
  have h5 : factorCubeRelabel wΦ (factorCubeTrace V Φ w x) 5 =
      fun j => Φ j (w + (x 1).val + (x 2).val) := funext (hpair (x 1).val (x 2).val)
  have h6 : wΦ + ∑ s : Fin 6, factorCubeRelabel wΦ (factorCubeTrace V Φ w x) s =
      fun j => Φ j (w + (x 0).val + (x 1).val + (x 2).val) := funext fun j => by
    have hcube := quad_cube_sum_eq_zero (hΦ j) w (x 0).val (x 1).val (x 2).val
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    simp only [wΦ, Pi.add_apply]
    linear_combination hcube - Φ j (w + (x 0).val + (x 1).val + (x 2).val) * h2z
  simp only [Fin.prod_univ_six, show (fun j => Φ j w) = wΦ from rfl, h0, h1, h2, h3, h4, h5, h6]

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
  have hg_bdd : ∀ t, |g t| ≤ 1 := fun t => by
    have hnn : 0 ≤ g t := mul_nonneg (Finset.prod_nonneg fun s _ => (hF _).left) (hF _).left
    have hp : (∏ s : Fin 6, F (e t s)) ≤ 1 := by
      refine (Finset.prod_induction (p := fun x : ℝ => 0 ≤ x ∧ x ≤ 1) _ ?_
        ⟨zero_le_one, le_rfl⟩ (fun s _ => hF _)).right
      rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
      exact ⟨mul_nonneg ha0 hb0, (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)⟩
    have hle : g t ≤ 1 :=
      (mul_le_mul hp (hF _).right (hF _).left zero_le_one).trans_eq (one_mul 1)
    rwa [abs_of_nonneg hnn]
  have hT_real : cubeDualDiagOn V (fun z => (F (fun j => Φ j z) : ℂ)) w =
      ((∑ t : Fin 6 → Fin q → ZMod 2,
        g t * ((univ.filter fun x : Fin 3 → V => factorCubeTrace V Φ w x = t).card : ℝ) /
          (Fintype.card (Fin 3 → V) : ℝ) : ℝ) : ℂ) := by
    unfold cubeDualDiagOn cubeDualOn
    rw [Fintype.expect_eq_sum_div_card]
    simp_rw [← Complex.ofReal_mul, factorCube_prod_eq_relabel V Φ hΦ F w,
      ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    refine congrArg (fun r : ℝ => (r : ℂ)) ?_
    rw [← Finset.sum_div]
    refine congrArg (· / _) ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := factorCubeTrace V Φ w) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).right],
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hK_eq : atomKernel F wΦ =
      ∑ t : Fin 6 → Fin q → ZMod 2, g t * (2 : ℝ) ^ (-(6 * (q : ℝ))) := by
    unfold atomKernel
    rw [← Fintype.expect_equiv e _ _ fun _ => rfl, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [div_eq_mul_inv]
    refine congrArg (g t * ·) ?_
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul, mul_comm q 6, Real.rpow_neg (by positivity),
      show (6 * (q : ℝ)) = ((6 * q : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
    norm_cast
  rw [hT_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hK_eq,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ t : Fin 6 → Fin q → ZMod 2,
      |g t * ((univ.filter fun x : Fin 3 → V => factorCubeTrace V Φ w x = t).card : ℝ) /
          (Fintype.card (Fin 3 → V) : ℝ) - g t * (2 : ℝ) ^ (-(6 * (q : ℝ)))| ≤
        (2 : ℝ) ^ (-(r : ℝ) / 2) := fun t => by
    rw [mul_div_assoc, ← mul_sub, abs_mul]
    exact (mul_le_mul (hg_bdd t) (factor_joint_equidist_sub_le V Φ hΦ hr w t)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc ∑ t : Fin 6 → Fin q → ZMod 2, _
      ≤ ∑ _t : Fin 6 → Fin q → ZMod 2, (2 : ℝ) ^ (-(r : ℝ) / 2) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = (Fintype.card (Fin 6 → Fin q → ZMod 2) : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (6 * (q : ℝ) - (r : ℝ) / 2) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
          ← pow_mul, mul_comm q 6, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_add (by positivity)]
        refine congrArg ((2 : ℝ) ^ ·) ?_
        push_cast
        ring

end Cslib.BooleanAnalysis.QuadraticBogolyubov
