/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.MachineLearning.Kernel.Generalization
import CslibFrontier.MachineLearning.Kernel.Representer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for positive definite kernels, RKHS, the Representer Theorem, and kernel generalization

Boundary and client witnesses exercising `CslibFrontier.MachineLearning.Kernel`:

* Negative witnesses confirming that negative-offset polynomial kernels (`c < 0` for both odd and
  even degree) and negative-rate exponential kernels (`γ < 0`) fail `Matrix.PosSemidef`.
* Strict-monotonicity boundary for the Generalized Representer Theorem: on a two-point RKHS with
  constant regularizer `Ω = 0`, a minimizer exists outside `sampleSpan`, whereas with `Ω(t) = t²`
  every minimizer lies in `sampleSpan` and corresponds to the Gram-matrix optimum.
* Non-degeneracy of the Gaussian RBF kernel on `ℝ²` (`gaussianKernel 1 p₀ p₁ < 1`), quantitative
  non-vacuity of `gaussianKernel_submatrix_margin_bound` (error penalty strictly below `1`), and
  dot-notation chaining of infinite-dimensional Gaussian RBF Soft-SVM / Ridge Regression existence
  with the Representer Theorem expansion.
-/

set_option linter.privateModule false

open Cslib.MachineLearning Cslib.MachineLearning.Kernel Cslib.BitString
open scoped BigOperators ComplexOrder RealInnerProductSpace

namespace CslibFrontierTests.MachineLearning.Kernel

/-! ### Negative PDS kernel boundary witnesses -/

/-- The odd-degree polynomial kernel `(⟪x, y⟫ + c) ^ 1` fails to be positive semidefinite when
`c < 0`. -/
theorem not_posSemidef_polyKernel_neg_offset_odd : ¬ (polyKernel (E := ℝ) (-1) 1).PosSemidef := by
  intro h
  have h0 := h.diag_nonneg (i := (0 : ℝ))
  simp only [polyKernel_apply, inner_zero_left, zero_add, pow_one] at h0
  norm_num at h0

/-- Even for even degree `d = 2`, the polynomial kernel `(⟪x, y⟫ + c) ^ 2` fails to be positive
semidefinite when `c < 0` (on `{0, 1}` the Gram matrix `[[1, 1], [1, 0]]` has determinant `-1`),
showing `0 ≤ c` in `posSemidef_polyKernel` is essential for all `d ≥ 1`. -/
theorem not_posSemidef_polyKernel_neg_offset_even : ¬ (polyKernel (E := ℝ) (-1) 2).PosSemidef := by
  intro h
  let v : ℝ →₀ ℝ := Finsupp.single (0 : ℝ) 1 - Finsupp.single (1 : ℝ) 2
  have hv := h.2 v
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  have hsupp : v.support = {(0 : ℝ), (1 : ℝ)} := by
    ext x
    simp only [v, Finsupp.mem_support_iff, FunLike.coe_sub, Pi.sub_apply,
      Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : x = 0
    · subst h0; simp [hne]
    · by_cases h1 : x = 1
      · subst h1; simp [hne.symm]
      · simp [h0, h1]
  simp only [Finsupp.sum, hsupp, Finset.sum_pair hne, v, FunLike.coe_sub, Pi.sub_apply,
    Finsupp.single_apply, ite_true, ite_false, hne, hne.symm, sub_zero, zero_sub,
    star_trivial, polyKernel_apply, RCLike.inner_apply, conj_trivial] at hv
  norm_num at hv

/-- The exponential kernel `exp (γ * ⟪x, y⟫)` fails to be positive semidefinite when `γ < 0`,
showing the `0 ≤ γ` hypothesis of `posSemidef_expKernel` is essential. -/
theorem not_posSemidef_expKernel_neg : ¬ (expKernel (E := ℝ) (-1)).PosSemidef := by
  intro h
  let v : ℝ →₀ ℝ := Finsupp.single (1 : ℝ) 1 - Finsupp.single (-1 : ℝ) 1
  have hv := h.2 v
  have hne : (1 : ℝ) ≠ -1 := by norm_num
  have hq :
      (v.sum fun i xi => v.sum fun j xj => star xi * expKernel (E := ℝ) (-1) i j * xj) =
        2 * Real.exp (-1) - 2 * Real.exp 1 := by
    have hsupp : v.support = {(1 : ℝ), (-1 : ℝ)} := by
      ext x
      simp only [v, Finsupp.mem_support_iff, FunLike.coe_sub, Pi.sub_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = 1
      · subst h1; simp [hne]
      · by_cases h2 : x = -1
        · subst h2; simp [hne.symm]
        · simp [h1, h2]
    simp only [Finsupp.sum, hsupp, Finset.sum_pair hne, v, FunLike.coe_sub, Pi.sub_apply,
      Finsupp.single_apply, ite_true, ite_false, hne, hne.symm, sub_zero, zero_sub,
      star_trivial, expKernel_apply, RCLike.inner_apply, conj_trivial]
    ring_nf
  rw [hq] at hv
  have hlt : Real.exp (-1 : ℝ) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  linarith

/-! ### Representer Theorem strict-monotonicity boundary and Gram-matrix optimum -/

/-- On the two-point identity-kernel RKHS `H = ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)` with
single training point `x₀ = 0` and loss `(f 0 - 1)²`:
with constant regularizer `Ω = 0` (monotone, not strictly monotone), `feature H 0 + feature H 1`
is a global minimizer that lies **outside** `sampleSpan H (fun _ : Fin 1 => 0)`. -/
theorem representer_strictMono_boundary :
    have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
    let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x : Fin 1 → Fin 2 := fun _ => 0
    ∃ f : H,
      (∀ p : H, (f (x 0) - 1) ^ 2 + (0 : ℝ) ≤ (p (x 0) - 1) ^ 2 + 0) ∧
      f ∉ sampleSpan H x := by
  have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
  let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let x : Fin 1 → Fin 2 := fun _ => 0
  refine ⟨feature H 0 + feature H 1, ?_, ?_⟩
  · intro p
    have hf0 : (feature H 0 + feature H 1) (x 0) = 1 := by
      simp [x, H]
    rw [hf0]
    nlinarith
  · intro hmem
    obtain ⟨α, hα⟩ := (mem_sampleSpan_iff H).1 hmem
    have h1 := congrArg (fun g : H => g (1 : Fin 2)) hα
    have hker10 : scalarKernel H 1 0 = 0 := by simp [H]
    have hker11 : scalarKernel H 1 1 = 1 := by simp [H]
    have hker01 : scalarKernel H 0 1 = 0 := by simp [H]
    rw [RKHS.coe_add, Pi.add_apply, feature_apply, feature_apply, sum_smul_feature_apply,
      Fin.sum_univ_one] at h1
    simp only [hker10, hker11, hker01] at h1
    norm_num at h1

/-- With Tikhonov regularizer `Ω t = t²`, `(1/2) • feature H 0` is certified as a global minimizer
over `ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)` via `isMinOn_tikhonov_sum_smul_feature_iff`. -/
theorem tikhonov_gram_minimizer_witness :
    have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
    let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let S : Fin 1 → Fin 2 × ℝ := fun _ => (0, 1)
    let loss : ℝ → Fin 2 × ℝ → ℝ := fun t z => (t - z.2) ^ 2
    IsMinOn
      (fun f : H =>
        empiricalRisk (fun f : H => fun z : Fin 2 × ℝ => loss (f z.1) z) S f + 1 * ‖f‖ ^ 2)
      Set.univ (∑ i : Fin 1, (fun _ : Fin 1 => (1 / 2 : ℝ)) i • feature H (S i).1) := by
  have : Fact (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := ⟨Matrix.PosSemidef.one⟩
  let H := ScalarRKHS (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let S : Fin 1 → Fin 2 × ℝ := fun _ => (0, 1)
  let loss : ℝ → Fin 2 × ℝ → ℝ := fun t z => (t - z.2) ^ 2
  rw [isMinOn_tikhonov_sum_smul_feature_iff H Prod.fst loss zero_le_one S]
  intro β _
  have hker00 : scalarKernel H 0 0 = 1 := by simp [H]
  change gramObjective (scalarKernel H) Prod.fst loss 1 S (fun _ => 1 / 2) ≤
    gramObjective (scalarKernel H) Prod.fst loss 1 S β
  simp only [gramObjective_def, Finset.expect_univ, Fintype.card_fin, Fin.sum_univ_one,
    Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, S, loss, hker00]
  norm_num
  nlinarith [sq_nonneg (β 0 - 1 / 2)]

/-! ### Gaussian RBF non-degeneracy, quantitative margin bound, and RLM chaining -/

/-- The Gaussian RBF kernel (`σ = 1`) is non-degenerate on `ℝ²`: distinct points have off-diagonal
kernel entry strictly less than `1`. -/
theorem gaussian_rbf_off_diag_lt_one :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    gaussianKernel 1 p₀ p₁ < 1 := by
  dsimp only
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  rw [gaussianKernel_apply, Real.exp_lt_one_iff]
  have hne : p₀ ≠ p₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) h
    simp [p₀, p₁] at h0
  have hpos : 0 < ‖p₀ - p₁‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hne)
  nlinarith

/-- Quantitative non-vacuity of `gaussianKernel_submatrix_margin_bound` on a two-point subset of
`ℝ²`: at `B = 1`, `ρ = 1`, `m = 100`, `δ = 1 / 10`, the generalization penalty is strictly below
`1` (in fact `< 1/2`), so the probability bound constrains a genuinely non-empty error regime. -/
theorem gaussian_rbf_margin_nonvacuous (D : PMF (Fin 2 × Bool)) :
    let ι : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
    2 * (1 : ℝ) / (1 * √(100 : ℕ)) + √(Real.log (1 / (1 / 10)) / (2 * (100 : ℕ))) < 1 ∧
      ((Cslib.Probability.PMF.pi fun _ : Fin 100 => D).toOuterMeasure
        {S | ∃ h ∈ kernelPredictors
              ((gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).submatrix ι ι)
              ((posSemidef_gaussianKernel one_ne_zero).submatrix ι) 1,
          empiricalMarginLoss 1 h S +
            2 * 1 / (1 * √(100 : ℕ)) + √(Real.log (1 / (1 / 10)) / (2 * (100 : ℕ))) <
            (D.toOuterMeasure {p | signVal p.2 * h p.1 ≤ 0}).toReal}).toReal ≤ 1 / 10 := by
  let ι : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0]]
  refine ⟨?_, gaussianKernel_submatrix_margin_bound ι one_ne_zero D (by decide) zero_le_one
    zero_lt_one (by norm_num)⟩
  have hsqrt100 : √((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog : Real.log (1 / (1 / 10 : ℝ)) ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 10 : ℝ) by norm_num)
    linarith
  have hconf : √(Real.log (1 / (1 / 10 : ℝ)) / (2 * (100 : ℕ))) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num at hlog ⊢
    linarith
  rw [hsqrt100]
  linarith

/-- Global existence of Kernel Soft-SVM and Kernel Ridge Regression minimizers in the
infinite-dimensional Gaussian RBF RKHS on `ℝ²`, chained directly with
`IsRLM.exists_eq_sum_smul_feature` via dot notation. -/
theorem gaussian_rbf_rlm_existence (m : ℕ) :
    have : Fact (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).PosSemidef :=
      ⟨posSemidef_gaussianKernel one_ne_zero⟩
    let H := ScalarRKHS (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1)
    (∃ A : (Fin m → EuclideanSpace ℝ (Fin 2) × ℝ) → H,
      IsRLM (fun f : H => fun z => hingeLoss f (feature H z.1) z.2)
        (fun f : H => (1 : ℝ) * ‖f‖ ^ 2) Set.univ A ∧
      ∀ S, ∃ α : Fin m → ℝ, A S = ∑ i, α i • feature H (S i).1) ∧
    (∃ A : (Fin m → EuclideanSpace ℝ (Fin 2) × ℝ) → H,
      IsRLM (fun f : H => fun z => squaredLoss f (feature H z.1) z.2)
        (fun f : H => (1 : ℝ) * ‖f‖ ^ 2) Set.univ A ∧
      ∀ S, ∃ α : Fin m → ℝ, A S = ∑ i, α i • feature H (S i).1) := by
  have : Fact (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).PosSemidef :=
    ⟨posSemidef_gaussianKernel one_ne_zero⟩
  let H := ScalarRKHS (gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1)
  obtain ⟨A₁, hA₁⟩ := exists_isRLM_kernelSoftSVM H Prod.fst Prod.snd zero_lt_one m
  obtain ⟨A₂, hA₂⟩ := exists_isRLM_kernelRidge H Prod.fst Prod.snd zero_lt_one m
  exact ⟨⟨A₁, hA₁, fun S => hA₁.exists_eq_sum_smul_feature Prod.fst
      (fun f g z hfg => by simp only [hingeLoss_def, inner_feature, hfg]) zero_lt_one S⟩,
    ⟨A₂, hA₂, fun S => hA₂.exists_eq_sum_smul_feature Prod.fst
      (fun f g z hfg => by simp only [squaredLoss_def, inner_feature, hfg]) zero_lt_one S⟩⟩

end CslibFrontierTests.MachineLearning.Kernel
