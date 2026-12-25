/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.AdditiveEnergy
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.Regularity
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.U3Inverse

import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.Bogolyubov
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `QuadraticBogolyubov`

Strict `module` client checks verifying:
* concrete finite-dimensional `𝔽₂ⁿ` quadratic variety witnesses (`n = 2` and `n = 4`):
  non-vacuous carriers (`|W₂| = 3`, `|W₄| = 10`), exact algebraic degree `≤ 2`, polar forms,
  7-point quadratic self-correction (`quad_seven_point_recovery`), and 3-vertex sumset recovery
  (`cube_three_vertices_sum`);
* non-vacuous theorem instantiations on concrete dense sets `A ⊆ 𝔽₂ⁿ` for
  `regularisation_step` (verifying sub-variety carrier and direction inclusion),
  `robust_linear_bogolyubov`, `u3_inverse_f2`,
  `PureQuadraticFactor.local_koopman_von_neumann_f2_exp`, and `quadratic_bogolyubov_f2_exp`.
-/

public section

namespace CslibFrontierTests.Foundations.BooleanAnalysis.QuadraticBogolyubov

open Finset Cslib.BooleanAnalysis.DicksonBent Cslib.BooleanAnalysis.QuadraticBogolyubov
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### 1. Concrete `𝔽₂²` and `𝔽₂⁴` quadratic variety witnesses -/

/-- The canonical rank-2 quadratic `q(x) = x₀ x₁` on `𝔽₂²`. -/
@[expose] def quadAnd2 : (Fin 2 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1

/-- The canonical rank-4 quadratic `q(x) = x₀ x₁ + x₂ x₃` on `𝔽₂⁴`. -/
@[expose] def quadAnd4 : (Fin 4 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1 + x 2 * x 3

/-- Concrete proof that `quadAnd2` has algebraic degree at most `2`. -/
theorem boolAlgDeg_quadAnd2_le : boolAlgDeg quadAnd2 ≤ 2 := by decide

/-- Concrete proof that `quadAnd4` has algebraic degree at most `2`. -/
theorem boolAlgDeg_quadAnd4_le : boolAlgDeg quadAnd4 ≤ 2 := by decide

/-- Concrete quadratic variety `W₂ = {x ∈ 𝔽₂² : x₀ x₁ = 0}` with `|W₂| = 3` and `0 ∈ W₂`. -/
@[expose] noncomputable def varAnd2 : QuadraticVariety 2 where
  origin := 0
  dir := ⊤
  quadCount := 1
  quads := ![quadAnd2]
  quads_deg := fun j => by
    fin_cases j
    exact boolAlgDeg_quadAnd2_le
  rhs := ![0]

/-- Concrete quadratic variety `W₄ = {x ∈ 𝔽₂⁴ : x₀ x₁ + x₂ x₃ = 0}` with `|W₄| = 10`, `0 ∈ W₄`. -/
@[expose] noncomputable def varAnd4 : QuadraticVariety 4 where
  origin := 0
  dir := ⊤
  quadCount := 1
  quads := ![quadAnd4]
  quads_deg := fun j => by
    fin_cases j
    exact boolAlgDeg_quadAnd4_le
  rhs := ![0]

/-- Non-vacuous finite-dimensional checks on `W₂` and `W₄`: exact cardinalities, membership of `0`,
and exact 7-point self-correction and 3-vertex sumset recovery on `quadAnd2`. -/
theorem concrete_variety_witnesses :
    0 ∈ varAnd2.carrier ∧
    varAnd2.carrier.card = 3 ∧
    0 ∈ varAnd4.carrier ∧
    varAnd4.carrier.card = 10 ∧
    (∀ w x₁ x₂ x₃ : Fin 2 → ZMod 2,
      (w + x₁) + (w + x₂) + (w + x₁ + x₂) = w ∧
      quadAnd2 w = quadAnd2 (w + x₁) + quadAnd2 (w + x₂) + quadAnd2 (w + x₃) +
        quadAnd2 (w + x₁ + x₂) + quadAnd2 (w + x₁ + x₃) + quadAnd2 (w + x₂ + x₃) +
        quadAnd2 (w + x₁ + x₂ + x₃)) := by
  have h02 : 0 ∈ varAnd2.carrier := by
    rw [QuadraticVariety.mem_carrier]
    refine ⟨trivial, fun j => by
      fin_cases j
      decide⟩
  have hc2 : varAnd2.carrier.card = 3 := by
    have hset : varAnd2.carrier = univ.filter fun x : Fin 2 → ZMod 2 => x 0 * x 1 = 0 := by
      ext x
      simp [varAnd2, quadAnd2]
    rw [hset]
    decide
  have h04 : 0 ∈ varAnd4.carrier := by
    rw [QuadraticVariety.mem_carrier]
    refine ⟨trivial, fun j => by
      fin_cases j
      decide⟩
  have hc4 : varAnd4.carrier.card = 10 := by
    have hset : varAnd4.carrier =
        univ.filter fun x : Fin 4 → ZMod 2 => x 0 * x 1 + x 2 * x 3 = 0 := by
      ext x
      simp [varAnd4, quadAnd4]
    rw [hset]
    decide
  exact ⟨h02, hc2, h04, hc4, fun w x₁ x₂ x₃ =>
    ⟨cube_three_vertices_sum w x₁ x₂,
      quad_seven_point_recovery boolAlgDeg_quadAnd2_le w x₁ x₂ x₃⟩⟩

/-! ### 2. Non-vacuous theorem instantiations on concrete dense sets -/

/-- Non-vacuous instantiation of `robust_linear_bogolyubov`, `local_koopman_von_neumann_f2_exp`,
and `quadratic_bogolyubov_f2_exp` on the half-space `A = {x ∈ 𝔽₂³ : x₀ = 0}` (`α = 1 / 2`). -/
theorem concrete_bogolyubov_instantiation :
    let A : Finset (Fin 3 → ZMod 2) := univ.filter fun x => x 0 = 0
    (∃ V : Submodule (ZMod 2) (Fin 3 → ZMod 2),
      ∀ u ∈ V, (1 / 2 : ℝ) ^ 5 * (2 : ℝ) ^ (3 * 3) ≤ (fourSumCount A u : ℝ)) ∧
    (∃ B : PureQuadraticFactor 3,
      (A.card : ℝ) / (2 : ℝ) ^ 3 - 1 / 4 ≤ B.affineDensity A ∧ B.RankAtLeast 2) ∧
    (∃ W : QuadraticVariety 3,
      W.carrier.Nonempty ∧
      ∀ w ∈ W.carrier,
        ∃ x₁ x₂ x₃ : Fin 3 → ZMod 2,
          w + x₁ ∈ A ∧ w + x₂ ∈ A ∧ w + x₃ ∈ A ∧
          w + x₁ + x₂ ∈ A ∧ w + x₁ + x₃ ∈ A ∧ w + x₂ + x₃ ∈ A ∧
          w + x₁ + x₂ + x₃ ∈ A ∧
          (w + x₁) + (w + x₂) + (w + x₁ + x₂) = w ∧
          ∀ q : (Fin 3 → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 →
            q w = q (w + x₁) + q (w + x₂) + q (w + x₃) +
              q (w + x₁ + x₂) + q (w + x₁ + x₃) + q (w + x₂ + x₃) + q (w + x₁ + x₂ + x₃)) := by
  classical
  intro A
  have hAcard : A.card = 4 := by decide
  have hdens : (1 / 2 : ℝ) ≤ (A.card : ℝ) / (2 : ℝ) ^ 3 := by
    rw [hAcard]
    norm_num
  have hA_mul : (1 / 2 : ℝ) * (2 : ℝ) ^ 3 ≤ (A.card : ℝ) := by
    rw [hAcard]
    norm_num
  let R : Finset (Fin 3 → ZMod 2) := univ.filter fun r =>
    r ≠ 0 ∧ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖
  have ⟨_, hfour⟩ := robust_linear_bogolyubov A (by norm_num : (0 : ℝ) < 1 / 2)
    hA_mul R
    (fun r hr0 hge => mem_filter.mpr ⟨mem_univ r, hr0, hge⟩)
    (fun r hr => ⟨(mem_filter.mp hr).right.left,
      by linarith [(mem_filter.mp hr).right.right,
        show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) by positivity]⟩)
  obtain ⟨B, hBd, _, _, hBr, _⟩ := PureQuadraticFactor.local_koopman_von_neumann_f2_exp A
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4) 2
  obtain ⟨W, hW_ne, _, _, hW_rec⟩ :=
    quadratic_bogolyubov_f2_exp A (by norm_num : (0 : ℝ) < 1 / 2) hdens
  exact ⟨⟨annihilatorSubmodule R, hfour⟩, ⟨B, hBd, hBr⟩, ⟨W, hW_ne, hW_rec⟩⟩

/-- Non-vacuous instantiation of `u3_inverse_f2` on the quadratic phase `(-1)^{x₀ x₁}` on `𝔽₂²`
(which has `U³`-norm equal to `1`). -/
theorem concrete_u3_inverse_instantiation :
    ∃ q : (Fin 2 → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      u3InverseBound (1 / 2) ≤
        ‖𝔼 x : Fin 2 → ZMod 2, zmod2SignC (quadAnd2 x) * zmod2SignC (q x)‖ := by
  have hf : ∀ x : Fin 2 → ZMod 2, ‖zmod2SignC (quadAnd2 x)‖ ≤ 1 := fun x => by
    rw [norm_zmod2SignC]
  have hu3 : gowersNorm 3 (fun x : Fin 2 → ZMod 2 => zmod2SignC (quadAnd2 x)) = 1 := by
    have hall : ∀ (h : Fin 3 → (Fin 2 → ZMod 2)) (x : Fin 2 → ZMod 2),
        iterMulDeriv h (fun y : Fin 2 → ZMod 2 => zmod2SignC (quadAnd2 y)) x = 1 := fun h x => by
      have hconj : ∀ a : ZMod 2, (starRingEnd ℂ) (zmod2SignC a) = zmod2SignC a := fun a => by
        unfold zmod2SignC
        simp
      have h1_idx : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
      have h2_idx : ((Fin.succ (0 : Fin 1)).succ : Fin 3) = 2 := rfl
      simp only [iterMulDeriv_succ, iterMulDeriv_zero, mulDeriv_apply, hconj,
        ← zmod2SignC_add, h1_idx, h2_idx]
      have h7 := quad_seven_point_recovery boolAlgDeg_quadAnd2_le x (h 0) (h 1) (h 2)
      have hsum : quadAnd2 (x + h 0 + h 1 + h 2) + quadAnd2 (x + h 0 + h 1) +
          (quadAnd2 (x + h 0 + h 2) + quadAnd2 (x + h 0)) +
          (quadAnd2 (x + h 1 + h 2) + quadAnd2 (x + h 1) +
            (quadAnd2 (x + h 2) + quadAnd2 x)) = 0 := by
        have hrearr :
            quadAnd2 (x + h 0 + h 1 + h 2) + quadAnd2 (x + h 0 + h 1) +
              (quadAnd2 (x + h 0 + h 2) + quadAnd2 (x + h 0)) +
              (quadAnd2 (x + h 1 + h 2) + quadAnd2 (x + h 1) +
                (quadAnd2 (x + h 2) + quadAnd2 x)) =
            quadAnd2 x + (quadAnd2 (x + h 0) + quadAnd2 (x + h 1) + quadAnd2 (x + h 2) +
              quadAnd2 (x + h 0 + h 1) + quadAnd2 (x + h 0 + h 2) + quadAnd2 (x + h 1 + h 2) +
              quadAnd2 (x + h 0 + h 1 + h 2)) := by ring
        rw [hrearr, ← h7]
        exact CharTwo.add_self_eq_zero _
      rw [hsum, zmod2SignC_zero]
    have h1 : gowersNormPow 3 (fun x : Fin 2 → ZMod 2 => zmod2SignC (quadAnd2 x)) = 1 := by
      rw [gowersNormPow_eq]
      simp_rw [hall]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul, mul_one]
      norm_num
    rw [gowersNorm_eq, h1, norm_one, Real.one_rpow]
  refine u3_inverse_f2 hf (by norm_num : (0 : ℝ) < 1 / 2) ?_
  rw [hu3]
  norm_num

/-- Positive witness for `regularisation_step`: regularising `varAnd2` at rank `3` against the
disjoint singleton `{![1, 1]}` yields a nonempty sub-variety `W'` with
`W'.carrier ⊆ varAnd2.carrier`, `W'.dir ≤ varAnd2.dir`, `W'.RankAtLeast 3`, and
`![1, 1] ∉ W'.carrier`. -/
theorem regularisation_step_subset_witness :
    ∃ W' : QuadraticVariety 2,
      W'.carrier.Nonempty ∧
      W'.carrier ⊆ varAnd2.carrier ∧
      W'.dir ≤ varAnd2.dir ∧
      W'.RankAtLeast 3 ∧
      ![(1 : ZMod 2), 1] ∉ W'.carrier := by
  have hne : varAnd2.carrier.Nonempty := ⟨0, concrete_variety_witnesses.1⟩
  obtain ⟨W', hW'_ne, hsub, hdir, _, _, hrank, _⟩ :=
    regularisation_step (R := 3) varAnd2 {![1, 1]} hne
  have hnot : ![(1 : ZMod 2), 1] ∉ varAnd2.carrier := by
    rw [QuadraticVariety.mem_carrier]
    rintro ⟨_, hq⟩
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [varAnd2, quadAnd2] using hq (0 : Fin 1))
  exact ⟨W', hW'_ne, hsub, hdir, hrank, fun hmem => hnot (hsub hmem)⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.QuadraticBogolyubov
