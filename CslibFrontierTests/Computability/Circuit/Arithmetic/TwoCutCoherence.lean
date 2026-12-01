/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.TwoCutCoherence.SecondDerivative

import Mathlib.Data.Rat.Cast.CharZero

/-!
# Representative module client for two-cut coherence and second-derivative bounds

Constructs a concrete width-one homogeneous degree-`5` algebraic branching program computing
`X 0 ^ 3 * X 1 ^ 2` over `ℚ` in two variables, and exercises the public module interface of
`TwoCutCoherence.Basic` and `TwoCutCoherence.SecondDerivative` under ordinary `module`
encapsulation (without `import all`).
-/

public section

noncomputable section

namespace CslibFrontierTests.TwoCutCoherence

open Cslib.Circuits.Arithmetic MvPolynomial

/-- A concrete homogeneous quintic form `X 0 ^ 3 * X 1 ^ 2` in two variables over `ℚ`. -/
def quintic : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ 3 * X 1 ^ 2

/-- `quintic` is homogeneous of degree `5`. -/
theorem isHomogeneous_quintic : quintic.IsHomogeneous 5 := by
  simpa [quintic] using
    ((isHomogeneous_X ℚ (0 : Fin 2)).pow 3).mul ((isHomogeneous_X ℚ (1 : Fin 2)).pow 2)

/-- `quintic` is nonzero, since it evaluates to `1` at `(1, 1)`. -/
theorem quintic_ne_zero : quintic ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ))) h
  simp [quintic] at hev

/-- A width-one homogeneous degree-`5` ABP whose first three layers read `X 0` and last two layers
read `X 1`. -/
def quinticABP : HomogeneousABP ℚ (Fin 2) 5 where
  width := fun _ ↦ 1
  width_zero := rfl
  width_deg := rfl
  weight := fun k x ↦ Matrix.of fun _ _ ↦ if x = (if k < 3 then 0 else 1) then 1 else 0

/-- `quinticABP` computes `X 0 ^ 3 * X 1 ^ 2`. -/
theorem polynomial_quinticABP : quinticABP.polynomial = quintic := by
  have huniv : ∀ (k : ℕ) (j : Fin (quinticABP.width k)), Finset.univ = {j} := fun k j ↦
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun i _ ↦
      Fin.ext ((Nat.lt_one_iff.1 i.isLt).trans (Nat.lt_one_iff.1 j.isLt).symm)⟩
  have h0 : (Finset.univ : Finset (Fin (quinticABP.width 0))) = {⟨0, Nat.one_pos⟩} := huniv 0 _
  have h1 : (Finset.univ : Finset (Fin (quinticABP.width 1))) = {⟨0, Nat.one_pos⟩} := huniv 1 _
  have h2 : (Finset.univ : Finset (Fin (quinticABP.width 2))) = {⟨0, Nat.one_pos⟩} := huniv 2 _
  have h3 : (Finset.univ : Finset (Fin (quinticABP.width 3))) = {⟨0, Nat.one_pos⟩} := huniv 3 _
  have h4 : (Finset.univ : Finset (Fin (quinticABP.width 4))) = {⟨0, Nat.one_pos⟩} := huniv 4 _
  have h5 : (Finset.univ : Finset (Fin (quinticABP.width 5))) = {⟨0, Nat.one_pos⟩} := huniv 5 _
  rw [HomogeneousABP.polynomial_eq, h0, Finset.sum_singleton, h5, Finset.sum_singleton,
    HomogeneousABP.pathPoly_succ, h4, Finset.sum_singleton,
    HomogeneousABP.pathPoly_succ, h3, Finset.sum_singleton,
    HomogeneousABP.pathPoly_succ, h2, Finset.sum_singleton,
    HomogeneousABP.pathPoly_succ, h1, Finset.sum_singleton,
    HomogeneousABP.pathPoly_succ, h0, Finset.sum_singleton,
    HomogeneousABP.pathPoly_zero]
  simp only [↓reduceIte, one_mul, HomogeneousABP.edge_eq, Fin.sum_univ_two, quinticABP,
    Matrix.of_apply, quintic]
  norm_num
  ring

/-- Every internal layer of `quinticABP` has width `1`, so `quinticABP.internalWidth = 1`. -/
theorem internalWidth_quinticABP : quinticABP.internalWidth = 1 := by
  rw [HomogeneousABP.internalWidth_eq]
  decide

/-- The two-cut coherence complexity `C_{1,3}(X 0 ^ 3 * X 1 ^ 2)` equals `1`. -/
theorem twoCutComplexity_quintic : twoCutComplexity 1 3 5 quintic = 1 := by
  have hle : twoCutComplexity 1 3 5 quintic ≤ 1 := by
    calc
      twoCutComplexity 1 3 5 quintic ≤ minABPWidth 5 quintic :=
        twoCutComplexity_le_minABPWidth (by omega) (by omega) (by omega)
          ⟨quinticABP, polynomial_quinticABP⟩
      _ ≤ quinticABP.internalWidth := minABPWidth_le quinticABP polynomial_quinticABP
      _ = 1 := internalWidth_quinticABP
  have hne0 : twoCutComplexity 1 3 5 quintic ≠ 0 := by
    intro h0
    have hw := hasTwoCutWidth_twoCutComplexity isHomogeneous_quintic (by omega : 1 ≤ 3)
      (by omega : 3 ≤ 5)
    rw [h0, hasTwoCutWidth_iff] at hw
    obtain ⟨_, _, _, _, _, _, hfeq⟩ := hw
    exact quintic_ne_zero (by simpa using hfeq)
  omega

/-- The minimum internal homogeneous ABP width of `X 0 ^ 3 * X 1 ^ 2` equals `1`. -/
theorem minABPWidth_quintic : minABPWidth 5 quintic = 1 := by
  have hge : 1 ≤ minABPWidth 5 quintic := by
    rw [← twoCutComplexity_quintic]
    exact twoCutComplexity_le_minABPWidth (by omega) (by omega) (by omega)
      ⟨quinticABP, polynomial_quinticABP⟩
  have hle : minABPWidth 5 quintic ≤ 1 :=
    (minABPWidth_le quinticABP polynomial_quinticABP).trans_eq internalWidth_quinticABP
  omega

/-- The three-factor product rank `S_{(1,2,2)}(X 0 ^ 3 * X 1 ^ 2)` equals `1`. -/
theorem threeFactorProductRank_quintic : threeFactorProductRank 1 3 5 quintic = 1 := by
  have hcmp := twoCutComplexity_le_threeFactorProductRank_le_sq isHomogeneous_quintic
    (by omega : 1 ≤ 3) (by omega : 3 ≤ 5)
  rw [twoCutComplexity_quintic] at hcmp
  omega

/-- Direct construction of a three-factor width-`1` witness via `hasThreeFactorWidth_iff` and
`threeFactorProductRank_le`. -/
example : threeFactorProductRank 1 3 5 quintic ≤ 1 := by
  refine threeFactorProductRank_le (hasThreeFactorWidth_iff.mpr
    ⟨fun _ ↦ X 0, fun _ ↦ X 0 ^ 2, fun _ ↦ X 1 ^ 2, ?_, ?_, ?_, ?_⟩)
  · intro _; exact isHomogeneous_X ℚ 0
  · intro _; simpa using (isHomogeneous_X ℚ (0 : Fin 2)).pow 2
  · intro _; simpa using (isHomogeneous_X ℚ (1 : Fin 2)).pow 2
  · simp [quintic]; ring

/-- Membership in `twoCutEndpointSpan` via `twoCutEndpointSpan_eq_span`. -/
example :
    quintic ∈ twoCutEndpointSpan 1 3 5
      (Submodule.span ℚ {(⟨X 0, isHomogeneous_X ℚ 0⟩ : homogeneousSubmodule (Fin 2) ℚ 1)})
      (Submodule.span ℚ
        {(⟨X 1 ^ 2, by simpa using (isHomogeneous_X ℚ (1 : Fin 2)).pow 2⟩ :
          homogeneousSubmodule (Fin 2) ℚ (5 - 3))}) := by
  rw [twoCutEndpointSpan_eq_span]
  refine Submodule.subset_span ?_
  refine ⟨⟨X 0, isHomogeneous_X ℚ 0⟩, Submodule.subset_span rfl,
    ⟨X 0 ^ 2, by simpa using (isHomogeneous_X ℚ (0 : Fin 2)).pow 2⟩,
    ⟨X 1 ^ 2, by simpa using (isHomogeneous_X ℚ (1 : Fin 2)).pow 2⟩,
    Submodule.subset_span rfl, ?_⟩
  simp only [quintic]
  ring

/-- `dirDerivSq_apply` unfolds `dirDerivSq` for ordinary `module` clients. -/
example : dirDerivSq (fun _ : Fin 2 ↦ (1 : ℚ)) (X 0 ^ 2) = C 2 := by
  rw [dirDerivSq_apply, sq, Derivation.leibniz, dirDeriv_X]
  simp only [smul_eq_mul, map_add, dirDeriv_X, map_one, mul_one, map_ofNat]
  ring

/-- `quadEvalDual_apply` evaluates `quadEvalDual` at a concrete point and quadric. -/
example :
    quadEvalDual (⊤ : Submodule ℚ (homogeneousSubmodule (Fin 2) ℚ 2)) ![2, 3]
      ⟨⟨X 0 * X 1, by
        simpa using (isHomogeneous_X ℚ (0 : Fin 2)).mul (isHomogeneous_X ℚ (1 : Fin 2))⟩,
        trivial⟩ = 6 := by
  simp only [quadEvalDual_apply, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Second-derivative slice-rank transfer bound `Δ_2(quintic) ≤ 3 C_{1,3}(quintic) = 3`. -/
theorem secondDerivSliceMax_quintic_le : secondDerivSliceMax quintic ≤ 3 := by
  calc
    secondDerivSliceMax quintic ≤ 3 * twoCutComplexity 1 3 5 quintic :=
      secondDerivSliceMax_le_three_mul_twoCutComplexity isHomogeneous_quintic
    _ = 3 := by rw [twoCutComplexity_quintic]

/-- Quintic second-derivative completeness bound applied over `ℚ`. -/
example :
    twoCutComplexity 1 3 5 quintic ≤
      oneCutComplexity 3 5 quintic * secondDerivSliceMax quintic +
        2 * (oneCutComplexity 3 5 quintic) ^ 2 :=
  twoCutComplexity_le_completeness_bound isHomogeneous_quintic

end CslibFrontierTests.TwoCutCoherence
