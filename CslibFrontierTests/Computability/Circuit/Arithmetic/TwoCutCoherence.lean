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
`X 0 ^ 3 * X 1 ^ 2` over `ℚ` in two variables, exercises the public module interface of
`TwoCutCoherence.Basic` and `TwoCutCoherence.SecondDerivative` under ordinary `module`
encapsulation (without `import all`), and verifies infeasible and boundary cases (non-homogeneous
polynomials, degree-`0` ABPs, out-of-order degree cuts, and non-quintic second derivatives).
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

/-- An `ℕ∞` value bounded by `1` and nonzero equals `1`. -/
private lemma enat_eq_one_of_le_one_of_ne_zero {x : ℕ∞} (hle : x ≤ 1) (hne0 : x ≠ 0) : x = 1 :=
  le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne0)

/-- The two-cut coherence complexity `C_{1,3}(X 0 ^ 3 * X 1 ^ 2)` equals `1`. -/
theorem twoCutComplexity_quintic : twoCutComplexity 1 3 5 quintic = 1 := by
  have hle : twoCutComplexity 1 3 5 quintic ≤ 1 := by
    calc
      twoCutComplexity 1 3 5 quintic ≤ minABPWidth 5 quintic :=
        twoCutComplexity_le_minABPWidth (by omega) (by omega) (by omega) quintic
      _ ≤ quinticABP.internalWidth := minABPWidth_le quinticABP polynomial_quinticABP
      _ = 1 := by rw [internalWidth_quinticABP]; rfl
  have hne0 : twoCutComplexity 1 3 5 quintic ≠ 0 := by
    intro h0
    have hw : HasTwoCutWidth 1 3 5 quintic 0 := twoCutComplexity_le_iff.mp h0.le
    rw [hasTwoCutWidth_iff] at hw
    obtain ⟨_, _, _, _, _, _, _, _, hfeq⟩ := hw
    exact quintic_ne_zero (by simpa using hfeq)
  exact enat_eq_one_of_le_one_of_ne_zero hle hne0

/-- The one-cut complexity `C_3(X 0 ^ 3 * X 1 ^ 2)` equals `1`. -/
theorem oneCutComplexity_quintic : oneCutComplexity 3 5 quintic = 1 := by
  have hle : oneCutComplexity 3 5 quintic ≤ 1 :=
    (le_max_right _ _).trans <|
      (max_oneCutComplexity_le_twoCutComplexity 1 3 5 quintic).trans_eq twoCutComplexity_quintic
  have hne0 : oneCutComplexity 3 5 quintic ≠ 0 := by
    intro h0
    have hw : HasOneCutWidth 3 5 quintic 0 := oneCutComplexity_le_iff.mp h0.le
    rw [hasOneCutWidth_iff] at hw
    obtain ⟨_, _, _, _, _, hfeq⟩ := hw
    exact quintic_ne_zero (by simpa using hfeq)
  exact enat_eq_one_of_le_one_of_ne_zero hle hne0

/-- The minimum internal homogeneous ABP width of `X 0 ^ 3 * X 1 ^ 2` equals `1`. -/
theorem minABPWidth_quintic : minABPWidth 5 quintic = 1 := by
  have hge : 1 ≤ minABPWidth 5 quintic := by
    rw [← twoCutComplexity_quintic]
    exact twoCutComplexity_le_minABPWidth (by omega) (by omega) (by omega) quintic
  have hle : minABPWidth 5 quintic ≤ 1 := by
    calc
      minABPWidth 5 quintic ≤ quinticABP.internalWidth :=
        minABPWidth_le quinticABP polynomial_quinticABP
      _ = 1 := by rw [internalWidth_quinticABP]; rfl
  exact le_antisymm hle hge

/-- The three-factor product rank `S_{(1,2,2)}(X 0 ^ 3 * X 1 ^ 2)` equals `1`. -/
theorem threeFactorProductRank_quintic : threeFactorProductRank 1 3 5 quintic = 1 := by
  have hcmp := twoCutComplexity_le_threeFactorProductRank_le_sq 1 3 5 quintic
  rw [twoCutComplexity_quintic, one_pow] at hcmp
  exact le_antisymm hcmp.2 hcmp.1

/-- Direct construction of a three-factor width-`1` witness via `hasThreeFactorWidth_iff` and
`threeFactorProductRank_le`. -/
example : threeFactorProductRank 1 3 5 quintic ≤ 1 := by
  refine threeFactorProductRank_le (hasThreeFactorWidth_iff.mpr
    ⟨by omega, by omega, fun _ ↦ X 0, fun _ ↦ X 0 ^ 2, fun _ ↦ X 1 ^ 2, ?_, ?_, ?_, ?_⟩)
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
theorem dirDerivSq_X_zero_sq :
    dirDerivSq (fun _ : Fin 2 ↦ (1 : ℚ)) (X 0 ^ 2) = C 2 := by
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
      secondDerivSliceMax_le_three_mul_twoCutComplexity quintic
    _ = 3 := by rw [twoCutComplexity_quintic, mul_one]

/-- Quintic second-derivative completeness bound applied over `ℚ`. -/
example :
    twoCutComplexity 1 3 5 quintic ≤
      oneCutComplexity 3 5 quintic * secondDerivSliceMax quintic +
        2 * (oneCutComplexity 3 5 quintic) ^ 2 :=
  twoCutComplexity_le_completeness_bound quintic

/-! ### Infeasible and boundary witnesses -/

/-- The non-homogeneous polynomial `1 + X 0` in two variables over `ℚ`. -/
def nonHomog : MvPolynomial (Fin 2) ℚ :=
  1 + X 0

/-- `1 + X 0` is not homogeneous of any degree `d`. -/
theorem not_isHomogeneous_nonHomog (d : ℕ) : ¬ nonHomog.IsHomogeneous d := by
  intro hd
  have h0 : nonHomog.coeff 0 = 1 := by
    simp [nonHomog, coeff_X, (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
  have h1 : nonHomog.coeff (Finsupp.single 0 1) = 1 := by
    simp [nonHomog, coeff_one, coeff_X]
  have hd0 : (0 : Fin 2 →₀ ℕ).degree = d := by
    have hmem : (0 : Fin 2 →₀ ℕ) ∈ nonHomog.support :=
      mem_support_iff.mpr (by rw [h0]; exact one_ne_zero)
    rw [Finsupp.degree_apply]
    exact (hd.degree_eq_sum_deg_support hmem).symm
  have hd1 : (Finsupp.single (0 : Fin 2) 1).degree = d := by
    have hmem : Finsupp.single (0 : Fin 2) 1 ∈ nonHomog.support :=
      mem_support_iff.mpr (by rw [h1]; exact one_ne_zero)
    rw [Finsupp.degree_apply]
    exact (hd.degree_eq_sum_deg_support hmem).symm
  simp only [map_zero, Finsupp.degree_single] at hd0 hd1
  omega

/-- Non-homogeneous `1 + X 0` has `oneCutComplexity k d (1 + X 0) = ⊤`. -/
theorem oneCutComplexity_nonHomog (k d : ℕ) : oneCutComplexity k d nonHomog = ⊤ := by
  by_contra h
  exact not_isHomogeneous_nonHomog d (oneCutComplexity_ne_top_iff.mp h).2

/-- Non-homogeneous `1 + X 0` has `twoCutComplexity k l d (1 + X 0) = ⊤`. -/
theorem twoCutComplexity_nonHomog (k l d : ℕ) : twoCutComplexity k l d nonHomog = ⊤ := by
  by_contra h
  exact not_isHomogeneous_nonHomog d (twoCutComplexity_ne_top_iff.mp h).2.2

/-- Non-homogeneous `1 + X 0` has `minABPWidth d (1 + X 0) = ⊤`. -/
theorem minABPWidth_nonHomog (d : ℕ) : minABPWidth d nonHomog = ⊤ := by
  by_contra h
  obtain ⟨A, hA⟩ := minABPWidth_ne_top_iff.mp h
  exact not_isHomogeneous_nonHomog d (hA ▸ A.isHomogeneous_polynomial)

/-- Non-homogeneous `1 + X 0` has `threeFactorProductRank k l d (1 + X 0) = ⊤`. -/
theorem threeFactorProductRank_nonHomog (k l d : ℕ) :
    threeFactorProductRank k l d nonHomog = ⊤ := by
  by_contra h
  exact not_isHomogeneous_nonHomog d (threeFactorProductRank_ne_top_iff.mp h).2.2

/-- Every degree-`0` homogeneous ABP computes the constant polynomial `1`. -/
theorem polynomial_eq_one_of_deg_zero (A : HomogeneousABP ℚ (Fin 2) 0) : A.polynomial = 1 := by
  rw [HomogeneousABP.polynomial_eq]
  have huniv : (Finset.univ : Finset (Fin (A.width 0))) = {⟨0, A.width_zero ▸ Nat.one_pos⟩} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun i _ ↦
      Fin.ext (Nat.lt_one_iff.1 (A.width_zero ▸ i.isLt))⟩
  rw [huniv, Finset.sum_singleton, Finset.sum_singleton, HomogeneousABP.pathPoly_zero]
  simp

/-- At degree `0`, `C 2` is not computed by any homogeneous ABP, so `minABPWidth 0 (C 2) = ⊤`. -/
theorem minABPWidth_zero_C_two : minABPWidth 0 (C 2 : MvPolynomial (Fin 2) ℚ) = ⊤ := by
  by_contra h
  obtain ⟨A, hA⟩ := minABPWidth_ne_top_iff.mp h
  have h1 : (1 : MvPolynomial (Fin 2) ℚ) = C 2 := (polynomial_eq_one_of_deg_zero A).symm.trans hA
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℚ))) h1
  norm_num at hev

/-- At degree `0`, `0` is not computed by any homogeneous ABP, so `minABPWidth 0 0 = ⊤`. -/
theorem minABPWidth_zero_zero : minABPWidth 0 (0 : MvPolynomial (Fin 2) ℚ) = ⊤ := by
  by_contra h
  obtain ⟨A, hA⟩ := minABPWidth_ne_top_iff.mp h
  have h1 : (1 : MvPolynomial (Fin 2) ℚ) = 0 := (polynomial_eq_one_of_deg_zero A).symm.trans hA
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℚ))) h1
  norm_num at hev

/-- At degree `0`, `1` is computed by the trivial degree-`0` ABP (which has no internal layers),
giving `minABPWidth 0 1 = 0` (distinct from `minABPWidth 0 (C 2) = ⊤`). -/
theorem minABPWidth_zero_one : minABPWidth 0 (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
  let A₀ : HomogeneousABP ℚ (Fin 2) 0 :=
    { width := fun _ ↦ 1
      width_zero := rfl
      width_deg := rfl
      weight := fun _ _ ↦ 0 }
  have hle : minABPWidth 0 (1 : MvPolynomial (Fin 2) ℚ) ≤ A₀.internalWidth :=
    minABPWidth_le A₀ (polynomial_eq_one_of_deg_zero A₀)
  have hwid : A₀.internalWidth = 0 := by
    rw [HomogeneousABP.internalWidth_eq]
    decide
  rw [hwid] at hle
  exact le_antisymm hle zero_le

/-- Out-of-order cut `k = 5, d = 3` is rejected even for `X 0 ^ 5` (no `Nat.sub` truncation). -/
theorem not_hasOneCutWidth_out_of_order :
    ¬ HasOneCutWidth 5 3 (X 0 ^ 5 : MvPolynomial (Fin 2) ℚ) 1 := by
  intro h
  rw [hasOneCutWidth_iff] at h
  omega

/-- Out-of-order cut `k = 5, d = 3` gives `oneCutComplexity 5 3 (X 0 ^ 5) = ⊤`. -/
theorem oneCutComplexity_out_of_order :
    oneCutComplexity 5 3 (X 0 ^ 5 : MvPolynomial (Fin 2) ℚ) = ⊤ := by
  by_contra h
  have hk := (oneCutComplexity_ne_top_iff.mp h).1
  omega

/-- Even for `0`, an out-of-order cut `k = 5, d = 3` gives `⊤`, whereas a valid cut gives `0`. -/
theorem oneCutComplexity_zero_out_of_order :
    oneCutComplexity 5 3 (0 : MvPolynomial (Fin 2) ℚ) = ⊤ := by
  by_contra h
  have hk := (oneCutComplexity_ne_top_iff.mp h).1
  omega

/-- Out-of-order two-cut parameters `k = 3, l = 1, d = 5` fail `HasTwoCutWidth`. -/
theorem not_hasTwoCutWidth_out_of_order : ¬ HasTwoCutWidth 3 1 5 quintic 1 := by
  intro h
  rw [hasTwoCutWidth_iff] at h
  omega

/-- Out-of-order two-cut parameters `k = 3, l = 1, d = 5` yield `twoCutComplexity = ⊤`. -/
theorem twoCutComplexity_out_of_order : twoCutComplexity 3 1 5 quintic = ⊤ := by
  by_contra h
  have hkl := (twoCutComplexity_ne_top_iff.mp h).1
  omega

/-- Out-of-order three-factor parameters `k = 3, l = 1, d = 5` fail `HasThreeFactorWidth`. -/
theorem not_hasThreeFactorWidth_out_of_order : ¬ HasThreeFactorWidth 3 1 5 quintic 1 := by
  intro h
  rw [hasThreeFactorWidth_iff] at h
  omega

/-- Out-of-order three-factor parameters `k = 3, l = 1, d = 5` yield
`threeFactorProductRank = ⊤`. -/
theorem threeFactorProductRank_out_of_order : threeFactorProductRank 3 1 5 quintic = ⊤ := by
  by_contra h
  have hkl := (threeFactorProductRank_ne_top_iff.mp h).1
  omega

/-- Two-cut parameters `k = 1, l = 6, d = 5` (`k ≤ l`, `l > d`) fail `HasTwoCutWidth` even for
`X 0 ^ 6` (guarding `l ≤ d` against `d - l = 0` truncation independently of `k ≤ l`). -/
theorem not_hasTwoCutWidth_second_cut_gt_deg :
    ¬ HasTwoCutWidth 1 6 5 (X 0 ^ 6 : MvPolynomial (Fin 2) ℚ) 1 := by
  intro h
  rw [hasTwoCutWidth_iff] at h
  omega

/-- Two-cut parameters `k = 1, l = 6, d = 5` (`k ≤ l`, `l > d`) yield `twoCutComplexity = ⊤`. -/
theorem twoCutComplexity_second_cut_gt_deg :
    twoCutComplexity 1 6 5 (X 0 ^ 6 : MvPolynomial (Fin 2) ℚ) = ⊤ := by
  by_contra h
  have hld := (twoCutComplexity_ne_top_iff.mp h).2.1
  omega

/-- Three-factor parameters `k = 1, l = 6, d = 5` (`k ≤ l`, `l > d`) fail `HasThreeFactorWidth`
even for `X 0 ^ 6` (guarding `l ≤ d` independently of `k ≤ l`). -/
theorem not_hasThreeFactorWidth_second_cut_gt_deg :
    ¬ HasThreeFactorWidth 1 6 5 (X 0 ^ 6 : MvPolynomial (Fin 2) ℚ) 1 := by
  intro h
  rw [hasThreeFactorWidth_iff] at h
  omega

/-- Three-factor parameters `k = 1, l = 6, d = 5` (`k ≤ l`, `l > d`) yield
`threeFactorProductRank = ⊤`. -/
theorem threeFactorProductRank_second_cut_gt_deg :
    threeFactorProductRank 1 6 5 (X 0 ^ 6 : MvPolynomial (Fin 2) ℚ) = ⊤ := by
  by_contra h
  have hld := (threeFactorProductRank_ne_top_iff.mp h).2.1
  omega

/-- When `∂_u^2 f` is not homogeneous of degree `3` (e.g. `f = X 0 ^ 2`, where
`∂_{(1,1)}^2 (X 0 ^ 2) = C 2`), `secondDerivSliceMax f` evaluates to `⊤` rather than `0`. -/
theorem secondDerivSliceMax_quadric :
    secondDerivSliceMax (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = ⊤ := by
  have htop : oneCutComplexity 1 3 (dirDerivSq (fun _ : Fin 2 ↦ (1 : ℚ)) (X 0 ^ 2)) = ⊤ := by
    rw [dirDerivSq_X_zero_sq]
    by_contra h
    have hdeg3 : (C 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 3 :=
      (oneCutComplexity_ne_top_iff.mp h).2
    have hdeg0 : (C 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := isHomogeneous_C (Fin 2) (2 : ℚ)
    have hne : (C 2 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ℚ))) h0
      norm_num at hev
    have := hdeg3.inj_right hdeg0 hne
    omega
  exact top_unique <|
    htop ▸ oneCutComplexity_dirDerivSq_le_secondDerivSliceMax (X 0 ^ 2) (fun _ : Fin 2 ↦ (1 : ℚ))

end CslibFrontierTests.TwoCutCoherence
