/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.ZeroSumMixing
public import Mathlib.LinearAlgebra.Matrix.Notation
import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.Internal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp `2 × 2` and `3 × 3` tightness witnesses for approximate bimatrix Nash mixing

Explicit matrix sharpness witnesses proving `1 / 2` and `1 / 3` barriers on Matching Pennies
([DaskalakisMehtaPapadimitriou2006]), `(3 - √5) / 2` pure-switch tightness, and exact
`1 / 2 - 1 / (3 * √6)` lower bound and attainment ([BosseByrkaMarkakis2010]).

## Main definitions

* `Cslib.GameTheory.BimatrixGame.matchingPenniesBimatrix`,
  `Cslib.GameTheory.BimatrixGame.zeroSumTightFamily`,
  `Cslib.GameTheory.BimatrixGame.dmpGoldenTightGame`,
  `Cslib.GameTheory.BimatrixGame.bbmTightGame`.

## Main results

* `Cslib.GameTheory.BimatrixGame.not_isApproxNash_lt_half_dmpProfile_matchingPennies`,
  `Cslib.GameTheory.BimatrixGame.not_isApproxNash_lt_third_of_pure_matchingPennies`,
  `Cslib.GameTheory.BimatrixGame.not_isApproxNash_lt_dmpGoldenBound_pureSwitch`,
  `Cslib.GameTheory.BimatrixGame.not_isApproxNash_lt_bbmApproxBound_bbmTightGame`,
  `Cslib.GameTheory.BimatrixGame.isApproxNash_bbmApproxBound_bbmTightGame`.

## References

* [H. Bosse, J. Byrka, and E. Markakis, *New algorithms for approximate Nash equilibria in bimatrix
  games*][BosseByrkaMarkakis2010]
* [C. Daskalakis, A. Mehta, and C. H. Papadimitriou, *A Note on Approximate Nash
  Equilibria*][DaskalakisMehtaPapadimitriou2006]
-/

public section

namespace Cslib.GameTheory.BimatrixGame

open Finset Matrix Internal

/-- `[0, 1]`-normalized `2 × 2` Matching Pennies game (`A = !![1, 0; 0, 1]`,
`B = !![0, 1; 1, 0]`). -/
@[expose] def matchingPenniesBimatrix : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![1, 0; 0, 1], !![0, 1; 1, 0]⟩

theorem matchingPenniesBimatrix_mem_Icc :
    (∀ i j, matchingPenniesBimatrix.A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i j, matchingPenniesBimatrix.B i j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [matchingPenniesBimatrix]

private lemma matchingPennies_isApproxNash_bounds {ε : ℝ} {x y : Fin 2 → ℝ}
    (h : matchingPenniesBimatrix.IsApproxNash ε x y) :
    x 0 + x 1 = 1 ∧ y 0 + y 1 = 1 ∧
      y 0 ≤ x 0 * y 0 + x 1 * y 1 + ε ∧ y 1 ≤ x 0 * y 0 + x 1 * y 1 + ε ∧
      x 1 ≤ y 0 * x 1 + y 1 * x 0 + ε ∧ x 0 ≤ y 0 * x 1 + y 1 * x 0 + ε := by
  obtain ⟨⟨hx, hbr₁⟩, ⟨hy, hbr₂⟩⟩ := isApproxNash_iff_pure.1 h
  have hall := And.intro hx.sum_eq_one (And.intro hy.sum_eq_one
    (And.intro (hbr₁ 0) (And.intro (hbr₁ 1) (And.intro (hbr₂ 0) (hbr₂ 1)))))
  simpa [matchingPenniesBimatrix, payoff₁_eq_dotProduct, payoff₂_eq_dotProduct, mulVec, vecMul,
    dotProduct, Fin.sum_univ_two] using hall

/-- **Sharp `1 / 2` barrier for DMP `(2, 1)`-support profiles**: in `matchingPenniesBimatrix`, no
profile of the DMP form `((1 / 2) • e_{i₀} + (1 / 2) • e_{i₁}, e_{j₀})` achieves `ε < 1 / 2`. -/
theorem not_isApproxNash_lt_half_dmpProfile_matchingPennies
    (i₀ i₁ j₀ : Fin 2) {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ matchingPenniesBimatrix.IsApproxNash ε
        ((1 / 2 : ℝ) • Pi.single i₀ 1 + (1 / 2 : ℝ) • Pi.single i₁ 1)
        (Pi.single j₀ 1) := by
  intro hnash
  obtain ⟨_, _, h10, h11, h20, h21⟩ := matchingPennies_isApproxNash_bounds hnash
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
       Fin.isValue] at h10 h11 h20 h21
     norm_num at h10 h11 h20 h21
     linarith)

/-- **Sharp `1 / 3` barrier when either player plays a pure strategy** against arbitrary mixed
weights on `matchingPenniesBimatrix`. -/
theorem not_isApproxNash_lt_third_of_pure_matchingPennies
    {x y : Fin 2 → ℝ}
    (hpure : (∃ i₀ : Fin 2, x = Pi.single i₀ 1) ∨ ∃ j₀ : Fin 2, y = Pi.single j₀ 1)
    {ε : ℝ} (hε : ε < 1 / 3) :
    ¬ matchingPenniesBimatrix.IsApproxNash ε x y := by
  intro hnash
  obtain ⟨hxsum, hysum, h10, h11, h20, h21⟩ := matchingPennies_isApproxNash_bounds hnash
  rcases hpure with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> fin_cases k <;>
    (simp only [Pi.single_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue] at h10 h11 h20 h21
     norm_num at h10 h11 h20 h21
     linarith)

/-- Parametric `3 × 3` zero-sum-tightness game family parameterized by `g ∈ [0, 1]`:
`A = !![0, g, 0; g, 0, 0; g, 1, 0]`, `B = !![0, g, 0; g, 1, 0; g, 0, 0]`. -/
@[expose] noncomputable def zeroSumTightFamily (g : ℝ) : BimatrixGame (Fin 3) (Fin 3) :=
  ⟨!![0, g, 0; g, 0, 0; g, 1, 0], !![0, g, 0; g, 1, 0; g, 0, 0]⟩

/-- Explicit `3 × 3` `[0, 1]`-normalized tightness witness for `(3 - √5) / 2` pure-switch mixing. -/
@[expose] noncomputable def dmpGoldenTightGame : BimatrixGame (Fin 3) (Fin 3) :=
  zeroSumTightFamily dmpGoldenBound

/-- Explicit `3 × 3` `[0, 1]`-normalized tightness witness for `1 / 2 - 1 / (3 * √6)` BBM mixing. -/
@[expose] noncomputable def bbmTightGame : BimatrixGame (Fin 3) (Fin 3) :=
  zeroSumTightFamily (1 / Real.sqrt 6)

private lemma zeroSumTightFamily_props {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i j, (zeroSumTightFamily g).A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, (zeroSumTightFamily g).B i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (zeroSumTightFamily g).zeroSumDiff.IsNash (Pi.single 0 1) (Pi.single 0 1) ∧
      (zeroSumTightFamily g).IsPureBestResponse₁ (Pi.single 0 1) 1 := by
  refine ⟨fun i j => ?_, fun i j => ?_, ?_, isPureBestResponse₁_iff.2 fun i' => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [zeroSumTightFamily, hg.1, hg.2]
  · fin_cases i <;> fin_cases j <;> simp [zeroSumTightFamily, hg.1, hg.2]
  · obtain ⟨hx_opt, hy_opt⟩ := isMaximinOptimal_and_isMinimaxOptimal_of_feasible
      (⟨isMixedStrategy_single 0, fun j => by
          fin_cases j <;> simp [zeroSumTightFamily, vecMul, dotProduct, Fin.sum_univ_three]⟩ :
        IsMaximinFeasible ((zeroSumTightFamily g).A - (zeroSumTightFamily g).B) (Pi.single 0 1) 0)
      (⟨isMixedStrategy_single 0, fun i => by
          fin_cases i <;> simp [zeroSumTightFamily, mulVec, dotProduct, Fin.sum_univ_three]⟩ :
        IsMinimaxFeasible ((zeroSumTightFamily g).A - (zeroSumTightFamily g).B) (Pi.single 0 1) 0)
    exact isNash_zeroSum_of_lpOptimal hx_opt hy_opt
  · fin_cases i' <;> simp [zeroSumTightFamily, mulVec, dotProduct, Fin.sum_univ_three, hg.1]

private lemma zeroSumTightFamily_payoffs (g α δ : ℝ) :
    let G := zeroSumTightFamily g
    let x : Fin 3 → ℝ := mixPure α (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    let y : Fin 3 → ℝ := mixPure δ (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    (G.A *ᵥ y) 0 = δ * g ∧ (G.A *ᵥ y) 1 = (1 - δ) * g ∧ (G.A *ᵥ y) 2 = (1 - δ) * g + δ ∧
      (x ᵥ* G.B) 0 = α * g ∧ (x ᵥ* G.B) 1 = (1 - α) * g + α ∧ (x ᵥ* G.B) 2 = 0 ∧
      G.payoff₁ x y = (1 - α) * (δ * g) + α * ((1 - δ) * g) ∧
      G.payoff₂ x y = (1 - δ) * (α * g) + δ * ((1 - α) * g + α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [zeroSumTightFamily, payoff₁_eq_dotProduct, payoff₂_eq_dotProduct, mixPure_apply,
      mulVec, vecMul, dotProduct, Fin.sum_univ_three, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_two, tail_cons, vecHead, empty_val', cons_val_fin_one,
      Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
      zero_add, zero_mul] <;>
    ring

private lemma zeroSumTightFamily_regrets (g α δ : ℝ) :
    let G := zeroSumTightFamily g
    let x : Fin 3 → ℝ := mixPure α (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    let y : Fin 3 → ℝ := mixPure δ (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    (G.A *ᵥ y) 2 - G.payoff₁ x y = (1 - δ) * (1 - α) * g + δ * (1 - (1 - α) * g) ∧
      (x ᵥ* G.B) 1 - G.payoff₂ x y = (1 - δ) * ((1 - α) * g + α * (1 - g)) := by
  obtain ⟨_, _, hAy2, _, hxB1, _, hp1, hp2⟩ := zeroSumTightFamily_payoffs g α δ
  dsimp only
  rw [hAy2, hp1, hxB1, hp2]
  exact ⟨by ring, by ring⟩

private lemma zeroSumTightFamily_max_payoffs {g α δ : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    let G := zeroSumTightFamily g
    let x : Fin 3 → ℝ := mixPure α (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    let y : Fin 3 → ℝ := mixPure δ (Pi.single (0 : Fin 3) 1) (1 : Fin 3)
    (∀ i, (G.A *ᵥ y) i ≤ (G.A *ᵥ y) 2) ∧ ∀ j, (x ᵥ* G.B) j ≤ (x ᵥ* G.B) 1 := by
  obtain ⟨hAy0, hAy1, hAy2, hxB0, hxB1, hxB2, _, _⟩ := zeroSumTightFamily_payoffs g α δ
  refine ⟨fun i => ?_, fun j => ?_⟩
  · fin_cases i <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
       nlinarith [hAy0, hAy1, hAy2, hg.1, hg.2, hδ.1, hδ.2])
  · fin_cases j <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
       nlinarith [hxB0, hxB1, hxB2, hg.1, hg.2, hα.1, hα.2])

/-- `dmpGoldenTightGame` has payoffs in `[0, 1]` and `(e_0, e_0)` is an exact Nash equilibrium of
`dmpGoldenTightGame.zeroSumDiff` with pure best response `1`. -/
theorem dmpGoldenTightGame_zeroSumDiff_isNash :
    (∀ i j, dmpGoldenTightGame.A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, dmpGoldenTightGame.B i j ∈ Set.Icc (0 : ℝ) 1) ∧
      dmpGoldenTightGame.zeroSumDiff.IsNash (Pi.single 0 1) (Pi.single 0 1) ∧
      dmpGoldenTightGame.IsPureBestResponse₁ (Pi.single 0 1) 1 :=
  zeroSumTightFamily_props
    ⟨by linarith [approxNash_milestone_chain], by linarith [approxNash_milestone_chain]⟩

/-- **Sharp tightness of `(3 - √5) / 2` for pure-switch `(A - B)` mixing**: in `dmpGoldenTightGame`,
for every `ε < dmpGoldenBound`, neither the zero-sum equilibrium `(e_0, e_0)` (`α = 0, δ = 0`) nor
any pure-switch profile `(e_1, mixPure δ e_0 1)` (`α = 1`, arbitrary `δ : ℝ`) is an
`ε`-approximate Nash equilibrium. -/
theorem not_isApproxNash_lt_dmpGoldenBound_pureSwitch
    {ε : ℝ} (hε : ε < dmpGoldenBound) :
    ¬ dmpGoldenTightGame.IsApproxNash ε (Pi.single 0 1) (Pi.single 0 1) ∧
      ∀ δ : ℝ,
        ¬ dmpGoldenTightGame.IsApproxNash ε (Pi.single 1 1) (mixPure δ (Pi.single 0 1) 1) := by
  have hdmp_lt_one : dmpGoldenBound < 1 := by linarith [approxNash_milestone_chain]
  refine ⟨fun hn₀ => ?_, fun δ hn₁ => ?_⟩
  · obtain ⟨⟨_, hbr₁⟩, -⟩ := isApproxNash_iff_pure.1 hn₀
    obtain ⟨hr₁, -⟩ := zeroSumTightFamily_regrets dmpGoldenBound 0 0
    simp only [mixPure_zero] at hr₁
    dsimp only [dmpGoldenTightGame] at hbr₁
    linarith [hbr₁ 2, hr₁]
  · obtain ⟨⟨_, hbr₁⟩, ⟨_, hbr₂⟩⟩ := isApproxNash_iff_pure.1 hn₁
    obtain ⟨hr₁, hr₂⟩ := zeroSumTightFamily_regrets dmpGoldenBound 1 δ
    have hsq : dmpGoldenBound * (2 - dmpGoldenBound) = 1 - dmpGoldenBound := by
      dsimp only [dmpGoldenBound]
      linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4
    simp only [mixPure_one] at hr₁ hr₂
    dsimp only [dmpGoldenTightGame] at hbr₁ hbr₂
    nlinarith [hbr₁ 2, hbr₂ 1, hr₁, hr₂, hdmp_lt_one, hsq]

/-- `bbmTightGame` has payoffs in `[0, 1]`, `(e_0, e_0)` is an exact Nash equilibrium of
`bbmTightGame.zeroSumDiff`, `1` is a pure best response of player 1 to `e_0`, and `1` is a pure best
response of player 2 to `mixPure α e_0 1` for every `α ∈ [0, 1]`. -/
theorem bbmTightGame_zeroSumDiff_isNash :
    (∀ i j, bbmTightGame.A i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, bbmTightGame.B i j ∈ Set.Icc (0 : ℝ) 1) ∧
      bbmTightGame.zeroSumDiff.IsNash (Pi.single 0 1) (Pi.single 0 1) ∧
      bbmTightGame.IsPureBestResponse₁ (Pi.single 0 1) 1 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        bbmTightGame.IsPureBestResponse₂ (mixPure α (Pi.single 0 1) 1) 1 := by
  obtain ⟨hs6_lo, _⟩ := sqrt6_bounds
  have hg : 1 / Real.sqrt 6 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, ((div_lt_one (by linarith)).2 (by linarith)).le⟩
  obtain ⟨hA, hB, hzs, hbr₁⟩ := zeroSumTightFamily_props hg
  exact ⟨hA, hB, hzs, hbr₁, fun α hα =>
    isPureBestResponse₂_iff.2 (zeroSumTightFamily_max_payoffs hg hα ⟨le_rfl, zero_le_one⟩).2⟩

/-- **Sharp tightness of `1 / 2 - 1 / (3 * √6)` for two-sided BBM `(A - B)` mixing**: in
`bbmTightGame`, for every `α ∈ [0, 1]`, every `δ : ℝ`, and every `ε < bbmApproxBound`, the
profile `(mixPure α e_0 1, mixPure δ e_0 1)` is NOT an `ε`-approximate Nash equilibrium. -/
theorem not_isApproxNash_lt_bbmApproxBound_bbmTightGame
    {α δ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : ε < bbmApproxBound) :
    ¬ bbmTightGame.IsApproxNash ε (mixPure α (Pi.single 0 1) 1)
        (mixPure δ (Pi.single 0 1) 1) := by
  intro hnash
  obtain ⟨⟨_, hbr₁⟩, ⟨_, hbr₂⟩⟩ := isApproxNash_iff_pure.1 hnash
  obtain ⟨hs_lo, hs_hi⟩ := sqrt6_bounds
  obtain ⟨hg_eq, heps_eq⟩ := inv_sqrt6_eq
  let g : ℝ := 1 / Real.sqrt 6
  obtain ⟨hr₁, hr₂⟩ := zeroSumTightFamily_regrets g α δ
  dsimp only [bbmTightGame, g] at hbr₁ hbr₂ hr₁ hr₂
  let w₁ : ℝ := (1 - α) * g + α * (1 - g)
  let w₂ : ℝ := 1 - 2 * (1 - α) * g
  have hw₁ : 0 < w₁ := by nlinarith only [hα.1, hα.2, hs_lo, hs_hi, hg_eq]
  have hw₂ : 0 < w₂ := by nlinarith only [hα.1, hs_lo, hs_hi, hg_eq]
  have hcomb : w₁ * ((1 - δ) * (1 - α) * g + δ * (1 - (1 - α) * g)) +
      w₂ * ((1 - δ) * ((1 - α) * g + α * (1 - g))) = w₁ * (1 - (1 - α) * g) := by
    dsimp only [w₁, w₂]
    ring
  have hsq : w₁ * (1 - (1 - α) * g) - bbmApproxBound * (w₁ + w₂) =
      (g - 1 / 3) * (α - (1 - g)) ^ 2 := by
    dsimp only [bbmApproxBound, w₁, w₂, g]
    rw [heps_eq, hg_eq]
    linear_combination ((-2 * α ^ 2 + α + 1) / 36 - Real.sqrt 6 / 216) *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hge : bbmApproxBound * (w₁ + w₂) ≤ w₁ * (1 - (1 - α) * g) := by
    nlinarith only [hsq, sq_nonneg (α - (1 - g)), hs_lo, hg_eq]
  nlinarith [hcomb, hge, mul_le_mul_of_nonneg_left (show (1 - δ) * (1 - α) * g +
      δ * (1 - (1 - α) * g) ≤ ε by linarith [hbr₁ 2, hr₁]) hw₁.le,
    mul_le_mul_of_nonneg_left (show (1 - δ) * ((1 - α) * g + α * (1 - g)) ≤ ε by
      linarith [hbr₂ 1, hr₂]) hw₂.le]

/-- **Exact attainment on `bbmTightGame`**: at `αStar = 1 - 1 / √6` and `δStar = (1 - 1 / √6) / 2`,
the BBM profile `(mixPure αStar e_0 1, mixPure δStar e_0 1)` IS a `bbmApproxBound`-approximate Nash
equilibrium of `bbmTightGame`, with `bbmTightGame.maxRegret = bbmApproxBound`. -/
theorem isApproxNash_bbmApproxBound_bbmTightGame :
    let αStar := 1 - 1 / Real.sqrt 6
    let δStar := (1 - 1 / Real.sqrt 6) / 2
    let x := mixPure αStar (Pi.single 0 1) 1
    let y := mixPure δStar (Pi.single 0 1) 1
    bbmTightGame.IsApproxNash bbmApproxBound x y ∧
      bbmTightGame.maxRegret x y = bbmApproxBound := by
  obtain ⟨hs_lo, hs_hi⟩ := sqrt6_bounds
  obtain ⟨hg_eq, heps_eq⟩ := inv_sqrt6_eq
  let g : ℝ := 1 / Real.sqrt 6
  set x : Fin 3 → ℝ := mixPure (1 - g) (Pi.single 0 1) 1
  set y : Fin 3 → ℝ := mixPure ((1 - g) / 2) (Pi.single 0 1) 1
  have hg : g ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hg_eq], by linarith [hg_eq]⟩
  have hα : 1 - g ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hg.2], by linarith [hg.1]⟩
  have hδ : (1 - g) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hg.2], by linarith [hg.1]⟩
  have hx := isMixedStrategy_mixPure (isMixedStrategy_single (0 : Fin 3)) hα 1
  have hy := isMixedStrategy_mixPure (isMixedStrategy_single (0 : Fin 3)) hδ 1
  obtain ⟨hmaxA, hmaxB⟩ := zeroSumTightFamily_max_payoffs hg hα hδ
  obtain ⟨hr1, hr2⟩ := zeroSumTightFamily_regrets g (1 - g) ((1 - g) / 2)
  obtain ⟨hr1_eq, hr2_eq⟩ :
      ((zeroSumTightFamily g).A *ᵥ y) 2 - (zeroSumTightFamily g).payoff₁ x y = bbmApproxBound ∧
        (x ᵥ* (zeroSumTightFamily g).B) 1 - (zeroSumTightFamily g).payoff₂ x y =
          bbmApproxBound := by
    rw [hr1, hr2, bbmApproxBound, heps_eq, show g = Real.sqrt 6 / 6 from hg_eq]
    constructor <;>
      linear_combination (Real.sqrt 6 / 216) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hnash : bbmTightGame.IsApproxNash bbmApproxBound x y := by
    change (zeroSumTightFamily g).IsApproxNash bbmApproxBound x y
    exact isApproxNash_iff_pure.2 ⟨⟨hx, fun i => by linarith [hmaxA i, hr1_eq]⟩,
      ⟨hy, fun j => by linarith [hmaxB j, hr2_eq]⟩⟩
  refine ⟨hnash, le_antisymm (bbmTightGame.isApproxNash_iff_maxRegret_le.1 hnash).2.2 ?_⟩
  by_contra! hlt
  exact not_isApproxNash_lt_bbmApproxBound_bbmTightGame hα hlt
    (bbmTightGame.isApproxNash_iff_maxRegret_le.2 ⟨hx, hy, le_rfl⟩)

end Cslib.GameTheory.BimatrixGame
