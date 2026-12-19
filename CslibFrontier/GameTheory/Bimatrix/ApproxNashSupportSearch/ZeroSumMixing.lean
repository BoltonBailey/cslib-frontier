/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.ZeroSum
public import CslibFrontier.GameTheory.Strategic.ApproxNash
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.Internal
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-sum difference regret transfer and two-sided mixing upper bounds

Establishes pure-deviation regret transfer at an equilibrium of `G.zeroSumDiff` and parametric
two-sided mixing (`mixPure`, `bbmAdaptiveDelta`) yielding exact `(3 - √5) / 2`
([BosseByrkaMarkakis2010, Theorem 1]; [DaskalakisMehtaPapadimitriou2007]), `1 / 2 - 1 / (3 * √6)`
(`< 3 / 8`, [BosseByrkaMarkakis2010, Theorem 2]), and rational `73 / 200`
([BosseByrkaMarkakis2010, Algorithm 2]) approximate Nash equilibrium bounds ([TardosVazirani2007]).

## Main definitions

* `Cslib.GameTheory.BimatrixGame.dmpGoldenBound`, `Cslib.GameTheory.BimatrixGame.bbmApproxBound`,
  `Cslib.GameTheory.BimatrixGame.bbmRatApproxBound`: `(3 - √5) / 2`, `1 / 2 - 1 / (3 * √6)`, and
  `73 / 200`.
* `Cslib.GameTheory.BimatrixGame.zeroSumDiff`, `Cslib.GameTheory.BimatrixGame.rowRegret`,
  `Cslib.GameTheory.BimatrixGame.colRegret`, `Cslib.GameTheory.BimatrixGame.maxRegret`.
* `Cslib.GameTheory.BimatrixGame.mixPure`, `Cslib.GameTheory.BimatrixGame.bbmAdaptiveDelta`.

## Main results

* `Cslib.GameTheory.BimatrixGame.approxNash_milestone_chain`,
  `Cslib.GameTheory.BimatrixGame.isApproxNash_iff_maxRegret_le`,
  `Cslib.GameTheory.BimatrixGame.zeroSumDiff_regret_transfer`,
  `Cslib.GameTheory.BimatrixGame.isApproxNash_mixPure_of_zeroSumDiff`.
* `Cslib.GameTheory.BimatrixGame.isApproxNash_dmpGolden_of_zeroSumDiff`,
  `Cslib.GameTheory.BimatrixGame.exists_dmpGolden_isApproxNash`,
  `Cslib.GameTheory.BimatrixGame.isApproxNash_bbm_of_zeroSumDiff`,
  `Cslib.GameTheory.BimatrixGame.exists_bbm_isApproxNash`,
  `Cslib.GameTheory.BimatrixGame.isApproxNash_ratBound_of_zeroSumDiff`.

## References

* [H. Bosse, J. Byrka, and E. Markakis, *New algorithms for approximate Nash equilibria in bimatrix
  games*][BosseByrkaMarkakis2010]
* [C. Daskalakis, A. Mehta, and C. H. Papadimitriou, *Progress in Approximate Nash
  Equilibria*][DaskalakisMehtaPapadimitriou2007]
* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational
  Issues*][TardosVazirani2007]
-/

public section

namespace Cslib.GameTheory.BimatrixGame

open Finset Matrix Internal

/-! ### Milestone constants, regret certificates, and zero-sum `(A - B)` transfer -/

/-- Golden-conjugate approximation threshold `(3 - √5) / 2 ≈ 0.38197` achieved by pure-switch
refinement of an auxiliary zero-sum `(A - B)` equilibrium. -/
@[expose] noncomputable def dmpGoldenBound : ℝ := (3 - Real.sqrt 5) / 2

/-- Exact Bosse–Byrka–Markakis approximation threshold `1 / 2 - 1 / (3 * √6) ≈ 0.36392` achieved by
two-sided refinement of an auxiliary zero-sum `(A - B)` equilibrium. -/
@[expose] noncomputable def bbmApproxBound : ℝ := 1 / 2 - 1 / (3 * Real.sqrt 6)

/-- Rational approximation threshold `73 / 200 = 0.365 < 3 / 8 = 0.375` achieved by two-branch
rational `(A - B)` refinement over `ℚ`. -/
@[expose] def bbmRatApproxBound : ℚ := 73 / 200

/-- Strict chain of additive approximate Nash milestones:
`0 < 1 / 2 - 1 / (3 * √6) < 73 / 200 < 3 / 8 < (3 - √5) / 2 < 1 / 2`. -/
theorem approxNash_milestone_chain :
    0 < bbmApproxBound ∧
      bbmApproxBound < (bbmRatApproxBound : ℝ) ∧
      (bbmRatApproxBound : ℝ) < 3 / 8 ∧
      (3 / 8 : ℝ) < dmpGoldenBound ∧
      dmpGoldenBound < 1 / 2 := by
  have hs5_lo : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs5_hi : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨hs6_lo, hs6_hi⟩ := sqrt6_bounds
  have hrat : (bbmRatApproxBound : ℝ) = 73 / 200 := by norm_num [bbmRatApproxBound]
  dsimp only [bbmApproxBound, dmpGoldenBound]
  rw [inv_sqrt6_eq.2, hrat]
  exact ⟨by linarith, by linarith, by norm_num, by linarith, by linarith⟩

/-- The auxiliary zero-sum difference game `zeroSum (G.A - G.B)` in which player 1 maximizes
`G.A - G.B` and player 2 maximizes `G.B - G.A`. -/
@[expose] def zeroSumDiff {M N : Type*} (G : BimatrixGame M N) : BimatrixGame M N :=
  zeroSum (G.A - G.B)

@[simp]
theorem zeroSumDiff_swap {M N : Type*} (G : BimatrixGame M N) :
    G.swap.zeroSumDiff = G.zeroSumDiff.swap := by
  simp only [zeroSumDiff, swap_zeroSum, swap_A, swap_B, transpose_sub, neg_sub]

section RegretAndZeroSumDiff

variable {M N : Type*} [Fintype M] [Fintype N]

/-- Player 1's maximum pure-deviation regret `max_i (A y)_i - xᵀ A y` in a nonempty game. -/
@[expose] noncomputable def rowRegret [Nonempty M] (G : BimatrixGame M N)
    (x : M → ℝ) (y : N → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => (G.A *ᵥ y) i) - G.payoff₁ x y

/-- Player 2's maximum pure-deviation regret `max_j (xᵀ B)_j - xᵀ B y` in a nonempty game. -/
@[expose] noncomputable def colRegret [Nonempty N] (G : BimatrixGame M N)
    (x : M → ℝ) (y : N → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun j => (x ᵥ* G.B) j) - G.payoff₂ x y

/-- Joint pure-deviation regret certificate `max (rowRegret G x y) (colRegret G x y)`. -/
@[expose] noncomputable def maxRegret [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (x : M → ℝ) (y : N → ℝ) : ℝ :=
  max (G.rowRegret x y) (G.colRegret x y)

/-- A pair `(x, y)` is an `ε`-approximate Nash equilibrium iff both are mixed strategies and
`G.maxRegret x y ≤ ε`. -/
theorem isApproxNash_iff_maxRegret_le [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    {ε : ℝ} {x : M → ℝ} {y : N → ℝ} :
    G.IsApproxNash ε x y ↔ IsMixedStrategy x ∧ IsMixedStrategy y ∧ G.maxRegret x y ≤ ε := by
  simp only [isApproxNash_iff_pure, maxRegret, max_le_iff, rowRegret, colRegret,
    sub_le_iff_le_add', Finset.sup'_le_iff, mem_univ, true_implies]
  tauto

@[simp]
theorem rowRegret_swap [Nonempty N] (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    G.swap.rowRegret y x = G.colRegret x y := by
  simp only [rowRegret, colRegret, payoff₁_swap, swap_A, mulVec_transpose]

@[simp]
theorem colRegret_swap [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    G.swap.colRegret y x = G.rowRegret x y := by
  rw [← rowRegret_swap, swap_swap]

@[simp]
theorem maxRegret_swap [Nonempty M] [Nonempty N] (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    G.swap.maxRegret y x = G.maxRegret x y := by
  simp only [maxRegret, rowRegret_swap, colRegret_swap, max_comm]

@[simp]
theorem isApproxNash_swap (G : BimatrixGame M N) {ε : ℝ} {x : M → ℝ} {y : N → ℝ} :
    G.swap.IsApproxNash ε y x ↔ G.IsApproxNash ε x y := by
  simp only [isApproxNash_iff_pure, isMixedStrategy_iff, swap_A, swap_B, mulVec_transpose,
    vecMul_transpose, payoff₁_swap, payoff₂_swap, and_comm]

theorem isNash_zeroSumDiff_swap (G : BimatrixGame M N) {x : M → ℝ} {y : N → ℝ} :
    G.swap.zeroSumDiff.IsNash y x ↔ G.zeroSumDiff.IsNash x y := by
  rw [zeroSumDiff_swap, isNash_swap]

/-- **Regret transfer at a zero-sum `(A - B)` equilibrium**: if `(xStar, yStar)` is a Nash
equilibrium of `G.zeroSumDiff`, then player 1's gain from any pure row `i` is bounded by the
increase in player 2's payoff on row `i`, and symmetrically for player 2 on any pure column `j`. -/
theorem zeroSumDiff_regret_transfer {G : BimatrixGame M N} {xStar : M → ℝ} {yStar : N → ℝ}
    (hzs : G.zeroSumDiff.IsNash xStar yStar) :
    (∀ i : M, (G.A *ᵥ yStar) i - G.payoff₁ xStar yStar ≤
        (G.B *ᵥ yStar) i - G.payoff₂ xStar yStar) ∧
      (∀ j : N, (xStar ᵥ* G.B) j - G.payoff₂ xStar yStar ≤
        (xStar ᵥ* G.A) j - G.payoff₁ xStar yStar) := by
  obtain ⟨hx_opt, hy_opt⟩ := isNash_zeroSum_iff_lpOptimal_payoff₁.1 hzs
  have hpay : (zeroSum (G.A - G.B)).payoff₁ xStar yStar =
      G.payoff₁ xStar yStar - G.payoff₂ xStar yStar := by
    rw [payoff₁_eq_dotProduct, G.payoff₁_eq_dotProduct, G.payoff₂_eq_dotProduct, zeroSum_A,
      sub_mulVec, dotProduct_sub, dotProduct_comm yStar, dotProduct_mulVec, dotProduct_mulVec]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hi := hy_opt.isMinimaxFeasible.mulVec_le i
    rw [hpay, sub_mulVec, Pi.sub_apply] at hi
    linarith
  · have hj := hx_opt.isMaximinFeasible.le_vecMul j
    rw [hpay, vecMul_sub, Pi.sub_apply] at hj
    linarith

end RegretAndZeroSumDiff

/-! ### Parametric two-sided mixing and upper-bound schedules -/

/-- Convex combination `(1 - α) • z + α • Pi.single i 1` shifting probability mass `α` onto pure
strategy `i`. -/
@[expose] noncomputable def mixPure {ι : Type*} [DecidableEq ι]
    (α : ℝ) (z : ι → ℝ) (i : ι) : ι → ℝ :=
  (1 - α) • z + α • Pi.single i 1

@[simp]
theorem mixPure_apply {ι : Type*} [DecidableEq ι] (α : ℝ) (z : ι → ℝ) (i k : ι) :
    mixPure α z i k = (1 - α) * z k + α * (Pi.single i (1 : ℝ) : ι → ℝ) k := by
  simp [mixPure]

@[simp]
theorem mixPure_zero {ι : Type*} [DecidableEq ι] (z : ι → ℝ) (i : ι) :
    mixPure 0 z i = z := by
  ext k
  simp [mixPure]

@[simp]
theorem mixPure_one {ι : Type*} [DecidableEq ι] (z : ι → ℝ) (i : ι) :
    mixPure 1 z i = Pi.single i 1 := by
  ext k
  simp [mixPure]

/-- For `z` a mixed strategy and `α ∈ [0, 1]`, `mixPure α z i` is a mixed strategy. -/
theorem isMixedStrategy_mixPure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℝ} (hz : IsMixedStrategy z) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    IsMixedStrategy (mixPure α z i) :=
  convex_setOf_isMixedStrategy hz (isMixedStrategy_single i) (sub_nonneg.2 hα.2) hα.1
    (sub_add_cancel 1 α)

/-- Mixing `z` with a single pure strategy `i` increases support cardinality by at most `1`. -/
theorem ncard_support_mixPure_le {ι : Type*} [Finite ι] [DecidableEq ι]
    (α : ℝ) (z : ι → ℝ) (i : ι) :
    (Function.support (mixPure α z i)).ncard ≤ (Function.support z).ncard + 1 := by
  have hsub : Function.support (mixPure α z i) ⊆ insert i (Function.support z) := fun k hk => by
    by_contra hnot
    simp only [Set.mem_insert_iff, Function.mem_support, not_or, not_not] at hnot
    exact hk (by simp [mixPure_apply, hnot.1, hnot.2])
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le i _)

/-- Adaptive column-mixing weight `δ ∈ [0, 1]` equalizing the row and column regret upper bounds
in Bosse–Byrka–Markakis two-sided refinement. -/
@[expose] noncomputable def bbmAdaptiveDelta (α g₁ d : ℝ) : ℝ :=
  let t := (1 - α) * max 0 d
  let L₂ := t + α * (1 - g₁)
  let L₁₀ := (1 - α) * g₁
  if L₂ ≤ L₁₀ then 0 else (L₂ - L₁₀) / (1 + α - g₁)

private lemma bbmAdaptiveDelta_bounds {α g₁ d ε : ℝ}
    (h1α : 0 ≤ 1 - α) (hg₁_nn : 0 ≤ g₁) (hd_le : d ≤ g₁) (hε_lt_one : ε < 1)
    (hL₁₀ : (1 - α) * g₁ ≤ ε) (hden : 0 < 1 + α - g₁)
    (hquad : ((1 - α) * max 0 d + α * (1 - g₁)) * (1 - (1 - α) * max 0 d) ≤ ε * (1 + α - g₁)) :
    let t := (1 - α) * max 0 d
    let L₂ := t + α * (1 - g₁)
    let L₁₀ := (1 - α) * g₁
    let δ := bbmAdaptiveDelta α g₁ d
    δ ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - δ) * L₁₀ + δ * (1 - t) ≤ ε ∧ (1 - δ) * L₂ ≤ ε := by
  set t := (1 - α) * max 0 d
  set L₂ := t + α * (1 - g₁)
  set L₁₀ := (1 - α) * g₁
  have ht_le : t ≤ L₁₀ := mul_le_mul_of_nonneg_left (max_le hg₁_nn hd_le) h1α
  dsimp only [bbmAdaptiveDelta]
  split_ifs with hle
  · exact ⟨⟨le_rfl, zero_le_one⟩, by simpa using hL₁₀, by simpa using hle.trans hL₁₀⟩
  · have hsum : 1 - t + L₂ - L₁₀ = 1 + α - g₁ := by
      dsimp only [L₂, L₁₀]
      ring
    have h1sub : 1 - (L₂ - L₁₀) / (1 + α - g₁) = (1 - t) / (1 + α - g₁) := by
      rw [one_sub_div hden.ne']
      congr 1
      linarith
    have hle_div : L₂ * (1 - t) / (1 + α - g₁) ≤ ε := (div_le_iff₀ hden).2 hquad
    rw [h1sub]
    exact ⟨⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩,
      le_of_eq_of_le (by ring) hle_div, le_of_eq_of_le (by ring) hle_div⟩

private lemma payoffs_mixPure {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (G : BimatrixGame M N)
    (xStar : M → ℝ) (yStar : N → ℝ) (i₁ : M) (j₂ : N) (α δ : ℝ) :
    let xHat := mixPure α xStar i₁
    let yHat := mixPure δ yStar j₂
    (∀ i, (G.A *ᵥ yHat) i = (1 - δ) * (G.A *ᵥ yStar) i + δ * G.A i j₂) ∧
      G.payoff₁ xHat yHat =
        (1 - δ) * (G.payoff₁ xStar yStar + α * ((G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar)) +
          δ * ((1 - α) * (xStar ᵥ* G.A) j₂ + α * G.A i₁ j₂) ∧
      (∀ j, (xHat ᵥ* G.B) j = (1 - α) * (xStar ᵥ* G.B) j + α * G.B i₁ j) ∧
      G.payoff₂ xHat yHat =
        (1 - δ) * ((1 - α) * G.payoff₂ xStar yStar + α * (G.B *ᵥ yStar) i₁) +
          δ * (xHat ᵥ* G.B) j₂ := by
  have hAy : ∀ i, (G.A *ᵥ mixPure δ yStar j₂) i = (1 - δ) * (G.A *ᵥ yStar) i + δ * G.A i j₂ :=
    fun i => by simp [mixPure, mulVec_add, mulVec_smul, mulVec_single]
  have hxB : ∀ j, (mixPure α xStar i₁ ᵥ* G.B) j = (1 - α) * (xStar ᵥ* G.B) j + α * G.B i₁ j :=
    fun j => by simp [mixPure, add_vecMul, smul_vecMul, single_vecMul]
  refine ⟨hAy, ?_, hxB, ?_⟩
  · rw [payoff₁_eq_dotProduct, show G.A *ᵥ mixPure δ yStar j₂ = _ from funext hAy]
    simp only [mixPure, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
    sum_ring [dotProduct, vecMul, mul_add, G.payoff₁_eq_dotProduct]
  · set xHat := mixPure α xStar i₁
    rw [payoff₂_eq_dotProduct]
    simp only [mixPure, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
    congr 1
    sum_ring [hxB, dotProduct, mulVec, mul_add, G.payoff₂_eq_dotProduct]

/-- **Master parametric BBM two-sided mixing lemma**: let `(xStar, yStar)` be a Nash equilibrium of
`G.zeroSumDiff` on a `[0, 1]`-normalized game `G`, let `i₁` maximize `G.A *ᵥ yStar` with regret
`g₁` dominating player 2's column regret, let `α ∈ [0, 1]`, and let `j₂` maximize
`(mixPure α xStar i₁) ᵥ* G.B`. Whenever `(1 - α) * g₁ ≤ ε`, `0 < 1 + α - g₁`, and
`(t + α * (1 - g₁)) * (1 - t) ≤ ε * (1 + α - g₁)` for `t = (1 - α) * max 0 d`, the profile
`(mixPure α xStar i₁, mixPure (bbmAdaptiveDelta α g₁ d) yStar j₂)` is an `ε`-approximate Nash
equilibrium of `G`. -/
theorem isApproxNash_mixPure_of_zeroSumDiff {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar)
    {i₁ : M} (hi₁ : ∀ i : M, (G.A *ᵥ yStar) i ≤ (G.A *ᵥ yStar) i₁)
    (hg₂_le : ∀ j : N, (xStar ᵥ* G.B) j - G.payoff₂ xStar yStar ≤
      (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {j₂ : N} (hj₂ : ∀ j : N, (mixPure α xStar i₁ ᵥ* G.B) j ≤ (mixPure α xStar i₁ ᵥ* G.B) j₂)
    {ε : ℝ} (hε_lt_one : ε < 1)
    (hL₁₀ : (1 - α) * ((G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar) ≤ ε)
    (hden : 0 < 1 + α - ((G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar))
    (hquad :
      let g₁ := (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar
      let t := (1 - α) * max 0 ((xStar ᵥ* G.B) j₂ - G.payoff₂ xStar yStar)
      (t + α * (1 - g₁)) * (1 - t) ≤ ε * (1 + α - g₁)) :
    G.IsApproxNash ε (mixPure α xStar i₁)
      (mixPure (bbmAdaptiveDelta α ((G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar)
        ((xStar ᵥ* G.B) j₂ - G.payoff₂ xStar yStar)) yStar j₂) := by
  have hxStar : IsMixedStrategy xStar := (isNash_iff.1 hzs).1.isMixedStrategy
  have hyStar : IsMixedStrategy yStar := (isNash_iff.1 hzs).2.isMixedStrategy
  have hxA_nn : 0 ≤ (xStar ᵥ* G.A) j₂ :=
    sum_nonneg fun i _ => mul_nonneg (hxStar.nonneg i) (hA i j₂).1
  obtain ⟨-, hu₁_nn, hu₂_nn⟩ := mulVec_le_one_and_payoffs_nonneg hA hB hxStar hyStar
  obtain ⟨htrans₁, htrans₂⟩ := zeroSumDiff_regret_transfer hzs
  set g₁ := (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar
  set d := (xStar ᵥ* G.B) j₂ - G.payoff₂ xStar yStar
  set t := (1 - α) * max 0 d
  set δ := bbmAdaptiveDelta α g₁ d
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  have hg₁_nn : 0 ≤ g₁ := sub_nonneg.2
    (G.payoff₁_eq_dotProduct xStar yStar ▸ hxStar.dotProduct_le_of_forall_le hi₁)
  obtain ⟨hδ_mem, hbound₁, hbound₂⟩ :=
    bbmAdaptiveDelta_bounds h1α hg₁_nn (hg₂_le j₂) hε_lt_one hL₁₀ hden hquad
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ_mem.2
  obtain ⟨hAyHat, hpay₁, hxHatB, hpay₂⟩ := payoffs_mixPure G xStar yStar i₁ j₂ α δ
  have hxA_j₂ : max 0 d ≤ (xStar ᵥ* G.A) j₂ := max_le hxA_nn (by linarith [htrans₂ j₂])
  refine isApproxNash_iff_pure.2
    ⟨⟨isMixedStrategy_mixPure hxStar hα i₁, fun i => ?_⟩,
     ⟨isMixedStrategy_mixPure hyStar hδ_mem j₂, fun j => ?_⟩⟩
  · rw [hAyHat i, hpay₁]
    have ht_le : t ≤ (1 - α) * (xStar ᵥ* G.A) j₂ + α * G.A i₁ j₂ := by
      dsimp only [t]
      nlinarith [hxA_j₂, (hA i₁ j₂).1, hα.1, h1α]
    dsimp only [g₁] at hbound₁ ⊢
    nlinarith [hi₁ i, (hA i j₂).2, hδ_mem.1, h1δ, ht_le, hbound₁]
  · have hgap : (mixPure α xStar i₁ ᵥ* G.B) j₂ -
        ((1 - α) * G.payoff₂ xStar yStar + α * (G.B *ᵥ yStar) i₁) ≤ t + α * (1 - g₁) := by
      rw [hxHatB j₂]
      have h1 : (1 - α) * d ≤ t := mul_le_mul_of_nonneg_left (le_max_right 0 d) h1α
      dsimp only [d] at h1
      nlinarith [(hB i₁ j₂).2, htrans₁ i₁, hα.1, h1, hu₂_nn]
    nlinarith [hj₂ j, hpay₂, hbound₂, h1δ, hgap]

private lemma bbm_schedule_active_bound {g₁ : ℝ}
    (hg_lo : bbmApproxBound < g₁) (hcap : 1 - 3 * Real.sqrt 6 / 2 + 8 * g₁ < 1) :
    let α := 1 - 3 * Real.sqrt 6 / 2 + 8 * g₁
    0 ≤ α ∧ (1 - α) * g₁ ≤ bbmApproxBound ∧ 0 < 1 + α - g₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) ((1 - α) * g₁),
        (t + α * (1 - g₁)) * (1 - t) ≤ bbmApproxBound * (1 + α - g₁) := by
  have hs_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  obtain ⟨hs_lo, hs_hi⟩ := sqrt6_bounds
  have heps : bbmApproxBound = 1 / 2 - Real.sqrt 6 / 18 := by rw [bbmApproxBound, inv_sqrt6_eq.2]
  set α : ℝ := 1 - 3 * Real.sqrt 6 / 2 + 8 * g₁ with hα_def
  have hα_pos : 0 < α := by linarith [hα_def, heps]
  have hL₁₀_le : (1 - α) * g₁ ≤ bbmApproxBound := by
    rw [heps]
    set v : ℝ := g₁ - (1 / 2 - Real.sqrt 6 / 18) with hv_def
    have hid : (1 / 2 - Real.sqrt 6 / 18) - (1 - α) * g₁ =
        8 * v ^ 2 + (8 - 43 / 18 * Real.sqrt 6) * v + (85 / 27 - 5 / 4 * Real.sqrt 6) := by
      rw [hα_def, hv_def]
      linear_combination (35 / 324) * hs_sq
    linarith only [hid, mul_pos (by linarith only [hs_hi] : 0 < 8 - 43 / 18 * Real.sqrt 6)
      (show 0 < v from by linarith only [hg_lo, heps, hv_def]), sq_nonneg v, hs_hi]
  have hden_pos : 0 < 1 + α - g₁ := by linarith [hα_def, hα_pos]
  refine ⟨hα_pos.le, hL₁₀_le, hden_pos, fun t ht => ?_⟩
  have hmid : 2 * ((1 - α) * g₁) + α * (1 - g₁) ≤ 1 := by
    have h1 : 1 - (2 * ((1 - α) * g₁) + α * (1 - g₁)) = (1 - 2 * g₁) + α * (3 * g₁ - 1) := by ring
    nlinarith [h1, hcap, hs_hi, heps, hα_pos]
  refine (quad_mix_mono ht.2 hmid).trans ?_
  set u : ℝ := g₁ - Real.sqrt 6 / 6 with hu_def
  have hsos : bbmApproxBound * (1 + α - g₁) -
      ((1 - α) * g₁ + α * (1 - g₁)) * (1 - (1 - α) * g₁) =
      u ^ 2 * (128 * (u + (-56 + 112 / 3 * Real.sqrt 6) / 256) ^ 2 +
        (8 / 3 * Real.sqrt 6 - 83 / 24)) := by
    rw [heps, hα_def, hu_def]
    linear_combination ((22 * (g₁ - Real.sqrt 6 / 6) ^ 2 + 7 * (g₁ - Real.sqrt 6 / 6)) / 12 +
      (-1 - 14 * (g₁ - Real.sqrt 6 / 6)) / 108 * Real.sqrt 6 + 1 / 648 * Real.sqrt 6 ^ 2 -
      (49 / 18) * (g₁ - Real.sqrt 6 / 6) ^ 2) * hs_sq
  have hconst : 0 < 8 / 3 * Real.sqrt 6 - 83 / 24 := by linarith only [hs_lo]
  rw [← sub_nonneg, hsos]
  positivity

private lemma bbm_schedule_bound :
    ValidSchedule bbmApproxBound (fun g₁ => min 1 (1 - 3 * Real.sqrt 6 / 2 + 8 * g₁)) := by
  intro g₁ hg_lo hg_hi
  dsimp only
  obtain ⟨hs_lo, hs_hi⟩ := sqrt6_bounds
  by_cases hcap : 1 ≤ 1 - 3 * Real.sqrt 6 / 2 + 8 * g₁
  · simp only [min_eq_left hcap]
    refine ⟨⟨zero_le_one, le_rfl⟩, by simp [approxNash_milestone_chain.1.le], by linarith,
      fun t ht => ?_⟩
    rw [le_antisymm (by simpa using ht.2) ht.1, bbmApproxBound, inv_sqrt6_eq.2]
    have hid : (1 / 2 + Real.sqrt 6 / 18) * (3 * Real.sqrt 6 / 16) - Real.sqrt 6 / 9 =
        1 / 16 - 5 / 288 * Real.sqrt 6 := by
      linear_combination (1 / 96) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [hcap] : 3 * Real.sqrt 6 / 16 ≤ g₁)
      (by linarith only [hs_lo] : 0 ≤ 1 / 2 + Real.sqrt 6 / 18), hid, hs_hi]
  · push Not at hcap
    obtain ⟨hα_nn, hL₁₀, hden, hquad⟩ := bbm_schedule_active_bound hg_lo hcap
    simpa only [min_eq_right hcap.le] using ⟨⟨hα_nn, hcap.le⟩, hL₁₀, hden, hquad⟩

private theorem exists_mixPure_isApproxNash_of_col_le {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar)
    (hle : G.colRegret xStar yStar ≤ G.rowRegret xStar yStar)
    {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hgt : ε < G.rowRegret xStar yStar)
    {αFn : ℝ → ℝ} (hsched : ValidSchedule ε αFn) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash ε x y := by
  classical
  have hxS := (isNash_iff.1 hzs).1.isMixedStrategy
  have hyS := (isNash_iff.1 hzs).2.isMixedStrategy
  obtain ⟨i₁, -, hi₁⟩ := univ.exists_max_image (fun i => (G.A *ᵥ yStar) i) univ_nonempty
  have hrow_eq : G.rowRegret xStar yStar = (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar := by
    rw [rowRegret, le_antisymm (Finset.sup'_le _ _ fun i _ => hi₁ i (mem_univ i))
      (Finset.le_sup' (fun i => (G.A *ᵥ yStar) i) (mem_univ i₁))]
  set g₁ := (G.A *ᵥ yStar) i₁ - G.payoff₁ xStar yStar
  obtain ⟨hAy_le, hu₁_nn, -⟩ := mulVec_le_one_and_payoffs_nonneg hA hB hxS hyS
  obtain ⟨hα_mem, hL₁₀, hden, hquad_all⟩ := hsched (hrow_eq ▸ hgt) (by linarith [hAy_le i₁])
  obtain ⟨j₂, -, hj₂⟩ :=
    univ.exists_max_image (fun j => (mixPure (αFn g₁) xStar i₁ ᵥ* G.B) j) univ_nonempty
  have hg₂_le : ∀ j : N, (xStar ᵥ* G.B) j - G.payoff₂ xStar yStar ≤ g₁ := fun j => by
    rw [colRegret] at hle
    linarith [Finset.le_sup' (fun j' => (xStar ᵥ* G.B) j') (mem_univ j), hle, hrow_eq]
  exact ⟨_, _, ncard_support_mixPure_le _ _ _, ncard_support_mixPure_le _ _ _,
    G.isApproxNash_mixPure_of_zeroSumDiff hA hB hzs (fun i => hi₁ i (mem_univ i)) hg₂_le hα_mem
      (fun j => hj₂ j (mem_univ j)) hε.2 hL₁₀ hden
      (hquad_all _ ⟨mul_nonneg (sub_nonneg.2 hα_mem.2) (le_max_left _ _),
        mul_le_mul_of_nonneg_left (max_le (by linarith [hε.1, hrow_eq]) (hg₂_le j₂))
          (sub_nonneg.2 hα_mem.2)⟩)⟩

private theorem exists_mixPure_isApproxNash_of_schedule {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar)
    {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) {αFn : ℝ → ℝ} (hsched : ValidSchedule ε αFn) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash ε x y := by
  by_cases hreg_le : G.maxRegret xStar yStar ≤ ε
  · exact ⟨xStar, yStar, Nat.le_succ _, Nat.le_succ _,
      G.isApproxNash_iff_maxRegret_le.2
        ⟨(isNash_iff.1 hzs).1.isMixedStrategy, (isNash_iff.1 hzs).2.isMixedStrategy, hreg_le⟩⟩
  push Not at hreg_le
  by_cases hcmp : G.colRegret xStar yStar ≤ G.rowRegret xStar yStar
  · exact exists_mixPure_isApproxNash_of_col_le G hA hB hzs hcmp hε
      (by rwa [maxRegret, max_eq_left hcmp] at hreg_le) hsched
  · push Not at hcmp
    obtain ⟨y, x, hy_supp, hx_supp, hswap_nash⟩ :=
      exists_mixPure_isApproxNash_of_col_le G.swap
        (fun j i => by simpa only [swap_A, transpose_apply] using hB i j)
        (fun j i => by simpa only [swap_B, transpose_apply] using hA i j)
        ((isNash_zeroSumDiff_swap G).2 hzs)
        (by simpa only [colRegret_swap, rowRegret_swap] using hcmp.le) hε
        (by
          rw [rowRegret_swap]
          rwa [maxRegret, max_eq_right hcmp.le] at hreg_le) hsched
    exact ⟨x, y, hx_supp, hy_supp, (isApproxNash_swap G).1 hswap_nash⟩

/-- **Pure-switch `(3 - √5) / 2` zero-sum refinement theorem** ([BosseByrkaMarkakis2010,
Theorem 1], matching the additive bound of [DaskalakisMehtaPapadimitriou2007]): from any Nash
equilibrium `(xStar, yStar)` of `G.zeroSumDiff` on a `[0, 1]`-normalized nonempty bimatrix game,
pure-switch mixing yields a `((3 - √5) / 2)`-approximate Nash equilibrium adding at most one pure
strategy to each player's support. -/
theorem isApproxNash_dmpGolden_of_zeroSumDiff {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash dmpGoldenBound x y := by
  have hdmp : dmpGoldenBound ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by linarith [approxNash_milestone_chain], by linarith [approxNash_milestone_chain]⟩
  refine exists_mixPure_isApproxNash_of_schedule G hA hB hzs hdmp (αFn := fun _ => 1)
    fun {g₁} hg_lo hg_hi => ⟨⟨zero_le_one, le_rfl⟩, by simp [hdmp.1], by linarith, fun t ht => ?_⟩
  rw [le_antisymm (by simpa using ht.2) ht.1]
  have hsq : dmpGoldenBound * (2 - dmpGoldenBound) = 1 - dmpGoldenBound := by
    dsimp only [dmpGoldenBound]
    linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4
  nlinarith [hsq, hdmp.2, hg_lo]

/-- **Unconditional `(3 - √5) / 2`-approximate Nash existence** ([BosseByrkaMarkakis2010,
Theorem 1]; [DaskalakisMehtaPapadimitriou2007]) with support growth `≤ 1` over an auxiliary
zero-sum equilibrium. -/
theorem exists_dmpGolden_isApproxNash {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (xStar : M → ℝ) (yStar : N → ℝ) (x : M → ℝ) (y : N → ℝ),
      G.zeroSumDiff.IsNash xStar yStar ∧
        (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash dmpGoldenBound x y := by
  obtain ⟨xStar, yStar, _, hx_opt, hy_opt⟩ :=
    exists_isMaximinOptimal_and_isMinimaxOptimal (G.A - G.B)
  have hzs : G.zeroSumDiff.IsNash xStar yStar := isNash_zeroSum_of_lpOptimal hx_opt hy_opt
  obtain ⟨x, y, hx_s, hy_s, hnash⟩ := G.isApproxNash_dmpGolden_of_zeroSumDiff hA hB hzs
  exact ⟨xStar, yStar, x, y, hzs, hx_s, hy_s, hnash⟩

/-- **Bosse–Byrka–Markakis `1 / 2 - 1 / (3 * √6)` (`< 3 / 8`) zero-sum refinement theorem**
([BosseByrkaMarkakis2010, Theorem 2]): from any Nash equilibrium `(xStar, yStar)` of `G.zeroSumDiff`
on a `[0, 1]`-normalized nonempty bimatrix game, two-sided mixing produces a
`bbmApproxBound`-approximate Nash equilibrium (strictly beating `3 / 8 = 0.375` and
`(3 - √5) / 2 ≈ 0.38197`) while adding at most one pure strategy to each player's support. -/
theorem isApproxNash_bbm_of_zeroSumDiff {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash bbmApproxBound x y :=
  exists_mixPure_isApproxNash_of_schedule G hA hB hzs
    ⟨approxNash_milestone_chain.1.le, by linarith [approxNash_milestone_chain]⟩ bbm_schedule_bound

/-- **Unconditional Bosse–Byrka–Markakis `1 / 2 - 1 / (3 * √6)` (`< 3 / 8`) approximate Nash
existence** ([BosseByrkaMarkakis2010, Theorem 2]): every nonempty finite `[0, 1]`-normalized
bimatrix game admits a `(1 / 2 - 1 / (3 * √6))`-approximate Nash equilibrium obtained by adding at
most one pure strategy to each support of an auxiliary zero-sum `(A - B)` equilibrium. -/
theorem exists_bbm_isApproxNash {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (xStar : M → ℝ) (yStar : N → ℝ) (x : M → ℝ) (y : N → ℝ),
      G.zeroSumDiff.IsNash xStar yStar ∧
        (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash bbmApproxBound x y := by
  obtain ⟨xStar, yStar, _, hx_opt, hy_opt⟩ :=
    exists_isMaximinOptimal_and_isMinimaxOptimal (G.A - G.B)
  have hzs : G.zeroSumDiff.IsNash xStar yStar := isNash_zeroSum_of_lpOptimal hx_opt hy_opt
  obtain ⟨x, y, hx_s, hy_s, hnash⟩ := G.isApproxNash_bbm_of_zeroSumDiff hA hB hzs
  exact ⟨xStar, yStar, x, y, hzs, hx_s, hy_s, hnash⟩

/-- **Rational `(73 / 200)` (`< 3 / 8`) zero-sum refinement theorem** (rational-arithmetic variant
of [BosseByrkaMarkakis2010, Algorithm 2]): using only the two-constant rational schedule
`α ∈ {3 / 5, 1}`, any Nash equilibrium `(xStar, yStar)` of `G.zeroSumDiff` refines to a
`(73 / 200)`-approximate (and hence `(3 / 8)`-approximate) Nash equilibrium. -/
theorem isApproxNash_ratBound_of_zeroSumDiff {M N : Type*} [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] (G : BimatrixGame M N)
    (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : M → ℝ} {yStar : N → ℝ} (hzs : G.zeroSumDiff.IsNash xStar yStar) :
    ∃ (x : M → ℝ) (y : N → ℝ),
      (Function.support x).ncard ≤ (Function.support xStar).ncard + 1 ∧
        (Function.support y).ncard ≤ (Function.support yStar).ncard + 1 ∧
        G.IsApproxNash (bbmRatApproxBound : ℝ) x y := by
  have hb : (bbmRatApproxBound : ℝ) = 73 / 200 := by norm_num [bbmRatApproxBound]
  exact exists_mixPure_isApproxNash_of_schedule G hA hB hzs
    ⟨by norm_num [bbmRatApproxBound], by norm_num [bbmRatApproxBound]⟩
    (hb.symm ▸ ratBound_schedule_bound)

end Cslib.GameTheory.BimatrixGame
