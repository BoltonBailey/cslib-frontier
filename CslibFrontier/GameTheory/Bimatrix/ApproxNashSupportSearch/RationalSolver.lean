/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Simplex.Minimax
public import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.ZeroSumMixing
import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.Internal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Executable rational `(73 / 200)` (`< 3 / 8`) bimatrix approximate Nash solver

Rational-arithmetic specialization of Bosse–Byrka–Markakis two-sided `(A - B)` refinement
([BosseByrkaMarkakis2010, Algorithm 2]) over `ℚ` with schedule `α ∈ {3 / 5, 1}`, composed with
Bland's simplex zero-sum solver `Cslib.Algorithms.Lean.Simplex.solveGame` ([MatousekGartner2007]).

## Main definitions

* `Cslib.GameTheory.BimatrixGame.argmaxFinRat`, `Cslib.GameTheory.BimatrixGame.mixPureRat`,
  `Cslib.GameTheory.BimatrixGame.bbmAdaptiveDeltaRat`,
  `Cslib.GameTheory.BimatrixGame.bbmRefineOrientedRat`,
  `Cslib.GameTheory.BimatrixGame.bbmRefineRat`,
  `Cslib.GameTheory.BimatrixGame.solveRationalApproxNash`.

## Main results

* `Cslib.GameTheory.BimatrixGame.isApproxNash_bbmRefineRat`,
  `Cslib.GameTheory.BimatrixGame.isApproxNash_solveRationalApproxNash`.

## References

* [H. Bosse, J. Byrka, and E. Markakis, *New algorithms for approximate Nash equilibria in bimatrix
  games*][BosseByrkaMarkakis2010]
* [J. Matoušek and B. Gärtner, *Understanding and Using Linear Programming*][MatousekGartner2007]
-/

public section

namespace Cslib.GameTheory.BimatrixGame

open Finset Matrix Internal

/-- Select the smallest index in `Fin m` maximizing `f : Fin m → ℚ`. -/
@[expose] def argmaxFinRat {m : ℕ} [NeZero m] (f : Fin m → ℚ) : Fin m :=
  let idx := ((List.range m).find? fun k =>
    (List.range m).all fun k' =>
      if hk : k < m then
        if hk' : k' < m then decide (f ⟨k', hk'⟩ ≤ f ⟨k, hk⟩) else true
      else false).getD 0
  if h : idx < m then ⟨idx, h⟩ else ⟨0, NeZero.pos m⟩

private lemma argmaxFinRat_spec {m : ℕ} [NeZero m] (f : Fin m → ℚ) (i : Fin m) :
    f i ≤ f (argmaxFinRat f) := by
  let g : ℕ → ℚ := fun k => if h : k < m then f ⟨k, h⟩ else 0
  obtain ⟨k, hk_lt, hfind, hmax⟩ := find?_argmax_nat_eq_some (NeZero.pos m) g
  have hcongr := (find?_range_argmax_congr f g fun j => by simp [g, j.isLt]).trans hfind
  have harg : argmaxFinRat f = ⟨k, hk_lt⟩ := by simp [argmaxFinRat, hcongr, hk_lt]
  simpa [harg, g, i.isLt, hk_lt] using hmax i.val i.isLt

/-- Rational convex combination `(1 - α) • z + α • e_i` on `Fin m → ℚ`. -/
@[expose] def mixPureRat {m : ℕ} (α : ℚ) (z : Fin m → ℚ) (i : Fin m) : Fin m → ℚ :=
  fun k => (1 - α) * z k + if k = i then α else 0

private lemma cast_mixPureRat {m : ℕ} (α : ℚ) (z : Fin m → ℚ) (i : Fin m) :
    (fun k => (mixPureRat α z i k : ℝ)) = mixPure (α : ℝ) (fun k => (z k : ℝ)) i := by
  ext k
  simp only [mixPureRat, mixPure_apply, Pi.single_apply]
  split_ifs with h <;> push_cast <;> ring

/-- Rational adaptive column weight `δ ∈ [0, 1]` matching `bbmAdaptiveDelta`. -/
@[expose] def bbmAdaptiveDeltaRat (α g₁ d : ℚ) : ℚ :=
  let t := (1 - α) * max 0 d
  let L₂ := t + α * (1 - g₁)
  let L₁₀ := (1 - α) * g₁
  if L₂ ≤ L₁₀ then 0 else (L₂ - L₁₀) / (1 + α - g₁)

private lemma cast_bbmAdaptiveDeltaRat (α g₁ d : ℚ) :
    (bbmAdaptiveDeltaRat α g₁ d : ℝ) = bbmAdaptiveDelta (α : ℝ) (g₁ : ℝ) (d : ℝ) := by
  dsimp only [bbmAdaptiveDeltaRat, bbmAdaptiveDelta]
  rw [apply_ite (Rat.cast : ℚ → ℝ)]
  split_ifs with h₁ h₂ h₂
  · simp
  · exact absurd (by simpa [Rat.cast_max] using (Rat.cast_le (K := ℝ)).2 h₁) h₂
  · exact absurd ((Rat.cast_le (K := ℝ)).1 (by simpa [Rat.cast_max] using h₂)) h₁
  · push_cast [Rat.cast_max]
    rfl

/-- Oriented rational BBM refinement when player 1's pure-deviation regret dominates player 2's. -/
@[expose] def bbmRefineOrientedRat {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) (xStar : Fin m → ℚ) (yStar : Fin n → ℚ) :
    (Fin m → ℚ) × (Fin n → ℚ) :=
  let Ay : Fin m → ℚ := A *ᵥ yStar
  let u₁ : ℚ := xStar ⬝ᵥ Ay
  let u₂ : ℚ := xStar ⬝ᵥ (B *ᵥ yStar)
  let i₁ : Fin m := argmaxFinRat Ay
  let g₁ : ℚ := Ay i₁ - u₁
  if g₁ ≤ bbmRatApproxBound then (xStar, yStar)
  else
    let α : ℚ := if g₁ ≤ 9 / 20 then 3 / 5 else 1
    let xHat : Fin m → ℚ := mixPureRat α xStar i₁
    let j₂ : Fin n := argmaxFinRat (xHat ᵥ* B)
    let d : ℚ := (xStar ᵥ* B) j₂ - u₂
    let δ : ℚ := bbmAdaptiveDeltaRat α g₁ d
    (xHat, mixPureRat δ yStar j₂)

/-- Two-sided rational BBM refinement handling both orientations (`g₂ ≤ g₁` and `g₁ < g₂`). -/
@[expose] def bbmRefineRat {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) (xStar : Fin m → ℚ) (yStar : Fin n → ℚ) :
    (Fin m → ℚ) × (Fin n → ℚ) :=
  let Ay : Fin m → ℚ := A *ᵥ yStar
  let xB : Fin n → ℚ := xStar ᵥ* B
  let g₁ : ℚ := Ay (argmaxFinRat Ay) - xStar ⬝ᵥ Ay
  let g₂ : ℚ := xB (argmaxFinRat xB) - xStar ⬝ᵥ (B *ᵥ yStar)
  if g₂ ≤ g₁ then bbmRefineOrientedRat A B xStar yStar
  else
    let p := bbmRefineOrientedRat Bᵀ Aᵀ yStar xStar
    (p.2, p.1)

/-- Executable rational solver for `(73 / 200)`-approximate (`< 3 / 8`) bimatrix Nash equilibria:
solves the auxiliary zero-sum difference game `B - A` exactly over `ℚ` using Bland's simplex method
(`Cslib.Algorithms.Lean.Simplex.solveGame`) and applies `bbmRefineRat`. This establishes an
unconditional finite rational algorithm; polynomial-time linear programming on `MultiTapeTM` is
tracked separately in #7789. -/
@[expose] def solveRationalApproxNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) : (Fin m → ℚ) × (Fin n → ℚ) :=
  let sol := Cslib.Algorithms.Lean.Simplex.solveGame (fun i j => B i j - A i j)
  bbmRefineRat A B sol.row sol.col

@[local simp]
private lemma mulVec_ratCast {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (y : Fin n → ℚ) (i : Fin m) :
    (M.map (Rat.cast : ℚ → ℝ) *ᵥ fun j => (y j : ℝ)) i = ((M *ᵥ y) i : ℝ) := by
  simp [mulVec, dotProduct]

@[local simp]
private lemma vecMul_ratCast {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (x : Fin m → ℚ) (j : Fin n) :
    ((fun i => (x i : ℝ)) ᵥ* M.map (Rat.cast : ℚ → ℝ)) j = ((x ᵥ* M) j : ℝ) := by
  simp [vecMul, dotProduct]

@[local simp]
private lemma payoff₁_ratCast {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (x : Fin m → ℚ) (y : Fin n → ℚ) :
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).payoff₁
      (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) = ((x ⬝ᵥ (A *ᵥ y) : ℚ) : ℝ) := by
  rw [payoff₁_eq_dotProduct]
  simp [dotProduct]

@[local simp]
private lemma payoff₂_ratCast {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ)
    (x : Fin m → ℚ) (y : Fin n → ℚ) :
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).payoff₂
      (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) = ((x ⬝ᵥ (B *ᵥ y) : ℚ) : ℝ) := by
  rw [payoff₂_eq_dotProduct, dotProduct_comm, ← dotProduct_mulVec]
  simp [dotProduct]

private lemma solveGame_diff_isNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ) :
    let sol := Cslib.Algorithms.Lean.Simplex.solveGame (fun i j => B i j - A i j)
    let G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
    G.zeroSumDiff.IsNash (fun i => (sol.row i : ℝ)) (fun j => (sol.col j : ℝ)) := by
  set sol := Cslib.Algorithms.Lean.Simplex.solveGame (fun i j => B i j - A i j)
  obtain ⟨hx0, hx1, hrow_le, hy0, hy1, hcol_ge⟩ :=
    Cslib.Algorithms.Lean.Simplex.solveGame_spec (fun i j => B i j - A i j)
  have hmix : ∀ {k : ℕ} {v : Fin k → ℚ}, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 →
      IsMixedStrategy (fun i => (v i : ℝ)) := fun h0 h1 =>
    isMixedStrategy_iff.2 ⟨fun i => Rat.cast_nonneg.2 (h0 i), by
      rw [← Rat.cast_sum, h1, Rat.cast_one]⟩
  set G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
  obtain ⟨hx_opt, hy_opt⟩ := isMaximinOptimal_and_isMinimaxOptimal_of_feasible
    (⟨hmix hx0 hx1, fun j => by
        have heq : ((fun i => (sol.row i : ℝ)) ᵥ* (G.A - G.B)) j =
            -(∑ i, (sol.row i : ℝ) * ((B i j : ℝ) - (A i j : ℝ))) := by
          change ∑ i, (sol.row i : ℝ) * ((A i j : ℝ) - (B i j : ℝ)) = _
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        cast_linarith [hrow_le j]⟩ :
      IsMaximinFeasible (G.A - G.B) (fun i => (sol.row i : ℝ)) (-(sol.value : ℝ)))
    (⟨hmix hy0 hy1, fun i => by
        have heq : ((G.A - G.B) *ᵥ fun j => (sol.col j : ℝ)) i =
            -(∑ j, (sol.col j : ℝ) * ((B i j : ℝ) - (A i j : ℝ))) := by
          change ∑ j, ((A i j : ℝ) - (B i j : ℝ)) * (sol.col j : ℝ) = _
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        cast_linarith [hcol_ge i]⟩ :
      IsMinimaxFeasible (G.A - G.B) (fun j => (sol.col j : ℝ)) (-(sol.value : ℝ)))
  exact isNash_zeroSum_of_lpOptimal hx_opt hy_opt

private lemma bbmRefineOrientedRat_spec {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℚ) 1) (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℚ) 1)
    {xStar : Fin m → ℚ} {yStar : Fin n → ℚ}
    (hzs : (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).zeroSumDiff.IsNash
      (fun i => (xStar i : ℝ)) (fun j => (yStar j : ℝ)))
    (hg₂_le :
      let Ay := A *ᵥ yStar
      let xB := xStar ᵥ* B
      xB (argmaxFinRat xB) - xStar ⬝ᵥ (B *ᵥ yStar) ≤ Ay (argmaxFinRat Ay) - xStar ⬝ᵥ Ay) :
    let p := bbmRefineOrientedRat A B xStar yStar
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).IsApproxNash
      (bbmRatApproxBound : ℝ) (fun i => (p.1 i : ℝ)) (fun j => (p.2 j : ℝ)) := by
  dsimp only [bbmRefineOrientedRat]
  set G : BimatrixGame (Fin m) (Fin n) := ⟨A.map Rat.cast, B.map Rat.cast⟩
  set xR : Fin m → ℝ := fun i => (xStar i : ℝ)
  set yR : Fin n → ℝ := fun j => (yStar j : ℝ)
  set i₁ : Fin m := argmaxFinRat (A *ᵥ yStar)
  set g₁Q : ℚ := (A *ᵥ yStar) i₁ - xStar ⬝ᵥ (A *ᵥ yStar)
  have hi₁_max : ∀ i : Fin m, (G.A *ᵥ yR) i ≤ (G.A *ᵥ yR) i₁ := fun i => by
    simpa [G, yR] using (Rat.cast_le (K := ℝ)).2 (argmaxFinRat_spec (A *ᵥ yStar) i)
  have hg₁_cast : (g₁Q : ℝ) = (G.A *ᵥ yR) i₁ - G.payoff₁ xR yR := by simp [G, xR, yR, g₁Q]
  have hg₂_le_R : ∀ j : Fin n, (xR ᵥ* G.B) j - G.payoff₂ xR yR ≤ (g₁Q : ℝ) := fun j => by
    simpa [G, xR, yR] using (Rat.cast_le (K := ℝ)).2
      (show (xStar ᵥ* B) j - xStar ⬝ᵥ (B *ᵥ yStar) ≤ g₁Q by
        linarith [argmaxFinRat_spec (xStar ᵥ* B) j, hg₂_le])
  by_cases hle : g₁Q ≤ bbmRatApproxBound
  · simp only [hle, ↓reduceIte]
    exact isApproxNash_iff_pure.2
      ⟨⟨(isNash_iff.1 hzs).1.isMixedStrategy,
          fun i => by cast_linarith [hle, hi₁_max i, hg₁_cast]⟩,
       ⟨(isNash_iff.1 hzs).2.isMixedStrategy,
          fun j => by cast_linarith [hle, hg₂_le_R j, hg₁_cast]⟩⟩
  · simp only [hle, ↓reduceIte]
    set αQ : ℚ := if g₁Q ≤ 9 / 20 then 3 / 5 else 1
    set xHatQ : Fin m → ℚ := mixPureRat αQ xStar i₁
    set j₂ : Fin n := argmaxFinRat (xHatQ ᵥ* B)
    set δQ : ℚ := bbmAdaptiveDeltaRat αQ g₁Q ((xStar ᵥ* B) j₂ - xStar ⬝ᵥ (B *ᵥ yStar))
    have hα_cast : (αQ : ℝ) = if (g₁Q : ℝ) ≤ 9 / 20 then 3 / 5 else 1 := by
      by_cases h9 : g₁Q ≤ 9 / 20
      · simp [αQ, h9, show (g₁Q : ℝ) ≤ 9 / 20 by cast_linarith [h9]]
      · simp [αQ, h9, show ¬ (g₁Q : ℝ) ≤ 9 / 20 from fun h => h9 (by cast_linarith [h])]
    have hA' : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1 := fun i j => rat_mem_Icc_cast (hA i j)
    have hB' : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1 := fun i j => rat_mem_Icc_cast (hB i j)
    have hg₁_gt : (73 / 200 : ℝ) < (g₁Q : ℝ) := by
      simpa [bbmRatApproxBound] using (Rat.cast_lt (K := ℝ)).2 (not_le.1 hle)
    obtain ⟨hAy_le, hu₁_nn, -⟩ := mulVec_le_one_and_payoffs_nonneg hA' hB'
      (isNash_iff.1 hzs).1.isMixedStrategy (isNash_iff.1 hzs).2.isMixedStrategy
    obtain ⟨hα_mem, hL₁₀, hden, hquad⟩ :=
      ratBound_schedule_bound hg₁_gt (by linarith [hAy_le i₁, hg₁_cast])
    dsimp only at hα_mem hL₁₀ hden hquad
    rw [← hα_cast] at hα_mem hL₁₀ hden hquad
    have hj₂_max : ∀ j : Fin n, (mixPure (αQ : ℝ) xR i₁ ᵥ* G.B) j ≤
        (mixPure (αQ : ℝ) xR i₁ ᵥ* G.B) j₂ := fun j => by
      rw [← cast_mixPureRat]
      simpa [G] using (Rat.cast_le (K := ℝ)).2 (argmaxFinRat_spec (xHatQ ᵥ* B) j)
    have hδ_eq : (δQ : ℝ) = bbmAdaptiveDelta (αQ : ℝ) ((G.A *ᵥ yR) i₁ - G.payoff₁ xR yR)
        ((xR ᵥ* G.B) j₂ - G.payoff₂ xR yR) := by
      rw [cast_bbmAdaptiveDeltaRat, hg₁_cast]
      simp [G, xR, yR]
    rw [cast_mixPureRat αQ xStar i₁, cast_mixPureRat δQ yStar j₂, hδ_eq]
    have hmain := G.isApproxNash_mixPure_of_zeroSumDiff hA' hB' hzs hi₁_max (hg₁_cast ▸ hg₂_le_R)
      hα_mem hj₂_max (by norm_num : (73 / 200 : ℝ) < 1) (hg₁_cast ▸ hL₁₀) (hg₁_cast ▸ hden)
      (hg₁_cast ▸ hquad _ ⟨mul_nonneg (sub_nonneg.2 hα_mem.2) (le_max_left _ _),
        mul_le_mul_of_nonneg_left (max_le (by linarith) (hg₂_le_R j₂)) (sub_nonneg.2 hα_mem.2)⟩)
    simpa [bbmRatApproxBound] using hmain

/-- **Soundness of `bbmRefineRat`**: given any rational Nash equilibrium `(xStar, yStar)` of
`G.zeroSumDiff` on a `[0, 1]`-normalized rational bimatrix game, `bbmRefineRat A B xStar yStar`
outputs rational mixed strategies forming a `(73 / 200)`-approximate (`< 3 / 8`) equilibrium. -/
theorem isApproxNash_bbmRefineRat {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℚ) 1) (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℚ) 1)
    {xStar : Fin m → ℚ} {yStar : Fin n → ℚ}
    (hzs : (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).zeroSumDiff.IsNash
      (fun i => (xStar i : ℝ)) (fun j => (yStar j : ℝ))) :
    let p := bbmRefineRat A B xStar yStar
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).IsApproxNash
      (bbmRatApproxBound : ℝ) (fun i => (p.1 i : ℝ)) (fun j => (p.2 j : ℝ)) := by
  dsimp only [bbmRefineRat]
  set Ay := A *ᵥ yStar
  set xB := xStar ᵥ* B
  split_ifs with hcmp
  · exact bbmRefineOrientedRat_spec A B hA hB hzs hcmp
  · push Not at hcmp
    have hswap : (⟨Bᵀ.map Rat.cast, Aᵀ.map Rat.cast⟩ : BimatrixGame (Fin n) (Fin m)) =
        (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).swap := by
      rw [swap_mk]
      congr 1
    have hbilin : ∀ (M : Matrix (Fin m) (Fin n) ℚ),
        yStar ⬝ᵥ (xStar ᵥ* M) = xStar ⬝ᵥ (M *ᵥ yStar) := fun M => by
      rw [dotProduct_comm, dotProduct_mulVec]
    have hres := bbmRefineOrientedRat_spec Bᵀ Aᵀ (fun j i => hB i j) (fun j i => hA i j)
      (hswap ▸ (isNash_zeroSumDiff_swap _).2 hzs)
      (by simpa only [Ay, xB, mulVec_transpose, vecMul_transpose, hbilin A, hbilin B] using hcmp.le)
    exact (isApproxNash_swap _).1 (hswap ▸ hres)

/-- **Soundness of `solveRationalApproxNash`**: for every nonempty `[0, 1]`-normalized rational
bimatrix game `(A, B)`, the executable solver `solveRationalApproxNash A B` produces a rational
strategy pair forming a `(73 / 200)`-approximate (`0.365 < 3 / 8 = 0.375`) Nash equilibrium. -/
theorem isApproxNash_solveRationalApproxNash {m n : ℕ} [NeZero m] [NeZero n]
    (A B : Matrix (Fin m) (Fin n) ℚ)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℚ) 1) (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℚ) 1) :
    let p := solveRationalApproxNash A B
    (⟨A.map Rat.cast, B.map Rat.cast⟩ : BimatrixGame (Fin m) (Fin n)).IsApproxNash
      (bbmRatApproxBound : ℝ) (fun i => (p.1 i : ℝ)) (fun j => (p.2 j : ℝ)) :=
  isApproxNash_bbmRefineRat A B hA hB (solveGame_diff_isNash A B)

end Cslib.GameTheory.BimatrixGame
