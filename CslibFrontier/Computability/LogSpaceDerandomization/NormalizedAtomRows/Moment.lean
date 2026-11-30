/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.Sharp
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.RowFunctionMoment
public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.ClippedTail

/-!
# Moments of the raw prefixes from endpoint budgets

`actualNoiseEntry` is relative first-channel noise on full terminal rank and absolute
second-channel noise on usage. `actualNoiseMax_budget` derives its row-maximum moment from
an endpoint row moment. `raw_prefix_row_budget` combines the two clipped mean and two noise
budgets, preserving actual second-channel zero extension, for an arbitrary denominator `q`.

This conditional fourth-moment adaptation of §8.2, Proposition 8.5 (printed pp. 45–49), of
[OpenAI2026LogSpace], revision 7ef5c0cc, does not derive the lower-child input budgets or
recursive reserve choices. The H4 specialization is Christian Reitwiessner's; compression
and norm proof patterns are adapted from Samuel Schlesinger.
-/

public section
open Matrix.FourthRootHierarchyParams Matrix.HierarchyParams.H4RankEnvironment

namespace Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments
open Finset Cslib Matrix Cslib.RowCompression Cslib.Probability
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]
open Classical in
/-- Scope-correct row-noise input: relative first coordinate on full rank, absolute second
on usage. These are prefix noise moments, never compressed-output assumptions. -/
@[expose] noncomputable def actualNoiseEntry
    (s t : Fin J) (Ls La Lt : ℕ) (D : ZMod P) (sourceSuffix suffix : List (ZMod P))
    (k : ℕ) (G : Matrix (ZMod P) (ZMod P) ℝ)
    (Δ : Environment P J → ZMod P → ℕ → ZMod P → Fin 2 → ℝ)
    (raw : Environment P J → ZMod P → ZMod P → Fin 2 → ℝ)
    (ν : Fin 2) (i : ℕ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  |actualPrefix Δ raw i σ x y ν - twoMaskMean s t Ls La Lt D sourceSuffix suffix (actualPrefix Δ
    raw i) x y ν| /
    (if ν = 0 then 1 + G x y / rate k else 1)

open Classical in
lemma actualNoiseMax_budget
    (s t : Fin J) (Ls La Lt : ℕ) (D : ZMod P) (sourceSuffix suffix : List (ZMod P))
    (k : ℕ) (G : Matrix (ZMod P) (ZMod P) ℝ) (hG : ∀ x y, 0 ≤ G x y)
    (Δ : Environment P J → ZMod P → ℕ → ZMod P → Fin 2 → ℝ)
    (raw : Environment P J → ZMod P → ZMod P → Fin 2 → ℝ)
    {N u e : ℝ} (hNu : 0 ≤ N * u) (ν : Fin 2) (i : ℕ)
    (hb : rowNormPow 4 N u (retainedMask s Ls D sourceSuffix)
      (retainedMask t (if ν = 0 then La else Lt) D suffix)
      (actualNoiseEntry s t Ls La Lt D sourceSuffix suffix k G Δ raw ν i) ≤ e ^ 4) :
    vertexNormPow 4 N u (retainedMask s Ls D sourceSuffix)
      (actualNoiseMax s t Ls La Lt D sourceSuffix suffix k G Δ raw ν i) ≤ e ^ 4 := by
  have hnonneg (σ : Environment P J) (x y : ZMod P) :
      0 ≤ actualNoiseEntry s t Ls La Lt D sourceSuffix suffix k G Δ raw ν i σ x y :=
    div_nonneg (abs_nonneg _) (by split_ifs <;> linarith [div_nonneg (hG x y) (rate_pos k).le])
  have hh := (vertex_row_max (retainedMask s Ls D sourceSuffix)
    (retainedMask t (if ν = 0 then La else Lt) D suffix) hNu
    (actualNoiseEntry s t Ls La Lt D sourceSuffix suffix k G Δ raw ν i)).trans hb
  simp only [abs_of_nonneg (hnonneg _ _ _)] at hh
  unfold actualNoiseMax
  simpa only [actualNoiseEntry] using hh
end Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments
namespace Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments
open Finset Cslib Matrix Cslib.RowCompression Cslib.Probability
open scoped BigOperators
variable {P J : ℕ} [Fact P.Prime]
open Classical in
/-- The two-scope clipped mean/noise inputs give the full-rank raw-prefix moment.
Second-coordinate inputs are charged only on usage, by actual zero extension. -/
theorem raw_prefix_row_budget
    (s t : Fin J) (Ls La Lt : ℕ) (D : ZMod P) (sourceSuffix suffix : List (ZMod P))
    (k : ℕ) (G q : Matrix (ZMod P) (ZMod P) ℝ) (hG : ∀ x y, 0 ≤ G x y) (ζ : ℝ)
    (Δ : Environment P J → ZMod P → ℕ → ZMod P → Fin 2 → ℝ)
    (raw : Environment P J → ZMod P → ZMod P → Fin 2 → ℝ)
    (m i : ℕ)
    (hz : ∀ σ x y, ¬retainedMask t Lt D suffix σ y → actualPrefix Δ raw i σ x y 1 = 0)
    (hsub : ∀ σ y, retainedMask t Lt D suffix σ y → retainedMask t La D suffix σ y)
    {N u e : ℝ} (hNu : 0 ≤ N * u) (he : 0 ≤ e)
    (hmean : ∀ ν, rowNormPow 4 N u (retainedMask s Ls D sourceSuffix)
      (retainedMask t (if ν = 0 then La else Lt) D suffix)
      (fun _ x y => actualClippedMean s t Ls La Lt D sourceSuffix suffix k G q ζ Δ raw ν i x y) ≤
      (e * 2 ^ dyadicSlack m i) ^ 4)
    (hnoise : ∀ ν, rowNormPow 4 N u (retainedMask s Ls D sourceSuffix)
      (retainedMask t (if ν = 0 then La else Lt) D suffix)
      (actualNoiseEntry s t Ls La Lt D sourceSuffix suffix k G Δ raw ν i) ≤
      (e * (1 / 64 : ℝ) ^ dyadicSlack m i) ^ 4) :
    rowNormPow 4 N u (retainedMask s Ls D sourceSuffix) (retainedMask t La D suffix)
      (fun σ x y => clippedError (G x y / rate k)
        (twoSignalTarget t Lt D suffix k G q ζ σ x y 1)
        (actualPrefix Δ raw i σ x y)) ≤ (4 * e * 2 ^ dyadicSlack m i) ^ 4 := by
  let X := retainedMask s Ls D sourceSuffix
  let Ya := retainedMask t La D suffix
  let Yt := retainedMask t Lt D suffix
  let μ := fun ν (σ : Environment P J) x y =>
    if ν = 0 then actualClippedMean s t Ls La Lt D sourceSuffix suffix k G q ζ Δ raw ν i x y
    else if Yt σ y then actualClippedMean s t Ls La Lt D sourceSuffix suffix k G q ζ Δ raw ν i x
      y else 0
  let z := fun ν σ x y => if ν = 0 then actualNoiseEntry s t Ls La Lt D sourceSuffix suffix k G Δ
    raw ν i σ x y
    else if Yt σ y then actualNoiseEntry s t Ls La Lt D sourceSuffix suffix k G Δ raw ν i σ x y
      else 0
  have hm (ν : Fin 2) : rowNormPow 4 N u X Ya (μ ν) ≤ (e * 2 ^ dyadicSlack m i) ^ 4 := by
    fin_cases ν
    · simpa [μ] using hmean 0
    · simpa only [μ, Fin.reduceFinMk, Fin.isValue, one_ne_zero, ↓reduceIte, row_mask_subset X Ya Yt
        hsub] using hmean 1
  have hz' (ν : Fin 2) : rowNormPow 4 N u X Ya (z ν) ≤ (e * 2 ^ dyadicSlack m i) ^ 4 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 64 : ℝ) ≤ 2) _) he) 4)
    fin_cases ν
    · simpa [z] using hnoise 0
    · simpa only [z, Fin.reduceFinMk, Fin.isValue, one_ne_zero, ↓reduceIte,
        row_mask_subset X Ya Yt hsub] using hnoise 1
  have hsum := row_add_budget X Ya hNu (by positivity) (by positivity) _ _
    (row_add_budget X Ya hNu (by positivity) (by positivity) _ _ (hm 0) (hm 1))
    (row_add_budget X Ya hNu (by positivity) (by positivity) _ _ (hz' 0) (hz' 1))
  refine (row_mono_abs X Ya hNu _
    (fun σ x y => (μ 0 σ x y + μ 1 σ x y) + (z 0 σ x y + z 1 σ x y)) fun σ x y _ _ => ?_).trans
    (hsum.trans_eq (by ring))
  rw [abs_of_nonneg (clippedError_nonneg _ _ _)]
  refine (actual_two_mask_clipped_split s t Ls La Lt D sourceSuffix suffix k G q hG ζ
    (actualPrefix Δ raw i) hz σ x y).trans ((le_of_eq ?_).trans (le_abs_self _))
  simp only [μ, z, actualClippedMean, actualNoiseEntry, Fin.isValue, ↓reduceIte,
    one_ne_zero, div_one]
  ring
end Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments
