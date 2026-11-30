/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
-- upstream: candidate

import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.ActualMoment

/-! The moment bound for a general row function: the bins of the copies get one constant, chosen
before the bin, the copy, the scales and the rate, for concrete polynomial cutoffs. The one-signal
bound is applied to exact data with all its premises checked. A function that takes a negative value
is not a row function. -/

namespace RowFunctionMomentTests

open Matrix Matrix.FourthRootHierarchyParams.NormalizedRow
  Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments
open Finset Cslib Cslib.RowCompression Matrix.HierarchyParams.H4RankEnvironment

/-- The bins with polynomial cutoffs are row functions with the same constants. -/
private theorem bins (HP : FourthRootHierarchyParams 16 1 16 32 8) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ L : ℝ, ∀ (b : ℕ → ℝ) (f : ℝ) (i : ℕ) (j : Fin (HP.m + 1)), 0 < f →
      (∀ i, 0 < b i) → (∀ i, b i = 16 * b (i + 1)) → b i ≤ 256 * f →
      RowFunction (entryOutput HP (boundedRoutedBinCutoff (polynomialSwitch4 (1 / 2) 1) b 8 i
        fun w => copyFraction (fun t => HP.χ (t / f)) HP.m w j) ζ) (1 / 2) HP.η₂ HP.η
        (max 8 16) (2 * (1 + max 8 16)) L := by
  obtain ⟨K₁, h₁⟩ := exists_lipschitzWith_polynomialSwitch4_root (1 / 2) 1
  obtain ⟨K₂, h₂⟩ := exists_lipschitzWith_one_sub_polynomialSwitch4_root (1 / 2) 1
  obtain ⟨⟨K₃, h₃⟩, _⟩ := HP.cutoff_roots HP.χ (by simp)
  have hle {F : ℝ → ℝ} {K : NNReal} (h : LipschitzWith K F) (hK : K ≤ K₁ + K₂ + K₃) (s t : ℝ) :
      |F s - F t| ≤ ((K₁ + K₂ + K₃ : NNReal) : ℝ) * |s - t| := by
    simpa only [Real.dist_eq] using (h.weaken hK).dist_le_mul s t
  exact exists_copyBin_rowFunction HP hζ (by norm_num) (by norm_num) (NNReal.coe_nonneg _)
    (by norm_num) (polynomialSwitch4_nonneg _ _) (polynomialSwitch4_le_one _ _)
    (fun t ht => polynomialSwitch4_of_le (by norm_num) ht)
    (fun t ht => polynomialSwitch4_of_ge (by norm_num) ht)
    (hle h₁ (by rw [add_assoc]; exact le_self_add)) (hle h₂ (by
      rw [add_right_comm]; exact le_add_self)) (hle h₃ le_add_self)

open Classical in
/-- One constant bounds the two-signal moments of the bins of the copies, on the full rank mask, for
any denominator. It is chosen before the bin, the copy, the scales and the rate. -/
example (HP : FourthRootHierarchyParams 16 1 16 32 8) {ζ scale η M : ℝ} (hζ : 0 < ζ)
    (hs : 0 < scale) (hscale : scale ≤ HP.η) (hsmall : ζ ≤ scale / 2)
    (hcap : scale ≤ max 8 16 / 10000)
    (hM : 0 ≤ M) (hη : 0 < η) (hηs : η ≤ scale) (hη1 : η ≤ 1) :
    ∃ C : ℝ, ∀ (b : ℕ → ℝ) (f : ℝ) (i : ℕ) (j : Fin (HP.m + 1)), 0 < f →
      (∀ i, 0 < b i) → (∀ i, b i = 16 * b (i + 1)) → b i ≤ 256 * f →
      ∀ (P J : ℕ) [Fact P.Prime] (s t : Fin J), t ≠ s → ∀ (D : ZMod P), D ≠ 0 →
      ∀ (Hz : Horizon P) (k : ℕ), k ≤ Hz.maxExponent →
      ∀ G q : Matrix (ZMod P) (ZMod P) ℝ, (∀ x y, 0 ≤ G x y) → (∀ x, ∑ y, G x y ≤ M) →
      (∀ x y, q x y ∈ Set.Icc 0 1) → (∀ x y, G x y / rate k ≤ 1 / 4 → q x y = 0) →
      ∀ ε : ℝ, 0 ≤ ε → ∀ (Δ : Environment P J → ZMod P → ℕ → ZMod P → Fin 2 → ℝ)
        (B : Fin 2 → Matrix (ZMod P) (ZMod P) ℝ), (∀ ν x y, 0 ≤ B ν x y) →
      (∀ ν i, i < 1 → ∀ x y, |actualClippedMean s t P (side P k) (side P k) D [] [] k G q ζ Δ
        (fun _ _ _ _ => 0) ν i x y| ≤ B ν x y * 2 ^ dyadicSlack 1 i) →
      (∀ ν : Fin 2, rowNormPow 4 P 1 (retainedMask s P D []) (retainedMask t (side P k) D [])
        (fun _ x y => B ν x y) ≤ ε ^ 4) →
      (∀ ν i, i < 1 → rowNormPow 4 P 1 (retainedMask s P D [])
        (retainedMask t (side P k) D []) (actualNoiseEntry s t P (side P k) (side P k) D [] []
          k G Δ (fun _ _ _ _ => 0) ν i) ≤ (ε * (1 / 64 : ℝ) ^ dyadicSlack 1 i) ^ 4) →
      (∀ i σ x y, ¬retainedMask t (side P k) D [] σ y →
        actualPrefix Δ (fun _ _ _ _ => 0) i σ x y 1 = 0) →
      rowNormPow 4 P 1 (retainedMask s P D []) (retainedMask t (side P k) D [])
        (fun σ x y => stateRootError (entryOutput HP
            (boundedRoutedBinCutoff (polynomialSwitch4 (1 / 2) 1) b 8 i
              fun w => copyFraction (fun t => HP.χ (t / f)) HP.m w j) ζ)
          {z | retainedMask t (side P k) D [] σ z} HP.K
          (iterate {z | retainedMask t (side P k) D [] σ z} (compatibleCapacity HP.K 1)
            (fun _ => HP.K) (dyadicFloor η 1) (Δ σ x) ⟨0, fun _ _ => 0⟩ 1)
          ⟨0, twoSignalTarget t (side P k) D [] k G q ζ σ x⟩ y) ≤ C * ε ^ 4 := by
  obtain ⟨L, hL⟩ := bins HP hζ
  obtain ⟨C, _, hC⟩ := rowFunction_fourth_moment (e := 1 / 2) (g := HP.η₂) (L := L) (τ := 1 / 4)
    (R₀ := 2 * (1 + max 8 16)) (rank_pos HP) hs hscale (by rwa [abs_of_pos hζ]) hcap hM hη hηs
    hη1 (by linarith)
  refine ⟨C, fun b f i j hf hb hbq hbf P J _ s t hst D hD Hz k hk G q hG hmass hq hq0 ε hε Δ B
    hB hμ hrow hnoise hzero => ?_⟩
  exact hC (hL b f i j hf hb hbq hbf) P J s t hst P (side P k) D hD [] [] Hz k hk le_rfl G q hG
    hmass hq hq0 P 1 ε (by positivity) hε 1 one_pos (compatibleCapacity HP.K 1)
    (fun i _ => (compatibleCapacity_bounds HP.K 1 i).1)
    (fun i _ => (compatibleCapacity_bounds HP.K 1 i).2) Δ (fun _ _ _ _ => 0) B hB hμ
    (fun ν => by simpa only [ite_self] using hrow ν)
    (fun ν i hi => by simpa only [ite_self] using hnoise ν i hi) hzero

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- A nonnegative matrix with one nonzero column. -/
private def column : Matrix (ZMod 5) (ZMod 5) ℝ := fun _ y => if y = 0 then 1 else 0

/-- A first increment equal to the true row, and a zero second signal. -/
private def exactIncrement : Environment 5 3 → ZMod 5 → ℕ → ZMod 5 → Fin 2 → ℝ :=
  fun _ x i y ν => if i = 0 ∧ ν = 0 then column x y else 0

private theorem exact_prefix (σ : Environment 5 3) (x y : ZMod 5) (ν : Fin 2) (i : ℕ) :
    actualPrefix exactIncrement (fun _ _ _ _ => 0) i σ x y ν = if ν = 0 then column x y else 0 := by
  simp only [actualPrefix, uncompressedRow, exactIncrement, zero_add, sum_range_succ']
  simp

private theorem exact_mean (x y : ZMod 5) (i : ℕ) :
    twoMaskMean (0 : Fin 3) 1 5 5 5 1 [] [] (actualPrefix exactIncrement (fun _ _ _ _ => 0) i)
      x y 0 = column x y := by
  simp only [twoMaskMean, rowSliceMean, exact_prefix, retainedMask, full_retains, and_self,
    filter_true, Fintype.expect_const, ↓reduceIte]

open Classical in
/-- The one-signal bound on exact data with a nonzero first signal and a zero second one: its
premises hold with error zero, so the compressed row has no error, for the atom output. -/
example (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ ζ η : ℝ, 0 < ζ ∧ 0 < η ∧
      rowNormPow 4 5 1 (retainedMask (0 : Fin 3) 5 1 []) (retainedMask 1 5 1 [])
        (fun σ x y => stateRootError (output HP ζ) {z | retainedMask (1 : Fin 3) 5 1 [] σ z} HP.K
          (iterate {z | retainedMask (1 : Fin 3) 5 1 [] σ z} (compatibleCapacity HP.K 1)
            (fun _ => HP.K) (dyadicFloor η 1) (exactIncrement σ x) ⟨0, fun _ _ => 0⟩ 1)
          ⟨0, fun y ν => if ν = 0 then column x y else 0⟩ y) ≤ 0 := by
  obtain ⟨scale, ζ, hs, hscale, hcap, hζ, _, _⟩ := fixed_shape HP
  obtain ⟨_, hH⟩ := exists_rowFunction HP hζ
  obtain ⟨C, _, hC⟩ := rowFunction_fourth_moment_oneSignal (M := 1) (rank_pos HP) hs hscale hcap
    zero_le_one (lt_min hs one_pos) (min_le_left scale 1) (min_le_right scale 1)
  have hside : side 5 0 = 5 := by norm_num [side]
  have hrate : rate 0 = 1 := by norm_num [rate]
  have h := hC hH 5 3 0 1 (by decide) 5 1 (by decide) [] [] ⟨0, 0, by decide, by decide⟩ 0 le_rfl
    column (fun _ _ => by unfold column; split_ifs <;> norm_num)
    (fun _ => by simp [column]) 5 1 0 (by norm_num) le_rfl 1 one_pos (compatibleCapacity HP.K 1)
    (fun i _ => (compatibleCapacity_bounds HP.K 1 i).1)
    (fun i _ => (compatibleCapacity_bounds HP.K 1 i).2) exactIncrement (fun _ _ _ _ => 0) 0
    (fun _ _ => le_rfl)
    (fun i _ x y => by simp [actualClippedMean, hside, hrate, exact_mean])
    (by simp [rowNormPow])
    (fun i _ => by
      simp [rowNormPow, actualNoiseEntry, hside, exact_mean, exact_prefix])
    (fun i σ x y => by simp [exact_prefix])
  refine ⟨ζ, min scale 1, hζ, lt_min hs one_pos, ?_⟩
  simpa only [hside, hrate, div_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] using h

/-- A function with a negative value is not a row function. -/
example (e g η₀ T R₀ L : ℝ) : ¬ RowFunction (fun _ _ _ => -1) e g η₀ T R₀ L :=
  fun h => by linarith [h.nonneg 0 0 0]

end RowFunctionMomentTests
