/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.MCSP.SharpMagnification.AsymptoticMagnification
import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogSharpHash
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Concrete Non-Vacuity Witnesses for CLY22 Sharp Hardness Magnification

Verifies concrete admitted parameter regimes with collision / union-bound error strictly less than
`1` for the fixed-length CLY22 steps, including the polylogarithmic-seed threshold, together with
executable checks and concrete/asymptotic non-vacuity witnesses for the explicit binary-seeded hash
family (`AsymptoticHash.lean`) and asymptotic magnification theorems
(`AsymptoticMagnification.lean`):

1. `exists_moderateHashB2` (`HighGirthDetector.lean`) at `n = 210, m = 42, b = 60, d = 10, g = 3,
   r = 10`: output length `m + b = 102 < 210 = n` and collision bound `1 / 201 + exp (-10 / 7) < 1`.
2. `exists_sharpAlmostUniversalHashB2_logSq` (`ExpanderWalkHash.lean`) at `n = 2 ^ 8192`:
   `L = 8192`, `LL = 13`, `ℓ = 80659`, and collision bound `3 * exp (-80659 / 20480) < 1`.
3. `exists_seed_hashedObstruction_hard` (`SharpMagnification.lean`) with
   `sharpHash_two_pow_mul_error_lt_one` (`ExpanderWalkHash.lean`):
   the `hEps` condition `|S| * (|S| - 1) * (3 * exp (-ℓ / 20480)) < 1` holds for nontrivial
   `|S| = 2` at `n = 2 ^ 8192`, and even for quadratic obstruction size `|S| = 2 * n ^ 2` at
   `n = 2 ^ (2 ^ 28)`.
4. `gapMCSP_sharp_error_lt_one_of_subquadratic` (`ExpanderWalkHash.lean`) paired with the fixed-
   family (`∀ H`) bridge `gapMCSP_hashedImage_hard_of_probabilisticB2_hard`
   (`SharpMagnification.lean`):
   checked concrete witnesses with `S * ε < 1` for both the smallest `S * ε < 1` threshold
   (`m = 2 ^ 17`, `s₂ m = 3`, `B = 156`, `ℓ = 15790320`, where we also prove `hHard` is
   unconditionally false for every `sizeD : ℕ` via a sparse DNF over the hashed image) and
   linear-size `MCSP[m]` at `m = 2 ^ 35` (`s₂ m = m`, `ℓ / 20480 > 2 ^ 44 > m`,
   `B > 77 * m`, bounded `sizeD = ℓ ^ 2`), exercising `GapMCSP.yesSet` slices as valid
   `GapMCSP.noSet`-rejecting separators.
5. Executable kernel checks (`decide`) for `greedyHighGirthEdges`, `lazyShearWalkVertices`,
   `expwHashEval`, `feistelWalkPermEval`, and `kwiseBitsCoordEval`, plus concrete and asymptotic
   non-vacuity checks for `clyFinalHashB2` and `clyFinalHashB2_asymptotic_step` at
   `n = 2 ^ (2 ^ 15)` (`L = 32768`, `LL = 15`, `ℓ = 55924`).
6. Executable check for `clyPaddedLen` and asymptotic sparsity-schedule non-vacuity witness for
   Theorems 4.1 and 4.5 (`AsymptoticMagnification.lean`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.MCSP.SharpMagnification

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.MCSP.Restrictions
open Cslib.MCSP.SharpMagnification Cslib.BitString Turing.MultiTapeTM

-- 1. Concrete non-vacuity witness for `exists_moderateHashB2`:
-- genuine shrinkage `m + b = 102 < 210 = n` and collision bound `< 1`.
example :
    102 < 210 ∧
      1 / (((210 - 10 + (3 - 1) / 2).choose ((3 - 1) / 2) : ℕ) : ℝ) +
          Real.exp (-((60 : ℝ) * 10) / (2 * 210)) < 1 ∧
      Nonempty (AlmostUniversalHashB2 210 (42 + 60) (2 * 210)
        ⟨1 / (((210 - 10 + (3 - 1) / 2).choose ((3 - 1) / 2) : ℕ) : ℝ) +
          Real.exp (-((60 : ℝ) * 10) / (2 * 210)), by positivity⟩) := by
  have hhash := exists_moderateHashB2 (n := 210) (m := 42) (b := 60) (d := 10) (g := 3) (r := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : 1 / (((210 - 10 + (3 - 1) / 2).choose ((3 - 1) / 2) : ℕ) : ℝ) = 1 / 201 := by
    norm_num
  have h2 : Real.exp (-((60 : ℝ) * 10) / (2 * 210)) < 1 / 2 := by
    have hle : Real.exp (-((60 : ℝ) * 10) / (2 * 210)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2e
    exact hle.trans_lt hinv
  refine ⟨by decide, by linarith, hhash⟩

-- 2. Concrete non-vacuity witness for `exists_sharpAlmostUniversalHashB2_logSq` at
-- `n = 2 ^ (2 ^ 13)`: `L = 8192`, `LL = 13`, `ℓ = 80659`, and `3 * exp (-ℓ / 20480) < 1`.
set_option exponentiation.threshold 4160 in
example (n : ℕ) (hn_eq : n = 2 ^ (2 ^ 13)) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (64 * LL)
    3 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
      Nonempty (AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  intro L LL ℓ
  have hL : L = 2 ^ 13 := by
    dsimp only [L]
    rw [hn_eq]
    exact Nat.log_pow (by decide : 1 < 2) (2 ^ 13)
  have hLL : LL = 13 := by
    dsimp only [LL]
    rw [hL]
    exact Nat.log_pow (by decide : 1 < 2) 13
  have hℓ : ℓ = 80659 := by
    dsimp only [ℓ]
    rw [hL, hLL]
    norm_num
  have hlt : 3 * Real.exp (-(ℓ : ℝ) / 20480) < 1 := by
    have h := sharpHash_two_pow_mul_error_lt_one (B := 0) (ℓ := ℓ) (by rw [hℓ]; norm_num)
    simpa only [pow_zero, Nat.cast_one, one_mul] using h
  have hn : 2 ^ 4157 ≤ n := by
    rw [hn_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide : 4157 ≤ 2 ^ 13)
  exact ⟨hlt, (exists_sharpAlmostUniversalHashB2_logSq hn).2⟩

private theorem two_mul_two_pow_sq_sq (k : ℕ) :
    (2 * (2 ^ k) ^ 2) * (2 * (2 ^ k) ^ 2) = 2 ^ (4 * k + 2) := by
  rw [← pow_mul]
  calc (2 * 2 ^ (k * 2)) * (2 * 2 ^ (k * 2))
      = 2 ^ 2 * (2 ^ (k * 2) * 2 ^ (k * 2)) := by ring
    _ = 2 ^ 2 * 2 ^ (k * 2 + k * 2) := by rw [← pow_add]
    _ = 2 ^ (2 + (k * 2 + k * 2)) := (pow_add 2 _ _).symm
    _ = 2 ^ (4 * k + 2) := by
        congr 1
        ring

-- 3. Concrete non-vacuity check for `exists_seed_hashedObstruction_hard`'s `hEps` hypothesis at
-- the CLY22 sharp-hash collision bound, both at `|S| = 2, n = 2 ^ (2 ^ 13)` and at polynomial
-- size `|S| = 2 * n ^ 2, n = 2 ^ (2 ^ 28)`.
example (k₁ k₂ n₁ n₂ : ℕ) (hk₁ : k₁ = 13) (hk₂ : k₂ = 28)
    (hn₁ : n₁ = 2 ^ (2 ^ k₁)) (hn₂ : n₂ = 2 ^ (2 ^ k₂)) :
    let ℓ₁ : ℕ := (Nat.log 2 n₁) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n₁))
    ((2 * (2 - 1) : ℕ) : ℝ) * (3 * Real.exp (-(ℓ₁ : ℝ) / 20480)) < 1 ∧
      let ℓ₂ : ℕ := (Nat.log 2 n₂) ^ 2 / (64 * Nat.log 2 (Nat.log 2 n₂))
      (((2 * n₂ ^ 2) * (2 * n₂ ^ 2 - 1) : ℕ) : ℝ) * (3 * Real.exp (-(ℓ₂ : ℝ) / 20480)) < 1 := by
  intro ℓ₁
  have hL₁ : Nat.log 2 n₁ = 2 ^ k₁ := by
    rw [hn₁]
    exact Nat.log_pow (by decide : 1 < 2) (2 ^ k₁)
  have hLL₁ : Nat.log 2 (Nat.log 2 n₁) = k₁ := by
    rw [hL₁]
    exact Nat.log_pow (by decide : 1 < 2) k₁
  have hℓ₁ : ℓ₁ = 80659 := by
    dsimp only [ℓ₁]
    rw [hLL₁, hL₁, hk₁]
    norm_num
  have h1 : ((2 * (2 - 1) : ℕ) : ℝ) * (3 * Real.exp (-(ℓ₁ : ℝ) / 20480)) < 1 := by
    have hcond : 20480 * (1 + 2) ≤ ℓ₁ := by
      rw [hℓ₁]
      norm_num
    simpa using sharpHash_two_pow_mul_error_lt_one (B := 1) (ℓ := ℓ₁) hcond
  refine ⟨h1, ?_⟩
  intro ℓ₂
  have hL₂ : Nat.log 2 n₂ = 2 ^ k₂ := by
    rw [hn₂]
    exact Nat.log_pow (by decide : 1 < 2) (2 ^ k₂)
  have hLL₂ : Nat.log 2 (Nat.log 2 n₂) = k₂ := by
    rw [hL₂]
    exact Nat.log_pow (by decide : 1 < 2) k₂
  have hℓ₂ : ℓ₂ = (2 ^ k₂) ^ 2 / (64 * k₂) := by
    dsimp only [ℓ₂]
    rw [hLL₂, hL₂]
  have hle_pow : (2 * n₂ ^ 2) * (2 * n₂ ^ 2 - 1) ≤ 2 ^ (4 * 2 ^ k₂ + 2) := by
    have hsq : (2 * n₂ ^ 2) * (2 * n₂ ^ 2) = 2 ^ (4 * 2 ^ k₂ + 2) := by
      rw [hn₂]
      exact two_mul_two_pow_sq_sq (2 ^ k₂)
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq hsq
  have hcond₂ : 20480 * ((4 * 2 ^ k₂ + 2) + 2) ≤ ℓ₂ := by
    rw [hℓ₂, hk₂]
    norm_num
  have hlt₂ := sharpHash_two_pow_mul_error_lt_one (B := 4 * 2 ^ k₂ + 2) (ℓ := ℓ₂) hcond₂
  have hcast : (((2 * n₂ ^ 2) * (2 * n₂ ^ 2 - 1) : ℕ) : ℝ) ≤
      ((2 ^ (4 * 2 ^ k₂ + 2) : ℕ) : ℝ) := by
    exact_mod_cast hle_pow
  exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans_lt hlt₂

-- 4. Checked concrete `S * ε < 1` witnesses for `gapMCSP_sharp_error_lt_one_of_subquadratic` at
-- both `m₁ = 2 ^ 17` (`s₁ m₁ = 3`) and linear-size `MCSP[m]` at `m₂ = 2 ^ 35` (`s₂ m₂ = m₂`),
-- where `m₂ = 2 ^ 35` directly satisfies `hs : s₂ m₂ ≤ m₂ ^ 2 / (2 ^ 24 * (Nat.log 2 m₂) ^ 2)`.
example :
    let m₁ : ℕ := 2 ^ 17
    let s₁ : ℕ → ℕ := fun j => j ^ 2 / (2 ^ 24 * (Nat.log 2 j) ^ 2)
    let ℓ₁ : ℕ := m₁ ^ 2 / (64 * Nat.log 2 m₁)
    s₁ m₁ = 3 ∧
      ((2 ^ computableFunctionsLogBound m₁ (s₁ m₁) : ℕ) : ℝ) *
        (3 * Real.exp (-(ℓ₁ : ℝ) / 20480)) < 1 ∧
      let m₂ : ℕ := 2 ^ 35
      let s₂ : ℕ → ℕ := fun j => j
      let ℓ₂ : ℕ := m₂ ^ 2 / (64 * Nat.log 2 m₂)
      s₂ m₂ ≤ m₂ ^ 2 / (2 ^ 24 * (Nat.log 2 m₂) ^ 2) ∧
      ((2 ^ computableFunctionsLogBound m₂ (s₂ m₂) : ℕ) : ℝ) *
        (3 * Real.exp (-(ℓ₂ : ℝ) / 20480)) < 1 := by
  intro m₁ s₁ ℓ₁
  have hs₁ : s₁ m₁ = 3 := by
    dsimp only [s₁, m₁]
    rw [Nat.log_pow (by decide : 1 < 2) 17]
    norm_num
  have hlt₁ : ((2 ^ computableFunctionsLogBound m₁ (s₁ m₁) : ℕ) : ℝ) *
      (3 * Real.exp (-(ℓ₁ : ℝ) / 20480)) < 1 :=
    gapMCSP_sharp_error_lt_one_of_subquadratic (s₂ := s₁) le_rfl le_rfl
  refine ⟨hs₁, hlt₁, ?_⟩
  intro m₂ s₂ ℓ₂
  have hs₂ : s₂ m₂ ≤ m₂ ^ 2 / (2 ^ 24 * (Nat.log 2 m₂) ^ 2) := by
    dsimp only [s₂, m₂]
    rw [Nat.log_pow (by decide : 1 < 2) 35]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      calc 2 ^ 35 * (2 ^ 24 * 35 ^ 2) = 2 ^ 59 * 1225 := by ring
        _ ≤ 2 ^ 59 * 2 ^ 11 := Nat.mul_le_mul_left _ (by norm_num)
        _ = (2 ^ 35) ^ 2 := by ring)
  exact ⟨hs₂, gapMCSP_sharp_error_lt_one_of_subquadratic (s₂ := s₂)
    (Nat.pow_le_pow_right (by decide) (by decide)) hs₂⟩

private theorem slice_yesSet_rejects_noSet (s : ℕ → ℕ) (m : ℕ) :
    ∀ T : BitString (2 ^ m),
      List.ofFn T ∈ GapMCSP.noSet s → (GapMCSP.yesSet s).slice (2 ^ m) T = false := by
  intro T hno
  by_contra hne
  have htrue : (GapMCSP.yesSet s).slice (2 ^ m) T = true := by
    cases h : (GapMCSP.yesSet s).slice (2 ^ m) T
    · exact absurd h hne
    · rfl
  have hyes := GapMCSP.slice_yesSet_eq_true_iff.mp htrue
  have hgt := GapMCSP.ofFn_mem_noSet_iff.mp hno
  omega

-- 5a. Non-vacuous `MCSP[m]` slice instantiation of the fixed-family (`∀ H`) bridge
-- `gapMCSP_hashedImage_hard_of_probabilisticB2_hard` at `m = 2 ^ 35`, `s m = m`, and bounded
-- `sizeD = ℓ ^ 2`, outside the small-`m` DNF / bucket-XOR regime (`2 ^ 44 < ℓ / 20480` and
-- `77 * m < computableFunctionsLogBound m (s m)`).
example
    (H :
      let m : ℕ := 2 ^ 35
      let LL : ℕ := Nat.log 2 m
      let ℓ : ℕ := m ^ 2 / (64 * LL)
      AlmostUniversalHashB2 (2 ^ m) ℓ (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1)
        ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩)
    (hHard :
      let m : ℕ := 2 ^ 35
      let s : ℕ → ℕ := fun j => j
      let LL : ℕ := Nat.log 2 m
      let ℓ : ℕ := m ^ 2 / (64 * LL)
      ∀ P : ProbabilisticB2Circuit (2 ^ m) (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + ℓ ^ 2),
        ¬ ComputesWithOneSidedError P ((GapMCSP.yesSet s).slice (2 ^ m))
          (((2 ^ computableFunctionsLogBound m (s m) : ℕ) : ℝ) *
            (3 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let m : ℕ := 2 ^ 35
    let s : ℕ → ℕ := fun j => j
    let LL : ℕ := Nat.log 2 m
    let ℓ : ℕ := m ^ 2 / (64 * LL)
    2 ^ 44 < ℓ / 20480 ∧
      77 * m < computableFunctionsLogBound m (s m) ∧
      ((2 ^ computableFunctionsLogBound m (s m) : ℕ) : ℝ) *
        (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 ∧
      ∃ v : H.seed,
        ℓ ^ 2 < complexity Boolean.interpretation
          (single (hashedImage ((GapMCSP.yesSet s).slice (2 ^ m)) H v)) := by
  intro m s LL ℓ
  have hLL : LL = 35 := Nat.log_pow (by decide : 1 < 2) 35
  have hs : s m ≤ m ^ 2 / (2 ^ 24 * LL ^ 2) := by
    dsimp only [s, m]
    rw [hLL]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      calc 2 ^ 35 * (2 ^ 24 * 35 ^ 2) = 2 ^ 59 * 1225 := by ring
        _ ≤ 2 ^ 59 * 2 ^ 11 := Nat.mul_le_mul_left _ (by norm_num)
        _ = (2 ^ 35) ^ 2 := by ring)
  have hℓ_large : 2 ^ 44 < ℓ / 20480 := by
    dsimp only [ℓ, m]
    rw [hLL]
    norm_num
  have hB_large : 77 * m < computableFunctionsLogBound m (s m) := by
    rw [computableFunctionsLogBound]
    have hclog : 37 ≤ Nat.clog 2 (m + s m + 1) := by
      have hlt : 2 ^ 36 < m + s m + 1 := by dsimp only [m, s]; norm_num
      have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt
      omega
    dsimp only [m, s] at hclog ⊢
    nlinarith
  have hlt := gapMCSP_sharp_error_lt_one_of_subquadratic (s₂ := s) (m := m)
    (Nat.pow_le_pow_right (by decide) (by decide)) hs
  have hex := gapMCSP_hashedImage_hard_of_probabilisticB2_hard H ((GapMCSP.yesSet s).slice (2 ^ m))
    (slice_yesSet_rejects_noSet s m) hHard
  exact ⟨hℓ_large, hB_large, hlt, hex⟩

-- 5b. Negative boundary witness at `m = 2 ^ 17`: although `(GapMCSP.yesSet s).slice (2 ^ m)`
-- satisfies `hNo` and `S * ε < 1`, the `hHard` premise of
-- `gapMCSP_hashedImage_hard_of_probabilisticB2_hard` is unconditionally false at `m = 2 ^ 17` for
-- every `sizeD : ℕ` (and every `F` rejecting `GapMCSP.noSet s`), because composing
-- `exists_sharpAlmostUniversalHashB2` with a DNF over the `≤ 2 ^ 156` hashed images fits inside
-- `2 * 2 ^ m + 2 ^ m / (32 * LL) + 1`.
example (m : ℕ) (hm : m = 2 ^ 17) (sizeD : ℕ) :
    let s : ℕ → ℕ := fun j => j ^ 2 / (2 ^ 24 * (Nat.log 2 j) ^ 2)
    let LL : ℕ := Nat.log 2 m
    let ℓ : ℕ := m ^ 2 / (64 * LL)
    let F : BitString (2 ^ m) → Bool := (GapMCSP.yesSet s).slice (2 ^ m)
    (∀ T : BitString (2 ^ m), List.ofFn T ∈ GapMCSP.noSet s → F T = false) ∧
      ((2 ^ computableFunctionsLogBound m (s m) : ℕ) : ℝ) *
        (3 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 ∧
      ∃ P : ProbabilisticB2Circuit (2 ^ m) (2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD),
        ComputesWithOneSidedError P F
          (((2 ^ computableFunctionsLogBound m (s m) : ℕ) : ℝ) *
            (3 * Real.exp (-(ℓ : ℝ) / 20480))) := by
  intro s LL ℓ F
  have hNo := slice_yesSet_rejects_noSet s m
  refine ⟨hNo, gapMCSP_sharp_error_lt_one_of_subquadratic (s₂ := s) hm.ge le_rfl, ?_⟩
  have hLL : LL = 17 := (congrArg (Nat.log 2) hm).trans (Nat.log_pow (by decide) 17)
  have hs : s m = 3 := by simp [s, hm, Nat.log_pow (by decide : 1 < 2) 17]
  have hℓ : ℓ = 15790320 := by simp [ℓ, hLL, hm]
  have hB : computableFunctionsLogBound m (s m) ≤ 156 := by
    rw [hs, computableFunctionsLogBound]
    have hclog : Nat.clog 2 (m + 3 + 1) ≤ 18 :=
      (Nat.clog_mono_right 2 (hm ▸ by norm_num : m + 3 + 1 ≤ 2 ^ 18)).trans_eq
        (Nat.clog_pow 2 18 (by decide))
    omega
  have hlogN : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide : 1 < 2) m
  obtain ⟨H⟩ := exists_sharpAlmostUniversalHashB2 (n := 2 ^ m) (ℓ := ℓ)
    (Nat.pow_le_pow_right (by decide) (hm ▸ by norm_num))
    (hℓ ▸ by decide) (by rw [clyLogSqOutputLength, hlogN])
  have hSparse := card_accepting_le_of_rejects_noSet hNo
  have hDM : ∀ v : H.seed,
      complexity Boolean.interpretation (single (hashedImage F H v)) ≤ 2 ^ 182 := fun v => by
    classical
    let g := hashedImage F H v
    have hcard : (acceptingTables g).card ≤ 2 ^ 156 :=
      ((Finset.card_le_card (t := (acceptingTables F).image fun x =>
          (H.circuit v).eval fullInterpretation x) fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hashedImage_eq_true_iff.mp (mem_acceptingTables.mp hy)
          exact Finset.mem_image_of_mem _ (mem_acceptingTables.mpr hx)).trans
        Finset.card_image_le).trans (hSparse.trans (Nat.pow_le_pow_right (by decide) hB))
    have hsyn := (Synthesis.exists_mem (acceptingTables g) (fun q x => decide (x = q))
      (fun _ => 2 * ℓ + 1) fun q _ => synthesis_minterm id q).complexity_le
    rw [show (fun x : BitString ℓ => decide (∃ i ∈ acceptingTables g, decide (x = i) = true)) = g
      from funext fun x => Bool.eq_iff_iff.2 (by simp [mem_acceptingTables]),
      Finset.sum_const, smul_eq_mul] at hsyn
    calc complexity Boolean.interpretation (single g)
        ≤ (acceptingTables g).card * (2 * ℓ + 1 + 1) + 1 := hsyn
      _ ≤ 2 ^ 156 * (2 * 15790320 + 2) + 1 :=
          hℓ ▸ Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1
      _ ≤ 2 ^ 156 * (2 * 15790320 + 3) :=
          (Nat.add_le_add_left Nat.one_le_two_pow _).trans_eq (Nat.mul_succ _ _).symm
      _ ≤ 2 ^ 156 * 2 ^ 26 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ 182 := (pow_add 2 156 26).symm
  let e : ℕ := m - 34
  have hN_fac : 2 ^ m = 2 ^ e * 2 ^ 34 := by
    rw [← (Nat.sub_add_cancel (hm ▸ by norm_num : 34 ≤ m) : e + 34 = m), pow_add]
  have hN_div : 2 ^ m / (Nat.log 2 (2 ^ m)) ^ 2 = 2 ^ e := by
    rw [hlogN, hN_fac, (hm ▸ by norm_num : m ^ 2 = 2 ^ 34)]
    exact Nat.mul_div_cancel _ (by positivity)
  have hslack : 2 * (2 ^ m / (Nat.log 2 (2 ^ m)) ^ 2) * ℓ + 2 ^ 182 ≤ 2 ^ m / (32 * LL) := by
    refine (Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide) (show 182 ≤ m - 34 from hm ▸ by norm_num)) _).trans ?_
    rw [hN_div, hℓ, hLL, hN_fac]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 32 * 17)).mpr <| ((fun A => by ring : ∀ A : ℕ,
      (2 * A * 15790320 + A) * (32 * 17) = A * ((2 * 15790320 + 1) * (32 * 17))) _).trans_le
      (Nat.mul_le_mul_left _ (by norm_num))
  have hle : (2 * 2 ^ m + 2 * (2 ^ m / (Nat.log 2 (2 ^ m)) ^ 2) * ℓ + 1) + 2 ^ 182 ≤
      2 * 2 ^ m + 2 ^ m / (32 * LL) + 1 + sizeD := by omega
  exact (Nat.add_sub_of_le (Nat.le_of_add_right_le hle)) ▸
    exists_probabilisticB2Circuit_of_deMorgan_hashedImage H hSparse
      (fun v => (hDM v).trans (Nat.le_sub_of_add_le' hle))

-- 6. A constant-`true` circuit meets one times the collision factor when `n = 2 ^ 128` or
-- `n = 2 ^ 4096`, and misses it when `n = 2 ^ 4157`.
private def constTrueCircuit (n : ℕ) : Circuit (fullSignature 2 Bool) n 1 :=
  Circuit.oneGate (FullOp.con true) Fin.elim0

private def constTrueProb (n s : ℕ) (hs : 1 ≤ s) : ProbabilisticB2Circuit n s where
  seed := Unit
  circuit := fun _ => constTrueCircuit n
  size_le := fun _ =>
    (Circuit.size_oneGate (σ := fullSignature 2 Bool) (n := n)
      (op := FullOp.con true) Fin.elim0).trans_le hs

/-- `3 * exp(-ℓ / 20480) > 1` for every `ℓ ≤ 22499`. The constant-`true` examples use this
at `n = 2 ^ 128` and `n = 2 ^ 4096`. -/
private theorem one_lt_factor_of_ell_le {ℓ : ℕ} (hℓ : ℓ ≤ 22499) :
    1 < 3 * Real.exp (-(ℓ : ℝ) / 20480) := by
  have hlog : (ℓ : ℝ) / 20480 < Real.log 3 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hℓ) (by norm_num)).trans_lt
      ((by norm_num : (22499 : ℝ) / 20480 < 1.0986122885).trans Real.log_three_gt_d9)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _), one_mul]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mp hlog

private theorem clyLogSqOutputLength_le_22499 {n k : ℕ} (hn : n = 2 ^ k)
    (hk : k = 128 ∨ k = 4096) : clyLogSqOutputLength n ≤ 22499 := by
  rw [clyLogSqOutputLength, hn]
  rcases hk with rfl | rfl
  · rw [Nat.log_pow (by decide : 1 < 2) 128, show (128 : ℕ) = 2 ^ 7 by norm_num,
      Nat.log_pow (by decide : 1 < 2) 7]
    norm_num
  · rw [Nat.log_pow (by decide : 1 < 2) 4096, show (4096 : ℕ) = 2 ^ 12 by norm_num,
      Nat.log_pow (by decide : 1 < 2) 12]
    norm_num

private theorem constTrueCircuit_eval {n : ℕ} (x : BitString n) :
    (constTrueCircuit n).eval fullInterpretation x 0 = true := by
  rw [constTrueCircuit, Circuit.eval_oneGate (σ := fullSignature 2 Bool) (I := fullInterpretation)
    (op := FullOp.con true) Fin.elim0 x 0]
  rfl

example (n k S sizeD : ℕ) (hn : n = 2 ^ k) (hk : k = 128 ∨ k = 4096) (hS : 1 ≤ S)
    (f : BitString n → Bool) :
    ∃ P : ProbabilisticB2Circuit n
        (2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1 + sizeD),
      ComputesWithOneSidedError P f
        ((S : ℝ) * (3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480))) := by
  have hfac := one_lt_factor_of_ell_le (clyLogSqOutputLength_le_22499 hn hk)
  have hsize : 1 ≤ 2 * n + n / (32 * Nat.log 2 (Nat.log 2 n)) + 1 + sizeD :=
    Nat.le_add_right_of_le (Nat.le_add_left 1 _)
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hε : 1 ≤ (S : ℝ) * (3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by
    calc
      (1 : ℝ) ≤ 3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480) := le_of_lt hfac
      _ = 1 * (3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480)) := by ring
      _ ≤ (S : ℝ) * (3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480)) :=
        mul_le_mul_of_nonneg_right hS1 (mul_nonneg (by norm_num) (Real.exp_nonneg _))
  refine ⟨constTrueProb n _ hsize, ?_⟩
  rw [computesWithOneSidedError_iff]
  refine ⟨fun x _ _ => ?_, fun x _ => (errorProb_le_one _ f x).trans hε⟩
  dsimp [constTrueProb]
  exact constTrueCircuit_eval x

set_option exponentiation.threshold 4160 in
example (n : ℕ) (hn : n = 2 ^ 4157) (x : BitString n) :
    ¬ errorProb (constTrueProb n 1 (by decide)) (fun _ => false) x ≤
        3 * Real.exp (-(clyLogSqOutputLength n : ℝ) / 20480) := by
  rw [(errorProb_eq_one_iff _ _ x).mpr fun _ => by
    dsimp [constTrueProb]
    rw [constTrueCircuit_eval]
    decide]
  exact not_le_of_gt (clyCollisionFactor_lt_one (by rw [hn]))

-- At the lower endpoint the output is shorter and even a union over two collisions
-- has error below one. This checks the numerical premise, without assuming hardness.
example (n : ℕ) (hn : n = 2 ^ 32768) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (1280 * LL)
    ℓ = 55924 ∧ ℓ < n ∧ 2 * (5 * Real.exp (-(ℓ : ℝ) / 20480)) < 1 ∧
      ∃ H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩,
        @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) := by
  intro L LL ℓ
  have hL : L = 32768 := by
    unfold L
    rw [hn, Nat.log_pow (by decide : 1 < 2)]
  have hLL : LL = 15 := by
    unfold LL
    rw [hL]
    decide
  have hout : ℓ = 55924 := by
    unfold ℓ
    rw [hL, hLL]
    decide
  refine ⟨hout, ?_, ?_, (exists_polylogSharpHashB2_logSq (n := n) hL.ge).2⟩
  · have hpos : n ≠ 0 := by
      intro hzero
      unfold L at hL
      simp [hzero] at hL
    rw [hout]
    exact (show 55924 < 2 ^ 16 by decide).trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ L)).trans
        (Nat.pow_log_le_self _ hpos))
  · rw [hout, neg_div, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos _)]
    have he : 10 < Real.exp (5 / 2) := by
      rw [show (5 / 2 : ℝ) = (1 + 1 / 4) + (1 + 1 / 4) by norm_num,
        Real.exp_add, Real.exp_add]
      have h : 3.2 < Real.exp 1 * Real.exp (1 / 4) := by
        nlinarith only [Real.exp_one_gt_d9, Real.add_one_le_exp (1 / 4)]
      nlinarith only [h]
    norm_num
    exact he.trans_le (Real.exp_le_exp.mpr (by norm_num))

/-! ### Explicit binary-seeded hash family and asymptotic magnification -/

-- 7. Executable deterministic greedy high-girth edge list (`m = 10, d = 2, g = 3, E = 5`).
example :
    (greedyHighGirthEdges 10 2 3 5).length = 5 ∧
    (greedyHighGirthEdges 10 2 3 5).all (fun e => decide (e.1 < 10 ∧ e.2 < 10 ∧ e.1 ≠ e.2)) =
      true := by
  decide

-- 8. Executable lazy shear-translation walk vertices (`w = 2, t = 2`).
example :
    let seed : List Bool := [true, false, false, true, false, false, false, false, true, false,
      true, false]
    let verts := lazyShearWalkVertices 2 4 seed (decodePairNat 2 seed) 2
    verts.length = 3 ∧ verts.all (fun v => decide (v.1 < 4 ∧ v.2 < 4)) = true := by
  decide

-- 9. Executable expander-walk hash evaluator `expwHashEval` (`n = 4, ℓ = 3`).
example :
    let s := expwSeedLen 4 3
    (expwHashEval 4 3 (List.replicate s false) [true, false, true, true]).length = 3 := by
  decide

-- 10. Executable expander-walk Feistel permutation evaluator
-- (`p = 5, rPoly = 2, chunk = 2, t = 1`).
example :
    let s := feistelWalkSeedLen 2 2 1
    let uv := feistelWalkPermEval 5 2 2 1 (List.replicate s true) (2, 3)
    uv.1 < 5 ∧ uv.2 < 5 := by
  decide

-- 11. Executable binary-seeded `k`-wise coordinate sampler (`n = 8, q = 11, k = 4, chunk = 4`).
example :
    kwiseBitsCoordEval 8 11 4 4 (List.replicate 16 true) 3 < 8 := by
  decide

-- 12. Concrete non-vacuity witness for `clyFinalHashB2` at `n = 2 ^ (2 ^ 15)`:
-- `L = 32768`, `LL = 15`, `ℓ = 55924`, collision bound `3 * exp (-ℓ / 20480) < 1`,
-- explicit `O(ℓ * L ^ 3)` binary seed length, and `B₂` size `≤ 2 * n + n / (32 * LL) + 1`.
example (n : ℕ) (hn_eq : n = 2 ^ (2 ^ 15)) :
    let L := Nat.log 2 n
    let LL := Nat.log 2 L
    let ℓ := clyPolylogMaxOutputLength n
    ℓ = 55924 ∧
    3 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
    clyFinalSeedLen n ℓ ≤ 7000000 * ℓ * L ^ 3 ∧
    2 * n + 2 * clyModerateWidth n * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1 ∧
    Nonempty (ExplicitHashB2 n ℓ (clyFinalSeedLen n ℓ)
      (2 * n + 2 * clyModerateWidth n * ℓ + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩) := by
  intro L LL ℓ
  have hL : L = 2 ^ 15 := by
    dsimp only [L]
    rw [hn_eq]
    exact Nat.log_pow (by decide : 1 < 2) (2 ^ 15)
  have hLL : LL = 15 := by
    dsimp only [LL]
    rw [hL]
    exact Nat.log_pow (by decide : 1 < 2) 15
  have hℓ : ℓ = 55924 := by
    dsimp only [ℓ, clyPolylogMaxOutputLength]
    change L ^ 2 / (1280 * LL) = 55924
    rw [hL, hLL]
    decide
  have hn128 : 2 ^ 128 ≤ n := by
    rw [hn_eq]
    exact Nat.pow_le_pow_right (by decide) (by decide : 128 ≤ 2 ^ 15)
  have hlt : 3 * Real.exp (-(ℓ : ℝ) / 20480) < 1 := by
    rw [hℓ, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have he : (3 : ℝ) < Real.exp 2 := by
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, Real.exp_add]
      nlinarith only [Real.exp_one_gt_d9]
    have h2le : (2 : ℝ) ≤ (55924 : ℝ) / 20480 := by norm_num
    exact he.trans_le (Real.exp_le_exp.mpr h2le)
  have hmul : ℓ * (64 * LL) ≤ L ^ 2 := by
    rw [hℓ, hL, hLL]; decide
  have hsize : 2 * n + 2 * clyModerateWidth n * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1 := by
    have hdiv := sharp_hash_overhead_le n (by rw [hLL]; decide) hmul
    exact Nat.add_le_add_right (Nat.add_le_add_left hdiv _) 1
  refine ⟨hℓ, hlt, clyFinalSeedLen_le hn128 (by omega) le_rfl, hsize,
    ⟨clyFinalHashB2 n ℓ hn128 (by omega) le_rfl⟩⟩

-- 13. Non-vacuity of `clyFinalHashB2_asymptotic_step` on `clyPolylogMaxOutputLength`.
example :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyFinalHashEval q.1.1 q.1.2 q.2.1 q.2.2)
      encExplicitHashInput encBits ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun n => (clyFinalSeedLen n (clyPolylogMaxOutputLength n) : ℝ))
      (fun n => ((Nat.log 2 n : ℝ) ^ 5)) := by
  have hℓ : ∀ᶠ n in Filter.atTop,
      1 ≤ clyPolylogMaxOutputLength n ∧
        clyPolylogMaxOutputLength n ≤ clyPolylogMaxOutputLength n := by
    let k : ℕ := 16384
    filter_upwards [Filter.eventually_ge_atTop (2 ^ k)] with n hn
    refine ⟨?_, le_rfl⟩
    have hL : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    clear hn
    have hL' : 16384 ≤ Nat.log 2 n := hL
    have hLL : 14 ≤ Nat.log 2 (Nat.log 2 n) :=
      Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 14 ≤ Nat.log 2 n)
    have hpow : 1024 * Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := by
      have grow (m : ℕ) (hm : 14 ≤ m) : 1024 * m ≤ 2 ^ m := by
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m _ ih => rw [pow_succ]; omega
      exact (grow _ hLL).trans (Nat.pow_log_le_self _ (by omega))
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [hL', hLL, hpow])
  have h := clyFinalHashB2_asymptotic_step hℓ
  exact ⟨h.1, h.2.1⟩

-- 14. Executable kernel check for `clyPaddedLen` and `nthRoot_five_clyPaddedLen`.
example :
    clyPaddedLen 1 (2 ^ 4) = 32 ∧
    Nat.nthRoot 5 (clyPaddedLen 1 (2 ^ 4)) = 2 ∧
    clyPaddedLen 2 (2 ^ 12) = 243 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [clyPaddedLen_eq]
    decide
  · rw [nthRoot_five_clyPaddedLen]
    decide
  · rw [clyPaddedLen_eq]
    decide

-- 15. Asymptotic sparsity-schedule non-vacuity witness for Theorems 4.1 and 4.5:
-- `s n := clyPolylogMaxOutputLength n / 81920` eventually satisfies both
-- `1 ≤ s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n` and
-- `1 ≤ s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n`.
example :
    let s : ℕ → ℕ := fun n => clyPolylogMaxOutputLength n / 81920
    (∀ᶠ n in Filter.atTop, 1 ≤ s n ∧ 61440 * s n ≤ clyPolylogMaxOutputLength n) ∧
    (∀ᶠ n in Filter.atTop, 1 ≤ s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n) := by
  intro s
  have hbound : ∀ᶠ n in Filter.atTop, 1 ≤ s n ∧ 81920 * s n ≤ clyPolylogMaxOutputLength n := by
    let k : ℕ := 2 ^ 32
    filter_upwards [Filter.eventually_ge_atTop (2 ^ k)] with n hn
    have hL : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    clear hn
    have hLL : 32 ≤ Nat.log 2 (Nat.log 2 n) :=
      Nat.le_log_of_pow_le (by decide) hL
    have hpow : 104857600 * Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := by
      have grow (m : ℕ) (hm : 32 ≤ m) : 104857600 * m ≤ 2 ^ m := by
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m _ ih => rw [pow_succ]; omega
      exact (grow _ hLL).trans (Nat.pow_log_le_self _ (by omega))
    have h81920 : 81920 ≤ clyPolylogMaxOutputLength n := by
      change 81920 ≤ (Nat.log 2 n) ^ 2 / (1280 * Nat.log 2 (Nat.log 2 n))
      have hLL_pos : 0 < 1280 * Nat.log 2 (Nat.log 2 n) := by omega
      exact (Nat.le_div_iff_mul_le hLL_pos).mpr (by
        have h1 : 81920 * (1280 * Nat.log 2 (Nat.log 2 n)) =
            104857600 * Nat.log 2 (Nat.log 2 n) := by ring
        have h2 : Nat.log 2 n ≤ (Nat.log 2 n) ^ 2 := Nat.le_self_pow (by decide) _
        omega)
    refine ⟨(Nat.le_div_iff_mul_le (by decide)).mpr (by omega), Nat.mul_div_le _ _⟩
  exact ⟨hbound.mono fun _ ⟨h1, h2⟩ => ⟨h1, by omega⟩, hbound⟩

end CslibFrontierTests.Computability.MCSP.SharpMagnification
