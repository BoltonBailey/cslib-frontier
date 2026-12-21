/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Sipser.MinskyPapert
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.PaturiSimon
public import CslibFrontier.Computability.Communication.PatternMatrix.Duality
public import CslibFrontier.Computability.Communication.PatternMatrix.Spectral
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.ThresholdDegree
import Mathlib.Tactic.Positivity

/-!
# Sherstov's Pattern Matrix Method

Umbrella module re-exporting `PatternMatrix.Spectral` and `PatternMatrix.Duality`, together with
Sherstov's randomized communication, sign-rank, and unbounded-error (`UPP`) pattern-matrix lifting
theorems and explicit separations for Minsky–Papert `tribes` and `Cslib.parity`.

## Main results

* `Cslib.Communication.abs_sum_rect_patternMatrix_le`,
  `Cslib.Communication.abs_sum_rect_patternMatrix_le_of_pure_high_degree`,
  `Cslib.Communication.exists_discrepancy_patternFun_le_of_signed_dual`,
  `Cslib.Communication.exists_discrepancy_patternFun_le_of_not_isPTF`: rectangle bounds and
  PTF discrepancy lifting.
* `Cslib.Communication.PublicCoin.patternFun_ecomplexity_lower_bound`,
  `Cslib.Communication.PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree`,
  `Cslib.Communication.PrivateCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree`:
  pattern-matrix randomized communication lifting
  [Sherstov, Theorem 1.1][Sherstov2011PatternMatrix].
* `Cslib.Communication.signRank_patternFun_robust`,
  `Cslib.Communication.signRank_patternFun_ge_of_smooth_dual`,
  `Cslib.Communication.uppComplexityFun_patternFun_ge_of_smooth_dual`: smooth-dual sign-rank and
  unbounded-error lifting.
* `Cslib.Communication.patternFun_tribes_publicCoin_lower_bound`,
  `Cslib.Communication.patternFun_tribes_privateCoin_lower_bound`,
  `Cslib.Communication.patternFun_parity_publicCoin_lower_bound`,
  `Cslib.Communication.signRank_patternFun_parity_ge`,
  `Cslib.Communication.uppComplexityFun_patternFun_parity_ge`: explicit separations.

## References

* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix].
* [A. A. Razborov, A. A. Sherstov, *The Sign-Rank of AC⁰*][RazborovSherstov2010].
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString
open scoped BigOperators

/-! ### Sherstov's pattern-matrix randomized communication lower bounds -/

private theorem patternSpectralMax_le_of_l1_eq_one {n k d : ℕ} (hk : 1 ≤ k)
    {ψ : (Fin n → Bool) → ℝ} (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) :
    patternSpectralMax n k ψ ≤ (1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d) := by
  have h1 := patternSpectralMax_le_of_pure_high_degree (d := d) hk ψ horth
  have hexp : 𝔼 z : Fin n → Bool, |ψ z| = 1 / (2 : ℝ) ^ n := by
    rw [Fintype.expect_eq_sum_div_card, hl1]
    simp
  rwa [hexp] at h1

/-- **Cardinality-sensitive rectangle sum bound for a pure-high-degree pattern matrix**: if `ψ` is
orthogonal to degree `< d` and `∑ z, |ψ z| = 1`, then every rectangle `A × B` of
`patternMatrix n k ψ` (`1 ≤ k`) satisfies
`|∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y| ≤
  (√(2 ^ (n * k) * (2 * k) ^ n) * ((1 / 2 ^ n) / √(k ^ d))) * √(#A * #B)`. -/
theorem abs_sum_rect_patternMatrix_le {n k d : ℕ} (hk : 1 ≤ k)
    {ψ : (Fin n → Bool) → ℝ} (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) (A : Finset (Fin n → Fin k → Bool))
    (B : Finset ((Fin n → Fin k) × (Fin n → Bool))) :
    |∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y| ≤
      (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d))) *
        √((#A : ℝ) * (#B : ℝ)) := by
  have hspec_max := patternSpectralMax_le_of_l1_eq_one hk horth hl1
  have hbil := abs_sum_mul_patternMatrix_le hk ψ
    (fun x => if x ∈ A then 1 else 0) (fun y => if y ∈ B then 1 else 0)
  have hsum_AB :
      ∑ x, ∑ y, (if x ∈ A then (1 : ℝ) else 0) * patternMatrix n k ψ x y *
          (if y ∈ B then 1 else 0) =
        ∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y := by
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hA : √(∑ x : Fin n → Fin k → Bool, (if x ∈ A then (1 : ℝ) else 0) ^ 2) = √(#A : ℝ) := by
    congr 1
    simp
  have hB : √(∑ y : (Fin n → Fin k) × (Fin n → Bool),
      (if y ∈ B then (1 : ℝ) else 0) ^ 2) = √(#B : ℝ) := by
    congr 1
    simp
  rw [hsum_AB, hA, hB] at hbil
  refine hbil.trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hspec_max (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- **Rectangle sum bound for a pure-high-degree pattern matrix**: if `ψ` is orthogonal to degree
`< d` and `∑ z, |ψ z| = 1`, then every rectangle `A × B` of `patternMatrix n k ψ` (`1 ≤ k`) has
signed sum bounded by `((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / √(k ^ d)`. -/
theorem abs_sum_rect_patternMatrix_le_of_pure_high_degree {n k d : ℕ} (hk : 1 ≤ k)
    {ψ : (Fin n → Bool) → ℝ} (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) (A : Finset (Fin n → Fin k → Bool))
    (B : Finset ((Fin n → Fin k) × (Fin n → Bool))) :
    |∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y| ≤
      (1 / √((k : ℝ) ^ d)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hA_le : (#A : ℝ) ≤ (2 : ℝ) ^ (n * k) := by
    exact_mod_cast (card_le_univ A).trans_eq (by simp [pow_mul'])
  have hB_le : (#B : ℝ) ≤ (2 * (k : ℝ)) ^ n := by
    exact_mod_cast (card_le_univ B).trans_eq (by simp [Fintype.card_prod, mul_pow, mul_comm])
  calc |∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y|
      ≤ (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d))) *
          √((#A : ℝ) * (#B : ℝ)) := abs_sum_rect_patternMatrix_le hk horth hl1 A B
    _ ≤ (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d))) *
          √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul hA_le hB_le (Nat.cast_nonneg _) (by positivity)))
          (by positivity)
    _ = ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d)) := by
        rw [mul_right_comm, Real.mul_self_sqrt (by positivity)]
    _ = (1 / √((k : ℝ) ^ d)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
        rw [mul_pow]
        field_simp

/-- **Pattern-matrix discrepancy lifting from a signed pure-high-degree dual**: if `ψ` is
orthogonal to degree `≤ d`, `ℓ¹`-normalized (`∑ z, |ψ z| = 1`), and agrees in sign with `f`
(`0 ≤ signVal (f z) * ψ z`), then under `ν = absPMF (patternMatrix n k ψ)` (`1 ≤ k`), the
communication problem `patternFun n k f` has discrepancy at most `1 / √(k ^ (d + 1))`. -/
theorem exists_discrepancy_patternFun_le_of_signed_dual {n k d : ℕ} (hk : 1 ≤ k)
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ}
    (horth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) (hsign : ∀ z, 0 ≤ signVal (f z) * ψ z) :
    ∃ ν : PMF ((Fin n → Fin k → Bool) × ((Fin n → Fin k) × (Fin n → Bool))),
      discrepancy ν (patternFun n k f) ≤ 1 / √((k : ℝ) ^ (d + 1)) := by
  let Ψ := patternMatrix n k ψ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnorm_eq : ∑ x, ∑ y, |Ψ x y| = (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n := by
    simpa only [Ψ, patternMatrix, Matrix.of_apply, hl1, mul_one] using
      sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
  have hnorm_pos : 0 < ∑ x, ∑ y, |Ψ x y| := by
    rw [hnorm_eq]
    positivity
  let ν := absPMF Ψ hnorm_pos
  refine ⟨ν, ?_⟩
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy ν (patternFun n k f)
  rw [← hAB]
  have hterm (x : Fin n → Fin k → Bool) (y : (Fin n → Fin k) × (Fin n → Bool)) :
      (ν (x, y)).toReal * signVal (patternFun n k f x y) = Ψ x y / (∑ a, ∑ b, |Ψ a b|) := by
    have hnu : (ν (x, y)).toReal = |Ψ x y| / (∑ a, ∑ b, |Ψ a b|) := by
      simp only [ν, absPMF, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hnorm_pos.le)
    rw [hnu, div_mul_eq_mul_div]
    congr 1
    have h1 : signVal (f (patternProj x y)) * ψ (patternProj x y) = |ψ (patternProj x y)| := by
      rw [← abs_of_nonneg (hsign (patternProj x y)), abs_mul, abs_signVal, one_mul]
    have h2 : |ψ (patternProj x y)| * signVal (f (patternProj x y)) = ψ (patternProj x y) := by
      rw [← h1, mul_comm (signVal _), mul_assoc, signVal_mul_self, mul_one]
    simpa [Ψ, patternMatrix, patternFun] using h2
  simp_rw [hterm, ← Finset.sum_div, abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos, hnorm_eq]
  exact abs_sum_rect_patternMatrix_le_of_pure_high_degree hk
    (fun S hS => horth S (Nat.lt_succ_iff.mp hS)) hl1 A B

private theorem sqrt_four_pow (d : ℕ) : √(((4 : ℕ) : ℝ) ^ d) = (2 : ℝ) ^ d := by
  rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 d, pow_mul,
    Real.sqrt_sq (by positivity)]

/-- `ℓ¹`-normalized Hahn–Banach PTF dual via
`Cslib.BooleanAnalysis.exists_hasSignDual_of_not_isPTF`. -/
private theorem exists_signed_ptf_dual_of_not_isPTF {N d : ℕ} {f : (Fin N → Bool) → Bool}
    (hnot : ¬ IsPTF d f) :
    ∃ ψ : (Fin N → Bool) → ℝ,
      (∀ S : Finset (Fin N), #S ≤ d → fourierCoeff ψ S = 0) ∧
      (∑ z, |ψ z| = 1) ∧
      (∀ z, 0 ≤ signVal (f z) * ψ z) := by
  obtain ⟨w, hw⟩ := Cslib.BooleanAnalysis.exists_hasSignDual_of_not_isPTF hnot
  set Z := ∑ z, |w z|
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    rw [hw.sum_abs_eq]
    exact hw.sum_pos
  refine ⟨fun z => Z⁻¹ * w z,
    Cslib.BooleanAnalysis.hasPureHighDegree_iff.1 (hw.pureHighDegree.smul Z⁻¹), ?_, fun z => ?_⟩
  · simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_pos), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hZ_pos.ne'
  · rw [← mul_left_comm]
    exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hw.nonneg z)

/-- **Exponential pattern-matrix discrepancy bound from threshold degree**
[Sherstov2011PatternMatrix]: if `¬ IsPTF d f`, then there exists a distribution `ν` on the
`(N, k)`-pattern matrix (`1 ≤ k`) under which `patternFun N k f` has discrepancy at most
`1 / √(k ^ (d + 1))`. -/
theorem exists_discrepancy_patternFun_le_of_not_isPTF {N k d : ℕ} (hk : 1 ≤ k)
    {f : (Fin N → Bool) → Bool} (hnot : ¬ IsPTF d f) :
    ∃ ν : PMF ((Fin N → Fin k → Bool) × ((Fin N → Fin k) × (Fin N → Bool))),
      discrepancy ν (patternFun N k f) ≤ 1 / √((k : ℝ) ^ (d + 1)) := by
  obtain ⟨ψ, horth, hl1, hsign⟩ := exists_signed_ptf_dual_of_not_isPTF hnot
  exact exists_discrepancy_patternFun_le_of_signed_dual hk horth hl1 hsign

/-- Specializes `exists_discrepancy_patternFun_le_of_not_isPTF` to `k = 4`, simplifying
`√(4 ^ (d + 1))` to `2 ^ (d + 1)`. -/
theorem exists_discrepancy_patternFun_four_le_of_not_isPTF {n d : ℕ}
    {f : (Fin n → Bool) → Bool} (hnot : ¬ IsPTF d f) :
    ∃ ν : PMF ((Fin n → Fin 4 → Bool) × ((Fin n → Fin 4) × (Fin n → Bool))),
      discrepancy ν (patternFun n 4 f) ≤ 1 / (2 : ℝ) ^ (d + 1) := by
  obtain ⟨ν, hν⟩ := exists_discrepancy_patternFun_le_of_not_isPTF (k := 4) (by omega) hnot
  rw [sqrt_four_pow] at hν
  exact ⟨ν, hν⟩

/-- **Sherstov's pattern-matrix lifting theorem (dual-polynomial form, public-coin)**
[Sherstov, Theorem 1.1 and Section 5][Sherstov2011PatternMatrix]: if `f : (Fin n → Bool) → Bool`
admits a dual polynomial `ψ` orthogonal to degree `≤ d` with advantage `γ`, then every public-coin
protocol of depth at most `c` computing `patternFun n k f` (`1 ≤ k`) with error at most `ε`
satisfies `(γ - 2 * ε) * √(k ^ (d + 1)) ≤ 2 ^ c`. -/
theorem PublicCoin.patternFun_ecomplexity_lower_bound {n k d c : ℕ} (hk : 1 ≤ k)
    {γ ε : ℝ} {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ}
    (hdual : IsDualPoly d γ f ψ)
    {μ : PublicCoin (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)) Bool}
    (hsol : μ.Solves ε (fun x y b => patternFun n k f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    (γ - 2 * ε) * √((k : ℝ) ^ (d + 1)) ≤ (2 : ℝ) ^ c := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let Ψ := patternMatrix n k ψ
  have hnorm_eq : ∑ x, ∑ y, |Ψ x y| = (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n := by
    have h := sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
    simpa only [Ψ, patternMatrix, Matrix.of_apply, hdual.l1_eq_one, mul_one] using h
  have hnorm_pos : 0 < ∑ x, ∑ y, |Ψ x y| := by
    rw [hnorm_eq]
    positivity
  have hcorr : γ * (∑ x, ∑ y, |Ψ x y|) ≤ ∑ x, ∑ y, Ψ x y * signVal (patternFun n k f x y) := by
    have h := sum_patternProj (n := n) (k := k) (fun z => ψ z * signVal (f z))
    rw [hnorm_eq]
    have hrew : ∑ x, ∑ y, Ψ x y * signVal (patternFun n k f x y) =
        (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n * ∑ z, ψ z * signVal (f z) := by
      simpa only [Ψ, patternMatrix, patternFun, Matrix.of_apply] using h
    rw [hrew]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n := by positivity
    nlinarith [hdual.corr_ge]
  have hrect : ∀ (A : Finset (Fin n → Fin k → Bool))
      (B : Finset ((Fin n → Fin k) × (Fin n → Bool))),
      |∑ x ∈ A, ∑ y ∈ B, Ψ x y| ≤ (1 / √((k : ℝ) ^ (d + 1))) * (∑ x, ∑ y, |Ψ x y|) := fun A B => by
    rw [hnorm_eq]
    exact abs_sum_rect_patternMatrix_le_of_pure_high_degree hk
      (fun S hS => hdual.orth S (Nat.lt_succ_iff.mp hS)) hdual.l1_eq_one A B
  have hgd := PublicCoin.generalized_discrepancy_bound Ψ hnorm_pos hcorr hrect hsol hdepth
  have hsqrt_pos : 0 < √((k : ℝ) ^ (d + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hgd hsqrt_pos.le
  rw [mul_assoc, one_div_mul_cancel hsqrt_pos.ne', mul_one] at hmul
  exact hmul

/-- **Sherstov's pattern-matrix lifting theorem from approximate degree (public-coin)**
[Sherstov, Theorem 1.1][Sherstov2011PatternMatrix]: if `f : (Fin n → Bool) → Bool` cannot be
`ε₀`-approximated by a degree-`d` polynomial (`0 ≤ ε₀`), then every public-coin protocol of depth
at most `c` computing `patternFun n k f` (`1 ≤ k`) with error at most `ε` satisfies
`(ε₀ - 2 * ε) * √(k ^ (d + 1)) ≤ 2 ^ c`. -/
theorem PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree
    {n k d c : ℕ} (hk : 1 ≤ k) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀)
    {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    {μ : PublicCoin (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)) Bool}
    (hsol : μ.Solves ε (fun x y b => patternFun n k f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    (ε₀ - 2 * ε) * √((k : ℝ) ^ (d + 1)) ≤ (2 : ℝ) ^ c := by
  obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree hε₀ hnot
  exact PublicCoin.patternFun_ecomplexity_lower_bound hk hdual hsol hdepth

/-- **Sherstov's pattern-matrix lifting theorem from approximate degree (private-coin)**: the same
exponential lower bound holds for private-coin randomized protocols. -/
theorem PrivateCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree
    {n k d a b c : ℕ} (hk : 1 ≤ k) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀)
    {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    {P : PrivateCoin a b (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)) Bool}
    (hsol : P.Solves ε (fun x y b => patternFun n k f x y = b) Set.univ Set.univ)
    (hdepth : P.depth ≤ c) :
    (ε₀ - 2 * ε) * √((k : ℝ) ^ (d + 1)) ≤ (2 : ℝ) ^ c := by
  refine PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree hk hε₀ hnot
    hsol.toPublicCoin ?_
  calc P.toPublicCoin.depth ≤ P.depth := PrivateCoin.depth_toPublicCoin_le P
    _ ≤ c := Nat.cast_le.mpr hdepth

/-! ### Smooth-dual lifting to sign-rank and unbounded-error communication -/

/-- **Robust smooth-dual pattern-matrix sign-rank lower bound** [Sherstov2011PatternMatrix]
[RazborovSherstov2010]: for any `f : (Fin n → Bool) → Bool`, any `ψ : (Fin n → Bool) → ℝ` with
vanishing Fourier coefficients on sets of size `< d`, any `k ≥ 1`, and any margin `μ : ℝ`:
`μ ≤ ((𝔼 |ψ|) / √(k ^ d) + 𝔼 max 0 (μ - (-1)^{f z} ψ z)) · signRank (patternFun n k f)`. -/
theorem signRank_patternFun_robust {n k d : ℕ} (hk : 1 ≤ k)
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ) (μ : ℝ)
    (hdeg : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0) :
    μ ≤ ((𝔼 z : Fin n → Bool, |ψ z|) / √((k : ℝ) ^ d) +
        𝔼 z : Fin n → Bool, max 0 (μ - signVal (f z) * ψ z)) *
      signRank (patternFun n k f) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  let X := Fin n → Fin k → Bool
  let Y := (Fin n → Fin k) × (Fin n → Bool)
  let M := patternMatrix n k ψ
  let B : ℝ := (𝔼 z : Fin n → Bool, |ψ z|) / √((k : ℝ) ^ d)
  set N : ℝ := √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) with hN_def
  have hN_pos : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hspec_max : patternSpectralMax n k ψ ≤ B :=
    patternSpectralMax_le_of_pure_high_degree (d := d) hk ψ hdeg
  have hforster := mul_card_mul_card_le_add_mul_signRank (patternFun n k f) M (μ := μ)
    (lam := N * B)
    (fun p q => by
      have hbil := abs_sum_mul_patternMatrix_le hk ψ p q
      refine hbil.trans ?_
      have h1 : N * patternSpectralMax n k ψ ≤ N * B :=
        mul_le_mul_of_nonneg_left hspec_max hN_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  obtain ⟨hcardX, hcardY⟩ := card_patternSides_real n k
  have hXY : (Fintype.card X : ℝ) * Fintype.card Y = (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n := by
    rw [hcardX, hcardY]
  have hXY_pos : (0 : ℝ) < (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n := by positivity
  have hsqrtXY : √((Fintype.card X : ℝ) * Fintype.card Y) = N := by rw [hXY]
  have hdef : ∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
        max 0 (μ - signMatrix ℝ (patternFun n k f) x y * M x y) =
      ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
        𝔼 z : Fin n → Bool, max 0 (μ - signVal (f z) * ψ z) := by
    have hcongr : (∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
          max 0 (μ - signMatrix ℝ (patternFun n k f) x y * M x y)) =
        ∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
          (fun z => max 0 (μ - signVal (f z) * ψ z)) (patternProj x y) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        dsimp only [M]
        rw [signMatrix_apply_eq_signVal, patternFun, patternMatrix, Matrix.of_apply]
    rw [hcongr, sum_patternProj (n := n) (k := k)
        (fun z => max 0 (μ - signVal (f z) * ψ z)),
      expect_eq_sum_div_card, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hNN : N * B * N = ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * B := by
    rw [mul_right_comm, Real.mul_self_sqrt hXY_pos.le]
  rw [hsqrtXY, hdef, hNN, mul_assoc μ, hXY] at hforster
  have hforster' : ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * μ ≤
      ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
        ((B + 𝔼 z : Fin n → Bool, max 0 (μ - signVal (f z) * ψ z)) *
          signRank (patternFun n k f)) := by
    linarith
  exact le_of_mul_le_mul_left hforster' hXY_pos

/-- **Smooth-dual pattern-matrix sign-rank lifting** via Forster's theorem (`Forster.lean`):
if `ψ` is orthogonal to degree `< d`, `ℓ¹`-normalized (`∑ z, |ψ z| = 1`), and agrees in sign
with `f` with pointwise margin `δ / 2 ^ n ≤ signVal (f z) * ψ z`, then
`δ * √(k ^ d) ≤ signRank (patternFun n k f)`. -/
theorem signRank_patternFun_ge_of_smooth_dual {n k d : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (hmargin : ∀ z, δ / (2 : ℝ) ^ n ≤ signVal (f z) * ψ z) :
    δ * √((k : ℝ) ^ d) ≤ (signRank (patternFun n k f) : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hrob := signRank_patternFun_robust hk f ψ (δ / (2 : ℝ) ^ n) horth
  have hexp_abs : (𝔼 z : Fin n → Bool, |ψ z|) = 1 / (2 : ℝ) ^ n := by
    rw [expect_eq_sum_div_card, hl1, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hexp_def :
      (𝔼 z : Fin n → Bool, max 0 (δ / (2 : ℝ) ^ n - signVal (f z) * ψ z)) = 0 := by
    rw [expect_eq_sum_div_card, sum_eq_zero fun z _ =>
      max_eq_left (sub_nonpos.2 (hmargin z)), zero_div]
  rw [hexp_abs, hexp_def, add_zero] at hrob
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsqrt : (0 : ℝ) < √((k : ℝ) ^ d) := Real.sqrt_pos.mpr (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hrob (mul_pos h2n hsqrt).le
  have hlhs : δ / (2 : ℝ) ^ n * ((2 : ℝ) ^ n * √((k : ℝ) ^ d)) = δ * √((k : ℝ) ^ d) := by
    field_simp
  have hrhs : 1 / (2 : ℝ) ^ n / √((k : ℝ) ^ d) * (signRank (patternFun n k f) : ℝ) *
      ((2 : ℝ) ^ n * √((k : ℝ) ^ d)) = (signRank (patternFun n k f) : ℝ) := by
    field_simp
  linarith

/-- **Smooth-dual pattern-matrix unbounded-error (`UPP`) lower bound** via Forster + Paturi–Simon:
if `f` admits a `δ`-smooth dual of pure high degree `≥ d` and `(r : ℝ) ≤ δ * √(k ^ d)`, then
`⌈log₂ r⌉ ≤ PrivateCoin.uppComplexityFun (patternFun n k f)`. -/
theorem uppComplexityFun_patternFun_ge_of_smooth_dual {n k d : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (hmargin : ∀ z, δ / (2 : ℝ) ^ n ≤ signVal (f z) * ψ z)
    {r : ℕ} (hr : (r : ℝ) ≤ δ * √((k : ℝ) ^ d)) :
    (Nat.clog 2 r : ℕ∞) ≤ PrivateCoin.uppComplexityFun (patternFun n k f) := by
  have hsr : r ≤ signRank (patternFun n k f) := by
    have hreal : (r : ℝ) ≤ (signRank (patternFun n k f) : ℝ) :=
      hr.trans (signRank_patternFun_ge_of_smooth_dual hk f ψ horth hl1 hmargin)
    exact_mod_cast hreal
  exact (Nat.cast_le.mpr (Nat.clog_mono_right 2 hsr)).trans
    (PrivateCoin.clog_signRank_le_uppComplexityFun (patternFun n k f))

/-! ### Explicit separations: Minsky–Papert tribes (`AC⁰`) and parity -/

private theorem patternFun_four_publicCoin_lower_bound_of_dual {n d s : ℕ} (hd : 1 ≤ d)
    {γ ε : ℝ} {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ}
    (hdual : IsDualPoly (d - 1) γ f ψ) (hgap : 1 ≤ (2 : ℝ) ^ s * (γ - 2 * ε)) :
    ((d - s : ℕ) : ℕ∞) ≤ PublicCoin.ecomplexityFun ε (patternFun n 4 f) := by
  rw [PublicCoin.ecomplexityFun, PublicCoin.le_ecomplexity_iff]
  intro μ hsol
  by_cases hfin : μ.depth = ⊤
  · simp [hfin]
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hc, Nat.cast_le]
    have hlb := PublicCoin.patternFun_ecomplexity_lower_bound (k := 4) (by omega) hdual hsol
      (by rw [hc])
    rw [show d - 1 + 1 = d by omega, sqrt_four_pow] at hlb
    have hpow : (2 : ℝ) ^ (d - s) ≤ (2 : ℝ) ^ c := by
      rcases lt_or_ge d s with hlt | hge
      · rw [Nat.sub_eq_zero_of_le hlt.le, pow_zero]
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      · have hmul := mul_le_mul_of_nonneg_right hgap (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d - s))
        have h2 : (2 : ℝ) ^ s * (2 : ℝ) ^ (d - s) = (2 : ℝ) ^ d := by
          rw [← pow_add, Nat.add_sub_cancel' hge]
        have h3 : (2 : ℝ) ^ s * (γ - 2 * ε) * (2 : ℝ) ^ (d - s) = (γ - 2 * ε) * (2 : ℝ) ^ d := by
          calc (2 : ℝ) ^ s * (γ - 2 * ε) * (2 : ℝ) ^ (d - s)
              = (γ - 2 * ε) * ((2 : ℝ) ^ s * (2 : ℝ) ^ (d - s)) := by ring
            _ = (γ - 2 * ε) * (2 : ℝ) ^ d := by rw [h2]
        linarith
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by exact_mod_cast hpow)

/-- **Explicit `AC⁰` randomized communication lower bound (public-coin)** via Minsky–Papert tribes
and Sherstov's pattern matrix method: for every `m ≥ 1`, the `(4 * m ^ 3, 4)`-pattern function of
`BitString.tribes (4 * m ^ 2) m` has `1 / 3`-error public-coin communication complexity at least
`m - 3` (`(m - 3 : ℕ) ≤ PublicCoin.ecomplexityFun (1 / 3) ...`, i.e., `Ω(N ^ (1 / 3))` in the
number of input bits `N = 16 * m ^ 3`). -/
theorem patternFun_tribes_publicCoin_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    ((m - 3 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 3)
        (patternFun (m * (4 * m ^ 2)) 4 (BitString.tribes (4 * m ^ 2) m)) := by
  obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree (d := m - 1) (ε := 5 / 6)
    (by norm_num) (not_isApproxByDegree_of_not_isPTF (by norm_num)
      (not_isPTF_minskyPapert_of_lt (m := m) (by omega)))
  exact patternFun_four_publicCoin_lower_bound_of_dual hm hdual (by norm_num)

/-- **Explicit `AC⁰` randomized communication lower bound (private-coin)**: the same
`Ω(N ^ (1 / 3))` lower bound holds for private-coin randomized protocols. -/
theorem patternFun_tribes_privateCoin_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    ((m - 3 : ℕ) : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3)
        (patternFun (m * (4 * m ^ 2)) 4 (BitString.tribes (4 * m ^ 2) m)) :=
  (patternFun_tribes_publicCoin_lower_bound m hm).trans (PublicCoin.ecomplexity_le_privateCoin ..)

/-- Exact smooth dual polynomial for `Cslib.parity n`: `ψ z = signVal (parity n z) / 2 ^ n`. -/
private theorem isDualPoly_parity (n : ℕ) :
    let ψ : (Fin n → Bool) → ℝ := fun z => signVal (Cslib.parity n z) / (2 : ℝ) ^ n
    (∀ S : Finset (Fin n), #S < n → fourierCoeff ψ S = 0) ∧
    (∑ z, |ψ z| = 1) ∧
    (∀ z, (1 : ℝ) / (2 : ℝ) ^ n ≤ signVal (Cslib.parity n z) * ψ z) ∧
    (1 ≤ ∑ z, ψ z * signVal (Cslib.parity n z)) := by
  intro ψ
  have hpar (z : Fin n → Bool) : signVal (Cslib.parity n z) = chi ℝ Finset.univ z := by
    rw [Cslib.parity, chi_eq_neg_one_pow_parityOn, signVal_eq_neg_one_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    have hne : Finset.univ ≠ S := fun h => by
      rw [← h, card_univ, Fintype.card_fin] at hS
      omega
    have h1 := expect_chi_mul_chi (Finset.univ : Finset (Fin n)) S
    rw [ite_eq_right hne] at h1
    have hrew : fourierCoeff ψ S =
        ((2 : ℝ) ^ n)⁻¹ * 𝔼 z : Fin n → Bool, chi ℝ Finset.univ z * chi ℝ S z := by
      rw [fourierCoeff, Finset.mul_expect]
      refine Finset.expect_congr rfl fun z _ => by simp only [ψ, hpar, div_eq_inv_mul, mul_assoc]
    rw [hrew, h1, mul_zero]
  · have hterm (z : Fin n → Bool) : |ψ z| = 1 / (2 : ℝ) ^ n := by
      simp only [ψ, abs_div, abs_signVal, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    simp [hterm]
  · intro z
    simp only [ψ, mul_div_assoc', signVal_mul_self]
    exact le_rfl
  · have hterm (z : Fin n → Bool) : ψ z * signVal (Cslib.parity n z) = 1 / (2 : ℝ) ^ n := by
      simp only [ψ, div_mul_eq_mul_div, signVal_mul_self]
    simp [hterm]

/-- **Linear bounded-error randomized lower bound for `patternFun n 4 (parity n)`**: for every
`n ≥ 1`, `n - 2 ≤ PublicCoin.ecomplexityFun (1 / 3) (patternFun n 4 (parity n))`. -/
theorem patternFun_parity_publicCoin_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ((n - 2 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 3) (patternFun n 4 (Cslib.parity n)) := by
  obtain ⟨horth, hl1, _, hcorr⟩ := isDualPoly_parity n
  exact patternFun_four_publicCoin_lower_bound_of_dual hn
    ⟨fun S hS => horth S (by omega), hl1, hcorr⟩ (by norm_num)

/-- **Exponential sign-rank lower bound for `patternFun n 4 (parity n)`**:
`2 ^ n ≤ signRank (patternFun n 4 (parity n))`. -/
theorem signRank_patternFun_parity_ge (n : ℕ) :
    2 ^ n ≤ signRank (patternFun n 4 (Cslib.parity n)) := by
  obtain ⟨horth, hl1, hmargin, _⟩ := isDualPoly_parity n
  have h := signRank_patternFun_ge_of_smooth_dual (k := 4) (d := n) (δ := 1) (by omega)
    (Cslib.parity n) (fun z => signVal (Cslib.parity n z) / (2 : ℝ) ^ n) horth hl1 hmargin
  rw [one_mul, sqrt_four_pow] at h
  exact_mod_cast h

/-- **Linear unbounded-error (`UPP`) communication lower bound for `patternFun n 4 (parity n)`**:
`n ≤ PrivateCoin.uppComplexityFun (patternFun n 4 (parity n))`. -/
theorem uppComplexityFun_patternFun_parity_ge (n : ℕ) :
    (n : ℕ∞) ≤ PrivateCoin.uppComplexityFun (patternFun n 4 (Cslib.parity n)) := by
  have hsr := signRank_patternFun_parity_ge n
  have hclog : n ≤ Nat.clog 2 (signRank (patternFun n 4 (Cslib.parity n))) :=
    calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by omega)).symm
      _ ≤ Nat.clog 2 (signRank (patternFun n 4 (Cslib.parity n))) := Nat.clog_mono_right 2 hsr
  exact (Nat.cast_le.mpr hclog).trans
    (PrivateCoin.clog_signRank_le_uppComplexityFun (patternFun n 4 (Cslib.parity n)))

end Cslib.Communication
