/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.InvarianceNoise
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import CslibFrontier.Foundations.Probability.Gaussian.BorellOneDim
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import CslibFrontier.Tactic.SumRing

/-!
# The Majority Is Stablest Theorem

For `0 ≤ ρ ≤ 1` (`0 ≤ ρ < 1` in `Cslib.BitString.majorityIsStablest_of_delta_tau`) and `ε > 0`,
there exist `δ > 0` and `τ > 0` (explicitly `majorityIsStablestDelta ρ ε` and
`majorityIsStablestTau ρ ε` when `ρ < 1`, independent of the dimension `n`) such that every
function `f : (ι → Bool) → [0, 1]` whose `(1 - δ)`-stable influences are all at most `τ` satisfies
`Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + ε`
(`Cslib.BitString.majorityIsStablest_of_delta_tau`, `Cslib.BitString.majorityIsStablest`,
[MosselODonnellOleszkiewicz2010], [O'Donnell, §11.7 (Majority Is Stablest)][ODonnell2014]). At
`ρ = 1` the inequality holds unconditionally with no influence hypothesis and zero additive error.
When `𝔼 f = 1/2`, the right-hand side is
`1/2 - arccos ρ / (2π) + ε` (`Cslib.BitString.majorityIsStablest_expect_eq_half`), and for a
`[-1, 1]`-valued (or Boolean `±1`-valued) function of mean `0` it reads
`Stab_ρ[f] ≤ 1 - 2 / π · arccos ρ + ε` (`Cslib.BitString.majorityIsStablest_of_expect_eq_zero`,
`Cslib.BitString.majorityIsStablest_signVal`).

## Proof outline

Given `f : (ι → Bool) → [0, 1]`:

1. Smooth `f` on the cube by `g = T_{1 - δ} f`. Choosing `δ` small relative to `(1 - ρ) ε` makes
   `Stab_ρ[f] - Stab_ρ[g] = ∑_{S ≠ ∅} ρ^|S| (1 - (1 - δ)^{2|S|}) f̂(S)² ≤ 2 δ / (1 - ρ) ≤ ε / 2`,
   preserving `ρ` unchanged (so no continuity of `Λ_ρ` in `ρ` is needed).
2. Let `G` be the Fourier multilinear expansion `multilinearEval (fourierCoeff g)` evaluated on
   standard Gaussians `z ~ γⁿ`. Then `E[G] = 𝔼 f` and `gaussianNoiseStability ρ G = Stab_ρ[g]`.
3. Clip `G` to `[0, 1]` via `H(z) = max 0 (min 1 (G z))`. Unconditional Gaussian Borell
   (`Cslib.ForMathlib.ProbabilityTheory.gaussianNoiseStability_le_gaussianQuadrant`) gives
   `gaussianNoiseStability ρ H ≤ Λ_ρ(E[H], E[H])`.
4. By Cauchy–Schwarz on `correlatedGaussianPi ι ρ` and Lipschitzness of `α ↦ Λ_ρ(α, α)`, moving
   between `G` and `H` costs at most `4 √E[dist(G, [0, 1])²]`.
5. Split `G = G^{≤k} + G^{>k}` at a fixed degree `k` depending only on `δ, ε`. Then
   `E[(G^{>k})²] ≤ (1 - δ)^{2k}`. For `G^{≤k}`, bound `dist(t, [0, 1])²` above by
   `min(dist(t, [0, 1]), R)² + dist(t, [0, 1])⁴ / R²`: the capped term is `2 R`-Lipschitz, hence
   controlled by the cube invariance principle
   (`abs_expect_comp_sub_integral_comp_multilinearEval_le_of_lipschitzWith`) since `g(x) ∈ [0, 1]`,
   and the `R⁻²` tail is controlled by the Bonami Lemma (`integral_multilinearEval_pow_four_le`)
   since `dist(t, [0, 1]) ≤ |t - 𝔼 f|`. Choosing `k`, `R`, and finally `τ` explicitly in sequence
   makes `4 √E[dist(G, [0, 1])²] ≤ ε / 2`.

## Main definitions

* `Cslib.BitString.majorityIsStablestDelta`, `Cslib.BitString.majorityIsStablestTau`: explicit
  positive parameters `δ` and `τ` for Majority Is Stablest on `0 ≤ ρ < 1`, `ε > 0`.

## Main results

* `Cslib.BitString.majorityIsStablest_of_delta_tau`: Majority Is Stablest with the explicit
  parameters `majorityIsStablestDelta` and `majorityIsStablestTau`.
* `Cslib.BitString.majorityIsStablest`: existential statement across all `0 ≤ ρ ≤ 1` and `ε > 0`.
* `Cslib.BitString.majorityIsStablest_expect_eq_half`: balanced `[0, 1]`-valued form
  (`Stab_ρ[f] ≤ 1/2 - arccos ρ / (2π) + ε`).
* `Cslib.BitString.majorityIsStablest_of_expect_eq_zero`,
  `Cslib.BitString.majorityIsStablest_signVal`: balanced `[-1, 1]`-valued and Boolean forms
  (`Stab_ρ[f] ≤ 1 - 2 / π · arccos ρ + ε`).

## References

* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low influences:
  Invariance and optimality*][MosselODonnellOleszkiewicz2010]
* [E. Mossel and J. Neeman, *Robust optimality of Gaussian noise stability*][MosselNeeman2015]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 11.7.
-/

public section

universe u

namespace Cslib.BitString

open Finset MeasureTheory ProbabilityTheory Real Set
open Cslib.ForMathlib.ProbabilityTheory (gaussianNoiseStability_le_gaussianQuadrant)
open scoped BigOperators NNReal

/-! ### Explicit parameters -/

/-- Auxiliary squared distance tolerance `(ε / 8)²`. -/
private noncomputable def misEta (ε : ℝ) : ℝ := (ε / 8) ^ 2

/-- Explicit smoothing parameter `δ = min (1/2) (ε (1 - ρ) / 4)` for Majority Is Stablest. -/
@[expose] noncomputable def majorityIsStablestDelta (ρ ε : ℝ) : ℝ :=
  min (1 / 2) (ε * (1 - ρ) / 4)

/-- Auxiliary degree cutoff `k = ⌈12 / (δ · η)⌉₊ + 1` in the proof of Majority Is Stablest. -/
private noncomputable def misDeg (ρ ε : ℝ) : ℕ :=
  Nat.ceil (12 / (majorityIsStablestDelta ρ ε * misEta ε)) + 1

/-- Auxiliary cap radius `R = max 1 (6 · 9^k / η)` in the proof of Majority Is Stablest. -/
private noncomputable def misRadius (ρ ε : ℝ) : ℝ :=
  max 1 (6 * (9 : ℝ) ^ misDeg ρ ε / misEta ε)

/-- Explicit stable-influence threshold `τ` for Majority Is Stablest on `0 ≤ ρ < 1`, `ε > 0`. -/
@[expose] noncomputable def majorityIsStablestTau (ρ ε : ℝ) : ℝ :=
  let η : ℝ := (ε / 8) ^ 2
  let δ : ℝ := majorityIsStablestDelta ρ ε
  let k : ℕ := Nat.ceil (12 / (δ * η)) + 1
  let R : ℝ := max 1 (6 * (9 : ℝ) ^ k / η)
  (η / (108 * R * (2 : ℝ) ^ k)) ^ 4

private theorem majorityIsStablestTau_eq (ρ ε : ℝ) :
    majorityIsStablestTau ρ ε =
      (misEta ε / (108 * misRadius ρ ε * (2 : ℝ) ^ misDeg ρ ε)) ^ 4 :=
  rfl

private theorem misEta_pos {ε : ℝ} (hε : 0 < ε) : 0 < misEta ε := by
  unfold misEta
  positivity

/-- The explicit smoothing parameter `majorityIsStablestDelta ρ ε` is positive when `ρ < 1` and
`ε > 0`. -/
theorem majorityIsStablestDelta_pos {ρ ε : ℝ} (hρ : ρ < 1) (hε : 0 < ε) :
    0 < majorityIsStablestDelta ρ ε := by
  unfold majorityIsStablestDelta
  exact lt_min (by norm_num) (div_pos (mul_pos hε (sub_pos.2 hρ)) (by norm_num))

private theorem majorityIsStablestDelta_le_half (ρ ε : ℝ) : majorityIsStablestDelta ρ ε ≤ 1 / 2 :=
  min_le_left _ _

private theorem misRadius_ge_one (ρ ε : ℝ) : 1 ≤ misRadius ρ ε :=
  le_max_left _ _

/-- The explicit influence threshold `majorityIsStablestTau ρ ε` is positive when `ε > 0`. -/
theorem majorityIsStablestTau_pos (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < majorityIsStablestTau ρ ε := by
  rw [majorityIsStablestTau_eq]
  have hη := misEta_pos hε
  have hR : 0 < misRadius ρ ε := zero_lt_one.trans_le (misRadius_ge_one ρ ε)
  positivity

/-! ### Elementary real inequalities -/

/-- `1 - (1 - δ)^m ≤ m · δ` for `δ ≤ 1` (by Bernoulli's inequality in reverse). -/
private theorem one_sub_pow_le_mul {δ : ℝ} (hδ1 : δ ≤ 1) (m : ℕ) :
    1 - (1 - δ) ^ m ≤ m * δ := by
  have h := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ 1 - δ) m
  linarith

/-- For `0 ≤ ρ < 1` and every `m : ℕ`, `m · ρ^m ≤ 1 / (1 - ρ)`. -/
private theorem natCast_mul_pow_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    (m : ℝ) * ρ ^ m ≤ 1 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hρ1
  rcases m with _ | m
  · simp only [CharP.cast_eq_zero, zero_mul]
    exact div_nonneg zero_le_one h1ρ.le
  have hgeom : (∑ j ∈ range (m + 1), ρ ^ j) * (1 - ρ) = 1 - ρ ^ (m + 1) :=
    geom_sum_mul_neg ρ (m + 1)
  have hsum : ((m + 1 : ℕ) : ℝ) * ρ ^ m ≤ ∑ j ∈ range (m + 1), ρ ^ j := by
    have := sum_le_sum fun j (hj : j ∈ range (m + 1)) =>
      pow_le_pow_of_le_one hρ0 hρ1.le (Nat.lt_succ_iff.1 (mem_range.1 hj))
    simpa only [sum_const, card_range, nsmul_eq_mul] using this
  have hmul : ((m + 1 : ℕ) : ℝ) * ρ ^ m * (1 - ρ) ≤ 1 := by
    calc ((m + 1 : ℕ) : ℝ) * ρ ^ m * (1 - ρ)
        ≤ (∑ j ∈ range (m + 1), ρ ^ j) * (1 - ρ) := mul_le_mul_of_nonneg_right hsum h1ρ.le
      _ = 1 - ρ ^ (m + 1) := hgeom
      _ ≤ 1 := sub_le_self _ (pow_nonneg hρ0 _)
  rw [le_div_iff₀ h1ρ]
  calc ((m + 1 : ℕ) : ℝ) * ρ ^ (m + 1) * (1 - ρ)
      = ((m + 1 : ℕ) : ℝ) * ρ ^ m * (1 - ρ) * ρ := by rw [pow_succ]; ring
    _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hmul hρ0
    _ = ρ := one_mul ρ
    _ ≤ 1 := hρ1.le

/-- Geometric tail: `(1 - δ)^k ≤ (k · δ)⁻¹` for `0 < δ ≤ 1` and `k ≥ 1`. -/
private theorem one_sub_pow_le_inv_mul {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ}
    (hk : 0 < k) : (1 - δ) ^ k ≤ ((k : ℝ) * δ)⁻¹ := by
  have hkδ : 0 < (k : ℝ) * δ := mul_pos (Nat.cast_pos.2 hk) hδ0
  have h1 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
    simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
  have hprod : (1 - δ) ^ k * (1 + δ) ^ k ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) ?_
    nlinarith [sq_nonneg δ]
  have h2 : (1 - δ) ^ k * ((k : ℝ) * δ) ≤ 1 := by
    calc (1 - δ) ^ k * ((k : ℝ) * δ)
        ≤ (1 - δ) ^ k * (1 + (k : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) k)
      _ ≤ (1 - δ) ^ k * (1 + δ) ^ k :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) k)
      _ ≤ 1 := hprod
  rw [← one_div, le_div_iff₀ hkδ]
  exact h2

/-! ### Clipping and distance to `[0, 1]` -/

/-- Clamp a real number to `[0, 1]`. -/
private def clip01 (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Distance from `t : ℝ` to the unit interval `[0, 1]`. -/
private def dist01 (t : ℝ) : ℝ := |t - clip01 t|

/-- Smoothly capped squared distance `min (dist01 t) R ^ 2`. -/
private noncomputable def cappedDistSq (R t : ℝ) : ℝ := min (dist01 t) R ^ 2

private theorem clip01_mem_Icc (t : ℝ) : clip01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem dist01_nonneg (t : ℝ) : 0 ≤ dist01 t :=
  abs_nonneg _

private theorem dist01_le_abs_sub {t y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : dist01 t ≤ |t - y| := by
  simp only [dist01, clip01]
  rcases le_total t 0 with ht0 | ht0
  · rw [min_eq_right (ht0.trans zero_le_one), max_eq_left ht0, sub_zero, abs_of_nonpos ht0,
      abs_of_nonpos (by linarith [hy.1])]
    linarith [hy.1]
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht0, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left ht1, max_eq_right zero_le_one, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith [hy.2])]
      linarith [hy.2]

private theorem dist01_eq_formula (t : ℝ) : dist01 t = max 0 (|t - 1 / 2| - 1 / 2) := by
  simp only [dist01, clip01]
  rcases le_total t 0 with ht0 | ht0
  · rw [min_eq_right (ht0.trans zero_le_one), max_eq_left ht0, sub_zero, abs_of_nonpos ht0,
      abs_of_nonpos (by linarith : t - 1 / 2 ≤ 0)]
    rw [show -(t - 1 / 2) - 1 / 2 = -t by ring, max_eq_right (by linarith)]
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht0, sub_self, abs_zero]
      have habs : |t - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [max_eq_left (by linarith)]
    · rw [min_eq_left ht1, max_eq_right zero_le_one, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith : 0 ≤ t - 1 / 2)]
      rw [show t - 1 / 2 - 1 / 2 = t - 1 by ring, max_eq_right (by linarith)]

private theorem lipschitzWith_dist01 : LipschitzWith 1 dist01 := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, dist01_eq_formula]
  have hmax (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left hx, max_eq_left hy]
  calc |max 0 (|a - 1 / 2| - 1 / 2) - max 0 (|b - 1 / 2| - 1 / 2)|
      ≤ |(|a - 1 / 2| - 1 / 2) - (|b - 1 / 2| - 1 / 2)| := hmax _ _
    _ = |(|a - 1 / 2|) - (|b - 1 / 2|)| := by ring_nf
    _ ≤ |(a - 1 / 2) - (b - 1 / 2)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |a - b| := by ring_nf

private theorem lipschitzWith_cappedDistSq {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith ⟨2 * R, mul_nonneg (by norm_num) hR⟩ (cappedDistSq R) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [Real.dist_eq, cappedDistSq]
  have hu : 0 ≤ min (dist01 a) R ∧ min (dist01 a) R ≤ R :=
    ⟨le_min (dist01_nonneg a) hR, min_le_right _ _⟩
  have hv : 0 ≤ min (dist01 b) R ∧ min (dist01 b) R ≤ R :=
    ⟨le_min (dist01_nonneg b) hR, min_le_right _ _⟩
  have hsq : |min (dist01 a) R ^ 2 - min (dist01 b) R ^ 2| =
      |min (dist01 a) R + min (dist01 b) R| * |min (dist01 a) R - min (dist01 b) R| := by
    rw [← abs_mul]; congr 1; ring
  have hmin : |min (dist01 a) R - min (dist01 b) R| ≤ |dist01 a - dist01 b| := by
    rcases le_total (dist01 a) R with ha | ha <;> rcases le_total (dist01 b) R with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · simp [min_eq_right ha, min_eq_right hb]
  have hsum : |min (dist01 a) R + min (dist01 b) R| ≤ 2 * R := by
    rw [abs_of_nonneg (by linarith [hu.1, hv.1])]; linarith [hu.2, hv.2]
  have hlip : |dist01 a - dist01 b| ≤ |a - b| := by
    simpa [Real.dist_eq] using lipschitzWith_dist01.dist_le_mul a b
  calc |min (dist01 a) R ^ 2 - min (dist01 b) R ^ 2|
      ≤ (2 * R) * |min (dist01 a) R - min (dist01 b) R| := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    _ ≤ (2 * R) * |a - b| := mul_le_mul_of_nonneg_left (hmin.trans hlip) (by positivity)

private theorem dist01_sq_le_cappedDistSq_add {R : ℝ} (hR : 0 < R) (t : ℝ) :
    dist01 t ^ 2 ≤ cappedDistSq R t + dist01 t ^ 4 / R ^ 2 := by
  unfold cappedDistSq
  rcases le_total (dist01 t) R with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (div_nonneg (pow_nonneg (dist01_nonneg t) 4) (sq_nonneg R))
  · have h4 : dist01 t ^ 2 ≤ dist01 t ^ 4 / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR)]
      have hsq : R ^ 2 ≤ dist01 t ^ 2 := by nlinarith [dist01_nonneg t]
      calc dist01 t ^ 2 * R ^ 2 ≤ dist01 t ^ 2 * dist01 t ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = dist01 t ^ 4 := by ring
    exact h4.trans (le_add_of_nonneg_left (sq_nonneg _))

private theorem cappedDistSq_le_sq_sub {R t y : ℝ} (hR : 0 ≤ R) (hy : y ∈ Icc (0 : ℝ) 1) :
    cappedDistSq R t ≤ (t - y) ^ 2 := by
  unfold cappedDistSq
  have h1 : min (dist01 t) R ≤ dist01 t := min_le_left _ _
  have h2 : dist01 t ≤ |t - y| := dist01_le_abs_sub hy
  calc min (dist01 t) R ^ 2 ≤ dist01 t ^ 2 :=
        pow_le_pow_left₀ (le_min (dist01_nonneg t) hR) h1 2
    _ ≤ |t - y| ^ 2 := pow_le_pow_left₀ (dist01_nonneg t) h2 2
    _ = (t - y) ^ 2 := sq_abs _

/-! ### Cube helpers -/

private theorem expect_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : 𝔼 x, f x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.expect_nonneg fun x _ => (hf x).1,
    (Finset.expect_le_expect fun x _ => (hf x).2).trans_eq (Fintype.expect_const 1)⟩

private theorem expect_sub_expect_sq_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : 𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 1 := by
  have hm := expect_mem_Icc hf
  refine (Finset.expect_le_expect fun x _ => ?_).trans_eq (Fintype.expect_const 1)
  have h : |f x - 𝔼 y, f y| ≤ 1 := abs_le.2 ⟨by linarith [(hf x).1, hm.2],
    by linarith [(hf x).2, hm.1]⟩
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem noiseOp_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : ι → Bool) :
    noiseOp σ f x ∈ Icc (0 : ℝ) 1 := by
  have hσ : -1 ≤ σ := by linarith
  refine ⟨noiseOp_nonneg hσ hσ1 (fun y => (hf y).1) x, ?_⟩
  have h1 : 0 ≤ noiseOp σ (fun y => 1 - f y) x :=
    noiseOp_nonneg hσ hσ1 (fun y => sub_nonneg.2 (hf y).2) x
  rw [noiseOp_sub, noiseOp_const] at h1
  linarith

private theorem noiseStability_sub_noiseOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    noiseStability ρ f - noiseStability ρ (noiseOp (1 - δ) f) ≤ 2 * δ / (1 - ρ) := by
  rw [noiseStability_eq_sum, noiseStability_eq_sum, ← sum_sub_distrib]
  have hvar : ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 ≤ 1 := by
    rw [← expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    exact expect_sub_expect_sq_le_one hf
  calc ∑ S, (ρ ^ #S * fourierCoeff f S ^ 2 - ρ ^ #S * fourierCoeff (noiseOp (1 - δ) f) S ^ 2)
      = ∑ S with S ≠ ∅, ρ ^ #S * (1 - (1 - δ) ^ (2 * #S)) * fourierCoeff f S ^ 2 := by
        rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset ι)) (fun S => S ≠ ∅)]
        have h0 : ∑ S with ¬ S ≠ ∅, (ρ ^ #S * fourierCoeff f S ^ 2 -
            ρ ^ #S * fourierCoeff (noiseOp (1 - δ) f) S ^ 2) = 0 := by
          refine sum_eq_zero fun S hS => ?_
          simp only [mem_filter, not_not] at hS
          rw [hS.2, fourierCoeff_empty, fourierCoeff_empty, expect_noiseOp, sub_self]
        rw [h0, add_zero]
        refine sum_congr rfl fun S _ => ?_
        rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm #S 2]
        ring
    _ ≤ ∑ S with S ≠ ∅, (2 * δ / (1 - ρ)) * fourierCoeff f S ^ 2 := by
        refine sum_le_sum fun S _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 : 1 - (1 - δ) ^ (2 * #S) ≤ ((2 * #S : ℕ) : ℝ) * δ :=
          one_sub_pow_le_mul hδ1 (2 * #S)
        have h2 : (#S : ℝ) * ρ ^ #S ≤ 1 / (1 - ρ) :=
          natCast_mul_pow_le_inv_one_sub hρ0 hρ1 #S
        calc ρ ^ #S * (1 - (1 - δ) ^ (2 * #S))
            ≤ ρ ^ #S * (((2 * #S : ℕ) : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hρ0 _)
          _ = 2 * δ * ((#S : ℝ) * ρ ^ #S) := by push_cast; ring
          _ ≤ 2 * δ * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * δ / (1 - ρ) := by ring
    _ = (2 * δ / (1 - ρ)) * ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 := (mul_sum _ _ _).symm
    _ ≤ (2 * δ / (1 - ρ)) * 1 := mul_le_mul_of_nonneg_left hvar (div_nonneg (by positivity)
          (sub_nonneg.2 hρ1.le))
    _ = 2 * δ / (1 - ρ) := mul_one _

/-! ### Gaussian multilinear bridge -/

private noncomputable abbrev γ (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

private theorem memLp_two_multilinearEval {ι : Type*} [Fintype ι]
    (c : Finset ι → ℝ) : MemLp (multilinearEval c) 2 (γ ι) := by
  have h4 := memLp_multilinearEval (fun _ : ι => gaussianReal 0 1) (p := 4) (by norm_num)
    (fun _ => by exact_mod_cast (hasInvarianceMoments_gaussianReal).memLp_four) c
  exact h4.mono_exponent (by norm_num)

private theorem integral_multilinearEval {ι : Type*} [Fintype ι]
    (c : Finset ι → ℝ) : ∫ z, multilinearEval c z ∂γ ι = c ∅ := by
  classical
  have hid : Integrable id (gaussianReal 0 1) :=
    (hasInvarianceMoments_gaussianReal.memLp_four.mono_exponent (p := 1) (by norm_num)).integrable
      le_rfl
  have hi (S : Finset ι) : Integrable (fun z : ι → ℝ => c S * ∏ i ∈ S, z i) (γ ι) :=
    (Integrable.finset_prod_pi S fun _ _ => hid).const_mul (c S)
  rw [funext (multilinearEval_def c), integral_finsetSum _ fun S _ => hi S]
  have hterm (S : Finset ι) :
      ∫ z : ι → ℝ, c S * ∏ i ∈ S, z i ∂γ ι = if S = ∅ then c ∅ else 0 := by
    rw [integral_const_mul, integral_finset_prod_pi_eq_prod fun _ t => t]
    simp only [integral_id_gaussianReal]
    by_cases hS : S = ∅
    · simp [hS]
    · obtain ⟨i, hiS⟩ := ne_empty_iff_nonempty.1 hS
      rw [prod_eq_zero hiS rfl, mul_zero, ite_eq_right]
      exact fun h => absurd h hS
  simp_rw [hterm]
  simp

private theorem integral_multilinearEval_mul {ι : Type*} [Fintype ι]
    (c d : Finset ι → ℝ) :
    ∫ z, multilinearEval c z * multilinearEval d z ∂γ ι = ∑ S, c S * d S := by
  have hc := memLp_two_multilinearEval c
  have hd := memLp_two_multilinearEval d
  have hadd (z : ι → ℝ) :
      multilinearEval (c + d) z = multilinearEval c z + multilinearEval d z := by
    simp only [multilinearEval_def, Pi.add_apply, add_mul, sum_add_distrib]
  have hsub (z : ι → ℝ) :
      multilinearEval (c - d) z = multilinearEval c z - multilinearEval d z := by
    simp only [multilinearEval_def, Pi.sub_apply, sub_mul, sum_sub_distrib]
  have hmul (z : ι → ℝ) : multilinearEval c z * multilinearEval d z =
      (multilinearEval (c + d) z ^ 2 - multilinearEval (c - d) z ^ 2) / 4 := by
    rw [hadd, hsub]; ring
  have hsq (e : Finset ι → ℝ) :
      Integrable (fun z => multilinearEval e z ^ 2) (γ ι) :=
    (memLp_two_multilinearEval e).integrable_sq
  rw [funext hmul, integral_div, integral_sub (hsq _) (hsq _),
    integral_multilinearEval_sq_of_hasInvarianceMoments _
      (fun _ => hasInvarianceMoments_gaussianReal),
    integral_multilinearEval_sq_of_hasInvarianceMoments _
      (fun _ => hasInvarianceMoments_gaussianReal)]
  sum_ring [Pi.add_apply, Pi.sub_apply]

private theorem gaussianNoiseStability_multilinearEval {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (c : Finset ι → ℝ) :
    gaussianNoiseStability ρ (multilinearEval c) = ∑ S, ρ ^ #S * c S ^ 2 := by
  rw [gaussianNoiseStability_eq_integral_mul_gaussianNoiseOp hρ (memLp_two_multilinearEval c)]
  have hop : gaussianNoiseOp ρ (multilinearEval c) =
      multilinearEval (fun S => ρ ^ #S * c S) := by
    funext z
    rw [show multilinearEval c = fun x => ∑ k ∈ univ, c k * ∏ i ∈ k, x i from
      funext (multilinearEval_def c), gaussianNoiseOp_sum_mul_prod, multilinearEval_def]
    sum_ring
  rw [hop, integral_multilinearEval_mul]
  sum_ring

private theorem abs_gaussianNoiseStability_sub_le {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {F H : (ι → ℝ) → ℝ} (hF : MemLp F 2 (γ ι))
    (hH : MemLp H 2 (γ ι)) (hF2 : ∫ z, F z ^ 2 ∂γ ι ≤ 1) (hH2 : ∫ z, H z ^ 2 ∂γ ι ≤ 1) :
    |gaussianNoiseStability ρ F - gaussianNoiseStability ρ H| ≤
      2 * √(∫ z, (F z - H z) ^ 2 ∂γ ι) := by
  set μ := correlatedGaussianPi ι ρ
  have mpf := measurePreserving_fst_correlatedGaussianPi ι ρ
  have mps := measurePreserving_snd_correlatedGaussianPi ι hρ
  have hF1 : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => F p.1) 2 μ := hF.comp_measurePreserving mpf
  have hF2m : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => F p.2) 2 μ := hF.comp_measurePreserving mps
  have hH1 : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => H p.1) 2 μ := hH.comp_measurePreserving mpf
  have hH2m : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => H p.2) 2 μ := hH.comp_measurePreserving mps
  have hD1 : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => F p.1 - H p.1) 2 μ := hF1.sub hH1
  have hD2 : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => F p.2 - H p.2) 2 μ := hF2m.sub hH2m
  have hmp_sq : ∀ {pr : (ι → ℝ) × (ι → ℝ) → ι → ℝ} {K : (ι → ℝ) → ℝ},
      MeasurePreserving pr μ (γ ι) → MemLp K 2 (γ ι) →
      ∫ p, K (pr p) ^ 2 ∂μ = ∫ z, K z ^ 2 ∂γ ι := fun hmp hK => by
    have hae := hK.integrable_sq.aestronglyMeasurable
    exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hae)).symm.trans
      (by rw [hmp.map_eq])
  have hD0 : 0 ≤ ∫ z, (F z - H z) ^ 2 ∂γ ι := integral_nonneg fun _ => sq_nonneg _
  have hcs1 : |∫ p, (F p.1 - H p.1) * F p.2 ∂μ| ≤ √(∫ z, (F z - H z) ^ 2 ∂γ ι) := by
    have hcs := sq_integral_mul_le (P := μ) (f := fun p => F p.1 - H p.1) (g := fun p => F p.2)
      hD1.integrable_sq hF2m.integrable_sq (hD1.integrable_mul hF2m)
    rw [hmp_sq mpf (K := fun z => F z - H z) (hF.sub hH), hmp_sq mps hF] at hcs
    refine abs_le.2 (abs_le_of_sq_le_sq' (hcs.trans ?_) (Real.sqrt_nonneg _))
    calc (∫ z, (F z - H z) ^ 2 ∂γ ι) * ∫ z, F z ^ 2 ∂γ ι
        ≤ (∫ z, (F z - H z) ^ 2 ∂γ ι) * 1 := mul_le_mul_of_nonneg_left hF2 hD0
      _ = √(∫ z, (F z - H z) ^ 2 ∂γ ι) ^ 2 := by rw [mul_one, Real.sq_sqrt hD0]
  have hcs2 : |∫ p, H p.1 * (F p.2 - H p.2) ∂μ| ≤ √(∫ z, (F z - H z) ^ 2 ∂γ ι) := by
    have hcs := sq_integral_mul_le (P := μ) (f := fun p => H p.1) (g := fun p => F p.2 - H p.2)
      hH1.integrable_sq hD2.integrable_sq (hH1.integrable_mul hD2)
    rw [hmp_sq mpf hH, hmp_sq mps (K := fun z => F z - H z) (hF.sub hH)] at hcs
    refine abs_le.2 (abs_le_of_sq_le_sq' (hcs.trans ?_) (Real.sqrt_nonneg _))
    calc (∫ z, H z ^ 2 ∂γ ι) * ∫ z, (F z - H z) ^ 2 ∂γ ι
        ≤ 1 * ∫ z, (F z - H z) ^ 2 ∂γ ι := mul_le_mul_of_nonneg_right hH2 hD0
      _ = √(∫ z, (F z - H z) ^ 2 ∂γ ι) ^ 2 := by rw [one_mul, Real.sq_sqrt hD0]
  have hsplit : gaussianNoiseStability ρ F - gaussianNoiseStability ρ H =
      ∫ p, (F p.1 - H p.1) * F p.2 ∂μ + ∫ p, H p.1 * (F p.2 - H p.2) ∂μ := by
    change ∫ p, F p.1 * F p.2 ∂μ - ∫ p, H p.1 * H p.2 ∂μ = _
    rw [← integral_sub (show Integrable (fun p => F p.1 * F p.2) μ from hF1.integrable_mul hF2m)
        (show Integrable (fun p => H p.1 * H p.2) μ from hH1.integrable_mul hH2m),
      ← integral_add (show Integrable (fun p => (F p.1 - H p.1) * F p.2) μ from
        hD1.integrable_mul hF2m)
        (show Integrable (fun p => H p.1 * (F p.2 - H p.2)) μ from hH1.integrable_mul hD2)]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Truncated squared distance to `[0, 1]` -/

private theorem memLp_two_clip01_multilinearEval {ι : Type*} [Fintype ι]
    (c : Finset ι → ℝ) : MemLp (fun z => clip01 (multilinearEval c z)) 2 (γ ι) := by
  have hm : Measurable fun z => clip01 (multilinearEval c z) :=
    ((continuous_const.max (continuous_const.min continuous_id)).comp
      (continuous_multilinearEval c)).measurable
  exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
    have hc := clip01_mem_Icc (multilinearEval c z)
    rw [Real.norm_eq_abs, abs_of_nonneg hc.1]
    exact hc.2)

private theorem integrable_dist01_sq {ι : Type*} [Fintype ι] (c : Finset ι → ℝ) :
    Integrable (fun z => dist01 (multilinearEval c z) ^ 2) (γ ι) := by
  have h2 : Integrable (fun z => multilinearEval c z ^ 2) (γ ι) :=
    (memLp_two_multilinearEval c).integrable_sq
  have hm : Measurable fun z => dist01 (multilinearEval c z) ^ 2 :=
    ((lipschitzWith_dist01.continuous.comp (continuous_multilinearEval c)).pow 2).measurable
  refine h2.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hd : dist01 (multilinearEval c z) ≤ |multilinearEval c z - 0| :=
    dist01_le_abs_sub (left_mem_Icc.2 zero_le_one)
  rw [sub_zero] at hd
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc dist01 (multilinearEval c z) ^ 2 ≤ |multilinearEval c z| ^ 2 :=
        pow_le_pow_left₀ (dist01_nonneg _) hd 2
    _ = multilinearEval c z ^ 2 := sq_abs _

/-- Fourth-moment Bonami tail bound on `dist01 (multilinearEval c z)` for a degree-`≤ k`
multilinear polynomial with constant term in `[0, 1]` and nonconstant variance at most `1`. -/
private theorem integrable_and_integral_dist01_pow_four_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : Finset ι → ℝ} {k : ℕ} (hdeg : ∀ S, k < #S → c S = 0)
    (hc0 : c ∅ ∈ Icc (0 : ℝ) 1) (hvar : ∑ S with S ≠ ∅, c S ^ 2 ≤ 1) :
    Integrable (fun z => dist01 (multilinearEval c z) ^ 4) (γ ι) ∧
      ∫ z, dist01 (multilinearEval c z) ^ 4 ∂γ ι ≤ (9 : ℝ) ^ k := by
  set c0 : Finset ι → ℝ := fun S => if S = ∅ then 0 else c S
  have hcenter (z : ι → ℝ) : multilinearEval c z - c ∅ = multilinearEval c0 z := by
    have hconst : multilinearEval (fun S : Finset ι => if S = ∅ then c ∅ else 0) z = c ∅ := by
      simp [multilinearEval_def]
    rw [← hconst]
    simp only [multilinearEval_def, ← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by by_cases hS : S = ∅ <;> simp [hS, c0]
  have hpt (z : ι → ℝ) : dist01 (multilinearEval c z) ^ 4 ≤ multilinearEval c0 z ^ 4 := by
    rw [← hcenter z]
    calc dist01 (multilinearEval c z) ^ 4 ≤ |multilinearEval c z - c ∅| ^ 4 :=
          pow_le_pow_left₀ (dist01_nonneg _) (dist01_le_abs_sub hc0) 4
      _ = (multilinearEval c z - c ∅) ^ 4 := Even.pow_abs (by decide : Even 4) _
  have hi4 : Integrable (fun z => multilinearEval c0 z ^ 4) (γ ι) :=
    integrable_multilinearEval_pow (fun _ : ι => gaussianReal 0 1)
      (fun _ => by exact_mod_cast (hasInvarianceMoments_gaussianReal).memLp_four) c0 le_rfl
  have hm4 : Measurable fun z => dist01 (multilinearEval c z) ^ 4 :=
    ((lipschitzWith_dist01.continuous.comp (continuous_multilinearEval c)).pow 4).measurable
  have hint : Integrable (fun z => dist01 (multilinearEval c z) ^ 4) (γ ι) :=
    hi4.mono' hm4.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt z)
  have hbon := integral_multilinearEval_pow_four_le (fun _ : ι => gaussianReal 0 1)
    (fun _ => hasInvarianceMoments_gaussianReal) (c := c0) (k := k) fun S hS => by
    by_cases hSe : S = ∅ <;> simp [c0, hSe, hdeg S hS]
  have hc0_sum : ∑ S, c0 S ^ 2 ≤ 1 := by
    calc ∑ S, c0 S ^ 2 = ∑ S with S ≠ ∅, c S ^ 2 := by
          rw [sum_filter]
          exact sum_congr rfl fun S _ => by by_cases hS : S = ∅ <;> simp [c0, hS]
      _ ≤ 1 := hvar
  refine ⟨hint, (integral_mono hint hi4 hpt).trans (hbon.trans ?_)⟩
  calc (9 : ℝ) ^ k * (∑ S, c0 S ^ 2) ^ 2 ≤ (9 : ℝ) ^ k * 1 ^ 2 := by gcongr
    _ = (9 : ℝ) ^ k := by ring

private theorem dist01_sq_le_two_mul_add (x y : ℝ) :
    dist01 x ^ 2 ≤ 2 * dist01 y ^ 2 + 2 * (x - y) ^ 2 := by
  have h := lipschitzWith_dist01.dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  have htri : dist01 x ≤ dist01 y + |x - y| := by linarith [(abs_le.1 h).2]
  have hsq := pow_le_pow_left₀ (dist01_nonneg x) htri 2
  nlinarith [sq_nonneg (dist01 y - |x - y|), sq_abs (x - y)]

private theorem noiseOp_high_deg_tail_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ∑ S : Finset ι,
        (fourierCoeff (noiseOp (1 - δ) f) S -
          if #S ≤ k then fourierCoeff (noiseOp (1 - δ) f) S else 0) ^ 2 ≤
      (1 - δ) ^ (2 * k) := by
  have hsub :
      ∑ S : Finset ι,
          (fourierCoeff (noiseOp (1 - δ) f) S -
            if #S ≤ k then fourierCoeff (noiseOp (1 - δ) f) S else 0) ^ 2 =
        ∑ S with k < #S, fourierCoeff (noiseOp (1 - δ) f) S ^ 2 := by
    rw [sum_filter]
    exact sum_congr rfl fun S _ => by
      by_cases hS : #S ≤ k <;> simp [hS, not_lt.2, lt_of_not_ge]
  have hf_var : ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 ≤ 1 :=
    expect_sub_expect_sq_eq_sum_fourierCoeff_sq f ▸ expect_sub_expect_sq_le_one hf
  rw [hsub]
  calc ∑ S with k < #S, fourierCoeff (noiseOp (1 - δ) f) S ^ 2
      ≤ ∑ S with S ≠ ∅, (1 - δ) ^ (2 * k) * fourierCoeff f S ^ 2 := by
        refine (sum_le_sum fun S hS => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => by positivity)
        · simp only [fourierCoeff_noiseOp, mul_pow, ← pow_mul]
          have hSk : k < #S := (mem_filter.1 hS).2
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)) (sq_nonneg _)
        · simp only [mem_filter, Finset.mem_univ, true_and] at hS ⊢
          rintro rfl
          simp at hS
    _ = (1 - δ) ^ (2 * k) * ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 := (mul_sum _ _ _).symm
    _ ≤ (1 - δ) ^ (2 * k) := by nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - δ) (2 * k)]

private theorem integral_dist01_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ R τ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - δ) i f ≤ τ) (k : ℕ) :
    ∫ z, dist01 (multilinearEval (fourierCoeff (noiseOp (1 - δ) f)) z) ^ 2 ∂γ ι ≤
      4 * (1 - δ) ^ (2 * k) + 2 * (9 : ℝ) ^ k / R ^ 2 +
        36 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  set g : (ι → Bool) → ℝ := noiseOp (1 - δ) f
  set c := fourierCoeff g
  set cLo : Finset ι → ℝ := fun S => if #S ≤ k then c S else 0
  set gLo : (ι → Bool) → ℝ := fun x => ∑ S, cLo S * chi ℝ S x
  have hgLo : fourierCoeff gLo = cLo := funext (fourierCoeff_sum_mul_chi cLo)
  have hg_mem : ∀ x, g x ∈ Icc (0 : ℝ) 1 := noiseOp_mem_Icc (by linarith) (by linarith) hf
  have hc_var : ∑ S with S ≠ ∅, c S ^ 2 ≤ 1 :=
    expect_sub_expect_sq_eq_sum_fourierCoeff_sq g ▸ expect_sub_expect_sq_le_one hg_mem
  have htail : ∑ S, (c S - cLo S) ^ 2 ≤ (1 - δ) ^ (2 * k) :=
    noiseOp_high_deg_tail_le hδ0 hδ1 hf k
  have hsub_eval (z : ι → ℝ) :
      multilinearEval c z - multilinearEval cLo z = multilinearEval (c - cLo) z := by
    simp only [multilinearEval_def, Pi.sub_apply, sub_mul, sum_sub_distrib]
  have hGdiff : ∫ z, (multilinearEval c z - multilinearEval cLo z) ^ 2 ∂γ ι ≤
      (1 - δ) ^ (2 * k) := by
    simp_rw [hsub_eval]
    rw [integral_multilinearEval_sq_of_hasInvarianceMoments _
      (fun _ => hasInvarianceMoments_gaussianReal)]
    exact htail
  have hdeg : totalDegree gLo ≤ k :=
    totalDegree_le_iff_fourierCoeff_eq_zero.2 fun S hS => by simp [hgLo, cLo, not_le.2 hS]
  have hvarLo_sum : ∑ S with S ≠ ∅, cLo S ^ 2 ≤ 1 :=
    (sum_le_sum fun S _ => by by_cases hS : #S ≤ k <;> simp [cLo, hS, sq_nonneg]).trans hc_var
  have hinfLo : ∀ i, influence i gLo ≤ τ := fun i => by
    rw [influence_eq_sum_fourierCoeff_sq, hgLo]
    calc ∑ S with i ∈ S, cLo S ^ 2
        ≤ ∑ S with i ∈ S, c S ^ 2 :=
            sum_le_sum fun S _ => by by_cases hS : #S ≤ k <;> simp [cLo, hS, sq_nonneg]
      _ = influence i g := (influence_eq_sum_fourierCoeff_sq i g).symm
      _ ≤ stableInfluence (1 - δ) i f :=
            influence_noiseOp_le_stableInfluence (by linarith) (by linarith) i f
      _ ≤ τ := hinf i
  have hinv := abs_expect_comp_sub_integral_comp_multilinearEval_le_of_lipschitzWith
    (fun _ : ι => gaussianReal 0 1) (fun _ => hasInvarianceMoments_gaussianReal)
    hdeg (by rwa [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, hgLo]) hτ0 hinfLo
    (lipschitzWith_cappedDistSq hRpos.le) (ψ := cappedDistSq R)
  rw [hgLo] at hinv
  have hcube : 𝔼 x, cappedDistSq R (gLo x) ≤ (1 - δ) ^ (2 * k) := by
    calc 𝔼 x, cappedDistSq R (gLo x)
        ≤ 𝔼 x, (gLo x - g x) ^ 2 :=
            Finset.expect_le_expect fun x _ => cappedDistSq_le_sq_sub hRpos.le (hg_mem x)
      _ = ∑ S, (c S - cLo S) ^ 2 := by
            rw [expect_sq_eq_sum_fourierCoeff_sq]
            exact sum_congr rfl fun S _ => by rw [fourierCoeff_sub, hgLo]; ring
      _ ≤ (1 - δ) ^ (2 * k) := htail
  have hcap_le : ∫ z, cappedDistSq R (multilinearEval cLo z) ∂γ ι ≤
      (1 - δ) ^ (2 * k) + 18 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ) := by
    have hinv' : |𝔼 x, cappedDistSq R (gLo x) -
        ∫ z, cappedDistSq R (multilinearEval cLo z) ∂γ ι| ≤
        18 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ) :=
      hinv.trans_eq (by
        change 9 * (2 * R) * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ) = _
        ring)
    linarith [(abs_le.1 hinv').1]
  have ⟨hi4, hbonami⟩ := integrable_and_integral_dist01_pow_four_le (c := cLo) (k := k)
    (fun S hS => by simp [cLo, not_le.2 hS])
    (by simpa [cLo, c, fourierCoeff_empty] using expect_mem_Icc hg_mem) hvarLo_sum
  have hicap : Integrable (fun z => cappedDistSq R (multilinearEval cLo z)) (γ ι) :=
    Integrable.of_bound
      ((lipschitzWith_cappedDistSq hRpos.le).continuous.comp
        (continuous_multilinearEval cLo)).aestronglyMeasurable (R ^ 2)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_min (dist01_nonneg _) hRpos.le) (min_le_right _ _) 2)
  have hLo_sq : ∫ z, dist01 (multilinearEval cLo z) ^ 2 ∂γ ι ≤
      (1 - δ) ^ (2 * k) + (9 : ℝ) ^ k / R ^ 2 +
        18 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ) := by
    have hsplit_int := integral_mono (integrable_dist01_sq cLo) (hicap.add (hi4.div_const (R ^ 2)))
      fun z => dist01_sq_le_cappedDistSq_add hRpos _
    dsimp only [Pi.add_apply] at hsplit_int
    rw [integral_add hicap (hi4.div_const (R ^ 2)), integral_div] at hsplit_int
    calc ∫ z, dist01 (multilinearEval cLo z) ^ 2 ∂γ ι
        ≤ ∫ z, cappedDistSq R (multilinearEval cLo z) ∂γ ι +
            (∫ z, dist01 (multilinearEval cLo z) ^ 4 ∂γ ι) / R ^ 2 := hsplit_int
      _ ≤ ((1 - δ) ^ (2 * k) + 18 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ)) +
            (9 : ℝ) ^ k / R ^ 2 := by gcongr
      _ = _ := by ring
  have hi_diff : Integrable (fun z => (multilinearEval c z - multilinearEval cLo z) ^ 2) (γ ι) := by
    simpa only [hsub_eval] using (memLp_two_multilinearEval (c - cLo)).integrable_sq
  have hint_main := integral_mono (integrable_dist01_sq c)
    (((integrable_dist01_sq cLo).const_mul 2).add (hi_diff.const_mul 2))
    fun z => dist01_sq_le_two_mul_add _ _
  dsimp only [Pi.add_apply] at hint_main
  rw [integral_add ((integrable_dist01_sq cLo).const_mul 2) (hi_diff.const_mul 2),
    integral_const_mul, integral_const_mul] at hint_main
  calc ∫ z, dist01 (multilinearEval c z) ^ 2 ∂γ ι
      ≤ 2 * ∫ z, dist01 (multilinearEval cLo z) ^ 2 ∂γ ι +
          2 * ∫ z, (multilinearEval c z - multilinearEval cLo z) ^ 2 ∂γ ι := hint_main
    _ ≤ 2 * ((1 - δ) ^ (2 * k) + (9 : ℝ) ^ k / R ^ 2 +
            18 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ)) + 2 * (1 - δ) ^ (2 * k) := by gcongr
    _ = 4 * (1 - δ) ^ (2 * k) + 2 * (9 : ℝ) ^ k / R ^ 2 +
          36 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ) := by ring

/-! ### Majority Is Stablest -/

private theorem mis_error_budget_le {ρ ε : ℝ} (hρ1 : ρ < 1) (hε : 0 < ε) :
    let δ := majorityIsStablestDelta ρ ε
    let k := misDeg ρ ε
    let R := misRadius ρ ε
    let τ := majorityIsStablestTau ρ ε
    4 * (1 - δ) ^ (2 * k) + 2 * (9 : ℝ) ^ k / R ^ 2 +
      36 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ) ≤ misEta ε := by
  intro δ k R τ
  set η := misEta ε
  have hδpos : 0 < δ := majorityIsStablestDelta_pos hρ1 hε
  have hδ1 : δ ≤ 1 := (majorityIsStablestDelta_le_half ρ ε).trans (by norm_num)
  have hηpos : 0 < η := misEta_pos hε
  have hRge1 : 1 ≤ R := misRadius_ge_one ρ ε
  have hterm1 : 4 * (1 - δ) ^ (2 * k) ≤ η / 3 := by
    have hk_ge : 12 / (δ * η) ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hkd : 12 / η ≤ (k : ℝ) * δ := (div_le_iff₀ hηpos).2 <| by
      have := mul_le_mul_of_nonneg_right hk_ge (show 0 ≤ δ * η by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    calc 4 * (1 - δ) ^ (2 * k)
        ≤ 4 * (1 - δ) ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)) (by norm_num)
      _ ≤ 4 * ((k : ℝ) * δ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (one_sub_pow_le_inv_mul hδpos hδ1 (Nat.succ_pos _)) (by norm_num)
      _ ≤ 4 * (12 / η)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (div_pos (by norm_num) hηpos) hkd) (by norm_num)
      _ = η / 3 := by
            field_simp
            ring
  have hterm2 : 2 * (9 : ℝ) ^ k / R ^ 2 ≤ η / 3 := by
    have haR : 6 * (9 : ℝ) ^ k / η ≤ R := le_max_right _ _
    have haR2 : 6 * (9 : ℝ) ^ k / η ≤ R ^ 2 := haR.trans (by nlinarith [hRge1])
    rw [div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hRge1))]
    have := mul_le_mul_of_nonneg_left haR2 hηpos.le
    rw [mul_div_cancel₀ _ hηpos.ne'] at this
    linarith
  have hterm3 : 36 * R * (2 : ℝ) ^ k * τ ^ (1 / 4 : ℝ) ≤ η / 3 := by
    have hrpow : τ ^ (1 / 4 : ℝ) = η / (108 * R * (2 : ℝ) ^ k) := by
      change ((η / (108 * R * (2 : ℝ) ^ k)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrpow]
    exact (show 36 * R * (2 : ℝ) ^ k * (η / (108 * R * (2 : ℝ) ^ k)) = η / 3 by
      field_simp
      ring).le
  linarith

private theorem majorityIsStablest_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - majorityIsStablestDelta ρ ε) i f ≤
      majorityIsStablestTau ρ ε) :
    noiseStability ρ f ≤ gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + ε := by
  set δ := majorityIsStablestDelta ρ ε
  set k := misDeg ρ ε
  set R := misRadius ρ ε
  set τ := majorityIsStablestTau ρ ε
  have hδpos : 0 < δ := majorityIsStablestDelta_pos hρ1 hε
  have hδ1 : δ ≤ 1 := (majorityIsStablestDelta_le_half ρ ε).trans (by norm_num)
  have hRge1 : 1 ≤ R := misRadius_ge_one ρ ε
  have hτpos : 0 < τ := majorityIsStablestTau_pos ρ hε
  have hρabs : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1.le⟩
  set g : (ι → Bool) → ℝ := noiseOp (1 - δ) f
  set G : (ι → ℝ) → ℝ := multilinearEval (fourierCoeff g)
  set H : (ι → ℝ) → ℝ := fun z => clip01 (G z)
  have hstep1 : noiseStability ρ f - noiseStability ρ g ≤ ε / 2 := by
    have hδb : δ ≤ ε * (1 - ρ) / 4 := min_le_right _ _
    exact (noiseStability_sub_noiseOp_le hρ0 hρ1 hδpos.le hδ1 hf).trans
      ((div_le_iff₀ (sub_pos.2 hρ1)).2 (by linarith))
  have hEG : ∫ z, G z ∂γ ι = 𝔼 x, f x := by
    rw [integral_multilinearEval, fourierCoeff_noiseOp, Finset.card_empty, pow_zero, one_mul,
      fourierCoeff_empty]
  have hGstab : gaussianNoiseStability ρ G = noiseStability ρ g := by
    rw [gaussianNoiseStability_multilinearEval hρabs, noiseStability_eq_sum]
  have hH_meas : Measurable H :=
    ((continuous_const.max (continuous_const.min continuous_id)).comp
      (continuous_multilinearEval _)).measurable
  have hBorell : gaussianNoiseStability ρ H ≤
      gaussianQuadrant ρ (∫ z, H z ∂γ ι) (∫ z, H z ∂γ ι) :=
    gaussianNoiseStability_le_gaussianQuadrant hρ0 hρ1.le hH_meas fun z => clip01_mem_Icc (G z)
  have hsq_le_one : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → u ^ 2 ≤ 1 := fun hu => by nlinarith [hu.1, hu.2]
  have hG2 : ∫ z, G z ^ 2 ∂γ ι ≤ 1 := by
    rw [integral_multilinearEval_sq_of_hasInvarianceMoments _
      (fun _ => hasInvarianceMoments_gaussianReal), ← expect_sq_eq_sum_fourierCoeff_sq]
    exact (Finset.expect_le_expect fun x _ =>
      hsq_le_one (noiseOp_mem_Icc (by linarith) (by linarith) hf x)).trans_eq
        (Fintype.expect_const 1)
  have hH2 : ∫ z, H z ^ 2 ∂γ ι ≤ 1 :=
    (integral_mono (memLp_two_clip01_multilinearEval _).integrable_sq (integrable_const 1)
      fun z => hsq_le_one (clip01_mem_Icc (G z))).trans_eq (by simp)
  have hGH_eq : ∫ z, (G z - H z) ^ 2 ∂γ ι = ∫ z, dist01 (G z) ^ 2 ∂γ ι :=
    integral_congr_ae (ae_of_all _ fun z => by simp only [H, dist01, sq_abs])
  have hstab_diff := abs_gaussianNoiseStability_sub_le hρabs (F := G) (H := H)
    (memLp_two_multilinearEval _) (memLp_two_clip01_multilinearEval _) hG2 hH2
  have hmean_diff :
      |gaussianQuadrant ρ (∫ z, H z ∂γ ι) (∫ z, H z ∂γ ι) -
          gaussianQuadrant ρ (∫ z, G z ∂γ ι) (∫ z, G z ∂γ ι)| ≤
        2 * √(∫ z, (G z - H z) ^ 2 ∂γ ι) := by
    have hL := (lipschitzWith_gaussianQuadrant_diag hρabs).dist_le_mul
      (∫ z, H z ∂γ ι) (∫ z, G z ∂γ ι)
    have hM := (LipschitzWith.id).abs_integral_comp_sub_le_sqrt
      (memLp_two_clip01_multilinearEval (fourierCoeff g))
      (memLp_two_multilinearEval (fourierCoeff g))
    simp only [Real.dist_eq, NNReal.coe_ofNat, NNReal.coe_one, one_mul, id] at hL hM
    exact hL.trans (mul_le_mul_of_nonneg_left (hM.trans_eq <| congrArg Real.sqrt <|
      integral_congr_ae <| ae_of_all _ fun z => by
        dsimp only [G, H]
        ring) zero_le_two)
  have hdist_le : ∫ z, dist01 (G z) ^ 2 ∂γ ι ≤ misEta ε :=
    (integral_dist01_sq_le hδpos.le hδ1 hRge1 hτpos.le hf hinf k).trans
      (mis_error_budget_le hρ1 hε)
  have hsqrt : √(∫ z, (G z - H z) ^ 2 ∂γ ι) ≤ ε / 8 := by
    rw [hGH_eq]
    exact (Real.sqrt_le_sqrt hdist_le).trans_eq (Real.sqrt_sq (by linarith))
  calc noiseStability ρ f
      ≤ gaussianNoiseStability ρ G + ε / 2 := by
        rw [hGstab]
        linarith
    _ ≤ gaussianNoiseStability ρ H + 2 * √(∫ z, (G z - H z) ^ 2 ∂γ ι) + ε / 2 := by
        linarith [(abs_le.1 hstab_diff).2]
    _ ≤ gaussianQuadrant ρ (∫ z, G z ∂γ ι) (∫ z, G z ∂γ ι) +
          4 * √(∫ z, (G z - H z) ^ 2 ∂γ ι) + ε / 2 := by
        linarith [(abs_le.1 hmean_diff).2, hBorell]
    _ ≤ gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + ε := by
        rw [hEG]
        linarith

/-- **Majority Is Stablest** with the explicit parameters `majorityIsStablestDelta` and
`majorityIsStablestTau` [MosselODonnellOleszkiewicz2010],
[O'Donnell, §11.7 (Majority Is Stablest)][ODonnell2014]:
for `0 ≤ ρ < 1` and `ε > 0`, every `[0, 1]`-valued function on the Boolean cube whose
`(1 - δ)`-stable influences are all at most `τ` has `Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + ε`. -/
theorem majorityIsStablest_of_delta_tau {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - majorityIsStablestDelta ρ ε) i f ≤
      majorityIsStablestTau ρ ε) :
    noiseStability ρ f ≤ gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + ε :=
  majorityIsStablest_core hρ0 hρ1 hε hf hinf

/-- **Majority Is Stablest** [MosselODonnellOleszkiewicz2010],
[O'Donnell, §11.7 (Majority Is Stablest)][ODonnell2014]: for `0 ≤ ρ ≤ 1` and `ε > 0`, there exist
`δ > 0` and `τ > 0` (independent of the dimension `n`) such that every `[0, 1]`-valued function `f`
whose `(1 - δ)`-stable influences are all at most `τ` satisfies `Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + ε`. At
`ρ = 1`, `Stab_1[f] = 𝔼[f²] ≤ 𝔼[f] = Λ_1(𝔼 f, 𝔼 f)` with no influence hypothesis and zero additive
error. -/
theorem majorityIsStablest {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ τ > 0,
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ),
        (∀ x, f x ∈ Icc (0 : ℝ) 1) → (∀ i, stableInfluence (1 - δ) i f ≤ τ) →
          noiseStability ρ f ≤ gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + ε := by
  rcases hρ1.eq_or_lt with rfl | hρ1'
  · refine ⟨1 / 2, by norm_num, by norm_num, 1, zero_lt_one, @fun ι _ _ f hf _ => ?_⟩
    have hm := expect_mem_Icc hf
    have hsq : 𝔼 x, f x ^ 2 ≤ 𝔼 x, f x :=
      Finset.expect_le_expect fun x _ => by nlinarith [(hf x).1, (hf x).2]
    rw [noiseStability_one, gaussianQuadrant_one hm.1 hm.2 hm.1, min_self]
    linarith
  · exact ⟨majorityIsStablestDelta ρ ε, majorityIsStablestDelta_pos hρ1' hε,
      (majorityIsStablestDelta_le_half ρ ε).trans_lt (by norm_num),
      majorityIsStablestTau ρ ε, majorityIsStablestTau_pos ρ hε,
      @fun ι _ _ f hf hinf => majorityIsStablest_of_delta_tau hρ0 hρ1' hε hf hinf⟩

/-- **Balanced `[0, 1]` Majority Is Stablest**: for `0 ≤ ρ ≤ 1` and `ε > 0`, `[0, 1]`-valued
functions of mean `1/2` and small stable influences have
`Stab_ρ[f] ≤ 1/2 - arccos ρ / (2π) + ε`. -/
theorem majorityIsStablest_expect_eq_half {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ τ > 0,
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ),
        (∀ x, f x ∈ Icc (0 : ℝ) 1) → 𝔼 x, f x = 1 / 2 →
          (∀ i, stableInfluence (1 - δ) i f ≤ τ) →
            noiseStability ρ f ≤ 1 / 2 - arccos ρ / (2 * π) + ε := by
  obtain ⟨δ, hδ, hδ1, τ, hτ, h⟩ := majorityIsStablest.{u} hρ0 hρ1 hε
  refine ⟨δ, hδ, hδ1, τ, hτ, @fun ι _ _ f hf hmean hinf => ?_⟩
  have h1 := h f hf hinf
  rwa [hmean, gaussianQuadrant_half_half (abs_le.2 ⟨by linarith, hρ1⟩)] at h1

/-- **Balanced `[-1, 1]` Majority Is Stablest** [MosselODonnellOleszkiewicz2010],
[O'Donnell, §11.7 (Majority Is Stablest)][ODonnell2014]: for `0 ≤ ρ ≤ 1` and `ε > 0`, `[-1, 1]`-
valued functions of mean `0` and small stable influences satisfy
`Stab_ρ[f] ≤ 1 - (2 / π) arccos ρ + ε`. -/
theorem majorityIsStablest_of_expect_eq_zero {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ τ > 0,
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ),
        (∀ x, f x ∈ Icc (-1 : ℝ) 1) → 𝔼 x, f x = 0 →
          (∀ i, stableInfluence (1 - δ) i f ≤ τ) →
            noiseStability ρ f ≤ 1 - 2 / π * arccos ρ + ε := by
  obtain ⟨δ, hδ, hδ1, τ, hτ, h⟩ := majorityIsStablest_expect_eq_half.{u} hρ0 hρ1
    (by positivity : 0 < ε / 4)
  refine ⟨δ, hδ, hδ1, 4 * τ, by positivity, @fun ι _ _ f hf hmean hinf => ?_⟩
  set g : (ι → Bool) → ℝ := fun x => (1 + f x) / 2
  have hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨by dsimp only [g]; linarith [(hf x).1], by dsimp only [g]; linarith [(hf x).2]⟩
  have hgmean : 𝔼 x, g x = 1 / 2 := by
    simp only [g, ← expect_div, expect_add_distrib, Fintype.expect_const, hmean]
    norm_num
  have hgf_eq : g = fun x => 1 / 2 + 1 / 2 * f x := funext fun x => by simp only [g]; ring
  have hcoeff {S : Finset ι} (hS : S ≠ ∅) : fourierCoeff g S = 1 / 2 * fourierCoeff f S := by
    rw [hgf_eq, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const]
    simp [hS]
  have hinfg (i : ι) : stableInfluence (1 - δ) i g ≤ τ := by
    simp_rw [stableInfluence_eq_sum] at hinf ⊢
    have heq : ∑ S with i ∈ S, (1 - δ) ^ (#S - 1) * fourierCoeff g S ^ 2 =
        1 / 4 * ∑ S with i ∈ S, (1 - δ) ^ (#S - 1) * fourierCoeff f S ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := by rintro rfl; simp at hS
      rw [hcoeff hne]
      ring
    rw [heq]
    linarith [hinf i]
  have hstabg := h g hg01 hgmean hinfg
  have hstab_eq : noiseStability ρ g = 1 / 4 + 1 / 4 * noiseStability ρ f := by
    rw [noiseStability_eq_sum, noiseStability_eq_sum,
      ← sum_filter_add_sum_filter_not (univ : Finset (Finset ι)) (fun S => S ≠ ∅),
      ← sum_filter_add_sum_filter_not (univ : Finset (Finset ι)) (fun S => S ≠ ∅)]
    have hg0 : ∑ S with ¬ S ≠ ∅, ρ ^ #S * fourierCoeff g S ^ 2 = 1 / 4 := by
      simp only [not_not]
      rw [sum_eq_single ∅ (fun S hS hne => absurd (mem_filter.1 hS).2 hne) (by simp),
        Finset.card_empty, pow_zero, one_mul, fourierCoeff_empty, hgmean]
      norm_num
    have hf0 : ∑ S with ¬ S ≠ ∅, ρ ^ #S * fourierCoeff f S ^ 2 = 0 := by
      simp only [not_not]
      rw [sum_eq_single ∅ (fun S hS hne => absurd (mem_filter.1 hS).2 hne) (by simp),
        Finset.card_empty, pow_zero, one_mul, fourierCoeff_empty, hmean]
      norm_num
    have hnz : ∑ S with S ≠ ∅, ρ ^ #S * fourierCoeff g S ^ 2 =
        1 / 4 * ∑ S with S ≠ ∅, ρ ^ #S * fourierCoeff f S ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [hcoeff (mem_filter.1 hS).2]
      ring
    rw [hg0, hf0, hnz, add_zero, add_comm]
  have heq_rhs : 4 * (1 / 2 - arccos ρ / (2 * π) + ε / 4) - 1 = 1 - 2 / π * arccos ρ + ε := by
    field_simp
    ring
  linarith

/-- **Boolean Majority Is Stablest**: for `0 ≤ ρ ≤ 1` and `ε > 0`, balanced Boolean functions
`f : (ι → Bool) → Bool` (read as `±1` via `signVal`) with small `(1 - δ)`-stable influences satisfy
`Stab_ρ[signVal ∘ f] ≤ 1 - (2 / π) arccos ρ + ε`. -/
theorem majorityIsStablest_signVal {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ τ > 0,
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
        𝔼 x, signVal (f x) = 0 →
          (∀ i, stableInfluence (1 - δ) i (fun x => signVal (f x)) ≤ τ) →
            noiseStability ρ (fun x => signVal (f x)) ≤ 1 - 2 / π * arccos ρ + ε := by
  obtain ⟨δ, hδ, hδ1, τ, hτ, h⟩ := majorityIsStablest_of_expect_eq_zero.{u} hρ0 hρ1 hε
  refine ⟨δ, hδ, hδ1, τ, hτ, @fun ι _ _ f hmean hinf =>
    h (fun x => signVal (f x)) (fun x => ?_) hmean hinf⟩
  cases f x <;> norm_num [signVal]

end Cslib.BitString
