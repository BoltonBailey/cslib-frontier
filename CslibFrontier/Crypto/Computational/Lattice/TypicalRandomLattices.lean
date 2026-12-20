/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Lattice.RandomIntegerLattices
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid

import CslibFrontier.Foundations.Probability.Gaussian.Transference
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Sharp normalization of `𝒲_n`, typical random lattices, and `SIVP` to primal–dual pairs

Second layer (Paper 2 Part 2, L1) of the integration of Paper 2 of `anthropics/formal-math/lattices`
(*Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP*, commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b`, PDF `02-search-svp-to-sis-and-lwe.pdf`, SHA-256
`98374475fc7853a167716b524bef3ac093ca60a5c93b27e9af8b3974aaa78eb3`; per the repository README, its
results were discovered by an internal AI research model and its formalization was written by AI
models).

Building on `RandomIntegerLattices.lean` and
`CslibFrontier/Foundations/Probability/Gaussian/Transference.lean`, this file proves:

* **Sharp normalization constant `c_𝒲` (Lemma 13.2(b), p. 60)**: `|c_𝒲 - ln 2| ≤ S^(-n/2)`
  (hence `0.69 ≤ c_𝒲 ≤ 0.7`) for every `n ≥ 1` (strengthening the source's `n ≥ 1000` guard),
  proved via the tent-density integral `∫₀² (ω(τ) / τ) dτ = ln 2`, Riemann-sum approximation, and
  zeta-product tail bounds.
* **Typical integer lattices (Definition 13.6 and Lemma 13.7, p. 62)**: the root-determinant range
  `S / 2^(1/n) < det(L)^(1/n) < 2^(1/n) S` for every matrix in the support of `randomLatticePMF n`
  (using `covolume_intLattice` from `CslibFrontier/Crypto/Computational/SIS/MR07Core/Grid.lean`),
  the typicality predicate `IsTypical H` (`IsColumnHNF H`, `S^n / 2 < det H < 2 S^n`,
  `λ₁(L) ≥ S √n / 10`, `λ₁(L*) ≥ √n / (10 S)`), and the Banaszczyk transference upper bounds
  `λ_n(L) ≤ 11 √n det(L)^(1/n)` and `λ_n(L*) ≤ 11 √n / det(L)^(1/n)` for every `n ≥ 8`
  (strengthening the source's `n ≥ 1000` guard).
* **Deterministic reductions from `SIVP` on typical lattices (p. 56 and §17.2, p. 74)**: on every
  typical lattice of rank `n ≥ 8`, every vector of an `SIVP_γ` solution solves `HSVP_{11 √n γ}`,
  every vector of an `SIVP_γ` solution of the dual `L*` solves `HSVP±_{11 √n γ}` (`inDual = true`),
  and combining `SIVP_γ` on `L` with `SIVP_{γ'}` on `L*` produces a `(11 √n γ, 11 √n γ')`-bounded
  primal–dual pair (`PrimalDualPair.IsSolution`).

## Main definitions

* `Cslib.Crypto.IsTypical`: Definition 13.6, typical column-HNF integer lattices of rank `n`.

## Main results

* `Cslib.Crypto.abs_normConst_sub_log_two_le`: Lemma 13.2(b), `|c_𝒲 - ln 2| ≤ S^(-n/2)` and
  `0.69 ≤ c_𝒲 ≤ 0.7` for every `n ≥ 1`.
* `Cslib.Crypto.covolume_rpow_mem`: root-covolume bounds for every matrix in the support of
  `randomLatticePMF n` (`n ≥ 1`).
* `Cslib.Crypto.IsTypical.mem_support`: support membership for typical lattices.
* `Cslib.Crypto.IsTypical.successiveMinimum_le`,
  `Cslib.Crypto.IsTypical.successiveMinimum_dual_le`: Lemma 13.7 deterministic upper bounds for
  all `n ≥ 8`.
* `Cslib.Crypto.IsTypical.hsvp_of_sivp`, `Cslib.Crypto.IsTypical.hsvpOrDual_of_sivp_dual`,
  `Cslib.Crypto.IsTypical.primalDualPair_of_sivp`: `SIVP` to `HSVP`, `HSVP±`, and primal–dual
  pairs on typical lattices.

## Scope and limitations

* The Haar-measure comparison (`Proposition 13.5`), the eligibility (LLL Gram–Schmidt norm) clause
  and high-probability bound `𝒲_n(𝒯_n) ≥ 1 - 2^(-1.2 n)` of Lemma 13.7, as well as the query
  procedure (Algorithm 14.1) and Theorem 17.2 / Theorem B, are left for subsequent layers under
  `#16720`.
-/

public section

noncomputable section

open MeasureTheory Real Matrix Finset
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Cslib.Crypto

open Cslib.Crypto.SIS.MR07
open Cslib.Probability.PMF

/-! ### The tent density `ω(τ) / τ` and its Riemann sums -/

section TentRiemannSum

private def tentDens (τ : ℝ) : ℝ :=
  tent τ / τ

private theorem tentDens_one : tentDens 1 = 1 := by
  simp [tentDens, tent]

private theorem tentDens_nonneg {τ : ℝ} (h : 0 ≤ τ) : 0 ≤ tentDens τ :=
  div_nonneg (tent_nonneg τ) h

private theorem tentDens_low {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 2) : tentDens τ = 0 := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp [tentDens]
  · rw [tentDens, (tent_eq_zero_iff hpos).mpr (.inl h1), zero_div]

private theorem tentDens_high {τ : ℝ} (h : 2 ≤ τ) : tentDens τ = 0 := by
  rw [tentDens, (tent_eq_zero_iff (by linarith)).mpr (.inr h), zero_div]

private theorem tentDens_left {τ : ℝ} (hlo : 1 / 2 ≤ τ) (hhi : τ ≤ 1) :
    tentDens τ = (1 + (Real.log 2)⁻¹ * Real.log τ) / τ := by
  have hpos : 0 < τ := by linarith
  have hlog : Real.logb 2 τ ≤ 0 := Real.logb_nonpos one_lt_two hpos.le hhi
  have hge : -1 ≤ Real.logb 2 τ := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hpos, Real.rpow_neg_one, ← one_div]
    exact hlo
  rw [tentDens, tent, abs_of_nonpos hlog, max_eq_right (by linarith), Real.logb]
  ring

private theorem tentDens_right {τ : ℝ} (hlo : 1 ≤ τ) (hhi : τ ≤ 2) :
    tentDens τ = (1 + -(Real.log 2)⁻¹ * Real.log τ) / τ := by
  have hpos : 0 < τ := by linarith
  have hlog : 0 ≤ Real.logb 2 τ := Real.logb_nonneg one_lt_two hlo
  have hle : Real.logb 2 τ ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two hpos, Real.rpow_one]
    exact hhi
  rw [tentDens, tent, abs_of_nonneg hlog, max_eq_right (by linarith), Real.logb]
  ring

private theorem tentDens_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    tentDens a ≤ tentDens b := by
  rcases le_total a (1 / 2) with hlo | hhi
  · exact (tentDens_low ha hlo).trans_le (tentDens_nonneg (ha.trans hab))
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hval : Real.log 2 + Real.log a ≤ a := by
    linarith [Real.log_le_sub_one_of_pos ha0, Real.log_two_lt_d9]
  have hslope : b - a ≤ Real.log b - Real.log a := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha0)
    rw [inv_div, Real.log_div hb0.ne' ha0.ne'] at h1
    have h2 : b - a ≤ (b - a) / b := by
      rw [le_div_iff₀ hb0]
      nlinarith
    have h3 : (b - a) / b = 1 - a / b := by field_simp
    linarith
  have hcross : (Real.log 2 + Real.log a) * b ≤ (Real.log 2 + Real.log b) * a := by nlinarith
  rw [tentDens_left hhi (hab.trans hb), tentDens_left (hhi.trans hab) hb, div_le_div_iff₀ ha0 hb0]
  have hmul := mul_le_mul_of_nonneg_left hcross (inv_pos.mpr hlog2).le
  have hL : (Real.log 2)⁻¹ * ((Real.log 2 + Real.log a) * b) =
      (1 + (Real.log 2)⁻¹ * Real.log a) * b := by field_simp
  have hR : (Real.log 2)⁻¹ * ((Real.log 2 + Real.log b) * a) =
      (1 + (Real.log 2)⁻¹ * Real.log b) * a := by field_simp
  linarith

private theorem tentDens_anti {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    tentDens b ≤ tentDens a := by
  refine div_le_div₀ (tent_nonneg a) (max_le_max le_rfl ?_) (by linarith) hab
  rw [abs_of_nonneg (Real.logb_nonneg one_lt_two ha),
    abs_of_nonneg (Real.logb_nonneg one_lt_two (ha.trans hab))]
  linarith [Real.logb_le_logb_of_le one_lt_two (by linarith) hab]

private def tentRise (τ : ℝ) : ℝ := tentDens (min τ 1)
private def tentFall (τ : ℝ) : ℝ := 1 - tentDens (max τ 1)

private theorem tentDens_eq_sub : tentDens = fun τ => tentRise τ - tentFall τ :=
  funext fun τ => by
    rcases le_total τ 1 with h | h <;> simp [tentRise, tentFall, h, tentDens_one]

private theorem tentRise_mono : MonotoneOn tentRise (Set.Ici 0) := fun _ ha _ _ hab =>
  tentDens_mono (le_min ha zero_le_one) (min_le_min_right _ hab) (min_le_right _ _)

private theorem tentFall_mono : MonotoneOn tentFall (Set.Ici 0) := fun _ _ _ _ hab =>
  sub_le_sub_left (tentDens_anti (le_max_right _ _) (max_le_max_right _ hab)) _

private theorem monotone_sum_sub_integral_mem {u : ℝ → ℝ} (hmono : MonotoneOn u (Set.Ici 0))
    (hnn : ∀ τ, 0 ≤ τ → 0 ≤ u τ) (hle1 : ∀ τ, 0 ≤ τ → u τ ≤ 1) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ i ∈ Finset.range N, u ((i + 1 : ℕ) / x) - x * ∫ τ in (0 : ℝ)..N / x, u τ ∈ Set.Icc 0 1 := by
  have hm : MonotoneOn (fun t => u (t / x)) (Set.Icc 0 (0 + N)) := fun a ha b hb hab =>
    hmono (div_nonneg ha.1 hx.le) (div_nonneg hb.1 hx.le) (by gcongr)
  have hint : ∫ t in (0 : ℝ)..N, u (t / x) = x * ∫ τ in (0 : ℝ)..N / x, u τ := by
    rw [intervalIntegral.integral_comp_div _ hx.ne', smul_eq_mul, zero_div]
  have hlo : ∑ i ∈ Finset.range N, u (i / x) ≤ x * ∫ τ in (0 : ℝ)..N / x, u τ := by
    simpa only [← hint, zero_add] using hm.sum_le_integral
  have hhi : x * ∫ τ in (0 : ℝ)..N / x, u τ ≤ ∑ i ∈ Finset.range N, u ((i + 1 : ℕ) / x) := by
    simpa only [← hint, zero_add] using hm.integral_le_sum
  have hshift : ∑ i ∈ Finset.range N, u ((i + 1 : ℕ) / x) + u ((0 : ℕ) / x) =
      ∑ i ∈ Finset.range N, u (i / x) + u (N / x) :=
    (Finset.sum_range_succ' (fun i : ℕ => u (i / x)) N).symm.trans (Finset.sum_range_succ _ _)
  exact ⟨by linarith, by linarith [hnn ((0 : ℕ) / x) (by positivity), hle1 (N / x) (by positivity)]⟩

private theorem integrable_tentRise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable tentRise volume a b :=
  MonotoneOn.intervalIntegrable (tentRise_mono.mono fun _ (hx : _ ∈ Set.uIcc a b) =>
    (le_min ha hb).trans hx.1)

private theorem integrable_tentFall {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable tentFall volume a b :=
  MonotoneOn.intervalIntegrable (tentFall_mono.mono fun _ (hx : _ ∈ Set.uIcc a b) =>
    (le_min ha hb).trans hx.1)

private theorem integrable_tentDens {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable tentDens volume a b :=
  tentDens_eq_sub ▸ (integrable_tentRise ha hb).sub (integrable_tentFall ha hb)

private theorem integral_tentDens_of_eq {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ τ ∈ Set.Icc a b, tentDens τ = (1 + c * Real.log τ) / τ) :
    ∫ τ in a..b, tentDens τ =
      Real.log b + c / 2 * Real.log b ^ 2 - (Real.log a + c / 2 * Real.log a ^ 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ => Real.log τ + c / 2 * Real.log τ ^ 2)
    (fun τ hτ => ?_) (integrable_tentDens ha.le (ha.le.trans hab))
  rw [Set.uIcc_of_le hab] at hτ
  have hne : τ ≠ 0 := (ha.trans_le hτ.1).ne'
  convert (Real.hasDerivAt_log hne).add (((Real.hasDerivAt_log hne).pow 2).const_mul (c / 2))
    using 1
  rw [h τ hτ]
  ring

private theorem integral_tentDens {T : ℝ} (hT : 2 ≤ T) :
    ∫ τ in (0 : ℝ)..T, tentDens τ = Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsplit (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      ∫ τ in (0 : ℝ)..c, tentDens τ =
        (∫ τ in (0 : ℝ)..b, tentDens τ) + ∫ τ in b..c, tentDens τ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (integrable_tentDens le_rfl hb) (integrable_tentDens hb hc)).symm
  have hzero (a b : ℝ) (hab : a ≤ b) (hz : ∀ τ ∈ Set.Icc a b, tentDens τ = 0) :
      ∫ τ in a..b, tentDens τ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (Set.uIcc_of_le hab ▸ hz),
      intervalIntegral.integral_zero]
  rw [hsplit 2 T zero_le_two (by linarith), hsplit 1 2 zero_le_one zero_le_two,
    hsplit (1 / 2) 1 (by norm_num) zero_le_one,
    hzero 0 (1 / 2) (by norm_num) fun _ h => tentDens_low h.1 h.2,
    integral_tentDens_of_eq (by norm_num) (by norm_num) fun _ h => tentDens_left h.1 h.2,
    integral_tentDens_of_eq one_pos one_le_two fun _ h => tentDens_right h.1 h.2,
    hzero 2 T hT fun _ h => tentDens_high h.1, one_div, Real.log_inv, Real.log_one]
  field_simp
  ring

/-- The Riemann sum `Σ(x) = ∑_{d ≥ 1} ω(d / x) / d` appearing in Lemma 13.2(b). -/
private def tentRiemannSum (x : ℝ) : ℝ :=
  ∑' d : ℕ, tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)

private theorem hasSum_tentRiemannSum {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 2 * x ≤ N + 1) :
    HasSum (fun d : ℕ => tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ))
      (∑ d ∈ Finset.range N, tent ((d + 1 : ℕ) / x) / (d + 1 : ℕ)) := by
  refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
  have hge : N ≤ d := not_lt.mp (Finset.mem_range.not.mp hd)
  have hge2 : 2 ≤ ((d + 1 : ℕ) : ℝ) / x := by
    rw [le_div_iff₀ hx]
    cast_linarith [hge]
  rw [(tent_eq_zero_iff (by positivity)).mpr (.inr hge2), zero_div]

private theorem tentRiemannSum_nonneg (x : ℝ) : 0 ≤ tentRiemannSum x :=
  tsum_nonneg fun _ => div_nonneg (tent_nonneg _) (by positivity)

private theorem abs_tentRiemannSum_sub_le_inv {x : ℝ} (hx : 0 < x) :
    |tentRiemannSum x - Real.log 2| ≤ x⁻¹ := by
  set N := ⌈2 * x⌉₊
  have hN : 2 * x ≤ N := Nat.le_ceil _
  have hsum : x * tentRiemannSum x =
      ∑ i ∈ Finset.range N, tentRise ((i + 1 : ℕ) / x) -
        ∑ i ∈ Finset.range N, tentFall ((i + 1 : ℕ) / x) := by
    rw [tentRiemannSum, (hasSum_tentRiemannSum hx (N := N) (by linarith)).tsum_eq,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← congrFun tentDens_eq_sub, tentDens]
    field_simp
  have hint : Real.log 2 =
      (∫ τ in (0 : ℝ)..N / x, tentRise τ) - ∫ τ in (0 : ℝ)..N / x, tentFall τ := by
    rw [← integral_tentDens ((le_div_iff₀ hx).mpr hN), tentDens_eq_sub]
    exact intervalIntegral.integral_sub
      (integrable_tentRise le_rfl (by positivity)) (integrable_tentFall le_rfl (by positivity))
  have hr := monotone_sum_sub_integral_mem tentRise_mono
    (fun _ h => tentDens_nonneg (le_min h zero_le_one))
    (fun _ h => (tentDens_mono (le_min h zero_le_one) (min_le_right _ _) le_rfl).trans_eq
      tentDens_one)
    hx N
  have hf := monotone_sum_sub_integral_mem tentFall_mono
    (fun _ _ => sub_nonneg.mpr ((tentDens_anti le_rfl (le_max_right _ _)).trans_eq tentDens_one))
    (fun _ _ => sub_le_self _ (tentDens_nonneg (zero_le_one.trans (le_max_right _ _))))
    hx N
  rw [← one_div, le_div_iff₀' hx, ← abs_of_pos hx, ← abs_mul, abs_of_pos hx, mul_sub, hsum, hint,
    abs_le]
  constructor <;> linarith [hr.1, hr.2, hf.1, hf.2]

/-- The Riemann sum `Σ(x)` approximates `ln 2` within `min(1, 1 / x)` for all `x > 0`. -/
private theorem abs_tentRiemannSum_sub_le {x : ℝ} (hx : 0 < x) :
    |tentRiemannSum x - Real.log 2| ≤ min 1 x⁻¹ := by
  refine le_min ?_ (abs_tentRiemannSum_sub_le_inv hx)
  rcases lt_or_ge x 1 with hlt | hge
  · have hN1 : 2 * x ≤ (1 : ℕ) + 1 := by
      rw [Nat.cast_one]
      linarith
    have hfirst : tentRiemannSum x = tent ((0 + 1 : ℕ) / x) := by
      rw [tentRiemannSum, (hasSum_tentRiemannSum hx hN1).tsum_eq, Finset.sum_range_one]
      simp
    rw [hfirst, abs_le]
    exact ⟨by linarith [tent_nonneg ((0 + 1 : ℕ) / x), Real.log_two_lt_d9],
      by linarith [tent_le_one ((0 + 1 : ℕ) / x), Real.log_two_gt_d9]⟩
  · exact (abs_tentRiemannSum_sub_le_inv hx).trans (inv_le_one_of_one_le₀ hge)

end TentRiemannSum

/-! ### Zeta product tails and Lemma 13.2(b) -/

section SharpNormConst

private theorem one_le_ofReal_re_zeta {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ ENNReal.ofReal (riemannZeta k).re := by
  simpa [zetaPMF_apply hk] using (zetaPMF k hk).coe_le_one 1

private theorem tsum_inv_sq_tail_le {m : ℕ} (hm : 1 ≤ m) :
    ∑' d : ℕ, (1 : ℝ) / ((m : ℝ) + d + 1) ^ 2 ≤ (m : ℝ)⁻¹ := by
  refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
  calc ∑ i ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + i + 1) ^ 2
      ≤ ∑ i ∈ Finset.range N, (1 / ((m : ℝ) + i) - 1 / ((m : ℝ) + (i + 1 : ℕ))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpos : (0 : ℝ) < (m : ℝ) + i := by positivity
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, div_sub_div _ _ hpos.ne' (by positivity),
          one_mul, mul_one, add_sub_cancel_left]
        gcongr
        nlinarith
    _ = 1 / (m : ℝ) - 1 / ((m : ℝ) + N) := by
        simpa using Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((m : ℝ) + k)) N
    _ ≤ (m : ℝ)⁻¹ := by
        rw [one_div]
        exact sub_le_self _ (by positivity)

/-- Tail bound for the parameter-2 zeta distribution: `Pr[d₂ > y] ≤ 2 / y`. -/
private theorem tail_zetaPMF_two {y : ℝ} (hy : 0 < y) :
    ∑' d : ℕ, (if y < (d : ℝ) then zetaPMF 2 le_rfl d else 0) ≤ ENNReal.ofReal (2 / y) := by
  rcases lt_or_ge y 1 with hlt | hge
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / y) :=
      ENNReal.one_le_ofReal.mpr ((one_le_div hy).mpr (by linarith))
    refine (tsum_le_tsum fun d => ?_).trans ((zetaPMF 2 le_rfl).tsum_coe.le.trans h1)
    split_ifs <;> simp
  have hfl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hge)
  have hhalf : y / 2 ≤ ⌊y⌋₊ := by
    linarith [Nat.lt_floor_add_one y, Nat.one_le_cast (α := ℝ).mpr hfl]
  have hshift : ∑' d : ℕ, (if y < (d : ℝ) then zetaPMF 2 le_rfl d else 0) =
      ∑' d : ℕ, zetaPMF 2 le_rfl (d + (⌊y⌋₊ + 1)) := by
    rw [← (add_left_injective (⌊y⌋₊ + 1)).tsum_eq]
    · refine tsum_congr fun d => ite_eq_left ?_
      cast_linarith [Nat.lt_floor_add_one y]
    · intro d hd
      rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
      exact ⟨d - (⌊y⌋₊ + 1), Nat.sub_add_cancel ((Nat.floor_lt hy.le).mpr hd.1)⟩
  have hser : ∑' d : ℕ, (1 : ℝ) / ((⌊y⌋₊ : ℝ) + d + 1) ^ 2 ≤ 2 / y :=
    (tsum_inv_sq_tail_le hfl).trans
      (by simpa [one_div] using (inv_anti₀ (by positivity) hhalf).trans_eq (inv_div y 2))
  have hsumm : Summable fun d : ℕ => (1 : ℝ) / ((⌊y⌋₊ : ℝ) + d + 1) ^ 2 := by
    have h0 := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective (⌊y⌋₊ + 1))
    refine h0.congr fun d => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  rw [hshift]
  calc ∑' d : ℕ, zetaPMF 2 le_rfl (d + (⌊y⌋₊ + 1))
      ≤ ∑' d : ℕ, ENNReal.ofReal (1 / ((⌊y⌋₊ : ℝ) + d + 1) ^ 2) := by
        refine tsum_le_tsum fun d => ?_
        rw [zetaPMF_apply le_rfl, ite_eq_right (by omega), one_div, ← inv_pow,
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
        have hcast : ((d + (⌊y⌋₊ + 1) : ℕ) : ℝ) = (⌊y⌋₊ : ℝ) + d + 1 := by
          push_cast
          ring
        rw [← hcast, ENNReal.ofReal_natCast]
        exact mul_le_of_le_one_right bot_le (ENNReal.inv_le_one.mpr (one_le_ofReal_re_zeta le_rfl))
    _ = ENNReal.ofReal (∑' d : ℕ, 1 / ((⌊y⌋₊ : ℝ) + d + 1) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm).symm
    _ ≤ ENNReal.ofReal (2 / y) := ENNReal.ofReal_le_ofReal hser

private theorem mean_zetaPMF {j : ℕ} (hj : 2 ≤ j) :
    ∑' d : ℕ, zetaPMF (j + 1) (by omega) d * (d : ℝ≥0∞) =
      ENNReal.ofReal (riemannZeta (j : ℕ)).re *
        (ENNReal.ofReal (riemannZeta (j + 1 : ℕ)).re)⁻¹ := by
  have hsum : ∑' d : ℕ, (if d = 0 then 0 else (d : ℝ≥0∞)⁻¹ ^ j) =
      ENNReal.ofReal (riemannZeta (j : ℕ)).re := by
    have h1 := (zetaPMF j hj).tsum_coe
    simp only [zetaPMF_apply hj, ENNReal.tsum_mul_right] at h1
    have hpos := (zero_lt_one.trans_le (one_le_ofReal_re_zeta hj)).ne'
    simpa [mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top] using
      congrArg (· * ENNReal.ofReal (riemannZeta (j : ℕ)).re) h1
  rw [← hsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun d => ?_
  rw [zetaPMF_apply (by omega), mul_right_comm]
  split_ifs with h0
  · simp
  · rw [pow_succ, mul_assoc _ _ (d : ℝ≥0∞),
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _), mul_one]

/-- Tail bound for the zeta tuple product `d_* = d₂ ⋯ d_n`: `Pr[d_* > y] ≤ 5 / y` for `n ≥ 2`. -/
private theorem tail_zetaProdPMF {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    ∑' z : Fin n → ℕ, zetaProdPMF n z * (if y < (∏ i, z i : ℕ) then 1 else 0) ≤
      ENNReal.ofReal (5 / y) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let zf (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (riemannZeta ((k : ℕ) : ℂ)).re
  have hmean_eq (k : ℕ) : ∀ s (_ : 2 ≤ s),
      (∑' z : Fin k → ℕ,
        (∏ i : Fin k, zetaPMF (i.val + s + 1) (by omega) (z i)) * (∏ i, z i : ℕ)) *
        zf (s + k) = zf s := by
    induction k with
    | zero => exact fun s _ => by simp
    | succ k ih =>
      intro s hs
      rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, tsum_prod', tsum_comm]
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.val_zero, Fin.val_succ, zero_add, Nat.cast_mul, Nat.add_assoc _ s 1,
        Nat.add_right_comm _ 1 (s + 1)]
      simp_rw [mul_mul_mul_comm (zetaPMF (s + 1) (by omega) _) (∏ i : Fin k, _),
        ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      rw [mean_zetaPMF hs, show s + (k + 1) = s + 1 + k by omega, mul_assoc, mul_assoc,
        ih (s + 1) (by omega),
        ENNReal.inv_mul_cancel (zero_lt_one.trans_le (one_le_ofReal_re_zeta (by omega))).ne'
          ENNReal.ofReal_ne_top, mul_one]
  have hgiven (e : ℕ) :
      ∑' d : ℕ, zetaPMF 2 le_rfl d * (if y < (d * e : ℕ) then 1 else 0) ≤
        (e : ℝ≥0∞) * ENNReal.ofReal (2 / y) := by
    rcases e.eq_zero_or_pos with rfl | hpos
    · simp [hy.not_gt]
    simp_rw [Nat.cast_mul, ← div_lt_iff₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) < e),
      mul_ite, mul_one, mul_zero]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg e),
      show (e : ℝ) * (2 / y) = 2 / (y / e) by field_simp]
    exact tail_zetaPMF_two (div_pos hy (Nat.cast_pos.mpr hpos))
  have hpeel : ∑' z : Fin (m + 2) → ℕ,
      zetaProdPMF (m + 2) z * (if y < (∏ i, z i : ℕ) then 1 else 0) =
      ∑' w : Fin (m + 1) → ℕ, (∏ i : Fin (m + 1), zetaPMF (i.val + 2) (by omega) (w i)) *
        (if y < (∏ i : Fin (m + 1), w i : ℕ) then 1 else 0) := by
    rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun w => (tsum_eq_single 1 fun b hb => ?_).trans ?_
    · simp [zetaProdPMF_apply, Fin.prod_univ_succ, PMF.pure_apply, hb]
    · simp only [Fin.consEquiv_apply, zetaProdPMF_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.val_zero, Fin.val_succ, not_le.mpr zero_lt_one, ↓reduceDIte,
        PMF.pure_apply_self, one_mul, Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_assoc]
  rw [hpeel, ← (Fin.consEquiv fun _ => ℕ).tsum_eq, tsum_prod', tsum_comm]
  calc _
      ≤ ∑' z : Fin m → ℕ,
        (∏ i : Fin m, zetaPMF (i.val + 3) (by omega) (z i)) *
          ((∏ i, z i : ℕ) * ENNReal.ofReal (2 / y)) := by
        refine tsum_le_tsum fun z => ?_
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.val_zero, Fin.val_succ, zero_add, mul_comm (zetaPMF 2 le_rfl _) (Finset.prod _ _),
          mul_assoc, ENNReal.tsum_mul_left]
        exact mul_le_mul_right (hgiven _) _
    _ ≤ zf 2 * ENNReal.ofReal (2 / y) := by
        simp only [← mul_assoc, ENNReal.tsum_mul_right]
        exact mul_le_mul_left ((le_mul_of_one_le_right'
          (one_le_ofReal_re_zeta (k := 2 + m) (by omega))).trans_eq (hmean_eq m 2 le_rfl)) _
    _ ≤ ENNReal.ofReal (5 / y) := by
        rw [show (5 / y : ℝ) = 2.5 * (2 / y) by ring, ENNReal.ofReal_mul (by norm_num)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          ((by simpa [zetaProd] using (zetaProd_lt 2).le : _ ≤ (2.3 : ℝ)).trans (by norm_num))) _

private theorem prod_pos_of_mem_support_zetaProdPMF {n : ℕ} {z : Fin n → ℕ}
    (hz : z ∈ (zetaProdPMF n).support) : (0 : ℝ) < (∏ i, z i : ℕ) := by
  rw [PMF.mem_support_iff, zetaProdPMF_apply, Finset.prod_ne_zero_iff] at hz
  refine Nat.cast_pos.mpr (Finset.prod_pos fun i _ => ?_)
  have hi := hz i (Finset.mem_univ i)
  split_ifs at hi with h1
  · exact Nat.pos_of_ne_zero fun h0 => hi (by simp [zetaPMF_apply, h0])
  · rw [PMF.pure_apply] at hi
    by_contra h0
    simp [show z i ≠ 1 by omega] at hi

/-- Zeta-tuple expectation representation of the normalization constant:
`c_𝒲 = E_{d ~ ζ_2 × ⋯ × ζ_n}[Σ(S^n / d_*)]` for `n ≥ 1`. -/
private theorem normConst_eq_expect {n : ℕ} (hn : 1 ≤ n) :
    normConst n = ∑' z : Fin n → ℕ, (zetaProdPMF n z).toReal *
      tentRiemannSum ((dilation n : ℝ) ^ n / (∏ i, z i : ℕ)) := by
  have hS : (0 : ℝ) < (dilation n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (dilation_pos n)) n
  have htsum_eq : ∑' H, randomLatticeWeight n H =
      ∑' H : {H : Matrix (Fin n) (Fin n) ℤ // IsColumnHNF H},
        (H.val.det.natAbs : ℝ≥0∞)⁻¹ ^ n *
          ENNReal.ofReal (tent ((H.val.det.natAbs : ℝ) / (dilation n : ℝ) ^ n)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {H | IsColumnHNF H})
      fun H h => by_contra fun hnH =>
        h (by rw [randomLatticeWeight, ite_eq_right (show ¬ IsColumnHNF H from hnH)])]
    refine tsum_congr fun ⟨H, hH⟩ => ?_
    have hdet : (0 : ℝ) < H.det := Int.cast_pos.mpr hH.det_pos
    dsimp only
    rw [randomLatticeWeight, ite_eq_left (show IsColumnHNF H from hH),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos hdet,
      ← show (H.det.natAbs : ℝ) = H.det by rw [Nat.cast_natAbs, abs_of_pos hH.det_pos],
      ENNReal.ofReal_natCast]
  have hsumm : Summable fun z : Fin n → ℕ =>
      (zetaProdPMF n z).toReal * tentRiemannSum ((dilation n : ℝ) ^ n / (∏ i, z i : ℕ)) :=
    summable_toReal_mul_of_abs_le (zetaProdPMF n) _ (C := 1 + Real.log 2) fun z hz => by
      have hdiff := (abs_tentRiemannSum_sub_le
        (div_pos hS (prod_pos_of_mem_support_zetaProdPMF hz))).trans (min_le_left _ _)
      rw [abs_of_nonneg (tentRiemannSum_nonneg _)]
      linarith [(abs_le.mp hdiff).2]
  have hmain : (ENNReal.ofReal (zetaProd n))⁻¹ * ∑' H, randomLatticeWeight n H =
      ENNReal.ofReal (∑' z : Fin n → ℕ, (zetaProdPMF n z).toReal *
        tentRiemannSum ((dilation n : ℝ) ^ n / (∏ i, z i : ℕ))) := by
    rw [htsum_eq, tsum_isColumnHNF_det_inv_pow hn
      (fun m => ENNReal.ofReal (tent ((m : ℝ) / (dilation n : ℝ) ^ n))),
      ENNReal.ofReal_tsum_of_nonneg
        (fun _ => mul_nonneg ENNReal.toReal_nonneg (tentRiemannSum_nonneg _)) hsumm]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ (zetaProdPMF n).support
    · have hsumz := (hasSum_tentRiemannSum
        (div_pos hS (prod_pos_of_mem_support_zetaProdPMF hz))
        ((Nat.le_ceil _).trans (lt_add_one _).le)).summable
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((zetaProdPMF n).apply_ne_top z), tentRiemannSum,
        ENNReal.ofReal_tsum_of_nonneg (fun _ => div_nonneg (tent_nonneg _) (by positivity)) hsumz]
      congr 1
      refine tsum_congr fun d => ?_
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, Nat.cast_mul,
        div_div_eq_mul_div]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hz, zero_mul, ENNReal.toReal_zero, zero_mul,
        ENNReal.ofReal_zero]
  have hnn : 0 ≤ ∑' z : Fin n → ℕ, (zetaProdPMF n z).toReal *
      tentRiemannSum ((dilation n : ℝ) ^ n / (∏ i, z i : ℕ)) :=
    tsum_toReal_mul_nonneg (zetaProdPMF n) fun _ _ => tentRiemannSum_nonneg _
  have hzpos := (zetaProd_pos n).le
  have hne : ∑' H, randomLatticeWeight n H ≠ ∞ := tsum_randomLatticeWeight_ne_top n
  ennreal_to_real at hmain
  exact hmain

/-- Elementary two-threshold bound: `E[min(1, d_* / S^n)] ≤ S^(-n/2)` for `n ≥ 2`. -/
private theorem tsum_zetaProdPMF_min_le {n : ℕ} (hn : 2 ≤ n) :
    ∑' z : Fin n → ℕ, (zetaProdPMF n z).toReal *
      min 1 ((∏ i, z i : ℕ) / (dilation n : ℝ) ^ n) ≤ (√((dilation n : ℝ) ^ n))⁻¹ := by
  set t : ℝ := (2 : ℝ) ^ (n * n)
  have ht : (16 : ℝ) ≤ t :=
    (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_right₀ one_le_two (by nlinarith))
  have hXeq : (dilation n : ℝ) ^ n = t ^ 14 := by
    simp only [t, dilation, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      show 14 * n * n = n * n * 14 by ring]
  have hpt (z : Fin n → ℕ) :
      ENNReal.ofReal ((zetaProdPMF n z).toReal * min 1 ((∏ i, z i : ℕ) / t ^ 14)) ≤
        zetaProdPMF n z * ENNReal.ofReal (t ^ 5 / t ^ 14) +
          ENNReal.ofReal (t ^ 10 / t ^ 14) *
            (zetaProdPMF n z * if t ^ 5 < (∏ i, z i : ℕ) then 1 else 0) +
          zetaProdPMF n z * if t ^ 10 < (∏ i, z i : ℕ) then 1 else 0 := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((zetaProdPMF n).apply_ne_top z),
      mul_left_comm (ENNReal.ofReal (t ^ 10 / t ^ 14)), ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases hb : t ^ 10 < (∏ i, z i : ℕ)
    · simp only [hb, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
    · by_cases ha : t ^ 5 < (∏ i, z i : ℕ)
      · simp only [ha, hb, ↓reduceIte, mul_one, add_zero]
        exact (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans
          (div_le_div_of_nonneg_right (not_lt.mp hb) (by positivity)))).trans le_add_self
      · simp only [ha, hb, ↓reduceIte, mul_zero, add_zero]
        exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans
          (div_le_div_of_nonneg_right (not_lt.mp ha) (by positivity)))
  have hbound : t ^ 5 / t ^ 14 + t ^ 10 / t ^ 14 * (5 / t ^ 5) + 5 / t ^ 10 ≤ (√(t ^ 14))⁻¹ := by
    have hsum : t ^ 5 / (t ^ 7) ^ 2 + t ^ 10 / (t ^ 7) ^ 2 * (5 / t ^ 5) + 5 / t ^ 10 =
        (6 * t + 5) / t ^ 10 := by
      field_simp
      ring
    rw [show t ^ 14 = (t ^ 7) ^ 2 by ring, Real.sqrt_sq (by positivity), hsum, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h65 : 6 * t + 5 ≤ t ^ 3 := by nlinarith [show t ^ 3 = t * t ^ 2 by ring]
    calc (6 * t + 5) * t ^ 7 ≤ t ^ 3 * t ^ 7 := by gcongr
      _ = 1 * t ^ 10 := by ring
  rw [hXeq, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (le_min zero_le_one (by positivity)))
      (summable_toReal_mul_of_abs_le (zetaProdPMF n) _ fun _ _ =>
        (abs_of_nonneg (le_min zero_le_one (by positivity))).trans_le (min_le_left _ _))]
  refine (tsum_le_tsum hpt).trans ?_
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, (zetaProdPMF n).tsum_coe, one_mul,
    ENNReal.tsum_mul_left]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_right (tail_zetaProdPMF hn (by positivity)) _))
    (tail_zetaProdPMF hn (by positivity))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Lemma 13.2(b): for every `n ≥ 1`, `|c_𝒲 - ln 2| ≤ S^(-n/2)`, and in particular
`0.69 ≤ c_𝒲 ≤ 0.7`. -/
theorem abs_normConst_sub_log_two_le {n : ℕ} (hn : 1 ≤ n) :
    |normConst n - Real.log 2| ≤ (√((dilation n : ℝ) ^ n))⁻¹ ∧
      0.69 ≤ normConst n ∧ normConst n ≤ 0.7 := by
  have hS : (0 : ℝ) < (dilation n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (dilation_pos n)) n
  have hclose_and_small :
      |normConst n - Real.log 2| ≤ (√((dilation n : ℝ) ^ n))⁻¹ ∧
        |normConst n - Real.log 2| ≤ (1024 : ℝ)⁻¹ := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hnc1 : normConst 1 = tentRiemannSum (dilation 1 : ℝ) := by
        rw [normConst_eq_expect le_rfl, tsum_eq_single (fun _ => 1)]
        · simp [zetaProdPMF_apply]
        · intro z hz
          have h0 : z 0 ≠ 1 := fun h => hz (funext fun i => Subsingleton.elim i 0 ▸ h)
          simp [zetaProdPMF_apply, PMF.pure_apply, h0]
      have h1 : |normConst 1 - Real.log 2| ≤ (dilation 1 : ℝ)⁻¹ :=
        hnc1 ▸ abs_tentRiemannSum_sub_le_inv (Nat.cast_pos.mpr (dilation_pos 1))
      have hd1 : (dilation 1 : ℝ) = 128 ^ 2 := by norm_num [dilation]
      rw [hd1] at h1 ⊢
      rw [pow_one, Real.sqrt_sq (by norm_num)]
      exact ⟨h1.trans (by norm_num), h1.trans (by norm_num)⟩
    · have hdiff_bd : ∀ z ∈ (zetaProdPMF n).support,
          |tentRiemannSum ((dilation n : ℝ) ^ n / (∏ i, z i : ℕ)) - Real.log 2| ≤
            min 1 ((∏ i, z i : ℕ) / (dilation n : ℝ) ^ n) := fun z hz =>
        (abs_tentRiemannSum_sub_le (div_pos hS (prod_pos_of_mem_support_zetaProdPMF hz))).trans_eq
          (by rw [inv_div])
      have hclose : |normConst n - Real.log 2| ≤ (√((dilation n : ℝ) ^ n))⁻¹ := by
        have hbd : ∀ z ∈ (zetaProdPMF n).support,
            |tentRiemannSum ((dilation n : ℝ) ^ n / (∏ i, z i : ℕ))| ≤ 1 + Real.log 2 :=
          fun z hz => by
            rw [abs_of_nonneg (tentRiemannSum_nonneg _)]
            linarith [(abs_le.mp ((hdiff_bd z hz).trans (min_le_left _ _))).2]
        calc |normConst n - Real.log 2|
            ≤ ∑' z : Fin n → ℕ, (zetaProdPMF n z).toReal *
                |tentRiemannSum ((dilation n : ℝ) ^ n / (∏ i, z i : ℕ)) - Real.log 2| := by
              rw [normConst_eq_expect hn]
              exact abs_tsum_toReal_mul_sub_le (zetaProdPMF n) hbd (Real.log 2)
          _ ≤ ∑' z : Fin n → ℕ, (zetaProdPMF n z).toReal *
                min 1 ((∏ i, z i : ℕ) / (dilation n : ℝ) ^ n) :=
              tsum_toReal_mul_mono_support (zetaProdPMF n)
                (summable_toReal_mul_of_abs_le (zetaProdPMF n) _ fun z hz =>
                  (abs_abs _).trans_le ((hdiff_bd z hz).trans (min_le_left _ _)))
                (summable_toReal_mul_of_abs_le (zetaProdPMF n) _ fun _ _ =>
                  (abs_of_nonneg (le_min zero_le_one (by positivity))).trans_le (min_le_left _ _))
                hdiff_bd
          _ ≤ (√((dilation n : ℝ) ^ n))⁻¹ := tsum_zetaProdPMF_min_le hn2
      have hSn_ge : (1024 : ℝ) ^ 2 ≤ (dilation n : ℝ) ^ n := by
        rw [dilation, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
        exact (by norm_num : (1024 : ℝ) ^ 2 = 2 ^ 20).trans_le
          (pow_le_pow_right₀ one_le_two (by nlinarith))
      exact ⟨hclose, hclose.trans (inv_anti₀ (by norm_num) (Real.le_sqrt_of_sq_le hSn_ge))⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp hclose_and_small.2
  exact ⟨hclose_and_small.1, by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

end SharpNormConst

/-! ### Typical lattices and `SIVP` reductions -/

section TypicalLattices

variable {n : ℕ}

/-- The support bounds `S^n / 2 < det H < 2 S^n` imply `S / 2^(1/n) < det(L)^(1/n) < 2^(1/n) · S`
for every matrix in the support of `randomLatticePMF n`. -/
theorem covolume_rpow_mem {H : Matrix (Fin n) (Fin n) ℤ} (hn : 1 ≤ n)
    (h : H ∈ (randomLatticePMF n).support) :
    (dilation n : ℝ) / (2 : ℝ) ^ (n : ℝ)⁻¹ <
        ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹) ∧
      ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹) <
        (2 : ℝ) ^ (n : ℝ)⁻¹ * dilation n := by
  obtain ⟨hhnf, hdet_gt, hdet_lt⟩ := (mem_support_randomLatticePMF H).mp h
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hS : (0 : ℝ) < dilation n := Nat.cast_pos.mpr (dilation_pos n)
  have hdet : (0 : ℝ) < (H.det : ℝ) := Int.cast_pos.mpr hhnf.det_pos
  have hcov : ZLattice.covolume (intLattice H) = (H.det : ℝ) := by
    rw [covolume_intLattice hhnf.det_ne_zero, abs_of_pos hdet]
  have hgt : (dilation n : ℝ) ^ n / 2 < (H.det : ℝ) := by
    have h1 : (((dilation n : ℤ) ^ n : ℤ) : ℝ) < ((2 * H.det : ℤ) : ℝ) := Int.cast_lt.mpr hdet_gt
    rw [Int.cast_pow, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] at h1
    linarith
  have hlt : (H.det : ℝ) < 2 * (dilation n : ℝ) ^ n := by
    have h2 : (H.det : ℝ) < ((2 * (dilation n : ℤ) ^ n : ℤ) : ℝ) := Int.cast_lt.mpr hdet_lt
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast] at h2
    exact h2
  rw [hcov, Fintype.card_fin]
  constructor
  · have hpow : ((dilation n : ℝ) / (2 : ℝ) ^ (n : ℝ)⁻¹) ^ (n : ℝ) = (dilation n : ℝ) ^ n / 2 := by
      rw [Real.div_rpow hS.le (by positivity), ← Real.rpow_mul zero_le_two,
        inv_mul_cancel₀ hnR.ne', Real.rpow_one, Real.rpow_natCast]
    have h1 := Real.rpow_lt_rpow (by positivity) hgt (inv_pos.mpr hnR)
    rwa [← hpow, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hnR.ne', Real.rpow_one] at h1
  · have hpow : ((2 : ℝ) ^ (n : ℝ)⁻¹ * dilation n) ^ (n : ℝ) = 2 * (dilation n : ℝ) ^ n := by
      rw [Real.mul_rpow (by positivity) hS.le, ← Real.rpow_mul zero_le_two,
        inv_mul_cancel₀ hnR.ne', Real.rpow_one, Real.rpow_natCast]
    have h2 := Real.rpow_lt_rpow hdet.le hlt (inv_pos.mpr hnR)
    rwa [← hpow, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hnR.ne', Real.rpow_one] at h2

/-- Definition 13.6: a column-HNF integer matrix `H` of rank `n` is typical if `S^n / 2 < det H <
2 S^n`, `λ₁(L) ≥ S √n / 10`, and `λ₁(L*) ≥ √n / (10 S)` for `L = intLattice H`. -/
structure IsTypical (H : Matrix (Fin n) (Fin n) ℤ) : Prop where
  /-- `H` is in column Hermite normal form. -/
  hnf : IsColumnHNF H
  /-- `S^n < 2 det H`. -/
  det_gt : (dilation n : ℤ) ^ n < 2 * H.det
  /-- `det H < 2 S^n`. -/
  det_lt : H.det < 2 * (dilation n : ℤ) ^ n
  /-- Primal minimum lower bound `λ₁(L) ≥ S √n / 10`. -/
  primal_min : (dilation n : ℝ) * √n / 10 ≤ ZLattice.minimum (intLattice H)
  /-- Dual minimum lower bound `λ₁(L*) ≥ √n / (10 S)`. -/
  dual_min : √n / (10 * dilation n) ≤
    ZLattice.minimum (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n)))
      (intLattice H))

namespace IsTypical

variable {H : Matrix (Fin n) (Fin n) ℤ}

/-- Every typical matrix lies in the support of `randomLatticePMF n`. -/
theorem mem_support (h : IsTypical H) :
    H ∈ (randomLatticePMF n).support :=
  (mem_support_randomLatticePMF H).mpr ⟨h.hnf, h.det_gt, h.det_lt⟩

private theorem two_rpow_inv_le (hn : 8 ≤ n) : (2 : ℝ) ^ (n : ℝ)⁻¹ ≤ 11 / 10 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow : (2 : ℝ) ≤ (11 / 10 : ℝ) ^ n := by
    calc (2 : ℝ) ≤ (11 / 10 : ℝ) ^ 8 := by norm_num
      _ ≤ (11 / 10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h := Real.rpow_le_rpow zero_le_two hpow (inv_pos.mpr hnR).le
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hnR.ne',
    Real.rpow_one] at h

/-- Lemma 13.7 (primal bound): every typical lattice of rank `n ≥ 8` satisfies
`λ_n(L) ≤ 11 √n · det(L)^(1/n)`. -/
theorem successiveMinimum_le (hn : 8 ≤ n) (h : IsTypical H) :
    ZLattice.successiveMinimum (intLattice H) n ≤
      11 * √n * ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹) := by
  have : IsZLattice ℝ (intLattice H) := isZLattice_intLattice h.hnf.det_ne_zero
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)
  have : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule (intLattice H)
  have : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule (intLattice H)
  have htr := Cslib.ForMathlib.ZLattice.minimum_mul_successiveMinimum_dual_le D
  rw [ZLattice.dualSubmodule_dualSubmodule (intLattice H), finrank_euclideanSpace_fin] at htr
  have hS : (0 : ℝ) < dilation n := Nat.cast_pos.mpr (dilation_pos n)
  have hsqn : (0 : ℝ) < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlam : ZLattice.successiveMinimum (intLattice H) n ≤ 10 * √n * dilation n := by
    have hmul : √n / (10 * dilation n) * ZLattice.successiveMinimum (intLattice H) n ≤ n :=
      (mul_le_mul_of_nonneg_right h.dual_min (ZLattice.successiveMinimum_nonneg _ _)).trans htr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmul
    have hsq : √n * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hle : √n * ZLattice.successiveMinimum (intLattice H) n ≤ √n * (10 * √n * dilation n) := by
      nlinarith
    exact le_of_mul_le_mul_left hle hsqn
  have hlo := (covolume_rpow_mem (by omega) h.mem_support).1
  rw [div_lt_iff₀ (by positivity)] at hlo
  have h2 := two_rpow_inv_le hn
  set nd : ℝ := ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹)
  have hnd_pos : 0 ≤ nd := Real.rpow_nonneg (ZLattice.covolume_pos _ volume).le _
  have hS_le : (dilation n : ℝ) ≤ nd * (11 / 10) :=
    hlo.le.trans (mul_le_mul_of_nonneg_left h2 hnd_pos)
  calc ZLattice.successiveMinimum (intLattice H) n
      ≤ 10 * √n * dilation n := hlam
    _ ≤ 10 * √n * (nd * (11 / 10)) := by nlinarith
    _ = 11 * √n * nd := by ring

/-- Lemma 13.7 (dual bound): every typical lattice of rank `n ≥ 8` satisfies
`λ_n(L*) ≤ 11 √n / det(L)^(1/n)`. -/
theorem successiveMinimum_dual_le (hn : 8 ≤ n) (h : IsTypical H) :
    ZLattice.successiveMinimum
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)) n ≤
      11 * √n / ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹) := by
  have : IsZLattice ℝ (intLattice H) := isZLattice_intLattice h.hnf.det_ne_zero
  have htr := Cslib.ForMathlib.ZLattice.minimum_mul_successiveMinimum_dual_le (intLattice H)
  rw [finrank_euclideanSpace_fin] at htr
  have hS : (0 : ℝ) < dilation n := Nat.cast_pos.mpr (dilation_pos n)
  have hsqn : (0 : ℝ) < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlam : ZLattice.successiveMinimum
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)) n ≤
      10 * √n / dilation n := by
    have hmul : (dilation n : ℝ) * √n / 10 * ZLattice.successiveMinimum
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)) n ≤
        n :=
      (mul_le_mul_of_nonneg_right h.primal_min (ZLattice.successiveMinimum_nonneg _ _)).trans htr
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hmul
    have hsq : √n * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [le_div_iff₀ hS]
    have hle : √n * (ZLattice.successiveMinimum
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)) n *
          dilation n) ≤ √n * (10 * √n) := by nlinarith
    exact le_of_mul_le_mul_left hle hsqn
  have hhi := (covolume_rpow_mem (by omega) h.mem_support).2
  have h2 := two_rpow_inv_le hn
  have hnd : ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹) ≤
      11 / 10 * dilation n := by nlinarith
  have hnd_pos : 0 < ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (ZLattice.covolume_pos _ volume) _
  rw [le_div_iff₀ hnd_pos]
  calc ZLattice.successiveMinimum
          (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)) n *
        ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹)
      ≤ (10 * √n / dilation n) * (11 / 10 * dilation n) :=
        mul_le_mul hlam hnd hnd_pos.le (by positivity)
    _ = 11 * √n := by field_simp

/-- Deterministic typical-lattice half of the p. 56 partial converse of Theorem B(a): on any
typical lattice of rank `n ≥ 8`, every vector of an `SIVP_γ` solution solves `HSVP_{11 √n γ}`. -/
theorem hsvp_of_sivp (hn : 8 ≤ n) (h : IsTypical H) {γ : ℝ}
    {v : Fin (Module.finrank ℤ (intLattice H)) → EuclideanSpace ℝ (Fin n)}
    (hv : SIVP.IsSolution γ (intLattice H) v) (i : Fin (Module.finrank ℤ (intLattice H))) :
    HSVP.IsSolution (11 * √n * γ) (intLattice H) (v i) := by
  have : IsZLattice ℝ (intLattice H) := isZLattice_intLattice h.hnf.det_ne_zero
  have hγ : 0 ≤ γ := zero_le_one.trans (hv.one_le <| by
    rw [finrank_euclideanSpace_fin]
    omega)
  refine ⟨hv.mem i, hv.linearIndependent.ne_zero i, ?_⟩
  have hrank : Module.finrank ℤ (intLattice H) = n := finrank_intLattice h.hnf.det_ne_zero
  set nd : ℝ := ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹)
  calc ‖v i‖ ≤ γ * ZLattice.successiveMinimum (intLattice H) (Module.finrank ℤ (intLattice H)) :=
        hv.norm_le i
    _ = γ * ZLattice.successiveMinimum (intLattice H) n := by rw [hrank]
    _ ≤ γ * (11 * √n * nd) := mul_le_mul_of_nonneg_left (h.successiveMinimum_le hn) hγ
    _ = 11 * √n * γ * nd := by ring

/-- Dual counterpart: on any typical lattice of rank `n ≥ 8`, every vector of an `SIVP_γ` solution
of `L*` solves `HSVP±_{11 √n γ}` with `inDual = true`. -/
theorem hsvpOrDual_of_sivp_dual (hn : 8 ≤ n) (h : IsTypical H) {γ : ℝ}
    {w : Fin (Module.finrank ℤ
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H))) →
        EuclideanSpace ℝ (Fin n)}
    (hw : SIVP.IsSolution γ
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)) w)
    (i : Fin (Module.finrank ℤ
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)))) :
    HSVPOrDual.IsSolution (11 * √n * γ) (intLattice H) (w i) true := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)
  have : IsZLattice ℝ (intLattice H) := isZLattice_intLattice h.hnf.det_ne_zero
  have : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule (intLattice H)
  have : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule (intLattice H)
  have hγ : 0 ≤ γ := zero_le_one.trans (hw.one_le <| by
    rw [finrank_euclideanSpace_fin]
    omega)
  refine ⟨hw.mem i, hw.linearIndependent.ne_zero i, ?_⟩
  set nd : ℝ := ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin n) : ℝ)⁻¹)
  calc ‖w i‖ ≤ γ * ZLattice.successiveMinimum D (Module.finrank ℤ D) := hw.norm_le i
    _ = γ * ZLattice.successiveMinimum D n := by rw [finrank_dual_intLattice h.hnf.det_ne_zero]
    _ ≤ γ * (11 * √n / nd) := mul_le_mul_of_nonneg_left (h.successiveMinimum_dual_le hn) hγ
    _ = 11 * √n * γ / nd := by ring

/-- On any typical lattice of rank `n ≥ 8`, combining an `SIVP_γ` solution of `L` with an
`SIVP_{γ'}` solution of `L*` produces a `(11 √n γ, 11 √n γ')`-bounded primal–dual pair for `L`
(§17.2, p. 74). -/
theorem primalDualPair_of_sivp (hn : 8 ≤ n) (h : IsTypical H) {γ γ' : ℝ}
    {u : Fin (Module.finrank ℤ (intLattice H)) → EuclideanSpace ℝ (Fin n)}
    (hu : SIVP.IsSolution γ (intLattice H) u)
    {w : Fin (Module.finrank ℤ
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H))) →
        EuclideanSpace ℝ (Fin n)}
    (hw : SIVP.IsSolution γ'
      (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice H)) w) :
    let eD := finCongr (finrank_dual_intLattice h.hnf.det_ne_zero).symm
    PrimalDualPair.IsSolution (11 * √n * γ) (11 * √n * γ') (intLattice H)
      (u (Fin.cast (finrank_intLattice h.hnf.det_ne_zero).symm ⟨0, by omega⟩)) (w ∘ eD) := by
  intro eD
  refine ⟨h.hsvp_of_sivp hn hu _, hw.linearIndependent.comp eD eD.injective,
    fun i => hw.mem (eD i), fun i => (h.hsvpOrDual_of_sivp_dual hn hw (eD i)).2.2⟩

end IsTypical

end TypicalLattices

/-! ### Concrete witnesses -/

/-- At the threshold rank `n = 8`, the scaled lattice `S · ℤ⁸` is typical (`IsTypical`),
discharging Lemma 13.7's `IsTypical.successiveMinimum_le` non-vacuously. -/
private example :
    let H : Matrix (Fin 8) (Fin 8) ℤ := Matrix.diagonal fun _ => (dilation 8 : ℤ)
    IsTypical H ∧
      ZLattice.successiveMinimum (intLattice H) 8 ≤
        11 * √8 * ZLattice.covolume (intLattice H) ^ ((Fintype.card (Fin 8) : ℝ)⁻¹) := by
  intro H
  set S : ℝ := (dilation 8 : ℝ)
  let e := EuclideanSpace.basisFun (Fin 8) ℝ
  let Z := Submodule.span ℤ (Set.range e.toBasis)
  have hS : (0 : ℤ) < dilation 8 := Int.natCast_pos.mpr (dilation_pos 8)
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr (dilation_pos 8)
  have hhnf : IsColumnHNF H :=
    ⟨fun i j hgt => by simp [H, Matrix.diagonal_apply_ne _ hgt.ne'],
      fun i => by simpa [H] using hS,
      fun i j hlt => by simpa [H, Matrix.diagonal_apply_ne _ hlt.ne] using hS⟩
  have hdet : H.det = (dilation 8 : ℤ) ^ 8 := by simp [H, Matrix.det_diagonal]
  have hL : intLattice H = S • Z := by
    rw [intLattice, Submodule.smul_span, Set.smul_set_range]
    refine congrArg (Submodule.span ℤ) (congrArg Set.range (funext fun j => ?_))
    ext i
    simp [H, S, e, intCol, Matrix.diagonal_apply, EuclideanSpace.basisFun_apply]
  have hZmin : 1 ≤ ZLattice.minimum Z := by
    have hne : Z ≠ ⊥ := fun hbot => e.toBasis.ne_zero 0 (by
      rw [← Submodule.mem_bot (R := ℤ), ← hbot]
      exact Submodule.subset_span (Set.mem_range_self 0))
    rw [ZLattice.le_minimum_iff hne]
    intro x hx hx0
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (PiLp.ext hall)
    obtain ⟨k, hk⟩ := (e.toBasis.mem_span_iff_repr_mem ℤ x).mp hx i
    have hxi : x i = k := by simpa [e] using hk.symm
    have h1 : (1 : ℝ) ≤ |x i| := by
      rw [hxi, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs fun h0 => hi (by simp [hxi, h0])
    exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
  have hD : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 8))) Z = Z := by
    simpa [Z, Matrix.one_apply] using ZLattice.dualSubmodule_span_matrix_orthonormalBasis e
      (B := (1 : Matrix (Fin 8) (Fin 8) ℝ)) (by simp)
  have hsqrt8 : √(8 : ℝ) ≤ 10 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have htyp : IsTypical H := by
    have hpow : (0 : ℤ) < (dilation 8 : ℤ) ^ 8 := pow_pos hS 8
    refine ⟨hhnf, ?_, ?_, ?_, ?_⟩
    · rw [hdet]
      linarith
    · rw [hdet]
      linarith
    · rw [hL, ZLattice.minimum_smul _ hSR.ne', abs_of_nonneg hSR.le]
      change S * √(8 : ℝ) / 10 ≤ S * ZLattice.minimum Z
      calc S * √(8 : ℝ) / 10 ≤ S * 10 / 10 := by gcongr
        _ = S * 1 := by ring
        _ ≤ S * ZLattice.minimum Z := by gcongr
    · rw [hL, ZLattice.dualSubmodule_smul _ hSR.ne', hD,
        ZLattice.minimum_smul _ (inv_ne_zero hSR.ne'), abs_of_nonneg (inv_nonneg.mpr hSR.le),
        div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) hSR)]
      calc √(8 : ℝ) ≤ 10 := hsqrt8
        _ = S⁻¹ * 1 * (10 * S) := by field_simp
        _ ≤ S⁻¹ * ZLattice.minimum Z * (10 * S) := by gcongr
  exact ⟨htyp, htyp.successiveMinimum_le le_rfl⟩

/-- Failing witness: the identity matrix `1` is not typical at rank `n = 8` (`det 1 = 1` violates
`S^8 < 2 · det H`). -/
private example : ¬ IsTypical (1 : Matrix (Fin 8) (Fin 8) ℤ) := fun h => by
  have hlt := h.det_gt
  rw [Matrix.det_one, mul_one] at hlt
  have h2 : (2 : ℤ) ≤ dilation 8 := by
    have : 2 ^ 1 ≤ dilation 8 := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have h8 : (2 : ℤ) ^ 8 ≤ (dilation 8 : ℤ) ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
  linarith

end Cslib.Crypto
