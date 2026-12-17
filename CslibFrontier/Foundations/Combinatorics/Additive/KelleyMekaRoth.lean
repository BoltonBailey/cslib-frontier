/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Foundations.Analysis.Fourier.Product
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeMoments
import CslibFrontier.Foundations.Combinatorics.Additive.TorusBohrSet
import CslibFrontier.Foundations.Data.Finset.Holder
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit-Constant Kelley–Meka / Bloom–Sisask Exponent-`1/9` Quasipolynomial Roth Theorem

This module proves an explicit-constant (zero `O(·)` constants) version of the quasipolynomial
Kelley–Meka / Bloom–Sisask upper bound on sets without nontrivial three-term arithmetic
progressions (`ThreeAPFree`), uniformly on `Fin n → ZMod M` for every `n : ℕ` and every odd
`M : ℕ` (prime or composite), specialized to cyclic groups `ZMod M`, and lifted to every initial
segment `Finset.range N` and Mathlib's `rothNumberNat N` for all `N : ℕ`.

## Main results

* `Cslib.Combinatorics.Additive.logb_card_lt_kelleyMeka_of_threeAPFree`:
  `log₂(M ^ n) < 2 ^ 117 * (log₂(2 * M ^ n / |A|)) ^ 9` for nonempty `ThreeAPFree A`.
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree_pi`:
  `|A| ≤ 2 * M ^ n * 2 ^ (-(2 ^ (-13) * (log₂(M ^ n)) ^ (1 / 9)))`.
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree_zmod`:
  `|A| ≤ 2 * M * 2 ^ (-(2 ^ (-13) * (log₂ M) ^ (1 / 9)))` on `ZMod M` for odd `M`.
* `Cslib.Combinatorics.Additive.card_le_kelleyMeka_of_threeAPFree`:
  `|A| ≤ 4 * N * 2 ^ (-(2 ^ (-13) * (log₂ N) ^ (1 / 9)))` for every `A ⊆ Finset.range N`.
* `Cslib.Combinatorics.Additive.rothNumberNat_le_kelleyMeka`:
  `rothNumberNat N ≤ 4 * N * 2 ^ (-(2 ^ (-13) * (log₂ N) ^ (1 / 9)))` for every `N : ℕ`.

## Proof architecture

Building on `Cslib.Combinatorics.Additive.TorusBohr`, `Cslib.Fourier`, `Cslib.BitString`, and
`Finset` Hölder inequalities, the proof proceeds in six stages over `G := Fin n → ZMod M`
(for any `n : ℕ` and odd `M : ℕ`):

1. **Bourgain regular Bohr sets**: symmetry, subadditivity, exact `2`-dilation via `halfG`,
   Dirichlet pigeonhole volume lower bound `|G| · (ρ / 2) ^ d`, `4 ^ d` doubling bound,
   existence of regular scales via minimal finite interval subcovers, and translation symmetric
   difference `|B Δ (B + y)| ≤ 200 d η |B|`.
2. **Three-scale alignment and shift-before-Hölder lifting**: reduces `ThreeAPFree` to either an
   immediate density increment on a regular sub-Bohr set or an `L^{p₁}` lower bound
   `‖f₂ *_{B₂} f₂‖_{L^{p₁}(R₁ × R₂)} > 1 / 2` with zero `L²` radius loss.
3. **Exact local spectral positivity and repaired binomial unbalancing**: proves
   `𝔼_{r, r' ∈ R}[(g ∘_{B₂} g)(r - r') ^ q] ≥ 0` for all `q : ℕ` (odd and even) and lifts via
   the positive shift `0 < 3 / 56 ≤ 9 / 8 + (f₂ ∘ f₂)(z) ≤ (a₂ ∘ a₂)(z) + 1 / 4` and Minkowski
   to `‖a₂ ∘_{B₂} a₂‖_{L^{p₂}(R × R)} > 17 / 16` at `p₂ = 8 p₁`.
4. **Local dependent random choice (sifting)**: finds dense `S ⊆ R` with
   `> 127 / 128` of pairs `(s, s') ∈ S²` landing in the heavy set `{z : (a₂ ∘ a₂)(z) > 33 / 32}`.
5. **Sub-Gaussian Khintchine and `k₂`-fold local Croot–Sisask almost-periodicity**: extracts
   `T₀ ⊆ R'` and `z₀ ∈ G` with `𝔼_{t, t' ∈ T₀^{k₂}}[(a₂ ∘ a₂)(z₀ + ∑ t - ∑ t')] > 1 + 1 / 128`.
6. **Smoothed Riesz-product local Chang and Bohr density increment**: convolves
   `W := μ_{R⁺} *_G μ_{B₁}^{(2 q)}` to eliminate all `2 ^ d` and factorial losses, bounds maximal
   `θ`-dissociated subsets of the large spectrum `Δ` via `log (1 + u) ≥ u - u ^ 2` on
   `[-1 / 4, 1 / 4]`, and extracts a `(1 + 2 ^ (-22))`-factor density increment on a regular Bohr
   set of rank `d + O(L ^ 6)` and log-radius drop `O(L)`, iterating to the `2 ^ 117 · L₀ ^ 9`
   threshold.

## Scope and complementary regimes

* **Explicit constants and self-contained proof:** The closed-form constants `2 ^ 117`
  (`= (2 ^ 13) ^ 9`) and `2 ^ (-13)`, plus the smoothed Riesz-product local Chang step, are
  derived directly over Mathlib and `Cslib.Fourier`.
* **Complementary regime vs. polynomial-method cap-set bounds:** For a fixed small odd prime `p`
  and large dimension `n`, the Ellenberg–Gijswijt slice-rank cap-set bound `O(((23 / 25) p) ^ n)`
  is exponentially stronger than any quasipolynomial bound. Conversely, at `n = 1` (`ZMod p`),
  cap-set bounds are vacuous (`> p`), whereas `card_le_kelleyMeka_of_threeAPFree_zmod` is
  strictly `< M` for `log₂ M ≥ 2 ^ 126`, applies uniformly to composite odd `M`, and yields
  `rothNumberNat N < N` for `log₂ N ≥ 2 ^ 135` (matching Behrend's `N · 2 ^ (-O((log₂ N) ^ (1/2)))`
  up to the exponent `1 / 9` vs. `1 / 2`).

## References

* Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, FOCS 2023 (arXiv:2302.05537).
* T. F. Bloom and O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023 (arXiv:2309.02353).
* T. Sanders, *On Roth's theorem on progressions*, Annals of Mathematics 174 (2011).
* J. Bourgain, *On triples in arithmetic progression*, GAFA 9 (1999).
-/

namespace Cslib.Combinatorics.Additive

namespace KelleyMekaInternal

open Finset Real TorusBohr
open scoped BigOperators

/-! ### Section 0: Analytic, Combinatorial, and `Lᵖ` Helpers -/

lemma nonempty_of_div_card_pos {α : Type*} {A B : Finset α}
    (h : 0 < (A.card : ℝ) / (B.card : ℝ)) : A.Nonempty :=
  card_pos.mp (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)

lemma logb_two_lt_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x < x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hhalf : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlogx : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [Real.log_div hx.ne' (by norm_num)]
    ring
  rw [Real.logb, div_lt_iff₀ hlog2_pos]
  nlinarith only [hlog2_gt, hlog2_lt, hhalf, hlogx, hx]

lemma logb_div_eq_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.logb 2 (a / c) = Real.logb 2 (a / b) + Real.logb 2 (b / c) := by
  rw [← Real.logb_mul (div_pos ha hb).ne' (div_pos hb hc).ne', div_mul_div_cancel₀ hb.ne']

lemma eight_pow_le_choose_eight_mul (m : ℕ) : 8 ^ m ≤ (8 * m).choose m := by
  have hfact_pos : 0 < m.factorial := Nat.factorial_pos m
  refine Nat.le_of_mul_le_mul_right ?_ hfact_pos
  rw [mul_comm ((8 * m).choose m), ← Nat.descFactorial_eq_factorial_mul_choose]
  rw [Nat.descFactorial_eq_prod_range]
  have hprod : 8 ^ m * m.factorial = ∏ i ∈ range m, (8 * (m - i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_range]
    congr 1
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  rw [hprod]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => ?_
  have hi' : i < m := mem_range.mp hi
  omega

lemma rpow_inv_mul_holder {α p q : ℝ} (hα : 0 < α) (hpq : p.HolderConjugate q) :
    (α⁻¹ ^ q * α) ^ (1 / q) = (1 / α) ^ (1 / p) := by
  have hq : 0 < q := hpq.symm.pos
  have hinv_nn : (0 : ℝ) ≤ α⁻¹ := inv_nonneg.mpr hα.le
  rw [Real.mul_rpow (Real.rpow_nonneg hinv_nn q) hα.le,
    ← Real.rpow_mul hinv_nn, mul_one_div_cancel hq.ne', Real.rpow_one]
  have h1 : α⁻¹ = α ^ (-1 : ℝ) := (Real.rpow_neg_one α).symm
  have hconj : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have hexp : (-1 : ℝ) + 1 / q = -(1 / p) := by linarith
  calc
    α⁻¹ * α ^ (1 / q) = α ^ (-1 : ℝ) * α ^ (1 / q) := by rw [h1]
    _ = α ^ ((-1 : ℝ) + 1 / q) := (Real.rpow_add hα (-1) (1 / q)).symm
    _ = α ^ (-(1 / p)) := by rw [hexp]
    _ = (α ^ (-1 : ℝ)) ^ (1 / p) := by rw [← Real.rpow_mul hα.le]; ring_nf
    _ = (1 / α) ^ (1 / p) := by rw [← h1, ← one_div]

lemma rpow_one_div_le_sqrt_two {α : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1) :
    let p : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α))
    2 ≤ p ∧ (1 / α) ^ (1 / (p : ℝ)) ≤ Real.sqrt 2 := by
  dsimp only
  set p : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α))
  have hp_ge2 : 2 ≤ p := by
    have h2div : (2 : ℝ) ≤ 2 / α := by rw [le_div_iff₀ hα_pos]; linarith
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (2 / α) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2div
    have hceil1 : 1 ≤ Nat.ceil (Real.logb 2 (2 / α)) := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle := Nat.le_ceil (Real.logb 2 (2 / α))
      rw [h0, Nat.cast_zero] at hle
      linarith)
    omega
  refine ⟨hp_ge2, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.sqrt_eq_rpow]
  have hα_ge : 1 / α ≤ (2 : ℝ) ^ ((p : ℝ) / 2) := by
    have hceil : Real.logb 2 (2 / α) ≤ (Nat.ceil (Real.logb 2 (2 / α)) : ℝ) := Nat.le_ceil _
    have hphalf : (p : ℝ) / 2 = (Nat.ceil (Real.logb 2 (2 / α)) : ℝ) := by
      dsimp only [p]; push_cast; ring
    rw [hphalf]
    have h2div : 2 / α ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 / α)) : ℝ) := by
      have h1 : 2 / α = (2 : ℝ) ^ Real.logb 2 (2 / α) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      conv_lhs => rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    have h12 : 1 / α ≤ 2 / α := by rw [div_le_div_iff₀ hα_pos hα_pos]; linarith
    exact h12.trans h2div
  calc
    (1 / α) ^ (1 / (p : ℝ))
      ≤ ((2 : ℝ) ^ ((p : ℝ) / 2)) ^ (1 / (p : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hα_ge (by positivity)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        rw [div_mul_div_comm, mul_one, mul_comm 2 (p : ℝ), div_mul_eq_div_div, div_self hp_pos.ne']

lemma minkowski_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    ((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i + g i| ^ p) ^ (1 / p) ≤
      ((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p) ^ (1 / p) +
        ((1 / (s.card : ℝ)) * ∑ i ∈ s, |g i| ^ p) ^ (1 / p) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hlp := Real.Lp_add_le s f g hp
  have hc_nn : (0 : ℝ) ≤ 1 / (s.card : ℝ) := by positivity
  have h1 : 0 ≤ ∑ i ∈ s, |f i + g i| ^ p := sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ i ∈ s, |f i| ^ p := sum_nonneg fun _ _ => by positivity
  have h3 : 0 ≤ ∑ i ∈ s, |g i| ^ p := sum_nonneg fun _ _ => by positivity
  rw [Real.mul_rpow hc_nn h1, Real.mul_rpow hc_nn h2, Real.mul_rpow hc_nn h3, ← mul_add]
  exact mul_le_mul_of_nonneg_left hlp (by positivity)

lemma jensen_pow_avg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (p : ℕ) :
    |((1 / (s.card : ℝ)) * ∑ i ∈ s, f i)| ^ p ≤
      (1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ p := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have habs : |((1 / (s.card : ℝ)) * ∑ i ∈ s, f i)| ≤
      (1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (s.card : ℝ))]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs f s) (by positivity)
  have hj := Real.pow_arith_mean_le_arith_mean_pow s (fun _ => 1 / (s.card : ℝ))
    (fun i => |f i|) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hcard.ne'])
    (fun _ _ => abs_nonneg _) p
  rw [← mul_sum, ← mul_sum] at hj
  exact (pow_le_pow_left₀ (abs_nonneg _) habs p).trans hj

/-- Rewrite `Finset.expect` as `(1 / s.card) * ∑` without triggering `one_div` simp loops. -/
lemma expect_eq_one_div_card_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Finset.expect s f = (1 / (s.card : ℝ)) * ∑ i ∈ s, f i := by
  rw [Finset.expect_eq_sum_div_card, one_div_mul_eq_div]

/-- Lift a strict `L^p` average lower bound `a ^ p < 𝔼[f ^ p]` to `L^q` for `1 ≤ p ≤ q`
via `Finset.expect_rpow_le_rpow_mul_rpow`. -/
lemma power_mean_lift_gt {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {a : ℝ} (ha : 0 ≤ a) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgt : a ^ p < (1 / (s.card : ℝ)) * ∑ i ∈ s, f i ^ p) :
    a ^ q < (1 / (s.card : ℝ)) * ∑ i ∈ s, f i ^ q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ0 : (0 : ℝ) < (p : ℝ) / (q : ℝ) := by positivity
  have hθ1 : (p : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hlt)
  have hhol := Finset.expect_rpow_le_rpow_mul_rpow s hf hθ0 hθ1 hq_pos.le le_rfl
  rw [mul_zero, add_zero, div_mul_cancel₀ _ hq_pos.ne'] at hhol
  simp only [Real.rpow_zero, Finset.expect_const hs, Real.one_rpow, mul_one,
    expect_eq_one_div_card_mul_sum, Real.rpow_natCast] at hhol
  have hr := Real.rpow_lt_rpow (pow_nonneg ha p) (hgt.trans_le hhol)
    (by positivity : (0 : ℝ) < (q : ℝ) / (p : ℝ))
  have hnn : 0 ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, f i ^ q :=
    mul_nonneg (by positivity) (sum_nonneg fun i hi => pow_nonneg (hf i hi) q)
  rw [← Real.rpow_natCast a p, ← Real.rpow_mul ha, mul_div_cancel₀ _ hp_pos.ne', Real.rpow_natCast,
    ← Real.rpow_mul hnn, div_mul_div_cancel₀ hq_pos.ne', div_self hp_pos.ne', Real.rpow_one] at hr
  exact hr

/-- Minkowski shift-removal: if `𝔼[(f + c) ^ p] > (a + c) ^ p` for nonnegative `f, a, c`,
then `𝔼[f ^ p] > a ^ p`. -/
lemma avg_pow_gt_of_add_const_gt {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {p : ℕ} (hp : 1 ≤ p)
    (hgt : (a + c) ^ p < (1 / (s.card : ℝ)) * ∑ i ∈ s, (f i + c) ^ p) :
    a ^ p < (1 / (s.card : ℝ)) * ∑ i ∈ s, f i ^ p := by
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp_ge1
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hmink := minkowski_avg hs f (fun _ => c) hp_ge1
  have hconst_lp :
      ((1 / (s.card : ℝ)) * ∑ _i ∈ s, |c| ^ (p : ℝ)) ^ (1 / (p : ℝ)) = c := by
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hs_pos.ne', one_mul,
      abs_of_nonneg hc, ← Real.rpow_mul hc, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rw [hconst_lp] at hmink
  have hlhs_gt : a + c <
      ((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i + c| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
    have hrew : ∑ i ∈ s, |f i + c| ^ (p : ℝ) = ∑ i ∈ s, (f i + c) ^ p :=
      sum_congr rfl fun i hi => by
        rw [abs_of_nonneg (add_nonneg (hf i hi) hc), Real.rpow_natCast]
    rw [hrew]
    have hr := Real.rpow_lt_rpow (by positivity) hgt (by positivity : (0 : ℝ) < 1 / (p : ℝ))
    rwa [← Real.rpow_natCast (a + c) p, ← Real.rpow_mul (add_nonneg ha hc),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
  have hnorm_gt : a < ((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
    linarith
  have hpow := pow_lt_pow_left₀ hnorm_gt ha (by omega : p ≠ 0)
  have hnn : 0 ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ (p : ℝ) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  rw [← Real.rpow_natCast (((1 / (s.card : ℝ)) * ∑ i ∈ s, |f i| ^ (p : ℝ)) ^ (1 / (p : ℝ))) p,
    ← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  refine hpow.trans_eq ?_
  congr 1
  exact sum_congr rfl fun i hi => by rw [abs_of_nonneg (hf i hi), Real.rpow_natCast]

/-- Pure `log₂` bound for a geometric density chain `(1 / 2) * (y / 2) ^ k ≤ x`. -/
lemma logb_div_le_of_pow_lb {c x y : ℝ} {k : ℕ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hlb : (1 / 2 : ℝ) * (y / 2) ^ k ≤ x) :
    Real.logb 2 (c / x) ≤ Real.logb 2 (2 * c) + (k : ℝ) * Real.logb 2 (2 / y) := by
  have hdiv : c / x ≤ (2 * c) * (2 / y) ^ k := by
    rw [div_le_iff₀ hx]
    have hcan : (y / 2) ^ k * (2 / y) ^ k = 1 := by
      rw [← mul_pow]
      have : (y / 2) * (2 / y) = 1 := by field_simp [hy.ne']
      rw [this, one_pow]
    calc
      c = (2 * c) * (2 / y) ^ k * ((1 / 2 : ℝ) * (y / 2) ^ k) := by
          linear_combination c * hcan.symm
      _ ≤ (2 * c) * (2 / y) ^ k * x := mul_le_mul_of_nonneg_left hlb (by positivity)
  calc
    Real.logb 2 (c / x) ≤ Real.logb 2 ((2 * c) * (2 / y) ^ k) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv
    _ = Real.logb 2 (2 * c) + (k : ℝ) * Real.logb 2 (2 / y) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]

/-- Ratio upper bound `a / b ≤ 2 * c` from a half-scale lower bound `(1 / c) * a / 2 ≤ b`. -/
lemma div_le_two_mul_of_half_div_le {a b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hlo : (1 / c) * a / 2 ≤ b) : a / b ≤ 2 * c := by
  rw [div_le_iff₀ hb]
  have h1 : a = (2 * c) * ((1 / c) * a / 2) := by
    field_simp [hc.ne']
  rw [h1]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

/-! ### Section 1: Group Structure, Torus Norm, Characters, and Fourier Analysis -/

def halfMod (M : ℕ) : ZMod M := (((M + 1) / 2 : ℕ) : ZMod M)

lemma two_mul_halfMod {M : ℕ} (hodd : Odd M) : (2 : ZMod M) * halfMod M = 1 := by
  obtain ⟨k, rfl⟩ := hodd
  dsimp only [halfMod]
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  have hcast : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by
    push_cast
    ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

def halfG {n M : ℕ} (x : Vec n M) : Vec n M := fun i => halfMod M * x i

def twiceG {n M : ℕ} (x : Vec n M) : Vec n M := x + x

lemma halfG_twiceG {n M : ℕ} (hodd : Odd M) (x : Vec n M) : halfG (twiceG x) = x := by
  ext i
  simp only [halfG, twiceG, Pi.add_apply]
  have h2 : x i + x i = 2 * x i := (two_mul (x i)).symm
  rw [h2, ← mul_assoc, mul_comm (halfMod M) 2, two_mul_halfMod hodd, one_mul]

lemma twiceG_halfG {n M : ℕ} (hodd : Odd M) (x : Vec n M) : twiceG (halfG x) = x := by
  ext i
  simp only [halfG, twiceG, Pi.add_apply]
  have h2 : halfMod M * x i + halfMod M * x i = (2 * halfMod M) * x i := by ring
  rw [h2, two_mul_halfMod hodd, one_mul]

def twiceEquiv {n M : ℕ} (hodd : Odd M) : Vec n M ≃ Vec n M where
  toFun := twiceG
  invFun := halfG
  left_inv := halfG_twiceG hodd
  right_inv := twiceG_halfG hodd

lemma halfG_injective {n M : ℕ} (hodd : Odd M) : Function.Injective (halfG (n := n) (M := M)) :=
  (twiceEquiv hodd).symm.injective

lemma twiceG_injective {n M : ℕ} (hodd : Odd M) : Function.Injective (twiceG (n := n) (M := M)) :=
  (twiceEquiv hodd).injective

lemma innerG_halfG_left {n M : ℕ} (γ x : Vec n M) :
    innerG (halfG γ) x = innerG γ (halfG x) := by
  simp only [innerG, halfG]
  refine sum_congr rfl fun i _ => by ring

lemma innerG_halfG_twiceG {n M : ℕ} (hodd : Odd M) (γ x : Vec n M) :
    innerG (halfG γ) (twiceG x) = innerG γ x := by
  rw [innerG_halfG_left, halfG_twiceG hodd]

lemma norm_one_sub_stdAddChar_le {M : ℕ} [NeZero M] (a : ZMod M) :
    ‖1 - ZMod.stdAddChar a‖ ≤ 2 * Real.pi * torusNorm a := by
  have ha : a = ((signedRep a : ℤ) : ZMod M) := (intCast_signedRep a).symm
  conv_lhs => rw [ha, ZMod.stdAddChar_coe]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (signedRep a : ℂ) / (M : ℂ) =
        Complex.I * ((2 * Real.pi * (signedRep a : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, norm_sub_rev]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [Real.norm_eq_abs, torusNorm_eq_abs_signedRep, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hMpos]
  ring_nf
  exact le_rfl

/-- Additive character `χ_γ(x) = ZMod.stdAddChar (innerG γ x)` via `Cslib.Fourier.zmodPiChar`. -/
noncomputable abbrev char {n M : ℕ} [NeZero M] (γ x : Vec n M) : ℂ :=
  Cslib.Fourier.zmodPiChar γ x

lemma char_comm {n M : ℕ} [NeZero M] (γ x : Vec n M) : char γ x = char x γ := by
  simp only [char, Cslib.Fourier.zmodPiChar_apply]
  exact congrArg ZMod.stdAddChar (innerG_comm γ x)

lemma char_zero_right {n M : ℕ} [NeZero M] (γ : Vec n M) : char γ 0 = 1 :=
  (Cslib.Fourier.zmodPiChar γ).map_zero_eq_one

lemma char_zero_left {n M : ℕ} [NeZero M] (x : Vec n M) : char 0 x = 1 := by
  rw [char_comm, char_zero_right]

lemma char_add_right {n M : ℕ} [NeZero M] (γ x y : Vec n M) :
    char γ (x + y) = char γ x * char γ y :=
  (Cslib.Fourier.zmodPiChar γ).map_add_eq_mul x y

lemma char_add_left {n M : ℕ} [NeZero M] (γ δ x : Vec n M) :
    char (γ + δ) x = char γ x * char δ x :=
  Cslib.Fourier.zmodPiChar_add_left γ δ x

lemma char_neg_right {n M : ℕ} [NeZero M] (γ x : Vec n M) :
    char γ (-x) = starRingEnd ℂ (char γ x) :=
  (Cslib.Fourier.zmodPiChar γ).map_neg_eq_conj x

lemma char_neg_left {n M : ℕ} [NeZero M] (γ x : Vec n M) :
    char (-γ) x = starRingEnd ℂ (char γ x) :=
  Cslib.Fourier.zmodPiChar_neg_left γ x

lemma char_sub_right {n M : ℕ} [NeZero M] (γ x y : Vec n M) :
    char γ (x - y) = char γ x * starRingEnd ℂ (char γ y) := by
  rw [sub_eq_add_neg, char_add_right, char_neg_right]

lemma norm_char {n M : ℕ} [NeZero M] (γ x : Vec n M) : ‖char γ x‖ = 1 :=
  (Cslib.Fourier.zmodPiChar γ).norm_apply x

lemma char_sum_right {n M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι) (f : ι → Vec n M)
    (γ : Vec n M) : char γ (∑ i ∈ s, f i) = ∏ i ∈ s, char γ (f i) :=
  Cslib.ForMathlib.AddChar.map_sum_eq_prod (Cslib.Fourier.zmodPiChar γ) s f

lemma char_sum_left {n M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι) (f : ι → Vec n M)
    (x : Vec n M) : char (∑ i ∈ s, f i) x = ∏ i ∈ s, char (f i) x := by
  rw [char_comm, char_sum_right]
  exact prod_congr rfl fun _ _ => char_comm _ _

/-- Unnormalized Fourier sum `f̂(γ) = |G| · fourierCoeff f (zmodPiChar γ)`. -/
noncomputable def fourier {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) : ℂ :=
  ((M : ℂ) ^ n) *
    Cslib.Fourier.fourierCoeff (fun x => (φ x : ℂ)) (Cslib.Fourier.zmodPiChar γ)

lemma fourier_eq_sum {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier φ γ = ∑ x : Vec n M, (φ x : ℂ) * starRingEnd ℂ (char γ x) := by
  have hM : (M : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [fourier, Cslib.Fourier.fourierCoeff_eq_inv_mul_sum, TorusBohr.card_vec, Nat.cast_pow,
    ← mul_assoc, mul_inv_cancel₀ hM, one_mul]

def convG {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (x : Vec n M) : ℝ :=
  ∑ y : Vec n M, φ y * ψ (x - y)

def corrG {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (z : Vec n M) : ℝ :=
  ∑ y : Vec n M, φ (y + z) * ψ y

noncomputable def indProb {n M : ℕ} (S : Finset (Vec n M)) (x : Vec n M) : ℝ :=
  if x ∈ S then 1 / (S.card : ℝ) else 0

def convPow {n M : ℕ} [NeZero M] (μ : Vec n M → ℝ) : ℕ → (Vec n M → ℝ)
  | 0 => fun x => if x = 0 then 1 else 0
  | k + 1 => convG (convPow μ k) μ

lemma convG_comm {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (x : Vec n M) :
    convG φ ψ x = convG ψ φ x := by
  dsimp only [convG]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
  change φ y * ψ (x - y) = ψ (x - y) * φ (x - (x - y))
  rw [sub_sub_cancel, mul_comm]

lemma convG_nonneg {n M : ℕ} [NeZero M] {φ ψ : Vec n M → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) (x : Vec n M) : 0 ≤ convG φ ψ x :=
  sum_nonneg fun y _ => mul_nonneg (hφ y) (hψ (x - y))

lemma indProb_nonneg {n M : ℕ} (S : Finset (Vec n M)) (x : Vec n M) :
    0 ≤ indProb S x := by
  dsimp only [indProb]
  split_ifs <;> positivity

lemma fourier_add {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (fun x => φ x + ψ x) γ = fourier φ γ + fourier ψ γ := by
  simp_rw [fourier_eq_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => by
    push_cast
    ring

lemma fourier_neg_freq {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier φ (-γ) = starRingEnd ℂ (fourier φ γ) := by
  simp_rw [fourier_eq_sum]
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, char_neg_left, Complex.conj_conj]

lemma fourier_zero {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) :
    fourier φ 0 = ((∑ x : Vec n M, φ x : ℝ) : ℂ) := by
  simp only [fourier_eq_sum, char_zero_left, map_one, mul_one, Complex.ofReal_sum]

lemma fourier_indProb {n M : ℕ} [NeZero M] (S : Finset (Vec n M)) (γ : Vec n M) :
    fourier (indProb S) γ = (1 / (S.card : ℂ)) * ∑ x ∈ S, starRingEnd ℂ (char γ x) := by
  rw [fourier_eq_sum, mul_sum]
  calc
    ∑ x : Vec n M, (indProb S x : ℂ) * starRingEnd ℂ (char γ x)
      = ∑ x : Vec n M, if x ∈ S then (1 / (S.card : ℂ)) * starRingEnd ℂ (char γ x) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          dsimp only [indProb]
          split_ifs <;> simp
    _ = ∑ x ∈ S, (1 / (S.card : ℂ)) * starRingEnd ℂ (char γ x) := by
          simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero]

lemma conj_fourier_indProb {n M : ℕ} [NeZero M] (S : Finset (Vec n M)) (γ : Vec n M) :
    starRingEnd ℂ (fourier (indProb S) γ) = (1 / (S.card : ℂ)) * ∑ x ∈ S, char γ x := by
  rw [fourier_indProb, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
  simp only [Complex.conj_conj]

lemma fourier_translate {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (a γ : Vec n M) :
    fourier (fun x => φ (x + a)) γ = char γ a * fourier φ γ := by
  rw [fourier, fourier, Cslib.Fourier.fourierCoeff_translate (fun x => (φ x : ℂ)) a]
  ring

lemma norm_fourier_le_sum_abs {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) :
    ‖fourier φ γ‖ ≤ ∑ x : Vec n M, |φ x| := by
  rw [fourier_eq_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, norm_char, mul_one]

lemma sum_indProb {n M : ℕ} [NeZero M] {S : Finset (Vec n M)} (hS : S.Nonempty) :
    ∑ x : Vec n M, indProb S x = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp only [indProb, sum_ite, filter_univ_mem, sum_const, nsmul_eq_mul,
    mul_zero, add_zero, mul_one_div_cancel hcard]

lemma norm_fourier_indProb_le_one {n M : ℕ} [NeZero M] {S : Finset (Vec n M)} (hS : S.Nonempty)
    (γ : Vec n M) : ‖fourier (indProb S) γ‖ ≤ 1 := by
  refine (norm_fourier_le_sum_abs _ _).trans ?_
  have hnn : ∀ x : Vec n M, |indProb S x| = indProb S x := fun x =>
    abs_of_nonneg (indProb_nonneg S x)
  simp_rw [hnn]
  rw [sum_indProb hS]

lemma sum_convG {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) :
    ∑ x : Vec n M, convG φ ψ x = (∑ y : Vec n M, φ y) * (∑ z : Vec n M, ψ z) := by
  dsimp only [convG]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)

lemma fourier_convG {n M : ℕ} [NeZero M] (φ ψ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (convG φ ψ) γ = fourier φ γ * fourier ψ γ := by
  simp_rw [fourier_eq_sum]
  dsimp only [convG]
  rw [sum_mul]
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  simp only [Equiv.subRight_apply]
  have hch : starRingEnd ℂ (char γ x) =
      starRingEnd ℂ (char γ y) * starRingEnd ℂ (char γ (x - y)) := by
    have : x = y + (x - y) := by abel
    conv_lhs => rw [this, char_add_right, map_mul]
  rw [hch, Complex.ofReal_mul]
  ring

lemma fourier_convPow {n M : ℕ} [NeZero M] (μ : Vec n M → ℝ) (k : ℕ) (γ : Vec n M) :
    fourier (convPow μ k) γ = (fourier μ γ) ^ k := by
  induction k with
  | zero =>
    rw [convPow, fourier_eq_sum, sum_eq_single 0]
    · simp
    · intro x _ hx
      simp [hx]
    · intro h
      exact (h (mem_univ 0)).elim
  | succ k ih =>
    rw [convPow, fourier_convG, ih, pow_succ]

lemma fourier_corrG_self {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (corrG φ φ) γ = ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [fourier_eq_sum]
  dsimp only [corrG]
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  have h1 :
      ∑ y : Vec n M, ∑ z : Vec n M,
          ((φ (y + z) * φ y : ℝ) : ℂ) * starRingEnd ℂ (char γ z) =
        (∑ u : Vec n M, (φ u : ℂ) * starRingEnd ℂ (char γ u)) *
          (∑ y : Vec n M, (φ y : ℂ) * char γ y) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z => ?_
    change ((φ (y + z) * φ y : ℝ) : ℂ) * starRingEnd ℂ (char γ z) =
      ((φ (y + z) : ℂ) * starRingEnd ℂ (char γ (y + z))) * ((φ y : ℂ) * char γ y)
    have hch : starRingEnd ℂ (char γ z) =
        starRingEnd ℂ (char γ (y + z)) * char γ y := by
      have hmul1 : char γ y * starRingEnd ℂ (char γ y) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_char, one_pow, Complex.ofReal_one]
      rw [char_add_right, map_mul]
      linear_combination (starRingEnd ℂ (char γ z)) * hmul1.symm
    rw [hch, Complex.ofReal_mul]
    ring
  rw [h1]
  have h2 : ∑ y : Vec n M, (φ y : ℂ) * char γ y =
      starRingEnd ℂ (∑ y : Vec n M, (φ y : ℂ) * starRingEnd ℂ (char γ y)) := by
    rw [map_sum]
    refine sum_congr rfl fun y _ => by rw [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rw [h2, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma fourier_inversion {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) (w : Vec n M) :
    (φ w : ℂ) = (1 / ((M : ℂ) ^ n)) * ∑ γ : Vec n M, fourier φ γ * char γ w := by
  have hM : (M : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne M))
  simp_rw [fourier, mul_assoc, ← mul_sum]
  rw [← mul_assoc, one_div_mul_cancel hM, one_mul]
  exact (Cslib.Fourier.sum_fourierCoeff_mul_zmodPiChar (fun x => (φ x : ℂ)) w).symm

lemma parseval {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ) :
    ∑ x : Vec n M, (φ x) ^ 2 =
      (1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  have hp := Cslib.Fourier.sum_norm_sq_fourierCoeff_zmodPiChar (fun x => (φ x : ℂ))
  rw [Fintype.expect_eq_sum_div_card, TorusBohr.card_vec, Nat.cast_pow, eq_div_iff hM.ne'] at hp
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
  rw [← hp, sum_mul, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  rw [fourier, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  field_simp [hM.ne']

lemma piFinset_const_card_and_nonempty {α : Type*} (K : ℕ)
    {S : Finset α} (hS : S.Nonempty) {P : Finset (Fin K → α)}
    (hP : P = Fintype.piFinset (fun _ : Fin K => S)) :
    (P.card : ℝ) = (S.card : ℝ) ^ K ∧ P.Nonempty := by
  subst hP
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  · obtain ⟨s₀, hs₀⟩ := hS
    exact ⟨fun _ => s₀, Fintype.mem_piFinset.mpr fun _ => hs₀⟩

lemma max_one_card_bounds {α : Type*} (Γ : Finset α) :
    1 ≤ max (1 : ℝ) (Γ.card : ℝ) ∧ (Γ.card : ℝ) ≤ max (1 : ℝ) (Γ.card : ℝ) ∧
      0 < max (1 : ℝ) (Γ.card : ℝ) :=
  ⟨le_max_left 1 _, le_max_right 1 _, lt_of_lt_of_le zero_lt_one (le_max_left 1 _)⟩

lemma subset_density_le_one {α : Type*} {A B : Finset α}
    (hAB : A ⊆ B) (hB : B.Nonempty) : (A.card : ℝ) / (B.card : ℝ) ≤ 1 := by
  rw [div_le_one (Nat.cast_pos.mpr hB.card_pos)]
  exact_mod_cast card_le_card hAB

lemma scaled_sq_div_200_le_inv_100 {c α D : ℝ} (hc : c ≤ 2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 < D) : c * α ^ 2 / (200 * D) ≤ 1 / (100 * D) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hαsq : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
  have hca : c * α ^ 2 ≤ 2 :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg α)).trans (by linarith only [hαsq])
  nlinarith only [hca, hD]

lemma mul_200_card_div_le {d D x : ℝ} (hd : d ≤ D) (hD : 0 < D) (hx : 0 ≤ x) :
    200 * d * (x / (200 * D)) ≤ x := by
  have h1 : 200 * d * (x / (200 * D)) = (d / D) * x := by field_simp [hD.ne']
  rw [h1]
  exact (mul_le_mul_of_nonneg_right ((div_le_one hD).mpr hd) hx).trans_eq (one_mul x)

lemma seven_eighths_lt_of_one_sub_pow21 {α x : ℝ} (hα : 0 < α)
    (hx : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < x) : (7 / 8 : ℝ) * α < x :=
  (mul_lt_mul_of_pos_right (by norm_num : (7 / 8 : ℝ) < 1 - (2 : ℝ) ^ (-21 : ℤ)) hα).trans hx

lemma logb_one_div_eq_add_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logb 2 (1 / b) = Real.logb 2 (1 / a) + Real.logb 2 (a / b) := by
  rw [← Real.logb_mul (by positivity) (by positivity)]
  congr 1
  field_simp [ha.ne', hb.ne']

lemma plancherel_kfold_corr {n M : ℕ} [NeZero M] (φ : Vec n M → ℝ)
    {T : Finset (Vec n M)} (hT : T.Nonempty) (k : ℕ) (z₀ : Vec n M) :
    (1 / ((T.card : ℝ) ^ k * (T.card : ℝ) ^ k)) *
        ∑ t ∈ Fintype.piFinset (fun _ : Fin k => T),
          ∑ t' ∈ Fintype.piFinset (fun _ : Fin k => T),
            corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) ≤
      (1 / ((M : ℝ) ^ n)) *
        ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) := by
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  let piT := Fintype.piFinset (fun _ : Fin k => T)
  have hpiT_sum : ∀ γ : Vec n M,
      (1 / ((T.card : ℂ) ^ k)) * ∑ t ∈ piT, char γ (∑ i : Fin k, t i) =
        (starRingEnd ℂ (fourier (indProb T) γ)) ^ k := by
    intro γ
    have h1 : ∑ t ∈ piT, char γ (∑ i : Fin k, t i) =
        (∑ x ∈ T, char γ x) ^ k := by
      calc
        ∑ t ∈ piT, char γ (∑ i : Fin k, t i)
          = ∑ t ∈ piT, ∏ i : Fin k, char γ (t i) :=
              sum_congr rfl fun t _ => char_sum_right _ _ _
        _ = ∏ _i : Fin k, ∑ x ∈ T, char γ x :=
              (Finset.prod_univ_sum (fun _ : Fin k => T) (fun _ x => char γ x)).symm
        _ = (∑ x ∈ T, char γ x) ^ k := by
              rw [prod_const, card_univ, Fintype.card_fin]
    rw [h1, conj_fourier_indProb T γ, mul_pow, one_div_pow]
  have hpiT_sum_conj : ∀ γ : Vec n M,
      (1 / ((T.card : ℂ) ^ k)) * ∑ t' ∈ piT, starRingEnd ℂ (char γ (∑ i : Fin k, t' i)) =
        (fourier (indProb T) γ) ^ k := by
    intro γ
    have h := congrArg (starRingEnd ℂ) (hpiT_sum γ)
    simp only [map_mul, map_div₀, map_one, map_pow, Complex.conj_natCast, map_sum,
      Complex.conj_conj] at h
    exact h
  have hC :
      (((1 / ((T.card : ℝ) ^ k * (T.card : ℝ) ^ k)) *
          ∑ t ∈ piT, ∑ t' ∈ piT,
            corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) : ℝ) : ℂ) =
        (1 / ((M : ℂ) ^ n)) *
          ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
            ((‖fourier (indProb T) γ‖ ^ (2 * k) : ℝ) : ℂ) * char γ z₀ := by
    have hstep :
        (((1 / ((T.card : ℝ) ^ k * (T.card : ℝ) ^ k)) *
            ∑ t ∈ piT, ∑ t' ∈ piT,
              corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i) : ℝ) : ℂ) =
          (1 / ((M : ℂ) ^ n)) *
            ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) * char γ z₀ *
              (((1 / ((T.card : ℂ) ^ k)) * ∑ t ∈ piT, char γ (∑ i : Fin k, t i)) *
                ((1 / ((T.card : ℂ) ^ k)) *
                  ∑ t' ∈ piT, starRingEnd ℂ (char γ (∑ i : Fin k, t' i)))) := by
      push_cast
      simp_rw [fourier_inversion, fourier_corrG_self, char_sub_right, char_add_right]
      push_cast
      sum_ring
    rw [hstep]
    congr 1
    refine sum_congr rfl fun γ _ => ?_
    rw [hpiT_sum, hpiT_sum_conj, ← mul_pow, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast
    ring
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hrhs_re :
      ((1 / ((M : ℂ) ^ n)) *
          ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
            ((‖fourier (indProb T) γ‖ ^ (2 * k) : ℝ) : ℂ) * char γ z₀).re =
        (1 / ((M : ℝ) ^ n)) *
          ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) *
            (char γ z₀).re := by
    have hcoef : (1 / ((M : ℂ) ^ n)) = (((1 / ((M : ℝ) ^ n)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcoef, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine sum_congr rfl fun γ _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_assoc]
  rw [hrhs_re]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => ?_) (by positivity)
  have hcre : (char γ z₀).re ≤ 1 := by
    calc
      (char γ z₀).re ≤ ‖char γ z₀‖ := Complex.re_le_norm _
      _ = 1 := norm_char _ _
  have hnn : 0 ≤ ‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) := by positivity
  exact (mul_le_mul_of_nonneg_left hcre hnn).trans_eq (mul_one _)

/-! ### Section 2: Lemma 2.1 — Bourgain Regular Bohr Sets, `2`-Dilation, & Volume Bounds -/

lemma image_twiceG_bohr {n M : ℕ} [NeZero M] (hodd : Odd M) (Γ : Finset (Vec n M)) (ρ : ℝ) :
    (bohr Γ ρ).image twiceG = bohr (Γ.image halfG) ρ := by
  ext y
  simp only [mem_image, mem_bohr]
  constructor
  · rintro ⟨x, hx, rfl⟩ δ ⟨γ, hγ, rfl⟩
    rw [innerG_halfG_twiceG hodd]
    exact hx γ hγ
  · intro hy
    refine ⟨halfG y, ?_, twiceG_halfG hodd y⟩
    intro γ hγ
    have := hy (halfG γ) ⟨γ, hγ, rfl⟩
    rwa [innerG_halfG_left] at this

lemma card_bohr_image_halfG {n M : ℕ} [NeZero M] (hodd : Odd M)
    (Γ : Finset (Vec n M)) (ρ : ℝ) :
    (bohr (Γ.image halfG) ρ).card = (bohr Γ ρ).card := by
  rw [← image_twiceG_bohr hodd, card_image_of_injective _ (twiceG_injective hodd)]

lemma isRegularBohr_image_halfG {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ : ℝ} (hreg : IsRegularBohr Γ ρ) :
    IsRegularBohr (Γ.image halfG) ρ := by
  have hcard : (Γ.image halfG).card = Γ.card := card_image_of_injective _ (halfG_injective hodd)
  obtain ⟨hρ0, hρ1, hreg'⟩ := hreg
  refine ⟨hρ0, hρ1, fun κ hκ => ?_⟩
  rw [hcard] at hκ ⊢
  rw [card_bohr_image_halfG hodd, card_bohr_image_halfG hodd]
  exact hreg' κ hκ

/-! ### Section 3: Lemma 2.2 — Three-Scale Alignment & Shift-Before-Hölder Lifting -/

noncomputable def corrB {n M : ℕ} [NeZero M] (B : Finset (Vec n M))
    (g h : Vec n M → ℝ) (z : Vec n M) : ℝ :=
  (1 / (B.card : ℝ)) * corrG g h z

noncomputable def convB {n M : ℕ} [NeZero M] (B : Finset (Vec n M))
    (g h : Vec n M → ℝ) (w : Vec n M) : ℝ :=
  (1 / (B.card : ℝ)) * convG g h w

lemma corrB_scaled_indSet_nonneg {n M : ℕ} [NeZero M] {B A : Finset (Vec n M)} {α : ℝ}
    (hα : 0 ≤ α) (z : Vec n M) :
    0 ≤ corrB B (fun x => α⁻¹ * indSet A x) (fun x => α⁻¹ * indSet A x) z :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _))
      (mul_nonneg (by positivity) (indSet_nonneg _ _)))

lemma convB_comm {n M : ℕ} [NeZero M] (B : Finset (Vec n M)) (f g : Vec n M → ℝ) (w : Vec n M) :
    convB B f g w = convB B g f w := by
  dsimp only [convB]
  rw [convG_comm]

lemma convB_bohr_eq_corrB {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ : ℝ}
    (g : Vec n M → ℝ) (w : Vec n M) :
    convB (bohr Γ ρ) g (indSet (bohr Γ ρ)) w = corrB (bohr Γ ρ) g (indSet (bohr Γ ρ)) w := by
  dsimp only [convB, corrB, convG, corrG]
  congr 1
  calc
    ∑ y : Vec n M, g y * indSet (bohr Γ ρ) (w - y)
      = ∑ y : Vec n M, g y * indSet (bohr Γ ρ) (y - w) := by
          refine sum_congr rfl fun y _ => ?_
          congr 1
          dsimp only [indSet]
          have hiff : w - y ∈ bohr Γ ρ ↔ y - w ∈ bohr Γ ρ := by
            constructor <;> (intro h; have := neg_mem_bohr h; rwa [neg_sub] at this)
          simp [hiff]
    _ = ∑ u : Vec n M, g (u + w) * indSet (bohr Γ ρ) u := by
          refine Fintype.sum_equiv (Equiv.subRight w) _ _ fun y => ?_
          change g y * indSet (bohr Γ ρ) (y - w) = g ((y - w) + w) * indSet (bohr Γ ρ) (y - w)
          rw [sub_add_cancel]

lemma sum_indSet_mul_subset {n M : ℕ} {A B : Finset (Vec n M)} (hsub : A ⊆ B)
    (f : Vec n M → ℝ) :
    ∑ v ∈ B, indSet A v * f v = ∑ v ∈ A, f v := by
  calc
    ∑ v ∈ B, indSet A v * f v = ∑ v ∈ B, if v ∈ A then f v else 0 := by
        refine sum_congr rfl fun v _ => ?_
        dsimp only [indSet]
        split_ifs <;> ring
    _ = ∑ v ∈ A, f v := by
        rw [sum_ite, filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const_zero, add_zero]

/-- `L^q` average norm bound `≤ √2` for a scaled indicator `α⁻¹ * indSet A (g x)` when
`p = 2 * ⌈log₂(2 / α)⌉`, `p.HolderConjugate q`, and `(1 / |S|) ∑_{x ∈ S} 1_A(g x) ≤ α`. -/
lemma lp_norm_scaled_indSet_le_sqrt_two {n M : ℕ} {ι : Type*} {S : Finset ι}
    {A : Finset (Vec n M)} {g : ι → Vec n M} {α q : ℝ}
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hpq : (((2 * Nat.ceil (Real.logb 2 (2 / α)) : ℕ) : ℝ)).HolderConjugate q)
    (havg : (1 / (S.card : ℝ)) * ∑ x ∈ S, indSet A (g x) ≤ α) :
    ((1 / (S.card : ℝ)) * ∑ x ∈ S, (α⁻¹ * indSet A (g x)) ^ q) ^ (1 / q) ≤ Real.sqrt 2 := by
  have hq_pos : 0 < q := hpq.symm.pos
  have hsum_eq : ∑ x ∈ S, (α⁻¹ * indSet A (g x)) ^ q =
      (α⁻¹) ^ q * ∑ x ∈ S, indSet A (g x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Real.mul_rpow (by positivity) (indSet_nonneg _ _)]
    congr 1
    dsimp only [indSet]
    split_ifs
    · exact Real.one_rpow q
    · exact Real.zero_rpow hq_pos.ne'
  have hsum_le : (1 / (S.card : ℝ)) * ∑ x ∈ S, (α⁻¹ * indSet A (g x)) ^ q ≤ (α⁻¹) ^ q * α := by
    rw [hsum_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left havg (by positivity)
  have hpow_le := Real.rpow_le_rpow
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Real.rpow_nonneg
      (mul_nonneg (by positivity) (indSet_nonneg _ _)) q)) hsum_le
    (by positivity : (0 : ℝ) ≤ 1 / q)
  refine hpow_le.trans ?_
  rw [rpow_inv_mul_holder hα_pos hpq]
  exact (rpow_one_div_le_sqrt_two hα_pos hα_le1).right

lemma threeAPFree_image_sub {n M : ℕ} {A : Finset (Vec n M)}
    (hfree : ThreeAPFree (A : Set (Vec n M))) (x₀ : Vec n M) :
    ThreeAPFree ((A.image (· - x₀) : Finset (Vec n M)) : Set (Vec n M)) := by
  convert hfree.vadd_set (a := -x₀) using 1
  ext y
  simp only [mem_coe, mem_image, Set.mem_vadd_set, vadd_eq_add, sub_eq_neg_add]

lemma card_inter_image_add_eq {n M : ℕ} (A B : Finset (Vec n M)) (x₀ : Vec n M) :
    (A.image (· - x₀) ∩ B).card = (A ∩ B.image (· + x₀)).card := by
  classical
  refine Finset.card_bij (fun y _ => y + x₀) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
    obtain ⟨a, haA, rfl⟩ := mem_image.mp hyA
    rw [sub_add_cancel]
    exact mem_inter.mpr ⟨haA, mem_image.mpr ⟨a - x₀, hyB, sub_add_cancel a x₀⟩⟩
  · intro y₁ _ y₂ _ h
    exact add_right_cancel h
  · intro z hz
    obtain ⟨hzA, hzB⟩ := mem_inter.mp hz
    obtain ⟨u, huB, rfl⟩ := mem_image.mp hzB
    refine ⟨u, mem_inter.mpr ⟨mem_image.mpr ⟨u + x₀, hzA, add_sub_cancel_right u x₀⟩, huB⟩, rfl⟩

/-- For a regular Bohr set `B = bohr Γ ρ` and `z ∈ bohr Γ (η * ρ)`, the self-correlation
`(1_B ∘_B 1_B)(z)` is at least `1 - 200 * |Γ| * η`. -/
lemma corrB_ind_ge {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ))) {z : Vec n M} (hz : z ∈ bohr Γ (η * ρ)) :
    1 - 200 * (Γ.card : ℝ) * η ≤
      corrB (bohr Γ ρ) (indSet (bohr Γ ρ)) (indSet (bohr Γ ρ)) z := by
  classical
  let B := bohr Γ ρ
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hreg.left.le).card_pos
  have hcorr : corrG (indSet B) (indSet B) z =
      (B.card : ℝ) - ((B.filter fun y => y + z ∉ B).card : ℝ) := by
    have hsum1 : corrG (indSet B) (indSet B) z = ((B.filter fun y => y + z ∈ B).card : ℝ) := by
      dsimp only [corrG, indSet]
      calc
        ∑ y : Vec n M, (if y + z ∈ B then (1 : ℝ) else 0) * (if y ∈ B then 1 else 0)
          = ∑ y : Vec n M, if y ∈ B ∧ y + z ∈ B then (1 : ℝ) else 0 := by
              refine sum_congr rfl fun y _ => ?_
              by_cases h1 : y + z ∈ B <;> by_cases h2 : y ∈ B <;> simp [h1, h2]
        _ = ((B.filter fun y => y + z ∈ B).card : ℝ) := by
              simp only [sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
              exact_mod_cast (show (univ.filter fun y => y ∈ B ∧ y + z ∈ B).card =
                  (B.filter fun y => y + z ∈ B).card by congr 1; ext y; simp [mem_filter])
    have hpart_r : ((B.filter fun y => y + z ∈ B).card : ℝ) +
        ((B.filter fun y => y + z ∉ B).card : ℝ) = (B.card : ℝ) := by
      exact_mod_cast B.card_filter_add_card_filter_not (fun y => y + z ∈ B)
    linarith
  have hbad : ((B.filter fun y => y + z ∉ B).card : ℝ) ≤
      200 * (Γ.card : ℝ) * η * (B.card : ℝ) := by
    have hnegz : -z ∈ bohr Γ (η * ρ) := neg_mem_bohr hz
    have heq : (B.filter fun y => y + z ∉ B) = (B.filter fun y => y - (-z) ∉ B) := by
      congr 1; ext y; rw [sub_neg_eq_add]
    rw [heq]
    exact card_bohr_sdiff_shift_le hreg hη0 hη1 hnegz
  dsimp only [corrB]
  rw [hcorr]
  have hdiv : 1 - 200 * (Γ.card : ℝ) * η =
      (1 / (B.card : ℝ)) * ((B.card : ℝ) - 200 * (Γ.card : ℝ) * η * (B.card : ℝ)) := by
    field_simp [hB_pos.ne']
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- For a regular Bohr set `B = bohr Γ ρ`, `z ∈ bohr Γ (η * ρ)`, and a zero-sum function `f`
supported on `B` with `|f| ≤ C`, both cross-correlations `(f ∘_B 1_B)(z)` and `(1_B ∘_B f)(z)`
are bounded by `C * (200 * |Γ| * η)`. -/
lemma abs_corrB_bal_ind_le {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ η C : ℝ}
    (hreg : IsRegularBohr Γ ρ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ))) {z : Vec n M} (hz : z ∈ bohr Γ (η * ρ))
    {f : Vec n M → ℝ} (hsupp : ∀ x, x ∉ bohr Γ ρ → f x = 0)
    (hzero : ∑ x : Vec n M, f x = 0) (hbdd : ∀ x, |f x| ≤ C) :
    |corrB (bohr Γ ρ) f (indSet (bohr Γ ρ)) z| ≤ C * (200 * (Γ.card : ℝ) * η) ∧
    |corrB (bohr Γ ρ) (indSet (bohr Γ ρ)) f z| ≤ C * (200 * (Γ.card : ℝ) * η) := by
  classical
  let B := bohr Γ ρ
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hreg.left.le).card_pos
  have hbound : ∀ w : Vec n M, w ∈ bohr Γ (η * ρ) →
      |(1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - w)| ≤
        C * (200 * (Γ.card : ℝ) * η) := by
    intro w hw
    have hrew : ∑ x : Vec n M, f x * indSet B (x - w) =
        ∑ x ∈ B, f x * (indSet B (x - w) - 1) := by
      have h1 : ∑ x : Vec n M, f x * (indSet B (x - w) - 1) =
          ∑ x : Vec n M, f x * indSet B (x - w) := by
        simp_rw [mul_sub, mul_one, sum_sub_distrib, hzero, sub_zero]
      rw [← h1]
      symm
      refine sum_subset (subset_univ B) fun x _ hxB => ?_
      rw [hsupp x hxB, zero_mul]
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B.card : ℝ))]
    have hsum_le : |∑ x ∈ B, f x * (indSet B (x - w) - 1)| ≤
        C * ((B.filter fun x => x - w ∉ B).card : ℝ) := by
      calc
        |∑ x ∈ B, f x * (indSet B (x - w) - 1)|
          ≤ ∑ x ∈ B, |f x * (indSet B (x - w) - 1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ B, C * (if x - w ∉ B then (1 : ℝ) else 0) := by
              refine sum_le_sum fun x _ => ?_
              rw [abs_mul]
              have h2 : |indSet B (x - w) - 1| = if x - w ∉ B then (1 : ℝ) else 0 := by
                dsimp only [indSet]
                by_cases hxw : x - w ∈ B <;> simp [hxw]
              rw [h2]
              exact mul_le_mul_of_nonneg_right (hbdd x) (by split_ifs <;> norm_num)
        _ = C * ((B.filter fun x => x - w ∉ B).card : ℝ) := by
              rw [← mul_sum]
              congr 1
              simp only [sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    calc
      (1 / (B.card : ℝ)) * |∑ x ∈ B, f x * (indSet B (x - w) - 1)|
        ≤ (1 / (B.card : ℝ)) * (C * (200 * (Γ.card : ℝ) * η * (B.card : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left
            (card_bohr_sdiff_shift_le hreg hη0 hη1 hw) ((abs_nonneg (f 0)).trans (hbdd 0))))
            (by positivity)
      _ = C * (200 * (Γ.card : ℝ) * η) := by field_simp [hB_pos.ne']
  constructor
  · have heq : corrB B f (indSet B) z =
        (1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - z) := by
      dsimp only [corrB, corrG]
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun y => ?_
      change f (y + z) * indSet B y = f (y + z) * indSet B ((y + z) - z)
      rw [add_sub_cancel_right]
    rw [heq]
    exact hbound z hz
  · have heq : corrB B (indSet B) f z =
        (1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - (-z)) := by
      dsimp only [corrB, corrG]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [sub_neg_eq_add, mul_comm]
    rw [heq]
    exact hbound (-z) (neg_mem_bohr hz)

lemma bohr_nonempty_and_card_pos {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {B : Finset (Vec n M)} (hB : B = bohr Γ ρ) :
    B.Nonempty ∧ (0 : ℝ) < (B.card : ℝ) := by
  subst hB
  have hne : (bohr Γ ρ).Nonempty := bohr_nonempty Γ hρ
  exact ⟨hne, Nat.cast_pos.mpr hne.card_pos⟩

lemma balanced_ind_props {n M : ℕ} [NeZero M] {A₂ B₂ : Finset (Vec n M)}
    (hsub : A₂ ⊆ B₂) (hB₂ : B₂.Nonempty) {α₂ : ℝ} (hα₂_pos : 0 < α₂)
    (hα₂ : α₂ = (A₂.card : ℝ) / (B₂.card : ℝ)) :
    let f₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
    (∀ x, x ∉ B₂ → f₂ x = 0) ∧ (∑ x : Vec n M, f₂ x = 0) ∧ (∀ x, |f₂ x| ≤ α₂⁻¹) := by
  subst hα₂
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hα₂_le1 : (A₂.card : ℝ) / (B₂.card : ℝ) ≤ 1 := subset_density_le_one hsub hB₂
  refine ⟨fun x hx => ?_, ?_, fun x => ?_⟩
  · have hxA₂ : x ∉ A₂ := fun h => hx (hsub h)
    dsimp only [indSet]; simp [hx, hxA₂]
  · rw [sum_sub_distrib, ← mul_sum, sum_indSet, sum_indSet]
    have hA₂_ne : (A₂.card : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_div] at hα₂_pos; exact lt_irrefl _ hα₂_pos
    field_simp [hB₂_pos.ne', hA₂_ne]
    ring
  · dsimp only [indSet]
    by_cases hxA : x ∈ A₂
    · have hxB : x ∈ B₂ := hsub hxA
      simp only [hxA, hxB, ite_true, mul_one]
      have h1 : (1 : ℝ) ≤ ((A₂.card : ℝ) / (B₂.card : ℝ))⁻¹ := (one_le_inv₀ hα₂_pos).mpr hα₂_le1
      rw [abs_of_nonneg (by linarith)]; linarith
    · by_cases hxB : x ∈ B₂
      · simp only [hxA, hxB, ite_false, ite_true, mul_zero, zero_sub, abs_neg, abs_one]
        exact (one_le_inv₀ hα₂_pos).mpr hα₂_le1
      · simp only [hxA, hxB, ite_false, mul_zero, sub_self, abs_zero]; positivity

lemma abs_convB_balanced_le {n M : ℕ} [NeZero M] {A₂ B₂ : Finset (Vec n M)}
    (hsub : A₂ ⊆ B₂) (hB₂ : B₂.Nonempty) {α₂ : ℝ} (hα₂_pos : 0 < α₂)
    (hα₂ : α₂ = (A₂.card : ℝ) / (B₂.card : ℝ)) (w : Vec n M) :
    let f₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
    |convB B₂ f₂ f₂ w| ≤ 2 * α₂⁻¹ := by
  dsimp only
  set f₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  obtain ⟨_, _, hf₂_bdd⟩ := balanced_ind_props hsub hB₂ hα₂_pos hα₂
  have hf₂_l1 : ∑ x : Vec n M, |f₂ x| ≤ 2 * (B₂.card : ℝ) := by
    calc
      ∑ x : Vec n M, |f₂ x|
        ≤ ∑ x : Vec n M, (α₂⁻¹ * indSet A₂ x + indSet B₂ x) := sum_le_sum fun x _ => by
            have ha : 0 ≤ α₂⁻¹ * indSet A₂ x := mul_nonneg (by positivity) (indSet_nonneg _ _)
            have hb : 0 ≤ indSet B₂ x := indSet_nonneg _ _
            rw [abs_le]; constructor <;> linarith
      _ = 2 * (B₂.card : ℝ) := by
            rw [sum_add_distrib, ← mul_sum, sum_indSet, sum_indSet,
              show (A₂.card : ℝ) = α₂ * (B₂.card : ℝ) by rw [hα₂, div_mul_cancel₀ _ hB₂_pos.ne']]
            field_simp [hα₂_pos.ne']; ring
  dsimp only [convB, convG]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B₂.card : ℝ))]
  calc
    (1 / (B₂.card : ℝ)) * |∑ x : Vec n M, f₂ x * f₂ (w - x)|
      ≤ (1 / (B₂.card : ℝ)) * ((∑ x : Vec n M, |f₂ x|) * α₂⁻¹) := by
          rw [sum_mul]
          refine mul_le_mul_of_nonneg_left
            ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)) (by positivity)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hf₂_bdd _) (abs_nonneg _)
    _ ≤ (1 / (B₂.card : ℝ)) * ((2 * (B₂.card : ℝ)) * α₂⁻¹) := by gcongr
    _ = 2 * α₂⁻¹ := by field_simp [hB₂_pos.ne']

lemma sum_sq_balanced_ind {n M : ℕ} [NeZero M] {A₂ B₂ : Finset (Vec n M)}
    (hsub : A₂ ⊆ B₂) (hB₂ : B₂.Nonempty) {α₂ : ℝ} (hα₂_pos : 0 < α₂)
    (hα₂ : α₂ = (A₂.card : ℝ) / (B₂.card : ℝ)) :
    ∑ x : Vec n M, (α₂⁻¹ * indSet A₂ x - indSet B₂ x) ^ 2 = (B₂.card : ℝ) * (α₂⁻¹ - 1) := by
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hterm : ∀ x : Vec n M, (α₂⁻¹ * indSet A₂ x - indSet B₂ x) ^ 2 =
      (α₂⁻¹ ^ 2 - 2 * α₂⁻¹) * indSet A₂ x + indSet B₂ x := fun x => by
    dsimp only [indSet]
    by_cases hxA : x ∈ A₂
    · simp only [hxA, hsub hxA, ite_true]; ring
    · by_cases hxB : x ∈ B₂ <;> simp only [hxA, hxB, ite_false, ite_true] <;> ring
  rw [sum_congr rfl fun x _ => hterm x, sum_add_distrib, ← mul_sum, sum_indSet, sum_indSet,
    show (A₂.card : ℝ) = α₂ * (B₂.card : ℝ) by rw [hα₂, div_mul_cancel₀ _ hB₂_pos.ne']]
  field_simp [hα₂_pos.ne']
  ring

lemma bohr_image_halfG_subset {n M : ℕ} [NeZero M] (hodd : Odd M)
    (Γ : Finset (Vec n M)) (ρ : ℝ) : bohr (Γ.image halfG) ρ ⊆ bohr Γ (2 * ρ) := by
  intro u hu
  rw [mem_bohr]
  intro γ hγ
  have hhalf : torusNorm (innerG (halfG γ) u) ≤ ρ :=
    (mem_bohr.mp hu) (halfG γ) (mem_image_of_mem halfG hγ)
  have htwice : innerG γ u = innerG (halfG γ) u + innerG (halfG γ) u := by
    rw [← innerG_add_right]
    exact (innerG_halfG_twiceG hodd γ u).symm
  rw [htwice]
  exact (torusNorm_add_le _ _).trans (by linarith)

/-- Unified regular-Bohr volume and two-sided shell bound for `δ ≤ (c / (200 * max 1 |Γ|)) * ρ`. -/
lemma regularBohr_card_add_sub_le {n M : ℕ} [NeZero M]
    {Γ : Finset (Vec n M)} {ρ δ c : ℝ} (hreg : IsRegularBohr Γ ρ)
    (hδ : 0 ≤ δ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hhi : δ ≤ (c / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ) :
    ((bohr Γ (ρ + δ)).card : ℝ) ≤ (1 + c / 2) * ((bohr Γ ρ).card : ℝ) ∧
    ((bohr Γ (ρ + δ) \ bohr Γ (ρ - δ)).card : ℝ) ≤ c * ((bohr Γ ρ).card : ℝ) := by
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨_, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨_, hB_pos⟩ := bohr_nonempty_and_card_pos Γ hreg.left.le rfl
  set κ : ℝ := δ / ρ
  have hκ_nn : 0 ≤ κ := div_nonneg hδ hreg.left.le
  have hκ_hi : κ ≤ c / (200 * D) := (div_le_iff₀ hreg.left).mpr hhi
  have hκ_reg : κ ≤ 1 / (100 * D) :=
    hκ_hi.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith only [hc2, hD_pos]))
  have hrp := hreg.right.right κ (by rw [abs_of_nonneg hκ_nn]; exact hκ_reg)
  have hrm := hreg.right.right (-κ) (by rw [abs_neg, abs_of_nonneg hκ_nn]; exact hκ_reg)
  rw [show (1 + κ) * ρ = ρ + δ by dsimp only [κ]; field_simp [hreg.left.ne'],
    abs_of_nonneg hκ_nn] at hrp
  rw [show (1 + -κ) * ρ = ρ - δ by dsimp only [κ]; field_simp [hreg.left.ne']; ring,
    abs_neg, abs_of_nonneg hκ_nn] at hrm
  have h200dκ : 200 * d * κ ≤ c :=
    (mul_le_mul_of_nonneg_left hκ_hi (by positivity)).trans (mul_200_card_div_le hd_le_D hD_pos hc0)
  have hsub : bohr Γ (ρ - δ) ⊆ bohr Γ (ρ + δ) := bohr_mono Γ (by linarith)
  have hsc : ((bohr Γ (ρ + δ) \ bohr Γ (ρ - δ)).card : ℝ) =
      ((bohr Γ (ρ + δ)).card : ℝ) - ((bohr Γ (ρ - δ)).card : ℝ) := by
    rw [card_sdiff, inter_eq_left.mpr hsub, Nat.cast_sub (card_le_card hsub)]
  have hup := (abs_le.mp hrp).right
  have hlo := (abs_le.mp hrm).left
  have h100 : 100 * d * κ * ((bohr Γ ρ).card : ℝ) ≤ (c / 2) * ((bohr Γ ρ).card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right h200dκ hB_pos.le
    linarith only [hm]
  constructor <;> linarith only [hup, hlo, h100, hsc]

lemma regularBohr_card_add_lt_five_fourth {n M : ℕ} [NeZero M]
    {Γ : Finset (Vec n M)} {ρ ρ' c : ℝ} (hreg : IsRegularBohr Γ ρ)
    (hρ' : 0 < ρ') (hc : 0 < c)
    (hhi : c * ρ' ≤ (1 / (4 * 200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ) :
    ((bohr Γ (ρ + c * ρ')).card : ℝ) < (5 / 4 : ℝ) * ((bohr Γ ρ).card : ℝ) := by
  obtain ⟨_, hB_pos⟩ := bohr_nonempty_and_card_pos Γ hreg.left.le rfl
  have hle := (regularBohr_card_add_sub_le hreg (mul_nonneg hc.le hρ'.le) (c := 1 / 4)
    (by norm_num) (by norm_num) (hhi.trans_eq (by ring))).left
  linarith

lemma exists_regularBohr_div_mul_200 {n M : ℕ} [NeZero M]
    (Γ : Finset (Vec n M)) {ρ c : ℝ} (hreg : IsRegularBohr Γ ρ) (hc : 1 ≤ c) :
    let η : ℝ := 1 / (c * 200 * max (1 : ℝ) (Γ.card : ℝ))
    ∃ ρ', (η * ρ / 2 ≤ ρ' ∧ ρ' ≤ η * ρ) ∧ IsRegularBohr Γ ρ' := by
  dsimp only
  obtain ⟨hD_ge1, _, hD_pos⟩ := max_one_card_bounds Γ
  set η : ℝ := 1 / (c * 200 * max (1 : ℝ) (Γ.card : ℝ))
  have hη_denom : (0 : ℝ) < c * 200 * max (1 : ℝ) (Γ.card : ℝ) := by positivity
  have hη_pos : 0 < η := div_pos zero_lt_one hη_denom
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]; rw [div_le_one hη_denom]
    nlinarith only [hc, hD_ge1]
  exact exists_isRegularBohr Γ (mul_pos hη_pos hreg.left)
    ((mul_le_of_le_one_left hreg.left.le hη_le1).trans hreg.right.left)

/-- Diagonal 3-AP-free bound: for `v ∈ A'`, only the diagonal `y = v` contributes to
`(a₂ *_{B₂} a₂)(2 v)`. -/
lemma convB_threeAPFree_diag_le {n M : ℕ} [NeZero M] {A' B₂ : Finset (Vec n M)}
    (hfree' : ThreeAPFree (A' : Set (Vec n M))) (hB₂ : B₂.Nonempty)
    {v : Vec n M} (hv : v ∈ A') :
    let α₂ := ((A' ∩ B₂).card : ℝ) / (B₂.card : ℝ)
    let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet (A' ∩ B₂) x
    convB B₂ a₂ a₂ (twiceG v) ≤ α₂⁻¹ ^ 2 / (B₂.card : ℝ) := by
  dsimp only
  set A₂ := A' ∩ B₂
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  dsimp only [convB, convG]
  have hsingle :
      ∑ y : Vec n M, (α₂⁻¹ * indSet A₂ y) * (α₂⁻¹ * indSet A₂ (twiceG v - y)) =
        (α₂⁻¹ * indSet A₂ v) * (α₂⁻¹ * indSet A₂ (twiceG v - v)) := by
    refine sum_eq_single v (fun y _ hyv => ?_) (fun h => (h (mem_univ v)).elim)
    by_cases hy : y ∈ A₂
    · by_cases hy2 : twiceG v - y ∈ A₂
      · exfalso
        have hvA' : v ∈ (A' : Set (Vec n M)) := mem_coe.mpr hv
        have hyA' : y ∈ (A' : Set (Vec n M)) := mem_coe.mpr (mem_inter.mp hy).left
        have hy2A' : twiceG v - y ∈ (A' : Set (Vec n M)) := mem_coe.mpr (mem_inter.mp hy2).left
        exact hyv (hfree' hyA' hvA' hy2A' (by dsimp only [twiceG]; abel))
      · dsimp only [indSet]
        simp [hy2]
    · dsimp only [indSet]
      simp [hy]
  have hsum_le1 :
      ∑ y : Vec n M, (α₂⁻¹ * indSet A₂ y) * (α₂⁻¹ * indSet A₂ (twiceG v - y)) ≤ α₂⁻¹ ^ 2 := by
    rw [hsingle]
    have hprod : indSet A₂ v * indSet A₂ (twiceG v - v) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (indSet_le_one _ _) (indSet_nonneg _ _)).trans
        (by rw [one_mul]; exact indSet_le_one _ _)
    have hrew : (α₂⁻¹ * indSet A₂ v) * (α₂⁻¹ * indSet A₂ (twiceG v - v)) =
        α₂⁻¹ ^ 2 * (indSet A₂ v * indSet A₂ (twiceG v - v)) := by ring
    rw [hrew]
    exact mul_le_of_le_one_right (sq_nonneg _) hprod
  exact (mul_le_mul_of_nonneg_left hsum_le1 (by positivity : (0 : ℝ) ≤ 1 / (B₂.card : ℝ))).trans_eq
    (one_div_mul_eq_div _ _)

/-- Pointwise Bohr-regularity lower bound `59 / 64 - (a₂ *_{B₂} a₂)(2 v) < |(f₂ *_{B₂} f₂)(2 v)|`
for every `v ∈ B₃`. -/
lemma abs_convB_bal_gt_of_bohr {n M : ℕ} [NeZero M] {Γ A₂ : Finset (Vec n M)}
    {ρ₂ ρ₃ α : ℝ} (hreg₂ : IsRegularBohr Γ ρ₂)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hα₂_gt78 : (7 / 8 : ℝ) * α < (A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    {v : Vec n M} (hv : v ∈ bohr Γ ρ₃) :
    let B₂ := bohr Γ ρ₂
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
    let f₂ : Vec n M → ℝ := fun x => a₂ x - indSet B₂ x
    (59 / 64 : ℝ) - convB B₂ a₂ a₂ (twiceG v) < |convB B₂ f₂ f₂ (twiceG v)| := by
  dsimp only
  set B₂ := bohr Γ ρ₂
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨_, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨hB₂_ne, _⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂) rfl
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  let b₂ : Vec n M → ℝ := indSet B₂
  let f₂ : Vec n M → ℝ := fun x => a₂ x - b₂ x
  obtain ⟨hf₂_supp, hf₂_zero, hf₂_bdd⟩ := balanced_ind_props hA₂_sub hB₂_ne (α₂ := α₂) hα₂_pos rfl
  set η : ℝ := (2 : ℝ) ^ (-6 : ℤ) * α / (200 * D)
  have h26 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  have hη_le : η ≤ 1 / (100 * D) := by
    dsimp only [η]
    rw [h26, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hα_le1, hD_pos]
  have h200dη : 200 * d * η ≤ (2 : ℝ) ^ (-6 : ℤ) * α :=
    mul_200_card_div_le hd_le_D hD_pos (by positivity)
  have h2v : twiceG v ∈ bohr Γ (η * ρ₂) := by
    refine bohr_mono Γ ?_ (add_mem_bohr hv hv)
    have h27 : (2 : ℝ) * (2 : ℝ) ^ (-7 : ℤ) = (2 : ℝ) ^ (-6 : ℤ) := by norm_num
    have hrew : η * ρ₂ = 2 * (((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)) * ρ₂) := by
      dsimp only [η]
      rw [← h27]
      ring
    linarith only [hρ₃_hi, hrew]
  have hbb := corrB_ind_ge hreg₂ (by positivity : 0 ≤ η) hη_le h2v
  have hfb := abs_corrB_bal_ind_le hreg₂ (by positivity : 0 ≤ η) hη_le h2v
    hf₂_supp hf₂_zero hf₂_bdd
  have h1 : (63 / 64 : ℝ) ≤ convB B₂ b₂ b₂ (twiceG v) := by
    rw [convB_bohr_eq_corrB]
    rw [h26] at h200dη
    linarith only [hbb, h200dη, hα_le1]
  have h2 : |convB B₂ f₂ b₂ (twiceG v)| < 1 / 32 := by
    rw [convB_bohr_eq_corrB]
    have hle1 : |corrB B₂ f₂ b₂ (twiceG v)| ≤ α₂⁻¹ * ((2 : ℝ) ^ (-6 : ℤ) * α) :=
      hfb.left.trans (mul_le_mul_of_nonneg_left h200dη (by positivity))
    have hlt2 : α₂⁻¹ * ((2 : ℝ) ^ (-6 : ℤ) * α) < 1 / 32 := by
      rw [h26, ← div_eq_inv_mul, div_lt_iff₀ hα₂_pos]
      linarith only [hα₂_gt78, hα_pos]
    exact lt_of_le_of_lt hle1 hlt2
  have h3 : |convB B₂ b₂ f₂ (twiceG v)| < 1 / 32 := by
    rw [convB_comm]
    exact h2
  have hexp : convB B₂ a₂ a₂ (twiceG v) =
      convB B₂ b₂ b₂ (twiceG v) + convB B₂ f₂ b₂ (twiceG v) +
        convB B₂ b₂ f₂ (twiceG v) + convB B₂ f₂ f₂ (twiceG v) := by
    dsimp only [convB, convG]
    rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have ha : ∀ u, a₂ u = b₂ u + f₂ u := fun u => (add_sub_cancel (b₂ u) (a₂ u)).symm
    rw [ha y, ha (twiceG v - y)]
    ring
  have hnegphi : -convB B₂ f₂ f₂ (twiceG v) ≤ |convB B₂ f₂ f₂ (twiceG v)| := neg_le_abs _
  have hfb_lo : -(1 / 32 : ℝ) < convB B₂ f₂ b₂ (twiceG v) := (abs_lt.mp h2).left
  have hbf_lo : -(1 / 32 : ℝ) < convB B₂ b₂ f₂ (twiceG v) := (abs_lt.mp h3).left
  linarith only [h1, hexp, hnegphi, hfb_lo, hbf_lo]

/-- Helper for Lemma 2.2: pointwise upper bound and `A₃`-averaged lower bound on `|φ (2 v)|`. -/
lemma lemma_2_2_avg_phi {n M : ℕ} [NeZero M]
    {Γ : Finset (Vec n M)} {ρ₂ ρ₃ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hHB : 32 ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ))
    {A' : Finset (Vec n M)} (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα₂_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    (hα₃_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)) :
    let B₂ := bohr Γ ρ₂
    let B₃ := bohr Γ ρ₃
    let A₂ := A' ∩ B₂
    let A₃ := A' ∩ B₃
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
    let f₂ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
    (∀ w, |convB B₂ f₂ f₂ w| ≤ 2 * α₂⁻¹) ∧
    (13 / 16 : ℝ) * α₃ <
      (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * |convB B₂ f₂ f₂ (twiceG v)| := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂) rfl
  obtain ⟨hB₃_ne, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le (B := B₃) rfl
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  let f₂ : Vec n M → ℝ := fun x => a₂ x - indSet B₂ x
  let φ : Vec n M → ℝ := convB B₂ f₂ f₂
  refine ⟨fun w => abs_convB_balanced_le inter_subset_right hB₂_ne (α₂ := α₂) hα₂_pos rfl w, ?_⟩
  have hdiag : (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * convB B₂ a₂ a₂ (twiceG v) <
      (1 / 16 : ℝ) * α₃ := by
    have hsum_a2 :
        (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * convB B₂ a₂ a₂ (twiceG v) ≤
          α₃ / (α₂ ^ 2 * (B₂.card : ℝ)) := by
      rw [sum_indSet_mul_subset inter_subset_right]
      calc
        (1 / (B₃.card : ℝ)) * ∑ v ∈ A₃, convB B₂ a₂ a₂ (twiceG v)
          ≤ (1 / (B₃.card : ℝ)) * ∑ _v ∈ A₃, (α₂⁻¹ ^ 2 / (B₂.card : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (sum_le_sum fun v hv => convB_threeAPFree_diag_le hfree' hB₂_ne
                  (mem_inter.mp hv).left) (by positivity)
        _ = α₃ / (α₂ ^ 2 * (B₂.card : ℝ)) := by
              rw [sum_const, nsmul_eq_mul, inv_eq_one_div, one_div_pow]
              dsimp only [α₃]
              ring
    have hdenom : (16 : ℝ) < α₂ ^ 2 * (B₂.card : ℝ) := by
      have hsq : ((7 / 8 : ℝ) * α) ^ 2 < α₂ ^ 2 :=
        pow_lt_pow_left₀ hα₂_gt78 (by positivity) (by norm_num)
      have hmul := mul_lt_mul_of_pos_right hsq hB₂_pos
      linarith only [hmul, hHB, show ((7 / 8 : ℝ) * α) ^ 2 * (B₂.card : ℝ) =
        (49 / 64 : ℝ) * (α ^ 2 * (B₂.card : ℝ)) by ring]
    refine hsum_a2.trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hdenom, hα₃_pos]
  have hA₃_ne : A₃.Nonempty := nonempty_of_div_card_pos hα₃_pos
  have hpt_lower : ∀ v ∈ B₃, (59 / 64 : ℝ) - convB B₂ a₂ a₂ (twiceG v) < |φ (twiceG v)| :=
    fun v hv => abs_convB_bal_gt_of_bohr hreg₂ hα_pos hα_le1 hρ₃_hi inter_subset_right hα₂_gt78 hv
  have hsum_strict :
      (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * ((59 / 64 : ℝ) - convB B₂ a₂ a₂ (twiceG v)) <
        (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * |φ (twiceG v)| := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    obtain ⟨v₀, hv₀⟩ := hA₃_ne
    refine sum_lt_sum (fun v hv =>
        mul_le_mul_of_nonneg_left (hpt_lower v hv).le (indSet_nonneg _ _))
      ⟨v₀, (mem_inter.mp hv₀).right, ?_⟩
    have h1 : indSet A₃ v₀ = 1 := by
      dsimp only [indSet]
      simp [hv₀]
    rw [h1, one_mul, one_mul]
    exact hpt_lower v₀ (mem_inter.mp hv₀).right
  have hsum_split :
      (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * ((59 / 64 : ℝ) - convB B₂ a₂ a₂ (twiceG v)) =
        (59 / 64 : ℝ) * α₃ -
          (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * convB B₂ a₂ a₂ (twiceG v) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, mul_sub]
    congr 1
    rw [sum_indSet_mul_subset inter_subset_right, sum_const, nsmul_eq_mul]
    dsimp only [α₃]
    ring
  linarith

/-- Translation stability of the `A₃`-weighted average of `|φ (2 v)|` under shifts `s₁ ∈ B₄`. -/
lemma avg_shift_abs_convB_gt {n M : ℕ} [NeZero M]
    {Γ A' : Finset (Vec n M)} {ρ₂ ρ₃ ρ₄ α : ℝ}
    (hreg₃ : IsRegularBohr Γ ρ₃)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₄_hi : ρ₄ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₃)
    (hα₂_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    (hα₃_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ))
    {φ : Vec n M → ℝ}
    (hφ_bdd : ∀ w, |φ w| ≤ 2 * (((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹)
    (havg_phi : (13 / 16 : ℝ) * (((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)) <
      (1 / ((bohr Γ ρ₃).card : ℝ)) *
        ∑ v ∈ bohr Γ ρ₃, indSet (A' ∩ bohr Γ ρ₃) v * |φ (twiceG v)|)
    {s₁ : Vec n M} (hs₁ : s₁ ∈ bohr Γ ρ₄) :
    (3 / 4 : ℝ) * (((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)) <
      (1 / ((bohr Γ ρ₃).card : ℝ)) *
        ∑ u ∈ bohr Γ ρ₃, indSet (A' ∩ bohr Γ ρ₃) (u + s₁) * |φ (twiceG s₁ + twiceG u)| := by
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨_, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨_, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le (B := B₃) rfl
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  set η₄ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * D)
  have hη₄_le : η₄ ≤ 1 / (100 * D) :=
    scaled_sq_div_200_le_inv_100 (by norm_num) hα_pos.le hα_le1 hD_pos
  have h200dη₄ : 200 * d * η₄ ≤ (2 : ℝ) ^ (-7 : ℤ) * α ^ 2 :=
    mul_200_card_div_le hd_le_D hD_pos (by positivity)
  have hs₁B : s₁ ∈ bohr Γ (η₄ * ρ₃) := bohr_mono Γ hρ₄_hi hs₁
  have hrew :
      ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)| =
        ∑ v : Vec n M, indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|) := by
    calc
      ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)|
        = ∑ u : Vec n M, indSet B₃ u * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|) := by
            rw [← sum_indSet_mul_subset (subset_univ B₃)]
            refine sum_congr rfl fun u _ => ?_
            have htw : twiceG (u + s₁) = twiceG s₁ + twiceG u := by
              dsimp only [twiceG]
              abel
            rw [htw]
      _ = ∑ v : Vec n M, indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|) := by
            refine Fintype.sum_equiv (Equiv.addRight s₁) _ _ fun u => ?_
            change indSet B₃ u * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|) =
              indSet B₃ ((u + s₁) - s₁) * (indSet A₃ (u + s₁) * |φ (twiceG (u + s₁))|)
            rw [add_sub_cancel_right]
  have hrew0 : ∑ v ∈ B₃, indSet A₃ v * |φ (twiceG v)| =
      ∑ v : Vec n M, indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) :=
    (sum_indSet_mul_subset (subset_univ B₃) _).symm
  have hdiff :
      (1 / (B₃.card : ℝ)) * ∑ v ∈ B₃, indSet A₃ v * |φ (twiceG v)| -
        (1 / (B₃.card : ℝ)) * ∑ u ∈ B₃, indSet A₃ (u + s₁) * |φ (twiceG s₁ + twiceG u)| <
          (1 / 16 : ℝ) * α₃ := by
    rw [hrew0, hrew, ← mul_sub, ← sum_sub_distrib]
    have hbound :
        ∑ v : Vec n M, (indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) -
            indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|)) ≤
          (2 * α₂⁻¹) * (200 * d * η₄ * (B₃.card : ℝ)) := by
      calc
        ∑ v : Vec n M, (indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) -
            indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|))
          ≤ ∑ v : Vec n M, (2 * α₂⁻¹) * |indSet B₃ v - indSet B₃ (v - s₁)| := by
              refine sum_le_sum fun v _ => ?_
              rw [← sub_mul]
              have hcoeff_nn : 0 ≤ indSet A₃ v * |φ (twiceG v)| :=
                mul_nonneg (indSet_nonneg _ _) (abs_nonneg _)
              have hcoeff_le : indSet A₃ v * |φ (twiceG v)| ≤ 2 * α₂⁻¹ :=
                (mul_le_mul (indSet_le_one _ _) (hφ_bdd _) (abs_nonneg _) zero_le_one).trans_eq
                  (one_mul _)
              calc
                (indSet B₃ v - indSet B₃ (v - s₁)) * (indSet A₃ v * |φ (twiceG v)|)
                  ≤ |indSet B₃ v - indSet B₃ (v - s₁)| * (indSet A₃ v * |φ (twiceG v)|) :=
                    mul_le_mul_of_nonneg_right (le_abs_self _) hcoeff_nn
                _ ≤ |indSet B₃ v - indSet B₃ (v - s₁)| * (2 * α₂⁻¹) :=
                    mul_le_mul_of_nonneg_left hcoeff_le (abs_nonneg _)
                _ = (2 * α₂⁻¹) * |indSet B₃ v - indSet B₃ (v - s₁)| := mul_comm _ _
        _ = (2 * α₂⁻¹) * ∑ v : Vec n M, |indSet B₃ v - indSet B₃ (v - s₁)| := (mul_sum ..).symm
        _ ≤ (2 * α₂⁻¹) * (200 * d * η₄ * (B₃.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa only [indSet] using card_bohr_symmDiff_le hreg₃ (by positivity) hη₄_le hs₁B
    have hdiv_le :
        (1 / (B₃.card : ℝ)) *
            ∑ v : Vec n M, (indSet B₃ v * (indSet A₃ v * |φ (twiceG v)|) -
              indSet B₃ (v - s₁) * (indSet A₃ v * |φ (twiceG v)|)) ≤
          2 * α₂⁻¹ * ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2) := by
      calc
        (1 / (B₃.card : ℝ)) * _
          ≤ (1 / (B₃.card : ℝ)) * ((2 * α₂⁻¹) * (200 * d * η₄ * (B₃.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = (2 * α₂⁻¹) * (200 * d * η₄) := by field_simp [hB₃_pos.ne']
        _ ≤ (2 * α₂⁻¹) * ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2) :=
            mul_le_mul_of_nonneg_left h200dη₄ (by positivity)
    refine hdiv_le.trans_lt ?_
    rw [show 2 * α₂⁻¹ * ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2) = (1 / 64 : ℝ) * α ^ 2 / α₂ by
        norm_num [div_eq_mul_inv]; ring, div_lt_iff₀ hα₂_pos]
    have hprod : ((7 / 8 : ℝ) * α) * ((7 / 8 : ℝ) * α) < α₃ * α₂ :=
      mul_lt_mul'' hα₃_gt78 hα₂_gt78 (by positivity) (by positivity)
    nlinarith only [hprod, sq_pos_of_pos hα_pos]
  linarith

/-- Helper for Lemma 2.2: shift-before-Hölder lifting given an already-aligned translate `A'`. -/
lemma lemma_2_2_shift_holder {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ₂ ρ₃ ρ₄ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hρ₄_hi : ρ₄ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α ^ 2 / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₃)
    (hHB : 32 ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ))
    {A' : Finset (Vec n M)} (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα₂_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    (hα₃_gt78 : (7 / 8 : ℝ) * α < ((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)) :
    let B₂ := bohr Γ ρ₂
    let B₃ := bohr Γ ρ₃
    let α₂ := ((A' ∩ B₂).card : ℝ) / (B₂.card : ℝ)
    let α₃ := ((A' ∩ B₃).card : ℝ) / (B₃.card : ℝ)
    let f₂ := fun x => α₂⁻¹ * indSet (A' ∩ B₂) x - indSet B₂ x
    let p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
    2 ≤ p₁ ∧
    (1 / 2 : ℝ) ^ p₁ <
      (1 / (((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ))) *
        ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃,
          (convB B₂ f₂ f₂ (r₁ + r₂)) ^ p₁ := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set B₄ := bohr Γ ρ₄
  obtain ⟨hB₃_ne, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le (B := B₃) rfl
  obtain ⟨hB₄_ne, hB₄_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₄.left.le (B := B₄) rfl
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  have hα₃_le1 : α₃ ≤ 1 := subset_density_le_one inter_subset_right hB₃_ne
  set p₁ : ℕ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  have hp₁_ge2 : 2 ≤ p₁ := (rpow_one_div_le_sqrt_two hα₃_pos hα₃_le1).left
  refine ⟨hp₁_ge2, ?_⟩
  let f₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
  let φ : Vec n M → ℝ := convB B₂ f₂ f₂
  obtain ⟨hφ_bdd, havg_phi⟩ := lemma_2_2_avg_phi hreg₂ hreg₃ hα_pos hα_le1 hρ₃_hi hHB hfree'
    hα₂_gt78 hα₃_gt78
  have hcard_prod : ((B₄ ×ˢ B₃).card : ℝ) = (B₄.card : ℝ) * (B₃.card : ℝ) := by
    rw [card_product, Nat.cast_mul]
  have havg_prod : (3 / 4 : ℝ) <
      (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
        ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| * (α₃⁻¹ * indSet A₃ (p.snd + p.fst)) := by
    have hsum_gt :
        (B₄.card : ℝ) * (3 / 4 : ℝ) <
          ∑ s₁ ∈ B₄, (1 / (B₃.card : ℝ)) *
            ∑ u ∈ B₃, |φ (twiceG s₁ + twiceG u)| * (α₃⁻¹ * indSet A₃ (u + s₁)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_lt_sum_of_nonempty hB₄_ne fun s₁ hs₁ => ?_
      have h1 := mul_lt_mul_of_pos_left (avg_shift_abs_convB_gt hreg₃ hα_pos hα_le1 hρ₄_hi
        hα₂_gt78 hα₃_gt78 hφ_bdd havg_phi hs₁) (inv_pos.mpr hα₃_pos)
      rw [mul_comm (3 / 4 : ℝ) α₃, ← mul_assoc, inv_mul_cancel₀ hα₃_pos.ne', one_mul] at h1
      exact h1.trans_eq (by sum_ring)
    have h3 := mul_lt_mul_of_pos_left hsum_gt (by positivity : (0 : ℝ) < 1 / (B₄.card : ℝ))
    rw [← mul_assoc, one_div_mul_cancel hB₄_pos.ne', one_mul] at h3
    refine h3.trans_eq ?_
    rw [hcard_prod, sum_product]
    sum_ring
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp₁_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 1 < p₁)
  have hpq := Real.HolderConjugate.conjExponent hp₁_gt1
  have hhold := Finset.expect_mul_le_rpow_mul_rpow (B₄ ×ˢ B₃)
    (f := fun p : Vec n M × Vec n M => |φ (twiceG p.fst + twiceG p.snd)|)
    (g := fun p : Vec n M × Vec n M => α₃⁻¹ * indSet A₃ (p.snd + p.fst))
    (fun _ _ => abs_nonneg _) (fun _ _ => mul_nonneg (by positivity) (indSet_nonneg _ _)) hpq
  simp only [expect_eq_one_div_card_mul_sum] at hhold
  have havg_ind : (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
      ∑ p ∈ B₄ ×ˢ B₃, indSet A₃ (p.snd + p.fst) ≤ α₃ := by
    rw [hcard_prod, sum_product]
    have hinner : ∀ s₁ ∈ B₄, ∑ u ∈ B₃, indSet A₃ (u + s₁) ≤ (A₃.card : ℝ) := fun s₁ _ =>
      (sum_le_univ_sum_of_nonneg fun _ => indSet_nonneg _ _).trans_eq
        ((Fintype.sum_equiv (Equiv.addRight s₁) _ _ fun _ => rfl).trans (sum_indSet A₃))
    calc
      (1 / ((B₄.card : ℝ) * (B₃.card : ℝ))) * ∑ s₁ ∈ B₄, ∑ u ∈ B₃, indSet A₃ (u + s₁)
        ≤ (1 / ((B₄.card : ℝ) * (B₃.card : ℝ))) * ∑ _s₁ ∈ B₄, (A₃.card : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hinner) (by positivity)
      _ = α₃ := by
          rw [sum_const, nsmul_eq_mul]
          dsimp only [α₃]
          field_simp [hB₄_pos.ne', hB₃_pos.ne']
  have hLq_le := lp_norm_scaled_indSet_le_sqrt_two hα₃_pos hα₃_le1 hpq havg_ind
  have hLp_gt : (1 / 2 : ℝ) <
      ((1 / ((B₄ ×ˢ B₃).card : ℝ)) *
          ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ)) ^ (1 / (p₁ : ℝ)) := by
    have hhold' := (havg_prod.trans_le hhold).trans_le
      (mul_le_mul_of_nonneg_left hLq_le (by positivity))
    have hsqrt2 : (1 / 2 : ℝ) * Real.sqrt 2 < 3 / 4 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    exact lt_of_mul_lt_mul_right (hsqrt2.trans hhold') (Real.sqrt_pos.mpr (by norm_num)).le
  have hpow_gt : (1 / 2 : ℝ) ^ p₁ <
      (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
        ∑ p ∈ B₄ ×ˢ B₃, (φ (twiceG p.fst + twiceG p.snd)) ^ p₁ := by
    have hlt := pow_lt_pow_left₀ hLp_gt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by omega : p₁ ≠ 0)
    have hbase_nn : 0 ≤ (1 / ((B₄ ×ˢ B₃).card : ℝ)) *
        ∑ p ∈ B₄ ×ˢ B₃, |φ (twiceG p.fst + twiceG p.snd)| ^ (p₁ : ℝ) :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
    conv_rhs at hlt =>
      rw [one_div (p₁ : ℝ), ← Real.rpow_natCast, Real.rpow_inv_rpow hbase_nn hp₁_pos.ne']
    refine hlt.trans_eq (congrArg _ (sum_congr rfl fun p _ => ?_))
    rw [Real.rpow_natCast]
    exact Even.pow_abs ⟨Nat.ceil (Real.logb 2 (2 / α₃)), by dsimp only [p₁]; ring⟩ _
  have hcard_eq : ((B₄ ×ˢ B₃).card : ℝ) =
      ((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ) := by
    rw [hcard_prod, card_bohr_image_halfG hodd, card_bohr_image_halfG hodd]
  have hsum_eq :
      ∑ p ∈ B₄ ×ˢ B₃, (φ (twiceG p.fst + twiceG p.snd)) ^ p₁ =
        ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃, (φ (r₁ + r₂)) ^ p₁ := by
    rw [sum_product, (image_twiceG_bohr hodd Γ ρ₄).symm, (image_twiceG_bohr hodd Γ ρ₃).symm,
      sum_image (fun _ _ _ _ h => twiceG_injective hodd h)]
    refine sum_congr rfl fun _ _ => ?_
    dsimp only
    symm
    exact sum_image (fun _ _ _ _ h => twiceG_injective hodd h)
  rwa [hcard_eq, hsum_eq] at hpow_gt

/-- Lemma 2.2: Three-scale alignment and shift-before-Hölder lifting with zero `L²` radius loss. -/
lemma lemma_2_2_alignment_and_holder {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ : ℝ} (hreg : IsRegularBohr Γ ρ)
    {A : Finset (Vec n M)} (hfree : ThreeAPFree (A : Set (Vec n M)))
    {ρ₂ ρ₃ ρ₄ : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hα_pos : 0 < ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ))
    (hρ₂_hi : ρ₂ ≤ (2 ^ (-25 : ℤ) * (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) /
      (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ)
    (hρ₃_hi : ρ₃ ≤ (2 ^ (-7 : ℤ) * (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) /
      (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hρ₄_hi : ρ₄ ≤ (2 ^ (-7 : ℤ) * (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) ^ 2 /
      (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₃)
    (hHB : 32 ≤ (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) ^ 2 *
      ((bohr Γ ρ₂).card : ℝ)) :
    (∃ x₀ ∈ bohr Γ ρ, (1 + (2 : ℝ) ^ (-22 : ℤ)) *
        (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) ≤
      ((A ∩ (bohr Γ ρ₂).image (· + x₀)).card : ℝ) / ((bohr Γ ρ₂).card : ℝ)) ∨
    (∃ x₀ ∈ bohr Γ ρ, (1 + (2 : ℝ) ^ (-22 : ℤ)) *
        (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)) ≤
      ((A ∩ (bohr Γ ρ₃).image (· + x₀)).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)) ∨
    (∃ x₀ : Vec n M,
      let A' := A.image (· - x₀)
      let B₂ := bohr Γ ρ₂
      let B₃ := bohr Γ ρ₃
      let α := ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)
      let α₂ := ((A' ∩ B₂).card : ℝ) / (B₂.card : ℝ)
      let α₃ := ((A' ∩ B₃).card : ℝ) / (B₃.card : ℝ)
      let f₂ := fun x => α₂⁻¹ * indSet (A' ∩ B₂) x - indSet B₂ x
      let p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
      (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₂ ∧ α₂ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ∧
      (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₃ ∧ α₃ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ∧
      2 ≤ p₁ ∧
      (1 / 2 : ℝ) ^ p₁ <
        (1 / (((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ))) *
          ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃,
            (convB B₂ f₂ f₂ (r₁ + r₂)) ^ p₁) := by
  classical
  set B₀ := bohr Γ ρ
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  set α : ℝ := ((A ∩ B₀).card : ℝ) / (B₀.card : ℝ)
  obtain ⟨hD_ge1, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  obtain ⟨hB₀_ne, hB₀_pos⟩ := bohr_nonempty_and_card_pos Γ hreg.left.le rfl
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂) rfl
  obtain ⟨hB₃_ne, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le rfl
  have hα_le1 : α ≤ 1 := subset_density_le_one inter_subset_right hB₀_ne
  -- Check early density increment cases.
  by_cases hinc2 : ∃ x₀ ∈ B₀, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤
      ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ)
  · exact Or.inl hinc2
  by_cases hinc3 : ∃ x₀ ∈ B₀, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤
      ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ)
  · exact Or.inr (Or.inl hinc3)
  right
  right
  push Not at hinc2 hinc3
  -- Step 1: Three-scale alignment.
  set η₂ : ℝ := (2 : ℝ) ^ (-25 : ℤ) * α / (200 * D)
  set η₃ : ℝ := (2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)
  have hη₂_le : η₂ ≤ 1 / (100 * D) := by
    dsimp only [η₂]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h25 : (2 : ℝ) ^ (-25 : ℤ) ≤ 1 := by norm_num
    have h25α : (2 : ℝ) ^ (-25 : ℤ) * α ≤ 1 :=
      (mul_le_mul_of_nonneg_right h25 hα_pos.le).trans (by linarith only [hα_le1])
    nlinarith only [h25α, hD_pos]
  have hB₂_sub : B₂ ⊆ bohr Γ (η₂ * ρ) := bohr_mono Γ hρ₂_hi
  have hρ₃_le_ρ₂ : ρ₃ ≤ ρ₂ := by
    have hη₃_le1 : η₃ ≤ 1 := by
      dsimp only [η₃]
      rw [div_le_one (by positivity)]
      have h7 : (2 : ℝ) ^ (-7 : ℤ) ≤ 1 := by norm_num
      nlinarith only [h7, hα_pos, hα_le1, hD_ge1]
    exact hρ₃_hi.trans (mul_le_of_le_one_left hreg₂.left.le hη₃_le1)
  have hB₃_sub : B₃ ⊆ bohr Γ (η₂ * ρ) := (bohr_mono Γ hρ₃_le_ρ₂).trans hB₂_sub
  have havg2 : α - 200 * d * η₂ ≤
      (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) :=
    avg_inter_shift_bohr (A := A) hreg (by positivity : 0 ≤ η₂) hη₂_le hB₂_ne hB₂_sub
  have havg3 : α - 200 * d * η₂ ≤
      (1 / (B₀.card : ℝ)) * ∑ x₀ ∈ B₀, ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ) :=
    avg_inter_shift_bohr (A := A) hreg (by positivity : 0 ≤ η₂) hη₂_le hB₃_ne hB₃_sub
  have h200dη₂ : 200 * d * η₂ ≤ (2 : ℝ) ^ (-25 : ℤ) * α :=
    mul_200_card_div_le hd_le_D hD_pos (by positivity)
  let score : Vec n M → ℝ := fun x₀ =>
    ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) +
      ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ)
  have hsum_ge : ∑ _x₀ ∈ B₀, (2 - (2 : ℝ) ^ (-24 : ℤ)) * α ≤ ∑ x₀ ∈ B₀, score x₀ := by
    have h2 : (B₀.card : ℝ) * (α - (2 : ℝ) ^ (-25 : ℤ) * α) ≤
        ∑ x₀ ∈ B₀, ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left ((sub_le_sub_left h200dη₂ α).trans havg2) hB₀_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hB₀_pos.ne', one_mul] at h
    have h3 : (B₀.card : ℝ) * (α - (2 : ℝ) ^ (-25 : ℤ) * α) ≤
        ∑ x₀ ∈ B₀, ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left ((sub_le_sub_left h200dη₂ α).trans havg3) hB₀_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hB₀_pos.ne', one_mul] at h
    rw [sum_const, nsmul_eq_mul]
    dsimp only [score]
    rw [sum_add_distrib]
    have h24 : (2 : ℝ) ^ (-24 : ℤ) = 2 * (2 : ℝ) ^ (-25 : ℤ) := by norm_num
    have hsum_eq : (B₀.card : ℝ) * ((2 - (2 : ℝ) ^ (-24 : ℤ)) * α) =
        (B₀.card : ℝ) * (α - (2 : ℝ) ^ (-25 : ℤ) * α) +
          (B₀.card : ℝ) * (α - (2 : ℝ) ^ (-25 : ℤ) * α) := by
            rw [h24]
            ring
    linarith only [h2, h3, hsum_eq]
  obtain ⟨x₀, hx₀B₀, hx₀_ge⟩ := exists_le_of_sum_le hB₀_ne hsum_ge
  refine ⟨x₀, ?_⟩
  dsimp only
  set A' := A.image (· - x₀)
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  have hα₂_eq : α₂ = ((A ∩ B₂.image (· + x₀)).card : ℝ) / (B₂.card : ℝ) := by
    dsimp only [α₂, A₂, A']
    rw [card_inter_image_add_eq]
  have hα₃_eq : α₃ = ((A ∩ B₃.image (· + x₀)).card : ℝ) / (B₃.card : ℝ) := by
    dsimp only [α₃, A₃, A']
    rw [card_inter_image_add_eq]
  have hα₂_hi : α₂ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α := hα₂_eq ▸ hinc2 x₀ hx₀B₀
  have hα₃_hi : α₃ < (1 + (2 : ℝ) ^ (-22 : ℤ)) * α := hα₃_eq ▸ hinc3 x₀ hx₀B₀
  have hx₀_ge' : (2 - (2 : ℝ) ^ (-24 : ℤ)) * α ≤ α₂ + α₃ := by
    dsimp only [score] at hx₀_ge
    rwa [← hα₂_eq, ← hα₃_eq] at hx₀_ge
  have hconst_mul : ((2 : ℝ) ^ (-24 : ℤ) + (2 : ℝ) ^ (-22 : ℤ)) * α < (2 : ℝ) ^ (-21 : ℤ) * α := by
    exact mul_lt_mul_of_pos_right (by norm_num) hα_pos
  have hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₂ := by
    linarith only [hx₀_ge', hα₃_hi, hconst_mul]
  have hα₃_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < α₃ := by
    linarith only [hx₀_ge', hα₂_hi, hconst_mul]
  have hα₂_gt78 : (7 / 8 : ℝ) * α < α₂ := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₂_lo
  have hα₃_gt78 : (7 / 8 : ℝ) * α < α₃ := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₃_lo
  have hshift := lemma_2_2_shift_holder hodd hreg₂ hreg₃ hreg₄ hα_pos hα_le1 hρ₃_hi hρ₄_hi hHB
    (threeAPFree_image_sub hfree x₀) hα₂_gt78 hα₃_gt78
  exact ⟨hα₂_lo, hα₂_hi, hα₃_lo, hα₃_hi, hshift.left, hshift.right⟩

/-! ### Section 4: Lemma 2.3 — Exact Local Spectral Positivity & Repaired Binomial Unbalancing -/

/-- Lemma 2.3(1a): exact local spectral positivity of `(g ∘_{B₂} g) ^ q` for EVERY `q : ℕ`
(odd or even). -/
lemma corrB_pow_avg_eq_sum_sq {n M : ℕ} [NeZero M] {B₂ R : Finset (Vec n M)}
    (g : Vec n M → ℝ) (q : ℕ) :
    (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ g g (r - r')) ^ q =
      (1 / ((B₂.card : ℝ) ^ q)) *
        ∑ y : Fin q → Vec n M, ((1 / (R.card : ℝ)) * ∑ r ∈ R, ∏ j : Fin q, g (y j + r)) ^ 2 := by
  have hexp : ∀ r r' : Vec n M,
      (corrB B₂ g g (r - r')) ^ q =
        (1 / ((B₂.card : ℝ) ^ q)) *
          ∑ y : Fin q → Vec n M, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) := by
    intro r r'
    dsimp only [corrB, corrG]
    rw [mul_pow, one_div_pow, Fintype.sum_pow]
    congr 1
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.subRight r') _ _ fun u => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    change g (u j + (r - r')) * g (u j) = g ((u j - r') + r) * g ((u j - r') + r')
    rw [show u j + (r - r') = (u j - r') + r by abel, sub_add_cancel]
  simp_rw [hexp, ← mul_sum]
  rw [mul_left_comm]
  congr 1
  conv_lhs =>
    arg 2
    rw [sum_congr rfl fun _ _ => sum_comm]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hfact :
      ∑ r ∈ R, ∑ r' ∈ R, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) =
        (∑ r ∈ R, ∏ j : Fin q, g (y j + r)) ^ 2 := by
    rw [sq, sum_mul]
    exact sum_congr rfl fun _ _ => (mul_sum ..).symm
  rw [hfact]
  ring

lemma corrB_pow_avg_nonneg {n M : ℕ} [NeZero M] {B₂ R : Finset (Vec n M)}
    (g : Vec n M → ℝ) (q : ℕ) :
    0 ≤ (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ g g (r - r')) ^ q := by
  rw [corrB_pow_avg_eq_sum_sq g q]
  refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- Lemma 2.3(1b): Cauchy–Schwarz lifting from convolution on `R₁ × R₂` to correlation on
`R₁ × R₁` and `R₂ × R₂` with zero boundary error. -/
lemma convB_pow_avg_sq_le {n M : ℕ} [NeZero M] {B₂ R₁ R₂ : Finset (Vec n M)}
    (g : Vec n M → ℝ) (q : ℕ) :
    ((1 / ((R₁.card : ℝ) * (R₂.card : ℝ))) *
        ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, (convB B₂ g g (r₁ + r₂)) ^ q) ^ 2 ≤
      ((1 / ((R₁.card : ℝ) ^ 2)) * ∑ r ∈ R₁, ∑ r' ∈ R₁, (corrB B₂ g g (r - r')) ^ q) *
        ((1 / ((R₂.card : ℝ) ^ 2)) * ∑ r ∈ R₂, ∑ r' ∈ R₂, (corrB B₂ g g (r - r')) ^ q) := by
  have hexp : ∀ r₁ r₂ : Vec n M,
      (convB B₂ g g (r₁ + r₂)) ^ q =
        (1 / ((B₂.card : ℝ) ^ q)) *
          ∑ y : Fin q → Vec n M, (∏ j : Fin q, g (y j + r₁)) * (∏ j : Fin q, g (-y j + r₂)) := by
    intro r₁ r₂
    dsimp only [convB, convG]
    rw [mul_pow, one_div_pow]
    congr 1
    rw [Fintype.sum_pow]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.subRight r₁) _ _ fun u => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    change g (u j) * g (r₁ + r₂ - u j) = g ((u j - r₁) + r₁) * g (-(u j - r₁) + r₂)
    have h1 : (u j - r₁) + r₁ = u j := sub_add_cancel _ _
    have h2 : -(u j - r₁) + r₂ = r₁ + r₂ - u j := by abel
    rw [h1, h2]
  let A_fn : (Fin q → Vec n M) → ℝ :=
    fun y => (1 / (R₁.card : ℝ)) * ∑ r₁ ∈ R₁, ∏ j : Fin q, g (y j + r₁)
  let B_fn : (Fin q → Vec n M) → ℝ :=
    fun y => (1 / (R₂.card : ℝ)) * ∑ r₂ ∈ R₂, ∏ j : Fin q, g (-y j + r₂)
  have hlhs :
      (1 / ((R₁.card : ℝ) * (R₂.card : ℝ))) *
          ∑ r₁ ∈ R₁, ∑ r₂ ∈ R₂, (convB B₂ g g (r₁ + r₂)) ^ q =
        (1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, A_fn y * B_fn y := by
    simp_rw [hexp]
    dsimp only [A_fn, B_fn]
    sum_ring
  have hcs : (∑ y : Fin q → Vec n M, A_fn y * B_fn y) ^ 2 ≤
      (∑ y : Fin q → Vec n M, (A_fn y) ^ 2) * (∑ y : Fin q → Vec n M, (B_fn y) ^ 2) :=
    sum_mul_sq_le_sq_mul_sq univ A_fn B_fn
  have hB_neg : ∑ y : Fin q → Vec n M, (B_fn y) ^ 2 =
      ∑ y : Fin q → Vec n M, ((1 / (R₂.card : ℝ)) * ∑ r₂ ∈ R₂, ∏ j : Fin q, g (y j + r₂)) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.neg (Vec n M)) _ _ fun y => ?_
    dsimp only [B_fn]
    congr 2
  rw [hlhs, corrB_pow_avg_eq_sum_sq g q, corrB_pow_avg_eq_sum_sq g q, ← hB_neg]
  have hfac :
      ((1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, A_fn y * B_fn y) ^ 2 =
        (1 / ((B₂.card : ℝ) ^ q)) ^ 2 * (∑ y : Fin q → Vec n M, A_fn y * B_fn y) ^ 2 :=
    mul_pow _ _ _
  have hrhs_fac :
      ((1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, (A_fn y) ^ 2) *
          ((1 / ((B₂.card : ℝ) ^ q)) * ∑ y : Fin q → Vec n M, (B_fn y) ^ 2) =
        (1 / ((B₂.card : ℝ) ^ q)) ^ 2 *
          ((∑ y : Fin q → Vec n M, (A_fn y) ^ 2) * (∑ y : Fin q → Vec n M, (B_fn y) ^ 2)) := by
    ring
  rw [hfac, hrhs_fac]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

/-- Helper for Lemma 2.3(2): pointwise positivity shift
`0 < 9 / 8 + (f₂ ∘ f₂)(z) ≤ (a₂ ∘ a₂)(z) + 1 / 4` on `z ∈ bohr Γ (η * ρ₂)`. -/
lemma repaired_shift_pt {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ₂ α η : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hα_pos : 0 < α)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (100 * max (1 : ℝ) (Γ.card : ℝ)))
    (h200dη : 200 * (Γ.card : ℝ) * η ≤ (1 / 32 : ℝ) * α)
    (hα_le1 : α ≤ 1)
    {A₂ : Finset (Vec n M)} (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hα₂_gt78 : (7 / 8 : ℝ) * α < (A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    {z : Vec n M} (hz : z ∈ bohr Γ (η * ρ₂)) :
    let B₂ := bohr Γ ρ₂
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
    let f₂ : Vec n M → ℝ := fun x => a₂ x - indSet B₂ x
    0 < (9 / 8 : ℝ) + corrB B₂ f₂ f₂ z ∧
    (9 / 8 : ℝ) + corrB B₂ f₂ f₂ z ≤ corrB B₂ a₂ a₂ z + 1 / 4 := by
  dsimp only
  set B₂ := bohr Γ ρ₂
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set b₂ : Vec n M → ℝ := indSet B₂
  set f₂ : Vec n M → ℝ := fun x => a₂ x - b₂ x
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂) rfl
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  obtain ⟨hf₂_supp, hf₂_zero, hf₂_bdd⟩ :=
    balanced_ind_props hA₂_sub hB₂_ne (α₂ := α₂) hα₂_pos rfl
  have hbb_ge : (31 / 32 : ℝ) ≤ corrB B₂ b₂ b₂ z := by
    have h1 := corrB_ind_ge hreg₂ hη0 hη_le hz
    linarith only [h1, h200dη, hα_le1]
  have hbb_le1 : corrB B₂ b₂ b₂ z ≤ 1 := by
    dsimp only [corrB, corrG, b₂]
    rw [one_div_mul_eq_div, div_le_one hB₂_pos]
    calc
      ∑ y : Vec n M, indSet B₂ (y + z) * indSet B₂ y
        ≤ ∑ y : Vec n M, indSet B₂ y := by
            refine sum_le_sum fun y _ => ?_
            calc
              indSet B₂ (y + z) * indSet B₂ y ≤ 1 * indSet B₂ y :=
                mul_le_mul_of_nonneg_right (indSet_le_one _ _) (indSet_nonneg _ _)
              _ = indSet B₂ y := one_mul _
      _ = (B₂.card : ℝ) := sum_indSet B₂
  have hcross := abs_corrB_bal_ind_le hreg₂ hη0 hη_le hz
    hf₂_supp hf₂_zero hf₂_bdd
  have hdiv_lt : α₂⁻¹ * ((1 / 32 : ℝ) * α) < 1 / 28 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hα₂_pos]
    linarith only [hα₂_gt78, hα_pos]
  have hcross1 : |corrB B₂ f₂ b₂ z| < 1 / 28 :=
    lt_of_le_of_lt (hcross.left.trans (mul_le_mul_of_nonneg_left h200dη (by positivity))) hdiv_lt
  have hcross2 : |corrB B₂ b₂ f₂ z| < 1 / 28 :=
    lt_of_le_of_lt (hcross.right.trans (mul_le_mul_of_nonneg_left h200dη (by positivity))) hdiv_lt
  have haa_nn : 0 ≤ corrB B₂ a₂ a₂ z := corrB_scaled_indSet_nonneg hα₂_pos.le z
  have hexp : corrB B₂ a₂ a₂ z =
      corrB B₂ b₂ b₂ z + corrB B₂ f₂ b₂ z + corrB B₂ b₂ f₂ z + corrB B₂ f₂ f₂ z := by
    dsimp only [corrB, corrG]
    rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have ha : ∀ u, a₂ u = b₂ u + f₂ u := fun u => (add_sub_cancel (b₂ u) (a₂ u)).symm
    rw [ha (y + z), ha y]; ring
  have hc1 := abs_lt.mp hcross1
  have hc2 := abs_lt.mp hcross2
  constructor <;>
    linarith only [hbb_ge, hbb_le1, haa_nn, hexp, hc1.left, hc1.right, hc2.left, hc2.right]

/-- Binomial moment unbalancing: lifts `𝔼[(f₂ ∘_{B₂} f₂)^{p₁}] > (1 / 2)^{p₁}` via the
positive shift `0 < 9 / 8 + (f₂ ∘ f₂) ≤ (a₂ ∘ a₂) + 1 / 4` and spectral moment nonnegativity
to `𝔼[(a₂ ∘_{B₂} a₂ + 1 / 4)^{8 p₁}] > (21 / 16)^{8 p₁}`. -/
lemma corrB_shift_pow_avg_gt {n M : ℕ} [NeZero M] {B₂ R : Finset (Vec n M)}
    {f₂ a₂ : Vec n M → ℝ} {p₁ : ℕ} (hp₁ : 2 ≤ p₁)
    (hcorr_gt : (1 / 2 : ℝ) ^ p₁ <
      (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁)
    (hshift_pt : ∀ r ∈ R, ∀ r' ∈ R,
      0 < (9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r') ∧
      (9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r') ≤ corrB B₂ a₂ a₂ (r - r') + 1 / 4) :
    ((21 / 16 : ℝ) ^ (8 * p₁)) <
      (1 / ((R.card : ℝ) ^ 2)) *
        ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r') + 1 / 4) ^ (8 * p₁) := by
  set p₂ : ℕ := 8 * p₁
  have hstep1 :
      (1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, ((9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r')) ^ p₂ ≤
        (1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r') + 1 / 4) ^ p₂ :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => sum_le_sum fun r' hr' =>
      pow_le_pow_left₀ (hshift_pt r hr r' hr').left.le (hshift_pt r hr r' hr').right p₂)
      (by positivity)
  have hstep2 :
      (1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, ((9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r')) ^ p₂ =
        ∑ q ∈ range (p₂ + 1),
          ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
            ((1 / ((R.card : ℝ) ^ 2)) *
              ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ q) := by
    simp_rw [add_comm (9 / 8 : ℝ), add_pow]
    sum_ring
  have hstep3 :
      ((p₂.choose p₁ : ℝ) * (9 / 8 : ℝ) ^ (p₂ - p₁)) *
          ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) ≤
        ∑ q ∈ range (p₂ + 1),
          ((p₂.choose q : ℝ) * (9 / 8 : ℝ) ^ (p₂ - q)) *
            ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ q) :=
    single_le_sum
      (fun q _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
        (corrB_pow_avg_nonneg f₂ q))
      (mem_range.mpr (by omega))
  have hchoose : (8 : ℝ) ^ p₁ ≤ (p₂.choose p₁ : ℝ) := by
    exact_mod_cast eight_pow_le_choose_eight_mul p₁
  have hsub7 : p₂ - p₁ = 7 * p₁ := by omega
  have hstrict : ((21 / 16 : ℝ) ^ p₂) <
      ((p₂.choose p₁ : ℝ) * (9 / 8 : ℝ) ^ (p₂ - p₁)) *
        ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) := by
    have hpow_lt : (21 / 16 : ℝ) ^ p₂ < (4 * (9 / 8 : ℝ) ^ 7) ^ p₁ := by
      rw [show (21 / 16 : ℝ) ^ p₂ = ((21 / 16 : ℝ) ^ 8) ^ p₁ by rw [← pow_mul]]
      exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
    have h4_eq : (4 * (9 / 8 : ℝ) ^ 7) ^ p₁ =
        ((8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁)) * (1 / 2 : ℝ) ^ p₁ := by
      rw [mul_pow, ← pow_mul, ← show (8 : ℝ) ^ p₁ * (1 / 2 : ℝ) ^ p₁ = (4 : ℝ) ^ p₁ by
        rw [← mul_pow]; norm_num]
      ring
    rw [hsub7]
    have hmul1 := mul_lt_mul_of_pos_left hcorr_gt
      (by positivity : 0 < (8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁))
    have hmul2 :
        ((8 : ℝ) ^ p₁ * (9 / 8 : ℝ) ^ (7 * p₁)) *
            ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) ≤
          ((p₂.choose p₁ : ℝ) * (9 / 8 : ℝ) ^ (7 * p₁)) *
            ((1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) := by
      gcongr
      exact corrB_pow_avg_nonneg f₂ p₁
    exact (hpow_lt.trans_eq h4_eq).trans (hmul1.trans_le hmul2)
  exact (hstrict.trans_le hstep3).trans_le (hstep2 ▸ hstep1)

/-- Lemma 2.3(2) (Repaired `+ 1 / 4` & `9 / 8` positivity shift): lifts
`𝔼[(f₂ * f₂) ^ p₁] > 2^{-p₁}` to `𝔼[(a₂ ∘ a₂) ^ p₂] > (17 / 16) ^ p₂` at `p₂ = 8 * p₁`. -/
lemma lemma_2_3_repaired_unbalancing {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ₂ ρ₃ ρ₄ α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃)
    {A₂ : Finset (Vec n M)} (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hα₂_gt78 : (7 / 8 : ℝ) * α < (A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    {p₁ : ℕ} (hp₁ : 2 ≤ p₁)
    (hconv : (1 / 2 : ℝ) ^ p₁ <
      (1 / (((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ))) *
        ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃,
          (convB (bohr Γ ρ₂)
            (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x -
              indSet (bohr Γ ρ₂) x)
            (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x -
              indSet (bohr Γ ρ₂) x) (r₁ + r₂)) ^ p₁) :
    ∃ ρ_R : ℝ, (ρ_R = ρ₄ ∨ ρ_R = ρ₃) ∧
      ((17 / 16 : ℝ) ^ (8 * p₁)) <
        (1 / (((bohr (Γ.image halfG) ρ_R).card : ℝ) ^ 2)) *
          ∑ r ∈ bohr (Γ.image halfG) ρ_R, ∑ r' ∈ bohr (Γ.image halfG) ρ_R,
            (corrB (bohr Γ ρ₂)
              (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x)
              (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x)
              (r - r')) ^ (8 * p₁) := by
  classical
  set B₂ := bohr Γ ρ₂
  set Γ_R := Γ.image halfG
  set R₁ := bohr Γ_R ρ₄
  set R₂ := bohr Γ_R ρ₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set b₂ : Vec n M → ℝ := indSet B₂
  set f₂ : Vec n M → ℝ := fun x => a₂ x - b₂ x
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  -- Pick `R ∈ {R₁, R₂}` with `𝔼_{r, r' ∈ R}[(f₂ ∘ f₂)(r - r') ^ p₁] > (1 / 2) ^ p₁`.
  have hsq_lt := (pow_lt_pow_left₀ hconv (by positivity) (by norm_num : 2 ≠ 0)).trans_le
    (convB_pow_avg_sq_le f₂ p₁)
  have hex_R : ∃ ρ_R : ℝ, (ρ_R = ρ₄ ∨ ρ_R = ρ₃) ∧
      (1 / 2 : ℝ) ^ p₁ <
        (1 / (((bohr Γ_R ρ_R).card : ℝ) ^ 2)) *
          ∑ r ∈ bohr Γ_R ρ_R, ∑ r' ∈ bohr Γ_R ρ_R, (corrB B₂ f₂ f₂ (r - r')) ^ p₁ := by
    by_contra hno
    push Not at hno
    have h1 := hno ρ₄ (Or.inl rfl)
    have h2 := hno ρ₃ (Or.inr rfl)
    have hmul :
        ((1 / ((R₁.card : ℝ) ^ 2)) * ∑ r ∈ R₁, ∑ r' ∈ R₁, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) *
          ((1 / ((R₂.card : ℝ) ^ 2)) * ∑ r ∈ R₂, ∑ r' ∈ R₂, (corrB B₂ f₂ f₂ (r - r')) ^ p₁) ≤
        ((1 / 2 : ℝ) ^ p₁) ^ 2 := by
      rw [sq ((1 / 2 : ℝ) ^ p₁)]
      exact mul_le_mul h1 h2 (corrB_pow_avg_nonneg f₂ p₁) (by positivity)
    linarith
  obtain ⟨ρ_R, hρR_mem, hcorr_gt⟩ := hex_R
  refine ⟨ρ_R, hρR_mem, ?_⟩
  set R := bohr Γ_R ρ_R
  have hρR_pos : 0 < ρ_R := hρR_mem.elim (fun h => h ▸ hreg₄.left) (fun h => h ▸ hreg₃.left)
  have hρR_le : ρ_R ≤ ρ₃ := hρR_mem.elim (fun h => h ▸ hρ₄_le_ρ₃) (fun h => h ▸ le_rfl)
  have hR_ne : R.Nonempty := bohr_nonempty Γ_R hρR_pos.le
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨_, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ
  set η : ℝ := (1 / 32 : ℝ) * α / (200 * D)
  have hη_le : η ≤ 1 / (100 * D) := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hα_le1, hD_pos]
  have h200dη : 200 * d * η ≤ (1 / 32 : ℝ) * α :=
    mul_200_card_div_le hd_le_D hD_pos (by positivity)
  have hdiff_mem : ∀ r ∈ R, ∀ r' ∈ R, r - r' ∈ bohr Γ (η * ρ₂) := fun r hr r' hr' => by
    have hpull : ∀ u ∈ R, u ∈ bohr Γ (2 * ρ₃) := fun u hu =>
      bohr_mono Γ (by linarith only [hρR_le]) (bohr_image_halfG_subset hodd Γ ρ_R hu)
    refine bohr_mono Γ ?_ (sub_mem_bohr (hpull r hr) (hpull r' hr'))
    have h4 : η * ρ₂ = 4 * (((2 : ℝ) ^ (-7 : ℤ) * α / (200 * D)) * ρ₂) := by
      dsimp only [η]
      norm_num
      ring
    linarith only [hρ₃_hi, h4]
  have hshift_pt : ∀ r ∈ R, ∀ r' ∈ R,
      0 < (9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r') ∧
      (9 / 8 : ℝ) + corrB B₂ f₂ f₂ (r - r') ≤ corrB B₂ a₂ a₂ (r - r') + 1 / 4 := fun r hr r' hr' =>
    repaired_shift_pt hreg₂ hα_pos (by positivity) hη_le h200dη hα_le1 hA₂_sub hα₂_gt78
      (hdiff_mem r hr r' hr')
  have hbinom_gt := corrB_shift_pow_avg_gt hp₁ hcorr_gt hshift_pt
  have hcard_RR : ((R ×ˢ R).card : ℝ) = (R.card : ℝ) ^ 2 := by
    rw [card_product, Nat.cast_mul, sq]
  have hres := avg_pow_gt_of_add_const_gt (hR_ne.product hR_ne)
    (f := fun p : Vec n M × Vec n M => corrB B₂ a₂ a₂ (p.fst - p.snd))
    (fun _ _ => corrB_scaled_indSet_nonneg hα₂_pos.le _)
    (a := 17 / 16) (c := 1 / 4) (by norm_num) (by norm_num) (p := 8 * p₁) (by omega) (by
      rw [hcard_RR, sum_product]
      simpa only [show (17 / 16 : ℝ) + 1 / 4 = 21 / 16 by norm_num] using hbinom_gt)
  rwa [hcard_RR, sum_product] at hres

/-! ### Section 5: Lemma 2.4 — Local Dependent Random Choice / Sifting Inside `R` -/

open scoped Classical in
/-- Exact dependent-random-choice moment identity over `Yset = (B₂⁺)^p`: the average of any
difference weight `W(s - s')` over pairs `(s, s') ∈ S(y)²` equals `cw` times the `p`-th correlation
moment `𝔼_{r, r' ∈ R}[W(r - r') (a₂ ∘_{B₂} a₂)(r - r')^p]`. -/
lemma sifting_weight_expectation {n M : ℕ} [NeZero M]
    {B₂ B₂p R A₂ : Finset (Vec n M)} (hB₂ : B₂.Nonempty) (hB₂p : B₂p.Nonempty)
    (hA₂ : A₂.Nonempty) (hcapture : ∀ r ∈ R, ∀ u : Vec n M, u + r ∈ A₂ → u ∈ B₂p)
    (p : ℕ) (W : Vec n M → ℝ) :
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
    let Yset : Finset (Fin p → Vec n M) := Fintype.piFinset fun _ : Fin p => B₂p
    let S_of : (Fin p → Vec n M) → Finset (Vec n M) :=
      fun y => R.filter fun r => ∀ j : Fin p, y j + r ∈ A₂
    let cw : ℝ := ((B₂.card : ℝ) / (B₂p.card : ℝ) * α₂ ^ 2) ^ p
    (1 / (Yset.card : ℝ)) *
        ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) * ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s') =
      cw * ((1 / ((R.card : ℝ) ^ 2)) *
        ∑ r ∈ R, ∑ r' ∈ R, W (r - r') * (corrB B₂ a₂ a₂ (r - r')) ^ p) := by
  dsimp only
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set Yset : Finset (Fin p → Vec n M) := Fintype.piFinset fun _ : Fin p => B₂p
  set S_of : (Fin p → Vec n M) → Finset (Vec n M) :=
    fun y => R.filter fun r => ∀ j : Fin p, y j + r ∈ A₂
  set cw : ℝ := ((B₂.card : ℝ) / (B₂p.card : ℝ) * α₂ ^ 2) ^ p
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hα₂_pos : 0 < α₂ := div_pos (Nat.cast_pos.mpr hA₂.card_pos) hB₂_pos
  have hY_card : (Yset.card : ℝ) = (B₂p.card : ℝ) ^ p :=
    (piFinset_const_card_and_nonempty p hB₂p (P := Yset) rfl).left
  have hpair_eq : ∀ r ∈ R, ∀ r' ∈ R,
      (∑ y ∈ Yset, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) =
        ((B₂.card : ℝ) * α₂ ^ 2) ^ p * (corrB B₂ a₂ a₂ (r - r')) ^ p := by
    intro r hr r' hr'
    have hcorr_rew :
        ((B₂.card : ℝ) * α₂ ^ 2) * corrB B₂ a₂ a₂ (r - r') =
          ∑ u ∈ B₂p, indSet A₂ (u + r) * indSet A₂ (u + r') := by
      dsimp only [corrB, corrG, a₂]
      have hshift :
          ∑ y : Vec n M, (α₂⁻¹ * indSet A₂ (y + (r - r'))) * (α₂⁻¹ * indSet A₂ y) =
            α₂⁻¹ ^ 2 * ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r') := by
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight r') _ _ fun y => ?_
        change (α₂⁻¹ * indSet A₂ (y + (r - r'))) * (α₂⁻¹ * indSet A₂ y) =
          α₂⁻¹ ^ 2 * (indSet A₂ ((y - r') + r) * indSet A₂ ((y - r') + r'))
        rw [show (y - r') + r = y + (r - r') by abel, sub_add_cancel]
        ring
      rw [hshift, show ((B₂.card : ℝ) * α₂ ^ 2) * ((1 / (B₂.card : ℝ)) * (α₂⁻¹ ^ 2 *
          ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r'))) =
          ∑ u : Vec n M, indSet A₂ (u + r) * indSet A₂ (u + r') by
        field_simp [hB₂_pos.ne', hα₂_pos.ne']]
      refine (sum_subset (subset_univ B₂p) fun u _ huB => ?_).symm
      have huA : u + r ∉ A₂ := fun h => huB (hcapture r hr u h)
      simp only [indSet, huA, ite_false, zero_mul]
    have hpow_sum : (∑ u ∈ B₂p, indSet A₂ (u + r) * indSet A₂ (u + r')) ^ p =
        ∑ y ∈ Yset, ∏ j : Fin p, (indSet A₂ (y j + r) * indSet A₂ (y j + r')) := by
      rw [(Finset.prod_univ_sum (fun _ : Fin p => B₂p)
            (fun _ u => indSet A₂ (u + r) * indSet A₂ (u + r'))).symm,
        prod_const, card_univ, Fintype.card_fin]
    rw [← mul_pow, hcorr_rew, hpow_sum]
    refine sum_congr rfl fun y _ => ?_
    trans ∏ j : Fin p, if y j + r ∈ A₂ ∧ y j + r' ∈ A₂ then (1 : ℝ) else 0
    · rw [Finset.prod_boole]
      simp only [S_of, mem_filter, mem_univ, true_implies, hr, hr', true_and, forall_and]
    · exact prod_congr rfl fun j _ => by
        dsimp only [indSet]
        by_cases h1 : y j + r ∈ A₂ <;> by_cases h2 : y j + r' ∈ A₂ <;> simp [h1, h2]
  have hinner_S : ∀ y ∈ Yset,
      ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s') =
        ∑ r ∈ R, ∑ r' ∈ R, (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r') := by
    intro y _
    have hsub : S_of y ⊆ R := filter_subset _ R
    rw [← sum_product', ← sum_product']
    have hinter : (R ×ˢ R).filter (fun q => q.fst ∈ S_of y ∧ q.snd ∈ S_of y) =
        S_of y ×ˢ S_of y := by
      ext q
      simp only [mem_filter, mem_product]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨hsub h1, hsub h2⟩, h1, h2⟩⟩
    rw [← hinter, sum_filter]
    exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hcw_eq : (1 / (Yset.card : ℝ)) * ((B₂.card : ℝ) * α₂ ^ 2) ^ p = cw := by
    rw [hY_card]
    dsimp only [cw]
    rw [one_div_mul_eq_div, ← div_pow, mul_div_right_comm]
  calc
    (1 / (Yset.card : ℝ)) *
        ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) * ∑ s ∈ S_of y, ∑ s' ∈ S_of y, W (s - s')
      = (1 / (Yset.card : ℝ)) * ((1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R,
            (∑ y ∈ Yset, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * W (r - r')) := by
          rw [sum_congr rfl fun y hy => by rw [hinner_S y hy]]
          sum_ring
    _ = (1 / (Yset.card : ℝ)) * ((1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R,
            (((B₂.card : ℝ) * α₂ ^ 2) ^ p * (corrB B₂ a₂ a₂ (r - r')) ^ p) * W (r - r')) := by
          congr 2
          exact sum_congr rfl fun r hr => sum_congr rfl fun r' hr' => by rw [hpair_eq r hr r' hr']
    _ = cw * ((1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, W (r - r') * (corrB B₂ a₂ a₂ (r - r')) ^ p) := by
          rw [← hcw_eq]
          sum_ring

/-- Pure numeric ratio gap for sifting: `128 * (33 / 32)^p + 1 / 4 < (17 / 16)^p` for `p ≥ 256`. -/
lemma sifting_ratio_gap {p : ℕ} (hp : 256 ≤ p) :
    128 * ((33 / 32 : ℝ) ^ p) + 1 / 4 < (17 / 16 : ℝ) ^ p := by
  have hge1 : (1 : ℝ) ≤ (33 / 32 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  have hratio32 : (2 : ℝ) < (34 / 33 : ℝ) ^ 32 := by
    have h1 : (5 / 4 : ℝ) ^ 4 < ((34 / 33 : ℝ) ^ 8) ^ 4 :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
    rw [← pow_mul] at h1
    linarith [show (2 : ℝ) < (5 / 4 : ℝ) ^ 4 by norm_num]
  have hratio256 : (256 : ℝ) < (34 / 33 : ℝ) ^ 256 := by
    have h3 : (2 : ℝ) ^ 8 < ((34 / 33 : ℝ) ^ 32) ^ 8 :=
      pow_lt_pow_left₀ hratio32 (by norm_num) (by norm_num)
    rw [← pow_mul] at h3
    linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
  have hratio : (256 : ℝ) < (34 / 33 : ℝ) ^ p :=
    hratio256.trans_le (pow_le_pow_right₀ (by norm_num) hp)
  have hmul : (256 : ℝ) * (33 / 32 : ℝ) ^ p < (17 / 16 : ℝ) ^ p := by
    rw [← show (34 / 33 : ℝ) ^ p * (33 / 32 : ℝ) ^ p = (17 / 16 : ℝ) ^ p by
      rw [← mul_pow]; norm_num]
    exact mul_lt_mul_of_pos_right hratio (by positivity)
  linarith

open scoped Classical in
/-- Lemma 2.4 (Local dependent random choice / sifting): from a `(17 / 16) ^ p₂` correlation
moment on `R × R`, extracts a dense subset `S ⊆ R` with `> 127 / 128` of pairs `(s, s') ∈ S²`
landing in the heavy set `{z : (a₂ ∘_{B₂} a₂)(z) > 33 / 32}`. -/
lemma lemma_2_4_sifting {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ : Finset (Vec n M)} {ρ₂ ρ₃ ρ_R α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hρR_pos : 0 < ρ_R) (hρR_le : ρ_R ≤ ρ₃)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    {A₂ : Finset (Vec n M)} (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hA₂_ne : A₂.Nonempty)
    {p₂ : ℕ} (hp₂ : 1 ≤ p₂)
    (hLp : ((17 / 16 : ℝ) ^ p₂) <
      (1 / (((bohr (Γ.image halfG) ρ_R).card : ℝ) ^ 2)) *
        ∑ r ∈ bohr (Γ.image halfG) ρ_R, ∑ r' ∈ bohr (Γ.image halfG) ρ_R,
          (corrB (bohr Γ ρ₂)
            (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x)
            (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x)
            (r - r')) ^ p₂) :
    let B₂ := bohr Γ ρ₂
    let R := bohr (Γ.image halfG) ρ_R
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
    let p₃ : ℕ := max p₂ 256
    let Mheavy : Finset (Vec n M) := univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z
    ∃ S ⊆ R, S.Nonempty ∧
      (1 / 2 : ℝ) * (α₂ / 2) ^ p₃ ≤ (S.card : ℝ) / (R.card : ℝ) ∧
      (127 / 128 : ℝ) <
        (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set Γ_R := Γ.image halfG
  set R := bohr Γ_R ρ_R
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set p₃ : ℕ := max p₂ 256
  set Mheavy : Finset (Vec n M) := univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂) rfl
  obtain ⟨hR_ne, hR_pos⟩ := bohr_nonempty_and_card_pos Γ_R hρR_pos.le (B := R) rfl
  have hα₂_pos : 0 < α₂ := div_pos (Nat.cast_pos.mpr hA₂_ne.card_pos) hB₂_pos
  -- Step 1: Power-mean monotonicity from `p₂` to `p₃ = max p₂ 256`.
  have hLp3 : ((17 / 16 : ℝ) ^ p₃) <
      (1 / ((R.card : ℝ) ^ 2)) * ∑ r ∈ R, ∑ r' ∈ R, (corrB B₂ a₂ a₂ (r - r')) ^ p₃ := by
    have hcard_RR : ((R ×ˢ R).card : ℝ) = (R.card : ℝ) ^ 2 := by
      rw [card_product, Nat.cast_mul, sq]
    have h := power_mean_lift_gt (hR_ne.product hR_ne)
      (f := fun p : Vec n M × Vec n M => corrB B₂ a₂ a₂ (p.fst - p.snd))
      (fun _ _ => corrB_scaled_indSet_nonneg hα₂_pos.le _)
      (a := 17 / 16) (by norm_num) hp₂ (le_max_left p₂ 256) (by rwa [hcard_RR, sum_product])
    rwa [hcard_RR, sum_product] at h
  -- Step 2: Capture region `B₂⁺ = bohr Γ (ρ₂ + 2 * ρ₃)` with `|B₂⁺| ≤ (129 / 128) * |B₂|`.
  set B₂p := bohr Γ (ρ₂ + 2 * ρ₃)
  obtain ⟨hB₂p_ne, hB₂p_pos⟩ :=
    bohr_nonempty_and_card_pos Γ (ρ := ρ₂ + 2 * ρ₃) (by linarith only [hreg₂.left, hρR_pos, hρR_le])
      (B := B₂p) rfl
  have hB₂p_le : (B₂p.card : ℝ) ≤ (129 / 128 : ℝ) * (B₂.card : ℝ) := by
    have hle := (regularBohr_card_add_sub_le hreg₂ (δ := 2 * ρ₃)
      (by linarith only [hρR_pos, hρR_le])
      (c := (1 / 64 : ℝ) * α) (by positivity) (by linarith only [hα_le1]) (by
        have h7 : (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 := by norm_num
        have heq : (1 / 64 : ℝ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ)) * ρ₂ =
            2 * ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ)) * ρ₂) := by
          rw [h7]
          ring
        linarith only [hρ₃_hi, heq])).left
    nlinarith only [hle, hB₂_pos, hα_le1]
  have hcapture : ∀ r ∈ R, ∀ u : Vec n M, u + r ∈ A₂ → u ∈ B₂p := fun r hr u hur => by
    have hr2 : r ∈ bohr Γ (2 * ρ₃) :=
      bohr_mono Γ (by linarith only [hρR_le]) (bohr_image_halfG_subset hodd Γ ρ_R hr)
    simpa only [add_sub_cancel_right] using sub_mem_bohr (hA₂_sub hur) hr2
  -- Step 3: Dependent random choice over `Yset = (B₂⁺)^{p₃}`.
  let Yset : Finset (Fin p₃ → Vec n M) := Fintype.piFinset fun _ : Fin p₃ => B₂p
  obtain ⟨_, hY_ne⟩ := piFinset_const_card_and_nonempty p₃ hB₂p_ne (P := Yset) rfl
  have hY_pos : (0 : ℝ) < (Yset.card : ℝ) := Nat.cast_pos.mpr hY_ne.card_pos
  let S_of : (Fin p₃ → Vec n M) → Finset (Vec n M) :=
    fun y => R.filter fun r => ∀ j : Fin p₃, y j + r ∈ A₂
  set cw : ℝ := ((B₂.card : ℝ) / (B₂p.card : ℝ) * α₂ ^ 2) ^ p₃
  have hcw_pos : 0 < cw := by positivity
  have hexp_weight := sifting_weight_expectation hB₂_ne hB₂p_ne hA₂_ne hcapture p₃
  have hE1 : cw * ((17 / 16 : ℝ) ^ p₃) <
      (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, ((S_of y).card : ℝ) ^ 2 / ((R.card : ℝ) ^ 2) := by
    have h := hexp_weight (fun _ => (1 : ℝ))
    simp only [one_mul] at h
    rw [show (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, ((S_of y).card : ℝ) ^ 2 / ((R.card : ℝ) ^ 2) =
        (1 / (Yset.card : ℝ)) *
          ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) * ∑ _s ∈ S_of y, ∑ _s' ∈ S_of y, (1 : ℝ) by
      sum_ring, h]
    exact mul_lt_mul_of_pos_left hLp3 hcw_pos
  have hE2 :
      (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) *
          ∑ s ∈ S_of y, ∑ s' ∈ S_of y, (1 - indSet Mheavy (s - s')) ≤
        cw * ((33 / 32 : ℝ) ^ p₃) := by
    rw [hexp_weight (fun z => 1 - indSet Mheavy z)]
    refine mul_le_mul_of_nonneg_left ?_ hcw_pos.le
    calc
      (1 / ((R.card : ℝ) ^ 2)) *
          ∑ r ∈ R, ∑ r' ∈ R, (1 - indSet Mheavy (r - r')) * (corrB B₂ a₂ a₂ (r - r')) ^ p₃
        ≤ (1 / ((R.card : ℝ) ^ 2)) * ∑ _r ∈ R, ∑ _r' ∈ R, ((33 / 32 : ℝ) ^ p₃) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => sum_le_sum fun r' _ => by
            by_cases hm : r - r' ∈ Mheavy
            · simp only [indSet, hm, ite_true, sub_self, zero_mul]
              positivity
            · simp only [indSet, hm, ite_false, sub_zero, one_mul]
              have hnot := mem_filter.not.mp hm
              push Not at hnot
              exact pow_le_pow_left₀ (corrB_scaled_indSet_nonneg hα₂_pos.le _)
                (hnot (mem_univ _)) p₃) (by positivity)
      _ = (33 / 32 : ℝ) ^ p₃ := by simp only [sum_const, nsmul_eq_mul]; field_simp [hR_pos.ne']
  let X : (Fin p₃ → Vec n M) → ℝ := fun y =>
    ((S_of y).card : ℝ) ^ 2 / ((R.card : ℝ) ^ 2) -
      128 * ((1 / ((R.card : ℝ) ^ 2)) *
        ∑ s ∈ S_of y, ∑ s' ∈ S_of y, (1 - indSet Mheavy (s - s'))) -
      (1 / 4 : ℝ) * cw
  have hEX_pos : 0 < (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, X y := by
    have hY_ne0 : (Yset.card : ℝ) ≠ 0 := hY_pos.ne'
    rw [show (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, X y =
        (1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, ((S_of y).card : ℝ) ^ 2 / ((R.card : ℝ) ^ 2) -
        128 * ((1 / (Yset.card : ℝ)) * ∑ y ∈ Yset, (1 / ((R.card : ℝ) ^ 2)) *
          ∑ s ∈ S_of y, ∑ s' ∈ S_of y, (1 - indSet Mheavy (s - s'))) -
        (1 / 4 : ℝ) * cw by
      dsimp only [X]
      simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      field_simp [hY_ne0]]
    linarith only [hE1, hE2,
      mul_lt_mul_of_pos_left (sifting_ratio_gap (le_max_right p₂ 256)) hcw_pos]
  obtain ⟨y₀, _, hXy₀⟩ := exists_lt_of_sum_lt (s := Yset) (f := fun _ => (0 : ℝ)) (g := X) (by
    rw [sum_const_zero]
    have := mul_pos hY_pos hEX_pos
    rwa [← mul_assoc, mul_one_div_cancel hY_pos.ne', one_mul] at this)
  set S := S_of y₀
  have hbad_nn : 0 ≤ ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sub_nonneg.mpr (indSet_le_one _ _)
  have hS_sq_gt : (1 / 4 : ℝ) * cw < ((S.card : ℝ) / (R.card : ℝ)) ^ 2 := by
    dsimp only [X] at hXy₀
    rw [div_pow]
    linarith only [hXy₀, show 0 ≤ 128 * ((1 / ((R.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s'))) by positivity]
  have hσ_lb_sq : ((1 / 2 : ℝ) * (α₂ / 2) ^ p₃) ^ 2 ≤ (1 / 4 : ℝ) * cw := by
    rw [mul_pow, ← pow_mul, mul_comm p₃ 2, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p₃) (by norm_num)
    have hdiv : (128 / 129 : ℝ) ≤ (B₂.card : ℝ) / (B₂p.card : ℝ) :=
      (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 129) hB₂p_pos).mpr (by linarith only [hB₂p_le])
    rw [show (α₂ / 2) ^ 2 = (1 / 4 : ℝ) * α₂ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (1 / 4 : ℝ) ≤ 128 / 129).trans hdiv)
      (sq_nonneg α₂)
  have hσ_gt : (1 / 2 : ℝ) * (α₂ / 2) ^ p₃ < (S.card : ℝ) / (R.card : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_le_of_lt hσ_lb_sq hS_sq_gt)
  have hS_ne : S.Nonempty := nonempty_of_div_card_pos (lt_trans (by positivity) hσ_gt)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hheavy_gt : (127 / 128 : ℝ) <
      (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') := by
    have hbad_lt : 128 * ((1 / ((R.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s'))) <
        ((S.card : ℝ) ^ 2) / ((R.card : ℝ) ^ 2) := by
      dsimp only [X] at hXy₀
      linarith only [hXy₀, hcw_pos]
    rw [show ∑ s ∈ S, ∑ s' ∈ S, (1 - indSet Mheavy (s - s')) =
        (S.card : ℝ) ^ 2 - ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') by sum_ring,
      one_div_mul_eq_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (sq_pos_of_pos hR_pos)]
      at hbad_lt
    rw [one_div_mul_eq_div, lt_div_iff₀ (sq_pos_of_pos hS_pos)]
    linarith only [hbad_lt]
  exact ⟨S, filter_subset _ R, hS_ne, hσ_gt.le, hheavy_gt⟩

/-! ### Section 6: Lemma 2.5 — Sub-Gaussian Khintchine & Local Croot–Sisask Almost-Periodicity -/

/-- Rademacher coordinatewise-swap symmetrization identity on `S^K × S^K`: swapping coordinates
`j` with `ε j = false` leaves the `(2q)`-th moment of empirical differences invariant. -/
lemma rademacher_symmetrization_pow {α : Type*} {S : Finset α} {K q : ℕ}
    (F : α → ℝ) (ε : Fin K → Bool) :
    let piS := Fintype.piFinset (fun _ : Fin K => S)
    ∑ s ∈ piS, ∑ s' ∈ piS, ((1 / (K : ℝ)) * ∑ j : Fin K, F (s j) -
        (1 / (K : ℝ)) * ∑ j : Fin K, F (s' j)) ^ (2 * q) =
      ∑ s ∈ piS, ∑ s' ∈ piS,
        ((1 / (K : ℝ)) * ∑ j : Fin K, (F (s j) - F (s' j)) * Cslib.BitString.signVal (ε j)) ^
          (2 * q) := by
  dsimp only
  set piS := Fintype.piFinset (fun _ : Fin K => S)
  rw [← sum_product', ← sum_product']
  let sw : ((Fin K → α) × (Fin K → α)) → ((Fin K → α) × (Fin K → α)) :=
    fun p => (fun j => if ε j then p.snd j else p.fst j,
      fun j => if ε j then p.fst j else p.snd j)
  have hsw_mem : ∀ p ∈ piS ×ˢ piS, sw p ∈ piS ×ˢ piS := by
    intro p hp
    rcases mem_product.mp hp with ⟨h1, h2⟩
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,
      Fintype.mem_piFinset.mpr fun j => ?_⟩
    · dsimp only [sw]
      split_ifs
      · exact Fintype.mem_piFinset.mp h2 j
      · exact Fintype.mem_piFinset.mp h1 j
    · dsimp only [sw]
      split_ifs
      · exact Fintype.mem_piFinset.mp h1 j
      · exact Fintype.mem_piFinset.mp h2 j
  have hsw_inv : ∀ p, sw (sw p) = p := fun p =>
    Prod.ext (funext fun j => by dsimp only [sw]; cases ε j <;> rfl)
      (funext fun j => by dsimp only [sw]; cases ε j <;> rfl)
  refine (sum_bij (fun p _ => sw p) hsw_mem
    (fun p₁ _ p₂ _ h => by rw [← hsw_inv p₁, ← hsw_inv p₂, h])
    (fun p hp => ⟨sw p, hsw_mem p hp, hsw_inv p⟩) ?_).symm
  intro p _
  congr 1
  dsimp only [sw]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  cases ε j <;> simp [Cslib.BitString.signVal]

/-- Helper for Lemma 2.5: empirical sample average `g_s x = (1 / K) * ∑ j, 1_M(x - s j)` versus
true average `ψ x = (1 / |S|) * ∑ s ∈ S, 1_M(x - s)` in `L^{2q}(S^K)` via symmetrization and
`Cslib.BitString.lpNorm_sum_mul_signVal_le`. -/
lemma khintchine_symmetrization_avg {n M : ℕ}
    {S Mheavy : Finset (Vec n M)} (hS : S.Nonempty)
    {K q : ℕ} (hK : 1 ≤ K) (hq : 1 ≤ q) (x : Vec n M) :
    let piS := Fintype.piFinset (fun _ : Fin K => S)
    let ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
    let g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
      fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
    (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ (2 * q) ≤
      (6 * (q : ℝ) / (K : ℝ)) ^ q := by
  dsimp only
  set piS := Fintype.piFinset (fun _ : Fin K => S)
  set ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
  set g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
    fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hpiS_card, hpiS_ne⟩ := piFinset_const_card_and_nonempty K hS (P := piS) rfl
  -- Coordinate marginal expectation over `S^K` equals `ψ x`.
  have hmarg : ∀ j : Fin K,
      (1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, indSet Mheavy (x - s' j) = ψ x := fun j => by
    let rest := Fintype.piFinset fun _ : {i : Fin K // i ≠ j} => S
    have hsum : ∑ s' ∈ piS, indSet Mheavy (x - s' j) =
        ∑ p ∈ S ×ˢ rest, indSet Mheavy (x - p.fst) := by
      refine Finset.sum_equiv (Equiv.piSplitAt j fun _ => Vec n M) (fun s' => ?_) (fun _ _ => rfl)
      simp only [piS, rest, mem_product, Fintype.mem_piFinset, Equiv.piSplitAt_apply]
      exact ⟨fun h => ⟨h j, fun i => h i.val⟩, fun ⟨h1, h2⟩ i => by
        by_cases hi : i = j
        · exact hi ▸ h1
        · exact h2 ⟨i, hi⟩⟩
    rw [hsum, sum_product]
    dsimp only
    simp_rw [sum_const, nsmul_eq_mul]
    rw [← mul_sum, Fintype.card_piFinset,
      prod_const, card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
      Nat.cast_pow, show (S.card : ℝ) ^ K = (S.card : ℝ) * (S.card : ℝ) ^ (K - 1) by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, mul_comm]]
    dsimp only [ψ]
    field_simp [hS_pos.ne', pow_ne_zero (K - 1) hS_pos.ne']
  have hpsi_eq : ψ x = (1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, g_s s' x := by
    dsimp only [g_s]
    rw [← mul_sum, sum_comm, mul_left_comm, mul_sum, sum_congr rfl fun j _ => hmarg j,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel hK_pos.ne', one_mul]
  -- Step 1: Jensen over the ghost sample `s' ∈ piS`.
  have hstep1 :
      (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ (2 * q) ≤
        (1 / ((S.card : ℝ) ^ K * (S.card : ℝ) ^ K)) *
          ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) := by
    have hjensen : ∀ s ∈ piS, (g_s s x - ψ x) ^ (2 * q) ≤
        (1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) := fun s _ => by
      have hdiff : g_s s x - ψ x = (1 / (piS.card : ℝ)) * ∑ s' ∈ piS, (g_s s x - g_s s' x) := by
        rw [hpiS_card, sum_sub_distrib, sum_const, nsmul_eq_mul, hpiS_card, mul_sub, ← mul_assoc,
          one_div_mul_cancel (pow_ne_zero K hS_pos.ne'), one_mul, ← hpsi_eq]
      have hj := jensen_pow_avg hpiS_ne (fun s' => g_s s x - g_s s' x) (2 * q)
      have heven : Even (2 * q) := ⟨q, by ring⟩
      rw [← hdiff, hpiS_card, heven.pow_abs] at hj
      exact hj.trans_eq (congrArg _ (sum_congr rfl fun _ _ => heven.pow_abs _))
    calc
      (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ (2 * q)
        ≤ (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS,
            ((1 / ((S.card : ℝ) ^ K)) * ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hjensen) (by positivity)
      _ = _ := by rw [← mul_sum, ← mul_assoc, one_div_mul_one_div]
  -- Step 2: Average `rademacher_symmetrization_pow` over `ε : Fin K → Bool` & apply Khintchine.
  let diffTerm : (Fin K → Vec n M) → (Fin K → Vec n M) → Fin K → ℝ :=
    fun s s' j => indSet Mheavy (x - s j) - indSet Mheavy (x - s' j)
  have hcard_eps : (Fintype.card (Fin K → Bool) : ℝ) = (2 : ℝ) ^ K := by
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat]
  have hkhin : ∀ s ∈ piS, ∀ s' ∈ piS,
      (1 / (K : ℝ)) ^ (2 * q) * 𝔼 ε : Fin K → Bool,
          (∑ j : Fin K, diffTerm s s' j * Cslib.BitString.signVal (ε j)) ^ (2 * q) ≤
        (6 * (q : ℝ) / (K : ℝ)) ^ q := fun s _ s' _ => by
    have hsum_sq : ∑ j : Fin K, diffTerm s s' j ^ 2 ≤ (K : ℝ) := by
      calc ∑ j : Fin K, diffTerm s s' j ^ 2 ≤ ∑ _j : Fin K, (1 : ℝ) := sum_le_sum fun j _ => by
            dsimp only [diffTerm]
            nlinarith only [indSet_nonneg Mheavy (x - s j), indSet_le_one Mheavy (x - s j),
              indSet_nonneg Mheavy (x - s' j), indSet_le_one Mheavy (x - s' j)]
        _ = (K : ℝ) := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2q_ge : (2 : ℝ) ≤ (2 * q : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * q)
    have hkh := pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _)
      (Cslib.BitString.lpNorm_sum_mul_signVal_le h2q_ge (diffTerm s s')) (2 * q)
    rw [← Real.rpow_natCast, Cslib.lpNorm_rpow (by positivity)] at hkh
    have heven : Even (2 * q) := ⟨q, by ring⟩
    simp only [Real.rpow_natCast, heven.pow_abs] at hkh
    have hrhs_le : (√(((2 * q : ℕ) : ℝ) - 1) * √(∑ j : Fin K, diffTerm s s' j ^ 2)) ^ (2 * q) ≤
        (6 * (q : ℝ) * (K : ℝ)) ^ q := by
      rw [pow_mul, mul_pow, Real.sq_sqrt (by linarith),
        Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      refine pow_le_pow_left₀ (mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)) ?_ q
      have hq1 : ((2 * q : ℕ) : ℝ) - 1 ≤ 6 * (q : ℝ) := by cast_linarith
      exact mul_le_mul hq1 hsum_sq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    calc
      (1 / (K : ℝ)) ^ (2 * q) * _ ≤ (1 / (K : ℝ)) ^ (2 * q) * (6 * (q : ℝ) * (K : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_left (hkh.trans hrhs_le) (by positivity)
      _ = (6 * (q : ℝ) / (K : ℝ)) ^ q := by
        rw [pow_mul, ← mul_pow]
        congr 1
        field_simp [hK_pos.ne']
  calc
    (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ (2 * q)
      ≤ (1 / ((S.card : ℝ) ^ K * (S.card : ℝ) ^ K)) *
          ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) := hstep1
    _ = (1 / ((S.card : ℝ) ^ K * (S.card : ℝ) ^ K)) *
          ∑ s ∈ piS, ∑ s' ∈ piS, (1 / (K : ℝ)) ^ (2 * q) * 𝔼 ε : Fin K → Bool,
            (∑ j : Fin K, diffTerm s s' j * Cslib.BitString.signVal (ε j)) ^ (2 * q) := by
        congr 1
        rw [show ∑ s ∈ piS, ∑ s' ∈ piS, (g_s s x - g_s s' x) ^ (2 * q) =
            (1 / (2 : ℝ) ^ K) * ∑ ε : Fin K → Bool, ∑ s ∈ piS, ∑ s' ∈ piS,
              ((1 / (K : ℝ)) *
                ∑ j : Fin K, diffTerm s s' j * Cslib.BitString.signVal (ε j)) ^ (2 * q) by
          rw [← sum_congr rfl fun ε _ =>
              rademacher_symmetrization_pow (S := S) (fun u => indSet Mheavy (x - u)) ε,
            sum_const, card_univ, nsmul_eq_mul, hcard_eps, ← mul_assoc,
            one_div_mul_cancel (by positivity), one_mul]]
        simp only [Fintype.expect_eq_sum_div_card, hcard_eps, mul_pow]
        sum_ring
    _ ≤ (1 / ((S.card : ℝ) ^ K * (S.card : ℝ) ^ K)) *
          ∑ _s ∈ piS, ∑ _s' ∈ piS, (6 * (q : ℝ) / (K : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => sum_le_sum fun s' hs' =>
          hkhin s hs s' hs') (by positivity)
    _ = (6 * (q : ℝ) / (K : ℝ)) ^ q := by
        simp only [sum_const, nsmul_eq_mul, hpiS_card]
        field_simp [(pow_ne_zero K hS_pos.ne')]

open scoped Classical in
/-- Double-counting pigeonhole lemma for local Croot–Sisask: given `Gset ⊆ R^K` and `R'` with
`R + R' ⊆ Rpp`, there exists `uStar ∈ Rpp^K` whose fiber `T₀ = {t ∈ R' | uStar - t ∈ Gset}` has
density `|T₀| / |R'| ≥ |Gset| / |Rpp|^K`. -/
lemma croot_sisask_double_count {n M K : ℕ}
    {R R' Rpp : Finset (Vec n M)} (hR'_ne : R'.Nonempty) (hRpp_ne : Rpp.Nonempty)
    (hadd_mem : ∀ r ∈ R, ∀ t ∈ R', r + t ∈ Rpp)
    {Gset : Finset (Fin K → Vec n M)}
    (hG_sub : Gset ⊆ Fintype.piFinset fun _ : Fin K => R) :
    ∃ uStar : Fin K → Vec n M,
      let T₀ := R'.filter fun t => (fun j => uStar j - t) ∈ Gset
      (Gset.card : ℝ) / (Rpp.card : ℝ) ^ K ≤ (T₀.card : ℝ) / (R'.card : ℝ) := by
  dsimp only
  set piRpp := Fintype.piFinset (fun _ : Fin K => Rpp)
  obtain ⟨hpiRpp_card, hpiRpp_ne⟩ := piFinset_const_card_and_nonempty K hRpp_ne (P := piRpp) rfl
  have hR'_pos : (0 : ℝ) < (R'.card : ℝ) := Nat.cast_pos.mpr hR'_ne.card_pos
  have hRpp_pos : (0 : ℝ) < (Rpp.card : ℝ) := Nat.cast_pos.mpr hRpp_ne.card_pos
  let T_of : (Fin K → Vec n M) → Finset (Vec n M) :=
    fun u => R'.filter fun t => (fun j => u j - t) ∈ Gset
  have hmap : ∀ p ∈ Gset ×ˢ R', (fun j => p.fst j + p.snd) ∈ piRpp := fun p hp => by
    rcases mem_product.mp hp with ⟨hs, ht⟩
    exact Fintype.mem_piFinset.mpr fun j => hadd_mem _ (Fintype.mem_piFinset.mp (hG_sub hs) j) _ ht
  have hdouble : ∑ u ∈ piRpp, (T_of u).card = Gset.card * R'.card := by
    have hcard_eq : (Gset ×ˢ R').card =
        ∑ u ∈ piRpp, ((Gset ×ˢ R').filter fun p => (fun j => p.fst j + p.snd) = u).card := by
      rw [← card_biUnion]
      · congr 1
        ext p
        simp only [mem_biUnion, mem_filter]
        exact ⟨fun hp => ⟨fun j => p.fst j + p.snd, hmap p hp, hp, rfl⟩,
          fun ⟨_, _, hp, _⟩ => hp⟩
      · intro u₁ _ u₂ _ hne
        exact disjoint_filter.mpr fun p _ h1 h2 => hne (h1.symm.trans h2)
    rw [← card_product, hcard_eq]
    refine sum_congr rfl fun u _ => card_bij (fun t _ => (fun j => u j - t, t)) ?_ ?_ ?_
    · intro t ht
      rcases mem_filter.mp ht with ⟨htR', htG⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨htG, htR'⟩, funext fun j => sub_add_cancel _ _⟩
    · intro _ _ _ _ h
      exact congrArg Prod.snd h
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpGR, hpeq⟩
      rcases mem_product.mp hpGR with ⟨hpG, hpR'⟩
      have hfst : (fun j => u j - p.snd) = p.fst := funext fun j => by
        rw [← congrFun hpeq j, add_sub_cancel_right]
      exact ⟨p.snd, mem_filter.mpr ⟨hpR', hfst.symm ▸ hpG⟩, Prod.ext hfst rfl⟩
  have hdouble_r : ∑ u ∈ piRpp, ((T_of u).card : ℝ) = (Gset.card : ℝ) * (R'.card : ℝ) := by
    exact_mod_cast hdouble
  obtain ⟨uStar, _, huStar_ge⟩ := exists_le_of_sum_le hpiRpp_ne
    (f := fun _ => (Gset.card : ℝ) * (R'.card : ℝ) / (piRpp.card : ℝ))
    (g := fun u => ((T_of u).card : ℝ)) (by
      rw [sum_const, nsmul_eq_mul, hdouble_r,
        mul_div_cancel₀ _ (by rw [hpiRpp_card]; positivity)])
  refine ⟨uStar, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hR'_pos]
  rw [hpiRpp_card, div_le_iff₀ (by positivity)] at huStar_ge
  linarith

/-- Helper for Lemma 2.5: Markov + pigeonhole extraction of dense `T₀ ⊆ R'` and base tuple
`u_* ∈ (R⁺⁺)^K` such that every `t ∈ T₀` shifts into the good set `𝒢`. -/
lemma local_croot_sisask_good_set {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R ρ_R' : ℝ}
    (hρR_pos : 0 < ρ_R) (hρR'_pos : 0 < ρ_R')
    {S Mheavy : Finset (Vec n M)} (hS_sub : S ⊆ bohr Γ_R ρ_R) (hS_ne : S.Nonempty)
    {k₂ : ℕ} (hk₂ : 9 ≤ k₂)
    (hRpp_card : ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ) ≤
      (5 / 4 : ℝ) * ((bohr Γ_R ρ_R).card : ℝ)) :
    let R := bohr Γ_R ρ_R
    let R' := bohr Γ_R ρ_R'
    let Rpp := bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')
    let σ := (S.card : ℝ) / (R.card : ℝ)
    let δ : ℝ := 1 / (512 * (k₂ : ℝ))
    let q := Nat.ceil (Real.logb 2 (2 / σ))
    let r_cs := 2 * q
    let K := Nat.ceil (24 * (r_cs : ℝ) / δ ^ 2)
    let ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
    let g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
      fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
    1 ≤ q ∧ 1 ≤ K ∧
    ∃ (T₀ : Finset (Vec n M)) (uStar : Fin K → Vec n M),
      T₀ ⊆ R' ∧ T₀.Nonempty ∧
      (1 / 2 : ℝ) * (σ / 2) ^ K ≤ (T₀.card : ℝ) / (R'.card : ℝ) ∧
      ∀ t ∈ T₀, (1 / (Rpp.card : ℝ)) * ∑ x ∈ Rpp, (g_s (fun j => uStar j - t) x - ψ x) ^ r_cs ≤
        (δ / 2) ^ r_cs := by
  classical
  dsimp only
  set R := bohr Γ_R ρ_R
  set R' := bohr Γ_R ρ_R'
  set Rpp := bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')
  set σ := (S.card : ℝ) / (R.card : ℝ)
  set δ : ℝ := 1 / (512 * (k₂ : ℝ))
  set q := Nat.ceil (Real.logb 2 (2 / σ))
  set r_cs := 2 * q
  set K := Nat.ceil (24 * (r_cs : ℝ) / δ ^ 2)
  set ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
  set g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
    fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
  obtain ⟨hR_ne, hR_pos⟩ := bohr_nonempty_and_card_pos Γ_R hρR_pos.le (B := R) rfl
  obtain ⟨hR'_ne, hR'_pos⟩ := bohr_nonempty_and_card_pos Γ_R hρR'_pos.le (B := R') rfl
  obtain ⟨hRpp_ne, hRpp_pos⟩ := bohr_nonempty_and_card_pos Γ_R (ρ := ρ_R + 2 * (k₂ : ℝ) * ρ_R')
    (by positivity) (B := Rpp) rfl
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hσ_pos : 0 < σ := div_pos hS_pos hR_pos
  have hσ_le1 : σ ≤ 1 := subset_density_le_one hS_sub hR_ne
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := one_div_pos.mpr (by positivity)
  have hq_ge1 : 1 ≤ q := by
    have := (rpow_one_div_le_sqrt_two hσ_pos hσ_le1).left
    omega
  have hr_cs_pos : (0 : ℝ) < (r_cs : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ge1 : 1 ≤ K := Nat.ceil_pos.mpr (by positivity)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hq_ge1, hK_ge1, ?_⟩
  -- Step 1: Bound `(6 * q / K) ^ q ≤ (1 / 2) * (δ / 2) ^ r_cs`.
  have hkhin_bd : (6 * (q : ℝ) / (K : ℝ)) ^ q ≤ (1 / 2 : ℝ) * (δ / 2) ^ r_cs := by
    have h6qK : 6 * (q : ℝ) / (K : ℝ) ≤ δ ^ 2 / 8 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 8)]
      have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil (24 * (r_cs : ℝ) / δ ^ 2)) (sq_nonneg δ)
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hδ_pos.ne')] at hmul
      dsimp only [r_cs, K] at hmul ⊢
      cast_linarith [hmul]
    have hpow2 : (δ ^ 2 / 8) ^ q = (1 / 2 : ℝ) ^ q * (δ / 2) ^ r_cs := by
      rw [show r_cs = 2 * q from rfl, pow_mul, ← mul_pow]
      congr 1
      ring
    have hhalf : (1 / 2 : ℝ) ^ q ≤ 1 / 2 := by
      rw [show q = (q - 1) + 1 by omega, pow_succ]
      linarith [pow_le_one₀ (n := q - 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    exact ((pow_le_pow_left₀ (by positivity) h6qK q).trans_eq hpow2).trans
      (mul_le_mul_of_nonneg_right hhalf (by positivity))
  -- Step 2: Average `khintchine_symmetrization_avg` over `x ∈ Rpp` and apply Markov.
  set piS := Fintype.piFinset (fun _ : Fin K => S)
  obtain ⟨hpiS_card, hpiS_ne⟩ := piFinset_const_card_and_nonempty K hS_ne (P := piS) rfl
  let err : (Fin K → Vec n M) → ℝ :=
    fun s => (1 / (Rpp.card : ℝ)) * ∑ x ∈ Rpp, (g_s s x - ψ x) ^ r_cs
  have havg_err : (1 / (piS.card : ℝ)) * ∑ s ∈ piS, err s ≤ (1 / 2 : ℝ) * (δ / 2) ^ r_cs := by
    rw [hpiS_card, show (1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, err s =
        (1 / (Rpp.card : ℝ)) * ∑ x ∈ Rpp,
          ((1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ r_cs) by
      dsimp only [err]
      sum_ring]
    calc
      (1 / (Rpp.card : ℝ)) * ∑ x ∈ Rpp,
          ((1 / ((S.card : ℝ) ^ K)) * ∑ s ∈ piS, (g_s s x - ψ x) ^ r_cs)
        ≤ (1 / (Rpp.card : ℝ)) * ∑ _x ∈ Rpp, ((1 / 2 : ℝ) * (δ / 2) ^ r_cs) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
            (khintchine_symmetrization_avg hS_ne hK_ge1 hq_ge1 x).trans hkhin_bd) (by positivity)
      _ = (1 / 2 : ℝ) * (δ / 2) ^ r_cs := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hRpp_pos.ne', one_mul]
  set Gset := piS.filter fun s => err s ≤ (δ / 2) ^ r_cs
  have hG_card : (1 / 2 : ℝ) * (S.card : ℝ) ^ K ≤ (Gset.card : ℝ) := by
    have hbad := piS.card_filter_mul_le_sum (fun s => ¬err s ≤ (δ / 2) ^ r_cs) err
      (fun _ _ => mul_nonneg (by positivity)
        (sum_nonneg fun _ _ => Even.pow_nonneg ⟨q, two_mul q⟩ _))
      (fun _ _ h => (lt_of_not_ge h).le)
    rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hpiS_ne.card_pos),
      mul_right_comm] at havg_err
    have hB := le_of_mul_le_mul_right (hbad.trans havg_err) (by positivity)
    cast_linarith [piS.card_filter_add_card_filter_not (fun s => err s ≤ (δ / 2) ^ r_cs),
      hpiS_card]
  -- Step 3: Double counting `(Gset ×ˢ R') → (Rpp)^K`.
  have hadd_mem : ∀ r ∈ R, ∀ t ∈ R', r + t ∈ Rpp := fun r hr t ht =>
    bohr_mono Γ_R (by
      have hk1 : (1 : ℝ) ≤ 2 * (k₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k₂)
      linarith only [le_mul_of_one_le_left hρR'_pos.le hk1])
      (add_mem_bohr hr ht)
  have hG_sub : Gset ⊆ Fintype.piFinset (fun _ : Fin K => R) := fun s hs =>
    Fintype.mem_piFinset.mpr fun j => hS_sub (Fintype.mem_piFinset.mp ((filter_subset _ piS) hs) j)
  obtain ⟨uStar, huStar_dens⟩ := croot_sisask_double_count hR'_ne hRpp_ne hadd_mem hG_sub
  set T₀ := R'.filter fun t => (fun j => uStar j - t) ∈ Gset
  have hT₀_dens : (1 / 2 : ℝ) * (σ / 2) ^ K ≤ (T₀.card : ℝ) / (R'.card : ℝ) := by
    have h3 : σ / 2 ≤ (S.card : ℝ) / (Rpp.card : ℝ) := by
      dsimp only [σ]
      rw [div_div, div_le_div_iff₀ (by positivity) hRpp_pos]
      nlinarith only [hRpp_card, hS_pos]
    calc
      (1 / 2 : ℝ) * (σ / 2) ^ K
        ≤ (1 / 2 : ℝ) * ((S.card : ℝ) / (Rpp.card : ℝ)) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 K) (by norm_num)
      _ ≤ (Gset.card : ℝ) / (Rpp.card : ℝ) ^ K := by
          rw [div_pow, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hG_card (by positivity)
      _ ≤ (T₀.card : ℝ) / (R'.card : ℝ) := huStar_dens
  have hT₀_ne : T₀.Nonempty :=
    nonempty_of_div_card_pos (lt_of_lt_of_le (by positivity) hT₀_dens)
  exact ⟨T₀, uStar, filter_subset _ R', hT₀_ne, hT₀_dens,
    fun t ht => (mem_filter.mp (mem_filter.mp ht).right).right⟩

/-- Telescoping Minkowski bound for local Croot–Sisask: `k₂` good shifts from `T₀` perturb
`ψ` by at most `5 / 2048` in `L^{r_cs}(R)`. -/
lemma croot_sisask_telescope_norm {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R ρ_R' : ℝ}
    (hρR_pos : 0 < ρ_R) (hρR'_pos : 0 < ρ_R')
    {S Mheavy : Finset (Vec n M)} (hS_sub : S ⊆ bohr Γ_R ρ_R) (hS_ne : S.Nonempty)
    {k₂ K : ℕ} (hk₂ : 9 ≤ k₂)
    (hRpp_card : ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ) ≤
      (5 / 4 : ℝ) * ((bohr Γ_R ρ_R).card : ℝ))
    {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ bohr Γ_R ρ_R')
    {uStar : Fin K → Vec n M}
    (hT₀_good : ∀ t ∈ T₀,
      (1 / ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ)) *
        ∑ x ∈ bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R'),
          ((1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (x - (uStar j - t)) -
            (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (x - s)) ^
            (2 * Nat.ceil (Real.logb 2 (2 / ((S.card : ℝ) / ((bohr Γ_R ρ_R).card : ℝ))))) ≤
        ((1 / (512 * (k₂ : ℝ))) / 2) ^
          (2 * Nat.ceil (Real.logb 2 (2 / ((S.card : ℝ) / ((bohr Γ_R ρ_R).card : ℝ))))))
    {t t' : Fin k₂ → Vec n M} (ht : ∀ i, t i ∈ T₀) (ht' : ∀ i, t' i ∈ T₀) :
    let R := bohr Γ_R ρ_R
    let r_cs := 2 * Nat.ceil (Real.logb 2 (2 / ((S.card : ℝ) / (R.card : ℝ))))
    let ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
    let w := (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i
    ((1 / (R.card : ℝ)) * ∑ x ∈ R, |ψ (x + w) - ψ x| ^ (r_cs : ℝ)) ^ (1 / (r_cs : ℝ)) ≤
      5 / 2048 := by
  dsimp only
  set R := bohr Γ_R ρ_R
  set Rpp := bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')
  set σ := (S.card : ℝ) / (R.card : ℝ)
  set δ : ℝ := 1 / (512 * (k₂ : ℝ))
  set r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
  set ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
  set g_s : (Fin K → Vec n M) → Vec n M → ℝ :=
    fun s u => (1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (u - s j)
  obtain ⟨hR_ne, hR_pos⟩ := bohr_nonempty_and_card_pos Γ_R hρR_pos.le (B := R) rfl
  obtain ⟨_, hRpp_pos⟩ := bohr_nonempty_and_card_pos Γ_R (ρ := ρ_R + 2 * (k₂ : ℝ) * ρ_R')
    (by positivity) (B := Rpp) rfl
  have hσ_pos : 0 < σ := div_pos (Nat.cast_pos.mpr hS_ne.card_pos) hR_pos
  have hr_ge2 : 2 ≤ r_cs :=
    (rpow_one_div_le_sqrt_two hσ_pos (subset_density_le_one hS_sub hR_ne)).left
  have hr_gt1 : (1 : ℝ) < (r_cs : ℝ) := by exact_mod_cast (by omega : 1 < r_cs)
  have hr_pos : (0 : ℝ) < (r_cs : ℝ) := lt_trans zero_lt_one hr_gt1
  have hr_even : Even r_cs := ⟨Nat.ceil (Real.logb 2 (2 / σ)), two_mul _⟩
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := one_div_pos.mpr (by positivity)
  let Wseq : ℕ → Vec n M := fun m => ∑ i ∈ range m, if h : i < k₂ then t ⟨i, h⟩ - t' ⟨i, h⟩ else 0
  have hW_zero : Wseq 0 = 0 := sum_range_zero _
  have hW_succ : ∀ m (hm : m < k₂), Wseq (m + 1) = Wseq m + (t ⟨m, hm⟩ - t' ⟨m, hm⟩) :=
    fun m hm => by simp only [Wseq, sum_range_succ, hm, dite_true]
  have hW_mem : ∀ m ≤ k₂, ∀ x ∈ R, x + Wseq m ∈ Rpp := fun m hm x hx => by
    have hW_bohr : Wseq m ∈ bohr Γ_R ((2 * (m : ℝ)) * ρ_R') := by
      induction m with
      | zero =>
        rw [hW_zero, Nat.cast_zero, mul_zero, zero_mul]
        exact zero_mem_bohr Γ_R le_rfl
      | succ m ih =>
        rw [hW_succ m (by omega)]
        refine bohr_mono Γ_R (by cast_linarith)
          (add_mem_bohr (ih (by omega)) (sub_mem_bohr (hT₀_sub (ht _)) (hT₀_sub (ht' _))))
    exact bohr_mono Γ_R (by
      have hm' : (m : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hm
      nlinarith only [hρR'_pos, hm'])
      (add_mem_bohr hx hW_bohr)
  let lpNormR : (Vec n M → ℝ) → ℝ := fun f =>
    ((1 / (R.card : ℝ)) * ∑ x ∈ R, |f x| ^ (r_cs : ℝ)) ^ (1 / (r_cs : ℝ))
  have lpNormR_add_le : ∀ f g, lpNormR (fun x => f x + g x) ≤ lpNormR f + lpNormR g :=
    fun f g => minkowski_avg hR_ne f g hr_gt1.le
  have lpNormR_neg : ∀ f, lpNormR (fun x => -f x) = lpNormR f := fun f => by
    simp only [lpNormR, abs_neg]
  have hbound_err : ∀ (t₁ : Vec n M), t₁ ∈ T₀ → ∀ (z : Vec n M), (∀ x ∈ R, x + z ∈ Rpp) →
      lpNormR (fun x => g_s (fun j => uStar j - t₁) (x + z) - ψ (x + z)) ≤
        ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * (δ / 2) := fun t₁ ht₁ z hz => by
    let diff : Vec n M → ℝ := fun y => g_s (fun j => uStar j - t₁) y - ψ y
    have hsum_le : ∑ x ∈ R, |diff (x + z)| ^ (r_cs : ℝ) ≤ ∑ y ∈ Rpp, diff y ^ r_cs := by
      rw [show ∑ x ∈ R, |diff (x + z)| ^ (r_cs : ℝ) = ∑ y ∈ R.image (· + z), diff y ^ r_cs by
        rw [sum_image (fun _ _ _ _ h => add_right_cancel h)]
        exact sum_congr rfl fun _ _ => by rw [Real.rpow_natCast, hr_even.pow_abs]]
      exact sum_le_sum_of_subset_of_nonneg (fun y hy => by
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩; exact hz x hx)
        (fun _ _ _ => hr_even.pow_nonneg _)
    have hmul_le : (1 / (R.card : ℝ)) * ∑ x ∈ R, |diff (x + z)| ^ (r_cs : ℝ) ≤
        ((Rpp.card : ℝ) / (R.card : ℝ)) * (δ / 2) ^ r_cs :=
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
        ((show (1 / (R.card : ℝ)) * ∑ y ∈ Rpp, diff y ^ r_cs = ((Rpp.card : ℝ) / (R.card : ℝ)) *
            ((1 / (Rpp.card : ℝ)) * ∑ y ∈ Rpp, diff y ^ r_cs) by
          field_simp [hR_pos.ne', hRpp_pos.ne']).trans_le
          (mul_le_mul_of_nonneg_left (hT₀_good t₁ ht₁) (by positivity)))
    exact (Real.rpow_le_rpow (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
      hmul_le (by positivity)).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity), one_div, ← Real.rpow_natCast,
          Real.rpow_rpow_inv (by positivity) hr_pos.ne'])
  have htele : ∀ m ≤ k₂,
      lpNormR (fun x => ψ (x + Wseq m) - ψ x) ≤
        (m : ℝ) * (((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * δ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [lpNormR, hW_zero, add_zero, sub_self, abs_zero, Real.zero_rpow hr_pos.ne',
        sum_const_zero, mul_zero, Real.zero_rpow (one_div_pos.mpr hr_pos).ne', Nat.cast_zero,
        zero_mul, le_rfl]
    | succ m ih =>
      intro hm
      have hm_lt : m < k₂ := by omega
      let f1 : Vec n M → ℝ :=
        fun x => -(g_s (fun j => uStar j - t' ⟨m, hm_lt⟩) (x + Wseq (m + 1)) - ψ (x + Wseq (m + 1)))
      let f2 : Vec n M → ℝ :=
        fun x => g_s (fun j => uStar j - t ⟨m, hm_lt⟩) (x + Wseq m) - ψ (x + Wseq m)
      have hstep_eq : (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) = fun x => f1 x + f2 x :=
        funext fun x => by
          have hge : g_s (fun j => uStar j - t ⟨m, hm_lt⟩) (x + Wseq m) =
              g_s (fun j => uStar j - t' ⟨m, hm_lt⟩) (x + Wseq (m + 1)) := by
            rw [hW_succ m hm_lt]
            dsimp only [g_s]
            refine congrArg _ (sum_congr rfl fun j _ => congrArg (indSet Mheavy) ?_)
            ext i
            simp only [Pi.add_apply, Pi.sub_apply]
            ring
          dsimp only [f1, f2]
          linarith only [hge]
      have hstep_norm : lpNormR (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) ≤
          ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * δ := by
        rw [hstep_eq]
        have htri := lpNormR_add_le f1 f2
        rw [lpNormR_neg] at htri
        linarith only [htri,
          hbound_err (t' ⟨m, hm_lt⟩) (ht' _) (Wseq (m + 1)) (hW_mem (m + 1) hm),
          hbound_err (t ⟨m, hm_lt⟩) (ht _) (Wseq m) (hW_mem m (by omega))]
      have htri := lpNormR_add_le (fun x => ψ (x + Wseq (m + 1)) - ψ (x + Wseq m))
        (fun x => ψ (x + Wseq m) - ψ x)
      rw [show (fun x => (ψ (x + Wseq (m + 1)) - ψ (x + Wseq m)) + (ψ (x + Wseq m) - ψ x)) =
          fun x => ψ (x + Wseq (m + 1)) - ψ x from funext fun _ => by ring] at htri
      cast_linarith [htri, hstep_norm, ih (by omega)]
  have hWk₂ : Wseq k₂ = (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i := by
    rw [← sum_sub_distrib]
    dsimp only [Wseq]
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp only [i.isLt, dite_true, Fin.eta]
  have hpow_le : ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) ≤ 5 / 4 := by
    have hdiv : (Rpp.card : ℝ) / (R.card : ℝ) ≤ 5 / 4 := (div_le_iff₀ hR_pos).mpr hRpp_card
    calc
      ((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ))
        ≤ (5 / 4 : ℝ) ^ (1 / (r_cs : ℝ)) := Real.rpow_le_rpow (by positivity) hdiv (by positivity)
      _ ≤ (5 / 4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hr_pos).mpr hr_gt1.le)
      _ = 5 / 4 := Real.rpow_one _
  have hkδ : (k₂ : ℝ) * ((5 / 4 : ℝ) * δ) = 5 / 2048 := by
    dsimp only [δ]
    field_simp [hk₂_pos.ne']
    ring
  calc
    lpNormR (fun x => ψ (x + ((∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) - ψ x)
      ≤ (k₂ : ℝ) * (((Rpp.card : ℝ) / (R.card : ℝ)) ^ (1 / (r_cs : ℝ)) * δ) :=
        hWk₂ ▸ htele k₂ le_rfl
    _ ≤ (k₂ : ℝ) * ((5 / 4 : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hδ_pos.le) hk₂_pos.le
    _ = 5 / 2048 := hkδ

/-- Helper for Lemma 2.5: telescoping Minkowski + Hölder almost-periodicity step for any
`w = ∑ t_i - ∑ t'_i` with `t_i, t'_i ∈ T₀`. -/
lemma croot_sisask_ap_step {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R ρ_R' : ℝ}
    (hρR_pos : 0 < ρ_R) (hρR'_pos : 0 < ρ_R')
    {S Mheavy : Finset (Vec n M)} (hS_sub : S ⊆ bohr Γ_R ρ_R) (hS_ne : S.Nonempty)
    (hheavy : (127 / 128 : ℝ) <
      (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s'))
    {k₂ K : ℕ} (hk₂ : 9 ≤ k₂)
    (hRpp_card : ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ) ≤
      (5 / 4 : ℝ) * ((bohr Γ_R ρ_R).card : ℝ))
    {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ bohr Γ_R ρ_R')
    {uStar : Fin K → Vec n M}
    (hT₀_good : ∀ t ∈ T₀,
      (1 / ((bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')).card : ℝ)) *
        ∑ x ∈ bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R'),
          ((1 / (K : ℝ)) * ∑ j : Fin K, indSet Mheavy (x - (uStar j - t)) -
            (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (x - s)) ^
            (2 * Nat.ceil (Real.logb 2 (2 / ((S.card : ℝ) / ((bohr Γ_R ρ_R).card : ℝ))))) ≤
        ((1 / (512 * (k₂ : ℝ))) / 2) ^
          (2 * Nat.ceil (Real.logb 2 (2 / ((S.card : ℝ) / ((bohr Γ_R ρ_R).card : ℝ))))))
    {t t' : Fin k₂ → Vec n M} (ht : ∀ i, t i ∈ T₀) (ht' : ∀ i, t' i ∈ T₀) :
    (63 / 64 : ℝ) <
      (1 / ((S.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s' + ((∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) := by
  set R := bohr Γ_R ρ_R
  set σ := (S.card : ℝ) / (R.card : ℝ)
  set r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
  set ψ : Vec n M → ℝ := fun u => (1 / (S.card : ℝ)) * ∑ s ∈ S, indSet Mheavy (u - s)
  set w := (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i
  obtain ⟨hR_ne, hR_pos⟩ := bohr_nonempty_and_card_pos Γ_R hρR_pos.le (B := R) rfl
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hσ_pos : 0 < σ := div_pos hS_pos hR_pos
  have hσ_le1 : σ ≤ 1 := subset_density_le_one hS_sub hR_ne
  have hr_ge2 : 2 ≤ r_cs := (rpow_one_div_le_sqrt_two hσ_pos hσ_le1).left
  have hr_gt1 : (1 : ℝ) < (r_cs : ℝ) := by exact_mod_cast (by omega : 1 < r_cs)
  have hnorm_w := croot_sisask_telescope_norm hρR_pos hρR'_pos hS_sub hS_ne hk₂ hRpp_card hT₀_sub
    hT₀_good ht ht'
  let q_cs : ℝ := Real.conjExponent (r_cs : ℝ)
  have hpq : ((r_cs : ℝ)).HolderConjugate q_cs := Real.HolderConjugate.conjExponent hr_gt1
  have havg_ind : (1 / (R.card : ℝ)) * ∑ x ∈ R, indSet S x ≤ σ := by
    have hsum : ∑ x ∈ R, indSet S x = (S.card : ℝ) := by
      simpa only [mul_one, sum_const, nsmul_eq_mul] using
        sum_indSet_mul_subset hS_sub (fun _ => (1 : ℝ))
    rw [hsum, one_div_mul_eq_div]
  have hLq := lp_norm_scaled_indSet_le_sqrt_two hσ_pos hσ_le1 hpq havg_ind
  have hhold := Finset.expect_mul_le_rpow_mul_rpow R
    (f := fun x => |ψ (x + w) - ψ x|) (g := fun x => σ⁻¹ * indSet S x)
    (fun _ _ => abs_nonneg _) (fun _ _ => mul_nonneg (by positivity) (indSet_nonneg _ _)) hpq
  simp only [expect_eq_one_div_card_mul_sum] at hhold
  have hdiff_S : |(1 / (S.card : ℝ)) * ∑ s ∈ S, (ψ (s + w) - ψ s)| < 1 / 128 := by
    have hrew_S : (1 / (S.card : ℝ)) * ∑ s ∈ S, (ψ (s + w) - ψ s) =
        (1 / (R.card : ℝ)) * ∑ x ∈ R, (ψ (x + w) - ψ x) * (σ⁻¹ * indSet S x) := by
      have hinner : ∑ x ∈ R, (ψ (x + w) - ψ x) * (σ⁻¹ * indSet S x) =
          σ⁻¹ * ∑ s ∈ S, (ψ (s + w) - ψ s) := by
        rw [← sum_indSet_mul_subset hS_sub (fun x => ψ (x + w) - ψ x), mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [hinner]
      dsimp only [σ]
      field_simp [hR_pos.ne', hS_pos.ne']
    rw [hrew_S, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (R.card : ℝ))]
    have habs_sum :
        (1 / (R.card : ℝ)) * |∑ x ∈ R, (ψ (x + w) - ψ x) * (σ⁻¹ * indSet S x)| ≤
          (1 / (R.card : ℝ)) * ∑ x ∈ R, |ψ (x + w) - ψ x| * (σ⁻¹ * indSet S x) :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _))]))
        (by positivity)
    have h1 : (1 / (R.card : ℝ)) * ∑ x ∈ R, |ψ (x + w) - ψ x| * (σ⁻¹ * indSet S x) ≤
        ((1 / (R.card : ℝ)) * ∑ x ∈ R, |ψ (x + w) - ψ x| ^ (r_cs : ℝ)) ^ (1 / (r_cs : ℝ)) *
          ((1 / (R.card : ℝ)) * ∑ x ∈ R, (σ⁻¹ * indSet S x) ^ q_cs) ^ (1 / q_cs) := hhold
    have hsqrt2 : Real.sqrt 2 < 3 / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hLq_nn : 0 ≤ ((1 / (R.card : ℝ)) * ∑ x ∈ R, (σ⁻¹ * indSet S x) ^ q_cs) ^ (1 / q_cs) :=
      Real.rpow_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
        Real.rpow_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _)) _)) _
    exact (habs_sum.trans h1).trans_lt
      ((mul_le_mul hnorm_w hLq hLq_nn (by norm_num)).trans_lt
        ((mul_lt_mul_of_pos_left hsqrt2 (by norm_num)).trans (by norm_num)))
  have hpsi_avg_eq : ∀ z : Vec n M,
      (1 / (S.card : ℝ)) * ∑ s ∈ S, ψ (s + z) =
        (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s' + z) := fun z => by
    dsimp only [ψ]
    rw [← mul_sum, ← mul_assoc, one_div_mul_one_div, sq]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      congrArg (indSet Mheavy) (by abel))
  have hdiff_eq :
      (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s' + w) -
        (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, indSet Mheavy (s - s') =
        (1 / (S.card : ℝ)) * ∑ s ∈ S, (ψ (s + w) - ψ s) := by
    have h0 := hpsi_avg_eq 0
    simp only [add_zero] at h0
    rw [← hpsi_avg_eq w, ← h0, ← mul_sub, ← sum_sub_distrib]
  linarith only [hheavy, hdiff_eq, (abs_lt.mp hdiff_S).left]

open scoped Classical in
/-- Lemma 2.5: Sub-Gaussian Khintchine & `k₂`-fold local Croot–Sisask almost-periodicity. -/
lemma lemma_2_5_croot_sisask {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R ρ_R' : ℝ}
    (hregR : IsRegularBohr Γ_R ρ_R) (hregR' : IsRegularBohr Γ_R ρ_R')
    {B₂ : Finset (Vec n M)} {a₂ : Vec n M → ℝ}
    (haa_nn : ∀ z, 0 ≤ corrB B₂ a₂ a₂ z)
    {S : Finset (Vec n M)} (hS_sub : S ⊆ bohr Γ_R ρ_R) (hS_ne : S.Nonempty)
    {k₂ : ℕ} (hk₂ : 9 ≤ k₂)
    (hρR'_hi : ρ_R' ≤
      (1 / (16 * (k₂ : ℝ) * 200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R)
    (hheavy : (127 / 128 : ℝ) <
      (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
        indSet (univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z) (s - s')) :
    let R := bohr Γ_R ρ_R
    let R' := bohr Γ_R ρ_R'
    let σ := (S.card : ℝ) / (R.card : ℝ)
    let δ : ℝ := 1 / (512 * (k₂ : ℝ))
    let r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
    let K := Nat.ceil (24 * (r_cs : ℝ) / δ ^ 2)
    ∃ (T₀ : Finset (Vec n M)) (z₀ : Vec n M),
      T₀ ⊆ R' ∧ T₀.Nonempty ∧
      (1 / 2 : ℝ) * (σ / 2) ^ K ≤ (T₀.card : ℝ) / (R'.card : ℝ) ∧
      1 + (1 / 128 : ℝ) <
        (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
          ∑ t ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
            ∑ t' ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
              corrB B₂ a₂ a₂ (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
  classical
  dsimp only
  set R := bohr Γ_R ρ_R
  set R' := bohr Γ_R ρ_R'
  set Rpp := bohr Γ_R (ρ_R + 2 * (k₂ : ℝ) * ρ_R')
  set Mheavy : Finset (Vec n M) := univ.filter fun z => (33 / 32 : ℝ) < corrB B₂ a₂ a₂ z
  obtain ⟨_, _, hD_pos⟩ := max_one_card_bounds Γ_R
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpp_card : (Rpp.card : ℝ) ≤ (5 / 4 : ℝ) * (R.card : ℝ) := by
    refine (regularBohr_card_add_lt_five_fourth hregR hregR'.left (by positivity : (0 : ℝ) < 2 * k₂)
      ((mul_le_mul_of_nonneg_left hρR'_hi (by positivity)).trans ?_)).le
    rw [show 2 * (k₂ : ℝ) * ((1 / (16 * (k₂ : ℝ) * 200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R) =
        (1 / (8 * 200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R by
      field_simp [hk₂_pos.ne', hD_pos.ne']
      ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) hregR.left.le
  obtain ⟨_, _, T₀, uStar, hT₀_sub, hT₀_ne, hT₀_dens, hT₀_good⟩ :=
    local_croot_sisask_good_set (Mheavy := Mheavy) hregR.left hregR'.left hS_sub hS_ne hk₂ hRpp_card
  set piT := Fintype.piFinset (fun _ : Fin k₂ => T₀)
  obtain ⟨hpiT_card, hpiT_ne⟩ := piFinset_const_card_and_nonempty k₂ hT₀_ne (P := piT) rfl
  have hT₀_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT₀_ne.card_pos
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  let F : Vec n M × Vec n M → ℝ := fun p =>
    (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
      ∑ t ∈ piT, ∑ t' ∈ piT,
        indSet Mheavy ((p.fst - p.snd) + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)
  have havg_all : (63 / 64 : ℝ) < (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, F (s, s') := by
    have hpt : ∀ t ∈ piT, ∀ t' ∈ piT,
        (63 / 64 : ℝ) < (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
            indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) :=
      fun t ht t' ht' =>
        (croot_sisask_ap_step hregR.left hregR'.left hS_sub hS_ne hheavy hk₂ hRpp_card hT₀_sub
          hT₀_good (fun i => Fintype.mem_piFinset.mp ht i)
          (fun i => Fintype.mem_piFinset.mp ht' i)).trans_eq
          (congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
            congrArg (indSet Mheavy) (by abel)))
    have hsum_gt : ∑ _t ∈ piT, ∑ _t' ∈ piT, (63 / 64 : ℝ) <
        ∑ t ∈ piT, ∑ t' ∈ piT, ((1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S,
          indSet Mheavy ((s - s') + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) :=
      sum_lt_sum_of_nonempty hpiT_ne fun t ht =>
        sum_lt_sum_of_nonempty hpiT_ne fun t' ht' => hpt t ht t' ht'
    have hmul := mul_lt_mul_of_pos_left hsum_gt
      (by positivity : (0 : ℝ) < 1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂))
    rw [show (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
        ∑ _t ∈ piT, ∑ _t' ∈ piT, (63 / 64 : ℝ) = 63 / 64 by
      simp only [sum_const, nsmul_eq_mul, hpiT_card]
      field_simp [pow_ne_zero k₂ hT₀_pos.ne'],
      show (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) * _ =
        (1 / ((S.card : ℝ) ^ 2)) * ∑ s ∈ S, ∑ s' ∈ S, F (s, s') by dsimp only [F]; sum_ring] at hmul
    exact hmul
  -- Pigeonhole `(s₀, s₀') ∈ S ×ˢ S` and set `z₀ := s₀ - s₀'`.
  have hsumF_gt : ∑ _p ∈ S ×ˢ S, (63 / 64 : ℝ) < ∑ p ∈ S ×ˢ S, F p := by
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, ← sq, sum_product]
    have hmul := mul_lt_mul_of_pos_left havg_all (sq_pos_of_pos hS_pos)
    rwa [← mul_assoc, mul_one_div_cancel (sq_pos_of_pos hS_pos).ne', one_mul] at hmul
  obtain ⟨p₀, _, hp₀_gt⟩ := exists_lt_of_sum_lt hsumF_gt
  set z₀ := p₀.fst - p₀.snd
  refine ⟨T₀, z₀, hT₀_sub, hT₀_ne, hT₀_dens, ?_⟩
  -- Multiply by `33 / 32` on `Mheavy` (and `0 ≤ corrB` elsewhere) to obtain `> 1 + 1 / 128`.
  have hpt_le : ∀ z : Vec n M, (33 / 32 : ℝ) * indSet Mheavy z ≤ corrB B₂ a₂ a₂ z := fun z => by
    by_cases hm : z ∈ Mheavy
    · simpa only [indSet, hm, ite_true, mul_one] using (mem_filter.mp hm).right.le
    · simpa only [indSet, hm, ite_false, mul_zero] using haa_nn z
  calc
    1 + (1 / 128 : ℝ) < (33 / 32 : ℝ) * (63 / 64 : ℝ) := by norm_num
    _ < (33 / 32 : ℝ) * F p₀ := mul_lt_mul_of_pos_left hp₀_gt (by norm_num)
    _ = (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
          ∑ t ∈ piT, ∑ t' ∈ piT,
            (33 / 32 : ℝ) * indSet Mheavy (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
          dsimp only [F, z₀]
          rw [mul_left_comm, mul_sum]
          congr 1; refine sum_congr rfl fun t _ => by rw [mul_sum]
    _ ≤ (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
          ∑ t ∈ piT, ∑ t' ∈ piT,
            corrB B₂ a₂ a₂ (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i) := by
          refine mul_le_mul_of_nonneg_left
            (sum_le_sum fun t _ => sum_le_sum fun t' _ => hpt_le _) (by positivity)

/-! ### Section 7: Lemma 2.6 — Smoothed Riesz-Product Local Chang & Bohr Density Increment -/

lemma convPow_indProb_props {n M : ℕ} [NeZero M] {Γ : Finset (Vec n M)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (m : ℕ) :
    let B := bohr Γ ρ
    (∀ x, 0 ≤ convPow (indProb B) m x) ∧
    (∑ x : Vec n M, convPow (indProb B) m x = 1) ∧
    (∀ x, x ∉ bohr Γ ((m : ℝ) * ρ) → convPow (indProb B) m x = 0) := by
  dsimp only
  set B := bohr Γ ρ
  have hB_ne : B.Nonempty := bohr_nonempty Γ hρ
  induction m with
  | zero =>
    refine ⟨fun x => by dsimp only [convPow]; split_ifs <;> norm_num, ?_, ?_⟩
    · dsimp only [convPow]
      rw [sum_eq_single 0]
      · simp only [ite_true]
      · intro x _ hx; simp only [hx, ite_false]
      · intro h; exact (h (mem_univ 0)).elim
    · intro x hx
      dsimp only [convPow]
      have hne : x ≠ 0 := by
        intro h0
        subst h0
        exact hx (zero_mem_bohr Γ (by simp))
      simp only [hne, ite_false]
  | succ m ih =>
    rcases ih with ⟨hnn, hsum, hsupp⟩
    refine ⟨fun x => convG_nonneg hnn (indProb_nonneg B) x, ?_, ?_⟩
    · rw [convPow, sum_convG, hsum, sum_indProb hB_ne, mul_one]
    · intro x hx
      rw [convPow, convG]
      refine sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ bohr Γ ((m : ℝ) * ρ)
      · have hxy : x - y ∉ B := by
          intro hmem
          have hadd := add_mem_bohr hy hmem
          rw [add_sub_cancel] at hadd
          have hrad : (m : ℝ) * ρ + ρ = ((m + 1 : ℕ) : ℝ) * ρ := by push_cast; ring
          rw [hrad] at hadd
          exact hx hadd
        have h0 : indProb B (x - y) = 0 := by dsimp only [indProb]; simp only [hxy, ite_false]
        rw [h0, mul_zero]
      · rw [hsupp y hy, zero_mul]

/-- Properties of the smoothed Riesz weight `W := μ_{R⁺} *_G μ_{B₁}^{(2 * q)}`. -/
lemma smoothed_W_props {n M : ℕ} [NeZero M] {Γ_R : Finset (Vec n M)} {ρ_R' ρ_B1 : ℝ}
    (hρR' : 0 ≤ ρ_R') (hρB1 : 0 ≤ ρ_B1) (q : ℕ) :
    let R' := bohr Γ_R ρ_R'
    let B₁ := bohr Γ_R ρ_B1
    let Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
    let W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
    (∀ x, 0 ≤ W x) ∧
    (∑ x : Vec n M, W x = 1) ∧
    (∀ x ∈ R', W x = 1 / (Rp.card : ℝ)) ∧
    (∀ ξ : Vec n M, fourier W ξ = fourier (indProb Rp) ξ * (fourier (indProb B₁) ξ) ^ (2 * q)) := by
  dsimp only
  set R' := bohr Γ_R ρ_R'
  set B₁ := bohr Γ_R ρ_B1
  set Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
  set W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
  have hRp_ne : Rp.Nonempty := bohr_nonempty Γ_R
    (add_nonneg hρR' (mul_nonneg (Nat.cast_nonneg _) hρB1))
  obtain ⟨hcp_nn, hcp_sum, hcp_supp⟩ := convPow_indProb_props (Γ := Γ_R) hρB1 (2 * q)
  refine ⟨fun x => convG_nonneg (indProb_nonneg Rp) hcp_nn x, ?_, ?_, ?_⟩
  · dsimp only [W]; rw [sum_convG, sum_indProb hRp_ne, hcp_sum, mul_one]
  · intro x hx
    dsimp only [W]
    rw [convG_comm, convG]
    have hterm : ∀ y : Vec n M,
        convPow (indProb B₁) (2 * q) y * indProb Rp (x - y) =
          convPow (indProb B₁) (2 * q) y * (1 / (Rp.card : ℝ)) := by
      intro y
      by_cases hy : y ∈ bohr Γ_R (((2 * q : ℕ) : ℝ) * ρ_B1)
      · have hxy : x - y ∈ Rp := sub_mem_bohr hx hy
        dsimp only [indProb]; simp only [hxy, ite_true]
      · rw [hcp_supp y hy, zero_mul, zero_mul]
    rw [sum_congr rfl fun y _ => hterm y, ← sum_mul, hcp_sum, one_mul]
  · intro ξ
    dsimp only [W]; rw [fourier_convG, fourier_convPow]

lemma norm_one_sub_char_add {n M : ℕ} [NeZero M] (γ₁ γ₂ x : Vec n M) :
    ‖1 - char (γ₁ + γ₂) x‖ ≤ ‖1 - char γ₁ x‖ + ‖1 - char γ₂ x‖ := by
  rw [char_add_left]
  have hrew : (1 : ℂ) - char γ₁ x * char γ₂ x =
      (1 - char γ₁ x) + char γ₁ x * (1 - char γ₂ x) := by ring
  rw [hrew]
  calc
    ‖(1 - char γ₁ x) + char γ₁ x * (1 - char γ₂ x)‖
      ≤ ‖1 - char γ₁ x‖ + ‖char γ₁ x * (1 - char γ₂ x)‖ := norm_add_le _ _
    _ = ‖1 - char γ₁ x‖ + ‖1 - char γ₂ x‖ := by rw [norm_mul, norm_char, one_mul]

lemma norm_one_sub_char_neg {n M : ℕ} [NeZero M] (γ x : Vec n M) :
    ‖1 - char (-γ) x‖ = ‖1 - char γ x‖ := by
  rw [char_neg_left]
  have h : (1 : ℂ) - starRingEnd ℂ (char γ x) = starRingEnd ℂ (1 - char γ x) := by
    rw [map_sub, map_one]
  rw [h, RCLike.norm_conj]

lemma norm_one_sub_char_le {n M : ℕ} [NeZero M] (γ x : Vec n M) :
    ‖1 - char γ x‖ ≤ 2 * Real.pi * torusNorm (innerG γ x) := by
  rw [char, Cslib.Fourier.zmodPiChar_apply]
  exact norm_one_sub_stdAddChar_le (innerG γ x)

lemma norm_one_sub_char_sum_le {n M : ℕ} [NeZero M] {ι : Type*} (S : Finset ι)
    (f : ι → Vec n M) (x : Vec n M) :
    ‖1 - char (∑ i ∈ S, f i) x‖ ≤ ∑ i ∈ S, ‖1 - char (f i) x‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty, char_zero_left, sub_self, norm_zero, le_rfl]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (norm_one_sub_char_add (f a) (∑ i ∈ s, f i) x).trans (add_le_add le_rfl ih)

open scoped Classical in
/-- Lemma 2.6 Step 1: large-spectrum mass `∑_{γ ∈ Δ} |f̃₂(γ)|² > 2^{-18} |B₂| |G|`. -/
lemma lemma_2_6_step1_large_spectrum {n M : ℕ} [NeZero M]
    {B₂ A₂ T₀ : Finset (Vec n M)} (hB₂ : B₂.Nonempty) (hA₂_sub : A₂ ⊆ B₂) (hA₂_ne : A₂.Nonempty)
    (hT₀ : T₀.Nonempty) {k₂ : ℕ} (z₀ : Vec n M)
    (hk₂_lb : 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / ((A₂.card : ℝ) / (B₂.card : ℝ))) ≤ (k₂ : ℝ))
    (hcorr : 1 + (1 / 128 : ℝ) <
      (1 / ((T₀.card : ℝ) ^ k₂ * (T₀.card : ℝ) ^ k₂)) *
        ∑ t ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
          ∑ t' ∈ Fintype.piFinset (fun _ : Fin k₂ => T₀),
            corrB B₂ (fun x => ((A₂.card : ℝ) / (B₂.card : ℝ))⁻¹ * indSet A₂ x)
              (fun x => ((A₂.card : ℝ) / (B₂.card : ℝ))⁻¹ * indSet A₂ x)
              (z₀ + (∑ i : Fin k₂, t i) - ∑ i : Fin k₂, t' i)) :
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let f₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x - indSet B₂ x
    let Δ : Finset (Vec n M) :=
      univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖
    (2 : ℝ) ^ (-18 : ℤ) <
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 := by
  classical
  dsimp only
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set b₂ : Vec n M → ℝ := indSet B₂
  set f₂ : Vec n M → ℝ := fun x => a₂ x - b₂ x
  set Δ : Finset (Vec n M) := univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖
  have hB₂_pos : (0 : ℝ) < (B₂.card : ℝ) := Nat.cast_pos.mpr hB₂.card_pos
  have hα₂_pos : 0 < α₂ := div_pos (Nat.cast_pos.mpr hA₂_ne.card_pos) hB₂_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  have hdrop (S : Finset (Vec n M)) (g : Vec n M → ℝ) :
      ∑ γ ∈ S, ‖fourier g γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
        ∑ γ ∈ S, ‖fourier g γ‖ ^ 2 :=
    sum_le_sum fun γ _ => mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (norm_fourier_indProb_le_one hT₀ γ))
  -- Step 1a: Plancherel upper bound on `corrB B₂ a₂ a₂`.
  have hplanch : 1 + (1 / 128 : ℝ) <
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
        ∑ γ : Vec n M, ‖fourier a₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
    have hmul := mul_le_mul_of_nonneg_left (plancherel_kfold_corr a₂ hT₀ k₂ z₀)
      (by positivity : (0 : ℝ) ≤ 1 / (B₂.card : ℝ))
    refine hcorr.trans_le ((show _ = _ by
        dsimp only [corrB]
        sum_ring).symm.trans_le
      (hmul.trans_eq (by sum_ring)))
  -- Step 1b: Split `a₂ = b₂ + f₂` with `‖u + v‖² ≤ (1 + 1 / 256) ‖u‖² + 257 ‖v‖²`.
  have hb₂_mass :
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤ 1 := by
    have hpar : (1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 = (B₂.card : ℝ) := by
      rw [← parseval b₂, sum_congr rfl fun x _ => show b₂ x ^ 2 = indSet B₂ x by
        dsimp only [b₂, indSet]
        split_ifs <;> norm_num, sum_indSet]
    calc
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * _
        ≤ (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hdrop univ b₂) (by positivity)
      _ = (1 / (B₂.card : ℝ)) * (B₂.card : ℝ) := by rw [← hpar, ← mul_assoc, one_div_mul_one_div]
      _ = 1 := one_div_mul_cancel hB₂_pos.ne'
  have hf₂_full : (2 : ℝ) ^ (-17 : ℤ) <
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
        ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
    have hcs_split :
        ∑ γ : Vec n M, ‖fourier a₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
          (1 + 1 / 256 : ℝ) *
              ∑ γ : Vec n M, ‖fourier b₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) +
            257 * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun γ _ => ?_
      have hadd : fourier a₂ γ = fourier b₂ γ + fourier f₂ γ := by
        rw [show a₂ = fun x => b₂ x + f₂ x from funext fun x => (add_sub_cancel (b₂ x) (a₂ x)).symm,
          fourier_add]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hadd ▸ norm_add_le _ _) 2
      have hnorm : ‖fourier a₂ γ‖ ^ 2 ≤
          (1 + 1 / 256 : ℝ) * ‖fourier b₂ γ‖ ^ 2 + 257 * ‖fourier f₂ γ‖ ^ 2 := by
        nlinarith only [hsq, sq_nonneg (‖fourier b₂ γ‖ / 16 - 16 * ‖fourier f₂ γ‖)]
      exact (mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)
    have hmul_c := mul_le_mul_of_nonneg_left hcs_split
      (by positivity : (0 : ℝ) ≤ 1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n)))
    linarith only [hplanch, hb₂_mass, hmul_c,
      show (2 : ℝ) ^ (-17 : ℤ) < (1 / 256 : ℝ) / 257 by norm_num]
  -- Step 1c: Parseval on `f₂` gives `(1 / (|B₂| |G|)) ∑ |f̃₂|² ≤ α₂⁻¹`.
  have hf₂_parseval :
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 ≤ α₂⁻¹ := by
    rw [← one_div_mul_one_div, mul_assoc, ← parseval f₂,
      sum_sq_balanced_ind hA₂_sub hB₂ (α₂ := α₂) hα₂_pos rfl,
      ← mul_assoc, one_div_mul_cancel hB₂_pos.ne', one_mul]
    exact sub_le_self _ zero_le_one
  -- Step 1d: Outside `Δ`, `‖μ̃_{T₀}(γ)‖ ^ (2 * k₂) ≤ 2^{-18} α₂`, contributing `≤ 2^{-18}`.
  have h2k2_le : (1 / 2 : ℝ) ^ (2 * k₂) ≤ (2 : ℝ) ^ (-18 : ℤ) * α₂ := by
    have hpow : 1 / α₂ ≤ (2 : ℝ) ^ (((2 * k₂ : ℕ) : ℝ) + ((-18 : ℤ) : ℝ)) :=
      (Real.logb_le_iff_le_rpow one_lt_two (one_div_pos.mpr hα₂_pos)).mp (by
        rw [Nat.cast_mul, Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat]
        linarith only [hk₂_lb])
    rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_intCast, div_le_iff₀ hα₂_pos] at hpow
    rw [one_div_pow, div_le_iff₀ (by positivity)]
    rwa [mul_assoc, mul_comm ((2 : ℝ) ^ (2 * k₂))] at hpow
  have hout :
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) *
          ∑ γ ∈ Δᶜ, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
        (2 : ℝ) ^ (-18 : ℤ) := by
    have hsum_le : ∑ γ ∈ Δᶜ, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂) ≤
        ((2 : ℝ) ^ (-18 : ℤ) * α₂) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 := by
      rw [mul_sum]
      refine (sum_le_sum fun γ hγ => ?_).trans (sum_le_univ_sum_of_nonneg fun _ => by positivity)
      have hlt : ‖fourier (indProb T₀) γ‖ ≤ 1 / 2 :=
        (not_le.mp (by simpa only [Δ, mem_compl, mem_filter, mem_univ, true_and] using hγ)).le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg _) hlt (2 * k₂)).trans h2k2_le) (sq_nonneg _)
    calc
      (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * _
        ≤ ((2 : ℝ) ^ (-18 : ℤ) * α₂) *
            ((1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2) :=
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
      _ ≤ ((2 : ℝ) ^ (-18 : ℤ) * α₂) * α₂⁻¹ :=
          mul_le_mul_of_nonneg_left hf₂_parseval (by positivity)
      _ = (2 : ℝ) ^ (-18 : ℤ) := by rw [mul_assoc, mul_inv_cancel₀ hα₂_pos.ne', mul_one]
  -- Combine `Δ` and `Δᶜ`.
  have hin_c := mul_le_mul_of_nonneg_left (hdrop Δ f₂)
    (by positivity : (0 : ℝ) ≤ 1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n)))
  rw [← Finset.sum_add_sum_compl Δ
      (fun γ => ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb T₀) γ‖ ^ (2 * k₂)), mul_add] at hf₂_full
  linarith only [hf₂_full, hout, hin_c,
    show (2 : ℝ) ^ (-17 : ℤ) - (2 : ℝ) ^ (-18 : ℤ) = (2 : ℝ) ^ (-18 : ℤ) by norm_num]

/-- `θ`-dissociation of `Λ` relative to the smoothed weight `W`: every nonzero `{-1, 0, 1}`-linear
combination `ξ` of `Λ` satisfies `‖W̃(ξ)‖ ≤ θ`. -/
def IsThetaDissociated {n M : ℕ} [NeZero M] (W : Vec n M → ℝ) (θ : ℝ)
    (Λ : Finset (Vec n M)) : Prop :=
  ∀ ε : Vec n M → ℤ, (∀ γ ∈ Λ, ε γ = -1 ∨ ε γ = 0 ∨ ε γ = 1) →
    (∃ γ ∈ Λ, ε γ ≠ 0) → ‖fourier W (∑ γ ∈ Λ, ε γ • γ)‖ ≤ θ

lemma IsThetaDissociated.mono {n M : ℕ} [NeZero M] {W : Vec n M → ℝ} {θ : ℝ}
    {Λ₀ Λ : Finset (Vec n M)} (hsub : Λ₀ ⊆ Λ) (hΛ : IsThetaDissociated W θ Λ) :
    IsThetaDissociated W θ Λ₀ := by
  classical
  intro ε hε_vals ⟨γ₀, hγ₀, hnz⟩
  let extε : Vec n M → ℤ := fun γ => if γ ∈ Λ₀ then ε γ else 0
  have hsum : ∑ γ ∈ Λ₀, ε γ • γ = ∑ γ ∈ Λ, extε γ • γ := by
    rw [sum_congr rfl fun γ hγ => show ε γ • γ = extε γ • γ by simp only [extε, hγ, ite_true]]
    exact sum_subset hsub fun γ _ hnot => by simp only [extε, hnot, ite_false, zero_smul]
  rw [hsum]
  exact hΛ extε (fun γ _ => by
    dsimp only [extε]; split_ifs with h; exacts [hε_vals γ h, Or.inr (Or.inl rfl)])
    ⟨γ₀, hsub hγ₀, by simp only [extε, hγ₀, ite_true]; exact hnz⟩

/-- Smoothed Riesz-product upper bound: if `Λ` is `(5/4)^{-|Λ|}`-dissociated relative to a
probability weight `W` and `‖ω γ‖ = 1` on `Λ`, then
`∑ x, W x * ∏ γ ∈ Λ, (1 + (1 / 4) * (ω γ * char γ x).re) < 2`. -/
lemma riesz_product_weighted_sum_lt_two {n M : ℕ} [NeZero M]
    {W : Vec n M → ℝ} (hW_nn : ∀ x, 0 ≤ W x) (hW_sum : ∑ x : Vec n M, W x = 1)
    {Λ : Finset (Vec n M)} (hΛ_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(Λ.card : ℤ))) Λ)
    {ω : Vec n M → ℂ} (hω_norm : ∀ γ ∈ Λ, ‖ω γ‖ = 1) :
    ∑ x : Vec n M, W x * ∏ γ ∈ Λ, (1 + (1 / 4 : ℝ) * (ω γ * char γ x).re) < 2 := by
  classical
  set q := Λ.card
  set θ : ℝ := (5 / 4 : ℝ) ^ (-(q : ℤ))
  let u : Vec n M → Vec n M → ℝ := fun γ x => (1 / 4 : ℝ) * (ω γ * char γ x).re
  let P : Vec n M → ℝ := fun x => ∏ γ ∈ Λ, (1 + u γ x)
  have hP_pos : ∀ x : Vec n M, 0 < P x := fun x => prod_pos fun γ hγ => by
    have hre : |(ω γ * char γ x).re| ≤ 1 := by
      simpa only [norm_mul, hω_norm γ hγ, norm_char, mul_one] using
        Complex.abs_re_le_norm (ω γ * char γ x)
    dsimp only [u]
    linarith [(abs_le.mp hre).left]
  let sv : Fin 3 → ℤ | 0 => -1 | 1 => 0 | 2 => 1
  let c : Vec n M → Fin 3 → ℂ := fun γ => fun
    | 0 => (1 / 8 : ℂ) * starRingEnd ℂ (ω γ) | 1 => 1 | 2 => (1 / 8 : ℂ) * ω γ
  have hfac : ∀ γ ∈ Λ, ∀ x : Vec n M,
      ((1 + u γ x : ℝ) : ℂ) = ∑ k : Fin 3, c γ k * char (sv k • γ) x := fun γ _ x => by
    rw [Fin.sum_univ_three]
    simp only [u, c, sv, zero_smul, one_smul, neg_smul, char_zero_left, char_neg_left, mul_one]
    push_cast
    rw [Complex.re_eq_add_conj (ω γ * char γ x), map_mul]
    ring
  have hP_exp : ∀ x : Vec n M,
      ((P x : ℝ) : ℂ) = ∑ ε : Λ → Fin 3,
        (∏ γ : Λ, c γ.val (ε γ)) * char (∑ γ : Λ, sv (ε γ) • γ.val) x := fun x => by
    dsimp only [P]
    rw [Complex.ofReal_prod, ← prod_coe_sort Λ (fun γ => ((1 + u γ x : ℝ) : ℂ)),
      prod_congr rfl fun γ _ => hfac γ.val γ.property x, Fintype.prod_sum]
    exact sum_congr rfl fun ε _ => by rw [prod_mul_distrib, char_sum_left]
  have hsum_C :
      ((∑ x : Vec n M, W x * P x : ℝ) : ℂ) =
        ∑ ε : Λ → Fin 3,
          (∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val)) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, hP_exp, fourier_eq_sum, char_neg_left, Complex.conj_conj]
    sum_ring
  let ε0 : Λ → Fin 3 := fun _ => 1
  have hprod1 : ∏ γ : Λ, c γ.val (ε0 γ) = 1 := prod_eq_one fun _ _ => rfl
  have hε0_val : (∏ γ : Λ, c γ.val (ε0 γ)) * fourier W (-(∑ γ : Λ, sv (ε0 γ) • γ.val)) = 1 := by
    rw [hprod1, sum_eq_zero fun _ _ => zero_smul _ _, neg_zero, fourier_zero, hW_sum, one_mul,
      Complex.ofReal_one]
  have hnorm_sum_c : ∑ ε : Λ → Fin 3, ‖∏ γ : Λ, c γ.val (ε γ)‖ = (5 / 4 : ℝ) ^ q := by
    rw [sum_congr rfl fun ε _ => norm_prod _ _,
      (Fintype.prod_sum (fun (γ : Λ) (k : Fin 3) => ‖c γ.val k‖)).symm,
      prod_congr rfl fun γ _ => show (∑ k : Fin 3, ‖c γ.val k‖) = 5 / 4 by
        rw [Fin.sum_univ_three]
        simp only [c, norm_mul, RCLike.norm_conj, hω_norm γ.val γ.property, mul_one, norm_one]
        norm_num,
      prod_const, card_univ, Fintype.card_coe]
  have hbound_C : ‖((∑ x : Vec n M, W x * P x : ℝ) : ℂ)‖ ≤ 1 + θ * ((5 / 4 : ℝ) ^ q - 1) := by
    rw [hsum_C, ← add_sum_erase univ _ (mem_univ ε0), hε0_val]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ?_
    have hterm_le : ∀ ε ∈ univ.erase ε0,
        ‖(∏ γ : Λ, c γ.val (ε γ)) * fourier W (-(∑ γ : Λ, sv (ε γ) • γ.val))‖ ≤
          θ * ‖∏ γ : Λ, c γ.val (ε γ)‖ := fun ε hε => by
      rw [norm_mul, fourier_neg_freq, RCLike.norm_conj, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      let extε : Vec n M → ℤ := fun γ => if h : γ ∈ Λ then sv (ε ⟨γ, h⟩) else 0
      have hext_vals : ∀ γ ∈ Λ, extε γ = -1 ∨ extε γ = 0 ∨ extε γ = 1 := fun γ hγ => by
        simp only [extε, hγ, dite_true]
        match ε ⟨γ, hγ⟩ with
        | 0 | 1 | 2 => simp [sv]
      have hext_nz : ∃ γ ∈ Λ, extε γ ≠ 0 := by
        have hex : ∃ γ : Λ, ε γ ≠ 1 := by
          by_contra hall
          push Not at hall
          exact (mem_erase.mp hε).left (funext hall)
        obtain ⟨γ, hγne⟩ := hex
        refine ⟨γ.val, γ.property, ?_⟩
        simp only [extε, γ.property, dite_true]
        match h : ε γ with
        | 0 | 2 => simp [sv]
        | 1 => exact (hγne h).elim
      rw [show ∑ γ : Λ, sv (ε γ) • γ.val = ∑ γ ∈ Λ, extε γ • γ by
        rw [← sum_coe_sort Λ (fun γ => extε γ • γ)]
        exact sum_congr rfl fun γ _ => by simp only [extε, γ.property, dite_true]]
      exact hΛ_diss extε hext_vals hext_nz
    calc
      ‖∑ ε ∈ univ.erase ε0, _‖ ≤ ∑ ε ∈ univ.erase ε0, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ ε ∈ univ.erase ε0, θ * ‖∏ γ : Λ, c γ.val (ε γ)‖ := sum_le_sum hterm_le
      _ = θ * ((5 / 4 : ℝ) ^ q - 1) := by
          rw [← mul_sum]
          congr 1
          have hsplit := add_sum_erase univ (fun ε : Λ → Fin 3 => ‖∏ γ : Λ, c γ.val (ε γ)‖)
            (mem_univ ε0)
          rw [hnorm_sum_c, hprod1, norm_one] at hsplit
          linarith
  have hWP_nn : 0 ≤ ∑ x : Vec n M, W x * P x :=
    sum_nonneg fun x _ => mul_nonneg (hW_nn x) (hP_pos x).le
  rw [Complex.norm_real, Real.norm_of_nonneg hWP_nn] at hbound_C
  have hθ_cancel : θ * (5 / 4 : ℝ) ^ q = 1 := by
    rw [← zpow_natCast (5 / 4 : ℝ) q, ← zpow_add₀ (by norm_num : (5 / 4 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero]
  have hθ_pos : 0 < θ := zpow_pos (by norm_num) _
  linarith [mul_sub θ ((5 / 4 : ℝ) ^ q) 1]

/-- Lemma 2.6 Step 2a (smoothed Riesz-product local Chang size bound):
no `(5/4)^{-q}`-dissociated subset `Λ ⊆ Δ` has cardinality `q = ⌊16 ln(5 / (2 τ))⌋ + 1`. -/
lemma lemma_2_6_step2_riesz_bound {n M : ℕ} [NeZero M]
    {T₀ R' : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ R') (hT₀_ne : T₀.Nonempty)
    {Rp_card : ℕ} (hRp_pos : (0 : ℝ) < (Rp_card : ℝ))
    (hRp_lt : (Rp_card : ℝ) < (5 / 4 : ℝ) * (R'.card : ℝ))
    {W : Vec n M → ℝ} (hW_nn : ∀ x, 0 ≤ W x) (hW_sum : ∑ x : Vec n M, W x = 1)
    (hW_flat : ∀ x ∈ R', W x = 1 / (Rp_card : ℝ))
    {Λ : Finset (Vec n M)}
    (hΛ_large : ∀ γ ∈ Λ, (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖)
    (hΛ_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(Λ.card : ℤ))) Λ) :
    Λ.card ≤ Nat.floor (16 * Real.log (5 / (2 * ((T₀.card : ℝ) / (R'.card : ℝ))))) := by
  classical
  set τ := (T₀.card : ℝ) / (R'.card : ℝ)
  set q := Λ.card
  have hT₀_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT₀_ne.card_pos
  have hR'_pos : (0 : ℝ) < (R'.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hT₀_ne.card_pos (card_le_card hT₀_sub))
  have hτ_pos : 0 < τ := div_pos hT₀_pos hR'_pos
  let ω : Vec n M → ℂ := fun γ => fourier (indProb T₀) γ / (‖fourier (indProb T₀) γ‖ : ℂ)
  let u : Vec n M → Vec n M → ℝ := fun γ x => (1 / 4 : ℝ) * (ω γ * char γ x).re
  let P : Vec n M → ℝ := fun x => ∏ γ ∈ Λ, (1 + u γ x)
  have hω_norm : ∀ γ ∈ Λ, ‖ω γ‖ = 1 := fun γ hγ => by
    have hpos : 0 < ‖fourier (indProb T₀) γ‖ := lt_of_lt_of_le (by norm_num) (hΛ_large γ hγ)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have hu_bdd : ∀ γ ∈ Λ, ∀ x : Vec n M, |u γ x| ≤ 1 / 4 := fun γ hγ x => by
    have hre : |(ω γ * char γ x).re| ≤ 1 := by
      simpa only [norm_mul, hω_norm γ hγ, norm_char, mul_one] using
        Complex.abs_re_le_norm (ω γ * char γ x)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith only [hre]
  have h1u_pos : ∀ γ ∈ Λ, ∀ x : Vec n M, 0 < 1 + u γ x := fun γ hγ x => by
    linarith only [(abs_le.mp (hu_bdd γ hγ x)).left]
  have hP_pos : ∀ x : Vec n M, 0 < P x := fun x => prod_pos fun γ hγ => h1u_pos γ hγ x
  -- Lower bound `𝔼_{x ∈ T₀}[u γ x] = (1 / 4) * ‖μ̃_{T₀}(γ)‖ ≥ 1 / 8`.
  have hu_avg : ∀ γ ∈ Λ, (1 / 8 : ℝ) ≤ (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, u γ x := fun γ hγ => by
    have hpos : 0 < ‖fourier (indProb T₀) γ‖ := lt_of_lt_of_le (by norm_num) (hΛ_large γ hγ)
    have hc : (1 / (T₀.card : ℂ)) * ∑ x ∈ T₀, (ω γ * char γ x) =
        ((‖fourier (indProb T₀) γ‖ : ℝ) : ℂ) := by
      rw [← mul_sum, mul_left_comm, (conj_fourier_indProb T₀ γ).symm]
      dsimp only [ω]
      rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
      push_cast
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re, show (1 / (T₀.card : ℂ)) = (((1 / (T₀.card : ℝ)) : ℝ) : ℂ) by
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast],
      Complex.re_ofReal_mul, Complex.re_sum] at hre
    have heq : (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, u γ x = (1 / 4 : ℝ) * ‖fourier (indProb T₀) γ‖ := by
      dsimp only [u]
      rw [← mul_sum, mul_left_comm, hre]
    linarith only [heq, hΛ_large γ hγ]
  -- Lower bound `q / 16 ≤ 𝔼_{x ∈ T₀}[log P x]` via `Real.neg_sub_sq_le_log_one_sub`.
  have hlog_lb : (q : ℝ) / 16 ≤ (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, Real.log (P x) := by
    have hpt : ∀ x ∈ T₀, ∑ γ ∈ Λ, (u γ x - (u γ x) ^ 2) ≤ Real.log (P x) := fun x _ => by
      rw [Real.log_prod fun γ hγ => (h1u_pos γ hγ x).ne']
      refine sum_le_sum fun γ hγ => ?_
      simpa only [neg_neg, neg_sq, sub_neg_eq_add] using
        Real.neg_sub_sq_le_log_one_sub (y := -(u γ x))
          (by linarith only [(abs_le.mp (hu_bdd γ hγ x)).left])
    calc
      (q : ℝ) / 16 = ∑ _γ ∈ Λ, (1 / 16 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ γ ∈ Λ, ((1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, (u γ x - (u γ x) ^ 2)) :=
          sum_le_sum fun γ hγ => by
            rw [sum_sub_distrib, mul_sub]
            have hsq : (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, (u γ x) ^ 2 ≤ 1 / 16 := by
              calc
                (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, (u γ x) ^ 2
                  ≤ (1 / (T₀.card : ℝ)) * ∑ _x ∈ T₀, (1 / 16 : ℝ) :=
                    mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => by
                      have hb := abs_le.mp (hu_bdd γ hγ x)
                      nlinarith only [hb.left, hb.right]) (by positivity)
                _ = 1 / 16 := by
                    rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hT₀_pos.ne',
                      one_mul]
            linarith only [hu_avg γ hγ, hsq]
      _ = (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, ∑ γ ∈ Λ, (u γ x - (u γ x) ^ 2) := by sum_ring
      _ ≤ (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, Real.log (P x) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hpt) (by positivity)
  have hWP_lt2 : ∑ x : Vec n M, W x * P x < 2 :=
    riesz_product_weighted_sum_lt_two hW_nn hW_sum hΛ_diss hω_norm
  -- Compare `𝔼_{x ∈ T₀}[P x] < 5 / (2 * τ)` with `q / 16 ≤ log (𝔼_{x ∈ T₀}[P x])`.
  have hEP_lt : (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, P x < 5 / (2 * τ) := by
    have hflat_lt : (1 / (Rp_card : ℝ)) * ∑ x ∈ T₀, P x < 2 := by
      rw [mul_sum, sum_congr rfl fun x hx =>
        show (1 / (Rp_card : ℝ)) * P x = W x * P x by rw [hW_flat x (hT₀_sub hx)]]
      exact (sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hW_nn x) (hP_pos x).le).trans_lt hWP_lt2
    have hT₀_P_lt : ∑ x ∈ T₀, P x < 2 * (Rp_card : ℝ) := by
      have h2 := mul_lt_mul_of_pos_left hflat_lt hRp_pos
      rwa [← mul_assoc, mul_one_div_cancel hRp_pos.ne', one_mul, mul_comm (Rp_card : ℝ) 2] at h2
    calc
      (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, P x
        < (1 / (T₀.card : ℝ)) * (2 * ((5 / 4 : ℝ) * (R'.card : ℝ))) :=
          mul_lt_mul_of_pos_left (hT₀_P_lt.trans (mul_lt_mul_of_pos_left hRp_lt (by norm_num)))
            (by positivity)
      _ = 5 / (2 * τ) := by
          dsimp only [τ]
          field_simp [hT₀_pos.ne', hR'_pos.ne']
          ring
  have hEP_pos : 0 < (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, P x :=
    mul_pos (by positivity) (sum_pos (fun x _ => hP_pos x) hT₀_ne)
  have hlog_avg : (1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, Real.log (P x) ≤
      Real.log ((1 / (T₀.card : ℝ)) * ∑ x ∈ T₀, P x) := by
    simpa only [smul_eq_mul, ← mul_sum] using
      strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := T₀) (w := fun _ => (1 / (T₀.card : ℝ)))
        (p := P) (fun _ _ => by positivity)
        (by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hT₀_pos.ne']) (fun x _ => hP_pos x)
  exact Nat.le_floor (by
    linarith only [hlog_lb.trans_lt (hlog_avg.trans_lt (Real.log_lt_log hEP_pos hEP_lt))])

/-- Helper for Lemma 2.6 Step 2b: shift estimate `‖1 - χ_ξ(x)‖ * ‖μ̃_{B₁}(ξ)‖ ≤ 1 / 32` for
`x ∈ bohr Γ_R ρ_new` with `ρ_new ≤ ρ_B1 / (32 * 200 * max 1 |Γ_R|)`. -/
lemma norm_one_sub_char_mul_fourier_bohr_le {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_B1 ρ_new : ℝ} (hregB1 : IsRegularBohr Γ_R ρ_B1)
    (hρ_new_pos : 0 < ρ_new)
    (hρ_new_B1 : ρ_new ≤ ρ_B1 / (32 * 200 * max (1 : ℝ) (Γ_R.card : ℝ)))
    (ξ : Vec n M) {x : Vec n M} (hx : x ∈ bohr Γ_R ρ_new) :
    ‖1 - char ξ x‖ * ‖fourier (indProb (bohr Γ_R ρ_B1)) ξ‖ ≤ 1 / 32 := by
  set B₁ := bohr Γ_R ρ_B1
  set d : ℝ := (Γ_R.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨hD_ge1, hd_le_D, hD_pos⟩ := max_one_card_bounds Γ_R
  obtain ⟨hB₁_ne, hB₁_pos⟩ := bohr_nonempty_and_card_pos Γ_R hregB1.left.le rfl
  set η_x : ℝ := ρ_new / ρ_B1
  have hη_nn : 0 ≤ η_x := div_nonneg hρ_new_pos.le hregB1.left.le
  have hη_hi : η_x ≤ 1 / (32 * 200 * D) := by
    dsimp only [η_x]; rw [div_le_iff₀ hregB1.left]
    exact hρ_new_B1.trans_eq (by ring)
  have hη_reg : η_x ≤ 1 / (100 * D) := hη_hi.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hx_neg : -x ∈ bohr Γ_R (η_x * ρ_B1) := by
    rw [div_mul_cancel₀ _ hregB1.left.ne']
    exact neg_mem_bohr hx
  have hmul_eq : (1 - char ξ x) * fourier (indProb B₁) ξ =
      ∑ u : Vec n M, ((indProb B₁ u - indProb B₁ (u + x) : ℝ) : ℂ) *
        starRingEnd ℂ (char ξ u) := by
    rw [sub_mul, one_mul, ← fourier_translate, fourier_eq_sum, fourier_eq_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => by
      push_cast
      ring
  rw [← norm_mul, hmul_eq]
  calc
    ‖∑ u : Vec n M, ((indProb B₁ u - indProb B₁ (u + x) : ℝ) : ℂ) *
        starRingEnd ℂ (char ξ u)‖
      ≤ ∑ u : Vec n M, ‖((indProb B₁ u - indProb B₁ (u + x) : ℝ) : ℂ) *
          starRingEnd ℂ (char ξ u)‖ := norm_sum_le _ _
    _ = (1 / (B₁.card : ℝ)) * ∑ u : Vec n M,
          |(if u ∈ B₁ then (1 : ℝ) else 0) - (if u - (-x) ∈ B₁ then 1 else 0)| := by
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, norm_char, mul_one,
          sub_neg_eq_add]
        dsimp only [indProb]
        have hrew : (if u ∈ B₁ then 1 / (B₁.card : ℝ) else 0) -
            (if u + x ∈ B₁ then 1 / (B₁.card : ℝ) else 0) =
            (1 / (B₁.card : ℝ)) *
              ((if u ∈ B₁ then (1 : ℝ) else 0) - (if u + x ∈ B₁ then 1 else 0)) := by
          split_ifs <;> ring
        rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B₁.card : ℝ))]
    _ ≤ (1 / (B₁.card : ℝ)) * (200 * d * η_x * (B₁.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (card_bohr_symmDiff_le hregB1 hη_nn hη_reg hx_neg)
          (by positivity)
    _ = 200 * d * η_x := by
        have hc : (1 / (B₁.card : ℝ)) * (B₁.card : ℝ) = 1 := one_div_mul_cancel hB₁_pos.ne'
        linear_combination (200 * d * η_x) * hc
    _ ≤ 200 * d * (1 / (32 * 200 * D)) := mul_le_mul_of_nonneg_left hη_hi (by positivity)
    _ = (d / D) * (1 / 32) := by field_simp [hD_pos.ne']
    _ ≤ 1 * (1 / 32) :=
        mul_le_mul_of_nonneg_right ((div_le_one hD_pos).mpr hd_le_D) (by norm_num)
    _ = 1 / 32 := one_mul _

/-- Pointwise character flatness from maximal `θ`-dissociation: if `Λ ⊆ Δ` is a maximal
`(5/4)^{-q}`-dissociated subset relative to `W = μ_{Rp} *_G μ_{B₁}^{*(2q)}`, then every `γ ∈ Δ`
satisfies `‖1 - char γ x‖ < 1 / 4` on `bohr (Γ_R ∪ Λ) ρ_new`. -/
lemma norm_one_sub_char_lt_quarter_of_max_diss {n M : ℕ} [NeZero M]
    {Γ_R Δ Λ Rp : Finset (Vec n M)} {ρ_B1 ρ_new : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hRp_ne : Rp.Nonempty) (hregB1 : IsRegularBohr Γ_R ρ_B1)
    (hρ_new_pos : 0 < ρ_new)
    (hρ_new_B1 : ρ_new ≤ ρ_B1 / (32 * 200 * max (1 : ℝ) (Γ_R.card : ℝ)))
    (hρ_new_Λ : ρ_new ≤ 1 / (64 * max (1 : ℝ) (Λ.card : ℝ)))
    {W : Vec n M → ℝ}
    (hW_fourier : ∀ ξ, fourier W ξ =
      fourier (indProb Rp) ξ * fourier (indProb (bohr Γ_R ρ_B1)) ξ ^ (2 * q))
    (hΛ_diss : IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(q : ℤ))) Λ)
    (hΛ_max : ∀ γ ∈ Δ, γ ∉ Λ →
      ¬IsThetaDissociated W ((5 / 4 : ℝ) ^ (-(q : ℤ))) (insert γ Λ))
    {γ : Vec n M} (hγ : γ ∈ Δ) {x : Vec n M} (hx : x ∈ bohr (Γ_R ∪ Λ) ρ_new) :
    ‖1 - char γ x‖ < 1 / 4 := by
  classical
  set B₁ := bohr Γ_R ρ_B1
  set B_new := bohr (Γ_R ∪ Λ) ρ_new
  set θ : ℝ := (5 / 4 : ℝ) ^ (-(q : ℤ))
  have hpi7 : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have hchar_lam : ∀ lam ∈ Λ, ‖1 - char lam x‖ ≤ 2 * Real.pi * ρ_new := fun lam hlam =>
    (norm_one_sub_char_le lam x).trans (mul_le_mul_of_nonneg_left
      ((mem_bohr.mp hx) lam (mem_union_right Γ_R hlam)) (by positivity))
  by_cases hγ0 : γ = 0
  · subst hγ0
    rw [char_zero_left, sub_self, norm_zero]
    norm_num
  · by_cases hγΛ : γ ∈ Λ
    · have hρ64 : ρ_new ≤ 1 / 64 := hρ_new_Λ.trans ((div_le_div_iff₀ (by positivity)
        (by norm_num : (0 : ℝ) < 64)).mpr (by linarith only [le_max_left (1 : ℝ) (Λ.card : ℝ)]))
      nlinarith only [hchar_lam γ hγΛ, hρ64, hpi7, hρ_new_pos]
    · have hnot_diss := hΛ_max γ hγ hγΛ
      unfold IsThetaDissociated at hnot_diss
      push Not at hnot_diss
      obtain ⟨ε, hε_vals, hε_nz, hW_gt⟩ := hnot_diss
      have hεγ_nz : ε γ ≠ 0 := by
        intro h0
        obtain ⟨lam, hlam, hnz⟩ := hε_nz
        have hnzΛ : ∃ lam ∈ Λ, ε lam ≠ 0 := by
          rcases mem_insert.mp hlam with rfl | hmem
          · exact (hnz h0).elim
          · exact ⟨lam, hmem, hnz⟩
        rw [sum_insert hγΛ, h0, zero_smul, zero_add] at hW_gt
        linarith [hΛ_diss ε (fun lam hlam => hε_vals lam (mem_insert_of_mem hlam)) hnzΛ]
      set ξ := ∑ lam ∈ insert γ Λ, ε lam • lam
      have hB1_gt : (4 / 5 : ℝ) < ‖fourier (indProb B₁) ξ‖ := by
        have hWf : ‖fourier W ξ‖ ≤ ‖fourier (indProb B₁) ξ‖ ^ (2 * q) := by
          rw [hW_fourier ξ, norm_mul, norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
            (norm_fourier_indProb_le_one hRp_ne ξ)
        have hpow_gt : ((4 / 5 : ℝ) ^ 2) ^ q < (‖fourier (indProb B₁) ξ‖ ^ 2) ^ q := by
          have hθ_gt : ((4 / 5 : ℝ) ^ 2) ^ q < θ := by
            rw [show θ = ((4 / 5 : ℝ)) ^ q by
              dsimp only [θ]; rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num]
            exact pow_lt_pow_left₀ (by norm_num : (4 / 5 : ℝ) ^ 2 < 4 / 5) (by positivity)
              (by omega)
          exact hθ_gt.trans (hW_gt.trans_le (by rwa [← pow_mul]))
        exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
          (lt_of_pow_lt_pow_left₀ q (sq_nonneg _) hpow_gt)
      have hξ_lt : ‖1 - char ξ x‖ < 5 / 128 := by
        have h1 := norm_one_sub_char_mul_fourier_bohr_le hregB1 hρ_new_pos hρ_new_B1 ξ
          (bohr_antitone subset_union_left ρ_new hx)
        nlinarith only [h1, hB1_gt, norm_nonneg (1 - char ξ x)]
      have hεγ_pm : ε γ = 1 ∨ ε γ = -1 := by
        rcases hε_vals γ (mem_insert_self γ Λ) with h | h | h
        · exact Or.inr h
        · exact (hεγ_nz h).elim
        · exact Or.inl h
      have hγ_decomp : γ = ε γ • ξ + ∑ lam ∈ Λ, (-(ε γ * ε lam)) • lam := by
        rw [show ξ = ε γ • γ + ∑ lam ∈ Λ, ε lam • lam from sum_insert hγΛ, smul_add,
          Finset.smul_sum, add_assoc, ← sum_add_distrib,
          sum_eq_zero fun lam _ => by rw [smul_smul, neg_smul, add_neg_cancel], add_zero, smul_smul]
        rcases hεγ_pm with h | h <;> simp [h]
      have hεξ_eq : ‖1 - char (ε γ • ξ) x‖ = ‖1 - char ξ x‖ := by
        rcases hεγ_pm with h1 | hm1
        · rw [h1, one_smul]
        · rw [hm1, neg_smul, one_smul, norm_one_sub_char_neg]
      have hlam_bound : ∀ lam ∈ Λ,
          ‖1 - char ((-(ε γ * ε lam)) • lam) x‖ ≤ 2 * Real.pi * ρ_new := fun lam hlam => by
        rcases hεγ_pm with hε1 | hε1 <;>
          rcases hε_vals lam (mem_insert_of_mem hlam) with h | h | h <;>
          simp only [hε1, h, mul_neg, mul_one, mul_zero, neg_neg, neg_zero, one_smul, neg_smul,
            zero_smul, norm_one_sub_char_neg, char_zero_left, sub_self, norm_zero]
        all_goals first | exact hchar_lam lam hlam | positivity
      have hΛ_sum_lt : (Λ.card : ℝ) * (2 * Real.pi * ρ_new) < 7 / 64 := by
        have h1 : (Λ.card : ℝ) * ρ_new ≤ 1 / 64 := by
          calc
            (Λ.card : ℝ) * ρ_new ≤ (Λ.card : ℝ) * (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hρ_new_Λ (Nat.cast_nonneg _)
            _ = ((Λ.card : ℝ) / max (1 : ℝ) (Λ.card : ℝ)) * (1 / 64) := by ring
            _ ≤ 1 * (1 / 64) := mul_le_mul_of_nonneg_right
                ((div_le_one (by positivity)).mpr (le_max_right _ _)) (by norm_num)
            _ = 1 / 64 := one_mul _
        nlinarith only [h1, hpi7, Real.pi_pos]
      calc
        ‖1 - char γ x‖
          = ‖1 - char (ε γ • ξ + ∑ lam ∈ Λ, (-(ε γ * ε lam)) • lam) x‖ := by rw [← hγ_decomp]
        _ ≤ ‖1 - char (ε γ • ξ) x‖ +
              ‖1 - char (∑ lam ∈ Λ, (-(ε γ * ε lam)) • lam) x‖ := norm_one_sub_char_add _ _ x
        _ ≤ ‖1 - char ξ x‖ + ∑ lam ∈ Λ, ‖1 - char ((-(ε γ * ε lam)) • lam) x‖ := by
              rw [hεξ_eq]; exact add_le_add le_rfl (norm_one_sub_char_sum_le Λ _ x)
        _ ≤ ‖1 - char ξ x‖ + ∑ _lam ∈ Λ, (2 * Real.pi * ρ_new) :=
              add_le_add le_rfl (sum_le_sum hlam_bound)
        _ = ‖1 - char ξ x‖ + (Λ.card : ℝ) * (2 * Real.pi * ρ_new) := by rw [sum_const, nsmul_eq_mul]
        _ < 5 / 128 + 7 / 64 := add_lt_add hξ_lt hΛ_sum_lt
        _ < 1 / 4 := by norm_num

open scoped Classical in
/-- Lemma 2.6 Step 2b: maximal `θ`-dissociated subset `Λ ⊆ Δ` + character flatness
`‖μ̃_{B_new}(γ)‖ > 3 / 4` on `Δ`. -/
lemma lemma_2_6_step2_maximal_chang {n M : ℕ} [NeZero M]
    {Γ_R : Finset (Vec n M)} {ρ_R' ρ_B1 : ℝ}
    (hregR' : IsRegularBohr Γ_R ρ_R') (hregB1 : IsRegularBohr Γ_R ρ_B1)
    {T₀ : Finset (Vec n M)} (hT₀_sub : T₀ ⊆ bohr Γ_R ρ_R') (hT₀_ne : T₀.Nonempty)
    (hρB1_hi : ρ_B1 ≤
      (1 / (8 * ((Nat.floor (16 * Real.log (5 / (2 * ((T₀.card : ℝ) /
        ((bohr Γ_R ρ_R').card : ℝ))))) + 1 : ℕ) : ℝ) *
        200 * max (1 : ℝ) (Γ_R.card : ℝ))) * ρ_R')
    {ρ_cap : ℝ} (hρ_cap_pos : 0 < ρ_cap) :
    let R' := bohr Γ_R ρ_R'
    let τ := (T₀.card : ℝ) / (R'.card : ℝ)
    let Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
    let Δ : Finset (Vec n M) :=
      univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖
    ∃ (Λ : Finset (Vec n M)) (ρ_new : ℝ),
      Λ ⊆ Δ ∧ Λ.card ≤ Rmax ∧
      IsRegularBohr (Γ_R ∪ Λ) ρ_new ∧
      (1 / 2 : ℝ) * min (ρ_B1 / (32 * 200 * max (1 : ℝ) (Γ_R.card : ℝ)))
        (min (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) ρ_cap) ≤ ρ_new ∧
      ρ_new ≤ min (ρ_B1 / (32 * 200 * max (1 : ℝ) (Γ_R.card : ℝ)))
        (min (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) ρ_cap) ∧
      ∀ γ ∈ Δ, (3 / 4 : ℝ) < ‖fourier (indProb (bohr (Γ_R ∪ Λ) ρ_new)) γ‖ := by
  classical
  dsimp only
  set R' := bohr Γ_R ρ_R'
  set B₁ := bohr Γ_R ρ_B1
  set τ := (T₀.card : ℝ) / (R'.card : ℝ)
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
  set q := Rmax + 1
  set Δ : Finset (Vec n M) := univ.filter fun γ => (1 / 2 : ℝ) ≤ ‖fourier (indProb T₀) γ‖
  set d : ℝ := (Γ_R.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  obtain ⟨_, _, hD_pos⟩ := max_one_card_bounds Γ_R
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
  obtain ⟨hRp_ne, hRp_pos⟩ := bohr_nonempty_and_card_pos Γ_R
    (add_nonneg hregR'.left.le (mul_nonneg (Nat.cast_nonneg _) hregB1.left.le)) rfl
  have hRp_lt : (Rp.card : ℝ) < (5 / 4 : ℝ) * (R'.card : ℝ) := by
    refine regularBohr_card_add_lt_five_fourth hregR' hregB1.left (c := ((2 * q : ℕ) : ℝ))
      (by positivity) ?_
    rw [show ((2 * q : ℕ) : ℝ) = 2 * (q : ℝ) by push_cast; ring]
    exact (mul_le_mul_of_nonneg_left hρB1_hi (by positivity)).trans_eq (by
      dsimp only [D, d]
      field_simp [hq_pos.ne', hD_pos.ne']
      ring)
  set W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
  obtain ⟨hW_nn, hW_sum, hW_flat, hW_fourier⟩ :=
    smoothed_W_props (Γ_R := Γ_R) hregR'.left.le hregB1.left.le q
  set θ : ℝ := (5 / 4 : ℝ) ^ (-(q : ℤ))
  -- Choose a maximum-cardinality `θ`-dissociated subset `Λ ⊆ Δ`.
  set candSets := Δ.powerset.filter (IsThetaDissociated W θ)
  have hcand_ne : candSets.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro ε _ ⟨γ, hγ, _⟩
    exact (notMem_empty γ hγ).elim
  obtain ⟨Λ, hΛ_mem, hΛ_max⟩ := exists_max_image candSets Finset.card hcand_ne
  have hΛ_sub : Λ ⊆ Δ := mem_powerset.mp (mem_filter.mp hΛ_mem).left
  have hΛ_diss : IsThetaDissociated W θ Λ := (mem_filter.mp hΛ_mem).right
  -- Show `Λ.card ≤ Rmax`: if `q ≤ Λ.card`, extract a size-`q` subset and contradict Step 2a.
  have hΛ_card_le : Λ.card ≤ Rmax := by
    by_contra hgt
    obtain ⟨Λ₀, hΛ₀_sub, hΛ₀_card⟩ := exists_subset_card_eq (show q ≤ Λ.card by omega)
    have hle := lemma_2_6_step2_riesz_bound hT₀_sub hT₀_ne hRp_pos hRp_lt hW_nn hW_sum hW_flat
      (fun γ hγ => (mem_filter.mp (hΛ_sub (hΛ₀_sub hγ))).right)
      (hΛ₀_card.symm ▸ hΛ_diss.mono hΛ₀_sub)
    rw [hΛ₀_card] at hle
    change Rmax + 1 ≤ Rmax at hle
    omega
  -- Choose regular `ρ_new ∈ [ρ_cand / 2, ρ_cand]` for `Γ_R ∪ Λ`.
  set ρ_cand : ℝ :=
    min (ρ_B1 / (32 * 200 * D)) (min (1 / (64 * max (1 : ℝ) (Λ.card : ℝ))) ρ_cap)
  have hρ_cand_pos : 0 < ρ_cand :=
    lt_min (div_pos hregB1.left (by positivity))
      (lt_min (div_pos zero_lt_one (by positivity)) hρ_cap_pos)
  have hρ_cand_le14 : ρ_cand ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans
    ((div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)).mpr
      (by linarith only [le_max_left (1 : ℝ) (Λ.card : ℝ)])))
  obtain ⟨ρ_new, ⟨hρ_lo, hρ_hi⟩, hreg_new⟩ :=
    exists_isRegularBohr (Γ_R ∪ Λ) hρ_cand_pos hρ_cand_le14
  refine ⟨Λ, ρ_new, hΛ_sub, hΛ_card_le, hreg_new, show (1 / 2 : ℝ) * ρ_cand ≤ ρ_new by
    linarith only [hρ_lo], hρ_hi, ?_⟩
  -- Average `‖1 - char γ x‖ < 1 / 4` over `x ∈ B_new` to get `‖μ̃_{B_new}(γ)‖ > 3 / 4`.
  set B_new := bohr (Γ_R ∪ Λ) ρ_new
  obtain ⟨hB_new_ne, hB_new_pos⟩ := bohr_nonempty_and_card_pos (Γ_R ∪ Λ) hreg_new.left.le
    (B := B_new) rfl
  have hnot_diss : ∀ γ ∈ Δ, γ ∉ Λ → ¬IsThetaDissociated W θ (insert γ Λ) := by
    intro γ hγ hγΛ hdiss
    have hins_mem : insert γ Λ ∈ candSets :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hγ hΛ_sub), hdiss⟩
    have hle := hΛ_max (insert γ Λ) hins_mem
    rw [card_insert_of_notMem hγΛ] at hle
    omega
  intro γ hγ
  have h1_sub : ‖(1 : ℂ) - fourier (indProb B_new) γ‖ < 1 / 4 := by
    have hrew : (1 : ℂ) - fourier (indProb B_new) γ =
        (1 / (B_new.card : ℂ)) * ∑ x ∈ B_new, (1 - starRingEnd ℂ (char γ x)) := by
      have hB_ne_C : (B_new.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_new_ne.card_pos.ne'
      rw [fourier_indProb, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sub,
        one_div_mul_cancel hB_ne_C]
    rw [hrew, norm_mul, one_div, norm_inv, Complex.norm_natCast, ← one_div]
    calc
      (1 / (B_new.card : ℝ)) * ‖∑ x ∈ B_new, (1 - starRingEnd ℂ (char γ x))‖
        ≤ (1 / (B_new.card : ℝ)) * ∑ x ∈ B_new, ‖1 - starRingEnd ℂ (char γ x)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (1 / (B_new.card : ℝ)) * ∑ x ∈ B_new, ‖1 - char γ x‖ := by
          congr 1
          refine sum_congr rfl fun x _ => ?_
          rw [← char_neg_left, norm_one_sub_char_neg]
      _ < (1 / (B_new.card : ℝ)) * ∑ _x ∈ B_new, (1 / 4 : ℝ) :=
          mul_lt_mul_of_pos_left
            (sum_lt_sum_of_nonempty hB_new_ne fun x hx =>
              norm_one_sub_char_lt_quarter_of_max_diss (Nat.succ_pos Rmax) hRp_ne hregB1
                hreg_new.left (hρ_hi.trans (min_le_left _ _))
                (hρ_hi.trans ((min_le_right _ _).trans (min_le_left _ _)))
                hW_fourier hΛ_diss hnot_diss hγ hx)
            (by positivity)
      _ = 1 / 4 := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hB_new_pos.ne', one_mul]
  have htri : (1 : ℝ) - ‖fourier (indProb B_new) γ‖ ≤ ‖(1 : ℂ) - fourier (indProb B_new) γ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (fourier (indProb B_new) γ)
    rwa [norm_one] at h
  linarith only [htri, h1_sub]

/-- Shell control for `F = f₂ *_G μ_{B_new}` on `B₂m = bohr Γ (ρ₂ - 2 ρ_new)` and
`B₂p = bohr Γ (ρ₂ + 2 ρ_new)`: pointwise identity on `B₂m`, vanishing outside `B₂p`, and `L²`/`L¹`
shell errors at most `2^{-22}`. -/
lemma bohr_shell_conv_errors {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ Λ A₂ : Finset (Vec n M)} {ρ₂ ρ_new : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg_new : IsRegularBohr (Γ.image halfG ∪ Λ) ρ_new)
    (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hα₂_pos : 0 < (A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    (hρ_new_shell : ρ_new ≤
      ((2 : ℝ) ^ (-23 : ℤ) * (((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ)) ^ 2) /
        (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂) :
    let B₂ := bohr Γ ρ₂
    let B_new := bohr (Γ.image halfG ∪ Λ) ρ_new
    let α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
    let a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
    let f₂ : Vec n M → ℝ := fun x => a₂ x - indSet B₂ x
    let F : Vec n M → ℝ := convG f₂ (indProb B_new)
    let Dfn : Vec n M → ℝ := convG a₂ (indProb B_new)
    let B₂m := bohr Γ (ρ₂ - 2 * ρ_new)
    let B₂p := bohr Γ (ρ₂ + 2 * ρ_new)
    (∀ x ∈ B₂m, F x = Dfn x - 1) ∧
    (∀ x, x ∉ B₂p → F x = 0) ∧
    (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂p \ B₂m, (F x) ^ 2 ≤ (2 : ℝ) ^ (-22 : ℤ) ∧
    -(2 : ℝ) ^ (-22 : ℤ) ≤ (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) := by
  classical
  dsimp only
  set B₂ := bohr Γ ρ₂
  set B_new := bohr (Γ.image halfG ∪ Λ) ρ_new
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set f₂ : Vec n M → ℝ := fun x => a₂ x - indSet B₂ x
  set F : Vec n M → ℝ := convG f₂ (indProb B_new)
  set Dfn : Vec n M → ℝ := convG a₂ (indProb B_new)
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂) rfl
  obtain ⟨hB_new_ne, _⟩ := bohr_nonempty_and_card_pos (Γ.image halfG ∪ Λ) hreg_new.left.le
    (B := B_new) rfl
  have hα₂_le1 : α₂ ≤ 1 := subset_density_le_one hA₂_sub hB₂_ne
  obtain ⟨hf₂_supp, hf₂_zero, hf₂_bdd⟩ :=
    balanced_ind_props hA₂_sub hB₂_ne (α₂ := α₂) hα₂_pos rfl
  have hB_new_pull : B_new ⊆ bohr Γ (2 * ρ_new) := fun u hu =>
    bohr_image_halfG_subset hodd Γ ρ_new
      (mem_bohr.mpr fun γ hγ => (mem_bohr.mp hu) γ (mem_union_left Λ hγ))
  set B₂m := bohr Γ (ρ₂ - 2 * ρ_new)
  set B₂p := bohr Γ (ρ₂ + 2 * ρ_new)
  set shell := B₂p \ B₂m
  have hB₂m_sub : B₂m ⊆ B₂p := bohr_mono Γ (by linarith only [hreg_new.left])
  have hshell_card : (shell.card : ℝ) ≤ (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * (B₂.card : ℝ) := by
    refine (regularBohr_card_add_sub_le hreg₂ (δ := 2 * ρ_new) (by linarith only [hreg_new.left])
      (c := (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2) (by positivity)
      (by nlinarith only [hα₂_pos, hα₂_le1, show (2 : ℝ) ^ (-22 : ℤ) ≤ 1 by norm_num]) ?_).right
    exact (mul_le_mul_of_nonneg_left hρ_new_shell (by norm_num)).trans_eq (by
      rw [show (2 : ℝ) ^ (-22 : ℤ) = 2 * (2 : ℝ) ^ (-23 : ℤ) by norm_num]
      ring)
  have hF_bdd : ∀ x, |F x| ≤ α₂⁻¹ := fun x => by
    dsimp only [F]
    rw [convG_comm, convG]
    calc
      |∑ y : Vec n M, indProb B_new y * f₂ (x - y)|
        ≤ ∑ y : Vec n M, indProb B_new y * α₂⁻¹ :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (indProb_nonneg B_new y)]
            exact mul_le_mul_of_nonneg_left (hf₂_bdd _) (indProb_nonneg B_new y))
      _ = α₂⁻¹ := by rw [← sum_mul, sum_indProb hB_new_ne, one_mul]
  have hF_on_B2m : ∀ x ∈ B₂m, F x = Dfn x - 1 := fun x hx => by
    dsimp only [F, Dfn]
    rw [convG_comm f₂, convG_comm a₂, convG, convG]
    have hsplit : ∑ y : Vec n M, indProb B_new y * f₂ (x - y) =
        ∑ y : Vec n M, indProb B_new y * a₂ (x - y) -
          ∑ y : Vec n M, indProb B_new y * indSet B₂ (x - y) := by
      dsimp only [f₂]
      sum_ring
    rw [hsplit]
    congr 1
    have h1 : ∀ y : Vec n M, indProb B_new y * indSet B₂ (x - y) = indProb B_new y := fun y => by
      by_cases hy : y ∈ B_new
      · have hxy : x - y ∈ B₂ :=
          bohr_mono Γ (by linarith only []) (sub_mem_bohr hx (hB_new_pull hy))
        simp only [indSet, hxy, ite_true, mul_one]
      · simp only [indProb, hy, ite_false, zero_mul]
    rw [sum_congr rfl fun y _ => h1 y, sum_indProb hB_new_ne]
  have hF_out : ∀ x, x ∉ B₂p → F x = 0 := fun x hx => by
    dsimp only [F]
    rw [convG_comm, convG]
    refine sum_eq_zero fun y _ => ?_
    by_cases hy : y ∈ B_new
    · have hxy : x - y ∉ B₂ := fun hmem =>
        hx (by simpa only [sub_add_cancel] using add_mem_bohr hmem (hB_new_pull hy))
      have h0 := hf₂_supp (x - y) hxy
      dsimp only [f₂, a₂] at h0 ⊢
      rw [h0, mul_zero]
    · simp only [indProb, hy, ite_false, zero_mul]
  have hshell_avg : ∀ {g : Vec n M → ℝ} {c : ℝ}, 0 ≤ c → (∀ x ∈ shell, g x ≤ c) →
      (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, g x ≤ (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * c :=
    fun {g c} hc hg => by
    calc
      (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, g x
        ≤ (1 / (B₂.card : ℝ)) * ((shell.card : ℝ) * c) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact mul_le_mul_of_nonneg_left (sum_le_sum hg) (by positivity)
      _ ≤ (1 / (B₂.card : ℝ)) * (((2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * (B₂.card : ℝ)) * c) := by gcongr
      _ = (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * c := by field_simp [hB₂_pos.ne']
  have hL2_shell : (1 / (B₂.card : ℝ)) * ∑ x ∈ shell, (F x) ^ 2 ≤ (2 : ℝ) ^ (-22 : ℤ) := by
    refine (hshell_avg (c := α₂⁻¹ ^ 2) (by positivity) fun x _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF_bdd x) 2).trans_eq ?_
    field_simp [hα₂_pos.ne']
  have hL1_B2m : -(2 : ℝ) ^ (-22 : ℤ) ≤ (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) := by
    have hsum_eq : ∑ x ∈ B₂m, (Dfn x - 1) = -∑ x ∈ shell, F x := by
      have htot : ∑ x ∈ B₂m, F x + ∑ x ∈ shell, F x = 0 := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hB₂m_sub,
          sum_subset (subset_univ B₂p) fun x _ hx => hF_out x hx, sum_convG, hf₂_zero, zero_mul]
      rw [← sum_congr rfl fun x hx => hF_on_B2m x hx]
      linarith only [htot]
    have habs : |(1 / (B₂.card : ℝ)) * ∑ x ∈ shell, F x| ≤ (2 : ℝ) ^ (-22 : ℤ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B₂.card : ℝ))]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
        ((hshell_avg (by positivity) fun x _ => hF_bdd x).trans ?_)
      rw [show (2 : ℝ) ^ (-22 : ℤ) * α₂ ^ 2 * α₂⁻¹ = (2 : ℝ) ^ (-22 : ℤ) * α₂ by
        field_simp [hα₂_pos.ne']]
      exact mul_le_of_le_one_right (by positivity) hα₂_le1
    rw [hsum_eq, mul_neg]
    linarith only [(abs_le.mp habs).right]
  exact ⟨hF_on_B2m, hF_out, hL2_shell, hL1_B2m⟩

/-- Lemma 2.6 Step 3: Parseval + shell error bounds yield a translate `x_*` with
`(1 + 2^{-22}) * α` density on `B_new`. -/
lemma lemma_2_6_step3_density_increment {n M : ℕ} [NeZero M] (hodd : Odd M)
    {Γ Λ : Finset (Vec n M)} {ρ₂ ρ_new α : ℝ}
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg_new : IsRegularBohr (Γ.image halfG ∪ Λ) ρ_new)
    (hα_pos : 0 < α)
    {A₂ : Finset (Vec n M)} (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hρ_new_shell : ρ_new ≤
      ((2 : ℝ) ^ (-23 : ℤ) * (((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ)) ^ 2) /
        (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α < (A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    {Δ : Finset (Vec n M)}
    (hΔ_mass : (2 : ℝ) ^ (-18 : ℤ) <
      (1 / (((bohr Γ ρ₂).card : ℝ) * ((M : ℝ) ^ n))) *
        ∑ γ ∈ Δ, ‖fourier (fun x => ((A₂.card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ * indSet A₂ x -
          indSet (bohr Γ ρ₂) x) γ‖ ^ 2)
    (hΔ_flat : ∀ γ ∈ Δ, (3 / 4 : ℝ) <
      ‖fourier (indProb (bohr (Γ.image halfG ∪ Λ) ρ_new)) γ‖) :
    ∃ xStar : Vec n M,
      (1 + (2 : ℝ) ^ (-22 : ℤ)) * α <
        ((A₂ ∩ (bohr (Γ.image halfG ∪ Λ) ρ_new).image (· + xStar)).card : ℝ) /
          ((bohr (Γ.image halfG ∪ Λ) ρ_new).card : ℝ) := by
  classical
  set B₂ := bohr Γ ρ₂
  set B_new := bohr (Γ.image halfG ∪ Λ) ρ_new
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set a₂ : Vec n M → ℝ := fun x => α₂⁻¹ * indSet A₂ x
  set f₂ : Vec n M → ℝ := fun x => a₂ x - indSet B₂ x
  obtain ⟨_, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂) rfl
  obtain ⟨hB_new_ne, _⟩ :=
    bohr_nonempty_and_card_pos (Γ.image halfG ∪ Λ) hreg_new.left.le (B := B_new) rfl
  have hα₂_pos : 0 < α₂ := lt_trans (mul_pos (by norm_num) hα_pos) hα₂_lo
  -- Step 3a: Parseval gives `(1 / |B₂|) ∑ (f₂ *_G μ_{B_new})² > 2^{-19}`.
  set F : Vec n M → ℝ := convG f₂ (indProb B_new)
  have hL2_gt : (2 : ℝ) ^ (-19 : ℤ) < (1 / (B₂.card : ℝ)) * ∑ x : Vec n M, (F x) ^ 2 := by
    rw [parseval F, ← mul_assoc, one_div_mul_one_div, sum_congr rfl fun γ _ => show
        ‖fourier F γ‖ ^ 2 = ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb B_new) γ‖ ^ 2 by
      dsimp only [F]
      rw [fourier_convG, norm_mul, mul_pow]]
    have hsub : ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * (9 / 16 : ℝ) ≤
        ∑ γ : Vec n M, ‖fourier f₂ γ‖ ^ 2 * ‖fourier (indProb B_new) γ‖ ^ 2 :=
      (sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_left (by
        have hsq := pow_le_pow_left₀ (by norm_num) (hΔ_flat γ hγ).le 2
        linarith only [hsq, show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num]) (sq_nonneg _)).trans
        (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    have hmul := (show (2 : ℝ) ^ (-19 : ℤ) < (9 / 16 : ℝ) * (2 : ℝ) ^ (-18 : ℤ) by norm_num).trans
      (mul_lt_mul_of_pos_left hΔ_mass (by norm_num : (0 : ℝ) < 9 / 16))
    rw [show (9 / 16 : ℝ) *
        ((1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2) =
        (1 / ((B₂.card : ℝ) * ((M : ℝ) ^ n))) * ∑ γ ∈ Δ, ‖fourier f₂ γ‖ ^ 2 * (9 / 16 : ℝ) by
      sum_ring] at hmul
    exact hmul.trans_le (mul_le_mul_of_nonneg_left hsub (by positivity))
  -- Step 3b: Shell estimates on `B₂m` / `B₂p`.
  set Dfn : Vec n M → ℝ := convG a₂ (indProb B_new)
  set B₂m := bohr Γ (ρ₂ - 2 * ρ_new)
  set B₂p := bohr Γ (ρ₂ + 2 * ρ_new)
  have hB₂m_sub : B₂m ⊆ B₂p := bohr_mono Γ (by linarith only [hreg_new.left])
  obtain ⟨hF_on_B2m, hF_out, hL2_shell, hL1_B2m⟩ :=
    bohr_shell_conv_errors hodd hreg₂ hreg_new hA₂_sub hα₂_pos hρ_new_shell
  have hDfn_nn : ∀ x, 0 ≤ Dfn x := fun x =>
    convG_nonneg (fun u => mul_nonneg (by positivity) (indSet_nonneg _ _)) (indProb_nonneg B_new) x
  -- Step 3c: Deduce `∑_{x ∈ B₂m} D(x) (D(x) - 1 - 2^{-20}) > 0`, pick `x_* ∈ B₂m`.
  have hL2_B2m : (2 : ℝ) ^ (-19 : ℤ) - (2 : ℝ) ^ (-22 : ℤ) <
      (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 := by
    rw [show ∑ x : Vec n M, (F x) ^ 2 =
        ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 + ∑ x ∈ B₂p \ B₂m, (F x) ^ 2 by
      rw [← sum_subset (subset_univ B₂p) fun x _ hx =>
          (congrArg (· ^ 2) (hF_out x hx)).trans (zero_pow (by norm_num)),
        ← union_sdiff_of_subset hB₂m_sub, sum_union disjoint_sdiff_self_right,
        union_sdiff_of_subset hB₂m_sub]
      exact congrArg (· + _)
        (sum_congr rfl fun x hx => congrArg (· ^ 2) (hF_on_B2m x hx)), mul_add] at hL2_gt
    linarith only [hL2_gt, hL2_shell]
  have hD_avg_le1 : (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x ≤ 1 := by
    have h2 : ∑ x : Vec n M, Dfn x = (B₂.card : ℝ) := by
      dsimp only [Dfn, a₂]
      rw [sum_convG, sum_indProb hB_new_ne, mul_one, ← mul_sum, sum_indSet,
        (div_mul_cancel₀ (A₂.card : ℝ) hB₂_pos.ne').symm, ← mul_assoc,
        inv_mul_cancel₀ hα₂_pos.ne', one_mul]
    exact (mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg hDfn_nn).trans_eq h2)
      (by positivity)).trans_eq (one_div_mul_cancel hB₂_pos.ne')
  have hpos_sum : 0 < ∑ x ∈ B₂m, Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) := by
    have hgt0 : 0 < (1 / (B₂.card : ℝ)) *
        ∑ x ∈ B₂m, Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) := by
      rw [show (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ))) =
          (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) ^ 2 +
            (1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, (Dfn x - 1) -
            (2 : ℝ) ^ (-20 : ℤ) * ((1 / (B₂.card : ℝ)) * ∑ x ∈ B₂m, Dfn x) by sum_ring]
      have hDmul := mul_le_mul_of_nonneg_left hD_avg_le1
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-20 : ℤ))
      linarith only [hL2_B2m, hL1_B2m, hDmul,
        show (2 : ℝ) ^ (-20 : ℤ) < (2 : ℝ) ^ (-19 : ℤ) - 2 * (2 : ℝ) ^ (-22 : ℤ) by norm_num]
    exact pos_of_mul_pos_right hgt0 (by positivity)
  obtain ⟨xStar, _, hxStar_gt⟩ := exists_lt_of_sum_lt (s := B₂m) (f := fun _ => (0 : ℝ))
    (g := fun x => Dfn x * (Dfn x - (1 + (2 : ℝ) ^ (-20 : ℤ)))) (by rwa [sum_const_zero])
  have hDx_gt : 1 + (2 : ℝ) ^ (-20 : ℤ) < Dfn xStar := by
    nlinarith only [hxStar_gt, hDfn_nn xStar]
  -- Identify `Dfn xStar = α₂⁻¹ * |A₂ ∩ (xStar + B_new)| / |B_new|` using `B_new = -B_new`.
  have hDx_eq : Dfn xStar =
      α₂⁻¹ * (((A₂ ∩ B_new.image (· + xStar)).card : ℝ) / (B_new.card : ℝ)) := by
    dsimp only [Dfn]
    rw [convG_comm, convG, sum_congr rfl fun y _ => show indProb B_new y * a₂ (xStar - y) =
        if y ∈ B_new then α₂⁻¹ * ((1 / (B_new.card : ℝ)) * indSet A₂ (xStar - y)) else 0 by
      dsimp only [indProb, a₂]
      split_ifs <;> ring]
    simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero, ← mul_sum]
    have himg : B_new.image (fun y => xStar - y) = B_new.image (· + xStar) := by
      ext u
      simp only [mem_image]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨-y, neg_mem_bohr hy,
          (add_comm (-y) xStar).trans ((sub_eq_add_neg xStar y).symm.trans h)⟩,
        fun ⟨y, hy, h⟩ => ⟨-y, neg_mem_bohr hy,
          (sub_neg_eq_add xStar y).trans ((add_comm xStar y).trans h)⟩⟩
    rw [← sum_image (f := indSet A₂) (fun _ _ _ _ h => sub_right_injective h), himg,
      show ∑ u ∈ B_new.image (· + xStar), indSet A₂ u =
        ((A₂ ∩ B_new.image (· + xStar)).card : ℝ) by
      simp only [indSet, sum_ite, filter_mem_eq_inter, inter_comm, sum_const, nsmul_eq_mul,
        mul_one, mul_zero, add_zero], one_div_mul_eq_div]
  refine ⟨xStar, ?_⟩
  have hmul := mul_lt_mul_of_pos_left (hDx_eq ▸ hDx_gt) hα₂_pos
  rw [← mul_assoc, mul_inv_cancel₀ hα₂_pos.ne', one_mul] at hmul
  norm_num at hmul hα₂_lo ⊢
  linarith only [hmul, hα₂_lo, hα_pos]

/-! ### Section 8: Theorem 2.7 — Constant Chain, Density-Increment Iteration, & Master Threshold -/

/-- Pure real arithmetic bounds for the Kelley–Meka / Bloom–Sisask constant chain at one step. -/
lemma constant_chain_params {L₀ L α₂ α₃ σ τ : ℝ}
    (hL₀ : 1 ≤ L₀) (hL_lo : 1 ≤ L) (hL_hi : L ≤ L₀)
    (hα₂_pos : 0 < α₂) (hα₂_le1 : α₂ ≤ 1)
    (hα₃_pos : 0 < α₃) (hα₃_le1 : α₃ ≤ 1)
    (hlog_α₂ : Real.logb 2 (2 / α₂) < 2 * L)
    (hlog_α₃ : Real.logb 2 (2 / α₃) < 2 * L)
    (hσ_pos : 0 < σ) (hσ_le1 : σ ≤ 1)
    (hσ_lb : (1 / 2 : ℝ) * (α₂ / 2) ^
        (max (8 * (2 * Nat.ceil (Real.logb 2 (2 / α₃)))) 256) ≤ σ)
    (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1)
    (hτ_lb : (1 / 2 : ℝ) * (σ / 2) ^
        (Nat.ceil (24 * ((2 * Nat.ceil (Real.logb 2 (2 / σ)) : ℕ) : ℝ) /
          (1 / (512 * ((Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂)) : ℕ) : ℝ))) ^ 2)) ≤
      τ) :
    let k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
    let Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
    let q := Rmax + 1
    9 ≤ k₂ ∧ (k₂ : ℝ) < (2 : ℝ) ^ 4 * L ∧
    (q : ℝ) < (2 : ℝ) ^ 58 * L₀ ^ 6 := by
  dsimp only
  set p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  set p₃ := max (8 * p₁) 256
  set k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
  set r_cs := 2 * Nat.ceil (Real.logb 2 (2 / σ))
  set K := Nat.ceil (24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2)
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
  set q := Rmax + 1
  have hlog_inv_α₂_nn : 0 ≤ Real.logb 2 (1 / α₂) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hα₂_pos]; exact hα₂_le1)
  have hk₂_ge9 : 9 ≤ k₂ := by
    have h9 : (9 : ℝ) ≤ (k₂ : ℝ) :=
      le_trans (by linarith only [hlog_inv_α₂_nn])
        (Nat.le_ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂)))
    exact_mod_cast h9
  have hk₂_lt : (k₂ : ℝ) < 11 * L := by
    have h12 : Real.logb 2 (1 / α₂) ≤ Real.logb 2 (2 / α₂) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (div_le_div_of_nonneg_right (by norm_num) hα₂_pos.le)
    have hc := Nat.ceil_lt_add_one (by linarith only [hlog_inv_α₂_nn] :
      (0 : ℝ) ≤ 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
    change (k₂ : ℝ) < 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂) + 1 at hc
    linarith only [h12, hc, hlog_α₂, hL_lo]
  refine ⟨hk₂_ge9, by linarith only [hk₂_lt, hL_lo], ?_⟩
  -- Bound `p₁ < 6 * L`, `p₃ ≤ 256 * L`.
  have hlog_α₃_nn : 0 ≤ Real.logb 2 (2 / α₃) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hα₃_pos).mpr (by linarith only [hα₃_le1]))
  have hp₁_lt : (p₁ : ℝ) < 6 * L := by
    have hc := Nat.ceil_lt_add_one hlog_α₃_nn
    dsimp only [p₁]
    cast_linarith [hc]
  have hp₃_le : (p₃ : ℝ) ≤ 256 * L := by
    dsimp only [p₃]
    rw [Nat.cast_max]
    refine max_le ?_ (by cast_linarith [hL_lo])
    cast_linarith [hp₁_lt]
  -- Bound `logb 2 (2 / σ) < 2 ^ 10 * L ^ 2`.
  have hlog_σ_lt : Real.logb 2 (2 / σ) < (2 : ℝ) ^ 10 * L ^ 2 := by
    have h1 := logb_div_le_of_pow_lb (by norm_num : (0 : ℝ) < 2) hσ_pos hα₂_pos hσ_lb
    rw [show Real.logb 2 (2 * 2) = 2 by
      rw [show (2 : ℝ) * 2 = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_two_pow,
        Nat.cast_ofNat]] at h1
    have hprod : (p₃ : ℝ) * Real.logb 2 (2 / α₂) ≤ (256 * L) * (2 * L) :=
      mul_le_mul hp₃_le hlog_α₂.le
        (Real.logb_nonneg (by norm_num) ((one_le_div hα₂_pos).mpr (by linarith only [hα₂_le1])))
        (by positivity)
    have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL_lo
    linarith only [h1, hprod, hLsq]
  have hlog_σ_nn : 0 ≤ Real.logb 2 (2 / σ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hσ_pos).mpr (by linarith only [hσ_le1]))
  have hrcs_lt : (r_cs : ℝ) < (2 : ℝ) ^ 12 * L ^ 2 := by
    have hc := Nat.ceil_lt_add_one hlog_σ_nn
    have hLsq : 1 ≤ L ^ 2 := one_le_pow₀ hL_lo
    dsimp only [r_cs]
    cast_linarith [hc, hlog_σ_lt, hLsq]
  -- Bound `K < 2 ^ 43 * L ^ 4`.
  have hK_lt : (K : ℝ) < (2 : ℝ) ^ 43 * L ^ 4 := by
    have harg_eq : 24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2 =
        24 * 512 ^ 2 * ((k₂ : ℝ) ^ 2 * (r_cs : ℝ)) := by
      rw [one_div_pow, div_div_eq_mul_div, div_one, mul_pow]
      ring
    have hc := Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ 24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2)
    change (K : ℝ) < 24 * (r_cs : ℝ) / (1 / (512 * (k₂ : ℝ))) ^ 2 + 1 at hc
    rw [harg_eq] at hc
    have hprod : (k₂ : ℝ) ^ 2 * (r_cs : ℝ) < (11 * L) ^ 2 * ((2 : ℝ) ^ 12 * L ^ 2) :=
      mul_lt_mul'' (pow_lt_pow_left₀ hk₂_lt (Nat.cast_nonneg _) (by norm_num)) hrcs_lt
        (by positivity) (Nat.cast_nonneg _)
    have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL_lo
    have hlt1 : 24 * 512 ^ 2 * ((k₂ : ℝ) ^ 2 * (r_cs : ℝ)) <
        (24 * 512 ^ 2 * 121 * 2 ^ 12 : ℝ) * L ^ 4 :=
      (mul_lt_mul_of_pos_left hprod (by norm_num)).trans_eq (by ring)
    linarith only [hc, hlt1, hL4, show (24 * 512 ^ 2 * 121 * 2 ^ 12 : ℝ) + 1 ≤ (2 : ℝ) ^ 43 by
      norm_num]
  -- Bound `logb 2 (4 / τ) < 2 ^ 54 * L ^ 6` and `q < 2 ^ 58 * L₀ ^ 6`.
  have hlog_τ_lt : Real.logb 2 (4 / τ) < (2 : ℝ) ^ 54 * L ^ 6 := by
    have h1 := logb_div_le_of_pow_lb (by norm_num : (0 : ℝ) < 4) hτ_pos hσ_pos hτ_lb
    rw [show Real.logb 2 (2 * 4) = 3 by
      rw [show (2 : ℝ) * 4 = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_two_pow,
        Nat.cast_ofNat]] at h1
    have hprod : (K : ℝ) * Real.logb 2 (2 / σ) ≤ ((2 : ℝ) ^ 43 * L ^ 4) * ((2 : ℝ) ^ 10 * L ^ 2) :=
      mul_le_mul hK_lt.le hlog_σ_lt.le hlog_σ_nn (by positivity)
    have hpow53 : ((2 : ℝ) ^ 43 * L ^ 4) * ((2 : ℝ) ^ 10 * L ^ 2) = (2 : ℝ) ^ 53 * L ^ 6 := by
      ring
    have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ hL_lo
    linarith only [h1, hprod, hpow53, hL6]
  have hRmax_le : (Rmax : ℝ) ≤ 12 * Real.logb 2 (4 / τ) := by
    have hfl : (Rmax : ℝ) ≤ 16 * Real.log (5 / (2 * τ)) :=
      Nat.floor_le (mul_nonneg (by norm_num)
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [hτ_le1]))))
    have h54 : Real.log (5 / (2 * τ)) ≤ Real.log (4 / τ) :=
      Real.log_le_log (by positivity)
        ((div_le_div_iff₀ (by positivity) hτ_pos).mpr (by linarith only [hτ_pos]))
    have hlog2 : Real.log (4 / τ) ≤ (3 / 4 : ℝ) * Real.logb 2 (4 / τ) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [Real.logb, ← mul_div_assoc, le_div_iff₀ hlog2_pos]
      have hnn : 0 ≤ Real.log (4 / τ) :=
        Real.log_nonneg ((one_le_div hτ_pos).mpr (by linarith only [hτ_le1]))
      nlinarith only [hnn, Real.log_two_lt_d9]
    linarith only [hfl, h54, hlog2]
  have hL6_le : L ^ 6 ≤ L₀ ^ 6 := pow_le_pow_left₀ (by linarith only [hL_lo]) hL_hi 6
  have hL₀6 : 1 ≤ L₀ ^ 6 := one_le_pow₀ hL₀
  have h58 : (12 : ℝ) * (2 : ℝ) ^ 54 + 1 < (2 : ℝ) ^ 58 := by norm_num
  dsimp only [q]
  push_cast
  have hmul58 := mul_lt_mul_of_pos_right h58 (lt_of_lt_of_le zero_lt_one hL₀6)
  linarith only [hRmax_le, hlog_τ_lt, hL6_le, hL₀6, hmul58]

/-- Helper for `density_increment_step`: bounds `logb 2 (1 / ρ_new)` across all three `min`
branches of Lemma 2.6 Step 2. -/
lemma logb_new_radius_le {L₀ L α₂ D ρ ρ₂ ρ₃ ρ₄ ρ_R ρ_R' ρ_B1 ρ_new : ℝ} {t k₂ q Λ_card : ℕ}
    (hL₀ : 1 ≤ L₀) (hL_le : L ≤ L₀) (hD_pos : 0 < D) (hlog_D : Real.logb 2 D < 88 * L₀)
    (hlog200 : Real.logb 2 200 < 8)
    (hρ_pos : 0 < ρ) (hρ₂_pos : 0 < ρ₂) (hρ₃_pos : 0 < ρ₃) (hρ₄_pos : 0 < ρ₄)
    (hρR_pos : 0 < ρ_R) (hρR'_pos : 0 < ρ_R') (hρB1_pos : 0 < ρ_B1) (hρnew_pos : 0 < ρ_new)
    (hρ₄_le_ρR : ρ₄ ≤ ρ_R) (hα₂_pos : 0 < α₂) (hlog_α₂ : Real.logb 2 (2 / α₂) < 2 * L)
    (hk₂_pos : (0 : ℝ) < (k₂ : ℝ)) (hk₂_lt : (k₂ : ℝ) < (2 : ℝ) ^ 4 * L)
    (hq_pos : (0 : ℝ) < (q : ℝ)) (hq_lt : (q : ℝ) < (2 : ℝ) ^ 58 * L₀ ^ 6)
    (hΛ_le : (Λ_card : ℝ) < (q : ℝ))
    (hρ_lb : Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀)
    (hlog_ρ2 : Real.logb 2 (ρ / ρ₂) < 34 + 89 * L₀)
    (hlog_ρ3 : Real.logb 2 (ρ₂ / ρ₃) < 16 + 89 * L₀)
    (hlog_ρ4 : Real.logb 2 (ρ₃ / ρ₄) < 16 + 90 * L₀)
    (hρR'_lo : (1 / (16 * (k₂ : ℝ) * 200 * D)) * ρ_R / 2 ≤ ρ_R')
    (hρB1_lo : (1 / (8 * (q : ℝ) * 200 * D)) * ρ_R' / 2 ≤ ρ_B1)
    (hρnew_lo : (1 / 2 : ℝ) * min (ρ_B1 / (32 * 200 * D))
      (min (1 / (64 * max (1 : ℝ) (Λ_card : ℝ)))
        (((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * D)) * ρ₂)) ≤ ρ_new) :
    Real.logb 2 (1 / ρ_new) ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀ := by
  have hlog_split := @logb_one_div_eq_add_div
  have hL0_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one hL₀
  have hlogL0 : Real.logb 2 L₀ < L₀ := logb_two_lt_self hL0_pos
  have hlog_half_scale {r₁ r₂ u : ℝ} {e j : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hu : 0 < u)
      (hlo : (1 / (u * 200 * D)) * r₁ / 2 ≤ r₂) (hu_lt : 2 * u < (2 : ℝ) ^ e * L₀ ^ j) :
      Real.logb 2 (r₁ / r₂) < (e : ℝ) + 8 + ((j : ℝ) + 88) * L₀ := by
    have hrat : r₁ / r₂ < (2 : ℝ) ^ e * L₀ ^ j * 200 * D :=
      (div_le_two_mul_of_half_div_le hr₂ (by positivity) hlo).trans_lt (by
        have hmul := mul_lt_mul_of_pos_right hu_lt (by positivity : (0 : ℝ) < 200 * D)
        linarith only [hmul, show 2 * (u * 200 * D) = (2 * u) * (200 * D) by ring,
          show (2 : ℝ) ^ e * L₀ ^ j * (200 * D) = (2 : ℝ) ^ e * L₀ ^ j * 200 * D by ring])
    have hj : (j : ℝ) * Real.logb 2 L₀ ≤ (j : ℝ) * L₀ :=
      mul_le_mul_of_nonneg_left hlogL0.le (Nat.cast_nonneg j)
    have h1 := Real.logb_lt_logb one_lt_two (div_pos hr₁ hr₂) hrat
    rw [Real.logb_mul (by positivity) hD_pos.ne', Real.logb_mul (by positivity) (by norm_num),
      Real.logb_mul (by positivity) (pow_pos hL0_pos j).ne', Real.logb_two_pow, Real.logb_pow] at h1
    linarith only [h1, hj, hlog200, hlog_D]
  have hlog_ρR' : Real.logb 2 (ρ_R / ρ_R') < 17 + 89 * L₀ := by
    have h := hlog_half_scale (e := 9) (j := 1) hρR_pos hρR'_pos (by positivity : 0 < 16 * (k₂ : ℝ))
      hρR'_lo (by
        have hk_lt2 : (k₂ : ℝ) < (2 : ℝ) ^ 4 * L₀ :=
          hk₂_lt.trans_le (mul_le_mul_of_nonneg_left hL_le (by norm_num))
        linarith only [hk_lt2, show (2 : ℝ) ^ 9 * L₀ ^ 1 = 32 * ((2 : ℝ) ^ 4 * L₀) by ring])
    norm_num at h
    linarith only [h]
  have hlog_ρB1 : Real.logb 2 (ρ_R' / ρ_B1) < 70 + 94 * L₀ := by
    have h := hlog_half_scale (e := 62) (j := 6) hρR'_pos hρB1_pos
      (by positivity : 0 < 8 * (q : ℝ)) hρB1_lo
      (by linarith only [hq_lt, show (2 : ℝ) ^ 62 * L₀ ^ 6 = 16 * ((2 : ℝ) ^ 58 * L₀ ^ 6) by ring])
    norm_num at h
    linarith only [h]
  set ρ_cap : ℝ := ((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * D)) * ρ₂
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num),
    min_le_iff, min_le_iff] at hρnew_lo
  rcases hρnew_lo with hbr1 | hbr2 | hbr3
  · have hlog_br1 : Real.logb 2 (ρ_B1 / ρ_new) < 14 + 88 * L₀ := by
      have hrat : ρ_B1 / ρ_new ≤ (200 * D) * (2 : ℝ) ^ 6 :=
        (div_le_two_mul_of_half_div_le hρnew_pos (by positivity : (0 : ℝ) < 32 * 200 * D)
          (by linarith only [hbr1, show (1 / (32 * 200 * D)) * ρ_B1 / 2 =
            (1 / 2 : ℝ) * (ρ_B1 / (32 * 200 * D)) by ring])).trans_eq (by ring)
      have h1 := Real.logb_le_logb_add_of_le_mul_pow one_lt_two (div_pos hρB1_pos hρnew_pos) hrat
      rw [Real.logb_mul (by norm_num) hD_pos.ne'] at h1
      linarith only [h1, hlog200, hlog_D]
    have hlog_tot : Real.logb 2 (ρ / ρ_new) < (2 : ℝ) ^ 10 * L₀ := by
      have hρ4R : Real.logb 2 (ρ₄ / ρ_R) ≤ 0 := by
        rw [← Real.logb_one (b := 2)]
        exact Real.logb_le_logb_of_le one_lt_two (div_pos hρ₄_pos hρR_pos)
          ((div_le_one hρR_pos).mpr hρ₄_le_ρR)
      rw [logb_div_eq_add hρ_pos hρ₂_pos hρnew_pos, logb_div_eq_add hρ₂_pos hρ₃_pos hρnew_pos,
        logb_div_eq_add hρ₃_pos hρ₄_pos hρnew_pos, logb_div_eq_add hρ₄_pos hρR_pos hρnew_pos,
        logb_div_eq_add hρR_pos hρR'_pos hρnew_pos, logb_div_eq_add hρR'_pos hρB1_pos hρnew_pos]
      linarith only [hL₀, hρ4R, hlog_ρ2, hlog_ρ3, hlog_ρ4, hlog_ρR', hlog_ρB1, hlog_br1]
    rw [hlog_split hρ_pos hρnew_pos]
    cast_linarith [hρ_lb, hlog_tot]
  · have hmax_le : max (1 : ℝ) (Λ_card : ℝ) ≤ (2 : ℝ) ^ 58 * L₀ ^ 6 :=
      max_le (by linarith only [one_le_pow₀ (n := 6) hL₀, show (1 : ℝ) ≤ (2 : ℝ) ^ 58 by norm_num])
        (by linarith only [hΛ_le, hq_lt])
    have hinv : 1 / ρ_new ≤ L₀ ^ 6 * (2 : ℝ) ^ 65 := by
      have hrat := div_le_two_mul_of_half_div_le (a := 1) hρnew_pos
        (by positivity : (0 : ℝ) < 64 * max (1 : ℝ) (Λ_card : ℝ))
        (by linarith only [hbr2, show (1 / (64 * max (1 : ℝ) (Λ_card : ℝ))) * 1 / 2 =
          (1 / 2 : ℝ) * (1 / (64 * max (1 : ℝ) (Λ_card : ℝ))) by ring])
      linarith only [hrat, hmax_le]
    have h1 := Real.logb_le_logb_add_of_le_mul_pow one_lt_two (one_div_pos.mpr hρnew_pos) hinv
    rw [Real.logb_pow] at h1
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 10 * L₀ := by positivity
    cast_linarith [h1, hlogL0, ht_nn, hL₀]
  · have hlog_br3 : Real.logb 2 (ρ₂ / ρ_new) < 34 + 92 * L₀ := by
      have hrat : ρ₂ / ρ_new ≤ (200 * D * (1 / α₂) ^ 2) * (2 : ℝ) ^ 24 := by
        rw [div_le_iff₀ hρnew_pos]
        have h1 : ρ₂ = ((200 * D * (1 / α₂) ^ 2) * (2 : ℝ) ^ 24) * ((1 / 2 : ℝ) * ρ_cap) := by
          dsimp only [ρ_cap]
          field_simp [hD_pos.ne', hα₂_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left hbr3 (by positivity)
      have h12 : (1 / α₂) ^ 2 ≤ (2 / α₂) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) hα₂_pos.le) 2
      have h1 := Real.logb_le_logb_add_of_le_mul_pow one_lt_two (div_pos hρ₂_pos hρnew_pos)
        (hrat.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by positivity))
          (by positivity)))
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) hD_pos.ne',
        Real.logb_pow] at h1
      linarith only [h1, hlog200, hlog_D, hlog_α₂, hL_le]
    rw [hlog_split hρ_pos hρnew_pos, logb_div_eq_add hρ_pos hρ₂_pos hρnew_pos]
    cast_linarith [hρ_lb, hlog_ρ2, hlog_br3, hL₀]

/-- Helper for `density_increment_step`: executes the main Lemmas 2.3–2.6 pipeline on an
already-aligned translate `A'`. -/
lemma density_increment_main_pipeline {n M : ℕ} [NeZero M] (hodd : Odd M)
    {L₀ α ρ ρ₂ ρ₃ ρ₄ : ℝ} {t : ℕ} {Γ A' : Finset (Vec n M)}
    (hL₀ : 1 ≤ L₀) (hreg : IsRegularBohr Γ ρ)
    (hreg₂ : IsRegularBohr Γ ρ₂) (hreg₃ : IsRegularBohr Γ ρ₃) (hreg₄ : IsRegularBohr Γ ρ₄)
    (hfree' : ThreeAPFree (A' : Set (Vec n M)))
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hL_ge1 : 1 ≤ Real.logb 2 (2 / α)) (hL_le : Real.logb 2 (2 / α) ≤ L₀)
    (hlog_D : Real.logb 2 (max (1 : ℝ) (Γ.card : ℝ)) < 88 * L₀)
    (hlog200 : Real.logb 2 200 < 8)
    (hΓ_card : (Γ.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6)
    (hρ_lb : Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀)
    (hρ₃_hi : ρ₃ ≤ ((2 : ℝ) ^ (-7 : ℤ) * α / (200 * max (1 : ℝ) (Γ.card : ℝ))) * ρ₂)
    (hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃)
    (hlog_ρ2 : Real.logb 2 (ρ / ρ₂) < 34 + 89 * L₀)
    (hlog_ρ3 : Real.logb 2 (ρ₂ / ρ₃) < 16 + 89 * L₀)
    (hlog_ρ4 : Real.logb 2 (ρ₃ / ρ₄) < 16 + 90 * L₀)
    (hα₂_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α <
      ((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))
    (hα₃_lo : (1 - (2 : ℝ) ^ (-21 : ℤ)) * α <
      ((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ))
    (hp₁_ge2 : 2 ≤ 2 * Nat.ceil (Real.logb 2 (2 /
      (((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)))))
    (hconv : (1 / 2 : ℝ) ^ (2 * Nat.ceil (Real.logb 2 (2 /
      (((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ))))) <
      (1 / (((bohr (Γ.image halfG) ρ₄).card : ℝ) * ((bohr (Γ.image halfG) ρ₃).card : ℝ))) *
        ∑ r₁ ∈ bohr (Γ.image halfG) ρ₄, ∑ r₂ ∈ bohr (Γ.image halfG) ρ₃,
          (convB (bohr Γ ρ₂)
            (fun x => (((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ *
              indSet (A' ∩ bohr Γ ρ₂) x - indSet (bohr Γ ρ₂) x)
            (fun x => (((A' ∩ bohr Γ ρ₂).card : ℝ) / ((bohr Γ ρ₂).card : ℝ))⁻¹ *
              indSet (A' ∩ bohr Γ ρ₂) x - indSet (bohr Γ ρ₂) x)
            (r₁ + r₂)) ^ (2 * Nat.ceil (Real.logb 2 (2 /
              (((A' ∩ bohr Γ ρ₃).card : ℝ) / ((bohr Γ ρ₃).card : ℝ)))))) :
    ∃ (Γ' : Finset (Vec n M)) (ρ' : ℝ) (A'' : Finset (Vec n M)),
      IsRegularBohr Γ' ρ' ∧ ThreeAPFree (A'' : Set (Vec n M)) ∧
      (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤ ((A'' ∩ bohr Γ' ρ').card : ℝ) / ((bohr Γ' ρ').card : ℝ) ∧
      (Γ'.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 ∧
      Real.logb 2 (1 / ρ') ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀ := by
  classical
  set d : ℝ := (Γ.card : ℝ)
  set D : ℝ := max (1 : ℝ) d
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 d)
  set L := Real.logb 2 (2 / α)
  set B₂ := bohr Γ ρ₂
  set B₃ := bohr Γ ρ₃
  set A₂ := A' ∩ B₂
  set A₃ := A' ∩ B₃
  set α₂ := (A₂.card : ℝ) / (B₂.card : ℝ)
  set α₃ := (A₃.card : ℝ) / (B₃.card : ℝ)
  obtain ⟨hB₂_ne, hB₂_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₂.left.le (B := B₂) rfl
  obtain ⟨hB₃_ne, hB₃_pos⟩ := bohr_nonempty_and_card_pos Γ hreg₃.left.le rfl
  have hα₂_gt78 : (7 / 8 : ℝ) * α < α₂ := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₂_lo
  have hα₃_gt78 : (7 / 8 : ℝ) * α < α₃ := seven_eighths_lt_of_one_sub_pow21 hα_pos hα₃_lo
  have hα₂_pos : 0 < α₂ := lt_trans (by positivity) hα₂_gt78
  have hα₃_pos : 0 < α₃ := lt_trans (by positivity) hα₃_gt78
  have hα₂_le1 : α₂ ≤ 1 := subset_density_le_one inter_subset_right hB₂_ne
  have hα₃_le1 : α₃ ≤ 1 := subset_density_le_one inter_subset_right hB₃_ne
  have hA₂_ne : A₂.Nonempty := nonempty_of_div_card_pos hα₂_pos
  set p₁ := 2 * Nat.ceil (Real.logb 2 (2 / α₃))
  obtain ⟨ρ_R, hρR_mem, hLp2⟩ := lemma_2_3_repaired_unbalancing hodd hreg₂ hreg₃ hreg₄
    hα_pos hα_le1 hρ₃_hi hρ₄_le_ρ₃ inter_subset_right hα₂_gt78 hp₁_ge2 hconv
  set Γ_R := Γ.image halfG
  have hΓR_card : Γ_R.card = Γ.card := card_image_of_injective Γ (halfG_injective hodd)
  have hregR : IsRegularBohr Γ_R ρ_R :=
    isRegularBohr_image_halfG hodd (hρR_mem.elim (fun h => h ▸ hreg₄) (fun h => h ▸ hreg₃))
  have hρR_le : ρ_R ≤ ρ₃ := hρR_mem.elim (fun h => h ▸ hρ₄_le_ρ₃) (fun h => h ▸ le_rfl)
  have hρ₄_le_ρR : ρ₄ ≤ ρ_R := hρR_mem.elim (fun h => h ▸ le_rfl) (fun h => h ▸ hρ₄_le_ρ₃)
  obtain ⟨S, hS_sub, hS_ne, hσ_lb, hheavy⟩ := lemma_2_4_sifting hodd hreg₂ hregR.left hρR_le
    hα_pos hα_le1 hρ₃_hi inter_subset_right hA₂_ne (by omega : 1 ≤ 8 * p₁) hLp2
  set R := bohr Γ_R ρ_R
  set σ := (S.card : ℝ) / (R.card : ℝ)
  obtain ⟨hR_ne, hR_pos⟩ := bohr_nonempty_and_card_pos Γ_R hregR.left.le (B := R) rfl
  have hσ_pos : 0 < σ := div_pos (Nat.cast_pos.mpr hS_ne.card_pos) hR_pos
  have hσ_le1 : σ ≤ 1 := subset_density_le_one hS_sub hR_ne
  set k₂ := Nat.ceil (9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂))
  have hk₂_ge9 : 9 ≤ k₂ := by
    have hnn := Real.logb_nonneg (b := 2) (by norm_num) ((one_le_div hα₂_pos).mpr hα₂_le1)
    exact_mod_cast (show (9 : ℝ) ≤ 9 + (1 / 2 : ℝ) * Real.logb 2 (1 / α₂) by
      linarith only [hnn]).trans (Nat.le_ceil _)
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨ρ_R', ⟨hρR'_lo, hρR'_hi⟩, hregR'⟩ :=
    exists_regularBohr_div_mul_200 Γ_R hregR (c := 16 * (k₂ : ℝ)) (by cast_linarith [hk₂_ge9])
  obtain ⟨T₀, z₀, hT₀_sub, hT₀_ne, hτ_lb, hcorr_gt⟩ := lemma_2_5_croot_sisask hregR hregR'
    (corrB_scaled_indSet_nonneg hα₂_pos.le) hS_sub hS_ne hk₂_ge9 hρR'_hi hheavy
  set R' := bohr Γ_R ρ_R'
  set τ := (T₀.card : ℝ) / (R'.card : ℝ)
  obtain ⟨hR'_ne, hR'_pos⟩ := bohr_nonempty_and_card_pos Γ_R hregR'.left.le (B := R') rfl
  have hτ_pos : 0 < τ := div_pos (Nat.cast_pos.mpr hT₀_ne.card_pos) hR'_pos
  have hτ_le1 : τ ≤ 1 := subset_density_le_one hT₀_sub hR'_ne
  have hlog_α_lt {α' : ℝ} (hα'_pos : 0 < α') (hgt : (7 / 8 : ℝ) * α < α') :
      Real.logb 2 (2 / α') < 2 * L := by
    have hlt : 2 / α' < 2 * (2 / α) := by
      rw [div_lt_iff₀ hα'_pos, show 2 * (2 / α) * α' = (4 * α') / α by ring, lt_div_iff₀ hα_pos]
      linarith only [hgt, hα_pos]
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h1
    linarith only [h1, hL_ge1]
  have hlog_α₂ := hlog_α_lt hα₂_pos hα₂_gt78
  have hlog_α₃ := hlog_α_lt hα₃_pos hα₃_gt78
  obtain ⟨_, hk₂_lt, hq_lt⟩ := constant_chain_params hL₀ hL_ge1 hL_le hα₂_pos hα₂_le1
    hα₃_pos hα₃_le1 hlog_α₂ hlog_α₃ hσ_pos hσ_le1 hσ_lb hτ_pos hτ_le1 hτ_lb
  have hΔ_mass := lemma_2_6_step1_large_spectrum hB₂_ne inter_subset_right hA₂_ne hT₀_ne z₀
    (Nat.le_ceil _) hcorr_gt
  set Rmax := Nat.floor (16 * Real.log (5 / (2 * τ)))
  set q := Rmax + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨ρ_B1, ⟨hρB1_lo, hρB1_hi⟩, hregB1⟩ :=
    exists_regularBohr_div_mul_200 Γ_R hregR' (c := 8 * (q : ℝ)) (by
      dsimp only [q]; cast_linarith [Nat.succ_pos Rmax])
  set ρ_cap : ℝ := ((2 : ℝ) ^ (-23 : ℤ) * α₂ ^ 2 / (200 * D)) * ρ₂
  obtain ⟨Λ, ρ_new, _, hΛ_card, hreg_new, hρnew_lo, hρnew_hi, hΔ_flat⟩ :=
    lemma_2_6_step2_maximal_chang (ρ_cap := ρ_cap) hregR' hregB1 hT₀_sub hT₀_ne hρB1_hi
      (by have hρ₂_pos := hreg₂.left; dsimp only [ρ_cap]; positivity)
  obtain ⟨xStar, hxStar_gt⟩ := lemma_2_6_step3_density_increment hodd hreg₂ hreg_new hα_pos
    inter_subset_right (hρnew_hi.trans ((min_le_right _ _).trans (min_le_right _ _)))
    hα₂_lo hΔ_mass hΔ_flat
  have hΛ_lt_q : (Λ.card : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_of_le hΛ_card)
  refine ⟨Γ_R ∪ Λ, ρ_new, A'.image (· - xStar), hreg_new,
    threeAPFree_image_sub hfree' xStar, ?_, ?_, ?_⟩
  · have hcard_le : ((A₂ ∩ (bohr (Γ_R ∪ Λ) ρ_new).image (· + xStar)).card : ℝ) ≤
        ((A' ∩ (bohr (Γ_R ∪ Λ) ρ_new).image (· + xStar)).card : ℝ) := by
      exact_mod_cast card_le_card (inter_subset_inter inter_subset_left Subset.rfl)
    rw [card_inter_image_add_eq]
    exact hxStar_gt.le.trans (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _))
  · cast_linarith [show (Γ_R ∪ Λ).card ≤ Γ.card + Λ.card from hΓR_card ▸ card_union_le Γ_R Λ,
      hΓ_card, hΛ_lt_q, hq_lt]
  · have hDR_eq : max (1 : ℝ) (Γ_R.card : ℝ) = D := by dsimp only [D, d]; rw [hΓR_card]
    rw [hDR_eq] at hρR'_lo hρB1_lo hρnew_lo
    exact logb_new_radius_le hL₀ hL_le hD_pos hlog_D hlog200 hreg.left hreg₂.left hreg₃.left
      hreg₄.left hregR.left hregR'.left hregB1.left hreg_new.left hρ₄_le_ρR hα₂_pos hlog_α₂
      hk₂_pos hk₂_lt hq_pos hq_lt hΛ_lt_q hρ_lb hlog_ρ2 hlog_ρ3 hlog_ρ4 hρR'_lo hρB1_lo hρnew_lo

/-- Pick a regular sub-Bohr scale `ρ' ∈ [η * ρ / 2, η * ρ]` for `η = 2^{-k} * α^m / (200 * D)`
together with its `log₂(ρ / ρ')` radius-drop bound. -/
lemma exists_regularBohr_pow2_alpha {n M : ℕ} [NeZero M] (Γ : Finset (Vec n M))
    {ρ α L₀ : ℝ} (hreg : IsRegularBohr Γ ρ) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hL_le : Real.logb 2 (2 / α) ≤ L₀)
    (hlog_D : Real.logb 2 (max (1 : ℝ) (Γ.card : ℝ)) < 88 * L₀)
    (hlog200 : Real.logb 2 200 < 8) {k m : ℕ} (hm : m ≤ k + 1) :
    let D := max (1 : ℝ) (Γ.card : ℝ)
    let η := (2 : ℝ) ^ (-(k : ℤ)) * α ^ m / (200 * D)
    ∃ ρ', (η * ρ / 2 ≤ ρ' ∧ ρ' ≤ η * ρ) ∧ IsRegularBohr Γ ρ' ∧
      Real.logb 2 (ρ / ρ') < ((k + 1 - m : ℕ) : ℝ) + 8 + 88 * L₀ + (m : ℝ) * L₀ := by
  dsimp only
  set D : ℝ := max (1 : ℝ) (Γ.card : ℝ)
  set η : ℝ := (2 : ℝ) ^ (-(k : ℤ)) * α ^ m / (200 * D)
  obtain ⟨hD_ge1, _, hD_pos⟩ := max_one_card_bounds Γ
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]; rw [div_le_one (by positivity)]
    have h2k : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hαm : α ^ m ≤ 1 := pow_le_one₀ hα_pos.le hα_le1
    linarith only [mul_le_mul h2k hαm (pow_nonneg hα_pos.le m) zero_le_one, hD_ge1]
  obtain ⟨ρ', ⟨hρ'_lo, hρ'_hi⟩, hreg'⟩ := exists_isRegularBohr Γ
    (mul_pos hη_pos hreg.left) ((mul_le_of_le_one_left hreg.left.le hη_le1).trans hreg.right.left)
  refine ⟨ρ', ⟨hρ'_lo, hρ'_hi⟩, hreg', ?_⟩
  have hrat : ρ / ρ' ≤ (2 : ℝ) ^ (k + 1 - m) * 200 * D * (2 / α) ^ m := by
    rw [div_le_iff₀ hreg'.left]
    have hpow : (2 : ℝ) ^ (k + 1 - m) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(k : ℤ)) = 2 := by
      rw [← pow_add, show k + 1 - m + m = k + 1 by omega, ← zpow_natCast,
        ← zpow_add₀ (by norm_num)]
      norm_num
    have h1 : ρ = ((2 : ℝ) ^ (k + 1 - m) * 200 * D * (2 / α) ^ m) * (η * ρ / 2) := by
      dsimp only [η, D]
      rw [div_pow]
      have hαm : α ^ m ≠ 0 := pow_ne_zero m hα_pos.ne'
      calc
        ρ = ((2 : ℝ) ^ (k + 1 - m) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(k : ℤ)) / 2) * ρ := by
              rw [hpow]; ring
        _ = _ := by field_simp [hD_pos.ne', hαm]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hρ'_lo (by positivity)
  have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hreg.left hreg'.left) hrat
  have h2 : Real.logb 2 ((2 : ℝ) ^ (k + 1 - m) * 200 * D * (2 / α) ^ m) =
      ((k + 1 - m : ℕ) : ℝ) + Real.logb 2 200 + Real.logb 2 D + (m : ℝ) * Real.logb 2 (2 / α) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) hD_pos.ne',
      Real.logb_mul (by positivity) (by norm_num), Real.logb_two_pow, Real.logb_pow]
  have hL_mul : (m : ℝ) * Real.logb 2 (2 / α) ≤ (m : ℝ) * L₀ :=
    mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg m)
  linarith only [h1, h2, hlog200, hlog_D, hL_mul]

/-- One density-increment step in the Kelley–Meka / Bloom–Sisask iteration (combining Lemmas
2.1–2.6 and the explicit constant chain). -/
lemma density_increment_step {n M : ℕ} [NeZero M] (hodd : Odd M)
    {L₀ : ℝ} (hL₀ : 1 ≤ L₀) {t : ℕ} (ht : (t : ℝ) < (2 : ℝ) ^ 23 * L₀)
    {Γ : Finset (Vec n M)} {ρ : ℝ} (hreg : IsRegularBohr Γ ρ)
    {A : Finset (Vec n M)} (hfree : ThreeAPFree (A : Set (Vec n M)))
    (hα_pos : 0 < ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ))
    (hL_le : Real.logb 2 (2 / (((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ))) ≤ L₀)
    (hΓ_card : (Γ.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6)
    (hρ_lb : Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀) :
    let α := ((A ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)
    (∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ 1 / 2 ∧ Real.logb 2 (1 / ρ₂) < (2 : ℝ) ^ 35 * L₀ ^ 2 ∧
      α ^ 2 * ((bohr Γ ρ₂).card : ℝ) < 32) ∨
    (∃ (Γ' : Finset (Vec n M)) (ρ' : ℝ) (A' : Finset (Vec n M)),
      IsRegularBohr Γ' ρ' ∧ ThreeAPFree (A' : Set (Vec n M)) ∧
      (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤ ((A' ∩ bohr Γ' ρ').card : ℝ) / ((bohr Γ' ρ').card : ℝ) ∧
      (Γ'.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 ∧
      Real.logb 2 (1 / ρ') ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀) := by
  classical
  dsimp only
  set B₀ := bohr Γ ρ
  set α := ((A ∩ B₀).card : ℝ) / (B₀.card : ℝ)
  set D : ℝ := max (1 : ℝ) (Γ.card : ℝ)
  obtain ⟨hB₀_ne, _⟩ := bohr_nonempty_and_card_pos Γ hreg.left.le rfl
  have hα_le1 : α ≤ 1 := subset_density_le_one inter_subset_right hB₀_ne
  obtain ⟨hD_ge1, _, hD_pos⟩ := max_one_card_bounds Γ
  have hL_ge1 : 1 ≤ Real.logb 2 (2 / α) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      ((le_div_iff₀ hα_pos).mpr (by linarith only [hα_le1]))
  -- Bound `logb 2 D < 88 * L₀`.
  have hD_le : D ≤ (2 : ℝ) ^ 81 * L₀ ^ 7 := max_le
    (by linarith only [one_le_pow₀ (n := 7) hL₀, show (1 : ℝ) ≤ (2 : ℝ) ^ 81 by norm_num])
    (hΓ_card.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.le (by positivity)) (by positivity)).trans_eq (by ring)))
  have hlog_D : Real.logb 2 D < 88 * L₀ := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hD_pos hD_le
    have h2 : Real.logb 2 ((2 : ℝ) ^ 81 * L₀ ^ 7) = 81 + 7 * Real.logb 2 L₀ := by
      rw [Real.logb_mul (by positivity) (pow_pos (lt_of_lt_of_le zero_lt_one hL₀) 7).ne',
        Real.logb_two_pow, Real.logb_pow]
      norm_num
    linarith only [h1, h2, hL₀, logb_two_lt_self (lt_of_lt_of_le zero_lt_one hL₀)]
  have hlog200 : Real.logb 2 200 < 8 := by
    have h1 : Real.logb 2 200 < Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rwa [Real.logb_two_pow, Nat.cast_ofNat] at h1
  -- Pick regular scale `ρ₂`.
  obtain ⟨ρ₂, ⟨_, hρ₂_hi⟩, hreg₂, hlog_ρ2_raw⟩ :=
    exists_regularBohr_pow2_alpha Γ hreg hα_pos hα_le1 hL_le hlog_D hlog200 (k := 25) (m := 1)
      (by omega)
  have hlog_ρ2 : Real.logb 2 (ρ / ρ₂) < 34 + 89 * L₀ := by
    norm_num at hlog_ρ2_raw
    linarith only [hlog_ρ2_raw]
  -- Check small-set guard **(HB)**: if `α ^ 2 * |B₂| < 32`, return termination (Left).
  by_cases hHB : 32 ≤ α ^ 2 * ((bohr Γ ρ₂).card : ℝ)
  · right
    obtain ⟨ρ₃, ⟨_, hρ₃_hi⟩, hreg₃, hlog_ρ3_raw⟩ :=
      exists_regularBohr_pow2_alpha Γ hreg₂ hα_pos hα_le1 hL_le hlog_D hlog200 (k := 7) (m := 1)
        (by omega)
    obtain ⟨ρ₄, ⟨_, hρ₄_hi⟩, hreg₄, hlog_ρ4_raw⟩ :=
      exists_regularBohr_pow2_alpha Γ hreg₃ hα_pos hα_le1 hL_le hlog_D hlog200 (k := 7) (m := 2)
        (by omega)
    have hlog_ρ3 : Real.logb 2 (ρ₂ / ρ₃) < 16 + 89 * L₀ := by
      norm_num at hlog_ρ3_raw
      linarith only [hlog_ρ3_raw]
    have hlog_ρ4 : Real.logb 2 (ρ₃ / ρ₄) < 16 + 90 * L₀ := by
      norm_num at hlog_ρ4_raw
      linarith only [hlog_ρ4_raw]
    have hρ₄_le_ρ₃ : ρ₄ ≤ ρ₃ := hρ₄_hi.trans (mul_le_of_le_one_left hreg₃.left.le
      ((scaled_sq_div_200_le_inv_100 (by norm_num) hα_pos.le hα_le1 hD_pos).trans
        ((div_le_one (by positivity)).mpr (by linarith only [hD_ge1]))))
    have hΓ_succ : (Γ.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 := by
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ 58 * L₀ ^ 6 := by positivity
      cast_linarith [hΓ_card, hnn]
    have hstep_inc {ρ' : ℝ} (hreg' : IsRegularBohr Γ ρ')
        (hlog' : Real.logb 2 (1 / ρ') ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀)
        (hinc : ∃ x₀ ∈ B₀, (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤
          ((A ∩ (bohr Γ ρ').image (· + x₀)).card : ℝ) / ((bohr Γ ρ').card : ℝ)) :
        ∃ (Γ' : Finset (Vec n M)) (ρ' : ℝ) (A' : Finset (Vec n M)),
          IsRegularBohr Γ' ρ' ∧ ThreeAPFree (A' : Set (Vec n M)) ∧
          (1 + (2 : ℝ) ^ (-22 : ℤ)) * α ≤
            ((A' ∩ bohr Γ' ρ').card : ℝ) / ((bohr Γ' ρ').card : ℝ) ∧
          (Γ'.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 ∧
          Real.logb 2 (1 / ρ') ≤ 2 + ((t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 10 * L₀ := by
      obtain ⟨x₀, _, hx₀⟩ := hinc
      exact ⟨Γ, ρ', A.image (· - x₀), hreg', threeAPFree_image_sub hfree x₀,
        by rwa [card_inter_image_add_eq], hΓ_succ, hlog'⟩
    -- Invoke Lemma 2.2.
    simp only [pow_one, Nat.cast_ofNat] at hρ₂_hi hρ₃_hi
    simp only [Nat.cast_ofNat] at hρ₄_hi
    rcases lemma_2_2_alignment_and_holder hodd hreg hfree hreg₂ hreg₃ hreg₄ hα_pos
        hρ₂_hi hρ₃_hi hρ₄_hi hHB with hinc2 | hinc3 | hmain
    · exact hstep_inc hreg₂ (by
        rw [logb_one_div_eq_add_div hreg.left hreg₂.left]
        cast_linarith [hρ_lb, hlog_ρ2, hL₀]) hinc2
    · exact hstep_inc hreg₃ (by
        rw [logb_one_div_eq_add_div hreg.left hreg₃.left,
          show Real.logb 2 (ρ / ρ₃) = Real.logb 2 (ρ / ρ₂) + Real.logb 2 (ρ₂ / ρ₃) by
            rw [← Real.logb_mul (div_pos hreg.left hreg₂.left).ne'
              (div_pos hreg₂.left hreg₃.left).ne', div_mul_div_cancel₀ hreg₂.left.ne']]
        cast_linarith [hρ_lb, hlog_ρ2, hlog_ρ3, hL₀]) hinc3
    · obtain ⟨x₀, hα₂_lo, _, hα₃_lo, _, hp₁_ge2, hconv⟩ := hmain
      exact density_increment_main_pipeline hodd hL₀ hreg hreg₂ hreg₃ hreg₄
        (threeAPFree_image_sub hfree x₀) hα_pos hα_le1 hL_ge1 hL_le hlog_D hlog200
        hΓ_card hρ_lb hρ₃_hi hρ₄_le_ρ₃ hlog_ρ2 hlog_ρ3 hlog_ρ4 hα₂_lo hα₃_lo hp₁_ge2 hconv
  · left
    push Not at hHB
    refine ⟨ρ₂, hreg₂.left, hreg₂.right.left.trans (by norm_num), ?_, hHB⟩
    rw [logb_one_div_eq_add_div hreg.left hreg₂.left]
    have h1 : (t : ℝ) * (2 : ℝ) ^ 10 * L₀ ≤ (2 : ℝ) ^ 33 * L₀ ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le (by positivity))
        (by linarith only [hL₀])).trans_eq (by ring)
    have hL2 : (1 : ℝ) ≤ L₀ ^ 2 := one_le_pow₀ hL₀
    have hL12 : L₀ ≤ L₀ ^ 2 := le_self_pow₀ hL₀ (by decide)
    linarith only [hρ_lb, hlog_ρ2, h1, hL2, hL12]

/-- Dirichlet termination bound: when a Bohr set `bohr Γ ρ₂` of controlled rank and log-radius
violates `(HB)` (`α₀ ^ 2 * |bohr Γ ρ₂| < 32`), Dirichlet's volume lower bound forces
`log₂(M ^ n) < 2 ^ 117 * L₀ ^ 9`. -/
lemma logb_card_lt_of_small_bohr {n M : ℕ} [NeZero M]
    {Γ : Finset (Vec n M)} {ρ₂ α₀ L₀ : ℝ}
    (hL₀ : 1 ≤ L₀) (hα₀_pos : 0 < α₀) (hL₀_eq : L₀ = Real.logb 2 (2 / α₀))
    (hρ₂_pos : 0 < ρ₂) (hρ₂_le : ρ₂ ≤ 1 / 2)
    (hlog_ρ₂ : Real.logb 2 (1 / ρ₂) < (2 : ℝ) ^ 35 * L₀ ^ 2)
    (hΓ_lt : (Γ.card : ℝ) < (2 : ℝ) ^ 81 * L₀ ^ 7)
    (hsmall : α₀ ^ 2 * ((bohr Γ ρ₂).card : ℝ) < 32) :
    Real.logb 2 ((M : ℝ) ^ n) < (2 : ℝ) ^ 117 * L₀ ^ 9 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  have hB₂_pos : (0 : ℝ) < ((bohr Γ ρ₂).card : ℝ) :=
    Nat.cast_pos.mpr (bohr_nonempty Γ hρ₂_pos.le).card_pos
  have hB₂_lt : ((bohr Γ ρ₂).card : ℝ) < 8 * (2 / α₀) ^ 2 := by
    have h3 : ((bohr Γ ρ₂).card : ℝ) < 32 / α₀ ^ 2 := by
      rwa [lt_div_iff₀ (sq_pos_of_pos hα₀_pos), mul_comm]
    rwa [show (32 : ℝ) / α₀ ^ 2 = 8 * (2 / α₀) ^ 2 by ring] at h3
  have hlog_B2 : Real.logb 2 ((bohr Γ ρ₂).card : ℝ) < 3 + 2 * L₀ := by
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hB₂_pos hB₂_lt
    have h2 : Real.logb 2 (8 * (2 / α₀) ^ 2) = 3 + 2 * L₀ := by
      rw [hL₀_eq, Real.logb_mul (by norm_num) (by positivity),
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_two_pow, Real.logb_pow]
      norm_num
    linarith only [h1, h2]
  have hlog_dir : Real.logb 2 ((M : ℝ) ^ n) ≤
      Real.logb 2 ((bohr Γ ρ₂).card : ℝ) + (Γ.card : ℝ) * (1 + Real.logb 2 (1 / ρ₂)) := by
    have hdir := card_bohr_ge_dirichlet Γ hρ₂_pos hρ₂_le
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdir
    rw [Real.logb_mul hM_pos.ne' (by positivity), Real.logb_pow (b := 2) (x := ρ₂ / 2),
      Real.logb_div hρ₂_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at h1
    rw [show Real.logb 2 (1 / ρ₂) = -Real.logb 2 ρ₂ by rw [one_div, Real.logb_inv]]
    linarith only [h1]
  have h1ρ₂_nn : 0 ≤ 1 + Real.logb 2 (1 / ρ₂) := by
    have hge1 : (1 : ℝ) ≤ 1 / ρ₂ := (one_le_div hρ₂_pos).mpr (by linarith only [hρ₂_le])
    linarith only [Real.logb_nonneg (b := 2) (by norm_num) hge1]
  have hprod : (Γ.card : ℝ) * (1 + Real.logb 2 (1 / ρ₂)) ≤
      ((2 : ℝ) ^ 81 * L₀ ^ 7) * (1 + (2 : ℝ) ^ 35 * L₀ ^ 2) :=
    mul_le_mul hΓ_lt.le (by linarith only [hlog_ρ₂]) h1ρ₂_nn (by positivity)
  have hL9 : L₀ ≤ L₀ ^ 9 := le_self_pow₀ hL₀ (by decide)
  have hL7 : L₀ ^ 7 ≤ L₀ ^ 9 := pow_le_pow_right₀ hL₀ (by decide)
  have h1_L9 : 1 ≤ L₀ ^ 9 := one_le_pow₀ hL₀
  have hexp : ((2 : ℝ) ^ 81 * L₀ ^ 7) * (1 + (2 : ℝ) ^ 35 * L₀ ^ 2) =
      (2 : ℝ) ^ 81 * L₀ ^ 7 + (2 : ℝ) ^ 116 * L₀ ^ 9 := by ring
  have hnum : (3 : ℝ) + 2 + (2 : ℝ) ^ 81 + (2 : ℝ) ^ 116 < (2 : ℝ) ^ 117 := by norm_num
  have hnum_L9 := mul_lt_mul_of_pos_right hnum (lt_of_lt_of_le zero_lt_one h1_L9)
  linarith only [hlog_dir, hlog_B2, hprod, hL9, hL7, h1_L9, hexp, hnum_L9]

/-- Master iteration theorem (internal): proves Theorem 2.7(1) over `Fin n → ZMod M`. -/
lemma master_kelleyMeka_threshold {n M : ℕ} (hodd : Odd M)
    {A : Finset (Vec n M)} (hA : A.Nonempty) (hfree : ThreeAPFree (A : Set (Vec n M))) :
    Real.logb 2 ((M : ℝ) ^ n) <
      (2 : ℝ) ^ 117 * (Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))) ^ 9 := by
  have hM_ne : M ≠ 0 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have : NeZero M := ⟨hM_ne⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hA_le_G : (A.card : ℝ) ≤ (M : ℝ) ^ n := by
    have h1 : A.card ≤ Fintype.card (Vec n M) := card_le_univ A
    rw [card_vec] at h1
    exact_mod_cast h1
  set α₀ : ℝ := (A.card : ℝ) / ((M : ℝ) ^ n)
  have hα₀_pos : 0 < α₀ := div_pos hA_pos hM_pos
  set L₀ : ℝ := Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))
  have h2α₀ : 2 / α₀ = 2 * (M : ℝ) ^ n / (A.card : ℝ) := by
    dsimp only [α₀]
    field_simp [hM_pos.ne', hA_pos.ne']
  have hL₀_ge1 : 1 ≤ L₀ := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      ((le_div_iff₀ hA_pos).mpr (by linarith))
  set Tmax : ℕ := Nat.ceil ((2 : ℝ) ^ 23 * L₀)
  let ValidState : ℕ → Prop := fun t =>
    ∃ (Γ : Finset (Vec n M)) (ρ : ℝ) (At : Finset (Vec n M)),
      IsRegularBohr Γ ρ ∧ ThreeAPFree (At : Set (Vec n M)) ∧
      α₀ * (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t ≤
        ((At ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ) ∧
      (Γ.card : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ 58 * L₀ ^ 6 ∧
      Real.logb 2 (1 / ρ) ≤ 2 + (t : ℝ) * (2 : ℝ) ^ 10 * L₀
  have ht_lt : ∀ t, ValidState t → (t : ℝ) < (2 : ℝ) ^ 23 * L₀ := by
    intro t ⟨Γ, ρ, At, hreg, _, hα_lb, _, _⟩
    have hα_le1 : ((At ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ) ≤ 1 :=
      subset_density_le_one inter_subset_right (bohr_nonempty Γ hreg.left.le)
    have hpow_le : (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t ≤ 1 / α₀ :=
      (le_div_iff₀ hα₀_pos).mpr (mul_comm _ α₀ ▸ hα_lb.trans hα_le1)
    have hlog_pow : (t : ℝ) * Real.logb 2 (1 + (2 : ℝ) ^ (-22 : ℤ)) ≤ Real.logb 2 (1 / α₀) := by
      rw [← Real.logb_pow]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
    have hlog_step : (2 : ℝ) ^ (-22 : ℤ) ≤ Real.logb 2 (1 + (2 : ℝ) ^ (-22 : ℤ)) :=
      logb_two_one_add_ge (by norm_num) (by norm_num)
    have hlog_lt : Real.logb 2 (1 / α₀) < L₀ := by
      rw [show L₀ = Real.logb 2 (2 / α₀) by rw [h2α₀]]
      exact Real.logb_lt_logb (by norm_num) (by positivity)
        (div_lt_div_of_pos_right (by norm_num) hα₀_pos)
    have ht22 : (t : ℝ) * (2 : ℝ) ^ (-22 : ℤ) < L₀ :=
      (mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg t)).trans_lt (hlog_pow.trans_lt hlog_lt)
    have h22 : (2 : ℝ) ^ 22 * (2 : ℝ) ^ (-22 : ℤ) = 1 := by norm_num
    have hmul22 := mul_lt_mul_of_pos_left ht22 (by positivity : (0 : ℝ) < (2 : ℝ) ^ 22)
    have hcancel : (2 : ℝ) ^ 22 * ((t : ℝ) * (2 : ℝ) ^ (-22 : ℤ)) = (t : ℝ) := by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ 22), mul_assoc, h22, mul_one]
    linarith only [hmul22, hcancel]
  -- Induction on remaining steps `k` from `0` to `Tmax`.
  have hind : ∀ k ≤ Tmax, ValidState (Tmax - k) →
      Real.logb 2 ((M : ℝ) ^ n) < (2 : ℝ) ^ 117 * L₀ ^ 9 := by
    intro k
    induction k with
    | zero =>
      intro _ hst
      rw [Nat.sub_zero] at hst
      linarith [ht_lt Tmax hst, Nat.le_ceil ((2 : ℝ) ^ 23 * L₀)]
    | succ k ih =>
      intro hk hst
      set t := Tmax - (k + 1)
      have ht_bound : (t : ℝ) < (2 : ℝ) ^ 23 * L₀ := ht_lt t hst
      obtain ⟨Γ, ρ, At, hreg, hfree_t, hα_lb, hΓ_card, hρ_lb⟩ := hst
      set α := ((At ∩ bohr Γ ρ).card : ℝ) / ((bohr Γ ρ).card : ℝ)
      have hα_ge_α₀ : α₀ ≤ α :=
        (le_mul_of_one_le_right hα₀_pos.le (one_le_pow₀ (by norm_num))).trans hα_lb
      have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα_ge_α₀
      have hL_le : Real.logb 2 (2 / α) ≤ L₀ := by
        rw [show L₀ = Real.logb 2 (2 / α₀) by rw [h2α₀]]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) hα₀_pos hα_ge_α₀)
      rcases density_increment_step hodd hL₀_ge1 ht_bound hreg hfree_t hα_pos hL_le hΓ_card hρ_lb
        with ⟨ρ₂, hρ₂_pos, hρ₂_le, hlog_ρ₂, hsmall⟩ | ⟨Γ', ρ', A', hreg', hfree', hα_inc, hΓ', hρ'⟩
      · have hΓ_lt : (Γ.card : ℝ) < (2 : ℝ) ^ 81 * L₀ ^ 7 := hΓ_card.trans_lt
          ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht_bound (by positivity))
            (by positivity)).trans_eq (by ring))
        have hsmall₀ : α₀ ^ 2 * ((bohr Γ ρ₂).card : ℝ) < 32 :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα₀_pos.le hα_ge_α₀ 2)
            (Nat.cast_nonneg _)).trans_lt hsmall
        exact logb_card_lt_of_small_bohr hL₀_ge1 hα₀_pos (by dsimp only [L₀]; rw [h2α₀])
          hρ₂_pos hρ₂_le hlog_ρ₂ hΓ_lt hsmall₀
      · refine ih (by omega) (show t + 1 = Tmax - k by dsimp only [t]; omega ▸
          ⟨Γ', ρ', A', hreg', hfree', ?_, hΓ', hρ'⟩)
        rw [pow_succ, show α₀ * ((1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t * (1 + (2 : ℝ) ^ (-22 : ℤ))) =
          (1 + (2 : ℝ) ^ (-22 : ℤ)) * (α₀ * (1 + (2 : ℝ) ^ (-22 : ℤ)) ^ t) by ring]
        exact (mul_le_mul_of_nonneg_left hα_lb (by norm_num)).trans hα_inc
  -- Apply at `k = Tmax` with initial state `(∅, 1 / 4, A)`.
  have hbase : ValidState (Tmax - Tmax) := by
    rw [Nat.sub_self]
    refine ⟨∅, 1 / 4, A, isRegularBohr_empty (by norm_num) le_rfl, hfree, ?_, ?_, ?_⟩
    · simp only [α₀, pow_zero, mul_one, bohr_empty, inter_univ, card_univ, card_vec, Nat.cast_pow,
        le_rfl]
    · simp only [card_empty, Nat.cast_zero, zero_mul, le_rfl]
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [show (1 : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_two_pow,
        Nat.cast_ofNat]
  exact hind Tmax le_rfl hbase

end KelleyMekaInternal

end Cslib.Combinatorics.Additive

public section

namespace Cslib.Combinatorics.Additive

open Finset Real

/-- **1. Master explicit-constant Kelley–Meka / Bloom–Sisask exponent-`1/9` threshold** on
`Fin n → ZMod M`, holding uniformly for every `n : ℕ` and every odd `M : ℕ` (prime or composite,
zero `O(·)` constants; `2 ^ 117 = (2 ^ 13) ^ 9`). -/
theorem logb_card_lt_kelleyMeka_of_threeAPFree {n M : ℕ} (hodd : Odd M)
    {A : Finset (Fin n → ZMod M)} (hA : A.Nonempty)
    (hfree : ThreeAPFree (A : Set (Fin n → ZMod M))) :
    Real.logb 2 ((M : ℝ) ^ n) <
      (2 : ℝ) ^ 117 * (Real.logb 2 (2 * (M : ℝ) ^ n / (A.card : ℝ))) ^ 9 :=
  KelleyMekaInternal.master_kelleyMeka_threshold hodd hA hfree

/-- **2. Explicit quasipolynomial 3-AP upper bound on `Fin n → ZMod M`** (`∀ n : ℕ, ∀ odd M : ℕ`,
uniform in both `n` and `M`). -/
theorem card_le_kelleyMeka_of_threeAPFree_pi {n M : ℕ} (hodd : Odd M)
    {A : Finset (Fin n → ZMod M)}
    (hfree : ThreeAPFree (A : Set (Fin n → ZMod M))) :
    (A.card : ℝ) ≤ 2 * (M : ℝ) ^ n *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 ((M : ℝ) ^ n)) ^ ((1 : ℝ) / 9))) := by
  have hM_ne : M ≠ 0 := hodd.pos.ne'
  have : NeZero M := ⟨hM_ne⟩
  by_cases hdeg : n = 0 ∨ M = 1
  · have hMn : M ^ n = 1 := by rcases hdeg with rfl | rfl <;> simp
    have hcard_le : A.card ≤ 1 := by
      have h := card_le_univ A
      rwa [TorusBohr.card_vec, hMn] at h
    have hMnR : (M : ℝ) ^ n = 1 := by exact_mod_cast hMn
    rw [hMnR, Real.logb_one, Real.zero_rpow (by norm_num : ((1 : ℝ) / 9) ≠ 0),
      mul_zero, neg_zero, Real.rpow_zero, mul_one, mul_one]
    exact_mod_cast hcard_le.trans (by omega : 1 ≤ 2)
  · push Not at hdeg
    have hn : 1 ≤ n := by omega
    have hM : 3 ≤ M := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [card_empty, Nat.cast_zero]
      positivity
    have hM_pos : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hthresh := logb_card_lt_kelleyMeka_of_threeAPFree hodd hA hfree
    set G : ℝ := (M : ℝ) ^ n
    set L : ℝ := Real.logb 2 (2 * G / (A.card : ℝ))
    have hA_le_G : (A.card : ℝ) ≤ (M : ℝ) ^ n := by
      exact_mod_cast (card_le_univ A).trans_eq (TorusBohr.card_vec n M)
    have hL_pos : 0 < L := by
      dsimp only [L]
      have hge2 : (2 : ℝ) ≤ 2 * G / (A.card : ℝ) :=
        (le_div_iff₀ hA_pos).mpr (by linarith only [hA_le_G])
      exact lt_of_lt_of_le zero_lt_one (by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2)
    have hlogG_pos : 0 < Real.logb 2 G :=
      Real.logb_pos one_lt_two (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3)
        (show (3 : ℝ) ≤ (M : ℝ) ^ n by
          exact_mod_cast le_trans hM (Nat.le_self_pow (by omega) M)))
    -- Invert `log₂ G < 2 ^ 117 * L ^ 9` into the explicit cardinality bound.
    have hL_gt : (2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9) < L := by
      refine lt_of_pow_lt_pow_left₀ 9 hL_pos.le ?_
      rw [mul_pow, ← Real.rpow_natCast ((Real.logb 2 G) ^ ((1 : ℝ) / 9)),
        ← Real.rpow_mul hlogG_pos.le, show ((1 : ℝ) / 9) * (9 : ℕ) = 1 by norm_num,
        Real.rpow_one]
      have h117 : ((2 : ℝ) ^ (-13 : ℤ)) ^ 9 * (2 : ℝ) ^ 117 = 1 := by norm_num
      have hmul :=
        mul_lt_mul_of_pos_left hthresh (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (-13 : ℤ)) ^ 9)
      rwa [← mul_assoc, h117, one_mul] at hmul
    have h2L : (2 : ℝ) ^ (-L) ≤
        (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 G) ^ ((1 : ℝ) / 9))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hL_gt.le)
    have h2negL : (2 : ℝ) ^ (-L) = (A.card : ℝ) / (2 * G) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        inv_div]
    rw [h2negL] at h2L
    calc
      (A.card : ℝ) = 2 * G * ((A.card : ℝ) / (2 * G)) := by field_simp [hM_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h2L (by positivity)

/-- **3. Explicit quasipolynomial 3-AP upper bound on cyclic groups `ZMod M`** (`∀ odd M : ℕ`). -/
theorem card_le_kelleyMeka_of_threeAPFree_zmod {M : ℕ} (hodd : Odd M)
    {A : Finset (ZMod M)} (hfree : ThreeAPFree (A : Set (ZMod M))) :
    (A.card : ℝ) ≤ 2 * (M : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 M) ^ ((1 : ℝ) / 9))) := by
  let lift : ZMod M → (Fin 1 → ZMod M) := fun a _ => a
  have hlift_inj : Function.Injective lift := fun a b h => congrFun h 0
  let A' : Finset (Fin 1 → ZMod M) := A.image lift
  have hcard : A'.card = A.card := card_image_of_injective A hlift_inj
  have hfree' : ThreeAPFree (A' : Set (Fin 1 → ZMod M)) := by
    intro x hx y hy z hz hap
    rcases mem_image.mp (mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases mem_image.mp (mem_coe.mp hy) with ⟨b, hb, rfl⟩
    rcases mem_image.mp (mem_coe.mp hz) with ⟨c, hc, rfl⟩
    have hap0 : a + c = b + b := congrFun hap 0
    rw [hfree (mem_coe.mpr ha) (mem_coe.mpr hb) (mem_coe.mpr hc) hap0]
  have hpi := card_le_kelleyMeka_of_threeAPFree_pi (n := 1) hodd hfree'
  simpa only [hcard, pow_one] using hpi

/-- **4. Explicit Kelley–Meka / Bloom–Sisask exponent-`1/9` quasipolynomial Roth theorem on `ℕ`**
(valid for every `N : ℕ` with zero side conditions, using Mathlib's canonical `ThreeAPFree` and
`rothNumberNat`; strictly `< N` for all `N` with `log₂ N ≥ 2 ^ 135`). -/
theorem card_le_kelleyMeka_of_threeAPFree {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.range N) (hfree : ThreeAPFree (A : Set ℕ)) :
    (A.card : ℝ) ≤ 4 * (N : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 N) ^ ((1 : ℝ) / 9))) := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · match N, hN2 with
    | 0, _ =>
      have hA0 : A = ∅ := subset_empty.mp (by simpa using hsub)
      simp only [hA0, card_empty, Nat.cast_zero, mul_zero, zero_mul, le_rfl]
    | 1, _ =>
      have hA1 : A.card ≤ 1 := (card_le_card hsub).trans (by simp)
      simp only [Nat.cast_one, Real.logb_one, Real.zero_rpow (by norm_num : ((1 : ℝ) / 9) ≠ 0),
        mul_zero, neg_zero, Real.rpow_zero, mul_one]
      cast_linarith [hA1]
  · set M : ℕ := 2 * N - 1
    have hodd : Odd M := ⟨N - 1, by dsimp only [M]; omega⟩
    have : NeZero M := ⟨by dsimp only [M]; omega⟩
    let castZ : ℕ → ZMod M := fun a => (a : ZMod M)
    have hinj : Set.InjOn castZ (A : Set ℕ) := by
      intro a ha b hb hab
      have haM : a < M :=
        lt_of_lt_of_le (mem_range.mp (hsub (mem_coe.mp ha))) (by dsimp only [M]; omega)
      have hbM : b < M :=
        lt_of_lt_of_le (mem_range.mp (hsub (mem_coe.mp hb))) (by dsimp only [M]; omega)
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt haM, ZMod.val_natCast_of_lt hbM] at hval
    let Az : Finset (ZMod M) := A.image castZ
    have hcard : Az.card = A.card := card_image_of_injOn hinj
    have hfree_z : ThreeAPFree (Az : Set (ZMod M)) := by
      intro x hx y hy z hz hap
      rcases mem_image.mp (mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases mem_image.mp (mem_coe.mp hy) with ⟨b, hb, rfl⟩
      rcases mem_image.mp (mem_coe.mp hz) with ⟨c, hc, rfl⟩
      have haN : a < N := mem_range.mp (hsub ha)
      have hbN : b < N := mem_range.mp (hsub hb)
      have hcN : c < N := mem_range.mp (hsub hc)
      have hacM : a + c < M := by dsimp only [M]; omega
      have hbbM : b + b < M := by dsimp only [M]; omega
      have hap' : ((a + c : ℕ) : ZMod M) = ((b + b : ℕ) : ZMod M) := by
        simpa only [castZ, Nat.cast_add] using hap
      have hval := congrArg ZMod.val hap'
      rw [ZMod.val_natCast_of_lt hacM, ZMod.val_natCast_of_lt hbbM] at hval
      rw [hfree (mem_coe.mpr ha) (mem_coe.mpr hb) (mem_coe.mpr hc) hval]
    have hzm := card_le_kelleyMeka_of_threeAPFree_zmod hodd hfree_z
    rw [hcard] at hzm
    have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by dsimp only [M]; omega : N ≤ M)
    have hM2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by dsimp only [M]; omega : M ≤ 2 * N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_nn : 0 ≤ Real.logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
    have hlog_le : Real.logb 2 (N : ℝ) ≤ Real.logb 2 (M : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hN_pos hNM
    calc
      (A.card : ℝ)
        ≤ 2 * (M : ℝ) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (M : ℝ)) ^ ((1 : ℝ) / 9))) := hzm
      _ ≤ 2 * (2 * (N : ℝ)) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) := by
          gcongr; norm_num
      _ = 4 * (N : ℝ) *
            (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) := by ring

/-- **5. Explicit quasipolynomial Roth bound on Mathlib's `rothNumberNat N`** (`∀ N : ℕ`, zero
side conditions). -/
theorem rothNumberNat_le_kelleyMeka (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 4 * (N : ℝ) *
      (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 N) ^ ((1 : ℝ) / 9))) := by
  obtain ⟨A, hsub, hcard, hfree⟩ := rothNumberNat_spec N
  rw [← hcard]
  exact card_le_kelleyMeka_of_threeAPFree hsub hfree

-- Concrete non-triviality regime check: at `N = 2 ^ (2 ^ 135)`, `rothNumberNat_le_kelleyMeka`
-- strictly beats the trivial bound `rothNumberNat N ≤ N` by a factor of `4`.
private example :
    let N : ℕ := 2 ^ (2 ^ 135)
    (rothNumberNat N : ℝ) ≤ (N : ℝ) / 4 := by
  intro N
  have hbound := rothNumberNat_le_kelleyMeka N
  have hlog : Real.logb 2 (N : ℝ) = (2 : ℝ) ^ (135 : ℕ) := by
    dsimp only [N]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have hrpow : (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9) = (2 : ℝ) ^ (15 : ℕ) := by
    rw [hlog, ← Real.rpow_natCast (2 : ℝ) 135, ← Real.rpow_mul (by norm_num),
      show ((135 : ℕ) : ℝ) * ((1 : ℝ) / 9) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hexp : (2 : ℝ) ^ (-((2 : ℝ) ^ (-13 : ℤ) * (Real.logb 2 (N : ℝ)) ^ ((1 : ℝ) / 9))) =
      (1 / 16 : ℝ) := by
    rw [hrpow, show -((2 : ℝ) ^ (-13 : ℤ) * (2 : ℝ) ^ (15 : ℕ)) = ((-4 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast]
    norm_num
  rw [hexp] at hbound
  linarith

end Cslib.Combinatorics.Additive

end
