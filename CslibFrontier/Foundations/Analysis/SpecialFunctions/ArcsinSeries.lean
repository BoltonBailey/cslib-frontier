/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.BinomialSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FunProp

/-!
# The Maclaurin series of `arcsin` and central-binomial coefficient estimates

For `|z| < 1`, `(1 - z²)^(-1/2) = ∑_n C(2n, n) / 4ⁿ · z^(2n)`
(`Real.hasSum_centralBinom_div_four_pow_mul_pow_two_mul`), by the binomial series
`Real.hasSum_choose_mul_pow` with exponent `-1/2`, whose coefficients are
`C(-1/2, n) = (-1)ⁿ C(2n, n) / 4ⁿ`, derived via the successor recurrence
`Real.centralBinom_div_four_pow_succ`. Integrating termwise,
`arcsin z = ∑_n C(2n, n) / (4ⁿ (2n + 1)) · z^(2n + 1)` (`Real.hasSum_arcsin`)
[O'Donnell, equation (5.9) and Exercise 5.18][ODonnell2014]. The series of `arcsin` is
differentiated termwise on `(-r, r)` for `|z| < r < 1` and compared with `arcsin`, which has the
same derivative and value `0` at `0`.

At `z = ±1` (Exercise 5.18(c)) the terms are nonnegative up to sign: each partial sum at `1` is a
limit of partial sums at `x < 1`, which are at most `arcsin x`, and the full sum dominates
`arcsin x` for every `x < 1`, so it is `π/2 = arcsin 1`.

From the identity `(Real.Wallis.W a)⁻¹ = (2a + 1) (C(2a, a) / 4^a)²` (`Real.Wallis.inv_W_eq`) and
Mathlib's Wallis product inequalities, this module also establishes the two-sided estimates
`2 / (π (2a + 1)) ≤ (C(2a, a) / 4^a)² ≤ 1 / (π a)` (`Real.two_div_le_sq_centralBinom_div_four_pow`,
`Real.sq_centralBinom_div_four_pow_le`), the size of the coefficients `[x^(2j+1)] (2/π) arcsin x`
(`Real.two_div_pi_mul_centralBinom_div_mem_Icc`, Exercise 5.27(a)), the partial-sum bound
`Real.sum_centralBinom_div_four_pow_le`, and the telescoping tail bounds for
`1 - ∑_{j ≤ J} [x^(2j+1)] (2/π) arcsin x`
(`Real.one_sub_sum_two_div_pi_mul_centralBinom_div_mem_Icc`).

## Main results

* `Real.centralBinom_div_four_pow_succ`: the successor recurrence for `C(2n, n) / 4ⁿ`.
* `Real.hasSum_centralBinom_div_four_pow_mul_pow_two_mul`: the series of `(1 - z²)^(-1/2)`.
* `Real.hasSum_arcsin`: the Maclaurin series of `arcsin` on `[-1, 1]`.
* `Real.Wallis.inv_W_eq`: `(Real.Wallis.W a)⁻¹ = (2a + 1) (C(2a, a) / 4^a)²`.
* `Real.sq_centralBinom_div_four_pow_le`, `Real.two_div_le_sq_centralBinom_div_four_pow`:
  Wallis product bounds on `(C(2a, a) / 4^a)²`.
* `Real.two_div_pi_mul_centralBinom_div_mem_Icc`: `[x^k] (2/π) arcsin x` lies between
  `(2/π)^(3/2) k^(-3/2)` and `(1 + 1/k)` times it (Exercise 5.27(a)).
* `Real.one_sub_sum_two_div_pi_mul_centralBinom_div_mem_Icc`: tail bounds for the coefficients of
  `(2/π) arcsin`.
* `Real.sum_centralBinom_div_four_pow_le`: `∑_{j ≤ J} C(2j, j) / 4^j ≤ 2 √(2/π) √(2J + 1)`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 5.3 and Exercises 5.18,
  5.27(a).
-/

public section

namespace Real

open Finset Filter Topology

/-- Successor recurrence for the normalized central binomial coefficients:
`C(2(n + 1), n + 1) / 4^(n + 1) = (2n + 1) / (2n + 2) · C(2n, n) / 4^n`. -/
theorem centralBinom_div_four_pow_succ (n : ℕ) :
    (Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1) =
      (2 * (n : ℝ) + 1) / (2 * n + 2) * ((Nat.centralBinom n : ℝ) / 4 ^ n) := by
  have h : ((n : ℝ) + 1) * Nat.centralBinom (n + 1) =
      2 * (2 * n + 1) * Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hc : (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * n + 1) * Nat.centralBinom n / (n + 1) := by
    rw [← h]; field_simp
  rw [hc, pow_succ]
  field_simp
  ring

/-- `∏_{i < n} (i + 1/2) / n! = C(2n, n) / 4ⁿ`. -/
private theorem prod_add_half_div_factorial (n : ℕ) :
    (∏ i ∈ range n, ((i : ℝ) + 1 / 2)) / n.factorial = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have ih' : (∏ i ∈ range n, ((i : ℝ) + 1 / 2)) =
        n.factorial * (Nat.centralBinom n / 4 ^ n) := by
      rw [← ih, mul_div_cancel₀ _ hf]
    rw [prod_range_succ, Nat.factorial_succ, ih', centralBinom_div_four_pow_succ]
    push_cast
    field_simp

/-- The binomial coefficients of the exponent `-1/2` are `C(-1/2, n) = (-1)ⁿ C(2n, n) / 4ⁿ`. -/
private theorem choose_neg_half_mul_neg_one_pow (n : ℕ) :
    Ring.choose (-1 / 2 : ℝ) n * (-1) ^ n = (Nat.centralBinom n : ℝ) / 4 ^ n := by
  rw [Ring.choose_eq_smul, smul_eq_mul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map, descPochhammer_eval_eq_prod_range,
    ← prod_add_half_div_factorial, inv_mul_eq_div, div_mul_eq_mul_div,
    show ((-1 : ℝ)) ^ n = ∏ _j ∈ range n, (-1 : ℝ) by simp, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by ring

/-- **The series of `(1 - z²)^(-1/2)`** [O'Donnell, Exercise 5.18(a)][ODonnell2014]: for
`|z| < 1`, `1 / √(1 - z²) = ∑_n C(2n, n) / 4ⁿ · z^(2n)`. -/
theorem hasSum_centralBinom_div_four_pow_mul_pow_two_mul {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => (Nat.centralBinom n : ℝ) / 4 ^ n * z ^ (2 * n)) (1 / √(1 - z ^ 2)) := by
  have hz2 : |-z ^ 2| < 1 := by
    rw [abs_neg, abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz two_ne_zero
  have h := hasSum_choose_mul_pow (a := -1 / 2) hz2
  have hpos : 0 < 1 - z ^ 2 := by nlinarith [abs_nonneg z, sq_abs z]
  convert h using 1
  · funext n
    rw [← choose_neg_half_mul_neg_one_pow, pow_mul, neg_pow]
    ring
  · rw [← sub_eq_add_neg, sqrt_eq_rpow, one_div, ← rpow_neg hpos.le]
    norm_num

/-- The Maclaurin series of `arcsin` on the open interval `(-1, 1)`. -/
private theorem hasSum_arcsin_of_abs_lt {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => (Nat.centralBinom n : ℝ) / 4 ^ n / (2 * n + 1) * x ^ (2 * n + 1))
      (arcsin x) := by
  set a : ℕ → ℝ := fun n => (Nat.centralBinom n : ℝ) / 4 ^ n with ha
  have ha0 (n : ℕ) : 0 ≤ a n := by positivity
  have ha1 (n : ℕ) : a n ≤ 1 :=
    (div_le_one (by positivity)).2 (by exact_mod_cast Nat.centralBinom_le_four_pow n)
  set r : ℝ := (|x| + 1) / 2 with hr
  have hxr : |x| < r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hxr.le
  set g : ℕ → ℝ → ℝ := fun n z => a n / (2 * n + 1) * z ^ (2 * n + 1) with hg
  set u : ℕ → ℝ := fun n => a n * r ^ (2 * n) with hu
  have hu_sum : Summable u := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith))
    rw [hu, ← pow_mul]
    exact mul_le_of_le_one_left (by positivity) (ha1 n)
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩
  have habs {y : ℝ} (hy : y ∈ Set.Ioo (-r) r) : |y| ≤ r := abs_le.2 ⟨hy.1.le, hy.2.le⟩
  have hderiv (n : ℕ) (y : ℝ) : HasDerivAt (g n) (a n * y ^ (2 * n)) y := by
    have h := (hasDerivAt_pow (2 * n + 1) y).const_mul (a n / (2 * n + 1))
    convert h using 1
    push_cast
    field_simp
  have hbound (n : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) : ‖a n * y ^ (2 * n)‖ ≤ u n := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 n), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (habs hy) _) (ha0 n)
  -- the series has derivative `1 / √(1 - y²)` on `(-r, r)`
  have hS (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) :
      HasDerivAt (fun z => ∑' n, g n z) (1 / √(1 - y ^ 2)) y := by
    have h := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => hderiv n y) (fun n y hy => hbound n y hy) h0mem (by simp [hg]) hy
    convert h using 1
    exact (hasSum_centralBinom_div_four_pow_mul_pow_two_mul
      (by linarith [habs hy] : |y| < 1)).tsum_eq.symm
  -- so it agrees with `arcsin` there
  have harcsin (y : ℝ) (hy : y ∈ Set.Ioo (-r) r) : HasDerivAt arcsin (1 / √(1 - y ^ 2)) y :=
    hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])
  have heq : Set.EqOn (fun z => ∑' n, g n z) arcsin (Set.Ioo (-r) r) :=
    isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun y hy => (hS y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (harcsin y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hS y hy).deriv, (harcsin y hy).deriv]) h0mem (by simp [hg])
  have hxmem : x ∈ Set.Ioo (-r) r := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hsum : Summable fun n => g n x := by
    refine Summable.of_norm_bounded hu_sum fun n => ?_
    rw [hg, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ a n / (2 * n + 1))]
    have h1 : a n / (2 * n + 1) ≤ a n :=
      div_le_self (ha0 n) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have h2 : |x| ^ (2 * n + 1) ≤ |x| ^ (2 * n) :=
      pow_le_pow_of_le_one (abs_nonneg x) (by linarith) (by omega)
    have h3 : |x| ^ (2 * n) ≤ r ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg x) hxr.le _
    exact mul_le_mul h1 (h2.trans h3) (by positivity) (ha0 n)
  exact heq hxmem ▸ hsum.hasSum

/-- At `z = 1` the series of `arcsin` sums to `π/2`. Its terms are nonnegative, so each partial sum
is a limit of partial sums at `x < 1`, which are at most `arcsin x ≤ π/2`, and the sum dominates
every `arcsin x` with `x < 1`, which tends to `π/2`. -/
private theorem hasSum_arcsin_one :
    HasSum (fun n => (Nat.centralBinom n : ℝ) / 4 ^ n / (2 * n + 1)) (π / 2) := by
  set b : ℕ → ℝ := fun n => (Nat.centralBinom n : ℝ) / 4 ^ n / (2 * n + 1) with hb
  have hb0 (n : ℕ) : 0 ≤ b n := by positivity
  have hpos : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 :=
    Filter.Eventually.and (nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one) :
      ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x) self_mem_nhdsWithin
  have hint {x : ℝ} (hx : 0 < x ∧ x < 1) : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  -- the partial sums are at most `π/2`
  have hpartial (N : ℕ) : ∑ n ∈ range N, b n ≤ π / 2 := by
    have hcont : Tendsto (fun x : ℝ => ∑ n ∈ range N, b n * x ^ (2 * n + 1)) (𝓝[<] 1)
        (𝓝 (∑ n ∈ range N, b n)) := by
      have hc : Continuous fun x : ℝ => ∑ n ∈ range N, b n * x ^ (2 * n + 1) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hcont (hpos.mono fun x hx => ?_)
    exact (sum_le_hasSum _ (fun n _ => mul_nonneg (hb0 n) (pow_nonneg hx.1.le _))
      (hasSum_arcsin_of_abs_lt (hint hx))).trans (arcsin_le_pi_div_two x)
  have hsum : Summable b := summable_of_sum_range_le hb0 hpartial
  refine (hsum.hasSum_iff).2 (le_antisymm ?_ ?_)
  · exact hsum.tsum_le_of_sum_range_le hpartial
  · -- `arcsin x ≤ ∑ b` for `x < 1`, and `arcsin x → π/2`
    have harc : Tendsto arcsin (𝓝[<] 1) (𝓝 (π / 2)) := by
      rw [← arcsin_one]; exact continuous_arcsin.continuousWithinAt.tendsto
    refine le_of_tendsto harc (hpos.mono fun x hx => ?_)
    rw [← (hasSum_arcsin_of_abs_lt (hint hx)).tsum_eq]
    refine (hasSum_arcsin_of_abs_lt (hint hx)).summable.tsum_le_tsum (fun n => ?_) hsum
    exact mul_le_of_le_one_right (hb0 n) (pow_le_one₀ hx.1.le hx.2.le)

/-- **The Maclaurin series of `arcsin`** [O'Donnell, equation (5.9) and Exercise 5.18(b), (c)]
[ODonnell2014]: for `|x| ≤ 1`, `arcsin x = ∑_n C(2n, n) / (4ⁿ (2n + 1)) · x^(2n + 1)`. -/
theorem hasSum_arcsin {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n => (Nat.centralBinom n : ℝ) / 4 ^ n / (2 * n + 1) * x ^ (2 * n + 1))
      (arcsin x) := by
  rcases hx.lt_or_eq with hx | hx
  · exact hasSum_arcsin_of_abs_lt hx
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with rfl | rfl
  · simpa [arcsin_one] using hasSum_arcsin_one
  · simpa [arcsin_neg_one, pow_succ, pow_mul, neg_div] using hasSum_arcsin_one.neg

/-! ### Wallis product identity and central-binomial bounds -/

/-- The reciprocal of the `a`-th Wallis product is `(2a + 1) (C(2a, a) / 4^a)²`. -/
theorem Wallis.inv_W_eq (a : ℕ) :
    (Wallis.W a)⁻¹ = (2 * (a : ℝ) + 1) * ((Nat.centralBinom a : ℝ) / 4 ^ a) ^ 2 := by
  rw [Wallis.W_eq_factorial_ratio, Nat.centralBinom_eq_two_mul_choose,
    Nat.cast_choose ℝ (by omega : a ≤ 2 * a), show 2 * a - a = a by omega]
  have h4 : (4 : ℝ) ^ a = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
  have h44 : (2 : ℝ) ^ (4 * a) = (2 ^ (2 * a)) ^ 2 := by rw [← pow_mul]; ring_nf
  have hf : (a.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((2 * a).factorial : ℝ) ≠ 0 := by positivity
  rw [h4, h44]
  field_simp

/-- By Wallis's product, `(C(2a, a) / 4^a)² ≤ 1 / (π a)` for `a ≥ 1`. -/
theorem sq_centralBinom_div_four_pow_le {a : ℕ} (ha : 1 ≤ a) :
    ((Nat.centralBinom a : ℝ) / 4 ^ a) ^ 2 ≤ 1 / (π * a) := by
  have hpi := pi_pos
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hinv : (Wallis.W a)⁻¹ ≤ (((2 : ℝ) * a + 1) / (2 * a + 2) * (π / 2))⁻¹ :=
    inv_anti₀ (by positivity) (Wallis.le_W a)
  rw [Wallis.inv_W_eq] at hinv
  have hden : (0 : ℝ) < 2 * a + 1 := by positivity
  have h1 : ((Nat.centralBinom a : ℝ) / 4 ^ a) ^ 2 ≤
      (4 * (a : ℝ) + 4) / (π * (2 * a + 1) ^ 2) := by
    refine le_of_mul_le_mul_left (hinv.trans_eq ?_) hden
    field_simp
    ring
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- By Wallis's product, `(C(2a, a) / 4^a)² ≥ 2 / (π (2a + 1))`. -/
theorem two_div_le_sq_centralBinom_div_four_pow (a : ℕ) :
    2 / (π * (2 * a + 1)) ≤ ((Nat.centralBinom a : ℝ) / 4 ^ a) ^ 2 := by
  have hpi := pi_pos
  have hinv : (π / 2)⁻¹ ≤ (Wallis.W a)⁻¹ := inv_anti₀ (Wallis.W_pos a) (Wallis.W_le a)
  rw [Wallis.inv_W_eq] at hinv
  have hden : (0 : ℝ) < 2 * (a : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left ((?_ : _ = (π / 2)⁻¹).trans_le hinv) hden
  field_simp

/-! ### Asymptotics and tail bounds for the coefficients of `(2/π) arcsin` -/

/-- The `j`-th coefficient `(2/π) C(2j, j) / (4^j (2j + 1))` of `(2/π) arcsin`. -/
private noncomputable def arcsinNormCoeff (j : ℕ) : ℝ :=
  2 / π * ((Nat.centralBinom j : ℝ) / 4 ^ j / (2 * j + 1))

/-- **The size of the coefficients of `(2/π) arcsin`** [O'Donnell, Exercise 5.27(a)]
[ODonnell2014]: for odd `k = 2j + 1`,
`(2/π)^(3/2) k^(-3/2) ≤ [ρ^k] (2/π) arcsin ρ ≤ (2/π)^(3/2) k^(-3/2) (1 + 1/k)`, written with
`(2/π)^(3/2) k^(-3/2) = (2/π) √(2/π) / (k √k)`. The book's upper factor is `1 + O(1/k)`. -/
theorem two_div_pi_mul_centralBinom_div_mem_Icc (j : ℕ) :
    2 / π * √(2 / π) / ((2 * j + 1) * √(2 * j + 1)) ≤
        2 / π * ((Nat.centralBinom j : ℝ) / 4 ^ j / (2 * j + 1)) ∧
      2 / π * ((Nat.centralBinom j : ℝ) / 4 ^ j / (2 * j + 1)) ≤
        2 / π * √(2 / π) / ((2 * j + 1) * √(2 * j + 1)) * (1 + 1 / (2 * j + 1)) := by
  set c : ℝ := (Nat.centralBinom j : ℝ) / 4 ^ j with hc
  set k : ℝ := 2 * j + 1 with hk
  have hpi := pi_pos
  have hk1 : 1 ≤ k := by rw [hk]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hc0 : 0 ≤ c := by positivity
  have hsk : 0 < √k := Real.sqrt_pos.2 (by linarith)
  have hs2 : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  -- `√(2/π) / √k ≤ c`
  have hlow : √(2 / π) / √k ≤ c := by
    rw [← Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ k), div_div]
    exact Real.sqrt_le_iff.2
      ⟨hc0, (two_div_le_sq_centralBinom_div_four_pow j).trans_eq (by rw [hc])⟩
  constructor
  · calc 2 / π * √(2 / π) / (k * √k) = 2 / π * ((√(2 / π) / √k) / k) := by
          field_simp
      _ ≤ 2 / π * (c / k) := by gcongr
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- `k = 1`: `c = 1` and `1 ≤ 2 √(2/π)` since `π ≤ 8`
      simp only [Nat.centralBinom_zero, Nat.cast_one, pow_zero, CharP.cast_eq_zero, mul_zero,
        zero_add, div_self one_ne_zero] at hc hk
      rw [hc, hk]
      have h8 : 1 / 2 ≤ √(2 / π) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hpi]
        nlinarith [pi_lt_four]
      have h2 : 2 / π * 1 ≤ 2 / π * (√(2 / π) * 2) := by gcongr; linarith
      have e1 : 2 / π * √(2 / π) / (1 * √1) * (1 + 1 / 1) = 2 / π * (√(2 / π) * 2) := by
        rw [Real.sqrt_one]; ring
      have e2 : 2 / π * ((1 : ℝ) / 1) = 2 / π * 1 := by ring
      rw [e1, e2]
      exact h2
    · -- `c ≤ 1/√(π j) = √(2/π) / √(k - 1)`, and `√k ≤ (1 + 1/k) √(k - 1)`
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
      have hup : c ^ 2 ≤ 1 / (π * j) := sq_centralBinom_div_four_pow_le hj
      have hkm : 0 < k - 1 := by rw [hk]; linarith
      have hc' : c ≤ √(2 / π) / √(k - 1) := by
        rw [← Real.sqrt_div' _ hkm.le]
        refine Real.le_sqrt_of_sq_le (hup.trans_eq ?_)
        rw [hk]; field_simp; ring
      have hroot : √k ≤ (1 + 1 / k) * √(k - 1) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + 1 / k), ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hk3 : 3 ≤ k := by rw [hk]; linarith
        have he : (1 + 1 / k) ^ 2 * (k - 1) - k = (k ^ 2 - k - 1) / k ^ 2 := by
          field_simp; ring
        have : 0 ≤ (k ^ 2 - k - 1) / k ^ 2 := div_nonneg (by nlinarith) (by positivity)
        linarith
      have hsk1 : 0 < √(k - 1) := Real.sqrt_pos.2 hkm
      calc 2 / π * (c / k) ≤ 2 / π * ((√(2 / π) / √(k - 1)) / k) := by gcongr
        _ = 2 / π * √(2 / π) / (k * √k) * (√k / √(k - 1)) := by field_simp
        _ ≤ 2 / π * √(2 / π) / (k * √k) * (1 + 1 / k) := by
          gcongr
          rw [div_le_iff₀ hsk1]; exact hroot

/-- `1/(x √x) ≤ 1/√(x - 2) - 1/√x` for `x ≥ 3`. -/
private theorem inv_mul_sqrt_le_sub {x : ℝ} (hx : 3 ≤ x) :
    1 / (x * √x) ≤ 1 / √(x - 2) - 1 / √x := by
  have ha : 0 < √(x - 2) := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have ha2 : √(x - 2) ^ 2 = x - 2 := Real.sq_sqrt (by linarith)
  have hb2 : √x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hab : √(x - 2) ≤ √x := Real.sqrt_le_sqrt (by linarith)
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  -- `a b ≤ x √x (√x - a)` where `√x - a = 2/(√x + a)`
  have key : √(x - 2) * √x * (√x + √(x - 2)) ≤ 2 * (x * √x) := by nlinarith
  have hdiff : (√x - √(x - 2)) * (√x + √(x - 2)) = 2 := by nlinarith
  nlinarith [mul_pos ha hb]

/-- `1/√x - 1/√(x + 2) ≤ 1/(x √x)` for `x > 0`. -/
private theorem sub_le_inv_mul_sqrt {x : ℝ} (hx : 0 < x) :
    1 / √x - 1 / √(x + 2) ≤ 1 / (x * √x) := by
  have ha : 0 < √x := Real.sqrt_pos.2 hx
  have hb : 0 < √(x + 2) := Real.sqrt_pos.2 (by linarith)
  have ha2 : √x ^ 2 = x := Real.sq_sqrt hx.le
  have hb2 : √(x + 2) ^ 2 = x + 2 := Real.sq_sqrt (by linarith)
  have hab : √x ≤ √(x + 2) := Real.sqrt_le_sqrt (by linarith)
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (√(x + 2) - √x) * (√(x + 2) + √x) = 2 := by nlinarith
  have h1 : 2 * √x ^ 3 ≤ √x * √(x + 2) * (√(x + 2) + √x) := by nlinarith
  have h2 : (√(x + 2) - √x) * √x ^ 3 * (√(x + 2) + √x) ≤
      √x * √(x + 2) * (√(x + 2) + √x) := by
    calc (√(x + 2) - √x) * √x ^ 3 * (√(x + 2) + √x)
        = (√(x + 2) - √x) * (√(x + 2) + √x) * √x ^ 3 := by ring
      _ = 2 * √x ^ 3 := by rw [hdiff]
      _ ≤ _ := h1
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  rw [show x * √x = √x ^ 3 by rw [show √x ^ 3 = √x ^ 2 * √x by ring, ha2]]
  nlinarith [h3]

/-- `∑_{j ≤ J} 1/√(2j + 1) ≤ √(2J + 1)`. -/
private theorem sum_one_div_sqrt_le (J : ℕ) :
    ∑ j ∈ range (J + 1), 1 / √(2 * (j : ℝ) + 1) ≤ √(2 * J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have hx : (0 : ℝ) < 2 * J + 1 := by positivity
    have ha : 0 < √(2 * (J : ℝ) + 1) := Real.sqrt_pos.2 hx
    have hb : 0 < √(2 * ((J + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have ha2 : √(2 * (J : ℝ) + 1) ^ 2 = 2 * J + 1 := Real.sq_sqrt hx.le
    have hb2 : √(2 * ((J + 1 : ℕ) : ℝ) + 1) ^ 2 = 2 * ((J + 1 : ℕ) : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    push_cast at hb hb2 ⊢
    have hab : √(2 * (J : ℝ) + 1) ≤ √(2 * ((J : ℝ) + 1) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hstep : 1 / √(2 * ((J : ℝ) + 1) + 1) ≤ √(2 * ((J : ℝ) + 1) + 1) - √(2 * J + 1) := by
      rw [div_le_iff₀ hb]; nlinarith
    linarith

/-- The coefficients `[ρ^(2j+1)] (2/π) arcsin ρ` sum to `1`. -/
private theorem hasSum_arcsinNormCoeff : HasSum arcsinNormCoeff 1 := by
  have h := (hasSum_arcsin (x := 1) (by norm_num)).mul_left (2 / π)
  simp only [one_pow, mul_one, arcsin_one] at h
  unfold arcsinNormCoeff
  convert h using 1
  field_simp

/-- The tail of `arcsinNormCoeff` after index `J` is `1` minus its first `J + 1` terms. -/
private theorem tsum_arcsinNormCoeff_add_eq (J : ℕ) :
    ∑' t : ℕ, arcsinNormCoeff (t + (J + 1)) = 1 - ∑ j ∈ range (J + 1), arcsinNormCoeff j := by
  have h := hasSum_arcsinNormCoeff.summable.sum_add_tsum_nat_add (J + 1)
  rw [hasSum_arcsinNormCoeff.tsum_eq] at h
  linarith

/-- The tail of `arcsinNormCoeff` after index `J` lies between `A / √(2J + 3)` and
`A (1 + 1/(2J + 1)) / √(2J + 1)`, for `A = (2/π)^(3/2)`. -/
private theorem tsum_arcsinNormCoeff_add_mem_Icc (J : ℕ) :
    2 / π * √(2 / π) / √(2 * J + 3) ≤ ∑' t : ℕ, arcsinNormCoeff (t + (J + 1)) ∧
      ∑' t : ℕ, arcsinNormCoeff (t + (J + 1)) ≤
        2 / π * √(2 / π) * (1 + 1 / (2 * J + 1)) / √(2 * J + 1) := by
  set A : ℝ := 2 / π * √(2 / π) with hA
  have hpi := pi_pos
  have hA0 : 0 ≤ A := by positivity
  have hsum : Summable fun t : ℕ => arcsinNormCoeff (t + (J + 1)) :=
    (summable_nat_add_iff (J + 1)).2 hasSum_arcsinNormCoeff.summable
  have hL0 (j : ℕ) : 0 ≤ arcsinNormCoeff j := by unfold arcsinNormCoeff; positivity
  -- telescoping terms `g t = 1 / √(2J + 1 + 2t)`
  set g : ℕ → ℝ := fun t => 1 / √(2 * J + 1 + 2 * t) with hg
  have hk : (1 : ℝ) ≤ 2 * J + 1 := by linarith [(J.cast_nonneg : (0 : ℝ) ≤ J)]
  have hterm_up (t : ℕ) :
      arcsinNormCoeff (t + (J + 1)) ≤ A * (1 + 1 / (2 * J + 1)) * (g t - g (t + 1)) := by
    obtain ⟨-, hup⟩ := two_div_pi_mul_centralBinom_div_mem_Icc (t + (J + 1))
    set x : ℝ := 2 * ((t + (J + 1) : ℕ) : ℝ) + 1 with hx
    have hx3 : 3 ≤ x := by rw [hx]; push_cast; linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
    have htel := inv_mul_sqrt_le_sub hx3
    have hgx : g t - g (t + 1) = 1 / √(x - 2) - 1 / √x := by
      rw [hg, hx]; push_cast; ring_nf
    have hfac : 1 + 1 / x ≤ 1 + 1 / (2 * J + 1) := by
      gcongr; rw [hx]; push_cast; linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]
    calc arcsinNormCoeff (t + (J + 1)) ≤ A / (x * √x) * (1 + 1 / x) := hup
      _ = A * (1 + 1 / x) * (1 / (x * √x)) := by ring
      _ ≤ A * (1 + 1 / (2 * J + 1)) * (1 / √(x - 2) - 1 / √x) := by gcongr
      _ = _ := by rw [hgx]
  have hterm_low (t : ℕ) : A * (g (t + 1) - g (t + 2)) ≤ arcsinNormCoeff (t + (J + 1)) := by
    obtain ⟨hlow, -⟩ := two_div_pi_mul_centralBinom_div_mem_Icc (t + (J + 1))
    set x : ℝ := 2 * ((t + (J + 1) : ℕ) : ℝ) + 1 with hx
    have hx0 : 0 < x := by positivity
    have htel := sub_le_inv_mul_sqrt hx0
    have hgx : g (t + 1) - g (t + 2) = 1 / √x - 1 / √(x + 2) := by
      rw [hg, hx]; push_cast; ring_nf
    calc A * (g (t + 1) - g (t + 2)) = A * (1 / √x - 1 / √(x + 2)) := by rw [hgx]
      _ ≤ A * (1 / (x * √x)) := by gcongr
      _ = A / (x * √x) := by ring
      _ ≤ _ := hlow
  have hg0 (t : ℕ) : 0 ≤ g t := by positivity
  constructor
  · -- lower bound: partial sums, then `N → ∞`
    have hpartial (N : ℕ) : A * (g 1 - g (N + 1)) ≤ ∑' t : ℕ, arcsinNormCoeff (t + (J + 1)) := by
      calc A * (g 1 - g (N + 1)) = ∑ t ∈ range N, A * (g (t + 1) - g (t + 1 + 1)) := by
            rw [← mul_sum, sum_range_sub' (fun t => g (t + 1))]
        _ ≤ ∑ t ∈ range N, arcsinNormCoeff (t + (J + 1)) := sum_le_sum fun t _ => hterm_low t
        _ ≤ _ := hsum.sum_le_tsum _ fun t _ => hL0 _
    have hlim : Tendsto (fun N : ℕ => A * (g 1 - g (N + 1))) atTop (𝓝 (A * (g 1 - 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
      have h1 : Tendsto (fun N : ℕ => (2 * J + 1 + 2 * ((N + 1 : ℕ) : ℝ))) atTop atTop := by
        refine tendsto_atTop_add_const_left _ _ ?_
        exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
          (zero_lt_two' ℝ)
      have h2 := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)
      simpa [hg, Function.comp_def] using h2
    have := le_of_tendsto' hlim hpartial
    calc A / √(2 * J + 3) = A * (g 1 - 0) := by
          rw [hg]; push_cast; ring_nf
      _ ≤ _ := this
  · -- upper bound
    refine tsum_le_of_sum_range_le (fun t => hL0 _) fun N => ?_
    calc ∑ t ∈ range N, arcsinNormCoeff (t + (J + 1))
        ≤ ∑ t ∈ range N, A * (1 + 1 / (2 * J + 1)) * (g t - g (t + 1)) :=
          sum_le_sum fun t _ => hterm_up t
      _ = A * (1 + 1 / (2 * J + 1)) * (g 0 - g N) := by rw [← mul_sum, sum_range_sub']
      _ ≤ A * (1 + 1 / (2 * J + 1)) * g 0 := by
          have := hg0 N; gcongr; linarith
      _ = _ := by rw [hg]; simp only [CharP.cast_eq_zero, mul_zero, add_zero]; ring

/-- The tail `1 - ∑_{j ≤ J} [ρ^(2j+1)] (2/π) arcsin ρ` lies between
`(2/π)^(3/2) / √(2J + 3)` and `(2/π)^(3/2) (1 + 1/(2J + 1)) / √(2J + 1)`. -/
theorem one_sub_sum_two_div_pi_mul_centralBinom_div_mem_Icc (J : ℕ) :
    2 / π * √(2 / π) / √(2 * J + 3) ≤
        1 - ∑ j ∈ range (J + 1), 2 / π * ((Nat.centralBinom j : ℝ) / 4 ^ j / (2 * j + 1)) ∧
      1 - ∑ j ∈ range (J + 1), 2 / π * ((Nat.centralBinom j : ℝ) / 4 ^ j / (2 * j + 1)) ≤
        2 / π * √(2 / π) * (1 + 1 / (2 * J + 1)) / √(2 * J + 1) := by
  have h := tsum_arcsinNormCoeff_add_mem_Icc J
  rw [tsum_arcsinNormCoeff_add_eq] at h
  exact h

/-- `∑_{j ≤ J} C(2j, j) / 4^j ≤ 2 √(2/π) √(2J + 1)`. -/
theorem sum_centralBinom_div_four_pow_le (J : ℕ) :
    ∑ j ∈ range (J + 1), (Nat.centralBinom j : ℝ) / 4 ^ j ≤
      2 * √(2 / π) * √(2 * J + 1) := by
  have hpi := pi_pos
  have hterm (j : ℕ) : (Nat.centralBinom j : ℝ) / 4 ^ j ≤ 2 * √(2 / π) / √(2 * (j : ℝ) + 1) := by
    have hup := (two_div_pi_mul_centralBinom_div_mem_Icc j).2
    have hk1 : (1 : ℝ) ≤ 2 * j + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have h2 : (1 : ℝ) + 1 / (2 * j + 1) ≤ 2 := by
      have : 1 / (2 * (j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
      linarith
    have hc : 2 / π / (2 * (j : ℝ) + 1) * ((Nat.centralBinom j : ℝ) / 4 ^ j) ≤
        2 / π / (2 * (j : ℝ) + 1) * (2 * √(2 / π) / √(2 * (j : ℝ) + 1)) := by
      calc 2 / π / (2 * (j : ℝ) + 1) * ((Nat.centralBinom j : ℝ) / 4 ^ j)
          = 2 / π * ((Nat.centralBinom j : ℝ) / 4 ^ j / (2 * j + 1)) := by ring
        _ ≤ 2 / π * √(2 / π) / ((2 * j + 1) * √(2 * j + 1)) * (1 + 1 / (2 * j + 1)) := hup
        _ ≤ 2 / π * √(2 / π) / ((2 * j + 1) * √(2 * j + 1)) * 2 := by gcongr
        _ = 2 / π / (2 * (j : ℝ) + 1) * (2 * √(2 / π) / √(2 * (j : ℝ) + 1)) := by
            have : (0 : ℝ) < √(2 * (j : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
            field_simp
    exact le_of_mul_le_mul_left hc (by positivity)
  calc ∑ j ∈ range (J + 1), (Nat.centralBinom j : ℝ) / 4 ^ j
      ≤ ∑ j ∈ range (J + 1), 2 * √(2 / π) / √(2 * (j : ℝ) + 1) := sum_le_sum fun j _ => hterm j
    _ = 2 * √(2 / π) * ∑ j ∈ range (J + 1), 1 / √(2 * (j : ℝ) + 1) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    _ ≤ 2 * √(2 / π) * √(2 * J + 1) := by gcongr; exact sum_one_div_sqrt_le J

end Real
