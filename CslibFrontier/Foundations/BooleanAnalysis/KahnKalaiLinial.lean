/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.MaxInfluence
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import CslibFrontier.Foundations.BooleanAnalysis.StableInfluenceBound
import CslibFrontier.Tactic.RealLog

/-!
# The Kahn–Kalai–Linial theorem and Talagrand's inequality

Read a Boolean function `f` as the function `F = (-1) ^ f` with values `±1`, and write
`Ĩ = I[F] / Var[F]`. By the Poincaré inequality the influences of `F` on its `n` coordinates
average at least `Var[F] / n`, and `Ĩ ≥ 1`. The **KKL Edge-Isoperimetric Theorem** of
[O'Donnell][ODonnell2014], Section 9.6, says that a nonconstant `F` has a coordinate of influence
at least `(9 / Ĩ²) 9^{-Ĩ}` (`BitString.exists_nine_div_sq_mul_one_ninth_rpow_le_influence`). We
prove it with the book's constants, in the general-variance form asked for in its Exercise 9.29;
the book's remark `Ĩ ≥ 1` is not a hypothesis. As in the book, splitting on whether
`Ĩ ≥ log n / 4` turns it into the **Kahn–Kalai–Linial theorem** [KahnKalaiLinial1988]: some
coordinate has influence at least `Var[F] · log n / (4 n)`
(`BitString.exists_expect_sub_expect_sq_mul_log_card_div_le_influence`). Here `Var[F]` is written
`𝔼 x, (F x - 𝔼 y, F y) ^ 2`, the Fourier weight of `F` on the nonempty sets.

For a monotone `f` the influence of `i` is the degree-one coefficient `F̂({i})`
[O'Donnell][ODonnell2014], Proposition 2.21, and `(9 / Ĩ²) 9^{-Ĩ} ≥ exp(-5 Ĩ)`, so a nonconstant
monotone function has a coordinate with `F̂({i})² ≥ exp(-10 Ĩ)`: O'Donnell's Exercise 9.33
(`BitString.exists_exp_neg_le_fourierCoeff_singleton_sq_of_monotone`).

The same use of hypercontractivity, run separately on each coordinate, proves **Talagrand's
inequality** `Var[F] ≤ 6 ∑ᵢ Infᵢ[F] / log (1 / Infᵢ[F])`, for functions whose influences are all
less than one (`BitString.expect_sub_expect_sq_le_six_mul_sum_influence_div_log`)
[Talagrand1994]; the form `Var[F] ≤ 7 ∑ᵢ Infᵢ[F] / (1 + log (1 / Infᵢ[F]))` holds for every
Boolean function (`BitString.expect_sub_expect_sq_le_seven_mul_sum_influence_div_one_add_log`).

## Proof

The derivative `Dᵢ F` takes the values `0` and `±1`, so `‖Dᵢ F‖_{4/3} ^ 2 = Infᵢ[F] ^ (3/2)`,
and the `(4/3, 2)`-Hypercontractivity Theorem bounds the stable influence
`Infᵢ^{(1/3)}[F] = Stab_{1/3}[Dᵢ F] ≤ ‖Dᵢ F‖_{4/3} ^ 2`: this is Corollary 9.12 of the book, the
case `ρ = 1/3` of `Infᵢ^{(ρ)}[F] ≤ Infᵢ[F] ^ (2 / (1 + ρ))`
(`BitString.stableInfluence_signVal_le_influence_rpow`, Corollary 9.25, in
`CslibFrontier.Foundations.BooleanAnalysis.StableInfluenceBound`). It bounds the low-degree part of
the Fourier weight on the sets containing `i` (`BitString.mul_noiseStability_derivative`,
`BitString.sum_filter_mem_one_third_pow_mul_fourierCoeff_sq_le`):

  `∑_{S ∋ i} 3 ^ (-|S|) F̂(S) ^ 2 = 1/3 · Infᵢ^{(1/3)}[F] ≤ 1/3 · Infᵢ[F] ^ (3/2)`.

For the Edge-Isoperimetric Theorem, with `M` the largest influence, this gives the book's chain
`Var[F] 3^{-Ĩ} ≤ ∑_{S ≠ ∅} 3^{-|S|} F̂(S)² ≤ ∑ᵢ ∑_{S ∋ i} 3^{-|S|} F̂(S)² ≤ ∑ᵢ Infᵢ[F]^{3/2} / 3
≤ √M I[F] / 3`. Its first step is the hint of Exercise 9.29: Jensen's inequality for the convex
function `s ↦ 3^{-s}` and the weights `F̂(S)²` on the nonempty sets
(`BitString.expect_sub_expect_sq_mul_one_third_rpow_le`).

For Talagrand's inequality, the variance is `∑ᵢ ∑_{S ∋ i} F̂(S) ^ 2 / |S|`. For `A > 1` and every
`m ≥ 1`, `1 / m ≤ log 3 / log A + A 3 ^ (-m)`, according as `3 ^ m ≥ A` or not, so the weight on
the sets containing `i` is at most `log 3 / log A · Infᵢ[F] + A / 3 · Infᵢ[F] ^ (3/2)`. If
`Infᵢ[F] ≤ δ < 1`, the choice `A = δ ^ (-1/4)` and the bound `δ ^ (1/4) log (1 / δ) < 4` turn
this into `6 Infᵢ[F] / log (1 / δ)`; taking `δ = Infᵢ[F]` gives Talagrand's inequality.

## Main results

* `Cslib.BitString.sum_filter_mem_one_third_pow_mul_fourierCoeff_sq_le`: hypercontractivity
  bounds the low-degree weight on the sets containing a coordinate.
* `Cslib.BitString.expect_sub_expect_sq_mul_one_third_rpow_le`: the convexity step.
* `Cslib.BitString.exists_nine_div_sq_mul_one_ninth_rpow_le_influence`: the KKL
  Edge-Isoperimetric Theorem.
* `Cslib.BitString.exists_expect_sub_expect_sq_mul_log_card_div_le_influence`: the
  Kahn–Kalai–Linial theorem.
* `Cslib.BitString.exists_exp_neg_le_fourierCoeff_singleton_sq_of_monotone`: a nonconstant
  monotone function has a large degree-one coefficient [O'Donnell][ODonnell2014], Exercise 9.33.
* `Cslib.BitString.expect_sub_expect_sq_le_six_mul_sum_influence_div_log`,
  `Cslib.BitString.expect_sub_expect_sq_le_seven_mul_sum_influence_div_one_add_log`: Talagrand's
  inequality.

## Usage

For `f : (ι → Bool) → Bool` over a finite coordinate type `ι`, pass a proof `hV` that the
variance `𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2` is positive (that is, `f` is
nonconstant) to `exists_nine_div_sq_mul_one_ninth_rpow_le_influence f hV`; it returns a coordinate
`i` with `(9 / Ĩ²) 9^{-Ĩ} ≤ influence i (fun x => signVal (f x))`, where `Ĩ` is written out as
`totalInfluence (fun x => signVal (f x))` divided by the variance. Rewriting the variance and the
total influence of a concrete function turns the bound into a number. With `[Nonempty ι]`,
`exists_expect_sub_expect_sq_mul_log_card_div_le_influence f` needs no hypothesis; a lower bound on
the variance, such as `three_div_four_le_expect_sub_expect_sq_tribes`, makes it explicit. The
checked clients in
[CslibFrontierTests/KahnKalaiLinial.lean](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/KahnKalaiLinial.lean)
compute variances and total influences from Fourier weights, apply the convexity step to
`χ_{0} + χ_{0,1}` on two bits (`Var = 2`, `I = 3`, giving `2 · 3^{-3/2} ≤ 4 / 9`), apply the
theorem to a dictator (`Ĩ = 1`, giving influence `1`, the maximum possible), and apply the
Kahn–Kalai–Linial bound to the nearly balanced Tribes function.

`expect_sub_expect_sq_signVal_pos` in `CslibFrontier.Foundations.BooleanAnalysis.Variance` turns
a nonconstancy witness `hc : ∃ x y, f x ≠ f y` into the hypothesis `hV`. For a monotone `f`
(`hf : Monotone f`), `exists_exp_neg_le_fourierCoeff_singleton_sq_of_monotone hf hc` returns a
coordinate `i` with `exp (-(10 * I / V)) ≤ fourierCoeff (fun x => signVal (f x)) {i} ^ 2`, where
`I = totalInfluence (fun x => signVal (f x))` and `V` is the variance. Both hypotheses are
needed: a constant function has `V = 0`, so the bound reads `exp 0 = 1`, while every degree-one
coefficient is `0`; the parity of two bits is nonconstant and has no nonzero degree-one
coefficient.

## References

* [J. Kahn, G. Kalai and N. Linial, *The influence of variables on Boolean
  functions*][KahnKalaiLinial1988]
* [M. Talagrand, *On Russo's approximate zero-one law*][Talagrand1994]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Hypercontractivity on the derivatives -/

/-- **Hypercontractivity bounds the low-degree weight on the sets containing a coordinate**: for a
Boolean function read as signs, `∑_{S ∋ i} 3 ^ (-|S|) F̂(S) ^ 2 = 1/3 · Infᵢ^{(1/3)}[F]`, which
is at most `1/3 · Infᵢ[F] ^ (3/2)` by `stableInfluence_signVal_le_influence_rpow` at `ρ = 1/3`
[O'Donnell, Corollary 9.12][ODonnell2014]. -/
theorem sum_filter_mem_one_third_pow_mul_fourierCoeff_sq_le (f : (ι → Bool) → Bool) (i : ι) :
    ∑ S with i ∈ S, (1 / 3 : ℝ) ^ #S * fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤
      influence i (fun x => signVal (f x)) * √(influence i fun x => signVal (f x)) / 3 := by
  have h := stableInfluence_signVal_le_influence_rpow (ρ := 1 / 3) (by norm_num) (by norm_num) f i
  rw [show (2 : ℝ) / (1 + 1 / 3) = 1 + 1 / 2 by norm_num,
    rpow_add' (influence_nonneg i _) (by norm_num), rpow_one, ← sqrt_eq_rpow,
    stableInfluence_eq_noiseStability_derivative] at h
  rw [← mul_noiseStability_derivative]
  linarith

/-- Summing a weight over the sets containing each coordinate counts every set `|S|` times. -/
private theorem sum_sum_filter_mem (g : Finset ι → ℝ) :
    ∑ i, ∑ S with i ∈ S, g S = ∑ S, (#S : ℝ) * g S := by
  rw [sum_comm' (t' := univ) (s' := id) fun _ _ => by simp]
  simp [nsmul_eq_mul]

/-! ### The Kahn–Kalai–Linial theorem -/

/-- **The convexity step** of [O'Donnell][ODonnell2014], Exercise 9.29: for every real `F` with
variance `V` and total influence `I`, `V 3^{-I / V} ≤ ∑_{S ≠ ∅} 3^{-|S|} F̂(S)²`, by Jensen's
inequality for `s ↦ 3^{-s}` and the weights `F̂(S)²`. For `V = 0` the left side is zero. -/
theorem expect_sub_expect_sq_mul_one_third_rpow_le (F : (ι → Bool) → ℝ) :
    (𝔼 x, (F x - 𝔼 y, F y) ^ 2) * (1 / 3 : ℝ) ^ (totalInfluence F / 𝔼 x, (F x - 𝔼 y, F y) ^ 2)
      ≤ ∑ S with S ≠ ∅, (1 / 3 : ℝ) ^ #S * fourierCoeff F S ^ 2 := by
  set V := 𝔼 x, (F x - 𝔼 y, F y) ^ 2
  have hV0 : 0 ≤ V := expect_nonneg fun _ _ => sq_nonneg _
  rcases hV0.eq_or_lt with hV | hV
  · rw [← hV, zero_mul]
    positivity
  have hVsum : ∑ S with S ≠ ∅, fourierCoeff F S ^ 2 = V :=
    (expect_sub_expect_sq_eq_sum_fourierCoeff_sq F).symm
  have hIsum : ∑ S with S ≠ ∅, (#S : ℝ) * fourierCoeff F S ^ 2 = totalInfluence F := by
    rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, sum_filter]
    exact sum_congr rfl fun S _ => by split_ifs with h <;> simp_all
  simpa only [centerMass, Function.comp_def, smul_eq_mul, mul_comm (fourierCoeff F _ ^ 2), hVsum,
    hIsum, rpow_natCast, inv_mul_eq_div, le_div_iff₀' hV] using
    (convexOn_rpow_left (b := 1 / 3) (by norm_num)).map_centerMass_le
      (t := univ.filter (· ≠ ∅)) (w := fun S => fourierCoeff F S ^ 2) (p := fun S => (#S : ℝ))
      (fun _ _ => sq_nonneg _) (hVsum ▸ hV) fun _ _ => Set.mem_univ _

/-- **The KKL Edge-Isoperimetric Theorem** of [O'Donnell][ODonnell2014], Section 9.6, in the
general-variance form of its Exercise 9.29: for a nonconstant Boolean function `f`, read as signs,
with `Ĩ = I[f] / Var[f]`, some coordinate has influence at least `(9 / Ĩ²) 9^{-Ĩ}`. -/
theorem exists_nine_div_sq_mul_one_ninth_rpow_le_influence (f : (ι → Bool) → Bool)
    (hV : 0 < 𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) :
    ∃ i, 9 / (totalInfluence (fun x => signVal (f x)) /
          𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ^ 2 *
        (1 / 9 : ℝ) ^ (totalInfluence (fun x => signVal (f x)) /
          𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) ≤
      influence i fun x => signVal (f x) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set V := 𝔼 x, (F x - 𝔼 y, F y) ^ 2
  set I := totalInfluence F
  have hI : 0 < I := hV.trans_le (expect_sub_expect_sq_le_totalInfluence F)
  have : Nonempty ι := univ_nonempty_iff.1 (nonempty_of_sum_ne_zero hI.ne')
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => influence i F)
  refine ⟨i, ?_⟩
  set M := influence i F
  have hchain : V * (1 / 3 : ℝ) ^ (I / V) ≤ √M * I / 3 := by
    refine (expect_sub_expect_sq_mul_one_third_rpow_le F).trans ?_
    calc ∑ S with S ≠ ∅, (1 / 3 : ℝ) ^ #S * fourierCoeff F S ^ 2
        ≤ ∑ S, (#S : ℝ) * ((1 / 3 : ℝ) ^ #S * fourierCoeff F S ^ 2) :=
          (sum_le_sum fun S hS => le_mul_of_one_le_left (by positivity)
            (Nat.one_le_cast.2 (card_pos.2 (ne_empty_iff_nonempty.1 (mem_filter.1 hS).2)))).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
      _ = ∑ j, ∑ S with j ∈ S, (1 / 3 : ℝ) ^ #S * fourierCoeff F S ^ 2 :=
          (sum_sum_filter_mem _).symm
      _ ≤ ∑ j, influence j F * √M / 3 := sum_le_sum fun j _ =>
          (sum_filter_mem_one_third_pow_mul_fourierCoeff_sq_le f j).trans <|
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hi j)) (influence_nonneg j F)) zero_le_three
      _ = √M * I / 3 := by rw [← sum_div, ← sum_mul, mul_comm, ← totalInfluence]
  have hM : 0 < M := sqrt_pos.1 (by nlinarith [show 0 < V * (1 / 3 : ℝ) ^ (I / V) by positivity])
  real_log [hchain]

/-- **The Kahn–Kalai–Linial theorem** [KahnKalaiLinial1988], derived from the Edge-Isoperimetric
version as in [O'Donnell][ODonnell2014], Section 9.6: some coordinate has influence at least
`Var[F] · log n / (4 n)` on a Boolean function read as signs `F` of `n ≥ 1` coordinates. If
`Ĩ ≥ log n / 4`, the average influence `I[F] / n` is large enough; otherwise the KKL
Edge-Isoperimetric Theorem gives `MaxInf ≥ 144 / log² n · n^{-log 9 / 4}`, which is larger. -/
theorem exists_expect_sub_expect_sq_mul_log_card_div_le_influence [Nonempty ι]
    (f : (ι → Bool) → Bool) :
    ∃ i, (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) * log (Fintype.card ι) /
      (4 * Fintype.card ι) ≤ influence i (fun x => signVal (f x)) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set V := 𝔼 x, (F x - 𝔼 y, F y) ^ 2
  set I := totalInfluence F
  set n : ℝ := (Fintype.card ι : ℝ)
  set L := log n
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => influence i F)
  refine ⟨i, ?_⟩
  set M := influence i F
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hV1 : V ≤ 1 := expect_sub_expect_sq_signVal_le_one f
  rw [div_le_iff₀ (by positivity)]
  have hV0 : 0 ≤ V := expect_nonneg fun _ _ => sq_nonneg _
  rcases hV0.eq_or_lt with hV | hV
  · rw [← hV, zero_mul]
    exact mul_nonneg (influence_nonneg i F) (by positivity)
  rcases le_or_gt (V * L) (4 * I) with h | h
  · have hIM : I ≤ n * M := totalInfluence_le_card_mul_of_forall_influence_le hi
    nlinarith
  · obtain ⟨j, hj⟩ := exists_nine_div_sq_mul_one_ninth_rpow_le_influence f hV
    set T := I / V
    have hT1 : 1 ≤ T := (one_le_div hV).2 (expect_sub_expect_sq_le_totalInfluence F)
    have hTL : 4 * T ≤ L := by nlinarith [div_mul_cancel₀ I hV.ne']
    have hL0 : 0 < L := by linarith
    have h3 : L ^ 3 ≤ 576 * exp (L / 3) := by
      have hfac := pow_div_factorial_le_exp (L / 3) (by positivity) 3
      norm_num [Nat.factorial] at hfac
      nlinarith [exp_pos (L / 3)]
    have hbound : L / (4 * n) ≤ 9 / T ^ 2 * (1 / 9 : ℝ) ^ T := by
      have := log_three_lt_d9
      real_log [h3, hTL]
    have hM : L ≤ M * (4 * n) :=
      (div_le_iff₀ (by positivity)).1 (hbound.trans (hj.trans (hi j)))
    nlinarith

/-! ### Monotone functions -/

/-- **A monotone function has a large degree-one coefficient** [O'Donnell][ODonnell2014],
Exercise 9.33: a nonconstant monotone Boolean function read as signs `F` has a coordinate `i`
with `F̂({i})² ≥ exp(-10 I[F] / Var[F])`. The book asks for some `S ≠ ∅` with
`F̂(S)² ≥ exp(-O(I[F] / Var[F]))`; this takes `S = {i}`, as the book's hint suggests. For monotone
`f` the influence of `i` is `F̂({i})` (Proposition 2.21), and the KKL Edge-Isoperimetric Theorem
`exists_nine_div_sq_mul_one_ninth_rpow_le_influence` bounds the largest influence below by
`(9 / Ĩ²) 9^{-Ĩ} ≥ exp(-5 Ĩ)`. -/
theorem exists_exp_neg_le_fourierCoeff_singleton_sq_of_monotone {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hc : ∃ x y, f x ≠ f y) :
    ∃ i, exp (-(10 * totalInfluence (fun x => signVal (f x)) /
        𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2)) ≤
      fourierCoeff (fun x => signVal (f x)) {i} ^ 2 := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hV : 0 < 𝔼 x, (F x - 𝔼 y, F y) ^ 2 := expect_sub_expect_sq_signVal_pos hc
  set T := totalInfluence F / 𝔼 x, (F x - 𝔼 y, F y) ^ 2
  have hT : 0 < T := div_pos (hV.trans_le (expect_sub_expect_sq_le_totalInfluence F)) hV
  obtain ⟨i, hi⟩ := exists_nine_div_sq_mul_one_ninth_rpow_le_influence f hV
  have hM : 0 < influence i F := (by positivity : (0 : ℝ) < _).trans_le hi
  refine ⟨i, ?_⟩
  rw [← influence_eq_fourierCoeff_singleton_of_monotone hf, mul_div_assoc]
  have h3t : T * log 3 ≤ 3 / 2 * T := by nlinarith [log_three_lt_d9]
  have := log_le_sub_one_of_pos hT
  real_log [hi]

/-! ### The weight on the sets containing a coordinate -/

/-- The variance is the sum over the coordinates `i` of `∑_{S ∋ i} f̂(S) ^ 2 / |S|`: each
nonempty set shares its weight equally among its elements. -/
private theorem sum_sum_filter_mem_fourierCoeff_sq_div_card (f : (ι → Bool) → ℝ) :
    ∑ i, ∑ S with i ∈ S, fourierCoeff f S ^ 2 / #S = 𝔼 x, (f x - 𝔼 y, f y) ^ 2 := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, sum_sum_filter_mem, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (ne_empty_iff_nonempty.1 hS).card_pos.ne')
  · simp_all

/-- The weight `∑_{S ∋ i} f̂(S) ^ 2 / |S|` is at most the influence of `i`. -/
theorem sum_filter_mem_fourierCoeff_sq_div_card_le_influence (f : (ι → Bool) → ℝ) (i : ι) :
    ∑ S with i ∈ S, fourierCoeff f S ^ 2 / #S ≤ influence i f :=
  (influence_eq_sum_fourierCoeff_sq i f).symm ▸ sum_le_sum fun _ hS =>
    div_le_self (sq_nonneg _) (Nat.one_le_cast.2 (card_pos.2 ⟨i, (mem_filter.1 hS).2⟩))

/-- **The degree threshold**: for `A > 1`, every `m` satisfies `1 ≤ m log 3 / log A` or
`1 < A 3 ^ (-m)`, according as `3 ^ m ≥ A` or not. -/
theorem one_le_mul_log_three_div_log_or_one_lt_mul_one_third_pow {A : ℝ} (hA : 1 < A) (m : ℕ) :
    1 ≤ m * (log 3 / log A) ∨ 1 < A * (1 / 3) ^ m := by
  rcases le_or_gt A (3 ^ m) with h | h
  · exact Or.inl (by real_log [h])
  · exact Or.inr (by real_log [h])

/-- **The weight on the sets containing a coordinate**:
`∑_{S ∋ i} F̂(S) ^ 2 / |S| · log (1 / Infᵢ[F]) ≤ 6 Infᵢ[F]`. -/
private theorem sum_filter_mem_fourierCoeff_sq_div_card_mul_log_le (f : (ι → Bool) → Bool)
    (i : ι) :
    (∑ S with i ∈ S, fourierCoeff (fun x => signVal (f x)) S ^ 2 / #S) *
        log (influence i fun x => signVal (f x))⁻¹ ≤
      6 * influence i (fun x => signVal (f x)) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set a := influence i F
  have ha : 0 ≤ a := influence_nonneg i F
  have hW : 0 ≤ ∑ S with i ∈ S, fourierCoeff F S ^ 2 / #S :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rcases le_or_gt (log a⁻¹) 0 with hL | hL
  · nlinarith
  obtain ⟨ha0, ha1⟩ := one_lt_inv_iff₀.1 ((log_pos_iff (inv_nonneg.2 ha)).1 hL)
  set u := √√a
  have hlog : log a⁻¹ = -4 * log u := by real_log [u]
  have hu_sqrt : u⁻¹ * √a = u := by real_log [u]
  have h4 : u * log a⁻¹ < 4 := by
    have h := (neg_le_abs _).trans_lt (abs_log_mul_self_lt u (by positivity) (by real_log [u, ha1]))
    nlinarith
  have hsum : (∑ S with i ∈ S, fourierCoeff F S ^ 2 / #S) * log a⁻¹ ≤
      4 * log 3 * a + u⁻¹ * log a⁻¹ * (a * √a / 3) := by
    rw [sum_mul]
    calc ∑ S with i ∈ S, fourierCoeff F S ^ 2 / #S * log a⁻¹
        ≤ ∑ S with i ∈ S, (4 * log 3 * fourierCoeff F S ^ 2 +
            u⁻¹ * log a⁻¹ * ((1 / 3) ^ #S * fourierCoeff F S ^ 2)) := sum_le_sum fun S hS => by
          have hm : (1 : ℝ) ≤ #S := Nat.one_le_cast.2 (card_pos.2 ⟨i, (mem_filter.1 hS).2⟩)
          have hterm : log a⁻¹ / #S ≤ 4 * log 3 + u⁻¹ * log a⁻¹ * (1 / 3) ^ #S := by
            rcases le_or_gt u⁻¹ (3 ^ #S) with h | h
            · have h1 : log a⁻¹ / #S ≤ 4 * log 3 := by real_log [u, h]
              linarith [show (0 : ℝ) ≤ u⁻¹ * log a⁻¹ * (1 / 3) ^ #S by positivity]
            · have h1 : (1 : ℝ) < u⁻¹ * (1 / 3) ^ #S := by real_log [h]
              nlinarith [div_le_self hL.le hm, log_pos (by norm_num : (1 : ℝ) < 3)]
          rw [div_mul_eq_mul_div, mul_div_assoc]
          nlinarith [mul_le_mul_of_nonneg_left hterm (sq_nonneg (fourierCoeff F S))]
      _ = 4 * log 3 * a + u⁻¹ * log a⁻¹ * ∑ S with i ∈ S, (1 / 3) ^ #S * fourierCoeff F S ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← influence_eq_sum_fourierCoeff_sq]
      _ ≤ _ := by
          gcongr
          exact sum_filter_mem_one_third_pow_mul_fourierCoeff_sq_le f i
  have hmul : u⁻¹ * log a⁻¹ * (a * √a / 3) = u * log a⁻¹ * a / 3 := by
    linear_combination (log a⁻¹ * a / 3) * hu_sqrt
  nlinarith [log_three_lt_d9]

/-! ### Talagrand's inequality -/

/-- **Talagrand's inequality**: for a Boolean function read as signs `F` whose influences are all
less than one, `Var[F] ≤ 6 ∑ᵢ Infᵢ[F] / log (1 / Infᵢ[F])` [Talagrand1994]. A coordinate of
influence one contributes `+∞` in the usual reading of the inequality; for an unconditional form
see `expect_sub_expect_sq_le_seven_mul_sum_influence_div_one_add_log`. -/
theorem expect_sub_expect_sq_le_six_mul_sum_influence_div_log (f : (ι → Bool) → Bool)
    (hf : ∀ i, influence i (fun x => signVal (f x)) < 1) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ≤
      6 * ∑ i, influence i (fun x => signVal (f x)) /
        log (influence i fun x => signVal (f x))⁻¹ := by
  rw [← sum_sum_filter_mem_fourierCoeff_sq_div_card, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (influence_nonneg i _).lt_or_eq with ha | ha
  · rw [mul_div_assoc', le_div_iff₀ (log_pos (one_lt_inv_iff₀.2 ⟨ha, hf i⟩))]
    exact sum_filter_mem_fourierCoeff_sq_div_card_mul_log_le f i
  · simpa [← ha] using sum_filter_mem_fourierCoeff_sq_div_card_le_influence
      (fun x => signVal (f x)) i

/-- **Talagrand's inequality, unconditional form**: for every Boolean function read as signs `F`,
`Var[F] ≤ 7 ∑ᵢ Infᵢ[F] / (1 + log (1 / Infᵢ[F]))` [Talagrand1994]. -/
theorem expect_sub_expect_sq_le_seven_mul_sum_influence_div_one_add_log (f : (ι → Bool) → Bool) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ≤
      7 * ∑ i, influence i (fun x => signVal (f x)) /
        (1 + log (influence i fun x => signVal (f x))⁻¹) := by
  rw [← sum_sum_filter_mem_fourierCoeff_sq_div_card, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hL : 0 ≤ log (influence i fun x => signVal (f x))⁻¹ :=
    (log_inv _).symm ▸ neg_nonneg.2
      (log_nonpos (influence_nonneg i _) (influence_signVal_le_one f i))
  rw [mul_div_assoc', le_div_iff₀ (by linarith)]
  linarith [sum_filter_mem_fourierCoeff_sq_div_card_le_influence (fun x => signVal (f x)) i,
    sum_filter_mem_fourierCoeff_sq_div_card_mul_log_le f i]

end Cslib.BitString
