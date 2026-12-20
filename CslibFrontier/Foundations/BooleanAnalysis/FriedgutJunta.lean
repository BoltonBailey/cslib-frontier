/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
public import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.Concentration
import CslibFrontier.Foundations.BooleanAnalysis.HammingFourier
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Markov
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import CslibFrontier.Tactic.RealLog

/-!
# Friedgut's junta theorem

A Boolean function of small total influence is close to a function of few coordinates: if
`I[F] ≤ K` for a Boolean function `f` read as signs `F`, then for every `ε > 0`, `f` agrees with a
function of at most `4 K ^ 3 / (9 ε ^ 2) · 81 ^ (K / ε)` coordinates outside a fraction `ε` of the
inputs (`BitString.exists_dependsOn_hammingDist_div_le_of_totalInfluence_le`), so, for `ε ≤ 1`,
with a function of at most `3 · 2 ^ (8 K / ε)` coordinates
(`BitString.exists_card_le_three_mul_two_rpow_dependsOn_hammingDist_div_le`) [Friedgut1998]
[O'Donnell, Section 9.6][ODonnell2014]. A function of the coordinates in `J` is a `J`-junta,
written with Mathlib's `DependsOn`.

In the form of [O'Donnell, Theorem 9.28][ODonnell2014], where the book takes `K = I[F]`: at most
`K / τ` coordinates have influence at least `τ > 0`
(`BitString.card_filter_le_influence_le_div_of_totalInfluence_le`), which is `K³ 9ᵏ / ε²` for
`τ = ε² / (K² 9ᵏ)`; for any `J` containing the coordinates of influence more than `τ`, the
spectrum of `F` is `ε`-concentrated on `{S ⊆ J} ∪ {|S| > k}`
(`BitString.sum_filter_not_subset_and_card_le_fourierCoeff_sq_le_of_totalInfluence_le`, from
`BitString.sum_filter_not_subset_and_card_le_fourierCoeff_sq_le` for every threshold `τ`); and
if it is also `ε`-concentrated on degree up to `k`, it is `2ε`-concentrated on
`{S ⊆ J : |S| ≤ k}` (`BitString.sum_filter_not_subset_or_lt_card_fourierCoeff_sq_le`) and `f` is
`ε`-close to a `J`-junta
(`BitString.exists_dependsOn_hammingDist_div_le_of_sum_lt_card_fourierCoeff_sq_le`).

## Proof

Averaging out the coordinates outside a set `J` keeps the Fourier coefficients on the subsets of
`J` and kills the others (`BitString.fourierCoeff_expect_piecewise`), so `f` is within mean square
distance `∑_{S ⊄ J} F̂(S) ^ 2` of a function of the coordinates in `J`; rounding it to a sign on
each fiber of the coordinates in `J` costs at most half the variance on the fiber
(`BitString.two_mul_min_le_expect_sub_expect_sq_signVal`) [O'Donnell, Proposition 1.15]
[ODonnell2014], which gives a Boolean `J`-junta at relative Hamming distance at most half that
weight
(`BitString.exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq`)
[O'Donnell, Exercise 3.34][ODonnell2014]. If every coordinate outside `J` has influence at most
`τ`, the hypercontractive bound of the Kahn–Kalai–Linial theorem,
`∑_{S ∋ i} 3 ^ (-|S|) F̂(S) ^ 2 ≤ Infᵢ[F] ^ (3/2) / 3`, summed over the coordinates `i ∉ J`, bounds
the weight on the sets of size at most `k` that are not subsets of `J` by `3ᵏ / 3 · √τ · I[F]`
(Theorem 9.28). The sets of size more than `k` carry weight at most `I[F] / (k + 1)`, so for every
`A > 1` the weight outside the subsets of `J` is at most
`log 3 / log A · I[F] + A / 3 · √τ · I[F]` (`BitString.sum_filter_not_subset_fourierCoeff_sq_le`).
Taking `A = 9 ^ (K / ε)` and `√τ = 3 ε / (2 K A)` makes both terms at most `ε / 2`
(`BitString.exists_sum_filter_not_subset_fourierCoeff_sq_le_of_totalInfluence_le`), and `J` has
at most `K / τ` elements.

## Main results

* `Cslib.BitString.exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq`,
  `Cslib.BitString.exists_dependsOn_hammingDist_div_le_two_mul_expect_piecewise_ne`,
  `Cslib.BitString.exists_dependsOn_compl_hammingDist_div_le_two_mul_expect_piecewise_ne`: a Boolean
  function is close to a `J`-junta when its Fourier weight is concentrated on the subsets of `J`, or
  when resampling the coordinates outside `J` rarely changes its value.
* `Cslib.BitString.card_filter_le_influence_le_div_of_totalInfluence_le`,
  `Cslib.BitString.sum_filter_not_subset_and_card_le_fourierCoeff_sq_le`,
  `Cslib.BitString.sum_filter_not_subset_and_card_le_fourierCoeff_sq_le_of_totalInfluence_le`,
  `Cslib.BitString.sum_filter_not_subset_or_lt_card_fourierCoeff_sq_le`,
  `Cslib.BitString.exists_dependsOn_hammingDist_div_le_of_sum_lt_card_fourierCoeff_sq_le`:
  Theorem 9.28.
* `Cslib.BitString.sum_filter_not_subset_fourierCoeff_sq_le`: the Fourier weight outside the
  subsets of the set of influential coordinates.
* `Cslib.BitString.exists_sum_filter_not_subset_fourierCoeff_sq_le_of_totalInfluence_le`: a set of
  at most `4 K³/(9 ε²) · 81^(K/ε)` coordinates (`exp(O(K/ε))` for `ε ≤ 1`), outside whose subsets
  the Fourier weight is at most `ε`. The `## Usage` section of
  `CslibFrontier.Foundations.BooleanAnalysis.LargeCoefficient` shows how to use it.
* `Cslib.BitString.exists_dependsOn_hammingDist_div_le_of_totalInfluence_le`,
  `Cslib.BitString.exists_card_le_three_mul_two_rpow_dependsOn_hammingDist_div_le`: Friedgut's
  junta theorem.

## Usage

Open `Cslib.BitString`. Theorem 9.28 is stated for any bound `K ≥ I[f]` in place of the book's
`I[f]`. Write `F` for `fun x => signVal (f x)` and `hI : totalInfluence F ≤ K`. For `ht : 0 < t`,
`card_filter_le_influence_le_div_of_totalInfluence_le F ht hI` bounds the number of coordinates of
influence at least `t` by `K / t`; at the book's threshold `t = ε ^ 2 / (K ^ 2 * 9 ^ k)` this is
its `K³ 9ᵏ / ε²`. If every coordinate outside `J` has influence at most `t` (`hJ`),
`sum_filter_not_subset_and_card_le_fourierCoeff_sq_le f hJ k` bounds the Fourier weight on the
sets of size at most `k` that are not subsets of `J` by `3 ^ k / 3 * √t * totalInfluence F`. When
`hJ` uses the book's threshold and `hε : 0 ≤ ε`,
`sum_filter_not_subset_and_card_le_fourierCoeff_sq_le_of_totalInfluence_le f hε hI k hJ` turns
this into `ε / 3`, so the spectrum is `ε`-concentrated on the subsets of `J` and the sets of size
more than `k`. If moreover the weight above degree `k` is at most `ε` (`hk`),
`sum_filter_not_subset_or_lt_card_fourierCoeff_sq_le f hI k hJ hk` gives `2 ε`-concentration on
the subsets of `J` of size at most `k`, and
`exists_dependsOn_hammingDist_div_le_of_sum_lt_card_fourierCoeff_sq_le f hI k hJ hk` gives a
`J`-junta at relative Hamming distance at most `ε`.

That last step is the sharp form of Proposition 3.31 that the book takes from Exercise 3.34:
`exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq f J` gives a
`J`-junta, the sign of the average of `F` over the other coordinates, at relative distance at most
half the weight outside the subsets of `J`. The exercise rounds an `L¹` approximation at a random
threshold. The deterministic sign suffices here because the average over the other coordinates is
the conditional mean: on each fiber the sign misses the smaller of the two values, at most half the
variance on the fiber by Proposition 1.15 (`two_mul_min_le_expect_sub_expect_sq_signVal` in
`CslibFrontier.Foundations.BooleanAnalysis.Variance`).

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2007 draft)][AroraBarak07]
* [E. Friedgut, *Boolean functions with low average sensitivity depend on few
  coordinates*][Friedgut1998]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Juntas from spectral concentration -/

/-- **Spectral concentration gives a junta** [O'Donnell, Proposition 3.31 and Exercises 3.28 and
3.34][ODonnell2014]: a Boolean function is at relative Hamming distance at most
`(1/2) ∑_{S ⊄ J} F̂(S) ^ 2` from a Boolean function of the coordinates in `J`, the sign of its
average over the other coordinates. This is the conclusion of Exercise 3.34 for
`g(x) = 𝔼_z F(x_J, z) = F^{⊆J}(x)`, with deterministic rounding in place of the random threshold:
the weight outside the subsets of `J` is `‖F - g‖₂² = 𝔼_x Var_z F(x_J, z)`, which for this
conditional mean is also the `L¹` distance `‖F - g‖₁` of the exercise, and on each fiber of the
coordinates in `J` rounding `g` to a sign disagrees with `F` on the smaller of the fractions of
the two values, which is at most half the variance on the fiber [O'Donnell, Fact 1.14 and
Proposition 1.15][ODonnell2014]. -/
theorem exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq
    (f : (ι → Bool) → Bool) (J : Finset ι) :
    ∃ g : (ι → Bool) → Bool, DependsOn g (J : Set ι) ∧
      2 * ((hammingDist f g : ℝ) / 2 ^ Fintype.card ι) ≤
        ∑ S with ¬S ⊆ J, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
  set h : (ι → Bool) → ℝ := fun x => 𝔼 z, signVal (f (J.piecewise x z))
  have hdep {x y : ι → Bool} (hxy : ∀ i ∈ J, x i = y i) : h x = h y :=
    expect_congr rfl fun z _ => by rw [J.piecewise_congr hxy fun _ _ => rfl]
  have hJ (x z : ι → Bool) : h (J.piecewise x z) = h x :=
    hdep fun i hi => J.piecewise_eq_of_mem _ _ hi
  have hfib (a : (ι → Bool) → Bool) :
      (𝔼 z, (signVal (a z) - signVal (decide (𝔼 w, signVal (a w) < 0))) ^ 2) / 2 ≤
        𝔼 z, (signVal (a z) - 𝔼 w, signVal (a w)) ^ 2 := by
    have h0 : 0 ≤ 𝔼 z, (signVal (a z) - 𝔼 w, signVal (a w)) ^ 2 :=
      expect_nonneg fun _ _ => sq_nonneg _
    rw [expect_sub_expect_sq_signVal] at h0 ⊢
    simp only [sq_signVal_sub_signVal, expect_sub_distrib, ← mul_expect, ← expect_mul,
      Fintype.expect_const]
    by_cases ht : 𝔼 w, signVal (a w) < 0 <;>
      simp only [ht, decide_true, decide_false, signVal_true, signVal_false] <;> nlinarith
  refine ⟨fun x => decide (h x < 0), fun x y hxy =>
    congrArg (fun r => decide (r < 0)) (hdep fun i hi => hxy i (mem_coe.2 hi)), ?_⟩
  rw [← expect_sub_expect_piecewise_sq,
    show 2 * ((hammingDist f fun x => decide (h x < 0) : ℝ) / 2 ^ Fintype.card ι) =
      (𝔼 x, (signVal (f x) - signVal (decide (h x < 0))) ^ 2) / 2 by
      linarith [expect_sq_signVal_sub_signVal f fun x => decide (h x < 0)],
    ← Fintype.expect_expect_piecewise J fun x => (signVal (f x) - signVal (decide (h x < 0))) ^ 2,
    ← Fintype.expect_expect_piecewise J fun x => (signVal (f x) - h x) ^ 2, expect_div]
  simp only [hJ]
  exact expect_le_expect fun x _ => hfib fun z => f (J.piecewise x z)

/-- **Small variation outside `J` gives a `J`-junta**: a Boolean function is at relative Hamming
distance at most twice the probability that resampling the coordinates outside `J` changes its
value from a Boolean function of the coordinates in `J`
[O'Donnell, Proposition 3.31 and Exercise 3.28][ODonnell2014]
[Arora–Barak, Chapter 19, Exercise 4][AroraBarak07]. -/
theorem exists_dependsOn_hammingDist_div_le_two_mul_expect_piecewise_ne (f : (ι → Bool) → Bool)
    (J : Finset ι) :
    ∃ g : (ι → Bool) → Bool, DependsOn g (J : Set ι) ∧
      (hammingDist f g : ℝ) / 2 ^ Fintype.card ι ≤
        2 * 𝔼 x, 𝔼 z, if f x = f (J.piecewise x z) then 0 else 1 := by
  obtain ⟨g, hg, hfg⟩ :=
    exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq f J
  have h0 : (0 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ Fintype.card ι := by positivity
  exact ⟨g, hg, by linarith [expect_expect_piecewise_ne f J]⟩

/-- **Small variation on `I` gives a junta outside `I`**: a Boolean function is at relative Hamming
distance at most twice the probability that resampling the coordinates in `I` changes its value
from a Boolean function of the coordinates outside `I`
[Arora–Barak, Chapter 19, Exercise 4][AroraBarak07]. -/
theorem exists_dependsOn_compl_hammingDist_div_le_two_mul_expect_piecewise_ne
    (f : (ι → Bool) → Bool) (I : Finset ι) :
    ∃ g : (ι → Bool) → Bool, DependsOn g ((Iᶜ : Finset ι) : Set ι) ∧
      (hammingDist f g : ℝ) / 2 ^ Fintype.card ι ≤
        2 * 𝔼 x, 𝔼 z, if f x = f (I.piecewise z x) then 0 else 1 := by
  simpa only [piecewise_compl] using
    exists_dependsOn_hammingDist_div_le_two_mul_expect_piecewise_ne f Iᶜ

/-! ### The weight outside the influential coordinates -/

/-- **Few coordinates are influential** [O'Donnell, Theorem 9.28][ODonnell2014]: if `I[F] ≤ K`,
then at most `K / τ` coordinates have influence at least `τ > 0`. For the theorem's
`τ = ε² / (K² 9ᵏ)` this is its bound `K³ 9ᵏ / ε²` on the influential coordinates. -/
theorem card_filter_le_influence_le_div_of_totalInfluence_le (F : (ι → Bool) → ℝ) {K τ : ℝ}
    (hτ : 0 < τ) (hI : totalInfluence F ≤ K) :
    (#{i | τ ≤ influence i F} : ℝ) ≤ K / τ :=
  (le_div_iff₀ hτ).2 <|
    (card_filter_mul_le_sum univ _ _ (fun i _ => influence_nonneg i F) fun _ _ h => h).trans hI

/-- **Concentration on the influential coordinates and high degree** [O'Donnell, Theorem 9.28]
[ODonnell2014]: if every coordinate outside `J` has influence at most `τ` on a Boolean function
read as signs `F`, then for every `k` the Fourier weight on the sets of size at most `k` that are
not subsets of `J` is at most `3ᵏ / 3 · √τ · I[F]`. For the theorem's `τ = ε² / (I[F]² 9ᵏ)` the
bound is `ε / 3`, so the spectrum of `F` is `ε`-concentrated on `{S ⊆ J} ∪ {|S| > k}`. The proof is
the book's: such a set `S` has `F̂(S)² ≤ 3^{k - 1} |S \ J| 3^{1 - |S|} F̂(S)²`, and the sum over `S`
of the right side is `3^{k - 1} ∑_{i ∉ J} Infᵢ^{(1/3)}[F] ≤ 3^{k - 1} √τ I[F]` by the
hypercontractive bound of the Kahn–Kalai–Linial theorem. -/
theorem sum_filter_not_subset_and_card_le_fourierCoeff_sq_le (f : (ι → Bool) → Bool)
    {J : Finset ι} {τ : ℝ} (hJ : ∀ i ∉ J, influence i (fun x => signVal (f x)) ≤ τ) (k : ℕ) :
    ∑ S with ¬S ⊆ J ∧ #S ≤ k, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤
      3 ^ k / 3 * √τ * totalInfluence (fun x => signVal (f x)) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set g : Finset ι → ℝ := fun S => (1 / 3 : ℝ) ^ #S * fourierCoeff F S ^ 2
  calc ∑ S with ¬S ⊆ J ∧ #S ≤ k, fourierCoeff F S ^ 2
      ≤ ∑ S with ¬S ⊆ J ∧ #S ≤ k, 3 ^ k * ((#(S \ J) : ℝ) * g S) := sum_le_sum fun S hS => by
        obtain ⟨hSJ, hSk⟩ := (mem_filter.1 hS).2
        have h1 : (1 : ℝ) ≤ #(S \ J) := Nat.one_le_cast.2 (card_pos.2 (sdiff_nonempty.2 hSJ))
        have h2 : (1 : ℝ) ≤ 3 ^ k * (1 / 3) ^ #S := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) hSk
        nlinarith [mul_le_mul h1 h2 zero_le_one (by positivity), sq_nonneg (fourierCoeff F S)]
    _ ≤ 3 ^ k * ∑ S, (#(S \ J) : ℝ) * g S := by
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = 3 ^ k * ∑ i with i ∉ J, ∑ S with i ∈ S, g S := by
        congr 1
        rw [← sum_comm' (s := univ) (t := fun S => S \ J) (t' := univ.filter (· ∉ J))
          (s' := fun i => univ.filter (i ∈ ·)) (f := fun S _ => g S) fun _ _ => by simp [and_comm]]
        simp [nsmul_eq_mul]
    _ ≤ 3 ^ k * ∑ i with i ∉ J, influence i F * √τ / 3 := by
        gcongr with i hi
        exact (sum_filter_mem_one_third_pow_mul_fourierCoeff_sq_le f i).trans <|
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (sqrt_le_sqrt (hJ i (mem_filter.1 hi).2)) (influence_nonneg i F)) zero_le_three
    _ ≤ 3 ^ k * ∑ i, influence i F * √τ / 3 := by
        gcongr
        · exact fun i _ _ => div_nonneg (mul_nonneg (influence_nonneg i F) (sqrt_nonneg τ))
            zero_le_three
        · exact filter_subset _ _
    _ = 3 ^ k / 3 * √τ * totalInfluence F := by
        simp only [← sum_div, ← sum_mul, totalInfluence]
        ring

/-- **Concentration on the influential coordinates and high degree, with the book's threshold**
[O'Donnell, Theorem 9.28][ODonnell2014]: if a Boolean function read as signs `F` has `I[F] ≤ K`,
`ε ≥ 0` and every coordinate outside `J` has influence at most `τ = ε² / (K² 9ᵏ)`, then the
Fourier weight outside `{S ⊆ J} ∪ {|S| > k}` is at most `ε / 3`. The book takes `K = I[F]` and `J`
the set of coordinates of influence at least `τ`, and states the bound `ε`. -/
theorem sum_filter_not_subset_and_card_le_fourierCoeff_sq_le_of_totalInfluence_le
    (f : (ι → Bool) → Bool) {K ε : ℝ} (hε : 0 ≤ ε)
    (hI : totalInfluence (fun x => signVal (f x)) ≤ K) (k : ℕ) {J : Finset ι}
    (hJ : ∀ i ∉ J, influence i (fun x => signVal (f x)) ≤ ε ^ 2 / (K ^ 2 * 9 ^ k)) :
    ∑ S with ¬S ⊆ J ∧ #S ≤ k, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε / 3 := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hK0 : 0 ≤ K := (totalInfluence_nonneg F).trans hI
  have h9 : (9 : ℝ) ^ k = (3 ^ k) ^ 2 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  refine (sum_filter_not_subset_and_card_le_fourierCoeff_sq_le f hJ k).trans ?_
  rw [h9, sqrt_div (sq_nonneg _), sqrt_mul (sq_nonneg _), sqrt_sq hε, sqrt_sq hK0,
    sqrt_sq (by positivity)]
  rcases hK0.eq_or_lt with rfl | hK
  · simpa using div_nonneg hε zero_le_three
  · rw [show 3 ^ k / 3 * (ε / (K * 3 ^ k)) * totalInfluence F = ε / 3 * (totalInfluence F / K) by
      field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hK).2 hI)

/-- The sets outside `{S ⊆ J : |S| ≤ k}` are those of size at most `k` that are not subsets of `J`
and those of size more than `k`. -/
private theorem sum_filter_not_subset_or_lt_card (c : Finset ι → ℝ) (J : Finset ι) (k : ℕ) :
    ∑ S with ¬S ⊆ J ∨ k < #S, c S = ∑ S with ¬S ⊆ J ∧ #S ≤ k, c S + ∑ S with k < #S, c S := by
  rw [← sum_filter_add_sum_filter_not _ (fun S => #S ≤ k), filter_filter, filter_filter]
  congr 1 <;> exact sum_congr (filter_congr fun _ _ => by grind) fun _ _ => rfl

/-- The weight outside the subsets of `J` is at most the weight outside `{S ⊆ J : |S| ≤ k}`. -/
private theorem sum_filter_not_subset_le_sum_filter_not_subset_or_lt_card {c : Finset ι → ℝ}
    (hc : ∀ S, 0 ≤ c S) (J : Finset ι) (k : ℕ) :
    ∑ S with ¬S ⊆ J, c S ≤ ∑ S with ¬S ⊆ J ∨ k < #S, c S :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ h => Or.inl h)
    fun S _ _ => hc S

/-- **The Fourier weight outside the influential coordinates**: if every coordinate outside `J`
has influence at most `τ` on a Boolean function read as signs `F`, then for every `A > 1`,
`∑_{S ⊄ J} F̂(S) ^ 2 ≤ log 3 / log A · I[F] + A / 3 · √τ · I[F]`, adapting the proof of
[O'Donnell, Theorem 9.28][ODonnell2014]: with `3ᵏ ≤ A < 3ᵏ⁺¹`, the sets of size at most `k`
carry at most `A / 3 · √τ · I[F]` of this weight
(`BitString.sum_filter_not_subset_and_card_le_fourierCoeff_sq_le`), and the larger ones at most
`I[F] / (k + 1) ≤ log 3 / log A · I[F]`. -/
theorem sum_filter_not_subset_fourierCoeff_sq_le (f : (ι → Bool) → Bool) {J : Finset ι} {τ : ℝ}
    (hJ : ∀ i ∉ J, influence i (fun x => signVal (f x)) ≤ τ) {A : ℝ} (hA : 1 < A) :
    ∑ S with ¬S ⊆ J, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤
      log 3 / log A * totalInfluence (fun x => signVal (f x)) +
        A / 3 * √τ * totalInfluence (fun x => signVal (f x)) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  have hlogA : 0 < log A := log_pos hA
  set k := ⌊log A / log 3⌋₊
  have hk : (3 : ℝ) ^ k ≤ A := by
    have := Nat.floor_le (div_nonneg hlogA.le hlog3.le)
    real_log [this]
  have hhigh : ∑ S with k < #S, fourierCoeff F S ^ 2 ≤ log 3 / log A * totalInfluence F :=
    sum_fourierCoeff_sq_le_of_totalInfluence_le le_rfl <| by
      have h1 : 1 ≤ log 3 / log A * (k + 1) := by
        have := (div_lt_iff₀ hlog3).1 (Nat.lt_floor_add_one (log A / log 3))
        rw [div_mul_eq_mul_div, le_div_iff₀ hlogA, one_mul, mul_comm]
        exact this.le
      nlinarith [totalInfluence_nonneg F]
  have hsub := (sum_filter_not_subset_le_sum_filter_not_subset_or_lt_card
    (c := fun S => fourierCoeff F S ^ 2) (fun _ => sq_nonneg _) J k).trans_eq
    (sum_filter_not_subset_or_lt_card _ J k)
  have hI : 0 ≤ totalInfluence F := totalInfluence_nonneg F
  have hlow := (sum_filter_not_subset_and_card_le_fourierCoeff_sq_le f hJ k).trans
    (by gcongr : 3 ^ k / 3 * √τ * totalInfluence F ≤ A / 3 * √τ * totalInfluence F)
  linarith

/-! ### Concentration on the influential coordinates of low degree -/

/-- **Concentration on the influential coordinates of low degree** [O'Donnell, Theorem 9.28]
[ODonnell2014]: if a Boolean function read as signs `F` has `I[F] ≤ K` and its Fourier spectrum is
`ε`-concentrated on degree up to `k`, then, for any `J` containing every coordinate of influence
more than `τ = ε² / (K² 9ᵏ)`, the spectrum is `2ε`-concentrated on `{S ⊆ J : |S| ≤ k}`. The book
takes `K = I[F]` and `J` the set of coordinates of influence at least `τ`. -/
theorem sum_filter_not_subset_or_lt_card_fourierCoeff_sq_le (f : (ι → Bool) → Bool) {K ε : ℝ}
    (hI : totalInfluence (fun x => signVal (f x)) ≤ K) (k : ℕ) {J : Finset ι}
    (hJ : ∀ i ∉ J, influence i (fun x => signVal (f x)) ≤ ε ^ 2 / (K ^ 2 * 9 ^ k))
    (hk : ∑ S with k < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε) :
    ∑ S with ¬S ⊆ J ∨ k < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ 2 * ε := by
  have hε : 0 ≤ ε := (sum_nonneg fun _ _ => sq_nonneg _).trans hk
  rw [sum_filter_not_subset_or_lt_card]
  linarith [sum_filter_not_subset_and_card_le_fourierCoeff_sq_le_of_totalInfluence_le f hε hI k hJ]

/-- **A junta from low-degree concentration** [O'Donnell, Theorem 9.28][ODonnell2014]: if a
Boolean function read as signs `F` has `I[F] ≤ K` and its Fourier spectrum is `ε`-concentrated on
degree up to `k`, then `f` is at relative Hamming distance at most `ε` from a Boolean function of
the coordinates of any `J` containing every coordinate of influence more than
`τ = ε² / (K² 9ᵏ)`. -/
theorem exists_dependsOn_hammingDist_div_le_of_sum_lt_card_fourierCoeff_sq_le
    (f : (ι → Bool) → Bool) {K ε : ℝ} (hI : totalInfluence (fun x => signVal (f x)) ≤ K) (k : ℕ)
    {J : Finset ι}
    (hJ : ∀ i ∉ J, influence i (fun x => signVal (f x)) ≤ ε ^ 2 / (K ^ 2 * 9 ^ k))
    (hk : ∑ S with k < #S, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε) :
    ∃ g : (ι → Bool) → Bool, DependsOn g (J : Set ι) ∧
      (hammingDist f g : ℝ) / 2 ^ Fintype.card ι ≤ ε := by
  obtain ⟨g, hg, hfg⟩ :=
    exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq f J
  have hsub := sum_filter_not_subset_le_sum_filter_not_subset_or_lt_card
    (c := fun S => fourierCoeff (fun x => signVal (f x)) S ^ 2) (fun _ => sq_nonneg _) J k
  exact ⟨g, hg, by linarith [sum_filter_not_subset_or_lt_card_fourierCoeff_sq_le f hI k hJ hk]⟩

/-! ### Friedgut's junta theorem -/

/-- **Few coordinates carry the Fourier weight**: if a Boolean function read as signs
`F` has total influence at most `K`, then for every `ε > 0` there is a set `J` of at most
`4 K ^ 3 / (9 ε ^ 2) · 81 ^ (K / ε)` coordinates with `∑_{S ⊄ J} F̂(S) ^ 2 ≤ ε`, adapting the
proof of [O'Donnell, Theorem 9.28][ODonnell2014]. Together with the bound on the weight above
degree `K / ε` (`BitString.sum_fourierCoeff_sq_le_of_totalInfluence_le`) this is the spectral form
of Friedgut's junta theorem [O'Donnell, Section 9.6][ODonnell2014]. -/
theorem exists_sum_filter_not_subset_fourierCoeff_sq_le_of_totalInfluence_le
    (f : (ι → Bool) → Bool) {K ε : ℝ} (hε : 0 < ε)
    (hK : totalInfluence (fun x => signVal (f x)) ≤ K) :
    ∃ J : Finset ι, (#J : ℝ) ≤ 4 * K ^ 3 / (9 * ε ^ 2) * 81 ^ (K / ε) ∧
      ∑ S with ¬S ⊆ J, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  rcases ((totalInfluence_nonneg F).trans hK).eq_or_lt with hK0 | hK0
  · have hI0 : totalInfluence F = 0 := le_antisymm (hK0 ▸ hK) (totalInfluence_nonneg F)
    refine ⟨∅, by simp [← hK0], (sum_filter_not_subset_fourierCoeff_sq_le f (J := ∅) (τ := 1)
      (fun i _ => influence_signVal_le_one f i) (A := 3) (by norm_num)).trans
      (by simp [show totalInfluence (fun x => signVal (f x)) = 0 from hI0, hε.le])⟩
  set A : ℝ := 9 ^ (K / ε)
  set s : ℝ := 3 * ε / (2 * K * A)
  set J : Finset ι := {i | s ^ 2 ≤ influence i F}
  have hA : 1 < A := one_lt_rpow (by norm_num) (div_pos hK0 hε)
  refine ⟨J, (card_filter_le_influence_le_div_of_totalInfluence_le F (by positivity) hK).trans_eq
    (by real_log [s, A]), ?_⟩
  have h := sum_filter_not_subset_fourierCoeff_sq_le f (J := J) (τ := s ^ 2)
    (fun i hi => (not_le.1 fun h => hi (mem_filter.2 ⟨mem_univ i, h⟩)).le) hA
  have h1 : log 3 / log A = ε / (2 * K) := by real_log [A]
  have h2 : A / 3 * √(s ^ 2) = ε / (2 * K) := by real_log [s]
  rw [h1, h2] at h
  have h3 : ε / (2 * K) * totalInfluence F ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq (by field_simp)
  linarith

/-- **Friedgut's junta theorem**: if a Boolean function read as signs `F` has total influence at
most `K`, then for every `ε > 0` it is at relative Hamming distance at most `ε` from a Boolean
function of at most `4 K ^ 3 / (9 ε ^ 2) · 81 ^ (K / ε)` coordinates [Friedgut1998]
[O'Donnell, Section 9.6][ODonnell2014]. -/
theorem exists_dependsOn_hammingDist_div_le_of_totalInfluence_le (f : (ι → Bool) → Bool)
    {K ε : ℝ} (hε : 0 < ε) (hK : totalInfluence (fun x => signVal (f x)) ≤ K) :
    ∃ (J : Finset ι) (g : (ι → Bool) → Bool),
      (#J : ℝ) ≤ 4 * K ^ 3 / (9 * ε ^ 2) * 81 ^ (K / ε) ∧ DependsOn g (J : Set ι) ∧
        (hammingDist f g : ℝ) / 2 ^ Fintype.card ι ≤ ε := by
  obtain ⟨J, hJ, hw⟩ := exists_sum_filter_not_subset_fourierCoeff_sq_le_of_totalInfluence_le f hε hK
  obtain ⟨g, hg, hfg⟩ :=
    exists_dependsOn_two_mul_hammingDist_div_le_sum_not_subset_fourierCoeff_sq f J
  have : (0 : ℝ) ≤ (hammingDist f g : ℝ) / 2 ^ Fintype.card ι := by positivity
  exact ⟨J, g, hJ, hg, by linarith⟩

/-- **Friedgut's junta theorem, exponential form**: if a Boolean function read as signs `F` has
total influence at most `K`, then for every `0 < ε ≤ 1` it is at relative Hamming distance at most
`ε` from a Boolean function of at most `3 · 2 ^ (8 K / ε)` coordinates [Friedgut1998]
[O'Donnell, Section 9.6][ODonnell2014]. -/
theorem exists_card_le_three_mul_two_rpow_dependsOn_hammingDist_div_le (f : (ι → Bool) → Bool)
    {K ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : totalInfluence (fun x => signVal (f x)) ≤ K) :
    ∃ (J : Finset ι) (g : (ι → Bool) → Bool),
      (#J : ℝ) ≤ 3 * 2 ^ (8 * K / ε) ∧ DependsOn g (J : Set ι) ∧
        (hammingDist f g : ℝ) / 2 ^ Fintype.card ι ≤ ε := by
  obtain ⟨J, g, hJ, hg, hfg⟩ := exists_dependsOn_hammingDist_div_le_of_totalInfluence_le f hε hK
  refine ⟨J, g, hJ.trans ?_, hg, hfg⟩
  have hK0 : 0 ≤ K := (totalInfluence_nonneg _).trans hK
  have hx : 0 ≤ K / ε := div_nonneg hK0 hε.le
  have h1 : K ^ 3 / ε ^ 2 ≤ 6 * exp (K / ε) := by
    have hfac := pow_div_factorial_le_exp (K / ε) hx 3
    have hxe : K ^ 3 / ε ^ 2 = (K / ε) ^ 3 * ε := by field_simp
    norm_num [Nat.factorial] at hfac
    nlinarith [mul_le_of_le_one_right (pow_nonneg hx 3) hε1]
  have h2 : exp (K / ε) * 81 ^ (K / ε) ≤ 2 ^ (8 * K / ε) := by
    rw [← exp_one_rpow, ← mul_rpow (exp_pos 1).le (by norm_num), mul_div_assoc,
      rpow_mul zero_le_two]
    exact rpow_le_rpow (by positivity)
      (by linarith [exp_one_lt_d9, show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num]) hx
  have hmul : 4 * K ^ 3 / (9 * ε ^ 2) * 81 ^ (K / ε) = 4 / 9 * (K ^ 3 / ε ^ 2 * 81 ^ (K / ε)) := by
    ring
  nlinarith [mul_le_mul_of_nonneg_right h1 (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 81) (K / ε)),
    exp_pos (K / ε)]

end Cslib.BitString
