/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fintype.Pi
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.UniformBridge

/-!
# Hoeffding's inequality for random bit strings

Fix real weights `a : ι → ℝ` with `0 < ∑ i, a i ^ 2`. For all but a
`2 exp (-2 t² / ∑ i, a i ^ 2)` fraction of the bit strings `x : ι → Bool`, the centred weighted
sum `∑ i, a i * (x i - 1 / 2)` has absolute value less than `t`
(`card_filter_le_abs_sum_mul_sub_half_le`). This is Hoeffding's inequality for a weighted sum of
independent unbiased bits, in counting form. With the weights `±1` on a nonempty finite set `R`
and `0` elsewhere, it bounds the binomial tail: for all but a `2 exp (-2 t² / |R|)` fraction of
the strings, the number of true coordinates of `x` in `R` is within `t` of `|R| / 2`
(`card_filter_le_abs_card_filter_sub_half_le`). Read with the signs `signVal b = 1 - 2 b`, it
bounds a weighted sum of uniform random signs: `|∑ i, a i * signVal (x i)| ≥ t` on at most a
`2 exp (-t² / (2 ∑ i, a i ^ 2))` fraction of the strings
(`card_filter_le_abs_sum_mul_signVal_le`).

The tail bounds are McDiarmid's inequality (`Cslib.Probability.HasBoundedDifferences`) for the
sum of the coordinate scores `a i * (x i - 1 / 2)`, each varying by at most `|a i|` and of mean
`0` under independent uniform bits; the probability of an event under uniform bits is its
fraction of all strings. The exact exponential moment is recorded separately: the sum over all
strings of `exp (s ∑ i, a i (x i - 1 / 2))` factors over the coordinates, and equals
`2 ^ |ι| ∏ i, cosh (s a i / 2)` (`sum_exp_mul_sum_mul_sub_half`).

## Main results

* `Cslib.BitString.sum_exp_mul_sum_mul_sub_half`: the weighted exponential moment.
* `Cslib.BitString.card_filter_expect_add_le_le`: McDiarmid's inequality for functions of random bit
  strings with bounded differences, in counting form.
* `Cslib.BitString.card_filter_le_sum_mul_sub_half_le`: the weighted one-sided tail bound.
* `Cslib.BitString.card_filter_le_abs_sum_mul_sub_half_le` and
  `Cslib.BitString.card_filter_le_abs_sum_mul_sub_half_le_of_abs_le`: Hoeffding's inequality for
  weighted bit sums, using their exact weights or coordinate-wise bounds.
* `Cslib.BitString.card_filter_le_abs_sum_mul_signVal_le`: Hoeffding's inequality for weighted
  sums of signs.
* `Cslib.BitString.sum_exp_mul_card_filter_sub_half`: the exponential moment of a bit count.
* `Cslib.BitString.card_filter_le_card_filter_sub_half_le`: the one-sided tail bound for a bit
  count.
* `Cslib.BitString.card_filter_add_le_card_agree_le`: Hoeffding's inequality for agreement with a
  fixed Boolean function.
* `Cslib.BitString.card_filter_le_abs_card_filter_sub_half_le`: Hoeffding's inequality for a bit
  count.

## References

* [N. Alon, J. H. Spencer, *The Probabilistic Method*, Theorem A.1.1][AlonSpencer2016]
* [W. Hoeffding, *Probability inequalities for sums of bounded random
  variables*][Hoeffding1963]
* [C. McDiarmid, *On the method of bounded differences*][McDiarmid1989], Lemma 1.2
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The weighted exponential moment.** Summed over all bit strings `x`, the exponential of `s`
times the centred weighted sum `∑ i, a i * (x i - 1 / 2)` is `2 ^ |ι| ∏ i, cosh (s a i / 2)`. -/
theorem sum_exp_mul_sum_mul_sub_half (a : ι → ℝ) (s : ℝ) :
    ∑ x : ι → Bool, exp (s * ∑ i, a i * (((x i).toNat : ℝ) - 1 / 2)) =
      2 ^ Fintype.card ι * ∏ i, cosh (s * a i / 2) := by
  simp_rw [mul_sum, exp_sum]
  rw [← Fintype.prod_sum (fun i (c : Bool) => exp (s * (a i * ((c.toNat : ℝ) - 1 / 2)))),
    ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
      cosh_eq]
    ring_nf

/-- **McDiarmid's inequality for random bit strings**, in counting form: if `f` has bounded
differences `c` with `0 < ∑ i, c i ^ 2`, at most an `exp (-2 t² / ∑ i, c i ^ 2)` fraction of the
bit strings `x` have `f x ≥ 𝔼 y, f y + t`. This is `HasBoundedDifferences.pi_ge_mean_add` for
independent uniform bits, bridged through `Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le`.
-/
theorem card_filter_expect_add_le_le {f : (ι → Bool) → ℝ} {c : ι → ℝ}
    (hf : Probability.HasBoundedDifferences (α := fun _ : ι => Bool) f c)
    (hc : 0 < ∑ i, c i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (#{x : ι → Bool | (𝔼 y, f y) + t ≤ f x} : ℝ) ≤
      2 ^ Fintype.card ι * exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  simpa only [Probability.PMF.sum_pi_uniformOfFintype_toReal_mul, neg_mul, neg_div,
    Fintype.card_bool, Nat.cast_ofNat] using
    Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le _
      (hf.pi_ge_mean_add (fun _ => Probability.PMF.uniformOfFintype Bool) hc ht)

/-- The centred weighted bit sum has bounded differences `|a i|`. -/
private theorem hasBoundedDifferences_sum_mul_sub_half (a : ι → ℝ) :
    Probability.HasBoundedDifferences
      (fun x : ι → Bool => ∑ i, a i * (((x i).toNat : ℝ) - 1 / 2)) fun i => |a i| :=
  Probability.hasBoundedDifferences_sum (α := fun _ => Bool)
    (score := fun i c => a i * ((c.toNat : ℝ) - 1 / 2)) (c := fun i => |a i|) fun i c d => by
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by cases c <;> cases d <;> norm_num)

/-- The centred weighted bit sum has mean `0` under independent uniform bits. -/
private theorem sum_pi_uniform_mul_sum_mul_sub_half (a : ι → ℝ) :
    ∑ y : ι → Bool,
      ((Probability.PMF.pi fun _ : ι => Probability.PMF.uniformOfFintype Bool) y).toReal *
        ∑ i, a i * (((y i).toNat : ℝ) - 1 / 2) = 0 := by
  rw [Probability.PMF.sum_pi_mul_sum (score := fun i (c : Bool) => a i * ((c.toNat : ℝ) - 1 / 2))]
  exact sum_eq_zero fun i _ => by
    norm_num [Fintype.sum_bool, Probability.PMF.uniformOfFintype_apply]

/-- **The weighted one-sided tail bound.** For weights `a` with `0 < ∑ i, a i ^ 2`, at most an
`exp (-2 t² / ∑ i, a i ^ 2)` fraction of the bit strings `x` have centred weighted sum
`∑ i, a i * (x i - 1 / 2)` at least `t`. This is McDiarmid's inequality
`HasBoundedDifferences.pi_ge_mean_add` for independent uniform bits. -/
theorem card_filter_le_sum_mul_sub_half_le (a : ι → ℝ) (ha : 0 < ∑ i, a i ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (#{x : ι → Bool | t ≤ ∑ i, a i * (((x i).toNat : ℝ) - 1 / 2)} : ℝ) ≤
      2 ^ Fintype.card ι * exp (-(2 * t ^ 2 / ∑ i, a i ^ 2)) := by
  simpa only [sum_pi_uniform_mul_sum_mul_sub_half, zero_add, sq_abs, neg_mul, neg_div,
    Fintype.card_bool, Nat.cast_ofNat] using
    Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le _
      ((hasBoundedDifferences_sum_mul_sub_half a).pi_ge_mean_add
        (fun _ => Probability.PMF.uniformOfFintype Bool) (by simpa only [sq_abs] using ha) ht)

/-- The two-sided Hoeffding bound for a weighted bit sum, with upper bounds `c i` on the
absolute weights satisfying `0 < ∑ i, c i ^ 2`. -/
theorem card_filter_le_abs_sum_mul_sub_half_le_of_abs_le (a c : ι → ℝ)
    (hc : ∀ i, |a i| ≤ c i) (hc_pos : 0 < ∑ i, c i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (#{x : ι → Bool | t ≤ |∑ i, a i * (((x i).toNat : ℝ) - 1 / 2)|} : ℝ) ≤
      2 * 2 ^ Fintype.card ι * exp (-(2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  have hdiff : Probability.HasBoundedDifferences
      (fun x : ι → Bool => ∑ i, a i * (((x i).toNat : ℝ) - 1 / 2)) c :=
    fun x i b => (hasBoundedDifferences_sum_mul_sub_half a x i b).trans (hc i)
  simpa only [sum_pi_uniform_mul_sum_mul_sub_half, sub_zero, neg_mul, neg_div,
    Fintype.card_bool, Nat.cast_ofNat, ← mul_assoc, mul_comm ((2 : ℝ) ^ Fintype.card ι) 2] using
    Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le _
      (hdiff.pi_abs_sub_mean_ge (fun _ => Probability.PMF.uniformOfFintype Bool) hc_pos ht)

/-- **Hoeffding's inequality for weighted bit sums.** For weights `a` with `0 < ∑ i, a i ^ 2`, at
most a `2 exp (-2 t² / ∑ i, a i ^ 2)` fraction of the bit strings `x` have a centred weighted sum
`∑ i, a i * (x i - 1 / 2)` of absolute value at least `t`. This is
`HasBoundedDifferences.pi_abs_sub_mean_ge`. -/
theorem card_filter_le_abs_sum_mul_sub_half_le (a : ι → ℝ) (ha : 0 < ∑ i, a i ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (#{x : ι → Bool | t ≤ |∑ i, a i * (((x i).toNat : ℝ) - 1 / 2)|} : ℝ) ≤
      2 * 2 ^ Fintype.card ι * exp (-(2 * t ^ 2 / ∑ i, a i ^ 2)) := by
  simpa only [sq_abs] using
    card_filter_le_abs_sum_mul_sub_half_le_of_abs_le a (fun i => |a i|) (fun _ => le_rfl)
      (by simpa only [sq_abs] using ha) ht

/-- **Hoeffding's inequality for weighted sums of signs.** For weights `a` with `0 < ∑ i, a i ^ 2`,
at most a `2 exp (-t² / (2 ∑ i, a i ^ 2))` fraction of the bit strings `x` have a weighted sign sum
`∑ i, a i * signVal (x i)` of absolute value at least `t`. Since `signVal b = -2 (b - 1 / 2)`,
this is `card_filter_le_abs_sum_mul_sub_half_le` for the weights `-2 a i`. -/
theorem card_filter_le_abs_sum_mul_signVal_le (a : ι → ℝ) (ha : 0 < ∑ i, a i ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (#{x : ι → Bool | t ≤ |∑ i, a i * signVal (x i)|} : ℝ) ≤
      2 * 2 ^ Fintype.card ι * exp (-(t ^ 2 / (2 * ∑ i, a i ^ 2))) := by
  have hsum (x : ι → Bool) :
      ∑ i, -2 * a i * (((x i).toNat : ℝ) - 1 / 2) = ∑ i, a i * signVal (x i) :=
    sum_congr rfl fun i _ => by cases x i <;> norm_num <;> ring
  have hsq : ∑ i, (-2 * a i) ^ 2 = 2 * (2 * ∑ i, a i ^ 2) := by
    simp only [mul_pow, ← mul_sum]
    ring
  simpa only [hsum, hsq, mul_div_mul_left _ _ (two_ne_zero' ℝ)] using
    card_filter_le_abs_sum_mul_sub_half_le (fun i => -2 * a i) (hsq ▸ by positivity) ht

/-- The signed indicator weights of `R`: `1` (if `c = true`) or `-1` (if `c = false`) on `R`, and
`0` elsewhere. -/
private def signedIndicator (R : Finset ι) (c : Bool) (i : ι) : ℝ :=
  if i ∈ R then (if c then 1 else -1) else 0

/-- The signed indicator weights turn the centred weighted sum into the deviation of
`#{i ∈ R | x i = c}` from `|R| / 2`. -/
private theorem card_filter_sub_half_eq_sum (R : Finset ι) (c : Bool) (x : ι → Bool) :
    (#{i ∈ R | x i = c} : ℝ) - #R / 2 =
      ∑ i, signedIndicator R c i * (((x i).toNat : ℝ) - 1 / 2) := by
  simp only [signedIndicator, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← sum_boole]
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by cases c <;> cases x i <;> norm_num

private theorem sum_sq_signed_indicator (R : Finset ι) (c : Bool) :
    ∑ i, signedIndicator R c i ^ 2 = #R := by
  cases c <;> simp [signedIndicator, ite_pow]

/-- **The exponential moment.** Summed over all bit strings `x`, the exponential of `s` times the
deviation of `#{i ∈ R | x i = c}` from `|R| / 2` is `2 ^ |ι| cosh (s / 2) ^ |R|`. -/
theorem sum_exp_mul_card_filter_sub_half (R : Finset ι) (c : Bool) (s : ℝ) :
    ∑ x : ι → Bool, exp (s * ((#{i ∈ R | x i = c} : ℝ) - #R / 2)) =
      2 ^ Fintype.card ι * cosh (s / 2) ^ #R := by
  simp_rw [card_filter_sub_half_eq_sum R c]
  rw [sum_exp_mul_sum_mul_sub_half, ← prod_const, ← univ_inter R, ← prod_ite_mem]
  exact congrArg _ (prod_congr rfl fun i _ => by
    cases c <;> by_cases hi : i ∈ R <;> simp [signedIndicator, hi, neg_div])

/-- **The one-sided tail bound.** For a nonempty set `R`, at most an `exp (-2 t² / |R|)` fraction
of the bit strings `x` have at least `|R| / 2 + t` coordinates in `R` equal to `c`. -/
theorem card_filter_le_card_filter_sub_half_le (R : Finset ι) (hR : R.Nonempty) (c : Bool)
    {t : ℝ} (ht : 0 ≤ t) :
    (#{x : ι → Bool | t ≤ (#{i ∈ R | x i = c} : ℝ) - #R / 2} : ℝ) ≤
      2 ^ Fintype.card ι * exp (-(2 * t ^ 2 / #R)) := by
  simpa only [← card_filter_sub_half_eq_sum R c, sum_sq_signed_indicator R c] using
    card_filter_le_sum_mul_sub_half_le (signedIndicator R c)
      (sum_sq_signed_indicator R c ▸ Nat.cast_pos.mpr hR.card_pos) ht

/-- **Hoeffding's inequality.** For a nonempty set `R`, at most a `2 exp (-2 t² / |R|)` fraction of
the bit strings `x` have a number of true coordinates in `R` that differs from `|R| / 2` by at
least `t`. -/
theorem card_filter_le_abs_card_filter_sub_half_le (R : Finset ι) (hR : R.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) :
    (#{x : ι → Bool | t ≤ |(#{i ∈ R | x i = true} : ℝ) - #R / 2|} : ℝ) ≤
      2 * 2 ^ Fintype.card ι * exp (-(2 * t ^ 2 / #R)) := by
  simpa only [← card_filter_sub_half_eq_sum R true, sum_sq_signed_indicator R true] using
    card_filter_le_abs_sum_mul_sub_half_le (signedIndicator R true)
      (sum_sq_signed_indicator R true ▸ Nat.cast_pos.mpr hR.card_pos) ht

/-- **Agreement with a random Boolean function concentrates.** For a fixed `g : ι → Bool` on a
nonempty finite domain `ι` and `t ≥ 0`, at most an `exp (-2 t² / |ι|)` fraction of the functions
`f : ι → Bool` agree with `g` on at least `|ι| / 2 + t` inputs. The agreement count is that of the
false coordinates of `f xor g`, a uniformly random bit string of length `|ι|`, so this is
Hoeffding's inequality (`card_filter_le_card_filter_sub_half_le`). -/
theorem card_filter_add_le_card_agree_le [Nonempty ι] (g : ι → Bool) {t : ℝ} (ht : 0 ≤ t) :
    (#{f : ι → Bool | (Fintype.card ι : ℝ) / 2 + t ≤ #{x | g x = f x}} : ℝ) ≤
      2 ^ Fintype.card ι * exp (-(2 * t ^ 2 / Fintype.card ι)) := by
  have hsum (f : ι → Bool) :
      (#{x | g x = f x} : ℝ) - (Fintype.card ι : ℝ) / 2 =
        ∑ x, -signVal (g x) * (((f x).toNat : ℝ) - 1 / 2) := by
    rw [← sum_boole, ← card_univ, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by cases g x <;> cases f x <;> norm_num
  have hsq : ∑ x : ι, (-signVal (g x)) ^ 2 = Fintype.card ι := by
    simp [sq, signVal_mul_self]
  simpa only [← hsum, le_sub_iff_add_le', hsq] using
    card_filter_le_sum_mul_sub_half_le (fun x => -signVal (g x))
      (hsq ▸ Nat.cast_pos.mpr Fintype.card_pos) ht

end Cslib.BitString
