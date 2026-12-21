/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.ReadOnceBias
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Crypto.Primitives.PRG.Deterministic

/-!
# A small-bias distribution that space-bounded automata distinguish

The uniform distribution on the words of `n` bits whose weight is divisible by three
(`Cslib.Crypto.PRG.modThreeWords`), presented as the output of the generator
`Cslib.Crypto.PRG.modThreeGenerator` whose seed is such a word, has exponentially small bias but
is distinguished from uniform by a read-once automaton with three states. This is
[Goldreich, Exercise 8.39][Goldreich2007DraftR4]: there exist `exp(-Ω(n))`-bias distributions on
`{0,1}^n` that are not `(2, 0.666)`-pseudorandom in the sense of Definition 8.20. It contrasts with
Exercise 8.38, by which space-bounded pseudorandomness does imply small bias
(`Cslib.Crypto.PRG.Generator.Secure.isSmallBias`).

**Bias.** The character `χ_S` summed against `z ^ weight x` over the cube factors coordinatewise
into `(1 - z) ^ |S| (1 + z) ^ (n - |S|)` (`Cslib.BitString.sum_chi_mul_pow_weight`). Averaging this
over the cube roots of unity `1, ω, ω²` filters the words whose weight is divisible by three. For
nonempty `S` the term of `1` vanishes, and `|1 - ω| = √3`, `|1 + ω| = 1`, so three times the sum of
`χ_S` over these words has absolute value at most `2 √3 ^ |S|`. For `S = ∅` the same identity counts
the words: `3 |A| = 2 ^ n ± 2` up to an error of absolute value at most `2`. Hence
`|bias S| (2 ^ n - 2) ≤ 2 √3 ^ |S|` (`Cslib.Crypto.PRG.abs_bias_modThreeGenerator_mul_le`), and
the distribution is `4 (√3 / 2) ^ n`-biased for every `n`
(`Cslib.Crypto.PRG.isSmallBias_modThreeGenerator`), with `√3 / 2 < 1`.

**Distinguisher.** Counting the ones modulo three is a read-once program with three states
(`Cslib.Crypto.PRG.isReadOnceTest_countMod`), so the test `Cslib.Crypto.PRG.modThreeTest` is
computed by an automaton of space `2`, with at most `2 ^ 2` states per layer as in Definition
8.20. It accepts every generated word, and a uniform word with probability at most
`1/3 + 2/(3 · 2 ^ n)`; its distinguishing gap is at least `2/3 - 2/(3 · 2 ^ n)`
(`Cslib.Crypto.PRG.two_div_three_sub_le_advantage_modThreeTest`), which exceeds `0.666` for
`n ≥ 10` (`Cslib.Crypto.PRG.not_secure_modThreeGenerator`).

**Source mapping.** Goldreich states the exercise for distributions on `{0,1}^n`; here the
distribution is the output distribution of a generator whose seed set is the set of words itself,
as `Cslib.Crypto.PRG.Generator.Secure` and `Cslib.BitString.IsSmallBias` are stated for output
distributions. Definition 8.20 calls an ensemble `(s, ε)`-pseudorandom if every non-uniform
automaton of space `s` has distinguishing gap at most `ε`; `IsReadOnceTest (2 ^ s)` gives these
automata as read-once programs with `2 ^ s` states per layer and time-dependent transitions, and
`Generator.Secure` bounds the gap by `ε`. The source's bias (Eq. (8.18)) is
`2 |Pr[⊕_S = 1] - 1/2|`, the absolute value of `Cslib.BitString.bias`. The exercise asks for the
bias bound `exp(-Ω(n))`; it is proved with the explicit base `√3 / 2`, and the distinguisher works
for every `n ≥ 10`, so the ensemble fails Definition 8.20 at every such length.

## Main definitions

* `Cslib.Crypto.PRG.modThreeWords`: the words whose weight is divisible by three.
* `Cslib.Crypto.PRG.modThreeGenerator`: the uniform distribution on them, as a generator.
* `Cslib.Crypto.PRG.modThreeTest`: the test whether the weight is divisible by three.

## Main results

* `Cslib.BitString.sum_chi_mul_pow_weight`: the weight enumerator of a character.
* `Cslib.Crypto.PRG.abs_bias_modThreeGenerator_mul_le`: the bias bound at each set.
* `Cslib.Crypto.PRG.isSmallBias_modThreeGenerator`: the distribution is `4 (√3/2)^n`-biased.
* `Cslib.Crypto.PRG.isReadOnceTest_modThreeTest`: the test is a read-once test of width `2 ^ 2`.
* `Cslib.Crypto.PRG.two_div_three_sub_le_advantage_modThreeTest`: its distinguishing gap.
* `Cslib.Crypto.PRG.not_secure_modThreeGenerator`: the distribution is not
  `(2, 0.666)`-pseudorandom for `n ≥ 10`.
* `Cslib.Crypto.PRG.exists_isSmallBias_not_secure`: Exercise 8.39.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft of March 2007,
  Definition 8.20, Eq. (8.18), Exercises 8.38 and 8.39][Goldreich2007DraftR4]
-/

public section

namespace Cslib.BitString

open Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **The weight enumerator of a character**: summing the character `χ_S` against `z ^ weight x`
over the cube gives `(1 - z) ^ |S| (1 + z) ^ (n - |S|)`, one factor per coordinate. -/
theorem sum_chi_mul_pow_weight (S : Finset ι) (z : R) :
    ∑ x : ι → Bool, chi R S x * z ^ weight x =
      (1 - z) ^ #S * (1 + z) ^ (Fintype.card ι - #S) := by
  let g (i : ι) (b : Bool) : R := (if i ∈ S then (-1 : R) ^ b.toNat else 1) * z ^ b.toNat
  rw [show ∑ x : ι → Bool, chi R S x * z ^ weight x = ∑ x, ∏ i, g i (x i) from
      sum_congr rfl fun x _ => by
        simp only [g, chi, prod_mul_distrib, Fintype.prod_ite_mem, prod_pow_eq_pow_sum,
          weight_eq_sum_toNat],
    ← Fintype.prod_sum]
  simp only [show ∀ i, ∑ b, g i b = if i ∈ S then 1 - z else 1 + z from fun i => by
      split_ifs with hi <;> simp [g, hi] <;> ring,
    prod_ite, prod_const, filter_univ_mem, filter_not, ← compl_eq_univ_sdiff, card_compl]

end Cslib.BitString

namespace Cslib.Crypto.PRG

open Cslib.BitString Finset
open scoped NNReal

/-- The words of `n` bits whose weight, the number of ones, is divisible by three. -/
@[expose] def modThreeWords (n : ℕ) : Finset (Fin n → Bool) :=
  {x | weight x % 3 = 0}

theorem mem_modThreeWords {n : ℕ} {x : Fin n → Bool} : x ∈ modThreeWords n ↔ weight x % 3 = 0 := by
  simp [modThreeWords]

instance (n : ℕ) : Nonempty (modThreeWords n) :=
  ⟨⟨fun _ => false, mem_modThreeWords.2 (by simp [weight])⟩⟩

/-- The uniform distribution on the words of weight divisible by three, as a generator: its seed
is such a word and its output is the word itself
[Goldreich, Exercise 8.39][Goldreich2007DraftR4]. -/
@[expose] def modThreeGenerator (n : ℕ) : Generator (modThreeWords n) (Fin n → Bool) :=
  ⟨Subtype.val⟩

@[simp]
theorem modThreeGenerator_apply {n : ℕ} (x : modThreeWords n) : modThreeGenerator n x = x.val :=
  rfl

/-- The test whether the weight of a word is divisible by three. -/
noncomputable def modThreeTest (n : ℕ) : Adversary (Fin n → Bool) :=
  fun x => PMF.pure (decide (weight x % 3 = 0))

/-! ### The roots-of-unity filter -/

/-- The primitive cube root of unity `-1/2 + (√3/2) i`. -/
private noncomputable def cubeRoot : ℂ :=
  ⟨-1 / 2, √3 / 2⟩

private theorem sqrt_three_mul_self : √3 * √3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

private theorem cubeRoot_sq : cubeRoot ^ 2 = starRingEnd ℂ cubeRoot := by
  apply Complex.ext <;> simp only [cubeRoot, sq, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  · linear_combination (-1 / 4 : ℝ) * sqrt_three_mul_self
  · ring

private theorem one_add_cubeRoot_add_sq : 1 + cubeRoot + cubeRoot ^ 2 = 0 := by
  rw [cubeRoot_sq]
  exact Complex.ext (by simp [cubeRoot]; norm_num) (by simp [cubeRoot])

/-- `1 + ω ^ m + ω̄ ^ m` is `3` when `3` divides `m` and `0` otherwise. -/
private theorem one_add_cubeRoot_pow_add (m : ℕ) :
    1 + cubeRoot ^ m + (starRingEnd ℂ cubeRoot) ^ m = if m % 3 = 0 then 3 else 0 := by
  have h3 : cubeRoot ^ 3 = 1 := by linear_combination (cubeRoot - 1) * one_add_cubeRoot_add_sq
  rw [← cubeRoot_sq, ← pow_mul, mul_comm, pow_mul, pow_eq_pow_mod m h3]
  rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h | h <;> rw [h]
  · norm_num
  · simpa using one_add_cubeRoot_add_sq
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    linear_combination (cubeRoot ^ 2 - cubeRoot + 1) * one_add_cubeRoot_add_sq

private theorem norm_one_sub_cubeRoot : ‖1 - cubeRoot‖ = √3 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [cubeRoot, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination (1 / 4 : ℝ) * sqrt_three_mul_self

private theorem norm_one_add_cubeRoot : ‖1 + cubeRoot‖ = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  simp only [cubeRoot, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  linear_combination (1 / 4 : ℝ) * sqrt_three_mul_self

/-- The roots-of-unity filter: three times the sum of a character over the words of weight
divisible by three deviates from `2 ^ n` (for `S = ∅`) or `0` (for `S ≠ ∅`) by at most
`2 √3 ^ |S|`. -/
private theorem norm_three_mul_sum_chi_sub_le (n : ℕ) (S : Finset (Fin n)) :
    ‖3 * ∑ x ∈ modThreeWords n, chi ℂ S x - (if S = ∅ then (2 : ℂ) ^ n else 0)‖ ≤
      2 * √3 ^ #S := by
  have h (z : ℂ) := Fintype.card_fin n ▸ sum_chi_mul_pow_weight (ι := Fin n) S z
  have hsum : 3 * ∑ x ∈ modThreeWords n, chi ℂ S x - (if S = ∅ then (2 : ℂ) ^ n else 0) =
      (1 - cubeRoot) ^ #S * (1 + cubeRoot) ^ (n - #S) +
        starRingEnd ℂ ((1 - cubeRoot) ^ #S * (1 + cubeRoot) ^ (n - #S)) := by
    have h0 : (1 - 1 : ℂ) ^ #S * (1 + 1) ^ (n - #S) = if S = ∅ then (2 : ℂ) ^ n else 0 :=
      S.eq_empty_or_nonempty.elim (fun h => by simp [h, one_add_one_eq_two])
        (fun h => by simp [h.ne_empty, zero_pow h.card_pos.ne'])
    rw [map_mul, map_pow, map_pow, map_sub, map_add, map_one, sub_eq_iff_eq_add', ← h0, ← h 1,
      ← h cubeRoot, ← h (starRingEnd ℂ cubeRoot), ← add_assoc, ← sum_add_distrib, ← sum_add_distrib,
      modThreeWords, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hfilt := one_add_cubeRoot_pow_add (weight x)
    simp only [one_pow]
    split_ifs at hfilt ⊢ <;> linear_combination -chi ℂ S x * hfilt
  exact (hsum ▸ norm_add_le _ _).trans_eq (by
    simp only [Complex.norm_conj, norm_mul, norm_pow, norm_one_sub_cubeRoot,
      norm_one_add_cubeRoot, one_pow, mul_one]
    ring)

/-- Three times the number of words of weight divisible by three is within `2` of `2 ^ n`. -/
theorem abs_three_mul_card_modThreeWords_sub_le (n : ℕ) :
    |3 * (#(modThreeWords n) : ℝ) - 2 ^ n| ≤ 2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa [chi_empty] using norm_three_mul_sum_chi_sub_le n ∅

/-! ### Small bias -/

/-- **The bias of the mod-3 distribution**: at every nonempty set `S` of coordinates,
`|bias S| (2 ^ n - 2) ≤ 2 √3 ^ |S|`. -/
theorem abs_bias_modThreeGenerator_mul_le (n : ℕ) {S : Finset (Fin n)} (hS : S.Nonempty) :
    |bias (modThreeGenerator n).outputDist S| * (2 ^ n - 2) ≤ 2 * √3 ^ #S := by
  have hA : (0 : ℝ) < #(modThreeWords n) :=
    Nat.cast_pos.2 (Fintype.card_coe _ ▸ Fintype.card_pos (α := modThreeWords n))
  have hbias : bias (modThreeGenerator n).outputDist S * #(modThreeWords n) =
      ∑ x ∈ modThreeWords n, chi ℝ S x := by
    rw [Generator.outputDist, bias_uniformOfFintype_map, Fintype.expect_eq_sum_div_card,
      Fintype.card_coe, div_mul_cancel₀ _ hA.ne']
    exact sum_coe_sort (modThreeWords n) (chi ℝ S)
  have hsum :
      |3 * (bias (modThreeGenerator n).outputDist S * #(modThreeWords n))| ≤ 2 * √3 ^ #S := by
    rw [hbias, ← Real.norm_eq_abs, ← Complex.norm_real]
    simpa [hS.ne_empty, chi] using norm_three_mul_sum_chi_sub_le n S
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hA] at hsum
  nlinarith [(abs_le.mp (abs_three_mul_card_modThreeWords_sub_le n)).1,
    abs_nonneg (bias (modThreeGenerator n).outputDist S)]

/-- `√3 / 2 < 1`: the bias bound `4 (√3 / 2) ^ n` decays exponentially. -/
theorem sqrt_three_div_two_lt_one : √3 / 2 < 1 := by
  nlinarith [Real.sqrt_nonneg 3, sqrt_three_mul_self]

/-- **The mod-3 distribution has exponentially small bias**: it is `4 (√3 / 2) ^ n`-biased for
every `n` [Goldreich, Exercise 8.39][Goldreich2007DraftR4]. -/
theorem isSmallBias_modThreeGenerator (n : ℕ) :
    IsSmallBias (4 * (√3 / 2) ^ n) (modThreeGenerator n).outputDist := by
  intro S hS
  have h3 : 1 ≤ √3 := by nlinarith [Real.sqrt_nonneg 3, sqrt_three_mul_self]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine (abs_bias_le_one _ _).trans ?_
    interval_cases n <;> simp only [pow_zero, pow_one, mul_one] <;> linarith
  · rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [abs_bias_modThreeGenerator_mul_le n hS,
      abs_nonneg (bias (modThreeGenerator n).outputDist S),
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn,
      pow_le_pow_right₀ h3 (by simpa using card_le_univ S)]

/-! ### The distinguisher -/

/-- The test whether the weight is divisible by three is a read-once test of width `2 ^ 2`: three
states count the ones modulo three. -/
theorem isReadOnceTest_modThreeTest (n : ℕ) : IsReadOnceTest (2 ^ 2) (modThreeTest n) :=
  isReadOnceTest_countMod (by norm_num) (by norm_num) univ 0

/-- **The gap of the mod-3 test**: it accepts every word of the distribution and a uniform word
with probability at most `1/3 + 2/(3 · 2 ^ n)`. -/
theorem two_div_three_sub_le_advantage_modThreeTest (n : ℕ) :
    2 / 3 - 2 / (3 * 2 ^ n) ≤ (modThreeGenerator n).advantage (modThreeTest n) := by
  rw [Generator.advantage]
  unfold modThreeTest
  rw [Generator.toReal_realExperiment_pure, Generator.toReal_idealExperiment_pure,
    filter_true_of_mem fun (z : modThreeWords n) _ => by simp [mem_modThreeWords.1 z.property],
    dens_univ, NNRat.cast_one, nnratCast_dens]
  refine le_trans ?_ (le_abs_self _)
  have hcard : 3 * (#{x : Fin n → Bool | decide (weight x % 3 = 0) = true} : ℝ) - 2 ^ n ≤ 2 := by
    simpa [modThreeWords] using (abs_le.mp (abs_three_mul_card_modThreeWords_sub_le n)).2
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linarith

/-- **The mod-3 distribution is not `(2, 0.666)`-pseudorandom** for `n ≥ 10`: a read-once
automaton with `2 ^ 2` states per layer distinguishes it from uniform with gap above `0.666`
[Goldreich, Exercise 8.39][Goldreich2007DraftR4]. -/
theorem not_secure_modThreeGenerator {n : ℕ} (hn : 10 ≤ n) :
    ¬ (modThreeGenerator n).Secure (IsReadOnceTest (2 ^ 2)) (666 / 1000) := by
  intro h
  have h1 := h _ (isReadOnceTest_modThreeTest n)
  have hpow : (2 : ℝ) ^ 10 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have h3 : (2 : ℝ) / (3 * 2 ^ n) ≤ 2 / (3 * 2 ^ 10) := by gcongr
  norm_num [NNReal.coe_div] at h1 h3
  linarith [two_div_three_sub_le_advantage_modThreeTest n]

/-- **Small bias does not imply space-bounded pseudorandomness** ([Goldreich, Exercise
8.39][Goldreich2007DraftR4]): for some `c < 1`, the uniform distributions on the words of weight
divisible by three are `4 c ^ n`-biased and, for every `n ≥ 10`, not `(2, 0.666)`-pseudorandom. -/
theorem exists_isSmallBias_not_secure :
    ∃ c : ℝ, c < 1 ∧ ∀ n, 10 ≤ n →
      IsSmallBias (4 * c ^ n) (modThreeGenerator n).outputDist ∧
        ¬ (modThreeGenerator n).Secure (IsReadOnceTest (2 ^ 2)) (666 / 1000) :=
  ⟨√3 / 2, sqrt_three_div_two_lt_one, fun n hn =>
    ⟨isSmallBias_modThreeGenerator n, not_secure_modThreeGenerator hn⟩⟩

end Cslib.Crypto.PRG
