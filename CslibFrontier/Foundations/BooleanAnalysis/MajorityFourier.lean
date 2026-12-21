/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The Fourier coefficients of majority

The majority of an odd number `n = 2 m + 1` of bits, read as signs, has Fourier coefficient `0` on
every set of even size, and on a set of odd size `k = 2 j + 1` the coefficient
`(-1) ^ j C(m, j) / C(2 m, 2 j) · C(2 m, m) / 4 ^ m`
(`BitString.fourierCoeff_signVal_majority_of_even`,
`BitString.fourierCoeff_signVal_majority_of_card_eq`) [O'Donnell, Theorem 5.19][ODonnell2014]. In
the book's notation this is `(-1) ^ ((k - 1) / 2) C((n - 1) / 2, (k - 1) / 2) / C(n - 1, k - 1) ·
2 / 2 ^ n · C(n - 1, (n - 1) / 2)`.

The even coefficients vanish because majority is odd (`BitString.isOdd_majority`): it has no ties
(`majority_eq_strictMajority` in `Data.BitString.Threshold`). For the odd ones, the derivative of
majority in a coordinate `i` is the indicator that the other `2 m` bits tie
(`BitString.derivative_signVal_majority`), so the coefficient on `S ∋ i` is the coefficient of that
indicator on `S \ {i}`. A function of the weight has the same coefficient on all sets of a given
size (`BitString.fourierCoeff_eq_of_card_eq`), so it suffices to sum the coefficients over all
`2 j`-subsets `T` of the other coordinates. At a string with `m` true and `m` false bits among the
other `2 m` coordinates, the characters of these sets sum to the coefficient of `X ^ (2 m - 2 j)` in
`(X - 1) ^ m (X + 1) ^ m = (X ^ 2 - 1) ^ m` by Vieta's formula, which is `(-1) ^ j C(m, j)`; such
strings have density `C(2 m, m) / 4 ^ m`
(`BitString.expect_ite_card_filter_eq` in `Data.BitString.AgreeExpect`). The book instead compares
two expansions of the noise operator applied to the tie indicator.

For an even number `2 m` of bits, ties are accepted by `majority`. Pairing each string with its
complement shows that the constant Fourier coefficient is `-C(2 m, m) / 4 ^ m`
(`BitString.fourierCoeff_signVal_majority_two_mul_empty`).

From the explicit formula, no coefficient exceeds the one on a singleton, `C(2 m, m) / 4 ^ m`,
since `C(m, j) ≤ C(2 m, 2 j)`, and up to size `m` the coefficients decrease in size, by the ratio
`|S| / (2 m - |S|)` from `|S|` to `|S| + 2`
(`BitString.fourierCoeff_signVal_majority_singleton`,
`BitString.abs_fourierCoeff_signVal_majority_le_singleton`,
`BitString.abs_fourierCoeff_signVal_majority_le_of_card_le`)
[O'Donnell, Exercise 5.21][ODonnell2014]. The exercise's asymptotic
`C(2 m, m) / 4 ^ m ∼ √(2 / (n π))` is, squared, the degree-one case `W^1[Maj_n] → 2 / π` of
`BitString.tendsto_levelWeight_signVal_majority`. The coefficients on sets `S`, `T` with
`|S| + |T| = n + 1` agree up to the sign `(-1) ^ ((n - 1) / 2)`, so `(n - k + 1) W^{n-k+1} = k W^k`
(`BitString.fourierCoeff_signVal_majority_of_card_add_card`,
`BitString.card_mul_levelWeight_signVal_majority`)
[O'Donnell, Corollary 5.20][ODonnell2014]. The weight `W^k` on each odd level `k` strictly
decreases as `n` grows (`BitString.levelWeight_signVal_majority_succ_lt`)
[O'Donnell, Corollary 5.21][ODonnell2014]. Hence the noise stability
`Stab_ρ[Maj_n] = ∑_k ρ ^ k W^k` strictly decreases from `n` to `n + 2` for `0 < ρ < 1`
(`BitString.noiseStability_signVal_majority_succ_lt`): the weight lost on the levels up to `n`
moves to the new top level `n + 2`, where `ρ ^ k` is smaller
[O'Donnell, Theorem 5.18][ODonnell2014]. The limits of the level weights and of the noise
stability (Theorems 5.22 and 2.45) and the bounds of Theorem 5.18 are in
`CslibFrontier.Foundations.BooleanAnalysis.MajorityStability`.

## Usage

Majority of `n = 2 m + 1` bits read as signs is `fun x => signVal (majority (2 * m + 1) x)` on
`Fin (2 * m + 1) → Bool`, the book's `Maj_n` with `true` read as `−1`; the statements write odd set
sizes as `2 * j + 1`. On a concrete set, discharge the size hypothesis of
`BitString.fourierCoeff_signVal_majority_of_card_eq` by `decide` or `simp` and evaluate the right
side with `norm_num [Nat.choose]`. Level weights are `levelWeight k f` from
`BooleanAnalysis.LevelWeight`, and `BitString.noiseStability_eq_sum_levelWeight` there turns noise
stability into a sum over levels. Import `BooleanAnalysis.TransitiveSymmetric` as well to use
`BitString.fourierCoeff_eq_of_card_eq`, which this module imports privately.

## Main results

* `Cslib.BitString.isOdd_majority`, `Cslib.BitString.derivative_signVal_majority`: majority of an
  odd number of bits is odd, and its derivative is the tie indicator.
* `Cslib.BitString.fourierCoeff_signVal_majority_of_even`,
  `Cslib.BitString.fourierCoeff_signVal_majority_of_card_eq`: the Fourier coefficients of majority.
* `Cslib.BitString.fourierCoeff_signVal_majority_two_mul_empty`: the constant coefficient for an
  even number of inputs, with ties accepted.
* `Cslib.BitString.fourierCoeff_signVal_majority_singleton`,
  `Cslib.BitString.abs_fourierCoeff_signVal_majority_le_singleton`,
  `Cslib.BitString.abs_fourierCoeff_signVal_majority_le_of_card_le`: the largest coefficients of
  majority are on singletons, and the odd coefficients decrease in size up to level `m + 2`.
* `Cslib.BitString.levelWeight_signVal_majority_of_odd`,
  `Cslib.BitString.levelWeight_signVal_majority_of_even`: the level weights of majority.
* `Cslib.BitString.fourierCoeff_signVal_majority_of_card_add_card`,
  `Cslib.BitString.card_mul_levelWeight_signVal_majority`: Corollary 5.20.
* `Cslib.BitString.levelWeight_signVal_majority_succ_lt`: Corollary 5.21.
* `Cslib.BitString.noiseStability_signVal_majority_succ_lt`: the noise stability of majority
  decreases in `n`, the monotonicity claim of Theorem 5.18.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function Polynomial
open Cslib.ForMathlib.Nat (choose_le_choose_add_add)
open scoped BigOperators Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- At a string with `m` true and `m` false bits on `s`, the characters of the `2 j`-subsets of
`s` sum to `(-1) ^ j C(m, j)`: by Vieta's formula the sum is a coefficient of
`∏_{l ∈ s} (X + χ(x_l)) = (X - 1) ^ m (X + 1) ^ m = (X ^ 2 - 1) ^ m`. -/
private theorem sum_powersetCard_chi (s : Finset ι) (x : ι → Bool) (m j : ℕ)
    (htrue : #{l ∈ s | x l = true} = m) (hs : #s = 2 * m) (hjm : j ≤ m) :
    ∑ T ∈ s.powersetCard (2 * j), chi ℝ T x = (-1) ^ j * m.choose j := by
  have hfalse : #{l ∈ s | x l = false} = m := by
    have hcard := card_filter_add_card_filter_not (s := s) (fun l => x l = true)
    simp only [Bool.not_eq_true, htrue, hs] at hcard
    omega
  have hV := Finset.prod_X_add_C_coeff s (fun l => ((-1 : ℝ) ^ (x l).toNat)) (k := (m - j) * 2)
    (by omega)
  rw [show #s - (m - j) * 2 = 2 * j by omega] at hV
  simp only [chi, ← hV]
  have hprod : ∏ l ∈ s, (X + C ((-1 : ℝ) ^ (x l).toNat)) = expand ℝ 2 ((X + C (-1)) ^ m) := by
    have h (b : Bool) : ∏ l ∈ s with x l = b, (X + C ((-1 : ℝ) ^ (x l).toNat)) =
        (X + C ((-1) ^ b.toNat)) ^ #{l ∈ s | x l = b} :=
      prod_eq_pow_card fun l hl => by rw [(mem_filter.1 hl).2]
    rw [← prod_filter_mul_prod_filter_not s (fun l => x l = true)]
    simp only [Bool.not_eq_true, h, htrue, hfalse, ← mul_pow, map_pow (expand ℝ 2),
      Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, map_add, expand_X, map_neg, map_one]
    congr 1
    ring
  rw [hprod, coeff_expand_mul two_pos, coeff_X_add_C_pow,
    show m - (m - j) = j by omega, Nat.choose_symm hjm]

/-- **Majority of an odd number of bits is odd**: complementing the input complements the output.
-/
theorem isOdd_majority (m : ℕ) : IsOdd (majority (2 * m + 1)) := fun x => by
  rw [show (x + fun _ => true) = fun i => !x i from funext fun i => Bool.xor_true (x i),
    majority_eq_strictMajority, strictMajority_not, majority_eq_strictMajority]

/-- The constant Fourier coefficient of majority on `2 m` bits is the negative probability of
a tie: complementary inputs cancel except when both have weight `m`, where both are accepted. -/
theorem fourierCoeff_signVal_majority_two_mul_empty (m : ℕ) :
    fourierCoeff (fun x => signVal (majority (2 * m) x)) ∅ =
      -((2 * m).choose m / (4 : ℝ) ^ m) := by
  let f : (Fin (2 * m) → Bool) → ℝ := fun x => signVal (majority (2 * m) x)
  have hcomp : (𝔼 x : Fin (2 * m) → Bool, f (fun i => !x i)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.piCongrRight fun _ => Function.Involutive.toPerm _ Bool.not_not)
      _ _ fun _ => rfl
  have hsum : 𝔼 x, (f x + f (fun i => !x i)) = -2 * ((2 * m).choose m / (4 : ℝ) ^ m) := by
    rw [expect_congr rfl fun x _ => (by
      have hnot : weight (fun i => !x i) + weight x = 2 * m := by simpa using weight_not_add x
      simp only [f, majority, threshold_apply, signVal, decide_eq_true_eq]
      split_ifs <;> first | omega | norm_num :
      f x + f (fun i => !x i) = -2 * if weight x = m then 1 else 0), ← mul_expect]
    change (-2 : ℝ) * (𝔼 x : Fin (2 * m) → Bool, if #{i ∈ univ | x i = true} = m then 1 else 0) = _
    rw [expect_ite_card_filter_eq, card_univ, Fintype.card_fin, pow_mul]
    norm_num
  rw [expect_add_distrib, hcomp] at hsum
  linarith [fourierCoeff_empty f]

/-- **The derivative of majority** in `i`, read as signs, is the indicator that exactly half of
the other `2 m` bits are true, that is, that `i` is pivotal
[O'Donnell, proof of Theorem 5.19][ODonnell2014]. -/
theorem derivative_signVal_majority (m : ℕ) (i : Fin (2 * m + 1)) (x : Fin (2 * m + 1) → Bool) :
    derivative i (fun x => signVal (majority (2 * m + 1) x)) x =
      if #{l ∈ univ.erase i | x l = true} = m then 1 else 0 := by
  have ht : weight (update x i true) = weight (update x i false) + 1 := by
    rw [← weight_update_true (x := update x i false) (i := i) (by simp), update_idem]
  rw [derivative, card_filter_erase_eq_weight_update_false, majority, threshold_apply,
    threshold_apply, ht]
  simp only [signVal, decide_eq_true_eq]
  split_ifs <;> first | omega | norm_num

/-- **The even Fourier coefficients of majority vanish** [O'Donnell, Theorem 5.19][ODonnell2014]:
majority of an odd number of bits, read as signs, is odd. -/
theorem fourierCoeff_signVal_majority_of_even (m : ℕ) {S : Finset (Fin (2 * m + 1))}
    (hS : Even #S) : fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S = 0 :=
  (isOdd_majority m).fourierCoeff_of_even hS

/-- **The odd Fourier coefficients of majority** [O'Donnell, Theorem 5.19][ODonnell2014]: for
majority of `2 m + 1` bits read as signs, the coefficient on a set of size `2 j + 1` is
`(-1) ^ j C(m, j) / C(2 m, 2 j) · C(2 m, m) / 4 ^ m`. -/
theorem fourierCoeff_signVal_majority_of_card_eq (m j : ℕ) {S : Finset (Fin (2 * m + 1))}
    (hS : #S = 2 * j + 1) :
    fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S =
      (-1) ^ j * m.choose j / (2 * m).choose (2 * j) * ((2 * m).choose m / 4 ^ m) := by
  set f : (Fin (2 * m + 1) → Bool) → ℝ := fun x => signVal (majority (2 * m + 1) x)
  obtain ⟨i, _⟩ : S.Nonempty := card_pos.1 (by omega)
  have hjm : j ≤ m := by linarith [S.card_le_univ.trans_eq (Fintype.card_fin _)]
  have hcard : #(univ.erase i) = 2 * m := by simp
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'), mul_comm]
  have hT : ∑ T ∈ (univ.erase i).powersetCard (2 * j), fourierCoeff (derivative i f) T =
      ((2 * m).choose (2 * j) : ℝ) * fourierCoeff f S := by
    rw [sum_congr rfl fun T hT => ?_, sum_const, card_powersetCard, hcard, nsmul_eq_mul]
    obtain ⟨hTs, hTc⟩ := mem_powersetCard.1 hT
    have hiT : i ∉ T := fun h => by simpa using hTs h
    rw [fourierCoeff_derivative, ite_eq_right hiT]
    exact fourierCoeff_eq_of_card_eq (fun _ _ h => congrArg signVal (isSymmetric_majority _ _ h))
      (by rw [card_insert_of_notMem hiT, hTc, hS])
  rw [← hT]
  simp only [fourierCoeff, ← expect_sum_comm, ← mul_sum]
  rw [expect_congr rfl fun x _ => (by
    rw [derivative_signVal_majority]
    split_ifs with hx
    · rw [one_mul, mul_one, sum_powersetCard_chi _ x m j hx hcard hjm]
    · rw [zero_mul, mul_zero] :
        derivative i f x * ∑ T ∈ (univ.erase i).powersetCard (2 * j), chi ℝ T x =
        (-1) ^ j * m.choose j * if #{l ∈ univ.erase i | x l = true} = m then 1 else 0),
    ← mul_expect, expect_ite_card_filter_eq, hcard, pow_mul]
  norm_num

/-! ### Levels of majority -/

/-- The size of the odd coefficients of majority, in factorials. -/
private theorem choose_div_choose_mul_choose_div {m j : ℕ} (hj : j ≤ m) :
    (m.choose j : ℝ) / (2 * m).choose (2 * j) * ((2 * m).choose m / 4 ^ m) =
      (2 * j)! * (2 * (m - j))! / (j ! * (m - j)! * m ! * 4 ^ m) := by
  rw [Nat.cast_choose ℝ hj, Nat.cast_choose ℝ (by omega : 2 * j ≤ 2 * m),
    Nat.cast_choose ℝ (by omega : m ≤ 2 * m), show 2 * m - 2 * j = 2 * (m - j) by omega,
    show 2 * m - m = m by omega]
  field_simp

/-- **The level weights of majority**: the Fourier weight `W^{2 j + 1}` of majority of `2 m + 1`
bits, read as signs, is `C(2 m + 1, 2 j + 1)` times the square of the coefficient on a set of size
`2 j + 1`. -/
theorem levelWeight_signVal_majority_of_odd (m j : ℕ) :
    levelWeight (2 * j + 1) (fun x => signVal (majority (2 * m + 1) x)) =
      (2 * m + 1).choose (2 * j + 1) *
        ((m.choose j : ℝ) / (2 * m).choose (2 * j) * ((2 * m).choose m / 4 ^ m)) ^ 2 := by
  rw [levelWeight, sum_congr rfl fun S hS =>
    congrArg (· ^ 2) (fourierCoeff_signVal_majority_of_card_eq m j (mem_filter.1 hS).2),
    sum_const, nsmul_eq_mul, mul_div_assoc, mul_assoc, mul_pow, ← pow_mul, mul_comm j 2,
    pow_mul, neg_one_sq, one_pow, one_mul]
  simp

/-- Majority has no Fourier weight on the levels of even size. -/
theorem levelWeight_signVal_majority_of_even (m : ℕ) {k : ℕ} (hk : Even k) :
    levelWeight k (fun x => signVal (majority (2 * m + 1) x)) = 0 :=
  sum_eq_zero fun S hS => by
    simp [fourierCoeff_signVal_majority_of_even m ((mem_filter.1 hS).2 ▸ hk)]

/-- The Fourier coefficient of majority of `2 m + 1` bits, read as signs, on a singleton is
`C(2 m, m) / 4 ^ m`. -/
theorem fourierCoeff_signVal_majority_singleton (m : ℕ) (i : Fin (2 * m + 1)) :
    fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) {i} = (2 * m).choose m / 4 ^ m := by
  simpa using fourierCoeff_signVal_majority_of_card_eq m 0 (card_singleton i)

/-- **The largest Fourier coefficients of majority are on singletons**
[O'Donnell, Exercise 5.21][ODonnell2014]: `‖Maĵ‖_∞ = Maĵ({i})`. Every coefficient of majority of
`2 m + 1` bits, read as signs, is at most the coefficient `C(2 m, m) / 4 ^ m` on a singleton in
absolute value, since `C(m, j) ≤ C(2 m, 2 j)`. The exercise's asymptotic `√(2 / (n π))` is not
formalized. -/
theorem abs_fourierCoeff_signVal_majority_le_singleton (m : ℕ) (S : Finset (Fin (2 * m + 1)))
    (i : Fin (2 * m + 1)) :
    |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| ≤
      fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) {i} := by
  rw [fourierCoeff_signVal_majority_singleton]
  rcases Nat.even_or_odd #S with he | ⟨j, hj⟩
  · rw [fourierCoeff_signVal_majority_of_even m he, abs_zero]
    positivity
  have hjm : j ≤ m := by linarith [S.card_le_univ.trans_eq (Fintype.card_fin _)]
  rw [fourierCoeff_signVal_majority_of_card_eq m j hj, mul_div_assoc, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ ?_ (by positivity))
  exact_mod_cast two_mul j ▸
    (choose_le_choose_add_add m j j).trans (Nat.choose_le_choose _ (by omega))

/-- **The Fourier coefficients of majority decrease in size**
[O'Donnell, Exercise 5.21][ODonnell2014]: for majority of `2 m + 1` bits and sets `S`, `T` of odd
sizes `|S| ≤ |T| ≤ m + 2`, the coefficient on `T` is at most the one on `S` in absolute value. Each
step from `|S|` to `|S| + 2` multiplies the size by `|S| / (2 m - |S|)`, so the book's range
`|T| ≤ m` extends to `m + 2`, with equality at the last step from `m`. -/
theorem abs_fourierCoeff_signVal_majority_le_of_card_le (m : ℕ)
    {S T : Finset (Fin (2 * m + 1))} (hS : Odd #S) (hT : Odd #T) (hST : #S ≤ #T)
    (hTm : #T ≤ m + 2) :
    |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) T| ≤
      |fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S| := by
  obtain ⟨j, hj⟩ := hS
  obtain ⟨k, hk⟩ := hT
  rw [fourierCoeff_signVal_majority_of_card_eq m k hk,
    fourierCoeff_signVal_majority_of_card_eq m j hj]
  simp only [mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have hjk : j ≤ k := by omega
  have hkm : 2 * k ≤ m + 1 := by omega
  clear hk hST hTm
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    refine le_trans ?_ (ih (by omega))
    obtain ⟨r, rfl⟩ : ∃ r, m = k + 1 + r := ⟨m - k - 1, by omega⟩
    rw [choose_div_choose_mul_choose_div (by omega), choose_div_choose_mul_choose_div (by omega),
      Nat.add_sub_cancel_left, show k + 1 + r - k = r + 1 by omega]
    simp only [mul_add, mul_one, Nat.factorial_succ]
    push_cast
    refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity : (0 : ℝ) < 2 * r + 1)).2
        (show (2 * (k : ℝ) + 1) ≤ 2 * r + 1 by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * r + 1))))
    field_simp
    ring

/-- **Complementary levels of majority** [O'Donnell, Corollary 5.20][ODonnell2014]: for majority of
`n = 2 m + 1` bits read as signs, the coefficients on sets `S`, `T` with `|S| + |T| = n + 1` agree
up to the sign `(-1) ^ m = (-1) ^ ((n - 1) / 2)`. -/
theorem fourierCoeff_signVal_majority_of_card_add_card (m : ℕ) {S T : Finset (Fin (2 * m + 1))}
    (h : #S + #T = 2 * m + 2) :
    fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) T =
      (-1) ^ m * fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S := by
  rcases Nat.even_or_odd #S with ⟨a, ha⟩ | ⟨j, hS⟩
  · rw [fourierCoeff_signVal_majority_of_even m ⟨a, ha⟩,
      fourierCoeff_signVal_majority_of_even m ⟨m + 1 - a, by omega⟩, mul_zero]
  obtain ⟨r, rfl⟩ : ∃ r, m = j + r := ⟨m - j, by omega⟩
  have hpow : ((-1 : ℝ)) ^ r = (-1) ^ (j + r) * (-1) ^ j := by
    rw [pow_add, mul_right_comm, ← pow_add, Even.neg_one_pow ⟨j, rfl⟩, one_mul]
  rw [fourierCoeff_signVal_majority_of_card_eq _ j hS,
    fourierCoeff_signVal_majority_of_card_eq _ r (by omega),
    ← Nat.choose_symm_add (a := j) (b := r), mul_add, ← Nat.choose_symm_add (a := 2 * j),
    ← mul_add, hpow]
  ring

/-- **Complementary level weights of majority** [O'Donnell, Corollary 5.20][ODonnell2014]: for
majority of `n = 2 m + 1` bits and `k = 2 j + 1`, `(n - k + 1) W^{n-k+1} = k W^k`. The book's
`W^{n-k+1} = k / (n - k + 1) W^k` is stated multiplied out, and only for odd `k`: for even `k` both
levels are even and both sides vanish by `BitString.levelWeight_signVal_majority_of_even`. -/
theorem card_mul_levelWeight_signVal_majority (m j : ℕ) (hj : j ≤ m) :
    ((2 * (m - j) + 1 : ℕ) : ℝ) *
        levelWeight (2 * (m - j) + 1) (fun x => signVal (majority (2 * m + 1) x)) =
      ((2 * j + 1 : ℕ) : ℝ) *
        levelWeight (2 * j + 1) (fun x => signVal (majority (2 * m + 1) x)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = j + r := ⟨m - j, by omega⟩
  rw [Nat.add_sub_cancel_left, levelWeight_signVal_majority_of_odd,
    levelWeight_signVal_majority_of_odd, ← Nat.choose_symm_add (a := j) (b := r),
    mul_add, ← Nat.choose_symm_add (a := 2 * j), ← mul_add, ← mul_assoc, ← mul_assoc]
  congr 1
  have h := Nat.choose_succ_right_eq (2 * j + (2 * r + 1)) (2 * j)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at h
  rw [show 2 * (j + r) + 1 = 2 * j + (2 * r + 1) by omega]
  exact_mod_cast (mul_comm _ _).trans (h.symm.trans (mul_comm _ _))

/-- **The level weights of majority decrease** [O'Donnell, Corollary 5.21][ODonnell2014]: for odd
`k = 2 j + 1 ≤ n = 2 m + 1`, the weight of majority on level `k` is strictly smaller on `n + 2` bits
than on `n` bits. Their ratio is `(2 m + 3) (2 m + 1 - 2 j) / ((2 m + 2 - 2 j) (2 m + 2)) < 1`. -/
theorem levelWeight_signVal_majority_succ_lt (m j : ℕ) (hj : j ≤ m) :
    levelWeight (2 * j + 1) (fun x => signVal (majority (2 * (m + 1) + 1) x)) <
      levelWeight (2 * j + 1) (fun x => signVal (majority (2 * m + 1) x)) := by
  have hW (r : ℕ) : levelWeight (2 * j + 1) (fun x => signVal (majority (2 * (j + r) + 1) x)) =
      ((2 * (j + r) + 1)! : ℝ) * (2 * r)! * (2 * j)! ^ 2 /
        ((2 * j + 1)! * (j ! * r ! * (j + r)! * 4 ^ (j + r)) ^ 2) := by
    rw [levelWeight_signVal_majority_of_odd, choose_div_choose_mul_choose_div (by omega),
      Nat.cast_choose ℝ (by omega : 2 * j + 1 ≤ 2 * (j + r) + 1),
      show 2 * (j + r) + 1 - (2 * j + 1) = 2 * r by omega, Nat.add_sub_cancel_left]
    field_simp
  obtain ⟨r, rfl⟩ : ∃ r, m = j + r := ⟨m - j, by omega⟩
  rw [show j + r + 1 = j + (r + 1) by omega, hW (r + 1), hW r,
    show 2 * (j + (r + 1)) + 1 = 2 * (j + r) + 1 + 1 + 1 by omega,
    show 2 * (r + 1) = 2 * r + 1 + 1 by omega, show j + (r + 1) = j + r + 1 by omega]
  simp only [Nat.factorial_succ, pow_succ]
  push_cast
  refine lt_of_eq_of_lt ?_ (mul_lt_of_lt_one_right (by positivity)
    ((div_lt_one (by positivity : (0 : ℝ) < 4 * ((r : ℝ) + 1) * (j + r + 1))).2
      (show (2 * ((j : ℝ) + r) + 3) * (2 * r + 1) < 4 * (r + 1) * (j + r + 1) by
        nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j), (r.cast_nonneg : (0 : ℝ) ≤ r)])))
  field_simp
  ring

/-- **The noise stability of majority decreases in `n`** [O'Donnell, Theorem 5.18][ODonnell2014]:
for `0 < ρ < 1`, `Stab_ρ[Maj_n]` is strictly smaller on `n + 2 = 2 m + 3` bits than on
`n = 2 m + 1` bits. At the endpoints the two agree: both are `0` at `ρ = 0` (majority is
unbiased) and `1` at `ρ = 1`. The bounds of Theorem 5.18 by `(2 / π) arcsin ρ` are
`BitString.le_noiseStability_signVal_majority` and
`BitString.noiseStability_signVal_majority_le`. The levels up to `n` lose weight, which the new
top level `n + 2` gains, and `ρ ^ k ≥ ρ ^ n > ρ ^ (n + 2)` there. -/
theorem noiseStability_signVal_majority_succ_lt (m : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    noiseStability ρ (fun x => signVal (majority (2 * (m + 1) + 1) x)) <
      noiseStability ρ (fun x => signVal (majority (2 * m + 1) x)) := by
  set W₁ : ℕ → ℝ := fun k => levelWeight k fun x : Fin (2 * m + 1) → Bool =>
    signVal (majority (2 * m + 1) x)
  set W₂ : ℕ → ℝ := fun k => levelWeight k fun x : Fin (2 * (m + 1) + 1) → Bool =>
    signVal (majority (2 * (m + 1) + 1) x)
  have hsum1 : ∑ k ∈ range (2 * m + 2), W₁ k = 1 := by
    simpa [W₁, Fintype.card_fin] using sum_levelWeight_signVal (majority (2 * m + 1))
  have hsum2 : ∑ k ∈ range (2 * m + 2), W₂ k + W₂ (2 * m + 2) + W₂ (2 * m + 3) = 1 := by
    have h := sum_levelWeight_signVal (majority (2 * (m + 1) + 1))
    rw [Fintype.card_fin, show 2 * (m + 1) + 1 + 1 = 2 * m + 2 + 1 + 1 by omega,
      sum_range_succ, sum_range_succ] at h
    exact h
  have hlt : ∑ k ∈ range (2 * m + 2), ρ ^ (2 * m + 2) * (W₁ k - W₂ k) <
      ∑ k ∈ range (2 * m + 2), ρ ^ k * (W₁ k - W₂ k) := by
    refine sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one h0.le h1.le (mem_range.1 hk).le) (sub_nonneg.2 ?_))
      ⟨1, mem_range.2 (by omega), mul_lt_mul_of_pos_right
        (pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega))
        (sub_pos.2 (levelWeight_signVal_majority_succ_lt m 0 (Nat.zero_le m)))⟩
    have hk' := mem_range.1 hk
    rcases Nat.even_or_odd k with he | ⟨j, rfl⟩
    · simp only [W₁, W₂, levelWeight_signVal_majority_of_even _ he, le_refl]
    · exact (levelWeight_signVal_majority_succ_lt m j (by omega)).le
  rw [noiseStability_eq_sum_levelWeight, noiseStability_eq_sum_levelWeight,
    Fintype.card_fin, Fintype.card_fin, show 2 * (m + 1) + 1 + 1 = 2 * m + 2 + 1 + 1 by omega,
    sum_range_succ, sum_range_succ]
  change ∑ k ∈ range (2 * m + 2), ρ ^ k * W₂ k + ρ ^ (2 * m + 2) * W₂ (2 * m + 2) +
      ρ ^ (2 * m + 3) * W₂ (2 * m + 3) < ∑ k ∈ range (2 * m + 2), ρ ^ k * W₁ k
  rw [← mul_sum, sum_sub_distrib, hsum1,
    show ∑ k ∈ range (2 * m + 2), W₂ k = 1 - W₂ (2 * m + 2) - W₂ (2 * m + 3) by linarith] at hlt
  simp only [mul_sub, sum_sub_distrib] at hlt
  nlinarith [pow_le_pow_of_le_one h0.le h1.le (show 2 * m + 2 ≤ 2 * m + 3 by omega),
    show 0 ≤ W₂ (2 * m + 3) from sum_nonneg fun _ _ => sq_nonneg _]

end Cslib.BitString
