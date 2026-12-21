/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.BitString.Density
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.Combinatorics.Subsets.Geometric
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.LinarithCast

/-!
# Pointwise bounds from parity biases

The density `φ(z) = 2ⁿ Pr[X = z]` of a distribution `X` on the cube has Fourier expansion
`∑_S bias(X, S) χ_S` (`BitString.sum_bias_mul_chi`), so `|φ(z) - 1|` is at most the sum of the
absolute nonempty parity biases. Unlike a statistical-distance estimate, this implies that every
string is in the support when that sum is less than one. This is the pointwise version of
Vazirani's lemma used in low-discrepancy lifting
[Chattopadhyay, Filmus, Koroth, Meir and Pitassi, Lemma 2.5]
[ChattopadhyayFilmusKorothMeirPitassi2021], including its cardinality-dependent bias hypothesis.
Controlling only high-order parities gives the min-entropy variant, Lemma 2.6 of the same source.

## Main results

* `Cslib.BitString.bias_bind_map_eq`: bias of an independent two-source output law.
* `Cslib.BitString.abs_density_sub_one_le_of_bias_le`: pointwise multiplicative error.
* `Cslib.BitString.IsSmallBias.abs_density_sub_one_le`: the same for `ε`-biased distributions
  ([Goldreich2007DraftR4], Exercise 8.34).
* `Cslib.BitString.le_minEntropy_of_high_order_bias_le`: the min-entropy variant.
* `Cslib.BitString.mem_support_of_sum_abs_bias_lt_one`: full support from a bias-sum bound.
-/

public section

namespace Cslib.BitString

open Finset Probability
open Cslib.ForMathlib.Finset (sum_nonempty_powerset_pow_card_le_one
  card_filter_card_lt_add_one_le_pow)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The parity bias of a two-source output law is the corresponding signed expectation under
the independent input sources. -/
theorem bias_bind_map_eq {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (q : PMF Y) (F : X → Y → ι → Bool) (S : Finset ι) :
    bias (p.bind fun x => q.map (F x)) S =
      ∑ x, ∑ y, (p x).toReal * (q y).toReal * signVal (parityOn S (F x y)) := by
  unfold bias
  rw [PMF.sum_bind_mul]
  simp_rw [PMF.sum_map_mul, chi_eq_signVal_parityOn]
  simp only [mul_sum, mul_assoc]

/-- The density differs from one at any point by at most the total absolute nonempty parity
bias. -/
theorem abs_density_sub_one_le_sum_abs_bias (p : PMF (ι → Bool)) (z : ι → Bool) :
    |density p z - 1| ≤
      ∑ S with S.Nonempty, |bias p S| := by
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset ι))
    Finset.Nonempty (fun S => bias p S * chi ℝ S z)
  have hempty : (∑ S with ¬ S.Nonempty, bias p S * chi ℝ S z) = 1 := by
    rw [sum_eq_single_of_mem ∅ (by simp) fun S hS hne =>
      absurd (not_nonempty_iff_eq_empty.mp (mem_filter.mp hS).2) hne]
    simp
  rw [hempty, sum_bias_mul_chi] at hsplit
  exact le_of_eq_of_le (congrArg abs (by linarith)) (abs_sum_mul_chi_le _ _ z)

/-- **Small bias gives pointwise closeness to uniform** ([Goldreich2007DraftR4], Exercise 8.34):
every atom of an `ε`-biased distribution on `n` bits has density within `(2 ^ n - 1) ε` of
one, that is, probability within `(1 - 2⁻ⁿ) ε` of `2⁻ⁿ`. -/
theorem IsSmallBias.abs_density_sub_one_le {ε : ℝ} {p : PMF (ι → Bool)} (hp : IsSmallBias ε p)
    (z : ι → Bool) : |density p z - 1| ≤ (2 ^ Fintype.card ι - 1) * ε := by
  refine (abs_density_sub_one_le_sum_abs_bias p z).trans ?_
  rw [← card_filter_nonempty, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun S hS => hp S (mem_filter.1 hS).2

/-- The density is at most the sum of all absolute parity biases. -/
theorem density_le_sum_abs_bias (p : PMF (ι → Bool)) (z : ι → Bool) :
    density p z ≤ ∑ S, |bias p S| := by
  rw [← sum_bias_mul_chi]
  exact (le_abs_self _).trans (abs_sum_mul_chi_le _ _ z)

/-- Controlling only the higher-order parity biases bounds the density by the number of
uncontrolled low-order parities plus the total controlled bias. -/
theorem density_le_card_add_sum_abs_bias (p : PMF (ι → Bool)) (t : ℕ)
    (z : ι → Bool) :
    density p z ≤
      #{S : Finset ι | S.card < t} + ∑ S with t ≤ S.card, |bias p S| := by
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Finset ι))
    (fun S => S.card < t) (fun S => |bias p S|)
  have hlow : (∑ S : Finset ι with S.card < t, |bias p S|) ≤
      #{S : Finset ι | S.card < t} := by
    calc
      _ ≤ ∑ S : Finset ι with S.card < t, (1 : ℝ) :=
        sum_le_sum fun S _ => abs_bias_le_one p S
      _ = _ := by simp
  simp only [not_lt] at hsplit
  have h := density_le_sum_abs_bias p z
  rw [← hsplit] at h
  linarith

omit [DecidableEq ι] in
/-- An explicit density cap gives a min-entropy lower bound. -/
private theorem le_minEntropy_of_density_le (p : PMF (ι → Bool)) {K : ℝ} (hK : 0 < K)
    (h : ∀ z, density p z ≤ K) :
    Fintype.card ι - Real.logb 2 K ≤ Cslib.Probability.PMF.minEntropy p := by
  rw [Cslib.Probability.PMF.le_minEntropy_iff]
  intro z
  rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hK,
    Real.rpow_natCast, le_div_iff₀ (by positivity), mul_comm, ← density_apply]
  exact h z

/-- A parity-bias sum below one forces full support. -/
theorem mem_support_of_sum_abs_bias_lt_one (p : PMF (ι → Bool))
    (h : (∑ S with S.Nonempty, |bias p S|) < 1) (z : ι → Bool) : z ∈ p.support := by
  have hz := abs_density_sub_one_le_sum_abs_bias p z
  by_contra hn
  rw [density_apply, (p.apply_eq_zero_iff z).mpr hn, ENNReal.toReal_zero, mul_zero] at hz
  norm_num at hz
  linarith

omit [DecidableEq ι] in
private theorem sum_nonempty_pow_card_le_one {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hnq : Fintype.card ι * q ≤ 1 / 2) :
    (∑ S : Finset ι with S.Nonempty, q ^ S.card) ≤ 1 := by
  classical
  simpa only [powerset_univ] using
    sum_nonempty_powerset_pow_card_le_one (univ : Finset ι) hq hq1
      (by simpa only [card_univ] using hnq)

omit [Fintype ι] [DecidableEq ι] in
private theorem inv_two_mul_nat_props (n : ℕ) :
    (1 / (2 * (n : ℝ)) ≤ 1) ∧ (n : ℝ) * (1 / (2 * (n : ℝ))) ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · refine ⟨(div_le_one (by positivity)).mpr (by cast_linarith [hn]), le_of_eq (by field_simp)⟩

/-- Geometrically decaying parity biases imply multiplicative, pointwise closeness to uniform.
The decay parameter `q` is explicit so the result also applies to restricted coordinate sets. -/
theorem abs_density_sub_one_le_of_bias_le_geometric (p : PMF (ι → Bool))
    {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hnq : Fintype.card ι * q ≤ 1 / 2)
    (hbias : ∀ S : Finset ι, S.Nonempty → |bias p S| ≤ ε * q ^ S.card)
    (z : ι → Bool) : |density p z - 1| ≤ ε := by
  have hs := sum_nonempty_pow_card_le_one (ι := ι) hq hq1 hnq
  have hb : (∑ S : Finset ι with S.Nonempty, |bias p S|) ≤
      ε * ∑ S : Finset ι with S.Nonempty, q ^ S.card := by
    rw [mul_sum]
    exact sum_le_sum fun S hS => hbias S (mem_filter.mp hS).2
  exact (abs_density_sub_one_le_sum_abs_bias p z).trans
    (hb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hε))

/-- **Pointwise Vazirani lemma** [Chattopadhyay, Filmus, Koroth, Meir and Pitassi, Lemma 2.5]
[ChattopadhyayFilmusKorothMeirPitassi2021]. The deviation is stated for the density
`2^n Pr[p = z]`, equivalently each atom has probability between `(1-ε)/2^n` and `(1+ε)/2^n`.
The zero-coordinate cube is included. -/
theorem abs_density_sub_one_le_of_bias_le (p : PMF (ι → Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (hbias : ∀ S : Finset ι, S.Nonempty →
      |bias p S| ≤ ε * (1 / (2 * Fintype.card ι) : ℝ) ^ S.card)
    (z : ι → Bool) : |density p z - 1| ≤ ε :=
  have ⟨hq1, hnq⟩ := inv_two_mul_nat_props (Fintype.card ι)
  abs_density_sub_one_le_of_bias_le_geometric p hε (by positivity) hq1 hnq hbias z

/-- High-order geometric bias bounds charge the low-order parities by their exact number.
This estimate also includes cubes with zero or one coordinate. -/
theorem density_le_card_add_one_of_high_order_bias_le (p : PMF (ι → Bool))
    {q : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hnq : Fintype.card ι * q ≤ 1 / 2)
    (hbias : ∀ S : Finset ι, t ≤ S.card → |bias p S| ≤ q ^ S.card)
    (z : ι → Bool) :
    density p z ≤ (#{S : Finset ι | S.card < t} + 1 : ℝ) := by
  have hhigh : (∑ S : Finset ι with t ≤ S.card, |bias p S|) ≤ 1 :=
    calc _ ≤ ∑ S : Finset ι with t ≤ S.card, q ^ S.card :=
          sum_le_sum fun S hS => hbias S (mem_filter.mp hS).2
      _ ≤ ∑ S : Finset ι with S.Nonempty, q ^ S.card :=
          sum_le_sum_of_subset_of_nonneg
            (fun S hS => mem_filter.mpr
              ⟨mem_univ _, card_pos.mp (by have := (mem_filter.mp hS).2; omega)⟩)
            fun _ _ _ => by positivity
      _ ≤ 1 := sum_nonempty_pow_card_le_one (ι := ι) hq hq1 hnq
  linarith [density_le_card_add_sum_abs_bias p t z]

/-- High-order geometric bias bounds control the density everywhere. Low-order parities are charged
only their number, without assuming any bound better than one on their biases. -/
theorem density_le_pow_of_high_order_bias_le (p : PMF (ι → Bool))
    {q : ℝ} {t : ℕ} (hn : 2 ≤ Fintype.card ι) (ht : 1 ≤ t)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hnq : Fintype.card ι * q ≤ 1 / 2)
    (hbias : ∀ S : Finset ι, t ≤ S.card → |bias p S| ≤ q ^ S.card)
    (z : ι → Bool) : density p z ≤ (Fintype.card ι : ℝ) ^ t := by
  have hcount : (#{S : Finset ι | S.card < t} : ℝ) + 1 ≤ (Fintype.card ι : ℝ) ^ t := by
    exact_mod_cast card_filter_card_lt_add_one_le_pow (α := ι) hn t
  exact (density_le_card_add_one_of_high_order_bias_le p ht hq hq1 hnq hbias z).trans hcount

/-- **Min-entropy Vazirani lemma** [Chattopadhyay, Filmus, Koroth, Meir and Pitassi, Lemma 2.6]
[ChattopadhyayFilmusKorothMeirPitassi2021]. Bias bounds are required only for sets
of at least `t` coordinates. The source's one-bit slack also covers a one-coordinate cube. -/
theorem le_minEntropy_of_high_order_bias_le (p : PMF (ι → Bool)) {t : ℕ}
    (hn : 1 ≤ Fintype.card ι) (ht : 1 ≤ t)
    (hbias : ∀ S : Finset ι, t ≤ S.card →
      |bias p S| ≤ (1 / (2 * Fintype.card ι) : ℝ) ^ S.card) :
    Fintype.card ι - t * Real.logb 2 (Fintype.card ι) - 1 ≤
      Cslib.Probability.PMF.minEntropy p := by
  by_cases hn1 : Fintype.card ι = 1
  · simpa only [hn1, Nat.cast_one, Real.logb_one, mul_zero, sub_zero, sub_self]
      using Cslib.Probability.PMF.minEntropy_nonneg p
  · have hn2 : 2 ≤ Fintype.card ι := by omega
    have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
    obtain ⟨hq1, hnq⟩ := inv_two_mul_nat_props (Fintype.card ι)
    have h := le_minEntropy_of_density_le p (pow_pos hn0 t)
      (density_le_pow_of_high_order_bias_le p hn2 ht (by positivity) hq1 hnq hbias)
    rw [Real.logb_pow] at h
    linarith

end Cslib.BitString
