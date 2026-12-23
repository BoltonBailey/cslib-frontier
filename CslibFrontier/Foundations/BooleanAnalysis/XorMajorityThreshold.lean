/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelation
import CslibFrontier.Foundations.BooleanAnalysis.PolynomialCorrelationAllField
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Discriminator

/-!
# Thresholds of low-degree polynomials do not compute the xor of majorities

A threshold of few Boolean functions that are polynomials of low degree over a field cannot compute
`xorMajority k ℓ`, the exclusive or of the majorities of `k` blocks of `ℓ` bits. Suppose that the
exclusive or is true exactly where at least `θ` of `N` functions `I w` are true. The discriminator
lemma (`Cslib.sub_le_sum_sum_signVal_mul_of_threshold_eq`) gives a function of the family whose
signed correlation with the exclusive or, which is balanced, is at least `1 / N`. So
`1 ≤ N * (4 d / √ℓ) ^ k`, by the correlation bound of Chattopadhyay, Hatami, Lee, Lovett, Tal and
Viola (`Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le_allField`). This is the step
from thresholds to correlation of the oracle where `⊕P^{PP^A} ⊄ PP^{⊕P^A}`, for the threshold of a
majority machine over its random strings, a step of Lemma 4.6 of [Fortnow2026Oracle].

## Main results

* `Cslib.BitString.not_forall_xorMajority_iff_threshold`: for `1 ≤ k`, `N` Boolean functions that
  are polynomials of degree at most `d` over a field, and every cutoff `θ`, the function
  `xorMajority k (2 m + 1)` is not true exactly where at least `θ` of the functions are true, if
  `N (4 d / √(2 m + 1)) ^ k < 1`.

## References

* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*][CHLLTV2026]
* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Section 4, Lemmas 4.5 and 4.6 (p. 21)
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-- **No threshold of few low-degree polynomials computes `xorMajority`.** Let `N` Boolean
functions `I w` on `k * ℓ` bits, for `ℓ = 2 m + 1` odd and `1 ≤ k`, be polynomials of degree at
most `d` over a field, and suppose `N (4 d / √ℓ) ^ k < 1`. Then for every cutoff `θ`,
`xorMajority k ℓ` is not true exactly where at least `θ` of the `I w` are true. -/
theorem not_forall_xorMajority_iff_threshold {F : Type*} [Field F] {W : Type*} [Fintype W]
    {k m d : ℕ} (hk : 1 ≤ k) (I : W → BooleanFunction (k * (2 * m + 1)))
    (hI : ∀ w, (fun x => bitVal F (I w x)) ∈ lowDegree F (Fin (k * (2 * m + 1))) d) (θ : ℕ)
    (hsmall : (Fintype.card W : ℝ) * (4 * (d : ℝ) / √((2 * m + 1 : ℕ) : ℝ)) ^ k < 1) :
    ¬ ∀ x, xorMajority k (2 * m + 1) x = true ↔ θ ≤ #{w | I w x = true} := by
  intro h
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let v : BitString (k * (2 * m + 1)) → BitString (Fintype.card W) := fun x i => I (e.symm i) x
  have hthr : ∀ x, threshold (Fintype.card W) θ (v x) = xorMajority k (2 * m + 1) x := fun x => by
    have hw : weight (v x) = #{w | I w x = true} :=
      Finset.card_equiv e.symm fun i => by simp [v]
    rw [threshold_apply, hw, Bool.eq_iff_iff, decide_eq_true_eq]
    exact (h x).symm
  have hbal : IsBalanced fun x : BitString (k * (2 * m + 1)) => xorMajority k (2 * m + 1) x := by
    rw [isBalanced_iff, BitString.card]
    exact card_filter_xorMajority_eq hk true
  have hdisc := sub_le_sum_sum_signVal_mul_of_threshold_eq v
    (fun x => xorMajority k (2 * m + 1) x) hthr
  rw [hbal.sum_signVal_eq_zero, abs_zero, mul_zero, sub_zero, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hdisc
  have hcorr : ∀ w : W, ∑ x, signVal (I w x) * signVal (xorMajority k (2 * m + 1) x) ≤
      2 ^ (k * (2 * m + 1)) * (4 * (d : ℝ) / √((2 * m + 1 : ℕ) : ℝ)) ^ k := fun w => by
    have h1 := (le_abs_self _).trans (abs_expect_signVal_xorMajority_mul_signVal_le_allField
      (F := F) (odd_two_mul_add_one m) (hI w))
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat, div_le_iff₀ (by positivity)] at h1
    calc _ = ∑ x, signVal (xorMajority k (2 * m + 1) x) * signVal (I w x) :=
          sum_congr rfl fun x _ => mul_comm _ _
      _ ≤ _ := by linarith [h1]
  have hre : ∑ i : Fin (Fintype.card W), ∑ x,
      signVal (v x i) * signVal (xorMajority k (2 * m + 1) x) =
      ∑ w : W, ∑ x, signVal (I w x) * signVal (xorMajority k (2 * m + 1) x) := by
    rw [← e.sum_comp]
    simp [v]
  have hsum : ∑ w : W, ∑ x, signVal (I w x) * signVal (xorMajority k (2 * m + 1) x) ≤
      Fintype.card W * (2 ^ (k * (2 * m + 1)) * (4 * (d : ℝ) / √((2 * m + 1 : ℕ) : ℝ)) ^ k) :=
    (Finset.sum_le_sum fun w _ => hcorr w).trans (by simp)
  have hpos : (0 : ℝ) < 2 ^ (k * (2 * m + 1)) := by positivity
  rw [hre] at hdisc
  nlinarith

end Cslib.BitString
