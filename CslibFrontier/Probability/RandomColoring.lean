/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import CslibFrontier.Probability.KWiseIndependent.SecondMoment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Random colorings spread small weights evenly

A uniformly random coloring `c : Y → A` of the points of a finite set with `q = |A|` colors gives
each color about its share of any weights `p_y`. If every weight is at most `θ`, the second moment
of the weight of a color is at most `θ ∑ p / q` (the colors of distinct points are independent),
so by Chebyshev's inequality a color receives less than half its share `∑ p / q` with probability
at most `4 θ q / ∑ p`. Averaging over a weighted
family of weight vectors, each of total at least `1/2`, some coloring gives every color at least
half its share at all but a `8 θ q²` fraction of the family
(`Cslib.Probability.Coloring.exists_coloring`).

This is the hashing step in the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1]: the
destination label tuples of `r` independent demand steps are colored by a uniformly random hash
into `𝔽₂^k`, and the atoms of conditional probability at most `2^{-3rh/4}` are spread evenly.

## Main results

* `Cslib.Probability.Coloring.exists_coloring`: a good coloring for a weighted family.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset
open scoped BigOperators

namespace Cslib.Probability.Coloring

variable {Y A : Type*} [Fintype Y] [Fintype A] [DecidableEq A]

/-- Chebyshev bounds the probability that a color receives less than half its share. -/
private theorem expect_lt_half_le [DecidableEq Y] [Nonempty A] (p : Y → ℝ) (a : A)
    (hp0 : ∀ y, 0 ≤ p y) {θ : ℝ} (hpθ : ∀ y, p y ≤ θ) (hs : 0 < ∑ y, p y) :
    (𝔼 c : Y → A, if ∑ y ∈ univ.filter (fun y => c y = a), p y <
        (∑ y, p y) / (2 * Fintype.card A) then (1 : ℝ) else 0) ≤
      4 * θ * Fintype.card A / ∑ y, p y := by
  classical
  let q : ℝ := Fintype.card A
  let s := ∑ y, p y
  have hq : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  let Z (y : Y) (b : A) : ℝ := p y * ((if b = a then 1 else 0) - q⁻¹)
  have hI : (𝔼 b : A, if b = a then (1 : ℝ) else 0) = q⁻¹ := by simp [q]
  let f (c : Y → A) := ∑ y, Z y (c y)
  have hmoment : (𝔼 c, f c ^ 2) ≤ θ * s / q := by
    rw [show (𝔼 c, f c ^ 2) = ∑ y, 𝔼 b, Z y b ^ 2 from
      (isKWiseIndependentHash_id (X := Y) (Y := A) 2).expect_sq_sum univ Z fun y _ => by
        simp only [Z, ← mul_expect, expect_sub_distrib, hI, Fintype.expect_const, sub_self,
          mul_zero], mul_sum, sum_div]
    refine sum_le_sum fun y _ => ?_
    simp only [Z, mul_pow, ← mul_expect, sub_sq, expect_add_distrib, expect_sub_distrib,
      Fintype.expect_const, ← expect_mul, ite_pow, one_pow, zero_pow two_ne_zero, hI,
      div_eq_mul_inv]
    nlinarith [mul_nonneg (sq_nonneg (p y)) (sq_nonneg q⁻¹),
      mul_nonneg (mul_nonneg (hp0 y) (sub_nonneg.2 (hpθ y))) (inv_nonneg.2 hq.le)]
  calc
    _ ≤ 𝔼 c, if s / (2 * q) < |f c| then (1 : ℝ) else 0 := expect_le_expect fun c _ => by
      split_ifs with h1 h2 <;> norm_num
      have hf : f c = (∑ y ∈ univ.filter (fun y => c y = a), p y) - s / q := by
        simp only [f, Z, mul_sub, sum_sub_distrib, ← sum_mul, mul_ite, mul_one, mul_zero,
          ← sum_filter, s, div_eq_mul_inv]
      linarith [show s / q = 2 * (s / (2 * q)) by ring, neg_le_abs (f c)]
    _ ≤ (𝔼 c, f c ^ 2) / (s / (2 * q)) ^ 2 :=
      (Fintype.expect_boole ..).trans_le (Fintype.dens_lt_abs_le_expect_sq_div_sq f (by positivity))
    _ ≤ (θ * s / q) / (s / (2 * q)) ^ 2 := by gcongr
    _ = _ := by
      dsimp only [q, s]
      field_simp
      ring

/-- **A good coloring for a weighted family**: for weight vectors `p u` in `[0, θ]` of totals at
least `1/2` on `U₀`, some coloring gives every color at least half its share at all but a
`8 θ q²` fraction (by weight `π`) of `U₀`. -/
theorem exists_coloring [Nonempty A] {U : Type*} (π : U → ℝ) (hπ : ∀ u, 0 ≤ π u)
    (p : U → Y → ℝ) (hp0 : ∀ u y, 0 ≤ p u y) {θ : ℝ} (hθ : 0 ≤ θ) (hpθ : ∀ u y, p u y ≤ θ)
    (U₀ : Finset U) (hs : ∀ u ∈ U₀, 1 / 2 ≤ ∑ y, p u y) :
    ∃ c : Y → A, ∑ u ∈ U₀.filter (fun u => ∃ a,
        ∑ y ∈ univ.filter (fun y => c y = a), p u y < (∑ y, p u y) / (2 * Fintype.card A)), π u ≤
      8 * θ * (Fintype.card A : ℝ) ^ 2 * ∑ u ∈ U₀, π u := by
  classical
  let bad (u : U) (c : Y → A) (a : A) :=
    ∑ y ∈ univ.filter (fun y => c y = a), p u y < (∑ y, p u y) / (2 * Fintype.card A)
  refine (exists_le_of_expect_le univ_nonempty
      (f := fun c : Y → A => ∑ u ∈ U₀.filter (fun u => ∃ a, bad u c a), π u) ?_).imp
    fun _ hc => hc.2
  simp only [sum_filter, expect_sum_comm, mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hbad : (𝔼 c, if ∃ a, bad u c a then (1 : ℝ) else 0) ≤ 8 * θ * (Fintype.card A : ℝ) ^ 2 :=
    calc
    _ ≤ 𝔼 c, ∑ a, if bad u c a then (1 : ℝ) else 0 := expect_le_expect fun c _ => by
      split_ifs with hex
      · obtain ⟨a, ha⟩ := hex
        simpa [ha] using single_le_sum (f := fun a => if bad u c a then (1 : ℝ) else 0)
          (fun _ _ => by positivity) (mem_univ a)
      · exact sum_nonneg fun _ _ => by positivity
    _ = ∑ a, 𝔼 c, if bad u c a then (1 : ℝ) else 0 := expect_sum_comm ..
    _ ≤ ∑ _a : A, 8 * θ * Fintype.card A := sum_le_sum fun a _ =>
        ((expect_lt_half_le (p u) a (hp0 u) (hpθ u) (by linarith [hs u hu])).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (hs u hu))).trans_eq (by ring)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  simpa only [expect_mul, ite_mul, one_mul, zero_mul] using mul_le_mul_of_nonneg_right hbad (hπ u)

end Cslib.Probability.Coloring
