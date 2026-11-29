/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Logistic averages on a midpoint grid

The biases of the one-bias-per-site argument of #8623 are uniform on the `n` midpoints of equal
subintervals of `[-M, M]` (`Cslib.midpointGrid`). For an even number `n = 2 p` of points with
`1 ≤ M` and `2 M ≤ p`, the average of the entropy `Real.softplusEntropy` over the grid is at least
`1 / (8 M)` (`Cslib.inv_eight_mul_le_expect_softplusEntropy`), and the average of the envelope
`Real.logisticEnvelope` is at most `64 (1 / p + 4 / M)` (`Cslib.expect_logisticEnvelope_le`).
Both follow from comparing the grid with its spacing `M / p`: the entropy is at least `1/4` on the
`≈ p / M` points of `[-1, 1]` on each side, and the envelope is at most `64 e^{-|t|/4}`, whose grid
sum is geometric.

## Main definitions

* `Cslib.midpointGrid`: the midpoints of `n` equal subintervals of `[-M, M]`.

## Main results

* `Cslib.inv_eight_mul_le_expect_softplusEntropy`, `Cslib.expect_logisticEnvelope_le`.
-/

public section

namespace Cslib

open Finset Real
open scoped BigOperators

/-- The midpoint of the `ℓ`-th of `n` equal subintervals of `[-M, M]`. -/
@[expose] noncomputable def midpointGrid (n : ℕ) (M : ℝ) (ℓ : Fin n) : ℝ :=
  -M + (2 * ℓ + 1) * M / n

/-- The midpoints of `[-M, M]` lie in it. -/
theorem abs_midpointGrid_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (ℓ : Fin n) :
    |midpointGrid n M ℓ| ≤ M := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos ℓ).ne'
  have hℓ : (ℓ : ℝ) + 1 ≤ n := by exact_mod_cast ℓ.isLt
  have h0 : 0 ≤ (2 * (ℓ : ℝ) + 1) * M / n := by positivity
  have h2 : (2 * (ℓ : ℝ) + 1) * M / n ≤ 2 * M := by
    rw [div_le_iff₀ hn]; nlinarith
  rw [midpointGrid, abs_le]
  constructor <;> linarith

/-- On an even grid, the absolute values of the midpoints are the half-integer multiples of the
spacing `M / p`, each twice. -/
private theorem sum_midpointGrid_eq (p : ℕ) {M : ℝ} (hM : 0 ≤ M) (f : ℝ → ℝ) :
    ∑ ℓ : Fin (2 * p), f |midpointGrid (2 * p) M ℓ| =
      2 * ∑ j : Fin p, f ((j + 1 / 2) * (M / p)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos (j : Fin p) : 0 ≤ ((j : ℝ) + 1 / 2) * (M / p) := by positivity
  rw [show 2 * p = p + p from two_mul p, Fin.sum_univ_add, two_mul]
  congr 1
  · rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin p))]
    refine Finset.sum_congr rfl fun j _ => congrArg f ?_
    have hj : (j : ℕ) + 1 ≤ p := j.isLt
    have hg : midpointGrid (p + p) M (Fin.castAdd p (Fin.revPerm j)) =
        -(((j : ℝ) + 1 / 2) * (M / p)) := by
      simp only [midpointGrid, Fin.revPerm_apply, Fin.val_castAdd, Fin.val_rev]
      rw [Nat.cast_sub hj]
      push_cast
      field_simp
      ring
    rw [hg, abs_neg, abs_of_nonneg (hpos j)]
  · refine Finset.sum_congr rfl fun j _ => congrArg f ?_
    have hg : midpointGrid (p + p) M (Fin.natAdd p j) = ((j : ℝ) + 1 / 2) * (M / p) := by
      simp only [midpointGrid, Fin.val_natAdd]
      push_cast
      field_simp
      ring
    rw [hg, abs_of_nonneg (hpos j)]

/-- `ψ(t) ≤ 64 e^{-|t|/4}`. -/
theorem logisticEnvelope_le_exp (t : ℝ) : logisticEnvelope t ≤ 64 * exp (-|t| / 4) := by
  set u := |t|
  have hu : 0 ≤ u := abs_nonneg t
  have ht : t ^ 2 = u ^ 2 := (sq_abs t).symm
  have hq := quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u / 4)
  have h1 : 1 + u ^ 2 ≤ 64 * exp (u / 4) := by nlinarith
  have hsplit : exp (-u / 2) = (exp (u / 4))⁻¹ * exp (-u / 4) := by
    rw [← exp_neg, ← exp_add]; ring_nf
  rw [logisticEnvelope, ht, hsplit]
  have hpos : 0 < exp (u / 4) := exp_pos _
  calc (1 + u ^ 2) * ((exp (u / 4))⁻¹ * exp (-u / 4))
      ≤ 64 * exp (u / 4) * ((exp (u / 4))⁻¹ * exp (-u / 4)) := by gcongr
    _ = 64 * exp (-u / 4) := by field_simp

/-- `1 / (1 - e^{-x}) ≤ 1 + 1 / x` for `x > 0`. -/
private theorem inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) : (1 - exp (-x))⁻¹ ≤ 1 + 1 / x := by
  have h := add_one_le_exp x
  have he : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have hlt : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hle : exp (-x) ≤ 1 / (1 + x) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [exp_pos (-x)]
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  have : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
  calc (1 : ℝ) = (1 + 1 / x) * (x / (1 + x)) := by field_simp; ring
    _ ≤ (1 + 1 / x) * (1 - exp (-x)) := by gcongr; linarith
    _ = (1 - exp (-x)) * (1 + 1 / x) := by ring

/-- The grid sum of `e^{-c|t|}` over `2 p` midpoints of `[-M, M]` is at most `2 + 2 p / (c M)`. -/
theorem sum_exp_neg_abs_midpointGrid_le {p : ℕ} {M c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    ∑ ℓ : Fin (2 * p), exp (-(c * |midpointGrid (2 * p) M ℓ|)) ≤ 2 + 2 * p / (c * M) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set δ := M / p
  have hδ : 0 < δ := by positivity
  set r := exp (-(c * δ))
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by nlinarith)
  rw [sum_midpointGrid_eq p hM.le (fun x => exp (-(c * x)))]
  have hterm (j : Fin p) : exp (-(c * (((j : ℝ) + 1 / 2) * δ))) ≤ r ^ (j : ℕ) := by
    rw [← exp_natCast_mul]
    exact exp_le_exp.mpr (by nlinarith)
  have hgeom : ∑ j : Fin p, r ^ (j : ℕ) ≤ (1 - r)⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j) p, range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := p) hr0 hr1
  have hinv := inv_one_sub_exp_neg_le (x := c * δ) (by positivity)
  have hcd : 1 / (c * δ) = p / (c * M) := by
    simp only [δ]; field_simp
  calc 2 * ∑ j : Fin p, exp (-(c * (((j : ℝ) + 1 / 2) * (M / p))))
      ≤ 2 * ∑ j : Fin p, r ^ (j : ℕ) := by gcongr with j; exact hterm j
    _ ≤ 2 * (1 + 1 / (c * δ)) := by gcongr; exact hgeom.trans hinv
    _ = 2 + 2 * p / (c * M) := by rw [hcd]; ring

/-- **The envelope on the grid.** The average of `ψ` over `2 p` midpoints of `[-M, M]` is at most
`64 (1 / p + 4 / M)`. -/
theorem expect_logisticEnvelope_le {p : ℕ} (hp : 0 < p) {M : ℝ} (hM : 0 < M) :
    𝔼 ℓ : Fin (2 * p), logisticEnvelope (midpointGrid (2 * p) M ℓ) ≤ 64 * (1 / p + 4 / M) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hsum := sum_exp_neg_abs_midpointGrid_le (p := p) hM (by norm_num : (0 : ℝ) < 1 / 4)
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)]
  calc ∑ ℓ : Fin (2 * p), logisticEnvelope (midpointGrid (2 * p) M ℓ)
      ≤ ∑ ℓ : Fin (2 * p), 64 * exp (-(1 / 4 * |midpointGrid (2 * p) M ℓ|)) := by
        gcongr with ℓ
        refine (logisticEnvelope_le_exp _).trans (le_of_eq ?_)
        congr 2; ring
    _ = 64 * ∑ ℓ : Fin (2 * p), exp (-(1 / 4 * |midpointGrid (2 * p) M ℓ|)) := by
        rw [mul_sum]
    _ ≤ 64 * (2 + 2 * p / (1 / 4 * M)) := by gcongr
    _ = 64 * (1 / p + 4 / M) * ((2 * p : ℕ) : ℝ) := by
        push_cast; field_simp

/-- **The entropy on the grid.** For `1 ≤ M` and `2 M ≤ p`, the average of the entropy over
`2 p` midpoints of `[-M, M]` is at least `1 / (8 M)`. -/
theorem inv_eight_mul_le_expect_softplusEntropy {p : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (hp : 2 * M ≤ p) :
    1 / (8 * M) ≤ 𝔼 ℓ : Fin (2 * p), softplusEntropy (midpointGrid (2 * p) M ℓ) := by
  have hM0 : 0 < M := by linarith
  have hp' : (0 : ℝ) < p := by linarith
  have hpn : 0 < p := by exact_mod_cast hp'
  -- The entropy is even, so it is a function of the absolute value.
  have heven (t : ℝ) : softplusEntropy t = softplusEntropy |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, softplusEntropy_neg]
  set J := ⌊(p : ℝ) / M⌋₊
  have hJp : J ≤ p := by
    have : (p : ℝ) / M ≤ p := div_le_self hp'.le hM
    exact_mod_cast (Nat.floor_le (by positivity)).trans this
  have hJ : (p : ℝ) / M - 1 ≤ J := (Nat.sub_one_lt_floor _).le
  set F : ℕ → ℝ := fun j => softplusEntropy ((j + 1 / 2) * (M / p))
  have hF0 (j : ℕ) : 0 ≤ F j := softplusEntropy_nonneg _
  have hFJ (j : ℕ) (hj : j < J) : 1 / 4 ≤ F j := by
    apply quarter_le_softplusEntropy
    rw [abs_of_nonneg (by positivity)]
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    have hJM : (J : ℝ) ≤ p / M := Nat.floor_le (by positivity)
    calc ((j : ℝ) + 1 / 2) * (M / p) ≤ J * (M / p) := by gcongr; linarith
      _ ≤ p / M * (M / p) := by gcongr
      _ = 1 := by field_simp
  have hsum : (J : ℝ) / 4 ≤ ∑ j : Fin p, F j := by
    rw [Fin.sum_univ_eq_sum_range F p]
    calc (J : ℝ) / 4 = ∑ _j ∈ range J, (1 / 4 : ℝ) := by simp; ring
      _ ≤ ∑ j ∈ range J, F j := sum_le_sum fun j hj => hFJ j (mem_range.mp hj)
      _ ≤ ∑ j ∈ range p, F j :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hJp) fun j _ _ => hF0 j
  have htotal : ∑ ℓ : Fin (2 * p), softplusEntropy (midpointGrid (2 * p) M ℓ) =
      2 * ∑ j : Fin p, F j := by
    rw [← sum_midpointGrid_eq p hM0.le softplusEntropy]
    exact Finset.sum_congr rfl fun ℓ _ => heven _
  rw [Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin, htotal,
    le_div_iff₀ (by positivity)]
  push_cast
  have h8 : 1 / (8 * M) * (2 * p) = p / (4 * M) := by field_simp; ring
  rw [h8]
  have : (p : ℝ) / (4 * M) ≤ (p / M - 1) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (p : ℝ) / M * M = p := by field_simp
    nlinarith
  nlinarith

end Cslib
