/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Init
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishing-statistic total-variation lower bounds

This module proves the distinguishing-statistic lower bound on total-variation distance from
[LevinPeres2017], Chapter 7, Section 7.3 (printed pp. 92-96 / PDF pp. 108-112; Proposition 7.9 to
Proposition 7.12*, printed pp. 93-95 / PDF pp. 109-111):

* For distributions `μ, ν` on a finite type and any real observable `f`, Cauchy–Schwarz yields
  `(1 - dist μ ν) (E_μ[f] - E_ν[f])² ≤ 2 (Var_μ(f) + Var_ν(f)) · dist μ ν`
  (`Cslib.Probability.PMF.one_sub_dist_mul_sq_sub_expect_le`).
* Under `(Var_μ(f) + Var_ν(f)) / 2 ≤ σ²` (`σ > 0`) and `r σ ≤ |E_μ[f] - E_ν[f]|` (`r ≥ 0`), this
  gives `1 - 4 / (4 + r²) ≤ dist μ ν` (`Cslib.Probability.PMF.one_sub_four_div_four_add_sq_le_dist`,
  [LevinPeres2017], Proposition 7.12*). Because `(Var_μ(f) + Var_ν(f)) / 2 ≤ max (Var_μ(f))
  (Var_ν(f))` and `1 - 8 / r² ≤ 1 - 4 / (4 + r²)` for `r > 0`, this average-variance bound
  strictly subsumes Proposition 7.9 (Section 7.3, printed p. 93 / PDF p. 109).
* For Remark 7.11 on Markov chains, combine `one_sub_four_div_four_add_sq_le_dist` with
  `Cslib.Probability.PMF.dist_map_le` ([LevinPeres2017], Section 7.3, Lemma 7.10, printed p. 93 /
  PDF p. 109) and `Cslib.Probability.MarkovChain.dist_le_distToStationary`.

## Main results

* `Cslib.Probability.PMF.one_sub_dist_mul_sq_sub_expect_le`: division-free variance–total-variation
  inequality.
* `Cslib.Probability.PMF.one_sub_four_div_four_add_sq_le_dist`: sharpened distinguishing-statistic
  total-variation lower bound ([LevinPeres2017], Proposition 7.12*).

## References

* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017], 2nd ed.,
  Section 7.3 (printed pp. 92-96 / PDF pp. 108-112; Proposition 7.9, Lemma 7.10, and Remark 7.11
  on printed p. 93 / PDF p. 109; Proposition 7.12* statement printed p. 94 / PDF p. 110, proof
  printed pp. 94-95 / PDF pp. 110-111).
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.PMF

open Finset

/-- **Variance–total-variation inequality**: for any distributions `μ, ν` on a finite type and any
observable `f`, `(1 - dist μ ν) (E_μ[f] - E_ν[f])² ≤ 2 (Var_μ(f) + Var_ν(f)) · dist μ ν`. -/
theorem one_sub_dist_mul_sq_sub_expect_le {α : Type*} [Fintype α] (μ ν : PMF α) (f : α → ℝ) :
    (1 - dist μ ν) * (expect μ f - expect ν f) ^ 2 ≤
      2 * (variance μ f + variance ν f) * dist μ ν := by
  set m₁ := expect μ f
  set m₂ := expect ν f
  set c := (m₁ + m₂) / 2
  have hdiff : m₁ - m₂ = ∑ a, ((μ a).toReal - (ν a).toReal) * (f a - c) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, sub_self, sub_zero,
      m₁, m₂, expect]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun a => ((μ a).toReal - (ν a).toReal) * (f a - c))
    (f := fun a => |(μ a).toReal - (ν a).toReal|)
    (g := fun a => ((μ a).toReal + (ν a).toReal) * (f a - c) ^ 2)
    (fun _ _ => abs_nonneg _)
    (fun _ _ => mul_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _))
    (fun a _ => by
      have habs : |(μ a).toReal - (ν a).toReal| ≤ (μ a).toReal + (ν a).toReal :=
        abs_sub_le_iff.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := ν a)],
          by linarith [ENNReal.toReal_nonneg (a := μ a)]⟩
      rw [mul_pow, ← sq_abs ((μ a).toReal - (ν a).toReal), sq, mul_assoc]
      gcongr)
  have hdist : ∑ a, |(μ a).toReal - (ν a).toReal| = 2 * dist μ ν := by
    rw [dist_eq]
    ring
  have hvar : ∑ a, ((μ a).toReal + (ν a).toReal) * (f a - c) ^ 2 =
      variance μ f + variance ν f + (m₁ - m₂) ^ 2 / 2 := by
    simp only [add_mul, sum_add_distrib]
    change expect μ (fun a => (f a - c) ^ 2) + expect ν (fun a => (f a - c) ^ 2) = _
    rw [expect_sub_sq, expect_sub_sq]
    dsimp only [m₁, m₂, c]
    ring
  rw [← hdiff, hdist, hvar] at hcs
  linarith

/-- **Sharpened distinguishing-statistic bound** ([LevinPeres2017], Section 7.3, Proposition 7.12*,
statement printed p. 94 / PDF p. 110, proof printed pp. 94-95 / PDF pp. 110-111): if
`r σ ≤ |E_μ[f] - E_ν[f]|` with `0 < σ`, `0 ≤ r`, and `(Var_μ(f) + Var_ν(f)) / 2 ≤ σ²`, then
`1 - 4 / (4 + r²) ≤ dist μ ν`.

Because `(Var_μ(f) + Var_ν(f)) / 2 ≤ max (Var_μ(f)) (Var_ν(f))` and
`1 - 8 / r² ≤ 1 - 4 / (4 + r²)` for `r > 0`, this strictly subsumes Proposition 7.9
([LevinPeres2017], Section 7.3, printed p. 93 / PDF p. 109). -/
theorem one_sub_four_div_four_add_sq_le_dist {α : Type*} [Fintype α] (μ ν : PMF α) (f : α → ℝ)
    {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (hvar : (variance μ f + variance ν f) / 2 ≤ σ ^ 2)
    (hsep : r * σ ≤ |expect μ f - expect ν f|) :
    1 - 4 / (4 + r ^ 2) ≤ dist μ ν := by
  have h1d : 0 ≤ 1 - dist μ ν := sub_nonneg.mpr (dist_le_one μ ν)
  have hsq : r ^ 2 * σ ^ 2 ≤ (expect μ f - expect ν f) ^ 2 := by
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg hr hσ.le) hsep 2
  have hcancel : (1 - dist μ ν) * r ^ 2 ≤ 4 * dist μ ν := by
    refine le_of_mul_le_mul_left (a := σ ^ 2) ?_ (sq_pos_of_pos hσ)
    nlinarith [one_sub_dist_mul_sq_sub_expect_le μ ν f, dist_nonneg (x := μ) (y := ν)]
  rw [show (1 : ℝ) - 4 / (4 + r ^ 2) = r ^ 2 / (4 + r ^ 2) from by field_simp; ring,
    div_le_iff₀ (by positivity)]
  linarith

end Cslib.Probability.PMF
