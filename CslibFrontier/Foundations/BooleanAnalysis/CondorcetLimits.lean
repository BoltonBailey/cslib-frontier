/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.CondorcetElection
public import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability
public import CslibFrontier.Foundations.Data.BitString.Threshold

/-!
# Guilbaud's formula and the Condorcet bound for fair voting rules

Combining Kalai's formula (`BitString.condorcetWinnerProb_eq`) with the limit of the noise
stability of majority (`BitString.tendsto_noiseStability_signVal_majority`) at `ρ = -1/3` gives
**Guilbaud's formula** (`BitString.tendsto_condorcetWinnerProb_majority`)
[O'Donnell, Section 2.5][ODonnell2014]: in a 3-candidate Condorcet election using majority of
`n` voters, the probability of a Condorcet winner tends to `(3 / (2π)) arccos(-1/3) ≈ 91.2%`.

A voting rule whose degree-one Fourier coefficients are all equal can do only slightly better.
Combining Proposition 2.58 (`BitString.eventually_levelWeight_one_le_of_fourierCoeff_singleton_eq`
in `BooleanAnalysis.MajorityStability`) with Corollary 2.59 (`BitString.condorcetWinnerProb_le` in
`BooleanAnalysis.CondorcetElection`) gives **Theorem 2.57**: the probability of a Condorcet winner
is at most `7/9 + 4/(9π) + o_n(1) ≈ 91.9%` (`BitString.eventually_condorcetWinnerProb_le`).

## Main results

* `Cslib.BitString.tendsto_condorcetWinnerProb_majority`: Guilbaud's formula.
* `Cslib.BitString.eventually_condorcetWinnerProb_le`: Theorem 2.57.

## Usage

The `o_n(1)` term in Theorem 2.57 is stated uniformly in `f`: for every `ε > 0`, eventually in `n`,
every Boolean function on `n` bits with equal degree-one coefficients satisfies the bound with
`+ ε`. Majority of `n` voters is `majority (2 * m + 1)` along odd `n = 2 m + 1`, the book's
`Maj_n`. The improvement of Theorem 2.57 to the tight value `(3 / (2π)) arccos(-1/3)` of
Chapter 11.7 is not formalized
([#2131](https://github.com/cslib-community/cslib-frontier/issues/2131)).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 2.5.
-/

public section

namespace Cslib.BitString

open Filter Topology Real

/-! ### Guilbaud's formula -/

/-- **Guilbaud's formula** [O'Donnell, Section 2.5][ODonnell2014]: in a 3-candidate Condorcet
election using majority of `2 m + 1` voters, under impartial culture, the probability of a
Condorcet winner tends to `(3 / (2π)) arccos(-1/3)` as `m → ∞`. -/
theorem tendsto_condorcetWinnerProb_majority :
    Tendsto (fun m : ℕ => condorcetWinnerProb (majority (2 * m + 1))) atTop
      (𝓝 (3 / (2 * π) * arccos (-1 / 3))) := by
  have h := ((tendsto_noiseStability_signVal_majority (ρ := -1 / 3) (by norm_num)
    (by norm_num)).const_mul (3 / 4)).const_sub (3 / 4)
  simp only [← condorcetWinnerProb_eq] at h
  convert h using 2
  rw [arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

/-! ### Condorcet bound for equal degree-one coefficients -/

/-- **Theorem 2.57** [O'Donnell, Section 2.5][ODonnell2014]: in a 3-candidate Condorcet election
using a voting rule whose degree-one Fourier coefficients are all equal, the probability of a
Condorcet winner is at most `7/9 + 4/(9π) + o_n(1)`. For every `ε > 0`, eventually in `n`, every
such rule on `n` voters has probability at most `7/9 + 4/(9π) + ε`. -/
theorem eventually_condorcetWinnerProb_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : BooleanFunction n,
      (∀ i j, fourierCoeff (fun x => signVal (f x)) {i} =
        fourierCoeff (fun x => signVal (f x)) {j}) →
      condorcetWinnerProb f ≤ 7 / 9 + 4 / (9 * π) + ε := by
  filter_upwards [eventually_levelWeight_one_le_of_fourierCoeff_singleton_eq
    (by positivity : 0 < 9 / 2 * ε)] with n hn f hf
  have h1 := condorcetWinnerProb_le f
  have h2 := hn f hf
  have : 2 / 9 * (2 / π + 9 / 2 * ε) = 4 / (9 * π) + ε := by field_simp; ring
  nlinarith

end Cslib.BitString
