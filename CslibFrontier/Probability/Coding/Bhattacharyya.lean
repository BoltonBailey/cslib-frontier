/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Coding.SymmetricChannel
public import CslibFrontier.Probability.Hellinger
import Mathlib.Tactic.Ring

/-!
# Pairwise likelihood comparisons on memoryless channels

Under the output law of a transmitted word, bound the probability that a competing
word has at least as large a likelihood, ties included. For the q-ary symmetric channel
the bound depends only on the Hamming distance.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §14.7.2, pp. 493–494][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Real Cslib.Probability

variable {ι F Y : Type*} [Fintype ι] [DecidableEq F]

/-- The Bhattacharyya bound [Roth2006], Lemma 14.4, (14.42), p. 493. The fixed symbol
law `W` is applied independently at each coordinate of the transmitted word `w`.
The product runs over just the coordinates on which `w` and the rival `w'` disagree.
We allow any finite coordinate type and drop finiteness of the input alphabet. -/
theorem memoryless_likelihood_le_bhattacharyya [Finite Y] (W : F → PMF Y) (w w' : ι → F) :
    ((PMF.pi (W ∘ w)).toOuterMeasure {y | PMF.pi (W ∘ w) y ≤ PMF.pi (W ∘ w') y}).toReal ≤
      ∏ i ∈ univ.filter (fun i => w i ≠ w' i), PMF.bhattacharyya (W (w i)) (W (w' i)) := by
  refine (PMF.toOuterMeasure_le_bhattacharyya _ _).trans_eq ?_
  rw [PMF.bhattacharyya_pi]
  symm
  apply prod_filter_of_ne
  intro i _ h hi
  exact h (by rw [hi, PMF.bhattacharyya_self])

variable [AddGroup F] [Fintype F] [Nontrivial F] {p : ℝ}

/-- The single-coordinate factor `γ` of [Roth2006], p. 494. The two input symbols
each contribute a square root, while each remaining output contributes `p / (q - 1)`. -/
theorem bhattacharyya_qarySymmetric (hp : p ∈ Set.Icc 0 1) {x x' : F} (h : x ≠ x') :
    PMF.bhattacharyya (qarySymmetric hp x) (qarySymmetric hp x') =
      2 * √(p * (1 - p) / (Fintype.card F - 1)) +
        p * (Fintype.card F - 2) / (Fintype.card F - 1) := by
  have hx' : x' ∈ univ.erase x := mem_erase.mpr ⟨h.symm, mem_univ _⟩
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq' : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq
  have hp0 := hp.1
  let a := p / (Fintype.card F - 1 : ℝ)
  have ha : 0 ≤ a := div_nonneg hp0 (sub_pos.mpr hq').le
  rw [PMF.bhattacharyya_eq_sum, ← sum_erase_add _ _ (mem_univ x),
    ← sum_erase_add _ _ hx']
  have hs (y : F) (hy : y ∈ (univ.erase x).erase x') :
      √((qarySymmetric hp x y).toReal * (qarySymmetric hp x' y).toReal) = a := by
    obtain ⟨hy', hy⟩ := mem_erase.mp hy
    rw [qarySymmetric_apply_toReal, qarySymmetric_apply_toReal,
      ite_eq_right (mem_erase.mp hy).1, ite_eq_right hy', sqrt_mul_self ha]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, card_erase_of_mem hx',
    card_erase_of_mem (mem_univ x), card_univ, Nat.sub_sub, Nat.cast_sub hq]
  simp only [qarySymmetric_apply_toReal, ite_eq_right h, ite_eq_right h.symm,
    ite_true]
  unfold a
  ring_nf

/-- The Hamming-distance form of (14.42) on the q-ary symmetric channel
[Roth2006], p. 494. This also covers equal words and crossover probabilities zero and one. -/
theorem qarySymmetric_likelihood_le (hp : p ∈ Set.Icc 0 1) (w w' : ι → F) :
    ((PMF.pi (qarySymmetric hp ∘ w)).toOuterMeasure
      {y | PMF.pi (qarySymmetric hp ∘ w) y ≤ PMF.pi (qarySymmetric hp ∘ w') y}).toReal ≤
      (2 * √(p * (1 - p) / (Fintype.card F - 1)) +
        p * (Fintype.card F - 2) / (Fintype.card F - 1)) ^ hammingDist w w' := by
  refine (memoryless_likelihood_le_bhattacharyya _ _ _).trans_eq ?_
  rw [hammingDist, ← prod_const]
  exact prod_congr rfl fun _ hi => bhattacharyya_qarySymmetric hp (mem_filter.mp hi).2

end Cslib.Code
