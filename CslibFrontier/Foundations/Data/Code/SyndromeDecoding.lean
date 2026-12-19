/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Foundations.Data.Hamming

/-!
# Correcting errors by syndrome

A syndrome labels the cosets of a code `C` in a group of words: two words have the same label
exactly when their difference is a codeword. Only this criterion matters. The code is given as a
set, but the criterion forces it to be an additive subgroup (the words with the syndrome of `0`);
it need not be linear over a field, and the syndrome need not be additive or surjective onto its
codomain, so the labels may be packed bit vectors.

The possible errors behind a received word `w` are the words with the syndrome of `w`, and
subtracting one gives a codeword. So `w` has exactly one codeword within distance `t` iff exactly
one error of weight at most `t` has the syndrome of `w`
(`Cslib.Code.existsUnique_codeword_iff_existsUnique_error`). A minimum distance greater than
`2 * t` makes errors of weight at most `t` have distinct syndromes
(`Cslib.Code.injOn_syndrome_of_two_mul_lt_minDist`), and a code is `t`-perfect iff every attained
syndrome labels exactly one error of weight at most `t`
(`Cslib.Code.isPerfectCode_iff_existsUnique_error`), even when the codomain of the syndrome
contains unattained values. These are consequences of the coset criterion, which is assumed: the
statements do not prove that a particular map, such as a parity-check matrix, satisfies it.

## Main results

* `Cslib.Code.injOn_syndrome_of_two_mul_lt_minDist`: below half the minimum distance, errors are
  determined by their syndromes.
* `Cslib.Code.existsUnique_codeword_iff_existsUnique_error`: a unique nearby codeword is the same
  as a unique low-weight error with the received syndrome.
* `Cslib.Code.isPerfectCode_iff_existsUnique_error`: the syndrome characterization of perfect codes.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], third printing 1981, Ch. 1, §4, pp. 15–17 (decoding by cosets, the
  syndrome, Theorem 5) and §5, pp. 18–19 (perfect codes).
-/

public section

namespace Cslib.Code

open TietavainenGolay

variable {ι A S : Type*} [AddGroup A] [DecidableEq A] {t n : ℕ}

/-- Coset labels distinguish all errors within a unique decoding radius. -/
theorem injOn_syndrome_of_two_mul_lt_minDist [Fintype ι] {C : Set (ι → A)} {σ : (ι → A) → S}
    (hσ : ∀ x y, σ x = σ y ↔ x - y ∈ C) (hd : 2 * (t : ℕ∞) < minDist C) :
    Set.InjOn σ {e | hammingNorm e ≤ t} := by
  intro e he f hf h
  have hz : (0 : ι → A) ∈ C := by simpa only [sub_self] using (hσ e e).mp rfl
  refine sub_eq_zero.mp (eq_of_hammingDist_le_of_two_mul_lt_minDist (w := -f) hd
    ((hσ e f).mp h) hz ?_ ?_)
  · rwa [← ForMathlib.hammingNorm_sub, sub_neg_eq_add, sub_add_cancel]
  · rwa [← ForMathlib.hammingNorm_sub, zero_sub, neg_neg]

/-- A received word determines exactly one nearby codeword iff its syndrome determines
exactly one error of weight at most `t`. Subtracting the error gives the codeword. -/
theorem existsUnique_codeword_iff_existsUnique_error [Fintype ι] {C : Set (ι → A)}
    {σ : (ι → A) → S} (hσ : ∀ x y, σ x = σ y ↔ x - y ∈ C) (w : ι → A) :
    (∃! c, c ∈ C ∧ hammingDist w c ≤ t) ↔
      ∃! e, σ e = σ w ∧ hammingNorm e ≤ t := by
  apply (Equiv.subLeft w).symm.existsUnique_congr
  intro c
  change _ ↔ σ (-c + w) = σ w ∧ hammingNorm (-c + w) ≤ t
  rw [eq_comm (a := σ _), hσ, sub_eq_add_neg, neg_add_rev, neg_neg, add_neg_cancel_left,
    ← hammingDist_eq_hammingNorm, hammingDist_comm]

/-- A perfect code has exactly one correctable error per attainable syndrome, and conversely. -/
theorem isPerfectCode_iff_existsUnique_error {C : Finset (Fin n → A)}
    {σ : (Fin n → A) → S} (hσ : ∀ x y, σ x = σ y ↔ x - y ∈ C) :
    IsPerfectCode t C ↔ ∀ s ∈ Set.range σ, ∃! e, σ e = s ∧ hammingNorm e ≤ t := by
  have h (w : Fin n → A) := existsUnique_codeword_iff_existsUnique_error
    (C := (C : Set (Fin n → A))) (t := t) hσ w
  rw [Set.forall_mem_range]
  exact forall_congr' h

end Cslib.Code
