/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Probability.BitString.AffineHash
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise-Independent Affine-Hash Support-Size Estimator

This module defines the zero-hitting probability `affineHashHitProb R j T` of a uniformly random
`j`-bit affine hash function on a finite set `T ⊆ BitString R` and proves that summing this
probability over `j = 0, ..., R` estimates `⌊log₂ |T|⌋` within `[-1, +3]`.

## Main definitions

* `Cslib.Probability.affineHashHitProb`: exact probability that a
  uniformly random `j`-bit affine hash sends some element of `T ⊆ BitString R` to `0^j`.

## Main results

* `Cslib.Probability.affineHashHitProb_empty`
* `Cslib.Probability.affineHashHitSum_bounds`:
  `⌊log₂ #T⌋ - 1 ≤ ∑_{j=0}^R Pr[0 ∈ h_j(T)] ≤ ⌊log₂ #T⌋ + 3` for every nonempty `T ⊆ BitString R`.
-/

public section

namespace Cslib.Probability

open Finset Cslib Cslib.BitString
open scoped BigOperators NNReal

/-! ### : Pairwise-Independent Affine-Hash Support-Size Estimator -/

/-- Exact real probability that a uniformly random `j`-bit affine hash sends some element of
`T ⊆ BitString R` to `0^j`. -/
@[expose] noncomputable def affineHashHitProb (R j : ℕ) (T : Finset (BitString R)) : ℝ :=
  ((Finset.dens {seed : (Fin j → BitString R) × BitString j |
      (fun _ => false) ∈ T.image (Cslib.BitString.LinearHash.affineHash seed)} : ℚ≥0) : ℝ)

/-- `affineHashHitProb R j T` is `0` when `T = ∅`. -/
theorem affineHashHitProb_empty (R j : ℕ) : affineHashHitProb R j ∅ = 0 := by
  simp [affineHashHitProb]

/-- **Affine-hash support-size estimator**: for every nonempty `T ⊆ BitString R`,
`⌊log₂ #T⌋ - 1 ≤ ∑_{j=0}^R Pr[0 ∈ affineHash_j(T)] ≤ ⌊log₂ #T⌋ + 3`. -/
theorem affineHashHitSum_bounds (R : ℕ) {T : Finset (BitString R)} (hT : T.Nonempty) :
    (Nat.log 2 #T : ℝ) - 1 ≤ (∑ j : Fin (R + 1), affineHashHitProb R j.val T) ∧
      (∑ j : Fin (R + 1), affineHashHitProb R j.val T) ≤ (Nat.log 2 #T : ℝ) + 3 := by
  set L := Nat.log 2 #T
  have hL_le_R : L ≤ R := by
    have hT_le : #T ≤ 2 ^ R := by simpa using Finset.card_le_univ T
    simpa [Nat.log_pow one_lt_two] using Nat.log_mono_right (b := 2) hT_le
  have h2L_le : (2 : ℝ) ^ L ≤ (#T : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hT.card_pos.ne'
  have hT_lt_2L1 : (#T : ℝ) < (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two #T
  have hprob_bd (j : ℕ) : 0 ≤ affineHashHitProb R j T ∧ affineHashHitProb R j T ≤ 1 := by
    refine ⟨NNRat.cast_nonneg _, ?_⟩
    dsimp only [affineHashHitProb]
    exact_mod_cast Finset.dens_le_one
  have hprob_le (j : ℕ) : affineHashHitProb R j T ≤ (#T : ℝ) / (2 : ℝ) ^ j := by
    have hq := (LinearHash.isPairwiseIndependentHash_affineHash j R).dens_filter_mem_image_le T
      (fun _ => false)
    simpa [affineHashHitProb, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      (NNRat.cast_le (K := ℝ)).mpr hq
  have hprob_ge (j : ℕ) : 1 - (2 : ℝ) ^ j / (#T : ℝ) ≤ affineHashHitProb R j T := by
    let p : (Fin j → BitString R) × BitString j → Prop :=
      fun seed => (fun _ => false) ∈ T.image (LinearHash.affineHash seed)
    have hq := (LinearHash.isPairwiseIndependentHash_affineHash j R).dens_filter_notMem_image_le
      hT (fun _ => false)
    have hmiss : ((Finset.dens {seed | ¬ p seed} : ℚ≥0) : ℝ) ≤ (2 : ℝ) ^ j / (#T : ℝ) := by
      simpa [p, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        (NNRat.cast_le (K := ℝ)).mpr hq
    have hsplit : affineHashHitProb R j T + ((Finset.dens {seed | ¬ p seed} : ℚ≥0) : ℝ) = 1 := by
      dsimp only [affineHashHitProb]
      exact_mod_cast
        (Finset.dens_filter_add_dens_filter_not_eq_dens (s := Finset.univ) p).trans Finset.dens_univ
    linarith
  rw [Fin.sum_univ_eq_sum_range (fun j => affineHashHitProb R j T)]
  constructor
  · have hgeom : ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (L + 1) - 1 := by
      linarith [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (L + 1)]
    have hdiv : ((2 : ℝ) ^ (L + 1) - 1) / (#T : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hT.card_pos)]
      rw [pow_succ']
      linarith
    calc (L : ℝ) - 1
        ≤ (L + 1 : ℝ) - ((2 : ℝ) ^ (L + 1) - 1) / (#T : ℝ) := by linarith
      _ = ∑ j ∈ Finset.range (L + 1), (1 - (2 : ℝ) ^ j / (#T : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            ← Finset.sum_div, hgeom, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.range (L + 1), affineHashHitProb R j T :=
          Finset.sum_le_sum fun j _ => hprob_ge j
      _ ≤ ∑ j ∈ Finset.range (R + 1), affineHashHitProb R j T :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ => (hprob_bd j).1
  · rw [show R + 1 = (L + 1) + (R - L) by omega, Finset.sum_range_add]
    have hhead : ∑ j ∈ Finset.range (L + 1), affineHashHitProb R j T ≤ (L : ℝ) + 1 :=
      (Finset.sum_le_sum fun j _ => (hprob_bd j).2).trans_eq (by simp)
    have htail : ∑ k ∈ Finset.range (R - L), affineHashHitProb R (L + 1 + k) T ≤ 2 := by
      calc ∑ k ∈ Finset.range (R - L), affineHashHitProb R (L + 1 + k) T
          ≤ ∑ k ∈ Finset.range (R - L), (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k _ => (hprob_le (L + 1 + k)).trans ?_
            rw [pow_add, one_div_pow, div_le_iff₀ (by positivity)]
            field_simp
            linarith
        _ ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (R - L) := by positivity
            linarith [show ((1 / 2 : ℝ) ^ (R - L) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (R - L) by ring]
    linarith

end Cslib.Probability
