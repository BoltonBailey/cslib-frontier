/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Models
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.NarrowClauses
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.WideClauses
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A linear bound on the signed weight of a model count

For a CNF with `t` clauses and `z` models on `n` declared variables, write `ρ = z * 2^(t-n)`.
After splitting on coordinates, choose a largest subfamily of `r` clauses each fixing at
most `r` free bits. This subfamily uses at most `r²` bits. Inclusion-exclusion over the
other clauses bounds the signed weight by `(⌊r²/2⌋ + 1) * 2^(t-r)`. Maximality lets us
remove the other clauses one at a time in order of decreasing width. Their total loss
in model density is small enough to retain the factor `2^(t-r)` up to a constant.

## Main results

* `signedWeight_le_twice_normalizedCount` bounds signed weight by `2 * ρ`.
* `binaryRuns_le_twice_normalizedCount` gives the same bound on the number of binary runs.
-/

namespace Cslib.BitString.SubcubePartition

open Finset

/-- The exponential growth of the contribution from the narrow clauses
pays for the quadratic bound on their number of active bits. -/
private theorem narrow_factor (r : ℕ) :
    ((r ^ 2 / 2 + 1 : ℕ) : ℚ) ≤ 2 * (3 / 2) ^ r * (1 - 1 / 2 ^ (r + 1)) := by
  have main (n : ℕ) (hn : 4 ≤ n) :
      (n : ℚ) ^ 2 / 2 + 1 ≤ 2 * (3 / 2) ^ n * (1 - 1 / 2 ^ (n + 1)) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h : (4 : ℚ) ≤ n := by exact_mod_cast hn
      have hstep : ((n : ℚ) + 1) ^ 2 / 2 + 1 ≤ 3 / 2 * ((n : ℚ) ^ 2 / 2 + 1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α := ℚ) n)]
      have hp : (1 : ℚ) / 2 ^ (n + 1 + 1) ≤ 1 / 2 ^ (n + 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      push_cast
      refine hstep.trans ((mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℚ) ≤ 3 / 2)).trans ?_)
      rw [← mul_assoc, show (3 / 2 : ℚ) * (2 * (3 / 2) ^ n) = 2 * (3 / 2) ^ (n + 1) by
        rw [pow_succ]
        ring]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) (by positivity)
  by_cases hr : 4 ≤ r
  · apply le_trans _ (main r hr)
    have hq : ((r ^ 2 / 2 : ℕ) : ℚ) * 2 ≤ (r : ℚ) ^ 2 := by
      exact_mod_cast Nat.div_mul_le_self (r ^ 2) 2
    cast_linarith
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : Finset (PartialAssignment ι)} {d : PartialAssignment ι}

private theorem NoSplit.linear (h : NoSplit d P) (hne : (slice d P).Nonempty) :
    (Nat.signedWeight (slice d P).card : ℚ) ≤ 2 * ratio d P := by
  classical
  let S := P.powerset.filter fun A => ∀ c ∈ A, sliceWidth d c ≤ A.card
  have hs : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨A, ha, hmax⟩ := S.exists_max_image card hs
  obtain ⟨hap, hn⟩ := mem_filter.mp ha
  have hA := mem_powerset.mp hap
  have hw (B) (hB : B ⊆ P) (hlt : A.card < B.card) :
      ∃ c ∈ B, B.card < sliceWidth d c := by
    by_contra! hb
    exact hlt.not_ge (hmax B (mem_filter.mpr ⟨mem_powerset.mpr hB, hb⟩))
  have hweight :
      Nat.signedWeight (slice d P).card ≤ 2 ^ (P.card - A.card) * (A.card ^ 2 / 2 + 1) := by
    rw [← card_sdiff_of_subset hA]
    have he (e : PartialAssignment ι) (he : e.free ⊆ d.free) :
        Nat.signedWeight (slice e A).card ≤ A.card ^ 2 / 2 + 1 := by
      apply signedWeight_slice_le_of_narrow
      exact fun c hc => (card_le_card (sdiff_subset_sdiff he Subset.rfl)).trans (hn c hc)
    simpa only [sdiff_union_of_subset hA] using signedWeight_slice_union_le d (P \ A) A he
  have hl := h.wide_lower hne (card_le_card hA) hw
  calc
    _ ≤ (2 : ℚ) ^ (P.card - A.card) * ((A.card ^ 2 / 2 + 1 : ℕ) : ℚ) := by exact_mod_cast hweight
    _ ≤ _ := by
      have hg := mul_le_mul_of_nonneg_left (narrow_factor A.card)
        (by positivity : 0 ≤ (2 : ℚ) ^ (P.card - A.card))
      linarith only [hg, hl]

/-- The signed weight of the model count is at most twice its normalized count.
This uses every declared bit, including unused ones, and allows overlapping cells. -/
public theorem signedWeight_le_twice_normalizedCount (P : Finset (PartialAssignment ι)) :
    (Nat.signedWeight (models P).card : ℚ) ≤ 2 * normalizedCount P := by
  refine model_induction (M := fun m r => (Nat.signedWeight m : ℚ) ≤ 2 * r)
    (by simp) ?_ (fun h hne => h.linear hne) P
  intro m n r s _ _ hm hn
  have h : (Nat.signedWeight (m + n) : ℚ) ≤ Nat.signedWeight m + (Nat.signedWeight n : ℚ) := by
    exact_mod_cast Nat.signedWeight_add_le m n
  linarith

/-- The number of maximal runs of ones in the binary model count satisfies
the same linear bound as its signed weight. -/
public theorem binaryRuns_le_twice_normalizedCount (P : Finset (PartialAssignment ι)) :
    (Nat.binaryRuns (models P).card : ℚ) ≤ 2 * normalizedCount P :=
  (Nat.cast_le.mpr (Nat.binaryRuns_le_signedWeight _)).trans
    (signedWeight_le_twice_normalizedCount P)

end Cslib.BitString.SubcubePartition
