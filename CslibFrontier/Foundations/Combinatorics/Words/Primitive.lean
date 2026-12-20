/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.Power
public import Mathlib.Data.List.Rotate

import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# Primitive words

A finite word is *primitive* if it is nonempty and equals none of its nontrivial cyclic
rotations. Equivalently, it is nonempty and not a proper power `zⁿ = wordPow z n` (`n ≠ 1`) of
another word;
the equivalence uses the two-word defect theorem (`uv = vu` iff `u` and `v` are powers of a
common word). Every nonempty word is a power of a primitive word.

## Main definitions

* `Cslib.Combinatorics.Words.IsPrimitive`: nonempty words that equal no nontrivial rotation.

## Main results

* `Cslib.Combinatorics.Words.isPrimitive_iff_forall_wordPow`: a word is primitive iff it is
  nonempty and not a proper power.
* `Cslib.Combinatorics.Words.exists_isPrimitive_pow`: every nonempty word is a power of a
  primitive word.
* `Cslib.Combinatorics.Words.isPrimitive_of_count_eq_one`: a word in which some letter occurs
  exactly once is primitive.
-/

public section

namespace Cslib.Combinatorics.Words

variable {α : Type*}

/-- A nonempty finite word `w` is primitive if no nontrivial cyclic rotation equals `w`. -/
@[expose] def IsPrimitive (w : List α) : Prop :=
  0 < w.length ∧ ∀ k : ℕ, 0 < k → k < w.length → w.rotate k ≠ w

/-- A word is primitive iff it is nonempty and not a proper power of another word. -/
theorem isPrimitive_iff_forall_wordPow {w : List α} :
    IsPrimitive w ↔ w ≠ [] ∧ ∀ (z : List α) (n : ℕ), wordPow z n = w → n = 1 := by
  constructor
  · rintro ⟨hpos, hrot⟩
    refine ⟨List.ne_nil_of_length_pos hpos, fun z n hzn => ?_⟩
    subst hzn
    rw [wordPow_length] at hpos hrot
    obtain _ | _ | n := n
    · simp at hpos
    · rfl
    · have hz : 0 < z.length := Nat.pos_of_mul_pos_left hpos
      have hlt : z.length < (n + 1 + 1) * z.length := by
        have := Nat.mul_le_mul_right z.length (show 2 ≤ n + 1 + 1 by omega)
        omega
      refine (hrot z.length hz hlt ?_).elim
      rw [wordPow, List.replicate_succ, List.flatten_cons, List.rotate_append_length_eq]
      exact ((append_eq_append_comm_iff_exists_common_root _ _).mpr
        ⟨z, 1, n + 1, by simp, rfl⟩).symm
  · rintro ⟨hne, hpow⟩
    refine ⟨List.length_pos_of_ne_nil hne, fun k hk0 hkl hrot => ?_⟩
    rw [List.rotate_eq_drop_append_take hkl.le] at hrot
    obtain ⟨t, i, j, hi, hj⟩ := (append_eq_append_comm_iff_exists_common_root
      (w.take k) (w.drop k)).mp (by rw [List.take_append_drop]; exact hrot.symm)
    have hij := hpow t (i + j) (by
      rw [wordPow, List.replicate_add, List.flatten_append, ← hi, ← hj, List.take_append_drop])
    have hilen := congrArg List.length hi
    have hjlen := congrArg List.length hj
    rw [show (List.replicate i t).flatten = wordPow t i from rfl, wordPow_length,
      List.length_take] at hilen
    rw [show (List.replicate j t).flatten = wordPow t j from rfl, wordPow_length,
      List.length_drop] at hjlen
    rcases Nat.add_eq_one_iff.mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- A word in which some letter occurs exactly once is primitive. -/
theorem isPrimitive_of_count_eq_one [BEq α] {w : List α} {a : α} (h : w.count a = 1) :
    IsPrimitive w := by
  refine isPrimitive_iff_forall_wordPow.mpr ⟨?_, fun z n hzn => ?_⟩
  · rintro rfl
    simp at h
  · rw [← hzn, wordPow_count] at h
    exact Nat.eq_one_of_mul_eq_one_right h

/-- Every nonempty word is a power of a primitive word. -/
theorem exists_isPrimitive_pow {w : List α} (hw : w ≠ []) :
    ∃ z, IsPrimitive z ∧ ∃ n, w = wordPow z n := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hprim : IsPrimitive w
    · exact ⟨w, hprim, 1, by simp [wordPow]⟩
    simp only [isPrimitive_iff_forall_wordPow, hw, ne_eq, not_false_eq_true, true_and,
      not_forall] at hprim
    obtain ⟨z, n, hzn, hn1⟩ := hprim
    have hz : z ≠ [] := by
      rintro rfl
      exact hw (by simpa [wordPow] using hzn.symm)
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hw (by simpa [wordPow] using hzn.symm)
    have hlt : z.length < k := by
      rw [← hlen, ← hzn, wordPow_length]
      have := List.length_pos_of_ne_nil hz
      calc z.length < 2 * z.length := by omega
        _ ≤ n * z.length := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨y, hy, m, rfl⟩ := ih _ hlt hz rfl
    exact ⟨y, hy, m * n, by rw [← hzn, wordPow_mul]⟩

end Cslib.Combinatorics.Words
