/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Combinatorics.Hoeffding

/-!
# Choosing the right-hand sides of a Max 3-XOR instance

For any fixed list of equations, let `F z` record the parities predicted by assignment `z`.
Choosing the right-hand sides uniformly at random makes the fraction of equations satisfied by
each fixed assignment concentrate around one half. A union bound over assignments works as soon
as the number of equations is sufficiently large compared to the number of variables.

## Main results

* `exists_xor_signs` chooses one density `D` that works for every size `n` with `3 * n`
  variables and `D * n` equations. The prediction map can be arbitrary.

This is a standard application of Hoeffding's inequality.
-/

public section

namespace Cslib.Communication.Conical

open Finset Real
open scoped BigOperators

private theorem exists_low_agreement {N M : ℕ} (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ)
    (hsize : (N : ℝ) < 2 * γ ^ 2 * M)
    (F : (Fin N → Bool) → (Fin M → Bool)) :
    ∃ b : Fin M → Bool, ∀ z, (𝔼 i, if F z i = b i then (1 : ℝ) else 0) ≤ 1 / 2 + γ := by
  classical
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let bad (z : Fin N → Bool) := univ.filter fun b : Fin M → Bool =>
    (M : ℝ) / 2 + γ * M ≤ (#{i | F z i = b i} : ℝ)
  have hbad (z) : (#(bad z) : ℝ) ≤ 2 ^ M * exp (-(2 * γ ^ 2 * M)) := by
    have hs : 2 * (γ * M) ^ 2 / (M : ℝ) = 2 * γ ^ 2 * M := by field_simp
    simpa only [bad, Fintype.card_fin, hs] using
      BitString.card_filter_add_le_card_agree_le (F z) (mul_pos hγ hm).le
  have htwo : (2 : ℝ) ≤ exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hsmall : (2 : ℝ) ^ N < exp (2 * γ ^ 2 * M) := by
    refine (pow_le_pow_left₀ zero_le_two htwo N).trans_lt ?_
    rw [← exp_natCast_mul, mul_one]
    exact exp_lt_exp.mpr hsize
  have htotal : (#(univ.biUnion bad) : ℝ) < (Fintype.card (Fin M → Bool) : ℝ) := by
    calc
      _ ≤ ∑ z, (#(bad z) : ℝ) := by
        have hh : #(univ.biUnion bad) ≤ ∑ z, #(bad z) := card_biUnion_le
        exact_mod_cast hh
      _ ≤ ∑ _z : Fin N → Bool, (2 : ℝ) ^ M * exp (-(2 * γ ^ 2 * M)) :=
        sum_le_sum fun z _ => hbad z
      _ = (2 : ℝ) ^ N * (2 ^ M * exp (-(2 * γ ^ 2 * M))) := by simp
      _ < exp (2 * γ ^ 2 * M) * (2 ^ M * exp (-(2 * γ ^ 2 * M))) :=
        mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = _ := by
        rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        simp
  rw [← card_univ] at htotal
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp htotal)
  refine ⟨b, fun z => ?_⟩
  have hz : b ∉ bad z := fun hn => hb (mem_biUnion.mpr ⟨z, mem_univ _, hn⟩)
  simp only [bad, mem_filter, mem_univ, true_and, not_le] at hz
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fin]
  exact (div_le_iff₀ hm).mpr (by linarith)

/-- For any tolerance `γ > 0`, there is an integer `D ≥ 1` such that, for any prediction map
from assignments of `3 * n` variables to `D * n` bits, we can choose target bits so that no
assignment agrees with them on more than a `1 / 2 + γ` fraction of coordinates. -/
theorem exists_xor_signs {γ : ℝ} (hγ : 0 < γ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ F : (Fin (3 * n) → Bool) → (Fin (D * n) → Bool),
        ∃ b : Fin (D * n) → Bool, ∀ z,
          (𝔼 i, if F z i = b i then (1 : ℝ) else 0) ≤ 1 / 2 + γ := by
  obtain ⟨D, hD⟩ := exists_nat_gt (3 / (2 * γ ^ 2))
  have hDpos : (0 : ℝ) < D := lt_trans (by positivity) hD
  have hp := Nat.cast_pos.mp hDpos
  refine ⟨D, hp, fun n hn F => exists_low_agreement (Nat.mul_pos hp hn) hγ ?_ F⟩
  have ht := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * γ ^ 2)).mp hD
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm (2 * γ ^ 2)]
  exact mul_lt_mul_of_pos_right ht (Nat.cast_pos.mpr hn)

end Cslib.Communication.Conical
