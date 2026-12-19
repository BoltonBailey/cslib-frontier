/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Rat/Lemmas.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-!
# Clearing rational denominators

`Rat.clearDenom_entry` computes the integer obtained by scaling a rational by a multiple
of its denominator. `Cslib.ForMathlib.Rat.sum_den_dvd` and
`Cslib.ForMathlib.Rat.numerator_le_mul_den` bound denominators of finite rational sums and
numerators of bounded nonnegative rationals. They are shared by rational matrix,
linear-programming, and integer-programming reductions.
-/

public section

/-- Clearing a single rational denominator by multiplying with a multiple `d` of `q.den`. -/
theorem Rat.clearDenom_entry {q : ℚ} {d : ℕ} (hdvd : q.den ∣ d) :
    (d : ℚ) * q = ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.pos.ne'
  have hden_mul : ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  calc
    (d : ℚ) * q = ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) * q := by rw [hden_mul]
    _ = ((d / q.den : ℕ) : ℚ) * ((q.den : ℚ) * (q.num / (q.den : ℚ))) := by
          rw [Rat.num_div_den]; ring
    _ = ((d / q.den : ℕ) : ℚ) * (q.num : ℚ) := by rw [mul_div_cancel₀ _ hden_ne]
    _ = ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) := by
          simp only [Int.cast_mul, Int.cast_natCast]; ring

namespace Cslib.ForMathlib.Rat

open scoped BigOperators

/-- If every term in a finite rational sum has denominator dividing `D`, then the sum's reduced
denominator divides `D`. -/
theorem sum_den_dvd {ι : Type*} (s : Finset ι) (f : ι → ℚ) (D : ℕ)
    (h : ∀ i ∈ s, (f i).den ∣ D) : (∑ i ∈ s, f i).den ∣ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

/-- For `0 ≤ q ≤ n`, the reduced numerator magnitude satisfies `q.num.natAbs ≤ n * q.den`. -/
theorem numerator_le_mul_den {q : ℚ} {n : ℕ} (hq₀ : 0 ≤ q) (hq : q ≤ n) :
    q.num.natAbs ≤ n * q.den := by
  have hpos : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hr : (q.num : ℚ) / (q.den : ℚ) = q := q.num_div_den
  have H : (q.num : ℚ) ≤ (n : ℚ) * (q.den : ℚ) := (div_le_iff₀ hpos).1 (by rw [hr]; exact hq)
  have hi : q.num ≤ ((n * q.den : ℕ) : ℤ) := by exact_mod_cast H
  have hcast : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq₀)
  exact_mod_cast hcast ▸ hi

end Cslib.ForMathlib.Rat
