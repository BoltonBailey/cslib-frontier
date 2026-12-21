/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Data.Nat.MasterTheoremAsymptotics
import CslibFrontier.Algorithms.Lean.Query.Arith.Karatsuba.Cost
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound

/-!
# Tests for the master theorem

Each case of the master theorem applied to concrete recurrences (both `O` upper bounds and matching
`Θ` bounds): merge sort's query comparison bound `Cslib.Query.mergeSortCountBound` (case 2),
Karatsuba's multiplication count (case 1 with `d = 0`), a Strassen-shaped recurrence (case 1,
`Θ(n ^ log₂ 7)`), a floor recurrence via `DivideConquerEq.of_div` (case 1 and case 2), a
binary-search recurrence (case 2 with `d = 0`), a base-`3` recurrence (case 3 polynomial), and
non-polynomial case-3 recurrences under the general regularity condition (`n (⌊log₂ n⌋ + 1)`,
`n² (⌊log₂ n⌋ + 1)`, `2 ^ n`, eventual regularity for `(n + 5)²`, and `a = 0`). Negative and
boundary witnesses show the hypotheses are not vacuous and why `b ≤ n₀ + 1` is needed for case-1
lower bounds.
-/

namespace CslibFrontierTests.MasterTheorem

open Nat
open Cslib.ForMathlib.Nat (DivideConquerBound DivideConquerLower DivideConquerEq
  RegularityCondition)
open Cslib.ForMathlib.Nat.DivideConquerBound
  (le_mul_rpow isBigO_rpow isBigO_pow_mul_log isBigO_pow isBigO_of_regular)
open Cslib.ForMathlib.Nat.DivideConquerEq
  (isTheta_rpow isTheta_pow_mul_log isTheta_of_regular isTheta_pow)

/-! ### Merge sort: case 2 -/

theorem mergeSort_bound : DivideConquerBound Cslib.Query.mergeSortCountBound
    2 2 1 0 fun n => 1 * n ^ 1 := by
  refine ⟨fun n hn => ?_, fun n hn S hS => ?_⟩
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have e := Cslib.Query.mergeSortCountBound_add_two k
    have h1 := hS ((k + 2) / 2) (by omega)
    have h2 := hS ((k + 2 - 1) / 2 + 1) (by omega)
    rw [show (k + 2 - 1) / 2 + 1 = (k + 3) / 2 by omega] at h2
    rw [pow_one, one_mul]
    omega

/-- Merge sort makes at most `2 n ⌈log₂ n⌉` comparisons from the generic master theorem
(`Cslib.Query.mergeSortCountBound_le_mul_clog` in `CountBound.lean` gives the sharp `n ⌈log₂ n⌉`
by strong induction; the generic theorem loses the factor `b` from `b ^ ⌈log_b n⌉ ≤ b n`). -/
example (n : ℕ) (hn : n ≠ 0) :
    Cslib.Query.mergeSortCountBound n ≤ 2 * n * clog 2 n := by
  have := mergeSort_bound.le_mul_pow_mul_clog (by norm_num) (by norm_num) le_rfl (by norm_num) hn
  simp only [pow_one, one_mul, zero_add] at this
  linarith

example : (fun n => (Cslib.Query.mergeSortCountBound n : ℝ)) =O[Filter.atTop]
    fun n => (n : ℝ) ^ 1 * Real.log n :=
  isBigO_pow_mul_log mergeSort_bound (by norm_num) (by norm_num)

/-! ### Karatsuba: case 1 with `d = 0` -/

/-- The multiplication count `M(n) = M(⌊n/2⌋) + 2 M(⌈n/2⌉)` of Karatsuba's algorithm. Both
subproblems have size at most `⌈n/2⌉`, so it is a case-1 instance with `a = 3` and `f = 0`. -/
theorem mulCount_bound : DivideConquerBound Cslib.Query.Karatsuba.mulCount 3 2 1 1
    fun n => 0 * n ^ 0 := by
  refine ⟨fun n hn => ?_, fun n hn S hS => ?_⟩
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp only [Cslib.Query.Karatsuba.mulCount_zero, Nat.zero_le]
    · simp only [Cslib.Query.Karatsuba.mulCount_one, le_refl]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [Cslib.Query.Karatsuba.mulCount]
    simp only [zero_mul, add_zero]
    have h1 := hS ((k + 2) / 2) (by omega)
    have h2 := hS (k + 2 - (k + 2) / 2) (by omega)
    omega

/-- The generic theorem recovers `Karatsuba.mulCount_le_pow_clog`. -/
example (n : ℕ) : Cslib.Query.Karatsuba.mulCount n ≤ 3 ^ clog 2 n := by
  have := mulCount_bound.sub_mul_le_pow_clog (by norm_num) (by norm_num) le_rfl n
  norm_num at this
  omega

example : (fun n => (Cslib.Query.Karatsuba.mulCount n : ℝ)) =O[Filter.atTop]
    fun n => (n : ℝ) ^ Real.logb 2 3 := by
  simpa using isBigO_rpow mulCount_bound (by norm_num) (by norm_num)

example : (fun n => (Cslib.Query.Karatsuba.mulCount n : ℝ)) =Θ[Filter.atTop]
    fun n => (n : ℝ) ^ Real.logb 2 3 :=
  Cslib.Query.Karatsuba.mulCount_isTheta

/-! ### A Strassen-shaped recurrence: case 1 (`Θ`) -/

/-- `T(n) = 7 T(⌈n/2⌉) + n²`, `T(0) = 0`, `T(1) = 1`. -/
def strassenT : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 7 * strassenT ((n + 3) / 2) + (n + 2) ^ 2
termination_by n => n

example : strassenT 4 = 93 := by simp [strassenT]

theorem strassenT_eq : DivideConquerEq strassenT 7 2 1 1 1 fun n => 1 * n ^ 2 :=
  DivideConquerEq.of_ceilDiv (by norm_num)
    (fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [strassenT])
    (fun n _ hn => by obtain rfl : n = 1 := (by omega); simp [strassenT])
    (fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [strassenT, one_mul, show k + 2 + 2 - 1 = k + 3 by omega])

theorem strassenT_bound : DivideConquerBound strassenT 7 2 1 1 fun n => 1 * n ^ 2 :=
  strassenT_eq.upper

/-- `3 T(n) ≤ 7 · 7 ^ ⌈log₂ n⌉`. -/
example (n : ℕ) : 3 * strassenT n ≤ 7 * 7 ^ clog 2 n := by
  have := strassenT_bound.sub_mul_le_pow_clog (by norm_num) (by norm_num) le_rfl n
  norm_num at this
  omega

/-- `T(n) ≤ (7/3) · 7 · n ^ log₂ 7` for `n ≠ 0`. -/
example (n : ℕ) (hn : n ≠ 0) :
    (strassenT n : ℝ) ≤ (1 + 4 / 3) * 7 * (n : ℝ) ^ Real.logb 2 7 := by
  have := le_mul_rpow strassenT_bound (by norm_num) le_rfl (by norm_num) hn
  norm_num at this ⊢
  linarith

example : (fun n => (strassenT n : ℝ)) =Θ[Filter.atTop] fun n => (n : ℝ) ^ Real.logb 2 7 :=
  isTheta_rpow strassenT_eq (by norm_num) (by norm_num) le_rfl (by norm_num)

/-! ### Binary search and `n log n` floor recurrence: case 2 (`Θ`) -/

/-- `T(n) = T(⌈n/2⌉) + 1`, `T(0) = T(1) = 0`. -/
def bsT : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => bsT ((n + 3) / 2) + 1
termination_by n => n

theorem bsT_eq : DivideConquerEq bsT 1 2 1 0 0 fun n => 1 * n ^ 0 :=
  DivideConquerEq.of_ceilDiv (by norm_num)
    (fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [bsT])
    (fun _ _ _ => Nat.zero_le _)
    (fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [bsT, pow_zero, one_mul, one_mul, show k + 2 + 2 - 1 = k + 3 by omega])

theorem bsT_bound : DivideConquerBound bsT 1 2 1 0 fun n => 1 * n ^ 0 :=
  bsT_eq.upper

example (n : ℕ) (hn : n ≠ 0) : bsT n ≤ clog 2 n := by
  simpa using bsT_bound.le_mul_pow_mul_clog le_rfl (by norm_num) le_rfl (by norm_num) hn

/-- Case 2 `Θ` works with `a = 1`, `b = 2`, `d = 0`, and `Tmin = 0`. -/
example : (fun n => (bsT n : ℝ)) =Θ[Filter.atTop] fun n => (n : ℝ) ^ 0 * Real.log n :=
  isTheta_pow_mul_log bsT_eq (by norm_num) le_rfl le_rfl (by norm_num)

/-- Floor recurrence `T(n) = 2 T(⌊n/2⌋) + n`, `T(0) = T(1) = 0`, exercising
`DivideConquerEq.of_div` and case 2 `Θ(n log n)`. -/
def nlognT : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 2 * nlognT ((n + 2) / 2) + (n + 2)
termination_by n => n

theorem nlognT_eq : DivideConquerEq nlognT 2 2 1 0 0 fun n => 1 * n ^ 1 :=
  DivideConquerEq.of_div (by norm_num)
    (fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [nlognT])
    (fun _ _ _ => Nat.zero_le _)
    (fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [nlognT, pow_one, one_mul])

example : (fun n => (nlognT n : ℝ)) =Θ[Filter.atTop] fun n => (n : ℝ) ^ 1 * Real.log n :=
  isTheta_pow_mul_log nlognT_eq (by norm_num) le_rfl le_rfl (by norm_num)

/-! ### Base `3`: case 3 polynomial (`Θ`) -/

/-- `T(n) = 2 T(⌈n/3⌉) + n`, `T(0) = 0`, `T(1) = 1`. -/
def t3 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * t3 ((n + 4) / 3) + (n + 2)
termination_by n => n

theorem t3_eq : DivideConquerEq t3 2 3 1 1 1 fun n => 1 * n ^ 1 :=
  DivideConquerEq.of_ceilDiv (by norm_num)
    (fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [t3])
    (fun n _ hn => by obtain rfl : n = 1 := (by omega); simp [t3])
    (fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [t3, pow_one, one_mul, show k + 2 + 3 - 1 = k + 4 by omega])

theorem t3_bound : DivideConquerBound t3 2 3 1 1 fun n => 1 * n ^ 1 :=
  t3_eq.upper

/-- `T(n) ≤ 12 n` for `n ≠ 0`. -/
example (n : ℕ) (hn : n ≠ 0) : t3 n ≤ 12 * n := by
  have := t3_bound.pow_sub_mul_le_mul_pow (by norm_num) (by norm_num) le_rfl hn
  norm_num at this
  omega

example : (fun n => (t3 n : ℝ)) =O[Filter.atTop] fun n => (n : ℝ) ^ 1 :=
  isBigO_pow t3_bound (by norm_num) (by norm_num)

/-- Case 3 `IsBigO` also handles `a = 0` and `n₀ = 0`. -/
example : (fun n => ((n ^ 2 : ℕ) : ℝ)) =O[Filter.atTop] fun n => (n : ℝ) ^ 2 := by
  have h : DivideConquerBound (fun n => n ^ 2) 0 2 0 0 fun n => 1 * n ^ 2 :=
    ⟨fun n hn => by simp [Nat.le_zero.mp hn], fun n _ _ _ => by simp⟩
  exact isBigO_pow h (by norm_num) (by norm_num)

/-- Case 3 `Θ` does not require `b ≤ n₀ + 1`: here `b = 3` and `n₀ = 1`. -/
example : (fun n => (t3 n : ℝ)) =Θ[Filter.atTop] fun n => (n : ℝ) ^ 1 :=
  isTheta_pow t3_eq (by norm_num) le_rfl (by norm_num)

/-! ### Case 3 under the general regularity condition (non-polynomial driving terms) -/

/-- `T(n) = T(⌊n/2⌋) + n (⌊log₂ n⌋ + 1)` (`a = 1`, `b = 2`). -/
def regNLogN : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => regNLogN ((n + 2) / 2) + (n + 2) * (Nat.log 2 (n + 2) + 1)
termination_by n => n

theorem regNLogN_reg :
    RegularityCondition (fun n => n * (Nat.log 2 n + 1)) 1 2 1 1 2 := by
  refine ⟨by norm_num, fun x y hxy => Nat.mul_le_mul hxy (Nat.add_le_add_right
    (Nat.log_mono_right hxy) 1), fun n _ => ?_⟩
  rw [mul_one, one_mul, ← mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

theorem regNLogN_eq :
    DivideConquerEq regNLogN 1 2 1 1 1 fun n => n * (Nat.log 2 n + 1) :=
  DivideConquerEq.of_div (by norm_num)
    (fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [regNLogN])
    (fun n _ hn => by obtain rfl : n = 1 := (by omega); simp [regNLogN])
    (fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [regNLogN, one_mul])

/-- Explicit `ℕ` bound from `sub_mul_le_of_regular` for `f(n) = n (⌊log₂ n⌋ + 1)`. -/
example {n : ℕ} (hn : 1 < n) :
    4 * regNLogN n ≤ 13 * (n * (Nat.log 2 n + 1)) := by
  have h := regNLogN_eq.upper.sub_mul_le_of_regular regNLogN_reg le_rfl (by norm_num) le_rfl hn
  have h2 : 2 * (Nat.log 2 2 + 1) = 4 := by decide
  rw [h2] at h
  omega

/-- `T(n) = Θ(n (⌊log₂ n⌋ + 1))` by general case 3 regularity. -/
example : (fun n => (regNLogN n : ℝ)) =Θ[Filter.atTop]
    fun n => ((n * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
  refine isTheta_of_regular regNLogN_eq (by norm_num) regNLogN_reg.mono ⟨1, by decide⟩
    (c := 1 / 2) (by norm_num) ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with n hn
  have h := regNLogN_reg.step n hn
  have h' : ((2 * 1 * (n / 2 * (Nat.log 2 (n / 2) + 1)) : ℕ) : ℝ) ≤
      ((1 * (n * (Nat.log 2 n + 1)) : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at h' ⊢
  linarith

/-- `T(n) = 2 T(⌈n/2⌉) + n² (⌊log₂ n⌋ + 1)` (`a = 2`, `b = 2`). -/
def regSqLogN : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * regSqLogN ((n + 3) / 2) + (n + 2) ^ 2 * (Nat.log 2 (n + 2) + 1)
termination_by n => n

theorem regSqLogN_eq :
    DivideConquerEq regSqLogN 2 2 1 1 1 fun n => n ^ 2 * (Nat.log 2 n + 1) :=
  DivideConquerEq.of_ceilDiv (by norm_num)
    (fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [regSqLogN])
    (fun n _ hn => by obtain rfl : n = 1 := (by omega); simp [regSqLogN])
    (fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [regSqLogN, show k + 2 + 2 - 1 = k + 3 by omega])

/-- `T(n) = Θ(n² (⌊log₂ n⌋ + 1))` with `a = 2`, `b = 2` by general case 3 regularity. -/
example : (fun n => (regSqLogN n : ℝ)) =Θ[Filter.atTop]
    fun n => ((n ^ 2 * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
  refine isTheta_of_regular regSqLogN_eq (by norm_num)
    (fun x y hxy => Nat.mul_le_mul (Nat.pow_le_pow_left hxy 2)
      (Nat.add_le_add_right (Nat.log_mono_right hxy) 1))
    ⟨1, by decide⟩ (c := 1 / 2) (by norm_num) ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with n _
  have h1 : 4 * (n / 2) ^ 2 ≤ n ^ 2 := by
    have : 2 * (n / 2) ≤ n := by omega
    calc 4 * (n / 2) ^ 2 = (2 * (n / 2)) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left this 2
  have h2 : 4 * ((n / 2) ^ 2 * (Nat.log 2 (n / 2) + 1)) ≤ n ^ 2 * (Nat.log 2 n + 1) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  have h3 : ((4 * ((n / 2) ^ 2 * (Nat.log 2 (n / 2) + 1)) : ℕ) : ℝ) ≤
      ((n ^ 2 * (Nat.log 2 n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h2
  push_cast at h3 ⊢
  linarith

/-- Super-polynomial driving term `T(n) = T(⌈n/2⌉) + 2 ^ n`, exercising exact ceiling unrolling
without overshooting `n` to `n₀ b ^ k`. -/
def regExp : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => regExp ((n + 3) / 2) + 2 ^ (n + 2)
termination_by n => n

theorem regExp_eq : DivideConquerEq regExp 1 2 1 2 2 fun n => 2 ^ n :=
  DivideConquerEq.of_ceilDiv (by norm_num)
    (fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [regExp])
    (fun n _ hn => by obtain rfl : n = 1 := (by omega); simp [regExp])
    (fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [regExp, one_mul, show k + 2 + 2 - 1 = k + 3 by omega])

example : (fun n => (regExp n : ℝ)) =Θ[Filter.atTop] fun n => ((2 ^ n : ℕ) : ℝ) := by
  refine isTheta_of_regular regExp_eq (by norm_num)
    (fun _ _ h => Nat.pow_le_pow_right (by norm_num) h) ⟨0, by decide⟩ (c := 1 / 2) (by norm_num) ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with n hn
  have hnat : 2 * 2 ^ (n / 2) ≤ 2 ^ n := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hreal : ((2 * 2 ^ (n / 2) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hreal ⊢
  linarith

/-- Eventual regularity: `f(n) = (n + 5)²` fails `2 f(⌊n/2⌋) ≤ (3/4) f(n)` at `n = 2` (`72 > 36.75`)
but satisfies it for `n ≥ 40`, exercising threshold raising in `isTheta_of_regular`. -/
def regShifted : ℕ → ℕ
  | 0 => 0
  | 1 => 36
  | n + 2 => 2 * regShifted ((n + 2) / 2) + (n + 7) ^ 2
termination_by n => n

theorem regShifted_eq : DivideConquerEq regShifted 2 2 1 36 36 fun n => (n + 5) ^ 2 :=
  DivideConquerEq.of_div (by norm_num)
    (fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [regShifted])
    (fun n _ hn => by obtain rfl : n = 1 := (by omega); simp [regShifted])
    (fun n hn => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [regShifted])

example : (fun n => (regShifted n : ℝ)) =Θ[Filter.atTop] fun n => (((n + 5) ^ 2 : ℕ) : ℝ) := by
  refine isTheta_of_regular regShifted_eq (by norm_num)
    (fun _ _ h => Nat.pow_le_pow_left (by omega) 2) ⟨0, by decide⟩ (c := 3 / 4) (by norm_num) ?_
  filter_upwards [Filter.eventually_ge_atTop 40] with n hn
  have h1 : 8 * (n / 2 + 5) ^ 2 ≤ 3 * (n + 5) ^ 2 := by
    have hdiv : 2 * (n / 2) + 10 ≤ n + 10 := by omega
    calc 8 * (n / 2 + 5) ^ 2 = 2 * (2 * (n / 2) + 10) ^ 2 := by ring
      _ ≤ 2 * (n + 10) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdiv 2)
      _ ≤ 3 * (n + 5) ^ 2 := by nlinarith
  have h2 : ((8 * (n / 2 + 5) ^ 2 : ℕ) : ℝ) ≤ ((3 * (n + 5) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h1
  push_cast at h2 ⊢
  linarith

/-- Boundary `a = 0` in `Cslib.ForMathlib.Nat.DivideConquerBound.isBigO_of_regular`. -/
example : (fun n => ((n + 1 : ℕ) : ℝ)) =O[Filter.atTop] fun n => ((n + 1 : ℕ) : ℝ) := by
  have hb : DivideConquerBound (fun n => n + 1) 0 2 1 2 fun n => n + 1 :=
    ⟨fun _ _ => by omega, fun _ _ _ _ => by simp⟩
  exact isBigO_of_regular hb (by norm_num) (fun _ _ h => Nat.add_le_add_right h 1) ⟨0, by decide⟩
    (c := 1 / 2) (by norm_num)
    (Filter.Eventually.of_forall fun n => by simp only [Nat.cast_zero, zero_mul]; positivity)

/-! ### Non-vacuity and model-boundary witnesses -/

/-- `n²` does not satisfy `T n ≤ T(⌈n/2⌉)`: at `n = 2` it would give `4 ≤ 1`. -/
example : ¬ DivideConquerBound (fun n => n ^ 2) 1 2 1 1 fun n => 0 * n ^ 0 := by
  intro h
  have := h.step 2 (by norm_num) 1 fun m hm =>
    (Nat.pow_le_pow_left (by omega : m ≤ 1) 2).trans (by norm_num)
  norm_num at this

/-- Case 2 (`a = b = 2`, `f(n) = n`) violates `RegularityCondition` with `p = 1, q = 2` at `n = 2`:
`2 * 2 * (2 / 2) = 4 > 2 = 1 * 2`. -/
example : ¬ RegularityCondition (fun n => n) 2 2 1 1 2 := by
  intro h
  have := h.step 2 (by norm_num)
  norm_num at this

/-- The constant-zero function violates `DivideConquerLower` with `T₀ = 1` at `n = 1`. -/
example : ¬ DivideConquerLower (fun _ => 0) 2 2 1 1 fun _ => 0 := by
  intro h
  have := h.base 1 le_rfl le_rfl
  omega

/-- Witness showing why `b ≤ n₀ + 1` is needed for case-1 lower bounds:
`T(0) = 0`, `T(1) = 1`, `T(n) = 2 T(⌊n/3⌋)` for `n ≥ 2` satisfies `DivideConquerLower` with
`b = 3` and `n₀ = 1`, yet `T(2) = 0` (and `T(2 · 3 ^ k) = 0`), so `T` is not `Ω(n ^ log₃ 2)`. -/
def t3Zero : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * t3Zero ((n + 2) / 3)
termination_by n => n

example : DivideConquerLower t3Zero 2 3 1 1 (fun _ => 0) ∧ t3Zero 2 = 0 := by
  refine ⟨⟨(fun n _ hn => by obtain rfl : n = 1 := (by omega); simp [t3Zero]),
    fun n hn S hS => ?_⟩, by simp [t3Zero]⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [t3Zero, add_zero]
  exact Nat.mul_le_mul_left 2 (hS ((k + 2) / 3) le_rfl (by omega))

/-- Witness for the `f (n₀ + 1) = 0` regime of `sub_mul_le_of_regular`:
`f n = if n ≤ 2 then 0 else n²` satisfies `RegularityCondition f 2 2 1 1 2` with `f (1 + 1) = 0`,
so the bound at `n₀ = 1` trivializes; raising `n₀` to `2` makes `f (2 + 1) = 9 > 0` and recovers
an explicit bound for `n > 2`. -/
def regZeroAtTwo : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => 2 * regZeroAtTwo ((n + 3) / 2) + (n + 3) ^ 2
termination_by n => n

example :
    let f : ℕ → ℕ := fun n => if n ≤ 2 then 0 else n ^ 2
    RegularityCondition f 2 2 1 1 2 ∧ f (1 + 1) = 0 ∧
      ∀ n > 2, 9 * regZeroAtTwo n ≤ 53 * n ^ 2 := by
  intro f
  have hmono : Monotone f := fun x y hxy => by
    dsimp only [f]
    split_ifs <;> try omega
    exact Nat.pow_le_pow_left hxy 2
  have hreg : RegularityCondition f 2 2 1 1 2 := by
    refine ⟨by norm_num, hmono, fun n _ => ?_⟩
    dsimp only [f]
    split_ifs with h1 h2
    · simp
    · simp
    · omega
    · have hdiv : 2 * (n / 2) ≤ n := by omega
      calc 2 * 2 * (n / 2) ^ 2 = (2 * (n / 2)) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hdiv 2
        _ = 1 * n ^ 2 := by ring
  refine ⟨hreg, rfl, fun n hn => ?_⟩
  have hbound2 : DivideConquerBound regZeroAtTwo 2 2 2 2 f := by
    refine ⟨fun m hm => ?_, fun m hm S hS => ?_⟩
    · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp [regZeroAtTwo]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      rw [regZeroAtTwo, show f (k + 3) = (k + 3) ^ 2 from ite_eq_right (by omega)]
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (hS ((k + 3) / 2) (by omega))) _
  have hreg2 : RegularityCondition f 2 2 2 1 2 :=
    ⟨hreg.lt, hreg.mono, fun m hm => hreg.step m (by omega)⟩
  have h := hbound2.sub_mul_le_of_regular hreg2 (by norm_num) (by norm_num) (by norm_num) hn
  rw [show f (2 + 1) = 9 by decide, show f n = n ^ 2 from ite_eq_right (by omega)] at h
  omega

/-! ### Supporting lemmas -/

example : (clog 3 9 : ℝ) ≤ 2 * Real.logb 3 9 := clog_le_two_mul_logb (by norm_num) (by norm_num)

end CslibFrontierTests.MasterTheorem
