/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Arith.Karatsuba.Defs
public import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
public import CslibFrontier.Foundations.Data.Nat.HalvingRecurrence
public import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
public import CslibFrontier.Foundations.Data.Nat.MasterTheoremAsymptotics
public import Cslib.Algorithms.Lean.Query.Bounds
import CslibFrontier.Tactic.LinarithCast

/-!
# Cost of Karatsuba multiplication

Under every oracle, `Cslib.Query.karatsuba p q` on lists of length at most `N` makes exactly
`mulCount N` multiplications and `addCount N` additions and subtractions, where
`N = max(|p|, |q|)` (`Cslib.Query.cost_karatsuba`, `Cslib.Query.countQueries_karatsuba`).
These counts satisfy

* `mulCount (2 ^ k) = 3 ^ k` and `2 addCount (2 ^ k) + 16 · 2 ^ k = 13 · 3 ^ k + 3`;
* `mulCount n ≤ 3 ^ ⌈log₂ n⌉` and `addCount n + 8 · 2 ^ ⌈log₂ n⌉ ≤ 8 · 3 ^ ⌈log₂ n⌉`, so the total
  is at most `9 · 3 ^ ⌈log₂ n⌉ ≤ 27 n ^ log₂ 3`;
* `3 ^ ⌊log₂ n⌋ ≤ mulCount n` for `n ≠ 0`, so `n ^ log₂ 3 ≤ 3 mulCount n`: the multiplication
  count is `Θ(n ^ log₂ 3)`;
* `mulCount n < n ^ 2` for `n ≥ 2`: fewer multiplications than the `n ^ 2` coefficient products
  of the schoolbook method.

The multiplication bounds come from the master theorem (`Nat.DivideConquerEq`, case 1); the
addition bound uses the sharper halving recurrence `Nat.add_mul_two_pow_clog_le_of_halving` for
its subtracted `2 ^ ⌈log₂ n⌉` term.
The query bounds are packaged as `Cslib.Query.karatsuba_upperBound` and, since every input of
length `n` attains the exact count, `Cslib.Query.karatsuba_lowerBound`.

## Main results

* `Cslib.Query.cost_karatsuba`: the exact weighted cost under every oracle.
* `Cslib.Query.countQueries_karatsuba`: the exact query count under every oracle.
* `Cslib.Query.cost_karatsuba_le`: weighted cost at most `(c_mul + 8 c_add) 3 ^ ⌈log₂ N⌉`.
* `Cslib.Query.karatsuba_upperBound`: `UpperBound` with bound `9 · 3 ^ ⌈log₂ n⌉`.
* `Cslib.Query.karatsuba_lowerBound`: `LowerBound` with the exact count
  `mulCount n + addCount n`.
* `Cslib.Query.Karatsuba.mulCount_two_pow`, `Cslib.Query.Karatsuba.addCount_two_pow`: closed
  forms at powers of two.
* `Cslib.Query.Karatsuba.mulCount_le_rpow`, `Cslib.Query.Karatsuba.rpow_le_three_mul_mulCount`,
  `Cslib.Query.Karatsuba.mulCount_isTheta`,
  `Cslib.Query.Karatsuba.mulCount_add_addCount_le_rpow`: real-exponent and `Θ` bounds.
* `Cslib.Query.Karatsuba.mulCount_lt_sq`: fewer than `n ^ 2` multiplications for `n ≥ 2`.

## References

* [Karatsuba and Ofman, *Multiplication of Many-Digital Numbers by Automatic
  Computers*][KaratsubaOfman1962].
* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Problem 30-1.
-/

public section

namespace Cslib.Query

open ArithQuery

variable {α : Type}

namespace Karatsuba

open Cslib.ForMathlib.Nat.DivideConquerBound (le_mul_rpow)
open Cslib.ForMathlib.Nat.DivideConquerLower (rpow_le_mul)
open Cslib.ForMathlib.Nat.DivideConquerEq (isTheta_rpow)

/-! ### The counting recurrences -/

@[simp] theorem mulCount_zero : mulCount 0 = 0 := by rw [mulCount]

@[simp] theorem mulCount_one : mulCount 1 = 1 := by rw [mulCount]

@[simp] theorem addCount_zero : addCount 0 = 0 := by rw [addCount]

@[simp] theorem addCount_one : addCount 1 = 0 := by rw [addCount]

/-- `M(n) = M(⌊n/2⌋) + 2 M(n - ⌊n/2⌋)` for `n ≥ 2`. -/
theorem mulCount_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    mulCount n = mulCount (n / 2) + 2 * mulCount (n - n / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  rw [mulCount]

/-- `A(n) = A(⌊n/2⌋) + 2 A(n - ⌊n/2⌋) + 4 n - 3` for `n ≥ 2`. -/
theorem addCount_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    addCount n = addCount (n / 2) + 2 * addCount (n - n / 2) + (4 * n - 3) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  rw [addCount]; omega

/-! ### Exact costs -/

variable (o : {ι : Type} → ArithQuery α ι → ι) (ca cm : ℕ)

/-- `addList p q` makes one addition for each position where both lists have a coefficient. -/
theorem cost_addList (p q : List α) :
    (addList p q).cost o (weight ca cm) = ca * min p.length q.length := by
  induction p generalizing q with
  | nil => simp [addList]
  | cons a p ih =>
    cases q with
    | nil => simp [addList]
    | cons b q =>
      simp only [addList, doAdd, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, weight, ih,
        List.length_cons, Nat.succ_min_succ, Nat.mul_succ]
      omega

/-- `subList p q` makes one subtraction for each coefficient of `q`. -/
theorem cost_subList [Zero α] (p q : List α) :
    (subList p q).cost o (weight ca cm) = ca * q.length := by
  induction q generalizing p with
  | nil => simp [subList]
  | cons b q ih =>
    simp only [subList, doSub, FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, weight, ih,
      List.length_cons]
    ring

/-- `mulFit n` makes exactly `mulCount n` multiplications and `addCount n` additions and
subtractions under every oracle. -/
theorem cost_mulFit [Zero α] (n : ℕ) (p q : List α) :
    (mulFit n p q).cost o (weight ca cm) = cm * mulCount n + ca * addCount n := by
  fun_induction mulFit n p q with
  | case1 => simp -- 0
  | case2 => simp [doMul, weight] -- 1
  | case3 n p q m' k' p₀ p₁ q₀ q₁ ih₀ ih₁ _ => -- n + 2: three half-size products
    simp only [addAt, FreeM.cost_bind, FreeM.cost_pure, cost_addList, cost_subList, ih₀, ih₁,
      mulCount, addCount, length_eval_mulFit, length_eval_subList, m', k', p₀, p₁, q₀, q₁,
      List.takeD_length, List.length_drop, List.length_append, List.length_cons]
    obtain ⟨m, hm⟩ : ∃ m, (n + 2) / 2 = m + 1 := ⟨(n + 2) / 2 - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, n + 2 - (m + 1) = k + 1 := ⟨n + 2 - (m + 1) - 1, by omega⟩
    have hkm : m ≤ k := by omega
    have hn : n = m + k := by omega
    rw [hm, hk]
    subst hn
    simp (disch := omega) only [Nat.min_eq_left, Nat.min_eq_right, Nat.max_eq_left,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    ring

/-! ### Closed forms at powers of two -/

private theorem two_pow_succ_facts (k : ℕ) :
    2 ≤ 2 ^ (k + 1) ∧ 2 ^ (k + 1) / 2 = 2 ^ k ∧ 2 ^ (k + 1) - 2 ^ (k + 1) / 2 = 2 ^ k := by
  have := Nat.one_le_two_pow (n := k)
  rw [pow_succ]; omega

/-- Karatsuba multiplies `2 ^ k` coefficients with `3 ^ k` multiplications. -/
theorem mulCount_two_pow (k : ℕ) : mulCount (2 ^ k) = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h2, h1, h3⟩ := two_pow_succ_facts k
    rw [mulCount_of_two_le h2, h3, h1, ih, pow_succ]; ring

/-- Karatsuba multiplies `2 ^ k` coefficients with `(13 · 3 ^ k - 16 · 2 ^ k + 3) / 2` additions
and subtractions. -/
theorem addCount_two_pow (k : ℕ) : 2 * addCount (2 ^ k) + 16 * 2 ^ k = 13 * 3 ^ k + 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h2, h1, h3⟩ := two_pow_succ_facts k
    rw [addCount_of_two_le h2, h3, h1, pow_succ, pow_succ]
    have := Nat.one_le_two_pow (n := k)
    generalize 2 ^ k = N at *
    generalize 3 ^ k = T at *
    omega

/-! ### Upper bounds -/

private theorem mulCount_dcEq :
    Nat.DivideConquerEq mulCount 3 2 1 1 1 fun n => 0 * n ^ 0 :=
  ⟨⟨fun n hn => by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp,
    fun n hn S hS => by
      rw [mulCount_of_two_le (by omega)]
      have h1 := hS (n / 2) (by omega); have h2 := hS (n - n / 2) (by omega)
      simp only [zero_mul, add_zero]; omega⟩,
   ⟨fun n hn1 hn2 => by obtain rfl : n = 1 := (by omega); simp,
    fun n hn S hS => by
      rw [mulCount_of_two_le (by omega)]
      have h1 := hS (n / 2) (by omega) (by omega); have h2 := hS (n - n / 2) (by omega) (by omega)
      simp only [zero_mul, add_zero]; omega⟩⟩

/-- At most `3 ^ ⌈log₂ n⌉` multiplications. -/
theorem mulCount_le_pow_clog (n : ℕ) : mulCount n ≤ 3 ^ Nat.clog 2 n := by
  have h := mulCount_dcEq.upper.sub_mul_le_pow_clog (by norm_num) (by norm_num) le_rfl n
  simp only [pow_zero, zero_mul, add_zero] at h
  omega

/-- `addCount n + 8 · 2 ^ ⌈log₂ n⌉ ≤ 8 · 3 ^ ⌈log₂ n⌉`. -/
theorem addCount_add_le_pow_clog (n : ℕ) :
    addCount n + 8 * 2 ^ Nat.clog 2 n ≤ 8 * 3 ^ Nat.clog 2 n := by
  refine Nat.add_mul_two_pow_clog_le_of_halving (T := addCount) (a := 3) (c := 4) (α := 8)
    (β := 8) (by norm_num) (by norm_num)
    (fun | 0, _ | 1, _ => by simp)
    (fun n hn S hS => ?_) n
  rw [addCount_of_two_le hn]
  have := hS (n / 2) (by omega)
  have := hS (n - n / 2) (by omega)
  omega

/-- At most `8 · 3 ^ ⌈log₂ n⌉` additions and subtractions. -/
theorem addCount_le_pow_clog (n : ℕ) : addCount n ≤ 8 * 3 ^ Nat.clog 2 n :=
  (Nat.le_add_right _ _).trans (addCount_add_le_pow_clog n)

/-- At most `9 · 3 ^ ⌈log₂ n⌉` arithmetic operations in total. -/
theorem mulCount_add_addCount_le (n : ℕ) :
    mulCount n + addCount n ≤ 9 * 3 ^ Nat.clog 2 n := by
  linarith [mulCount_le_pow_clog n, addCount_le_pow_clog n]

/-! ### Lower bound and comparison with the schoolbook method -/

/-- At least `3 ^ ⌊log₂ n⌋` multiplications for `n ≠ 0`. -/
theorem pow_log_le_mulCount {n : ℕ} (hn : n ≠ 0) : 3 ^ Nat.log 2 n ≤ mulCount n := by
  simpa only [Nat.div_one, mul_one] using
    mulCount_dcEq.lower.pow_log_mul_le (by norm_num) (by norm_num) (by norm_num) (by omega)

/-- At most `n ^ 2` multiplications. -/
theorem mulCount_le_sq (n : ℕ) : mulCount n ≤ n ^ 2 := by
  fun_induction mulCount n with
  | case1 | case2 => simp -- 0, 1
  | case3 n ih₁ ih₂ => -- n + 2
    set m := (n + 2) / 2
    set k := n + 2 - m
    have hkm : k ≤ m + 1 := by omega
    have hm1 : 1 ≤ m := by omega
    rw [show n.succ.succ = m + k by omega]
    nlinarith

/-- Fewer than the `n ^ 2` coefficient products of the schoolbook method, for `n ≥ 2`. -/
theorem mulCount_lt_sq {n : ℕ} (hn : 2 ≤ n) : mulCount n < n ^ 2 := by
  rcases lt_or_ge n 4 with hn4 | hn4
  · rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;> simp [mulCount]
  · rw [mulCount_of_two_le hn]
    set m := n / 2
    set k := n - m
    have h1 := mulCount_le_sq m
    have h2 := mulCount_le_sq k
    have hm2 : 2 ≤ m := by omega
    have hmk : m ≤ k := by omega
    have hkm : k ≤ m + 1 := by omega
    rw [show n = m + k by omega]
    nlinarith

/-! ### Real-exponent bounds -/

/-- At most `3 n ^ log₂ 3` multiplications. -/
theorem mulCount_le_rpow (n : ℕ) : (mulCount n : ℝ) ≤ 3 * (n : ℝ) ^ Real.logb 2 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mulCount_zero, Nat.cast_zero]; positivity
  · simpa using le_mul_rpow mulCount_dcEq.upper (by norm_num) le_rfl (by norm_num) hn.ne'

/-- At most `27 n ^ log₂ 3` arithmetic operations in total. -/
theorem mulCount_add_addCount_le_rpow (n : ℕ) :
    ((mulCount n + addCount n : ℕ) : ℝ) ≤ 27 * (n : ℝ) ^ Real.logb 2 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mulCount_zero, addCount_zero, Nat.add_zero, Nat.cast_zero]; positivity
  · have h := Nat.pow_clog_two_le_mul_rpow_logb (a := 3) (by norm_num) hn.ne'
    cast_linarith only [h, mulCount_add_addCount_le n]

/-- At least `n ^ log₂ 3 / 3` multiplications. -/
theorem rpow_le_three_mul_mulCount (n : ℕ) :
    (n : ℝ) ^ Real.logb 2 3 ≤ 3 * mulCount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (Real.logb_pos one_lt_two (by norm_num)).ne']; positivity
  · simpa using rpow_le_mul mulCount_dcEq.lower (by norm_num) (by norm_num) (by norm_num) hn

/-- Karatsuba's multiplication count is `Θ(n ^ log₂ 3)`. -/
theorem mulCount_isTheta :
    (fun n => (mulCount n : ℝ)) =Θ[Filter.atTop] fun n => (n : ℝ) ^ Real.logb 2 3 :=
  isTheta_rpow mulCount_dcEq (by norm_num) (by norm_num) le_rfl (by norm_num)

end Karatsuba

/-! ### Karatsuba on coefficient lists -/

/-- **Exact cost of Karatsuba multiplication.** Under every oracle, `karatsuba p q` makes
`mulCount N` multiplications and `addCount N` additions and subtractions, `N = max(|p|, |q|)`. -/
theorem cost_karatsuba [Zero α] (o : {ι : Type} → ArithQuery α ι → ι) (ca cm : ℕ)
    (p q : List α) :
    (karatsuba p q).cost o (weight ca cm) =
      cm * Karatsuba.mulCount (max p.length q.length) +
        ca * Karatsuba.addCount (max p.length q.length) :=
  Karatsuba.cost_mulFit o ca cm _ p q

/-- Under every oracle, `karatsuba p q` makes `mulCount N + addCount N` queries,
`N = max(|p|, |q|)`. -/
theorem countQueries_karatsuba [Zero α] (o : {ι : Type} → ArithQuery α ι → ι) (p q : List α) :
    (karatsuba p q).countQueries o =
      Karatsuba.mulCount (max p.length q.length) + Karatsuba.addCount (max p.length q.length) := by
  rw [ArithQuery.countQueries_eq_cost_weight_one, cost_karatsuba]; ring

/-- **Karatsuba multiplication in `O(N ^ log₂ 3)` weighted operations**: at most
`(c_mul + 8 c_add) 3 ^ ⌈log₂ N⌉`, `N = max(|p|, |q|)`, under every oracle. -/
theorem cost_karatsuba_le [Zero α] (o : {ι : Type} → ArithQuery α ι → ι) (ca cm : ℕ)
    (p q : List α) :
    (karatsuba p q).cost o (weight ca cm) ≤
      (cm + 8 * ca) * 3 ^ Nat.clog 2 (max p.length q.length) := by
  rw [cost_karatsuba]
  have h1 := Nat.mul_le_mul_left cm (Karatsuba.mulCount_le_pow_clog (max p.length q.length))
  have h2 := Nat.mul_le_mul_left ca (Karatsuba.addCount_le_pow_clog (max p.length q.length))
  nlinarith

/-- Karatsuba multiplication makes at most `9 · 3 ^ ⌈log₂ n⌉` queries on operands of length at
most `n`, under every oracle. -/
theorem karatsuba_upperBound [Zero α] :
    UpperBound (fun pq : List α × List α => karatsuba pq.1 pq.2)
      (fun pq => max pq.1.length pq.2.length) (fun n => 9 * 3 ^ Nat.clog 2 n) :=
  UpperBound.of_pointwise
    (fun _ _ hab => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
      (Nat.clog_mono_right 2 hab)))
    fun o _ => countQueries_karatsuba o _ _ ▸ Karatsuba.mulCount_add_addCount_le _

/-- The exact count is attained: for every `n`, operands of length `n` make
`mulCount n + addCount n` queries (under any oracle; the witness answers each query with its
first operand). With `karatsuba_upperBound` and `Karatsuba.rpow_le_three_mul_mulCount`, the query
complexity of Karatsuba multiplication is `Θ(n ^ log₂ 3)`. -/
theorem karatsuba_lowerBound [Zero α] :
    LowerBound (fun pq : List α × List α => karatsuba pq.1 pq.2)
      (fun pq => max pq.1.length pq.2.length)
      (fun n => Karatsuba.mulCount n + Karatsuba.addCount n) := by
  refine fun n => ⟨(List.replicate n 0, List.replicate n 0), by simp,
    fun | .add a _ | .sub a _ | .mul a _ => a, by simp [countQueries_karatsuba]⟩

end Cslib.Query
