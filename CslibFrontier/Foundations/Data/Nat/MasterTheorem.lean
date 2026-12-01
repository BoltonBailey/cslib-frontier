/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# The master theorem for divide-and-conquer recurrences

`Nat.DivideConquerBound T a b n₀ T₀ f` says that `T` satisfies the divide-and-conquer inequality
`T n ≤ a T(⌈n/b⌉) + f n` above the threshold `n₀`, with `T n ≤ T₀` up to `n₀`. The recurrence is
stated in a form that cost functions satisfy directly. For every `n > n₀`, every `S` that bounds
`T` on `[0, ⌈n/b⌉]` gives `T n ≤ a S + f n`. Floors, ceilings and several subproblems of
different sizes up to `⌈n/b⌉` are therefore covered. `T` need not be monotone or satisfy an
equality.

The general bound unrolls the recursion: for `a ≥ 1`, monotone `f` and `n ≤ n₀ b ^ k`,

`T n ≤ a ^ k T₀ + ∑ i < k, a ^ i f (n₀ b ^ (k - i))`

(`Nat.DivideConquerBound.le_sum`). For `f n = c n ^ d` the sum is geometric with ratio `a / b ^ d`,
and the three cases of the master theorem follow with explicit constants.

`DivideConquerBound` itself imposes no condition on `a`, `b` or `n₀`. Every bound below assumes
`a ≥ 1`, and the bounds in terms of `n` also assume `b ≥ 2` and `n₀ ≥ 1`. Without them the
conclusions can fail. For example, `T n = n` with `a = b = n₀ = T₀ = 1` and `c = d = 0` satisfies
`DivideConquerBound`, because `⌈n/1⌉ = n`, yet the second bound would give `T 2 ≤ 1`. Write
`K = ⌈log_b n⌉`.

* `a > b ^ d`: `(a - b ^ d) T n ≤ ((a - b ^ d) T₀ + c n₀ ^ d b ^ d) a ^ K`.
* `a = b ^ d`: `T n ≤ (b n) ^ d (T₀ + c n₀ ^ d K)` for `n ≠ 0`.
* `a < b ^ d`: `(b ^ d - a) T n ≤ ((b ^ d - a) T₀ + c n₀ ^ d b ^ d) (b n) ^ d` for `n ≠ 0`.

The first and third bounds hold for all `a ≥ 1`. They are trivial outside their case, where the
left factor is zero. The `n`-forms use `b ^ ⌈log_b n⌉ ≤ b n` (`Nat.pow_clog_le_mul`).
`CslibFrontier.Foundations.Data.Nat.MasterTheoremAsymptotics` converts them into
`O(n ^ log_b a)`, `O(n ^ d log n)` and `O(n ^ d)`, and also proves matching `Θ` bounds across all
three cases (including case 3 under the general regularity condition).

For case 3 with a general monotone driving function `f`, `Nat.RegularityCondition f a b n₀ p q`
states the integer regularity condition `p < q` and `q a f(⌊n/b⌋) ≤ p f(n)` for `n > n₀`.
Unrolling along the exact ceiling chain `⌈n / b ^ i⌉` avoids overshooting `n` to `n₀ b ^ k`
(which would fail for super-polynomial `f` such as `2 ^ n`), yielding the explicit bound
`(q - p) f(n₀ + 1) T n ≤ ((q - p) a ^ 2 T₀ + (q - p + a q) f(n₀ + 1)) f n` for `n > n₀`
(`Nat.DivideConquerBound.sub_mul_le_of_regular`).

`Nat.DivideConquerLower T a b n₀ T₀ f` is the dual lower recurrence `a T(⌊n/b⌋) + f n ≤ T n` for
`n > n₀` with `T₀ ≤ T n` on `[1, n₀]`, allowing subproblems of any size in `[⌊n/b⌋, ⌈n/b⌉]`.
`Nat.DivideConquerEq T a b n₀ Tmin Tmax f` bundles matching upper and lower recurrences, with
constructors `of_div` and `of_ceilDiv` for exact floor and ceiling recurrences.

`Nat.add_mul_two_pow_le_mul_pow_of_halving` (`CslibFrontier.Foundations.Data.Nat.HalvingRecurrence`)
remains the sharper tool for `b = 2`: it carries a subtracted lower-order term through the
induction, which some clients need.

## Main definitions

* `Nat.DivideConquerBound`: the divide-and-conquer upper inequality with threshold and base bound.
* `Nat.RegularityCondition`: integer regularity condition `q a f(⌊n/b⌋) ≤ p f(n)` with `p < q`.
* `Nat.DivideConquerLower`: the divide-and-conquer lower inequality with threshold and base bound.
* `Nat.DivideConquerEq`: matching upper and lower divide-and-conquer recurrences.

## Main results

* `Nat.DivideConquerBound.le_sum`: the unrolled recursion; `Nat.DivideConquerBound.le_geom_sum`
  for `f n = c n ^ d`.
* `Nat.DivideConquerBound.sub_mul_le_pow`, `Nat.DivideConquerBound.le_pow_mul`,
  `Nat.DivideConquerBound.pow_sub_mul_le_pow`: the three polynomial cases for `n ≤ n₀ b ^ k`.
* `Nat.DivideConquerBound.sub_mul_le_pow_clog`, `Nat.DivideConquerBound.le_mul_pow_mul_clog`,
  `Nat.DivideConquerBound.pow_sub_mul_le_mul_pow`: the three polynomial cases in terms of `n`.
* `Nat.DivideConquerBound.sub_mul_le_of_regular`: case 3 under the general regularity condition.
* `Nat.DivideConquerLower.sum_le`, `Nat.DivideConquerLower.pow_mul_le`,
  `Nat.DivideConquerLower.pow_log_mul_le`, `Nat.DivideConquerLower.mul_pow_mul_le`,
  `Nat.DivideConquerLower.le_of_lt`: lower bounds for all three cases.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Theorem 4.1
  (the master theorem, Section 4.5), Lemmas 4.2–4.4 and Section 4.6.2 (floors and ceilings).
-/

public section

namespace Nat

open Finset

/-- `T` satisfies the divide-and-conquer inequality `T n ≤ a T(⌈n/b⌉) + f n` above `n₀`, with
`T n ≤ T₀` up to `n₀`. The recursive step quantifies over every bound `S` of `T` on
`[0, ⌈n/b⌉]`, so subproblems of any size up to `⌈n/b⌉` may be used. -/
structure DivideConquerBound (T : ℕ → ℕ) (a b n₀ T₀ : ℕ) (f : ℕ → ℕ) : Prop where
  /-- The base case: `T n ≤ T₀` for `n ≤ n₀`. -/
  base : ∀ n ≤ n₀, T n ≤ T₀
  /-- The recursive step: `T n ≤ a S + f n` whenever `S` bounds `T` up to `⌈n/b⌉`. -/
  step : ∀ n, n₀ < n → ∀ S, (∀ m ≤ (n + b - 1) / b, T m ≤ S) → T n ≤ a * S + f n

namespace DivideConquerBound

variable {T f : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

/-- **Unrolling the recursion.** For monotone `f` and `n ≤ n₀ b ^ k`,
`T n ≤ a ^ k T₀ + ∑ i < k, a ^ i f (n₀ b ^ (k - i))`. -/
theorem le_sum (h : DivideConquerBound T a b n₀ T₀ f) (ha : 1 ≤ a) (hf : Monotone f) :
    ∀ k n, n ≤ n₀ * b ^ k →
      T n ≤ a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i)) := by
  intro k
  induction k with
  | zero =>
    intro n hn
    simpa using h.base n (by simpa using hn)
  | succ k ih =>
    intro n hn
    rcases le_or_gt n n₀ with hle | hlt
    · calc T n ≤ T₀ := h.base n hle
        _ ≤ a ^ (k + 1) * T₀ := Nat.le_mul_of_pos_left _ (Nat.pow_pos ha)
        _ ≤ _ := Nat.le_add_right _ _
    · set X := n₀ * b ^ k with hX
      have hn' : n ≤ X * b := by rw [hX, mul_assoc, ← pow_succ]; exact hn
      have hb : 0 < b := by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · simp only [mul_zero] at hn'; omega
        · exact hb
      have hm : (n + b - 1) / b ≤ X := by
        refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr ?_)
        rw [Nat.succ_mul]
        omega
      calc T n ≤ a * (a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i))) + f n :=
            h.step n hlt _ fun m hm' => ih m (hm'.trans hm)
        _ ≤ a * (a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i))) +
            f (n₀ * b ^ (k + 1)) := Nat.add_le_add_left (hf hn) _
        _ = _ := by
          rw [sum_range_succ', mul_add, mul_sum]
          simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, one_mul, pow_succ',
            mul_assoc]
          ac_rfl

private theorem sum_pow_mul_poly (c d n₀ a b k : ℕ) :
    ∑ i ∈ range k, a ^ i * (c * (n₀ * b ^ (k - i)) ^ d) =
      c * n₀ ^ d * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - i) d]
  ring

/-- The unrolled recursion for `f n = c n ^ d`. -/
theorem le_geom_sum (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d) (ha : 1 ≤ a)
    (k n : ℕ) (hn : n ≤ n₀ * b ^ k) :
    T n ≤ a ^ k * T₀ + c * n₀ ^ d * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i) := by
  have := h.le_sum ha (fun x y hxy => Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxy d)) k n hn
  rwa [sum_pow_mul_poly] at this

end DivideConquerBound

/-! ### Geometric sums -/

/-- The sum `∑ i < k, a ^ i q ^ (k - i)` is `q` times Mathlib's `geom_sum₂` form. -/
private theorem sum_pow_mul_pow_sub (a q k : ℕ) :
    ∑ i ∈ range k, a ^ i * q ^ (k - i) = q * ∑ i ∈ range k, a ^ i * q ^ (k - 1 - i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have : k - i = (k - 1 - i) + 1 := by have := mem_range.mp hi; omega
  rw [this, pow_succ]
  ring

private theorem sum_pow_mul_pow_sub_self (q k : ℕ) :
    ∑ i ∈ range k, q ^ i * q ^ (k - i) = k * q ^ k := by
  rcases k with _ | k
  · simp
  · rw [sum_pow_mul_pow_sub, geom_sum₂_self, Nat.add_sub_cancel, Nat.cast_id]
    ring

/-! ### The three cases -/

namespace DivideConquerBound

variable {T : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

/-- **Master theorem, case 1** (`a > b ^ d`), for `n ≤ n₀ b ^ k`:
`(a - b ^ d) T n ≤ ((a - b ^ d) T₀ + c n₀ ^ d b ^ d) a ^ k`. The bound holds for every `a ≥ 1`
and is trivial when `a ≤ b ^ d`. -/
theorem sub_mul_le_pow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d) (ha : 1 ≤ a)
    (k n : ℕ) (hn : n ≤ n₀ * b ^ k) :
    (a - b ^ d) * T n ≤ ((a - b ^ d) * T₀ + c * n₀ ^ d * b ^ d) * a ^ k := by
  have hT := h.le_geom_sum ha k n hn
  rcases le_or_gt (b ^ d) a with hq | hq
  · have hg : (a - b ^ d) * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i) ≤ b ^ d * a ^ k := by
      calc (a - b ^ d) * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i)
          = b ^ d * ((∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - 1 - i)) * (a - b ^ d)) := by
            rw [sum_pow_mul_pow_sub]; ring
        _ ≤ b ^ d * a ^ k := by
            rw [geom_sum₂_mul_of_ge hq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc (a - b ^ d) * T n
        ≤ (a - b ^ d) * (a ^ k * T₀ + c * n₀ ^ d * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i)) :=
          Nat.mul_le_mul_left _ hT
      _ = (a - b ^ d) * a ^ k * T₀ +
            c * n₀ ^ d * ((a - b ^ d) * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i)) := by ring
      _ ≤ (a - b ^ d) * a ^ k * T₀ + c * n₀ ^ d * (b ^ d * a ^ k) := by gcongr
      _ = _ := by ring
  · rw [Nat.sub_eq_zero_of_le hq.le]
    simp

/-- **Master theorem, case 2** (`a = b ^ d`), for `n ≤ n₀ b ^ k`:
`T n ≤ a ^ k (T₀ + c n₀ ^ d k)`. -/
theorem le_pow_mul (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d) (ha : 1 ≤ a)
    (had : a = b ^ d) (k n : ℕ) (hn : n ≤ n₀ * b ^ k) :
    T n ≤ a ^ k * (T₀ + c * n₀ ^ d * k) := by
  have hT := h.le_geom_sum ha k n hn
  rw [← had, sum_pow_mul_pow_sub_self] at hT
  calc T n ≤ _ := hT
    _ = _ := by ring

/-- **Master theorem, case 3** (`a < b ^ d`), for `n ≤ n₀ b ^ k`:
`(b ^ d - a) T n ≤ ((b ^ d - a) T₀ + c n₀ ^ d b ^ d) (b ^ d) ^ k`. The bound holds for every
`a ≥ 1` and is trivial when `a ≥ b ^ d`. -/
theorem pow_sub_mul_le_pow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d) (ha : 1 ≤ a)
    (k n : ℕ) (hn : n ≤ n₀ * b ^ k) :
    (b ^ d - a) * T n ≤ ((b ^ d - a) * T₀ + c * n₀ ^ d * b ^ d) * (b ^ d) ^ k := by
  have hT := h.le_geom_sum ha k n hn
  rcases le_or_gt a (b ^ d) with hq | hq
  · have hg : (b ^ d - a) * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i) ≤ b ^ d * (b ^ d) ^ k := by
      calc (b ^ d - a) * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i)
          = b ^ d * ((∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - 1 - i)) * (b ^ d - a)) := by
            rw [sum_pow_mul_pow_sub]; ring
        _ ≤ b ^ d * (b ^ d) ^ k := by
            rw [geom_sum₂_mul_of_le hq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hak : a ^ k ≤ (b ^ d) ^ k := Nat.pow_le_pow_left hq k
    calc (b ^ d - a) * T n
        ≤ (b ^ d - a) * (a ^ k * T₀ + c * n₀ ^ d * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i)) :=
          Nat.mul_le_mul_left _ hT
      _ = (b ^ d - a) * a ^ k * T₀ +
            c * n₀ ^ d * ((b ^ d - a) * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i)) := by ring
      _ ≤ (b ^ d - a) * (b ^ d) ^ k * T₀ + c * n₀ ^ d * (b ^ d * (b ^ d) ^ k) := by
          gcongr
      _ = _ := by ring
  · rw [Nat.sub_eq_zero_of_le hq.le]
    simp

end DivideConquerBound

/-! ### Bounds in terms of `n` -/

private theorem le_mul_pow_clog {b n₀ : ℕ} (hb : 1 < b) (hn₀ : 1 ≤ n₀) (n : ℕ) :
    n ≤ n₀ * b ^ clog b n :=
  (le_pow_clog hb n).trans (Nat.le_mul_of_pos_left _ hn₀)

namespace DivideConquerBound

variable {T : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

/-- **Master theorem, case 1** with `K = ⌈log_b n⌉`:
`(a - b ^ d) T n ≤ ((a - b ^ d) T₀ + c n₀ ^ d b ^ d) a ^ K`. -/
theorem sub_mul_le_pow_clog (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (ha : 1 ≤ a) (hb : 1 < b) (hn₀ : 1 ≤ n₀) (n : ℕ) :
    (a - b ^ d) * T n ≤ ((a - b ^ d) * T₀ + c * n₀ ^ d * b ^ d) * a ^ clog b n :=
  h.sub_mul_le_pow ha _ n (le_mul_pow_clog hb hn₀ n)

/-- **Master theorem, case 2** with `K = ⌈log_b n⌉`: if `a = b ^ d` and `n ≠ 0`, then
`T n ≤ (b n) ^ d (T₀ + c n₀ ^ d K)`. -/
theorem le_mul_pow_mul_clog (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (ha : 1 ≤ a) (hb : 1 < b) (hn₀ : 1 ≤ n₀) (had : a = b ^ d) {n : ℕ} (hn : n ≠ 0) :
    T n ≤ (b * n) ^ d * (T₀ + c * n₀ ^ d * clog b n) := by
  refine (h.le_pow_mul ha had _ n (le_mul_pow_clog hb hn₀ n)).trans
    (Nat.mul_le_mul_right _ ?_)
  rw [had, ← pow_mul, mul_comm d, pow_mul]
  exact Nat.pow_le_pow_left (pow_clog_le_mul hb hn) d

/-- **Master theorem, case 3** in terms of `n`: if `n ≠ 0`, then
`(b ^ d - a) T n ≤ ((b ^ d - a) T₀ + c n₀ ^ d b ^ d) (b n) ^ d`. -/
theorem pow_sub_mul_le_mul_pow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (ha : 1 ≤ a) (hb : 1 < b) (hn₀ : 1 ≤ n₀) {n : ℕ} (hn : n ≠ 0) :
    (b ^ d - a) * T n ≤ ((b ^ d - a) * T₀ + c * n₀ ^ d * b ^ d) * (b * n) ^ d := by
  refine (h.pow_sub_mul_le_pow ha _ n (le_mul_pow_clog hb hn₀ n)).trans
    (Nat.mul_le_mul_left _ ?_)
  rw [← pow_mul, mul_comm d, pow_mul]
  exact Nat.pow_le_pow_left (pow_clog_le_mul hb hn) d

/-- Raising the base threshold of `DivideConquerBound` from `n₀` to any `n₁ ≥ n₀`. -/
theorem exists_mono_threshold {f : ℕ → ℕ} (h : DivideConquerBound T a b n₀ T₀ f) {n₁ : ℕ}
    (hn : n₀ ≤ n₁) : ∃ T₁, DivideConquerBound T a b n₁ T₁ f := by
  have hmax : ∀ m, ∃ B, ∀ n ≤ m, T n ≤ B := by
    intro m
    induction m with
    | zero =>
      exact ⟨T 0, fun n hn => by rw [Nat.eq_zero_of_le_zero hn]⟩
    | succ m ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (T (m + 1)), fun n hnm => ?_⟩
      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · exact le_max_right _ _
      · exact (hB n (by omega)).trans (le_max_left _ _)
  obtain ⟨T₁, hT₁⟩ := hmax n₁
  exact ⟨T₁, hT₁, fun n hlt => h.step n (by omega)⟩

end DivideConquerBound

/-! ### Case 3 under the general regularity condition -/

/-- The **regularity condition** for case 3 of the master theorem, in integer form: `p < q`,
`f` is monotone, and `q * a * f (n / b) ≤ p * f n` for every `n > n₀` (expressing
`a f(⌊n/b⌋) ≤ (p / q) f(n)` with contraction ratio `p / q < 1`). -/
structure RegularityCondition (f : ℕ → ℕ) (a b n₀ p q : ℕ) : Prop where
  /-- The contraction ratio `p / q` is strictly less than `1`. -/
  lt : p < q
  /-- The driving function `f` is monotone. -/
  mono : Monotone f
  /-- Regularity inequality `q * a * f (n / b) ≤ p * f n` above `n₀`. -/
  step : ∀ n, n₀ < n → q * a * f (n / b) ≤ p * f n

/-- A polynomial driving function `f n = c * n ^ d` with `a < b ^ d` satisfies the regularity
condition with ratio `a / b ^ d`. -/
theorem RegularityCondition.of_pow {a b d : ℕ} (hlt : a < b ^ d) (c n₀ : ℕ) :
    RegularityCondition (fun n => c * n ^ d) a b n₀ a (b ^ d) where
  lt := hlt
  mono _ _ hxy := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxy d)
  step n _ := by
    calc b ^ d * a * (c * (n / b) ^ d)
        = a * c * (b * (n / b)) ^ d := by rw [mul_pow]; ring
      _ ≤ a * c * n ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_div_le n b) d)
      _ = a * (c * n ^ d) := by ring

private theorem DivideConquerBound.le_sum_div_add_one {T f : ℕ → ℕ} {a b n₀ T₀ : ℕ}
    (h : DivideConquerBound T a b n₀ T₀ f) (ha : 1 ≤ a) (hb : 1 < b) (hf : Monotone f) :
    ∀ k m n, n ≤ m + 1 → m / b ^ k + 1 ≤ n₀ →
      T n ≤ a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (m / b ^ i + 1) := by
  intro k
  induction k with
  | zero =>
    intro m n hnm hbase
    simp only [pow_zero, Nat.div_one, one_mul, range_zero, sum_empty, add_zero] at hbase ⊢
    exact h.base n (hnm.trans hbase)
  | succ k ih =>
    intro m n hnm hbase
    rcases le_or_gt n n₀ with hle | hlt
    · calc T n ≤ T₀ := h.base n hle
        _ ≤ a ^ (k + 1) * T₀ := Nat.le_mul_of_pos_left _ (Nat.pow_pos ha)
        _ ≤ _ := Nat.le_add_right _ _
    · have hceil : (n + b - 1) / b ≤ m / b + 1 := by
        calc (n + b - 1) / b ≤ (m + 1 + b - 1) / b := Nat.div_le_div_right (by omega)
          _ = (m + b) / b := by congr 1; omega
          _ = m / b + 1 := Nat.add_div_right m (by omega)
      have hbase' : (m / b) / b ^ k + 1 ≤ n₀ := by
        rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      calc T n ≤ a * (a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f ((m / b) / b ^ i + 1)) + f n :=
            h.step n hlt _ fun r hr => ih (m / b) r (hr.trans hceil) hbase'
        _ ≤ a * (a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f ((m / b) / b ^ i + 1)) + f (m + 1) :=
            Nat.add_le_add_left (hf hnm) _
        _ = a ^ (k + 1) * T₀ + ∑ i ∈ range (k + 1), a ^ i * f (m / b ^ i + 1) := by
            rw [sum_range_succ', mul_add, mul_sum]
            simp only [pow_zero, Nat.div_one, one_mul, pow_succ', mul_assoc,
              Nat.div_div_eq_div_mul]
            ac_rfl

private theorem regular_sum_le {f : ℕ → ℕ} {a b n₀ p q : ℕ}
    (hreg : RegularityCondition f a b n₀ p q) :
    ∀ j m, (∀ r, r + 1 < j → n₀ < m / b ^ r) →
      (q - p) * ∑ r ∈ range j, a ^ r * f (m / b ^ r) ≤ q * f m := by
  intro j
  induction j with
  | zero => intros; simp
  | succ j ih =>
    intro m hm
    cases j with
    | zero =>
      simp only [Nat.zero_add, sum_range_one, pow_zero, Nat.div_one, one_mul]
      exact Nat.mul_le_mul_right _ (Nat.sub_le q p)
    | succ j =>
      have hm0 : n₀ < m := by
        have h0 := hm 0 (by omega)
        simpa only [pow_zero, Nat.div_one] using h0
      have hih := ih (m / b) fun r hr => by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hm (r + 1) (by omega)
      have hstep := hreg.step m hm0
      have hsplit : ∑ r ∈ range (j + 2), a ^ r * f (m / b ^ r) =
          a * ∑ r ∈ range (j + 1), a ^ r * f ((m / b) / b ^ r) + f m := by
        rw [sum_range_succ', mul_sum]
        simp only [pow_zero, Nat.div_one, one_mul]
        congr 1
        refine sum_congr rfl fun r _ => ?_
        rw [pow_succ', pow_succ', mul_assoc, Nat.div_div_eq_div_mul]
      rw [hsplit]
      calc (q - p) * (a * ∑ r ∈ range (j + 1), a ^ r * f ((m / b) / b ^ r) + f m)
          = a * ((q - p) * ∑ r ∈ range (j + 1), a ^ r * f ((m / b) / b ^ r)) +
              (q - p) * f m := by ring
        _ ≤ a * (q * f (m / b)) + (q - p) * f m := by gcongr
        _ = q * a * f (m / b) + (q - p) * f m := by ring
        _ ≤ p * f m + (q - p) * f m := Nat.add_le_add_right hstep _
        _ = q * f m := by rw [← add_mul, Nat.add_sub_of_le hreg.lt.le]

private theorem regular_pow_mul_le {f : ℕ → ℕ} {a b n₀ p q : ℕ}
    (hreg : RegularityCondition f a b n₀ p q) :
    ∀ j m, (∀ r, r < j → n₀ < m / b ^ r) → a ^ j * f (m / b ^ j) ≤ f m := by
  intro j
  induction j with
  | zero => intros; simp
  | succ j ih =>
    intro m hm
    have hm0 : n₀ < m := by
      have h0 := hm 0 (by omega)
      simpa only [pow_zero, Nat.div_one] using h0
    have hih := ih (m / b) fun r hr => by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hm (r + 1) (by omega)
    have hstep : a * f (m / b) ≤ f m := by
      have hq : q * (a * f (m / b)) ≤ q * f m := by
        rw [← Nat.mul_assoc]
        exact (hreg.step m hm0).trans (Nat.mul_le_mul_right _ hreg.lt.le)
      exact Nat.le_of_mul_le_mul_left hq (by have := hreg.lt; omega)
    calc a ^ (j + 1) * f (m / b ^ (j + 1))
        = a * (a ^ j * f ((m / b) / b ^ j)) := by
            rw [pow_succ', mul_assoc, Nat.div_div_eq_div_mul, ← pow_succ']
      _ ≤ a * f (m / b) := Nat.mul_le_mul_left a hih
      _ ≤ f m := hstep

/-- **Master theorem, case 3 (general regularity condition)**: under
`RegularityCondition f a b n₀ p q`, for every `n > n₀`,
`(q - p) f(n₀ + 1) T n ≤ ((q - p) a ^ 2 T₀ + (q - p + a q) f(n₀ + 1)) f n`. -/
theorem DivideConquerBound.sub_mul_le_of_regular {T f : ℕ → ℕ} {a b n₀ T₀ p q : ℕ}
    (h : DivideConquerBound T a b n₀ T₀ f) (hreg : RegularityCondition f a b n₀ p q)
    (ha : 1 ≤ a) (hb : 1 < b) (hn₀ : 1 ≤ n₀) {n : ℕ} (hn : n₀ < n) :
    (q - p) * f (n₀ + 1) * T n ≤
      ((q - p) * a ^ 2 * T₀ + (q - p + a * q) * f (n₀ + 1)) * f n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hex : ∃ k, m / b ^ k + 1 ≤ n₀ := by
    refine ⟨m, ?_⟩
    have hlt : m < b ^ m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb m)
    rw [Nat.div_eq_of_lt hlt]
    omega
  set k := Nat.find hex
  have hk_le : m / b ^ k + 1 ≤ n₀ := Nat.find_spec hex
  have hk_min : ∀ i < k, n₀ ≤ m / b ^ i := fun i hi => by
    have := Nat.lt_of_not_ge (Nat.find_min hex hi)
    omega
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, Nat.div_one] at hk_le
    omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hgt : ∀ r < k', n₀ < m / b ^ r := fun r hr => by
    have hge : n₀ ≤ m / b ^ (r + 1) := hk_min (r + 1) (by omega)
    have hmul : b * (m / b ^ (r + 1)) ≤ m / b ^ r := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le _ b
    have h2 : 2 * n₀ ≤ b * (m / b ^ (r + 1)) := Nat.mul_le_mul hb hge
    omega
  have hT := h.le_sum_div_add_one ha hb hreg.mono k m (m + 1) le_rfl hk_le
  rw [hk', sum_range_succ'] at hT
  simp only [pow_zero, Nat.div_one, one_mul] at hT
  have hsum_step : ∑ r ∈ range k', a ^ (r + 1) * f (m / b ^ (r + 1) + 1) ≤
      a * ∑ r ∈ range k', a ^ r * f (m / b ^ r) := by
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [mem_range] at hr
    have hge : 1 ≤ m / b ^ (r + 1) := hn₀.trans (hk_min (r + 1) (by omega))
    have hle : m / b ^ (r + 1) + 1 ≤ m / b ^ r := by
      have hmul : b * (m / b ^ (r + 1)) ≤ m / b ^ r := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.mul_div_le _ b
      have h2 : 2 * (m / b ^ (r + 1)) ≤ b * (m / b ^ (r + 1)) :=
        Nat.mul_le_mul_right _ hb
      omega
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left a (Nat.mul_le_mul_left (a ^ r) (hreg.mono hle))
  set S := ∑ r ∈ range k', a ^ r * f (m / b ^ r)
  have hS : (q - p) * S ≤ q * f (m + 1) :=
    (regular_sum_le hreg k' m fun r hr => hgt r (by omega)).trans
      (Nat.mul_le_mul_left q (hreg.mono (Nat.le_succ m)))
  have hleaf : a ^ (k' + 1) * f (n₀ + 1) ≤ a ^ 2 * f (m + 1) := by
    cases k' with
    | zero =>
      rw [pow_one, sq]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_left a ha) (hreg.mono (by omega))
    | succ k'' =>
      have hbound : n₀ + 1 ≤ m / b ^ k'' := hgt k'' (Nat.lt_succ_self k'')
      have hpow := regular_pow_mul_le hreg k'' m fun r hr => hgt r (by omega)
      calc a ^ (k'' + 2) * f (n₀ + 1)
          = a ^ 2 * (a ^ k'' * f (n₀ + 1)) := by rw [pow_add]; ring
        _ ≤ a ^ 2 * (a ^ k'' * f (m / b ^ k'')) := by gcongr; exact hreg.mono hbound
        _ ≤ a ^ 2 * f m := Nat.mul_le_mul_left _ hpow
        _ ≤ a ^ 2 * f (m + 1) := Nat.mul_le_mul_left _ (hreg.mono (Nat.le_succ m))
  have hT' : T (m + 1) ≤ a ^ (k' + 1) * T₀ + a * S + f (m + 1) := by omega
  calc (q - p) * f (n₀ + 1) * T (m + 1)
      ≤ (q - p) * f (n₀ + 1) * (a ^ (k' + 1) * T₀ + a * S + f (m + 1)) :=
        Nat.mul_le_mul_left _ hT'
    _ = (q - p) * T₀ * (a ^ (k' + 1) * f (n₀ + 1)) +
          a * f (n₀ + 1) * ((q - p) * S) + (q - p) * f (n₀ + 1) * f (m + 1) := by ring
    _ ≤ (q - p) * T₀ * (a ^ 2 * f (m + 1)) +
          a * f (n₀ + 1) * (q * f (m + 1)) + (q - p) * f (n₀ + 1) * f (m + 1) := by gcongr
    _ = ((q - p) * a ^ 2 * T₀ + (q - p + a * q) * f (n₀ + 1)) * f (m + 1) := by ring

/-! ### Lower bounds and matching recurrences -/

/-- `T` satisfies the divide-and-conquer lower inequality `a T(⌊n/b⌋) + f n ≤ T n` above `n₀`,
with `T₀ ≤ T n` for `1 ≤ n ≤ n₀`. The recursive step quantifies over every lower bound `S` of `T`
on `[⌊n/b⌋, ⌈n/b⌉]`, so subproblems of any size between `⌊n/b⌋` and `⌈n/b⌉` are covered. -/
structure DivideConquerLower (T : ℕ → ℕ) (a b n₀ T₀ : ℕ) (f : ℕ → ℕ) : Prop where
  /-- The base case: `T₀ ≤ T n` for `1 ≤ n ≤ n₀`. -/
  base : ∀ n, 1 ≤ n → n ≤ n₀ → T₀ ≤ T n
  /-- The recursive step: `a S + f n ≤ T n` whenever `S` bounds `T` below on
  `[⌊n/b⌋, ⌈n/b⌉]`. -/
  step : ∀ n, n₀ < n → ∀ S, (∀ m, n / b ≤ m → m ≤ (n + b - 1) / b → S ≤ T m) →
    a * S + f n ≤ T n

namespace DivideConquerLower

variable {T f : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

/-- Every positive input satisfies `T₀ ≤ T n` once `b ≤ n₀ + 1` (so no recursive call above `n₀`
drops to `0`). -/
theorem le_of_pos (h : DivideConquerLower T a b n₀ T₀ f) (ha : 1 ≤ a) (hb : 1 < b)
    (hnb : b ≤ n₀ + 1) : ∀ n, 1 ≤ n → T₀ ≤ T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases le_or_gt n n₀ with hle | hlt
    · exact h.base n hn hle
    · have h1 : 1 ≤ n / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2 : (n + b - 1) / b < n := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have : n * 2 ≤ n * b := Nat.mul_le_mul_left n hb
        have : 2 * b ≤ n * b := Nat.mul_le_mul_right b (by omega : 2 ≤ n)
        omega
      calc T₀ ≤ a * T₀ + f n :=
            (Nat.le_mul_of_pos_left T₀ ha).trans (Nat.le_add_right _ _)
        _ ≤ T n := h.step n hlt T₀ fun m hm1 hm2 => ih m (hm2.trans_lt h2) (h1.trans hm1)

private theorem sum_le_of_ge (h : DivideConquerLower T a b n₀ T₀ f) (hb : 1 < b) (hn₀ : 1 ≤ n₀)
    (hf : Monotone f) (hge : ∀ n, n₀ ≤ n → T₀ ≤ T n) :
    ∀ k n, n₀ * b ^ k ≤ n →
      a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i)) ≤ T n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    simpa using hge n (by simpa using hn)
  | succ k ih =>
    intro n hn
    have hlt : n₀ < n := by
      have : n₀ * 2 ≤ n₀ * b ^ (k + 1) :=
        Nat.mul_le_mul_left n₀
          ((by omega : 2 ≤ b).trans (Nat.le_self_pow (Nat.succ_ne_zero k) b))
      omega
    have hdiv : n₀ * b ^ k ≤ n / b :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_assoc, ← pow_succ])
    calc a ^ (k + 1) * T₀ + ∑ i ∈ range (k + 1), a ^ i * f (n₀ * b ^ (k + 1 - i))
        = a * (a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i))) +
            f (n₀ * b ^ (k + 1)) := by
          rw [sum_range_succ', mul_add, mul_sum]
          simp only [Nat.add_sub_add_right, Nat.sub_zero, pow_zero, one_mul, pow_succ',
            mul_assoc]
          ac_rfl
      _ ≤ a * (a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i))) + f n :=
          Nat.add_le_add_left (hf hn) _
      _ ≤ T n := h.step n hlt _ fun m hm _ => ih m (hdiv.trans hm)

/-- **Unrolling the lower recursion.** For monotone `f`, `b ≤ n₀ + 1`, and `n₀ b ^ k ≤ n`,
`a ^ k T₀ + ∑ i < k, a ^ i f (n₀ b ^ (k - i)) ≤ T n`. -/
theorem sum_le (h : DivideConquerLower T a b n₀ T₀ f) (ha : 1 ≤ a) (hb : 1 < b)
    (hnb : b ≤ n₀ + 1) (hf : Monotone f) (k n : ℕ) (hn : n₀ * b ^ k ≤ n) :
    a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i)) ≤ T n :=
  h.sum_le_of_ge hb (by omega) hf (fun m hm => h.le_of_pos ha hb hnb m (by omega)) k n hn

/-- **Master theorem lower bound, case 1**, for `n₀ b ^ k ≤ n`: `a ^ k T₀ ≤ T n`. Requires no
monotonicity or polynomial assumption on `f`. -/
theorem pow_mul_le (h : DivideConquerLower T a b n₀ T₀ f) (ha : 1 ≤ a) (hb : 1 < b)
    (hnb : b ≤ n₀ + 1) (k n : ℕ) (hn : n₀ * b ^ k ≤ n) : a ^ k * T₀ ≤ T n := by
  have h0 : DivideConquerLower T a b n₀ T₀ (fun _ => 0) :=
    ⟨h.base, fun n hlt S hS => (Nat.le_add_right _ (f n)).trans (h.step n hlt S hS)⟩
  simpa using h0.sum_le ha hb hnb monotone_const k n hn

/-- **Master theorem lower bound, case 1**, in terms of `n`: for `n₀ ≤ n`,
`a ^ ⌊log_b (n / n₀)⌋ * T₀ ≤ T n`. -/
theorem pow_log_mul_le (h : DivideConquerLower T a b n₀ T₀ f) (ha : 1 ≤ a) (hb : 1 < b)
    (hnb : b ≤ n₀ + 1) {n : ℕ} (hn : n₀ ≤ n) : a ^ log b (n / n₀) * T₀ ≤ T n := by
  have hdiv : n / n₀ ≠ 0 := Nat.ne_of_gt ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  exact h.pow_mul_le ha hb hnb _ n
    ((Nat.mul_le_mul_left n₀ (pow_log_le_self b hdiv)).trans (Nat.mul_div_le n n₀))

/-- **Master theorem lower bound, case 2** (`a = b ^ d`), for `n₀ b ^ k ≤ n`:
`c * k * (n₀ * b ^ k) ^ d ≤ T n`. -/
theorem mul_pow_mul_le (h : DivideConquerLower T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hn₀ : 1 ≤ n₀) (had : a = b ^ d) (k n : ℕ) (hn : n₀ * b ^ k ≤ n) :
    c * k * (n₀ * b ^ k) ^ d ≤ T n := by
  have h0 : DivideConquerLower T a b n₀ 0 fun n => c * n ^ d :=
    ⟨fun _ _ _ => Nat.zero_le _, h.step⟩
  have hsum := h0.sum_le_of_ge hb hn₀
    (fun _ _ hxy => Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxy d))
    (fun _ _ => Nat.zero_le _) k n hn
  rw [mul_zero, zero_add, DivideConquerBound.sum_pow_mul_poly, ← had,
    sum_pow_mul_pow_sub_self] at hsum
  calc c * k * (n₀ * b ^ k) ^ d
      = c * n₀ ^ d * (k * a ^ k) := by
        rw [mul_pow, had, ← pow_mul, ← pow_mul, mul_comm k d]; ring
    _ ≤ T n := hsum

/-- **Master theorem lower bound, case 3**: `f n ≤ T n` for every `n > n₀`. -/
theorem le_of_lt (h : DivideConquerLower T a b n₀ T₀ f) {n : ℕ} (hn : n₀ < n) : f n ≤ T n := by
  simpa using h.step n hn 0 fun _ _ _ => Nat.zero_le _

end DivideConquerLower

/-- Matching upper and lower divide-and-conquer recurrences above `n₀`, with base bounds
`Tmin ≤ T n` (for `1 ≤ n ≤ n₀`) and `T n ≤ Tmax` (for `n ≤ n₀`). -/
structure DivideConquerEq (T : ℕ → ℕ) (a b n₀ Tmin Tmax : ℕ) (f : ℕ → ℕ) : Prop where
  /-- The upper recurrence bound `T n ≤ a T(⌈n/b⌉) + f n`. -/
  upper : DivideConquerBound T a b n₀ Tmax f
  /-- The lower recurrence bound `a T(⌊n/b⌋) + f n ≤ T n`. -/
  lower : DivideConquerLower T a b n₀ Tmin f

namespace DivideConquerEq

/-- Build `DivideConquerEq` from an exact floor recurrence `T n = a * T (n / b) + f n`. -/
theorem of_div {T f : ℕ → ℕ} {a b n₀ Tmin Tmax : ℕ} (hb : 0 < b)
    (hmax : ∀ n ≤ n₀, T n ≤ Tmax) (hmin : ∀ n, 1 ≤ n → n ≤ n₀ → Tmin ≤ T n)
    (hrec : ∀ n, n₀ < n → T n = a * T (n / b) + f n) :
    DivideConquerEq T a b n₀ Tmin Tmax f where
  upper := ⟨hmax, fun n hn S hS => by
    rw [hrec n hn]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left a (hS (n / b) (Nat.div_le_div_right (by omega)))) _⟩
  lower := ⟨hmin, fun n hn S hS => by
    rw [hrec n hn]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left a (hS (n / b) le_rfl (Nat.div_le_div_right (by omega)))) _⟩

/-- Build `DivideConquerEq` from an exact ceiling recurrence
`T n = a * T ((n + b - 1) / b) + f n`. -/
theorem of_ceilDiv {T f : ℕ → ℕ} {a b n₀ Tmin Tmax : ℕ} (hb : 0 < b)
    (hmax : ∀ n ≤ n₀, T n ≤ Tmax) (hmin : ∀ n, 1 ≤ n → n ≤ n₀ → Tmin ≤ T n)
    (hrec : ∀ n, n₀ < n → T n = a * T ((n + b - 1) / b) + f n) :
    DivideConquerEq T a b n₀ Tmin Tmax f where
  upper := ⟨hmax, fun n hn S hS => by
    rw [hrec n hn]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (hS _ le_rfl)) _⟩
  lower := ⟨hmin, fun n hn S hS => by
    rw [hrec n hn]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left a (hS _ (Nat.div_le_div_right (by omega)) le_rfl)) _⟩

end DivideConquerEq

end Nat
