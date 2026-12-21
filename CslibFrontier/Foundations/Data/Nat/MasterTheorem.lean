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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The master theorem for divide-and-conquer recurrences

`Cslib.ForMathlib.Nat.DivideConquerBound T a b n₀ T₀ f` says that `T` satisfies the
divide-and-conquer inequality `T n ≤ a T(⌈n/b⌉) + f n` above the threshold `n₀`, with `T n ≤ T₀`
up to `n₀`. The recurrence is stated in a form that cost functions satisfy directly. For every
`n > n₀`, every `S` that bounds `T` on `[0, ⌈n/b⌉]` gives `T n ≤ a S + f n`. Floors, ceilings and
several subproblems of different sizes up to `⌈n/b⌉` are therefore covered. `T` need not be monotone
or satisfy an equality.

The general bound unrolls the recursion: for `a ≥ 1`, monotone `f` and `n ≤ n₀ b ^ k`,

`T n ≤ a ^ k T₀ + ∑ i < k, a ^ i f (n₀ b ^ (k - i))`

(`Cslib.ForMathlib.Nat.DivideConquerBound.le_sum`). For `f n = c n ^ d` the sum is geometric with
ratio `a / b ^ d`, and the three cases of the master theorem follow with explicit constants.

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

For case 3 with a general monotone driving function `f`,
`Cslib.ForMathlib.Nat.RegularityCondition f a b n₀ p q` states the integer regularity condition
`p < q` and `q a f(⌊n/b⌋) ≤ p f(n)` for `n > n₀`. Unrolling along the exact ceiling chain
`⌈n / b ^ i⌉` avoids overshooting `n` to `n₀ b ^ k` (which would fail for super-polynomial `f` such
as `2 ^ n`), yielding the explicit bound
`(q - p) f(n₀ + 1) T n ≤ ((q - p) a ^ 2 T₀ + (q - p + a q) f(n₀ + 1)) f n` for `n > n₀`
(`Cslib.ForMathlib.Nat.DivideConquerBound.sub_mul_le_of_regular`). This bound is trivial when
`f (n₀ + 1) = 0`; shift `n₀` past a witness `N` with `0 < f N` via
`Cslib.ForMathlib.Nat.DivideConquerBound.exists_mono_threshold` (or use
`Cslib.ForMathlib.Nat.DivideConquerBound.isBigO_of_regular` in
`CslibFrontier.Foundations.Data.Nat.MasterTheoremAsymptotics`).

`Cslib.ForMathlib.Nat.DivideConquerLower T a b n₀ T₀ f` is the dual lower recurrence
`a T(⌊n/b⌋) + f n ≤ T n` for `n > n₀` with `T₀ ≤ T n` on `[1, n₀]`, allowing subproblems of any
size in `[⌊n/b⌋, ⌈n/b⌉]`. `Cslib.ForMathlib.Nat.DivideConquerEq T a b n₀ Tmin Tmax f` bundles
matching upper and lower recurrences, with constructors `of_div` and `of_ceilDiv` for exact floor
and ceiling recurrences.

`Nat.add_mul_two_pow_le_mul_pow_of_halving` (`CslibFrontier.Foundations.Data.Nat.HalvingRecurrence`)
remains the sharper tool for `b = 2`: it carries a subtracted lower-order term through the
induction, which some clients need.

## Main definitions

* `Cslib.ForMathlib.Nat.DivideConquerBound`: the divide-and-conquer upper inequality with threshold
  and base bound.
* `Cslib.ForMathlib.Nat.RegularityCondition`: integer regularity condition
  `q a f(⌊n/b⌋) ≤ p f(n)` with `p < q`.
* `Cslib.ForMathlib.Nat.DivideConquerLower`: the divide-and-conquer lower inequality with threshold
  and base bound.
* `Cslib.ForMathlib.Nat.DivideConquerEq`: matching upper and lower divide-and-conquer recurrences.

## Main results

* `Cslib.ForMathlib.Nat.DivideConquerBound.le_sum`: the unrolled recursion;
  `Cslib.ForMathlib.Nat.DivideConquerBound.le_geom_sum` for `f n = c n ^ d`.
* `Cslib.ForMathlib.Nat.DivideConquerBound.sub_mul_le_pow`,
  `Cslib.ForMathlib.Nat.DivideConquerBound.le_pow_mul`,
  `Cslib.ForMathlib.Nat.DivideConquerBound.pow_sub_mul_le_pow`: the three polynomial cases for
  `n ≤ n₀ b ^ k`.
* `Cslib.ForMathlib.Nat.DivideConquerBound.sub_mul_le_pow_clog`,
  `Cslib.ForMathlib.Nat.DivideConquerBound.le_mul_pow_mul_clog`,
  `Cslib.ForMathlib.Nat.DivideConquerBound.pow_sub_mul_le_mul_pow`: the three polynomial cases in
  terms of `n`.
* `Cslib.ForMathlib.Nat.DivideConquerBound.sub_mul_le_of_regular`: case 3 under the general
  regularity condition.
* `Cslib.ForMathlib.Nat.DivideConquerLower.sum_le`,
  `Cslib.ForMathlib.Nat.DivideConquerLower.pow_mul_le`,
  `Cslib.ForMathlib.Nat.DivideConquerLower.pow_log_mul_le`,
  `Cslib.ForMathlib.Nat.DivideConquerLower.mul_pow_mul_le`,
  `Cslib.ForMathlib.Nat.DivideConquerLower.le_of_lt`: lower bounds for all three cases.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Theorem 4.1
  (the master theorem, Section 4.5), Lemmas 4.2–4.4 and Section 4.6.2 (floors and ceilings).
-/

public section

open Finset _root_.Nat

namespace Cslib.ForMathlib.Nat

/-- `T` satisfies the divide-and-conquer inequality `T n ≤ a T(⌈n/b⌉) + f n` above `n₀`, with
`T n ≤ T₀` up to `n₀`. The recursive step quantifies over every bound `S` of `T` on
`[0, ⌈n/b⌉]`, so subproblems of any size up to `⌈n/b⌉` may be used. -/
structure DivideConquerBound (T : ℕ → ℕ) (a b n₀ T₀ : ℕ) (f : ℕ → ℕ) : Prop where
  /-- The base case: `T n ≤ T₀` for `n ≤ n₀`. -/
  base : ∀ n ≤ n₀, T n ≤ T₀
  /-- The recursive step: `T n ≤ a S + f n` whenever `S` bounds `T` up to `⌈n/b⌉`. -/
  step : ∀ n, n₀ < n → ∀ S, (∀ m ≤ (n + b - 1) / b, T m ≤ S) → T n ≤ a * S + f n

private theorem sum_pow_mul_succ (a k : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ range (k + 1), a ^ i * g i = a * (∑ i ∈ range k, a ^ i * g (i + 1)) + g 0 := by
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, one_mul, pow_succ', mul_assoc]

@[local grind =]
private theorem div_div_pow (m b r : ℕ) : (m / b) / b ^ r = m / b ^ (r + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem DivideConquerBound.le_sum_of_chain {T f : ℕ → ℕ} {a b n₀ T₀ : ℕ}
    (h : DivideConquerBound T a b n₀ T₀ f) (ha : 1 ≤ a) (hf : Monotone f) :
    ∀ (k : ℕ) (u : ℕ → ℕ) (n : ℕ), n ≤ u 0 → u k ≤ n₀ →
      (∀ i < k, ∀ x, n₀ < x → x ≤ u i → (x + b - 1) / b ≤ u (i + 1)) →
      T n ≤ a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (u i)
  | 0, _, n, hn, hbase, _ => by simpa using h.base n (hn.trans hbase)
  | k + 1, u, n, hn, hbase, hstep => by
    rcases le_or_gt n n₀ with hle | hlt
    · exact (h.base n hle).trans
        ((Nat.le_mul_of_pos_left _ (Nat.pow_pos ha)).trans (Nat.le_add_right _ _))
    · have hrec := (h.step n hlt _ fun m hm =>
        h.le_sum_of_chain ha hf k (fun i => u (i + 1)) m
          (hm.trans (hstep 0 (Nat.succ_pos k) n hlt hn)) hbase
          fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi)).trans (Nat.add_le_add_left (hf hn) _)
      rw [sum_pow_mul_succ, pow_succ']
      linarith

namespace DivideConquerBound

variable {T f : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

/-- **Unrolling the recursion.** For monotone `f` and `n ≤ n₀ b ^ k`,
`T n ≤ a ^ k T₀ + ∑ i < k, a ^ i f (n₀ b ^ (k - i))`. -/
theorem le_sum (h : DivideConquerBound T a b n₀ T₀ f) (ha : 1 ≤ a) (hf : Monotone f) :
    ∀ k n, n ≤ n₀ * b ^ k →
      T n ≤ a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i)) := fun k n hn =>
  h.le_sum_of_chain ha hf k (fun i => n₀ * b ^ (k - i)) n (by simpa using hn) (by simp)
    fun i hi x hlt hx => by
      rw [show k - i = k - (i + 1) + 1 by omega, pow_succ, ← mul_assoc] at hx
      have hb : 0 < b := by grind
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
      omega

private theorem sum_pow_mul_poly (c d n₀ a b k : ℕ) :
    ∑ i ∈ range k, a ^ i * (c * (n₀ * b ^ (k - i)) ^ d) =
      c * n₀ ^ d * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, pow_right_comm]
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
  rw [show k - i = k - 1 - i + 1 by grind, pow_succ]
  ring

private theorem sum_pow_mul_pow_sub_self (q : ℕ) :
    ∀ k, ∑ i ∈ range k, q ^ i * q ^ (k - i) = k * q ^ k
  | 0 => by simp
  | k + 1 => by
    rw [sum_pow_mul_pow_sub, geom_sum₂_self, Nat.add_sub_cancel, Nat.cast_id]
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
  rcases le_or_gt (b ^ d) a with hq | hq
  · have hg : (a - b ^ d) * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i) ≤ b ^ d * a ^ k := by
      rw [sum_pow_mul_pow_sub, mul_left_comm, mul_comm (a - b ^ d), geom_sum₂_mul_of_ge hq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hT := Nat.mul_le_mul_left (a - b ^ d) (h.le_geom_sum ha k n hn)
    linarith [Nat.mul_le_mul_left (c * n₀ ^ d) hg]
  · simp [Nat.sub_eq_zero_of_le hq.le]

/-- **Master theorem, case 2** (`a = b ^ d`), for `n ≤ n₀ b ^ k`:
`T n ≤ a ^ k (T₀ + c n₀ ^ d k)`. -/
theorem le_pow_mul (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d) (ha : 1 ≤ a)
    (had : a = b ^ d) (k n : ℕ) (hn : n ≤ n₀ * b ^ k) :
    T n ≤ a ^ k * (T₀ + c * n₀ ^ d * k) := by
  have hT := h.le_geom_sum ha k n hn
  rw [← had, sum_pow_mul_pow_sub_self] at hT
  linarith

/-- **Master theorem, case 3** (`a < b ^ d`), for `n ≤ n₀ b ^ k`:
`(b ^ d - a) T n ≤ ((b ^ d - a) T₀ + c n₀ ^ d b ^ d) (b ^ d) ^ k`. The bound holds for every
`a ≥ 1` and is trivial when `a ≥ b ^ d`. -/
theorem pow_sub_mul_le_pow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d) (ha : 1 ≤ a)
    (k n : ℕ) (hn : n ≤ n₀ * b ^ k) :
    (b ^ d - a) * T n ≤ ((b ^ d - a) * T₀ + c * n₀ ^ d * b ^ d) * (b ^ d) ^ k := by
  rcases le_or_gt a (b ^ d) with hq | hq
  · have hg : (b ^ d - a) * ∑ i ∈ range k, a ^ i * (b ^ d) ^ (k - i) ≤ b ^ d * (b ^ d) ^ k := by
      rw [sum_pow_mul_pow_sub, mul_left_comm, mul_comm (b ^ d - a), geom_sum₂_mul_of_le hq]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hT := Nat.mul_le_mul_left (b ^ d - a) (h.le_geom_sum ha k n hn)
    linarith [Nat.mul_le_mul_left (c * n₀ ^ d) hg,
      Nat.mul_le_mul_left ((b ^ d - a) * T₀) (Nat.pow_le_pow_left hq k)]
  · simp [Nat.sub_eq_zero_of_le hq.le]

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
    T n ≤ (b * n) ^ d * (T₀ + c * n₀ ^ d * clog b n) :=
  (h.le_pow_mul ha had _ n (le_mul_pow_clog hb hn₀ n)).trans
    (Nat.mul_le_mul_right _ (had ▸ pow_right_comm b d (clog b n) ▸
      Nat.pow_le_pow_left (pow_clog_le_mul hb hn) d))

/-- **Master theorem, case 3** in terms of `n`: if `n ≠ 0`, then
`(b ^ d - a) T n ≤ ((b ^ d - a) T₀ + c n₀ ^ d b ^ d) (b n) ^ d`. -/
theorem pow_sub_mul_le_mul_pow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (ha : 1 ≤ a) (hb : 1 < b) (hn₀ : 1 ≤ n₀) {n : ℕ} (hn : n ≠ 0) :
    (b ^ d - a) * T n ≤ ((b ^ d - a) * T₀ + c * n₀ ^ d * b ^ d) * (b * n) ^ d :=
  (h.pow_sub_mul_le_pow ha _ n (le_mul_pow_clog hb hn₀ n)).trans
    (Nat.mul_le_mul_left _ (pow_right_comm b d (clog b n) ▸
      Nat.pow_le_pow_left (pow_clog_le_mul hb hn) d))

/-- Raising the base threshold of `DivideConquerBound` from `n₀` to any `n₁ ≥ n₀`. -/
theorem exists_mono_threshold {f : ℕ → ℕ} (h : DivideConquerBound T a b n₀ T₀ f) {n₁ : ℕ}
    (hn : n₀ ≤ n₁) : ∃ T₁, DivideConquerBound T a b n₁ T₁ f :=
  ⟨(range (n₁ + 1)).sup T, fun _ hm => le_sup (mem_range.mpr (by omega)),
    fun n hlt => h.step n (by omega)⟩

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
    have h := Nat.mul_le_mul_left (a * c) (Nat.pow_le_pow_left (Nat.mul_div_le n b) d)
    rw [mul_pow] at h
    convert h using 1 <;> ring

private theorem regular_sum_le {f : ℕ → ℕ} {a b n₀ p q : ℕ}
    (hreg : RegularityCondition f a b n₀ p q) :
    ∀ j m, (∀ r, r + 1 < j → n₀ < m / b ^ r) →
      (q - p) * ∑ r ∈ range j, a ^ r * f (m / b ^ r) ≤ q * f m
  | 0, _, _ => by simp
  | 1, _, _ => by simpa using Nat.mul_le_mul_right _ (Nat.sub_le q p)
  | j + 2, m, hm => by
    have hm0 : n₀ < m := by simpa using hm 0 (by omega)
    have hih := regular_sum_le hreg (j + 1) (m / b) fun r hr => by grind
    rw [sum_pow_mul_succ]
    simp only [pow_zero, Nat.div_one, ← div_div_pow]
    have hqp : p * f m + (q - p) * f m = q * f m := by
      rw [← add_mul, Nat.add_sub_of_le hreg.lt.le]
    linarith [Nat.mul_le_mul_left a hih, hreg.step m hm0]

private theorem regular_pow_mul_le {f : ℕ → ℕ} {a b n₀ p q : ℕ}
    (hreg : RegularityCondition f a b n₀ p q) :
    ∀ j m, (∀ r, r < j → n₀ < m / b ^ r) → a ^ j * f (m / b ^ j) ≤ f m
  | 0, _, _ => by simp
  | j + 1, m, hm => by
    have hm0 : n₀ < m := by simpa using hm 0 (by omega)
    have hih := regular_pow_mul_le hreg j (m / b) fun r hr => by grind
    have hstep : a * f (m / b) ≤ f m := Nat.le_of_mul_le_mul_left (c := q)
      (by nlinarith [hreg.step m hm0, hreg.lt]) (Nat.zero_lt_of_lt hreg.lt)
    rw [pow_succ', mul_assoc, ← div_div_pow]
    exact (Nat.mul_le_mul_left a hih).trans hstep

/-- **Master theorem, case 3 (general regularity condition)**: under
`RegularityCondition f a b n₀ p q`, for every `n > n₀`,
`(q - p) f(n₀ + 1) T n ≤ ((q - p) a ^ 2 T₀ + (q - p + a q) f(n₀ + 1)) f n`. The bound holds
without a positivity assumption on `f` and is trivial (`0 ≤ rhs`) when `f (n₀ + 1) = 0`; to
obtain a nontrivial bound when `f` is eventually positive, raise `n₀` past a witness `N` with
`0 < f N` via `DivideConquerBound.exists_mono_threshold` (or use
`DivideConquerBound.isBigO_of_regular` in
`CslibFrontier.Foundations.Data.Nat.MasterTheoremAsymptotics`). -/
theorem DivideConquerBound.sub_mul_le_of_regular {T f : ℕ → ℕ} {a b n₀ T₀ p q : ℕ}
    (h : DivideConquerBound T a b n₀ T₀ f) (hreg : RegularityCondition f a b n₀ p q)
    (ha : 1 ≤ a) (hb : 1 < b) (hn₀ : 1 ≤ n₀) {n : ℕ} (hn : n₀ < n) :
    (q - p) * f (n₀ + 1) * T n ≤
      ((q - p) * a ^ 2 * T₀ + (q - p + a * q) * f (n₀ + 1)) * f n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hex : ∃ k, m / b ^ k + 1 ≤ n₀ :=
    ⟨m, Nat.div_eq_of_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb m)) ▸ hn₀⟩
  set k := Nat.find hex
  have hk_le : m / b ^ k + 1 ≤ n₀ := Nat.find_spec hex
  have hk_min : ∀ i < k, n₀ ≤ m / b ^ i := fun i hi =>
    Nat.le_of_lt_succ (Nat.lt_of_not_ge (Nat.find_min hex hi))
  have hk0 : k ≠ 0 := fun h0 => Nat.not_le.2 hn (by simpa [h0] using hk_le)
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmul (r : ℕ) : b * (m / b ^ (r + 1)) ≤ m / b ^ r := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ b
  have hgt : ∀ r < k', n₀ < m / b ^ r := fun r hr => by
    nlinarith [hk_min (r + 1) (by omega), hmul r]
  have hT := h.le_sum_of_chain ha hreg.mono k (fun i => m / b ^ i + 1) (m + 1) (by simp) hk_le
    fun i _ x _ hx => (Nat.div_le_div_right (by omega : x + b - 1 ≤ m / b ^ i + b)).trans_eq
      (by rw [Nat.add_div_right _ (by omega), Nat.div_div_eq_div_mul, ← pow_succ])
  rw [hk', sum_pow_mul_succ, pow_zero, Nat.div_one] at hT
  set S := ∑ r ∈ range k', a ^ r * f (m / b ^ r)
  have hsum_step : ∑ r ∈ range k', a ^ r * f (m / b ^ (r + 1) + 1) ≤ S :=
    sum_le_sum fun r hr => Nat.mul_le_mul_left _ <| hreg.mono <| by
      nlinarith [hk_min (r + 1) (by grind), hmul r]
  have hS : (q - p) * S ≤ q * f (m + 1) :=
    (regular_sum_le hreg k' m fun r hr => hgt r (by omega)).trans
      (Nat.mul_le_mul_left q (hreg.mono (Nat.le_succ m)))
  have hleaf : a ^ (k' + 1) * f (n₀ + 1) ≤ a ^ 2 * f (m + 1) := by
    cases k' with
    | zero =>
      rw [pow_one, sq]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_left a ha) (hreg.mono (by omega))
    | succ k'' =>
      have h1 := (Nat.mul_le_mul_left (a ^ k'') (hreg.mono (hgt k'' (Nat.lt_succ_self k'')))).trans
        ((regular_pow_mul_le hreg k'' m fun r hr => hgt r (by omega)).trans
          (hreg.mono (Nat.le_succ m)))
      rw [show a ^ (k'' + 1 + 1) = a ^ 2 * a ^ k'' by ring, mul_assoc]
      exact Nat.mul_le_mul_left _ h1
  have hT' := Nat.mul_le_mul_left ((q - p) * f (n₀ + 1))
    (hT.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left a hsum_step) _) _))
  linarith [Nat.mul_le_mul_left ((q - p) * T₀) hleaf, Nat.mul_le_mul_left (a * f (n₀ + 1)) hS]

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
    (hnb : b ≤ n₀ + 1) : ∀ n, 1 ≤ n → T₀ ≤ T n :=
  fun n => Nat.strong_induction_on n fun n ih hn => by
    rcases le_or_gt n n₀ with hle | hlt
    · exact h.base n hn hle
    · have h1 : 1 ≤ n / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have h2 : (n + b - 1) / b < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (Nat.lt_of_lt_of_le (by omega : n + b - 1 < n + b) (by nlinarith))
      exact ((Nat.le_mul_of_pos_left T₀ ha).trans (Nat.le_add_right _ _)).trans
        (h.step n hlt T₀ fun m hm1 hm2 => ih m (hm2.trans_lt h2) (h1.trans hm1))

private theorem sum_le_of_ge (h : DivideConquerLower T a b n₀ T₀ f) (hb : 1 < b) (hn₀ : 1 ≤ n₀)
    (hf : Monotone f) (hge : ∀ n, n₀ ≤ n → T₀ ≤ T n) :
    ∀ k n, n₀ * b ^ k ≤ n →
      a ^ k * T₀ + ∑ i ∈ range k, a ^ i * f (n₀ * b ^ (k - i)) ≤ T n
  | 0, n, hn => by simpa using hge n (by simpa using hn)
  | k + 1, n, hn => by
    have hlt : n₀ < n := by
      have h2 : 2 ≤ b ^ (k + 1) := (by omega : 2 ≤ b).trans (Nat.le_self_pow k.succ_ne_zero b)
      nlinarith
    have hdiv : n₀ * b ^ k ≤ n / b :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_assoc, ← pow_succ])
    have hstep := (Nat.add_le_add_left (hf hn) _).trans
      (h.step n hlt _ fun m hm _ => h.sum_le_of_ge hb hn₀ hf hge k m (hdiv.trans hm))
    rw [sum_pow_mul_succ, pow_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    linarith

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
  rw [mul_pow, pow_right_comm, ← had]
  linarith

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

private theorem of_between {T f g : ℕ → ℕ} {a b n₀ Tmin Tmax : ℕ}
    (hmax : ∀ n ≤ n₀, T n ≤ Tmax) (hmin : ∀ n, 1 ≤ n → n ≤ n₀ → Tmin ≤ T n)
    (hlo : ∀ n, n₀ < n → n / b ≤ g n) (hhi : ∀ n, n₀ < n → g n ≤ (n + b - 1) / b)
    (hrec : ∀ n, n₀ < n → T n = a * T (g n) + f n) :
    DivideConquerEq T a b n₀ Tmin Tmax f where
  upper := ⟨hmax, fun n hn _ hS =>
    hrec n hn ▸ Nat.add_le_add_right (Nat.mul_le_mul_left a (hS _ (hhi n hn))) _⟩
  lower := ⟨hmin, fun n hn _ hS =>
    hrec n hn ▸ Nat.add_le_add_right (Nat.mul_le_mul_left a (hS _ (hlo n hn) (hhi n hn))) _⟩

/-- Build `DivideConquerEq` from an exact floor recurrence `T n = a * T (n / b) + f n`. -/
theorem of_div {T f : ℕ → ℕ} {a b n₀ Tmin Tmax : ℕ} (hb : 0 < b)
    (hmax : ∀ n ≤ n₀, T n ≤ Tmax) (hmin : ∀ n, 1 ≤ n → n ≤ n₀ → Tmin ≤ T n)
    (hrec : ∀ n, n₀ < n → T n = a * T (n / b) + f n) :
    DivideConquerEq T a b n₀ Tmin Tmax f :=
  of_between hmax hmin (fun _ _ => le_rfl) (fun _ _ => Nat.div_le_div_right (by omega)) hrec

/-- Build `DivideConquerEq` from an exact ceiling recurrence
`T n = a * T ((n + b - 1) / b) + f n`. -/
theorem of_ceilDiv {T f : ℕ → ℕ} {a b n₀ Tmin Tmax : ℕ} (hb : 0 < b)
    (hmax : ∀ n ≤ n₀, T n ≤ Tmax) (hmin : ∀ n, 1 ≤ n → n ≤ n₀ → Tmin ≤ T n)
    (hrec : ∀ n, n₀ < n → T n = a * T ((n + b - 1) / b) + f n) :
    DivideConquerEq T a b n₀ Tmin Tmax f :=
  of_between hmax hmin (fun _ _ => Nat.div_le_div_right (by omega)) (fun _ _ => le_rfl) hrec

end DivideConquerEq

end Cslib.ForMathlib.Nat
