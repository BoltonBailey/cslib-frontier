/-
Copyright (c) 2026 Samuel Schlesinger, Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Aviv Bar Natan
-/

module
-- upstream: candidate (to Mathlib's `Mathlib/Combinatorics/Choose/Bounds.lean` or cslib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Scaling bounds for binomial coefficients

Scaling the ground set by `q` scales the number of `d`-subsets by at least `q ^ d`
(`Nat.pow_mul_choose_le_choose_mul`). Consequently a fixed `d`-subset of the ground set lies in at
most a `q ^ (-d)` fraction of the `k`-subsets when the ground set has at least `q k` elements
(`Nat.pow_mul_choose_sub_le_choose`). Lowering `ℓ` by `s` scales the number of `ℓ`-subsets of an
`m`-set by at most `(ℓ / (m - ℓ + 1)) ^ s` (`Nat.choose_sub_mul_pow_le`), so by at most
`q ^ (-s)` when `(q + 1) ℓ ≤ m` (`Nat.pow_mul_choose_sub_le_choose_of_mul_le`). Conversely,
descending factorials and binomial coefficients grow at least as fast as powers on larger ground
sets (`Nat.descFactorial_mul_pow_le`, `Nat.choose_mul_pow_le`), which gives the block-avoidance
estimate `2 ^ r * C(b * m - m, b * r) ≤ C(b * m, b * r)` (`Nat.two_pow_mul_choose_sub_le`).
Shrinking the ground set from `m` to `d` shrinks the number of `s`-subsets by at most
`((m + 1 - s) / (d + 1 - s)) ^ s` (`Nat.pow_mul_choose_le_choose_mul_pow`), the estimate behind
the Kővári–Sós–Turán bound.

The number `n.multichoose k` of multisets of size `k` in `n` elements satisfies
`n.multichoose (k + 1) * (k + 1) = n.multichoose k * (n + k)`. Iterating this recurrence
compares the coefficients at two sizes with a power of one ratio. These are the successive
ratio bounds for the dimensions of spaces of homogeneous polynomials in
[OpenAI, §3][OpenAI2026DepthFive].

## Main results

* `Nat.pow_mul_descFactorial_le`, `Nat.pow_mul_choose_le_choose_mul`,
  `Nat.pow_mul_choose_sub_le_choose`: scaling the ground set scales descending factorials and
  binomial coefficients.
* `Nat.choose_sub_mul_pow_le`, `Nat.pow_mul_choose_sub_le_choose_of_mul_le`: lowering the subset
  size scales the binomial coefficient.
* `Nat.pow_mul_choose_le_choose_mul_pow`: shrinking the ground set shrinks the binomial
  coefficient by at most a power.
* `Nat.descFactorial_mul_pow_le`, `Nat.choose_mul_pow_le`,
  `Nat.choose_mul_sub_mul_pow_le`, `Nat.two_mul_pred_pow_le`, `Nat.two_pow_mul_choose_sub_le`:
  power comparisons and the block-avoidance binomial estimate.
* `Nat.choose_le_two_pow_mul_choose_sub`, `Nat.choose_le_two_pow_mul_choose_sub_of_two_mul_le`:
  shrinking the ground set by `d` scales `U.choose k` by at most `2 ^ k * (U - d).choose k` (when
  `2 * d + k ≤ U + 1`) or `2 ^ d * (U - d).choose k` (when `2 * k ≤ U - d + 1`).
* `Nat.prod_choose_partition_mul_pow_factorial`: ordered equal-block partition identity
  `(∏ i : Fin F, ((F - i.val) * m).choose m) * m.factorial ^ F = (F * m).factorial`.
* `Nat.pow_four_add_one_eq_choose`: binomial expansion
  `(m + 1) ^ 4 = 1 + 15 * m + 50 * C(m, 2) + 60 * C(m, 3) + 24 * C(m, 4)`.
* `Nat.multichoose_succ_mul`: the recurrence in the size.
* `Nat.multichoose_succ_sub_mul_pow_le`: lowering the size by `i` multiplies the coefficient
  by at most `(a / (a + n)) ^ i`.
* `Nat.multichoose_add_mul_pow_le`: raising the size by `j` multiplies the coefficient by at
  most `((b + n) / b) ^ j`.

## References

* [OpenAI, *Homogeneous depth-five lower bounds for iterated matrix
  multiplication*][OpenAI2026DepthFive], §3 (unrefereed preprint)
-/

public section

section

open scoped BigOperators

namespace Nat

/-- Termwise comparison of descending factorials: if `A (x - i) ≤ (y - i) B` for every `i < k`,
then `A ^ k x^{(k)} ≤ y^{(k)} B ^ k`. -/
private theorem pow_mul_descFactorial_le_descFactorial_mul_pow {A B x y : ℕ} :
    ∀ k, (∀ i < k, A * (x - i) ≤ (y - i) * B) →
      A ^ k * x.descFactorial k ≤ y.descFactorial k * B ^ k
  | 0, _ => by simp only [Nat.pow_zero, descFactorial_zero, Nat.mul_one, Nat.le_refl]
  | k + 1, h => by
    rw [descFactorial_succ, descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
    calc A ^ k * A * ((x - k) * x.descFactorial k)
        = A ^ k * x.descFactorial k * (A * (x - k)) := by ac_rfl
      _ ≤ y.descFactorial k * B ^ k * ((y - k) * B) :=
          Nat.mul_le_mul (pow_mul_descFactorial_le_descFactorial_mul_pow k fun i hi =>
            h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))
      _ = (y - k) * y.descFactorial k * (B ^ k * B) := by ac_rfl

/-- The binomial form of `pow_mul_descFactorial_le_descFactorial_mul_pow`: if
`A (x - i) ≤ (y - i) B` for every `i < k`, then `A ^ k C(x, k) ≤ C(y, k) B ^ k`. -/
private theorem pow_mul_choose_le_choose_mul_pow_of_le {A B x y : ℕ} (k : ℕ)
    (h : ∀ i < k, A * (x - i) ≤ (y - i) * B) :
    A ^ k * x.choose k ≤ y.choose k * B ^ k := by
  have H := pow_mul_descFactorial_le_descFactorial_mul_pow k h
  rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose,
    Nat.mul_left_comm, Nat.mul_assoc] at H
  exact Nat.le_of_mul_le_mul_left H (factorial_pos k)

/-- One factor of `pow_mul_descFactorial_le`: `q (k - i) ≤ q k - i` for `1 ≤ q`, stated with a
factor `1` to fit `pow_mul_descFactorial_le_descFactorial_mul_pow`. -/
private theorem mul_sub_le_mul_sub {q : ℕ} (hq : 1 ≤ q) (k i : ℕ) :
    q * (k - i) ≤ (q * k - i) * 1 := by
  rw [Nat.mul_one, Nat.mul_sub_left_distrib]
  exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left i hq) (q * k)

/-- Scaling the ground set by `q ≥ 1` scales a descending factorial by at least `q ^ d`. -/
theorem pow_mul_descFactorial_le {q : ℕ} (hq : 1 ≤ q) (k d : ℕ) :
    q ^ d * k.descFactorial d ≤ (q * k).descFactorial d := by
  simpa only [Nat.one_pow, Nat.mul_one] using
    pow_mul_descFactorial_le_descFactorial_mul_pow d fun i _ => mul_sub_le_mul_sub hq k i

/-- Scaling the ground set by `q ≥ 1` scales the number of `d`-subsets by at least `q ^ d`. -/
theorem pow_mul_choose_le_choose_mul {q : ℕ} (hq : 1 ≤ q) (k d : ℕ) :
    q ^ d * k.choose d ≤ (q * k).choose d := by
  simpa only [Nat.one_pow, Nat.mul_one] using
    pow_mul_choose_le_choose_mul_pow_of_le d fun i _ => mul_sub_le_mul_sub hq k i

/-- A `d`-subset of an `n`-set lies in at most a `q ^ (-d)` fraction of its `k`-subsets when
`q k ≤ n`. -/
theorem pow_mul_choose_sub_le_choose {q n k d : ℕ} (hq : 1 ≤ q) (hd : d ≤ k) (hn : q * k ≤ n) :
    q ^ d * (n - d).choose (k - d) ≤ n.choose k := by
  have h := Nat.mul_le_mul_right ((n - d).choose (k - d))
    ((pow_mul_choose_le_choose_mul hq k d).trans (choose_le_choose d hn))
  rw [← choose_mul (n := n) hd, Nat.mul_right_comm] at h
  exact Nat.le_of_mul_le_mul_right h (choose_pos hd)

/-- Lowering `ℓ` by `s` scales the number of `ℓ`-subsets of an `m`-set by at most
`(ℓ / (m - ℓ + 1)) ^ s`. -/
theorem choose_sub_mul_pow_le {m ℓ s : ℕ} (hs : s ≤ ℓ) (hℓ : ℓ ≤ m) :
    m.choose (ℓ - s) * (m - ℓ + 1) ^ s ≤ m.choose ℓ * ℓ ^ s := by
  induction s with
  | zero => simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one, Nat.le_refl]
  | succ s ih =>
    have hstep := choose_succ_right_eq m (ℓ - (s + 1))
    rw [show ℓ - (s + 1) + 1 = ℓ - s by omega] at hstep
    have h₁ : m.choose (ℓ - (s + 1)) * (m - ℓ + 1) ≤ m.choose (ℓ - s) * ℓ :=
      ((Nat.mul_le_mul_left _ (by omega)).trans_eq hstep.symm).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le ℓ s))
    rw [Nat.pow_succ, Nat.pow_succ]
    calc m.choose (ℓ - (s + 1)) * ((m - ℓ + 1) ^ s * (m - ℓ + 1))
        = m.choose (ℓ - (s + 1)) * (m - ℓ + 1) * (m - ℓ + 1) ^ s := by ac_rfl
      _ ≤ m.choose (ℓ - s) * (m - ℓ + 1) ^ s * ℓ := by
          simpa only [Nat.mul_right_comm] using Nat.mul_le_mul_right ((m - ℓ + 1) ^ s) h₁
      _ ≤ m.choose ℓ * (ℓ ^ s * ℓ) := by
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ℓ (ih (by omega))

/-- If `ℓ` and `q ℓ` together fit into `m`, lowering `ℓ` by `s ≤ ℓ` divides the number of
`ℓ`-subsets of an `m`-set by at least `q ^ s`. -/
theorem pow_mul_choose_sub_le_choose_of_mul_le {m ℓ s q : ℕ} (hs : s ≤ ℓ)
    (hℓ : (q + 1) * ℓ ≤ m) : q ^ s * m.choose (ℓ - s) ≤ m.choose ℓ := by
  have hℓm : ℓ ≤ m := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos q)).trans hℓ
  have hqℓ : q * ℓ ≤ m - ℓ + 1 := by
    rw [Nat.add_mul, Nat.one_mul] at hℓ
    omega
  refine Nat.le_of_mul_le_mul_right (c := (m - ℓ + 1) ^ s) ?_ (Nat.pow_pos (by omega))
  calc q ^ s * m.choose (ℓ - s) * (m - ℓ + 1) ^ s
      ≤ q ^ s * (m.choose ℓ * ℓ ^ s) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (choose_sub_mul_pow_le hs hℓm)
    _ ≤ m.choose ℓ * (m - ℓ + 1) ^ s := by
        rw [Nat.mul_left_comm, ← Nat.mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqℓ s)

/-- One factor of `descFactorial_mul_pow_le`: `n (s - i) ≤ (n - i) s` for `s ≤ n`. -/
private theorem mul_sub_le_sub_mul {s n : ℕ} (h : s ≤ n) (i : ℕ) : n * (s - i) ≤ (n - i) * s := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.mul_comm i s]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i h) (n * s)

/-- Descending factorials compare like powers: `s^{(k)} / n^{(k)} ≤ (s / n)^k` for `s ≤ n`. -/
theorem descFactorial_mul_pow_le {s n : ℕ} (h : s ≤ n) (k : ℕ) :
    s.descFactorial k * n ^ k ≤ s ^ k * n.descFactorial k := by
  rw [Nat.mul_comm, Nat.mul_comm (s ^ k)]
  exact pow_mul_descFactorial_le_descFactorial_mul_pow k fun i _ => mul_sub_le_sub_mul h i

/-- For `a ≤ s`, `C(a, k) * s ^ k ≤ C(s, k) * a ^ k`. -/
theorem choose_mul_pow_le {a s : ℕ} (has : a ≤ s) (k : ℕ) :
    a.choose k * s ^ k ≤ s.choose k * a ^ k := by
  rw [Nat.mul_comm]
  exact pow_mul_choose_le_choose_mul_pow_of_le k fun i _ => mul_sub_le_sub_mul has i

/-- Shrinking the ground set from `m` to `d ≤ m` shrinks the number of `s`-subsets by at most
`((m + 1 - s) / (d + 1 - s)) ^ s`: `(d + 1 - s) ^ s C(m, s) ≤ C(d, s) (m + 1 - s) ^ s`. -/
theorem pow_mul_choose_le_choose_mul_pow {d m s : ℕ} (hdm : d ≤ m) :
    (d + 1 - s) ^ s * m.choose s ≤ d.choose s * (m + 1 - s) ^ s := by
  rcases Nat.lt_or_ge d s with hds | hsd
  · rcases s with _ | s
    · simp only [Nat.pow_zero, Nat.mul_one, choose_zero_right, Nat.le_refl]
    · rw [show d + 1 - (s + 1) = 0 by omega, Nat.zero_pow (Nat.succ_pos s), Nat.zero_mul]
      exact Nat.zero_le _
  refine pow_mul_choose_le_choose_mul_pow_of_le s fun k hk => ?_
  rw [show m - k = (d - k) + (m - d) by omega, show m + 1 - s = (d + 1 - s) + (m - d) by omega,
    Nat.mul_add, Nat.mul_add, Nat.mul_comm (d - k) (d + 1 - s)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (m - d) (by omega)) _

/-- `C(b * m - m, k) * b ^ k ≤ C(b * m, k) * (b - 1) ^ k`. -/
theorem choose_mul_sub_mul_pow_le (b m k : ℕ) :
    (b * m - m).choose k * b ^ k ≤ (b * m).choose k * (b - 1) ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases k with _ | k <;> simp
  · rw [show b * m - m = (b - 1) * m by rw [Nat.sub_mul, Nat.one_mul]]
    have h := choose_mul_pow_le (Nat.mul_le_mul_right m (Nat.sub_le b 1)) k
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hm)

/-- Bernoulli's inequality in `ℕ`: `d ^ (k + 1) + (k + 1) * d ^ k ≤ (d + 1) ^ (k + 1)`. -/
private theorem pow_add_mul_pow_le (d : ℕ) :
    ∀ k, d ^ (k + 1) + (k + 1) * d ^ k ≤ (d + 1) ^ (k + 1)
  | 0 => by simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.mul_one, Nat.le_refl]
  | k + 1 => by
    calc d ^ (k + 2) + (k + 2) * d ^ (k + 1)
        ≤ (d ^ (k + 1) + (k + 1) * d ^ k) * (d + 1) := by
          rw [Nat.mul_add, Nat.add_mul (d ^ (k + 1)), Nat.mul_one, Nat.mul_assoc,
            Nat.pow_succ d (k + 1), Nat.pow_succ d k, Nat.succ_mul (k + 1)]
          omega
      _ ≤ (d + 1) ^ (k + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) (pow_add_mul_pow_le d k)

/-- For `1 ≤ b`, `2 * (b - 1) ^ b ≤ b ^ b`. -/
theorem two_mul_pred_pow_le {b : ℕ} (hb : 1 ≤ b) :
    2 * (b - 1) ^ b ≤ b ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.two_mul]
  have hstep : d ^ (d + 1) ≤ (d + 1) * d ^ d :=
    (Nat.pow_succ' (m := d)).trans_le (Nat.mul_le_mul_right (d ^ d) (Nat.le_succ d))
  exact (Nat.add_le_add_left hstep _).trans (pow_add_mul_pow_le d d)

/-- For `1 ≤ b`, `2 ^ r * C(b * m - m, b * r) ≤ C(b * m, b * r)`. -/
theorem two_pow_mul_choose_sub_le {b m : ℕ} (hb : 1 ≤ b) (r : ℕ) :
    2 ^ r * (b * m - m).choose (b * r) ≤ (b * m).choose (b * r) := by
  have hpow : 2 ^ r * (b - 1) ^ (b * r) ≤ b ^ (b * r) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pred_pow_le hb) r
  refine Nat.le_of_mul_le_mul_right (c := b ^ (b * r)) ?_ (Nat.pow_pos hb)
  calc 2 ^ r * (b * m - m).choose (b * r) * b ^ (b * r)
      ≤ 2 ^ r * ((b * m).choose (b * r) * (b - 1) ^ (b * r)) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (choose_mul_sub_mul_pow_le b m (b * r))
    _ ≤ (b * m).choose (b * r) * b ^ (b * r) := by
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ hpow

/-- Shrinking `U` by `d` (`k ≤ U - d`, `2 * d + k ≤ U + 1`) multiplies `choose · k` by `≤ 2 ^ k`. -/
theorem choose_le_two_pow_mul_choose_sub {U d k : ℕ} (hk : k ≤ U - d) (h : 2 * d + k ≤ U + 1) :
    U.choose k ≤ 2 ^ k * (U - d).choose k := by
  refine Nat.le_of_mul_le_mul_left (c := (U - d + 1 - k) ^ k) ?_ (Nat.pow_pos (by omega))
  calc (U - d + 1 - k) ^ k * U.choose k
      ≤ (U - d).choose k * (U + 1 - k) ^ k :=
        pow_mul_choose_le_choose_mul_pow (d := U - d) (m := U) (s := k) (Nat.sub_le U d)
    _ ≤ (U - d).choose k * (2 * (U - d + 1 - k)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
    _ = (U - d + 1 - k) ^ k * (2 ^ k * (U - d).choose k) := by
        rw [Nat.mul_pow]
        ac_rfl

/-- Shrinking `N` by `d` (`k ≤ N - d`, `2 * k ≤ N - d + 1`) multiplies `choose · k` by `≤ 2 ^ d`. -/
theorem choose_le_two_pow_mul_choose_sub_of_two_mul_le {N d k : ℕ}
    (hk : k ≤ N - d) (h2k : 2 * k ≤ N - d + 1) :
    N.choose k ≤ 2 ^ d * (N - d).choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa only [choose_zero_right, Nat.mul_one] using Nat.one_le_two_pow
  have h1 := choose_mul (n := N) (k := k + d) (s := k) (Nat.le_add_right k d)
  have h2 := choose_mul (n := N) (k := k + d) (s := d) (Nat.le_add_left d k)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel, ← choose_symm_add] at h2
  have hle := Nat.mul_le_mul_right ((N - d).choose k)
    (choose_le_two_pow_mul_choose_sub (U := N) (d := k) (k := d) (by omega) (by omega))
  rw [← h1.symm.trans h2, Nat.mul_right_comm] at hle
  exact Nat.le_of_mul_le_mul_right hle (choose_pos (by omega))

/-- Multinomial identity `(∏_{i < F} C((F - i) * m, m)) * (m!)^F = (F * m)!` counting ordered
partitions of an `(F * m)`-element set into `F` blocks of size `m`. -/
theorem prod_choose_partition_mul_pow_factorial (F m : ℕ) :
    (∏ i : Fin F, ((F - i.val) * m).choose m) * m.factorial ^ F = (F * m).factorial := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero, Nat.pow_succ,
      Finset.prod_congr rfl fun i _ => by rw [Fin.val_succ, Nat.succ_sub_succ]]
    have hchoose := choose_mul_factorial_mul_factorial
      (Nat.le_mul_of_pos_left m (Nat.succ_pos F))
    rw [show (F + 1) * m - m = F * m by rw [Nat.succ_mul, Nat.add_sub_cancel]] at hchoose
    rw [← hchoose, ← ih]
    ac_rfl

/-- Binomial expansion `(m + 1) ^ 4 = 1 + 15 * m + 50 * C(m, 2) + 60 * C(m, 3) + 24 * C(m, 4)`. -/
theorem pow_four_add_one_eq_choose (m : ℕ) :
    (m + 1) ^ 4 = 1 + 15 * m + 50 * m.choose 2 + 60 * m.choose 3 + 24 * m.choose 4 := by
  rcases m with _ | _ | _ | n
  · decide
  · decide
  · decide
  · have h2 := ((n + 3).descFactorial_eq_factorial_mul_choose 2).symm
    have h3 := ((n + 3).descFactorial_eq_factorial_mul_choose 3).symm
    have h4 := ((n + 3).descFactorial_eq_factorial_mul_choose 4).symm
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.mul_one,
      Nat.add_sub_cancel_right] at h2 h3 h4
    grind

/-- The recurrence of multiset coefficients in the size of the multiset. -/
theorem multichoose_succ_mul (n k : ℕ) :
    n.multichoose (k + 1) * (k + 1) = n.multichoose k * (n + k) := by
  cases n with
  | zero => cases k <;> simp
  | succ n =>
    rw [multichoose_eq, multichoose_eq, show n + 1 + (k + 1) - 1 = n + k + 1 by omega,
      show n + 1 + k - 1 = n + k by omega, Nat.mul_comm _ (n + 1 + k),
      show n + 1 + k = n + k + 1 by omega, ← add_one_mul_choose_eq]

/-- Lowering the size from `a` to `a - i` multiplies a multiset coefficient in `n + 1` elements
by at most `(a / (a + n)) ^ i`. -/
theorem multichoose_succ_sub_mul_pow_le (n : ℕ) {a i : ℕ} (h : i ≤ a) :
    (n + 1).multichoose (a - i) * (a + n) ^ i ≤ (n + 1).multichoose a * a ^ i := by
  induction i with
  | zero => simp only [Nat.sub_zero, Nat.pow_zero, Nat.mul_one, Nat.le_refl]
  | succ i ih =>
    have hstep : (n + 1).multichoose (a - (i + 1)) * (a + n) ≤ (n + 1).multichoose (a - i) * a := by
      set c := a - (i + 1)
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < n + 1 + c by omega)
      rw [Nat.mul_right_comm, ← multichoose_succ_mul, show c + 1 = a - i by omega, Nat.mul_assoc,
        Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      set d := a - (c + 1)
      rw [show a - i = c + 1 by omega, show a + n = (n + 1 + c) + d by omega,
        show a = (c + 1) + d by omega, Nat.mul_add (c + 1), Nat.add_mul (c + 1), Nat.mul_comm d]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) _
    rw [Nat.pow_succ, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_right_comm _ ((a + n) ^ i)]
    exact (Nat.mul_le_mul_right _ hstep).trans (by
      simpa only [Nat.mul_right_comm, Nat.mul_assoc] using Nat.mul_le_mul_right a (ih (by omega)))

/-- Raising the size from `b` to `b + j` multiplies a multiset coefficient in `n` elements by at
most `((b + n) / b) ^ j`. -/
theorem multichoose_add_mul_pow_le (n b j : ℕ) :
    n.multichoose (b + j) * b ^ j ≤ n.multichoose b * (b + n) ^ j := by
  induction j with
  | zero => simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one, Nat.le_refl]
  | succ j ih =>
    have hstep : n.multichoose (b + j + 1) * b ≤ n.multichoose (b + j) * (b + n) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (b + j))
      rw [Nat.mul_right_comm, multichoose_succ_mul, Nat.mul_assoc, Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm n b, Nat.mul_comm j b]
      omega
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_right_comm _ (b ^ j)]
    exact (Nat.mul_le_mul_right _ hstep).trans
      (by simpa only [Nat.mul_right_comm, Nat.mul_assoc] using Nat.mul_le_mul_right (b + n) ih)

end Nat

end
