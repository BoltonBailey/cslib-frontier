/-
Copyright (c) 2026 Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Basic.lean`)

public import CslibFrontier.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inequalities on powers of natural numbers

Elementary inequalities on powers and products of natural numbers: powers of polynomial bounds
`M * Y ^ q`, powers of two with scaled exponents (products and sums of quantities bounded by
`2 ^ (a * k)` and `2 ^ (b * k)`), and bounds by exponentials.

## Main results

* `Nat.mul_le_two_pow_add_mul`: `x ≤ 2 ^ (a * k) → y ≤ 2 ^ (b * k) → x * y ≤ 2 ^ ((a + b) * k)`.
* `Nat.add_le_two_pow_add_add_one_mul`:
  `1 ≤ k → x ≤ 2 ^ (a * k) → y ≤ 2 ^ (b * k) → x + y ≤ 2 ^ ((a + b + 1) * k)`.
* `Nat.pow_le_pow_mul_pow_of_le_mul_pow`: `a ≤ M * Y ^ q → a ^ k ≤ M ^ k * Y ^ (q * k)`.
* `Nat.add_one_pow_le_of_le_mul_pow`:
  `0 < Y → L ≤ p * Y ^ q → (L + 1) ^ k ≤ (p + 1) ^ k * Y ^ (q * k)`.
* `Nat.le_two_pow_mul`: `1 ≤ k → c ≤ 2 ^ (c * k)`.
* `Nat.mul_add_one_pow_le`: `(R + 1) * d ≤ M → R * (M + 1) ^ d ≤ (R + 1) * M ^ d`.
* `Nat.add_two_le_two_pow`: `2 ≤ t → t + 2 ≤ 2 ^ t`.
* `Nat.two_mul_lt_two_pow`: `3 ≤ w → 2 * w < 2 ^ w`.
* `Nat.sq_le_two_pow`: `4 ≤ s → s ^ 2 ≤ 2 ^ s`.
* `Nat.pow_le_two_pow`: `1 ≤ D → 4 * D ^ 2 ≤ b → b ^ D ≤ 2 ^ b`.
* `Nat.succ_pow_sub_pow_le`: `(c + 1) ^ (j + 1) - c ^ (j + 1) ≤ (j + 1) * (c + 1) ^ j`.
* `Nat.add_le_two_pow_max_succ`: `l₀ ≤ 2 ^ d₀ → l₁ ≤ 2 ^ d₁ → l₀ + l₁ ≤ 2 ^ (max d₀ d₁ + 1)`.
* `Nat.pow_mul_add_one_le_of_pow_le`: `b ≠ 0 → x ≤ y → y ^ (2 b E a) ≤ v ^ b → x ^ (2 E) ≤ v →
  x ^ (E (a + 1)) ≤ v`.
* `Nat.mul_pow_le_pow_of_add_le`: `2 ≤ L → k + e ≤ C → k * L ^ e ≤ L ^ C`.

## References

* [N. Alon, Y. Matias, M. Szegedy, *The space complexity of approximating the frequency
  moments*, proof of Theorem 2.1][AlonMatiasSzegedy1999]
* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  proof of Theorem K.7, p. 59 (`Nat.pow_mul_add_one_le_of_pow_le`, with `x = lg v` and
  `y = lg m`); module `Nc.End.PermThm` (`lg_pow_transport`); proof of Theorem H.2, p. 47
  (`Nat.mul_pow_le_pow_of_add_le`, bounded factors absorbed in `Λ = (lg M) ^ C`); module
  `Paper.Tree` (`const_mul_pow_le`)
-/

public section

namespace Nat

/-- Products of numbers below `2 ^ (a * k)` and `2 ^ (b * k)` are below `2 ^ ((a + b) * k)`. -/
theorem mul_le_two_pow_add_mul {k a b x y : ℕ} (hx : x ≤ 2 ^ (a * k))
    (hy : y ≤ 2 ^ (b * k)) : x * y ≤ 2 ^ ((a + b) * k) :=
  (Nat.mul_le_mul hx hy).trans_eq (by rw [← Nat.pow_add, ← Nat.add_mul])

/-- Inductive step for binary-tree leaf-count bounds: if two subtrees of depths `d₀` and `d₁` have
at most `2 ^ d₀` and `2 ^ d₁` leaves, then their parent has at most `2 ^ (max d₀ d₁ + 1)`
leaves. -/
theorem add_le_two_pow_max_succ {l₀ l₁ d₀ d₁ : ℕ}
    (h₀ : l₀ ≤ 2 ^ d₀) (h₁ : l₁ ≤ 2 ^ d₁) :
    l₀ + l₁ ≤ 2 ^ (max d₀ d₁ + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_le_add (h₀.trans (Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)))
    (h₁.trans (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _)))

/-- Sums of numbers below `2 ^ (a * k)` and `2 ^ (b * k)` are below `2 ^ ((a + b + 1) * k)`. -/
theorem add_le_two_pow_add_add_one_mul {k a b x y : ℕ} (hk : 1 ≤ k) (hx : x ≤ 2 ^ (a * k))
    (hy : y ≤ 2 ^ (b * k)) : x + y ≤ 2 ^ ((a + b + 1) * k) :=
  (add_le_two_pow_max_succ hx hy).trans (Nat.pow_le_pow_right Nat.two_pos (by grind))

/-- Powers of a polynomial bound: `a ≤ M Y ^ q` gives `a ^ k ≤ M ^ k Y ^ (q k)`. -/
theorem pow_le_pow_mul_pow_of_le_mul_pow {a M Y q : ℕ} (h : a ≤ M * Y ^ q) (k : ℕ) :
    a ^ k ≤ M ^ k * Y ^ (q * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (by rw [Nat.mul_pow, Nat.pow_mul])

/-- Powers of `L + 1` under a polynomial bound `L ≤ p Y ^ q` with `0 < Y`:
`(L + 1) ^ k ≤ (p + 1) ^ k Y ^ (q k)`. -/
theorem add_one_pow_le_of_le_mul_pow {L p q Y : ℕ} (hY : 0 < Y) (h : L ≤ p * Y ^ q) (k : ℕ) :
    (L + 1) ^ k ≤ (p + 1) ^ k * Y ^ (q * k) :=
  pow_le_pow_mul_pow_of_le_mul_pow (by nlinarith [Nat.one_le_pow q Y hY]) k

/-- A constant `c` is below `2 ^ (c * k)` for `k ≥ 1`. -/
theorem le_two_pow_mul (c k : ℕ) (hk : 1 ≤ k) : c ≤ 2 ^ (c * k) :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_right c hk))

/-- `(1 + 1 / M) ^ d ≤ 1 + 1 / R` when `(R + 1) d ≤ M`, without denominators. -/
theorem mul_add_one_pow_le {R M d : ℕ} (h : (R + 1) * d ≤ M) :
    R * (M + 1) ^ d ≤ (R + 1) * M ^ d := by
  have key (e : ℕ) : M * (M + 1) ^ e ≤ M ^ (e + 1) + e * (M + 1) ^ e := by
    induction e with
    | zero => simp
    | succ e ih =>
      have := Nat.mul_le_mul_left M ih
      rw [pow_succ (M + 1) e, pow_succ M (e + 1)]
      ring_nf at this ⊢
      omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < M by nlinarith)
    have h1 := Nat.mul_le_mul_left (R + 1) (key d)
    have h2 := Nat.mul_le_mul_right ((M + 1) ^ d) h
    rw [pow_succ] at h1
    linarith

/-- For `t ≥ 2`, `t + 2 ≤ 2 ^ t`. -/
theorem add_two_le_two_pow {t : ℕ} (ht : 2 ≤ t) : t + 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction <;> grind [Nat.pow_succ]

/-- For `w ≥ 3`, `2 * w < 2 ^ w`. -/
theorem two_mul_lt_two_pow {w : ℕ} (hw : 3 ≤ w) : 2 * w < 2 ^ w := by
  induction w, hw using Nat.le_induction <;> grind [Nat.pow_succ]

/-- For `s ≥ 4`, `s ^ 2 ≤ 2 ^ s`. -/
theorem sq_le_two_pow : ∀ {s : ℕ}, 4 ≤ s → s ^ 2 ≤ 2 ^ s
  | s, hs => by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih => grind [Nat.pow_succ, Nat.mul_le_mul_left k hk]

/-- For `1 ≤ D` and `4 * D ^ 2 ≤ b`, `b ^ D ≤ 2 ^ b`. -/
theorem pow_le_two_pow {D b : ℕ} (hD : 1 ≤ D) (hb : 4 * D ^ 2 ≤ b) :
    b ^ D ≤ 2 ^ b := by
  have hs : 4 * D ≤ b / D := (Nat.le_div_iff_mul_le hD).mpr (by nlinarith)
  have h1 : b ≤ (b / D) ^ 2 := by nlinarith [Nat.div_add_mod b D, Nat.mod_lt b hD]
  exact ((Nat.pow_le_pow_left (h1.trans (sq_le_two_pow (by nlinarith))) D).trans_eq
    (Nat.pow_mul 2 _ D).symm).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.div_mul_le_self b D))

/-- Consecutive `(j + 1)`-th powers differ by at most `(j + 1) (c + 1) ^ j`, the case `a = b + 1`
of `a ^ k - b ^ k ≤ (a - b) k a ^ (k - 1)` [AlonMatiasSzegedy1999, proof of Theorem 2.1]; a
specialization of Mathlib's `abs_pow_sub_pow_le`. -/
theorem succ_pow_sub_pow_le (c j : ℕ) :
    (c + 1) ^ (j + 1) - c ^ (j + 1) ≤ (j + 1) * (c + 1) ^ j := by
  rw [Nat.sub_le_iff_le_add]
  induction j with
  | zero => simp [Nat.add_comm]
  | succ j ih =>
    have := Nat.mul_le_mul_left c ih
    simp only [pow_succ] at this ⊢
    ring_nf at this ⊢
    omega

/-- Transporting a power bound to a smaller base: if `x ≤ y`, `y ^ (2 b E a) ≤ v ^ b` with
`b ≠ 0`, and `x ^ (2 E) ≤ v`, then `x ^ (E (a + 1)) ≤ v`. -/
theorem pow_mul_add_one_le_of_pow_le {x y v a b E : ℕ} (hb : b ≠ 0) (hxy : x ≤ y)
    (hy : y ^ (2 * b * E * a) ≤ v ^ b) (hx : x ^ (2 * E) ≤ v) : x ^ (E * (a + 1)) ≤ v := by
  refine (Nat.pow_le_pow_iff_left (n := 2 * b) (by omega)).1 ?_
  have h := Nat.mul_le_mul ((Nat.pow_le_pow_left hxy _).trans hy) (Nat.pow_le_pow_left hx b)
  convert h using 1 <;> ring

/-- A number times a power of `L ≥ 2` is at most a power: `k L ^ e ≤ L ^ C` if `k + e ≤ C`. -/
theorem mul_pow_le_pow_of_add_le {L k e C : ℕ} (hL : 2 ≤ L) (h : k + e ≤ C) :
    k * L ^ e ≤ L ^ C :=
  ((Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL k))).trans_eq
    (pow_add L k e).symm).trans (Nat.pow_le_pow_right (by omega) h)

end Nat
