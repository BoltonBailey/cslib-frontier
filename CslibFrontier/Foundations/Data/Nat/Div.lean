/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (to Mathlib's `Mathlib/Data/Nat/Defs.lean` or cslib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Dividing repeatedly by a power and quotient-remainder arithmetic

Facts about `n / b ^ j` for the stages of an argument that divides a quantity by `b` at each step,
and exact quotient identities for division by `m` with remainder strictly below `m`.

## Main results

* `Nat.le_div_pow_of_mul_pow_le`: lower bound on `n / b ^ j` when `a * b ^ d ≤ n` and `j ≤ d`.
* `Nat.sum_range_le_of_pow_mul_le`: a geometric bound for nonnegative integer terms.
* `Nat.mul_div_pow_succ_le`: `b * (n / b ^ (j + 1)) ≤ n / b ^ j`.
* `Nat.mul_div_le_mul_of_le_mul`: a bound `c ≤ L * d` gives `c * (v / d) ≤ L * v`.
* `Nat.mul_add_div_of_lt`, `Nat.add_mul_div_of_lt`: dividing `k * m + i` or `i + k * m` by `m`
  when `i < m` yields `k`.
* `Nat.mul_add_div_fin`: the same for `i : Fin m`.
* `Nat.add_sub_one_div_eq_ite`, `Nat.add_sub_one_div_le`, `Nat.div_lt_add_sub_one_div`: the ceiling
  `(a + b - 1) / b` is `a / b`, plus one when `b` does not divide `a`, is at most `a`, and strictly
  exceeds `v / b` whenever `v < a`.
* `Nat.eq_of_add_mul_eq`: `a + b * W = a' + b' * W` with `a, a' < W` forces `a = a'` and `b = b'`.
* `Nat.mul_add_inj_right`: `a₁ * B + b₁ = a₂ * B + b₂` with `b₁, b₂ < B` forces `a₁ = a₂` and
  `b₁ = b₂`.
* `Nat.add_sub_mod_mod_eq_ite`: difference of remainders modulo `d`, in the form
  `(a + d - b % d) % d`.
* `Nat.add_sub_mod_mod_eq_of_modEq`: a modular difference is determined by its congruence.
* `Nat.add_sub_one_sub_mod_eq_sub_one_iff`: for `i, i' < k`, adding `k - 1 - i` to `i'` gives
  `k - 1` modulo `k` exactly when `i' = i`.
* `Nat.sum_range_mul_ite_mod`: sums over `< n * ℓ` filtered by `q % ℓ = i` (for `i < ℓ`) equal sums
  of `k * ℓ + i` over `k < n`.
-/

public section

namespace Nat

/-- A coefficient bounded by `L * d` gives `c * (v / d) ≤ L * v`, including a zero divisor. -/
theorem mul_div_le_mul_of_le_mul {c L d : ℕ} (v : ℕ) (h : c ≤ L * d) :
    c * (v / d) ≤ L * v :=
  (Nat.mul_le_mul_right _ h).trans
    (Nat.mul_assoc L d _ ▸ Nat.mul_le_mul_left L (Nat.mul_div_le v d))

/-- If `a b ^ d ≤ n`, then `a ≤ n / b ^ j` for every `j ≤ d`. -/
theorem le_div_pow_of_mul_pow_le {a b d j n : ℕ} (hb : 0 < b) (hj : j ≤ d) (h : a * b ^ d ≤ n) :
    a ≤ n / b ^ j :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos hb)).mpr
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hj)).trans h)

/-- When `b ^ (i + d) * f i ≤ c` on the range, compare the sum with the geometric series
starting at `c / b ^ d`. -/
theorem sum_range_le_of_pow_mul_le {b c n d : ℕ} {f : ℕ → ℕ} (hb : 2 ≤ b)
    (h : ∀ i < n, b ^ (i + d) * f i ≤ c) :
    ∑ i ∈ Finset.range n, f i ≤ (c / b ^ d) * b / (b - 1) := by
  have hb0 : 0 < b := Nat.lt_of_lt_of_le (by decide) hb
  have hb1 : 0 < b - 1 := Nat.sub_pos_of_lt hb
  induction n generalizing d f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.add_comm]
    have h0 : f 0 ≤ c / b ^ d := (Nat.le_div_iff_mul_le (Nat.pow_pos hb0)).mpr
      (Nat.mul_comm _ _ ▸ Nat.zero_add d ▸ h 0 (Nat.succ_pos n))
    have hrest : ∑ i ∈ Finset.range n, f (i + 1) ≤ (c / b ^ d) / (b - 1) :=
      (ih fun i hi => Nat.add_right_comm i 1 d ▸ h _ (Nat.succ_lt_succ hi)).trans
        (Nat.div_le_div_right (Nat.pow_succ b d ▸ Nat.div_div_eq_div_mul c (b ^ d) b ▸
          Nat.div_mul_le_self (c / b ^ d) b))
    exact (Nat.add_le_add h0 hrest).trans_eq (by
      rw [Nat.add_comm, ← Nat.add_mul_div_right _ _ hb1, Nat.add_comm,
        ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.le_of_lt hb)])

/-- Dividing by one more power of `b`: `b (n / b ^ (j + 1)) ≤ n / b ^ j`. -/
theorem mul_div_pow_succ_le (n b j : ℕ) : b * (n / b ^ (j + 1)) ≤ n / b ^ j := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

/-- Dividing `k * m + i` by `m` when `i < m` yields `k`. -/
theorem mul_add_div_of_lt (k : ℕ) {i m : ℕ} (hi : i < m) : (k * m + i) / m = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi,
    Nat.zero_add]

/-- Dividing `i + k * m` by `m` when `i < m` yields `k`. -/
theorem add_mul_div_of_lt (k : ℕ) {i m : ℕ} (hi : i < m) : (i + k * m) / m = k := by
  rw [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, Nat.zero_add]

/-- Rounding `a / b` up adds one exactly when `b` does not divide `a`. -/
theorem add_sub_one_div_eq_ite {a b : ℕ} (hb : 0 < b) :
    (a + b - 1) / b = a / b + if 0 < a % b then 1 else 0 := by
  have hd := Nat.div_add_mod a b
  have hm := Nat.mod_lt a hb
  rw [show a + b - 1 = (a % b + b - 1) + b * (a / b) by omega, Nat.add_mul_div_left _ _ hb,
    Nat.add_comm]
  split_ifs with h
  · exact congrArg (a / b + ·) (Nat.div_eq_of_lt_le (by omega) (by omega))
  · exact congrArg (a / b + ·) (Nat.div_eq_of_lt (by omega))

/-- Rounding `a / b` up via `(a + b - 1) / b` is at most `a` for `0 < b`. -/
theorem add_sub_one_div_le (a : ℕ) {b : ℕ} (hb : 0 < b) : (a + b - 1) / b ≤ a :=
  (Nat.div_le_iff_le_mul_add_pred hb).mpr (by have := Nat.le_mul_of_pos_left a hb; omega)

/-- Every `v < a` satisfies `v / b < (a + b - 1) / b` for `0 < b`. -/
theorem div_lt_add_sub_one_div {v a b : ℕ} (hv : v < a) (hb : 0 < b) :
    v / b < (a + b - 1) / b :=
  (Nat.div_lt_iff_lt_mul hb).mpr (by have := Nat.lt_div_mul_add (a := a + b - 1) hb; omega)

/-- Division with remainder by `W` is unique: `a + b * W = a' + b' * W` with `a, a' < W` forces
`a = a'` and `b = b'`. -/
theorem eq_of_add_mul_eq {W a a' b b' : ℕ} (ha : a < W) (ha' : a' < W)
    (h : a + b * W = a' + b' * W) : a = a' ∧ b = b' := by
  have hW := Nat.zero_lt_of_lt ha
  have e := (Nat.div_mod_unique (a := a + b * W) hW).2 ⟨by rw [Nat.mul_comm], ha⟩
  have e' := (Nat.div_mod_unique (a := a + b * W) hW).2 ⟨by rw [h, Nat.mul_comm], ha'⟩
  exact ⟨e.2.symm.trans e'.2, e.1.symm.trans e'.1⟩

/-- Injectivity of row-major index encoding `a * B + b` for `b < B`. -/
theorem mul_add_inj_right {B a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < B) (hb₂ : b₂ < B)
    (heq : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  let h := eq_of_add_mul_eq hb₁ hb₂ (by simpa only [Nat.add_comm] using heq)
  ⟨h.2, h.1⟩

/-- Dividing `k * m + i` by `m` for `i : Fin m` yields `k`. -/
theorem mul_add_div_fin (k : ℕ) {m : ℕ} (i : Fin m) : (k * m + i) / m = k :=
  mul_add_div_of_lt k i.isLt

/-- Difference of remainders modulo `d`, in the form `(a + d - b % d) % d`. -/
theorem add_sub_mod_mod_eq_ite (a b d : ℕ) (hd : 0 < d) :
    (a + d - b % d) % d = if a % d < b % d then a % d + d - b % d else a % d - b % d := by
  have ha := Nat.mod_lt a hd
  have hb := Nat.mod_lt b hd
  have hdiv := Nat.div_add_mod a d
  rw [show a + d - b % d = (a % d + d - b % d) + d * (a / d) by omega, Nat.add_mul_mod_self_left]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show a % d + d - b % d = (a % d - b % d) + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- A modular difference is determined by the congruence it satisfies. -/
theorem add_sub_mod_mod_eq_of_modEq {a b c d : ℕ} (hd : 0 < d) (hc : c < d)
    (he : c + b ≡ a [MOD d]) : (a + d - b % d) % d = c := by
  have hb := Nat.mod_lt b hd
  have h1 : (a + d - b % d) + b ≡ c + b [MOD d] :=
    ((Nat.mod_modEq b d).symm.add_left _).trans
      ((Nat.sub_add_cancel (n := a + d) (m := b % d) (by omega) ▸
        Nat.add_modEq_right (a := a) (n := d)).trans he.symm)
  rw [Nat.ModEq.add_right_cancel' b h1, Nat.mod_eq_of_lt hc]

/-- Sums over the positions of `n` blocks of length `ℓ` whose position within the block is `i`, as
sums over the blocks. -/
theorem sum_range_mul_ite_mod {M : Type*} [AddCommMonoid M] (n : ℕ) {i ℓ : ℕ} (hi : i < ℓ)
    (F : ℕ → M) :
    ∑ q ∈ Finset.range (n * ℓ), (if q % ℓ = i then F q else 0) =
      ∑ k ∈ Finset.range n, F (k * ℓ + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_congr rfl fun r hr => if_congr (by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)])
      rfl rfl]
    simp only [Finset.sum_ite_eq', Finset.mem_range.mpr hi, ↓reduceIte]

/-- For `i, i' < k`, adding `k - 1 - i` to `i'` gives `k - 1` modulo `k` exactly when `i' = i`:
the rotation of `ℤ/k` taking `i` to `k - 1` is injective. -/
theorem add_sub_one_sub_mod_eq_sub_one_iff {k i i' : ℕ} (hi : i < k) (hi' : i' < k) :
    (i' + (k - 1 - i)) % k = k - 1 ↔ i' = i := by
  rcases le_or_gt i' i with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

end Nat
