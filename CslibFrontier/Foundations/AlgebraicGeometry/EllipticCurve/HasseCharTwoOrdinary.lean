/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.HasseCharTwoSupersingular
import CslibFrontier.Tactic.NatDegree

/-!
# Manin's proof of Hasse's bound in characteristic two: ordinary curves

Over a finite field `F` of characteristic two with `q = 2 ^ n` elements, a curve with `j ≠ 0` has
the normal form `Y² + X Y = f(X)` with `f = X³ + a X² + e` and `e ≠ 0`. Its twist over `F(T)` by
the Artin–Schreier extension `s² + T s = f(T)` is `Y² + X Y = X³ + (a + f(T) / T²) X² + e`.
Scaling `(x, y) ↦ (T² x, T³ y)` gives the model `Y² + T X Y = X³ + (T³ + e) X² + e T⁶` over
`F[T]`, whose `b`-invariants are those of `Y² + X Y = X³ + e` times `T²`, `T⁴`, `T⁶`, `T⁸`.
It satisfies `Cslib.ForMathlib.WeierstrassCurve.Manin.HasScaledBInvariants` with `D = T²`, and
Manin's height is read on `x / T²`.

The Frobenius point is `P₀ = (T^(q+2), T³ h)` with `h² + T^q h = f(T^q) + T^(2q-2) f(T)`, and
`Q = (T³, 0)` has height `1`. The group law gives
`x(P₀ - Q) / T² = T (T^(2q) + T^(q+1) + T^q + h) / (T^q - T)²`. In the reduced denominator `T`
occurs once, and `T - c` for `c ≠ 0` occurs squared exactly when `tr(f(c) / c²) = 0`, which is
when `Y² + c Y = f(c)` has two solutions; over `x = 0` the curve has one point. So
`d (P₀ - Q) = #E(F)`, and Manin's discriminant bound applies to `S = #E(F) - (q + 1)`.

## Main definitions

* `WeierstrassCurve.Manin.CharTwo.Ordinary.curve`: the curve `Y² + X Y = X³ + a X² + e`.

## Main results

* `WeierstrassCurve.hasse_bound_of_isCharTwoJNeZeroNF`: Hasse's bound for the normal form with
  `j ≠ 0`.

## Implementation notes

The twist, its points `P₀` and `Q`, its `b`-invariants, the exponents `expo`, the height
`d (P₀ - Q) = ∑_c expo c + 1` and the point count `#E(F) = 1 + ∑_c expo c` are private: they
serve only the bound.

## References

* [J. S. Chahal, A. Soomro, J. Top, *A supplement to Manin's proof of the Hasse
  inequality*][ChahalSoomroTop2014], which treats characteristic two.
-/

public section

noncomputable section

open Cslib Polynomial

namespace WeierstrassCurve.Manin.CharTwo.Ordinary

open Cslib.ForMathlib.WeierstrassCurve.Affine (natCard_point_eq_one_add_equation)
open Cslib.ForMathlib.WeierstrassCurve (cubicPoly cubicPoly_pow_card natDegree_cubicPoly)
open Cslib.ForMathlib.WeierstrassCurve.Manin (HasScaledBInvariants d d_some_of_x_eq
  d_some_eq_sum_add_one nonsingular_map_of_equation sq_le_of_d_eq_one
  X_sub_C_dvd_X_pow_card_sub_X)

section General

variable {k : Type*} [Field k]

/-- The curve `Y² + X Y = X³ + a X² + e`. -/
@[expose] def curve (a e : k) : WeierstrassCurve k := ⟨1, a, 0, 0, e⟩

/-- The scaled twist `Y² + T X Y = X³ + (T³ + e) X² + e T⁶` over `k[T]`. -/
private def twistPoly (e : k) : WeierstrassCurve k[X] := ⟨X, X ^ 3 + C e, 0, 0, C e * X ^ 6⟩

/-- The twist over `k(T) = RatFunc k`. -/
private def twist (e : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly e).map (algebraMap k[X] (RatFunc k))

variable [CharP k 2]

private lemma curve_Δ (a e : k) : (curve a e).Δ = e := by
  let _ : (curve a e).IsCharTwoJNeZeroNF := ⟨rfl, rfl, rfl⟩
  exact Δ_of_isCharTwoJNeZeroNF_of_char_two (curve a e)

private lemma twistPoly_Δ (e : k) : (twistPoly e).Δ = C e * X ^ 12 := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistPoly]
  linear_combination ((-32) * X ^ 6 * C e ^ 4 + (-24) * X ^ 8 * C e ^ 3 + (-96) * X ^ 9 * C e ^ 3 +
    (-6) * X ^ 10 * C e ^ 2 + (-48) * X ^ 11 * C e ^ 2 + (-1) * X ^ 12 * C e +
    (-312) * X ^ 12 * C e ^ 2 + (-6) * X ^ 13 * C e + (-24) * X ^ 14 * C e +
    (-32) * X ^ 15 * C e) * CharTwo.two_eq_zero (R := k[X])

variable {e : k}

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)`. -/
private lemma nonsingular_of_equation (he : e ≠ 0) {x y : k[X]}
    (h : (twistPoly e).toAffine.Equation x y) :
    (twist e).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  nonsingular_map_of_equation
    (by rw [twistPoly_Δ]; exact mul_ne_zero (C_ne_zero.2 he) (pow_ne_zero _ X_ne_zero)) h

variable (e) in
/-- `Q = (T³, 0)` lies on the twist (it is `(T, 0)` before scaling). -/
private lemma equation_Q : (twistPoly e).toAffine.Equation (X ^ 3) 0 := by
  rw [Affine.equation_iff]
  simp only [twistPoly]
  linear_combination ((-1) * X ^ 6 * C e + (-1) * X ^ 9) * CharTwo.two_eq_zero (R := k[X])

/-- The point `Q = (T³, 0)` of the twist. -/
private def Q (he : e ≠ 0) : (twist e).toAffine.Point :=
  .some _ _ (nonsingular_of_equation he (equation_Q e))

variable (e) in
/-- In characteristic two the scaled twist has the `b`-invariants of `Y² + X Y = X³ + e` times
`T²`, `T⁴`, `T⁶` and `T⁸`: it is a twist with `D = T²`. -/
private theorem hasScaledBInvariants_twist :
    HasScaledBInvariants (twist e) (curve 0 e) (X ^ 2) where
  ne_zero := pow_ne_zero 2 X_ne_zero
  b₂_eq := by
    rw [twist, map_b₂]
    congr 1
    simp only [b₂, twistPoly, curve, one_pow, mul_zero, add_zero, C_1, mul_one]
    linear_combination 2 * (X ^ 3 + C e) * CharTwo.two_eq_zero (R := k[X])
  b₄_eq := by
    rw [twist, map_b₄]
    congr 1
    simp [b₄, twistPoly, curve]
  b₆_eq := by
    rw [twist, map_b₆]
    congr 1
    simp only [b₆, twistPoly, curve, map_add, map_pow, map_mul, map_ofNat, map_zero]
    ring
  b₈_eq := by
    rw [twist, map_b₈]
    congr 1
    simp only [b₈, twistPoly, curve, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero,
      map_one]
    linear_combination 2 * (X ^ 3 + C e) * (C e * X ^ 6) * CharTwo.two_eq_zero (R := k[X])

private lemma d_Q (he : e ≠ 0) : d (X ^ 2) (Q he) = 1 := by
  rw [Q, d_some_of_x_eq (pow_ne_zero 2 X_ne_zero) _ X (congrArg _ (pow_succ X 2)), natDegree_X]

/-! ### The `y`-coordinate of the Frobenius point -/

variable (e) in
/-- `h₀ = 0`, `h_{m+1} = h_m² + T ^ (2 ^ (m + 1) - 2) f`; for `q = 2 ^ n`, `T³ h_n` is the
`y`-coordinate of the Frobenius point. -/
private def hSeq (a : k) : ℕ → k[X]
  | 0 => 0
  | m + 1 => hSeq a m ^ 2 + X ^ (2 ^ (m + 1) - 2) * cubicPoly a 0 e

variable (e) in
/-- `h_m² + T^(2^m) h_m = f ^ 2 ^ m + T ^ (2 ^ (m + 1) - 2) f` in characteristic two. -/
private lemma hSeq_sq_add (a : k) (m : ℕ) :
    hSeq e a m ^ 2 + X ^ 2 ^ m * hSeq e a m =
      cubicPoly a 0 e ^ 2 ^ m + X ^ (2 ^ (m + 1) - 2) * cubicPoly a 0 e := by
  induction m with
  | zero =>
    rw [show (2 : ℕ) ^ (0 + 1) - 2 = 0 by norm_num]
    simp [hSeq, CharTwo.add_self_eq_zero]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h2 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
    have h3 := Nat.one_le_two_pow (n := m)
    have hA : (X : k[X]) ^ (2 ^ (m + 1 + 1) - 2) = (X ^ 2 ^ m) ^ 2 * X ^ (2 ^ (m + 1) - 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hB : (X : k[X]) ^ 2 ^ (m + 1) = (X ^ 2 ^ m) ^ 2 := by rw [← pow_mul, pow_succ]
    have hC : cubicPoly a 0 e ^ 2 ^ (m + 1) = (cubicPoly a 0 e ^ 2 ^ m) ^ 2 := by
      rw [← pow_mul, pow_succ]
    simp only [hSeq]
    rw [hA, hB, hC]
    linear_combination (hSeq e a m ^ 2 + X ^ 2 ^ m * hSeq e a m + cubicPoly a 0 e ^ 2 ^ m +
        X ^ (2 ^ (m + 1) - 2) * cubicPoly a 0 e) * ih +
      ((-1) * X ^ 2 ^ m * hSeq e a m ^ 3 +
        X ^ (2 ^ (m + 1) - 2) * cubicPoly a 0 e ^ 2 ^ m * cubicPoly a 0 e +
        X ^ (2 ^ (m + 1) - 2) * cubicPoly a 0 e * hSeq e a m ^ 2 +
        (X ^ (2 ^ (m + 1) - 2)) ^ 2 * cubicPoly a 0 e ^ 2) * CharTwo.two_eq_zero (R := k[X])

end General

/-! ### The Frobenius point `P₀` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {e : F}

/-- The key identity `h² + T^q h = f(T^q) + T^(2q - 2) f` for `h = h_n`, `q = 2 ^ n`. -/
private lemma hSeq_core (a e : F) (hq : Fintype.card F = 2 ^ n) :
    hSeq e a n ^ 2 + X ^ Fintype.card F * hSeq e a n =
      (X ^ Fintype.card F) ^ 3 + C a * (X ^ Fintype.card F) ^ 2 + C e +
        X ^ (2 ^ (n + 1) - 2) * cubicPoly a 0 e := by
  have h := hSeq_sq_add e a n
  rw [← hq, cubicPoly_pow_card] at h
  simp only [C_0, zero_mul, add_zero] at h
  exact h

omit [CharP F 2] in
private lemma X_pow_sub_two_mul (hq : Fintype.card F = 2 ^ n) :
    (X : F[X]) ^ (2 ^ (n + 1) - 2) * X ^ 2 = (X ^ Fintype.card F) ^ 2 := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have h3 := Nat.one_le_two_pow (n := n)
  rw [← pow_add, ← pow_mul, hq]
  congr 1
  omega

/-- `P₀ = (T^(q+2), T³ h)` lies on the twist over `F[T]`. -/
private lemma equation_P₀ (a : F) (hq : Fintype.card F = 2 ^ n) :
    (twistPoly e).toAffine.Equation (X ^ (Fintype.card F + 2)) (X ^ 3 * hSeq e a n) := by
  have hcore := hSeq_core a e hq
  have hE := X_pow_sub_two_mul hq
  rw [Affine.equation_iff]
  simp only [twistPoly]
  rw [pow_add]
  simp only [cubicPoly, C_0, zero_mul, add_zero] at hcore hE ⊢
  linear_combination X ^ 6 * hcore + X ^ 4 * (X ^ 3 + C a * X ^ 2 + C e) * hE +
    (C a * (X ^ Fintype.card F) ^ 2 * X ^ 6) * CharTwo.two_eq_zero (R := F[X])

/-- The Frobenius point `P₀ = (T^(q+2), T³ h)` of the twist. -/
private def P₀ (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    (twist e).toAffine.Point :=
  .some _ _ (nonsingular_of_equation he (equation_P₀ a hq))

/-- `d P₀ = q`. -/
private lemma d_P₀ (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (X ^ 2) (P₀ a he hq) = Fintype.card F := by
  rw [P₀, d_some_of_x_eq (pow_ne_zero 2 X_ne_zero) _ (X ^ Fintype.card F)
    (congrArg _ (by rw [pow_add, mul_comm])), natDegree_X_pow]

/-- The numerator of `x(P₀ - Q) / T²` over `T² (T^q - T)²`, as given by the group law. -/
private def numGL (a e : F) (n : ℕ) : F[X] :=
  X ^ 2 * (hSeq e a n + X) ^ 2 + X ^ 2 * (hSeq e a n + X) * (X ^ Fintype.card F - X) -
    (X ^ 3 + C e) * (X ^ Fintype.card F - X) ^ 2 -
    X ^ 2 * (X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

/-- The numerator `T (T^(2q) + T^(q+1) + T^q + h)` of `x(P₀ - Q) / T²` over `(T^q - T)²`. -/
private def numer (a e : F) (n : ℕ) : F[X] :=
  X * ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F + hSeq e a n)

/-- In characteristic two, `numGL = T² · numer`. -/
private lemma numGL_eq (a e : F) (hq : Fintype.card F = 2 ^ n) :
    numGL a e n = X ^ 2 * numer a e n := by
  have hcore := hSeq_core a e hq
  have hE := X_pow_sub_two_mul hq
  simp only [numGL, numer, cubicPoly, C_0, zero_mul, add_zero] at hcore hE ⊢
  linear_combination X ^ 2 * hcore - (X ^ 3 + C a * X ^ 2 + C e) * hE +
    (X ^ (2 ^ (n + 1) - 2) * X ^ 2 * C e + X ^ (2 ^ (n + 1) - 2) * X ^ 4 * C a +
      X ^ (2 ^ (n + 1) - 2) * X ^ 5 + X ^ Fintype.card F * X * C e + X ^ Fintype.card F * X ^ 4 -
      (X ^ Fintype.card F) ^ 2 * X ^ 3 - (X ^ Fintype.card F) ^ 2 * C e - X ^ 5) *
      CharTwo.two_eq_zero (R := F[X])

/-! ### Degrees and values -/

omit [Fintype F] [CharP F 2] in
/-- `2 deg h_m ≤ 3 · 2 ^ m`. -/
private lemma natDegree_hSeq_le (a e : F) (m : ℕ) : 2 * (hSeq e a m).natDegree ≤ 3 * 2 ^ m := by
  induction m with
  | zero => simp [hSeq]
  | succ m ih =>
    have hf := (natDegree_cubicPoly a 0 e).le
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h3 := Nat.one_le_two_pow (n := m)
    have hdeg : (hSeq e a (m + 1)).natDegree ≤ 3 * 2 ^ m := by nat_degree [hSeq]
    omega

omit [Fintype F] in
/-- In characteristic two, `tr_{m+1}(u) = tr_m(u)² + u`. -/
private lemma trace_succ' (m : ℕ) (u : F) : frobeniusSum (m + 1) u = frobeniusSum m u ^ 2 + u := by
  have h := frobeniusSum_sq_add m u
  rw [frobeniusSum, Finset.sum_range_succ, ← frobeniusSum]
  linear_combination -h + (frobeniusSum m u - u) * CharTwo.two_eq_zero (R := F)

omit [Fintype F] in
/-- `h_m(c) = c ^ 2 ^ m · tr_m(f(c) / c²)` for `c ≠ 0`. -/
private lemma eval_hSeq (a e : F) {c : F} (hc : c ≠ 0) (m : ℕ) :
    (hSeq e a m).eval c = c ^ 2 ^ m * frobeniusSum m (c⁻¹ ^ 2 * (cubicPoly a 0 e).eval c) := by
  induction m with
  | zero => simp [hSeq, frobeniusSum]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h3 := Nat.one_le_two_pow (n := m)
    have hpow : c ^ (2 ^ (m + 1) - 2) = c ^ 2 ^ (m + 1) * c⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hc), ← pow_add]; congr 1; omega
    simp only [hSeq, eval_add, eval_pow, eval_mul, eval_X, ih, trace_succ', hpow]
    ring

omit [Fintype F] [CharP F 2] in
/-- `h_m(0) ≠ 0` for `m ≥ 1`. -/
private lemma eval_hSeq_zero_ne (a : F) (he : e ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (hSeq e a m).eval 0 ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [hSeq, cubicPoly, he]
    · have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have h3 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hpos
      have hz : (0 : F) ^ (2 ^ (m + 1) - 2) = 0 := zero_pow (by omega)
      simp only [hSeq, eval_add, eval_pow, eval_mul, eval_X, hz, zero_mul, add_zero]
      exact pow_ne_zero 2 (ih hpos)

omit [CharP F 2] in
/-- `deg numer = 2 q + 1`. -/
private lemma natDegree_numer (a e : F) (hq : Fintype.card F = 2 ^ n) :
    (numer a e n).natDegree = 2 * Fintype.card F + 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hh := natDegree_hSeq_le a e n
  rw [← hq] at hh
  have hR : (X ^ Fintype.card F * X + (X ^ Fintype.card F + hSeq e a n)).natDegree ≤
      2 * Fintype.card F - 1 := by nat_degree
  have hM : ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F +
      hSeq e a n).natDegree = 2 * Fintype.card F := by
    have hsq : ((X : F[X]) ^ Fintype.card F) ^ 2 = X ^ (2 * Fintype.card F) := by
      rw [← pow_mul, mul_comm]
    rw [add_assoc, add_assoc, hsq, natDegree_add_eq_left_of_natDegree_lt] <;>
      rw [natDegree_X_pow]
    omega
  have hM0 : ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F +
      hSeq e a n) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hM]; omega)
  rw [numer, natDegree_mul X_ne_zero hM0, natDegree_X, hM]
  ring

/-- `numer(c) = c (c + h(c))` on `F`. -/
private lemma eval_numer (a e c : F) :
    (numer a e n).eval c = c * (c + (hSeq e a n).eval c) := by
  simp only [numer, eval_mul, eval_add, eval_pow, eval_X, FiniteField.pow_card]
  linear_combination c * c ^ 2 * CharTwo.two_eq_zero (R := F)

/-- `h(c) = c · tr(f(c) / c²)` for `c ≠ 0`, `q = 2 ^ n`. -/
private lemma eval_hSeq_card (a e : F) (hq : Fintype.card F = 2 ^ n) {c : F} (hc : c ≠ 0) :
    (hSeq e a n).eval c = c * frobeniusSum n (c⁻¹ ^ 2 * (cubicPoly a 0 e).eval c) := by
  rw [eval_hSeq a e hc, ← hq, FiniteField.pow_card]

/-! ### The height of `P₀ - Q` -/

variable [DecidableEq F]

/-- The `n`-term Frobenius sum of `f(c) / c²`. It lies in `{0, 1}` when `F` has `2 ^ n`
elements. -/
private def traceAt (n : ℕ) (a e c : F) : F := frobeniusSum n (c⁻¹ ^ 2 * (cubicPoly a 0 e).eval c)

/-- `1` at `c = 0`, and `2` or `0` elsewhere according to `traceAt`. When `F` has `2 ^ n`
elements and `e ≠ 0`, this counts the points over `c` and gives the exponent of `T - c` in
the reduced denominator of `x(P₀ - Q) / T²`. -/
private def expo (n : ℕ) (a e c : F) : ℕ :=
  (if c = 0 then 1 else 0) + (if c ≠ 0 ∧ traceAt n a e c = 0 then 2 else 0)

omit [Fintype F] [CharP F 2] in
private lemma expo_le_two (a e c : F) : expo n a e c ≤ 2 := by
  unfold expo; split_ifs <;> simp_all

/-- `(T - c)^(2 - expo c)` divides `numer`: `T` divides it, and `(T - c)²` does where `tr = 1`. -/
private lemma pow_dvd_numer (a e : F) (hq : Fintype.card F = 2 ^ n) (c : F) :
    (X - C c) ^ (2 - expo n a e c) ∣ numer a e n := by
  by_cases hc : c = 0
  · subst hc
    simp only [expo, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, add_zero,
      Nat.reduceSub, pow_one, map_zero, sub_zero]
    exact dvd_mul_right X _
  rcases frobeniusSum_eq_zero_or_one hq (c⁻¹ ^ 2 * (cubicPoly a 0 e).eval c) with h0 | h1
  · have h0' : traceAt n a e c = 0 := h0
    have : expo n a e c = 2 := by simp [expo, hc, h0']
    rw [this, Nat.sub_self, pow_zero]
    exact one_dvd _
  · have hne : traceAt n a e c ≠ 0 := by rw [traceAt, h1]; exact one_ne_zero
    have : expo n a e c = 0 := by simp [expo, hc, hne]
    rw [this, Nat.sub_zero]
    have hY : X - C c ∣ hSeq e a n + X := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_X, eval_hSeq_card a e hq hc, h1, mul_one,
        CharTwo.add_self_eq_zero]
    have hQ := X_sub_C_dvd_X_pow_card_sub_X c
    have hGL : (X - C c) ^ 2 ∣ numGL a e n := by
      unfold numGL
      refine dvd_sub (dvd_sub (dvd_add ?_ ?_) ?_) ?_
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hY 2) _
      · rw [mul_assoc, pow_two]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hY hQ) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _
    rw [numGL_eq a e hq] at hGL
    have hcop : IsCoprime ((X - C c) ^ 2) ((X : F[X]) ^ 2) := by
      refine IsCoprime.pow ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun h ↦ hc ?_)
      have := eval_dvd (x := c) h
      simpa [eval_X] using this
    exact hcop.dvd_of_dvd_mul_left hGL

/-- `(T - c)^(3 - expo c)` does not divide `numer` when `expo c ≠ 0`: `T² ∤ numer` because
`h(0) ≠ 0`, and where `tr = 0`, `numer(c) = c² ≠ 0`. -/
private lemma not_pow_dvd_numer (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) (c : F)
    (hc0 : expo n a e c ≠ 0) : ¬ (X - C c) ^ (3 - expo n a e c) ∣ numer a e n := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Fintype.one_lt_card (α := F); rw [hq] at this; simp at this
    · exact h
  by_cases hc : c = 0
  · subst hc
    have : expo n a e 0 = 1 := by simp [expo]
    rw [this, show 3 - 1 = 2 from rfl, map_zero, sub_zero, pow_two]
    intro h2
    rw [numer, mul_dvd_mul_iff_left X_ne_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at h2
    have hq0 : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    simp only [eval_add, eval_mul, eval_pow, eval_X, zero_pow hq0, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h2
    exact eval_hSeq_zero_ne a he hn h2
  have h0 : traceAt n a e c = 0 := by
    by_contra h
    exact hc0 (by simp [expo, hc, h])
  have : expo n a e c = 2 := by simp [expo, hc, h0]
  rw [this, show 3 - 2 = 1 from rfl, pow_one, dvd_iff_isRoot, IsRoot.def, eval_numer,
    eval_hSeq_card a e hq hc]
  rw [traceAt] at h0
  rw [h0, mul_zero, add_zero]
  exact mul_self_ne_zero.2 hc

open scoped Classical in
/-- Manin's value `d (P₀ - Q) = ∑_c expo(c) + 1`: the group law gives
`x(P₀ - Q) / T² = numer / (T^q - T)²`. -/
private theorem d_P₀_sub_Q (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (X ^ 2) (P₀ a he hq - Q he) = ∑ c, expo n a e c + 1 := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero hq1
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hXι : algebraMap F[X] (RatFunc F) X ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 X_ne_zero
  have hx : algebraMap F[X] (RatFunc F) (X ^ (Fintype.card F + 2)) ≠
      algebraMap F[X] (RatFunc F) (X ^ 3) := by
    intro h
    have h' := RatFunc.algebraMap_injective _ h
    have := congrArg natDegree h'
    rw [natDegree_X_pow, natDegree_X_pow] at this
    omega
  rw [P₀, Q, sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx,
    d_some_eq_sum_add_one _ (expo n a e) (expo_le_two a e) (natDegree_numer a e hq)
      (pow_dvd_numer a e hq) (not_pow_dvd_numer a he hq) ?_]
  rw [Affine.slope_of_X_ne hx]
  have hX2ι : algebraMap F[X] (RatFunc F) (X ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 (pow_ne_zero 2 X_ne_zero)
  have hnum : algebraMap F[X] (RatFunc F) (numer a e n) =
      algebraMap F[X] (RatFunc F) (numGL a e n) / algebraMap F[X] (RatFunc F) (X ^ 2) := by
    rw [numGL_eq a e hq, map_mul, mul_div_cancel_left₀ _ hX2ι]
  have hD : algebraMap F[X] (RatFunc F) X ^ Fintype.card F - algebraMap F[X] (RatFunc F) X ≠ 0 :=
    by simpa only [map_sub, map_pow] using hQι
  have hsub : algebraMap F[X] (RatFunc F) X ^ (Fintype.card F + 2) -
      algebraMap F[X] (RatFunc F) X ^ 3 ≠ 0 := by
    rw [show algebraMap F[X] (RatFunc F) X ^ (Fintype.card F + 2) -
        algebraMap F[X] (RatFunc F) X ^ 3 = algebraMap F[X] (RatFunc F) X ^ 2 *
          (algebraMap F[X] (RatFunc F) X ^ Fintype.card F - algebraMap F[X] (RatFunc F) X) by
        ring]
    exact mul_ne_zero (pow_ne_zero 2 hXι) hD
  rw [hnum]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃, twistPoly, map_zero,
    sub_zero, numGL, map_mul, map_pow, map_sub, map_add]
  field_simp
  ring

/-! ### The point count -/

omit [Fintype F] [DecidableEq F] in
/-- In characteristic two every element has exactly one square root. -/
private lemma natCard_sqrt [Finite F] (v : F) : Nat.card {y : F // y ^ 2 = v} = 1 := by
  have hinj : Function.Injective fun y : F ↦ y ^ 2 := frobenius_inj F 2
  have hsurj := Finite.injective_iff_surjective.1 hinj
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun y z ↦ Subtype.ext (hinj (y.property.trans z.property.symm))⟩, ?_⟩
  obtain ⟨y, hy⟩ := hsurj v
  exact ⟨⟨y, hy⟩⟩

/-- The point count `1 + ∑_c expo(c)` for `Y² + X Y = X³ + a X² + e`. -/
private theorem natCard_point_eq_one_add_sum_expo (a : F) (he : e ≠ 0)
    (hq : Fintype.card F = 2 ^ n) :
    Nat.card (curve a e).toAffine.Point = 1 + ∑ c, expo n a e c := by
  rw [natCard_point_eq_one_add_equation (curve a e).toAffine (by rw [curve_Δ]; exact he)]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦
    (curve a e).toAffine.Equation x y), Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have heq (y : F) :
      (curve a e).toAffine.Equation c y ↔ y ^ 2 + c * y = (cubicPoly a 0 e).eval c := by
    rw [Affine.equation_iff]
    simp only [curve, cubicPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C, zero_mul, add_zero]
    constructor <;> intro h <;> linear_combination h
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq)]
  by_cases hc : c = 0
  · subst hc
    have : expo n a e 0 = 1 := by simp [expo]
    rw [this]
    simp only [zero_mul, add_zero]
    have h0 : (cubicPoly a 0 e).eval 0 = e := by simp [cubicPoly]
    rw [h0]
    exact natCard_sqrt e
  · rw [natCard_sq_add_mul_eq hc hq]
    simp [expo, hc, traceAt]

/-! ### Hasse's bound for `Y² + X Y = X³ + a X² + e` -/

omit [DecidableEq F] in
/-- Hasse's bound for `Y² + X Y = X³ + a X² + e`, obtained by identifying the height
`d (P₀ - Q)` with the point count and applying Manin's discriminant bound. -/
private lemma hasse_bound_curve (a : F) (he : e ≠ 0) :
    ((Nat.card (curve a e).toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := by
  classical
  obtain ⟨n, -, hq⟩ := FiniteField.card F 2
  have hΔ : (curve 0 e).Δ ≠ 0 := by rw [curve_Δ]; exact he
  have h := sq_le_of_d_eq_one (hasScaledBInvariants_twist e) hΔ (P := P₀ a he hq) (d_Q he)
  rw [d_P₀_sub_Q a he hq, d_P₀ a he hq, Nat.add_comm _ 1,
    ← natCard_point_eq_one_add_sum_expo a he hq, sub_sub] at h
  exact h

end Frobenius

end WeierstrassCurve.Manin.CharTwo.Ordinary

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- A curve in the normal form `a₁ = 1`, `a₃ = a₄ = 0` is `Y² + X Y = X³ + a₂ X² + a₆`. -/
private lemma eq_curve_of_isCharTwoJNeZeroNF (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] :
    W = Manin.CharTwo.Ordinary.curve W.a₂ W.a₆ := by
  ext <;> simp [Manin.CharTwo.Ordinary.curve, a₁_of_isCharTwoJNeZeroNF, a₃_of_isCharTwoJNeZeroNF,
    a₄_of_isCharTwoJNeZeroNF]

/-- **Hasse's bound** for an elliptic curve in the characteristic-two normal form with `j ≠ 0`
over a finite field with `q` elements: `(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_of_isCharTwoJNeZeroNF (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  have he : W.a₆ ≠ 0 := by
    have h := W.isUnit_Δ.ne_zero
    rwa [Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  rw [eq_curve_of_isCharTwoJNeZeroNF W]
  exact Manin.CharTwo.Ordinary.hasse_bound_curve _ he

end WeierstrassCurve
