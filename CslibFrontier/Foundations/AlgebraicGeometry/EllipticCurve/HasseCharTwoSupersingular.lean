/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.ManinTwist
public import CslibFrontier.Foundations.FieldTheory.Finite.ArtinSchreierCount
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import CslibFrontier.Tactic.NatDegree

/-!
# Manin's proof of Hasse's bound in characteristic two: supersingular curves

Over a finite field `F` of characteristic two with `q = 2 ^ n` elements, a curve with `j = 0` has
the normal form `Y² + a Y = f(X)` with `f = X³ + b X + c` and `a ≠ 0`. Its Artin–Schreier twist
over `F(T)` is `Y² + a Y = X³ + b X + f(T) - c`; in characteristic two it has the `b`-invariants of
`Y² + a Y = X³ + b X`. This gives `Cslib.ForMathlib.WeierstrassCurve.Manin.HasScaledBInvariants`
with `D = 1`,
and Manin's height is read on `x` itself. The Frobenius point is `P₀ = (T^q, h)` with
`h = a · tr(f(T) / a²)`, where `tr u = u + u² + ⋯ + u^(2^(n-1))`, and `Q = (T, 0)` has height
`1`. The group law gives `x(P₀ - Q) = N / (T^q - T)²`, and `T - x` divides the reduced
denominator, with exponent `2`, exactly when `tr(f(x) / a²) = 0`, which is when `Y² + a Y = f(x)`
has two solutions (Artin–Schreier). So `d (P₀ - Q) = 2 m + 1` and `#E(F) = 1 + 2 m` for the
number `m` of such `x`. Manin's discriminant bound then applies to `S = 2 m - q`.

## Main definitions

* `WeierstrassCurve.Manin.CharTwo.Supersingular.curve`: the curve `Y² + a Y = X³ + b X + c`.

## Main results

* `WeierstrassCurve.Manin.CharTwo.Supersingular.natCard_point_curve`: `#E(F) = 1 + 2 m`.
* `WeierstrassCurve.hasse_bound_of_isCharTwoJEqZeroNF`: Hasse's bound for the normal form with
  `j = 0`.

## Implementation notes

The twist, its points `P₀` and `Q`, its `b`-invariants and the height `d (P₀ - Q) = 2 m + 1` are
private: they serve only the bound.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], §2.
* [J. S. Chahal, A. Soomro, J. Top, *A supplement to Manin's proof of the Hasse
  inequality*][ChahalSoomroTop2014], which treats characteristic two.
-/

public section

noncomputable section

open Cslib Polynomial

namespace WeierstrassCurve.Manin.CharTwo

open Cslib.ForMathlib.WeierstrassCurve (cubicPoly cubicPoly_pow_card natDegree_cubicPoly)
open Cslib.ForMathlib.WeierstrassCurve.Manin (HasScaledBInvariants d d_some_of_x_eq
  d_some_eq_sum_add_one nonsingular_map_of_equation sq_le_of_d_eq_one
  X_sub_C_dvd_X_pow_card_sub_X)

namespace Supersingular

/-! ### The curve, its twist and the point `Q` -/

section General

variable {k : Type*} [Field k]

/-- The curve `Y² + a Y = X³ + b X + c`. -/
@[expose] def curve (a b c : k) : WeierstrassCurve k := ⟨0, 0, a, b, c⟩

/-- The twist `Y² + a Y = X³ + b X + (T³ + b T)` over `k[T]`. -/
private def twistPoly (a b : k) : WeierstrassCurve k[X] := ⟨0, 0, C a, C b, X ^ 3 + C b * X⟩

/-- The twist over `k(T) = RatFunc k`. -/
private def twist (a b : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly a b).map (algebraMap k[X] (RatFunc k))

variable [CharP k 2]

private lemma curve_Δ (a b c : k) : (curve a b c).Δ = a ^ 4 := by
  let _ : (curve a b c).IsCharTwoJEqZeroNF := ⟨rfl, rfl⟩
  exact Δ_of_isCharTwoJEqZeroNF_of_char_two (curve a b c)

private lemma twistPoly_Δ (a b : k) : (twistPoly a b).Δ = C a ^ 4 := by
  let _ : (twistPoly a b).IsCharTwoJEqZeroNF := ⟨rfl, rfl⟩
  exact Δ_of_isCharTwoJEqZeroNF_of_char_two (twistPoly a b)

variable {a : k}

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)`. -/
private lemma nonsingular_of_equation (ha : a ≠ 0) {b : k} {x y : k[X]}
    (h : (twistPoly a b).toAffine.Equation x y) :
    (twist a b).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  nonsingular_map_of_equation (by rw [twistPoly_Δ]; exact pow_ne_zero _ (C_ne_zero.2 ha)) h

/-- `Q = (T, 0)` lies on the twist. -/
private lemma equation_Q (a b : k) : (twistPoly a b).toAffine.Equation X 0 := by
  rw [Affine.equation_iff]
  simp only [twistPoly]
  linear_combination (-(X ^ 3 + C b * X)) * CharTwo.two_eq_zero (R := k[X])

/-- The point `Q = (T, 0)` of the twist. -/
private def Q (ha : a ≠ 0) (b : k) : (twist a b).toAffine.Point :=
  .some _ _ (nonsingular_of_equation ha (equation_Q a b))

variable (a) in
/-- In characteristic two the twist has the `b`-invariants of `Y² + a Y = X³ + b X`: it is a twist
with `D = 1`. -/
private theorem hasScaledBInvariants_twist (b : k) :
    HasScaledBInvariants (twist a b) (curve a b 0) 1 where
  ne_zero := one_ne_zero
  b₂_eq := by
    rw [twist, map_b₂, one_mul]
    congr 1
    simp [b₂, twistPoly, curve]
  b₄_eq := by
    rw [twist, map_b₄, one_pow, one_mul]
    congr 1
    simp only [b₄, twistPoly, curve, map_add, map_mul, map_ofNat, map_zero]
  b₆_eq := by
    rw [twist, map_b₆, one_pow, one_mul]
    congr 1
    simp only [b₆, twistPoly, curve, map_add, map_mul, map_pow, map_ofNat, map_zero]
    linear_combination 2 * (X ^ 3 + C b * X) * CharTwo.two_eq_zero (R := k[X])
  b₈_eq := by
    rw [twist, map_b₈, one_pow, one_mul]
    congr 1
    simp [b₈, twistPoly, curve]

private lemma d_Q (ha : a ≠ 0) (b : k) : d 1 (Q ha b) = 1 := by
  rw [Q, d_some_of_x_eq one_ne_zero _ X (by rw [one_mul]), natDegree_X]

end General

/-! ### The Frobenius point `P₀` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {a : F}

/-- `u = f(T) / a²`, whose trace gives the Frobenius point. -/
private def frobU (a b c : F) : F[X] := C (a⁻¹ ^ 2) * cubicPoly 0 b c

/-- `h = a · tr(f(T) / a²)`, the `y`-coordinate of the Frobenius point. -/
private def frobY (n : ℕ) (a b c : F) : F[X] := C a * frobeniusSum n (frobU a b c)

omit [CharP F 2] in
/-- `u ^ q = (f(T^q)) / a²`. -/
private lemma frobU_pow_card (a b c : F) :
    frobU a b c ^ Fintype.card F =
      C (a⁻¹ ^ 2) * ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c) := by
  rw [frobU, mul_pow, ← C_pow, FiniteField.pow_card, cubicPoly_pow_card]
  simp only [C_0, zero_mul, add_zero]

omit [Fintype F] [CharP F 2] in
private lemma C_sq_mul_C_inv_sq (ha : a ≠ 0) : C a ^ 2 * C (a⁻¹ ^ 2) = (1 : F[X]) := by
  rw [← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ ha, one_pow, C_1]

/-- `P₀ = (T^q, h)` lies on the twist over `F[T]`. -/
private lemma equation_P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    (twistPoly a b).toAffine.Equation (X ^ Fintype.card F) (frobY n a b c) := by
  have hu := frobeniusSum_sq_add n (frobU a b c)
  rw [← hq, frobU_pow_card] at hu
  have hinv := C_sq_mul_C_inv_sq ha
  rw [Affine.equation_iff]
  simp only [twistPoly, frobY, frobU, cubicPoly, C_0, zero_mul, add_zero] at hu ⊢
  linear_combination C a ^ 2 * hu +
    ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c + (X ^ 3 + C b * X + C c)) * hinv +
    C c * CharTwo.two_eq_zero (R := F[X])

/-- The Frobenius point `P₀ = (T^q, h)` of the twist. -/
private def P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    (twist a b).toAffine.Point :=
  .some _ _ (nonsingular_of_equation ha (equation_P₀ b c ha hq))

/-- `d P₀ = q`. -/
private lemma d_P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d 1 (P₀ b c ha hq) = Fintype.card F := by
  rw [P₀, d_some_of_x_eq one_ne_zero _ (X ^ Fintype.card F) (by rw [one_mul]), natDegree_X_pow]

/-- The numerator `N = (h + a)² - (T^q + T) (T^q - T)²` of `x(P₀ - Q)` over `(T^q - T)²`. -/
private def numer (n : ℕ) (a b c : F) : F[X] :=
  (frobY n a b c + C a) ^ 2 - (X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

/-! ### The degree of `N` -/

private lemma numer_eq (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    numer n a b c = X ^ (2 * Fintype.card F + 1) +
      (C b * X ^ Fintype.card F + C c + cubicPoly 0 b c +
        C a ^ 2 * frobeniusSum n (frobU a b c) + C a ^ 2 + X ^ (Fintype.card F + 2) - X ^ 3) := by
  have hu := frobeniusSum_sq_add n (frobU a b c)
  rw [← hq, frobU_pow_card] at hu
  have hinv := C_sq_mul_C_inv_sq ha
  simp only [numer, frobY, frobU] at hu ⊢
  linear_combination C a ^ 2 * hu +
    ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c + cubicPoly 0 b c) * hinv

omit [CharP F 2] in
private lemma natDegree_trace_le (hq : Fintype.card F = 2 ^ n) (a b c : F) :
    (frobeniusSum n (frobU a b c)).natDegree ≤ 2 * Fintype.card F := by
  nat_degree [hq, frobeniusSum, frobU]
  rw [natDegree_cubicPoly]
  have : 2 ^ ‹_› * 2 ≤ 2 ^ n :=
    pow_succ 2 _ ▸ Nat.pow_le_pow_right two_pos (Finset.mem_range.1 ‹_›)
  omega

/-- `deg N = 2 q + 1`. -/
private lemma natDegree_numer (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    (numer n a b c).natDegree = 2 * Fintype.card F + 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hS := natDegree_trace_le hq a b c
  have hf := (natDegree_cubicPoly 0 b c).le
  rw [numer_eq b c ha hq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow _
  · rw [natDegree_X_pow]
    nat_degree

/-! ### Values at the points of `F` -/

omit [Fintype F] [CharP F 2] in
private lemma eval_frobY (b c x : F) :
    (frobY n a b c).eval x = a * frobeniusSum n (a⁻¹ ^ 2 * (cubicPoly 0 b c).eval x) := by
  simp only [frobY, frobU, eval_mul, eval_C, eval_frobeniusSum]

omit [CharP F 2] in
private lemma eval_numer (b c x : F) :
    (numer n a b c).eval x = ((frobY n a b c).eval x + a) ^ 2 := by
  simp only [numer, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    FiniteField.pow_card, sub_self]
  ring

/-! ### The height of `P₀ - Q` -/

variable [DecidableEq F]

/-- The `n`-term Frobenius sum of `f(x) / a²`. It lies in `{0, 1}` when `F` has `2 ^ n`
elements. -/
private def trAt (n : ℕ) (a b c x : F) : F := frobeniusSum n (a⁻¹ ^ 2 * (cubicPoly 0 b c).eval x)

/-- The value `2` or `0` according to `trAt`. When `F` has `q = 2 ^ n` elements and `a ≠ 0`,
this is the exponent of `T - x` in the reduced denominator of `N / (T^q - T)²`. -/
private def expo (n : ℕ) (a b c x : F) : ℕ := if trAt n a b c x = 0 then 2 else 0

omit [Fintype F] [CharP F 2] in
private lemma expo_le_two (b c x : F) : expo n a b c x ≤ 2 := by
  unfold expo; split_ifs <;> omega

omit [CharP F 2] in
private lemma sum_expo (b c : F) :
    ∑ x, expo n a b c x =
      2 * Nat.card {x : F // frobeniusSum n (a⁻¹ ^ 2 * (cubicPoly 0 b c).eval x) = 0} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [expo, trAt]

/-- `(T - x)^(2 - expo x)` divides `N`: where `tr = 1`, `T - x` divides `h + a`, so `(T - x)²`
divides `N`. -/
private lemma pow_dvd_numer (b c : F) (hq : Fintype.card F = 2 ^ n) (x : F) :
    (X - C x) ^ (2 - expo n a b c x) ∣ numer n a b c := by
  rcases frobeniusSum_eq_zero_or_one hq (a⁻¹ ^ 2 * (cubicPoly 0 b c).eval x) with h0 | h1
  · simp only [expo, trAt, h0, ite_true, Nat.sub_self, pow_zero, one_dvd]
  · have hne : trAt n a b c x ≠ 0 := by rw [trAt, h1]; exact one_ne_zero
    simp only [expo, hne, ite_false, Nat.sub_zero]
    have hY : X - C x ∣ frobY n a b c + C a := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_C, eval_frobY, h1, mul_one,
        CharTwo.add_self_eq_zero]
    exact dvd_sub (pow_dvd_pow_of_dvd hY 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_sub_C_dvd_X_pow_card_sub_X x) 2) _)

omit [CharP F 2] in
/-- Where `tr = 0`, `T - x` does not divide `N`, since `N(x) = a² ≠ 0`. -/
private lemma not_pow_dvd_numer (b c : F) (ha : a ≠ 0) (x : F) (hx : expo n a b c x ≠ 0) :
    ¬ (X - C x) ^ (3 - expo n a b c x) ∣ numer n a b c := by
  have h0 : trAt n a b c x = 0 := by
    by_contra h
    exact hx (by simp only [expo, h, ite_false])
  simp only [expo, h0, ite_true, Nat.reduceSub, pow_one]
  rw [dvd_iff_isRoot, IsRoot.def, eval_numer, eval_frobY]
  rw [trAt] at h0
  rw [h0, mul_zero, zero_add]
  exact pow_ne_zero 2 ha

omit [DecidableEq F] in
open scoped Classical in
/-- Manin's value `d (P₀ - Q) = 2 m + 1`, where `m` counts the `x ∈ F` with `tr(f(x)/a²) = 0`:
the group law gives `x(P₀ - Q) = N / (T^q - T)²`, and `T - x` occurs in the reduced denominator,
squared, exactly for these `x`. -/
private theorem d_P₀_sub_Q (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d 1 (P₀ b c ha hq - Q ha b) =
      2 * Nat.card {x : F // frobeniusSum n (a⁻¹ ^ 2 * (cubicPoly 0 b c).eval x) = 0} + 1 := by
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hx : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F) ≠ algebraMap F[X] (RatFunc F) X :=
    fun h ↦ hQ (sub_eq_zero.2 (RatFunc.algebraMap_injective _ h))
  rw [P₀, Q, sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx,
    d_some_eq_sum_add_one _ (expo n a b c) (expo_le_two b c) (natDegree_numer b c ha hq)
      (pow_dvd_numer b c hq) (not_pow_dvd_numer b c ha) ?_, sum_expo]
  rw [Affine.slope_of_X_ne hx, map_one, div_one]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃, twistPoly, map_zero,
    zero_mul, sub_zero, numer, map_mul, map_pow, map_sub, map_add] at hQι ⊢
  field_simp
  ring

end Frobenius

/-! ### The point count -/

section Count

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {a : F}

/-- **Point count** for `Y² + a Y = f(X)`: `1 + 2 m` points, where `m` counts the `x ∈ F` with
`tr(f(x) / a²) = 0`. -/
theorem natCard_point_curve (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (b c : F) :
    Nat.card (curve a b c).toAffine.Point =
      1 + 2 * Nat.card {x : F // frobeniusSum n (a⁻¹ ^ 2 * (cubicPoly 0 b c).eval x) = 0} := by
  classical
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation
    (curve a b c).toAffine (by rw [curve_Δ]; exact pow_ne_zero _ ha)]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦
    (curve a b c).toAffine.Equation x y), Nat.card_sigma]
  have hfib (x : F) : Nat.card {y : F // (curve a b c).toAffine.Equation x y} =
      if frobeniusSum n (a⁻¹ ^ 2 * (cubicPoly 0 b c).eval x) = 0 then 2 else 0 := by
    rw [← natCard_sq_add_mul_eq ha hq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
    rw [Affine.equation_iff]
    simp only [curve, cubicPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C, zero_mul, add_zero]
  simp only [hfib]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

end Count

/-! ### Hasse's bound for `Y² + a Y = X³ + b X + c` -/

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {a : F}

/-- Hasse's bound for `Y² + a Y = X³ + b X + c`, obtained by identifying the height
`d (P₀ - Q)` with the point count and applying Manin's discriminant bound. -/
private lemma hasse_bound_curve (ha : a ≠ 0) (b c : F) :
    ((Nat.card (curve a b c).toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := by
  classical
  obtain ⟨n, -, hq⟩ := FiniteField.card F 2
  have hΔ : (curve a b 0).Δ ≠ 0 := by rw [curve_Δ]; exact pow_ne_zero _ ha
  have h := sq_le_of_d_eq_one (hasScaledBInvariants_twist a b) hΔ (P := P₀ b c ha hq) (d_Q ha b)
  rw [d_P₀_sub_Q b c ha hq, d_P₀ b c ha hq, Nat.add_comm _ 1,
    ← natCard_point_curve ha hq b c, sub_sub] at h
  exact h

end Supersingular

end WeierstrassCurve.Manin.CharTwo

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- A curve in the normal form `a₁ = a₂ = 0` is `Y² + a₃ Y = X³ + a₄ X + a₆`. -/
private lemma eq_curve_of_isCharTwoJEqZeroNF (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] :
    W = Manin.CharTwo.Supersingular.curve W.a₃ W.a₄ W.a₆ := by
  ext <;> simp [Manin.CharTwo.Supersingular.curve, a₁_of_isCharTwoJEqZeroNF,
    a₂_of_isCharTwoJEqZeroNF]

/-- **Hasse's bound** for an elliptic curve in the characteristic-two normal form with `j = 0`
over a finite field with `q` elements: `(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_of_isCharTwoJEqZeroNF (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJEqZeroNF] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  have ha : W.a₃ ≠ 0 := by
    have h := W.isUnit_Δ.ne_zero
    rw [Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    exact fun h0 ↦ h (by rw [h0]; ring)
  rw [eq_curve_of_isCharTwoJEqZeroNF W]
  exact Manin.CharTwo.Supersingular.hasse_bound_curve ha _ _

end WeierstrassCurve
