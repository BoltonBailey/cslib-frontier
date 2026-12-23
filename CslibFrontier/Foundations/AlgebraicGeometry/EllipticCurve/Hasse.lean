/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Jiahao Zhang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.ManinTwist
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.HasseCharTwoOrdinary
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.VariableChange
import CslibFrontier.Tactic.NatDegree

/-!
# Hasse's bound via Manin's proof

An elliptic curve over a finite field `F` with `q` elements has `(#E(F) - (q + 1))² ≤ 4 q`. This
file proves the bound in odd characteristic and combines it with the two cases of characteristic
two (`HasseCharTwoSupersingular` and `HasseCharTwoOrdinary`).

Let `F` have odd characteristic, let `g = X³ + α X² + β X + γ` over `F` with `Δ ≠ 0`, and let
`S = ∑ₓ χ(g(x))` (`Cslib.ForMathlib.WeierstrassCurve.cubicCharSum`). On the twist of `Y² = g(X)`
over `F(T)` (`Cslib.ForMathlib.WeierstrassCurve.Manin.twist`), the Frobenius point
`P₁ = (D T^q, D^((q+3)/2))` has height `q` and `P₁ - P₀` has height `q + 1 + S`, where `D = g(T)`.
Since `d P₀ = 1`, Manin's discriminant bound
`Cslib.ForMathlib.WeierstrassCurve.Manin.sq_le_of_d_eq_one` gives `S² ≤ 4 q`. Together with the
point count `#E(F) = q + 1 + S` (`Cslib.ForMathlib.WeierstrassCurve.natCard_point_eq`) this is
Hasse's bound. The argument is Manin's elementary proof [Manin1956]; the implementation notes of
`ManinHeight` map its steps to this development.

The height of `P₁ - P₀` comes from the group law: `x(P₁ - P₀) / D = N / (T^q - T)²` with
`N = D (D^m + 1)² - (α + T^q + T) (T^q - T)²` and `m = q / 2`. The exponent `1 + χ(g(c))` of
`T - c` in the reduced denominator is read off from Euler's criterion `g(c)^m = χ(g(c))` and from
the simple roots of `g`.

In characteristic two a change of variables brings every curve to one of the normal forms
`WeierstrassCurve.IsCharTwoJNeZeroNF` and `WeierstrassCurve.IsCharTwoJEqZeroNF`, and Manin's
argument on an Artin–Schreier twist bounds both (Chahal, Soomro and Top
[ChahalSoomroTop2014] extend Manin's proof to characteristic two).

## Main definitions

* `Cslib.ForMathlib.WeierstrassCurve.Manin.P₁`: the Frobenius point of the twist.

## Main results

* `Cslib.ForMathlib.WeierstrassCurve.Manin.d_P₁_sub_P₀`: `d (P₁ - P₀) = q + 1 + S`.
* `Cslib.ForMathlib.WeierstrassCurve.cubicCharSum_sq_le`: `S² ≤ 4 q`.
* `Cslib.ForMathlib.WeierstrassCurve.hasse_bound`: `(#E(F) - (q + 1))² ≤ 4 q` for every elliptic
  curve over a finite field.
* `Cslib.ForMathlib.WeierstrassCurve.abs_natCard_point_sub_le`: `|#E(F) - (q + 1)| ≤ 2 √q`.
* `Cslib.ForMathlib.WeierstrassCurve.hasse_bound_zmod`:
  `p + 1 - 2 √p ≤ #E(ZMod p) ≤ p + 1 + 2 √p` for every prime `p`.
* `Cslib.ForMathlib.WeierstrassCurve.natCard_eq_of_hasse_cofactor_one`: cofactor-1 exact group
  order from Hasse's bound.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], §2 (pp. 675–676) and
  Lemma 2 (p. 676).
* [J. S. Chahal, A. Soomro, J. Top, *A supplement to Manin's proof of the Hasse
  inequality*][ChahalSoomroTop2014], for characteristic two.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Theorem 9.72
  (p. 351), which states the bound over `ZMod p` without proof.
-/

public section

noncomputable section

open Polynomial

namespace Cslib.ForMathlib.WeierstrassCurve.Manin

open _root_.WeierstrassCurve Cslib.ForMathlib.WeierstrassCurve

/-! ### Simple roots of the cubic -/

section SimpleRoots

variable {k : Type*} [Field k] {α β γ : k}

/-- If `Δ ≠ 0`, the roots of `g` are simple: `g'(c) ≠ 0` at every root `c`. This is the
nonsingularity of `Y² = g(X)` at `(c, 0)`. -/
lemma derivative_cubicPoly_eval_ne_zero (hΔ : (ofCubic α β γ).Δ ≠ 0) {c : k}
    (hc : (cubicPoly α β γ).IsRoot c) : (derivative (cubicPoly α β γ)).eval c ≠ 0 := by
  have heq : (ofCubic α β γ).toAffine.Equation c 0 := by
    rw [Affine.equation_iff]
    simp only [ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆]
    linear_combination -1 * ((eval_cubicPoly α β γ c).symm.trans hc.eq_zero)
  have hns := (Affine.nonsingular_iff _ _).1
    ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 heq)
  have hd : (derivative (cubicPoly α β γ)).eval c = 3 * c ^ 2 + 2 * α * c + β := by
    simp [cubicPoly]; ring
  simpa [hd, eq_comm] using hns.2

/-- If `Δ ≠ 0`, every root of `g` has multiplicity at most one. -/
lemma rootMultiplicity_cubicPoly_le_one (hΔ : (ofCubic α β γ).Δ ≠ 0) (c : k) :
    (cubicPoly α β γ).rootMultiplicity c ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (cubicPoly_ne_zero α β γ)] at h
  exact derivative_cubicPoly_eval_ne_zero hΔ h.1 h.2

end SimpleRoots

/-! ### The Frobenius point `P₁` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F]

/-- `P₁ = (D T^q, D^((q+3)/2))` lies on the twist over `F[T]`, since `D^q = g(T^q)`. -/
lemma equation_P₁ (hF : ringChar F ≠ 2) (α β γ : F) :
    (twistPoly α β γ).toAffine.Equation (cubicPoly α β γ * X ^ Fintype.card F)
      (cubicPoly α β γ ^ ((Fintype.card F + 3) / 2)) := by
  have hodd : (Fintype.card F + 3) / 2 * 2 = Fintype.card F + 3 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  simp only [Affine.equation_iff, twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄,
    twistPoly_a₆, ← pow_mul, hodd]
  linear_combination cubicPoly α β γ ^ 3 * cubicPoly_pow_card α β γ

variable {α β γ : F}

variable (α β γ) in
open scoped Classical in
/-- The Frobenius point `P₁ = (D T^q, D^((q+3)/2))` of the twist (`0` if these coordinates are
singular, which does not happen in odd characteristic when `Δ ≠ 0`, see `P₁_eq`). -/
def P₁ : (twist α β γ).toAffine.Point :=
  if h : (twist α β γ).toAffine.Nonsingular
      (algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X ^ Fintype.card F))
      (algebraMap F[X] (RatFunc F) (cubicPoly α β γ ^ ((Fintype.card F + 3) / 2))) then
    .some _ _ h
  else .zero

lemma P₁_eq (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    P₁ α β γ = .some _ _ (nonsingular_of_equation hΔ (equation_P₁ hF α β γ)) := by
  rw [P₁, dite_eq_left (nonsingular_of_equation hΔ (equation_P₁ hF α β γ))]

/-- `d P₁ = q`. -/
theorem d_P₁ (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    d (cubicPoly α β γ) (P₁ α β γ) = Fintype.card F := by
  rw [P₁_eq hF hΔ, d_some_of_x_eq (cubicPoly_ne_zero α β γ) _ (X ^ Fintype.card F) rfl,
    natDegree_X_pow]

/-! ### The height of `P₁ - P₀` -/

variable (α β γ) in
/-- The numerator `N = D (D^m + 1)² - (α + T^q + T) (T^q - T)²` of `x(P₁ - P₀) / D`, where
`m = q / 2`. -/
private def d1Num : F[X] :=
  cubicPoly α β γ * (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) ^ 2 -
    (C α + X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

variable (α β γ) in
/-- `N = T^(2q+1) + (terms of degree at most 2q)`, using `D^q = g(T^q)`. -/
private lemma d1Num_eq (hF : ringChar F ≠ 2) :
    d1Num α β γ = X ^ (2 * Fintype.card F + 1) + (C β * X ^ Fintype.card F + C γ +
      2 * cubicPoly α β γ ^ (Fintype.card F / 2 + 1) + cubicPoly α β γ +
      X ^ (Fintype.card F + 2) + 2 * C α * X ^ (Fintype.card F + 1) - C α * X ^ 2 - X ^ 3) := by
  have hodd : 2 * (Fintype.card F / 2) + 1 = Fintype.card F := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  unfold d1Num
  linear_combination (congrArg (cubicPoly α β γ ^ ·) hodd).trans (cubicPoly_pow_card α β γ)

variable (α β γ) in
/-- `deg N = 2 q + 1`. -/
private lemma natDegree_d1Num (hF : ringChar F ≠ 2) :
    (d1Num α β γ).natDegree = 2 * Fintype.card F + 1 := by
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h3 : 3 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  rw [d1Num_eq α β γ hF, natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
  have := natDegree_cubicPoly α β γ
  have _ : (2 : F[X]).natDegree = 0 := natDegree_ofNat 2
  nat_degree

/-- If `g(c) = 0`, then `(T - c)²` does not divide `D (D^m + 1)²`: `c` is a simple root of `D`
and `(D^m + 1)(c) = 1`. -/
private lemma not_sq_dvd_of_eval_eq_zero (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0)
    {c : F} (h0 : (cubicPoly α β γ).eval c = 0) :
    ¬ (X - C c) ^ 2 ∣ cubicPoly α β γ * (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) ^ 2 := by
  intro hDm
  have hm : 0 < Fintype.card F / 2 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    have := Fintype.one_lt_card (α := F)
    omega
  have hcop : IsCoprime (X - C c) (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) :=
    (irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun h ↦ by
      simp only [dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, h0, zero_pow hm.ne', eval_one,
        zero_add, one_ne_zero] at h
  have := rootMultiplicity_cubicPoly_le_one hΔ c
  rw [← not_lt, ← Nat.succ_le_iff, le_rootMultiplicity_iff (cubicPoly_ne_zero α β γ)] at this
  exact this ((hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right hDm)

variable [DecidableEq F]

variable (α β γ) in
/-- The exponent `1 + χ(g(c)) ∈ {0, 1, 2}` of `T - c` in the reduced denominator of
`N / (T^q - T)²`. -/
private def d1Exp (c : F) : ℕ := (1 + quadraticChar F ((cubicPoly α β γ).eval c)).toNat

private lemma d1Exp_le_two (c : F) : d1Exp α β γ c ≤ 2 := by
  rw [d1Exp]
  rcases quadraticChar_isQuadratic F ((cubicPoly α β γ).eval c) with h | h | h <;> rw [h] <;>
    decide

/-- `∑_c (1 + χ(g(c))) = q + S`. -/
private lemma sum_d1Exp :
    (∑ c, (d1Exp α β γ c : ℤ)) = Fintype.card F + cubicCharSum α β γ := by
  have h (c : F) : (d1Exp α β γ c : ℤ) = 1 + quadraticChar F ((cubicPoly α β γ).eval c) :=
    Int.toNat_of_nonneg <| by
      rcases quadraticChar_isQuadratic F ((cubicPoly α β γ).eval c) with h | h | h <;> rw [h] <;>
        decide
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, cubicCharSum]

/-- The three cases for `c ∈ F`: `g(c) = 0`; `g(c)` is a nonzero square; `g(c)` is not a square.
Euler's criterion gives `g(c)^(q/2) = χ(g(c))`. -/
private lemma d1Exp_cases (hF : ringChar F ≠ 2) (c : F) :
    ((cubicPoly α β γ).eval c = 0 ∧ d1Exp α β γ c = 1) ∨
    ((cubicPoly α β γ).eval c ≠ 0 ∧ (cubicPoly α β γ).eval c ^ (Fintype.card F / 2) = 1 ∧
      d1Exp α β γ c = 2) ∨
    ((cubicPoly α β γ).eval c ^ (Fintype.card F / 2) = -1 ∧ d1Exp α β γ c = 0) := by
  have hpow := quadraticChar_eq_pow_of_char_ne_two' hF ((cubicPoly α β γ).eval c)
  by_cases ha : (cubicPoly α β γ).eval c = 0
  · exact Or.inl ⟨ha, by rw [d1Exp, ha, quadraticChar_zero]; rfl⟩
  rcases quadraticChar_dichotomy ha with h | h
  · exact Or.inr (Or.inl ⟨ha, by simp [← hpow, h], congrArg (fun x => (1 + x).toNat) h⟩)
  · exact Or.inr (Or.inr ⟨by simp [← hpow, h], congrArg (fun x => (1 + x).toNat) h⟩)

/-- `(T - c)^(1 - χ(g(c)))` divides `N`: `T - c` divides both summands of `N` when `g(c) = 0`,
and `(T - c)²` does when `χ(g(c)) = -1`. -/
private lemma pow_dvd_d1Num (hF : ringChar F ≠ 2) (c : F) :
    (X - C c) ^ (2 - d1Exp α β γ c) ∣ d1Num α β γ := by
  have hQ := X_sub_C_dvd_X_pow_card_sub_X c
  rcases d1Exp_cases (α := α) (β := β) (γ := γ) hF c with ⟨h0, he⟩ | ⟨_, _, he⟩ | ⟨hm, he⟩
  · simp only [he, Nat.reduceSub, pow_one]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_iff_isRoot.2 h0) _)
      (dvd_mul_of_dvd_right (dvd_pow hQ two_ne_zero) _)
  · simp only [he, Nat.sub_self, pow_zero, one_dvd]
  · rw [he]
    have hD : X - C c ∣ cubicPoly α β γ ^ (Fintype.card F / 2) + 1 := by
      simp only [dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, hm, eval_one, neg_add_cancel]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hD 2) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _)

/-- `(T - c)^(2 - χ(g(c)))` does not divide `N` when `1 + χ(g(c)) > 0`. For `χ(g(c)) = 1` this is
`N(c) = 4 g(c) ≠ 0`; for `g(c) = 0` it is `not_sq_dvd_of_eval_eq_zero`. -/
private lemma not_pow_dvd_d1Num (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) (c : F)
    (hc : d1Exp α β γ c ≠ 0) : ¬ (X - C c) ^ (3 - d1Exp α β γ c) ∣ d1Num α β γ := by
  have hQ := X_sub_C_dvd_X_pow_card_sub_X c
  rcases d1Exp_cases (α := α) (β := β) (γ := γ) hF c with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨_, he⟩
  · rw [he, show 3 - 1 = 2 from rfl]
    intro hN2
    refine not_sq_dvd_of_eval_eq_zero hF hΔ h0 ?_
    have hd := dvd_add hN2
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) (C α + X ^ Fintype.card F + X))
    rwa [d1Num, sub_add_cancel] at hd
  · rw [he, show 3 - 2 = 1 from rfl, pow_one, dvd_iff_isRoot, IsRoot.def, d1Num]
    intro hN
    simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C,
      FiniteField.pow_card, sub_self, h1] at hN
    exact mul_ne_zero h0 (pow_ne_zero 2 (Ring.two_ne_zero hF)) (by rw [← hN]; ring)
  · exact absurd he hc

open scoped Classical in
/-- Manin's value `d (P₁ - P₀) = q + 1 + S`, where `S = ∑ₓ χ(g(x))`. The group law gives
`x(P₁ - P₀) / D = N / (T^q - T)²`, and `T - c` occurs in the reduced denominator with exponent
`1 + χ(g(c))`. -/
theorem d_P₁_sub_P₀ (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    (d (cubicPoly α β γ) (P₁ α β γ - P₀ α β γ) : ℤ) =
      Fintype.card F + 1 + cubicCharSum α β γ := by
  have hodd : (Fintype.card F + 3) / 2 = Fintype.card F / 2 + 2 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hDι := algebraMap_cubicPoly_ne_zero α β γ
  have hx : algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X ^ Fintype.card F) ≠
      algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X) := fun h =>
    hQ (sub_eq_zero.2 (mul_left_cancel₀ (cubicPoly_ne_zero α β γ)
      (RatFunc.algebraMap_injective _ h)))
  rw [P₁_eq hF hΔ, P₀_eq hΔ, sub_eq_add_neg, Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx, d_some_eq_sum_add_one _ (d1Exp α β γ) d1Exp_le_two
      (natDegree_d1Num α β γ hF) (pow_dvd_d1Num hF) (not_pow_dvd_d1Num hF hΔ) ?_]
  · push_cast
    rw [sum_d1Exp]
    ring
  rw [Affine.slope_of_X_ne hx]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃,
    twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, map_zero, zero_mul, sub_zero, add_zero,
    d1Num, hodd, map_mul, map_pow, map_sub, map_add, map_one] at hQι ⊢
  field_simp; ring

end Frobenius

end Cslib.ForMathlib.WeierstrassCurve.Manin

namespace Cslib.ForMathlib.WeierstrassCurve

open _root_.WeierstrassCurve
open Manin (d_P₀ hasScaledBInvariants_twist sq_le_of_d_eq_one)

/-- **Manin's bound** on the character sum: `S² ≤ 4 q` when `Y² = g(X)` is elliptic over a finite
field of odd characteristic with `q` elements. -/
theorem cubicCharSum_sq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {α β γ : F} (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    cubicCharSum α β γ ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  have h := sq_le_of_d_eq_one (hasScaledBInvariants_twist α β γ) hΔ
    (P := Manin.P₁ α β γ) (d_P₀ hΔ)
  rw [Manin.d_P₁_sub_P₀ hF hΔ, Manin.d_P₁ hF hΔ, show (Fintype.card F + 1 + cubicCharSum α β γ -
    Fintype.card F - 1 : ℤ) = cubicCharSum α β γ by ring] at h
  exact h

/-- **Hasse's bound**: an elliptic curve `E` over a finite field `F` with `q` elements has
`(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) [W.IsElliptic] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  classical
  by_cases hF : ringChar F = 2
  · have : CharP F 2 := ringChar.of_eq hF
    obtain ⟨V, hV⟩ := W.exists_variableChange_isCharTwoNF
    rw [← Nat.card_congr (variableChangePointEquiv V W).toEquiv]
    rcases hV with _ | _
    · exact hasse_bound_of_isCharTwoJNeZeroNF (V • W)
    · exact hasse_bound_of_isCharTwoJEqZeroNF (V • W)
  · rw [natCard_point_eq hF W, add_sub_cancel_left]
    exact cubicCharSum_sq_le hF (Δ_ofCubic W (Ring.two_ne_zero hF) ▸ W.isUnit_Δ.ne_zero)

/-- **Hasse's bound**, real form: `|#E(F) - (q + 1)| ≤ 2 √q`. -/
theorem abs_natCard_point_sub_le {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    |(Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)| ≤
      2 * Real.sqrt (Fintype.card F) := by
  have h : ((Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := mod_cast hasse_bound W
  calc |(Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)|
      ≤ Real.sqrt (4 * Fintype.card F) := Real.abs_le_sqrt h
    _ = 2 * Real.sqrt (Fintype.card F) := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq (by norm_num)]

/-- **Hasse's bound** over `ZMod p` for every prime `p` (Theorem 9.72 of [KatzLindell2020]):
`p + 1 - 2 √p ≤ #E(ZMod p) ≤ p + 1 + 2 √p`. -/
theorem hasse_bound_zmod {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] :
    (p : ℝ) + 1 - 2 * Real.sqrt p ≤ Nat.card W.toAffine.Point ∧
      (Nat.card W.toAffine.Point : ℝ) ≤ p + 1 + 2 * Real.sqrt p := by
  obtain ⟨h1, h2⟩ := abs_le.1 (ZMod.card p ▸ abs_natCard_point_sub_le W)
  exact ⟨by linarith, by linarith⟩

/-- Exact cofactor-1 group order via Hasse's bound (`hasse_bound`): if an elliptic curve `W` over
`ZMod p` has a point `G ≠ 0` of prime order `n` and `2 * n` violates Hasse's upper bound, then
`Nat.card W.toAffine.Point = n`. -/
theorem natCard_eq_of_hasse_cofactor_one {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {G : W.toAffine.Point}
    (hG : G ≠ 0) (hord : n • G = 0)
    (hpos2 : (p : ℤ) + 1 ≤ ((n * 2 : ℕ) : ℤ))
    (h2 : 4 * (p : ℤ) < (((n * 2 : ℕ) : ℤ) - ((p : ℤ) + 1)) ^ 2) :
    Nat.card W.toAffine.Point = n := by
  have hdvd : n ∣ Nat.card W.toAffine.Point :=
    addOrderOf_eq_prime hord hG ▸ addOrderOf_dvd_natCard G
  obtain ⟨k, hk⟩ := hdvd
  have hhasse := hasse_bound W
  rw [ZMod.card, hk] at hhasse
  rcases k with _ | _ | k'
  · simp only [mul_zero, Nat.cast_zero, zero_sub, neg_sq] at hhasse
    have hp1 : (1 : ℤ) < (p : ℤ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    nlinarith
  · simpa using hk
  · exfalso
    have hle : ((n * 2 : ℕ) : ℤ) - ((p : ℤ) + 1) ≤ ((n * (k' + 2) : ℕ) : ℤ) - ((p : ℤ) + 1) := by
      have : n * 2 ≤ n * (k' + 2) := Nat.mul_le_mul_left n (by omega)
      omega
    have hsq : (((n * 2 : ℕ) : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤
        (((n * (k' + 2) : ℕ) : ℤ) - ((p : ℤ) + 1)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; exact hle)
    exact not_le_of_gt h2 (le_trans hsq hhasse)

end Cslib.ForMathlib.WeierstrassCurve
