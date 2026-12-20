/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/DiophantineApproximation/`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Rat
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Best rational approximation with bounded denominator

For a rational `x` and a bound `M ≥ 1`, a *best approximation of `x` with denominator at most `M`*
is a rational `r` with `r.den ≤ M` that is at least as close to `x` as every rational with
denominator at most `M` (`Cslib.ForMathlib.Rat.IsBestApprox`). There are at most two, at equal
distance on either side of `x` (`Cslib.ForMathlib.Rat.IsBestApprox.eq_or_add_eq`). The tie rule
picks the one with the smaller denominator, then the smaller value; this is the rule documented
for CPython's `Fraction.limit_denominator` ([CPython 3.15.2][CPythonFractions]).

`Cslib.ForMathlib.Rat.limitDenominator x M` computes it. It follows the loop of CPython's
`Fraction.limit_denominator`: the Euclidean algorithm on the numerator and denominator of `x`
builds consecutive convergents `p₀ / q₀`, `p₁ / q₁` of `x` while `q₁ ≤ M`, and then takes the
semiconvergent `(p₀ + k * p₁) / (q₀ + k * q₁)` with the largest `k` keeping the denominator at most
`M`. The proofs use only that these two fractions bracket `x`, are unimodular, and have
denominators summing to more than `M`: they are the neighbours of `x` in the Farey sequence of
order `M`. The result is whichever of the two is closer, with the tie rule above. The definition
recurses structurally on natural-number fuel, so `decide +kernel` evaluates it.

## Main definitions

* `Cslib.ForMathlib.Rat.IsBestApprox x M r`: `r` is a best approximation of `x` with denominator
  at most `M`.
* `Cslib.ForMathlib.Rat.limitDenominator x M`: the best approximation of `x` with denominator at
  most `M`, ties broken by the smaller denominator and then the smaller value.

## Main results

* `Cslib.ForMathlib.Rat.exists_isFareyBracket`: every rational has Farey neighbours of any
  positive order. The spacing argument uses `Rat.add_le_den_of_lt_of_lt` from
  `Data.Rat.Approximation`.
* `Cslib.ForMathlib.Rat.IsBestApprox.eq_or_eq_of_isFareyBracket`,
  `Cslib.ForMathlib.Rat.IsBestApprox.abs_sub_le_of_isFareyBracket`: if `a / b ≤ x ≤ c / d` are the
  neighbours of `x` in the Farey sequence of order `M` (`Cslib.ForMathlib.Rat.IsFareyBracket`),
  every best approximation is `a / b` or `c / d` and is within `1 / (2 * b * d)` of `x`.
* `Cslib.ForMathlib.Rat.limitDenominator_eq_iff`: for `0 < M`, `limitDenominator x M` is the
  unique best approximation that wins the tie rule against every other best approximation.
* `Cslib.ForMathlib.Rat.IsBestApprox.abs_sub_le_one_div_two_mul`: a best approximation is within
  `1 / (2 * M)` of `x`. For `M ≥ 1` this implies the bound `1 / (M + 1)`.
* `Cslib.ForMathlib.Rat.not_forall_abs_sub_limitDenominator_le_one_div_den_mul`: the bound
  `1 / (r.den * (M + 1))` fails for the best approximation `r` of `5501 / 10000` at `M = 5`.

## Implementation notes

Mathlib's `Real.Hurwitz.IsFarey` is a unimodular pair strictly bracketing a real number, used for
Hurwitz's theorem. The Farey hypotheses here bracket a rational weakly (an endpoint may equal `x`),
and also bound the denominators by `M`, so they are stated directly.

The identification of the two fractions with the convergent and semiconvergent of Mathlib's
`GenContFract.of x` is not proved here.

## References

* [CPython 3.15.2, `Lib/fractions.py`, `Fraction.limit_denominator`, lines 384–439]
  [CPythonFractions]
-/

public section

open Rat

namespace Cslib.ForMathlib.Rat

/-- `r` is a best approximation of `x` with denominator at most `M`: `r.den ≤ M`, and `r` is at
least as close to `x` as every rational with denominator at most `M`. -/
@[expose] def IsBestApprox (x : ℚ) (M : ℕ) (r : ℚ) : Prop :=
  r.den ≤ M ∧ ∀ s : ℚ, s.den ≤ M → |x - r| ≤ |x - s|

/-- Two best approximations of `x` with the same denominator bound are equal, or lie at equal
distance on either side of `x`. -/
theorem IsBestApprox.eq_or_add_eq {x r s : ℚ} {M : ℕ} (hr : IsBestApprox x M r)
    (hs : IsBestApprox x M s) : r = s ∨ r + s = 2 * x := by
  have h := le_antisymm (hr.2 s hs.1) (hs.2 r hr.1)
  rcases abs_eq_abs.1 h with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- `a / b ≤ x ≤ c / d` are the neighbours of `x` in the Farey sequence of order `M`, in the
unimodular form: `c * b - a * d = 1` and `0 < b, d ≤ M < b + d`. By `Rat.add_le_den_of_lt_of_lt`
no rational with denominator at most `M` lies strictly between them. The fractions need not be
written in lowest terms; unimodularity makes them so. -/
structure IsFareyBracket (x : ℚ) (M : ℕ) (a : ℤ) (b : ℕ) (c : ℤ) (d : ℕ) : Prop where
  /-- The left denominator is positive. -/
  b_pos : 0 < b
  /-- The right denominator is positive. -/
  d_pos : 0 < d
  /-- The left denominator is at most `M`. -/
  b_le : b ≤ M
  /-- The right denominator is at most `M`. -/
  d_le : d ≤ M
  /-- The denominators sum to more than `M`. -/
  lt_add : M < b + d
  /-- Unimodularity. -/
  det : c * b - a * d = 1
  /-- `a / b` is a lower bound for `x`. -/
  left : (a : ℚ) / b ≤ x
  /-- `c / d` is an upper bound for `x`. -/
  right : x ≤ (c : ℚ) / d

namespace IsFareyBracket

variable {x : ℚ} {M : ℕ} {a c : ℤ} {b d : ℕ}

/-- Every rational with denominator at most `M` is at least as far from `x` as `a / b` or as
`c / d`. -/
private theorem le_or_le (F : IsFareyBracket x M a b c d) {s : ℚ} (hs : s.den ≤ M) :
    (s ≤ a / b ∧ |x - a / b| ≤ |x - s|) ∨ (c / d ≤ s ∧ |x - c / d| ≤ |x - s|) := by
  have hl := F.left
  have hu := F.right
  by_cases h₁ : (a : ℚ) / b < s
  · by_cases h₂ : s < (c : ℚ) / d
    · exact absurd (add_le_den_of_lt_of_lt F.b_pos F.d_pos F.det h₁ h₂) (by have := F.lt_add; omega)
    · push Not at h₂
      refine Or.inr ⟨h₂, ?_⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · push Not at h₁
    refine Or.inl ⟨h₁, ?_⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

private theorem den_left_le (F : IsFareyBracket x M a b c d) : ((a : ℚ) / b).den ≤ M :=
  (by simpa only [Int.cast_natCast, Int.natAbs_natCast] using
    den_intCast_div_le a (n := b) (Int.natCast_ne_zero.2 F.b_pos.ne') :
    ((a : ℚ) / b).den ≤ b).trans F.b_le

private theorem den_right_le (F : IsFareyBracket x M a b c d) : ((c : ℚ) / d).den ≤ M :=
  (by simpa only [Int.cast_natCast, Int.natAbs_natCast] using
    den_intCast_div_le c (n := d) (Int.natCast_ne_zero.2 F.d_pos.ne') :
    ((c : ℚ) / d).den ≤ d).trans F.d_le

end IsFareyBracket

/-- **Best approximations are Farey neighbours.** If `a / b ≤ x ≤ c / d` are the neighbours of `x`
in the Farey sequence of order `M`, every best approximation of `x` with denominator at most `M`
is `a / b` or `c / d`. -/
theorem IsBestApprox.eq_or_eq_of_isFareyBracket {x r : ℚ} {M : ℕ} {a c : ℤ} {b d : ℕ}
    (hr : IsBestApprox x M r) (F : IsFareyBracket x M a b c d) : r = a / b ∨ r = c / d := by
  have hl := F.left
  have hu := F.right
  rcases F.le_or_le hr.1 with ⟨hs, h⟩ | ⟨hs, h⟩
  · have := hr.2 _ F.den_left_le
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h this
    exact Or.inl (by linarith)
  · have := hr.2 _ F.den_right_le
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h this
    exact Or.inr (by linarith)

/-- **Farey form of the error bound.** If `a / b ≤ x ≤ c / d` are the neighbours of `x` in the
Farey sequence of order `M`, a best approximation of `x` with denominator at most `M` is within
`1 / (2 * b * d)` of `x`, half the length of the Farey interval. The proof uses only that
`a / b ≤ x ≤ c / d` are unimodular with denominators at most `M`, not `M < b + d`. -/
theorem IsBestApprox.abs_sub_le_of_isFareyBracket {x r : ℚ} {M : ℕ} {a c : ℤ} {b d : ℕ}
    (hr : IsBestApprox x M r) (F : IsFareyBracket x M a b c d) :
    |x - r| ≤ 1 / (2 * b * d) := by
  have hl := F.left
  have hu := F.right
  have hb : (0 : ℚ) < b := Nat.cast_pos.2 F.b_pos
  have hd : (0 : ℚ) < d := Nat.cast_pos.2 F.d_pos
  have hlen : (c : ℚ) / d - a / b = 1 / (b * d) := by
    field_simp
    cast_linarith [F.det]
  have h₁ := hr.2 _ F.den_left_le
  have h₂ := hr.2 _ F.den_right_le
  rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ x - a / b)] at h₁
  rw [abs_of_nonpos (by linarith : x - c / d ≤ 0)] at h₂
  have : 1 / (2 * (b : ℚ) * d) = 1 / (b * d) / 2 := by field_simp
  rw [this]
  linarith

/-- The tie rule: `r` comes before `s` when it is strictly closer to `x`, or equally close with a
smaller denominator, or equally close with the same denominator and at most `s`. -/
@[expose] def limitDenominator.pick (x r s : ℚ) : ℚ :=
  if |x - r| < |x - s| then r
  else if |x - s| < |x - r| then s
  else if r.den < s.den then r
  else if s.den < r.den then s
  else min r s

/-- The two unreduced fractions returned by the bounded Euclidean loop. -/
structure limitDenominator.Bracket where
  /-- Numerator of the first fraction. -/
  firstNum : ℤ
  /-- Denominator of the first fraction. -/
  firstDen : ℕ
  /-- Numerator of the second fraction. -/
  secondNum : ℤ
  /-- Denominator of the second fraction. -/
  secondDen : ℕ

/-- The Euclidean loop of `limitDenominator`. Its state holds two fractions `p₀ / q₀`, `p₁ / q₁`
and a Euclidean pair `(n, d)`. It advances when `d > 0` and the next denominator
`q₀ + (n / d) * q₁` is at most `M`. Otherwise it returns `(p₀ + k * p₁) / (q₀ + k * q₁)` and
`p₁ / q₁`, for the largest `k` keeping the first denominator at most `M`. The zero-remainder case
therefore yields a bracket even when the second fraction equals the input. -/
@[expose] def limitDenominator.loop (M : ℕ) :
    ℕ → ℤ → ℕ → ℤ → ℕ → ℕ → ℕ → limitDenominator.Bracket
  | 0, _, _, p₁, q₁, _, _ => ⟨p₁, q₁, p₁, q₁⟩
  | fuel + 1, p₀, q₀, p₁, q₁, n, d =>
    if 0 < d ∧ q₀ + n / d * q₁ ≤ M then
      loop M fuel p₁ q₁ (p₀ + (n / d : ℕ) * p₁) (q₀ + n / d * q₁) d (n % d)
    else ⟨p₀ + ((M - q₀) / q₁ : ℕ) * p₁, q₀ + (M - q₀) / q₁ * q₁, p₁, q₁⟩

/-- **Best rational approximation with denominator at most `M`**, by the method of CPython's
`Fraction.limit_denominator` ([CPythonFractions]). When `x.den ≤ M` the result is `x`.
Otherwise, for positive `M`, the Euclidean loop finds the neighbours of `x` in the Farey sequence
of order `M`. It picks the nearer fraction, breaking ties by smaller denominator and then smaller
value (`Cslib.ForMathlib.Rat.limitDenominator_eq_iff`). At `M = 0` there is no admissible
approximation, and the function returns the input unchanged. -/
@[expose] def limitDenominator (x : ℚ) (M : ℕ) : ℚ :=
  if M = 0 ∨ x.den ≤ M then x
  else
    let r := limitDenominator.loop M x.den 1 0 (x.num / x.den) 1 x.den (x.num % x.den).toNat
    limitDenominator.pick x ((r.firstNum : ℚ) / r.firstDen) ((r.secondNum : ℚ) / r.secondDen)

/-- The output of the loop: `a / b` and `c / d` are unimodular, bracket `x` (in some order), and
have denominators at most `M` summing to more than `M`. -/
private structure IsBracket (x : ℚ) (M : ℕ) (a : ℤ) (b : ℕ) (c : ℤ) (d : ℕ) : Prop where
  b_pos : 0 < b
  d_pos : 0 < d
  b_le : b ≤ M
  d_le : d ≤ M
  lt_add : M < b + d
  det : |c * b - a * d| = 1
  sign : (x * b - a) * (x * d - c) ≤ 0

private theorem loop_isBracket {x : ℚ} {M : ℕ} :
    ∀ (fuel : ℕ) (p₀ : ℤ) (q₀ : ℕ) (p₁ : ℤ) (q₁ n d : ℕ),
      |p₁ * q₀ - p₀ * q₁| = 1 → x * (q₁ * n + q₀ * d) = p₁ * n + p₀ * d →
      0 < q₁ → q₀ ≤ M → q₁ ≤ M → 0 < n → d < n → n ≤ fuel →
      let r := limitDenominator.loop M fuel p₀ q₀ p₁ q₁ n d
      IsBracket x M r.firstNum r.firstDen r.secondNum r.secondDen := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hn _ hfuel
    omega
  | succ fuel ih =>
    intro p₀ q₀ p₁ q₁ n d hdet hx hq₁ hq₀M hq₁M hn hdn hfuel
    have hdiv : (n : ℚ) = d * (n / d : ℕ) + (n % d : ℕ) := by
      exact_mod_cast (Nat.div_add_mod n d).symm
    have ha (hd : 0 < d) : 1 ≤ n / d := (Nat.one_le_div_iff hd).2 hdn.le
    have hkd₀ : n / d * d ≤ n := Nat.div_mul_le_self _ _
    simp only [limitDenominator.loop]
    generalize n / d = a at *
    split_ifs with hstep
    · obtain ⟨hd, hbound⟩ := hstep
      have ha₁ := ha hd
      refine ih _ _ _ _ _ _ ?_ ?_ ?_ hq₁M hbound hd (Nat.mod_lt _ hd) (by omega)
      · rw [← hdet, ← abs_neg]
        congr 1
        push_cast
        ring
      · push_cast
        rw [hdiv] at hx
        linear_combination hx
      · nlinarith
    · set k := (M - q₀) / q₁ with hk
      have hkq : k * q₁ ≤ M - q₀ := Nat.div_mul_le_self _ _
      have hkq' : M - q₀ < k * q₁ + q₁ := Nat.lt_div_mul_add hq₁
      have hkd : k * d ≤ n := by
        by_cases hd : 0 < d
        · have hbound : M < q₀ + a * q₁ := lt_of_not_ge fun h => hstep ⟨hd, h⟩
          have hka : k < a := by
            by_contra! hka
            have := Nat.mul_le_mul_right q₁ hka
            omega
          exact (Nat.mul_le_mul_right d hka.le).trans hkd₀
        · have : d = 0 := by omega
          simp [this]
      have hb : 0 < q₀ + k * q₁ := by
        rcases Nat.eq_zero_or_pos q₀ with rfl | h
        · have : 1 ≤ k := (Nat.le_div_iff_mul_le hq₁).2 (by omega)
          nlinarith
        · omega
      dsimp only
      refine ⟨hb, hq₁, by omega, hq₁M, by omega, ?_, ?_⟩
      · rw [← hdet]
        congr 1
        push_cast
        ring
      · -- With `D = q₁ * n + q₀ * d` and `ε = p₁ * q₀ - p₀ * q₁`:
        -- `(x * b - a) * D = ε * (n - k * d)` and `(x * q₁ - p₁) * D = -ε * d`.
        set D : ℚ := q₁ * n + q₀ * d with hD
        have hDpos : 0 < D := by
          have h₁ : (0 : ℚ) < q₁ := by exact_mod_cast hq₁
          have h₂ : (0 : ℚ) < n := by exact_mod_cast hn
          exact add_pos_of_pos_of_nonneg (mul_pos h₁ h₂) (by positivity)
        have hkd' : (k : ℚ) * d ≤ n := by exact_mod_cast hkd
        set ε : ℚ := p₁ * q₀ - p₀ * q₁
        have e₁ : (x * ((q₀ + k * q₁ : ℕ) : ℚ) - ((p₀ + k * p₁ : ℤ) : ℚ)) * D =
            ε * (n - k * d) := by
          push_cast
          linear_combination ((q₀ : ℚ) + k * q₁) * hx
        have e₂ : (x * q₁ - p₁) * D = -ε * d := by linear_combination (q₁ : ℚ) * hx
        have hprod : (x * ((q₀ + k * q₁ : ℕ) : ℚ) - ((p₀ + k * p₁ : ℤ) : ℚ)) * (x * q₁ - p₁)
            * (D * D) = -(ε * ε) * (d * (n - k * d)) := by
          linear_combination (x * q₁ - p₁) * D * e₁ + ε * (n - k * d) * e₂
        have hnn : 0 ≤ (ε * ε) * (d * (n - k * d)) := by
          have : (0 : ℚ) ≤ n - k * d := by nlinarith
          exact mul_nonneg (mul_self_nonneg ε) (mul_nonneg (by positivity) this)
        have hDD : 0 < D * D := mul_pos hDpos hDpos
        by_contra! hneg
        nlinarith

/-- The sign condition with a positive determinant places `x` between the two fractions. -/
private theorem between_of_sign {x : ℚ} {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hdet : c * b - a * d = 1) (hs : (x * b - a) * (x * d - c) ≤ 0) :
    (a : ℚ) / b ≤ x ∧ x ≤ (c : ℚ) / d := by
  have hb' : (0 : ℚ) < b := Nat.cast_pos.2 hb
  have hd' : (0 : ℚ) < d := Nat.cast_pos.2 hd
  have hdet' : (c : ℚ) * b - a * d = 1 := by exact_mod_cast hdet
  rw [div_le_iff₀ hb', le_div_iff₀ hd']
  constructor
  · by_contra h
    push Not at h
    have h' : 0 ≤ x * d - c := by
      by_contra h''
      push Not at h''
      nlinarith
    nlinarith
  · by_contra h
    push Not at h
    have h' : x * b - a ≤ 0 := by
      by_contra h''
      push Not at h''
      nlinarith
    nlinarith

private theorem IsBracket.isFareyBracket {x : ℚ} {M : ℕ} {a c : ℤ} {b d : ℕ}
    (h : IsBracket x M a b c d) : IsFareyBracket x M a b c d ∨ IsFareyBracket x M c d a b := by
  rcases (abs_eq zero_le_one).1 h.det with hdet | hdet
  · obtain ⟨hl, hu⟩ := between_of_sign h.b_pos h.d_pos hdet h.sign
    exact Or.inl ⟨h.b_pos, h.d_pos, h.b_le, h.d_le, h.lt_add, hdet, hl, hu⟩
  · have hdet' : a * d - c * b = 1 := by linarith
    obtain ⟨hl, hu⟩ := between_of_sign h.d_pos h.b_pos hdet' (by rw [mul_comm]; exact h.sign)
    exact Or.inr ⟨h.d_pos, h.b_pos, h.d_le, h.b_le, by have := h.lt_add; omega, hdet', hl, hu⟩

private theorem initial_loop_isBracket (x : ℚ) {M : ℕ} (hM : 0 < M) :
    let r := limitDenominator.loop M x.den 1 0 (x.num / x.den) 1 x.den (x.num % x.den).toNat
    IsBracket x M r.firstNum r.firstDen r.secondNum r.secondDen := by
  have hden : (0 : ℤ) < x.den := Int.natCast_pos.2 x.den_pos
  have hmod : 0 ≤ x.num % x.den := Int.emod_nonneg _ hden.ne'
  have hmodlt : x.num % x.den < x.den := Int.emod_lt_of_pos _ hden
  refine loop_isBracket x.den 1 0 (x.num / x.den) 1 x.den (x.num % x.den).toNat
    (by simp) ?_ one_pos (Nat.zero_le _) hM x.den_pos (by omega) le_rfl
  have e₁ : ((x.num % x.den).toNat : ℚ) = ((x.num % x.den : ℤ) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod]
  have e₂ : ((x.num / x.den : ℤ) : ℚ) * x.den + ((x.num % x.den : ℤ) : ℚ) = x.num := by
    rw [← Int.cast_natCast (R := ℚ) x.den]
    exact_mod_cast Int.ediv_mul_add_emod x.num x.den
  rw [e₁]
  push_cast
  rw [one_mul, zero_mul, add_zero, one_mul, e₂, Rat.mul_den_eq_num]

/-- Every rational has a unimodular Farey bracket of any positive order. If the rational
itself has denominator at most `M`, it can be an endpoint. -/
theorem exists_isFareyBracket (x : ℚ) {M : ℕ} (hM : 0 < M) :
    ∃ a b c d, IsFareyBracket x M a b c d := by
  rcases (initial_loop_isBracket x hM).isFareyBracket with h | h
  · exact ⟨_, _, _, _, h⟩
  · exact ⟨_, _, _, _, h⟩

/-- `r` wins the tie rule against `s`: a smaller denominator, or the same denominator and a value
at most `s`. -/
private def TieWins (r s : ℚ) : Prop := r.den < s.den ∨ r.den = s.den ∧ r ≤ s

/-- The tie rule applied to two candidates `u` and `v` that contain every best approximation and
dominate every other rational of denominator at most `M`. -/
private theorem pick_spec {x u v : ℚ} {M : ℕ} (hu : u.den ≤ M) (hv : v.den ≤ M)
    (hle : ∀ s : ℚ, s.den ≤ M → |x - u| ≤ |x - s| ∨ |x - v| ≤ |x - s|)
    (hmem : ∀ s, IsBestApprox x M s → s = u ∨ s = v) :
    IsBestApprox x M (limitDenominator.pick x u v) ∧
      ∀ s, IsBestApprox x M s → TieWins (limitDenominator.pick x u v) s := by
  have bu : |x - u| ≤ |x - v| → IsBestApprox x M u := fun h =>
    ⟨hu, fun s hs => (hle s hs).elim id (h.trans ·)⟩
  have bv : |x - v| ≤ |x - u| → IsBestApprox x M v := fun h =>
    ⟨hv, fun s hs => (hle s hs).elim (h.trans ·) id⟩
  unfold limitDenominator.pick
  split_ifs with h₁ h₂ h₃ h₄
  · refine ⟨bu h₁.le, fun s hs => ?_⟩
    rcases hmem s hs with rfl | rfl
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact absurd (hs.2 _ hu) (not_le.2 h₁)
  · refine ⟨bv h₂.le, fun s hs => ?_⟩
    rcases hmem s hs with rfl | rfl
    · exact absurd (hs.2 _ hv) (not_le.2 h₂)
    · exact Or.inr ⟨rfl, le_rfl⟩
  all_goals
    have he : |x - u| = |x - v| := le_antisymm (not_lt.1 h₂) (not_lt.1 h₁)
  · refine ⟨bu he.le, fun s hs => ?_⟩
    rcases hmem s hs with rfl | rfl
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl h₃
  · refine ⟨bv he.ge, fun s hs => ?_⟩
    rcases hmem s hs with rfl | rfl
    · exact Or.inl h₄
    · exact Or.inr ⟨rfl, le_rfl⟩
  · have hden : u.den = v.den := le_antisymm (not_lt.1 h₄) (not_lt.1 h₃)
    rcases min_choice u v with hm | hm <;> rw [hm]
    · refine ⟨bu he.le, fun s hs => ?_⟩
      rcases hmem s hs with rfl | rfl
      · exact Or.inr ⟨rfl, le_rfl⟩
      · exact Or.inr ⟨hden, hm ▸ min_le_right _ _⟩
    · refine ⟨bv he.ge, fun s hs => ?_⟩
      rcases hmem s hs with rfl | rfl
      · exact Or.inr ⟨hden.symm, hm ▸ min_le_left _ _⟩
      · exact Or.inr ⟨rfl, le_rfl⟩

private theorem pick_spec_of_isFareyBracket {x : ℚ} {M : ℕ} {a c : ℤ} {b d : ℕ}
    (F : IsFareyBracket x M a b c d) :
    let u := (a : ℚ) / b
    let v := (c : ℚ) / d
    (IsBestApprox x M (limitDenominator.pick x u v) ∧
      ∀ s, IsBestApprox x M s → TieWins (limitDenominator.pick x u v) s) ∧
    (IsBestApprox x M (limitDenominator.pick x v u) ∧
      ∀ s, IsBestApprox x M s → TieWins (limitDenominator.pick x v u) s) := by
  have hle : ∀ s : ℚ, s.den ≤ M → |x - a / b| ≤ |x - s| ∨ |x - c / d| ≤ |x - s| := fun s hs =>
    (F.le_or_le hs).imp And.right And.right
  refine ⟨pick_spec F.den_left_le F.den_right_le hle
      (fun s hs => hs.eq_or_eq_of_isFareyBracket F),
    pick_spec F.den_right_le F.den_left_le (fun s hs => (hle s hs).symm)
      (fun s hs => (hs.eq_or_eq_of_isFareyBracket F).symm)⟩

private theorem limitDenominator_spec {x : ℚ} {M : ℕ} (hM : 0 < M) :
    IsBestApprox x M (limitDenominator x M) ∧
      ∀ s, IsBestApprox x M s → TieWins (limitDenominator x M) s := by
  simp only [limitDenominator, hM.ne', false_or]
  split_ifs with hx
  · refine ⟨⟨hx, fun s _ => by simp⟩, fun s hs => ?_⟩
    have := hs.2 x hx
    rw [sub_self, abs_zero] at this
    have h0 := abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    obtain rfl : s = x := by linarith
    exact Or.inr ⟨rfl, le_rfl⟩
  · rcases (initial_loop_isBracket x hM).isFareyBracket with F | F
    · exact (pick_spec_of_isFareyBracket F).1
    · exact (pick_spec_of_isFareyBracket F).2

/-- `limitDenominator x M` is a best approximation of `x` with denominator at most `M`. -/
theorem isBestApprox_limitDenominator (x : ℚ) {M : ℕ} (hM : 0 < M) :
    IsBestApprox x M (limitDenominator x M) :=
  (limitDenominator_spec hM).1

/-- **Correctness of `limitDenominator`.** For `0 < M`, `limitDenominator x M` is the unique
best approximation `r` of `x` with denominator at most `M` that wins the tie rule against every
best approximation `s`: `r.den < s.den`, or `r.den = s.den` and `r ≤ s`. By
`Cslib.ForMathlib.Rat.IsBestApprox.eq_or_add_eq` a tie is between the two neighbours of `x` at
equal distance. -/
theorem limitDenominator_eq_iff {x r : ℚ} {M : ℕ} (hM : 0 < M) :
    limitDenominator x M = r ↔ IsBestApprox x M r ∧
      ∀ s, IsBestApprox x M s → r.den < s.den ∨ r.den = s.den ∧ r ≤ s := by
  obtain ⟨hb, ht⟩ := limitDenominator_spec (x := x) hM
  constructor
  · rintro rfl; exact ⟨hb, ht⟩
  · rintro ⟨hr, hrt⟩
    rcases ht r hr with h | ⟨h, h'⟩ <;> rcases hrt _ hb with g | ⟨g, g'⟩
    all_goals first | omega | exact le_antisymm h' g'

/-- **The `1 / (2 * M)` bound.** A best approximation with denominator at most `M` is within
`1 / (2 * M)` of `x`, because `round (M * x) / M` is a candidate. For `M ≥ 1` this implies
`|x - r| ≤ 1 / (M + 1)`. -/
theorem IsBestApprox.abs_sub_le_one_div_two_mul {x r : ℚ} {M : ℕ} (hr : IsBestApprox x M r) :
    |x - r| ≤ 1 / (2 * M) := by
  have hM := r.den_pos.trans_le hr.1
  have hM' : (0 : ℚ) < M := Nat.cast_pos.2 hM
  have hden : ((round (x * M) : ℚ) / M).den ≤ M := by
    simpa only [Int.cast_natCast, Int.natAbs_natCast] using
      den_intCast_div_le (round (x * M)) (n := M) (Int.natCast_ne_zero.2 hM.ne')
  refine (hr.2 _ hden).trans ?_
  have e : x - (round (x * M) : ℚ) / M = (x * M - round (x * M)) / M := by field_simp
  rw [e, abs_div, abs_of_pos hM', div_le_iff₀ hM']
  have := abs_sub_round (x * M)
  have : 1 / (2 * (M : ℚ)) * M = 1 / 2 := by field_simp
  linarith

/-- **The own-denominator form of Dirichlet's bound fails.** Dirichlet's theorem
(`Real.exists_rat_abs_sub_le_and_den_le`) gives some `p / q` with `q ≤ M` and
`|x - p / q| ≤ 1 / ((M + 1) * q)`. It is not true that the best approximation `r` with
denominator at most `M` always satisfies `|x - r| ≤ 1 / (r.den * (M + 1))`:
for `x = 5501 / 10000` and `M = 5` the best approximation is `3 / 5`, at distance `499 / 10000`,
while `1 / (5 * 6) = 1 / 30`. -/
theorem not_forall_abs_sub_limitDenominator_le_one_div_den_mul :
    ¬ ∀ (x : ℚ) (M : ℕ), 0 < M →
      |x - limitDenominator x M| ≤ 1 / ((limitDenominator x M).den * (M + 1)) := by
  intro h
  have e : limitDenominator (5501 / 10000) 5 = 3 / 5 := by decide +kernel
  have h' := h (5501 / 10000) 5 (by norm_num)
  rw [e, show (3 / 5 : ℚ).den = 5 by decide +kernel] at h'
  norm_num at h'

end Cslib.ForMathlib.Rat
