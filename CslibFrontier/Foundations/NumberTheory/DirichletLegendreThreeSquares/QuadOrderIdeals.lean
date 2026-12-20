/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Fundamental Imaginary Quadratic Orders, HNF Ideals, and Ideal Class Group

Strictly computable (`0 noncomputable`), zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) foundation for the zero-Dirichlet proof of Legendre–Gauss's
three-square theorem:

* Gauss–Serret–Brahmagupta pigeonhole solver for `X^2 + n Y^2 = a₀ W^2`.
* Fundamental imaginary quadratic order `QuadOrder n = ℤ[ω]` (`ω² = qT n * ω - qM0 n`).
* Hermite normal form ideals `span {s} * primIdeal n a r`, ideal invertibility and cancellation,
  coprime/bounded class representatives, and the finite abelian ideal class group `QuadClassGrp`.

## Main definitions

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.Internal.QuadOrder`,
  `primIdeal`, `conjIdeal`, `QuadNZ`, `QuadClassGrp`, `quadClassCommGroup`.

## Main results

* `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.Internal.gauss_serret_brahmagupta_solve`,
  `exists_hnf_of_ne_bot`, `primIdeal_mul_conjIdeal`, `exists_coprime_primIdeal_in_class`,
  `exists_bounded_primIdeal_in_class`, `quadClassGrp_finite`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.RamanujanSumsAndThreeSquares.Internal

open scoped BigOperators Pointwise

/-! ### 1. Squarefree decomposition, CRT squares, and Gauss–Serret–Brahmagupta box -/

/-- A squarefree natural number `> 1` is not a perfect square. -/
theorem not_isSquare_of_squarefree_gt_one {k : ℕ} (hk : 1 < k) (hsf : Squarefree k) :
    ¬ IsSquare k := by
  rintro ⟨r, rfl⟩
  have hr1 : r = 1 := Nat.isUnit_iff.mp (hsf r dvd_rfl)
  subst hr1; omega

/-- Every positive natural number factors as `m = s^2 * m₀` with `m₀` squarefree. -/
theorem exists_sq_mul_squarefree {m : ℕ} (hm : 1 ≤ m) :
    ∃ s m₀ : ℕ, 1 ≤ s ∧ 1 ≤ m₀ ∧ Squarefree m₀ ∧ m = s * s * m₀ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hsf : Squarefree m
    · exact ⟨1, m, le_rfl, hm, hsf, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, k, rfl⟩ := hsf
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
      have hpp : 2 ≤ p * p := by nlinarith [hp.two_le]
      obtain ⟨s, m₀, hs1, hm₀1, hsf₀, hk_eq⟩ := ih k (by nlinarith) hk1
      exact ⟨p * s, m₀, Nat.mul_pos hp.pos hs1, hm₀1, hsf₀, by rw [hk_eq]; ring⟩

/-- Integer Bézout identity for coprime natural numbers. -/
theorem int_bezout_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (1 : ℤ) = (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) + (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) := by
  have h := Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)
  rwa [show Int.gcd (a : ℤ) (b : ℤ) = 1 from by exact_mod_cast hcop.gcd_eq_one] at h

private theorem int_crt_pair {a b : ℕ} (hcop : Nat.Coprime a b) (u v : ℤ) :
    ∃ z : ℤ, (a : ℤ) ∣ z - u ∧ (b : ℤ) ∣ z - v := by
  have hbez := int_bezout_coprime hcop
  refine ⟨u * ((b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) + v * ((a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ)),
    ⟨Int.gcdA (a : ℤ) (b : ℤ) * (v - u), by linear_combination -u * hbez⟩,
    ⟨Int.gcdB (a : ℤ) (b : ℤ) * (u - v), by linear_combination -v * hbez⟩⟩

/-- CRT helper: for any squarefree `m ≥ 1`, if `a : ℤ` is a square modulo every prime `p ∣ m`,
then there exists `z : ℤ` with `(m : ℤ) ∣ z ^ 2 - a`. -/
theorem exists_sq_mod_of_squarefree {m : ℕ} (hm : 1 ≤ m) (hsf : Squarefree m) {a : ℤ}
    (hloc : ∀ p : ℕ, p.Prime → p ∣ m → ∃ z : ℤ, (p : ℤ) ∣ z ^ 2 - a) :
    ∃ z : ℤ, (m : ℤ) ∣ z ^ 2 - a := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    obtain ⟨p, hp, m', rfl⟩ := Nat.exists_prime_and_dvd hm1
    have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
    have hcop : Nat.Coprime p m' :=
      hp.coprime_iff_not_dvd.mpr fun hdvd => hp.not_isUnit (hsf p (mul_dvd_mul_left p hdvd))
    obtain ⟨z₁, hz₁⟩ := hloc p hp (dvd_mul_right p m')
    obtain ⟨z₂, hz₂⟩ := ih m' (by nlinarith [hp.two_le]) hm'1 hsf.of_mul_right fun q hq hqm' =>
      hloc q hq (hqm'.trans (dvd_mul_left m' p))
    obtain ⟨z, hzp, hzm'⟩ := int_crt_pair hcop z₁ z₂
    have hlift : ∀ {d w : ℤ}, d ∣ z - w → d ∣ w ^ 2 - a → d ∣ z ^ 2 - a := fun {d w} hzw hw => by
      rw [show z ^ 2 - a = (z - w) * (z + w) + (w ^ 2 - a) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hzw _) hw
    have hcopZ : IsCoprime (p : ℤ) (m' : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop.gcd_eq_one)
    exact ⟨z, by rw [Nat.cast_mul]; exact hcopZ.mul_dvd (hlift hzp hz₁) (hlift hzm' hz₂)⟩

private theorem fin_diff_sq_lt_of_squarefree {k : ℕ} (hk : 1 < k) (hsf : Squarefree k)
    (i j : Fin (Nat.sqrt k + 1)) : ((i.val : ℤ) - j.val) ^ 2 < (k : ℤ) := by
  have hlt : (Nat.sqrt k) ^ 2 < k :=
    lt_of_le_of_ne (by simpa [sq] using Nat.sqrt_le k) fun heq =>
      not_isSquare_of_squarefree_gt_one hk hsf ⟨Nat.sqrt k, by rw [← sq]; exact heq.symm⟩
  have h3 : ((Nat.sqrt k : ℤ) ^ 2) < (k : ℤ) := by exact_mod_cast hlt
  have h1 : -((Nat.sqrt k : ℤ)) ≤ (i.val : ℤ) - j.val ∧ (i.val : ℤ) - j.val ≤ (Nat.sqrt k : ℤ) := by
    omega
  nlinarith

private theorem int_dvd_of_zmod_eq {m : ℕ} {c : ℤ} {u₁ v₁ u₂ v₂ : ℕ}
    (h : (u₁ : ZMod m) - (c : ZMod m) * (v₁ : ZMod m) =
      (u₂ : ZMod m) - (c : ZMod m) * (v₂ : ZMod m)) :
    (m : ℤ) ∣ ((u₁ : ℤ) - u₂) - c * ((v₁ : ℤ) - v₂) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  linear_combination h

private theorem gauss_serret_pigeonhole {n a₀ : ℕ} (hn5 : 5 ≤ n) (hsf_n : Squarefree n)
    (ha_gt1 : 1 < a₀) (hsf_a₀ : Squarefree a₀) (hcop : Nat.Coprime n a₀) (lam mu : ℤ) :
    ∃ X Y W : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ W ≠ 0) ∧
      (a₀ : ℤ) ∣ X - lam * Y ∧ (n : ℤ) ∣ X - mu * W ∧
      X ^ 2 < (n * a₀ : ℤ) ∧ Y ^ 2 < (a₀ : ℤ) ∧ W ^ 2 < (n : ℤ) := by
  have hsf_prod : Squarefree (n * a₀) := (Nat.squarefree_mul hcop).mpr ⟨hsf_n, hsf_a₀⟩
  have : NeZero a₀ := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hcard_lt : Fintype.card (ZMod a₀ × ZMod n) <
      Fintype.card
        (Fin (Nat.sqrt (n * a₀) + 1) × Fin (Nat.sqrt a₀ + 1) × Fin (Nat.sqrt n + 1)) := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    refine lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) ?_
    have hmul := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_sqrt (n * a₀)) (Nat.lt_succ_sqrt a₀))
      (Nat.lt_succ_sqrt n)
    linarith [show (a₀ * n) ^ 2 = (n * a₀) * a₀ * n by ring,
      show ((Nat.sqrt (n * a₀) + 1) * ((Nat.sqrt a₀ + 1) * (Nat.sqrt n + 1))) ^ 2 =
        (Nat.sqrt (n * a₀) + 1) * (Nat.sqrt (n * a₀) + 1) *
          ((Nat.sqrt a₀ + 1) * (Nat.sqrt a₀ + 1)) * ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) by ring]
  let φ : Fin (Nat.sqrt (n * a₀) + 1) × Fin (Nat.sqrt a₀ + 1) × Fin (Nat.sqrt n + 1) →
      ZMod a₀ × ZMod n := fun p =>
    (((p.1.val : ZMod a₀) - (lam : ZMod a₀) * (p.2.1.val : ZMod a₀)),
      ((p.1.val : ZMod n) - (mu : ZMod n) * (p.2.2.val : ZMod n)))
  obtain ⟨p₁, p₂, hp_ne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  refine ⟨(p₁.1.val : ℤ) - p₂.1.val, (p₁.2.1.val : ℤ) - p₂.2.1.val,
    (p₁.2.2.val : ℤ) - p₂.2.2.val, ?_,
    int_dvd_of_zmod_eq (congrArg Prod.fst hφ_eq), int_dvd_of_zmod_eq (congrArg Prod.snd hφ_eq),
    by simpa [Nat.cast_mul] using fin_diff_sq_lt_of_squarefree (by nlinarith) hsf_prod p₁.1 p₂.1,
    fin_diff_sq_lt_of_squarefree ha_gt1 hsf_a₀ p₁.2.1 p₂.2.1,
    fin_diff_sq_lt_of_squarefree (by omega) hsf_n p₁.2.2 p₂.2.2⟩
  by_contra hall
  push Not at hall
  exact hp_ne (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

/-- Gauss–Serret–Brahmagupta pigeonhole solver for `X^2 + n * Y^2 = a₀ * W^2`. -/
theorem gauss_serret_brahmagupta_solve {n a₀ : ℕ} (hn5 : 5 ≤ n) (hsf_n : Squarefree n)
    (ha₀_pos : 1 ≤ a₀) (hsf_a₀ : Squarefree a₀) (hcop : Nat.Coprime n a₀)
    {lam mu : ℤ} (hlam : (a₀ : ℤ) ∣ lam ^ 2 + (n : ℤ))
    (hmu : (n : ℤ) ∣ mu ^ 2 - (a₀ : ℤ)) :
    ∃ X Y W : ℤ, W ≠ 0 ∧ X ^ 2 + (n : ℤ) * Y ^ 2 = (a₀ : ℤ) * W ^ 2 := by
  by_cases ha1 : a₀ = 1
  · exact ⟨1, 0, 1, one_ne_zero, by simp [ha1]⟩
  obtain ⟨X, Y, W, hXYZ_ne, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hX2, hY2, hW2⟩ :=
    gauss_serret_pigeonhole hn5 hsf_n (by omega) hsf_a₀ hcop lam mu
  obtain ⟨v₁, hv₁⟩ := hlam
  obtain ⟨v₂, hv₂⟩ := hmu
  have hL_a0 : (a₀ : ℤ) ∣ X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 :=
    ⟨u₁ * (X + lam * Y) + v₁ * Y ^ 2 - W ^ 2,
      by linear_combination (X + lam * Y) * hu₁ + Y ^ 2 * hv₁⟩
  have hL_n : (n : ℤ) ∣ X ^ 2 + (n : ℤ) * Y ^ 2 - (a₀ : ℤ) * W ^ 2 :=
    ⟨u₂ * (X + mu * W) + v₂ * W ^ 2 + Y ^ 2, by linear_combination (X + mu * W) * hu₂ + W ^ 2 * hv₂⟩
  have hcopZ : IsCoprime (n : ℤ) (a₀ : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop.gcd_eq_one)
  obtain ⟨k, hk⟩ := hcopZ.mul_dvd hL_n hL_a0
  have hk01 : k = 0 ∨ k = 1 := by
    have : (0 : ℤ) < (n : ℤ) * (a₀ : ℤ) := by positivity
    have : -1 < k := by nlinarith [sq_nonneg X, sq_nonneg Y]
    have : k < 2 := by nlinarith [sq_nonneg W]
    omega
  rcases hk01 with rfl | rfl
  · refine ⟨X, Y, W, fun hW0 => ?_, by linarith⟩
    subst hW0
    rcases hXYZ_ne with h | h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg Y]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg X]
    · exact h rfl
  · exact ⟨X * W + (n : ℤ) * Y, X - Y * W, W ^ 2 + (n : ℤ), by nlinarith [sq_nonneg W],
      by linear_combination (W ^ 2 + (n : ℤ)) * hk⟩

/-! ### 2. Fundamental imaginary quadratic order `QuadOrder n` -/

/-- Trace parameter `t ∈ {0, 1}` of the fundamental quadratic order for `-n`. -/
@[expose] def qT (n : ℕ) : ℤ := if n % 8 = 3 then 1 else 0

/-- Norm parameter `m₀` of the generator `ω` of `QuadOrder n`. -/
@[expose] def qM0 (n : ℕ) : ℤ := if n % 8 = 3 then ((n + 1) / 4 : ℕ) else (n : ℕ)

/-- Discriminant `t² - 4 m₀` of `QuadOrder n`. -/
@[expose] def qDisc (n : ℕ) : ℤ := qT n ^ 2 - 4 * qM0 n

/-- Case split for the trace, generator norm, and discriminant of `QuadOrder n`. -/
theorem qDisc_eq {n : ℕ}
    (_hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    (n % 8 = 3 → qT n = 1 ∧ 4 * qM0 n = (n : ℤ) + 1 ∧ qDisc n = -(n : ℤ)) ∧
      (n % 8 ≠ 3 → qT n = 0 ∧ qM0 n = (n : ℤ) ∧ qDisc n = -4 * (n : ℤ)) := by
  constructor
  · intro h3; simp only [qT, qM0, qDisc, h3, ↓reduceIte]; refine ⟨trivial, ?_, ?_⟩ <;> omega
  · intro hn3; simp only [qT, qM0, qDisc, hn3, ↓reduceIte]; exact ⟨trivial, trivial, by ring⟩

/-- Fundamental imaginary quadratic order `ℤ[ω]` (`ω² = qT n * ω - qM0 n`) represented computably
as pairs `(u, v) : ℤ × ℤ` standing for `u + v * ω`. -/
@[ext]
structure QuadOrder (n : ℕ) where
  /-- Rational integer coordinate `u` in `u + v * ω`. -/
  u : ℤ
  /-- Coefficient `v` of `ω` in `u + v * ω`. -/
  v : ℤ
  deriving DecidableEq

/-- Zero element of `QuadOrder n`. -/
instance instZeroQuadOrder (n : ℕ) : Zero (QuadOrder n) := ⟨⟨0, 0⟩⟩
/-- Multiplicative identity of `QuadOrder n`. -/
instance instOneQuadOrder (n : ℕ) : One (QuadOrder n) := ⟨⟨1, 0⟩⟩
/-- Addition on `QuadOrder n`. -/
instance instAddQuadOrder (n : ℕ) : Add (QuadOrder n) :=
  ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
/-- Negation on `QuadOrder n`. -/
instance instNegQuadOrder (n : ℕ) : Neg (QuadOrder n) :=
  ⟨fun x => ⟨-x.u, -x.v⟩⟩
/-- Subtraction on `QuadOrder n`. -/
instance instSubQuadOrder (n : ℕ) : Sub (QuadOrder n) :=
  ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
/-- Multiplication on `QuadOrder n` using `ω² = qT n * ω - qM0 n`. -/
instance instMulQuadOrder (n : ℕ) : Mul (QuadOrder n) :=
  ⟨fun x y => ⟨x.u * y.u - qM0 n * x.v * y.v, x.u * y.v + x.v * y.u + qT n * x.v * y.v⟩⟩

/-- First coordinate of `0 : QuadOrder n`. -/
theorem qo_zero_u {n : ℕ} : (0 : QuadOrder n).u = 0 := rfl
/-- Second coordinate of `0 : QuadOrder n`. -/
theorem qo_zero_v {n : ℕ} : (0 : QuadOrder n).v = 0 := rfl
/-- First coordinate of `1 : QuadOrder n`. -/
theorem qo_one_u {n : ℕ} : (1 : QuadOrder n).u = 1 := rfl
/-- Second coordinate of `1 : QuadOrder n`. -/
theorem qo_one_v {n : ℕ} : (1 : QuadOrder n).v = 0 := rfl
/-- First coordinate of `x + y` in `QuadOrder n`. -/
theorem qo_add_u {n : ℕ} (x y : QuadOrder n) : (x + y).u = x.u + y.u := rfl
/-- Second coordinate of `x + y` in `QuadOrder n`. -/
theorem qo_add_v {n : ℕ} (x y : QuadOrder n) : (x + y).v = x.v + y.v := rfl
/-- First coordinate of `-x` in `QuadOrder n`. -/
theorem qo_neg_u {n : ℕ} (x : QuadOrder n) : (-x).u = -x.u := rfl
/-- Second coordinate of `-x` in `QuadOrder n`. -/
theorem qo_neg_v {n : ℕ} (x : QuadOrder n) : (-x).v = -x.v := rfl
/-- First coordinate of `x - y` in `QuadOrder n`. -/
theorem qo_sub_u {n : ℕ} (x y : QuadOrder n) : (x - y).u = x.u - y.u := rfl
/-- Second coordinate of `x - y` in `QuadOrder n`. -/
theorem qo_sub_v {n : ℕ} (x y : QuadOrder n) : (x - y).v = x.v - y.v := rfl
/-- First coordinate of `x * y` in `QuadOrder n`. -/
theorem qo_mul_u {n : ℕ} (x y : QuadOrder n) :
    (x * y).u = x.u * y.u - qM0 n * x.v * y.v := rfl
/-- Second coordinate of `x * y` in `QuadOrder n`. -/
theorem qo_mul_v {n : ℕ} (x y : QuadOrder n) :
    (x * y).v = x.u * y.v + x.v * y.u + qT n * x.v * y.v := rfl

/-- Commutative ring structure on `QuadOrder n`. -/
instance instCommRingQuadOrder (n : ℕ) : CommRing (QuadOrder n) where
  add_assoc x y z := by ext <;> simp only [qo_add_u, qo_add_v] <;> ring
  zero_add x := by ext <;> simp only [qo_add_u, qo_add_v, qo_zero_u, qo_zero_v] <;> ring
  add_zero x := by ext <;> simp only [qo_add_u, qo_add_v, qo_zero_u, qo_zero_v] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg x y := by
    ext <;> simp only [qo_sub_u, qo_sub_v, qo_add_u, qo_add_v, qo_neg_u, qo_neg_v] <;> ring
  neg_add_cancel x := by
    ext <;> simp only [qo_add_u, qo_add_v, qo_neg_u, qo_neg_v, qo_zero_u, qo_zero_v] <;> ring
  add_comm x y := by ext <;> simp only [qo_add_u, qo_add_v] <;> ring
  mul_assoc x y z := by ext <;> simp only [qo_mul_u, qo_mul_v] <;> ring
  one_mul x := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_one_u, qo_one_v] <;> ring
  mul_one x := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_one_u, qo_one_v] <;> ring
  mul_comm x y := by ext <;> simp only [qo_mul_u, qo_mul_v] <;> ring
  left_distrib x y z := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_add_u, qo_add_v] <;> ring
  right_distrib x y z := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_add_u, qo_add_v] <;> ring
  zero_mul x := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_zero_u, qo_zero_v] <;> ring
  mul_zero x := by ext <;> simp only [qo_mul_u, qo_mul_v, qo_zero_u, qo_zero_v] <;> ring

/-- Galois conjugation `u + v ω ↦ (u + t v) - v ω` on `QuadOrder n`. -/
@[expose] def qConj {n : ℕ} (x : QuadOrder n) : QuadOrder n :=
  ⟨x.u + qT n * x.v, -x.v⟩

/-- Galois conjugation as a ring endomorphism of `QuadOrder n`. -/
@[expose] def qConjHom (n : ℕ) : QuadOrder n →+* QuadOrder n where
  toFun := qConj
  map_one' := by ext <;> simp [qConj, qo_one_u, qo_one_v]
  map_mul' x y := by
    ext
    · change (x.u * y.u - qM0 n * x.v * y.v) + qT n * (x.u * y.v + x.v * y.u + qT n * x.v * y.v) =
        (x.u + qT n * x.v) * (y.u + qT n * y.v) - qM0 n * (-x.v) * (-y.v); ring
    · change -(x.u * y.v + x.v * y.u + qT n * x.v * y.v) =
        (x.u + qT n * x.v) * (-y.v) + (-x.v) * (y.u + qT n * y.v) + qT n * (-x.v) * (-y.v); ring
  map_zero' := by ext <;> simp [qConj, qo_zero_u, qo_zero_v]
  map_add' x y := by
    ext
    · change (x.u + y.u) + qT n * (x.v + y.v) = (x.u + qT n * x.v) + (y.u + qT n * y.v); ring
    · change -(x.v + y.v) = -x.v + -y.v; ring

/-- Conjugation is an involution on `QuadOrder n`. -/
theorem qConj_qConj {n : ℕ} (x : QuadOrder n) : qConj (qConj x) = x := by
  ext <;> dsimp only [qConj] <;> ring

/-- `QuadOrder n` is nontrivial. -/
instance instNontrivialQuadOrder (n : ℕ) : Nontrivial (QuadOrder n) :=
  ⟨⟨0, 1, fun h => Int.zero_ne_one (by simpa [qo_zero_u, qo_one_u] using congrArg QuadOrder.u h)⟩⟩

/-- Conjugation fixes `0`. -/
theorem qConj_zero {n : ℕ} : qConj (0 : QuadOrder n) = 0 := by
  ext <;> simp [qConj, qo_zero_u, qo_zero_v]

/-- Integer norm `N(u + v ω) = u² + t u v + m₀ v²`. -/
@[expose] def qNormZ {n : ℕ} (x : QuadOrder n) : ℤ :=
  x.u ^ 2 + qT n * x.u * x.v + qM0 n * x.v ^ 2

/-- The norm of `0` is `0`. -/
theorem qNormZ_zero {n : ℕ} : qNormZ (0 : QuadOrder n) = 0 := by
  simp [qNormZ, qo_zero_u, qo_zero_v]

/-- Multiplicativity of the integer norm `qNormZ`. -/
theorem qNormZ_mul {n : ℕ} (x y : QuadOrder n) :
    qNormZ (x * y) = qNormZ x * qNormZ y := by
  simp only [qNormZ, qo_mul_u, qo_mul_v]; ring

/-- Product of an element with its conjugate equals its scalar norm. -/
theorem mul_qConj_eq {n : ℕ} (x : QuadOrder n) : x * qConj x = ⟨qNormZ x, 0⟩ := by
  ext <;> simp only [qConj, qNormZ, qo_mul_u, qo_mul_v] <;> ring

/-- Completing the square for `4 * qNormZ x`. -/
theorem four_mul_qNormZ {n : ℕ} (x : QuadOrder n) :
    4 * qNormZ x = (2 * x.u + qT n * x.v) ^ 2 - qDisc n * x.v ^ 2 := by
  unfold qNormZ qDisc; ring

/-- Positivity of `qNormZ` on nonzero elements when `qDisc n < 0`. -/
theorem qNormZ_pos {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {x : QuadOrder n} (hx : x ≠ 0) : 0 < qNormZ x := by
  have hDneg : qDisc n < 0 := by
    obtain ⟨h3, hn3⟩ := qDisc_eq hmod
    by_cases h : n % 8 = 3 <;> [rw [(h3 h).2.2]; rw [(hn3 h).2.2]] <;> omega
  have h4 := four_mul_qNormZ x
  by_cases hv : x.v = 0
  · have hu : x.u ≠ 0 := fun hu0 => hx (QuadOrder.ext hu0 hv)
    rw [hv] at h4
    nlinarith [sq_pos_of_ne_zero hu]
  · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg (2 * x.u + qT n * x.v)]

/-- Nonnegativity of `qNormZ` on `QuadOrder n`. -/
theorem qNormZ_nonneg {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (x : QuadOrder n) :
    0 ≤ qNormZ x := by
  by_cases hx : x = 0
  · exact hx ▸ qNormZ_zero.ge
  · exact (qNormZ_pos hn5 hmod hx).le

/-- `QuadOrder n` has no zero divisors. -/
theorem quadOrder_mul_eq_zero {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {x y : QuadOrder n} (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra h
  push Not at h
  have h0 : qNormZ x * qNormZ y = 0 := by rw [← qNormZ_mul, hxy, qNormZ_zero]
  nlinarith [qNormZ_pos hn5 hmod h.1, qNormZ_pos hn5 hmod h.2]

private theorem quadOrder_mul_ne_zero {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {x y : QuadOrder n} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 :=
  fun h => (quadOrder_mul_eq_zero hn5 hmod h).elim hx hy

/-- Embedding of `ℤ` as scalar elements `⟨c, 0⟩` of `QuadOrder n`. -/
@[expose] def qScalar {n : ℕ} (c : ℤ) : QuadOrder n := ⟨c, 0⟩

private theorem qScalar_eq_zero_iff {n : ℕ} {c : ℤ} :
    (qScalar c : QuadOrder n) = 0 ↔ c = 0 :=
  ⟨fun h => congrArg QuadOrder.u h, fun h => by subst h; rfl⟩

private theorem qConj_qScalar {n : ℕ} (c : ℤ) :
    qConj (qScalar (n := n) c) = qScalar c := by
  ext <;> simp [qConj, qScalar]

/-- Scalar multiplication formula in `QuadOrder n`. -/
theorem qScalar_mul {n : ℕ} (c : ℤ) (x : QuadOrder n) :
    qScalar c * x = ⟨c * x.u, c * x.v⟩ := by
  ext <;> simp [qScalar, qo_mul_u, qo_mul_v]

/-- Product of two integer scalars in `QuadOrder n`. -/
theorem qScalar_mul_qScalar {n : ℕ} (a b : ℤ) :
    qScalar (n := n) a * qScalar b = qScalar (a * b) := by
  rw [qScalar_mul]; ext <;> simp [qScalar]

/-- Ideal four-way rearrangement `(A * B) * (C * D) = (A * C) * (B * D)`. -/
theorem ideal_mul_rearr4 {R : Type*} [CommRing R] (A B C D : Ideal R) :
    (A * B) * (C * D) = (A * C) * (B * D) := by
  rw [mul_assoc, ← mul_assoc B, mul_comm B C, mul_assoc, ← mul_assoc]

/-! ### 3. Primitive ideals, Hermite normal form, and invertibility -/

/-- Primitive ideal `⟨a, r + ω⟩` of `QuadOrder n`. -/
@[expose] def primIdeal (n : ℕ) (a : ℕ) (r : ℤ) : Ideal (QuadOrder n) :=
  Ideal.span ({qScalar (a : ℤ), ⟨r, 1⟩} : Set (QuadOrder n))

/-- A primitive ideal with `a ≥ 1` is nonzero. -/
theorem primIdeal_ne_bot {n a : ℕ} {r : ℤ} (ha : 1 ≤ a) : primIdeal n a r ≠ ⊥ := fun h0 =>
  qScalar_eq_zero_iff.not.mpr (by omega : (a : ℤ) ≠ 0)
    (Ideal.mem_bot.mp (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert _ _)))

/-- Quotient ideal `{y | c * y ∈ J}` by a scalar `c : ℤ`. -/
@[expose] def idealDivScalar {n : ℕ} (c : ℤ) (J : Ideal (QuadOrder n)) : Ideal (QuadOrder n) where
  carrier := {y | qScalar c * y ∈ J}
  add_mem' {a b} ha hb := by
    change qScalar c * (a + b) ∈ J; rw [mul_add]; exact J.add_mem ha hb
  zero_mem' := by change qScalar c * 0 ∈ J; rw [mul_zero]; exact J.zero_mem
  smul_mem' w {y} hy := by
    change qScalar c * (w * y) ∈ J
    rw [show qScalar c * (w * y) = w * (qScalar c * y) by ring]
    exact J.mul_mem_left w hy

/-- Conjugate ideal `I.map (qConjHom n)`. -/
@[expose] def conjIdeal {n : ℕ} (I : Ideal (QuadOrder n)) : Ideal (QuadOrder n) :=
  I.map (qConjHom n)

private theorem conjIdeal_mul {n : ℕ} (I J : Ideal (QuadOrder n)) :
    conjIdeal (I * J) = conjIdeal I * conjIdeal J := Ideal.map_mul _ _ _

private theorem conjIdeal_span_singleton {n : ℕ} (α : QuadOrder n) :
    conjIdeal (Ideal.span ({α} : Set (QuadOrder n))) =
      Ideal.span ({qConj α} : Set (QuadOrder n)) := by
  unfold conjIdeal
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private theorem span_qScalar_mul_nat {n a b : ℕ} :
    Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)) *
        Ideal.span ({qScalar (b : ℤ)} : Set (QuadOrder n)) =
      Ideal.span ({qScalar ((a * b : ℕ) : ℤ)} : Set (QuadOrder n)) := by
  rw [Ideal.span_singleton_mul_span_singleton, qScalar_mul_qScalar, Nat.cast_mul]

private theorem span_qScalar_ne_bot {n a : ℕ} (ha : 1 ≤ a) :
    Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)) ≠ ⊥ := fun h =>
  qScalar_eq_zero_iff.not.mpr (by omega : (a : ℤ) ≠ 0)
    (Ideal.mem_bot.mp (h ▸ Ideal.subset_span rfl))

/-- Ideal conjugation is an involution. -/
theorem conjIdeal_conjIdeal {n : ℕ} (I : Ideal (QuadOrder n)) :
    conjIdeal (conjIdeal I) = I := by
  unfold conjIdeal
  rw [Ideal.map_map, show (qConjHom n).comp (qConjHom n) = RingHom.id _ from
    RingHom.ext qConj_qConj, Ideal.map_id]

/-- Norm-ideal identity for a principal ideal: `span {γ} * conjIdeal (span {γ}) = span {N(γ)}`. -/
theorem span_singleton_mul_conjIdeal_eq_norm {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (γ : QuadOrder n) :
    Ideal.span ({γ} : Set (QuadOrder n)) * conjIdeal (Ideal.span ({γ} : Set (QuadOrder n))) =
      Ideal.span ({qScalar ((qNormZ γ).toNat : ℤ)} : Set (QuadOrder n)) := by
  rw [conjIdeal_span_singleton, Ideal.span_singleton_mul_span_singleton, mul_qConj_eq]
  congr 2
  ext <;> simp [qScalar, Int.toNat_of_nonneg (qNormZ_nonneg hn5 hmod γ)]

private theorem scale_primIdeal_eq_span {n s a : ℕ} {r : ℤ} :
    Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r =
      Ideal.span ({qScalar ((s * a : ℕ) : ℤ), ⟨(s : ℤ) * r, (s : ℤ)⟩} : Set (QuadOrder n)) := by
  unfold primIdeal
  rw [Ideal.span_mul_span, Set.singleton_mul, Set.image_pair, qScalar_mul_qScalar,
    qScalar_mul, Nat.cast_mul, mul_one]

private theorem quadOrder_eq_hnf_comb {n s a : ℕ} {r kv ku : ℤ} {x : QuadOrder n}
    (hkv : x.v = (s : ℤ) * kv) (hku : x.u - r * x.v = ((s * a : ℕ) : ℤ) * ku) :
    x = qScalar ku * qScalar ((s * a : ℕ) : ℤ) + qScalar kv * ⟨(s : ℤ) * r, (s : ℤ)⟩ := by
  ext <;> rw [qScalar_mul, qScalar_mul]
  · change x.u = ku * ((s * a : ℕ) : ℤ) + kv * ((s : ℤ) * r); rw [hkv] at hku; linarith
  · change x.v = ku * 0 + kv * (s : ℤ); linarith

private theorem qOrder_mul_sub_r {n : ℕ} (x y : QuadOrder n) (r : ℤ) :
    (x * y).u - r * (x * y).v =
      (x.u - r * x.v) * (y.u - r * y.v) - (r ^ 2 + qT n * r + qM0 n) * x.v * y.v := by
  rw [qo_mul_u, qo_mul_v]
  ring

/-- Membership criterion for a scaled primitive ideal `span {s} * primIdeal n a r`. -/
theorem mem_scale_primIdeal_iff {n s a : ℕ} {r : ℤ}
    (hdiv : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) (x : QuadOrder n) :
    x ∈ Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r ↔
      (s : ℤ) ∣ x.v ∧ ((s * a : ℕ) : ℤ) ∣ x.u - r * x.v := by
  rw [scale_primIdeal_eq_span]
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact ⟨dvd_zero _, by simp [qScalar]⟩
      · exact ⟨dvd_rfl, by simp [mul_comm]⟩
    · exact ⟨by simp [qo_zero_v], by simp [qo_zero_u, qo_zero_v]⟩
    · intro y z _ _ hy hz
      refine ⟨dvd_add hy.1 hz.1, ?_⟩
      rw [qo_add_u, qo_add_v,
        show y.u + z.u - r * (y.v + z.v) = (y.u - r * y.v) + (z.u - r * z.v) by ring]
      exact dvd_add hy.2 hz.2
    · intro w y _ hy
      rcases hy.1 with ⟨kv, hkv⟩
      rcases hdiv with ⟨c, hc⟩
      have hsu : (s : ℤ) ∣ y.u - r * y.v :=
        (show (s : ℤ) ∣ ((s * a : ℕ) : ℤ) by rw [Nat.cast_mul]; exact dvd_mul_right _ _).trans hy.2
      refine ⟨?_, ?_⟩
      · rw [smul_eq_mul, qo_mul_v, show w.u * y.v + w.v * y.u + qT n * w.v * y.v =
            (w.u + (r + qT n) * w.v) * y.v + w.v * (y.u - r * y.v) by ring]
        exact dvd_add (dvd_mul_of_dvd_right ⟨kv, hkv⟩ _) (dvd_mul_of_dvd_right hsu _)
      · rw [smul_eq_mul, qOrder_mul_sub_r]
        exact dvd_sub (dvd_mul_of_dvd_right hy.2 _)
          ⟨c * w.v * kv, by rw [hc, hkv, Nat.cast_mul]; ring⟩
  · rintro ⟨⟨kv, hkv⟩, ⟨ku, hku⟩⟩
    rw [quadOrder_eq_hnf_comb hkv hku]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Membership criterion for `primIdeal n a r` when `a ∣ r² + t r + m₀`. -/
theorem mem_primIdeal_iff {n a : ℕ} {r : ℤ}
    (hdiv : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) (x : QuadOrder n) :
    x ∈ primIdeal n a r ↔ (a : ℤ) ∣ x.u - r * x.v := by
  have h := mem_scale_primIdeal_iff (s := 1) hdiv x
  rw [show qScalar (n := n) ((1 : ℕ) : ℤ) = 1 from rfl, Ideal.span_singleton_one,
    Ideal.top_mul] at h
  simpa using h

private theorem exists_min_pos_dvd {P : ℤ → Prop}
    (hsub : ∀ x y q : ℤ, P x → P y → P (x - q * y))
    (hex : ∃ k : ℕ, 1 ≤ k ∧ P k) :
    ∃ d : ℕ, 1 ≤ d ∧ P d ∧ ∀ x : ℤ, P x → (d : ℤ) ∣ x := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun x hx => ?_⟩
  set d := Nat.find hex
  have hd : 1 ≤ d := (Nat.find_spec hex).1
  refine Int.dvd_of_emod_eq_zero (by_contra fun hne => ?_)
  have hnn : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hlt : x % d < d := Int.emod_lt_of_pos x (by omega)
  have hmod : P (x % d) := by
    convert hsub x d (x / d) hx (Nat.find_spec hex).2 using 1
    linarith [Int.mul_ediv_add_emod x d]
  exact Nat.find_min hex (by omega : (x % d).toNat < d)
    ⟨by omega, by rwa [Int.toNat_of_nonneg hnn]⟩

private theorem hnf_min_v {n : ℕ} {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ (s : ℕ) (β : QuadOrder n), 1 ≤ s ∧ β ∈ I ∧ β.v = (s : ℤ) ∧
      (∀ x ∈ I, (s : ℤ) ∣ x.v) ∧ (∀ u : ℤ, (⟨u, 0⟩ : QuadOrder n) ∈ I → (s : ℤ) ∣ u) := by
  have hpos : ∀ {z : QuadOrder n}, z ∈ I → z.v ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ ∃ x ∈ I, x.v = k :=
    fun {z} hzI hzv => by
      by_cases h : 0 < z.v
      · exact ⟨z.v.toNat, by omega, z, hzI, by omega⟩
      · exact ⟨(-z.v).toNat, by omega, -z, I.neg_mem hzI, by rw [qo_neg_v]; omega⟩
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ x ∈ I, x.v = (k : ℤ) := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    by_cases hv : x.v = 0
    · refine hpos (I.mul_mem_left ⟨0, 1⟩ hxI) ?_
      simp only [qo_mul_v, hv, mul_zero, one_mul, zero_add, add_zero]
      exact fun hu0 => hx0 (QuadOrder.ext hu0 hv)
    · exact hpos hxI hv
  obtain ⟨s, hs1, ⟨β, hβI, hβv⟩, hdvd⟩ := exists_min_pos_dvd (P := fun k => ∃ x ∈ I, x.v = k)
    (fun _ _ q ⟨x, hxI, hxv⟩ ⟨y, hyI, hyv⟩ =>
      ⟨x - qScalar q * y, I.sub_mem hxI (I.mul_mem_left _ hyI), by
        rw [qo_sub_v, qScalar_mul, hxv, hyv]⟩)
    hex
  refine ⟨s, β, hs1, hβI, hβv, fun x hxI => hdvd x.v ⟨x, hxI, rfl⟩, fun u huI => ?_⟩
  exact hdvd u ⟨⟨0, 1⟩ * ⟨u, 0⟩, I.mul_mem_left _ huI, by simp [qo_mul_v]⟩

private theorem hnf_min_a {n s : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} {β : QuadOrder n} (hs1 : 1 ≤ s) (hβI : β ∈ I) (hβv : β.v = (s : ℤ))
    (hs_dvd_u0 : ∀ u : ℤ, (⟨u, 0⟩ : QuadOrder n) ∈ I → (s : ℤ) ∣ u) :
    ∃ a : ℕ, 1 ≤ a ∧ (qScalar ((s * a : ℕ) : ℤ) : QuadOrder n) ∈ I ∧
      ∀ u : ℤ, (⟨u, 0⟩ : QuadOrder n) ∈ I → ((s * a : ℕ) : ℤ) ∣ u := by
  have hex : ∃ a : ℕ, 1 ≤ a ∧ (qScalar ((s : ℤ) * a) : QuadOrder n) ∈ I := by
    have hβ0 : β ≠ 0 := fun h0 => by rw [h0, qo_zero_v] at hβv; omega
    have hN_mem : (⟨qNormZ β, 0⟩ : QuadOrder n) ∈ I := mul_qConj_eq β ▸ I.mul_mem_right _ hβI
    obtain ⟨aZ, haZ⟩ := hs_dvd_u0 (qNormZ β) hN_mem
    have ha_pos : 0 < aZ := by nlinarith [qNormZ_pos hn5 hmod hβ0]
    exact ⟨aZ.toNat, by omega,
      by simpa [qScalar, Int.toNat_of_nonneg ha_pos.le, ← haZ] using hN_mem⟩
  obtain ⟨a, ha1, haI, hdvd⟩ := exists_min_pos_dvd
    (P := fun k => (qScalar ((s : ℤ) * k) : QuadOrder n) ∈ I)
    (fun x y q hx hy => by
      have heq : qScalar (n := n) ((s : ℤ) * (x - q * y)) =
          qScalar ((s : ℤ) * x) - qScalar q * qScalar ((s : ℤ) * y) := by
        rw [qScalar_mul_qScalar]
        ext <;> simp only [qScalar, qo_sub_u, qo_sub_v] <;> ring
      exact heq ▸ I.sub_mem hx (I.mul_mem_left _ hy))
    hex
  refine ⟨a, ha1, by simpa [Nat.cast_mul] using haI, fun u huI => ?_⟩
  obtain ⟨k, rfl⟩ := hs_dvd_u0 u huI
  rw [Nat.cast_mul]
  exact mul_dvd_mul_left (s : ℤ) (hdvd k huI)

/-- Every nonzero ideal `I` of `QuadOrder n` has a Hermite normal form
`I = span {s} * primIdeal n a r` (`1 ≤ s`, `1 ≤ a`, `0 ≤ r < a`, `a ∣ r^2 + t r + m₀`). -/
theorem exists_hnf_of_ne_bot {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ (s a : ℕ) (r : ℤ), 1 ≤ s ∧ 1 ≤ a ∧ 0 ≤ r ∧ r < (a : ℤ) ∧
      (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n ∧
      I = Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r := by
  obtain ⟨s, β, hs1, hβI, hβv, hs_dvd_v, hs_dvd_u0⟩ := hnf_min_v hI
  obtain ⟨r₀, hr₀⟩ : (s : ℤ) ∣ β.u := by
    have hγv : ((⟨0, 1⟩ : QuadOrder n) * β).v = β.u + qT n * (s : ℤ) := by
      rw [qo_mul_v, hβv]; ring
    exact (dvd_add_left (dvd_mul_left (s : ℤ) (qT n))).mp (hγv ▸ hs_dvd_v _ (I.mul_mem_left _ hβI))
  obtain ⟨a, ha1, haI, hsa_dvd⟩ := hnf_min_a hn5 hmod hs1 hβI hβv hs_dvd_u0
  let r : ℤ := r₀ % (a : ℤ)
  have hsr_mem : (⟨(s : ℤ) * r, (s : ℤ)⟩ : QuadOrder n) ∈ I := by
    have heq : (⟨(s : ℤ) * r, (s : ℤ)⟩ : QuadOrder n) =
        β - qScalar (r₀ / (a : ℤ)) * qScalar ((s * a : ℕ) : ℤ) := by
      ext <;> simp only [qo_sub_u, qo_sub_v, qo_mul_u, qo_mul_v, qScalar]
      · rw [hr₀, Nat.cast_mul]
        nlinarith [Int.mul_ediv_add_emod r₀ (a : ℤ)]
      · linarith
    exact heq ▸ I.sub_mem hβI (I.mul_mem_left _ haI)
  have ha_dvd_poly : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n := by
    have hδ_eq : qConj ⟨r, 1⟩ * (⟨(s : ℤ) * r, (s : ℤ)⟩ : QuadOrder n) =
        ⟨(s : ℤ) * (r ^ 2 + qT n * r + qM0 n), 0⟩ := by
      ext <;> simp only [qConj, qo_mul_u, qo_mul_v] <;> ring
    have hd := hsa_dvd _ (hδ_eq ▸ I.mul_mem_left _ hsr_mem)
    rw [Nat.cast_mul] at hd
    exact (mul_dvd_mul_iff_left (by omega : (s : ℤ) ≠ 0)).mp hd
  refine ⟨s, a, r, hs1, ha1, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
    ha_dvd_poly, ?_⟩
  ext x
  rw [mem_scale_primIdeal_iff ha_dvd_poly]
  refine ⟨fun hxI => ?_, fun ⟨⟨kv, hkv⟩, ⟨ku, hku⟩⟩ =>
    quadOrder_eq_hnf_comb hkv hku ▸ I.add_mem (I.mul_mem_left _ haI) (I.mul_mem_left _ hsr_mem)⟩
  obtain ⟨kv, hkv⟩ := hs_dvd_v x hxI
  have hz_eq : x - qScalar kv * ⟨(s : ℤ) * r, (s : ℤ)⟩ = ⟨x.u - r * x.v, 0⟩ := by
    ext <;> simp only [qo_sub_u, qo_sub_v, qScalar_mul, hkv] <;> ring
  exact ⟨⟨kv, hkv⟩, hsa_dvd _ (hz_eq ▸ I.sub_mem hxI (I.mul_mem_left _ hsr_mem))⟩

private theorem primIdeal_triple_gcd_one {n a : ℕ} {r c : ℤ} (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (hc : r ^ 2 + qT n * r + qM0 n = (a : ℤ) * c) :
    Int.gcd (a : ℤ) (Int.gcd (2 * r + qT n) c) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : (p : ℤ) ∣ (a : ℤ) := Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
  have hpb : (p : ℤ) ∣ 2 * r + qT n :=
    Int.natCast_dvd.mpr ((hpd.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _))
  have hpc : (p : ℤ) ∣ c :=
    Int.natCast_dvd.mpr ((hpd.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _))
  have hp2_D : ((p * p : ℕ) : ℤ) ∣ qDisc n := by
    rw [show qDisc n = (2 * r + qT n) ^ 2 - 4 * (a : ℤ) * c by
        unfold qDisc
        linear_combination -4 * hc,
      Nat.cast_mul]
    exact dvd_sub (sq (2 * r + qT n) ▸ mul_dvd_mul hpb hpb)
      (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul hpa hpc) 4)
  obtain ⟨h3, hn3⟩ := qDisc_eq hmod
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hn8 : n % 8 = 3
    · rw [(h3 hn8).1] at hpb; omega
    · have hmod4 : (r ^ 2 + (n : ℤ)) % 4 = 0 := Int.emod_eq_zero_of_dvd (by
        rw [(hn3 hn8).1, (hn3 hn8).2.1, zero_mul, add_zero] at hc
        exact hc ▸ mul_dvd_mul hpa hpc)
      have hsq : r ^ 2 % 4 = (r % 4) ^ 2 % 4 := by rw [sq, Int.mul_emod, ← sq]
      rcases (by omega : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3) with hr | hr | hr | hr <;>
        (rw [Int.add_emod, hsq, hr] at hmod4; omega)
  · have h2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2))
    refine hp.not_isUnit (hsf p ?_)
    by_cases hn8 : n % 8 = 3
    · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp ((h3 hn8).2.2 ▸ hp2_D))
    · refine ((h2.mul_left h2).mul_right (h2.mul_left h2)).dvd_of_dvd_mul_left
        (Int.natCast_dvd_natCast.mp (dvd_neg.mp ?_))
      rwa [(hn3 hn8).2.2, show -4 * (n : ℤ) = -((4 * n : ℕ) : ℤ) by push_cast; ring] at hp2_D

private theorem conjIdeal_primIdeal_eq {n a : ℕ} {r : ℤ} :
    conjIdeal (primIdeal n a r) =
      Ideal.span ({qScalar (a : ℤ), qConj ⟨r, 1⟩} : Set (QuadOrder n)) := by
  unfold conjIdeal primIdeal
  rw [Ideal.map_span, Set.image_pair]
  exact congrArg (fun z => Ideal.span ({z, qConj ⟨r, 1⟩} : Set (QuadOrder n))) (qConj_qScalar a)

private theorem qScalar_mul_gcd_mem {n : ℕ} {J : Ideal (QuadOrder n)} {a b c : ℤ}
    (hb : qScalar (a * b) ∈ J) (hc : qScalar (a * c) ∈ J) :
    qScalar (a * (Int.gcd b c : ℤ)) ∈ J := by
  have heq : (qScalar (a * (Int.gcd b c : ℤ)) : QuadOrder n) =
      qScalar (Int.gcdA b c) * qScalar (a * b) + qScalar (Int.gcdB b c) * qScalar (a * c) := by
    rw [qScalar_mul_qScalar, qScalar_mul_qScalar]
    ext
    · change a * (Int.gcd b c : ℤ) = Int.gcdA b c * (a * b) + Int.gcdB b c * (a * c)
      linear_combination a * Int.gcd_eq_gcd_ab b c
    · rfl
  exact heq ▸ J.add_mem (J.mul_mem_left _ hb) (J.mul_mem_left _ hc)

private theorem primIdeal_mul_conjIdeal_ge {n a : ℕ} {r c : ℤ}
    (hc : r ^ 2 + qT n * r + qM0 n = (a : ℤ) * c)
    (hgcd1 : Int.gcd (a : ℤ) (Int.gcd (2 * r + qT n) c) = 1) :
    Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)) ≤
      Ideal.span (({qScalar (a : ℤ), ⟨r, 1⟩} : Set (QuadOrder n)) *
        ({qScalar (a : ℤ), qConj ⟨r, 1⟩} : Set (QuadOrder n))) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  let J := Ideal.span (({qScalar (a : ℤ), ⟨r, 1⟩} : Set (QuadOrder n)) *
    ({qScalar (a : ℤ), qConj ⟨r, 1⟩} : Set (QuadOrder n)))
  have ha2 : qScalar ((a : ℤ) * (a : ℤ)) ∈ J :=
    (qScalar_mul_qScalar (n := n) _ _).symm ▸ Ideal.subset_span ⟨_, Or.inl rfl, _, Or.inl rfl, rfl⟩
  have hac : qScalar ((a : ℤ) * c) ∈ J := by
    have : qScalar ((a : ℤ) * c) = (⟨r, 1⟩ : QuadOrder n) * qConj ⟨r, 1⟩ := by
      rw [mul_qConj_eq]
      ext <;> simp [qScalar, qNormZ, hc]
    exact this ▸ Ideal.subset_span ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩
  have hab : qScalar ((a : ℤ) * (2 * r + qT n)) ∈ J := by
    have hsum : (qScalar ((a : ℤ) * (2 * r + qT n)) : QuadOrder n) =
        qScalar (a : ℤ) * ⟨r, 1⟩ + qScalar (a : ℤ) * qConj ⟨r, 1⟩ := by
      rw [qScalar_mul, qScalar_mul]
      ext <;> simp only [qScalar, qConj, qo_add_u, qo_add_v] <;> ring
    exact hsum ▸ J.add_mem
      (Ideal.subset_span ⟨⟨r, 1⟩, Or.inr rfl, qScalar (a : ℤ), Or.inl rfl, mul_comm _ _⟩)
      (Ideal.subset_span ⟨qScalar (a : ℤ), Or.inl rfl, qConj ⟨r, 1⟩, Or.inr rfl, rfl⟩)
  change qScalar (a : ℤ) ∈ J
  simpa only [hgcd1, Nat.cast_one, mul_one] using
    qScalar_mul_gcd_mem ha2 (qScalar_mul_gcd_mem hab hac)

/-- Fundamental invertibility of every primitive ideal:
`primIdeal n a r * conjIdeal (primIdeal n a r) = span {a}`. -/
theorem primIdeal_mul_conjIdeal {n a : ℕ} {r : ℤ} (_hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (_ha : 1 ≤ a)
    (hdiv : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) :
    primIdeal n a r * conjIdeal (primIdeal n a r) =
      Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)) := by
  obtain ⟨c, hc⟩ := hdiv
  rw [conjIdeal_primIdeal_eq, primIdeal, Ideal.span_mul_span]
  refine le_antisymm ?_ (primIdeal_mul_conjIdeal_ge hc (primIdeal_triple_gcd_one hsf hmod hc))
  rw [Ideal.span_le]
  rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
  change x₁ * x₂ ∈ Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n))
  rw [Ideal.mem_span_singleton]
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
  · exact ⟨qScalar (a : ℤ), rfl⟩
  · exact ⟨qConj ⟨r, 1⟩, rfl⟩
  · exact ⟨⟨r, 1⟩, mul_comm _ _⟩
  · exact ⟨qScalar c, by rw [mul_qConj_eq, qScalar_mul_qScalar]; ext <;> simp [qScalar, qNormZ, hc]⟩

private theorem ideal_mul_norm_eq {n a b : ℕ} {I J : Ideal (QuadOrder n)}
    (hI : I * conjIdeal I = Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)))
    (hJ : J * conjIdeal J = Ideal.span ({qScalar (b : ℤ)} : Set (QuadOrder n))) :
    (I * J) * conjIdeal (I * J) =
      Ideal.span ({qScalar ((a * b : ℕ) : ℤ)} : Set (QuadOrder n)) := by
  rw [conjIdeal_mul, ideal_mul_rearr4, hI, hJ, span_qScalar_mul_nat]

private theorem span_qScalar_norm_eq {n s : ℕ} :
    Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) *
        conjIdeal (Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n))) =
      Ideal.span ({qScalar ((s * s : ℕ) : ℤ)} : Set (QuadOrder n)) := by
  rw [conjIdeal_span_singleton, qConj_qScalar, span_qScalar_mul_nat]

/-- Norm-ideal identity for a scaled primitive ideal. -/
theorem scale_primIdeal_mul_conjIdeal {n s a : ℕ} {r : ℤ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (ha : 1 ≤ a)
    (hdiv : (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) :
    (Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r) *
        conjIdeal (Ideal.span ({qScalar (s : ℤ)} : Set (QuadOrder n)) * primIdeal n a r) =
      Ideal.span ({qScalar ((s * s * a : ℕ) : ℤ)} : Set (QuadOrder n)) :=
  ideal_mul_norm_eq span_qScalar_norm_eq (primIdeal_mul_conjIdeal hn5 hsf hmod ha hdiv)

/-- General ideal invertibility: every nonzero ideal `I` of `QuadOrder n` satisfies
`I * conjIdeal I = span {N}` for some `N ≥ 1`. -/
theorem ideal_mul_conjIdeal_eq_span_norm {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ N : ℕ, 1 ≤ N ∧ I * conjIdeal I = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) := by
  obtain ⟨s, a, r, hs1, ha1, _, _, hdiv, rfl⟩ := exists_hnf_of_ne_bot hn5 hmod hI
  exact ⟨s * s * a, Nat.mul_pos (Nat.mul_pos hs1 hs1) ha1,
    scale_primIdeal_mul_conjIdeal hn5 hsf hmod ha1 hdiv⟩

/-- Conjugate of a nonzero ideal is nonzero. -/
theorem conjIdeal_ne_bot {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) : conjIdeal I ≠ ⊥ := fun h0 => by
  obtain ⟨N, hN1, hIN⟩ := ideal_mul_conjIdeal_eq_span_norm hn5 hsf hmod hI
  rw [h0, Ideal.mul_bot] at hIN
  exact span_qScalar_ne_bot hN1 hIN.symm

/-- Principal-ideal cancellation in `QuadOrder n`. -/
theorem ideal_span_singleton_mul_cancel {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {α : QuadOrder n} (hα : α ≠ 0) {I J : Ideal (QuadOrder n)}
    (heq : Ideal.span ({α} : Set (QuadOrder n)) * I = Ideal.span ({α} : Set (QuadOrder n)) * J) :
    I = J := by
  have hmem : ∀ (K : Ideal (QuadOrder n)) (x : QuadOrder n),
      α * x ∈ Ideal.span ({α} : Set (QuadOrder n)) * K ↔ x ∈ K := fun K x => by
    rw [Ideal.mem_span_singleton_mul]
    refine ⟨fun ⟨z, hz, hxz⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
    have h0 : α * (x - z) = 0 := by linear_combination -hxz
    exact (sub_eq_zero.mp ((quadOrder_mul_eq_zero hn5 hmod h0).resolve_left hα)) ▸ hz
  ext x
  rw [← hmem I x, heq, hmem J x]

/-- Product of nonzero ideals in `QuadOrder n` is nonzero. -/
theorem ideal_mul_ne_bot {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I J : Ideal (QuadOrder n)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  intro hbot
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  exact quadOrder_mul_ne_zero hn5 hmod hx0 hy0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mul_mem_mul hxI hyJ))

/-- Two positive integer scalars generate the same ideal in `QuadOrder n` iff they are equal. -/
theorem span_qScalar_eq_iff {n a b : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    Ideal.span ({qScalar (a : ℤ)} : Set (QuadOrder n)) =
      Ideal.span ({qScalar (b : ℤ)} : Set (QuadOrder n)) ↔ a = b := by
  refine ⟨fun heq => ?_, fun h => h ▸ rfl⟩
  have hdvd : ∀ {x y : ℕ}, Ideal.span ({qScalar (x : ℤ)} : Set (QuadOrder n)) =
      Ideal.span ({qScalar (y : ℤ)} : Set (QuadOrder n)) → y ∣ x := fun {x y} h => by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span rfl)
    exact Int.natCast_dvd_natCast.mp
      ⟨w.u, by rw [qScalar_mul] at hw; simpa [qScalar] using congrArg QuadOrder.u hw⟩
  exact Nat.dvd_antisymm (hdvd heq.symm) (hdvd heq)

private theorem span_qScalar_mul_idealDivScalar {n : ℕ} (c : ℤ) {J : Ideal (QuadOrder n)}
    (hle : J ≤ Ideal.span ({qScalar c} : Set (QuadOrder n))) :
    Ideal.span ({qScalar c} : Set (QuadOrder n)) * idealDivScalar c J = J := by
  ext x
  rw [Ideal.mem_span_singleton_mul]
  refine ⟨fun ⟨z, hz, hxz⟩ => hxz ▸ hz, fun hx => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hle hx)
  exact ⟨z, hx, rfl⟩

private theorem ideal_eq_mul_divScalar {n N : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (hN : 1 ≤ N)
    {I J : Ideal (QuadOrder n)} (hIJ : I ≤ J)
    (hJN : J * conjIdeal J = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n))) :
    I = J * idealDivScalar (N : ℤ) (I * conjIdeal J) := by
  let K := idealDivScalar (N : ℤ) (I * conjIdeal J)
  have hNK : Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * K = I * conjIdeal J :=
    span_qScalar_mul_idealDivScalar (N : ℤ) (hJN ▸ Ideal.mul_mono_left hIJ)
  refine ideal_span_singleton_mul_cancel hn5 hmod
    (qScalar_eq_zero_iff.not.mpr (by omega : (N : ℤ) ≠ 0)) ?_
  calc Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * I
      = J * (I * conjIdeal J) := by rw [← hJN, mul_assoc, mul_comm (conjIdeal J) I]
    _ = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * (J * K) := by
          rw [← hNK, mul_left_comm]

/-- If `I ≤ J` are ideals with the same positive scalar norm `N`, then `I = J`. -/
theorem eq_of_le_of_same_norm {n N : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (hN : 1 ≤ N)
    {I J : Ideal (QuadOrder n)} (hIJ : I ≤ J)
    (hIN : I * conjIdeal I = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)))
    (hJN : J * conjIdeal J = Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n))) :
    I = J := by
  let K : Ideal (QuadOrder n) := idealDivScalar (N : ℤ) (I * conjIdeal J)
  have hIK : I = J * K := ideal_eq_mul_divScalar hn5 hmod hN hIJ hJN
  have hK_ne : K ≠ ⊥ := fun hK0 => by
    rw [hK0, Ideal.mul_bot] at hIK
    rw [hIK, Ideal.bot_mul] at hIN
    exact span_qScalar_ne_bot hN hIN.symm
  obtain ⟨M, hM1, hKM⟩ := ideal_mul_conjIdeal_eq_span_norm hn5 hsf hmod hK_ne
  have hNM_eq : N = N * M := (span_qScalar_eq_iff hN (Nat.mul_pos hN hM1)).mp
    (hIN ▸ hIK ▸ ideal_mul_norm_eq hJN hKM)
  have hM1' : M = 1 := by nlinarith
  rw [hM1'] at hKM
  have h1K : (1 : QuadOrder n) ∈ K :=
    Ideal.mul_le_left (hKM.symm ▸ (Ideal.subset_span rfl :
      (1 : QuadOrder n) ∈ Ideal.span ({qScalar (1 : ℤ)} : Set (QuadOrder n))))
  rw [hIK, Ideal.eq_top_of_isUnit_mem K h1K isUnit_one, Ideal.mul_top]

/-- Product factorization of primitive ideals: if `a₁ * a₂ ∣ r^2 + t r + m₀`, then
`primIdeal n (a₁ * a₂) r = primIdeal n a₁ r * primIdeal n a₂ r`. -/
theorem primIdeal_mul_of_dvd {n a₁ a₂ : ℕ} {r : ℤ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hdiv : ((a₁ * a₂ : ℕ) : ℤ) ∣ r ^ 2 + qT n * r + qM0 n) :
    primIdeal n (a₁ * a₂) r = primIdeal n a₁ r * primIdeal n a₂ r := by
  have hd1 : (a₁ : ℤ) ∣ r ^ 2 + qT n * r + qM0 n :=
    (Int.ofNat_dvd.mpr (dvd_mul_right a₁ a₂)).trans hdiv
  have hd2 : (a₂ : ℤ) ∣ r ^ 2 + qT n * r + qM0 n :=
    (Int.ofNat_dvd.mpr (dvd_mul_left a₂ a₁)).trans hdiv
  have hle : primIdeal n a₁ r * primIdeal n a₂ r ≤ primIdeal n (a₁ * a₂) r := by
    rw [Ideal.mul_le]
    intro x hx y hy
    rw [mem_primIdeal_iff hd1] at hx
    rw [mem_primIdeal_iff hd2] at hy
    rw [mem_primIdeal_iff hdiv, qOrder_mul_sub_r]
    exact dvd_sub (by rw [Nat.cast_mul]; exact mul_dvd_mul hx hy)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _)
  exact (eq_of_le_of_same_norm hn5 hsf hmod (Nat.mul_pos ha₁ ha₂) hle
    (ideal_mul_norm_eq (primIdeal_mul_conjIdeal hn5 hsf hmod ha₁ hd1)
      (primIdeal_mul_conjIdeal hn5 hsf hmod ha₂ hd2))
    (primIdeal_mul_conjIdeal hn5 hsf hmod (Nat.mul_pos ha₁ ha₂) hdiv)).symm

/-- Two primitive ideals of the same prime norm `q` are either equal or conjugates. -/
theorem primIdeal_prime_eq_or_conj {n q : ℕ} {r₁ r₂ : ℤ} (hq : q.Prime)
    (hdiv1 : (q : ℤ) ∣ r₁ ^ 2 + qT n * r₁ + qM0 n)
    (hdiv2 : (q : ℤ) ∣ r₂ ^ 2 + qT n * r₂ + qM0 n) :
    primIdeal n q r₁ = primIdeal n q r₂ ∨ primIdeal n q r₁ = conjIdeal (primIdeal n q r₂) := by
  have hcong : ∀ {r' : ℤ}, (q : ℤ) ∣ r' ^ 2 + qT n * r' + qM0 n → (q : ℤ) ∣ r₁ - r' →
      primIdeal n q r₁ = primIdeal n q r' := fun {r'} hd' hsub => by
    ext x
    rw [mem_primIdeal_iff hdiv1, mem_primIdeal_iff hd',
      show x.u - r₁ * x.v = (x.u - r' * x.v) - (r₁ - r') * x.v by ring]
    exact dvd_sub_left (dvd_mul_of_dvd_left hsub x.v)
  have hdiff : (q : ℤ) ∣ (r₁ - r₂) * (r₁ + r₂ + qT n) := by
    rw [show (r₁ - r₂) * (r₁ + r₂ + qT n) =
        (r₁ ^ 2 + qT n * r₁ + qM0 n) - (r₂ ^ 2 + qT n * r₂ + qM0 n) by ring]
    exact dvd_sub hdiv1 hdiv2
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdiff with h1 | h2
  · exact Or.inl (hcong hdiv2 h1)
  · right
    have hneg : qConj (⟨r₂, 1⟩ : QuadOrder n) = -(⟨-(r₂ + qT n), 1⟩ : QuadOrder n) := by
      ext <;> simp [qConj, qo_neg_u, qo_neg_v]
    have hconj : conjIdeal (primIdeal n q r₂) = primIdeal n q (-(r₂ + qT n)) := by
      rw [conjIdeal_primIdeal_eq, primIdeal, hneg]
      exact le_antisymm
        (Ideal.span_le.mpr (Set.pair_subset (Ideal.subset_span (Or.inl rfl))
          (Submodule.neg_mem _ (Ideal.subset_span (Or.inr rfl)))))
        (Ideal.span_le.mpr (Set.pair_subset (Ideal.subset_span (Or.inl rfl))
          ((Submodule.neg_mem_iff _).mp (Ideal.subset_span (Or.inr rfl)))))
    rw [hconj]
    exact hcong (by convert hdiv2 using 1; ring) (by convert h2 using 1; ring)

/-! ### 4. Coprime and bounded ideal-class representatives -/

private theorem binary_quad_avoid_primes {a b c : ℤ} (hgcd1 : Int.gcd a (Int.gcd b c) = 1)
    (S : Finset ℕ) (hprimes : ∀ p ∈ S, p.Prime) :
    ∃ x y : ℤ, ∀ p ∈ S, ¬ ((p : ℤ) ∣ a * x ^ 2 + b * x * y + c * y ^ 2) := by
  let Q : ℤ → ℤ → ℤ := fun x y => a * x ^ 2 + b * x * y + c * y ^ 2
  have hloc : ∀ p : ℕ, p.Prime → ∃ x y : ℤ, ¬ ((p : ℤ) ∣ Q x y) := fun p hp => by
    by_cases h1 : (p : ℤ) ∣ a
    · by_cases h2 : (p : ℤ) ∣ c
      · refine ⟨1, 1, fun hd => hp.not_isUnit (Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one
          (hgcd1 ▸ Nat.dvd_gcd (Int.natCast_dvd.mp h1)
            (Nat.dvd_gcd (Int.natCast_dvd.mp ?_) (Int.natCast_dvd.mp h2)))))⟩
        rw [show b = Q 1 1 - a - c by dsimp only [Q]; ring]
        exact dvd_sub (dvd_sub hd h1) h2
      · exact ⟨0, 1, by simpa [Q] using h2⟩
    · exact ⟨1, 0, by simpa [Q] using h1⟩
  have hQdiff : ∀ {u₁ v₁ u₂ v₂ d : ℤ}, d ∣ u₁ - u₂ → d ∣ v₁ - v₂ → d ∣ Q u₁ v₁ - Q u₂ v₂ :=
    fun {u₁ v₁ u₂ v₂ d} hu hv => by
      rw [show Q u₁ v₁ - Q u₂ v₂ = (u₁ - u₂) * (a * (u₁ + u₂) + b * v₁) +
          (v₁ - v₂) * (b * u₂ + c * (v₁ + v₂)) by dsimp only [Q]; ring]
      exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, fun _ hp => absurd hp (Finset.notMem_empty _)⟩
  | @insert p T hpT ih =>
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p T)
    obtain ⟨x₁, y₁, hxy₁⟩ := hloc p hp
    obtain ⟨x₂, y₂, hxy₂⟩ := ih fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hprimes q (Finset.mem_insert_of_mem hq))).mpr
        fun heq => hpT (heq ▸ hq)
    obtain ⟨x, hxp, hxM⟩ := int_crt_pair hcop x₁ x₂
    obtain ⟨y, hyp, hyM⟩ := int_crt_pair hcop y₁ y₂
    refine ⟨x, y, fun q hq hdvd => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqT
    · exact hxy₁ (by simpa [Q] using dvd_sub hdvd (hQdiff hxp hyp))
    · exact hxy₂ q hqT (by
        simpa [Q] using dvd_sub hdvd
          ((Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _ hqT)).trans (hQdiff hxM hyM)))

private theorem coprime_primIdeal_norm_eq {n a₀ sJ aJ : ℕ} {r₀ rJ Qval : ℤ} (hn5 : 5 ≤ n)
    (hsf : Squarefree n) (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₀1 : 1 ≤ a₀) (hsJ1 : 1 ≤ sJ) (haJ1 : 1 ≤ aJ)
    (hdiv₀ : (a₀ : ℤ) ∣ r₀ ^ 2 + qT n * r₀ + qM0 n) (hdivJ : (aJ : ℤ) ∣ rJ ^ 2 + qT n * rJ + qM0 n)
    {γ : QuadOrder n} {J : Ideal (QuadOrder n)}
    (ha0J : Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * J =
      Ideal.span ({γ} : Set (QuadOrder n)) * primIdeal n a₀ r₀)
    (hJ_eq : J = Ideal.span ({qScalar (sJ : ℤ)} : Set (QuadOrder n)) * primIdeal n aJ rJ)
    (hNγ : qNormZ γ = (a₀ : ℤ) * Qval) (hQ_pos : 0 < Qval) :
    sJ * sJ * aJ = Qval.toNat := by
  have hL := ideal_mul_norm_eq (span_qScalar_norm_eq (s := a₀))
    (hJ_eq ▸ scale_primIdeal_mul_conjIdeal hn5 hsf hmod haJ1 hdivJ)
  have hR := ideal_mul_norm_eq (span_singleton_mul_conjIdeal_eq_norm hn5 hmod γ)
    (primIdeal_mul_conjIdeal hn5 hsf hmod ha₀1 hdiv₀)
  have hNeq : (qNormZ γ).toNat = a₀ * Qval.toNat := Int.natCast_inj.mp (by
    rw [Int.toNat_of_nonneg (qNormZ_nonneg hn5 hmod γ), hNγ, Nat.cast_mul,
      Int.toNat_of_nonneg hQ_pos.le])
  have heq := (span_qScalar_eq_iff
    (Nat.mul_pos (Nat.mul_pos ha₀1 ha₀1) (Nat.mul_pos (Nat.mul_pos hsJ1 hsJ1) haJ1))
    (Nat.mul_pos (hNeq ▸ Nat.mul_pos ha₀1 (by omega)) ha₀1)).mp (hL.symm.trans (ha0J ▸ hR))
  rw [hNeq] at heq
  nlinarith

private theorem coprime_primIdeal_from_element {n a₀ : ℕ} {r₀ : ℤ} (hn5 : 5 ≤ n)
    (hsf : Squarefree n) (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₀1 : 1 ≤ a₀) (hdiv₀ : (a₀ : ℤ) ∣ r₀ ^ 2 + qT n * r₀ + qM0 n)
    {γ : QuadOrder n} {Qval : ℤ} (hγ_mem : γ ∈ conjIdeal (primIdeal n a₀ r₀))
    (hNγ : qNormZ γ = (a₀ : ℤ) * Qval) (hQ_pos : 0 < Qval)
    (hQ_cop : ∀ p ∈ (2 * n).primeFactors, ¬ ((p : ℤ) ∣ Qval)) :
    ∃ (aJ sJ : ℕ) (rJ : ℤ), 1 ≤ aJ ∧ 1 ≤ sJ ∧ Nat.Coprime aJ (4 * n) ∧
      (aJ : ℤ) ∣ rJ ^ 2 + qT n * rJ + qM0 n ∧
      Ideal.span ({γ} : Set (QuadOrder n)) * primIdeal n a₀ r₀ =
        Ideal.span ({qScalar ((a₀ * sJ : ℕ) : ℤ)} : Set (QuadOrder n)) * primIdeal n aJ rJ := by
  let I₀ := primIdeal n a₀ r₀
  have hI₀_mul := primIdeal_mul_conjIdeal hn5 hsf hmod ha₀1 hdiv₀
  have hγ_ne0 : γ ≠ 0 := fun h0 => by have := h0 ▸ hNγ; rw [qNormZ_zero] at this; nlinarith
  let J := idealDivScalar (a₀ : ℤ) (Ideal.span ({γ} : Set (QuadOrder n)) * I₀)
  have ha0J : Ideal.span ({qScalar (a₀ : ℤ)} : Set (QuadOrder n)) * J =
      Ideal.span ({γ} : Set (QuadOrder n)) * I₀ :=
    span_qScalar_mul_idealDivScalar (a₀ : ℤ) (by
      rw [← hI₀_mul, Ideal.mul_comm I₀]
      exact Ideal.mul_mono_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hγ_mem)))
  have hJ_ne : J ≠ ⊥ := fun hJ0 =>
    ideal_mul_ne_bot hn5 hmod (fun h => hγ_ne0 (Ideal.mem_bot.mp (h ▸ Ideal.subset_span rfl)))
      (primIdeal_ne_bot ha₀1) (by rw [← ha0J, hJ0, Ideal.mul_bot])
  obtain ⟨sJ, aJ, rJ, hsJ1, haJ1, _, _, hdivJ, hJ_eq⟩ := exists_hnf_of_ne_bot hn5 hmod hJ_ne
  have hNJ_eq : sJ * sJ * aJ = Qval.toNat :=
    coprime_primIdeal_norm_eq hn5 hsf hmod ha₀1 hsJ1 haJ1 hdiv₀ hdivJ ha0J hJ_eq hNγ hQ_pos
  have haJ_cop : Nat.Coprime aJ (4 * n) := Nat.coprime_of_dvd fun p hp hpa hp4n => by
    have hp2n : p ∣ 2 * n := (hp.dvd_mul.mp hp4n).elim
      (fun h => (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)).trans (dvd_mul_right 2 n))
      (·.trans (dvd_mul_left n 2))
    have hpQ : (p : ℤ) ∣ Qval := Int.toNat_of_nonneg hQ_pos.le ▸
      Int.ofNat_dvd.mpr (hNJ_eq ▸ hpa.trans (dvd_mul_left aJ (sJ * sJ)))
    exact hQ_cop p ((Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨hp, hp2n⟩) hpQ
  refine ⟨aJ, sJ, rJ, haJ1, hsJ1, haJ_cop, hdivJ, ?_⟩
  rw [← ha0J, hJ_eq, ← mul_assoc, span_qScalar_mul_nat]

/-- Every nonzero ideal class in `QuadOrder n` contains a primitive ideal `primIdeal n a r`
with `1 ≤ a` and `Nat.Coprime a (4 * n)`. -/
theorem exists_coprime_primIdeal_in_class {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ (a : ℕ) (r : ℤ) (α β : QuadOrder n),
      1 ≤ a ∧ Nat.Coprime a (4 * n) ∧ (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n ∧
      α ≠ 0 ∧ β ≠ 0 ∧
      Ideal.span ({α} : Set (QuadOrder n)) * I =
        Ideal.span ({β} : Set (QuadOrder n)) * primIdeal n a r := by
  obtain ⟨s, a₀, r₀, hs1, ha₀1, _, _, hdiv₀, hI_eq⟩ := exists_hnf_of_ne_bot hn5 hmod hI
  obtain ⟨c₀, hc₀⟩ := hdiv₀
  obtain ⟨x, y, hxy_cop⟩ := binary_quad_avoid_primes (primIdeal_triple_gcd_one hsf hmod hc₀)
    (2 * n).primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  let Qval : ℤ := (a₀ : ℤ) * x ^ 2 + (2 * r₀ + qT n) * x * y + c₀ * y ^ 2
  let γ : QuadOrder n := qScalar x * qScalar (a₀ : ℤ) + qScalar y * qConj ⟨r₀, 1⟩
  have hγ_mem : γ ∈ conjIdeal (primIdeal n a₀ r₀) := by
    rw [conjIdeal_primIdeal_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hNγ : qNormZ γ = (a₀ : ℤ) * Qval := by
    simp only [γ, Qval, qNormZ, qo_add_u, qo_add_v, qo_mul_u, qo_mul_v, qScalar, qConj]
    linear_combination y ^ 2 * hc₀
  have hQ_ne0 : Qval ≠ 0 := fun h0 =>
    hxy_cop 2 ((Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨Nat.prime_two, dvd_mul_right 2 n⟩)
      (by change (2 : ℤ) ∣ Qval; rw [h0]; exact dvd_zero _)
  have hγ_ne0 : γ ≠ 0 := fun h0 => hQ_ne0
    ((mul_eq_zero.mp (by rw [← hNγ, h0, qNormZ_zero])).resolve_left (by omega))
  have hQ_pos : 0 < Qval := by nlinarith [qNormZ_pos hn5 hmod hγ_ne0]
  obtain ⟨aJ, sJ, rJ, haJ1, hsJ1, haJ_cop, hdivJ, heqJ⟩ :=
    coprime_primIdeal_from_element hn5 hsf hmod ha₀1 ⟨c₀, hc₀⟩ hγ_mem hNγ hQ_pos hxy_cop
  refine ⟨aJ, rJ, γ, qScalar ((s * (a₀ * sJ) : ℕ) : ℤ), haJ1, haJ_cop, hdivJ, hγ_ne0,
    qScalar_eq_zero_iff.not.mpr
      (Nat.cast_ne_zero.mpr (Nat.mul_pos hs1 (Nat.mul_pos ha₀1 hsJ1)).ne'), ?_⟩
  rw [hI_eq, mul_left_comm, heqJ, ← mul_assoc, span_qScalar_mul_nat]

private theorem minkowski_element_in_primIdeal {n a₀ : ℕ} {r₀ : ℤ} (hn5 : 5 ≤ n)
    (ha₀1 : 1 ≤ a₀) (hdiv₀ : (a₀ : ℤ) ∣ r₀ ^ 2 + qT n * r₀ + qM0 n) :
    ∃ γ : QuadOrder n, γ ≠ 0 ∧ γ ∈ primIdeal n a₀ r₀ ∧
      qNormZ γ ≤ ((2 * n + 1 : ℕ) : ℤ) * (a₀ : ℤ) := by
  let b := Nat.sqrt a₀
  have : NeZero a₀ := ⟨by omega⟩
  have hcard_lt : Fintype.card (ZMod a₀) < Fintype.card (Fin (b + 1) × Fin (b + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt a₀
  let ψ : Fin (b + 1) × Fin (b + 1) → ZMod a₀ :=
    fun p => ((p.1.val : ZMod a₀) - (r₀ : ZMod a₀) * (p.2.val : ZMod a₀))
  obtain ⟨p₁, p₂, hp_ne, hψ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt ψ hcard_lt
  let γ : QuadOrder n := ⟨(p₁.1.val : ℤ) - p₂.1.val, (p₁.2.val : ℤ) - p₂.2.val⟩
  refine ⟨γ, fun h0 => hp_ne (Prod.ext
      (Fin.ext (by have := congrArg QuadOrder.u h0; simp only [γ, qo_zero_u] at this; omega))
      (Fin.ext (by have := congrArg QuadOrder.v h0; simp only [γ, qo_zero_v] at this; omega))),
    (mem_primIdeal_iff hdiv₀ γ).mpr (int_dvd_of_zmod_eq hψ_eq), ?_⟩
  have hb2 : (b : ℤ) ^ 2 ≤ (a₀ : ℤ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le a₀)
  have hsq : ∀ i j : Fin (b + 1), ((i.val : ℤ) - j.val) ^ 2 ≤ (a₀ : ℤ) := fun i j => by
    have : -(b : ℤ) ≤ (i.val : ℤ) - j.val ∧ (i.val : ℤ) - j.val ≤ (b : ℤ) := by omega
    nlinarith
  have hu2 : γ.u ^ 2 ≤ (a₀ : ℤ) := hsq p₁.1 p₂.1
  have hv2 : γ.v ^ 2 ≤ (a₀ : ℤ) := hsq p₁.2 p₂.2
  have huv : qT n * γ.u * γ.v ≤ (a₀ : ℤ) := by
    unfold qT
    split_ifs <;> nlinarith [sq_nonneg (γ.u - γ.v)]
  have hm0_le : qM0 n ≤ (n : ℤ) := by unfold qM0; split_ifs <;> omega
  unfold qNormZ
  push_cast
  nlinarith [sq_nonneg γ.v, mul_nonneg (show 0 ≤ (n : ℤ) - qM0 n by linarith) (sq_nonneg γ.v)]

private theorem bounded_primIdeal_quotient {n a₀ : ℕ} {r₀ : ℤ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    (ha₀1 : 1 ≤ a₀) (hdiv₀ : (a₀ : ℤ) ∣ r₀ ^ 2 + qT n * r₀ + qM0 n)
    {γ : QuadOrder n} (hγ_ne : γ ≠ 0) (hγ_mem : γ ∈ primIdeal n a₀ r₀)
    (hNγ_le : qNormZ γ ≤ ((2 * n + 1 : ℕ) : ℤ) * (a₀ : ℤ)) :
    ∃ (sK aK : ℕ) (rK : ℤ),
      1 ≤ sK ∧ 1 ≤ aK ∧ aK ≤ 2 * n + 1 ∧ 0 ≤ rK ∧ rK < (aK : ℤ) ∧
      (aK : ℤ) ∣ rK ^ 2 + qT n * rK + qM0 n ∧
      Ideal.span ({qScalar ((sK * sK * aK : ℕ) : ℤ)} : Set (QuadOrder n)) * primIdeal n a₀ r₀ =
        Ideal.span ({qScalar (sK : ℤ) * γ} : Set (QuadOrder n)) * primIdeal n aK rK := by
  let I₀ := primIdeal n a₀ r₀
  have hI₀_mul := primIdeal_mul_conjIdeal hn5 hsf hmod ha₀1 hdiv₀
  let K := idealDivScalar (a₀ : ℤ) (Ideal.span ({γ} : Set (QuadOrder n)) * conjIdeal I₀)
  have hγ_eq_I0K : Ideal.span ({γ} : Set (QuadOrder n)) = I₀ * K :=
    ideal_eq_mul_divScalar hn5 hmod ha₀1 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hγ_mem))
      hI₀_mul
  have hK_ne : K ≠ ⊥ := fun hK0 => by
    rw [hK0, Ideal.mul_bot] at hγ_eq_I0K
    exact hγ_ne (Ideal.mem_bot.mp (hγ_eq_I0K ▸ Ideal.subset_span rfl))
  obtain ⟨sK, aK, rK, hsK1, haK1, hrK_nn, hrK_lt, hdivK, hcK_eq⟩ :=
    exists_hnf_of_ne_bot hn5 hmod (conjIdeal_ne_bot hn5 hsf hmod hK_ne)
  have hcK_norm : K * conjIdeal K =
      Ideal.span ({qScalar ((sK * sK * aK : ℕ) : ℤ)} : Set (QuadOrder n)) := by
    have h1 : conjIdeal K * conjIdeal (conjIdeal K) =
        Ideal.span ({qScalar ((sK * sK * aK : ℕ) : ℤ)} : Set (QuadOrder n)) := by
      rw [hcK_eq]
      exact scale_primIdeal_mul_conjIdeal hn5 hsf hmod haK1 hdivK
    rwa [conjIdeal_conjIdeal, mul_comm] at h1
  have haK_le : aK ≤ 2 * n + 1 := by
    have hNK_eq : a₀ * (sK * sK * aK) = (qNormZ γ).toNat :=
      (span_qScalar_eq_iff (Nat.mul_pos ha₀1 (Nat.mul_pos (Nat.mul_pos hsK1 hsK1) haK1))
        (by have := qNormZ_pos hn5 hmod hγ_ne; omega)).mp
        (((span_singleton_mul_conjIdeal_eq_norm hn5 hmod γ).symm.trans
          (hγ_eq_I0K ▸ ideal_mul_norm_eq hI₀_mul hcK_norm)).symm)
    have h2 : (a₀ : ℤ) * ((sK * sK * aK : ℕ) : ℤ) = qNormZ γ := by
      rw [← Nat.cast_mul, hNK_eq, Int.toNat_of_nonneg (qNormZ_nonneg hn5 hmod γ)]
    exact (Nat.le_mul_of_pos_left aK (Nat.mul_pos hsK1 hsK1)).trans
      (by exact_mod_cast (by nlinarith : ((sK * sK * aK : ℕ) : ℤ) ≤ ((2 * n + 1 : ℕ) : ℤ)))
  refine ⟨sK, aK, rK, hsK1, haK1, haK_le, hrK_nn, hrK_lt, hdivK, ?_⟩
  rw [← hcK_norm, mul_comm (K * conjIdeal K), ← mul_assoc, ← hγ_eq_I0K, hcK_eq, ← mul_assoc,
    Ideal.span_singleton_mul_span_singleton, mul_comm γ]

/-- Minkowski pigeonhole bound in `QuadOrder n`: every nonzero ideal class contains a primitive
ideal `primIdeal n a r` with `1 ≤ a ≤ 2 * n + 1` and `0 ≤ r < a`. -/
theorem exists_bounded_primIdeal_in_class {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I : Ideal (QuadOrder n)} (hI : I ≠ ⊥) :
    ∃ (a : ℕ) (r : ℤ) (α β : QuadOrder n),
      1 ≤ a ∧ a ≤ 2 * n + 1 ∧ 0 ≤ r ∧ r < (a : ℤ) ∧
      (a : ℤ) ∣ r ^ 2 + qT n * r + qM0 n ∧ α ≠ 0 ∧ β ≠ 0 ∧
      Ideal.span ({α} : Set (QuadOrder n)) * I =
        Ideal.span ({β} : Set (QuadOrder n)) * primIdeal n a r := by
  obtain ⟨s, a₀, r₀, hs1, ha₀1, _, _, hdiv₀, hI_eq⟩ := exists_hnf_of_ne_bot hn5 hmod hI
  obtain ⟨γ, hγ_ne, hγ_mem, hNγ_le⟩ := minkowski_element_in_primIdeal hn5 ha₀1 hdiv₀
  obtain ⟨sK, aK, rK, hsK1, haK1, haK_le, hrK_nn, hrK_lt, hdivK, heq0⟩ :=
    bounded_primIdeal_quotient hn5 hsf hmod ha₀1 hdiv₀ hγ_ne hγ_mem hNγ_le
  refine ⟨aK, rK, qScalar ((sK * sK * aK : ℕ) : ℤ), qScalar ((s * sK : ℕ) : ℤ) * γ,
    haK1, haK_le, hrK_nn, hrK_lt, hdivK,
    qScalar_eq_zero_iff.not.mpr
      (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos hsK1 hsK1) haK1).ne'),
    quadOrder_mul_ne_zero hn5 hmod
      (qScalar_eq_zero_iff.not.mpr (Nat.cast_ne_zero.mpr (Nat.mul_pos hs1 hsK1).ne')) hγ_ne, ?_⟩
  rw [hI_eq, mul_left_comm, heq0, ← mul_assoc, Ideal.span_singleton_mul_span_singleton,
    ← mul_assoc, qScalar_mul_qScalar, Nat.cast_mul]

/-! ### 5. Finite abelian ideal class group `QuadClassGrp` -/

/-- Nonzero ideals of `QuadOrder n`. -/
@[expose] def QuadNZ (n : ℕ) : Type := {I : Ideal (QuadOrder n) // I ≠ ⊥}

/-- Ideal equivalence relation `span {α} * I = span {β} * J` on nonzero ideals. -/
@[expose] def quadRel (n : ℕ) (I J : QuadNZ n) : Prop :=
  ∃ α β : QuadOrder n, α ≠ 0 ∧ β ≠ 0 ∧
    Ideal.span ({α} : Set (QuadOrder n)) * I.val =
      Ideal.span ({β} : Set (QuadOrder n)) * J.val

/-- `quadRel n` is an equivalence relation. -/
theorem quadRel_equiv {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    Equivalence (quadRel n) :=
  { refl := fun _ => ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
    symm := fun ⟨α, β, hα, hβ, heq⟩ => ⟨β, α, hβ, hα, heq.symm⟩
    trans := fun ⟨α₁, β₁, hα₁, hβ₁, h1⟩ ⟨α₂, β₂, hα₂, hβ₂, h2⟩ => by
      refine ⟨α₂ * α₁, β₁ * β₂, quadOrder_mul_ne_zero hn5 hmod hα₂ hα₁,
        quadOrder_mul_ne_zero hn5 hmod hβ₁ hβ₂, ?_⟩
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
        mul_assoc, h1, ← mul_assoc, Ideal.mul_comm (Ideal.span ({α₂} : Set (QuadOrder n))),
        mul_assoc, h2, ← mul_assoc] }

/-- Setoid of nonzero ideals modulo principal equivalence. -/
@[expose] def quadSetoid {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) : Setoid (QuadNZ n) :=
  ⟨quadRel n, quadRel_equiv hn5 hmod⟩

/-- Ideal class group of `QuadOrder n`. -/
abbrev QuadClassGrp {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) : Type :=
  Quotient (quadSetoid hn5 hmod)

/-- Conjugate of a nonzero ideal is nonzero. -/
theorem quadConjNe {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) (I : QuadNZ n) :
    conjIdeal I.val ≠ ⊥ := conjIdeal_ne_bot hn5 hsf hmod I.property

/-- Ideal multiplication respects principal ideal equivalence. -/
theorem quadMulCongr {n : ℕ} (hn5 : 5 ≤ n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I₁ I₂ J₁ J₂ : QuadNZ n} (hI : quadRel n I₁ I₂) (hJ : quadRel n J₁ J₂) :
    quadRel n ⟨I₁.val * J₁.val, ideal_mul_ne_bot hn5 hmod I₁.property J₁.property⟩
      ⟨I₂.val * J₂.val, ideal_mul_ne_bot hn5 hmod I₂.property J₂.property⟩ := by
  rcases hI with ⟨α₁, β₁, hα₁, hβ₁, h1⟩
  rcases hJ with ⟨α₂, β₂, hα₂, hβ₂, h2⟩
  refine ⟨α₁ * α₂, β₁ * β₂, quadOrder_mul_ne_zero hn5 hmod hα₁ hα₂,
    quadOrder_mul_ne_zero hn5 hmod hβ₁ hβ₂, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    ideal_mul_rearr4, h1, h2, ideal_mul_rearr4]

/-- Ideal conjugation respects principal ideal equivalence. -/
theorem quadInvCongr {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {I J : QuadNZ n} (hIJ : quadRel n I J) :
    quadRel n ⟨conjIdeal I.val, quadConjNe hn5 hsf hmod I⟩
      ⟨conjIdeal J.val, quadConjNe hn5 hsf hmod J⟩ := by
  rcases hIJ with ⟨α, β, hα, hβ, heq⟩
  refine ⟨qConj α, qConj β, fun h => hα (by rw [← qConj_qConj α, h, qConj_zero]),
    fun h => hβ (by rw [← qConj_qConj β, h, qConj_zero]), ?_⟩
  simpa only [conjIdeal_mul, conjIdeal_span_singleton] using congrArg conjIdeal heq

/-- Abelian group structure on `QuadClassGrp hn5 hmod`. -/
@[expose, instance_reducible]
def quadClassCommGroup {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    CommGroup (QuadClassGrp hn5 hmod) where
  one := Quotient.mk (quadSetoid hn5 hmod) ⟨⊤, top_ne_bot⟩
  mul := Quotient.lift₂
    (fun I J => Quotient.mk (quadSetoid hn5 hmod)
      ⟨I.val * J.val, ideal_mul_ne_bot hn5 hmod I.property J.property⟩)
    (fun _ _ _ _ h1 h2 => Quotient.sound (quadMulCongr hn5 hmod h1 h2))
  inv := Quotient.lift
    (fun I => Quotient.mk (quadSetoid hn5 hmod) ⟨conjIdeal I.val, quadConjNe hn5 hsf hmod I⟩)
    (fun _ _ h => Quotient.sound (quadInvCongr hn5 hsf hmod h))
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ =>
    Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp [mul_assoc]⟩
  one_mul x := Quotient.inductionOn x fun _ =>
    Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  mul_one x := Quotient.inductionOn x fun _ =>
    Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  mul_comm x y := Quotient.inductionOn₂ x y fun _ _ =>
    Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp [Ideal.mul_comm]⟩
  inv_mul_cancel x := Quotient.inductionOn x fun I => by
    apply Quotient.sound
    obtain ⟨N, hN1, hIN⟩ := ideal_mul_conjIdeal_eq_span_norm hn5 hsf hmod I.property
    refine ⟨1, qScalar (N : ℤ), one_ne_zero,
      fun h0 => by have := congrArg QuadOrder.u h0; change (N : ℤ) = 0 at this; omega, ?_⟩
    change Ideal.span ({1} : Set (QuadOrder n)) * (conjIdeal I.val * I.val) =
      Ideal.span ({qScalar (N : ℤ)} : Set (QuadOrder n)) * ⊤
    rw [Ideal.span_singleton_one, Ideal.top_mul, mul_comm, hIN, Ideal.mul_top]

/-- Finite product of ideal classes equals the class of the ideal product. -/
theorem quadClass_finset_prod {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6)
    {ι : Type*} (U : Finset ι) (g : ι → QuadNZ n)
    (hprod_ne : (∏ i ∈ U, (g i).val) ≠ ⊥) :
    let _ : CommGroup (QuadClassGrp hn5 hmod) := quadClassCommGroup hn5 hsf hmod
    (∏ i ∈ U, Quotient.mk (quadSetoid hn5 hmod) (g i)) =
      Quotient.mk (quadSetoid hn5 hmod) ⟨∏ i ∈ U, (g i).val, hprod_ne⟩ := by
  classical
  intro _
  induction U using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp [Ideal.one_eq_top]⟩
  | @insert a W haW ihW =>
    have hW_ne : (∏ i ∈ W, (g i).val) ≠ ⊥ := fun h0 =>
      hprod_ne (by rw [Finset.prod_insert haW, h0, Ideal.mul_bot])
    rw [Finset.prod_insert haW, ihW hW_ne]
    exact Quotient.sound ⟨1, 1, one_ne_zero, one_ne_zero, by simp [Finset.prod_insert haW]⟩

/-- Finiteness of the ideal class group `QuadClassGrp hn5 hmod`. -/
theorem quadClassGrp_finite {n : ℕ} (hn5 : 5 ≤ n) (hsf : Squarefree n)
    (hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    Finite (QuadClassGrp hn5 hmod) := by
  let f : Fin (2 * n + 2) × Fin (2 * n + 2) → QuadClassGrp hn5 hmod := fun p =>
    if h : 1 ≤ p.fst.val ∧
        (p.fst.val : ℤ) ∣ (p.snd.val : ℤ) ^ 2 + qT n * (p.snd.val : ℤ) + qM0 n then
      Quotient.mk (quadSetoid hn5 hmod) ⟨primIdeal n p.fst.val (p.snd.val : ℤ),
        primIdeal_ne_bot h.left⟩
    else Quotient.mk (quadSetoid hn5 hmod) ⟨⊤, top_ne_bot⟩
  refine Finite.of_surjective f fun x => Quotient.inductionOn x fun I => ?_
  obtain ⟨a, r, α, β, ha1, ha_le, hr_nn, hr_lt, hdiv, hα, hβ, heq⟩ :=
    exists_bounded_primIdeal_in_class hn5 hsf hmod I.property
  refine ⟨(⟨a, by omega⟩, ⟨r.toNat, by omega⟩), ?_⟩
  dsimp only [f]
  rw [dite_eq_left ⟨ha1, by rwa [Int.toNat_of_nonneg hr_nn]⟩]
  exact (Quotient.sound (s := quadSetoid hn5 hmod) ⟨α, β, hα, hβ, by
    change Ideal.span ({α} : Set (QuadOrder n)) * I.val =
      Ideal.span ({β} : Set (QuadOrder n)) * primIdeal n a (r.toNat : ℤ)
    rwa [Int.toNat_of_nonneg hr_nn]⟩).symm

end Cslib.NumberTheory.RamanujanSumsAndThreeSquares.Internal
