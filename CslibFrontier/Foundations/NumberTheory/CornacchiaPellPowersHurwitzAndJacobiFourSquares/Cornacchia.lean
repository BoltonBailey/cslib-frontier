/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cornacchia's Euclidean Algorithm and Prime Representations `x² + d y² = p`

Computable (`0` `noncomputable` public definitions) formalization of Cornacchia's (1908) Euclidean
descent solver for prime representations `x² + d y² = p`, with a zero-`Real`, zero-`Complex` public
import closure:

* Computable Euclidean descent `cornacchiaLoop`, `cornacchiaStep`, and verified wrapper
  `cornacchia`, with constructive (choice-free) soundness `cornacchia_sound`.
* Complete prime `iff` characterization `cornacchia_iff` for every prime `p` and `1 ≤ d < p` via
  pure-`ℕ` continuant invariants (G. Cornacchia 1908; A. Nitaj 1995).
* Unconditional correctness `cornacchiaStep_spec_of_le_three` and exact congruence/uniqueness
  characterizations for `d ∈ {1, 2, 3}` (Fermat, Euler), together with the class-number-`2`
  obstruction at `(p, d) = (7, 5)`.

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaLoop`: extended Euclidean worker
  terminating at the first remainder `b` with `b² < p`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaStep`: candidate `(x, y)` for
  `x² + d y² = p` produced from a modular root `r² ≡ -d (mod p)`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia`: verified computable solver
  returning `some (x, y)` iff `(x, y)` solves `x² + d y² = p`.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_sound`: constructive soundness of
  `cornacchia`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_iff`: complete solvability `iff`
  characterization for primes `p` and `1 ≤ d < p`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchiaStep_spec_of_le_three`: unconditional
  correctness of `cornacchiaStep` for `d ∈ {1, 2, 3}`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_seven_five_counterexample`:
  class-number-`2` counterexample at `(p, d) = (7, 5)`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_sq_iff_and_unique`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_two_mul_sq_iff_and_unique`,
  `Cslib.NumberTheory.QuadraticFormsAndFourSquares.prime_eq_sq_add_three_mul_sq_iff_and_unique`:
  exact congruence and uniqueness characterizations for `x² + d y² = p` (`d ∈ {1, 2, 3}`).

## Implementation notes

The Euclidean loop invariant and termination output are packaged in `Prop`-valued structures
`CornacchiaLoopState` and `CornacchiaOutput` so the induction tracks pure-`ℕ` Bezout/continuant
identities `a * tb + b * ta = p` alongside a signed modular congruence `(a : ZMod p) = sgn * ta * r`
without introducing `Real` or floating-point square roots. `cornacchia_sound` avoids classical
choice so downstream axiom audits remain choice-free.

## References

* G. Cornacchia, *Su di un metodo per la risoluzione in numeri interi dell'equazione
  `∑_{h=0}^n C_h x^{n-h} y^h = P`*, Giorn. Mat. Battaglini **46** (1908), 33–90.
* A. Nitaj, *L'algorithme de Cornacchia*, Expo. Math. **13** (1995), no. 4, 358–365.
-/

public section

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

/-! ### Arithmetic helpers -/

private theorem nat_mul_lt_of_sq_lt {a b p : ℕ} (ha : a ^ 2 < p) (hb : b ^ 2 < p) :
    a * b < p := by
  have := Nat.mul_lt_mul_of_lt_of_lt ha hb
  nlinarith

private theorem sq_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  interval_cases (n % 8) <;> decide

private theorem sq_mod_three (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases (n % 3) <;> decide

private theorem prime_sol_pos {p d x y : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p)
    (h : x ^ 2 + d * y ^ 2 = p) : 1 ≤ x ∧ 1 ≤ y := by
  refine ⟨Nat.pos_of_ne_zero fun hx => ?_, Nat.pos_of_ne_zero fun hy => ?_⟩
  · subst hx
    rcases hp.eq_one_or_self_of_dvd d ⟨y ^ 2, by omega⟩ with rfl | rfl
    · exact hp.not_isSquare ⟨y, by nlinarith⟩
    · omega
  · subst hy
    exact hp.not_isSquare ⟨x, by nlinarith⟩

/-! ### Cornacchia's Euclidean solver and loop invariants -/

/-- Extended Euclidean worker for Cornacchia's algorithm, terminating at the first `b² < p`. -/
@[expose] def cornacchiaLoop (p a b ta tb : ℕ) : ℕ × ℕ :=
  if _ : 1 ≤ b ∧ p ≤ b * b then
    cornacchiaLoop p b (a % b) tb (ta + a / b * tb)
  else
    (b, tb)
termination_by b
decreasing_by exact Nat.mod_lt a ‹1 ≤ b ∧ p ≤ b * b›.left

/-- Cornacchia's computable candidate `(x, y)` for `x² + d y² = p` from a root `r² ≡ -d (mod p)`. -/
@[expose] def cornacchiaStep (p r : ℕ) : ℕ × ℕ :=
  cornacchiaLoop p p r 0 1

/-- Verified computable Cornacchia solver returning `some (x, y)` iff `(x, y)` solves
`x² + d y² = p`. -/
@[expose] def cornacchia (p d r : ℕ) : Option (ℕ × ℕ) :=
  let xy := cornacchiaStep p r
  if xy.fst ^ 2 + d * xy.snd ^ 2 = p then some xy else none

/-- Soundness of `cornacchia`: any `some (x, y)` output solves `x² + d y² = p`. -/
theorem cornacchia_sound {p d r x y : ℕ} (h : cornacchia p d r = some (x, y)) :
    x ^ 2 + d * y ^ 2 = p := by
  dsimp only [cornacchia] at h
  split_ifs at h with hEq
  rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
  exact hEq

/-- Loop invariant maintained at each Euclidean step of `cornacchiaLoop p a b ta tb`. -/
private structure CornacchiaLoopState (p r a b ta tb : ℕ) (sgn : ZMod p) : Prop where
  bezout : a * tb + b * ta = p
  p_le_a_sq : p ≤ a * a
  one_le_b : 1 ≤ b
  one_le_tb : 1 ≤ tb
  b_lt_a : b < a
  coprime : Nat.gcd a b = 1
  sgn_sq : sgn ^ 2 = 1
  congA : (a : ZMod p) = sgn * ta * r
  congB : (b : ZMod p) = -sgn * tb * r

/-- Termination guarantees for the pair `xy = cornacchiaLoop p a b ta tb` and its preceding
Euclidean state `(rk, tk)`. -/
private structure CornacchiaOutput (p r : ℕ) (xy : ℕ × ℕ) (rk tk : ℕ) : Prop where
  bezout : rk * xy.snd + xy.fst * tk = p
  x_sq_lt : xy.fst ^ 2 < p
  p_le_rk_sq : p ≤ rk ^ 2
  one_le_x : 1 ≤ xy.fst
  one_le_y : 1 ≤ xy.snd
  y_sq_lt : xy.snd ^ 2 < p
  cong_sq : (xy.fst : ZMod p) ^ 2 = (xy.snd : ZMod p) ^ 2 * (r : ZMod p) ^ 2

private theorem cornacchiaLoop_invariants {p r : ℕ} (hp : p.Prime) :
    ∀ b a ta tb : ℕ, ∀ sgn : ZMod p,
      CornacchiaLoopState p r a b ta tb sgn →
      ∃ rk tk : ℕ, CornacchiaOutput p r (cornacchiaLoop p a b ta tb) rk tk := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a ta tb sgn hst
    rw [cornacchiaLoop]
    split_ifs with hcond
    · -- Recursive step: preserve the Bezout, coprimality, and modular-root invariants.
      have hmod_pos : 1 ≤ a % b := Nat.pos_of_ne_zero fun h0 => by
        have := hst.coprime.symm.trans (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h0))
        nlinarith [hcond.right, hp.two_le]
      have hdiv := Nat.div_add_mod' a b
      have hdivZ : ((a / b : ℕ) : ZMod p) * b + (a % b : ℕ) = a := by
        simpa only [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hdiv
      have hgcd' : Nat.gcd b (a % b) = 1 := by
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hst.coprime
      refine ih (a % b) (Nat.mod_lt a hst.one_le_b) b tb (ta + a / b * tb) (-sgn)
        ⟨by nlinarith [hst.bezout], hcond.right, hmod_pos,
          by nlinarith [hst.one_le_tb, Nat.div_pos hst.b_lt_a.le hst.one_le_b],
          Nat.mod_lt a hst.one_le_b, hgcd', by linear_combination hst.sgn_sq, hst.congB, ?_⟩
      push_cast
      linear_combination hdivZ + hst.congA - ((a / b : ℕ) : ZMod p) * hst.congB
    · -- Base step: `b² < p` holds, and `a * tb + b * ta = p` with `a² ≥ p` forces `tb² < p`.
      have hb_lt : b ^ 2 < p := by nlinarith [not_and.mp hcond hst.one_le_b]
      have htb_lt : tb ^ 2 < p := by
        have hle : tb ^ 2 ≤ p := by
          have : a ^ 2 * tb ^ 2 ≤ p ^ 2 :=
            mul_pow a tb 2 ▸ Nat.pow_le_pow_left (Nat.le_of_add_right_le hst.bezout.le) 2
          nlinarith [hst.p_le_a_sq, hp.pos]
        exact lt_of_le_of_ne hle fun heq => hp.not_isSquare ⟨tb, by linarith⟩
      refine ⟨a, ta, ⟨hst.bezout, hb_lt, by nlinarith [hst.p_le_a_sq], hst.one_le_b, hst.one_le_tb,
        htb_lt, ?_⟩⟩
      rw [hst.congB]
      linear_combination ((tb : ZMod p) * r) ^ 2 * hst.sgn_sq

section CornacchiaPrime

variable {p d r : ℕ}

private theorem cornacchiaStep_invariants (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p)
    (hr : r < p) (hdvd : p ∣ r ^ 2 + d) :
    ∃ rk tk : ℕ, CornacchiaOutput p r (cornacchiaStep p r) rk tk ∧
      p ∣ (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => absurd
    (Nat.le_of_dvd hd1 (by simpa only [h0, zero_pow (by decide : 2 ≠ 0), zero_add] using hdvd))
    (by omega)
  have hgcd : Nat.gcd p r = 1 :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr1 hr)).gcd_eq_one
  obtain ⟨rk, tk, hout⟩ :=
    cornacchiaLoop_invariants hp r p 0 1 (-1 : ZMod p)
      ⟨by ring, by nlinarith [hp.two_le], hr1, le_rfl, hr, hgcd, by ring,
        by simp only [ZMod.natCast_self, Nat.cast_zero, mul_zero, zero_mul], by ring⟩
  refine ⟨rk, tk, hout, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  have hrZ : (r : ZMod p) ^ 2 + d = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  dsimp only [cornacchiaStep]
  push_cast
  linear_combination hout.cong_sq + ((cornacchiaLoop p p r 0 1).snd : ZMod p) ^ 2 * hrZ

/-- Shared cross-product dichotomy: if `x₂² + d y₂² = p` and `(x₁, y₁)` has `x₁², y₁² < p` with
`x₁² + d y₁² = p * m`, then either `x₁ y₂ = y₁ x₂` (with `m y₂² = y₁²`) or `x₁ y₂ + y₁ x₂ = p`
(which for `d ≥ 2` forces `x₁ = d y₂` and `y₁ = x₂` via Brahmagupta's identity). -/
private theorem prime_form_cross_dichotomy {x₁ y₁ x₂ y₂ m : ℕ} (hp : p.Prime)
    (hd1 : 1 ≤ d) (hdp : d < p) (h2 : x₂ ^ 2 + d * y₂ ^ 2 = p)
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₁2 : x₁ ^ 2 < p) (hy₁2 : y₁ ^ 2 < p)
    (hm : x₁ ^ 2 + d * y₁ ^ 2 = p * m) :
    (x₁ * y₂ = y₁ * x₂ ∧ m * y₂ ^ 2 = y₁ ^ 2) ∨
      (x₁ * y₂ + y₁ * x₂ = p ∧ (d = 1 ∨ (2 ≤ d ∧ x₁ = d * y₂ ∧ y₁ = x₂))) := by
  obtain ⟨hx₂, hy₂⟩ := prime_sol_pos hp hd1 hdp h2
  have hlt1 : x₁ * y₂ < p := nat_mul_lt_of_sq_lt hx₁2 (by nlinarith)
  have hlt2 : y₁ * x₂ < p := nat_mul_lt_of_sq_lt hy₁2 (by nlinarith)
  have hprod : (p : ℤ) ∣ ((x₁ : ℤ) * y₂ - y₁ * x₂) * ((x₁ : ℤ) * y₂ + y₁ * x₂) := by
    refine ⟨(m : ℤ) * y₂ ^ 2 - y₁ ^ 2, ?_⟩
    zify at hm h2
    linear_combination (y₂ : ℤ) ^ 2 * hm - (y₁ : ℤ) ^ 2 * h2
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : k = 0 := by nlinarith
    have heq : x₁ * y₂ = y₁ * x₂ := by exact_mod_cast (by nlinarith : (x₁ : ℤ) * y₂ = y₁ * x₂)
    refine Or.inl ⟨heq, Nat.mul_right_cancel hp.pos ?_⟩
    zify at hm h2 heq ⊢
    linear_combination (y₂ : ℤ) ^ 2 * hm.symm + (y₁ : ℤ) ^ 2 * h2 +
      ((x₁ : ℤ) * y₂ + y₁ * x₂) * heq
  · have hpos : 1 ≤ x₁ * y₂ := Nat.mul_pos hx₁ hy₂
    have : k = 1 := by nlinarith
    have hsum : x₁ * y₂ + y₁ * x₂ = p := by
      exact_mod_cast (by nlinarith : (x₁ : ℤ) * y₂ + y₁ * x₂ = p)
    refine Or.inr ⟨hsum, ?_⟩
    by_cases hd : d = 1
    · exact Or.inl hd
    · right
      have hbrah : ((x₁ : ℤ) ^ 2 + d * y₁ ^ 2) * p =
          ((x₁ : ℤ) * x₂ - d * y₁ * y₂) ^ 2 + d * p ^ 2 := by
        zify at h2 hsum
        linear_combination ((x₁ : ℤ) ^ 2 + d * y₁ ^ 2) * h2.symm +
          d * ((x₁ : ℤ) * y₂ + y₁ * x₂ + p) * hsum
      have hm_eq : m = d := by
        have hge : d ≤ m := by
          zify at hm ⊢
          nlinarith [sq_nonneg ((x₁ : ℤ) * x₂ - d * y₁ * y₂), hp.pos]
        have hlt : m < d + 1 := by nlinarith
        omega
      have hxx0 : x₁ * x₂ = d * y₁ * y₂ := by
        zify at hm hm_eq ⊢
        have hsq0 : ((x₁ : ℤ) * x₂ - d * y₁ * y₂) ^ 2 = 0 := by
          linear_combination -hbrah + (p : ℤ) * hm + (p : ℤ) ^ 2 * hm_eq
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hy_eq : y₁ = x₂ := by
        zify at h2 hsum hxx0 ⊢
        have : ((y₁ : ℤ) - x₂) * p = 0 := by
          linear_combination -y₁ * h2 + x₂ * hsum - y₂ * hxx0
        nlinarith [hp.pos]
      exact ⟨by omega, by nlinarith [hy_eq, hxx0, hx₂], hy_eq⟩

private theorem cornacchiaStep_eq_of_exists_sol (hp : p.Prime) (hd1 : 1 ≤ d)
    (hdp : d < p) (hr : r < p) (hdvd : p ∣ r ^ 2 + d)
    (hsol : ∃ x₀ y₀ : ℕ, x₀ ^ 2 + d * y₀ ^ 2 = p) :
    (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 = p := by
  obtain ⟨x₀, y₀, hxy₀⟩ := hsol
  obtain ⟨hx₀1, hy₀1⟩ := prime_sol_pos hp hd1 hdp hxy₀
  obtain ⟨rk, tk, hout, m, hm⟩ := cornacchiaStep_invariants hp hd1 hdp hr hdvd
  generalize cornacchiaStep p r = xy at hout hm ⊢
  rcases xy with ⟨x, y⟩
  dsimp only at hm ⊢
  rcases prime_form_cross_dichotomy hp hd1 hdp hxy₀ hout.one_le_x hout.one_le_y
      hout.x_sq_lt hout.y_sq_lt hm with ⟨heq, hmy⟩ | ⟨_, rfl | ⟨hd2, hx_eq, hy_eq⟩⟩
  · -- Branch 1: `x y₀ = y x₀` forces `(x, y) = (x₀, y₀)` via the Bezout relation.
    obtain ⟨c, hc⟩ :=
      (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (⟨m, by linarith⟩ : y₀ ^ 2 ∣ y ^ 2)
    have hxc : x = x₀ * c := Nat.mul_right_cancel hy₀1 (by nlinarith)
    have hcdvd : c ∣ p := by
      refine ⟨rk * y₀ + x₀ * tk, ?_⟩
      rw [← hout.bezout, hxc, hc]
      ring
    rcases hp.eq_one_or_self_of_dvd c hcdvd with rfl | rfl
    · rw [hxc, hc, mul_one, mul_one]
      exact hxy₀
    · exfalso
      have hcy : c ≤ y := by nlinarith
      have hy2 : y ^ 2 < c := hout.y_sq_lt
      nlinarith [hp.two_le]
  · -- Branch 2a (`d = 1`): `0 < x² + y² < 2p` and `p ∣ x² + y²` force `x² + y² = p`.
    have : m = 1 := by nlinarith [hout.one_le_x, hout.x_sq_lt, hout.y_sq_lt]
    nlinarith
  · -- Branch 2b (`d ≥ 2`): `x = d y₀`, `y = x₀`, and Bezout force `x₀ ≤ y₀`, contradicting `x² < p`
    have hcop_xdy : Nat.Coprime x₀ (d * y₀) := by
      have hdvd_p : Nat.gcd x₀ (d * y₀) ∣ p := by
        rw [← hxy₀, sq, sq, ← mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) x₀)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) y₀)
      exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_right fun h =>
        Nat.not_dvd_of_pos_of_lt hx₀1 (by nlinarith) (h ▸ Nat.gcd_dvd_left _ _)
    have hrk_gt : x₀ < rk := by nlinarith [hout.p_le_rk_sq]
    have hlin' : rk * x₀ + d * y₀ * tk = x₀ ^ 2 + d * y₀ ^ 2 := by
      rw [hxy₀, ← hout.bezout, hy_eq, hx_eq]
    have htk_le : tk ≤ y₀ := by nlinarith
    have hfac : (rk - x₀) * x₀ = (d * y₀) * (y₀ - tk) := by
      zify [hrk_gt.le, htk_le] at hlin' ⊢
      linarith
    have hdy_le : d * y₀ ≤ rk - x₀ :=
      Nat.le_of_dvd (by omega) (hcop_xdy.symm.dvd_of_dvd_mul_right ⟨y₀ - tk, hfac⟩)
    have hle_prod : (rk - x₀) * x₀ ≤ d * y₀ * y₀ := hfac ▸ Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hx0_le : x₀ ≤ y₀ := by nlinarith
    have : 2 * y₀ ^ 2 ≤ d * y₀ ^ 2 := by nlinarith
    nlinarith [hout.x_sq_lt, hx_eq]

/-- **Cornacchia's (1908) Complete `iff` Theorem:** for every prime `p` and `1 ≤ d < p`,
`x² + d y² = p` is solvable in `ℕ` iff some root `1 ≤ r < p` of `r² + d ≡ 0 (mod p)` causes
`cornacchia p d r` to output a verified solution. -/
theorem cornacchia_iff (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p) :
    (∃ x y : ℕ, x ^ 2 + d * y ^ 2 = p) ↔
      ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ p ∣ r ^ 2 + d ∧ (cornacchia p d r).isSome = true := by
  constructor
  · rintro ⟨x₀, y₀, hxy₀⟩
    obtain ⟨hx₀1, hy₀1⟩ := prime_sol_pos hp hd1 hdp hxy₀
    have : Fact p.Prime := ⟨hp⟩
    have hx₀_ne : (x₀ : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff x₀ p).mp (Nat.not_dvd_of_pos_of_lt hx₀1 (by nlinarith))
    have hy₀_ne : (y₀ : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff y₀ p).mp (Nat.not_dvd_of_pos_of_lt hy₀1 (by nlinarith))
    set rZ : ZMod p := (x₀ : ZMod p) * (y₀ : ZMod p)⁻¹
    have hrZ_ne : rZ ≠ 0 := mul_ne_zero hx₀_ne (inv_ne_zero hy₀_ne)
    have hr1 : 1 ≤ rZ.val := Nat.pos_of_ne_zero fun h0 =>
      hrZ_ne (by rw [← ZMod.natCast_zmod_val rZ, h0, Nat.cast_zero])
    have hdvd : p ∣ rZ.val ^ 2 + d := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hinv : (y₀ : ZMod p) * (y₀ : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hy₀_ne
      have hxyZ : (x₀ : ZMod p) ^ 2 + (d : ZMod p) * (y₀ : ZMod p) ^ 2 = 0 := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self] using
          congrArg (Nat.cast : ℕ → ZMod p) hxy₀
      linear_combination ((y₀ : ZMod p)⁻¹) ^ 2 * hxyZ -
        (d : ZMod p) * ((y₀ : ZMod p) * (y₀ : ZMod p)⁻¹ + 1) * hinv
    refine ⟨rZ.val, hr1, ZMod.val_lt rZ, hdvd, ?_⟩
    simp only [cornacchia,
      ite_eq_left (cornacchiaStep_eq_of_exists_sol hp hd1 hdp (ZMod.val_lt rZ) hdvd ⟨x₀, y₀, hxy₀⟩),
      Option.isSome_some]
  · rintro ⟨r, _, _, _, hsome⟩
    rcases Option.isSome_iff_exists.mp hsome with ⟨⟨x, y⟩, hxy⟩
    exact ⟨x, y, cornacchia_sound hxy⟩

/-- For `d ∈ {1, 2, 3}` and `d < p`, `cornacchiaStep p r` unconditionally solves `x² + d y² = p`
for every root `r < p` of `p ∣ r² + d`. -/
theorem cornacchiaStep_spec_of_le_three (hp : p.Prime) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (hdp : d < p) (hr : r < p) (hdvd : p ∣ r ^ 2 + d) :
    (cornacchiaStep p r).fst ^ 2 + d * (cornacchiaStep p r).snd ^ 2 = p := by
  obtain ⟨_, _, hout, m, hm⟩ := cornacchiaStep_invariants hp hd1 hdp hr hdvd
  set x := (cornacchiaStep p r).fst
  set y := (cornacchiaStep p r).snd
  have hm_pos : 1 ≤ m := by nlinarith [hout.one_le_x]
  have hm_le : m ≤ d := by nlinarith [hout.x_sq_lt, hout.y_sq_lt]
  have hdiag : d.Prime → m = d → x ^ 2 + d * y ^ 2 = p := fun hdP hmd => by
    obtain ⟨x', hx'⟩ := hdP.dvd_of_dvd_pow
      ((Nat.dvd_add_left (dvd_mul_right d (y ^ 2))).mp ⟨p, by nlinarith⟩ : d ∣ x ^ 2)
    exact cornacchiaStep_eq_of_exists_sol hp hd1 hdp hr hdvd ⟨y, x', by nlinarith⟩
  interval_cases d <;> interval_cases m
  · rw [hm, mul_one]
  · rw [hm, mul_one]
  · exact hdiag Nat.prime_two rfl
  · rw [hm, mul_one]
  · have := sq_mod_eight x
    have := sq_mod_eight y
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  · exact hdiag (by decide) rfl

end CornacchiaPrime

/-- Class-number-`2` obstruction at `(p, d) = (7, 5)`: `7 ∣ 3² + 5` yet `x² + 5 y² = 7` has no
solution and `cornacchia 7 5 3 = none`. -/
theorem cornacchia_seven_five_counterexample :
    7 ∣ 3 ^ 2 + 5 ∧ cornacchia 7 5 3 = none ∧ ¬ ∃ x y : ℕ, x ^ 2 + 5 * y ^ 2 = 7 := by
  have hstep : cornacchiaStep 7 3 = (1, 2) := by
    rw [cornacchiaStep, cornacchiaLoop, dite_eq_left (by decide), cornacchiaLoop,
      dite_eq_right (by decide)]
  refine ⟨by decide, ?_, ?_⟩
  · simp only [cornacchia, hstep]
    decide
  · rintro ⟨x, y, hxy⟩
    have : y ≤ 1 := by nlinarith
    have : x ≤ 2 := by nlinarith
    interval_cases y <;> interval_cases x <;> omega

/-! ### Exact prime representations `x² + d y² = p` for `d ∈ {1, 2, 3}` -/

private theorem isSquare_neg_three_zmod {p : ℕ} (hp : p.Prime) (hp3mod : p % 3 = 1) :
    IsSquare (-((3 : ℕ) : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hleg : legendreSym p (-(3 : ℕ)) = 1 := by
    rw [legendreSym.at_neg hp2 (3 : ℕ), ZMod.χ₄_eq_neg_one_pow (hp.eq_two_or_odd.resolve_left hp2),
      legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) hp2,
      ← mul_assoc, show (3 : ℕ) / 2 = 1 by decide, one_mul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul, legendreSym.mod 3 p,
      show (p : ℤ) % (3 : ℕ) = 1 by exact_mod_cast hp3mod, legendreSym.at_one]
  have hm3_ne : ((-(3 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg, neg_ne_zero]
    exact mod_cast ZMod.prime_ne_zero p 3 (by omega)
  simpa only [Int.cast_neg, Int.cast_natCast] using (legendreSym.eq_one_iff p hm3_ne).mp hleg

private theorem prime_sq_add_mul_sq_unique {p d x₁ y₁ x₂ y₂ : ℕ} (hp : p.Prime)
    (hd1 : 1 ≤ d) (h1 : x₁ ^ 2 + d * y₁ ^ 2 = p) (h2 : x₂ ^ 2 + d * y₂ ^ 2 = p) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (d = 1 ∧ x₁ = y₂ ∧ y₁ = x₂) := by
  by_cases hdp : d < p
  · obtain ⟨hx₁, hy₁⟩ := prime_sol_pos hp hd1 hdp h1
    rcases prime_form_cross_dichotomy hp hd1 hdp h2 hx₁ hy₁ (by nlinarith) (by nlinarith)
        (by omega : x₁ ^ 2 + d * y₁ ^ 2 = p * 1) with ⟨_, hy_sq⟩ | ⟨hsum, rfl | ⟨hd2, hx_eq, hy_eq⟩⟩
    · have hy_eq : y₁ = y₂ := Nat.pow_left_injective (by decide : 2 ≠ 0) (by linarith)
      exact Or.inl ⟨Nat.pow_left_injective (by decide : 2 ≠ 0) (by nlinarith), hy_eq⟩
    · refine Or.inr ⟨rfl, ?_⟩
      zify at h1 h2 hsum ⊢
      have hsq : ((x₁ : ℤ) - y₂) ^ 2 + ((y₁ : ℤ) - x₂) ^ 2 = 0 := by
        linear_combination h1 + h2 - 2 * hsum
      exact ⟨by nlinarith, by nlinarith⟩
    · exfalso
      have : d * p = x₁ ^ 2 + d * y₁ ^ 2 := by
        rw [← h2, hx_eq, hy_eq]
        ring
      nlinarith [h1, hp.pos]
  · left
    have hsol : ∀ x y : ℕ, x ^ 2 + d * y ^ 2 = p → x = 0 ∧ y = 1 := fun x y h => by
      have hy : 1 ≤ y := Nat.pos_of_ne_zero fun hy0 => by
        subst hy0
        exact hp.not_isSquare ⟨x, by nlinarith⟩
      have hdy : d ≤ d * y ^ 2 := Nat.le_mul_of_pos_right d (Nat.one_le_pow 2 y hy)
      have hy2 : y ^ 2 = 1 := by nlinarith [hp.pos]
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨rfl, rfl⟩ := hsol x₁ y₁ h1
    obtain ⟨rfl, rfl⟩ := hsol x₂ y₂ h2
    exact ⟨rfl, rfl⟩

private theorem exists_prime_rep_of_isSquare {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d)
    (hd3 : d ≤ 3) (hdp : d < p) (hroot : IsSquare (-(d : ZMod p))) :
    ∃ x y : ℕ, x ^ 2 + d * y ^ 2 = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨rZ, hrZ⟩ := hroot
  have hdvd : p ∣ rZ.val ^ 2 + d := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hrZ, neg_add_cancel]
  exact ⟨_, _, cornacchiaStep_spec_of_le_three hp hd1 hd3 hdp (ZMod.val_lt rZ) hdvd⟩

/-- Fermat's two-square `iff` with swap uniqueness: `p = x² + y² ↔ p = 2 ∨ p % 4 = 1`. -/
theorem prime_eq_sq_add_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + y ^ 2 = p) ↔ p = 2 ∨ p % 4 = 1) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + y₁ ^ 2 = p → x₂ ^ 2 + y₂ ^ 2 = p →
      (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  refine ⟨⟨?_, ?_⟩, fun x₁ y₁ x₂ y₂ h1 h2 =>
    (prime_sq_add_mul_sq_unique hp le_rfl (by simpa only [one_mul] using h1)
      (by simpa only [one_mul] using h2)).imp id And.right⟩
  · rintro ⟨x, y, hxy⟩
    have := sq_mod_eight x
    have := sq_mod_eight y
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  · rintro (rfl | hp4)
    · exact ⟨1, 1, by norm_num⟩
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨x, y, hxy⟩ := exists_prime_rep_of_isSquare hp le_rfl (by decide) hp.one_lt
        (by simpa only [Nat.cast_one] using ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
      exact ⟨x, y, by simpa only [one_mul] using hxy⟩

/-- `p = x² + 2 y² ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3`, with strict uniqueness in `ℕ × ℕ`. -/
theorem prime_eq_sq_add_two_mul_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = p) ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + 2 * y₁ ^ 2 = p → x₂ ^ 2 + 2 * y₂ ^ 2 = p →
      x₁ = x₂ ∧ y₁ = y₂ := by
  have := hp.two_le
  refine ⟨⟨?_, ?_⟩, fun x₁ y₁ x₂ y₂ h1 h2 =>
    (prime_sq_add_mul_sq_unique hp (by decide) h1 h2).resolve_right (by omega)⟩
  · rintro ⟨x, y, hxy⟩
    have := sq_mod_eight x
    have := sq_mod_eight y
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  · rintro (rfl | hp8)
    · exact ⟨0, 1, by norm_num⟩
    · have : Fact p.Prime := ⟨hp⟩
      exact exists_prime_rep_of_isSquare hp (by decide) (by decide) (by omega)
        (by simpa only [Nat.cast_ofNat] using (ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr hp8)

/-- `p = x² + 3 y² ↔ p = 3 ∨ p % 3 = 1`, with strict uniqueness in `ℕ × ℕ`. -/
theorem prime_eq_sq_add_three_mul_sq_iff_and_unique {p : ℕ} (hp : p.Prime) :
    ((∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = p) ↔ p = 3 ∨ p % 3 = 1) ∧
    ∀ x₁ y₁ x₂ y₂ : ℕ, x₁ ^ 2 + 3 * y₁ ^ 2 = p → x₂ ^ 2 + 3 * y₂ ^ 2 = p →
      x₁ = x₂ ∧ y₁ = y₂ := by
  have := hp.two_le
  refine ⟨⟨?_, ?_⟩, fun x₁ y₁ x₂ y₂ h1 h2 =>
    (prime_sq_add_mul_sq_unique hp (by decide) h1 h2).resolve_right (by omega)⟩
  · rintro ⟨x, y, hxy⟩
    have := sq_mod_three x
    by_cases h3 : p % 3 = 0
    · exact Or.inl
        ((hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3)).resolve_left (by decide)).symm
    · exact Or.inr (by omega)
  · rintro (rfl | hp3mod)
    · exact ⟨0, 1, by norm_num⟩
    · exact exists_prime_rep_of_isSquare hp (by decide) le_rfl (by omega)
        (isSquare_neg_three_zmod hp hp3mod)

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
