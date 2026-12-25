/-
Copyright (c) 2026 Abdulrahman Diaa, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Negacyclic.Map
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Negacyclic Monomials `X^e mod (X^d + 1)`

Formalizes the monomials `negacyclicMonomial e = X^e mod (X^d + 1)` and generator
`negacyclicX = negacyclicMonomial 1` in `Negacyclic R d`, extracted from
`CslibFrontier.Crypto.Computational.RLWE.Automorphism` for shared use across RLWE, FHE, PIR, and
negacyclic ring embeddings.

## Main definitions

* `Cslib.Negacyclic.negacyclicMonomial`: negacyclic power `X^e mod (X^d + 1)` in `Negacyclic R d`.
* `Cslib.Negacyclic.negacyclicX`: the indeterminate `X mod (X^d + 1)` (equal to `-1` at `d = 1`).

## Main results

* `Cslib.Negacyclic.mul_negacyclicX_coeffs`: coefficient shift law for left multiplication by
  `negacyclicX` over any ring `R` and any `d : ℕ`.
* `Cslib.Negacyclic.negacyclicMonomial_eq_pow`, `Cslib.Negacyclic.negacyclicMonomial_add`,
  `Cslib.Negacyclic.negacyclicX_pow_d`, `Cslib.Negacyclic.negacyclicX_pow_two_mul_d`,
  `Cslib.Negacyclic.negacyclicMonomial_add_d`, `Cslib.Negacyclic.negacyclicMonomial_mod_two_mul`:
  power, periodicity, and anti-periodicity identities for `negacyclicMonomial`.
* `Cslib.Negacyclic.mapPoly_negacyclicMonomial`,
  `Cslib.Negacyclic.eq_sum_coeffs_smul_negacyclicMonomial`,
  `Cslib.Negacyclic.abs_negacyclicMonomial_mul_le`,
  `Cslib.Negacyclic.coeffs_negacyclicMonomial_two_mul_sub_mul`: coefficient-map commutation,
  monomial basis expansion, `ℓ_∞` bound preservation over `ℤ`, and down-shift coefficient formula
  for multiplication by `X^{2d - s}`.
-/

public section

namespace Cslib.Negacyclic

open Cslib

/-- The monomial `X^e mod (X^d + 1)` in `Negacyclic R d`: coefficient `(-1)^(e / d)` at degree
`e % d` and `0` elsewhere. -/
@[expose] def negacyclicMonomial {R : Type*} [Ring R] {d : ℕ} (e : ℕ) :
    Negacyclic R d :=
  Negacyclic.ofCoeffs fun i => if e % d = i.val then (-1 : R) ^ (e / d) else 0

@[simp] theorem coeffs_negacyclicMonomial {R : Type*} [Ring R] {d : ℕ}
    (e : ℕ) (i : Fin d) :
    (negacyclicMonomial (R := R) (d := d) e).coeffs i =
      if e % d = i.val then (-1 : R) ^ (e / d) else 0 := rfl

/-- The indeterminate `X mod (X^d + 1)` in `Negacyclic R d` (equal to `-1` when `d = 1`). -/
@[expose] def negacyclicX {R : Type*} [Ring R] {d : ℕ} : Negacyclic R d :=
  negacyclicMonomial 1

@[simp] theorem negacyclicMonomial_zero {R : Type*} [Ring R] {d : ℕ} :
    negacyclicMonomial (R := R) (d := d) 0 = 1 := by
  ext i
  simp only [coeffs_negacyclicMonomial, Nat.zero_mod, Nat.zero_div, pow_zero,
    Negacyclic.coeffs_one]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi.symm, ite_eq_left hi]
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi]

/-- Coefficient formula for left multiplication by `negacyclicX` in `Negacyclic R d` over any
ring `R` and any `d : ℕ`: `(X * p)_0 = -p_{d - 1}` and `(X * p)_q = p_{q - 1}` for `q > 0`. -/
theorem mul_negacyclicX_coeffs {R : Type*} [Ring R] {d : ℕ}
    (p : Negacyclic R d) (q : Fin d) :
    (negacyclicX * p).coeffs q =
      if q.val = 0 then -p.coeffs ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt q.isLt) Nat.zero_lt_one⟩
      else p.coeffs ⟨q.val - 1, by omega⟩ := by
  have hd : 0 < d := Nat.zero_lt_of_lt q.isLt
  simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, negacyclicX]
  by_cases hd1 : d = 1
  · subst hd1
    have hq0 : q.val = 0 := by omega
    rw [Finset.sum_eq_single q]
    · simp only [rotMatrix, Matrix.of_apply, le_refl, ↓reduceDIte, Nat.sub_self,
        coeffs_negacyclicMonomial, Nat.mod_one, Nat.div_one, pow_one, ↓reduceIte, neg_one_mul,
        ite_eq_left hq0]
      exact congrArg (fun j => -p.coeffs j) (Fin.ext hq0)
    · intro u _ hu
      exact absurd (Fin.ext (by omega)) hu
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · have h1lt : 1 < d := by omega
    let u₀ : Fin d := if h0 : q.val = 0 then ⟨d - 1, by omega⟩ else ⟨q.val - 1, by omega⟩
    rw [Finset.sum_eq_single u₀]
    · by_cases h0 : q.val = 0
      · simp only [u₀, dite_eq_left h0, ite_eq_left h0, rotMatrix, Matrix.of_apply,
          dite_eq_right (by omega : ¬ d - 1 ≤ q.val), coeffs_negacyclicMonomial,
          Nat.mod_eq_of_lt h1lt, Nat.div_eq_of_lt h1lt, pow_zero,
          ite_eq_left (by omega : 1 = d + q.val - (d - 1)), neg_one_mul]
      · simp only [u₀, dite_eq_right h0, ite_eq_right h0, rotMatrix, Matrix.of_apply,
          dite_eq_left (by omega : q.val - 1 ≤ q.val), coeffs_negacyclicMonomial,
          Nat.mod_eq_of_lt h1lt, Nat.div_eq_of_lt h1lt, pow_zero,
          ite_eq_left (by omega : 1 = q.val - (q.val - 1)), one_mul]
    · intro u _ hu
      simp only [rotMatrix, Matrix.of_apply, coeffs_negacyclicMonomial,
        Nat.mod_eq_of_lt h1lt, Nat.div_eq_of_lt h1lt, pow_zero]
      have hu0 : u₀.val = if q.val = 0 then d - 1 else q.val - 1 := by
        dsimp only [u₀]
        split_ifs <;> rfl
      have hne : u.val ≠ if q.val = 0 then d - 1 else q.val - 1 :=
        hu0 ▸ fun h => hu (Fin.ext h)
      by_cases huq : u.val ≤ q.val
      · have hne1 : 1 ≠ q.val - u.val := by
          split_ifs at hne <;> omega
        rw [dite_eq_left huq, ite_eq_right hne1, zero_mul]
      · have hne1 : 1 ≠ d + q.val - u.val := by
          split_ifs at hne <;> omega
        rw [dite_eq_right huq, ite_eq_right hne1, neg_zero, zero_mul]
    · intro hu
      exact absurd (Finset.mem_univ u₀) hu

private theorem negacyclicMonomial_succ {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    negacyclicMonomial (R := R) (d := d) (e + 1) = negacyclicMonomial e * negacyclicX := by
  ext i
  have hpos : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [mul_comm, mul_negacyclicX_coeffs]
  simp only [coeffs_negacyclicMonomial]
  by_cases hd1 : d = 1
  · subst hd1
    have hi0 : i.val = 0 := by omega
    rw [ite_eq_left hi0, Nat.mod_one, Nat.div_one, Nat.mod_one, Nat.div_one,
      ite_eq_left hi0.symm, ite_eq_left rfl, pow_succ]
    ring
  · have h1lt : 1 < d := by omega
    have hm : e % d < d := Nat.mod_lt e hpos
    have hdiv : (e + 1) / d = e / d + if d ≤ e % d + 1 then 1 else 0 := by
      simpa only [Nat.div_eq_of_lt h1lt, Nat.mod_eq_of_lt h1lt, add_zero] using
        Nat.add_div (a := e) (b := 1) hpos
    by_cases hwrap : e % d + 1 = d
    · have hmod : (e + 1) % d = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt, hwrap, Nat.mod_self]
      rw [hmod, hdiv, ite_eq_left (show d ≤ e % d + 1 by omega)]
      by_cases hi0 : i.val = 0
      · rw [ite_eq_left hi0, ite_eq_left hi0.symm, ite_eq_left (by omega : e % d = d - 1),
          pow_succ]
        ring
      · rw [ite_eq_right hi0, ite_eq_right (Ne.symm hi0), ite_eq_right (by omega)]
    · have hmod : (e + 1) % d = e % d + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hdiv, ite_eq_right (show ¬ d ≤ e % d + 1 by omega), add_zero]
      by_cases hi0 : i.val = 0
      · rw [ite_eq_left hi0, ite_eq_right (by omega), ite_eq_right (by omega), neg_zero]
      · rw [ite_eq_right hi0]
        simp only [show (e % d + 1 = i.val) ↔ (e % d = i.val - 1) by omega]

theorem negacyclicMonomial_eq_pow {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    negacyclicMonomial (R := R) (d := d) e = negacyclicX ^ e := by
  induction e with
  | zero => simp only [negacyclicMonomial_zero, pow_zero]
  | succ e ih => rw [negacyclicMonomial_succ, ih, pow_succ]

theorem negacyclicMonomial_add {R : Type*} [CommRing R] {d : ℕ} (e₁ e₂ : ℕ) :
    negacyclicMonomial (R := R) (d := d) (e₁ + e₂) =
      negacyclicMonomial e₁ * negacyclicMonomial e₂ := by
  rw [negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, pow_add]

theorem negacyclicX_pow_d {R : Type*} [CommRing R] {d : ℕ} :
    negacyclicX (R := R) (d := d) ^ d = -1 := by
  rw [← negacyclicMonomial_eq_pow]
  ext i
  have hpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [coeffs_negacyclicMonomial, Nat.mod_self, Nat.div_self hpos,
    pow_one, Negacyclic.coeffs_neg, Pi.neg_apply, Negacyclic.coeffs_one]
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi.symm, ite_eq_left hi]
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi, neg_zero]

theorem negacyclicX_pow_two_mul_d {R : Type*} [CommRing R] {d : ℕ} :
    negacyclicX (R := R) (d := d) ^ (2 * d) = 1 := by
  rw [mul_comm, pow_mul, negacyclicX_pow_d]
  ring

theorem negacyclicMonomial_add_d {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    negacyclicMonomial (R := R) (d := d) (e + d) = -negacyclicMonomial e := by
  rw [negacyclicMonomial_add, negacyclicMonomial_eq_pow d, negacyclicX_pow_d, mul_neg_one]

theorem negacyclicMonomial_mod_two_mul {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    negacyclicMonomial (R := R) (d := d) (e % (2 * d)) = negacyclicMonomial e := by
  conv_rhs => rw [← Nat.div_add_mod e (2 * d)]
  rw [negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, pow_add, pow_mul,
    negacyclicX_pow_two_mul_d, one_pow, one_mul]

theorem mapPoly_negacyclicMonomial {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (e : ℕ) :
    mapPoly f (negacyclicMonomial (d := d) e) = negacyclicMonomial e := by
  ext i
  simp only [coeffs_mapPoly, coeffs_negacyclicMonomial]
  split_ifs
  · rw [map_pow, map_neg, map_one]
  · exact map_zero f

theorem eq_sum_coeffs_smul_negacyclicMonomial {R : Type*} [CommRing R] {d : ℕ}
    (p : Negacyclic R d) :
    p = ∑ j : Fin d, p.coeffs j • negacyclicMonomial j.val := by
  ext i
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_negacyclicMonomial, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt, ↓reduceIte, pow_zero, mul_one]
  · intro j _ hji
    have hne : j.val % d ≠ i.val := by
      rw [Nat.mod_eq_of_lt j.isLt]
      exact fun h => hji (Fin.ext h)
    rw [ite_eq_right hne, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Multiplication by any negacyclic monomial `X^e` preserves `ℓ_∞` coefficient bounds over `ℤ`. -/
theorem abs_negacyclicMonomial_mul_le {d : ℕ} (e : ℕ)
    {p : Negacyclic ℤ d} {B : ℤ} (hp : ∀ j, |p.coeffs j| ≤ B) (i : Fin d) :
    |(negacyclicMonomial e * p).coeffs i| ≤ B := by
  have hpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, rotMatrix, Matrix.of_apply]
    split_ifs
    · exact hp _
    · simpa only [abs_neg] using hp _
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    rw [coeffs_negacyclicMonomial, ite_eq_right hne, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- Coefficient formula for shifting a negacyclic polynomial down by `X^{2d - s}` (`s ≤ d`):
moves coefficient `i + s` to index `i` without sign change when `i + s < d`, and negates the
wrapped tail coefficient `i + s - d` otherwise. -/
theorem coeffs_negacyclicMonomial_two_mul_sub_mul {R : Type*} [CommRing R] {d s : ℕ}
    (hsd : s ≤ d) (q : Negacyclic R d) (i : Fin d) :
    (negacyclicMonomial (2 * d - s) * q).coeffs i =
      if h : i.val + s < d then
        q.coeffs ⟨i.val + s, h⟩
      else
        -q.coeffs ⟨i.val + s - d, by omega⟩ := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [Nat.sub_zero, negacyclicMonomial_eq_pow, negacyclicX_pow_two_mul_d, one_mul,
      dite_eq_left (by omega : i.val + 0 < d)]
    rfl
  · by_cases hsd' : s = d
    · rw [show 2 * d - s = d by omega, negacyclicMonomial_eq_pow, negacyclicX_pow_d, neg_one_mul,
        dite_eq_right (by omega : ¬ (i.val + s < d)), Negacyclic.coeffs_neg, Pi.neg_apply]
      exact congrArg (fun x => -q.coeffs x) (Fin.ext (by omega : i.val = i.val + s - d))
    · have hmod : (2 * d - s) % d = d - s := by
        rw [show 2 * d - s = d + (d - s) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (2 * d - s) / d = 1 := by
        rw [show 2 * d - s = d + (d - s) by omega, Nat.add_div_left _ (by omega),
          Nat.div_eq_of_lt (by omega)]
      let j₀ : Fin d := ⟨d - s, by omega⟩
      rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single j₀]
      · simp only [coeffs_negacyclicMonomial, hmod, hdiv, j₀, ↓reduceIte, pow_one, rotMatrix,
          Matrix.of_apply]
        by_cases hlt : i.val + s < d
        · rw [dite_eq_right (by omega : ¬ (d - s ≤ i.val)), dite_eq_left hlt, neg_mul_neg, mul_one]
          exact congrArg q.coeffs (Fin.ext (by omega : d + i.val - (d - s) = i.val + s))
        · rw [dite_eq_left (by omega : d - s ≤ i.val), dite_eq_right hlt, mul_neg_one]
          exact congrArg (fun x => -q.coeffs x)
            (Fin.ext (by omega : i.val - (d - s) = i.val + s - d))
      · intro j _ hj
        have hne : d - s ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [coeffs_negacyclicMonomial, hmod, hne]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj

end Cslib.Negacyclic
