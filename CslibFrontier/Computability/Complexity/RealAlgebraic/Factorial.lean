/-
Copyright (c) 2026 lean-canny contributors and Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Products
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.NatCast
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Tactic.PolyTime

/-!
# Factorials modulo a prime from binary indices

`factorialResidue` computes a factorial modulo the supplied modulus without constructing
that factorial. The binary index gives a polynomial-size enumeration width, and the existing
uniform prime-field product evaluator supplies an `F_3` certificate. Algebraic correctness
and inversion hold at primes, with invertibility restricted to indices below the prime.
Taking a factorial ratio gives descending factorial residues at the same counting level.

Adapted from
[lean-canny's factorial evaluator](https://github.com/edemaine/lean-canny/blob/970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/CountingHierarchy/Factorial.lean)
and `FallingFactorial` at the same revision.
-/

public section

namespace Cslib.Complexity.RealAlgebraic

open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-- A binary-width product with one outside the factorial range. -/
@[expose] noncomputable def factorialResidue (p j : ℕ) : ℕ :=
  primeFieldProduct p j.size (fun w =>
    if BitString.binaryValue w < j then BitString.binaryValue w + 1 else 1)

/-- The argument's binary size bounds the enumeration width; no factorial
or exponentially long list is passed to the realizing machine. -/
theorem factorialResidue_mem :
    (fun q : ℕ × ℕ => factorialResidue q.1 q.2) ∈
      CountingFunction 3 (encProd encNat encNat) encNat := by
  unfold factorialResidue
  refine CountingFunction.primeFieldProduct_mem (a := 0) (Decoder.pair Decoder.nat Decoder.nat)
    (CountingFunction.of_polyTime (show ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        if BitString.binaryValue p.2 < p.1.2 then BitString.binaryValue p.2 + 1 else 1)
      (encProd (encProd encNat encNat) encBits) encNat by polytime)) ?_ ?_
  · polytime
  · polytime

/-- The total evaluator is the true factorial residue at every prime. -/
theorem factorialResidue_cast {p : ℕ} [Fact p.Prime] (j : ℕ) :
    (factorialResidue p j : ZMod p) = (j.factorial : ZMod p) := by
  rw [factorialResidue, primeFieldProduct_spec, Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod]
  simp only [Nat.cast_ite, Nat.cast_one]
  exact congrArg Additive.toMul (BitString.sum_binaryValue_lt (M := Additive (ZMod p))
    (Nat.lt_size_self j).le fun i => Additive.ofMul ((i + 1 : ℕ) : ZMod p))

/-- Factorials below the prime are invertible, including zero factorial. -/
theorem factorialResidue_ne_zero {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j < p) :
    (factorialResidue p j : ZMod p) ≠ 0 := by
  rw [factorialResidue_cast]
  exact isUnit_iff_ne_zero.mp ((IsUnit.natCast_factorial_iff_of_charP p).mpr hj)

/-- Modular powering supplies the inverse denominator without integer division
by the potentially enormous factorial. -/
theorem factorialResidue_inverse {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j < p) :
    (powMod p (factorialResidue p j) (p - 2) : ZMod p) =
      (j.factorial : ZMod p)⁻¹ := by
  rw [powMod_of_ne_zero (Fact.out : p.Prime).ne_zero, ZMod.natCast_mod,
    Nat.cast_pow, Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv (factorialResidue_ne_zero hj),
    factorialResidue_cast]

/-- A descending factorial modulo the supplied modulus, returning zero above its index. -/
@[expose] noncomputable def descFactorialResidue (p i k : ℕ) : ℕ :=
  if k ≤ i then
    (factorialResidue p i * powMod p (factorialResidue p (i - k)) (p - 2)) % p
  else 0

/-- Both factorials and the modular inverse are computed at the same counting level. -/
theorem descFactorialResidue_mem {α : Type} {enc : α ↪ List Bool}
    {p i k : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hi : ComputableInPolyTime i enc encNat)
    (hk : ComputableInPolyTime k enc encNat) :
    (fun w => descFactorialResidue (p w) (i w) (k w)) ∈ CountingFunction 3 enc encNat :=
  open CountingFunction in by
  have hnum := preprocess factorialResidue_mem (g := fun w => (p w, i w)) (by polytime)
  have hden := preprocess factorialResidue_mem (g := fun w => (p w, i w - k w)) (by polytime)
  have hinv := powMod (of_polyTime hp) hden (of_polyTime (f := fun w => p w - 2) (by polytime))
  have hval := nat_mod (nat_mul hnum hinv) (of_polyTime hp)
  simpa only [descFactorialResidue, decide_eq_true_eq, Function.comp_apply] using
    ite (of_polyTime (f := fun w => decide (k w ≤ i w)) (by polytime)) hval
      (of_polyTime (f := fun _ : α => (0 : ℕ)) (by polytime))

/-- Below the prime, the evaluator agrees with the descending factorial for every order. -/
theorem descFactorialResidue_cast {p i k : ℕ} [Fact p.Prime] (hi : i < p) :
    (descFactorialResidue p i k : ZMod p) = (i.descFactorial k : ZMod p) := by
  by_cases hk : k ≤ i
  · have hlt := (Nat.sub_le i k).trans_lt hi
    rw [descFactorialResidue, ite_eq_left hk, ZMod.natCast_mod, Nat.cast_mul,
      factorialResidue_cast, factorialResidue_inverse hlt]
    have hfac : ((i - k).factorial : ZMod p) ≠ 0 :=
      factorialResidue_cast (p := p) (i - k) ▸ factorialResidue_ne_zero hlt
    rw [mul_inv_eq_iff_eq_mul₀ hfac, mul_comm, ← Nat.cast_mul]
    exact congrArg Nat.cast (Nat.factorial_mul_descFactorial hk).symm
  · simp only [descFactorialResidue, ite_eq_right hk,
      Nat.descFactorial_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero]

end Cslib.Complexity.RealAlgebraic
