/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic

/-!
# Conjugates of roots over a finite field

If `β` is a root of a polynomial `g` with coefficients in a finite field `K` of `q` elements,
then so is `β ^ (q ^ j)` for every `j`: the conjugates of a root are roots
[Roth, *Introduction to Coding Theory*, Problem 3.30, p. 82][Roth2006]
(`Cslib.eval₂_pow_card_pow_eq_zero`). It follows from the identity
`g (β ^ (q ^ j)) = g (β) ^ (q ^ j)` (`Cslib.eval₂_pow_card_pow`), the argument in the proof of
[Lidl and Niederreiter, *Finite Fields*, 2nd ed., Theorem 2.14, p. 52][LidlNiederreiter1997]: the
`q ^ j`-th power map is a ring homomorphism in characteristic `p` that fixes `K`. It is proved
from Mathlib's Frobenius algebra homomorphism `FiniteField.frobeniusAlgHom`. Here `β` may lie in
any commutative ring `R` receiving a ring homomorphism from `K`, not only in an extension field.
When `α ^ n = 1`, one root `α ^ b` therefore certifies every `α ^ e` with
`e ≡ b * q ^ r [MOD n]` (`Cslib.eval₂_pow_eq_zero_of_modEq`).

## Main results

* `Cslib.eval₂_pow_card_pow`: evaluation commutes with the `|K| ^ j`-th power map.
* `Cslib.eval₂_pow_card_pow_eq_zero`: the conjugates of a root are roots.
* `Cslib.eval₂_pow_eq_zero_of_modEq`: a root certifies its cyclotomic coset.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed.
-/

public section

namespace Cslib

open Polynomial

/-- **Frobenius commutes with evaluation.** For a polynomial `g` over a finite field `K` and any
`β` in a commutative ring receiving `K`, `g (β ^ (|K| ^ j)) = g (β) ^ (|K| ^ j)`. -/
theorem eval₂_pow_card_pow {K R : Type*} [Field K] [Fintype K] [CommRing R]
    (ι : K →+* R) (g : K[X]) (β : R) (j : ℕ) :
    eval₂ ι (β ^ Fintype.card K ^ j) g = eval₂ ι β g ^ Fintype.card K ^ j := by
  let _ := ι.toAlgebra
  have h := aeval_algHom_apply (FiniteField.frobeniusAlgHom K R ^ j) β g
  rwa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] at h

/-- **The conjugates of a root are roots** [Roth, *Introduction to Coding Theory*,
Problem 3.30][Roth2006]: if `β` is a root of a polynomial `g` over a finite field `K`, then so is
`β ^ (|K| ^ j)` for every `j`, wherever `K` maps. -/
theorem eval₂_pow_card_pow_eq_zero {K R : Type*} [Field K] [Fintype K] [CommRing R]
    (ι : K →+* R) {g : K[X]} {β : R} (h : eval₂ ι β g = 0) (j : ℕ) :
    eval₂ ι (β ^ Fintype.card K ^ j) g = 0 := by
  rw [eval₂_pow_card_pow, h, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

/-- One root of `g` certifies its cyclotomic coset: if `α ^ n = 1` and `α ^ b` is a root, so is
`α ^ e` for every `e ≡ b * |K| ^ r` modulo `n`. -/
theorem eval₂_pow_eq_zero_of_modEq {K R : Type*} [Field K] [Fintype K] [CommRing R]
    (ι : K →+* R) {g : K[X]} {α : R} {n b e r : ℕ} (hα : α ^ n = 1)
    (h : eval₂ ι (α ^ b) g = 0) (hmod : b * Fintype.card K ^ r ≡ e [MOD n]) :
    eval₂ ι (α ^ e) g = 0 := by
  have conj := eval₂_pow_card_pow_eq_zero ι h r
  rwa [← pow_mul, pow_eq_pow_of_modEq hmod hα] at conj

end Cslib
