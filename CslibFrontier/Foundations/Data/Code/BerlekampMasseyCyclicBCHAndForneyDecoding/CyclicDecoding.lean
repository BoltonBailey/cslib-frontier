/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Decoding polynomial codes with consecutive roots

`bmForneyDecode` corrects words that satisfy the parity checks `IsAlternantBCHWord` at given
locators. This module supplies those checks for the polynomial codes `cyclicCodeOfGen n g`, the
words of length `n` whose polynomial is a multiple of `g`: if `g` vanishes at `2 * t` consecutive
powers `α ^ b, …, α ^ (b + 2 * t - 1)` of an element `α` whose multiplicative order is finite and
at least the length `n`, then the decoder with locators `1, α, …, α ^ (n - 1)` corrects every
pattern of at most `t` errors in every codeword. In terms of a designed distance `d`, that is
`d - 1` consecutive roots, the decoder corrects `⌊(d - 1) / 2⌋` errors.

The code is defined by divisibility alone. It is cyclic when `g` divides `X ^ n - 1`, which is not
assumed: over `ZMod 7` with `n = 4`, `α = 3`, `b = 0`, `t = 1` and `g = (X - 1) * (X - 3)`, the
word of `X * g` is in the code and its cyclic shift `cyclicShiftWord`, with polynomial
`X ^ 2 * g - (X ^ 4 - 1)`, is not. Conventional Reed–Solomon codes (`g` the product of the
`X - α ^ (b + j)` over the field of `α`, with `α` of order `n`) and BCH codes (`g` the polynomial
of least degree over a subfield vanishing at the same powers, with `α` of order `n`) are
instances.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.bmForneyDecode_eq_of_mem_cyclicCodeOfGen`: correctness of
  `bmForneyDecode` on `cyclicCodeOfGen n g` when `g` has `2 * t` consecutive roots.

## Relation to the source

Roth [Roth2006] describes the decoder for generalized Reed–Solomon codes (Chapter 6) and notes in
Example 6.1 that for a conventional Reed–Solomon code the syndromes are the values of the
received polynomial at the roots `α ^ b, …, α ^ (b + d - 2)` of the code. The statement here
differs as follows.

* The symbols may lie in a subfield: the codeword has entries in `F`, the roots and the errors
  lie in a field `E` receiving `F`, and the decoder runs over `E`. This covers BCH codes, which
  Roth defines as the words over `F` of a Reed–Solomon code over an extension field (Section 5.6).
* `g` is any polynomial over `F` vanishing at the consecutive powers, not necessarily the product
  of the corresponding linear factors, and it need not divide `X ^ n - 1`.
* The order of `α` may exceed `n`, which covers codes shortened in their high coefficients. It
  must be finite: Mathlib's `orderOf α` is `0` for an element of infinite order, so the hypothesis
  `n ≤ orderOf α` excludes such `α` when `n > 0`, although their powers are distinct.
* `F` and `E` are arbitrary fields, where Roth's are finite.
* The exponent `b` is a natural number, where Roth allows any integer. For `α` of finite order
  this loses nothing, since every integer exponent has a natural representative.
* The symbols may be listed in any order: `order` is a permutation of the coefficient positions,
  applied to the word and to the locators alike.
* The decoder is the library's `bmForneyDecode`, which solves the key equation with the
  Berlekamp–Massey algorithm (Roth, Section 6.7) where Roth's summary uses Euclid's algorithm,
  and which returns the corrected word where Roth's algorithm returns the error word.
* Roth's code has `d - 1` consecutive roots and corrects `⌊(d - 1) / 2⌋` errors. Here the number
  of roots used is `2 * t`: take `t = ⌊(d - 1) / 2⌋`; when `d - 1` is odd the last root is unused.
* The error bound is `Cslib.Code.BerlekampMasseyBCHForney.cyclicWordWeight`, the number of
  nonzero symbols of the error word, as in `bmForneyDecode_eq_of_weight_le`.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open Polynomial

variable {F E : Type*} [Field F] [Field E] {n b t : ℕ} {α : E}

/-- A word of `cyclicCodeOfGen n g` satisfies the parity checks at the powers of `α` at which
`g` vanishes, in any ordering of its symbols. -/
private theorem isAlternantBCHWord_of_mem_cyclicCodeOfGen (ι : F →+* E)
    (order : Equiv.Perm (Fin n)) {g : F[X]} (hroots : ∀ j < 2 * t, eval₂ ι (α ^ (b + j)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) :
    IsAlternantBCHWord (fun i => α ^ (order i).val) b t (fun i => ι (c (order i))) := by
  intro j
  have hz := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero ι _ ((mem_cyclicCodeOfGen_iff g c).mp hc)
    (hroots j.val j.isLt)
  simp only [wordToPolyF, eval₂_finsetSum, eval₂_monomial] at hz
  rw [← hz]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Equiv.sum_comp order fun i => ι (c i) * (α ^ (b + j.val)) ^ i.val)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- **Decoding polynomial codes with consecutive roots.** Let `g` be a polynomial over `F` that
vanishes at `α ^ (b + j)` for all `j < 2 * t`, where `α` lies in a field `E` receiving `F` and has
finite multiplicative order at least `n` (`orderOf α` is `0` when the order is infinite). Then
`bmForneyDecode` with locators `α ^ i` recovers every word of `cyclicCodeOfGen n g` from any word
that differs from it in at most `t` symbols. The symbols may be listed in any order `order`, and
the errors may take values in `E`. -/
theorem bmForneyDecode_eq_of_mem_cyclicCodeOfGen [DecidableEq E] (ι : F →+* E)
    (order : Equiv.Perm (Fin n)) (hn : n ≤ orderOf α) {g : F[X]}
    (hroots : ∀ j < 2 * t, eval₂ ι (α ^ (b + j)) g = 0) {c : Fin n → F}
    (hc : c ∈ cyclicCodeOfGen n g) {e : Fin n → E} (he : cyclicWordWeight e ≤ t) :
    bmForneyDecode (fun i => α ^ (order i).val) b t ((fun i => ι (c (order i))) + e) =
      fun i => ι (c (order i)) := by
  refine bmForneyDecode_eq_of_weight_le _ (fun i => pow_ne_zero _ ?_) (fun i j h => ?_) b t
    (isAlternantBCHWord_of_mem_cyclicCodeOfGen ι order hroots hc) he
  · rintro rfl
    rw [orderOf_zero] at hn
    exact absurd i.isLt (by omega)
  · exact order.injective (Fin.ext (pow_injOn_Iio_orderOf ((order i).isLt.trans_le hn)
      ((order j).isLt.trans_le hn) h))

end Cslib.Code.BerlekampMasseyBCHForney
