/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.Divisibility
public import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.KatzExtremal
public import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.MorenoMorenoExtremal
public import CslibFrontier.Foundations.FieldTheory.Finite.AxKatzAndMorenoMoreno.PWeightDegree
public import CslibFrontier.Foundations.FieldTheory.Finite.KasamiLinPeterson

/-!
# Ax–Katz, Moreno–Moreno, and Kasami–Lin–Peterson Theorems Over All Finite Fields

Public umbrella module re-exporting sharp `q`-adic and `p`-adic zero-count divisibility theorems,
matching unit-exact extremal constructions, bidirectional Katz vs. Moreno–Moreno separations,
Kasami–Lin–Peterson exact `q`-ary Reed–Muller minimum weights, and Warning's second theorem over
every finite field `F` (`|F| = q = p ^ f`), strictly without `Real`, `Complex`, or `p`-adic
completion imports.

## Main definitions

* `Cslib.FieldTheory.Finite.frobeniusPWeight`: base-`p` digit-sum Frobenius weight of an exponent
  vector (`AxKatzAndMorenoMoreno.PWeightDegree`).
* `Cslib.FieldTheory.Finite.pWeightDegree`: Frobenius `p`-weight degree of a multivariate
  polynomial (`AxKatzAndMorenoMoreno.PWeightDegree`).
* `Cslib.FieldTheory.Finite.kasamiLinPetersonWeight`: exact minimum nonzero Hamming weight of
  degree-`≤ d` polynomials in `n` variables over a `q`-element finite field (`KasamiLinPeterson`).

## Main results

* `Cslib.FieldTheory.Finite.pWeightDegree_le_totalDegree`,
  `Cslib.FieldTheory.Finite.pWeightDegree_X_pow_prime_pow`,
  `Cslib.FieldTheory.Finite.pWeightDegree_add_le`,
  `Cslib.FieldTheory.Finite.pWeightDegree_mul_le`: structural properties of `pWeightDegree`.
* `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_common_zeros`,
  `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_eval_eq_zero`,
  `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_eval_ne_zero`: Katz's theorem (1971), Ax's
  theorem (1964), and Ax–McEliece Hamming-weight divisibility
  (`AxKatzAndMorenoMoreno.Divisibility`).
* `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.prime_pow_max_dvd_ncard_common_zeros`: Moreno–Moreno's `p`-weight
  theorem (1995), `ZMod p` and Hamming-weight specializations, and unified `max` divisibility
  (`AxKatzAndMorenoMoreno.Divisibility`).
* `Cslib.FieldTheory.Finite.exists_common_zeros_exact_katz_valuation`: unit-exact Katz norm-sum
  extremals (`AxKatzAndMorenoMoreno.KatzExtremal`).
* `Cslib.FieldTheory.Finite.exists_common_zeros_exact_morenoMoreno_valuation`,
  `Cslib.FieldTheory.Finite.exists_frobenius_morenoMoreno_beats_katz`,
  `Cslib.FieldTheory.Finite.exists_norm_katz_beats_morenoMoreno`: unit-exact Moreno–Moreno
  extremals and bidirectional Katz vs. Moreno–Moreno separation
  (`AxKatzAndMorenoMoreno.MorenoMorenoExtremal`).
* `Cslib.FieldTheory.Finite.kasamiLinPetersonWeight_le_ncard_eval_ne_zero`,
  `Cslib.FieldTheory.Finite.exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight`,
  `Cslib.FieldTheory.Finite.card_pow_le_ncard_common_zeros`: Kasami–Lin–Peterson exact `q`-ary
  Reed–Muller minimum weight (1968) and Warning's second theorem (1935) (`KasamiLinPeterson`).

## Implementation notes

The internal Teichmüller-lift, counting, and norm-form infrastructure lives in
`AxKatzAndMorenoMoreno.Internal`, which is imported privately by the proof modules and is
intentionally omitted from this umbrella's public re-exports.

## References

* J. Ax, *Zeroes of polynomials over finite fields*, Amer. J. Math. 86 (1964), 255–261.
* N. M. Katz, *On a theorem of Ax*, Amer. J. Math. 93 (1971), 485–499.
* O. Moreno and C. J. Moreno, *Improvements of the Chevalley–Warning and the Ax–Katz theorems*,
  Amer. J. Math. 117 (1995), 241–244.
* X.-D. Hou, *A note on the proof of a theorem of Katz*, Finite Fields Appl. 11 (2005), 316–319.
* T. Kasami, S. Lin, and W. W. Peterson, *New generalizations of the Reed–Muller codes—Part I:
  Primitive codes*, IEEE Trans. Inform. Theory 14 (1968), 189–199.
* E. Warning, *Bemerkung zur vorstehenden Arbeit von Herrn Chevalley*, Abh. Math. Sem. Univ.
  Hamburg 11 (1935), 76–83.
-/

assert_not_exists Real
