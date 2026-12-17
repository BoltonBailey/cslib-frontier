/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.KasamiLinPeterson
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ax–Katz, Moreno–Moreno, and Kasami–Lin–Peterson Theorems Over All Finite Fields

This module proves sharp `q`-adic and `p`-adic zero-count divisibility theorems and matching
unit-exact extremal constructions for multivariate polynomial systems over every finite field `F`
(`|F| = q = p ^ f`), strictly without `Real`, `Complex`, or `p`-adic completion imports:

1. **Katz's theorem (1971) and Ax's theorem (1964):** For any system `P₁, …, Pᵣ` of polynomials in
   `n` variables over a finite field `F` of cardinality `q` with `(P i).totalDegree ≤ d i ≤ D`
   (`1 ≤ D`), `q ^ ((n - ∑ i, d i + D - 1) / D)` divides the exact number of common zeros in `Fⁿ`
   (`card_pow_dvd_ncard_common_zeros`), proved via X.-D. Hou's elementary Teichmüller and cyclic
   base-`q` digit-shift argument. Specializing to `r = 1` gives Ax's theorem
   `q ^ ((n + d - 1) / d - 1) ∣ #{x | eval x P = 0}` (`card_pow_dvd_ncard_eval_eq_zero`) and the
   matching Hamming-weight divisibility (`card_pow_dvd_ncard_eval_ne_zero`).
2. **Moreno–Moreno's `p`-weight theorem (1995):** Defining the Frobenius `p`-weight degree
   `pWeightDegree p P` via base-`p` digit sums (`pWeightDegree p P ≤ P.totalDegree`, while
   `pWeightDegree p (X v ^ p ^ a) = 1`), for `|F| = p ^ f` and `pWeightDegree p (P i) ≤ w i ≤ W`
   (`1 ≤ W`), `p ^ ((f * (n - ∑ i, w i) + W - 1) / W)` divides the number of common zeros
   (`prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`), together with the `ZMod p`
   specialization (`zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`), the Hamming-weight
   corollary (`prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le`), and the unified
   Katz–Moreno–Moreno maximum valuation bound (`prime_pow_max_dvd_ncard_common_zeros`).
3. **Unit-exact norm-sum extremals & bidirectional incomparability:** For every finite field `F`,
   every `n : ℕ`, every `r ≥ 1`, and every positive degree/weight profile, explicit disjoint
   finite-field norm sums attain the exact `q`-adic exponent of Katz's theorem
   (`exists_common_zeros_exact_katz_valuation`) and—via `p`-linearized coordinate projections—the
   exact `p`-adic exponent of Moreno–Moreno's theorem
   (`exists_common_zeros_exact_morenoMoreno_valuation`). Explicit Frobenius diagonal forms
   (`exists_frobenius_morenoMoreno_beats_katz`) and extension-field quadratic norm forms
   (`exists_norm_katz_beats_morenoMoreno`) certify strict bidirectional incomparability.
4. **Kasami–Lin–Peterson (1968) exact `q`-ary Reed–Muller minimum weight & Warning's second theorem
   (1935):** Closes the `d ≥ q` regime over every finite field `F` with the unit-exact minimum
   nonzero count `kasamiLinPetersonWeight (Fintype.card F) n d`
   (`kasamiLinPetersonWeight_le_ncard_eval_ne_zero`,
   `exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight`; cf. `Cslib.Code.minDist_reedMuller` for
   `d < q`) and deduces Warning's second theorem `q ^ (n - ∑ i, d i) ≤ #Z` for every nonempty
   common zero set (`card_pow_le_ncard_common_zeros`).

## Main definitions

* `Cslib.FieldTheory.Finite.frobeniusPWeight`: base-`p` digit-sum Frobenius weight of an exponent
  vector.
* `Cslib.FieldTheory.Finite.pWeightDegree`: Frobenius `p`-weight degree of a multivariate
  polynomial.
* `Cslib.FieldTheory.Finite.kasamiLinPetersonWeight`: exact minimum nonzero Hamming weight of
  degree-`≤ d` polynomials in `n` variables over a `q`-element finite field.

## Main results

* `Cslib.FieldTheory.Finite.pWeightDegree_le_totalDegree`,
  `Cslib.FieldTheory.Finite.pWeightDegree_X_pow_prime_pow`,
  `Cslib.FieldTheory.Finite.pWeightDegree_add_le`,
  `Cslib.FieldTheory.Finite.pWeightDegree_mul_le`: structural properties of `pWeightDegree`.
* `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_common_zeros`,
  `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_eval_eq_zero`,
  `Cslib.FieldTheory.Finite.card_pow_dvd_ncard_eval_ne_zero`: Katz's theorem (1971), Ax's
  theorem (1964), and Ax–McEliece Hamming-weight divisibility.
* `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le`,
  `Cslib.FieldTheory.Finite.prime_pow_max_dvd_ncard_common_zeros`: Moreno–Moreno's `p`-weight
  theorem (1995), `ZMod p` and Hamming-weight specializations, and unified `max` divisibility.
* `Cslib.FieldTheory.Finite.exists_common_zeros_exact_katz_valuation`,
  `Cslib.FieldTheory.Finite.exists_common_zeros_exact_morenoMoreno_valuation`,
  `Cslib.FieldTheory.Finite.exists_frobenius_morenoMoreno_beats_katz`,
  `Cslib.FieldTheory.Finite.exists_norm_katz_beats_morenoMoreno`: unit-exact norm-sum extremals
  and strict bidirectional separation between Katz and Moreno–Moreno.
* `Cslib.FieldTheory.Finite.kasamiLinPetersonWeight_le_ncard_eval_ne_zero`,
  `Cslib.FieldTheory.Finite.exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight`,
  `Cslib.FieldTheory.Finite.card_pow_le_ncard_common_zeros`: Kasami–Lin–Peterson exact `q`-ary
  Reed–Muller minimum weight (1968) and Warning's second theorem (1935).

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

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

universe u

/-! ### Frobenius `p`-weight of monomials and multivariate polynomials -/

/-- The base-`p` Frobenius weight `∑ v, s_p(m v)` of a finitely supported exponent vector `m`,
where `s_p(e) = (Nat.digits p e).sum` is the sum of base-`p` digits of `e`. -/
@[expose] def frobeniusPWeight (p : ℕ) {σ : Type*} (m : σ →₀ ℕ) : ℕ :=
  m.sum fun _ e => (Nat.digits p e).sum

/-- The Frobenius `p`-weight degree `max_{m ∈ P.support} frobeniusPWeight p m` of a multivariate
polynomial `P` (`0` for the zero or constant polynomial). -/
@[expose] noncomputable def pWeightDegree (p : ℕ) {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) : ℕ :=
  P.support.sup (frobeniusPWeight p)

section DigitSumHelpers

private def digitSum (p k : ℕ) : ℕ := (Nat.digits p k).sum

private theorem digitSum_zero (p : ℕ) : digitSum p 0 = 0 := by
  simp [digitSum]

private theorem digitSum_eq_mod_add_div {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    digitSum p k = k % p + digitSum p (k / p) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [digitSum_zero]
  · rw [digitSum, Nat.digits_def' (by omega) hk, List.sum_cons, ← digitSum]

private theorem digitSum_of_lt {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (hk : k < p) :
    digitSum p k = k := by
  rw [digitSum_eq_mod_add_div hp k, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk,
    digitSum_zero, add_zero]

private theorem digitSum_le_self {p : ℕ} (hp : 2 ≤ p) : ∀ k : ℕ, digitSum p k ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [digitSum_zero]
    · have hdiv_lt : k / p < k := Nat.div_lt_self hk (by omega)
      have hih := ih (k / p) hdiv_lt
      have hmod := Nat.mod_add_div k p
      have hmul : k / p ≤ p * (k / p) := Nat.le_mul_of_pos_left _ (by omega)
      rw [digitSum_eq_mod_add_div hp k]
      omega

private theorem digitSum_succ_le {p : ℕ} (hp : 2 ≤ p) :
    ∀ x : ℕ, digitSum p (x + 1) ≤ digitSum p x + 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have hdiv_eq := Nat.mod_add_div x p
    have hmod_lt : x % p < p := Nat.mod_lt x (by omega)
    by_cases hcarry : x % p + 1 = p
    · have hx_pos : 0 < x := by omega
      have hx1 : x + 1 = p * (x / p + 1) := by
        calc x + 1 = (x % p + 1) + p * (x / p) := by omega
          _ = p + p * (x / p) := by rw [hcarry]
          _ = p * (x / p + 1) := by ring
      have hlt : x / p < x := Nat.div_lt_self hx_pos (by omega)
      rw [hx1, digitSum_eq_mod_add_div hp (p * (x / p + 1)), Nat.mul_mod_right, zero_add,
        Nat.mul_div_right _ (by omega), digitSum_eq_mod_add_div hp x]
      have hih := ih (x / p) hlt
      omega
    · have hlt_p : x % p + 1 < p := by omega
      have hx1 : x + 1 = (x % p + 1) + p * (x / p) := by omega
      have hmod1 : (x + 1) % p = x % p + 1 := by
        rw [hx1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_p]
      have hdiv1 : (x + 1) / p = x / p := by
        rw [hx1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt_p, zero_add]
      rw [digitSum_eq_mod_add_div hp (x + 1), digitSum_eq_mod_add_div hp x, hmod1, hdiv1]
      omega

private theorem digitSum_add_le {p : ℕ} (hp : 2 ≤ p) :
    ∀ a b : ℕ, digitSum p (a + b) ≤ digitSum p a + digitSum p b := by
  suffices ∀ s a b : ℕ, a + b = s → digitSum p (a + b) ≤ digitSum p a + digitSum p b from
    fun a b => this (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs
    let ra := a % p
    let qa := a / p
    let rb := b % p
    let qb := b / p
    have ha : ra + p * qa = a := Nat.mod_add_div a p
    have hb : rb + p * qb = b := Nat.mod_add_div b p
    have hra : ra < p := Nat.mod_lt a (by omega)
    have hrb : rb < p := Nat.mod_lt b (by omega)
    rw [digitSum_eq_mod_add_div hp a, digitSum_eq_mod_add_div hp b]
    change digitSum p (a + b) ≤ (ra + digitSum p qa) + (rb + digitSum p qb)
    rcases Nat.eq_zero_or_pos (qa + qb) with hq0 | hq_pos
    · have hqa0 : qa = 0 := (Nat.add_eq_zero_iff.mp hq0).left
      have hqb0 : qb = 0 := (Nat.add_eq_zero_iff.mp hq0).right
      have hab : a + b = ra + rb := by
        have h1 : p * qa = 0 := by rw [hqa0, mul_zero]
        have h2 : p * qb = 0 := by rw [hqb0, mul_zero]
        omega
      rw [hab, hqa0, hqb0, digitSum_zero, add_zero, add_zero]
      by_cases hsum_lt : ra + rb < p
      · rw [digitSum_of_lt hp hsum_lt]
      · have hdecomp : ra + rb = (ra + rb - p) + p * 1 := by omega
        have hrem_lt : ra + rb - p < p := by omega
        rw [digitSum_eq_mod_add_div hp (ra + rb)]
        have hm : (ra + rb) % p = ra + rb - p := by
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        have hd : (ra + rb) / p = 1 := by
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
        rw [hm, hd, digitSum_of_lt hp (by omega : 1 < p)]
        omega
    · have hq_lt_s : qa + qb < s := by
        have hpqa : 2 * qa ≤ p * qa := Nat.mul_le_mul_right qa hp
        have hpqb : 2 * qb ≤ p * qb := Nat.mul_le_mul_right qb hp
        linarith
      have hih_q := ih (qa + qb) hq_lt_s qa qb rfl
      by_cases hsum_lt : ra + rb < p
      · have hab : a + b = (ra + rb) + p * (qa + qb) := by linarith
        have hm : (a + b) % p = ra + rb := by
          rw [hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum_lt]
        have hd : (a + b) / p = qa + qb := by
          rw [hab, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hsum_lt, zero_add]
        rw [digitSum_eq_mod_add_div hp (a + b), hm, hd]
        omega
      · have hrem_lt : ra + rb - p < p := by omega
        have hab : a + b = (ra + rb - p) + p * (qa + qb + 1) := by
          have : ra + rb = (ra + rb - p) + p := by omega
          linarith
        have hm : (a + b) % p = ra + rb - p := by
          rw [hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
        have hd : (a + b) / p = qa + qb + 1 := by
          rw [hab, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
        rw [digitSum_eq_mod_add_div hp (a + b), hm, hd]
        have hsucc := digitSum_succ_le hp (qa + qb)
        omega

private theorem digitSum_mul_pow {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ∀ t : ℕ, digitSum p (a * p ^ t) = digitSum p a
  | 0 => by simp
  | t + 1 => by
    have hrew : a * p ^ (t + 1) = 0 + p * (a * p ^ t) := by rw [pow_succ]; ring
    rw [hrew, digitSum_eq_mod_add_div hp, Nat.add_mul_mod_self_left, Nat.zero_mod, zero_add,
      Nat.add_mul_div_left _ _ (by omega), Nat.zero_div, zero_add]
    exact digitSum_mul_pow hp a t

private theorem digitSum_sum_le {ι : Type*} {p : ℕ} (hp : 2 ≤ p) (s : Finset ι) (f : ι → ℕ) :
    digitSum p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, digitSum p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [digitSum_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (digitSum_add_le hp _ _).trans (Nat.add_le_add_left ih _)

private theorem digitSum_mul_nat_le {p : ℕ} (hp : 2 ≤ p) (r a : ℕ) :
    digitSum p (r * a) ≤ r * digitSum p a := by
  induction r with
  | zero => simp [digitSum_zero]
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (digitSum_add_le hp _ _).trans (Nat.add_le_add_right ih _)

private theorem digitSum_mul_le {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ∀ b : ℕ, digitSum p (a * b) ≤ digitSum p a * digitSum p b := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [digitSum_zero]
    · have hdiv_lt : b / p < b := Nat.div_lt_self hb (by omega)
      have hb_eq : a * b = (b % p) * a + (a * (b / p)) * p ^ 1 := by
        have := Nat.mod_add_div b p
        calc a * b = a * (b % p + p * (b / p)) := by rw [this]
          _ = (b % p) * a + (a * (b / p)) * p ^ 1 := by ring
      calc digitSum p (a * b)
          ≤ digitSum p ((b % p) * a) + digitSum p ((a * (b / p)) * p ^ 1) := by
            rw [hb_eq]; exact digitSum_add_le hp _ _
        _ ≤ (b % p) * digitSum p a + digitSum p a * digitSum p (b / p) := by
            rw [digitSum_mul_pow hp _ 1]
            exact Nat.add_le_add (digitSum_mul_nat_le hp _ _) (ih (b / p) hdiv_lt)
        _ = digitSum p a * digitSum p b := by
            rw [digitSum_eq_mod_add_div hp b]; ring

private theorem digitSum_add_mul_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ (f a b : ℕ), b < p ^ f → digitSum p (b + p ^ f * a) = digitSum p b + digitSum p a
  | 0, a, b, hb => by
    have hb0 : b = 0 := by simpa using hb
    subst hb0; simp [digitSum_zero]
  | f + 1, a, b, hb => by
    have hb_div : b / p < p ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa only [pow_succ] using hb
    have hrew : b + p ^ (f + 1) * a = b % p + p * (b / p + p ^ f * a) := by
      have := Nat.mod_add_div b p
      rw [pow_succ']
      linarith
    have hmod_lt : b % p < p := Nat.mod_lt b (by omega)
    rw [hrew, digitSum_eq_mod_add_div hp (b % p + p * (b / p + p ^ f * a)),
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hmod_lt, zero_add,
      digitSum_add_mul_pow hp f a (b / p) hb_div, ← add_assoc, ← digitSum_eq_mod_add_div hp b]

private theorem digitSum_pow_sub_one {p : ℕ} (hp : 2 ≤ p) :
    ∀ f : ℕ, digitSum p (p ^ f - 1) = f * (p - 1)
  | 0 => by simp [digitSum_zero]
  | f + 1 => by
    have hp1 : 1 ≤ p ^ f := Nat.one_le_pow f p (by omega)
    have hrew : p ^ (f + 1) - 1 = (p - 1) + p ^ 1 * (p ^ f - 1) := by
      rw [pow_succ', pow_one, Nat.mul_sub_left_distrib, mul_one]
      have : p ≤ p * p ^ f := Nat.le_mul_of_pos_right p hp1
      omega
    rw [hrew, digitSum_add_mul_pow hp 1 (p ^ f - 1) (p - 1) (by rw [pow_one]; omega),
      digitSum_of_lt hp (by omega), digitSum_pow_sub_one hp f]
    ring

private theorem mul_sub_one_le_digitSum_of_pow_sub_one_dvd {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) :
    ∀ {u : ℕ}, 0 < u → (p ^ f - 1) ∣ u → f * (p - 1) ≤ digitSum p u := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu hdvd
    have hpf2 : 2 ≤ p ^ f := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp 1
        _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
    by_cases hlt : u < p ^ f
    · have hge : p ^ f - 1 ≤ u := Nat.le_of_dvd hu hdvd
      have heq : u = p ^ f - 1 := by omega
      rw [heq, digitSum_pow_sub_one hp f]
    · let b := u % p ^ f
      let a := u / p ^ f
      have hb_lt : b < p ^ f := Nat.mod_lt u (by omega)
      have ha_pos : 0 < a := Nat.div_pos (by omega) (by omega)
      have hu_eq : b + p ^ f * a = u := Nat.mod_add_div u (p ^ f)
      rw [← hu_eq, digitSum_add_mul_pow hp f a b hb_lt]
      have hu'_pos : 0 < b + a := Nat.add_pos_right b ha_pos
      have hu'_lt : b + a < u := by
        have h2a : 2 * a ≤ p ^ f * a := Nat.mul_le_mul_right a hpf2
        linarith
      have hu'_dvd : (p ^ f - 1) ∣ (b + a) := by
        have hsub : u - (b + a) = (p ^ f - 1) * a := by
          have h2a : 1 * a ≤ p ^ f * a := Nat.mul_le_mul_right a (by omega)
          rw [Nat.sub_mul, one_mul, ← hu_eq]
          exact Nat.add_sub_add_left b (p ^ f * a) a
        have hd1 : (p ^ f - 1) ∣ (u - (b + a)) := ⟨a, hsub⟩
        obtain ⟨c, hc⟩ := hdvd
        obtain ⟨d, hd⟩ := hd1
        refine ⟨c - d, ?_⟩
        have hcd : (p ^ f - 1) * d ≤ (p ^ f - 1) * c := by omega
        have hd_le_c : d ≤ c := le_of_mul_le_mul_left hcd (by omega)
        rw [Nat.mul_sub_left_distrib, ← hc, ← hd]
        omega
      exact (ih (b + a) hu'_lt hu'_pos hu'_dvd).trans (digitSum_add_le hp b a)

end DigitSumHelpers

/-- The Frobenius `p`-weight degree of `P` is at most `P.totalDegree` (`2 ≤ p`). -/
theorem pWeightDegree_le_totalDegree {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) :
    pWeightDegree p P ≤ P.totalDegree := by
  rw [pWeightDegree, MvPolynomial.totalDegree]
  refine Finset.sup_mono_fun fun m _ => ?_
  rw [frobeniusPWeight, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_le_sum fun v _ => digitSum_le_self hp (m v)

/-- Every pure Frobenius power `(X v) ^ (p ^ a)` over a nontrivial semiring has `pWeightDegree = 1`.
-/
theorem pWeightDegree_X_pow_prime_pow {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    [Nontrivial R] (v : σ) (a : ℕ) :
    pWeightDegree p ((X v : MvPolynomial σ R) ^ (p ^ a)) = 1 := by
  classical
  have hX : ((X v : MvPolynomial σ R) ^ (p ^ a)) = monomial (Finsupp.single v (p ^ a)) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hX, pWeightDegree, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
    Finset.sup_singleton, frobeniusPWeight, Finsupp.sum_single_index (by simp), ← digitSum]
  have h1 : digitSum p (1 * p ^ a) = 1 :=
    (digitSum_mul_pow hp 1 a).trans (digitSum_of_lt hp (by omega : 1 < p))
  rwa [one_mul] at h1

/-- Ultrametric subadditivity of `pWeightDegree` under addition. -/
theorem pWeightDegree_add_le (p : ℕ) {σ R : Type*} [CommSemiring R]
    (P Q : MvPolynomial σ R) :
    pWeightDegree p (P + Q) ≤ max (pWeightDegree p P) (pWeightDegree p Q) := by
  classical
  rw [pWeightDegree]
  exact (Finset.sup_mono MvPolynomial.support_add).trans Finset.sup_union.le

private theorem frobeniusPWeight_add_le {p : ℕ} (hp : 2 ≤ p) {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    frobeniusPWeight p (m₁ + m₂) ≤ frobeniusPWeight p m₁ + frobeniusPWeight p m₂ := by
  classical
  let S := m₁.support ∪ m₂.support
  have hsub : (m₁ + m₂).support ⊆ S := Finsupp.support_add
  have hs1 : frobeniusPWeight p m₁ = ∑ v ∈ S, digitSum p (m₁ v) :=
    Finsupp.sum_of_support_subset m₁ subset_union_left _ fun _ _ => digitSum_zero p
  have hs2 : frobeniusPWeight p m₂ = ∑ v ∈ S, digitSum p (m₂ v) :=
    Finsupp.sum_of_support_subset m₂ subset_union_right _ fun _ _ => digitSum_zero p
  have hs12 : frobeniusPWeight p (m₁ + m₂) = ∑ v ∈ S, digitSum p ((m₁ + m₂) v) :=
    Finsupp.sum_of_support_subset (m₁ + m₂) hsub _ fun _ _ => digitSum_zero p
  rw [hs12, hs1, hs2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => digitSum_add_le hp (m₁ v) (m₂ v)

/-- Subadditivity of `pWeightDegree` under multiplication (`2 ≤ p`). -/
theorem pWeightDegree_mul_le {p : ℕ} (hp : 2 ≤ p) {σ R : Type*} [CommSemiring R]
    (P Q : MvPolynomial σ R) :
    pWeightDegree p (P * Q) ≤ pWeightDegree p P + pWeightDegree p Q := by
  classical
  rw [pWeightDegree, Finset.sup_le_iff]
  intro m hm
  have hne : (P * Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨m₁, m₂⟩, hmem_anti, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hm_eq : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem_anti
  have hm₁ : m₁ ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne)
  have hm₂ : m₂ ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne)
  rw [← hm_eq]
  exact (frobeniusPWeight_add_le hp m₁ m₂).trans
    (Nat.add_le_add (Finset.le_sup hm₁) (Finset.le_sup hm₂))

/-! ### Katz (1971), Ax (1964), and Moreno–Moreno (1995) over every finite field -/

section TeichmullerAndHou

private theorem multiplicity_mul_of_pos {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    multiplicity p (a * b) = multiplicity p a + multiplicity p b := by
  have hfin_a := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, ha⟩
  have hfin_b := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hb⟩
  have hfin_ab := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.mul_pos ha hb⟩
  rw [← ENat.natCast_inj, ENat.natCast_add, ← hfin_a.emultiplicity_eq_multiplicity,
    ← hfin_b.emultiplicity_eq_multiplicity, ← hfin_ab.emultiplicity_eq_multiplicity]
  exact hp.emultiplicity_mul

private theorem multiplicity_prod_of_pos {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) (hpos : ∀ i ∈ s, 0 < f i) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    have hfin := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, zero_lt_one⟩
    rw [← ENat.natCast_inj, ← hfin.emultiplicity_eq_multiplicity, hp.emultiplicity_one,
      ENat.natCast_zero]
  | @insert a s ha ih =>
    have ha_pos : 0 < f a := hpos a (mem_insert_self a s)
    have hs_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => hpos i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, multiplicity_mul_of_pos hp ha_pos hs_pos,
      ih (fun i hi => hpos i (mem_insert_of_mem hi))]

private theorem sub_one_mul_multiplicity_multinomial {α : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset α) (k : α → ℕ) :
    (p - 1) * multiplicity p (Nat.multinomial s k) + digitSum p (∑ i ∈ s, k i) =
      ∑ i ∈ s, digitSum p (k i) := by
  have hspec := Nat.multinomial_spec s k
  have hprod_pos : 0 < ∏ i ∈ s, (k i).factorial :=
    Finset.prod_pos fun i _ => Nat.factorial_pos (k i)
  have hmult_pos : 0 < Nat.multinomial s k := Nat.multinomial_pos s k
  have hm_eq : multiplicity p (∏ i ∈ s, (k i).factorial) +
      multiplicity p (Nat.multinomial s k) = multiplicity p (∑ i ∈ s, k i).factorial := by
    rw [← multiplicity_mul_of_pos hp hprod_pos hmult_pos, hspec]
  rw [multiplicity_prod_of_pos hp s _ (fun i _ => Nat.factorial_pos (k i))] at hm_eq
  have hmul := congrArg ((p - 1) * ·) hm_eq
  rw [mul_add, Finset.mul_sum, hp.sub_one_mul_multiplicity_factorial, ← digitSum] at hmul
  have hfac_each : ∀ i ∈ s,
      (p - 1) * multiplicity p (k i).factorial + digitSum p (k i) = k i := fun i _ => by
    rw [hp.sub_one_mul_multiplicity_factorial, ← digitSum]
    have hle : digitSum p (k i) ≤ k i := digitSum_le_self hp.two_le (k i)
    omega
  have hsum_each : (∑ i ∈ s, (p - 1) * multiplicity p (k i).factorial) +
      ∑ i ∈ s, digitSum p (k i) = ∑ i ∈ s, k i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hfac_each
  have hN_le : digitSum p (∑ i ∈ s, k i) ≤ ∑ i ∈ s, k i :=
    digitSum_le_self hp.two_le _
  omega

/-- Hou's (2005) `ℓ`-th cyclic base-`q` shifted weight `W_ℓ(k)` (`q = p ^ f`). -/
private def houWeight (p f : ℕ) (ℓ : Fin f) (k : ℕ) : ℕ :=
  ((Nat.digits (p ^ f) k).map fun a => redExp (p ^ f) (p ^ ℓ.val * a)).sum

private theorem houWeight_zero (p f : ℕ) (ℓ : Fin f) : houWeight p f ℓ 0 = 0 := by
  simp [houWeight]

private theorem houWeight_eq_mod_add_div {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) (k : ℕ) :
    houWeight p f ℓ k =
      redExp (p ^ f) (p ^ ℓ.val * (k % p ^ f)) + houWeight p f ℓ (k / p ^ f) := by
  have hq : 1 < p ^ f := by
    calc 1 < p ^ 1 := by rw [pow_one]; omega
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [houWeight_zero, redExp_zero]
  · rw [houWeight, Nat.digits_def' hq hk, List.map_cons, List.sum_cons, ← houWeight]

private theorem houWeight_eq_zero_iff {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) (k : ℕ) : houWeight p f ℓ k = 0 ↔ k = 0 := by
  have hq : 1 < p ^ f := by
    calc 1 < p ^ 1 := by rw [pow_one]; omega
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight_zero]
    · rw [houWeight_eq_mod_add_div hp hf ℓ k]
      constructor
      · intro h0
        have h1 : redExp (p ^ f) (p ^ ℓ.val * (k % p ^ f)) = 0 := by omega
        have h2 : houWeight p f ℓ (k / p ^ f) = 0 := by omega
        have hdiv0 : k / p ^ f = 0 := (ih (k / p ^ f) (Nat.div_lt_self hk hq)).mp h2
        have hmod0 : p ^ ℓ.val * (k % p ^ f) = 0 := by
          by_contra hne
          simp only [redExp, hne, ↓reduceIte] at h1
          omega
        have hp_pos : 0 < p ^ ℓ.val := Nat.pow_pos (by omega)
        have hrem0 : k % p ^ f = 0 := by
          rcases mul_eq_zero.mp hmod0 with h | h
          · omega
          · exact h
        have := Nat.mod_add_div k (p ^ f)
        rw [hrem0, hdiv0] at this
        omega
      · intro hk0; omega

private theorem houWeight_mod_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) : ∀ k : ℕ, houWeight p f ℓ k % (p ^ f - 1) = (p ^ ℓ.val * k) % (p ^ f - 1) := by
  have hq : 2 ≤ p ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp 1
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  set m := p ^ f - 1
  have hm1 : 1 ≤ m := by omega
  have hq_eq : p ^ f = m + 1 := by omega
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight_zero]
    · rw [houWeight_eq_mod_add_div hp hf ℓ k, Nat.add_mod, redExp_mod_eq,
        ih (k / p ^ f) (Nat.div_lt_self hk (by omega)), ← Nat.add_mod]
      have hk_decomp : p ^ ℓ.val * k =
          (p ^ ℓ.val * (k % p ^ f) + p ^ ℓ.val * (k / p ^ f)) +
            m * (p ^ ℓ.val * (k / p ^ f)) := by
        have hmd := (Nat.mod_add_div k (p ^ f)).symm
        calc p ^ ℓ.val * k = p ^ ℓ.val * (k % p ^ f + p ^ f * (k / p ^ f)) := by rw [← hmd]
          _ = p ^ ℓ.val * (k % p ^ f + (m + 1) * (k / p ^ f)) := by rw [hq_eq]
          _ = (p ^ ℓ.val * (k % p ^ f) + p ^ ℓ.val * (k / p ^ f)) +
                m * (p ^ ℓ.val * (k / p ^ f)) := by ring
      conv_rhs => rw [hk_decomp]
      rw [Nat.add_mul_mod_self_left]

private theorem base_p_decomp {p : ℕ} (hp : 2 ≤ p) :
    ∀ (f a : ℕ), a < p ^ f →
      a = (∑ t ∈ range f, ((a / p ^ t) % p) * p ^ t) ∧
      digitSum p a = ∑ t ∈ range f, ((a / p ^ t) % p)
  | 0, a, ha => by
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp [digitSum_zero]
  | f + 1, a, ha => by
    have hdiv_lt : a / p < p ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa only [pow_succ] using ha
    obtain ⟨heq, hds⟩ := base_p_decomp hp f (a / p) hdiv_lt
    rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hshift : ∀ t : ℕ, (a / p ^ (t + 1)) % p = ((a / p) / p ^ t) % p := fun t => by
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    constructor
    · have hmd := (Nat.mod_add_div a p).symm
      calc a = p * (a / p) + a % p := by linarith
        _ = p * (∑ t ∈ range f, (((a / p) / p ^ t) % p) * p ^ t) + a % p := by rw [← heq]
        _ = (∑ t ∈ range f, ((a / p ^ (t + 1)) % p) * p ^ (t + 1)) + a % p := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hshift t, pow_succ']
            ring
    · rw [digitSum_eq_mod_add_div hp a, hds, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun t _ => (hshift t).symm

/-- Hou's (P3) identity on a single base-`q` digit `a < p ^ f`. -/
private theorem sum_redExp_mul_pow_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    {a : ℕ} (ha : a < p ^ f) :
    (p - 1) * (∑ ℓ : Fin f, redExp (p ^ f) (p ^ ℓ.val * a)) =
      (p ^ f - 1) * digitSum p a := by
  have hq2 : 2 ≤ p ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp 1
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  set m := p ^ f - 1
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp [digitSum_zero, redExp_zero]
  · by_cases ha_max : a = m
    · subst ha_max
      have hterm : ∀ ℓ : Fin f, redExp (p ^ f) (p ^ ℓ.val * m) = m := fun ℓ => by
        have hpos : 1 ≤ p ^ ℓ.val * m := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        refine redExp_eq_of_le_of_mod_eq (by omega) le_rfl hpos ?_
        rw [Nat.mul_mod_left, Nat.mod_self]
      simp only [hterm, sum_const, card_fin, smul_eq_mul, m, digitSum_pow_sub_one hp f]
      ring
    · have ha_lt_m : a < m := by omega
      obtain ⟨ha_eq, ha_ds⟩ := base_p_decomp hp f a ha
      let c (t : Fin f) : ℕ := (a / p ^ t.val) % p
      have hc_lt : ∀ t : Fin f, c t < p := fun t => Nat.mod_lt _ (by omega)
      have ha_fin : a = ∑ t : Fin f, c t * p ^ t.val := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => ((a / p ^ t) % p) * p ^ t) f] at ha_eq
        exact ha_eq
      have hds_fin : digitSum p a = ∑ t : Fin f, c t := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => (a / p ^ t) % p) f] at ha_ds
        exact ha_ds
      -- Cyclic shift bijection on `Fin f`
      let rot (ℓ : Fin f) : Fin f ≃ Fin f :=
        { toFun := fun t => ⟨(t.val + ℓ.val) % f, Nat.mod_lt _ (by omega)⟩
          invFun := fun u => ⟨(u.val + (f - ℓ.val)) % f, Nat.mod_lt _ (by omega)⟩
          left_inv := fun t => by
            ext; dsimp
            have h1 : ((t.val + ℓ.val) % f + (f - ℓ.val)) % f = (t.val + f) % f := by
              have hmod : (t.val + ℓ.val) % f ≡ t.val + ℓ.val [MOD f] := Nat.mod_modEq _ f
              have h2 := hmod.add_right (f - ℓ.val)
              rwa [show t.val + ℓ.val + (f - ℓ.val) = t.val + f by omega] at h2
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          right_inv := fun u => by
            ext; dsimp
            have h1 : ((u.val + (f - ℓ.val)) % f + ℓ.val) % f = (u.val + f) % f := by
              have hmod : (u.val + (f - ℓ.val)) % f ≡ u.val + (f - ℓ.val) [MOD f] :=
                Nat.mod_modEq _ f
              have h2 := hmod.add_right ℓ.val
              rwa [show u.val + (f - ℓ.val) + ℓ.val = u.val + f by omega] at h2
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt] }
      let r (ℓ : Fin f) : ℕ := ∑ t : Fin f, c t * p ^ (rot ℓ t).val
      have hex_pos : ∃ t₀ : Fin f, 1 ≤ c t₀ := by
        by_contra hall
        push Not at hall
        have hz : ∀ t : Fin f, c t = 0 := fun t => by have := hall t; omega
        have : a = 0 := by simp [ha_fin, hz]
        omega
      have hex_lt : ∃ t₁ : Fin f, c t₁ < p - 1 := by
        by_contra hall
        push Not at hall
        have heq_p1 : ∀ t : Fin f, c t = p - 1 := fun t => by
          have := hc_lt t; have := hall t; omega
        have ha_m : a = m := by
          rw [ha_fin]
          simp only [heq_p1, ← Finset.mul_sum]
          rw [Fin.sum_univ_eq_sum_range (fun u => p ^ u) f, mul_comm,
            geom_sum_mul_of_one_le (by omega) f]
        exact ha_max ha_m
      have hr_pos : ∀ ℓ : Fin f, 1 ≤ r ℓ := fun ℓ => by
        obtain ⟨t₀, ht₀⟩ := hex_pos
        have hmem : t₀ ∈ (univ : Finset (Fin f)) := mem_univ t₀
        have hterm : 1 ≤ c t₀ * p ^ (rot ℓ t₀).val :=
          Nat.mul_pos ht₀ (Nat.pow_pos (by omega))
        exact hterm.trans
          (Finset.single_le_sum (f := fun t => c t * p ^ (rot ℓ t).val)
            (fun _ _ => Nat.zero_le _) hmem)
      have hr_lt_m : ∀ ℓ : Fin f, r ℓ < m := fun ℓ => by
        obtain ⟨t₁, ht₁⟩ := hex_lt
        have hlt_sum : (∑ t : Fin f, c t * p ^ (rot ℓ t).val) <
            ∑ t : Fin f, (p - 1) * p ^ (rot ℓ t).val := by
          refine Finset.sum_lt_sum (fun t _ => Nat.mul_le_mul_right _ (by have := hc_lt t; omega))
            ⟨t₁, mem_univ t₁, Nat.mul_lt_mul_of_pos_right ht₁ (Nat.pow_pos (by omega))⟩
        have hrot_sum : (∑ t : Fin f, (p - 1) * p ^ (rot ℓ t).val) = m := by
          rw [(rot ℓ).sum_comp (fun u : Fin f => (p - 1) * p ^ u.val), ← Finset.mul_sum,
            Fin.sum_univ_eq_sum_range (fun u => p ^ u) f, mul_comm,
            geom_sum_mul_of_one_le (by omega) f]
        exact hlt_sum.trans_eq hrot_sum
      have hr_mod : ∀ ℓ : Fin f, (p ^ ℓ.val * a) % m = r ℓ % m := fun ℓ => by
        rw [ha_fin, Finset.mul_sum]
        have hterm_mod : ∀ t : Fin f,
            (p ^ ℓ.val * (c t * p ^ t.val)) % m = (c t * p ^ (rot ℓ t).val) % m := fun t => by
          by_cases hsum_lt : t.val + ℓ.val < f
          · have hrot_eq : (rot ℓ t).val = t.val + ℓ.val := Nat.mod_eq_of_lt hsum_lt
            rw [hrot_eq, pow_add, show p ^ ℓ.val * (c t * p ^ t.val) =
              c t * (p ^ t.val * p ^ ℓ.val) by ring]
          · have hlt2 : t.val + ℓ.val < f + f := by omega
            have hrot_eq : (rot ℓ t).val = t.val + ℓ.val - f := by
              dsimp [rot]
              have h1 : t.val + ℓ.val = (t.val + ℓ.val - f) + f * 1 := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            have hexp : p ^ ℓ.val * (c t * p ^ t.val) =
                c t * p ^ (t.val + ℓ.val - f) + m * (c t * p ^ (t.val + ℓ.val - f)) := by
              have hp_eq : p ^ f = m + 1 := by omega
              calc p ^ ℓ.val * (c t * p ^ t.val)
                  = c t * p ^ (t.val + ℓ.val) := by rw [pow_add]; ring
                _ = c t * (p ^ f * p ^ (t.val + ℓ.val - f)) := by
                    rw [← pow_add, show f + (t.val + ℓ.val - f) = t.val + ℓ.val by omega]
                _ = c t * ((m + 1) * p ^ (t.val + ℓ.val - f)) := by rw [hp_eq]
                _ = c t * p ^ (t.val + ℓ.val - f) + m * (c t * p ^ (t.val + ℓ.val - f)) := by ring
            rw [hexp, hrot_eq, Nat.add_mul_mod_self_left]
        have hcong : ∀ s : Finset (Fin f),
            (∑ t ∈ s, p ^ ℓ.val * (c t * p ^ t.val)) % m =
              (∑ t ∈ s, c t * p ^ (rot ℓ t).val) % m := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert t s ht ih =>
            rw [sum_insert ht, sum_insert ht, Nat.add_mod, hterm_mod t, ih, ← Nat.add_mod]
        exact hcong univ
      have hredExp_eq : ∀ ℓ : Fin f, redExp (p ^ f) (p ^ ℓ.val * a) = r ℓ := fun ℓ =>
        redExp_eq_of_le_of_mod_eq (hr_pos ℓ) (hr_lt_m ℓ).le
          (Nat.mul_pos (Nat.pow_pos (by omega)) ha_pos) (hr_mod ℓ)
      simp only [hredExp_eq]
      have hswap : (∑ ℓ : Fin f, r ℓ) =
          (∑ t : Fin f, c t) * (∑ u : Fin f, p ^ u.val) := by
        dsimp only [r]
        rw [Finset.sum_comm]
        have hinner : ∀ t : Fin f,
            (∑ ℓ : Fin f, c t * p ^ (rot ℓ t).val) = c t * (∑ u : Fin f, p ^ u.val) := fun t => by
          rw [← Finset.mul_sum]
          congr 1
          let rot' : Fin f ≃ Fin f :=
            { toFun := fun ℓ => rot ℓ t
              invFun := fun u => ⟨(u.val + (f - t.val)) % f, Nat.mod_lt _ (by omega)⟩
              left_inv := fun ℓ => by
                ext; dsimp [rot]
                have h1 : ((t.val + ℓ.val) % f + (f - t.val)) % f = (ℓ.val + f) % f := by
                  have hmod : (t.val + ℓ.val) % f ≡ t.val + ℓ.val [MOD f] := Nat.mod_modEq _ f
                  have h2 := hmod.add_right (f - t.val)
                  rwa [show t.val + ℓ.val + (f - t.val) = ℓ.val + f by omega] at h2
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ℓ.isLt]
              right_inv := fun u => by
                ext; dsimp [rot]
                have h1 : (t.val + (u.val + (f - t.val)) % f) % f = (u.val + f) % f := by
                  have hmod : (u.val + (f - t.val)) % f ≡ u.val + (f - t.val) [MOD f] :=
                    Nat.mod_modEq _ f
                  have h2 := hmod.add_left t.val
                  rwa [show t.val + (u.val + (f - t.val)) = u.val + f by omega] at h2
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt] }
          exact rot'.sum_comp (fun u : Fin f => p ^ u.val)
        simp_rw [hinner, ← Finset.sum_mul]
      rw [hswap, ← mul_assoc, mul_comm (p - 1), mul_assoc,
        Fin.sum_univ_eq_sum_range (fun u => p ^ u) f, mul_comm (p - 1),
        geom_sum_mul_of_one_le (by omega) f, mul_comm, hds_fin]

/-- Hou's (P3) identity for arbitrary `k : ℕ`. -/
private theorem sum_houWeight_eq {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) :
    ∀ k : ℕ, (p - 1) * (∑ ℓ : Fin f, houWeight p f ℓ k) = (p ^ f - 1) * digitSum p k := by
  have hq : 1 < p ^ f := by
    calc 1 < p ^ 1 := by rw [pow_one]; omega
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [houWeight_zero, digitSum_zero]
    · simp_rw [houWeight_eq_mod_add_div hp hf _ k]
      rw [Finset.sum_add_distrib, mul_add,
        sum_redExp_mul_pow_eq hp hf (Nat.mod_lt k (by omega)),
        ih (k / p ^ f) (Nat.div_lt_self hk hq), ← mul_add]
      congr 1
      have hmd := (Nat.mod_add_div k (p ^ f)).symm
      conv_rhs => rw [hmd]
      exact (digitSum_add_mul_pow hp f (k / p ^ f) (k % p ^ f) (Nat.mod_lt k (by omega))).symm

/-! #### Elementary unramified Teichmüller lift ring `AdjoinRoot h` -/

/-- Ring-isomorphism invariance of common-zero counts, `totalDegree`, and `pWeightDegree`. -/
private theorem common_zeros_congr_ringEquiv {F K : Type*} [Field F] [Finite F]
    [Field K] [Finite K] (e : F ≃+* K) {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) F) :
    Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} =
      Set.ncard {y : Fin n → K | ∀ i : Fin r, eval y ((P i).map e.toRingHom) = 0} := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  rw [← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun x _ => e ∘ x) ?_ ?_ ?_
  · intro x hx
    have hx' := (mem_filter.mp hx).right
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    have hev := MvPolynomial.map_eval e.toRingHom x (P i)
    change eval (⇑e.toRingHom ∘ x) ((P i).map e.toRingHom) = 0
    rw [← hev, hx' i, map_zero]
  · intro x₁ _ x₂ _ h
    funext v
    exact e.injective (congrFun h v)
  · intro y hy
    have hy' := (mem_filter.mp hy).right
    refine ⟨fun v => e.symm (y v), mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩,
      funext fun v => e.apply_symm_apply (y v)⟩
    have hev := MvPolynomial.map_eval e.toRingHom (fun v => e.symm (y v)) (P i)
    have hcomp : e.toRingHom ∘ (fun v => e.symm (y v)) = y :=
      funext fun v => e.apply_symm_apply (y v)
    rw [hcomp, hy' i] at hev
    exact e.injective (hev.trans (map_zero e).symm)

private theorem totalDegree_map_ringEquiv {F K : Type*} [CommSemiring F] [CommSemiring K]
    (e : F ≃+* K) {σ : Type*} (P : MvPolynomial σ F) :
    (P.map e.toRingHom).totalDegree = P.totalDegree := by
  classical
  have hinj : Function.Injective ⇑e.toRingHom := e.injective
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective P hinj]

private theorem pWeightDegree_map_ringEquiv {F K : Type*} [CommSemiring F]
    [CommSemiring K] (e : F ≃+* K) (p : ℕ) {σ : Type*} (P : MvPolynomial σ F) :
    pWeightDegree p (P.map e.toRingHom) = pWeightDegree p P := by
  classical
  have hinj : Function.Injective ⇑e.toRingHom := e.injective
  simp only [pWeightDegree, MvPolynomial.support_map_of_injective P hinj]

/-- Construct an unramified Teichmüller lift ring `R` (`Type 0`) for any finite field `K`
of characteristic `p`, equipped with a surjective reduction `π : R →+* K` with kernel `(p)` and
exact `p ^ k` reflection on `ℕ`. -/
private theorem exists_unramified_lift_ring (K : Type u) [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    ∃ (R : Type) (_ : CommRing R) (π : R →+* K),
      Function.Surjective π ∧
      (∀ x : R, π x = 0 ↔ (p : R) ∣ x) ∧
      (∀ m k : ℕ, ((p : R) ^ k ∣ (m : R)) ↔ p ^ k ∣ m) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let : Algebra (ZMod p) K := ZMod.algebra K p
  obtain ⟨g, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  let α : K := (g : K)
  have hα_int : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  obtain ⟨hbar, hbar_monic, hd_pos, hbar_aeval, hbar_dvd⟩ :
      ∃ hbar : Polynomial (ZMod p), hbar.Monic ∧ 0 < hbar.natDegree ∧
        Polynomial.aeval α hbar = 0 ∧ ∀ q, Polynomial.aeval α q = 0 → hbar ∣ q :=
    ⟨minpoly (ZMod p) α, minpoly.monic hα_int, minpoly.natDegree_pos hα_int,
      minpoly.aeval (ZMod p) α, fun _ => minpoly.dvd (ZMod p) α⟩
  set d := hbar.natDegree
  let h : Polynomial ℤ :=
    Polynomial.X ^ d + ∑ i ∈ range d, Polynomial.C ((hbar.coeff i).val : ℤ) * Polynomial.X ^ i
  have hlow_deg : (∑ i ∈ range d,
      Polynomial.C ((hbar.coeff i).val : ℤ) * Polynomial.X ^ i).natDegree < d := by
    have hrec : ∀ m ≤ d, (∑ i ∈ range m,
        Polynomial.C ((hbar.coeff i).val : ℤ) * Polynomial.X ^ i).natDegree < d := by
      intro m hm
      induction m with
      | zero => simpa using hd_pos
      | succ m ih =>
        rw [Finset.sum_range_succ]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (Nat.max_lt.mpr ⟨ih (by omega), ?_⟩)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ m).trans_lt (by omega)
    exact hrec d le_rfl
  have hh_deg : h.natDegree = d := by
    dsimp only [h]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow d
    · rwa [Polynomial.natDegree_X_pow]
  have hh_monic : h.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hh_deg]
    dsimp only [h]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlow_deg, add_zero]
  have hcast_eq : Int.castRingHom K = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) := by
    ext n; simp
  have hmap_hbar : Polynomial.map (Int.castRingHom (ZMod p)) h = hbar := by
    ext k
    simp only [h, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C]
    have hcoeff_sum : ((∑ i ∈ range d,
        Polynomial.C ((Int.castRingHom (ZMod p)) ((hbar.coeff i).val : ℤ)) *
          Polynomial.X ^ i : Polynomial (ZMod p))).coeff k =
        if k < d then hbar.coeff k else 0 := by
      have hl := map_sum (Polynomial.lcoeff (ZMod p) k)
        (fun i => Polynomial.C ((Int.castRingHom (ZMod p)) ((hbar.coeff i).val : ℤ)) *
          Polynomial.X ^ i) (range d)
      change ((∑ i ∈ range d, _ : Polynomial (ZMod p))).coeff k = _ at hl
      rw [hl]
      have hterm : ∀ i : ℕ,
          (Polynomial.lcoeff (ZMod p) k)
            (Polynomial.C ((Int.castRingHom (ZMod p)) ((hbar.coeff i).val : ℤ)) *
              Polynomial.X ^ i) =
          if k = i then hbar.coeff i else 0 := fun i => by
        change (Polynomial.C _ * Polynomial.X ^ i).coeff k = _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hcast_i : (Int.castRingHom (ZMod p)) ((hbar.coeff i).val : ℤ) = hbar.coeff i := by
          simp
        rw [hcast_i]
        simp only [mul_ite, mul_one, mul_zero]
      simp_rw [hterm]
      by_cases hk : k < d
      · rw [ite_eq_left hk, Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; exact ite_eq_right (Ne.symm hbk)
        · intro hnot; exact absurd (mem_range.mpr hk) hnot
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun b hb => ite_eq_right ?_
        have := mem_range.mp hb; omega
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum]
    by_cases hk_lt : k < d
    · rw [ite_eq_right (by omega : ¬(k = d)), ite_eq_left hk_lt, zero_add]
    · rw [ite_eq_right hk_lt, add_zero]
      by_cases hk_eq : k = d
      · rw [ite_eq_left hk_eq, hk_eq]
        exact hbar_monic.coeff_natDegree.symm
      · rw [ite_eq_right hk_eq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have heval_zero : Polynomial.eval₂ (Int.castRingHom K) α h = 0 := by
    rw [hcast_eq, ← Polynomial.eval₂_map, hmap_hbar]
    exact hbar_aeval
  let R := AdjoinRoot h
  let π : R →+* K := AdjoinRoot.lift (Int.castRingHom K) α heval_zero
  have hπ_surj : Function.Surjective π := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨0, map_zero π⟩
    · let u : Kˣ := Units.mk0 a ha0
      have hcard_u : Nat.card Kˣ = Fintype.card Kˣ := Nat.card_eq_fintype_card
      rw [hcard_u] at hg_ord
      let powMap : Fin (Fintype.card Kˣ) → Kˣ := fun j => g ^ j.val
      have hinj : Function.Injective powMap := by
        intro j₁ j₂ hj
        ext
        have h1 : j₁.val ∈ Set.Iio (orderOf g) := by rw [Set.mem_Iio, hg_ord]; exact j₁.isLt
        have h2 : j₂.val ∈ Set.Iio (orderOf g) := by rw [Set.mem_Iio, hg_ord]; exact j₂.isLt
        exact pow_injOn_Iio_orderOf h1 h2 hj
      obtain ⟨j, hj⟩ :=
        ((Fintype.bijective_iff_injective_and_card powMap).mpr ⟨hinj, Fintype.card_fin _⟩).right u
      refine ⟨AdjoinRoot.root h ^ j.val, ?_⟩
      rw [map_pow, AdjoinRoot.lift_root]
      have hval := congrArg Units.val hj
      simpa only [powMap, u, α, Units.val_pow_eq_pow_val, Units.val_mk0] using hval
  obtain ⟨B, hB_dim, hB_gen⟩ :
      ∃ B : PowerBasis ℤ R, B.dim = d ∧ B.gen = AdjoinRoot.root h :=
    ⟨AdjoinRoot.powerBasis' hh_monic,
      (AdjoinRoot.powerBasis'_dim hh_monic).trans hh_deg,
      AdjoinRoot.powerBasis'_gen hh_monic⟩
  have hα_li : ∀ c : Fin B.dim → ZMod p,
      (∑ i : Fin B.dim, (algebraMap (ZMod p) K (c i)) * α ^ i.val) = 0 → ∀ i, c i = 0 := by
    intro c hc
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    let qPoly : Polynomial (ZMod p) := ∑ i : Fin B.dim, Polynomial.C (c i) * Polynomial.X ^ i.val
    have hq_aeval : Polynomial.aeval α qPoly = 0 := by
      simpa only [qPoly, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow] using hc
    have hdvd : hbar ∣ qPoly := hbar_dvd qPoly hq_aeval
    have hq_deg : qPoly.natDegree < d := by
      have hrec : ∀ s : Finset (Fin B.dim),
          (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree < d := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hd_pos
        | @insert i s hi ih =>
          rw [sum_insert hi]
          refine (Polynomial.natDegree_add_le _ _).trans_lt (Nat.max_lt.mpr ⟨?_, ih⟩)
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (hB_dim ▸ i.isLt)
      exact hrec univ
    have hq_zero : qPoly = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hq_deg
    have hcoeff_i₀ : qPoly.coeff i₀.val = c i₀ := by
      have hl := map_sum (Polynomial.lcoeff (ZMod p) i₀.val)
        (fun i : Fin B.dim => Polynomial.C (c i) * Polynomial.X ^ i.val) univ
      change qPoly.coeff i₀.val = _ at hl
      rw [hl, Finset.sum_eq_single i₀]
      · change (Polynomial.C (c i₀) * Polynomial.X ^ i₀.val).coeff i₀.val = c i₀
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro b _ hb
        change (Polynomial.C (c b) * Polynomial.X ^ b.val).coeff i₀.val = 0
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (Fin.val_ne_of_ne hb.symm), mul_zero]
      · intro habs; exact absurd (mem_univ i₀) habs
    rw [hq_zero, Polynomial.coeff_zero] at hcoeff_i₀
    exact hi₀ hcoeff_i₀.symm
  have hker : ∀ x : R, π x = 0 ↔ (p : R) ∣ x := by
    intro x
    have hx_sum : x = ∑ i : Fin B.dim, (B.basis.repr x i : R) * B.gen ^ i.val := by
      conv_lhs => rw [← B.basis.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerBasis.basis_eq_pow, zsmul_eq_mul]
    constructor
    · intro hπ0
      rw [hx_sum, map_sum] at hπ0
      have hπ_sum : (∑ i : Fin B.dim,
          algebraMap (ZMod p) K ((B.basis.repr x i : ℤ) : ZMod p) * α ^ i.val) = 0 := by
        refine Eq.trans ?_ hπ0
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, hB_gen, AdjoinRoot.lift_root]
        congr 1
        simp
      have hall0 := hα_li _ hπ_sum
      have hdvd_i : ∀ i : Fin B.dim, (p : ℤ) ∣ B.basis.repr x i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hall0 i)
      choose q_i hq_i using hdvd_i
      refine ⟨∑ i : Fin B.dim, (q_i i : R) * B.gen ^ i.val, ?_⟩
      rw [hx_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq_i i, Int.cast_mul, Int.cast_natCast, mul_assoc]
    · rintro ⟨y, rfl⟩
      rw [map_mul, map_natCast, CharP.cast_eq_zero K p, zero_mul]
  have hreflect : ∀ m k : ℕ, ((p : R) ^ k ∣ (m : R)) ↔ p ^ k ∣ m := by
    intro m k
    constructor
    · rintro ⟨y, hy⟩
      let i0 : Fin B.dim := ⟨0, hB_dim ▸ hd_pos⟩
      have h1_eq : (1 : R) = B.basis i0 := by
        rw [PowerBasis.basis_eq_pow, pow_zero]
      have hm_repr : B.basis.repr (m : R) i0 = (m : ℤ) := by
        have hm_smul : (m : R) = (m : ℤ) • B.basis i0 := by
          rw [← h1_eq, zsmul_eq_mul, Int.cast_natCast, mul_one]
        rw [hm_smul, map_smul, smul_apply, B.basis.repr_self, smul_eq_mul,
          Finsupp.single_apply, ite_eq_left rfl, mul_one]
      have hrhs_repr : B.basis.repr ((p : R) ^ k * y) i0 = (p : ℤ) ^ k * B.basis.repr y i0 := by
        have hsmul : (p : R) ^ k * y = ((p : ℤ) ^ k) • y := by
          rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
        rw [hsmul, map_smul, smul_apply, smul_eq_mul]
      rw [hy, hrhs_repr] at hm_repr
      have hdvd_z : ((p ^ k : ℕ) : ℤ) ∣ (m : ℤ) :=
        ⟨B.basis.repr y i0, by push_cast; exact hm_repr.symm⟩
      exact Int.ofNat_dvd.mp hdvd_z
    · rintro ⟨c, rfl⟩
      exact ⟨(c : R), by push_cast; rfl⟩
  exact ⟨R, inferInstance, π, hπ_surj, hker, hreflect⟩

/-- Binomial lifting congruence: if `(p : R) ^ t ∣ (x - y)` (`1 ≤ t`), then
`(p : R) ^ (t + 1) ∣ (x ^ p - y ^ p)`. -/
private theorem pow_p_sub_dvd_of_sub_dvd {R : Type*} [CommRing R] {p t : ℕ}
    (hp : p.Prime) (ht : 1 ≤ t) {x y : R} (hdvd : (p : R) ^ t ∣ x - y) :
    (p : R) ^ (t + 1) ∣ x ^ p - y ^ p := by
  obtain ⟨z, hz⟩ := hdvd
  have hx : x = (p : R) ^ t * z + y := eq_add_of_sub_eq hz
  rw [hx, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    add_sub_cancel_right]
  refine Finset.dvd_sum fun j hj => ?_
  have hj_lt : j < p := mem_range.mp hj
  by_cases hj_last : j + 1 = p
  · rw [hj_last, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      mul_pow, ← pow_mul]
    refine dvd_mul_of_dvd_left (pow_dvd_pow (p : R) ?_) _
    have hp2 := hp.two_le
    nlinarith
  · have hch_dvd : p ∣ p.choose (j + 1) :=
      hp.dvd_choose_self (Nat.succ_ne_zero j) (by omega)
    obtain ⟨c, hc⟩ := hch_dvd
    rw [hc, Nat.cast_mul, mul_pow, ← pow_mul]
    have hexp : t + 1 ≤ t * (j + 1) + 1 := by nlinarith
    calc (p : R) ^ (t + 1)
        ∣ (p : R) ^ (t * (j + 1) + 1) := pow_dvd_pow (p : R) hexp
      _ ∣ (p : R) ^ (t * (j + 1)) * z ^ (j + 1) * y ^ (p - (j + 1)) * ((p : R) * (c : R)) :=
          ⟨z ^ (j + 1) * y ^ (p - (j + 1)) * (c : R), by rw [pow_succ]; ring⟩

private theorem pow_p_pow_sub_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {x y : R} (hdvd : (p : R) ∣ x - y) :
    ∀ k : ℕ, (p : R) ^ (k + 1) ∣ x ^ (p ^ k) - y ^ (p ^ k)
  | 0 => by simpa using hdvd
  | k + 1 => by
    have ih := pow_p_pow_sub_dvd hp hdvd k
    have hstep := pow_p_sub_dvd_of_sub_dvd hp (Nat.succ_pos k) ih
    rwa [← pow_mul, ← pow_mul, ← pow_succ] at hstep

private theorem prod_sub_one_dvd {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (d : R) (a : ι → R) (ha : ∀ i ∈ s, d ∣ a i - 1) :
    d ∣ (∏ i ∈ s, a i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have h1 : d ∣ a i - 1 := ha i (mem_insert_self i s)
    have h2 : d ∣ (∏ j ∈ s, a j) - 1 := ih (fun j hj => ha j (mem_insert_of_mem hj))
    have hid : a i * (∏ j ∈ s, a j) - 1 =
        (a i - 1) * (∏ j ∈ s, a j) + ((∏ j ∈ s, a j) - 1) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) h2

private theorem card_zero_add_card_pos_eq_n {n : ℕ} (g : Fin n → ℕ) :
    (univ.filter fun v : Fin n => g v = 0).card +
      (univ.filter fun v : Fin n => 0 < g v).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v : Fin n => g v = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hpos_eq : (univ.filter fun v : Fin n => ¬ (g v = 0)) =
      univ.filter fun v : Fin n => 0 < g v := by
    ext v; simp only [mem_filter, mem_univ, true_and]; omega
  rwa [hpos_eq] at h

private theorem charP_of_card_eq_prime_pow (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) : CharP F p := by
  have hp : p.Prime := Fact.out
  obtain ⟨p_ch, hp_ch_inst⟩ := CharP.exists F
  obtain ⟨_, hp_ch, hcard_ch⟩ := FiniteField.card F p_ch
  have hp_eq : p = p_ch := by
    have hdvd : p_ch ∣ p ^ f := by
      rw [← hcard, hcard_ch]
      exact dvd_pow_self p_ch (PNat.ne_zero _)
    exact ((Nat.prime_dvd_prime_iff_eq hp_ch hp).mp (hp_ch.dvd_of_dvd_pow hdvd)).symm
  exact hp_eq ▸ hp_ch_inst

private theorem sum_houWeight_mul_mod_eq {ι : Type*} {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f)
    (ℓ : Fin f) (s : Finset ι) (a b : ι → ℕ) :
    (∑ x ∈ s, houWeight p f ℓ (a x) * b x) % (p ^ f - 1) =
      (p ^ ℓ.val * ∑ x ∈ s, a x * b x) % (p ^ f - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx, mul_add, Nat.add_mod, ih, ← mul_assoc (p ^ ℓ.val),
      Nat.mul_mod (houWeight p f ℓ (a x)), houWeight_mod_eq hp hf ℓ (a x), ← Nat.mul_mod,
      ← Nat.add_mod]

private theorem card_mul_le_sum_mul_sum {α β γ : Type*} (s : Finset α) (I : Finset β)
    (t : β → Finset γ) (a : β → γ → ℕ) (b : γ → α → ℕ) {c : ℕ} {d : β → ℕ}
    (hc : ∀ v ∈ s, c ≤ ∑ i ∈ I, ∑ m ∈ t i, a i m * b m v)
    (hd : ∀ i ∈ I, ∀ m ∈ t i, ∑ v ∈ s, b m v ≤ d i) :
    s.card * c ≤ ∑ i ∈ I, d i * ∑ m ∈ t i, a i m := by
  calc s.card * c
      = ∑ _v ∈ s, c := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ s, ∑ i ∈ I, ∑ m ∈ t i, a i m * b m v := Finset.sum_le_sum hc
    _ = ∑ i ∈ I, ∑ m ∈ t i, a i m * ∑ v ∈ s, b m v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i ∈ I, ∑ m ∈ t i, a i m * d i :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun m hm =>
          Nat.mul_le_mul_left _ (hd i hi m hm)
    _ = ∑ i ∈ I, d i * ∑ m ∈ t i, a i m :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, mul_comm]

private theorem digitSum_pow_mul_pow_sub_one {p f k : ℕ} (hp : 2 ≤ p) :
    digitSum p ((p ^ f) ^ k * (p ^ f - 1)) = f * (p - 1) := by
  rw [← pow_mul, mul_comm (p ^ (f * k)), digitSum_mul_pow hp (p ^ f - 1) (f * k),
    digitSum_pow_sub_one hp f]

private theorem div_le_add_div_of_le {x y z d : ℕ} (hd : 1 ≤ d) (hxy : x ≤ y + z) :
    (x + d - 1) / d ≤ y + (z + d - 1) / d := by
  have hrw : y + (z + d - 1) / d = (z + d - 1 + d * y) / d := by
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < d), add_comm]
  rw [hrw]
  have hy : y ≤ d * y := Nat.le_mul_of_pos_left y hd
  exact Nat.div_le_div_right (by omega)

private theorem sub_sum_mul_le_of_mul_le_sum_mul {ι : Type*} (I : Finset ι)
    {n b D : ℕ} {d s : ι → ℕ} (hd : ∀ i ∈ I, d i ≤ D)
    (h : n * b ≤ ∑ i ∈ I, d i * s i) :
    (n - ∑ i ∈ I, d i) * b ≤ D * ∑ i ∈ I, (s i - b) := by
  have hbound : ∑ i ∈ I, d i * s i ≤ (∑ i ∈ I, d i) * b + D * ∑ i ∈ I, (s i - b) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    calc d i * s i ≤ d i * (b + (s i - b)) := Nat.mul_le_mul_left _ (by omega)
      _ = d i * b + d i * (s i - b) := Nat.mul_add _ _ _
      _ ≤ d i * b + D * (s i - b) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hd i hi)) _
  rw [Nat.sub_mul]
  omega

/-- Character-sum criterion for the divisibility of a common zero count. The map `τ`
need not preserve addition or multiplication: only cardinality divisibility, vanishing of
non-divisible power sums mod `p ^ target`, the two pointwise indicator congruences, and
one-way divisibility reflection at `target` enter the expansion. -/
private theorem commonZeros_dvd_of_character_sums {K : Type*} [CommSemiring K] [Fintype K]
    {p f n r : ℕ} [Fact p.Prime] (P : Fin r → MvPolynomial (Fin n) K)
    {R : Type*} [CommRing R] (τ : K → R) {target s : ℕ}
    (hreflect : ∀ m : ℕ, (p : R) ^ target ∣ (m : R) → p ^ target ∣ m)
    (hcard_dvd : (p : R) ^ f ∣ (Fintype.card K : R)) :
    let q := p ^ f
    let Q (i : Fin r) : MvPolynomial (Fin n) R :=
      ∑ m ∈ (P i).support, C (τ ((P i).coeff m)) * monomial m 1
    let N := q ^ s * (q - 1)
    (∀ u : ℕ, ¬ (q - 1) ∣ u → (p : R) ^ target ∣ ∑ a : K, τ a ^ u) →
    (∀ (a : Fin n → K) (i : Fin r),
        (eval a (P i) = 0 → (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N) ∧
        (eval a (P i) ≠ 0 → (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N - 1)) →
    (∀ (I : Finset (Fin r)) (k : (i : Fin r) → ((Fin n →₀ ℕ) → ℕ)),
        (∀ i ∈ I, ∑ m ∈ (P i).support, k i m = N) →
        (∀ v : Fin n, (q - 1) ∣ ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) →
        ∀ V_mult : ℕ,
          (p - 1) * V_mult + I.card * (f * (p - 1)) =
            ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m) →
        target ≤ f * (univ.filter fun v : Fin n =>
          (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0).card + V_mult) →
    p ^ target ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  intro q Q N hchar_sum hind_pt hcomb
  have hp_prime : p.Prime := Fact.out
  set Zfin : Finset (Fin n → K) := univ.filter fun a => ∀ i : Fin r, eval a (P i) = 0
  rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
  refine hreflect Zfin.card ?_
  have hsum_ie : (p : R) ^ target ∣
      (∑ a : Fin n → K, ∏ i : Fin r, (1 - eval (τ ∘ a) (Q i) ^ N)) - (Zfin.card : R) := by
    rw [show (Zfin.card : R) = ∑ a : Fin n → K, if a ∈ Zfin then 1 else 0 by simp,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun a _ => ?_
    by_cases haZ : a ∈ Zfin
    · rw [ite_eq_left haZ]
      refine prod_sub_one_dvd univ ((p : R) ^ target) _ fun i _ => ?_
      simpa only [sub_sub_cancel_left, dvd_neg] using
        (hind_pt a i).left ((mem_filter.mp haZ).right i)
    · rw [ite_eq_right haZ, sub_zero]
      have ⟨i₀, hi₀⟩ : ∃ i₀, eval a (P i₀) ≠ 0 := by
        simpa only [Zfin, mem_filter, mem_univ, true_and, not_forall] using haZ
      exact (neg_sub (eval (τ ∘ a) (Q i₀) ^ N) 1 ▸ dvd_neg.mpr ((hind_pt a i₀).right hi₀)).trans
        (Finset.dvd_prod_of_mem _ (mem_univ i₀))
  have hexpand_ie : (∑ a : Fin n → K, ∏ i : Fin r, (1 - eval (τ ∘ a) (Q i) ^ N)) =
      ∑ I ∈ (univ : Finset (Fin r)).powerset, (-1 : R) ^ I.card *
        ∑ a : Fin n → K, ∏ i ∈ I, eval (τ ∘ a) (Q i) ^ N := by
    simp_rw [sub_eq_neg_add, Finset.prod_add, Finset.prod_const_one, mul_one, Finset.prod_neg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
  have heval_Qi (a : Fin n → K) (i : Fin r) : eval (τ ∘ a) (Q i) ^ N =
      ∑ km ∈ (P i).support.piAntidiag N, (Nat.multinomial (P i).support km : R) *
        (∏ m ∈ (P i).support, τ ((P i).coeff m) ^ km m) *
        ∏ v : Fin n, τ (a v) ^ ∑ m ∈ (P i).support, km m * m v := by
    rw [map_sum, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun km _ => ?_
    rw [mul_assoc]
    refine congrArg _ ?_
    simp_rw [eval_mul, eval_C, eval_monomial, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Function.comp_apply,
      mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow, ← pow_mul, mul_comm (_ : ℕ) (km _)]
    refine congrArg _ ?_
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_pow_eq_pow_sum _ _ _
  refine (dvd_sub_right ?_).mp (hexpand_ie ▸ hsum_ie)
  refine Finset.dvd_sum fun I _ => dvd_mul_of_dvd_right ?_ _
  simp_rw [heval_Qi, Finset.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun k hk => ?_
  rw [← Finset.mul_sum]
  have hsum_a : (∑ a : Fin n → K, ∏ x ∈ I.attach, ∏ v : Fin n,
      τ (a v) ^ ∑ m ∈ (P x.val).support, k x.val x.property m * m v) =
      ∏ v : Fin n, ∑ b : K,
        τ b ^ ∑ x ∈ I.attach, ∑ m ∈ (P x.val).support, k x.val x.property m * m v := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_pow_eq_pow_sum _ _ _
  rw [hsum_a]
  let k_ext (i : Fin r) (m : Fin n →₀ ℕ) : ℕ := if hi : i ∈ I then k i hi m else 0
  have hk_sum (i : Fin r) (hi : i ∈ I) : ∑ m ∈ (P i).support, k_ext i m = N := by
    simpa only [k_ext, dite_eq_left hi] using
      (Finset.mem_piAntidiag.mp (Finset.mem_pi.mp hk i hi)).left
  let u_fn (v : Fin n) : ℕ := ∑ i ∈ I, ∑ m ∈ (P i).support, k_ext i m * m v
  have hu_attach (v : Fin n) :
      ∑ x ∈ I.attach, ∑ m ∈ (P x.val).support, k x.val x.property m * m v = u_fn v := by
    simp [u_fn, k_ext, ← Finset.sum_attach I]
  simp_rw [hu_attach]
  by_cases hall : ∀ v : Fin n, (q - 1) ∣ u_fn v
  · set V₀ := univ.filter fun v : Fin n => u_fn v = 0
    have hprod_char : (p : R) ^ (f * V₀.card) ∣ ∏ v : Fin n, ∑ b : K, τ b ^ u_fn v := by
      refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset V₀ univ _ (subset_univ _))
      rw [pow_mul, ← prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun v hv => ?_
      simpa only [(mem_filter.mp hv).right, pow_zero, sum_const, card_univ, nsmul_eq_mul,
        mul_one] using hcard_dvd
    let M_prod : ℕ := ∏ i ∈ I, Nat.multinomial (P i).support (k_ext i)
    let V_mult := multiplicity p M_prod
    have hpV_dvd : (p : R) ^ V_mult ∣ (M_prod : R) := by
      rw [← Nat.cast_pow]
      exact Nat.cast_dvd_cast (pow_multiplicity_dvd p M_prod)
    have hV_leg : (p - 1) * V_mult + I.card * (f * (p - 1)) =
        ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k_ext i m) := by
      rw [show V_mult = ∑ i ∈ I, multiplicity p (Nat.multinomial (P i).support (k_ext i)) from
          multiplicity_prod_of_pos hp_prime I _ (fun _ _ => Nat.multinomial_pos _ _),
        Finset.mul_sum, show I.card * (f * (p - 1)) = ∑ _i ∈ I, (f * (p - 1)) by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← digitSum_pow_mul_pow_sub_one (k := s) hp_prime.two_le,
        ← show ∑ m ∈ (P i).support, k_ext i m = (p ^ f) ^ s * (p ^ f - 1) from hk_sum i hi]
      exact sub_one_mul_multiplicity_multinomial hp_prime (P i).support (k_ext i)
    have hMcast : (∏ x ∈ I.attach, (Nat.multinomial (P x.val).support (k x.val x.property) : R)) =
        (M_prod : R) := by
      simp [M_prod, k_ext, ← Finset.prod_attach I]
    rw [hMcast, mul_assoc]
    exact (pow_dvd_pow (p : R)
      (add_comm V_mult (f * V₀.card) ▸ hcomb I k_ext hk_sum hall V_mult hV_leg)).trans
      (pow_add (p : R) _ _ ▸ mul_dvd_mul hpV_dvd (dvd_mul_of_dvd_right hprod_char _))
  · obtain ⟨v₀, hv₀_ndvd⟩ := not_forall.mp hall
    exact dvd_mul_of_dvd_right ((hchar_sum _ hv₀_ndvd).trans
      (Finset.dvd_prod_of_mem (fun v : Fin n => ∑ b : K, τ b ^ u_fn v) (mem_univ v₀))) _

/-- Master Teichmüller-lift divisibility theorem: over any finite field `F` of cardinality `p ^ f`,
if every active multinomial exponent tuple satisfies the combinatorial valuation bound
`target ≤ f * #{v | u_v = 0} + V_mult`, then `p ^ target` divides the common zero count. -/
private theorem prime_pow_dvd_ncard_common_zeros_of_multinomial_bound
    (F : Type u) [Field F] [Fintype F] {p f n r target : ℕ} [Fact p.Prime]
    (hcard : Fintype.card F = p ^ f) (P : Fin r → MvPolynomial (Fin n) F)
    (hcomb : ∀ (I : Finset (Fin r)) (k : (i : Fin r) → ((Fin n →₀ ℕ) → ℕ)),
      (∀ i ∈ I, ∑ m ∈ (P i).support, k i m = (p ^ f) ^ target * (p ^ f - 1)) →
      (∀ v : Fin n, (p ^ f - 1) ∣ ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) →
      ∀ V_mult : ℕ,
        (p - 1) * V_mult + I.card * (f * (p - 1)) =
          ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m) →
        target ≤ f * (univ.filter fun v : Fin n =>
          (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0).card + V_mult) :
    p ^ target ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  have hf1 : 1 ≤ f := Nat.pos_of_ne_zero fun hf0 =>
    Fintype.one_lt_card.ne' (by simpa [hf0] using hcard)
  have : CharP F p := charP_of_card_eq_prime_pow F hcard
  set q := p ^ f
  have hq2 : 2 ≤ q := hcard ▸ Fintype.one_lt_card
  obtain ⟨R, _, π, hπ_surj, hker, hreflect⟩ := exists_unramified_lift_ring F (p := p)
  choose lift₀ hlift₀ using hπ_surj
  let τ : F → R := fun a => (lift₀ a) ^ (q ^ target)
  have hπ_τ (a : F) : π (τ a) = a := by
    rw [map_pow, hlift₀ a]
    exact hcard ▸ FiniteField.pow_card_pow target a
  have hcong (x y : R) (hxy : π x = π y) :
      (p : R) ^ target ∣ x ^ (q ^ target) - y ^ (q ^ target) := by
    have hdvd_f := pow_p_pow_sub_dvd (Fact.out : p.Prime)
      ((hker (x - y)).mp (by rw [map_sub, hxy, sub_self])) (f * target)
    rw [show p ^ (f * target) = q ^ target from pow_mul p f target] at hdvd_f
    have hle : target ≤ f * target := Nat.le_mul_of_pos_left _ hf1
    exact (pow_dvd_pow (p : R) (by omega : target ≤ f * target + 1)).trans hdvd_f
  have hτ_mul (a b : F) : (p : R) ^ target ∣ τ (a * b) - τ a * τ b := by
    rw [← mul_pow]
    exact hcong (lift₀ (a * b)) (lift₀ a * lift₀ b) (by rw [hlift₀, map_mul, hlift₀, hlift₀])
  have hchar_sum (u : ℕ) (hu_ndvd : ¬ (q - 1) ∣ u) : (p : R) ^ target ∣ ∑ a : F, τ a ^ u := by
    obtain ⟨g, hg_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard] at hg_ord
    have hαu_ne1 : (g : F) ^ u ≠ 1 := fun h1 =>
      hu_ndvd <| hg_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr (Units.ext <| by simpa using h1)
    set S_u : R := ∑ a : F, τ a ^ u
    have hdiff_dvd : (p : R) ^ target ∣ (τ (g : F) ^ u - 1) * S_u := by
      rw [sub_mul, one_mul, Finset.mul_sum,
        show S_u = ∑ a : F, τ ((g : F) * a) ^ u from
          (Equiv.sum_comp (Equiv.mulLeft₀ (g : F) (Units.ne_zero g)) (fun x => τ x ^ u)).symm,
        ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun a _ => ?_
      rw [← mul_pow]
      exact (neg_sub (τ ((g : F) * a)) (τ (g : F) * τ a) ▸
        dvd_neg.mpr (hτ_mul (g : F) a)).trans (sub_dvd_pow_sub_pow _ _ u)
    let inv₀ : R := lift₀ ((g : F) ^ u - 1)⁻¹
    obtain ⟨w, hw⟩ := (hker (1 - inv₀ * (τ (g : F) ^ u - 1))).mp <| by
      rw [map_sub, map_one, map_mul, hlift₀, map_sub, map_pow, hπ_τ, map_one,
        inv_mul_cancel₀ (sub_ne_zero.mpr hαu_ne1), sub_self]
    have hid : (∑ j ∈ range target, ((p : R) * w) ^ j) * inv₀ * (τ (g : F) ^ u - 1) =
        1 - (p : R) ^ target * w ^ target := by
      rw [mul_assoc, show inv₀ * (τ (g : F) ^ u - 1) = 1 - (p : R) * w by linear_combination -hw,
        geom_sum_mul_neg, mul_pow]
    rw [show S_u = (∑ j ∈ range target, ((p : R) * w) ^ j) * inv₀ * ((τ (g : F) ^ u - 1) * S_u) +
        (p : R) ^ target * (w ^ target * S_u) by linear_combination -S_u * hid]
    exact dvd_add (dvd_mul_of_dvd_right hdiff_dvd _) (dvd_mul_right _ _)
  let Q (i : Fin r) : MvPolynomial (Fin n) R :=
    ∑ m ∈ (P i).support, C (τ ((P i).coeff m)) * monomial m 1
  have hmap_Q (i : Fin r) : (Q i).map π = P i := by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun m _ => by
      rw [map_mul, MvPolynomial.map_C, hπ_τ, MvPolynomial.map_monomial, map_one,
        C_mul_monomial, mul_one]).trans (P i).as_sum.symm
  set N := q ^ target * (q - 1)
  have htarget_le_N : target ≤ N := (Nat.lt_two_pow_self (n := target)).le.trans <| by
    simpa only [N, mul_one] using
      Nat.mul_le_mul (Nat.pow_le_pow_left hq2 target) (show 1 ≤ q - 1 by omega)
  have hind_pt (a : Fin n → F) (i : Fin r) :
      (eval a (P i) = 0 → (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N) ∧
      (eval a (P i) ≠ 0 → (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N - 1) := by
    have hπ_ev : π (eval (τ ∘ a) (Q i)) = eval a (P i) := by
      simpa only [show ⇑π ∘ (τ ∘ a) = a from funext fun v => hπ_τ (a v), hmap_Q i] using
        MvPolynomial.map_eval π (τ ∘ a) (Q i)
    refine ⟨fun hz => (pow_dvd_pow (p : R) htarget_le_N).trans
      (pow_dvd_pow_of_dvd ((hker _).mp (hπ_ev.trans hz)) N), fun hnz => ?_⟩
    set b := eval a (P i)
    have h2 : (p : R) ^ target ∣ eval (τ ∘ a) (Q i) ^ N - ((lift₀ b) ^ (q ^ target)) ^ (q - 1) :=
      (pow_mul (eval (τ ∘ a) (Q i)) (q ^ target) (q - 1)).symm ▸
        (hcong _ _ (hπ_ev.trans (hlift₀ b).symm)).trans (sub_dvd_pow_sub_pow _ _ (q - 1))
    have h3 : (p : R) ^ target ∣ ((lift₀ b) ^ (q ^ target)) ^ (q - 1) - 1 := by
      have h3' := hcong ((lift₀ b) ^ (q - 1)) 1 <| by
        rw [map_pow, hlift₀ b, map_one, ← hcard]
        exact FiniteField.pow_card_sub_one_eq_one b hnz
      rwa [one_pow, ← pow_mul, mul_comm (q - 1), pow_mul] at h3'
    simpa only [sub_add_sub_cancel] using dvd_add h2 h3
  exact commonZeros_dvd_of_character_sums P τ (fun m => (hreflect m target).mp)
    (by rw [hcard, Nat.cast_pow]) hchar_sum hind_pt hcomb

private theorem ncard_eval_zero_add_ne_zero (F : Type u) [Field F] [Fintype F]
    {n : ℕ} (P : MvPolynomial (Fin n) F) :
    Set.ncard {x : Fin n → F | eval x P = 0} +
      Set.ncard {x : Fin n → F | eval x P ≠ 0} = Fintype.card F ^ n := by
  classical
  rw [← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → F)))
    (fun x : Fin n → F => eval x P = 0)
  rwa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h

end TeichmullerAndHou

/-- **Katz's theorem (1971):** over every finite field `F` (`q = Fintype.card F`), for any `r`
polynomials `P i : MvPolynomial (Fin n) F` with `(P i).totalDegree ≤ d i ≤ D` (`1 ≤ D`), the
prime-power `q ^ ⌈(n - ∑ i, d i) / D⌉` divides the number of common zeros in `Fⁿ`. -/
theorem card_pow_dvd_ncard_common_zeros (F : Type u) [Field F] [Fintype F]
    {n r D : ℕ} (hD : 1 ≤ D) (P : Fin r → MvPolynomial (Fin n) F) (d : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i) (hdD : ∀ i : Fin r, d i ≤ D) :
    Fintype.card F ^ ((n - ∑ i : Fin r, d i + D - 1) / D) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨f, hp, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  set q := p ^ (f : ℕ)
  have hq2 : 2 ≤ q := hcard ▸ Fintype.one_lt_card
  set μ := (n - ∑ i : Fin r, d i + D - 1) / D
  rw [hcard, ← pow_mul]
  refine prime_pow_dvd_ncard_common_zeros_of_multinomial_bound F hcard P ?_
  intro I k hk_sum hu_dvd V_mult hV_mult
  set V₀ := univ.filter fun v : Fin n => (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0
  set V₁ := univ.filter fun v : Fin n => 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  have hn_part : V₀.card + V₁.card = n :=
    card_zero_add_card_pos_eq_n fun v => ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  have hper_ℓ (ℓ : Fin f) :
      ((V₁.card - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1) ≤
        ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) := by
    let S_i (i : Fin r) : ℕ := ∑ m ∈ (P i).support, houWeight p f ℓ (k i m)
    let K_i (i : Fin r) : ℕ := S_i i / (q - 1)
    have hSK (i : Fin r) (hi : i ∈ I) : S_i i = K_i i * (q - 1) :=
      (Nat.div_mul_cancel <| Nat.dvd_iff_mod_eq_zero.mpr <| by
        have hcong := sum_houWeight_mul_mod_eq hp.two_le f.pos ℓ (P i).support (k i) (fun _ => 1)
        simp only [mul_one] at hcong
        rw [hcong, hk_sum i hi, show p ^ ℓ.val * (q ^ ((f : ℕ) * μ) * (q - 1)) =
          (q - 1) * (p ^ ℓ.val * q ^ ((f : ℕ) * μ)) by ring, Nat.mul_mod_right]).symm
    have hK_pos (i : Fin r) (hi : i ∈ I) : 1 ≤ K_i i :=
      Nat.pos_of_mul_pos_right <| hSK i hi ▸
        (Nat.pos_of_ne_zero fun h0 =>
          (Nat.mul_pos (Nat.pow_pos (by omega : 0 < p ^ (f : ℕ)))
            (by omega : 0 < p ^ (f : ℕ) - 1)).ne' <|
          (hk_sum i hi).symm.trans <| Finset.sum_eq_zero fun m hm =>
            (houWeight_eq_zero_iff hp.two_le f.pos ℓ _).mp (Finset.sum_eq_zero_iff.mp h0 m hm) :
          0 < S_i i)
    have hv_ge (v : Fin n) (hv : v ∈ V₁) :
        q - 1 ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) * m v := by
      refine Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => (mem_filter.mp hv).right.ne' <|
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun m hm => by
          rcases mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp
            (Finset.sum_eq_zero_iff.mp h0 i hi) m hm) with hw | hm0
          · rw [(houWeight_eq_zero_iff hp.two_le f.pos ℓ _).mp hw, zero_mul]
          · rw [hm0, mul_zero]) (Nat.dvd_iff_mod_eq_zero.mpr ?_)
      have hmod := sum_houWeight_mul_mod_eq hp.two_le f.pos ℓ
        (I.sigma fun i => (P i).support) (fun x => k x.fst x.snd) (fun x => x.snd v)
      rw [Finset.sum_sigma, Finset.sum_sigma] at hmod
      rw [hmod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp (hu_dvd v), mul_zero, Nat.zero_mod]
    have hsum_V1 : V₁.card * (q - 1) ≤ (q - 1) * ∑ i ∈ I, d i * K_i i :=
      (card_mul_le_sum_mul_sum V₁ I (fun i => (P i).support)
        (fun i m => houWeight p f ℓ (k i m)) (fun m v => m v) hv_ge fun i _ m hm =>
          (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans <|
            (Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl) ▸
              MvPolynomial.le_totalDegree hm).trans (hdeg i)).trans_eq <| by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        change d i * S_i i = _
        rw [hSK i hi, mul_comm (K_i i), mul_left_comm]
    have hdiff_le := sub_sum_mul_le_of_mul_le_sum_mul I (n := V₁.card) (b := 1)
      (fun i _ => hdD i) <| by
        simpa only [mul_one] using
          le_of_mul_le_mul_left (mul_comm V₁.card (q - 1) ▸ hsum_V1) (by omega : 0 < q - 1)
    have hceil_le : (V₁.card - ∑ i ∈ I, d i + D - 1) / D ≤ ∑ i ∈ I, (K_i i - 1) :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < D)).mpr (by omega)
    have hK_sum : (∑ i ∈ I, (K_i i - 1)) + I.card = ∑ i ∈ I, K_i i := by
      rw [Finset.sum_tsub_distrib I hK_pos, sum_const, smul_eq_mul, mul_one]
      exact Nat.sub_add_cancel <| by
        simpa only [sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hK_pos
    exact (Nat.mul_le_mul_right (q - 1) (by omega : _ ≤ ∑ i ∈ I, K_i i)).trans_eq <| by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi => (hSK i hi).symm
  have hmul_p1 := calc
    (q - 1) * ((p - 1) * ((f : ℕ) * ((V₁.card - ∑ i ∈ I, d i + D - 1) / D)) +
        I.card * ((f : ℕ) * (p - 1)))
      = (p - 1) * ∑ _ℓ : Fin f, (((V₁.card - ∑ i ∈ I, d i + D - 1) / D + I.card) * (q - 1)) := by
          rw [sum_const, card_fin, smul_eq_mul]
          ring
    _ ≤ (p - 1) * ∑ ℓ : Fin f, ∑ i ∈ I, ∑ m ∈ (P i).support, houWeight p f ℓ (k i m) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun ℓ _ => hper_ℓ ℓ)
    _ = ∑ i ∈ I, ∑ m ∈ (P i).support, (p - 1) * ∑ ℓ : Fin f, houWeight p f ℓ (k i m) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ i ∈ I, ∑ m ∈ (P i).support, (q - 1) * digitSum p (k i m) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
            sum_houWeight_eq hp.two_le f.pos (k i m)
    _ = (q - 1) * ((p - 1) * V_mult + I.card * ((f : ℕ) * (p - 1))) := by
          simp_rw [← Finset.mul_sum]
          rw [hV_mult]
  have hV_lb := le_of_mul_le_mul_left (Nat.le_of_add_le_add_right
    (le_of_mul_le_mul_left hmul_p1 (by omega : 0 < q - 1))) (Nat.sub_pos_of_lt hp.one_lt)
  have hsumI_le := Finset.sum_le_univ_sum_of_nonneg (s := I) (f := d) fun _ => Nat.zero_le _
  exact (mul_add (f : ℕ) V₀.card _ ▸ Nat.mul_le_mul_left (f : ℕ) (div_le_add_div_of_le hD
    (by omega : n - ∑ i : Fin r, d i ≤ V₀.card + (V₁.card - ∑ i ∈ I, d i)))).trans
    (Nat.add_le_add_left hV_lb _)

/-- **Ax's theorem (1964):** over every finite field `F` (`q = Fintype.card F`), for every
polynomial `P : MvPolynomial (Fin n) F` of total degree at most `d` (`1 ≤ d`),
`q ^ (⌈n / d⌉ - 1)` divides the number of zeros of `P` in `Fⁿ`. -/
theorem card_pow_dvd_ncard_eval_eq_zero (F : Type u) [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ d) :
    Fintype.card F ^ ((n + d - 1) / d - 1) ∣
      Set.ncard {x : Fin n → F | eval x P = 0} := by
  have hkatz := card_pow_dvd_ncard_common_zeros F (r := 1) hd (fun _ => P) (fun _ => d)
    (fun _ => hdeg) (fun _ => le_rfl)
  have hset : {x : Fin n → F | ∀ _i : Fin 1, eval x P = 0} = {x : Fin n → F | eval x P = 0} := by
    ext x; simp
  have hexp : (n - ∑ _i : Fin 1, d + d - 1) / d = (n + d - 1) / d - 1 := by
    rw [sum_const, card_fin, smul_eq_mul, one_mul]
    rcases le_or_gt n d with hle | hgt
    · have h1 : (n - d + d - 1) / d = 0 := by
        rw [Nat.sub_eq_zero_of_le hle, zero_add]
        exact Nat.div_eq_of_lt (by omega)
      have h2 : (n + d - 1) / d ≤ 1 := by
        refine (Nat.div_le_iff_le_mul_add_pred hd).mpr ?_
        omega
      omega
    · have h1 : n + d - 1 = (n - d + d - 1) + d * 1 := by omega
      rw [h1, Nat.add_mul_div_left _ _ hd, Nat.add_sub_cancel]
  rwa [hset, hexp] at hkatz

/-- **Ax–McEliece `q`-ary Reed–Muller weight divisibility:** over every finite field `F`, for every
polynomial `P : MvPolynomial (Fin n) F` of total degree at most `d` (`1 ≤ d`),
`Fintype.card F ^ (⌈n / d⌉ - 1)` divides the Hamming weight `#{x : Fin n → F | eval x P ≠ 0}`. -/
theorem card_pow_dvd_ncard_eval_ne_zero (F : Type u) [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ d) :
    Fintype.card F ^ ((n + d - 1) / d - 1) ∣
      Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  classical
  have h0 := card_pow_dvd_ncard_eval_eq_zero F hd P hdeg
  have hpart := ncard_eval_zero_add_ne_zero F P
  have hexp_le : (n + d - 1) / d - 1 ≤ n := by
    have hnd : n ≤ d * n := Nat.le_mul_of_pos_left n hd
    have hle1 : (n + d - 1) / d ≤ n + 1 :=
      (Nat.div_le_iff_le_mul_add_pred hd).mpr (by rw [mul_add, mul_one]; omega)
    omega
  have hall_dvd : Fintype.card F ^ ((n + d - 1) / d - 1) ∣ Fintype.card F ^ n :=
    pow_dvd_pow _ hexp_le
  rw [← hpart] at hall_dvd
  exact (Nat.dvd_add_right h0).mp hall_dvd

/-- **Moreno–Moreno's `p`-weight theorem (1995):** over every finite field `F` of cardinality
`p ^ f` (`p` prime), for any `r` polynomials `P i : MvPolynomial (Fin n) F` with
`pWeightDegree p (P i) ≤ w i ≤ W` (`1 ≤ W`),
`p ^ ⌈f * (n - ∑ i, w i) / W⌉` divides the number of common zeros in `Fⁿ`. -/
theorem prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le (F : Type u) [Field F] [Fintype F]
    {p f n r W : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hW : 1 ≤ W)
    (P : Fin r → MvPolynomial (Fin n) F) (w : Fin r → ℕ)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf1 : 1 ≤ f := Nat.pos_of_ne_zero fun hf0 =>
    Fintype.one_lt_card.ne' (by simpa [hf0] using hcard)
  refine prime_pow_dvd_ncard_common_zeros_of_multinomial_bound F hcard P ?_
  intro I k hk_sum hu_dvd V_mult hV_mult
  set V₀ := univ.filter fun v : Fin n => (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) = 0
  set V₁ := univ.filter fun v : Fin n => 0 < ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  have hn_part : V₀.card + V₁.card = n :=
    card_zero_add_card_pos_eq_n fun v => ∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v
  let S_i (i : Fin r) : ℕ := ∑ m ∈ (P i).support, digitSum p (k i m)
  have hSi_ge (i : Fin r) (hi : i ∈ I) : f * (p - 1) ≤ S_i i := by
    rw [← digitSum_pow_mul_pow_sub_one (k := (f * (n - ∑ i : Fin r, w i) + W - 1) / W) hp2,
      ← hk_sum i hi]
    exact digitSum_sum_le hp2 (P i).support (k i)
  have hv_carry (v : Fin n) (hv : v ∈ V₁) :
      f * (p - 1) ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m) * digitSum p (m v) := by
    calc f * (p - 1)
        ≤ digitSum p (∑ i ∈ I, ∑ m ∈ (P i).support, k i m * m v) :=
          mul_sub_one_le_digitSum_of_pow_sub_one_dvd hp2 hf1 (mem_filter.mp hv).right (hu_dvd v)
      _ ≤ ∑ i ∈ I, digitSum p (∑ m ∈ (P i).support, k i m * m v) := digitSum_sum_le hp2 I _
      _ ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m * m v) :=
          Finset.sum_le_sum fun i _ => digitSum_sum_le hp2 (P i).support _
      _ ≤ ∑ i ∈ I, ∑ m ∈ (P i).support, digitSum p (k i m) * digitSum p (m v) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m _ => digitSum_mul_le hp2 _ _
  have hsum_V1 : V₁.card * (f * (p - 1)) ≤ ∑ i ∈ I, w i * S_i i :=
    card_mul_le_sum_mul_sum V₁ I (fun i => (P i).support)
      (fun i m => digitSum p (k i m)) (fun m v => digitSum p (m v)) hv_carry fun i _ m hm =>
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans <| by
          rw [← Finsupp.sum_fintype m _ (fun _ => digitSum_zero p)]
          exact (Finset.le_sup hm).trans (hw i)
  have hexcess : ∑ i ∈ I, (S_i i - f * (p - 1)) = (p - 1) * V_mult := by
    rw [Finset.sum_tsub_distrib I hSi_ge, sum_const, smul_eq_mul]
    change (p - 1) * V_mult + I.card * (f * (p - 1)) = ∑ i ∈ I, S_i i at hV_mult
    omega
  have hw_bound := sub_sum_mul_le_of_mul_le_sum_mul I (fun i _ => hwW i) hsum_V1
  rw [hexcess, show (V₁.card - ∑ i ∈ I, w i) * (f * (p - 1)) =
      (p - 1) * (f * (V₁.card - ∑ i ∈ I, w i)) by ring,
    show W * ((p - 1) * V_mult) = (p - 1) * (W * V_mult) by ring] at hw_bound
  have hV_lb : (f * (V₁.card - ∑ i ∈ I, w i) + W - 1) / W ≤ V_mult :=
    (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < W)).mpr <| by
      have := le_of_mul_le_mul_left hw_bound (by omega : 0 < p - 1)
      omega
  have hsumI_le := Finset.sum_le_univ_sum_of_nonneg (s := I) (f := w) fun _ => Nat.zero_le _
  exact (div_le_add_div_of_le hW <| by
    rw [← mul_add]
    exact Nat.mul_le_mul_left f (by omega)).trans (Nat.add_le_add_left hV_lb _)

/-- **Prime-field Moreno–Moreno specialization (`F = ZMod p`):**
`p ^ ⌈(n - ∑ i, w i) / W⌉` divides the number of common zeros in `(ZMod p)ⁿ`. -/
theorem zmod_prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le
    {p n r W : ℕ} [Fact p.Prime] (hW : 1 ≤ W)
    (P : Fin r → MvPolynomial (Fin n) (ZMod p)) (w : Fin r → ℕ)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ ((n - ∑ i : Fin r, w i + W - 1) / W) ∣
      Set.ncard {x : Fin n → ZMod p | ∀ i : Fin r, eval x (P i) = 0} := by
  have hcard : Fintype.card (ZMod p) = p ^ 1 := by rw [ZMod.card, pow_one]
  simpa only [one_mul] using
    prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le (ZMod p) hcard hW P w hw hwW

/-- **`p`-weight Hamming-weight divisibility:** over every finite field `F` of cardinality `p ^ f`,
if `pWeightDegree p P ≤ w` (`1 ≤ w`), then `p ^ ⌈f * (n - w) / w⌉` divides
`Set.ncard {x : Fin n → F | eval x P ≠ 0}`. -/
theorem prime_pow_dvd_ncard_eval_ne_zero_of_pWeightDegree_le (F : Type u) [Field F] [Fintype F]
    {p f n w : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hw1 : 1 ≤ w)
    (P : MvPolynomial (Fin n) F) (hw : pWeightDegree p P ≤ w) :
    p ^ ((f * (n - w) + w - 1) / w) ∣
      Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  classical
  have h0 := prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F (r := 1) hcard hw1
    (fun _ => P) (fun _ => w) (fun _ => hw) (fun _ => le_rfl)
  have hset : {x : Fin n → F | ∀ _i : Fin 1, eval x P = 0} = {x : Fin n → F | eval x P = 0} := by
    ext x; simp
  rw [hset, sum_const, card_fin, smul_eq_mul, one_mul] at h0
  have hpart : Set.ncard {x : Fin n → F | eval x P = 0} +
      Set.ncard {x : Fin n → F | eval x P ≠ 0} = p ^ (f * n) := by
    have h := ncard_eval_zero_add_ne_zero F P
    rwa [hcard, ← pow_mul] at h
  have hexp_le : (f * (n - w) + w - 1) / w ≤ f * n := by
    refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < w)).mpr ?_
    have h1 : f * (n - w) ≤ f * n := Nat.mul_le_mul_left f (Nat.sub_le _ _)
    have h2 : f * n ≤ w * (f * n) := Nat.le_mul_of_pos_left _ hw1
    omega
  have hall_dvd : p ^ ((f * (n - w) + w - 1) / w) ∣ p ^ (f * n) := pow_dvd_pow p hexp_le
  rw [← hpart] at hall_dvd
  exact (Nat.dvd_add_right h0).mp hall_dvd

/-- **Unified Katz–Moreno–Moreno divisibility:** `p` raised to the maximum of the Katz `q`-power
exponent `f * ⌈(n - ∑ i, d i) / D⌉` and the Moreno–Moreno `p`-weight exponent
`⌈f * (n - ∑ i, w i) / W⌉` divides the common zero count in `Fⁿ`. -/
theorem prime_pow_max_dvd_ncard_common_zeros (F : Type u) [Field F] [Fintype F]
    {p f n r D W : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f)
    (hD : 1 ≤ D) (hW : 1 ≤ W) (P : Fin r → MvPolynomial (Fin n) F) (d w : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i) (hdD : ∀ i : Fin r, d i ≤ D)
    (hw : ∀ i : Fin r, pWeightDegree p (P i) ≤ w i) (hwW : ∀ i : Fin r, w i ≤ W) :
    p ^ max (f * ((n - ∑ i : Fin r, d i + D - 1) / D))
        ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) ∣
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  rcases max_choice (f * ((n - ∑ i : Fin r, d i + D - 1) / D))
      ((f * (n - ∑ i : Fin r, w i) + W - 1) / W) with hmax | hmax
  · rw [hmax, pow_mul, ← hcard]
    exact card_pow_dvd_ncard_common_zeros F hD P d hdeg hdD
  · rw [hmax]
    exact prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F hcard hW P w hw hwW

/-! ### Unit-exact norm-sum extremals & bidirectional Katz vs. Moreno–Moreno separation -/

section NormSumExtremals

/-- Homogeneous degree-`s` finite-field norm polynomial over `K = GaloisField p f` (`1 ≤ f, s`),
whose evaluation at `0` vanishes uniquely and whose nonzero fibers all have exact size
`∑ m ∈ range s, (p ^ f) ^ m`. -/
private theorem exists_normPoly_galoisField (p f s : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f) (hs : 1 ≤ s) :
    let K := GaloisField p f
    ∃ N_s : MvPolynomial (Fin s) K,
      N_s.totalDegree ≤ s ∧
      (∀ y : Fin s → K, eval y N_s = 0 ↔ y = 0) ∧
      (∀ a : K, a ≠ 0 →
        Set.ncard {y : Fin s → K | eval y N_s = a} =
          ∑ m ∈ range s, (p ^ f) ^ m) := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let L := GaloisField p (f * s)
  let : Fintype L := Fintype.ofFinite L
  have hf_ne : f ≠ 0 := by omega
  have hfs_ne : f * s ≠ 0 := Nat.mul_ne_zero hf_ne (by omega)
  have hcard_K : Fintype.card K = p ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f hf_ne
  have hcard_L : Fintype.card L = (p ^ f) ^ s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (f * s) hfs_ne, pow_mul]
  have hdvd_fin : Module.finrank (ZMod p) K ∣ Module.finrank (ZMod p) L := by
    rw [GaloisField.finrank p hf_ne, GaloisField.finrank p hfs_ne]
    exact dvd_mul_right f s
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_fin
  let : Algebra K L := φ.toRingHom.toAlgebra
  have hfin_KL : Module.finrank K L = s := by
    have hmul := Module.finrank_mul_finrank (ZMod p) K L
    rw [GaloisField.finrank p hf_ne, GaloisField.finrank p hfs_ne] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < f) hmul
  let b : Module.Basis (Fin s) K L := (Module.finBasis K L).reindex (finCongr hfin_KL)
  let mat : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
    Matrix.of fun i j => ∑ k : Fin s, C (Algebra.leftMulMatrix b (b k) i j) * X k
  let N_s : MvPolynomial (Fin s) K := mat.det
  have hdeg : N_s.totalDegree ≤ s := by
    dsimp only [N_s]
    rw [Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    have h1 : (∏ i : Fin s, mat (σ i) i).totalDegree ≤ ∑ _i : Fin s, 1 := by
      refine (MvPolynomial.totalDegree_finsetProd univ _).trans (Finset.sum_le_sum fun i _ => ?_)
      dsimp only [mat, Matrix.of_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
    simpa using h1
  have heval_norm : ∀ y : Fin s → K, eval y N_s = Algebra.norm K (b.equivFun.symm y) := by
    intro y
    dsimp only [N_s]
    rw [RingHom.map_det (eval y) mat, Algebra.norm_eq_matrix_det b]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mat, Matrix.of_apply, map_sum, map_mul,
      eval_C, eval_X, b.equivFun_symm_apply, map_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hzero_iff : ∀ y : Fin s → K, eval y N_s = 0 ↔ y = 0 := by
    intro y
    rw [heval_norm, Algebra.norm_eq_zero_iff, map_eq_zero_iff _ b.equivFun.symm.injective]
  have hsurj : Function.Surjective (Units.map (Algebra.norm K (S := L))) :=
    FiniteField.unitsMap_norm_surjective K L
  have hfiber_eq : ∀ a₁ a₂ : K, a₁ ≠ 0 → a₂ ≠ 0 →
      (univ.filter fun y : Fin s → K => eval y N_s = a₁).card =
        (univ.filter fun y : Fin s → K => eval y N_s = a₂).card := by
    intro a₁ a₂ ha₁ ha₂
    obtain ⟨u₁, hu₁⟩ := hsurj (Units.mk0 a₁ ha₁)
    obtain ⟨u₂, hu₂⟩ := hsurj (Units.mk0 a₂ ha₂)
    set g := u₂ * u₁⁻¹
    have hg_norm : Algebra.norm K (g : L) * a₁ = a₂ := by
      have hg_map :
          Units.map (Algebra.norm K (S := L)) g = Units.mk0 a₂ ha₂ * (Units.mk0 a₁ ha₁)⁻¹ := by
        rw [map_mul, map_inv, hu₂, hu₁]
      have hnorm_g : Algebra.norm K (g : L) = a₂ * a₁⁻¹ := by
        simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_mk0] using congrArg Units.val hg_map
      rw [hnorm_g, inv_mul_cancel_right₀ ha₁]
    refine Finset.card_bij (fun y _ => b.equivFun ((g : L) * b.equivFun.symm y)) ?_ ?_ ?_
    · intro y hy
      have hy' := (mem_filter.mp hy).right
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [heval_norm, LinearEquiv.symm_apply_apply, map_mul, ← heval_norm, hy', hg_norm]
    · intro y₁ _ y₂ _ h
      have h1 := b.equivFun.injective h
      have h2 := mul_left_cancel₀ (Units.ne_zero g) h1
      exact b.equivFun.symm.injective h2
    · intro z hz
      have hz' := (mem_filter.mp hz).right
      let y := b.equivFun ((g⁻¹ : Lˣ) * b.equivFun.symm z)
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [heval_norm, LinearEquiv.symm_apply_apply, map_mul, ← heval_norm, hz']
        have hginv : Algebra.norm K ((g⁻¹ : Lˣ) : L) * Algebra.norm K (g : L) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        calc Algebra.norm K ((g⁻¹ : Lˣ) : L) * a₂
            = Algebra.norm K ((g⁻¹ : Lˣ) : L) * (Algebra.norm K (g : L) * a₁) := by rw [← hg_norm]
          _ = (Algebra.norm K ((g⁻¹ : Lˣ) : L) * Algebra.norm K (g : L)) * a₁ := by ring
          _ = a₁ := by rw [hginv, one_mul]
      · dsimp only [y]
        rw [LinearEquiv.symm_apply_apply, ← mul_assoc, Units.mul_inv, one_mul,
          LinearEquiv.apply_symm_apply]
  refine ⟨N_s, hdeg, hzero_iff, fun a ha => ?_⟩
  rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
  have hpart_all : (∑ c : K, (univ.filter fun y : Fin s → K => eval y N_s = c).card) =
      (p ^ f) ^ s := by
    have h := Finset.card_eq_sum_card_image (eval · N_s) (univ : Finset (Fin s → K))
    have hsub : univ.image (fun y : Fin s → K => eval y N_s) ⊆ univ := subset_univ _
    have hsum_univ : (∑ c : K, (univ.filter fun y : Fin s → K => eval y N_s = c).card) =
        ∑ c ∈ univ.image (fun y : Fin s → K => eval y N_s),
          (univ.filter fun y : Fin s → K => eval y N_s = c).card := by
      refine (Finset.sum_subset hsub fun c _ hc => ?_).symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      exact hc (Finset.mem_image.mpr ⟨y, mem_univ y, hy⟩)
    rw [hsum_univ, ← h, Finset.card_univ, Fintype.card_fun, hcard_K, Fintype.card_fin]
  have h0_card : (univ.filter fun y : Fin s → K => eval y N_s = 0).card = 1 := by
    have heq : (univ.filter fun y : Fin s → K => eval y N_s = 0) = {0} := by
      ext y; simp [hzero_iff]
    rw [heq, card_singleton]
  have hsplit0 : (∑ c : K, (univ.filter fun y : Fin s → K => eval y N_s = c).card) =
      1 + (p ^ f - 1) * (univ.filter fun y : Fin s → K => eval y N_s = a).card := by
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : K)), h0_card]
    congr 1
    have hcongr : ∀ c ∈ (univ : Finset K).erase 0,
        (univ.filter fun y : Fin s → K => eval y N_s = c).card =
          (univ.filter fun y : Fin s → K => eval y N_s = a).card := fun c hc =>
      hfiber_eq c a (Finset.ne_of_mem_erase hc) ha
    rw [Finset.sum_congr rfl hcongr, sum_const, card_erase_of_mem (mem_univ _), card_univ,
      hcard_K, smul_eq_mul]
  rw [hsplit0] at hpart_all
  have hq2 : 2 ≤ p ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  have hgeom : (p ^ f - 1) * ∑ m ∈ range s, (p ^ f) ^ m = (p ^ f) ^ s - 1 := by
    rw [mul_comm]; exact geom_sum_mul_of_one_le (by omega : 1 ≤ p ^ f) s
  have hqs_pos : 1 ≤ (p ^ f) ^ s := Nat.one_le_pow s (p ^ f) (by omega)
  have hmul_eq : (p ^ f - 1) * (univ.filter fun y : Fin s → K => eval y N_s = a).card =
      (p ^ f - 1) * ∑ m ∈ range s, (p ^ f) ^ m := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ f - 1) hmul_eq

/-- Norm-sum recurrence on `t + 1` disjoint blocks of sizes `s₀, …, s_t ≥ 2`. -/
private theorem exists_normSum_exact_valuation_galoisField (p f : ℕ) [Fact p.Prime]
    (hf : 1 ≤ f) (L : List ℕ) (hL : L ≠ []) (hge2 : ∀ s ∈ L, 2 ≤ s) {B : ℕ}
    (hleB : ∀ s ∈ L, s ≤ B) :
    ∃ (G : MvPolynomial (Fin L.sum) (GaloisField p f)) (z u : ℕ),
      G.totalDegree ≤ B ∧
      (eval 0 G = 0) ∧
      Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} = z ∧
      (∀ a : GaloisField p f, a ≠ 0 →
        Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = a} = u) ∧
      ((z : ℤ) - (u : ℤ) =
        ∏ j ∈ range L.length,
          (-((p ^ f : ℕ) : ℤ) * ∑ m ∈ range (L.getD j 0 - 1), ((p ^ f : ℕ) : ℤ) ^ m)) := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  have hf_ne : f ≠ 0 := by omega
  have hcard_K : Fintype.card K = p ^ f := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p f hf_ne
  set q := p ^ f
  revert hL hge2 hleB
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons s L' ih =>
    intro _ hge2 hleB
    have hs2 : 2 ≤ s := hge2 s List.mem_cons_self
    have hsB : s ≤ B := hleB s List.mem_cons_self
    obtain ⟨N_s, hNs_deg, hNs_zero, hNs_fiber_nc⟩ :=
      exists_normPoly_galoisField p f s hf (by omega)
    have hNs_fiber : ∀ a : K, a ≠ 0 →
        (univ.filter fun y : Fin s → K => eval y N_s = a).card = ∑ m ∈ range s, q ^ m :=
      fun a ha => by
        rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
        exact hNs_fiber_nc a ha
    have hNs_zero_card : (univ.filter fun u : Fin s → K => eval u N_s = 0).card = 1 := by
      rw [show (univ.filter fun u : Fin s → K => eval u N_s = 0) = {0} by ext u; simp [hNs_zero],
        card_singleton]
    by_cases hL'_nil : L' = []
    · subst hL'_nil
      simp only [List.length_singleton, range_one, prod_singleton, List.getD_cons_zero]
      refine ⟨N_s, 1, ∑ m ∈ range s, q ^ m, hNs_deg.trans hsB, (hNs_zero 0).mpr rfl, by
        rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
        exact hNs_zero_card, hNs_fiber_nc, ?_⟩
      have hcast : ((∑ m ∈ range s, q ^ m : ℕ) : ℤ) =
          (q : ℤ) * (∑ m ∈ range (s - 1), (q : ℤ) ^ m) + 1 := by
        rw [Nat.cast_sum, ← geom_sum_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
        simp only [Nat.cast_pow]
      rw [hcast]
      ring
    · obtain ⟨G', z', u', hG'_deg, hG'_0, hz'_nc, hu'_nc, hdiff'⟩ :=
        ih hL'_nil (fun x hx => hge2 x (List.mem_cons_of_mem s hx))
          (fun x hx => hleB x (List.mem_cons_of_mem s hx))
      have hz'_card : (univ.filter fun x : Fin L'.sum → K => eval x G' = 0).card = z' := by
        rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
        exact hz'_nc
      have hu'_card : ∀ a : K, a ≠ 0 →
          (univ.filter fun x : Fin L'.sum → K => eval x G' = a).card = u' := fun a ha => by
        rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
        exact hu'_nc a ha
      let G : MvPolynomial (Fin (s + L'.sum)) K :=
        MvPolynomial.rename (Fin.castAdd L'.sum) N_s +
          MvPolynomial.rename (Fin.natAdd s) G'
      have hG_deg : G.totalDegree ≤ B :=
        (MvPolynomial.totalDegree_add _ _).trans
          (Nat.max_le.mpr
            ⟨(MvPolynomial.totalDegree_rename_le _ _).trans (hNs_deg.trans hsB),
             (MvPolynomial.totalDegree_rename_le _ _).trans hG'_deg⟩)
      have hG_0 : eval 0 G = 0 := by
        dsimp only [G]
        rw [eval_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
        change eval 0 N_s + eval 0 G' = 0
        rw [(hNs_zero 0).mpr rfl, hG'_0, add_zero]
      set u_s := ∑ m ∈ range s, q ^ m
      have hfiber_G : ∀ c : K,
          ((univ.filter fun x : Fin (s + L'.sum) → K => eval x G = c).card : ℤ) =
            (u_s : ℤ) * (q : ℤ) ^ L'.sum +
              (1 - (u_s : ℤ)) *
                ((univ.filter fun v : Fin L'.sum → K => eval v G' = c).card : ℤ) := by
        intro c
        let splitEq : (Fin (s + L'.sum) → K) ≃ (Fin s → K) × (Fin L'.sum → K) :=
          { toFun := fun x => (x ∘ Fin.castAdd L'.sum, x ∘ Fin.natAdd s)
            invFun := fun uv => Fin.addCases uv.fst uv.snd
            left_inv := fun x => funext fun i =>
              Fin.addCases (fun j => by simp) (fun j => by simp) i
            right_inv := fun ⟨u, v⟩ =>
              Prod.ext (funext fun j => by simp) (funext fun j => by simp) }
        have hcard_prod :
            (univ.filter fun x : Fin (s + L'.sum) → K => eval x G = c).card =
              ∑ v : Fin L'.sum → K,
                (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun x _ => ⟨(splitEq x).snd, (splitEq x).fst⟩) ?_ ?_ ?_
          · intro x hx
            have hx' := (mem_filter.mp hx).right
            dsimp only [G] at hx'
            rw [eval_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hx'
            exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, eq_sub_of_add_eq hx'⟩⟩
          · intro x₁ _ x₂ _ h
            simp only [Sigma.mk.injEq] at h
            exact splitEq.injective (Prod.ext (eq_of_heq h.right) h.left)
          · rintro ⟨v, u⟩ hvu
            have hu' := (mem_filter.mp (mem_sigma.mp hvu).right).right
            refine ⟨splitEq.symm (u, v), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · dsimp only [G]
              rw [eval_add, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
              have h1 := congrArg Prod.fst (splitEq.apply_symm_apply (u, v))
              have h2 := congrArg Prod.snd (splitEq.apply_symm_apply (u, v))
              change splitEq.symm (u, v) ∘ Fin.castAdd L'.sum = u at h1
              change splitEq.symm (u, v) ∘ Fin.natAdd s = v at h2
              rw [h1, h2]
              linear_combination hu'
            · simp [splitEq.apply_symm_apply]
        rw [hcard_prod]
        set S_eq := univ.filter fun v : Fin L'.sum → K => eval v G' = c
        set S_ne := univ.filter fun v : Fin L'.sum → K => eval v G' ≠ c
        have hpart_V : S_eq.card + S_ne.card = q ^ L'.sum := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (univ : Finset (Fin L'.sum → K))) (fun v => eval v G' = c)
          rwa [Finset.card_univ, Fintype.card_fun, hcard_K, Fintype.card_fin] at h
        have hsum_split :
            (∑ v : Fin L'.sum → K,
              (univ.filter fun u : Fin s → K => eval u N_s = c - eval v G').card) =
            S_eq.card * 1 + S_ne.card * u_s := by
          rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => eval v G' = c)]
          congr 1
          · rw [Finset.sum_congr rfl fun v hv => by
                rw [(mem_filter.mp hv).right, sub_self, hNs_zero_card],
              sum_const, smul_eq_mul]
          · rw [Finset.sum_congr rfl fun v hv =>
                hNs_fiber _ (sub_ne_zero.mpr (Ne.symm (mem_filter.mp hv).right)),
              sum_const, smul_eq_mul]
        rw [hsum_split]
        have hSne_z : (S_ne.card : ℤ) = (q : ℤ) ^ L'.sum - (S_eq.card : ℤ) := by
          have : (S_eq.card : ℤ) + (S_ne.card : ℤ) = (q : ℤ) ^ L'.sum := by exact_mod_cast hpart_V
          linarith
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hSne_z]
        ring
      set z := (univ.filter fun x : Fin (s + L'.sum) → K => eval x G = 0).card
      set u := (univ.filter fun x : Fin (s + L'.sum) → K => eval x G = 1).card
      refine ⟨G, z, u, hG_deg, hG_0, by
        rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
        rfl,
        fun a ha => by
          rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
          have h1 := hfiber_G a
          have h2 := hfiber_G 1
          rw [hu'_card a ha] at h1
          rw [hu'_card 1 one_ne_zero] at h2
          exact Int.ofNat_inj.mp (h1.trans h2.symm),
        ?_⟩
      have hz_eq := hfiber_G 0
      have hu_eq := hfiber_G 1
      rw [hz'_card] at hz_eq
      rw [hu'_card 1 one_ne_zero] at hu_eq
      change (z : ℤ) = _ at hz_eq
      change (u : ℤ) = _ at hu_eq
      have h1_sub_us : (1 : ℤ) - (u_s : ℤ) =
          -(q : ℤ) * ∑ m ∈ range (s - 1), (q : ℤ) ^ m := by
        have hcast : (u_s : ℤ) = (q : ℤ) * (∑ m ∈ range (s - 1), (q : ℤ) ^ m) + 1 := by
          rw [← geom_sum_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
          simp only [u_s, Nat.cast_sum, Nat.cast_pow]
        rw [hcast]
        ring
      have hdiff_cur : (z : ℤ) - (u : ℤ) =
          (-(q : ℤ) * ∑ m ∈ range (s - 1), (q : ℤ) ^ m) * ((z' : ℤ) - (u' : ℤ)) := by
        rw [hz_eq, hu_eq, ← h1_sub_us]
        ring
      rw [hdiff_cur, hdiff', List.length_cons, Finset.prod_range_succ', List.getD_cons_zero]
      have hshift : (∏ k ∈ range L'.length,
          -(q : ℤ) * ∑ m ∈ range ((s :: L').getD (k + 1) 0 - 1), (q : ℤ) ^ m) =
          ∏ j ∈ range L'.length,
            -(q : ℤ) * ∑ m ∈ range (L'.getD j 0 - 1), (q : ℤ) ^ m :=
        Finset.prod_congr rfl fun k _ => by simp
      rw [hshift, mul_comm]

/-- Extract exact `q`-adic valuation `t = L.length - 1` when `t + 2 ≤ S`. -/
private theorem exact_q_valuation_of_normSum_diff {q S t z u : ℕ} {A_odd : ℤ} (hq : 2 ≤ q)
    (hpart : z + (q - 1) * u = q ^ S)
    (hS : t + 2 ≤ S)
    (hdiff : (z : ℤ) - (u : ℤ) = (-(q : ℤ)) ^ (t + 1) * A_odd)
    (hcop : (q : ℤ) ∣ A_odd - 1) :
    q ^ t ∣ z ∧ ¬ q ^ (t + 1) ∣ z := by
  have hp_z : (z : ℤ) + ((q : ℤ) - 1) * (u : ℤ) = (q : ℤ) ^ S := by
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Int.ofNat_sub (by omega)
    have := congrArg (Nat.cast (R := ℤ)) hpart
    push_cast at this
    rwa [hq1] at this
  have hqz' : (q : ℤ) * (z : ℤ) =
      (q : ℤ) ^ S + ((q : ℤ) - 1) * ((-(q : ℤ)) ^ (t + 1) * A_odd) := by
    calc (q : ℤ) * (z : ℤ)
        = ((z : ℤ) + ((q : ℤ) - 1) * (u : ℤ)) + ((q : ℤ) - 1) * ((z : ℤ) - (u : ℤ)) := by ring
      _ = (q : ℤ) ^ S + ((q : ℤ) - 1) * ((-(q : ℤ)) ^ (t + 1) * A_odd) := by rw [hp_z, hdiff]
  have hneg_pow : (-(q : ℤ)) ^ (t + 1) = (q : ℤ) * ((q : ℤ) ^ t * (-1 : ℤ) ^ (t + 1)) := by
    rw [neg_eq_neg_one_mul (q : ℤ), mul_pow, pow_succ (q : ℤ) t]
    ring
  have hS_split : (q : ℤ) ^ S = (q : ℤ) * ((q : ℤ) ^ t * (q : ℤ) ^ (S - (t + 1))) := by
    conv_lhs => rw [show S = 1 + t + (S - (t + 1)) by omega, pow_add, pow_add, pow_one]
    ring
  set Q_quo : ℤ := (q : ℤ) ^ (S - (t + 1)) + ((q : ℤ) - 1) * (-1 : ℤ) ^ (t + 1) * A_odd
  have hz_closed : (z : ℤ) = (q : ℤ) ^ t * Q_quo := by
    apply mul_left_cancel₀ (by positivity : (q : ℤ) ≠ 0)
    dsimp only [Q_quo]
    rw [hqz', hS_split, hneg_pow]
    ring
  have hqt_dvd : q ^ t ∣ z := by
    refine Int.ofNat_dvd.mp ⟨Q_quo, ?_⟩
    push_cast
    exact hz_closed
  refine ⟨hqt_dvd, fun hqt1 => ?_⟩
  have hqt1_z : ((q ^ (t + 1) : ℕ) : ℤ) ∣ (z : ℤ) := Int.ofNat_dvd.mpr hqt1
  obtain ⟨k, hk⟩ := hqt1_z
  rw [Nat.cast_pow, pow_succ, mul_assoc] at hk
  have hQ_eq : Q_quo = (q : ℤ) * k :=
    mul_left_cancel₀ (pow_ne_zero t (by positivity : (q : ℤ) ≠ 0)) (hz_closed.symm.trans hk)
  obtain ⟨cA, hcA⟩ := hcop
  have hpow_dvd : (q : ℤ) ∣ (q : ℤ) ^ (S - (t + 1)) :=
    dvd_pow_self (q : ℤ) (by omega : S - (t + 1) ≠ 0)
  obtain ⟨cP, hcP⟩ := hpow_dvd
  -- `Q_quo ≡ -(-1)^(t+1) (mod q)`, so `(q : ℤ) ∣ (-1)^(t+1)`, impossible since `q ≥ 2`!
  have hunit_dvd : (q : ℤ) ∣ (-1 : ℤ) ^ (t + 1) := by
    refine ⟨cP + (-1 : ℤ) ^ (t + 1) * (A_odd - cA) - k, ?_⟩
    have hA_eq : A_odd = (q : ℤ) * cA + 1 := eq_add_of_sub_eq hcA
    have : Q_quo - (q : ℤ) * k = 0 := sub_eq_zero.mpr hQ_eq
    dsimp only [Q_quo] at this
    rw [hcP, hA_eq] at this
    rw [hA_eq]
    linear_combination -this
  have h1_dvd : (q : ℤ) ∣ 1 := by
    have hsq : (-1 : ℤ) ^ (t + 1) * (-1 : ℤ) ^ (t + 1) = 1 := by
      rw [← pow_add, show t + 1 + (t + 1) = 2 * (t + 1) by ring, pow_mul]
      norm_num
    rw [← hsq]
    exact dvd_mul_of_dvd_left hunit_dvd _
  have hle1 : q ≤ 1 := Int.le_of_ofNat_le_ofNat (Int.le_of_dvd zero_lt_one h1_dvd)
  omega

/-- When `n ≤ ∑ i, d i`, pack disjoint finite-field norm forms so `{x | ∀ i, P i x = 0} = {0}`. -/
private theorem exists_unique_common_zero_of_le_sum (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f) :
    ∀ (r n : ℕ) (d : Fin r → ℕ), n ≤ ∑ i : Fin r, d i →
      ∃ P : Fin r → MvPolynomial (Fin n) (GaloisField p f),
        (∀ i : Fin r, (P i).totalDegree ≤ d i) ∧
        (∀ x : Fin n → GaloisField p f, (∀ i : Fin r, eval x (P i) = 0) ↔ x = 0) := by
  let K := GaloisField p f
  intro r
  induction r with
  | zero =>
    intro n d hn
    simp only [univ_eq_empty, sum_empty, Nat.le_zero] at hn
    subst hn
    exact ⟨Fin.elim0, fun i => Fin.elim0 i,
      fun x => ⟨fun _ => Subsingleton.elim x 0, fun _ i => Fin.elim0 i⟩⟩
  | succ r ih =>
    intro n d hn
    rw [Fin.sum_univ_succ] at hn
    let s₀ := min n (d 0)
    let n' := n - s₀
    have hs₀_le : s₀ ≤ d 0 := Nat.min_le_right _ _
    have hn_eq : s₀ + n' = n := by omega
    have hn'_le : n' ≤ ∑ j : Fin r, d j.succ := by omega
    obtain ⟨P₀, hP₀_deg, hP₀_zero⟩ :
        ∃ P₀ : MvPolynomial (Fin s₀) K,
          P₀.totalDegree ≤ d 0 ∧ (∀ y : Fin s₀ → K, eval y P₀ = 0 ↔ y = 0) := by
      by_cases hs₀0 : s₀ = 0
      · have : Subsingleton (Fin s₀ → K) := by rw [hs₀0]; infer_instance
        exact ⟨0, by simp, fun y => ⟨fun _ => Subsingleton.elim y 0, fun _ => map_zero _⟩⟩
      · obtain ⟨N_s, hN_deg, hN_zero, _⟩ :=
          exists_normPoly_galoisField p f s₀ hf (by omega)
        exact ⟨N_s, hN_deg.trans hs₀_le, hN_zero⟩
    obtain ⟨P', hP'_deg, hP'_zero⟩ := ih n' (fun j => d j.succ) hn'_le
    let Q : Fin (r + 1) → MvPolynomial (Fin (s₀ + n')) K :=
      Fin.cases (MvPolynomial.rename (Fin.castAdd n') P₀)
        (fun j => MvPolynomial.rename (Fin.natAdd s₀) (P' j))
    let P : Fin (r + 1) → MvPolynomial (Fin n) K :=
      fun i => MvPolynomial.rename (finCongr hn_eq) (Q i)
    refine ⟨P, fun i => ?_, fun x => ?_⟩
    · refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (MvPolynomial.totalDegree_rename_le _ _).trans hP₀_deg
      · exact (MvPolynomial.totalDegree_rename_le _ _).trans (hP'_deg j)
    · constructor
      · intro hall
        have h0 := hall 0
        dsimp only [P, Q] at h0
        rw [Fin.cases_zero, MvPolynomial.eval_rename, MvPolynomial.eval_rename, hP₀_zero] at h0
        have hsucc : ∀ j : Fin r, eval ((x ∘ finCongr hn_eq) ∘ Fin.natAdd s₀) (P' j) = 0 := by
          intro j
          have hj := hall j.succ
          dsimp only [P, Q] at hj
          rwa [Fin.cases_succ, MvPolynomial.eval_rename, MvPolynomial.eval_rename] at hj
        have h1 := (hP'_zero _).mp hsucc
        funext v
        let v' : Fin (s₀ + n') := (finCongr hn_eq).symm v
        have hv_eq : finCongr hn_eq v' = v := Equiv.apply_symm_apply _ v
        by_cases hlt : v'.val < s₀
        · have hc := congrFun h0 ⟨v'.val, hlt⟩
          dsimp only [Function.comp_apply, Pi.zero_apply] at hc
          have hcast : Fin.castAdd n' ⟨v'.val, hlt⟩ = v' := by ext; rfl
          rw [hcast, hv_eq] at hc
          exact hc
        · have hc := congrFun h1 ⟨v'.val - s₀, by omega⟩
          dsimp only [Function.comp_apply, Pi.zero_apply] at hc
          have hnat : Fin.natAdd s₀ ⟨v'.val - s₀, by omega⟩ = v' := by ext; dsimp; omega
          rw [hnat, hv_eq] at hc
          exact hc
      · rintro rfl i
        dsimp only [P, Q]
        rw [MvPolynomial.eval_rename]
        have hcomp0 : (0 : Fin n → K) ∘ finCongr hn_eq = 0 := rfl
        rw [hcomp0]
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.cases_zero, MvPolynomial.eval_rename]
          exact (hP₀_zero 0).mpr rfl
        · rw [Fin.cases_succ, MvPolynomial.eval_rename]
          exact (hP'_zero 0).mpr rfl j

/-- Extract exact `q`-adic valuation `L.length - 1` from
`exists_normSum_exact_valuation_galoisField` whenever `L.length + 1 ≤ L.sum`. -/
private theorem exists_normSum_exact_q_dvd_galoisField (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f)
    (L : List ℕ) (hL : L ≠ []) (hge2 : ∀ s ∈ L, 2 ≤ s) {B : ℕ} (hleB : ∀ s ∈ L, s ≤ B)
    (hS : L.length + 1 ≤ L.sum) :
    ∃ G : MvPolynomial (Fin L.sum) (GaloisField p f),
      G.totalDegree ≤ B ∧
      1 ≤ Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} ∧
      (p ^ f) ^ (L.length - 1) ∣
        Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} ∧
      ¬ (p ^ f) ^ L.length ∣
        Set.ncard {x : Fin L.sum → GaloisField p f | eval x G = 0} := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  have hf_ne : f ≠ 0 := by omega
  have hcard_K : Fintype.card K = p ^ f := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f hf_ne
  set q := p ^ f
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  obtain ⟨G, z, u, hG_deg, hG_0, hz_nc, hu_nc, hdiff⟩ :=
    exists_normSum_exact_valuation_galoisField p f hf L hL hge2 hleB
  have hlen_pos : 1 ≤ L.length := List.length_pos_iff.mpr hL
  set t := L.length - 1
  have ht1 : t + 1 = L.length := by omega
  have hncard_fin : ∀ c : K,
      Set.ncard {x : Fin L.sum → K | eval x G = c} =
        (univ.filter fun x : Fin L.sum → K => eval x G = c).card := fun c => by
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
  have hz_pos : 1 ≤ z := by
    rw [← hz_nc, hncard_fin]
    exact Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, hG_0⟩⟩
  have hpart : z + (q - 1) * u = q ^ L.sum := by
    have htotal : (∑ c : K, (univ.filter fun x : Fin L.sum → K => eval x G = c).card) =
        q ^ L.sum := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := (univ : Finset (Fin L.sum → K))) (t := (univ : Finset K))
        (f := fun x => eval x G) (fun _ _ => mem_univ _)
      rw [Finset.card_univ, Fintype.card_fun, hcard_K, Fintype.card_fin] at h1
      exact h1.symm
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : K))] at htotal
    have h0_eq : (univ.filter fun x : Fin L.sum → K => eval x G = 0).card = z :=
      (hncard_fin 0).symm.trans hz_nc
    have hrest : (∑ c ∈ (univ : Finset K).erase 0,
        (univ.filter fun x : Fin L.sum → K => eval x G = c).card) = (q - 1) * u := by
      have hc : ∀ c ∈ (univ : Finset K).erase 0,
          (univ.filter fun x : Fin L.sum → K => eval x G = c).card = u := fun c hc =>
        (hncard_fin c).symm.trans (hu_nc c (Finset.ne_of_mem_erase hc))
      rw [Finset.sum_congr rfl hc, sum_const, card_erase_of_mem (mem_univ _), card_univ, hcard_K,
        smul_eq_mul]
    rw [h0_eq, hrest] at htotal
    exact htotal
  let f_odd (j : ℕ) : ℤ := ∑ m ∈ range (L.getD j 0 - 1), (q : ℤ) ^ m
  set A_odd : ℤ := ∏ j ∈ range L.length, f_odd j
  have hdiff_fact : (z : ℤ) - (u : ℤ) = (-(q : ℤ)) ^ (t + 1) * A_odd := by
    rw [hdiff, ht1, Finset.prod_mul_distrib, prod_const, card_range]
  have hcop : (q : ℤ) ∣ A_odd - 1 := by
    refine prod_sub_one_dvd (range L.length) (q : ℤ) f_odd fun j hj => ?_
    have hj_lt : j < L.length := mem_range.mp hj
    have hmem_L : L.getD j 0 ∈ L := by
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact List.getElem_mem hj_lt
    have hs2 : 2 ≤ L.getD j 0 := hge2 _ hmem_L
    dsimp only [f_odd]
    rw [show L.getD j 0 - 1 = (L.getD j 0 - 2) + 1 by omega, Finset.sum_range_succ', pow_zero]
    have hmul : (∑ x ∈ range (L.getD j 0 - 2), (q : ℤ) ^ (x + 1)) =
        (q : ℤ) * ∑ x ∈ range (L.getD j 0 - 2), (q : ℤ) ^ x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => pow_succ' (q : ℤ) x
    rw [hmul]
    exact ⟨∑ x ∈ range (L.getD j 0 - 2), (q : ℤ) ^ x, by ring⟩
  obtain ⟨hdvd_t, hndvd_t1⟩ :=
    exact_q_valuation_of_normSum_diff hq2 hpart (by omega : t + 2 ≤ L.sum) hdiff_fact hcop
  rw [ht1] at hndvd_t1
  refine ⟨G, hG_deg, ?_⟩
  rw [hz_nc]
  exact ⟨hz_pos, hdvd_t, hndvd_t1⟩

private theorem ncard_common_zeros_rename_equiv {K : Type*} [Field K] [Finite K]
    {r m n : ℕ} (e : Fin m ≃ Fin n) (P : Fin r → MvPolynomial (Fin m) K) :
    Set.ncard {z : Fin n → K | ∀ i : Fin r, eval z (MvPolynomial.rename e (P i)) = 0} =
      Set.ncard {y : Fin m → K | ∀ i : Fin r, eval y (P i) = 0} := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun z _ => z ∘ e) ?_ ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    simpa only [MvPolynomial.eval_rename] using (mem_filter.mp hz).right i
  · intro z₁ _ z₂ _ h
    funext v
    simpa using congrFun h (e.symm v)
  · intro y hy
    refine ⟨y ∘ e.symm, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, funext fun u => by simp⟩
    rw [MvPolynomial.eval_rename,
      show (y ∘ e.symm) ∘ e = y from funext fun u => by simp]
    exact (mem_filter.mp hy).right i

private theorem ncard_common_zeros_castAdd {K : Type*} [Field K] [Fintype K]
    {r m k : ℕ} (P : Fin r → MvPolynomial (Fin m) K) :
    Set.ncard {z : Fin (m + k) → K |
        ∀ i : Fin r, eval z (MvPolynomial.rename (Fin.castAdd k) (P i)) = 0} =
      Fintype.card K ^ k * Set.ncard {y : Fin m → K | ∀ i : Fin r, eval y (P i) = 0} := by
  classical
  rw [← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hbij :
      (univ.filter fun z : Fin (m + k) → K =>
        ∀ i : Fin r, eval z (MvPolynomial.rename (Fin.castAdd k) (P i)) = 0).card =
      ((univ : Finset (Fin k → K)) ×ˢ
        (univ.filter fun y : Fin m → K => ∀ i : Fin r, eval y (P i) = 0)).card := by
    refine Finset.card_bij (fun z _ => (z ∘ Fin.natAdd m, z ∘ Fin.castAdd k)) ?_ ?_ ?_
    · intro z hz
      refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩⟩
      simpa only [MvPolynomial.eval_rename] using (mem_filter.mp hz).right i
    · intro z₁ _ z₂ _ h
      funext v
      exact Fin.addCases
        (fun j => congrFun (congrArg Prod.snd h) j)
        (fun j => congrFun (congrArg Prod.fst h) j) v
    · rintro ⟨a, y⟩ hay
      refine ⟨Fin.addCases y a, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, ?_⟩
      · rw [MvPolynomial.eval_rename,
          show Fin.addCases y a ∘ Fin.castAdd k = y from funext fun u => by simp]
        exact (mem_filter.mp (mem_product.mp hay).right).right i
      · exact Prod.ext (funext fun j => by simp) (funext fun j => by simp)
  rw [hbij, card_product, card_univ, Fintype.card_fun, Fintype.card_fin]

end NormSumExtremals

/-- **Unit-exact optimality of Katz's theorem (1971) and Ax's theorem (1964):** for every finite
field `F`, every `n : ℕ`, every `r ≥ 1`, and every positive degree tuple `d : Fin r → ℕ`, there
exists an explicit norm-sum system `P` with `(P i).totalDegree ≤ d i`, nonempty zero set, and
exact `q`-adic valuation `μ = (n - ∑ i, d i + D - 1) / D` (`q ^ μ ∣ #Z`, `¬ q ^ (μ + 1) ∣ #Z`). -/
theorem exists_common_zeros_exact_katz_valuation (F : Type u) [Field F] [Fintype F]
    (n r : ℕ) (hr : 1 ≤ r) (d : Fin r → ℕ) (hd : ∀ i : Fin r, 1 ≤ d i) :
    let D := univ.sup d
    let μ := (n - ∑ i : Fin r, d i + D - 1) / D
    ∃ P : Fin r → MvPolynomial (Fin n) F,
      (∀ i : Fin r, (P i).totalDegree ≤ d i) ∧
      1 ≤ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      Fintype.card F ^ μ ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      ¬ Fintype.card F ^ (μ + 1) ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  dsimp only
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨f_pn, hp, hcard⟩ := FiniteField.card F p
  set f : ℕ := (f_pn : ℕ)
  have hf : 1 ≤ f := f_pn.pos
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv
  have hcard_K : Fintype.card K = p ^ f := (Fintype.card_congr e.toEquiv).symm.trans hcard
  set q := p ^ f
  have hq2 : 2 ≤ q := (Nat.pow_le_pow_left hp.two_le 1).trans (Nat.pow_le_pow_right hp.pos hf)
  set D := univ.sup d
  set S_d := ∑ i : Fin r, d i
  set μ := (n - S_d + D - 1) / D
  let i₀ : Fin r := ⟨0, hr⟩
  have hD_ge1 : 1 ≤ D := (hd i₀).trans (Finset.le_sup (f := d) (mem_univ i₀))
  suffices hK : ∃ P_K : Fin r → MvPolynomial (Fin n) K,
      (∀ i : Fin r, (P_K i).totalDegree ≤ d i) ∧
      1 ≤ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      q ^ μ ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      ¬ q ^ (μ + 1) ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} by
    obtain ⟨P_K, hdeg_K, h1, hdvd, hndvd⟩ := hK
    refine ⟨fun i => (P_K i).map e.symm.toRingHom,
      fun i => (totalDegree_map_ringEquiv e.symm (P_K i)).le.trans (hdeg_K i), ?_⟩
    dsimp only
    rw [← common_zeros_congr_ringEquiv e.symm P_K, hcard]
    exact ⟨h1, hdvd, hndvd⟩
  rcases le_or_gt n S_d with hn_le | hn_gt
  · -- Case 1: `n ≤ ∑ i, d i`, so `μ = 0` and `#Z = 1`.
    have hμ0 : μ = 0 := by
      dsimp only [μ]
      rw [Nat.sub_eq_zero_of_le hn_le, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    obtain ⟨P_K, hdeg_K, hzero_K⟩ := exists_unique_common_zero_of_le_sum p f hf r n d hn_le
    have hncard1 : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} = 1 := by
      rw [show ({x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} : Set _) = {0} by
        ext x; simp [hzero_K], Set.ncard_singleton]
    refine ⟨P_K, hdeg_K, ?_⟩
    rw [hncard1, hμ0]
    refine ⟨le_rfl, by simp, fun hdvd1 => ?_⟩
    rw [zero_add, pow_one] at hdvd1
    have := Nat.le_of_dvd zero_lt_one hdvd1
    omega
  · -- `S_d < n`: split on `D = 1` vs `2 ≤ D`.
    by_cases hD1 : D = 1
    · -- Case 2: `D = 1`, so every `d i = 1`, `S_d = r < n`, `μ = n - r`, and `P i = X i`.
      have hd_eq1 : ∀ i : Fin r, d i = 1 := fun i =>
        le_antisymm ((Finset.le_sup (f := d) (mem_univ i)).trans hD1.le) (hd i)
      have hSd_eq : S_d = r := by
        dsimp only [S_d]
        rw [Finset.sum_congr rfl fun i _ => hd_eq1 i, sum_const, card_fin, smul_eq_mul, mul_one]
      have hμ_eq : μ = n - r := by
        dsimp only [μ]
        rw [hSd_eq, hD1]
        omega
      have hrn : r + (n - r) = n := by omega
      let P_K : Fin r → MvPolynomial (Fin n) K :=
        fun i => MvPolynomial.rename (finCongr hrn)
          (MvPolynomial.rename (Fin.castAdd (n - r)) (X i))
      have hdeg_K : ∀ i : Fin r, (P_K i).totalDegree ≤ d i := fun i => by
        rw [hd_eq1 i]
        exact (MvPolynomial.totalDegree_rename_le _ _).trans
          ((MvPolynomial.totalDegree_rename_le _ _).trans (MvPolynomial.totalDegree_X i).le)
      have hncard_eq : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} =
          q ^ (n - r) := by
        rw [ncard_common_zeros_rename_equiv (finCongr hrn),
          ncard_common_zeros_castAdd (fun i : Fin r => (X i : MvPolynomial (Fin r) K)), hcard_K]
        have h1 : Set.ncard {y : Fin r → K | ∀ i : Fin r, eval y (X i) = 0} = 1 := by
          rw [show ({y : Fin r → K | ∀ i : Fin r, eval y (X i) = 0} : Set _) = {0} by
            ext y; simp [funext_iff], Set.ncard_singleton]
        rw [h1, mul_one]
      refine ⟨P_K, hdeg_K, ?_⟩
      rw [hncard_eq, hμ_eq]
      refine ⟨Nat.one_le_pow _ _ (by omega), dvd_rfl, fun hdvd1 => ?_⟩
      have hle := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < q)).mp hdvd1
      omega
    · -- Case 3: `2 ≤ D` and `S_d < n`.
      have hD2 : 2 ≤ D := by omega
      obtain ⟨i_max, _, hi_max⟩ :=
        Finset.exists_mem_eq_sup univ ⟨⟨0, hr⟩, mem_univ _⟩ d
      have hdi_max : d i_max = D := hi_max.symm
      let d_other : Fin r → ℕ := fun i => if i = i_max then 0 else d i
      set S_other := ∑ i : Fin r, d_other i
      have hS_split : S_other + D = S_d := by
        have h1 := (Finset.add_sum_erase univ d (mem_univ i_max)).symm
        have h2 := (Finset.add_sum_erase univ d_other (mem_univ i_max)).symm
        have heq_er : ∑ x ∈ univ.erase i_max, d_other x = ∑ x ∈ univ.erase i_max, d x :=
          Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
        have h0_max : d_other i_max = 0 := ite_eq_left rfl
        change S_d = _ at h1
        change S_other = _ at h2
        omega
      set m := n - S_other
      have hm_eq : S_other + m = n := by omega
      have hm_ge : D + 1 ≤ m := by omega
      have hμ_eq : μ = (m - 1) / D := by
        dsimp only [μ]
        rw [show n - S_d + D - 1 = m - 1 by omega]
      have hμ_ge1 : 1 ≤ μ := by
        rw [hμ_eq]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by omega)
      -- Construct `G_m : MvPolynomial (Fin m) K` of degree `≤ D` with exact `q`-adic valuation `μ`.
      have hGm_exists : ∃ G_m : MvPolynomial (Fin m) K,
          G_m.totalDegree ≤ D ∧
          1 ≤ Set.ncard {z : Fin m → K | eval z G_m = 0} ∧
          q ^ μ ∣ Set.ncard {z : Fin m → K | eval z G_m = 0} ∧
          ¬ q ^ (μ + 1) ∣ Set.ncard {z : Fin m → K | eval z G_m = 0} := by
        have hdiv_mod := Nat.div_add_mod (m - 1) D
        rw [← hμ_eq, mul_comm D μ] at hdiv_mod
        have hmod_lt : (m - 1) % D < D := Nat.mod_lt _ (by omega)
        set ρ := (m - 1) % D + 1
        have hρ_range : 1 ≤ ρ ∧ ρ ≤ D := by omega
        have hm_decomp : μ * D + ρ = m := by omega
        by_cases hρ1 : ρ = 1
        · -- Subcase 3a: `ρ = 1`, `L = List.replicate μ D` + 1 free variable.
          let L := List.replicate μ D
          have hL_ne : L ≠ [] := fun h => by
            have := congrArg List.length h
            simp [L] at this
            omega
          have hL_len : L.length = μ := List.length_replicate
          have hL_sum : L.sum = μ * D := List.sum_replicate_nat
          have hL_S : L.length + 1 ≤ L.sum := by
            rw [hL_len, hL_sum]
            have : 2 * μ ≤ μ * D := by nlinarith
            omega
          obtain ⟨G, hG_deg, hG_pos, hG_dvd, hG_ndvd⟩ :=
            exists_normSum_exact_q_dvd_galoisField p f hf L hL_ne
              (fun s hs => by rw [List.eq_of_mem_replicate hs]; exact hD2)
              (fun s hs => by rw [List.eq_of_mem_replicate hs]) hL_S
          rw [hL_len] at hG_dvd hG_ndvd
          have hm_len : L.sum + 1 = m := by
            rw [hL_sum]
            omega
          let G_m : MvPolynomial (Fin m) K :=
            MvPolynomial.rename (finCongr hm_len) (MvPolynomial.rename (Fin.castAdd 1) G)
          have hGm_deg : G_m.totalDegree ≤ D :=
            (MvPolynomial.totalDegree_rename_le _ _).trans
              ((MvPolynomial.totalDegree_rename_le _ _).trans hG_deg)
          have hGm_ncard : Set.ncard {z : Fin m → K | eval z G_m = 0} =
              q * Set.ncard {y : Fin L.sum → K | eval y G = 0} := by
            have h1 := ncard_common_zeros_rename_equiv (finCongr hm_len)
              (fun _ : Fin 1 => MvPolynomial.rename (Fin.castAdd 1) G)
            have h2 := ncard_common_zeros_castAdd (k := 1) (fun _ : Fin 1 => G)
            simp only [Fin.forall_fin_one, pow_one] at h1 h2
            rw [h1, h2]
            exact congrArg (· * _) hcard_K
          refine ⟨G_m, hGm_deg, ?_⟩
          rw [hGm_ncard]
          refine ⟨le_trans (by simp) (Nat.mul_le_mul (by omega : 1 ≤ q) hG_pos), ?_, ?_⟩
          · conv_lhs => rw [show μ = 1 + (μ - 1) by omega, pow_add, pow_one]
            exact mul_dvd_mul_left q hG_dvd
          · intro hdvd1
            rw [pow_succ'] at hdvd1
            exact hG_ndvd ((Nat.mul_dvd_mul_iff_left (by omega : 0 < q)).mp hdvd1)
        · -- Subcase 3b: `2 ≤ ρ ≤ D`, `L = List.replicate μ D ++ [ρ]`.
          have hρ2 : 2 ≤ ρ := by omega
          let L := List.replicate μ D ++ [ρ]
          have hL_len : L.length = μ + 1 := by simp [L]
          have hL_sum : L.sum = m := by
            simp only [L, List.sum_append, List.sum_replicate_nat, List.sum_singleton]
            exact hm_decomp
          have hL_S : L.length + 1 ≤ L.sum := by
            rw [hL_len, hL_sum]
            have : 2 * μ ≤ μ * D := by nlinarith
            omega
          obtain ⟨G, hG_deg, hG_pos, hG_dvd, hG_ndvd⟩ :=
            exists_normSum_exact_q_dvd_galoisField p f hf L (by simp [L])
              (fun s hs => by
                rcases List.mem_append.mp hs with hrep | hsing
                · rw [List.eq_of_mem_replicate hrep]
                  exact hD2
                · rw [List.mem_singleton.mp hsing]
                  exact hρ2)
              (fun s hs => by
                rcases List.mem_append.mp hs with hrep | hsing
                · rw [List.eq_of_mem_replicate hrep]
                · rw [List.mem_singleton.mp hsing]
                  exact hρ_range.right)
              hL_S
          rw [hL_len, Nat.add_sub_cancel] at hG_dvd
          rw [hL_len] at hG_ndvd
          let G_m : MvPolynomial (Fin m) K := MvPolynomial.rename (finCongr hL_sum) G
          have hGm_ncard : Set.ncard {z : Fin m → K | eval z G_m = 0} =
              Set.ncard {y : Fin L.sum → K | eval y G = 0} := by
            simpa only [Fin.forall_fin_one] using
              ncard_common_zeros_rename_equiv (finCongr hL_sum) (fun _ : Fin 1 => G)
          refine ⟨G_m, (MvPolynomial.totalDegree_rename_le _ _).trans hG_deg, ?_⟩
          rw [hGm_ncard]
          exact ⟨hG_pos, hG_dvd, hG_ndvd⟩
      obtain ⟨G_m, hGm_deg, hGm_pos, hGm_dvd, hGm_ndvd⟩ := hGm_exists
      obtain ⟨P_other, hPo_deg, hPo_zero⟩ :=
        exists_unique_common_zero_of_le_sum p f hf r S_other d_other le_rfl
      -- Since `(P_other i_max).totalDegree ≤ 0` and `eval 0 (P_other i_max) = 0`, it vanishes!
      have hPo_max_zero : ∀ y : Fin S_other → K, eval y (P_other i_max) = 0 := by
        have hdeg0 : (P_other i_max).totalDegree = 0 := by
          have := hPo_deg i_max
          dsimp only [d_other] at this
          rw [ite_eq_left rfl] at this
          omega
        have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
        have hev0 : eval 0 (P_other i_max) = 0 := (hPo_zero 0).mpr rfl i_max
        rw [hC, eval_C] at hev0
        intro y
        rw [hC, eval_C, hev0]
      let Q_comb : Fin r → MvPolynomial (Fin (S_other + m)) K := fun i =>
        if i = i_max then MvPolynomial.rename (Fin.natAdd S_other) G_m
        else MvPolynomial.rename (Fin.castAdd m) (P_other i)
      let P_K : Fin r → MvPolynomial (Fin n) K :=
        fun i => MvPolynomial.rename (finCongr hm_eq) (Q_comb i)
      have hPK_deg : ∀ i : Fin r, (P_K i).totalDegree ≤ d i := fun i => by
        refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
        dsimp only [Q_comb]
        by_cases hi : i = i_max
        · rw [ite_eq_left hi, hi, hdi_max]
          exact (MvPolynomial.totalDegree_rename_le _ _).trans hGm_deg
        · rw [ite_eq_right hi]
          have h1 := (MvPolynomial.totalDegree_rename_le (Fin.castAdd m) (P_other i)).trans
            (hPo_deg i)
          dsimp only [d_other] at h1
          rwa [ite_eq_right hi] at h1
      have hPK_ncard : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} =
          Set.ncard {z : Fin m → K | eval z G_m = 0} := by
        rw [ncard_common_zeros_rename_equiv (finCongr hm_eq) Q_comb,
          ← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
          Set.ncard_coe_finset, Set.ncard_coe_finset]
        refine Finset.card_bij (fun x _ => x ∘ Fin.natAdd S_other) ?_ ?_ ?_
        · intro x hx
          have hx' := (mem_filter.mp hx).right i_max
          dsimp only [Q_comb] at hx'
          rw [ite_eq_left rfl, MvPolynomial.eval_rename] at hx'
          exact mem_filter.mpr ⟨mem_univ _, hx'⟩
        · intro x₁ hx₁ x₂ hx₂ h
          have hy_zero : ∀ x ∈ univ.filter (fun x : Fin (S_other + m) → K =>
              ∀ i : Fin r, eval x (Q_comb i) = 0), x ∘ Fin.castAdd m = 0 := fun x hx =>
            (hPo_zero _).mp fun i => by
              by_cases hi : i = i_max
              · rw [hi]
                exact hPo_max_zero _
              · have hxi := (mem_filter.mp hx).right i
                dsimp only [Q_comb] at hxi
                rwa [ite_eq_right hi, MvPolynomial.eval_rename] at hxi
          have hy₁ := hy_zero x₁ hx₁
          have hy₂ := hy_zero x₂ hx₂
          funext v
          exact Fin.addCases
            (fun j => (congrFun hy₁ j).trans (congrFun hy₂ j).symm)
            (fun j => congrFun h j) v
        · intro z hz
          refine ⟨Fin.addCases 0 z, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩,
            funext fun u => by simp⟩
          dsimp only [Q_comb]
          by_cases hi : i = i_max
          · rw [ite_eq_left hi, MvPolynomial.eval_rename,
              show Fin.addCases (0 : Fin S_other → K) z ∘ Fin.natAdd S_other = z from
                funext fun u => by simp]
            exact (mem_filter.mp hz).right
          · rw [ite_eq_right hi, MvPolynomial.eval_rename,
              show Fin.addCases (0 : Fin S_other → K) z ∘ Fin.castAdd m = 0 from
                funext fun u => by simp]
            exact (hPo_zero 0).mpr rfl i
      refine ⟨P_K, hPK_deg, ?_⟩
      rw [hPK_ncard]
      exact ⟨hGm_pos, hGm_dvd, hGm_ndvd⟩

section MorenoMorenoExtremalAndKLP

private theorem pWeightDegree_finset_sum_le {ι σ R : Type*} [CommRing R] (p B : ℕ)
    (s : Finset ι) (g : ι → MvPolynomial σ R) (hg : ∀ i ∈ s, pWeightDegree p (g i) ≤ B) :
    pWeightDegree p (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pWeightDegree]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (pWeightDegree_add_le p _ _).trans
      (Nat.max_le.mpr ⟨hg a (mem_insert_self a s), ih fun i hi => hg i (mem_insert_of_mem hi)⟩)

private theorem pWeightDegree_C_eq_zero {σ R : Type*} [CommSemiring R] (p : ℕ) (c : R) :
    pWeightDegree p (C c : MvPolynomial σ R) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [pWeightDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  by_cases hm0 : 0 = m
  · subst hm0; simp [frobeniusPWeight]
  · rw [ite_eq_right (Ne.symm hm0)] at hm; exact absurd rfl hm

private theorem pWeightDegree_pow_le {σ R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime)
    (P : MvPolynomial σ R) :
    ∀ k : ℕ, pWeightDegree p (P ^ k) ≤ k * pWeightDegree p P
  | 0 => by
    rw [pow_zero, zero_mul, ← C_1, pWeightDegree_C_eq_zero]
  | k + 1 => by
    rw [pow_succ', add_mul, one_mul, add_comm (k * pWeightDegree p P)]
    exact (pWeightDegree_mul_le hp.two_le P (P ^ k)).trans
      (Nat.add_le_add_left (pWeightDegree_pow_le hp P k) _)

private theorem pWeightDegree_finset_prod_le {ι σ R : Type*} [CommSemiring R] {p : ℕ}
    (hp : p.Prime) (s : Finset ι) (g : ι → MvPolynomial σ R) (b : ι → ℕ)
    (hb : ∀ i ∈ s, pWeightDegree p (g i) ≤ b i) :
    pWeightDegree p (∏ i ∈ s, g i) ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty, ← C_1, pWeightDegree_C_eq_zero]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (pWeightDegree_mul_le hp.two_le _ _).trans
      (Nat.add_le_add (hb a (mem_insert_self a s)) (ih fun i hi => hb i (mem_insert_of_mem hi)))

/-- **Unit-exact optimality of Moreno–Moreno's theorem (1995):** for every finite field `F` of
cardinality `p ^ f`, every `n : ℕ`, every `r ≥ 1`, and every positive `p`-weight tuple
`w : Fin r → ℕ`, there exists a system `P` with `pWeightDegree p (P i) ≤ w i`, nonempty zero set,
and exact `p`-adic valuation `μ = (f * (n - ∑ i, w i) + W - 1) / W` (`p ^ μ ∣ #Z` and
`¬ p ^ (μ + 1) ∣ #Z`). In particular, `p ^ μ` cannot be strengthened to `q ^ ⌈(n - ∑ w i) / W⌉`
over any non-prime finite field `F` (`f ≥ 2`). -/
theorem exists_common_zeros_exact_morenoMoreno_valuation (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f)
    (n r : ℕ) (hr : 1 ≤ r) (w : Fin r → ℕ) (hw : ∀ i : Fin r, 1 ≤ w i) :
    let W := univ.sup w
    let μ := (f * (n - ∑ i : Fin r, w i) + W - 1) / W
    ∃ P : Fin r → MvPolynomial (Fin n) F,
      (∀ i : Fin r, pWeightDegree p (P i) ≤ w i) ∧
      1 ≤ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      p ^ μ ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} ∧
      ¬ p ^ (μ + 1) ∣ Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  dsimp only
  have hp : p.Prime := Fact.out
  have hf : 1 ≤ f := by
    have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    by_contra hf0
    have : f = 0 := by omega
    rw [this, pow_zero] at hcard; omega
  have hf_ne : f ≠ 0 := by omega
  have : CharP F p := charP_of_card_eq_prime_pow F hcard
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv
  have : CharP K p := by
    refine ⟨fun m => ?_⟩
    rw [← map_natCast e, map_eq_zero_iff e e.injective, CharP.cast_eq_zero_iff F p m]
  have hcard_K : Fintype.card K = p ^ f := (Fintype.card_congr e.toEquiv).symm.trans hcard
  set W := univ.sup w
  set μ := (f * (n - ∑ i : Fin r, w i) + W - 1) / W
  suffices hK : ∃ P_K : Fin r → MvPolynomial (Fin n) K,
      (∀ i : Fin r, pWeightDegree p (P_K i) ≤ w i) ∧
      1 ≤ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      p ^ μ ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} ∧
      ¬ p ^ (μ + 1) ∣ Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} by
    obtain ⟨P_K, hw_K, h1, hdvd, hndvd⟩ := hK
    refine ⟨fun i => (P_K i).map e.symm.toRingHom,
      fun i => (pWeightDegree_map_ringEquiv e.symm p (P_K i)).le.trans (hw_K i), ?_⟩
    dsimp only
    rw [← common_zeros_congr_ringEquiv e.symm P_K]
    exact ⟨h1, hdvd, hndvd⟩
  -- Fix a `ZMod p`-basis `b` of `K = GaloisField p f`.
  let b : Module.Basis (Fin f) (ZMod p) K :=
    (Module.finBasis (ZMod p) K).reindex (finCongr (GaloisField.finrank p hf_ne))
  -- Build `p`-linearized coordinate polynomials via bijectivity of `ev`.
  let ev (c : Fin f → K) : Fin f → K := fun m => ∑ ℓ : Fin f, c ℓ * (b m) ^ (p ^ ℓ.val)
  have hev_lin : ∀ (c : Fin f → K) (x : K),
      (∑ ℓ : Fin f, c ℓ * x ^ (p ^ ℓ.val)) =
        ∑ m : Fin f, algebraMap (ZMod p) K (b.repr x m) * ev c m := by
    intro c x
    conv_lhs => rw [← b.sum_repr x]
    have hpow_sum : ∀ ℓ : Fin f,
        (∑ m : Fin f, b.repr x m • b m) ^ (p ^ ℓ.val) =
          ∑ m : Fin f, algebraMap (ZMod p) K (b.repr x m) * (b m) ^ (p ^ ℓ.val) := by
      intro ℓ
      have hrec : ∀ s : Finset (Fin f),
          (∑ m ∈ s, b.repr x m • b m) ^ (p ^ ℓ.val) =
            ∑ m ∈ s, algebraMap (ZMod p) K (b.repr x m) * (b m) ^ (p ^ ℓ.val) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rw [sum_empty, sum_empty, zero_pow (pow_ne_zero _ hp.ne_zero)]
        | @insert m s hm ih =>
          rw [sum_insert hm, sum_insert hm, add_pow_char_pow, ih, Algebra.smul_def, mul_pow,
            ← map_pow, ZMod.pow_card_pow]
      exact hrec univ
    simp_rw [hpow_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [ev]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have hev_bij : Function.Bijective ev := by
    refine Finite.injective_iff_bijective.mp fun c₁ c₂ h => ?_
    let d_c : Fin f → K := fun ℓ => c₁ ℓ - c₂ ℓ
    have hd_all : ∀ x : K, (∑ ℓ : Fin f, d_c ℓ * x ^ (p ^ ℓ.val)) = 0 := by
      intro x
      have h1 := hev_lin c₁ x
      have h2 := hev_lin c₂ x
      rw [h] at h1
      have hsub : (∑ ℓ : Fin f, c₁ ℓ * x ^ (p ^ ℓ.val)) -
          (∑ ℓ : Fin f, c₂ ℓ * x ^ (p ^ ℓ.val)) = 0 := sub_eq_zero.mpr (h1.trans h2.symm)
      rw [← Finset.sum_sub_distrib] at hsub
      simpa only [d_c, sub_mul] using hsub
    let g : Polynomial K := ∑ ℓ : Fin f, Polynomial.C (d_c ℓ) * Polynomial.X ^ (p ^ ℓ.val)
    have hg0 : g = 0 := by
      by_contra hg_ne
      have hdeg_le : g.natDegree ≤ p ^ (f - 1) := by
        refine Polynomial.natDegree_sum_le_of_forall_le univ _ fun ℓ _ => ?_
        refine Polynomial.natDegree_C_mul_X_pow_le (d_c ℓ) (p ^ ℓ.val) |>.trans ?_
        exact Nat.pow_le_pow_right hp.pos (by omega : ℓ.val ≤ f - 1)
      have hdeg_lt : g.natDegree < Fintype.card K := by
        rw [hcard_K]
        exact hdeg_le.trans_lt (Nat.pow_lt_pow_right hp.one_lt (by omega : f - 1 < f))
      have hall_roots : (univ.filter fun x : K => g.eval x = 0) = univ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, iff_true]
        dsimp only [g]
        rw [Polynomial.eval_finsetSum]
        have hpt : (∑ ℓ : Fin f, (Polynomial.C (d_c ℓ) * Polynomial.X ^ p ^ ℓ.val).eval x) =
            ∑ ℓ : Fin f, d_c ℓ * x ^ p ^ ℓ.val :=
          Finset.sum_congr rfl fun ℓ _ => by simp
        rw [hpt]
        exact hd_all x
      have hcard_le := Polynomial.card_filter_eval_eq_zero_le hg_ne univ
      rw [hall_roots, card_univ] at hcard_le
      omega
    funext ℓ
    have hcoeff : g.coeff (p ^ ℓ.val) = d_c ℓ := by
      dsimp only [g]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ℓ]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro ℓ' _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hp_ne : p ^ ℓ.val ≠ p ^ ℓ'.val := fun hp_eq =>
          hne (Fin.ext (Nat.pow_right_injective hp.two_le hp_eq)).symm
        rw [ite_eq_right hp_ne, mul_zero]
      · intro hnot; exact absurd (mem_univ ℓ) hnot
    rw [hg0, Polynomial.coeff_zero] at hcoeff
    exact sub_eq_zero.mp hcoeff.symm
  -- Choose `c_coord j` realizing `x ↦ algebraMap (ZMod p) K (b.repr x j)`.
  have hcoord : ∀ j : Fin f, ∃ c : Fin f → K,
      ∀ x : K, (∑ ℓ : Fin f, c ℓ * x ^ (p ^ ℓ.val)) = algebraMap (ZMod p) K (b.repr x j) := by
    intro j
    obtain ⟨c, hc⟩ := hev_bij.surjective (fun m => if m = j then 1 else 0)
    refine ⟨c, fun x => ?_⟩
    rw [hev_lin c x, hc]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  choose c_coord hc_coord using hcoord
  let LPoly (v : Fin n) (j : Fin f) : MvPolynomial (Fin n) K :=
    ∑ ℓ : Fin f, C (c_coord j ℓ) * (X v) ^ (p ^ ℓ.val)
  have hL_wt : ∀ (v : Fin n) (j : Fin f), pWeightDegree p (LPoly v j) ≤ 1 := fun v j => by
    refine pWeightDegree_finset_sum_le p 1 univ _ fun ℓ _ => ?_
    refine (pWeightDegree_mul_le hp.two_le _ _).trans ?_
    rw [pWeightDegree_C_eq_zero, zero_add, pWeightDegree_X_pow_prime_pow hp.two_le v ℓ.val]
  have hL_eval : ∀ (x : Fin n → K) (v : Fin n) (j : Fin f),
      eval x (LPoly v j) = algebraMap (ZMod p) K (b.repr (x v) j) := fun x v j => by
    simp only [LPoly, map_sum, map_mul, eval_C, map_pow, eval_X]
    exact hc_coord j (x v)
  -- Apply Katz's exact extremal over `ZMod p` on `r * f` equations in `n * f` variables.
  let d' : Fin (r * f) → ℕ := fun ik => w (finProdFinEquiv.symm ik).fst
  have hd'_ge1 : ∀ ik : Fin (r * f), 1 ≤ d' ik := fun ik => hw _
  have hrf_ge1 : 1 ≤ r * f := Nat.mul_le_mul hr hf
  obtain ⟨Q, hQ_deg, hQ_pos, hQ_dvd, hQ_ndvd⟩ :=
    exists_common_zeros_exact_katz_valuation (ZMod p) (n * f) (r * f) hrf_ge1 d' hd'_ge1
  have hsup_eq : univ.sup d' = W := by
    apply le_antisymm
    · refine Finset.sup_le fun ik _ => ?_
      exact Finset.le_sup (f := w) (mem_univ (finProdFinEquiv.symm ik).fst)
    · refine Finset.sup_le fun i _ => ?_
      let ik := finProdFinEquiv (i, ⟨0, hf⟩)
      have h1 : w i = d' ik := by
        dsimp only [d', ik]; rw [Equiv.symm_apply_apply]
      rw [h1]
      exact Finset.le_sup (f := d') (mem_univ ik)
  have hsum_eq : ∑ ik : Fin (r * f), d' ik = f * ∑ i : Fin r, w i := by
    dsimp only [d']
    have h2 : (∑ ik : Fin (r * f), w (finProdFinEquiv.symm ik).fst) =
        ∑ p_ik : Fin r × Fin f, w p_ik.fst :=
      Equiv.sum_comp finProdFinEquiv.symm (fun p_ik : Fin r × Fin f => w p_ik.fst)
    rw [h2, Fintype.sum_prod_type]
    simp only [sum_const, card_fin, smul_eq_mul]
    rw [← Finset.mul_sum]
  have hμ_match : (n * f - ∑ ik : Fin (r * f), d' ik + univ.sup d' - 1) / univ.sup d' = μ := by
    rw [hsup_eq, hsum_eq, mul_comm n f, ← Nat.mul_sub_left_distrib]
  rw [ZMod.card p, hμ_match] at hQ_dvd hQ_ndvd
  -- Substitute `LPoly` into each `Q ik` and pack blocks of `f` equations via basis `b`.
  let g_sub (vj : Fin (n * f)) : MvPolynomial (Fin n) K :=
    LPoly (finProdFinEquiv.symm vj).fst (finProdFinEquiv.symm vj).snd
  let substQ (ik : Fin (r * f)) : MvPolynomial (Fin n) K :=
    ∑ m ∈ (Q ik).support,
      C (algebraMap (ZMod p) K ((Q ik).coeff m)) *
        ∏ vj ∈ m.support, (g_sub vj) ^ (m vj)
  have hsubst_wt : ∀ ik : Fin (r * f), pWeightDegree p (substQ ik) ≤ d' ik := fun ik => by
    refine pWeightDegree_finset_sum_le p (d' ik) (Q ik).support _ fun m hm => ?_
    refine (pWeightDegree_mul_le hp.two_le _ _).trans ?_
    rw [pWeightDegree_C_eq_zero, zero_add]
    have hprod_le : pWeightDegree p (∏ vj ∈ m.support, (g_sub vj) ^ (m vj)) ≤
        ∑ vj ∈ m.support, m vj := by
      refine pWeightDegree_finset_prod_le hp m.support _ (fun vj => m vj) fun vj _ => ?_
      refine (pWeightDegree_pow_le hp (g_sub vj) (m vj)).trans ?_
      have h1 := hL_wt (finProdFinEquiv.symm vj).fst (finProdFinEquiv.symm vj).snd
      exact (Nat.mul_le_mul_left (m vj) h1).trans (Nat.mul_one _).le
    exact hprod_le.trans ((MvPolynomial.le_totalDegree hm).trans (hQ_deg ik))
  let yMap (x : Fin n → K) : Fin (n * f) → ZMod p :=
    fun vj => b.repr (x (finProdFinEquiv.symm vj).fst) (finProdFinEquiv.symm vj).snd
  have hsubst_eval : ∀ (x : Fin n → K) (ik : Fin (r * f)),
      eval x (substQ ik) = algebraMap (ZMod p) K (eval (yMap x) (Q ik)) := fun x ik => by
    dsimp only [substQ]
    rw [map_sum]
    conv_rhs => rw [(Q ik).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, eval_C, map_prod, MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun vj _ => ?_
    rw [map_pow, map_pow]
    congr 1
    exact hL_eval x (finProdFinEquiv.symm vj).fst (finProdFinEquiv.symm vj).snd
  let P_K (i : Fin r) : MvPolynomial (Fin n) K :=
    ∑ k : Fin f, C (b k) * substQ (finProdFinEquiv (i, k))
  have hPK_wt : ∀ i : Fin r, pWeightDegree p (P_K i) ≤ w i := fun i => by
    refine pWeightDegree_finset_sum_le p (w i) univ _ fun k _ => ?_
    refine (pWeightDegree_mul_le hp.two_le _ _).trans ?_
    rw [pWeightDegree_C_eq_zero, zero_add]
    have h1 := hsubst_wt (finProdFinEquiv (i, k))
    dsimp only [d'] at h1
    rwa [Equiv.symm_apply_apply] at h1
  have hPK_ncard : Set.ncard {x : Fin n → K | ∀ i : Fin r, eval x (P_K i) = 0} =
      Set.ncard {y : Fin (n * f) → ZMod p | ∀ ik : Fin (r * f), eval y (Q ik) = 0} := by
    rw [← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
    have heval_PK : ∀ (x : Fin n → K) (i : Fin r),
        eval x (P_K i) = 0 ↔ ∀ k : Fin f, eval (yMap x) (Q (finProdFinEquiv (i, k))) = 0 := by
      intro x i
      have hsum_eq_b : eval x (P_K i) =
          ∑ k : Fin f, eval (yMap x) (Q (finProdFinEquiv (i, k))) • b k := by
        dsimp only [P_K]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, eval_C, hsubst_eval, Algebra.smul_def, mul_comm]
      rw [hsum_eq_b]
      constructor
      · intro h0 k
        have hrp := congrArg (fun u => b.repr u k) h0
        simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply] using hrp
      · intro hall
        exact Finset.sum_eq_zero fun k _ => by rw [hall k, zero_smul]
    refine Finset.card_bij (fun x _ => yMap x) ?_ ?_ ?_
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _, fun ik => ?_⟩
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective ik
      exact (heval_PK x i).mp ((mem_filter.mp hx).right i) k
    · intro x₁ _ x₂ _ h
      funext v
      apply b.repr.injective
      ext j
      have hval := congrFun h (finProdFinEquiv (v, j))
      dsimp only [yMap] at hval
      rwa [Equiv.symm_apply_apply] at hval
    · intro y hy
      let x : Fin n → K := fun v => b.equivFun.symm (fun j => y (finProdFinEquiv (v, j)))
      have hy_eq : yMap x = y := funext fun vj => by
        dsimp only [yMap, x]
        change b.equivFun (b.equivFun.symm _) _ = _
        rw [LinearEquiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      refine ⟨x, mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩, hy_eq⟩
      rw [heval_PK, hy_eq]
      exact fun k => (mem_filter.mp hy).right (finProdFinEquiv (i, k))
  refine ⟨P_K, hPK_wt, ?_⟩
  rw [hPK_ncard]
  exact ⟨hQ_pos, hQ_dvd, hQ_ndvd⟩

/-- **Bidirectional strict separation (Moreno–Moreno strictly beats Ax–Katz):** for every finite
field `F` (`|F| = p ^ f`), every `n ≥ 2`, and every `a` with `n ≤ p ^ a`, the Frobenius diagonal
polynomial `∑ v, X v ^ (p ^ a)` has `totalDegree = p ^ a` (so Ax–Katz yields the trivial exponent
`0`) and `pWeightDegree = 1`, while its zero set has exact cardinality `|F| ^ (n - 1)` (matching
Moreno–Moreno's divisibility `p ^ (f * (n - 1)) ∣ #Z`). -/
theorem exists_frobenius_morenoMoreno_beats_katz (F : Type u) [Field F] [Fintype F]
    {p f n a : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hn : 2 ≤ n) (ha : n ≤ p ^ a) :
    ∃ P : MvPolynomial (Fin n) F,
      P.totalDegree = p ^ a ∧
      pWeightDegree p P = 1 ∧
      (n + P.totalDegree - 1) / P.totalDegree - 1 = 0 ∧
      Set.ncard {x : Fin n → F | eval x P = 0} = Fintype.card F ^ (n - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_card_eq_prime_pow F hcard
  let P : MvPolynomial (Fin n) F := ∑ v : Fin n, (X v : MvPolynomial (Fin n) F) ^ (p ^ a)
  let v₀ : Fin n := ⟨0, by omega⟩
  let m₀ : Fin n →₀ ℕ := Finsupp.single v₀ (p ^ a)
  have hm₀_mem : m₀ ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    have hcoeff : P.coeff m₀ = 1 := by
      dsimp only [P]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single v₀]
      · simp [m₀, MvPolynomial.X_pow_eq_monomial]
      · intro v _ hv
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        refine ite_eq_right fun h_eq => hv ?_
        have hval := Finsupp.ext_iff.mp h_eq v
        dsimp only [m₀] at hval
        rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right hv] at hval
        omega
      · intro hnot; exact absurd (mem_univ v₀) hnot
    rw [hcoeff]
    exact one_ne_zero
  have hdeg : P.totalDegree = p ^ a := by
    apply le_antisymm
    · refine MvPolynomial.totalDegree_finsetSum_le fun v _ => ?_
      rw [MvPolynomial.totalDegree_X_pow]
    · have h1 := MvPolynomial.le_totalDegree hm₀_mem
      simpa [m₀] using h1
  have hwt : pWeightDegree p P = 1 := by
    apply le_antisymm
    · refine pWeightDegree_finset_sum_le p 1 univ _ fun v _ => ?_
      rw [pWeightDegree_X_pow_prime_pow hp.two_le v a]
    · have h1 : frobeniusPWeight p m₀ ≤ pWeightDegree p P :=
        Finset.le_sup (f := frobeniusPWeight p) hm₀_mem
      have hm₀_wt : frobeniusPWeight p m₀ = 1 := by
        dsimp only [frobeniusPWeight, m₀]
        rw [Finsupp.sum_single_index (by simp)]
        change digitSum p (p ^ a) = 1
        have h1' := digitSum_mul_pow hp.two_le 1 a
        rw [one_mul] at h1'
        rw [h1', digitSum_of_lt hp.two_le hp.one_lt]
      rwa [hm₀_wt] at h1
  have hkatz0 : (n + P.totalDegree - 1) / P.totalDegree - 1 = 0 := by
    rw [hdeg]
    have hle1 : (n + p ^ a - 1) / p ^ a ≤ 1 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < p ^ a)).mpr (by omega)
    omega
  -- `x ↦ x ^ (p ^ a)` is injective (hence bijective) on `F`.
  have hbij_pow : Function.Bijective (fun c : F => c ^ (p ^ a)) := by
    refine Finite.injective_iff_bijective.mp fun c₁ c₂ hc => ?_
    have hdiff : (c₁ + (-c₂)) ^ (p ^ a) = 0 := by
      rw [add_pow_char_pow]
      have hneg : (-c₂) ^ (p ^ a) = -(c₂ ^ (p ^ a)) := by
        have h0 : (c₂ + (-c₂)) ^ (p ^ a) = c₂ ^ (p ^ a) + (-c₂) ^ (p ^ a) :=
          add_pow_char_pow c₂ (-c₂) p a
        rw [add_neg_cancel, zero_pow (by omega : p ^ a ≠ 0)] at h0
        exact eq_neg_of_add_eq_zero_right h0.symm
      rw [hneg, hc, add_neg_cancel]
    rw [← sub_eq_add_neg] at hdiff
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by omega : p ^ a ≠ 0)).mp hdiff)
  let epow := Equiv.ofBijective _ hbij_pow
  have hncard : Set.ncard {x : Fin n → F | eval x P = 0} = Fintype.card F ^ (n - 1) := by
    let sZ := univ.filter fun x : Fin n → F => eval x P = 0
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
    let n' := n - 1
    have hn_eq : n' + 1 = n := by omega
    have hbij : sZ.card = (univ : Finset (Fin n' → F)).card := by
      refine Finset.card_bij
        (fun x _ j => x ⟨j.val + 1, by omega⟩) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        have he₁ := (mem_filter.mp hx₁).right
        have he₂ := (mem_filter.mp hx₂).right
        dsimp only [P] at he₁ he₂
        simp only [map_sum, map_pow, eval_X] at he₁ he₂
        rw [← Finset.add_sum_erase _ _ (mem_univ v₀)] at he₁ he₂
        have hrest : ∑ x ∈ univ.erase v₀, x₁ x ^ p ^ a = ∑ x ∈ univ.erase v₀, x₂ x ^ p ^ a := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv0 : v.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv) (Fin.ext h0)
          have hj := congrFun h ⟨v.val - 1, by omega⟩
          dsimp only at hj
          have hidx : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := by ext; dsimp; omega
          rw [hidx] at hj
          rw [hj]
        rw [hrest] at he₁
        have hp_eq0 : x₁ v₀ ^ p ^ a = x₂ v₀ ^ p ^ a := by linear_combination he₁ - he₂
        have hx0 := hbij_pow.injective hp_eq0
        funext v
        by_cases hv0 : v.val = 0
        · have hveq : v = v₀ := Fin.ext hv0
          rwa [hveq]
        · have hj := congrFun h ⟨v.val - 1, by omega⟩
          simpa [show v.val - 1 + 1 = v.val by omega] using hj
      · intro y _
        let s_y : F := ∑ j : Fin n', (y j) ^ (p ^ a)
        let x : Fin n → F := fun v =>
          if hv0 : v.val = 0 then epow.symm (-s_y) else y ⟨v.val - 1, by omega⟩
        refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · dsimp only [P]
          simp only [map_sum, map_pow, eval_X]
          rw [← Finset.add_sum_erase _ _ (mem_univ v₀)]
          have hx0 : x v₀ ^ (p ^ a) = -s_y := by
            have : x v₀ = epow.symm (-s_y) := dite_eq_left rfl
            rw [this]
            exact epow.apply_symm_apply (-s_y)
          have hrest : ∑ v ∈ univ.erase v₀, x v ^ (p ^ a) = s_y := by
            dsimp only [s_y]
            refine Finset.sum_bij (fun v hv => ⟨v.val - 1, by
              have hv0 : v.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv) (Fin.ext h0)
              omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro v₁ hv₁ v₂ hv₂ h
              have h1 : v₁.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv₁) (Fin.ext h0)
              have h2 : v₂.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv₂) (Fin.ext h0)
              have hval := congrArg Fin.val h
              dsimp only at hval
              ext; omega
            · intro j _
              refine ⟨⟨j.val + 1, by omega⟩,
                mem_erase.mpr ⟨fun h0 => by have := congrArg Fin.val h0; dsimp [v₀] at this; omega,
                  mem_univ _⟩, ?_⟩
              ext; dsimp
            · intro v hv
              have hv0 : v.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hv) (Fin.ext h0)
              dsimp only [x]
              rw [dite_eq_right hv0]
          rw [hx0, hrest, neg_add_cancel]
        · funext j
          dsimp only [x]
          rw [dite_eq_right (by omega : ¬(j.val + 1 = 0))]
          exact congrArg y rfl
    rw [hbij, card_univ, Fintype.card_fun, Fintype.card_fin]
  exact ⟨P, hdeg, hwt, hkatz0, hncard⟩

/-- **Bidirectional strict separation (Ax–Katz strictly beats Moreno–Moreno over every extension
field `f ≥ 2`):** for every finite field `F` with `|F| = p ^ f` and `2 ≤ f`, there exists a
homogeneous quadratic norm form `P : MvPolynomial (Fin 3) F` with `totalDegree = 2` and
`pWeightDegree p P = 2` whose exact zero count is `p ^ f` (matching Ax–Katz's `v_p ≥ f`, strictly
exceeding Moreno–Moreno's `(f + 1) / 2 < f`). -/
theorem exists_norm_katz_beats_morenoMoreno (F : Type u) [Field F] [Fintype F]
    {p f : ℕ} [Fact p.Prime] (hcard : Fintype.card F = p ^ f) (hf : 2 ≤ f) :
    ∃ P : MvPolynomial (Fin 3) F,
      P.totalDegree = 2 ∧
      pWeightDegree p P = 2 ∧
      (f * (3 - 2) + 2 - 1) / 2 < f ∧
      Set.ncard {x : Fin 3 → F | eval x P = 0} = p ^ f := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_card_eq_prime_pow F hcard
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let K := GaloisField p f
  let : Fintype K := Fintype.ofFinite K
  let e : F ≃+* K := (GaloisField.algEquivGaloisFieldOfFintype p f hcard).toRingEquiv
  obtain ⟨N_2, hN2_deg, hN2_zero, _⟩ :=
    exists_normPoly_galoisField p f 2 (by omega) (by omega)
  let P_K : MvPolynomial (Fin 3) K := MvPolynomial.rename (Fin.castAdd 1) N_2
  let P : MvPolynomial (Fin 3) F := P_K.map e.symm.toRingHom
  have hdeg_le2 : P.totalDegree ≤ 2 :=
    (totalDegree_map_ringEquiv e.symm P_K).le.trans
      ((MvPolynomial.totalDegree_rename_le _ _).trans hN2_deg)
  have hncard : Set.ncard {x : Fin 3 → F | eval x P = 0} = p ^ f := by
    have hcongr := common_zeros_congr_ringEquiv e.symm (fun _ : Fin 1 => P_K)
    have hsF : {x : Fin 3 → F | ∀ _i : Fin 1, eval x P = 0} = {x : Fin 3 → F | eval x P = 0} := by
      ext x; simp
    have hsK : {y : Fin 3 → K | ∀ _i : Fin 1, eval y P_K = 0} =
        {y : Fin 3 → K | eval y P_K = 0} := by ext y; simp
    dsimp only [P] at hsF
    rw [hsF, hsK] at hcongr
    rw [← hcongr]
    let sZ := univ.filter fun y : Fin 3 → K => eval y P_K = 0
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
    have hbij : sZ.card = (univ : Finset K).card := by
      refine Finset.card_bij (fun y _ => y 2) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro y₁ hy₁ y₂ hy₂ h2
        have h0₁ := (mem_filter.mp hy₁).right
        have h0₂ := (mem_filter.mp hy₂).right
        dsimp only [P_K] at h0₁ h0₂
        rw [MvPolynomial.eval_rename, hN2_zero] at h0₁ h0₂
        funext v
        fin_cases v
        · exact (congrFun h0₁ 0).trans (congrFun h0₂ 0).symm
        · exact (congrFun h0₁ 1).trans (congrFun h0₂ 1).symm
        · exact h2
      · intro a _
        let y : Fin 3 → K := fun v => if v = 2 then a else 0
        refine ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [y]⟩
        dsimp only [P_K]
        rw [MvPolynomial.eval_rename, hN2_zero]
        funext j
        fin_cases j <;> simp [y]
    rw [hbij, card_univ, (Fintype.card_congr e.toEquiv).symm.trans hcard]
  have hwt_ge2 : 2 ≤ pWeightDegree p P := by
    by_contra hlt2
    have hle1 : pWeightDegree p P ≤ 1 := by omega
    have hdvd := prime_pow_dvd_ncard_common_zeros_of_pWeightDegree_le F hcard
      (n := 3) (r := 1) (W := 1) le_rfl (fun _ => P) (fun _ => 1) (fun _ => hle1) (fun _ => le_rfl)
    have hs : {x : Fin 3 → F | ∀ _i : Fin 1, eval x P = 0} = {x : Fin 3 → F | eval x P = 0} := by
      ext x; simp
    rw [hs, hncard] at hdvd
    simp only [sum_const, card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel, Nat.div_one] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hwt_le_deg : pWeightDegree p P ≤ P.totalDegree := pWeightDegree_le_totalDegree hp.two_le P
  exact ⟨P, by omega, by omega, by omega, hncard⟩

end MorenoMorenoExtremalAndKLP

end Cslib.FieldTheory.Finite
