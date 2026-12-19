/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes

/-!
# Systematic cyclic encoding by a feedback shift register

Words use increasing coefficient order. The register reads the message from its highest
coefficient down and uses the low coefficients of a monic generator `g` of degree `r` as taps.
After the whole message it holds the remainder of `-X ^ r * u(X)` modulo `g`: the feedback is
the incoming symbol minus the top cell. This is the circuit of [Roth2006, Figure 5.2] with the
state negated: there the register holds the remainder of `X ^ r * u(X)` and the `-1` multiplies
the sum of the incoming symbol and the top cell, and the output is the same. In characteristic
two both are the sum. The output `X ^ r * u(X) + (-X ^ r * u(X) %ₘ g)` puts the parity in the
low `r` coordinates and the message above it.

The output length may exceed `k + r`; the extra high coordinates are zero, which describes a
shortened code inside a fixed ambient length.

`Cslib.Code.BinaryCyclic.encode` is the systematic encoder for binary generators on packed
`BitVec` words, defined through the remainder of coded naturals; the register here works symbol
by symbol over any ring, and its remainder specification holds over any commutative ring.

## Main definitions

* `Cslib.Code.SystematicCyclic.encode`: parity from the register, followed by the message.

## Main results

* `Cslib.Code.SystematicCyclic.parity_eq_modByMonic`: the register holds the remainder of
  `-X ^ r * u(X)`.
* `Cslib.Code.SystematicCyclic.wordToPolyF_encode`: the output is that remainder plus
  `X ^ r * u(X)`.
* `Cslib.Code.SystematicCyclic.encode_mem_cyclicCodeOfGen`: every output is a multiple of `g`.
* `Cslib.Code.SystematicCyclic.encode_systematic`: the message is read back above the parity.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §5.3, pp. 153–154 (remaindering
  encoder and the circuit of Figure 5.2, whose state is the negative of the one used here).
-/

public section

namespace Cslib.Code.SystematicCyclic

open Polynomial BerlekampMasseyBCHForney

variable {F : Type*} {r k n : ℕ}

/-- Shift the register up one place and add the feedback times the generator taps. The feedback
is the incoming symbol minus the top cell, so the state is the negative of the one in
[Roth2006, Figure 5.2]; in characteristic two it is their sum. -/
private def step [Ring F] (taps state : Fin r → F) (a : F) : Fin r → F :=
  fun i =>
    let feedback := a - state ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
    (if h : 0 < i.val then state ⟨i.val - 1, by omega⟩ else 0) + feedback * taps i

/-- The final register, starting from zero and processing the highest coefficient first. -/
def parity [Ring F] (taps : Fin r → F) (m : Fin k → F) : Fin r → F :=
  (List.ofFn m).reverse.foldl (step taps) 0

/-- Place parity first, followed by the message and any high zero padding. For `n < k + r` the
word is truncated; every theorem assumes `k + r ≤ n`. -/
@[expose] def encode [Ring F] (n : ℕ) (taps : Fin r → F) (m : Fin k → F) : Fin n → F :=
  fun i => if h : i.val < r then parity taps m ⟨i.val, h⟩
    else if h' : i.val - r < k then m ⟨i.val - r, h'⟩ else 0

/-- The message starts immediately above the parity coordinates. -/
theorem encode_systematic [Ring F] (taps : Fin r → F) (m : Fin k → F)
    (fits : k + r ≤ n) (i : Fin k) : encode n taps m ⟨i.val + r, by omega⟩ = m i := by
  simp [encode]

/-- Shortening leaves all coordinates above the message zero. -/
theorem encode_zero_of_le [Ring F] (taps : Fin r → F) (m : Fin k → F)
    (i : Fin n) (hi : k + r ≤ i.val) : encode n taps m i = 0 := by
  rw [encode, dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem wordToPolyF_succ [Semiring F] (m : Fin (k + 1) → F) :
    wordToPolyF m = C (m 0) + wordToPolyF (fun i : Fin k => m i.succ) * X := by
  rw [wordToPolyF, Fin.sum_univ_succ, wordToPolyF, Finset.sum_mul]
  simp only [Fin.val_zero, monomial_zero_left, Fin.val_succ, monomial_mul_X]

section Remainder

variable [CommRing F] {g : F[X]}

/-- A polynomial of natural-number degree is nonzero, so its coefficient ring is nontrivial. -/
private theorem nontrivial_of_degree_eq (hd : g.degree = r) : Nontrivial F := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  rw [Subsingleton.elim g 0, degree_zero] at hd
  exact WithBot.bot_ne_coe hd

/-- A register step reduces the shifted state minus the new symbol at degree `r` modulo `g`. -/
private theorem step_eq_modByMonic (hg : g.Monic) (hd : g.degree = r) (state : Fin r → F) (a : F) :
    wordToPolyF (step (fun i : Fin r => g.coeff i) state a) =
      (wordToPolyF state * X - C a * X ^ r) %ₘ g := by
  have := nontrivial_of_degree_eq hd
  let p := wordToPolyF state * X - C a * X ^ r
  let next := step (fun i : Fin r => g.coeff i) state a
  have cancel : wordToPolyF next = p - C (p.coeff r) * g := by
    ext i
    rw [wordToPolyF_coeff, coeff_sub, coeff_C_mul]
    rcases lt_trichotomy i r with h | rfl | h
    · rw [dite_eq_left h]
      have hr : r = r - 1 + 1 := by omega
      have top : (wordToPolyF state * X).coeff r = state ⟨r - 1, by omega⟩ := by
        conv_lhs => arg 2; rw [hr]
        rw [coeff_mul_X, wordToPolyF_coeff, dite_eq_left (by omega)]
      simp only [p, coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right h.ne, mul_zero, sub_zero,
        top, ite_true, mul_one, next, step]
      cases i with
      | zero =>
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add, mul_coeff_zero, coeff_X_zero,
          mul_zero, zero_sub]
        ring
      | succ j =>
        simp only [lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, ↓reduceDIte,
          add_tsub_cancel_right, coeff_mul_X, wordToPolyF_coeff, show j < r by omega]
        ring
    · have lead : g.coeff i = 1 := natDegree_eq_of_degree_eq_some hd ▸ hg.coeff_natDegree
      rw [dite_eq_right (lt_irrefl _), lead, mul_one, sub_self]
    · have high : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt
        ((natDegree_eq_of_degree_eq_some hd).trans_lt h)
      rw [dite_eq_right h.not_gt, high, mul_zero, sub_zero]
      obtain _ | j := i
      · omega
      simp [p, coeff_mul_X, wordToPolyF_coeff, show ¬j < r by omega, h.ne']
  rw [← (modByMonic_eq_self_iff hg).mpr ((wordToPolyF_degree_lt _).trans_eq hd.symm)]
  apply modByMonic_eq_of_dvd_sub hg
  rw [cancel, sub_right_comm, sub_self, zero_sub]
  exact dvd_neg.mpr (dvd_mul_left _ _)

/-- The register computes minus the remainder of the message shifted past the parity
positions. -/
theorem parity_eq_modByMonic (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F) :
    wordToPolyF (parity (fun i : Fin r => g.coeff i) m) = -(wordToPolyF m * X ^ r) %ₘ g := by
  induction k with
  | zero => simp [parity, wordToPolyF]
  | succ k ih =>
    rw [parity, List.ofFn_succ, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, step_eq_modByMonic hg hd]
    let tail : Fin k → F := fun i => m i.succ
    rw [← parity, ih tail, wordToPolyF_succ m]
    apply modByMonic_eq_of_dvd_sub hg
    have : -(wordToPolyF tail * X ^ r) %ₘ g * X - C (m 0) * X ^ r -
        -((C (m 0) + wordToPolyF tail * X) * X ^ r) =
        (-(wordToPolyF tail * X ^ r) %ₘ g - -(wordToPolyF tail * X ^ r)) * X := by ring
    rw [this]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _

/-- The register encoder agrees with systematic polynomial encoding, including zero padding:
the output is `X ^ r * u(X)` plus the remainder of `-X ^ r * u(X)` modulo `g`. -/
theorem wordToPolyF_encode (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) :
    wordToPolyF (encode n (fun i : Fin r => g.coeff i) m) =
      wordToPolyF m * X ^ r + -(wordToPolyF m * X ^ r) %ₘ g := by
  rw [← parity_eq_modByMonic hg hd]
  ext i
  rw [wordToPolyF_coeff, coeff_add, coeff_mul_X_pow', wordToPolyF_coeff, wordToPolyF_coeff]
  by_cases hi : i < r
  · rw [dite_eq_left (show i < n by omega), ite_eq_right hi.not_ge, zero_add, dite_eq_left hi]
    rw [encode, dite_eq_left hi]
  rw [ite_eq_left (le_of_not_gt hi), dite_eq_right hi, add_zero]
  by_cases hin : i < n
  · rw [dite_eq_left hin]
    rw [encode, dite_eq_right hi]
  rw [dite_eq_right hin, dite_eq_right (by omega)]

end Remainder

/-- Every encoded word of sufficient length is divisible by its monic generator. -/
theorem encode_mem_cyclicCodeOfGen [Field F] {g : F[X]} (hg : g.Monic) (hd : g.degree = r)
    (m : Fin k → F) (fits : k + r ≤ n) :
    encode n (fun i : Fin r => g.coeff i) m ∈ cyclicCodeOfGen n g := by
  have h : g ∣ -(wordToPolyF m * X ^ r) %ₘ g - -(wordToPolyF m * X ^ r) := dvd_modByMonic_sub _ _
  rwa [mem_cyclicCodeOfGen_iff, wordToPolyF_encode hg hd m fits, add_comm, ← sub_neg_eq_add]

end Cslib.Code.SystematicCyclic
