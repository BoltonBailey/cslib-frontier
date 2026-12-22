/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Tactic.FinIndex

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

When `k + r ≤ n`, reading coefficients from highest to lowest gives a transmission order in which
the message appears unchanged between a zero prefix and the parity symbols. The layout
results are original consequences of the register definition.

## Main definitions

* `Cslib.Code.SystematicCyclic.encode`: parity from the register, followed by the message.
* `Cslib.Code.SystematicCyclic.encodeTransmission`: transmit the highest coefficient first.

## Main results

* `Cslib.Code.SystematicCyclic.foldl_step_eq_modByMonic`: the remainder held by the register
  after reading a list of any length from any starting state.
* `Cslib.Code.SystematicCyclic.parity_eq_modByMonic`: started from zero, the register holds the
  remainder of `-X ^ r * u(X)`.
* `Cslib.Code.SystematicCyclic.wordToPolyF_encode`: the output is that remainder plus
  `X ^ r * u(X)`.
* `Cslib.Code.SystematicCyclic.encode_mem_cyclicCodeOfGen`: every output is a multiple of `g`.
* `Cslib.Code.SystematicCyclic.encode_systematic`: the message is read back above the parity.
* `Cslib.Code.SystematicCyclic.ofFn_encodeTransmission`: one left-to-right pass over
  the message suffices to compute all trailing parity symbols.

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
@[expose] def step [Ring F] (taps state : Fin r → F) (a : F) : Fin r → F :=
  fun i =>
    let feedback := a - state ⟨r - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos⟩
    (if h : 0 < i.val then state ⟨i.val - 1, by omega⟩ else 0) + feedback * taps i

/-- The final register, starting from zero and processing the highest coefficient first. -/
def parity [Ring F] (taps : Fin r → F) (m : Fin k → F) : Fin r → F :=
  (List.ofFn m).reverse.foldl (step taps) 0

/-- Place parity first, followed by the message and any high zero padding. For `n < k + r` the
word is truncated. The full message fits if `k + r ≤ n`. -/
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

section Remainder

variable [CommRing F] {g : F[X]}

/-- A polynomial of natural-number degree is nonzero, so its coefficient ring is nontrivial. -/
private theorem nontrivial_of_degree_eq (hd : g.degree = r) : Nontrivial F :=
  not_subsingleton_iff_nontrivial.1 fun _ =>
    WithBot.bot_ne_coe (by rwa [Subsingleton.elim g 0, degree_zero] at hd)

/-- A register step reduces the shifted state minus the new symbol at degree `r` modulo `g`. -/
private theorem step_eq_modByMonic (hg : g.Monic) (hd : g.degree = r) (state : Fin r → F) (a : F) :
    wordToPolyF (step (fun i : Fin r => g.coeff i) state a) =
      (wordToPolyF state * X - C a * X ^ r) %ₘ g := by
  have := nontrivial_of_degree_eq hd
  let p := wordToPolyF state * X - C a * X ^ r
  have cancel :
      wordToPolyF (step (fun i : Fin r => g.coeff i) state a) = p - C (p.coeff r) * g := by
    ext i
    rw [wordToPolyF_coeff, coeff_sub, coeff_C_mul]
    rcases lt_trichotomy i r with h | rfl | h
    · have top : (wordToPolyF state * X).coeff r = state ⟨r - 1, by omega⟩ := by
        conv_lhs => arg 2; rw [show r = r - 1 + 1 by omega]
        rw [coeff_mul_X, wordToPolyF_coeff, dite_eq_left (by omega)]
      simp only [dite_eq_left h, p, coeff_sub, coeff_C_mul, coeff_X_pow, ite_eq_right h.ne,
        mul_zero, sub_zero, top, ite_true, mul_one, step]
      cases i with
      | zero =>
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add, mul_coeff_zero, coeff_X_zero,
          mul_zero, zero_sub]
        ring
      | succ j =>
        simp only [Nat.succ_pos, ↓reduceDIte, add_tsub_cancel_right, coeff_mul_X,
          wordToPolyF_coeff, show j < r by omega]
        ring
    · have lead : g.coeff i = 1 := natDegree_eq_of_degree_eq_some hd ▸ hg.coeff_natDegree
      rw [dite_eq_right (lt_irrefl _), lead, mul_one, sub_self]
    · rw [dite_eq_right h.not_gt,
        coeff_eq_zero_of_natDegree_lt ((natDegree_eq_of_degree_eq_some hd).trans_lt h),
        mul_zero, sub_zero]
      cases i with
      | zero => omega
      | succ j => simp [p, coeff_mul_X, wordToPolyF_coeff, show ¬j < r by omega, h.ne']
  rw [← (modByMonic_eq_self_iff hg).mpr ((wordToPolyF_degree_lt _).trans_eq hd.symm)]
  refine modByMonic_eq_of_dvd_sub hg ?_
  rw [cancel, sub_right_comm, sub_self, zero_sub]
  exact dvd_neg.mpr (dvd_mul_left _ _)

/-- Reading a list from any starting state multiplies the state by one power of `X` per symbol
and subtracts the list, highest coefficient first, shifted past the register. The register then
holds the remainder modulo `g`. -/
theorem foldl_step_eq_modByMonic (hg : g.Monic) (hd : g.degree = r) (state : Fin r → F)
    (l : List F) :
    wordToPolyF (l.foldl (step fun i : Fin r => g.coeff i) state) =
      (wordToPolyF state * X ^ l.length - ofCoeffList l.reverse * X ^ r) %ₘ g := by
  have := nontrivial_of_degree_eq hd
  induction l generalizing state with
  | nil =>
    simpa using ((modByMonic_eq_self_iff hg).mpr ((wordToPolyF_degree_lt _).trans_eq hd.symm)).symm
  | cons a l ih =>
    rw [List.foldl_cons, ih, step_eq_modByMonic hg hd, List.reverse_cons,
      ofCoeffList_append_singleton, List.length_reverse, List.length_cons]
    refine modByMonic_eq_of_dvd_sub hg <|
      (dvd_mul_of_dvd_left (dvd_modByMonic_sub (wordToPolyF state * X - C a * X ^ r) g)
        (X ^ l.length)).trans ⟨1, by ring⟩

/-- The register computes minus the remainder of the message shifted past the parity
positions. -/
theorem parity_eq_modByMonic (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F) :
    wordToPolyF (parity (fun i : Fin r => g.coeff i) m) = -(wordToPolyF m * X ^ r) %ₘ g := by
  have hm : ofCoeffList (List.ofFn m) = wordToPolyF m := by
    ext i
    rw [coeff_ofCoeffList, wordToPolyF_coeff]
    split <;> simp_all
  have h0 : wordToPolyF (0 : Fin r → F) = 0 := by simp [wordToPolyF]
  rw [parity, foldl_step_eq_modByMonic hg hd, List.reverse_reverse, hm, h0, zero_mul, zero_sub]

/-- The register encoder agrees with systematic polynomial encoding, including zero padding:
the output is `X ^ r * u(X)` plus the remainder of `-X ^ r * u(X)` modulo `g`. -/
theorem wordToPolyF_encode (hg : g.Monic) (hd : g.degree = r) (m : Fin k → F)
    (fits : k + r ≤ n) :
    wordToPolyF (encode n (fun i : Fin r => g.coeff i) m) =
      wordToPolyF m * X ^ r + -(wordToPolyF m * X ^ r) %ₘ g := by
  rw [← parity_eq_modByMonic hg hd]
  ext i
  simp only [wordToPolyF_coeff, coeff_add, coeff_mul_X_pow', encode]
  split_ifs <;> first | omega | simp

end Remainder

/-- Every encoded word of sufficient length is divisible by its monic generator. -/
theorem encode_mem_cyclicCodeOfGen [Field F] {g : F[X]} (hg : g.Monic) (hd : g.degree = r)
    (m : Fin k → F) (fits : k + r ≤ n) :
    encode n (fun i : Fin r => g.coeff i) m ∈ cyclicCodeOfGen n g := by
  have h : g ∣ -(wordToPolyF m * X ^ r) %ₘ g - -(wordToPolyF m * X ^ r) := dvd_modByMonic_sub _ _
  rwa [mem_cyclicCodeOfGen_iff, wordToPolyF_encode hg hd m fits, add_comm, ← sub_neg_eq_add]

/-! ### Transmission order -/

/-- Register contents after processing the coefficients from highest to lowest. -/
theorem parity_eq_foldl [Ring F] (taps : Fin r → F) (m : Fin k → F) :
    parity taps m = (List.ofFn m).reverse.foldl (step taps) 0 := by rfl

/-- Transmit the highest coefficient first, taking the message in transmission order too.
If `k + r ≤ n`, the output consists of `n - (k + r)` zeros, the message and the parity.
Shorter lengths reverse the truncated output of `encode`. -/
@[expose] def encodeTransmission [Ring F] (n : ℕ) (taps : Fin r → F) (m : Fin k → F) : Fin n → F :=
  encode n taps (m ∘ Fin.rev) ∘ Fin.rev

variable [Ring F] (taps : Fin r → F)

/-- Shortening by deleting a prefix omits only known zeros. -/
theorem encodeTransmission_zero (m : Fin k → F)
    (i : Fin n) (hi : i.val < n - (k + r)) :
    encodeTransmission n taps m i = 0 :=
  encode_zero_of_le _ _ i.rev (by fin_index)

/-- In descending coefficient order the systematic block follows the known leading zeros. -/
theorem encodeTransmission_systematic (m : Fin k → F)
    (fits : k + r ≤ n) (i : Fin k) :
    encodeTransmission n taps m ⟨n - (k + r) + i.val, by omega⟩ = m i := by
  rw [encodeTransmission, Function.comp_apply,
    show (⟨n - (k + r) + i.val, by omega⟩ : Fin n).rev = ⟨i.rev.val + r, by omega⟩ by fin_index,
    encode_systematic _ _ fits i.rev, Function.comp_apply, Fin.rev_rev]

/-- Extracting the systematic positions recovers the message even after shortening. -/
theorem encodeTransmission_injective (fits : k + r ≤ n) :
    Function.Injective (encodeTransmission (k := k) n taps) :=
  Function.LeftInverse.injective (g := fun c i => c ⟨n - (k + r) + i.val, by omega⟩)
    (fun m => funext (encodeTransmission_systematic taps m fits))

/-- When a message is supplied highest coefficient first, a single left-to-right
fold produces the trailing parity symbols in descending register order. -/
theorem encodeTransmission_parity (m : Fin k → F)
    (hr : r ≤ n) (i : Fin r) :
    encodeTransmission n taps m ⟨n - r + i.val, by omega⟩ =
      (List.ofFn m).foldl (step taps) 0 i.rev := by
  rw [encodeTransmission, Function.comp_apply,
    show (⟨n - r + i.val, by omega⟩ : Fin n).rev = Fin.castLE hr i.rev by fin_index,
    encode, dite_eq_left (show (Fin.castLE hr i.rev).val < r from i.rev.isLt), parity_eq_foldl]
  simp only [Cslib.ForMathlib.List.reverse_ofFn, Function.comp_apply, Fin.rev_rev]
  rfl

/-- The transmitted list consists of the known zero prefix, the message in input order
and the final register from highest to lowest stage. Padding does not enter the fold. -/
theorem ofFn_encodeTransmission (m : Fin k → F)
    (fits : k + r ≤ n) :
    List.ofFn (encodeTransmission n taps m) =
      List.replicate (n - (k + r)) 0 ++ List.ofFn m ++
        List.ofFn ((List.ofFn m).foldl (step taps) 0 ∘ Fin.rev) := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_append, List.length_append, List.length_replicate, List.length_ofFn,
    List.getElem_ofFn, Function.comp_apply]
  split
  · split
    · rw [List.getElem_replicate, encodeTransmission_zero taps m _ (by dsimp; omega)]
    · rw [← encodeTransmission_systematic taps m fits]
      congr 1
      fin_index
  · rw [← encodeTransmission_parity taps m (by omega : r ≤ n)]
    congr 1
    fin_index

end Cslib.Code.SystematicCyclic
