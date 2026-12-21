/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.BinaryCyclic
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Foundations.Data.Code.SyndromeDecoding
import Mathlib.Data.LawfulXor.Basic

/-!
# Syndrome decoding for systematic binary polynomial codes

For the systematic binary code of a nonzero generator (`Cslib.Code.BinaryCyclic.encode`, whose
words are multiples of the generator; cyclic when the generator divides `X ^ n - 1`),
the remainder `Cslib.Code.BinaryCyclic.syndrome` is a syndrome in the sense of
`Cslib.Code.isPerfectCode_iff_existsUnique_error`, and every remainder value is attained. So the
code is `t`-perfect exactly when each remainder labels a unique error of weight at most `t`
(`Cslib.Code.BinaryCyclic.isPerfectCode_iff_unique_syndrome`).
The following library corollaries use a lower bound on nonzero weights. Combining this bound
with the volume of a Hamming ball gives a direct test for perfectness by counting.
Within the correction radius, checking the distance to a proposed codeword determines the
message and error count. Finding an error from its syndrome is outside these guarantees.

## Main definitions

* `Cslib.Code.BinaryCyclic.codewords`: the systematic code as a finite set of words, with
  `Cslib.Code.BinaryCyclic.mem_codewords_iff` describing its members and
  `Cslib.Code.BinaryCyclic.syndrome_eq_iff_sub_mem_codewords` the coset criterion for the
  remainder.

## Main results

* `Cslib.Code.BinaryCyclic.isPerfectCode_of_weight` combines a weight bound with the size of a
  Hamming ball.
* `Cslib.Code.BinaryCyclic.decoded_iff_of_weight` determines both the message and the number of
  changed bits within the guaranteed radius.
* `Cslib.Code.BinaryCyclic.isPerfectCode_iff_unique_syndrome`: perfectness as a complete,
  unambiguous table of errors indexed by the remainder.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], third printing 1981, Ch. 1, §3, p. 10 (weight and correction radius),
  §§4–5, pp. 15–20 (syndromes and perfect codes), and Ch. 7, §8, pp. 209–212 (Encoder #1).
-/

public section

namespace Cslib.Code.BinaryCyclic

open BitString TietavainenGolay Finset

variable {p k t : ℕ} (hp : p ≠ 0)

/-- The systematic words with `k` information bits and `p.log2` check bits. -/
def codewords (hp : p ≠ 0) (k : ℕ) : Finset (BitString (k + p.log2)) :=
  univ.image fun i : Fin (2 ^ k) => equivBitVec.symm (encode hp (BitVec.ofFin i))

/-- The systematic code has one word per message. -/
theorem card_codewords (k : ℕ) : (codewords hp k).card = 2 ^ k := by
  rw [codewords, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j he
  exact congrArg BitVec.toFin (encode_injective hp (equivBitVec.symm.injective he))

/-- A lower bound on nonzero weights controls all pairwise distances. -/
theorem le_hammingDist_of_weight {δ : ℕ}
    (hw : ∀ m : BitVec k, m ≠ 0#k → δ ≤ weight (equivBitVec.symm (encode hp m)))
    {a b : BitVec k} (h : a ≠ b) :
    δ ≤ hammingDist (equivBitVec.symm (encode hp a)) (equivBitVec.symm (encode hp b)) := by
  rw [hammingDist_equivBitVec_symm, ← encode_xor]
  exact hw _ (mt BitVec.xor_eq_zero_iff.mp h)

/-- If every nonzero message encodes to a word of weight greater than `d`, then the
minimum distance exceeds `d`, including for a code with a single word. -/
theorem lt_minDist_of_weight {d : ℕ}
    (hw : ∀ m : BitVec k, m ≠ 0#k → d + 1 ≤ weight (equivBitVec.symm (encode hp m))) :
    (d : ℕ∞) < minDist (codewords hp k : Set (BitString (k + p.log2))) := by
  apply natCast_lt_minDist_iff.mpr
  intro x hx y hy hne
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  exact le_hammingDist_of_weight hp hw (a := BitVec.ofFin a) (b := BitVec.ofFin b)
    (fun he => hne (by rw [he]))

/-- The nonzero weights and the volume of one Hamming ball certify perfectness
without constructing the set of balls. -/
theorem isPerfectCode_of_weight
    (hw : ∀ m : BitVec k, m ≠ 0#k → 2 * t + 1 ≤ weight (equivBitVec.symm (encode hp m)))
    (hvol : ∑ j ∈ range (t + 1), (k + p.log2).choose j = 2 ^ p.log2) :
    IsPerfectCode t (codewords hp k) := by
  apply isPerfectCode_of_minDist_of_card
  · exact natCast_lt_minDist_iff.mp (lt_minDist_of_weight hp hw)
  · simp only [card_codewords, Fintype.card_bool, Nat.reduceSub, one_pow, mul_one, hvol, pow_add]

/-- The members of `codewords` are exactly the systematic encodings. -/
theorem mem_codewords_iff {x : BitString (k + p.log2)} :
    x ∈ codewords hp k ↔ equivBitVec x ∈ Set.range (encode (k := k) hp) := by
  simp only [codewords, mem_image, mem_univ, true_and, Equiv.symm_apply_eq, Set.mem_range]
  exact ⟨fun ⟨i, h⟩ => ⟨BitVec.ofFin i, h⟩, fun ⟨m, h⟩ => ⟨m.toFin, h⟩⟩

/-- The remainder is a syndrome for `codewords` in the sense of
`Cslib.Code.isPerfectCode_iff_existsUnique_error`:
two words have the same remainder exactly when their difference is a codeword. -/
theorem syndrome_eq_iff_sub_mem_codewords (x y : BitString (k + p.log2)) :
    syndrome hp (equivBitVec x) = syndrome hp (equivBitVec y) ↔
      x - y ∈ codewords hp k := by
  rw [syndrome_eq_iff_encode_extract hp, mem_codewords_iff, BitString.sub_eq_add,
    ← equivBitVec_add]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨m, hm⟩
  rw [← hm, systematic]

/-- All remainder values are attainable. Thus perfectness is equivalent to a complete,
unambiguous table of errors indexed by the `p.log2`-bit remainder. -/
theorem isPerfectCode_iff_unique_syndrome :
    IsPerfectCode t (codewords hp k) ↔
      ∀ s, ∃! e : BitVec (k + p.log2), syndrome hp e = s ∧ weight (equivBitVec.symm e) ≤ t := by
  let σ := fun x : BitString (k + p.log2) => syndrome hp (equivBitVec x)
  have surj : Function.Surjective σ := fun s =>
    ⟨equivBitVec.symm (0#k ++ s), by simp only [σ, Equiv.apply_symm_apply, syndrome_low]⟩
  rw [isPerfectCode_iff_existsUnique_error (σ := σ) (syndrome_eq_iff_sub_mem_codewords hp),
    surj.range_eq]
  simp only [Set.mem_univ, forall_const]
  refine forall_congr' fun s => equivBitVec.existsUnique_congr ?_
  intro x
  simp only [σ, Equiv.symm_apply_apply, weight_eq_hammingNorm]

/-- Below half the guaranteed distance, the message and the number of changed bits
are uniquely determined. Perfectness is unnecessary for this implication. -/
theorem decoded_iff_of_weight
    (hw : ∀ m : BitVec k, m ≠ 0#k → 2 * t + 1 ≤ weight (equivBitVec.symm (encode hp m)))
    (m : BitVec k) {e : BitVec (k + p.log2)} (he : weight (equivBitVec.symm e) ≤ t)
    {a : BitVec k} {n : ℕ} :
    (weight (equivBitVec.symm (encode hp m ^^^ e ^^^ encode hp a)) = n ∧ n ≤ t) ↔
      a = m ∧ n = weight (equivBitVec.symm e) := by
  have self : encode hp m ^^^ e ^^^ encode hp m = e :=
    xor_xor_cancel_comm _ _
  constructor
  · rintro ⟨eq, hn⟩
    have mem (u : BitVec k) : equivBitVec.symm (encode hp u) ∈ codewords hp k :=
      (mem_codewords_iff hp).mpr ⟨u, (equivBitVec.apply_symm_apply _).symm⟩
    have hd : 2 * (t : ℕ∞) < minDist (codewords hp k : Set (BitString (k + p.log2))) := by
      exact_mod_cast lt_minDist_of_weight hp hw
    have ha : a = m := by
      apply encode_injective hp
      apply equivBitVec.symm.injective
      refine eq_of_hammingDist_le_of_two_mul_lt_minDist (w := equivBitVec.symm (encode hp m ^^^ e))
        hd (mem a) (mem m) ?_ ?_
      · rw [hammingDist_comm, hammingDist_equivBitVec_symm, eq]
        exact hn
      · rw [hammingDist_equivBitVec_symm, xor_cancel_left]
        exact he
    rw [ha, self] at eq
    exact ⟨ha, eq.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by rw [self], he⟩

end Cslib.Code.BinaryCyclic
