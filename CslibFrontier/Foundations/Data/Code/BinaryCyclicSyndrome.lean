/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Code.BinaryCyclic
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Foundations.Data.Code.SyndromeDecoding

/-!
# Syndrome decoding for systematic binary polynomial codes

For the systematic binary code of a nonzero generator (`Cslib.Code.BinaryCyclic.encode`, whose
words are multiples of the generator; cyclic when the generator divides `X ^ n - 1`),
the remainder `Cslib.Code.BinaryCyclic.syndrome` is a syndrome in the sense of
`Cslib.Code.isPerfectCode_iff_existsUnique_error`, and every remainder value is attained. So the
code is `t`-perfect exactly when each remainder labels a unique error of weight at most `t`
(`Cslib.Code.BinaryCyclic.isPerfectCode_iff_unique_syndrome`). Finding an error from its
syndrome is not part of this file.

## Main definitions

* `Cslib.Code.BinaryCyclic.codewords`: the systematic code as a finite set of words, with
  `Cslib.Code.BinaryCyclic.mem_codewords_iff` describing its members and
  `Cslib.Code.BinaryCyclic.syndrome_eq_iff_sub_mem_codewords` the coset criterion for the
  remainder.

## Main results

* `Cslib.Code.BinaryCyclic.isPerfectCode_iff_unique_syndrome`: perfectness as a complete,
  unambiguous table of errors indexed by the remainder.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], Ch. 1, §§4–5 (syndrome decoding, perfect codes) and Ch. 7, §8
  (systematic encoding).
-/

public section

namespace Cslib.Code.BinaryCyclic

open BitString TietavainenGolay Finset

variable {p k t : ℕ} (hp : p ≠ 0)

/-- The systematic words with `k` information bits and `p.log2` check bits. -/
def codewords (hp : p ≠ 0) (k : ℕ) : Finset (BitString (k + p.log2)) :=
  univ.image fun i : Fin (2 ^ k) => equivBitVec.symm (encode hp (BitVec.ofFin i))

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
  rw [syndrome_eq_iff_xor_mem_range hp, mem_codewords_iff, BitString.sub_eq_add,
    ← equivBitVec_add]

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

end Cslib.Code.BinaryCyclic
