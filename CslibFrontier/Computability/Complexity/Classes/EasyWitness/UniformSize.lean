/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance

/-!
# A uniform circuit exponent for `NE` from `NEXP ⊆ P/poly`

If `NEXP ⊆ P/poly`, one exponent `c₀` bounds the circuit size of every language in
`NE = ⋃ₖ NTIME (2 ^ (k n))`, with a constant depending on the language: the size of the slice at
length `n` is at most `C * (n + 1) ^ c₀`. This is the uniformity step of the easy-witness lemma
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]: the exponent
comes from a single universal language, not from the language at hand.

The universal language `Cslib.Complexity.NEXPBoundedAcceptance.univNE` consists of the words
`pre ++ w`, where `pre` encodes a machine description `m`, a unary constant `C` and a unary factor
`k`, and `w` is an input. Such a word is in the language when `⟨m, w, 2 ^ (k |w| + |w| + C)⟩` is
an instance of `Cslib.Complexity.NEXPBoundedAcceptance`, so the language is in `NEXP`
(`Cslib.Complexity.NEXPBoundedAcceptance.univNE_mem_NEXP`). Every language `L ∈ NTIME (2 ^ (k n))`
embeds into `univNE` with a fixed prefix
(`Cslib.Complexity.NEXPBoundedAcceptance.exists_prefix_univNE_of_mem_NTIME`), so its slices are
slices of the universal language with the prefix fixed to constants, which costs two gates
(`Cslib.Circuits.Boolean.complexity_slice_le_of_prefix_of_le`).

## Main results

* `Cslib.Complexity.EasyWitness.exists_uniform_size_NE_of_NEXP_subset_PPoly`: the uniform
  exponent for `NE`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

public section

namespace Cslib.Complexity.EasyWitness

/-- **A uniform circuit exponent for `NE`.** If `NEXP ⊆ P/poly`, one exponent `c₀` bounds the
circuit size of every language in `NE = ⋃ₖ NTIME (2 ^ (k n))`, with a constant depending on the
language: hardwire the prefix of the language into the circuits of
`Cslib.Complexity.NEXPBoundedAcceptance.univNE`. -/
theorem exists_uniform_size_NE_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    ∃ c₀ : ℕ, ∀ L : Language Bool, (L : Set (List Bool)) ∈ NE encBits →
      ∃ C : ℕ, ∀ n, complexity interpretation (single (L.slice n)) ≤ C * (n + 1) ^ c₀ := by
  obtain ⟨c, hc⟩ := mem_PPoly_iff_exists_mem_SIZE.mp
    (hN NEXPBoundedAcceptance.univNE NEXPBoundedAcceptance.univNE_mem_NEXP)
  refine ⟨c, fun L hL => ?_⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hL
  obtain ⟨pre, hpre⟩ := NEXPBoundedAcceptance.exists_prefix_univNE_of_mem_NTIME hk
  refine ⟨c * (pre.length + 1) ^ c + 2, fun n => ?_⟩
  have h := complexity_slice_le_of_prefix_of_le (L := L) (M := NEXPBoundedAcceptance.univNE)
    (n := n) (a := pre.length + 1) (K := 1) pre (fun x _ => hpre x) hc (by rw [pow_one]; nlinarith)
  rwa [one_mul] at h

end Cslib.Complexity.EasyWitness
