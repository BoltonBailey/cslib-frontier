/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.SystematicCyclic
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.Data.Code.BCHBound
import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
import CslibFrontier.Foundations.Data.Code.SystematicDistance
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicDecoding
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Shortened systematic Reed–Solomon codes

Let a monic generator of degree `r` over a field vanish at the `r` consecutive powers
`α ^ b, …, α ^ (b + r - 1)`. The systematic register encoder with `k` message symbols and output
length `n ≥ k + r`, where `k + r ≤ orderOf α`, gives a shortened Reed–Solomon code at length
`k + r`. A larger output length pads the high coordinates with zeros, even if `n > orderOf α`.
For `b = 1`, the exact identification with the shortened evaluation code below is an original
derivation from the power checks and uniqueness of evaluation on an information set.

## Main results

* `Cslib.Code.SystematicCyclic.range_encode_eq_shorten`: for starting exponent one, the
  length-`k + r` outputs are exactly the shortening of the evaluation code at `α ^ i` for `i < N`
  to the first `k + r` positions. This equality includes the empty message.
* `Cslib.Code.SystematicCyclic.minDist_range_encode`: for a nonempty message the code has
  minimum distance exactly `r + 1`. The lower bound is the BCH bound
  `Cslib.Code.BerlekampMasseyBCHForney.le_minDist_cyclicCodeOfGen` applied at length `orderOf α`,
  carried to the shorter words by zero padding; the upper bound is the Singleton bound
  `Cslib.Code.minDist_range_le_of_systematic`.
* `Cslib.Code.SystematicCyclic.encodeTransmission_eq_iff`: on a full period, the leading
  zeros and message uniquely determine the transmitted evaluation word. This original
  application of interpolation accepts any monic degree-`r` generator vanishing at the
  first `r` positive powers of `α`.

Both decoding results assume `k + r ≤ n ≤ orderOf α`, `2 * t ≤ r` and at most `t` errors
anywhere in the full word.

* `Cslib.Code.SystematicCyclic.bmForneyDecode_encode`: in increasing coefficient order,
  the Berlekamp–Massey–Forney decoder recovers the entire codeword.
* `Cslib.Code.SystematicCyclic.bmForneyDecode_message`: in descending transmission order,
  correcting and extracting the systematic block recovers the original message. This is an
  original application of the permutation form of the cyclic decoding theorem.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §5.2, pp. 151–152 (conventional
  Reed–Solomon codes and their generator), §5.3, pp. 153–154 (systematic encoding),
  Problem 2.14, p. 40 (shortening at a coordinate), and Proposition 8.7, p. 253 (the BCH bound).
-/

public section

namespace Cslib.Code

open Polynomial BerlekampMasseyBCHForney

/-- A polynomial code with roots at the first `r` positive powers of `α` lies in the
evaluation code on a full period. The word and the points may be reordered together.
Neither monicity nor a degree bound on the generator is required for this inclusion. -/
theorem mem_reedSolomon_of_mem_cyclicCodeOfGen {F : Type*} [Field F] {n r : ℕ}
    {α : F} (hα : orderOf α = n) (order : Equiv.Perm (Fin n)) {g : F[X]}
    (roots : ∀ j < r, eval (α ^ (1 + j)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n g) :
    (fun i => c (order i)) ∈ reedSolomon (fun i => α ^ (order i).val) (n - r) := by
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  refine (mem_reedSolomon_iff_syndromes_of_pow_eq_one
    (fun i j h => order.injective (Fin.ext (hp.pow_inj (order i).isLt (order j).isLt h)))
    (fun i => by rw [pow_right_comm, hp.pow_eq_one, one_pow]) _).mpr ?_
  intro j hj
  exact syndrome_eq_zero_of_mem_cyclicCodeOfGen (RingHom.id F) order
    (α := α) (r := 1 + j) (by rw [eval₂_id]; exact roots j hj) hc

end Cslib.Code

namespace Cslib.Code.SystematicCyclic

open Finset Polynomial BerlekampMasseyBCHForney

variable {F : Type*} {k n N r : ℕ}

/-- In descending transmission order the full evaluation word is determined by the
omitted zeros and the message. This includes zero parity and empty messages. -/
theorem encodeTransmission_eq_iff [Field F] {α : F} {g : F[X]} (hα : orderOf α = N)
    (hg : g.Monic) (hd : g.degree = r) (roots : ∀ j < r, eval (α ^ (1 + j)) g = 0)
    (m : Fin k → F) (fits : k + r ≤ N) (c : Fin N → F) :
    encodeTransmission N (fun i : Fin r => g.coeff i) m = c ↔
      c ∈ reedSolomon (fun i : Fin N => α ^ i.rev.val) (N - r) ∧
      (∀ i : Fin N, i.val < N - (k + r) → c i = 0) ∧
      ∀ i : Fin k, c ⟨N - (k + r) + i.val, by omega⟩ = m i := by
  let taps := fun i : Fin r => g.coeff i
  have mem : encodeTransmission N taps m ∈ reedSolomon (fun i => α ^ i.rev.val) (N - r) :=
    mem_reedSolomon_of_mem_cyclicCodeOfGen hα Fin.revPerm roots
      (encode_mem_cyclicCodeOfGen hg hd (m ∘ Fin.rev) fits)
  have hz := encodeTransmission_zero (n := N) taps m
  have hs := encodeTransmission_systematic taps m fits
  constructor
  · rintro rfl
    exact ⟨mem, hz, hs⟩
  rintro ⟨hc, hzero, hdata⟩
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  refine eq_of_eqOn_reedSolomon (S := univ.filter fun i : Fin N => i.val < N - r)
    (fun i _ j _ h => Fin.rev_injective (Fin.ext (hp.pow_inj i.rev.isLt j.rev.isLt h)))
    ?_ mem hc ?_
  · rw [Fin.card_filter_val_lt]
    omega
  intro i hi
  have hlt := (mem_filter.mp hi).2
  by_cases h : i.val < N - (k + r)
  · exact (hz i h).trans (hzero i h).symm
  let j : Fin k := ⟨i.val - (N - (k + r)), by omega⟩
  have pos : (⟨N - (k + r) + j.val, by omega⟩ : Fin N) = i := Fin.ext (by dsimp [j]; omega)
  have he := (hs j).trans (hdata j).symm
  rwa [pos] at he

/-- Extending an encoded word by high zero symbols is the same as encoding into the longer
ambient word. The register never sees the padding. -/
theorem extend_encode [Ring F] (taps : Fin r → F) (m : Fin k → F)
    (fits : k + r ≤ n) (hn : n ≤ N) :
    extend (Fin.castLEEmb hn) (encode n taps m) = encode N taps m := by
  ext i
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    exact (extend_emb (Fin.castLEEmb hn) (encode n taps m) j).trans rfl
  rw [encode_zero_of_le taps m i (by omega)]
  apply extend_of_notMem
  intro j h
  exact hi (h ▸ show ((Fin.castLEEmb hn) j).val < n from j.isLt)

/-- Zero padding does not change the distance of the register code. -/
private theorem minDist_range_encode_extend [Ring F] [DecidableEq F] (taps : Fin r → F)
    (fits : k + r ≤ n) :
    minDist (Set.range (encode (k := k) n taps)) =
      minDist (Set.range (encode (k := k) (k + r) taps)) := by
  refine le_antisymm ((le_minDist_shorten _ (Fin.castLEEmb fits)).trans
    (minDist_anti (Set.range_subset_iff.mpr fun m => (mem_shorten _ _ _).mpr <| by
      rw [extend_encode _ m le_rfl fits]; exact Set.mem_range_self m))) (le_minDist_iff.mpr ?_)
  rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ hne
  rw [← extend_encode _ m le_rfl fits, ← extend_encode _ m' le_rfl fits, hammingDist_extend]
  exact minDist_le_hammingDist (Set.mem_range_self m) (Set.mem_range_self m')
    fun h => hne (by rw [← extend_encode _ m le_rfl fits, ← extend_encode _ m' le_rfl fits, h])

/-- With starting exponent one, the register encoder realizes precisely the shortening
of the length-`N` evaluation code to the low `k + r` positions. The reverse inclusion
uses uniqueness on the high `N - r` coordinates, including the omitted zeros. -/
theorem range_encode_eq_shorten [Field F] {α : F} {g : F[X]} (hα : orderOf α = N)
    (hg : g.Monic) (hd : g.degree = r) (roots : ∀ j < r, eval (α ^ (1 + j)) g = 0)
    (len : k + r = n) (hn : n ≤ N) :
    Set.range (encode (k := k) n (fun i : Fin r => g.coeff i)) =
      shorten (reedSolomon (fun i : Fin N => α ^ i.val) (N - r) : Set (Fin N → F))
        (Fin.castLEEmb hn) := by
  have mem (m : Fin k → F) :=
    mem_reedSolomon_of_mem_cyclicCodeOfGen hα (Equiv.refl _) roots
      (encode_mem_cyclicCodeOfGen hg hd m (len.le.trans hn))
  ext c
  rw [mem_shorten]
  constructor
  · rintro ⟨m, rfl⟩
    rw [extend_encode _ _ len.le hn]
    exact mem m
  intro hc
  let m : Fin k → F := fun j => c ⟨j.val + r, by omega⟩
  refine ⟨m, extend_injective (Fin.castLEEmb hn) ?_⟩
  rw [extend_encode _ _ len.le hn]
  let pos : Fin (N - r) → Fin N := fun j => ⟨j.val + r, by omega⟩
  have hinj : Function.Injective pos :=
    fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  refine eq_of_eqOn_reedSolomon (S := univ.image pos)
    (fun i _ j _ h => Fin.ext (hp.pow_inj i.isLt j.isLt h)) ?_ (mem m) hc ?_
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_image.mp hi
  by_cases hj : j.val < k
  · exact (encode_systematic _ m (len.le.trans hn) ⟨j.val, hj⟩).trans
      (extend_emb (Fin.castLEEmb hn) c ⟨j.val + r, by omega⟩).symm
  refine (encode_zero_of_le _ m (pos j) (by dsimp [pos]; omega)).trans ?_
  symm
  apply extend_of_notMem
  intro i hi
  have e : i.val = j.val + r := congrArg Fin.val hi
  omega

variable [Field F] {α : F} {g : F[X]} {b : ℕ} (hg : g.Monic) (hd : g.degree = r)
    (roots : ∀ j < r, eval (α ^ (b + j)) g = 0)

include hg hd roots

/-- A systematic register code whose generator of degree `r` vanishes at `r` consecutive powers
of `α` has distance exactly `r + 1` at every length `n ≥ k + r`, whenever `k + r ≤ orderOf α`
and at least one message symbol remains: the BCH bound gives at least `r + 1`, and changing one
message symbol gives at most `r + 1`. The hypothesis `k + r ≤ orderOf α` makes `α` of finite
order, so the statement is about roots of unity. -/
theorem minDist_range_encode [DecidableEq F] (hk : 0 < k) (fits : k + r ≤ n)
    (hn : k + r ≤ orderOf α) :
    minDist (Set.range (encode (k := k) n (fun i : Fin r => g.coeff i))) =
      ((r + 1 : ℕ) : ℕ∞) := by
  rw [minDist_range_encode_extend _ fits]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have upper := minDist_range_le_of_systematic
    (fun i : Fin k => (⟨i.val + r, by omega⟩ : Fin (k + r)))
    (fun m i => encode_systematic (fun i : Fin r => g.coeff i) m le_rfl i)
  rw [Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel_left] at upper
  refine le_antisymm upper ?_
  have bch := le_minDist_cyclicCodeOfGen (RingHom.id F) rfl g b 1 (r + 1)
    (Nat.coprime_one_left _) (fun i hi => by rw [eval₂_id, mul_one]; exact roots i (by omega))
  refine bch.trans ((le_minDist_shorten _ (Fin.castLEEmb hn)).trans
    (minDist_anti (Set.range_subset_iff.mpr fun m => (mem_shorten _ _ _).mpr ?_)))
  rw [extend_encode _ _ le_rfl hn]
  exact encode_mem_cyclicCodeOfGen hg hd m hn

private theorem bmForneyDecode_permuted_encode [DecidableEq F] {t : ℕ} (ht : 2 * t ≤ r)
    (order : Equiv.Perm (Fin n)) (m : Fin k → F) (fits : k + r ≤ n) (hn : n ≤ orderOf α)
    {rx : Fin n → F} (h : hammingDist rx (encode n (fun i : Fin r => g.coeff i) m ∘ order) ≤ t) :
    bmForneyDecode (fun i => α ^ (order i).val) b t rx =
      encode n (fun i : Fin r => g.coeff i) m ∘ order := by
  rw [← ForMathlib.hammingNorm_sub] at h
  simpa only [add_sub_cancel, RingHom.id_apply, Function.comp_def] using
    bmForneyDecode_eq_of_mem_cyclicCodeOfGen (RingHom.id F) order hn
      (b := b) (t := t) (fun j hj => by rw [eval₂_id]; exact roots j (hj.trans_le ht))
      (encode_mem_cyclicCodeOfGen hg hd m fits) h

/-- Whenever `2 * t ≤ r`, the Forney decoder recovers a shortened register word from any
received word within `t` symbol errors. Errors in the message and parity positions count toward
the same bound. At positive length, `n ≤ orderOf α` implies that `α` has finite order. -/
theorem bmForneyDecode_encode [DecidableEq F] {t : ℕ} (ht : 2 * t ≤ r)
    (m : Fin k → F) (fits : k + r ≤ n) (hn : n ≤ orderOf α) {rx : Fin n → F}
    (h : hammingDist rx (encode n (fun i : Fin r => g.coeff i) m) ≤ t) :
    bmForneyDecode (fun i : Fin n => α ^ i.val) b t rx =
      encode n (fun i : Fin r => g.coeff i) m :=
  bmForneyDecode_permuted_encode hg hd roots ht (Equiv.refl _) m fits hn h

/-- With both the word and the locators in descending coefficient order, correcting the
received word and reading the systematic block recovers the original message. The bound
counts errors in the leading zeros and parity as well as errors in the data. -/
theorem bmForneyDecode_message [DecidableEq F] {t : ℕ} (ht : 2 * t ≤ r)
    (m : Fin k → F) (fits : k + r ≤ n) (hn : n ≤ orderOf α) {rx : Fin n → F}
    (h : hammingDist rx (encodeTransmission n (fun i : Fin r => g.coeff i) m) ≤ t) :
    bmForneyDecode (fun i : Fin n => α ^ i.rev.val) b t rx ∘
      (fun i : Fin k => (⟨n - (k + r) + i.val, by omega⟩ : Fin n)) = m := by
  have dec := bmForneyDecode_permuted_encode hg hd roots ht Fin.revPerm
    (m ∘ Fin.rev) fits hn h
  funext i
  exact (congrFun dec _).trans (encodeTransmission_systematic _ m fits i)

end Cslib.Code.SystematicCyclic
