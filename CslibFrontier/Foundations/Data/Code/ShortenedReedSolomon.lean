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
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ForneyDecoding
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Foundations.Data.Code.BCHBound
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.SystematicDistance
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicDecoding

/-!
# Shortened systematic Reed–Solomon codes

Let a monic generator of degree `r` over a field vanish at the `r` consecutive powers
`α ^ b, …, α ^ (b + r - 1)`. The systematic register encoder with `k` message symbols and output
length `n ≥ k + r`, where `k + r ≤ orderOf α`, gives a shortened Reed–Solomon code; coordinates
from `k + r` up are zero.

## Main results

* `Cslib.Code.SystematicCyclic.minDist_range_encode`: for a nonempty message the code has
  minimum distance exactly `r + 1`. The lower bound is the BCH bound
  `Cslib.Code.BerlekampMasseyBCHForney.le_minDist_cyclicCodeOfGen` applied at length `orderOf α`,
  carried to the shorter words by zero padding; the upper bound is the Singleton bound
  `Cslib.Code.minDist_range_le_of_systematic`.
* `Cslib.Code.SystematicCyclic.bmForneyDecode_encode`: whenever `2 * t ≤ r`, the library's
  Berlekamp–Massey–Forney decoder recovers the codeword from any received word within `t` symbol
  errors, in message or parity positions.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §5.2, pp. 151–152 (conventional
  Reed–Solomon codes and their generator) and Proposition 8.7, p. 253 (the BCH bound).
-/

public section

namespace Cslib.Code.SystematicCyclic

open Finset Polynomial BerlekampMasseyBCHForney

variable {F : Type*} {k n N r : ℕ}

/-- Extending an encoded word by high zero symbols is the same as encoding into the longer
ambient word. The register never sees the padding. -/
private theorem extend_encode [Ring F] (taps : Fin r → F) (m : Fin k → F)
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

/-- Whenever `2 * t ≤ r`, the Forney decoder recovers a shortened register word from any
received word within `t` symbol errors. Errors in the message and parity positions count toward
the same bound. As in the decoder's own theorem, `n ≤ orderOf α` makes `α` of finite order. -/
theorem bmForneyDecode_encode [DecidableEq F] {t : ℕ} (ht : 2 * t ≤ r)
    (m : Fin k → F) (fits : k + r ≤ n) (hn : n ≤ orderOf α) {rx : Fin n → F}
    (h : hammingDist rx (encode n (fun i : Fin r => g.coeff i) m) ≤ t) :
    bmForneyDecode (fun i : Fin n => α ^ i.val) b t rx =
      encode n (fun i : Fin r => g.coeff i) m := by
  have he : cyclicWordWeight (rx - encode n (fun i : Fin r => g.coeff i) m) ≤ t := by
    simpa only [cyclicWordWeight, Pi.sub_apply, sub_ne_zero, hammingDist] using h
  simpa only [add_sub_cancel, RingHom.id_apply, Equiv.refl_apply] using
    bmForneyDecode_eq_of_mem_cyclicCodeOfGen (RingHom.id F) (Equiv.refl _) hn
      (b := b) (t := t) (fun j hj => by rw [eval₂_id]; exact roots j (by omega))
      (encode_mem_cyclicCodeOfGen hg hd m fits) he

end Cslib.Code.SystematicCyclic
