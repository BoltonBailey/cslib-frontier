/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.ErasureDecoding
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch.Shortening
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.SystematicDistance
import CslibFrontier.Tactic.FinIndex

/-!
# Systematic Reed–Solomon codes with leading shortening and trailing puncturing

In a length-`N` word, omit a known zero prefix, send all `k` message symbols, and send
only enough parity to make `n` transmitted symbols. The resulting code has distance
`n - k + 1` for nonempty messages. The same geometry supports two decoding conventions:
Berlekamp–Welch uses only retained evaluation points, while erasure-initialized
Berlekamp–Massey uses all points and counts punctures as erasures.

## Main results

* `Cslib.Code.ReedSolomonLayout.minDist_project` determines the distance of a systematic
  family of evaluation words with a known zero prefix after omitting prefix and tail.
* `Cslib.Code.ReedSolomonLayout.decoded_iff` characterizes acceptance of a claimed message.
* `Cslib.Code.ReedSolomonLayout.erasureBMDecode_project` recovers the full word from
  consecutive power checks. The known zeros cost nothing and each puncture costs one check.

These are original consequences of the evaluation and consecutive-check decoders.
The distance and acceptance results require distinct points only before the punctured tail.
Recovery of the full word requires distinct nonzero locators throughout and consecutive checks.
-/

public section

namespace Cslib.Code

/-- A length-`N` systematic code shortened to `k` data symbols and punctured to length `n`. -/
structure ReedSolomonLayout (N k n : ℕ) where
  /-- Number of parity symbols before puncturing. -/
  parity : ℕ
  /-- The data and all original parity symbols fit in the full word. -/
  fits : k + parity ≤ N
  /-- Only parity symbols may be punctured. -/
  data_le : k ≤ n
  /-- The transmitted block contains no padding. -/
  sent_le : n ≤ k + parity

namespace ReedSolomonLayout

open BerlekampMasseyBCHForney

variable {N k n : ℕ} (p : ReedSolomonLayout N k n) {F : Type*}

/-- Number of omitted leading zeros. -/
@[expose] def zeros := N - (k + p.parity)

/-- The zero prefix and transmitted interval fit in the full word. -/
theorem length_le : p.zeros + n ≤ N := by
  unfold zeros
  have := p.fits
  have := p.sent_le
  omega

/-- Twice the transmitted correction radius fits in the redundancy after puncturing. -/
private theorem budget : 2 * ((n - k) / 2) + (N - p.parity) ≤ p.zeros + n := by
  unfold zeros
  have := p.fits
  have := p.data_le
  omega

/-- Select the transmitted interval between the zero prefix and the punctures. -/
@[expose] def project (c : Fin N → F) : Fin n → F :=
  c ∘ Fin.castLE p.length_le ∘ Fin.natAdd p.zeros

/-- Insert the known zeros, leaving the punctured tail absent. -/
@[expose] noncomputable def restore [Zero F] (w : Fin n → F) : Fin (p.zeros + n) → F :=
  extend (Fin.natAddEmb p.zeros) w

/-- Restoring a transmitted block recovers precisely the unpunctured prefix. -/
theorem restore_project [Zero F] {c : Fin N → F} (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) :
    p.restore (p.project c) = c ∘ Fin.castLE p.length_le := by
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
  · rw [Function.comp_apply, hz _ i.isLt]
    exact extend_of_notMem _ _ fun j => by fin_index [Fin.natAddEmb_apply]
  · exact extend_emb (Fin.natAddEmb p.zeros) (p.project c) i

/-- Restore the full word with zeros for both the known prefix and the punctured tail. -/
@[expose] def pad [Zero F] (w : Fin n → F) (i : Fin N) : F :=
  if h : p.zeros ≤ i.val ∧ i.val < p.zeros + n then w ⟨i.val - p.zeros, by omega⟩ else 0

/-- Compute a padded symbol by testing membership in the transmitted interval. -/
theorem pad_apply [Zero F] (w : Fin n → F) (i : Fin N) :
    p.pad w i = if h : p.zeros ≤ i.val ∧ i.val < p.zeros + n then
      w ⟨i.val - p.zeros, by omega⟩ else 0 := rfl

/-- Reading the transmitted interval after padding gives the original symbols. -/
theorem project_pad [Zero F] (w : Fin n → F) : p.project (p.pad w) = w := by
  funext i
  simp [project, pad]

/-- Direct indexing agrees with inserting the zero prefix and then extending by zero
at every puncture. -/
theorem pad_eq_extend [Zero F] (w : Fin n → F) :
    p.pad w = extend (Fin.castLEEmb p.length_le) (p.restore w) := by
  have hz (i : Fin N) (hi : i.val < p.zeros) : p.pad w i = 0 :=
    dite_eq_right (fun h => hi.not_ge h.1)
  have hr := p.restore_project hz
  rw [p.project_pad] at hr
  funext i
  by_cases hi : i.val < p.zeros + n
  · exact (congrFun hr ⟨i.val, hi⟩).symm.trans
      (extend_emb (Fin.castLEEmb p.length_le) (p.restore w) ⟨i.val, hi⟩).symm
  · rw [pad_apply, dite_eq_right (fun h => hi h.2)]
    exact (extend_of_notMem _ _ fun j => by fin_index [Fin.coe_castLEEmb]).symm

/-- In the full word, the punctured tail joins the transmitted erasures. -/
@[expose] def erasures (E : Finset (Fin n)) : Finset (Fin N) :=
  let kept := Fin.castLEEmb p.length_le
  (Finset.univ.map kept)ᶜ ∪ E.map ((Fin.natAddEmb p.zeros).trans kept)

/-- The original redundancy pays for punctures before any transmitted erasures. -/
theorem card_erasures (E : Finset (Fin n)) :
    (p.erasures E).card = p.parity - (n - k) + E.card := by
  simp only [erasures, ← Finset.map_map, card_erasures_puncture, Finset.card_map, Fintype.card_fin]
  have := p.fits
  have := p.data_le
  unfold zeros
  omega

/-- Padding does not change the count of errors outside the known erasures. -/
theorem card_disagreementsOutside_pad [Zero F] [DecidableEq F] (E : Finset (Fin n))
    (w : Fin n → F) {c : Fin N → F} (hz : ∀ i, i.val < p.zeros → c i = 0) :
    (disagreementsOutside (p.erasures E) (p.pad w) c).card =
      (disagreementsOutside E w (p.project c)).card := by
  have hr : p.restore (p.project c) = c ∘ Fin.castLEEmb p.length_le := p.restore_project hz
  rw [p.pad_eq_extend]
  simp only [erasures, ← Finset.map_map, disagreementsOutside_puncture]
  simp only [extend_emb, ← Function.comp_def (f := c) (g := Fin.castLEEmb p.length_le),
    ← hr, restore, disagreementsOutside_extend, Finset.card_map]

/-- Charging the punctures as erasures in the padded word is equivalent to using
only the transmitted parity budget. The received word may contain errors at erasures. -/
theorem budget_pad_iff [Zero F] [DecidableEq F] (E : Finset (Fin n)) (w : Fin n → F)
    {c : Fin N → F} (hz : ∀ i, i.val < p.zeros → c i = 0) :
    2 * (disagreementsOutside (p.erasures E) (p.pad w) c).card + (p.erasures E).card ≤ p.parity ↔
      2 * (disagreementsOutside E w (p.project c)).card + E.card ≤ n - k := by
  rw [p.card_disagreementsOutside_pad E w hz, p.card_erasures]
  have := p.sent_le
  omega

variable [Field F] {x : Fin N → F}

/-- Puncturing preserves the evaluation polynomial on retained points. -/
private theorem restore_mem {c : Fin N → F} (hc : c ∈ reedSolomon x (N - p.parity))
    (hz : ∀ i : Fin N, i.val < p.zeros → c i = 0) :
    p.restore (p.project c) ∈ reedSolomon (x ∘ Fin.castLE p.length_le) (N - p.parity) := by
  obtain ⟨q, hq, eq⟩ := mem_reedSolomon.mp hc
  rw [p.restore_project hz, ← eq]
  exact eval_mem_reedSolomon _ hq

variable [DecidableEq F]

/-- A systematic family in the shortened subcode achieves the Singleton bound after
any number of trailing parity symbols are punctured. -/
theorem minDist_project (hx : Function.Injective (x ∘ Fin.castLE p.length_le)) (hk : 0 < k)
    {enc : (Fin k → F) → Fin N → F} (hc : ∀ m, enc m ∈ reedSolomon x (N - p.parity))
    (hz : ∀ m i, i.val < p.zeros → enc m i = 0)
    (hs : ∀ m i, p.project (enc m) (Fin.castLE p.data_le i) = m i) :
    minDist (Set.range (fun m => p.project (enc m))) = ((n - k + 1 : ℕ) : ℕ∞) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hd : p.zeros + n - (N - p.parity) = n - k := by
    unfold zeros
    have := p.fits
    have := p.data_le
    omega
  have upper := minDist_range_le_of_systematic (enc := fun m => p.project (enc m))
    (Fin.castLE p.data_le) hs
  rw [Fintype.card_fin, Fintype.card_fin] at upper
  refine le_antisymm upper ?_
  rw [← hd]
  have lower := le_minDist_reedSolomon hx (N - p.parity)
  rw [Fintype.card_fin] at lower
  exact lower.trans ((le_minDist_shorten _ (Fin.natAddEmb p.zeros)).trans
    (minDist_anti (Set.range_subset_iff.mpr fun m =>
      (mem_shorten _ _ _).mpr (p.restore_mem (hc m) (hz m)))))

/-- Accept a Berlekamp–Welch result only with the required zero prefix and message. -/
@[expose] def Decoded (x : Fin N → F) (w : Fin n → F) (m : Fin k → F) : Prop :=
  ∃ c, berlekampWelchEval (x ∘ Fin.castLE p.length_le) ((n - k) / 2) (N - p.parity)
      (p.restore w) = some c ∧
    (∀ i : Fin p.zeros, c (Fin.castAdd n i) = 0) ∧
    ∀ j : Fin k, c (Fin.natAdd p.zeros (Fin.castLE p.data_le j)) = m j

/-- The acceptance test is exact at the transmitted unique-decoding radius. -/
theorem decoded_iff (hx : Function.Injective (x ∘ Fin.castLE p.length_le)) {c : Fin N → F}
    (hc : c ∈ reedSolomon x (N - p.parity)) (hz : ∀ i, i.val < p.zeros → c i = 0)
    {m : Fin k → F} (hs : ∀ i, p.project c (Fin.castLE p.data_le i) = m i) (w : Fin n → F) :
    p.Decoded x w m ↔ hammingDist w (p.project c) ≤ (n - k) / 2 :=
  berlekampWelchEval_shortened_iff hx p.budget
    p.data_le (by unfold zeros; have := p.fits; omega) (p.restore_mem hc hz) hs w

/-- Recover the full word from transmitted errors and erasures. Only errors and erasures
among the transmitted positions count against the remaining `n - k` parity symbols. -/
theorem erasureBMDecode_project {b : ℕ} (hne : ∀ i, x i ≠ 0) (hx : Function.Injective x)
    {c : Fin N → F} (hc : ∀ j < p.parity, ∑ i, c i * x i ^ (b + j) = 0)
    (hz : ∀ i, i.val < p.zeros → c i = 0) {w : Fin n → F} {E : Finset (Fin n)}
    (h : 2 * (disagreementsOutside E w (p.project c)).card + E.card ≤ n - k) :
    erasureBMDecode x b p.parity (p.erasures E) (p.pad w) = c := by
  rw [pad_eq_extend]
  exact erasureBMDecode_eq_of_shorten hne hx (Fin.castLEEmb p.length_le) (Fin.natAddEmb p.zeros)
    (E := E) hc (p.restore_project hz) (by
      have := p.fits
      have := p.sent_le
      have := p.data_le
      unfold zeros
      omega)

end ReedSolomonLayout

end Cslib.Code
