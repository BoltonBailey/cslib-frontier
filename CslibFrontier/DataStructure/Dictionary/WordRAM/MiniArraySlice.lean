/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Query
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Nibble-Aligned Variable-Length `MiniArray` Packing and `O(1)` Word-RAM Slice Access

This module implements pure nibble-aligned bit-packing of `MiniArray ℕ G` (`packDelim4`,
`packData4`, `packCombined4`), together with `O(1)` Word-RAM sub-chunk lookup
(`readSubChunkGenProg`) and in-word splice update (`spliceSubChunkGenProg`) backed by precomputed
Four-Russians lookup tables (`FourRussiansProg`), as an intermediate building block toward
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (`#5186`).

## Main definitions

* `nibblePref`: prefix sum `∑ j < m, nibbleSize (A.data j)` of 4-bit nibble widths in a
  `MiniArray ℕ G`.
* `packDelim4`, `packData4`, `packCombined4`: unary delimiter word, concatenated 4-bit nibble
  payload word, and single-word combined encoding `packDelim4 A ||| (packData4 A <<< (G + nib))`.
* `spliceSubChunkWords`: pure `O(1)` bitwise shift-and-mask update of `(packDelim4 A, packData4 A)`.
* `SubChunkReadInput`, `subChunkReadWords`, `SubChunkSpliceInput`, `subChunkSpliceWords`:
  `word_enc_structure` wire descriptors for sub-chunk read and splice operations.
* `readSubChunkGenProg`, `spliceSubChunkGenProg`: `O(1)` Word-RAM sub-chunk read (`≤ 4` memory
  charges) and splice (`≤ 8` memory charges) subroutines using `lookupSelect1Prog` and
  `nibbleSizeGenProg`.

## Main results

* `lt_two_pow_four_mul_nibbleSize`, `four_mul_nibbleSize_le`, `nibbleSize_le_of_lt_two_pow`:
  4-bit nibble width bounds for `FourRussians.nibbleSize`.
* `packDelim4_lt`, `packData4_lt`, `packCombined4_lt`, `split_packCombined4_eq`: size and
  delimiter/payload splitting bounds for packed `MiniArray`s.
* `select1_packDelim4_eq`, `select1Entry_packCombined4_eq`: `select1` recovery of delimiter
  positions in `packDelim4` and `packCombined4`.
* `extractSubChunkEntry_eq`, `packDelim4_splice_eq`, `packData4_splice_eq`,
  `spliceSubChunkWords_eq`: pure functional correctness of `O(1)` nibble-packed extraction and
  point-update splicing.
* `realizesBounded_readSubChunkGen`, `realizesBounded_spliceSubChunkGen`: frontier-bounded
  `RealizesBounded .exact` (`¬ReadsWidth`) certificates.
* `framedTriple_readSubChunkGen`, `framedTriple_spliceSubChunkGen`, `readSubChunkGenProg_spec`,
  `spliceSubChunkGenProg_spec`: read-only (`∅`-frame) `Memory.FramedTriple` and pure functional
  specifications under `FRTablesRep`.

## Implementation notes

* `select1_packDelim4_eq` and `select1Entry_packCombined4_eq` share a single `select1Entry` recovery
  lemma parameterized by low-bit agreement with `packDelim4 A`, avoiding duplicate `select1`/rank
  bijections.
* `readSubChunkGenProg` and `spliceSubChunkGenProg` factor the two-branch predecessor delimiter
  query through `subChunkPrevPosProg` so `RealizesBounded` and `Memory.FramedTriple` proofs
  handle `i.val = 0` and `i.val ≠ 0` once.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

/-! ## Section 1: Pure Nibble-Aligned `MiniArray` Packing (`packDelim4`, `packData4`) -/

/-- Value bound `v < 2 ^ (4 * nibbleSize v)`. -/
theorem lt_two_pow_four_mul_nibbleSize (v : ℕ) : v < 2 ^ (4 * nibbleSize v) := by
  unfold nibbleSize
  split_ifs with hv
  · subst hv
    decide
  · have hlt : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two v
    exact hlt.trans_le (Nat.pow_le_pow_right two_pos (by omega))

/-- Nibble bit width `4 * nibbleSize v` is at most `0` when `v = 0` and `Nat.log 2 v + 4`
otherwise. -/
theorem four_mul_nibbleSize_le (v : ℕ) :
    4 * nibbleSize v ≤ if v = 0 then 0 else Nat.log 2 v + 4 := by
  unfold nibbleSize
  split_ifs <;> omega

/-- Bit-width upper bound `v < 2 ^ a → 4 * nibbleSize v ≤ a + 3`. -/
theorem nibbleSize_le_of_lt_two_pow {v a : ℕ} (hv : v < 2 ^ a) :
    4 * nibbleSize v ≤ a + 3 := by
  by_cases hv0 : v = 0
  · subst hv0
    simp [nibbleSize]
  · have ha : 1 ≤ a := Nat.pos_of_ne_zero fun h => by
      subst h
      omega
    have hlg : Nat.log 2 v ≤ a - 1 := Nat.le_sub_one_of_lt (Nat.log_lt_of_lt_pow hv0 hv)
    have hdiv := Nat.div_le_div_right (c := 4) hlg
    unfold nibbleSize
    simp only [hv0, ↓reduceIte]
    omega

/-- Prefix sum `∑_{j < m} nibbleSize (A.data j)` of nibble counts in `A : MiniArray ℕ G`. -/
@[expose] def nibblePref {G : ℕ} (A : MiniArray ℕ G) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin G => j.val < m), nibbleSize (A.data j)

@[simp] theorem nibblePref_zero {G : ℕ} (A : MiniArray ℕ G) : nibblePref A 0 = 0 := by
  simp [nibblePref]

/-- Step identity for `nibblePref` at `j.val + 1`. -/
theorem nibblePref_succ {G : ℕ} (A : MiniArray ℕ G) (j : Fin G) :
    nibblePref A (j.val + 1) = nibblePref A j.val + nibbleSize (A.data j) := by
  unfold nibblePref
  have hfilt : Finset.univ.filter (fun k : Fin G => k.val < j.val + 1) =
      insert j (Finset.univ.filter (fun k : Fin G => k.val < j.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnmem : j ∉ Finset.univ.filter (fun k : Fin G => k.val < j.val) := by
    simp
  rw [hfilt, Finset.sum_insert hnmem, Nat.add_comm]

/-- Monotonicity of `nibblePref` in the prefix length `m`. -/
theorem nibblePref_mono {G : ℕ} (A : MiniArray ℕ G) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    nibblePref A m₁ ≤ nibblePref A m₂ := by
  unfold nibblePref
  exact Finset.sum_le_sum_of_subset fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega

/-- Full prefix `nibblePref A G` equals the total sum across all `j : Fin G`. -/
theorem nibblePref_full_eq_sum {G : ℕ} (A : MiniArray ℕ G) :
    nibblePref A G = ∑ j : Fin G, nibbleSize (A.data j) := by
  simp [nibblePref]

/-- `A.delimiterBits nibbleSize` equals `G + nibblePref A G`. -/
theorem delimiterBits_nibbleSize_eq {G : ℕ} (A : MiniArray ℕ G) :
    A.delimiterBits nibbleSize = G + nibblePref A G := by
  unfold MiniArray.delimiterBits
  rw [List.sum_ofFn, nibblePref_full_eq_sum]

private theorem foldr_or_testBit {α : Type} (f : α → ℕ) (l : List α) (b : ℕ) :
    (l.foldr (fun x acc => f x ||| acc) 0).testBit b = true ↔
      ∃ x ∈ l, (f x).testBit b = true := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Nat.testBit_or, ih]

private theorem foldr_or_lt_two_pow {α : Type} (f : α → ℕ) (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, f x < 2 ^ B) :
    l.foldr (fun x acc => f x ||| acc) 0 < 2 ^ B := by
  induction l with
  | nil => exact Nat.two_pow_pos B
  | cons x xs ih =>
    exact Nat.or_lt_two_pow (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Bit-packed delimiter word of `A : MiniArray ℕ G`: bit `j.val + nibblePref A (j.val + 1)` is set
for each `j : Fin G`. Matches `Metadata.MiniArray.delimiters A nibbleSize`. -/
@[expose] def packDelim4 {G : ℕ} (A : MiniArray ℕ G) : ℕ :=
  (List.finRange G).foldr (fun j acc => (1 <<< (j.val + nibblePref A (j.val + 1))) ||| acc) 0

/-- Bit-packed payload word of `A : MiniArray ℕ G`: places each `A.data j` (`< 2 ^ (4 * s_j)`) at
bit offset `4 * nibblePref A j.val`. -/
@[expose] def packData4 {G : ℕ} (A : MiniArray ℕ G) : ℕ :=
  (List.finRange G).foldr (fun j acc => (A.data j <<< (4 * nibblePref A j.val)) ||| acc) 0

private theorem delimPos_strictMono {G : ℕ} (A : MiniArray ℕ G) :
    StrictMono (fun j : Fin G => j.val + nibblePref A (j.val + 1)) := by
  intro i j hij
  dsimp only
  have hij_val : i.val + 1 ≤ j.val := Fin.lt_def.mp hij
  have hpref : nibblePref A (i.val + 1) ≤ nibblePref A (j.val + 1) :=
    nibblePref_mono A (by omega)
  omega

/-- Bit-width upper bound `packDelim4 A < 2 ^ (G + nibblePref A G)`. -/
theorem packDelim4_lt {G : ℕ} (A : MiniArray ℕ G) :
    packDelim4 A < 2 ^ (G + nibblePref A G) := by
  refine foldr_or_lt_two_pow _ _ _ fun j _ => ?_
  rw [Nat.one_shiftLeft]
  have hj := j.isLt
  have hle : nibblePref A (j.val + 1) ≤ nibblePref A G := nibblePref_mono A (by omega)
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

/-- Bit-level characterization of `packData4 A` on every entry `i : Fin G`. -/
theorem testBit_packData4 {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) {t : ℕ}
    (ht : t < 4 * nibbleSize (A.data i)) :
    (packData4 A).testBit (4 * nibblePref A i.val + t) = (A.data i).testBit t := by
  unfold packData4
  have h_other : ∀ j : Fin G, j ≠ i →
      (A.data j <<< (4 * nibblePref A j.val)).testBit (4 * nibblePref A i.val + t) = false := by
    intro j hji
    rw [Nat.testBit_shiftLeft]
    by_cases hge : 4 * nibblePref A i.val + t ≥ 4 * nibblePref A j.val
    · simp only [decide_eq_true hge, Bool.true_and]
      have hsub :
          4 * nibbleSize (A.data j) ≤ 4 * nibblePref A i.val + t - 4 * nibblePref A j.val := by
        rcases Nat.lt_trichotomy j.val i.val with hlt | heq | hgt
        · have hm := nibblePref_mono A (show j.val + 1 ≤ i.val by omega)
          rw [nibblePref_succ A j] at hm
          omega
        · exact absurd (Fin.ext heq) hji
        · have hm := nibblePref_mono A (show i.val + 1 ≤ j.val by omega)
          rw [nibblePref_succ A i] at hm
          omega
      exact Nat.testBit_lt_two_pow
        ((lt_two_pow_four_mul_nibbleSize (A.data j)).trans_le
          (Nat.pow_le_pow_right two_pos hsub))
    · simp [hge]
  have hi_true_iff : ((A.data i <<< (4 * nibblePref A i.val)).testBit
      (4 * nibblePref A i.val + t)) = (A.data i).testBit t := by
    rw [Nat.testBit_shiftLeft]
    simp
  rw [Bool.eq_iff_iff, foldr_or_testBit]
  refine ⟨fun ⟨j, _, hj⟩ => ?_, fun ht' => ⟨i, List.mem_finRange i, hi_true_iff ▸ ht'⟩⟩
  by_cases hji : j = i
  · subst hji
    exact hi_true_iff ▸ hj
  · exact absurd hj (by simp [h_other j hji])

/-- Bit-width upper bound `packData4 A < 2 ^ (4 * nibblePref A G)`. -/
theorem packData4_lt {G : ℕ} (A : MiniArray ℕ G) :
    packData4 A < 2 ^ (4 * nibblePref A G) := by
  refine foldr_or_lt_two_pow _ _ _ fun j _ => ?_
  rw [Nat.shiftLeft_eq]
  have hj := j.isLt
  have hle : nibblePref A (j.val + 1) ≤ nibblePref A G := nibblePref_mono A (by omega)
  rw [nibblePref_succ A j] at hle
  calc A.data j * 2 ^ (4 * nibblePref A j.val)
      < 2 ^ (4 * nibbleSize (A.data j)) * 2 ^ (4 * nibblePref A j.val) :=
        Nat.mul_lt_mul_of_pos_right (lt_two_pow_four_mul_nibbleSize (A.data j)) (Nat.two_pow_pos _)
    _ = 2 ^ (4 * nibbleSize (A.data j) + 4 * nibblePref A j.val) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (4 * nibblePref A G) := Nat.pow_le_pow_right two_pos (by omega)

/-- Bit `b` is set in `packDelim4 A` iff `b = j.val + nibblePref A (j.val + 1)` for some `j`. -/
theorem testBit_packDelim4 {G : ℕ} (A : MiniArray ℕ G) (b : ℕ) :
    (packDelim4 A).testBit b = true ↔ ∃ j : Fin G, j.val + nibblePref A (j.val + 1) = b := by
  unfold packDelim4
  rw [foldr_or_testBit]
  constructor
  · rintro ⟨j, _, hj⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hj
    exact ⟨j, by simpa using hj⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp

/-- All nibble prefixes of the all-zero `MiniArray` equal `0`. -/
theorem nibblePref_init_zero (G m : ℕ) :
    nibblePref (MiniArray.init 0 : MiniArray ℕ G) m = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

/-- Delimiter word of the all-zero `MiniArray` equals `2 ^ G - 1`. -/
theorem packDelim4_init_zero (G : ℕ) :
    packDelim4 (MiniArray.init 0 : MiniArray ℕ G) = 2 ^ G - 1 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hb : b < G
  · simp only [decide_eq_true hb]
    refine (testBit_packDelim4 _ b).mpr ⟨⟨b, hb⟩, ?_⟩
    rw [nibblePref_init_zero]
    simp
  · simp only [decide_eq_false hb, Bool.eq_false_iff]
    intro ht
    obtain ⟨j, hj⟩ := (testBit_packDelim4 _ b).mp ht
    rw [nibblePref_init_zero] at hj
    exact hb (hj ▸ j.isLt)

/-- Payload word of the all-zero `MiniArray` equals `0`. -/
theorem packData4_init_zero (G : ℕ) :
    packData4 (MiniArray.init 0 : MiniArray ℕ G) = 0 := by
  have hlt := packData4_lt (MiniArray.init 0 : MiniArray ℕ G)
  rw [nibblePref_init_zero, Nat.mul_zero, pow_zero] at hlt
  omega

/-- Combined single-word packing `packDelim4 A ||| (packData4 A <<< (G + nibblePref A G))` of a
small sub-array `A : MiniArray ℕ G` (`< 2 ^ (G + 5 * nibblePref A G)`). -/
@[expose] def packCombined4 {G : ℕ} (A : MiniArray ℕ G) : ℕ :=
  packDelim4 A ||| (packData4 A <<< (G + nibblePref A G))

/-- Bit-width upper bound `packCombined4 A < 2 ^ (G + 5 * nibblePref A G)`. -/
theorem packCombined4_lt {G : ℕ} (A : MiniArray ℕ G) :
    packCombined4 A < 2 ^ (G + 5 * nibblePref A G) := by
  unfold packCombined4
  refine Nat.or_lt_two_pow ?_ (shiftLeft_lt_two_pow_of_lt (packData4_lt A) (by omega))
  exact (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos (by omega))

/-- Exact splitting of `packCombined4 A` into `(packDelim4 A, packData4 A)` at bit position
`G + nibblePref A G`. -/
theorem split_packCombined4_eq {G : ℕ} (A : MiniArray ℕ G) :
    let L := G + nibblePref A G
    (packCombined4 A) &&& (2 ^ L - 1) = packDelim4 A ∧
      (packCombined4 A) >>> L = packData4 A := by
  intro L
  have hd := packDelim4_lt A
  have hcomb : packCombined4 A = packData4 A * 2 ^ L + packDelim4 A := by
    rw [Nat.add_comm, Nat.mul_comm]
    exact Nat.or_shiftLeft_eq_add_mul hd
  rw [hcomb, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have hP : 0 < 2 ^ L := Nat.two_pow_pos L
  generalize 2 ^ L = P at hd hP ⊢
  exact ⟨by stride_omega, by stride_omega⟩

private theorem select1Entry_of_delimBits {b G L : ℕ} (A : MiniArray ℕ G) (x : ℕ)
    (hL_lo : G + nibblePref A G ≤ L) (hL_hi : L ≤ b)
    (hbits : ∀ p < L, x.testBit p = (packDelim4 A).testBit p) (i : Fin G) :
    select1Entry b x i.val = i.val + nibblePref A (i.val + 1) := by
  set bit := i.val + nibblePref A (i.val + 1)
  set x' := x % 2 ^ b
  have hx' : x' < 2 ^ b := Nat.mod_lt x (Nat.two_pow_pos b)
  have hbit_L : bit < L := by
    have hi := i.isLt
    have hm := nibblePref_mono A (by omega : i.val + 1 ≤ G)
    omega
  have hbit_B : bit < b := hbit_L.trans_le hL_hi
  have hbits' : ∀ p < L, x'.testBit p = (packDelim4 A).testBit p := fun p hp => by
    rw [Nat.testBit_mod_two_pow, decide_eq_true (hp.trans_le hL_hi), Bool.true_and, hbits p hp]
  have ht : x'.testBit bit = true := by
    rw [hbits' bit hbit_L, testBit_packDelim4]
    exact ⟨i, rfl⟩
  have hrank : FourRussians.rank1 b ⟨x', hx'⟩ ⟨bit, hbit_B.trans (Nat.lt_succ_self b)⟩ = i.val := by
    rw [FourRussians.rank1_eq_sum_testBit]
    have hsum_card : ∑ p ∈ Finset.range bit, (x'.testBit p).toNat =
        ((Finset.range bit).filter (fun p => (packDelim4 A).testBit p = true)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hbits' p ((Finset.mem_range.mp hp).trans hbit_L)]
      cases (packDelim4 A).testBit p <;> rfl
    rw [hsum_card]
    refine (Finset.card_bij (fun k _ => k + nibblePref A (k + 1)) ?_ ?_ ?_).symm.trans
      (Finset.card_range i.val)
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr
            (delimPos_strictMono A (show (⟨k, hk.trans i.isLt⟩ : Fin G) < i from hk)),
          (testBit_packDelim4 A _).mpr ⟨⟨k, hk.trans i.isLt⟩, rfl⟩⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      exact congrArg Fin.val ((delimPos_strictMono A).injective
        (a₁ := ⟨k₁, hk₁.trans i.isLt⟩) (a₂ := ⟨k₂, hk₂.trans i.isLt⟩) heq)
    · intro p hp
      obtain ⟨hplt, hpt⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_range] at hplt
      obtain ⟨j, hj⟩ := (testBit_packDelim4 A p).mp hpt
      refine ⟨j.val, Finset.mem_range.mpr ?_, hj⟩
      by_contra hle
      have hm := (delimPos_strictMono A).monotone (Fin.le_def.mpr (not_lt.mp hle))
      omega
  have hsel := select1Entry_rank1_of_testBit hx' hbit_B ht
  have hmod : select1Entry b x' i.val = select1Entry b x i.val := by
    unfold select1Entry
    simp only [x', Nat.mod_mod]
  rw [← hmod]
  rwa [hrank] at hsel

/-- Under `G + nibblePref A G ≤ b`, `select1Entry b (packDelim4 A) i.val` equals the delimiter
position `i.val + nibblePref A (i.val + 1)`. -/
theorem select1_packDelim4_eq {b G : ℕ} (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ b)
    (i : Fin G) :
    select1Entry b (packDelim4 A) i.val = i.val + nibblePref A (i.val + 1) :=
  select1Entry_of_delimBits A (packDelim4 A) hfit le_rfl (fun _ _ => rfl) i

/-- Under `G + nibblePref A G ≤ b`, `select1Entry b (packCombined4 A) i.val` equals the delimiter
position `i.val + nibblePref A (i.val + 1)`, because `(packData4 A) <<< (G + nibblePref A G)`
adds zero set bits below `G + nibblePref A G` and `select1Entry` reduces modulo `2 ^ b`. -/
theorem select1Entry_packCombined4_eq {b G : ℕ} (A : MiniArray ℕ G)
    (hfit : G + nibblePref A G ≤ b) (i : Fin G) :
    select1Entry b (packCombined4 A) i.val = i.val + nibblePref A (i.val + 1) := by
  refine select1Entry_of_delimBits A (packCombined4 A) le_rfl hfit (fun p hp => ?_) i
  unfold packCombined4
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hnge : ¬(p ≥ G + nibblePref A G) := not_le.mpr hp
  simp only [decide_eq_false hnge, Bool.false_and, Bool.or_false]

/-- `extractSubChunkEntry` recovers `A.read i` (`= A.data i`) identically for every `i : Fin G`. -/
theorem extractSubChunkEntry_eq {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) :
    let pPrev := if i.val = 0 then 0 else (i.val - 1) + nibblePref A i.val + 1
    let pCur := i.val + nibblePref A (i.val + 1)
    extractSubChunkEntry (packData4 A) i.val pPrev pCur = A.read i := by
  intro pPrev pCur
  have hpPrev_sub : pPrev - i.val = nibblePref A i.val := by
    dsimp only [pPrev]
    split_ifs with h0
    · rw [h0, nibblePref_zero]
    · omega
  have hpCur_sub : pCur - i.val - nibblePref A i.val = nibbleSize (A.data i) := by
    dsimp only [pCur]
    rw [nibblePref_succ A i]
    omega
  unfold extractSubChunkEntry MiniArray.read
  dsimp only
  rw [hpPrev_sub, hpCur_sub]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases ht : t < 4 * nibbleSize (A.data i)
  · simp only [decide_eq_true ht, Bool.and_true]
    exact testBit_packData4 A i ht
  · simp only [decide_eq_false ht, Bool.and_false]
    exact (Nat.testBit_lt_two_pow
      ((lt_two_pow_four_mul_nibbleSize (A.data i)).trans_le
        (Nat.pow_le_pow_right two_pos (not_lt.mp ht)))).symm

/-- Pure `O(1)` bitwise splice updating entry `i` to `newVal` in `(delimWord, dataWord)`. -/
@[expose] def spliceSubChunkWords (delimWord dataWord iVal pPrev pCur newVal : ℕ) : ℕ × ℕ :=
  let sNew := nibbleSize newVal
  let start4 := 4 * (pPrev - iVal)
  let end4 := 4 * (pCur - iVal)
  let delimLow := delimWord &&& (2 ^ pPrev - 1)
  let delimHigh := delimWord >>> (pCur + 1)
  let delimNew := delimLow ||| (1 <<< (pPrev + sNew)) ||| (delimHigh <<< (pPrev + sNew + 1))
  let dataLow := dataWord &&& (2 ^ start4 - 1)
  let dataHigh := dataWord >>> end4
  let dataNew := dataLow ||| (newVal <<< start4) ||| (dataHigh <<< (start4 + 4 * sNew))
  (delimNew, dataNew)

private theorem nibblePref_write_lt {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ) :
    ∀ m ≤ i.val, nibblePref (A.write i newVal) m = nibblePref A m := by
  intro m hm
  unfold nibblePref
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt := (Finset.mem_filter.mp hj).2
  have hji : j ≠ i := fun heq => absurd (heq ▸ hj_lt) (not_lt.mpr hm)
  dsimp only [MiniArray.write]
  rw [Function.update_of_ne hji]

private theorem nibblePref_write_gt {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ) :
    ∀ m, i.val < m →
      nibblePref (A.write i newVal) m + nibbleSize (A.data i) =
        nibblePref A m + nibbleSize newVal := by
  intro m hgt
  have hi_mem : i ∈ Finset.univ.filter (fun j : Fin G => j.val < m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
  have h_ai : (A.write i newVal).data i = newVal := A.read_write_same i newVal
  have h_rest : (∑ j ∈ (Finset.univ.filter (fun j : Fin G => j.val < m)).erase i,
      nibbleSize ((A.write i newVal).data j)) =
    ∑ j ∈ (Finset.univ.filter (fun j : Fin G => j.val < m)).erase i,
      nibbleSize (A.data j) :=
    Finset.sum_congr rfl fun j hj =>
      congrArg nibbleSize (A.read_write_of_ne (Finset.ne_of_mem_erase hj) newVal)
  unfold nibblePref
  rw [← Finset.add_sum_erase _ _ hi_mem,
    ← Finset.add_sum_erase _ (fun j => nibbleSize (A.data j)) hi_mem, h_ai, h_rest]
  omega

/-- Bit `x` of `packData4 B` is `1` iff `x` falls inside some entry `j`'s 4-bit-aligned payload
region and the corresponding bit of `B.data j` is `1`. -/
theorem testBit_packData4_iff {G : ℕ} (B : MiniArray ℕ G) (x : ℕ) :
    (packData4 B).testBit x = true ↔
      ∃ j : Fin G, 4 * nibblePref B j.val ≤ x ∧
        x < 4 * (nibblePref B j.val + nibbleSize (B.data j)) ∧
        (B.data j).testBit (x - 4 * nibblePref B j.val) = true := by
  constructor
  · intro hx
    unfold packData4 at hx
    obtain ⟨j, _, hj⟩ := (foldr_or_testBit _ _ _).mp hx
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hj
    have hlt_j : x - 4 * nibblePref B j.val < 4 * nibbleSize (B.data j) := by
      by_contra hge_s
      have hf := Nat.testBit_lt_two_pow
        ((lt_two_pow_four_mul_nibbleSize (B.data j)).trans_le
          (Nat.pow_le_pow_right two_pos (not_lt.mp hge_s)))
      rw [hj.2] at hf
      cases hf
    exact ⟨j, hj.1, by omega, hj.2⟩
  · rintro ⟨j, hge, hlt_j, hbit⟩
    have heq_x : x = 4 * nibblePref B j.val + (x - 4 * nibblePref B j.val) := by omega
    rw [heq_x, testBit_packData4 B j (by omega)]
    exact hbit

private theorem nibblePref_write_succ {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ) :
    nibblePref (A.write i newVal) (i.val + 1) = nibblePref A i.val + nibbleSize newVal := by
  rw [nibblePref_succ _ i, nibblePref_write_lt A i newVal i.val le_rfl]
  simp only [MiniArray.write, Function.update_self]

private theorem packDelim4_write_other_lt {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ)
    {b : ℕ} (hb : b < i.val + nibblePref A i.val) :
    (packDelim4 A).testBit b = (packDelim4 (A.write i newVal)).testBit b := by
  have hlt := nibblePref_write_lt A i newVal
  rw [Bool.eq_iff_iff, testBit_packDelim4, testBit_packDelim4]
  constructor <;> rintro ⟨j, hj⟩ <;>
  · have hji : j.val < i.val := by
      by_contra hge
      have hmA := nibblePref_mono A (by omega : i.val ≤ j.val + 1)
      have hmW := nibblePref_mono (A.write i newVal) (by omega : i.val ≤ j.val + 1)
      rw [hlt i.val le_rfl] at hmW
      omega
    refine ⟨j, ?_⟩
    first
    | (rw [hlt (j.val + 1) hji]
       exact hj)
    | (rw [hlt (j.val + 1) hji] at hj
       exact hj)

private theorem packDelim4_write_other_gt {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ)
    {b : ℕ} (hb : i.val + nibblePref A i.val + nibbleSize newVal + 1 ≤ b) :
    (packDelim4 A).testBit
        (b - (i.val + nibblePref A i.val + nibbleSize newVal + 1) +
          (i.val + nibblePref A i.val + nibbleSize (A.data i) + 1)) =
      (packDelim4 (A.write i newVal)).testBit b := by
  have hgt := nibblePref_write_gt A i newVal
  rw [Bool.eq_iff_iff, testBit_packDelim4, testBit_packDelim4]
  constructor <;> rintro ⟨j, hj⟩ <;>
  · have hji : i.val < j.val := by
      by_contra hle
      have hmA := nibblePref_mono A (by omega : j.val + 1 ≤ i.val + 1)
      have hmW := nibblePref_mono (A.write i newVal) (by omega : j.val + 1 ≤ i.val + 1)
      have hi1 := nibblePref_succ A i
      have hi' := nibblePref_write_succ A i newVal
      omega
    have hgtj := hgt (j.val + 1) (by omega)
    exact ⟨j, by omega⟩

/-- Bitwise delimiter update `(packDelim4 A &&& ...) ||| ...` equals
`packDelim4 (A.write i newVal)`. -/
theorem packDelim4_splice_eq {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ) :
    let pPrev := i.val + nibblePref A i.val
    let pCur := pPrev + nibbleSize (A.data i)
    let sNew := nibbleSize newVal
    ((packDelim4 A &&& (2 ^ pPrev - 1)) ||| (1 <<< (pPrev + sNew)) |||
        ((packDelim4 A >>> (pCur + 1)) <<< (pPrev + sNew + 1))) =
      packDelim4 (A.write i newVal) := by
  intro pPrev pCur sNew
  have hi' := nibblePref_write_succ A i newVal
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hb_lo : b < pPrev
  · simp only [decide_eq_true hb_lo, Bool.and_true, decide_eq_false (by omega : pPrev + sNew ≠ b),
      Bool.or_false, decide_eq_false (by omega : ¬(b ≥ pPrev + sNew + 1)), Bool.false_and]
    exact packDelim4_write_other_lt A i newVal hb_lo
  · by_cases hb_eq : b = pPrev + sNew
    · subst hb_eq
      simp only [decide_eq_false hb_lo, Bool.and_false, Bool.false_or,
        decide_eq_false (by omega : ¬(pPrev + sNew ≥ pPrev + sNew + 1))]
      refine ((testBit_packDelim4 (A.write i newVal) (pPrev + sNew)).mpr ⟨i, ?_⟩).symm
      dsimp only [pPrev]
      omega
    · have hne : pPrev + sNew ≠ b := Ne.symm hb_eq
      by_cases hb_hi : pPrev + sNew + 1 ≤ b
      · simp only [decide_eq_false hb_lo, Bool.and_false, decide_eq_false hne, Bool.false_or,
          decide_eq_true hb_hi, Bool.true_and]
        rw [Nat.add_comm (pCur + 1)]
        exact packDelim4_write_other_gt A i newVal hb_hi
      · simp only [decide_eq_false hb_lo, Bool.and_false, decide_eq_false hne, Bool.false_or,
          decide_eq_false hb_hi, Bool.false_and]
        symm
        rw [Bool.eq_false_iff]
        intro ht
        obtain ⟨j, hj⟩ := (testBit_packDelim4 (A.write i newVal) b).mp ht
        rcases Nat.lt_trichotomy j.val i.val with hlt_i | heq_i | hgt_i
        · have hm := nibblePref_mono (A.write i newVal) (by omega : j.val + 1 ≤ i.val)
          rw [nibblePref_write_lt A i newVal i.val le_rfl] at hm
          omega
        · rw [heq_i, hi'] at hj
          omega
        · have hm := nibblePref_mono (A.write i newVal) (by omega : i.val + 1 ≤ j.val + 1)
          rw [hi'] at hm
          omega

private theorem packData4_write_other_lt {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ)
    {b : ℕ} (hb : b < 4 * nibblePref A i.val) :
    (packData4 A).testBit b = (packData4 (A.write i newVal)).testBit b := by
  have hlt := nibblePref_write_lt A i newVal
  rw [Bool.eq_iff_iff, testBit_packData4_iff, testBit_packData4_iff]
  refine exists_congr fun j => ?_
  by_cases hji : j.val < i.val
  · have hdata : (A.write i newVal).data j = A.data j :=
      A.read_write_of_ne (Fin.ne_of_val_ne hji.ne) newVal
    rw [hlt j.val hji.le, hdata]
  · have hmA := nibblePref_mono A (not_lt.mp hji)
    have hmW := nibblePref_mono (A.write i newVal) (not_lt.mp hji)
    rw [hlt i.val le_rfl] at hmW
    exact iff_of_false (fun h => by omega) (fun h => by omega)

private theorem packData4_write_other_gt {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ)
    {b : ℕ} (hb : 4 * nibblePref A i.val + 4 * nibbleSize newVal ≤ b) :
    (packData4 A).testBit
        (4 * (nibblePref A i.val + nibbleSize (A.data i)) +
          (b - (4 * nibblePref A i.val + 4 * nibbleSize newVal))) =
      (packData4 (A.write i newVal)).testBit b := by
  have hgt := nibblePref_write_gt A i newVal
  rw [Bool.eq_iff_iff, testBit_packData4_iff, testBit_packData4_iff]
  refine exists_congr fun j => ?_
  by_cases hji : i.val < j.val
  · have hdata : (A.write i newVal).data j = A.data j :=
      A.read_write_of_ne (Fin.ne_of_val_ne hji.ne') newVal
    have hgtj := hgt j.val hji
    rw [hdata, show 4 * (nibblePref A i.val + nibbleSize (A.data i)) +
        (b - (4 * nibblePref A i.val + 4 * nibbleSize newVal)) -
        4 * nibblePref A j.val = b - 4 * nibblePref (A.write i newVal) j.val by omega]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩⟩
  · have hmA := nibblePref_mono A (by omega : j.val + 1 ≤ i.val + 1)
    have hmW := nibblePref_mono (A.write i newVal) (by omega : j.val + 1 ≤ i.val + 1)
    rw [nibblePref_succ A j, nibblePref_succ A i] at hmA
    rw [nibblePref_succ (A.write i newVal) j, nibblePref_write_succ A i newVal] at hmW
    exact iff_of_false (fun h => by omega) (fun h => by omega)

/-- Bitwise payload update `(packData4 A &&& ...) ||| ...` equals `packData4 (A.write i newVal)`. -/
theorem packData4_splice_eq {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ) :
    let start4 := 4 * nibblePref A i.val
    let end4 := 4 * (nibblePref A i.val + nibbleSize (A.data i))
    let sNew := nibbleSize newVal
    ((packData4 A &&& (2 ^ start4 - 1)) ||| (newVal <<< start4) |||
        ((packData4 A >>> end4) <<< (start4 + 4 * sNew))) =
      packData4 (A.write i newVal) := by
  intro start4 end4 sNew
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hb_lo : b < start4
  · simp only [decide_eq_true hb_lo, Bool.and_true, decide_eq_false (by omega : ¬(b ≥ start4)),
      Bool.false_and, decide_eq_false (by omega : ¬(b ≥ start4 + 4 * sNew)), Bool.or_false]
    exact packData4_write_other_lt A i newVal hb_lo
  · have hge_lo : start4 ≤ b := not_lt.mp hb_lo
    by_cases hb_mid : b < start4 + 4 * sNew
    · simp only [decide_eq_false hb_lo, Bool.and_false, decide_eq_true hge_lo, Bool.true_and,
        decide_eq_false (by omega : ¬(b ≥ start4 + 4 * sNew)), Bool.false_and, Bool.false_or,
        Bool.or_false]
      have hi_data : (A.write i newVal).data i = newVal := A.read_write_same i newVal
      have hpref_i : nibblePref (A.write i newVal) i.val = nibblePref A i.val :=
        nibblePref_write_lt A i newVal i.val le_rfl
      have heq_b : b = 4 * nibblePref (A.write i newVal) i.val + (b - start4) := by
        dsimp only [start4]
        omega
      symm
      conv_lhs => rw [heq_b]
      rw [testBit_packData4 (A.write i newVal) i (by
        rw [hi_data]
        dsimp only [start4, sNew] at *
        omega), hi_data]
    · have hge_hi : start4 + 4 * sNew ≤ b := not_lt.mp hb_mid
      have hmid_false : newVal.testBit (b - start4) = false :=
        Nat.testBit_lt_two_pow ((lt_two_pow_four_mul_nibbleSize newVal).trans_le
          (Nat.pow_le_pow_right two_pos (by
            dsimp only [start4, sNew] at *
            omega)))
      simp only [decide_eq_false hb_lo, Bool.and_false, decide_eq_true hge_lo, Bool.true_and,
        hmid_false, decide_eq_true hge_hi, Bool.false_or]
      exact packData4_write_other_gt A i newVal hge_hi

/-- **Exact point-splice theorem (`spliceSubChunkWords_eq`)**: splicing `newVal` at index `i`
produces `(packDelim4 (A.write i newVal), packData4 (A.write i newVal))` in `O(1)` bitwise shifts
and masks. -/
theorem spliceSubChunkWords_eq {G : ℕ} (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ) :
    let pPrev := if i.val = 0 then 0 else (i.val - 1) + nibblePref A i.val + 1
    let pCur := i.val + nibblePref A (i.val + 1)
    spliceSubChunkWords (packDelim4 A) (packData4 A) i.val pPrev pCur newVal =
      (packDelim4 (A.write i newVal), packData4 (A.write i newVal)) := by
  intro pPrev pCur
  have hpPrev_eq : pPrev = i.val + nibblePref A i.val := by
    dsimp only [pPrev]
    split_ifs with h0
    · simp [h0]
    · omega
  have hpCur_eq : pCur = i.val + nibblePref A i.val + nibbleSize (A.data i) := by
    dsimp only [pCur]
    rw [nibblePref_succ A i]
    omega
  unfold spliceSubChunkWords
  dsimp only
  rw [hpPrev_eq, hpCur_eq]
  rw [show i.val + nibblePref A i.val - i.val = nibblePref A i.val by omega]
  rw [show i.val + nibblePref A i.val + nibbleSize (A.data i) - i.val =
    nibblePref A i.val + nibbleSize (A.data i) by omega]
  exact Prod.ext (packDelim4_splice_eq A i newVal) (packData4_splice_eq A i newVal)

/-! ## Section 2: `O(1)` Word-RAM Sub-Chunk Read and Splice -/

/-- Input record for `readSubChunkGenProg`. -/
structure SubChunkReadInput where
  /-- Four-Russians table parameters. -/
  frp : FRTablesParams
  /-- Bit-packed delimiter word `< frp.powB`. -/
  delimWord : ℕ
  /-- Bit-packed payload word. -/
  dataWord : ℕ
  /-- Sub-chunk entry index `iVal < frp.b`. -/
  iVal : ℕ
deriving Repr, DecidableEq

/-- Explicit 11-word encoding of `SubChunkReadInput`. -/
word_enc_structure subChunkReadWords : SubChunkReadInput where
  frp : frTablesParamsWords,
  delimWord : wordWords,
  dataWord : wordWords,
  iVal : wordWords

/-- Input record for `spliceSubChunkGenProg`. -/
structure SubChunkSpliceInput where
  /-- Sub-chunk read input (`frp`, `delimWord`, `dataWord`, `iVal`). -/
  rd : SubChunkReadInput
  /-- New value `< 2 ^ (4 * frp.b)` to splice at `iVal`. -/
  newVal : ℕ
deriving Repr, DecidableEq

/-- Explicit 12-word encoding of `SubChunkSpliceInput`. -/
word_enc_structure subChunkSpliceWords : SubChunkSpliceInput where
  rd : subChunkReadWords,
  newVal : wordWords

/-- `O(1)` Word-RAM subroutine computing the starting delimiter offset `iVal + nibblePref A iVal`
(`0` when `iVal = 0`, otherwise `select1Entry frp.b delimMasked (iVal - 1) + 1`). -/
def subChunkPrevPosProg : FRTablesParams × (ℕ × ℕ) → Memory.Prog ℕ
  | (frp, (delimMasked, iVal)) =>
    if iVal = 0 then pure 0
    else do
      let p0 ← lookupSelect1Prog (frp, (delimMasked, iVal - 1))
      if p0 < frp.b then pure (p0 + 1) else pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`subChunkPrevPosProg`. -/
theorem realizesBounded_subChunkPrevPos :
    RealizesBounded .exact subChunkPrevPosProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (frp, (delimMasked, iVal)) s =>
        frp.w = w ∧ frp.Valid s.frontier ∧ delimMasked < frp.powB ∧ iVal < frp.b)
      (fun _ _ => 0) := by
  realize [realizesBounded_lookupSelect1]
  all_goals (
    rcases d with ⟨frp, ⟨delimMasked, iVal⟩⟩
    dsimp only at *
    obtain ⟨hwEq, hv, hdm, hiv⟩ := h
    subst hwEq
    have := hv.b_pos
    have := hv.four_b_lt_w)
  all_goals first
    | omega
    | fits

/-- Read-only (`∅`-frame, `cost ≤ 2`) `Memory.FramedTriple` specification of `subChunkPrevPosProg`
under `FRTablesRep`. -/
theorem framedTriple_subChunkPrevPos {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b) (i : Fin G) :
    Memory.FramedTriple frp.w s (subChunkPrevPosProg (frp, (packDelim4 A, i.val))) 2 ∅
      fun pPrev t => t = s ∧ pPrev = i.val + nibblePref A i.val := by
  have hd_lt : packDelim4 A < frp.powB :=
    hv.powB_eq ▸ (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos hfit)
  by_cases hi0 : i.val = 0
  · unfold subChunkPrevPosProg
    dsimp only
    rw [ite_eq_left hi0]
    framed_triple
    exact ⟨rfl, by rw [hi0, nibblePref_zero, Nat.add_zero]⟩
  · have him1_lt : i.val - 1 < G := by omega
    have him1_lt_b : i.val - 1 < frp.b := by omega
    have hsel := (framedTriple_lookupSelect1 hv hrep hd_lt him1_lt_b).mono
      (Q' := fun res t => res = select1Entry frp.b (packDelim4 A) (i.val - 1) ∧ t = s)
      le_rfl fun _ _ h => ⟨h.2, h.1⟩
    have hsel_eq : select1Entry frp.b (packDelim4 A) (i.val - 1) =
        (i.val - 1) + nibblePref A i.val := by
      have hs := select1_packDelim4_eq (b := frp.b) A hfit ⟨i.val - 1, him1_lt⟩
      dsimp only at hs
      rwa [show i.val - 1 + 1 = i.val by omega] at hs
    have hp0_lt : (i.val - 1) + nibblePref A i.val < frp.b := by
      have hm := nibblePref_mono A i.isLt.le
      omega
    unfold subChunkPrevPosProg
    dsimp only
    rw [ite_eq_right hi0]
    refine Memory.FramedTriple.call_eq hsel (Set.empty_subset _) (c₂ := 0) ?_
    framed_triple [hsel_eq, hp0_lt]

/-- `O(1)` Word-RAM subroutine extracting `A.read i` from `(packDelim4 A, packData4 A)` via at
most two `lookupSelect1Prog` calls. -/
def readSubChunkGenProg (d : SubChunkReadInput) : Memory.Prog ℕ := do
  let delimMasked ← pure (d.delimWord &&& ((1 <<< d.frp.b) - 1))
  if d.iVal < d.frp.b then
    let pPrev ← subChunkPrevPosProg (d.frp, (delimMasked, d.iVal))
    let pCur ← lookupSelect1Prog (d.frp, (delimMasked, d.iVal))
    if d.iVal ≤ pPrev then
      if pPrev ≤ pCur then
        if pCur ≤ d.frp.b then
          let startNib ← pure (pPrev - d.iVal)
          let nibCnt ← pure (pCur - d.iVal - startNib)
          let start4 ← pure (4 * startNib)
          let cnt4 ← pure (4 * nibCnt)
          let mask ← pure ((1 <<< cnt4) - 1)
          pure ((d.dataWord >>> start4) &&& mask)
        else pure 0
      else pure 0
    else pure 0
  else pure 0

/-- Frontier-bounded `RealizesBounded .exact` certificate for `readSubChunkGenProg`. -/
theorem realizesBounded_readSubChunkGen :
    RealizesBounded .exact readSubChunkGenProg subChunkReadWords (WordEncoding.encode (α := ℕ))
      (fun w d s => d.frp.w = w ∧ d.frp.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_subChunkPrevPos, realizesBounded_lookupSelect1]
  all_goals (
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have := hv.b_pos
    have := hv.four_b_lt_w
    have h1b : (1 <<< d.frp.b) = 2 ^ d.frp.b := by rw [Nat.shiftLeft_eq, one_mul]
    have hm_b : ∀ x, x &&& (1 <<< d.frp.b - 1) < d.frp.powB := fun x => by
      rw [h1b, hv.powB_eq]
      exact Nat.and_two_pow_sub_one_lt _ _
    have := hv.two_pow_b_lt_two_pow_w
    have := Nat.lt_two_pow_self (n := d.frp.b)
    try fits
    try unfold Fits)
  all_goals first
    | exact hv
    | exact hv.mono (Memory.frontier_le_clientState (w := 0) _ _)
    | exact hm_b _
    | (rw [h1b]
       exact Nat.one_le_two_pow)
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.one_le_two_pow)
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | omega

private theorem framedTriple_subChunkCurPos {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b) (i : Fin G) :
    Memory.FramedTriple frp.w s (lookupSelect1Prog (frp, (packDelim4 A, i.val))) 2 ∅
      fun pCur t => pCur = i.val + nibblePref A (i.val + 1) ∧ t = s := by
  have hi_lt_b : i.val < frp.b := i.isLt.trans_le (le_trans (Nat.le_add_right _ _) hfit)
  have hd_lt : packDelim4 A < 2 ^ frp.b :=
    (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos hfit)
  have hpCur_sel := select1_packDelim4_eq (b := frp.b) A hfit i
  exact (framedTriple_lookupSelect1 hv hrep (hv.powB_eq ▸ hd_lt) hi_lt_b).mono
    le_rfl fun _ _ ⟨ht, hr⟩ => ⟨hr.trans hpCur_sel, ht⟩

/-- `Memory.FramedTriple` specification for `readSubChunkGenProg` (`cost ≤ 4`, empty frame). -/
theorem framedTriple_readSubChunkGen {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b) (i : Fin G) :
    Memory.FramedTriple frp.w s
      (readSubChunkGenProg ⟨frp, packDelim4 A, packData4 A, i.val⟩) 4 ∅ fun res t =>
        t = s ∧ res = A.read i := by
  have hi_lt_b : i.val < frp.b := i.isLt.trans_le (le_trans (Nat.le_add_right _ _) hfit)
  have hd_lt : packDelim4 A < 2 ^ frp.b :=
    (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos hfit)
  have hmask_eq : packDelim4 A &&& ((1 <<< frp.b) - 1) = packDelim4 A := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hd_lt]
  have hpPrev_ft := (framedTriple_subChunkPrevPos hv hrep A hfit i).mono
    (Q' := fun pPrev t => pPrev = i.val + nibblePref A i.val ∧ t = s) le_rfl
    fun _ _ h => ⟨h.2, h.1⟩
  have hpCur_ft := framedTriple_subChunkCurPos hv hrep A hfit i
  have hle1 : i.val ≤ i.val + nibblePref A i.val := Nat.le_add_right _ _
  have hle2 : i.val + nibblePref A i.val ≤ i.val + nibblePref A (i.val + 1) := by
    rw [nibblePref_succ A i]
    omega
  have hpCur_le : i.val + nibblePref A (i.val + 1) ≤ frp.b := by
    have hm := nibblePref_mono A (by omega : i.val + 1 ≤ G)
    omega
  have hex := extractSubChunkEntry_eq A i
  dsimp only at hex
  unfold readSubChunkGenProg
  dsimp only
  rw [pure_bind, hmask_eq, ite_eq_left hi_lt_b]
  refine Memory.FramedTriple.call_eq hpPrev_ft (Set.empty_subset _) (c₂ := 2) ?_
  refine Memory.FramedTriple.call_eq hpCur_ft (Set.empty_subset _) (c₂ := 0) ?_
  framed_triple [hle1, hle2, hpCur_le]
  rw [Nat.one_shiftLeft]
  have h_eq : (packData4 A >>> (4 * (i.val + nibblePref A i.val - i.val))) &&&
      (2 ^ (4 * (i.val + nibblePref A (i.val + 1) - i.val -
        (i.val + nibblePref A i.val - i.val))) - 1) =
      extractSubChunkEntry (packData4 A) i.val
        (if i.val = 0 then 0 else (i.val - 1) + nibblePref A i.val + 1)
        (i.val + nibblePref A (i.val + 1)) := by
    unfold extractSubChunkEntry
    split_ifs with h0
    · simp [h0]
    · rw [show (i.val - 1) + nibblePref A i.val + 1 - i.val =
          i.val + nibblePref A i.val - i.val by omega]
  exact ⟨rfl, h_eq.trans hex⟩

/-- Pure `FRQuerySpec` corollary of `framedTriple_readSubChunkGen`. -/
theorem readSubChunkGenProg_spec {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b) (i : Fin G) :
    FRQuerySpec frp.w s
      (readSubChunkGenProg ⟨frp, packDelim4 A, packData4 A, i.val⟩) (A.read i) :=
  have hft := framedTriple_readSubChunkGen hv hrep A hfit i
  ⟨hft.validHistory, (clientResult_width frp.w _ _).symm.trans hft.post.2,
    (clientState_width frp.w _ _).symm.trans hft.post.1⟩

/-- `O(1)` Word-RAM subroutine splicing `newVal` at index `iVal` into `(delimWord, dataWord)`,
returning `(delimNew, dataNew)`. -/
def spliceSubChunkGenProg (d : SubChunkSpliceInput) : Memory.Prog (ℕ × ℕ) := do
  let b ← pure d.rd.frp.b
  let b4 ← pure (4 * b)
  let maskB ← pure ((1 <<< b) - 1)
  let mask4B ← pure ((1 <<< b4) - 1)
  let delimMasked ← pure (d.rd.delimWord &&& maskB)
  let dataMasked ← pure (d.rd.dataWord &&& mask4B)
  let valMasked ← pure (d.newVal &&& mask4B)
  if d.rd.iVal < b then
    let pPrev ← subChunkPrevPosProg (d.rd.frp, (delimMasked, d.rd.iVal))
    let pCur ← lookupSelect1Prog (d.rd.frp, (delimMasked, d.rd.iVal))
    let sNew ← nibbleSizeGenProg (d.rd.frp, valMasked)
    if sNew ≤ b then
      if d.rd.iVal ≤ pPrev then
        if pPrev ≤ pCur then
          if pCur < b then
            let newEnd ← pure (pPrev + sNew)
            if newEnd < b then
              let newNibEnd ← pure ((pPrev - d.rd.iVal) + sNew)
              if newNibEnd ≤ b then
                if valMasked < 1 <<< (4 * sNew) then
                  let start4 ← pure (4 * (pPrev - d.rd.iVal))
                  let end4 ← pure (4 * (pCur - d.rd.iVal))
                  let maskPPrev ← pure ((1 <<< pPrev) - 1)
                  let delimLow ← pure (delimMasked &&& maskPPrev)
                  let delimHigh ← pure (delimMasked >>> (pCur + 1))
                  let delimBit ← pure (1 <<< newEnd)
                  let delimSh ← pure (delimHigh <<< (newEnd + 1))
                  let delimNew ← pure ((delimLow ||| delimBit) ||| delimSh)
                  let maskStart4 ← pure ((1 <<< start4) - 1)
                  let dataLow ← pure (dataMasked &&& maskStart4)
                  let dataHigh ← pure (dataMasked >>> end4)
                  let valSh ← pure (valMasked <<< start4)
                  let highShAmt ← pure (start4 + 4 * sNew)
                  let remBound ← pure (1 <<< (b4 - highShAmt))
                  if dataHigh < remBound then
                    let dataSh ← pure (dataHigh <<< highShAmt)
                    let dataNew ← pure ((dataLow ||| valSh) ||| dataSh)
                    pure (delimNew, dataNew)
                  else pure (0, 0)
                else pure (0, 0)
              else pure (0, 0)
            else pure (0, 0)
          else pure (0, 0)
        else pure (0, 0)
      else pure (0, 0)
    else pure (0, 0)
  else pure (0, 0)

private theorem splice_or3_lt {a b c k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hc : c < 2 ^ k) :
    (a ||| b) ||| c < 2 ^ k :=
  Nat.or_lt_two_pow (Nat.or_lt_two_pow ha hb) hc

private theorem splice_mask_shr_sh_lt {x B p k w : ℕ} (h1 : B + k ≤ w) :
    ((x &&& (2 ^ B - 1)) >>> p) <<< k < 2 ^ w :=
  shiftLeft_lt_two_pow_of_lt (a := B) (by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_self _ _).trans_lt (Nat.and_two_pow_sub_one_lt _ _)) h1

/-- Frontier-bounded `RealizesBounded .exact` certificate for `spliceSubChunkGenProg`. -/
theorem realizesBounded_spliceSubChunkGen :
    RealizesBounded .exact spliceSubChunkGenProg subChunkSpliceWords
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => d.rd.frp.w = w ∧ d.rd.frp.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_subChunkPrevPos, realizesBounded_lookupSelect1,
    realizesBounded_nibbleSizeGen]
  all_goals (
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have := hv.b_pos
    have := hv.four_b_lt_w
    have hm_b : ∀ x, x &&& (2 ^ d.rd.frp.b - 1) < d.rd.frp.powB := fun x => by
      rw [hv.powB_eq]
      exact Nat.and_two_pow_sub_one_lt _ _
    try fits
    try unfold Fits
    try simp only [Nat.one_shiftLeft] at *)
  all_goals first
    | exact hv
    | exact hv.mono (Memory.frontier_le_clientState (w := 0) _ _)
    | exact (hv.mono (Memory.frontier_le_clientState (w := 0) _ _)).mono
        (Memory.frontier_le_clientState (w := 0) _ _)
    | exact hm_b _
    | exact Nat.one_le_two_pow
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | exact (splice_mask_shr_sh_lt (by omega)).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two hv.four_b_lt_w)
    | exact (shiftLeft_lt_two_pow_of_lt (by assumption) (by omega)).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two hv.four_b_lt_w)
    | (refine Nat.lt_trans ?_ (Nat.pow_lt_pow_right Nat.one_lt_two hv.four_b_lt_w)
       refine splice_or3_lt
         ((Nat.and_two_pow_sub_one_lt _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega))) ?_ ?_
       all_goals first
         | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
         | exact splice_mask_shr_sh_lt (by omega)
         | exact shiftLeft_lt_two_pow_of_lt (by assumption) (by omega))
    | omega

private theorem spliceSubChunk_dataHigh_lt {frp : FRTablesParams} {G : ℕ}
    (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ)
    (hfit' : G + nibblePref (A.write i newVal) G ≤ frp.b) :
    let start4 := 4 * nibblePref A i.val
    let end4 := 4 * (nibblePref A i.val + nibbleSize (A.data i))
    let highShAmt := start4 + 4 * nibbleSize newVal
    packData4 A >>> end4 < 2 ^ (4 * frp.b - highShAmt) := by
  intro start4 end4 highShAmt
  have hgt := nibblePref_write_gt A i newVal G i.isLt
  have hm := nibblePref_mono A (by omega : i.val + 1 ≤ G)
  rw [nibblePref_succ A i] at hm
  rw [Nat.shiftRight_eq_div_pow]
  refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos end4)).mpr ?_
  calc packData4 A < 2 ^ (4 * nibblePref A G) := packData4_lt A
    _ ≤ 2 ^ ((4 * frp.b - highShAmt) + end4) := Nat.pow_le_pow_right two_pos (by
        dsimp only [start4, end4, highShAmt]
        omega)
    _ = 2 ^ (4 * frp.b - highShAmt) * 2 ^ end4 := Nat.pow_add 2 _ _

private theorem spliceSubChunk_mask_and_bounds {frp : FRTablesParams} {G : ℕ}
    (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ)
    (hfit : G + nibblePref A G ≤ frp.b)
    (hfit' : G + nibblePref (A.write i newVal) G ≤ frp.b) :
    packDelim4 A &&& ((1 <<< frp.b) - 1) = packDelim4 A ∧
      packData4 A &&& ((1 <<< (4 * frp.b)) - 1) = packData4 A ∧
      newVal &&& ((1 <<< (4 * frp.b)) - 1) = newVal ∧
      nibbleSize newVal ≤ frp.b ∧
      i.val + nibblePref A i.val + nibbleSize newVal < frp.b ∧
      nibblePref A i.val + nibbleSize newVal ≤ frp.b ∧
      newVal < 1 <<< (4 * nibbleSize newVal) ∧
      newVal < 2 ^ (4 * frp.b) := by
  have hd_lt : packDelim4 A < 2 ^ frp.b :=
    (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos hfit)
  have hp_lt : packData4 A < 2 ^ (4 * frp.b) :=
    (packData4_lt A).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hm' := nibblePref_mono (A.write i newVal) (by omega : i.val + 1 ≤ G)
  have hpref_w := nibblePref_write_succ A i newVal
  have hval : newVal < 2 ^ (4 * frp.b) :=
    (lt_two_pow_four_mul_nibbleSize newVal).trans_le
      (Nat.pow_le_pow_right two_pos (by omega))
  refine ⟨?_, ?_, ?_, by omega, by omega, by omega,
    (Nat.one_shiftLeft (4 * nibbleSize newVal)).symm ▸ lt_two_pow_four_mul_nibbleSize newVal,
    hval⟩ <;>
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by assumption)]

/-- `Memory.FramedTriple` specification for `spliceSubChunkGenProg` (`cost ≤ 8`, empty frame). -/
theorem framedTriple_spliceSubChunkGen {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ)
    (hfit : G + nibblePref A G ≤ frp.b)
    (hfit' : G + nibblePref (A.write i newVal) G ≤ frp.b) :
    Memory.FramedTriple frp.w s
      (spliceSubChunkGenProg ⟨⟨frp, packDelim4 A, packData4 A, i.val⟩, newVal⟩) 8 ∅
      fun res t =>
        t = s ∧ res = (packDelim4 (A.write i newVal), packData4 (A.write i newVal)) := by
  have hi_lt_b : i.val < frp.b := i.isLt.trans_le (le_trans (Nat.le_add_right _ _) hfit)
  obtain ⟨hmD, hmP, hmV, hs_le, hnewEnd_lt, hnib_le, hval_lt, hval⟩ :=
    spliceSubChunk_mask_and_bounds A i newVal hfit hfit'
  have hpPrev_ft := (framedTriple_subChunkPrevPos hv hrep A hfit i).mono
    (Q' := fun pPrev t => pPrev = i.val + nibblePref A i.val ∧ t = s) le_rfl
    fun _ _ h => ⟨h.2, h.1⟩
  have hpCur_ft := framedTriple_subChunkCurPos hv hrep A hfit i
  have hnib_ft := (framedTriple_nibbleSizeGen hv hrep hval).mono
    (Q' := fun sNew t => sNew = nibbleSize newVal ∧ t = s) le_rfl
    fun _ _ h => ⟨h.2, h.1⟩
  have hpCur_lt : i.val + nibblePref A (i.val + 1) < frp.b := by
    have hm := nibblePref_mono A (by omega : i.val + 1 ≤ G)
    omega
  have hrem' : packData4 A >>> (4 * (i.val + nibblePref A (i.val + 1) - i.val)) <
      1 <<< (4 * frp.b - (4 * (i.val + nibblePref A i.val - i.val) + 4 * nibbleSize newVal)) := by
    rw [Nat.one_shiftLeft]
    simpa only [nibblePref_succ A i, Nat.add_sub_cancel_left] using
      spliceSubChunk_dataHigh_lt A i newVal hfit'
  unfold spliceSubChunkGenProg
  dsimp only
  simp only [pure_bind, hmD, hmP, hmV, ite_eq_left hi_lt_b]
  refine Memory.FramedTriple.call_eq hpPrev_ft (Set.empty_subset _) (c₂ := 6) ?_
  refine Memory.FramedTriple.call_eq hpCur_ft (Set.empty_subset _) (c₂ := 4) ?_
  refine Memory.FramedTriple.call_eq hnib_ft (Set.empty_subset _) (c₂ := 0) ?_
  framed_triple [hs_le, Nat.le_add_right i.val _,
    (nibblePref_succ A i).symm ▸ Nat.add_le_add_left (Nat.le_add_right _ _) i.val,
    hpCur_lt, hnewEnd_lt, by omega, hval_lt, hrem']
  refine ⟨rfl, ?_⟩
  simpa only [Nat.one_shiftLeft, spliceSubChunkWords, show (if i.val = 0 then 0 else
    (i.val - 1) + nibblePref A i.val + 1) = i.val + nibblePref A i.val by
      split_ifs with h0
      · simp [h0]
      · omega] using spliceSubChunkWords_eq A i newVal

/-- Pure correctness corollary of `framedTriple_spliceSubChunkGen`. -/
theorem spliceSubChunkGenProg_spec {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (A : MiniArray ℕ G) (i : Fin G) (newVal : ℕ)
    (hfit : G + nibblePref A G ≤ frp.b)
    (hfit' : G + nibblePref (A.write i newVal) G ≤ frp.b) :
    (Memory.spec frp.w).ValidHistory s ((Memory.spec frp.w).clientHistory s
      (spliceSubChunkGenProg ⟨⟨frp, packDelim4 A, packData4 A, i.val⟩, newVal⟩)) ∧
    (Memory.spec 0).clientResult s
      (spliceSubChunkGenProg ⟨⟨frp, packDelim4 A, packData4 A, i.val⟩, newVal⟩) =
      (packDelim4 (A.write i newVal), packData4 (A.write i newVal)) ∧
    (Memory.spec 0).clientState s
      (spliceSubChunkGenProg ⟨⟨frp, packDelim4 A, packData4 A, i.val⟩, newVal⟩) = s :=
  have hft := framedTriple_spliceSubChunkGen hv hrep A i newVal hfit hfit'
  ⟨hft.validHistory, (clientResult_width frp.w _ _).symm.trans hft.post.2,
    (clientState_width frp.w _ _).symm.trans hft.post.1⟩

/-! ## Section 3: Non-Vacuity Examples -/

/-- Non-vacuous concrete 64-bit (`b = 4`) check initializing Four-Russians lookup tables via
`initFRTablesGenProg`, verifying `packDelim4_init_zero` / `packData4_init_zero` /
`split_packCombined4_eq` / `select1Entry_packCombined4_eq` on `MiniArray.init 0`, splicing
entry `1` to `5`, and reading entry `1` back as `5`. -/
private example :
    let p : FRTablesParams := ⟨10, 0, 3, 9, 4, 16, 4, 64⟩
    let A0 : MiniArray ℕ 2 := MiniArray.init 0
    let A1 : MiniArray ℕ 2 := A0.write 1 5
    ∃ (t : Memory.State),
      p.Valid t.frontier ∧
      (packDelim4 A0 = 3 ∧ packData4 A0 = 0) ∧
      ((packCombined4 A0 &&& (2 ^ (2 + nibblePref A0 2) - 1)) = 3 ∧
        packCombined4 A0 >>> (2 + nibblePref A0 2) = 0) ∧
      select1Entry p.b (packCombined4 A0) 1 = 1 ∧
      select1Entry p.b (packCombined4 A1) 1 = 2 ∧
      (Memory.spec 0).clientResult t
        (spliceSubChunkGenProg ⟨⟨p, packDelim4 A0, packData4 A0, 1⟩, 5⟩) =
        (packDelim4 A1, packData4 A1) ∧
      (Memory.spec 0).clientState t
        (spliceSubChunkGenProg ⟨⟨p, packDelim4 A0, packData4 A0, 1⟩, 5⟩) = t ∧
      (Memory.spec 0).clientResult t
        (readSubChunkGenProg ⟨p, packDelim4 A1, packData4 A1, 1⟩) = 5 := by
  let p : FRTablesParams := ⟨10, 0, 3, 9, 4, 16, 4, 64⟩
  let s0 : Memory.State := ⟨fun _ => 0, 60⟩
  have hwf0 : Memory.WellFormed 64 s0 := ⟨by decide, fun _ => Nat.two_pow_pos 64⟩
  have hv0 : p.Valid s0.frontier :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩
  obtain ⟨_, t, _, _, _, _, hpost⟩ := (framedTriple_initFRTablesGen p s0 hwf0 hv0).exists_eq
  have hv_t : p.Valid t.frontier := hpost.frontier_eq ▸ hv0
  let A0 : MiniArray ℕ 2 := MiniArray.init 0
  let A1 : MiniArray ℕ 2 := A0.write 1 5
  have hpref0 : nibblePref A0 2 = 0 := nibblePref_init_zero 2 2
  have hpref1 : nibblePref A1 2 = 1 := by
    have h := nibblePref_write_succ A0 (⟨1, by decide⟩ : Fin 2) 5
    rw [nibblePref_init_zero] at h
    exact h
  have hfit0 : 2 + nibblePref A0 2 ≤ p.b := by
    rw [hpref0]
    decide
  have hfit1 : 2 + nibblePref (A0.write 1 5) 2 ≤ p.b := by
    rw [hpref1]
    decide
  obtain ⟨_, hsp_res, hsp_st⟩ := spliceSubChunkGenProg_spec hv_t hpost.rep A0 1 5 hfit0 hfit1
  have hrd := readSubChunkGenProg_spec hv_t hpost.rep A1 hfit1 1
  have hA1_read : A1.read 1 = 5 := by decide
  refine ⟨t, hv_t, ⟨packDelim4_init_zero 2, packData4_init_zero 2⟩, ?_, ?_, ?_, hsp_res, hsp_st,
    hrd.result_eq.trans hA1_read⟩
  · obtain ⟨hd, hp⟩ := split_packCombined4_eq A0
    exact ⟨hd.trans (packDelim4_init_zero 2), hp.trans (packData4_init_zero 2)⟩
  · refine (select1Entry_packCombined4_eq A0 hfit0 1).trans ?_
    rw [show A0 = MiniArray.init 0 from rfl, nibblePref_init_zero]
    simp
  · refine (select1Entry_packCombined4_eq A1 hfit1 1).trans ?_
    exact congrArg (1 + ·) hpref1

end Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice

end
