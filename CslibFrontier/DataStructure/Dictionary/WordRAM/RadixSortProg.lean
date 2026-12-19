/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CountingSort
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Ring

/-!
# Bit-Packed LSD Radix Sort and Sorted Adjacent-Duplicate Check on the Word RAM

Implements and certifies a reusable bit-packed LSD radix sort (`countingPassProg`,
`radixSortEvenProg`) and sorted adjacent-duplicate detector (`hasAdjDupProg`) over `Memory.Prog`
with `Realizes .exact` (`work = 0`) and `Memory.FramedTriple` guarantees.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.radixSortPasses`: iterated radix sort passes.
* `Cslib.DataStructure.Dictionary.WordRAM.RadixSortEnv`,
  `Cslib.DataStructure.Dictionary.WordRAM.KeyArrayEnv`: Word-RAM environment structures.
* `Cslib.DataStructure.Dictionary.WordRAM.extractPairs`: extract packed `(key, val)` pairs.
* `Cslib.DataStructure.Dictionary.WordRAM.RadixSortValid`,
  `Cslib.DataStructure.Dictionary.WordRAM.KeyArrayValid`: validity predicates.
* `Cslib.DataStructure.Dictionary.WordRAM.countingPassProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.radixSortEvenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.hasAdjDupProg`: `Memory.Prog` algorithms.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.radixSortPasses_perm_and_sorted`: permutation and
  sortedness of `radixSortPasses`.
* `Cslib.DataStructure.Dictionary.WordRAM.sorted_perm_eq_orderEmbOfFin`: canonical order
  identification for duplicate-free sorted lists.
* `Cslib.DataStructure.Dictionary.WordRAM.countingPassProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_countingPassProg`: framed triple and exact
  realization for `countingPassProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.radixSortEvenProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_radixSortEvenProg`: framed triple and exact
  realization for `radixSortEvenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.hasAdjDupProg_framedTriple`,
  `Cslib.DataStructure.Dictionary.WordRAM.realizes_hasAdjDupProg`: framed triple and exact
  realization for `hasAdjDupProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.RadixSortValid.bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.RadixSortValid.of_frontier`: region end bounds and
  frontier-preservation transport for `RadixSortValid`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Pure Counting Sort and LSD Radix Sort Specification -/

/-- `passes` rounds of LSD radix sort extracting `rB`-bit digits from LSB to MSB. -/
@[expose] def radixSortPasses (rB : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs => xs
  | p + 1, xs =>
      countingSortPure (2 ^ rB) (fun x : ℕ × ℕ => (x.1 / 2 ^ (p * rB)) % 2 ^ rB)
        (radixSortPasses rB p xs)

private theorem mod_pow_succ_mul (k rB p : ℕ) :
    k % 2 ^ ((p + 1) * rB) =
      ((k / 2 ^ (p * rB)) % 2 ^ rB) * 2 ^ (p * rB) + k % 2 ^ (p * rB) := by
  have hpow : 2 ^ ((p + 1) * rB) = 2 ^ rB * 2 ^ (p * rB) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.pow_add]
  have hmod := Nat.div_add_mod (k / 2 ^ (p * rB)) (2 ^ rB)
  have hdiv := Nat.div_add_mod k (2 ^ (p * rB))
  have hmul_lt : ((k / 2 ^ (p * rB)) % 2 ^ rB) * 2 ^ (p * rB) + k % 2 ^ (p * rB) <
      2 ^ ((p + 1) * rB) := by
    rw [hpow]
    stride_omega
  have hdiv_eq : k = 2 ^ ((p + 1) * rB) * (k / 2 ^ (p * rB) / 2 ^ rB) +
      (((k / 2 ^ (p * rB)) % 2 ^ rB) * 2 ^ (p * rB) + k % 2 ^ (p * rB)) := by
    calc k = 2 ^ (p * rB) * (k / 2 ^ (p * rB)) + k % 2 ^ (p * rB) := hdiv.symm
      _ = 2 ^ (p * rB) * (2 ^ rB * (k / 2 ^ (p * rB) / 2 ^ rB) + (k / 2 ^ (p * rB)) % 2 ^ rB) +
          k % 2 ^ (p * rB) := by rw [hmod]
      _ = 2 ^ ((p + 1) * rB) * (k / 2 ^ (p * rB) / 2 ^ rB) +
          (((k / 2 ^ (p * rB)) % 2 ^ rB) * 2 ^ (p * rB) + k % 2 ^ (p * rB)) := by
        rw [hpow]
        ring
  conv_lhs => rw [hdiv_eq, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hmul_lt

private theorem radixSortPasses_perm_and_mod (rB passes : ℕ) (xs : List (ℕ × ℕ)) :
    (radixSortPasses rB passes xs).Perm xs ∧
      (radixSortPasses rB passes xs).Pairwise
        (fun a b => a.1 % 2 ^ (passes * rB) ≤ b.1 % 2 ^ (passes * rB)) := by
  induction passes with
  | zero =>
    exact ⟨List.Perm.refl xs, List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => by
      simp [Nat.mod_one]⟩
  | succ p ih =>
    obtain ⟨hperm, hpair⟩ := ih
    let d : ℕ → ℕ := fun k => (k / 2 ^ (p * rB)) % 2 ^ rB
    refine ⟨(countingSortPure_perm (2 ^ rB) (fun x : ℕ × ℕ => d x.1) _
      fun x _ => Nat.mod_lt _ (Nat.two_pow_pos rB)).trans hperm, ?_⟩
    refine List.Pairwise.imp (fun {a b} hab => ?_)
      (countingSortPure_stable (2 ^ rB) (fun x : ℕ × ℕ => d x.1) hpair)
    rw [mod_pow_succ_mul a.1 rB p, mod_pow_succ_mul b.1 rB p]
    rcases hab with hlt_d | ⟨heq_d, hle_m⟩
    · stride_omega
    · rw [show (a.1 / 2 ^ (p * rB)) % 2 ^ rB = (b.1 / 2 ^ (p * rB)) % 2 ^ rB from heq_d]
      omega

/-- `radixSortPasses rB passes xs` permutes `xs` and sorts pairs in nondecreasing key order when
all keys have at most `passes * rB` bits. -/
theorem radixSortPasses_perm_and_sorted {rB passes : ℕ} (xs : List (ℕ × ℕ))
    (hb : ∀ x ∈ xs, x.1 < 2 ^ (passes * rB)) :
    (radixSortPasses rB passes xs).Perm xs ∧
      (radixSortPasses rB passes xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  obtain ⟨hp, hm⟩ := radixSortPasses_perm_and_mod rB passes xs
  refine ⟨hp, List.Pairwise.imp_of_mem (fun {a b} ha hbm hle => ?_) hm⟩
  have ha' : a.1 < 2 ^ (passes * rB) := hb a (hp.subset ha)
  have hb' : b.1 < 2 ^ (passes * rB) := hb b (hp.subset hbm)
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hle

/-- A duplicate-free sorted permutation of pairs `(x.1, f x)` for `x ∈ S` recovers the canonical
increasing enumeration `S.orderEmbOfFin hS`. -/
theorem sorted_perm_eq_orderEmbOfFin {U m : ℕ} {S : Finset (Fin U)} (hS : S.card = m)
    {f : Fin U → ℕ} {xs out : List (ℕ × ℕ)} (hl : xs.length = m)
    (hnd : (xs.map Prod.fst).Nodup) (hm : ∀ p ∈ xs, ∃ x ∈ S, p.1 = x.val ∧ p.2 = f x)
    (hp : out.Perm xs) (hs : out.Pairwise (fun a b => a.1 ≤ b.1)) :
    ∀ r : Fin m, out[r.val]'((hp.length_eq.trans hl) ▸ r.isLt) =
      ((S.orderEmbOfFin hS r).val, f (S.orderEmbOfFin hS r)) := by
  have hlen : out.length = m := hp.length_eq.trans hl
  have hnd_out : (out.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mpr hnd
  have hlt_out : out.Pairwise (fun a b => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem] at hs ⊢
    intro i j hi hj hij
    have hinj := List.nodup_iff_injective_getElem.mp hnd_out
    have hne_fin : (⟨i, by simp [hi]⟩ : Fin (out.map Prod.fst).length) ≠ ⟨j, by simp [hj]⟩ :=
      Fin.ne_of_val_ne hij.ne
    have hne : out[i].1 ≠ out[j].1 := by simpa using hinj.ne hne_fin
    have hle := hs i j hi hj hij
    omega
  have hmem (r : Fin m) : ∃ x ∈ S, (out[r.val]'(hlen ▸ r.isLt)).1 = x.val ∧
      (out[r.val]'(hlen ▸ r.isLt)).2 = f x :=
    hm _ (hp.subset (List.getElem_mem _))
  let g : Fin m → Fin U := fun r =>
    ⟨(out[r.val]'(hlen ▸ r.isLt)).1, Exists.elim (hmem r) fun x hx => hx.2.1 ▸ x.isLt⟩
  have hg_mem (r : Fin m) : g r ∈ S := by
    obtain ⟨x, hxS, hx1, _⟩ := hmem r
    rwa [show g r = x from Fin.ext hx1]
  let emb : Fin m ↪o Fin U := OrderEmbedding.ofStrictMono g fun a b hab => by
    rw [List.pairwise_iff_getElem] at hlt_out
    exact hlt_out a.val b.val (hlen ▸ a.isLt) (hlen ▸ b.isLt) hab
  have hsub : Finset.univ.map emb.toEmbedding ⊆ S :=
    Finset.subset_iff.mpr fun _ hx => by
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx
      exact hg_mem r
  have heq : Finset.univ.map emb.toEmbedding = S :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hS])
  have hemb_eq : emb = S.orderEmbOfFin hS := Finset.orderEmbOfFin_unique' hS fun r => by
    rw [← heq]
    exact Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩
  intro r
  obtain ⟨x, _, hx1, hx2⟩ := hmem r
  have hx_eq : x = S.orderEmbOfFin hS r :=
    Fin.ext (hx1.symm.trans (congrArg Fin.val (congrFun (congrArg DFunLike.coe hemb_eq) r)))
  exact Prod.ext (by rw [← hx_eq, hx1]) (by rw [← hx_eq, hx2])

/-! ## Environments, Regions, and Validity Predicates -/

/-- Environment parameters for bit-packed LSD radix sort. -/
structure RadixSortEnv where
  /-- Base address of the packed key array. -/
  keysBase : ℕ
  /-- Base address of the packed value array (unused when `valBits = 0`). -/
  valsBase : ℕ
  /-- Base address of the temporary packed key array. -/
  tmpKeysBase : ℕ
  /-- Base address of the temporary packed value array (unused when `valBits = 0`). -/
  tmpValsBase : ℕ
  /-- Base address of the packed bucket-count array. -/
  cntBase : ℕ
  /-- Word length of the packed bucket-count array (`packedWords (2 ^ radBits) cntBits w`). -/
  cntWords : ℕ
  /-- Number of `(key, val)` pairs to sort. -/
  len : ℕ
  /-- Bit-width per key (`≤ w`). -/
  keyBits : ℕ
  /-- Bit-width per value (`≤ w`). -/
  valBits : ℕ
  /-- Radix digit bit-width (`< w`). -/
  radBits : ℕ
  /-- Bit-width of bucket counters (`≤ w`, `len < 2 ^ cntBits`). -/
  cntBits : ℕ
  /-- Machine word width (`> 0`). -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 12-word encoding of `RadixSortEnv`. -/
word_enc_structure encRadixSortEnv : RadixSortEnv where
  keysBase : wordWords,
  valsBase : wordWords,
  tmpKeysBase : wordWords,
  tmpValsBase : wordWords,
  cntBase : wordWords,
  cntWords : wordWords,
  len : wordWords,
  keyBits : wordWords,
  valBits : wordWords,
  radBits : wordWords,
  cntBits : wordWords,
  w : wordWords

instance : WordEncoding RadixSortEnv := ⟨12, encRadixSortEnv⟩

/-- Environment parameters for checking adjacent duplicates in a packed key array. -/
structure KeyArrayEnv where
  /-- Base address of the packed key array. -/
  keysBase : ℕ
  /-- Number of keys in the array. -/
  len : ℕ
  /-- Bit-width per key (`≤ w`). -/
  keyBits : ℕ
  /-- Machine word width (`> 0`). -/
  w : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `KeyArrayEnv`. -/
word_enc_structure encKeyArrayEnv : KeyArrayEnv where
  keysBase : wordWords,
  len : wordWords,
  keyBits : wordWords,
  w : wordWords

instance : WordEncoding KeyArrayEnv := ⟨4, encKeyArrayEnv⟩

/-- Extract the logical list of `(key, val)` pairs from bit-packed arrays at `kb` and `vb`. -/
@[expose] def extractPairs (kb vb kB vB w len : ℕ) (m : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range len).map fun i => (readPacked kb kB w m i, readPacked vb vB w m i)

namespace RadixSortEnv

/-- Word region occupied by a `k`-bit packed array of length `e.len` starting at `b`. -/
@[expose, region_simps] def reg (e : RadixSortEnv) (b k : ℕ) : Set ℕ :=
  Set.Ico b (b + packedWords e.len k e.w)

/-- Word region occupied by the primary key array. -/
@[expose, region_simps] def keysReg (e : RadixSortEnv) : Set ℕ := e.reg e.keysBase e.keyBits

/-- Word region occupied by the temporary key array. -/
@[expose, region_simps] def tmpKeysReg (e : RadixSortEnv) : Set ℕ := e.reg e.tmpKeysBase e.keyBits

/-- Word region occupied by the primary value array (empty when `valBits = 0`). -/
@[expose, region_simps] def valsReg (e : RadixSortEnv) : Set ℕ :=
  if 0 < e.valBits then e.reg e.valsBase e.valBits else ∅

/-- Word region occupied by the temporary value array (empty when `valBits = 0`). -/
@[expose, region_simps] def tmpValsReg (e : RadixSortEnv) : Set ℕ :=
  if 0 < e.valBits then e.reg e.tmpValsBase e.valBits else ∅

/-- Word region occupied by the bucket-count array. -/
@[expose, region_simps] def cntReg (e : RadixSortEnv) : Set ℕ :=
  Set.Ico e.cntBase (e.cntBase + e.cntWords)

/-- Word region modified by a counting pass with direction `rev`. -/
@[expose, region_simps] def passReg (e : RadixSortEnv) (rev : ℕ) : Set ℕ :=
  (if rev = 0 then e.tmpKeysReg ∪ e.tmpValsReg else e.keysReg ∪ e.valsReg) ∪ e.cntReg

/-- Full working region of `radixSortEvenProg`. -/
@[expose, region_simps] def workReg (e : RadixSortEnv) : Set ℕ :=
  e.keysReg ∪ e.tmpKeysReg ∪ e.valsReg ∪ e.tmpValsReg ∪ e.cntReg

private def swap (e : RadixSortEnv) : RadixSortEnv :=
  { e with
    keysBase := e.tmpKeysBase
    valsBase := e.tmpValsBase
    tmpKeysBase := e.keysBase
    tmpValsBase := e.valsBase }

end RadixSortEnv

/-- Validity predicate for `countingPassProg` and `radixSortEvenProg` at word width `w`. -/
structure RadixSortValid (w : ℕ) (e : RadixSortEnv) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  w_eq : e.w = w
  /-- Key bit-width fits in a machine word. -/
  keyBits_le : e.keyBits ≤ w
  /-- Value bit-width fits in a machine word. -/
  valBits_le : e.valBits ≤ w
  /-- Radix digit bit-width is strictly smaller than `w` so `2 ^ radBits` fits in a word. -/
  radBits_lt : e.radBits < w
  /-- Counter bit-width fits in a machine word. -/
  cntBits_le : e.cntBits ≤ w
  /-- Array length is strictly below `2 ^ cntBits`. -/
  len_lt : e.len < 2 ^ e.cntBits
  /-- Count array word length matches `packedWords (2 ^ radBits) cntBits w`. -/
  cntWords_eq : e.cntWords = packedWords (2 ^ e.radBits) e.cntBits w
  /-- All five working regions lie below the memory frontier. -/
  work_lt : ∀ a ∈ e.workReg, a < s.frontier
  /-- All five working regions are pairwise disjoint. -/
  disj : List.Pairwise Disjoint [e.keysReg, e.tmpKeysReg, e.valsReg, e.tmpValsReg, e.cntReg]

/-- Validity predicate for `hasAdjDupProg` at word width `w`. -/
@[expose] def KeyArrayValid (w : ℕ) (e : KeyArrayEnv) (s : Memory.State) : Prop :=
  e.w = w ∧ 0 < w ∧ e.keyBits ≤ w ∧ Fits w e.len ∧
    e.keysBase + packedWords e.len e.keyBits w ≤ s.frontier

/-! ## `Memory.Prog` Implementations -/

private def countBody (x : (RadixSortEnv × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((e, sh), i) := x
  let k ← readPackedGenProg (((e.keysBase, 0), (e.keyBits, e.w)), i)
  let mask := (1 <<< e.radBits) - 1
  let b := (k >>> sh) &&& mask
  let c ← readPackedGenProg (((e.cntBase, 0), (e.cntBits, e.w)), b)
  writePackedGenProg ((((e.cntBase, 0), (e.cntBits, e.w)), b), c + 1)

private def prefixBody (x : (RadixSortEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((e, b), acc) := x
  let c ← readPackedGenProg (((e.cntBase, 0), (e.cntBits, e.w)), b)
  writePackedGenProg ((((e.cntBase, 0), (e.cntBits, e.w)), b), acc)
  pure (acc + c)

private def scatterBody (x : (RadixSortEnv × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((e, sh), i) := x
  let k ← readPackedGenProg (((e.keysBase, 0), (e.keyBits, e.w)), i)
  let mask := (1 <<< e.radBits) - 1
  let b := (k >>> sh) &&& mask
  let pos ← readPackedGenProg (((e.cntBase, 0), (e.cntBits, e.w)), b)
  writePackedGenProg ((((e.cntBase, 0), (e.cntBits, e.w)), b), pos + 1)
  writePackedGenProg ((((e.tmpKeysBase, 0), (e.keyBits, e.w)), pos), k)
  if 0 < e.valBits then
    let v ← readPackedGenProg (((e.valsBase, 0), (e.valBits, e.w)), i)
    writePackedGenProg ((((e.tmpValsBase, 0), (e.valBits, e.w)), pos), v)
  else
    pure ()

private def countingPassAuxProg (e : RadixSortEnv) (sh : ℕ) : Memory.Prog Unit := do
  fillConstProg e.cntBase 0 e.cntWords
  forRangeProg countBody (e, sh) e.len
  let _ ← forRangeFoldProg prefixBody e (1 <<< e.radBits) 0
  forRangeProg scatterBody (e, sh) e.len

/-- One counting-sort pass of `e.radBits` bits at bit offset `shift`, copying from primary arrays
to temporary arrays when `rev = 0` and in reverse when `rev ≠ 0`. -/
def countingPassProg (e : RadixSortEnv) (rev shift : ℕ) : Memory.Prog Unit :=
  if rev = 0 then countingPassAuxProg e shift else countingPassAuxProg e.swap shift

private def radixPairStepProg (x : RadixSortEnv × ℕ) : Memory.Prog ℕ := do
  let e := x.1
  let sh := x.2
  countingPassProg e 0 sh
  countingPassProg e 1 (sh + e.radBits)
  pure (sh + e.radBits + e.radBits)

/-- `2 * hp` rounds of bit-packed LSD radix sort using ping-pong passes in place. -/
def radixSortEvenProg (e : RadixSortEnv) (hp : ℕ) : Memory.Prog Unit := do
  let _ ← iterate radixPairStepProg e hp 0
  pure ()

private def hasAdjDupBody (x : (KeyArrayEnv × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((e, i), (prev, dup)) := x
  let cur ← readPackedGenProg (((e.keysBase, 0), (e.keyBits, e.w)), i + 1)
  let dup' := if prev = cur then 1 else dup
  pure (cur, dup')

/-- Return `1` if any adjacent keys in `e` are equal, and `0` otherwise. -/
def hasAdjDupProg (e : KeyArrayEnv) : Memory.Prog ℕ :=
  if e.len ≤ 1 then pure 0
  else do
    let prev0 ← readPackedGenProg (((e.keysBase, 0), (e.keyBits, e.w)), 0)
    let (_, dup) ← forRangeFoldProg hasAdjDupBody e (e.len - 1) (prev0, 0)
    pure dup

/-! ## Radix Sort Verification -/

private theorem RadixSortValid.w_pos {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) : 0 < w :=
  Nat.zero_lt_of_lt hv.radBits_lt

private theorem RadixSortValid.swap {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) : RadixSortValid w e.swap s := by
  refine ⟨hv.w_eq, hv.keyBits_le, hv.valBits_le, hv.radBits_lt, hv.cntBits_le,
    hv.len_lt, hv.cntWords_eq, fun a ha => hv.work_lt a ?_, ?_⟩
  · simp only [RadixSortEnv.workReg, RadixSortEnv.swap, RadixSortEnv.keysReg,
      RadixSortEnv.tmpKeysReg, RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg,
      RadixSortEnv.cntReg, RadixSortEnv.reg, Set.mem_union] at ha ⊢
    tauto
  · have hdisj := hv.disj
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at hdisj
    obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := hdisj
    simp only [RadixSortEnv.swap, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at *
    exact ⟨⟨h12.symm, h24, h23, h25⟩, ⟨h14, h13, h15⟩, ⟨h34.symm, h45⟩, h35⟩

private theorem RadixSortValid.disj_pairs {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) :
    Disjoint e.keysReg e.tmpKeysReg ∧ Disjoint e.keysReg e.valsReg ∧
    Disjoint e.keysReg e.tmpValsReg ∧ Disjoint e.keysReg e.cntReg ∧
    Disjoint e.tmpKeysReg e.valsReg ∧ Disjoint e.tmpKeysReg e.tmpValsReg ∧
    Disjoint e.tmpKeysReg e.cntReg ∧ Disjoint e.valsReg e.tmpValsReg ∧
    Disjoint e.valsReg e.cntReg ∧ Disjoint e.tmpValsReg e.cntReg := by
  have h := hv.disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true] at h
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := h
  exact ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩

private theorem RadixSortValid.disj_ico {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) :
    Disjoint (Set.Ico e.tmpKeysBase (e.tmpKeysBase + packedWords e.len e.keyBits w))
      (Set.Ico e.cntBase (e.cntBase + packedWords (2 ^ e.radBits) e.cntBits w)) ∧
    (0 < e.valBits →
      Disjoint (Set.Ico e.tmpKeysBase (e.tmpKeysBase + packedWords e.len e.keyBits w))
        (Set.Ico e.tmpValsBase (e.tmpValsBase + packedWords e.len e.valBits w)) ∧
      Disjoint (Set.Ico e.tmpValsBase (e.tmpValsBase + packedWords e.len e.valBits w))
        (Set.Ico e.cntBase (e.cntBase + packedWords (2 ^ e.radBits) e.cntBits w)) ∧
      Disjoint (Set.Ico e.valsBase (e.valsBase + packedWords e.len e.valBits w))
        (Set.Ico e.tmpKeysBase (e.tmpKeysBase + packedWords e.len e.keyBits w)) ∧
      Disjoint (Set.Ico e.valsBase (e.valsBase + packedWords e.len e.valBits w))
        (Set.Ico e.cntBase (e.cntBase + packedWords (2 ^ e.radBits) e.cntBits w))) := by
  have hdj := hv.disj_pairs
  have hw := hv.w_eq
  have hcw := hv.cntWords_eq
  refine ⟨by simpa only [RadixSortEnv.tmpKeysReg, RadixSortEnv.cntReg, RadixSortEnv.reg, hw, hcw]
      using hdj.2.2.2.2.2.2.1, fun hvB => ?_⟩
  refine ⟨by simpa only [RadixSortEnv.tmpKeysReg, RadixSortEnv.tmpValsReg, RadixSortEnv.reg, hvB,
      ↓reduceIte, hw] using hdj.2.2.2.2.2.1,
    by simpa only [RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, hvB, ↓reduceIte,
      hw, hcw] using hdj.2.2.2.2.2.2.2.2.2,
    by simpa only [RadixSortEnv.valsReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.reg, hvB, ↓reduceIte,
      hw] using hdj.2.2.2.2.1.symm,
    by simpa only [RadixSortEnv.valsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, hvB, ↓reduceIte,
      hw, hcw] using hdj.2.2.2.2.2.2.2.2.1⟩

/-- Region end-address bounds for every buffer in a valid `RadixSortEnv` state. -/
theorem RadixSortValid.bounds {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) :
    e.keysBase + packedWords e.len e.keyBits w ≤ s.frontier ∧
    e.tmpKeysBase + packedWords e.len e.keyBits w ≤ s.frontier ∧
    (0 < e.valBits → e.valsBase + packedWords e.len e.valBits w ≤ s.frontier) ∧
    (0 < e.valBits → e.tmpValsBase + packedWords e.len e.valBits w ≤ s.frontier) ∧
    e.cntBase + e.cntWords ≤ s.frontier := by
  have hw := hv.w_eq
  have hreg (b k : ℕ) (hsub : e.reg b k ⊆ e.workReg) :
      b + packedWords e.len k w ≤ s.frontier :=
    packedWords_add_le_of_subset (fun _ hm => hsub (by simpa only [RadixSortEnv.reg, hw] using hm))
      hv.work_lt
  refine ⟨hreg _ _ (fun _ h => by
      simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inl h)))),
    hreg _ _ (fun _ h => by
      simp only [RadixSortEnv.workReg, RadixSortEnv.tmpKeysReg, Set.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr h)))),
    fun hvB => hreg _ _ (fun _ h => by
      simp only [RadixSortEnv.workReg, RadixSortEnv.valsReg, hvB, ↓reduceIte, Set.mem_union]
      exact Or.inl (Or.inl (Or.inr h))),
    fun hvB => hreg _ _ (fun _ h => by
      simp only [RadixSortEnv.workReg, RadixSortEnv.tmpValsReg, hvB, ↓reduceIte, Set.mem_union]
      exact Or.inl (Or.inr h)),
    ico_add_le_of_subset (hv.cntWords_eq ▸ by simp [packedWords]) (fun _ h => Or.inr h) hv.work_lt⟩

/-- Transport `RadixSortValid` across an unchanged memory frontier. -/
theorem RadixSortValid.of_frontier {w : ℕ} {e : RadixSortEnv} {s t : Memory.State}
    (hv : RadixSortValid w e s) (hfr : t.frontier = s.frontier) : RadixSortValid w e t :=
  { hv with work_lt := fun a ha => hfr ▸ hv.work_lt a ha }

private theorem rad_fit_len {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) : Fits w e.len :=
  hv.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.cntBits_le)

private theorem digit_eq (k sh radBits : ℕ) :
    (k >>> sh) &&& ((1 <<< radBits) - 1) = (k / 2 ^ sh) % 2 ^ radBits := by
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private theorem extractPairs_congr {kb vb kB vB w len : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hk : ∀ a ∈ Set.Ico kb (kb + packedWords len kB w), m₁ a = m₂ a)
    (hv : 0 < vB → ∀ a ∈ Set.Ico vb (vb + packedWords len vB w), m₁ a = m₂ a)
    (hw : 0 < w) :
    extractPairs kb vb kB vB w len m₁ = extractPairs kb vb kB vB w len m₂ := by
  dsimp only [extractPairs]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  refine Prod.ext (readPacked_congr hw (fun a ha => hk a ha) hi) ?_
  rcases Nat.eq_zero_or_pos vB with rfl | hvB
  · rw [readPacked_zero_bits, readPacked_zero_bits]
  · exact readPacked_congr hw (fun a ha => hv hvB a ha) hi

private def countStepSafe (w : ℕ) (x : (RadixSortEnv × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let e := x.1.1
  let sh := x.1.2
  let i := x.2
  RadixSortValid w e s ∧ i < e.len ∧
    readPacked e.cntBase e.cntBits w s.mem
      ((readPacked e.keysBase e.keyBits w s.mem i >>> sh) &&& ((1 <<< e.radBits) - 1)) < e.len

private def prefixStepSafe (w : ℕ) (x : (RadixSortEnv × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((e, b), acc) := x
  RadixSortValid w e s ∧ b < 2 ^ e.radBits ∧
    acc + readPacked e.cntBase e.cntBits w s.mem b ≤ e.len

private def scatterStepSafe (w : ℕ) (x : (RadixSortEnv × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let e := x.1.1
  let sh := x.1.2
  let i := x.2
  RadixSortValid w e s ∧ i < e.len ∧
    readPacked e.cntBase e.cntBits w s.mem
      ((readPacked e.keysBase e.keyBits w s.mem i >>> sh) &&& ((1 <<< e.radBits) - 1)) < e.len

private theorem rad_read_key_cnt {w k b₀ : ℕ} {e : RadixSortEnv} {t : Memory.State}
    (hk : k < e.len) (hb₀ : b₀ < 2 ^ e.radBits) (hv : RadixSortValid w e t) :
    Memory.FramedTriple w t (readPackedGenProg (((e.keysBase, 0), e.keyBits, w), k)) 2 ∅
      (fun r t' => r = readPacked e.keysBase e.keyBits w t.mem k ∧ t' = t) ∧
    Memory.FramedTriple w t (readPackedGenProg (((e.cntBase, 0), e.cntBits, w), b₀)) 2 ∅
      (fun r t' => r = readPacked e.cntBase e.cntBits w t.mem b₀ ∧ t' = t) :=
  ⟨framedTriple_readPacked0 hv.w_pos hk hv.bounds.1,
   framedTriple_readPacked0 hv.w_pos hb₀ (hv.cntWords_eq ▸ hv.bounds.2.2.2.2)⟩

private theorem countStep_spec {w sh k : ℕ} {e : RadixSortEnv} {t : Memory.State}
    (hk : k < e.len) (hwt : Memory.WellFormed w t) (hv : RadixSortValid w e t)
    (hcnt_lt : readPacked e.cntBase e.cntBits w t.mem
      ((readPacked e.keysBase e.keyBits w t.mem k / 2 ^ sh) % 2 ^ e.radBits) + 1 ≤ e.len) :
    let b₀ := (readPacked e.keysBase e.keyBits w t.mem k / 2 ^ sh) % 2 ^ e.radBits
    Memory.FramedTriple w t (countBody ((e, sh), k)) 8 e.cntReg fun () t' =>
      t'.frontier = t.frontier ∧ Memory.WellFormed w t' ∧
      ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t'.mem b =
        if b = b₀ then readPacked e.cntBase e.cntBits w t.mem b₀ + 1
        else readPacked e.cntBase e.cntBits w t.mem b := by
  intro b₀
  have hw := hv.w_eq
  have hb_eq : (readPacked e.keysBase e.keyBits e.w t.mem k >>> sh) &&& ((1 <<< e.radBits) - 1) =
      b₀ := by rw [hw, digit_eq]
  have hbx : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨hk_spec, hc_spec⟩ := rad_read_key_cnt hk hbx hv
  have hfr_c : e.cntBase + packedWords (2 ^ e.radBits) e.cntBits w ≤ t.frontier :=
    hv.cntWords_eq ▸ hv.bounds.2.2.2.2
  have hw_spec := framedTriple_writePacked0 (S := e.cntReg) (s := t) (idx := b₀)
    (val := readPacked e.cntBase e.cntBits w t.mem b₀ + 1) hv.w_pos hv.cntBits_le hbx hwt hfr_c
    (hv.cntWords_eq ▸ fun a ha => by simpa [RadixSortEnv.cntReg] using ha)
  unfold countBody
  dsimp only
  rw [hw] at hb_eq ⊢
  refine (hk_spec.call (c₂ := 6) (Set.empty_subset _) fun k_r t₁ ⟨hk_r, ht₁⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  subst t₁
  rw [hk_r, hb_eq]
  refine hc_spec.call (c₂ := 4) (Set.empty_subset _) fun c_r t₂ ⟨hc_r, ht₂⟩ _ => ?_
  subst t₂
  rw [hc_r]
  refine hw_spec.mono le_rfl fun () t₃ ⟨_, ht₃⟩ => ?_
  subst ht₃
  refine ⟨rfl, ⟨hwt.frontier_fits, writePacked_lt_two_pow hv.cntBits_le hwt.mem_fits _ _⟩,
    fun b _ => ?_⟩
  by_cases heqb : b = b₀
  · subst heqb
    rw [readPacked_writePacked_self _ _ _ _ _ (lt_of_le_of_lt hcnt_lt hv.len_lt)]
    simp [b₀]
  · rw [ite_eq_right heqb, readPacked_writePacked_of_ne hv.w_pos _ heqb]

private theorem countingPass_count_spec {w sh : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : RadixSortValid w e s)
    (hzero : ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w s.mem b = 0) :
    let xs := extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s.mem
    let d : ℕ → ℕ := fun k => (k / 2 ^ sh) % 2 ^ e.radBits
    forRangeSafe countBody countStepSafe w (e, sh) e.len s ∧
    Memory.FramedTriple w s (forRangeProg countBody (e, sh) e.len) (8 * e.len) e.cntReg
      fun () t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t.mem b =
          (xs.filter fun x => decide (d x.1 = b)).length := by
  intro xs d
  have hdj := hv.disj_pairs
  have hw := hv.w_eq
  let inv (k : ℕ) (t : Memory.State) : Prop :=
    t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t.mem b =
      ((xs.take k).filter fun x => decide (d x.1 = b)).length
  refine forRangeProg_framed (bodySafe := countStepSafe) inv
    ⟨rfl, hwf, fun b hb => by simp [hzero b hb]⟩
    (fun k hk t ⟨htfr, hwt, hcnt⟩ hmod => ?_)
    fun t ⟨htfr, hwt, hcnt⟩ _ => ⟨htfr, hwt, fun b hb => by
      have hlen_le : xs.length ≤ e.len := by simp [xs, extractPairs]
      simpa only [List.take_of_length_le hlen_le] using hcnt b hb⟩
  have hk_keys : readPacked e.keysBase e.keyBits w t.mem k =
      readPacked e.keysBase e.keyBits w s.mem k :=
    readPacked_congr hv.w_pos (fun a ha => by
      have ha' : a ∈ e.keysReg := by simpa [RadixSortEnv.keysReg, RadixSortEnv.reg, hw] using ha
      exact hmod.mem_eq_of_disjoint hdj.2.2.2.1.symm
        (hv.work_lt a (by simp [RadixSortEnv.workReg, ha'])) ha') hk
  have hxs_len : xs.length = e.len := by simp [xs, extractPairs]
  let b₀ := d (xs[k]'(by omega)).1
  have hbx : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb₀_eq : (readPacked e.keysBase e.keyBits w t.mem k / 2 ^ sh) % 2 ^ e.radBits = b₀ := by
    rw [hk_keys]
    simp [b₀, xs, extractPairs, d]
  have hcnt_lt : readPacked e.cntBase e.cntBits w t.mem b₀ + 1 ≤ e.len := by
    rw [hcnt _ hbx]
    have hlen : ((xs.take (k + 1)).filter fun x => decide (d x.1 = b₀)).length ≤ xs.length :=
      (List.length_filter_le _ _).trans (List.length_take_le' _ _)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.filter_append] at hlen
    simp only [b₀, List.filter_cons, decide_true, List.filter_nil, ↓reduceIte,
      List.length_append, List.length_singleton, hxs_len] at hlen
    exact hlen
  have hb_dig : (readPacked e.keysBase e.keyBits w t.mem k >>> sh) &&& ((1 <<< e.radBits) - 1) =
      b₀ := by rw [digit_eq, hb₀_eq]
  refine ⟨⟨hv.of_frontier htfr, hk,
    by
      dsimp only [countStepSafe]
      rw [hb_dig]
      exact hcnt_lt⟩, ?_⟩
  refine (countStep_spec hk hwt (hv.of_frontier htfr) (hb₀_eq ▸ hcnt_lt)).mono le_rfl
    fun () t' ⟨ht'fr, hwt', hcnt'⟩ => ⟨ht'fr.trans htfr, hwt', fun b hb => ?_⟩
  rw [hcnt' b hb, hb₀_eq, List.take_add_one, List.getElem?_eq_getElem (by omega),
    Option.toList_some, List.filter_append]
  by_cases heqb : b = b₀
  · subst heqb
    simp [b₀, hcnt _ hbx]
  · simp [b₀, heqb, Ne.symm heqb, hcnt b hb]

private theorem countingPass_prefix_spec {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : RadixSortValid w e s)
    {cnt0 : ℕ → ℕ} (hsum_le : ∑ u ∈ Finset.range (2 ^ e.radBits), cnt0 u ≤ e.len)
    (hcnt0 : ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w s.mem b = cnt0 b) :
    forRangeFoldSafe prefixBody prefixStepSafe w e (2 ^ e.radBits) 0 s ∧
    Memory.FramedTriple w s (forRangeFoldProg prefixBody e (2 ^ e.radBits) 0)
      (6 * 2 ^ e.radBits) e.cntReg fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t.mem b =
          ∑ u ∈ Finset.range b, cnt0 u := by
  have hbd := hv.bounds
  have hw := hv.w_eq
  let inv (k acc : ℕ) (t : Memory.State) : Prop :=
    acc = ∑ u ∈ Finset.range k, cnt0 u ∧
    t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    (∀ b < k, readPacked e.cntBase e.cntBits w t.mem b = ∑ u ∈ Finset.range b, cnt0 u) ∧
    (∀ b, k ≤ b → b < 2 ^ e.radBits → readPacked e.cntBase e.cntBits w t.mem b = cnt0 b)
  refine forRangeFoldProg_framed (body := prefixBody) (bodySafe := prefixStepSafe) inv
    ⟨rfl, rfl, hwf, fun _ h => absurd h (Nat.not_lt_zero _), fun b _ hb => hcnt0 b hb⟩
    (fun k hk acc t ⟨hacc_eq, htfr, hwt, hpref, hrest⟩ _ => ?_)
    fun _ t ⟨_, htfr, hwt, hpref, _⟩ _ => ⟨htfr, hwt, hpref⟩
  have hck : readPacked e.cntBase e.cntBits w t.mem k = cnt0 k := hrest k le_rfl hk
  have hsum_k1 : ∑ u ∈ Finset.range (k + 1), cnt0 u ≤ e.len :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono hk)).trans hsum_le
  have hacc_lt : acc < 2 ^ e.cntBits := by
    have hle : acc ≤ ∑ u ∈ Finset.range (k + 1), cnt0 u := by
      rw [hacc_eq, Finset.sum_range_succ]
      omega
    exact lt_of_le_of_lt (hle.trans hsum_k1) hv.len_lt
  have hfr_c : e.cntBase + 0 + packedWords (2 ^ e.radBits) e.cntBits w ≤ t.frontier :=
    htfr.symm ▸ hv.cntWords_eq ▸ hbd.2.2.2.2
  have hc_spec := framedTriple_readPackedGen (N := 2 ^ e.radBits) hv.w_pos hk hfr_c
  have hw_spec := framedTriple_writePackedGen (S := e.cntReg) (N := 2 ^ e.radBits) (val := acc)
    hv.w_pos hv.cntBits_le hk hwt hfr_c
    (hv.cntWords_eq ▸ fun a ha => by simpa [RadixSortEnv.cntReg] using ha)
  refine ⟨⟨hv.of_frontier htfr, hk,
    by simpa [hck, hacc_eq, Finset.sum_range_succ] using hsum_k1⟩, ?_⟩
  dsimp only [prefixBody]
  rw [hw]
  framed_triple
  simp only [Nat.add_zero] at *
  refine ⟨by rw [hacc_eq, hck, Finset.sum_range_succ], htfr,
    ⟨hwt.frontier_fits, writePacked_lt_two_pow hv.cntBits_le hwt.mem_fits _ _⟩,
    fun j hj => ?_, fun j hkj hjR => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [readPacked_writePacked_of_ne hv.w_pos _ (by omega)]
      exact hpref j hlt
    · rw [readPacked_writePacked_self _ _ _ _ _ hacc_lt, hacc_eq]
  · rw [readPacked_writePacked_of_ne hv.w_pos _ (by omega)]
    exact hrest j (by omega) hjR

private theorem extractPairs_flatMap_range {kb vb kB vB w len : ℕ} {m : ℕ → ℕ}
    (R : ℕ) (f : ℕ → List (ℕ × ℕ)) (hlen : len = ∑ u ∈ Finset.range R, (f u).length)
    (hmem : ∀ b < R, ∀ j (hj : j < (f b).length),
      let pos := (∑ u ∈ Finset.range b, (f u).length) + j
      (readPacked kb kB w m pos, readPacked vb vB w m pos) = (f b)[j]'hj) :
    extractPairs kb vb kB vB w len m = (List.range R).flatMap f := by
  have hsum_len : ∀ n, ((List.range n).flatMap f).length =
      ∑ u ∈ Finset.range n, (f u).length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, ih, Finset.sum_range_succ]
  have hget : ∀ R' (hR' : R' ≤ R) i (hi : i < ∑ u ∈ Finset.range R', (f u).length),
      (readPacked kb kB w m i, readPacked vb vB w m i) =
        ((List.range R').flatMap f)[i]'(hsum_len R' ▸ hi) := by
    intro R' hR'
    induction R' with
    | zero =>
      intro i hi
      simp at hi
    | succ R' ih =>
      intro i hi
      have hsplit : (List.range (R' + 1)).flatMap f = (List.range R').flatMap f ++ f R' := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      simp only [hsplit]
      rw [Finset.sum_range_succ] at hi
      by_cases hlt : i < ∑ u ∈ Finset.range R', (f u).length
      · rw [List.getElem_append_left (hsum_len R' ▸ hlt)]
        exact ih (by omega) i hlt
      · have hge : ∑ u ∈ Finset.range R', (f u).length ≤ i := Nat.le_of_not_lt hlt
        have hlenR : ((List.range R').flatMap f).length =
            ∑ u ∈ Finset.range R', (f u).length := hsum_len R'
        rw [List.getElem_append_right (by omega)]
        simp only [hlenR]
        have hj : i - ∑ u ∈ Finset.range R', (f u).length < (f R').length := by omega
        have hpos := hmem R' (by omega) (i - ∑ u ∈ Finset.range R', (f u).length) hj
        rwa [Nat.add_sub_cancel' hge] at hpos
  refine List.ext_getElem (by simp [extractPairs, hlen, hsum_len R]) fun i hi1 _ => ?_
  simp only [extractPairs, List.getElem_map, List.getElem_range]
  exact hget R le_rfl i (by simpa [extractPairs, hlen] using hi1)

private theorem rad_scatter_prefix_ft {w sh k pos c₂ : ℕ} {e : RadixSortEnv}
    {t : Memory.State} (hk : k < e.len) (hpos : pos < e.len) (hwt : Memory.WellFormed w t)
    (hv : RadixSortValid w e t) {kv1 : ℕ}
    (hk_eq : readPacked e.keysBase e.keyBits w t.mem k = kv1)
    (hcnt_b : readPacked e.cntBase e.cntBits w t.mem ((kv1 / 2 ^ sh) % 2 ^ e.radBits) = pos)
    (cont : ℕ → Memory.Prog Unit) (Q : Unit → Memory.State → Prop)
    (hcont :
      let b₀ := (kv1 / 2 ^ sh) % 2 ^ e.radBits
      let t1 : Memory.State := ⟨writePacked e.cntBase e.cntBits w t.mem b₀ (pos + 1), t.frontier⟩
      let t2 : Memory.State := ⟨writePacked e.tmpKeysBase e.keyBits w t1.mem pos kv1, t.frontier⟩
      Memory.FramedTriple w t2 (cont pos) c₂ (e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) Q) :
    Memory.FramedTriple w t
      (do
        let k_r ← readPackedGenProg (((e.keysBase, 0), e.keyBits, w), k)
        let b := (k_r >>> sh) &&& ((1 <<< e.radBits) - 1)
        let pos_r ← readPackedGenProg (((e.cntBase, 0), e.cntBits, w), b)
        writePackedGenProg ((((e.cntBase, 0), e.cntBits, w), b), pos_r + 1)
        writePackedGenProg ((((e.tmpKeysBase, 0), e.keyBits, w), pos_r), k_r)
        cont pos_r)
      (12 + c₂) (e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) Q := by
  let b₀ := (kv1 / 2 ^ sh) % 2 ^ e.radBits
  have hb₀ : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨hk_spec, hc_spec⟩ := rad_read_key_cnt hk hb₀ hv
  have hwc_spec := framedTriple_writePacked0 (S := e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) (s := t)
    (idx := b₀) (val := pos + 1) hv.w_pos hv.cntBits_le hb₀ hwt
    (hv.cntWords_eq ▸ hv.bounds.2.2.2.2)
    (hv.cntWords_eq ▸ fun a ha => Or.inr (by simpa [RadixSortEnv.cntReg] using ha))
  let t1 : Memory.State := ⟨writePacked e.cntBase e.cntBits w t.mem b₀ (pos + 1), t.frontier⟩
  have hwt1 : Memory.WellFormed w t1 :=
    ⟨hwt.frontier_fits, writePacked_lt_two_pow hv.cntBits_le hwt.mem_fits _ _⟩
  have hwtk_spec := framedTriple_writePacked0 (S := e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg)
    (s := t1) (N := e.len) (idx := pos) (val := kv1) hv.w_pos hv.keyBits_le hpos hwt1
    hv.bounds.2.1 (fun a ha => Or.inl (Or.inl
      (by simpa [RadixSortEnv.tmpKeysReg, RadixSortEnv.reg, hv.w_eq] using ha)))
  refine (hk_spec.call (c₂ := 10 + c₂) (Set.empty_subset _) fun _ t' ⟨hk_r, ht'⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [hk_r, ht', hk_eq, digit_eq]
  dsimp only [b₀] at hc_spec
  dsimp only
  refine (hc_spec.call (c₂ := 8 + c₂) (Set.empty_subset _) fun _ t' ⟨hc_r, ht'⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [hc_r, ht', hcnt_b]
  refine (hwc_spec.call (c₂ := 4 + c₂) subset_rfl fun _ t₁' ⟨_, ht₁'⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [ht₁', ← show t1 = ⟨writePacked e.cntBase e.cntBits w t.mem b₀ (pos + 1), t.frontier⟩ from rfl]
  refine (hwtk_spec.call (c₂ := c₂) subset_rfl fun _ t₂' ⟨_, ht₂'⟩ _ => ?_).mono
    (by omega) fun _ _ h => h
  rw [ht₂']
  exact hcont

private theorem scatterStep_noVal_spec {w sh k pos : ℕ} {e : RadixSortEnv} {t : Memory.State}
    (hk : k < e.len) (hpos : pos < e.len) (hwt : Memory.WellFormed w t) (hv : RadixSortValid w e t)
    (hv0 : e.valBits = 0)
    {kv : ℕ × ℕ} (hk_eq : readPacked e.keysBase e.keyBits w t.mem k = kv.1)
    (hv_eq : kv.2 = 0)
    (hcnt_b : readPacked e.cntBase e.cntBits w t.mem ((kv.1 / 2 ^ sh) % 2 ^ e.radBits) = pos) :
    let b₀ := (kv.1 / 2 ^ sh) % 2 ^ e.radBits
    Memory.FramedTriple w t (scatterBody ((e, sh), k)) 18
      (e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) fun () t' =>
        t'.frontier = t.frontier ∧ Memory.WellFormed w t' ∧
        (∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t'.mem b =
          if b = b₀ then pos + 1 else readPacked e.cntBase e.cntBits w t.mem b) ∧
        (∀ j < e.len,
          (readPacked e.tmpKeysBase e.keyBits w t'.mem j,
           readPacked e.tmpValsBase e.valBits w t'.mem j) =
            if j = pos then kv else
              (readPacked e.tmpKeysBase e.keyBits w t.mem j,
               readPacked e.tmpValsBase e.valBits w t.mem j)) := by
  intro b₀
  have hdisj_kc := hv.disj_ico.1
  have hw := hv.w_eq
  have hb₀ : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  let t1 : Memory.State := ⟨writePacked e.cntBase e.cntBits w t.mem b₀ (pos + 1), t.frontier⟩
  have hwt1 : Memory.WellFormed w t1 :=
    ⟨hwt.frontier_fits, writePacked_lt_two_pow hv.cntBits_le hwt.mem_fits _ _⟩
  unfold scatterBody
  simp only [hv0, Nat.lt_irrefl, ↓reduceIte]
  rw [hw]
  refine (rad_scatter_prefix_ft (c₂ := 0) hk hpos hwt hv hk_eq hcnt_b (fun _ => pure ()) _
    (Memory.FramedTriple.pure ?_)).mono (by omega) fun _ _ h => h
  refine ⟨rfl, ⟨hwt.frontier_fits, writePacked_lt_two_pow hv.keyBits_le hwt1.mem_fits _ _⟩,
    fun b hb => ?_, fun j hj => ?_⟩
  · rw [readPacked_writePacked_ico_disjoint hv.w_pos hb hpos hdisj_kc.symm]
    by_cases heqb : b = b₀
    · subst heqb
      rw [ite_eq_left rfl, readPacked_writePacked_self _ _ _ _ _ (lt_of_le_of_lt hpos hv.len_lt)]
    · rw [ite_eq_right heqb, readPacked_writePacked_of_ne hv.w_pos _ heqb]
  · rw [readPacked_zero_bits, readPacked_zero_bits]
    by_cases heqj : j = pos
    · subst heqj
      rw [ite_eq_left rfl,
        readPacked_writePacked_self _ _ _ _ _ (hk_eq ▸ readPacked_lt _ _ _ _ _)]
      exact Prod.ext rfl hv_eq.symm
    · rw [ite_eq_right heqj, readPacked_writePacked_of_ne hv.w_pos _ heqj]
      dsimp only [t1]
      rw [readPacked_writePacked_ico_disjoint hv.w_pos hj hb₀ hdisj_kc]

private theorem scatterStep_withVal_mem {w sh k pos : ℕ} {e : RadixSortEnv} {t : Memory.State}
    (hpos : pos < e.len) (hv : RadixSortValid w e t) (hvB : 0 < e.valBits)
    {kv : ℕ × ℕ} (hk_eq : readPacked e.keysBase e.keyBits w t.mem k = kv.1)
    (hv_eq : readPacked e.valsBase e.valBits w t.mem k = kv.2)
    (hcnt_b : readPacked e.cntBase e.cntBits w t.mem ((kv.1 / 2 ^ sh) % 2 ^ e.radBits) = pos) :
    let b₀ := (kv.1 / 2 ^ sh) % 2 ^ e.radBits
    let m1 := writePacked e.cntBase e.cntBits w t.mem b₀ (pos + 1)
    let m2 := writePacked e.tmpKeysBase e.keyBits w m1 pos kv.1
    let m3 := writePacked e.tmpValsBase e.valBits w m2 pos kv.2
    (∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w m3 b =
      if b = b₀ then pos + 1 else readPacked e.cntBase e.cntBits w t.mem b) ∧
    (∀ j < e.len, (readPacked e.tmpKeysBase e.keyBits w m3 j,
        readPacked e.tmpValsBase e.valBits w m3 j) =
      if j = pos then kv else
        (readPacked e.tmpKeysBase e.keyBits w t.mem j,
         readPacked e.tmpValsBase e.valBits w t.mem j)) := by
  intro b₀ m1 m2 m3
  obtain ⟨hdisj_kc, hvDisj⟩ := hv.disj_ico
  obtain ⟨hdisj_v, hdisj_vc, -, -⟩ := hvDisj hvB
  have hb₀ : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨fun b hb => ?_, fun j hj => ?_⟩
  · dsimp only [m3, m2, m1]
    rw [readPacked_writePacked_ico_disjoint hv.w_pos hb hpos hdisj_vc.symm,
      readPacked_writePacked_ico_disjoint hv.w_pos hb hpos hdisj_kc.symm]
    by_cases heqb : b = b₀
    · subst heqb
      rw [ite_eq_left rfl, readPacked_writePacked_self _ _ _ _ _ (lt_of_le_of_lt hpos hv.len_lt)]
    · rw [ite_eq_right heqb, readPacked_writePacked_of_ne hv.w_pos _ heqb]
  · dsimp only [m3, m2, m1]
    rw [readPacked_writePacked_ico_disjoint hv.w_pos hj hpos hdisj_v]
    by_cases heqj : j = pos
    · subst heqj
      rw [ite_eq_left rfl,
        readPacked_writePacked_self _ _ _ _ _ (hk_eq ▸ readPacked_lt _ _ _ _ _),
        readPacked_writePacked_self _ _ _ _ _ (hv_eq ▸ readPacked_lt _ _ _ _ _)]
    · rw [ite_eq_right heqj, readPacked_writePacked_of_ne hv.w_pos _ heqj,
        readPacked_writePacked_ico_disjoint hv.w_pos hj hb₀ hdisj_kc,
        readPacked_writePacked_of_ne hv.w_pos _ heqj,
        readPacked_writePacked_ico_disjoint hv.w_pos hj hpos hdisj_v.symm,
        readPacked_writePacked_ico_disjoint hv.w_pos hj hb₀ hdisj_vc]

private theorem scatterStep_withVal_spec {w sh k pos : ℕ} {e : RadixSortEnv} {t : Memory.State}
    (hk : k < e.len) (hpos : pos < e.len) (hwt : Memory.WellFormed w t) (hv : RadixSortValid w e t)
    (hvB : 0 < e.valBits)
    {kv : ℕ × ℕ} (hk_eq : readPacked e.keysBase e.keyBits w t.mem k = kv.1)
    (hv_eq : readPacked e.valsBase e.valBits w t.mem k = kv.2)
    (hcnt_b : readPacked e.cntBase e.cntBits w t.mem ((kv.1 / 2 ^ sh) % 2 ^ e.radBits) = pos) :
    let b₀ := (kv.1 / 2 ^ sh) % 2 ^ e.radBits
    Memory.FramedTriple w t (scatterBody ((e, sh), k)) 18
      (e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) fun () t' =>
        t'.frontier = t.frontier ∧ Memory.WellFormed w t' ∧
        (∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t'.mem b =
          if b = b₀ then pos + 1 else readPacked e.cntBase e.cntBits w t.mem b) ∧
        (∀ j < e.len,
          (readPacked e.tmpKeysBase e.keyBits w t'.mem j,
           readPacked e.tmpValsBase e.valBits w t'.mem j) =
            if j = pos then kv else
              (readPacked e.tmpKeysBase e.keyBits w t.mem j,
               readPacked e.tmpValsBase e.valBits w t.mem j)) := by
  intro b₀
  have hbd := hv.bounds
  have hw := hv.w_eq
  obtain ⟨-, -, hdisj_vk, hdisj_vcn⟩ := hv.disj_ico.2 hvB
  have hb₀ : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  let t1 : Memory.State := ⟨writePacked e.cntBase e.cntBits w t.mem b₀ (pos + 1), t.frontier⟩
  let t2 : Memory.State := ⟨writePacked e.tmpKeysBase e.keyBits w t1.mem pos kv.1, t.frontier⟩
  have hwt1 : Memory.WellFormed w t1 :=
    ⟨hwt.frontier_fits, writePacked_lt_two_pow hv.cntBits_le hwt.mem_fits _ _⟩
  have hwt2 : Memory.WellFormed w t2 :=
    ⟨hwt.frontier_fits, writePacked_lt_two_pow hv.keyBits_le hwt1.mem_fits _ _⟩
  have hv_spec := framedTriple_readPacked0 hv.w_pos hk (hbd.2.2.1 hvB)
    (base := e.valsBase) (k := e.valBits) (s := t2)
  have hvc : readPacked e.valsBase e.valBits w t2.mem k = kv.2 := by
    rw [readPacked_writePacked_ico_disjoint hv.w_pos hk hpos hdisj_vk,
      readPacked_writePacked_ico_disjoint hv.w_pos hk hb₀ hdisj_vcn, hv_eq]
  have hwtv_spec := framedTriple_writePacked0 (S := e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg)
    (s := t2) (N := e.len) (idx := pos) (val := kv.2) hv.w_pos hv.valBits_le hpos hwt2
    (hbd.2.2.2.1 hvB)
    (fun a ha => Or.inl (Or.inr
      (by simpa only [RadixSortEnv.tmpValsReg, RadixSortEnv.reg, hvB, ↓reduceIte, hw] using ha)))
  unfold scatterBody
  simp only [hvB, ↓reduceIte]
  rw [hw]
  refine (rad_scatter_prefix_ft (c₂ := 6) hk hpos hwt hv hk_eq hcnt_b
    (fun pos_r => do
      let v_r ← readPackedGenProg (((e.valsBase, 0), e.valBits, w), k)
      writePackedGenProg ((((e.tmpValsBase, 0), e.valBits, w), pos_r), v_r)) _ ?_).mono
    (by omega) fun _ _ h => h
  refine hv_spec.call (c₂ := 4) (Set.empty_subset _) fun _ t' ⟨hv_r, ht'⟩ _ => ?_
  rw [hv_r, ht', hvc]
  refine hwtv_spec.mono le_rfl fun () t₃' ⟨_, ht₃'⟩ => ?_
  rw [ht₃']
  have hmem := scatterStep_withVal_mem hpos hv hvB hk_eq hv_eq hcnt_b
  dsimp only [t2, t1]
  exact ⟨rfl, ⟨hwt.frontier_fits, writePacked_lt_two_pow hv.valBits_le hwt2.mem_fits _ _⟩,
    hmem.1, hmem.2⟩

private theorem scatter_inv_cnt {w sh k : ℕ} {e : RadixSortEnv} {t t' : Memory.State}
    {xs : List (ℕ × ℕ)} (hk : k < e.len) (hxs : xs.length = e.len)
    (hcnt : ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t.mem b =
      (∑ u ∈ Finset.range b,
        (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) +
      ((xs.take k).filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b)).length)
    (hcnt' : ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t'.mem b =
      if b = (xs[k].1 / 2 ^ sh) % 2 ^ e.radBits
      then (∑ u ∈ Finset.range ((xs[k].1 / 2 ^ sh) % 2 ^ e.radBits),
          (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) +
        ((xs.take k).filter fun x =>
          decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits =
            (xs[k].1 / 2 ^ sh) % 2 ^ e.radBits)).length + 1
      else readPacked e.cntBase e.cntBits w t.mem b) :
    ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t'.mem b =
      (∑ u ∈ Finset.range b,
        (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) +
      ((xs.take (k + 1)).filter fun x =>
        decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b)).length := by
  intro b hb
  rw [hcnt' b hb, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
    List.filter_append]
  by_cases heqb : b = (xs[k].1 / 2 ^ sh) % 2 ^ e.radBits
  · rw [ite_eq_left heqb, heqb]
    simp [Nat.add_assoc]
  · have hbeq : decide ((xs[k].1 / 2 ^ sh) % 2 ^ e.radBits = b) = false :=
      decide_eq_false (Ne.symm heqb)
    rw [ite_eq_right heqb, hcnt b hb]
    simp [hbeq]

private theorem scatter_inv_out {w sh k : ℕ} {e : RadixSortEnv} {t t' : Memory.State}
    {xs : List (ℕ × ℕ)} (hk : k < e.len) (hxs : xs.length = e.len)
    (hout : ∀ b < 2 ^ e.radBits, ∀ j (hj : j < ((xs.take k).filter fun x =>
        decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b)).length),
      (readPacked e.tmpKeysBase e.keyBits w t.mem
        ((∑ u ∈ Finset.range b,
          (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) + j),
       readPacked e.tmpValsBase e.valBits w t.mem
        ((∑ u ∈ Finset.range b,
          (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) + j)) =
        ((xs.take k).filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b))[j]'hj)
    (hsum_all : ∑ u ∈ Finset.range (2 ^ e.radBits),
      (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length = e.len)
    (hout' : ∀ j < e.len, (readPacked e.tmpKeysBase e.keyBits w t'.mem j,
        readPacked e.tmpValsBase e.valBits w t'.mem j) =
      if j = (∑ u ∈ Finset.range ((xs[k].1 / 2 ^ sh) % 2 ^ e.radBits),
          (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) +
        ((xs.take k).filter fun x =>
          decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = (xs[k].1 / 2 ^ sh) % 2 ^ e.radBits)).length
      then xs[k] else
        (readPacked e.tmpKeysBase e.keyBits w t.mem j,
         readPacked e.tmpValsBase e.valBits w t.mem j)) :
    ∀ b < 2 ^ e.radBits, ∀ j (hj : j < ((xs.take (k + 1)).filter fun x =>
        decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b)).length),
      (readPacked e.tmpKeysBase e.keyBits w t'.mem
        ((∑ u ∈ Finset.range b,
          (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) + j),
       readPacked e.tmpValsBase e.valBits w t'.mem
        ((∑ u ∈ Finset.range b,
          (xs.filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) + j)) =
        ((xs.take (k + 1)).filter fun x =>
          decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b))[j]'hj := by
  intro b hb j hj
  let d (n : ℕ) := (n / 2 ^ sh) % 2 ^ e.radBits
  let bucket (u : ℕ) := xs.filter fun x => decide (d x.1 = u)
  let pref (u : ℕ) := ∑ v ∈ Finset.range u, (bucket v).length
  let b₀ := d xs[k].1
  have hb₀ : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  let pos := pref b₀ + ((xs.take k).filter fun x => decide (d x.1 = b₀)).length
  have htake_succ : ((xs.take (k + 1)).filter fun x => decide (d x.1 = b₀)) =
      ((xs.take k).filter fun x => decide (d x.1 = b₀)) ++ [xs[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.filter_append]
    simp [b₀]
  have hsum (u v : ℕ) (h : u ≤ v) : pref u ≤ pref v :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hsucc (u : ℕ) : pref (u + 1) = pref u + (bucket u).length := Finset.sum_range_succ _ u
  have hpref_le : pref b + j < e.len := by
    have : j < (bucket b).length :=
      hj.trans_le (List.Sublist.length_le ((List.take_sublist _ _).filter _))
    have : pref b + (bucket b).length ≤ e.len :=
      (hsucc b ▸ hsum (b + 1) (2 ^ e.radBits) hb).trans_eq hsum_all
    omega
  rw [hout' _ hpref_le]
  by_cases heqb : b = b₀
  · have htake_b : ((xs.take (k + 1)).filter fun x => decide (d x.1 = b)) =
        ((xs.take k).filter fun x => decide (d x.1 = b)) ++ [xs[k]] := heqb ▸ htake_succ
    have hget := List.getElem_of_eq htake_b hj
    rw [hget]
    by_cases heqj : j = ((xs.take k).filter fun x => decide (d x.1 = b)).length
    · simp only [heqb, heqj, pref, bucket, d, b₀, ite_true, List.getElem_append_right le_rfl,
        Nat.sub_self, List.getElem_singleton]
    · have hj' : j < ((xs.take k).filter fun x => decide (d x.1 = b)).length := by
        dsimp only [d] at hj heqj ⊢
        simp only [htake_b, d, List.length_append, List.length_singleton] at hj
        omega
      have hne_pos : pref b + j ≠ pref b₀ +
          ((xs.take k).filter fun x => decide (d x.1 = b₀)).length := by
        rw [← heqb]
        omega
      dsimp only [pref, bucket, d, b₀] at hne_pos ⊢
      rw [ite_eq_right hne_pos, hout b hb j hj', List.getElem_append_left hj']
  · have htake_eq : ((xs.take (k + 1)).filter fun x => decide (d x.1 = b)) =
        ((xs.take k).filter fun x => decide (d x.1 = b)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.filter_append]
      have hne_d : xs[k].1 / 2 ^ sh % 2 ^ e.radBits ≠ b := Ne.symm heqb
      simp only [List.filter_cons, d, decide_eq_false hne_d, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.append_nil]
    have hj' : j < ((xs.take k).filter fun x => decide (d x.1 = b)).length := by
      simpa only [d, ← htake_eq] using hj
    have hne : pref b + j ≠ pos := by
      have hjb : j < (bucket b).length :=
        hj'.trans_le (List.Sublist.length_le ((List.take_sublist _ _).filter _))
      have hpb1 := hsucc b
      dsimp only [pos]
      rcases lt_or_gt_of_ne heqb with hlt | hgt
      · have := hsum (b + 1) b₀ hlt
        omega
      · have := hsum (b₀ + 1) b hgt
        have hlen_succ : ((xs.take (k + 1)).filter fun x => decide (d x.1 = b₀)).length ≤
            (bucket b₀).length :=
          List.Sublist.length_le ((List.take_sublist (k + 1) xs).filter _)
        simp only [htake_succ, List.length_append, List.length_singleton] at hlen_succ
        have hpb0 := hsucc b₀
        omega
    dsimp only [pos, pref, bucket, d, b₀] at hne ⊢
    rw [ite_eq_right hne, hout b hb j hj']
    exact List.getElem_of_eq htake_eq.symm _

private theorem countingPass_scatter_step {w sh k : ℕ} {e : RadixSortEnv}
    {s t : Memory.State} (hv : RadixSortValid w e s)
    {s₀Mem : ℕ → ℕ}
    (hkeys : ∀ a ∈ e.keysReg, s.mem a = s₀Mem a)
    (hvals : ∀ a ∈ e.valsReg, s.mem a = s₀Mem a)
    (hk : k < e.len) (htfr : t.frontier = s.frontier) (hwt : Memory.WellFormed w t)
    (hmod : Memory.Modifies (e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) s t)
    (hcnt : ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t.mem b =
      (∑ u ∈ Finset.range b, ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len
        s₀Mem).filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) +
      (((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀Mem).take k).filter
        fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b)).length)
    (hout : ∀ b < 2 ^ e.radBits, ∀ j (hj : j < (((extractPairs e.keysBase e.valsBase e.keyBits
        e.valBits w e.len s₀Mem).take k).filter fun x =>
          decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b)).length),
      (readPacked e.tmpKeysBase e.keyBits w t.mem
        ((∑ u ∈ Finset.range b, ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len
          s₀Mem).filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) + j),
       readPacked e.tmpValsBase e.valBits w t.mem
        ((∑ u ∈ Finset.range b, ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len
          s₀Mem).filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) + j)) =
        (((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀Mem).take k).filter
          fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b))[j]'hj)
    (hsum_all : ∑ u ∈ Finset.range (2 ^ e.radBits),
      ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀Mem).filter
        fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length = e.len) :
    scatterStepSafe w ((e, sh), k) t ∧
    Memory.FramedTriple w t (scatterBody ((e, sh), k)) 18
      (e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) fun () t' =>
        t'.frontier = s.frontier ∧ Memory.WellFormed w t' ∧
        (∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t'.mem b =
          (∑ u ∈ Finset.range b, ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len
            s₀Mem).filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) +
          (((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀Mem).take
            (k + 1)).filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b)).length) ∧
        (∀ b < 2 ^ e.radBits, ∀ j (hj : j < (((extractPairs e.keysBase e.valsBase e.keyBits
            e.valBits w e.len s₀Mem).take (k + 1)).filter fun x =>
              decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b)).length),
          (readPacked e.tmpKeysBase e.keyBits w t'.mem
            ((∑ u ∈ Finset.range b, ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w
              e.len s₀Mem).filter fun x =>
                decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) + j),
           readPacked e.tmpValsBase e.valBits w t'.mem
            ((∑ u ∈ Finset.range b, ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w
              e.len s₀Mem).filter fun x =>
                decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) + j)) =
            (((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀Mem).take
              (k + 1)).filter fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = b))[j]'hj) := by
  let xs := extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀Mem
  let d : ℕ → ℕ := fun k => (k / 2 ^ sh) % 2 ^ e.radBits
  let bucket (b : ℕ) := xs.filter fun x => decide (d x.1 = b)
  let pref (b : ℕ) := ∑ u ∈ Finset.range b, (bucket u).length
  obtain ⟨hk_tk, _, hk_tv, hk_c, htk_v, _, _, hv_tv, hv_c, _⟩ := hv.disj_pairs
  have hw := hv.w_eq
  have hxs_len : xs.length = e.len := by simp [xs, extractPairs]
  have hk_in : ∀ a ∈ e.keysReg, t.mem a = s₀Mem a := fun a ha =>
    (hmod.mem_eq_of_not_mem (hv.work_lt a (by simp [RadixSortEnv.workReg, ha]))
      (by rintro ((h | h) | h) <;> first | exact Set.disjoint_left.mp hk_tk ha h |
          exact Set.disjoint_left.mp hk_tv ha h | exact Set.disjoint_left.mp hk_c ha h)).trans
      (hkeys a ha)
  have hv_in : ∀ a ∈ e.valsReg, t.mem a = s₀Mem a := fun a ha =>
    (hmod.mem_eq_of_not_mem (hv.work_lt a (by simp [RadixSortEnv.workReg, ha]))
      (by rintro ((h | h) | h) <;> first | exact Set.disjoint_right.mp htk_v ha h |
          exact Set.disjoint_left.mp hv_tv ha h | exact Set.disjoint_left.mp hv_c ha h)).trans
      (hvals a ha)
  have hk_eq : readPacked e.keysBase e.keyBits w t.mem k = (xs[k]'(by omega)).1 := by
    simp only [xs, extractPairs, List.getElem_map, List.getElem_range]
    exact readPacked_congr hv.w_pos
      (fun a ha => hk_in a (by simpa only [RadixSortEnv.keysReg, RadixSortEnv.reg, hw,
        Set.mem_Ico] using ha)) hk
  let b₀ := d (xs[k]'(by omega)).1
  have hb₀ : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  let pos := pref b₀ + ((xs.take k).filter fun x => decide (d x.1 = b₀)).length
  have hpos_lt : pos < e.len := by
    have htake : ((xs.take k).filter fun x => decide (d x.1 = b₀)).length + 1 ≤
        (bucket b₀).length := by
      have := List.Sublist.length_le
        ((List.take_sublist (k + 1) xs).filter fun x => decide (d x.1 = b₀))
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.filter_append] at this
      simpa [b₀] using this
    have : pref (b₀ + 1) ≤ pref (2 ^ e.radBits) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hb₀)
    rw [show pref (b₀ + 1) = pref b₀ + (bucket b₀).length from Finset.sum_range_succ _ b₀] at this
    change pref (2 ^ e.radBits) = e.len at hsum_all
    omega
  refine ⟨⟨hv.of_frontier htfr, hk, by
    dsimp only [scatterStepSafe]
    rw [hk_eq, digit_eq]
    exact (hcnt b₀ hb₀).symm ▸ hpos_lt⟩, ?_⟩
  rcases Nat.eq_zero_or_pos e.valBits with hv0 | hvB
  · exact (scatterStep_noVal_spec hk hpos_lt hwt (hv.of_frontier htfr) hv0 hk_eq
      (by simp [xs, extractPairs, hv0, readPacked_zero_bits]) (hcnt b₀ hb₀)).mono le_rfl
      fun () _ ⟨ht'fr, hwt', hcnt', hout'⟩ =>
        ⟨ht'fr.trans htfr, hwt', scatter_inv_cnt hk hxs_len hcnt hcnt',
          scatter_inv_out hk hxs_len hout hsum_all hout'⟩
  · have hv_eq : readPacked e.valsBase e.valBits w t.mem k = (xs[k]'(by omega)).2 := by
      simp only [xs, extractPairs, List.getElem_map, List.getElem_range]
      exact readPacked_congr hv.w_pos (fun a ha => hv_in a
        (by simpa only [RadixSortEnv.valsReg, RadixSortEnv.reg, hvB, ↓reduceIte, hw,
          Set.mem_Ico] using ha)) hk
    exact (scatterStep_withVal_spec hk hpos_lt hwt (hv.of_frontier htfr) hvB hk_eq hv_eq
      (hcnt b₀ hb₀)).mono le_rfl fun () _ ⟨ht'fr, hwt', hcnt', hout'⟩ =>
        ⟨ht'fr.trans htfr, hwt', scatter_inv_cnt hk hxs_len hcnt hcnt',
          scatter_inv_out hk hxs_len hout hsum_all hout'⟩

private theorem countingPass_scatter_spec {w sh : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : RadixSortValid w e s)
    {s₀Mem : ℕ → ℕ}
    (hkeys : ∀ a ∈ e.keysReg, s.mem a = s₀Mem a)
    (hvals : ∀ a ∈ e.valsReg, s.mem a = s₀Mem a)
    (hcnt0 : ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w s.mem b =
      ∑ u ∈ Finset.range b,
        ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀Mem).filter
          fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length) :
    let xs := extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀Mem
    let d : ℕ → ℕ := fun k => (k / 2 ^ sh) % 2 ^ e.radBits
    forRangeSafe scatterBody scatterStepSafe w (e, sh) e.len s ∧
    Memory.FramedTriple w s (forRangeProg scatterBody (e, sh) e.len) (18 * e.len)
      (e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) fun () t =>
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        extractPairs e.tmpKeysBase e.tmpValsBase e.keyBits e.valBits w e.len t.mem =
          countingSortPure (2 ^ e.radBits) (fun x : ℕ × ℕ => d x.1) xs := by
  intro xs d
  let bucket (b : ℕ) := xs.filter fun x => decide (d x.1 = b)
  let pref (b : ℕ) := ∑ u ∈ Finset.range b, (bucket u).length
  have hxs_len : xs.length = e.len := by simp [xs, extractPairs]
  have hsum_all : pref (2 ^ e.radBits) = e.len := by
    have hlen := (countingSortPure_perm (2 ^ e.radBits) (fun x : ℕ × ℕ => d x.1) xs
      fun x _ => Nat.mod_lt _ (Nat.two_pow_pos _)).length_eq
    rw [countingSortPure, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range] at hlen
    simpa [pref, bucket, hxs_len] using hlen
  let inv (k : ℕ) (t : Memory.State) : Prop :=
    t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    (∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t.mem b =
      pref b + ((xs.take k).filter fun x => decide (d x.1 = b)).length) ∧
    (∀ b < 2 ^ e.radBits, ∀ j (hj : j < ((xs.take k).filter fun x =>
        decide (d x.1 = b)).length),
      (readPacked e.tmpKeysBase e.keyBits w t.mem (pref b + j),
       readPacked e.tmpValsBase e.valBits w t.mem (pref b + j)) =
        ((xs.take k).filter fun x => decide (d x.1 = b))[j]'hj)
  refine forRangeProg_framed (bodySafe := scatterStepSafe) inv
    ⟨rfl, hwf, fun b hb => by simpa [pref, bucket] using hcnt0 b hb,
      fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun k hk t ⟨htfr, hwt, hcnt, hout⟩ hmod =>
      countingPass_scatter_step hv hkeys hvals hk htfr hwt hmod hcnt hout hsum_all)
    fun t ⟨htfr, hwt, _, hout⟩ _ => ⟨htfr, hwt,
      extractPairs_flatMap_range (2 ^ e.radBits) bucket hsum_all.symm fun b hb j hj => by
        simpa only [List.take_of_length_le hxs_len.le] using
          hout b hb j (by simpa only [List.take_of_length_le hxs_len.le] using hj)⟩

private theorem countingPassAux_src_eq {w : ℕ} {e : RadixSortEnv} {s s' : Memory.State}
    (hv : RadixSortValid w e s) (hmod : Memory.Modifies e.cntReg s s') :
    (∀ a ∈ e.keysReg, s'.mem a = s.mem a) ∧ (∀ a ∈ e.valsReg, s'.mem a = s.mem a) := by
  obtain ⟨_, _, _, hk_c, _, _, _, _, hv_c, _⟩ := hv.disj_pairs
  exact ⟨fun a ha => hmod.mem_eq_of_disjoint hk_c.symm
      (hv.work_lt a (by simp [RadixSortEnv.workReg, ha])) ha,
    fun a ha => hmod.mem_eq_of_disjoint hv_c.symm
      (hv.work_lt a (by simp [RadixSortEnv.workReg, ha])) ha⟩

private theorem countingPass_bucket_sum_le {w sh : ℕ} (e : RadixSortEnv) (s₀ : Memory.State) :
    ∑ u ∈ Finset.range (2 ^ e.radBits),
      ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem).filter
        fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length ≤ e.len := by
  have hlen := (countingSortPure_perm (2 ^ e.radBits)
    (fun x : ℕ × ℕ => (x.1 / 2 ^ sh) % 2 ^ e.radBits)
    (extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem)
    fun x _ => Nat.mod_lt _ (Nat.two_pow_pos _)).length_eq
  rw [countingSortPure, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range] at hlen
  simp only [extractPairs, List.length_map, List.length_range] at hlen
  exact hlen.le

private theorem countingPassAuxProg_spec {w sh : ℕ} {e : RadixSortEnv}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hv : RadixSortValid w e s₀) :
    (let s₁ := (Memory.spec 0).clientState s₀ (fillConstProg e.cntBase 0 e.cntWords)
     let s₂ := (Memory.spec 0).clientState s₁ (forRangeProg countBody (e, sh) e.len)
     let s₃ := (Memory.spec 0).clientState s₂ (forRangeFoldProg prefixBody e (1 <<< e.radBits) 0)
     forRangeSafe countBody countStepSafe w (e, sh) e.len s₁ ∧
     forRangeFoldSafe prefixBody prefixStepSafe w e (1 <<< e.radBits) 0 s₂ ∧
     forRangeSafe scatterBody scatterStepSafe w (e, sh) e.len s₃) ∧
    Memory.FramedTriple w s₀ (countingPassAuxProg e sh)
      (e.cntWords + 6 * 2 ^ e.radBits + 26 * e.len) (e.passReg 0) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        extractPairs e.tmpKeysBase e.tmpValsBase e.keyBits e.valBits w e.len t.mem =
          countingSortPure (2 ^ e.radBits) (fun x : ℕ × ℕ => (x.1 / 2 ^ sh) % 2 ^ e.radBits)
            (extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem) := by
  have hbd := hv.bounds
  have hfit_cnt : Fits w e.cntWords :=
    hwf.frontier_fits.of_le (le_trans (Nat.le_add_left _ _) hbd.2.2.2.2)
  have hfill := fillConstProg_spec hwf (Nat.two_pow_pos w) hfit_cnt hbd.2.2.2.2
  obtain ⟨r₁, s₁, hr₁, hs₁, hfill_eq, hmod₁, hfr₁, hwf₁, hzero₁⟩ :=
    Memory.FramedTriple.exists_eq hfill
  have hhv₁ : RadixSortValid w e s₁ := hv.of_frontier hfr₁
  have hzero_cnt : ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w s₁.mem b = 0 :=
    fun b hb => readPacked_eq_zero_of_zero_range hv.w_pos hb fun a ha1 ha2 => by
      have ha_eq : e.cntBase + (a - e.cntBase) = a := Nat.add_sub_cancel' ha1
      rw [hv.cntWords_eq] at hzero₁
      exact ha_eq ▸ hzero₁ (a - e.cntBase) (by omega)
  obtain ⟨hkeys₁, hvals₁⟩ := countingPassAux_src_eq hv hmod₁
  have hxs₁ : extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₁.mem =
      extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem :=
    extractPairs_congr
      (fun a ha =>
        hkeys₁ a (by simpa only [RadixSortEnv.keysReg, RadixSortEnv.reg, hv.w_eq] using ha))
      (fun hvB a ha => hvals₁ a
        (by simpa only [RadixSortEnv.valsReg, RadixSortEnv.reg, hvB, ↓reduceIte, hv.w_eq] using ha))
      hv.w_pos
  obtain ⟨hsafe_cnt, hcnt_spec⟩ := countingPass_count_spec (sh := sh) hwf₁ hhv₁ hzero_cnt
  obtain ⟨r₂, s₂, hr₂, hs₂, hcnt_eq, hmod₂, hfr₂, hwf₂, hcnt_val₂⟩ :=
    Memory.FramedTriple.exists_eq hcnt_spec
  have hhv₂ : RadixSortValid w e s₂ := hhv₁.of_frontier hfr₂
  obtain ⟨hsafe_pref, hpref_spec⟩ := countingPass_prefix_spec hwf₂ hhv₂
    (countingPass_bucket_sum_le e s₀) (fun b hb => by rw [hcnt_val₂ b hb, hxs₁])
  obtain ⟨r₃, s₃, hr₃, hs₃, hpref_eq, hmod₃, hfr₃, hwf₃, hpref_val₃⟩ :=
    Memory.FramedTriple.exists_eq hpref_spec
  obtain ⟨hkeys₂, hvals₂⟩ := countingPassAux_src_eq hhv₁ hmod₂
  obtain ⟨hkeys₃, hvals₃⟩ := countingPassAux_src_eq hhv₂ hmod₃
  obtain ⟨hsafe_scat, hscat_spec⟩ := countingPass_scatter_spec (sh := sh) hwf₃
    (hhv₂.of_frontier hfr₃)
    (fun a ha => (hkeys₃ a ha).trans ((hkeys₂ a ha).trans (hkeys₁ a ha)))
    (fun a ha => (hvals₃ a ha).trans ((hvals₂ a ha).trans (hvals₁ a ha))) hpref_val₃
  have hR_eq : 1 <<< e.radBits = 2 ^ e.radBits := Nat.one_shiftLeft e.radBits
  refine ⟨⟨hs₁ ▸ hsafe_cnt, ?_, ?_⟩, ?_⟩
  · simpa [hs₁, hs₂, hR_eq] using hsafe_pref
  · simpa [hs₁, hs₂, hR_eq, hs₃] using hsafe_scat
  · unfold countingPassAuxProg
    rw [hR_eq]
    have hsub_cnt : e.cntReg ⊆ e.passReg 0 := fun a ha => by
      simpa [RadixSortEnv.passReg] using Or.inr ha
    have hsub_scat : e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg ⊆ e.passReg 0 := fun a ha => by
      simp only [RadixSortEnv.passReg, ↓reduceIte]
      rcases ha with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hscat' : Memory.FramedTriple w s₃ (forRangeProg scatterBody (e, sh) e.len) (18 * e.len)
        (e.passReg 0) (fun () t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
          extractPairs e.tmpKeysBase e.tmpValsBase e.keyBits e.valBits w e.len t.mem =
            countingSortPure (2 ^ e.radBits) (fun x : ℕ × ℕ => (x.1 / 2 ^ sh) % 2 ^ e.radBits)
              (extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem)) :=
      hscat_spec.weaken hsub_scat fun () t ⟨htfr, hwt, hext⟩ _ =>
        ⟨htfr.trans (hfr₃.trans (hfr₂.trans hfr₁)), hwt, by simpa [hxs₁] using hext⟩
    exact (hfill_eq.call_eq hsub_cnt (hcnt_eq.call_eq hsub_cnt (hpref_eq.call_eq hsub_cnt
      hscat'))).mono (by omega) fun _ _ h => h

/-- Framed correctness-and-cost triple for `countingPassProg`. -/
theorem countingPassProg_framedTriple {w : ℕ} {e : RadixSortEnv} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : RadixSortValid w e s₀) {rev sh : ℕ} :
    Memory.FramedTriple w s₀ (countingPassProg e rev sh)
      (e.cntWords + 6 * 2 ^ e.radBits + 26 * e.len) (e.passReg rev) fun _ t =>
        (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧
        let (sk, sv, dk, dv) := if rev = 0
          then (e.keysBase, e.valsBase, e.tmpKeysBase, e.tmpValsBase)
          else (e.tmpKeysBase, e.tmpValsBase, e.keysBase, e.valsBase)
        extractPairs dk dv e.keyBits e.valBits w e.len t.mem =
          countingSortPure (2 ^ e.radBits) (fun x : ℕ × ℕ => (x.1 / 2 ^ sh) % 2 ^ e.radBits)
            (extractPairs sk sv e.keyBits e.valBits w e.len s₀.mem) := by
  unfold countingPassProg
  by_cases hrev : rev = 0
  · rw [ite_eq_left hrev]
    refine (countingPassAuxProg_spec hwf hv).2.weaken ?_ fun _ t ⟨hfr, hwf', hext⟩ _ =>
      ⟨⟨hfr, hwf'⟩, by simpa [hrev] using hext⟩
    intro a ha
    simpa [RadixSortEnv.passReg, hrev] using ha
  · rw [ite_eq_right hrev]
    refine (countingPassAuxProg_spec hwf hv.swap).2.weaken ?_
      fun _ t ⟨hfr, hwf', hext⟩ _ => ⟨⟨hfr, hwf'⟩, by simpa [hrev, RadixSortEnv.swap] using hext⟩
    intro a ha
    simp only [RadixSortEnv.passReg, RadixSortEnv.swap, RadixSortEnv.keysReg,
      RadixSortEnv.tmpKeysReg, RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg,
      RadixSortEnv.cntReg, hrev, ite_false] at ha ⊢
    tauto

private theorem countBody_cost_pos (x : (RadixSortEnv × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (countBody x) s := by
  unfold countBody
  simp only [readPackedGenProg, writePackedGenProg, memoryCost_bind', memoryCost_readPackedProg,
    memoryCost_writePackedProg]
  omega

private theorem prefixBody_cost (x : (RadixSortEnv × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (prefixBody x) s = 6 := by
  unfold prefixBody
  simp only [readPackedGenProg, writePackedGenProg, memoryCost_bind', memoryCost_readPackedProg,
    memoryCost_writePackedProg, memoryCost_pure]

private theorem scatterBody_cost_pos (x : (RadixSortEnv × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (scatterBody x) s := by
  unfold scatterBody
  simp only [readPackedGenProg, writePackedGenProg, memoryCost_bind', memoryCost_readPackedProg,
    memoryCost_writePackedProg]
  split_ifs <;> omega

private theorem countingPassAuxProg_cost_pos (e : RadixSortEnv) (sh : ℕ) (s : Memory.State) :
    1 ≤ memoryCost (countingPassAuxProg e sh) s := by
  have hpow : 0 < 1 <<< e.radBits := by
    rw [Nat.one_shiftLeft]
    exact Nat.two_pow_pos _
  have hpref := memoryCost_forRangeFoldProg_eq (body := prefixBody) (env := e) (c := 6)
    (fun k acc t => prefixBody_cost ((e, k), acc) t) (1 <<< e.radBits) 0
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (fillConstProg e.cntBase 0 e.cntWords))
      (forRangeProg countBody (e, sh) e.len))
  unfold countingPassAuxProg
  simp only [memoryCost_bind', hpref]
  omega

private theorem countingPassProg_cost_pos (e : RadixSortEnv) (rev sh : ℕ) (s : Memory.State) :
    1 ≤ memoryCost (countingPassProg e rev sh) s := by
  unfold countingPassProg
  split_ifs <;> exact countingPassAuxProg_cost_pos _ _ s

private theorem rad_fit_radix {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) : Fits w (1 <<< e.radBits) := by
  rw [Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_right Nat.one_lt_two hv.radBits_lt

private theorem rad_digit_lt (base k w : ℕ) (mem : ℕ → ℕ) (i sh radBits : ℕ) :
    (readPacked base k w mem i >>> sh) &&& ((1 <<< radBits) - 1) < 2 ^ radBits := by
  rw [Nat.one_shiftLeft]
  exact Nat.and_two_pow_sub_one_lt _ _

private theorem rad_readPacked_cs (s : Memory.State) (base off k len idx : ℕ) :
    (Memory.spec 0).clientState s (readPackedProg base off k len idx) = s := rfl

private theorem rad_read_key_safe {w i : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) (hi : i < e.len) (hf : Fits w s.frontier) :
    ∃ N, w = e.w ∧ 0 < w ∧ e.keyBits ≤ w ∧ i < N ∧
      Fits w (e.keysBase + packedWords N e.keyBits w) :=
  ⟨e.len, hv.w_eq.symm, hv.w_pos, hv.keyBits_le, hi, hf.of_le hv.bounds.1⟩

private theorem realizes_countBody :
    Realizes .exact countBody WordEncoding.encode WordEncoding.encode countStepSafe
      (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases d with ⟨⟨e, sh⟩, i⟩
    obtain ⟨hv, hi, hcnt⟩ := h
    have hw := hv.w_eq
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero, rad_readPacked_cs] at *
    first
    | exact rad_fit_radix hv
    | exact (rad_fit_len hv).of_le (Nat.succ_le_of_lt (by simpa [hw] using hcnt))
    | exact rad_read_key_safe hv hi hmem.frontier_fits
    | exact ⟨2 ^ e.radBits, hw.symm, hv.w_pos, hv.cntBits_le, rad_digit_lt _ _ _ _ _ _ _,
        hmem.frontier_fits.of_le (hv.cntWords_eq ▸ hv.bounds.2.2.2.2)⟩
    | exact Nat.one_le_two_pow.trans_eq (Nat.one_shiftLeft e.radBits).symm

private theorem realizes_prefixBody :
    Realizes .exact prefixBody WordEncoding.encode WordEncoding.encode prefixStepSafe
      (fun _ _ => 0) := by
  unfold prefixBody
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases d with ⟨⟨e, b⟩, acc⟩
    obtain ⟨hv, hb, hacc⟩ := h
    have hw := hv.w_eq
    have hbd := hv.bounds
    have hfit_len : Fits w e.len := hv.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.cntBits_le)
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    first
    | exact hfit_len.of_le (by simpa [hw] using hacc)
    | exact ⟨2 ^ e.radBits, hw.symm, hv.w_pos, hv.cntBits_le, hb,
        hmem.frontier_fits.of_le (hv.cntWords_eq ▸ hbd.2.2.2.2)⟩

private theorem realizes_scatterBody :
    Realizes .exact scatterBody WordEncoding.encode WordEncoding.encode scatterStepSafe
      (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals
    rcases d with ⟨⟨e, sh⟩, i⟩
    obtain ⟨hv, hi, hpos⟩ := h
    have hw := hv.w_eq
    have hbd := hv.bounds
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero, rad_readPacked_cs] at *
    first
    | exact rad_fit_radix hv
    | exact (rad_fit_len hv).of_le (Nat.succ_le_of_lt (by simpa [hw] using hpos))
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.keyBits_le, hi, hmem.frontier_fits.of_le hbd.1⟩
    | exact ⟨2 ^ e.radBits, hw.symm, hv.w_pos, hv.cntBits_le,
        hw ▸ rad_digit_lt e.keysBase e.keyBits w s.mem i sh e.radBits,
        hmem.frontier_fits.of_le (hv.cntWords_eq ▸ hbd.2.2.2.2)⟩
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.keyBits_le, hw ▸ hpos, hmem.frontier_fits.of_le hbd.2.1⟩
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.valBits_le, hi,
        hmem.frontier_fits.of_le (hbd.2.2.1 (by omega))⟩
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.valBits_le, hw ▸ hpos,
        hmem.frontier_fits.of_le (hbd.2.2.2.1 (by omega))⟩
    | exact Nat.one_le_two_pow.trans_eq (Nat.one_shiftLeft e.radBits).symm

private theorem realizes_countingPassAuxProg :
    Realizes .exact (fun (e, sh) => countingPassAuxProg e sh)
      WordEncoding.encode WordEncoding.encode
      (fun w (e, sh) s => RadixSortValid w e s ∧ Fits w sh) (fun _ _ => 0) := by
  have hpref := realizes_forRangeFoldProg realizes_prefixBody fun x s => by
    rw [prefixBody_cost]
    omega
  unfold countingPassAuxProg
  realize [realizes_fillConstProg, realizes_forRangeProg realizes_countBody countBody_cost_pos,
    hpref, realizes_forRangeProg realizes_scatterBody scatterBody_cost_pos]
  all_goals
    rcases d with ⟨e, sh⟩
    dsimp only at *
    obtain ⟨hv, hsh⟩ := h
    have hbd := hv.bounds
  · exact hbd.2.2.2.2
  · exact (countingPassAuxProg_spec hmem hv).1.1
  · rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right Nat.one_lt_two hv.radBits_lt
  · exact (countingPassAuxProg_spec hmem hv).1.2.1
  · exact (countingPassAuxProg_spec hmem hv).1.2.2

/-- Exact-basis uniform realization of `countingPassProg`. -/
theorem realizes_countingPassProg :
    Realizes .exact (fun ((e, rev), sh) => countingPassProg e rev sh)
      WordEncoding.encode WordEncoding.encode
      (fun w ((e, _), sh) s => RadixSortValid w e s ∧ Fits w sh) (fun _ _ => 0) := by
  unfold countingPassProg
  realize [realizes_countingPassAuxProg]
  all_goals
    rcases d with ⟨⟨e, rev⟩, sh⟩
    obtain ⟨hv, hsh⟩ := h
    first | exact hv | exact hv.swap | exact hsh

private theorem radixSortEven_loop_spec {w hp : ℕ} {e : RadixSortEnv} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : RadixSortValid w e s₀) :
    let pC := e.cntWords + 6 * 2 ^ e.radBits + 26 * e.len
    iterationSafe radixPairStepProg (fun w (e, sh) s =>
      RadixSortValid w e s ∧ sh + e.radBits + e.radBits ≤ 2 * hp * e.radBits) w e hp 0 s₀ ∧
    Memory.FramedTriple w s₀ (iterate radixPairStepProg e hp 0) (2 * hp * pC) e.workReg
      fun _ t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len t.mem =
          radixSortPasses e.radBits (2 * hp)
            (extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem) := by
  intro pC
  let xs := extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem
  let inv (p sh : ℕ) (t : Memory.State) : Prop :=
    sh = 2 * p * e.radBits ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
    extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len t.mem =
      radixSortPasses e.radBits (2 * p) xs
  have hsub0 : e.passReg 0 ⊆ e.workReg := by
    intro a ha
    simp only [RadixSortEnv.passReg, RadixSortEnv.workReg, ite_true, Set.mem_union] at ha ⊢
    tauto
  have hsub1 : e.passReg 1 ⊆ e.workReg := by
    intro a ha
    simp only [RadixSortEnv.passReg, RadixSortEnv.workReg, show (1 = 0) ↔ False by decide,
      ite_false, Set.mem_union] at ha ⊢
    tauto
  rw [show 2 * hp * pC = (2 * pC) * hp by ring]
  refine Memory.FramedTriple.iterate (c := 2 * pC) (a₀ := 0)
    (safe := fun w (e, sh) s =>
      RadixSortValid w e s ∧ sh + e.radBits + e.radBits ≤ 2 * hp * e.radBits) inv
    ⟨by simp, rfl, hwf, rfl⟩
    (fun p hp_lt sh t ⟨hsh_eq, htfr, hwt, hext⟩ _ => ?_)
    fun _ t ⟨_, htfr, hwt, hext⟩ _ => ⟨htfr, hwt, hext⟩
  · subst sh
    have hhv : RadixSortValid w e t := hv.of_frontier htfr
    have hle_sh2 : 2 * p * e.radBits + e.radBits + e.radBits ≤ 2 * hp * e.radBits :=
      (show 2 * p * e.radBits + e.radBits + e.radBits = (2 * p + 2) * e.radBits by ring) ▸
        Nat.mul_le_mul_right e.radBits (by omega)
    have hp0 := countingPassProg_framedTriple hwt hhv (rev := 0) (sh := 2 * p * e.radBits)
    obtain ⟨r₁, t₁, _, _, hp0_eq, _, ⟨ht₁fr, hwt₁⟩, hext₁⟩ :=
      Memory.FramedTriple.exists_eq hp0
    have hp1 := countingPassProg_framedTriple hwt₁ (hhv.of_frontier ht₁fr) (rev := 1)
      (sh := 2 * p * e.radBits + e.radBits)
    refine ⟨⟨hhv, hle_sh2⟩, ?_⟩
    unfold radixPairStepProg
    dsimp only
    refine ((hp0_eq.weaken hsub0 fun _ _ h _ => h).call (c₂ := pC) subset_rfl
      fun _ t₁' ⟨_, ht₁'⟩ _ => ?_).mono (by
        dsimp only [pC]
        omega) fun _ _ h => h
    subst ht₁'
    exact (hp1.weaken hsub1 fun _ _ h _ => h).call (c₂ := 0) subset_rfl
      fun _ t₂ ⟨⟨ht₂fr, hwt₂⟩, hext₂⟩ _ =>
        Memory.FramedTriple.pure (a := 2 * p * e.radBits + e.radBits + e.radBits)
          ⟨by ring, ht₂fr.trans (ht₁fr.trans htfr), hwt₂, by
            simp only [ite_true, ite_false, show (1 = 0) ↔ False by decide] at hext₁ hext₂
            rw [hext₂, hext₁, hext, show 2 * (p + 1) = (2 * p + 1) + 1 by omega, radixSortPasses,
              radixSortPasses,
              show (2 * p + 1) * e.radBits = 2 * p * e.radBits + e.radBits by ring]⟩

/-- Framed correctness-and-cost triple for `radixSortEvenProg`. -/
theorem radixSortEvenProg_framedTriple {w : ℕ} {e : RadixSortEnv} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : RadixSortValid w e s₀) {hp : ℕ}
    (hk : e.keyBits ≤ 2 * hp * e.radBits) :
    let pC := e.cntWords + 6 * 2 ^ e.radBits + 26 * e.len
    Memory.FramedTriple w s₀ (radixSortEvenProg e hp) (2 * hp * pC) e.workReg fun _ t =>
      let xs := extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem
      let out := extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len t.mem
      (t.frontier = s₀.frontier ∧ Memory.WellFormed w t) ∧
      out = radixSortPasses e.radBits (2 * hp) xs ∧ out.Perm xs ∧
      out.Pairwise (fun a b => a.1 ≤ b.1) := by
  have hloop := (radixSortEven_loop_spec hwf hv (hp := hp)).2
  unfold radixSortEvenProg
  refine (hloop.call subset_rfl fun _ t ⟨htfr, hwt, hext⟩ _ =>
    Memory.FramedTriple.pure (c := 0) (a := ()) ?_).mono (by simp) fun _ _ h => h
  have hbound : ∀ x ∈ extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem,
      x.1 < 2 ^ (2 * hp * e.radBits) := by
    intro x hx
    simp only [extractPairs, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (readPacked_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hk)
  have hps := radixSortPasses_perm_and_sorted
    (extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem) hbound
  exact ⟨⟨htfr, hwt⟩, hext, hext ▸ hps.1, hext ▸ hps.2⟩

private theorem realizes_radixPairStepProg :
    Realizes .exact radixPairStepProg WordEncoding.encode WordEncoding.encode
      (fun w (e, sh) s => RadixSortValid w e s ∧ Fits w (sh + e.radBits + e.radBits))
      (fun _ _ => 0) := by
  unfold radixPairStepProg
  realize [realizes_countingPassProg]
  all_goals
    rcases d with ⟨e, sh⟩
    dsimp only at *
    obtain ⟨hv, hsh⟩ := h
    first
    | exact hv
    | exact hsh.of_le (by omega)
    | (have hc0 := countingPassProg_framedTriple hmem hv (rev := 0) (sh := sh)
       have hfr0 := (framedTriple_iff_realization.mp hc0).2.2.2.1.1
       exact hv.of_frontier hfr0)
    | exact Nat.one_lt_two_pow_iff.mpr hv.w_pos.ne'

/-- Exact-basis uniform realization of `radixSortEvenProg`. -/
theorem realizes_radixSortEvenProg :
    Realizes .exact (fun (e, hp) => radixSortEvenProg e hp) WordEncoding.encode WordEncoding.encode
      (fun w (e, hp) s => RadixSortValid w e s ∧ Fits w (2 * hp * e.radBits))
      (fun _ _ => 0) := by
  have hpair_pos : ∀ x s, 1 ≤ memoryCost (radixPairStepProg x) s := fun ⟨e, sh⟩ s => by
    unfold radixPairStepProg
    dsimp only
    rw [memoryCost_bind']
    have := countingPassProg_cost_pos e 0 sh s
    omega
  unfold radixSortEvenProg
  realize [realizes_radixPairStepProg]
  rcases d with ⟨e, hp⟩
  exact iterationSafe_imp (radixSortEven_loop_spec hmem h.1).1
    (fun _ => rfl) (fun _ _ hs => ⟨hs.1, h.2.of_le hs.2⟩)

private theorem pairwise_le_nodup_iff_adj_ne {xs : List ℕ} (hpair : xs.Pairwise (· ≤ ·)) :
    xs.Nodup ↔ ∀ j (hj : j + 1 < xs.length), xs[j] ≠ xs[j + 1] := by
  constructor
  · intro hnd j hj
    exact (List.nodup_iff_injective_getElem.mp hnd).ne
      (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self j)) :
        (⟨j, by omega⟩ : Fin xs.length) ≠ ⟨j + 1, hj⟩)
  · intro hadj
    rw [List.pairwise_iff_getElem] at hpair
    have hlt : xs.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      induction j generalizing i with
      | zero => omega
      | succ j ih =>
        have hstep : xs[j] < xs[j + 1] := by
          have := hpair j (j + 1) (by omega) hj (Nat.lt_succ_self j)
          have := hadj j hj
          omega
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt' | rfl
        · exact (ih i hi (by omega) hlt').trans hstep
        · exact hstep
    exact List.nodup_iff_injective_getElem.mpr fun a b hab => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_ab | hgt_ab
      · exact absurd hab ((List.pairwise_iff_getElem.mp hlt _ _ a.isLt b.isLt hlt_ab).ne)
      · exact absurd hab.symm ((List.pairwise_iff_getElem.mp hlt _ _ b.isLt a.isLt hgt_ab).ne)

private theorem hasAdjDup_loop_spec {w : ℕ} {e : KeyArrayEnv} {s₀ : Memory.State}
    (hv : KeyArrayValid w e s₀) (hlen : 1 < e.len) :
    let ks := (List.range e.len).map (readPacked e.keysBase e.keyBits w s₀.mem)
    let st₀ := (readPacked e.keysBase e.keyBits w s₀.mem 0, 0)
    forRangeFoldSafe hasAdjDupBody
      (fun w ((e, i), _) s => KeyArrayValid w e s ∧ i + 1 < e.len) w e (e.len - 1) st₀ s₀ ∧
    Memory.FramedTriple w s₀ (forRangeFoldProg hasAdjDupBody e (e.len - 1) st₀) (2 * (e.len - 1)) ∅
      fun res t => t = s₀ ∧ res.2 ≤ 1 ∧
        (res.2 = 0 ↔ ∀ j (hj : j + 1 < ks.length), ks[j] ≠ ks[j + 1]) := by
  intro ks st₀
  obtain ⟨hw, hw_pos, hkb, hfit_len, hfr⟩ := hv
  let inv (k : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
    t = s₀ ∧ st.1 = readPacked e.keysBase e.keyBits w s₀.mem k ∧ st.2 ≤ 1 ∧
    (st.2 = 0 ↔ ∀ j, j < k → ∀ (hj : j + 1 < ks.length), ks[j]'(by omega) ≠ ks[j + 1]'hj)
  refine forRangeFoldProg_framed (body := hasAdjDupBody)
    (bodySafe := fun w ((e, i), _) s => KeyArrayValid w e s ∧ i + 1 < e.len) inv
    ⟨rfl, rfl, Nat.zero_le 1, by simp [st₀]⟩
    (fun k hk ⟨prev, dup⟩ t ⟨ht, hprev, hdup, hadj⟩ _ => ?_)
    fun ⟨_, dup⟩ t ⟨ht, _, hdup, hadj⟩ _ =>
      ⟨ht, hdup, by
        rw [hadj]
        refine ⟨fun h j hj => h j (Nat.lt_sub_of_add_lt (by simpa [ks] using hj)) hj,
          fun h j _ hj => h j hj⟩⟩
  dsimp only at hprev hdup hadj
  subst t prev
  have hcur_spec := framedTriple_readPackedGen (base := e.keysBase) (offset := 0) (k := e.keyBits)
    (N := e.len) (idx := k + 1) hw_pos (by omega) (by omega)
  refine ⟨⟨⟨hw, hw_pos, hkb, hfit_len, hfr⟩, by omega⟩, ?_⟩
  unfold hasAdjDupBody
  dsimp only
  rw [hw]
  framed_triple
  refine ⟨rfl, rfl, by
    dsimp only
    split_ifs <;> omega, ?_⟩
  split_ifs with heq
  · constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      have hbad := h k (Nat.lt_succ_self k) (by simpa [ks] using Nat.add_lt_of_lt_sub hk)
      simp only [ks, List.getElem_map, List.getElem_range] at hbad
      exact absurd heq hbad
  · rw [hadj]
    refine ⟨fun h j hj hj1 => ?_, fun h j hj hj1 => h j (by omega) hj1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h j hlt hj1
    · simpa [ks] using heq

/-- Framed correctness-and-cost triple for `hasAdjDupProg`. -/
theorem hasAdjDupProg_framedTriple {w : ℕ} {s₀ : Memory.State} {e : KeyArrayEnv}
    (hv : KeyArrayValid w e s₀) :
    let ks := (List.range e.len).map (readPacked e.keysBase e.keyBits w s₀.mem)
    Memory.FramedTriple w s₀ (hasAdjDupProg e) (2 * e.len) ∅ fun dup t =>
      t = s₀ ∧ dup ≤ 1 ∧ (dup = 0 ↔ ∀ j (hj : j + 1 < ks.length), ks[j] ≠ ks[j + 1]) ∧
      (ks.Pairwise (· ≤ ·) → (dup = 0 ↔ ks.Nodup)) := by
  intro ks
  unfold hasAdjDupProg
  by_cases hle : e.len ≤ 1
  · rw [ite_eq_left hle]
    refine .pure ⟨rfl, Nat.zero_le 1, ⟨fun _ j hj => by
        simp only [ks, List.length_map, List.length_range] at hj
        omega, fun _ => rfl⟩,
      fun _ => ⟨fun _ => ?_, fun _ => rfl⟩⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [ks, h0]
    · simp [ks, h1]
  · have hlt : 1 < e.len := by omega
    rw [ite_eq_right hle]
    have ⟨hw, hw_pos, _, _, hfr⟩ := hv
    have hr0 := framedTriple_readPacked0 (base := e.keysBase) (k := e.keyBits) (N := e.len)
      (idx := 0) hw_pos (by omega) hfr
    have hloop := (hasAdjDup_loop_spec hv hlt).2
    rw [hw]
    refine (hr0.call (c₂ := 2 * (e.len - 1) + 0) subset_rfl
      fun prev0 t ⟨hprev0, ht⟩ _ => ?_).mono (by omega) fun _ t h => h
    subst hprev0 ht
    exact hloop.call subset_rfl fun res t ⟨ht, hdup, hadj⟩ _ =>
      Memory.FramedTriple.pure (a := res.2)
        ⟨ht, hdup, hadj, fun hp => hadj.trans (pairwise_le_nodup_iff_adj_ne hp).symm⟩

private theorem realizes_hasAdjDupBody :
    Realizes .exact hasAdjDupBody WordEncoding.encode WordEncoding.encode
      (fun w ((e, i), _) s => KeyArrayValid w e s ∧ i + 1 < e.len) (fun _ _ => 0) := by
  unfold hasAdjDupBody
  realize [realizes_readPackedGen]
  all_goals
    rcases d with ⟨⟨e, i⟩, prev, dup⟩
    obtain ⟨⟨hw, hw_pos, hkb, hfit_len, hfr⟩, hi⟩ := h
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    first
    | fits
    | exact ⟨e.len, hw.symm, hw_pos, hkb, hi, hmem.frontier_fits.of_le hfr⟩

/-- Exact-basis uniform realization of `hasAdjDupProg`. -/
theorem realizes_hasAdjDupProg :
    Realizes .exact hasAdjDupProg WordEncoding.encode WordEncoding.encode KeyArrayValid
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_hasAdjDupBody fun x s => by
    unfold hasAdjDupBody
    simp only [readPackedGenProg, memoryCost_bind', memoryCost_readPackedProg]
    omega
  unfold hasAdjDupProg
  realize [hloop, realizes_readPackedGen]
  all_goals
    obtain ⟨hw, hw_pos, hkb, hfit_len, hfr⟩ := h
    have h1_fits : Fits w 1 := Nat.one_lt_two_pow_iff.mpr hw_pos.ne'
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    first
    | exact h1_fits
    | exact hc.le
    | exact ⟨d.len, hw.symm, hw_pos, hkb, by omega, hmem.frontier_fits.of_le hfr⟩
    | rw [hw]
      exact (hasAdjDup_loop_spec (w := w) ⟨hw, hw_pos, hkb, hfit_len, hfr⟩ (by omega)).1

end Cslib.DataStructure.Dictionary.WordRAM

end
