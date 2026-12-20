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

private theorem radixSortPasses_perm_and_mod (rB passes : ℕ) (xs : List (ℕ × ℕ)) :
    (radixSortPasses rB passes xs).Perm xs ∧
      (radixSortPasses rB passes xs).Pairwise
        (fun a b => a.1 % 2 ^ (passes * rB) ≤ b.1 % 2 ^ (passes * rB)) := by
  induction passes with
  | zero => exact ⟨.refl xs, List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => by simp [Nat.mod_one]⟩
  | succ p ih =>
    refine ⟨(countingSortPure_perm (2 ^ rB) (fun x : ℕ × ℕ => (x.1 / 2 ^ (p * rB)) % 2 ^ rB) _
      fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos rB)).trans ih.1,
      (countingSortPure_stable (2 ^ rB) _ ih.2).imp fun {a b} hab => ?_⟩
    simp only [Nat.succ_mul, Nat.pow_add, Nat.mod_mul]
    rcases hab with hlt | ⟨heq, hle⟩
    · have := Nat.mod_lt a.1 (Nat.two_pow_pos (p * rB))
      have := Nat.mul_le_mul_left (2 ^ (p * rB)) hlt
      grind
    · rw [heq]
      omega

/-- `radixSortPasses rB passes xs` permutes `xs` and sorts pairs in nondecreasing key order when
all keys have at most `passes * rB` bits. -/
theorem radixSortPasses_perm_and_sorted {rB passes : ℕ} (xs : List (ℕ × ℕ))
    (hb : ∀ x ∈ xs, x.1 < 2 ^ (passes * rB)) :
    (radixSortPasses rB passes xs).Perm xs ∧
      (radixSortPasses rB passes xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  obtain ⟨hp, hm⟩ := radixSortPasses_perm_and_mod rB passes xs
  refine ⟨hp, hm.imp_of_mem fun {a b} ha hbm hle => ?_⟩
  rwa [Nat.mod_eq_of_lt (hb a (hp.subset ha)), Nat.mod_eq_of_lt (hb b (hp.subset hbm))] at hle

/-- A duplicate-free sorted permutation of pairs `(x.1, f x)` for `x ∈ S` recovers the canonical
increasing enumeration `S.orderEmbOfFin hS`. -/
theorem sorted_perm_eq_orderEmbOfFin {U m : ℕ} {S : Finset (Fin U)} (hS : S.card = m)
    {f : Fin U → ℕ} {xs out : List (ℕ × ℕ)} (hl : xs.length = m)
    (hnd : (xs.map Prod.fst).Nodup) (hm : ∀ p ∈ xs, ∃ x ∈ S, p.1 = x.val ∧ p.2 = f x)
    (hp : out.Perm xs) (hs : out.Pairwise (fun a b => a.1 ≤ b.1)) :
    ∀ r : Fin m, out[r.val]'((hp.length_eq.trans hl) ▸ r.isLt) =
      ((S.orderEmbOfFin hS r).val, f (S.orderEmbOfFin hS r)) := by
  have hlen : out.length = m := hp.length_eq.trans hl
  have hmem (r : Fin m) := hm (out[r.val]'(hlen ▸ r.isLt)) (hp.subset (List.getElem_mem _))
  let g : Fin m → Fin U := fun r =>
    ⟨(out[r.val]'(hlen ▸ r.isLt)).1, (hmem r).elim fun x hx => hx.2.1 ▸ x.isLt⟩
  have hmono : StrictMono g := fun a b hab => by
    have hinj := List.nodup_iff_injective_getElem.mp ((hp.map Prod.fst).nodup_iff.mpr hnd)
    have hne : out[a.val].1 ≠ out[b.val].1 := by
      simpa using hinj.ne
        (Fin.ne_of_val_ne (Nat.ne_of_lt hab) :
          (⟨a.val, by simp [a.isLt, hlen]⟩ : Fin (out.map Prod.fst).length) ≠
            ⟨b.val, by simp [b.isLt, hlen]⟩)
    exact Fin.mk_lt_mk.mpr (lt_of_le_of_ne (List.pairwise_iff_getElem.mp hs _ _ _ _ hab) hne)
  have hemb : OrderEmbedding.ofStrictMono g hmono = S.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique' hS fun r => by
      obtain ⟨x, hxS, hx1, _⟩ := hmem r
      rwa [show OrderEmbedding.ofStrictMono g hmono r = x from Fin.ext hx1]
  intro r
  obtain ⟨x, _, hx1, hx2⟩ := hmem r
  have hx : x = S.orderEmbOfFin hS r :=
    Fin.ext (hx1.symm.trans (congrArg (fun e => (e r).val) hemb))
  exact Prod.ext (hx1.trans (congrArg Fin.val hx)) (hx2.trans (congrArg f hx))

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
  · simp only [region_simps, RadixSortEnv.swap, Set.mem_union] at ha ⊢
    tauto
  · have h := hv.disj
    simp only [region_simps, RadixSortEnv.swap, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at h ⊢
    grind [Disjoint.symm]

private theorem RadixSortValid.disj_pairs {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) :
    Disjoint e.keysReg e.tmpKeysReg ∧ Disjoint e.keysReg e.valsReg ∧
    Disjoint e.keysReg e.tmpValsReg ∧ Disjoint e.keysReg e.cntReg ∧
    Disjoint e.tmpKeysReg e.valsReg ∧ Disjoint e.tmpKeysReg e.tmpValsReg ∧
    Disjoint e.tmpKeysReg e.cntReg ∧ Disjoint e.valsReg e.tmpValsReg ∧
    Disjoint e.valsReg e.cntReg ∧ Disjoint e.tmpValsReg e.cntReg := by
  have h := hv.disj
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at h
  tauto

/-- Region end-address bounds for every buffer in a valid `RadixSortEnv` state. -/
theorem RadixSortValid.bounds {w : ℕ} {e : RadixSortEnv} {s : Memory.State}
    (hv : RadixSortValid w e s) :
    e.keysBase + packedWords e.len e.keyBits w ≤ s.frontier ∧
    e.tmpKeysBase + packedWords e.len e.keyBits w ≤ s.frontier ∧
    (0 < e.valBits → e.valsBase + packedWords e.len e.valBits w ≤ s.frontier) ∧
    (0 < e.valBits → e.tmpValsBase + packedWords e.len e.valBits w ≤ s.frontier) ∧
    e.cntBase + e.cntWords ≤ s.frontier := by
  have hreg (b k : ℕ) (hsub : e.reg b k ⊆ e.workReg) : b + packedWords e.len k w ≤ s.frontier :=
    packedWords_add_le_of_subset
      (fun _ hm => hsub (by simpa only [RadixSortEnv.reg, hv.w_eq] using hm)) hv.work_lt
  refine ⟨hreg _ _ fun _ h => by simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, h],
    hreg _ _ fun _ h => by simp [RadixSortEnv.workReg, RadixSortEnv.tmpKeysReg, h],
    fun hvB => hreg _ _ fun _ h => by simp [RadixSortEnv.workReg, RadixSortEnv.valsReg, hvB, h],
    fun hvB => hreg _ _ fun _ h => by simp [RadixSortEnv.workReg, RadixSortEnv.tmpValsReg, hvB, h],
    ico_add_le_of_subset (hv.cntWords_eq ▸ by simp [packedWords]) (fun _ h => Or.inr h) hv.work_lt⟩

/-- Transport `RadixSortValid` across an unchanged memory frontier. -/
theorem RadixSortValid.of_frontier {w : ℕ} {e : RadixSortEnv} {s t : Memory.State}
    (hv : RadixSortValid w e s) (hfr : t.frontier = s.frontier) : RadixSortValid w e t :=
  { hv with work_lt := fun a ha => hfr ▸ hv.work_lt a ha }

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
  have hxs_len : xs.length = e.len := by simp [xs, extractPairs]
  refine forRangeProg_framed (bodySafe := countStepSafe)
    (fun k t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      ∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t.mem b =
        ((xs.take k).filter fun x => decide (d x.1 = b)).length)
    ⟨rfl, hwf, fun b hb => by simp [hzero b hb]⟩
    (fun k hk t ⟨htfr, hwt, hcnt⟩ hmod => ?_)
    fun t ⟨htfr, hwt, hcnt⟩ _ => ⟨htfr, hwt, fun b hb => by
      simpa only [List.take_of_length_le hxs_len.le] using hcnt b hb⟩
  have hk_keys : readPacked e.keysBase e.keyBits w t.mem k = (xs[k]'(by omega)).1 := by
    simp only [xs, extractPairs, List.getElem_map, List.getElem_range]
    exact readPacked_congr hv.w_pos (fun a ha => hmod.mem_eq_of_disjoint hv.disj_pairs.2.2.2.1.symm
      (hv.work_lt a (by simp [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.reg,
        hv.w_eq, ha]))
      (by simpa only [RadixSortEnv.keysReg, RadixSortEnv.reg, hv.w_eq, Set.mem_Ico] using ha)) hk
  let b₀ := d (xs[k]'(by omega)).1
  have hbx : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hcnt_lt : readPacked e.cntBase e.cntBits w t.mem b₀ + 1 ≤ e.len := by
    have hle := (List.length_filter_le (fun x => decide (d x.1 = b₀)) (xs.take (k + 1))).trans
      (List.length_take_le' _ _)
    rw [List.take_succ_eq_append_getElem (by omega), List.filter_append] at hle
    simpa [b₀, hcnt _ hbx, hxs_len] using hle
  have hk_spec := framedTriple_readPacked0 hv.w_pos hk (hv.of_frontier htfr).bounds.1
  have hc_spec := framedTriple_readPacked0 hv.w_pos hbx
    (hv.cntWords_eq ▸ (hv.of_frontier htfr).bounds.2.2.2.2)
  have hw_spec := framedTriple_writePacked0 (S := e.cntReg) (s := t) (idx := b₀)
    (val := readPacked e.cntBase e.cntBits w t.mem b₀ + 1) hv.w_pos hv.cntBits_le hbx hwt
    (hv.cntWords_eq ▸ (hv.of_frontier htfr).bounds.2.2.2.2) (hv.cntWords_eq ▸ subset_rfl)
  refine ⟨⟨hv.of_frontier htfr, hk, by
    simpa only [countStepSafe, hk_keys, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, b₀, d] using Nat.lt_of_succ_le hcnt_lt⟩, ?_⟩
  dsimp only [countBody]
  rw [hv.w_eq]
  framed_triple [hk_keys, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨htfr, wellFormed_writePacked hv.cntBits_le hwt, fun b hb => ?_⟩
  rw [List.take_succ_eq_append_getElem (by omega), List.filter_append]
  rcases eq_or_ne b b₀ with rfl | hne
  · rw [readPacked_writePacked_self _ _ _ _ _ (lt_of_le_of_lt hcnt_lt hv.len_lt)]
    simp [b₀, hcnt _ hbx]
  · rw [readPacked_writePacked_of_ne hv.w_pos _ hne, hcnt b hb]
    simp [b₀, Ne.symm hne]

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
  refine forRangeFoldProg_framed (body := prefixBody) (bodySafe := prefixStepSafe)
    (fun k acc t => acc = ∑ u ∈ Finset.range k, cnt0 u ∧ t.frontier = s.frontier ∧
      Memory.WellFormed w t ∧
      (∀ b < k, readPacked e.cntBase e.cntBits w t.mem b = ∑ u ∈ Finset.range b, cnt0 u) ∧
      (∀ b, k ≤ b → b < 2 ^ e.radBits → readPacked e.cntBase e.cntBits w t.mem b = cnt0 b))
    ⟨rfl, rfl, hwf, fun _ h => absurd h (Nat.not_lt_zero _), fun b _ hb => hcnt0 b hb⟩
    (fun k hk acc t ⟨hacc_eq, htfr, hwt, hpref, hrest⟩ _ => ?_)
    fun _ t ⟨_, htfr, hwt, hpref, _⟩ _ => ⟨htfr, hwt, hpref⟩
  have hsum_k1 : ∑ u ∈ Finset.range (k + 1), cnt0 u ≤ e.len :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono hk)).trans hsum_le
  have hacc_lt : acc < 2 ^ e.cntBits := by
    rw [Finset.sum_range_succ, ← hacc_eq] at hsum_k1
    exact lt_of_le_of_lt (by omega) hv.len_lt
  have hfr_c : e.cntBase + packedWords (2 ^ e.radBits) e.cntBits w ≤ t.frontier :=
    htfr.symm ▸ hv.cntWords_eq ▸ hv.bounds.2.2.2.2
  have hc_spec := framedTriple_readPacked0 (N := 2 ^ e.radBits) hv.w_pos hk hfr_c
  have hw_spec := framedTriple_writePacked0 (S := e.cntReg) (N := 2 ^ e.radBits) (val := acc)
    hv.w_pos hv.cntBits_le hk hwt hfr_c (hv.cntWords_eq ▸ subset_rfl)
  refine ⟨⟨hv.of_frontier htfr, hk,
    by simpa [hrest k le_rfl hk, hacc_eq, Finset.sum_range_succ] using hsum_k1⟩, ?_⟩
  dsimp only [prefixBody]
  rw [hv.w_eq]
  framed_triple
  refine ⟨by rw [hacc_eq, hrest k le_rfl hk, Finset.sum_range_succ], htfr,
    wellFormed_writePacked hv.cntBits_le hwt, fun j hj => ?_, fun j hkj hjR =>
      (readPacked_writePacked_of_ne hv.w_pos _ (by omega) _).trans (hrest j (by omega) hjR)⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact (readPacked_writePacked_of_ne hv.w_pos _ hlt.ne _).trans (hpref j hlt)
  · rw [readPacked_writePacked_self _ _ _ _ _ hacc_lt, hacc_eq]

private theorem extractPairs_flatMap_range {kb vb kB vB w len : ℕ} {m : ℕ → ℕ}
    (R : ℕ) (f : ℕ → List (ℕ × ℕ)) (hlen : len = ∑ u ∈ Finset.range R, (f u).length)
    (hmem : ∀ b < R, ∀ j (hj : j < (f b).length),
      let pos := (∑ u ∈ Finset.range b, (f u).length) + j
      (readPacked kb kB w m pos, readPacked vb vB w m pos) = (f b)[j]'hj) :
    extractPairs kb vb kB vB w len m = (List.range R).flatMap f := by
  subst hlen
  induction R with
  | zero => simp [extractPairs]
  | succ R ih =>
    rw [extractPairs, Finset.sum_range_succ, List.range_add, List.map_append, List.map_map,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, ← extractPairs,
      ih fun b hb => hmem b (Nat.lt_succ_of_lt hb)]
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simpa using hmem R (Nat.lt_succ_self R) j (by simpa using hj)

private theorem scatterStep_spec {w sh k pos : ℕ} {e : RadixSortEnv} {t : Memory.State}
    (hk : k < e.len) (hpos : pos < e.len) (hwt : Memory.WellFormed w t) (hv : RadixSortValid w e t)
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
  obtain ⟨_, _, _, _, htk_v, htk_tv, htk_c, _, hv_c, htv_c⟩ := hv.disj_pairs
  have hbd := hv.bounds
  have hw := hv.w_eq
  have hcw := hv.cntWords_eq
  simp only [region_simps, hw, hcw] at htk_c
  have hb₀ : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hk_spec := framedTriple_readPacked0 hv.w_pos hk hbd.1
  have hc_spec := framedTriple_readPacked0 hv.w_pos hb₀ (hcw ▸ hbd.2.2.2.2)
  have hwc_spec := framedTriple_writePacked0 (S := e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg) (s := t)
    (idx := b₀) (val := pos + 1) hv.w_pos hv.cntBits_le hb₀ hwt (hcw ▸ hbd.2.2.2.2)
    (hcw ▸ Set.subset_union_right)
  let t1 : Memory.State := ⟨writePacked e.cntBase e.cntBits w t.mem b₀ (pos + 1), t.frontier⟩
  have hwtk_spec := framedTriple_writePacked0 (S := e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg)
    (s := t1) (N := e.len) (idx := pos) (val := kv.1) hv.w_pos hv.keyBits_le hpos
    (wellFormed_writePacked hv.cntBits_le hwt) hbd.2.1
    (hw ▸ Set.subset_union_left.trans Set.subset_union_left)
  let t2 : Memory.State := ⟨writePacked e.tmpKeysBase e.keyBits w t1.mem pos kv.1, t.frontier⟩
  have hwt2 : Memory.WellFormed w t2 :=
    wellFormed_writePacked hv.keyBits_le (wellFormed_writePacked hv.cntBits_le hwt)
  have hcnt2 (b : ℕ) (hb : b < 2 ^ e.radBits) : readPacked e.cntBase e.cntBits w t2.mem b =
      if b = b₀ then pos + 1 else readPacked e.cntBase e.cntBits w t.mem b := by
    rw [readPacked_writePacked_ico_disjoint hv.w_pos hb hpos htk_c.symm]
    rcases eq_or_ne b b₀ with rfl | heqb
    · simpa only [↓reduceIte] using
        readPacked_writePacked_self _ _ _ _ _ (lt_of_le_of_lt hpos hv.len_lt)
    · simpa only [heqb, ↓reduceIte] using readPacked_writePacked_of_ne hv.w_pos t.mem heqb (pos + 1)
  have hkeys2 (j : ℕ) (hj : j < e.len) : readPacked e.tmpKeysBase e.keyBits w t2.mem j =
      if j = pos then kv.1 else readPacked e.tmpKeysBase e.keyBits w t.mem j := by
    rcases eq_or_ne j pos with rfl | heqj
    · simpa only [↓reduceIte] using
        readPacked_writePacked_self _ _ _ _ _ (hk_eq ▸ readPacked_lt _ _ _ _ _)
    · simpa only [heqj, ↓reduceIte] using (readPacked_writePacked_of_ne hv.w_pos _ heqj _).trans
        (readPacked_writePacked_ico_disjoint hv.w_pos hj hb₀ htk_c)
  change readPacked e.cntBase e.cntBits w t.mem b₀ = pos at hcnt_b
  dsimp only [scatterBody]
  rw [hw]
  by_cases hvB : 0 < e.valBits
  · simp only [region_simps, hvB, ↓reduceIte, hw, hcw] at htk_v htk_tv hv_c htv_c
    have hv_spec := framedTriple_readPacked0 hv.w_pos hk (hbd.2.2.1 hvB) (base := e.valsBase)
      (k := e.valBits) (s := t2)
    have hvc : readPacked e.valsBase e.valBits w t2.mem k = kv.2 := by
      rw [readPacked_writePacked_ico_disjoint hv.w_pos hk hpos htk_v.symm,
        readPacked_writePacked_ico_disjoint hv.w_pos hk hb₀ hv_c, hv_eq]
    have hwtv_spec := framedTriple_writePacked0 (S := e.tmpKeysReg ∪ e.tmpValsReg ∪ e.cntReg)
      (s := t2) (N := e.len) (idx := pos) (val := kv.2) hv.w_pos hv.valBits_le hpos hwt2
      (hbd.2.2.2.1 hvB) (fun _ ha => Or.inl (Or.inr (by
        simpa only [RadixSortEnv.tmpValsReg, RadixSortEnv.reg, hvB, ↓reduceIte, hw] using ha)))
    framed_triple [hvB, hk_eq, hcnt_b, hvc, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod]
    refine ⟨rfl, wellFormed_writePacked hv.valBits_le hwt2,
      fun b hb =>
        (readPacked_writePacked_ico_disjoint hv.w_pos hb hpos htv_c.symm).trans (hcnt2 b hb),
      fun j hj => ?_⟩
    rw [readPacked_writePacked_ico_disjoint hv.w_pos hj hpos htk_tv, hkeys2 j hj]
    rcases eq_or_ne j pos with rfl | heqj
    · simp only [↓reduceIte,
        readPacked_writePacked_self _ _ _ _ _ (hv_eq ▸ readPacked_lt _ _ _ _ _)]
    · dsimp only [t2, t1]
      rw [ite_eq_right heqj, ite_eq_right heqj, readPacked_writePacked_of_ne hv.w_pos _ heqj,
        readPacked_writePacked_ico_disjoint hv.w_pos hj hpos htk_tv.symm,
        readPacked_writePacked_ico_disjoint hv.w_pos hj hb₀ htv_c]
  · framed_triple [hvB, hk_eq, hcnt_b, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod]
    refine ⟨rfl, hwt2, hcnt2, fun j hj => ?_⟩
    change (readPacked e.tmpKeysBase e.keyBits w t2.mem j,
      readPacked e.tmpValsBase e.valBits w t2.mem j) = _
    simp only [hkeys2 j hj, Nat.eq_zero_of_not_pos hvB, readPacked_zero_bits] at hv_eq ⊢
    split_ifs <;> exact Prod.ext rfl (by first | exact hv_eq | rfl)

private theorem countingPass_bucket_sum_eq {w sh : ℕ} (e : RadixSortEnv) (mem : ℕ → ℕ) :
    ∑ u ∈ Finset.range (2 ^ e.radBits),
      ((extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len mem).filter
        fun x => decide ((x.1 / 2 ^ sh) % 2 ^ e.radBits = u)).length = e.len := by
  have hlen := (countingSortPure_perm (2 ^ e.radBits)
    (fun x : ℕ × ℕ => (x.1 / 2 ^ sh) % 2 ^ e.radBits)
    (extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len mem)
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)).length_eq
  rw [countingSortPure, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range] at hlen
  simpa [extractPairs] using hlen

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
  have hsum_all : pref (2 ^ e.radBits) = e.len := countingPass_bucket_sum_eq e s₀Mem
  have hpref_le {u v : ℕ} (huv : u < v) : pref u + (bucket u).length ≤ pref v :=
    Finset.sum_range_succ (fun i => (bucket i).length) u ▸
      Finset.sum_le_sum_of_subset (Finset.range_mono huv)
  refine forRangeProg_framed (bodySafe := scatterStepSafe)
    (fun k t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ b < 2 ^ e.radBits, readPacked e.cntBase e.cntBits w t.mem b =
        pref b + ((xs.take k).filter fun x => decide (d x.1 = b)).length) ∧
      (∀ b < 2 ^ e.radBits, ∀ j (hj : j < ((xs.take k).filter fun x =>
          decide (d x.1 = b)).length),
        (readPacked e.tmpKeysBase e.keyBits w t.mem (pref b + j),
         readPacked e.tmpValsBase e.valBits w t.mem (pref b + j)) =
          ((xs.take k).filter fun x => decide (d x.1 = b))[j]'hj))
    ⟨rfl, hwf, fun b hb => by simpa [pref, bucket] using hcnt0 b hb,
      fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun k hk t ⟨htfr, hwt, hcnt, hout⟩ hmod => ?_)
    fun t ⟨htfr, hwt, _, hout⟩ _ => ⟨htfr, hwt,
      extractPairs_flatMap_range (2 ^ e.radBits) bucket hsum_all.symm fun b hb j hj => by
        simpa only [List.take_of_length_le hxs_len.le] using
          hout b hb j (by simpa only [List.take_of_length_le hxs_len.le] using hj)⟩
  obtain ⟨hk_tk, _, hk_tv, hk_c, htk_v, _, _, hv_tv, hv_c, _⟩ := hv.disj_pairs
  have hk_eq : readPacked e.keysBase e.keyBits w t.mem k = (xs[k]'(by omega)).1 := by
    simp only [xs, extractPairs, List.getElem_map, List.getElem_range]
    exact readPacked_congr hv.w_pos (fun a ha => by
      have ha' : a ∈ e.keysReg := by
        simpa only [RadixSortEnv.keysReg, RadixSortEnv.reg, hv.w_eq, Set.mem_Ico] using ha
      exact (hmod.mem_eq_of_disjoint ((hk_tk.symm.union_left hk_tv.symm).union_left hk_c.symm)
        (hv.work_lt a (by simp [RadixSortEnv.workReg, ha'])) ha').trans (hkeys a ha')) hk
  have hv_eq : readPacked e.valsBase e.valBits w t.mem k = (xs[k]'(by omega)).2 := by
    simp only [xs, extractPairs, List.getElem_map, List.getElem_range]
    rcases Nat.eq_zero_or_pos e.valBits with hv0 | hvB
    · simp [hv0, readPacked_zero_bits]
    · exact readPacked_congr hv.w_pos (fun a ha => by
        have ha' : a ∈ e.valsReg := by
          simpa only [RadixSortEnv.valsReg, RadixSortEnv.reg, hvB, ↓reduceIte, hv.w_eq,
            Set.mem_Ico] using ha
        exact (hmod.mem_eq_of_disjoint ((htk_v.union_left hv_tv.symm).union_left hv_c.symm)
          (hv.work_lt a (by simp [RadixSortEnv.workReg, ha'])) ha').trans (hvals a ha')) hk
  let b₀ := d (xs[k]'(by omega)).1
  have hb₀ : b₀ < 2 ^ e.radBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have htake_step (b : ℕ) : ((xs.take (k + 1)).filter fun x => decide (d x.1 = b)) =
      ((xs.take k).filter fun x => decide (d x.1 = b)) ++
        if b = b₀ then [xs[k]'(by omega)] else [] := by
    rw [List.take_succ_eq_append_getElem (by omega), List.filter_append]
    by_cases h : b = b₀
    · simp [b₀, h]
    · simp [b₀, h, Ne.symm h]
  have htake_lt :
      ((xs.take k).filter fun x => decide (d x.1 = b₀)).length < (bucket b₀).length := by
    have := List.Sublist.length_le
      ((List.take_sublist (k + 1) xs).filter fun x => decide (d x.1 = b₀))
    simpa [htake_step b₀] using this
  let pos := pref b₀ + ((xs.take k).filter fun x => decide (d x.1 = b₀)).length
  have hpos_lt : pos < e.len := by
    have := hpref_le hb₀
    omega
  refine ⟨⟨hv.of_frontier htfr, hk, by
    dsimp only [scatterStepSafe]
    rw [hk_eq, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    exact (hcnt b₀ hb₀).symm ▸ hpos_lt⟩, ?_⟩
  refine (scatterStep_spec hk hpos_lt hwt (hv.of_frontier htfr) hk_eq hv_eq (hcnt b₀ hb₀)).mono
    le_rfl fun () t' ⟨ht'fr, hwt', hcnt', hout'⟩ => ⟨ht'fr.trans htfr, hwt', fun b hb => ?_,
      fun b hb j hj => ?_⟩
  · rw [hcnt' b hb, htake_step b]
    rcases eq_or_ne b b₀ with rfl | heqb
    · simp [pos, b₀, d, Nat.add_assoc]
    · simp [b₀, d, heqb, hcnt b hb]
  · have hjb : j < (bucket b).length :=
      hj.trans_le (List.Sublist.length_le ((List.take_sublist _ _).filter _))
    have hpref_b := hpref_le hb
    rw [hout' _ (by omega)]
    rcases eq_or_ne b b₀ with rfl | heqb
    · rw [List.getElem_of_eq (by simpa using htake_step b₀) hj]
      rcases eq_or_ne j ((xs.take k).filter fun x => decide (d x.1 = b₀)).length with rfl | heqj
      · simp [pos]
      · have hj' : j < ((xs.take k).filter fun x => decide (d x.1 = b₀)).length := by
          simp only [htake_step b₀, ↓reduceIte, List.length_append, List.length_singleton] at hj
          omega
        rw [ite_eq_right (by omega), hout b₀ hb j hj', List.getElem_append_left hj']
    · have htake_eq : ((xs.take (k + 1)).filter fun x => decide (d x.1 = b)) =
          ((xs.take k).filter fun x => decide (d x.1 = b)) := by simpa [heqb] using htake_step b
      have hne : pref b + j ≠ pos := by
        rcases lt_or_gt_of_ne heqb with h | h
        · have := hpref_le h
          omega
        · have := hpref_le h
          omega
      rw [ite_eq_right hne, hout b hb j (htake_eq ▸ hj)]
      exact List.getElem_of_eq htake_eq.symm _

private theorem countingPassAux_src_eq {w : ℕ} {e : RadixSortEnv} {s s' : Memory.State}
    (hv : RadixSortValid w e s) (hmod : Memory.Modifies e.cntReg s s') :
    (∀ a ∈ e.keysReg, s'.mem a = s.mem a) ∧ (∀ a ∈ e.valsReg, s'.mem a = s.mem a) :=
  ⟨fun a ha => hmod.mem_eq_of_disjoint hv.disj_pairs.2.2.2.1.symm
      (hv.work_lt a (by simp [RadixSortEnv.workReg, ha])) ha,
    fun a ha => hmod.mem_eq_of_disjoint hv.disj_pairs.2.2.2.2.2.2.2.2.1.symm
      (hv.work_lt a (by simp [RadixSortEnv.workReg, ha])) ha⟩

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
  obtain ⟨_, s₁, _, hs₁, hfill_eq, hmod₁, hfr₁, hwf₁, hzero₁⟩ :=
    (fillConstProg_spec hwf (Nat.two_pow_pos w)
      (hwf.frontier_fits.of_le (le_trans (Nat.le_add_left _ _) hv.bounds.2.2.2.2))
      hv.bounds.2.2.2.2).exists_eq
  obtain ⟨hkeys₁, hvals₁⟩ := countingPassAux_src_eq hv hmod₁
  have hxs₁ : extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₁.mem =
      extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem :=
    List.map_congr_left fun i hi => Prod.ext
      (readPacked_congr hv.w_pos
        (fun a ha => hkeys₁ a (by simpa only [region_simps, hv.w_eq] using ha))
        (List.mem_range.mp hi)) <|
      (Nat.eq_zero_or_pos e.valBits).elim (fun h => by simp [h, readPacked_zero_bits]) fun hvB =>
        readPacked_congr hv.w_pos
          (fun a ha => hvals₁ a (by simpa only [region_simps, hvB, ↓reduceIte, hv.w_eq] using ha))
          (List.mem_range.mp hi)
  obtain ⟨hsafe_cnt, hcnt_spec⟩ := countingPass_count_spec (sh := sh) hwf₁ (hv.of_frontier hfr₁)
    fun b hb => readPacked_eq_zero_of_zero_range hv.w_pos hb fun a ha1 ha2 => by
      rw [hv.cntWords_eq] at hzero₁
      simpa [Nat.add_sub_cancel' ha1] using hzero₁ (a - e.cntBase) (by omega)
  obtain ⟨_, s₂, _, hs₂, hcnt_eq, hmod₂, hfr₂, hwf₂, hcnt_val₂⟩ := hcnt_spec.exists_eq
  obtain ⟨hsafe_pref, hpref_spec⟩ := countingPass_prefix_spec hwf₂
    ((hv.of_frontier hfr₁).of_frontier hfr₂)
    (countingPass_bucket_sum_eq e s₀.mem).le (fun b hb => by rw [hcnt_val₂ b hb, hxs₁])
  obtain ⟨_, s₃, _, hs₃, hpref_eq, hmod₃, hfr₃, hwf₃, hpref_val₃⟩ := hpref_spec.exists_eq
  obtain ⟨hkeys₃, hvals₃⟩ := countingPassAux_src_eq hv (hmod₁.trans (hmod₂.trans hmod₃))
  obtain ⟨hsafe_scat, hscat_spec⟩ := countingPass_scatter_spec (sh := sh) hwf₃
    (((hv.of_frontier hfr₁).of_frontier hfr₂).of_frontier hfr₃) hkeys₃ hvals₃ hpref_val₃
  refine ⟨⟨hs₁ ▸ hsafe_cnt, by simpa [hs₁, hs₂, Nat.one_shiftLeft] using hsafe_pref,
    by simpa [hs₁, hs₂, Nat.one_shiftLeft, hs₃] using hsafe_scat⟩, ?_⟩
  unfold countingPassAuxProg RadixSortEnv.passReg
  rw [Nat.one_shiftLeft]
  simp only [↓reduceIte]
  exact (hfill_eq.call_eq Set.subset_union_right (hcnt_eq.call_eq Set.subset_union_right
    (hpref_eq.call_eq Set.subset_union_right (hscat_spec.weaken subset_rfl
      fun () t ⟨htfr, hwt, hext⟩ _ =>
        ⟨htfr.trans (hfr₃.trans (hfr₂.trans hfr₁)), hwt, hext⟩)))).mono (by omega) fun _ _ h => h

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
  split_ifs with hrev
  · exact (countingPassAuxProg_spec hwf hv).2.weaken
      (by simp [RadixSortEnv.passReg, hrev])
      fun _ t ⟨hfr, hwf', hext⟩ _ => ⟨⟨hfr, hwf'⟩, by simpa [hrev] using hext⟩
  · exact (countingPassAuxProg_spec hwf hv.swap).2.weaken
      (fun _ ha => by
        simp only [RadixSortEnv.passReg, RadixSortEnv.swap, RadixSortEnv.keysReg,
          RadixSortEnv.tmpKeysReg, RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg,
          RadixSortEnv.cntReg, hrev, ite_false] at ha ⊢
        tauto)
      fun _ t ⟨hfr, hwf', hext⟩ _ => ⟨⟨hfr, hwf'⟩, by simpa [hrev, RadixSortEnv.swap] using hext⟩

private theorem prefixBody_cost (x : (RadixSortEnv × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (prefixBody x) s = 6 := by
  simp only [prefixBody, readPackedGenProg, writePackedGenProg, memoryCost_bind',
    memoryCost_readPackedProg, memoryCost_writePackedProg, memoryCost_pure]

private theorem countingPassAuxProg_cost_pos (e : RadixSortEnv) (sh : ℕ) (s : Memory.State) :
    1 ≤ memoryCost (countingPassAuxProg e sh) s := by
  have hpow : 0 < 1 <<< e.radBits := Nat.one_shiftLeft e.radBits ▸ Nat.two_pow_pos _
  have hpref := memoryCost_forRangeFoldProg_eq (body := prefixBody) (env := e) (c := 6)
    (fun k acc t => prefixBody_cost ((e, k), acc) t) (1 <<< e.radBits) 0
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (fillConstProg e.cntBase 0 e.cntWords))
      (forRangeProg countBody (e, sh) e.len))
  simp only [countingPassAuxProg, memoryCost_bind', hpref]
  omega

private theorem realizes_countBody :
    Realizes .exact countBody WordEncoding.encode WordEncoding.encode countStepSafe
      (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen] cases ⟨⟨e, sh⟩, i⟩
  all_goals
    obtain ⟨hv, hi, hcnt⟩ := h
    have hw := hv.w_eq
    simp only [readPackedGenProg, clientResult_readPackedProg, clientState_readPackedProg,
      Nat.add_zero, Nat.one_shiftLeft] at *
    first
    | exact Nat.pow_lt_pow_right Nat.one_lt_two hv.radBits_lt
    | exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (by simpa only [← hw] using hcnt))
        (hv.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.cntBits_le))
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.keyBits_le, hi, hmem.frontier_fits.of_le hv.bounds.1⟩
    | exact ⟨2 ^ e.radBits, hw.symm, hv.w_pos, hv.cntBits_le, Nat.and_two_pow_sub_one_lt _ _,
        hmem.frontier_fits.of_le (hv.cntWords_eq ▸ hv.bounds.2.2.2.2)⟩
    | exact Nat.one_le_two_pow

private theorem realizes_prefixBody :
    Realizes .exact prefixBody WordEncoding.encode WordEncoding.encode prefixStepSafe
      (fun _ _ => 0) := by
  unfold prefixBody
  realize [realizes_readPackedGen, realizes_writePackedGen] cases ⟨⟨e, b⟩, acc⟩
  all_goals
    obtain ⟨hv, hb, hacc⟩ := h
    have hw := hv.w_eq
    try simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    first
    | exact Nat.lt_of_le_of_lt (by simpa only [← hw] using hacc)
        (hv.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.cntBits_le))
    | exact ⟨2 ^ e.radBits, hw.symm, hv.w_pos, hv.cntBits_le, hb,
        hmem.frontier_fits.of_le (hv.cntWords_eq ▸ hv.bounds.2.2.2.2)⟩

private theorem realizes_scatterBody :
    Realizes .exact scatterBody WordEncoding.encode WordEncoding.encode scatterStepSafe
      (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen] cases ⟨⟨e, sh⟩, i⟩
  all_goals
    obtain ⟨hv, hi, hpos⟩ := h
    have hw := hv.w_eq
    have hbd := hv.bounds
    simp only [readPackedGenProg, clientResult_readPackedProg, clientState_readPackedProg,
      Nat.add_zero, Nat.one_shiftLeft] at *
    first
    | exact Nat.pow_lt_pow_right Nat.one_lt_two hv.radBits_lt
    | exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (by simpa only [← hw] using hpos))
        (hv.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.cntBits_le))
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.keyBits_le, hi, hmem.frontier_fits.of_le hbd.1⟩
    | exact ⟨2 ^ e.radBits, hw.symm, hv.w_pos, hv.cntBits_le, Nat.and_two_pow_sub_one_lt _ _,
        hmem.frontier_fits.of_le (hv.cntWords_eq ▸ hbd.2.2.2.2)⟩
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.keyBits_le, by simpa only [← hw] using hpos,
        hmem.frontier_fits.of_le hbd.2.1⟩
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.valBits_le, hi,
        hmem.frontier_fits.of_le (hbd.2.2.1 (by omega))⟩
    | exact ⟨e.len, hw.symm, hv.w_pos, hv.valBits_le, by simpa only [← hw] using hpos,
        hmem.frontier_fits.of_le (hbd.2.2.2.1 (by omega))⟩
    | exact Nat.one_le_two_pow

private theorem realizes_countingPassAuxProg :
    Realizes .exact (fun (e, sh) => countingPassAuxProg e sh)
      WordEncoding.encode WordEncoding.encode
      (fun w (e, sh) s => RadixSortValid w e s ∧ Fits w sh) (fun _ _ => 0) := by
  have hcnt := realizes_forRangeProg realizes_countBody fun x s => by
    simp only [countBody, readPackedGenProg, writePackedGenProg, memoryCost_bind',
      memoryCost_readPackedProg, memoryCost_writePackedProg]
    omega
  have hpref := realizes_forRangeFoldProg realizes_prefixBody fun x s => by
    rw [prefixBody_cost]
    omega
  have hscat := realizes_forRangeProg realizes_scatterBody fun x s => by
    simp only [scatterBody, readPackedGenProg, writePackedGenProg, memoryCost_bind',
      memoryCost_readPackedProg, memoryCost_writePackedProg]
    split_ifs <;> omega
  unfold countingPassAuxProg
  realize [realizes_fillConstProg, hcnt, hpref, hscat] cases ⟨e, sh⟩
  · exact h.1.bounds.2.2.2.2
  · exact (countingPassAuxProg_spec hmem h.1).1.1
  · exact Nat.one_shiftLeft e.radBits ▸ Nat.pow_lt_pow_right Nat.one_lt_two h.1.radBits_lt
  · exact (countingPassAuxProg_spec hmem h.1).1.2.1
  · exact (countingPassAuxProg_spec hmem h.1).1.2.2

/-- Exact-basis uniform realization of `countingPassProg`. -/
theorem realizes_countingPassProg :
    Realizes .exact (fun ((e, rev), sh) => countingPassProg e rev sh)
      WordEncoding.encode WordEncoding.encode
      (fun w ((e, _), sh) s => RadixSortValid w e s ∧ Fits w sh) (fun _ _ => 0) := by
  unfold countingPassProg
  realize [realizes_countingPassAuxProg] cases ⟨⟨e, rev⟩, sh⟩
  exact h.1.swap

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
  rw [show 2 * hp * pC = (2 * pC) * hp by grind]
  refine Memory.FramedTriple.iterate (c := 2 * pC) (a₀ := 0)
    (safe := fun w (e, sh) s =>
      RadixSortValid w e s ∧ sh + e.radBits + e.radBits ≤ 2 * hp * e.radBits)
    (fun p sh t => sh = 2 * p * e.radBits ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len t.mem =
        radixSortPasses e.radBits (2 * p) xs)
    ⟨by simp, rfl, hwf, rfl⟩
    (fun p hp_lt sh t ⟨hsh_eq, htfr, hwt, hext⟩ _ => ?_)
    fun _ t ⟨_, htfr, hwt, hext⟩ _ => ⟨htfr, hwt, hext⟩
  subst sh
  obtain ⟨_, t₁, _, _, hp0_eq, _, ⟨ht₁fr, hwt₁⟩, hext₁⟩ :=
    (countingPassProg_framedTriple hwt (hv.of_frontier htfr) (rev := 0)
      (sh := 2 * p * e.radBits)).exists_eq
  refine ⟨⟨hv.of_frontier htfr,
    (show 2 * p * e.radBits + e.radBits + e.radBits = (2 * p + 2) * e.radBits by grind) ▸
      Nat.mul_le_mul_right e.radBits (by omega)⟩, ?_⟩
  dsimp only [radixPairStepProg]
  refine (hp0_eq.call_eq (fun _ ha => by
        simp only [RadixSortEnv.passReg, RadixSortEnv.workReg, ite_true, Set.mem_union] at ha ⊢
        tauto)
      ((countingPassProg_framedTriple hwt₁ ((hv.of_frontier htfr).of_frontier ht₁fr) (rev := 1)
          (sh := 2 * p * e.radBits + e.radBits)).call (c₂ := 0) (fun _ ha => by
        simp only [RadixSortEnv.passReg, RadixSortEnv.workReg, show (1 = 0) ↔ False by decide,
          ite_false, Set.mem_union] at ha ⊢
        tauto)
    fun _ t₂ ⟨⟨ht₂fr, hwt₂⟩, hext₂⟩ _ => Memory.FramedTriple.pure
      ⟨by grind, ht₂fr.trans (ht₁fr.trans htfr), hwt₂, by
        simp only [ite_true, ite_false, show (1 = 0) ↔ False by decide] at hext₁ hext₂
        rw [hext₂, hext₁, hext, show 2 * (p + 1) = (2 * p + 1) + 1 by omega, radixSortPasses,
          radixSortPasses,
          show (2 * p + 1) * e.radBits = 2 * p * e.radBits + e.radBits by grind]⟩)).mono
    (by
      dsimp only [pC]
      omega) fun _ _ h => h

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
  have hps := radixSortPasses_perm_and_sorted
    (extractPairs e.keysBase e.valsBase e.keyBits e.valBits w e.len s₀.mem) fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact (readPacked_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hk)
  exact ⟨⟨htfr, hwt⟩, hext, hext ▸ hps.1, hext ▸ hps.2⟩

private theorem realizes_radixPairStepProg :
    Realizes .exact radixPairStepProg WordEncoding.encode WordEncoding.encode
      (fun w (e, sh) s => RadixSortValid w e s ∧ Fits w (sh + e.radBits + e.radBits))
      (fun _ _ => 0) := by
  unfold radixPairStepProg
  realize [realizes_countingPassProg] cases ⟨e, sh⟩
  all_goals first
    | exact h.2.of_le (by omega)
    | exact h.1.of_frontier
        (clientState_width w _ _ ▸
          (countingPassProg_framedTriple hmem h.1 (rev := 0) (sh := sh)).post.1.1)
    | exact Nat.one_lt_two_pow_iff.mpr h.1.w_pos.ne'

/-- Exact-basis uniform realization of `radixSortEvenProg`. -/
theorem realizes_radixSortEvenProg :
    Realizes .exact (fun (e, hp) => radixSortEvenProg e hp) WordEncoding.encode WordEncoding.encode
      (fun w (e, hp) s => RadixSortValid w e s ∧ Fits w (2 * hp * e.radBits))
      (fun _ _ => 0) := by
  have hpair_pos : ∀ x s, 1 ≤ memoryCost (radixPairStepProg x) s := fun ⟨e, sh⟩ s => by
    have := countingPassAuxProg_cost_pos e sh s
    simp only [radixPairStepProg, countingPassProg, ite_true, memoryCost_bind']
    omega
  unfold radixSortEvenProg
  realize [realizes_radixPairStepProg] cases ⟨e, hp⟩
  exact iterationSafe_imp (radixSortEven_loop_spec hmem h.1).1
    (fun _ => rfl) (fun _ _ hs => ⟨hs.1, h.2.of_le hs.2⟩)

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
  refine forRangeFoldProg_framed (body := hasAdjDupBody)
    (bodySafe := fun w ((e, i), _) s => KeyArrayValid w e s ∧ i + 1 < e.len)
    (fun k st t => t = s₀ ∧ st.1 = readPacked e.keysBase e.keyBits w s₀.mem k ∧ st.2 ≤ 1 ∧
      (st.2 = 0 ↔ ∀ j, j < k → ∀ (hj : j + 1 < ks.length), ks[j]'(by omega) ≠ ks[j + 1]'hj))
    ⟨rfl, rfl, Nat.zero_le 1, by simp [st₀]⟩
    (fun k hk ⟨prev, dup⟩ t ⟨ht, hprev, hdup, hadj⟩ _ => ?_)
    fun ⟨_, dup⟩ t ⟨ht, _, hdup, hadj⟩ _ => ⟨ht, hdup, hadj.trans
      ⟨fun h j hj => h j (Nat.lt_sub_of_add_lt (by simpa [ks] using hj)) hj,
        fun h j _ hj => h j hj⟩⟩
  subst t
  dsimp only at hprev hdup hadj
  subst prev
  have hcur_spec := framedTriple_readPacked0 (base := e.keysBase) (k := e.keyBits)
    (N := e.len) (idx := k + 1) hv.2.1 (by omega) hv.2.2.2.2
  refine ⟨⟨hv, by omega⟩, ?_⟩
  dsimp only [hasAdjDupBody]
  rw [hv.1]
  framed_triple
  refine ⟨rfl, rfl, by split_ifs <;> omega, ?_⟩
  split_ifs with heq
  · exact ⟨fun h => absurd h (by decide), fun h => by
      have hbad := h k (Nat.lt_succ_self k) (by simpa [ks] using Nat.add_lt_of_lt_sub hk)
      simp only [ks, List.getElem_map, List.getElem_range] at hbad
      exact absurd heq hbad⟩
  · rw [hadj]
    refine ⟨fun h j hj hj1 => ?_, fun h j hj hj1 => h j (by omega) hj1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h j hlt hj1
    · simpa only [ks, List.getElem_map, List.getElem_range] using heq

/-- Framed correctness-and-cost triple for `hasAdjDupProg`. -/
theorem hasAdjDupProg_framedTriple {w : ℕ} {s₀ : Memory.State} {e : KeyArrayEnv}
    (hv : KeyArrayValid w e s₀) :
    let ks := (List.range e.len).map (readPacked e.keysBase e.keyBits w s₀.mem)
    Memory.FramedTriple w s₀ (hasAdjDupProg e) (2 * e.len) ∅ fun dup t =>
      t = s₀ ∧ dup ≤ 1 ∧ (dup = 0 ↔ ∀ j (hj : j + 1 < ks.length), ks[j] ≠ ks[j + 1]) ∧
      (ks.Pairwise (· ≤ ·) → (dup = 0 ↔ ks.Nodup)) := by
  intro ks
  unfold hasAdjDupProg
  split_ifs with hle
  · exact .pure ⟨rfl, Nat.zero_le 1, ⟨fun _ j hj => by
        simp only [ks, List.length_map, List.length_range] at hj
        omega, fun _ => rfl⟩,
      fun _ => ⟨fun _ => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [ks, h], fun _ => rfl⟩⟩
  · have hr0 := framedTriple_readPacked0 (base := e.keysBase) (k := e.keyBits) (N := e.len)
      (idx := 0) hv.2.1 (by omega) hv.2.2.2.2
    rw [hv.1]
    refine (hr0.call (c₂ := 2 * (e.len - 1) + 0) subset_rfl
      fun prev0 t ⟨hprev0, ht⟩ _ => ?_).mono (by omega) fun _ t h => h
    subst hprev0 ht
    exact (hasAdjDup_loop_spec hv (by omega)).2.call subset_rfl fun res t ⟨ht, hdup, hadj⟩ _ =>
      ht ▸ Memory.FramedTriple.pure (a := res.2) ⟨rfl, hdup, hadj, fun hp => hadj.trans
        ⟨fun h => List.nodup_iff_pairwise_ne.mpr
            ((List.isChain_iff_getElem.mpr fun j hj => lt_of_le_of_ne
              (List.pairwise_iff_getElem.mp hp j (j + 1) (by omega) hj (by omega))
              (h j hj)).pairwise.imp ne_of_lt),
          fun hnd j hj => (List.nodup_iff_injective_getElem.mp hnd).ne
            (Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self j)) :
              (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin _) ≠ ⟨j + 1, hj⟩)⟩⟩

private theorem realizes_hasAdjDupBody :
    Realizes .exact hasAdjDupBody WordEncoding.encode WordEncoding.encode
      (fun w ((e, i), _) s => KeyArrayValid w e s ∧ i + 1 < e.len) (fun _ _ => 0) := by
  unfold hasAdjDupBody
  realize [realizes_readPackedGen] cases ⟨⟨e, i⟩, prev, dup⟩
  all_goals
    obtain ⟨⟨hw, hw_pos, hkb, _, hfr⟩, hi⟩ := h
    first
    | fits
    | exact ⟨e.len, hw.symm, hw_pos, hkb, hi, hmem.frontier_fits.of_le hfr⟩

/-- Exact-basis uniform realization of `hasAdjDupProg`. -/
theorem realizes_hasAdjDupProg :
    Realizes .exact hasAdjDupProg WordEncoding.encode WordEncoding.encode KeyArrayValid
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg realizes_hasAdjDupBody fun x s => by
    simp only [hasAdjDupBody, readPackedGenProg, memoryCost_bind', memoryCost_readPackedProg]
    omega
  unfold hasAdjDupProg
  realize [hloop, realizes_readPackedGen]
  all_goals
    obtain ⟨hw, hw_pos, hkb, hfit_len, hfr⟩ := h
    simp only [readPackedGenProg, clientResult_readPackedProg, Nat.add_zero] at *
    first
    | exact Nat.one_lt_two_pow_iff.mpr hw_pos.ne'
    | exact hc.le
    | exact ⟨d.len, hw.symm, hw_pos, hkb, by omega, hmem.frontier_fits.of_le hfr⟩
    | exact hw ▸ (hasAdjDup_loop_spec (w := w) ⟨hw, hw_pos, hkb, hfit_len, hfr⟩ (by omega)).1

end Cslib.DataStructure.Dictionary.WordRAM

end
