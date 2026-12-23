/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

/-!
# Environment, Validity, and Postcondition for Bitstream 4-Pass Pair Radix Sort

Defines the public environment (`PairRadixEnv`), its `10`-word `WordEncoding` (`encPairRadixEnv`),
the pure bitstream pair accessor (`readPairAt`), the named layout validity predicate
(`PairRadixValid` and `PairRadixValid.of_frontier`), and the framed postcondition structure
(`PairRadixSortPost`) for `LeafSort.PairRadix`.

Kept separate from `LeafSort.PairRadix` so that `word_enc_structure encPairRadixEnv` elaborates
its public `@[simp]` coordinate equations without privately imported Mathlib `@[simp]` lemmas
(from `SeedSampleBase` / `SubtreeSample.BucketRank`) entering the public `module` interface.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadixEnv`,
  `encPairRadixEnv`: `10`-word bitstream pair-radix-sort environment and register encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.readPairAt`: pure
  bitstream `(key, val)` pair accessor at arbitrary bit offset `off`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadixValid`,
  `PairRadixSortPost`: named layout validity predicate and framed postcondition structure.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadixValid`:
  named layout validity predicate (with frontier monotonicity `PairRadixValid.of_frontier`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

/-- Bitstream-offset 4-pass ping-pong pair radix sort environment (`10`-word `WordEncoding`). -/
structure PairRadixEnv where
  /-- Machine word bit width `w`. -/
  w : ℕ
  /-- Base word address of the enclosing bitstream block. -/
  streamBase : ℕ
  /-- Number of `(key, val)` pairs to sort. -/
  len : ℕ
  /-- Bit width of each unsigned key (`keyBits ≤ w`, `keyBits ≤ 4 * radBits`). -/
  keyBits : ℕ
  /-- Bit width of each attached value (`valBits ≤ w`). -/
  valBits : ℕ
  /-- Radix digit bit width (`2 ^ radBits * cntBits` bits for counters). -/
  radBits : ℕ
  /-- Bit width of packed bucket counters (`1 ≤ cntBits ≤ w`, `len < 2 ^ cntBits`). -/
  cntBits : ℕ
  /-- Bit offset of the primary pair array inside `streamBase`. -/
  arrBitOff : ℕ
  /-- Bit offset of the auxiliary ping-pong pair array inside `streamBase`. -/
  tmpBitOff : ℕ
  /-- Bit offset of the `2 ^ radBits`-entry bucket counter array inside `streamBase`. -/
  cntBitOff : ℕ
  deriving DecidableEq

/-- Faithful `10`-word register encoding of `PairRadixEnv`. -/
word_enc_structure encPairRadixEnv : PairRadixEnv where
  w : wordWords, streamBase : wordWords, len : wordWords, keyBits : wordWords,
  valBits : wordWords, radBits : wordWords, cntBits : wordWords, arrBitOff : wordWords,
  tmpBitOff : wordWords, cntBitOff : wordWords

instance : WordEncoding PairRadixEnv := ⟨10, encPairRadixEnv⟩

/-- Read packed `(key, val)` pair `idx` at bitstream offset `off` inside `streamBase`. -/
@[expose] def readPairAt (streamBase off keyBits valBits w : ℕ) (mem : ℕ → ℕ)
    (idx : ℕ) : ℕ × ℕ :=
  let b := off + idx * (keyBits + valBits)
  (readBitsAt streamBase b keyBits w mem, readBitsAt streamBase (b + keyBits) valBits w mem)

/-- Validity predicate ensuring all regions of `pairRadixSortProg e` lie in order inside
`[0, totalBits)` of `e.streamBase` below `s.frontier`. -/
structure PairRadixValid (w totalBits : ℕ) (e : PairRadixEnv) (s : Memory.State) : Prop where
  /-- Environment word width matches `w`. -/
  w_eq : e.w = w
  /-- Key bit width fits in a machine word. -/
  keyBits_le : e.keyBits ≤ w
  /-- Value bit width fits in a machine word. -/
  valBits_le : e.valBits ≤ w
  /-- Four radix digits cover all `e.keyBits` key bits. -/
  keyBits_le_four_rad : e.keyBits ≤ 4 * e.radBits
  /-- Bucket counters have positive bit width. -/
  cntBits_pos : 1 ≤ e.cntBits
  /-- Bucket counter bit width fits in a machine word. -/
  cntBits_le : e.cntBits ≤ w
  /-- Pair count stays strictly below `2 ^ e.cntBits`. -/
  len_lt : e.len < 2 ^ e.cntBits
  /-- Primary pair array precedes `tmpBitOff`. -/
  arr_le_tmp : e.arrBitOff + e.len * (e.keyBits + e.valBits) ≤ e.tmpBitOff
  /-- Ping-pong scratch array precedes `cntBitOff`. -/
  tmp_le_cnt : e.tmpBitOff + e.len * (e.keyBits + e.valBits) ≤ e.cntBitOff
  /-- Bucket counter array lies within `[0, totalBits)`. -/
  cnt_le_totalBits : e.cntBitOff + 2 ^ e.radBits * e.cntBits ≤ totalBits
  /-- Total bitstream bit length fits in a `w`-bit machine word. -/
  fits_totalBits : Fits w totalBits
  /-- Enclosing bitstream block lies below `s.frontier`. -/
  stream_le_frontier : e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Frontier monotonicity of `PairRadixValid`. -/
theorem PairRadixValid.of_frontier {w totalBits : ℕ} {e : PairRadixEnv}
    {s t : Memory.State} (hv : PairRadixValid w totalBits e s) (hfr : s.frontier ≤ t.frontier) :
    PairRadixValid w totalBits e t :=
  { hv with stream_le_frontier := hv.stream_le_frontier.trans hfr }

/-- Postcondition of `pairRadixSortProg e`: preserves `s₀.frontier` and `Memory.WellFormed w`,
permutes `arrBitOff[0 .. e.len)` into nondecreasing key order, and leaves all bitstream regions
outside `[e.arrBitOff, e.cntBitOff + 2 ^ e.radBits * e.cntBits)` unchanged. -/
structure PairRadixSortPost (w : ℕ) (e : PairRadixEnv) (s₀ : Memory.State)
    (orig : Fin e.len → ℕ × ℕ) (s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Existence of a sorting permutation `τ` taking `orig` to the final `arrBitOff` slice. -/
  perm_sorted :
    ∃ τ : Equiv.Perm (Fin e.len),
      (∀ q : Fin e.len,
        readPairAt e.streamBase e.arrBitOff e.keyBits e.valBits w s'.mem q.val = orig (τ q)) ∧
      (∀ q₁ q₂ : Fin e.len, q₁.val ≤ q₂.val → (orig (τ q₁)).1 ≤ (orig (τ q₂)).1)
  /-- Bitstream regions outside `[e.arrBitOff, e.cntBitOff + 2 ^ e.radBits * e.cntBits)` are
  preserved. -/
  outside_eq :
    ∀ off wd,
      (off + wd ≤ e.arrBitOff ∨ e.cntBitOff + 2 ^ e.radBits * e.cntBits ≤ off) →
      readBitsAt e.streamBase off wd w s'.mem = readBitsAt e.streamBase off wd w s₀.mem

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

end
