/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Nat.Size

/-!
# Binary words for power-of-two residue matrices

A rectangular matrix over `ZMod (2 ^ w)` is represented row by row, with `w` low-order-first
bits per entry. The dimensions are external parameters. Decoding arbitrary words pads missing
bits with `false` and ignores excess bits, including when a dimension or the width is zero.

## Main definitions

* `Cslib.Matrix.toBinary`, `Cslib.Matrix.ofBinary`: fixed-width row-major encoding and total
  decoding.
* `Cslib.Matrix.binaryEntry`: the number read from the entry bits at an arbitrary row and
  column of a word, with missing bits `false`.
* `Cslib.Matrix.encBinary`: the injective encoding of matrices with fixed dimensions and width.
* `Cslib.Matrix.buildBinary`, `Cslib.Matrix.addBinary`, `Cslib.Matrix.mulBinary`: fixed-width
  row-major binary matrix construction, rectangular addition, and rectangular multiplication modulo
  `2 ^ w`.

## Main results

* `Cslib.Matrix.ofBinary_toBinary`: decoding a matrix's word recovers the matrix.
* `Cslib.Matrix.length_toBinary`: the exact complete output length is `rows * cols * w`.
* `Cslib.Matrix.length_buildBinary`, `Cslib.Matrix.ofBinary_buildBinary`,
  `Cslib.Matrix.ofBinary_addBinary`, `Cslib.Matrix.ofBinary_mulBinary`: exact bit length and
  matrix semantics for `buildBinary`, `addBinary`, and `mulBinary`.
-/

@[expose] public section

namespace Cslib.Matrix

open Cslib.BitString

/-- Fixed-width row-major encoding; the digits of each residue are least significant first. -/
def toBinary {rows cols w : ℕ} (A : Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w))) : List Bool :=
  List.ofFn (blocksEquiv.symm fun i =>
    blocksEquiv.symm fun j => fun k : Fin w => (A i j).val.testBit k.val)

/-- Read the declared matrix dimensions, padding missing bits with `false` and ignoring excess
bits. Zero-width entries are the unique residue modulo one. -/
def ofBinary (rows cols w : ℕ) (word : List Bool) :
    Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)) :=
  fun i j => ((List.ofFn (block (block (ofList (rows * (cols * w)) word) i) j)).foldr
    Nat.bit 0 : ℕ)

/-- Read one low-order-first residue word at an arbitrary row and column. Missing bits are
`false`; the declared column count determines the stride. -/
def binaryEntry (cols w : ℕ) (word : List Bool) (i j : ℕ) : ℕ :=
  (listRow w (i * cols + j) word).foldr Nat.bit 0

/-- An entry read from `w` digits is below `2 ^ w`. -/
theorem binaryEntry_lt (cols w : ℕ) (word : List Bool) (i j : ℕ) :
    binaryEntry cols w word i j < 2 ^ w := by
  have h := Nat.foldr_bit_lt (listRow w (i * cols + j) word)
  rwa [length_listRow] at h

/-- List slicing and the finite matrix decoder use the same coordinates. -/
theorem ofBinary_apply (rows cols w : ℕ) (word : List Bool) (i : Fin rows) (j : Fin cols) :
    ofBinary rows cols w word i j = (binaryEntry cols w word i.val j.val : ZMod (2 ^ w)) := by
  unfold ofBinary binaryEntry
  congr 2
  rw [show i.val * cols + j.val = (finProdFinEquiv (i, j)).val by
    simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]]
  rw [listRow_eq_ofFn w (finProdFinEquiv (i, j)) word]
  congr 1 with k : 1
  simp [block, ofList, finProdFinEquiv, Nat.mul_add, Nat.add_comm, Nat.add_left_comm,
    Nat.mul_comm, Nat.mul_left_comm]

/-- Encoding writes every entry's declared width, including leading zero digits. -/
@[simp] theorem length_toBinary {rows cols w : ℕ}
    (A : Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w))) :
    (toBinary A).length = rows * cols * w := by
  simp [toBinary, Nat.mul_assoc]

/-- The row-major representation is the concatenation of each row's low-order-first words. -/
theorem toBinary_eq {rows cols w : ℕ} (A : Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w))) :
    toBinary A = (List.ofFn fun i => (List.ofFn fun j =>
      List.ofFn fun k : Fin w => (A i j).val.testBit k.val).flatten).flatten := by
  simp [toBinary, ofFn_blocksEquiv_symm]

/-- Canonical fixed-width words decode exactly, including empty dimensions and width zero. -/
@[simp] theorem ofBinary_toBinary {rows cols w : ℕ}
    (A : Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w))) :
    ofBinary rows cols w (toBinary A) = A := by
  ext i j
  simp only [ofBinary, toBinary, ofList_ofFn, block_blocksEquiv_symm]
  have h := Nat.foldr_bit_testBit (Nat.size_le.2 (ZMod.val_lt (A i j)))
  rw [show (List.ofFn fun k : Fin w => (A i j).val.testBit k.val) =
    (List.range w).map (A i j).val.testBit by
      rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
      rfl]
  rw [h, ZMod.natCast_zmod_val]

/-- A word of the declared length is the word of the matrix it decodes to. -/
theorem toBinary_ofBinary {rows cols w : ℕ} {word : List Bool}
    (h : word.length = rows * cols * w) : toBinary (ofBinary rows cols w word) = word := by
  have hentry (i : Fin rows) (j : Fin cols) (k : Fin w) :
      (ofBinary rows cols w word i j).val.testBit k.val =
        block (block (ofList (rows * (cols * w)) word) i) j k := by
    have hlt := Nat.foldr_bit_lt (List.ofFn (block (block (ofList (rows * (cols * w)) word) i) j))
    rw [List.length_ofFn] at hlt
    simp only [ofBinary, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [← lsbValue_eq_foldr_bit, testBit_lsbValue, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn]
    simp
  simp only [toBinary, hentry, blocksEquiv_symm_block]
  exact ofFn_ofList (by rw [h, Nat.mul_assoc])

/-- Reading an entry of a matrix's word recovers the entry. -/
@[simp] theorem binaryEntry_toBinary {rows cols w : ℕ}
    (A : Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w))) (i : Fin rows) (j : Fin cols) :
    (binaryEntry cols w (toBinary A) i.val j.val : ZMod (2 ^ w)) = A i j := by
  rw [← ofBinary_apply rows cols w, ofBinary_toBinary]

/-- An entry whose digits lie beyond the end of the word reads as `0`. -/
theorem binaryEntry_eq_zero_of_length_le {cols w : ℕ} {word : List Bool} {i j : ℕ}
    (h : word.length ≤ (i * cols + j) * w) : binaryEntry cols w word i j = 0 := by
  rw [binaryEntry, listRow, List.drop_eq_nil_of_le h, List.nil_append, List.take_replicate,
    Nat.min_self, Nat.foldr_bit_replicate_false]

/-- Fixed-dimensional matrices inject into their complete binary words. This fixed-type
embedding alone makes no claim of uniform computational efficiency in the dimensions. -/
def encBinary (rows cols w : ℕ) : Matrix (Fin rows) (Fin cols) (ZMod (2 ^ w)) ↪ List Bool :=
  ⟨toBinary, Function.LeftInverse.injective ofBinary_toBinary⟩

/-- Build the `rows × cols` row-major binary word modulo `2 ^ w` from an entry function
`entry : ℕ → ℕ → ℕ`. -/
def buildBinary (rows cols w : ℕ) (entry : ℕ → ℕ → ℕ) : List Bool :=
  (List.range rows).flatMap fun i => (List.range cols).flatMap fun j => lowBits w (entry i j)

/-- A built matrix word has exact bit length `rows * cols * w`. -/
@[simp] theorem length_buildBinary (rows cols w : ℕ) (entry : ℕ → ℕ → ℕ) :
    (buildBinary rows cols w entry).length = rows * cols * w := by
  simp [buildBinary, List.length_flatMap, Nat.mul_assoc]

/-- Binary word of the sum of two `rows × cols` matrices over `ZMod (2 ^ w)`. -/
def addBinary (rows cols w : ℕ) (A B : List Bool) : List Bool :=
  buildBinary rows cols w fun i j => binaryEntry cols w A i j + binaryEntry cols w B i j

/-- Binary word of the product of a `rows × mid` matrix and a `mid × cols` matrix over
`ZMod (2 ^ w)`. -/
def mulBinary (rows mid cols w : ℕ) (A B : List Bool) : List Bool :=
  buildBinary rows cols w fun i j =>
    ((List.range mid).map fun k => binaryEntry mid w A i k * binaryEntry cols w B k j).sum

end Cslib.Matrix

namespace Cslib.BitString

/-- The `w` low-order digits of a residue modulo `2 ^ w` are those of every natural number
representing it. -/
theorem lowBits_val_natCast (w x : ℕ) :
    lowBits w (x : ZMod (2 ^ w)).val = lowBits w x := by
  rw [ZMod.val_natCast, lowBits_mod_two_pow]

/-- The `w` low-order digits of a natural number are the digits of the residue it represents
modulo `2 ^ w`. -/
theorem lowBits_eq_ofFn_val (w x : ℕ) :
    lowBits w x = List.ofFn fun t : Fin w => (x : ZMod (2 ^ w)).val.testBit t.val := by
  rw [← lowBits_val_natCast, lowBits_eq_ofFn]

end Cslib.BitString

namespace Cslib.Matrix

open Cslib.BitString

/-- Decoding a built matrix word recovers the modular residues `(entry i j : ZMod (2 ^ w))`. -/
@[simp] theorem ofBinary_buildBinary (rows cols w : ℕ) (entry : ℕ → ℕ → ℕ) :
    ofBinary rows cols w (buildBinary rows cols w entry) =
      Matrix.of fun i j => (entry i.val j.val : ZMod (2 ^ w)) := by
  have hto : buildBinary rows cols w entry =
      toBinary (Matrix.of fun (i : Fin rows) (j : Fin cols) =>
        (entry i.val j.val : ZMod (2 ^ w))) := by
    rw [toBinary_eq]
    simp only [buildBinary, List.flatMap_def, List.map_range_eq_ofFn, Matrix.of_apply,
      lowBits_eq_ofFn_val]
  rw [hto, ofBinary_toBinary]

/-- Decoding `addBinary` equals matrix addition modulo `2 ^ w`. -/
@[simp] theorem ofBinary_addBinary (rows cols w : ℕ) (A B : List Bool) :
    ofBinary rows cols w (addBinary rows cols w A B) =
      ofBinary rows cols w A + ofBinary rows cols w B := by
  ext i j
  rw [addBinary, ofBinary_buildBinary]
  simp [ofBinary_apply]

/-- Decoding `mulBinary` equals matrix multiplication modulo `2 ^ w`. -/
@[simp] theorem ofBinary_mulBinary (rows mid cols w : ℕ) (A B : List Bool) :
    ofBinary rows cols w (mulBinary rows mid cols w A B) =
      ofBinary rows mid w A * ofBinary mid cols w B := by
  ext i j
  rw [mulBinary, ofBinary_buildBinary, Matrix.of_apply, Matrix.mul_apply,
    List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ofBinary_apply]

end Cslib.Matrix
