/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Word layout of the binary matrix tally

Each scalar has one matrix per exponent bit. Store the matrices in row-major order,
with the little-endian digits of each entry in consecutive words. The layout and
lookup work before imposing the size conditions used for the multiplicity gate.

## Main results

* `entryAddress_eq` decomposes a cell address into a matrix base and a local offset.
* `read_tableWords` recovers each stored bit from a copy of the table in memory.
* `entryOffset_end_le` bounds the end of the selected cell by the table size.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix

variable {s b d width : ℕ}

/-- Row-major order, with the bit of a matrix entry varying fastest. -/
private def position :
    (((Fin s × Fin b) × Fin d) × Fin d) × Fin width ≃ Fin (s * b * d * d * width) :=
  (Equiv.prodCongr ((Equiv.prodCongr ((Equiv.prodCongr finProdFinEquiv
    (Equiv.refl _)).trans finProdFinEquiv) (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finProdFinEquiv

/-- First word of a matrix entry for scalar `i` and exponent bit `e`. -/
def entryOffset (width : ℕ) (i : Fin s) (e : Fin b) (u v : Fin d) : ℕ :=
  width * (v.val + d * (u.val + d * (e.val + b * i.val)))

/-- Address of the matrix for scalar `i` and exponent bit `k`. The scan uses `k = b`
for the cursor just past a row, which is the start of the next row. -/
@[expose] def matrixAddress (base d width b i k : ℕ) : ℕ :=
  base + (k + b * i) * (width * (d * d))

/-- Translate the flat offset to the address used by the matrix scan. -/
theorem entryAddress_eq (base width : ℕ) (i : Fin s) (e : Fin b) (u v : Fin d) :
    base + entryOffset width i e u v =
      matrixAddress base d width b i.val e.val + width * (v.val + d * u.val) := by
  unfold entryOffset matrixAddress
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

variable (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ))

/-- The scalar rows use the same exponent capacity and entry width. -/
def tableWords (b width : ℕ) : List ℕ :=
  List.ofFn fun k : Fin (s * b * d * d * width) =>
    let ⟨⟨⟨⟨i, e⟩, u⟩, v⟩, j⟩ := position.symm k
    (((rows i).getD e.val 0 u v).testBit j.val).toNat

/-- The physical table size in one-bit words. -/
theorem length_tableWords : (tableWords rows b width).length = s * b * d * d * width :=
  List.length_ofFn

/-- Every stored word is a bit, even when the chosen width truncates an entry. -/
theorem le_one_of_mem_tableWords {x : ℕ} (hx : x ∈ tableWords rows b width) : x ≤ 1 := by
  rw [tableWords, List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact Bool.toNat_le _

variable {mem : ℕ → ℕ} {base : ℕ}

/-- Read a chosen digit at its physical address. -/
theorem read_tableWords (hread : ∀ k, ∀ hk : k < (tableWords rows b width).length,
    mem (base + k) = (tableWords rows b width)[k])
    (i : Fin s) (e : Fin b) (u v : Fin d) (j : Fin width) :
    mem (base + entryOffset width i e u v + j.val) =
      (((rows i).getD e.val 0 u v).testBit j.val).toNat := by
  let k := position ((((i, e), u), v), j)
  have hr := hread k.val (by rw [length_tableWords]; exact k.isLt)
  rw [Nat.add_assoc, Nat.add_comm (entryOffset width i e u v)]
  simp only [tableWords, List.getElem_ofFn, k] at hr
  rw [Equiv.symm_apply_apply] at hr
  exact hr

/-- All the digits of the selected entry lie within the table. -/
theorem entryOffset_end_le (width : ℕ) (i : Fin s) (e : Fin b) (u v : Fin d) :
    entryOffset width i e u v + width ≤ s * b * d * d * width := by
  let a := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (i, e), u), v)
  have h := Nat.mul_le_mul_left width a.isLt
  rw [Nat.mul_succ, Nat.mul_comm width (s * b * d * d)] at h
  exact h

end Cslib.Circuits.Arithmetic.ParseTable.CompressorMatrix
