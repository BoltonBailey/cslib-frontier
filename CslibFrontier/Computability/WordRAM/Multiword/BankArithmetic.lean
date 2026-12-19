/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Bank
import CslibFrontier.Computability.WordRAM.Multiword.Arithmetic
import CslibFrontier.Computability.WordRAM.Multiword.Transfer

/-!
# Framed arithmetic on multiword register banks

The bank starts at physical register forty-four. Multiplication uses thirty-six scratch
digits in registers eight through forty-three and copies the low eighteen digits into the
destination. Subtraction copies its minuend into a fresh destination and clears that
destination when a final borrow signals underflow. Both wrappers preserve memory and every
other bank entry.

## Main definitions

* `Bank.multiply`: multiplication through a separate full-product scratch area.
* `Bank.subtract`: copying followed by truncating natural-number subtraction.

## Main results

* `Bank.exec_multiply`: a product smaller than six physical words updates a bank entry in
  exactly 2484 instructions.
* `Bank.exec_subtract`: general natural-number subtraction updates a fresh bank entry in
  at most 151 instructions.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009].
-/

public section

namespace Cslib.WordRAM.Multiword.Bank

open Workspace
open Schoolbook (registers nodup_registers rowCost)
open scoped Schoolbook

variable {n : ℕ}

/-- Low eighteen product digits, in physical registers eight through twenty-five. -/
private def productLow (n : ℕ) : List (Fin (capacity n + 4)) :=
  registers 4 18 (by dsimp [capacity]; omega)

/-- High eighteen product digits, in physical registers twenty-six through forty-three. -/
private def productHigh (n : ℕ) : List (Fin (capacity n + 4)) :=
  registers 22 18 (by dsimp [capacity]; omega)

/-- Compute the full scratch product, then copy its low eighteen digits to a bank entry.
The destination may coincide with either source. -/
def multiply (a b d : Fin n) : Code .standard (capacity n + 4) :=
  .seq (Schoolbook.program (regs a) (regs b) (productLow n) (productHigh n))
    (Transfer.copy (productLow n) (regs d))

/-- Bank multiplication compiles to `2484` instructions. -/
theorem size_multiply (a b d : Fin n) : (multiply a b d).size = 2484 := by
  have hm := Schoolbook.size_program (regs a) (regs b) (productLow n) (productHigh n)
    (by simp [productLow]) (by simp [productHigh])
  simp only [length_regs, rowCost] at hm
  simp only [multiply, Program.Code.size, hm,
    Transfer.size_copy (productLow n) (regs d) (by simp [productLow]), length_regs]

/-- Uniform static code-size bound for multiplication. -/
theorem size_multiply_le (a b d : Fin n) : (multiply a b d).size ≤ 4000 := by
  rw [size_multiply]
  omega

/-- A six-word-bounded exact product can be placed in any bank entry, including a source
entry. The full scratch execution precedes the copy, and all other bank registers survive. -/
theorem exec_multiply {w : ℕ} (hw : 2 ≤ w) (a b d : Fin n)
    (x : Data (capacity n + 4)) {v : Fin n → ℕ} (hx : Encodes w x v)
    (hprod : v a * v b < 2 ^ (6 * w)) :
    ∃ y, Exec w (multiply a b d) x y 2484 ∧
      Encodes w y (Function.update v d (v a * v b)) ∧ y.mem = x.mem := by
  obtain ⟨z, hez, hz, hzval, hzf⟩ := Schoolbook.exec_eighteen_framed hw
    (regs a) (regs b) (productLow n) (productHigh n)
    (length_regs a) (length_regs b) (by simp [productLow]) (by simp [productHigh])
    (fun _ _ => by grind)
    (fun _ _ => by dsimp [productLow, productHigh] at *; grind)
    (List.nodup_append.mpr ⟨nodup_registers _ _ _, nodup_registers _ _ _,
      fun _ _ _ _ => by dsimp [productLow, productHigh] at *; grind⟩)
    (List.disjoint_left.mpr fun _ _ _ => by dsimp [productLow, productHigh] at *; grind)
    x (hx a).1 (hx b).1
  rw [(hx a).2, (hx b).2] at hzval
  have hlow : value (radix w) z (productLow n) = v a * v b := by
    have hmod := Nat.ofDigits_mod_pow_eq_ofDigits_take 18 (radix_pos w)
      ((productLow n ++ productHigh n).map z.regs) (List.forall_mem_map.mpr hz)
    rw [List.map_append, List.take_left' (by simp [productLow])] at hmod
    change value (radix w) z (productLow n ++ productHigh n) % radix w ^ 18 =
      value (radix w) z (productLow n) at hmod
    rw [hzval, Nat.mod_eq_of_lt (hprod.trans_le (six_word_capacity hw))] at hmod
    exact hmod.symm
  obtain ⟨y, hey, hym, hyf, hyp⟩ := Transfer.exec_copy (w := w) (productLow n) (regs d)
    (by simp [productLow]) (nodup_regs d)
    (List.disjoint_left.mpr fun _ _ _ => by dsimp [productLow] at *; grind) z
  refine ⟨y, by simpa only [multiply, length_regs] using hez.seq hey,
    encodes_update hx d _ (Transfer.bounded_copy hym fun i hi => hz i (by simp [hi]))
      ((Transfer.value_copy hym).trans hlow) fun i hi hid =>
        (hyp i hid).trans (hzf.2 i (by omega) (by dsimp [productLow, productHigh]; grind)),
    hyf.1.trans hzf.1⟩

/-- Copy the minuend to a fresh destination, then subtract with underflow cleared to zero. -/
def subtract (w : ℕ) (a b d : Fin n) : Code .standard (capacity n + 4) :=
  .seq (Transfer.copy (regs a) (regs d))
    (Difference.truncatingProgram w (regs b) (regs d))

/-- Bank subtraction compiles to `153` instructions. -/
theorem size_subtract (w : ℕ) (a b d : Fin n) :
    (subtract w a b d).size = 153 := by
  simp only [subtract, Program.Code.size,
    Transfer.size_copy _ _ ((length_regs a).trans (length_regs d).symm),
    Difference.size_truncatingProgram _ _ _ ((length_regs b).trans (length_regs d).symm),
    length_regs]

/-- Uniform static code-size bound for subtraction. -/
theorem size_subtract_le (w : ℕ) (a b d : Fin n) : (subtract w a b d).size ≤ 4000 := by
  rw [size_subtract]
  omega

/-- General subtraction needs no sign hypothesis. Its destination is distinct from the two
sources; those sources may coincide. Every other bank entry and all memory are preserved. -/
theorem exec_subtract {w : ℕ} (hw : 2 ≤ w) (a b d : Fin n)
    (hda : d ≠ a) (hdb : d ≠ b)
    (x : Data (capacity n + 4)) {v : Fin n → ℕ} (hx : Encodes w x v) :
    ∃ y, ExecWithin w (subtract w a b d) x y 151 ∧
      Encodes w y (Function.update v d (v a - v b)) ∧ y.mem = x.mem := by
  obtain ⟨z, hez, hzm, hzf, hzp⟩ := Transfer.exec_copy (w := w) (regs a) (regs d)
    ((length_regs a).trans (length_regs d).symm) (nodup_regs d) (disjoint_regs hda) x
  have hzb (i : Fin (capacity n + 4)) (hi : i ∈ regs b) : z.regs i = x.regs i :=
    hzp i (by grind)
  have hzbval : Multiword.value (radix w) z (regs b) = v b := (value_congr hzb).trans (hx b).2
  have hzdval : Multiword.value (radix w) z (regs d) = v a :=
    (Transfer.value_copy hzm).trans (hx a).2
  obtain ⟨y, hey, hy, hyval, hyf⟩ := Difference.exec_eighteen_truncating hw (regs b) (regs d)
    (length_regs b) (length_regs d) (digit_regs b) (digit_regs d) (nodup_regs d)
    (disjoint_regs (Ne.symm hdb)) z
    (fun i hi => by rw [hzb i hi]; exact (hx b).1 i hi)
    (Transfer.bounded_copy hzm (hx a).1)
  rw [hzdval, hzbval] at hyval
  have hp (i : Fin (capacity n + 4)) (hi : 44 ≤ i.val) (hid : i ∉ regs d) :
      y.regs i = x.regs i :=
    (hyf.2 i (by omega) hid).trans (hzp i hid)
  refine ⟨y, ?_, encodes_update hx d _ hy hyval hp, hyf.1.trans hzf.1⟩
  simpa only [subtract, length_regs] using hez.within.seq hey

end Cslib.WordRAM.Multiword.Bank
