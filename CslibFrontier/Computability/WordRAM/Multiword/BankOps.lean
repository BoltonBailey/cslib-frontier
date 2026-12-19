/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Bank
public import CslibFrontier.Computability.WordRAM.Multiword.Bitwise
import CslibFrontier.Computability.WordRAM.Multiword.Mul
import CslibFrontier.Computability.WordRAM.Multiword.Transfer

/-!
# Checked operations on multiword register banks

The constants are installed as explicit half-word digits. Boolean operations execute one
standard instruction per digit. Scalar arithmetic is provided separately in `BankScalar`.

## Main definitions

* `Bank.constant`: installation of a width-dependent constant as eighteen half-word digits.
* `Bank.boolean`: limbwise Boolean operations.
* `Bank.inputReg`, `Bank.clear`, `Bank.input`: the physical input register, bank initialization,
  and input loading.

## Main results

* `Bank.exec_constant`, `Bank.exec_boolean`: execution and preservation of the other bank entries.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009].
-/

public section

namespace Cslib.WordRAM.Multiword.Bank

open Workspace
open Schoolbook (registers nodup_registers)
open scoped Schoolbook

variable {n : ℕ}

/-- Canonical fixed-length digits; no computation depending on the run-time input is
performed by the constant installer. -/
private def constantDigits (w z : ℕ) : List ℕ :=
  List.ofFn fun i : Fin 18 => z / radix w ^ i.val % radix w

private theorem constantDigits_bounded {w : ℕ} (z : ℕ) :
    ∀ c ∈ constantDigits w z, c < radix w := by
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact Nat.mod_lt _ (radix_pos w)

private theorem value_constantDigits {w z : ℕ} (hz : z < radix w ^ 18) :
    Nat.ofDigits (radix w) (constantDigits w z) = z := by
  obtain ⟨cs, hcs, hval⟩ := Nat.exists_ofDigits_ofFn hz
  simpa only [constantDigits, funext fun i => hval ▸ Nat.ofDigits_ofFn_div_mod cs hcs i]
    using hval

/-- Install an eighteen-digit constant, charging all eighteen constants and the final copy. -/
def constant (w z : ℕ) (d : Fin n) : Code .standard (capacity n + 4) :=
  Transfer.constants (regs d) (constantDigits w z)

/-- Installing an eighteen-digit constant takes `19` instructions. -/
theorem size_constant (w z : ℕ) (d : Fin n) : (constant w z d).size = 19 := by
  simpa only [constant, length_regs] using Transfer.size_constants (regs d)
    (constantDigits w z) (by simp [length_regs, constantDigits])

/-- Executing `constant w z d` installs `z` in bank entry `d` in `19` instructions, preserving
memory and all other registers. -/
theorem exec_constant {w : ℕ} (hw : 2 ≤ w) (d : Fin n) (z : ℕ)
    (hz : z < 2 ^ (6 * w)) (x : Data (capacity n + 4))
    {v : Fin n → ℕ} (hx : Encodes w x v) :
    ∃ y, Exec w (constant w z d) x y 19 ∧
      Encodes w y (Function.update v d z) ∧ y.mem = x.mem ∧
      ∀ i ∉ regs d, y.regs i = x.regs i := by
  obtain ⟨y, he, hyb, hyv, hyf, hyp⟩ := Transfer.exec_digits hw (regs d)
    (constantDigits w z) (by simp [constantDigits]) (nodup_regs d)
    (constantDigits_bounded z) x
  have hv := value_constantDigits (hz.trans_le (six_word_capacity hw))
  refine ⟨y, by simpa only [constant, length_regs] using he,
    encodes_update hx d z hyb (hyv.trans hv) (fun i _ hi => hyp i hi), hyf.1, hyp⟩

/-- A Boolean operation on two bank entries with a fresh destination. -/
def boolean (f : BinOp) (a b d : Fin n) : Code .standard (capacity n + 4) :=
  Bitwise.program f (regs a) (regs b) (regs d)

/-- A limbwise Boolean operation on two bank entries takes `19` instructions. -/
theorem size_boolean (f : BinOp) (a b d : Fin n) : (boolean f a b d).size = 19 := by
  simpa only [boolean, length_regs] using Bitwise.size_program f (regs a) (regs b)
    (regs d) (by rw [length_regs, length_regs]) (by rw [length_regs, length_regs])

/-- Executing `boolean f a b d` writes `f.eval (v a) (v b)` to bank entry `d` in `19` instructions,
preserving memory and all other bank entries. -/
theorem exec_boolean {w : ℕ} (hw : 2 ≤ w) {f : BinOp} (hf : Bitwise.Supported f)
    (a b d : Fin n) (hda : d ≠ a) (hdb : d ≠ b) (x : Data (capacity n + 4))
    {v : Fin n → ℕ} (hx : Encodes w x v) :
    ∃ y, Exec w (boolean f a b d) x y 19 ∧
      Encodes w y (Function.update v d (f.eval (v a) (v b))) ∧ y.mem = x.mem := by
  have hdis : List.Disjoint (regs d) (regs a ++ regs b) :=
    List.disjoint_append_right.mpr ⟨disjoint_regs hda, disjoint_regs hdb⟩
  obtain ⟨y, he, hyb, hyv, hyf, hyp⟩ := Bitwise.exec hw hf (regs a) (regs b) (regs d)
    (by simp) (by simp) (fun _ _ => by grind) (digit_regs d) (nodup_regs d) hdis
    x (hx a).1 (hx b).1
  rw [(hx a).2, (hx b).2] at hyv
  exact ⟨y, by simpa only [boolean, length_regs] using he,
    encodes_update hx d _ hyb hyv (fun i _ hi => hyp i hi), hyf.1⟩

/-- Physical register receiving the ordinary one-word input. -/
abbrev inputReg : Fin (capacity n + 4) := ⟨4, by dsimp [capacity]; omega⟩

/-- All bank digits, excluding the forty-four physical workspace registers. -/
private def allRegs (n : ℕ) : List (Fin (capacity n + 4)) :=
  registers 40 (18 * n) (by dsimp [capacity]; omega)

private theorem mem_allRegs (j : Fin n) {i : Fin (capacity n + 4)} (hi : i ∈ regs j) :
    i ∈ allRegs n := by
  have := j.isLt
  dsimp [allRegs]
  grind

/-- Initialize every bank digit, charging one constant instruction per digit. -/
def clear (n : ℕ) : Code .standard (capacity n + 4) :=
  Transfer.constants (allRegs n) (List.replicate (18 * n) 0)

/-- Clearing `n` bank entries takes `18 * n + 1` instructions. -/
theorem size_clear (n : ℕ) : (clear n).size = 18 * n + 1 := by
  simpa [clear, allRegs] using Transfer.size_constants (allRegs n) (List.replicate (18 * n) 0)
    (by simp [allRegs])

/-- Clearing starts from arbitrary registers and memory, and preserves the physical input. -/
theorem exec_clear {w : ℕ} (hw : 2 ≤ w) (x : Data (capacity n + 4)) :
    ∃ y, Exec w (clear n) x y (18 * n + 1) ∧ Encodes w y (fun _ => 0) ∧
      y.mem = x.mem ∧ y.regs inputReg = x.regs inputReg := by
  obtain ⟨y, he, hm, hf, hp⟩ := Transfer.exec_constants (w := w) (allRegs n)
    (List.replicate (18 * n) 0) (by simp [allRegs]) (nodup_registers _ _ _)
    (by intro c hc; have := (List.mem_replicate.mp hc).2; subst c; exact fits_zero w) x
  have hzero (j : Fin n) (i : Fin (capacity n + 4)) (hi : i ∈ regs j) : y.regs i = 0 := by
    have hh : y.regs i ∈ (allRegs n).map y.regs := List.mem_map.mpr ⟨i, mem_allRegs j hi, rfl⟩
    rw [hm] at hh
    exact (List.mem_replicate.mp hh).2
  exact ⟨y, by simpa [clear, allRegs] using he,
    fun j => ⟨fun i hi => hzero j i hi ▸ Nat.zero_lt_of_lt (one_lt_radix hw),
      value_eq_zero_of_forall (hzero j)⟩,
    hf.1, hp inputReg (by dsimp [allRegs]; grind)⟩

/-- Load the sole input from the usual RAM input memory, then split it into a bank entry.
The input memory contains its length at address zero and its value at address one. -/
def input (d : Fin n) : Code .standard (capacity n + 4) :=
  .seq (ram[inputReg ← #1; inputReg ← *inputReg]) (Transfer.split inputReg (regs d))

/-- Loading and splitting the one-word input into a bank entry takes `46` instructions. -/
theorem size_input (d : Fin n) : (input d).size = 46 := by
  simp only [input, Program.Code.size, Transfer.size_split, length_regs]

/-- Input delivery and conversion are charged: two input instructions and forty-four
digit-conversion instructions. All remaining bank entries start at zero. -/
theorem exec_input {w z : ℕ} (hw : 2 ≤ w) (hz : Fits w z) (d : Fin n) :
    ∃ y, Exec w (input d) (Data.init [z]) y 46 ∧
      Encodes w y (Function.update (fun _ => 0) d z) ∧
      y.mem = (Data.init [z] : Data (capacity n + 4)).mem ∧ y.regs inputReg = z := by
  have hmem1 : (Data.init [z] : Data (capacity n + 4)).mem 1 = z := rfl
  refine WP.Exact.exists_exec ?_
  wram_exec [input, fits_one (by omega : w ≠ 0), hmem1]
  refine WP.Exact.name fun u hux => ?_
  have hzero (i : Fin (capacity n + 4)) (hi : 44 ≤ i.val) : u.regs i = 0 := by
    rw [hux]; simp [Data.init_regs, show i ≠ inputReg by grind]
  have hu : Encodes w u (fun _ => 0) := fun j =>
    ⟨fun i hi => hzero i (by grind) ▸ radix_pos w,
      value_eq_zero_of_forall fun i hi => hzero i (by grind)⟩
  have huz : u.regs inputReg = z := by rw [hux]; grind
  obtain ⟨y, he, hyb, hyv, hyf, hyp⟩ := Transfer.exec_split_eighteen hw inputReg (regs d)
    (length_regs d) (by grind) (digit_regs d) (nodup_regs d) u (huz ▸ hz)
  exact WP.Exact.of_exec he ⟨rfl, encodes_update hu d z hyb (hyv.trans huz) fun i hi hid =>
    hyp i (by grind) hid, by rw [hyf.1, hux]; rfl,
    (hyp inputReg (by grind) (by grind)).trans huz⟩

end Cslib.WordRAM.Multiword.Bank

end
