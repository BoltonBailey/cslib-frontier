/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Linarith

/-!
# Multiword arithmetic on the checked word RAM

An elementary schoolbook multiplication update uses half-word digits. For radix
`β = 2 ^ (w / 2)`, four digits `a, b, d, c < β` satisfy
`a * b + d + c < β ^ 2 ≤ 2 ^ w`. Thus the product and both partial sums fit the
physical word, and division and remainder recover an exact digit and carry.

## Main definitions

* `Cslib.WordRAM.Multiword.radix`: the half-word radix.
* `Cslib.WordRAM.Multiword.LimbUpdate.left`, `Cslib.WordRAM.Multiword.LimbUpdate.right`,
  `Cslib.WordRAM.Multiword.LimbUpdate.addend`, `Cslib.WordRAM.Multiword.LimbUpdate.carry`,
  `Cslib.WordRAM.Multiword.LimbUpdate.base`, `Cslib.WordRAM.Multiword.LimbUpdate.total`,
  `Cslib.WordRAM.Multiword.LimbUpdate.digit`: register allocation for the schoolbook limb update.
* `Cslib.WordRAM.Multiword.LimbUpdate.program`: five standard RAM instructions implementing
  one schoolbook multiply-add update.
* `Cslib.WordRAM.Multiword.LimbUpdate.initializedProgram`: compute the half-word radix and
  perform the update in ten instructions, with no preloaded radix.

## Main results

* `Cslib.WordRAM.Multiword.LimbUpdate.exec`: checked execution, exact reconstruction, and
  bounded output digit and carry in five instructions, independently of the word size.

This module supplies the elementary update. `WordRAM.Multiword.Mul` assembles the full
schoolbook routine for arbitrary fixed operand lengths.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009].
-/

public section

namespace Cslib.WordRAM.Multiword

/-- Radix for digits whose multiply-add updates fit a single physical word. -/
@[expose] def radix (w : ℕ) : ℕ := 2 ^ (w / 2)

/-- Widths below two have a degenerate floor-half radix, so nonzero inputs require
a different representation and routine. The schoolbook routines explicitly assume `2 ≤ w`. -/
theorem radix_eq_one_of_lt_two {w : ℕ} (hw : w < 2) : radix w = 1 := by
  simp [radix, Nat.div_eq_of_lt hw]

/-- The half-word radix is always positive. -/
theorem radix_pos (w : ℕ) : 0 < radix w :=
  Nat.two_pow_pos _

scoped grind_pattern radix_pos => radix w

/-- For word sizes at least two, the half-word radix exceeds one. -/
theorem one_lt_radix {w : ℕ} (hw : 2 ≤ w) : 1 < radix w :=
  Nat.one_lt_two_pow (by omega)

/-- The square of the half-word radix is at most `2 ^ w`. -/
theorem radix_sq_le (w : ℕ) : radix w ^ 2 ≤ 2 ^ w := by
  rw [radix, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For word sizes at least two, the half-word radix fits in a `w`-bit word. -/
theorem radix_fits {w : ℕ} (hw : 2 ≤ w) : Fits w (radix w) := by
  have := one_lt_radix hw
  fits [radix_sq_le w]

/-- For word sizes at least two, the literal `2` fits in a `w`-bit word. -/
theorem fits_two {w : ℕ} (hw : 2 ≤ w) : Fits w 2 :=
  lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)

/-- Shifting `1` left by `w / 2` computes the half-word radix `radix w`. -/
theorem one_shiftLeft_half_eq_radix (w : ℕ) : 1 <<< (w / 2) = radix w := by
  rw [Nat.shiftLeft_eq, one_mul]
  rfl

/-- Adding a single digit to the half-word radix fits in a `w`-bit word for `w ≥ 2`. -/
theorem radix_add_digit_fits {w a : ℕ} (hw : 2 ≤ w) (ha : a < radix w) :
    Fits w (radix w + a) := by
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hsq : radix w ^ 2 ≤ 2 ^ w := radix_sq_le w
  change radix w + a < 2 ^ w
  nlinarith

/-- Eighteen half-word digits suffice for a value occupying at most six physical words,
including odd word sizes. This is a representation bound, not a multiplication algorithm. -/
theorem exists_six_word_digits {w v : ℕ} (hw : 2 ≤ w) (hv : v < 2 ^ (6 * w)) :
    ∃ x : Fin 18 → ℕ, (∀ i, x i < radix w) ∧
      Nat.ofDigits (radix w) (List.ofFn x) = v := by
  apply Nat.exists_ofDigits_ofFn
  rw [radix, ← pow_mul]
  exact hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- The sharp bound for a schoolbook multiply-add: the maximum is `β ^ 2 - 1`. -/
theorem limb_update_lt_sq {β a b d c : ℕ} (ha : a < β) (hb : b < β)
    (hd : d < β) (hc : c < β) : a * b + d + c < β ^ 2 := by
  have hp := Nat.mul_le_mul (show a ≤ β - 1 by omega) (show b ≤ β - 1 by omega)
  have hβ : β - 1 + 1 = β := by omega
  nlinarith

/-- Every intermediate arithmetic result of the update fits the physical word. -/
theorem limb_update_fits {w a b d c : ℕ} (ha : a < radix w) (hb : b < radix w)
    (hd : d < radix w) (hc : c < radix w) : Fits w (a * b + d + c) :=
  (limb_update_lt_sq ha hb hd hc).trans_le (radix_sq_le w)

namespace LimbUpdate

/-- First multiplicand digit (preserved). -/
abbrev left : Fin 7 := 0
/-- Second multiplicand digit (preserved). -/
abbrev right : Fin 7 := 1
/-- Previous destination digit (preserved). -/
abbrev addend : Fin 7 := 2
/-- Input carry, replaced by the output carry. -/
abbrev carry : Fin 7 := 3
/-- Radix (preserved). -/
abbrev base : Fin 7 := 4
/-- Product and partial-sum workspace. -/
abbrev total : Fin 7 := 5
/-- Output digit. -/
abbrev digit : Fin 7 := 6

/-- One schoolbook update, using only checked single-word arithmetic. -/
@[expose] def program : Code .standard 7 := ram[
  total ← left * right;
  total ← total + addend;
  total ← total + carry;
  digit ← total % base;
  carry ← total / base ]

/-- The elementary limb-update program consists of five instructions. -/
theorem size_program : program.size = 5 := rfl

/-- Compute the radix from the physical word size, using only the two output registers as
workspace. The four input digits are preserved. -/
private def setup : Code .standard 7 := ram[
  total ← width%;
  digit ← #2;
  base ← total / digit;
  digit ← #1;
  base ← digit <<< base ]

/-- Fixed code computing the radix and then executing a schoolbook update. -/
def initializedProgram : Code .standard 7 := .seq setup program

/-- The initialized limb-update program consists of ten instructions. -/
theorem size_initializedProgram : initializedProgram.size = 10 := by rfl

/-- In five instructions the elementary update returns an exact low digit and carry, both
strictly below the radix. Memory and the two operands, addend, and radix are preserved.
For globally bounded input data, `ExecWithin.bounded` also gives globally bounded output data. -/
theorem exec {w : ℕ} (x : Data 7) (hbase : x.regs base = radix w)
    (ha : x.regs left < radix w) (hb : x.regs right < radix w)
    (hd : x.regs addend < radix w) (hc : x.regs carry < radix w) :
    ∃ y, ExecWithin w program x y 5 ∧
      y.regs digit < radix w ∧ y.regs carry < radix w ∧
      x.regs left * x.regs right + x.regs addend + x.regs carry =
        y.regs digit + radix w * y.regs carry ∧
      y.mem = x.mem ∧ y.regs left = x.regs left ∧ y.regs right = x.regs right ∧
      y.regs addend = x.regs addend ∧ y.regs base = x.regs base := by
  have hβ : 0 < radix w := Nat.two_pow_pos _
  have hs := limb_update_fits ha hb hd hc
  have hq : (x.regs left * x.regs right + x.regs addend + x.regs carry) /
      radix w < radix w :=
    (Nat.div_lt_iff_lt_mul hβ).mpr (by simpa only [pow_two] using limb_update_lt_sq ha hb hd hc)
  wram_exec [program, hbase, hs]
  wram_simp
  exact ⟨Nat.mod_lt _ hβ, hq, (Nat.mod_add_div _ _).symm⟩

/-- The update with charged radix setup, in ten instructions at any word size at least two.
The initial radix and workspace registers may contain arbitrary words. -/
theorem exec_initialized {w : ℕ} (x : Data 7) (hw : 2 ≤ w)
    (ha : x.regs left < radix w) (hb : x.regs right < radix w)
    (hd : x.regs addend < radix w) (hc : x.regs carry < radix w) :
    ∃ y, ExecWithin w initializedProgram x y 10 ∧
      y.regs digit < radix w ∧ y.regs carry < radix w ∧
      x.regs left * x.regs right + x.regs addend + x.regs carry =
        y.regs digit + radix w * y.regs carry ∧
      y.mem = x.mem ∧ y.regs left = x.regs left ∧ y.regs right = x.regs right ∧
      y.regs addend = x.regs addend ∧ y.regs base = radix w := by
  wram_exec [initializedProgram, setup, fits_self w, fits_two hw, radix_fits hw,
    one_shiftLeft_half_eq_radix w]
  refine WP.name fun z hzx => ?_
  obtain ⟨y, he, hyd, hyc, hyeq, hym, hyl, hyr, hya, hyb⟩ :=
    exec (w := w) z
      (by rw [hzx]; wram_simp)
      (by rw [hzx]; wram_simp [ha])
      (by rw [hzx]; wram_simp [hb])
      (by rw [hzx]; wram_simp [hd])
      (by rw [hzx]; wram_simp [hc])
  rw [hzx] at hyeq hym hyl hyr hya hyb
  wram_simp at hyeq hyl hyr hya hyb
  exact WP.of_execWithin he ⟨by omega, hyd, hyc, hyeq, hym, hyl, hyr, hya, hyb⟩

end LimbUpdate

end Cslib.WordRAM.Multiword

end
