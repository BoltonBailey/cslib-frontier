/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Loading a register bank through a configuration pointer

A caller keeps the address of its header in register zero. One word of that
header points to a consecutive array of arguments. The admission step uses
thirteen arguments and needs a zero register to test its verdict.

## Main definitions

* `indirect` follows the pointer, loads the argument bank and clears its scratch register.

## Main results

* `indirect_exec` identifies all output registers and preserves memory.
-/

public section

namespace Cslib.WordRAM.RegisterLoad

variable {n : ℕ}

private abbrev headReg : Fin (3 + n) := Fin.castAdd n 0
private abbrev tmp : Fin (3 + n) := Fin.castAdd n 1
private abbrev cursor : Fin (3 + n) := Fin.castAdd n 2

private def follow (n off : ℕ) : Code .exact (3 + n) :=
  .seq (.op (.const tmp off)) <|
    .seq (.op (.exactBin .add tmp headReg tmp)) <|
      .seq (.op (.load cursor tmp)) (.op (.const tmp 1))

/-- The first three registers hold the header address, scratch and cursor.
The remaining registers receive the arguments in order. -/
def indirect (n off : ℕ) : Code .exact (3 + n) :=
  .seq (follow n off) <|
    .seq (code cursor tmp (Fin.natAdd 3)) (.op (.const tmp 0))

private theorem follow_exec {w off addr : ℕ} (x : Data (3 + n))
    (hp : x.regs headReg = addr) (room : Fits w (addr + off)) (one : Fits w 1) :
    ∃ a, ExecWithin w (follow n off) x a 4 ∧ a.mem = x.mem ∧
      a.regs headReg = addr ∧ a.regs tmp = 1 ∧ a.regs cursor = x.mem (addr + off) := by
  wram_exec [follow, hp, room, room.of_le (Nat.le_add_left ..), one]
  wram_simp [hp]

/-- The header address survives the load. The cursor points past the arguments,
and the register used for the increment is available as zero for a branch. -/
theorem indirect_exec {w off addr base : ℕ} (x : Data (3 + n))
    (hp : x.regs (Fin.castAdd n 0) = addr) (ptr : x.mem (addr + off) = base)
    (one : Fits w 1) (room : Fits w (addr + off)) (endFit : Fits w (base + n)) :
    ∃ y, ExecWithin w (indirect n off) x y (2 * n + 6) ∧ y.mem = x.mem ∧
      y.regs (Fin.castAdd n 0) = addr ∧ y.regs (Fin.castAdd n 1) = 0 ∧
      y.regs (Fin.castAdd n 2) = base + n ∧
      ∀ i : Fin n, y.regs (Fin.natAdd 3 i) = x.mem (base + i.val) := by
  obtain ⟨a, ha, am, ap, inc, atBase⟩ := follow_exec x hp room one
  rw [ptr] at atBase
  have sep (i j) : (Fin.natAdd 3 i : Fin (3 + n)) ≠ Fin.castAdd n j :=
    (Fin.castAdd_ne_natAdd j i).symm
  obtain ⟨b, hb, bm, next, args, keep⟩ := exec cursor tmp (Fin.natAdd 3) a
    (Fin.natAdd_injective n 3) (fun i => sep i 2) (fun i => sep i 1)
    ((Fin.castAdd_injective 3 n).ne (by decide)) inc (by rw [atBase]; exact endFit)
  have clear : ExecWithin w (.op (B := .exact) (.const tmp 0)) b (b.set tmp 0) 1 :=
    ExecWithin.const (one.of_le (by decide))
  have preserve := keep headReg ((Fin.castAdd_injective 3 n).ne (by decide)) (fun i => sep i 0)
  rw [atBase] at next
  refine ⟨_, (ha.seq (hb.seq clear)).mono (by omega), bm.trans am, ?_, Data.set_regs_self ..,
    ?_, fun i => ?_⟩
  · rw [Data.set_regs, Function.update_of_ne ((Fin.castAdd_injective 3 n).ne (by decide))]
    exact preserve.trans ap
  · rw [Data.set_regs, Function.update_of_ne ((Fin.castAdd_injective 3 n).ne (by decide))]
    exact next
  · rw [Data.set_regs, Function.update_of_ne (sep i 1), args, atBase, am]

end Cslib.WordRAM.RegisterLoad
