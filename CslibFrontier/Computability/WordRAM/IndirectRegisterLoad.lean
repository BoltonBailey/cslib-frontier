/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Loading a register bank through a configuration pointer

A caller keeps the address of its header in register zero. One word of that
header points to a consecutive array of arguments. The callee can use any distinct
registers for the arguments and change memory. The header address and a zero
register remain available for the caller.

## Main definitions

* `indirect` follows the pointer, loads the argument bank and clears its scratch register.

## Main results

* `indirect_exec` identifies all output registers and preserves memory.
* `indirectCall_exec` transfers a callee guarantee to the combined program.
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

variable {s : ℕ}

private def targets (arg : Fin n ↪ Fin s) : Fin (3 + n) ↪ Fin (3 + s) :=
  ⟨Fin.append (Fin.castAdd s) (fun i => Fin.natAdd 3 (arg i)),
    Fin.append_injective_iff.mpr ⟨Fin.castAdd_injective _ _,
      (Fin.natAdd_injective _ _).comp arg.injective, fun i j => Fin.castAdd_ne_natAdd i (arg j)⟩⟩

/-- Load arguments directly into a callee's registers. Three low registers are
reserved for the header, a scratch word and the argument cursor. -/
def indirectCall (off : ℕ) (arg : Fin n ↪ Fin s) (callee : Code .exact s) :
    Code .exact (3 + s) :=
  ((indirect n off).rename (targets arg)).seq (callee.rename (Fin.natAdd 3))

/-- Run any callee specified by its memory and arguments. The caller recovers
its header pointer and a zero for testing the result, even if memory changed. -/
theorem indirectCall_exec {w off addr base T : ℕ} (arg : Fin n ↪ Fin s)
    (callee : Code .exact s) (x : Data (3 + s)) (post : Data s → Prop)
    (hp : x.regs (Fin.castAdd s 0) = addr) (ptr : x.mem (addr + off) = base)
    (one : Fits w 1) (room : Fits w (addr + off)) (endFit : Fits w (base + n))
    (call : ∀ a : Data s, a.mem = x.mem → (∀ i, a.regs (arg i) = x.mem (base + i.val)) →
      ∃ b, ExecWithin w callee a b T ∧ post b) :
    ∃ y, ExecWithin w (indirectCall off arg callee) x y (2 * n + 6 + T) ∧
      y.regs (Fin.castAdd s 0) = addr ∧ y.regs (Fin.castAdd s 1) = 0 ∧
      post (y.comap (Fin.natAdd 3)) := by
  have head : (x.comap (targets arg)).regs (Fin.castAdd n 0) = addr := by
    simpa only [Data.comap_regs, targets, Function.Embedding.coeFn_mk, Fin.append_left] using hp
  obtain ⟨a, run, ⟨am, ap, zero, _, args⟩, _⟩ := ExecWithin.rename_post (targets arg).injective
    (indirect_exec (x.comap (targets arg)) head ptr one room endFit)
  simp only [Data.comap_regs, targets, Function.Embedding.coeFn_mk, Fin.append_left,
    Fin.append_right, Data.comap_mem] at am ap zero args
  obtain ⟨y, exec, ok, frame⟩ := ExecWithin.rename_post (Fin.natAdd_injective s 3)
    (call (a.comap (Fin.natAdd 3)) am args)
  have low (i : Fin 3) := frame (Fin.castAdd s i) fun j => (Fin.castAdd_ne_natAdd i j).symm
  exact ⟨y, run.seq exec, (low 0).trans ap, (low 1).trans zero, ok⟩

end Cslib.WordRAM.RegisterLoad
