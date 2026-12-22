/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
public import CslibFrontier.Computability.WordRAM.Trace.PublicSlotTape

/-!
# A native command tape from the physical clock outputs

Flatten the three command wires of each tick into the writer's source map.
Writing the selected bits at those addresses gives exactly the installer inputs.
The native installer then recovers the optional commands and leaves the output
region blank. No condition on the register or memory verdict is needed.

## Main results

* `writerMemory_command` reads back the selected output bits at the physical addresses.
* `writerMemory_fits` bounds the value at every address.
* `install_writerMemory` recovers the command slots and preserves the blank output region.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Jobs Jobs.Writer BinaryChoice RowAdjacency PublicWiring OutputBuses EventOutput

/-- The input tag/payload tape starts after the public command source. -/
@[expose] def writerInput (r w t : ℕ) : ℕ := commandSource r w t 0 + t * outputWidth w

/-- The output stream starts after the input tag/payload tape. -/
@[expose] def writerBase (r w t : ℕ) : ℕ := writerInput r w t + 2 * t

/-- The physical command source uses three actual designated outputs of each original tick. -/
@[expose] def writerSourceIndex (r w t : ℕ) (i : Fin (t * 3)) :
    Fin (t * ((r + 2) * 1) + t * outputWidth w + 1) :=
  let pair := finProdFinEquiv.symm i
  physicalCommandIndex r w t pair.1 pair.2

private theorem writerSourceIndex_injective (r w t : ℕ) :
    Function.Injective (writerSourceIndex r w t) := by
  intro i j h
  apply finProdFinEquiv.symm.injective
  simp only [writerSourceIndex, physicalCommandIndex] at h
  have hp := finProdFinEquiv.injective (Fin.natAdd_injective _ _ (Fin.castSucc_injective _ h))
  exact Prod.ext (Prod.mk.inj hp).1 (Fin.natAdd_injective _ _ (Prod.mk.inj hp).2)

/-- The physical source wires precede the input tape. -/
theorem writerSourceIndex_lt_input (r w t : ℕ) (i : Fin (t * 3)) :
    (writerSourceIndex r w t i).val < writerInput r w t := by
  let j := finProdFinEquiv.symm i
  have hj : j.1.val * outputWidth w + j.2.val < t * outputWidth w := by
    have hm := Nat.mul_le_mul_right (outputWidth w) (show j.1.val + 1 ≤ t from j.1.isLt)
    rw [Nat.add_mul] at hm
    have hs : 3 ≤ outputWidth w := by simp [outputWidth]
    have := j.2.isLt
    omega
  simpa only [writerSourceIndex, j, physicalCommandIndex_val, writerInput, commandSource,
    Nat.zero_add, Nat.add_assoc] using Nat.add_lt_add_left hj
      (t * ((r + 2) * 1) + probeWidth w)

/-- Source addresses are exactly the flat indices seen by the fixed native installer. -/
@[expose] def writerSource (r w t : ℕ) (h : writerInput r w t ≤ 2 ^ (w + 1)) :
    Fin (t * 3) → Fin (2 ^ (w + 1)) := fun i =>
  ⟨writerSourceIndex r w t i, (writerSourceIndex_lt_input r w t i).trans_le h⟩

private theorem writerSource_val_injective (r w t : ℕ) (h : writerInput r w t ≤ 2 ^ (w + 1)) :
    Function.Injective (Fin.val ∘ writerSource r w t h) :=
  fun _ _ hij => writerSourceIndex_injective r w t (Fin.ext hij)

/-- Place arbitrary bits at the physical command wires’ addresses in otherwise blank memory. -/
@[expose] def writerMemory (r w t : ℕ) (h : writerInput r w t ≤ 2 ^ (w + 1))
    (commands : BitString (t * 3)) : ℕ → ℕ :=
  commandMemory (writerSource r w t h) commands (fun _ => 0)

private theorem writerMemory_eq_extend (r w t : ℕ) (h : writerInput r w t ≤ 2 ^ (w + 1))
    (commands : BitString (t * 3)) :
    writerMemory r w t h commands =
      Function.extend (Fin.val ∘ writerSource r w t h) (Bool.toNat ∘ commands) (fun _ => 0) :=
  commandMemory_eq_extend _ (fun _ _ e => writerSource_val_injective r w t h
    (congrArg Fin.val e)) _ _

/-- The memory seen by the native installer is blank from the first input slot onward. -/
theorem writerMemory_zero_at {r w t : ℕ} (h : writerInput r w t ≤ 2 ^ (w + 1))
    (commands : BitString (t * 3)) (a : ℕ) (ha : writerInput r w t ≤ a) :
    writerMemory r w t h commands a = 0 := by
  rw [writerMemory_eq_extend, Function.extend_apply']
  rintro ⟨i, hi⟩
  exact (not_lt_of_ge ha) (hi ▸ writerSourceIndex_lt_input r w t i)

/-- The initial value at every memory address fits the word width. -/
theorem writerMemory_fits {r w t : ℕ} (h : writerInput r w t ≤ 2 ^ (w + 1))
    (commands : BitString (t * 3)) (a : ℕ) :
    Fits w (writerMemory r w t h commands a) := by
  rw [writerMemory_eq_extend]
  by_cases ha : ∃ i, (Fin.val ∘ writerSource r w t h) i = a
  · obtain ⟨i, rfl⟩ := ha
    rw [(writerSource_val_injective r w t h).extend_apply]
    have hw : Fits w 1 := by
      cases w with
      | zero =>
        have hi := i.isLt
        simp [writerInput, commandSource, outputWidth, probeWidth] at h
        omega
      | succ w => exact Nat.one_lt_two_pow (Nat.succ_ne_zero w)
    exact hw.of_le (Bool.toNat_le _)
  · rw [Function.extend_apply' _ _ _ ha]
    exact fits_zero _

/-- Each of the three physical bits is read back at the command wire's own address. -/
theorem writerMemory_command {r w t : ℕ} (h : writerInput r w t ≤ 2 ^ (w + 1))
    (bits : BitString (t * ((r + 2) * 1) + t * outputWidth w + 1)) (i : Fin t) (j : Fin 3) :
    writerMemory r w t h (bits ∘ writerSourceIndex r w t) (physicalCommandIndex r w t i j).val =
      (bits (physicalCommandIndex r w t i j)).toNat := by
  let k : Fin (t * 3) := finProdFinEquiv (i, j)
  have hk : writerSourceIndex r w t k = physicalCommandIndex r w t i j := by
    simp only [writerSourceIndex, k, Equiv.symm_apply_apply]
  rw [writerMemory_eq_extend, ← hk]
  exact (writerSource_val_injective r w t h).extend_apply _ _ k

/-- Install the command tape from the actual output wires. All cells beyond the tape
remain blank, ready for the writer even on a rejecting path. -/
theorem install_writerMemory (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (fit : Fits w (writerBase r w t)) :
    let h : writerInput r w t ≤ 2 ^ (w + 1) :=
      (Nat.le_add_right _ _).trans (fit.mono (Nat.le_succ w)).le
    let bits := physicalOutputs emit addr sel cmp family alu w p t s advice xs y
    let m := writerMemory r w t h (bits ∘ writerSourceIndex r w t)
    let slots := physicalSlots emit addr sel cmp family alu w p t s advice xs y
    ∃ z, ExecWithin w SlotInstaller.code
      (SlotInstaller.initial (commandSource r w t 0) (writerInput r w t) t (outputWidth w) m)
      z (21 * t + 2) ∧
      (∀ j < 2 * t, z.mem (writerInput r w t + j) = (commandTape slots)[j]?.getD 0) ∧
      ∀ a, writerBase r w t ≤ a → z.mem a = 0 := by
  intro h bits m slots
  obtain ⟨z, run, values, frame⟩ := observed_install emit addr sel cmp family alu w p t s
    advice xs y 0 (writerInput r w t) m le_rfl fit
    (fun i j => by rw [Nat.zero_add]; exact writerMemory_command h bits i j)
  exact ⟨z, run, values, fun a ha => (frame a (.inr ha)).trans
    (writerMemory_zero_at h _ a ((Nat.le_add_right _ _).trans ha))⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
