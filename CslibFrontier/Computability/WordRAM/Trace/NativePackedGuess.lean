/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobMass
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Continuation weights for a packed guess

## Main definitions

* `block` runs a deterministic setup and then fills an interval with packed random words.

## Main results

* `block_length` is independent of the number of words and their width.
* `block_weight` sums the continuation over all assignments, keeping the header
  pointer and registers outside the bank available to the next stage.
-/

public section


namespace Cslib.WordRAM.GuessFrame.PackedWords

open RegisterTrace RegisterTrace.Jobs RegisterTrace.BinaryChoice

variable {r : ℕ}

private def writer (bank : Fin (2 + 8) ↪ Fin r) : Fin 8 ↪ Fin r :=
  ⟨fun i => bank (Fin.natAdd 2 i), bank.injective.comp (Fin.natAdd_injective 8 2)⟩

/-- Use the last eight setup registers as the packed writer's bank. -/
def block (bank : Fin (2 + 8) ↪ Fin r) (prep : Code .exact (2 + 8)) (pc : ℕ) :
    List (Jobs.Instruction .exact r) :=
  (((prep.rename bank).assemble pc).map Jobs.Instruction.native) ++
    (((code.rename (writer bank)).assemble (pc + prep.size)).map Jobs.Instruction.native)

/-- Both phases have fixed code size. -/
theorem block_length (bank : Fin (2 + 8) ↪ Fin r) (prep : Code .exact (2 + 8)) (pc : ℕ) :
    (block bank prep pc).length = prep.size + code.size := by
  simp only [block, List.length_append, List.length_map, Code.length_assemble, Code.size_rename]

/-- Each bit matrix contributes once. Only the setup must preserve the pointer explicitly.
The writer cannot address it. -/
theorem block_weight {M : Type*} [AddCommMonoid M] {pc d n base w T budget fuel : ℕ}
    (program : List (Jobs.Instruction .exact r)) (x : Data r)
    (bank : Fin (2 + 8) ↪ Fin r) (prep : Code .exact (2 + 8))
    (f : Option (JobPath r) → M) (weight : (Fin n → BitString d) → M)
    (placed : Cslib.Program.Contains program pc (block bank prep pc))
    (width : d ≤ w) (room : Fits w (base + n)) (clock : T + ticks d n + budget ≤ fuel)
    (setup : ∃ y, ExecWithin w prep (x.comap bank) y T ∧ y.regs 0 = x.regs (bank 0) ∧
      y.comap (Fin.natAdd 2) = initial d base n x.mem)
    (cont : ∀ (bits : Fin n → BitString d) (z : Data r) (t : ℕ), budget ≤ t →
      z.mem = install x.mem base bits → z.regs (bank 0) = x.regs (bank 0) →
      (∀ i, (∀ j, bank j ≠ i) → z.regs i = x.regs i) →
      jobMass w program f t (pc + prep.size + code.size) z = weight bits) :
    jobMass w program f fuel pc x = ∑ bits, weight bits := by
  unfold block at placed
  obtain ⟨a, ⟨used, hu, run⟩, ptr, init⟩ := setup
  let y := a.extend bank x
  have em : Emission w program ⟨pc, x⟩ ⟨pc + (prep.rename bank).size, y⟩ used [] :=
    Emission.assemble (run.rename bank.injective) placed.append_left
  have hp : Cslib.Program.Contains program (pc + prep.size)
      (((code.rename (writer bank)).assemble (pc + prep.size)).map Jobs.Instruction.native) := by
    simpa only [List.length_map, Code.length_assemble, Code.size_rename] using placed.append_right
  have ym : y.mem = x.mem := by
    have h := congrArg Data.mem init
    exact h
  have view : y.comap (writer bank) = initial d base n y.mem := by
    change (y.comap bank).comap (Fin.natAdd 2) = _
    rw [show y.comap bank = a from Data.comap_extend bank.injective a x, ym]
    exact init
  obtain ⟨draw, state, hd, depth, law, post⟩ :=
    exec_rename w d base n (writer bank) y width room view
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show used ≤ fuel by omega)
  rw [jobMass.of_emission f t em, Code.size_rename]
  refine jobMass.uniform_prefix_of_eval (fun bits => (state bits, ticks d n)) hd hp
    (fun _ _ => by dsimp; omega) depth law (by simp [BitString, pow_mul]) f weight ?_
  intro bits
  rw [Code.size_rename]
  obtain ⟨mem, _, keep⟩ := post bits
  refine cont bits _ _ (by dsimp; omega) (ym ▸ mem) ?_ fun i hi => ?_
  · exact (keep _ fun j => bank.injective.ne (by
      intro he
      have := congrArg Fin.val he
      simp at this)).trans ((Data.extend_regs_of_eq bank.injective a x 0 _ rfl).trans ptr)
  · exact (keep _ fun j => hi (Fin.natAdd 2 j)).trans (Data.extend_regs_of_forall_ne a x i hi)

end Cslib.WordRAM.GuessFrame.PackedWords
