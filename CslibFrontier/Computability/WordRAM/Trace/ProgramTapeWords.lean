/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
import CslibFrontier.Computability.WordRAM.InputArray

/-!
# Instruction words for the public register trace

The chronological reader and the diagonal verifier description both store
the opcode and three operands in program order.

## Main definitions

* `ProgramTape.words` serializes the public program as four words per instruction.

## Main results

* `fitsFields_of_maxOperand`: every instruction's fields fit once the opcode bits and the
  largest operand fit.
* `ProgramTape.words_fit` bounds the length and all words from the individual fields.
* `ProgramTape.image_init` identifies the tape in memory after an input prefix.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch

/-- The instruction fields fit the word width. -/
@[expose] def FitsFields (w : ℕ) (f : Uniform.Record) : Prop :=
  Fits w f.opcode ∧ Fits w f.first ∧ Fits w f.second ∧ Fits w f.third

/-- Once the five opcode bits and the largest operand `maxOperand p` fit in `w` bits, the fields
of every instruction of `p` fit. -/
theorem fitsFields_of_maxOperand {r w : ℕ} {p : List (Jobs.Instruction .exact r)} (hw : 5 ≤ w)
    (h : Fits w (maxOperand p)) : ∀ ins ∈ p, FitsFields w (fields (some ins)) := by
  intro ins hi
  obtain ⟨pc, valid, rfl⟩ := List.mem_iff_getElem.mp hi
  have fits := fields_fit_of_maxOperand h pc
  rw [List.getElem?_eq_getElem valid] at fits
  exact ⟨(fields_opcode_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw), fits⟩

namespace ProgramTape

/-- The four physical words of the public instruction format. -/
@[expose] def fieldWords (f : Uniform.Record) : Fin 4 → ℕ := ![f.opcode, f.first, f.second, f.third]

/-- Serialize each actual opcode record, in program-counter order. -/
def words {r : ℕ} (p : List (Jobs.Instruction .exact r)) : List ℕ :=
  (List.finRange p.length).flatMap fun i =>
    (List.finRange 4).map (fieldWords (fields (some p[i])))

/-- The program image has exactly four words per instruction. -/
theorem words_length {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    (words p).length = 4 * p.length := by
  simp only [words, List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate_nat, Nat.mul_comm]

/-- The input format preserves fitting instruction fields when stored as numeric words. -/
theorem words_fit {r m : ℕ} (p : List (Jobs.Instruction .exact r))
    (hLength : Fits m (4 * p.length))
    (hFields : ∀ ins ∈ p, FitsFields m (fields (some ins))) : InputFits m (words p) := by
  suffices h : ∀ (i : Fin p.length) (j : Fin 4), Fits m (fieldWords (fields (some p[i])) j) by
    simpa only [words, List.nil_append] using InputFits.flatMap_finRange []
      (fun i : Fin p.length => fieldWords (fields (some p[i])))
      (by simpa [Nat.mul_comm] using hLength)
      (by simp) h
  intro i j
  obtain ⟨ho, ha, hb, hc⟩ := hFields p[i] (List.getElem_mem i.isLt)
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun x => x.elim0)))) j
  exacts [ho, ha, hb, hc]

/-- The first word and instruction count of the immutable program area. -/
structure Layout where
  /-- Start of the opcode of instruction zero. -/
  base : ℕ
  /-- Number of consecutive four-word records. -/
  count : ℕ

/-- Each addressed row is the underlying public instruction record. -/
@[expose] def Image {r : ℕ} (L : Layout) (p : List (Jobs.Instruction .exact r))
    (mem : ℕ → ℕ) : Prop :=
  L.count = p.length ∧ ∀ i : Fin p.length, ∀ j : Fin 4,
    mem (L.base + 4 * i.val + j.val) = fieldWords (fields (some p[i])) j

/-- The standard word-list input has the program image immediately after its prefix. -/
theorem image_init {r s : ℕ} (pre : List ℕ) (p : List (Jobs.Instruction .exact r)) :
    Image ⟨pre.length + 1, p.length⟩ p (Data.init (pre ++ words p) : Data s).mem := by
  refine ⟨rfl, fun i j => ?_⟩
  change (Data.init _ : Data s).mem (pre.length + 1 + 4 * i.val + j.val) = _
  rw [show pre.length + 1 + 4 * i.val + j.val = pre.length + 1 + (i.val * 4 + j.val)
    by omega]
  exact Data.init_mem_flatMap_finRange pre
    (fun i : Fin p.length => fieldWords (fields (some p[i]))) i j

end ProgramTape

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch
