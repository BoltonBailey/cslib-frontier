/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobIssuance
public import CslibFrontier.Computability.WordRAM.UniformRecord
public import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
public import CslibFrontier.Computability.Circuit.Boolean.Minterms
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.Fin.Decode
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.List.FoldMax

/-!
# Batched instruction fetch and decode for the public exact-word RAM

A slot of a public program with private job output is stored as an opcode and three operands.
A native instruction takes the record `Cslib.WordRAM.Uniform.record` of the uniform interpreter,
the three job commands take opcodes 21 to 23, and a missing slot takes opcode zero. On a
circuit, the opcode occupies five wires and each operand occupies `w` wires.

All program counters of a trace read the same program table in one Boolean batch lookup. A
decoder at each returned row replaces the five opcode wires by 32 one-hot indicators and
forwards the operand wires. Reading a row back gives the instruction at its program counter
whenever the operands fit in `w` bits. The circuit hardwires the program, so this lookup takes
the place of the instruction-fetch memory accesses in the paper's encoding of a trace.

Numbers travel on these circuits little-endian, as `word` writes them. The same convention
reads a register file of `r` registers back from its `r * w` wires, one block of `w` wires per
register (`regWords`).

## Main definitions

* `fields`: the record of a program slot.
* `maxOperand`: the largest operand of a program.
* `decode`: recover a program slot from its record.
* `pcBits`, `word`: the width of the program-counter bus and a number on a fixed-width bus.
* `regWords`: the register words read from a flattened register file, one `w`-wire block each.
* `aluWidth`, `decoded`, `instructionBit`: the width of a decoded row, a decoded row and the
  bits of a packed table row.
* `instructionDecoder`, `compactLookup`, `fetch`: the decoder of one row, the shared table
  lookup and the complete fetch circuit.
* `readInstruction`: read an instruction from a decoded row.

## Main results

* `fields_fit_of_maxOperand`: every slot's operands fit any width that the largest operand
  fits.
* `decode_fields`: decoding a record recovers its program slot.
* `eval_fetch`: each output row of `fetch` is the decoded record of the slot at its program
  counter, for repeated and out-of-program counters too.
* `readInstruction_fetch`: reading a fetched row returns the instruction at its program
  counter when the three operands fit the bus width.
* `size_fetch`: the gate count of `fetch`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Jobs

/-- The record of a public program slot. A native instruction has its uniform record, the job
commands have opcodes 21, 22 and 23, and a missing slot has opcode zero. -/
@[expose] def fields {r : ℕ} : Option (Instruction .exact r) → Uniform.Record
  | none => Uniform.noRecord
  | some (.native i) => Uniform.record i
  | some .beginJob => ⟨21, 0, 0, 0⟩
  | some (.appendBit i) => ⟨22, i, 0, 0⟩
  | some .endJob => ⟨23, 0, 0, 0⟩

/-- Every opcode of a program slot fits the five opcode wires. -/
theorem fields_opcode_lt {r : ℕ} (o : Option (Instruction .exact r)) : (fields o).opcode < 32 := by
  unfold fields
  split
  all_goals try (unfold Uniform.record; split)
  all_goals try (unfold Uniform.binaryTag; split)
  all_goals simp

/-- The largest operand of any instruction of a program. -/
def maxOperand {r : ℕ} (p : List (Instruction .exact r)) : ℕ :=
  (p.map fun i => let f := fields (some i); max f.first (max f.second f.third)).foldl max 0

/-- If the largest operand of a program fits in `w` bits, so does every operand of every slot,
including the zero operands of a missing slot. -/
theorem fields_fit_of_maxOperand {r w : ℕ} {p : List (Instruction .exact r)}
    (h : Fits w (maxOperand p)) (pc : ℕ) :
    let f := fields p[pc]?
    Fits w f.first ∧ Fits w f.second ∧ Fits w f.third := by
  intro f
  rcases hi : p[pc]? with _ | i
  · simp [f, hi, fields, Fits]
  · have he : max (fields (some i)).first (max (fields (some i)).second (fields (some i)).third) ≤
        maxOperand p :=
      List.mem_le_foldl_max (List.mem_map.mpr ⟨i, List.mem_of_getElem? hi, rfl⟩)
    simp only [max_le_iff] at he
    simp only [f, hi]
    exact ⟨h.of_le he.1, h.of_le he.2.1, h.of_le he.2.2⟩

/-- Recover a program slot from its record. An invalid opcode or register index gives `none`. -/
def decode (r : ℕ) (f : Uniform.Record) : Option (Instruction .exact r) :=
  let a := Fin.ofNat? r f.first
  let b := Fin.ofNat? r f.second
  match Uniform.untag f.opcode with
  | some op => do return .native (.op (Op.exactBin op (← a) (← b) (← Fin.ofNat? r f.third)))
  | none =>
    match f.opcode with
    | 1 => a.map fun d => .native (.op (.const d f.second))
    | 2 => do return .native (.op (.copy (← a) (← b)))
    | 3 => a.map fun d => .native (.op (Op.exactWidth d))
    | 14 => do return .native (.op (.load (← a) (← b)))
    | 15 => do return .native (.op (.store (← a) (← b)))
    | 16 => some (.native (.jump f.first))
    | 17 => do return .native (.branch (.eq (← a) (← b)) f.third)
    | 18 => do return .native (.branch (.lt (← a) (← b)) f.third)
    | 19 => a.map fun i => .native (.halt i)
    | 20 => do return .native (.rand (← a) (← b))
    | 21 => some .beginJob
    | 22 => a.map .appendBit
    | 23 => some .endJob
    | _ => none

/-- Decoding the record of a program slot recovers the slot, for every register arity, every
exact operation and missing slots. -/
theorem decode_fields {r : ℕ} (o : Option (Instruction .exact r)) : decode r (fields o) = o := by
  cases o with
  | none => rfl
  | some i =>
    cases i with
    | beginJob | endJob => rfl
    | appendBit => simp [fields, decode, Uniform.untag]
    | native i =>
      cases i with
      | jump => rfl
      | halt | rand => simp [fields, Uniform.record, decode, Uniform.untag]
      | branch c pc => cases c <;> simp [fields, Uniform.record, decode, Uniform.untag]
      | op o =>
        cases o with
        | const | copy | load | store => simp [fields, Uniform.record, decode, Uniform.untag]
        | alu f d args =>
          cases f with
          | width =>
            have he : (![] : Fin 0 → Fin r) = args := Subsingleton.elim _ _
            simp [fields, Uniform.record, decode, Uniform.untag, Op.exactWidth, he]
          | bin op =>
            change Fin 2 → Fin r at args
            have he : ![args 0, args 1] = args := by
              funext j; match j with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
            simp [fields, Uniform.record, decode, Op.exactBin, he]

/-- Width of the program-counter bus. It represents every valid address and the fall-through
address immediately after the program. -/
@[expose] def pcBits (length : ℕ) : ℕ := Nat.clog 2 (length + 1)

/-- A natural number on a little-endian bus, truncated to its width. -/
@[expose] def word (w v : ℕ) : BitString w := (BitString.equivFin w).symm (Fin.ofNat (2 ^ w) v)

/-- A number that fits the bus width is read back from its bus. -/
theorem val_equivFin_word {w v : ℕ} (h : Fits w v) : (BitString.equivFin w (word w v) : ℕ) = v := by
  simp [word, Fin.ofNat, Nat.mod_eq_of_lt h]

/-- Read the little-endian word of a register from a flattened Boolean register file. -/
@[expose] def regWords {r w : ℕ} (x : BitString (r * w)) (i : Fin r) : ℕ :=
  BitString.equivFin w (BitString.block x i)

/-- Every register word read from a register file fits the register width. -/
theorem fits_regWords {r w : ℕ} (x : BitString (r * w)) (i : Fin r) : Fits w (regWords x i) :=
  (BitString.equivFin w (BitString.block x i)).isLt

/-- Writing each register with `word` and reading the register file back keeps the low `w` bits
of each value. -/
@[simp] theorem regWords_blocksEquiv_symm_word {r w : ℕ} (v : Fin r → ℕ) :
    regWords (BitString.blocksEquiv.symm fun i => word w (v i)) = fun i => v i % 2 ^ w := by
  funext i
  simp only [regWords, BitString.block_blocksEquiv_symm, word, Equiv.apply_symm_apply,
    Fin.val_ofNat]

private def arguments (w : ℕ) (f : Uniform.Record) : BitString (w + (w + w)) :=
  Fin.append (word w f.first) (Fin.append (word w f.second) (word w f.third))

private def code (w : ℕ) (f : Uniform.Record) : BitString (5 + (w + (w + w))) :=
  Fin.append (word 5 f.opcode) (arguments w f)

/-- Width of a decoded row: 32 one-hot opcode indicators and three `w`-wire operand buses. -/
abbrev aluWidth (w : ℕ) := 32 + (w + (w + w))

/-- One-hot opcode indicators followed by the three operand buses. -/
def decoded (w : ℕ) (f : Uniform.Record) : BitString (aluWidth w) :=
  Fin.append (fun k : Fin 32 => decide (f.opcode = k)) (arguments w f)

/-- Split a decoded row into its opcode indicators and three operand buses. -/
theorem decoded_eq (w : ℕ) (f : Uniform.Record) :
    decoded w f = Fin.append (fun k : Fin 32 => decide (f.opcode = k))
      (Fin.append (word w f.first) (Fin.append (word w f.second) (word w f.third))) := by
  simp [decoded, arguments]

/-- Decode the five opcode wires while forwarding all operand wires. -/
@[expose] def instructionDecoder (w : ℕ) :
    Circuit signature (5 + (w + (w + w))) (aluWidth w) :=
  ((mintermCircuit 5).comp (Circuit.wiring signature (Fin.castAdd (w + (w + w))))).append
    (Circuit.wiring signature (Fin.natAdd 5))

private theorem eval_decoder (w : ℕ) (f : Uniform.Record) (h : f.opcode < 32) :
    (instructionDecoder w).eval interpretation (code w f) = decoded w f := by
  simp only [instructionDecoder, code, decoded, circuit_simps]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Function.comp_def, word, Fin.ext_iff, Nat.mod_eq_of_lt h]
  · simp [Function.comp_def]

private def atPC {r : ℕ} (p : List (Instruction .exact r)) (bits : BitString (pcBits p.length)) :
    Uniform.Record := fields p[(BitString.equivFin _ bits).val]?

/-- The one shared batched lookup of packed opcode and operand rows. -/
def compactLookup {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    Circuit signature (ticks * pcBits p.length) (ticks * (5 + (w + (w + w)))) :=
  batchLookupCircuit (code w ∘ atPC p) ticks

/-- A bit of a packed opcode and operand row at its wire position. -/
@[expose] def instructionBit (w : ℕ) (f : Uniform.Record) (j : ℕ) : Bool :=
  if j < 5 then f.opcode.testBit j
  else
    let u := j - 5
    if u < w then f.first.testBit u
    else if u - w < w then f.second.testBit (u - w) else f.third.testBit (u - w - w)

private theorem code_bit (w : ℕ) (f : Uniform.Record) (j : Fin (5 + (w + (w + w)))) :
    code w f j = instructionBit w f j.val := by
  refine Fin.addCases (fun i => ?_) (fun u => ?_) j
  · simp only [code, Fin.append_left, word, BitString.equivFin_symm_apply, Fin.val_ofNat,
      Nat.testBit_mod_two_pow]
    simp [instructionBit, i.isLt]
  · refine Fin.addCases (fun i => ?_) (fun v => ?_) u
    · simp [code, arguments, word, instructionBit, BitString.equivFin_symm_apply,
        Nat.testBit_mod_two_pow, i.isLt]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) v
      · simp [code, arguments, word, instructionBit, Nat.testBit_mod_two_pow]
      · simp only [code, arguments, Fin.append_right]
        simp [word, instructionBit, Nat.testBit_mod_two_pow]

/-- Every source bit of the shared packed table, including the missing-slot rows. -/
theorem compactLookup_eq_bits {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    compactLookup w ticks p = batchLookupCircuit
      (fun a (b : Fin (5 + (w + (w + w)))) => instructionBit w
        (fields p[(BitString.equivFin (pcBits p.length) a).val]?) b.val) ticks := by
  apply congrArg (fun f => batchLookupCircuit f ticks)
  funext a b
  exact code_bit w _ b

/-- A Boolean circuit fetching and decoding all requested instructions at once. -/
@[expose] def fetch {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    Circuit signature (ticks * pcBits p.length) (ticks * aluWidth w) :=
  ((instructionDecoder w).replicate ticks).comp (compactLookup w ticks p)

/-- Gate bound for all fetches together, including the opcode decoder at every returned row. -/
theorem size_fetch {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r)) :
    let k := pcBits p.length
    (fetch w ticks p).size ≤ ticks * 125 +
      48 * (ticks + 2 ^ k) * (Nat.clog 2 (ticks + 2 ^ k) + 1) ^ 2 *
        (k + (5 + (w + (w + w))) + 1) := by
  have hd : (instructionDecoder w).size ≤ 125 := by
    simpa [instructionDecoder] using (show (mintermCircuit 5).size ≤ 125 by
      have := size_mintermCircuit_add_three_le 5; omega)
  have hr := size_batchLookupCircuit_le (code w ∘ atPC p) ticks
  simp only [fetch, compactLookup, Circuit.size_comp, Circuit.size_replicate]
  have := Nat.mul_le_mul_left ticks hd
  omega

/-- Every output row is the decoded record of the slot at its program counter, for every input,
including repeated and out-of-program counters. -/
theorem eval_fetch {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r))
    (x : BitString (ticks * pcBits p.length)) (j : Fin ticks) :
    let pc := (BitString.equivFin _ (BitString.block x j)).val
    BitString.block ((fetch w ticks p).eval interpretation x) j = decoded w (fields p[pc]?) := by
  simp [fetch, compactLookup, Circuit.eval_comp, block_blockMap, atPC, eval_decoder,
    fields_opcode_lt]

/-- The program-counter bus represents every valid address and one past the end, with at most
two table rows per address of the program or the fall-through address. -/
theorem pc_table_bounds (length : ℕ) :
    length < 2 ^ pcBits length ∧ 2 ^ pcBits length ≤ 2 * (length + 1) :=
  ⟨Nat.le_pow_clog (by decide) _, Nat.pow_clog_le_mul (by decide) (Nat.succ_ne_zero _)⟩

/-- Read the selected opcode and operand buses as an instruction. A row without a selected
opcode, an invalid opcode or an invalid register index gives `none`. -/
def readInstruction (r w : ℕ) (x : BitString (aluWidth w)) :
    Option (Instruction .exact r) := do
  let tag ← (List.finRange 32).find? (fun i => x (Fin.castAdd _ i))
  let arg := x ∘ Fin.natAdd 32
  let high := arg ∘ Fin.natAdd w
  decode r ⟨tag, BitString.equivFin w (arg ∘ Fin.castAdd _),
    BitString.equivFin w (high ∘ Fin.castAdd w), BitString.equivFin w (high ∘ Fin.natAdd w)⟩

/-- Reading a fetched row returns the instruction at its program counter when the three
operands of its record fit the bus width. -/
theorem readInstruction_fetch {r : ℕ} (w ticks : ℕ) (p : List (Instruction .exact r))
    (x : BitString (ticks * pcBits p.length)) (j : Fin ticks) :
    let pc := (BitString.equivFin _ (BitString.block x j)).val
    let f := fields p[pc]?
    Fits w f.first → Fits w f.second → Fits w f.third →
      readInstruction r w (BitString.block ((fetch w ticks p).eval interpretation x) j) =
        p[pc]? := by
  intro pc f ha hb hc
  rw [eval_fetch]
  change readInstruction r w (decoded w f) = p[pc]?
  let k : Fin 32 := ⟨f.opcode, fields_opcode_lt _⟩
  have hfind : (List.finRange 32).find? (fun i : Fin 32 => decide (f.opcode = i)) = some k := by
    have h : ∀ k : Fin 32, (List.finRange 32).find? (fun i => decide (k = i)) = some k := by
      decide
    simpa only [k, Fin.ext_iff] using h k
  simp only [readInstruction, decoded, arguments, Fin.append_left, Fin.append_right,
    Function.comp_def, hfind, Option.bind_eq_bind, Option.bind_some, val_equivFin_word ha,
    val_equivFin_word hb, val_equivFin_word hc]
  exact decode_fields _

end Cslib.WordRAM.RegisterTrace.Compiler
