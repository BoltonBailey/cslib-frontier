/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.TorusEntryInput
public import CslibFrontier.Computability.WordRAM.DescriptionAppend
public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Replacing a boundary index and appending dense exponents

The source serialization uses the native opcode and operand words, address-value
advice records, and the remaining fixed data. The index is one contiguous final
field. The new compressor input is the active description for the guessed index
immediately followed by the dense exponent in parameter order.

## Main results

* `Stored.serialize_split` locates the final fixed data after the program and advice.
* `exec` supplies both zero-padded inputs and the source, target and exponent words
  for the entry test in the same memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 19][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary

open Cslib.ForMathlib.FiniteField.Laurent

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler CartierRow
open Cslib.WordRAM.DescriptionCopy.Append

/-- The fixed native program, its addressed advice, and the remaining fixed data.
The latter includes parameters and the distinguished boundary index. -/
structure Stored (r w : ℕ) where
  /-- Exact-basis public instructions and job commands. -/
  program : List (Cslib.WordRAM.RegisterTrace.Jobs.Instruction .exact r)
  /-- The address and data words supplied to the public RAM. -/
  advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))
  /-- Other data that do not change with the variable index. -/
  fixed : List ℕ

/-- One of the four native instruction fields in memory order. -/
def fieldWord (f : Uniform.Record) (j : Fin 4) : ℕ := ![f.opcode, f.first, f.second, f.third] j

/-- The raw instruction words have exactly the compiler's opcode and operand format. -/
def Stored.programWords {r w : ℕ} (D : Stored r w) : List ℕ :=
  List.ofFn fun a : Fin (4 * D.program.length) =>
    fieldWord (fields D.program[a.val / 4]?) ⟨a.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Address-value advice records use the same order as the public trace advice. -/
def Stored.adviceWords {r w : ℕ} (D : Stored r w) : List ℕ :=
  List.ofFn fun a : Fin (2 * D.advice.length) =>
    (D.advice[a.val / 2]?.map fun pair =>
      if a.val % 2 = 0 then pair.1.val else pair.2.val).getD 0

/-- The lengths precede the instruction, advice and fixed-data regions. -/
def Stored.serialize {r w : ℕ} (D : Stored r w) : List ℕ :=
  [D.program.length, D.advice.length, D.fixed.length] ++
    (D.programWords ++ (D.adviceWords ++ D.fixed))

/-- Serialization places the fixed data immediately after the lengths, program and advice. -/
theorem Stored.serialize_split {r w : ℕ} (D : Stored r w) :
    ∃ front : List ℕ, front.length = 3 + 4 * D.program.length + 2 * D.advice.length ∧
      D.serialize = front ++ D.fixed := by
  rw [Stored.serialize, ← List.append_assoc, ← List.append_assoc]
  refine ⟨_, ?_, rfl⟩
  simp only [List.length_append, Stored.programWords, Stored.adviceWords, List.length_ofFn]
  rfl

/-- Number of fixed words, including the three length headers. -/
theorem Stored.serialize_length {r w : ℕ} (D : Stored r w) :
    D.serialize.length = 3 + 4 * D.program.length + 2 * D.advice.length + D.fixed.length := by
  obtain ⟨front, size, split⟩ := D.serialize_split
  rw [split, List.length_append, size]

section Boundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r w h a H L : ℕ}

/-- Contiguous serialization of the active part of the description with a chosen index. -/
def description (D : Stored r w) (param : ι ≃ Fin h) (i : Index ι (Fin a) H) : List ℕ :=
  D.serialize ++ List.ofFn (indexWords param (Equiv.refl _) i)

/-- The compressor receives precisely the active description followed by the dense exponents. -/
def compressorWords (D : Stored r w) (param : ι ≃ Fin h) (i : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) : List ℕ :=
  description D param i ++ List.ofFn (fun a : Fin h => (m (param.symm a)).val)

/-- Concrete layout with one native word per field and per exponent. -/
def layout (D : Stored r w) (h source guess exponent dest : ℕ) : Layout :=
  ⟨source, guess, exponent, dest, D.serialize.length, h + 2, h⟩

/-- The compressor input length includes the dense exponent words and skips unused padding. -/
theorem compressorWords_length (D : Stored r w) (param : ι ≃ Fin h) (i : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) (src guess exponent dest : ℕ) :
    (compressorWords D param i m).length = (layout D h src guess exponent dest).activeWords := by
  simp only [compressorWords, description, layout, Layout.activeWords, Layout.descriptionWords,
    List.length_append, List.length_ofFn]

/-- The memory holds the serialized active description for the input index, the guessed
replacement, and the dense exponent words. -/
structure SourceImage (D : Stored r w) (param : ι ≃ Fin h) (target i : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) (src guess exponent : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The old active description, including its original boundary index. -/
  description : ∀ j < (description D param target).length,
    mem (src + j) = (description D param target)[j]?.getD 0
  /-- The accepted source index words. -/
  index : ∀ j : Fin (h + 2), mem (guess + j.val) = indexWords param (Equiv.refl _) i j
  /-- The dense exponent supplied in parameter order. -/
  exponents : ∀ j : Fin h, mem (exponent + j.val) = (m (param.symm j)).val

/-- The virtual description reads physically present active words and zero padding. -/
def descriptionView (L : Layout) (mem : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < L.descriptionWords then mem (L.output + j) else 0

/-- The compressor sees one combined array followed by zero padding. -/
def compressorView (L : Layout) (mem : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < L.activeWords then mem (L.output + j) else 0

/-- The same completed copy supplies the source row, original target row, and monomial
to the native entry packer. The original target remains in the old description. -/
def entrySources (L : Layout) : TorusEntryInput.Layout :=
  ⟨L.indexOutput, L.source + L.fixedWords, L.exponentOutput⟩

private theorem read_suffix (front : List ℕ) {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (front ++ List.ofFn f)[front.length + i.val]?.getD 0 = f i := by
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD, List.getD_ofFn]

/-- Read the unchanged serialized prefix from the original description. -/
theorem SourceImage.prefix {D : Stored r w} {param : ι ≃ Fin h}
    {target i : Index ι (Fin a) H} {m : ι → Fin (L + 1)} {src guess exponent : ℕ} {mem : ℕ → ℕ}
    (input : SourceImage D param target i m src guess exponent mem) (j : ℕ)
    (hj : j < D.serialize.length) : mem (src + j) = D.serialize[j]?.getD 0 := by
  have hdesc : j < (NativeBoundary.description D param target).length := by
    rw [NativeBoundary.description, List.length_append]
    omega
  rw [input.description j hdesc, NativeBoundary.description, List.getElem?_append_left hj]

/-- The target index follows the serialized store in every native description. -/
theorem description_read_target (D : Stored r w) (param : ι ≃ Fin h)
    (target : Index ι (Fin a) H) (j : Fin (h + 2)) :
    (description D param target)[D.serialize.length + j.val]?.getD 0 =
      indexWords param (Equiv.refl _) target j :=
  read_suffix _ _ j

/-- Read the original boundary row from the old description. -/
theorem SourceImage.targetIndex {D : Stored r w} {param : ι ≃ Fin h}
    {target i : Index ι (Fin a) H} {m : ι → Fin (L + 1)} {src guess exponent : ℕ} {mem : ℕ → ℕ}
    (input : SourceImage D param target i m src guess exponent mem) (j : Fin (h + 2)) :
    mem (src + D.serialize.length + j.val) = indexWords param (Equiv.refl _) target j := by
  have hdesc : D.serialize.length + j.val < (NativeBoundary.description D param target).length := by
    simpa only [NativeBoundary.description, List.length_append, List.length_ofFn,
      Nat.add_lt_add_iff_left] using j.isLt
  rw [Nat.add_assoc, input.description _ hdesc, description_read_target]

/-- Exact read agreement for both consumers of the native copy. -/
structure Prepared (D : Stored r w) (param : ι ≃ Fin h) (target i : Index ι (Fin a) H)
    (m : ι → Fin (L + 1)) (L' : Layout) (mem output : ℕ → ℕ) : Prop where
  /-- All three physical blocks were copied and all other cells are framed. -/
  image : Image L' mem output
  /-- The verifier reads the exact description for the replacement index, with zero padding. -/
  description : ∀ j, descriptionView L' output j = (description D param i)[j]?.getD 0
  /-- The combined active compressor input followed by zero padding. -/
  compressor : ∀ j, compressorView L' output j = (compressorWords D param i m)[j]?.getD 0
  /-- The same index and exponent words are ready to feed the native Cartier packer. -/
  entry : TorusEntryInput.Boxed (entrySources L') param i target (fun a => (m a).val) output

private theorem read_appended {n length base : ℕ} {mem : ℕ → ℕ}
    (front : List ℕ) (fields : Fin n → ℕ) (size : front.length = length)
    (first : ∀ j < length, mem (base + j) = front[j]?.getD 0)
    (suffix : ∀ j : Fin n, mem (base + length + j.val) = fields j) :
    ∀ j < length + n, mem (base + j) = (front ++ List.ofFn fields)[j]?.getD 0 := by
  subst length
  intro j hj
  by_cases hp : j < front.length
  · rw [List.getElem?_append_left hp, first j hp]
  · let i : Fin n := ⟨j - front.length, by omega⟩
    have eq : front.length + i.val = j := Nat.add_sub_of_le (by omega)
    rw [← eq, ← Nat.add_assoc, suffix, read_suffix]

private theorem padded_read {length base : ℕ} {mem : ℕ → ℕ} {words : List ℕ}
    (size : words.length = length)
    (reads : ∀ j < length, mem (base + j) = words[j]?.getD 0) (j : ℕ) :
    (if j < length then mem (base + j) else 0) = words[j]?.getD 0 := by
  split
  · exact reads j ‹_›
  · rw [List.getElem?_eq_none (by omega)]
    rfl

/-- One exact native program rewrites the active description and appends the dense exponents,
while keeping the original target for the entry test. -/
theorem exec {wordSize reserved : ℕ} (D : Stored r w) (param : ι ≃ Fin h)
    (target i : Index ι (Fin a) H) (m : ι → Fin (L + 1))
    (src guess exponent dest : ℕ) (mem : ℕ → ℕ)
    (input : SourceImage D param target i m src guess exponent mem)
    (valid : (layout D h src guess exponent dest).Valid wordSize reserved)
    (hOriginal : src + D.serialize.length + (h + 2) ≤ dest) :
    let P := layout D h src guess exponent dest
    ∃ y, ExecWithin wordSize code (initial P mem) y (ticks P) ∧
      Prepared D param target i m P mem y.mem := by
  intro P
  have h1 : Fits wordSize 1 := valid.end_fits.of_le (by
    have hr := valid.active_le
    change D.serialize.length + (h + 2) + h ≤ reserved at hr
    omega)
  obtain ⟨y, hy, hyMem⟩ := Cslib.WordRAM.DescriptionCopy.Append.exec valid mem h1
  have size : (description D param i).length = P.descriptionWords := by
    rw [description, List.length_append, List.length_ofFn]
    rfl
  have described : ∀ j < P.descriptionWords,
      y.mem (P.output + j) = (description D param i)[j]?.getD 0 :=
    read_appended D.serialize (indexWords param (Equiv.refl _) i) rfl
      (fun j hj => (hyMem.fixedRead j hj).trans (input.prefix j hj))
      (fun j => (hyMem.indexRead _ j.isLt).trans (input.index j))
  have combined : ∀ j < P.activeWords,
      y.mem (P.output + j) = (compressorWords D param i m)[j]?.getD 0 :=
    read_appended (description D param i) (fun k : Fin h => (m (param.symm k)).val) size
      described (fun k => (hyMem.exponentRead _ k.isLt).trans (input.exponents k))
  refine ⟨y, hy, hyMem, padded_read size described,
    padded_read (compressorWords_length D param i m src guess exponent dest) combined, ?_⟩
  constructor
  · intro j
    exact (hyMem.indexRead _ j.isLt).trans (input.index j)
  · intro j
    rw [entrySources, hyMem.outside _ (Or.inl (by
      change src + D.serialize.length + j.val < dest
      have := j.isLt
      omega))]
    exact input.targetIndex j
  · intro t
    rw [entrySources, hyMem.exponentRead _ (param t).isLt]
    change mem (exponent + (param t).val) = _
    rw [input.exponents (param t), Equiv.symm_apply_apply]

end Boundary

end Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary
