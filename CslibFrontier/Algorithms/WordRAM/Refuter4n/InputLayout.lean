/-
Copyright (c) 2026 Christian Reitwiessner, Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedState
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.WordRAM.Realization.RecordOps
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Algorithms.WordRAM.Refuter4n.TruthTable
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Ring.GeomSum

/-!
# Word layout of the input circuit of the `4n - 9d` refuter, and its charged decoding

The input layout of the Word-RAM refuter of issue `#4322` (Milestone 4), and a fixed
standard-basis program `initCode` that decodes it and builds the packed initial state
`initialPacked C` of `Cslib.Algorithms.WordRAM.Refuter4n.PackedState` in memory, with an
`ExecWithin` certificate and an explicit instruction bound in the library's Word-RAM cost model.
No running time is claimed here for the refuter as a whole.

**Input layout** (`encode`). A circuit `C : Circuit (fullSignature 2 Bool) n 1` with `s = C.size`
program lines is the word list `[n, s]`, then the three words `LineWords` (tag, left, right) of
each line in program order, then the number of the output wire. The line words are read off the
existing circuit code `Circuit.code` (`codeWords`), so wires are their numbers
`Wire.toNat` (`input i ↦ i`, `gate k ↦ n + k`). A line `.fn op` has the 4-bit truth table `ttOf` of
`op` as tag (below `16`) and the numbers of its two wires; a constant line `.con c` has tag
`16 + c` and operand words `0`. This is a word list for `Cslib.WordRAM.Data.init`, one field per
word, so the program reads each field with one load. It is separate from the bit-string code
`Cslib.Circuits.Circuit.encCircuit`, whose decoding on the Word-RAM would need bit parsing.
The words determine the circuit (`encode_injective`).
`LineWords` has the shape of the gate row `GateRow` of the packed state but other contents (wire
numbers and the constant tags `16 + c`, not argument codes), so it is a separate record. At an
admitted width every input word fits (`inputFits_encode`). For clients that read the input, the line
words of a program are `progWords` (one `lineWords` per line), and `init_encode_lines` reads them
and the output wire in the initial data; supporting lemmas, not results: `lineWords_fn`,
`lineWords_con`, `progWords_gate`, `length_progWords`, `mem_progWords`.

**Decoding.** `initCode` decodes the lines in one pass in program order, as the one-pass
gate-table builder of `SemiCircuit.ofCircuitBinary`: line `j` reads the literal codes
(`litCode`) of the earlier lines, absorbs the negations of its operands into its
truth table, and is either a function of one operand (`unaryLit`) or the binary gate `n + j` with
gate row `⟨tt, left, right⟩`. The arithmetic decoder that the program computes is private and is
proved equal to the builder line by line (literal codes and gate rows) through the public
prefix and last-line interface of `SemiCircuit.OfCircuit`, so the public statement is about
`initialPacked C` itself.

**Memory image** (`Layout`, `Stored`). From a base address, the parameter mask, auxiliary mask,
gate mask, output literal and number of pairs, then `N` gate rows of three words, `E` equation
words, `n` rows of the parameter map and room for `N` two-word pair records. `layout C` places it
just past the input (base `4 + 3 s`) with `N = nameBound C` and `E = eqnBound C`; the program keeps
one scratch word per line after it, in `[(layout C).top, workEnd C)`, and states nothing about
their final values. `Stored L P` does not relate the sizes in `L` to the table lengths of `P`; a
client uses it with `layout C` and the length facts of `Rep`. Its tables are fixed-stride record
arrays `Cslib.WordRAM.Realization.HoldsRecords` (gate rows of three words, equation and parameter
words of one, pair records of two), so the framing and slicing lemmas of that predicate apply;
`Stored.of_words` builds it from the words of the state, row by row.

**Width condition** (`FitsWidth`). `w ≥ n + C.size + 2` (the basis of `Rep.fits`) and `w ≥ 7`
(the tags `16, 17`, and the workspace when `n + C.size < 5`). At these widths the input words fit
(`inputFits_encode`) and every address of the workspace fits (`fits_workEnd`). Memory past the
input starts at zero, so the zero words of the state (unused gate rows, the equation table, the
auxiliary mask, the empty pair list) need no stores.

**Bound.** `exec_initCode`: from `encode C`, at every admitted width, `initCode` stores
`initialPacked C` at `layout C` in at most `initTime C = 6 n + 73 s + 50` instructions in the
library's Word-RAM cost model, counting every load, store, arithmetic and bitwise operation,
comparison, branch and loop test, and every cell outside `[base, workEnd C)` ends as it started.
The workspace bound (`workEnd C`, linear in `n + s`) and the instruction bound are separate
statements.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.LineWords`, `codeWords`, `encode`: the input layout.
* `Cslib.Algorithms.WordRAM.Refuter4n.progWords`, `lineWords`: the line words of a program and of
  a line.
* `Cslib.Algorithms.WordRAM.Refuter4n.Layout` (`rowAddr`, `eqnAddr`, `phiAddr`, `pairAddr`,
  `top`), `Stored`, `layout`, `workEnd`: the memory image of a packed state.
* `Cslib.Algorithms.WordRAM.Refuter4n.FitsWidth`: the admitted widths.
* `Cslib.Algorithms.WordRAM.Refuter4n.initCode`, `initTime`: the program and its bound.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.encode_injective`: the input words determine the circuit.
* `Cslib.Algorithms.WordRAM.Refuter4n.inputFits_encode`, `fits_workEnd`: fields and addresses
  fit at the admitted widths.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_initCode`: charged decoding and initial-state
  construction.

Supporting lemmas, not results: `length_encode` (the input length `3 + 3 * C.size`),
`init_encode_header` (the header of the input in the initial
data and zero past the input) and `fits_of_fitsWidth` (a linear bound in the name bound fits at an
admitted width).
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit

variable {n : ℕ}

/-! ### The input layout -/

/-- The three input words of a program line, stored in this order. -/
structure LineWords where
  /-- The truth table `ttOf` (below `16`) of a `.fn` line, or `16 + c` for a constant `.con c`. -/
  tag : ℕ
  /-- The wire number of the first operand (`0` for a constant line). -/
  left : ℕ
  /-- The wire number of the second operand (`0` for a constant line). -/
  right : ℕ

/-- The words of a line code (`Line.code`: the operation and the numbers `Wire.toNat` of the wires
it reads): `.fn op` has the truth table `ttOf` of `op` as tag (below `16`) and the numbers of its
two wires; `.con c` has tag `16 + c` and operand words `0`. -/
@[expose] def codeWords : (fullSignature 2 Bool).Op × List ℕ → LineWords
  | (.fn op, ws) => ⟨ttOf fun a b => op ![a, b], ws.getD 0 0, ws.getD 1 0⟩
  | (.con c, _) => ⟨16 + c.toNat, 0, 0⟩

/-- The Word-RAM input of a circuit, read off its code `Circuit.code` (line codes and output wire
numbers): `[n, s]`, the three words `codeWords` of each line, the number of the output wire. -/
@[expose] def encode (C : Circuit (fullSignature 2 Bool) n 1) : List ℕ :=
  n :: C.size :: (C.code.1.map codeWords).flatMap (fun t => [t.tag, t.left, t.right]) ++ C.code.2

/-- The line words of a program in program order. -/
@[expose] def progWords {g : ℕ} (p : Program (fullSignature 2 Bool) n g) : List LineWords :=
  p.code.map codeWords

private theorem encode_eq (C : Circuit (fullSignature 2 Bool) n 1) :
    encode C = n :: C.size :: (progWords C.program).flatMap (fun t => [t.tag, t.left, t.right]) ++
      [(C.outputs 0).toNat] := rfl

/-- The words of one line. -/
@[expose] def lineWords {g : ℕ} (line : Line (fullSignature 2 Bool) n g) : LineWords :=
  codeWords line.code

/-- The words of a line `.fn op`: its truth table and the numbers of its two wires. -/
theorem lineWords_fn {g : ℕ} (op : (Fin 2 → Bool) → Bool)
    (w : Fin ((fullSignature 2 Bool).Arity (.fn op)) → Wire n g) :
    lineWords (⟨.fn op, w⟩ : Line (fullSignature 2 Bool) n g) =
      ⟨ttOf fun a b => op ![a, b], (w ⟨0, by simp [fullSignature]⟩).toNat,
        (w ⟨1, by simp [fullSignature]⟩).toNat⟩ := rfl

/-- The words of a constant line `.con c`: the tag `16 + c` and operand words `0`. -/
theorem lineWords_con {g : ℕ} (c : Bool)
    (w : Fin ((fullSignature 2 Bool).Arity (.con c)) → Wire n g) :
    lineWords (⟨.con c, w⟩ : Line (fullSignature 2 Bool) n g) = ⟨16 + c.toNat, 0, 0⟩ := rfl

/-- The line words of a program with one more line. -/
theorem progWords_gate {g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (line : Line (fullSignature 2 Bool) n g) :
    progWords (p.gate line) = progWords p ++ [lineWords line] := by
  simp [progWords, lineWords]

/-! ### The decoder -/

/-- A decoded line: its literal code and, for a genuinely binary line, its gate row. -/
private structure DecodedLine where
  lit : ℕ
  row : Option GateRow

/-- The literal code of a wire word, given the literal codes `L` of the earlier lines: input
`i ↦ litCode (node i false) = 2 i + 4`, gate `k ↦ L[k]`. -/
private def wireLit (n : ℕ) (L : List ℕ) (x : ℕ) : ℕ :=
  if x < n then x + x + 4 else L.getD (x - n) 0

/-- Classify line `j` with absorbed truth table `u` and operand literal codes `x₀, x₁`: a
function of one operand (`unaryLit`) or a binary gate `n + j`. Returns the literal code of the
line and the gate row, if any. -/
private def classify (n j u x₀ x₁ : ℕ) : DecodedLine :=
  if (u ^^^ (u >>> 1)) &&& 5 = 0 then
    ⟨if u &&& 1 = (u >>> 2) &&& 1 then (u &&& 1) + (u &&& 1)
      else x₀ - (x₀ &&& 1) + (u &&& 1), none⟩
  else if (u ^^^ (u >>> 2)) &&& 3 = 0 then
    ⟨if u &&& 1 = (u >>> 1) &&& 1 then (u &&& 1) + (u &&& 1)
      else x₁ - (x₁ &&& 1) + (u &&& 1), none⟩
  else ⟨(n + j) + (n + j) + 4, some ⟨u, x₀ >>> 1, x₁ >>> 1⟩⟩

/-- Decode line `j` given the literal codes `L` of the earlier lines: its literal code and, for a
genuinely binary line, the gate row of gate `n + j`. -/
private def lineOut (n j : ℕ) (L : List ℕ) (tr : LineWords) : DecodedLine :=
  if tr.tag < 16 then
    classify n j (absorbNeg tr.tag (wireLit n L tr.left) (wireLit n L tr.right))
      (wireLit n L tr.left) (wireLit n L tr.right)
  else ⟨(tr.tag - 16) + (tr.tag - 16), none⟩

/-- Decode the lines in order, each reading the literal codes of the earlier ones. -/
private def decodeLines (n : ℕ) (trs : List LineWords) : List DecodedLine :=
  trs.foldl (fun acc tr => acc ++ [lineOut n acc.length (acc.map DecodedLine.lit) tr]) []

private theorem decodeLines_append_singleton (l : List LineWords) (tr : LineWords) :
    decodeLines n (l ++ [tr]) = decodeLines n l ++
      [lineOut n (decodeLines n l).length ((decodeLines n l).map DecodedLine.lit) tr] := by
  simp [decodeLines, List.foldl_append]

private theorem length_decodeLines (l : List LineWords) :
    (decodeLines n l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l tr ih => simp [decodeLines_append_singleton, ih]

/-! ### Literal codes -/

private theorem litCode_and_one (ℓ : Lit) : litCode ℓ &&& 1 = ℓ.neg.toNat := by
  rw [Nat.and_one_is_mod, litCode]; cases ℓ.neg <;> simp

private theorem litCode_testBit_zero (ℓ : Lit) : (litCode ℓ).testBit 0 = ℓ.neg := by
  have h := litCode_and_one ℓ
  rw [Nat.and_one_is_mod] at h
  rw [Nat.testBit_zero, h]
  cases ℓ.neg <;> simp

private theorem litCode_shiftRight (ℓ : Lit) : litCode ℓ >>> 1 = argCode ℓ.arg := by
  rw [Nat.shiftRight_eq_div_pow, pow_one, litCode_div_two]

private theorem wireLit_toNat {g : ℕ} (wLit : Wire n g → Lit) (L : List ℕ)
    (hin : ∀ i : Fin n, wLit (.input i) = Lit.node i false)
    (hL : ∀ k : Fin g, L.getD k 0 = litCode (wLit (.gate k))) (w : Wire n g) :
    wireLit n L w.toNat = litCode (wLit w) := by
  cases w with
  | input i =>
    simp only [hin, wireLit, Wire.toNat_input, i.isLt, ↓reduceIte, litCode, Lit.node, argCode,
      Bool.toNat_false]
    omega
  | gate k =>
    simp [wireLit, Wire.toNat_gate, ← hL]

/-- **One line.** On the literal codes of the earlier lines, `lineOut` is the literal code and the
gate row that the one-pass builder of `ofCircuitBinary` assigns to the line. -/
private theorem lineOut_lineWords {g : ℕ} (wLit : Wire n g → Lit) (L : List ℕ)
    (hin : ∀ i : Fin n, wLit (.input i) = Lit.node i false)
    (hL : ∀ k : Fin g, L.getD k 0 = litCode (wLit (.gate k)))
    (line : Line (fullSignature 2 Bool) n g) :
    lineOut n g L (lineWords line) = ⟨litCode (lineBinaryLit wLit line),
      if binaryB2Cost line.op = 1 then some (rowOf (lineBinaryGate wLit line)) else none⟩ := by
  rcases line with ⟨op | c, w⟩
  · have h0 := wireLit_toNat wLit L hin hL (w ⟨0, by simp [fullSignature]⟩)
    have h1 := wireLit_toNat wLit L hin hL (w ⟨1, by simp [fullSignature]⟩)
    simp only [lineWords_fn, lineOut, classify, h0, h1, lineBinaryLit, lineBinaryGate, binaryB2Cost]
    generalize wLit (w ⟨0, by simp [fullSignature]⟩) = l₀
    generalize wLit (w ⟨1, by simp [fullSignature]⟩) = l₁
    have ht := ttOf_lt fun a b => op ![a, b]
    simp only [ht, ↓reduceIte, litCode_shiftRight, absorbNeg_ttOf, litCode_testBit_zero,
      litCode_and_one]
    rcases l₀ with ⟨a₀, n₀⟩
    rcases l₁ with ⟨a₁, n₁⟩
    simp only [unaryLit, rowOf, ttOf, litCode, Lit.const, argCode]
    obtain ⟨b₀₀, h₀₀⟩ : ∃ b, op ![false, false] = b := ⟨_, rfl⟩
    obtain ⟨b₀₁, h₀₁⟩ : ∃ b, op ![false, true] = b := ⟨_, rfl⟩
    obtain ⟨b₁₀, h₁₀⟩ : ∃ b, op ![true, false] = b := ⟨_, rfl⟩
    obtain ⟨b₁₁, h₁₁⟩ : ∃ b, op ![true, true] = b := ⟨_, rfl⟩
    cases n₀ <;> cases n₁ <;>
      simp only [Bool.xor_true, Bool.xor_false, Bool.not_false, Bool.not_true, h₀₀, h₀₁, h₁₀,
        h₁₁] <;>
      cases b₀₀ <;> cases b₀₁ <;> cases b₁₀ <;> cases b₁₁ <;>
      simp [Lit.node, show ∀ x : ℕ, 2 * (x + 2) = x + x + 4 from fun x => by omega]
  · cases c <;>
      simp [lineWords_con, lineOut, lineBinaryLit, binaryB2Cost, litCode, Lit.const, argCode]

/-- **Program.** Decoding the line words of a program gives, line by line, the folded literal
code of the one-pass builder (`programGateLit`) and the gate row of the binary gate `n + j`, if
any. -/
private theorem decodeLines_progWords : ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) n g),
    decodeLines n (progWords p) = List.ofFn fun j : Fin g =>
      ⟨litCode (programGateLit p j),
        if n + (j : ℕ) ∈ programBinaryGates p then some (rowOf (programBinaryGate p (n + j)))
        else none⟩
  | _, .empty => rfl
  | _, @Program.gate _ _ g p line => by
    have ih := decodeLines_progWords p
    have hlen : (decodeLines n (progWords p)).length = g := by rw [ih, List.length_ofFn]
    rw [progWords_gate, decodeLines_append_singleton, hlen, List.ofFn_succ_last, ih]
    have hne : ∀ j : Fin g, n + (j : ℕ) ≠ n + g := fun j => by have := j.isLt; omega
    congr 1
    · refine List.ofFn_inj.2 (funext fun j => ?_)
      rw [Fin.val_castSucc]
      simp only [programGateLit_gate_castSucc, mem_programBinaryGates_gate_of_ne p line (hne j),
        programBinaryGate_gate_of_ne p line (hne j)]
    · rw [lineOut_lineWords (programWireLit p) _ (programWireLit_wireInput p) (fun k => by
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_ofFn,
            programWireLit_wireGate])]
      simp only [Fin.val_last, programGateLit_gate_last, mem_programBinaryGates_gate_last,
        programBinaryGate_gate_last]

/-! ### Validity of the encoding -/

/-- The words of line `j` are valid: the tag is below `18`, a `.fn` line reads only inputs and
earlier lines, and a constant line has operand words `0`. -/
private def WordsOK (n j : ℕ) (tr : LineWords) : Prop :=
  tr.tag < 18 ∧ (tr.tag < 16 → tr.left < n + j ∧ tr.right < n + j) ∧
    (16 ≤ tr.tag → tr.left = 0 ∧ tr.right = 0)

private theorem wordsOK_lineWords {g : ℕ} (line : Line (fullSignature 2 Bool) n g) :
    WordsOK n g (lineWords line) := by
  rcases line with ⟨op | c, w⟩
  · have := ttOf_lt fun a b => op ![a, b]
    refine ⟨by simp only [lineWords_fn]; omega, fun _ => ⟨Wire.toNat_lt _, Wire.toNat_lt _⟩,
      fun h => ?_⟩
    simp only [lineWords_fn] at h
    omega
  · have := Bool.toNat_le c
    refine ⟨by simp only [lineWords_con]; omega, fun h => ?_, fun _ => ⟨rfl, rfl⟩⟩
    simp only [lineWords_con] at h
    omega

private theorem progWords_ok : ∀ {g : ℕ} (p : Program (fullSignature 2 Bool) n g),
    (progWords p).length = g ∧ ∀ j < g, WordsOK n j ((progWords p).getD j ⟨0, 0, 0⟩)
  | _, .empty => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | _, @Program.gate _ _ g p line => by
    obtain ⟨hl, hok⟩ := progWords_ok p
    refine ⟨by simp [progWords_gate, hl], fun j hj => ?_⟩
    simp only [progWords_gate]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hok j hj
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
      exact wordsOK_lineWords line

/-- The `c`-th word of a triple. -/
private def lineWord (tr : LineWords) : ℕ → ℕ
  | 0 => tr.tag
  | 1 => tr.left
  | _ => tr.right

private theorem getD_flatMap_triple : ∀ (l : List LineWords) (j c : ℕ), j < l.length →
    c < 3 → (l.flatMap fun t => [t.tag, t.left, t.right]).getD (3 * j + c) 0 =
      lineWord (l.getD j ⟨0, 0, 0⟩) c
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | t :: l, 0, c, _, hc => by
    interval_cases c <;> rfl
  | t :: l, j + 1, c, hj, hc => by
    rw [List.flatMap_cons, show 3 * (j + 1) + c = 3 * j + c + 3 by omega,
      List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, List.getD_cons_succ]
    exact getD_flatMap_triple l j c (by simpa using hj) hc

private theorem length_flatMap_triple (l : List LineWords) :
    (l.flatMap fun t => [t.tag, t.left, t.right]).length = 3 * l.length := by
  simp [List.length_flatMap, Nat.mul_comm]

/-- Length of `encode C`: header `n, C.size`, `3 * C.size` line words, and output wire. -/
theorem length_encode (C : Circuit (fullSignature 2 Bool) n 1) :
    (encode C).length = 3 + 3 * C.size := by
  simp only [encode_eq, List.length_append, List.length_cons, length_flatMap_triple,
    (progWords_ok C.program).1, List.length_nil]
  omega

/-- **The header of the input in memory.** In the initial data of the input `encode C`: `n` in
cell `1`, the number of lines in cell `2`, and zero from `4 + 3 C.size` on, for every number `r`
of registers. -/
theorem init_encode_header {r : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) :
    (Cslib.WordRAM.Data.init (encode C) : Cslib.WordRAM.Data r).mem 1 = n ∧
    (Cslib.WordRAM.Data.init (encode C) : Cslib.WordRAM.Data r).mem 2 = C.size ∧
    ∀ a, 4 + 3 * C.size ≤ a →
      (Cslib.WordRAM.Data.init (encode C) : Cslib.WordRAM.Data r).mem a = 0 := by
  refine ⟨rfl, rfl, fun a ha => ?_⟩
  rw [show a = (a - 1) + 1 by omega, Cslib.WordRAM.Data.init_mem_succ, List.getD_eq_default]
  rw [length_encode]
  omega

/-- **The lines of the input in memory.** In the initial data of the input `encode C`: the three
words of line `j` from cell `3 + 3 j`, and the number of the output wire after the lines. -/
theorem init_encode_lines {r : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) :
    (∀ j < C.size,
      (Cslib.WordRAM.Data.init (encode C) : Cslib.WordRAM.Data r).mem (3 + 3 * j) =
          ((progWords C.program).getD j ⟨0, 0, 0⟩).tag ∧
        (Cslib.WordRAM.Data.init (encode C) : Cslib.WordRAM.Data r).mem (3 + 3 * j + 1) =
          ((progWords C.program).getD j ⟨0, 0, 0⟩).left ∧
        (Cslib.WordRAM.Data.init (encode C) : Cslib.WordRAM.Data r).mem (3 + 3 * j + 2) =
          ((progWords C.program).getD j ⟨0, 0, 0⟩).right) ∧
      (Cslib.WordRAM.Data.init (encode C) : Cslib.WordRAM.Data r).mem (3 + 3 * C.size) =
        (C.outputs 0).toNat := by
  have hl := (progWords_ok C.program).1
  have hf := length_flatMap_triple (progWords C.program)
  rw [hl] at hf
  have hline : ∀ j < C.size, ∀ c < 3,
      (Cslib.WordRAM.Data.init (encode C) : Cslib.WordRAM.Data r).mem (3 + 3 * j + c) =
        lineWord ((progWords C.program).getD j ⟨0, 0, 0⟩) c := fun j hj c hc => by
    rw [show 3 + 3 * j + c = (3 * j + c + 1 + 1) + 1 by omega, Cslib.WordRAM.Data.init_mem_succ]
    simp only [encode_eq]
    rw [List.getD_append _ _ _ _ (by simp only [List.length_cons, hf]; omega),
      List.getD_cons_succ, List.getD_cons_succ]
    exact getD_flatMap_triple _ j c (by rw [hl]; exact hj) hc
  refine ⟨fun j hj => ⟨hline j hj 0 (by decide), hline j hj 1 (by decide),
    hline j hj 2 (by decide)⟩, ?_⟩
  rw [show 3 + 3 * C.size = (3 * C.size + 2) + 1 by omega, Cslib.WordRAM.Data.init_mem_succ]
  simp only [encode_eq]
  rw [List.getD_append_right _ _ _ _ (by simp [hf])]
  simp [hf]

/-! ### Decoding prefixes -/

private theorem getD_decodeLines (l : List LineWords) {k : ℕ} (hk : k < l.length) :
    (decodeLines n l).getD k ⟨0, none⟩ =
      lineOut n k (((decodeLines n l).take k).map DecodedLine.lit)
        (l.getD k ⟨0, 0, 0⟩) := by
  induction l using List.reverseRecOn with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | append_singleton l tr ih =>
    have hD := length_decodeLines (n := n) l
    rw [decodeLines_append_singleton]
    rcases Nat.lt_or_ge k l.length with hkl | hkl
    · rw [List.getD_append _ _ _ _ (by omega), List.take_append_of_le_length (by omega),
        List.getD_append _ _ _ _ hkl]
      exact ih hkl
    · have hk' : k = l.length := by
        rw [List.length_append, List.length_singleton] at hk; omega
      subst hk'
      rw [List.getD_append_right _ _ _ _ (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega), List.getD_append_right _ _ _ _ le_rfl, hD]
      simp

/-! ### The decoded circuit -/

/-- The decoded lines of `C`. -/
private abbrev outs (C : Circuit (fullSignature 2 Bool) n 1) : List DecodedLine :=
  decodeLines n (progWords C.program)

private theorem getD_outs (C : Circuit (fullSignature 2 Bool) n 1) {j : ℕ} (hj : j < C.size) :
    (outs C).getD j ⟨0, none⟩ = ⟨litCode (programGateLit C.program ⟨j, hj⟩),
      if n + j ∈ (initialState C).gates then
        some (rowOf ((initialState C).gate (n + j))) else none⟩ := by
  rw [outs, decodeLines_progWords, List.getD_eq_getElem _ _ (by simpa using hj),
    List.getElem_ofFn]
  change _ = DecodedLine.mk _ (if n + j ∈ (ofCircuitBinary C).gates then
    some (rowOf ((ofCircuitBinary C).gate (n + j))) else none)
  rw [ofCircuitBinary_gates, ofCircuitBinary_gate]

private theorem length_outs (C : Circuit (fullSignature 2 Bool) n 1) :
    (outs C).length = C.size := by
  rw [outs, length_decodeLines, (progWords_ok C.program).1]

private theorem code_lt (C : Circuit (fullSignature 2 Bool) n 1) {j : ℕ} (hj : j < C.size) :
    ((outs C).getD j ⟨0, none⟩).lit < 2 * nameBound C + 4 := by
  rw [getD_outs C hj, ← programWireLit_wireGate]
  exact litCode_lt fun t ht => (reads_programWireLit C.program (.gate ⟨j, hj⟩) ht).2

private theorem out_eq (C : Circuit (fullSignature 2 Bool) n 1) :
    litCode (initialState C).out =
      wireLit n ((outs C).map DecodedLine.lit) ((C.outputs 0).toNat) := by
  change litCode (ofCircuitBinary C).out = _
  rw [ofCircuitBinary_out]
  refine (wireLit_toNat (programWireLit C.program) _ (programWireLit_wireInput _)
    (fun k => ?_) _).symm
  rw [List.getD_eq_getElem _ _ (by simp [length_outs]), List.getElem_map]
  have := getD_outs C k.isLt
  rw [List.getD_eq_getElem _ _ (by simp [length_outs])] at this
  rw [this, programWireLit_wireGate]

private theorem maskOf_gates (C : Circuit (fullSignature 2 Bool) n 1) :
    maskOf (initialState C).gates = ∑ j ∈ Finset.range C.size,
      if ((outs C).getD j ⟨0, none⟩).row.isSome then 2 ^ (n + j) else 0 := by
  have hG : (initialState C).gates =
      ((Finset.range C.size).filter fun j => n + j ∈ (initialState C).gates).map
        (addLeftEmbedding n) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · intro hi
      have := mem_gates_ofCircuitBinary hi
      exact ⟨i - n, ⟨by omega, by rwa [Nat.add_sub_cancel' this.1]⟩, by omega⟩
    · rintro ⟨j, ⟨-, hj⟩, rfl⟩
      exact hj
  rw [maskOf, hG, Finset.sum_map, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [getD_outs C (Finset.mem_range.1 hj)]
  by_cases h : n + j ∈ (initialState C).gates <;> simp [h]

private theorem maskOf_range (k : ℕ) : maskOf (Finset.range k) = 2 ^ k - 1 := by
  rw [maskOf, Nat.geomSum_eq le_rfl, Nat.add_one_sub_one, Nat.div_one]

/-- Every line word of a program has a tag below `18` and wire numbers at most `n + g`. -/
theorem mem_progWords {g : ℕ} (p : Program (fullSignature 2 Bool) n g) (t : LineWords)
    (ht : t ∈ progWords p) : t.tag < 18 ∧ t.left ≤ n + g ∧ t.right ≤ n + g := by
  obtain ⟨hl, hok⟩ := progWords_ok p
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have hjg : j < g := hl ▸ hj
  obtain ⟨h1, h2, h3⟩ := List.getD_eq_getElem (progWords p) ⟨0, 0, 0⟩ hj ▸ hok j hjg
  by_cases h16 : (progWords p)[j].tag < 16
  · have := h2 h16
    exact ⟨h1, by omega, by omega⟩
  · have := h3 (by omega)
    exact ⟨h1, by omega, by omega⟩

/-- A program with `g` lines has `g` line words. -/
theorem length_progWords {g : ℕ} (p : Program (fullSignature 2 Bool) n g) :
    (progWords p).length = g :=
  (progWords_ok p).1

/-! ### Faithfulness of the input layout -/

/-- Read a line code back from its words. -/
private def wordsCode (t : LineWords) : (fullSignature 2 Bool).Op × List ℕ :=
  if t.tag < 16 then (FullOp.fn fun x => t.tag.testBit (idx (x 0) (x 1)), [t.left, t.right])
  else (FullOp.con (decide (t.tag = 17)), [])

private theorem wordsCode_codeWords (g : (fullSignature 2 Bool).Op × List ℕ)
    (hg : g.2.length = (fullSignature 2 Bool).Arity g.1) : wordsCode (codeWords g) = g := by
  obtain ⟨op | c, ws⟩ := g
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (hg : ws.length = 2)
    simp only [codeWords, wordsCode, ttOf_lt, ↓reduceIte, List.getD_cons_zero,
      List.getD_cons_succ]
    refine Prod.ext (congrArg FullOp.fn (funext fun x => ?_)) rfl
    rw [testBit_ttOf]
    congr 1
    ext i
    fin_cases i <;> rfl
  · obtain rfl : ws = [] := List.length_eq_zero_iff.1 hg
    cases c <;> simp [codeWords, wordsCode]

private theorem length_of_mem_code {g : ℕ} (p : Program (fullSignature 2 Bool) n g) :
    ∀ x ∈ p.code, x.2.length = (fullSignature 2 Bool).Arity x.1 := by
  induction p with
  | empty => simp
  | gate p line ih =>
    intro x hx
    rw [Program.code_gate, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact Line.length_code_snd line

private theorem map_wordsCode_progWords {g : ℕ} (p : Program (fullSignature 2 Bool) n g) :
    (progWords p).map wordsCode = p.code := by
  rw [progWords, List.map_map]
  exact (List.map_congr_left fun x hx => wordsCode_codeWords x (length_of_mem_code p x hx)).trans
    (List.map_id _)

private theorem flatMap_triple_injective : ∀ {l₁ l₂ : List LineWords},
    l₁.flatMap (fun t => [t.tag, t.left, t.right]) =
      l₂.flatMap (fun t => [t.tag, t.left, t.right]) → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | ⟨_, _, _⟩ :: _, ⟨_, _, _⟩ :: _, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    rw [flatMap_triple_injective h]

/-- **Faithful layout.** The input words determine the circuit. -/
theorem encode_injective :
    Function.Injective (encode : Circuit (fullSignature 2 Bool) n 1 → List ℕ) := by
  intro C₁ C₂ h
  rw [encode_eq, encode_eq] at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨-, hs, h⟩ := h
  have hl : ((progWords C₁.program).flatMap fun t => [t.tag, t.left, t.right]).length =
      ((progWords C₂.program).flatMap fun t => [t.tag, t.left, t.right]).length := by
    rw [length_flatMap_triple, length_flatMap_triple, (progWords_ok C₁.program).1,
      (progWords_ok C₂.program).1, hs]
  obtain ⟨hw, ho⟩ := List.append_inj h hl
  have hp := congrArg (List.map wordsCode) (flatMap_triple_injective hw)
  rw [map_wordsCode_progWords, map_wordsCode_progWords] at hp
  refine Circuit.code_injective (Prod.ext hp ?_)
  simpa [Circuit.code] using ho

/-! ### The memory image of a packed state -/

/-- Addresses of a packed state in memory, from the base address `base`, with `N` gate rows,
`E` equation words and `n` rows of the parameter map. -/
structure Layout where
  /-- Address of the parameter mask; then the auxiliary mask, gate mask, output literal and
  number of pairs. -/
  base : ℕ
  /-- Number of gate rows. -/
  N : ℕ
  /-- Number of equation words. -/
  E : ℕ
  /-- Number of rows of the parameter map. -/
  n : ℕ

namespace Layout

/-- Word `c < 3` of gate row `J`. -/
@[expose] def rowAddr (L : Layout) (J c : ℕ) : ℕ := L.base + 5 + 3 * J + c

/-- Equation word `e`. -/
@[expose] def eqnAddr (L : Layout) (e : ℕ) : ℕ := L.base + 5 + 3 * L.N + e

/-- Row `i` of the parameter map. -/
@[expose] def phiAddr (L : Layout) (i : ℕ) : ℕ := L.base + 5 + 3 * L.N + L.E + i

/-- Word `c < 2` of pair record `k` (room for `N` records, `Rep.length_pairs_le`). -/
@[expose] def pairAddr (L : Layout) (k c : ℕ) : ℕ := L.base + 5 + 3 * L.N + L.E + L.n + 2 * k + c

/-- The first address past the packed state. -/
@[expose] def top (L : Layout) : ℕ := L.base + 5 + 5 * L.N + L.E + L.n

end Layout

/-- The memory `mem` holds the words of the packed state `P` at the addresses of `L`. It does not
relate the sizes `L.N`, `L.E`, `L.n` to the table lengths of `P`, so the regions are disjoint only
when those lengths are at most the sizes (as for `layout C` and a state represented by `Rep`). -/
structure Stored (L : Layout) (P : PackedState) (mem : ℕ → ℕ) : Prop where
  /-- The parameter mask. -/
  params : mem L.base = P.params
  /-- The auxiliary mask. -/
  aux : mem (L.base + 1) = P.aux
  /-- The gate mask. -/
  gates : mem (L.base + 2) = P.gates
  /-- The output literal. -/
  out : mem (L.base + 3) = P.out
  /-- The number of pair records. -/
  pairCount : mem (L.base + 4) = P.pairs.length
  /-- The gate rows `⟨tt, left, right⟩`, three words each from `L.rowAddr 0 0`. -/
  gateRows : Cslib.WordRAM.Realization.HoldsRecords 3 (L.rowAddr 0 0)
    (P.gateRows.map fun r => ![r.tt, r.left, r.right]) mem
  /-- The equation words, one each from `L.eqnAddr 0`. -/
  eqnRows : Cslib.WordRAM.Realization.HoldsRecords 1 (L.eqnAddr 0) (P.eqnRows.map fun e => ![e]) mem
  /-- The rows of the parameter map, one word each from `L.phiAddr 0`. -/
  phiRows : Cslib.WordRAM.Realization.HoldsRecords 1 (L.phiAddr 0) (P.phiRows.map fun r => ![r]) mem
  /-- The pair records, two words each from `L.pairAddr 0 0`. -/
  pairs : Cslib.WordRAM.Realization.HoldsRecords 2 (L.pairAddr 0 0)
    (P.pairs.map fun pr => ![pr.1, pr.2]) mem

/-- One-word records: the words `mem (base + i) = xs.getD i 0` give the stride-one record array
of `xs`. -/
private theorem holdsRecords_one_of_words {base : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : ∀ i < xs.length, mem (base + i) = xs.getD i 0) :
    Cslib.WordRAM.Realization.HoldsRecords 1 base (xs.map fun x => ![x]) mem := by
  intro i hi c
  rw [List.length_map] at hi
  rw [Fin.fin_one_eq_zero c, Fin.val_zero, Nat.one_mul, Nat.add_zero, List.getElem_map, h i hi,
    List.getD_eq_getElem _ _ hi]
  rfl

/-- `Stored` from its words, row by row. -/
theorem Stored.of_words {L : Layout} {P : PackedState} {mem : ℕ → ℕ}
    (h₀ : mem L.base = P.params) (h₁ : mem (L.base + 1) = P.aux)
    (h₂ : mem (L.base + 2) = P.gates) (h₃ : mem (L.base + 3) = P.out)
    (h₄ : mem (L.base + 4) = P.pairs.length)
    (hg : ∀ J < P.gateRows.length, mem (L.rowAddr J 0) = (P.gateRows.getD J ⟨0, 0, 0⟩).tt ∧
      mem (L.rowAddr J 1) = (P.gateRows.getD J ⟨0, 0, 0⟩).left ∧
      mem (L.rowAddr J 2) = (P.gateRows.getD J ⟨0, 0, 0⟩).right)
    (he : ∀ e < P.eqnRows.length, mem (L.eqnAddr e) = P.eqnRows.getD e 0)
    (hp : ∀ i < P.phiRows.length, mem (L.phiAddr i) = P.phiRows.getD i 0)
    (hq : ∀ k < P.pairs.length, mem (L.pairAddr k 0) = (P.pairs.getD k (0, 0)).1 ∧
      mem (L.pairAddr k 1) = (P.pairs.getD k (0, 0)).2) :
    Stored L P mem := by
  refine ⟨h₀, h₁, h₂, h₃, h₄, fun J hJ c => ?_,
    holdsRecords_one_of_words fun e hE => (congrArg mem (by unfold Layout.eqnAddr; omega)).trans
      (he e hE),
    holdsRecords_one_of_words fun i hi => (congrArg mem (by unfold Layout.phiAddr; omega)).trans
      (hp i hi),
    fun k hk c => ?_⟩
  · rw [List.length_map] at hJ
    obtain ⟨a, b, d⟩ := hg J hJ
    rw [List.getD_eq_getElem _ _ hJ] at a b d
    have hA : ∀ c' : ℕ, L.rowAddr 0 0 + 3 * J + c' = L.rowAddr J c' := fun c' => by
      unfold Layout.rowAddr; omega
    rw [hA, List.getElem_map]
    fin_cases c
    exacts [a, b, d]
  · rw [List.length_map] at hk
    obtain ⟨a, b⟩ := hq k hk
    rw [List.getD_eq_getElem _ _ hk] at a b
    have hA : ∀ c' : ℕ, L.pairAddr 0 0 + 2 * k + c' = L.pairAddr k c' := fun c' => by
      unfold Layout.pairAddr; omega
    rw [hA, List.getElem_map]
    fin_cases c
    exacts [a, b]

/-- The layout of the initial state of `C`, just past the input: base `4 + 3 C.size`,
`nameBound C` gate rows, `eqnBound C` equation words and `n` rows of the parameter map. The
program keeps one scratch word per line at `top + j`. -/
@[expose] def layout (C : Circuit (fullSignature 2 Bool) n 1) : Layout :=
  ⟨4 + 3 * C.size, nameBound C, eqnBound C, n⟩

/-- The end of the workspace of the program: the packed state and one scratch word per line. -/
@[expose] def workEnd (C : Circuit (fullSignature 2 Bool) n 1) : ℕ := (layout C).top + C.size

private theorem workEnd_eq (C : Circuit (fullSignature 2 Bool) n 1) :
    workEnd C = 9 + 16 * C.size + 11 * n := by
  simp only [workEnd, layout, Layout.top, nameBound, eqnBound]; omega

/-- Admitted word widths: `w ≥ n + C.size + 2` (the width basis of `Rep.fits`) and `w ≥ 7` (the
tags `16, 17` of constant lines, and the workspace of small circuits). -/
@[expose] def FitsWidth (C : Circuit (fullSignature 2 Bool) n 1) (w : ℕ) : Prop :=
  nameBound C + 2 ≤ w ∧ 7 ≤ w

private theorem lin_lt_two_pow {N : ℕ} (h : 6 ≤ N) : 23 * N + 20 < 4 * 2 ^ N := by
  induction N, h using Nat.le_induction with
  | base => decide
  | succ N _ ih => rw [pow_succ]; omega

/-- At an admitted width a number fits if it is at most `23 N + 20` for the name bound `N`, and
below `128` when `N < 6`. The workspace of the decoding (`fits_workEnd`) and of the run of the
refuter are such numbers. -/
theorem fits_of_fitsWidth (C : Circuit (fullSignature 2 Bool) n 1) {w a : ℕ}
    (hw : FitsWidth C w) (ha : a ≤ 23 * nameBound C + 20) (hs : nameBound C < 6 → a < 128) :
    Cslib.WordRAM.Fits w a := by
  obtain ⟨hwN, hw7⟩ := hw
  have h1 := Nat.pow_le_pow_right (n := 2) two_pos hwN
  have h2 := Nat.pow_le_pow_right (n := 2) two_pos hw7
  rw [pow_add] at h1
  change a < 2 ^ w
  rcases Nat.lt_or_ge (nameBound C) 6 with h | h
  · have : (2 : ℕ) ^ 7 = 128 := rfl
    have := hs h
    omega
  · have := lin_lt_two_pow h
    have : (2 : ℕ) ^ 2 = 4 := rfl
    omega

/-- **Fit of the workspace.** At an admitted width every address of the program, up to
`workEnd C = 9 + 16 C.size + 11 n`, fits in a word. -/
theorem fits_workEnd (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : FitsWidth C w) :
    Cslib.WordRAM.Fits w (workEnd C) := by
  have hE := workEnd_eq C
  exact fits_of_fitsWidth C hw (by simp only [nameBound]; omega)
    (fun h => by simp only [nameBound] at h; omega)

/-- **Fit of the input.** At an admitted width, the input length and every input word (`n`, the
line count, tags below `18`, wire words below `n + C.size`) fit in a word. -/
theorem inputFits_encode (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : FitsWidth C w) :
    Cslib.WordRAM.InputFits w (encode C) := by
  have hWE := fits_workEnd C hw
  obtain ⟨hwN, hw7⟩ := hw
  have hw5 : 5 ≤ w := by omega
  have hE := workEnd_eq C
  have h32 := Nat.pow_le_pow_right (n := 2) two_pos hw5
  change workEnd C < 2 ^ w at hWE
  refine ⟨?_, fun v hv => ?_⟩
  · change (encode C).length < 2 ^ w
    rw [length_encode]
    omega
  · change v < 2 ^ w
    simp only [encode_eq, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl | ⟨t, ht, hv⟩) | rfl
    · omega
    · omega
    · obtain ⟨h1, h2, h3⟩ := mem_progWords C.program t ht
      have : (2 : ℕ) ^ 5 = 32 := rfl
      rcases hv with rfl | rfl | rfl <;> omega
    · have := Wire.toNat_lt (C.outputs 0)
      omega

/-! ### The Word-RAM program -/

/-- A register below `k` is not a register at index `k` or above. -/
private theorem ne_of_lt_val {k : ℕ} {i r : Fin 24} (hi : i.val < k) (hr : k ≤ r.val := by decide) :
    i ≠ r := fun h => by subst h; omega

section Program

open Cslib.WordRAM

/-- `n`. -/
private abbrev rN : Fin 24 := 0
/-- `s`, the number of lines. -/
private abbrev rS : Fin 24 := 1
/-- Constant `1`. -/
private abbrev rOne : Fin 24 := 2
/-- Constant `0`. -/
private abbrev rZero : Fin 24 := 3
/-- Constant `2`. -/
private abbrev rTwo : Fin 24 := 4
/-- Constant `3`. -/
private abbrev rThree : Fin 24 := 5
/-- Constant `4`. -/
private abbrev rFour : Fin 24 := 6
/-- Constant `5`. -/
private abbrev rFive : Fin 24 := 7
/-- Constant `16`. -/
private abbrev r16 : Fin 24 := 8
/-- Address of the first gate row. -/
private abbrev rRow : Fin 24 := 9
/-- Address of the literal scratch table. -/
private abbrev rLit : Fin 24 := 10
/-- Address of the first `phi` row. -/
private abbrev rPhi : Fin 24 := 11
/-- Base address of the packed state. -/
private abbrev rBase : Fin 24 := 12
/-- Loop counter. -/
private abbrev rI : Fin 24 := 13
/-- Input address. -/
private abbrev rA : Fin 24 := 14
/-- Power of two `2 ^ (n + j)`. -/
private abbrev rP : Fin 24 := 15
/-- Gate mask. -/
private abbrev rG : Fin 24 := 16
/-- Truth table. -/
private abbrev rT : Fin 24 := 17
/-- First operand. -/
private abbrev rX0 : Fin 24 := 18
/-- Second operand. -/
private abbrev rX1 : Fin 24 := 19
/-- Literal code of the line. -/
private abbrev rC : Fin 24 := 20
/-- Scratch. -/
private abbrev rU : Fin 24 := 21
/-- Scratch. -/
private abbrev rV : Fin 24 := 22
/-- Scratch. -/
private abbrev rW : Fin 24 := 23

/-- The literal code of the wire word in `rX0`. -/
private def litX0 : Code .standard 24 := ram[
  if rX0 < rN then [ rX0 ← rX0 + rX0; rX0 ← rX0 + rFour ]
    else [ rX0 ← rX0 - rN; rX0 ← rX0 + rLit; rX0 ← *rX0 ] ]

private theorem exec_litX0 {w W : ℕ} (y : Data 24) (L : List ℕ) (hW : Fits w W)
    (hfour : y.regs rFour = 4) (hx : y.regs rX0 + y.regs rX0 + 4 ≤ W)
    (hl : y.regs rX0 - y.regs rN + y.regs rLit ≤ W)
    (hm : y.regs rN ≤ y.regs rX0 →
      y.mem (y.regs rX0 - y.regs rN + y.regs rLit) = L.getD (y.regs rX0 - y.regs rN) 0) :
    ∃ z, ExecWithin w litX0 y z 6 ∧ z.mem = y.mem ∧
      (∀ i : Fin 24, i ≠ rX0 → z.regs i = y.regs i) ∧
      z.regs rX0 = wireLit (y.regs rN) L (y.regs rX0) := by
  wram_exec * [litX0, hfour]
  · exact ⟨rfl, fun i hi => by wram_simp, by wram_simp [wireLit, hc]⟩
  · exact ⟨rfl, fun i hi => by wram_simp, by wram_simp [wireLit, hc, hm (by omega)]⟩

/-- The literal code of the wire word in `rX1`: `litX0` with the registers `rX0, rX1` swapped. -/
private def litX1 : Code .standard 24 := litX0.rename (Equiv.swap rX0 rX1)

private theorem exec_litX1 {w W : ℕ} (y : Data 24) (L : List ℕ) (hW : Fits w W)
    (hfour : y.regs rFour = 4) (hx : y.regs rX1 + y.regs rX1 + 4 ≤ W)
    (hl : y.regs rX1 - y.regs rN + y.regs rLit ≤ W)
    (hm : y.regs rN ≤ y.regs rX1 →
      y.mem (y.regs rX1 - y.regs rN + y.regs rLit) = L.getD (y.regs rX1 - y.regs rN) 0) :
    ∃ z, ExecWithin w litX1 y z 6 ∧ z.mem = y.mem ∧
      (∀ i : Fin 24, i ≠ rX1 → z.regs i = y.regs i) ∧
      z.regs rX1 = wireLit (y.regs rN) L (y.regs rX1) := by
  have hc : ∀ (x : Data 24) i, (x.comap (Equiv.swap rX0 rX1)).regs i =
      x.regs (Equiv.swap rX0 rX1 i) := fun _ _ => rfl
  have hcm : ∀ x : Data 24, (x.comap (Equiv.swap rX0 rX1)).mem = x.mem := fun _ => rfl
  have h0 : Equiv.swap rX0 rX1 rX0 = rX1 := Equiv.swap_apply_left _ _
  have hN : Equiv.swap rX0 rX1 rN = rN := by decide
  have h4 : Equiv.swap rX0 rX1 rFour = rFour := by decide
  have hL : Equiv.swap rX0 rX1 rLit = rLit := by decide
  obtain ⟨z, hz, ⟨hzm, hzr, hzv⟩, -⟩ := ExecWithin.rename_post (Equiv.swap rX0 rX1).injective
    (exec_litX0 (y.comap (Equiv.swap rX0 rX1)) L hW (by simpa only [hc, h4] using hfour)
      (by simpa only [hc, h0] using hx) (by simpa only [hc, h0, hN, hL] using hl)
      (by simpa only [hc, hcm, h0, hN, hL] using hm))
  refine ⟨z, hz, by simpa only [hcm] using hzm, fun i hi => ?_, ?_⟩
  · have hi' : Equiv.swap rX0 rX1 i ≠ rX0 := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact hi
    simpa only [hc, Equiv.swap_apply_self] using hzr _ hi'
  · simpa only [hc, h0, hN, hL] using hzv

/-- Absorb the operand negations into the truth table in `rT`. -/
private def absorbBlk : Code .standard 24 := ram[
  rU ← rX1 &&& rOne;
  if rU = rOne then [ rU ← rT &&& rFive; rU ← rU <<< rOne; rV ← rT >>> rOne; rV ← rV &&& rFive;
    rT ← rU ||| rV ] else [ rU ← rU ];
  rU ← rX0 &&& rOne;
  if rU = rOne then [ rU ← rT &&& rThree; rU ← rU <<< rTwo; rV ← rT >>> rTwo;
    rV ← rV &&& rThree; rT ← rU ||| rV ] else [ rU ← rU ] ]

private theorem exec_absorbBlk {w : ℕ} (y : Data 24) (hw : 5 ≤ w)
    (hone : y.regs rOne = 1) (htwo : y.regs rTwo = 2) (hthree : y.regs rThree = 3)
    (hfive : y.regs rFive = 5) (ht : y.regs rT < 16) :
    ∃ z, ExecWithin w absorbBlk y z 16 ∧ z.mem = y.mem ∧
      (∀ i : Fin 24, i ≠ rT → i ≠ rU → i ≠ rV → z.regs i = y.regs i) ∧
      z.regs rT = absorbNeg (y.regs rT) (y.regs rX0) (y.regs rX1) := by
  have h16 : Fits w 16 := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hw)
  have hlo := swapLo_lt _ ht
  wram_exec * [absorbBlk, hone, htwo, hthree, hfive]
  all_goals exact ⟨rfl, fun i h1 h2 h3 => by wram_simp, by
    wram_simp
    simp only [absorbNeg, swapLo, swapHi, *, ↓reduceIte]⟩

/-- Row field `c` of an optional gate row (`0` for no row). -/
private def rowField : Option GateRow → ℕ → ℕ
  | none, _ => 0
  | some r, 0 => r.tt
  | some r, 1 => r.left
  | some r, _ => r.right

/-- Classify the line from the absorbed truth table in `rT`; for a binary line, store its gate
row and add `rP` to the gate mask. -/
private def classBlk : Code .standard 24 := ram[
  rW ← rT &&& rOne; rU ← rT >>> rOne; rU ← rT ^^^ rU; rU ← rU &&& rFive;
  if rU = rZero then [ rV ← rT >>> rTwo; rV ← rV &&& rOne;
    if rW = rV then [ rC ← rW + rW ] else [ rC ← rX0 &&& rOne; rC ← rX0 - rC; rC ← rC + rW ] ]
  else [ rU ← rT >>> rTwo; rU ← rT ^^^ rU; rU ← rU &&& rThree;
    if rU = rZero then [ rV ← rT >>> rOne; rV ← rV &&& rOne;
      if rW = rV then [ rC ← rW + rW ] else [ rC ← rX1 &&& rOne; rC ← rX1 - rC; rC ← rC + rW ] ]
    else [ rC ← rN + rI; rV ← rC * rThree; rV ← rV + rRow;
      *rV ← rT; rV ← rV + rOne; rU ← rX0 >>> rOne; *rV ← rU; rV ← rV + rOne;
      rU ← rX1 >>> rOne; *rV ← rU;
      rG ← rG + rP; rC ← rC + rC; rC ← rC + rFour ] ] ]

private theorem exec_classBlk {w W : ℕ} (y : Data 24) (hW : Fits w W) (hw : 5 ≤ w)
    (hone : y.regs rOne = 1) (hzero : y.regs rZero = 0) (htwo : y.regs rTwo = 2)
    (hthree : y.regs rThree = 3) (hfour : y.regs rFour = 4) (hfive : y.regs rFive = 5)
    (ht : y.regs rT < 16) (hx₀ : y.regs rX0 + 1 ≤ W) (hx₁ : y.regs rX1 + 1 ≤ W)
    (hrow : y.regs rRow + 3 * (y.regs rN + y.regs rI) + 2 ≤ W)
    (hg : y.regs rG + y.regs rP ≤ W)
    (hz : ∀ c < 3, y.mem (y.regs rRow + 3 * (y.regs rN + y.regs rI) + c) = 0) :
    ∃ z, ExecWithin w classBlk y z 30 ∧
      (∀ i : Fin 24, i ≠ rC → i ≠ rU → i ≠ rV → i ≠ rW → i ≠ rG → z.regs i = y.regs i) ∧
      z.regs rC = (classify (y.regs rN) (y.regs rI) (y.regs rT) (y.regs rX0) (y.regs rX1)).lit ∧
      z.regs rG = y.regs rG + (if (classify (y.regs rN) (y.regs rI) (y.regs rT) (y.regs rX0)
        (y.regs rX1)).row.isSome then y.regs rP else 0) ∧
      (∀ c < 3, z.mem (y.regs rRow + 3 * (y.regs rN + y.regs rI) + c) = rowField
        (classify (y.regs rN) (y.regs rI) (y.regs rT) (y.regs rX0) (y.regs rX1)).row c) ∧
      ∀ a, (a < y.regs rRow + 3 * (y.regs rN + y.regs rI) ∨
        y.regs rRow + 3 * (y.regs rN + y.regs rI) + 3 ≤ a) → z.mem a = y.mem a := by
  have h16 : Fits w 16 := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos hw)
  wram_exec * [classBlk, hone, hzero, htwo, hthree, hfour, hfive]
  all_goals
    refine ⟨fun i h1 h2 h3 h4 h5 => by wram_simp, ?_, ?_, fun c hc3 => ?_, fun a ha => ?_⟩
  all_goals wram_simp
  all_goals simp only [classify, *, ↓reduceIte, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, rowField, add_zero]
  interval_cases c <;> simp only [Data.write, Data.set_mem, Function.update_apply] <;>
    split_ifs <;> first | rfl | omega

/-- Read the three words of a line. -/
private def readBlk : Code .standard 24 := ram[
  rT ← *rA; rA ← rA + rOne; rX0 ← *rA; rA ← rA + rOne; rX1 ← *rA; rA ← rA + rOne ]

/-- The literal code `2 c` of a constant line with tag `16 + c`. -/
private def conBlk : Code .standard 24 := ram[ rC ← rT - r16; rC ← rC + rC ]

/-- Store the literal code of the line and advance to the next line. -/
private def storeBlk : Code .standard 24 := ram[
  rV ← rLit + rI; *rV ← rC; rP ← rP + rP; rI ← rI + rOne ]

/-- A `.fn` line: operand literals, absorption, classification. -/
private def fnBlk : Code .standard 24 := .seq litX0 (.seq litX1 (.seq absorbBlk classBlk))

/-- One line of the decoder. -/
private def lineBody : Code .standard 24 :=
  .seq readBlk (.seq (.branch (.lt rT r16) fnBlk conBlk) storeBlk)

private theorem exec_lineBody {w W : ℕ} (y : Data 24) (L : List ℕ) (tr : LineWords)
    (hW : Fits w W) (hw : 5 ≤ w)
    (hone : y.regs rOne = 1) (hzero : y.regs rZero = 0) (htwo : y.regs rTwo = 2)
    (hthree : y.regs rThree = 3) (hfour : y.regs rFour = 4) (hfive : y.regs rFive = 5)
    (h16 : y.regs r16 = 16)
    (htr₀ : y.mem (y.regs rA) = tr.tag) (htr₁ : y.mem (y.regs rA + 1) = tr.left)
    (htr₂ : y.mem (y.regs rA + 1 + 1) = tr.right) (hok : WordsOK (y.regs rN) (y.regs rI) tr)
    (hL : ∀ k < y.regs rI, y.mem (k + y.regs rLit) = L.getD k 0)
    (hLb : ∀ k < y.regs rI, L.getD k 0 + 1 ≤ W)
    (hn : 2 * (y.regs rN + y.regs rI) + 4 ≤ W) (hA : y.regs rA + 3 ≤ W)
    (hlit : y.regs rLit + y.regs rI + 1 ≤ W)
    (hrow : y.regs rRow + 3 * (y.regs rN + y.regs rI) + 3 ≤ y.regs rLit)
    (hg : y.regs rG + y.regs rP ≤ W) (hP : y.regs rP + y.regs rP ≤ W)
    (hz : ∀ c < 3, y.mem (y.regs rRow + 3 * (y.regs rN + y.regs rI) + c) = 0) :
    ∃ z, ExecWithin w lineBody y z 71 ∧
      (∀ i : Fin 24, i.val < 13 → z.regs i = y.regs i) ∧
      z.regs rA = y.regs rA + 3 ∧ z.regs rI = y.regs rI + 1 ∧
      z.regs rP = y.regs rP + y.regs rP ∧
      z.regs rG = y.regs rG +
        (if (lineOut (y.regs rN) (y.regs rI) L tr).row.isSome then y.regs rP else 0) ∧
      z.mem (y.regs rLit + y.regs rI) = (lineOut (y.regs rN) (y.regs rI) L tr).lit ∧
      (∀ c < 3, z.mem (y.regs rRow + 3 * (y.regs rN + y.regs rI) + c) =
        rowField (lineOut (y.regs rN) (y.regs rI) L tr).row c) ∧
      ∀ a, a ≠ y.regs rLit + y.regs rI → (a < y.regs rRow + 3 * (y.regs rN + y.regs rI) ∨
        y.regs rRow + 3 * (y.regs rN + y.regs rI) + 3 ≤ a) → z.mem a = y.mem a := by
  obtain ⟨y₁, he₁, hm₁, hr₁, hT₁, hX0₁, hX1₁, hA₁⟩ : ∃ y₁, ExecWithin w readBlk y y₁ 6 ∧
      y₁.mem = y.mem ∧
      (∀ i : Fin 24, i ≠ rT → i ≠ rX0 → i ≠ rX1 → i ≠ rA → y₁.regs i = y.regs i) ∧
      y₁.regs rT = tr.tag ∧ y₁.regs rX0 = tr.left ∧ y₁.regs rX1 = tr.right ∧
      y₁.regs rA = y.regs rA + 3 := by
    wram_exec * [readBlk, hone, htr₀, htr₁, htr₂]
    exact ⟨rfl, fun i h1 h2 h3 h4 => by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  have r₁ : ∀ i : Fin 24, i.val < 17 → i ≠ rA → y₁.regs i = y.regs i := fun i hi hiA =>
    hr₁ i (ne_of_lt_val hi) (ne_of_lt_val hi)
      (ne_of_lt_val hi) hiA
  set n := y.regs rN with hn_def
  set j := y.regs rI with hj_def
  set R := y.regs rRow + 3 * (n + j) with hR_def
  set o := lineOut n j L tr with ho_def
  have hbr : ∃ y₂, ExecWithin w (.branch (.lt rT r16) fnBlk conBlk) y₁ y₂ 61 ∧
      (∀ i : Fin 24, i.val < 16 → y₂.regs i = y₁.regs i) ∧
      y₂.regs rC = o.lit ∧ y₂.regs rG = y.regs rG + (if o.row.isSome then y.regs rP else 0) ∧
      (∀ c < 3, y₂.mem (R + c) = rowField o.row c) ∧
      ∀ a, (a < R ∨ R + 3 ≤ a) → y₂.mem a = y.mem a := by
    by_cases ht : tr.tag < 16
    · obtain ⟨ha₀, ha₁⟩ := hok.2.1 ht
      have hlook (x) (hx : n ≤ x) (hxj : x < n + j) :
          y.mem (x - n + y.regs rLit) = L.getD (x - n) 0 := hL _ (by omega)
      have hwl (x) (hx : x < n + j) : wireLit n L x + 1 ≤ W := by
        unfold wireLit
        split_ifs <;> first | omega | exact hLb _ (by omega)
      wram_exec * [ht, fnBlk]
      wram_call (exec_litX0 (L := L) (W := W))
        with z₁ ⟨m₁, f₁, v₁⟩
      case hm =>
        wram_simp *
        exact (hlook tr.left · ha₀)
      wram_call (exec_litX1 (L := L) (W := W))
        with z₂ ⟨m₂, f₂, v₂⟩
      case hm =>
        wram_simp *
        exact (hlook tr.right · ha₁)
      wram_call (exec_absorbBlk (w := w)) [ht] with z₃ ⟨m₃, f₃, v₃⟩
      have hclass : classify (z₃.regs rN) (z₃.regs rI) (z₃.regs rT)
          (z₃.regs rX0) (z₃.regs rX1) = o := by
        wram_simp * [ho_def, lineOut, ht, hn_def, hj_def]
      have hR₃ : z₃.regs rRow + 3 * (z₃.regs rN + z₃.regs rI) = R := by
        wram_simp * [hR_def, hn_def, hj_def]
      have hm₃ : z₃.mem = y.mem := m₃.trans (m₂.trans (m₁.trans hm₁))
      have hz₃ (c) (hc : c < 3) :
          z₃.mem (z₃.regs rRow + 3 * (z₃.regs rN + z₃.regs rI) + c) = 0 := by
        rw [hR₃, hm₃]; exact hz c hc
      wram_call (exec_classBlk (W := W))
          [absorbNeg_lt ht (wireLit n L tr.left) (wireLit n L tr.right),
            hwl _ ha₀, hwl _ ha₁, hz₃]
        with z₄ ⟨f₄, v₄, vG₄, vR₄, vF₄⟩
      rw [hclass] at v₄ vG₄ vR₄
      refine ⟨by omega, fun i hi => ?_, v₄, ?_, ?_, ?_⟩
      · wram_simp (disch := refine ne_of_lt_val hi ?_; decide) [f₄, f₃, f₂, f₁]
      · rw [vG₄, show z₃.regs rG = y.regs rG by regs_frame,
          show z₃.regs rP = y.regs rP by regs_frame]
      · simpa only [hR₃] using vR₄
      · simpa only [hR₃, hm₃] using vF₄
    · have ho : o = ⟨(tr.tag - 16) + (tr.tag - 16), none⟩ := by
        simp only [ho_def, lineOut, ht, ↓reduceIte]
      have := hok.1
      wram_exec * [ht, conBlk]
      refine ⟨fun i hi => ?_, by wram_simp [ho], ?_, fun c hc => ?_, by mem_frame⟩
      · have : i ≠ rC := ne_of_lt_val hi
        regs_frame
      · wram_simp * [ho, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
      · wram_simp * [ho, hz c hc, rowField]
  refine WP.exists_execWithin ?_
  unfold lineBody
  wram_call he₁ with y₁' rfl
  wram_call hbr with y₂ ⟨f₂, vC₂, vG₂, vR₂, vF₂⟩
  wram_exec * [storeBlk]
  refine ⟨fun i hi => ?_, by wram_simp *, by wram_simp * [hj_def], by wram_simp *, by regs_frame,
    by wram_simp, fun c hc => ?_, fun a ha hR => ?_⟩
  · wram_simp (disch := refine ne_of_lt_val hi ?_; decide)
      [f₂ i (by omega), r₁ i (by omega) (ne_of_lt_val hi)]
  · wram_simp [vR₂ c hc]
  · wram_simp [ha, vF₂ a hR]

/-- One `phi` row `2 ^ i` per parameter. -/
private def phiBody : Code .standard 24 := ram[
  rA ← rPhi + rI; *rA ← rP; rP ← rP + rP; rI ← rI + rOne ]

/-- Read `n` and `s`, set the constants and the base addresses of the layout. -/
private def setup : Code .standard 24 := ram[
  rT ← #1; rN ← *rT; rT ← #2; rS ← *rT;
  rOne ← #1; rZero ← #0; rTwo ← #2; rThree ← #3; rFour ← #4; rFive ← #5; r16 ← #16;
  rBase ← rS * rThree; rBase ← rBase + rFour; rRow ← rBase + rFive;
  rU ← rN + rS; rV ← rU * rThree; rPhi ← rRow + rV;
  rV ← rN * rFive; rPhi ← rPhi + rV; rW ← #7; rV ← rS * rW; rPhi ← rPhi + rV;
  rLit ← rPhi + rN; rLit ← rLit + rU; rLit ← rLit + rU;
  rP ← #1; rG ← #0; rI ← #0 ]

/-- Store the parameter mask `2 ^ n - 1` and start the line loop. -/
private def mid : Code .standard 24 := ram[
  rV ← rP - rOne; *rBase ← rV; rI ← #0; rA ← #3 ]

/-- Read the output wire. -/
private def final₁ : Code .standard 24 := ram[ rX0 ← *rA ]

/-- Store the output literal and the gate mask. -/
private def final₂ : Code .standard 24 := ram[
  rV ← rBase + rThree; *rV ← rX0; rV ← rBase + rTwo; *rV ← rG ]

end Program

open Cslib.WordRAM

/-- The fixed standard-basis program that decodes the input circuit and builds the packed initial
state `initialPacked C` at the addresses of `layout C`. -/
def initCode : Code .standard 24 :=
  .seq setup (.seq (.loop (.lt rI rN) phiBody) (.seq mid (.seq (.loop (.lt rI rS) lineBody)
    (.seq final₁ (.seq litX0 final₂)))))

/-- The instruction bound of `initCode`: `6 n + 73 s + 50` for `s = C.size` lines. -/
@[expose] def initTime (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  6 * n + 73 * C.size + 50

/-- The gate mask after `k` lines. -/
private def gmask (C : Circuit (fullSignature 2 Bool) n 1) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, if ((outs C).getD j ⟨0, none⟩).row.isSome then 2 ^ (n + j) else 0

private theorem gmask_add (C : Circuit (fullSignature 2 Bool) n 1) (k : ℕ) :
    gmask C k + 2 ^ n ≤ 2 ^ (n + k) := by
  induction k with
  | zero => simp [gmask]
  | succ k ih =>
    rw [gmask, Finset.sum_range_succ, ← gmask, ← Nat.add_assoc, pow_succ]
    split_ifs <;> omega

private theorem getD_take_outs (C : Circuit (fullSignature 2 Bool) n 1) {k j : ℕ} (hj : j < k) :
    (((outs C).take k).map DecodedLine.lit).getD j 0 = ((outs C).getD j ⟨0, none⟩).lit := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_take_of_lt hj]
  cases (outs C)[j]? <;> rfl

private theorem rowField_getD (o : Option GateRow) :
    rowField o 0 = (o.getD ⟨0, 0, 0⟩).tt ∧ rowField o 1 = (o.getD ⟨0, 0, 0⟩).left ∧
      rowField o 2 = (o.getD ⟨0, 0, 0⟩).right := by
  cases o <;> exact ⟨rfl, rfl, rfl⟩

/-- **Charged decoding and initial state.** At every admitted width, `initCode` runs from the
input `encode C` in at most `initTime C = 6 n + 73 C.size + 50` instructions (in the library's
Word-RAM cost model, every load, store, arithmetic and bitwise operation, branch and loop test
counted) and leaves the packed initial state `initialPacked C` at the addresses of `layout C`.
Every cell outside the workspace `[(layout C).base, workEnd C)`, the input included, ends with its
initial value. -/
theorem exec_initCode (C : Circuit (fullSignature 2 Bool) n 1) {w : ℕ} (hw : FitsWidth C w) :
    ∃ y, ExecWithin w initCode (.init (encode C)) y (initTime C) ∧
      Stored (layout C) (initialPacked C) y.mem ∧
      ∀ a, (a < (layout C).base ∨ workEnd C ≤ a) →
        y.mem a = (Data.init (encode C) : Data 24).mem a := by
  have hWE : workEnd C < 2 ^ w := fits_workEnd C hw
  obtain ⟨hwN, hw7⟩ := hw
  have hw5 : 5 ≤ w := by omega
  let m₀ := (Data.init (encode C) : Data 24).mem
  obtain ⟨hi1, hi2, hi0⟩ := init_encode_header (r := 24) C
  obtain ⟨hitr, hiout⟩ := init_encode_lines (r := 24) C
  obtain ⟨htl, hok⟩ := progWords_ok C.program
  set s := C.size with hs
  change n + s + 2 ≤ w at hwN
  set base := 4 + 3 * s with hbase
  set row := base + 5 with hrow
  set phi := row + 3 * (n + s) + (5 * n + 7 * s) with hphi
  set top := phi + n + 2 * (n + s) with htop
  let W := 2 ^ w - 1
  have hW : Fits w W := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  have hWt : top + s ≤ W := by rw [workEnd_eq] at hWE; dsimp only [W]; omega
  have hpw (k) (hk : k ≤ n + s) : 2 ^ k + 2 ^ k ≤ W := by
    have hpow := Nat.pow_le_pow_right (n := 2) two_pos (show k + 2 ≤ w by omega)
    rw [pow_succ, pow_succ] at hpow
    dsimp only [W]; omega
  -- setup
  obtain ⟨y₀, he₀, hm₀, eN, eS, eOne, eZero, eTwo, eThree, eFour, eFive, e16, eRow, eLit, ePhi,
      eBase, eP₀, eG₀, eI₀⟩ : ∃ y₀, ExecWithin w setup (.init (encode C)) y₀ 28 ∧ y₀.mem = m₀ ∧
      y₀.regs rN = n ∧ y₀.regs rS = s ∧ y₀.regs rOne = 1 ∧ y₀.regs rZero = 0 ∧
      y₀.regs rTwo = 2 ∧ y₀.regs rThree = 3 ∧ y₀.regs rFour = 4 ∧ y₀.regs rFive = 5 ∧
      y₀.regs r16 = 16 ∧ y₀.regs rRow = row ∧ y₀.regs rLit = top ∧ y₀.regs rPhi = phi ∧
      y₀.regs rBase = base ∧ y₀.regs rP = 1 ∧ y₀.regs rG = 0 ∧ y₀.regs rI = 0 := by
    wram_exec * [setup, hi1, hi2]
    refine ⟨rfl, ?_⟩
    repeat' apply And.intro
    all_goals wram_simp
    all_goals omega
  -- the `phi` rows, parameter mask, line loop, and output literal
  let P₁ (i : ℕ) (y : Data 24) : Prop :=
    y.regs rP = 2 ^ i ∧ (∀ k < i, y.mem (phi + k) = 2 ^ k) ∧
      ∀ a, ¬(phi ≤ a ∧ a < phi + i) → y.mem a = m₀ a
  let Q (m₂ : ℕ → ℕ) (k : ℕ) (y : Data 24) : Prop :=
    y.regs rA = 3 + 3 * k ∧ y.regs rP = 2 ^ (n + k) ∧ y.regs rG = gmask C k ∧
      (∀ j < k, y.mem (top + j) = ((outs C).getD j ⟨0, none⟩).lit) ∧
      (∀ j < k, ∀ c < 3, y.mem (row + 3 * (n + j) + c) =
        rowField ((outs C).getD j ⟨0, none⟩).row c) ∧
      ∀ a, ¬(top ≤ a ∧ a < top + k) → ¬(row + 3 * n ≤ a ∧ a < row + 3 * (n + k)) →
        y.mem a = m₂ a
  refine WP.exists_execWithin ?_
  unfold initCode initTime
  wram_call he₀ with _ rfl
  wram_loop_count P₁ limit n cost 4 [eI₀, eP₀]
  · exact ⟨rfl, fun a _ => congrFun hm₀ a⟩
  · intro k hlt _ mem hk_eq ⟨hp, hm, hf⟩
    have := hpw k (by omega)
    wram_exec * [phiBody, ePhi, eOne, hk_eq, hp]
    refine ⟨by wram_simp, by wram_simp; rw [pow_succ]; ring, fun j hj => ?_, fun a ha => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · wram_simp [hm j hj]
      · wram_simp
    · wram_simp [hf a (by omega)]
  · intro v₁ m₁ hI₁ ⟨hP₁, hphi₁, hf₁⟩
    have := hpw n (by omega)
    wram_exec * [mid, hP₁]
    set m₂ : ℕ → ℕ := Function.update m₁ base (2 ^ n - 1)
    have hm₁in : ∀ a, a < base → m₂ a = m₀ a := fun a ha => by
      update_simp [m₂] using hf₁ a (by omega)
    have hm₁z : ∀ a, base < a → a < phi → m₂ a = 0 := fun a h1 h2 => by
      update_simp [m₂]
      rw [hf₁ a (by omega)]
      exact hi0 a (by omega)
    wram_loop_count (Q m₂) limit s cost 71 [Q, eS]
    · exact ⟨by wram_simp [hP₁], by wram_simp [eG₀]; rfl,
        fun _ _ _ => by simp only [m₂, Data.set_mem, Data.write_mem, Data.havoc_mem]⟩
    · intro k hks v mem hk ⟨hA, hp, hg, hlit, hrw, hf⟩
      have hin : ∀ a, a < base → mem a = m₀ a := fun a ha => by
        rw [hf a (by omega) (by omega), hm₁in a ha]
      have hgm := gmask_add C k
      have hpk := hpw (n + k) (by omega)
      obtain ⟨t₀, t₁, t₂⟩ := hitr k hks
      have hzero (c) (hc : c < 3) : mem (row + 3 * (n + k) + c) = 0 := by
        rw [hf _ (by omega) (by omega), hm₁z _ (by omega) (by omega)]
      wram_call (exec_lineBody (L := ((outs C).take k).map DecodedLine.lit)
          (tr := (progWords C.program).getD k ⟨0, 0, 0⟩) (W := W))
        [eN, eRow, eLit, hk, hA, hp, hg,
          show mem (3 + 3 * k) = _ from (hin _ (by omega)).trans t₀,
          show mem (3 + 3 * k + 1) = _ from (hin _ (by omega)).trans t₁,
          show mem (3 + 3 * k + 1 + 1) = _ from
            (hin _ (by omega)).trans (by simpa only [Nat.add_assoc] using t₂),
          hok k hks, hzero] with z ⟨rz, Az, Iz, Pz, Gz, litz, rowz, fz⟩
      case hL =>
        intro j hj
        wram_simp [eLit, hk] at hj ⊢
        rw [Nat.add_comm, hlit j hj, getD_take_outs C hj]
      case hLb =>
        intro j hj
        wram_simp [hk] at hj ⊢
        rw [getD_take_outs C hj]
        have : ((outs C).getD j ⟨0, none⟩).lit < 2 * (n + s) + 4 := code_lt C (by omega)
        omega
      have hlo : lineOut n k (((outs C).take k).map DecodedLine.lit)
          ((progWords C.program).getD k ⟨0, 0, 0⟩) = (outs C).getD k ⟨0, none⟩ :=
        (getD_decodeLines _ (by rw [htl]; exact hks)).symm
      wram_simp [eN, eRow, eLit, hk, hlo] at Iz Gz litz rowz fz
      refine ⟨le_rfl, Iz, by wram_simp [Az, hA]; ring,
        by wram_simp [Pz, hp, ← Nat.add_assoc, pow_succ]; ring,
        by wram_simp [Gz, hg, hp, gmask, Finset.sum_range_succ], fun j hj => ?_,
        fun j hj c hc => ?_, fun a ha1 ha2 => (fz a (by omega) (by omega)).trans
          (hf a (by omega) (by omega))⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact (fz _ (by omega) (by omega)).trans (hlit j hj)
        · exact litz
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact (fz _ (by omega) (by omega)).trans (hrw j hj c hc)
        · exact rowz c hc
    · intro v₃ m₃ hI₃ ⟨hA₃, hP₃, hG₃, hlit₃, hrow₃, hf₃⟩
      have hin₃ : ∀ a, a < base → m₃ a = m₀ a := fun a ha => by
        rw [hf₃ a (by omega) (by omega), hm₁in a ha]
      have hwo := Wire.toNat_lt (C.outputs 0)
      have hlookup (hge : n ≤ (C.outputs 0).toNat) :
          m₃ ((C.outputs 0).toNat - n + top) =
            ((outs C).map DecodedLine.lit).getD ((C.outputs 0).toNat - n) 0 := by
        rw [Nat.add_comm, hlit₃ _ (by omega)]
        exact (List.getD_map (l := outs C) (d := ⟨0, none⟩) DecodedLine.lit).symm
      wram_exec * [final₁, hA₃, (hin₃ _ (show 3 + 3 * s < base by omega)).trans hiout]
      wram_call (exec_litX0 (L := (outs C).map DecodedLine.lit) (W := W))
        with y₅ ⟨hm₅, hr₅, hX₅⟩
      · have hout : y₅.regs rX0 = litCode (initialState C).out := by wram_simp * [hX₅, out_eq]
        wram_exec * [final₂, hout]
        have hb : (layout C).base = base := rfl
        have hrest₀ : m₃ base = 2 ^ n - 1 := by
          rw [hf₃ base (by omega) (by omega)]
          update_simp [m₂]
        have hrestz : ∀ a, base < a → a < phi → ¬(row + 3 * n ≤ a ∧ a < row + 3 * (n + s)) →
            m₃ a = 0 := fun a h1 h2 h3 => by
          rw [hf₃ a (by omega) h3, hm₁z _ h1 h2]
        constructor
        · refine Stored.of_words ?_ ?_ ?_ ?_ ?_ (fun J hJ => ?_) (fun e he => ?_) (fun i hi => ?_)
            (fun k hk => absurd hk (by simp [initialPacked]))
          · wram_simp [hb, hm₅, hrest₀, initialPacked, maskOf_range]
          · wram_simp [hb, hm₅, initialPacked, hrestz (base + 1) (by omega) (by omega) (by omega)]
          · wram_simp [hb, initialPacked, maskOf_gates]
            rfl
          · wram_simp [hb, initialPacked]
          · wram_simp [hb, hm₅, initialPacked, List.length_nil,
              hrestz (base + 4) (by omega) (by omega) (by omega)]
          · have hJN : J < n + s := by simpa [initialPacked, nameBound] using hJ
            have hrowJ : (initialPacked C).gateRows.getD J ⟨0, 0, 0⟩ =
                if J ∈ (initialState C).gates then rowOf ((initialState C).gate J)
                else ⟨0, 0, 0⟩ := by
              rw [List.getD_eq_getElem _ _ hJ]
              simp [initialPacked]
            have hcell (c) :
                ((y₅.set rV (base + 3) |>.write (base + 3) (litCode (initialState C).out) |>.set rV
                  (base + 2) |>.write (base + 2) (gmask C s)).mem ((layout C).rowAddr J c)) =
                m₃ (row + 3 * J + c) := by
              have haddr : (layout C).rowAddr J c = row + 3 * J + c := by
                simp only [Layout.rowAddr, layout]; omega
              rw [haddr]
              wram_simp [hm₅]
            simp only [hcell, hrowJ]
            rcases Nat.lt_or_ge J n with hJn | hJn
            · have hJg : J ∉ (initialState C).gates := fun h => by
                have := mem_gates_ofCircuitBinary h; omega
              simp only [hJg, ↓reduceIte]
              exact ⟨hrestz _ (by omega) (by omega) (by omega), hrestz _ (by omega) (by omega)
                (by omega), hrestz _ (by omega) (by omega) (by omega)⟩
            · obtain ⟨j, rfl⟩ : ∃ j, J = n + j := ⟨J - n, by omega⟩
              have hj : j < s := by omega
              obtain ⟨h0, h1, h2⟩ := rowField_getD ((outs C).getD j ⟨0, none⟩).row
              rw [hrow₃ j hj 0 (by decide), hrow₃ j hj 1 (by decide), hrow₃ j hj 2 (by decide),
                h0, h1, h2, getD_outs C hj]
              split_ifs <;> exact ⟨rfl, rfl, rfl⟩
          · have heE : e < 5 * n + 7 * s := by simpa [initialPacked, eqnBound] using he
            have : (layout C).eqnAddr e = row + 3 * (n + s) + e := by
              simp only [Layout.eqnAddr, layout, nameBound]; omega
            rw [this]
            wram_simp [hm₅, hrestz (row + 3 * (n + s) + e) (by omega) (by omega) (by omega)]
            simp [initialPacked]
          · have hin : i < n := by simpa [initialPacked] using hi
            have : (layout C).phiAddr i = phi + i := by
              simp only [Layout.phiAddr, layout, nameBound, eqnBound]; omega
            rw [this, List.getD_eq_getElem _ _ hi]
            wram_simp [hm₅, hf₃ (phi + i) (by omega) (by omega)]
            update_simp [m₂]
            simp [hphi₁ i hin, initialPacked]
        · intro a ha
          have he : workEnd C = top + s := by rw [workEnd_eq]; omega
          rw [hb, he] at ha
          wram_simp [hm₅, hf₃ a (by omega) (by omega)]
          update_simp [m₂] using hf₁ a (by omega)
      · wram_simp *
        exact hlookup

end Cslib.Algorithms.WordRAM.Refuter4n
