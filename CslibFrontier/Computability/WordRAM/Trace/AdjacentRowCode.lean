/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EqualityCode
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit
import CslibFrontier.Computability.Circuit.Boolean.CodeTemplate
-- The gate numbering proof unfolds the private pin arithmetic of the row formula.
import all CslibFrontier.Computability.WordRAM.Trace.AdjacentCircuit

/-!
# Exact local gate order for sorted adjacent-row probe predicates

A `Fragment` records the emitted gates and the only output wire. The compiler
`compile` shifts the circuit of a scalar formula past an earlier block of gates.
The plan `row` computes the corresponding list and output by arithmetic on indices.

## Main results

* `shiftCode_eq_compile` identifies the shifted code, including its singleton output list.
* `row_exact` computes the fragment of the adjacent-row predicate at any offset.
* `Probe.adjacentCheck_toCircuit_eq` compiles the full check to a balanced conjunction of the
  row circuits.
-/

public section

namespace Cslib.WordRAM.Probe.AdjacentCode

open Circuits Circuits.Boolean

/-- The Boolean operations and wire references of one straight-line fragment. -/
structure Fragment where
  /-- In-order gate words. -/
  gates : List (Circuits.Boolean.Op × List ℕ)
  /-- The wire designated as the fragment's single result. -/
  output : ℕ

private def codeFragment (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ) : Fragment :=
  ⟨code.1, code.2.getD 0 0⟩

/-- A formula's exact gates and output in the numbering after `offset` earlier gates. -/
def compile {n : ℕ} (f : Formula signature n) (offset : ℕ) : Fragment :=
  codeFragment (Circuit.shiftCode n offset f.toCircuit.code)

private theorem shift_zero (n : ℕ) : Circuit.shiftCodeWire n 0 = id := by
  funext i
  simp [Circuit.shiftCodeWire]

private theorem once {n : ℕ} (f : Formula signature n) :
    f.toCircuit.code.2 = [(f.toCircuit.outputs 0).toNat] := by
  simp [Circuit.code, List.ofFn_succ]

/-- A shifted scalar circuit has the compiled gates and exactly one output wire. -/
theorem shiftCode_eq_compile {n : ℕ} (f : Formula signature n) (off : ℕ) :
    Circuit.shiftCode n off f.toCircuit.code =
      ((compile f off).gates, [(compile f off).output]) := by
  simp [compile, codeFragment, Circuit.shiftCode, once]

/-- Append a gate after the gates of its operand fragments. -/
@[expose] def binary (op : Circuits.Boolean.Op) (frontier : ℕ) (a b : Fragment) : Fragment :=
  ⟨a.gates ++ b.gates ++ [(op, [a.output, b.output])],
    frontier + a.gates.length + b.gates.length⟩

/-- Append a negation after its operand fragment. -/
@[expose] def negate (frontier : ℕ) (a : Fragment) : Fragment :=
  ⟨a.gates ++ [(.not, [a.output])], frontier + a.gates.length⟩

private theorem binary_raw {n : ℕ} (op : Circuits.Boolean.Op)
    (h : signature.Arity op = 2) (a b : Formula signature n) :
    (Formula.gate₂ op h a b).toCircuit.code =
      ((Circuit.appendCode n a.toCircuit.code b.toCircuit.code).1 ++
        [(op, [(a.toCircuit.outputs 0).toNat,
          Circuit.shiftCodeWire n a.toCircuit.code.1.length (b.toCircuit.outputs 0).toNat])],
        [n + a.toCircuit.code.1.length + b.toCircuit.code.1.length]) := by
  cases op
  · simp at h
  · simp at h
  all_goals
    simp [Formula.gate₂, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
      Circuit.code_oneGate, List.ofFn_succ, Circuit.appendCodes, Circuit.appendCode, shift_zero,
      Circuit.compCode, Circuit.compCodeWire, once, List.getD_eq_getElem?_getD, Nat.add_assoc]

private theorem negate_raw {n : ℕ} (f : Formula signature n) :
    f.not.toCircuit.code =
      (f.toCircuit.code.1 ++ [(.not, [(f.toCircuit.outputs 0).toNat])],
        [n + f.toCircuit.code.1.length]) := by
  simp [Formula.not, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
    Circuit.code_oneGate, List.ofFn_succ, Circuit.appendCodes, Circuit.appendCode, shift_zero,
    Circuit.compCode, Circuit.compCodeWire, once, List.getD_eq_getElem?_getD]

/-- The scalar fragment schedule preserves the original left-to-right gate order. -/
private theorem compile_binary {n : ℕ} (op : Circuits.Boolean.Op) (h : signature.Arity op = 2)
    (a b : Formula signature n) (off : ℕ) :
    compile (Formula.gate₂ op h a b) off =
      binary op (n + off) (compile a off) (compile b (off + (compile a off).gates.length)) := by
  have hs (i : ℕ) :
      Circuit.shiftCodeWire n off (Circuit.shiftCodeWire n a.toCircuit.code.1.length i) =
        Circuit.shiftCodeWire n (off + a.toCircuit.code.1.length) i := by
    simp only [Circuit.shiftCodeWire]; split_ifs <;> omega
  have hg (i : ℕ) : Circuit.shiftCodeWire n off (n + i) = n + (off + i) := by
    simp [Circuit.shiftCodeWire, show ¬ n + i < n by omega, Nat.add_assoc, Nat.add_comm i off]
  simp [compile, binary_raw, binary, codeFragment, Circuit.shiftCode, Circuit.appendCode,
    List.map_map, once, Function.comp_def, hs, hg, Nat.add_assoc]

/-- Negation appends one gate after the exact operand fragment. -/
private theorem compile_not {n : ℕ} (f : Formula signature n) (off : ℕ) :
    compile f.not off = negate (n + off) (compile f off) := by
  have hshift (i : ℕ) : ¬ n + i < n := by omega
  simp [compile, negate, negate_raw, Circuit.shiftCode, codeFragment, once,
    Circuit.shiftCodeWire, hshift, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc]

/-- Shift the equality scanner to start at wire `n + off`. -/
private theorem compile_equalBits {n k : ℕ} (a b : Fin k → Fin n) (off : ℕ) :
    compile (Formula.equalBits a b) off =
      ⟨EqualBitsCode.gates (n + off) (fun i => (a i).val) (fun i => (b i).val),
        n + off + 6 * k⟩ := by
  have hg (j : ℕ) : Circuit.shiftCodeWire n off (n + j) = n + off + j := by
    simp [Circuit.shiftCodeWire, show ¬ n + j < n by omega, Nat.add_right_comm]
  have hf (f : Fin k → Fin n) (i : Fin k) :
      Circuit.shiftCodeWire n off (f i).val = (f i).val := by
    simp [Circuit.shiftCodeWire, (f i).isLt]
  have hgate := EqualBitsCode.map_gates (fun i => (a i).val) (fun i => (b i).val)
    (Circuit.shiftCodeWire n off) fun j _ => hg j
  have ha : (Circuit.shiftCodeWire n off ∘ fun i => (a i).val) = (fun i => (a i).val) :=
    funext (hf a)
  have hb : (Circuit.shiftCodeWire n off ∘ fun i => (b i).val) = (fun i => (b i).val) :=
    funext (hf b)
  rw [ha, hb] at hgate
  simp [compile, codeFragment, Circuit.shiftCode, Formula.code_toCircuit_equalBits, hg, hgate]

/-- A scalar schedule parameterized by its first available gate wire. -/
abbrev Plan := ℕ → Fragment

/-- Designate one input number without producing any gates. -/
@[expose] def input (i : ℕ) : Plan := fun _ => ⟨[], i⟩

/-- Compare two intervals of input bits, in order. -/
@[expose] def compare (k left right : ℕ) : Plan := fun frontier =>
  ⟨EqualBitsCode.gates frontier (fun i : Fin k => left + i.val) (fun i => right + i.val),
    frontier + 6 * k⟩

/-- Emit two fragments consecutively and combine their designated outputs. -/
@[expose] def join (op : Circuits.Boolean.Op) (a b : Plan) : Plan := fun frontier =>
  let A := a frontier
  binary op frontier A (b (frontier + A.gates.length))

/-- Emit a negation of the preceding fragment. -/
@[expose] def neg (a : Plan) : Plan := fun frontier => negate frontier (a frontier)

/-- Per-row gate schedule for the original adjacent-row predicate. -/
@[expose] def row (a w i : ℕ) : Plan :=
  let r := (a + (w + w)) + 1
  let here := r * i
  let before := r * (i - 1)
  let tag := input here
  let first := compare w (here + a + 1) (here + a + w + 1)
  if i = 0 then join .or tag first
  else
    let same := compare a (before + 1) (here + 1)
    let previous := compare w (here + a + 1) (before + a + 1)
    join .or tag (join .or (join .and same previous) (join .and (neg same) first))

private theorem compile_input {n : ℕ} (i : Fin n) (off : ℕ) :
    compile (.input i) off = input i.val (n + off) := by
  change codeFragment (Circuit.shiftCode n off (Circuit.wiring signature (fun _ : Fin 1 => i)).code)
    = _
  simp [Circuit.code_wiring, List.ofFn_succ, codeFragment, Circuit.shiftCode, input,
    Circuit.shiftCodeWire, i.isLt]

/-- A broadcast source gates an input value by the negation of a tag. Its two gates
occupy wires `n` and `n + 1`, even when the two inputs coincide. -/
theorem notAndInput_code {n : ℕ} (tag value : Fin n) :
    ((Formula.input tag).not.and (Formula.input value)).toCircuit.code =
      ([(.not, [tag.val]), (.and, [n, value.val])], [n + 1]) := by
  have h := shiftCode_eq_compile
    (Formula.gate₂ .and (by decide) (Formula.input tag).not (Formula.input value)) 0
  rw [compile_binary, compile_not, compile_input, compile_input] at h
  simpa [Circuit.shiftCode, shift_zero, binary, negate, input, Formula.and] using h

private theorem bin_plan {n : ℕ} (op : Circuits.Boolean.Op) (h : signature.Arity op = 2)
    {f g : Formula signature n} {a b : Plan}
    (ha : ∀ off, compile f off = a (n + off))
    (hb : ∀ off, compile g off = b (n + off)) (off : ℕ) :
    compile (Formula.gate₂ op h f g) off = join op a b (n + off) := by
  simp only [compile_binary, ha, hb, join, Nat.add_assoc]

private theorem neg_plan {n : ℕ} {f : Formula signature n} {a : Plan}
    (ha : ∀ off, compile f off = a (n + off)) (off : ℕ) :
    compile f.not off = neg a (n + off) := by rw [compile_not, ha, neg]

private theorem compare_plan {n k : ℕ} {a b : Fin k → Fin n} (left right : ℕ)
    (ha : ∀ j, (a j).val = left + j.val) (hb : ∀ j, (b j).val = right + j.val) (off : ℕ) :
    compile (Formula.equalBits a b) off = compare k left right (n + off) := by
  simp only [compile_equalBits, compare, ha, hb]

private theorem tag_val {n : ℕ} (a w : ℕ) (i : Fin n) :
    (rowPin a w i 0).val = width a w * i.val := by
  simp [rowPin, finProdFinEquiv_apply_val]

private theorem addr_val {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin a) :
    (addrPin a w i j).val = width a w * i.val + 1 + j.val := by
  simp [addrPin, rowPin, finProdFinEquiv_apply_val]
  omega

private theorem word_val {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin w) :
    (wordPin a w i j).val = width a w * i.val + a + 1 + j.val := by
  simp [wordPin, rowPin, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]
  omega

private theorem init_val {n : ℕ} (a w : ℕ) (i : Fin n) (j : Fin w) :
    (initPin a w i j).val = width a w * i.val + a + w + 1 + j.val := by
  simp [initPin, rowPin, finProdFinEquiv_apply_val, -Fin.natAdd_eq_addNat]
  omega

/-- The exact numbered gates of an individual sorted probe check. -/
theorem row_exact {n : ℕ} (a w : ℕ) (i : Fin n) (off : ℕ) :
    compile (rowCheck a w i) off = row a w i.val (n * ((a + (w + w)) + 1) + off) := by
  by_cases h : 0 < i.val
  · simp only [rowCheck, dite_eq_left h, row, show i.val ≠ 0 by omega, ite_false]
    have ht (j : ℕ) := (compile_input (rowPin a w i 0) j).trans
      (congrArg (fun t => input t (n * width a w + j)) (tag_val a w i))
    have hs : ∀ j, compile (Formula.equalBits
        (addrPin a w (⟨i.val - 1, by omega⟩ : Fin n)) (addrPin a w i)) j =
      compare a (width a w * (i.val - 1) + 1) (width a w * i.val + 1) (n * width a w + j) :=
      compare_plan _ _ (addr_val a w _) (addr_val a w i)
    have hp : ∀ j, compile (Formula.equalBits (wordPin a w i)
        (wordPin a w (⟨i.val - 1, by omega⟩ : Fin n))) j =
      compare w (width a w * i.val + a + 1) (width a w * (i.val - 1) + a + 1)
        (n * width a w + j) :=
      compare_plan _ _ (word_val a w i) (word_val a w _)
    have hf : ∀ j, compile (Formula.equalBits (wordPin a w i) (initPin a w i)) j =
      compare w (width a w * i.val + a + 1) (width a w * i.val + a + w + 1)
        (n * width a w + j) :=
      compare_plan _ _ (word_val a w i) (init_val a w i)
    exact bin_plan .or rfl ht
      (bin_plan .or rfl (bin_plan .and rfl hs hp) (bin_plan .and rfl (neg_plan hs) hf)) off
  · simp only [rowCheck, row, show i.val = 0 by omega, ite_true,
      Nat.mul_zero, Nat.zero_add]
    have ht (j : ℕ) : compile (.input (rowPin a w i 0)) j = input 0 (n * width a w + j) := by
      rw [compile_input, tag_val, show i.val = 0 by omega, Nat.mul_zero]
    have hf : ∀ j, compile (Formula.equalBits (wordPin a w i) (initPin a w i)) j =
      compare w (a + 1) (a + w + 1) (n * width a w + j) := by
      intro j
      refine compare_plan _ _ (fun k => ?_) (fun k => ?_) j
      · simp [word_val, show i.val = 0 by omega]
      · simp [init_val, show i.val = 0 by omega]
    exact bin_plan .or rfl ht hf off

end Cslib.WordRAM.Probe.AdjacentCode

namespace Cslib.WordRAM.Probe

open Circuits Circuits.Boolean

/-- The adjacency check compiles to a balanced tree of binary AND gates over the row circuits,
with the constant true circuit for zero rows. -/
theorem adjacentCheck_toCircuit_eq (n a w : ℕ) :
    (adjacentCheck n a w).toCircuit =
      Circuit.balanced (Circuit.oneGate (σ := signature) .and id) (Formula.const true).toCircuit
        (List.ofFn fun i : Fin n => (rowCheck a w i).toCircuit) := by
  rw [adjacentCheck, andList_toCircuit_eq, List.map_ofFn]
  rfl

end Cslib.WordRAM.Probe
