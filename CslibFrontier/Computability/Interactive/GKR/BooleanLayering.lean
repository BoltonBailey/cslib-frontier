/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BinaryNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FramePrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.Space

/-!
# Logspace-uniform Boolean circuit layering and arithmetization for GKR

Compiles a De Morgan Boolean circuit `c : Circuit Boolean.signature n 1` of depth at most `D` and
size `s` into a uniform-width `LayeredCircuit` (`LayeredCircuit.ofBooleanCircuit c D k`) of depth
`3 * D + 1` and constant bit-width `k` at every layer (requiring `3 + n + 2 * s ≤ 2 ^ k`), bridging
logspace-uniform Boolean circuit families (`Circuit.IsLogspaceUniform Boolean.encOp`,
`LogspaceUniformDepthClass`, `LogspaceUniformNC`, `LogspaceUniformNCAll`) to the padded
layered-circuit interface expected by
`Cslib.Interactive.GKR.exists_time_uniformVerifier_of_paddedWiring`.

## Construction

Avoiding DAG depth computation in logarithmic space:

1. **Input table (`arithInput`):** reserves slots `0, 1, 2` for the ring constants `0, 1, -1`
   (represented as `0, 1, p - 1` over `ZMod p`), followed by the `n` Boolean inputs
   `w.map Bool.toNat`. Total sparse input length is `n + 3` with binary encoding length at most
   `2 * (encNat p).length + 3 * n + 5`.
2. **Macro-layers:** all `3` constants, `n` inputs, `s` gate wires (at slots `3 + n + j`), and `s`
   scratch slots (at slots `3 + n + s + j`) are maintained at every macro-layer, padded to width
   `2 ^ k`. Each macro-layer uses 3 `add`/`mul` sub-layers to preserve constants and inputs
   (`x + 0`) and evaluate every gate's `Boolean.Op` from the previous macro-layer:
   - `const false ↦ 0 + 0`, `const true ↦ 1 + 0`,
   - `not u ↦ 1 + (-1) * u`,
   - `and u v ↦ u * v`,
   - `or u v ↦ (u + v) + (-1) * (u * v)`.
3. **Final routing layer (`layer = 3 * D`):** places the designated output wire at index `0`
   (`out + 0`) and zeroes all other slots (`0 + 0`). Induction on wire depth proves exact evaluation
   over any commutative ring `R`, and hence over `ZMod p` for every `p ≠ 0` (with `2 ≤ p` separating
   `0` and `1`).
4. **Uniformity:** for any logspace-uniform family `C` (`Circuit.IsLogspaceUniform Boolean.encOp`),
   choosing `paddedWidth cS dS n = max dS 1 * n.size + (4 + 2 * cS).size` yields
   `2 ^ k = O(n + S(n) + 1)`, constant width across all layers, compact `O(n.size)`-space and
   polynomial-time binary-index `depth`/`width` programs, and a `ComputableInLogSpace` Boolean
   wiring recognizer on `encWiringQuery ℕ encUnary encNat`.

## Main definitions

* `Cslib.Interactive.GKR.arithInput`: sparse modular input table
  `[0, 1, p - 1] ++ w.map Bool.toNat`.
* `Cslib.Interactive.GKR.LayeredCircuit.ofBooleanCircuit`: layering and arithmetization compiler.
* `Cslib.Interactive.GKR.paddedWidth`: compact binary-computable power-of-two width exponent.

## Main results

* `Cslib.Interactive.GKR.LayeredCircuit.output_ofBooleanCircuit`: exact evaluation over any
  commutative ring `R`.
* `Cslib.Interactive.GKR.LayeredCircuit.output_ofBooleanCircuit_tableFn`,
  `Cslib.Interactive.GKR.LayeredCircuit.tableFn_one_eq_output_ofBooleanCircuit_iff`: exact modular
  evaluation over `ZMod p` (`[NeZero p]`, and acceptance characterization for `2 ≤ p`).
* `Cslib.Interactive.GKR.exists_computableInLogSpace_wiring_ofBooleanCircuit`:
  `ComputableInLogSpace` wiring recognition on `encWiringQuery ℕ encUnary encNat` from
  `Circuit.IsLogspaceUniform`.
* `Cslib.Interactive.GKR.computableInSpace_paddedWidth`,
  `Cslib.Interactive.GKR.computableInPolyTime_paddedWidth`,
  `Cslib.Interactive.GKR.computableInSpace_ncDepth`,
  `Cslib.Interactive.GKR.computableInPolyTime_ncDepth`: compact binary-index width and `NCⁱ` depth
  computability in `O(n.size)` work space and polynomial time.
* `Cslib.Interactive.GKR.exists_paddedLayeredCircuit_of_isLogspaceUniform`,
  `Cslib.Interactive.GKR.exists_paddedLayeredCircuit_of_mem_LogspaceUniformNC`,
  `Cslib.Interactive.GKR.exists_paddedLayeredCircuit_of_mem_LogspaceUniformNCAll`: end-to-end
  bridges to the padded `LayeredCircuit` interface of `exists_time_uniformVerifier_of_paddedWiring`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Definition 6.14
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.BitString Cslib.Circuits Turing.MultiTapeTM

/-! ### Sparse modular input table and bit-address conversion -/

/-- Sparse input table for evaluating `LayeredCircuit.ofBooleanCircuit` over `ZMod p`:
slots `0`, `1`, `2` hold `0`, `1`, `p - 1` (`-1` in `ZMod p`), followed by the Boolean input bits
as `0`/`1`. Remaining wire slots default to `0` under `tableFn`. -/
@[expose]
def arithInput (p : ℕ) (w : List Bool) : List ℕ :=
  [0, 1, p - 1] ++ w.map Bool.toNat

@[simp]
theorem length_arithInput (p : ℕ) (w : List Bool) : (arithInput p w).length = w.length + 3 := by
  simp [arithInput]

/-- Encoded length of `arithInput p w` is `O(w.length + log p)`. -/
theorem length_encNatList_arithInput_le (p : ℕ) (w : List Bool) :
    (encNatList (arithInput p w)).length ≤ 2 * (encNat p).length + 3 * w.length + 5 := by
  have hmap : (encNatList (w.map Bool.toNat)).length ≤ 3 * w.length := by
    simpa [encNatList, Nat.mul_comm] using length_encList_le encNat (w.map Bool.toNat) (b := 1)
      fun v hv => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
        cases b <;> decide
  have hp : (encNat (p - 1)).length ≤ (encNat p).length := length_encNat_mono (Nat.sub_le p 1)
  have h0 : (encNat 0).length = 0 := rfl
  have h1 : (encNat 1).length = 1 := rfl
  enc_len [arithInput, encNatList, List.cons_append, List.nil_append] at hmap ⊢

/-- Big-endian bit vector of width `k` for a natural wire index `m`. -/
private def natToBits (k m : ℕ) : Fin k → Bool :=
  fun i => (binaryWord k m).getD i.val false

private theorem listOfFn_natToBits {k m : ℕ} (hm : m < 2 ^ k) :
    List.ofFn (natToBits k m) = binaryWord k m := by
  refine List.ext_getElem (by simp [length_binaryWord hm]) fun i _ hi' => ?_
  simp [natToBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

private theorem binaryValue_natToBits {k m : ℕ} (hm : m < 2 ^ k) :
    binaryValue (List.ofFn (natToBits k m)) = m := by
  rw [listOfFn_natToBits hm, binaryValue_binaryWord]

private theorem natToBits_eq_iff {k m : ℕ} (hm : m < 2 ^ k) (a : Fin k → Bool) :
    natToBits k m = a ↔ binaryValue (List.ofFn a) = m := by
  rw [← List.ofFn_injective.eq_iff, listOfFn_natToBits hm]
  exact ⟨fun h => h ▸ binaryValue_binaryWord k m, fun h =>
    binaryValue_injective_of_length_eq (by simp [length_binaryWord hm])
      ((binaryValue_binaryWord k m).trans h.symm)⟩

/-! ### Layering and arithmetization compiler -/

/-- Decoded gate kind and numeric left/right in-neighbour slot indices for one gate in a layered
circuit. -/
private structure GateWiring where
  gate : Gate
  left : ℕ
  right : ℕ

/-- Main-gate wiring specification for slot `idx` (`3 + n ≤ idx < 3 + n + s`) at sub-layer
`layer % 3`, given the decoded Boolean gate `(op, args)`. -/
private def mainGateWiring (n s layer idx : ℕ) (op : Boolean.Op) (args : List ℕ) : GateWiring :=
  let u := 3 + args.headD 0
  let v := 3 + args.getD 1 0
  match layer % 3 with
  | 0 =>
    match op with
    | .const false => ⟨.add, 0, 0⟩
    | .const true => ⟨.add, 1, 0⟩
    | .not => ⟨.mul, 2, u⟩
    | .and => ⟨.mul, u, v⟩
    | .or => ⟨.add, u, v⟩
  | 1 =>
    match op with
    | .not => ⟨.add, 1, idx⟩
    | _ => ⟨.add, idx, 0⟩
  | _ =>
    match op with
    | .or => ⟨.add, idx, 3 + n + s + (idx - (3 + n))⟩
    | _ => ⟨.add, idx, 0⟩

/-- Scratch-slot wiring specification for slot `idx` (`3 + n + s ≤ idx < 3 + n + 2 * s`) at
sub-layer `layer % 3`, given the decoded Boolean gate `(op, args)`. -/
private def scratchGateWiring (layer idx : ℕ) (op : Boolean.Op) (args : List ℕ) : GateWiring :=
  let u := 3 + args.headD 0
  let v := 3 + args.getD 1 0
  match layer % 3 with
  | 0 =>
    match op with
    | .or => ⟨.mul, u, v⟩
    | _ => ⟨.add, 0, 0⟩
  | 1 =>
    match op with
    | .or => ⟨.mul, 2, idx⟩
    | _ => ⟨.add, 0, 0⟩
  | _ => ⟨.add, 0, 0⟩

/-- Wiring of gate slot `idx` at layer `layer` (transitioning from `layer` to `layer + 1`) for a
De Morgan circuit with `n` inputs, serialized code `code`, and `D` macro-layers. -/
private def wiringSpec (n : ℕ) (code : List (Boolean.Op × List ℕ) × List ℕ) (D : ℕ)
    (layer idx : ℕ) : GateWiring :=
  let (gates, outputs) := code
  let s := gates.length
  if layer = 3 * D then
    if idx = 0 then ⟨.add, 3 + outputs.headD 0, 0⟩ else ⟨.add, 0, 0⟩
  else if idx < 3 + n then
    ⟨.add, idx, 0⟩
  else if idx < 3 + n + s then
    let (op, args) := gates.getD (idx - (3 + n)) (.const false, [])
    mainGateWiring n s layer idx op args
  else if idx < 3 + n + 2 * s then
    let (op, args) := gates.getD (idx - (3 + n + s)) (.const false, [])
    scratchGateWiring layer idx op args
  else
    ⟨.add, 0, 0⟩

namespace LayeredCircuit

/-- Compile a single-output De Morgan Boolean circuit `c` into a uniform-width layered arithmetic
circuit of depth `3 * D + 1` and constant bit-width `k` at every layer. When `c.depth ≤ D` and
`3 + n + 2 * c.size ≤ 2 ^ k`, evaluating on `arithInput p (List.ofFn x)` produces
`((c.eval Boolean.interpretation x 0).toNat : ZMod p)` at output index `0` and `0` elsewhere
(`output_ofBooleanCircuit_tableFn`). -/
def ofBooleanCircuit {n : ℕ} (c : Circuit Boolean.signature n 1) (D k : ℕ) : LayeredCircuit where
  depth := 3 * D + 1
  width := fun _ => k
  gate i a := (wiringSpec n c.code D i (binaryValue (List.ofFn a))).gate
  left i a := natToBits k (wiringSpec n c.code D i (binaryValue (List.ofFn a))).left
  right i a := natToBits k (wiringSpec n c.code D i (binaryValue (List.ofFn a))).right

@[simp]
theorem ofBooleanCircuit_depth {n : ℕ} (c : Circuit Boolean.signature n 1) (D k : ℕ) :
    (ofBooleanCircuit c D k).depth = 3 * D + 1 := by rfl

@[simp]
theorem ofBooleanCircuit_width {n : ℕ} (c : Circuit Boolean.signature n 1) (D k i : ℕ) :
    (ofBooleanCircuit c D k).width i = k := by rfl

/-! ### Wire-slot bounds and exact evaluation over any commutative ring -/

private theorem headD_eq_getD_zero {α : Type*} (l : List α) (d : α) :
    l.headD d = l.getD 0 d := by
  cases l <;> rfl

private theorem code_arg_lt {n : ℕ} (c : Circuit Boolean.signature n 1) (j : Fin c.size) (r : ℕ) :
    (c.code.1.getD j.val (.const false, [])).2.getD r 0 < n + c.size := by
  rw [Circuit.code, Program.getD_code c.program j _, List.getD_eq_getElem?_getD]
  cases h : (c.program.lines j).code.2[r]? with
  | none => exact Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) (Nat.le_add_left _ _)
  | some w =>
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp (List.mem_of_getElem? h)
    exact Wire.toNat_lt _

private theorem wiringSpec_lt {n : ℕ} (c : Circuit Boolean.signature n 1) (D layer idx : ℕ) :
    (wiringSpec n c.code D layer idx).left < 3 + n + 2 * c.size ∧
      (wiringSpec n c.code D layer idx).right < 3 + n + 2 * c.size := by
  have hout : c.code.2.headD 0 < n + c.size := by
    simpa [Circuit.code] using Wire.toNat_lt (c.outputs 0)
  have hrem : layer % 3 = 0 ∨ layer % 3 = 1 ∨ layer % 3 = 2 := by omega
  have harg (m : ℕ) (hm : m < c.size) :
      (c.code.1.getD m (.const false, [])).2.headD 0 < n + c.size ∧
        (c.code.1.getD m (.const false, [])).2.getD 1 0 < n + c.size :=
    ⟨by simpa only [headD_eq_getD_zero] using code_arg_lt c ⟨m, hm⟩ 0, code_arg_lt c ⟨m, hm⟩ 1⟩
  simp only [wiringSpec, Circuit.length_code_fst c]
  split_ifs with hL h0 hIn hMain hScr <;> try dsimp only
  all_goals try exact ⟨by omega, by omega⟩
  · obtain ⟨hu, hv⟩ := harg (idx - (3 + n)) (by omega)
    rcases hrem with hr | hr | hr <;>
      rcases (c.code.1.getD (idx - (3 + n)) (.const false, [])).1 with ⟨_ | _⟩ | _ | _ | _ <;>
      simp only [mainGateWiring, hr] <;> exact ⟨by omega, by omega⟩
  · obtain ⟨hu, hv⟩ := harg (idx - (3 + n + c.size)) (by omega)
    rcases hrem with hr | hr | hr <;>
      rcases (c.code.1.getD (idx - (3 + n + c.size)) (.const false, [])).1 with
        ⟨_ | _⟩ | _ | _ | _ <;>
      simp only [scratchGateWiring, hr] <;> exact ⟨by omega, by omega⟩

private theorem step_ofBooleanCircuit_natToBits {R : Type*} [CommRing R] {n : ℕ}
    (c : Circuit Boolean.signature n 1) (D : ℕ) {k : ℕ}
    (i : ℕ) (W : (Fin k → Bool) → R) {idx : ℕ} (hidx : idx < 2 ^ k) :
    (ofBooleanCircuit c D k).step i W (natToBits k idx) =
      let sp := wiringSpec n c.code D i idx
      match sp.gate with
      | .add => W (natToBits k sp.left) + W (natToBits k sp.right)
      | .mul => W (natToBits k sp.left) * W (natToBits k sp.right) := by
  dsimp only [step, ofBooleanCircuit]
  rw [binaryValue_natToBits hidx]
  rfl

private theorem preserve_low_slots {R : Type*} [CommRing R] {n : ℕ}
    (c : Circuit Boolean.signature n 1) {D k : ℕ} (hk : 3 + n + 2 * c.size ≤ 2 ^ k)
    (W : (Fin k → Bool) → R) (h0 : W (natToBits k 0) = 0) {layer : ℕ} (hl : layer ≠ 3 * D)
    {idx : ℕ} (hidx : idx < 3 + n) :
    (ofBooleanCircuit c D k).step layer W (natToBits k idx) = W (natToBits k idx) := by
  rw [step_ofBooleanCircuit_natToBits c D layer W (by omega)]
  simp [wiringSpec, hl, hidx, h0]

private theorem preserve_low_slots_macro {R : Type*} [CommRing R] {n : ℕ}
    (c : Circuit Boolean.signature n 1) {D k m : ℕ} (hk : 3 + n + 2 * c.size ≤ 2 ^ k)
    (hm : m < D) (W : (Fin k → Bool) → R) (h0 : W (natToBits k 0) = 0) :
    let L := ofBooleanCircuit c D k
    let W1 := L.step (3 * m) W
    let W2 := L.step (3 * m + 1) W1
    let W3 := L.step (3 * m + 2) W2
    (∀ idx < 3 + n, W1 (natToBits k idx) = W (natToBits k idx)) ∧
    (∀ idx < 3 + n, W2 (natToBits k idx) = W (natToBits k idx)) ∧
    (∀ idx < 3 + n, W3 (natToBits k idx) = W (natToBits k idx)) := by
  have h1 (i : ℕ) (h : i < 3 + n) := preserve_low_slots c hk W h0 (by omega : 3 * m ≠ 3 * D) h
  have h2 (i : ℕ) (h : i < 3 + n) :=
    (preserve_low_slots c hk _ ((h1 0 (by omega)).trans h0) (by omega : 3 * m + 1 ≠ 3 * D) h).trans
      (h1 i h)
  exact ⟨h1, h2, fun i h =>
    (preserve_low_slots c hk _ ((h2 0 (by omega)).trans h0) (by omega) h).trans (h2 i h)⟩

private theorem wiringSpec_gate {n : ℕ} (c : Circuit Boolean.signature n 1) {D layer : ℕ}
    (hl : layer ≠ 3 * D) (j : Fin c.size) :
    wiringSpec n c.code D layer (3 + n + j.val) =
      mainGateWiring n c.size layer (3 + n + j.val)
        (c.program.lines j).op (c.program.lines j).code.2 ∧
    wiringSpec n c.code D layer (3 + n + c.size + j.val) =
      scratchGateWiring layer (3 + n + c.size + j.val)
        (c.program.lines j).op (c.program.lines j).code.2 := by
  have hcode : c.code.1.getD j.val (.const false, []) = (c.program.lines j).code :=
    Program.getD_code c.program j _
  refine ⟨?_, ?_⟩ <;> simp only [wiringSpec, Circuit.length_code_fst c, hl, ↓reduceIte,
    Nat.add_sub_cancel_left, hcode, Line.code_fst] <;> split_ifs <;> first | rfl | omega

private theorem macro_step_gate {R : Type*} [CommRing R] {n : ℕ}
    (c : Circuit Boolean.signature n 1) {D k : ℕ} (hk : 3 + n + 2 * c.size ≤ 2 ^ k)
    (W : (Fin k → Bool) → R) {m : ℕ} (hm : m < D)
    (h0 : W (natToBits k 0) = 0) (h1 : W (natToBits k 1) = 1) (h2 : W (natToBits k 2) = -1)
    (x : Fin n → Bool) (j : Fin c.size)
    (hargs : ∀ a : Fin (Boolean.signature.Arity (c.program.lines j).op),
      W (natToBits k (3 + ((c.program.lines j).wires a).toNat)) =
        ((c.program.trace Boolean.interpretation x ((c.program.lines j).wires a)).toNat : R)) :
    let L := ofBooleanCircuit c D k
    L.step (3 * m + 2) (L.step (3 * m + 1) (L.step (3 * m) W)) (natToBits k (3 + n + j.val)) =
      ((c.program.eval Boolean.interpretation x j).toNat : R) := by
  dsimp only
  set W1 : (Fin k → Bool) → R := (ofBooleanCircuit c D k).step (3 * m) W
  set W2 : (Fin k → Bool) → R := (ofBooleanCircuit c D k).step (3 * m + 1) W1
  obtain ⟨hP1, hP2, _⟩ := preserve_low_slots_macro c hk hm W h0
  have h1_0 : W1 (natToBits k 0) = 0 := (hP1 0 (by omega)).trans h0
  have h1_1 : W1 (natToBits k 1) = 1 := (hP1 1 (by omega)).trans h1
  have h1_2 : W1 (natToBits k 2) = -1 := (hP1 2 (by omega)).trans h2
  have h2_0 : W2 (natToBits k 0) = 0 := (hP2 0 (by omega)).trans h0
  have hM {l : ℕ} (hl : l ≠ 3 * D) (V : (Fin k → Bool) → R) :=
    (step_ofBooleanCircuit_natToBits c D l V (by omega : 3 + n + j.val < 2 ^ k)).trans
      (by rw [(wiringSpec_gate c hl j).1])
  have hS {l : ℕ} (hl : l ≠ 3 * D) (V : (Fin k → Bool) → R) :=
    (step_ofBooleanCircuit_natToBits c D l V (by omega : 3 + n + c.size + j.val < 2 ^ k)).trans
      (by rw [(wiringSpec_gate c hl j).2])
  have hM2 := hM (by omega : 3 * m + 2 ≠ 3 * D) W2
  have hM1 : W2 (natToBits k (3 + n + j.val)) = _ := hM (by omega : 3 * m + 1 ≠ 3 * D) W1
  have hM0 : W1 (natToBits k (3 + n + j.val)) = _ := hM (by omega : 3 * m ≠ 3 * D) W
  have hS1 : W2 (natToBits k (3 + n + c.size + j.val)) = _ := hS (by omega : 3 * m + 1 ≠ 3 * D) W1
  have hS0 : W1 (natToBits k (3 + n + c.size + j.val)) = _ := hS (by omega : 3 * m ≠ 3 * D) W
  have hmod : (3 * m) % 3 = 0 ∧ (3 * m + 1) % 3 = 1 ∧ (3 * m + 2) % 3 = 2 ∧
      3 + n + j.val - (3 + n) = j.val := by omega
  rw [(Program.lines_eval c.program Boolean.interpretation x j).symm, Line.eval]
  simp only [Program.trace] at hargs
  set t := Wire.elim x (c.program.eval Boolean.interpretation x)
  have harg (op : Boolean.Op) {wires : Fin (Boolean.signature.Arity op) → Wire n c.size}
      (idx : ℕ) (i : Fin (Boolean.signature.Arity op)) (hi : i.val = idx)
      (h : W (natToBits k (3 + (wires i).toNat)) = ((t (wires i)).toNat : R)) :
      W (natToBits k (3 + (Line.mk (σ := Boolean.signature) op wires).code.2[idx]?.getD 0)) =
        ((t (wires i)).toNat : R) := by
    subst hi
    simpa [Line.code] using h
  generalize hline : c.program.lines j = line at hM2 hM1 hM0 hS1 hS0 hargs ⊢
  rcases line with ⟨op, wires⟩
  cases op with
  | const b =>
    cases b <;>
      simp [hM2, hM1, hM0, mainGateWiring, hmod, h0, h1, h1_0, h2_0, Boolean.interpretation]
  | not =>
    simp only [hM2, hM1, hM0, mainGateWiring, hmod, List.headD_eq_head?_getD,
      List.head?_eq_getElem?, h2, h1_1, h2_0, harg .not 0 0 rfl (hargs 0), Boolean.interpretation,
      Function.comp_apply]
    cases t (wires 0) <;> simp
  | and =>
    simp only [hM2, hM1, hM0, mainGateWiring, hmod, List.headD_eq_head?_getD,
      List.head?_eq_getElem?, List.getD_eq_getElem?_getD, h1_0, h2_0, harg .and 0 0 rfl (hargs 0),
      harg .and 1 1 rfl (hargs 1), Boolean.interpretation, Function.comp_apply]
    cases t (wires 0) <;> cases t (wires 1) <;> simp
  | or =>
    simp only [hM2, hM1, hM0, hS1, hS0, mainGateWiring, scratchGateWiring, hmod,
      List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD, h1_0, h1_2,
      harg .or 0 0 rfl (hargs 0), harg .or 1 1 rfl (hargs 1), Boolean.interpretation,
      Function.comp_apply]
    cases t (wires 0) <;> cases t (wires 1) <;> simp

private theorem macro_layer_invariant {R : Type*} [CommRing R] {n : ℕ}
    (c : Circuit Boolean.signature n 1) {D k : ℕ} (hk : 3 + n + 2 * c.size ≤ 2 ^ k)
    (x : Fin n → Bool) (inp : (Fin k → Bool) → R)
    (h0 : inp (natToBits k 0) = 0) (h1 : inp (natToBits k 1) = 1) (h2 : inp (natToBits k 2) = -1)
    (hx : ∀ i : Fin n, inp (natToBits k (3 + i.val)) = ((x i).toNat : R)) :
    ∀ m ≤ D,
      let W : (Fin k → Bool) → R := (ofBooleanCircuit c D k).value inp (3 * m)
      W (natToBits k 0) = 0 ∧ W (natToBits k 1) = 1 ∧ W (natToBits k 2) = -1 ∧
        (∀ i : Fin n, W (natToBits k (3 + i.val)) = ((x i).toNat : R)) ∧
        ∀ w : Wire n c.size, c.program.wireDepths w ≤ m →
          W (natToBits k (3 + w.toNat)) =
            ((c.program.trace Boolean.interpretation x w).toNat : R) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨h0, h1, h2, hx, fun w hw => ?_⟩
    cases w with
    | input i => exact hx i
    | gate j => exact absurd hw (Nat.not_le_of_gt (Program.depths_pos c.program j))
  | succ m ih =>
    obtain ⟨hm0, hm1, hm2, hmx, hmw⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨_, _, hlow⟩ := preserve_low_slots_macro c hk hm _ hm0
    refine ⟨(hlow 0 (by omega)).trans hm0, (hlow 1 (by omega)).trans hm1,
      (hlow 2 (by omega)).trans hm2, fun i => (hlow (3 + i.val) (by omega)).trans (hmx i),
      fun w hw => ?_⟩
    cases w with
    | input i => exact (hlow (3 + i.val) (by omega)).trans (hmx i)
    | gate j =>
      rw [Wire.toNat_gate, ← Nat.add_assoc]
      exact macro_step_gate c hk _ hm hm0 hm1 hm2 x j fun a =>
        hmw _ (Nat.le_of_lt_succ ((Program.wireDepths_lines_lt c.program j a).trans_le hw))

/-- **Exact evaluation over any commutative ring `R`**: if the input table places `0, 1, -1` at
indices `0, 1, 2` and `(x i).toNat` at index `3 + i`, then `ofBooleanCircuit c D k` outputs
`((c.eval Boolean.interpretation x 0).toNat : R)` at address `0` and `0` at every other address. -/
theorem output_ofBooleanCircuit {R : Type*} [CommRing R] {n : ℕ}
    (c : Circuit Boolean.signature n 1) {D k : ℕ} (hD : c.depth ≤ D)
    (hk : 3 + n + 2 * c.size ≤ 2 ^ k) (x : Fin n → Bool)
    (inp : (Fin ((ofBooleanCircuit c D k).width 0) → Bool) → R)
    (h0 : ∀ a, binaryValue (List.ofFn a) = 0 → inp a = 0)
    (h1 : ∀ a, binaryValue (List.ofFn a) = 1 → inp a = 1)
    (h2 : ∀ a, binaryValue (List.ofFn a) = 2 → inp a = -1)
    (hx : ∀ a (i : Fin n), binaryValue (List.ofFn a) = 3 + i.val →
      inp a = ((x i).toNat : R))
    (a : Fin ((ofBooleanCircuit c D k).width (ofBooleanCircuit c D k).depth) → Bool) :
    (ofBooleanCircuit c D k).output inp a =
      if binaryValue (List.ofFn a) = 0 then ((c.eval Boolean.interpretation x 0).toNat : R)
      else 0 := by
  dsimp only [ofBooleanCircuit] at inp h0 h1 h2 hx a
  obtain ⟨hD0, -, -, -, hDw⟩ := macro_layer_invariant c hk x inp
    (h0 _ (binaryValue_natToBits (by omega))) (h1 _ (binaryValue_natToBits (by omega)))
    (h2 _ (binaryValue_natToBits (by omega))) (fun i => hx _ i (binaryValue_natToBits (by omega)))
    D le_rfl
  have houtEq := hDw (c.outputs 0) ((c.outputDepths_le_depth 0).trans hD)
  have houtHead : c.code.2.headD 0 = (c.outputs 0).toNat := by simp [Circuit.code]
  set W : (Fin k → Bool) → R := (ofBooleanCircuit c D k).value inp (3 * D)
  change (ofBooleanCircuit c D k).step (3 * D) W a = _
  by_cases ha : binaryValue (List.ofFn a) = 0
  · simp only [step, ofBooleanCircuit, wiringSpec, ↓reduceIte, houtHead, ha, houtEq, hD0, add_zero]
    rfl
  · simp only [step, ofBooleanCircuit, wiringSpec, ↓reduceIte, ha, hD0, add_zero]

/-- **Exact modular evaluation over `ZMod p` (`[NeZero p]`)**: on the sparse input table
`arithInput p (List.ofFn x)`, `ofBooleanCircuit c D k` produces the one-entry output table
`tableFn p ((ofBooleanCircuit c D k).width (ofBooleanCircuit c D k).depth)
[(c.eval Boolean.interpretation x 0).toNat]`. -/
theorem output_ofBooleanCircuit_tableFn {p n : ℕ} [NeZero p]
    (c : Circuit Boolean.signature n 1) {D k : ℕ} (hD : c.depth ≤ D)
    (hk : 3 + n + 2 * c.size ≤ 2 ^ k) (x : Fin n → Bool) :
    (ofBooleanCircuit c D k).output
        (tableFn p ((ofBooleanCircuit c D k).width 0) (arithInput p (List.ofFn x))) =
      tableFn p ((ofBooleanCircuit c D k).width (ofBooleanCircuit c D k).depth)
        [(c.eval Boolean.interpretation x 0).toNat] := by
  funext a
  have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [output_ofBooleanCircuit (R := ZMod p) c hD hk x _
    (fun _ hb => by simp [tableFn, arithInput, hb, -ofBooleanCircuit_width])
    (fun _ hb => by simp [tableFn, arithInput, hb, -ofBooleanCircuit_width])
    (fun _ hb => by simpa [tableFn, arithInput, hb, -ofBooleanCircuit_width] using hneg)
    (fun _ i hb => by
      simp [tableFn, arithInput, hb, -ofBooleanCircuit_width, List.getD_eq_getElem?_getD,
        show 3 + i.val = i.val + 3 by omega])]
  by_cases ha : binaryValue (List.ofFn a) = 0
  · simp [tableFn, ha, -ofBooleanCircuit_width, -ofBooleanCircuit_depth]
  · simp [tableFn, ha, -ofBooleanCircuit_width, -ofBooleanCircuit_depth, List.getD_eq_getElem?_getD]

private theorem tableFn_one_eq_tableFn_toNat_iff {p k : ℕ} (hp : 2 ≤ p) (b : Bool) :
    tableFn p k [1] = tableFn p k [b.toNat] ↔ b = true := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  cases b
  · refine iff_of_false (fun h => ?_) (by decide)
    simpa [tableFn, List.ofFn_const] using congrFun h (fun _ => false)
  · simp

/-- For `p ≥ 2`, the output of `ofBooleanCircuit c D k` on `arithInput p (List.ofFn x)` matches
the accepting target table `tableFn p _ [1]` iff the Boolean circuit accepts `x`. -/
theorem tableFn_one_eq_output_ofBooleanCircuit_iff {p n : ℕ} (hp : 2 ≤ p)
    (c : Circuit Boolean.signature n 1) {D k : ℕ} (hD : c.depth ≤ D)
    (hk : 3 + n + 2 * c.size ≤ 2 ^ k) (x : Fin n → Bool) :
    tableFn p ((ofBooleanCircuit c D k).width (ofBooleanCircuit c D k).depth) [1] =
        (ofBooleanCircuit c D k).output
          (tableFn p ((ofBooleanCircuit c D k).width 0) (arithInput p (List.ofFn x))) ↔
      c.eval Boolean.interpretation x 0 = true := by
  have : NeZero p := ⟨by omega⟩
  rw [output_ofBooleanCircuit_tableFn c hD hk x]
  exact tableFn_one_eq_tableFn_toNat_iff hp _

end LayeredCircuit

/-! ### Compact power-of-two width formula and bounds -/

/-- Uniform bit-width exponent `max dS 1 * n.size + (4 + 2 * cS).size` accommodating `3` constants,
`n` inputs, `s` gate wires, and `s` scratch slots whenever `s ≤ cS * (n + 1) ^ dS`. -/
@[expose]
def paddedWidth (cS dS n : ℕ) : ℕ :=
  max dS 1 * n.size + (4 + 2 * cS).size

/-- Whenever `s ≤ cS * (n + 1) ^ dS`, all `3 + n + 2 * s` active wire slots fit inside
`2 ^ paddedWidth cS dS n`. -/
theorem slots_le_two_pow_paddedWidth {cS dS n s : ℕ} (hs : s ≤ cS * (n + 1) ^ dS) :
    3 + n + 2 * s ≤ 2 ^ paddedWidth cS dS n := by
  set e := max dS 1
  have hn1 : n + 1 ≤ (n + 1) ^ e := Nat.le_self_pow (by omega) (n + 1)
  have hpow : (n + 1) ^ dS ≤ (n + 1) ^ e := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hpow2 : (n + 1) ^ e ≤ 2 ^ (e * n.size) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self n) e
  rw [paddedWidth, pow_add, Nat.mul_comm (2 ^ (e * n.size))]
  exact (show 3 + n + 2 * s ≤ (4 + 2 * cS) * (n + 1) ^ e by nlinarith).trans
    (Nat.mul_le_mul (Nat.lt_size_self _).le hpow2)

/-- Explicit polynomial upper bound `2 ^ paddedWidth cS dS n ≤ C * (2 * (n + 1)) ^ max dS 1`. -/
theorem two_pow_paddedWidth_le (cS dS n : ℕ) :
    2 ^ paddedWidth cS dS n ≤ 2 ^ (4 + 2 * cS).size * (2 * (n + 1)) ^ max dS 1 := by
  rw [paddedWidth, pow_add, Nat.mul_comm (max dS 1) n.size, pow_mul, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.two_pow_size_le n).trans (by omega)) _)

/-- The padded layer width `2 ^ paddedWidth cS dS n` is polynomially bounded in `n`. -/
theorem polynomiallyBounded_two_pow_paddedWidth (cS dS : ℕ) :
    Cslib.PolynomiallyBounded fun n => 2 ^ paddedWidth cS dS n :=
  .of_forall_le (2 ^ (4 + 2 * cS).size * 2 ^ max dS 1) (max dS 1) fun n =>
    (two_pow_paddedWidth_le cS dS n).trans_eq (by rw [mul_pow, Nat.mul_assoc])

/-! ### Compact binary-index width and depth computability -/

/-- `paddedWidth cS dS` is computable from binary `n` (`encNat`) to unary (`encUnary`) in
`O(n.size)` work space. -/
theorem computableInSpace_paddedWidth (cS dS : ℕ) :
    ComputableInSpaceWithOutput (paddedWidth cS dS) encNat encUnary
      (fun n => (encNat n).length) := by
  suffices ∀ k : ℕ, ComputableInSpaceWithOutput (fun n : ℕ => k * n.size + (4 + 2 * cS).size)
      encNat encUnary (fun n => (encNat n).length) from this (max dS 1)
  intro k
  induction k with
  | zero =>
    simpa only [zero_mul, zero_add] using ComputableInSpaceWithOutput.budget_const
      (encIn := encNat) (encB := encUnary) (Bs := fun n => (encNat n).length) (4 + 2 * cS).size
  | succ k ih =>
    have hadd := ih.append ComputableInSpaceWithOutput.natSizeUnary
      (g := fun n => (k + 1) * n.size + (4 + 2 * cS).size) (encD := encUnary) fun n => by
        simp [encUnary_apply, add_mul, add_right_comm]
    exact hadd.weaken (.of_le_linear 2 0 fun _ => by omega)

/-- `paddedWidth cS dS` is computable in polynomial time from binary `n` (`encNat`) to unary
(`encUnary`). -/
theorem computableInPolyTime_paddedWidth (cS dS : ℕ) :
    ComputableInPolyTime (paddedWidth cS dS) encNat encUnary := by
  unfold paddedWidth
  have _ := ComputableInPolyTime.binary_size
  polytime

/-- A unary-to-binary function computable in `O(n.size)` work space on binary `encNat` is
computable in logarithmic space from unary `encUnary` to binary `encNat`. -/
private theorem computableInLogSpace_unary_of_binaryInSpace {D : ℕ → ℕ}
    (hD : ComputableInSpaceWithOutput D encNat encNat (fun n => (encNat n).length)) :
    ComputableInLogSpace D encUnary encNat :=
  comp_logSpace_of_length_log (ComputableInLogSpace.unaryToBinary .id)
    ⟨1, fun n => by simpa [encUnary_apply] using length_encNat_le_log2 (j := n) le_rfl⟩ hD

/-- The `NCⁱ` depth bound `c * (Nat.log 2 n + 1) ^ i` is computable on binary `n` (`encNat`) in
`O(n.size)` work space. -/
theorem computableInSpace_ncDepth (c i : ℕ) :
    ComputableInSpaceWithOutput (fun n : ℕ => c * (Nat.log 2 n + 1) ^ i) encNat encNat
      (fun n => (encNat n).length) := by
  have _ := ComputableInSpaceWithOutput.natSize
  have hlog : ComputableInSpaceWithOutput (fun n : ℕ => n.size - 1 + 1) encNat encNat
      (fun n => (encNat n).length) := by space
  exact .budget_natMul (.budget_const c)
    ((hlog.of_enc_eq fun n => by rw [← Nat.log2_eq_size_sub_one, Nat.log2_eq_log_two]).budget_natPow
      i)

/-- The `NCⁱ` depth bound `c * (Nat.log 2 n + 1) ^ i` is computable in polynomial time on binary `n`
(`encNat`). -/
theorem computableInPolyTime_ncDepth (c i : ℕ) :
    ComputableInPolyTime (fun n : ℕ => c * (Nat.log 2 n + 1) ^ i) encNat encNat := by
  have hlog : ComputableInPolyTime (fun n : ℕ => Nat.log 2 n + 1) encNat encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.binary_log_two.unary_add' (.const 1))
  polytime

/-! ### Finite-state binary-arithmetic transducers for `3 * m` and `t % 3` -/

/-- 3-state transducer computing `m ↦ 3 * m` on LSB-first binary `encNat` with zero work tapes. -/
private def mul3T : Transducer Bool (Fin 3) where
  q₀ := 0
  step q b :=
    let v := 3 * b.toNat + q.val
    (⟨v / 2, by cases b <;> simp [v] <;> omega⟩, [decide (v % 2 = 1)])
  final q := q.val.bits
  length_step_le _ _ := by simp
  length_final_le q := by fin_cases q <;> decide

private theorem mul3T_run_bits (m : ℕ) :
    ∀ q : Fin 3, mul3T.run q m.bits = (3 * m + q.val).bits := by
  refine Nat.binaryRec (fun q => by simp [mul3T]) (fun b k ih ⟨q, hq⟩ => ?_) m
  by_cases hbk : Nat.bit b k = 0
  · obtain ⟨rfl, rfl⟩ : b = false ∧ k = 0 := by cases b <;> simp_all [Nat.bit_val]
    simp [mul3T]
  · rw [Nat.bits_append_bit k b (fun h => by cases b <;> simp_all [Nat.bit_val]),
      Transducer.run_cons, ih]
    have heq : 3 * Nat.bit b k + q =
        Nat.bit (decide ((3 * b.toNat + q) % 2 = 1)) (3 * k + (3 * b.toNat + q) / 2) := by
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
        cases b <;> simp [Nat.bit_val] <;> omega
    rw [heq]
    exact (Nat.bits_append_bit _ _ fun hk0 => by
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
        cases b <;> simp_all [Nat.bit_val, mul3T]).symm

private theorem computableInLogSpace_mul3_nat :
    ComputableInLogSpace (fun m : ℕ => 3 * m) encNat encNat :=
  mul3T.computableInLogSpace fun m => by
    change (3 * m).bits = mul3T.run 0 m.bits
    exact (mul3T_run_bits m 0).symm

/-- 6-state automaton computing `t % 3` on LSB-first binary `encNat` with zero work tapes. -/
private def mod3Step (st : Fin 3 × Bool) (b : Bool) : Fin 3 × Bool :=
  (⟨(st.1.val + if b then (if st.2 then 2 else 1) else 0) % 3, Nat.mod_lt _ (by decide)⟩, !st.2)

private theorem foldl_mod3Step (w : List Bool) (r : Fin 3) (odd : Bool) :
    (w.foldl mod3Step (r, odd)).1.val = (r.val + (if odd then 2 else 1) * ofBits w) % 3 := by
  induction w generalizing r odd with
  | nil =>
    simp [ofBits, Nat.mod_eq_of_lt r.isLt]
  | cons b w ih =>
    rw [List.foldl_cons, ih]
    simp only [mod3Step, ofBits]
    cases odd <;> cases b <;> simp <;> omega

private theorem computableInLogSpace_mod3_eq (rem : ℕ) :
    ComputableInLogSpace (fun t : ℕ => decide (t % 3 = rem)) encNat encBool :=
  ComputableInLogSpace.of_foldl_bool ((0 : Fin 3), false) mod3Step
    (fun st => decide (st.1.val = rem)) fun t => by
      have h := foldl_mod3Step t.bits 0 false
      rw [ofBits, Nat.foldr_bit_bits] at h
      simp [encNat_apply, h]

/-! ### Logspace Boolean wiring recognizer -/

private theorem wiringSpec_min_eq (n : ℕ) (code : List (Boolean.Op × List ℕ) × List ℕ)
    (D layer idx : ℕ) :
    wiringSpec n code D layer (min (3 + n + 2 * code.1.length) idx) =
      wiringSpec n code D layer idx := by
  by_cases h : idx < 3 + n + 2 * code.1.length
  · rw [Nat.min_eq_right h.le]
  · rw [Nat.min_eq_left (by omega)]
    simp only [wiringSpec]
    split_ifs <;> first | rfl | omega

/-- Width-independent decider for `LayeredCircuit.isWiring` on `encWiringQuery ℕ encUnary encNat`
for `fun n => LayeredCircuit.ofBooleanCircuit (C n) (D n) (k n)`, clamping decoded gate indices at
`3 + q.index + 2 * (C q.index).code.1.length`. -/
private def decideCompiledWiring (C : (n : ℕ) → Circuit Boolean.signature n 1)
    (D : ℕ → ℕ) (q : WiringQuery ℕ) : Bool :=
  let M := 3 + q.index + 2 * (C q.index).code.1.length
  let aVal := min M (binaryValue q.outGate)
  let bVal := min M (binaryValue q.leftGate)
  let cVal := min M (binaryValue q.rightGate)
  let sp := wiringSpec q.index (C q.index).code (D q.index) q.layer aVal
  decide (sp.gate = q.gate) && decide (sp.left = bVal) && decide (sp.right = cVal)

private theorem decideCompiledWiring_eq_isWiring
    (C : (n : ℕ) → Circuit Boolean.signature n 1) (D k : ℕ → ℕ)
    (hk : ∀ n, 3 + n + 2 * (C n).size ≤ 2 ^ k n) (n : ℕ) (g : Gate) (i : ℕ)
    (a b c : Fin (k n) → Bool) :
    decideCompiledWiring C D ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
      (LayeredCircuit.ofBooleanCircuit (C n) (D n) (k n)).isWiring g i a b c := by
  have hM : 3 + n + 2 * (C n).code.1.length = 3 + n + 2 * (C n).size := by
    rw [Circuit.length_code_fst]
  have hlt := LayeredCircuit.wiringSpec_lt (C n) (D n) i (binaryValue (List.ofFn a))
  have hmin {x y : ℕ} (hx : x < 3 + n + 2 * (C n).code.1.length) :
      (x = min (3 + n + 2 * (C n).code.1.length) y) ↔ x = y := by omega
  simp only [decideCompiledWiring, wiringSpec_min_eq, LayeredCircuit.isWiring,
    LayeredCircuit.ofBooleanCircuit, natToBits_eq_iff (hlt.1.trans_le (hk n)),
    natToBits_eq_iff (hlt.2.trans_le (hk n)), hmin (hM ▸ hlt.1), hmin (hM ▸ hlt.2),
    eq_comm (a := binaryValue _), Bool.decide_and, Bool.and_assoc]

private theorem wiringQuery_index_le_length (q : WiringQuery ℕ) :
    q.index ≤ (encWiringQuery ℕ encUnary encNat q).length := by
  enc_len [encWiringQuery_apply, encWiringQueryFields]

private theorem computableInLogSpace_matchGate
    {bVal cVal l r : WiringQuery ℕ → ℕ} (g : Gate)
    (hb : ComputableInLogSpace bVal (encWiringQuery ℕ encUnary encNat) encUnary)
    (hc : ComputableInLogSpace cVal (encWiringQuery ℕ encUnary encNat) encUnary)
    (hl : ComputableInLogSpace l (encWiringQuery ℕ encUnary encNat) encUnary)
    (hr : ComputableInLogSpace r (encWiringQuery ℕ encUnary encNat) encUnary) :
    ComputableInLogSpace
      (fun q => decide (g = q.gate) && decide (l q = bVal q) && decide (r q = cVal q))
      (encWiringQuery ℕ encUnary encNat) encBool := by
  have _ := ComputableInLogSpace.equal (.const g) (encWiringQuery_gate_logSpace ℕ encUnary encNat)
  logspace

private theorem computableInLogSpace_circuitCode
    {C : (n : ℕ) → Circuit Boolean.signature n 1}
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C) :
    ComputableInLogSpace (fun q : WiringQuery ℕ => (C q.index).code)
      (encWiringQuery ℕ encUnary encNat) Boolean.encCode :=
  (ComputableInLogSpace.of_dropDelimited
    (f := fun c : Σ n, Circuit Boolean.signature n 1 => c.2.code)
    fun c => by simp [Boolean.encCircuit_apply, encProd_apply]).comp'
    (hU.comp' (encWiringQuery_index_logSpace ℕ encUnary encNat))

private theorem size_le_poly_of_isLogspaceUniform
    {C : (n : ℕ) → Circuit Boolean.signature n 1}
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C) :
    ∃ A d, ∀ (q : WiringQuery ℕ),
      q.index + (C q.index).size ≤ A * ((encWiringQuery ℕ encUnary encNat q).length + 1) ^ d := by
  obtain ⟨A, d, hS⟩ := Cslib.polynomiallyBounded_iff_le.mp hU.polynomiallyBounded_size
  refine ⟨A + 1, max d 1, fun q => ?_⟩
  have hIdx := wiringQuery_index_le_length q
  have hpow : (q.index + 1) ^ d ≤ ((encWiringQuery ℕ encUnary encNat q).length + 1) ^ max d 1 :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1)).trans
      (Nat.pow_le_pow_left (by omega) _)
  have h1 := hIdx.trans ((Nat.le_succ _).trans (Nat.le_self_pow (n := max d 1) (by omega) _))
  nlinarith [hS q.index, Nat.mul_le_mul_left A hpow]

private theorem binaryValue_eq_zero_iff (u : List Bool) :
    binaryValue u = 0 ↔ u.count true = 0 := by
  induction u using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton u b ih =>
    rw [binaryValue_snoc, List.count_append, List.count_singleton]
    cases b <;> simp [ih]

private theorem min_binaryValue_eq_split (M : ℕ) (w : List Bool) :
    min M (binaryValue w) =
      if (w.take (w.length - M.size)).count true = 0 then
        min M (binaryValue (w.drop (w.length - M.size)))
      else M := by
  set p := w.length - M.size
  have hsplit : binaryValue w =
      binaryValue (w.take p) * 2 ^ (w.drop p).length + binaryValue (w.drop p) := by
    conv_lhs => rw [← List.take_append_drop p w]
    exact Cslib.BitString.binaryValue_append _ _
  split_ifs with hc
  · rw [hsplit, (binaryValue_eq_zero_iff _).2 hc, zero_mul, zero_add]
  · have hpos : 1 ≤ binaryValue (w.take p) :=
      Nat.pos_of_ne_zero (mt (binaryValue_eq_zero_iff _).1 hc)
    have hdrop : (w.drop p).length = M.size := by
      have hp : p ≠ 0 := fun h => hc (by simp [h])
      simp only [List.length_drop]
      omega
    rw [hsplit, hdrop]
    exact Nat.min_eq_left (by nlinarith [Nat.lt_size_self M])

/-- Computing `min (M q) (binaryValue (sel q))` in unary in logarithmic space whenever `M` is
logspace-computable in unary and polynomially bounded in the query encoding length. -/
private theorem computableInLogSpace_clampedGateVal
    {M : WiringQuery ℕ → ℕ}
    (hM : ComputableInLogSpace M (encWiringQuery ℕ encUnary encNat) encUnary)
    (hM_poly : ∃ A d, ∀ q, M q ≤ A * ((encWiringQuery ℕ encUnary encNat q).length + 1) ^ d)
    {sel : WiringQuery ℕ → List Bool}
    (hsel : ComputableInLogSpace sel (encWiringQuery ℕ encUnary encNat) encBits) :
    ComputableInLogSpace (fun q : WiringQuery ℕ => min (M q) (binaryValue (sel q)))
      (encWiringQuery ℕ encUnary encNat) encUnary := by
  let enc := encWiringQuery ℕ encUnary encNat
  obtain ⟨A, d, hAd⟩ := hM_poly
  have hdl (q : WiringQuery ℕ) :
      ((sel q).drop ((sel q).length - (M q).size)).length ≤ (M q).size :=
    List.length_drop.trans_le (by omega)
  have hBin : ComputableInLogSpace
      (fun q => binaryValue ((sel q).drop ((sel q).length - (M q).size))) enc encNat :=
    comp_logSpace_of_length_log (by logspace)
      ⟨Nat.size A + 2 * d + 1, fun q =>
        (hdl q).trans ((length_encNat_eq_size (M q)).symm ▸ length_encNat_le_of_le_mul_pow (hAd q))⟩
      (.of_inO ComputableInDegree.binaryValue.inO_one)
  have hLowUnary : ComputableInLogSpace
      (fun q => binaryValue ((sel q).drop ((sel q).length - (M q).size))) enc encUnary :=
    hBin.toUnary_of_polyBounded (.of_forall_le (2 * A + 1) d fun q => by
      nlinarith [hAd q, Nat.one_le_pow d ((enc q).length + 1) (Nat.succ_pos _),
        (binaryValue_lt_two_pow ((sel q).drop ((sel q).length - (M q).size))).trans_le
          ((Nat.pow_le_pow_right two_pos (hdl q)).trans (Nat.two_pow_size_le (M q)))])
  have hCnt : ComputableInLogSpace
      (fun q => ((sel q).take ((sel q).length - (M q).size)).count true) enc encUnary :=
    (ComputableInLogSpace.bitsCount true).comp' (by logspace)
  exact (show ComputableInLogSpace (fun q =>
    if ((sel q).take ((sel q).length - (M q).size)).count true = 0 then
      min (M q) (binaryValue ((sel q).drop ((sel q).length - (M q).size)))
    else M q) enc encUnary by logspace).congr_fun fun q => min_binaryValue_eq_split (M q) (sel q)

/-- Extract the operation and shifted first/second argument wire slots (`3 + arg`, in unary) of
gate `j q` from a logspace-uniform De Morgan circuit family. -/
private theorem computableInLogSpace_gateData
    {C : (n : ℕ) → Circuit Boolean.signature n 1}
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C)
    {j : WiringQuery ℕ → ℕ}
    (hj : ComputableInLogSpace j (encWiringQuery ℕ encUnary encNat) encUnary) :
    let enc := encWiringQuery ℕ encUnary encNat
    let entry (q : WiringQuery ℕ) := (C q.index).code.1.getD (j q) (.const false, [])
    ComputableInLogSpace (fun q => (entry q).1) enc Boolean.encOp ∧
    ComputableInLogSpace (fun q => 3 + (entry q).2.headD 0) enc encUnary ∧
    ComputableInLogSpace (fun q => 3 + (entry q).2.getD 1 0) enc encUnary := by
  let enc := encWiringQuery ℕ encUnary encNat
  have hCode := computableInLogSpace_circuitCode hU
  have hEntry : ComputableInLogSpace
      (fun q : WiringQuery ℕ => (C q.index).code.1.getD (j q) (.const false, []))
      enc Boolean.encGate :=
    (show ComputableInLogSpace
      (fun q : WiringQuery ℕ => ((C q.index).code.1[j q]?).getD (.const false, []))
      enc Boolean.encGate by logspace).congr_fun fun _ => List.getD_eq_getElem?_getD
  obtain ⟨A, d, hWPoly⟩ := size_le_poly_of_isLogspaceUniform hU
  have hArg (r : ℕ) : ComputableInLogSpace
      (fun q : WiringQuery ℕ => ((C q.index).code.1.getD (j q) (.const false, [])).2.getD r 0)
      enc encUnary := by
    refine ((show ComputableInLogSpace
      (fun q : WiringQuery ℕ => (((C q.index).code.1.getD (j q) (.const false, [])).2[r]?).getD 0)
      enc encNat by logspace).congr_fun fun _ => List.getD_eq_getElem?_getD)
      |>.toUnary_of_polyBounded (.of_forall_le A d fun q => ?_)
    by_cases hjlt : j q < (C q.index).size
    · exact (LayeredCircuit.code_arg_lt (C q.index) ⟨j q, hjlt⟩ r).le.trans (hWPoly q)
    · have hlen := Circuit.length_code_fst (C q.index)
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega : (C q.index).code.1.length ≤ j q)]
  have _ := (hArg 0).congr_fun fun q => LayeredCircuit.headD_eq_getD_zero _ 0
  have _ := hArg 1
  exact ⟨by logspace, by logspace, by logspace⟩

/-- Case distinction on a `Boolean.Op` computed in logarithmic space. -/
private theorem ite_booleanOp {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {op : α → Boolean.Op} (hop : ComputableInLogSpace op encIn Boolean.encOp)
    {f0 f1 fNot fAnd fOr : α → β}
    (h0 : ComputableInLogSpace f0 encIn encOut) (h1 : ComputableInLogSpace f1 encIn encOut)
    (hNot : ComputableInLogSpace fNot encIn encOut)
    (hAnd : ComputableInLogSpace fAnd encIn encOut)
    (hOr : ComputableInLogSpace fOr encIn encOut) :
    ComputableInLogSpace (fun a => match op a with
      | .const false => f0 a
      | .const true => f1 a
      | .not => fNot a
      | .and => fAnd a
      | .or => fOr a) encIn encOut :=
  (show ComputableInLogSpace (fun a => if op a = .const false then f0 a
      else if op a = .const true then f1 a else if op a = .not then fNot a
      else if op a = .and then fAnd a else fOr a) encIn encOut by logspace).congr_fun fun a => by
    rcases op a with ⟨_ | _⟩ | _ | _ | _ <;> rfl

private theorem ite_mod3 {f0 f1 f2 : WiringQuery ℕ → Bool}
    (h0 : ComputableInLogSpace f0 (encWiringQuery ℕ encUnary encNat) encBool)
    (h1 : ComputableInLogSpace f1 (encWiringQuery ℕ encUnary encNat) encBool)
    (h2 : ComputableInLogSpace f2 (encWiringQuery ℕ encUnary encNat) encBool) :
    ComputableInLogSpace
      (fun q => match q.layer % 3 with | 0 => f0 q | 1 => f1 q | _ => f2 q)
      (encWiringQuery ℕ encUnary encNat) encBool := by
  have hL := encWiringQuery_layer_logSpace ℕ encUnary encNat
  refine (ComputableInLogSpace.ite_decide ((computableInLogSpace_mod3_eq 0).comp' hL) h0
    (ComputableInLogSpace.ite_decide ((computableInLogSpace_mod3_eq 1).comp' hL) h1 h2)).congr_fun
    fun q => ?_
  rcases (by omega : q.layer % 3 = 0 ∨ q.layer % 3 = 1 ∨ q.layer % 3 = 2) with hr | hr | hr <;>
    simp [hr]

/-- `ComputableInLogSpace` certificate for checking `mainGateWiring` in the main-gate region. -/
private theorem computableInLogSpace_mainGateBranch
    {C : (n : ℕ) → Circuit Boolean.signature n 1}
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C)
    {aVal bVal cVal size : WiringQuery ℕ → ℕ}
    (ha : ComputableInLogSpace aVal (encWiringQuery ℕ encUnary encNat) encUnary)
    (hb : ComputableInLogSpace bVal (encWiringQuery ℕ encUnary encNat) encUnary)
    (hc : ComputableInLogSpace cVal (encWiringQuery ℕ encUnary encNat) encUnary)
    (hsize : ComputableInLogSpace size (encWiringQuery ℕ encUnary encNat) encUnary) :
    let enc := encWiringQuery ℕ encUnary encNat
    let check (q : WiringQuery ℕ) : Bool :=
      let (op, args) := (C q.index).code.1.getD (aVal q - (3 + q.index)) (.const false, [])
      let sp := mainGateWiring q.index (size q) q.layer (aVal q) op args
      decide (sp.gate = q.gate) && decide (sp.left = bVal q) && decide (sp.right = cVal q)
    ComputableInLogSpace check enc encBool := by
  let enc := encWiringQuery ℕ encUnary encNat
  obtain ⟨hOp, hU0, hV0⟩ := computableInLogSpace_gateData hU
    (j := fun q => aVal q - (3 + q.index)) (by logspace)
  have hScr : ComputableInLogSpace
      (fun q => 3 + q.index + size q + (aVal q - (3 + q.index))) enc encUnary := by logspace
  have hM (g : Gate) {l r} (hl : ComputableInLogSpace l enc encUnary)
      (hr : ComputableInLogSpace r enc encUnary) := computableInLogSpace_matchGate g hb hc hl hr
  have hHold := hM .add ha (.const 0)
  have hR0 := ite_booleanOp hOp (hM .add (.const 0) (.const 0)) (hM .add (.const 1) (.const 0))
    (hM .mul (.const 2) hU0) (hM .mul hU0 hV0) (hM .add hU0 hV0)
  have hR1 := ite_booleanOp hOp hHold hHold (hM .add (.const 1) ha) hHold hHold
  have hR2 := ite_booleanOp hOp hHold hHold hHold hHold (hM .add ha hScr)
  refine (ite_mod3 hR0 hR1 hR2).congr_fun fun q => ?_
  dsimp only [mainGateWiring]
  rcases (by omega : q.layer % 3 = 0 ∨ q.layer % 3 = 1 ∨ q.layer % 3 = 2) with hr | hr | hr <;>
    rcases ((C q.index).code.1.getD (aVal q - (3 + q.index)) (.const false, [])).1 with
      ⟨_ | _⟩ | _ | _ | _ <;> simp [hr]

/-- `ComputableInLogSpace` certificate for checking `scratchGateWiring` in the scratch-slot
region. -/
private theorem computableInLogSpace_scratchGateBranch
    {C : (n : ℕ) → Circuit Boolean.signature n 1}
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C)
    {aVal bVal cVal size : WiringQuery ℕ → ℕ}
    (ha : ComputableInLogSpace aVal (encWiringQuery ℕ encUnary encNat) encUnary)
    (hb : ComputableInLogSpace bVal (encWiringQuery ℕ encUnary encNat) encUnary)
    (hc : ComputableInLogSpace cVal (encWiringQuery ℕ encUnary encNat) encUnary)
    (hsize : ComputableInLogSpace size (encWiringQuery ℕ encUnary encNat) encUnary) :
    let enc := encWiringQuery ℕ encUnary encNat
    let check (q : WiringQuery ℕ) : Bool :=
      let (op, args) := (C q.index).code.1.getD (aVal q - (3 + q.index + size q)) (.const false, [])
      let sp := scratchGateWiring q.layer (aVal q) op args
      decide (sp.gate = q.gate) && decide (sp.left = bVal q) && decide (sp.right = cVal q)
    ComputableInLogSpace check enc encBool := by
  let enc := encWiringQuery ℕ encUnary encNat
  obtain ⟨hOp, hU0, hV0⟩ := computableInLogSpace_gateData hU
    (j := fun q => aVal q - (3 + q.index + size q)) (by logspace)
  have hZero := computableInLogSpace_matchGate .add hb hc (.const 0) (.const 0)
  have hR0 := ite_booleanOp hOp hZero hZero hZero hZero
    (computableInLogSpace_matchGate .mul hb hc hU0 hV0)
  have hR1 := ite_booleanOp hOp hZero hZero hZero hZero
    (computableInLogSpace_matchGate .mul hb hc (.const 2) ha)
  refine (ite_mod3 hR0 hR1 hZero).congr_fun fun q => ?_
  dsimp only [scratchGateWiring]
  rcases (by omega : q.layer % 3 = 0 ∨ q.layer % 3 = 1 ∨ q.layer % 3 = 2) with hr | hr | hr <;>
    rcases ((C q.index).code.1.getD (aVal q - (3 + q.index + size q)) (.const false, [])).1 with
      ⟨_ | _⟩ | _ | _ | _ <;> simp [hr]

/-- **Logspace Boolean wiring recognizer from `Circuit.IsLogspaceUniform`**: given a
logspace-uniform De Morgan circuit family `C`, a macro-depth bound `D` computable in logspace from
unary `n` to binary `encNat`, and any uniform width `k` fitting all active wire slots
(`3 + n + 2 * (C n).size ≤ 2 ^ k n`), the compiled family
`fun n => LayeredCircuit.ofBooleanCircuit (C n) (D n) (k n)` admits a `ComputableInLogSpace` wiring
recognizer on `encWiringQuery ℕ encUnary encNat`. -/
theorem exists_computableInLogSpace_wiring_ofBooleanCircuit
    (C : (n : ℕ) → Circuit Boolean.signature n 1)
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C)
    (D k : ℕ → ℕ)
    (hD : ComputableInLogSpace D encUnary encNat)
    (hk_fit : ∀ n, 3 + n + 2 * (C n).size ≤ 2 ^ k n) :
    let L (n : ℕ) := LayeredCircuit.ofBooleanCircuit (C n) (D n) (k n)
    ∃ wiring : WiringQuery ℕ → Bool,
      ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool ∧
      ∀ n g i, i < (L n).depth →
        ∀ (a : Fin ((L n).width (i + 1)) → Bool) (b c : Fin ((L n).width i) → Bool),
          wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (L n).isWiring g i a b c := by
  let enc := encWiringQuery ℕ encUnary encNat
  let M (q : WiringQuery ℕ) := 3 + q.index + 2 * (C q.index).code.1.length
  refine ⟨decideCompiledWiring C D, ?_, fun n g i _ a b c =>
    decideCompiledWiring_eq_isWiring C D k hk_fit n g i a b c⟩
  have hCode := computableInLogSpace_circuitCode hU
  have hSize := ComputableInLogSpace.listLength.comp' (ComputableInLogSpace.fst' hCode)
  have h2Size : ComputableInLogSpace M enc encUnary := by logspace
  obtain ⟨A, d, hWPoly⟩ := size_le_poly_of_isLogspaceUniform hU
  have hMPoly : ∃ A' d', ∀ q, M q ≤ A' * ((enc q).length + 1) ^ d' :=
    ⟨2 * A + 3, d, fun q => by
      have := (Circuit.length_code_fst (C q.index)).symm ▸ hWPoly q
      have := Nat.one_le_pow d ((enc q).length + 1) (Nat.succ_pos _)
      dsimp only [M]
      nlinarith⟩
  have ha := computableInLogSpace_clampedGateVal h2Size hMPoly (encWiringQuery_outGate_logSpace ..)
  have hb := computableInLogSpace_clampedGateVal h2Size hMPoly (encWiringQuery_leftGate_logSpace ..)
  have hc :=
    computableInLogSpace_clampedGateVal h2Size hMPoly (encWiringQuery_rightGate_logSpace ..)
  have hOutW : ComputableInLogSpace (fun q => (C q.index).code.2.headD 0) enc encUnary :=
    (show ComputableInLogSpace (fun q => (C q.index).code.2.headD 0) enc encNat by logspace)
      |>.toUnary_of_polyBounded (.of_forall_le A d fun q =>
        (le_of_lt (by simpa [Circuit.code] using Wire.toNat_lt ((C q.index).outputs 0))).trans
          (hWPoly q))
  have hZero := computableInLogSpace_matchGate .add hb hc (.const 0) (.const 0)
  have h3n : ComputableInLogSpace (fun q => 3 + q.index) enc encUnary := by logspace
  have h3ns : ComputableInLogSpace (fun q => 3 + q.index + (C q.index).code.1.length) enc
      encUnary := by logspace
  refine (ComputableInLogSpace.ite_decide
    (.equal (encWiringQuery_layer_logSpace ..)
      (computableInLogSpace_mul3_nat.comp' (hD.comp' (encWiringQuery_index_logSpace ..))))
    (ComputableInLogSpace.ite_decide (.unaryEq ha (.const 0))
      (computableInLogSpace_matchGate .add hb hc
        (l := fun q => 3 + (C q.index).code.2.headD 0) (by logspace) (.const 0)) hZero)
    (ComputableInLogSpace.ite_decide (.unaryLt ha h3n)
      (computableInLogSpace_matchGate .add hb hc ha (.const 0))
      (ComputableInLogSpace.ite_decide (.unaryLt ha h3ns)
        (computableInLogSpace_mainGateBranch hU ha hb hc hSize)
        (ComputableInLogSpace.ite_decide (.unaryLt ha h2Size)
          (computableInLogSpace_scratchGateBranch hU ha hb hc hSize) hZero)))).congr_fun
    fun q => ?_
  unfold decideCompiledWiring wiringSpec
  dsimp only [M]
  split_ifs <;> rfl

/-! ### End-to-end bridges to the padded GKR verifier interface -/

/-- **Padded `LayeredCircuit` bridge from `Circuit.IsLogspaceUniform`**: any logspace-uniform De
Morgan circuit family `C` with compactly computable depth bound `D` compiles to a uniform-width
padded `LayeredCircuit` family `L` satisfying every structural, evaluation, compact `depth`/`width`
(both `ComputableInPolyTime` and `O(n.size)` work space), and `ComputableInLogSpace` wiring
hypothesis of `exists_time_uniformVerifier_of_paddedWiring`. -/
theorem exists_paddedLayeredCircuit_of_isLogspaceUniform
    (C : (n : ℕ) → Circuit Boolean.signature n 1)
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C)
    (D : ℕ → ℕ)
    (hdepth : ∀ n, (C n).depth ≤ D n)
    (hD_pt : ComputableInPolyTime D encNat encNat)
    (hD_space : ComputableInSpaceWithOutput D encNat encNat (fun n => (encNat n).length)) :
    ∃ (L : ℕ → LayeredCircuit) (S : ℕ → ℕ) (wiring : WiringQuery ℕ → Bool),
      Cslib.PolynomiallyBounded S ∧
      (∀ n, n ≤ S n) ∧
      (∀ n, 2 ^ (L n).width 0 ≤ S n) ∧
      (∀ n, (L n).depth = 3 * D n + 1) ∧
      (∀ n i, (L n).width i = (L n).width 0) ∧
      ComputableInPolyTime (fun n => (L n).depth) encNat encNat ∧
      ComputableInSpaceWithOutput (fun n => (L n).depth) encNat encNat
        (fun n => (encNat n).length) ∧
      ComputableInPolyTime (fun q : ℕ × ℕ => (L q.1).width q.2) (encProd encNat encNat) encUnary ∧
      ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (L q.1).width q.2)
        (encProd encNat encNat) encUnary
        (fun q => (encNat q.1).length) ∧
      ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool ∧
      (∀ n g i, i < (L n).depth →
        ∀ (a : Fin ((L n).width (i + 1)) → Bool) (b c : Fin ((L n).width i) → Bool),
          wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (L n).isWiring g i a b c) ∧
      ∀ (p : ℕ) [NeZero p] (n : ℕ) (x : Fin n → Bool),
        (L n).output (tableFn p ((L n).width 0) (arithInput p (List.ofFn x))) =
          tableFn p ((L n).width (L n).depth) [(C n).eval Boolean.interpretation x 0 |>.toNat] := by
  obtain ⟨cS, dS, hS⟩ := Cslib.polynomiallyBounded_iff_le.mp hU.polynomiallyBounded_size
  let k := paddedWidth cS dS
  let L (n : ℕ) := LayeredCircuit.ofBooleanCircuit (C n) (D n) (k n)
  have hfit (n : ℕ) : 3 + n + 2 * (C n).size ≤ 2 ^ k n := slots_le_two_pow_paddedWidth (hS n)
  obtain ⟨wiring, hw_log, hw_corr⟩ := exists_computableInLogSpace_wiring_ofBooleanCircuit C hU D k
    (computableInLogSpace_unary_of_binaryInSpace hD_space) hfit
  refine ⟨L, fun n => 2 ^ k n, wiring, polynomiallyBounded_two_pow_paddedWidth cS dS,
    fun n => (Nat.le_add_left n 3).trans ((Nat.le_add_right _ _).trans (hfit n)),
    fun _ => le_rfl, fun _ => rfl, fun _ _ => rfl, by polytime,
    show ComputableInSpaceWithOutput (fun n => 3 * D n + 1) encNat encNat
      (fun n => (encNat n).length) by space,
    (computableInPolyTime_paddedWidth cS dS).comp (.fst encNat encNat),
    ComputableInSpaceWithOutput.budget_comp_linear (computableInSpace_paddedWidth cS dS)
      (.framedPrefix Prod.fst (encProd encNat encNat) encNat (fun q => encNat q.2) fun _ => rfl),
    hw_log, hw_corr, fun p _ n x =>
      LayeredCircuit.output_ofBooleanCircuit_tableFn (C n) (hdepth n) (hfit n) x⟩

/-- **Padded `LayeredCircuit` bridge for `LogspaceUniformNC i`**: every language in
`LogspaceUniformNC i` compiles to a uniform-width padded `LayeredCircuit` family of depth
`3 * (c * (Nat.log 2 n + 1) ^ i) + 1`, with compact `O(n.size)`-space and polynomial-time
binary-index `depth`/`width`, `ComputableInLogSpace` wiring recognition on
`encWiringQuery ℕ encUnary encNat`, and exact acceptance over `ZMod p` for every `p ≥ 2`. -/
theorem exists_paddedLayeredCircuit_of_mem_LogspaceUniformNC {i : ℕ} {lang : Language Bool}
    (hlang : lang ∈ Boolean.LogspaceUniformNC i) :
    ∃ (L : ℕ → LayeredCircuit) (c : ℕ) (S : ℕ → ℕ) (wiring : WiringQuery ℕ → Bool),
      Cslib.PolynomiallyBounded S ∧
      (∀ n, n ≤ S n) ∧
      (∀ n, 2 ^ (L n).width 0 ≤ S n) ∧
      (∀ n, (L n).depth = 3 * (c * (Nat.log 2 n + 1) ^ i) + 1) ∧
      (∀ n l, (L n).width l = (L n).width 0) ∧
      ComputableInPolyTime (fun n => (L n).depth) encNat encNat ∧
      ComputableInSpaceWithOutput (fun n => (L n).depth) encNat encNat
        (fun n => (encNat n).length) ∧
      ComputableInPolyTime (fun q : ℕ × ℕ => (L q.1).width q.2) (encProd encNat encNat) encUnary ∧
      ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (L q.1).width q.2)
        (encProd encNat encNat) encUnary
        (fun q => (encNat q.1).length) ∧
      ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool ∧
      (∀ n g l, l < (L n).depth →
        ∀ (a : Fin ((L n).width (l + 1)) → Bool) (b d : Fin ((L n).width l) → Bool),
          wiring ⟨n, g, l, List.ofFn a, List.ofFn b, List.ofFn d⟩ = (L n).isWiring g l a b d) ∧
      ∀ (p : ℕ), 2 ≤ p → ∀ w : List Bool,
        tableFn p ((L w.length).width (L w.length).depth) [1] =
          (L w.length).output (tableFn p ((L w.length).width 0) (arithInput p w)) ↔ w ∈ lang := by
  obtain ⟨C, hU, c, hC⟩ := hlang
  obtain ⟨L, S, wiring, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, heval⟩ :=
    exists_paddedLayeredCircuit_of_isLogspaceUniform C hU
      (fun n => c * (Nat.log 2 n + 1) ^ i) (fun n => (hC n).2)
      (computableInPolyTime_ncDepth c i) (computableInSpace_ncDepth c i)
  refine ⟨L, c, S, wiring, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun p hp w => ?_⟩
  have : NeZero p := ⟨by omega⟩
  have hcomp := congrFun ((hC w.length).1 fun j => w[j.val]) 0
  simp only [single_apply] at hcomp
  rw [show (L w.length).output (tableFn p ((L w.length).width 0) (arithInput p w)) = _ from
    by simpa only [List.ofFn_getElem] using heval p w.length fun j => w[j.val],
    LayeredCircuit.tableFn_one_eq_tableFn_toNat_iff hp _, hcomp,
    Language.slice_eq_true_iff, List.ofFn_getElem]

/-- **Padded `LayeredCircuit` bridge for `LogspaceUniformNCAll`**: every language in
logspace-uniform `NC` compiles to a uniform-width padded `LayeredCircuit` family of polylogarithmic
depth with compact binary-index `depth`/`width` and `ComputableInLogSpace` wiring recognition. -/
theorem exists_paddedLayeredCircuit_of_mem_LogspaceUniformNCAll {lang : Language Bool}
    (hlang : lang ∈ Boolean.LogspaceUniformNCAll) :
    ∃ (i c : ℕ) (L : ℕ → LayeredCircuit) (S : ℕ → ℕ) (wiring : WiringQuery ℕ → Bool),
      Cslib.PolynomiallyBounded S ∧
      (∀ n, n ≤ S n) ∧
      (∀ n, 2 ^ (L n).width 0 ≤ S n) ∧
      (∀ n, (L n).depth = 3 * (c * (Nat.log 2 n + 1) ^ i) + 1) ∧
      (∀ n l, (L n).width l = (L n).width 0) ∧
      ComputableInPolyTime (fun n => (L n).depth) encNat encNat ∧
      ComputableInSpaceWithOutput (fun n => (L n).depth) encNat encNat
        (fun n => (encNat n).length) ∧
      ComputableInPolyTime (fun q : ℕ × ℕ => (L q.1).width q.2) (encProd encNat encNat) encUnary ∧
      ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (L q.1).width q.2)
        (encProd encNat encNat) encUnary
        (fun q => (encNat q.1).length) ∧
      ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool ∧
      (∀ n g l, l < (L n).depth →
        ∀ (a : Fin ((L n).width (l + 1)) → Bool) (b d : Fin ((L n).width l) → Bool),
          wiring ⟨n, g, l, List.ofFn a, List.ofFn b, List.ofFn d⟩ = (L n).isWiring g l a b d) ∧
      ∀ (p : ℕ), 2 ≤ p → ∀ w : List Bool,
        tableFn p ((L w.length).width (L w.length).depth) [1] =
          (L w.length).output (tableFn p ((L w.length).width 0) (arithInput p w)) ↔ w ∈ lang := by
  obtain ⟨i, hi⟩ := Boolean.mem_LogspaceUniformNCAll.mp hlang
  obtain ⟨L, c, S, wiring, rest⟩ := exists_paddedLayeredCircuit_of_mem_LogspaceUniformNC hi
  exact ⟨i, c, L, S, wiring, rest⟩

/-! ### Boundary and non-vacuity checks -/

-- Concrete depth-3 circuit exercising `const true`, `not`, `and`, and `or`:
-- `(!x₀ && x₁) || (x₀ && true)` on 2 inputs, evaluated over `ZMod 5` at both accepting and
-- rejecting inputs.
private example :
    let p0 : Program Boolean.signature 2 1 :=
      Program.empty.gate ⟨.const true, Fin.elim0⟩
    let p1 : Program Boolean.signature 2 2 :=
      p0.gate ⟨.not, fun _ => .input 0⟩
    let p2 : Program Boolean.signature 2 3 :=
      p1.gate ⟨.and, fun i => if i = 0 then .gate ⟨1, by decide⟩ else .input 1⟩
    let p3 : Program Boolean.signature 2 4 :=
      p2.gate ⟨.and, fun i => if i = 0 then .input 0 else .gate ⟨0, by decide⟩⟩
    let p4 : Program Boolean.signature 2 5 :=
      p3.gate ⟨.or, fun i => if i = 0 then .gate ⟨2, by decide⟩ else .gate ⟨3, by decide⟩⟩
    let c : Circuit Boolean.signature 2 1 := ⟨p4, fun _ => .gate ⟨4, by decide⟩⟩
    let L := LayeredCircuit.ofBooleanCircuit c 3 4
    L.output (tableFn 5 (L.width 0) (arithInput 5 [false, true])) =
      tableFn 5 (L.width L.depth) [1] ∧
    L.output (tableFn 5 (L.width 0) (arithInput 5 [false, false])) =
      tableFn 5 (L.width L.depth) [0] := by
  extract_lets p0 p1 p2 p3 p4 c L
  have h (b : Bool) : L.output (tableFn 5 (L.width 0) (arithInput 5 [false, b])) =
      tableFn 5 (L.width L.depth) [b.toNat] := by
    have hev : c.eval Boolean.interpretation (fun i : Fin 2 => ([false, b] : List Bool)[i.val]) 0 =
        b := by cases b <;> decide
    simpa [L, List.ofFn_succ, hev] using
      LayeredCircuit.output_ofBooleanCircuit_tableFn (p := 5) (D := 3) (k := 4) c (by decide)
        (by decide) (fun i : Fin 2 => ([false, b] : List Bool)[i.val])
  exact ⟨h true, h false⟩

-- Boundary case: zero-gate wiring circuit (`size = 0`, `depth = 0`, `D = 0`, `k = 2`), plus the
-- modulus boundary `p = 1` where `tableFn 1 _ [1] = tableFn 1 _ [0]` even on a rejecting input.
private example :
    let c : Circuit Boolean.signature 1 1 := Circuit.wiring Boolean.signature id
    let L := LayeredCircuit.ofBooleanCircuit c 0 2
    L.output (tableFn 2 (L.width 0) (arithInput 2 [true])) = tableFn 2 (L.width L.depth) [1] ∧
    tableFn 1 (L.width L.depth) [1] = L.output (tableFn 1 (L.width 0) (arithInput 1 [false])) := by
  refine ⟨?_, Subsingleton.elim _ _⟩
  simpa only [List.ofFn_succ, List.ofFn_zero, Circuit.eval_wiring, Function.comp_apply, id_eq,
    Bool.toNat_true] using LayeredCircuit.output_ofBooleanCircuit_tableFn (p := 2) (D := 0) (k := 2)
      (Circuit.wiring Boolean.signature (id : Fin 1 → Fin 1)) (by simp) (by decide) (fun _ => true)

end Cslib.Interactive.GKR
