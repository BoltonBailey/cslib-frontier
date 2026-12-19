/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1.Defs
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Machines.AuxPDA.CountingStackMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Split
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen

/-!
# Bit layout, stack-frame encoding, potential, and circuit semantics for `SAC¹` evaluation

Provides the bit-level indexing equations for `sacInput x C` (the encoding
`encProd encBits (Unbounded.encCircuit 1) (x, ⟨n, C⟩)`), MSB-first binary encoding of
`(wire, depth)` obligation frames over `BitStackSym`, the binary proof-tree potential `evalPot`,
and circuit wire-value / depth lemmas for semi-unbounded negation-normal circuits.

## Main definitions

* `Cslib.Circuits.Boolean.VenkateswaranSAC1.sacGateBit`, `sacInput`, `gatesBits`, `gateOff`,
  `wireOff`: bit offsets inside the encoded `(x, ⟨n, C⟩)` input word.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.natStackBits`, `isBitSym`, `foldStackBits`,
  `frameStack`: MSB-first pushdown frame layout.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.stackPot`, `evalPot`: binary-tree proof-tree potential.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.sacWireVal`, `sacWireDepth`: wire value and circuit
  depth by natural wire index.

## Main results

* `Cslib.Circuits.Boolean.VenkateswaranSAC1.sacInput_inputBit`, `sacInput_gatesFlag`,
  `sacInput_gatesEnd`, `sacInput_outFlag`, `sacInput_outBit`, `sacInput_outEnd`,
  `sacInput_gateFrameFlag`, `sacInput_gateFrameEnd`, `sacInput_opTrue`, `sacInput_opFalse`,
  `sacInput_wireFlag`, `sacInput_wireBit`, `sacInput_wireEnd`: bit-read equations for `sacInput`.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.foldStackBits_natStackBits`: stack push/pop round-trip.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.sacWireVal_gate_not`, `sacWireVal_gate_and`,
  `sacWireVal_gate_or`, `sacWireDepth_child_lt`: semantic wire equations for gate evaluation.
-/

namespace Cslib.Circuits.Boolean.VenkateswaranSAC1

open Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### 1. Encoded `(x, ⟨n, C⟩)` bit layout -/

/-- Bit index of bit `q` of gate encoding starting at gate-list offset `base` inside `sacInput`. -/
@[expose] public def sacGateBit (n base q : ℕ) : ℕ :=
  4 * n + 2 + 2 * base + 4 * q + 3

/-- Combined binary input word `encProd encBits (Unbounded.encCircuit 1) (x, ⟨n, C⟩)`. -/
@[expose] public def sacInput {n : ℕ} (x : List Bool) (C : Circuit Unbounded.signature n 1) :
    List Bool :=
  encProd encBits (Unbounded.encCircuit 1) (x, ⟨n, C⟩)

/-- Encoded gate-list payload inside `sacInput x C`. -/
@[expose] public def gatesBits {n : ℕ} (C : Circuit Unbounded.signature n 1) : List Bool :=
  encList (Circuit.encGate Unbounded.encOp) C.code.1

/-- Bit offset of gate `k` within `gatesBits C`. -/
@[expose] public def gateOff {n : ℕ} (C : Circuit Unbounded.signature n 1) (k : ℕ) : ℕ :=
  (encList (Circuit.encGate Unbounded.encOp) (C.code.1.take k)).length

/-- Bit offset of child wire `r` within `Circuit.encGate Unbounded.encOp g`. -/
@[expose] public def wireOff (g : Unbounded.Op × List ℕ) (r : ℕ) : ℕ :=
  2 * g.1.toNat + 1 + (encList encNat (g.2.take r)).length

/-- Circuit size is bounded by the length of `sacInput x C`. -/
public theorem sacInput_size_le {x : List Bool} {C : Circuit Unbounded.signature x.length 1} :
    C.size ≤ (sacInput x C).length := by
  have h1 := Circuit.size_le_length_encCircuit Unbounded.encOp
    (⟨x.length, C⟩ : Σ n, Circuit Unbounded.signature n 1)
  change C.size ≤ (Unbounded.encCircuit 1 ⟨x.length, C⟩).length at h1
  enc_len [sacInput]

/-- Explicit concatenation form of `sacInput x C`. -/
public theorem sacInput_eq {n : ℕ} (x : List Bool) (C : Circuit Unbounded.signature n 1) :
    sacInput x C =
      delimit x ++ delimit (encUnary n) ++ delimit (gatesBits C) ++
        delimit (encNat (C.outputs 0).toNat) := by
  have hcode2 : C.code.2 = [(C.outputs 0).toNat] := by
    simp [Circuit.code, List.ofFn_succ]
  simp only [sacInput, Unbounded.encCircuit, Circuit.encCircuit_apply, Circuit.encCode,
    encProd_apply, encBits_apply, gatesBits, hcode2, encList_cons, encList_nil, List.append_nil,
    List.append_assoc]

private theorem getElem?_append_frame_even (u w v : List Bool) {i : ℕ} (hi : i < w.length) :
    (u ++ delimit w ++ v)[u.length + 2 * i]? = some true := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by enc_len), getElem?_delimit_two_mul hi]

private theorem getElem?_append_frame_odd (u w v : List Bool) {i : ℕ} (hi : i < w.length) :
    (u ++ delimit w ++ v)[u.length + 2 * i + 1]? = some w[i] := by
  rw [List.append_assoc, Nat.add_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by enc_len),
    getElem?_delimit_two_mul_add_one hi, List.getElem?_eq_getElem hi]

private theorem getElem?_append_frame_end (u w v : List Bool) :
    (u ++ delimit w ++ v)[u.length + 2 * w.length]? = some false := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by enc_len), getElem?_delimit_two_mul_length]

/-- Reading input bit `i` directly from the leading `delimit x` segment of `sacInput x C`. -/
@[scoped grind =]
public theorem sacInput_inputBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {i : ℕ} (hi : i < x.length) :
    (sacInput x C)[2 * i + 1]? = some x[i] := by
  rw [sacInput_eq, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by enc_len),
    getElem?_delimit_two_mul_add_one hi, List.getElem?_eq_getElem hi]

private theorem sacInput_gatesPrefix_length (x : List Bool) :
    (delimit x ++ delimit (encUnary x.length)).length = 4 * x.length + 2 := by
  enc_len

private theorem sacInput_outPrefix_length (x : List Bool)
    (C : Circuit Unbounded.signature x.length 1) :
    (delimit x ++ delimit (encUnary x.length) ++ delimit (gatesBits C)).length =
      4 * x.length + 2 + 2 * (gatesBits C).length + 1 := by
  enc_len [sacInput_gatesPrefix_length]

/-- The framed gate-list prefix fits within `(sacInput x C).length`. -/
public theorem sacInput_gates_length_le (x : List Bool)
    (C : Circuit Unbounded.signature x.length 1) :
    4 * x.length + 2 + 2 * (gatesBits C).length + 1 ≤ (sacInput x C).length := by
  rw [sacInput_eq, List.length_append, sacInput_outPrefix_length]
  omega

/-- Every gate wire index `x.length + k` is bounded by `2 * (sacInput x C).length`. -/
public theorem sacInput_wire_le {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) : x.length + k ≤ 2 * (sacInput x C).length := by
  have h1 := sacInput_gates_length_le x C
  have h2 : C.size ≤ (sacInput x C).length := sacInput_size_le
  omega

/-- Framing flag bit `some true` at position `p < (gatesBits C).length`. -/
@[scoped grind =]
public theorem sacInput_gatesFlag {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {p : ℕ} (hp : p < (gatesBits C).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * p]? = some true := by
  rw [sacInput_eq, ← sacInput_gatesPrefix_length x]
  exact getElem?_append_frame_even _ _ _ hp

/-- Payload bit of `gatesBits C` at position `p < (gatesBits C).length`. -/
private theorem sacInput_gatesBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {p : ℕ} (hp : p < (gatesBits C).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * p + 1]? = some (gatesBits C)[p] := by
  rw [sacInput_eq, ← sacInput_gatesPrefix_length x]
  exact getElem?_append_frame_odd _ _ _ hp

/-- Terminating `some false` marker at the end of `gatesBits C`. -/
@[scoped grind =]
public theorem sacInput_gatesEnd {x : List Bool} {C : Circuit Unbounded.signature x.length 1} :
    (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length]? = some false := by
  rw [sacInput_eq, ← sacInput_gatesPrefix_length x]
  exact getElem?_append_frame_end _ _ _

/-- Framing flag bit `some true` at output-wire bit `j`. -/
@[scoped grind =]
public theorem sacInput_outFlag {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {j : ℕ} (hj : j < (encNat (C.outputs 0).toNat).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length + 1 + 2 * j]? = some true := by
  rw [sacInput_eq, ← sacInput_outPrefix_length x C]
  simpa only [List.append_nil] using getElem?_append_frame_even _ _ [] hj

/-- Payload bit `j` of the encoded output wire in `sacInput x C`. -/
@[scoped grind =]
public theorem sacInput_outBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {j : ℕ} (hj : j < (encNat (C.outputs 0).toNat).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length + 1 + 2 * j + 1]? =
      some (encNat (C.outputs 0).toNat)[j] := by
  rw [sacInput_eq, ← sacInput_outPrefix_length x C]
  simpa only [List.append_nil] using getElem?_append_frame_odd _ _ [] hj

/-- Terminating `some false` marker after the encoded output wire. -/
@[scoped grind =]
public theorem sacInput_outEnd {x : List Bool} {C : Circuit Unbounded.signature x.length 1} :
    (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length + 1 +
      2 * (encNat (C.outputs 0).toNat).length]? = some false := by
  rw [sacInput_eq, ← sacInput_outPrefix_length x C]
  simpa only [List.append_nil] using getElem?_append_frame_end _ _ []

/-- Recurrence advancing `gateOff C k` across one framed gate encoding. -/
@[scoped grind =]
public theorem gateOff_succ {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    gateOff C (k + 1) =
      gateOff C k +
        (2 * (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length +
          1) := by
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  simp only [gateOff, List.take_succ_eq_append_getElem hlt, encList_append, encList_cons,
    encList_nil, List.append_nil, List.length_append, length_delimit]

/-- Every gate offset fits within `(gatesBits C).length`. -/
public theorem gateOff_le {n : ℕ} (C : Circuit Unbounded.signature n 1) (k : ℕ) :
    gateOff C k ≤ (gatesBits C).length := by
  have h : C.code.1 = C.code.1.take k ++ C.code.1.drop k := (List.take_append_drop k _).symm
  have hlen : (gatesBits C).length =
      gateOff C k + (encList (Circuit.encGate Unbounded.encOp) (C.code.1.drop k)).length := by
    dsimp only [gatesBits, gateOff]
    conv_lhs => rw [h]
    rw [encList_append, List.length_append]
  omega

scoped grind_pattern gateOff_le => gateOff C k

/-- Gate `k` and its framed encoding fit within `(gatesBits C).length`. -/
public theorem gateOff_encGate_le {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    gateOff C k +
        2 * (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length + 1 ≤
      (gatesBits C).length := by
  have h1 := gateOff_succ C hk
  have h2 := gateOff_le C (k + 1)
  omega

private theorem sacInput_gateFrame_getElem? {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k d : ℕ} (hk : k < C.size)
    (hd : d < 2 * (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length +
      1) :
    (sacInput x C)[4 * x.length + 2 + 2 * (gateOff C k + d) + 1]? =
      (delimit (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))))[d]? := by
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  have hgo := gateOff_encGate_le C hk
  have hp : gateOff C k + d < (gatesBits C).length := by omega
  rw [sacInput_gatesBit hp, ← List.getElem?_eq_getElem hp]
  dsimp only [gatesBits, gateOff]
  rw [encList_split_at _ _ hlt, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by
      rw [length_delimit]
      exact hd)]

/-- Inner framing flag `some true` at bit `q` of gate `k`. -/
@[scoped grind =]
public theorem sacInput_gateFrameFlag {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {q : ℕ}
    (hq : q < (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length) :
    (sacInput x C)[4 * x.length + 2 + 2 * (gateOff C k + 2 * q) + 1]? = some true := by
  rw [sacInput_gateFrame_getElem? hk (by omega), getElem?_delimit_two_mul hq]

/-- Inner framing terminator `some false` at the end of gate `k`. -/
@[scoped grind =]
public theorem sacInput_gateFrameEnd {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) :
    (sacInput x C)[4 * x.length + 2 +
      2 * (gateOff C k + 2 * (Circuit.encGate Unbounded.encOp
        (C.code.1[k]'(C.length_code_fst ▸ hk))).length) + 1]? = some false := by
  rw [sacInput_gateFrame_getElem? hk (by omega), getElem?_delimit_two_mul_length]

/-- Reading bit `q` of gate `k` via `sacGateBit`. -/
private theorem sacInput_gateBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {q : ℕ}
    (hq : q < (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length) :
    (sacInput x C)[sacGateBit x.length (gateOff C k) q]? =
      some (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk)))[q] := by
  have hidx : sacGateBit x.length (gateOff C k) q =
      4 * x.length + 2 + 2 * (gateOff C k + (2 * q + 1)) + 1 := by
    dsimp only [sacGateBit]
    omega
  rw [hidx, sacInput_gateFrame_getElem? hk (by omega), getElem?_delimit_two_mul_add_one hq,
    List.getElem?_eq_getElem hq]

/-- Unary opcode flag `some true` for step `j < op.toNat` of gate `k`. -/
@[scoped grind =]
public theorem sacInput_opTrue {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {j : ℕ}
    (hj : j < (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat) :
    (sacInput x C)[sacGateBit x.length (gateOff C k) (2 * j)]? = some true := by
  have hq : 2 * j <
      (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length := by
    enc_len [Circuit.encGate, Unbounded.encOp, Function.Embedding.coeFn_mk]
  rw [sacInput_gateBit hk hq, ← List.getElem?_eq_getElem hq]
  simp only [Circuit.encGate, encProd_apply, Unbounded.encOp, Function.Embedding.coeFn_mk]
  rw [List.getElem?_append_left (by enc_len),
    getElem?_delimit_two_mul (by
      simp only [encUnary_apply, List.length_replicate]
      exact hj)]

/-- Terminating `some false` bit at the end of gate `k`'s unary opcode. -/
public theorem sacInput_opFalse {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) :
    (sacInput x C)[sacGateBit x.length (gateOff C k)
      (2 * (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat)]? = some false := by
  have hq : 2 * (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat <
      (Circuit.encGate Unbounded.encOp (C.code.1[k]'(C.length_code_fst ▸ hk))).length := by
    enc_len [Circuit.encGate, Unbounded.encOp, Function.Embedding.coeFn_mk]
  rw [sacInput_gateBit hk hq, ← List.getElem?_eq_getElem hq]
  simp only [Circuit.encGate, encProd_apply, Unbounded.encOp, Function.Embedding.coeFn_mk]
  rw [List.getElem?_append_left (by enc_len)]
  simpa only [encUnary_apply, List.length_replicate] using
    getElem?_delimit_two_mul_length (encUnary (C.code.1[k]'(C.length_code_fst ▸ hk)).1.toNat)

/-- Wire offset of child `0` starts right after the unary opcode. -/
@[simp]
public theorem wireOff_zero (g : Unbounded.Op × List ℕ) :
    wireOff g 0 = 2 * g.1.toNat + 1 := by
  simp [wireOff]

/-- Recurrence advancing `wireOff g r` across child wire `r`. -/
@[scoped grind =]
public theorem wireOff_succ (g : Unbounded.Op × List ℕ) {r : ℕ} (hr : r < g.2.length) :
    wireOff g (r + 1) = wireOff g r + (2 * (encNat g.2[r]).length + 1) := by
  enc_len [wireOff, List.take_succ_eq_append_getElem hr, encList_append, List.append_nil]

/-- Every child wire offset fits within `(Circuit.encGate Unbounded.encOp g).length`. -/
public theorem wireOff_le (g : Unbounded.Op × List ℕ) (r : ℕ) :
    wireOff g r ≤ (Circuit.encGate Unbounded.encOp g).length := by
  have h : g.2 = g.2.take r ++ g.2.drop r := (List.take_append_drop r g.2).symm
  have hlen : (Circuit.encGate Unbounded.encOp g).length =
      wireOff g r + (encList encNat (g.2.drop r)).length := by
    simp only [Circuit.encGate, encProd_apply, Unbounded.encOp, Function.Embedding.coeFn_mk,
      wireOff, List.length_append, length_delimit, encUnary_apply, List.length_replicate]
    conv_lhs => rw [h]
    rw [encList_append, List.length_append]
    omega
  omega

scoped grind_pattern wireOff_le => wireOff g r

/-- The unary opcode length fits inside `(Circuit.encGate Unbounded.encOp g).length`. -/
public theorem encOp_length_le_encGate (g : Unbounded.Op × List ℕ) :
    2 * g.1.toNat + 1 ≤ (Circuit.encGate Unbounded.encOp g).length := by
  enc_len [Circuit.encGate, Unbounded.encOp, Function.Embedding.coeFn_mk]

/-- Framed bit-length of child wire `r` fits within `(Circuit.encGate Unbounded.encOp g).length`. -/
public theorem two_mul_encNat_child_le_encGate (g : Unbounded.Op × List ℕ) {r : ℕ}
    (hr : r < g.2.length) :
    2 * (encNat g.2[r]).length + 1 ≤ (Circuit.encGate Unbounded.encOp g).length := by
  have h1 := wireOff_succ g hr
  have h2 := wireOff_le g (r + 1)
  omega

/-- Monotonicity of `wireOff g`. -/
public theorem wireOff_mono (g : Unbounded.Op × List ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ g.2.length) : wireOff g a ≤ wireOff g b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have := wireOff_succ g (by omega : b < g.2.length)
      have := ih (by omega) (by omega)
      omega

private theorem sacInput_gateWire_getElem? {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r d : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hd : d < 2 * (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]).length + 1) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    (sacInput x C)[sacGateBit x.length (gateOff C k) (wireOff g r + d)]? =
      (delimit (encNat g.2[r]))[d]? := by
  intro g
  have hr' : r < g.2.length := hr
  have hd' : d < 2 * (encNat g.2[r]).length + 1 := hd
  have hwo1 := wireOff_succ g hr'
  have hwo2 := wireOff_le g (r + 1)
  have hq : wireOff g r + d < (Circuit.encGate Unbounded.encOp g).length := by omega
  rw [sacInput_gateBit hk hq, ← List.getElem?_eq_getElem hq]
  have hpre : (delimit (Unbounded.encOp g.1) ++ encList encNat (g.2.take r)).length =
      wireOff g r := by
    simp only [List.length_append, length_delimit, Unbounded.encOp, Function.Embedding.coeFn_mk,
      encUnary_apply, List.length_replicate, wireOff]
  simp only [Circuit.encGate, encProd_apply]
  rw [encList_split_at encNat g.2 hr, ← List.append_assoc, ← List.append_assoc, ← hpre,
    List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by enc_len)]

/-- Framing flag `some true` at bit `j` of child wire `r` of gate `k`. -/
@[scoped grind =]
public theorem sacInput_wireFlag {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {r : ℕ} (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    {j : ℕ} (hj : j < (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]).length) :
    (sacInput x C)[sacGateBit x.length (gateOff C k)
      (wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r + 2 * j)]? = some true := by
  rw [sacInput_gateWire_getElem? hk hr (by omega), getElem?_delimit_two_mul hj]

/-- Payload bit `j` of child wire `r` of gate `k`. -/
@[scoped grind =]
public theorem sacInput_wireBit {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {r : ℕ} (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    {j : ℕ} (hj : j < (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]).length) :
    (sacInput x C)[sacGateBit x.length (gateOff C k)
      (wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r + 2 * j + 1)]? =
      some (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r])[j] := by
  rw [show wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r + 2 * j + 1 =
      wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r + (2 * j + 1) by omega,
    sacInput_gateWire_getElem? hk hr (by omega),
    getElem?_delimit_two_mul_add_one hj, List.getElem?_eq_getElem hj]

/-- Terminating `some false` marker at the end of child wire `r` of gate `k`. -/
@[scoped grind =]
public theorem sacInput_wireEnd {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) {r : ℕ} (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length) :
    (sacInput x C)[sacGateBit x.length (gateOff C k)
      (wireOff (C.code.1[k]'(C.length_code_fst ▸ hk)) r +
        2 * (encNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]).length)]? = some false := by
  rw [sacInput_gateWire_getElem? hk hr (by omega), getElem?_delimit_two_mul_length]

/-! ### 2. Little-endian bit decoding, MSB-first stack frames, and proof-tree potential -/

/-- Bounds on intermediate accumulator and power-of-two registers while reading `encNat w`. -/
public theorem sacReadBits_bounds (w k : ℕ) (hk : k ≤ (encNat w).length) :
    ofBits ((encNat w).take k) ≤ w ∧ 2 ^ k ≤ 2 * (w + 1) := by
  refine ⟨(ofBits_take_le (encNat w) k).trans_eq (ofBits_encNat w), ?_⟩
  rw [encNat_apply, Nat.size_eq_bits_len] at hk
  exact ((Nat.pow_le_pow_right (by decide) hk).trans (Nat.two_pow_size_le w)).trans (by omega)

/-- MSB-first binary representation of a natural number on `BitStackSym` (`some b` for bits). -/
@[expose] public def natStackBits : ℕ → List BitStackSym
  | 0 => []
  | n + 1 => natStackBits ((n + 1) / 2) ++ [some (decide ((n + 1) % 2 = 1))]

/-- Length of `natStackBits m` equals `Nat.size m`. -/
@[simp]
public theorem length_natStackBits (m : ℕ) : (natStackBits m).length = Nat.size m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [natStackBits]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [natStackBits, List.length_append, List.length_singleton, ih _ hdiv,
        Nat.size_div_two_add_one (Nat.succ_ne_zero m)]

/-- Predicate picking out bit symbols (`some b`) as opposed to the frame delimiter `none`. -/
@[expose] public def isBitSym : BitStackSym → Prop
  | some _ => True
  | none => False

/-- MSB-first accumulator folding `BitStackSym` bit symbols back into a natural number. -/
@[expose] public def foldStackBits (acc : ℕ) : List BitStackSym → ℕ
  | [] => acc
  | some b :: l => foldStackBits (2 * acc + b.toNat) l
  | none :: _ => acc

private theorem foldStackBits_append (acc : ℕ) {l₁ l₂ : List BitStackSym}
    (hl₁ : ∀ s ∈ l₁, isBitSym s) :
    foldStackBits acc (l₁ ++ l₂) = foldStackBits (foldStackBits acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons s l₁ ih =>
    have hs : isBitSym s := hl₁ s (by simp)
    have hl : ∀ t ∈ l₁, isBitSym t := fun t ht => hl₁ t (by simp [ht])
    cases s with
    | none => exact hs.elim
    | some b => exact ih (2 * acc + b.toNat) hl

/-- Every symbol emitted by `natStackBits m` is a bit symbol (`some _`). -/
public theorem natStackBits_isBitSym (m : ℕ) : ∀ s ∈ natStackBits m, isBitSym s := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [natStackBits]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      intro s hs
      rw [natStackBits, List.mem_append, List.mem_singleton] at hs
      rcases hs with h | rfl
      · exact ih _ hdiv s h
      · trivial

/-- Folding `natStackBits m` from accumulator `0` recovers `m`. -/
@[simp, scoped grind =]
public theorem foldStackBits_natStackBits (m : ℕ) : foldStackBits 0 (natStackBits m) = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [natStackBits, foldStackBits]
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [natStackBits, foldStackBits_append 0 (natStackBits_isBitSym _), ih _ hdiv]
      simp only [foldStackBits]
      by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

/-- Accumulator monotonicity while folding bit symbols. -/
public theorem le_foldStackBits (acc : ℕ) {l : List BitStackSym} (hl : ∀ s ∈ l, isBitSym s) :
    acc ≤ foldStackBits acc l := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons s l ih =>
    have hs := hl s (by simp)
    have hl' : ∀ t ∈ l, isBitSym t := fun t ht => hl t (by simp [ht])
    cases s with
    | none => exact hs.elim
    | some b => exact (by omega : acc ≤ 2 * acc + b.toNat).trans (ih (2 * acc + b.toNat) hl')

/-- Pushdown stack encoding of pending `(wire, depth)` obligations separated by `none`. -/
@[expose] public def frameStack : List (ℕ × ℕ) → List BitStackSym
  | [] => []
  | (w, d) :: rest => natStackBits w ++ [none] ++ natStackBits d ++ [none] ++ frameStack rest

/-- Potential of the pending obligation stack. -/
@[expose] public def stackPot : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, d) :: rest => (2 ^ (d + 1) - 1) + stackPot rest

/-- Binary-tree proof-tree potential for active depth budget `d` and pending obligations `obs`. -/
@[expose] public def evalPot (d : ℕ) (obs : List (ℕ × ℕ)) : ℕ :=
  (2 ^ (d + 1) - 1) + stackPot obs

/-- Popping one pending obligation strictly decreases `evalPot`. -/
public theorem evalPot_pop_lt (d w' d' : ℕ) (obs' : List (ℕ × ℕ)) :
    evalPot d' obs' < evalPot d ((w', d') :: obs') := by
  have h2 : 2 ≤ 2 ^ (d + 1) := by
    simpa using Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (Nat.succ_pos d)
  simp only [evalPot, stackPot]
  omega

/-- Decrementing the active depth budget strictly decreases `evalPot`. -/
public theorem evalPot_dec_lt {d : ℕ} (hd0 : d ≠ 0) (obs : List (ℕ × ℕ)) :
    evalPot (d - 1) obs < evalPot d obs := by
  have hpow : 2 ^ (d - 1 + 1) < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpos : 1 ≤ 2 ^ (d - 1 + 1) := Nat.one_le_two_pow
  simp only [evalPot]
  omega

/-- Splitting a fan-in-2 conjunction into two `(d - 1)` sub-obligations strictly decreases
`evalPot`. -/
public theorem evalPot_split_lt {d : ℕ} (hd0 : d ≠ 0) (w1 : ℕ) (obs : List (ℕ × ℕ)) :
    evalPot (d - 1) ((w1, d - 1) :: obs) < evalPot d obs := by
  have hpow : 2 ^ (d + 1) = 2 ^ (d - 1 + 1) + 2 ^ (d - 1 + 1) := by
    rw [show d + 1 = (d - 1 + 1) + 1 by omega, pow_succ, Nat.mul_two]
  have hpos : 1 ≤ 2 ^ (d - 1 + 1) := Nat.one_le_two_pow
  simp only [evalPot, stackPot]
  omega

/-! ### 3. Circuit wire evaluation, depth, and `IsSemiUnboundedNNF` accessors -/

/-- Value of wire `w` of circuit `C` on input `x`. -/
@[expose] public def sacWireVal {n : ℕ} (C : Circuit Unbounded.signature n 1) (x : List Bool)
    (w : ℕ) : Bool :=
  (evalCode Unbounded.interpretation false x C.code.1).getD w false

/-- Depth of wire `w` in circuit `C` (0 outside the circuit's wires). -/
@[expose] public def sacWireDepth {n : ℕ} (C : Circuit Unbounded.signature n 1) (w : ℕ) : ℕ :=
  if h : w < n + C.size then C.program.wireDepths (Wire.ofNat w h) else 0

/-- Input wire `w < x.length` evaluates to input bit `x[w]`. -/
@[simp]
public theorem sacWireVal_input {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {w : ℕ} (hw : w < x.length) :
    sacWireVal C x w = x[w] := by
  rw [sacWireVal, getD_evalCode_of_lt _ _ _ _ hw, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hw, Option.getD_some]

/-- Gate `k` in `C.code.1` agrees with `(C.program.lines ⟨k, hk⟩).code`. -/
private theorem sacCode_getElem {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    C.code.1[k]'(C.length_code_fst ▸ hk) = (C.program.lines ⟨k, hk⟩).code := by
  have h := Program.code_eq_ofFn_lines C.program
  have hget : C.program.code[k]'(C.program.length_code.symm ▸ hk) =
      (C.program.lines ⟨k, hk⟩).code := by
    simp [h]
  exact hget

/-- The child-wire list length of encoded gate `k` equals its operator arity. -/
@[simp]
public theorem sacGate_length_snd {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length =
      Unbounded.signature.Arity (C.code.1[k]'(C.length_code_fst ▸ hk)).1 := by
  simp [sacCode_getElem C hk]

/-- Output wire depth is bounded by `C.depth`. -/
public theorem sacWireDepth_output_le {n : ℕ} (C : Circuit Unbounded.signature n 1) :
    sacWireDepth C (C.outputs 0).toNat ≤ C.depth := by
  rw [sacWireDepth, dite_eq_left (Wire.toNat_lt _), Wire.ofNat_toNat]
  change C.program.wireDepths (C.outputs 0) ≤
    Fin.foldl 1 (fun acc j => max acc (C.program.wireDepths (C.outputs j))) 0
  rw [Fin.foldl_max_eq_max_sup, Nat.zero_max]
  exact Finset.le_sup (f := fun j => C.program.wireDepths (C.outputs j)) (Finset.mem_univ 0)

/-- Every internal gate wire has strictly positive depth. -/
public theorem sacWireDepth_gate_pos {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) :
    0 < sacWireDepth C (n + k) := by
  have hlt : n + k < n + C.size := by omega
  rw [sacWireDepth, dite_eq_left hlt]
  have hof : Wire.ofNat (n + k) hlt = (Wire.gate ⟨k, hk⟩ : Wire n C.size) := by
    have h := Wire.ofNat_toNat (Wire.gate ⟨k, hk⟩ : Wire n C.size)
    simpa only [Wire.toNat_gate] using h
  rw [hof]
  exact C.program.depths_pos ⟨k, hk⟩

/-- Every child wire of gate `k` is in range and has strictly smaller depth than gate `k`. -/
public theorem sacWireDepth_child_lt {n : ℕ} (C : Circuit Unbounded.signature n 1) {k : ℕ}
    (hk : k < C.size) {r : ℕ} (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length) :
    let w := (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]
    w < n + C.size ∧ sacWireDepth C w < sacWireDepth C (n + k) := by
  have hline := sacCode_getElem C hk
  have har : r < Unbounded.signature.Arity (C.program.lines ⟨k, hk⟩).op := by
    simpa only [hline, Line.length_code_snd] using hr
  have hw_eq : (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r] =
      ((C.program.lines ⟨k, hk⟩).wires ⟨r, har⟩).toNat := by
    simp only [hline, Line.code, List.getElem_ofFn]
  have hw_lt : (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r] < n + C.size := by
    rw [hw_eq]
    exact Wire.toNat_lt _
  refine ⟨hw_lt, ?_⟩
  have hlt : n + k < n + C.size := by omega
  rw [sacWireDepth, dite_eq_left hw_lt, sacWireDepth, dite_eq_left hlt]
  have hofG : Wire.ofNat (n + k) hlt = (Wire.gate ⟨k, hk⟩ : Wire n C.size) := by
    have h := Wire.ofNat_toNat (Wire.gate ⟨k, hk⟩ : Wire n C.size)
    simpa only [Wire.toNat_gate] using h
  have hofC : Wire.ofNat (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r] hw_lt =
      (C.program.lines ⟨k, hk⟩).wires ⟨r, har⟩ := by
    simp only [hw_eq, Wire.ofNat_toNat]
  rw [hofG, hofC]
  exact C.program.wireDepths_lines_lt ⟨k, hk⟩ ⟨r, har⟩

private theorem sacWireVal_gate {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k : ℕ} (hk : k < C.size) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    sacWireVal C x (x.length + k) =
      Unbounded.interpretation g.1 fun a => g.2[a.val]?.elim false (sacWireVal C x) := by
  have hcode : Program.IsCodeFrom Unbounded.signature x.length 0 C.code.1 :=
    Program.isSome_ofCode_iff.mp (by
      rw [Circuit.code, Program.ofCode_code]
      rfl)
  have hlt : k < C.code.1.length := C.length_code_fst.symm ▸ hk
  exact getD_evalCode Unbounded.interpretation false x hcode (List.getElem?_eq_getElem hlt)

/-- Gate evaluation equation for a `.not` gate. -/
public theorem sacWireVal_gate_not {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k wi : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .not)
    (h0 : (C.code.1[k]'(C.length_code_fst ▸ hk)).2[0]? = some wi) :
    sacWireVal C x (x.length + k) = !sacWireVal C x wi := by
  have h := sacWireVal_gate (x := x) (C := C) hk
  dsimp only at h
  rw [h]
  generalize C.code.1[k]'(C.length_code_fst ▸ hk) = g at hop h0 ⊢
  rcases g with ⟨op, ws⟩
  dsimp only at hop h0 ⊢
  cases hop
  simp [h0]

/-- Gate evaluation characterization for an `.and m` gate. -/
public theorem sacWireVal_gate_and {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k m : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and m) :
    sacWireVal C x (x.length + k) = true ↔
      ∀ r < m, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]?.elim false (sacWireVal C x) = true := by
  have h := sacWireVal_gate (x := x) (C := C) hk
  dsimp only at h
  rw [h]
  generalize C.code.1[k]'(C.length_code_fst ▸ hk) = g at hop ⊢
  rcases g with ⟨op, ws⟩
  dsimp only at hop ⊢
  cases hop
  simp only [Unbounded.interpretation_and, decide_eq_true_eq]
  exact ⟨fun H r hr => H ⟨r, hr⟩, fun H a => H a.val a.isLt⟩

/-- Gate evaluation characterization for an `.or m` gate. -/
public theorem sacWireVal_gate_or {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k m : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m) :
    sacWireVal C x (x.length + k) = true ↔
      ∃ r < m, (C.code.1[k]'(C.length_code_fst ▸ hk)).2[r]?.elim false (sacWireVal C x) = true := by
  have h := sacWireVal_gate (x := x) (C := C) hk
  dsimp only at h
  rw [h]
  generalize C.code.1[k]'(C.length_code_fst ▸ hk) = g at hop ⊢
  rcases g with ⟨op, ws⟩
  dsimp only at hop ⊢
  cases hop
  simp only [Unbounded.interpretation_or, decide_eq_true_eq]
  exact ⟨fun ⟨a, ha⟩ => ⟨a.val, a.isLt, ha⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩

/-- In a semi-unbounded NNF circuit, every `.not` gate reads an input wire `< n`. -/
public theorem isSemiUnboundedNNF_not_child_lt {n : ℕ} {C : Circuit Unbounded.signature n 1}
    (hnnf : C.IsSemiUnboundedNNF) {k : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .not) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    g.2.length = 1 ∧ ∃ h0 : 0 < g.2.length, g.2[0]'h0 < n := by
  intro g
  have hline := sacCode_getElem C hk
  have hnnf_k := hnnf ⟨k, hk⟩
  have hop_line : (C.program.lines ⟨k, hk⟩).op = .not := by simpa [g, hline] using hop
  have hlen1 : g.2.length = 1 := by simp [g, hline, hop_line]
  refine ⟨hlen1, by omega, ?_⟩
  have hwi_eq : g.2[0]'(by omega) =
      ((C.program.lines ⟨k, hk⟩).wires ⟨0, by simp [hop_line]⟩).toNat := by
    simp [g, hline, Line.code]
  rw [hwi_eq]
  generalize C.program.lines ⟨k, hk⟩ = line at hop_line hnnf_k ⊢
  rcases line with ⟨op, wires⟩
  cases hop_line
  obtain ⟨i, hi⟩ := hnnf_k ⟨0, by simp⟩
  rw [hi, Wire.toNat_input]
  exact i.isLt

/-- In a semi-unbounded NNF circuit, every `.and m` gate has fan-in `m ≤ 2`. -/
public theorem isSemiUnboundedNNF_and_le_two {n : ℕ} {C : Circuit Unbounded.signature n 1}
    (hnnf : C.IsSemiUnboundedNNF) {k m : ℕ} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and m) : m ≤ 2 := by
  have hline := sacCode_getElem C hk
  have hnnf_k := hnnf ⟨k, hk⟩
  have hop_line : (C.program.lines ⟨k, hk⟩).op = .and m := by simpa [hline] using hop
  generalize C.program.lines ⟨k, hk⟩ = line at hop_line hnnf_k
  rcases line with ⟨op, wires⟩
  cases hop_line
  exact hnnf_k

end Cslib.Circuits.Boolean.VenkateswaranSAC1
