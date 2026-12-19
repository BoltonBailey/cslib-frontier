/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval
public import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Protocol

/-!
# Inductive Wire-Sharing Invariant and Output Reconstruction for Two-Party GMW

This module proves additive wire-sharing invariant preservation (`GMWState.WireInv`) and
exact output reconstruction (`gmwState_reconstructOutput_eq`) across arbitrary De Morgan Boolean
circuits `C_circ : Circuit Boolean.signature (2 * n) (2 * k)` for
`CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Protocol` (`gmwHybrid`).

All results are **original library infrastructure** (no cited theorem endpoints), extending the
single-gate algebraic identities in `GMW2PC.Protocol` (`xor_inputShare`, `xor_mulShare_and`,
`xor_mulShare_or`) across full gate transitions (`stepLocalGate` and `stepFinishMulGate`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWState.WireInv`: inductive additive wire-sharing invariant
  up to `ctrl.gateDone ≤ C_circ.size` linking `(wireShare0, wireShare1)` to
  `C_circ.program.trace Boolean.interpretation`.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWState.WireInv.wireShare_xor_eq`: XOR reconstruction of any
  wire below `ctrl.gateDone`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.gmwState_reconstructOutput_eq`: exact output-bit reconstruction
  equal to `MPC.circuitFunctionality 2 n k C_circ` once `ctrl.gateDone = C_circ.size`.
* `Cslib.Crypto.Protocols.UC.GMW2PC.wireInv_stepLocalGate`: preservation under `stepLocalGate`
  (`.const` and `.not`).
* `Cslib.Crypto.Protocols.UC.GMW2PC.wireInv_stepFinishMulGate`: preservation under
  `stepFinishMulGate` (`.and` and `.or`) for valid OT deliveries.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Crypto
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-- Inductive additive wire-sharing invariant up to `ctrl.gateDone ≤ C_circ.size`: once both
inputs and input-sharing masks are present, `(wireShare0, wireShare1)` reconstructs
`C_circ.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x)` on every input wire
and every completed gate `< ctrl.gateDone`. -/
structure GMWState.WireInv {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (x : Fin 2 → BitString n) (s : GMWState n C_circ.size) : Prop where
  /-- Party `0` submitted `x 0`. -/
  input0 : s.inputs 0 = some (x 0)
  /-- Party `1` submitted `x 1`. -/
  input1 : s.inputs 1 = some (x 1)
  /-- Party `0`'s input-sharing mask `m₀` is present. -/
  mask0 : (s.ctrl.inMask 0).isSome = true
  /-- Party `1`'s input-sharing mask `m₁` is present. -/
  mask1 : (s.ctrl.inMask 1).isSome = true
  /-- Completed gate cursor stays within `C_circ.size`. -/
  gateDone_le : s.ctrl.gateDone ≤ C_circ.size
  /-- Every completed gate `< ctrl.gateDone` reconstructs `C_circ.program.eval`. -/
  gate_xor_eq : ∀ g : Fin C_circ.size, g.val < s.ctrl.gateDone →
    xor ((s.gateShare0 g).getD false) ((s.gateShare1 g).getD false) =
      C_circ.program.eval Boolean.interpretation (BitString.blocksEquiv.symm x) g

/-- Wire-sharing invariant implies `xor (s.wireShare0 w) (s.wireShare1 w)` equals the circuit
trace at every wire `w` below `s.ctrl.gateDone`. -/
theorem GMWState.WireInv.wireShare_xor_eq {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x) (w : Wire (2 * n) C_circ.size)
    (hw : ∀ g, w = .gate g → g.val < s.ctrl.gateDone) :
    xor (s.wireShare0 w) (s.wireShare1 w) =
      C_circ.program.trace Boolean.interpretation (BitString.blocksEquiv.symm x) w := by
  cases w with
  | input idx =>
    obtain ⟨m₀, hm₀⟩ := Option.isSome_iff_exists.mp h.mask0
    obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.mp h.mask1
    simp only [wireShare0_input, wireShare1_input, h.input0, h.input1, hm₀, hm₁]
    exact xor_inputShare x m₀ m₁ idx
  | gate g =>
    exact h.gate_xor_eq g (hw g rfl)

/-- Once all gates have finished (`s.ctrl.gateDone = C_circ.size`), `GMWState.WireInv` yields
exact output reconstruction equal to `circuitFunctionality 2 n k C_circ x i`. -/
theorem gmwState_reconstructOutput_eq {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hdone : s.ctrl.gateDone = C_circ.size) (i : Fin 2) :
    s.reconstructOutput C_circ i = circuitFunctionality 2 n k C_circ x i := by
  funext j
  have hlt : ∀ g : Fin C_circ.size,
      C_circ.outputs (finProdFinEquiv (i, j)) = .gate g → g.val < s.ctrl.gateDone :=
    fun g _ => Nat.lt_of_lt_of_eq g.isLt hdone.symm
  simpa [GMWState.reconstructOutput, circuitFunctionality, BitString.block, Circuit.eval] using
    h.wireShare_xor_eq (C_circ.outputs (finProdFinEquiv (i, j))) hlt

private theorem line_eval_eq_of_wireInv {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hlt : s.ctrl.gateDone < C_circ.size) :
    let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
    Boolean.interpretation (C_circ.program.lines g).op
      (fun j => xor (s.wireShare0 ((C_circ.program.lines g).wires j))
        (s.wireShare1 ((C_circ.program.lines g).wires j))) =
      C_circ.program.eval Boolean.interpretation (BitString.blocksEquiv.symm x) g := by
  intro g
  rw [← Program.lines_eval]
  dsimp only [Line.eval]
  congr 1
  funext j
  have hrec := h.wireShare_xor_eq ((C_circ.program.lines g).wires j)
    (fun g' hwg => Program.lt_of_lines_wires_eq_gate C_circ.program g j g' hwg)
  rw [hrec]
  cases hw : (C_circ.program.lines g).wires j <;>
    simp only [Function.comp_apply, Wire.elim, Program.trace_gateWire,
      Program.gateFunction_apply, hw]
  rfl

private theorem wireInv_update_gate {n k : ℕ}
    {C_circ : Circuit Boolean.signature (2 * n) (2 * k)} {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hlt : s.ctrl.gateDone < C_circ.size) {c₀ c₁ : Bool} {s' : GMWState n C_circ.size}
    (h0 : s'.inputs 0 = s.inputs 0) (h1 : s'.inputs 1 = s.inputs 1)
    (hgd : s'.ctrl.gateDone = s.ctrl.gateDone + 1) (hmask : s'.ctrl.inMask = s.ctrl.inMask)
    (hs0 : s'.gateShare0 = Function.update s.gateShare0 ⟨s.ctrl.gateDone, hlt⟩ (some c₀))
    (hs1 : s'.gateShare1 = Function.update s.gateShare1 ⟨s.ctrl.gateDone, hlt⟩ (some c₁))
    (heq : xor c₀ c₁ = C_circ.program.eval Boolean.interpretation
      (BitString.blocksEquiv.symm x) ⟨s.ctrl.gateDone, hlt⟩) :
    s'.WireInv C_circ x := by
  let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
  refine ⟨h0 ▸ h.input0, h1 ▸ h.input1, hmask ▸ h.mask0, hmask ▸ h.mask1, hgd ▸ hlt,
    fun g' hg' => ?_⟩
  rw [hgd] at hg'
  by_cases heqg : g' = g
  · subst heqg
    simpa [g, hs0, hs1] using heq
  · rw [hs0, hs1]
    simpa [g, Function.update_of_ne heqg] using
      h.gate_xor_eq g' (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hg') fun hv => heqg (Fin.ext hv))

/-- `stepLocalGate` preserves `GMWState.WireInv` on every `.const` and `.not` gate (and is a
no-op on binary gates). -/
theorem wireInv_stepLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hlt : s.ctrl.gateDone < C_circ.size) :
    (stepLocalGate C_circ s hlt).WireInv C_circ x := by
  let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
  have hline := line_eval_eq_of_wireInv h hlt
  dsimp only [stepLocalGate]
  cases hln : C_circ.program.lines g with
  | mk op ws =>
    cases op with
    | const b =>
      refine wireInv_update_gate h hlt rfl rfl rfl rfl rfl rfl ?_
      rw [← hline, hln]
      simp [Boolean.interpretation]
    | not =>
      refine wireInv_update_gate h hlt rfl rfl rfl rfl rfl rfl ?_
      rw [← hline, hln]
      simp only [Boolean.interpretation]
      cases s.wireShare0 (ws 0) <;> cases s.wireShare1 (ws 0) <;> rfl
    | and | or => exact h

/-- `stepFinishMulGate` with valid OT deliveries `(xor r (a₀ && b₁), xor sc (a₁ && b₀))`
advances and preserves `GMWState.WireInv` on `.and` and `.or` gates. -/
theorem wireInv_stepFinishMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) {x : Fin 2 → BitString n}
    {s : GMWState n C_circ.size} (h : s.WireInv C_circ x)
    (hlt : s.ctrl.gateDone < C_circ.size) {op : BinaryGate}
    {w₀ w₁ : Wire (2 * n) C_circ.size}
    (hbw : binaryWires (C_circ.program.lines ⟨s.ctrl.gateDone, hlt⟩) = some (op, w₀, w₁)) :
    let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
    let masks := (s.gateMasks g).getD ⟨false, false⟩
    let t₀ := xor masks.fstBit (s.wireShare0 w₀ && s.wireShare1 w₁)
    let t₁ := xor masks.sndBit (s.wireShare1 w₀ && s.wireShare0 w₁)
    (stepFinishMulGate s g op w₀ w₁ (some (.delivered t₀)) (some (.delivered t₁))).WireInv
      C_circ x := by
  intro g masks t₀ t₁
  have hline := line_eval_eq_of_wireInv h hlt
  dsimp only [stepFinishMulGate]
  refine wireInv_update_gate h hlt rfl rfl rfl rfl rfl rfl ?_
  rw [← hline]
  cases hln : C_circ.program.lines g with
  | mk op₀ ws₀ =>
    change binaryWires (C_circ.program.lines g) = some (op, w₀, w₁) at hbw
    rw [hln] at hbw
    cases op₀ <;> simp only [binaryWires_const, binaryWires_not, binaryWires_and, binaryWires_or,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hbw
    · rcases hbw with ⟨rfl, rfl, rfl⟩
      exact xor_mulShare_and _ _ _ _ _ _
    · rcases hbw with ⟨rfl, rfl, rfl⟩
      exact xor_mulShare_or _ _ _ _ _ _

end Cslib.Crypto.Protocols.UC.GMW2PC
