/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
import CslibFrontier.Computability.Circuit.Encoding.MapOp
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator.Subroutines
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator.UnboundedXor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Fan-in-2 De Morgan `CircuitValue` corollaries in `O(√(g log g) + log |enc|)` space

Embeds canonical fan-in-2 De Morgan circuits (`Cslib.Complexity.CircuitValue`) into
unbounded-fan-in `{NOT, AND, OR, XOR}` circuits via `embedDeMorganInstance` in deterministic
logspace, transferring `Evaluator.UnboundedXor`'s bounds following [Shalunov2025].
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Evaluator
open _root_.Turing _root_.Turing.MultiTapeTM

/-- Mapping a De Morgan circuit instance into `UnboundedXorCircuitValueInstance` preserves output
and exact gate count. -/
@[expose] def embedDeMorganInstance (x : CircuitValueInstance) :
    UnboundedXorCircuitValueInstance where
  arity := x.arity
  circuit := x.circuit.mapOp deMorganToUnboundedXor
  input := x.input

private theorem computableInLogSpace_embedDeMorganInstance :
    ComputableInLogSpace embedDeMorganInstance encCircuitValue encUnboundedXorCircuitValue := by
  have hop : ComputableInLogSpace deMorganToUnboundedXor Boolean.encOp Unbounded.encExtOp :=
    .of_finite _
  let mapCode : List (Boolean.Op × List ℕ) × List ℕ →
      List (Unbounded.ExtOp × List ℕ) × List ℕ :=
    fun p => (p.1.map fun g => (deMorganToUnboundedXor g.1, g.2), p.2)
  let mapCirc : ℕ × (List (Boolean.Op × List ℕ) × List ℕ) →
      ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ) :=
    fun p => (p.1, mapCode p.2)
  have hcode : ComputableInLogSpace mapCode
      (encProd (encList Boolean.encGate) (encList encNat))
      (Circuit.encCode Unbounded.encExtOp) := by fun_prop
  have hcirc : ComputableInLogSpace mapCirc
      (encProd encUnary (encProd (encList Boolean.encGate) (encList encNat)))
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) := by fun_prop
  have hinner : ComputableInLogSpace
      (fun p : (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) × List Bool => (mapCirc p.1, p.2))
      (encProd (encProd encUnary (encProd (encList Boolean.encGate) (encList encNat))) encBits)
      (encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) encBits) := by fun_prop
  refine (hinner.comp (ComputableInLogSpace.of_eq
    (f := fun x : CircuitValueInstance =>
      ((x.arity, (x.circuit.code.1, x.circuit.code.2)), List.ofFn x.input))
    (encIn := encCircuitValue) fun _ => rfl)).congr fun x => ?_
  change encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) encBits
    ((x.arity, (x.circuit.mapOp deMorganToUnboundedXor).code), List.ofFn x.input) = _
  rw [Circuit.code_mapOp]
  rfl

private theorem length_embedDeMorganInstance_le (x : CircuitValueInstance) :
    (encUnboundedXorCircuitValue (embedDeMorganInstance x)).length ≤
      12 * (encCircuitValue x).length + 12 := by
  have hlist : ∀ gs : List (Boolean.Op × List ℕ),
      (encList (Circuit.encGate Unbounded.encExtOp)
        (gs.map fun g => (deMorganToUnboundedXor g.1, g.2))).length ≤
        12 * (encList Boolean.encGate gs).length := by
    intro gs
    induction gs with
    | nil => simp
    | cons g rest ih =>
      have hop : (deMorganToUnboundedXor g.1).toNat ≤ 8 := by
        rcases g.1 with (_ | _) | _ | _ | _ <;> decide
      have hg : (Circuit.encGate Unbounded.encExtOp (deMorganToUnboundedXor g.1, g.2)).length ≤
          (Boolean.encGate g).length + 16 := by
        enc_len [Circuit.encGate, Boolean.encGate, Unbounded.encExtOp, Boolean.encOp,
          Function.Embedding.coeFn_mk, encUnary_apply, List.length_replicate]
      have hpos : 1 ≤ (Boolean.encGate g).length := by
        enc_len [Boolean.encGate, Circuit.encGate]
      rw [List.map_cons, encList_cons, encList_cons, List.length_append, List.length_append,
        length_delimit, length_delimit]
      omega
  rcases x with ⟨n, circ, inp⟩
  have hl := hlist circ.code.1
  change (encProd (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) encBits
    ((n, (circ.mapOp deMorganToUnboundedXor).code), List.ofFn inp)).length ≤ _
  rw [Circuit.code_mapOp, encCircuitValue_apply]
  simp only [Circuit.encCode, Boolean.encCode, length_encProd]
  dsimp only [Boolean.encGate] at hl
  omega

/-- **De Morgan circuit evaluation in `O(√(g log g) + log |enc|)` space** (following
[Shalunov2025]): every canonical fan-in-2 De Morgan circuit of size `g`
(`Cslib.Complexity.CircuitValue`) can be evaluated deterministically on a native `MultiTapeTM` in
space `O(√(g · (⌊log₂ g⌋ + 1)) + ⌊log₂ |enc(c, x)|⌋ + 1)`. -/
theorem computableInSpace_eval_circuitValue :
    ∃ time c, ComputableInTimeAndSpace
      (fun x : CircuitValueInstance =>
        x.circuit.eval Boolean.interpretation x.input 0)
      encCircuitValue encBool time
      (fun x => c * (Nat.sqrt (x.circuit.size * (Nat.log2 x.circuit.size + 1)) +
        Nat.log2 (encCircuitValue x).length + 1)) := by
  obtain ⟨tf, cf, hf⟩ := computableInLogSpace_embedDeMorganInstance
  obtain ⟨tg, cg, hg⟩ := computableInSpace_eval_unboundedXorCircuit
  obtain ⟨cc, hcomp⟩ := hf.comp_space hg
  have hfn : (fun x : CircuitValueInstance =>
        x.circuit.eval Boolean.interpretation x.input 0) =
      (fun x : UnboundedXorCircuitValueInstance =>
        x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0) ∘
        embedDeMorganInstance :=
    funext fun x => (congrFun (Circuit.eval_mapOp (φ := deMorganToUnboundedXor)
      (I := Boolean.interpretation) (J := Unbounded.extInterpretation (modGate 2))
      x.circuit x.input) 0).symm
  rw [hfn]
  refine ⟨_, cc * (cf + 7 * cg + 20), hcomp.mono (fun _ => le_rfl) fun x => ?_⟩
  have hlen := length_embedDeMorganInstance_le x
  set L := (encCircuitValue x).length
  set M := (encUnboundedXorCircuitValue (embedDeMorganInstance x)).length
  have hlogM : Nat.log2 M ≤ Nat.log2 L + 6 := by
    have hL : L < 2 ^ (Nat.log2 L + 1) := Nat.lt_log2_self
    have hpow : 2 ^ (Nat.log2 L + 6 + 1) = 2 ^ (Nat.log2 L + 1) * 64 := by
      rw [Nat.add_right_comm, pow_add]
      rfl
    rcases Nat.eq_zero_or_pos M with hM | hM
    · simp [hM]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt hM.ne').mpr (by
        dsimp only [M, L] at hlen hpow hL ⊢
        omega))
  have hencL : (encNat (L + 1)).length ≤ Nat.log2 L + 2 := length_encNat_le_log2_add_two le_rfl
  have hencM : (encNat (M + 1)).length ≤ Nat.log2 L + 8 :=
    (length_encNat_le_log2_add_two le_rfl).trans (by omega)
  rw [show (embedDeMorganInstance x).circuit.size = x.circuit.size from rfl, Nat.mul_assoc]
  refine Nat.mul_le_mul_left cc ?_
  nlinarith

/-- **Class-level `DSPACE(√(L log L))` upper bound on canonical De Morgan `CircuitValue`**
(following [Shalunov2025]):
`CircuitValue ∈ DSPACE encCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1)))`. -/
theorem circuitValue_mem_DSPACE_sqrt :
    CircuitValue ∈ DSPACE encCircuitValue (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) :=
  mem_DSPACE_sqrt_of_eval encCircuitValue CircuitValue
    (fun x => x.circuit.eval Boolean.interpretation x.input 0)
    (fun x => x.circuit.size) (fun _ => mem_CircuitValue)
    (fun x => by
      have h1 :
          x.circuit.size ≤ (encProd encUnary Boolean.encCode (x.arity, x.circuit.code)).length :=
        Circuit.size_le_length_encCircuit (σ := Boolean.signature) (m := 1) Boolean.encOp
          ⟨x.arity, x.circuit⟩
      rw [encCircuitValue_apply, length_encProd]
      dsimp only
      omega)
    computableInSpace_eval_circuitValue

end Cslib.Complexity.UnboundedCircuitSpace
