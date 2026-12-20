/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.O2P.RenWilliams.UniversalGen.Code
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Computability of `rwGenCode`

This module proves that the universal De Morgan truth-table generator code `(n, N) ↦ rwGenCode n N`
is computable in polynomial time when `(n, N)` is given in unary (`encProd encUnary encUnary`) and
the circuit code is output in standard binary-wire `encCode` format.

## Main results

* `Cslib.Complexity.RenWilliams.computableInPolyTime_rwGenCode`: polynomial-time computability of
  `(n, N) ↦ rwGenCode n N`.

## Implementation notes

Evaluation-block input tuples `(n, N, idx)` are represented as the private unary-encoded structure
`RWIdxIn` via `enc_structure`, and wire-layout and gate-block builders are certified polymorphically
as local `fun_prop` rules so `polytime` discharges block builders without nested `encProd`
projections, converting wire indices from unary to binary via `unary_to_binary` only at gate
emission.
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Structured unary input domain -/

/-- Unary parameters `(n, N, idx)` for one input assignment evaluation block `rwIdxGates`. -/
private structure RWIdxIn where
  /-- Input length `n`. -/
  n : ℕ
  /-- Half-table size `N`. -/
  N : ℕ
  /-- Truth-table input assignment index `idx`. -/
  idx : ℕ

private enc_structure encRWIdxIn : RWIdxIn where
  n : encUnary, N : encUnary, idx : encUnary

/-! ### 2. Polymorphic unary wire-layout and gate-combinator certificates -/

variable {α : Type} {encIn : α ↪ List Bool}

@[local fun_prop]
private theorem rwGateBudget_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwGateBudget (n a) (N a)) encIn encUnary := by
  polytime [rwGateBudget]

@[local fun_prop]
private theorem rwNumWires_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwNumWires (n a) (N a)) encIn encUnary := by
  polytime [rwNumWires]

@[local fun_prop]
private theorem rwNumEqSlots_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwNumEqSlots (n a) (N a)) encIn encUnary := by
  polytime [rwNumEqSlots]

@[local fun_prop]
private theorem rwEvalBase_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwEvalBase (n a) (N a)) encIn encUnary := by
  polytime [rwEvalBase, rwEqBase]

@[local fun_prop]
private theorem rwGateBlockLen_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwGateBlockLen (n a) (N a)) encIn encUnary := by
  polytime [rwGateBlockLen]

@[local fun_prop]
private theorem rwIdxBlockLen_pt {n N : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary) :
    ComputableInPolyTime (fun a => rwIdxBlockLen (n a) (N a)) encIn encUnary := by
  polytime [rwIdxBlockLen]

@[local fun_prop]
private theorem rwIdxStart_pt {n N idx : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun a => rwIdxStart (n a) (N a) (idx a)) encIn encUnary := by
  polytime [rwIdxStart]

@[local fun_prop]
private theorem rwValWire_pt {n N idx u : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary) (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun a => rwValWire (n a) (N a) (idx a) (u a)) encIn encUnary := by
  polytime [rwValWire]

@[local fun_prop]
private theorem rwEqWire_pt {n N slot u : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hslot : ComputableInPolyTime slot encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun a => rwEqWire (n a) (N a) (slot a) (u a)) encIn encUnary := by
  polytime [rwEqWire, rwEqBase]

@[local fun_prop]
private theorem rwSlotBitBase_pt {n slot : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hslot : ComputableInPolyTime slot encIn encUnary) :
    ComputableInPolyTime (fun a => rwSlotBitBase (n a) (slot a)) encIn encUnary := by
  polytime [rwSlotBitBase]

@[local fun_prop]
private theorem mkGate1_pt (op : Op) {x : α → ℕ}
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a => (op, [x a])) encIn encGate := by
  have _ := unary_to_binary.comp hx
  polytime

@[local fun_prop]
private theorem mkGate2_pt (op : Op) {x y : α → ℕ}
    (hx : ComputableInPolyTime x encIn encUnary) (hy : ComputableInPolyTime y encIn encUnary) :
    ComputableInPolyTime (fun a => (op, [x a, y a])) encIn encGate := by
  have _ := unary_to_binary.comp hx
  have _ := unary_to_binary.comp hy
  polytime

@[local fun_prop]
private theorem rwMuxGates_pt {s sel lo hi : α → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary) (hsel : ComputableInPolyTime sel encIn encUnary)
    (hlo : ComputableInPolyTime lo encIn encUnary) (hhi : ComputableInPolyTime hi encIn encUnary) :
    ComputableInPolyTime (fun a => rwMuxGates (s a) (sel a) (lo a) (hi a))
      encIn (encList encGate) := by
  unfold rwMuxGates
  fun_prop

@[local fun_prop]
private theorem rwOpGates_pt {st op0 op1 op2 vA vB : α → ℕ}
    (hst : ComputableInPolyTime st encIn encUnary) (h0 : ComputableInPolyTime op0 encIn encUnary)
    (h1 : ComputableInPolyTime op1 encIn encUnary) (h2 : ComputableInPolyTime op2 encIn encUnary)
    (hvA : ComputableInPolyTime vA encIn encUnary) (hvB : ComputableInPolyTime vB encIn encUnary) :
    ComputableInPolyTime (fun a => rwOpGates (st a) (op0 a) (op1 a) (op2 a) (vA a) (vB a))
      encIn (encList encGate) := by
  unfold rwOpGates
  fun_prop

@[local fun_prop]
private theorem rwEqGates_pt {N n start base u : α → ℕ}
    (hN : ComputableInPolyTime N encIn encUnary) (hn : ComputableInPolyTime n encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encUnary)
    (hbase : ComputableInPolyTime base encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun a => rwEqGates (N a) (n a) (start a) (base a) (u a))
      encIn (encList encGate) := by
  unfold rwEqGates
  exact mapWithInput (by polytime)
    (mkGate2_pt .and (by polytime [rwConstTrue]) (by polytime [rwInLit]))

@[local fun_prop]
private theorem rwSelectGates_pt {n N idx slot limit start : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hN : ComputableInPolyTime N encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hslot : ComputableInPolyTime slot encIn encUnary)
    (hlimit : ComputableInPolyTime limit encIn encUnary)
    (hstart : ComputableInPolyTime start encIn encUnary) :
    ComputableInPolyTime
      (fun a => rwSelectGates (n a) (N a) (idx a) (slot a) (limit a) (start a))
      encIn (encList encGate) := by
  unfold rwSelectGates
  refine flatMapWithInput (by polytime) ?_
  exact cons' (mkGate2_pt .and (by polytime) (by polytime [rwConstFalse]))
    (cons' (mkGate2_pt .or (by polytime [rwConstFalse]) (by polytime)) (const []))

/-! ### 3. Gate-block builder certificates -/

private theorem rwEqBlock_pt :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwEqBlock p.1 p.2)
      (encProd encUnary encUnary) (encList encGate) := by
  unfold rwEqBlock
  refine flatMapWithInput (by polytime) ?_
  refine flatMapWithInput (by polytime) ?_
  unfold rwEqBase
  fun_prop

private theorem rwSimGateGates_pt :
    ComputableInPolyTime (fun p : RWIdxIn × ℕ => rwSimGateGates p.1.n p.1.N p.1.idx p.2)
      (encProd encRWIdxIn encUnary) (encList encGate) := by
  unfold rwSimGateGates
  fun_prop

private theorem rwIdxGates_pt :
    ComputableInPolyTime (fun q : RWIdxIn => rwIdxGates q.n q.N q.idx)
      encRWIdxIn (encList encGate) := by
  have hinit : ComputableInPolyTime
      (fun q : RWIdxIn => (List.range q.n).map fun r => (Op.const (q.idx.testBit r), ([] : List ℕ)))
      encRWIdxIn (encList encGate) := by
    refine mapWithInput (by polytime) ?_
    have hop : ComputableInPolyTime (fun r : RWIdxIn × ℕ => Op.const (r.1.idx.testBit r.2))
        (encProd encRWIdxIn encUnary) encOp :=
      (ite' (encMid := encOp) (unary_testBit' (encRWIdxIn_idx_polyTime (fst _ _)) (snd _ _))
        (const (.const true)) (const (.const false))).of_enc_eq
        fun r => by cases r.1.idx.testBit r.2 <;> simp
    exact (hop.prod (const [])).of_enc_eq fun _ => rfl
  unfold rwIdxGates
  exact listAppend' (listAppend' hinit (flatMapWithInput (by polytime) rwSimGateGates_pt))
    (by polytime)

/-! ### 4. End-to-end polynomial-time computability of `rwGenCode` -/

/-- `(n, N) ↦ rwGenCode n N` is computable in polynomial time from unary inputs `(n, N)`. -/
theorem computableInPolyTime_rwGenCode :
    ComputableInPolyTime (fun p : ℕ × ℕ => rwGenCode p.1 p.2)
      (encProd encUnary encUnary) encCode := by
  have hneg : ComputableInPolyTime (fun p : ℕ × ℕ => rwNegBlock p.2)
      (encProd encUnary encUnary) (encList encGate) := by
    unfold rwNegBlock
    exact mapWithInput (by polytime) (mkGate1_pt .not (snd _ _))
  have heval : ComputableInPolyTime (fun p : ℕ × ℕ => rwEvalBlock p.1 p.2)
      (encProd encUnary encUnary) (encList encGate) := by
    unfold rwEvalBlock
    have hp := fst (encProd encUnary encUnary) encUnary
    exact flatMapWithInput (by polytime)
      (ComputableInPolyTime.comp' (f := fun r : RWIdxIn => rwIdxGates r.n r.N r.idx)
        (g := fun p : (ℕ × ℕ) × ℕ =>
          let q := p.1
          RWIdxIn.mk q.1 q.2 p.2)
        rwIdxGates_pt (encRWIdxIn_mk_polyTime hp.fst' hp.snd' (snd _ _)))
  have houts : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (2 * p.2)).map fun idx => rwOutWire p.1 p.2 idx)
      (encProd encUnary encUnary) (encList encNat) :=
    mapWithInput (by polytime) (unary_to_binary.comp (by polytime))
  unfold rwGenCode
  exact ((listAppend' (listAppend' (listAppend' (const _) hneg) rwEqBlock_pt) heval).prod
    houts).of_enc_eq fun _ => rfl

end Cslib.Complexity.RenWilliams
