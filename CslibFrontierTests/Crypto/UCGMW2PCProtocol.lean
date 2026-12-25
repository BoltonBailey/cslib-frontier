/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCompleteness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.MultiOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.EquivCore
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Completeness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.HComMulSound
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimBothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimOneCorrupt
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd
import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState -- shake: keep

/-!
# UC GMW 2PC, receiver AND, OT-completeness malicious GMW, and helper OT tests
-/

set_option linter.privateModule false

/-!
## Behavioral tests for `UC.GMW2PC` hybrid protocol and active-OT separation

Tests concrete Boolean circuit evaluation (`andCircuit`, 4-gate `xorCircuit`, asymmetric
distinct-output `asymAndNotCircuit`), additive wire-share stepping (`stepLocalGate`,
`stepPrepMulGate`, `stepFinishMulGate`), `readView` honesty boundaries, repeated and out-of-order
request no-ops, symmetric mid-gate OT abort behavior, and the `C = {1}` active deadlock.
-/
namespace CslibFrontierTests.Crypto.UCGMW2PCProtocol

open Cslib Cslib.Circuits Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-- Helper packing two single-bit party inputs into `Fin 2 → BitString 1`. -/
private def pairBit (a b : Bool) : Fin 2 → BitString 1 :=
  fun i _ => if i = 0 then a else b

/-- 2-gate asymmetric circuit delivering distinct outputs per party: party `0` gets `a ∧ b`
(gate `0`), party `1` gets `¬(a ∧ b)` (gate `1`). -/
private def asymAndNotCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 2
  program :=
    let w0 : Wire (2 * 1) 0 := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) 0 := .input (finProdFinEquiv (1, 0))
    let p1 : Program Boolean.signature (2 * 1) 1 :=
      Program.empty.gate ⟨Boolean.Op.and, fun j => if j = 0 then w0 else w1⟩
    p1.gate ⟨Boolean.Op.not, fun _ => .gate 0⟩
  outputs := fun outIdx =>
    if (finProdFinEquiv.symm outIdx).1 = 0 then .gate 0 else .gate 1

/-- 4-gate De Morgan XOR circuit `(a ∨ b) ∧ ¬(a ∧ b)`. -/
private def xorCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 4
  program :=
    let w0 : Wire (2 * 1) 0 := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) 0 := .input (finProdFinEquiv (1, 0))
    let p1 : Program Boolean.signature (2 * 1) 1 :=
      Program.empty.gate ⟨Boolean.Op.or, fun j => if j = 0 then w0 else w1⟩
    let p2 : Program Boolean.signature (2 * 1) 2 :=
      p1.gate ⟨Boolean.Op.and, fun j => if j = 0 then w0.castSucc else w1.castSucc⟩
    let p3 : Program Boolean.signature (2 * 1) 3 :=
      p2.gate ⟨Boolean.Op.not, fun _ => .gate 1⟩
    p3.gate ⟨Boolean.Op.and, fun j => if j = 0 then .gate 0 else .gate 2⟩
  outputs := fun _ => .gate 3

-- `andCircuit` computes Boolean conjunction for both parties on all four input pairs.
example (a b : Bool) (i : Fin 2) :
    circuitFunctionality 2 1 1 andCircuit (pairBit a b) i 0 = (a && b) := by
  cases a <;> cases b <;> fin_cases i <;> rfl

-- Stepping `xorCircuit` gate-by-gate using `stepPrepMulGate`, `stepFinishMulGate`, and
-- `stepLocalGate` reconstructs `a ⊕ b` for every input pair and mask pair.
example (a b m₀ m₁ : Bool) (i : Fin 2) :
    let w0 : Wire (2 * 1) xorCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) xorCircuit.size := .input (finProdFinEquiv (1, 0))
    let g0 : Fin xorCircuit.size := ⟨0, by decide⟩
    let g1 : Fin xorCircuit.size := ⟨1, by decide⟩
    let g2 : Fin xorCircuit.size := ⟨2, by decide⟩
    let g3 : Fin xorCircuit.size := ⟨3, by decide⟩
    let st0 : GMWState 1 xorCircuit.size :=
      { ctrl := { inMask := fun p => some fun _ => if p = 0 then m₀ else m₁ }
        inputs := fun p => some fun _ => if p = 0 then a else b }
    let p0 := stepPrepMulGate st0 g0 w0 w1 true false
    let t00 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st0.wireShare1 w1)
    let t01 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st0.wireShare1 w0)
    let st1 := stepFinishMulGate p0 g0 .or w0 w1
      (some (.delivered t00)) (some (.delivered t01))
    let p1 := stepPrepMulGate st1 g1 w0 w1 false true
    let t10 := ((p1.gateOTSent g1).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st1.wireShare1 w1)
    let t11 := ((p1.gateOTSent g1).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st1.wireShare1 w0)
    let st2 := stepFinishMulGate p1 g1 .and w0 w1
      (some (.delivered t10)) (some (.delivered t11))
    let st3 := stepLocalGate xorCircuit st2 (show (2 : ℕ) < 4 by decide)
    let p3 := stepPrepMulGate st3 g3 (.gate g0) (.gate g2) true true
    let t30 := ((p3.gateOTSent g3).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st3.wireShare1 (.gate g2))
    let t31 := ((p3.gateOTSent g3).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st3.wireShare1 (.gate g0))
    let st4 := stepFinishMulGate p3 g3 .and (.gate g0) (.gate g2)
      (some (.delivered t30)) (some (.delivered t31))
    st4.ctrl.gateDone = 4 ∧ st4.reconstructOutput xorCircuit i 0 = xor a b := by
  cases a <;> cases b <;> cases m₀ <;> cases m₁ <;> fin_cases i <;> exact ⟨rfl, rfl⟩

-- `readView` boundary witness: in `gmwHybrid andCircuit` at `C = {0}`, `readView 1` (honest party)
-- returns `GMWNetR.view none`, while `readView 0` (corrupted party) returns `some (.party0 _)`.
example (κ : ℕ) (s : GMWState 1 andCircuit.size) :
    (((gmwHybrid andCircuit κ {0}).handle (.inr (.readView 1))).run s =
      pure (.view none, s)) ∧
    (((gmwHybrid andCircuit κ {0}).handle (.inr (.readView 0))).run s =
      pure (.view (some (s.extractView andCircuit 0)), s)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [gmwHybrid, StateT.run]
    rw [ite_eq_right (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
  · dsimp only [gmwHybrid, StateT.run]
    rw [ite_eq_left (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))]

-- Asymmetric distinct-output circuit: `reconstructOutput` agrees with `circuitFunctionality` on
-- distinct per-party outputs (`a ∧ b` for party `0`, `¬(a ∧ b)` for party `1`).
example (a b m₀ m₁ : Bool) :
    let w0 : Wire (2 * 1) asymAndNotCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) asymAndNotCircuit.size := .input (finProdFinEquiv (1, 0))
    let g0 : Fin asymAndNotCircuit.size := ⟨0, by decide⟩
    let st0 : GMWState 1 asymAndNotCircuit.size :=
      { ctrl := { inMask := fun p => some fun _ => if p = 0 then m₀ else m₁ }
        inputs := fun p => some fun _ => if p = 0 then a else b }
    let p0 := stepPrepMulGate st0 g0 w0 w1 true false
    let t0 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st0.wireShare1 w1)
    let t1 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st0.wireShare1 w0)
    let st1 := stepFinishMulGate p0 g0 .and w0 w1
      (some (.delivered t0)) (some (.delivered t1))
    let st2 := stepLocalGate asymAndNotCircuit st1 (show (1 : ℕ) < 2 by decide)
    let stDel0 : GMWState 1 asymAndNotCircuit.size :=
      { st2 with ctrl := { st2.ctrl with delivered := Function.update st2.ctrl.delivered 0 true } }
    let stDel1 : GMWState 1 asymAndNotCircuit.size :=
      { st2 with ctrl := { st2.ctrl with delivered := Function.update st2.ctrl.delivered 1 true } }
    st2.reconstructOutput asymAndNotCircuit 0 0 =
      circuitFunctionality 2 1 1 asymAndNotCircuit (pairBit a b) 0 0 ∧
    st2.reconstructOutput asymAndNotCircuit 1 0 =
      circuitFunctionality 2 1 1 asymAndNotCircuit (pairBit a b) 1 0 ∧
    st2.reconstructOutput asymAndNotCircuit 0 0 = (a && b) ∧
    st2.reconstructOutput asymAndNotCircuit 1 0 = !(a && b) ∧
    (match stDel0.extractView asymAndNotCircuit 0, stDel0.extractView asymAndNotCircuit 1 with
      | .party0 v0, .party1 v1 =>
        (v0.peerOutShare.map fun p => xor (st2.wireShare0 (.gate g0)) (p 0)) = some (a && b) ∧
        v1.peerOutShare = none
      | _, _ => False) ∧
    (match stDel1.extractView asymAndNotCircuit 0, stDel1.extractView asymAndNotCircuit 1 with
      | .party0 v0, .party1 v1 =>
        v0.peerOutShare = none ∧
        (v1.peerOutShare.map fun p => xor (p 0) (st2.wireShare1 (.gate ⟨1, by decide⟩))) =
          some (!(a && b))
      | _, _ => False) := by
  cases a <;> cases b <;> cases m₀ <;> cases m₁ <;>
    exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

-- Repeated and out-of-order model boundaries: a second `.input` for the same party is ignored,
-- `finishMulGate` before `prepMulGate` is a no-op, and `deliverOutput` before `gateDone = size`
-- is a no-op.
example (κ : ℕ) (C : Finset (Fin 2)) (x x' : BitString 1) :
    let s1 : GMWState 1 andCircuit.size :=
      { inputs := Function.update (fun _ => none) 0 (some x) }
    (((gmwHybrid andCircuit κ C).handle (.inl (0, .input x'))).run s1 = pure (none, s1)) ∧
    (((gmwHybrid andCircuit κ C).handle (.inr .finishMulGate)).run s1 = pure (.ack, s1)) ∧
    (((gmwHybrid andCircuit κ C).handle (.inr (.deliverOutput 0))).run s1 = pure (.ack, s1)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [gmwHybrid, StateT.run]
    simp only [Function.update_self, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [gmwHybrid, handleFinishMulGate, StateT.run, GMWControl.canFinishMul]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [gmwHybrid, StateT.run, GMWControl.canDeliver, GMWControl.inputsShared]
    simp only [Option.isSome_none, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- Mid-gate OT abort witness (both slots): when either the first or second OT session returns
-- `some .aborted`, `stepFinishMulGate` sets `ctrl.aborted = true` and `partyOutput` returns
-- `some .aborted` for both undelivered parties.
example (o : Option (OTOutput Bool)) (s : GMWState 1 andCircuit.size)
    (hndel : ∀ i, s.ctrl.delivered i = false) (i : Fin 2) :
    let g0 : Fin andCircuit.size := ⟨0, Nat.zero_lt_one⟩
    let w0 : Wire (2 * 1) andCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) andCircuit.size := .input (finProdFinEquiv (1, 0))
    let sAb0 := stepFinishMulGate s g0 .and w0 w1 (some .aborted) o
    let sAb1 := stepFinishMulGate s g0 .and w0 w1 o (some .aborted)
    sAb0.ctrl.aborted = true ∧ sAb0.partyOutput andCircuit i = some .aborted ∧
    sAb1.ctrl.aborted = true ∧ sAb1.partyOutput andCircuit i = some .aborted := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]
  · cases o with
    | none => rfl
    | some o' => cases o' <;> rfl
  · cases o with
    | none =>
      simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]
    | some o' =>
      cases o' <;>
        simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]

-- Concrete `C = {1}` active deadlock witness: even when both `fot` sessions have valid delivered
-- sender messages and receiver choices, `finishMulGate` under `gmwFotProtocol andCircuit` at
-- `C = {1}` leaves `s` unchanged (`gateDone = 0`).
example (κ : ℕ) (m₀ m₁ : BitString 1) (r sc : Bool) :
    let sIn : GMWState 1 andCircuit.size :=
      { ctrl := { inMask :=
          Function.update (Function.update (fun _ => none) 0 (some m₀)) 1 (some m₁) }
        inputs := Function.update (Function.update (fun _ => none) 0 (some fun _ => true))
          1 (some fun _ => true) }
    let sP := stepPrepMulGate sIn ⟨0, Nat.zero_lt_one⟩
      (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0))) r sc
    let otDel : Fin (2 * andCircuit.size) → OTState Bool := fun _ =>
      { senderMsgs := some ⟨false, true⟩, receiverChoice := some true, delivered := true }
    Machine.closeEval
        (((corruptRouter ({1} : Finset (Fin 2)) (gmwFotProtocol andCircuit κ {1})).handle
          (.inr (.inr (.outer .finishMulGate)))).run (sP, otDel)) =
      PMF.pure (.inr (.inl .ack), (sP, otDel)) ∧ sP.ctrl.gateDone = 0 := by
  intro sIn sP otDel
  refine ⟨?_, rfl⟩
  have hmem1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hcan : sP.ctrl.canFinishMul = true := rfl
  have hgd : sP.ctrl.gateDone = 0 := rfl
  have hlt : sP.ctrl.gateDone < andCircuit.size := Nat.zero_lt_one
  have hbw : binaryWires (andCircuit.program.lines ⟨0, Nat.zero_lt_one⟩) =
      some (.and, .input (finProdFinEquiv (0, 0)), .input (finProdFinEquiv (1, 0))) := rfl
  erw [closeEval_corruptRouter_inr_inr]
  dsimp only [gmwFotProtocol, composeMulti, composeFamily]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inr_outer, Machine.runFrom_map,
    Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]
  rw [ite_eq_left hcan, dite_eq_left hlt,
    show (⟨sP.ctrl.gateDone, hlt⟩ : Fin andCircuit.size) = ⟨0, Nat.zero_lt_one⟩ from
      Fin.ext hgd,
    hbw]
  dsimp only
  simp only [queryOT]
  have hdrop (b : Bool) : Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
      ((fot Bool).toProtocol κ {1})).handle (.inl (1, OTInput.query))).run
        (otDel (GMW2PC.slot ⟨0, Nat.zero_lt_one⟩ b))) =
      PMF.pure (none, otDel (GMW2PC.slot ⟨0, Nat.zero_lt_one⟩ b)) := by
    rw [corruptRouter_handle_inl_of_mem _ _ hmem1]; rfl
  erw [closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {1} _ _ _ _ _ _
    (hdrop false), Function.update_eq_self]
  erw [closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {1} _ _ _ _ _ _
    (hdrop true), Function.update_eq_self]
  erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

section ConcreteGMW2PC

open Cslib.Crypto
open scoped NNReal

private def nandCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 2
  program :=
    ((Program.empty : Program Boolean.signature (2 * 1) 0).gate
      ⟨.and, fun j => if j = 0 then .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
        else .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))⟩).gate
      ⟨.not, fun _ => .gate ⟨0, Nat.zero_lt_one⟩⟩
  outputs := fun _ => .gate ⟨1, by decide⟩

private theorem sharedInputState_wireInv {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (x : Fin 2 → BitString n) (m₀ m₁ : BitString n) (r sc : Bool) :
    GMWState.WireInv C_circ x
      { ctrl := { inMask := fun i => if i = 0 then some m₀ else some m₁ }
        inputs := fun i => some (x i)
        gateMasks := fun _ => some ⟨r, sc⟩ } where
  input0 := rfl
  input1 := rfl
  mask0 := rfl
  mask1 := rfl
  gateDone_le := Nat.zero_le _
  gate_xor_eq := fun _ hlt => nomatch hlt

example (x : Fin 2 → BitString 1) (m₀ m₁ : BitString 1) (r sc : Bool) (i : Fin 2) :
    let s0N : GMWState 1 nandCircuit.size :=
      { ctrl := { inMask := fun j => if j = 0 then some m₀ else some m₁ }
        inputs := fun j => some (x j)
        gateMasks := fun _ => some ⟨r, sc⟩ }
    let w₀N : Wire 2 nandCircuit.size := .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
    let w₁N : Wire 2 nandCircuit.size := .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))
    let t₀N := xor r (s0N.wireShare0 w₀N && s0N.wireShare1 w₁N)
    let t₁N := xor sc (s0N.wireShare1 w₀N && s0N.wireShare0 w₁N)
    let s1N := stepFinishMulGate s0N ⟨0, Nat.zero_lt_two⟩ .and w₀N w₁N
      (some (.delivered t₀N)) (some (.delivered t₁N))
    let s2N := stepLocalGate nandCircuit s1N (by exact Nat.one_lt_two)
    s2N.reconstructOutput nandCircuit i 0 = !(x 0 0 && x 1 0) := by
  intro s0N w₀N w₁N t₀N t₁N s1N s2N
  have h0 : s0N.WireInv nandCircuit x := sharedInputState_wireInv nandCircuit x m₀ m₁ r sc
  have h1 : s1N.WireInv nandCircuit x :=
    wireInv_stepFinishMulGate nandCircuit h0 Nat.zero_lt_two
      (op := .and) (w₀ := w₀N) (w₁ := w₁N) rfl
  have h2 : s2N.WireInv nandCircuit x :=
    wireInv_stepLocalGate nandCircuit h1 (by exact Nat.one_lt_two)
  rw [gmwState_reconstructOutput_eq h2 (by dsimp only [s2N, nandCircuit]; rfl) i]
  fin_cases i <;> rfl

example (x : Fin 2 → BitString 1) (m₀ m₁ : BitString 1) (r sc : Bool) (i : Fin 2) :
    let s0A : GMWState 1 andCircuit.size :=
      { ctrl := { inMask := fun j => if j = 0 then some m₀ else some m₁ }
        inputs := fun j => some (x j)
        gateMasks := fun _ => some ⟨r, sc⟩ }
    let w₀A : Wire 2 andCircuit.size := .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
    let w₁A : Wire 2 andCircuit.size := .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))
    let t₀A := xor r (s0A.wireShare0 w₀A && s0A.wireShare1 w₁A)
    let t₁A := xor sc (s0A.wireShare1 w₀A && s0A.wireShare0 w₁A)
    let s1A := stepFinishMulGate s0A andGate0 .and w₀A w₁A
      (some (.delivered t₀A)) (some (.delivered t₁A))
    s1A.reconstructOutput andCircuit i 0 = (x 0 0 && x 1 0) := by
  intro s0A w₀A w₁A t₀A t₁A s1A
  have h0 : s0A.WireInv andCircuit x := sharedInputState_wireInv andCircuit x m₀ m₁ r sc
  have h1 : s1A.WireInv andCircuit x :=
    wireInv_stepFinishMulGate andCircuit h0 Nat.zero_lt_one
      (op := .and) (w₀ := w₀A) (w₁ := w₁A) rfl
  rw [gmwState_reconstructOutput_eq h1 rfl i]
  fin_cases i <;> rfl

example (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    (pD : Polynomial ℕ) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (gmwFotProtocol andCircuit))
        (ucGame (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (gmwFotProtocol andCircuit)
          (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol pD
          (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_indistinguishableWithin_gmwFot_andCircuit S ⟨0, 13, le_rfl, by norm_num⟩,
    not_emulatesDummyWithin_gmwFot_andCircuit
      (ε := fun _ _ => (1 / 2 : ℝ≥0)) ⟨0, by norm_num⟩⟩

end ConcreteGMW2PC

end CslibFrontierTests.Crypto.UCGMW2PCProtocol


/-! ## Receiver-output AND execution witnesses -/

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

private abbrev real (C : Finset (Fin 2)) :=
  corruptRouter C (compose inOT (fot Bool).toProtocol 0 C)

private abbrev port := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR

private def raw (i : Fin 2) (x : OTInput Bool) : ProbOracleComp port NetR :=
  queryAdv (.inr (.inr (.inl (i, x))))

private def schedule (cmd : OTBackdoor) : ProbOracleComp port NetR :=
  queryAdv (.inr (.inr (.inr cmd)))

-- The ideal computes the truth table, and the all-honest OT execution delivers a true result.
example (a b : Bool) :
    let s : SFEState 2 Bool :=
      { inputs := fun i => some (if i = 0 then a else b), delivered := fun i => decide (i = 1) }
    (functionality.onInput 1 .query).run s = pure (some (.output (a && b)), s) := rfl

example :
    (real ∅).run (do
      let _ ← queryParty 0 (.input true)
      let _ ← queryParty 1 (.input true)
      let _ ← schedule .deliver
      queryParty 1 .query) = pure (some (.output true)) := rfl

-- A corrupted sender can set its first entry to one. An honest receiver choosing zero masks it.
example :
    (real {0}).run (do
      let _ ← raw 0 (.send ⟨true, false⟩)
      let _ ← queryParty 1 (.input false)
      let _ ← schedule .deliver
      queryParty 1 .query) = pure (some (.output false)) := rfl

-- The simulator replays the raw first entry when both parties are corrupt.
private def bothCorrupt : ProbOracleComp port NetR := do
  let _ ← raw 0 (.send ⟨true, false⟩)
  let _ ← raw 1 (.choose false)
  let _ ← schedule .deliver
  raw 1 .query

example :
    (real {0, 1}).run bothCorrupt = pure (.inr (.inr (.inl (some (.delivered true))))) ∧
    (execMachine functionality.toProtocol simulator 0 {0, 1}).run bothCorrupt =
      pure (.inr (.inr (.inl (some (.delivered true))))) := ⟨rfl, rfl⟩

-- Replacing the raw table cannot overwrite the simulator's first entry.
example : (((simulator 0 {0, 1}).handle (.inr (.inr (.inl (0, .send ⟨false,true⟩))))).run
    { firstEntry := some true, choice := some false }) =
    (do
      let _ ← queryNet (.inl (0, .input true))
      return (.inr (.inr (.inl none)), { firstEntry := some true, choice := some false })) := rfl

-- Releasing then aborting preserves a previously delivered honest receiver output.
example : (functionality.onBackdoor .abort).run
    { inputs := fun _ => some true, delivered := fun i => decide (i = 1) } =
    pure (.ack, { inputs := fun _ => some true, delivered := fun i => decide (i = 1) }) := rfl

-- Abort before either input is visible only at the receiver, even after a release attempt.
example :
    (real ∅).run (do
      let _ ← schedule .abort
      let _ ← schedule .deliver
      let sender ← queryParty 0 .query
      let receiver ← queryParty 1 .query
      return (sender, receiver)) = pure (none, some .aborted) := rfl

end Cslib.Crypto.Protocols.UC.ReceiverAnd

/-!
## Three-party helper-assisted UC 1-out-of-2 OT tests

Concrete boundary witnesses for `Cslib.Crypto.Protocols.UC.HelperOT` over `ZMod 7`:

1. Computable checks on `HelperOTState.effectivePair` and `HelperOTState.effectiveToken`.
2. Executions of `helperOTProtocol` under `dummyAdversary`: honest transfer (`false ↦ m₀`,
   `true ↦ m₁`), polling before delivery (`none`), explicit `.abort` (`some .aborted`), a corrupted
   receiver (`C = {1}`) decrypting its selected message, and a corrupted sender (`C = {0}`) whose
   injected ciphertext the honest receiver decrypts.
-/
namespace CslibFrontierTests.Crypto.UCHelperOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HelperOT Cslib.Probability

/-! ### Effective setup material (`ZMod 7`) -/

/-- An honest helper's setup material is its own draw; a corrupted helper's is its injection. -/
theorem effective_setup_zmod7 :
    ({ helperPair := some ⟨3, 4⟩, helperTau := true,
        corruptPairH2S := some ⟨1, 6⟩,
        corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectivePair ∅ =
        some ⟨3, 4⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectiveToken ∅ =
        some ⟨true, 4⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectivePair {2} =
        some ⟨1, 6⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectiveToken {2} =
        some ⟨false, 1⟩ := by
  simp [OTMessages.select, HelperOTState.effectivePair, HelperOTState.effectiveToken]

/-! ### Executions under `dummyAdversary` (`ZMod 7`) -/

/-- Honest 1-out-of-2 OT environment checking receiver decryption equals `msgs.select b`. -/
noncomputable def honestOTEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverS2R))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | some (OTOutput.delivered msg) => return decide (msg = if b then m₁ else m₀)
  | _ => return false

/-- Environment polling receiver `1` before `deliverS2R` arrives. -/
noncomputable def preDeliveryEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | none => return true
  | _ => return false

/-- Environment invoking explicit `.abort` prior to `deliverS2R` and polling receiver `1`. -/
noncomputable def abortEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.abort))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | some OTOutput.aborted => return true
  | _ => return false

/-- Corrupted-receiver (`C = {1}`) environment extracting `msgs.select b` via `deliverH2R` and
`corruptR2S`. -/
noncomputable def corruptReceiverEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let tokR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  match tokR with
  | Sum.inr (HelperOTNetR.helperToken (some tok)) =>
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (HelperOTNetQ.corruptR2S (xor b tok.tau))))
    let pairR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverS2R))
    match pairR with
    | Sum.inr (HelperOTNetR.pairMsg (some c)) =>
      return decide (c.select b - tok.mask = if b then m₁ else m₀)
    | _ => return false
  | _ => return false

/-- Corrupted-sender (`C = {0}`) environment encrypting `(m₀, m₁)` into `corruptS2R` using the
leaked setup pair and masked bit `d`. -/
noncomputable def corruptSenderEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let pairR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let bitR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  match pairR, bitR with
  | Sum.inr (HelperOTNetR.helperPair (some r)), Sum.inr (HelperOTNetR.bitMsg (some d)) =>
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (HelperOTNetQ.corruptS2R ⟨r.select d + m₀, r.select (!d) + m₁⟩)))
    let outR : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
    match outR with
    | some (OTOutput.delivered msg) => return decide (msg = if b then m₁ else m₀)
    | _ => return false
  | _, _ => return false

private theorem eval_setup_const (f : ZMod 7 → ZMod 7 → Bool → PMF Bool)
    (hf : ∀ r0 r1 tau, f r0 r1 tau = PMF.pure true) :
    (PMF.uniformOfFintype (ZMod 7)).bind (fun r0 =>
      (PMF.uniformOfFintype (ZMod 7)).bind fun r1 =>
        (PMF.uniformOfFintype Bool).bind fun tau => f r0 r1 tau) = PMF.pure true := by
  simp only [hf, PMF.bind_const]

/-- Honest execution (`m₀ = 2, m₁ = 5`) succeeds with probability `1` for both choice bits. -/
theorem honest_zmod7_exec (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 false) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 true) κ z).eval = PMF.pure true := by
  have hrun (b : Bool) :
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 b) κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      honestOTEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none, decide_false,
          Bool.false_or, Bool.false_eq_true, map_pure, pure_bind, Machine.closeProgram_map,
          ProbComp.eval_map, StateT.run]
    refine eval_setup_const _ fun r0 r1 tau => ?_
    cases b <;> cases tau <;>
      simp [OTMessages.select, add_comm]
  exact ⟨hrun false, hrun true⟩

/-- Polling before delivery returns `none`, and `.abort` yields `some .aborted`. -/
theorem pre_delivery_and_abort_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (preDeliveryEnv 2 5 true) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (abortEnv 2 5 true) κ z).eval = PMF.pure true := by
  constructor
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      preDeliveryEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeProgram_pure,
          ProbComp.eval_pure, PMF.bind_const, StateT.run]
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol, abortEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.not_false, Bool.false_or,
          Bool.or_false, Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_pure,
          Machine.closeProgram_pure, ProbComp.eval_pure, PMF.bind_const, StateT.run]

/-- A corrupted receiver (`C = {1}`) decrypts its selected message from the helper token, and a
corrupted sender (`C = {0}`) gets its injected ciphertext decrypted by the honest receiver. -/
theorem corrupt_parties_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {1}
        (corruptReceiverEnv 2 5 true) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {0}
        (corruptSenderEnv 2 5 false) κ z).eval = PMF.pure true := by
  constructor
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      corruptReceiverEnv]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.false_or, Bool.false_eq_true, map_pure, pure_bind,
          Machine.closeProgram_map, ProbComp.eval_map, StateT.run]
    refine eval_setup_const _ fun r0 r1 tau => ?_
    cases tau <;> simp [OTMessages.select]
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      corruptSenderEnv]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, map_pure, pure_bind, Machine.closeProgram_map, ProbComp.eval_map,
          StateT.run]
    refine eval_setup_const _ fun r0 r1 tau => ?_
    cases tau <;> simp [OTMessages.select]

end CslibFrontierTests.Crypto.UCHelperOT

/-!
## Concrete UC security, composition, and separations for `OTCompleteness.MaliciousGMW`
-/
namespace CslibFrontierTests.Crypto.OTCompletenessConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC (andCircuit)
open scoped NNReal

private example :
    let AAuth : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
        (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) Unit Unit :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ => pure () }
    let ρStatic : HybridProtocol 2 Unit Unit Unit Unit
        (SFEInput (BitString 1)) (SFEOutput (BitString 1)) :=
      fun _ _ => {
        State := Unit
        init := pure ()
        handle := fun
          | .inl _ => pure none
          | .inr _ => pure () }
    let AStatic : ExecAdversary 2 Unit Unit (Unit ⊕ GMWAuthRealQ 2 1)
        (Unit ⊕ GMWAuthRealR 2 1) Unit Unit :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ => pure () }
    let ρDyn : DynHybridProtocol Unit 2 Unit Unit Unit Unit
        (SFEInput (BitString 1)) (SFEOutput (BitString 1)) :=
      fun _ _ => {
        State := Unit
        init := pure ()
        handle := fun
          | .inl _ => pure none
          | .inr _ => pure () }
    let ADyn : ExecAdversary 2 Unit Unit (DynNetQ Unit Unit (GMWAuthRealQ 2 1))
        (Unit ⊕ GMWAuthRealR 2 1) Unit Unit :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ => pure () }
    ucCompSimBound (ucCompSimBound 4 2) 1 = 29 ∧
    ucCompSimBound 9 1 = 19 ∧
    RealizesWithin (maliciousGMWAuthProtocol 2 1 1 andCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit))
      (Polynomial.X * Polynomial.C 5 + Polynomial.C 4) (fun _ _ _ => 0) ∧
    (∀ κ Cset, ((compSim (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
        (hybridSim (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
          (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))))) AAuth) κ Cset).IsBounded 29) ∧
    Game.IndistinguishableWithin
      (ucGame (UC.compose (maliciousGMWAuthHybrid 2 1 1 andCircuit)
        (fAuthGMW 2 (gmwCap 2 1 1 andCircuit)).toProtocol) AAuth)
      (ucGame (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
        (compSim (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
          (hybridSim (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
            (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))))) AAuth))
      ucWithinCalls (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (ucGame (UC.compose ρStatic (maliciousGMWAuthProtocol 2 1 1 andCircuit)) AStatic)
      (ucGame (UC.compose ρStatic (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol)
        (compSim (hybridSim (maliciousGMWAuthSim 2 1 1 andCircuit)) AStatic))
      ucWithinCalls (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρDyn (maliciousGMWAuthProtocol 2 1 1 andCircuit)))
      (ucGame (composeDyn ρDyn (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol)
        (dynHybridSim (maliciousGMWAuthSim 2 1 1 andCircuit)))
      (StaticDynRouterWithin ρDyn) (fun _ _ => 0) ∧
    (∀ κ Cset, ((compSim (dynHybridSim (maliciousGMWAuthSim 2 1 1 andCircuit)) ADyn) κ
        Cset).IsBounded 19) ∧
    Game.IndistinguishableWithin
      (ucGame (composeDyn ρDyn (maliciousGMWAuthProtocol 2 1 1 andCircuit)) ADyn)
      (ucGame (composeDyn ρDyn (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol)
        (compSim (dynHybridSim (maliciousGMWAuthSim 2 1 1 andCircuit)) ADyn))
      ucWithinCalls (fun _ _ => 0) := by
  intro AAuth ρStatic AStatic ρDyn ADyn
  have hAuth := maliciousGMWAuth_compose_auth_indistinguishableWithin 2 1 1 andCircuit
    (fAuthGMW 2 (gmwCap 2 1 1 andCircuit)).toProtocol (dummyAdversary 2 _ _)
    (qAuth := fun _ => 1) (qA := fun _ => 1)
    (fun κ C => by simpa using dummyAdversary_polyBounded 2 _ _ κ C)
    (Game.IndistinguishableWithin.refl _ ucWithinCalls)
    AAuth (fun _ _ => ⟨OracleComp.IsCostBounded.pure _ 1,
      fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩)
  have hDyn := maliciousGMWAuth_composeDyn_indistinguishableWithin 2 1 1 andCircuit ρDyn ADyn
    (qρ := fun _ => 1) (qA := fun _ => 1)
    (fun _ _ => ⟨OracleComp.IsCostBounded.pure _ 1,
      fun q _ => by cases q <;> exact OracleComp.IsCostBounded.pure _ 1⟩)
    (fun _ _ => ⟨OracleComp.IsCostBounded.pure _ 1,
      fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩)
  exact ⟨rfl, rfl,
    maliciousGMWAuth_realizesWithin 2 1 1 andCircuit,
    hAuth.1, hAuth.2,
    maliciousGMWAuth_compose_indistinguishableWithin 2 1 1 andCircuit ρStatic AStatic
      ucWithinCalls,
    maliciousGMWAuth_composeDyn_dummy_indistinguishableWithin 2 1 1 andCircuit ρDyn,
    hDyn.1, hDyn.2⟩

private example :
    let S0 : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (SFEBackdoor 2) (SFEBackdoorReply 2) (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1) :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ => pure (Sum.inl none) }
    let xTrue : Fin 2 → BitString 1 := fun _ _ => true
    let gFalse : (Fin 2 → BitString 1) → Fin 2 → BitString 1 := fun _ _ _ => false
    let envAbort := gmwAbortEnv 2 1 1 (0 : Fin 2)
    ucWithinCalls 0 2 ⟨∅, envAbort, []⟩ ∧
    UC.advantage (maliciousGMWAuthProtocol 2 1 1 andCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
      (dummyAdversary 2 _ _) S0 ∅ envAbort 0 [] = 1 ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (maliciousGMWAuthProtocol 2 1 1 andCircuit))
        (ucGame (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol S0)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ EmulatesDummyWithin (maliciousGMWAuthProtocol 2 1 1 andCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol 0
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    UC.advantage (maliciousGMWAuthProtocol 2 1 1 andCircuit) (fsfe gFalse).toProtocol
      (dummyAdversary 2 _ _) S0 ∅ (maliciousGMWAuthHonestEnv 2 1 1 andCircuit xTrue 0) 0 [] = 1 ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (maliciousGMWAuthProtocol 2 1 1 andCircuit))
        (ucGame (fsfe gFalse).toProtocol S0)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Realizes (maliciousGMWAuthProtocol 2 1 1 andCircuit) (fsfe gFalse) := by
  intro S0 xTrue gFalse envAbort
  have h0 : ∀ q sS, ProbOracleComp.IsQueryBounded (((S0 0 ∅).handle q).run sS) 0 :=
    fun _ _ => OracleComp.IsCostBounded.pure _ 0
  have hne : gFalse xTrue 0 ≠ MPC.circuitFunctionality 2 1 1 andCircuit xTrue 0 := by
    intro h
    have h0' := congrFun h 0
    revert h0'
    decide
  exact ⟨gmwAbortEnv_withinCalls ∅ 0 [] le_rfl,
    advantage_gmwAbortEnv_zeroCall_eq_one andCircuit S0 (Finset.notMem_empty 0) h0 [],
    not_indistinguishableWithin_maliciousGMWAuth_zeroCall (κ := 0) andCircuit S0
      (Finset.notMem_empty 0) [] (gmwAbortEnv_withinCalls (κ := 0) ∅ 0 [] le_rfl) h0
      (by norm_num),
    not_emulatesDummyWithin_maliciousGMWAuth_overhead_zero (by decide) andCircuit ⟨0, by norm_num⟩,
    advantage_maliciousGMWAuth_wrongSFE_eq_one andCircuit gFalse S0 xTrue 0 hne 0 [],
    not_indistinguishableWithin_maliciousGMWAuth_wrongSFE (κ := 0)
      (r := 2 + (gmwWireSpec 2 1 1 andCircuit).length +
        (gmwPartyOpenWires 2 1 1 andCircuit 0).length + 1)
      andCircuit gFalse S0 xTrue 0 hne []
      (maliciousGMWAuthHonestEnv_isQueryBounded 2 1 1 andCircuit xTrue 0 0 [])
      (by norm_num),
    not_realizes_maliciousGMWAuth_wrongSFE andCircuit gFalse xTrue 0 hne⟩

private example (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (2 * 1) (2 * 1)) :
    let _ : Finite (BoundedAuthState 2 4) := finite_boundedAuthState 2 4
    let _ : Nonempty (BoundedAuthState 2 4) := nonempty_boundedAuthState 2 4
    let M := gmwCapVal 2 1 1 C
    let _ : Finite (BoundedAuthState 2 M) := finite_boundedAuthState 2 M
    let _ : Nonempty (BoundedAuthState 2 M) := nonempty_boundedAuthState 2 M
    (Probability.IsPPTOn (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
      (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
      (IdealFunctionality.wordStep (authGMWPartyPort 2)
        (WordCodec.ofDecoder (Turing.MultiTapeTM.Decoder.finite (BoundedAuthState 2 4)))
        fun q => (fAuthGMWBounded 2 4).onInput q.1 q.2)) ∧
    (Probability.IsPPTOn (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
      (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
      (IdealFunctionality.wordStep (authGMWBackPort 2)
        (WordCodec.ofDecoder (Turing.MultiTapeTM.Decoder.finite (BoundedAuthState 2 4)))
        (fAuthGMWBounded 2 4).onBackdoor)) ∧
    (let codec := fun _ _ => WordCodec.ofDecoder (Turing.MultiTapeTM.Decoder.finite (Fin 2 → Bool))
     let iI := WordInterface.net (authGMWPartyPort 2)
     let iE := WordInterface.protocol (sfePartyPort 2 1 1)
       (WordPort.ofDecoder Turing.MultiTapeTM.Decoder.unit Turing.MultiTapeTM.Decoder.unit)
     Probability.IsOraclePPTOn
       (Probability.encHandlerCall (encPPTParam 2) (Turing.MultiTapeTM.encFinite iE.Channel)
         Cslib.Encoding.encBits)
       (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
       fun x => wordHandle (maliciousGMWAuthHybrid 2 1 1 C) iI iE codec x.1 x.2.1 x.2.2) ∧
    (let codec := fun _ _ =>
       WordCodec.ofDecoder (Turing.MultiTapeTM.Decoder.finite (BoundedAuthState 2 M))
     let iI := WordInterface.net (gmwAuthIdealNetPort 2 1 1)
     let iE := WordInterface.net (gmwAuthRealNetPort 2 1 1)
     Probability.IsOraclePPTOn
       (Probability.encHandlerCall (encPPTParam 2) (Turing.MultiTapeTM.encFinite iE.Channel)
         Cslib.Encoding.encBits)
       (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
       fun x =>
         wordHandle (maliciousGMWAuthSim 2 1 1 C) iI iE codec x.1 x.2.1 x.2.2) :=
  let _ : Finite (BoundedAuthState 2 4) := finite_boundedAuthState 2 4
  let _ : Nonempty (BoundedAuthState 2 4) := nonempty_boundedAuthState 2 4
  let M := gmwCapVal 2 1 1 C
  let _ : Finite (BoundedAuthState 2 M) := finite_boundedAuthState 2 M
  let _ : Nonempty (BoundedAuthState 2 M) := nonempty_boundedAuthState 2 M
  ⟨fAuthGMWBounded_onInput_isPPT 2 4, fAuthGMWBounded_onBackdoor_isPPT 2 4,
    maliciousGMWAuthHybrid_handle_isOraclePPT 2 1 1 C,
    maliciousGMWAuthSim_handle_isOraclePPT 2 1 1 C⟩

-- Temporary `module` usability clients for the exports of `MaliciousGMW.Certificates` and
-- `MaliciousGMW.Realize` that have no library client yet.
private example
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (2 * 1) (2 * 1))
    {Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1)}
    (hZ : Z.IsPPT (sfePartyPort 2 1 1) (gmwAuthRealNetPort 2 1 1)) :
    Adversary.IsPPT (maliciousGMWAuthSim 2 1 1 C) (gmwAuthIdealNetPort 2 1 1)
      (gmwAuthRealNetPort 2 1 1) ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) (gmwAuthRealNetPort 2 1 1)
      (maliciousGMWAuthSource 2 1 1 _ _) (maliciousGMWAuthTarget 2 1 1 _ _)
      (maliciousGMWAuthProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) (gmwAuthRealNetPort 2 1 1)
      (maliciousGMWAuthSource 2 1 1 _ _) (maliciousGMWAuthTarget 2 1 1 _ _)
      (maliciousGMWAuthBoundedProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) (gmwAuthRealNetPort 2 1 1)
      (maliciousGMWAuthExecCutSource 2 1 1 (gmwAuthRealNetPort 2 1 1))
      (maliciousGMWAuthExecCutTarget 2 1 1 C (gmwAuthRealNetPort 2 1 1))
      (maliciousGMWAuthProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol ∧
    Cslib.Probability.IsPPT Turing.MultiTapeTM.encBool (fun κ z =>
      exec (maliciousGMWAuthProtocol 2 1 1 C) (dummyAdversary 2 _ _) ∅ Z κ z) ∧
    Cslib.Probability.IsPPT Turing.MultiTapeTM.encBool (fun κ z =>
      exec (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol
        (compSim (maliciousGMWAuthSim 2 1 1 C) (dummyAdversary 2 _ _)) ∅ Z κ z) :=
  let ctl := gmwAuthRealNetPort 2 1 1
  let hA : (maliciousGMWAuthExecCutSource 2 1 1 ctl).Eligible ctl (dummyAdversary 2 _ _) :=
    ⟨Adversary.isPPT_dummyAdversary 2 ctl, Machine.isReplyBounded_id (WordInterface.net ctl)⟩
  ⟨maliciousGMWAuthSim_isPPT 2 1 1 C,
    maliciousGMWAuth_emulatesOn 2 1 1 C ctl,
    maliciousGMWAuthBounded_emulatesOn 2 1 1 C ctl,
    maliciousGMWAuth_emulatesOn_execCut 2 1 1 C ctl,
    isPPT_real_exec_maliciousGMWAuth 2 1 1 C ctl hA ∅ ⟨hZ, trivial⟩,
    isPPT_ideal_exec_maliciousGMWAuth 2 1 1 C ctl hA ∅ ⟨hZ, trivial⟩⟩

private example :
    (fAuthGMWBounded 2 4).IsPPT (authGMWPartyPort 2) (authGMWBackPort 2) ∧
    (maliciousGMWAuthHybrid 2 1 1 andCircuit).IsPPT (sfePartyPort 2 1 1)
      (WordPort.ofDecoder Turing.MultiTapeTM.Decoder.unit Turing.MultiTapeTM.Decoder.unit)
      (authGMWPartyPort 2) ∧
    Machine.IsReplyBounded (maliciousGMWAuthHybrid 2 1 1 andCircuit)
      (WordInterface.net (authGMWPartyPort 2))
      (WordInterface.protocol (sfePartyPort 2 1 1)
        (WordPort.ofDecoder Turing.MultiTapeTM.Decoder.unit Turing.MultiTapeTM.Decoder.unit)) :=
  ⟨fAuthGMWBounded_isPPT 2 4, maliciousGMWAuthHybrid_isPPT 2 1 1 andCircuit,
    maliciousGMWAuthHybrid_isReplyBounded 2 1 1 andCircuit⟩

/-- Smoke test for both-honest exact simulation of `authGMW2Protocol`: bounded simulator, zero
UC advantage, and non-vacuous concrete execution distribution matching `fAuthGMW`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 1
    let Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .commitInput 0 0 true))
      let r ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .queryWire 0))
      pure (r == some .wireReady)
    (authGMW2Sim cap).PolyBounded 3 ∧
      UC.advantage (authGMW2Protocol cap) (fAuthGMW 2 cap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2Sim cap) ∅ Z 0 [] = 0 ∧
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅ Z 0 []).eval = PMF.pure false := by
  intro cap Z
  have hEq :
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅ Z 0 []).eval =
        (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) ∅ Z 0 []).eval :=
    eval_exec_authGMW2_bothHonest cap 0 (Finset.notMem_empty 0) (Finset.notMem_empty 1) Z []
  refine ⟨authGMW2Sim_polyBounded cap, ?_, ?_⟩
  · rw [UC.advantage, hEq, Game.advantage_self]
  · rw [hEq]
    dsimp only [exec]
    rw [Machine.eval_run_eq_bind_closeEval]
    let mkSt (sS : AGMWSimState) (sF : AuthGMWState 2) :
        (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 ∅).State := (sS, sF)
    have hinit :
        (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 ∅).init.eval =
          PMF.pure (mkSt (AGMWSimState.init 1 ∅) { cap := 1 }) := by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        authGMW2Sim, fAuthGMW, IdealFunctionality.toProtocol, cap, mkSt]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hstep (i : Fin 2) (x : AuthGMWInput 2) (sS : AGMWSimState) (sF : AuthGMWState 2) :
        Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 ∅).handle
          (.inl (i, x))).run (mkSt sS sF)) =
          PMF.pure ((sF.onInput i x).1, mkSt sS (sF.onInput i x).2) := by
      refine (closeEval_authGMW2Ideal_party cap 0 ∅ i x sS sF).trans ?_
      rw [ite_eq_right (Finset.notMem_empty i)]
      rfl
    rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [Z]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp [AuthGMWState.onInput]

/-- Smoke test for `authGMW2HonestEnv` and `eval_exec_authGMW2HonestEnv`: verifies threshold
completeness (`6 ≤ cap κ`), ideal-world agreement via `authGMW2Sim`, and `0` UC advantage on
concrete honest executions at `cap := fun _ => 6`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 6
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅
        (authGMW2HonestEnv true true) 0 []).eval = PMF.pure true ∧
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅
          (authGMW2HonestEnv true false) 0 [false]).eval = PMF.pure true ∧
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) ∅
          (authGMW2HonestEnv false true) 0 []).eval = PMF.pure true ∧
      UC.advantage (authGMW2Protocol cap) (fAuthGMW 2 cap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2Sim cap) ∅ (authGMW2HonestEnv false false) 0 [] = 0 := by
  intro cap
  refine ⟨eval_exec_authGMW2HonestEnv cap 0 (by decide) true true [],
    eval_exec_authGMW2HonestEnv cap 0 (by decide) true false [false], ?_, ?_⟩
  · rw [← eval_exec_authGMW2_bothHonest cap 0 (Finset.notMem_empty 0) (Finset.notMem_empty 1)
      (authGMW2HonestEnv false true) []]
    exact eval_exec_authGMW2HonestEnv cap 0 (by decide) false true []
  · rw [UC.advantage, eval_exec_authGMW2_bothHonest cap 0 (Finset.notMem_empty 0)
      (Finset.notMem_empty 1) (authGMW2HonestEnv false false) [], Game.advantage_self]

open AuthGMW2OC in
private theorem agmwConcreteMulTrace (b : Bool) :
    let s₀ := HComMulState.init 10 {0}
    let a := s₀.setBankBit 1 1 b
    let c := agmwSimProveAnd 1 0 0 0 (agmwSetBankOpened a 1 [] false)
    let d := (c.stepInput 0 (.commit 0 true)).2
    let e := (d.stepInput 1 (.reqMul 0 ⟨0, 1, 2, 3⟩)).2
    let f := (e.stepInput 0 (.reqMul 0 ⟨0, 1, 2, 3⟩)).2
    let g := (agmwSimStepBackdoor (.computeMul 0 true) f).2
    let k := (agmwSimStepBackdoor (.commitMulOut 0 0) g).2
    let k' := (agmwSimStepBackdoor (.commitMulOut 0 1) k).2
    let m := (agmwSimStepBackdoor (.deliverMul 0 0) k').2
    (agmwBank k' 1).bits 3 = some (!b) ∧
      (m.stepInput 0 (.queryMul 0)).1 = some (.mulShare 0 true) ∧
      (1 : Fin 2) ∉ f.corrupt ∧ (1 : Fin 2) ∉ g.corrupt ∧
      (1 : Fin 2) ∉ k.corrupt ∧ (1 : Fin 2) ∉ k'.corrupt := by
  intro s₀ a c d e f g k k' m
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hc : c = { agmwSetBankOpened a 1 [] false with
      hcomAnd := (agmwSetBankOpened a 1 [] false).hcomAnd.setAnd 1 0 (.pending 0 0) } := by
    simp [c, agmwSimProveAnd, agmwSetBankOpened, a, HComMulState.setBankBit, s₀,
      HComMulState.init, HComAndState.init, HCom2State.init]
  have hd : d = c.setBankBit 0 0 true := by
    simp [d, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, hc, agmwSetBankOpened, a, HComMulState.setBankBit,
      s₀, HComMulState.init, HComAndState.init, HCom2State.init, HComAndState.setAnd, h01]
  have he : e = d.setMul 0
      { d.mulSlots 0 with req := Function.update (d.mulSlots 0).req 1 (some ⟨0, 1, 2, 3⟩) } := by
    simp [e, HComMulState.stepInput, hd, HComMulState.cap, HComMulState.setBankBit, hc,
      agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init, HCom2State.init,
      HComAndState.setAnd, MulSpec.inBounds, h01]
  have hf : f = e.setMul 0
      { e.mulSlots 0 with req := Function.update (e.mulSlots 0).req 0 (some ⟨0, 1, 2, 3⟩) } := by
    simp [f, HComMulState.stepInput, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, MulSpec.inBounds, h01]
  have hg : g = f.setMul 0 { f.mulSlots 0 with shares := some (true, !b) } := by
    simp [g, agmwSimStepBackdoor, hf, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, agmwBank, HComMulState.corruptMulShares, h01, h10]
  have hk : k = (g.setMul 0 { g.mulSlots 0 with
      outCommitted := Function.update (g.mulSlots 0).outCommitted 0 true }).setBankBit 0 2
      true := by
    simp [k, agmwSimStepBackdoor, hg, hf, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, agmwBank, h01]
  have hk' : k' = (k.setMul 0 { k.mulSlots 0 with
      outCommitted := Function.update (k.mulSlots 0).outCommitted 1 true }).setBankBit 1 3
      (!b) := by
    simp [k', agmwSimStepBackdoor, hk, hg, hf, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, agmwBank, h01, h10]
  have hm : m = k'.setMul 0
      { k'.mulSlots 0 with delivered := Function.update (k'.mulSlots 0).delivered 0 true } := by
    simp [m, agmwSimStepBackdoor, hk', hk, hg, hf, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, agmwBank, h01, h10]
  refine ⟨by simp [hk', bank_setBit_self], ?_, ?_, ?_, ?_, ?_⟩
  · simp [hm, hk', hk, hg, hf, he, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      hd, HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init,
      HComAndState.init, HCom2State.init, HComAndState.setAnd, h01]
  all_goals simp [hf, hg, hk, hk', he, hd, hc, HComMulState.setMul, HComMulState.setBankBit,
    agmwSetBankOpened, a, s₀, HComMulState.init]

open AuthGMW2OC in
private example :
    let s₀ := HComMulState.init 10 {0}
    let a₁ := s₀.setBankBit 1 1 true
    let a₂ := s₀.setBankBit 1 1 false
    let b₁ := agmwSetBankOpened a₁ 1 [] false
    let b₂ := agmwSetBankOpened a₂ 1 [] false
    let c₁ := agmwSimProveAnd 1 0 0 0 b₁
    let c₂ := agmwSimProveAnd 1 0 0 0 b₂
    let d₁ := (c₁.stepInput 0 (.commit 0 true)).2
    let d₂ := (c₂.stepInput 0 (.commit 0 true)).2
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let e₁ := (d₁.stepInput 1 (.reqMul 0 sp)).2
    let e₂ := (d₂.stepInput 1 (.reqMul 0 sp)).2
    let f₁ := (e₁.stepInput 0 (.reqMul 0 sp)).2
    let f₂ := (e₂.stepInput 0 (.reqMul 0 sp)).2
    let g₁ := (agmwSimStepBackdoor (.computeMul 0 true) f₁).2
    let g₂ := (agmwSimStepBackdoor (.computeMul 0 true) f₂).2
    let k₁ := (agmwSimStepBackdoor (.commitMulOut 0 0) g₁).2
    let k₂ := (agmwSimStepBackdoor (.commitMulOut 0 0) g₂).2
    let k₁' := (agmwSimStepBackdoor (.commitMulOut 0 1) k₁).2
    let k₂' := (agmwSimStepBackdoor (.commitMulOut 0 1) k₂).2
    let m₁ := (agmwSimStepBackdoor (.deliverMul 0 0) k₁').2
    let m₂ := (agmwSimStepBackdoor (.deliverMul 0 0) k₂').2
    (agmwBank a₁ 1).bits 1 ≠ (agmwBank a₂ 1).bits 1 ∧
      (agmwBank k₁' 1).bits 3 ≠ (agmwBank k₂' 1).bits 3 ∧
      (m₁.stepInput 0 (.queryMul 0)).1 = some (.mulShare 0 true) ∧
      (m₁.stepInput 0 (.queryMul 0)).1 = (m₂.stepInput 0 (.queryMul 0)).1 := by
  intro s₀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ sp e₁ e₂ f₁ f₂ g₁ g₂ k₁ k₂ k₁' k₂' m₁ m₂
  have h10 : (1 - 1 : Fin 2) = 0 := rfl
  have hp0 : AGMWMulPubEq s₀ s₀ := ⟨rfl, fun _ => ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have ho0 : HMOutSound s₀ := fun _ _ h => by simp [s₀, HComMulState.init] at h
  have hpc := pubEq_simProveAnd (pubEq_setBankOpened (pubEq_setBankBit hp0 1 1 true false) 1 []
    false) 1 0 0 0
  have hcbc : agmwBank c₁ 0 = agmwBank c₂ 0 := by
    simp [c₁, c₂, agmw_bank_simProveAnd, b₁, b₂, bank_setOpened_ne, a₁, a₂, bank_setBit_ne]
  have hcmc : CorruptMulEq 0 c₁ c₂ := fun _ _ _ h => by
    simp [c₁, agmw_mul_simProveAnd, b₁, agmwSetBankOpened, a₁, HComMulState.setBankBit, s₀,
      HComMulState.init] at h
  have ho1f : HMOutSound f₁ := (((((ho0.setBankBit true rfl).setBankOpened 1 [] false).simProveAnd
    1 0 0 0).stepInput 0 (.commit 0 true)).stepInput 1 (.reqMul 0 sp)).stepInput 0 (.reqMul 0 sp)
  have ho2f : HMOutSound f₂ := (((((ho0.setBankBit false rfl).setBankOpened 1 [] false).simProveAnd
    1 0 0 0).stepInput 0 (.commit 0 true)).stepInput 1 (.reqMul 0 sp)).stepInput 0 (.reqMul 0 sp)
  have hd := pubEq_corrupt_stepInput (h := 1) hpc hcbc hcmc (.commit 0 true)
  rw [h10] at hd
  have hcbe : agmwBank e₁ 0 = agmwBank e₂ 0 := by simpa [e₁, e₂, bank_reqMul] using hd.2.2.1
  have hf := pubEq_corrupt_stepInput (h := 1) (pubEq_reqMul hd.2.1 1 0 sp) hcbe
    (corruptMul_reqMul hd.2.2.2.1 1 0 sp) (.reqMul 0 sp)
  rw [h10] at hf
  obtain ⟨hk1', hm1q, hhf, hhg, hhk, hhk'⟩ := agmwConcreteMulTrace true
  have ho1g := ho1f.simStepBackdoor (.computeMul 0 true)
  have ho2g := ho2f.simStepBackdoor (.computeMul 0 true)
  have hg := pubEq_simStepBackdoor hhf hf.2.1 ho1f ho2f hf.2.2.1 hf.2.2.2.1 (.computeMul 0 true)
  have ho1k := ho1g.simStepBackdoor (.commitMulOut 0 0)
  have ho2k := ho2g.simStepBackdoor (.commitMulOut 0 0)
  have hk := pubEq_simStepBackdoor hhg hg.2.1 ho1g ho2g hg.2.2.1 hg.2.2.2 (.commitMulOut 0 0)
  have hk' := pubEq_simStepBackdoor hhk hk.2.1 ho1k ho2k hk.2.2.1 hk.2.2.2 (.commitMulOut 0 1)
  have hm := pubEq_simStepBackdoor hhk' hk'.2.1 (ho1k.simStepBackdoor (.commitMulOut 0 1))
    (ho2k.simStepBackdoor (.commitMulOut 0 1)) hk'.2.2.1 hk'.2.2.2 (.deliverMul 0 0)
  have hq := pubEq_corrupt_stepInput (h := 1) hm.2.1 hm.2.2.1 hm.2.2.2 (.queryMul 0)
  rw [h10] at hq
  refine ⟨by simp [a₁, a₂, bank_setBit_self], ?_, hm1q, hq.1⟩
  rw [hk1', (agmwConcreteMulTrace false).1]
  simp

/-- Smoke test for single-corrupt exact simulation of `authGMW2Protocol` covering both `C = {0}`
and `C = {1}`: verifies zero UC advantage at `cap = 1` and boundary `cap = 0`, corrupt-party input
suppression, and real-world `.abort` propagation to the honest party's `queryWire`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 1
    let Z (h : Fin 2) : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR :=
      fun _ _ => do
        let r₁ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
          (.inl (1 - h, .commitInput 0 0 true))
        let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl .abort)))
        let r₂ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl (h, .queryWire 0))
        pure (r₁.isNone && r₂ == some .aborted)
    ∀ h : Fin 2,
      UC.advantage (authGMW2Protocol cap) (fAuthGMW 2 cap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2Sim cap) {1 - h} (Z h) 0 [] = 0 ∧
      UC.advantage (authGMW2Protocol (fun _ => 0)) (fAuthGMW 2 (fun _ => 0)).toProtocol
        (dummyAdversary 2 _ _) (authGMW2Sim (fun _ => 0)) {1 - h} (Z h) 0 [] = 0 ∧
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) {1 - h} (Z h) 0 []).eval =
        PMF.pure true := by
  intro cap Z h
  have hh : h ∉ ({1 - h} : Finset (Fin 2)) := by fin_cases h <;> decide
  have hc : 1 - h ∈ ({1 - h} : Finset (Fin 2)) := Finset.mem_singleton_self _
  have hnb :
      ¬ ((0 : Fin 2) ∈ ({1 - h} : Finset (Fin 2)) ∧ (1 : Fin 2) ∈ ({1 - h} : Finset (Fin 2))) := by
    fin_cases h <;> decide
  have hEq := eval_exec_authGMW2_oneCorrupt cap 0 h hh hc (Z h) []
  refine ⟨by rw [UC.advantage, hEq, Game.advantage_self],
    by rw [UC.advantage, eval_exec_authGMW2_oneCorrupt _ 0 h hh hc (Z h) [], Game.advantage_self],
    ?_⟩
  rw [hEq, exec, Machine.eval_run_eq_bind_closeEval]
  let mkSt (sS : AGMWSimState) (sF : AuthGMWState 2) :
      (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 {1 - h}).State := (sS, sF)
  have hinit :
      (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 {1 - h}).init.eval =
        PMF.pure (mkSt (AGMWSimState.init 1 {1 - h}) { cap := 1 }) := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      authGMW2Sim, fAuthGMW, IdealFunctionality.toProtocol, cap, mkSt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  have hparty (i : Fin 2) (x : AuthGMWInput 2) (sS : AGMWSimState) (sF : AuthGMWState 2) :
      Machine.closeEval
        (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 {1 - h}).handle
          (.inl (i, x))).run (mkSt sS sF)) =
        PMF.pure (if i ∈ ({1 - h} : Finset (Fin 2)) then (none, mkSt sS sF)
          else ((sF.onInput i x).1, mkSt sS (sF.onInput i x).2)) := by
    refine (closeEval_authGMW2Ideal_party cap 0 {1 - h} i x sS sF).trans ?_
    split_ifs <;> rfl
  have habort (sS : AGMWSimState) (sF : AuthGMWState 2) :
      Machine.closeEval
        (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 {1 - h}).handle
          (.inr (.inr (.inl .abort)))).run (mkSt sS sF)) =
        PMF.pure (.inr (.inl .ack),
          mkSt { sS with party := agmwSetAbort {1 - h} sS.party }
            { sF with aborted := true }) := by
    have hne : ({1 - h} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty _
    refine (closeEval_authGMW2Ideal_net cap 0 {1 - h} .abort sS sF).trans ?_
    simp only [agmwSimNet, ite_eq_left hne, ite_eq_right hnb, agmwSimRun_bind, agmwSimRun_back,
      agmwSimRun_pure, PMF.pure_bind, PMF.pure_map, AuthGMWState.onBackdoor]
    rfl
  rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
  dsimp only [Z]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hparty, ite_eq_left hc,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, habort,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hparty,
    ite_eq_right hh, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  simp [AuthGMWState.onInput]

/-! ### Concrete non-vacuity and boundary checks for `HComMulRealize` and `HComMulCompleteness` -/

-- External `module` usability client and boundary witness for `HComMulRealize` and
-- `HComMulCompleteness`:
-- 1. `advantage_hComMul_dummy_le` yields exact `0` advantage at boundary `cap = 0` across all
--    four static corruption sets `∅`, `{0}`, `{1}`, `{0, 1}`, and a strictly sub-`1` concrete
--    bound `(5 / 16 < 1)` at `cap = 1`, `κ = 3`.
-- 2. `realizesWithin_hComMul`, `realizes_hComMul`, `realizes_hComMul_of_fot`,
--    `hComMulProtocolOfFot_polyBounded`, and honest-run completeness `eval_exec_hComMulHonestEnv`
--    instantiate at `cap κ = κ + 4`.
-- 3. `MulSpec.inBounds` accepts distinct in-range slots `⟨0, 1, 2, 3⟩` at `cap = 4` while
--    rejecting aliased output slots (`idU = idA`, `idV = idB`) and out-of-range slots (`4`),
--    which `HComMulState.stepInput` ignores as no-ops; pre-`reqMul` `stepBackdoor (.abortMul 0 0)`
--    is rejected as a no-op, whereas post-`reqMul` `abortMul 0 0` marks party `0` aborted and
--    blocks `computeMul 0 false` when sole honest party `0` has aborted (`C = {1}`).
private example
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) :
    (∀ C : Finset (Fin 2),
      advantage (hComMulProtocol fun _ => 0) (fHComMul fun _ => 0).toProtocol
        (dummyAdversary 2 _ _) (hComMulSim fun _ => 0) C Z 0 [] = 0) ∧
    (advantage (hComMulProtocol fun _ => 1) (fHComMul fun _ => 1).toProtocol
        (dummyAdversary 2 _ _) (hComMulSim fun _ => 1) {0} Z 3 [] < 1) ∧
    RealizesWithin (hComMulProtocol fun κ => κ + 4) (fHComMul fun κ => κ + 4)
      (compSimPoly 4)
      (fun _ _ κ => ((κ + 4 : ℕ) : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
    Realizes (hComMulProtocol fun κ => κ + 4) (fHComMul fun κ => κ + 4) ∧
    Realizes (hComMulProtocolOfFot fun κ => κ + 4) (fHComMul fun κ => κ + 4) ∧
    (∃ p, (hComMulProtocolOfFot fun κ => κ + 4).PolyBounded p) ∧
    (∀ a b : Bool,
      (exec (hComMulProtocol fun κ => κ + 4) (dummyAdversary 2 _ _) ∅
        (hComMulHonestEnv (fun κ => κ + 4) a b) 0 []).eval = PMF.pure true) ∧
    (MulSpec.inBounds 4 ⟨0, 1, 2, 3⟩ = true ∧
      MulSpec.inBounds 4 ⟨0, 1, 0, 3⟩ = false ∧
      MulSpec.inBounds 4 ⟨0, 1, 2, 1⟩ = false ∧
      MulSpec.inBounds 4 ⟨0, 1, 2, 4⟩ = false) ∧
    (((HComMulState.init 4 ∅).stepInput 0 (.reqMul 0 ⟨0, 1, 0, 3⟩)).2 = HComMulState.init 4 ∅) ∧
    (HComMulState.stepBackdoor (.abortMul 0 0) (HComMulState.init 4 ∅) =
      pure (.ack, HComMulState.init 4 ∅)) ∧
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let sReq := (((((HComMulState.init 4 {1}).stepInput 0 (.commit 0 true)).2.stepInput
      1 (.commit 1 true)).2.stepInput 0 (.reqMul 0 sp)).2.stepInput 1 (.reqMul 0 sp)).2
    let sAb := sReq.setMul 0
      { sReq.mulSlots 0 with aborted := Function.update (sReq.mulSlots 0).aborted 0 true }
    (sReq.stepBackdoor (.abortMul 0 0) = pure (.ack, sAb) ∧
      (sAb.stepInput 0 (.queryMul 0)).1 = some .aborted ∧
      sAb.stepBackdoor (.computeMul 0 false) = pure (.ack, sAb)) := by
  have hpb : PolynomiallyBounded (fun κ => κ + 4) := by fun_prop
  refine ⟨fun C => le_antisymm ?_ zero_le, ?_, realizesWithin_hComMul _, realizes_hComMul hpb,
    realizes_hComMul_of_fot hpb, ⟨_, hComMulProtocolOfFot_polyBounded (pCap := Polynomial.X + 4)
      fun κ => by simp⟩,
    fun a b => eval_exec_hComMulHonestEnv (fun κ => κ + 4) 0 (by decide) a b [],
    by decide, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
  · simpa using advantage_hComMul_dummy_le (fun _ => 0) C Z 0 []
  · exact lt_of_le_of_lt (advantage_hComMul_dummy_le (fun _ => 1) {0} Z 3 []) (by norm_num)

/-! ### Concrete non-vacuity and boundary checks for `AuthGMWFromHComMul.Realize` -/

/-- External-`module` usability and boundary witness for `AuthGMWFromHComMul.Realize`: exercises
full-`C` exact zero-error simulation across all four static corruption sets (including the `cap = 0`
boundary), `RealizesWithin` / `Realizes` for `authGMW2Protocol`, and the composed `fHComMul`-hybrid
2PC realization `maliciousGMW2FromHComMulProtocol` on `andCircuit`. -/
private example (cap : ℕ → ℕ)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR)
    (ZSFE : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (RoutedNetQ 2 (SFEInput (BitString 1))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ))
      (RoutedNetR (SFEOutput (BitString 1))
        (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR))) :
    (∀ C : Finset (Fin 2),
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) C Z 0 []).eval =
        (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z 0 []).eval) ∧
    (exec (authGMW2Protocol (fun _ => 0)) (dummyAdversary 2 _ _) Finset.univ Z 0 []).eval =
      (exec (fAuthGMW 2 (fun _ => 0)).toProtocol (authGMW2Sim (fun _ => 0))
        Finset.univ Z 0 []).eval ∧
    RealizesWithin (authGMW2Protocol cap) (fAuthGMW 2 cap)
      (compSimPoly 3) (fun _ _ _ => 0) ∧
    Realizes (authGMW2Protocol cap) (fAuthGMW 2 cap) ∧
    (maliciousGMW2FromHComMulProtocol 1 1 andCircuit).PolyBounded
      (Polynomial.C (12 * gmwHybridBudget 2 1 1 andCircuit + 23)) ∧
    (∀ Cset : Finset (Fin 2),
      (exec (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
          (dummyAdversary 2 _ _) Cset ZSFE 0 []).eval =
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
          (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
            (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit)))) Cset ZSFE 0 []).eval) ∧
    RealizesWithin (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit))
      (compSimPoly 24) (fun _ _ _ => 0) ∧
    Realizes (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)) :=
  ⟨fun C => eval_exec_authGMW2_dummy_eq cap C Z 0 [],
    eval_exec_authGMW2_dummy_eq (fun _ => 0) Finset.univ Z 0 [],
    realizesWithin_authGMW2_of_syncBarrier cap,
    realizes_authGMW2_of_syncBarrier cap,
    maliciousGMW2FromHComMulProtocol_polyBounded 1 1 andCircuit,
    fun Cset => eval_exec_maliciousGMW2FromHComMul_dummy_eq 1 1 andCircuit Cset ZSFE 0 [],
    realizesWithin_maliciousGMW2FromHComMul_of_syncBarrier 1 1 andCircuit,
    realizes_maliciousGMW2FromHComMul_of_syncBarrier 1 1 andCircuit⟩

/-- Concrete non-vacuous execution witnesses for `AuthGMWFromHComMul.Realize`:
both-corrupt (`C = Finset.univ`) input suppression on `authGMW2Protocol` and honest-party
pre-delivery polling on `maliciousGMW2FromHComMulProtocol 1 1 andCircuit` at `C = ∅`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 1
    let ZBoth : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR := fun _ _ => do
      let r ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .commitInput 0 0 true))
      pure r.isNone
    let ZSFE : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (RoutedNetQ 2 (SFEInput (BitString 1))
          (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ))
        (RoutedNetR (SFEOutput (BitString 1))
          (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR)) := fun _ _ => do
      let r₁ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .input fun _ => true))
      let r₂ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .query))
      pure (r₁.isNone && r₂.isNone)
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) Finset.univ ZBoth 0 []).eval =
        PMF.pure true ∧
      (exec (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
        (dummyAdversary 2 _ _) ∅ ZSFE 0 []).eval = PMF.pure true := by
  intro cap ZBoth ZSFE
  refine ⟨?_, ?_⟩
  · rw [eval_exec_authGMW2_dummy_eq cap Finset.univ ZBoth 0 [], exec,
      Machine.eval_run_eq_bind_closeEval]
    let mkSt (sS : AGMWSimState) (sF : AuthGMWState 2) :
        (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 Finset.univ).State := (sS, sF)
    have hinit :
        (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 Finset.univ).init.eval =
          PMF.pure (mkSt (AGMWSimState.init 1 Finset.univ) { cap := 1 }) := by
      simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        authGMW2Sim, fAuthGMW, IdealFunctionality.toProtocol, cap, mkSt, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind]
    have hstep :
        Machine.closeEval
          (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 Finset.univ).handle
            (.inl ((0 : Fin 2), .commitInput 0 0 true))).run
              (mkSt (AGMWSimState.init 1 Finset.univ) { cap := 1 })) =
          PMF.pure (none, mkSt (AGMWSimState.init 1 Finset.univ) { cap := 1 }) := by
      refine (closeEval_authGMW2Ideal_party cap 0 Finset.univ 0
        (.commitInput 0 0 true) _ _).trans ?_
      simp only [Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [ZBoth]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  · rw [eval_exec_maliciousGMW2FromHComMul_dummy_eq 1 1 andCircuit ∅ ZSFE 0 [], exec,
      Machine.eval_run_eq_bind_closeEval]
    let S := compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
      (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit))) 0 ∅
    let M := execMachine (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
      (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
        (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit)))) 0 ∅
    let mkSt (sA : S.State) (sF : SFEState 2 (BitString 1)) : M.State := (sA, sF)
    have hstep (x : SFEInput (BitString 1)) (sA : S.State) (sF : SFEState 2 (BitString 1)) :
        Machine.closeEval ((M.handle (.inl ((0 : Fin 2), x))).run (mkSt sA sF)) =
          PMF.pure ((SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) 0 x sF).1,
            mkSt sA (SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) 0 x sF).2) := by
      simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
        Machine.liftRight, corruptRouter, fsfe, IdealFunctionality.toProtocol, StateT.run,
        ProbOracleComp.sample_pure]
      rfl
    have hinit : M.init.eval = S.init.eval.map fun sA => mkSt sA {} := by
      simp only [M, S, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
        corruptRouter, fsfe, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, PMF.map]
      rfl
    change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (ZSFE 0 []) s)).map Prod.fst) =
      PMF.pure true
    rw [hinit, PMF.bind_map]
    refine (congrArg (PMF.bind S.init.eval) (funext fun sA => ?_)).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_def, ZSFE]
    rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      hstep, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    simp [SFEState.input, SFEState.partyOutput]

/-- Non-vacuity witness: `authGMW2ProtocolOfFot` satisfies an explicit polynomial call-budget
bound and realizes `fAuthGMW 2 (fun κ => κ + 4)` in the bit-OT hybrid model. -/
private theorem authGMW2OfFot_linearCap_bounds :
    (∃ p : Polynomial ℕ, (authGMW2ProtocolOfFot (fun κ => κ + 4)).PolyBounded p) ∧
      Realizes (authGMW2ProtocolOfFot (fun κ => κ + 4)) (fAuthGMW 2 (fun κ => κ + 4)) := by
  have hcap : ∀ κ, (fun κ => κ + 4) κ ≤ (Polynomial.X + Polynomial.C 4).eval κ := fun κ => by
    simp
  exact
    ⟨⟨_, authGMW2ProtocolOfFot_polyBounded hcap⟩,
      realizes_authGMW2_of_fot_syncBarrier
        ⟨2, Filter.eventually_atTop.2 ⟨4, fun n hn => by dsimp only; rw [sq]; nlinarith⟩⟩⟩

/-- Non-vacuity witness: `maliciousGMW2ProtocolOfFot` has a strictly positive polynomial budget at
`κ = 0` and satisfies `realizes_maliciousGMW2_of_fot_syncBarrier` on both `andCircuit` and the
asymmetric two-gate `asymAndNotCircuit`. -/
private theorem maliciousGMW2OfFot_instantiations :
    (∃ p : Polynomial ℕ,
      (maliciousGMW2ProtocolOfFot 1 1 andCircuit).PolyBounded p ∧ 0 < p.eval 0) ∧
      Realizes (maliciousGMW2ProtocolOfFot 1 1 andCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)) ∧
      Realizes (maliciousGMW2ProtocolOfFot 1 1 UCGMW2PCProtocol.asymAndNotCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 UCGMW2PCProtocol.asymAndNotCircuit)) := by
  refine ⟨⟨_, maliciousGMW2ProtocolOfFot_polyBounded 1 1 andCircuit, ?_⟩,
    realizes_maliciousGMW2_of_fot_syncBarrier 1 1 andCircuit,
    realizes_maliciousGMW2_of_fot_syncBarrier 1 1 UCGMW2PCProtocol.asymAndNotCircuit⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat]
  omega

/-- Concrete execution sanity check: when both parties are corrupted (`C = Finset.univ`), routing a
party `.commitInput` query into `authGMW2ProtocolOfFot` suppresses the query (`none`) without
invoking the underlying bit-OT stack. -/
private theorem authGMW2OfFot_corrupt_commitInput_none
    (s : ((authGMW2ProtocolOfFot (fun κ => κ + 4)) 0 Finset.univ).State) :
    Machine.closeEval
      (((corruptRouter Finset.univ
        (authGMW2ProtocolOfFot (fun κ => κ + 4) 0 Finset.univ)).handle
          (.inl ((0 : Fin 2), .commitInput 0 0 false))).run s) =
      PMF.pure (none, s) := by
  rcases s with ⟨sρ, sσ⟩
  dsimp only [authGMW2ProtocolOfFot]
  have h := closeEval_corruptRouter_compose_party_pure
    (authGMW2Hybrid (fun κ => κ + 4))
    (hComMulProtocolOfFot (authGMW2MulCap (fun κ => κ + 4)))
    0 Finset.univ 0 (.commitInput 0 0 false) sρ sρ sσ none
    fun hi => False.elim (hi (Finset.mem_univ 0))
  simp only [Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Concrete non-vacuous execution check on `maliciousGMW2ProtocolOfFot 1 1 andCircuit` when both
parties are corrupted (`C = Finset.univ`): `.input` and `.query` are suppressed to `none` and the
execution evaluates to `PMF.pure true`. Also verifies the `C = ∅` `Realizes` interface on `Z`. -/
private theorem maliciousGMW2OfFot_andCircuit_exec_and_realizes :
    let v : BitString 1 := fun _ => false
    let Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _ :=
      fun _ _ => do
        let r₁ ← queryParty 0 (SFEInput.input v)
        let r₂ ← queryParty 0 (SFEInput.query : SFEInput (BitString 1))
        pure (r₁.isNone && r₂.isNone)
    (exec (maliciousGMW2ProtocolOfFot 1 1 andCircuit)
        (dummyAdversary 2 _ _) Finset.univ Z 0 []).eval = PMF.pure true ∧
      ∃ S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
          (SFEBackdoor 2) (SFEBackdoorReply 2) _ _,
        (∃ p : Polynomial ℕ, S.PolyBounded p) ∧
          ∃ ν : ℕ → ℝ≥0, Crypto.Negligible ν ∧ ∀ κ,
            advantage (maliciousGMW2ProtocolOfFot 1 1 andCircuit)
              (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
              (dummyAdversary 2 _ _) S ∅ (fun κ z => Z κ z) κ [] ≤ ν κ := by
  intro v Z
  refine ⟨?_, ?_⟩
  · rw [exec, Machine.eval_run_eq_bind_closeEval]
    let M := execMachine (maliciousGMW2ProtocolOfFot 1 1 andCircuit) (dummyAdversary 2 _ _)
      0 Finset.univ
    refine (congrArg (PMF.bind M.init.eval) (funext fun s => ?_)).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def, Z]
    rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      execMachine_handle_inl_of_mem _ _ 0 Finset.univ (Finset.mem_univ 0), StateT.run_pure,
      Machine.closeEval_pure, PMF.pure_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,
      execMachine_handle_inl_of_mem _ _ 0 Finset.univ (Finset.mem_univ 0), StateT.run_pure,
      Machine.closeEval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  · have hZ : Environment.PolyBounded (fun κ z => Z κ z) (Polynomial.C 2) := by
      intro _ _
      rw [Polynomial.eval_C]
      exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
    obtain ⟨S, pS, hS, hbound⟩ := realizes_maliciousGMW2_of_fot_syncBarrier 1 1 andCircuit
      _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
    obtain ⟨ν, hneg, hle⟩ := hbound (Polynomial.C 2)
    exact ⟨S, ⟨pS, hS⟩, ν, hneg, fun κ => hle ∅ _ hZ κ []⟩

/-- Positive and negative `wireCmd`-agreement and `C`-dependence witnesses on
`authGMW2Protocol (fun _ => 1)`: when party `0` commits `.input 0` (`true`) and party `1` either
matches with `.input 0` (`false`, run `E1`) or mismatches with `.gate (.const true)` (run `E2`),
both runs produce the exact same `fHComMul` state after bank-`0` commit delivery and bank-`1`
commit/opening delivery; at `C = ∅`, `finalizeWire 0 (.input 0)` marks wire `0` ready in `E1` and
keeps wire `0` unfinalized in `E2`, whereas on the same mismatched state `E2` at `C = {1}`,
`finalizeWire 0 (.input 0)` marks honest party `0` ready (`some .wireReady`). -/
private example :
    let hm0 := HComMulState.init 7 ∅
    let st0 : Fin 2 → AGMWPartyState := fun _ => {}
    let p0 := (st0 0 |>.onInput 1 0 (.commitInput 0 0 true)).2
    let p1Match := (st0 1 |>.onInput 1 1 (.commitInput 0 0 false)).2
    let p1Mis := (st0 1 |>.onInput 1 1 (.gate 0 (.const true))).2
    let stepStart (p1 : AGMWPartyState) :=
      let s1 := agmwRealNetStep 1 ∅ (.startWire 0 0 (.input 0))
        (Function.update (Function.update st0 0 p0) 1 p1) hm0
      let s2 := agmwRealNetStep 1 ∅
        (.startWire 1 0 (if p1.wireCmd 0 = some (.input 0) then .input 0 else .gate (.const true)))
        s1.1 s1.2
      let hmDel : HComMulState :=
        { s2.2 with hcomAnd :=
            (((s2.2.hcomAnd.stepBackdoor (.hcom ⟨0, .deliverCommit 1⟩)).2.stepBackdoor
              (.hcom ⟨1, .deliverCommit 1⟩)).2.stepBackdoor
              (.hcom ⟨1, .deliverOpen [1]⟩)).2 }
      (s2.1, hmDel)
    let e1 := stepStart p1Match
    let e2 := stepStart p1Mis
    let f1 := agmwRealNetStep 1 ∅ (.finalizeWire 0 (.input 0)) e1.1 e1.2
    let f2 := agmwRealNetStep 1 ∅ (.finalizeWire 0 (.input 0)) e2.1 e2.2
    let f2Corrupt := agmwRealNetStep 1 {1} (.finalizeWire 0 (.input 0)) e2.1 e2.2
    e1.1 0 = e2.1 0 ∧ e1.2 = e2.2 ∧
      ((f1.1 0).onInput 1 0 (.queryWire 0)).1 = some .wireReady ∧
      ((f1.1 1).onInput 1 1 (.queryWire 0)).1 = some .wireReady ∧
      ((f2.1 0).onInput 1 0 (.queryWire 0)).1 = none ∧
      ((f2.1 1).onInput 1 1 (.queryWire 0)).1 = none ∧
      ((f2Corrupt.1 0).onInput 1 0 (.queryWire 0)).1 = some .wireReady :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative faultless `C = ∅` `.abort` witness (on both `authGMW2Protocol` and
`maliciousGMW2FromHComMulProtocol 1 1 andCircuit`) paired with a positive `C = {1}` post-abort
persistence witness: at `C = ∅`, `AGMWNetQ.abort` is a no-op (`agmwSetAbort_empty`), leaving
`queryWire 1 = none` and `SFEInput.query = none`; at `C = {1}`, `.abort` flips honest party `0` to
`aborted = true` so unready wire `1` reports `some .aborted` while already-ready wire `0`
persistently reports `some .wireReady`. -/
private example :
    let stReady : Fin 2 → AGMWPartyState :=
      fun _ => { ready := fun w => decide (w = 0) }
    let afterEmpty := (agmwRealNetStep 2 ∅ .abort stReady (HComMulState.init 13 ∅)).1
    let afterCorrupt := (agmwRealNetStep 2 {1} .abort stReady (HComMulState.init 13 {1})).1
    let ZSFEAbort : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (RoutedNetQ 2 (SFEInput (BitString 1))
          (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ))
        (RoutedNetR (SFEOutput (BitString 1))
          (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR)) := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.inr (.inr (.inl .abort)))))
      let r0 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .query))
      let r1 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), .query))
      pure (r0.isNone && r1.isNone)
    agmwSetAbort ∅ stReady = stReady ∧
      ((afterEmpty 0).onInput 2 0 (.queryWire 1)).1 = none ∧
      ((afterCorrupt 0).onInput 2 0 (.queryWire 0)).1 = some .wireReady ∧
      ((afterCorrupt 0).onInput 2 0 (.queryWire 1)).1 = some .aborted ∧
      (exec (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
        (dummyAdversary 2 _ _) ∅ ZSFEAbort 0 []).eval = PMF.pure true := by
  intro stReady afterEmpty afterCorrupt ZSFEAbort
  refine ⟨agmwSetAbort_empty stReady, by decide, by decide, by decide, ?_⟩
  rw [eval_exec_maliciousGMW2FromHComMul_dummy_eq 1 1 andCircuit ∅ ZSFEAbort 0 [], exec,
    Machine.eval_run_eq_bind_closeEval]
  let S := compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
    (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit))) 0 ∅
  let M := execMachine (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
    (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
      (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit)))) 0 ∅
  let mkSt (sA : S.State) (sF : SFEState 2 (BitString 1)) : M.State := (sA, sF)
  have hp (i : Fin 2) (sA : S.State) (sF : SFEState 2 (BitString 1)) :
      Machine.closeEval ((M.handle (.inl (i, .query))).run (mkSt sA sF)) =
        PMF.pure ((SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) i .query sF).1,
          mkSt sA (SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) i .query sF).2) := by
    simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, fsfe, IdealFunctionality.toProtocol, StateT.run,
      ProbOracleComp.sample_pure]
    rfl
  have hab (sA : S.State) :
      Machine.closeEval ((M.handle (.inr (.inr (.inr (.inr (.inl .abort)))))).run (mkSt sA {})) =
        PMF.pure (.inr (.inr (.inr (.inl .ack))), mkSt sA {}) := by
    rcases sA with ⟨sH, sM⟩
    simp only [M, S, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight, compSim,
      hybridSim, hybridSimMachine, authGMW2Sim, StateT.run]
    exact Machine.closeEval_pure _
  have hinit : M.init.eval = S.init.eval.map fun sA => mkSt sA {} := by
    simp only [M, S, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, fsfe, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map]
    rfl
  change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (ZSFEAbort 0 []) s)).map
    Prod.fst) = PMF.pure true
  rw [hinit, PMF.bind_map]
  refine (congrArg (PMF.bind S.init.eval) (funext fun sA => ?_)).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_def, ZSFEAbort]
  rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hab, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  simp [SFEState.input, SFEState.partyOutput]

end CslibFrontierTests.Crypto.OTCompletenessConcrete

/-!
## External `module`-mode tests for `fMulOTWord` and `fHComAndWord` linear certificates
-/
namespace CslibFrontierTests.Crypto.HComMulWordOTTests

open Cslib Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- External `module`-mode strict-PPT and linear-certificate instantiation tests for
`fHComAndWord_exists_linear_cert`, `fHComAndWord_isPPT`, `fMulOTWord_exists_linear_cert`, and
`fMulOTWord_isPPT`. -/
private example :
    (fHComAndWord (fun _ => 0)).IsPPT hcomAndPartyPort hcomAndBackPort ∧
      (fMulOTWord (fun _ => 0)).IsPPT mulOTPartyPort mulOTBackPort ∧
      (fMulOTWord mulOTLen).IsPPT mulOTPartyPort mulOTBackPort ∧
      (∃ cert : PPTCertificate
          (fun κ C => corruptRouter C ((fHComAndWord (fun κ => κ + 2)).toProtocol κ C))
          WordInterface.empty
          (WordInterface.protocol hcomAndPartyPort
            (WordPort.sum hcomAndPartyPort hcomAndBackPort)),
        ∀ (p : PPTParam 2) q s y,
          y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
            (((corruptRouter p.corrupted
              ((fHComAndWord (fun κ => κ + 2)).toProtocol p.secParam p.corrupted)).handle q).run
              s)) →
          ((WordInterface.protocol hcomAndPartyPort
              (WordPort.sum hcomAndPartyPort hcomAndBackPort)).reply q y.1).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              32 * ((WordInterface.protocol hcomAndPartyPort
                (WordPort.sum hcomAndPartyPort hcomAndBackPort)).request q).length + 192 ∧
          ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              32 * ((WordInterface.protocol hcomAndPartyPort
                (WordPort.sum hcomAndPartyPort hcomAndBackPort)).request q).length + 192) ∧
      (∃ cert : PPTCertificate
          (fun κ C => corruptRouter C ((fMulOTWord mulOTLen).toProtocol κ C))
          WordInterface.empty
          (WordInterface.protocol mulOTPartyPort (WordPort.sum mulOTPartyPort mulOTBackPort)),
        ∀ (p : PPTParam 2) q s y,
          y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
            (((corruptRouter p.corrupted
              ((fMulOTWord mulOTLen).toProtocol p.secParam p.corrupted)).handle q).run s)) →
          ((WordInterface.protocol mulOTPartyPort
              (WordPort.sum mulOTPartyPort mulOTBackPort)).reply q y.1).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              16 * ((WordInterface.protocol mulOTPartyPort
                (WordPort.sum mulOTPartyPort mulOTBackPort)).request q).length + 64 ∧
          ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              16 * ((WordInterface.protocol mulOTPartyPort
                (WordPort.sum mulOTPartyPort mulOTBackPort)).request q).length + 64) := by
  have hlin : ComputableInPolyTime (fun κ => κ + 2) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 2))
  have hmul : ComputableInPolyTime mulOTLen encUnary encUnary :=
    (ComputableInPolyTime.unary_mul' (.const 2)
      (ComputableInPolyTime.unary_add' .id' (.const 1))).unary_add' (.const 1)
  exact ⟨fHComAndWord_isPPT (.const 0), fMulOTWord_isPPT (.const 0), fMulOTWord_isPPT hmul,
    fHComAndWord_exists_linear_cert hlin, fMulOTWord_exists_linear_cert hmul⟩

/-- Concrete behavioral external `module`-mode witness for `eval_exec_fMulOTWord_eq`: both
`(fMulOTWord (fun _ => 2)).toProtocol` and `(fotFixedLen (fun _ => 2)).multiSession MulOTSID`
deliver `[false, true]` when party `0` sends `([true, false], [false, true])`, party `1` chooses
`true`, and the backdoor delivers the session. -/
private example :
    let sid : MulOTSID := ⟨⟨0, 0, 1, 1⟩, 0, 0⟩
    let ZOT : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
        (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
          (SubSessionBackdoor MulOTSID OTBackdoor))
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨sid, .send ⟨[true, false], [false, true]⟩⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((1 : Fin 2), ⟨sid, .choose true⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr ⟨sid, .deliver⟩))
      let r ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), ⟨sid, .query⟩))
      pure (r == some (.delivered [false, true]))
    (exec (fMulOTWord (fun _ => 2)).toProtocol (dummyAdversary 2 _ _) ∅ ZOT 0 []).eval =
        PMF.pure true ∧
      (exec ((fotFixedLen (fun _ => 2)).multiSession MulOTSID).toProtocol
        (dummyAdversary 2 _ _) ∅ ZOT 0 []).eval = PMF.pure true := by
  intro sid ZOT
  have hs :
      (exec ((fotFixedLen (fun _ => 2)).multiSession MulOTSID).toProtocol
          (dummyAdversary 2 _ _) ∅ ZOT 0 []).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    let M := corruptRouter ∅ (((fotFixedLen (fun _ => 2)).multiSession MulOTSID).toProtocol 0 ∅)
    let ot1 : FixedLenOTState :=
      { msgLen := 2, ot := { senderMsgs := some { m₀ := [true, false], m₁ := [false, true] } } }
    let ot2 : FixedLenOTState := { ot1 with ot := { ot1.ot with receiverChoice := some true } }
    let ot3 : FixedLenOTState := { ot2 with ot := { ot2.ot with delivered := true } }
    let sess0 : MulOTSID → Option FixedLenOTState := fun _ => none
    let sess1 := Function.update sess0 sid (some ot1)
    let sess2 := Function.update sess1 sid (some ot2)
    let sess3 := Function.update sess2 sid (some ot3)
    let mkOT : (MulOTSID → Option FixedLenOTState) → M.State := fun sess =>
      show MultiSessionState 2 MulOTSID FixedLenOTState from
        { secParam := 0, corrupted := ∅, sessions := sess }
    change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (ZOT 0 []) s)).map
      Prod.fst) = PMF.pure true
    have hinit : M.init.eval = PMF.pure (mkOT sess0) := by
      simp only [M, mkOT, sess0, corruptRouter, IdealFunctionality.toProtocol,
        IdealFunctionality.multiSession, fotFixedLen, ProbComp.eval_pure]
    have hq0 : Machine.closeEval ((M.handle (.inl ((0 : Fin 2),
        ⟨sid, .send ⟨[true, false], [false, true]⟩⟩))).run (mkOT sess0)) =
          PMF.pure (none, mkOT sess1) := by
      simp only [M, mkOT, sess0, sess1, corruptRouter, Finset.notMem_empty, ↓reduceIte,
        IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        fotFixedLenInput, lazySessionStep, StateT.run, pure_bind, ProbOracleComp.sample_pure,
        Machine.closeEval_pure, Option.isNone_none]
      rfl
    have hq1 : Machine.closeEval ((M.handle (.inl ((1 : Fin 2), ⟨sid, .choose true⟩))).run
        (mkOT sess1)) = PMF.pure (none, mkOT sess2) := by
      simp only [M, mkOT, sess1, sess2, corruptRouter, Finset.notMem_empty, ↓reduceIte,
        IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        fotFixedLenInput, lazySessionStep, StateT.run, pure_bind, ProbOracleComp.sample_pure,
        Machine.closeEval_pure, Function.update_self, one_ne_zero]
      rfl
    have hq2 : Machine.closeEval ((M.handle (.inr (.inr ⟨sid, .deliver⟩))).run (mkOT sess2)) =
        PMF.pure (.inr .ack, mkOT sess3) := by
      simp only [M, mkOT, sess2, sess3, corruptRouter, routeNet_inr, IdealFunctionality.toProtocol,
        IdealFunctionality.multiSession, fotFixedLen, fotFixedLenBackdoor, lazySessionStep,
        StateT.run, pure_bind]
      rfl
    have hq3 : Machine.closeEval ((M.handle (.inl ((1 : Fin 2), ⟨sid, .query⟩))).run
        (mkOT sess3)) = PMF.pure (some (.delivered [false, true]), mkOT sess3) := by
      simp only [M, mkOT, sess3, ot3, ot2, ot1, corruptRouter, Finset.notMem_empty, ↓reduceIte,
        IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        fotFixedLenInput, lazySessionStep, StateT.run, pure_bind, ProbOracleComp.sample_pure,
        Machine.closeEval_pure, Function.update_self, Function.update_idem, one_ne_zero,
        OTState.receiverOutput, OTMessages.select, Bool.false_eq_true]
    rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [ZOT]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq0, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq1, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq2, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq3, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [beq_self_eq_true]
  exact ⟨(eval_exec_fMulOTWord_eq (fun _ => 2) (dummyAdversary 2 _ _) ∅ ZOT 0 []).trans hs, hs⟩

end CslibFrontierTests.Crypto.HComMulWordOTTests

/-! ### Concrete boundary and module-usability witnesses for `HComMulSimWord` -/

section HComMulSimWordTests

open Cslib
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HComMulSimWord
open Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

-- External `module`-mode codec round-trips for `mulOTBackPort`, `chalTripleDecoder`, and
-- `hcomMulSimWordStateDecoder` together with `reqGet` bounds and head-shadowing filtering.
private example :
    let sp : MulSpec := ⟨1, 2, 3, 4⟩
    let sid : MulOTSID := ⟨sp, 5, 2⟩
    let bOT : SubSessionBackdoor MulOTSID OTBackdoor := ⟨sid, .deliver⟩
    let st : HComMulSimWordState :=
      { p0 :=
          { req := [(5, sp)], rBit := [(5, false)], otStarted := [(5, 2)],
            chal1Done := [(5, 2)], chal2 := [((5, 2), [true, false])],
            sessOk := [((5, 2), true)], beaverD := [(5, true)], beaverU := [(5, false)],
            outShare := [(5, false)], aborted := [6] },
        p1 :=
          { req := [(5, sp)], choice := [((5, 2), true)], recvV := [((5, 2), [true, false])],
            ready0 := [(5, 2)], chal1 := [((5, 2), [false, true])],
            check1Ok := [((5, 2), true)], check2Ok := [((5, 2), true)],
            beaverE := [(5, false)], beaverV := [(5, false)], outShare := [(5, false)],
            aborted := [6] },
        ot :=
          { msgs := [(sid, ⟨[true, false], [false, true]⟩)],
            choice := [(sid, true)], deliv := [sid], abort := [] },
        chal1Data := [((5, 2), ⟨[true], [false], [true]⟩)],
        chal2Data := [((5, 2), ⟨[false], [true], [false]⟩)],
        hcom := HComAndWordState.init 10 }
    let reqs : List (ℕ × MulSpec) :=
      [(0, ⟨1, 2, 3, 4⟩), (1, ⟨0, 1, 0, 2⟩), (2, ⟨5, 1, 2, 3⟩),
        (3, ⟨5, 1, 2, 3⟩), (3, ⟨1, 2, 3, 4⟩)]
    chalTripleDecoder.decode (encChalTriple ⟨[true], [false], [true]⟩) =
        ⟨[true], [false], [true]⟩ ∧
      mulOTBackPort.queryDecoder.decode (mulOTBackPort.query bOT) = bOT ∧
      hcomMulSimWordStateDecoder.decode (encHComMulSimWordState st) = st ∧
      reqGet 5 reqs 0 = some ⟨1, 2, 3, 4⟩ ∧
      reqGet 5 reqs 1 = none ∧
      reqGet 5 reqs 2 = none ∧
      reqGet 5 reqs 3 = none :=
  ⟨chalTripleDecoder.decode_enc _, mulOTBackPort.queryDecoder.decode_enc _,
    hcomMulSimWordStateDecoder.decode_enc _, rfl, rfl, rfl, rfl⟩

-- `andSlotIsIdle` and `andSlotIsVerified` distinguish `.idle`, `.pending`, `.verified`, and
-- `.aborted` slots even when bank `0` has `aborted = true`.
private example :
    let h0 := HComAndWordState.init 4
    let h1 : HComAndWordState :=
      { hcom :=
          { bank0 := { h0.hcom.bank0 with aborted := true },
            bank1 := h0.hcom.bank1 },
        andSlots0 := [(1, .pending 0 0), (2, .verified 0 0), (3, .aborted)],
        andSlots1 := [] }
    andSlotIsIdle h1 0 0 = true ∧
      andSlotIsIdle h1 0 1 = false ∧
      andSlotIsIdle h1 0 2 = false ∧
      andSlotIsIdle h1 0 3 = false ∧
      andSlotIsVerified h1 0 0 = false ∧
      andSlotIsVerified h1 0 1 = false ∧
      andSlotIsVerified h1 0 2 = true ∧
      andSlotIsVerified h1 0 3 = false := by
  intro h0 h1
  simp [andSlotIsIdle_eq, andSlotIsVerified_eq, HComAndWordState.toHComAndState_andSlots, h1,
    List.lookup]

-- Concrete `MulOTWordState` send/choose/deliver/abort transitions update `statusOf` flags,
-- width-normalize sender messages to `mulOTLen 0 = 3` in `recvOut`, and prevent post-delivery
-- `abort`.
private example :
    let sp : MulSpec := ⟨0, 0, 1, 1⟩
    let sid : MulOTSID := ⟨sp, 0, 0⟩
    let msgs : OTMessages (List Bool) := ⟨[true, false], [true]⟩
    let ot0 : MulOTWordState := {}
    let ot1 := (ot0.stepIn (mulOTLen 0) true 0 ⟨sid, .send msgs⟩).2
    let ot2 := (ot1.stepIn (mulOTLen 0) true 1 ⟨sid, .choose true⟩).2
    let ot3 := (ot2.stepBack ⟨sid, .deliver⟩).2
    let ot4 := (ot3.stepBack ⟨sid, .abort⟩).2
    (ot1.statusOf sid).senderReady = true ∧
      (ot1.statusOf sid).receiverReady = false ∧
      (ot2.statusOf sid).receiverReady = true ∧
      (ot3.statusOf sid).delivered = true ∧
      (ot3.statusOf sid).aborted = false ∧
      ot3.recvOut (mulOTLen 0) sid = some (.delivered [true, false, false]) ∧
      (ot4.statusOf sid).aborted = false := by
  intro sp sid msgs ot0 ot1 ot2 ot3 ot4
  have hsel : (fitOTMessages 3 msgs).select true = [true, false, false] := by
    rw [fitOTMessages_select, BitString.ofFn_ofList_eq_take]
    rfl
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  simp [ot0, ot1, ot2, ot3, MulOTWordState.recvOut, MulOTWordState.stepIn,
    MulOTWordState.stepBack, mulOTLen, mulCheckReps, hsel, BitString.listRow]

-- `extractShare0` and `extractShare1` compute the expected Beaver shares from non-empty
-- multi-repetition (`κ = 1`, `mulCheckReps 1 = 2`) bank-`0` and bank-`1` bits.
private example :
    let h0 := (((HComAndWordState.init 10).setBankBit 0 (slotR 2 1 0) true).setBankBit 0
      (slotMaskU 2 1 0 0 0) true).setBankBit 0 (slotMaskU 2 1 0 1 0) false
    let h1 := ((((HComAndWordState.init 10).setBankBit 1 (slotChoiceC 2 1 0 0) true).setBankBit
      1 (slotChoiceC 2 1 0 1) false).setBankBit 1 (slotRecvV 2 1 0 0 0) true).setBankBit 1
      (slotRecvV 2 1 0 1 0) false
    extractShare0 2 1 0 false true h0 = false ∧
      extractShare0 2 1 0 true true h0 = true ∧
      extractShare1 2 1 0 false h1 = true ∧
      extractShare1 2 1 0 true h1 = false := by
  decide

-- Closed `IdealWF` run witness with `C = {0}` (`0 ∈ C`): `reqMul` on `mId = 0` with aliased
-- `idU = idA = 0` is rejected, `reqMul` on `mId = 1` with valid `⟨0, 1, 2, 0⟩` is recorded, the
-- concrete post-run outcome lies in `runWith ... support`, and `IdealWF 3 sF'` holds via
-- `idealWF_runWith`.
private example :
    let s0 : (fHComMul (fun _ => 3)).State := HComMulState.init 3 {0}
    let spBad : MulSpec := ⟨0, 1, 0, 2⟩
    let spGood : MulSpec := ⟨0, 1, 2, 0⟩
    let prog : ProbOracleComp HComMulIdealNetSpec (HComMulBackR × HComMulBackR) := do
      let _ ← qIdealParty 0 (.reqMul 0 spBad)
      let _ ← qIdealParty 0 (.reqMul 1 spGood)
      let r0 ← qIdealBack (.queryMul 0)
      let r1 ← qIdealBack (.queryMul 1)
      pure (r0, r1)
    let sF' : (fHComMul (fun _ => 3)).State := (HComMulState.stepInput 0 (.reqMul 1 spGood) s0).2
    let r0 : HComMulBackR :=
      .mulStatus (HComMulState.mulSlots sF' 0).req false (fun _ => false) (fun _ => false)
    let r1 : HComMulBackR :=
      .mulStatus (HComMulState.mulSlots sF' 1).req false (fun _ => false) (fun _ => false)
    ((r0, r1), sF') ∈
        (ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0}) prog s0).support ∧
      IdealWF 3 sF' ∧
      extractMulReq r0 0 = none ∧
      (HComMulState.mulSlots sF' 0).req 0 = none ∧
      extractMulReq r1 0 = some spGood ∧
      (HComMulState.mulSlots sF' 1).req 0 = some spGood := by
  intro s0 spBad spGood prog sF' r0 r1
  have h0mem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have hBad : HComMulState.stepInput 0 (.reqMul 0 spBad) s0 = (none, s0) := by
    change HComMulState.stepInput 0 (.reqMul 0 spBad) (HComMulState.init 3 {0}) =
      (none, HComMulState.init 3 {0})
    simp [spBad, HComMulState.stepInput, HComMulState.cap, HComMulState.init, HComAndState.init,
      HCom2State.init, MulSpec.inBounds]
  have hStepParty (x : HComMulInput) (s : (fHComMul (fun _ => 3)).State)
      {o : Option HComMulOutput} {s' : (fHComMul (fun _ => 3)).State}
      (h : HComMulState.stepInput 0 x s = (o, s')) :
      ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0}) (qIdealParty 0 x) s =
        PMF.pure (o, s') := by
    dsimp only [qIdealParty, queryNet]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inl]
    dsimp only [fHComMul] at s s' h ⊢
    simp [h0mem, StateT.run, PMF.pure_bind, ProbOracleComp.runWith_pure, h]
  have hStepBack (m : ℕ) (hm : m < 3) (s : (fHComMul (fun _ => 3)).State)
      (hcap : HComMulState.cap s = 3) :
      ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0})
          (qIdealBack (.queryMul m)) s =
        PMF.pure (.mulStatus (HComMulState.mulSlots s m).req
          (HComMulState.mulSlots s m).shares.isSome (HComMulState.mulSlots s m).delivered
          (HComMulState.mulSlots s m).aborted, s) := by
    have hm' : m < HComMulState.cap s := hcap ▸ hm
    dsimp only [qIdealBack, queryNet]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inr]
    dsimp only [fHComMul] at s ⊢
    simp [HComMulState.stepBackdoor, hm', StateT.run, PMF.pure_bind, ProbOracleComp.runWith_pure]
  have hRun :
      ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0}) prog s0 =
        PMF.pure ((r0, r1), sF') := by
    have hGood : HComMulState.stepInput 0 (.reqMul 1 spGood) s0 = (none, sF') := by
      refine Prod.ext ?_ rfl
      dsimp only [HComMulState.stepInput]
      split_ifs <;> rfl
    have hcapF : HComMulState.cap sF' = 3 :=
      (idealWF_stepInput (idealWF_init 3 {0}) 0 (.reqMul 1 spGood)).1
    dsimp only [prog]
    rw [ProbOracleComp.runWith_bind, hStepParty (.reqMul 0 spBad) s0 hBad, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_bind, hStepParty (.reqMul 1 spGood) s0 hGood, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_bind, hStepBack 0 (by decide) sF' hcapF, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_bind, hStepBack 1 (by decide) sF' hcapF, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_pure]
    simp [r0, r1, sF', s0, spGood, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
  have hmem : ((r0, r1), sF') ∈
      (ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0}) prog s0).support := by
    rw [hRun, PMF.mem_support_pure_iff]
  have hwf : IdealWF 3 sF' := idealWF_runWith (fun _ => 3) {0} prog (idealWF_init 3 {0}) hmem
  refine ⟨hmem, hwf, rfl, ?_, rfl, ?_⟩ <;>
    simp [sF', s0, spGood, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]

-- Simulator entry-point `abortParty` guard through `(hComMulSimWord cap κ C).handle`: leaves
-- both simulator and ideal state unchanged when `(sF.mulSlots mId).req p = none`, and marks
-- both aborted when `(sF.mulSlots mId).req p = some sp` with `!delivered p`.
private example :
    let cap : ℕ → ℕ := fun _ => 3
    let C : Finset (Fin 2) := {0}
    let sim := hComMulSimWord cap 0 C
    let s0 : sim.State := HComMulSimWordState.init 3 0
    let sF0 : HComMulState := HComMulState.init 3 C
    let sp : MulSpec := ⟨0, 1, 2, 0⟩
    let sF1 : HComMulState := (HComMulState.stepInput 1 (.reqMul 0 sp) sF0).2
    let s1' : HComMulSimWordState := { s0 with p1 := { s0.p1 with aborted := [0] } }
    let sF1' := sF1.abortMulSlot 0 1
    ProbOracleComp.runWith (idealNetOracle (fHComMul cap) C)
        ((sim.handle (.inr (.outer (.abortParty 0 1)))).run s0) sF0 =
      PMF.pure ((.inr (.inl .ack), s0), sF0) ∧
    ProbOracleComp.runWith (idealNetOracle (fHComMul cap) C)
        ((sim.handle (.inr (.outer (.abortParty 0 1)))).run s0) sF1 =
      PMF.pure ((.inr (.inl .ack), s1'), sF1') ∧
    (s1'.toSimState 3 0).hyb.p1.aborted 0 = true ∧
    (sF1'.mulSlots 0).aborted 1 = true := by
  intro cap C sim s0 sF0 sp sF1 s1' sF1'
  have h1nmem : (1 : Fin 2) ∉ C := by decide
  have hreq0 : (sF0.mulSlots 0).req 1 = none := by
    simp [sF0, HComMulState.init]
  have hreq1 : (sF1.mulSlots 0).req 1 = some sp := by
    simp [sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
  have hndel1 : (sF1.mulSlots 0).delivered 1 = false := by
    simp [sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
  refine ⟨handle_abortParty_absent cap 0 C 0 1 s0 hreq0, ?_⟩
  simpa [s1', sF1', cap, sim, s0, HComMulSimWordState.init] using
    handle_abortParty_recorded cap 0 C 0 1 s0 h1nmem (by decide) (by decide) rfl hreq1 hndel1

-- External `module`-mode instantiations of `eval_exec_hComMulSimWord_eq` (including `cap = 0`
-- boundary and `cap κ = κ + 4` across all four static corruption sets).
private example (cap : ℕ → ℕ)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    (∀ C : Finset (Fin 2),
      (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z κ z).eval =
        (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval) ∧
    (exec (fHComMul fun _ => 0).toProtocol (hComMulSimWord fun _ => 0)
      Finset.univ Z 0 []).eval =
      (exec (fHComMul fun _ => 0).toProtocol (hComMulSim fun _ => 0)
        Finset.univ Z 0 []).eval ∧
    (exec (fHComMul fun n => n + 4).toProtocol (hComMulSimWord fun n => n + 4)
      ∅ Z 2 [true]).eval =
      (exec (fHComMul fun n => n + 4).toProtocol (hComMulSim fun n => n + 4)
        ∅ Z 2 [true]).eval :=
  ⟨fun C => eval_exec_hComMulSimWord_eq cap C Z κ z,
    eval_exec_hComMulSimWord_eq (fun _ => 0) Finset.univ Z 0 [],
    eval_exec_hComMulSimWord_eq (fun n => n + 4) ∅ Z 2 [true]⟩

-- Closed multi-step execution witness for OT simulation (`cap = fun _ => 3`, `C = {0}`, `κ = 0`):
-- exercises honest `reqMul`, outer `startOT1`, and subroutine-`1` OT `send`/`deliver`/`query`
-- through both `hComMulSimWord` and `hComMulSim` via `eval_exec_hComMulSimWord_eq`.
private example :
    let cap : ℕ → ℕ := fun _ => 3
    let C : Finset (Fin 2) := {0}
    let sp : MulSpec := ⟨0, 1, 2, 0⟩
    let sid : MulOTSID := ⟨sp, 0, 0⟩
    let msgs : OTMessages (List Bool) := ⟨[true, false, true], [false, true, false]⟩
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ _ => do
      let r1 ← queryParty (1 : Fin 2) (.reqMul 0 sp)
      let rStart ← queryAdv (.inr (HetMultiNetQ.outer (.startOT1 0 0)))
      let rSend ← queryAdv (.inr (HetMultiNetQ.sub 1 (.inl (0, ⟨sid, .send msgs⟩))))
      let rDel ← queryAdv (.inr (HetMultiNetQ.sub 1 (.inr ⟨sid, .deliver⟩)))
      let rQry ← queryAdv (.inr (HetMultiNetQ.sub 1 (.inr ⟨sid, .query⟩)))
      pure (r1.isNone &&
        (match rStart with | .inr (.inl .ack) => true | _ => false) &&
        (match rSend with | .inr (.inr ⟨1, .inl none⟩) => true | _ => false) &&
        (match rDel with | .inr (.inr ⟨1, .inr .ack⟩) => true | _ => false) &&
        (match rQry with
          | .inr (.inr ⟨1, .inr (.status ⟨true, true, true, false⟩)⟩) => true
          | _ => false))
    (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z 0 []).eval = PMF.pure true ∧
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z 0 []).eval = PMF.pure true := by
  intro cap C sp sid msgs Z
  let M := execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) 0 C
  let mkSt (sS : HComMulSimWordState) (sF : HComMulState) : M.State := (sS, sF)
  let s0 := HComMulSimWordState.init 3 0
  let sF0 := HComMulState.init 3 C
  let sF1 := (HComMulState.stepInput 1 (.reqMul 0 sp) sF0).2
  let p1' := { s0.p1 with req := [(0, sp)], choice := [((0, 0), false)] }
  let s1 := { s0 with p1 := p1', ot := (s0.ot.stepIn (mulOTLen 0) true 1 ⟨sid, .choose false⟩).2 }
  let s2 := { s1 with ot := (s1.ot.stepIn (mulOTLen 0) true 0 ⟨sid, .send msgs⟩).2 }
  let s3 : HComMulSimWordState := { s2 with ot := (s2.ot.stepBack ⟨sid, .deliver⟩).2 }
  have hp1 : Machine.closeEval ((M.handle (.inl (1, .reqMul 0 sp))).run (mkSt s0 sF0)) =
      PMF.pure (none, mkSt s0 sF1) := by
    refine (closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSimWord cap)
      0 (by decide : (1 : Fin 2) ∉ C) (.reqMul 0 sp) (s0, sF0)).trans ?_
    simp [fHComMul, StateT.run, mkSt, sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
    rfl
  have hStart : Machine.closeEval ((M.handle (.inr (.inr (.outer (.startOT1 0 0))))).run
      (mkSt s0 sF1)) = PMF.pure (.inr (.inl .ack), mkSt s1 sF1) := by
    refine (closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSimWord cap) 0 C
      (.inr (.outer (.startOT1 0 0))) s0 sF1).trans ?_
    simp [hComMulSimWord, simHandleWord, simNetWord, simStartOT1Word, HComMulSimWordState.init,
      StateT.run, qIdealBack, queryNet, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, idealNetOracle_inr, PMF.pure_bind,
      PMF.pure_map, fHComMul, HComMulState.stepBackdoor, HComMulState.stepInput, HComMulState.cap,
      HComMulState.setMul, HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds,
      extractMulReq, mulCheckReps, mkSt, s0, s1, p1', sF1, sF0, sp, sid, cap, C]
    rfl
  have hSub1 (q : RoutedNetQ 2 (HComMulSubIn 1) (HComMulIdealNQ 1)) sA r sB
      (h : simSub1Word 3 0 C q sA = pure (r, sB)) :
      Machine.closeEval ((M.handle (.inr (.inr (.sub 1 q)))).run (mkSt sA sF1)) =
        PMF.pure (.inr (.inr ⟨1, r⟩), mkSt sB sF1) := by
    refine (closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSimWord cap) 0 C
      (.inr (.sub 1 q)) sA sF1).trans ?_
    dsimp only [fHComMul] at M ⊢
    simp [hComMulSimWord, simHandleWord, h, StateT.run, ProbOracleComp.runWith_pure,
      PMF.pure_map, mkSt, cap]
    rfl
  suffices hExec : (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z 0 []).eval =
      PMF.pure true from ⟨hExec, (eval_exec_hComMulSimWord_eq cap C Z 0 []).symm.trans hExec⟩
  rw [exec, Machine.eval_run_eq_bind_closeEval, (by simp [M, mkSt, execMachine, Machine.comp,
    liftAdversary, Machine.liftRight, corruptRouter, hComMulSimWord, fHComMul,
    IdealFunctionality.toProtocol, s0, sF0, cap] : M.init.eval = PMF.pure (mkSt s0 sF0)),
    PMF.pure_bind, Machine.closeEval_runFrom]
  dsimp only [Z, queryParty, queryAdv]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp1, PMF.pure_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hStart, PMF.pure_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hSub1 (.inl (0, ⟨sid, .send msgs⟩)) s1 (.inl none) s2
      (by simp [simSub1Word, HComMulSimWordState.init, MulOTWordState.stepIn, s2, s1, s0, C]),
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hSub1 (.inr ⟨sid, .deliver⟩) s2 (.inr .ack) s3 (by simp [simSub1Word, simSub1BackWord,
      sub1LazyGuard, HComMulSimWordState.init, MulOTWordState.stepBack, MulOTWordState.stepIn,
      s3, s2, s1, s0, C]),
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hSub1 (.inr ⟨sid, .query⟩) s3 (.inr (.status ⟨true, true, true, false⟩)) s3
      (by simp [simSub1Word, simSub1BackWord, HComMulSimWordState.init, MulOTWordState.stepBack,
        MulOTWordState.statusOf, MulOTWordState.stepIn, s3, s2, s1, s0]),
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

-- Closed multi-step execution witness for corrupt-input suppression and `abortParty` propagation
-- (`cap = fun _ => 3`, `C = {0}`, `κ = 0`): corrupt `reqMul` is suppressed, honest `reqMul`
-- records `sp`, outer `abortParty 0 1` aborts honest party `1`, and `queryMul 0` returns
-- `some .aborted` identically under `hComMulSimWord` and `hComMulSim`.
private example :
    let cap : ℕ → ℕ := fun _ => 3
    let C : Finset (Fin 2) := {0}
    let sp : MulSpec := ⟨0, 1, 2, 0⟩
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ _ => do
      let r0 ← queryParty (0 : Fin 2) (.reqMul 0 sp)
      let r1 ← queryParty (1 : Fin 2) (.reqMul 0 sp)
      let rAb ← queryAdv (.inr (HetMultiNetQ.outer (.abortParty 0 1)))
      let rFin ← queryParty (1 : Fin 2) (.queryMul 0)
      pure (r0.isNone && r1.isNone &&
        (match rAb with | .inr (.inl .ack) => true | _ => false) &&
        (rFin == some .aborted))
    (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z 0 []).eval = PMF.pure true ∧
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z 0 []).eval = PMF.pure true := by
  intro cap C sp Z
  let M := execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) 0 C
  let mkSt (sS : HComMulSimWordState) (sF : HComMulState) : M.State := (sS, sF)
  let s0 : HComMulSimWordState := HComMulSimWordState.init 3 0
  let sF0 : HComMulState := HComMulState.init 3 C
  let sF1 : HComMulState := (HComMulState.stepInput 1 (.reqMul 0 sp) sF0).2
  let s1 : HComMulSimWordState := { s0 with p1 := { s0.p1 with aborted := [0] } }
  let sF2 : HComMulState := sF1.abortMulSlot 0 1
  have hinit : M.init.eval = PMF.pure (mkSt s0 sF0) := by
    simp [M, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      hComMulSimWord, fHComMul, IdealFunctionality.toProtocol, s0, sF0, cap]
  have hp0 : Machine.closeEval ((M.handle (.inl (0, .reqMul 0 sp))).run (mkSt s0 sF0)) =
      PMF.pure (none, mkSt s0 sF0) :=
    closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSimWord cap) 0
      (by decide : (0 : Fin 2) ∈ C) (.reqMul 0 sp) (mkSt s0 sF0)
  have hp1 : Machine.closeEval ((M.handle (.inl (1, .reqMul 0 sp))).run (mkSt s0 sF0)) =
      PMF.pure (none, mkSt s0 sF1) := by
    refine (closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSimWord cap)
      0 (by decide : (1 : Fin 2) ∉ C) (.reqMul 0 sp) (s0, sF0)).trans ?_
    simp [fHComMul, StateT.run, mkSt, sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
    rfl
  have hAb : Machine.closeEval
      ((M.handle (.inr (.inr (HetMultiNetQ.outer (.abortParty 0 1))))).run (mkSt s0 sF1)) =
      PMF.pure (.inr (.inl .ack), mkSt s1 sF2) := by
    refine (closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSimWord cap) 0 C
      (.inr (HetMultiNetQ.outer (.abortParty 0 1))) s0 sF1).trans ?_
    have hreq : (sF1.mulSlots 0).req 1 = some sp := by
      simp [sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
        HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
    have hndel : (sF1.mulSlots 0).delivered 1 = false := by
      simp [sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
        HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
    have hrec := (handle_abortParty_recorded cap 0 C 0 1 s0 (by decide) (by decide) (by decide)
      rfl hreq hndel).1
    exact (congrArg (PMF.map fun x => (x.1.1, mkSt x.1.2 x.2)) hrec).trans (PMF.pure_map _ _)
  have hFin : Machine.closeEval ((M.handle (.inl (1, .queryMul 0))).run (mkSt s1 sF2)) =
      PMF.pure (some .aborted, mkSt s1 sF2) := by
    refine (closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSimWord cap)
      0 (by decide : (1 : Fin 2) ∉ C) (.queryMul 0) (s1, sF2)).trans ?_
    simp [fHComMul, StateT.run, mkSt, sF2, sF1, sF0, HComMulState.abortMulSlot,
      HComMulState.stepInput, HComMulState.cap, HComMulState.setMul, HComMulState.init,
      HComAndState.init, HCom2State.init, MulSpec.inBounds, sp]
    rfl
  have hExec : (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z 0 []).eval =
      PMF.pure true := by
    rw [exec, Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [Z, queryParty, queryAdv]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp0, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp1, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hAb, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hFin, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  exact ⟨hExec, (eval_exec_hComMulSimWord_eq cap C Z 0 []).symm.trans hExec⟩

end HComMulSimWordTests
