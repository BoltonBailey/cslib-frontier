/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.SPDZBridge
import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases

/-!
# Tests for Multi-Gate SPDZ Online Circuit Evaluation and Active Static-Shift Boundaries

Concrete evaluations and negative corruption witnesses for:
1. Depth-2 arithmetic circuit `(x * y + 3) * (x + z)` over `ZMod 7`: honest evaluation (`5`),
   wire-level `AuthShare.Valid` preservation, and tampered intermediate shift altering output (`3`).
2. Active static-shift SPDZ full-corruption (`I = Finset.univ`) negative boundary: corrupting all
   parties lets the adversary forge a nonzero output shift (`outShifts 0 = 1`) with probability `1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCSPDZCircuit

open scoped ENNReal
open Cslib Cslib.Circuits Cslib.Probability Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ

/-! ### 1. Multi-gate honest evaluation and intermediate-shift tampering over `ZMod 7` -/

private def mkShare3 {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) : AuthShare q 3 where
  delta := d
  valShares := ![v0, v1, v - v0 - v1]
  macShares := ![m0, m1, alpha * (v + d) - m0 - m1]

private theorem mkShare3_secret {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) :
    (mkShare3 alpha v d v0 v1 m0 m1).secret = v := by
  simp [mkShare3, AuthShare.secret, Fin.sum_univ_three]

private theorem mkShare3_valid {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) :
    (mkShare3 alpha v d v0 v1 m0 m1).Valid alpha := by
  simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, mkShare3, Fin.sum_univ_three]

private def C7 : Circuit (arithSignature (ZMod 7)) 3 1 where
  program :=
    let p0 : Program (arithSignature (ZMod 7)) 3 0 := .empty
    let p1 := p0.gate ⟨.mul, ![.input 0, .input 1]⟩
    let p2 := p1.gate ⟨.const 3, Fin.elim0⟩
    let p3 := p2.gate ⟨.add, ![.gate 0, .gate 1]⟩
    let p4 := p3.gate ⟨.add, ![.input 0, .input 2]⟩
    p4.gate ⟨.mul, ![.gate 2, .gate 3]⟩
  outputs := ![.gate 4]

private def alpha7 : ZMod 7 := 5

private def inputs7 : Fin 3 → AuthShare 7 3 :=
  ![mkShare3 alpha7 2 1 5 4 3 1, mkShare3 alpha7 4 2 1 6 4 0, mkShare3 alpha7 1 0 3 2 5 6]

private def triples7 : ProgramMulGate C7.program → AuthTriple 7 3 := fun g =>
  if g.val.val = 0 then
    ⟨mkShare3 alpha7 3 0 2 6 1 4, mkShare3 alpha7 5 0 4 0 2 3, mkShare3 alpha7 1 0 3 5 6 2⟩
  else
    ⟨mkShare3 alpha7 2 0 1 1 5 0, mkShare3 alpha7 6 0 2 3 4 1, mkShare3 alpha7 5 0 4 4 3 6⟩

example :
    let res := evalAuthCircuit C7 inputs7 triples7
    (∀ w, (res.wireShares w).Valid alpha7) ∧ res.openedOutputs 0 = 5 ∧
      (evalAuthCircuitWith C7 inputs7 triples7
        (fun g => if g.val.val = 0 then (1, 0) else (0, 0)) (fun _ => 0)).openedOutputs 0 = 3 := by
  have hi : ∀ i, (inputs7 i).Valid alpha7 := fun i => by fin_cases i <;> exact mkShare3_valid ..
  have ht : ∀ g, (triples7 g).Valid alpha7 := fun g => by
    by_cases hg : g.val.val = 0 <;> simp only [triples7, hg, ↓reduceIte] <;>
      exact ⟨mkShare3_valid .., mkShare3_valid .., mkShare3_valid .., by
        simp only [mkShare3_secret]
        decide⟩
  have hsec :=
    (evalAuthCircuit_secret C7 inputs7 triples7 (fun g => (ht g).secret_mul)).openedOutputs_eq 0
  have hinp : (fun i => (inputs7 i).secret) = ![2, 4, 1] := by
    ext i
    fin_cases i <;> simp [inputs7, mkShare3_secret]
  rw [hinp] at hsec
  exact ⟨(evalAuthCircuit_valid C7 inputs7 triples7 hi ht).wireShares,
    hsec.trans (by decide : C7.eval (arithInterpretation (ZMod 7)) ![2, 4, 1] 0 = 5), by decide⟩

/-! ### 2. Full-corruption (`I = Finset.univ`) active MAC-forgery boundary -/

example :
    let C : Circuit (arithSignature (ZMod 11)) 1 1 :=
      { program := Program.empty, outputs := ![Wire.input 0] }
    let x : Fin 1 → ZMod 11 := fun _ => 0
    let zeroS : AuthShare 11 2 := ⟨0, 0, 0⟩
    let zeroT : AuthTriple 11 2 := ⟨zeroS, zeroS, zeroS⟩
    let err := circuitBatchError (evalAuthCircuitWith C (fun _ => zeroS) (fun _ => zeroT)
      (fun _ => (0, 0)) (fun _ => 1))
    let adv : AuthCircuitStaticShiftAdversary C (Finset.univ : Finset (Fin 2)) :=
      { mulShifts := fun _ => (0, 0), outShifts := fun _ => 1
        deltaShift := fun tr w =>
          (∑ i : (Finset.univ : Finset (Fin 2)), tr.corruptKeyShares i) *
            linearCombAddHom err w }
    ∀ v ∈ (ProbComp.eval
        (spdzStaticShiftSingleBatchReal C (Finset.univ : Finset (Fin 2)) x adv)).support,
      v.outcome = some (fun _ => 1) := by
  intro C x zeroS zeroT err adv v hv
  simp only [spdzStaticShiftSingleBatchReal, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, ProbComp.eval_sampleEach, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype, true_and] at hv
  rcases hv with ⟨alpha, keyShares, hk, inputs, hi, triples, ht, weights, rfl⟩
  have hkey : ∑ i : Fin 2, keyShares i = alpha :=
    (ProbComp.mem_support_sampleAdditiveShares_iff alpha keyShares).mp hk
  have hkeyI : ∑ i : (Finset.univ : Finset (Fin 2)), keyShares i.val = alpha := by
    simpa [Finset.sum_coe_sort] using hkey
  have hinputs : ∀ i, (inputs i).Valid alpha := fun i =>
    (mem_support_sampleAuthShare alpha (x i) ((PMF.mem_support_pi_iff _ _).mp hi i)).1
  have hinp0 : (inputs 0).secret = 0 :=
    (mem_support_sampleAuthShare alpha (x 0) ((PMF.mem_support_pi_iff _ _).mp hi 0)).2.1
  have htriples : ∀ g, (triples g).Valid alpha := fun g =>
    mem_support_sampleCircuitTriples_valid C alpha ht g
  have hvalid := evalAuthCircuitWith_valid C inputs triples adv.mulShifts adv.outShifts hinputs
    (fun g => (htriples g).aValid) (fun g => (htriples g).bValid) (fun g => (htriples g).cValid)
  have hauth := circuitPartyCheckInput_authenticFor
    (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts) keyShares weights hvalid hkey
  have hsum : (∑ i : Fin 2, checkResidual (circuitPartyCheckInput
      (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts)
      keyShares weights i)) +
      (∑ i : (Finset.univ : Finset (Fin 2)), keyShares i.val) *
        linearCombAddHom err weights = 0 := by
    rw [sum_checkResidual_add_eq_zero_iff hauth, hkeyI]
    have herr : (fun l => (circuitBatchOpened
        (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts) l).value -
        (circuitBatchShares
          (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts) l).secret) = err := by
      simpa only [← circuitBatchError_apply] using
        circuitBatchError_congr C inputs (fun _ => zeroS) triples (fun _ => zeroT)
          (fun _ => (0, 0)) (fun _ => 1)
    rw [herr]
  simp only [adv, Finset.restrict, hsum, decide_true, ↓reduceIte]
  congr 1
  ext j
  fin_cases j
  simp [C, evalAuthCircuitWith, hinp0]

/-! ### 3. External `module` transparency of SPDZCircuit definitions -/

example (keyShares : Fin 3 → ZMod 7) (weights : Fin (circuitBatchLen C7) → ZMod 7) (i : Fin 3)
    (ci : Fin 3 → CorruptAuthShare (∅ : Finset (Fin 3)) 7) (pubOut : Fin 1 → ZMod 7) :
    circuitBatchLen C7 = 2 * Fintype.card (ProgramMulGate C7.program) + 1 ∧
    (circuitPartyCheckInput (evalAuthCircuit C7 inputs7 triples7) keyShares weights i).keyShare =
      keyShares i ∧
    (∀ tr ∈ (ProbComp.eval (sampleAuthTriple 7 3 alpha7)).support, tr.a.delta = 0) ∧
    ProbComp.eval (sampleCircuitTriples 7 3 C7 alpha7) =
      PMF.pi (fun _ : ProgramMulGate C7.program => ProbComp.eval (sampleAuthTriple 7 3 alpha7)) ∧
    ProbComp.eval (spdzOnlineSim C7 ∅ ci pubOut) =
      (ProbComp.eval (spdzOnlineTraceSimWith C7 ∅ ci (fun _ => (0, 0)))).map
        (fun tr => ⟨tr.corruptTriples, tr.mulMsgs, tr.corruptOutputs, pubOut⟩) := by
  refine ⟨?_, rfl, fun tr htr => (mem_support_sampleAuthTriple_hasZeroDelta alpha7 htr).aDelta,
    ?_, ?_⟩
  · simp [circuitBatchLen, CircuitOpenIdx, Fintype.card_sum, Fintype.card_prod, mul_comm]
  · simp [sampleCircuitTriples]
  · simp only [spdzOnlineSim, spdzOnlineTraceSimWith, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]

/-! ### 4. Unauthenticated-opening forgery negative witness & SPDZ/per-party MAC `grind` bounds -/

section UnauthOpeningAndBridgeWitness

open Cslib.Crypto Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.FairnessAndAbort
open scoped NNReal Cslib.Crypto.Protocols.MPC.FairnessAndAbort

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Live `grind` witness exercising `spdz_error_lt_one` and `perPartyMac_error_lt_one` together
with the `ZMod 7` circuit `C7` unanimous-abort (`2 / 7 < 1`) and standalone per-party MAC
output-opening identifiable-abort (`1 / 7 < 1`) bridges. -/
example (q : ℕ) (hq : 3 ≤ q) (owner : Fin 3 → Fin 3)
    (fOut : ((i : Fin 3) → Option (SPDZPartyInput 7 owner i)) → Fin 1 → ZMod 7) :
    ((2 : ℝ≥0) / q) < 1 ∧ ((1 : ℝ≥0) / q) < 1 ∧
      UnanimousAbort 2 ((2 : ℝ≥0) / 7)
        (spdzStaticShiftSingleBatchRealModel C7 owner) (spdzCircuitFunctionality C7 owner) ∧
      IdentifiableAbort 2 ((1 : ℝ≥0) / 7)
        (perPartyMacOpeningRealModel (q := 7) fOut)
        (OptFunctionality.ofDeterministic fun x _ => fOut x) :=
  ⟨by grind, by grind, spdzStaticShiftSingleBatch_unanimousAbort C7 owner,
    perPartyMacOpeningGadget_identifiableAbort 2 fOut⟩

/-- Negative witness (`adv = 1`): omitting MAC verification over `ZMod 7` allows corrupt party `0`
to shift honest party `1`'s input wire by `+1`, breaking both `IdentifiableAbort 1 ε` and
`StatisticallyMaliciousSecure .withAbort 1 ε` for every `ε < 1`. -/
example :
    let idC : Circuit (arithSignature (ZMod 7)) 1 1 :=
      { program := Program.empty, outputs := ![Wire.input 0] }
    let owner : Fin 1 → Fin 2 := fun _ => 1
    let unauthModel :
        DetectableFairModel.{0, 0} (Fin 2) (SPDZPartyInput 7 owner) (fun _ => Fin 1 → ZMod 7) :=
      { Adv _ := ZMod 7, baseline _ := 0, AdvOut _ := PUnit
        exec {C} shift t :=
          let d : ZMod 7 := if C.Nonempty then shift else 0
          PMF.pure ⟨⟨fun _ _ => some (fun _ => assembleSPDZInputs owner t 0 + d), ()⟩, none⟩ }
    ∀ ε : ℝ≥0, ε < 1 →
      ¬ IdentifiableAbort 1 ε unauthModel (spdzCircuitFunctionality idC owner) ∧
        ¬ StatisticallyMaliciousSecure .withAbort 1 ε unauthModel.toRealModel
          (spdzCircuitFunctionality idC owner) := by
  intro idC owner unauthModel ε hε
  have hnotSel : ¬ StatisticallyMaliciousSecure .withAbort 1 ε unauthModel.toRealModel
      (spdzCircuitFunctionality idC owner) := by
    intro hsec
    let A1 : unauthModel.toRealModel.Adv {0} := (1 : ZMod 7)
    obtain ⟨S, hS⟩ := hsec {0} (by simp) A1
    let t0 : ∀ i, SPDZPartyInput 7 owner i := fun _ _ => 0
    let E : Set (ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) {0} PUnit) :=
      {o | o.honestOut 1 (by decide) = some (fun _ => (1 : ZMod 7))}
    have hclose := hS t0 E
    have hreal : (unauthModel.toRealModel.exec A1 t0).toOuterMeasure E = 1 := by
      let o1 : ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) {0} PUnit :=
        ⟨fun _ _ => some (fun _ => 1), ()⟩
      have hto : (PMF.pure o1).toOuterMeasure E = 1 := by
        rw [PMF.toOuterMeasure_pure_apply]; simp [E, o1]
      have hexec : (unauthModel.toRealModel.exec A1 t0 :
          PMF (ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) {0} PUnit)) = PMF.pure o1 := by
        simp [DetectableFairModel.toRealModel_exec, unauthModel, A1, t0, o1]
        rfl
      exact (congrArg (fun p => p.toOuterMeasure E) hexec).trans hto
    have hideal : (idealExec .withAbort (spdzCircuitFunctionality idC owner) {0} S
        t0).toOuterMeasure E = 0 := by
      refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun o ho hE => ?_
      supp_cases ho [idealExec, idealWithAbort, spdzCircuitFunctionality,
        OptFunctionality.ofDeterministic] with ⟨⟨t'C, st⟩, -, ⟨deliv, a⟩, -, rfl⟩
      change (if deliv 1 (by decide) = true then some _ else none) = some (fun _ => (1 : ZMod 7))
        at hE
      split_ifs at hE
      have h01 := congrFun (Option.some.inj hE) 0
      simp only [idC, Circuit.eval, arithInterpretation, owner, patchOptInput, t0] at h01
      exact (by decide : (0 : ZMod 7) ≠ 1) h01
    rw [hreal, hideal, zero_add] at hclose
    exact not_le_of_gt (show (ε : ENNReal) < 1 from ENNReal.coe_lt_one_iff.mpr hε) hclose
  exact ⟨fun hid => hnotSel hid.toUnanimousAbort.toWithAbort, hnotSel⟩

end UnauthOpeningAndBridgeWitness

end CslibFrontierTests.Crypto.MPCSPDZCircuit
