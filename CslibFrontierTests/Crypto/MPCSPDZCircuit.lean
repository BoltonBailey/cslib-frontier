/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.SPDZBridge
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.SuppCases
meta import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit

/-!
# Tests for Multi-Gate SPDZ Online Circuit Evaluation and Active Static-Shift Boundaries

Concrete evaluations and negative corruption witnesses for:
1. Depth-2 arithmetic circuit `(x * y + 3) * (x + z)` over `ZMod 7`: honest evaluation (`5`),
   wire-level `AuthShare.Valid` preservation, and tampered intermediate shift altering output (`3`).
2. Active static-shift SPDZ full-corruption (`I = Finset.univ`) negative boundary: corrupting all
   parties lets the adversary forge a nonzero output shift (`outShifts 0 = 1`) with probability `1`.
3. External `module` transparency of SPDZCircuit definitions.
4. Unauthenticated-opening forgery negative witness and SPDZ/per-party MAC `grind` bounds.
5. High-depth (`35`-gate and `67`-gate, avoiding `ZMod 17` periodicity) executable `#guard`
   scaling checks across all intermediate gates, zero-gate/zero-party boundaries, runtime
   `-initShare17` / `tamperParty` / scalar-op `#guard` checks, tampered-shift negative witnesses,
   and `evalAuthProgramGates` / `@[csimp]` agreement checks.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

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

/-! ### 5. High-depth executable `#guard` scaling, boundary, and `@[csimp]` witnesses -/

section MaterializedScalingWitnesses

private def addChainProg17 : (s : ℕ) → Program (arithSignature (ZMod 17)) 1 s
  | 0 => .empty
  | 1 => Program.empty.gate ⟨.add, ![.input 0, .input 0]⟩
  | k + 2 => (addChainProg17 (k + 1)).gate ⟨.add, ![.gate (Fin.last k), .gate (Fin.last k)]⟩

private def mixedChainProg17 : (s : ℕ) → Program (arithSignature (ZMod 17)) 1 s
  | 0 => .empty
  | 1 => Program.empty.gate ⟨.add, ![.input 0, .input 0]⟩
  | k + 2 =>
    if k % 2 = 0 then
      (mixedChainProg17 (k + 1)).gate ⟨.mul, ![.gate (Fin.last k), .input 0]⟩
    else
      (mixedChainProg17 (k + 1)).gate ⟨.add, ![.gate (Fin.last k), .gate (Fin.last k)]⟩

private def initShare17 : AuthShare 17 2 where
  delta := 0
  valShares := ![1, 2]
  macShares := ![3, 6]

private def validTriple17 : AuthTriple 17 2 where
  a := ⟨0, ![2, 1], ![6, 3]⟩
  b := ⟨0, ![1, 3], ![3, 9]⟩
  c := ⟨0, ![5, 7], ![15, 4]⟩

private def checkHighDepthAddChain (s : ℕ) (init : AuthShare 17 2) : Bool :=
  let k := s - 1
  let p := addChainProg17 (k + 1)
  let C : Circuit (arithSignature (ZMod 17)) 1 1 := ⟨p, ![.gate (Fin.last k)]⟩
  let res := evalAuthCircuit C (fun _ => init) (fun _ => default)
  let outSh := res.outputShares 0
  let expected : ZMod 17 := init.secret * (2 : ZMod 17) ^ (k + 1)
  let I : Finset (Fin 2) := {0}
  let initC := CorruptAuthShare.ofAuthShare I init
  let sim := evalSimProgram p (fun _ => initC) (fun _ => default)
    (fun _ _ => (0, 0)) (fun _ => (0, 0))
  let gates := evalAuthProgramWith p (fun _ => init) (fun _ => default) (fun _ => (0, 0))
  let allGatesOk := (List.finRange (k + 1)).all fun idx =>
    let expIdx : ZMod 17 := init.secret * (2 : ZMod 17) ^ (idx.val + 1)
    let g := gates idx
    let sg := sim.fst idx
    (g.secret == expIdx) &&
      (g.macSum == (3 : ZMod 17) * (g.secret + g.delta)) &&
      (sg.valShares ⟨0, by decide⟩ == g.valShares 0) &&
      (sg.macShares ⟨0, by decide⟩ == g.macShares 0)
  let directAdd := Nat.iterate (fun sh => sh + sh) (k + 1) init
  (res.openedOutputs 0 == expected) &&
    (expected != init.secret) &&
    (outSh.macSum == (3 : ZMod 17) * (outSh.secret + outSh.delta)) &&
    allGatesOk &&
    (directAdd.secret == expected)

private def checkHighDepthMixedAndTamper (s : ℕ) (init : AuthShare 17 2)
    (tr : AuthTriple 17 2) : Bool :=
  let k := s - 1
  let p := mixedChainProg17 (k + 1)
  let C : Circuit (arithSignature (ZMod 17)) 1 1 := ⟨p, ![.gate (Fin.last k)]⟩
  let honest := evalAuthCircuit C (fun _ => init) (fun _ => tr)
  let plain := C.eval (arithInterpretation (ZMod 17)) (fun _ => init.secret) 0
  let tampered := evalAuthCircuitWith C (fun _ => init) (fun _ => tr)
    (fun g => if g.val.val == 1 then (1, 0) else (0, 0)) (fun _ => 0)
  let I : Finset (Fin 2) := {0}
  let initC := CorruptAuthShare.ofAuthShare I init
  let complMsgs : ProgramMulGate p → (Iᶜ : Finset (Fin 2)) → ZMod 17 × ZMod 17 := fun g j =>
    ((honest.dShares g).valShares j.val, (honest.eShares g).valShares j.val)
  let sim := evalSimProgram p (fun _ => initC) (fun _ => tr.restrict I)
    complMsgs (fun _ => (0, 0))
  let simLast := sim.fst (Fin.last k)
  (honest.openedOutputs 0 == plain) &&
    (plain != init.secret) &&
    ((honest.outputShares 0).macSum ==
      (3 : ZMod 17) * ((honest.outputShares 0).secret + (honest.outputShares 0).delta)) &&
    (simLast.valShares ⟨0, by decide⟩ == (honest.outputShares 0).valShares 0) &&
    (simLast.macShares ⟨0, by decide⟩ == (honest.outputShares 0).macShares 0) &&
    -- Negative check: nonzero multiplication mask shift alters output while keeping MAC valid.
    (tampered.openedOutputs 0 != plain) &&
    ((tampered.outputShares 0).macSum ==
      (3 : ZMod 17) * ((tampered.outputShares 0).secret + (tampered.outputShares 0).delta))

private def checkShareOpsRuntime (init : AuthShare 17 2) : Bool :=
  let negS := -init
  let subS := init - negS
  let smulS := (5 : ZMod 17) • init
  let constS := AuthShare.addConst 4 init
  let tamperOk := init.tamperParty 0 2 6
  let tamperBad := init.tamperParty 0 2 1
  let I : Finset (Fin 2) := {0}
  let c0 := CorruptAuthShare.ofAuthShare I init
  let cSmul := CorruptAuthShare.smul 5 c0
  let cConst := CorruptAuthShare.addConst 4 c0
  (negS.secret == -init.secret) &&
    (negS.valShares 0 == -init.valShares 0) &&
    (negS.valShares 1 == -init.valShares 1) &&
    (negS.macSum == (3 : ZMod 17) * (negS.secret + negS.delta)) &&
    (subS.secret == init.secret + init.secret) &&
    (smulS.secret == 5 * init.secret) &&
    (constS.secret == init.secret + 4) &&
    (tamperOk.valShares 0 == init.valShares 0 + 2) &&
    (tamperOk.valShares 1 == init.valShares 1) &&
    (tamperOk.macShares 0 == init.macShares 0 + 6) &&
    (tamperOk.macSum == (3 : ZMod 17) * (tamperOk.secret + tamperOk.delta)) &&
    (tamperBad.secret == init.secret + 2) &&
    (tamperBad.macSum != (3 : ZMod 17) * (tamperBad.secret + tamperBad.delta)) &&
    (cSmul.valShares ⟨0, by decide⟩ == smulS.valShares 0) &&
    (cConst.valShares ⟨0, by decide⟩ == constS.valShares 0) &&
    (cConst.delta == constS.delta)

private def checkZeroBoundaries : Bool :=
  let C0 : Circuit (arithSignature (ZMod 17)) 1 1 := ⟨.empty, ![.input 0]⟩
  let r0 := evalAuthCircuitWith C0 (fun _ => initShare17) (fun g => g.val.elim0)
    (fun g => g.val.elim0) (fun _ => 2)
  let Cempty : Circuit (arithSignature (ZMod 17)) 1 1 := ⟨addChainProg17 4, ![.gate (Fin.last 3)]⟩
  let zeroPartyIn : Fin 1 → AuthShare 17 0 := fun _ => ⟨0, Fin.elim0, Fin.elim0⟩
  let rEmpty := evalAuthCircuit Cempty zeroPartyIn (fun _ => default)
  let sim0 := evalSimProgram (I := (∅ : Finset (Fin 0))) (addChainProg17 4)
    (fun _ => ⟨0, fun i => i.val.elim0, fun i => i.val.elim0⟩)
    (fun _ => default) (fun _ j => j.val.elim0) (fun _ => (0, 0))
  (r0.openedOutputs 0 == 5) && (rEmpty.openedOutputs 0 == 0) &&
    ((sim0.fst (Fin.last 3)).delta == 0)

#guard checkHighDepthAddChain 35 initShare17
#guard checkHighDepthAddChain 67 initShare17
#guard checkHighDepthMixedAndTamper 35 initShare17 validTriple17
#guard checkHighDepthMixedAndTamper 67 initShare17 validTriple17
#guard checkShareOpsRuntime initShare17
#guard checkZeroBoundaries

/-- Positive witness checking that `evalAuthProgramGates` agrees pointwise with
`Vector.ofFn (evalAuthProgramWith ...)` on the concrete `ZMod 7` circuit `C7`. -/
example :
    evalAuthProgramGates C7.program inputs7 triples7 (fun _ => (0, 0)) =
      Vector.ofFn (evalAuthProgramWith C7.program inputs7 triples7 (fun _ => (0, 0))) := by
  have h : evalAuthProgramWithImpl C7.program inputs7 triples7 (fun _ => (0, 0)) =
      evalAuthProgramWith C7.program inputs7 triples7 (fun _ => (0, 0)) := by
    rw [← evalAuthProgramWith_eq_evalAuthProgramWithImpl]
  refine Vector.ext fun k hk => ?_
  simpa [evalAuthProgramWithImpl, Thunk.get] using congrFun h ⟨k, hk⟩

/-- Negative boundary witness: mismatched party tampering via `tamperPartyImpl` breaks
`AuthShare.Valid alpha7`, while nonzero `mulShifts` in `evalAuthCircuitWithImpl` shifts the
opened output of `C7` away from `C7.eval`. -/
example :
    ¬ (AuthShare.tamperPartyImpl (inputs7 0) 0 1 0).Valid alpha7 ∧
    (AuthShare.tamperPartyImpl (inputs7 0) 0 1 alpha7).Valid alpha7 ∧
    (evalAuthCircuitWithImpl C7 inputs7 triples7
        (fun g => if g.val.val = 0 then (1, 0) else (0, 0)) (fun _ => 0)).openedOutputs 0 ≠
      C7.eval (arithInterpretation (ZMod 7)) ![2, 4, 1] 0 := by
  rw [← AuthShare.tamperParty_eq_tamperPartyImpl, ← evalAuthCircuitWith_eq_evalAuthCircuitWithImpl]
  have hvalid0 : (inputs7 0).Valid alpha7 := mkShare3_valid ..
  refine ⟨?_, ?_, by decide⟩
  · rw [AuthShare.valid_tamperParty_iff hvalid0]
    decide
  · rw [AuthShare.valid_tamperParty_iff hvalid0]
    decide

end MaterializedScalingWitnesses

end CslibFrontierTests.Crypto.MPCSPDZCircuit
