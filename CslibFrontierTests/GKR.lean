/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Interactive.GKR.CoreProver
import CslibFrontier.Computability.Interactive.GKR.DSPACE
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Interactive.GKR.Boolean
import CslibFrontier.Computability.Interactive.GKR.DoublyEfficient
import CslibFrontier.Computability.Interactive.GKR.MatrixPowerProver
import CslibFrontier.Computability.Interactive.GKR.WiringSpace
meta import CslibFrontier.Computability.Interactive.GKR.ConfigEval
meta import CslibFrontier.Computability.Interactive.GKR.CoreProver
meta import CslibFrontier.Computability.Interactive.GKR.MatrixPowerProver
meta import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
meta import CslibFrontier.Computability.Interactive.GKR.Uniform
meta import CslibFrontier.Computability.Interactive.GKR.WiringEvaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Tactic.LogSpace
import CslibFrontier.Tactic.RealizePPT
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# GKR verifier, wiring delegation, and unbounded-depth circuit tests

Consolidated `module`-client executable and boundary witnesses for `Cslib.Interactive.GKR`:
* Executable table MLE evaluation (`evalTableMLEMod`) and wiring enumeration
  (`evalWiringByEnumeration`) including zero/composite moduli, short/long padding, and false
  `2 ^ 64` layer wraparound rejection.
* Exponential-width (`2 ^ 60` gates/layer, depth `65`), non-zero arithmetic, mixed add/mul
  subcube-clause, and small/zero/composite-modulus boundary instances on `IsLogSpaceUniform`
  families (`exists_complete_sound_uniformVerifier`, `exists_isOraclePPTOn_verifierWithLineCheck`,
  `exists_time_uniformVerifier_of_succinct`, `exists_isInteractiveProof_uniform`, `mem_IP_uniform`,
  and `verifierWithLineCheck_of_lt_minModulus`).
* Unbounded-depth Boolean-word GKR family (`GKRDepthTime`).
* Bit-local configuration transition matrices, factored multilinear extensions, and polynomial-time
  modular evaluation (`StepMatrix`, `ConfigEncoding`, `ConfigMachine`, `ConfigEval`).
* A concrete repeated-squaring family (the `2 × 2` identity with `n` squarings) satisfying
  `MatrixPower.Family.IsPolyTime` and the row-sum bound, with a true and a false entry claim of
  valid length, discharging `MatrixPower.mem_IP`, executable `MatrixPower.honestReply` evaluations,
  `MatrixPower.acceptProb_wordVerifier_honestReply`, and
  `MatrixPower.exists_doublyEfficient_wordVerifier`.
* Executable and runtime-certified core GKR honest prover witnesses (`CoreProver`).
* Doubly-efficient `DSPACE` interactive proof witnesses (`GKR/DSPACE.lean`): a non-trivial
  `DSPACE encBits Nat.size` language discharging `exists_doublyEfficient_of_mem_DSPACE` and
  `exists_doublyEfficient_of_mem_DSPACE_polyTime` on accepting and rejecting words (including
  round-count, query-length, reply-length, and two-way communication bounds), plus a
  `WiringSpace` + `exists_stateless_doublyEfficient_of_computableInSpace_polyTime` integration
  witness matching the `exists_statelessLineVerifier` interface on `parCircuit`.
* Self-contained doubly-efficient GKR with internal AKS-verified prime selection and optional
  `p`-dependent input prefixes (`DoublyEfficient`).
* Intermediate padded doubly-efficient GKR witnesses (`DoublyEfficient`):
  `exists_doublyEfficientGKR_of_paddedWiring` on `deCircuit` (including `p`-dependent input
  prefixes) and `exists_doublyEfficientGKR_of_paddedLogSpaceWiring` on `parCircuit` and
  `depthCircuit` (including `p`-dependent input prefixes on `depthCircuit`).
* Logspace-uniform Boolean circuit, depth-class, and `LogspaceUniformNCAll` witnesses (`Boolean`):
  `exists_doublyEfficientGKR_of_isLogspaceUniform`,
  `exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass`, and
  `exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll` on `andFirstTwoCircuit` /
  `andFirstTwoLang`, exercising verifier time, round-count, per-message length, two-way
  communication, prover time, completeness, and soundness.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.GKR

open Cslib Cslib.Interactive Cslib.Interactive.GKR Cslib.BitString Cslib.Complexity
  Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. Wiring delegation away from the Boolean cube -/

section WiringDelegation

private def gates (_ : Unit) : LayeredCircuit where
  depth := 1
  width _ := 1
  gate _ a := if a 0 then .mul else .add
  left _ a := a
  right _ a := a

private def wiring (q : WiringQuery Unit) : Bool :=
  decide (q.outGate = [decide (q.gate = Gate.mul)] ∧
    q.leftGate = q.outGate ∧ q.rightGate = q.outGate)

private def query (g : Gate) (p : ℕ) : WiringMLEQuery Unit :=
  ⟨(), g, 0, p, [2], [3], [4]⟩

#guard evalWiringByEnumeration gates wiring (query .add 7) == 1
#guard evalWiringByEnumeration gates wiring (query .mul 7) == 3
#guard evalWiringByEnumeration gates wiring (query .mul 8) == 0
#guard evalWiringByEnumeration gates wiring (query .add 0) == 0
#guard evalWiringByEnumeration gates wiring { query .add 7 with w := [] } == 2

-- Zero modulus, out-of-range layer, and false `2^64` layer rejections.
example : ¬ (query .mul 0, 0) ∈ wiringValueLanguage gates ∧
    ¬ ({ query .add 7 with layer := 1 }, 1) ∈ wiringValueLanguage gates ∧
    ¬ (⟨(), 2 ^ 64, 7, [2], [3], [4], 0, 0, 0⟩ : LineEquation Unit).Correct gates := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [wiringValueLanguage, LineEquation.Correct, query, gates]

example (v : ℕ) :
    (⟨(), 0, 7, [2], [3], [4], v, 0, 0⟩ : LineEquation Unit).Correct gates ↔
      (v : ZMod 7) = 0 := by
  simp [LineEquation.Correct, LayeredCircuit.combine, gates]

private def deep (n : ℕ) : LayeredCircuit where
  depth := n
  width _ := 0
  gate i _ := if i = 0 then .add else .mul
  left _ a := a
  right _ a := a

private def deepWiring (q : WiringQuery ℕ) : Bool :=
  decide ((if q.layer = 0 then Gate.add else .mul) = q.gate)

open ComputableInLogSpace in
example : {q : LineEquation ℕ | q.Correct deep} ∈ PSPACE (encLineEquation ℕ encNat) ∧
    (⟨2 ^ 64 + 1, 2 ^ 64, 7, [], [], [], 0, 0, 0⟩ : LineEquation ℕ).Correct deep ∧
    ¬ (⟨2 ^ 64, 2 ^ 64, 7, [], [], [], 0, 0, 0⟩ : LineEquation ℕ).Correct deep := by
  have hfields : ComputableInLogSpace
      (fun q : WiringQuery ℕ => (q.index, q.gate, q.layer, q.outGate, q.leftGate, q.rightGate))
      (encWiringQuery ℕ encUnary encNat) (encWiringQueryFields ℕ encUnary encNat) :=
    of_eq (encWiringQuery_apply ℕ encUnary encNat)
  have hgate := fst' (snd' hfields)
  have hlayer := fst' (snd' (snd' hfields))
  have hlookup : ComputableInLogSpace deepWiring (encWiringQuery ℕ encUnary encNat) encBool := by
    unfold deepWiring
    simpa only [decide_eq_true_eq] using
      equal (ComputableInLogSpace.ite (equal hlayer (const 0)) (const Gate.add) (const Gate.mul))
        hgate
  refine ⟨lineEquation_mem_PSPACE_of_unaryWiring ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0) hlookup ?_, ?_, ?_⟩
  · intro n g i _ a b c
    have hab : a = b := funext fun j => Fin.elim0 j
    have hac : a = c := funext fun j => Fin.elim0 j
    apply Bool.eq_iff_iff.mpr
    simp only [deepWiring, LayeredCircuit.isWiring, decide_eq_true_eq]
    exact ⟨fun hg => ⟨hg, hab, hac⟩, And.left⟩
  · simp [LineEquation.Correct, deep, LayeredCircuit.combine]
  · simp [LineEquation.Correct, deep]

private def parCircuit (n : ℕ) : LayeredCircuit where
  depth := n + 1
  width _ := 1
  gate _ a := if a 0 then .mul else .add
  left _ a := fun _ => !a 0
  right _ a := a

private def parWiring (q : WiringQuery ℕ) : Bool :=
  decide (q.outGate = if q.gate = Gate.mul then [true] else [false]) &&
    decide (q.leftGate = if q.gate = Gate.add then [true] else [false]) &&
    decide (q.rightGate = if q.gate = Gate.mul then [true] else [false])

private theorem parWiring_eq :
    ∀ n g i, i < (parCircuit n).depth →
      ∀ (a : Fin ((parCircuit n).width (i + 1)) → Bool)
        (b c : Fin ((parCircuit n).width i) → Bool),
        parWiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
          (parCircuit n).isWiring g i a b c := by
  intro n g i _ a b c
  dsimp only [parCircuit] at a b c
  cases g <;> cases ha : a 0 <;> cases hb : b 0 <;> cases hc : c 0 <;>
    simp [parWiring, parCircuit, LayeredCircuit.isWiring, List.ofFn_succ, List.ofFn_zero,
      ha, hb, hc, funext_iff, Fin.forall_fin_one]

private theorem parWiring_logSpace :
    ComputableInLogSpace parWiring (encWiringQuery ℕ encUnary encNat) encBool := by
  logspace [parWiring]

private theorem parLine_correct_iff (n i : ℕ) (hi : i < n + 1) (claim atZero atOne : ℕ) :
    (⟨n, i, 7, [2], [3], [4], claim, atZero, atOne⟩ : LineEquation ℕ).Correct parCircuit ↔
      (claim : ZMod 7) = 2 * ((atZero : ZMod 7) + (atOne : ZMod 7)) +
        5 * ((atZero : ZMod 7) * (atOne : ZMod 7)) := by
  have hadd : MvPolynomial.eval (Sum.elim (vecOfList 7 ((parCircuit n).width (i + 1)) [2])
      (Sum.elim (vecOfList 7 ((parCircuit n).width i) [3])
        (vecOfList 7 ((parCircuit n).width i) [4])))
      (multilinearExtension ((parCircuit n).addPred (R := ZMod 7) i)) = 2 := by
    rw [LayeredCircuit.addPred, (parCircuit n).eval_multilinearExtension_wiringPred]
    simp_rw [eval_indicatorPoly_apply]
    change (∑ a : Fin 1 → Bool,
      if (if a 0 = true then Gate.mul else Gate.add) = Gate.add then
        (∏ x : Fin 1, if a x = true then vecOfList 7 1 [2] x else 1 - vecOfList 7 1 [2] x) *
        (∏ x : Fin 1, if (!a 0) = true then vecOfList 7 1 [3] x else 1 - vecOfList 7 1 [3] x) *
        (∏ x : Fin 1, if a x = true then vecOfList 7 1 [4] x else 1 - vecOfList 7 1 [4] x)
      else 0) = 2
    decide
  have hmul : MvPolynomial.eval (Sum.elim (vecOfList 7 ((parCircuit n).width (i + 1)) [2])
      (Sum.elim (vecOfList 7 ((parCircuit n).width i) [3])
        (vecOfList 7 ((parCircuit n).width i) [4])))
      (multilinearExtension ((parCircuit n).multPred (R := ZMod 7) i)) = 5 := by
    rw [LayeredCircuit.multPred, (parCircuit n).eval_multilinearExtension_wiringPred]
    simp_rw [eval_indicatorPoly_apply]
    change (∑ a : Fin 1 → Bool,
      if (if a 0 = true then Gate.mul else Gate.add) = Gate.mul then
        (∏ x : Fin 1, if a x = true then vecOfList 7 1 [2] x else 1 - vecOfList 7 1 [2] x) *
        (∏ x : Fin 1, if (!a 0) = true then vecOfList 7 1 [3] x else 1 - vecOfList 7 1 [3] x) *
        (∏ x : Fin 1, if a x = true then vecOfList 7 1 [4] x else 1 - vecOfList 7 1 [4] x)
      else 0) = 5
    decide
  simp only [LineEquation.Correct, LayeredCircuit.combine, parCircuit, hi, Nat.zero_lt_succ,
    true_and]
  change (claim : ZMod 7) =
    MvPolynomial.eval (Sum.elim (vecOfList 7 ((parCircuit n).width (i + 1)) [2])
      (Sum.elim (vecOfList 7 ((parCircuit n).width i) [3])
        (vecOfList 7 ((parCircuit n).width i) [4])))
      (multilinearExtension ((parCircuit n).addPred (R := ZMod 7) i)) *
        ((atZero : ZMod 7) + (atOne : ZMod 7)) +
    MvPolynomial.eval (Sum.elim (vecOfList 7 ((parCircuit n).width (i + 1)) [2])
      (Sum.elim (vecOfList 7 ((parCircuit n).width i) [3])
        (vecOfList 7 ((parCircuit n).width i) [4])))
      (multilinearExtension ((parCircuit n).multPred (R := ZMod 7) i)) *
        ((atZero : ZMod 7) * (atOne : ZMod 7)) ↔ _
  rw [hadd, hmul]

private local instance : Fact (7 : ℕ).Prime := ⟨by norm_num⟩

private theorem succ_depth_inSpace :
    ComputableInSpaceWithOutput (fun n : ℕ => n + 1) encNat encNat
      fun n => n.size + (n + 1).size := by
  have hid : ComputableInSpaceWithOutput id encNat encNat (fun n => n.size + (n + 1).size) :=
    (ComputableInSpaceWithOutput.of_inO (ComputableInDegree.of_eq (f := id) (encIn := encNat)
      (encMid := encNat) fun _ => rfl).inO_one).mono_le fun n => by
        rw [length_encNat_eq_size]
        omega
  exact ComputableInSpaceWithOutput.budget_natAdd hid (ComputableInSpaceWithOutput.budget_const 1)

example :
    (∃ dec : LineEquation ℕ → Bool,
      ComputableInSpaceWithOutput dec (encLineEquation ℕ encNat) encBool
        (lineSpaceBound encNat parCircuit) ∧
      dec ⟨2, 1, 7, [2], [3], [4], 4, 5, 6⟩ = true ∧
      dec ⟨2, 1, 7, [2], [3], [4], 74, 26, 20⟩ = true ∧
      dec ⟨2, 1, 7, [2], [3], [4], 3, 5, 6⟩ = false ∧
      dec ⟨2, 1, 0, [2], [3], [4], 0, 0, 0⟩ = false ∧
      dec ⟨2, 3, 7, [2], [3], [4], 4, 5, 6⟩ = false ∧
      dec ⟨2 ^ 64, 2 ^ 64, 7, [2], [3], [4], 4, 5, 6⟩ = true ∧
      dec ⟨2 ^ 64, 2 ^ 64 + 1, 7, [2], [3], [4], 4, 5, 6⟩ = false) ∧
    ComputableInPolyTime (lineSpaceBound encNat parCircuit)
      (encLineEquation ℕ encNat) encUnary ∧
    ∃ K : ℕ, ∀ (n i : ℕ), i < (parCircuit n).depth →
      ∀ (x : SumcheckEnd (parCircuit n) (ZMod 7) i) (linePoly : Polynomial (ZMod 7)),
        lineSpaceBound encNat parCircuit
          (LineEquation.ofSumcheckEnd parCircuit n i 7 x linePoly) ≤
          K * ((n + 2).log2 + 1) := by
  have hdepthS : ComputableInSpaceWithOutput (fun n => (parCircuit n).depth) encNat encNat
      fun n => n.size + ((parCircuit n).depth).size :=
    succ_depth_inSpace.mono_le fun _ => le_rfl
  have hwidthS : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (parCircuit p.1).width p.2)
      (encProd encNat encNat) encNat fun p => p.1.size + p.2.size + (parCircuit p.1).width p.2 :=
    (ComputableInSpaceWithOutput.constZero (encIn := encProd encNat encNat)
      (encB := encNat) 1).mono_le
      fun _ => Nat.zero_le _
  obtain ⟨dec, hspace, hiff⟩ := exists_computableInSpace_lineEquation_of_unaryWiring
    hdepthS hwidthS parWiring_logSpace parWiring_eq
  obtain ⟨K, hK⟩ := exists_lineSpaceBound_ofSumcheckEnd_le (C := parCircuit)
    (S := fun n => n + 2) (p := fun _ => 7) (fun n => by omega)
    (PolyBounded.self.mono fun _ => by dsimp only [parCircuit]; omega)
    (fun n _ _ => by change 2 ^ 1 ≤ n + 2; omega) (PolyBounded.const 7)
  refine ⟨⟨dec, hspace, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    computableInPolyTime_lineSpaceBound_unary
      (ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.const 1),
    K, fun n i hi x linePoly => hK n i hi x linePoly⟩
  · exact (hiff _).mpr ((parLine_correct_iff 2 1 (by omega) 4 5 6).mpr (by decide))
  · exact (hiff _).mpr ((parLine_correct_iff 2 1 (by omega) 74 26 20).mpr (by decide))
  · exact Bool.eq_false_iff.mpr fun h =>
      absurd ((parLine_correct_iff 2 1 (by omega) 3 5 6).mp ((hiff _).mp h)) (by decide)
  · exact Bool.eq_false_iff.mpr fun h => by
      have := (hiff _).mp h
      simp [LineEquation.Correct] at this
  · exact Bool.eq_false_iff.mpr fun h => by
      have := (hiff _).mp h
      simp [LineEquation.Correct, parCircuit] at this
  · exact (hiff _).mpr ((parLine_correct_iff (2 ^ 64) (2 ^ 64) (by omega) 4 5 6).mpr (by decide))
  · exact Bool.eq_false_iff.mpr fun h => by
      have := (hiff _).mp h
      simp [LineEquation.Correct, parCircuit] at this

end WiringDelegation

/-! ### 2. Polynomial-time GKR word verifier witnesses -/

section UniformVerifier

-- Short tables and coordinates are zero-padded. Extra entries are ignored.
run_cmd do
  let short := evalTableMLEMod 7 2 [5, 9, 13] [3]
  let long := evalTableMLEMod 7 2 [5, 9, 13, 81, 32] [10, 7, 95]
  unless short == 1 && long == 1 do
    throwError "expected both table representations to evaluate to 1"

example : evalTableMLEMod 0 0 [123] [] = 0 := by decide

private def expPS : PowerSumParams := ⟨1, 60, 4⟩

example : (powerSumCircuit expPS).width 1 = 60 ∧ minModulus (powerSumCircuit expPS) = 31068 := by
  decide

private theorem powerSumCircuit_value_zero_eq (P : PowerSumParams) {R : Type*} [CommRing R] :
    ∀ i : ℕ, (powerSumCircuit P).value (fun _ => (0 : R)) i = fun _ => 0
  | 0 => rfl
  | i + 1 => by
    funext a
    simp only [LayeredCircuit.value, LayeredCircuit.step, powerSumCircuit_value_zero_eq P i]
    cases (powerSumCircuit P).gate i a <;> simp

private def expZeroInst : Instance PowerSumParams where
  index := expPS
  modulus := 1000003
  input := []
  claimedOutput := [0]

private def expBadInst : Instance PowerSumParams where
  index := expPS
  modulus := 1000003
  input := []
  claimedOutput := [1]

/-- Composite-modulus instance exceeding `4 * layerCost`, rejected by deterministic primality
testing in `exists_isInteractiveProof_uniform`. -/
private def expCompositeInst : Instance PowerSumParams where
  index := expPS
  modulus := 1000000
  input := []
  claimedOutput := [0]

private theorem expZeroInst_correct : expZeroInst.CorrectOutputFor powerSumCircuit := by
  rw [Instance.CorrectOutputFor]
  funext a
  have ha : a = fun j => j.elim0 := funext fun j => j.elim0
  subst ha
  have hzero : tableFn 1000003 ((powerSumCircuit expPS).width 0) [] = fun _ => 0 := by
    funext b
    simp [tableFn]
  change tableFn 1000003 0 [0] (fun j => j.elim0) =
    (powerSumCircuit expPS).output (tableFn 1000003 ((powerSumCircuit expPS).width 0) [])
      (fun j => j.elim0)
  rw [hzero, LayeredCircuit.output, powerSumCircuit_value_zero_eq]
  simp [tableFn, binaryValue]

private theorem expBadInst_incorrect : ¬ expBadInst.CorrectOutputFor powerSumCircuit := by
  intro h
  have hEval := congrFun h (fun j => j.elim0)
  have hzero : tableFn 1000003 ((powerSumCircuit expPS).width 0) [] = fun _ => 0 := by
    funext b
    simp [tableFn]
  change tableFn 1000003 0 [1] (fun j => j.elim0) =
    (powerSumCircuit expPS).output (tableFn 1000003 ((powerSumCircuit expPS).width 0) [])
      (fun j => j.elim0) at hEval
  rw [hzero, LayeredCircuit.output, powerSumCircuit_value_zero_eq] at hEval
  have h10 : (1 : ZMod 1000003) = 0 := by
    simpa [tableFn, binaryValue] using hEval
  revert h10
  decide

-- Strict word verifier obtained from Boolean wiring uniformity alone rejects the false claim.
example :
    ∃ check : LineEquation PowerSumParams → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encInstance PowerSumParams encPowerSumParams) encBool
        (verifierWithLineCheck powerSumCircuit check) ∧
      ∀ P, acceptProb (verifierWithLineCheck powerSumCircuit check expBadInst) P ≤
        10356 / 1000003 + 1 / 100 := by
  obtain ⟨check, hclock, _, _, hs⟩ :=
    exists_isOraclePPTOn_verifierWithLineCheck isLogSpaceUniform_powerSumCircuit
  refine ⟨check, hclock, fun P => ?_⟩
  have h := acceptProb_verifierWithLineCheck_sound powerSumCircuit check hs expBadInst
    (by unfold expBadInst; norm_num) expBadInst_incorrect P
  have hCost : layerCost (powerSumCircuit expPS) = 10356 := by decide
  simpa [expBadInst, hCost] using h

-- One uniform verifier on the general `Instance PowerSumParams` type accepts the valid prime
-- instance, rejects the false claim, and rejects a large composite modulus via AKS primality.
example :
    4 * layerCost (powerSumCircuit expPS) ≤ expCompositeInst.modulus ∧
    ∃ V : Instance PowerSumParams → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encInstance PowerSumParams encPowerSumParams) encBool V ∧
      (∃ P, 1 ≤ acceptProb (V expZeroInst) P) ∧
      (∀ P, acceptProb (V expBadInst) P ≤ 1 / 3) ∧
      (∀ P, acceptProb (V expCompositeInst) P ≤ 1 / 3) := by
  obtain ⟨V, hPPT, hV⟩ := exists_isInteractiveProof_uniform isLogSpaceUniform_powerSumCircuit
  refine ⟨by decide, V, hPPT,
    hV.complete expZeroInst ⟨by unfold expZeroInst; norm_num, by decide, expZeroInst_correct⟩,
    hV.sound expBadInst (fun ⟨_, _, h⟩ => expBadInst_incorrect h),
    hV.sound expCompositeInst (fun ⟨hp, _, _⟩ => by unfold expCompositeInst at hp; norm_num at hp)⟩

-- Fixed depth-65 circuit and modulus: affine clock over all input tables.
example :
    ∃ (check : LineEquation PowerSumParams → FunctionOracleComp Unit Bool)
      (t : Instance PowerSumParams → ℕ) (c : ℕ),
      ComputesOracleInTimeOn (encInstance PowerSumParams encPowerSumParams) encBool t
        (verifierWithLineCheck powerSumCircuit check) ∧
      (∀ xs, t {expZeroInst with input := xs} ≤ ((encNatList xs).length + 1) * c) ∧
      ∃ P, acceptProb (verifierWithLineCheck powerSumCircuit check expZeroInst) P = 1 := by
  let inputs (xs : List ℕ) := {expZeroInst with input := xs}
  let S := 66 * 2 ^ 60
  obtain ⟨check, t, Q, hm, _, htime, hc, _⟩ := exists_time_uniformVerifier_of_succinct
    isLogSpaceUniform_powerSumCircuit inputs (fun _ => S)
    (fun _ => by change 2 ^ (powerSumCircuit expPS).width 0 ≤ 66 * 2 ^ 60; decide)
    (PolyBounded.const (expZeroInst.controlLength encPowerSumParams))
  exact ⟨check, t, Q S.log2, hm, htime, hc expZeroInst (by unfold expZeroInst; norm_num)
    (by decide) expZeroInst_correct⟩

example :
    expZeroInst ∈
      {a : Instance PowerSumParams |
        a.modulus.Prime ∧ 4 * layerCost (powerSumCircuit a.index) ≤ a.modulus ∧
          a.CorrectOutputFor powerSumCircuit} ∧
    {a : Instance PowerSumParams |
      a.modulus.Prime ∧ 4 * layerCost (powerSumCircuit a.index) ≤ a.modulus ∧
        a.CorrectOutputFor powerSumCircuit} ∈
      IP (encInstance PowerSumParams encPowerSumParams) :=
  ⟨⟨by unfold expZeroInst; norm_num, by decide, expZeroInst_correct⟩,
    mem_IP_uniform isLogSpaceUniform_powerSumCircuit⟩

private def smallPS : PowerSumParams := ⟨1, 2, 1⟩

private def smallInst : Instance PowerSumParams where
  index := smallPS
  modulus := 1009
  input := [3, 5]
  claimedOutput := [272]

private def smallBadInst : Instance PowerSumParams where
  index := smallPS
  modulus := 1009
  input := [3, 5]
  claimedOutput := [273]

private theorem smallInst_correct : smallInst.CorrectOutputFor powerSumCircuit := by
  rw [Instance.CorrectOutputFor]
  funext a
  have ha : a = fun j => j.elim0 := funext fun j => j.elim0
  subst ha
  decide

private theorem smallBadInst_incorrect : ¬ smallBadInst.CorrectOutputFor powerSumCircuit := by
  intro h
  have hEval := congrFun h (fun j => j.elim0)
  revert hEval
  decide

example :
    ∃ check : LineEquation PowerSumParams → FunctionOracleComp Unit Bool,
      (∃ P : Cslib.Complexity.Prover Unit,
        Complexity.acceptProb (verifierWithLineCheck powerSumCircuit check smallInst) P = 1) ∧
      (∀ P : Cslib.Complexity.Prover Unit,
        Complexity.acceptProb (verifierWithLineCheck powerSumCircuit check smallBadInst) P ≤
          31 / 1009 + 1 / 100) ∧
      verifierWithLineCheck powerSumCircuit check { smallInst with modulus := 2 } = pure false ∧
      verifierWithLineCheck powerSumCircuit check { smallInst with modulus := 0 } = pure false ∧
      (∀ P : Cslib.Complexity.Prover Unit,
        Complexity.acceptProb
          (verifierWithLineCheck powerSumCircuit check { smallInst with modulus := 2 }) P = 0) := by
  obtain ⟨check, _, hc, hs⟩ :=
    exists_complete_sound_uniformVerifier isLogSpaceUniform_powerSumCircuit
  refine ⟨check, hc smallInst (by unfold smallInst; norm_num) (by decide) smallInst_correct,
    fun P => ?_,
    verifierWithLineCheck_of_lt_minModulus powerSumCircuit check (by decide),
    verifierWithLineCheck_of_lt_minModulus powerSumCircuit check (by decide),
    fun P => ?_⟩
  · have h := hs smallBadInst (by unfold smallBadInst; norm_num) smallBadInst_incorrect P
    have hCost : layerCost (powerSumCircuit smallPS) = 31 := by decide
    simpa [smallBadInst, hCost] using h
  · refine Complexity.acceptProb_eq_zero P fun r hr => ?_
    rw [verifierWithLineCheck_of_lt_minModulus powerSumCircuit check (by decide),
      Complexity.Prover.run_pure, PMF.mem_support_pure_iff] at hr
    simp [hr]

private def encUnitIdx : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private def mixedWidth (i : ℕ) : ℕ := if i = 0 then 2 else 1

private def mixedClauses : List WiringClause :=
  [ ⟨.add, [some false], [.var 0 false, .const false], [.var 0 false, .const true]⟩,
    ⟨.mul, [some true], [.var 0 false, .const false], [.var 0 false, .const true]⟩ ]

private def mixedCircuit : LayeredCircuit :=
  LayeredCircuit.ofClauses 1 mixedWidth (fun _ => mixedClauses)

private theorem fin_mixed_cases (a : Fin (mixedCircuit.width (0 + 1)) → Bool) :
    a = (fun _ => false) ∨ a = (fun _ => true) := by
  have hw : mixedCircuit.width (0 + 1) = 1 := rfl
  cases h : a ⟨0, by omega⟩
  · exact Or.inl (funext fun j => by
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj, h])
  · exact Or.inr (funext fun j => by
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj, h])

private theorem isLogSpaceUniform_mixedCircuit :
    LayeredCircuit.IsLogSpaceUniform encUnitIdx (fun _ => mixedCircuit) := by
  have hDepth : ComputableInLogSpace (fun _ : Unit => mixedCircuit.depth) encUnitIdx encUnary :=
    ComputableInLogSpace.const 1
  have hWidth : ComputableInLogSpace (fun q : Unit × ℕ => mixedCircuit.width q.2)
      (encProd encUnitIdx encUnary) encUnary :=
    (ComputableInLogSpace.ite_decide
      (ComputableInLogSpace.unaryLeConst 0 (ComputableInLogSpace.snd encUnitIdx encUnary))
      (ComputableInLogSpace.const 2) (ComputableInLogSpace.const 1)).congr_fun fun q => by
        simp [mixedCircuit, LayeredCircuit.ofClauses, mixedWidth]
  have hGqFields : ComputableInLogSpace
      (fun q : GateQuery Unit => (q.index, q.layer, q.outGate))
      (encGateQuery Unit encUnitIdx) (encGateQueryFields Unit encUnitIdx) :=
    ComputableInLogSpace.of_eq (encGateQuery_apply Unit encUnitIdx)
  have hqA : ComputableInLogSpace GateQuery.outGate (encGateQuery Unit encUnitIdx) encBits :=
    ComputableInLogSpace.snd' (ComputableInLogSpace.snd' hGqFields)
  let gateAt : GateQuery Unit → Gate := fun q => if q.outGate.headD false then .mul else .add
  let leftAt : GateQuery Unit → List Bool := fun q => q.outGate.take 1 ++ [false]
  let rightAt : GateQuery Unit → List Bool := fun q => q.outGate.take 1 ++ [true]
  have hHead : ComputableInLogSpace (fun q : GateQuery Unit => q.outGate.headD false)
      (encGateQuery Unit encUnitIdx) encBool :=
    (ComputableInLogSpace.bitsHeadD false).comp' hqA
  have hGateAt : ComputableInLogSpace gateAt (encGateQuery Unit encUnitIdx) encGate :=
    ComputableInLogSpace.ite hHead (ComputableInLogSpace.const Gate.mul)
      (ComputableInLogSpace.const Gate.add)
  have hTake : ComputableInLogSpace (fun q : GateQuery Unit => q.outGate.take 1)
      (encGateQuery Unit encUnitIdx) encBits :=
    (ComputableInLogSpace.of_take_one fun _ => rfl).comp hqA
  have hLeftAt : ComputableInLogSpace leftAt (encGateQuery Unit encUnitIdx) encBits :=
    ComputableInLogSpace.bitsAppend hTake (ComputableInLogSpace.const [false])
  have hRightAt : ComputableInLogSpace rightAt (encGateQuery Unit encUnitIdx) encBits :=
    ComputableInLogSpace.bitsAppend hTake (ComputableInLogSpace.const [true])
  refine LayeredCircuit.IsLogSpaceUniform.of_neighbours hDepth hWidth hGateAt hLeftAt hRightAt
    (fun u i hi a => ?_) (fun u i hi a => ?_) (fun u i hi a => ?_)
  · cases u
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rcases fin_mixed_cases a with rfl | rfl <;> decide
  · cases u
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rcases fin_mixed_cases a with rfl | rfl <;> decide
  · cases u
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rcases fin_mixed_cases a with rfl | rfl <;> decide

private def mixedGoodInst : Instance Unit := ⟨(), 101, [3, 5, 7, 11], [8, 77]⟩
private def mixedBadInst : Instance Unit := ⟨(), 101, [3, 5, 7, 11], [8, 78]⟩

private theorem mixedGoodInst_correct :
    mixedGoodInst.CorrectOutputFor (fun _ => mixedCircuit) := by
  rw [Instance.CorrectOutputFor]
  funext a
  change tableFn 101 (mixedCircuit.width (0 + 1)) [8, 77] a =
    mixedCircuit.output (tableFn 101 (mixedCircuit.width 0) [3, 5, 7, 11]) a
  rcases fin_mixed_cases a with rfl | rfl <;> decide

private theorem mixedBadInst_incorrect :
    ¬ mixedBadInst.CorrectOutputFor (fun _ => mixedCircuit) := by
  intro h
  have hEval := congrFun h (fun _ => true)
  revert hEval
  decide

example :
    (∃ check : LineEquation Unit → FunctionOracleComp Unit Bool,
      (∃ P : Cslib.Complexity.Prover Unit,
        Complexity.acceptProb (verifierWithLineCheck (fun _ => mixedCircuit) check mixedGoodInst)
          P = 1) ∧
      ∀ P : Cslib.Complexity.Prover Unit,
        Complexity.acceptProb (verifierWithLineCheck (fun _ => mixedCircuit) check mixedBadInst)
          P ≤ 12 / 101 + 1 / 100) ∧
    {a : Instance Unit |
      a.modulus.Prime ∧ 4 * layerCost mixedCircuit ≤ a.modulus ∧
        a.CorrectOutputFor (fun _ => mixedCircuit)} ∈
      IP (encInstance Unit encUnitIdx) := by
  obtain ⟨check, _, hc, hs⟩ :=
    exists_complete_sound_uniformVerifier isLogSpaceUniform_mixedCircuit
  refine ⟨⟨check, hc mixedGoodInst (by unfold mixedGoodInst; norm_num) (by decide)
    mixedGoodInst_correct, fun P => ?_⟩, mem_IP_uniform isLogSpaceUniform_mixedCircuit⟩
  have h := hs mixedBadInst (by unfold mixedBadInst; norm_num) mixedBadInst_incorrect P
  have hCost : layerCost mixedCircuit = 12 := by decide
  simpa [mixedBadInst, hCost] using h

end UniformVerifier

/-! ### 3. Unbounded-depth Boolean-word GKR family -/

section DepthTime

private def depthCircuit (n : ℕ) : LayeredCircuit where
  depth := n + 1
  width i := if i = 0 then n.size else 0
  gate _ _ := .mul
  left _ _ _ := false
  right _ _ _ := false

private def depthWiring (q : WiringQuery ℕ) : Bool :=
  decide (Gate.mul = q.gate) && (q.leftGate.all (!·) && q.rightGate.all (!·))

open ComputableInLogSpace in
private theorem depthWiring_space :
    ComputableInLogSpace depthWiring (encWiringQuery ℕ encUnary encNat) encBool := by
  have fields : ComputableInLogSpace
      (fun q : WiringQuery ℕ => (q.index, q.gate, q.layer, q.outGate, q.leftGate, q.rightGate))
      (encWiringQuery ℕ encUnary encNat) (encWiringQueryFields ℕ encUnary encNat) :=
    of_eq (encWiringQuery_apply ℕ encUnary encNat)
  have labels := snd' (snd' (snd' (snd' fields)))
  exact bool_and (equal (const Gate.mul) (fst' (snd' fields)))
    (bool_and ((bitsAll (!·)).comp (fst' labels)) ((bitsAll (!·)).comp (snd' labels)))

private theorem depthWiring_correct (n : ℕ) (g : Gate) (i : ℕ) (_ : i < (depthCircuit n).depth)
    (a : Fin ((depthCircuit n).width (i + 1)) → Bool)
    (b c : Fin ((depthCircuit n).width i) → Bool) :
    depthWiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
      (depthCircuit n).isWiring g i a b c := by
  have bits {k : ℕ} (f : Fin k → Bool) :
      (List.ofFn f).all (!·) = decide ((fun _ => false) = f) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      funext i
      have ha := h (f i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      cases hb : f i <;> simp_all
    · rintro rfl v hv
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hv
      rfl
  apply Bool.eq_iff_iff.mpr
  simp only [depthWiring, LayeredCircuit.isWiring, Bool.and_eq_true, decide_eq_true_eq]
  rw [bits b, bits c]
  simp only [decide_eq_true_eq]
  rfl

private def depthSize (n : ℕ) : ℕ := n + 1 + 2 ^ n.size

private noncomputable def depthPrime (n : ℕ) : ℕ :=
  (Nat.exists_prime_lt_and_le_two_mul (100 * (n + 1)) (by omega)).choose

private theorem depthPrime_range (n : ℕ) : (depthPrime n).Prime ∧ 100 * (n + 1) < depthPrime n ∧
    depthPrime n ≤ 2 * (100 * (n + 1)) :=
  (Nat.exists_prime_lt_and_le_two_mul (100 * (n + 1)) (by omega)).choose_spec

private theorem true_first_correct (p : ℕ) (suffix : List Bool) :
    (Instance.ofBooleanWord p (true :: suffix)).CorrectOutputFor depthCircuit := by
  let n := (true :: suffix).length
  let x := tableFn p ((depthCircuit n).width 0) ((true :: suffix).map Bool.toNat)
  have hinput : x (fun _ => false) = 1 := by
    simp [x, tableFn, List.ofFn_const, BitString.binaryValue_replicate_false]
  have hvalue (k : ℕ) : (depthCircuit n).value x k (fun _ => false) = 1 := by
    induction k with
    | zero => exact hinput
    | succ k ih =>
      change (depthCircuit n).value x k (fun _ => false) *
        (depthCircuit n).value x k (fun _ => false) = 1
      rw [ih, one_mul]
  change tableFn p ((depthCircuit n).width (depthCircuit n).depth) [1] = (depthCircuit n).output x
  funext label
  have hlabel : label = fun _ => false := funext fun i => Fin.elim0 i
  rw [hlabel, LayeredCircuit.output, hvalue]
  simp [tableFn, List.ofFn_const, BitString.binaryValue_replicate_false]

example :
    ∃ (check : LineEquation ℕ → FunctionOracleComp Unit Bool) (t : Instance ℕ → ℕ)
      (Q : ℕ → ℕ),
    ComputesOracleInTimeOn (encInstance ℕ encNat) encBool t
      (verifierWithLineCheck depthCircuit check) ∧
    PolynomiallyBounded Q ∧
    ∀ w : List Bool, let n := w.length
      t (Instance.ofBooleanWord (depthPrime n) w) ≤ (2 * n + 2) * Q (depthSize n).log2 ∧
        (depthPrime n).Prime ∧ minModulus (depthCircuit n) ≤ depthPrime n ∧
        (∀ suffix, w = true :: suffix → ∃ P,
          acceptProb (verifierWithLineCheck depthCircuit check
            (Instance.ofBooleanWord (depthPrime n) w)) P = 1) := by
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun n => (depthCircuit n).depth) encNat encNat :=
    binary_add' id' (const 1)
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (depthCircuit q.1).width q.2)
      (encProd encNat encNat) encUnary :=
    ite_decide (decide_eq' (snd _ _) (const 0)) (binary_size.comp (fst _ _)) (const 0)
  have hfield : PolyBounded depthSize depthPrime := PolyBounded.of_forall_le 200 1 fun n => by
    have h := (depthPrime_range n).2.2
    simp only [depthSize, pow_one]
    have := Nat.zero_le (2 ^ n.size)
    omega
  obtain ⟨check, t, Q, machine, hQ, htime, hcomplete, _⟩ :=
    exists_time_uniformVerifier_of_paddedWiring
    depthCircuit hd hw (by intros; simp [depthCircuit]) depthWiring_space depthWiring_correct
    depthSize depthPrime
    (by intro n; exact (Nat.le_succ n).trans (Nat.le_add_right _ _))
    (by intro n; simp [depthCircuit, depthSize]) hfield
  have hmin (n : ℕ) : minModulus (depthCircuit n) ≤ depthPrime n := by
    have hbudget : minModulus (depthCircuit n) = 3 * (1 + 5 * n.size) := by
      simp [minModulus, layerCost, depthCircuit, List.range_succ_eq_map, Function.comp_def]
    change minModulus (depthCircuit n) ≤ depthPrime n
    rw [hbudget]
    have h := (depthPrime_range n).2.1
    have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  refine ⟨check, t, Q, machine, hQ, fun w => ⟨?_, (depthPrime_range _).1, hmin _, ?_⟩⟩
  · simpa only [depthCircuit, Nat.mul_two, Nat.two_mul, Nat.add_assoc] using htime w
  · rintro suffix rfl
    exact hcomplete _ (depthPrime_range _).1 (hmin _) (true_first_correct _ suffix)

end DepthTime

/-! ### 4. Bit-local configuration matrices and factored multilinear extensions -/

section ConfigMatrix

open Cslib.Interactive.GKR.ConfigEncoding Cslib.Interactive.GKR.ConfigMachine
  Cslib.Interactive.GKR.ConfigEval

/-- Negation of one bit: its square returns to the start and its cube does not. -/
example : (stepMatrix ℤ (fun b : Bool => !b) ^ 2) true true = 1 ∧
    (stepMatrix ℤ (fun b : Bool => !b) ^ 3) true true = 0 := by
  simp [stepMatrix_pow_apply]

/-- A counter that saturates at `3` reaches this fixed point within four steps from every
start. -/
example (a : Fin 4) :
    (stepMatrix ℚ (fun i : Fin 4 => if i = 3 then 3 else i + 1) ^ 4) a 3 = 1 := by
  rw [stepMatrix_pow_apply_eq_one_iff]
  revert a
  decide

-- Computable modular factor evaluators on non-Boolean coordinates.
#guard eqFactorMod 7 2 3 == 1
#guard fieldLitProdMod 7 2 0 1 [2, 3] == 3
#guard fieldPairProdMod 7 2 0 1 2 [2, 3] [4, 5] == 4
#guard tapeCellsFactorMod 7 2 0 0 1 2 [2, 3, 4, 5] [4, 5, 6, 1] == 3

/-- A local rule on two bits that flips bit `0` and preserves bit `1`: the factored sum-of-products
matches the multilinear extension at non-Boolean points over `ZMod 11`. -/
example :
    let r : LocalRule (Fin 2) Bool :=
      { support := fun _ => {0}
        guard := fun b _ => b
        update := fun b _ => !b }
    let u : Fin 2 → ZMod 11 := ![2, 3]
    let v : Fin 2 → ZMod 11 := ![5, 7]
    MvPolynomial.eval (Sum.elim u v)
      (matrixExtension (stepMatrix (ZMod 11) (fun a : Fin 2 → Bool => fun i =>
        if i = 0 then !a 0 else a i))) =
      ∑ L : Bool, ∏ j : Fin 2, r.factor L u v j := by
  intro r u v
  exact r.eval_matrixExtension_stepMatrix (view := fun a => a 0)
    (fun a L => by simp [r, LocalRule.Matches])
    (fun a => by funext i; fin_cases i <;> simp [r, LocalRule.apply]) u v

/-- A deterministic machine that immediately emits `b` and halts. -/
private def constHaltTM (b : Bool) : Turing.MultiTapeTM 0 Bool Unit :=
  Turing.MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := .zero
      workTapes := Fin.elim0
      output := some b
      state := none }

private theorem constHaltTM_runsInSpace (b : Bool) (w : List Bool) :
    (constHaltTM b).toMultiTapeNTM.RunsInSpace w 0 := by
  intro p
  simp [Turing.MultiTapeNTM.ComputationPath.space, Turing.MultiTapeNTM.RunPath.space]

private theorem constHaltTM_accepts_iff (b : Bool) (w : List Bool) :
    (constHaltTM b).toMultiTapeNTM.Accepts w ↔ b = true := by
  rw [Turing.MultiTapeNTM.accepts_iff_reflTransGen_viewStep]
  let a : Turing.Action 0 Bool Unit := ⟨.zero, Fin.elim0, some b, none⟩
  let v₀ := (constHaltTM b).toMultiTapeNTM.initView w
  let v₁ := (v₀.step a).summarizeOutput
  have hv₀₁ : (constHaltTM b).toMultiTapeNTM.ViewStep v₀ v₁ := by
    refine ⟨a, ?_, rfl⟩
    simp [v₀, constHaltTM, Turing.MultiTapeTM.ofTr,
      Turing.MultiTapeNTM.initView, Turing.FiniteCfg.init, a]
  have hreach : ∀ {v}, Relation.ReflTransGen (constHaltTM b).toMultiTapeNTM.ViewStep v₀ v →
      v = v₀ ∨ v = v₁ := by
    intro v hv
    induction hv with
    | refl => exact .inl rfl
    | @tail x y _ hxy ih =>
      rcases ih with rfl | rfl
      · rcases hxy with ⟨a', ha', rfl⟩
        have ha : a' = a := by
          simpa [v₀, constHaltTM, Turing.MultiTapeTM.ofTr,
            Turing.MultiTapeNTM.initView, Turing.FiniteCfg.init, a] using ha'.symm
        exact .inr (by simp [v₁, ha])
      · have hy : y = v₁ := by
          simpa [Turing.MultiTapeNTM.ViewStep, v₁, Turing.FiniteCfg.summarizeOutput,
            Turing.FiniteCfg.step, a] using hxy
        exact .inr hy
  constructor
  · rintro ⟨v, hv, hst, hout⟩
    rcases hreach hv with rfl | rfl
    · simp [v₀, Turing.MultiTapeNTM.initView, Turing.FiniteCfg.init, constHaltTM] at hst
    · cases b <;> simp [v₁, v₀, Turing.FiniteCfg.summarizeOutput, Turing.FiniteCfg.step,
        Turing.MultiTapeNTM.initView, Turing.FiniteCfg.init, Turing.MultiTapeNTM.outputClass,
        Turing.OutputSummary.ofList, Turing.OutputSummary.toList, a] at hout ⊢
  · rintro rfl
    refine ⟨v₁, Relation.ReflTransGen.single hv₀₁, rfl, ?_⟩
    simp [v₁, v₀, Turing.FiniteCfg.summarizeOutput, Turing.FiniteCfg.step,
      Turing.MultiTapeNTM.initView, Turing.FiniteCfg.init, Turing.MultiTapeNTM.outputClass,
      Turing.OutputSummary.ofList, Turing.OutputSummary.toList, a]

/-- Accepting and rejecting witnesses for the bit-local transition matrix, zero-modulus sentinel,
algebraic MLE agreement over `ZMod 7`, and native polynomial-time evaluation certificate. -/
example :
    (stepMatrix ℚ (bitStepFin (k := 0) (b := windowBits 0) (bq := stateBits Unit)
        (bin := inputPosBits 0) (localNext (constHaltTM true) [])) ^
        2 ^ configBits 0 Unit 0 0)
      (encodeFin (startFields (constHaltTM true))) (encodeFin acceptFields) = 1 ∧
    (stepMatrix ℚ (bitStepFin (k := 0) (b := windowBits 0) (bq := stateBits Unit)
        (bin := inputPosBits 0) (localNext (constHaltTM false) [])) ^
        2 ^ configBits 0 Unit 0 0)
      (encodeFin (startFields (constHaltTM false))) (encodeFin acceptFields) = 0 ∧
    evalConfigMLEMod (constHaltTM true) ⟨[], 0, 0, [2, 3], [4, 5]⟩ = 0 ∧
    ComputableInPolyTime (evalConfigMLEMod (constHaltTM true)) encConfigMLEQuery encNat ∧
    ((evalConfigMLEMod (constHaltTM true) ⟨[], 0, 7, [2, 3], [4, 5]⟩ : ℕ) : ZMod 7) =
      MvPolynomial.eval
        (Fin.append (vecOfList 7 (configBits 0 Unit 0 0) [2, 3])
          (vecOfList 7 (configBits 0 Unit 0 0) [4, 5]))
        (multilinearExtension (MatrixPower.table
          (stepMatrix (ZMod 7) (bitStepFin (k := 0) (b := windowBits 0) (bq := stateBits Unit)
            (bin := inputPosBits 0) (localNext (constHaltTM true) []))))) := by
  have hacc := (stepMatrix_pow_apply_eq_one_iff_accepts_fin_of_runsInSpace (R := ℚ)
    (constHaltTM_runsInSpace true [])).mpr ((constHaltTM_accepts_iff true []).mpr rfl)
  have hrej : (stepMatrix ℚ (bitStepFin (k := 0) (b := windowBits 0) (bq := stateBits Unit)
      (bin := inputPosBits 0) (localNext (constHaltTM false) [])) ^
      2 ^ configBits 0 Unit 0 0)
      (encodeFin (startFields (constHaltTM false))) (encodeFin acceptFields) = 0 := by
    have hne := mt (stepMatrix_pow_apply_eq_one_iff_accepts_fin_of_runsInSpace (R := ℚ)
      (constHaltTM_runsInSpace false [])).mp
      (by simp [constHaltTM_accepts_iff])
    simp only [List.length_nil] at hne
    rw [stepMatrix_pow_apply] at hne ⊢
    split_ifs at hne ⊢
    · exact absurd rfl hne
    · rfl
  exact ⟨hacc, hrej, evalConfigMLEMod_zero_modulus (constHaltTM true) _ rfl,
    computableInPolyTime_evalConfigMLEMod (constHaltTM true),
    natCast_evalConfigMLEMod (constHaltTM true) ⟨[], 0, 7, [2, 3], [4, 5]⟩⟩

end ConfigMatrix

section MatrixPowerWitness

open MatrixPower MvPolynomial Turing.MultiTapeTM ComputableInPolyTime

/-- The `2 × 2` identity matrix with `n` squarings for the parameter `n`, and its multilinear
extension `u v + (1 - u) (1 - v)` modulo `p`. -/
private def idFamily : Family ℕ where
  dim _ := 1
  steps n := n
  matrix _ := 1
  evalBase _ p pt := (pt.getD 0 0 * pt.getD 1 0 +
    subModNat p 1 (pt.getD 0 0) * subModNat p 1 (pt.getD 1 0)) % p
  evalBase_spec _ p hp pt := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have h0 (g : (Fin 0 → Bool) → ZMod p) (y : Fin 0 → ZMod p) :
        eval y (multilinearExtension g) = g Fin.elim0 := by
      rw [show y = fun i => bitVal (ZMod p) ((Fin.elim0 : Fin 0 → Bool) i) from
        funext fun i => i.elim0, eval_multilinearExtension]
    have ht (x : Fin (1 + 1) → Bool) :
        table (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) (ZMod p)) x =
          if x 0 = x 1 then 1 else 0 := by
      simp only [table, Matrix.one_apply]
      refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun j => ?_⟩ rfl rfl
      rwa [Fin.fin_one_eq_zero j]
    rw [Matrix.map_one _ Nat.cast_zero Nat.cast_one]
    simp only [eval_multilinearExtension_fin_succ, h0, ht, Fin.cons_zero, Fin.cons_one,
      Fin.tail, vecOfList, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, natCast_subModNat,
      Nat.cast_one]
    simp
    ring

private theorem idFamily_isPolyTime : idFamily.IsPolyTime encUnary where
  dim := const 1
  steps := id'
  evalBase := by
    have hp : ComputableInPolyTime (fun q : ℕ × ℕ × List ℕ => q.2.1)
        (encProd encUnary (encProd encNat encNatList)) encNat := by fun_prop
    have hpt : ComputableInPolyTime (fun q : ℕ × ℕ × List ℕ => q.2.2)
        (encProd encUnary (encProd encNat encNatList)) encNatList := by fun_prop
    have hu := listGetDWithInput hpt (const 0) 0
    have hv := listGetDWithInput hpt (const 1) 0
    exact binary_mod' (binary_add' (binary_mul' hu hv)
      (binary_mul' (computableInPolyTime_subModNat hp (const 1) hu)
        (computableInPolyTime_subModNat hp (const 1) hv))) hp

private theorem idFamily_rowSum (ι : ℕ) (u : Fin 1 → Bool) : ∑ v, idFamily.matrix ι u v ≤ 1 := by
  simp only [idFamily, Matrix.one_apply, Finset.sum_ite_eq]
  split_ifs <;> omega

/-- The diagonal entry claim is true and the off-diagonal one, of the same valid length, is
false. -/
private theorem idFamily_holds (n : ℕ) :
    (⟨n, [false], [false]⟩ : MatrixPower.Instance ℕ).Holds idFamily ∧
      ¬ (⟨n, [false], [true]⟩ : MatrixPower.Instance ℕ).Holds idFamily := by
  have hne : ofList 1 [false] ≠ ofList 1 [true] := fun h => by
    simpa [ofList] using congrFun h 0
  refine ⟨⟨rfl, rfl, ?_⟩, fun ⟨_, _, h⟩ => ?_⟩
  · exact (congrFun (congrFun (one_pow (M := Matrix (Fin (idFamily.dim n) → Bool)
      (Fin (idFamily.dim n) → Bool) ℕ) (2 ^ n)) _) _).trans (Matrix.one_apply_eq _)
  · have h0 : ((1 : Matrix (Fin (idFamily.dim n) → Bool) (Fin (idFamily.dim n) → Bool) ℕ) ^ 2 ^ n)
        (ofList 1 [false]) (ofList 1 [true]) = 0 := by
      rw [one_pow]
      exact Matrix.one_apply_ne hne
    exact zero_ne_one (h0.symm.trans h)

example : {a : MatrixPower.Instance ℕ | a.Holds idFamily} ∈
    IP (MatrixPower.encInstance ℕ encUnary) :=
  mem_IP idFamily idFamily_isPolyTime idFamily_rowSum

example (n : ℕ) (P : Prover Unit) :
    acceptProb (wordVerifier idFamily ⟨n, [false], [true]⟩) P ≤ 1 / 4 :=
  acceptProb_wordVerifier_le_quarter idFamily ⟨n, [false], [true]⟩ (idFamily_rowSum n)
    (idFamily_holds n).2 P

example (n : ℕ) :
    ∃ P : Prover Unit, acceptProb (wordVerifier idFamily ⟨n, [false], [false]⟩) P = 1 :=
  exists_acceptProb_wordVerifier_eq_one idFamily _ (idFamily_holds n).1

-- Executable checks of the computable honest prover on the `2 × 2` identity family (`p = 37`):
-- round-0 sumcheck polynomial `(1 - X)^2 = 1 - 2X + X^2`, empty challenge-step and past-level
-- replies, and line-restriction polynomial `u v + (1 - u)(1 - v)` on `((0, 3), (3, 0))`.
#guard modulus idFamily 1 == 37
#guard decodeResidues (modulus idFamily 1) 2
  (honestReply idFamily ⟨1, [false], [false]⟩ [] []) == [1, 35, 1]
#guard honestReply idFamily ⟨1, [false], [false]⟩ [([], [])] [] == []
#guard honestReply idFamily ⟨0, [false], [false]⟩ [] [] == []
#guard decodeResidues (modulus idFamily 1) 2
  (honestReply idFamily ⟨1, [false], [false]⟩ [([], []), (encNat 3, [])] []) == [35, 18, 19]

example (n : ℕ) :
    acceptProb (wordVerifier idFamily ⟨n, [false], [false]⟩)
      (honestProver idFamily ⟨n, [false], [false]⟩) = 1 :=
  acceptProb_wordVerifier_honestReply idFamily _ (idFamily_holds n).1

example (n : ℕ) :
    (wordVerifier idFamily ⟨n, [false], [false]⟩).IsQueryBounded (4 * n) ∧
      ((wordVerifier idFamily ⟨n, [false], [false]⟩).QueriesSatisfy fun req =>
        req.2.length ≤ (encNat (modulus idFamily n)).length) ∧
      ∀ out ∈ ((honestProver idFamily ⟨n, [false], [false]⟩).run
          (wordVerifier idFamily ⟨n, [false], [false]⟩) []).support,
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          4 * n * ((encNat (modulus idFamily n)).length + 5 * elemWidth (modulus idFamily n)) := by
  obtain ⟨hqb, hqs⟩ := queryBounds_wordVerifier idFamily ⟨n, [false], [false]⟩
  refine ⟨hqb.mono (le_of_eq (by
      change 2 * n * (1 + 1) = 4 * n
      ring)), hqs, fun out hout => ?_⟩
  have hcomm := twoWayComm_wordVerifier_ofHistoryFun_le idFamily ⟨n, [false], [false]⟩
    (honestReply idFamily ⟨n, [false], [false]⟩) (length_honestReply_le idFamily _) hout
  refine hcomm.trans_eq ?_
  change 2 * n * (1 + 1) * ((encNat (modulus idFamily n)).length +
    (2 * 1 + 3) * elemWidth (modulus idFamily n)) = _
  ring

example :
    IsOraclePPTOn (MatrixPower.encInstance ℕ encUnary) encBool (wordVerifier idFamily) ∧
      (∀ n P, acceptProb (wordVerifier idFamily ⟨n, [false], [true]⟩) P ≤ 1 / 4) ∧
      ∃ (time : MatrixPower.Instance ℕ × (Interaction.History × List Bool) → ℕ)
        (C D C_tot D_tot : ℕ),
        ComputableInOWithOutput
          (fun x : MatrixPower.Instance ℕ × (Interaction.History × List Bool) =>
            honestReply idFamily x.1 x.2.1 x.2.2)
          (Interaction.encReplyInput (MatrixPower.encInstance ℕ encUnary)) encBits time time ∧
        (∀ a h msg, time (a, h, msg) ≤ C * 2 ^ (D * idFamily.dim a.index) *
          ((Interaction.encReplyInput (MatrixPower.encInstance ℕ encUnary)
            (a, h, msg)).length + 1) ^ D) ∧
        (∀ n, acceptProb (wordVerifier idFamily ⟨n, [false], [false]⟩)
          (honestProver idFamily ⟨n, [false], [false]⟩) = 1) ∧
        ∀ n (out : Bool × Interaction.History),
          out ∈ ((honestProver idFamily ⟨n, [false], [false]⟩).run
            (wordVerifier idFamily ⟨n, [false], [false]⟩) []).support →
          (∑ k : Fin out.2.length, (time (⟨n, [false], [false]⟩, out.2.take k.val,
              (out.2[k.val]).1) + 1)) ≤
            C_tot * 2 ^ (D_tot * idFamily.dim n) *
              ((MatrixPower.encInstance ℕ encUnary ⟨n, [false], [false]⟩).length + 1) ^ D_tot := by
  obtain ⟨hPPT, hsound, time, C, D, C_tot, D_tot, hcomp, hmsg, htot, hcomp1⟩ :=
    exists_doublyEfficient_wordVerifier idFamily idFamily_isPolyTime idFamily_rowSum
  exact ⟨hPPT, fun n P => hsound _ (idFamily_holds n).2 P, time, C, D, C_tot, D_tot, hcomp,
    fun a h msg => (hmsg a h msg).1, fun n => hcomp1 _ (idFamily_holds n).1,
    fun n out hout => (htot _ out hout).2⟩

-- Genuine `∑ k, c * (time + 1)` total TM runtime bound derived directly from `C_tot, D_tot`.
example :
    ∃ (time : MatrixPower.Instance ℕ × (Interaction.History × List Bool) → ℕ)
      (c C_tot D_tot : ℕ),
      ComputableInTimeAndSpace
        (fun x : MatrixPower.Instance ℕ × (Interaction.History × List Bool) =>
          honestReply idFamily x.1 x.2.1 x.2.2)
        (Interaction.encReplyInput (MatrixPower.encInstance ℕ encUnary)) encBits
        (fun x => c * (time x + 1)) (fun x => c * (time x + 1)) ∧
      ∀ n (out : Bool × Interaction.History),
        out ∈ ((honestProver idFamily ⟨n, [false], [false]⟩).run
          (wordVerifier idFamily ⟨n, [false], [false]⟩) []).support →
        (∑ k : Fin out.2.length, c * (time (⟨n, [false], [false]⟩, out.2.take k.val,
            (out.2[k.val]).1) + 1)) ≤
          c * (C_tot * 2 ^ (D_tot * idFamily.dim n) *
            ((MatrixPower.encInstance ℕ encUnary ⟨n, [false], [false]⟩).length + 1) ^ D_tot) := by
  obtain ⟨_, _, time, _, _, C_tot, D_tot, ⟨c, hTS, _⟩, _, htot, _⟩ :=
    exists_doublyEfficient_wordVerifier idFamily idFamily_isPolyTime idFamily_rowSum
  refine ⟨time, c, C_tot, D_tot, hTS, fun n out hout => ?_⟩
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left c (htot ⟨n, [false], [false]⟩ out hout).2

end MatrixPowerWitness

/-! ### 5. Core GKR honest prover witnesses -/

section CoreProverWitnesses

#guard evalLayerTable gates wiring () 7 [3, 5] 0 == [3, 5]
#guard evalLayerTable gates wiring () 7 [3, 5] 1 == [6, 4]

run_cmd do
  let cs := sumcheckRoundCoeffs gates wiring () 0 7 [3, 5] [2] []
  let target := evalTableMLEMod 7 1 [6, 4] [2]
  let g0 := cs.getD 0 0
  let g1 := (cs.getD 0 0 + cs.getD 1 0 + cs.getD 2 0) % 7
  unless cs.length == 3 && cs.all (· < 7) && (g0 + g1) % 7 == target do
    throwError "unexpected sumcheck round 0 polynomial: {cs}, target {target}"
  let ls := linePolyCoeffs 7 1 [3, 5] [2] [4]
  let at0 := evalTableMLEMod 7 1 [3, 5] [2]
  let at1 := evalTableMLEMod 7 1 [3, 5] [4]
  unless ls.length == 2 && ls.all (· < 7) &&
      ls.getD 0 0 == at0 && (ls.getD 0 0 + ls.getD 1 0) % 7 == at1 do
    throwError "unexpected line restriction polynomial: {ls}, endpoints ({at0}, {at1})"
  let inst : Instance Unit := ⟨(), 7, [3, 5], [6, 4]⟩
  let reply := coreHistoryReply gates wiring inst [(encNatList [2], [])] []
  let expected := encodeResidues 7 cs
  unless reply == expected do
    throwError "unexpected coreHistoryReply: {reply} vs {expected}"

example :
    ∃ (time : Instance ℕ × (Interaction.History × List Bool) → ℕ) (P P_tot : ℕ → ℕ),
      PolynomiallyBounded P ∧ Monotone P ∧
      PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply depthCircuit depthWiring inst h msg)
        (Interaction.encReplyInput (encInstance ℕ encNat)) encBits time time ∧
      (∀ (inst : Instance ℕ) (h : Interaction.History) (msg : List Bool),
        time (inst, h, msg) ≤ P (2 * depthSize inst.index +
          (Interaction.encReplyInput (encInstance ℕ encNat) (inst, h, msg)).length) ∧
        (coreHistoryReply depthCircuit depthWiring inst h msg).length ≤
          (depthSize inst.index + 3) * elemWidth inst.modulus) ∧
      (∀ (check : LineEquation ℕ → Bool) (suffix : List Bool),
        let w := true :: suffix
        let inst := Instance.ofBooleanWord (depthPrime w.length) w
        ∀ (out : Bool × Interaction.History),
          out ∈ ((coreHistoryProver depthCircuit depthWiring inst).run
            (verifierWithLineCheck depthCircuit (fun q => pure (check q)) inst) []).support →
          out.2.length ≤ 1 + depthSize w.length * (4 * depthSize w.length + 2) ∧
          (∑ k : Fin out.2.length, time (inst, out.2.take k.val, (out.2[k.val]).1)) ≤
            P_tot (2 * depthSize w.length + (encInstance ℕ encNat inst).length)) ∧
      (∀ (check : LineEquation ℕ → Bool),
        (∀ q : LineEquation ℕ, q.Correct depthCircuit → check q = true) →
        ∀ suffix : List Bool,
          let w := true :: suffix
          let inst := Instance.ofBooleanWord (depthPrime w.length) w
          acceptProb (verifierWithLineCheck depthCircuit (fun q => pure (check q)) inst)
            (coreHistoryProver depthCircuit depthWiring inst) = 1) := by
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun n => (depthCircuit n).depth) encNat encNat :=
    binary_add' id' (const 1)
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (depthCircuit q.1).width q.2)
      (encProd encNat encNat) encUnary :=
    ite_decide (decide_eq' (snd _ _) (const 0)) (binary_size.comp (fst _ _)) (const 0)
  obtain ⟨time, P, P_tot, hP, hmP, hPt, hmPt, hcomp, hbound, htot, hacc⟩ :=
    exists_polyTimeCoreProver_of_paddedWiring depthCircuit hd hw
      depthWiring_space.computableInPolyTime depthWiring_correct
  have hdepthS (n : ℕ) :
      n ≤ depthSize n ∧ (depthCircuit n).depth ≤ depthSize n ∧
      ∀ i ≤ (depthCircuit n).depth, 2 ^ (depthCircuit n).width i ≤ depthSize n := by
    have hpow := Nat.zero_le (2 ^ n.size)
    refine ⟨by dsimp [depthSize]; omega, by dsimp [depthCircuit, depthSize]; omega, fun i _ => ?_⟩
    dsimp only [depthCircuit, depthSize]
    split_ifs <;> omega
  refine ⟨time, P, P_tot, hP, hmP, hPt, hmPt, hcomp, fun inst h msg => ?_,
    fun check suffix out hout => ?_, fun check hcheck suffix => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hdepthS inst.index
    exact hbound inst h msg (depthSize inst.index) h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := hdepthS (true :: suffix).length
    exact htot check _ (depthSize (true :: suffix).length) h1 h2 h3 out hout
  · have hmin : minModulus (depthCircuit (true :: suffix).length) ≤
        depthPrime (true :: suffix).length := by
      have hbudget : minModulus (depthCircuit (true :: suffix).length) =
          3 * (1 + 5 * (true :: suffix).length.size) := by
        simp [minModulus, layerCost, depthCircuit, List.range_succ_eq_map, Function.comp_def]
      rw [hbudget]
      have h := (depthPrime_range (true :: suffix).length).2.1
      have hs : (true :: suffix).length.size ≤ (true :: suffix).length :=
        Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    exact hacc check hcheck _ (depthPrime_range _).1 hmin (true_first_correct _ suffix)

example :
    ∃ (wiring : WiringQuery Unit → Bool)
      (time : Instance Unit × (Interaction.History × List Bool) → ℕ) (P P_tot : ℕ → ℕ),
      PolynomiallyBounded P ∧ Monotone P ∧
      PolynomiallyBounded P_tot ∧ Monotone P_tot ∧
      ComputableInOWithOutput
        (fun ⟨inst, h, msg⟩ => coreHistoryReply (fun _ => mixedCircuit) wiring inst h msg)
        (Interaction.encReplyInput (encInstance Unit encUnitIdx)) encBits time time ∧
      (∀ (check : LineEquation Unit → Bool),
        ∀ (out : Bool × Interaction.History),
          out ∈ ((coreHistoryProver (fun _ => mixedCircuit) wiring mixedGoodInst).run
            (verifierWithLineCheck (fun _ => mixedCircuit) (fun q => pure (check q))
              mixedGoodInst) []).support →
          out.2.length ≤ 1 + mixedCircuit.depth * (4 * mixedCircuit.sizeBound + 2) ∧
          (∑ k : Fin out.2.length, time (mixedGoodInst, out.2.take k.val, (out.2[k.val]).1)) ≤
            P_tot (mixedCircuit.sizeBound +
              (encInstance Unit encUnitIdx mixedGoodInst).length)) ∧
      (∀ (check : LineEquation Unit → Bool),
        (∀ q : LineEquation Unit, q.Correct (fun _ => mixedCircuit) → check q = true) →
        acceptProb (verifierWithLineCheck (fun _ => mixedCircuit) (fun q => pure (check q))
            mixedGoodInst)
          (coreHistoryProver (fun _ => mixedCircuit) wiring mixedGoodInst) = 1) := by
  obtain ⟨w, hw, hcorr⟩ := isLogSpaceUniform_mixedCircuit.wiring
  obtain ⟨time, P, P_tot, hP, hmP, hPt, hmPt, hcomp, _, htot, hacc⟩ :=
    exists_polyTimeCoreProver_of_isLogSpaceUniform isLogSpaceUniform_mixedCircuit
      hw.computableInPolyTime hcorr
  exact ⟨w, time, P, P_tot, hP, hmP, hPt, hmPt, hcomp,
    fun check out hout => htot check mixedGoodInst out hout,
    fun check hcheck => hacc check hcheck mixedGoodInst (by unfold mixedGoodInst; norm_num)
      (by decide) mixedGoodInst_correct⟩

end CoreProverWitnesses

/-! ### 6. Doubly-efficient interactive proofs for `DSPACE(s)` (after GKR §4.1–§4.2) -/

section DSPACEWitness

private theorem headTrue_mem_DSPACE :
    {w : List Bool | w.headD false = true} ∈ DSPACE encBits Nat.size := by
  classical
  obtain ⟨t, c, ht⟩ := ComputableInLogSpace.bitsHeadD false
  refine mem_DSPACE_iff.mpr ⟨c, c, t, ?_⟩
  have hdec : DecidableInTimeAndSpace {w : List Bool | w.headD false = true} encBits t
      (fun w => c * (Nat.log2 (encBits w).length + 1)) := by
    have heq : (fun w : List Bool => w.headD false) =
        Turing.MultiTapeTM.indicator {w : List Bool | w.headD false = true} := by
      funext w
      cases w with
      | nil => simp [Turing.MultiTapeTM.indicator]
      | cons b _ => cases b <;> simp [Turing.MultiTapeTM.indicator]
    unfold DecidableInTimeAndSpace
    rwa [← heq]
  exact hdec.mono (fun _ => le_rfl) fun w => by
    have hlog := Nat.log2_le_size (encBits w).length
    nlinarith

/-- Concrete non-vacuity witness for `exists_doublyEfficient_of_mem_DSPACE` and
`exists_doublyEfficient_of_mem_DSPACE_polyTime` on `{w | w.headD false = true} ∈ DSPACE Nat.size`,
checking both accepting (`[true]`) and rejecting (`[false]`, `[]`) inputs. -/
example :
    (∃ (V : List Bool → FunctionOracleComp Unit Bool)
        (answer : List Bool → List Bool → List Bool)
        (limit : List Bool → ℕ)
        (tV : List Bool → ℕ) (CV DV DL C_comm C D C_tot D_tot : ℕ),
      ComputesOracleInTimeOn encBits encBool tV V ∧
      (∀ w, tV w ≤ CV * (w.length + w.length.size + 1) ^ DV) ∧
      (∀ w, (V w).IsQueryBounded (C_comm * (w.length.size + Nat.log2 (w.length + 2) + 1) ^ 2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤
        C_comm * (w.length.size + Nat.log2 (w.length + 2) + 1) ^ 3 *
          (Nat.log2 (w.length.size + Nat.log2 (w.length + 2) + 2) + 1)) ∧
      ComputableInOWithOutput limit encBits encUnary
        (fun w => (w.length + w.length.size + 1) ^ DL)
        (fun w => (w.length + w.length.size + 1) ^ DL) ∧
      (∀ w, limit w ≤ C_comm * (w.length.size + Nat.log2 (w.length + 2) + 1) *
        (Nat.log2 (w.length.size + Nat.log2 (w.length + 2) + 2) + 1)) ∧
      (∀ w msg, (answer w msg).length ≤ limit w) ∧
      (∀ (w : List Bool) (res : Bool) (u : Unit)
        (tr : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)),
        (res, u, tr) ∈ (ProbOracleComp.runWith
          (OracleComp.withTranscript (Prover.stateless fun q => answer w q.2).respond)
          (V w) ((), [])).support →
        tr.length ≤ C_comm * (w.length.size + Nat.log2 (w.length + 2) + 1) ^ 2 ∧
        (∀ msg rep, ⟨((), msg), rep⟩ ∈ tr →
          msg.length ≤ C_comm * (w.length.size + Nat.log2 (w.length + 2) + 1) ^ 3 *
            (Nat.log2 (w.length.size + Nat.log2 (w.length + 2) + 2) + 1) ∧
          rep.length ≤ limit w) ∧
        (tr.map fun ⟨⟨_, msg⟩, rep⟩ => msg.length + rep.length).sum ≤
          C_comm * (w.length.size + Nat.log2 (w.length + 2) + 1) ^ 5 *
            (Nat.log2 (w.length.size + Nat.log2 (w.length + 2) + 2) + 1)) ∧
      ComputableInOWithOutput (fun p : List Bool × List Bool => answer p.1 p.2)
        (encProd encBits encBits) encBits
        (fun p => C * 2 ^ (D * p.1.length.size) * ((encProd encBits encBits p).length + 1) ^ D)
        (fun p => C * 2 ^ (D * p.1.length.size) * ((encProd encBits encBits p).length + 1) ^ D) ∧
      (∀ w msg, msg.length ≤ tV w →
        tV w * (C * 2 ^ (D * w.length.size) *
            ((encProd encBits encBits (w, msg)).length + 1) ^ D + 1) ≤
          C_tot * 2 ^ (D_tot * (w.length.size + Nat.log2 (w.length + 2)))) ∧
      acceptProb (V [true]) (Prover.stateless fun q => answer [true] q.2) = 1 ∧
      (∀ P : Prover Unit, acceptProb (V [false]) P ≤ 1 / 3) ∧
      (∀ P : Prover Unit, acceptProb (V []) P ≤ 1 / 3)) ∧
    (∃ (V : List Bool → FunctionOracleComp Unit Bool)
        (answer : List Bool → List Bool → List Bool)
        (limit : List Bool → ℕ),
      IsOraclePPTOn encBits encBool V ∧
      ComputableInPolyTime limit encBits encUnary ∧
      (∀ w msg, (answer w msg).length ≤ limit w) ∧
      (∃ C_comm : ℕ,
        (∀ w, (V w).IsQueryBounded
          (C_comm * (w.length + 2) * (w.length.size + Nat.log2 (w.length + 2) + 1) ^ 2)) ∧
        (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤
          C_comm * (w.length.size + Nat.log2 (w.length + 2) + 1) ^ 3 *
            (Nat.log2 (w.length.size + Nat.log2 (w.length + 2) + 2) + 1)) ∧
        (∀ w, limit w ≤ C_comm * (w.length.size + Nat.log2 (w.length + 2) + 1) *
          (Nat.log2 (w.length.size + Nat.log2 (w.length + 2) + 2) + 1))) ∧
      (∃ D : ℕ, ComputableInOWithOutput (fun p : List Bool × List Bool => answer p.1 p.2)
        (encProd encBits encBits) encBits
        (fun p => 2 ^ (D * p.1.length.size) * ((encProd encBits encBits p).length + 1) ^ D)
        (fun p => 2 ^ (D * p.1.length.size) * ((encProd encBits encBits p).length + 1) ^ D)) ∧
      acceptProb (V [true]) (Prover.stateless fun q => answer [true] q.2) = 1 ∧
      (∀ P : Prover Unit, acceptProb (V [false]) P ≤ (1 / 3 : ℝ≥0∞) ^ 3) ∧
      (∀ P : Prover Unit, acceptProb (V []) P ≤ (1 / 3 : ℝ≥0∞) ^ 2)) := by
  have hs_pt : ComputableInPolyTime Nat.size encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp ComputableInPolyTime.unary_to_binary
  have hr_pt : ComputableInPolyTime (fun w : List Bool => w.length + 2) encBits encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits (ComputableInPolyTime.const 2)
  have hs_bigO : ∃ d, ComputableInO Nat.size encUnary encUnary
      (fun n => (n + n.size + 1) ^ d) (fun n => (n + n.size + 1) ^ d) := by
    obtain ⟨d, hO⟩ := hs_pt.exists_computableInO_pow
    have hstep (n : ℕ) : ((encUnary n).length + 1) ^ d ≤ 1 * ((n + n.size + 1) ^ d + 1) := by
      have hp := Nat.pow_le_pow_left (by simp : (encUnary n).length + 1 ≤ n + n.size + 1) d
      omega
    exact ⟨d, (hO.mono 1 hstep hstep).computableInO⟩
  obtain ⟨V1, ans1, lim1, tV1, CV1, DV1, DL1, Cc1, C1, D1, Ctot1, Dtot1,
      htV1, htV1_le, hqb1, hqs1, hlim1O, hlim1B, hlim1, htr1, hans1, htot1, hcomp1, hsound1⟩ :=
    exists_doublyEfficient_of_mem_DSPACE headTrue_mem_DSPACE hs_bigO
  obtain ⟨V2, ans2, lim2, hPPT2, hlim2_pt, hlim2, ⟨Cc2, hqb2, hqs2, hlim2B, _⟩, hans2,
      hcomp2, hsound2⟩ :=
    exists_doublyEfficient_of_mem_DSPACE_polyTime headTrue_mem_DSPACE hs_pt hr_pt
  refine ⟨⟨V1, ans1, lim1, tV1, CV1, DV1, DL1, Cc1, C1, D1, Ctot1, Dtot1,
      htV1, htV1_le, hqb1, hqs1, hlim1O, hlim1B, hlim1, htr1, hans1, htot1, hcomp1 [true] rfl,
      hsound1 [false] (by simp), hsound1 [] (by simp)⟩,
    ⟨V2, ans2, lim2, hPPT2, hlim2_pt, hlim2, ⟨Cc2, hqb2, hqs2, hlim2B⟩, hans2, hcomp2 [true] rfl,
      by simpa using hsound2 [false] (by simp), by simpa using hsound2 [] (by simp)⟩⟩

/-- Integration witness combining `WiringSpace`
(`exists_computableInSpace_lineEquation_of_unaryWiring` and
`computableInPolyTime_lineSpaceBound_unary`) with
`exists_stateless_doublyEfficient_of_computableInSpace_polyTime` at the
`exists_statelessLineVerifier` amplification schedule `5 + ((parCircuit q.index).depth).size`. -/
example :
    ∃ (V : LineEquation ℕ → FunctionOracleComp Unit Bool)
        (answer : LineEquation ℕ → List Bool → List Bool)
        (limit : LineEquation ℕ → ℕ),
      IsOraclePPTOn (encLineEquation ℕ encNat) encBool V ∧
      ComputableInPolyTime limit (encLineEquation ℕ encNat) encUnary ∧
      (∀ q msg, (answer q msg).length ≤ limit q) ∧
      (∃ C_comm : ℕ,
        (∀ q, (V q).IsQueryBounded (C_comm * (5 + ((parCircuit q.index).depth).size) *
          (lineSpaceBound encNat parCircuit q +
            Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 1) ^ 2)) ∧
        (∀ q, (V q).QueriesSatisfy fun req => req.2.length ≤
          C_comm * (lineSpaceBound encNat parCircuit q +
            Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 1) ^ 3 *
            (Nat.log2 (lineSpaceBound encNat parCircuit q +
              Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 2) + 1)) ∧
        (∀ q, limit q ≤ C_comm * (lineSpaceBound encNat parCircuit q +
            Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 1) *
          (Nat.log2 (lineSpaceBound encNat parCircuit q +
            Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 2) + 1)) ∧
        ∀ (q : LineEquation ℕ) (res : Bool) (u : Unit)
          (tr : OracleComp.Transcript (fun _ : Unit × List Bool => List Bool)),
          (res, u, tr) ∈ (ProbOracleComp.runWith
            (OracleComp.withTranscript (Prover.stateless fun r => answer q r.2).respond)
            (V q) ((), [])).support →
          tr.length ≤ C_comm * (5 + ((parCircuit q.index).depth).size) *
            (lineSpaceBound encNat parCircuit q +
              Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 1) ^ 2 ∧
          (∀ msg rep, ⟨((), msg), rep⟩ ∈ tr →
            msg.length ≤ C_comm * (lineSpaceBound encNat parCircuit q +
                Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 1) ^ 3 *
              (Nat.log2 (lineSpaceBound encNat parCircuit q +
                Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 2) + 1) ∧
            rep.length ≤ limit q) ∧
          (tr.map fun ⟨⟨_, msg⟩, rep⟩ => msg.length + rep.length).sum ≤
            C_comm * (5 + ((parCircuit q.index).depth).size) *
              (lineSpaceBound encNat parCircuit q +
                Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 1) ^ 5 *
              (Nat.log2 (lineSpaceBound encNat parCircuit q +
                Nat.log2 ((encLineEquation ℕ encNat q).length + 2) + 2) + 1)) ∧
      (∃ D : ℕ, ComputableInOWithOutput (fun p : LineEquation ℕ × List Bool => answer p.1 p.2)
        (encProd (encLineEquation ℕ encNat) encBits) encBits
        (fun p => 2 ^ (D * lineSpaceBound encNat parCircuit p.1) *
          ((encProd (encLineEquation ℕ encNat) encBits p).length + 1) ^ D)
        (fun p => 2 ^ (D * lineSpaceBound encNat parCircuit p.1) *
          ((encProd (encLineEquation ℕ encNat) encBits p).length + 1) ^ D)) ∧
      acceptProb (V ⟨2, 1, 7, [2], [3], [4], 4, 5, 6⟩)
        (Prover.stateless fun q => answer ⟨2, 1, 7, [2], [3], [4], 4, 5, 6⟩ q.2) = 1 ∧
      ∀ P : Prover Unit,
        acceptProb (V ⟨2, 1, 7, [2], [3], [4], 3, 5, 6⟩) P ≤ (1 / 3 : ℝ≥0∞) ^ 7 := by
  have hdepthS : ComputableInSpaceWithOutput (fun n => (parCircuit n).depth) encNat encNat
      fun n => n.size + ((parCircuit n).depth).size :=
    succ_depth_inSpace.mono_le fun _ => le_rfl
  have hwidthS : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => (parCircuit p.1).width p.2)
      (encProd encNat encNat) encNat
      fun p => p.1.size + p.2.size + (parCircuit p.1).width p.2 :=
    (ComputableInSpaceWithOutput.constZero (encIn := encProd encNat encNat)
      (encB := encNat) 1).mono_le
      fun _ => Nat.zero_le _
  obtain ⟨dec, hspace, hiff⟩ := exists_computableInSpace_lineEquation_of_unaryWiring
    hdepthS hwidthS parWiring_logSpace parWiring_eq
  have hdepthP : ComputableInPolyTime (fun n => (parCircuit n).depth) encNat encNat :=
    ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hsP : ComputableInPolyTime (lineSpaceBound encNat parCircuit)
      (encLineEquation ℕ encNat) encUnary :=
    computableInPolyTime_lineSpaceBound_unary hdepthP (ComputableInPolyTime.const 1)
  have hrP : ComputableInPolyTime
      (fun q : LineEquation ℕ => 5 + ((parCircuit q.index).depth).size)
      (encLineEquation ℕ encNat) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 5)
      (ComputableInPolyTime.binary_size.comp
        (hdepthP.comp (encLineEquation_index_polyTime ℕ encNat ComputableInPolyTime.id')))
  obtain ⟨V, answer, limit, hPPT, hlimP, hlim, hcomm, hans, hcomp, hsound⟩ :=
    exists_stateless_doublyEfficient_of_computableInSpace_polyTime
      (A := {q : LineEquation ℕ | q.Correct parCircuit})
      ⟨dec, hspace, fun q => (hiff q).symm⟩ hsP hrP
  refine ⟨V, answer, limit, hPPT, hlimP, hlim, hcomm, hans,
    hcomp _ ((parLine_correct_iff 2 1 (by omega) 4 5 6).mpr (by decide)),
    fun P => ?_⟩
  have hbad : ¬ (⟨2, 1, 7, [2], [3], [4], 3, 5, 6⟩ : LineEquation ℕ).Correct parCircuit :=
    fun h => absurd ((parLine_correct_iff 2 1 (by omega) 3 5 6).mp h) (by decide)
  have h7 : 5 + ((parCircuit 2).depth).size = 7 := by decide
  simpa only [h7] using hsound _ hbad P

end DSPACEWitness

/-! ### 7. Doubly-efficient GKR with internal AKS-verified prime selection -/

section DoublyEfficientWitnesses

private def deCircuit (n : ℕ) : LayeredCircuit where
  depth := n + 1
  width i := if i = 0 then 1 else 0
  gate _ _ := .mul
  left _ _ _ := false
  right _ _ _ := false

private theorem deWiring_correct (n : ℕ) (g : Gate) (i : ℕ) (_ : i < (deCircuit n).depth)
    (a : Fin ((deCircuit n).width (i + 1)) → Bool)
    (b c : Fin ((deCircuit n).width i) → Bool) :
    depthWiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
      (deCircuit n).isWiring g i a b c := by
  have bits {k : ℕ} (f : Fin k → Bool) :
      (List.ofFn f).all (!·) = decide ((fun _ => false) = f) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun h => funext fun j => ?_, fun h v hv => ?_⟩
    · have ha := h (f j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
      cases hb : f j <;> simp_all
    · subst h
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hv
      rfl
  apply Bool.eq_iff_iff.mpr
  simp only [depthWiring, LayeredCircuit.isWiring, Bool.and_eq_true, decide_eq_true_eq]
  rw [bits b, bits c]
  simp only [decide_eq_true_eq]
  rfl

private def decideDeLine (q : LineEquation ℕ) : Bool :=
  decide (q.layer < q.index + 1) && decide (0 < q.modulus) &&
    decide (q.claim % q.modulus =
      ((if q.layer = 0 then
          ((1 + q.modulus - q.left.headD 0 % q.modulus) *
            (1 + q.modulus - q.right.headD 0 % q.modulus)) % q.modulus
        else 1) * (q.atZero * q.atOne)) % q.modulus)

private theorem decideDeLine_eq_true_iff (q : LineEquation ℕ) :
    decideDeLine q = true ↔ q.Correct deCircuit := by
  simp only [decideDeLine, LineEquation.Correct, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    LayeredCircuit.combine]
  by_cases hp : 0 < q.modulus
  · refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    have hadd : MvPolynomial.eval (Sum.elim (vecOfList q.modulus ((deCircuit q.index).width
        (q.layer + 1)) q.point) (Sum.elim (vecOfList q.modulus ((deCircuit q.index).width q.layer)
        q.left) (vecOfList q.modulus ((deCircuit q.index).width q.layer) q.right)))
        (multilinearExtension ((deCircuit q.index).addPred (R := ZMod q.modulus) q.layer)) = 0 := by
      rw [LayeredCircuit.addPred, (deCircuit q.index).eval_multilinearExtension_wiringPred]
      simp [deCircuit]
    have hmul : MvPolynomial.eval (Sum.elim (vecOfList q.modulus ((deCircuit q.index).width
        (q.layer + 1)) q.point) (Sum.elim (vecOfList q.modulus ((deCircuit q.index).width q.layer)
        q.left) (vecOfList q.modulus ((deCircuit q.index).width q.layer) q.right)))
        (multilinearExtension ((deCircuit q.index).multPred (R := ZMod q.modulus) q.layer)) =
        if q.layer = 0 then
          (1 - (q.left.headD 0 : ZMod q.modulus)) * (1 - (q.right.headD 0 : ZMod q.modulus))
        else 1 := by
      rw [LayeredCircuit.multPred, (deCircuit q.index).eval_multilinearExtension_wiringPred]
      simp_rw [eval_indicatorPoly_apply]
      rw [Fintype.sum_eq_single
        ((fun _ => false) : Fin ((deCircuit q.index).width (q.layer + 1)) → Bool) fun f hf =>
        absurd (funext fun j => Fin.elim0 j) hf]
      rcases q with ⟨idx, lay, mod, pt, l, r, cl, z, o⟩
      cases lay with
      | zero =>
        simp only [deCircuit, vecOfList, ite_true, ite_false, Bool.false_eq_true, Fin.val_eq_zero]
        change ((∏ _ : Fin 0, _) * ∏ _ : Fin 1, (1 - (l.getD 0 0 : ZMod mod))) *
          ∏ _ : Fin 1, (1 - (r.getD 0 0 : ZMod mod)) = _
        cases l <;> cases r <;> simp
      | succ k =>
        simp only [deCircuit, vecOfList, ite_true, ite_false, Bool.false_eq_true,
          Nat.add_eq_zero_iff, one_ne_zero, and_false]
        change ((∏ _ : Fin 0, _) * ∏ _ : Fin 0, _) * ∏ _ : Fin 0, _ = 1
        simp
    have hsub (x : ℕ) : ((1 + q.modulus - x % q.modulus : ℕ) : ZMod q.modulus) =
        1 - (x : ZMod q.modulus) := by
      have hle : x % q.modulus ≤ 1 + q.modulus := (Nat.mod_lt x hp).le.trans (Nat.le_add_left _ _)
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, add_zero,
        ZMod.natCast_mod]
    rw [hadd, hmul, zero_mul, zero_add, ← ZMod.natCast_eq_natCast_iff']
    split_ifs with h0
    · simp only [Nat.cast_mul, ZMod.natCast_mod, hsub]
    · simp only [Nat.cast_mul, Nat.cast_one]
  · simp [hp]

private theorem decideDeLine_polyTime :
    ComputableInPolyTime decideDeLine (encLineEquation ℕ encNat) encBool := by
  open ComputableInPolyTime in
  have hidx := encLineEquation_index_polyTime ℕ encNat id'
  have hlay := encLineEquation_layer_polyTime ℕ encNat id'
  have hmod := encLineEquation_modulus_polyTime ℕ encNat id'
  have hL := (headD (encA := encNat) (encL := encNatList) 0).comp
    (encLineEquation_left_polyTime ℕ encNat id')
  have hR := (headD (encA := encNat) (encL := encNatList) 0).comp
    (encLineEquation_right_polyTime ℕ encNat id')
  have hcl := encLineEquation_claim_polyTime ℕ encNat id'
  have hz := encLineEquation_atZero_polyTime ℕ encNat id'
  have ho := encLineEquation_atOne_polyTime ℕ encNat id'
  have h1p := binary_add' (const 1) hmod
  have hfL := binary_sub' h1p (binary_mod' hL hmod)
  have hfR := binary_sub' h1p (binary_mod' hR hmod)
  have hfac := ite_decide (decide_eq' hlay (const 0)) (binary_mod' (binary_mul' hfL hfR) hmod)
    (const 1)
  have hrhs := binary_mod' (binary_mul' hfac (binary_mul' hz ho)) hmod
  have h1 := binary_lt' hlay (binary_add' hidx (const 1))
  have h2 := binary_lt' (const 0) hmod
  have h3 := decide_eq' (binary_mod' hcl hmod) hrhs
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)

private noncomputable def deLineProver : DelegatedLineProver deCircuit (fun n => n + 2) where
  verifier q := pure (decideDeLine q)
  limit _ := 0
  answer _ _ := []
  verifier_ppt := by
    have _ := decideDeLine_polyTime
    realize_ppt
  limit_polyTime := ComputableInPolyTime.const 0
  answer_length_le _ _ := le_rfl
  complete q hq := by
    simp [acceptProb, Complexity.Prover.run_pure, (decideDeLine_eq_true_iff q).mpr hq]
  sound q hq P := by
    have hf : decideDeLine q = false :=
      Bool.eq_false_iff.mpr fun h => hq ((decideDeLine_eq_true_iff q).mp h)
    simp [acceptProb, Complexity.Prover.run_pure, hf]
  answer_time := by
    refine ⟨id, PolynomiallyBounded.id, fun _ _ h => h,
      (ComputableInOWithOutput.const []).mono_le (fun _ => ?_) (fun _ => ?_)⟩ <;>
      exact Nat.le_add_left _ _

private theorem deCircuit_correct_iff (p : ℕ) (xs : List ℕ) (n : ℕ) :
    (⟨n, p, xs, [1]⟩ : Instance ℕ).CorrectOutputFor deCircuit ↔
      ((xs.headD 0 : ZMod p) ^ (2 ^ (n + 1)) = 1) := by
  let x := tableFn p ((deCircuit n).width 0) xs
  have hval (k : ℕ) : (deCircuit n).value x k (fun _ => false) =
      (xs.headD 0 : ZMod p) ^ (2 ^ k) := by
    induction k with
    | zero =>
      cases xs <;> simp [x, LayeredCircuit.value, tableFn, List.ofFn_const,
        BitString.binaryValue_replicate_false]
    | succ k ih =>
      change (deCircuit n).value x k (fun _ => false) *
        (deCircuit n).value x k (fun _ => false) = _
      rw [ih, ← pow_add, ← two_mul, pow_succ']
  rw [Instance.CorrectOutputFor, funext_iff]
  constructor
  · intro h
    have h0 := h (fun _ => false)
    rw [LayeredCircuit.output] at h0
    change tableFn p 0 [1] (fun _ => false) = (deCircuit n).value x (n + 1) (fun _ => false) at h0
    rw [hval] at h0
    simpa [tableFn, List.ofFn_const, binaryValue] using h0.symm
  · intro h a
    have ha : a = fun _ => false := funext fun j => Fin.elim0 j
    rw [ha, LayeredCircuit.output]
    change tableFn p 0 [1] (fun _ => false) = (deCircuit n).value x (n + 1) (fun _ => false)
    rw [hval]
    simpa [tableFn, List.ofFn_const, binaryValue] using h.symm

-- Self-contained doubly-efficient GKR on Boolean words (empty prefix): completeness on
-- `true :: suffix`, soundness `≤ 1 / 3` on `false :: suffix`, verifier time
-- `(n + depth + 1) * polylog S`, `(depth + 1) * polylog S` round and
-- total two-way communication bounds (with no factor linear in `w.length`), and deterministic
-- prover per-round and total time `poly(S)`.
example :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ) (P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      PolynomiallyBounded Q ∧ PolynomiallyBounded P_tot ∧
      (∀ w, vTime w ≤ (w.length + (deCircuit w.length).depth + 1) * Q (w.length + 2).log2) ∧
      (∀ w, (V w).IsQueryBounded (((deCircuit w.length).depth + 1) * Q (w.length + 2).log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q (w.length + 2).log2) ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ ((deCircuit w.length).depth + 1) * Q (w.length + 2).log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q (w.length + 2).log2 ∧ e.2.length ≤ Q (w.length + 2).log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          ((deCircuit w.length).depth + 1) * Q (w.length + 2).log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot (w.length + 2)) ∧
      (∀ suffix : List Bool,
        acceptProb (V (true :: suffix))
          (Complexity.Prover.ofHistoryFun (reply (true :: suffix))) = 1) ∧
      (∀ (suffix : List Bool) (P : Complexity.Prover Unit),
        acceptProb (V (false :: suffix)) P ≤ 1 / 3) := by
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun n => (deCircuit n).depth) encNat encNat :=
    binary_add' id' (const 1)
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (deCircuit q.1).width q.2)
      (encProd encNat encNat) encUnary :=
    ite_decide (decide_eq' (snd _ _) (const 0)) (const 1) (const 0)
  obtain ⟨vTime, Q, pTime, _, P_tot, hV, hQ, hvTime, hqb, hms, _, _, hPtot, hPcomp, _, htot,
      hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_paddedWiring deCircuit hd hw (by intros; simp [deCircuit])
      depthWiring_space.computableInPolyTime deWiring_correct (const ([] : List ℕ)) (fun n => n + 2)
      (fun n => by omega) (fun n => by simp [deCircuit])
      (fun n i _ => by dsimp only [deCircuit]; split_ifs <;> omega) deLineProver
  refine ⟨primeGKRVerifier deCircuit
      (LineEquation.withMessages encNat deLineProver.verifier deLineProver.limit) (fun _ => []),
    primeHistoryReply deCircuit depthWiring deLineProver (fun _ => []),
    vTime, Q, pTime, P_tot, hV, hQ, hPtot, hvTime, hqb, hms, hPcomp, htot,
    fun suffix => ?_, fun suffix P => ?_⟩
  · refine hcomp (true :: suffix) ((deCircuit_correct_iff _ _ _).mpr ?_)
    simp
  · refine hsound (false :: suffix) (fun p hp _ _ => ?_) P
    rw [deCircuit_correct_iff]
    have : Fact p.Prime := ⟨hp⟩
    simp [zero_pow (Nat.two_pow_pos _).ne']

-- Genuine `∑ k, c * (pTime + 1)` total TM runtime bound on a `≥ 1`-query supported execution,
-- derived directly from the returned `P_tot` and `ComputableInOWithOutput` constant `c`.
example :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_tot : ℕ → ℕ) (c : ℕ),
      ComputableInTimeAndSpace (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits
        (fun x => c * (pTime x + 1)) (fun x => c * (pTime x + 1)) ∧
      ∃ out ∈ ((Prover.ofHistoryFun (reply [true])).run (V [true]) []).support,
        1 ≤ out.2.length ∧
        (∑ k : Fin out.2.length, c * (pTime ([true], out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          c * P_tot 3 := by
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun n => (deCircuit n).depth) encNat encNat :=
    binary_add' id' (const 1)
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (deCircuit q.1).width q.2)
      (encProd encNat encNat) encUnary :=
    ite_decide (decide_eq' (snd _ _) (const 0)) (const 1) (const 0)
  obtain ⟨_, _, pTime, _, P_tot, _, _, _, _, _, _, _, _, ⟨c, hTS, _⟩, _, htot, _, _⟩ :=
    exists_doublyEfficientGKR_of_paddedWiring deCircuit hd hw (by intros; simp [deCircuit])
      depthWiring_space.computableInPolyTime deWiring_correct (const ([] : List ℕ)) (fun n => n + 2)
      (fun n => by omega) (fun n => by simp [deCircuit])
      (fun n i _ => by dsimp only [deCircuit]; split_ifs <;> omega) deLineProver
  let V := primeGKRVerifier deCircuit
    (LineEquation.withMessages encNat deLineProver.verifier deLineProver.limit) (fun _ => [])
  let reply := primeHistoryReply deCircuit depthWiring deLineProver (fun _ => [])
  obtain ⟨out, hout⟩ :=
    PMF.support_nonempty ((Prover.ofHistoryFun (reply [true])).run (V [true]) [])
  refine ⟨V, reply, pTime, P_tot, c, hTS, out, hout,
    one_le_length_support_run_primeGKRVerifier _ _ _ _ _ hout, ?_⟩
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left c (htot [true] out hout).2.2.2.2

-- Non-trivial `p`-dependent input prefixes (`[1, p - 1]` complete, `[0, 1, p - 1]` sound).
example :
    (∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool),
      ∀ w : List Bool, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
    (∃ (V : List Bool → FunctionOracleComp Unit Bool),
      ∀ (w : List Bool) (P : Complexity.Prover Unit), acceptProb (V w) P ≤ 1 / 3) := by
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun n => (deCircuit n).depth) encNat encNat :=
    binary_add' id' (const 1)
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (deCircuit q.1).width q.2)
      (encProd encNat encNat) encUnary :=
    ite_decide (decide_eq' (snd _ _) (const 0)) (const 1) (const 0)
  have hpref1 : ComputableInPolyTime (fun p : ℕ => [1, p - 1]) encNat encNatList := by
    have hsub := binary_sub' id' (const 1)
    have h1 := (cons encNat).comp (hsub.prod (const []))
    exact (cons encNat).comp ((const 1).prod h1)
  have hpref0 : ComputableInPolyTime (fun p : ℕ => [0, 1, p - 1]) encNat encNatList :=
    (cons encNat).comp ((const 0).prod hpref1)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcomp, _⟩ :=
    exists_doublyEfficientGKR_of_paddedWiring deCircuit hd hw (by intros; simp [deCircuit])
      depthWiring_space.computableInPolyTime deWiring_correct hpref1 (fun n => n + 2)
      (fun n => by omega) (fun n => by simp [deCircuit])
      (fun n i _ => by dsimp only [deCircuit]; split_ifs <;> omega) deLineProver
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsound⟩ :=
    exists_doublyEfficientGKR_of_paddedWiring deCircuit hd hw (by intros; simp [deCircuit])
      depthWiring_space.computableInPolyTime deWiring_correct hpref0 (fun n => n + 2)
      (fun n => by omega) (fun n => by simp [deCircuit])
      (fun n i _ => by dsimp only [deCircuit]; split_ifs <;> omega) deLineProver
  refine ⟨⟨_, _, fun w => hcomp w ((deCircuit_correct_iff _ _ _).mpr (by simp))⟩,
    ⟨_, fun w P => hsound w (fun p hp _ _ => ?_) P⟩⟩
  rw [deCircuit_correct_iff]
  have : Fact p.Prime := ⟨hp⟩
  simp [zero_pow (Nat.two_pow_pos _).ne']

end DoublyEfficientWitnesses

/-! ### 8. End-to-end log-space-uniform doubly-efficient GKR witnesses -/

section DoublyEfficientLogSpaceWitnesses

private theorem parCircuit_value_of_snd_zero (p n v : ℕ) (xs : List ℕ)
    (h0 : xs[0]?.getD 0 = v) (h1 : xs[1]?.getD 0 = 0) (k : ℕ) (a : Fin 1 → Bool) :
    (parCircuit n).value (tableFn p 1 xs) k a = if a 0 then 0 else (v : ZMod p) := by
  induction k generalizing a with
  | zero =>
    cases ha : a 0
    · simp [LayeredCircuit.value, tableFn, List.ofFn_succ, binaryValue, ha, h0]
    · simp [LayeredCircuit.value, tableFn, List.ofFn_succ, binaryValue, ha, h1]
  | succ k ih =>
    have hL := ih fun _ => true
    have hR := ih a
    simp only [LayeredCircuit.value, LayeredCircuit.step, parCircuit] at hL hR ⊢
    cases ha : a 0
    · simp [ha, hL, hR]
    · simp [ha, hR]

private theorem parCircuit_value_one_zero (p n : ℕ) (xs : List ℕ)
    (h0 : xs[0]?.getD 0 = 1) (h1 : xs[1]?.getD 0 = 0) :
    (⟨n, p, xs, [1]⟩ : Instance ℕ).CorrectOutputFor parCircuit := by
  change tableFn p 1 [1] = (parCircuit n).value (tableFn p 1 xs) (n + 1)
  funext a
  rw [parCircuit_value_of_snd_zero p n 1 xs h0 h1]
  cases ha : a 0 <;> simp [tableFn, List.ofFn_succ, binaryValue, ha]

private theorem parCircuit_zero_zero_not_correct {p n : ℕ} (hp : p.Prime) (xs : List ℕ)
    (h0 : xs[0]?.getD 0 = 0) (h1 : xs[1]?.getD 0 = 0) :
    ¬ (⟨n, p, xs, [1]⟩ : Instance ℕ).CorrectOutputFor parCircuit := by
  have : Fact p.Prime := ⟨hp⟩
  intro hcorr
  have hfalse : tableFn p 1 [1] (fun _ => false) =
      (parCircuit n).value (tableFn p 1 xs) (n + 1) (fun _ => false) :=
    congrFun hcorr (fun _ => false)
  have h10 := hfalse.trans (parCircuit_value_of_snd_zero p n 0 xs h0 h1 (n + 1) fun _ => false)
  simp [tableFn, List.ofFn_succ, binaryValue] at h10

/-- End-to-end witness for `exists_doublyEfficientGKR_of_paddedLogSpaceWiring` on the mixed
`add`/`mul` unbounded-depth family `parCircuit` (no hand-built `DelegatedLineProver`), checking
verifier time, round/message/communication bounds with no factor linear in `w.length`, per-round
and total prover time, completeness `1` on `[true]` and `true :: false :: suffix`, and soundness
`≤ 1 / 3` on `[]` and `false :: false :: suffix`. -/
example :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ) (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      PolynomiallyBounded Q ∧ PolynomiallyBounded P_prov ∧ PolynomiallyBounded P_tot ∧
      (∀ w, vTime w ≤ (w.length + (parCircuit w.length).depth + 1) * Q (w.length + 2).log2) ∧
      (∀ w, (V w).IsQueryBounded (((parCircuit w.length).depth + 1) * Q (w.length + 2).log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q (w.length + 2).log2) ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + 2 + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ ((parCircuit w.length).depth + 1) * Q (w.length + 2).log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q (w.length + 2).log2 ∧ e.2.length ≤ Q (w.length + 2).log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          ((parCircuit w.length).depth + 1) * Q (w.length + 2).log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot (w.length + 2)) ∧
      acceptProb (V [true]) (Prover.ofHistoryFun (reply [true])) = 1 ∧
      (∀ suffix : List Bool,
        acceptProb (V (true :: false :: suffix))
          (Prover.ofHistoryFun (reply (true :: false :: suffix))) = 1) ∧
      (∀ P : Prover Unit, acceptProb (V []) P ≤ 1 / 3) ∧
      (∀ (suffix : List Bool) (P : Prover Unit),
        acceptProb (V (false :: false :: suffix)) P ≤ 1 / 3) := by
  have hd : ComputableInPolyTime (fun n => (parCircuit n).depth) encNat encNat :=
    ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hwS : ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (parCircuit q.1).width q.2)
      (encProd encNat encNat) encNat
      fun q => q.1.size + q.2.size + (parCircuit q.1).width q.2 :=
    (ComputableInSpaceWithOutput.constZero (encIn := encProd encNat encNat)
      (encB := encNat) 1).mono_le
      fun _ => Nat.zero_le _
  obtain ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvT, hqb, hms, hPp, _, hPt, hPc, hpT,
      htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_paddedLogSpaceWiring parCircuit hd succ_depth_inSpace
      (ComputableInPolyTime.const 1) hwS (fun _ _ _ => rfl) parWiring_logSpace parWiring_eq
      (ComputableInPolyTime.const ([] : List ℕ)) (fun n => n + 2)
      (fun _ => by omega) (fun _ => by simp [parCircuit]) (fun _ _ _ => by simp [parCircuit])
  exact ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hPp, hPt, hvT, hqb, hms, hPc, hpT, htot,
    hcomp [true] (parCircuit_value_one_zero _ _ _ rfl rfl),
    fun s => hcomp (true :: false :: s) (parCircuit_value_one_zero _ _ _ rfl rfl),
    hsound [] fun p hp _ _ => parCircuit_zero_zero_not_correct hp _ rfl rfl,
    fun s => hsound (false :: false :: s) fun p hp _ _ =>
      parCircuit_zero_zero_not_correct hp _ rfl rfl⟩

private theorem depthCircuit_width_inSpace :
    ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (depthCircuit q.1).width q.2)
      (encProd encNat encNat) encNat
      fun q => q.1.size + q.2.size + (depthCircuit q.1).width q.2 := by
  have hlog : ComputableInLogSpace (fun q : ℕ × ℕ => if q.2 = 0 then q.1.size else 0)
      (encProd encNat encNat) encNat := by
    have hsz : ComputableInLogSpace (fun q : ℕ × ℕ => q.1.size)
        (encProd encNat encNat) encNat :=
      (ComputableInLogSpace.unaryToBinary
        (ComputableInLogSpace.bitsLength.comp'
          ((ComputableInLogSpace.fst encNat encNat).congr (encOut := encBits) fun _ => rfl))).congr
        fun q => congrArg encNat (length_encNat_eq_size q.1).symm
    exact ComputableInLogSpace.ite_decide
      (ComputableInLogSpace.equal (ComputableInLogSpace.snd encNat encNat) (.const 0))
      hsz (.const 0)
  obtain ⟨t, c, ht⟩ := hlog
  refine ⟨t, 2 * c + 1, ht.mono (fun _ => le_rfl) fun q => ?_, fun q => ?_⟩
  · have hlen : (encProd encNat encNat q).length.log2 ≤ 2 * q.1.size + q.2.size + 1 :=
      (Nat.log2_le_self _).trans (by
        simp only [length_encProd, length_encNat_eq_size]
        omega)
    have h1 : (encProd encNat encNat q).length.log2 + 1 ≤
        2 * (q.1.size + q.2.size + (depthCircuit q.1).width q.2 + 1) := by omega
    calc c * ((encProd encNat encNat q).length.log2 + 1)
        ≤ c * (2 * (q.1.size + q.2.size + (depthCircuit q.1).width q.2 + 1)) :=
          Nat.mul_le_mul_left c h1
      _ ≤ (2 * c + 1) * (q.1.size + q.2.size + (depthCircuit q.1).width q.2 + 1) := by nlinarith
  · have hs : (encNat (if q.2 = 0 then q.1.size else 0)).length ≤ q.1.size := by
      rw [length_encNat_eq_size]
      split_ifs
      · exact Nat.size_le_self _
      · simp
    have hle : q.1.size ≤ q.1.size + q.2.size + (depthCircuit q.1).width q.2 + 1 := by omega
    exact (hs.trans hle).trans (Nat.le_mul_of_pos_left _ (by omega))

private theorem depthCircuit_head_correct_iff (p n : ℕ) (xs : List ℕ) :
    (⟨n, p, xs, [1]⟩ : Instance ℕ).CorrectOutputFor depthCircuit ↔
      ((xs.headD 0 : ZMod p) ^ (2 ^ (n + 1)) = 1) := by
  let x := tableFn p ((depthCircuit n).width 0) xs
  have hval (k : ℕ) : (depthCircuit n).value x k (fun _ => false) =
      (xs.headD 0 : ZMod p) ^ (2 ^ k) := by
    induction k with
    | zero =>
      cases xs <;> simp [x, LayeredCircuit.value, tableFn, List.ofFn_const,
        BitString.binaryValue_replicate_false]
    | succ k ih =>
      change (depthCircuit n).value x k (fun _ => false) *
        (depthCircuit n).value x k (fun _ => false) = _
      rw [ih, ← pow_add, ← two_mul, pow_succ']
  rw [Instance.CorrectOutputFor, funext_iff]
  refine ⟨fun h => ?_, fun h a => ?_⟩
  · have h0 := h (fun _ => false)
    change tableFn p 0 [1] (fun _ => false) =
        (depthCircuit n).value x (n + 1) (fun _ => false) at h0
    rw [hval] at h0
    simpa [tableFn, List.ofFn_const, binaryValue] using h0.symm
  · have ha : a = fun _ => false := funext fun j => Fin.elim0 j
    rw [ha]
    change tableFn p 0 [1] (fun _ => false) = (depthCircuit n).value x (n + 1) (fun _ => false)
    rw [hval]
    simpa [tableFn, List.ofFn_const, binaryValue] using h.symm

/-- Growing-width (`n.size`), unbounded-depth (`n + 1`) witness for
`exists_doublyEfficientGKR_of_paddedLogSpaceWiring` with non-trivial `p`-dependent input prefixes:
`[p - 1]` (accepting because `(-1) ^ (2 ^ (n + 1)) = 1` in `ZMod p`) and `[0, 1, p - 1]`
(matching `arithInput`, rejecting with soundness `≤ 1 / 3` on every word `w`), certifying both
verifier/prover complexity and completeness/soundness. -/
example :
    (∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ) (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      PolynomiallyBounded Q ∧ PolynomiallyBounded P_prov ∧ PolynomiallyBounded P_tot ∧
      (∀ w, vTime w ≤
        (w.length + (depthCircuit w.length).depth + 1) * Q (depthSize w.length).log2) ∧
      (∀ w,
        (V w).IsQueryBounded (((depthCircuit w.length).depth + 1) * Q (depthSize w.length).log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q (depthSize w.length).log2) ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤
        P_prov (depthSize x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ ((depthCircuit w.length).depth + 1) * Q (depthSize w.length).log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q (depthSize w.length).log2 ∧ e.2.length ≤ Q (depthSize w.length).log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          ((depthCircuit w.length).depth + 1) * Q (depthSize w.length).log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot (depthSize w.length)) ∧
      ∀ w : List Bool, acceptProb (V w) (Prover.ofHistoryFun (reply w)) = 1) ∧
    (∃ (V : List Bool → FunctionOracleComp Unit Bool) (vTime : List Bool → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧ PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤
        (w.length + (depthCircuit w.length).depth + 1) * Q (depthSize w.length).log2) ∧
      (∀ w,
        (V w).IsQueryBounded (((depthCircuit w.length).depth + 1) * Q (depthSize w.length).log2)) ∧
      ∀ (w : List Bool) (P : Prover Unit), acceptProb (V w) P ≤ 1 / 3) := by
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun n => (depthCircuit n).depth) encNat encNat :=
    binary_add' id' (const 1)
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (depthCircuit q.1).width q.2)
      (encProd encNat encNat) encUnary :=
    ite_decide (decide_eq' (snd _ _) (const 0)) (binary_size.comp (fst _ _)) (const 0)
  have hprefNeg : ComputableInPolyTime (fun p : ℕ => [p - 1]) encNat encNatList :=
    (cons encNat).comp ((binary_sub' id' (const 1)).prod (const []))
  have hprefArith : ComputableInPolyTime (fun p : ℕ => [0, 1, p - 1]) encNat encNatList :=
    (cons encNat).comp ((const 0).prod ((cons encNat).comp ((const 1).prod hprefNeg)))
  have hS1 (n : ℕ) : n ≤ depthSize n := (Nat.le_succ n).trans (Nat.le_add_right _ _)
  have hS2 (n : ℕ) : (depthCircuit n).depth ≤ depthSize n := Nat.le_add_right _ _
  have hS3 (n i : ℕ) (_ : i ≤ (depthCircuit n).depth) :
      2 ^ (depthCircuit n).width i ≤ depthSize n := by
    dsimp only [depthCircuit, depthSize]
    split_ifs
    · exact Nat.le_add_left _ _
    · exact (show 1 ≤ n + 1 by omega).trans (Nat.le_add_right _ _)
  obtain ⟨V1, r1, vT1, Q1, pT1, Pp1, Pt1, hV1, hQ1, hvT1, hqb1, hms1, hPp1, _, hPt1, hPc1, hpT1,
      htot1, hcomp, _⟩ :=
    exists_doublyEfficientGKR_of_paddedLogSpaceWiring depthCircuit hd succ_depth_inSpace hw
      depthCircuit_width_inSpace (by intros; simp [depthCircuit]) depthWiring_space
      depthWiring_correct hprefNeg depthSize hS1 hS2 hS3
  obtain ⟨V2, _, vT2, Q2, _, _, _, hV2, hQ2, hvT2, hqb2, _, _, _, _, _, _, _, _, hsound⟩ :=
    exists_doublyEfficientGKR_of_paddedLogSpaceWiring depthCircuit hd succ_depth_inSpace hw
      depthCircuit_width_inSpace (by intros; simp [depthCircuit]) depthWiring_space
      depthWiring_correct hprefArith depthSize hS1 hS2 hS3
  refine ⟨⟨V1, r1, vT1, Q1, pT1, Pp1, Pt1, hV1, hQ1, hPp1, hPt1, hvT1, hqb1, hms1, hPc1, hpT1,
      htot1, fun w => hcomp w ((depthCircuit_head_correct_iff _ _ _).mpr ?_)⟩,
    ⟨V2, vT2, Q2, hV2, hQ2, hvT2, hqb2, fun w P => hsound w (fun p hp _ _ => ?_) P⟩⟩
  · set p := honestPrime depthCircuit w.length
    have hp : 1 ≤ p := (honestPrime_spec depthCircuit w.length).1.one_le
    simp only [List.cons_append, List.headD_cons, Nat.cast_sub hp, ZMod.natCast_self,
      Nat.cast_one, zero_sub]
    rw [pow_succ' (2 : ℕ), pow_mul, neg_one_sq, one_pow]
  · rw [depthCircuit_head_correct_iff]
    have : Fact p.Prime := ⟨hp⟩
    simp [zero_pow (Nat.two_pow_pos _).ne']

end DoublyEfficientLogSpaceWitnesses

section BooleanUniformWitnesses

open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Complexity
open Cslib.Interactive.GKR
open Cslib.Probability
open Turing.MultiTapeTM

private def andFirstTwoCircuit : (n : ℕ) → Circuit Boolean.signature n 1
  | 0 | 1 => Circuit.oneGate (.const false) Fin.elim0
  | m + 2 => Circuit.oneGate .and fun j =>
      ⟨j.val, Nat.lt_of_lt_of_le (show j.val < 2 from j.isLt) (Nat.le_add_left 2 m)⟩

private def andFirstTwoLang : Language Bool :=
  { w | w[0]?.getD false = true ∧ w[1]?.getD false = true }

private theorem mem_andFirstTwoLang_iff (w : List Bool) :
    w ∈ andFirstTwoLang ↔ w[0]?.getD false = true ∧ w[1]?.getD false = true :=
  Iff.rfl

private theorem andFirstTwo_isLogspaceUniform :
    Circuit.IsLogspaceUniform Boolean.encOp andFirstTwoCircuit := by
  have h := ComputableInLogSpace.id (encIn := encUnary)
  have hle1 := ComputableInLogSpace.unaryLeConst 1 h
  have rows :
      ComputableInLogSpace
        (fun n : ℕ =>
          if n ≤ 1 then [(Boolean.Op.const false, [])] else [(Boolean.Op.and, [0, 1])])
        encUnary (encList (Circuit.encGate Boolean.encOp)) :=
    ComputableInLogSpace.ite_decide hle1
      (ComputableInLogSpace.const (encIn := encUnary)
        (encMid := encList (Circuit.encGate Boolean.encOp)) [(Boolean.Op.const false, [])])
      (ComputableInLogSpace.const (encIn := encUnary)
        (encMid := encList (Circuit.encGate Boolean.encOp)) [(Boolean.Op.and, [0, 1])])
  have outputs :=
    ComputableInLogSpace.listSingleton.comp' (ComputableInLogSpace.unaryToBinary h)
  apply (h.pair (rows.pair outputs)).congr
  intro n
  rcases n with _ | _ | m <;>
    simp [Boolean.encCircuit_apply, andFirstTwoCircuit, Circuit.code_oneGate, List.ofFn_succ]

private theorem andFirstTwoCircuit_computes (n : ℕ) :
    (andFirstTwoCircuit n).Computes Boolean.interpretation
      (single (andFirstTwoLang.slice n)) := by
  intro x
  funext j
  fin_cases j
  rcases n with _ | _ | m <;>
    simp [andFirstTwoCircuit, Circuit.eval_oneGate, Boolean.interpretation, single,
      Language.slice, mem_andFirstTwoLang_iff, List.ofFn_succ, Bool.decide_and]

private theorem eval_andFirstTwo_iff (w : List Bool) :
    (andFirstTwoCircuit w.length).eval Boolean.interpretation (fun i => w[i.val]) 0 = true ↔
      w ∈ andFirstTwoLang := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩ <;>
    simp [andFirstTwoCircuit, Circuit.eval_oneGate, Boolean.interpretation, mem_andFirstTwoLang_iff]

private theorem eval_andFirstTwo_false {w : List Bool} (hw : w ∉ andFirstTwoLang) :
    (andFirstTwoCircuit w.length).eval Boolean.interpretation (fun i => w[i.val]) 0 = false :=
  Bool.eq_false_iff.mpr fun h => hw ((eval_andFirstTwo_iff w).mp h)

private theorem andFirstTwoLang_mem_LogspaceUniformDepthClass :
    andFirstTwoLang ∈
      Boolean.LogspaceUniformDepthClass Boolean.interpretation Boolean.encOp (fun _ => 1) := by
  refine ⟨andFirstTwoCircuit, andFirstTwo_isLogspaceUniform, 1, fun n =>
    ⟨andFirstTwoCircuit_computes n, ?_⟩⟩
  rcases n with _ | _ | m <;> simp [andFirstTwoCircuit, Circuit.depth_oneGate]

private theorem andFirstTwoLang_mem_LogspaceUniformNCAll :
    andFirstTwoLang ∈ Boolean.LogspaceUniformNCAll := by
  obtain ⟨C, hU, c, hC⟩ := andFirstTwoLang_mem_LogspaceUniformDepthClass
  exact Boolean.mem_LogspaceUniformNCAll.mpr ⟨0, C, hU, c, fun n => by simpa using hC n⟩

example :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot S : ℕ → ℕ),
      Cslib.PolynomiallyBounded S ∧
      (∀ n, n + 1 + (andFirstTwoCircuit n).size ≤ S n) ∧
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + 2) * Q (S w.length).log2) ∧
      (∀ w, (V w).IsQueryBounded (2 * Q (S w.length).log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q (S w.length).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (S x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ 2 * Q (S w.length).log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q (S w.length).log2 ∧ e.2.length ≤ Q (S w.length).log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤ 2 * Q (S w.length).log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot (S w.length)) ∧
      (∀ suffix : List Bool,
        acceptProb (V (true :: true :: suffix))
          (Prover.ofHistoryFun (reply (true :: true :: suffix))) = 1) ∧
      (∀ P : Prover Unit,
        acceptProb (V []) P ≤ 1 / 3 ∧
        acceptProb (V [true]) P ≤ 1 / 3 ∧
        acceptProb (V [true, false]) P ≤ 1 / 3 ∧
        acceptProb (V [false, true]) P ≤ 1 / 3) := by
  have hD_pt : ComputableInPolyTime (fun _ : ℕ => (1 : ℕ)) encNat encNat := by polytime
  have hD_sp : ComputableInSpaceWithOutput (fun _ : ℕ => (1 : ℕ)) encNat encNat
      fun n => (encNat n).length :=
    ComputableInSpaceWithOutput.const 1
  obtain ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, S, hS, hS_ge, hV, hQ, hvTime, hqb, hms, hPp,
      hPpm, hPt, hpC, hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_isLogspaceUniform andFirstTwoCircuit andFirstTwo_isLogspaceUniform
      (fun _ => 1) (fun n => by rcases n with _ | _ | m <;> simp [andFirstTwoCircuit,
        Circuit.depth_oneGate]) hD_pt hD_sp
  refine ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, S, hS, hS_ge, hV, hQ, hvTime, hqb, hms, hPp,
    hPpm, hPt, hpC, hpT, htot,
    fun suffix => hcomp (true :: true :: suffix)
      ((eval_andFirstTwo_iff _).mpr (by simp [mem_andFirstTwoLang_iff])),
    fun P => ⟨hsound [] (eval_andFirstTwo_false (by simp [mem_andFirstTwoLang_iff])) P,
      hsound [true] (eval_andFirstTwo_false (by simp [mem_andFirstTwoLang_iff])) P,
      hsound [true, false] (eval_andFirstTwo_false (by simp [mem_andFirstTwoLang_iff])) P,
      hsound [false, true] (eval_andFirstTwo_false (by simp [mem_andFirstTwoLang_iff])) P⟩⟩

example :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + 2) * Q w.length.log2) ∧
      (∀ w, (V w).IsQueryBounded (2 * Q w.length.log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q w.length.log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ 2 * Q w.length.log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q w.length.log2 ∧ e.2.length ≤ Q w.length.log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤ 2 * Q w.length.log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot w.length) ∧
      acceptProb (V [true, true]) (Prover.ofHistoryFun (reply [true, true])) = 1 ∧
      ∀ P : Prover Unit, acceptProb (V [false]) P ≤ 1 / 3 := by
  have hD_pt : ComputableInPolyTime (fun _ : ℕ => (1 : ℕ)) encNat encNat := by polytime
  have hD_sp : ComputableInSpaceWithOutput (fun _ : ℕ => (1 : ℕ)) encNat encNat
      fun n => (encNat n).length :=
    ComputableInSpaceWithOutput.const 1
  obtain ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvTime, hqb, hms, hPp, hPpm, hPt, hpC,
      hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass (fun _ => 1)
      andFirstTwoLang_mem_LogspaceUniformDepthClass hD_pt hD_sp
  exact ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvTime, hqb, hms, hPp, hPpm, hPt, hpC,
    hpT, htot,
    hcomp [true, true] (by simp [mem_andFirstTwoLang_iff]),
    fun P => hsound [false] (by simp [mem_andFirstTwoLang_iff]) P⟩

example :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + 1) * Q w.length.log2) ∧
      (∀ w, (V w).IsQueryBounded (Q w.length.log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q w.length.log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ Q w.length.log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q w.length.log2 ∧ e.2.length ≤ Q w.length.log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤ Q w.length.log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot w.length) ∧
      (∀ suffix : List Bool,
        acceptProb (V (true :: true :: suffix))
          (Prover.ofHistoryFun (reply (true :: true :: suffix))) = 1) ∧
      (∀ P : Prover Unit,
        acceptProb (V []) P ≤ 1 / 3 ∧
        acceptProb (V [true]) P ≤ 1 / 3 ∧
        acceptProb (V [true, false]) P ≤ 1 / 3) := by
  obtain ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvTime, hqb, hms, hPp, hPpm, hPt, hpC,
      hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll andFirstTwoLang_mem_LogspaceUniformNCAll
  refine ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvTime, hqb, hms, hPp, hPpm, hPt, hpC,
    hpT, htot,
    fun suffix => hcomp (true :: true :: suffix) (by simp [mem_andFirstTwoLang_iff]),
    fun P => ⟨hsound [] (by simp [mem_andFirstTwoLang_iff]) P,
      hsound [true] (by simp [mem_andFirstTwoLang_iff]) P,
      hsound [true, false] (by simp [mem_andFirstTwoLang_iff]) P⟩⟩

end BooleanUniformWitnesses

end CslibFrontierTests.GKR
