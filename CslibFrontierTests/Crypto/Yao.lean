/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.Yao
import CslibFrontier.Crypto.Protocols.MPC.Yao.BatchOTComposition
import CslibFrontier.Crypto.Protocols.MPC.Yao.Instances
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Encoding
import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient

/-! # Yao's protocol: checked instances and boundary tests

Concrete execution and boundary checks for Yao's garbled-circuit protocol, protocol families, and
plain-model schedule word encodings. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Yao

open Cslib Cslib.Probability Cslib.Circuits Cslib.Crypto Cslib.Crypto.Garbling
  Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM

/-! ### Yao's protocol for one AND gate -/

private def andC : Circuit Boolean.signature (1 + 1) 1 :=
  ⟨Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩

private def toyF (k : Bool) (_ : Slot andC.topology) : Bool × Bool := (k, k)

private def toyKey : Wire (1 + 1) andC.size × Bool → Bool :=
  fun p => p.2 || decide (p.1 = Wire.input 1)

private def toyPerm : Wire (1 + 1) andC.size → Bool := fun w => decide (w = Wire.input 0)

-- The evaluator decodes the garbler's message and its OT labels to `x₀ ∧ x₁`, by computation.
example : ∀ a b : Fin 1 → Bool,
    let G := garbleWith andC Boolean.interpretation toyF id toyKey toyPerm
    yaoDecode (n₀ := 1) (n₁ := 1) toyF id (.ofGarbled G a)
      (fun j => G.encoding (Fin.natAdd 1 j) (b j)) = ![a 0 && b 0] := by
  decide

/-! ### Protocol families and token-length width boundary -/

private def andGate : ValidCircuit :=
  ⟨⟨2, 1, 1, fun _ => 1, fun _ => 2, fun _ => (· && ·)⟩, by decide⟩

private def xorFamily (key t : List Bool) : List Bool :=
  List.zipWith xor (key ++ key) (t ++ t ++ t)

private def andParams : Yao.Params (PointPermute.scheme xorFamily) := ⟨andGate, 1, by decide⟩

private def inputs (a b : Bool) : (i : Fin 2) → Yao.Input andParams i :=
  fun i => Fin.cases (motive := fun i => Yao.Input andParams i) (fun _ => a) (fun _ _ => b) i

-- Correctness on the concrete AND gate for `Yao.protocol` and `Yao.oneSidedProtocol`.
example {n : ℕ} (hn : 0 < n) (a b : Bool)
    {r : ((i : Fin 2) → PartyView (Yao.Input andParams) Yao.Coins (Yao.schedule andParams) i) ×
      (Fin 2 → List Bool)}
    (hr : r ∈ ((Yao.protocol _ n andParams).evalWith (batchOTWorld 1 (List Bool))
      (inputs a b)).support) :
    r.2 = fun _ => [a && b] := by
  rw [Yao.output_of_mem_support rfl (PointPermute.scheme_isValid xorFamily).correct hn andParams
    _ hr]
  cases a <;> cases b <;> decide

example {n : ℕ} (hn : 0 < n) (a b : Bool)
    {r : ((i : Fin 2) →
        PartyView (Yao.Input andParams) Yao.Coins (Yao.oneSidedSchedule andParams) i) ×
      (Fin 2 → List Bool)}
    (hr : r ∈ ((Yao.oneSidedProtocol _ n andParams).evalWith (batchOTWorld 1 (List Bool))
      (inputs a b)).support) :
    r.2 0 = [] ∧ r.2 1 = [a && b] := by
  rw [Yao.oneSided_output_of_mem_support rfl (PointPermute.scheme_isValid xorFamily).correct hn
    andParams _ hr]
  cases a <;> cases b <;> decide

/-! ### Schedule received words and coin words on small schedules -/

private abbrev pingPong : Schedule 2 noOracleSpec :=
  [.message 0 1 (List Bool), .message 1 0 (List Bool)]

example : Schedule.receivedWords (i := 1) pingPong (encBits, encBits, ())
    (fun _ => [true], fun h => absurd h (by decide), ()) = [[true]] := by
  decide

example : Schedule.receivedWords (i := 0) pingPong (encBits, encBits, ())
    (fun h => absurd h (by decide), fun _ => [false, true], ()) = [[false, true]] := by
  decide

example : Schedule.subCoinsWords (spec₁ := otSpec Unit) (Coins₂ := fun _ _ => List Bool)
    (fun _ _ => encBits) (i := 0) (seqBatchOTSchedule 2 Unit)
    (fun _ _ => [true], fun _ _ => [false], ()) = [[true], [false]] := by
  decide

example : Schedule.encComposedCoins (spec₁ := otSpec Unit) (Coins₂ := fun _ _ => List Bool)
    (Coins₁ := fun _ => List Bool) (sc₁ := seqBatchOTSchedule 2 Unit) (i := 0) encBits
    (fun _ _ => encBits) ([true, true], fun _ _ => [true], fun _ _ => [false], ()) =
      encProd encBits (encList encBits) ([true, true], [[true], [false]]) := by
  decide

example :
    Schedule.receivedWords (i := 1) (pingPong ++ pingPong)
        (Schedule.MessageEncodings.append pingPong (encBits, encBits, ()) (encBits, encBits, ()))
        (Schedule.Received.append (sc₁ := pingPong) (sc₂ := pingPong)
          (fun _ => [true], fun h => absurd h (by decide), ())
          (fun _ => [false], fun h => absurd h (by decide), ())) = [[true], [false]] :=
  (Schedule.receivedWords_append _ _ _ _ _).trans (by decide)

/-! ### Certified batched-OT composition: external PPT, boundary & non-vacuity checks -/

private def constPRF (_ _ : List Bool) : List Bool := []

private def andParamsConst : Yao.Params (PointPermute.scheme constPRF) := ⟨andGate, 1, by decide⟩

private def inputsConst (a b : Bool) : (i : Fin 2) → Yao.Input andParamsConst i :=
  fun i => Fin.cases (motive := fun i => Yao.Input andParamsConst i) (fun _ => a) (fun _ _ => b) i

private def trivialBatchOT (_ : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec []
      ((batchOTSpec andParamsConst.evaluatorLen (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec andParamsConst.evaluatorLen (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .done fun i _ =>
    Fin.cases (motive := fun i => (batchOTSpec andParamsConst.evaluatorLen (List Bool)).Answer () i)
      () (fun _ _ => []) i

private def unitPartyEncoding : PartyEncoding Unit 2 fun _ _ _ => Unit where
  Rep _ := Unit
  enc _ := encUnit
  rep _ _ _ := Function.Embedding.refl Unit

private def andComposedOneSidedEnv :
    Environment (Yao.composedOneSidedFamily (PointPermute.scheme constPRF) (fun _ => andParamsConst)
      trivialBatchOT) {0} where
  choose _ _ := pure ⟨inputsConst true false, [true]⟩
  guess _ _ st r :=
    pure (st == List.ofFn (r.1 ⟨0, Finset.mem_singleton_self 0⟩).input)

private def andComposedEnv :
    Environment (Yao.composedFamily (PointPermute.scheme constPRF) (fun _ => andParamsConst)
      trivialBatchOT) {0} where
  choose _ _ := pure ⟨inputsConst true false, [true]⟩
  guess _ _ st r :=
    pure (st == List.ofFn (r.1 ⟨0, Finset.mem_singleton_self 0⟩).input)

-- External-module 0-hypothesis PPT witnesses for non-constant input-reading environments on
-- `Yao.composedOneSidedEncoding` and `Yao.composedEncoding`, exercising `@[expose]` transparency.
example :
    (Yao.oneSidedTransferEnv (PointPermute.scheme constPRF) (fun _ => andParamsConst) trivialBatchOT
      {0} andComposedOneSidedEnv).IsPPT
      (Yao.batchOTEncoding (OT := trivialBatchOT) (fun _ => andParamsConst) encUnit
        unitPartyEncoding unitPartyEncoding) := by
  let E_c := Yao.composedOneSidedEncoding (PointPermute.scheme constPRF) (fun _ => andParamsConst)
    (OT := trivialBatchOT) encUnit unitPartyEncoding unitPartyEncoding
  have hZ : andComposedOneSidedEnv.IsPPT E_c := by
    refine ⟨?_, ?_⟩
    · refine (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
        (encOut := encProd (encDPi E_c.input.enc) encBits)
        (fun i => E_c.input.rep 0 () i (inputsConst true false i), [true])).isPPTOn.congr
        fun (n, d) => ?_
      simp only [andComposedOneSidedEnv, E_c, Yao.composedOneSidedEncoding, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · have hst := encGuessInput_state_polyTime (I := {0}) E_c .id'
      have hv := E_c.view.encCoalition_apply_polyTime
        (encGuessInput_views_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
      have hin := Yao.encComposedOneSidedGarblerView_input_polyTime hv
      refine (hst.beq hin).isPPTOn.congr fun x => ?_
      simp only [andComposedOneSidedEnv, E_c, Yao.composedOneSidedEncoding, ProbComp.eval_pure]
      rfl
  exact Yao.isPPT_oneSidedTransferEnv
    (PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])) (.const andParamsConst) hZ

example :
    (Yao.transferEnv (PointPermute.scheme constPRF) (fun _ => andParamsConst) trivialBatchOT
      {0} andComposedEnv).IsPPT
      (Yao.batchOTEncoding (OT := trivialBatchOT) (fun _ => andParamsConst) encUnit
        unitPartyEncoding unitPartyEncoding) := by
  let E_c := Yao.composedEncoding (PointPermute.scheme constPRF) (fun _ => andParamsConst)
    (OT := trivialBatchOT) encUnit unitPartyEncoding unitPartyEncoding
  have hZ : andComposedEnv.IsPPT E_c := by
    refine ⟨?_, ?_⟩
    · refine (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
        (encOut := encProd (encDPi E_c.input.enc) encBits)
        (fun i => E_c.input.rep 0 () i (inputsConst true false i), [true])).isPPTOn.congr
        fun (n, d) => ?_
      simp only [andComposedEnv, E_c, Yao.composedEncoding, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    · have hst := encGuessInput_state_polyTime (I := {0}) E_c .id'
      have hv := E_c.view.encCoalition_apply_polyTime
        (encGuessInput_views_polyTime (I := {0}) E_c .id') ⟨0, Finset.mem_singleton_self 0⟩
      have hin := Yao.encComposedGarblerView_input_polyTime hv
      refine (hst.beq hin).isPPTOn.congr fun x => ?_
      simp only [andComposedEnv, E_c, Yao.composedEncoding, ProbComp.eval_pure]
      rfl
  exact Yao.isPPT_transferEnv
    (PointPermute.scheme_isEfficient (ComputableInPolyTime.const [])) (.const andParamsConst) hZ

-- Concrete word-level boundary check: distinct sender offer pairs encode to distinct words.
example :
    (Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst)).enc 0
        ((Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst)).rep 0 () 0
          (fun _ b => [b])) ≠
      (Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst)).enc 0
        ((Yao.batchOTInputEncoding (Desc := Unit) (fun _ => andParamsConst)).rep 0 () 0
          (fun _ b => [!b])) := by
  decide

-- Zero-hypothesis non-vacuity witness: all hypotheses of both asymptotic garbler composition
-- theorems are jointly satisfiable on a garbler-only circuit (`evaluatorLen = 0`).
private def garblerOnlyParams : Yao.Params (PointPermute.scheme constPRF) := ⟨andGate, 2, by decide⟩

private def zeroBatchOT (_ : ℕ) (_ : Unit) :
    Protocol 2 noOracleSpec []
      ((batchOTSpec garblerOnlyParams.evaluatorLen (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec garblerOnlyParams.evaluatorLen (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .done fun i _ =>
    Fin.cases
      (motive := fun i => (batchOTSpec garblerOnlyParams.evaluatorLen (List Bool)).Answer () i)
      () (fun _ j => Fin.elim0 j) i

private def zeroBatchOTSim :
    SimulatorFamily (Yao.batchOTFamily (fun _ => garblerOnlyParams) zeroBatchOT) {0} :=
  fun _ _ xI _ => pure fun i => ⟨xI i, (), ()⟩

private theorem zeroBatchOT_semiHonestSecure_garbler :
    (Yao.batchOTFamily (fun _ => garblerOnlyParams) zeroBatchOT).SemiHonestSecure
      (fun _ _ => noOracleWorld)
      (fun _ _ => batchOTFunctionality garblerOnlyParams.evaluatorLen (List Bool))
      (fun _ => PMF.pure ()) {0}
      (Yao.batchOTEncoding (OT := zeroBatchOT) (fun _ => garblerOnlyParams) encUnit
        unitPartyEncoding unitPartyEncoding) := by
  let E_ot := Yao.batchOTEncoding (OT := zeroBatchOT) (fun _ => garblerOnlyParams) encUnit
    unitPartyEncoding unitPartyEncoding
  refine ProtocolFamily.SemiHonestSecure.of_perfect (S := zeroBatchOTSim) ?_ fun n d x => ?_
  · refine (ComputableInPolyTime.const (encIn := encSimInput E_ot)
        (encOut := encDPi fun i : ({0} : Finset (Fin 2)) => E_ot.view.enc i)
        (fun i : ({0} : Finset (Fin 2)) =>
          (Finset.mem_singleton.mp i.property).symm ▸
            (⟨[], encUnit (), encUnit ()⟩ : Yao.BatchOTSenderView))).isPPTOn.congr fun y => ?_
    simp only [zeroBatchOTSim, E_ot, Yao.batchOTEncoding, Yao.batchOTViewEncoding,
      unitPartyEncoding, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]
    refine congrArg PMF.pure (funext fun ⟨j, hj⟩ => ?_)
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  · have hpi : ProbComp.eval (OracleComp.pi (zeroBatchOT n d).sampleCoins) =
        PMF.pure (fun _ => ()) := by
      simp [zeroBatchOT, OracleComp.pi_succ, OracleComp.pi_zero]
    change ProbComp.eval (idealJoint (batchOTFunctionality garblerOnlyParams.evaluatorLen
      (List Bool)) {0} (zeroBatchOTSim n d) x) = (zeroBatchOT n d).realJoint noOracleWorld {0} x
    rw [Protocol.realJoint, Protocol.evalWith_eq, hpi]
    simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, zeroBatchOTSim,
      pure_bind, ProbComp.eval_pure, zeroBatchOT, Steps.evalWith_done, PMF.pure_bind, PMF.pure_map,
      Prod.map_apply, id_eq, Protocol.outputOfView, Steps.outputAt]
    refine congrArg PMF.pure (Prod.ext rfl (funext fun i => ?_))
    fin_cases i
    · rfl
    · funext j
      exact Fin.elim0 j

example :
    (Yao.composedOneSidedFamily (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
      zeroBatchOT).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => Yao.oneSidedFunctionality (PointPermute.scheme constPRF) garblerOnlyParams)
      (fun _ => PMF.pure ()) {0}
      (Yao.composedOneSidedEncoding (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
        encUnit unitPartyEncoding unitPartyEncoding) ∧
    (Yao.composedFamily (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
      zeroBatchOT).SemiHonestSecure (fun _ _ => noOracleWorld)
      (fun _ _ => Yao.functionality (PointPermute.scheme constPRF) garblerOnlyParams)
      (fun _ => PMF.pure ()) {0}
      (Yao.composedEncoding (PointPermute.scheme constPRF) (fun _ => garblerOnlyParams)
        encUnit unitPartyEncoding unitPartyEncoding) :=
  ⟨Yao.composedOneSidedFamily_semiHonestSecure_garbler rfl
      (PointPermute.scheme_isValid constPRF).correct
      (PointPermute.scheme_isEfficient (ComputableInPolyTime.const []))
      (fun _ => garblerOnlyParams) (.const garblerOnlyParams) zeroBatchOT
      (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) encUnit unitPartyEncoding unitPartyEncoding
      zeroBatchOT_semiHonestSecure_garbler,
    Yao.composedFamily_semiHonestSecure_garbler rfl
      (PointPermute.scheme_isValid constPRF).correct
      (PointPermute.scheme_isEfficient (ComputableInPolyTime.const []))
      (fun _ => garblerOnlyParams) (.const garblerOnlyParams) zeroBatchOT
      (fun _ _ => noOracleWorld) (fun _ => PMF.pure ()) encUnit unitPartyEncoding unitPartyEncoding
      zeroBatchOT_semiHonestSecure_garbler⟩

-- External-module uniform strict-PPT certificates for `evaluatorDistinguisherToPrvSim`,
-- `oneSidedTransferDistinguisher`, `transferDistinguisher`, `yaoEvaluatorDistinguisher`, and
-- `yaoBothEvaluatorDistinguisher` on `PointPermute.scheme constPRF`.
example
    (S₂ : (n : ℕ) → (d : Unit) → (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator [] ((batchOTSpec andParamsConst.evaluatorLen (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec andParamsConst.evaluatorLen (List Bool)).Answer ()) J)
    (Zboth : Environment (Yao.family (PointPermute.scheme constPRF)) {1})
    (hZboth : Zboth.IsPPT (Yao.encoding (PointPermute.scheme constPRF) encValidCircuit))
    (Zone : Environment (Yao.oneSidedFamily (PointPermute.scheme constPRF)) {1})
    (hZone : Zone.IsPPT (Yao.oneSidedEncoding (PointPermute.scheme constPRF) encValidCircuit))
    (ZcompOne : Environment (Yao.composedOneSidedFamily (PointPermute.scheme constPRF)
      (fun _ => andParamsConst) trivialBatchOT) {0})
    (hZcompOne : ZcompOne.IsPPT (Yao.composedOneSidedEncoding (PointPermute.scheme constPRF)
      (fun _ => andParamsConst) (OT := trivialBatchOT) encUnit unitPartyEncoding unitPartyEncoding))
    (Zcomp : Environment (Yao.composedFamily (PointPermute.scheme constPRF)
      (fun _ => andParamsConst) trivialBatchOT) {0})
    (hZcomp : Zcomp.IsPPT (Yao.composedEncoding (PointPermute.scheme constPRF)
      (fun _ => andParamsConst) (OT := trivialBatchOT) encUnit unitPartyEncoding
      unitPartyEncoding)) :
    TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encSilentOption encPrvView)
        encBool encUnit (fun n => Yao.evaluatorDistinguisherToPrvSim andParamsConst
          (inputsConst true false) (Zboth.guess n andParamsConst [true])) ∧
      IsPPTOn (Yao.encPointPermuteYaoViewInput constPRF) encBool
        (fun x => yaoEvaluatorDistinguisher (Yao.pointPermuteSplitCircuit (x.params constPRF))
          x.evaluatorInput x.output
          (Yao.pointPermuteOneSidedTypedDistinguisher x.secParam (x.params constPRF) x.envState
            Zone) x.view) ∧
      IsPPTOn (Yao.encPointPermuteYaoViewInput constPRF) encBool
        (fun x => yaoBothEvaluatorDistinguisher (Yao.pointPermuteSplitCircuit (x.params constPRF))
          x.evaluatorInput x.output
          (Yao.pointPermuteBothTypedDistinguisher x.secParam (x.params constPRF) x.envState Zboth)
          x.view) ∧
      IsPPTOn (Yao.encTransferDistInput (spec₂ := fun _ _ => noOracleSpec) (sc₂ := fun _ _ => [])
          (fun _ => andParamsConst) encUnit unitPartyEncoding unitPartyEncoding {0}) encBool
        (fun x => Yao.oneSidedTransferDistinguisher x.secParam andParamsConst
          (S₂ x.secParam x.desc) {0} x.inputs x.coins (ZcompOne.guess x.secParam x.desc x.envState)
          (x.otViews, x.otOutputs)) ∧
      IsPPTOn (Yao.encTransferDistInput (spec₂ := fun _ _ => noOracleSpec) (sc₂ := fun _ _ => [])
          (fun _ => andParamsConst) encUnit unitPartyEncoding unitPartyEncoding {0}) encBool
        (fun x => Yao.transferDistinguisher x.secParam andParamsConst (S₂ x.secParam x.desc) {0}
          x.inputs x.coins (Zcomp.guess x.secParam x.desc x.envState)
          (x.otViews, x.otOutputs)) := by
  have hpeff :=
    PointPermute.scheme_isEfficient (family := constPRF) (ComputableInPolyTime.const [])
  exact ⟨Yao.isPPT_evaluatorDistinguisherToPrvSim hpeff.inLen hpeff.ev (.const andParamsConst)
      (.const (List.ofFn (inputsConst true false 0)))
      (.const (List.ofFn (inputsConst true false 1)))
      (.const [true]) hZboth,
    Yao.isPPTOn_yaoEvaluatorDistinguisher hZone,
    Yao.isPPTOn_yaoBothEvaluatorDistinguisher hZboth,
    Yao.isPPTOn_oneSidedTransferDistinguisher trivialBatchOT S₂ hpeff (.const andParamsConst)
      hZcompOne,
    Yao.isPPTOn_transferDistinguisher trivialBatchOT S₂ hpeff (.const andParamsConst) hZcomp⟩

end CslibFrontierTests.Crypto.Yao
