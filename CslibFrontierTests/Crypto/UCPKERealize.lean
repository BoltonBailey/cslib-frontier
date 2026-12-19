/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.PolyTime
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture
import Mathlib.Tactic.NormNum.Prime

/-!
# Module-Mode Tests for Admissible-Tester UC Emulation of Public-Key Encryption

Strict private `module` client exercising `UCPKE.Realize` through public exports alone:

1. **Unconditional positive UC emulation witness (`trivialPKE`)**: proves `IsPPT`, `LeakagePPT`,
   `Correct`, and `Encryption.INDCCA2On` from scratch (zero assumed hypotheses) for a single-message
   empty-word scheme, instantiates `emulatesOn_pkeProtocol_admissibleTesters` and
   `witness_pkeProtocol`, and admits `emptyRoundTripEnv` at `C = ∅` (via `PKEReplyFit` and
   `RepliesFitOn.query_of_run_eq_pure`) to exercise the positive `0 ∉ C` branch of `hWit.close`.
2. **Simulator-independent separation and necessity of `WordINDCCA2` (`idPKEWord`)**: for the
   plaintext-exposing length-leakage scheme (`IsPPT`, `Correct`), admits an auxiliary-dependent
   distinguishing environment `wordDistEnv` in `pkeSourceProfile` at `C = ∅`, proves that *every*
   simulator `S` against `fpkeWord` has distinguishing advantage at least `1 / 2` (since `fpkeWord`
   leaks only length on registered-key encryptions), concludes
   `¬ Computational.EmulatesOn ... (pkeProtocol idPKEWord) fpkeWord.toProtocol`, and refutes
   `Encryption.WordINDCCA2` directly via `emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`.
3. **Concrete `cramerShoupWordPKEScheme` checks on `d23` and headline signature pin**: Example 3
   verifies unconditionally on `d23` (`H = fun _ => []`, `keyLen = fun _ => 1`) valid/invalid
   messages, positive/negative `validPair`, malformed empty-ciphertext rejection, and
   `cramerShoupWordPKEScheme_{isPPT,leakagePPT,correct}`; Example 4 is a separate strict-client
   signature pin for `emulatesOn_cramerShoup_admissibleTesters` on `d23` (discharging `hH`, `hd`,
   and `hkeyLen` concretely; `d23` is a fixed finite group fixture where `hDDH` is refuted by
   `PrimeOrderGroupFixture.not_ddh_const`).
4. **Concrete `UCPKE.Concrete` transfer clients (`hops ≥ 1`, positive and negative)**: exercises
   `pkeProtocol_corruptDecryptor_indistinguishableWithin` (`C = {0}`, `{0, 1}`),
   `pkeProtocol_indistinguishableWithin_of_reduction_within` (`C = ∅`, `trivialPKE`, 7-query
   `emptyRoundTripEnv`, `hops = 7`), and
   `pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within` (`C = ∅`, `idPKEWord`,
   6-query `wordDistEnv`, `hops = 6`, refuting `εCCA = 1 / 32` via
   `dyadicSize 6 * (1 / 32) < 1 / 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCPKERealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private abbrev PKEExecSpec :=
  execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)

private abbrev ProbeEnv :=
  Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)

private noncomputable def envStep
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (e : EnvParam) :
    FunctionOracleComp pkeExecWire.Channel (PKEExecSpec q) :=
  ProbOracleComp.lowerWith pkeExecWire e.replyBound
    (ProbOracleComp.query (spec := PKEExecSpec) q)

private theorem isOraclePPTOn_envStep (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) :
    IsOraclePPTOn (Operation := pkeExecWire.Channel) encEnvParam
      (pkeExecWire.reply q) (envStep q) :=
  IsOraclePPTOn.iff_encoded.mpr <|
    pkeExecWire.isOraclePPTOn_lowerWith_query (query := fun _ : EnvParam => q)
      (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)

private theorem isOraclePPTOn_envSeq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : EnvParam → FunctionOracleComp pkeExecWire.Channel α}
    {g : EnvParam → FunctionOracleComp pkeExecWire.Channel β}
    (hf : IsOraclePPTOn encEnvParam eA f) (hg : IsOraclePPTOn encEnvParam eB g) :
    IsOraclePPTOn encEnvParam eB (fun e => f e >>= fun _ => g e) :=
  hf.bind_with (hg.preprocess (ComputableInPolyTime.fst encEnvParam eA))

private theorem runWith_machine_step {M : Machine OracleSpec.empty PKEExecSpec}
    (q) (s : M.State) {r} (s' : M.State) {k : _ → ProbOracleComp _ Bool}
    (hq : (M.handle q).run s = pure (r, s')) :
    ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t))
      (ProbOracleComp.query q >>= k) s =
    ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) (k r) s' := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq, Machine.closeEval_pure,
    PMF.pure_bind]

private theorem adversaryCap_dummy (Z : ProbeEnv) (C : Finset (Fin 2)) :
    Computational.AdversaryCap pkePartyPort pkeRealNetPort pkeRealNetPort
      (dummyAdversary 2 _ _) C Z := by
  apply Computational.ReplyCap.of_global
  exact (Machine.isReplyBounded_id (WordInterface.net pkeRealNetPort)).liftRight

/-! ### 1. Unconditional positive UC emulation witness (`trivialPKE`) -/

private noncomputable def trivialPKE : WordPKEScheme where
  keyGen _ := pure ([], [])
  encrypt _ _ _ := pure []
  decrypt _ _ _ := some []
  validMsg _ m := m.isEmpty
  dummy _ _ := []

private theorem trivialPKE_isPPT : trivialPKE.IsPPT :=
  { keyGen := (ComputableInPolyTime.const ([], [])).isPPTOn
    encrypt := (ComputableInPolyTime.const []).isPPTOn
    decrypt := .const (some []) }

private theorem trivialPKE_leakagePPT : trivialPKE.LeakagePPT :=
  { validMsg := by dsimp only [trivialPKE]; polytime
    dummy := .const []
    dummy_valid := fun _ _ _ => rfl
    dummy_idem := fun _ _ _ => rfl }

private theorem trivialPKE_correct : trivialPKE.Correct := by
  intro _ _ _ m hm _ _
  dsimp only [trivialPKE] at hm ⊢
  cases m with
  | nil => rfl
  | cons _ _ => cases hm

private theorem trivialPKE_indcca2 :
    Encryption.INDCCA2On trivialPKE.validPair encBits encBits
      trivialPKE.keyGen trivialPKE.encrypt trivialPKE.decrypt := by
  intro adv _
  have heq : ∀ κ,
      (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen trivialPKE.encrypt
        trivialPKE.decrypt adv false κ).eval =
      (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen trivialPKE.encrypt
        trivialPKE.decrypt adv true κ).eval := fun κ => by
    simp only [Encryption.cca2GameOn, trivialPKE]
    rfl
  exact negligible_zero.congr fun κ => by dsimp only; rw [heq κ, Game.advantage_self]

private def emptyRoundTripEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 1 (.encrypt [] [])
  let _ ← queryAdv (.inr .deliver1)
  let _ ← queryParty 0 (.decrypt [])
  let _ ← queryAdv (.inr .deliver0)
  let decOut ← queryParty 0 .poll
  pure (decide (decOut = some (.plaintext (some []))))

private theorem emptyRoundTripEnv_isPPT :
    emptyRoundTripEnv.IsPPT pkePartyPort pkeRealNetPort := by
  have hPoll := (isOraclePPTOn_envStep (.inl (0, .poll))).map
    (show ComputableInPolyTime (fun r => decide (r = some (PKEOutput.plaintext (some []))))
        pkePartyPort.reply encBool from
      ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.plaintext (some [])))))
  have hAll := isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (0, .keyGen)))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver0)))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (1, .encrypt [] [])))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver1)))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (0, .decrypt [])))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver0))) hPoll)))))
  refine hAll.congr fun e _ oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  simp only [envStep, emptyRoundTripEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query,
    map_eq_bind_pure_comp]
  rfl

private theorem emptyRoundTripEnv_replyFit :
    PKEReplyFit trivialPKE ∅ (absorbAdversary ∅ (dummyAdversary 2 _ _) emptyRoundTripEnv) := by
  refine ⟨⟨fun _ => 10, .const 10, fun e State oracle sO s0 hs0 => ?_⟩,
    ⟨fun _ => 10, .const 10, fun e State oracle sO s0 hs0 => ?_⟩⟩
  · have hs0' : (s0 : RealPKEState) = ⟨none, none, none, none, none⟩ :=
      (PMF.mem_support_pure_iff _ _).mp hs0
    cases hs0'
    simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
      emptyRoundTripEnv, queryParty, queryAdv]
    let s1 : RealPKEState := ⟨none, some (.keyGen ([], [])), none, none, none⟩
    let s2 : RealPKEState := ⟨some ([], []), none, some .keyReady, none, none⟩
    let s3 : RealPKEState := { s2 with pending1 := some [] }
    let s4 : RealPKEState := { s2 with ready1 := some (.ciphertext []) }
    let s5 : RealPKEState := { s4 with pending0 := some (.decrypt []) }
    let s6 : RealPKEState := { s4 with ready0 := some (.decrypt []) }
    exact RepliesFitOn.query_of_run_eq_pure _ _ s1 rfl (by decide)
      (RepliesFitOn.query_of_run_eq_pure _ _ s2 rfl (by decide)
        (RepliesFitOn.query_of_run_eq_pure _ _ s3 rfl (by decide)
          (RepliesFitOn.query_of_run_eq_pure _ _ s4 rfl (by decide)
            (RepliesFitOn.query_of_run_eq_pure _ _ s5 rfl (by decide)
              (RepliesFitOn.query_of_run_eq_pure _ _ s6 rfl (by decide)
                (RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.plaintext (some []))) s6 rfl
                  (by decide) (.pure _ _ _)))))))
  · let f0 : PKEState := { secParam := e.secParam, decryptorCorrupt := false }
    have hs0' : (s0 : Option (List Bool × List Bool) × PKEState) = (none, f0) := by
      have hinit : (execMachine (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
          (pkeSim trivialPKE) e.secParam ∅).init.eval = PMF.pure (none, f0) := by
        simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter,
          IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, f0]
      exact (PMF.mem_support_pure_iff _ _).mp (hinit ▸ hs0)
    cases hs0'
    simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
      emptyRoundTripEnv, queryParty, queryAdv]
    let s1 : Option (List Bool × List Bool) × PKEState :=
      (none, { f0 with pending0 := some .keyGen })
    let f2 : PKEState := { f0 with pk := some [], ready0 := some (.publicKey []) }
    let s2 : Option (List Bool × List Bool) × PKEState := (some ([], []), f2)
    let s3 : Option (List Bool × List Bool) × PKEState :=
      (some ([], []), { f2 with pending1 := some ([], []) })
    let f4 : PKEState := { f2 with ready1 := some (.ciphertext []), table := [([], [])] }
    let s4 : Option (List Bool × List Bool) × PKEState := (some ([], []), f4)
    let s5 : Option (List Bool × List Bool) × PKEState :=
      (some ([], []), { f4 with pending0 := some (.decrypt []) })
    let s6 : Option (List Bool × List Bool) × PKEState :=
      (some ([], []), { f4 with ready0 := some (.decryptTable []) })
    exact RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s1 rfl (by decide)
      (RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s2 rfl (by decide)
        (RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s3 rfl (by decide)
          (RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s4 rfl (by decide)
            (RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s5 rfl (by decide)
              (RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s6 rfl (by decide)
                (RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.plaintext (some []))) s6 rfl
                  (by decide) (.pure _ _ _)))))))

-- 1. Unconditional `EmulatesOn` + `Witness` + positive honest-decryptor (`C = ∅`) `Close` on
--    `trivialPKE` through `hWit.close`.
example :
    Computational.EmulatesOn pkePartyPort pkeRealNetPort
      (pkeSourceProfile trivialPKE pkeRealNetPort) (pkeTargetProfile _ _)
      (pkeProtocol trivialPKE) (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol ∧
    Computational.Close
      (exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) ∅ emptyRoundTripEnv)
      (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
        (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) ∅ emptyRoundTripEnv) := by
  have hEmul := emulatesOn_pkeProtocol_admissibleTesters
    trivialPKE_isPPT trivialPKE_leakagePPT trivialPKE_correct trivialPKE_indcca2 pkeRealNetPort
  have hWit := witness_pkeProtocol trivialPKE_isPPT trivialPKE_leakagePPT trivialPKE_correct
    trivialPKE_indcca2 pkeRealNetPort (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩
  exact ⟨hEmul, hWit.close ∅ emptyRoundTripEnv
    ⟨emptyRoundTripEnv_isPPT, fun _ => ⟨adversaryCap_dummy _ ∅, emptyRoundTripEnv_replyFit⟩⟩⟩

/-! ### 2. Simulator-independent separation and necessity of `WordINDCCA2` (`idPKEWord`) -/

private noncomputable def idPKEWord : WordPKEScheme :=
  { keyGen := fun _ => pure ([true], [true])
    encrypt := fun _ _ m => pure m
    decrypt := fun _ _ c => some c }

private theorem idPKEWord_isPPT : idPKEWord.IsPPT :=
  { keyGen := (ComputableInPolyTime.const ([true], [true])).isPPTOn
    encrypt := (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2) (encKeyedInput encBits) encBits).isPPTOn
    decrypt := by dsimp only [idPKEWord]; polytime }

private theorem idPKEWord_correct : idPKEWord.Correct := by
  intro _ _ _ _ _ c hc
  dsimp only [idPKEWord] at hc ⊢
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  rw [hc]

private def wordDistBody (b : Bool) : ProbOracleComp PKEExecSpec Bool := do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let pkOut ← queryParty 0 .poll
  if pkOut = some (.publicKey [true]) then do
    let _ ← queryParty 1 (.encrypt [true] [b, true])
    let _ ← queryAdv (.inr .deliver1)
    let ctOut ← queryParty 1 .poll
    pure (decide (ctOut = some (.ciphertext [b, true])))
  else pure false

private def wordDistEnv : ProbeEnv := fun _ z => wordDistBody z.isEmpty

private theorem wordDistEnv_isPPT : wordDistEnv.IsPPT pkePartyPort pkeRealNetPort := by
  let tail (b : Bool) (e : EnvParam) : FunctionOracleComp pkeExecWire.Channel Bool := do
    let _ ← envStep (.inl (1, .encrypt [true] [b, true])) e
    let _ ← envStep (.inr (.inr .deliver1)) e
    let ctOut ← envStep (.inl (1, .poll)) e
    pure (decide (ctOut = some (.ciphertext [b, true])))
  have hTail (b : Bool) : IsOraclePPTOn encEnvParam encBool (tail b) := by
    have hPoll := (isOraclePPTOn_envStep (.inl (1, .poll))).map
      (show ComputableInPolyTime (fun r => decide (r = some (PKEOutput.ciphertext [b, true])))
          pkePartyPort.reply encBool from
        ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.ciphertext [b, true]))))
    exact (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (1, .encrypt [true] [b, true])))
      (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver1))) hPoll)).congr
      fun _ _ _ _ => by simp only [tail, map_eq_bind_pure_comp, Function.comp_def]
  have hPick : IsOraclePPTOn encEnvParam encBool (fun e => if e.aux.isEmpty then tail true e
      else tail false e) :=
    IsOraclePPTOn.cond (by polytime) (hTail true) (hTail false)
  let branch : EnvParam → Option PKEOutput → FunctionOracleComp pkeExecWire.Channel Bool :=
    fun e pkOut =>
      if decide (pkOut = some (.publicKey [true])) then
        (if e.aux.isEmpty then tail true e else tail false e)
      else pure false
  have hBranch : IsOraclePPTOn (encProd encEnvParam (pkeExecWire.reply (.inl (0, .poll)))) encBool
      (fun p => branch p.1 p.2) :=
    IsOraclePPTOn.cond
      ((ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.publicKey [true])))).comp
        (ComputableInPolyTime.snd encEnvParam (pkeExecWire.reply (.inl (0, .poll)))))
      (hPick.preprocess (ComputableInPolyTime.fst encEnvParam
        (pkeExecWire.reply (.inl (0, .poll)))))
      (ComputableInPolyTime.const false).isOraclePPTOn
  have hPref := isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (0, .keyGen)))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver0)))
      (isOraclePPTOn_envStep (.inl (0, .poll))))
  refine (hPref.bind_with hBranch).congr fun e _ oracle s =>
    congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  dsimp only [wordDistEnv]
  cases hEmp : e.aux.isEmpty <;>
    simp only [envStep, tail, branch, wordDistBody, hEmp, queryParty, queryAdv,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      decide_eq_true_eq] <;>
    (refine congrArg (Bind.bind _) (funext fun pkOut => ?_)
     by_cases hpk : pkOut = some (.publicKey [true]) <;>
       simp [hpk, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
         ProbOracleComp.simulate_query, map_eq_bind_pure_comp])

private theorem wordDistEnv_replyFit :
    PKEReplyFit idPKEWord ∅ (absorbAdversary ∅ (dummyAdversary 2 _ _) wordDistEnv) := by
  refine ⟨⟨fun _ => 12, .const 12, fun e State oracle sO s0 hs0 => ?_⟩,
    ⟨fun _ => 12, .const 12, fun e State oracle sO s0 hs0 => ?_⟩⟩
  · have hs0' : (s0 : RealPKEState) = ⟨none, none, none, none, none⟩ :=
      (PMF.mem_support_pure_iff _ _).mp hs0
    cases hs0'
    simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
      wordDistEnv]
    have hbranch : ∀ b : Bool,
        RepliesFitOn (corruptRouter ∅ (pkeProtocol idPKEWord e.secParam ∅)) WordInterface.empty
          pkeExecWire e.replyBound 12 oracle (wordDistBody b)
          ⟨none, none, none, none, none⟩ sO := fun b => by
      dsimp only [wordDistBody, queryParty, queryAdv]
      let s1 : RealPKEState := ⟨none, some (.keyGen ([true], [true])), none, none, none⟩
      let s2 : RealPKEState := ⟨some ([true], [true]), none, some .keyReady, none, none⟩
      let s3 : RealPKEState := { s2 with pending1 := some [b, true] }
      let s4 : RealPKEState := { s2 with ready1 := some (.ciphertext [b, true]) }
      refine RepliesFitOn.query_of_run_eq_pure _ _ s1 rfl (by decide) ?_
      refine RepliesFitOn.query_of_run_eq_pure _ _ s2 rfl (by decide) ?_
      refine RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.publicKey [true])) s2 rfl
        (by decide) ?_
      refine RepliesFitOn.query_of_run_eq_pure _ _ s3 rfl (by cases b <;> decide) ?_
      refine RepliesFitOn.query_of_run_eq_pure _ _ s4 rfl (by decide) ?_
      exact RepliesFitOn.query_of_run_eq_pure _ _ s4 rfl (by cases b <;> decide) (.pure _ _ _)
    exact hbranch e.aux.isEmpty
  · let f0 : PKEState := { secParam := e.secParam, decryptorCorrupt := false }
    have hs0' : (s0 : Option (List Bool × List Bool) × PKEState) = (none, f0) := by
      have hinit : (execMachine (fpke idPKEWord.validMsg idPKEWord.dummy).toProtocol
          (pkeSim idPKEWord) e.secParam ∅).init.eval = PMF.pure (none, f0) := by
        simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter,
          IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, f0]
      exact (PMF.mem_support_pure_iff _ _).mp (hinit ▸ hs0)
    cases hs0'
    simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
      wordDistEnv]
    have hbranch : ∀ b : Bool,
        RepliesFitOn (execMachine (fpke idPKEWord.validMsg idPKEWord.dummy).toProtocol
          (pkeSim idPKEWord) e.secParam ∅) WordInterface.empty pkeExecWire e.replyBound 12 oracle
          (wordDistBody b) (none, f0) sO := fun b => by
      dsimp only [wordDistBody, queryParty, queryAdv]
      let s1 : Option (List Bool × List Bool) × PKEState :=
        (none, { f0 with pending0 := some .keyGen })
      let f2 : PKEState := { f0 with pk := some [true], ready0 := some (.publicKey [true]) }
      let s2 : Option (List Bool × List Bool) × PKEState := (some ([true], [true]), f2)
      let s3 : Option (List Bool × List Bool) × PKEState :=
        (some ([true], [true]), { f2 with pending1 := some ([true], [b, true]) })
      let s4 : Option (List Bool × List Bool) × PKEState :=
        (some ([true], [true]),
          { f2 with ready1 := some (.ciphertext [false, false]),
                    table := [([false, false], [b, true])] })
      refine RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s1 rfl (by decide) ?_
      refine RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s2 rfl (by decide) ?_
      refine RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.publicKey [true])) s2 rfl
        (by decide) ?_
      refine RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s3 rfl (by cases b <;> decide) ?_
      refine RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s4 rfl (by decide) ?_
      exact RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.ciphertext [false, false])) s4 rfl
        (by decide) (.pure _ _ _)
    exact hbranch e.aux.isEmpty

private def eraseMsg (s : PKEState) : PKEState :=
  { s with
    pending1 := s.pending1.map fun p => (p.1, List.replicate p.2.length false)
    table := [] }

private def KeyInv (s : PKEState) : Prop :=
  s.decryptorCorrupt = false ∧ s.pending1 = none ∧
    (s.ready0 = some (.publicKey [true]) → s.pk = some [true] ∧ s.pending0 = none)

private def EncInv (s : PKEState) : Prop :=
  s.decryptorCorrupt = false ∧ s.pk = some [true] ∧ s.pending0 = none ∧
    (∀ pk' m, s.pending1 = some (pk', m) → pk' = [true])

private noncomputable def fpkeWordNetOracle (κ : ℕ) :
    RoutedNetQ 2 PKEInput PKEBackQ → StateT PKEState PMF (RoutedNetR PKEOutput PKEBackR) :=
  fun q s => Machine.closeEval (((corruptRouter ∅ (fpkeWord.toProtocol κ ∅)).handle (.inr q)).run s)

private theorem fpkeWordNetOracle_inl (κ : ℕ) (i : Fin 2) (x : PKEInput) (s : PKEState) :
    fpkeWordNetOracle κ (.inl (i, x)) s = PMF.pure (.inl none, s) := by
  dsimp only [fpkeWordNetOracle]
  rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty _)]
  erw [StateT.run_pure, Machine.closeEval_pure]; rfl

private theorem fpkeWordNetOracle_inr (κ : ℕ) (bq : PKEBackQ) (s : PKEState) :
    fpkeWordNetOracle κ (.inr bq) s =
      (fpkeWord.onBackdoor bq s).eval.map (fun p => (.inr p.1, p.2)) := by
  dsimp only [fpkeWordNetOracle]
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample]; rfl

private theorem fpkeWord_net_keyInv (κ : ℕ) (q : RoutedNetQ 2 PKEInput PKEBackQ) (s : PKEState)
    (hs : KeyInv s) (a) (s' : PKEState)
    (hm : (a, s') ∈ (fpkeWordNetOracle κ q s).support) :
    KeyInv s' := by
  rcases q with ⟨i, x⟩ | bq
  · rw [fpkeWordNetOracle_inl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ hs
  · rw [fpkeWordNetOracle_inr] at hm
    simp only [fpkeWord, fpke, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    obtain ⟨hdc, hp1, hr0⟩ := hs
    rw [hm.2]
    cases bq <;> simp only [PKEState.backdoor] <;> split <;> (try split_ifs) <;>
      simp_all [KeyInv]

private theorem fpkeWord_net_encInv (κ : ℕ) (q : RoutedNetQ 2 PKEInput PKEBackQ) (s : PKEState)
    (hs : EncInv s) :
    (∀ a s', (a, s') ∈ (fpkeWordNetOracle κ q s).support → EncInv s') ∧
    (fpkeWordNetOracle κ q s).map (fun p => (p.1, eraseMsg p.2)) =
      (fpkeWordNetOracle κ q (eraseMsg s)).map (fun p => (p.1, eraseMsg p.2)) := by
  obtain ⟨hdc, hpk, hp0, hp1⟩ := hs
  rcases q with ⟨i, x⟩ | bq
  · rw [fpkeWordNetOracle_inl, fpkeWordNetOracle_inl, PMF.pure_map, PMF.pure_map]
    refine ⟨fun _ _ h => ?_, by simp [eraseMsg, Option.map_map, Function.comp_def]⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact ⟨hdc, hpk, hp0, hp1⟩
  · rw [fpkeWordNetOracle_inr, fpkeWordNetOracle_inr]
    simp only [fpkeWord, fpke, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq]
    refine ⟨fun _ _ h => h.2 ▸ ?_, congrArg PMF.pure ?_⟩ <;>
      cases bq <;> simp only [PKEState.backdoor] <;> split <;> (try split_ifs) <;>
      simp_all [EncInv, eraseMsg, Function.comp_def]

private theorem fpkeWord_wordDist_sum_le_one
    (S : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) (κ : ℕ) :
    (exec fpkeWord.toProtocol S ∅ wordDistEnv κ []).eval true +
      (exec fpkeWord.toProtocol S ∅ wordDistEnv κ [true]).eval true ≤ 1 := by
  let M := execMachine fpkeWord.toProtocol S κ ∅
  let o : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT M.State PMF (PKEExecSpec q) :=
    fun q t => Machine.closeEval ((M.handle q).run t)
  let pref : ProbOracleComp PKEExecSpec (Option PKEOutput) := do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr .deliver0)
    queryParty 0 .poll
  let tail (b : Bool) : Option PKEOutput → ProbOracleComp PKEExecSpec Bool := fun pkOut =>
    if pkOut = some (.publicKey [true]) then do
      let _ ← queryParty 1 (.encrypt [true] [b, true])
      let _ ← queryAdv (.inr .deliver1)
      let ctOut ← queryParty 1 .poll
      pure (decide (ctOut = some (.ciphertext [b, true])))
    else pure false
  have hsplit : ∀ b : Bool,
      (exec fpkeWord.toProtocol S ∅ wordDistEnv κ (if b then [] else [true])).eval =
        (M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).bind fun x =>
          (ProbOracleComp.runWith o (tail b x.1) x.2).map Prod.fst := fun b => by
    rw [exec, Protocols.SSP.eval_run_eq_runWith]
    have hprog : wordDistEnv κ (if b then [] else [true]) = (pref >>= tail b) := by
      cases b <;> rfl
    rw [hprog, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun s0 => ?_)
    rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  have hprefInv : ∀ x ∈ (M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).support,
      KeyInv x.2.2 ∧
        (x.1 = some (.publicKey [true]) → x.2.2.ready0 = some (.publicKey [true])) := by
    intro ⟨pkOut, sS, sF⟩ hx
    obtain ⟨⟨sS0, sF0⟩, h0, hrun⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    have hf0 : sF0 = { secParam := κ, decryptorCorrupt := false } := by
      simp only [M, execMachine, Machine.comp, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fpkeWord, fpke, liftAdversary, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, Finset.notMem_empty, decide_false] at h0
      obtain ⟨_, _, hEq⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hEq)).2
    subst hf0
    dsimp only [pref, queryParty, queryAdv] at hrun
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hrun
    have hstep0 : o (.inl (0, .keyGen)) (sS0, { secParam := κ, decryptorCorrupt := false }) =
        PMF.pure (none, (sS0,
          { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen })) := by
      dsimp only [o, M]
      erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _),
        Machine.closeEval_map, Machine.closeEval_sample]
      change PMF.map (fun p : Option PKEOutput × PKEState => (p.1, sS0, p.2))
        (PMF.pure (none, { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen })) =
        _
      rw [PMF.pure_map]; rfl
    erw [hstep0, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hrun
    obtain ⟨⟨_, sS1, sF1⟩, hdel, hpoll⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrun
    have hki : KeyInv sF1 := by
      dsimp only [o, M] at hdel
      erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet] at hdel
      obtain ⟨⟨⟨_, _⟩, sF1'⟩, hs1, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hdel
      cases (Prod.mk.inj (Prod.mk.inj hEq).2).2
      exact ProbOracleComp.runWith_invariant (fpkeWordNetOracle κ) KeyInv (fpkeWord_net_keyInv κ)
        _ _ ⟨rfl, rfl, fun h => by cases h⟩ _ _ hs1
    have hpollEq : o (.inl (0, .poll)) (sS1, sF1) =
        PMF.pure (match sF1.ready0 with
          | none => none
          | some (.publicKey pk) => some (.publicKey pk)
          | some (.decryptTable c) => some (.plaintext (sF1.table.lookup c))
          | some (.plaintext m?) => some (.plaintext m?), (sS1, sF1)) := by
      dsimp only [o, M]
      erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _),
        Machine.closeEval_map, Machine.closeEval_sample]
      change PMF.map (fun p : Option PKEOutput × PKEState => (p.1, sS1, p.2))
        ((fpkeWord.onInput 0 .poll).run sF1).eval = _
      rcases hr : sF1.ready0 with _ | (_ | _ | _) <;>
        (simp only [fpkeWord, fpke, PKEState.input, StateT.run, hr, ↓reduceIte, ProbComp.eval_pure,
           PMF.pure_map]
         rfl)
    erw [ProbOracleComp.runWith_query, hpollEq] at hpoll
    have hpoll' : (pkOut, sS, sF) ∈ (PMF.pure (_, (sS1, sF1)) : PMF (_ × M.State)).support := hpoll
    obtain ⟨hpkOut, hstEq⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hpoll')
    obtain ⟨_, rfl⟩ := Prod.mk.inj hstEq
    refine ⟨hki, fun hEq => ?_⟩
    dsimp only at hEq
    rw [hpkOut] at hEq
    rcases hr : sF.ready0 with _ | (_ | _ | _)
    · simp only [hr, reduceCtorEq] at hEq
    · simp only [hr, Option.some.injEq, PKEOutput.publicKey.injEq] at hEq
      rw [hEq]
    · simp only [hr, Option.some.injEq, reduceCtorEq] at hEq
    · simp only [hr, Option.some.injEq, reduceCtorEq] at hEq
  have htailSum : ∀ x ∈ (M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).support,
      ((ProbOracleComp.runWith o (tail true x.1) x.2).map Prod.fst) true +
        ((ProbOracleComp.runWith o (tail false x.1) x.2).map Prod.fst) true ≤ 1 := by
    rintro ⟨pkOut, sS, sF⟩ hx
    obtain ⟨⟨hdc, hp1, hr0⟩, hpkR⟩ := hprefInv _ hx
    by_cases hpk : pkOut = some (.publicKey [true])
    · obtain ⟨hpkVal, hp0⟩ := hr0 (hpkR hpk)
      have hctEq : ∀ b : Bool,
          ((ProbOracleComp.runWith o (tail b pkOut) (sS, sF)).map Prod.fst) =
            (ProbOracleComp.runWith
              (fun q t => (fpkeWordNetOracle κ q t).map (fun p => (p.1, eraseMsg p.2)))
              (((S κ ∅).handle (.inr .deliver1)).run sS)
              (eraseMsg { sF with pending1 := some ([true], [false, true]) })).map
              fun y => decide (y.2.ready1 = some (.ciphertext [b, true])) := fun b => by
        simp only [tail, hpk, ↓reduceIte, queryParty, queryAdv]
        erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        have henc : o (.inl (1, .encrypt [true] [b, true])) (sS, sF) =
            PMF.pure (none, (sS, { sF with pending1 := some ([true], [b, true]) })) := by
          dsimp only [o, M]
          erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _),
            Machine.closeEval_map, Machine.closeEval_sample]
          change PMF.map (fun p : Option PKEOutput × PKEState => (p.1, sS, p.2))
            ((fpkeWord.onInput 1 (.encrypt [true] [b, true])).run sF).eval = _
          dsimp only at hp1
          simp only [fpkeWord, fpke, PKEState.input, StateT.run, hp1, one_ne_zero, ↓reduceIte,
            Option.isNone_none, Bool.and_self, ProbComp.eval_pure, PMF.pure_map]
          rfl
        erw [henc, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        have hpoll1 : ∀ st : M.State, o (.inl (1, .poll)) st = PMF.pure (st.2.ready1, st) :=
          fun ⟨sSa, sFa⟩ => by
            dsimp only [o, M]
            erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _),
              Machine.closeEval_map, Machine.closeEval_sample]
            change PMF.map (fun p : Option PKEOutput × PKEState => (p.1, sSa, p.2))
              ((fpkeWord.onInput 1 .poll).run sFa).eval = _
            simp only [fpkeWord, fpke, PKEState.input, StateT.run, one_ne_zero, ↓reduceIte,
              ProbComp.eval_pure, PMF.pure_map]
            rfl
        have hcont : ∀ st : M.State,
            (ProbOracleComp.runWith o (do
              let ctOut ← ProbOracleComp.query (Sum.inl (1, PKEInput.poll))
              pure (decide (ctOut = some (.ciphertext [b, true])))) st).map Prod.fst =
            PMF.pure (decide (st.2.ready1 = some (.ciphertext [b, true]))) := fun st => by
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hpoll1, PMF.pure_bind,
            ProbOracleComp.runWith_pure, PMF.pure_map]
        rw [PMF.map_bind]
        simp_rw [hcont]
        dsimp only [o, M]
        erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet, PMF.bind_map]
        have hInv : EncInv { sF with pending1 := some ([true], [b, true]) } :=
          ⟨hdc, hpkVal, hp0, fun _ _ h => by cases h; rfl⟩
        have hsim := congrArg (PMF.map fun y : (_ × _) × PKEState =>
            decide (y.2.ready1 = some (.ciphertext [b, true])))
          (ProbOracleComp.runWith_map_state_of_invariant
            (fpkeWordNetOracle κ)
            (fun q t => (fpkeWordNetOracle κ q t).map (fun p => (p.1, eraseMsg p.2)))
            eraseMsg EncInv (fun q t ht => (fpkeWord_net_encInv κ q t ht).1)
            (fun q t ht => (fpkeWord_net_encInv κ q t ht).2)
            (((S κ ∅).handle (.inr .deliver1)).run sS)
            { sF with pending1 := some ([true], [b, true]) } hInv)
        have herase : eraseMsg { sF with pending1 := some ([true], [b, true]) } =
            eraseMsg { sF with pending1 := some ([true], [false, true]) } := by cases b <;> rfl
        rw [herase] at hsim
        refine Eq.trans ?_ hsim
        erw [PMF.map_comp, PMF.map]; rfl
      rw [hctEq true, hctEq false]
      set ν := ProbOracleComp.runWith
        (fun q t => (fpkeWordNetOracle κ q t).map (fun p => (p.1, eraseMsg p.2)))
        (((S κ ∅).handle (.inr .deliver1)).run sS)
        (eraseMsg { sF with pending1 := some ([true], [false, true]) })
      rw [PMF.map_apply, PMF.map_apply, ← tsum_add]
      refine (tsum_le_tsum fun y => ?_).trans_eq ν.tsum_coe
      by_cases ht : y.2.ready1 = some (.ciphertext [true, true])
      · simp [ht]
      · by_cases hf : y.2.ready1 = some (.ciphertext [false, true]) <;> simp [ht, hf]
    · rw [show tail true pkOut = pure false from ite_eq_right hpk,
        show tail false pkOut = pure false from ite_eq_right hpk,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply]
      simp
  have hT := hsplit true; have hF := hsplit false
  simp only [↓reduceIte, Bool.false_eq_true] at hT hF
  rw [hT, hF, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine (tsum_le_tsum fun x => ?_).trans_eq
    ((M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).tsum_coe)
  by_cases hx : x ∈ (M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).support
  · rw [← mul_add]
    exact mul_le_of_le_one_right zero_le (htailSum x hx)
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul, zero_mul, add_zero]

private noncomputable abbrev wordDistDraw : Computational.Sampler :=
  fun _ => (fun b : Bool => if b then [] else [true]) <$> ProbComp.uniform Bool

private theorem idPKEWord_wordDist_advantage_ge_half
    (S : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) (n : ℕ) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (Computational.sampled (exec (pkeProtocol idPKEWord) (dummyAdversary 2 _ _) ∅
          wordDistEnv) wordDistDraw n)
        (Computational.sampled (exec fpkeWord.toProtocol S ∅ wordDistEnv) wordDistDraw n) := by
  have hReal : ∀ aux,
      (exec (pkeProtocol idPKEWord) (dummyAdversary 2 _ _) ∅ wordDistEnv n aux).eval =
        PMF.pure true := fun aux => by
    rw [exec_dummyAdversary, Protocols.SSP.eval_run_eq_runWith]
    let M := corruptRouter ∅ (pkeProtocol idPKEWord n ∅)
    let s0 : M.State := (⟨none, none, none, none, none⟩ : RealPKEState)
    have hinit : M.init.eval = PMF.pure s0 := by simp [M, s0, corruptRouter, pkeProtocol]
    change M.init.eval.bind _ = _
    rw [hinit, PMF.pure_bind]
    have hbranch : ∀ b : Bool,
        (ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t))
          (wordDistBody b) s0).map Prod.fst = PMF.pure true := fun b => by
      let s1 : M.State := (⟨none, some (.keyGen ([true], [true])), none, none, none⟩ : RealPKEState)
      let s2 : M.State := (⟨some ([true], [true]), none, some .keyReady, none, none⟩ : RealPKEState)
      let s3 : M.State :=
        (⟨some ([true], [true]), none, some .keyReady, some [b, true], none⟩ : RealPKEState)
      let s4 : M.State :=
        (⟨some ([true], [true]), none, some .keyReady, none, some (.ciphertext [b, true])⟩ :
          RealPKEState)
      have hr : ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t))
          (wordDistBody b) s0 = PMF.pure (true, s4) := by
        dsimp only [wordDistBody, queryParty, queryAdv]
        rw [runWith_machine_step _ _ s1 rfl, runWith_machine_step _ _ s2 rfl,
          runWith_machine_step _ _ (r := some (.publicKey [true])) s2 rfl]
        simp only [↓reduceIte]
        rw [runWith_machine_step _ _ s3 rfl, runWith_machine_step _ _ s4 rfl,
          runWith_machine_step _ _ s4 (r := some (.ciphertext [b, true])) rfl]
        simp only [decide_true]
        exact ProbOracleComp.runWith_pure _ true s4
      rw [hr, PMF.pure_map]
    exact hbranch aux.isEmpty
  have hR : Computational.sampled (exec (pkeProtocol idPKEWord) (dummyAdversary 2 _ _) ∅
      wordDistEnv) wordDistDraw n = PMF.pure true := by
    simp only [Computational.sampled, hReal, PMF.bind_const]
  have hI : (Computational.sampled (exec fpkeWord.toProtocol S ∅ wordDistEnv) wordDistDraw n)
      true ≤ 2⁻¹ := by
    simp only [Computational.sampled, wordDistDraw, ProbComp.eval_map, ProbComp.eval_uniform,
      PMF.bind_map, PMF.bind_apply, Function.comp_def, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, tsum_bool, ↓reduceIte, Bool.false_eq_true, ← mul_add]
    calc
      (2 : ℝ≥0∞)⁻¹ *
          ((exec fpkeWord.toProtocol S ∅ wordDistEnv n [true]).eval true +
            (exec fpkeWord.toProtocol S ∅ wordDistEnv n []).eval true)
        ≤ 2⁻¹ * 1 := mul_le_mul_right (by rw [add_comm]; exact fpkeWord_wordDist_sum_le_one S n) _
      _ = 2⁻¹ := mul_one _
  have hIreal : (Game.succProbability
      (Computational.sampled (exec fpkeWord.toProtocol S ∅ wordDistEnv) wordDistDraw n) : ℝ) ≤
      1 / 2 := by
    rw [Game.coe_succProbability]
    have hle := ENNReal.toReal_mono (by simp) hI
    simpa [one_div] using hle
  rw [← NNReal.coe_le_coe, Game.coe_advantage, hR, Game.coe_succProbability, PMF.pure_apply]
  simp only [↓reduceIte, ENNReal.toReal_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [abs_of_nonneg (by linarith)]
  linarith

-- 2. Simulator-independent UC separation on `idPKEWord`: rules out *every* simulator `S` against
--    `fpkeWord` (`¬ EmulatesOn`), and refutes `WordINDCCA2` directly through
--    `emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`.
example :
    ¬ Computational.EmulatesOn pkePartyPort pkeRealNetPort
      (pkeSourceProfile idPKEWord pkeRealNetPort) (pkeTargetProfile _ _)
      (pkeProtocol idPKEWord) fpkeWord.toProtocol ∧
    ¬ Encryption.WordINDCCA2 idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt := by
  have hDraw : IsPPTOn encUnary encBits wordDistDraw :=
    (isPPTOn_uniform_bool encUnary).map (ComputableInPolyTime.of_finite _)
  have hNotEmul : ¬ Computational.EmulatesOn pkePartyPort pkeRealNetPort
      (pkeSourceProfile idPKEWord pkeRealNetPort) (pkeTargetProfile _ _)
      (pkeProtocol idPKEWord) fpkeWord.toProtocol := by
    intro hEmul
    obtain ⟨S, hWit⟩ := hEmul (dummyAdversary 2 _ _)
      ⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩
    have hNeg := hWit.close ∅ wordDistEnv
      ⟨wordDistEnv_isPPT, fun _ => ⟨adversaryCap_dummy _ ∅, wordDistEnv_replyFit⟩⟩
      wordDistDraw hDraw
    exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      (negligible_of_le hNeg (idPKEWord_wordDist_advantage_ge_half S))
  exact ⟨hNotEmul, fun hCCA => hNotEmul (emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters
    idPKEWord_isPPT.keyGen idPKEWord_isPPT.encrypt idPKEWord_isPPT.decrypt
    idPKEWord_correct hCCA pkeRealNetPort)⟩

/-! ### 3. Concrete `cramerShoupWordPKEScheme` checks and headline signature pin on `d23` -/

private noncomputable def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- 3. Unconditional concrete `cramerShoupWordPKEScheme` checks on `d23`: valid/invalid messages,
--    positive and negative `validPair`, malformed empty-ciphertext rejection, and `IsPPT`/
--    `LeakagePPT`/`Correct`.
example (pk sk : List Bool) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
      (fun _ => 1)
    E.validMsg 0 (1 : ℕ).bits = true ∧
    E.validMsg 0 (2 : ℕ).bits = true ∧
    E.validMsg 0 (5 : ℕ).bits = false ∧
    E.validPair 0 pk (1 : ℕ).bits (2 : ℕ).bits = true ∧
    E.validPair 0 pk (1 : ℕ).bits (5 : ℕ).bits = false ∧
    E.decrypt 0 sk [] = none ∧
    E.IsPPT ∧ E.LeakagePPT ∧ E.Correct := by
  have h1 : schnorrDecodableGroups.isElem (d23, (1 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h2 : schnorrDecodableGroups.isElem (d23, (2 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h5 : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have hct : (PrimeOrderGroupFamily.encCramerShoupCiphertextWords
      (PrimeOrderGroupFamily.decodeCramerShoupCiphertextWords []) == []) = false := by decide
  have hH : ComputableInPolyTime (fun _ : schnorrDecodableGroups.withKey.Desc × List Bool => [])
      (encProd schnorrDecodableGroups.withKey.encDesc encBits) encBits := .const []
  have hd : ComputableInPolyTime (fun _ : ℕ => d23) encUnary schnorrDecodableGroups.encDesc :=
    .const d23
  have hkl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  refine ⟨h1, h2, h5, ?_, ?_, ?_,
    cramerShoupWordPKEScheme_isPPT hH hd hkl,
    cramerShoupWordPKEScheme_leakagePPT _ _ hd,
    cramerShoupWordPKEScheme_correct _ _ _ _⟩
  · simp only [WordPKEScheme.validPair, cramerShoupWordPKEScheme, h1, h2, beq_self_eq_true,
      Bool.and_self]
  · simp only [WordPKEScheme.validPair, cramerShoupWordPKEScheme, h1, h5, Bool.and_false,
      Bool.false_and]
  · simp only [cramerShoupWordPKEScheme, DecodablePrimeOrderGroupFamily.cramerShoupDecryptOpt,
      PrimeOrderGroupFamily.cramerShoupDecryptOpt, PrimeOrderGroupFamily.cramerShoupADDecryptOpt,
      PrimeOrderGroupFamily.decodeCramerShoup, hct, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

-- Neither security assumption holds for this fixture.
example : ¬ schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun _ => PMF.pure d23) :=
  PrimeOrderGroupFixture.not_ddh_const _ d23

open PrimeOrderGroupFamily in
example : ¬ CollisionResistantForOn (encProd schnorrDecodableGroups.encDesc encBits)
      (fun _ => (ProbComp.eval (BitString.sampleList 1)).map fun hk => (d23, hk))
      (fun (p : schnorrDecodableGroups.Desc × List Bool) x =>
        (ofBits ((fun _ : (schnorrDecodableGroups.Desc × List Bool) × List Bool => []) (p, x)) :
          ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1) := by
  let x := encBits4 ((1 : ℕ).bits, (1 : ℕ).bits, (1 : ℕ).bits, [])
  let y := encBits4 ((2 : ℕ).bits, (1 : ℕ).bits, (1 : ℕ).bits, [])
  have h1 : schnorrDecodableGroups.isElem (d23, (1 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h2 : schnorrDecodableGroups.isElem (d23, (2 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have hxy : x ≠ y := fun he =>
    (by decide : (1 : ℕ).bits ≠ (2 : ℕ).bits) (congrArg Prod.fst (encBits4.injective he))
  have hcol (n : ℕ) (k : List Bool) : isCollisionFor
      (fun (p : schnorrDecodableGroups.Desc × List Bool) _ =>
        (ofBits [] : ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1) n (d23, k) x y = true := by
    refine isCollisionFor_eq_true_iff.mpr ⟨?_, ?_, hxy, rfl⟩
    · simpa [x, isCramerShoupHashInput, decodeBits4_encBits4] using h1
    · simpa [y, isCramerShoupHashInput, decodeBits4_encBits4, h2] using h1
  refine not_collisionResistantForOn_of_le_succProbability one_ne_zero
    (fun _ _ => pure (x, y)) (ComputableInPolyTime.const (x, y)).isPPTOn fun n => ?_
  simp only [collisionGameFor, Game.withSetup, collisionExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind, Function.comp_def,
    hcol, PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one,
    le_refl]

-- 4. Strict-client signature pin for `emulatesOn_cramerShoup_admissibleTesters` on `d23`:
--    discharges `hH`, `hd`, and `hkeyLen` concretely; `d23` is a fixed concrete prime-order group
--    fixture where `hDDH` is refuted by `PrimeOrderGroupFixture.not_ddh_const`, so this example
--    pins only the public theorem signature and efficiency-premise wiring.
example
    (hDDH : schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun _ => PMF.pure d23))
    (hCR : CollisionResistantForOn (encProd schnorrDecodableGroups.encDesc encBits)
      (fun _ => (ProbComp.eval (BitString.sampleList 1)).map fun hk => (d23, hk))
      (fun (p : schnorrDecodableGroups.Desc × List Bool) x =>
        (ofBits ((fun _ : (schnorrDecodableGroups.Desc × List Bool) × List Bool => []) (p, x)) :
          ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1)) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
      (fun _ => 1)
    Computational.EmulatesOn pkePartyPort pkeRealNetPort
      (pkeSourceProfile E pkeRealNetPort) (pkeTargetProfile _ _)
      (pkeProtocol E)
      (fpke (fun _ x => schnorrDecodableGroups.isElem (d23, x))
        (fun _ _ => schnorrDecodableGroups.encode d23
          (schnorrDecodableGroups.generator d23))).toProtocol :=
  emulatesOn_cramerShoup_admissibleTesters (.const []) (.const d23) (.const 1)
    hDDH hCR pkeRealNetPort

/-! ### 4. Concrete `UCPKE.Concrete` transfer clients (`hops ≥ 1`) -/

private theorem lowerWith_query_isQueryBounded
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (L : ℕ) :
    (ProbOracleComp.lowerWith pkeExecWire L
      (ProbOracleComp.query (spec := PKEExecSpec) q)).IsQueryBounded 1 := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query]
  exact (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem lowerWith_seq_isQueryBounded
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) {k : PKEExecSpec q → ProbOracleComp
      PKEExecSpec Bool} {L m : ℕ}
    (hk : ∀ r, (ProbOracleComp.lowerWith pkeExecWire L (k r)).IsQueryBounded m) :
    (ProbOracleComp.lowerWith pkeExecWire L
      (ProbOracleComp.query (spec := PKEExecSpec) q >>= k)).IsQueryBounded (m + 1) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  exact ((lowerWith_query_isQueryBounded q L).bind hk).mono (by omega)

private theorem pkeSavedCoinWithin_dummy_of_replyFit {E : WordPKEScheme} {Z : ProbeEnv}
    (hZ : Z.IsPPT pkePartyPort pkeRealNetPort)
    (hFit : PKEReplyFit E ∅ (absorbAdversary ∅ (dummyAdversary 2 _ _) Z))
    (draw : Computational.Sampler) {hops : ℕ}
    (hqb : ∀ L κ aux, ((absorbAdversary ∅ (dummyAdversary 2 _ _) Z κ aux).lowerWith
      pkeExecWire L).IsQueryBounded hops)
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ)
    (hdecSat : ∀ keys, keys ∈ (E.keyGen κ).eval.support → ∀ c,
      (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    PKESavedCoinWithin E ∅ (dummyAdversary 2 _ _) draw
      (fun _ (_ : Unit) _ => True) (fun _ _ => ()) (fun _ _ => hops) κ () Z := by
  intro _
  obtain ⟨⟨LR, hLR, hfitR⟩, ⟨LI, hLI, hfitI⟩⟩ := hFit
  let LH : ℕ → List Bool → ℕ := fun κ' aux => max (LR ⟨κ', 0, aux⟩) (LI ⟨κ', 0, aux⟩)
  have hZ' : (absorbAdversary ∅ (dummyAdversary 2 _ _) Z).IsPPT pkePartyPort pkeRealNetPort := by
    simpa only [absorbAdversary_dummy] using hZ
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (⟨p.1, LH p.1 p.2, p.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by
    dsimp only [LH]
    polytime
  have hprog : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p => (absorbAdversary ∅ (dummyAdversary 2 _ _) Z p.1 p.2).lowerWith
        pkeExecWire (LH p.1 p.2)) :=
    hZ'.preprocess (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => ⟨p.1, LH p.1 p.2, p.2⟩) hprep
  obtain ⟨k, Control, _, machine, cm, dm, _, hsaved⟩ := hprog.exists_savedCoins
  exact ⟨LH κ, fun κ' aux => cm * ((encProd encUnary encBits (κ', aux)).length + 1) ^ dm, decBound,
    k, Control, machine,
    fun aux _ s0 hs0 => (hfitR ⟨κ, 0, aux⟩ Unit (fun q => q.1.elim) () s0 hs0).mono_cap
      (Nat.le_max_left _ _),
    fun aux _ s0 hs0 => (hfitI ⟨κ, 0, aux⟩ Unit (fun q => q.1.elim) () s0 hs0).mono_cap
      (Nat.le_max_right _ _),
    fun aux _ => hsaved (κ, aux), fun aux _ => hqb (LH κ aux) κ aux, hdecSat, trivial⟩

-- 5. Positive concrete UC PKE client on the 7-query `emptyRoundTripEnv` (`trivialPKE`, `hops = 7`):
--    exercises `pkeProtocol_corruptDecryptor_indistinguishableWithin` (`C = {0}`, `{0, 1}`) and
--    `pkeProtocol_indistinguishableWithin_of_reduction_within` (`C = ∅`, `PKESavedCoinWithin`).
example (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) {0}
          emptyRoundTripEnv) (fun _ => pure []) κ)
        (Computational.sampled (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
          (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) {0} emptyRoundTripEnv)
          (fun _ => pure []) κ) = 0 ∧
      Game.advantage
          (Computational.sampled (exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) {0, 1}
            emptyRoundTripEnv) (fun _ => pure []) κ)
          (Computational.sampled (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
            (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) {0, 1} emptyRoundTripEnv)
            (fun _ => pure []) κ) = 0 ∧
      Game.advantage
          (Computational.sampled (exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) ∅
            emptyRoundTripEnv) (fun _ => pure []) κ)
          (Computational.sampled (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
            (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) ∅ emptyRoundTripEnv)
            (fun _ => pure []) κ) = 0 := by
  have h0 := pkeProtocol_corruptDecryptor_indistinguishableWithin trivialPKE
    (dummyAdversary 2 _ _) (C := {0}) (by decide) (fun _ => pure [])
    (fun _ (_ : Unit) _ => True) κ () emptyRoundTripEnv trivial
  have h01 := pkeProtocol_corruptDecryptor_indistinguishableWithin trivialPKE
    (dummyAdversary 2 _ _) (C := {0, 1}) (by decide) (fun _ => pure [])
    (fun _ (_ : Unit) _ => True) κ () emptyRoundTripEnv trivial
  have hqb : ∀ L κ' aux, ((absorbAdversary ∅ (dummyAdversary 2 _ _) emptyRoundTripEnv κ'
      aux).lowerWith pkeExecWire L).IsQueryBounded 7 := fun L _ _ => by
    simp only [absorbAdversary_dummy, emptyRoundTripEnv, queryParty, queryAdv]
    refine lowerWith_seq_isQueryBounded _ fun _ =>
      lowerWith_seq_isQueryBounded _ fun _ =>
        lowerWith_seq_isQueryBounded _ fun _ =>
          lowerWith_seq_isQueryBounded _ fun _ =>
            lowerWith_seq_isQueryBounded _ fun _ =>
              lowerWith_seq_isQueryBounded _ fun _ =>
                lowerWith_seq_isQueryBounded _ fun _ => ?_
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    exact OracleComp.IsCostBounded.pure _ 0
  have hW := pkeSavedCoinWithin_dummy_of_replyFit emptyRoundTripEnv_isPPT emptyRoundTripEnv_replyFit
    (fun _ => pure []) hqb (fun _ _ => 10) κ
    (fun _ _ _ => by simp [trivialPKE, encSilentOption, encOption, encBits])
  have hCCA : Game.IndistinguishableWithin
      (fun adv n => (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv false n).eval)
      (fun adv n => (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv true n).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := fun n _ adv _ => by
    have heq : (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv false n).eval =
      (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv true n).eval := rfl
    dsimp only
    rw [heq, Game.advantage_self]
  have hEmpty := pkeProtocol_indistinguishableWithin_of_reduction_within (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) trivialPKE_correct (dummyAdversary 2 _ _) ∅ (fun _ => pure []) hCCA
    (fun _ _ => ()) (fun _ _ => 7) κ () emptyRoundTripEnv hW
  simp only [Finset.notMem_empty, ↓reduceIte, mul_zero] at hEmpty
  exact ⟨le_antisymm h0 zero_le, le_antisymm h01 zero_le, le_antisymm hEmpty zero_le⟩

-- 6. Negative concrete `fpkeWord` separation client on the 6-query `wordDistEnv` (`idPKEWord`,
--    `C = ∅`, `hops = 6`): applies
--    `pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within` with non-vacuous
--    `εCCA = 1 / 32` (`dyadicSize 6 * (1 / 32) ≤ 14 / 32 < 1 / 2`) to refute concrete
--    `1 / 32`-1CCA security of `idPKEWord`.
example :
    ¬ Game.IndistinguishableWithin
        (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          encBits idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt adv false κ).eval)
        (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          encBits idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt adv true κ).eval)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 32 : ℝ≥0)) := by
  intro hCCA
  have hqb : ∀ L κ' aux, ((absorbAdversary ∅ (dummyAdversary 2 _ _) wordDistEnv κ'
      aux).lowerWith pkeExecWire L).IsQueryBounded 6 := fun L _ aux => by
    simp only [absorbAdversary_dummy, wordDistEnv, wordDistBody, queryParty, queryAdv]
    refine lowerWith_seq_isQueryBounded _ fun _ =>
      lowerWith_seq_isQueryBounded _ fun _ =>
        lowerWith_seq_isQueryBounded _ fun pkOut => ?_
    by_cases hpk : pkOut = some (.publicKey [true])
    · simp only [hpk, ↓reduceIte]
      refine lowerWith_seq_isQueryBounded _ fun _ =>
        lowerWith_seq_isQueryBounded _ fun _ =>
          lowerWith_seq_isQueryBounded _ fun _ => ?_
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact OracleComp.IsCostBounded.pure _ 0
    · simp only [hpk, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact OracleComp.IsCostBounded.pure _ 3
  have hE : WordPKEScheme.mk idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt
      (fun _ _ => true) (fun _ m => List.replicate m.length false) = idPKEWord := rfl
  have hW := pkeSavedCoinWithin_dummy_of_replyFit wordDistEnv_isPPT wordDistEnv_replyFit
    wordDistDraw hqb (fun _ c => (encSilentOption encBits (some c)).length) 0
    (fun _ _ _ => le_rfl)
  have hle := pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within
    (keyGen := idPKEWord.keyGen) (encrypt := idPKEWord.encrypt) (decrypt := idPKEWord.decrypt)
    (hE.symm ▸ idPKEWord_correct) (dummyAdversary 2 _ _) ∅ wordDistDraw hCCA (fun _ _ => ())
    (fun _ _ => 6) 0 () wordDistEnv (hE.symm ▸ hW)
  dsimp only at hle
  rw [hE] at hle
  simp only [Finset.notMem_empty, ↓reduceIte] at hle
  have hHalf := idPKEWord_wordDist_advantage_ge_half
    (compSim (pkeSim idPKEWord) (dummyAdversary 2 _ _)) 0
  have hdy : (dyadicSize 6 : ℝ≥0) ≤ 14 := by exact_mod_cast dyadicSize_le 6
  have hlt : (dyadicSize 6 : ℝ≥0) * (1 / 32 : ℝ≥0) < (1 / 2 : ℝ≥0) := by
    calc (dyadicSize 6 : ℝ≥0) * (1 / 32 : ℝ≥0)
        ≤ 14 * (1 / 32 : ℝ≥0) := mul_le_mul_of_nonneg_right hdy zero_le
      _ < (1 / 2 : ℝ≥0) := by norm_num
  exact not_lt_of_ge (hHalf.trans hle) hlt

end CslibFrontierTests.Crypto.UCPKERealize
