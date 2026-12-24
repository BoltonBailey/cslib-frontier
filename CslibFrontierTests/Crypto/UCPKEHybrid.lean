/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Reduction
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# UC PKE hybrid and reduction tests
-/

/-!
## Tests for UCPKE Hybrid Execution, Profile Admission, and Collision Semantics

This regression suite imports `UCPKE.Hybrid` via ordinary imports and exercises:

1. **Private deterministic fixture (`idPKE`)**: used as a correctness and profile-admission witness
   (not an IND-CCA2 witness).
2. **Hybrid execution, profile admission, and first-write-wins collision**: separates real
   `pkeProtocol idPKE` and `hybridMachine idPKE 0` from `hybridMachine idPKE 1`, verifies
   non-vacuous simulator-independent admission of `probeEnv` at `C = ∅` via source-side
   `Computational.ProtocolCap` on `pkeProtocol idPKE` (without unfolding `hybridMachine` or
   depending on `pkeSim`), checks `C = {1}` sealed-coin black-box port corruption (and `fpke`
   corrupt-encryptor masking), and checks first-write-wins ciphertext collision on
   `hybridMachine idPKE 2`.
-/

namespace CslibFrontierTests.Crypto.UCPKEHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Private correctness and profile-admission fixture -/

private def idPKE : WordPKEScheme where
  keyGen _ := pure ([true], [true])
  encrypt _ _ m := pure m
  decrypt _ _ c := some c
  validMsg _ _ := true
  dummy _ _ := []

/-! ### 2. Multi-step hybrid check, profile admission, and collision regression -/

private abbrev ProbeEnv :=
  Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)

private def probeEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 0 .poll
  let _ ← queryParty 1 (.encrypt [true] [true, false])
  let _ ← queryAdv (.inr .deliver1)
  let ctOut ← queryParty 1 .poll
  pure (decide (ctOut = some (.ciphertext [true, false])))

/-- Concrete execution separates real `pkeProtocol idPKE` and `hybridMachine idPKE 0` (returning
`true`) from `hybridMachine idPKE 1` (which encrypts the dummy `[]`, returning `false`). -/
example (κ : ℕ) (z : List Bool) :
    (exec (pkeProtocol idPKE) (dummyAdversary 2 _ _) ∅ probeEnv κ z).eval = PMF.pure true ∧
    ((corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z)).eval = PMF.pure true ∧
    ((corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z)).eval = PMF.pure false := by
  have hr : (exec (pkeProtocol idPKE) (dummyAdversary 2 _ _) ∅ probeEnv κ z).eval =
      PMF.pure true := by
    rw [exec_dummyAdversary]
    have hprog : (corruptRouter ∅ (pkeProtocol idPKE κ ∅)).run (probeEnv κ z) = pure true := rfl
    rw [hprog, ProbComp.eval_pure]
  have h0 : ((corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z)).eval =
      PMF.pure true := by
    have hprog : (corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z) = pure true := rfl
    rw [hprog, ProbComp.eval_pure]
  have h1 : ((corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z)).eval =
      PMF.pure false := by
    have hprog : (corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z) =
        pure false := rfl
    rw [hprog, ProbComp.eval_pure]
  exact ⟨hr, h0, h1⟩

private theorem probeEnv_isPPT : probeEnv.IsPPT pkePartyPort pkeRealNetPort := by
  have hb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  let step (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (e : EnvParam) :=
    ProbOracleComp.lowerWith pkeExecWire e.replyBound
      (ProbOracleComp.query (spec := execSpec 2 PKEInput PKEOutput _ _) q)
  have hStep (q) : IsOraclePPTOn (Operation := pkeExecWire.Channel) encEnvParam
      (pkeExecWire.reply q) (step q) :=
    IsOraclePPTOn.iff_encoded.mpr <|
      pkeExecWire.isOraclePPTOn_lowerWith_query (query := fun _ : EnvParam => q)
        (limit := EnvParam.replyBound) (.const _) (.const _) hb
  have seq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
      {f : EnvParam → FunctionOracleComp pkeExecWire.Channel α}
      {g : EnvParam → FunctionOracleComp pkeExecWire.Channel β}
      (hf : IsOraclePPTOn encEnvParam eA f) (hg : IsOraclePPTOn encEnvParam eB g) :
      IsOraclePPTOn encEnvParam eB (fun e => f e >>= fun _ => g e) :=
    hf.bind_with (hg.preprocess (ComputableInPolyTime.fst encEnvParam eA))
  have hPoll := (hStep (.inl (1, .poll))).map
    (show ComputableInPolyTime (fun r => decide (r = some (PKEOutput.ciphertext [true, false])))
        pkePartyPort.reply encBool from
      ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.ciphertext [true, false]))))
  have hAll := seq (hStep (.inl (0, .keyGen))) (seq (hStep (.inr (.inr .deliver0)))
    (seq (hStep (.inl (0, .poll))) (seq (hStep (.inl (1, .encrypt [true] [true, false])))
      (seq (hStep (.inr (.inr .deliver1))) hPoll))))
  refine hAll.congr fun e _ oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  simp only [step, probeEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query,
    map_eq_bind_pure_comp]
  rfl

private theorem probeEnv_protocolCap :
    Computational.ProtocolCap pkePartyPort pkeNetPort (pkeProtocol idPKE)
      (dummyAdversary 2 _ _) ∅ probeEnv := by
  refine ⟨fun _ => 10, .const 10, fun e State oracle sO s0 hs0 => ?_⟩
  have hs0' : (s0 : RealPKEState) = ⟨none, none, none, none, none⟩ :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  cases hs0'
  simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
    probeEnv, queryParty, queryAdv]
  let s1 : RealPKEState := ⟨none, some (.keyGen ([true], [true])), none, none, none⟩
  let s2 : RealPKEState := ⟨some ([true], [true]), none, some .keyReady, none, none⟩
  let s3 : RealPKEState := { s2 with pending1 := some [true, false] }
  let s4 : RealPKEState := { s2 with ready1 := some (.ciphertext [true, false]) }
  exact RepliesFitOn.query_of_run_eq_pure _ _ s1 rfl (by decide)
    (RepliesFitOn.query_of_run_eq_pure _ _ s2 rfl (by decide)
      (RepliesFitOn.query_of_run_eq_pure _ _ s2 rfl (by decide)
        (RepliesFitOn.query_of_run_eq_pure _ _ s3 rfl (by decide)
          (RepliesFitOn.query_of_run_eq_pure _ _ s4 rfl (by decide)
            (RepliesFitOn.query_of_run_eq_pure _ _ s4 rfl (by decide) (.pure _ _ _))))))

/-- Non-vacuous simulator-independent admission of `dummyAdversary` and `probeEnv` at `C = ∅`. -/
example :
    (pkeSourceProfile idPKE pkeRealNetPort).Eligible pkeRealNetPort (dummyAdversary 2 _ _) ∧
    (pkeSourceProfile idPKE pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 _ _) ∅ probeEnv := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩, probeEnv_isPPT,
    fun _ => ⟨?_, probeEnv_protocolCap⟩⟩
  apply Computational.ReplyCap.of_global
  exact (Machine.isReplyBounded_id (WordInterface.net pkeRealNetPort)).liftRight

private def corruptEncProbeEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 0 .poll
  let _ ← queryAdv (.inl (1, .encrypt [true] [true, false]))
  let _ ← queryAdv (.inr .deliver1)
  let ctOut ← queryAdv (.inl (1, .poll))
  pure (decide (ctOut = .inl (some (.ciphertext [true, false]))))

/-- `C = {1}` sealed-coin black-box port corruption witness: `corruptRouter {1}` routes party `1`'s
encryption and poll through the adversary port; `pkeProtocol idPKE` and `hybridMachine idPKE 0`
return `true` (encrypting `[true, false]` with sealed coins), while `hybridMachine idPKE 1` and
`fpke` + `pkeSim idPKE` mask the corrupt encryptor's message to `dummy = []` under the registered
key `[true]`, returning `false`. -/
example (κ : ℕ) (z : List Bool) :
    (exec (pkeProtocol idPKE) (dummyAdversary 2 _ _) {1} corruptEncProbeEnv κ z).eval =
      PMF.pure true ∧
    ((corruptRouter {1} (hybridMachine idPKE 0 κ {1})).run (corruptEncProbeEnv κ z)).eval =
      PMF.pure true ∧
    ((corruptRouter {1} (hybridMachine idPKE 1 κ {1})).run (corruptEncProbeEnv κ z)).eval =
      PMF.pure false ∧
    (exec (fpke idPKE.validMsg idPKE.dummy).toProtocol
      (compSim (pkeSim idPKE) (dummyAdversary 2 _ _)) {1} corruptEncProbeEnv κ z).eval =
      PMF.pure false := by
  have hr : (exec (pkeProtocol idPKE) (dummyAdversary 2 _ _) {1} corruptEncProbeEnv κ z).eval =
      PMF.pure true := by
    rw [exec_dummyAdversary]
    have hprog : (corruptRouter {1} (pkeProtocol idPKE κ {1})).run (corruptEncProbeEnv κ z) =
        pure true := rfl
    rw [hprog, ProbComp.eval_pure]
  have h0 : ((corruptRouter {1} (hybridMachine idPKE 0 κ {1})).run (corruptEncProbeEnv κ z)).eval =
      PMF.pure true := by
    have hprog : (corruptRouter {1} (hybridMachine idPKE 0 κ {1})).run (corruptEncProbeEnv κ z) =
        pure true := rfl
    rw [hprog, ProbComp.eval_pure]
  have h1 : ((corruptRouter {1} (hybridMachine idPKE 1 κ {1})).run (corruptEncProbeEnv κ z)).eval =
      PMF.pure false := by
    have hprog : (corruptRouter {1} (hybridMachine idPKE 1 κ {1})).run (corruptEncProbeEnv κ z) =
        pure false := rfl
    rw [hprog, ProbComp.eval_pure]
  have hi : (exec (fpke idPKE.validMsg idPKE.dummy).toProtocol
      (compSim (pkeSim idPKE) (dummyAdversary 2 _ _)) {1} corruptEncProbeEnv κ z).eval =
      PMF.pure false := by
    rw [exec_compSim, absorbAdversary_dummy, exec, Protocols.SSP.eval_run_eq_runWith]
    let M := execMachine (fpke idPKE.validMsg idPKE.dummy).toProtocol (pkeSim idPKE) κ {1}
    let o := fun q (t : M.State) => Machine.closeEval ((M.handle q).run t)
    have step : ∀ (q) (s : M.State) {r} (s' : M.State) {k : _ → ProbOracleComp _ Bool},
        (M.handle q).run s = pure (r, s') →
        ProbOracleComp.runWith o (ProbOracleComp.query q >>= k) s =
          ProbOracleComp.runWith o (k r) s' := fun q s r s' k hq => by
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      dsimp only [o]; rw [hq, Machine.closeEval_pure, PMF.pure_bind]
    let f0 : PKEState := { secParam := κ, decryptorCorrupt := false }
    let s0 : M.State := (none, f0)
    have hinit : M.init.eval = PMF.pure s0 := by
      simp [M, s0, f0, execMachine, Machine.comp, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim]
    change M.init.eval.bind _ = _
    rw [hinit, PMF.pure_bind]
    let s1 : M.State := (none, { f0 with pending0 := some .keyGen })
    let f2 : PKEState := { f0 with pk := some [true], ready0 := some (.publicKey [true]) }
    let s2 : M.State := (some ([true], [true]), f2)
    let s3 : M.State :=
      (some ([true], [true]), { f2 with pending1 := some ([true], [true, false]) })
    let s4 : M.State := (some ([true], [true]),
      { f2 with ready1 := some (.ciphertext []), table := [([], [true, false])] })
    have hrun : ProbOracleComp.runWith o (corruptEncProbeEnv κ z) s0 =
        PMF.pure (false, s4) := by
      dsimp only [corruptEncProbeEnv, queryParty, queryAdv]
      rw [step _ _ (r := none) s1 rfl, step _ _ (r := Sum.inr ()) s2 rfl,
        step _ _ (r := some (.publicKey [true])) s2 rfl, step _ _ (r := Sum.inl none) s3 rfl,
        step _ _ (r := Sum.inr ()) s4 rfl,
        step _ _ (r := Sum.inl (some (.ciphertext []))) s4 rfl]
      exact ProbOracleComp.runWith_pure o false s4
    rw [hrun, PMF.pure_map]
  exact ⟨hr, h0, h1, hi⟩

private def collisionEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 1 (.encrypt [true] [true])
  let _ ← queryAdv (.inr .deliver1)
  let _ ← queryParty 1 (.encrypt [true] [false, true])
  let _ ← queryAdv (.inr .deliver1)
  let _ ← queryParty 0 (.decrypt [])
  let _ ← queryAdv (.inr .deliver0)
  let decOut ← queryParty 0 .poll
  pure (decide (decOut = some (.plaintext (some [true]))))

/-- First-write-wins ciphertext collision on `hybridMachine idPKE 2`: both `[true]` and
`[false, true]` map to colliding dummy ciphertext `[]`, and decrypting `[]` returns the first
plaintext `some [true]`. -/
example (κ : ℕ) (z : List Bool) :
    ((corruptRouter ∅ (hybridMachine idPKE 2 κ ∅)).run (collisionEnv κ z)).eval =
      PMF.pure true := by
  let M := corruptRouter ∅ (hybridMachine idPKE 2 κ ∅)
  let o := fun q (t : M.State) => Machine.closeEval ((M.handle q).run t)
  have step : ∀ (q) (s : M.State) {r} (s' : M.State) {k : _ → ProbOracleComp _ Bool},
      (M.handle q).run s = pure (r, s') →
      ProbOracleComp.runWith o (ProbOracleComp.query q >>= k) s =
        ProbOracleComp.runWith o (k r) s' := by
    intro q s r s' k hq
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    dsimp only [o]
    rw [hq, Machine.closeEval_pure, PMF.pure_bind]
  change (M.run (collisionEnv κ z)).eval = PMF.pure true
  rw [Protocols.SSP.eval_run_eq_runWith]
  let s0 : M.State := ({} : HybridPKEState)
  change (PMF.pure s0).bind (fun s =>
    (ProbOracleComp.runWith o (collisionEnv κ z) s).map Prod.fst) = PMF.pure true
  rw [PMF.pure_bind]
  let s1 : M.State := ({ pending0 := some .keyGen } : HybridPKEState)
  let s2h : HybridPKEState := { keys := some ([true], [true]), ready0 := some (.publicKey [true]) }
  let s2 : M.State := s2h
  let s3 : M.State := ({ s2h with pending1 := some ([true], [true]) } : HybridPKEState)
  let s4h : HybridPKEState := { s2h with
    ready1 := some (.ciphertext []), table := [([], [true])], encCount := 1 }
  let s4 : M.State := s4h
  let s5 : M.State := ({ s4h with pending1 := some ([true], [false, true]) } : HybridPKEState)
  let s6h : HybridPKEState := { s4h with encCount := 2 }
  let s6 : M.State := s6h
  let s7 : M.State := ({ s6h with pending0 := some (.decrypt []) } : HybridPKEState)
  let s8 : M.State := ({ s6h with ready0 := some (.decryptTable []) } : HybridPKEState)
  have hrun : ProbOracleComp.runWith o (collisionEnv κ z) s0 = PMF.pure (true, s8) := by
    dsimp only [collisionEnv, queryParty, queryAdv]
    rw [step _ _ s1 rfl, step _ _ s2 rfl, step _ _ s3 rfl, step _ _ s4 rfl, step _ _ s5 rfl,
      step _ _ s6 rfl, step _ _ s7 rfl, step _ _ s8 rfl,
      step _ _ s8 (r := some (.plaintext (some [true]))) rfl]
    exact ProbOracleComp.runWith_pure o true s8
  rw [hrun, PMF.pure_map]


end CslibFrontierTests.Crypto.UCPKEHybrid

/-!
## Client checks for `UCPKE` saved-coin 1CCA reduction (`Replay`, `Adversary`, `Reduction`)

Exercises through public exports alone:

1. `WordPKEScheme.validPair`, `WordPKEScheme.LeakagePPT`, `WordPKEScheme.validPair_dummy`, and
   `WordPKEScheme.IsPPT` on a concrete deterministic scheme with non-trivial emptiness leakage
   (both an admissible dummy pair and a rejected mismatched pair).
2. `map_fst_run_interpret_splitFullOracle` on a concrete two-query deterministic oracle tree that
   logs a prefix reply, triggers at query two, and injects a challenge word.
3. End-to-end reduction composition on a concrete lowered distinguishing program:
   `isPPT_pkeCCA2Adversary`, `eval_runWith_hybridOracle_eq_hybridWordGame`,
   `succProbability_hybridWordGame_sub_eq` (recovering exact signed gap `1` at `split = 0`), and
   `eval_cca2GameOn_pkeCCA2Adversary` (recovering exact uniform-split signed gap `1 / 2` over
   `Fin (dyadicSize 1) = Fin 2` at `hops = 1`, exercising the `i = 1` padding branch).
4. Decryption-path boundary check exercising both `coreDeliver0`'s table-miss oracle branch (under
   a tight `decBound`) and post-injection decryption of the challenge ciphertext via the table.
-/
namespace CslibFrontierTests.Crypto.UCPKEReduction

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

private noncomputable def idPKE : WordPKEScheme where
  keyGen := fun _ => pure ([true], [true])
  encrypt := fun _ _ m => pure m
  decrypt := fun _ _ c => some c
  validMsg := fun _ _ => true
  dummy := fun _ m => if m.isEmpty then [] else [false]

private theorem idPKE_isPPT : idPKE.IsPPT :=
  { keyGen := (ComputableInPolyTime.const ([true], [true])).isPPTOn
    encrypt := (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2) (encKeyedInput encBits) encBits).isPPTOn
    decrypt := by dsimp only [idPKE]; polytime }

private theorem idPKE_leakagePPT : idPKE.LeakagePPT :=
  { validMsg := .const true
    dummy := by dsimp only [idPKE]; polytime
    dummy_valid := fun _ _ _ => rfl
    dummy_idem := fun _ m _ => by cases m <;> rfl }

private noncomputable def qStep (lim : ℕ)
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) :
    FunctionOracleComp pkeExecWire.Channel
      (execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ)
        (RoutedNetR PKEOutput Unit) q) :=
  ProbOracleComp.lowerWith pkeExecWire lim
    (ProbOracleComp.query (spec := execSpec 2 PKEInput PKEOutput _ _) q)

private theorem isOraclePPTOn_qStep (lim : ℕ)
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) :
    IsOraclePPTOn (Operation := pkeExecWire.Channel)
      (encProd encUnary encBits) (pkeExecWire.reply q) (fun _ => qStep lim q) :=
  IsOraclePPTOn.iff_encoded.mpr <|
    pkeExecWire.isOraclePPTOn_lowerWith_query (query := fun _ : ℕ × List Bool => q)
      (limit := fun _ => lim) (.const _) (.const _) (.const lim)

private theorem isOraclePPTOn_seq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel α}
    {g : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel β}
    (hf : IsOraclePPTOn (encProd encUnary encBits) eA f)
    (hg : IsOraclePPTOn (encProd encUnary encBits) eB g) :
    IsOraclePPTOn (encProd encUnary encBits) eB (fun p => f p >>= fun _ => g p) :=
  hf.bind_with (hg.preprocess (ComputableInPolyTime.fst (encProd encUnary encBits) eA))

private theorem runWith_qStep_bind {κ sp lim : ℕ}
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ)
    (s : HybridPKEState) {r} (s' : HybridPKEState)
    {cont : _ → FunctionOracleComp pkeExecWire.Channel Bool}
    (hq : hybridOracle idPKE sp κ ∅ q s = PMF.pure (r, s'))
    (hlen : (pkeExecWire.reply q r).length ≤ lim) :
    ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE sp κ ∅))
      (qStep lim q >>= cont) s =
    ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE sp κ ∅))
      (cont r) s' := by
  dsimp only [qStep]
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, pkeExecWire.encodeOracle_apply, pkeExecWire.decodeQuery_request,
    hq, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  simp only [Prod.map, id_eq, List.take_of_length_le hlen, pkeExecWire.decodeReply_reply]

-- 1. Concrete `WordPKEScheme` with non-trivial leakage (`[]` vs `[false]`): `IsPPT`, `LeakagePPT`,
--    positive `validPair_dummy` witness, and negative `validPair = false` witness.
example (κ : ℕ) :
    idPKE.IsPPT ∧ idPKE.LeakagePPT ∧
      idPKE.validPair κ [true] [true, false] (idPKE.dummy κ [true, false]) = true ∧
      idPKE.validPair κ [true] [] [true] = false :=
  ⟨idPKE_isPPT, idPKE_leakagePPT, idPKE.validPair_dummy idPKE_leakagePPT [true] rfl, rfl⟩

-- 2. Concrete two-query deterministic oracle tree for `map_fst_run_interpret_splitFullOracle`:
--    query 1 logs `[false]` while advancing state `0 ↦ 1`; query 2 triggers at state `1`, injects
--    `[true]`, and returns the concatenation `[false, true]`.
example :
    let step : Unit → ℕ → PMF (List Bool × ℕ) := fun _ s => PMF.pure ([false], s + 1)
    let trig : Unit → ℕ → Option Unit := fun _ s => if s = 1 then some () else none
    let inject : Unit → ℕ → Unit → List Bool → List Bool × ℕ := fun _ s _ ct => (ct, s + 1)
    let chal : Unit → PMF (List Bool) := fun _ => PMF.pure [true]
    let t : OracleComp (fun _ : Unit => List Bool) (List Bool) := do
      let r₁ ← OracleComp.query (spec := fun _ : Unit => List Bool) ()
      let r₂ ← OracleComp.query (spec := fun _ : Unit => List Bool) ()
      pure (r₁ ++ r₂)
    runSplit chal step (fun _ => step) trig trig inject t 0 = PMF.pure [false, true] := by
  intro step trig inject chal t
  have hrep := map_fst_run_interpret_splitFullOracle chal step (fun _ => step) trig trig inject
    (fun _ s => 2 ≤ s) (fun _ _ _ h => h)
    (fun _ s _ _ h => by dsimp only [trig] at h; split_ifs at h with hs; dsimp only [inject]; omega)
    (fun _ s hs _ => by dsimp only [trig]; split_ifs with h <;> [omega; rfl])
    (fun _ _ _ _ => rfl)
    (fun _ s hs _ _ s' hm => by
      dsimp only [step] at hm
      obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
      omega) t 0
  rw [← hrep]
  change ((splitFullOracle chal step trig inject () 0).bind fun p =>
    (splitFullOracle chal step trig inject () p.2).bind fun q =>
      PMF.pure (p.1 ++ q.1, q.2)).map Prod.fst = PMF.pure [false, true]
  simp only [splitFullOracle, trig, step, inject, chal, show ¬(0 = 1) by decide, ↓reduceIte,
    PMF.pure_bind, PMF.pure_map, List.cons_append, List.nil_append]

-- 3. End-to-end reduction check: extract a saved-coin `MultiTapePTM` for a concrete 6-query
--    lowered distinguishing program on `idPKE`, certify `pkeCCA2Adversary.IsPPT`, evaluate
--    `hybridWordGame` at `split = 0` (`true`) vs `split = 1` (`false`), recover signed 1CCA gap `1`
--    at `split = 0` via `succProbability_hybridWordGame_sub_eq`, and evaluate
--    `eval_cca2GameOn_pkeCCA2Adversary` at `hops = 1` (`dyadicSize 1 = 2`, exercising the `i = 1`
--    padding branch) to recover exact signed uniform-split gap `1 / 2`.
example (κ : ℕ) :
    let draw : ℕ → ProbComp (List Bool) := fun _ => pure []
    let decBound : ℕ → List Bool → ℕ := fun _ c => c.length + 1
    let hops : ℕ → ℕ := fun _ => 1
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
      (clk : ℕ → List Bool → ℕ),
      (pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops).IsPPT ∧
      hybridWordGame idPKE ∅ draw clk machine 0 κ = PMF.pure true ∧
      hybridWordGame idPKE ∅ draw clk machine 1 κ = PMF.pure false ∧
      (Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
        idPKE.encrypt idPKE.decrypt
        (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine 0) false κ).eval : ℝ) -
        Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
          idPKE.encrypt idPKE.decrypt
          (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine 0) true κ).eval = 1 ∧
      (Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
        idPKE.encrypt idPKE.decrypt
        (pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops) false κ).eval : ℝ) -
        Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
          idPKE.encrypt idPKE.decrypt
          (pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops) true κ).eval = 1 / 2 := by
  intro draw decBound hops
  let prog : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool := fun _ => do
    let _ ← qStep 12 (.inl (0, .keyGen))
    let _ ← qStep 12 (.inr (.inr .deliver0))
    let _ ← qStep 12 (.inl (0, .poll))
    let _ ← qStep 12 (.inl (1, .encrypt [true] [true, false]))
    let _ ← qStep 12 (.inr (.inr .deliver1))
    let ctOut ← qStep 12 (.inl (1, .poll))
    pure (decide (ctOut = some (.ciphertext [true, false])))
  have hPoll := (isOraclePPTOn_qStep 12 (.inl (1, .poll))).map
    (ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.ciphertext [true, false]))))
  have hProg : IsOraclePPTOn (encProd encUnary encBits) encBool prog :=
    (isOraclePPTOn_seq (isOraclePPTOn_qStep 12 (.inl (0, .keyGen)))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 12 (.inr (.inr .deliver0)))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 12 (.inl (0, .poll)))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 12 (.inl (1, .encrypt [true] [true, false])))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 12 (.inr (.inr .deliver1))) hPoll))))).congr
      fun _ _ o s => by simp only [prog, map_eq_bind_pure_comp, Function.comp_def]
  obtain ⟨k, Control, hFin, machine, c, d, _, hsaved⟩ := hProg.exists_savedCoins
  have : Finite Control := hFin
  let clk (n : ℕ) (aux : List Bool) : ℕ := c * ((encProd encUnary encBits (n, aux)).length + 1) ^ d
  have hclk : ComputableInPolyTime (fun p : ℕ × List Bool => clk p.1 p.2)
      (encProd encUnary encBits) encUnary := by
    have := ComputableInPolyTime.encoding_length (encProd encUnary encBits); polytime
  have hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary := by polytime
  have hAdvPPT := isPPT_pkeCCA2Adversary idPKE_isPPT idPKE_leakagePPT ∅ machine
    (draw := draw) (clk := clk) (decBound := decBound) (hops := hops)
    (ComputableInPolyTime.const []).isPPTOn hclk hdecB (.const 1)
  let s1 : HybridPKEState := { pending0 := some .keyGen }
  let s2 : HybridPKEState :=
    { keys := some ([true], [true]), ready0 := some (.publicKey [true]) }
  let s3 : HybridPKEState := { s2 with pending1 := some ([true], [true, false]) }
  let s4_0 : HybridPKEState :=
    { s2 with ready1 := some (.ciphertext [true, false])
              table := [([true, false], [true, false])], encCount := 1 }
  let s4_1 : HybridPKEState :=
    { s2 with ready1 := some (.ciphertext [false])
              table := [([false], [true, false])], encCount := 1 }
  have hhyb0 : hybridWordGame idPKE ∅ draw clk machine 0 κ = PMF.pure true := by
    rw [← eval_runWith_hybridOracle_eq_hybridWordGame idPKE ∅ draw clk machine prog
      0 κ (fun aux _ => hsaved (κ, aux))]
    simp only [draw, ProbComp.eval_pure, PMF.pure_bind]
    have hr : ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE 0 κ ∅))
        (prog (κ, [])) {} = PMF.pure (true, s4_0) := by
      dsimp only [prog]
      rw [runWith_qStep_bind _ _ s1 rfl (by decide), runWith_qStep_bind _ _ s2 rfl (by decide),
        runWith_qStep_bind _ _ s2 rfl (by decide), runWith_qStep_bind _ _ s3 rfl (by decide),
        runWith_qStep_bind _ _ s4_0 rfl (by decide),
        runWith_qStep_bind _ _ s4_0 (r := some (.ciphertext [true, false])) rfl (by decide)]
      exact ProbOracleComp.runWith_pure _ true s4_0
    rw [hr, PMF.pure_map]
  have hhyb1 : hybridWordGame idPKE ∅ draw clk machine 1 κ = PMF.pure false := by
    rw [← eval_runWith_hybridOracle_eq_hybridWordGame idPKE ∅ draw clk machine prog
      1 κ (fun aux _ => hsaved (κ, aux))]
    simp only [draw, ProbComp.eval_pure, PMF.pure_bind]
    have hr : ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE 1 κ ∅))
        (prog (κ, [])) {} = PMF.pure (false, s4_1) := by
      dsimp only [prog]
      rw [runWith_qStep_bind _ _ s1 rfl (by decide), runWith_qStep_bind _ _ s2 rfl (by decide),
        runWith_qStep_bind _ _ s2 rfl (by decide), runWith_qStep_bind _ _ s3 rfl (by decide),
        runWith_qStep_bind _ _ s4_1 rfl (by decide),
        runWith_qStep_bind _ _ s4_1 (r := some (.ciphertext [false])) rfl (by decide)]
      exact ProbOracleComp.runWith_pure _ false s4_1
    rw [hr, PMF.pure_map]
  have hgap := (succProbability_hybridWordGame_sub_eq idPKE ∅ draw clk decBound machine 0 κ
    (idPKE_leakagePPT.dummy_valid κ) (idPKE_leakagePPT.dummy_idem κ)
    (fun _ _ ct => by simp [idPKE, decBound])).symm
  rw [hhyb0, hhyb1] at hgap
  simp only [Game.coe_succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false,
    ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero] at hgap
  have hdy : dyadicSize 1 = 2 := by decide
  have hunif :
      (Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
        idPKE.encrypt idPKE.decrypt
        (pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops) false κ).eval : ℝ) -
        Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
          idPKE.encrypt idPKE.decrypt
          (pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops) true κ).eval = 1 / 2 := by
    rw [eval_cca2GameOn_pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops false κ,
      eval_cca2GameOn_pkeCCA2Adversary idPKE ∅ draw clk decBound machine hops true κ,
      Game.succProbability_uniform, Game.succProbability_uniform]
    have hsum : ∀ g : ℕ → Game,
        (∑ i : Fin (dyadicSize 1),
          (Game.succProbability (if i.val < 1 then g i.val else PMF.pure false) : ℝ)) =
          Game.succProbability (g 0) := fun g => by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        (Game.succProbability (if i < 1 then g i else PMF.pure false) : ℝ)), hdy]
      simp [Finset.sum_range_succ, Game.coe_succProbability]
    simp only [hops, NNReal.coe_div, NNReal.coe_sum, Fintype.card_fin]
    rw [hsum (fun sp => (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
          idPKE.encrypt idPKE.decrypt
          (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine sp) false κ).eval),
        hsum (fun sp => (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
          idPKE.encrypt idPKE.decrypt
          (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine sp) true κ).eval),
        ← sub_div, Game.coe_succProbability, Game.coe_succProbability, hgap, hdy]
    norm_num
  exact ⟨k, Control, hFin, machine, clk, hAdvPPT, hhyb0, hhyb1, hgap, hunif⟩

-- 4. Decryption-path boundary check: after encrypting `[true, false]` (`ct = [true, false]` at
--    `split = 0` vs `ct = [false]` at `split = 1`), party `0` decrypts `[false]`: at `split = 0`
--    this misses the table and invokes `cca2Phase2Oracle` under tight `decBound` (`c.length + 1`),
--    while at `split = 1` it hits the table for `ct = [false]` without querying `cca2Phase2Oracle`.
example (κ : ℕ) :
    let draw : ℕ → ProbComp (List Bool) := fun _ => pure []
    let decBound : ℕ → List Bool → ℕ := fun _ c => c.length + 1
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control pkeExecWire.Channel)
      (clk : ℕ → List Bool → ℕ),
      hybridWordGame idPKE ∅ draw clk machine 0 κ = PMF.pure true ∧
      hybridWordGame idPKE ∅ draw clk machine 1 κ = PMF.pure false ∧
      (Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
        idPKE.encrypt idPKE.decrypt
        (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine 0) false κ).eval : ℝ) -
        Game.succProbability (Encryption.cca2GameOn idPKE.validPair encBits idPKE.keyGen
          idPKE.encrypt idPKE.decrypt
          (pkeCCA2AdversaryAt idPKE ∅ draw clk decBound machine 0) true κ).eval = 1 := by
  intro draw decBound
  let prog : ℕ × List Bool → FunctionOracleComp pkeExecWire.Channel Bool := fun _ => do
    let _ ← qStep 20 (.inl (0, .keyGen))
    let _ ← qStep 20 (.inr (.inr .deliver0))
    let _ ← qStep 20 (.inl (1, .encrypt [true] [true, false]))
    let _ ← qStep 20 (.inr (.inr .deliver1))
    let _ ← qStep 20 (.inl (0, .decrypt [false]))
    let _ ← qStep 20 (.inr (.inr .deliver0))
    let ptOut ← qStep 20 (.inl (0, .poll))
    pure (decide (ptOut = some (.plaintext (some [false]))))
  have hPoll := (isOraclePPTOn_qStep 20 (.inl (0, .poll))).map
    (ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.plaintext (some [false])))))
  have hProg : IsOraclePPTOn (encProd encUnary encBits) encBool prog :=
    (isOraclePPTOn_seq (isOraclePPTOn_qStep 20 (.inl (0, .keyGen)))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 20 (.inr (.inr .deliver0)))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 20 (.inl (1, .encrypt [true] [true, false])))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 20 (.inr (.inr .deliver1)))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 20 (.inl (0, .decrypt [false])))
      (isOraclePPTOn_seq (isOraclePPTOn_qStep 20 (.inr (.inr .deliver0))) hPoll)))))).congr
      fun _ _ o s => by simp only [prog, map_eq_bind_pure_comp, Function.comp_def]
  obtain ⟨k, Control, hFin, machine, c, d, _, hsaved⟩ := hProg.exists_savedCoins
  let clk (n : ℕ) (aux : List Bool) : ℕ := c * ((encProd encUnary encBits (n, aux)).length + 1) ^ d
  let s1 : HybridPKEState := { pending0 := some .keyGen }
  let s2 : HybridPKEState :=
    { keys := some ([true], [true]), ready0 := some (.publicKey [true]) }
  let s3 : HybridPKEState := { s2 with pending1 := some ([true], [true, false]) }
  let s4_0 : HybridPKEState :=
    { s2 with ready1 := some (.ciphertext [true, false])
              table := [([true, false], [true, false])], encCount := 1 }
  let s5_0 : HybridPKEState := { s4_0 with pending0 := some (.decrypt [false]) }
  let s6_0 : HybridPKEState := { s4_0 with ready0 := some (.plaintext [false] (some [false])) }
  let s4_1 : HybridPKEState :=
    { s2 with ready1 := some (.ciphertext [false])
              table := [([false], [true, false])], encCount := 1 }
  let s5_1 : HybridPKEState := { s4_1 with pending0 := some (.decrypt [false]) }
  let s6_1 : HybridPKEState := { s4_1 with ready0 := some (.decryptTable [false]) }
  have hhyb0 : hybridWordGame idPKE ∅ draw clk machine 0 κ = PMF.pure true := by
    rw [← eval_runWith_hybridOracle_eq_hybridWordGame idPKE ∅ draw clk machine prog
      0 κ (fun aux _ => hsaved (κ, aux))]
    simp only [draw, ProbComp.eval_pure, PMF.pure_bind]
    have hr : ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE 0 κ ∅))
        (prog (κ, [])) {} = PMF.pure (true, s6_0) := by
      dsimp only [prog]
      rw [runWith_qStep_bind _ _ s1 rfl (by decide), runWith_qStep_bind _ _ s2 rfl (by decide),
        runWith_qStep_bind _ _ s3 rfl (by decide), runWith_qStep_bind _ _ s4_0 rfl (by decide),
        runWith_qStep_bind _ _ s5_0 rfl (by decide), runWith_qStep_bind _ _ s6_0 rfl (by decide),
        runWith_qStep_bind _ _ s6_0 (r := some (.plaintext (some [false]))) rfl (by decide)]
      exact ProbOracleComp.runWith_pure _ true s6_0
    rw [hr, PMF.pure_map]
  have hhyb1 : hybridWordGame idPKE ∅ draw clk machine 1 κ = PMF.pure false := by
    rw [← eval_runWith_hybridOracle_eq_hybridWordGame idPKE ∅ draw clk machine prog
      1 κ (fun aux _ => hsaved (κ, aux))]
    simp only [draw, ProbComp.eval_pure, PMF.pure_bind]
    have hr : ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle idPKE 1 κ ∅))
        (prog (κ, [])) {} = PMF.pure (false, s6_1) := by
      dsimp only [prog]
      rw [runWith_qStep_bind _ _ s1 rfl (by decide), runWith_qStep_bind _ _ s2 rfl (by decide),
        runWith_qStep_bind _ _ s3 rfl (by decide), runWith_qStep_bind _ _ s4_1 rfl (by decide),
        runWith_qStep_bind _ _ s5_1 rfl (by decide), runWith_qStep_bind _ _ s6_1 rfl (by decide),
        runWith_qStep_bind _ _ s6_1 (r := some (.plaintext (some [true, false]))) rfl (by decide)]
      exact ProbOracleComp.runWith_pure _ false s6_1
    rw [hr, PMF.pure_map]
  have hgap := (succProbability_hybridWordGame_sub_eq idPKE ∅ draw clk decBound machine 0 κ
    (idPKE_leakagePPT.dummy_valid κ) (idPKE_leakagePPT.dummy_idem κ)
    (fun _ _ ct => by simp [idPKE, decBound])).symm
  rw [hhyb0, hhyb1] at hgap
  simp only [Game.coe_succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false,
    ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero] at hgap
  exact ⟨k, Control, hFin, machine, clk, hhyb0, hhyb1, hgap⟩

end CslibFrontierTests.Crypto.UCPKEReduction
