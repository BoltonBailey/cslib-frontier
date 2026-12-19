/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Converse
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate
import CslibFrontier.Tactic.PPT

set_option linter.privateModule false

/-!
# UC signature functionality, certificates, and converse tests
-/

/-! ## Tests for the signature functionality `fsig` and its comparison with `sigProtocol` -/

section

open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-- The key generation exchange registers the delivered key and returns it to the signer. -/
example : (fsigOnInput 0 .pollKey (fsigOnBackdoor (.deliverKeyGen [true])
    (fsigOnInput 0 .keyGen { signerCorrupt := false }).2).2).1 = some (.key [true]) := by decide

/-- A key under which a verification was accepted is registered only for a corrupted signer. -/
example : ∀ c, (fsigOnBackdoor (.deliverKeyGen [true])
    { signerCorrupt := c, keyGenPending := true, verifyTable := [(true, [true], [], [])] }).2.vk =
      if c then some [true] else none := by decide

/-- `SigState.acceptsSig` refuses to deliver a signature whose triple was rejected earlier, and
delivers it otherwise. -/
example : ∀ rejected : Bool, (fsigOnBackdoor (.deliverSign [false])
    { signerCorrupt := false, vk := some [true], pendingSign := some [],
      verifyTable := if rejected then [(false, [true], [], [false])] else [] }).2.sigOut =
      if rejected then none else some [false] := by decide

/-- The ledger overrides the proposed verdict: completeness accepts, unforgeability rejects. -/
example : ∀ b, (fsigOnBackdoor (.deliverVerify (!b))
    { signerCorrupt := false, vk := some [true], pendingVerify := some ([true], [false], []),
      signedPairs := if b then [([], [false])] else [] }).2.verifyOut = some b := by decide

/-- Rule 2 -> Rule 3 consistency: rejecting `(pk, msg, sig)` before `msg` is signed records `false`
in `verifyTable`, so after `msg` is later signed with a distinct `sig'`, re-verifying
`(pk, msg, sig)` still returns `false` even if the simulator proposes `true`. -/
example :
    let s₀ : SigState := { signerCorrupt := false, vk := some [true] }
    let s₁ := (fsigOnBackdoor (.deliverVerify true)
      (fsigOnInput 1 (.verify [true] [false] [false]) s₀).2).2
    let s₂ := (fsigOnBackdoor (.deliverSign [true])
      (fsigOnInput 0 (.sign [false]) s₁).2).2
    let s₃ := (fsigOnBackdoor (.deliverVerify true)
      (fsigOnInput 1 (.verify [true] [false] [false]) s₂).2).2
    s₁.verifyOut = some false ∧ s₂.sigOut = some [true] ∧ s₃.verifyOut = some false := by decide

/-- `sigForgeMachine` latches the first accepted unqueried `(msg, sig)` under `pk` and freezes
subsequent `.sign` calls so they return `none` without querying the signing oracle. -/
example (S : WordSignatureScheme) (pk msg sig msg' : List Bool) (hv : S.verify pk msg sig = true) :
    ((sigForgeMachine S pk).handle (.verify pk msg sig)).run { reg := true } =
      pure (true, { reg := true, signed := [], latch := some (msg, sig) }) ∧
    ((sigForgeMachine S pk).handle (.sign msg')).run
      { reg := true, signed := [], latch := some (msg, sig) } =
      pure (none, { reg := true, signed := [], latch := some (msg, sig) }) := by
  simp only [sigForgeMachine, ForgeState.verify, hv, StateT.run, Option.isSome_none,
    Option.isSome_some, beq_self_eq_true, List.contains_nil, Bool.not_false, Bool.not_true,
    Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, and_self]

end

/-! ## Tests for the word ports and the simulator certificate of the signature protocol -/

section

namespace Cslib.Crypto.Protocols.UC.SignatureCertificatesTests

/-! ### Words -/

/-- The first constructor has the one-bit tag `false`. -/
example : sigIOPort.query .keyGen = [false] := rfl

/-- A signing input is its tag followed by the message, unframed as the last field. -/
example : sigIOPort.query (.sign [true, false]) = [true, true, false, true, false] := rfl

/-- The last constructor has a tag without the closing `false`. -/
example : sigIOPort.query .pollVerify = [true, true, true, true, true] := rfl

/-- In a verification input the key and the message are framed and the signature is not. -/
example : sigIOPort.query (.verify [true] [false] []) =
    [true, true, true, true, false, true, true, false, true, false, false] := rfl

/-- A key output and a verdict output. -/
example : sigIOPort.reply (.key [true]) = [false, true] ∧
    sigIOPort.reply (.verified true) = [true, true, true] := ⟨rfl, rfl⟩

/-- A scheduling query and its reply. -/
example : sigTickPort.query .tickVerify = [true, true] ∧ sigTickPort.reply () = [] := ⟨rfl, rfl⟩

/-- The delivery of a signature at the backdoor. -/
example : sigBackPort.query (.deliverSign [true]) = [true, true, true, false, true] := rfl

/-- The report of the signing slot, empty and with a message, and the acknowledgement. -/
example : sigBackPort.reply (.signPending none) = [true, false] ∧
    sigBackPort.reply (.signPending (some [true])) = [true, false, true, true] ∧
    sigBackPort.reply .ack = [true, true, true] := ⟨rfl, rfl, rfl⟩

/-- A party input carries the framed index of its party. -/
example : sigPartyPort.query (1, .pollKey) = [true, true, false, true, false] := rfl

/-- No output is the empty word; a signature costs three more bits than its length. -/
example : sigPartyPort.reply none = [] ∧
    sigPartyPort.reply (some (.signature [true])) = [true, true, false, true] := ⟨rfl, rfl⟩

/-- Behind routing, scheduling queries and backdoor queries carry the tag `true`. -/
example : sigRealNetPort.query (.inr .tickSign) = [true, true, false] ∧
    sigIdealNetPort.query (.inr (.deliverSign [true])) =
      [true, true, true, true, false, true] := ⟨rfl, rfl⟩

/-- The reply to a scheduling query, and an absent output of a corrupted party. -/
example : sigRealNetPort.reply (.inr ()) = [true] ∧ sigIdealNetPort.reply (.inl none) = [false] :=
  ⟨rfl, rfl⟩

/-! ### Decoding, also of malformed words -/

/-- A signing input is read back from its word. -/
example : sigIOPort.queryDecoder.decode [true, true, false, true, false] =
    .sign [true, false] := rfl

/-- A verification input is read back through the two frames. -/
example : sigIOPort.queryDecoder.decode (sigIOPort.query (.verify [true] [false] [])) =
    .verify [true] [false] [] := rfl

/-- The empty word decodes to the first constructor, and bits after a field-free constructor are
ignored. -/
example : sigIOPort.queryDecoder.decode [] = .keyGen ∧
    sigIOPort.queryDecoder.decode [true, true, true, true, true, false, true] = .pollVerify :=
  ⟨rfl, rfl⟩

/-- An output word that stops after its tag decodes to the default field. -/
example : sigIOPort.replyDecoder.decode [true, true] = .verified false ∧
    sigIOPort.replyDecoder.decode [] = .key [] := ⟨rfl, rfl⟩

/-- A scheduling word with trailing bits. -/
example : sigTickPort.queryDecoder.decode [true, false, true] = .tickSign := rfl

/-- Every word decodes to `()` through the shared total unit decoder. -/
example : sigTickPort.replyDecoder.decode [true, false] = () := rfl

/-- Backdoor queries: the empty word, and a delivery whose key is missing. -/
example : sigBackPort.queryDecoder.decode [] = .pollKeyGen ∧
    sigBackPort.queryDecoder.decode [true] = .deliverKeyGen [] := ⟨rfl, rfl⟩

/-- Backdoor replies: a waiting message, an empty verification slot, and an acknowledgement with
trailing bits. -/
example : sigBackPort.replyDecoder.decode [true, false, true, true] = .signPending (some [true]) ∧
    sigBackPort.replyDecoder.decode [true, true, false] = .verifyPending none ∧
    sigBackPort.replyDecoder.decode [true, true, true, false, true] = .ack := ⟨rfl, rfl, rfl⟩

/-- A party input is read back with its index, and a word without a framed index decodes to the
signer's first input. -/
example : sigPartyPort.queryDecoder.decode (sigPartyPort.query (1, .sign [true])) =
      (1, .sign [true]) ∧
    sigPartyPort.queryDecoder.decode [true] = (0, .keyGen) := ⟨rfl, rfl⟩

/-- Behind routing: the empty word, a scheduling query, and an acknowledgement of `fsig`. -/
example : sigRealNetPort.queryDecoder.decode [] = .inl (0, .keyGen) ∧
    sigRealNetPort.queryDecoder.decode [true, true, true, false] = .inr .tickVerify ∧
    sigIdealNetPort.replyDecoder.decode [true, true, true, true] = .inr .ack := ⟨rfl, rfl, rfl⟩

/-- Encoded reply lengths on concrete outputs: a signature of two bits in a word of five, and a
key of one bit in a word of three. -/
example : (sigPartyPort.reply (some (.signature [true, false]))).length = 5 ∧
    (sigPartyPort.reply (some (.key [true]))).length = 3 := ⟨rfl, rfl⟩

/-! ### A corrupted signer -/

/-- When tests are restricted to a corrupted signer, the certificate and the closeness statement
assemble into a designated-simulator statement between the protocol and `fsig`. -/
example (S : WordSignatureScheme) {Q R : Type} (ctl : WordPort Q R)
    (A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R)
    (hA : A.IsPPT sigRealNetPort ctl) :
    Computational.Witness sigPartyPort ctl
      ({ network := sigRealNetPort, adversary := fun _ => True,
         tester := fun _ C _ => (0 : Fin 2) ∈ C } :
        Computational.Profile 2 SigInput SigOutput SigNetQ Unit Q R)
      (sigTarget Q R) (sigProtocol S) fsig.toProtocol A (compSim (sigSim S) A) where
  eligible := ⟨compSim_sigSim_isPPT S hA, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close _ Z h := Computational.Close.of_eval_eq (eval_exec_sigProtocol_of_mem S A h.2 Z)

end Cslib.Crypto.Protocols.UC.SignatureCertificatesTests

end

/-! ## Tests for deriving EUF-CMA security from UC emulation of `fsig` -/

section

namespace Cslib.Crypto.Protocols.UC.SignatureConverseTests

open Turing.MultiTapeTM Cslib.Probability

/-! ### Concrete insecure scheme, forgers, and adversarial simulators -/

/-- Trivially forgeable scheme that signs every message with itself and uses non-empty keys. -/
def echoScheme : WordSignatureScheme where
  keyGen _ := pure ([true], [false])
  sign _ msg := pure msg
  verify _ msg sig := decide (msg = sig)
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign _ _ _ _ _ _ hsig := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (by simpa only [ProbComp.eval_pure] using hsig)
    simp

/-- Queries the signing oracle on `[false]`, then outputs the unqueried valid pair
`([true], [true])`. -/
private def freshForger : Forger := fun _ _ => do
  let _ ← List.take 0 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [false])
  return ([true], [true])

/-- Queries the signing oracle on `[true]` and replays the returned signature on `[true]`. -/
private def replayForger : Forger := fun _ _ => do
  let sig ← ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [true])
  return ([true], sig)

/-- Outputs an unqueried message `[true]` with an invalid signature `[false]`. -/
private def badSigForger : Forger := fun _ _ => pure ([true], [false])

/-- Strict oracle-PPT certificate for `freshForger`. -/
private theorem isOraclePPT_freshForger :
    IsOraclePPT (encProd encBits encBits) freshForger :=
  ((IsOraclePPTOn.query_take () (ComputableInPolyTime.const [false])
    (ComputableInPolyTime.const 0)).map
    (ComputableInPolyTime.const (encOut := encProd encBits encBits) ([true], [true]))).congr
    fun _ _ _ _ => by simp only [freshForger, map_eq_bind_pure_comp, bind_assoc]; rfl

/-- Ideal adversary that registers `[true]`, answers every signing request with `[]`, and always
tries to force acceptance via `deliverVerify true`. -/
private def forceAcceptSim :
    ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle
      | .inl _ => fun s => pure (.inl none, s)
      | .inr .tickKeyGen => fun s => do
        let _ ← queryNet (.inr (.deliverKeyGen [true]))
        return (.inr (), s)
      | .inr .tickSign => fun s => do
        let _ ← queryNet (.inr (.deliverSign []))
        return (.inr (), s)
      | .inr .tickVerify => fun s => do
        let _ ← queryNet (.inr (.deliverVerify true))
        return (.inr (), s) }

/-! ### Concrete real-world executions -/

/-- In the real execution, `sigForgerEnv freshForger` accepts after signing `[false]` and forging
on the unqueried message `[true]`. -/
private theorem echoScheme_eufCma_fresh (κ : ℕ) :
    (echoScheme.eufCmaGame freshForger κ).eval = PMF.pure true := by
  simp only [WordSignatureScheme.eufCmaGame, echoScheme, freshForger,
    WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, pure_bind, bind_assoc]
  dsimp only [StateT.run]
  simp only [SignatureScheme.signingOracleOn, ↓reduceIte, pure_bind, map_pure,
    ProbComp.eval_pure, PMF.pure_bind]
  rfl

example (κ : ℕ) :
    (exec (sigProtocol echoScheme) (dummyAdversary 2 _ _) ∅
      (sigForgerEnv freshForger) κ []).eval = PMF.pure true :=
  (eval_exec_sigProtocol_sigForgerEnv echoScheme freshForger κ []).trans (echoScheme_eufCma_fresh κ)

/-- Replaying a queried message is rejected in the real execution. -/
example (κ : ℕ) :
    (exec (sigProtocol echoScheme) (dummyAdversary 2 _ _) ∅
      (sigForgerEnv replayForger) κ []).eval = PMF.pure false := by
  rw [eval_exec_sigProtocol_sigForgerEnv]
  simp only [WordSignatureScheme.eufCmaGame, echoScheme, replayForger,
    WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
    StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, pure_bind]
  dsimp only [StateT.run]
  simp only [SignatureScheme.signingOracleOn, ↓reduceIte, pure_bind, ProbComp.eval_pure,
    PMF.pure_bind]
  rfl

/-- An invalid signature on an unqueried message is rejected in the real execution. -/
example (κ : ℕ) :
    (exec (sigProtocol echoScheme) (dummyAdversary 2 _ _) ∅
      (sigForgerEnv badSigForger) κ []).eval = PMF.pure false := by
  rw [eval_exec_sigProtocol_sigForgerEnv]
  simp only [WordSignatureScheme.eufCmaGame, echoScheme, badSigForger, OracleComp.interpret_pure,
    StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-! ### Concrete ideal-world executions -/

/-- Direct state-level check: once signer `0` generates key `[true]` and signs `[false]`,
`fsigOnBackdoor (.deliverVerify true)` rejects the unqueried forgery `[true]`. -/
example :
    let s0 : SigState := { signerCorrupt := false }
    let s1 := (fsigOnInput 0 .keyGen s0).2
    let s2 := (fsigOnBackdoor (.deliverKeyGen [true]) s1).2
    let s3 := (fsigOnInput 0 (.sign [false]) s2).2
    let s4 := (fsigOnBackdoor (.deliverSign []) s3).2
    let s5 := (fsigOnInput 1 (.verify [true] [true] [true]) s4).2
    let s6 := (fsigOnBackdoor (.deliverVerify true) s5).2
    (fsigOnInput 1 .pollVerify s6).1 = some (.verified false) := by
  decide

/-- Direct state-level check for the cross-phase edge case: leaving `pendingSign = some [false]`
stuck until after `verify [true] [true] [true]`, then delivering `deliverSign []` followed by
`deliverVerify true`, still produces `some (.verified false)`. -/
example :
    let s0 : SigState := { signerCorrupt := false }
    let s1 := (fsigOnInput 0 .keyGen s0).2
    let s2 := (fsigOnBackdoor (.deliverKeyGen [true]) s1).2
    let s3 := (fsigOnInput 0 (.sign [false]) s2).2
    let s4 := (fsigOnInput 1 (.verify [true] [true] [true]) s3).2
    let s5 := (fsigOnBackdoor (.deliverSign []) s4).2
    let s6 := (fsigOnBackdoor (.deliverVerify true) s5).2
    (fsigOnInput 1 .pollVerify s6).1 = some (.verified false) := by
  decide

/-- Instantiation of `eval_exec_fsig_sigForgerEnv`: even when the simulator answers `tickVerify`
with `deliverVerify true`, the ideal execution of `fsig` rejects the unqueried forgery `[true]`. -/
example (κ : ℕ) :
    (exec fsig.toProtocol forceAcceptSim ∅ (sigForgerEnv freshForger) κ []).eval =
      PMF.pure false :=
  eval_exec_fsig_sigForgerEnv forceAcceptSim freshForger κ []

/-! ### Strict-PPT reduction and end-to-end refutation via `eufCma_of_emulatesOn` -/

/-- `sigForgerEnv freshForger` is certified uniform strict PPT. -/
example : (sigForgerEnv freshForger).IsPPT sigPartyPort sigRealNetPort :=
  isPPT_sigForgerEnv isOraclePPT_freshForger

/-- End-to-end negative test: `echoScheme`'s protocol does not computationally emulate `fsig`. -/
theorem not_emulatesOn_echoScheme : ¬ Computational.EmulatesOn sigPartyPort sigRealNetPort
    (sigSource echoScheme sigRealNetPort) (sigTarget _ _)
    (sigProtocol echoScheme) fsig.toProtocol := by
  intro h
  have hneg := (eufCma_of_emulatesOn echoScheme h).negligible freshForger isOraclePPT_freshForger
  have hone : (fun κ => Game.succProbability (echoScheme.eufCmaGame freshForger κ).eval) =
      fun _ => 1 := funext fun κ => by simp [echoScheme_eufCma_fresh κ, Game.succProbability]
  exact not_negligible_const one_ne_zero (hone ▸ hneg)

/-- Abstract instantiation: computational UC emulation also implies fixed-length `EUFCMA` on
`S.toSignatureScheme`. -/
example (S : WordSignatureScheme)
    (h : Computational.EmulatesOn sigPartyPort sigRealNetPort
      (sigSource S sigRealNetPort) (sigTarget _ _)
      (sigProtocol S) fsig.toProtocol) :
    S.toSignatureScheme.EUFCMA :=
  (eufCma_of_emulatesOn S h).toSignatureScheme

/-! ### Concrete query preservation and corrupt-signer UC bounds -/

private theorem freshForger_isQueryBounded (κ : ℕ) (pk : List Bool) :
    (freshForger κ pk).IsQueryBounded 1 := by
  unfold freshForger
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind (m := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- `sigForgerEnv` issues at most `3 * 1 + 6 = 9` UC queries on `freshForger` and `3 * 0 + 6 = 6`
on `badSigForger`, matching the real-world vs ideal-world evaluation separation (`= 1`) on
`echoScheme`. -/
example (κ : ℕ) (z : List Bool) :
    (sigForgerEnv freshForger κ z).IsQueryBounded 9 ∧
    (sigForgerEnv badSigForger κ z).IsQueryBounded 6 ∧
    Game.advantage
      (ProbComp.eval (exec (sigProtocol echoScheme) (dummyAdversary 2 _ _) ∅
        (sigForgerEnv freshForger) κ z))
      (ProbComp.eval (exec fsig.toProtocol forceAcceptSim ∅ (sigForgerEnv freshForger) κ z)) =
      1 := by
  refine ⟨sigForgerEnv_isQueryBounded freshForger κ 1 (freshForger_isQueryBounded κ) z,
    sigForgerEnv_isQueryBounded badSigForger κ 0 (fun _ => OracleComp.IsCostBounded.pure _ 0) z,
    ?_⟩
  rw [(eval_exec_sigProtocol_sigForgerEnv echoScheme freshForger κ z).trans
      (echoScheme_eufCma_fresh κ),
    eval_exec_fsig_sigForgerEnv forceAcceptSim freshForger κ z]
  simp [Game.advantage, Game.succProbability]

/-- `1:1` query upper bound for `ucForger` on an input-reading environment (issuing `1` query on
`z = []` and `2` queries on nonempty `z`, exercising support-scoped `isQueryBounded_ucForger`) and
unconditional `0`-error concrete UC signature bound when signer `0 ∈ C`. -/
example (κ : ℕ) (pk : List Bool) :
    let Z1 : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit) :=
      fun _ z => match z with
        | [] => queryParty (0 : Fin 2) .keyGen >>= fun _ => pure true
        | _ :: _ =>
          queryParty (0 : Fin 2) .keyGen >>= fun _ =>
            queryParty (0 : Fin 2) .keyGen >>= fun _ => pure true
    (ucForger echoScheme ∅ Z1 (fun _ => pure []) κ pk).IsQueryBounded 1 ∧
    Game.advantage
      (Computational.sampled (exec (sigProtocol echoScheme) (dummyAdversary 2 _ _) {0}
        (sigForgerEnv freshForger)) (fun _ => pure []) κ)
      (Computational.sampled (exec fsig.toProtocol
        (compSim (sigSim echoScheme) (dummyAdversary 2 _ _)) {0}
        (sigForgerEnv freshForger)) (fun _ => pure []) κ) ≤ 0 := by
  intro Z1
  refine ⟨isQueryBounded_ucForger echoScheme ∅ Z1 (fun _ => pure []) κ 1 pk fun z hz => ?_,
    ?_⟩
  · have hz' : z = [] := by simpa [ProbComp.eval_pure] using hz
    subst hz'
    exact ((ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · simpa using sig_corrupt_indistinguishableWithin echoScheme (dummyAdversary 2 _ _)
      (C := {0}) (by decide) (fun _ (_ : Unit) _ => True) κ ()
      (sigForgerEnv freshForger, fun _ => pure []) trivial

end Cslib.Crypto.Protocols.UC.SignatureConverseTests

end

/-! ## Tests for the strict polynomial-time forger of the signature protocol -/

section

namespace Cslib.Crypto.Protocols.UC.SignatureForgerTests

open Turing.MultiTapeTM Cslib.Probability

/-! ### Activations of the machine under the forger -/

/-- A signing input of the signer, once the key is registered, waits in the slots; it calls
neither the signing oracle nor the forger's bookkeeping. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (pk msg : List Bool) :
    ((sigForgeFamily S κ C).handle (Sum.inl (0, SigInput.sign msg))).run
        (({} : SigSlots), (pk, ({ reg := true } : ForgeState))) =
      pure (none, (({ pendingSign := some msg } : SigSlots), (pk, { reg := true }))) :=
  rfl

/-- The signer polls the challenge key from the state, not from the oracle. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (pk : List Bool) :
    ((sigForgeFamily S κ C).handle (Sum.inl (0, SigInput.pollKey))).run
        (({} : SigSlots), (pk, ({ reg := true } : ForgeState))) =
      pure (some (SigOutput.key pk), (({} : SigSlots), (pk, { reg := true }))) :=
  rfl

/-- Scheduling a waiting signature at reply bound `L` asks the signing oracle for a signature of
the waiting message, keeps the first `L` bits of the reply, and records the message as signed. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (L : ℕ) (pk msg : List Bool) :
    ProbOracleComp.lowerWith WordInterface.unitBits L
        (((sigForgeFamily S κ C).handle (Sum.inr SigNetQ.tickSign)).run
          (({ pendingSign := some msg } : SigSlots), (pk, ({ reg := true } : ForgeState)))) =
      (List.take L <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), msg)) >>= fun sig =>
        pure ((), (({ sigOut := some sig } : SigSlots),
          (pk, ({ reg := true, signed := [msg] } : ForgeState)))) :=
  rfl

/-- A scheduled verification stores the verdict of the scheme. It records the pair as the forgery
exactly when the key is the challenge key, the signature verifies and the message was never
signed. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (pk msg sig : List Bool) :
    ((sigForgeFamily S κ C).handle (Sum.inr SigNetQ.tickVerify)).run
        (({ pendingVerify := some (pk, msg, sig) } : SigSlots),
          (pk, ({ reg := true } : ForgeState))) =
      pure ((), (({ verifyOut := some (S.verify pk msg sig) } : SigSlots),
        (pk, if (pk == pk && S.verify pk msg sig && !([] : List (List Bool)).contains msg) = true
          then ({ reg := true, latch := some (msg, sig) } : ForgeState) else { reg := true }))) :=
  rfl

/-- Once a forgery is recorded, a scheduled verification stores the verdict `false` and the
forger's bookkeeping does not change. -/
example (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) (pk msg sig : List Bool)
    (forgery : List Bool × List Bool) :
    ((sigForgeFamily S κ C).handle (Sum.inr SigNetQ.tickVerify)).run
        (({ pendingVerify := some (pk, msg, sig) } : SigSlots),
          (pk, ({ reg := true, latch := some forgery } : ForgeState))) =
      pure ((), (({ verifyOut := some false } : SigSlots),
        (pk, ({ reg := true, latch := some forgery } : ForgeState)))) :=
  rfl

/-! ### The state codec -/

/-- The `enc_structure` forger state codec keeps the framed slots-and-bookkeeping tuple layout on
every state. -/
example (slots : SigSlots) (pk : List Bool) (forge : ForgeState) :
    sigForgeCodec.enc (slots, (pk, forge)) =
      encProd
        (encProd encBool (encProd (encSilentOption encBits) (encProd (encSilentOption encBits)
          (encProd (encSilentOption (encProd encBits (encProd encBits encBits)))
            (encSilentOption encBool)))))
        (encProd encBits (encProd encBool (encProd (encList encBits)
          (encSilentOption (encProd encBits encBits)))))
        ((slots.keyGenPending, slots.pendingSign, slots.sigOut, slots.pendingVerify,
          slots.verifyOut), (pk, forge.reg, forge.signed, forge.latch)) :=
  sigForgeCodec_enc slots pk forge

/-! ### The forger -/

/-- An environment that stops at once gives the forger nothing: it outputs the empty pair. -/
example (S : WordSignatureScheme) (C : Finset (Fin 2)) (draw : Computational.Sampler)
    (cut cap : EnvParam → ℕ) (κ : ℕ) (pk : List Bool) :
    sigCutForger S C (fun _ _ => pure true) draw cut cap κ pk =
      (fun _ => (([] : List Bool), ([] : List Bool))) <$> ProbOracleComp.sample (draw κ) := by
  calc sigCutForger S C (fun _ _ => pure true) draw cut cap κ pk
      = (fun out : Bool × List Bool =>
            match sigForgeCodec.decode out.2 with
            | (_, _, forge) => forge.latch.getD ([], [])) <$>
          (ProbOracleComp.sample (draw κ) >>= fun _ =>
            (pure (true, sigForgeCodec.enc
              (({}, (pk, {})) : SigSlots × (List Bool × ForgeState))) :
              FunctionOracleComp Unit (Bool × List Bool))) := rfl
    _ = _ := by simp [sigForgeCodec.decode_enc]

/-- The forger for the environment that stops at once is strict oracle polynomial time, with the
reply bound of the parameter as both bounds. -/
example (S : WordSignatureScheme) (C : Finset (Fin 2)) :
    IsOraclePPT (encProd encBits encBits)
      (sigCutForger S C (fun _ _ => pure true) (fun _ => pure [])
        (fun e => e.replyBound) (fun e => e.replyBound)) :=
  isOraclePPT_sigCutForger S C (Z := fun _ _ => pure true)
    ((ComputableInPolyTime.const (encIn := encEnvParam) (encOut := encBool)
      true).isOraclePPTOn.congr fun _ _ _ _ => rfl)
    ((ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn)
    (by fun_prop) (by fun_prop)

end Cslib.Crypto.Protocols.UC.SignatureForgerTests

end
