/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Distinguishing environment and PPT certificate for the UC signature converse

This module defines the shared typed signing-query handler `sigForgerSignHandler` and the UC
distinguishing environment `sigForgerEnv` extracted from an adaptive chosen-message `Forger`, and
proves the uniform strict polynomial-time witness `isPPT_sigForgerEnv` at the word ports
`sigPartyPort` and `sigRealNetPort`. It supports the unforgeability case (III) of the necessity
direction of [Canetti2004] (August 15, 2004 revision, §2.3, Definition 1 and Theorem 2, pp. 12–13),
adapted to this library's pull-based, profile-restricted, uniform strict-PPT
`Computational.EmulatesOn` model (#6043, #5293, and #8377), proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Converse.lean`. No implication to or
from interactive Turing machine UC security ([Canetti2020]) is claimed.

Given `forger : Forger`, `sigForgerEnv forger` runs against `dummyAdversary` using the pull-based
three-step `request → tick → poll` exchange: it triggers key generation on signer `0` (`keyGen`,
`tickKeyGen`, `pollKey`), simulates `forger κ pk` answering each signing query through
`sigForgerSignHandler` on signer `0` (`sign msg`, `tickSign`, `pollSign`) while logging queried
messages, rejects if the output message was queried, and otherwise triggers verification on
verifier `1` (`verify`, `tickVerify`, `pollVerify`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigForgerSignHandler`: the shared typed signing-query handler executed
  by `sigForgerEnv`.
* `Cslib.Crypto.Protocols.UC.sigForgerEnv`: the distinguishing UC environment built from `Forger`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_sigForgerEnv`: uniform strict-PPT witness for
  `sigForgerEnv forger` whenever `forger` is uniform strict oracle PPT.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision, Sections 2.2 and 2.3 (Definition 1 and Theorem 2, necessity direction,
  unforgeability case (III), pp. 12–13).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

private abbrev SigRealR : Type := RoutedNetR SigOutput Unit

/-! ### The distinguishing environment -/

/-- Library construction (no cited definition): the typed signing-query handler executed by
`sigForgerEnv` to answer one `Forger` signing query through signer `0` (`sign`, `tickSign`,
`pollSign`) while prepending the queried message to the query log. -/
@[expose] def sigForgerSignHandler (req : Unit × List Bool) (log : List (List Bool)) :
    ProbOracleComp (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) (List Bool × List (List Bool)) := do
  let _ ← queryParty 0 (.sign req.2)
  let _ ← queryAdv (.inr .tickSign)
  let sigReply ← queryParty 0 .pollSign
  return (match sigReply with | some (.signature s) => s | _ => [], req.2 :: log)

/-- Library construction (no cited definition): the UC distinguishing environment built from an
adaptive chosen-message `forger` for the dummy adversary with no corrupted parties. It generates a
key on signer `0`, runs `forger κ pk` answering each signing query through `sigForgerSignHandler`
while logging queried messages, rejects if the candidate message was queried, and otherwise asks
verifier `1` to verify the candidate forgery under `pk`. -/
@[expose] def sigForgerEnv (forger : Forger) :
    Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr .tickKeyGen)
    let keyReply ← queryParty 0 .pollKey
    match keyReply with
    | some (.key pk) =>
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          sigForgerSignHandler)
        (forger κ pk)).run []
      let (msg, sig) := out.1
      if out.2.contains msg then
        return false
      else
        let _ ← queryParty 1 (.verify pk msg sig)
        let _ ← queryAdv (.inr .tickVerify)
        let verReply ← queryParty 1 .pollVerify
        return match verReply with
          | some (.verified ok) => ok
          | _ => false
    | _ => return false

/-! ### Strict polynomial-time certificate for `sigForgerEnv` -/

private abbrev envPartyCall (limit : ℕ) (q : Fin 2 × SigInput) :
    FunctionOracleComp (Unit ⊕ Unit) (Option SigOutput) :=
  sigPartyPort.replyDecoder.decode <$> (List.take limit <$>
    ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
      (.inl (), sigPartyPort.query q))

private abbrev envTickCall (limit : ℕ) (t : SigNetQ) :
    FunctionOracleComp (Unit ⊕ Unit) SigRealR :=
  sigRealNetPort.replyDecoder.decode <$> (List.take limit <$>
    ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
      (.inr (), sigRealNetPort.query (.inr t)))

/-- Whether a signature-protocol party reply carries a verification key. -/
@[expose] def replyHasKey : Option SigOutput → Bool
  | some (.key _) => true
  | _ => false

/-- Extract the verification key from a signature-protocol party reply, defaulting to `[]`. -/
@[expose] def replyGetKey : Option SigOutput → List Bool
  | some (.key pk) => pk
  | _ => []

/-- Extract the signature bytes from a signature-protocol party reply, defaulting to `[]`. -/
@[expose] def replyGetSig : Option SigOutput → List Bool
  | some (.signature sig) => sig
  | _ => []

/-- Extract the verification bit from a signature-protocol party reply, defaulting to `false`. -/
@[expose] def replyGetVer : Option SigOutput → Bool
  | some (.verified ok) => ok
  | _ => false

/-- Sum-encoded decomposition of `sigPartyPort.reply` for PPT computability proofs. -/
private theorem computable_replySum :
    ComputableInPolyTime (fun o : Option SigOutput => sigOutputEquiv (o.getD (.verified false)))
      sigPartyPort.reply (encSum encBits (encSum encBits encBool)) :=
  (ComputableInPolyTime.of_eq (f := (sigOutputEquiv : SigOutput → _)) fun _ => rfl).comp
    ((by realize_ppt : ComputableInPolyTime (fun o : Option SigOutput => o.getD (.verified false))
      (encSilentOption sigIOPort.reply) sigIOPort.reply).of_enc_eq fun _ => rfl)

/-- Polynomial-time computability of `replyHasKey` on `sigPartyPort.reply`. -/
theorem computable_replyHasKey :
    ComputableInPolyTime replyHasKey sigPartyPort.reply encBool :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const true)
    (ComputableInPolyTime.const false)).comp computable_replySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

/-- Polynomial-time computability of `replyGetKey` on `sigPartyPort.reply`. -/
theorem computable_replyGetKey :
    ComputableInPolyTime replyGetKey sigPartyPort.reply encBits :=
  ((ComputableInPolyTime.sumElim ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])).comp computable_replySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

/-- Polynomial-time computability of `replyGetSig` on `sigPartyPort.reply`. -/
theorem computable_replyGetSig :
    ComputableInPolyTime replyGetSig sigPartyPort.reply encBits :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const [])
    (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
      (ComputableInPolyTime.const []))).comp computable_replySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

/-- Polynomial-time computability of `replyGetVer` on `sigPartyPort.reply`. -/
theorem computable_replyGetVer :
    ComputableInPolyTime replyGetVer sigPartyPort.reply encBool :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
      ComputableInPolyTime.id')).comp computable_replySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_signQuery :
    ComputableInPolyTime (fun msg : List Bool => ((0 : Fin 2), SigInput.sign msg))
      encBits sigPartyPort.query := by
  change ComputableInPolyTime _ encBits (encProd (encFinEnum (Fin 2)) encSigInput)
  realize_ppt

private theorem computable_verifyQuery :
    ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool =>
        ((1 : Fin 2), SigInput.verify t.1 t.2.1 t.2.2))
      (encProd encBits (encProd encBits encBits)) sigPartyPort.query := by
  change ComputableInPolyTime _ _ (encProd (encFinEnum (Fin 2)) encSigInput)
  realize_ppt

/-- Lowering commutes with stateful `OracleComp.interpret` over `FunctionOracleComp Unit`. -/
theorem lowerWith_run_interpret {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (h : Unit × List Bool → σ → ProbOracleComp E (List Bool × σ))
    (prog : FunctionOracleComp Unit α) (s : σ) :
    ProbOracleComp.lowerWith I limit ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h) prog).run s) =
      (OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (fun req st => ProbOracleComp.lowerWith I limit (h req st))) prog).run s := by
  induction prog generalizing s with
  | pure a => simp [ProbOracleComp.lowerWith, OracleComp.interpret_pure]
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      have heq : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Unit × List Bool) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [heq]
      simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_sample,
        ProbComp.unifFin, OracleComp.interpret_query, StateT.run_lift, bind_assoc, pure_bind,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact bind_congr fun a => ih a s
    | inr req =>
      have heq : PFunctor.FreeM.liftBind (Sum.inr req : ℕ ⊕ Unit × List Bool) cont =
          (ProbOracleComp.query req >>= cont) := rfl
      rw [heq]
      simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_query,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
      exact bind_congr fun ⟨r, s'⟩ => ih r s'

private def envSignWord (limit : ℕ) (req : Unit × List Bool) (log : List (List Bool)) :
    FunctionOracleComp (Unit ⊕ Unit) (List Bool × List (List Bool)) := do
  let _ ← envPartyCall limit (0, .sign req.2)
  let _ ← envTickCall limit .tickSign
  let sigReply ← envPartyCall limit (0, .pollSign)
  return (replyGetSig sigReply, req.2 :: log)

private theorem isOraclePPTOn_envSignWord :
    IsOraclePPTOn
      (encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits))
      (encProd encBits (encList encBits))
      (fun x : (EnvParam × List Bool) × (Unit × List Bool) × List (List Bool) =>
        envSignWord x.1.1.replyBound x.2.1 x.2.2) := by
  have _ := computable_signQuery
  have _ := computable_replyGetSig
  realize_ppt [envSignWord, encHandlerCall]

private theorem isOraclePPTOn_envRun {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPTOn (encProd encEnvParam encBits)
      (encProd (encProd encBits encBits) (encList encBits))
      (fun a : EnvParam × List Bool =>
        (OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (envSignWord a.1.replyBound)) (forger a.1.secParam a.2)).run []) := by
  refine hforger.run_interpret_preprocess_open_of_cons_le
    (entryEncoding := encBits) (operationEncoding := encFinite Unit)
    (prepare := fun a : EnvParam × List Bool => (a.1.secParam, a.2))
    (initial := fun _ => ([] : List (List Bool))) (entryBound := fun _ w => w.length)
    (by realize_ppt) isOraclePPTOn_envSignWord (ComputableInPolyTime.const [])
    (by growth_poly) fun _ req _ _ hres => ?_
  simp only [envSignWord, OracleComp.mem_supportWith_bind_iff] at hres
  obtain ⟨_, _, _, _, _, _, hpure⟩ := hres
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
  exact Or.inr ⟨req.2, rfl, le_rfl⟩

private def envPost
    (p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool)) :
    FunctionOracleComp (Unit ⊕ Unit) Bool :=
  if p.2.2.contains p.2.1.1 then pure false
  else replyGetVer <$> (envPartyCall p.1.1.replyBound (1, .verify p.1.2 p.2.1.1 p.2.1.2) >>=
    fun _ => envTickCall p.1.1.replyBound .tickVerify >>=
    fun _ => envPartyCall p.1.1.replyBound (1, .pollVerify))

private theorem isOraclePPTOn_envPost :
    IsOraclePPTOn
      (encProd (encProd encEnvParam encBits) (encProd (encProd encBits encBits) (encList encBits)))
      encBool envPost := by
  have _ := computable_verifyQuery
  have _ := computable_replyGetVer
  realize_ppt [envPost]

private def envBody (forger : Forger) (a : EnvParam × List Bool) :
    FunctionOracleComp (Unit ⊕ Unit) Bool :=
  (OracleComp.interpret (OracleComp.sumHandler
    (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
    (envSignWord a.1.replyBound)) (forger a.1.secParam a.2)).run [] >>= fun out => envPost (a, out)

private def envWord (forger : Forger) (e : EnvParam) : FunctionOracleComp (Unit ⊕ Unit) Bool :=
  (envPartyCall e.replyBound (0, .keyGen) >>= fun _ =>
    envTickCall e.replyBound .tickKeyGen >>= fun _ =>
      envPartyCall e.replyBound (0, .pollKey)) >>= fun kr =>
    if replyHasKey kr then envBody forger (e, replyGetKey kr) else pure false

private theorem isOraclePPTOn_envWord {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPTOn encEnvParam encBool (envWord forger) := by
  have _ := isOraclePPTOn_envRun hforger
  have _ := isOraclePPTOn_envPost
  have _ := computable_replyHasKey
  have _ := computable_replyGetKey
  realize_ppt [envWord, envBody]

private theorem envWord_eq_lowerWith (forger : Forger) (e : EnvParam) :
    envWord forger e = ProbOracleComp.lowerWith (WordInterface.exec sigPartyPort sigRealNetPort)
      e.replyBound (sigForgerEnv forger e.secParam e.aux) := by
  simp only [envWord, envBody, envPost, sigForgerEnv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun kr => ?_
  rcases kr with _ | (pk | _ | _) <;> try rfl
  simp only [replyHasKey, replyGetKey, ↓reduceIte, ProbOracleComp.simulate_bind]
  rw [show (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (envSignWord e.replyBound)) (forger e.secParam pk)).run [] =
      ProbOracleComp.simulate
        ((WordInterface.exec sigPartyPort sigRealNetPort).lowerQuery e.replyBound)
        ((OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          sigForgerSignHandler) (forger e.secParam pk)).run []) from by
    rw [← ProbOracleComp.lowerWith, lowerWith_run_interpret]
    congr 1]
  refine bind_congr fun ⟨⟨msg, sig⟩, log⟩ => ?_
  cases log.contains msg
  · simp only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      Function.comp_def]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun vr => ?_
    rcases vr with _ | (_ | _ | _) <;> rfl
  · simp only [↓reduceIte, ProbOracleComp.simulate_pure]
    rfl

/-- Reduction efficiency witness: `sigForgerEnv forger` is a uniform strict-PPT UC environment at
`sigPartyPort` and `sigRealNetPort` whenever `forger` is uniform strict oracle PPT. -/
theorem isPPT_sigForgerEnv {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    (sigForgerEnv forger).IsPPT sigPartyPort sigRealNetPort :=
  (isOraclePPTOn_envWord hforger).of_eq (envWord_eq_lowerWith forger)

end Cslib.Crypto.Protocols.UC
