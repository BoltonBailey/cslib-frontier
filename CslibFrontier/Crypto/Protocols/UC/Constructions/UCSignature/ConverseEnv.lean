/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen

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
    WordOracleComp (Unit ⊕ Unit) (Option SigOutput) :=
  sigPartyPort.replyDecoder.decode <$> (List.take limit <$>
    ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
      (.inl (), sigPartyPort.query q))

private abbrev envTickCall (limit : ℕ) (t : SigNetQ) :
    WordOracleComp (Unit ⊕ Unit) SigRealR :=
  sigRealNetPort.replyDecoder.decode <$> (List.take limit <$>
    ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
      (.inr (), sigRealNetPort.query (.inr t)))

private def replyHasKey : Option SigOutput → Bool
  | some (.key _) => true
  | _ => false

private def replyGetKey : Option SigOutput → List Bool
  | some (.key pk) => pk
  | _ => []

private def replyGetSig : Option SigOutput → List Bool
  | some (.signature sig) => sig
  | _ => []

private def replyGetVer : Option SigOutput → Bool
  | some (.verified ok) => ok
  | _ => false

private theorem computable_replySum :
    ComputableInPolyTime (fun o : Option SigOutput => sigOutputEquiv (o.getD (.verified false)))
      sigPartyPort.reply (encSum encBits (encSum encBits encBool)) :=
  (ComputableInPolyTime.of_eq (f := (sigOutputEquiv : SigOutput → _)) fun _ => rfl).comp
    (((ComputableInPolyTime.optionGetD sigIOPort.reply).comp
      (ComputableInPolyTime.id'.prod
        (ComputableInPolyTime.const (SigOutput.verified false)))).of_enc_eq fun _ => rfl)

private theorem computable_sigInputEquiv_symm :
    ComputableInPolyTime (sigInputEquiv.symm : _ → SigInput)
      (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
        (encSum (encPair encBits (encPair encBits encBits)) encUnit)))))
      sigIOPort.query :=
  ComputableInPolyTime.of_eq fun a => by simp [sigIOPort]

private theorem computable_replyHasKey :
    ComputableInPolyTime replyHasKey sigPartyPort.reply encBool :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const true)
    (ComputableInPolyTime.const false)).comp computable_replySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_replyGetKey :
    ComputableInPolyTime replyGetKey sigPartyPort.reply encBits :=
  ((ComputableInPolyTime.sumElim ComputableInPolyTime.id'
    (ComputableInPolyTime.const [])).comp computable_replySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_replyGetSig :
    ComputableInPolyTime replyGetSig sigPartyPort.reply encBits :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const [])
    (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
      (ComputableInPolyTime.const []))).comp computable_replySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_replyGetVer :
    ComputableInPolyTime replyGetVer sigPartyPort.reply encBool :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
      ComputableInPolyTime.id')).comp computable_replySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_signQuery :
    ComputableInPolyTime (fun msg : List Bool => ((0 : Fin 2), SigInput.sign msg))
      encBits sigPartyPort.query :=
  (ComputableInPolyTime.const (encIn := encBits) (encOut := encFinEnum (Fin 2)) 0).prod
    (computable_sigInputEquiv_symm.comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _))))

private theorem computable_verifyQuery :
    ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool =>
        ((1 : Fin 2), SigInput.verify t.1 t.2.1 t.2.2))
      (encPair encBits (encPair encBits encBits)) sigPartyPort.query :=
  (ComputableInPolyTime.const (encOut := encFinEnum (Fin 2)) 1).prod
    (computable_sigInputEquiv_symm.comp ((ComputableInPolyTime.sumInr _ _).comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _))))))

/-- Sequence two oracle-PPT computations, ignoring the first result. -/
private theorem isOraclePPTOn_seq {Op α β γ : Type} [DecidableEq Op]
    {encIn : α ↪ List Bool} {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {first : α → WordOracleComp Op β} {second : α → WordOracleComp Op γ}
    (h1 : IsOraclePPTOn encIn encMid first) (h2 : IsOraclePPTOn encIn encOut second) :
    IsOraclePPTOn encIn encOut (fun a => first a >>= fun _ => second a) :=
  h1.bind_with (second := fun a _ => second a)
    (h2.preprocess (ComputableInPolyTime.fst encIn encMid))

/-- One lowered three-step pull handshake `q1 → tick → q2` is uniform strict oracle PPT. -/
private theorem isOraclePPTOn_handshake {α : Type} {encIn : α ↪ List Bool}
    {q1 : α → Fin 2 × SigInput} (tick : SigNetQ) (q2 : Fin 2 × SigInput) {limit : α → ℕ}
    (hq1 : ComputableInPolyTime q1 encIn sigPartyPort.query)
    (hlim : ComputableInPolyTime limit encIn encUnary) :
    IsOraclePPTOn encIn sigPartyPort.reply (fun a =>
      envPartyCall (limit a) (q1 a) >>= fun _ =>
        envTickCall (limit a) tick >>= fun _ => envPartyCall (limit a) q2) :=
  isOraclePPTOn_seq
    ((IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit) hq1.encoding_comp hlim).map
      sigPartyPort.replyDecoder.computableInPolyTime)
    (isOraclePPTOn_seq
      ((IsOraclePPTOn.query_take (Sum.inr () : Unit ⊕ Unit)
        (ComputableInPolyTime.const (sigRealNetPort.query (.inr tick))) hlim).map
        sigRealNetPort.replyDecoder.computableInPolyTime)
      ((IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit)
        (ComputableInPolyTime.const (sigPartyPort.query q2)) hlim).map
        sigPartyPort.replyDecoder.computableInPolyTime))

private theorem lowerWith_run_interpret {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (h : Unit × List Bool → σ → ProbOracleComp E (List Bool × σ))
    (prog : WordOracleComp Unit α) (s : σ) :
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
    WordOracleComp (Unit ⊕ Unit) (List Bool × List (List Bool)) := do
  let _ ← envPartyCall limit (0, .sign req.2)
  let _ ← envTickCall limit .tickSign
  let sigReply ← envPartyCall limit (0, .pollSign)
  return (replyGetSig sigReply, req.2 :: log)

private theorem isOraclePPTOn_envSignWord :
    IsOraclePPTOn
      (encHandlerCall (encPair encEnvParam encBits) (encFinite Unit) (encList encBits))
      (encPair encBits (encList encBits))
      (fun x : (EnvParam × List Bool) × (Unit × List Bool) × List (List Bool) =>
        envSignWord x.1.1.replyBound x.2.1 x.2.2) := by
  let encH := encHandlerCall (encPair encEnvParam encBits) (encFinite Unit) (encList encBits)
  have hlim : ComputableInPolyTime (fun x => x.1.1.replyBound) encH encUnary := by
    unfold encH encHandlerCall; fun_prop
  have hmsg : ComputableInPolyTime (fun x => x.2.1.2) encH encBits := by
    unfold encH encHandlerCall; fun_prop
  have hlog : ComputableInPolyTime (fun x => x.2.2) encH (encList encBits) := by
    unfold encH encHandlerCall; fun_prop
  have hhs := isOraclePPTOn_handshake .tickSign (0, .pollSign) (computable_signQuery.comp hmsg) hlim
  have hmap : ComputableInPolyTime
      (fun p : ((EnvParam × List Bool) × (Unit × List Bool) × List (List Bool)) ×
        Option SigOutput => (replyGetSig p.2, p.1.2.1.2 :: p.1.2.2))
      (encPair encH sigPartyPort.reply) (encPair encBits (encList encBits)) :=
    (computable_replyGetSig.comp (ComputableInPolyTime.snd encH sigPartyPort.reply)).prod
      ((ComputableInPolyTime.cons encBits).comp
        ((hmsg.comp (ComputableInPolyTime.fst encH sigPartyPort.reply)).prod
          (hlog.comp (ComputableInPolyTime.fst encH sigPartyPort.reply))))
  exact (hhs.map_with (f := fun x r => (replyGetSig r, x.2.1.2 :: x.2.2)) hmap).congr
    fun _ _ _ _ => by simp only [envSignWord, map_eq_bind_pure_comp, bind_assoc]; rfl

private theorem isOraclePPTOn_envRun {forger : Forger}
    (hforger : IsOraclePPT (encPair encBits encBits) forger) :
    IsOraclePPTOn (encPair encEnvParam encBits)
      (encPair (encPair encBits encBits) (encList encBits))
      (fun a : EnvParam × List Bool =>
        (OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (envSignWord a.1.replyBound)) (forger a.1.secParam a.2)).run []) := by
  have hGrowth : PolyBounded (fun p : (EnvParam × List Bool) × List Bool =>
      (encPair (encPair encEnvParam encBits) encBits p).length) (fun p => 2 * p.2.length + 2) := by
    have hlen : ComputableInPolyTime (fun p : (EnvParam × List Bool) × List Bool => p.2.length)
        (encPair (encPair encEnvParam encBits) encBits) encUnary := by fun_prop
    exact ((PolyBounded.const 2).mul (by
      simpa only [encUnary_apply, List.length_replicate] using hlen.polyBounded_length)).add
      (PolyBounded.const 2)
  refine IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (stateEncoding := encList encBits) (operationEncoding := encFinite Unit)
    (prepare := fun a : EnvParam × List Bool => (a.1.secParam, a.2))
    (initial := fun _ => ([] : List (List Bool))) (growth := fun _ w => 2 * w.length + 2)
    hforger.on (by fun_prop) isOraclePPTOn_envSignWord (ComputableInPolyTime.const [])
    (fun _ _ => True) (fun _ => trivial) hGrowth fun _ _ _ _ _ hres => ⟨trivial, ?_⟩
  simp only [envSignWord, OracleComp.mem_supportWith_bind_iff] at hres
  obtain ⟨_, _, _, _, _, _, hpure⟩ := hres
  obtain rfl := OracleComp.eq_of_mem_supportWith_pure hpure
  enc_len

private def envPost
    (p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool)) :
    WordOracleComp (Unit ⊕ Unit) Bool :=
  if p.2.2.contains p.2.1.1 then pure false
  else replyGetVer <$> (envPartyCall p.1.1.replyBound (1, .verify p.1.2 p.2.1.1 p.2.1.2) >>=
    fun _ => envTickCall p.1.1.replyBound .tickVerify >>=
    fun _ => envPartyCall p.1.1.replyBound (1, .pollVerify))

private theorem isOraclePPTOn_envPost :
    IsOraclePPTOn
      (encPair (encPair encEnvParam encBits) (encPair (encPair encBits encBits) (encList encBits)))
      encBool envPost := by
  let encPost :=
    encPair (encPair encEnvParam encBits) (encPair (encPair encBits encBits) (encList encBits))
  have htrip : ComputableInPolyTime
      (fun p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool) =>
        (p.1.2, p.2.1.1, p.2.1.2))
      encPost (encPair encBits (encPair encBits encBits)) := by
    unfold encPost; fun_prop
  have hlim : ComputableInPolyTime
      (fun p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool) =>
        p.1.1.replyBound)
      encPost encUnary := by
    unfold encPost; fun_prop
  have hVerify : IsOraclePPTOn encPost encBool
      (fun p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool) =>
        replyGetVer <$> (envPartyCall p.1.1.replyBound (1, .verify p.1.2 p.2.1.1 p.2.1.2) >>=
          fun _ => envTickCall p.1.1.replyBound .tickVerify >>=
          fun _ => envPartyCall p.1.1.replyBound (1, .pollVerify))) :=
    (isOraclePPTOn_handshake .tickVerify (1, .pollVerify)
      (computable_verifyQuery.comp htrip) hlim).map computable_replyGetVer
  have hContains : ComputableInPolyTime
      (fun p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool) =>
        p.2.2.contains p.2.1.1) encPost encBool :=
    (ComputableInPolyTime.decide_mem (encIn := encPost) (encA := encBits)
      (list := fun p => p.2.2) (value := fun p => p.2.1.1)
      (by unfold encPost; fun_prop) (by unfold encPost; fun_prop)).of_enc_eq fun _ => by simp
  exact IsOraclePPTOn.cond hContains (ComputableInPolyTime.const false).isOraclePPTOn hVerify

private def envBody (forger : Forger) (a : EnvParam × List Bool) :
    WordOracleComp (Unit ⊕ Unit) Bool :=
  (OracleComp.interpret (OracleComp.sumHandler
    (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
    (envSignWord a.1.replyBound)) (forger a.1.secParam a.2)).run [] >>= fun out => envPost (a, out)

private def envWord (forger : Forger) (e : EnvParam) : WordOracleComp (Unit ⊕ Unit) Bool :=
  (envPartyCall e.replyBound (0, .keyGen) >>= fun _ =>
    envTickCall e.replyBound .tickKeyGen >>= fun _ =>
      envPartyCall e.replyBound (0, .pollKey)) >>= fun kr =>
    if replyHasKey kr then envBody forger (e, replyGetKey kr) else pure false

private theorem isOraclePPTOn_envWord {forger : Forger}
    (hforger : IsOraclePPT (encPair encBits encBits) forger) :
    IsOraclePPTOn encEnvParam encBool (envWord forger) := by
  have hBody : IsOraclePPTOn (encPair encEnvParam encBits) encBool (envBody forger) :=
    (isOraclePPTOn_envRun hforger).bind_with
      (second := fun a out => envPost (a, out)) isOraclePPTOn_envPost
  have hKey := isOraclePPTOn_handshake (encIn := encEnvParam)
    (q1 := fun _ : EnvParam => ((0 : Fin 2), SigInput.keyGen)) .tickKeyGen (0, .pollKey)
    (limit := fun e : EnvParam => e.replyBound)
    (ComputableInPolyTime.const ((0 : Fin 2), SigInput.keyGen)) (by fun_prop)
  have hBranch : IsOraclePPTOn (encPair encEnvParam sigPartyPort.reply) encBool
      (fun p : EnvParam × Option SigOutput =>
        if replyHasKey p.2 then envBody forger (p.1, replyGetKey p.2) else pure false) :=
    IsOraclePPTOn.cond
      (computable_replyHasKey.comp (ComputableInPolyTime.snd encEnvParam sigPartyPort.reply))
      (hBody.preprocess ((ComputableInPolyTime.fst encEnvParam sigPartyPort.reply).prod
        (computable_replyGetKey.comp (ComputableInPolyTime.snd encEnvParam sigPartyPort.reply))))
      (ComputableInPolyTime.const false).isOraclePPTOn
  exact hKey.bind_with (second := fun e kr =>
    if replyHasKey kr then envBody forger (e, replyGetKey kr) else pure false) hBranch

private theorem envWord_eq_lowerWith (forger : Forger) (e : EnvParam) :
    envWord forger e = ProbOracleComp.lowerWith (WordInterface.exec sigPartyPort sigRealNetPort)
      e.replyBound (sigForgerEnv forger e.secParam e.aux) := by
  simp only [envWord, envBody, envPost, sigForgerEnv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun kr => ?_
  rcases kr with _ | (pk | _ | _)
  · rfl
  · simp only [replyHasKey, replyGetKey, ↓reduceIte, ProbOracleComp.simulate_bind]
    have hsim : (OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (envSignWord e.replyBound)) (forger e.secParam pk)).run [] =
        ProbOracleComp.simulate
          ((WordInterface.exec sigPartyPort sigRealNetPort).lowerQuery e.replyBound)
          ((OracleComp.interpret (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            sigForgerSignHandler) (forger e.secParam pk)).run []) := by
      rw [← ProbOracleComp.lowerWith, lowerWith_run_interpret]
      congr 1
    rw [hsim]
    refine bind_congr fun ⟨⟨msg, sig⟩, log⟩ => ?_
    cases log.contains msg
    · simp only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        Function.comp_def]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun vr => ?_
      rcases vr with _ | (_ | _ | _) <;> rfl
    · simp only [↓reduceIte, ProbOracleComp.simulate_pure]; rfl
  · rfl
  · rfl

/-- Reduction efficiency witness: `sigForgerEnv forger` is a uniform strict-PPT UC environment at
`sigPartyPort` and `sigRealNetPort` whenever `forger` is uniform strict oracle PPT. -/
theorem isPPT_sigForgerEnv {forger : Forger}
    (hforger : IsOraclePPT (encPair encBits encBits) forger) :
    (sigForgerEnv forger).IsPPT sigPartyPort sigRealNetPort :=
  (isOraclePPTOn_envWord hforger).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (envWord_eq_lowerWith forger e)

end Cslib.Crypto.Protocols.UC
