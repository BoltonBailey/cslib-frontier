/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Ports
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# Polynomial-time certificate of the signature simulator

For a signature scheme `S` over bit strings, the simulator `sigSim S` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean` generates a key pair, forwards
the inputs of corrupted parties to the functionality `fsig`, and answers the three scheduling
queries of the signature protocol by calls to the backdoor of `fsig`, signing and verifying with
its own keys. This module certifies that `sigSim S` is a strict polynomial-time machine at the
word ports of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Ports.lean`, in the
sense of `Cslib.Crypto.Protocols.UC.PPTCertificate`, and that so is its composition with every
strict polynomial-time adversary. It also fixes the profiles
(`Cslib.Crypto.Protocols.UC.Computational.Profile`) of the signature protocol and of `fsig`.

The certificate holds for every scheme, because a scheme carries the polynomial-time
certificates of its three algorithms as fields. The state of the simulator is its key pair,
which no activation changes, and each reply is the reply of `fsig`, read up to the reply bound
of the parameter, or `()`.

This is the word-interface and certificate layer that a computational realization statement
needs. The statement that the signature protocol realizes `fsig` for an unforgeable scheme, in
the sense of `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn` between `sigSource` and
`sigTarget`, and its converse are not proved here; they are tracked in #6043, #5293 and #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigSimCertificate`: the strict polynomial-time certificate of
  `sigSim S`.
* `Cslib.Crypto.Protocols.UC.SigReplyFit`: a computable cap on the replies of the signature
  protocol to one environment.
* `Cslib.Crypto.Protocols.UC.sigSource`, `Cslib.Crypto.Protocols.UC.sigTarget`: the profiles of
  the signature protocol and of `fsig`.

## Main results

* `Cslib.Crypto.Protocols.UC.sigSim_isReplyBounded`: the replies of the simulator are polynomially
  bounded.
* `Cslib.Crypto.Protocols.UC.compSim_sigSim_isPPT`: the simulator composed with a strict
  polynomial-time adversary is a strict polynomial-time adversary for `fsig`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239, August 15 revision), Sections 2.2 and 2.3: the
  signature functionality and its CMA equivalence.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model, the certificates and the profiles are constructions of this
  library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### The simulator at the word level -/

/-- The state codec of `sigSim`: a key pair `(pk, sk)` as the framed public key followed by the
secret key. -/
private def sigKeyCodec : WordCodec (List Bool × List Bool) where
  enc := encPair encBits encBits
  decode := (Decoder.pair Decoder.bits Decoder.bits).decode
  decode_enc := (Decoder.pair Decoder.bits Decoder.bits).decode_enc

private abbrev SigRealQ : Type := RoutedNetQ 2 SigInput SigNetQ
private abbrev SigRealR : Type := RoutedNetR SigOutput Unit
private abbrev SigIdealQ : Type := RoutedNetQ 2 SigInput SigBackQ
private abbrev SigIdealR : Type := RoutedNetR SigOutput SigBackR

/-- One call to the network port of `fsig`, lowered to words with the reply cut at `limit`
bits. -/
private abbrev simCall (limit : ℕ) (q : SigIdealQ) : WordOracleComp Unit SigIdealR :=
  (WordInterface.net sigIdealNetPort).lowerQuery limit q

/-- The reply of `sigSim` to an input of a corrupted party, from the reply of `fsig`. -/
private def simPartyReply : SigIdealR → SigRealR
  | .inl out => .inl out
  | .inr _ => .inl none

/-- The message that `fsig` reports as waiting for a signature, if the reply is such a report. -/
private def signRequest : SigIdealR → Option (List Bool)
  | .inr (.signPending msg) => msg
  | _ => none

/-- The verification request that `fsig` reports as unanswered, if the reply is such a report. -/
private def verifyRequest : SigIdealR → Option (List Bool × List Bool × List Bool)
  | .inr (.verifyPending req) => req
  | _ => none

/-- The pending verification triple of a backdoor reply, defaulting to empty words. -/
private def verifyTriple (r : SigIdealR) : List Bool × List Bool × List Bool :=
  (verifyRequest r).getD ([], [], [])

/-- The query that `sigSim` sends on an input of a corrupted party; the value on a scheduling
query is not used. -/
private def simForward : SigRealQ → SigIdealQ :=
  Sum.elim Sum.inl fun _ => Sum.inr SigBackQ.pollKeyGen

/-- The kind of an activation of `sigSim`: an input of a corrupted party, or one of the three
scheduling queries. -/
private def simTag : SigRealQ → Unit ⊕ Unit ⊕ Unit ⊕ Unit :=
  Sum.elim (fun _ => Sum.inl ()) fun t => Sum.inr (sigNetQEquiv t)

/-- The calls of a scheduling activation of `sigSim S` with the key pair `keys`, at the word
level, with replies cut at `limit` bits. -/
private def simTick (S : WordSignatureScheme) (limit : ℕ) (keys : List Bool × List Bool) :
    SigNetQ → WordOracleComp Unit Unit
  | .tickKeyGen => (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverKeyGen keys.1))
  | .tickSign => do
    let r ← simCall limit (Sum.inr SigBackQ.pollSign)
    if (signRequest r).isSome then do
      let sig ← ProbOracleComp.sample (S.sign keys.2 ((signRequest r).getD []))
      (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverSign sig))
    else pure ()
  | .tickVerify => do
    let r ← simCall limit (Sum.inr SigBackQ.pollVerify)
    if (verifyRequest r).isSome then
      let (pk, msg, sig) := verifyTriple r
      (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverVerify (S.verify pk msg sig)))
    else pure ()

/-- The reply of an activation of `sigSim S` with the key pair `keys`, at the word level, with
replies cut at `limit` bits. -/
private def simWord (S : WordSignatureScheme) (limit : ℕ) (keys : List Bool × List Bool) :
    SigRealQ → WordOracleComp Unit SigRealR
  | .inl p => simPartyReply <$> simCall limit (Sum.inl p)
  | .inr t => (fun _ => Sum.inr ()) <$> simTick S limit keys t

/-- An activation of `sigSim S`, lowered to words, is its word-level reply with the key pair
unchanged. -/
private theorem lowerWith_sigSim_handle (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (q : SigRealQ) (keys : List Bool × List Bool) :
    ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort) limit
        (((sigSim S κ C).handle q).run keys) =
      (fun r => (r, keys)) <$> simWord S limit keys q := by
  obtain ⟨pk, sk⟩ := keys
  rcases q with p | (_ | _ | _)
  · simp only [sigSim, simWord, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun r => ?_
    rcases r with _ | _ <;> rfl
  · simp only [sigSim, simWord, simTick, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    rfl
  · simp only [sigSim, simWord, simTick, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun r => ?_
    rcases r with o | (b | (_ | msg) | v | _) <;>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, signRequest, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte, Option.getD_some, bind_pure_comp, map_pure, map_bind,
        Functor.map_map] <;> rfl
  · simp only [sigSim, simWord, simTick, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun r => ?_
    rcases r with o | (b | m | (_ | ⟨pk', msg, sig⟩) | _) <;>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, verifyTriple, verifyRequest, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Option.getD_some, bind_pure_comp,
        map_pure, Functor.map_map] <;> rfl

/-! ### Polynomial-time pieces -/

private theorem computable_sigBackREquiv :
    ComputableInPolyTime (sigBackREquiv : SigBackR → _) sigBackPort.reply
      (encSum encBool (encSum (encOption encBits)
        (encSum (encOption (encPair encBits (encPair encBits encBits))) encUnit))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computable_sigBackQEquiv_symm :
    ComputableInPolyTime (sigBackQEquiv.symm : _ → SigBackQ)
      (encSum encUnit (encSum encBits (encSum encUnit (encSum encBits (encSum encUnit encBool)))))
      sigBackPort.query :=
  ComputableInPolyTime.of_eq fun a => by simp [sigBackPort]

private theorem computable_simPartyReply :
    ComputableInPolyTime simPartyReply sigIdealNetPort.reply sigRealNetPort.reply :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.sumInl sigPartyPort.reply sigTickPort.reply)
    (ComputableInPolyTime.const (encIn := sigBackPort.reply) (Sum.inl none))).of_enc_eq
      fun r => by rcases r with _ | _ <;> rfl

private theorem computable_signRequest :
    ComputableInPolyTime signRequest sigIdealNetPort.reply (encOption encBits) :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.const (encIn := sigPartyPort.reply) (encOut := encOption encBits) none)
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
        (ComputableInPolyTime.const none))).comp computable_sigBackREquiv)).of_enc_eq
      fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

private theorem computable_verifyRequest :
    ComputableInPolyTime verifyRequest sigIdealNetPort.reply
      (encOption (encPair encBits (encPair encBits encBits))) :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.const (encIn := sigPartyPort.reply)
      (encOut := encOption (encPair encBits (encPair encBits encBits))) none)
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
        (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
          (ComputableInPolyTime.const none)))).comp computable_sigBackREquiv)).of_enc_eq
      fun r => by rcases r with _ | (_ | _ | _ | _) <;> rfl

private theorem computable_simForward :
    ComputableInPolyTime simForward sigRealNetPort.query sigIdealNetPort.query :=
  ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl sigPartyPort.query sigBackPort.query)
    (ComputableInPolyTime.const (Sum.inr SigBackQ.pollKeyGen))

private theorem computable_simTag :
    ComputableInPolyTime simTag sigRealNetPort.query
      (encSum encUnit (encSum encUnit (encSum encUnit encUnit))) :=
  ComputableInPolyTime.sumElim (ComputableInPolyTime.const (Sum.inl ()))
    ((ComputableInPolyTime.sumInr encUnit (encSum encUnit (encSum encUnit encUnit))).comp
      (ComputableInPolyTime.of_eq fun _ => rfl))

private theorem computable_deliverKeyGen :
    ComputableInPolyTime (fun pk : List Bool => (Sum.inr (SigBackQ.deliverKeyGen pk) : SigIdealQ))
      encBits sigIdealNetPort.query :=
  (ComputableInPolyTime.sumInr sigPartyPort.query sigBackPort.query).comp
    (computable_sigBackQEquiv_symm.comp
      ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _)))

private theorem computable_deliverSign :
    ComputableInPolyTime (fun sig : List Bool => (Sum.inr (SigBackQ.deliverSign sig) : SigIdealQ))
      encBits sigIdealNetPort.query :=
  (ComputableInPolyTime.sumInr sigPartyPort.query sigBackPort.query).comp
    (computable_sigBackQEquiv_symm.comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _)))))

private theorem computable_deliverVerify :
    ComputableInPolyTime (fun ok : Bool => (Sum.inr (SigBackQ.deliverVerify ok) : SigIdealQ))
      encBool sigIdealNetPort.query :=
  (ComputableInPolyTime.sumInr sigPartyPort.query sigBackPort.query).comp
    (computable_sigBackQEquiv_symm.comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
          (ComputableInPolyTime.sumInr _ _))))))

/-- One lowered call to the network port of `fsig` is strict oracle polynomial time when its
query and its reply limit are computed in polynomial time. -/
private theorem isOraclePPTOn_simCall {α : Type} {input : α ↪ List Bool} {q : α → SigIdealQ}
    {limit : α → ℕ} (hq : ComputableInPolyTime q input sigIdealNetPort.query)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input sigIdealNetPort.reply (fun a => simCall (limit a) (q a)) :=
  (IsOraclePPTOn.query_take () hq.encoding_comp hlimit).map
    sigIdealNetPort.replyDecoder.computableInPolyTime

/-- The word-level activation of `sigSim S`, with the reply and the key pair re-encoded, is strict
oracle polynomial time in the parameter, the request word and the state word. -/
private theorem isOraclePPTOn_simWord (S : WordSignatureScheme) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encPair encBits encBits)
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (fun r => (sigRealNetPort.reply r, sigKeyCodec.enc (sigKeyCodec.decode x.2.2))) <$>
          simWord S x.1.replyBound (sigKeyCodec.decode x.2.2)
            (sigRealNetPort.queryDecoder.decode x.2.1.2)) := by
  let T := PPTParam 2 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let rE := sigIdealNetPort.reply
  let req := fun x : T => sigRealNetPort.queryDecoder.decode x.2.1.2
  let keys := fun x : T => sigKeyCodec.decode x.2.2
  let lim := fun x : T => x.1.replyBound
  let out := fun (x : T) (r : SigRealR) => (sigRealNetPort.reply r, sigKeyCodec.enc (keys x))
  have hreq : ComputableInPolyTime req E sigRealNetPort.query :=
    sigRealNetPort.queryDecoder.computableInPolyTime.comp (by unfold E T encHandlerCall; fun_prop)
  have hkeys : ComputableInPolyTime keys E (encPair encBits encBits) :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      (by unfold E T encHandlerCall; fun_prop)
  have hlim : ComputableInPolyTime lim E encUnary := by unfold lim E T encHandlerCall; fun_prop
  have hout : ComputableInPolyTime (fun x : T => out x (Sum.inr ())) E
      (encPair encBits encBits) :=
    (ComputableInPolyTime.const (sigRealNetPort.reply (Sum.inr ()))).prod hkeys.encoding_comp
  have hunit : ComputableInPolyTime (fun _ : SigIdealR => ()) rE encUnit :=
    ComputableInPolyTime.const ()
  have hparty : IsOraclePPTOn E (encPair encBits encBits)
      (fun x : T => (fun r => out x (simPartyReply r)) <$>
        simCall (lim x) (simForward (req x))) :=
    (isOraclePPTOn_simCall (computable_simForward.comp hreq) hlim).map_with
      (f := fun x r => out x (simPartyReply r))
      (((computable_simPartyReply.comp (ComputableInPolyTime.snd E rE)).encoding_comp).prod
        ((hkeys.comp (ComputableInPolyTime.fst E rE)).encoding_comp))
  have hkeyGen : IsOraclePPTOn E (encPair encBits encBits)
      (fun x : T => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickKeyGen) :=
    ((isOraclePPTOn_simCall (computable_deliverKeyGen.comp
      ((ComputableInPolyTime.fst encBits encBits).comp hkeys)) hlim).map hunit).map_with
      (f := fun x _ => out x (Sum.inr ())) (hout.comp (ComputableInPolyTime.fst E encUnit))
  have hpoll : ∀ (poll : SigIdealQ) {c : T × SigIdealR → Bool}
      {yes : T × SigIdealR → WordOracleComp Unit Unit},
      ComputableInPolyTime c (encPair E rE) encBool →
      IsOraclePPTOn (encPair E rE) encUnit yes →
      IsOraclePPTOn E (encPair encBits encBits)
        (fun x : T => (fun _ => out x (Sum.inr ())) <$> (do
          let r ← simCall (lim x) poll
          if c (x, r) then yes (x, r) else pure () : WordOracleComp Unit Unit)) :=
    fun poll _ _ hc hyes =>
      (IsOraclePPTOn.bind_with (isOraclePPTOn_simCall (ComputableInPolyTime.const poll) hlim)
        (IsOraclePPTOn.cond hc hyes
          (ComputableInPolyTime.const (encOut := encUnit) ()).isOraclePPTOn)).map_with
        (f := fun x _ => out x (Sum.inr ())) (hout.comp (ComputableInPolyTime.fst E encUnit))
  have hsign : IsOraclePPTOn E (encPair encBits encBits)
      (fun x : T => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickSign) := by
    have hdeliver : IsOraclePPTOn (encPair (encPair E rE) encBits) encUnit
        (fun a : (T × SigIdealR) × List Bool =>
          (fun _ => ()) <$> simCall (lim a.1.1) (Sum.inr (SigBackQ.deliverSign a.2))) :=
      (isOraclePPTOn_simCall
        (computable_deliverSign.comp (ComputableInPolyTime.snd (encPair E rE) encBits))
        (hlim.comp ((ComputableInPolyTime.fst E rE).comp
          (ComputableInPolyTime.fst (encPair E rE) encBits)))).map hunit
    have hyes : IsOraclePPTOn (encPair E rE) encUnit
        (fun a : T × SigIdealR => do
          let sig ← ProbOracleComp.sample (S.sign (keys a.1).2 ((signRequest a.2).getD []))
          (fun _ => ()) <$> simCall (lim a.1) (Sum.inr (SigBackQ.deliverSign sig))) :=
      IsOraclePPTOn.bind_with
        (S.isPPTOn_sign_comp
          ((ComputableInPolyTime.snd encBits encBits).comp
            (hkeys.comp (ComputableInPolyTime.fst E rE)))
          ((ComputableInPolyTime.optionGetD encBits).comp
            ((computable_signRequest.comp (ComputableInPolyTime.snd E rE)).prod
              (ComputableInPolyTime.const [])))).isOraclePPTOn
        hdeliver
    exact hpoll (Sum.inr SigBackQ.pollSign)
      (computable_signRequest.comp (ComputableInPolyTime.snd E rE)).optionIsSome hyes
  have hverify : IsOraclePPTOn E (encPair encBits encBits)
      (fun x : T => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickVerify) := by
    have htrip : ComputableInPolyTime (fun a : T × SigIdealR => verifyTriple a.2) (encPair E rE)
        (encPair encBits (encPair encBits encBits)) :=
      (ComputableInPolyTime.optionGetD _).comp
        ((computable_verifyRequest.comp (ComputableInPolyTime.snd E rE)).prod
          (ComputableInPolyTime.const ([], [], [])))
    have hrest := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp htrip
    have hverdict : ComputableInPolyTime
        (fun a : T × SigIdealR =>
          let (pk, msg, sig) := verifyTriple a.2
          S.verify pk msg sig)
        (encPair E rE) encBool :=
      S.computableInPolyTime_verify_comp
        ((ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp htrip)
        ((ComputableInPolyTime.fst encBits encBits).comp hrest)
        ((ComputableInPolyTime.snd encBits encBits).comp hrest)
    have hyes : IsOraclePPTOn (encPair E rE) encUnit
        (fun a : T × SigIdealR =>
          let (pk, msg, sig) := verifyTriple a.2
          (fun _ => ()) <$> simCall (lim a.1)
            (Sum.inr (SigBackQ.deliverVerify (S.verify pk msg sig)))) :=
      (isOraclePPTOn_simCall (computable_deliverVerify.comp hverdict)
        (hlim.comp (ComputableInPolyTime.fst E rE))).map hunit
    exact hpoll (Sum.inr SigBackQ.pollVerify)
      (computable_verifyRequest.comp (ComputableInPolyTime.snd E rE)).optionIsSome hyes
  let branch : Unit ⊕ Unit ⊕ Unit ⊕ Unit → T → WordOracleComp Unit (List Bool × List Bool)
    | .inl _ => fun x => (fun r => out x (simPartyReply r)) <$>
        simCall (lim x) (simForward (req x))
    | .inr (.inl _) => fun x => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickKeyGen
    | .inr (.inr (.inl _)) => fun x => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickSign
    | .inr (.inr (.inr _)) => fun x => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickVerify
  have impl := IsOraclePPTOn.finite_cases (branch := branch) (computable_simTag.comp hreq) (by
    rintro (_ | _ | _ | _)
    · exact hparty
    · exact hkeyGen
    · exact hsign
    · exact hverify)
  refine impl.congr fun x σ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  change branch (simTag (req x)) x = (fun r => out x r) <$> simWord S (lim x) (keys x) (req x)
  rcases hq : req x with p | (_ | _ | _)
  · change (fun r => out x (simPartyReply r)) <$> simCall (lim x) (simForward (req x)) = _
    rw [hq]
    exact (Functor.map_map simPartyReply (fun r => out x r) _).symm
  all_goals exact (Functor.map_map _ _ _).symm

/-- A word activation of `sigSim S` under `sigKeyCodec` is its word-level reply, with the reply
and the unchanged key pair re-encoded. -/
private theorem wordHandle_sigSim (S : WordSignatureScheme) (p : PPTParam 2)
    (request : Unit × List Bool) (state : List Bool) :
    wordHandle (sigSim S) (WordInterface.net sigIdealNetPort) (WordInterface.net sigRealNetPort)
        (fun _ _ => sigKeyCodec) p request state =
      (fun r => (sigRealNetPort.reply r, sigKeyCodec.enc (sigKeyCodec.decode state))) <$>
        simWord S p.replyBound (sigKeyCodec.decode state)
          (sigRealNetPort.queryDecoder.decode request.2) :=
  (congrArg (Functor.map fun result : SigRealR × (List Bool × List Bool) =>
      (sigRealNetPort.reply result.1, sigKeyCodec.enc result.2))
    (lowerWith_sigSim_handle S p.secParam p.corrupted p.replyBound
      (sigRealNetPort.queryDecoder.decode request.2) (sigKeyCodec.decode state))).trans
    (Functor.map_map _ _ _)

/-- Every supported lowered activation of `sigSim S` leaves its key pair unchanged. -/
private theorem sigSim_lowerWith_snd_eq (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (limit : ℕ) (q : SigRealQ) (s : (sigSim S κ C).State)
    {y : SigRealR × (sigSim S κ C).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
      limit (((sigSim S κ C).handle q).run s))) :
    y.2 = s := by
  have hmem := (congrArg (fun prog => y ∈ OracleComp.support prog)
    (lowerWith_sigSim_handle S κ C limit q s)).mp hy
  obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
  rfl

/-! ### The certificate -/

/-- Library construction (no cited definition): the strict polynomial-time certificate of the
simulator `sigSim S`, importing the network port of `fsig` behind static-corruption routing and
exporting that of `sigProtocol S`. The state is the key pair of the simulator, which no
activation changes, so the growth bound is `0`. The polynomial-time fields of `S` certify the
initial key generation, the signing call and the verification call. -/
def sigSimCertificate (S : WordSignatureScheme) :
    PPTCertificate (sigSim S) (WordInterface.net sigIdealNetPort)
      (WordInterface.net sigRealNetPort) where
  codec _ _ := sigKeyCodec
  init := IsPPTOn.map
    (S.isPPTOn_keyGen_comp (encIn := encPPTParam 2) (n := fun p => p.secParam) (by fun_prop))
    (ComputableInPolyTime.of_eq fun _ => rfl)
  handle := (isOraclePPTOn_simWord S).congr fun x _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t)
      (wordHandle_sigSim S x.1 x.2.1 x.2.2).symm
  normalize := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve := fun p request s result hresult => by
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have hy2 := sigSim_lowerWith_snd_eq S p.secParam p.corrupted p.replyBound _ _ hy
    exact le_of_eq (congrArg (fun k : List Bool × List Bool => (sigKeyCodec.enc k).length)
      (hy2.trans (sigKeyCodec.decode_enc s)))

/-- Library infrastructure (no cited result): every reply of `sigSim S` has length bounded by a
polynomial in the encoded parameter alone. The reply to an input of a corrupted party is the
reply of `fsig`, of which at most `p.replyBound` bits are read; the reply to a scheduling query
is `()`. -/
theorem sigSim_isReplyBounded (S : WordSignatureScheme) :
    Machine.IsReplyBounded (sigSim S) (WordInterface.net sigIdealNetPort)
      (WordInterface.net sigRealNetPort) := by
  obtain ⟨bound, hbound, hfit⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net sigIdealNetPort)
  refine ⟨fun p => bound p + 1, hbound.add (PolyBounded.const 1), fun p q s x hx => ?_⟩
  have hmem := (congrArg (fun prog => x ∈ OracleComp.support prog)
    (lowerWith_sigSim_handle S p.secParam p.corrupted p.replyBound q s)).mp hx
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
  rcases q with i | t
  · obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ha
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    refine le_trans ?_ (Nat.add_le_add_right (hfit p (Sum.inl i) w) 1)
    generalize (WordInterface.net sigIdealNetPort).decodeReply (Sum.inl i)
      (List.take p.replyBound w) = a
    rcases a with o | b
    · exact Nat.le_succ _
    · exact Nat.le_add_left 1 _
  · obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact Nat.le_add_left 1 _

/-- No activation of `sigSim S` changes its key pair, so the encoded state stays within capacity
`0` for `PPTCertificate.isPPT_comp_of_replyBounded_boundedState`. -/
private theorem sigSim_boundedState (S : WordSignatureScheme) (p : PPTParam 2)
    (q : RoutedNetQ 2 SigInput SigNetQ) (s : (sigSim S p.secParam p.corrupted).State)
    (y : RoutedNetR SigOutput Unit × (sigSim S p.secParam p.corrupted).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
      p.replyBound (((sigSim S p.secParam p.corrupted).handle q).run s))) :
    (((sigSimCertificate S).codec p.secParam p.corrupted).enc y.2).length ≤
      max 0 (((sigSimCertificate S).codec p.secParam p.corrupted).enc s).length := by
  rw [sigSim_lowerWith_snd_eq S p.secParam p.corrupted p.replyBound q s hy]
  exact le_max_right _ _

/-- Library infrastructure (no cited result): the simulator `sigSim S` composed with a strict
polynomial-time adversary for the signature protocol is a strict polynomial-time adversary for
`fsig`. -/
theorem compSim_sigSim_isPPT (S : WordSignatureScheme) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : A.IsPPT sigRealNetPort control) :
    (compSim (sigSim S) A).IsPPT sigIdealNetPort control := by
  obtain ⟨a⟩ := hA
  exact a.isPPT_comp_of_replyBounded_boundedState (sigSimCertificate S)
    (sigSim_isReplyBounded S) (fun _ => 0) (PolyBounded.const 0) (sigSim_boundedState S)

/-! ### Endpoint profiles -/

/-- Library construction (no cited definition): a polynomial-time computable cap, in the sense
of `Computational.ReplyCap`, on the encoded replies that the corruption-routed signature protocol
gives to the environment `Z` on its reachable activations. The capped machine is the protocol
together with its private resource, so it imports nothing, and the cap covers the keys and the
signatures that the resource computes. The certificates of `S` bound the length of a signature
by a polynomial in the lengths of the key and of the message, so such a cap is a condition on
`S` and `Z` together. -/
@[expose] def SigReplyFit (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) : Prop :=
  Computational.ReplyCap (fun κ set => corruptRouter set (sigProtocol S κ set))
    WordInterface.empty sigPartyPort sigRealNetPort C Z

/-- Library construction (no cited definition): the profile of the signature protocol of `S` at
the control port `ctl`. Adversaries are encoded at `sigRealNetPort`. A test is admitted when the
replies of the adversary to the environment are capped and the replies of the protocol to the
environment that runs the adversary internally are capped (`SigReplyFit`). -/
@[expose] def sigSource (S : WordSignatureScheme) {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 SigInput SigOutput SigNetQ Unit Q R where
  network := sigRealNetPort
  adversary _ := True
  tester A C Z := Computational.AdversaryCap sigPartyPort sigRealNetPort ctl A C Z ∧
    SigReplyFit S C (absorbAdversary C A Z)

/-- Library construction (no cited definition): the profile of the functionality `fsig`.
Adversaries are encoded at `sigIdealNetPort`, with no further condition on them or on tests. -/
@[expose] def sigTarget (Q R : Type) :
    Computational.Profile 2 SigInput SigOutput SigBackQ SigBackR Q R where
  network := sigIdealNetPort
  adversary _ := True
  tester _ _ _ := True

end Cslib.Crypto.Protocols.UC
