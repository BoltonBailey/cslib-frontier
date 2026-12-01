/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Tactic.PPT

/-!
# A strict polynomial-time forger from an environment of the signature protocol

For a signature scheme `S` over bit strings,
`Cslib.Crypto.Protocols.UC.advantage_sigProtocol_le_eufCma` bounds the advantage of an
environment in telling the signature protocol of `S` from the functionality `fsig` by the success
probability of the forger `ucForger`, which runs the environment against the forger's machine
`sigForgeMachine`. That forger passes every reply of its signing oracle on unread, so it has no
running-time bound in the word model of this library, whereas unforgeability
(`Cslib.Crypto.WordSignatureScheme.EUFCMA`) speaks about strict polynomial-time forgers only.

This module builds a forger of the same shape that is strict polynomial time. The scheduling
machine of the signature protocol is put over the forger's machine, with the challenge key kept
in the state, and this machine gets a strict polynomial-time certificate in the sense of
`Cslib.Crypto.Protocols.UC.PPTCertificate`. The forger then runs the environment against it at
the word level: it reads a bounded prefix of every signature that its oracle returns, and the
environment reads a bounded prefix of every reply. No bound on the lengths of the signatures of
`S` is needed for the running time.

The module does not compare the two forgers. The comparison of their success probabilities under
a cap on the replies of the protocol to the environment (`SigReplyFit`) is
`Cslib.Crypto.Protocols.UC.eval_eufCmaGame_sigCutForger`, and the statement that the signature
protocol realizes `fsig` for an unforgeable scheme in the sense of
`Cslib.Crypto.Protocols.UC.Computational.EmulatesOn` is `Cslib.Crypto.Protocols.UC.sig_emulatesOn`;
both are in the modules that import this one. The library's converse for the same profiles landed
in #9445; the original-model equivalence remains open (#5293, #8377).

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigOracleInterface`: the word interface of a signing oracle.
* `Cslib.Crypto.Protocols.UC.sigForgeFamily`: the scheduling machine of the signature protocol
  over the forger's machine, with the challenge key in the state.
* `Cslib.Crypto.Protocols.UC.sigForgeCodec`: the codec of its state.
* `Cslib.Crypto.Protocols.UC.sigCutForger`: the forger.

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPT_sigCutForger`: the forger is strict oracle polynomial
  time for every strict polynomial-time environment and sampler.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision (Cryptology ePrint Archive, Report 2003/239), Sections 2.2 and 2.3: the
  signature functionality and its CMA equivalence.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model, the certificate and the forger are constructions of this
  library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### The machine family -/

/-- Library construction (no cited definition): the word interface of a signing oracle. Its one
channel carries the message as the request word and the signature as the reply word, both
unchanged, so lowering a call at a reply bound cuts the signature at that many bits. -/
abbrev sigOracleInterface : WordInterface (fun _ : Unit × List Bool => List Bool) where
  Channel := Unit
  channel _ := ()
  request q := q.2
  decodeQuery _ w := ((), w)
  decodeQuery_request _ := rfl
  reply _ := encBits
  decodeReply _ w := w
  decodeReply_reply _ _ := rfl
  replyNormalize _ w := w
  reply_decodeReply _ _ := rfl
  computable_replyNormalize := ComputableInPolyTime.snd (encFinite Unit) encBits
  requestNormalize _ w := w
  request_decodeQuery _ _ := ⟨rfl, rfl⟩
  computable_requestNormalize := ComputableInPolyTime.snd (encFinite Unit) encBits

/-- Library construction (no cited definition): the forger's machine `sigForgeMachine S pk` with
the challenge key `pk` kept in the state instead of being a parameter, so that one machine serves
every challenge key. It starts with the empty key; a run for the challenge key `pk` starts from
the state `(pk, {})`. No activation changes the key. -/
@[expose] def sigForgeResource (S : WordSignatureScheme) :
    Machine (fun _ : Unit × List Bool => List Bool) sigResSpec where
  State := List Bool × ForgeState
  init := pure ([], {})
  handle q := fun s =>
    (fun r : sigResSpec q × ForgeState => (r.1, (s.1, r.2))) <$>
      ((sigForgeMachine S s.1).handle q).run s.2

/-- Library construction (no cited definition): the scheduling machine of the signature protocol
over the forger's machine. It exports the party and network ports of the signature protocol and
imports a signing oracle. Its state is the slots of the scheduling machine, the challenge key and
the forger's bookkeeping. -/
@[expose] def sigForgeFamily (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine (fun _ : Unit × List Bool => List Bool)
      (protocolSpec 2 SigInput SigOutput SigNetQ Unit) :=
  (sigHybrid.toMachine κ C).comp (sigForgeResource S)

/-! ### The state as a word -/

private enc_structure encForgeState : ForgeState where
  reg : encBool,
  signed : (encList encBits),
  latch : (encOption (encPair encBits encBits))

private def decForgeState : Decoder encForgeState :=
  (Decoder.bool.pair ((Decoder.list Decoder.bits).pair
    (Decoder.option (Decoder.bits.pair Decoder.bits)))).map
    (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    (fun f => (f.reg, f.signed, f.latch))
    (fun _ => rfl) fun _ => rfl

private abbrev ForgeFull : Type := SigSlots × (List Bool × ForgeState)

private abbrev encForgeFull : ForgeFull ↪ List Bool :=
  encPair encSigSlots (encPair encBits encForgeState)

private def decForgeFull : Decoder encForgeFull :=
  sigSlotsDecoder.pair (Decoder.bits.pair decForgeState)

/-- Library construction (no cited definition): the state codec of `sigForgeFamily`. The slots
come first and are framed; the signed messages and the pending message are framed alike, so that
moving the pending message into the list of signed messages does not lengthen the word. -/
def sigForgeCodec : WordCodec (SigSlots × (List Bool × ForgeState)) where
  enc := encForgeFull
  decode := decForgeFull.decode
  decode_enc := decForgeFull.decode_enc

/-- Library infrastructure (no cited result): `sigForgeCodec.enc` agrees with the framed
slots-and-bookkeeping tuple encoding on every state. -/
theorem sigForgeCodec_enc (slots : SigSlots) (pk : List Bool) (forge : ForgeState) :
    sigForgeCodec.enc (slots, (pk, forge)) =
      encPair
        (encPair encBool (encPair (encOption encBits) (encPair (encOption encBits)
          (encPair (encOption (encPair encBits (encPair encBits encBits))) (encOption encBool)))))
        (encPair encBits (encPair encBool (encPair (encList encBits)
          (encOption (encPair encBits encBits)))))
        ((slots.keyGenPending, slots.pendingSign, slots.sigOut, slots.pendingVerify,
          slots.verifyOut), (pk, forge.reg, forge.signed, forge.latch)) := by
  rfl

/-! ### Named-field transitions and bounded word-level activation -/

private abbrev InputSum : Type :=
  Unit ⊕ Unit ⊕ List Bool ⊕ Unit ⊕ (List Bool × List Bool × List Bool) ⊕ Unit

private abbrev encInputSum : InputSum ↪ List Bool :=
  encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit
    (encSum (encPair encBits (encPair encBits encBits)) encUnit))))

/-- Party-input transition of `sigForgeFamily`: queries `ForgeState.getKey` and updates the slots
via `SigSlots.onInput`. -/
private def sigForgeOnInput (i : Fin 2) (x : SigInput) (s : ForgeFull) :
    Option SigOutput × ForgeFull :=
  let r := s.1.onInput (s.2.2.getKey s.2.1) i x
  (r.1, (r.2, s.2))

/-- Key-generation scheduling transition of `sigForgeFamily`, delegating to
`ForgeState.register`. -/
private def sigForgeTickKeyGen (s : ForgeFull) : ForgeFull :=
  if s.1.keyGenPending then
    let r := s.2.2.register
    (if r.1 then { s.1 with keyGenPending := false } else s.1, (s.2.1, r.2))
  else s

/-- Whether scheduling a signature calls the signing oracle: a message is pending, no forgery is
recorded and the key is registered. -/
private def sigForgeNeedsSign (s : ForgeFull) : Bool :=
  s.1.pendingSign.isSome && !s.2.2.latch.isSome && s.2.2.reg

/-- State update after receiving the (possibly cut) signature `sig` from the signing oracle. -/
private def sigForgeAfterSign (s : ForgeFull) (sig : List Bool) : ForgeFull :=
  ({ s.1 with pendingSign := none, sigOut := some sig },
    (s.2.1, { s.2.2 with signed := s.1.pendingSign.getD [] :: s.2.2.signed }))

/-- Verification scheduling transition of `sigForgeFamily`, delegating to `ForgeState.verify`. -/
private def sigForgeTickVerify (S : WordSignatureScheme) (s : ForgeFull) : ForgeFull :=
  match s.1.pendingVerify with
  | some (pk', msg, sig) =>
    let r := s.2.2.verify S s.2.1 pk' msg sig
    ({ s.1 with pendingVerify := none, verifyOut := some r.1 }, (s.2.1, r.2))
  | none => s

/-- A scheduling activation at the word level: the reply word `[]` and the next state word. Only
`tickSign` calls the signing oracle, and reads at most `limit` bits of its reply. -/
private def tickWord (S : WordSignatureScheme) (limit : ℕ) (s : ForgeFull) :
    SigNetQ → WordOracleComp Unit (List Bool × List Bool)
  | .tickKeyGen => pure ([], encForgeFull (sigForgeTickKeyGen s))
  | .tickSign =>
    if sigForgeNeedsSign s then do
      let sig ← List.take limit <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), s.1.pendingSign.getD [])
      pure ([], encForgeFull (sigForgeAfterSign s sig))
    else pure ([], encForgeFull s)
  | .tickVerify => pure ([], encForgeFull (sigForgeTickVerify S s))

/-- An activation of `sigForgeFamily S` at the word level: the reply word and the next state
word, from the reply bound, the channel, the request word and the state. -/
private def sigForgeWord (S : WordSignatureScheme) (limit : ℕ) (channel : Unit ⊕ Unit)
    (w : List Bool) (s : ForgeFull) : WordOracleComp Unit (List Bool × List Bool) :=
  match channel with
  | .inl _ =>
    let q := sigPartyPort.queryDecoder.decode w
    let r := sigForgeOnInput q.1 q.2 s
    pure (sigPartyPort.reply r.1, encForgeFull r.2)
  | .inr _ => tickWord S limit s (sigTickPort.queryDecoder.decode w)

/-! ### Polynomial-time certificates for the shared transitions -/

/-- `Option.isNone` in the form that `polytime` meets after unfolding. -/
@[local fun_prop]
private theorem computable_optionIsNone {α β : Type} {encIn : α ↪ List Bool}
    {enc : β ↪ List Bool} {o : α → Option β}
    (ho : ComputableInPolyTime o encIn (encOption enc)) :
    ComputableInPolyTime (fun a => (o a).isNone) encIn encBool :=
  (ComputableInPolyTime.bool_not.comp ho.optionIsSome).of_enc_eq fun a => by
    cases h : o a <;> simp [h]

@[local fun_prop]
private theorem computable_sigOutput_key {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => SigOutput.key (f a)) encIn sigIOPort.reply :=
  ((ComputableInPolyTime.sumInl encBits (encSum encBits encBool)).comp hf).of_enc_eq
    fun _ => rfl

@[local fun_prop]
private theorem computable_sigOutput_signature {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun a => SigOutput.signature (f a)) encIn sigIOPort.reply :=
  ((ComputableInPolyTime.sumInr encBits (encSum encBits encBool)).comp
    ((ComputableInPolyTime.sumInl encBits encBool).comp hf)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_sigOutput_verified {α : Type} {encIn : α ↪ List Bool}
    {f : α → Bool} (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun a => SigOutput.verified (f a)) encIn sigIOPort.reply :=
  ((ComputableInPolyTime.sumInr encBits (encSum encBits encBool)).comp
    ((ComputableInPolyTime.sumInr encBits encBool).comp hf)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_forgeState_getKey :
    ComputableInPolyTime (fun p : List Bool × ForgeState => p.2.getKey p.1)
      (encPair encBits encForgeState) (encOption encBits) := by
  polytime [ForgeState.getKey]

@[local fun_prop]
private theorem computable_forgeState_register :
    ComputableInPolyTime ForgeState.register encForgeState (encPair encBool encForgeState) := by
  polytime [ForgeState.register]

@[local fun_prop]
private theorem computable_forgeState_verify (S : WordSignatureScheme) :
    ComputableInPolyTime
      (fun x : (List Bool × ForgeState) × (List Bool × List Bool × List Bool) =>
        x.1.2.verify S x.1.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair (encPair encBits encForgeState) (encPair encBits (encPair encBits encBits)))
      (encPair encBool encForgeState) := by
  polytime [ForgeState.verify]

private theorem computable_sigInput_cases {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    (f : α → SigInput → β)
    (h1 : ComputableInPolyTime (fun p : α × Unit => f p.1 .keyGen) (encPair ea encUnit) eb)
    (h2 : ComputableInPolyTime (fun p : α × Unit => f p.1 .pollKey) (encPair ea encUnit) eb)
    (h3 : ComputableInPolyTime (fun p : α × List Bool => f p.1 (.sign p.2))
      (encPair ea encBits) eb)
    (h4 : ComputableInPolyTime (fun p : α × Unit => f p.1 .pollSign) (encPair ea encUnit) eb)
    (h5 : ComputableInPolyTime
      (fun p : α × (List Bool × List Bool × List Bool) => f p.1 (.verify p.2.1 p.2.2.1 p.2.2.2))
      (encPair ea (encPair encBits (encPair encBits encBits))) eb)
    (h6 : ComputableInPolyTime (fun p : α × Unit => f p.1 .pollVerify) (encPair ea encUnit) eb) :
    ComputableInPolyTime (fun p : α × SigInput => f p.1 p.2) (encPair ea sigIOPort.query) eb := by
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun (c : α) (_ : Unit) => f c .keyGen)
    (right := fun (c : α) => Sum.elim (fun _ => f c .pollKey)
      (Sum.elim (fun m => f c (.sign m))
        (Sum.elim (fun _ => f c .pollSign)
          (Sum.elim (fun (r : List Bool × List Bool × List Bool) => f c (.verify r.1 r.2.1 r.2.2))
            fun _ => f c .pollVerify))))
    h1
    (ComputableInPolyTime.sumElimSnd
      (left := fun (c : α) (_ : Unit) => f c .pollKey)
      (right := fun (c : α) => Sum.elim (fun m => f c (.sign m))
        (Sum.elim (fun _ => f c .pollSign)
          (Sum.elim (fun (r : List Bool × List Bool × List Bool) => f c (.verify r.1 r.2.1 r.2.2))
            fun _ => f c .pollVerify)))
      h2
      (ComputableInPolyTime.sumElimSnd
        (left := fun (c : α) (m : List Bool) => f c (.sign m))
        (right := fun (c : α) => Sum.elim (fun _ => f c .pollSign)
          (Sum.elim (fun (r : List Bool × List Bool × List Bool) => f c (.verify r.1 r.2.1 r.2.2))
            fun _ => f c .pollVerify))
        h3
        (ComputableInPolyTime.sumElimSnd
          (left := fun (c : α) (_ : Unit) => f c .pollSign)
          (right := fun (c : α) =>
            Sum.elim (fun (r : List Bool × List Bool × List Bool) => f c (.verify r.1 r.2.1 r.2.2))
              fun _ => f c .pollVerify)
          h4
          (ComputableInPolyTime.sumElimSnd
            (left := fun (c : α) (r : List Bool × List Bool × List Bool) =>
              f c (.verify r.1 r.2.1 r.2.2))
            (right := fun (c : α) (_ : Unit) => f c .pollVerify)
            h5 h6))))
  have heq : ComputableInPolyTime (fun x : α × SigInput => (x.1, sigInputEquiv x.2))
      (encPair ea sigIOPort.query) (encPair ea encInputSum) :=
    (ComputableInPolyTime.fst ea sigIOPort.query).prod
      ((ComputableInPolyTime.of_eq (fun _ => rfl) :
        ComputableInPolyTime (sigInputEquiv : SigInput → InputSum) sigIOPort.query
          encInputSum).comp (ComputableInPolyTime.snd ea sigIOPort.query))
  exact (hsum.comp heq).of_enc_eq fun ⟨c, x⟩ => by cases x <;> rfl

private theorem computable_sigSlots_onSigner :
    ComputableInPolyTime
      (fun x : (SigSlots × Option (List Bool)) × SigInput => x.1.1.onSigner x.1.2 x.2)
      (encPair (encPair encSigSlots (encOption encBits)) sigIOPort.query)
      (encPair (encOption sigIOPort.reply) encSigSlots) :=
  computable_sigInput_cases (fun (c : SigSlots × Option (List Bool)) x => c.1.onSigner c.2 x)
    (by polytime [SigSlots.onSigner]) (by polytime [SigSlots.onSigner])
    (by polytime [SigSlots.onSigner]) (by polytime [SigSlots.onSigner])
    (by polytime [SigSlots.onSigner]) (by polytime [SigSlots.onSigner])

private theorem computable_sigSlots_onVerifier :
    ComputableInPolyTime (fun x : SigSlots × SigInput => x.1.onVerifier x.2)
      (encPair encSigSlots sigIOPort.query) (encPair (encOption sigIOPort.reply) encSigSlots) :=
  computable_sigInput_cases SigSlots.onVerifier
    (by polytime [SigSlots.onVerifier]) (by polytime [SigSlots.onVerifier])
    (by polytime [SigSlots.onVerifier]) (by polytime [SigSlots.onVerifier])
    (by polytime [SigSlots.onVerifier]) (by polytime [SigSlots.onVerifier])

private theorem computable_sigForgeOnInput :
    ComputableInPolyTime (fun x : (Fin 2 × SigInput) × ForgeFull => sigForgeOnInput x.1.1 x.1.2 x.2)
      (encPair sigPartyPort.query encForgeFull) (encPair sigPartyPort.reply encForgeFull) := by
  let E := encPair sigPartyPort.query encForgeFull
  have hq := ComputableInPolyTime.fst sigPartyPort.query encForgeFull
  have hs := ComputableInPolyTime.snd sigPartyPort.query encForgeFull
  have hi := (ComputableInPolyTime.fst (encFinEnum (Fin 2)) sigIOPort.query).comp hq
  have hx := (ComputableInPolyTime.snd (encFinEnum (Fin 2)) sigIOPort.query).comp hq
  have hslots := (ComputableInPolyTime.fst encSigSlots (encPair encBits encForgeState)).comp hs
  have hres := (ComputableInPolyTime.snd encSigSlots (encPair encBits encForgeState)).comp hs
  have hvk := computable_forgeState_getKey.comp hres
  have h0 : ComputableInPolyTime (fun x : (Fin 2 × SigInput) × ForgeFull => decide (x.1.1 = 0))
      E encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin 2 => decide (i = 0))
      (encIn := encFinEnum (Fin 2)) (encOut := encBool)).comp hi
  have hstep : ComputableInPolyTime
      (fun x : (Fin 2 × SigInput) × ForgeFull => x.2.1.onInput (x.2.2.2.getKey x.2.2.1) x.1.1 x.1.2)
      E (encPair sigPartyPort.reply encSigSlots) :=
    ComputableInPolyTime.ite_decide h0
      (computable_sigSlots_onSigner.comp ((hslots.prod hvk).prod hx))
      (computable_sigSlots_onVerifier.comp (hslots.prod hx))
  exact hstep.fst'.prod (hstep.snd'.prod hres)

private theorem computable_sigForgeTickKeyGen :
    ComputableInPolyTime sigForgeTickKeyGen encForgeFull encForgeFull := by
  polytime [sigForgeTickKeyGen]

private theorem computable_sigForgeNeedsSign :
    ComputableInPolyTime sigForgeNeedsSign encForgeFull encBool := by
  polytime [sigForgeNeedsSign]

private theorem computable_sigForgeAfterSign :
    ComputableInPolyTime (fun p : ForgeFull × List Bool => sigForgeAfterSign p.1 p.2)
      (encPair encForgeFull encBits) encForgeFull := by
  polytime [sigForgeAfterSign]

private theorem computable_sigForgeTickVerify (S : WordSignatureScheme) :
    ComputableInPolyTime (sigForgeTickVerify S) encForgeFull encForgeFull := by
  let eReq := encPair encBits (encPair encBits encBits)
  let body (s : ForgeFull) (req : List Bool × List Bool × List Bool) : ForgeFull :=
    let r := s.2.2.verify S s.2.1 req.1 req.2.1 req.2.2
    ({ s.1 with pendingVerify := none, verifyOut := some r.1 }, (s.2.1, r.2))
  have hpv : ComputableInPolyTime (fun s : ForgeFull => s.1.pendingVerify) encForgeFull
      (encOption eReq) := by
    polytime
  have hs := ComputableInPolyTime.fst encForgeFull eReq
  have hslots := (ComputableInPolyTime.fst encSigSlots (encPair encBits encForgeState)).comp hs
  have hres := (ComputableInPolyTime.snd encSigSlots (encPair encBits encForgeState)).comp hs
  have hver := (computable_forgeState_verify S).comp
    (hres.prod (ComputableInPolyTime.snd encForgeFull eReq))
  have hbody : ComputableInPolyTime
      (fun p : ForgeFull × (List Bool × List Bool × List Bool) => body p.1 p.2)
      (encPair encForgeFull eReq) encForgeFull :=
    (encSigSlots_mk_polyTime (encSigSlots_keyGenPending_polyTime hslots)
      (encSigSlots_pendingSign_polyTime hslots) (encSigSlots_sigOut_polyTime hslots)
      (ComputableInPolyTime.const (encOut := encOption eReq) none)
      ((ComputableInPolyTime.optionSome encBool).comp hver.fst')).prod
      (((ComputableInPolyTime.fst encBits encForgeState).comp hres).prod hver.snd')
  exact (hpv.optionElimWithInput (body := body) ComputableInPolyTime.id' hbody).of_enc_eq
    fun s => by
      cases h : s.1.pendingVerify with
      | none => simp only [sigForgeTickVerify, h, Option.elim_none]
      | some req => simp only [sigForgeTickVerify, h, Option.elim_some, body]

private theorem computable_pendingMessage :
    ComputableInPolyTime (fun s : ForgeFull => s.1.pendingSign.getD []) encForgeFull encBits := by
  polytime

private abbrev ForgeCall : Type := PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool

private noncomputable abbrev encForgeCall : ForgeCall ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits

private theorem computable_forgeCall_state :
    ComputableInPolyTime (fun x : ForgeCall => decForgeFull.decode x.2.2)
      encForgeCall encForgeFull :=
  decForgeFull.computableInPolyTime.comp (by unfold encForgeCall encHandlerCall; fun_prop)

private theorem computable_forgeCall_word :
    ComputableInPolyTime (fun x : ForgeCall => x.2.1.2) encForgeCall encBits := by
  unfold encForgeCall encHandlerCall; fun_prop

private theorem computable_forgeCall_limit :
    ComputableInPolyTime (fun x : ForgeCall => x.1.replyBound) encForgeCall encUnary := by
  unfold encForgeCall encHandlerCall; fun_prop

/-- The word-level reply to a party input is strict oracle polynomial time. -/
private theorem isOraclePPTOn_forgeParty (S : WordSignatureScheme) :
    IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall => sigForgeWord S x.1.replyBound (Sum.inl ()) x.2.1.2
        (decForgeFull.decode x.2.2)) := by
  have hq := sigPartyPort.queryDecoder.computableInPolyTime.comp computable_forgeCall_word
  have hstep := computable_sigForgeOnInput.comp (hq.prod computable_forgeCall_state)
  exact (hstep.fst'.encoding_comp.prod hstep.snd'.encoding_comp).isOraclePPTOn.congr
    fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl

/-- The word-level scheduling of a signature is strict oracle polynomial time. -/
private theorem isOraclePPTOn_forgeTickSign (S : WordSignatureScheme) :
    IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall =>
        tickWord S x.1.replyBound (decForgeFull.decode x.2.2) .tickSign) := by
  have hafter : ComputableInPolyTime
      (fun pair : ForgeCall × List Bool =>
        (([] : List Bool),
          encForgeFull (sigForgeAfterSign (decForgeFull.decode pair.1.2.2) pair.2)))
      (encPair encForgeCall encBits) (encPair encBits encBits) :=
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      (computable_sigForgeAfterSign.comp ((computable_forgeCall_state.comp
        (ComputableInPolyTime.fst encForgeCall encBits)).prod
        (ComputableInPolyTime.snd encForgeCall encBits))).encoding_comp
  have hsame : ComputableInPolyTime
      (fun x : ForgeCall => (([] : List Bool), encForgeFull (decForgeFull.decode x.2.2)))
      encForgeCall (encPair encBits encBits) :=
    (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      computable_forgeCall_state.encoding_comp
  refine (IsOraclePPTOn.cond (computable_sigForgeNeedsSign.comp computable_forgeCall_state)
    (IsOraclePPTOn.bind_with
      (second := fun (x : ForgeCall) (sig : List Bool) =>
        (pure ([], encForgeFull (sigForgeAfterSign (decForgeFull.decode x.2.2) sig)) :
          WordOracleComp Unit (List Bool × List Bool)))
      (IsOraclePPTOn.query_take () (computable_pendingMessage.comp computable_forgeCall_state)
        computable_forgeCall_limit)
      hafter.isOraclePPTOn)
    hsame.isOraclePPTOn).congr fun _ _ o t => ?_
  exact congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl

/-- The word-level activation `sigForgeWord S` is strict oracle polynomial time in the parameter,
the request and the state word. -/
private theorem isOraclePPTOn_sigForgeWord (S : WordSignatureScheme) :
    IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall =>
        sigForgeWord S x.1.replyBound x.2.1.1 x.2.1.2 (decForgeFull.decode x.2.2)) := by
  have htag : ComputableInPolyTime (fun x : ForgeCall => x.2.1.1) encForgeCall
      (encFinite (Unit ⊕ Unit)) := by
    unfold encForgeCall encHandlerCall; fun_prop
  have hticktag : ComputableInPolyTime
      (fun x : ForgeCall => sigNetQEquiv (sigTickPort.queryDecoder.decode x.2.1.2)) encForgeCall
      (encSum encUnit (encSum encUnit encUnit)) :=
    (ComputableInPolyTime.of_eq (fun _ => rfl) :
      ComputableInPolyTime (sigNetQEquiv : SigNetQ → Unit ⊕ Unit ⊕ Unit) sigTickPort.query
        (encSum encUnit (encSum encUnit encUnit))).comp
      (sigTickPort.queryDecoder.computableInPolyTime.comp computable_forgeCall_word)
  have hpure : ∀ {f : ForgeFull → ForgeFull},
      ComputableInPolyTime f encForgeFull encForgeFull →
      IsOraclePPTOn encForgeCall (encPair encBits encBits) (fun x : ForgeCall =>
        (pure ([], encForgeFull (f (decForgeFull.decode x.2.2))) :
          WordOracleComp Unit (List Bool × List Bool))) :=
    fun hf => ((ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
      (hf.comp computable_forgeCall_state).encoding_comp).isOraclePPTOn
  have htick : IsOraclePPTOn encForgeCall (encPair encBits encBits)
      (fun x : ForgeCall => (fun tag (x : ForgeCall) =>
        tickWord S x.1.replyBound (decForgeFull.decode x.2.2) (sigNetQEquiv.symm tag))
        (sigNetQEquiv (sigTickPort.queryDecoder.decode x.2.1.2)) x) :=
    IsOraclePPTOn.finite_cases (branch := fun tag (x : ForgeCall) =>
        tickWord S x.1.replyBound (decForgeFull.decode x.2.2) (sigNetQEquiv.symm tag))
      hticktag (by
        rintro (_ | _ | _)
        · exact (hpure computable_sigForgeTickKeyGen).congr fun _ _ o t =>
            congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
        · exact (isOraclePPTOn_forgeTickSign S).congr fun _ _ o t =>
            congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
        · exact (hpure (computable_sigForgeTickVerify S)).congr fun _ _ o t =>
            congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl)
  exact IsOraclePPTOn.finite_cases (branch := fun chan (x : ForgeCall) =>
      sigForgeWord S x.1.replyBound chan x.2.1.2 (decForgeFull.decode x.2.2)) htag (by
    rintro (_ | _)
    · exact (isOraclePPTOn_forgeParty S).congr fun _ _ o t =>
        congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    · exact htick.congr fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [sigForgeWord, Equiv.symm_apply_apply]))

/-! ### The activation of the family is the word-level activation -/

/-- Unfold one activation of `sigForgeFamily` and its lowering to words. -/
local macro "forge_step" : tactic => `(tactic|
  simp only [sigForgeFamily, Machine.comp, HybridFunctionality.toMachine, sigHybrid,
    sigForgeResource, sigForgeMachine, StateT.run, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_pure, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_map,
    WordInterface.lowerQuery, sigOracleInterface, map_pure, map_bind,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Equiv.prodAssoc_apply,
    tickWord, sigForgeTickKeyGen, sigForgeNeedsSign, sigForgeAfterSign, sigForgeTickVerify,
    Bool.not_false, Bool.not_true, Bool.and_true, Bool.true_and,
    Bool.and_false, Bool.false_and, Bool.and_self, Option.getD_some])

/-- A party input to `sigForgeFamily S`, lowered to words and re-encoded, is `sigForgeOnInput`. -/
private theorem lowerWith_sigForge_party (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (i : Fin 2) (x : SigInput) (s : ForgeFull) :
    (fun r : Option SigOutput × ForgeFull => (sigPartyPort.reply r.1, encForgeFull r.2)) <$>
      ProbOracleComp.lowerWith sigOracleInterface limit
        (((sigForgeFamily S κ C).handle (Sum.inl (i, x))).run s) =
      pure (sigPartyPort.reply (sigForgeOnInput i x s).1,
        encForgeFull (sigForgeOnInput i x s).2) := by
  obtain ⟨p, pk, f⟩ := s
  simp only [sigForgeFamily, Machine.comp, HybridFunctionality.toMachine, sigHybrid,
    sigForgeResource, sigForgeMachine, StateT.run, Machine.runFrom_bind,
    Machine.runFrom_query, Machine.runFrom_pure, map_pure, pure_bind,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, sigForgeOnInput]
  rfl

/-- A scheduling query to `sigForgeFamily S`, lowered to words and re-encoded, is `tickWord`. -/
private theorem lowerWith_sigForge_tick (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (t : SigNetQ) (s : ForgeFull) :
    (fun r : Unit × ForgeFull => (sigTickPort.reply r.1, encForgeFull r.2)) <$>
      ProbOracleComp.lowerWith sigOracleInterface limit
        (((sigForgeFamily S κ C).handle (Sum.inr t)).run s) =
      tickWord S limit s t := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  rcases t with _ | _ | _
  · cases kp <;> forge_step <;> rfl
  · rcases ps with _ | msg
    · forge_step
      rfl
    · rcases latch with _ | l <;> cases reg <;> forge_step <;> rfl
  · rcases pv with _ | ⟨pk', msg, sig⟩ <;> forge_step <;> rfl

/-- A word activation of `sigForgeFamily S` under `sigForgeCodec` is `sigForgeWord S`. -/
private theorem wordHandle_sigForge (S : WordSignatureScheme) (p : PPTParam 2)
    (request : (Unit ⊕ Unit) × List Bool) (state : List Bool) :
    wordHandle (sigForgeFamily S) sigOracleInterface
        (WordInterface.protocol sigPartyPort sigTickPort) (fun _ _ => sigForgeCodec) p request
        state =
      sigForgeWord S p.replyBound request.1 request.2 (decForgeFull.decode state) := by
  obtain ⟨_ | _, w⟩ := request
  · exact lowerWith_sigForge_party S p.secParam p.corrupted p.replyBound _ _
      (decForgeFull.decode state)
  · exact lowerWith_sigForge_tick S p.secParam p.corrupted p.replyBound _
      (decForgeFull.decode state)

/-! ### Growth of the state word -/

/-- The length of an encoded state, by fields. -/
private theorem length_encForgeFull (s : ForgeFull) :
    (encForgeFull s).length =
      4 * (encOption encBits s.1.pendingSign).length +
      4 * (encOption encBits s.1.sigOut).length +
      4 * (encOption (encPair encBits (encPair encBits encBits)) s.1.pendingVerify).length +
      2 * (encOption encBool s.1.verifyOut).length + 2 * s.2.1.length +
      2 * (encList encBits s.2.2.signed).length +
      (encOption (encPair encBits encBits) s.2.2.latch).length + 18 := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  simp only [encForgeFull, encSigSlots_apply, encSigSlotsFields, encForgeState_apply,
    encForgeStateFields, length_encPair, encBits_apply, encBool_apply, List.length_cons,
    List.length_nil]
  omega

/-- The encoded input is part of the encoded party query. -/
private theorem length_inputSum_le_query (q : Fin 2 × SigInput) :
    (encInputSum (sigInputEquiv q.2)).length ≤ (sigPartyPort.query q).length := by
  have h : (sigPartyPort.query q).length =
      2 * (encFinEnum (Fin 2) q.1).length + 1 + (encInputSum (sigInputEquiv q.2)).length :=
    length_encPair q
  omega

/-- A party input lengthens the state word by at most four times the encoded input: a pending
message or a pending verification request is stored inside two frames. -/
private theorem length_sigForgeOnInput_le (i : Fin 2) (x : SigInput) (s : ForgeFull) :
    (encForgeFull (sigForgeOnInput i x s).2).length ≤
      (encForgeFull s).length + 4 * (encInputSum (sigInputEquiv x)).length := by
  obtain ⟨p, pk, f⟩ := s
  by_cases hi : i = 0
  · rcases x with _ | _ | msg | _ | ⟨pk', msg, sig⟩ | _ <;>
      simp only [sigForgeOnInput, SigSlots.onInput, hi, ↓reduceIte, SigSlots.onSigner]
    · split_ifs
      · rw [length_encForgeFull, length_encForgeFull]; dsimp only; omega
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · split_ifs
      · rw [length_encForgeFull, length_encForgeFull]; dsimp only
        simp only [sigInputEquiv, Equiv.coe_fn_mk, encSum_inr, encSum_inl, encOption_some,
          encOption_none, List.length_cons, List.length_nil, encBits_apply]
        omega
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  · rcases x with _ | _ | msg | _ | ⟨pk', msg, sig⟩ | _ <;>
      simp only [sigForgeOnInput, SigSlots.onInput, hi, ↓reduceIte, SigSlots.onVerifier]
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · split_ifs
      · rw [length_encForgeFull, length_encForgeFull]; dsimp only
        simp only [sigInputEquiv, Equiv.coe_fn_mk, encSum_inr, encSum_inl, encOption_some,
          encOption_none, List.length_cons, List.length_nil, encBits_apply, length_encPair]
        omega
      · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _

private theorem length_sigForgeTickKeyGen (s : ForgeFull) :
    (encForgeFull (sigForgeTickKeyGen s)).length = (encForgeFull s).length := by
  dsimp only [sigForgeTickKeyGen, ForgeState.register]
  split_ifs <;> simp only [length_encForgeFull]

/-- Recording a signature lengthens the state word by at most four times the signature plus two:
the pending message moves into the list of signed messages, which costs no more than it frees. -/
private theorem length_sigForgeAfterSign_le (s : ForgeFull) (sig : List Bool)
    (h : sigForgeNeedsSign s = true) :
    (encForgeFull (sigForgeAfterSign s sig)).length ≤
      (encForgeFull s).length + (4 * sig.length + 2) := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  rcases ps with _ | msg
  · simp [sigForgeNeedsSign] at h
  · simp only [sigForgeAfterSign, length_encForgeFull, Option.getD_some]
    simp only [length_encList, encOption_some, encOption_none, List.length_cons,
      List.length_nil, encBits_apply, List.map_cons, List.sum_cons]
    omega

/-- Scheduling a verification lengthens the state word by at most six bits: the verdict is
stored, and a recorded forgery is shorter than the request that it replaces. -/
private theorem length_sigForgeTickVerify_le (S : WordSignatureScheme) (s : ForgeFull) :
    (encForgeFull (sigForgeTickVerify S s)).length ≤ (encForgeFull s).length + 6 := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  rcases pv with _ | ⟨pk', msg, sig⟩
  · exact Nat.le_add_right _ _
  · simp only [sigForgeTickVerify, ForgeState.verify]
    split_ifs <;> simp only [length_encForgeFull] <;>
      simp only [encOption_some, encOption_none, List.length_cons, List.length_nil,
        encBits_apply, encBool_apply, length_encPair] <;>
      omega

/-- A scheduling activation lengthens the state word by at most `4 * limit + 6` bits. -/
private theorem length_tickWord_le (S : WordSignatureScheme) (limit : ℕ) (s : ForgeFull)
    (q : SigNetQ) (result : List Bool × List Bool)
    (h : result ∈ OracleComp.support (tickWord S limit s q)) :
    result.2.length ≤ (encForgeFull s).length + (4 * limit + 6) := by
  rcases q with _ | _ | _
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact (length_sigForgeTickKeyGen s).le.trans (Nat.le_add_right _ _)
  · simp only [tickWord] at h
    split_ifs at h with hn
    · obtain ⟨sig, hsig, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp h
      obtain ⟨reply, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hsig
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hrest
      have hcut := List.length_take_le limit reply
      exact (length_sigForgeAfterSign_le s _ hn).trans (by omega)
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
      exact Nat.le_add_right _ _
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    exact (length_sigForgeTickVerify_le S s).trans (by omega)

/-- Every supported word activation lengthens the state word by at most four times the encoded
party query plus `4 * limit + 6` bits. -/
private theorem length_sigForgeWord_le (S : WordSignatureScheme) (limit : ℕ)
    (channel : Unit ⊕ Unit) (w : List Bool) (s : ForgeFull) (result : List Bool × List Bool)
    (h : result ∈ OracleComp.support (sigForgeWord S limit channel w s)) :
    result.2.length ≤ (encForgeFull s).length +
      (4 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length + 4 * limit + 6) := by
  rcases channel with _ | _
  · simp only [sigForgeWord] at h
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure h
    have hstep := length_sigForgeOnInput_le (sigPartyPort.queryDecoder.decode w).1
      (sigPartyPort.queryDecoder.decode w).2 s
    have hquery := length_inputSum_le_query (sigPartyPort.queryDecoder.decode w)
    exact hstep.trans (by omega)
  · have hstep := length_tickWord_le S limit s _ result h
    omega

/-! ### The certificate -/

/-- Library construction (no cited definition): the strict polynomial-time certificate of
`sigForgeFamily S`, importing a signing oracle and exporting the party and network ports of the
signature protocol. One activation reads the state, makes at most one call to the signing oracle
and one call to the verification algorithm of `S`, and lengthens the state word by at most four
times the encoded party query plus four times the reply bound plus six bits. Of a reply of the
signing oracle it reads at most `p.replyBound` bits; `sigForgeFamily S` stores the signature that
it read, so a longer signature is stored cut. -/
private def sigForgeCertificate (S : WordSignatureScheme) :
    PPTCertificate (sigForgeFamily S) sigOracleInterface
      (WordInterface.protocol sigPartyPort sigTickPort) where
  codec _ _ := sigForgeCodec
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    (sigForgeCodec.enc (({}, ([], {})) : ForgeFull))).isPPTOn.congr fun _ => rfl
  handle := (isOraclePPTOn_sigForgeWord S).congr fun ⟨p, request, state⟩ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t)
      (wordHandle_sigForge S p request state).symm
  normalize := decForgeFull.computableInPolyTime.encoding_comp.comp
    (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  growth p w :=
    4 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length + 4 * p.replyBound + 6
  growth_poly := by
    have hbound : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
        (·.replyBound) := by
      simpa only [encUnary_apply, List.length_replicate] using
        (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
          (encPPTParam 2) encUnary).polyBounded_length
    exact (((PolyBounded.const 4).mul
      (sigPartyPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.snd (encPPTParam 2) encBits)).polyBounded_length).add
      ((PolyBounded.const 4).mul
        (hbound.comp (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length))).add
      (PolyBounded.const 6)
  preserve := fun p request s result hresult => by
    have hmem := (congrArg
      (fun prog : WordOracleComp Unit (List Bool × List Bool) => result ∈ OracleComp.support prog)
      (wordHandle_sigForge S p request (sigForgeCodec.enc s))).mp hresult
    rw [show decForgeFull.decode (sigForgeCodec.enc s) = s from decForgeFull.decode_enc s] at hmem
    exact length_sigForgeWord_le S p.replyBound request.1 request.2 s result hmem

/-! ### The forger -/

/-- The execution interface of the signature protocol behind static-corruption routing. -/
private abbrev sigExec :
    WordInterface (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) :=
  WordInterface.exec sigPartyPort sigRealNetPort

/-- The certificate of `sigForgeFamily S` behind static-corruption routing. -/
private noncomputable def sigForgeRouted (S : WordSignatureScheme) :
    PPTCertificate (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
      sigExec :=
  (sigForgeCertificate S).routeCorrupt (WordPort.computable_partyIndex (n := 2) sigIOPort)

/-- Library construction (no cited definition): the forger that runs the environment `Z` at the
word level. Given the security parameter `κ` and the challenge key `pk`, it samples the auxiliary
input `z` from `draw κ` and puts `e := ⟨κ, 0, z⟩`. It then runs `Z κ z`, reading at most `cap e`
bits of every reply, against `sigForgeFamily S` behind static-corruption routing for `C`, started
with the key `pk` and reading at most `cut e` bits of every reply of its signing oracle. It
outputs the forgery that the run recorded, or the pair of empty words. Cutting the replies makes
the forger strict polynomial time for every polynomial-time `Z` (`isOraclePPT_sigCutForger`),
whatever the length of the signatures of `S`. -/
@[expose] noncomputable def sigCutForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit))
    (draw : Computational.Sampler) (cut cap : EnvParam → ℕ) : Forger :=
  fun κ pk =>
    (fun out : Bool × List Bool =>
        match sigForgeCodec.decode out.2 with
        | (_, _, forge) => forge.latch.getD ([], [])) <$>
      (ProbOracleComp.sample (draw κ) >>= fun z =>
        (wordRunFrom (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
          sigPartyPort sigRealNetPort (fun _ _ => sigForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩) ⟨κ, 0, z⟩
          (sigForgeCodec.enc ({}, (pk, {}))) : WordOracleComp Unit (Bool × List Bool)))

private abbrev ForgerCall : Type := (ℕ × List Bool) × List Bool

private abbrev encForgerCall : ForgerCall ↪ List Bool :=
  encPair (encPair encUnary encBits) encBits

private theorem computable_forgeStart :
    ComputableInPolyTime (fun pk : List Bool => (({}, (pk, {})) : ForgeFull))
      encBits encForgeFull := by
  polytime

private theorem computable_latchOf :
    ComputableInPolyTime (fun s : ForgeFull => s.2.2.latch.getD ([], [])) encForgeFull
      (encPair encBits encBits) := by
  polytime

/-- The run inside `sigCutForger` is strict oracle polynomial time in the security parameter,
the challenge key and the auxiliary input. -/
private theorem isOraclePPTOn_forgeRun (S : WordSignatureScheme) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)}
    (hZ : Z.IsPPT sigPartyPort sigRealNetPort)
    {cut cap : EnvParam → ℕ} (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPTOn (Operation := Unit) encForgerCall (encPair encBool encBits)
      (fun x : ForgerCall =>
        wordRunFrom (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface
          sigPartyPort sigRealNetPort (fun _ _ => sigForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩)
          ⟨x.1.1, 0, x.2⟩ (sigForgeCodec.enc ({}, (x.1.2, {})))) := by
  obtain ⟨cert, hcodec⟩ : ∃ cert : PPTCertificate
      (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface sigExec,
      cert.codec = fun _ _ => sigForgeCodec := ⟨sigForgeRouted S, rfl⟩
  let envOf : ForgerCall → EnvParam := fun x => ⟨x.1.1, 0, x.2⟩
  let param : EnvParam → PPTParam 2 := fun e => ⟨e.secParam, cut e, C⟩
  let envParam : EnvParam → EnvParam := fun e => ⟨e.secParam, cap e, e.aux⟩
  have hzero : ComputableInPolyTime (fun _ : ForgerCall => (0 : ℕ)) encForgerCall encUnary :=
    .const 0
  have hconst : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
      (encFinite (Finset (Fin 2))) := .const C
  have henvOf : ComputableInPolyTime envOf encForgerCall encEnvParam := by fun_prop
  have hparam : ComputableInPolyTime param encEnvParam (encPPTParam 2) := by fun_prop
  have henv : ComputableInPolyTime envParam encEnvParam encEnvParam := by fun_prop
  have hcall : ComputableInPolyTime (fun x : ForgerCall => param (envOf x)) encForgerCall
      (encPPTParam 2) := hparam.comp henvOf
  have hhandler : IsOraclePPTOn
      (encHandlerCall encForgerCall (encFinite sigExec.Channel) encBits)
      (encPair encBits encBits)
      (fun x : ForgerCall × (sigExec.Channel × List Bool) × List Bool =>
        wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface sigExec
          cert.codec (param (envOf x.1)) x.2.1 x.2.2) :=
    cert.handle.preprocess
      ((hcall.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  have hgrowth : PolyBounded
      (fun pair : ForgerCall × List Bool => (encPair encForgerCall encBits pair).length)
      (fun pair => cert.growth (param (envOf pair.1)) pair.2) :=
    cert.growth_poly.comp
      ((hcall.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)).polyBounded_length
  have hinitial : ComputableInPolyTime
      (fun x : ForgerCall => sigForgeCodec.enc ((({}, (x.1.2, {})) : ForgeFull)))
      encForgerCall encBits :=
    (computable_forgeStart.comp ((ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))).encoding_comp
  have hrun := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (Operation := sigExec.Channel) (External := Unit)
    (operationEncoding := encFinite sigExec.Channel)
    (program := fun e : EnvParam =>
      ProbOracleComp.lowerWith sigExec e.replyBound (Z e.secParam e.aux))
    (handler := fun (x : ForgerCall) request state =>
      wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) sigOracleInterface sigExec
        cert.codec (param (envOf x)) request state)
    (prepare := fun x : ForgerCall => envParam (envOf x))
    (initial := fun x : ForgerCall => sigForgeCodec.enc ((({}, (x.1.2, {})) : ForgeFull)))
    (growth := fun (x : ForgerCall) w => cert.growth (param (envOf x)) w)
    hZ (henv.comp henvOf) hhandler hinitial
    (fun x state => state ∈ Set.range
      (cert.codec (param (envOf x)).secParam (param (envOf x)).corrupted).enc)
    (fun x => ⟨(({}, (x.1.2, {})) : ForgeFull), by rw [hcodec]; rfl⟩)
    hgrowth
    (fun x req state hinv result hmem =>
      cert.preserve_wordHandle (param (envOf x)) req state hinv result hmem)
  rw [hcodec] at hrun
  exact hrun

/-- Library infrastructure (no cited result): `sigCutForger S C Z draw cut cap` is a strict
oracle polynomial-time forger when the environment `Z` is strict polynomial time at the ports of
the signature protocol, the sampler `draw` is strict polynomial time and the two bounds are
computable in polynomial time. There is no condition on the replies of the signing oracle or on
the lengths of the signatures of `S`. -/
theorem isOraclePPT_sigCutForger (S : WordSignatureScheme) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)}
    (hZ : Z.IsPPT sigPartyPort sigRealNetPort)
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw)
    {cut cap : EnvParam → ℕ} (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPT (encPair encBits encBits) (sigCutForger S C Z draw cut cap) := by
  have hsample : IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) encForgerCall
      (fun input : ℕ × List Bool =>
        ProbOracleComp.sample ((fun z => (input, z)) <$> draw input.1)) :=
    (hdraw.preprocess (ComputableInPolyTime.fst encUnary encBits)).keep_input.isOraclePPTOn
  have hlatch : ComputableInPolyTime
      (fun out : Bool × List Bool =>
        match sigForgeCodec.decode out.2 with
        | (_, _, forge) => forge.latch.getD ([], []))
      (encPair encBool encBits) (encPair encBits encBits) :=
    computable_latchOf.comp (decForgeFull.computableInPolyTime.comp
      (ComputableInPolyTime.snd encBool encBits))
  change IsOraclePPTOn (Operation := Unit) (encPair encUnary encBits) (encPair encBits encBits)
    (fun input : ℕ × List Bool => sigCutForger S C Z draw cut cap input.1 input.2)
  refine ((hsample.bind (isOraclePPTOn_forgeRun S C hZ hcut hcap)).map hlatch).congr
    fun input State oracle s => congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
  rw [ProbOracleComp.sample_map]
  exact congrArg (Functor.map _) (bind_map_left _ _ _)

end Cslib.Crypto.Protocols.UC
