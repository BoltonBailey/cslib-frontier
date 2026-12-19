/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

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
a cap on the replies of the protocol to the environment (`Computational.ProtocolCap`) is
`Cslib.Crypto.Protocols.UC.eval_eufCmaGame_sigCutForger`, and the statement that the signature
protocol realizes `fsig` for an unforgeable scheme in the sense of
`Cslib.Crypto.Protocols.UC.Computational.EmulatesOn` is `Cslib.Crypto.Protocols.UC.sig_emulatesOn`;
both are in the modules that import this one. The library's converse for the same profiles landed
in #9445; the original-model equivalence remains open (#5293, #8377).

## Main definitions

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

private dec_structure encForgeState decForgeState : ForgeState where
  reg : Decoder.bool,
  signed : (Decoder.list Decoder.bits),
  latch : (Decoder.option (Decoder.bits.pair Decoder.bits))

/-- Private structured view of the full forger state `(slots, pk, forge)`. -/
private structure ForgeFull where
  /-- Scheduling slots of the signature protocol. -/
  slots : SigSlots
  /-- Challenge public key word. -/
  pk : List Bool
  /-- Forger bookkeeping state. -/
  forge : ForgeState

private def ForgeFull.toTuple (s : ForgeFull) : SigSlots × (List Bool × ForgeState) :=
  (s.slots, s.pk, s.forge)

private def ForgeFull.ofTuple : SigSlots × (List Bool × ForgeState) → ForgeFull
  | (slots, pk, forge) => ⟨slots, pk, forge⟩

/-- Bit-for-bit encoding and decoder of `ForgeFull` matching `sigForgeCodec`: framed
`encSigSlots` `slots`, framed `encBits` `pk`, then `encForgeState` `forge`. -/
private dec_structure encForgeFull decForgeFull : ForgeFull where
  slots : sigSlotsDecoder,
  pk : Decoder.bits,
  forge : decForgeState

private abbrev encForgeFullTuple : SigSlots × (List Bool × ForgeState) ↪ List Bool :=
  encProd encSigSlots (encProd encBits encForgeState)

private def decForgeFullTuple : Decoder encForgeFullTuple :=
  sigSlotsDecoder.pair (Decoder.bits.pair decForgeState)

/-- Library construction (no cited definition): the state codec of `sigForgeFamily`. The slots
come first and are framed; the signed messages and the pending message are framed alike, so that
moving the pending message into the list of signed messages does not lengthen the word. -/
def sigForgeCodec : WordCodec (SigSlots × (List Bool × ForgeState)) :=
  WordCodec.ofDecoder decForgeFullTuple

/-- Library infrastructure (no cited result): `sigForgeCodec.enc` agrees with the framed
slots-and-bookkeeping tuple encoding on every state. -/
theorem sigForgeCodec_enc (slots : SigSlots) (pk : List Bool) (forge : ForgeState) :
    sigForgeCodec.enc (slots, (pk, forge)) =
      encProd
        (encProd encBool (encProd (encSilentOption encBits) (encProd (encSilentOption encBits)
          (encProd (encSilentOption (encProd encBits (encProd encBits encBits)))
            (encSilentOption encBool)))))
        (encProd encBits (encProd encBool (encProd (encList encBits)
          (encSilentOption (encProd encBits encBits)))))
        ((slots.keyGenPending, slots.pendingSign, slots.sigOut, slots.pendingVerify,
          slots.verifyOut), (pk, forge.reg, forge.signed, forge.latch)) := by
  rfl

/-! ### Named-field transitions and bounded word-level activation -/

/-- Party-input transition of `sigForgeFamily`: queries `ForgeState.getKey` and updates the slots
via `SigSlots.onInput`. -/
private def sigForgeOnInput (i : Fin 2) (x : SigInput) (s : ForgeFull) :
    Option SigOutput × ForgeFull :=
  let r := s.slots.onInput (s.forge.getKey s.pk) i x
  (r.1, { s with slots := r.2 })

/-- Key-generation scheduling transition of `sigForgeFamily`, delegating to
`ForgeState.register`. -/
private def sigForgeTickKeyGen (s : ForgeFull) : ForgeFull :=
  if s.slots.keyGenPending then
    let r := s.forge.register
    { s with
      slots := if r.1 then { s.slots with keyGenPending := false } else s.slots
      forge := r.2 }
  else s

/-- Whether scheduling a signature calls the signing oracle: a message is pending, no forgery is
recorded and the key is registered. -/
private def sigForgeNeedsSign (s : ForgeFull) : Bool :=
  s.slots.pendingSign.isSome && !s.forge.latch.isSome && s.forge.reg

/-- State update after receiving the (possibly cut) signature `sig` from the signing oracle. -/
private def sigForgeAfterSign (s : ForgeFull) (sig : List Bool) : ForgeFull :=
  { s with
    slots := { s.slots with pendingSign := none, sigOut := some sig }
    forge := { s.forge with signed := s.slots.pendingSign.getD [] :: s.forge.signed } }

/-- Verification scheduling transition of `sigForgeFamily`, delegating to `ForgeState.verify`. -/
private def sigForgeTickVerify (S : WordSignatureScheme) (s : ForgeFull) : ForgeFull :=
  match s.slots.pendingVerify with
  | some (pk', msg, sig) =>
    let r := s.forge.verify S s.pk pk' msg sig
    { s with
      slots := { s.slots with pendingVerify := none, verifyOut := some r.1 }
      forge := r.2 }
  | none => s

/-- A scheduling activation at the word level: the reply word `[]` and the next state word. Only
`tickSign` calls the signing oracle, and reads at most `limit` bits of its reply. -/
private def tickWord (S : WordSignatureScheme) (limit : ℕ) (s : ForgeFull) :
    SigNetQ → FunctionOracleComp Unit (List Bool × List Bool)
  | .tickKeyGen => pure ([], encForgeFull (sigForgeTickKeyGen s))
  | .tickSign =>
    if sigForgeNeedsSign s then do
      let sig ← List.take limit <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), s.slots.pendingSign.getD [])
      pure ([], encForgeFull (sigForgeAfterSign s sig))
    else pure ([], encForgeFull s)
  | .tickVerify => pure ([], encForgeFull (sigForgeTickVerify S s))

/-- An activation of `sigForgeFamily S` at the word level: the reply word and the next state
word, from the reply bound, the channel, the request word and the state. -/
private def sigForgeWord (S : WordSignatureScheme) (limit : ℕ) (channel : Unit ⊕ Unit)
    (w : List Bool) (s : ForgeFull) : FunctionOracleComp Unit (List Bool × List Bool) :=
  match channel with
  | .inl _ =>
    let q := sigPartyPort.queryDecoder.decode w
    let r := sigForgeOnInput q.1 q.2 s
    pure (sigPartyPort.reply r.1, encForgeFull r.2)
  | .inr _ => tickWord S limit s (sigTickPort.queryDecoder.decode w)

/-! ### Polynomial-time certificates for the shared transitions -/

@[local fun_prop]
private theorem computable_sigForgeOnInput :
    ComputableInPolyTime (fun x : (Fin 2 × SigInput) × ForgeFull => sigForgeOnInput x.1.1 x.1.2 x.2)
      (encProd sigPartyPort.query encForgeFull) (encProd sigPartyPort.reply encForgeFull) := by
  have := computable_sigSlots_onSigner
  have := computable_sigSlots_onVerifier
  realize_ppt [sigForgeOnInput, ForgeState.getKey, SigSlots.onInput, sigPartyPort, WordPort.party]

/-- Input bundle for one word-level activation of `sigForgeWord`: PPT parameters, protocol
channel request, and encoded state word. -/
private structure ForgeCall where
  /-- Uniform strict-PPT parameter tuple `(secParam, replyBound, corrupted)`. -/
  param : PPTParam 2
  /-- Incoming protocol channel and request word. -/
  request : (Unit ⊕ Unit) × List Bool
  /-- Encoded state word. -/
  state : List Bool

noncomputable section

/-- Encoding of `ForgeCall`, encoding `(param, request, state)` in field order as
`encHandlerCall (encPPTParam 2) (encFinite (Unit ⊕ Unit)) encBits`. -/
private enc_structure encForgeCall : ForgeCall where
  param : (encPPTParam 2),
  request : (encProd (encFinite (Unit ⊕ Unit)) encBits),
  state : encBits

/-- The word-level activation `sigForgeWord S` is strict oracle polynomial time in the parameter,
the request and the state word. -/
private theorem isOraclePPTOn_sigForgeWord (S : WordSignatureScheme) :
    IsOraclePPTOn encForgeCall (encProd encBits encBits)
      (fun x : ForgeCall =>
        sigForgeWord S x.param.replyBound x.request.1 x.request.2
          (decForgeFull.decode x.state)) := by
  have : Finite SigNetQ := Finite.of_equiv _ sigNetQEquiv.symm
  have htick : IsOraclePPTOn (encProd encForgeCall sigTickPort.query) (encProd encBits encBits)
      (fun z : ForgeCall × SigNetQ =>
        tickWord S z.1.param.replyBound (decForgeFull.decode z.1.state) z.2) := by
    refine IsOraclePPTOn.finite_cases (tagEncoding := sigTickPort.query)
      (branch := fun t (z : ForgeCall × SigNetQ) =>
        tickWord S z.1.param.replyBound (decForgeFull.decode z.1.state) t)
      (ComputableInPolyTime.snd encForgeCall sigTickPort.query) fun t => ?_
    have := S.verify_polyTime
    cases t <;> realize_ppt [tickWord, sigForgeTickKeyGen, ForgeState.register,
      sigForgeNeedsSign, sigForgeAfterSign, sigForgeTickVerify, ForgeState.verify]
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (branch := fun chan (x : ForgeCall) =>
      sigForgeWord S x.param.replyBound chan x.request.2 (decForgeFull.decode x.state))
    (by realize_ppt) fun chan => ?_
  rcases chan with ⟨⟩ | ⟨⟩
  · realize_ppt [sigForgeWord]
  · dsimp only [sigForgeWord]
    exact htick.preprocess (prepare := fun x => (x, sigTickPort.queryDecoder.decode x.request.2))
      (by realize_ppt)

/-! ### The activation of the family is the word-level activation -/

/-- A party input to `sigForgeFamily S`, lowered to words and re-encoded, is `sigForgeOnInput`. -/
private theorem lowerWith_sigForge_party (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (i : Fin 2) (x : SigInput) (s : ForgeFull) :
    (fun r : Option SigOutput × (SigSlots × (List Bool × ForgeState)) =>
        (sigPartyPort.reply r.1, sigForgeCodec.enc r.2)) <$>
      ProbOracleComp.lowerWith WordInterface.unitBits limit
        (((sigForgeFamily S κ C).handle (Sum.inl (i, x))).run s.toTuple) =
      pure (sigPartyPort.reply (sigForgeOnInput i x s).1,
        encForgeFull (sigForgeOnInput i x s).2) := by
  obtain ⟨p, pk, f⟩ := s
  uc_norm [ForgeFull.toTuple, sigForgeFamily, Machine.comp, HybridFunctionality.toMachine,
    sigHybrid, sigForgeResource, sigForgeMachine, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_pure, sigForgeOnInput]

/-- A scheduling query to `sigForgeFamily S`, lowered to words and re-encoded, is `tickWord`. -/
private theorem lowerWith_sigForge_tick (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (t : SigNetQ) (s : ForgeFull) :
    (fun r : Unit × (SigSlots × (List Bool × ForgeState)) =>
        (sigTickPort.reply r.1, sigForgeCodec.enc r.2)) <$>
      ProbOracleComp.lowerWith WordInterface.unitBits limit
        (((sigForgeFamily S κ C).handle (Sum.inr t)).run s.toTuple) =
      tickWord S limit s t := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  dsimp only [ForgeFull.toTuple, sigForgeFamily, Machine.comp, HybridFunctionality.toMachine,
    sigHybrid, sigForgeResource, sigForgeMachine, StateT.run, ProbOracleComp.lowerWith, tickWord]
  rcases t with _ | _ | _
  · cases kp <;>
      uc_norm [ProbOracleComp.simulate_pure, sigForgeTickKeyGen]
  · rcases ps with _ | msg
    · uc_norm [ProbOracleComp.simulate_pure, sigForgeNeedsSign]
    · rcases latch with _ | l <;> cases reg <;>
        uc_norm [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_map, WordInterface.lowerQuery,
          WordInterface.unitBits, Equiv.prodAssoc_apply, sigForgeNeedsSign, sigForgeAfterSign,
          Option.getD_some, Bool.false_eq_true, ↓reduceIte]
  · rcases pv with _ | ⟨pk', msg, sig⟩ <;>
      uc_norm [ProbOracleComp.simulate_pure, sigForgeTickVerify]

/-- A word activation of `sigForgeFamily S` under `sigForgeCodec` is `sigForgeWord S`. -/
private theorem wordHandle_sigForge (S : WordSignatureScheme) (p : PPTParam 2)
    (request : (Unit ⊕ Unit) × List Bool) (state : List Bool) :
    wordHandle (sigForgeFamily S) WordInterface.unitBits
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
      4 * (encSilentOption encBits s.slots.pendingSign).length +
      4 * (encSilentOption encBits s.slots.sigOut).length +
      4 * (encSilentOption (encProd encBits (encProd encBits encBits))
        s.slots.pendingVerify).length +
      2 * (encSilentOption encBool s.slots.verifyOut).length + 2 * s.pk.length +
      2 * (encList encBits s.forge.signed).length +
      (encSilentOption (encProd encBits encBits) s.forge.latch).length + 18 := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  enc_len [encForgeFull_apply, encForgeFullFields, encSigSlots_apply, encSigSlotsFields,
    encForgeState_apply, encForgeStateFields]

/-- The encoded input is part of the encoded party query. -/
private theorem length_inputSum_le_query (q : Fin 2 × SigInput) :
    (sigIOPort.query q.2).length ≤ (sigPartyPort.query q).length := by
  have h : (sigPartyPort.query q).length =
      2 * (encFinEnum (Fin 2) q.1).length + 1 + (sigIOPort.query q.2).length :=
    length_encProd _ _ q
  omega

/-- A party input lengthens the state word by at most four times the encoded input: a pending
message or a pending verification request is stored inside two frames. -/
private theorem length_sigForgeOnInput_le (i : Fin 2) (x : SigInput) (s : ForgeFull) :
    (encForgeFull (sigForgeOnInput i x s).2).length ≤
      (encForgeFull s).length + 4 * (sigIOPort.query x).length := by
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
        enc_len [sigIOPort, encSigInput_apply, encSigInput_toSum, encSigInputPayload]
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
        enc_len [sigIOPort, encSigInput_apply, encSigInput_toSum, encSigInputPayload]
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
  · enc_len [sigForgeAfterSign, length_encForgeFull, Option.getD_some, -length_encProd]

/-- Scheduling a verification lengthens the state word by at most six bits: the verdict is
stored, and a recorded forgery is shorter than the request that it replaces. -/
private theorem length_sigForgeTickVerify_le (S : WordSignatureScheme) (s : ForgeFull) :
    (encForgeFull (sigForgeTickVerify S s)).length ≤ (encForgeFull s).length + 6 := by
  obtain ⟨⟨kp, ps, so, pv, vo⟩, pk, ⟨reg, signed, latch⟩⟩ := s
  rcases pv with _ | ⟨pk', msg, sig⟩
  · exact Nat.le_add_right _ _
  · simp only [sigForgeTickVerify, ForgeState.verify]
    split_ifs <;> simp only [length_encForgeFull] <;> enc_len

/-- A scheduling activation lengthens the state word by at most `4 * limit + 6` bits. -/
private theorem length_tickWord_le (S : WordSignatureScheme) (limit : ℕ) (s : ForgeFull)
    (q : SigNetQ) (result : List Bool × List Bool)
    (h : result ∈ OracleComp.support (tickWord S limit s q)) :
    result.2.length ≤ (encForgeFull s).length + (4 * limit + 6) := by
  rcases q with _ | _ | _
  · supp_cases h [tickWord]
    exact (length_sigForgeTickKeyGen s).le.trans (Nat.le_add_right _ _)
  · simp only [tickWord] at h
    split_ifs at h with hn
    · supp_cases h with ⟨_, ⟨reply, -, rfl⟩, rfl⟩
      have hcut := List.length_take_le limit reply
      exact (length_sigForgeAfterSign_le s _ hn).trans (by omega)
    · supp_cases h
      exact Nat.le_add_right _ _
  · supp_cases h [tickWord]
    exact (length_sigForgeTickVerify_le S s).trans (by omega)

/-- Every supported word activation lengthens the state word by at most four times the encoded
party query plus `4 * limit + 6` bits. -/
private theorem length_sigForgeWord_le (S : WordSignatureScheme) (limit : ℕ)
    (channel : Unit ⊕ Unit) (w : List Bool) (s : ForgeFull) (result : List Bool × List Bool)
    (h : result ∈ OracleComp.support (sigForgeWord S limit channel w s)) :
    result.2.length ≤ (encForgeFull s).length +
      (4 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length + 4 * limit + 6) := by
  rcases channel with _ | _
  · supp_cases h [sigForgeWord]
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
    PPTCertificate (sigForgeFamily S) WordInterface.unitBits
      (WordInterface.protocol sigPartyPort sigTickPort) where
  codec _ _ := sigForgeCodec
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    (sigForgeCodec.enc ({}, ([], {})))).isPPTOn.congr fun _ => rfl
  handle := ((isOraclePPTOn_sigForgeWord S).preprocess
    (prepare := fun x : PPTParam 2 × ((Unit ⊕ Unit) × List Bool) × List Bool =>
      ⟨x.1, x.2.1, x.2.2⟩) (by realize_ppt [encHandlerCall])).of_eq fun ⟨p, request, state⟩ =>
    (wordHandle_sigForge S p request state).symm
  normalize := WordCodec.computable_normalize_ofDecoder decForgeFullTuple
  growth p w :=
    4 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode w)).length + 4 * p.replyBound + 6
  growth_poly := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime
        (fun x : PPTParam 2 × List Bool =>
          4 * (sigPartyPort.query (sigPartyPort.queryDecoder.decode x.2)).length +
            4 * x.1.replyBound + 6)
        (encProd (encPPTParam 2) encBits) encUnary).polyBounded_length
  preserve := fun p request s result hresult => by
    have hmem := (congrArg
      (fun prog : FunctionOracleComp Unit (List Bool × List Bool) => result ∈ OracleComp.support
          prog)
      (wordHandle_sigForge S p request (sigForgeCodec.enc s))).mp hresult
    rw [show decForgeFull.decode (sigForgeCodec.enc s) = ForgeFull.ofTuple s from
      decForgeFull.decode_enc (ForgeFull.ofTuple s)] at hmem
    exact length_sigForgeWord_le S p.replyBound request.1 request.2 (ForgeFull.ofTuple s)
      result hmem

end

/-! ### The forger -/

/-- The execution interface of the signature protocol behind static-corruption routing. -/
private abbrev sigExec :
    WordInterface (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) :=
  WordInterface.exec sigPartyPort sigRealNetPort

/-- The certificate of `sigForgeFamily S` behind static-corruption routing. -/
private noncomputable def sigForgeRouted (S : WordSignatureScheme) :
    PPTCertificate (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) WordInterface.unitBits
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
        (wordRunFrom (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) WordInterface.unitBits
          sigPartyPort sigRealNetPort (fun _ _ => sigForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩) ⟨κ, 0, z⟩
          (sigForgeCodec.enc ({}, (pk, {}))) : FunctionOracleComp Unit (Bool × List Bool)))

/-- Private input bundle for the inner word run of `sigCutForger`: security parameter, challenge
key, and sampled auxiliary input. -/
private structure ForgerCall where
  /-- Security parameter `κ` (unary `encUnary`). -/
  secParam : ℕ
  /-- Challenge public key word (`encBits`). -/
  pk : List Bool
  /-- Sampled auxiliary input word (`encBits`). -/
  aux : List Bool

/-- Private flat encoding of `ForgerCall`: framed unary `secParam`, framed `encBits` `pk`, then
`encBits` `aux`. -/
private enc_structure encForgerCall : ForgerCall where
  secParam : encUnary,
  pk : encBits,
  aux : encBits

/-- The run inside `sigCutForger` is strict oracle polynomial time in the security parameter,
the challenge key and the auxiliary input. -/
private theorem isOraclePPTOn_forgeRun (S : WordSignatureScheme) (C : Finset (Fin 2))
    {Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)}
    (hZ : Z.IsPPT sigPartyPort sigRealNetPort)
    {cut cap : EnvParam → ℕ} (hcut : ComputableInPolyTime cut encEnvParam encUnary)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    IsOraclePPTOn (Operation := Unit) encForgerCall (encProd encBool encBits)
      (fun x : ForgerCall =>
        wordRunFrom (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) WordInterface.unitBits
          sigPartyPort sigRealNetPort (fun _ _ => sigForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩)
          ⟨x.secParam, 0, x.aux⟩ (sigForgeCodec.enc ({}, (x.pk, {})))) := by
  obtain ⟨cert, hcodec⟩ : ∃ cert : PPTCertificate
      (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) WordInterface.unitBits sigExec,
      cert.codec = fun _ _ => sigForgeCodec := ⟨sigForgeRouted S, rfl⟩
  let envOf : ForgerCall → EnvParam := fun x => ⟨x.secParam, 0, x.aux⟩
  let param : EnvParam → PPTParam 2 := fun e => ⟨e.secParam, cut e, C⟩
  let envParam : EnvParam → EnvParam := fun e => ⟨e.secParam, cap e, e.aux⟩
  have hcall : ComputableInPolyTime (fun x : ForgerCall => param (envOf x)) encForgerCall
      (encPPTParam 2) := by
    realize_ppt [param, envOf]
  have henv : ComputableInPolyTime (fun x : ForgerCall => envParam (envOf x)) encForgerCall
      encEnvParam := by
    realize_ppt [envParam, envOf]
  have hhandler : IsOraclePPTOn
      (encHandlerCall encForgerCall (encFinite sigExec.Channel) encBits)
      (encProd encBits encBits)
      (fun x : ForgerCall × (sigExec.Channel × List Bool) × List Bool =>
        wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) WordInterface.unitBits sigExec
          cert.codec (param (envOf x.1)) x.2.1 x.2.2) := by
    have := cert.handle
    realize_ppt [encHandlerCall]
  have hgrowth : PolyBounded
      (fun pair : ForgerCall × List Bool => (encProd encForgerCall encBits pair).length)
      (fun pair => cert.growth (param (envOf pair.1)) pair.2) :=
    cert.growth_poly.comp
      (by realize_ppt : ComputableInPolyTime
        (fun pair : ForgerCall × List Bool => (param (envOf pair.1), pair.2))
        (encProd encForgerCall encBits) (encProd (encPPTParam 2) encBits)).polyBounded_length
  have hinitial : ComputableInPolyTime
      (fun x : ForgerCall => sigForgeCodec.enc ({}, (x.pk, {})))
      encForgerCall encBits := by
    realize_ppt [sigForgeCodec, WordCodec.ofDecoder]
  have hrun := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (Operation := sigExec.Channel) (External := Unit)
    (operationEncoding := encFinite sigExec.Channel)
    (program := fun e : EnvParam =>
      ProbOracleComp.lowerWith sigExec e.replyBound (Z e.secParam e.aux))
    (handler := fun (x : ForgerCall) request state =>
      wordHandle (fun κ C => routeCorrupt C (sigForgeFamily S κ C)) WordInterface.unitBits sigExec
        cert.codec (param (envOf x)) request state)
    (prepare := fun x : ForgerCall => envParam (envOf x))
    (initial := fun x : ForgerCall => sigForgeCodec.enc ({}, (x.pk, {})))
    (growth := fun (x : ForgerCall) w => cert.growth (param (envOf x)) w)
    hZ henv hhandler hinitial
    (fun x state => state ∈ Set.range
      (cert.codec (param (envOf x)).secParam (param (envOf x)).corrupted).enc)
    (fun x => ⟨({}, (x.pk, {})), hcodec ▸ rfl⟩)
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
    IsOraclePPT (encProd encBits encBits) (sigCutForger S C Z draw cut cap) := by
  have := (isOraclePPTOn_forgeRun S C hZ hcut hcap).preprocess
    (input := encProd (encProd encUnary encBits) encBits)
    (prepare := fun ((κ, pk), z) => (⟨κ, pk, z⟩ : ForgerCall)) (by realize_ppt)
  realize_ppt [sigCutForger, sigForgeCodec, WordCodec.ofDecoder]

end Cslib.Crypto.Protocols.UC
