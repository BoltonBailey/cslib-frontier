/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulLayout
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulPorts
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
public import CslibFrontier.Crypto.Protocols.UC.SubSessionPorts
import CslibFrontier.Foundations.Data.List.LookupUpdate

/-!
# Shared Word Ports and Session State for `MulOTSID` Multi-Session String OT

Defines the shared low-fan-out binary `WordPort` presentations, four-table association-list state
`MulOTWordState`, width-parameterized transitions, and refinement core shared by `HComMulSimWord`
and `HComMulProtocolWord` (#1212).

* **Codecs and ports:** reuses `mulSpecDecoder` (`AuthGMWFromHComAnd.HComMulPorts`),
  `otInputEquiv`, `otOutputEquiv`, and `fotBoolBackPort` (`UC.ObliviousTransfer.Ports`), and
  `subSessionInputPort` / `subSessionBackdoorPort` (`UC.SubSessionPorts`) to expose `encMulOTSID`,
  `mulOTSIDDecoder`, `encOTBitsMsgs`, `otBitsMsgsDecoder`, `fotBitsIn`, `mulOTPartyPort`, and
  `mulOTBackPort` without duplicate definitions.
* **Parameterized normalization:** `MulOTWordState.stepIn L eagerNorm` shares one party-port
  transition and refinement theorem `MulOTWordState.stepIn_toSession` across both callers: the
  simulator `HComMulSimWord` passes `eagerNorm = true` (`L = mulOTLen κ`) for eager normalized
  writes, while `fMulOTWord` (`HComMulProtocolWord.MultiOT`) passes `eagerNorm = false` so raw
  submitted sender messages satisfy the request-only additive growth bound and normalize lazily on
  receiver `query` via `BitString.listRow L 0`.

## Model boundary

All definitions operate inside this library's static-corruption, two-party, pull-based word-port UC
model (`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encMulOTSID`, `mulOTSIDDecoder`: framed tuple encoding and total
  decoder for `MulOTSID`.
* `Cslib.Crypto.Protocols.UC.encOTBitsMsgs`, `otBitsMsgsDecoder`, `encOTBitsInput`,
  `otBitsInputDecoder`, `encOTBitsOutput`, `otBitsOutputDecoder`, `fotBitsIn`: binary encodings,
  total decoders, and single-session party word port for `OTInput (List Bool)` /
  `OTOutput (List Bool)`.
* `Cslib.Crypto.Protocols.UC.mulOTPartyPort`, `mulOTBackPort`: two-party and backdoor word ports for
  `MulOTSID`-indexed multi-session string OT.
* `Cslib.Crypto.Protocols.UC.MulOTWordState`, `encMulOTWordState`,
  `mulOTWordStateDecoder`: four-table OT word state and framing codecs.
* `Cslib.Crypto.Protocols.UC.MulOTWordState.toSession`, `MulOTWordState.recvOut`,
  `MulOTWordState.statusOf`, `MulOTWordState.stepIn`, `MulOTWordState.stepBack`: session
  interpretation, receiver query output, status query, and parameterized step transitions.

## Main results

* `Cslib.Crypto.Protocols.UC.MulOTWordState.recvOut_eq_receiverOutput`,
  `MulOTWordState.stepIn_toSession`, `MulOTWordState.stepBack_toSession`: exact single-step
  refinement laws against `fotFixedLenInput` and `fotFixedLenBackdoor` for both eager and lazy
  normalization modes.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM
open Cslib.ForMathlib.List (lookup_cons_eq_functionUpdate contains_cons_eq_functionUpdate)

/-! ### Codecs for `MulOTSID` and `List Bool` string-OT ports -/

/-- Framed tuple encoding `(spec, mId, rep)` and total decoder for `MulOTSID`, reusing
`mulSpecDecoder` with binary `encNat` session and repetition indices. -/
dec_structure encMulOTSID mulOTSIDDecoder : MulOTSID where
  spec : mulSpecDecoder, mId : Decoder.nat, rep : Decoder.nat

/-- Framed pair encoding `(m₀, m₁)` and total decoder for `OTMessages (List Bool)` over raw
`encBits` words. -/
dec_structure encOTBitsMsgs otBitsMsgsDecoder : OTMessages (List Bool) where
  m₀ : Decoder.bits, m₁ : Decoder.bits

/-- Binary encoding of `OTInput (List Bool)` via `otInputEquiv (List Bool)`:
`send msgs ↦ false :: encOTBitsMsgs msgs`, `choose b ↦ [true, true, b]`, `query ↦ [true]`. -/
abbrev encOTBitsInput : OTInput (List Bool) ↪ List Bool :=
  (otInputEquiv (List Bool)).toEmbedding.trans (encSum encOTBitsMsgs (encSilentOption encBool))

/-- Total polynomial-time decoder for `encOTBitsInput`. -/
@[expose] def otBitsInputDecoder : Decoder encOTBitsInput :=
  (Decoder.sum otBitsMsgsDecoder (Decoder.option Decoder.bool)).mapEquiv (otInputEquiv (List Bool))

/-- Binary encoding of `OTOutput (List Bool)` via `otOutputEquiv (List Bool)`:
`aborted ↦ []`, `delivered bs ↦ true :: bs`. -/
abbrev encOTBitsOutput : OTOutput (List Bool) ↪ List Bool :=
  (otOutputEquiv (List Bool)).toEmbedding.trans (encSilentOption encBits)

/-- Total polynomial-time decoder for `encOTBitsOutput`. -/
@[expose] def otBitsOutputDecoder : Decoder encOTBitsOutput :=
  (Decoder.option Decoder.bits).mapEquiv (otOutputEquiv (List Bool))

/-- Single-session per-party word port for `OTInput (List Bool) → OTOutput (List Bool)`. -/
@[expose] def fotBitsIn : WordPort (OTInput (List Bool)) (OTOutput (List Bool)) :=
  .ofDecoder otBitsInputDecoder otBitsOutputDecoder

/-- Two-party word port for `MulOTSID`-indexed multi-session string OT. -/
abbrev mulOTPartyPort :
    WordPort (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool)))
      (Option (OTOutput (List Bool))) :=
  WordPort.party (subSessionInputPort mulOTSIDDecoder fotBitsIn)

/-- Backdoor word port for `MulOTSID`-indexed multi-session string OT, reusing `fotBoolBackPort`
for the message-independent `OTBackdoor` / `OTBackdoorReply` interface. -/
@[expose] def mulOTBackPort :
    WordPort (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply :=
  subSessionBackdoorPort mulOTSIDDecoder fotBoolBackPort

/-! ### Shared four-table `MulOTWordState`, transitions, and refinement core -/

/-- Split prepend-only four-table association-list word state for `MulOTSID → FixedLenOTState`. -/
structure MulOTWordState : Type where
  /-- Sender message pairs keyed by `MulOTSID`. -/
  msgs : List (MulOTSID × OTMessages (List Bool)) := []
  /-- Receiver choice bits keyed by `MulOTSID`. -/
  choice : List (MulOTSID × Bool) := []
  /-- Delivered OT session identifiers. -/
  deliv : List MulOTSID := []
  /-- Aborted OT session identifiers. -/
  abort : List MulOTSID := []
  deriving DecidableEq, Repr

/-- Framed tuple encoding and total decoder for `MulOTWordState`. -/
dec_structure encMulOTWordState mulOTWordStateDecoder : MulOTWordState where
  msgs : (Decoder.list (mulOTSIDDecoder.pair otBitsMsgsDecoder)),
  choice : (Decoder.list (mulOTSIDDecoder.pair Decoder.bool)),
  deliv : (Decoder.list mulOTSIDDecoder),
  abort : (Decoder.list mulOTSIDDecoder)

/-- Interpret `ot` at session `sid` as a `FixedLenOTState` of width `L`, normalizing any stored
sender messages via `fitOTMessages L`. -/
@[expose] def MulOTWordState.toSession (L : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    FixedLenOTState where
  msgLen := L
  ot :=
    { senderMsgs := (ot.msgs.lookup sid).map (fitOTMessages L)
      receiverChoice := ot.choice.lookup sid
      delivered := ot.deliv.contains sid
      aborted := ot.abort.contains sid }

/-- Receiver `1`'s observable output for session `sid` at width `L`, normalizing lazily via
`BitString.listRow`. -/
@[expose] def MulOTWordState.recvOut (L : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    Option (OTOutput (List Bool)) :=
  if ot.abort.contains sid then some .aborted
  else if ot.deliv.contains sid then
    match ot.msgs.lookup sid, ot.choice.lookup sid with
    | some msgs, some b => some (.delivered (BitString.listRow L 0 (msgs.select b)))
    | _, _ => none
  else none

/-- Public `OTStatus` flags for session `sid`. -/
@[expose] def MulOTWordState.statusOf (ot : MulOTWordState) (sid : MulOTSID) : OTStatus where
  senderReady := (ot.msgs.lookup sid).isSome
  receiverReady := (ot.choice.lookup sid).isSome
  delivered := ot.deliv.contains sid
  aborted := ot.abort.contains sid

/-- Shared party-port step on `MulOTWordState` at width `L`: when `eagerNorm = true` sender
messages are normalized via `fitOTMessages L` on `send`, and when `eagerNorm = false` raw messages
are recorded and normalized lazily on receiver `query`. -/
@[expose] def MulOTWordState.stepIn (L : ℕ) (eagerNorm : Bool) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    Option (OTOutput (List Bool)) × MulOTWordState :=
  if i = 0 then
    match req.input with
    | .send msgs =>
      if (ot.msgs.lookup req.ssid).isNone then
        let msgs' := if eagerNorm then fitOTMessages L msgs else msgs
        (none, { ot with msgs := (req.ssid, msgs') :: ot.msgs })
      else (none, ot)
    | .choose _ | .query => (none, ot)
  else
    match req.input with
    | .choose b =>
      if (ot.choice.lookup req.ssid).isNone then
        (none, { ot with choice := (req.ssid, b) :: ot.choice })
      else (none, ot)
    | .query => (ot.recvOut L req.ssid, ot)
    | .send _ => (none, ot)

/-- Shared backdoor step on `MulOTWordState`. -/
@[expose] def MulOTWordState.stepBack (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) : OTBackdoorReply × MulOTWordState :=
  match q.query with
  | .query => (.status (ot.statusOf q.ssid), ot)
  | .deliver =>
    if (ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
        !ot.abort.contains q.ssid then
      (.ack, { ot with deliv := q.ssid :: ot.deliv })
    else (.ack, ot)
  | .abort =>
    if !ot.deliv.contains q.ssid then (.ack, { ot with abort := q.ssid :: ot.abort })
    else (.ack, ot)

/-- `MulOTWordState.recvOut` agrees with `(ot.toSession L sid).ot.receiverOutput`. -/
theorem MulOTWordState.recvOut_eq_receiverOutput (L : ℕ) (ot : MulOTWordState) (sid : MulOTSID) :
    ot.recvOut L sid = (ot.toSession L sid).ot.receiverOutput := by
  dsimp only [MulOTWordState.recvOut, MulOTWordState.toSession, OTState.receiverOutput]
  split_ifs
  · rfl
  · cases ot.msgs.lookup sid with
    | none => rfl
    | some msgs =>
      cases ot.choice.lookup sid with
      | none => rfl
      | some b => simp only [Option.map_some, fitOTMessages_select, BitString.listRow_zero]
  · rfl

private theorem fitOTMessages_if_eager (L : ℕ) (eagerNorm : Bool) (msgs : OTMessages (List Bool)) :
    fitOTMessages L (if eagerNorm then fitOTMessages L msgs else msgs) = fitOTMessages L msgs := by
  cases eagerNorm
  · rfl
  · exact fitOTMessages_eq (length_fitOTMessages_m₀ _ _) (length_fitOTMessages_m₁ _ _)

/-- `MulOTWordState.stepIn` refines `fotFixedLenInput` + `Function.update` under `toSession L` for
both eager (`eagerNorm = true`) and raw (`eagerNorm = false`) writes. -/
theorem MulOTWordState.stepIn_toSession (L : ℕ) (eagerNorm : Bool) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) (ot : MulOTWordState) :
    ((ot.stepIn L eagerNorm i req).1, (ot.stepIn L eagerNorm i req).2.toSession L) =
      let res := fotFixedLenInput i req.input (ot.toSession L req.ssid)
      (res.1, Function.update (ot.toSession L) req.ssid res.2) := by
  dsimp only [MulOTWordState.stepIn, fotFixedLenInput]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    cases req.input with
    | choose _ | query => simp [Function.update_eq_self]
    | send msgs =>
      have hn : (ot.toSession L req.ssid).ot.senderMsgs.isNone = (ot.msgs.lookup req.ssid).isNone :=
        by simp [MulOTWordState.toSession]
      rw [hn]
      by_cases hm : (ot.msgs.lookup req.ssid).isNone = true
      · simp only [hm, ↓reduceIte]
        refine Prod.ext rfl (funext fun sid' => ?_)
        dsimp only [MulOTWordState.toSession]
        rw [congrFun (lookup_cons_eq_functionUpdate req.ssid _ ot.msgs) sid']
        by_cases hs : sid' = req.ssid
        · subst hs
          simp only [Function.update_self, Option.map_some, fitOTMessages_if_eager]
        · simp [Function.update_of_ne hs, MulOTWordState.toSession]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
  · simp only [hi, ↓reduceIte]
    cases req.input with
    | send _ => simp [Function.update_eq_self]
    | query => simp [MulOTWordState.recvOut_eq_receiverOutput, Function.update_eq_self]
    | choose b =>
      have hn : (ot.toSession L req.ssid).ot.receiverChoice.isNone =
          (ot.choice.lookup req.ssid).isNone := rfl
      rw [hn]
      split_ifs
      · refine Prod.ext rfl (funext fun sid' => ?_)
        dsimp only [MulOTWordState.toSession]
        rw [congrFun (lookup_cons_eq_functionUpdate req.ssid b ot.choice) sid']
        by_cases hs : sid' = req.ssid <;> simp [Function.update, hs, MulOTWordState.toSession]
      · simp [Function.update_eq_self]

/-- `MulOTWordState.stepBack` refines `fotFixedLenBackdoor` + `Function.update` under
`toSession L`. -/
theorem MulOTWordState.stepBack_toSession (L : ℕ) (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTWordState) :
    ((ot.stepBack q).1, (ot.stepBack q).2.toSession L) =
      let res := fotFixedLenBackdoor q.query (ot.toSession L q.ssid)
      (res.1, Function.update (ot.toSession L) q.ssid res.2) := by
  dsimp only [MulOTWordState.stepBack, fotFixedLenBackdoor]
  cases q.query with
  | query =>
    refine Prod.ext ?_ (Function.update_eq_self _ _).symm
    simp [MulOTWordState.statusOf, MulOTWordState.toSession, OTState.status]
  | deliver =>
    dsimp only
    have hg : ((ot.toSession L q.ssid).ot.senderMsgs.isSome &&
        (ot.toSession L q.ssid).ot.receiverChoice.isSome && !(ot.toSession L q.ssid).ot.aborted) =
        ((ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
          !ot.abort.contains q.ssid) := by
      simp [MulOTWordState.toSession]
    rw [hg]
    by_cases h : ((ot.msgs.lookup q.ssid).isSome && (ot.choice.lookup q.ssid).isSome &&
        !ot.abort.contains q.ssid) = true
    · simp only [h, ↓reduceIte]
      refine Prod.ext rfl (funext fun sid' => ?_)
      dsimp only [MulOTWordState.toSession]
      rw [congrFun (contains_cons_eq_functionUpdate q.ssid ot.deliv) sid']
      by_cases hs : sid' = q.ssid <;> simp [Function.update, hs, MulOTWordState.toSession]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
  | abort =>
    dsimp only
    have hd : (ot.toSession L q.ssid).ot.delivered = ot.deliv.contains q.ssid := rfl
    rw [hd]
    by_cases h : (!ot.deliv.contains q.ssid) = true
    · simp only [h, ↓reduceIte]
      refine Prod.ext rfl (funext fun sid' => ?_)
      dsimp only [MulOTWordState.toSession]
      rw [congrFun (contains_cons_eq_functionUpdate q.ssid ot.abort) sid']
      by_cases hs : sid' = q.ssid <;> simp [Function.update, hs, MulOTWordState.toSession]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]

/-! ### Checked wire-layout and parameterized OT trace witnesses -/

/- Encoded-word pins for `fotBitsIn`, `mulOTPartyPort`, and `mulOTBackPort`, plus codec
round-trip and eager vs raw `MulOTWordState` behavior checks. -/
private example :
    let sid : MulOTSID := ⟨⟨0, 1, 2, 3⟩, 0, 0⟩
    let msgs : OTMessages (List Bool) := ⟨[true, false, true, true], [true]⟩
    let otRaw := (({} : MulOTWordState).stepIn 3 false 0 ⟨sid, .send msgs⟩).2
    let otEager := (({} : MulOTWordState).stepIn 3 true 0 ⟨sid, .send msgs⟩).2
    fotBitsIn.queryDecoder.decode (fotBitsIn.query (.send ⟨[true], [false]⟩)) =
        .send ⟨[true], [false]⟩ ∧
      fotBitsIn.query .query = [true] ∧
      fotBitsIn.query (.choose true) = [true, true, true] ∧
      mulOTPartyPort.reply none = [] ∧
      mulOTPartyPort.reply (some .aborted) = [true] ∧
      mulOTPartyPort.reply (some (.delivered [true, false])) = [true, true, true, false] ∧
      mulOTBackPort.reply .ack = [] ∧
      mulOTWordStateDecoder.decode (encMulOTWordState otEager) = otEager ∧
      otRaw.msgs = [(sid, msgs)] ∧
      otEager.msgs = [(sid, ⟨[true, false, true], [true, false, false]⟩)] :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    mulOTWordStateDecoder.decode_enc _, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC

end
