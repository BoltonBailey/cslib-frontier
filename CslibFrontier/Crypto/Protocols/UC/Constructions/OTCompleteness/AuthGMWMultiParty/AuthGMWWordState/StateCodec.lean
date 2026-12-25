/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# State Word Codecs and Polynomial-Time Helpers for `authGMWHybridWord`

Defines framed binary encodings and total `Decoder` codecs for the grouped association-list word
states of `authGMWHybridWord` (`WireState`, `SacState`, `OpenState`, `PartyState`, `PubState`,
`HybridState`) reusing `Decoder.finFn` for canonical-order `Fin n` party tables, together with the
`scoped fun_prop` state-accessor, slot-layout, reply-extractor, and public party-step lemmas
consumed by `AuthGMWWordState.NetPPT` and `AuthGMWMultiParty.AuthGMWWordState` (#1212).

All declarations live in `Cslib.Crypto.Protocols.UC.AuthGMWWordState` and operate in this library's
fixed-`n`, static-corruption, pull-based word-port UC model; no equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.encSacState`, `sacStateDecoder`, `encWireState`,
  `wireStateDecoder`, `encOpenState`, `openStateDecoder`, `encPartyState`, `partyStateDecoder`,
  `encPubState`, `pubStateDecoder`, `encHybridState`, `hybridStateDecoder`: framed binary encodings
  and total decoders for the `authGMWHybridWord` states.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.subIface`: finite-channel `WordInterface` for
  `AuthGMWSubSpec n` via `hetMultiPartyInterface`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.computable_authGMWMultiCap`,
  `computable_authGMWPairCap`: polynomial-time closure of the derived subroutine capacities.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.computable_partyStepInput`: polynomial-time
  certificate for `PartyState.stepInput` over `authGMWPartyPort n`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWWordState

open Turing.MultiTapeTM

/-! ### Grouped word-state encodings and total decoders -/

/-- Framed binary encoding and total decoder for `SacState`. -/
dec_structure encSacState sacStateDecoder : SacState where
  mask : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  prod : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  coin : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  coinOpened : (Decoder.list (Decoder.nat.pair Decoder.nat)),
  dOpen : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  vOpen : (Decoder.list ((Decoder.nat.pair Decoder.nat).pair Decoder.bool)),
  verified : (Decoder.list (Decoder.nat.pair Decoder.nat))

/-- Framed binary encoding of `WireState n`. -/
enc_structure encWireState (n : ℕ) : WireState n where
  wireCmd : (encList (encProd encNat (encAuthGMWWireOp n))),
  inputVal : (encList (encProd encNat encBool)),
  zeroCommitted : encBool,
  started : (encList encNat),
  share : (encList (encProd encNat encBool)),
  locAnd : (encList (encProd encNat encBool)),
  crossShare : (encList (encProd encNat (encFinFn n encBool))),
  ready : (encList encNat)

/-- Total decoder for `encWireState n` (`n ≥ 1`). -/
@[expose] def wireStateDecoder (n : ℕ) [NeZero n] : Decoder (encWireState n) :=
  let dNB := Decoder.list (Decoder.nat.pair Decoder.bool)
  let dNL := Decoder.list Decoder.nat
  ((Decoder.list (Decoder.nat.pair (authGMWWireOpDecoder n))).pair
    (dNB.pair (Decoder.bool.pair (dNL.pair (dNB.pair (dNB.pair
      ((Decoder.list (Decoder.nat.pair (Decoder.finFn n Decoder.bool))).pair dNL))))))).map
    (fun ⟨wc, iv, zc, st, sh, la, cs, rd⟩ => ⟨wc, iv, zc, st, sh, la, cs, rd⟩)
    (fun w => (w.wireCmd, w.inputVal, w.zeroCommitted, w.started, w.share, w.locAnd,
      w.crossShare, w.ready))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `OpenState n`. -/
enc_structure encOpenState (n : ℕ) : OpenState n where
  openVote : (encList (encProd encNat (encFinEnum (Fin n)))),
  openStarted : (encList (encProd encNat (encFinEnum (Fin n)))),
  openSent : (encList (encProd encNat (encFinEnum (Fin n)))),
  opened : (encList (encProd encNat encBool)),
  aborted : encBool

/-- Total decoder for `encOpenState n` (`n ≥ 1`). -/
@[expose] def openStateDecoder (n : ℕ) [NeZero n] : Decoder (encOpenState n) :=
  let dNF := Decoder.list (Decoder.nat.pair (WordPort.finDecoder n))
  (dNF.pair (dNF.pair (dNF.pair
    ((Decoder.list (Decoder.nat.pair Decoder.bool)).pair Decoder.bool)))).map
    (fun ⟨ov, os, sn, op, ab⟩ => ⟨ov, os, sn, op, ab⟩)
    (fun o => (o.openVote, o.openStarted, o.openSent, o.opened, o.aborted))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `PartyState n`. -/
enc_structure encPartyState (n : ℕ) : PartyState n where
  wire : (encWireState n),
  syncMask : (encList (encProd (encAuthGMWSyncKey n) encBool)),
  syncVerified : (encList (encAuthGMWSyncKey n)),
  sac : encSacState,
  openSt : (encOpenState n)

/-- Total decoder for `encPartyState n` (`n ≥ 1`). -/
@[expose] def partyStateDecoder (n : ℕ) [NeZero n] : Decoder (encPartyState n) :=
  let dSK := authGMWSyncKeyDecoder n
  ((wireStateDecoder n).pair ((Decoder.list (dSK.pair Decoder.bool)).pair
    ((Decoder.list dSK).pair (sacStateDecoder.pair (openStateDecoder n))))).map
    (fun ⟨w, sm, sv, sc, os⟩ => ⟨w, sm, sv, sc, os⟩)
    (fun p => (p.wire, p.syncMask, p.syncVerified, p.sac, p.openSt))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `PubState n` (`syncChallenge`, `syncResponse`, and `openReady`). -/
enc_structure encPubState (n : ℕ) : PubState n where
  syncChallenge : (encList (encProd (encAuthGMWSyncKey n) encBool)),
  syncResponse : (encList (encProd (encAuthGMWSyncKey n) encBool)),
  openReady : (encList (encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n)))))

/-- Total decoder for `encPubState n` (`n ≥ 1`). -/
@[expose] def pubStateDecoder (n : ℕ) [NeZero n] : Decoder (encPubState n) :=
  let dF := WordPort.finDecoder n
  let dSKB := Decoder.list ((authGMWSyncKeyDecoder n).pair Decoder.bool)
  let dOR := Decoder.list (dF.pair (Decoder.nat.pair dF))
  (dSKB.pair (dSKB.pair dOR)).map
    (fun ⟨ch, rs, or⟩ => ⟨ch, rs, or⟩)
    (fun p => (p.syncChallenge, p.syncResponse, p.openReady))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `HybridState n`. -/
enc_structure encHybridState (n : ℕ) : HybridState n where
  party : (encFinFn n (encPartyState n)),
  pub : (encPubState n)

/-- Total decoder for `encHybridState n` (`n ≥ 1`). -/
@[expose] def hybridStateDecoder (n : ℕ) [NeZero n] : Decoder (encHybridState n) :=
  ((Decoder.finFn n (partyStateDecoder n)).pair (pubStateDecoder n)).map
    (fun ⟨pt, pub⟩ => ⟨pt, pub⟩) (fun st => (st.party, st.pub))
    (fun _ => rfl) (fun _ => rfl)

/-- Finite-channel (`Fin (pairCount n + 1)`) word interface for `AuthGMWSubSpec n`. -/
noncomputable abbrev subIface (n : ℕ) [NeZero n] : WordInterface (AuthGMWSubSpec n) :=
  hetMultiPartyInterface (authGMWSubPartyPort n)

/-! ### Capacity closure and finite-index helpers -/

/-- `authGMWMultiCap n cap` is computable in polynomial time from unary `κ` to binary `encNat`
whenever `cap` is. -/
theorem computable_authGMWMultiCap (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (authGMWMultiCap n cap) encUnary encNat := by
  have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => mpGMWMultiStride n p.1 * p.2)
      (encProd encNat encNat) encNat := by
    realize_ppt [mpGMWMultiStride]
  exact hmul.comp (ComputableInPolyTime.unary_to_binary.prod hcap)

/-- `authGMWPairCap cap` is computable in polynomial time from unary `κ` to binary `encNat`
whenever `cap` is. -/
theorem computable_authGMWPairCap {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (authGMWPairCap cap) encUnary encNat := by
  have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => 1 + mpGMWPairStride p.1 * p.2)
      (encProd encNat encNat) encNat := by
    realize_ppt [mpGMWPairStride]
  exact hmul.comp (ComputableInPolyTime.unary_to_binary.prod hcap)

/-- `pairRoleOf` is computable in polynomial time for fixed `n`. -/
@[scoped fun_prop] theorem computable_pairRoleOf {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {i j : γ → Fin n}
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hj : ComputableInPolyTime j encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => pairRoleOf (i a) (j a)) encIn (encFinEnum (Fin 2)) :=
  (ComputableInPolyTime.of_finite (fun x : Fin n × Fin n => pairRoleOf x.1 x.2)).comp
    (hi.prod hj)

/-- `xorPeers` is computable in polynomial time for fixed `n`. -/
@[scoped fun_prop] theorem computable_xorPeers {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {i : γ → Fin n} {f : γ → Fin n → Bool}
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hf : ComputableInPolyTime f encIn (encFinFn n encBool)) :
    ComputableInPolyTime (fun a => xorPeers (i a) (f a)) encIn encBool :=
  (ComputableInPolyTime.of_finite (fun x : Fin n × (Fin n → Bool) => xorPeers x.1 x.2)).comp
    (hi.prod hf)

/-! ### Polynomial-time `HybridState` accessors and updaters -/

/-- Reading party `i`'s word state from `HybridState n` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_party_apply {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {st : γ → HybridState n} {i : γ → Fin n}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (st a).party (i a)) encIn (encPartyState n) :=
  ComputableInPolyTime.finFn_apply' (encHybridState_party_polyTime n hst) hi

/-- `HybridState.updParty` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_updParty {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → HybridState n} {i : γ → Fin n} {p : γ → PartyState n}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hp : ComputableInPolyTime p encIn (encPartyState n)) :
    ComputableInPolyTime (fun a => (st a).updParty (i a) (p a)) encIn (encHybridState n) := by
  realize_ppt [HybridState.updParty]

/-- `HybridState.updWire` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_updWire {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → HybridState n} {i : γ → Fin n} {ws : γ → WireState n}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hws : ComputableInPolyTime ws encIn (encWireState n)) :
    ComputableInPolyTime (fun a => (st a).updWire (i a) (ws a)) encIn (encHybridState n) := by
  realize_ppt [HybridState.updWire]

/-- `HybridState.updSac` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_updSac {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → HybridState n} {i : γ → Fin n} {sc : γ → SacState}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hsc : ComputableInPolyTime sc encIn encSacState) :
    ComputableInPolyTime (fun a => (st a).updSac (i a) (sc a)) encIn (encHybridState n) := by
  realize_ppt [HybridState.updSac]

/-- `HybridState.updOpen` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_updOpen {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → HybridState n} {i : γ → Fin n} {os : γ → OpenState n}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hos : ComputableInPolyTime os encIn (encOpenState n)) :
    ComputableInPolyTime (fun a => (st a).updOpen (i a) (os a)) encIn (encHybridState n) := by
  realize_ppt [HybridState.updOpen]

/-- `HybridState.updShare` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_updShare {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → HybridState n} {i : γ → Fin n} {w : γ → ℕ} {sh : γ → Bool}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w encIn encNat)
    (hsh : ComputableInPolyTime sh encIn encBool) :
    ComputableInPolyTime (fun a => (st a).updShare (i a) (w a) (sh a))
      encIn (encHybridState n) := by
  realize_ppt [HybridState.updShare]

/-- `HybridState.updSyncCh` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_updSyncCh {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → HybridState n} {sk : γ → AuthGMWSyncKey n} {b : γ → Bool}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hsk : ComputableInPolyTime sk encIn (encAuthGMWSyncKey n))
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => (st a).updSyncCh (sk a) (b a)) encIn (encHybridState n) := by
  realize_ppt [HybridState.updSyncCh]

/-- `HybridState.updSyncResp` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_updSyncResp {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → HybridState n} {sk : γ → AuthGMWSyncKey n} {b : γ → Bool}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hsk : ComputableInPolyTime sk encIn (encAuthGMWSyncKey n))
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => (st a).updSyncResp (sk a) (b a)) encIn (encHybridState n) := by
  realize_ppt [HybridState.updSyncResp]

/-- `HybridState.updOpenReady` is polynomial-time. -/
@[scoped fun_prop] theorem computable_hybrid_updOpenReady {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {st : γ → HybridState n} {i : γ → Fin n} {w : γ → ℕ} {r : γ → Fin n}
    (hst : ComputableInPolyTime st encIn (encHybridState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (st a).updOpenReady (i a) (w a) (r a))
      encIn (encHybridState n) := by
  realize_ppt [HybridState.updOpenReady]

/-- `HybridState.setReadyAll` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_hybrid_setReadyAll {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {C : γ → Finset (Fin n)} {w : γ → ℕ} {st : γ → HybridState n}
    (hC : ComputableInPolyTime C encIn (encFinite (Finset (Fin n))))
    (hw : ComputableInPolyTime w encIn encNat)
    (hst : ComputableInPolyTime st encIn (encHybridState n)) :
    ComputableInPolyTime (fun a => (st a).setReadyAll (C a) (w a)) encIn (encHybridState n) := by
  have hpt : ComputableInPolyTime
      (fun a => fun i : Fin n =>
        if i ∈ C a then (st a).party i
        else
          let p := (st a).party i
          { p with wire := { p.wire with ready := w a :: p.wire.ready } })
      encIn (encFinFn n (encPartyState n)) :=
    ComputableInPolyTime.finFn fun i => by
      have hi : ComputableInPolyTime (fun _ : γ => i) encIn (encFinEnum (Fin n)) := .const i
      realize_ppt
  exact encHybridState_mk_polyTime n hpt (encHybridState_pub_polyTime n hst)

/-- `HybridState.setAbortAll` (with `C.Nonempty` gating) is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_hybrid_setAbortAll {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {C : γ → Finset (Fin n)} {st : γ → HybridState n}
    (hC : ComputableInPolyTime C encIn (encFinite (Finset (Fin n))))
    (hst : ComputableInPolyTime st encIn (encHybridState n)) :
    ComputableInPolyTime (fun a => (st a).setAbortAll (C a)) encIn (encHybridState n) := by
  have hne : ComputableInPolyTime (fun a => decide (C a).Nonempty) encIn encBool :=
    (ComputableInPolyTime.of_finite (fun S : Finset (Fin n) => decide S.Nonempty)).comp hC
  let partyFn (a : γ) (i : Fin n) : PartyState n :=
    if i ∈ C a then (st a).party i
    else { (st a).party i with openSt := { ((st a).party i).openSt with aborted := true } }
  have hpt : ComputableInPolyTime partyFn encIn (encFinFn n (encPartyState n)) :=
    ComputableInPolyTime.finFn fun i => by
      have hi : ComputableInPolyTime (fun _ : γ => i) encIn (encFinEnum (Fin n)) := .const i
      realize_ppt
  have hset : ComputableInPolyTime
      (fun a => ({ party := partyFn a, pub := (st a).pub } : HybridState n))
      encIn (encHybridState n) :=
    encHybridState_mk_polyTime n hpt (encHybridState_pub_polyTime n hst)
  exact (ComputableInPolyTime.ite_decide hne hset hst).of_enc_eq fun a => by
    simp only [HybridState.setAbortAll, partyFn]

/-! ### Polynomial-time wire-command, sync, and barrier predicates -/

/-- `PartyState.wireCmdAt` is polynomial-time. -/
@[scoped fun_prop] theorem computable_wireCmdAt {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → ℕ} {p : γ → PartyState n} {w : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encNat)
    (hp : ComputableInPolyTime p encIn (encPartyState n))
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => (p a).wireCmdAt (c a) (w a))
      encIn (encSilentOption (encAuthGMWWireOp n)) := by
  have hlk : ComputableInPolyTime (fun a => (p a).wire.wireCmd.lookup (w a))
      encIn (encSilentOption (encAuthGMWWireOp n)) := by realize_ppt
  have hbody : ComputableInPolyTime
      (fun z : γ × AuthGMWWireOp n => if z.2.inBounds (c z.1) then some z.2 else none)
      (encProd encIn (encAuthGMWWireOp n)) (encSilentOption (encAuthGMWWireOp n)) := by
    realize_ppt
  exact (ComputableInPolyTime.optionElimWithInput hlk (.const none) hbody).of_enc_eq fun a => by
    dsimp only [PartyState.wireCmdAt]
    cases (p a).wire.wireCmd.lookup (w a) <;> rfl

private theorem optElim_none {γ α β : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {eb : β ↪ List Bool} {o : γ → Option α} {f : γ × α → Option β}
    (ho : ComputableInPolyTime o eg (encSilentOption ea))
    (hf : ComputableInPolyTime f (encProd eg ea) (encSilentOption eb)) :
    ComputableInPolyTime (fun a => (o a).elim none (fun x => f (a, x)))
      eg (encSilentOption eb) :=
  ComputableInPolyTime.optionElimWithInput (body := fun a x => f (a, x)) ho (.const none) hf

/-- `wireOpAsInput` is polynomial-time. -/
@[scoped fun_prop] theorem computable_wireOpAsInput {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {o : γ → Option (AuthGMWWireOp n)}
    (ho : ComputableInPolyTime o encIn (encSilentOption (encAuthGMWWireOp n))) :
    ComputableInPolyTime (fun a => wireOpAsInput (o a))
      encIn (encSilentOption (encFinEnum (Fin n))) := by
  have hbody := authGMWWireOp_elim_poly n (eg := encIn)
    (ed := encSilentOption (encFinEnum (Fin n)))
    (fI := fun _ owner => some owner) (fG := fun _ _ => none)
    (by realize_ppt) (.const none)
  exact (optElim_none ho hbody).of_enc_eq fun a => by
    rcases o a with _ | (_ | _) <;> rfl

/-- `wireOpAsAnd` is polynomial-time. -/
@[scoped fun_prop] theorem computable_wireOpAsAnd {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {o : γ → Option (AuthGMWWireOp n)}
    (ho : ComputableInPolyTime o encIn (encSilentOption (encAuthGMWWireOp n))) :
    ComputableInPolyTime (fun a => wireOpAsAnd (o a))
      encIn (encSilentOption (encProd encNat encNat)) := by
  have hbody := authGMWWireOp_cases_poly n (eg := encIn)
    (ed := encSilentOption (encProd encNat encNat))
    (fI := fun _ _ => none) (fC := fun _ _ => none) (fN := fun _ _ => none)
    (fX := fun _ _ => none) (fA := fun _ q => some q)
    (.const none) (.const none) (.const none) (.const none) (by realize_ppt)
  exact (optElim_none ho hbody).of_enc_eq fun a => by
    rcases o a with _ | (_ | (_ | _ | _ | _)) <;> rfl

/-- `localShareWord` is polynomial-time. -/
@[scoped fun_prop] theorem computable_localShareWord {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {i : γ → Fin n} {sh : γ → List (ℕ × Bool)} {op : γ → AuthGMWWireOp n}
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hsh : ComputableInPolyTime sh encIn (encList (encProd encNat encBool)))
    (hop : ComputableInPolyTime op encIn (encAuthGMWWireOp n)) :
    ComputableInPolyTime (fun a => localShareWord (i a) (sh a) (op a)) encIn encBool :=
  ((authGMWWireOp_cases_poly n
      (eg := encProd (encFinEnum (Fin n)) (encList (encProd encNat encBool))) (ed := encBool)
      (fI := fun _ _ => false)
      (fC := fun s b => if s.1.val = 0 then b else false)
      (fN := fun s w₁ =>
        if s.1.val = 0 then !((s.2.lookup w₁).getD false) else (s.2.lookup w₁).getD false)
      (fX := fun s q => (s.2.lookup q.1).getD false ^^ (s.2.lookup q.2).getD false)
      (fA := fun _ _ => false)
      (.const false) (by realize_ppt) (by realize_ppt) (by realize_ppt) (.const false)).comp
    ((hi.prod hsh).prod hop)).of_enc_eq fun a => by
      dsimp only [Function.comp_apply]
      rcases op a with _ | (_ | _ | _ | _) <;> rfl

private theorem computable_syncKind_nat {γ : Type} {encIn : γ ↪ List Bool}
    (a0 a1 a2 base : ℕ) {k : γ → AuthGMWSyncKind}
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind) :
    ComputableInPolyTime (fun a => match k a with
      | .share => a0 | .locAnd => a1 | .cross => a2 | .sacMask t => base + t) encIn encNat :=
  ((encAuthGMWSyncKind_elim_polyTime (encP := encUnit) (encE := encNat)
      (g0 := fun _ => a0) (g1 := fun _ => a1) (g2 := fun _ => a2)
      (g3 := fun p : Unit × ℕ => base + p.2)
      (.const a0) (.const a1) (.const a2) (by realize_ppt)).comp
    ((ComputableInPolyTime.const ()).prod hk)).of_enc_eq fun a => by
      dsimp only [Function.comp_apply]
      cases k a <;> rfl

@[local fun_prop] private theorem computable_syncKind_toNat {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → AuthGMWSyncKind} (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind) :
    ComputableInPolyTime (fun a => (k a).toNat) encIn encNat :=
  (computable_syncKind_nat 0 1 2 3 hk).of_enc_eq fun a => by cases k a <;> rfl

@[local fun_prop] private theorem computable_syncKind_inBoundsBool {γ : Type}
    {encIn : γ ↪ List Bool} {κ : γ → ℕ} {k : γ → AuthGMWSyncKind}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind) :
    ComputableInPolyTime (fun a => (k a).inBoundsBool (κ a)) encIn encBool := by
  have helim := encAuthGMWSyncKind_elim_polyTime (encP := encNat) (encE := encBool)
    (g0 := fun _ => true) (g1 := fun _ => true) (g2 := fun _ => true)
    (g3 := fun p : ℕ × ℕ => decide (p.2 < p.1))
    (.const true) (.const true) (.const true) (by realize_ppt)
  exact (helim.comp ((ComputableInPolyTime.unary_succ_binary hκ).prod hk)).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    cases k a <;> rfl

/-- `AuthGMWSyncKey.valid` is polynomial-time for unary `κ` and binary `c`. -/
@[scoped fun_prop] theorem computable_syncKey_valid {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {κ c : γ → ℕ} {sk : γ → AuthGMWSyncKey n}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat)
    (hsk : ComputableInPolyTime sk encIn (encAuthGMWSyncKey n)) :
    ComputableInPolyTime (fun a => (sk a).valid (κ a) (c a)) encIn encBool := by
  realize_ppt [AuthGMWSyncKey.valid]

/-- `syncSlotReady` is polynomial-time. -/
@[scoped fun_prop] theorem computable_syncSlotReady {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → ℕ} {p : γ → PartyState n} {w : γ → ℕ} {k : γ → AuthGMWSyncKind}
    (hc : ComputableInPolyTime c encIn encNat)
    (hp : ComputableInPolyTime p encIn (encPartyState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind) :
    ComputableInPolyTime (fun a => syncSlotReady (c a) (p a) (w a) (k a)) encIn encBool := by
  have helim := encAuthGMWSyncKind_elim_polyTime (encP := encIn) (encE := encBool)
    (g0 := fun z : γ × Unit => ((p z.1).wire.share.lookup (w z.1)).isSome)
    (g1 := fun z : γ × Unit =>
      (wireOpAsAnd ((p z.1).wireCmdAt (c z.1) (w z.1))).isSome &&
        (p z.1).wire.started.contains (w z.1))
    (g2 := fun z : γ × Unit =>
      (wireOpAsAnd ((p z.1).wireCmdAt (c z.1) (w z.1))).isSome &&
        ((p z.1).wire.share.lookup (w z.1)).isSome)
    (g3 := fun z : γ × ℕ =>
      (wireOpAsAnd ((p z.1).wireCmdAt (c z.1) (w z.1))).isSome &&
        ((p z.1).sac.mask.lookup (w z.1, z.2)).isSome)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (helim.comp (ComputableInPolyTime.id'.prod hk)).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    cases k a <;> rfl

/-- `syncLocalBit` is polynomial-time. -/
@[scoped fun_prop] theorem computable_syncLocalBit {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → PartyState n} {w : γ → ℕ} {v : γ → Fin n} {k : γ → AuthGMWSyncKind}
    (hp : ComputableInPolyTime p encIn (encPartyState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hv : ComputableInPolyTime v encIn (encFinEnum (Fin n)))
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind) :
    ComputableInPolyTime (fun a => syncLocalBit (p a) (w a) (v a) (k a)) encIn encBool := by
  have helim := encAuthGMWSyncKind_elim_polyTime (encP := encIn) (encE := encBool)
    (g0 := fun z : γ × Unit => ((p z.1).wire.share.lookup (w z.1)).getD false)
    (g1 := fun z : γ × Unit => ((p z.1).wire.locAnd.lookup (w z.1)).getD false)
    (g2 := fun z : γ × Unit =>
      (((p z.1).wire.crossShare.lookup (w z.1)).getD fun _ => false) (v z.1))
    (g3 := fun z : γ × ℕ => ((p z.1).sac.mask.lookup (w z.1, z.2)).getD false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  exact (helim.comp (ComputableInPolyTime.id'.prod hk)).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    cases k a <;> rfl

/-- `allSyncVerified` is polynomial-time for unary `κ`. -/
@[scoped fun_prop] theorem computable_allSyncVerified {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {κ : γ → ℕ} {p : γ → PartyState n} {s v : γ → Fin n} {k : γ → AuthGMWSyncKind} {w : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hp : ComputableInPolyTime p encIn (encPartyState n))
    (hs : ComputableInPolyTime s encIn (encFinEnum (Fin n)))
    (hv : ComputableInPolyTime v encIn (encFinEnum (Fin n)))
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => allSyncVerified (κ a) (p a) (s a) (v a) (k a) (w a))
      encIn encBool :=
  ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range_binary' (by realize_ppt)) (by realize_ppt)

/-- `allSacVerified` is polynomial-time for unary `κ`. -/
@[scoped fun_prop] theorem computable_allSacVerified {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {κ : γ → ℕ} {p : γ → PartyState n} {w : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hp : ComputableInPolyTime p encIn (encPartyState n))
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => allSacVerified (κ a) (p a) (w a)) encIn encBool :=
  ComputableInPolyTime.allWithInput
    (ComputableInPolyTime.range_binary' (by realize_ppt)) (by realize_ppt)

/-- `allOpenStarted` (on `PubState.openReady`) is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_allOpenStarted {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {pub : γ → PubState n} {w : γ → ℕ} {r : γ → Fin n}
    (hpub : ComputableInPolyTime pub encIn (encPubState n))
    (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => allOpenStarted (pub a) (w a) (r a)) encIn encBool :=
  ComputableInPolyTime.allConst (List.finRange n) fun k _ => by
    have hk : ComputableInPolyTime (fun _ : γ => k) encIn (encFinEnum (Fin n)) := .const k
    realize_ppt

/-! ### Polynomial-time slot, multiplication-ID, spec, and opening-list layout -/

private theorem computable_multiSlot_of_off {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {κ w : γ → ℕ} {sl : γ → AuthGMWMultiSlot n}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat)
    (hoff : ComputableInPolyTime (fun a => (sl a).offset (κ a)) encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) (sl a)) encIn encNat := by
  have hκb := ComputableInPolyTime.unary_to_binary.comp hκ
  have hcomb : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => p.2.1 * mpGMWMultiStride n p.1 + p.2.2)
      (encProd encNat (encProd encNat encNat)) encNat := by
    realize_ppt [mpGMWMultiStride]
  exact hcomb.comp (hκb.prod (hw.prod hoff))

private theorem computable_pairSlot_of_off {γ : Type} {encIn : γ ↪ List Bool}
    {κ w : γ → ℕ} {sl : γ → AuthGMWPairSlot}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat)
    (hoff : ComputableInPolyTime (fun a => (sl a).offset (κ a)) encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) (sl a)) encIn encNat := by
  have hκb := ComputableInPolyTime.unary_to_binary.comp hκ
  have hcomb : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => 1 + p.2.1 * mpGMWPairStride p.1 + p.2.2)
      (encProd encNat (encProd encNat encNat)) encNat := by
    realize_ppt [mpGMWPairStride]
  exact hcomb.comp (hκb.prod (hw.prod hoff))

private theorem computable_mulId_of_off {γ : Type} {encIn : γ ↪ List Bool}
    {κ w : γ → ℕ} {mid : γ → AuthGMWMulId}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat)
    (hoff : ComputableInPolyTime (fun a => (mid a).offset (κ a)) encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMulId (κ a) (w a) (mid a)) encIn encNat := by
  have hκb := ComputableInPolyTime.unary_to_binary.comp hκ
  have hcomb : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => p.2.1 * mpGMWMulStride p.1 + p.2.2)
      (encProd encNat (encProd encNat encNat)) encNat := by
    realize_ppt [mpGMWMulStride]
  exact hcomb.comp (hκb.prod (hw.prod hoff))

section Slots

variable {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool} {κ w : γ → ℕ}

/-- `mpGMWMultiSlot n κ w .share` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ms_share
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) .share) encIn encNat :=
  computable_multiSlot_of_off hκ hw (.const 0)

/-- `mpGMWMultiSlot n κ w .locAnd` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ms_locAnd
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) .locAnd) encIn encNat :=
  computable_multiSlot_of_off hκ hw (.const 1)

/-- `mpGMWMultiSlot n κ w (.cross j)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ms_cross {j : γ → Fin n}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hj : ComputableInPolyTime j encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) (.cross (j a))) encIn encNat :=
  computable_multiSlot_of_off hκ hw (by realize_ppt [AuthGMWMultiSlot.offset])

/-- `mpGMWMultiSlot n κ w (.sacMask t)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ms_sacMask {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) (.sacMask (t a))) encIn encNat :=
  computable_multiSlot_of_off hκ hw (by realize_ppt [AuthGMWMultiSlot.offset])

/-- `mpGMWMultiSlot n κ w (.sacProd t)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ms_sacProd {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) (.sacProd (t a))) encIn encNat := by
  have hs := ComputableInPolyTime.unary_succ_binary hκ
  exact computable_multiSlot_of_off hκ hw (by realize_ppt [AuthGMWMultiSlot.offset])

/-- `mpGMWMultiSlot n κ w (.sacCoin t)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ms_sacCoin {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) (.sacCoin (t a))) encIn encNat := by
  have hs := ComputableInPolyTime.unary_succ_binary hκ
  exact computable_multiSlot_of_off hκ hw (by realize_ppt [AuthGMWMultiSlot.offset])

/-- `mpGMWMultiSlot n κ w (.mask v k r)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ms_mask {v : γ → Fin n} {k : γ → AuthGMWSyncKind}
    {r : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hv : ComputableInPolyTime v encIn (encFinEnum (Fin n)))
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind)
    (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) (.mask (v a) (k a) (r a)))
      encIn encNat := by
  have hκb := ComputableInPolyTime.unary_to_binary.comp hκ
  exact computable_multiSlot_of_off hκ hw (by realize_ppt [AuthGMWMultiSlot.offset])

/-- `mpGMWMultiSlot n κ w (k.multiSlot v)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ms_syncKind {v : γ → Fin n} {k : γ → AuthGMWSyncKind}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hv : ComputableInPolyTime v encIn (encFinEnum (Fin n)))
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind) :
    ComputableInPolyTime (fun a => mpGMWMultiSlot n (κ a) (w a) ((k a).multiSlot (v a)))
      encIn encNat := by
  have helim := encAuthGMWSyncKind_elim_polyTime (encP := encFinEnum (Fin n)) (encE := encNat)
    (g0 := fun _ => 0) (g1 := fun _ => 1)
    (g2 := fun p : Fin n × Unit => 2 + p.1.val)
    (g3 := fun p : Fin n × ℕ => (n + 2) + p.2)
    (.const 0) (.const 1) (by realize_ppt) (by realize_ppt)
  refine computable_multiSlot_of_off hκ hw ((helim.comp (hv.prod hk)).of_enc_eq fun a => ?_)
  dsimp only [Function.comp_apply]
  cases k a <;> rfl

/-- `mpGMWPairSlot κ w .share` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ps_share
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) .share) encIn encNat :=
  computable_pairSlot_of_off hκ hw (.const 0)

@[local fun_prop] private theorem computable_ps_inShare
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) .inShare) encIn encNat :=
  computable_pairSlot_of_off hκ hw (.const 1)

/-- `mpGMWPairSlot κ w .locAnd` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ps_locAnd
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) .locAnd) encIn encNat :=
  computable_pairSlot_of_off hκ hw (.const 2)

@[local fun_prop] private theorem computable_ps_mulAB
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) .mulAB) encIn encNat :=
  computable_pairSlot_of_off hκ hw (.const 3)

@[local fun_prop] private theorem computable_ps_mulBA
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) .mulBA) encIn encNat :=
  computable_pairSlot_of_off hκ hw (.const 4)

/-- `mpGMWPairSlot κ w .cross` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ps_cross
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) .cross) encIn encNat :=
  computable_pairSlot_of_off hκ hw (.const 5)

@[local fun_prop] private theorem computable_ps_pad {r : γ → Fin 2}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) (.pad (r a))) encIn encNat :=
  computable_pairSlot_of_off hκ hw (by realize_ppt [AuthGMWPairSlot.offset])

/-- `mpGMWPairSlot κ w (.sacMask t)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ps_sacMask {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) (.sacMask (t a))) encIn encNat :=
  computable_pairSlot_of_off hκ hw (by realize_ppt [AuthGMWPairSlot.offset])

@[local fun_prop] private theorem computable_ps_sacMulAY {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) (.sacMulAY (t a))) encIn encNat := by
  have hs := ComputableInPolyTime.unary_succ_binary hκ
  exact computable_pairSlot_of_off hκ hw (by realize_ppt [AuthGMWPairSlot.offset])

@[local fun_prop] private theorem computable_ps_sacMulYA {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) (.sacMulYA (t a))) encIn encNat := by
  have hs := ComputableInPolyTime.unary_succ_binary hκ
  exact computable_pairSlot_of_off hκ hw (by realize_ppt [AuthGMWPairSlot.offset])

/-- `mpGMWPairSlot κ w (.mask k r)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ps_mask {k : γ → AuthGMWSyncKind} {r : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind)
    (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) (.mask (k a) (r a))) encIn encNat := by
  have hs := ComputableInPolyTime.unary_succ_binary hκ
  exact computable_pairSlot_of_off hκ hw (by realize_ppt [AuthGMWPairSlot.offset])

/-- `mpGMWPairSlot κ w k.pairSlot` is polynomial-time. -/
@[scoped fun_prop] theorem computable_ps_syncKind {k : γ → AuthGMWSyncKind}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind) :
    ComputableInPolyTime (fun a => mpGMWPairSlot (κ a) (w a) (k a).pairSlot) encIn encNat :=
  computable_pairSlot_of_off hκ hw
    ((computable_syncKind_nat 0 2 5 8 hk).of_enc_eq fun a => by cases k a <;> rfl)

/-- `mpGMWMulId κ w .input` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mid_input
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMulId (κ a) (w a) .input) encIn encNat :=
  computable_mulId_of_off hκ hw (.const 0)

/-- `mpGMWMulId κ w .ab` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mid_ab
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMulId (κ a) (w a) .ab) encIn encNat :=
  computable_mulId_of_off hκ hw (.const 1)

/-- `mpGMWMulId κ w .ba` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mid_ba
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMulId (κ a) (w a) .ba) encIn encNat :=
  computable_mulId_of_off hκ hw (.const 2)

/-- `mpGMWMulId κ w (.pad r)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mid_pad {r : γ → Fin 2}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun a => mpGMWMulId (κ a) (w a) (.pad (r a))) encIn encNat :=
  computable_mulId_of_off hκ hw (by realize_ppt [AuthGMWMulId.offset])

/-- `mpGMWMulId κ w (.sacAY t)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mid_sacAY {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMulId (κ a) (w a) (.sacAY (t a))) encIn encNat :=
  computable_mulId_of_off hκ hw (by realize_ppt [AuthGMWMulId.offset])

/-- `mpGMWMulId κ w (.sacYA t)` is polynomial-time. -/
@[scoped fun_prop] theorem computable_mid_sacYA {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWMulId (κ a) (w a) (.sacYA (t a))) encIn encNat := by
  have hs := ComputableInPolyTime.unary_succ_binary hκ
  exact computable_mulId_of_off hκ hw (by realize_ppt [AuthGMWMulId.offset])

/-- `mpGMWSpecIn` is polynomial-time. -/
@[scoped fun_prop] theorem computable_specIn
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWSpecIn (κ a) (w a)) encIn encMulSpec := by
  realize_ppt [mpGMWSpecIn, mpGMWPairZero]

/-- `mpGMWSpecAB` is polynomial-time. -/
@[scoped fun_prop] theorem computable_specAB {w₁ w₂ : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (h1 : ComputableInPolyTime w₁ encIn encNat) (h2 : ComputableInPolyTime w₂ encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWSpecAB (κ a) (w a) (w₁ a) (w₂ a)) encIn encMulSpec := by
  realize_ppt [mpGMWSpecAB]

/-- `mpGMWSpecBA` is polynomial-time. -/
@[scoped fun_prop] theorem computable_specBA {w₁ w₂ : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (h1 : ComputableInPolyTime w₁ encIn encNat) (h2 : ComputableInPolyTime w₂ encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWSpecBA (κ a) (w a) (w₁ a) (w₂ a)) encIn encMulSpec := by
  realize_ppt [mpGMWSpecBA]

/-- `mpGMWSpecPad` is polynomial-time. -/
@[scoped fun_prop] theorem computable_specPad {r : γ → Fin 2}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun a => mpGMWSpecPad (κ a) (w a) (r a)) encIn encMulSpec := by
  realize_ppt [mpGMWSpecPad, mpGMWPairZero]

/-- `mpGMWSpecSacAY` is polynomial-time. -/
@[scoped fun_prop] theorem computable_specSacAY {w₂ t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (h2 : ComputableInPolyTime w₂ encIn encNat) (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWSpecSacAY (κ a) (w a) (w₂ a) (t a)) encIn encMulSpec := by
  realize_ppt [mpGMWSpecSacAY]

/-- `mpGMWSpecSacYA` is polynomial-time. -/
@[scoped fun_prop] theorem computable_specSacYA {w₂ t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (h2 : ComputableInPolyTime w₂ encIn encNat) (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWSpecSacYA (κ a) (w a) (w₂ a) (t a)) encIn encMulSpec := by
  realize_ppt [mpGMWSpecSacYA]

/-- `mpGMWSyncCheckIds` is polynomial-time. -/
@[scoped fun_prop] theorem computable_syncCheckIds {v : γ → Fin n} {k : γ → AuthGMWSyncKind}
    {t : γ → ℕ} {ch : γ → Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hv : ComputableInPolyTime v encIn (encFinEnum (Fin n)))
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind)
    (ht : ComputableInPolyTime t encIn encNat) (hch : ComputableInPolyTime ch encIn encBool) :
    ComputableInPolyTime (fun a => mpGMWSyncCheckIds (κ a) (w a) (v a) (k a) (t a) (ch a))
      encIn (encList encNat) := by
  realize_ppt [mpGMWSyncCheckIds]

/-- `mpGMWPairCheckIds` is polynomial-time. -/
@[scoped fun_prop] theorem computable_pairCheckIds {k : γ → AuthGMWSyncKind} {t : γ → ℕ}
    {ch : γ → Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hk : ComputableInPolyTime k encIn encAuthGMWSyncKind)
    (ht : ComputableInPolyTime t encIn encNat) (hch : ComputableInPolyTime ch encIn encBool) :
    ComputableInPolyTime (fun a => mpGMWPairCheckIds (κ a) (w a) (k a) (t a) (ch a))
      encIn (encList encNat) := by
  realize_ppt [mpGMWPairCheckIds]

/-- `mpGMWSacCoinIds` is polynomial-time. -/
@[scoped fun_prop] theorem computable_sacCoinIds {t : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWSacCoinIds n (κ a) (w a) (t a))
      encIn (encList encNat) := by
  realize_ppt [mpGMWSacCoinIds]

/-- `mpGMWSacDIds` is polynomial-time. -/
@[scoped fun_prop] theorem computable_sacDIds {w₁ t : γ → ℕ} {e : γ → Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (h1 : ComputableInPolyTime w₁ encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (he : ComputableInPolyTime e encIn encBool) :
    ComputableInPolyTime (fun a => mpGMWSacDIds n (κ a) (w a) (w₁ a) (t a) (e a))
      encIn (encList encNat) := by
  realize_ppt [mpGMWSacDIds]

/-- `mpGMWSacVIds` is polynomial-time. -/
@[scoped fun_prop] theorem computable_sacVIds {w₂ t : γ → ℕ} {e d : γ → Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (h2 : ComputableInPolyTime w₂ encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (he : ComputableInPolyTime e encIn encBool) (hd : ComputableInPolyTime d encIn encBool) :
    ComputableInPolyTime (fun a => mpGMWSacVIds n (κ a) (w a) (w₂ a) (t a) (e a) (d a))
      encIn (encList encNat) := by
  have h : ComputableInPolyTime (fun a =>
      mpGMWMultiSlot n (κ a) (w a) (.sacProd (t a)) ::
        (if e a then
          mpGMWMultiSlot n (κ a) (w a) .share ::
            (if d a then [mpGMWMultiSlot n (κ a) (w₂ a) .share] else [])
        else if d a then [mpGMWMultiSlot n (κ a) (w₂ a) .share] else []))
      encIn (encList encNat) := by realize_ppt
  exact h.of_enc_eq fun a => by
    dsimp only [mpGMWSacVIds]
    cases e a <;> cases d a <;> rfl

/-- `mpGMWPairLinIn` is polynomial-time. -/
@[scoped fun_prop] theorem computable_pairLinIn
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairLinIn (κ a) (w a)) encIn (encList encNat) := by
  realize_ppt [mpGMWPairLinIn]

/-- `mpGMWPairLinCross` is polynomial-time. -/
@[scoped fun_prop] theorem computable_pairLinCross
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => mpGMWPairLinCross (κ a) (w a)) encIn (encList encNat) := by
  realize_ppt [mpGMWPairLinCross]

/-- `mpGMWPairLinOpen` is polynomial-time. -/
@[scoped fun_prop] theorem computable_pairLinOpen {r : γ → Fin 2}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun a => mpGMWPairLinOpen (κ a) (w a) (r a))
      encIn (encList encNat) := by
  realize_ppt [mpGMWPairLinOpen]

/-- `mpGMWLinAnd` is polynomial-time for fixed `n`. -/
@[scoped fun_prop] theorem computable_linAnd {i : γ → Fin n}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hw : ComputableInPolyTime w encIn encNat)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => mpGMWLinAnd (κ a) (w a) (i a)) encIn (encList encNat) := by
  refine hi.finite_cases (branch := fun i₀ a => mpGMWLinAnd (κ a) (w a) i₀) fun i₀ => ?_
  have htail := ComputableInPolyTime.mapConst ((List.finRange n).filter (· ≠ i₀))
    (f := fun a j => mpGMWMultiSlot n (κ a) (w a) (.cross j)) fun j _ =>
      computable_ms_cross hκ hw (.const j)
  realize_ppt [mpGMWLinAnd]

/-- `mpGMWGateOpen` is polynomial-time. -/
@[scoped fun_prop] theorem computable_gateOpen {i : γ → Fin n} {op : γ → AuthGMWWireOp n}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hw : ComputableInPolyTime w encIn encNat)
    (hop : ComputableInPolyTime op encIn (encAuthGMWWireOp n)) :
    ComputableInPolyTime (fun a => mpGMWGateOpen (κ a) (i a) (w a) (op a))
      encIn (encSilentOption (encProd (encList encNat) encBool)) := by
  have helim := authGMWWireOp_cases_poly n (eg := encIn)
    (ed := encSilentOption (encProd (encList encNat) encBool))
    (fI := fun _ _ => none)
    (fC := fun a b =>
      some ([mpGMWMultiSlot n (κ a) (w a) .share], if (i a).val = 0 then b else false))
    (fN := fun a w₁ =>
      some ([mpGMWMultiSlot n (κ a) (w a) .share, mpGMWMultiSlot n (κ a) w₁ .share],
        decide ((i a).val = 0)))
    (fX := fun a q =>
      some ([mpGMWMultiSlot n (κ a) (w a) .share, mpGMWMultiSlot n (κ a) q.1 .share,
        mpGMWMultiSlot n (κ a) q.2 .share], false))
    (fA := fun _ _ => none)
    (.const none) (by realize_ppt) (by realize_ppt) (by realize_ppt) (.const none)
  exact (helim.comp (ComputableInPolyTime.id'.prod hop)).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    rcases op a with _ | (_ | _ | _ | _) <;> rfl

end Slots

/-! ### Subroutine reply extractors -/

section SubIO

variable {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}

/-- `authGMWExtractMulShare` is polynomial-time. -/
@[scoped fun_prop] theorem computable_extractMulShare {res : γ → Option HComMulOutput}
    (hres : ComputableInPolyTime res encIn (encSilentOption encHComMulOutput)) :
    ComputableInPolyTime (fun a => authGMWExtractMulShare (res a))
      encIn (encSilentOption encBool) := by
  have helim := encHComMulOutput_elim_polyTime (encP := encIn)
    (encE := encSilentOption encBool)
    (g0 := fun _ => none) (g1 := fun _ => none) (g2 := fun _ => none)
    (g3 := fun p : γ × (ℕ × Bool) => some p.2.2) (g4 := fun _ => none)
    (.const none) (.const none) (.const none) (by realize_ppt) (.const none)
  exact (optElim_none hres helim).of_enc_eq fun a => by
    rcases res a with _ | (_ | _ | _ | _ | _) <;> rfl

/-- `authGMWExtractPairOpened` is polynomial-time. -/
@[scoped fun_prop] theorem computable_extractPairOpened {ids : γ → List ℕ}
    {res : γ → Option HComMulOutput}
    (hids : ComputableInPolyTime ids encIn (encList encNat))
    (hres : ComputableInPolyTime res encIn (encSilentOption encHComMulOutput)) :
    ComputableInPolyTime (fun a => authGMWExtractPairOpened (ids a) (res a))
      encIn (encSilentOption encBool) := by
  have helim := encHComMulOutput_elim_polyTime (encP := encIn)
    (encE := encSilentOption encBool)
    (g0 := fun _ => none)
    (g1 := fun p : γ × (List ℕ × Bool) => if p.2.1 = ids p.1 then some p.2.2 else none)
    (g2 := fun _ => none) (g3 := fun _ => none) (g4 := fun _ => none)
    (.const none) (by realize_ppt) (.const none) (.const none) (.const none)
  exact (optElim_none hres helim).of_enc_eq fun a => by
    rcases res a with _ | (_ | _ | _ | _ | _) <;> rfl

/-- `authGMWExtractMultiOpened` is polynomial-time. -/
@[scoped fun_prop] theorem computable_extractMultiOpened {s : γ → Fin n} {ids : γ → List ℕ}
    {res : γ → Option (MultiHComOutput n)}
    (hs : ComputableInPolyTime s encIn (encFinEnum (Fin n)))
    (hids : ComputableInPolyTime ids encIn (encList encNat))
    (hres : ComputableInPolyTime res encIn (encSilentOption (encMultiHComOutput n))) :
    ComputableInPolyTime (fun a => authGMWExtractMultiOpened (s a) (ids a) (res a))
      encIn (encSilentOption encBool) := by
  have h12 := ComputableInPolyTime.sumElimSnd
    (eg := encIn)
    (ea := encProd (encFinEnum (Fin n)) (encProd (encList encNat) encBool))
    (eb := encUnit) (ed := encSilentOption encBool)
    (left := fun a (y : Fin n × List ℕ × Bool) =>
      if y.1 = s a && y.2.1 = ids a then some y.2.2 else none)
    (right := fun _ _ => none) (by realize_ppt) (.const none)
  have h012 := ComputableInPolyTime.sumElimSnd
    (eg := encIn) (ea := encProd (encFinEnum (Fin n)) encNat)
    (ed := encSilentOption encBool)
    (left := fun _ _ => none)
    (right := fun a y => Sum.elim
      (fun z : Fin n × List ℕ × Bool => if z.1 = s a && z.2.1 = ids a then some z.2.2 else none)
      (fun _ => none) y)
    (.const none) h12
  have hto : ComputableInPolyTime (fun p : γ × MultiHComOutput n =>
      (p.1, multiHComOutputEquiv n p.2))
      (encProd encIn (encMultiHComOutput n)) (encProd encIn (encMultiHComOutputPayload n)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (optElim_none hres (h012.comp hto)).of_enc_eq
    fun a => by rcases res a with _ | (_ | _ | _) <;> rfl

end SubIO

/-! ### Polynomial-time party-port transition -/

private structure PartyStepCtx (n : ℕ) : Type where
  capVal : ℕ
  party : Fin n
  state : PartyState n

private enc_structure encPartyStepCtx (n : ℕ) : PartyStepCtx n where
  capVal : encNat,
  party : (encFinEnum (Fin n)),
  state : (encPartyState n)

/-- `PartyState.stepInput` is computable in polynomial time over `authGMWPartyPort n` for every
fixed `n ≥ 1`. -/
theorem computable_partyStepInput (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : (ℕ × PartyState n) × (Fin n × AuthGMWInput n) =>
        p.1.2.stepInput p.1.1 p.2.1 p.2.2)
      (encProd (encProd encNat (encPartyState n)) (authGMWPartyPort n).query)
      (encProd (authGMWPartyPort n).reply (encPartyState n)) := by
  let K := encSilentOption (encSum encUnit (encSilentOption encBool))
  have hstep := authGMWInput_elim_poly n (eg := encPartyStepCtx n)
    (ed := encProd K (encPartyState n))
    (fun t x =>
      if decide (x.1 < t.capVal) && (t.state.wireCmdAt t.capVal x.1).isNone then
        (none, { t.state with wire := { t.state.wire with
          wireCmd := (x.1, .input x.2.1) :: t.state.wire.wireCmd
          inputVal := if t.party = x.2.1 then (x.1, x.2.2) :: t.state.wire.inputVal
            else t.state.wire.inputVal } })
      else (none, t.state))
    (fun t x =>
      if decide (x.1 < t.capVal) && x.2.inBounds t.capVal &&
          (t.state.wireCmdAt t.capVal x.1).isNone then
        (none, { t.state with wire := { t.state.wire with
          wireCmd := (x.1, .gate x.2) :: t.state.wire.wireCmd } })
      else (none, t.state))
    (fun t x =>
      if decide (x.1 < t.capVal) then
        (none, { t.state with openSt := { t.state.openSt with
          openVote := (x.1, x.2) :: t.state.openSt.openVote } })
      else (none, t.state))
    (fun t w =>
      if decide (w < t.capVal) && t.state.wire.ready.contains w then (some (.inr none), t.state)
      else if t.state.openSt.aborted then (some (.inl ()), t.state)
      else (none, t.state))
    (fun t w =>
      if decide (w < t.capVal) && (t.state.openSt.opened.lookup w).isSome then
        (some (.inr (some ((t.state.openSt.opened.lookup w).getD false))), t.state)
      else if t.state.openSt.aborted then (some (.inl ()), t.state)
      else (none, t.state))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hprep : ComputableInPolyTime
      (fun p : (ℕ × PartyState n) × (Fin n × AuthGMWInput n) =>
        ((⟨p.1.1, p.2.1, p.1.2⟩ : PartyStepCtx n), p.2.2))
      (encProd (encProd encNat (encPartyState n))
        (encProd (encFinEnum (Fin n)) (authGMWInputPort n).query))
      (encProd (encPartyStepCtx n) (authGMWInputPort n).query) := by realize_ppt
  have hmap := ((computable_authGMWOutKeyToOutput n).comp (.fst K (encPartyState n))).prod
    (.snd _ _)
  refine (hmap.comp (hstep.comp hprep)).of_enc_eq fun ⟨⟨c, p⟩, ⟨i, x⟩⟩ => congrArg _ ?_
  cases x with
  | commitInput _ _ _ | gate _ _ | openTo _ _ | queryWire _ =>
    dsimp only [Function.comp_def, PartyState.stepInput, authGMWOutKeyToOutput]
    split_ifs <;> rfl
  | queryOpen w =>
    dsimp only [Function.comp_def, PartyState.stepInput, authGMWOutKeyToOutput]
    cases p.openSt.opened.lookup w <;> simp only [Option.isSome_none, Option.isSome_some,
      Option.getD_some, Option.map_some, Bool.and_false, Bool.and_true, Bool.false_eq_true,
      ↓reduceIte] <;> split_ifs <;> rfl

/-! ### Checked boundary and codec witnesses -/

/- Round-trip decoding of `HybridState 1` (`pairCount 1 = 0`) and `HybridState 3` with populated
`PubState.openReady` and `WireState` fields, plus dynamic `cap = id` and constant `cap = 0`
closure checks. -/
private example :
    let st3 : HybridState 3 :=
      { party := fun i =>
          if i = 0 then { wire := { wireCmd := [(0, .input 0)], share := [(0, true)] } } else {}
        pub := { openReady := [(0, 1, 2), (2, 1, 2)] } }
    (hybridStateDecoder 1).decode (encHybridState 1 {}) = {} ∧
      (hybridStateDecoder 3).decode (encHybridState 3 st3) = st3 ∧
      ComputableInPolyTime (authGMWMultiCap 3 id) encUnary encNat ∧
      ComputableInPolyTime (authGMWPairCap fun _ => 0) encUnary encNat ∧
      ComputableInPolyTime (fun p : (ℕ × PartyState 1) × (Fin 1 × AuthGMWInput 1) =>
        p.1.2.stepInput p.1.1 p.2.1 p.2.2)
        (encProd (encProd encNat (encPartyState 1)) (authGMWPartyPort 1).query)
        (encProd (authGMWPartyPort 1).reply (encPartyState 1)) :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    computable_authGMWMultiCap 3 ComputableInPolyTime.unary_to_binary,
    computable_authGMWPairCap (.const 0),
    computable_partyStepInput 1⟩

end Cslib.Crypto.Protocols.UC.AuthGMWWordState

end
