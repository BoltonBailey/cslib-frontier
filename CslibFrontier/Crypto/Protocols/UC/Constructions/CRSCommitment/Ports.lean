/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Core
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.EncLen

/-!
# Certified word ports for the dual-mode DDH commitment in the CRS-hybrid model

This module defines total polynomial-time binary `WordPort` presentations of the network interfaces
of `crsCommitProtocol` (the dual-mode DDH bit commitment of
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Core.lean`, over `fcrs`) and of the
ideal commitment functionality `fcom`. It also provides the `enc_structure` encodings of the three
message records these interfaces carry, length bounds for encoded replies, and polynomial-time
certificates for the word-level dual-mode primitives, shared by the strict-PPT certificates of the
simulator `crsCommitSim` and of the fixed-CRS machine `fixedCRSMachine` (#8377, #5293).

## Model boundary

Every definition here is infrastructure for this library's static-corruption, pull-based, uniform
strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`); no equivalence with ITM UC
[Canetti2020] is claimed. The shared `fcom` ports (`fcomPartyPort`, `fcomBackPort`,
`fcomIdealNetPort`) come from `CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encCRSCommitMsg`,
  `Cslib.Crypto.Protocols.UC.encCRSOpenMsg`: `enc_structure` encodings of `CRSCommitMsg` and
  `CRSOpenMsg` (the exponent of an opening is in binary), with total decoders
  `Cslib.Crypto.Protocols.UC.crsCommitMsgDecoder` and
  `Cslib.Crypto.Protocols.UC.crsOpenMsgDecoder` (reusing `CRSTriple`, `encCRSTriple`,
  `crsTripleDecoder`, `length_encCRSTriple`, `length_clampCRS_le`, and
  `computableInPolyTime_clampCRS` from
  `CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS`).
* `Cslib.Crypto.Protocols.UC.crsCommitRawNetPort`, `Cslib.Crypto.Protocols.UC.crsCommitRealNetPort`:
  unrouted commitment-channel port and routed real network port of `crsCommitProtocol`, in the
  nested `WordPort.sum` layout of `Computational.outerNetPort`.
* `Cslib.Crypto.Protocols.UC.CRSCommitReplyFits`: size predicate on real network replies.

## Main results

* `Cslib.Crypto.Protocols.UC.length_crsCommitRealNetPort_reply_le`: length bound on encoded replies
  of `crsCommitRealNetPort`.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_crsCommitRawNetPort_query_elim`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_crsCommitRealNetPort_query_elim`: a case analysis
  on a request of the commitment channel, or of the routed real network port, is computable in
  polynomial time once its branches are.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_crsCommitNetR_commitMsg`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_crsCommitNetR_openMsg`: polynomial-time
  constructors for commitment-channel replies.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_dualModeCommit`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_dualModeVerify`,
  `Cslib.Crypto.Protocols.UC.computableInPolyTime_dualModeExtract`: the dual-mode primitives are
  computable in polynomial time on the word encodings.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the ideal
  functionalities for commitments and for a common reference string.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Encodings and total decoders of the message records -/

/-- Binary encoding of a `CRSCommitMsg` in declaration field order `(c₁, c₂)` via
`encProd encBits encBits`: the raw word `c₁` framed, followed by the raw word `c₂` unframed. -/
enc_structure encCRSCommitMsg : CRSCommitMsg where
  c₁ : encBits, c₂ : encBits

/-- Total polynomial-time decoder for `encCRSCommitMsg`. -/
@[expose] def crsCommitMsgDecoder : Decoder encCRSCommitMsg :=
  (Decoder.pair Decoder.bits Decoder.bits).map
    (fun p => { c₁ := p.1, c₂ := p.2 }) (fun c => (c.c₁, c.c₂)) (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of a `CRSOpenMsg` in declaration field order `(bit, rand)` via
`encProd encBool encNat`: the one-bit word `[bit]` framed, followed by the exponent `rand` unframed
in **binary** (`encNat`, least significant bit first; never unary). -/
enc_structure encCRSOpenMsg : CRSOpenMsg where
  bit : encBool, rand : encNat

/-- Total polynomial-time decoder for `encCRSOpenMsg`. -/
@[expose] def crsOpenMsgDecoder : Decoder encCRSOpenMsg :=
  (Decoder.pair Decoder.bool Decoder.nat).map
    (fun p => { bit := p.1, rand := p.2 }) (fun o => (o.bit, o.rand)) (fun _ => rfl) (fun _ => rfl)

/-! ### Certified binary word ports -/

/-- Certified unrouted commitment-channel word port of `crsCommitHybrid`. Requests are encoded by
`encSum encBool (encSum encCRSCommitMsg encCRSOpenMsg)`: `readCommit ↦ [false, false]`,
`readOpen ↦ [false, true]`, `deliverCommit c ↦ true :: false :: encCRSCommitMsg c` and
`deliverOpen o ↦ true :: true :: encCRSOpenMsg o`. Replies are encoded by
`encSilentOption (encSum (encSilentOption encCRSCommitMsg) (encSilentOption encCRSOpenMsg))`:
`ack ↦ []`, `commitMsg none ↦ [true, false]`,
`commitMsg (some c) ↦ true :: false :: true :: encCRSCommitMsg c`, `openMsg none ↦ [true, true]` and
`openMsg (some o) ↦ true :: true :: true :: encCRSOpenMsg o`. -/
@[expose] def crsCommitRawNetPort : WordPort CRSCommitNetQ CRSCommitNetR :=
  let eqQ : CRSCommitNetQ ≃ Bool ⊕ (CRSCommitMsg ⊕ CRSOpenMsg) := {
    toFun := fun
      | .readCommit => .inl false
      | .readOpen => .inl true
      | .deliverCommit c => .inr (.inl c)
      | .deliverOpen o => .inr (.inr o)
    invFun := fun
      | .inl false => .readCommit
      | .inl true => .readOpen
      | .inr (.inl c) => .deliverCommit c
      | .inr (.inr o) => .deliverOpen o
    left_inv := by rintro (_ | _ | _ | _) <;> rfl
    right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl
  }
  let eqR : CRSCommitNetR ≃ Option (Option CRSCommitMsg ⊕ Option CRSOpenMsg) := {
    toFun := fun
      | .ack => none
      | .commitMsg c => some (.inl c)
      | .openMsg o => some (.inr o)
    invFun := fun
      | none => .ack
      | some (.inl c) => .commitMsg c
      | some (.inr o) => .openMsg o
    left_inv := by rintro (_ | _ | _) <;> rfl
    right_inv := by rintro (_ | (_ | _)) <;> rfl
  }
  { query := eqQ.toEmbedding.trans (encSum encBool (encSum encCRSCommitMsg encCRSOpenMsg))
    queryDecoder :=
      (Decoder.sum Decoder.bool (Decoder.sum crsCommitMsgDecoder crsOpenMsgDecoder)).mapEquiv eqQ
    reply := eqR.toEmbedding.trans
      (encSilentOption (encSum (encSilentOption encCRSCommitMsg) (encSilentOption encCRSOpenMsg)))
    replyDecoder :=
      (Decoder.option (Decoder.sum (Decoder.option crsCommitMsgDecoder)
        (Decoder.option crsOpenMsgDecoder))).mapEquiv eqR }

/-- Certified routed real network word port of
`crsCommitProtocol := compose (crsCommitHybrid F d) (fcrs 2 (crsSample F d)).toProtocol`, in the
nested `WordPort.sum` layout of `Computational.outerNetPort`. Successive tag bits select the route,
for requests and replies alike: `false :: _` the routed `fcom`-typed party port `fcomPartyPort`,
`true :: false :: _` the commitment channel `crsCommitRawNetPort`, `true :: true :: false :: _` the
routed party port of `fcrs` (request `(i, ())`: the framed unary party index; reply:
`encSilentOption encCRSTriple`), and `true :: true :: true :: _` the backdoor of `fcrs` (request
`()`: the empty word; reply: `encCRSTriple`). -/
@[expose] def crsCommitRealNetPort :
    WordPort (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR) :=
  WordPort.sum fcomPartyPort (WordPort.sum crsCommitRawNetPort
    (WordPort.sum (crsPartyPort 2 crsTripleDecoder) (crsBackPort crsTripleDecoder)))

/-! ### Port encoding equations -/

private theorem crsCommitRawNetPort_reply (r : CRSCommitNetR) :
    crsCommitRawNetPort.reply r =
      encSilentOption (encSum (encSilentOption encCRSCommitMsg) (encSilentOption encCRSOpenMsg))
        (match r with
          | .ack => none
          | .commitMsg c => some (.inl c)
          | .openMsg o => some (.inr o)) := by
  cases r <;> rfl

private theorem crsCommitRealNetPort_reply (r : RoutedNetR CommitmentOutput CRSCommitFullNetR) :
    crsCommitRealNetPort.reply r =
      encSum fcomPartyPort.reply (encSum crsCommitRawNetPort.reply
        (encSum (encSilentOption encCRSTriple) encCRSTriple)) r :=
  rfl

/-! ### Polynomial-time case analysis on requests and reply constructors -/

/-- A case analysis on a request of the commitment channel is computable in polynomial time on
`crsCommitRawNetPort.query` once its payload branches are. -/
theorem computableInPolyTime_crsCommitRawNetPort_query_elim {β : Type} {out : β ↪ List Bool}
    (onReadCommit onReadOpen : β) {onCommit : CRSCommitMsg → β} {onOpen : CRSOpenMsg → β}
    (hcommit : ComputableInPolyTime onCommit encCRSCommitMsg out)
    (hopen : ComputableInPolyTime onOpen encCRSOpenMsg out) :
    ComputableInPolyTime
      (fun q : CRSCommitNetQ => match q with
        | .readCommit => onReadCommit
        | .readOpen => onReadOpen
        | .deliverCommit c => onCommit c
        | .deliverOpen o => onOpen o)
      crsCommitRawNetPort.query out := by
  have hflag : ComputableInPolyTime
      (fun b : Bool => if b then onReadOpen else onReadCommit) encBool out :=
    ComputableInPolyTime.of_finite _
  refine ((ComputableInPolyTime.sumElim hflag
      (ComputableInPolyTime.sumElim hcommit hopen)).comp
    (ComputableInPolyTime.of_eq (f := fun q : CRSCommitNetQ => match q with
      | .readCommit => Sum.inl false
      | .readOpen => Sum.inl true
      | .deliverCommit c => Sum.inr (Sum.inl c)
      | .deliverOpen o => Sum.inr (Sum.inr o))
      (fun q => by cases q <;> rfl))).of_enc_eq fun q => by
    cases q <;> rfl

/-- A case analysis on a request of the routed real network port, by its four routes, is computable
in polynomial time on `crsCommitRealNetPort.query` once its four branches are: one on the routed
party port `fcomPartyPort`, one on the commitment channel `crsCommitRawNetPort`, one on the routed
party port of `fcrs` (the framed unary party index) and one on the backdoor of `fcrs` (the empty
word). -/
theorem computableInPolyTime_crsCommitRealNetPort_query_elim {β : Type} {out : β ↪ List Bool}
    {onParty : Fin 2 × CommitmentInput → β} {onRaw : CRSCommitNetQ → β}
    {onCrsParty : Fin 2 × Unit → β} {onCrsBack : Unit → β}
    (hparty : ComputableInPolyTime onParty fcomPartyPort.query out)
    (hraw : ComputableInPolyTime onRaw crsCommitRawNetPort.query out)
    (hcrsParty : ComputableInPolyTime onCrsParty (encProd (encFinEnum (Fin 2)) encUnit) out)
    (hcrsBack : ComputableInPolyTime onCrsBack encUnit out) :
    ComputableInPolyTime (Sum.elim onParty (Sum.elim onRaw (Sum.elim onCrsParty onCrsBack)))
      crsCommitRealNetPort.query out :=
  ComputableInPolyTime.sumElim hparty
    (ComputableInPolyTime.sumElim hraw (ComputableInPolyTime.sumElim hcrsParty hcrsBack))

/-- Wrapping a computed optional commitment as `PlainNetR.commitMsg` is computable in polynomial
time into `crsCommitRawNetPort.reply`. -/
@[fun_prop] theorem computableInPolyTime_crsCommitNetR_commitMsg {α : Type}
    {enc : α ↪ List Bool} {c : α → Option CRSCommitMsg}
    (hc : ComputableInPolyTime c enc (encSilentOption encCRSCommitMsg)) :
    ComputableInPolyTime (fun a => (PlainNetR.commitMsg (c a) : CRSCommitNetR)) enc
      crsCommitRawNetPort.reply :=
  ((ComputableInPolyTime.optionSome _).comp
    ((ComputableInPolyTime.sumInl _ (encSilentOption encCRSOpenMsg)).comp hc)).of_enc_eq
      fun _ => rfl

/-- Wrapping a computed optional opening as `PlainNetR.openMsg` is computable in polynomial time
into `crsCommitRawNetPort.reply`. -/
@[fun_prop] theorem computableInPolyTime_crsCommitNetR_openMsg {α : Type}
    {enc : α ↪ List Bool} {o : α → Option CRSOpenMsg}
    (ho : ComputableInPolyTime o enc (encSilentOption encCRSOpenMsg)) :
    ComputableInPolyTime (fun a => (PlainNetR.openMsg (o a) : CRSCommitNetR)) enc
      crsCommitRawNetPort.reply :=
  ((ComputableInPolyTime.optionSome _).comp
    ((ComputableInPolyTime.sumInr (encSilentOption encCRSCommitMsg) _).comp ho)).of_enc_eq
      fun _ => rfl

/-! ### Lengths of encoded records and replies -/

/-- The encoded length of a `CRSCommitMsg` in terms of its two words. -/
@[scoped grind =] theorem length_encCRSCommitMsg (c : CRSCommitMsg) :
    (encCRSCommitMsg c).length = 2 * c.c₁.length + c.c₂.length + 1 := by
  enc_len [encCRSCommitMsg_apply, encCRSCommitMsgFields]

/-- The encoded length of a `CRSOpenMsg`: three bits for the framed bit and the binary word of the
exponent. -/
@[scoped grind =] theorem length_encCRSOpenMsg (o : CRSOpenMsg) :
    (encCRSOpenMsg o).length = (encNat o.rand).length + 3 := by
  enc_len [encCRSOpenMsg_apply, encCRSOpenMsgFields]

/-- Size predicate on a reply of `crsCommitRealNetPort`: every group-element word that the reply
carries (in a commitment message or in a CRS triple) has at most `B` bits, and the binary word of
the exponent of an opening it carries has at most `L` bits. Party replies, acknowledgements and
empty replies carry neither and always fit. -/
@[expose] def CRSCommitReplyFits (B L : ℕ) :
    RoutedNetR CommitmentOutput CRSCommitFullNetR → Prop
  | .inr (.inl (.commitMsg (some c))) => c.c₁.length ≤ B ∧ c.c₂.length ≤ B
  | .inr (.inl (.openMsg (some o))) => (encNat o.rand).length ≤ L
  | .inr (.inr (.inl (some crs))) | .inr (.inr (.inr crs)) =>
    crs.h.length ≤ B ∧ crs.u.length ≤ B ∧ crs.v.length ≤ B
  | _ => True

/-- A reply of `crsCommitRealNetPort` that satisfies `CRSCommitReplyFits B L` is encoded in at most
`5 * B + L + 8` bits. -/
theorem length_crsCommitRealNetPort_reply_le {B L : ℕ}
    {r : RoutedNetR CommitmentOutput CRSCommitFullNetR} (h : CRSCommitReplyFits B L r) :
    (crsCommitRealNetPort.reply r).length ≤ 5 * B + L + 8 := by
  rcases r with r | ((_ | c) | (_ | o) | _) | (_ | crs) | crs
  · have := length_fcomPartyPort_reply_le r
    enc_len [crsCommitRealNetPort_reply]
  all_goals
    simp only [CRSCommitReplyFits] at h
    enc_len [crsCommitRealNetPort_reply, crsCommitRawNetPort_reply, length_encCRSTriple,
      length_encCRSCommitMsg, length_encCRSOpenMsg]

/-- Decoding an arbitrary word as a `CRSCommitMsg` and encoding the result again adds at most one
bit. -/
private theorem length_encCRSCommitMsg_decode_le (w : List Bool) :
    (encCRSCommitMsg (crsCommitMsgDecoder.decode w)).length ≤ w.length + 1 := by
  have h := length_undelimit_add_dropDelimited_le w
  simp only [length_encCRSCommitMsg, crsCommitMsgDecoder, Decoder.map, Decoder.pair, Decoder.bits,
    id_eq]
  omega

/-- Decoding an arbitrary request word `req` through `crsCommitRealNetPort` cannot yield a
`deliverCommit c` request whose encoded commitment is longer than `req`. -/
theorem length_deliverCommit_le_of_decode_crsCommitRealNetPort (req : List Bool)
    (c : CRSCommitMsg)
    (h : crsCommitRealNetPort.queryDecoder.decode req = .inr (.inl (.deliverCommit c))) :
    (encCRSCommitMsg c).length ≤ req.length := by
  rcases req with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, w⟩⟩⟩⟩ <;> cases h
  · exact (length_encCRSCommitMsg_decode_le _).trans (by decide)
  · refine (length_encCRSCommitMsg_decode_le _).trans ?_
    simp only [List.tail_cons, List.length_cons]
    omega

/-! ### Polynomial-time certificates for the dual-mode primitives -/

/-- `dualModeCommit` on a computed group description, CRS triple, bit and binary exponent is
computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dualModeCommit (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {crs : α → CRSTriple} {b : α → Bool} {r : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hb : ComputableInPolyTime b enc encBool) (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => dualModeCommit F (d a) (crs a) (b a) (r a)) enc
      encCRSCommitMsg := by
  have hrG := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hr
    (PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd)
  have hrH := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hr
    (encCRSTriple_h_polyTime hcrs)
  exact hb.ite'
    (encCRSCommitMsg_mk_polyTime
      (PrimeOrderGroupFamily.computableInPolyTime_add_comp hd hrG (encCRSTriple_u_polyTime hcrs))
      (PrimeOrderGroupFamily.computableInPolyTime_add_comp hd hrH (encCRSTriple_v_polyTime hcrs)))
    (encCRSCommitMsg_mk_polyTime hrG hrH)

/-- `dualModeVerify` on a computed group description, CRS triple, commitment and opening is
computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dualModeVerify (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {crs : α → CRSTriple} {c : α → CRSCommitMsg}
    {o : α → CRSOpenMsg} (hd : ComputableInPolyTime d enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hc : ComputableInPolyTime c enc encCRSCommitMsg)
    (ho : ComputableInPolyTime o enc encCRSOpenMsg) :
    ComputableInPolyTime (fun a => dualModeVerify F (d a) (crs a) (c a) (o a)) enc encBool := by
  have hrand := encCRSOpenMsg_rand_polyTime ho
  exact (hrand.binary_lt' (PrimeOrderGroupFamily.computableInPolyTime_order_comp hd)).bool_and'
    (hc.beq (computableInPolyTime_dualModeCommit F hd hcrs (encCRSOpenMsg_bit_polyTime ho) hrand))

/-- `dualModeExtract` on a computed group description, binary trapdoor exponent, extraction word
and commitment is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dualModeExtract (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {x : α → ℕ} {wDelta : α → List Bool}
    {c : α → CRSCommitMsg} (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat) (hw : ComputableInPolyTime wDelta enc encBits)
    (hc : ComputableInPolyTime c enc encCRSCommitMsg) :
    ComputableInPolyTime (fun a => dualModeExtract F (d a) (x a) (wDelta a) (c a)) enc
      (encSilentOption encBool) := by
  have hc₂ := encCRSCommitMsg_c₂_polyTime hc
  have hxC := PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hx
    (encCRSCommitMsg_c₁_polyTime hc)
  exact (hc₂.beq hxC).ite' (.const (some false))
    ((hc₂.beq (PrimeOrderGroupFamily.computableInPolyTime_add_comp hd hxC hw)).ite'
      (.const (some true)) (.const none))

/-! ### Shared real-network query eliminator -/

namespace CRSCommitmentInternal

/-- Seven-way case analysis on a request to the routed real network port of `crsCommitProtocol`:
a routed party request, commitment/opening read, commitment/opening delivery, a party CRS request,
and the CRS backdoor. -/
@[expose] def realNetQElim {β : Type} (party rdC rdO : β) (fc : CRSCommitMsg → β)
    (fo : CRSOpenMsg → β) (crsP : Fin 2 → β) (crsB : β) :
    RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → β :=
  Sum.elim (fun _ => party) (Sum.elim (fun q => match q with
    | .readCommit => rdC
    | .readOpen => rdO
    | .deliverCommit c => fc c
    | .deliverOpen o => fo o)
    (Sum.elim (fun p => crsP p.1) (fun _ => crsB)))

/-- `realNetQElim` is computable in polynomial time on `crsCommitRealNetPort.query` once its
commitment and opening delivery branches are. -/
theorem computableInPolyTime_realNetQElim {β : Type} {encOut : β ↪ List Bool}
    (party rdC rdO : β) {fc : CRSCommitMsg → β} {fo : CRSOpenMsg → β}
    (crsP : Fin 2 → β) (crsB : β)
    (hc : ComputableInPolyTime fc encCRSCommitMsg encOut)
    (ho : ComputableInPolyTime fo encCRSOpenMsg encOut) :
    ComputableInPolyTime (realNetQElim party rdC rdO fc fo crsP crsB)
      crsCommitRealNetPort.query encOut :=
  computableInPolyTime_crsCommitRealNetPort_query_elim (.const party)
    (computableInPolyTime_crsCommitRawNetPort_query_elim rdC rdO hc ho)
    (.of_finite fun p : Fin 2 × Unit => crsP p.1) (.const crsB)

end CRSCommitmentInternal

end Cslib.Crypto.Protocols.UC
