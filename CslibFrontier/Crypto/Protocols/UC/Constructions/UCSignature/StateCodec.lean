/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature.Routed
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Ports
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared binary state codec, polytime transitions, and length bounds for `fsig`

This module presents the full state `SigState` of the ideal signature functionality `fsig`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`) as a binary word with a total
decoder (`encSigState`, `sigStateDecoder`), proves polynomial-time computability of `fsig`'s
ledger predicates (`SigState.acceptsSig`, `SigState.verdict`) and transitions (`fsigOnInput`,
`fsigOnBackdoor`), and bounds the state-word growth and reply lengths of every transition.

Shared between simulators and constructions that embed a copy of `fsig` inside their state in the
uniform strict-PPT word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#5293, #8377),
starting with `CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Codec.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Growth.lean`, and follow-up
authenticated-channel constructions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encSigState`, `Cslib.Crypto.Protocols.UC.sigStateDecoder`: framed
  tuple encoding and exposed total decoder of `SigState`.
* `Cslib.Crypto.Protocols.UC.sigPendingTriple`: totalized pending verification triple of a
  `SigState` (defaulting to `([], [], [])`).
* `Cslib.Crypto.Protocols.UC.sigInputWordSize`: total bit length of the words carried by a
  `SigInput`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encSigState`: exact encoded length of a `SigState` by field.
* `Cslib.Crypto.Protocols.UC.computable_sigState_acceptsSig`,
  `Cslib.Crypto.Protocols.UC.computable_sigState_verdict`,
  `Cslib.Crypto.Protocols.UC.computable_sigPendingTriple`: ledger acceptance, verdict, and pending
  verification extraction rules are computable in polynomial time on `encSigState`.
* `Cslib.Crypto.Protocols.UC.computable_fsigOnInput`,
  `Cslib.Crypto.Protocols.UC.computable_fsigOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.computable_sigRoutedNetWith`: the party, backdoor, and statically
  routed network transitions of `fsig` are computable in polynomial time on `encSigState`.
* `Cslib.Crypto.Protocols.UC.sigInputWordSize_le_query`,
  `Cslib.Crypto.Protocols.UC.length_encSigState_fsigOnInput_le`,
  `Cslib.Crypto.Protocols.UC.length_reply_fsigOnInput_le`,
  `Cslib.Crypto.Protocols.UC.length_encSigState_fsigOnBackdoor_le`,
  `Cslib.Crypto.Protocols.UC.length_reply_fsigOnBackdoor_le`,
  `Cslib.Crypto.Protocols.UC.length_sigIdealNetPort_sigRoutedNet_le`: state-word growth and
  reply-length bounds for both transitions and the routed network interface.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision (Cryptology ePrint Archive, Paper 2003/239), Section 2.2: the signature
  functionality.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model of this library is a construction of its own.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### State encoding and total decoder -/

/-- Framed tuple encoding of `SigState` in declaration order: the framed slots (`encSigSlots`),
then the signer-corruption flag, registered verification key, signed pairs, and verification
table. A pending request is framed at least as deeply as a ledger entry, so answering a pending
request moves it into the ledger with only constant additive growth. -/
dec_structure encSigState sigStateDecoder : SigState where
  toSigSlots : sigSlotsDecoder,
  signerCorrupt : Decoder.bool,
  vk : (Decoder.option Decoder.bits),
  signedPairs : (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)),
  verifyTable : (Decoder.list (Decoder.pair Decoder.bool
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))))

/-- Exact bit length of an encoded `SigState` by field. Pending signing requests, released
signatures, and pending verification requests appear behind two frames (`4×`), verdicts, the key,
and signed pairs behind one (`2×`), and the verification table in the unframed tail (`1×`). -/
theorem length_encSigState (s : SigState) :
    (encSigState s).length =
      4 * (encSilentOption encBits s.pendingSign).length +
        4 * (encSilentOption encBits s.sigOut).length +
        4 * (encSilentOption encSigVerifyTriple s.pendingVerify).length +
        2 * (encSilentOption encBool s.verifyOut).length +
        2 * (encSilentOption encBits s.vk).length +
        2 * (encList (encProd encBits encBits) s.signedPairs).length +
        (encList (encProd encBool encSigVerifyTriple) s.verifyTable).length + 18 := by
  enc_len [encSigState_apply, encSigStateFields, encSigSlots_apply, encSigSlotsFields,
    encSigVerifyTriple]

/-! ### Ledger lookups and rules in polynomial time -/

section Computability

variable {α : Type} {encIn : α ↪ List Bool}

private theorem lookupVerify_eq (tbl : List (Bool × List Bool × List Bool × List Bool))
    (pk msg sig : List Bool) :
    lookupVerify tbl pk msg sig =
      (tbl.find? fun e => e.2.1 == pk && e.2.2.1 == msg && e.2.2.2 == sig).map Prod.fst := by
  induction tbl with
  | nil => rfl
  | cons e tbl ih =>
    obtain ⟨ok, pk₀, msg₀, sig₀⟩ := e
    rw [lookupVerify]
    by_cases h : pk₀ = pk ∧ msg₀ = msg ∧ sig₀ = sig
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        List.find?_cons_of_pos (h := by simpa [and_assoc] using h)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ih,
        List.find?_cons_of_neg (h := by simpa [and_assoc] using h)]

@[local fun_prop]
private theorem computable_lookupVerify
    {tbl : α → List (Bool × List Bool × List Bool × List Bool)} {pk msg sig : α → List Bool}
    (ht : ComputableInPolyTime tbl encIn (encList (encProd encBool encSigVerifyTriple)))
    (hpk : ComputableInPolyTime pk encIn encBits) (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => lookupVerify (tbl a) (pk a) (msg a) (sig a)) encIn
      (encSilentOption encBool) := by
  have hfind := ComputableInPolyTime.findWith
    (test := fun x : (List Bool × List Bool × List Bool) ×
      (Bool × List Bool × List Bool × List Bool) =>
        x.2.2.1 == x.1.1 && x.2.2.2.1 == x.1.2.1 && x.2.2.2.2 == x.1.2.2)
    (encP := encSigVerifyTriple) (par := fun a => (pk a, msg a, sig a))
    (by realize_ppt) (by realize_ppt) ht
  exact (by realize_ppt : ComputableInPolyTime
    (fun a => ((tbl a).find? fun e =>
      e.2.1 == pk a && e.2.2.1 == msg a && e.2.2.2 == sig a).map Prod.fst)
    encIn (encSilentOption encBool)).of_enc_eq fun a => by rw [lookupVerify_eq]

@[local fun_prop]
private theorem computable_hasSignedMsg {pairs : α → List (List Bool × List Bool)}
    {msg : α → List Bool}
    (hp : ComputableInPolyTime pairs encIn (encList (encProd encBits encBits)))
    (hm : ComputableInPolyTime msg encIn encBits) :
    ComputableInPolyTime (fun a => hasSignedMsg (pairs a) (msg a)) encIn encBool :=
  ComputableInPolyTime.anyWith
    (test := fun x : List Bool × (List Bool × List Bool) => x.2.2 == x.1) (by fun_prop) hm hp

@[local fun_prop]
private theorem computable_hasSignedPair {pairs : α → List (List Bool × List Bool)}
    {msg sig : α → List Bool}
    (hp : ComputableInPolyTime pairs encIn (encList (encProd encBits encBits)))
    (hm : ComputableInPolyTime msg encIn encBits) (hs : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => hasSignedPair (pairs a) (msg a) (sig a)) encIn encBool :=
  ComputableInPolyTime.anyWith
    (test := fun x : (List Bool × List Bool) × (List Bool × List Bool) =>
      x.2.1 == x.1.2 && x.2.2 == x.1.1) (by fun_prop) (hm.prod hs) hp

@[local fun_prop]
private theorem computable_hasAcceptedPk
    {tbl : α → List (Bool × List Bool × List Bool × List Bool)} {pk : α → List Bool}
    (ht : ComputableInPolyTime tbl encIn (encList (encProd encBool encSigVerifyTriple)))
    (hpk : ComputableInPolyTime pk encIn encBits) :
    ComputableInPolyTime (fun a => hasAcceptedPk (tbl a) (pk a)) encIn encBool :=
  ComputableInPolyTime.anyWith
    (test := fun x : List Bool × (Bool × List Bool × List Bool × List Bool) =>
      x.2.1 && x.2.2.1 == x.1) (by fun_prop) hpk ht

private def acceptsSigB (s : SigState) (msg sig : List Bool) : Bool :=
  s.vk.isSome && (lookupVerify s.verifyTable (s.vk.getD []) msg sig).getD true

private theorem acceptsSig_eq (s : SigState) (msg sig : List Bool) :
    s.acceptsSig msg sig = acceptsSigB s msg sig := by
  unfold SigState.acceptsSig acceptsSigB
  cases s.vk with
  | none => rfl
  | some pk =>
    change (lookupVerify s.verifyTable pk msg sig != some false) =
      (lookupVerify s.verifyTable pk msg sig).getD true
    cases lookupVerify s.verifyTable pk msg sig with
    | none => rfl
    | some b => cases b <;> rfl

/-- `SigState.acceptsSig` is computable in polynomial time on `encSigState`. -/
@[fun_prop]
theorem computable_sigState_acceptsSig {s : α → SigState} {msg sig : α → List Bool}
    (hs : ComputableInPolyTime s encIn encSigState) (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => (s a).acceptsSig (msg a) (sig a)) encIn encBool :=
  (by realize_ppt [acceptsSigB] :
    ComputableInPolyTime (fun a => acceptsSigB (s a) (msg a) (sig a)) encIn encBool).of_enc_eq
    fun a => by rw [acceptsSig_eq]

private def keyIs (s : SigState) (pk : List Bool) : Bool := s.vk.isSome && s.vk.getD [] == pk

private def verdictB (s : SigState) (pk msg sig : List Bool) (ok : Bool) :
    Bool × List (Bool × List Bool × List Bool × List Bool) :=
  if keyIs s pk && hasSignedPair s.signedPairs msg sig then (true, s.verifyTable)
  else if keyIs s pk && !s.signerCorrupt && !hasSignedMsg s.signedPairs msg then
    (false, (false, pk, msg, sig) :: s.verifyTable)
  else if (lookupVerify s.verifyTable pk msg sig).isSome then
    ((lookupVerify s.verifyTable pk msg sig).getD false, s.verifyTable)
  else (ok, (ok, pk, msg, sig) :: s.verifyTable)

private theorem verdict_eq (s : SigState) (pk msg sig : List Bool) (ok : Bool) :
    s.verdict pk msg sig ok = verdictB s pk msg sig ok := by
  have hk : keyIs s pk = decide (s.vk = some pk) := by
    unfold keyIs
    cases s.vk with
    | none => simp
    | some v => simp [beq_eq_decide]
  unfold SigState.verdict verdictB
  rw [hk]
  cases hl : lookupVerify s.verifyTable pk msg sig <;>
    by_cases h1 : s.vk = some pk <;>
    by_cases h2 : hasSignedPair s.signedPairs msg sig = true <;>
    by_cases h3 : s.signerCorrupt = true <;>
    by_cases h4 : hasSignedMsg s.signedPairs msg = true <;>
    simp [h1, h2, h3, h4]

/-- `SigState.verdict` is computable in polynomial time on `encSigState`. -/
@[fun_prop]
theorem computable_sigState_verdict {s : α → SigState} {pk msg sig : α → List Bool}
    {ok : α → Bool} (hs : ComputableInPolyTime s encIn encSigState)
    (hpk : ComputableInPolyTime pk encIn encBits) (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) (hok : ComputableInPolyTime ok encIn encBool) :
    ComputableInPolyTime (fun a => (s a).verdict (pk a) (msg a) (sig a) (ok a)) encIn
      (encProd encBool (encList (encProd encBool encSigVerifyTriple))) :=
  ComputableInPolyTime.of_enc_eq (f := fun a => verdictB (s a) (pk a) (msg a) (sig a) (ok a))
    (by realize_ppt [verdictB, keyIs]) fun a => by rw [verdict_eq]

/-! ### Transitions of `fsig` in polynomial time -/

private theorem computable_fsigOnInput_fixed (i : Fin 2) :
    ComputableInPolyTime (fun p : SigInput × SigState => fsigOnInput i p.1 p.2)
      (encProd sigIOPort.query encSigState)
      (encProd (encSilentOption sigIOPort.reply) encSigState) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have _ := computable_sigSlots_onSigner
    simp only [fsigOnInput, SigSlots.onInput, Fin.isValue, ↓reduceIte]
    realize_ppt
  · have _ := computable_sigSlots_onVerifier
    simp only [fsigOnInput, SigSlots.onInput, Fin.isValue, one_ne_zero, ↓reduceIte]
    realize_ppt

/-- The party-port transition `fsigOnInput` is computable in polynomial time on `encSigState`. -/
theorem computable_fsigOnInput :
    ComputableInPolyTime (fun p : (Fin 2 × SigInput) × SigState => fsigOnInput p.1.1 p.1.2 p.2)
      (encProd sigPartyPort.query encSigState) (encProd sigPartyPort.reply encSigState) :=
  ComputableInPolyTime.finite_cases (tagEncoding := encFinEnum (Fin 2))
    (tag := fun p : (Fin 2 × SigInput) × SigState => p.1.1)
    (branch := fun i p => fsigOnInput i p.1.2 p.2)
    (by realize_ppt [sigPartyPort, WordPort.party])
    fun i => (computable_fsigOnInput_fixed i).comp
      (g := fun p : (Fin 2 × SigInput) × SigState => (p.1.2, p.2))
      (by realize_ppt [sigPartyPort, WordPort.party])

private def stepDeliverSign (s : SigState) (sig : List Bool) : SigState :=
  if s.pendingSign.isSome && s.acceptsSig (s.pendingSign.getD []) sig then
    { s with pendingSign := none, sigOut := some sig,
             signedPairs := (sig, s.pendingSign.getD []) :: s.signedPairs }
  else s

private theorem fsigOnBackdoor_deliverSign_step (sig : List Bool) (s : SigState) :
    fsigOnBackdoor (.deliverSign sig) s = (.ack, stepDeliverSign s sig) := by
  cases h : s.pendingSign <;> simp [fsigOnBackdoor, stepDeliverSign, h]

/-- Totalized extraction of the pending verification triple `(pk, msg, sig)` from `SigState`,
defaulting to `([], [], [])` when no verification request is pending. -/
@[expose] def sigPendingTriple (s : SigState) : List Bool × List Bool × List Bool :=
  s.pendingVerify.getD ([], [], [])

/-- Extracting `sigPendingTriple` from `SigState` is computable in polynomial time. -/
@[fun_prop]
theorem computable_sigPendingTriple {s : α → SigState}
    (hs : ComputableInPolyTime s encIn encSigState) :
    ComputableInPolyTime (fun a => sigPendingTriple (s a)) encIn encSigVerifyTriple := by
  realize_ppt [sigPendingTriple]

private def stepDeliverVerify (s : SigState) (ok : Bool) : SigState :=
  if s.pendingVerify.isSome then
    { s with
      pendingVerify := none
      verifyOut := some (s.verdict (sigPendingTriple s).1 (sigPendingTriple s).2.1
        (sigPendingTriple s).2.2 ok).1
      verifyTable := (s.verdict (sigPendingTriple s).1 (sigPendingTriple s).2.1
        (sigPendingTriple s).2.2 ok).2 }
  else s

private theorem fsigOnBackdoor_deliverVerify_step (ok : Bool) (s : SigState) :
    fsigOnBackdoor (.deliverVerify ok) s = (.ack, stepDeliverVerify s ok) := by
  cases h : s.pendingVerify with
  | none => simp [fsigOnBackdoor, stepDeliverVerify, h]
  | some t =>
    obtain ⟨pk, msg, sig⟩ := t
    simp [fsigOnBackdoor, stepDeliverVerify, sigPendingTriple, h]

/-- The backdoor transition `fsigOnBackdoor` is computable in polynomial time on `encSigState`. -/
theorem computable_fsigOnBackdoor :
    ComputableInPolyTime (fun p : SigBackQ × SigState => fsigOnBackdoor p.1 p.2)
      (encProd sigBackPort.query encSigState) (encProd sigBackPort.reply encSigState) := by
  have hswap : ComputableInPolyTime (fun p : SigState × SigBackQ => fsigOnBackdoor p.2 p.1)
      (encProd encSigState encSigBackQ) (encProd encSigBackR encSigState) := by
    refine (encSigBackQ_elim_polyTime
      (g0 := fun p : SigState × Unit => fsigOnBackdoor .pollKeyGen p.1)
      (g1 := fun p : SigState × List Bool => fsigOnBackdoor (.deliverKeyGen p.2) p.1)
      (g2 := fun p : SigState × Unit => fsigOnBackdoor .pollSign p.1)
      (g3 := fun p : SigState × List Bool => (.ack, stepDeliverSign p.1 p.2))
      (g4 := fun p : SigState × Unit => fsigOnBackdoor .pollVerify p.1)
      (g5 := fun p : SigState × Bool => (.ack, stepDeliverVerify p.1 p.2))
      (by realize_ppt [fsigOnBackdoor]) ?_
      (by realize_ppt [fsigOnBackdoor]) (by realize_ppt [stepDeliverSign])
      (by realize_ppt [fsigOnBackdoor]) (by realize_ppt [stepDeliverVerify])).of_enc_eq
      fun ⟨_, x⟩ => by
        cases x <;> simp [encSigBackQ_elim, encSigBackQ_toSum,
          fsigOnBackdoor_deliverSign_step, fsigOnBackdoor_deliverVerify_step]
    simp only [fsigOnBackdoor, SigState.acceptsKey, ← Option.not_isSome]
    realize_ppt
  exact hswap.comp (g := fun p : SigBackQ × SigState => (p.2, p.1))
    (by realize_ppt [sigBackPort, WordPort.ofDecoder])

end Computability

/-! ### Growth and reply-length bounds -/

/-- Total bit length of the payload words carried by a `SigInput`. -/
@[expose] def sigInputWordSize : SigInput → ℕ
  | .sign msg => msg.length
  | .verify pk msg sig => pk.length + msg.length + sig.length
  | _ => 0

/-- The payload-word size of a `SigInput` does not exceed its encoded query length. -/
theorem sigInputWordSize_le_query (x : SigInput) :
    sigInputWordSize x ≤ (sigIOPort.query x).length := by
  rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.le_add_right _ 3
  · exact Nat.zero_le _
  · have h : (sigIOPort.query (SigInput.verify pk msg sig)).length =
        (encSigVerifyTriple (pk, msg, sig)).length + 5 := rfl
    enc_len [h, encSigVerifyTriple, sigInputWordSize]
  · exact Nat.zero_le _

/-- A party input lengthens `encSigState` by at most `8 * sigInputWordSize x + 12`. -/
theorem length_encSigState_fsigOnInput_le (i : Fin 2) (x : SigInput) (e : SigState) :
    (encSigState (fsigOnInput i x e).2).length ≤
      (encSigState e).length + 8 * sigInputWordSize x + 12 := by
  rw [length_encSigState, length_encSigState]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [fsigOnInput_zero, SigSlots.onSigner, sigInputWordSize] <;>
      (try split_ifs) <;>
      first | enc_len | omega
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [fsigOnInput_one, SigSlots.onVerifier, sigInputWordSize] <;>
      (try split_ifs) <;>
      enc_len [encSigVerifyTriple]

/-- The encoded reply of `fsigOnInput` is no longer than `encSigState e`. -/
theorem length_reply_fsigOnInput_le (i : Fin 2) (x : SigInput) (e : SigState) :
    (sigPartyPort.reply (fsigOnInput i x e).1).length ≤ (encSigState e).length := by
  have hkey : ∀ pk : List Bool, (sigIOPort.reply (.key pk)).length = pk.length + 1 := fun _ => rfl
  have hsig : ∀ s : List Bool, (sigIOPort.reply (.signature s)).length = s.length + 2 :=
    fun _ => rfl
  have hver : ∀ b : Bool, (sigIOPort.reply (.verified b)).length = (encBool b).length + 2 :=
    fun _ => rfl
  change (encSilentOption sigIOPort.reply (fsigOnInput i x e).1).length ≤ _
  rw [length_encSigState]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [fsigOnInput_zero, SigSlots.onSigner] <;>
      cases e.vk <;> cases e.sigOut <;>
      enc_len [Option.map_some, Option.map_none, hkey, hsig]
  · rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
      simp only [fsigOnInput_one, SigSlots.onVerifier] <;>
      cases e.verifyOut <;>
      enc_len [Option.map_some, Option.map_none, hver]

private theorem length_verdict_table_le (e : SigState) (pk msg sig : List Bool) (ok : Bool) :
    (encList (encProd encBool encSigVerifyTriple) (e.verdict pk msg sig ok).2).length ≤
      (encList (encProd encBool encSigVerifyTriple) e.verifyTable).length +
        4 * pk.length + 4 * msg.length + 2 * sig.length + 11 := by
  cases hl : lookupVerify e.verifyTable pk msg sig <;>
    simp only [SigState.verdict, hl] <;> split_ifs <;>
    enc_len [encSigVerifyTriple]

/-- A backdoor query lengthens `encSigState` by at most `12 * (sigBackPort.query b).length + 12`. -/
theorem length_encSigState_fsigOnBackdoor_le (b : SigBackQ) (e : SigState) :
    (encSigState (fsigOnBackdoor b e).2).length ≤
      (encSigState e).length + 12 * (sigBackPort.query b).length + 12 := by
  rcases b with _ | pk | _ | sig | _ | ok
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · have hq : pk.length ≤ (sigBackPort.query (.deliverKeyGen pk)).length := Nat.le_add_right _ 2
    rw [length_encSigState, length_encSigState]
    simp only [fsigOnBackdoor]
    split_ifs <;> first | enc_len | omega
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · have hq : sig.length ≤ (sigBackPort.query (.deliverSign sig)).length := Nat.le_add_right _ 4
    cases hp : e.pendingSign with
    | none =>
      have h : (fsigOnBackdoor (.deliverSign sig) e).2 = e := by simp only [fsigOnBackdoor, hp]
      rw [h]; omega
    | some msg =>
      rw [length_encSigState, length_encSigState]
      simp only [fsigOnBackdoor, hp]
      split_ifs <;> enc_len [hp]
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · cases hp : e.pendingVerify with
    | none =>
      have h : (fsigOnBackdoor (.deliverVerify ok) e).2 = e := by simp only [fsigOnBackdoor, hp]
      rw [h]; omega
    | some t =>
      obtain ⟨pk, msg, sig⟩ := t
      have hv := length_verdict_table_le e pk msg sig ok
      rw [length_encSigState, length_encSigState]
      enc_len [fsigOnBackdoor, hp]

/-- The encoded reply of `fsigOnBackdoor` is no longer than `encSigState e`. -/
theorem length_reply_fsigOnBackdoor_le (b : SigBackQ) (e : SigState) :
    (sigBackPort.reply (fsigOnBackdoor b e).1).length ≤ (encSigState e).length := by
  have hk : ∀ b : Bool, (sigBackPort.reply (.keyGenPending b)).length = (encBool b).length + 1 :=
    fun _ => rfl
  have hs : ∀ o : Option (List Bool),
      (sigBackPort.reply (.signPending o)).length = (encSilentOption encBits o).length + 2 :=
    fun _ => rfl
  have hv : ∀ o : Option (List Bool × List Bool × List Bool),
      (sigBackPort.reply (.verifyPending o)).length =
        (encSilentOption encSigVerifyTriple o).length + 3 :=
    fun _ => rfl
  have ha : (sigBackPort.reply .ack).length = 3 := rfl
  rw [length_encSigState]
  rcases b with _ | pk | _ | sig | _ | ok <;>
    enc_len [fsigOnBackdoor, hk, hs, hv, ha]

/-- Statically routed network activations of `fsig` (`sigRoutedNet`) are computable in polynomial
time in `(C, e)` and `q` under `encSigState` and `sigIdealNetPort`. -/
theorem computable_sigRoutedNetWith :
    ComputableInPolyTime
      (fun x : (Finset (Fin 2) × SigState) × RoutedNetQ 2 SigInput SigBackQ =>
        sigRoutedNet x.1.1 x.2 x.1.2)
      (encProd (encProd (encFinite (Finset (Fin 2))) encSigState) sigIdealNetPort.query)
      (encProd sigIdealNetPort.reply encSigState) := by
  have _ := computable_fsigOnInput
  have _ := computable_fsigOnBackdoor
  refine (by realize_ppt [sigIdealNetPort, WordPort.sum] :
      ComputableInPolyTime
        (fun x : (Finset (Fin 2) × SigState) × RoutedNetQ 2 SigInput SigBackQ =>
          x.2.elim
            (fun q => if q.1 ∈ x.1.1 then
              (Sum.inl (fsigOnInput q.1 q.2 x.1.2).1, (fsigOnInput q.1 q.2 x.1.2).2)
              else (Sum.inl none, x.1.2))
            (fun b => (Sum.inr (fsigOnBackdoor b x.1.2).1,
              (fsigOnBackdoor b x.1.2).2)))
        (encProd (encProd (encFinite (Finset (Fin 2))) encSigState) sigIdealNetPort.query)
        (encProd sigIdealNetPort.reply encSigState)).of_enc_eq fun ⟨⟨C, e⟩, q⟩ => by
    rcases q with ⟨i, inp⟩ | b
    · simp only [Sum.elim_inl, sigRoutedNet_inl]
    · simp only [Sum.elim_inr, sigRoutedNet_inr]

/-- Every statically routed network activation of `fsig` produces a `sigIdealNetPort` reply of
length at most `(encSigState e).length + 1` and lengthens `encSigState` by at most
`12 * (sigIdealNetPort.query q).length + 12`. -/
theorem length_sigIdealNetPort_sigRoutedNet_le (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SigInput SigBackQ) (e : SigState) :
    (sigIdealNetPort.reply (sigRoutedNet C q e).1).length ≤ (encSigState e).length + 1 ∧
      (encSigState (sigRoutedNet C q e).2).length ≤
        (encSigState e).length + 12 * (sigIdealNetPort.query q).length + 12 := by
  rcases q with ⟨i, x⟩ | b
  · have hq : (sigIOPort.query x).length ≤ (sigIdealNetPort.query (Sum.inl (i, x))).length := by
      enc_len [sigIdealNetPort, WordPort.sum, sigPartyPort, WordPort.party]
    have h1 := length_reply_fsigOnInput_le i x e
    have h2 := length_encSigState_fsigOnInput_le i x e
    have h3 := sigInputWordSize_le_query x
    have hrep : ∀ o : Option SigOutput,
        (sigIdealNetPort.reply (Sum.inl o)).length = (sigPartyPort.reply o).length + 1 :=
      fun _ => rfl
    rw [sigRoutedNet_inl]
    split_ifs <;> dsimp only
    · exact ⟨(hrep _).le.trans (Nat.succ_le_succ h1), by omega⟩
    · refine ⟨?_, by omega⟩
      enc_len [sigIdealNetPort, WordPort.sum, sigPartyPort, WordPort.party]
  · have h1 := length_reply_fsigOnBackdoor_le b e
    have h2 := length_encSigState_fsigOnBackdoor_le b e
    have hq : (sigBackPort.query b).length ≤ (sigIdealNetPort.query (Sum.inr b)).length :=
      Nat.le_succ _
    have hrep : (sigIdealNetPort.reply (Sum.inr (fsigOnBackdoor b e).1)).length =
        (sigBackPort.reply (fsigOnBackdoor b e).1).length + 1 := rfl
    rw [sigRoutedNet_inr]
    dsimp only
    exact ⟨hrep.le.trans (Nat.succ_le_succ h1), by omega⟩

end Cslib.Crypto.Protocols.UC
