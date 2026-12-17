/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.StateCodec
import CslibFrontier.Tactic.RealizePPT

/-!
# The state of the joint-state signature simulator as a word

The simulator `jucSigSim m` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean`
runs one copy of the signature functionality `fsig` behind static-corruption routing, after
[CanettiRabin2003]. This module presents the state of that copy as a binary word by reusing the
shared `SigState` codec and transitions of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/StateCodec.lean`, and proves
polynomial-time computability of the joint-state routing and session-tag forwarding steps in the
word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (polynomial time as in [Canetti2020],
Section 3.2, measured on word interfaces: #5293). This is the deterministic half of the
certificate in
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Certificates.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucSigSimCodec`: the binary presentation of a state of `fsig`, with
  a total decoder.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_sigRoutedCall`,
  `Cslib.Crypto.Protocols.UC.computable_sigRoutedNet`: an input of a party and a network query to
  the routed copy of `fsig` are computed in polynomial time.
* `Cslib.Crypto.Protocols.UC.computable_jucForward`,
  `Cslib.Crypto.Protocols.UC.computable_jucSimKey`: so are the backdoor message that the simulator
  forwards and the key that it delivers.
* `Cslib.Crypto.Protocols.UC.jucSigSimCodec_enc`: `jucSigSimCodec.enc` matches the framed
  slots-and-ledger tuple encoding on every state.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### The state as a word -/

/-- Library construction (no cited definition): the state codec of the simulator `jucSigSim m`,
whose state is a state of `fsig` for every number `m` of sessions. Reuses `sigStateDecoder` from
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/StateCodec.lean`. -/
def jucSigSimCodec : WordCodec SigState := .ofDecoder sigStateDecoder

-- Total decoding matches the former framed slots-and-ledger tuple decoder on every word.
private example (w : List Bool) :
    let slots :=
      (Decoder.pair Decoder.bool (Decoder.pair (Decoder.option Decoder.bits)
        (Decoder.pair (Decoder.option Decoder.bits) (Decoder.pair
          (Decoder.option (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)))
          (Decoder.option Decoder.bool))))).decode (undelimit w)
    let ledger :=
      (Decoder.pair Decoder.bool (Decoder.pair (Decoder.option Decoder.bits)
        (Decoder.pair (Decoder.list (Decoder.pair Decoder.bits Decoder.bits))
          (Decoder.list (Decoder.pair Decoder.bool
            (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits))))))).decode
        (dropDelimited w)
    jucSigSimCodec.decode w =
      { keyGenPending := slots.1
        pendingSign := slots.2.1
        sigOut := slots.2.2.1
        pendingVerify := slots.2.2.2.1
        verifyOut := slots.2.2.2.2
        signerCorrupt := ledger.1
        vk := ledger.2.1
        signedPairs := ledger.2.2.1
        verifyTable := ledger.2.2.2 } :=
  rfl

/-- Library infrastructure (no cited result): `jucSigSimCodec.enc` agrees with the framed
slots-and-ledger tuple encoding on every state. -/
theorem jucSigSimCodec_enc (s : SigState) :
    jucSigSimCodec.enc s =
      encProd
        (encProd encBool (encProd (encSilentOption encBits) (encProd (encSilentOption encBits)
          (encProd (encSilentOption (encProd encBits (encProd encBits encBits)))
            (encSilentOption encBool)))))
        (encProd encBool (encProd (encSilentOption encBits)
          (encProd (encList (encProd encBits encBits))
            (encList (encProd encBool (encProd encBits (encProd encBits encBits)))))))
        ((s.keyGenPending, s.pendingSign, s.sigOut, s.pendingVerify, s.verifyOut),
          (s.signerCorrupt, s.vk, s.signedPairs, s.verifyTable)) := by
  rfl

/-! ### Session tags and backdoor queries -/

private def leadingOnes (w : List Bool) : ℕ := w.findIdx fun b => !b

private theorem leadingOnes_cons_true (w : List Bool) :
    leadingOnes (true :: w) = leadingOnes w + 1 := by
  simp [leadingOnes, List.findIdx_cons]

private theorem splitSessionTag_eq (w : List Bool) :
    splitSessionTag w =
      if leadingOnes w < w.length then some (leadingOnes w, w.drop (leadingOnes w + 1))
      else none := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [splitSessionTag, leadingOnes, List.findIdx_cons]
    | true =>
      rw [splitSessionTag, ih, leadingOnes_cons_true]
      by_cases h : leadingOnes w < w.length <;> simp [h]

/-- Session index decoded from a prefix-tagged message `w`, returning `none` if untagged. -/
def tagIndex (m : ℕ) [NeZero m] (w : List Bool) : Option (Fin m) :=
  if (w.any fun b => !b) && decide (leadingOnes w < m) then
    some ⟨leadingOnes w % m, Nat.mod_lt _ (NeZero.pos m)⟩
  else none

/-- Decoding only the session index of `untagSession` equals `tagIndex`. -/
theorem untagSession_map_fst (m : ℕ) [NeZero m] (w : List Bool) :
    (untagSession (m := m) w).map Prod.fst = tagIndex m w := by
  have hany : (w.any fun b => !b) = decide (leadingOnes w < w.length) := by
    rw [Bool.eq_iff_iff]
    simp [leadingOnes, List.findIdx_lt_length]
  unfold untagSession tagIndex
  rw [splitSessionTag_eq, hany]
  by_cases h1 : leadingOnes w < w.length
  · by_cases h2 : leadingOnes w < m
    · simp [h1, h2, Nat.mod_eq_of_lt h2]
    · simp [h1, h2]
  · simp [h1]

private theorem map_fst_eq_ite {β : Type} (m : ℕ) [NeZero m] (w : List Bool) (f : Fin m → β) :
    (untagSession (m := m) w).map (fun p => f p.1) =
      if (tagIndex m w).isSome then some (f ((tagIndex m w).getD 0)) else none := by
  rw [← untagSession_map_fst]
  cases untagSession (m := m) w <;> rfl

private theorem computable_leadingOnes : ComputableInPolyTime leadingOnes encBits encUnary :=
  ComputableInPolyTime.findIdxWithInput (xs := fun w : List Bool => w) (pred := fun _ b => !b)
    ComputableInPolyTime.bitsToList (by fun_prop)

/-- Polynomial-time computability of `tagIndex`. -/
@[local fun_prop]
theorem computable_tagIndex {α : Type} {encIn : α ↪ List Bool} (m : ℕ) [NeZero m]
    {w : α → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => tagIndex m (w a)) encIn
      (encSilentOption (encFinEnum (Fin m))) := by
  have _ := computable_leadingOnes
  have _ := ComputableInPolyTime.unary_finMod (NeZero.pos m) (encFinEnum (Fin m))
  realize_ppt [tagIndex]

@[local fun_prop]
private theorem computable_subBackdoor {α : Type} {encIn : α ↪ List Bool} {m : ℕ} [NeZero m]
    {j : α → Fin m} {b : α → SigBackQ}
    (hj : ComputableInPolyTime j encIn (encFinEnum (Fin m)))
    (hb : ComputableInPolyTime b encIn encSigBackQ) :
    ComputableInPolyTime (fun a => (⟨j a, b a⟩ : SubSessionBackdoor (Fin m) SigBackQ)) encIn
      (jucBackPort m).query :=
  (hj.prod hb).of_enc_eq fun _ => rfl

/-! ### The shared copy behind the routing, and the forwarded delivery -/

/-- Library infrastructure (no cited result): a call of party `i` to the shared copy of `fsig`
behind the routing for `C` is polynomial time in the state word and the input. -/
theorem computable_sigRoutedCall (C : Finset (Fin 2)) (i : Fin 2) :
    ComputableInPolyTime (fun p : SigState × SigInput => sigRoutedCall C i p.2 p.1)
      (encProd jucSigSimCodec.enc sigIOPort.query)
      (encProd (encSilentOption sigIOPort.reply) jucSigSimCodec.enc) := by
  change ComputableInPolyTime _ (encProd encSigState sigIOPort.query)
    (encProd (encSilentOption sigIOPort.reply) encSigState)
  have _ := computable_fsigOnInput
  by_cases h : i ∈ C <;> simp only [sigRoutedCall, h, ↓reduceIte] <;> realize_ppt

/-- Library infrastructure (no cited result): a network query to the shared copy of `fsig`
behind the routing for `C` is polynomial time in the state word and the query. -/
theorem computable_sigRoutedNet (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun p : SigState × RoutedNetQ 2 SigInput SigBackQ => sigRoutedNet C p.2 p.1)
      (encProd jucSigSimCodec.enc sigIdealNetPort.query)
      (encProd sigIdealNetPort.reply jucSigSimCodec.enc) := by
  change ComputableInPolyTime _ (encProd encSigState sigIdealNetPort.query)
    (encProd sigIdealNetPort.reply encSigState)
  exact computable_sigRoutedNetWith.comp
    (g := fun p : SigState × RoutedNetQ 2 SigInput SigBackQ => ((C, p.1), p.2))
    (by realize_ppt)

private def fwdSign (m : ℕ) [NeZero m] (e : SigState) (sig : List Bool) :
    Option (SubSessionBackdoor (Fin m) SigBackQ) :=
  if e.pendingSign.isSome && e.acceptsSig (e.pendingSign.getD []) sig &&
      (tagIndex m (e.pendingSign.getD [])).isSome then
    some ⟨(tagIndex m (e.pendingSign.getD [])).getD 0, .deliverSign sig⟩
  else none

private def fwdVerify (m : ℕ) [NeZero m] (e : SigState) (ok : Bool) :
    Option (SubSessionBackdoor (Fin m) SigBackQ) :=
  if e.pendingVerify.isSome && (tagIndex m (sigPendingTriple e).2.1).isSome then
    some ⟨(tagIndex m (sigPendingTriple e).2.1).getD 0,
      .deliverVerify (e.verdict (sigPendingTriple e).1 (sigPendingTriple e).2.1
        (sigPendingTriple e).2.2 ok).1⟩
  else none

private theorem jucForward_deliverSign (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (e : SigState)
    (sig : List Bool) :
    jucForward (m := m) C e (.inr (.deliverSign sig)) =
      if (0 : Fin 2) ∈ C then none else fwdSign m e sig := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp [jucForward, h0]
  · simp only [jucForward, h0, ↓reduceIte, fwdSign]
    cases e.pendingSign with
    | none => simp
    | some w =>
      by_cases ha : e.acceptsSig w sig = true
      · simp only [ha, ↓reduceIte, Option.isSome_some, Option.getD_some, Bool.true_and]
        exact map_fst_eq_ite m w fun j =>
          (⟨j, .deliverSign sig⟩ : SubSessionBackdoor (Fin m) SigBackQ)
      · simp [ha]

private theorem jucForward_deliverVerify (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (e : SigState)
    (ok : Bool) :
    jucForward (m := m) C e (.inr (.deliverVerify ok)) =
      if (1 : Fin 2) ∈ C then none else fwdVerify m e ok := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [jucForward, h1]
  · cases hp : e.pendingVerify with
    | none => simp [jucForward, h1, fwdVerify, hp]
    | some t =>
      obtain ⟨pk, w, sig⟩ := t
      simp only [jucForward, h1, ↓reduceIte, fwdVerify, sigPendingTriple, hp,
        Option.isSome_some, Option.getD_some, Bool.true_and]
      exact map_fst_eq_ite m w fun j =>
        (⟨j, .deliverVerify (e.verdict pk w sig ok).1⟩ : SubSessionBackdoor (Fin m) SigBackQ)

/-- Library infrastructure (no cited result): the delivery `jucForward` to the copy of a
session is polynomial time in the state word and the network query. Reading the session from
the tag of the pending message is a search for the first `false` bit. -/
theorem computable_jucForward (m : ℕ) [NeZero m] (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun p : SigState × RoutedNetQ 2 SigInput SigBackQ => jucForward (m := m) C p.1 p.2)
      (encProd jucSigSimCodec.enc sigIdealNetPort.query)
      (encSilentOption (jucBackPort m).query) := by
  change ComputableInPolyTime _ (encProd encSigState sigIdealNetPort.query) _
  have hsign : ComputableInPolyTime
      (fun p : SigState × List Bool => jucForward (m := m) C p.1 (.inr (.deliverSign p.2)))
      (encProd encSigState encBits) (encSilentOption (jucBackPort m).query) := by
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [jucForward_deliverSign, h0, ↓reduceIte]
      exact ComputableInPolyTime.const none
    · simp only [jucForward_deliverSign, h0, ↓reduceIte]
      realize_ppt [fwdSign]
  have hverify : ComputableInPolyTime
      (fun p : SigState × Bool => jucForward (m := m) C p.1 (.inr (.deliverVerify p.2)))
      (encProd encSigState encBool) (encSilentOption (jucBackPort m).query) := by
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [jucForward_deliverVerify, h1, ↓reduceIte]
      exact ComputableInPolyTime.const none
    · simp only [jucForward_deliverVerify, h1, ↓reduceIte]
      realize_ppt [fwdVerify]
  have hback : ComputableInPolyTime
      (fun p : SigState × SigBackQ => jucForward (m := m) C p.1 (.inr p.2))
      (encProd encSigState encSigBackQ) (encSilentOption (jucBackPort m).query) :=
    (encSigBackQ_elim_polyTime
      (g0 := fun p : SigState × Unit => jucForward (m := m) C p.1 (.inr .pollKeyGen))
      (g1 := fun p : SigState × List Bool => jucForward (m := m) C p.1 (.inr (.deliverKeyGen p.2)))
      (g2 := fun p : SigState × Unit => jucForward (m := m) C p.1 (.inr .pollSign))
      (g3 := fun p : SigState × List Bool => jucForward (m := m) C p.1 (.inr (.deliverSign p.2)))
      (g4 := fun p : SigState × Unit => jucForward (m := m) C p.1 (.inr .pollVerify))
      (g5 := fun p : SigState × Bool => jucForward (m := m) C p.1 (.inr (.deliverVerify p.2)))
      (ComputableInPolyTime.const none) (ComputableInPolyTime.const none)
      (ComputableInPolyTime.const none) hsign (ComputableInPolyTime.const none) hverify).of_enc_eq
      fun ⟨_, x⟩ => by cases x <;> rfl
  exact (ComputableInPolyTime.sumElimSnd
    (left := fun s (x : Fin 2 × SigInput) => jucForward (m := m) C s (.inl x))
    (right := fun s (b : SigBackQ) => jucForward (m := m) C s (.inr b))
    (ComputableInPolyTime.const none) hback).of_enc_eq
      fun p => by rcases p with ⟨s, _ | _⟩ <;> rfl

/-! ### The facts that the certificate of the simulator uses -/

/-- Library infrastructure (no cited result): decoding a state word under `jucSigSimCodec` is
polynomial time, on every word. -/
theorem computable_jucSigSimCodec_decode :
    ComputableInPolyTime jucSigSimCodec.decode encBits jucSigSimCodec.enc :=
  sigStateDecoder.computableInPolyTime

/-- Library infrastructure (no cited result): whether party `i` has an unanswered request in
the shared copy of `fsig` is polynomial time in the state word. -/
theorem computable_unanswered_isSome (i : Fin 2) :
    ComputableInPolyTime (fun e : SigState => (e.unanswered i).isSome) jucSigSimCodec.enc
      encBool := by
  have h0 : ComputableInPolyTime (fun e : SigState => e.pendingSign.isSome) encSigState
      encBool := by fun_prop
  have h1 : ComputableInPolyTime (fun e : SigState => e.pendingVerify.isSome) encSigState
      encBool := by fun_prop
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact h0.of_enc_eq fun e => by simp [SigSlots.unanswered]
  · exact h1.of_enc_eq fun e => by simp [SigSlots.unanswered]

/-- Library infrastructure (no cited result): the key that the simulator `jucSigSim m` delivers
to the copy of a session on `JucNetQ.key`, read from the shared copy of `fsig` after the request
for a key is registered, is polynomial time in the state word. -/
theorem computable_jucSimKey (C : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun e : SigState =>
        sigKeyOf (sigRoutedCall C 0 SigInput.pollKey (sigRoutedCall C 0 SigInput.keyGen e).2).1)
      jucSigSimCodec.enc (encSilentOption encBits) := by
  by_cases h : (0 : Fin 2) ∈ C
  · exact (ComputableInPolyTime.const (encIn := encSigState) (encOut := encSilentOption encBits)
      none).of_enc_eq fun e => by simp [sigRoutedCall, h, sigKeyOf]
  · have hvk : ComputableInPolyTime (fun e : SigState => e.vk) encSigState
        (encSilentOption encBits) := by
      fun_prop
    exact hvk.of_enc_eq fun e => by
      simp only [sigRoutedCall, h, ↓reduceIte, fsigOnInput_zero, SigSlots.onSigner]
      cases e.vk <;> rfl

end Cslib.Crypto.Protocols.UC
