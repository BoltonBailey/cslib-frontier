/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Codec
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.StateCodec
import CslibFrontier.Tactic.EncLen

/-!
# Length bounds for the joint-state signature simulator

Bounds on the lengths of the words that one activation of the simulator `jucSigSim m` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean` produces, under
the state presentation `jucSigSimCodec` and the ports of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Ports.lean`, reusing the
shared `fsig` transition bounds of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/StateCodec.lean`. A strict
polynomial-time certificate (`Cslib.Crypto.Protocols.UC.PPTCertificate`) asks that an activation
lengthen the state word by a polynomial of the parameter and of the request alone. The simulator
stores what it is sent, so each transition is bounded additively: by the request word for a
network query, and by the reply that a poll has read for a recorded request. The joint-state
construction is that of [CanettiRabin2003]; polynomial time follows [Canetti2020], Section 3.2,
measured on word interfaces (#5293).

## Main results

* `Cslib.Crypto.Protocols.UC.length_enc_sigRoutedCall_keyGen_le`,
  `Cslib.Crypto.Protocols.UC.length_enc_sigRoutedCall_tagInput_le`: key generation lengthens the
  state word by a constant, and a recorded request by a multiple of the reply that reported it
  and of the number of sessions.
* `Cslib.Crypto.Protocols.UC.length_sigRoutedNet_le`: a network query lengthens the state word by
  a multiple of the query word, and its reply is at most three bits longer than the state word.
* `Cslib.Crypto.Protocols.UC.length_reply_jucParty_le`: relaying the reply of a party adds at
  most one bit.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Lengths of replies and queries -/

private theorem length_jucSigSimCodec_eq (s : SigState) :
    (jucSigSimCodec.enc s).length = (encSigState s).length := by
  rw [jucSigSimCodec_enc]
  rfl

private theorem length_realReply_party (m : ℕ) [NeZero m] (o : Option SigOutput) :
    ((jucRealNetPort m).reply (Sum.inl o)).length =
      (encSilentOption sigIOPort.reply o).length + 1 :=
  rfl

private theorem length_realReply_net (m : ℕ) [NeZero m] (r : RoutedNetR SigOutput SigBackR) :
    ((jucRealNetPort m).reply (Sum.inr (Sum.inr r))).length =
      (sigIdealNetPort.reply r).length + 2 := rfl

private theorem length_realQuery_net (m : ℕ) [NeZero m] (q : RoutedNetQ 2 SigInput SigBackQ) :
    ((jucRealNetPort m).query (Sum.inr (Sum.inr q))).length =
      (sigIdealNetPort.query q).length + 2 := rfl

private theorem length_idealReply_party (o : Option SigOutput) :
    (sigIdealNetPort.reply (Sum.inl o)).length =
      (encSilentOption sigIOPort.reply o).length + 1 :=
  rfl

private theorem length_idealReply_back (b : SigBackR) :
    (sigIdealNetPort.reply (Sum.inr b)).length = (sigBackPort.reply b).length + 1 := rfl

private theorem length_back_signPending (o : Option (List Bool)) :
    (sigBackPort.reply (SigBackR.signPending o)).length =
      (encSilentOption encBits o).length + 2 :=
  rfl

private theorem length_back_verifyPending (o : Option (List Bool × List Bool × List Bool)) :
    (sigBackPort.reply (SigBackR.verifyPending o)).length =
      (encSilentOption encSigVerifyTriple o).length + 3 := rfl

private theorem sigInputWordSize_tagInput_le {m : ℕ} (j : Fin m) (x : SigInput) :
    sigInputWordSize (tagInput j x) ≤ sigInputWordSize x + m := by
  have hj := j.isLt
  rcases x with _ | _ | msg | _ | ⟨pk, msg, sig⟩ | _ <;>
    simp only [tagInput, sigInputWordSize, tagSession, List.length_append, List.length_replicate,
      List.length_cons] <;> omega

private theorem sigInputWordSize_reported_le (r : RoutedNetR SigOutput SigBackR) (x : SigInput)
    (hx : jucReported r = some x) : sigInputWordSize x ≤ (sigIdealNetPort.reply r).length := by
  rcases r with _ | (_ | (_ | msg) | (_ | ⟨pk, msg, sig⟩) | _)
  · simp [jucReported] at hx
  · simp [jucReported] at hx
  · simp [jucReported] at hx
  · obtain rfl : SigInput.sign msg = x := by simpa [jucReported] using hx
    enc_len [length_idealReply_back, length_back_signPending, sigInputWordSize]
  · simp [jucReported] at hx
  · obtain rfl : SigInput.verify pk msg sig = x := by simpa [jucReported] using hx
    enc_len [length_idealReply_back, length_back_verifyPending, encSigVerifyTriple,
      sigInputWordSize]
  · simp [jucReported] at hx

/-! ### Transitions of the shared copy -/

private theorem length_enc_sigRoutedCall_le (C : Finset (Fin 2)) (i : Fin 2) (x : SigInput)
    (e : SigState) :
    (jucSigSimCodec.enc (sigRoutedCall C i x e).2).length ≤
      (jucSigSimCodec.enc e).length + 8 * sigInputWordSize x + 12 := by
  unfold sigRoutedCall
  split_ifs
  · change (jucSigSimCodec.enc e).length ≤ _
    omega
  · rw [length_jucSigSimCodec_eq, length_jucSigSimCodec_eq]
    exact length_encSigState_fsigOnInput_le i x e

/-! ### The four activations of the simulator -/

/-- Library infrastructure (no cited result): the reply of `jucSigSim m` to an input of a
corrupted party is at most one bit longer than the reply of the multi-session functionality that
it passes on. -/
theorem length_reply_jucParty_le (m : ℕ) [NeZero m] (r : RoutedNetR SigOutput SigBackR) :
    ((jucRealNetPort m).reply (Sum.inl (Sum.elim id (fun _ => none) r))).length ≤
      (sigIdealNetPort.reply r).length + 1 := by
  rcases r with o | b
  · rw [length_realReply_party, length_idealReply_party]
    exact Nat.le_succ _
  · rw [length_realReply_party]
    change (encSilentOption sigIOPort.reply none).length + 1 ≤ _
    enc_len

/-- Library infrastructure (no cited result): registering the request for a key in the shared
copy of `fsig` lengthens the state word under `jucSigSimCodec` by at most twelve bits. -/
theorem length_enc_sigRoutedCall_keyGen_le (C : Finset (Fin 2)) (e : SigState) :
    (jucSigSimCodec.enc (sigRoutedCall C 0 SigInput.keyGen e).2).length ≤
      (jucSigSimCodec.enc e).length + 12 := by
  have h := length_enc_sigRoutedCall_le C 0 SigInput.keyGen e
  have h0 : sigInputWordSize SigInput.keyGen = 0 := rfl
  omega

/-- Library infrastructure (no cited result): passing on to the shared copy of `fsig` the request
`x` that a poll of the copy of session `j` reported in the reply `r`, tagged by the session,
lengthens the state word under `jucSigSimCodec` by at most eight times the reply word and the
number of sessions. -/
theorem length_enc_sigRoutedCall_tagInput_le {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    (e : SigState) (r : RoutedNetR SigOutput SigBackR) (x : SigInput)
    (hx : jucReported r = some x) :
    (jucSigSimCodec.enc (sigRoutedCall C i (tagInput j x) e).2).length ≤
      (jucSigSimCodec.enc e).length + 8 * (sigIdealNetPort.reply r).length + 8 * m + 12 := by
  have h1 := length_enc_sigRoutedCall_le C i (tagInput j x) e
  have h2 := sigInputWordSize_tagInput_le j x
  have h3 := sigInputWordSize_reported_le r x hx
  omega

/-- Library infrastructure (no cited result): a network query to the shared copy of `fsig`
lengthens the state word under `jucSigSimCodec` by at most twelve times the query word and twelve
bits, and its reply on the network port of `jucSigProtocol m` is at most three bits longer than
the state word under `jucSigSimCodec`: a poll returns a stored word, which the codec frames at
least once, and the three routing tags add three bits. -/
theorem length_sigRoutedNet_le (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SigInput SigBackQ) (e : SigState) :
    ((jucRealNetPort m).reply (Sum.inr (Sum.inr (sigRoutedNet C q e).1))).length ≤
        (jucSigSimCodec.enc e).length + 3 ∧
      (jucSigSimCodec.enc (sigRoutedNet C q e).2).length ≤
        (jucSigSimCodec.enc e).length +
          12 * ((jucRealNetPort m).query (Sum.inr (Sum.inr q))).length + 12 := by
  have h := length_sigIdealNetPort_sigRoutedNet_le C q e
  simp only [length_realReply_net, length_realQuery_net, length_jucSigSimCodec_eq]
  omega

end Cslib.Crypto.Protocols.UC
