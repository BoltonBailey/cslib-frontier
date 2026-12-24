/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComPorts
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.Ports

/-!
# Certified Network Word Ports for `multiHComProtocol`

Defines computable, framed binary encodings, total decoders, and certified `WordPort` interfaces
for the outer, pairwise-subroutine, composed, statically routed real, and statically routed ideal
network interfaces of `multiHComProtocol n cap` (#1212), reusing `multiHComPartyPort`,
`multiHComBackPort`, `hcomIn`, and `hcom2BackPort` without `Decoder.finite` truncation.

## Boundary cases (`n = 0`, `n = 1`, `n ≥ 2`)

* `n = 0`: raw encodings are defined, while `MultiHComCompNetQ 0` and `MultiHComBackdoor 0` are
  empty so no total `WordPort` exists for them. All decoders and ports therefore require
  `[NeZero n]`.
* `n = 1`: `pairCount 1 = 0`, so `MultiHComCompNetQ 1` has only `.outer` queries;
  `multiHComCompNetQDecoder 1` decodes every word's tail as an `.outer` query.
* `n ≥ 2`: `0 < pairCount n`, and `multiHComCompNetQDecoder n` decodes the leading tag bit via
  `Decoder.sum` with unary `WordPort.finDecoder (pairCount n)` on the `.sub` branch.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encCheckKey`, `checkKeyDecoder`, `encVerKey`, `verKeyDecoder`:
  framed binary encodings and total decoders for `CheckKey n` and `VerKey n`.
* `Cslib.Crypto.Protocols.UC.multiHComNetQEquiv`, `encMultiHComNetQPayload`, `encMultiHComNetQ`,
  `multiHComNetQDecoder`, `encMultiHComNetR`, `multiHComNetRDecoder`, `multiHComNetREquiv`,
  `multiHComCompNetQEquiv`, `encMultiHComCompNetQPayload`, `encMultiHComCompNetQ`,
  `multiHComCompNetQDecoder`: sum equivalences, binary encodings, and total decoders for the
  `multiHComProtocol` network wire types.
* `Cslib.Crypto.Protocols.UC.multiHComNetPort`, `multiHComSubNetPort`, `multiHComCompNetPort`,
  `multiHComRealNetPort`, `multiHComIdealNetPort`: certified network `WordPort` interfaces.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Framed binary encoding of `CheckKey n`: unary `Fin n` party indices and binary `encNat` slot
and round indices. -/
enc_structure encCheckKey (n : ℕ) : CheckKey n where
  sender : (encFinEnum (Fin n)),
  id : encNat,
  challenger : (encFinEnum (Fin n)),
  round : encNat

/-- Total decoder for `encCheckKey n` (`n ≥ 1`). -/
@[expose] def checkKeyDecoder (n : ℕ) [NeZero n] : Decoder (encCheckKey n) :=
  ((WordPort.finDecoder n).pair (Decoder.nat.pair
    ((WordPort.finDecoder n).pair Decoder.nat))).map
    (fun ⟨s, slot, k, t⟩ => ⟨s, slot, k, t⟩)
    (fun ck => (ck.sender, ck.id, ck.challenger, ck.round))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `VerKey n`: unary `Fin n` verifier index and `encCheckKey n`. -/
enc_structure encVerKey (n : ℕ) : VerKey n where
  verifier : (encFinEnum (Fin n)),
  check : (encCheckKey n)

/-- Total decoder for `encVerKey n` (`n ≥ 1`). -/
@[expose] def verKeyDecoder (n : ℕ) [NeZero n] : Decoder (encVerKey n) :=
  ((WordPort.finDecoder n).pair (checkKeyDecoder n)).map
    (fun ⟨v, ck⟩ => ⟨v, ck⟩) (fun vk => (vk.verifier, vk.check))
    (fun _ => rfl) (fun _ => rfl)

/-- Right-nested sum equivalence for `MultiHComNetQ n`, in constructor order. -/
@[expose] def multiHComNetQEquiv (n : ℕ) :
    MultiHComNetQ n ≃
      (Fin n × ℕ) ⊕ (CheckKey n ⊕ (VerKey n ⊕ ((CheckKey n × Bool) ⊕ ((CheckKey n × Bool) ⊕
        (VerKey n ⊕ ((Fin n × Fin n × ℕ) ⊕ ((Fin n × List ℕ) ⊕
          ((Fin n × Fin n × List ℕ) ⊕ Fin n)))))))) :=
  port_equiv% (MultiHComNetQ n ≃
      (Fin n × ℕ) ⊕ (CheckKey n ⊕ (VerKey n ⊕ ((CheckKey n × Bool) ⊕ ((CheckKey n × Bool) ⊕
        (VerKey n ⊕ ((Fin n × Fin n × ℕ) ⊕ ((Fin n × List ℕ) ⊕
          ((Fin n × Fin n × List ℕ) ⊕ Fin n)))))))))
    | .commitData sender slot <=> .inl (sender, slot)
    | .commitMask ck <=> .inr (.inl ck)
    | .ackMask vk <=> .inr (.inr (.inl vk))
    | .sampleChallenge ck b <=> .inr (.inr (.inr (.inl (ck, b))))
    | .respondCheck ck b <=> .inr (.inr (.inr (.inr (.inl (ck, b)))))
    | .verifyCheck vk <=> .inr (.inr (.inr (.inr (.inr (.inl vk)))))
    | .deliverCommit r sender slot <=>
        .inr (.inr (.inr (.inr (.inr (.inr (.inl (r, sender, slot)))))))
    | .execOpen sender ids <=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (sender, ids))))))))
    | .deliverOpen r sender ids <=>
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, sender, ids)))))))))
    | .abort sender <=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sender))))))))

/-- Encoding of the constructor payloads of `MultiHComNetQ n`: binary `encNat`, framed
`encList encNat`, unary `Fin n` party indices, `encCheckKey n`, and `encVerKey n`. -/
abbrev encMultiHComNetQPayload (n : ℕ) :=
  encSum (encProd (encFinEnum (Fin n)) encNat)
    (encSum (encCheckKey n)
      (encSum (encVerKey n)
        (encSum (encProd (encCheckKey n) encBool)
          (encSum (encProd (encCheckKey n) encBool)
            (encSum (encVerKey n)
              (encSum (encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin n)) encNat))
                (encSum (encProd (encFinEnum (Fin n)) (encList encNat))
                  (encSum (encProd (encFinEnum (Fin n))
                      (encProd (encFinEnum (Fin n)) (encList encNat)))
                    (encFinEnum (Fin n))))))))))

/-- Binary encoding of `MultiHComNetQ n` through `multiHComNetQEquiv n`. -/
@[expose] def encMultiHComNetQ (n : ℕ) : MultiHComNetQ n ↪ List Bool :=
  (multiHComNetQEquiv n).toEmbedding.trans (encMultiHComNetQPayload n)

/-- Total decoder for `encMultiHComNetQ n` (`n ≥ 1`). -/
@[expose] def multiHComNetQDecoder (n : ℕ) [NeZero n] : Decoder (encMultiHComNetQ n) :=
  let dF := WordPort.finDecoder n
  let dCK := checkKeyDecoder n
  let dVK := verKeyDecoder n
  let dL := Decoder.list Decoder.nat
  ((dF.pair Decoder.nat).sum (dCK.sum (dVK.sum ((dCK.pair Decoder.bool).sum
    ((dCK.pair Decoder.bool).sum (dVK.sum ((dF.pair (dF.pair Decoder.nat)).sum
      ((dF.pair dL).sum ((dF.pair (dF.pair dL)).sum dF))))))))).mapEquiv (multiHComNetQEquiv n)

/-- Tagged binary encoding, total decoder, and sum equivalence for `MultiHComNetR`. -/
dec_inductive encMultiHComNetR multiHComNetRDecoder multiHComNetREquiv : MultiHComNetR where
  | ack
  | pubBit : (Decoder.option Decoder.bool)

/-- Total word port for the outer scheduling network `(MultiHComNetQ n, MultiHComNetR)` of
`multiHComHybrid n cap`. -/
@[expose] def multiHComNetPort (n : ℕ) [NeZero n] : WordPort (MultiHComNetQ n) MultiHComNetR :=
  .ofDecoder (multiHComNetQDecoder n) multiHComNetRDecoder

/-- Total word port for one statically routed `n`-party-embedded pairwise `fHCom2` session, reusing
`hcomIn` and `hcom2BackPort`. -/
abbrev multiHComSubNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n HComInput HCom2Backdoor) (RoutedNetR HComOutput (Option HComOutput)) :=
  WordPort.sum (WordPort.party hcomIn) hcom2BackPort

/-- Sum equivalence for `MultiHComCompNetQ n`, separating outer queries from session-indexed
pairwise `fHCom2` queries. -/
@[expose] def multiHComCompNetQEquiv (n : ℕ) :
    MultiHComCompNetQ n ≃
      MultiHComNetQ n ⊕ (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor) :=
  port_equiv% (MultiHComCompNetQ n ≃
      MultiHComNetQ n ⊕ (Fin (pairCount n) × RoutedNetQ n HComInput HCom2Backdoor))
    | .outer q <=> .inl q
    | .sub e subQ <=> .inr (e, subQ)

/-- Encoding of `MultiHComCompNetQ n` payloads: `encMultiHComNetQ n` on `.outer`, and unary
`Fin (pairCount n)` paired with the routed `fHCom2` query encoding on `.sub`. -/
abbrev encMultiHComCompNetQPayload (n : ℕ) :=
  encSum (encMultiHComNetQ n)
    (encProd (encFinEnum (Fin (pairCount n)))
      (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor))

/-- Binary encoding of `MultiHComCompNetQ n` through `multiHComCompNetQEquiv n`. -/
@[expose] def encMultiHComCompNetQ (n : ℕ) : MultiHComCompNetQ n ↪ List Bool :=
  (multiHComCompNetQEquiv n).toEmbedding.trans (encMultiHComCompNetQPayload n)

private theorem computable_inl_decode_tail {α β : Type} {encA : α ↪ List Bool}
    (encB : β ↪ List Bool) (dA : Decoder encA) :
    ∃ d e, ComputableInDegree (fun w : List Bool => (Sum.inl (dA.decode w.tail) : α ⊕ β))
      encBits (encSum encA encB) d e := by
  obtain ⟨_, _, hA⟩ := dA.computable
  exact ⟨_, _, (ComputableInDegree.inl encA encB).comp
    (hA.comp Turing.MultiTapeTM.Internal.DecoderWords.tail_degree)⟩

/-- Total decoder for `encMultiHComCompNetQ n` (`n ≥ 1`). When `pairCount n = 0` (`n = 1`), the
`.sub` summand is empty and every word's tail is decoded as an `.outer` query. -/
@[expose] def multiHComCompNetQDecoder (n : ℕ) [NeZero n] : Decoder (encMultiHComCompNetQ n) :=
  let dPayload : Decoder (encMultiHComCompNetQPayload n) :=
    if hm : 0 < pairCount n then
      letI : NeZero (pairCount n) := ⟨Nat.ne_of_gt hm⟩
      (multiHComNetQDecoder n).sum
        ((WordPort.finDecoder (pairCount n)).pair (multiHComSubNetPort n).queryDecoder)
    else
      { decode := fun w => .inl ((multiHComNetQDecoder n).decode w.tail)
        decode_enc := fun
          | .inl q => by simp [(multiHComNetQDecoder n).decode_enc]
          | .inr ⟨e, _⟩ => absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) e.isLt) hm
        computable := by exact computable_inl_decode_tail _ (multiHComNetQDecoder n) }
  dPayload.mapEquiv (multiHComCompNetQEquiv n)

/-- Total word port for the unrouted composed network `(MultiHComCompNetQ n, MultiHComCompNetR)` of
`multiHComProtocol n cap`. -/
@[expose] def multiHComCompNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComCompNetQ n) MultiHComCompNetR :=
  .ofDecoder (multiHComCompNetQDecoder n)
    (multiHComNetRDecoder.sum (multiHComSubNetPort n).replyDecoder)

/-- Total word port for the statically routed real network `(MultiHComRealQ n, MultiHComRealR n)` of
`multiHComProtocol n cap`. -/
abbrev multiHComRealNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiHComRealQ n) (MultiHComRealR n) :=
  WordPort.sum (multiHComPartyPort n) (multiHComCompNetPort n)

/-- Total word port for the statically routed ideal network of `fMultiHCom n cap` and
`fMultiHComWord n cap`. -/
abbrev multiHComIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
      (RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n))) :=
  WordPort.sum (multiHComPartyPort n) (multiHComBackPort n)

/-! ### Boundary and round-trip witnesses -/

/- Boundary `n = 0`: `MultiHComCompNetQ 0` is empty, so no word port with a total query decoder
exists for it. -/
private example (R : Type) : IsEmpty (WordPort (MultiHComCompNetQ 0) R) :=
  ⟨fun p => by
    rcases p.queryDecoder.decode [] with nq | ⟨e, _⟩
    · cases nq with
      | commitData s _ | deliverCommit s _ _ | execOpen s _ | deliverOpen s _ _ | abort s =>
        exact s.elim0
      | commitMask ck | sampleChallenge ck _ | respondCheck ck _ => exact ck.sender.elim0
      | ackMask vk | verifyCheck vk => exact vk.verifier.elim0
    · exact Fin.elim0 e⟩

/- Boundaries `n = 1` (`pairCount 1 = 0`) and `n = 3` (`pairCount 3 = 3`): real-network queries
round-trip, and `multiHComNetPort` pins the encoded reply word of `.pubBit (some true)`. -/
private example :
    (multiHComRealNetPort 1).queryDecoder.decode
        ((multiHComRealNetPort 1).query (.inr (.outer (.abort 0)))) = .inr (.outer (.abort 0)) ∧
      (multiHComRealNetPort 3).queryDecoder.decode
        ((multiHComRealNetPort 3).query (.inr (.sub ⟨0, by decide⟩ (.inl (1, .commit 2 true))))) =
        .inr (.sub ⟨0, by decide⟩ (.inl (1, .commit 2 true))) ∧
      (multiHComNetPort 3).reply (.pubBit (some true)) = [true, true, true] :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, by decide⟩

end Cslib.Crypto.Protocols.UC

end
