/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulPorts
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComPorts
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession

/-!
# Certified Binary Word Ports for `n`-Party `authGMWProtocol` and `authGMWWordProtocol`

Defines total, polynomial-time-decodable binary `WordPort` presentations for the outer scheduling
network, heterogeneous subroutine family, composed network, and statically routed real network of
`authGMWProtocol n cap` and its word-state counterpart `authGMWWordProtocol n cap` (#1212).

Existing codecs are reused without duplication:
* `authGMWPartyPort n`, `encAuthGMWWireOp n`, `authGMWWireOpDecoder n` from
  `AuthGMWConcrete.lean`;
* `multiHComPartyPort n`, `multiHComBackPort n` from `MultiHComPorts.lean` for session `0`;
* `hcomMulIn`, `hcomMulBackPort` from `HComMulPorts.lean` for pairwise sessions `e.succ`;
* `WordPort.hetMultiNet` from `PPT.HetMultiSession` for `authGMWCompNetPort n`, matching the
  canonical heterogeneous multi-session composition interface directly.

Wire, slot, and round indices use binary `encNat` (`Decoder.nat`), party indices in `Fin n` use
unary `encFinEnum (Fin n)` (`WordPort.finDecoder n`), and the seven `sac*` constructors of
`AuthGMWNetQ n` share a single `(Fin 7 × (Fin n × ℕ × ℕ))` summand. No `Decoder.finite` truncation
is applied to unbounded `ℕ` fields (`WordPort.hetMultiNet` uses `Decoder.finite` solely for the
fixed finite session tag `Fin (pairCount n + 1)`).

## Boundary cases (`n = 0`, `n = 1`, `n ≥ 2`)

* `n = 0`: raw encodings are defined, while `Fin 0 × AuthGMWInput 0` and `MultiHComBackdoor 0` are
  empty, so no total party or session-`0` backdoor `WordPort` exists (checked below). All decoders
  and ports therefore assume `[NeZero n]`.
* `n = 1`: `pairCount 1 = 0`, so `authGMWSubPartyPort 1` and `authGMWSubBackPort 1` contain only
  session `0` (`fMultiHCom 1`).
* `n ≥ 2`: session `0` is `fMultiHCom n` and sessions `e.succ` (`e : Fin (pairCount n)`) are the
  `n`-party-embedded pairwise `fHComMul` instances.

## Model boundary

These codecs live in this library's fixed-`n`, static-corruption, pull-based word-port UC model
(`WordInterface.lean`, `PPT.lean`, `CslibFrontier/Crypto/Protocols/UC/PPT/HetMultiSession.lean`). No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encAuthGMWSyncKind`, `authGMWSyncKindDecoder`, `authGMWSyncKindEquiv`,
  `encAuthGMWSyncKey`, `authGMWSyncKeyDecoder`: binary encodings and total decoders for
  `AuthGMWSyncKind` and `AuthGMWSyncKey n`.
* `Cslib.Crypto.Protocols.UC.AuthGMWNetQWirePayload`, `AuthGMWNetQSacPayload`,
  `AuthGMWNetQSyncPayload`, `AuthGMWNetQTailPayload`, `AuthGMWNetQPayload`, `authGMWNetQEquiv`,
  `encAuthGMWNetQWirePayload`, `encAuthGMWNetQSacPayload`, `encAuthGMWNetQSyncPayload`,
  `encAuthGMWNetQTailPayload`, `encAuthGMWNetQPayload`, `encAuthGMWNetQ`, `authGMWNetQDecoder`,
  `encAuthGMWNetR`, `authGMWNetRDecoder`, `authGMWNetREquiv`: grouped sum encoding, equivalence,
  and total decoders for `AuthGMWNetQ n` and `AuthGMWNetR`.
* `Cslib.Crypto.Protocols.UC.authGMWNetPort`, `authGMWPairPartyPort`, `authGMWSubPartyPort`,
  `authGMWSubBackPort`, `authGMWSubNetPort`, `authGMWCompNetPort`, `authGMWRealNetPort`: certified
  outer, subroutine, composed, and statically routed real network word ports.

## Main results

* `Cslib.Crypto.Protocols.UC.length_authGMWNetPort_reply_le`: every `AuthGMWNetR` reply encodes in
  at most `3` bits.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Sync-kind, sync-key, and outer-reply codecs -/

/-- Right-nested sum encoding, total decoder, and sum equivalence for `AuthGMWSyncKind`, with
binary `encNat` sacrifice-round index on `sacMask`. -/
dec_inductive encAuthGMWSyncKind authGMWSyncKindDecoder authGMWSyncKindEquiv :
    AuthGMWSyncKind where
  | share
  | locAnd
  | cross
  | sacMask : Decoder.nat

/-- Framed binary encoding of `AuthGMWSyncKey n`: unary `Fin n` sender and verifier indices,
`encAuthGMWSyncKind`, and binary `encNat` wire and round indices. -/
enc_structure encAuthGMWSyncKey (n : ℕ) : AuthGMWSyncKey n where
  sender : (encFinEnum (Fin n)),
  verifier : (encFinEnum (Fin n)),
  kind : encAuthGMWSyncKind,
  wire : encNat,
  round : encNat

/-- Total decoder for `encAuthGMWSyncKey n` (`n ≥ 1`). -/
@[expose] def authGMWSyncKeyDecoder (n : ℕ) [NeZero n] : Decoder (encAuthGMWSyncKey n) :=
  let dF := WordPort.finDecoder n
  (dF.pair (dF.pair (authGMWSyncKindDecoder.pair (Decoder.nat.pair Decoder.nat)))).map
    (fun ⟨s, v, k, w, r⟩ => ⟨s, v, k, w, r⟩)
    (fun sk => (sk.sender, sk.verifier, sk.kind, sk.wire, sk.round))
    (fun _ => rfl) (fun _ => rfl)

/-- Tagged binary encoding, total decoder, and sum equivalence for `AuthGMWNetR`. -/
dec_inductive encAuthGMWNetR authGMWNetRDecoder authGMWNetREquiv : AuthGMWNetR where
  | ack
  | pubBit : (Decoder.option Decoder.bool)

/-! ### Grouped sum codec for `AuthGMWNetQ n` -/

/-- Payload sum for `initZero`, `startWire`, `finishInputShare`, and `finishAndShare`. -/
abbrev AuthGMWNetQWirePayload (n : ℕ) : Type :=
  Fin n ⊕ ((Fin n × ℕ × AuthGMWWireOp n) ⊕ ((Fin n × ℕ) ⊕ (Fin n × ℕ)))

/-- Payload for the seven sacrificing-check constructors `sacStart`..`sacVerify` (`Fin 7` tag). -/
abbrev AuthGMWNetQSacPayload (n : ℕ) : Type :=
  Fin 7 × (Fin n × ℕ × ℕ)

/-- Payload sum for `syncCommitMask`, `syncChallenge`, `syncRespond`, and `syncVerify`. -/
abbrev AuthGMWNetQSyncPayload (n : ℕ) : Type :=
  AuthGMWSyncKey n ⊕ ((AuthGMWSyncKey n × Bool) ⊕ ((AuthGMWSyncKey n × Bool) ⊕ AuthGMWSyncKey n))

/-- Payload sum for `finalizeWire`, `startOpen`, `sendOpen`, `finalizeOpen`, and `abort`. -/
abbrev AuthGMWNetQTailPayload (n : ℕ) : Type :=
  (ℕ × AuthGMWWireOp n) ⊕ ((Fin n × ℕ × Fin n) ⊕ ((Fin n × ℕ × Fin n) ⊕ ((ℕ × Fin n) ⊕ Unit)))

/-- Four-group payload sum equivalent to `AuthGMWNetQ n`. -/
abbrev AuthGMWNetQPayload (n : ℕ) : Type :=
  AuthGMWNetQWirePayload n ⊕
    (AuthGMWNetQSacPayload n ⊕ (AuthGMWNetQSyncPayload n ⊕ AuthGMWNetQTailPayload n))

/-- Four-group sum equivalence for `AuthGMWNetQ n`. -/
@[expose] def authGMWNetQEquiv (n : ℕ) : AuthGMWNetQ n ≃ AuthGMWNetQPayload n where
  toFun
    | .initZero i => .inl (.inl i)
    | .startWire i w op => .inl (.inr (.inl (i, w, op)))
    | .finishInputShare i w => .inl (.inr (.inr (.inl (i, w))))
    | .finishAndShare i w => .inl (.inr (.inr (.inr (i, w))))
    | .sacStart i w t => .inr (.inl (0, (i, w, t)))
    | .sacFinishProd i w t => .inr (.inl (1, (i, w, t)))
    | .sacCommitCoin i w t => .inr (.inl (2, (i, w, t)))
    | .sacOpenCoin i w t => .inr (.inl (3, (i, w, t)))
    | .sacOpenD i w t => .inr (.inl (4, (i, w, t)))
    | .sacOpenV i w t => .inr (.inl (5, (i, w, t)))
    | .sacVerify i w t => .inr (.inl (6, (i, w, t)))
    | .syncCommitMask sk => .inr (.inr (.inl (.inl sk)))
    | .syncChallenge sk b => .inr (.inr (.inl (.inr (.inl (sk, b)))))
    | .syncRespond sk b => .inr (.inr (.inl (.inr (.inr (.inl (sk, b))))))
    | .syncVerify sk => .inr (.inr (.inl (.inr (.inr (.inr sk)))))
    | .finalizeWire w op => .inr (.inr (.inr (.inl (w, op))))
    | .startOpen i w r => .inr (.inr (.inr (.inr (.inl (i, w, r)))))
    | .sendOpen s w r => .inr (.inr (.inr (.inr (.inr (.inl (s, w, r))))))
    | .finalizeOpen w r => .inr (.inr (.inr (.inr (.inr (.inr (.inl (w, r)))))))
    | .abort => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  invFun
    | .inl (.inl i) => .initZero i
    | .inl (.inr (.inl (i, w, op))) => .startWire i w op
    | .inl (.inr (.inr (.inl (i, w)))) => .finishInputShare i w
    | .inl (.inr (.inr (.inr (i, w)))) => .finishAndShare i w
    | .inr (.inl (0, (i, w, t))) => .sacStart i w t
    | .inr (.inl (1, (i, w, t))) => .sacFinishProd i w t
    | .inr (.inl (2, (i, w, t))) => .sacCommitCoin i w t
    | .inr (.inl (3, (i, w, t))) => .sacOpenCoin i w t
    | .inr (.inl (4, (i, w, t))) => .sacOpenD i w t
    | .inr (.inl (5, (i, w, t))) => .sacOpenV i w t
    | .inr (.inl (6, (i, w, t))) => .sacVerify i w t
    | .inr (.inr (.inl (.inl sk))) => .syncCommitMask sk
    | .inr (.inr (.inl (.inr (.inl (sk, b))))) => .syncChallenge sk b
    | .inr (.inr (.inl (.inr (.inr (.inl (sk, b)))))) => .syncRespond sk b
    | .inr (.inr (.inl (.inr (.inr (.inr sk))))) => .syncVerify sk
    | .inr (.inr (.inr (.inl (w, op)))) => .finalizeWire w op
    | .inr (.inr (.inr (.inr (.inl (i, w, r))))) => .startOpen i w r
    | .inr (.inr (.inr (.inr (.inr (.inl (s, w, r)))))) => .sendOpen s w r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (w, r))))))) => .finalizeOpen w r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .abort
  left_inv q := by cases q <;> rfl
  right_inv p := by
    rcases p with (i | ⟨i, w, op⟩ | ⟨i, w⟩ | ⟨i, w⟩) |
        ⟨tag, i, w, t⟩ |
        (sk | ⟨sk, b⟩ | ⟨sk, b⟩ | sk) |
        (⟨w, op⟩ | ⟨i, w, r⟩ | ⟨s, w, r⟩ | ⟨w, r⟩ | ⟨⟩)
    all_goals first | rfl | (fin_cases tag <;> rfl)

/-- Binary encoding of `AuthGMWNetQWirePayload n`: nested `encSum` over `.initZero` (`Fin n`),
`.startWire` (`Fin n × ℕ × AuthGMWWireOp n`), `.finishInputShare` (`Fin n × ℕ`), and
`.finishAndShare` (`Fin n × ℕ`). -/
abbrev encAuthGMWNetQWirePayload (n : ℕ) : AuthGMWNetQWirePayload n ↪ List Bool :=
  encSum (encFinEnum (Fin n))
    (encSum (encProd (encFinEnum (Fin n)) (encProd encNat (encAuthGMWWireOp n)))
      (encSum (encProd (encFinEnum (Fin n)) encNat) (encProd (encFinEnum (Fin n)) encNat)))

/-- Binary encoding of `AuthGMWNetQSacPayload n` (unary `Fin 7` tag and `Fin n` party index, binary
`encNat` wire and round indices). -/
abbrev encAuthGMWNetQSacPayload (n : ℕ) : AuthGMWNetQSacPayload n ↪ List Bool :=
  encProd (encFinEnum (Fin 7)) (encProd (encFinEnum (Fin n)) (encProd encNat encNat))

/-- Binary encoding of `AuthGMWNetQSyncPayload n`: nested `encSum` over `.syncCommitMask`,
`.syncChallenge`, `.syncRespond`, and `.syncVerify`, keyed by `encAuthGMWSyncKey n`. -/
abbrev encAuthGMWNetQSyncPayload (n : ℕ) : AuthGMWNetQSyncPayload n ↪ List Bool :=
  encSum (encAuthGMWSyncKey n)
    (encSum (encProd (encAuthGMWSyncKey n) encBool)
      (encSum (encProd (encAuthGMWSyncKey n) encBool) (encAuthGMWSyncKey n)))

/-- Binary encoding of `AuthGMWNetQTailPayload n`: nested `encSum` over `.finalizeWire`,
`.startOpen`, `.sendOpen`, `.finalizeOpen`, and `.abort`. -/
abbrev encAuthGMWNetQTailPayload (n : ℕ) : AuthGMWNetQTailPayload n ↪ List Bool :=
  encSum (encProd encNat (encAuthGMWWireOp n))
    (encSum (encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n))))
      (encSum (encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n))))
        (encSum (encProd encNat (encFinEnum (Fin n))) encUnit)))

/-- Binary encoding of `AuthGMWNetQPayload n`: 4-way `encSum` framing wire setup, sacrifice,
pairwise-channel synchronization, and opening/abort messages. -/
abbrev encAuthGMWNetQPayload (n : ℕ) : AuthGMWNetQPayload n ↪ List Bool :=
  encSum (encAuthGMWNetQWirePayload n)
    (encSum (encAuthGMWNetQSacPayload n)
      (encSum (encAuthGMWNetQSyncPayload n) (encAuthGMWNetQTailPayload n)))

/-- Binary encoding of `AuthGMWNetQ n` through `authGMWNetQEquiv n`. -/
abbrev encAuthGMWNetQ (n : ℕ) : AuthGMWNetQ n ↪ List Bool :=
  (authGMWNetQEquiv n).toEmbedding.trans (encAuthGMWNetQPayload n)

/-- Total decoder for `encAuthGMWNetQ n` (`n ≥ 1`). -/
@[expose] def authGMWNetQDecoder (n : ℕ) [NeZero n] : Decoder (encAuthGMWNetQ n) :=
  let dF := WordPort.finDecoder n
  let dN := Decoder.nat
  let dOp := authGMWWireOpDecoder n
  let dSK := authGMWSyncKeyDecoder n
  let dWire : Decoder (encAuthGMWNetQWirePayload n) :=
    dF.sum ((dF.pair (dN.pair dOp)).sum ((dF.pair dN).sum (dF.pair dN)))
  let dSac : Decoder (encAuthGMWNetQSacPayload n) :=
    (WordPort.finDecoder 7).pair (dF.pair (dN.pair dN))
  let dSync : Decoder (encAuthGMWNetQSyncPayload n) :=
    dSK.sum ((dSK.pair Decoder.bool).sum ((dSK.pair Decoder.bool).sum dSK))
  let dTail : Decoder (encAuthGMWNetQTailPayload n) :=
    (dN.pair dOp).sum ((dF.pair (dN.pair dF)).sum
      ((dF.pair (dN.pair dF)).sum ((dN.pair dF).sum Decoder.unit)))
  (dWire.sum (dSac.sum (dSync.sum dTail))).mapEquiv (authGMWNetQEquiv n)

/-! ### Certified `WordPort` interfaces -/

/-- Total word port for the outer scheduling network `(AuthGMWNetQ n, AuthGMWNetR)` of
`authGMWHybrid n cap` (`n ≥ 1`). -/
@[expose] def authGMWNetPort (n : ℕ) [NeZero n] : WordPort (AuthGMWNetQ n) AuthGMWNetR :=
  .ofDecoder (authGMWNetQDecoder n) authGMWNetRDecoder

/-- `n`-party word port for one embedded pairwise `fHComMul` subroutine session, reusing
`hcomMulIn`. -/
abbrev authGMWPairPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × HComMulInput) (Option HComMulOutput) :=
  WordPort.party hcomMulIn

/-- Session-indexed party word ports for `authGMWSubFamily n cap`: `multiHComPartyPort n` at session
`0` and `authGMWPairPartyPort n` at each pairwise session `e.succ`. -/
@[expose] def authGMWSubPartyPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 1)) →
      WordPort (Fin n × AuthGMWSubIn n j) (Option (AuthGMWSubOut n j)) :=
  Fin.cases (multiHComPartyPort n) fun _ => authGMWPairPartyPort n

/-- Session-indexed backdoor word ports for `authGMWSubFamily n cap`: `multiHComBackPort n` at
session `0` and `hcomMulBackPort` at each pairwise session `e.succ`. -/
@[expose] def authGMWSubBackPort (n : ℕ) [NeZero n] :
    (j : Fin (pairCount n + 1)) → WordPort (AuthGMWSubBackQ n j) (AuthGMWSubBackR n j) :=
  Fin.cases (multiHComBackPort n) fun _ => hcomMulBackPort

/-- Session-indexed statically routed network word ports for `authGMWSubFamily n cap`. -/
@[expose] def authGMWSubNetPort (n : ℕ) [NeZero n] (j : Fin (pairCount n + 1)) :
    WordPort (RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
      (RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j)) :=
  WordPort.sum (authGMWSubPartyPort n j) (authGMWSubBackPort n j)

/-- Total word port for the unrouted composed network `(AuthGMWCompNetQ n, AuthGMWCompNetR n)` of
`authGMWProtocol n cap`, built via `WordPort.hetMultiNet` to match `PPT.HetMultiSession`. -/
@[expose] noncomputable def authGMWCompNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWCompNetQ n) (AuthGMWCompNetR n) :=
  WordPort.hetMultiNet (authGMWNetPort n) (authGMWSubNetPort n)

/-- Total word port for the statically routed real network `(AuthGMWRealQ n, AuthGMWRealR n)` of
`authGMWProtocol n cap`. -/
noncomputable abbrev authGMWRealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWRealQ n) (AuthGMWRealR n) :=
  WordPort.sum (authGMWPartyPort n) (authGMWCompNetPort n)

/-- Every reply of `authGMWNetPort n` encodes in at most `3` bits. -/
theorem length_authGMWNetPort_reply_le (n : ℕ) [NeZero n] (r : AuthGMWNetR) :
    ((authGMWNetPort n).reply r).length ≤ 3 := by
  change (encAuthGMWNetR r).length ≤ 3
  rcases r with _ | (_ | b)
  · decide
  · decide
  · cases b <;> decide

/-! ### Boundary, round-trip, and encoded-word witnesses -/

/- Boundary `n = 0`: `AuthGMWSubBackQ 0 0 = MultiHComBackdoor 0` is empty, so no total backdoor
word port exists for session `0`. -/
private example (R : Type) : IsEmpty (WordPort (AuthGMWSubBackQ 0 0) R) :=
  ⟨fun p => by
    rcases p.queryDecoder.decode [] with ⟨s, _⟩ | ⟨s, _⟩ | ⟨s, _, _⟩ | ⟨s, _, _⟩ | s <;>
      exact s.elim0⟩

/- Boundaries `n = 1` (`pairCount 1 = 0`) and `n = 3` (`pairCount 3 = 3`): outer, session-`0`, and
pairwise-session queries round-trip, and `authGMWNetPort` pins the encoding of `.pubBit`. -/
private example :
    (authGMWRealNetPort 1).queryDecoder.decode
        ((authGMWRealNetPort 1).query (.inr (.outer .abort))) = .inr (.outer .abort) ∧
      (authGMWRealNetPort 1).queryDecoder.decode
        ((authGMWRealNetPort 1).query (.inr (.sub 0 (.inl (0, .queryCommit 0 2))))) =
        .inr (.sub 0 (.inl (0, .queryCommit 0 2))) ∧
      (authGMWRealNetPort 3).queryDecoder.decode
        ((authGMWRealNetPort 3).query (.inr (.outer (.sacOpenV 2 5 1)))) =
        .inr (.outer (.sacOpenV 2 5 1)) ∧
      (authGMWRealNetPort 3).queryDecoder.decode
        ((authGMWRealNetPort 3).query
          (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ (.inl (1, .queryMul 4))))) =
        .inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ (.inl (1, .queryMul 4))) ∧
      (authGMWNetPort 3).reply (.pubBit (some true)) = [true, true, true] :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, by decide⟩

/- `dummyAdversary` is uniform strict PPT over `authGMWRealNetPort 3`. -/
private example :
    (dummyAdversary 3 (AuthGMWRealQ 3) (AuthGMWRealR 3)).IsPPT
      (authGMWRealNetPort 3) (authGMWRealNetPort 3) :=
  Adversary.isPPT_dummyAdversary 3 (authGMWRealNetPort 3)

end Cslib.Crypto.Protocols.UC

end
