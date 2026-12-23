/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Binary `WordPort` Codecs and Strict-PPT Certificate for `fact`

This module equips the note-faithful `(n + 1)`-party ideal anonymous credit token functionality
`fact` (`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) with
total binary `WordPort` presentations (`actInputPort`, `actPartyPort`, `actBackPort`) and a
uniform strict-PPT certificate (`fact_isPPT`).

## Encoding layout

Every numeric credit quantity (`amt`, `debit`, `refund`, `credit`, `totalGranted`, `totalSpent`,
`maxCredit`) and every handle (`reqId`, `sid`, `noteId`) uses **binary `encNat`** (never
`encUnary`), so arithmetic stays polynomial time in `κ` even for exponential credit ranges such as
`maxCredit κ = 2 ^ κ`.

* `actInputPort n`: query side encodes `ACTInput` as a right-nested sum of all eight constructors
  using `encBits`, `encNat`, `encBool`, `encSilentOption encNat`, and `encUnit`; reply side
  `(actInputPort n).reply` encodes `ACTOutput n` as a right-nested sum of all six constructors
  (including `ACTOutput.issueResult (noteId? : Option ℕ)` and
  `ACTOutput.spendResult (result? : Option ACTSpendResult)`).
* `actPartyPort n`: `WordPort.party (actInputPort n)` for `Fin (n + 1) × ACTInput` /
  `Option (ACTOutput n)`.
* `actBackPort n`: `Unit ⊕ ℕ ⊕ ℕ` for `ACTBackQ` and
  `(List (ACTIssueView n) × List ACTSpendView) ⊕ Unit` for `ACTBackR n`.
* Private state codec: `ACTState n` places `notes` last (unframed, element weight `2`: `id`,
  `owner`, `credit`, `refund`, and `ctx` carry weight `4`, while `delivered` is placed last with
  weight `2`),
  while `issueReqs` and `spendReqs` precede it (element weight `4`, `phase` first inside each entry
  -> `phase` weight `8`). Inside `ACTSpendPhase.pending`, `ctx` and `debit` are framed (`16×`) and
  `noteId` is unframed (`8×`). On issuer acceptance `pending -> decided`, dropping `noteId` and
  halving `debit` (`16× -> 8×`) pays for `totalSpent` (`2×`), while `sid` and `refund` come from
  the input word `req` and pay for `totalGranted` (`2×`) and the undelivered replacement note in
  `notes`; conflicting `.pending` entries shrink to `.finalized none`. On `deliverSpend`,
  `decided -> finalized` drops `ctx` and `debit` and halves `refund` framing while the fresh handle
  `2 * sid + 1` is paid for by `sid` in the input word `req` (as with `2 * reqId` on
  `deliverIssue`), and flipping `delivered : Bool` adds `0` bits.
  Consequently, `24 * req.length + 4 * n + 128` bounds the **increase in encoded state length per
  activation**, independent of the current state `s` (it is neither a runtime formula nor a
  reply-length bound).

## Local strict-PPT vs. execution-wide reply bounds

`fact_isPPT` establishes `IdealFunctionality.IsPPT` (uniform strict polynomial-time initialization,
step execution, state normalization, and per-activation increase in encoded state length). All port
and state decoders are total and round-trip on encoded values; non-canonical words follow decoder
conventions rather than a reject-all rule (for example, `[]` decodes to `.poll` on `actBackPort`
and to `.issueReq [] 0` on `actInputPort`, which fails the positive-grant guard). Because
`ACTBackR.snapshot` lists all currently open issue and spend entries, its encoded reply length
grows with the number of unfinalized entries rather than admitting a state-independent
`Machine.IsReplyBounded` or unrestricted `Computational.ReplyCap`; callers linking `fact` via
`CslibFrontier/Crypto/Protocols/UC/PPT/Link.lean` supply a profile-specific reply cap for their
admission pattern.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encACTSpendResult`, `Cslib.Crypto.Protocols.UC.actSpendResultDecoder`,
  `Cslib.Crypto.Protocols.UC.encACTIssueView`, `Cslib.Crypto.Protocols.UC.actIssueViewDecoder`,
  `Cslib.Crypto.Protocols.UC.encACTSpendView`, `Cslib.Crypto.Protocols.UC.actSpendViewDecoder`,
  `Cslib.Crypto.Protocols.UC.ACTInSum`,
  `Cslib.Crypto.Protocols.UC.ACTOutSum`, `Cslib.Crypto.Protocols.UC.actInputEquiv`,
  `Cslib.Crypto.Protocols.UC.actOutputEquiv`, `Cslib.Crypto.Protocols.UC.actBackQEquiv`,
  `Cslib.Crypto.Protocols.UC.actBackREquiv`, `Cslib.Crypto.Protocols.UC.encACTInSum`,
  `Cslib.Crypto.Protocols.UC.encACTOutSum`: exposed binary port codecs and payload equivalences.
* `Cslib.Crypto.Protocols.UC.actInputPort`, `Cslib.Crypto.Protocols.UC.actPartyPort`,
  `Cslib.Crypto.Protocols.UC.actBackPort`: exposed total binary `WordPort` presentations.

## Main results

* `Cslib.Crypto.Protocols.UC.fact_isPPT`: uniform strict-PPT certificate for `fact` given a
  binary-encoded `maxCredit` (`encNat`) and a unary-encoded `ctxBound` (`encUnary`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance, spending, and `(V4)` range bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Total `WordPort` codecs (binary `encNat` for all amounts and handles) -/

/-- Binary wire encoding of `ACTSpendResult` as delimited `noteId` (`encNat`) followed by
`refund` (`encNat`). -/
dec_structure encACTSpendResult actSpendResultDecoder : ACTSpendResult where
  noteId : Decoder.nat, refund : Decoder.nat

/-- Right-nested sum payload representation of `ACTInput`. -/
abbrev ACTInSum : Type :=
  (List Bool × ℕ) ⊕ ℕ ⊕ (ℕ × List Bool × ℕ) ⊕ ℕ ⊕ Unit ⊕ (ℕ × Bool) ⊕ Unit ⊕ (ℕ × Option ℕ)

/-- Bijective payload representation of `ACTInput` as `ACTInSum`. -/
@[expose] def actInputEquiv : ACTInput ≃ ACTInSum where
  toFun
    | .issueReq c a => .inl (c, a)
    | .pollIssue r => .inr (.inl r)
    | .spendReq nid c d => .inr (.inr (.inl (nid, c, d)))
    | .pollSpend s => .inr (.inr (.inr (.inl s)))
    | .pollPendingIssue => .inr (.inr (.inr (.inr (.inl ()))))
    | .issueDecide r a => .inr (.inr (.inr (.inr (.inr (.inl (r, a))))))
    | .pollPendingSpend => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | .spendRefund s r? => .inr (.inr (.inr (.inr (.inr (.inr (.inr (s, r?)))))))
  invFun
    | .inl (c, a) => .issueReq c a
    | .inr (.inl r) => .pollIssue r
    | .inr (.inr (.inl (nid, c, d))) => .spendReq nid c d
    | .inr (.inr (.inr (.inl s))) => .pollSpend s
    | .inr (.inr (.inr (.inr (.inl ())))) => .pollPendingIssue
    | .inr (.inr (.inr (.inr (.inr (.inl (r, a)))))) => .issueDecide r a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .pollPendingSpend
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (s, r?))))))) => .spendRefund s r?
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_, _⟩ | _ | ⟨_, _, _⟩ | _ | ⟨⟩ | ⟨_, _⟩ | ⟨⟩ | ⟨_, _⟩ <;> rfl

/-- Right-nested sum payload representation of `ACTOutput n`. -/
abbrev ACTOutSum (n : ℕ) : Type :=
  ℕ ⊕ Option ℕ ⊕ ℕ ⊕ Option ACTSpendResult ⊕
    (ℕ × Fin (n + 1) × List Bool × ℕ) ⊕ (ℕ × List Bool × ℕ)

/-- Bijective payload representation of `ACTOutput n` as `ACTOutSum n`. -/
@[expose] def actOutputEquiv (n : ℕ) : ACTOutput n ≃ ACTOutSum n where
  toFun
    | .issueId r => .inl r
    | .issueResult nid? => .inr (.inl nid?)
    | .spendId s => .inr (.inr (.inl s))
    | .spendResult res? => .inr (.inr (.inr (.inl res?)))
    | .pendingIssue r c ctx a => .inr (.inr (.inr (.inr (.inl (r, c, ctx, a)))))
    | .pendingSpend s ctx d => .inr (.inr (.inr (.inr (.inr (s, ctx, d)))))
  invFun
    | .inl r => .issueId r
    | .inr (.inl nid?) => .issueResult nid?
    | .inr (.inr (.inl s)) => .spendId s
    | .inr (.inr (.inr (.inl res?))) => .spendResult res?
    | .inr (.inr (.inr (.inr (.inl (r, c, ctx, a))))) => .pendingIssue r c ctx a
    | .inr (.inr (.inr (.inr (.inr (s, ctx, d))))) => .pendingSpend s ctx d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | _ | _ | _ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- Bijective payload representation of `ACTBackQ` as `Unit ⊕ ℕ ⊕ ℕ`. -/
@[expose] def actBackQEquiv : ACTBackQ ≃ Unit ⊕ ℕ ⊕ ℕ where
  toFun
    | .poll => .inl ()
    | .deliverIssue r => .inr (.inl r)
    | .deliverSpend s => .inr (.inr s)
  invFun
    | .inl () => .poll
    | .inr (.inl r) => .deliverIssue r
    | .inr (.inr s) => .deliverSpend s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | _ | _ <;> rfl

/-- Binary wire encoding of `ACTIssueView n`. -/
dec_structure encACTIssueView actIssueViewDecoder (n : ℕ) : ACTIssueView n where
  reqId : Decoder.nat, client : (WordPort.finDecoder (n + 1)), ctx : Decoder.bits,
  amt : Decoder.nat, decision : (Decoder.option Decoder.bool)

/-- Binary wire encoding of `ACTSpendView`. -/
dec_structure encACTSpendView actSpendViewDecoder : ACTSpendView where
  sid : Decoder.nat, ctx : Decoder.bits, debit : Decoder.nat,
  decision : (Decoder.option (Decoder.option Decoder.nat))

/-- Bijective payload representation of `ACTBackR n` as
`(List (ACTIssueView n) × List ACTSpendView) ⊕ Unit`. -/
@[expose] def actBackREquiv (n : ℕ) :
    ACTBackR n ≃ (List (ACTIssueView n) × List ACTSpendView) ⊕ Unit where
  toFun
    | .snapshot i s => .inl (i, s)
    | .ack => .inr ()
  invFun
    | .inl (i, s) => .snapshot i s
    | .inr () => .ack
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl

/-- Binary wire encoding of `ACTInSum`. -/
@[expose] def encACTInSum : ACTInSum ↪ List Bool :=
  let eBN := encProd encBits encNat
  encSum eBN (encSum encNat (encSum (encProd encNat eBN) (encSum encNat
    (encSum encUnit (encSum (encProd encNat encBool)
      (encSum encUnit (encProd encNat (encSilentOption encNat))))))))

/-- Binary wire encoding of `ACTOutSum n`. -/
@[expose] def encACTOutSum (n : ℕ) : ACTOutSum n ↪ List Bool :=
  let eBN := encProd encBits encNat
  encSum encNat (encSum (encSilentOption encNat) (encSum encNat
    (encSum (encSilentOption encACTSpendResult)
      (encSum (encProd encNat (encProd (encFinEnum (Fin (n + 1))) eBN))
        (encProd encNat eBN)))))

/-- Total binary word port for `ACTInput` / `ACTOutput n`, using binary `encNat` for all credit
amounts and handles. -/
@[expose] def actInputPort (n : ℕ) : WordPort ACTInput (ACTOutput n) :=
  let dBN := Decoder.pair Decoder.bits Decoder.nat
  let decIn : Decoder encACTInSum :=
    Decoder.sum dBN (Decoder.sum Decoder.nat (Decoder.sum (Decoder.pair Decoder.nat dBN)
      (Decoder.sum Decoder.nat (Decoder.sum Decoder.unit
        (Decoder.sum (Decoder.pair Decoder.nat Decoder.bool)
          (Decoder.sum Decoder.unit (Decoder.pair Decoder.nat (Decoder.option Decoder.nat))))))))
  let decOut : Decoder (encACTOutSum n) :=
    Decoder.sum Decoder.nat (Decoder.sum (Decoder.option Decoder.nat) (Decoder.sum Decoder.nat
      (Decoder.sum (Decoder.option actSpendResultDecoder)
        (Decoder.sum (Decoder.pair Decoder.nat (Decoder.pair (WordPort.finDecoder (n + 1)) dBN))
          (Decoder.pair Decoder.nat dBN)))))
  { query := actInputEquiv.toEmbedding.trans encACTInSum
    queryDecoder := decIn.mapEquiv actInputEquiv
    reply := (actOutputEquiv n).toEmbedding.trans (encACTOutSum n)
    replyDecoder := decOut.mapEquiv (actOutputEquiv n) }

/-- Total binary party word port for `(n + 1)`-party `fact`. -/
abbrev actPartyPort (n : ℕ) : WordPort (Fin (n + 1) × ACTInput) (Option (ACTOutput n)) :=
  WordPort.party (actInputPort n)

/-- Total binary backdoor word port for `(n + 1)`-party `fact`. -/
@[expose] def actBackPort (n : ℕ) : WordPort ACTBackQ (ACTBackR n) :=
  let encQ := encSum encUnit (encSum encNat encNat)
  let decQ := Decoder.sum Decoder.unit (Decoder.sum Decoder.nat Decoder.nat)
  let encR :=
    encSum (encProd (encList (encACTIssueView n)) (encList encACTSpendView)) encUnit
  let decR := Decoder.sum
    (Decoder.pair (Decoder.list (actIssueViewDecoder n)) (Decoder.list actSpendViewDecoder))
    Decoder.unit
  { query := actBackQEquiv.toEmbedding.trans encQ
    queryDecoder := decQ.mapEquiv actBackQEquiv
    reply := (actBackREquiv n).toEmbedding.trans encR
    replyDecoder := decR.mapEquiv (actBackREquiv n) }

/-! ### Private state encoding and additive state-growth bounds -/

/-- Payload of `ACTIssuePhase.decided`: issuer acceptance decision, context, and credit amount. -/
private structure ACTIssueDecided where
  /-- Whether the issuer accepted the issue request. -/
  accepted : Bool
  /-- Context bitstring supplied with the issue request. -/
  ctx : List Bool
  /-- Requested credit amount (binary `encNat`). -/
  amount : ℕ

/-- Bit-for-bit encoding of `ACTIssueDecided` matching `encProd encBool (encProd encBits encNat)`:
`accepted` flag, framed `ctx` bitstring, then binary `amount`. -/
private dec_structure encACTIssueDecided actIssueDecidedDecoder : ACTIssueDecided where
  accepted : Decoder.bool, ctx : Decoder.bits, amount : Decoder.nat

/-- Payload of `ACTSpendPhase.pending`: spend context, debit amount, and target note ID. Placing
`debit` before `noteId` frames `debit` (`16×`) so moving `pending -> decided` releases `8× |debit|`
to pay for `totalSpent += debit` at issuer acceptance. -/
private structure ACTSpendPending where
  /-- Spend context bitstring. -/
  ctx : List Bool
  /-- Requested debit amount (binary `encNat`). -/
  debit : ℕ
  /-- Note identifier being spent (binary `encNat`, unframed). -/
  noteId : ℕ

/-- Bit-for-bit encoding of `ACTSpendPending` matching `encProd encBits (encProd encNat encNat)`:
framed `ctx` bitstring, framed binary `debit`, then unframed binary `noteId`. -/
private dec_structure encACTSpendPending actSpendPendingDecoder : ACTSpendPending where
  ctx : Decoder.bits, debit : Decoder.nat, noteId : Decoder.nat

/-- Payload of `ACTSpendPhase.decided`: optional refund amount, context, and debit. -/
private structure ACTSpendDecided where
  /-- Optional issuer-approved refund amount (`none` rejects the spend). -/
  refund : Option ℕ
  /-- Spend context bitstring. -/
  ctx : List Bool
  /-- Requested debit amount (binary `encNat`). -/
  debit : ℕ

/-- Bit-for-bit encoding of `ACTSpendDecided` matching `encProd (encSilentOption encNat) (encProd
encBits encNat)`: `refund`, framed `ctx`, then binary `debit`. -/
private dec_structure encACTSpendDecided actSpendDecidedDecoder : ACTSpendDecided where
  refund : (Decoder.option Decoder.nat), ctx : Decoder.bits, debit : Decoder.nat

private abbrev ACTIssuePhaseSum : Type :=
  (List Bool × ℕ) ⊕ ACTIssueDecided ⊕ Option ℕ

private abbrev ACTSpendPhaseSum : Type :=
  ACTSpendPending ⊕ ACTSpendDecided ⊕ Option ACTSpendResult

private def issuePhaseEquiv : ACTIssuePhase ≃ ACTIssuePhaseSum where
  toFun
    | .pending c a => .inl (c, a)
    | .decided acc c a => .inr (.inl ⟨acc, c, a⟩)
    | .finalized nid? => .inr (.inr nid?)
  invFun
    | .inl (c, a) => .pending c a
    | .inr (.inl d) => .decided d.accepted d.ctx d.amount
    | .inr (.inr nid?) => .finalized nid?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ | _ <;> rfl

private def spendPhaseEquiv : ACTSpendPhase ≃ ACTSpendPhaseSum where
  toFun
    | .pending nid c d => .inl ⟨c, d, nid⟩
    | .decided r? c d => .inr (.inl ⟨r?, c, d⟩)
    | .finalized res? => .inr (.inr res?)
  invFun
    | .inl p => .pending p.noteId p.ctx p.debit
    | .inr (.inl d) => .decided d.refund d.ctx d.debit
    | .inr (.inr res?) => .finalized res?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | _ <;> rfl

private abbrev encIssuePhaseSum :=
  encSum (encProd encBits encNat) (encSum encACTIssueDecided (encSilentOption encNat))

private abbrev encSpendPhaseSum :=
  encSum encACTSpendPending (encSum encACTSpendDecided (encSilentOption encACTSpendResult))

private def encIssuePhase : ACTIssuePhase ↪ List Bool :=
  issuePhaseEquiv.toEmbedding.trans encIssuePhaseSum

private def encSpendPhase : ACTSpendPhase ↪ List Bool :=
  spendPhaseEquiv.toEmbedding.trans encSpendPhaseSum

private theorem encIssuePhase_pending (c : List Bool) (a : ℕ) :
    encIssuePhase (.pending c a) = false :: encProd encBits encNat (c, a) := rfl

private theorem encIssuePhase_decided (acc : Bool) (c : List Bool) (a : ℕ) :
    encIssuePhase (.decided acc c a) =
      true :: false :: encProd encBool (encProd encBits encNat) (acc, c, a) := rfl

private theorem encIssuePhase_finalized (nid? : Option ℕ) :
    encIssuePhase (.finalized nid?) = true :: true :: encSilentOption encNat nid? := rfl

private theorem encSpendPhase_pending (nid : ℕ) (c : List Bool) (d : ℕ) :
    encSpendPhase (.pending nid c d) =
      false :: encProd encBits (encProd encNat encNat) (c, d, nid) := rfl

private theorem encSpendPhase_decided (r? : Option ℕ) (c : List Bool) (d : ℕ) :
    encSpendPhase (.decided r? c d) =
      true :: false :: encProd (encSilentOption encNat) (encProd encBits encNat) (r?, c, d) := rfl

private theorem encSpendPhase_finalized (res? : Option ACTSpendResult) :
    encSpendPhase (.finalized res?) =
      true :: true :: encSilentOption encACTSpendResult res? := rfl

private def issuePhaseDecoder : Decoder encIssuePhase :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.nat)
    (Decoder.sum actIssueDecidedDecoder (Decoder.option Decoder.nat))).mapEquiv issuePhaseEquiv

private def spendPhaseDecoder : Decoder encSpendPhase :=
  (Decoder.sum actSpendPendingDecoder
    (Decoder.sum actSpendDecidedDecoder (Decoder.option actSpendResultDecoder))).mapEquiv
    spendPhaseEquiv

private dec_structure encACTIssueEntry issueEntryDecoder (n : ℕ) : ACTIssueEntry n where
  phase : issuePhaseDecoder, client : (WordPort.finDecoder (n + 1))

private dec_structure encACTSpendEntry spendEntryDecoder (n : ℕ) : ACTSpendEntry n where
  phase : spendPhaseDecoder, client : (WordPort.finDecoder (n + 1))

private dec_structure encACTNote actNoteDecoder (n : ℕ) : ACTNote n where
  id : Decoder.nat, owner : (Decoder.option (WordPort.finDecoder (n + 1))),
  credit : Decoder.nat, refund : Decoder.nat, ctx : Decoder.bits, delivered : Decoder.bool

private def encCorrupt (n : ℕ) : Finset (Fin (n + 1)) ↪ List Bool where
  toFun C := (List.finRange (n + 1)).map fun i => decide (i ∈ C)
  inj' C₁ C₂ h := by
    ext i
    have hget := congrArg (fun l => l[i.val]?) h
    rw [List.getElem?_eq_getElem (by simp [i.isLt]),
      List.getElem?_eq_getElem (by simp [i.isLt])] at hget
    simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq, decide_eq_decide] at hget
    exact hget

private theorem length_encCorrupt (n : ℕ) (C : Finset (Fin (n + 1))) :
    (encCorrupt n C).length = n + 1 := by
  change ((List.finRange (n + 1)).map fun i => decide (i ∈ C)).length = n + 1
  simp only [List.length_map, List.length_finRange]

private abbrev corruptDecode (n : ℕ) (w : List Bool) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i : Fin (n + 1) => w.getD i.val false

private theorem corruptDecoder_decode_enc (n : ℕ) (C : Finset (Fin (n + 1))) :
    corruptDecode n (encCorrupt n C) = C := by
  ext i
  simp only [corruptDecode, Finset.mem_filter, Finset.mem_univ, true_and,
    List.getD_eq_getElem?_getD]
  change (((List.finRange (n + 1)).map fun j => decide (j ∈ C))[i.val]?).getD false = true ↔
    i ∈ C
  rw [List.getElem?_eq_getElem (by simp [i.isLt])]
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.getD_some,
    decide_eq_true_eq]

private theorem corruptDecoder_computable (n : ℕ) :
    ∃ d e, ComputableInDegree (corruptDecode n) encBits (encCorrupt n) d e := by
  have hpad : ComputableInPolyTime
      (fun w : List Bool =>
        w.take (n + 1) ++ (List.replicate (n + 1) false).take (n + 1 - w.length))
      encBits encBits := by realize_ppt
  refine (hpad.of_enc_eq fun w => ?_).exists_degree
  simp only [encBits_apply]
  refine List.ext_getElem (by simp [length_encCorrupt]; omega) fun k hk₁ _ => ?_
  simp only [length_encCorrupt] at hk₁
  have hlhs : (encCorrupt n (corruptDecode n w))[k] = decide (w[k]?.getD false = true) := by
    change ((List.finRange (n + 1)).map fun i =>
      decide (i ∈ Finset.univ.filter fun j : Fin (n + 1) => w.getD j.val false))[k] = _
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, List.getD_eq_getElem?_getD]
  rw [hlhs]
  by_cases hkw : k < w.length
  · rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take,
      List.getElem?_eq_getElem hkw, Option.getD_some]
    simp
  · rw [List.getElem_append_right (by simp only [List.length_take]; omega), List.getElem_take,
      List.getElem_replicate, List.getElem?_eq_none (Nat.le_of_not_lt hkw), Option.getD_none]
    rfl

private def corruptDecoder (n : ℕ) : Decoder (encCorrupt n) where
  decode := corruptDecode n
  decode_enc := corruptDecoder_decode_enc n
  computable := corruptDecoder_computable n

private dec_structure encACTState actStateDecoder (n : ℕ) : ACTState n where
  secParam : Decoder.unary, corrupt : (corruptDecoder n), totalGranted : Decoder.nat,
  totalSpent : Decoder.nat, issueReqs : (Decoder.list (issueEntryDecoder n)),
  spendReqs : (Decoder.list (spendEntryDecoder n)), notes : (Decoder.list (actNoteDecoder n))

private def actStateCodec (n : ℕ) : WordCodec (ACTState n) where
  enc := encACTState n
  decode := (actStateDecoder n).decode
  decode_enc := (actStateDecoder n).decode_enc

private theorem length_encList_set_of_getElem? {α : Type} (enc : α ↪ List Bool)
    {l : List α} {h : ℕ} {e x : α} (he : l[h]? = some e) {sub add : ℕ}
    (hb : (enc x).length + sub ≤ (enc e).length + add) :
    (encList enc (l.set h x)).length + 2 * sub ≤ (encList enc l).length + 2 * add := by
  have := length_encList_set_eq enc l h e x he
  omega

private theorem length_encACTState {n : ℕ} (s : ACTState n) :
    (encACTState n s).length =
      2 * s.secParam + 2 * (n + 1) + 2 * (encNat s.totalGranted).length +
      2 * (encNat s.totalSpent).length +
      2 * (encList (encACTIssueEntry n) s.issueReqs).length +
      2 * (encList (encACTSpendEntry n) s.spendReqs).length +
      (encList (encACTNote n) s.notes).length + 6 := by
  enc_len [encACTState_apply, length_encCorrupt]

private theorem length_encNat_add_sub_le (a b c : ℕ) :
    (encNat (a + b - c)).length ≤ (encNat a).length + (encNat b).length + 1 :=
  (length_encNat_mono (Nat.sub_le (a + b) c)).trans (length_encNat_add_le_add a b)

private theorem length_encNat_double_succ_le (k : ℕ) :
    (encNat (2 * k + 1)).length ≤ (encNat k).length + 1 := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  refine Nat.size_le.2 ?_
  have hk := Nat.lt_size_self k
  rw [Nat.pow_succ]; omega

private theorem length_encNat_double_le (k : ℕ) :
    (encNat (2 * k)).length ≤ (encNat k).length + 1 :=
  (length_encNat_mono (Nat.le_succ (2 * k))).trans (length_encNat_double_succ_le k)

private theorem length_encACTNote {n : ℕ} (e : ACTNote n) :
    (encACTNote n e).length =
      2 * (encNat e.id).length +
      2 * (encSilentOption (encFinEnum (Fin (n + 1))) e.owner).length +
      2 * (encNat e.credit).length + 2 * (encNat e.refund).length +
      2 * e.ctx.length + 6 := by
  enc_len [encACTNote_apply]

private theorem length_encList_resolveConflictingSpends_le {n : ℕ}
    (reqs : List (ACTSpendEntry n)) (noteId : ℕ) :
    (encList (encACTSpendEntry n) (resolveConflictingSpends reqs noteId)).length ≤
      (encList (encACTSpendEntry n) reqs).length := by
  induction reqs with
  | nil => exact le_rfl
  | cons e rest ih =>
    rcases e with ⟨⟨nid, c, d⟩ | ⟨r?, c, d⟩ | ⟨res?⟩, cl⟩ <;>
      rw [resolveConflictingSpends, List.map_cons, ← resolveConflictingSpends,
        encList_cons, encList_cons]
    · dsimp only
      split_ifs
      · have : (encACTSpendEntry n ⟨.finalized none, cl⟩).length ≤
            (encACTSpendEntry n ⟨.pending nid c d, cl⟩).length := by
          enc_len [encACTSpendEntry_apply, encSpendPhase_pending, encSpendPhase_finalized]
        enc_len
      · enc_len
    all_goals enc_len

private theorem length_encOwner_le {n : ℕ} (owner : Option (Fin (n + 1))) :
    (encSilentOption (encFinEnum (Fin (n + 1))) owner).length ≤ n + 1 := by
  cases owner with
  | none => simp
  | some i =>
    have hi : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
      simpa [Nat.card_eq_fintype_card] using length_encFinEnum_lt i
    enc_len

private theorem length_pairBitsNat_decode (w : List Bool) :
    2 * (undelimit w).length +
      (encNat (Decoder.nat.decode (dropDelimited w))).length ≤ w.length := by
  have h1 := length_undelimit_add_dropDelimited_le w
  have h2 := length_encNat_ofBits_le (dropDelimited w)
  change 2 * (undelimit w).length + (encNat (ofBits (dropDelimited w))).length ≤ w.length
  omega

private theorem length_tripleNatBitsNat_decode (w : List Bool) :
    2 * (encNat (Decoder.nat.decode (undelimit w))).length +
      2 * (undelimit (dropDelimited w)).length +
      (encNat (Decoder.nat.decode (dropDelimited (dropDelimited w)))).length ≤ w.length := by
  have h1 := length_undelimit_add_dropDelimited_le w
  have h2 : (encNat (Decoder.nat.decode (undelimit w))).length ≤ (undelimit w).length :=
    length_encNat_ofBits_le (undelimit w)
  have h3 := length_pairBitsNat_decode (dropDelimited w)
  omega

private theorem actInput_decode_len (n : ℕ) (w : List Bool) :
    (match (actInputPort n).queryDecoder.decode w with
      | .issueReq c a => 16 * c.length + 8 * (encNat a).length
      | .spendReq nid c d => 8 * (encNat nid).length + 16 * c.length + 16 * (encNat d).length
      | .spendRefund sid r? => 4 * (encNat sid).length + 22 * (encSilentOption encNat r?).length
      | _ => 0) ≤ 22 * w.length := by
  change (match actInputEquiv.symm _ with
    | .issueReq c a => 16 * c.length + 8 * (encNat a).length
    | .spendReq nid c d => 8 * (encNat nid).length + 16 * c.length + 16 * (encNat d).length
    | .spendRefund sid r? => 4 * (encNat sid).length + 22 * (encSilentOption encNat r?).length
    | _ => 0) ≤ 22 * w.length
  dsimp only [Decoder.sum]
  split_ifs <;> try exact Nat.zero_le _
  · set v := w.tail.tail.tail.tail.tail.tail.tail
    have hv : v.length ≤ w.length := by simp only [v, List.length_tail]; omega
    have hsplit := length_undelimit_add_dropDelimited_le v
    have hsid : (encNat (Decoder.nat.decode (undelimit v))).length ≤ (undelimit v).length :=
      length_encNat_ofBits_le (undelimit v)
    set u := dropDelimited v
    change 4 * (encNat (Decoder.nat.decode (undelimit v))).length +
      22 * (encSilentOption encNat
        (if u.isEmpty then none else some (Decoder.nat.decode u.tail))).length ≤ 22 * w.length
    split_ifs with he
    · enc_len
    · have hpos : 0 < u.length := List.length_pos_of_ne_nil fun h => by simp [h] at he
      have ho : (encNat (Decoder.nat.decode u.tail)).length ≤ u.tail.length :=
        length_encNat_ofBits_le u.tail
      simp only [List.length_tail] at ho
      enc_len [List.length_tail]
  · set v := w.tail.tail.tail
    have hp := length_tripleNatBitsNat_decode v
    have ht : v.length ≤ w.length := by simp only [v, List.length_tail]; omega
    change 8 * (encNat (Decoder.nat.decode (undelimit v))).length +
      16 * (undelimit (dropDelimited v)).length +
      16 * (encNat (Decoder.nat.decode (dropDelimited (dropDelimited v)))).length ≤ 22 * w.length
    omega
  · have hp := length_pairBitsNat_decode w.tail
    have ht : w.tail.length ≤ w.length := List.length_tail ▸ Nat.sub_le _ 1
    change 16 * (undelimit w.tail).length +
      8 * (encNat (Decoder.nat.decode (dropDelimited w.tail))).length ≤ 22 * w.length
    omega

private theorem actBackQ_decode_len (n : ℕ) (w : List Bool) :
    (match (actBackPort n).queryDecoder.decode w with
      | .poll => 0
      | .deliverIssue rid => (encNat rid).length
      | .deliverSpend sid => (encNat sid).length) ≤ w.length := by
  change (match actBackQEquiv.symm _ with
    | .poll => 0
    | .deliverIssue rid => (encNat rid).length
    | .deliverSpend sid => (encNat sid).length) ≤ w.length
  dsimp only [Decoder.sum]
  split_ifs <;> try exact Nat.zero_le _
  all_goals
    change (encNat (Decoder.nat.decode w.tail.tail)).length ≤ w.length
    have ho : (encNat (Decoder.nat.decode w.tail.tail)).length ≤ w.tail.tail.length :=
      length_encNat_ofBits_le w.tail.tail
    simp only [List.length_tail] at ho
    omega

private theorem length_encACTState_acceptSpend_le {n : ℕ} (s : ACTState n)
    {sid r nid d idx : ℕ} {c : List Bool} {cl : Fin (n + 1)} {old : ACTNote n} {reqLen : ℕ}
    (he : s.spendReqs[sid]? = some ⟨.pending nid c d, cl⟩)
    (hf : findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) c = some (old, idx))
    (hx : 4 * (encNat sid).length + 22 * (encSilentOption encNat (some r)).length ≤ 22 * reqLen) :
    (encACTState n { s with
        totalGranted := s.totalGranted + r, totalSpent := s.totalSpent + d,
        spendReqs := resolveConflictingSpends
          (s.spendReqs.set sid ⟨.decided (some r) c d, cl⟩) nid,
        notes := s.notes.set idx
          ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - d, r, c, false⟩ }).length ≤
      (encACTState n s).length + (24 * reqLen + 4 * n + 128) := by
  obtain ⟨hget, -, -, hown, hctx⟩ := findACTNoteIdx_eq_some_spec hf
  have ⟨_, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨length_encNat_add_le_add s.totalGranted r, length_encNat_add_le_add s.totalSpent d,
      length_encNat_double_succ_le sid, length_encNat_add_sub_le old.credit old.refund d⟩
  have hrlen : (encSilentOption encNat (some r)).length = (encNat r).length + 1 := by enc_len
  have hs := (Nat.add_le_add_right (length_encList_resolveConflictingSpends_le _ nid) _).trans
    (length_encList_set_of_getElem? (encACTSpendEntry n) he (sub := 2 * (encNat d).length)
      (x := ⟨.decided (some r) c d, cl⟩) (add := 4 * (encNat r).length + 8)
      (by enc_len [encACTSpendEntry_apply, encSpendPhase_pending, encSpendPhase_decided]))
  have hnotes := length_encList_set_of_getElem? (encACTNote n) hget (sub := 0)
    (x := ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - d, r, c, false⟩)
    (add := 2 * (encNat (2 * sid + 1)).length + 2 * (encNat r).length + 2)
    (by enc_len [length_encACTNote, ACTNote.balance, hown, hctx])
  enc_len [length_encACTState]

private theorem fact_preserve_onInput (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) (req : List Bool)
    (s : ACTState n) (result : Option (ACTOutput n) × ACTState n)
    (hr : result ∈ (ProbComp.eval
      (((fact n maxCredit ctxBound).onInput
        ((actPartyPort n).queryDecoder.decode req).1
        ((actPartyPort n).queryDecoder.decode req).2).run s)).support) :
    (encACTState n result.2).length ≤
      (encACTState n s).length + (24 * req.length + 4 * n + 128) := by
  obtain rfl : result = factOnInput maxCredit ctxBound
      ((actPartyPort n).queryDecoder.decode req).1
      ((actPartyPort n).queryDecoder.decode req).2 s :=
    (PMF.mem_support_pure_iff _ _).mp hr
  clear hr
  set i := ((actPartyPort n).queryDecoder.decode req).1
  set x := ((actPartyPort n).queryDecoder.decode req).2
  have hx : (match x with
      | .issueReq c a => 16 * c.length + 8 * (encNat a).length
      | .spendReq nid c d => 8 * (encNat nid).length + 16 * c.length + 16 * (encNat d).length
      | .spendRefund sid r? => 4 * (encNat sid).length + 22 * (encSilentOption encNat r?).length
      | _ => 0) ≤ 22 * req.length :=
    (actInput_decode_len n (dropDelimited req)).trans
      (Nat.mul_le_mul_left 22 (length_dropDelimited_le req))
  have hfin : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
    simpa [Nat.card_eq_fintype_card] using length_encFinEnum_lt i
  rcases factOnInput_snd_cases maxCredit ctxBound i x s with hs | ⟨_, _, acc, c, a, cl, _, he, hs⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hxEq, he, hf, _, _, hs⟩ | ⟨_, _, _, c, d, cl, _, he, hs⟩ |
    ⟨_, _, _, _, _, _, cl, _, he, hs⟩ | ⟨_, _, _, hxEq, hs⟩ | ⟨_, _, _, _, hxEq, hs⟩
  · exact hs.symm ▸ Nat.le_add_right _ _
  · have hset := length_encList_set_of_getElem? (encACTIssueEntry n) he
      (x := ⟨.decided acc c a, cl⟩) (sub := 0) (add := 8)
      (by enc_len [encACTIssueEntry_apply, encIssuePhase_pending, encIssuePhase_decided])
    rw [hs]
    enc_len [length_encACTState]
  · rw [hxEq] at hx
    exact hs ▸ length_encACTState_acceptSpend_le s he hf hx
  · have hset := length_encList_set_of_getElem? (encACTSpendEntry n) he
      (x := ⟨.decided none c d, cl⟩) (sub := 0) (add := 6)
      (by enc_len [encACTSpendEntry_apply, encSpendPhase_pending, encSpendPhase_decided])
    rw [hs]
    enc_len [length_encACTState]
  · have hset := length_encList_set_of_getElem? (encACTSpendEntry n) he
      (x := ⟨.finalized none, cl⟩) (sub := 0) (add := 0)
      (by enc_len [encACTSpendEntry_apply, encSpendPhase_pending, encSpendPhase_finalized])
    rw [hs]
    enc_len [length_encACTState]
  · rw [hxEq] at hx
    dsimp only at hx
    rw [hs]
    enc_len [length_encACTState, encList_append, encACTIssueEntry_apply, encIssuePhase_pending]
  · rw [hxEq] at hx
    dsimp only at hx
    rw [hs]
    enc_len [length_encACTState, encList_append, encACTSpendEntry_apply, encSpendPhase_pending]

private theorem fact_preserve_onBackdoor (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) (req : List Bool)
    (s : ACTState n) (result : ACTBackR n × ACTState n)
    (hr : result ∈ (ProbComp.eval
      (((fact n maxCredit ctxBound).onBackdoor
        ((actBackPort n).queryDecoder.decode req)).run s)).support) :
    (encACTState n result.2).length ≤
      (encACTState n s).length + (24 * req.length + 4 * n + 128) := by
  obtain rfl : result = factOnBackdoor maxCredit ((actBackPort n).queryDecoder.decode req) s :=
    (PMF.mem_support_pure_iff _ _).mp hr
  have hq := actBackQ_decode_len n req
  rcases factOnBackdoor_snd_cases maxCredit ((actBackPort n).queryDecoder.decode req) s with
    hs | ⟨rid, c, a, cl, hdec, he, _, _, hs⟩ | ⟨rid, _, _, _, cl, _, he, hs⟩ |
    ⟨sid, r, c, d, cl, chg, idx, hdec, he, hf, hs⟩ |
    ⟨sid, _, _, _, cl, _, he, hs⟩
  · rw [hs]
    exact Nat.le_add_right _ _
  · rw [hdec] at hq
    have hset := length_encList_set_of_getElem? (encACTIssueEntry n) he
      (x := ⟨.finalized (some (2 * rid)), cl⟩) (sub := 4 * c.length + 2 * (encNat a).length)
      (add := 2 * (encNat (2 * rid)).length)
      (by enc_len [encACTIssueEntry_apply, encIssuePhase_decided, encIssuePhase_finalized])
    have hg := length_encNat_add_le_add s.totalGranted a
    have h2r := length_encNat_double_le rid
    have hown := length_encOwner_le (actOwnerOf s.corrupt cl)
    have h0 : (encNat 0).length = 0 := rfl
    rw [hs, length_encACTState, length_encACTState]
    dsimp only at hq hset ⊢
    enc_len [length_encACTNote]
  · have hset := length_encList_set_of_getElem? (encACTIssueEntry n) he (x := ⟨.finalized none, cl⟩)
      (sub := 0) (add := 0)
      (by enc_len [encACTIssueEntry_apply, encIssuePhase_decided, encIssuePhase_finalized])
    rw [hs, length_encACTState, length_encACTState]
    dsimp only at hset ⊢
    omega
  · rw [hdec] at hq
    obtain ⟨hget, -, -⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
    have hset := length_encList_set_of_getElem? (encACTSpendEntry n) he
      (x := ⟨.finalized (some ⟨2 * sid + 1, r⟩), cl⟩)
      (sub := 0) (add := 4 * (encNat (2 * sid + 1)).length)
      (by enc_len [encACTSpendEntry_apply, encSpendPhase_decided, encSpendPhase_finalized,
        encACTSpendResult_apply])
    have hnotes := length_encList_set_of_getElem? (encACTNote n) hget
      (x := { chg with delivered := true }) (sub := 0) (add := 0) (by simp)
    have h2s := length_encNat_double_succ_le sid
    rw [hs, length_encACTState, length_encACTState]
    dsimp only at hq hset hnotes ⊢
    omega
  · have hset := length_encList_set_of_getElem? (encACTSpendEntry n) he (x := ⟨.finalized none, cl⟩)
      (sub := 0) (add := 0)
      (by enc_len [encACTSpendEntry_apply, encSpendPhase_decided, encSpendPhase_finalized])
    rw [hs, length_encACTState, length_encACTState]
    dsimp only at hset ⊢
    omega

/-! ### Polynomial-time combinators, `@[local fun_prop]` constructors, and shared dispatch -/

attribute [local fun_prop]
  encACTSpendResult_mk_polyTime encACTIssueView_mk_polyTime encACTSpendView_mk_polyTime
  encACTIssueEntry_mk_polyTime encACTSpendEntry_mk_polyTime encACTNote_mk_polyTime
  encACTState_mk_polyTime
  ComputableInPolyTime.listGetElem?_binary_with ComputableInPolyTime.listSet_binary_with

@[local fun_prop]
private theorem computable_two_mul {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => 2 * f x) encIn encNat :=
  (ComputableInPolyTime.binary_add' hf hf).of_enc_eq fun _ => congrArg encNat (by omega)

@[local fun_prop]
private theorem computable_actOwnerOf {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {C : γ → Finset (Fin (n + 1))} {i : γ → Fin (n + 1)}
    (hC : ComputableInPolyTime C encIn (encCorrupt n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin (n + 1)))) :
    ComputableInPolyTime (fun x => actOwnerOf (C x) (i x)) encIn
      (encSilentOption (encFinEnum (Fin (n + 1)))) :=
  (ComputableInPolyTime.of_finite (fun p : Finset (Fin (n + 1)) × Fin (n + 1) =>
    actOwnerOf p.1 p.2)).comp (hC.prod hi)

@[local fun_prop]
private theorem computable_issuePhaseEquiv {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ACTIssuePhase} (hf : ComputableInPolyTime f encIn encIssuePhase) :
    ComputableInPolyTime (fun x => issuePhaseEquiv (f x)) encIn encIssuePhaseSum :=
  hf.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_spendPhaseEquiv {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ACTSpendPhase} (hf : ComputableInPolyTime f encIn encSpendPhase) :
    ComputableInPolyTime (fun x => spendPhaseEquiv (f x)) encIn encSpendPhaseSum :=
  hf.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_issuePhase_pending {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → List Bool} {a : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encBits) (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => ACTIssuePhase.pending (c x) (a x)) encIn encIssuePhase :=
  (show ComputableInPolyTime (fun x => (Sum.inl ⟨c x, a x⟩ : ACTIssuePhaseSum))
    encIn encIssuePhaseSum by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_issuePhase_decided {γ : Type} {encIn : γ ↪ List Bool}
    {acc : γ → Bool} {c : γ → List Bool} {a : γ → ℕ}
    (hacc : ComputableInPolyTime acc encIn encBool)
    (hc : ComputableInPolyTime c encIn encBits) (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => ACTIssuePhase.decided (acc x) (c x) (a x)) encIn encIssuePhase :=
  (show ComputableInPolyTime (fun x => (Sum.inr (Sum.inl ⟨acc x, c x, a x⟩) : ACTIssuePhaseSum))
    encIn encIssuePhaseSum by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_issuePhase_finalized {γ : Type} {encIn : γ ↪ List Bool}
    {nid? : γ → Option ℕ} (h : ComputableInPolyTime nid? encIn (encSilentOption encNat)) :
    ComputableInPolyTime (fun x => ACTIssuePhase.finalized (nid? x)) encIn encIssuePhase :=
  (show ComputableInPolyTime (fun x => (Sum.inr (Sum.inr (nid? x)) : ACTIssuePhaseSum))
    encIn encIssuePhaseSum by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_spendPhase_pending {γ : Type} {encIn : γ ↪ List Bool}
    {nid : γ → ℕ} {c : γ → List Bool} {d : γ → ℕ}
    (hnid : ComputableInPolyTime nid encIn encNat)
    (hc : ComputableInPolyTime c encIn encBits) (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => ACTSpendPhase.pending (nid x) (c x) (d x)) encIn encSpendPhase :=
  (show ComputableInPolyTime (fun x => (Sum.inl ⟨c x, d x, nid x⟩ : ACTSpendPhaseSum))
    encIn encSpendPhaseSum by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_spendPhase_decided {γ : Type} {encIn : γ ↪ List Bool}
    {r? : γ → Option ℕ} {c : γ → List Bool} {d : γ → ℕ}
    (hr : ComputableInPolyTime r? encIn (encSilentOption encNat))
    (hc : ComputableInPolyTime c encIn encBits) (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => ACTSpendPhase.decided (r? x) (c x) (d x))
      encIn encSpendPhase :=
  (show ComputableInPolyTime (fun x =>
      (Sum.inr (Sum.inl ⟨r? x, c x, d x⟩) : ACTSpendPhaseSum))
    encIn encSpendPhaseSum by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_spendPhase_finalized {γ : Type} {encIn : γ ↪ List Bool}
    {res? : γ → Option ACTSpendResult}
    (h : ComputableInPolyTime res? encIn (encSilentOption encACTSpendResult)) :
    ComputableInPolyTime (fun x => ACTSpendPhase.finalized (res? x)) encIn encSpendPhase :=
  (show ComputableInPolyTime (fun x => (Sum.inr (Sum.inr (res? x)) : ACTSpendPhaseSum))
    encIn encSpendPhaseSum by realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_issueId {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {r : γ → ℕ} (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun x => ACTOutput.issueId (n := n) (r x)) encIn (actInputPort n).reply :=
  (show ComputableInPolyTime (fun x => (Sum.inl (r x) : ACTOutSum n))
    encIn (encACTOutSum n) by realize_ppt [encACTOutSum]).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_issueResult {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {nid? : γ → Option ℕ} (h : ComputableInPolyTime nid? encIn (encSilentOption encNat)) :
    ComputableInPolyTime (fun x => ACTOutput.issueResult (n := n) (nid? x))
      encIn (actInputPort n).reply :=
  (show ComputableInPolyTime (fun x => (Sum.inr (Sum.inl (nid? x)) : ACTOutSum n))
    encIn (encACTOutSum n) by realize_ppt [encACTOutSum]).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_spendId {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {s : γ → ℕ} (hs : ComputableInPolyTime s encIn encNat) :
    ComputableInPolyTime (fun x => ACTOutput.spendId (n := n) (s x)) encIn (actInputPort n).reply :=
  (show ComputableInPolyTime (fun x => (Sum.inr (Sum.inr (Sum.inl (s x))) : ACTOutSum n))
    encIn (encACTOutSum n) by realize_ppt [encACTOutSum]).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_spendResult {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {res? : γ → Option ACTSpendResult}
    (h : ComputableInPolyTime res? encIn (encSilentOption encACTSpendResult)) :
    ComputableInPolyTime (fun x => ACTOutput.spendResult (n := n) (res? x))
      encIn (actInputPort n).reply :=
  (show ComputableInPolyTime (fun x =>
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (res? x)))) : ACTOutSum n))
    encIn (encACTOutSum n) by realize_ppt [encACTOutSum]).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_pendingIssue {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {r a : γ → ℕ} {cl : γ → Fin (n + 1)} {ctx : γ → List Bool}
    (hr : ComputableInPolyTime r encIn encNat)
    (hcl : ComputableInPolyTime cl encIn (encFinEnum (Fin (n + 1))))
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => ACTOutput.pendingIssue (r x) (cl x) (ctx x) (a x))
      encIn (actInputPort n).reply :=
  (show ComputableInPolyTime (fun x =>
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r x, cl x, ctx x, a x))))) : ACTOutSum n))
    encIn (encACTOutSum n) by realize_ppt [encACTOutSum]).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actOut_pendingSpend {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {s d : γ → ℕ} {ctx : γ → List Bool}
    (hs : ComputableInPolyTime s encIn encNat)
    (hctx : ComputableInPolyTime ctx encIn encBits)
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => ACTOutput.pendingSpend (n := n) (s x) (ctx x) (d x))
      encIn (actInputPort n).reply :=
  (show ComputableInPolyTime (fun x =>
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s x, ctx x, d x))))) : ACTOutSum n))
    encIn (encACTOutSum n) by realize_ppt [encACTOutSum]).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actBackR_snapshot {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {is : γ → List (ACTIssueView n)} {sp : γ → List ACTSpendView}
    (hi : ComputableInPolyTime is encIn (encList (encACTIssueView n)))
    (hs : ComputableInPolyTime sp encIn (encList encACTSpendView)) :
    ComputableInPolyTime (fun x => ACTBackR.snapshot (is x) (sp x))
      encIn (actBackPort n).reply :=
  (show ComputableInPolyTime (fun x =>
      (Sum.inl (is x, sp x) : (List (ACTIssueView n) × List ACTSpendView) ⊕ Unit))
    encIn (encSum (encProd (encList (encACTIssueView n)) (encList encACTSpendView)) encUnit) by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_actNote_balance {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {note : γ → ACTNote n} (h : ComputableInPolyTime note encIn (encACTNote n)) :
    ComputableInPolyTime (fun x => (note x).balance) encIn encNat := by
  realize_ppt [ACTNote.balance]

@[local fun_prop]
private theorem computable_actNote_canSpend {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {bound debit : γ → ℕ} {note : γ → ACTNote n}
    (hB : ComputableInPolyTime bound encIn encNat)
    (hD : ComputableInPolyTime debit encIn encNat)
    (hN : ComputableInPolyTime note encIn (encACTNote n)) :
    ComputableInPolyTime (fun x => (note x).canSpend (bound x) (debit x)) encIn encBool := by
  realize_ppt [ACTNote.canSpend]

@[local fun_prop]
private theorem computable_findACTNoteIdx {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {notes : γ → List (ACTNote n)} {nid : γ → ℕ}
    {own : γ → Option (Fin (n + 1))} {ctx : γ → List Bool}
    (hN : ComputableInPolyTime notes encIn (encList (encACTNote n)))
    (hId : ComputableInPolyTime nid encIn encNat)
    (hOwn : ComputableInPolyTime own encIn (encSilentOption (encFinEnum (Fin (n + 1)))))
    (hCtx : ComputableInPolyTime ctx encIn encBits) :
    ComputableInPolyTime (fun x => findACTNoteIdx (notes x) (nid x) (own x) (ctx x))
      encIn (encSilentOption (encProd (encACTNote n) encUnary)) := by
  realize_ppt [findACTNoteIdx]

@[local fun_prop]
private theorem computable_actNoteOf {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {s : γ → ACTState n} {i : γ → Fin (n + 1)} {nid : γ → ℕ} {ctx : γ → List Bool}
    (hS : ComputableInPolyTime s encIn (encACTState n))
    (hI : ComputableInPolyTime i encIn (encFinEnum (Fin (n + 1))))
    (hId : ComputableInPolyTime nid encIn encNat)
    (hCtx : ComputableInPolyTime ctx encIn encBits) :
    ComputableInPolyTime (fun x => (s x).noteOf (i x) (nid x) (ctx x))
      encIn (encSilentOption (encACTNote n)) := by
  realize_ppt [ACTState.noteOf]

private theorem computable_findUndeliveredACTNoteIdx (n : ℕ) :
    ComputableInPolyTime (fun p : List (ACTNote n) × ℕ => findUndeliveredACTNoteIdx p.1 p.2)
      (encProd (encList (encACTNote n)) encNat)
      (encSilentOption (encProd (encACTNote n) encUnary)) := by
  realize_ppt [findUndeliveredACTNoteIdx]

private theorem computable_resolveConflictingSpends (n : ℕ) :
    ComputableInPolyTime (fun p : List (ACTSpendEntry n) × ℕ => resolveConflictingSpends p.1 p.2)
      (encProd (encList (encACTSpendEntry n)) encNat)
      (encList (encACTSpendEntry n)) :=
  (show ComputableInPolyTime (fun p : List (ACTSpendEntry n) × ℕ => p.1.map fun e =>
      Sum.elim (fun q => if q.noteId == p.2 then ⟨.finalized none, e.client⟩ else e)
        (fun _ => e) (spendPhaseEquiv e.phase))
      (encProd (encList (encACTSpendEntry n)) encNat)
      (encList (encACTSpendEntry n)) by realize_ppt).of_enc_eq fun p => congrArg _ <|
    congrArg (List.map · p.1) (funext fun ⟨ph, cl⟩ => by cases ph <;> rfl)

private theorem computable_act_acceptSpend (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun ((((s, sid), cl), r?), p) =>
        s.acceptSpend maxCredit sid cl r? p.noteId p.ctx p.debit)
      (encProd (encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
        (encSilentOption encNat)) encACTSpendPending)
      (encACTState n) := by
  have _ := computable_resolveConflictingSpends n
  realize_ppt [ACTState.acceptSpend]

private theorem computable_filterMap {γ α β : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → Option β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2)
      (encProd encIn encA) (encSilentOption encB)) :
    ComputableInPolyTime (fun x => (list x).filterMap (f x)) encIn (encList encB) := by
  refine (show ComputableInPolyTime
      (fun x => (list x).flatMap fun a => (f x a).elim ([] : List β) fun b => [b])
      encIn (encList encB) by realize_ppt).of_enc_eq fun x => ?_
  congr 1
  induction list x with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    cases f x a <;> simp [ih]

/-! ### Views, transitions, and `fact_isPPT` -/

@[local fun_prop]
private theorem computable_actOpenIssueViews (n : ℕ) :
    ComputableInPolyTime (ACTState.openIssueViews (n := n))
      (encACTState n) (encList (encACTIssueView n)) :=
  (computable_filterMap (list := fun s : ACTState n => s.issueReqs.zipIdx)
    (f := fun _ (p : ACTIssueEntry n × ℕ) =>
      (Sum.elim (fun (c, a) => some ⟨p.2, p.1.client, c, a, none⟩)
        (Sum.elim (fun q => some ⟨p.2, p.1.client, q.ctx, q.amount, some q.accepted⟩)
          (fun _ => none)) (issuePhaseEquiv p.1.phase) : Option (ACTIssueView n)))
    (by realize_ppt) (by realize_ppt)).of_enc_eq fun s => congrArg _ <|
      congrArg (List.filterMap · s.issueReqs.zipIdx) (funext fun ⟨⟨p, _⟩, _⟩ => by cases p <;> rfl)

@[local fun_prop]
private theorem computable_actOpenSpendViews (n : ℕ) :
    ComputableInPolyTime (ACTState.openSpendViews (n := n))
      (encACTState n) (encList encACTSpendView) :=
  (computable_filterMap (list := fun s : ACTState n => s.spendReqs.zipIdx)
    (f := fun _ (p : ACTSpendEntry n × ℕ) =>
      (Sum.elim (fun q => some ⟨p.2, q.ctx, q.debit, none⟩)
        (Sum.elim (fun q => some ⟨p.2, q.ctx, q.debit, some q.refund⟩) (fun _ => none))
        (spendPhaseEquiv p.1.phase) : Option ACTSpendView))
    (by realize_ppt) (by realize_ppt)).of_enc_eq fun s => congrArg _ <|
      congrArg (List.filterMap · s.spendReqs.zipIdx) (funext fun ⟨⟨p, _⟩, _⟩ => by cases p <;> rfl)

@[local fun_prop]
private theorem computable_actNextPendingIssue (n : ℕ) :
    ComputableInPolyTime (ACTState.nextPendingIssue (n := n))
      (encACTState n) (actPartyPort n).reply :=
  (ComputableInPolyTime.listFindSome?_with (encB := (actInputPort n).reply)
    (list := fun s : ACTState n => s.issueReqs.zipIdx)
    (f := fun _ (p : ACTIssueEntry n × ℕ) =>
      Sum.elim (fun (c, a) => some (ACTOutput.pendingIssue p.2 p.1.client c a))
        (Sum.elim (fun _ => none) (fun _ => none)) (issuePhaseEquiv p.1.phase))
    (by realize_ppt) (by realize_ppt)).of_enc_eq fun s => congrArg _ <|
      congrArg (List.findSome? · s.issueReqs.zipIdx) (funext fun ⟨⟨p, _⟩, _⟩ => by cases p <;> rfl)

@[local fun_prop]
private theorem computable_actNextPendingSpend (n : ℕ) :
    ComputableInPolyTime (ACTState.nextPendingSpend (n := n))
      (encACTState n) (actPartyPort n).reply :=
  (ComputableInPolyTime.listFindSome?_with (encB := (actInputPort n).reply)
    (list := fun s : ACTState n => s.spendReqs.zipIdx)
    (f := fun _ (p : ACTSpendEntry n × ℕ) =>
      Sum.elim (fun q => some (ACTOutput.pendingSpend (n := n) p.2 q.ctx q.debit))
        (Sum.elim (fun _ => none) (fun _ => none)) (spendPhaseEquiv p.1.phase))
    (by realize_ppt) (by realize_ppt)).of_enc_eq fun s => congrArg _ <|
      congrArg (List.findSome? · s.spendReqs.zipIdx) (funext fun ⟨⟨p, _⟩, _⟩ => by cases p <;> rfl)

/-- Private party-and-state record `(party, state)` shared by the `factOnInput` branch
certificates, avoiding repeated `.1.1`/`.1.2` tuple projection chains. -/
private structure ACTPartyState (n : ℕ) where
  /-- Calling party index (`0` is the issuer, `1..n` are clients). -/
  party : Fin (n + 1)
  /-- Current functionality state. -/
  state : ACTState n

/-- Private right-nested encoding of `ACTPartyState n` (`party`, `state`), bit-for-bit identical
to `encProd (encFinEnum (Fin (n + 1))) (encACTState n)`. -/
private enc_structure encACTPartyState (n : ℕ) : ACTPartyState n where
  party : (encFinEnum (Fin (n + 1))),
  state : (encACTState n)

/-- Input record for the `issueDecide` branch of `factOnInput`. -/
private structure ACTIssueDecideIn (n : ℕ) where
  /-- Calling party and current state. -/
  partyState : ACTPartyState n
  /-- Issue request index (binary `encNat`). -/
  reqId : ℕ
  /-- Issuer's accept/reject decision. -/
  accepted : Bool

/-- Bit-for-bit encoding of `ACTIssueDecideIn n` matching `encProd (encACTPartyState n) (encProd
encNat encBool)`: `partyState`, binary `reqId`, then `accepted`. -/
private enc_structure encACTIssueDecideIn (n : ℕ) : ACTIssueDecideIn n where
  partyState : (encACTPartyState n),
  reqId : encNat,
  accepted : encBool

/-- Input record for the `spendRefund` branch of `factOnInput`. -/
private structure ACTSpendRefundIn (n : ℕ) where
  /-- Calling party and current state. -/
  partyState : ACTPartyState n
  /-- Spend request index (binary `encNat`). -/
  reqId : ℕ
  /-- Optional refund amount (`none` rejects the spend). -/
  refund : Option ℕ

/-- Bit-for-bit encoding of `ACTSpendRefundIn n` matching `encProd (encACTPartyState n) (encProd
encNat (encSilentOption encNat))`: `partyState`, binary `reqId`, then `refund`. -/
private enc_structure encACTSpendRefundIn (n : ℕ) : ACTSpendRefundIn n where
  partyState : (encACTPartyState n),
  reqId : encNat,
  refund : (encSilentOption encNat)

private theorem computable_act_issueReq (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime (fun (ps, (c, a)) =>
        factOnInput maxCredit ctxBound ps.party (.issueReq c a) ps.state)
      (encProd (encACTPartyState n) (encProd encBits encNat))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  realize_ppt [factOnInput]

private theorem computable_act_spendReq (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime (fun (ps, (nid, c, d)) =>
        factOnInput maxCredit ctxBound ps.party (.spendReq nid c d) ps.state)
      (encProd (encACTPartyState n) (encProd encNat (encProd encBits encNat)))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  realize_ppt [factOnInput]

private theorem computable_act_pollIssue (n : ℕ) {maxCredit ctxBound : ℕ → ℕ} :
    ComputableInPolyTime (fun q : ACTPartyState n × ℕ =>
        factOnInput maxCredit ctxBound q.1.party (.pollIssue q.2) q.1.state)
      (encProd (encACTPartyState n) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) :=
  (show ComputableInPolyTime (fun q : ACTPartyState n × ℕ =>
      (if q.1.party = 0 then none
        else (q.1.state.issueReqs[q.2]?).elim none fun e =>
          Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun nid? =>
            if e.client == q.1.party then some (.issueResult nid?) else none)
            (issuePhaseEquiv e.phase),
        q.1.state))
      (encProd (encACTPartyState n) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) by realize_ppt).of_enc_eq fun q => by
    by_cases hi : q.1.party = 0 <;> simp only [factOnInput, hi, ↓reduceIte]
    rcases q.1.state.issueReqs[q.2]? with _ | ⟨_ | _ | _, _⟩ <;> try rfl
    dsimp only [issuePhaseEquiv, Equiv.coe_fn_mk, Option.elim_some, Sum.elim_inr]
    split_ifs <;> rfl

private theorem computable_act_pollSpend (n : ℕ) {maxCredit ctxBound : ℕ → ℕ} :
    ComputableInPolyTime (fun q : ACTPartyState n × ℕ =>
        factOnInput maxCredit ctxBound q.1.party (.pollSpend q.2) q.1.state)
      (encProd (encACTPartyState n) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) :=
  (show ComputableInPolyTime (fun q : ACTPartyState n × ℕ =>
      (if q.1.party = 0 then none
        else (q.1.state.spendReqs[q.2]?).elim none fun e =>
          Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun res? =>
            if e.client == q.1.party then some (.spendResult res?) else none)
            (spendPhaseEquiv e.phase),
        q.1.state))
      (encProd (encACTPartyState n) encNat)
      (encProd (actPartyPort n).reply (encACTState n)) by realize_ppt).of_enc_eq fun q => by
    by_cases hi : q.1.party = 0 <;> simp only [factOnInput, hi, ↓reduceIte]
    rcases q.1.state.spendReqs[q.2]? with _ | ⟨_ | _ | _, _⟩ <;> try rfl
    dsimp only [spendPhaseEquiv, Equiv.coe_fn_mk, Option.elim_some, Sum.elim_inr]
    split_ifs <;> rfl

private theorem computable_act_issueDecide (n : ℕ) {maxCredit ctxBound : ℕ → ℕ} :
    ComputableInPolyTime (fun q : ACTIssueDecideIn n =>
        factOnInput maxCredit ctxBound q.partyState.party (.issueDecide q.reqId q.accepted)
          q.partyState.state)
      (encACTIssueDecideIn n)
      (encProd (actPartyPort n).reply (encACTState n)) :=
  (show ComputableInPolyTime (fun q : ACTIssueDecideIn n =>
      ((none : Option (ACTOutput n)),
        if q.partyState.party = 0 then
          (q.partyState.state.issueReqs[q.reqId]?).elim q.partyState.state fun e =>
            Sum.elim (fun (c, a) => { q.partyState.state with
                issueReqs := q.partyState.state.issueReqs.set q.reqId
                  ⟨.decided q.accepted c a, e.client⟩ })
              (Sum.elim (fun _ => q.partyState.state) (fun _ => q.partyState.state))
              (issuePhaseEquiv e.phase)
        else q.partyState.state))
      (encACTIssueDecideIn n)
      (encProd (actPartyPort n).reply (encACTState n)) by realize_ppt).of_enc_eq fun q => by
    by_cases hi : q.partyState.party = 0 <;> simp only [factOnInput, hi, ↓reduceIte]
    rcases q.partyState.state.issueReqs[q.reqId]? with _ | ⟨_ | _ | _, _⟩ <;> rfl

private theorem computable_act_spendRefund (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime (fun q : ACTSpendRefundIn n =>
        factOnInput maxCredit ctxBound q.partyState.party (.spendRefund q.reqId q.refund)
          q.partyState.state)
      (encACTSpendRefundIn n)
      (encProd (actPartyPort n).reply (encACTState n)) := by
  have _ := computable_act_acceptSpend n hmax
  refine (show ComputableInPolyTime (fun q : ACTSpendRefundIn n =>
      ((none : Option (ACTOutput n)),
        if q.partyState.party = 0 then
          if q.refund.elim true fun r => decide (r < maxCredit q.partyState.state.secParam) then
            (q.partyState.state.spendReqs[q.reqId]?).elim q.partyState.state fun e =>
              Sum.elim (fun p =>
                  q.partyState.state.acceptSpend maxCredit q.reqId e.client q.refund
                    p.noteId p.ctx p.debit)
                (Sum.elim (fun _ => q.partyState.state) (fun _ => q.partyState.state))
                (spendPhaseEquiv e.phase)
          else q.partyState.state
        else q.partyState.state))
      (encACTSpendRefundIn n)
      (encProd (actPartyPort n).reply (encACTState n)) by realize_ppt).of_enc_eq fun q => by
    by_cases hi : q.partyState.party = 0 <;> simp only [factOnInput, hi, ↓reduceIte]
    rcases q.refund with _ | r
    · simp only [Option.elim_none, ↓reduceIte]
      rcases q.partyState.state.spendReqs[q.reqId]? with _ | ⟨_ | _ | _, _⟩ <;> rfl
    · by_cases hc : r < maxCredit q.partyState.state.secParam <;>
        simp only [hc, decide_true, decide_false, Bool.false_eq_true, Option.elim_some, ↓reduceIte]
      rcases q.partyState.state.spendReqs[q.reqId]? with _ | ⟨_ | _ | _, _⟩ <;> rfl

private theorem computable_factOnInput (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    ComputableInPolyTime (fun p : (Fin (n + 1) × ACTInput) × ACTState n =>
        factOnInput maxCredit ctxBound p.1.1 p.1.2 p.2)
      (encProd (actPartyPort n).query (encACTState n))
      (encProd (actPartyPort n).reply (encACTState n)) := by
  let eOut := encProd (actPartyPort n).reply (encACTState n)
  let ePS := encProd (encACTPartyState n) (actInputPort n).query
  have _ := computable_act_issueReq n hmax hctx
  have _ := computable_act_pollIssue n (maxCredit := maxCredit) (ctxBound := ctxBound)
  have _ := computable_act_spendReq n hmax hctx
  have _ := computable_act_pollSpend n (maxCredit := maxCredit) (ctxBound := ctxBound)
  have _ : ComputableInPolyTime (fun (ps, (rid, acc)) =>
      factOnInput maxCredit ctxBound ps.party (.issueDecide rid acc) ps.state)
      (encProd (encACTPartyState n) (encProd encNat encBool)) eOut :=
    (computable_act_issueDecide n (maxCredit := maxCredit) (ctxBound := ctxBound)).comp
      (ComputableInPolyTime.of_eq (encOut := encACTIssueDecideIn n)
        (f := fun (ps, (rid, acc)) => ⟨ps, rid, acc⟩) fun (_, (_, _)) => by
          simp only [encACTIssueDecideIn_apply, encACTIssueDecideInFields, encProd_apply])
  have _ : ComputableInPolyTime (fun (ps, (rid, rf)) =>
      factOnInput maxCredit ctxBound ps.party (.spendRefund rid rf) ps.state)
      (encProd (encACTPartyState n) (encProd encNat (encSilentOption encNat))) eOut :=
    (computable_act_spendRefund n (ctxBound := ctxBound) hmax).comp
      (ComputableInPolyTime.of_eq (encOut := encACTSpendRefundIn n)
        (f := fun (ps, (rid, rf)) => ⟨ps, rid, rf⟩) fun (_, (_, _)) => by
          simp only [encACTSpendRefundIn_apply, encACTSpendRefundInFields, encProd_apply])
  have hEq : ComputableInPolyTime (fun p : ACTPartyState n × ACTInput => actInputEquiv p.2)
      ePS encACTInSum :=
    (ComputableInPolyTime.snd (encACTPartyState n) (actInputPort n).query).of_enc_eq fun _ => rfl
  have hstep : ComputableInPolyTime (fun p : ACTPartyState n × ACTInput =>
      factOnInput maxCredit ctxBound p.1.party p.2 p.1.state) ePS eOut := by
    refine (show ComputableInPolyTime (fun p : ACTPartyState n × ACTInput =>
        Sum.elim (fun (c, a) => factOnInput maxCredit ctxBound p.1.party (.issueReq c a) p.1.state)
          (Sum.elim (fun r => factOnInput maxCredit ctxBound p.1.party (.pollIssue r) p.1.state)
          (Sum.elim (fun (nid, c, d) =>
            factOnInput maxCredit ctxBound p.1.party (.spendReq nid c d) p.1.state)
          (Sum.elim (fun s => factOnInput maxCredit ctxBound p.1.party (.pollSpend s) p.1.state)
          (Sum.elim (fun _ =>
            if p.1.party = 0 then (p.1.state.nextPendingIssue, p.1.state) else (none, p.1.state))
          (Sum.elim (fun (rid, acc) =>
            factOnInput maxCredit ctxBound p.1.party (.issueDecide rid acc) p.1.state)
          (Sum.elim (fun _ =>
            if p.1.party = 0 then (p.1.state.nextPendingSpend, p.1.state) else (none, p.1.state))
            (fun (rid, rf) =>
              factOnInput maxCredit ctxBound p.1.party (.spendRefund rid rf) p.1.state)))))))
          (actInputEquiv p.2)) ePS eOut by
      unfold encACTInSum at hEq; realize_ppt).of_enc_eq fun ⟨_, x⟩ => by cases x <;> rfl
  exact hstep.comp (show ComputableInPolyTime
      (fun ((party, inp), state) => (ACTPartyState.mk party state, inp))
      (encProd (actPartyPort n).query (encACTState n)) ePS by realize_ppt)

@[local fun_prop]
private theorem computable_act_settleIssue (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime
      (fun (((s, rid), cl), d) =>
        s.settleIssue maxCredit rid cl d.accepted d.ctx d.amount)
      (encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
        encACTIssueDecided)
      (encACTState n) := by
  realize_ppt [ACTState.settleIssue]

@[local fun_prop]
private theorem computable_act_settleSpend (n : ℕ) :
    ComputableInPolyTime
      (fun (((s, sid), cl), d) => s.settleSpend sid cl d.refund)
      (encProd (encProd (encProd (encACTState n) encNat) (encFinEnum (Fin (n + 1))))
        encACTSpendDecided)
      (encACTState n) := by
  have _ := computable_findUndeliveredACTNoteIdx n
  realize_ppt [ACTState.settleSpend]

private theorem computable_factOnBackdoor (n : ℕ) {maxCredit : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat) :
    ComputableInPolyTime (fun p : ACTBackQ × ACTState n => factOnBackdoor maxCredit p.1 p.2)
      (encProd (actBackPort n).query (encACTState n))
      (encProd (actBackPort n).reply (encACTState n)) := by
  have _ := computable_act_settleIssue n hmax
  have _ := computable_act_settleSpend n
  have hEq : ComputableInPolyTime (fun p : ACTBackQ × ACTState n => actBackQEquiv p.1)
      (encProd (actBackPort n).query (encACTState n)) (encSum encUnit (encSum encNat encNat)) :=
    (ComputableInPolyTime.fst (actBackPort n).query (encACTState n)).of_enc_eq fun _ => rfl
  refine (show ComputableInPolyTime (fun p : ACTBackQ × ACTState n =>
      Sum.elim (fun _ => (.snapshot p.2.openIssueViews p.2.openSpendViews, p.2))
        (Sum.elim
          (fun rid => (.ack, (p.2.issueReqs[rid]?).elim p.2 fun e =>
            Sum.elim (fun _ => p.2)
              (Sum.elim (fun d =>
                p.2.settleIssue maxCredit rid e.client d.accepted d.ctx d.amount)
                (fun _ => p.2)) (issuePhaseEquiv e.phase)))
          (fun sid => (.ack, (p.2.spendReqs[sid]?).elim p.2 fun e =>
            Sum.elim (fun _ => p.2)
              (Sum.elim (fun d => p.2.settleSpend sid e.client d.refund)
                (fun _ => p.2)) (spendPhaseEquiv e.phase))))
        (actBackQEquiv p.1))
      (encProd (actBackPort n).query (encACTState n))
      (encProd (actBackPort n).reply (encACTState n)) by realize_ppt).of_enc_eq fun ⟨q, s⟩ => by
    cases q with
    | poll => rfl
    | deliverIssue rid =>
      dsimp only [factOnBackdoor, actBackQEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
      rcases s.issueReqs[rid]? with _ | ⟨⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩, _⟩ <;> rfl
    | deliverSpend sid =>
      dsimp only [factOnBackdoor, actBackQEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
      rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_⟩, _⟩ <;> rfl

/-- Uniform strict-PPT certificate for `fact` given a binary-encoded `maxCredit` (`encNat`, so
exponential credit ranges such as `2 ^ κ` are supported) and a unary-encoded `ctxBound`. The bound
`24 * req.length + 4 * n + 128` caps the increase in encoded state length per activation (not
runtime or reply length); no state-independent reply cap on `ACTBackR.snapshot` is claimed. -/
theorem fact_isPPT (n : ℕ) {maxCredit ctxBound : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxCredit encUnary encNat)
    (hctx : ComputableInPolyTime ctxBound encUnary encUnary) :
    (fact n maxCredit ctxBound).IsPPT (actPartyPort n) (actBackPort n) := by
  have _ := computable_factOnInput n hmax hctx
  have _ := computable_factOnBackdoor n hmax
  have _ : ComputableInPolyTime (fun p : ℕ × Finset (Fin (n + 1)) => p.2)
      (encProd encUnary (encFinite (Finset (Fin (n + 1))))) (encCorrupt n) :=
    (ComputableInPolyTime.of_finite (id : Finset (Fin (n + 1)) → Finset (Fin (n + 1)))).comp
      (ComputableInPolyTime.snd _ _)
  refine ⟨{
    stateCodec := actStateCodec n
    init := by realize_ppt [fact, actStateCodec]
    onInput := by
      realize_ppt [IdealFunctionality.wordStep, fact, actStateCodec, StateT.run]
    onBackdoor := by
      realize_ppt [IdealFunctionality.wordStep, fact, actStateCodec, StateT.run]
    normalize := (actStateDecoder n).computableInPolyTime.encoding_comp
    growth := fun req => 24 * req.length + 4 * n + 128
    growth_poly := PolyBounded.of_forall_le (4 * n + 152) 1 fun w => by
      simp only [pow_one, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    preserve_onInput := fact_preserve_onInput n maxCredit ctxBound
    preserve_onBackdoor := fact_preserve_onBackdoor n maxCredit ctxBound }⟩

end Cslib.Crypto.Protocols.UC
