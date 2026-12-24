/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.AnonymousCreditToken.Relation
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# VOLE-ACT Protocol Machine Over Embedded `fanon` and Composed `fnizk`

This module defines the `(n + 1)`-party VOLE-ACT protocol machine `voleACTHybrid` and its
`fnizk`-composed UC protocol `voleACTProtocol := compose voleACTHybrid (fnizk ...).toProtocol` in
the call-bounded static-corruption pull-based UC model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`,
`CslibFrontier/Crypto/Protocols/UC/Composition.lean`; `#6043`, `#8377`), together with its
per-activation call-budget theorems. Invariant preservation and concurrency/replay interface lemmas
live in `CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Invariant.lean`, and
the 22-step honest issue-then-spend completeness theorem lives in
`CslibFrontier/Crypto/Protocols/UC/Constructions/AnonymousCreditToken/Completeness.lean`.

Party `0 : Fin (n + 1)` is the **Issuer** and parties `1..n` (`i ≠ 0`) are **Clients**. The
protocol uses `CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean` (`fnizk`) as its
replaceable `HybridProtocol` subroutine (via `UC.compose`), embeds
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousChannel.lean` (`fanon`) in the protocol
state behind `routedPure` for client-anonymous spend transport, and routes named issuance over an
authenticated channel. Because `fanon` is embedded rather than composed, only `fnizk` is directly
replaceable via `UC.compose`.

The issuance and spend arithmetic (`(V1)`–`(V4)` and `Conservation.wordTag`) follow `[VOLEACT2026]`
(`#issuance`, `#spending`), while the UC state machine below — including the named authenticated
issuance leg, explicit `ACTNetQ` sub-step scheduling, `fnizk`/`fanon` integration, even/odd handle
numbering, and the idempotent `SpentRecord` replay cache — is a construction of this library.

## Scope and deviations from `fact`

**No UC realization or security theorem against `fact` is proved in this module or elsewhere in the
library** (realization, terminal owner-recovery guarantees, and strict-PPT certificates are tracked
in
[#8377](https://github.com/cslib-community/cslib-frontier/issues/8377#issuecomment-7379845332)
and `#5293`). In particular, the protocol machine defined here differs structurally from the merged
ideal functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) in seven explicit
ways that must be reconciled (by adversary-scheduled request release and leakage adjustments in
`fact`, channel/nonce hardening in `voleACTProtocol`, or an explicit environment restriction) before
any UC emulation claim can hold:

1. **Adversary-delivered vs. immediate issuer visibility:** in `fact`, `issueReq` and `spendReq`
   appear immediately in `pollPendingIssue` / `pollPendingSpend`, whereas here they reach
   `issuerIssues` / `issuerSpends` only after `fnizk` proving, transport, and `fnizk` verification
   are scheduled via `ACTNetQ`.
2. **Handle indexing:** `fact` indexes pending issuer requests by client handle (`reqId` / `sid`),
   whereas here `issuerIssues` / `issuerSpends` are indexed in adversary delivery order (and
   `issuerIssues` also counts `corruptIssueReq` entries).
3. **Idempotent accepted-spend cache and rejected-tuple suppression:** Both `fact` and
   `voleACTProtocol` burn the spent credential at issuer `spendRefund` acceptance, but `fact`
   immediately rejects any subsequent spend on the burned `noteId` (deferring only change-note
   delivery visibility to `deliverSpend`), whereas here the honest issuer records `(ctx, nf)` in
   `spentLedger` at `spendRefund` acceptance (when `fanon` accepts the signed reply) so exact
   replays of `(ctx, nf, debit, changeCom)` receive the cached signed reply while conflicting
   `(debit, changeCom)` are rejected, and records rejected `(ctx, nf, debit, changeCom)` tuples in
   `rejectedSpends` on `spendRefund sid none` so exact replays of a rejected tuple are suppressed
   while fresh retries carrying a distinct `(debit, changeCom)` remain admissible.
4. **Concurrent spend queueing vs. multi-pending rejection:** `voleACTProtocol` keeps at most one
   `.pending` spend per `(ctx, nf)` (holding verified concurrent spends for `(ctx, nf)` in
   `.queued`), resolves all open entries for `(ctx, nf)` in the same activation when `spendRefund`
   writes a `SpentRecord`, resolves all open duplicates of a rejected `(ctx, nf, debit, changeCom)`
   tuple via `resolveRejectedEntries` before promoting the next distinct-`(debit, changeCom)`
   `.queued` entry on `spendRefund sid none`, and resolves any already-recorded `.pending` spend
   from `spentLedger` or `rejectedSpends` at decision time; `fact` instead admits multiple
   concurrent `.pending` spends for the same `noteId` and resolves all conflicting `.pending`
   entries to `.finalized none` immediately at `spendRefund` acceptance without a replay cache.
5. **Word-length admission bounds:** `voleACTProtocol` requires statements, witnesses, proofs, and
   `fanon` payloads to satisfy `VOLEACTConfig`'s length bounds, which `fact` does not impose.
6. **Plaintext nullifier-reuse linkability across retries and concurrent spends:** `voleACTOnInput`
   (`.spendReq`) does not lock in-flight wallet notes, embeds `old.nf` in plaintext in both the
   `fnizk` statement (`actNIZKStmtDecoder`, exposed via `NIZKBackQ.poll`) and `SpendReqWire`
   (`spendReqWireDecoder`, exposed via `AnonBackQ.poll` and corrupt-issuer `fanon.pollReq`), and
   `settleClientSpend` retains `old` (whose `old.nf` is committed inside the issuer-signed
   `old.com` and cannot be unilaterally refreshed without issuer interaction) when `rep? = none`.
   Thus both concurrent spends on the same `noteId` and sequential post-rejection retries re-expose
   the identical `old.nf` (and cross-client `nullifierSample` collisions also link spends and
   collide in `spentLedger`), whereas `fact` keeps rejected notes live while stripping `noteId` and
   `client` from `ACTSpendView` and `.pendingSpend`. Reconciling `voleACTProtocol` and `fact` under
   `#8377` requires either exposing a per-note retry-linkability token in `fact` or locking/retiring
   notes once a note's nullifier has been exposed.
7. **Non-confidential `fanon`/`fnizk` transport, in-flight replay, and client change-opening drop on
   rejection:** `NIZKBackQ.poll` and `AnonBackQ.poll` expose spend statements, proofs, and
   `SpendReqWire` payloads in plaintext. Although exact replays after issuer rejection are blocked
   by `rejectedSpends` and `resolveRejectedEntries`, a corrupt client can still copy an in-flight
   spend payload before issuer decision, and `settleClientSpend` overwrites `clientSpends[sid]` with
   `.finalized none` on `rep? = none`, discarding `(newNf, newOpening, newCom)` while retaining the
   old note (note retention rather than terminal owner-recovery if an out-of-order copy were
   accepted). Full UC realization and owner-recovery require a confidential anonymous channel or
   issuer-bound single-use spend nonces (and retaining change openings while a spend remains
   potentially acceptable), tracked in `#8377`.

## Protocol box (`voleACTHybrid cfg n`)

```text
+------------------------------------------------------------------------------+
| Protocol VOLE-ACT(n, cfg)  [Party 0 = Issuer, Parties 1..n = Clients]        |
+------------------------------------------------------------------------------+
| Setup (init κ C):                                                            |
|   ck ← cfg.com.keyGen κ;  if 0 ∉ C then (pk, sk) ← cfg.sig.keyGen κ          |
|   else pk set later by corrupt issuer via ACTNetQ.setCorruptPK pk.           |
|                                                                              |
| 1. Named Issuance (Client i ≠ 0 <-> Issuer 0 over named wire + F_NIZK):      |
|   * Honest client i on .issueReq ctx amt (|ctx| ≤ ctxBound, 1 ≤ amt < B):    |
|       nf ← nullifierSample κ; r ← com.openSample κ; c := actCom(...)         |
|       h ← F_NIZK.prove( (ck, .issue ⟨ctx,c,amt⟩), .issue ⟨nf,r⟩ )            |
|   * .clientSendIssue reqId -> poll F_NIZK -> .sentWire, emit IssueReqWire    |
|   * .deliverIssueReq reqId -> (once: .sentWire -> .deliveredWire) F_NIZK.ver |
|   * .corruptIssueReq client ctx amt com π -> corrupt client injects request  |
|   * .issuerFinishVerifyIssue idx -> poll F_NIZK -> .pending or .decided none |
|   * Issuer 0 on .issueDecide idx accept -> if accept, σ ← sig.sign Tag(c,0)  |
|   * .readIssueReply idx -> returns decided sig? (corrupt & network reply leg)|
|   * .deliverIssueReply reqId idx corruptSig? -> Client i verifies σ, mints   |
|       note {id:=2*reqId, credit:=amt, refund:=0} -> .pollIssue reqId         |
|                                                                              |
| 2. Anonymous Spend (Client i ≠ 0 <-> Issuer 0 over embedded F_anon + F_NIZK):|
|   * Honest client i on .spendReq noteId ctx debit (live V4 note, pk set):    |
|       nf' ← nullifierSample κ; r' ← com.openSample κ; t' := t + x - debit;   |
|       h ← F_NIZK.prove( (ck, .spend ⟨pk,ctx,nf,debit,c'⟩), .spend ⟨...⟩ )    |
|   * .clientSendSpend sid -> poll F_NIZK -> F_anon.sendReq(SpendReqWire)      |
|   * .anon q -> routedPure s.corrupt (fanonOnInput ...) fanonOnBackdoor       |
|   * .issuerPollSpend -> F_anon.pollReq (skip if hAnon ∈ seenAnonHandles):    |
|       - malformed -> F_anon.sendReply none, mark hAnon seen                  |
|       - (ctx,nf) in spentLedger: matching (debit,c') replays cached (r,σ');  |
|         conflicting (debit,c') replies none; mark hAnon seen                 |
|       - (ctx,nf,debit,c') in rejectedSpends -> reply none, mark hAnon seen   |
|       - fresh -> F_NIZK.verify (on refusal: reply none to avoid HOL block),  |
|         mark hAnon seen, append .verifying                                   |
|   * .issuerFinishVerifySpend sid -> F_NIZK.pollVerify -> .pending (or        |
|       .queued if (ctx,nf) already has a .pending entry), cached replay, or   |
|       reply none (including when (ctx,nf,debit,c') is in rejectedSpends)     |
|   * Issuer 0 on .spendRefund sid refund?:                                    |
|       - already in spentLedger: reply cached (r,σ') or none, mark .decided   |
|       - already in rejectedSpends or refund? = none: reply none on F_anon,   |
|         mark .decided none, resolve open duplicates of (ctx,nf,debit,c'),    |
|         record (ctx,nf,debit,c') in rejectedSpends (if fresh), and promote   |
|         next distinct-(debit,c') .queued entry for (ctx,nf)                  |
|       - some r: if r < B, sign σ', check fanonCanSendReply; if admitted:     |
|         reply (r,σ'), record SpentRecord, mark .decided (some r), and        |
|         immediately resolve every other open entry for (ctx,nf)              |
|   * .clientFinishSpend sid -> F_anon.pollReply -> verify σ', replace note    |
+------------------------------------------------------------------------------+
```

## Model-specific mechanics (pull vs. push)

1. **Adversary-driven sub-step scheduling (`ACTNetQ`):** asynchronous steps waiting on `fnizk` or
   `fanon` are triggered by explicit network queries in `ACTNetQ n`. Because `fanon.pollReq`
   returns the lowest-index delivered unanswered handle (`AnonState.nextDeliveredReq`), the honest
   issuer records every polled handle in `seenAnonHandles` (preventing duplicate ingestion) and
   immediately answers malformed, conflicting, or `fnizk`-refused requests with `none` (the empty
   word `[]`, which satisfies every reply-length bound) so those refusal branches do not leave
   their handles unanswered at the head of `fanon`. While a delivered handle `h` remains
   unanswered, no higher-index handle `h' > h` is polled until `h` is answered (when verification
   fails or the issuer decides), whereas a lower-index handle `h' < h` delivered afterwards is
   polled concurrently. This provides local service for eligible handles, not scheduler fairness
   or eventual reply delivery.
2. **Corrupted clients:** a corrupted client `i ∈ s.corrupt` (`i ≠ 0`) injects issuance requests
   via `corruptIssueReq`, reads the honest issuer's decision and signature via `readIssueReply`,
   and submits/reads anonymous spends directly through `ACTNetQ.anon` and `fnizk`.
3. **Accepted-spend cached `SpentRecord`, rejected-spend suppression, and single-pending
   concurrency control:** at most one verified spend per `(ctx, nf)` enters `.pending` at a time;
   concurrent verified entries for the same `(ctx, nf)` wait in `.queued` so the issuer sees at most
   one `pendingSpend` per `(ctx, nf)`. Idempotent caching via `SpentRecord` applies only to accepted
   spends: when `spendRefund` accepts `(ctx, nf)` and records
   `(ctx, nf) ↦ (debit, changeCom, refund, sig)`, `resolveSpentEntries` resolves every other
   still-open (`.verifying`, `.queued`, or `.pending`) entry for `(ctx, nf)` in the same activation
   (replying with `(refund, sig)` on matching `(debit, changeCom)` and `none` on conflicts), and
   exact post-decision retries of `(ctx, nf, debit, changeCom)` receive the cached certified reply
   while conflicting double-spends reusing `(ctx, nf)` are rejected. Rejecting an active `.pending`
   entry via `spendRefund sid none` marks it `.decided none` without writing to `spentLedger`,
   records the exact `(ctx, nf, debit, changeCom)` tuple in `rejectedSpends`, resolves all other
   open duplicates of that exact rejected tuple via `resolveRejectedEntries` (so pre-queued or
   subsequent exact replays from a corrupt party cannot create phantom `.pendingSpend` entries or
   burn the retained note), and promotes only the next distinct-`(debit, changeCom)` `.queued` entry
   via `promoteQueuedNullifier`; `issuerPollSpend` and `issuerFinishVerifySpend` likewise reject
   already-rejected tuples immediately. A client finalizing a rejection retains its old note in its
   wallet, so a fresh `spendReq` samples fresh `(newNf, newOpening, newCom)` (producing a distinct
   `changeCom` that bypasses `rejectedSpends`), while re-exposing the same `old.nf` in plaintext on
   `fnizk` and `fanon` (see Deviations #6 and #7 above; note retention is not a general
   terminal-rejection owner-recovery theorem). Full owner-recovery and UC realization against `fact`
   are tracked in
   [#8377](https://github.com/cslib-community/cslib-frontier/issues/8377#issuecomment-7379845332).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTConfig`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTConfig.toVOLEACTRelConfig`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actAnonReqDom`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.actAnonRepDom`: protocol instantiation bundle (extending
  `VOLEACTRelConfig` with nullifier sampling and length bounds) and `fanon` domains.
* `Cslib.Crypto.Protocols.UC.VOLEACT.IssueReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.SpendReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.encSpendReqWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.spendReqWireDecoder`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.encSpendRepWire`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.spendRepWireDecoder`: canonical issuance and anonymous spend
  wire records and codecs.
* `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTNote`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.SpentRecord`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.RejectedSpend`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.findVOLEACTNoteIdx`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.spentReplyFor`: client wallet notes and issuer ledger.
* `Cslib.Crypto.Protocols.UC.VOLEACT.ClientIssuePhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ClientIssueEntry`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerIssuePhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerIssueEntry`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ClientSpendPhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ClientSpendEntry`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerSpendData`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerSpendPhase`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.IssuerSpendPhase.openData?`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.isRejectedSpend`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.VOLEACTState.hasPendingNullifier`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.resolveSpentEntries`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.resolveRejectedEntries`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.promoteQueuedNullifier`: protocol state records, concurrency
  helpers, and views.
* `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetQ`, `Cslib.Crypto.Protocols.UC.VOLEACT.ACTNetR`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.ACTFullNetQ`, `Cslib.Crypto.Protocols.UC.VOLEACT.ACTFullNetR`:
  outer and composed network ports.
* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTInit`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnInput`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTOnNet`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTHybrid`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTProtocol`: hybrid and `fnizk`-composed protocols.

## Main results

* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTHybrid_isBounded_at`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTProtocol_isBounded_at`: pointwise-at-`(κ, C)` call
  budgets `max (tCk + tKg) (tNf + tOpen + tSign + 1)` and `+ 1` without global polynomial
  schedules.
* `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.VOLEACT.voleACTProtocol_polyBounded`: polynomial call budgets
  `pCom + pOpen + pSigKey + Polynomial.C cSign + pNf + 1` and
  `pCom + pOpen + pSigKey + Polynomial.C cSign + pNf + 2` (at most `1` `fnizk` call per activation,
  assuming a constant coin bound `cSign` on `cfg.sig.sign` uniform over all `(sk, msg)`).

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid protocols and composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability
open Turing.MultiTapeTM

/-! ### Protocol configuration and canonical wire codecs -/

/-- Configuration bundle for the VOLE-ACT protocol machine over embedded `fanon` and composed
`fnizk`, extending `VOLEACTRelConfig` with nullifier sampling and admission length bounds. -/
structure VOLEACTConfig extends VOLEACTRelConfig where
  /-- Client fresh nullifier sampler at security parameter `κ`. -/
  nullifierSample : ℕ → ProbComp (List Bool)
  /-- Maximum application context length `≤ ctxBound κ`. -/
  ctxBound : ℕ → ℕ
  /-- Maximum `fnizk` statement word length. -/
  stmtBound : ℕ → ℕ
  /-- Maximum `fnizk` witness word length. -/
  witBound : ℕ → ℕ
  /-- Maximum `fnizk` proof word length. -/
  proofBound : ℕ → ℕ
  /-- Maximum `fanon` anonymous spend request payload length. -/
  anonReqBound : ℕ → ℕ
  /-- Maximum `fanon` anonymous spend reply payload length. -/
  anonRepBound : ℕ → ℕ

/-- Request domain predicate for `fanon`: payload bit-length at most `cfg.anonReqBound κ`. -/
@[expose] def actAnonReqDom (cfg : VOLEACTConfig) (κ : ℕ) (w : List Bool) : Bool :=
  decide (w.length ≤ cfg.anonReqBound κ)

/-- Reply domain predicate for `fanon`: payload bit-length at most `cfg.anonRepBound κ`. -/
@[expose] def actAnonRepDom (cfg : VOLEACTConfig) (κ : ℕ) (w : List Bool) : Bool :=
  decide (w.length ≤ cfg.anonRepBound κ)

/-- Named issuance request wire payload transmitted from client `i ≠ 0` to issuer `0`. -/
structure IssueReqWire (n : ℕ) : Type where
  /-- Requesting client index (`client ≠ 0`). -/
  client : Fin (n + 1)
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Positive credit amount `amt`. -/
  amt : ℕ
  /-- Client commitment `com`. -/
  com : List Bool
  /-- `fnizk` issuance proof `π`. -/
  proof : List Bool
  deriving DecidableEq, Repr

/-- Client-identity-free anonymous spend request payload transmitted over `fanon`. -/
structure SpendReqWire : Type where
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Revealed nullifier `nf` of the spent token. -/
  nf : List Bool
  /-- Public debit amount `d`. -/
  debit : ℕ
  /-- Commitment `c'` to the fresh change token. -/
  changeCom : List Bool
  /-- `fnizk` spend proof `π`. -/
  proof : List Bool
  deriving DecidableEq, Repr

/-- Binary wire encoding of `SpendReqWire` as a framed tuple `(ctx, nf, debit, changeCom, proof)`
using `encBits` (framed), `encBits` (framed), binary `encNat` (framed), `encBits` (framed), and
trailing unframed `proof : encBits`, paired with its total decoder `spendReqWireDecoder`. -/
dec_structure encSpendReqWire spendReqWireDecoder : SpendReqWire where
  ctx : Decoder.bits, nf : Decoder.bits, debit : Decoder.nat,
  changeCom : Decoder.bits, proof : Decoder.bits

/-- Binary wire encoding of an anonymous spend reply (`none` = rejected, `some (refund, sig)` =
accepted with issuer refund and certification signature). Encoded via `encSilentOption`: `none` is
the empty word `[]` (satisfying every `anonRepBound`), while `some (refund, sig)` prefixes a
`true` tag bit before framed binary `encNat` (`refund`) and trailing unframed `encBits` (`sig`). -/
abbrev encSpendRepWire : Option (ℕ × List Bool) ↪ List Bool :=
  encSilentOption (encProd encNat encBits)

/-- Total decoder for `encSpendRepWire`. -/
@[expose] def spendRepWireDecoder : Decoder encSpendRepWire :=
  Decoder.option (Decoder.pair Decoder.nat Decoder.bits)

/-! ### Client wallet notes, issuer replay-safe ledger, and phase records -/

/-- A live VOLE-ACT credential held in a client's local wallet, carrying `(id, nf, ctx, credit,
refund)`, commitment opening `opening`, commitment `com`, and issuer signature `sig` on
`Conservation.wordTag com refund`. -/
structure VOLEACTNote : Type where
  /-- Handle (`2 * reqId` on issuance, `2 * sid + 1` on spend). -/
  id : ℕ
  /-- Secret note nullifier `nf`. -/
  nf : List Bool
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Committed credit `t`. -/
  credit : ℕ
  /-- Separately granted issuer refund `x`. -/
  refund : ℕ
  /-- Commitment opening randomness `r`. -/
  opening : List Bool
  /-- Commitment `c = actCom cfg.toVOLEACTRelConfig κ ck nf ctx credit opening`. -/
  com : List Bool
  /-- Issuer signature `σ` certifying `Conservation.wordTag com refund`. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Effective balance authorized by a wallet note (`credit + refund`). -/
@[expose] def VOLEACTNote.balance (note : VOLEACTNote) : ℕ :=
  note.credit + note.refund

/-- Separate `(V4)` spend admissibility check on a wallet note, matching `ACTNote.canSpend`. -/
@[expose] def VOLEACTNote.canSpend (bound debit : ℕ) (note : VOLEACTNote) : Bool :=
  decide (debit < bound ∧ note.credit < bound ∧ note.refund < bound ∧
    debit ≤ note.balance ∧ note.balance - debit < bound)

/-- Look up a live wallet note matching `(noteId, ctx)` together with its index. -/
@[expose] def findVOLEACTNoteIdx (notes : List VOLEACTNote) (noteId : ℕ) (ctx : List Bool) :
    Option (VOLEACTNote × ℕ) :=
  notes.zipIdx.find? fun ⟨note, _⟩ => note.id == noteId && note.ctx == ctx

/-- Issuer's certified spend ledger entry for `(ctx, nf)`: caches the accepted `(debit, changeCom)`
and signed reply `(refund, sig)` so exact replays receive the cached reply while conflicting
double-spends reusing `(ctx, nf)` are rejected. -/
structure SpentRecord : Type where
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Consumed nullifier `nf`. -/
  nf : List Bool
  /-- Accepted public debit `debit`. -/
  debit : ℕ
  /-- Accepted change commitment `changeCom`. -/
  changeCom : List Bool
  /-- Issuer-chosen refund `refund`. -/
  refund : ℕ
  /-- Issuer signature on `Conservation.wordTag changeCom refund`. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Issuer's rejected spend tuple `(ctx, nf, debit, changeCom)`: once the honest issuer rejects a
pending spend via `spendRefund sid none`, exact replays of the same tuple are rejected without
creating new `.pending` entries, while fresh retries carrying a distinct `(debit, changeCom)`
remain admissible. -/
structure RejectedSpend : Type where
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Revealed nullifier `nf`. -/
  nf : List Bool
  /-- Rejected public debit `debit`. -/
  debit : ℕ
  /-- Rejected change commitment `changeCom`. -/
  changeCom : List Bool
  deriving DecidableEq, Repr

/-- Client-side lifecycle of an issuance request. -/
inductive ClientIssuePhase : Type
  | awaitProof (hProve : ℕ) (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool)
  | sentWire (ctx : List Bool) (amt : ℕ) (nf opening com proof : List Bool)
  | deliveredWire (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool)
  | finalized (noteId? : Option ℕ)
  deriving DecidableEq, Repr

/-- Client-side issuance entry indexed by `reqId`. -/
structure ClientIssueEntry (n : ℕ) : Type where
  /-- Requesting client (`i ≠ 0`). -/
  client : Fin (n + 1)
  /-- Current issuance phase. -/
  phase : ClientIssuePhase
  deriving DecidableEq, Repr

/-- Issuer-side lifecycle of a named issuance request. -/
inductive IssuerIssuePhase : Type
  | verifying (hVer : ℕ)
  | pending
  | decided (sig? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Issuer-side issuance entry indexed by `issuerIdx`. -/
structure IssuerIssueEntry (n : ℕ) : Type where
  /-- Corresponding client `reqId` for honest-client wire deliveries (`none` for corrupt
  injections). -/
  clientReqId : Option ℕ
  /-- Requesting client index. -/
  client : Fin (n + 1)
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Positive credit amount `amt`. -/
  amt : ℕ
  /-- Client commitment `com`. -/
  com : List Bool
  /-- Current verification/decision phase. -/
  phase : IssuerIssuePhase
  deriving DecidableEq, Repr

/-- Client-side lifecycle of an anonymous spend request. -/
inductive ClientSpendPhase : Type
  | awaitProof (hProve noteId : ℕ) (ctx : List Bool) (debit : ℕ) (oldNf newNf : List Bool)
      (newCredit : ℕ) (newOpening newCom : List Bool)
  | awaitReply (hAnon noteId : ℕ) (ctx : List Bool) (debit : ℕ) (newNf : List Bool)
      (newCredit : ℕ) (newOpening newCom : List Bool)
  | finalized (result? : Option ACTSpendResult)
  deriving DecidableEq, Repr

/-- Client-side spend entry indexed by `sid`. -/
structure ClientSpendEntry (n : ℕ) : Type where
  /-- Spending client (`i ≠ 0`). -/
  client : Fin (n + 1)
  /-- Current spend phase. -/
  phase : ClientSpendPhase
  deriving DecidableEq, Repr

/-- Metadata of an undecided anonymous spend entry shared across `.verifying`, `.queued`, and
`.pending` phases and dropped on `.decided`. -/
structure IssuerSpendData : Type where
  /-- Embedded `fanon` handle on which the issuer sends the spend reply. -/
  hAnon : ℕ
  /-- Application context `ctx`. -/
  ctx : List Bool
  /-- Revealed spent nullifier `nf`. -/
  nf : List Bool
  /-- Public debit amount `debit`. -/
  debit : ℕ
  /-- Fresh change-token commitment `changeCom`. -/
  changeCom : List Bool
  deriving DecidableEq, Repr

/-- Issuer-side lifecycle of an anonymous spend received over `fanon`. At most one entry per
`(ctx, nf)` is `.pending` at a time; verified concurrent entries for the same `(ctx, nf)` wait
in `.queued` until the active `.pending` entry is accepted (resolving all open entries for
`(ctx, nf)` in the same activation) or rejected (promoting the next `.queued` entry). -/
inductive IssuerSpendPhase : Type
  | verifying (hVer : ℕ) (data : IssuerSpendData)
  | queued (data : IssuerSpendData)
  | pending (data : IssuerSpendData)
  | decided (refund? : Option ℕ)
  deriving DecidableEq, Repr

/-- Extract the open `IssuerSpendData` from an undecided `IssuerSpendPhase` entry (`.verifying`,
`.queued`, or `.pending`), returning `none` on `.decided`. -/
@[expose] def IssuerSpendPhase.openData? : IssuerSpendPhase → Option IssuerSpendData
  | .verifying _ data | .queued data | .pending data => some data
  | .decided _ => none

/-- Combined protocol state of `voleACTHybrid cfg n`. -/
structure VOLEACTState (n : ℕ) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Static corruption set `C ⊆ Fin (n + 1)`. -/
  corrupt : Finset (Fin (n + 1))
  /-- Public commitment key sampled at initialization. -/
  ck : List Bool
  /-- Issuer verification key (`some pk` at `init` when `0 ∉ C`; set via `setCorruptPK` when
  `0 ∈ C`). -/
  issuerPK : Option (List Bool)
  /-- Issuer secret signing key (`some sk` iff `0 ∉ C`). -/
  issuerSK : Option (List Bool)
  /-- Embedded `fanon` anonymous request-reply channel state. -/
  anon : AnonState n
  /-- Client issuance entries indexed by `reqId`. -/
  clientIssues : List (ClientIssueEntry n) := []
  /-- Issuer issuance entries indexed by `issuerIdx`. -/
  issuerIssues : List (IssuerIssueEntry n) := []
  /-- Client spend entries indexed by `sid`. -/
  clientSpends : List (ClientSpendEntry n) := []
  /-- Issuer anonymous spend entries indexed by `issuerSid`. -/
  issuerSpends : List IssuerSpendPhase := []
  /-- `fanon` handles already polled by the honest issuer (ensures at-most-once ingestion). -/
  seenAnonHandles : List ℕ := []
  /-- Per-party local credential wallets. -/
  wallets : Fin (n + 1) → List VOLEACTNote := fun _ => []
  /-- Issuer certified spend ledger preventing double-spends and enabling idempotent replay. -/
  spentLedger : List SpentRecord := []
  /-- Issuer rejected spend tuples preventing post-rejection replay of exact rejected payloads. -/
  rejectedSpends : List RejectedSpend := []

/-- Look up an already-certified `SpentRecord` for `(ctx, nf)`. -/
@[expose] def VOLEACTState.findSpentRecord {n : ℕ} (ctx nf : List Bool) (s : VOLEACTState n) :
    Option SpentRecord :=
  s.spentLedger.find? fun r => r.ctx == ctx && r.nf == nf

/-- Whether `(ctx, nf, debit, changeCom)` has already been rejected by the honest issuer. -/
@[expose] def VOLEACTState.isRejectedSpend {n : ℕ} (ctx nf : List Bool) (debit : ℕ)
    (changeCom : List Bool) (s : VOLEACTState n) : Bool :=
  s.rejectedSpends.any fun r =>
    r.ctx == ctx && r.nf == nf && r.debit == debit && r.changeCom == changeCom

/-- List of `(ctx, nf)` nullifier pairs recorded in `s.spentLedger`. -/
@[expose] def VOLEACTState.spentNullifiers {n : ℕ} (s : VOLEACTState n) :
    List (List Bool × List Bool) :=
  s.spentLedger.map fun r => (r.ctx, r.nf)

/-- Reply selected from a recorded `SpentRecord`: the cached certified reply
`some (record.refund, record.sig)` when `(debit, changeCom)` match, and `none` otherwise. -/
@[expose] def spentReplyFor (record : SpentRecord) (debit : ℕ) (changeCom : List Bool) :
    Option (ℕ × List Bool) :=
  if record.debit == debit && record.changeCom == changeCom then
    some (record.refund, record.sig)
  else none

/-- Whether `s.issuerSpends` already holds a `.pending` spend entry for `(ctx, nf)`. -/
@[expose] def VOLEACTState.hasPendingNullifier {n : ℕ} (ctx nf : List Bool)
    (s : VOLEACTState n) : Bool :=
  s.issuerSpends.any fun
    | .pending d => d.ctx == ctx && d.nf == nf
    | _ => false

/-- Resolve every open (`.verifying`, `.queued`, or `.pending`) spend entry carrying
`(record.ctx, record.nf)`: answer each handle on `fanon` with
`spentReplyFor record d.debit d.changeCom` and mark the entry `.decided`. -/
@[expose] def resolveSpentEntries (cfg : VOLEACTConfig) {n : ℕ} (record : SpentRecord) :
    AnonState n → List IssuerSpendPhase → AnonState n × List IssuerSpendPhase
  | anon, [] => (anon, [])
  | anon, ph :: rest =>
    let step : AnonState n × IssuerSpendPhase :=
      match ph.openData? with
      | some d =>
        if d.ctx == record.ctx && d.nf == record.nf then
          let rep? := spentReplyFor record d.debit d.changeCom
          let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
            (.sendReply d.hAnon (encSpendRepWire rep?)) anon).2
          (anon', .decided (rep?.map Prod.fst))
        else (anon, ph)
      | none => (anon, ph)
    let tail := resolveSpentEntries cfg record step.1 rest
    (tail.1, step.2 :: tail.2)

/-- Resolve every open (`.verifying`, `.queued`, or `.pending`) spend entry carrying the exact
rejected tuple `rej = (ctx, nf, debit, changeCom)`: answer each handle on `fanon` with
`encSpendRepWire none` and mark the entry `.decided none`, leaving distinct `(debit, changeCom)`
retries untouched. -/
@[expose] def resolveRejectedEntries (cfg : VOLEACTConfig) {n : ℕ} (rej : RejectedSpend) :
    AnonState n → List IssuerSpendPhase → AnonState n × List IssuerSpendPhase
  | anon, [] => (anon, [])
  | anon, ph :: rest =>
    let step : AnonState n × IssuerSpendPhase :=
      match ph.openData? with
      | some d =>
        if d.ctx == rej.ctx && d.nf == rej.nf && d.debit == rej.debit &&
            d.changeCom == rej.changeCom then
          let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
            (.sendReply d.hAnon (encSpendRepWire none)) anon).2
          (anon', .decided none)
        else (anon, ph)
      | none => (anon, ph)
    let tail := resolveRejectedEntries cfg rej step.1 rest
    (tail.1, step.2 :: tail.2)

/-- Promote the first `.queued` spend entry carrying `(ctx, nf)` to `.pending`, leaving all other
entries unchanged. -/
@[expose] def promoteQueuedNullifier (ctx nf : List Bool) :
    List IssuerSpendPhase → List IssuerSpendPhase
  | [] => []
  | ph :: rest =>
    match ph with
    | .queued d =>
      if d.ctx == ctx && d.nf == nf then .pending d :: rest
      else ph :: promoteQueuedNullifier ctx nf rest
    | _ => ph :: promoteQueuedNullifier ctx nf rest

/-- Check whether `fanonOnInput ... 0 (.sendReply hAnon repWord) a` will accept `repWord` on handle
`hAnon` (reply fits in `actAnonRepDom`, handle exists, request is delivered, and unanswered). -/
@[expose] def fanonCanSendReply (cfg : VOLEACTConfig) {n : ℕ} (hAnon : ℕ) (repWord : List Bool)
    (a : AnonState n) : Bool :=
  actAnonRepDom cfg a.secParam repWord &&
    match a.entries[hAnon]? with
    | some e => e.reqDelivered && !e.reply.isSome
    | none => false

/-! ### Network ports and views -/

/-- Outer network queries of `voleACTHybrid`: public parameter access, named issuance transport
(including `readIssueReply` for corrupted-client and network observation of issuer decisions),
embedded `fanon` routing (`anon`), and asynchronous `fnizk`/`fanon` step scheduling. -/
inductive ACTNetQ (n : ℕ) : Type
  | getParams
  | setCorruptPK (pk : List Bool)
  | clientSendIssue (reqId : ℕ)
  | deliverIssueReq (reqId : ℕ)
  | corruptIssueReq (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) (com proof : List Bool)
  | issuerFinishVerifyIssue (issuerIdx : ℕ)
  | readIssueReply (issuerIdx : ℕ)
  | deliverIssueReply (reqId issuerIdx : ℕ) (corruptSig? : Option (List Bool))
  | clientSendSpend (sid : ℕ)
  | anon (q : RoutedNetQ (n + 1) AnonInput AnonBackQ)
  | issuerPollSpend
  | issuerFinishVerifySpend (issuerSid : ℕ)
  | clientFinishSpend (sid : ℕ)
  deriving DecidableEq, Repr

/-- Outer network replies of `voleACTHybrid`. -/
inductive ACTNetR (n : ℕ) : Type
  | params (ck : List Bool) (pk? : Option (List Bool))
  | issueWire (msg? : Option (IssueReqWire n))
  | issueReply (sig? : Option (Option (List Bool)))
  | anonReply (r : RoutedNetR AnonOutput AnonBackR)
  | ack
  deriving DecidableEq, Repr

/-- Full composed network query type of `voleACTProtocol` (outer `ACTNetQ` plus routed `fnizk`). -/
abbrev ACTFullNetQ (n : ℕ) : Type :=
  ACTNetQ n ⊕ RoutedNetQ (n + 1) NIZKInput NIZKBackQ

/-- Full composed network reply type of `voleACTProtocol`. -/
abbrev ACTFullNetR (n : ℕ) : Type :=
  ACTNetR n ⊕ RoutedNetR NIZKOutput NIZKBackR

/-- Next undecided named issuance request visible to issuer `0`. -/
@[expose] def VOLEACTState.nextPendingIssue {n : ℕ} (s : VOLEACTState n) : Option (ACTOutput n) :=
  s.issuerIssues.zipIdx.findSome? fun ⟨e, idx⟩ =>
    match e.phase with
    | .pending => some (.pendingIssue idx e.client e.ctx e.amt)
    | _ => none

/-- Next undecided anonymous spend request visible to issuer `0` (client-ID-free). -/
@[expose] def VOLEACTState.nextPendingSpend {n : ℕ} (s : VOLEACTState n) : Option (ACTOutput n) :=
  s.issuerSpends.zipIdx.findSome? fun ⟨ph, sid⟩ =>
    match ph with
    | .pending d => some (.pendingSpend sid d.ctx d.debit)
    | _ => none

/-! ### Protocol initialization and handlers -/

/-- Initialization of `voleACTHybrid cfg n` at `(κ, C)`: samples `ck ← cfg.com.keyGen κ`, and when
issuer `0 ∉ C` samples `(pk, sk) ← cfg.sig.keyGen κ`. -/
@[expose] def voleACTInit (cfg : VOLEACTConfig) (n κ : ℕ) (C : Finset (Fin (n + 1))) :
    ProbComp (VOLEACTState n) := do
  let ck ← cfg.com.keyGen κ
  if (0 : Fin (n + 1)) ∈ C then
    return
      { secParam := κ, corrupt := C, ck, issuerPK := none, issuerSK := none,
        anon := { secParam := κ } }
  else
    let keys ← cfg.sig.keyGen κ
    return
      { secParam := κ, corrupt := C, ck, issuerPK := some keys.1, issuerSK := some keys.2,
        anon := { secParam := κ } }

/-- Party-port activation of `voleACTHybrid cfg n` on `(i, x)`. -/
@[expose] def voleACTOnInput (cfg : VOLEACTConfig) {n : ℕ} (i : Fin (n + 1)) (x : ACTInput) :
    StateT (VOLEACTState n) (ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput))
      (Option (ACTOutput n)) := fun s =>
  if i = 0 then
    match x with
    | .pollPendingIssue => pure (s.nextPendingIssue, s)
    | .issueDecide idx accept =>
      match s.issuerIssues[idx]? with
      | some e =>
        match e.phase with
        | .pending =>
          if accept then
            match s.issuerSK with
            | some sk => do
              let σ ← ProbOracleComp.sample (cfg.sig.sign sk (Conservation.wordTag e.com 0))
              let e' := { e with phase := .decided (some σ) }
              return (none, { s with issuerIssues := s.issuerIssues.set idx e' })
            | none => pure (none, s)
          else
            let e' := { e with phase := .decided none }
            pure (none, { s with issuerIssues := s.issuerIssues.set idx e' })
        | _ => pure (none, s)
      | none => pure (none, s)
    | .pollPendingSpend => pure (s.nextPendingSpend, s)
    | .spendRefund sid refund? =>
      match s.issuerSpends[sid]? with
      | some (.pending d) =>
        match s.findSpentRecord d.ctx d.nf with
        | some record =>
          let rep? := spentReplyFor record d.debit d.changeCom
          let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
            (.sendReply d.hAnon (encSpendRepWire rep?)) s.anon).2
          pure (none, { s with
            anon := anon'
            issuerSpends := s.issuerSpends.set sid (.decided (rep?.map Prod.fst)) })
        | none =>
          if s.isRejectedSpend d.ctx d.nf d.debit d.changeCom then
            let anon₁ := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
              (.sendReply d.hAnon (encSpendRepWire none)) s.anon).2
            let rej : RejectedSpend :=
              { ctx := d.ctx, nf := d.nf, debit := d.debit, changeCom := d.changeCom }
            let spends₁ := s.issuerSpends.set sid (.decided none)
            let res := resolveRejectedEntries cfg rej anon₁ spends₁
            pure (none, { s with
              anon := res.1
              issuerSpends := promoteQueuedNullifier d.ctx d.nf res.2 })
          else
            match refund? with
            | none =>
              let anon₁ := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                (.sendReply d.hAnon (encSpendRepWire none)) s.anon).2
              let rej : RejectedSpend :=
                { ctx := d.ctx, nf := d.nf, debit := d.debit, changeCom := d.changeCom }
              let spends₁ := s.issuerSpends.set sid (.decided none)
              let res := resolveRejectedEntries cfg rej anon₁ spends₁
              pure (none, { s with
                anon := res.1
                issuerSpends := promoteQueuedNullifier d.ctx d.nf res.2
                rejectedSpends := rej :: s.rejectedSpends })
            | some r =>
              if decide (r < cfg.maxCredit s.secParam) then
                match s.issuerSK with
                | some sk => do
                  let σ' ← ProbOracleComp.sample
                    (cfg.sig.sign sk (Conservation.wordTag d.changeCom r))
                  let repWord := encSpendRepWire (some (r, σ'))
                  return if fanonCanSendReply cfg d.hAnon repWord s.anon then
                    let anon₁ := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                      (.sendReply d.hAnon repWord) s.anon).2
                    let record : SpentRecord :=
                      { ctx := d.ctx, nf := d.nf, debit := d.debit, changeCom := d.changeCom,
                        refund := r, sig := σ' }
                    let spends₁ := s.issuerSpends.set sid (.decided (some r))
                    let res := resolveSpentEntries cfg record anon₁ spends₁
                    (none, { s with
                      anon := res.1
                      issuerSpends := res.2
                      spentLedger := record :: s.spentLedger })
                  else (none, s)
                | none => pure (none, s)
              else pure (none, s)
      | _ => pure (none, s)
    | _ => pure (none, s)
  else
    match x with
    | .issueReq ctx amt =>
      if decide (ctx.length ≤ cfg.ctxBound s.secParam) &&
          decide (1 ≤ amt ∧ amt < cfg.maxCredit s.secParam) then do
        let nf ← ProbOracleComp.sample (cfg.nullifierSample s.secParam)
        let r ← ProbOracleComp.sample (cfg.com.openSample s.secParam)
        let c := actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf ctx amt r
        let stmtW := encActNIZKStmt (s.ck, .issue ⟨ctx, c, amt⟩)
        let witW := encProofWitness (.issue ⟨nf, r⟩)
        let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
          (i, .prove stmtW witW)
        return match out with
          | some (.proveHandle hProve) =>
            let reqId := s.clientIssues.length
            let entry : ClientIssueEntry n :=
              { client := i, phase := .awaitProof hProve ctx amt nf r c }
            (some (.issueId reqId), { s with clientIssues := s.clientIssues ++ [entry] })
          | _ => (none, s)
      else pure (none, s)
    | .pollIssue reqId =>
      pure (match s.clientIssues[reqId]? with
        | some { client, phase := .finalized nid? } =>
          if client == i then some (.issueResult nid?) else none
        | _ => none, s)
    | .spendReq noteId ctx debit =>
      if decide (ctx.length ≤ cfg.ctxBound s.secParam) then
        match s.issuerPK, findVOLEACTNoteIdx (s.wallets i) noteId ctx with
        | some pk, some (old, _) =>
          if old.canSpend (cfg.maxCredit s.secParam) debit then do
            let nf' ← ProbOracleComp.sample (cfg.nullifierSample s.secParam)
            let r' ← ProbOracleComp.sample (cfg.com.openSample s.secParam)
            let t' := old.balance - debit
            let c' := actCom cfg.toVOLEACTRelConfig s.secParam s.ck nf' ctx t' r'
            let stmtW := encActNIZKStmt (s.ck, .spend ⟨pk, ctx, old.nf, debit, c'⟩)
            let witW := encProofWitness
              (.spend ⟨old.credit, old.opening, old.refund, old.sig, nf', t', r'⟩)
            let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
              (i, .prove stmtW witW)
            return match out with
              | some (.proveHandle hProve) =>
                let sid := s.clientSpends.length
                let entry : ClientSpendEntry n :=
                  { client := i,
                    phase := .awaitProof hProve noteId ctx debit old.nf nf' t' r' c' }
                (some (.spendId sid), { s with clientSpends := s.clientSpends ++ [entry] })
              | _ => (none, s)
          else pure (none, s)
        | _, _ => pure (none, s)
      else pure (none, s)
    | .pollSpend sid =>
      pure (match s.clientSpends[sid]? with
        | some { client, phase := .finalized res? } =>
          if client == i then some (.spendResult res?) else none
        | _ => none, s)
    | _ => pure (none, s)

/-- Helper finalizing a client issuance entry `reqId` upon receiving reply `sig?`. -/
@[expose] def settleClientIssue (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) (reqId : ℕ)
    (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ) (nf opening com : List Bool)
    (sig? : Option (List Bool)) : VOLEACTState n :=
  match s.issuerPK, sig? with
  | some pk, some σ =>
    if cfg.sig.verify pk (Conservation.wordTag com 0) σ then
      let nid := 2 * reqId
      let note : VOLEACTNote :=
        { id := nid, nf, ctx, credit := amt, refund := 0, opening, com, sig := σ }
      { s with
        clientIssues := s.clientIssues.set reqId { client, phase := .finalized (some nid) }
        wallets := Function.update s.wallets client (note :: s.wallets client) }
    else
      { s with clientIssues := s.clientIssues.set reqId { client, phase := .finalized none } }
  | _, _ =>
    { s with clientIssues := s.clientIssues.set reqId { client, phase := .finalized none } }

/-- Helper finalizing a client spend entry `sid` upon receiving anonymous reply `rep?`. -/
@[expose] def settleClientSpend (cfg : VOLEACTConfig) {n : ℕ} (s : VOLEACTState n) (sid : ℕ)
    (client : Fin (n + 1)) (noteId : ℕ) (ctx : List Bool) (newNf : List Bool)
    (newCredit : ℕ) (newOpening newCom : List Bool) (rep? : Option (ℕ × List Bool)) :
    VOLEACTState n :=
  match s.issuerPK, rep?, findVOLEACTNoteIdx (s.wallets client) noteId ctx with
  | some pk, some (r, σ'), some (_, idx) =>
    if decide (r < cfg.maxCredit s.secParam) &&
        cfg.sig.verify pk (Conservation.wordTag newCom r) σ' then
      let nid := 2 * sid + 1
      let newNote : VOLEACTNote :=
        { id := nid, nf := newNf, ctx, credit := newCredit, refund := r,
          opening := newOpening, com := newCom, sig := σ' }
      { s with
        clientSpends := s.clientSpends.set sid { client, phase := .finalized (some ⟨nid, r⟩) }
        wallets := Function.update s.wallets client ((s.wallets client).set idx newNote) }
    else
      { s with clientSpends := s.clientSpends.set sid { client, phase := .finalized none } }
  | _, _, _ =>
    { s with clientSpends := s.clientSpends.set sid { client, phase := .finalized none } }

/-- Network-port activation of `voleACTHybrid cfg n`. Uses `s.corrupt` as the single corruption
set, ingests each issuance `reqId` and each `fanon` handle `hAnon` at most once, replays cached
`SpentRecord` replies for exact replays while rejecting conflicting nullifier reuses, and exposes
issuer issuance decisions through `readIssueReply`. Every branch makes at most one `fnizk`
subroutine call and zero private coin draws. -/
@[expose] def voleACTOnNet (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n) :
    StateT (VOLEACTState n) (ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput))
      (ACTNetR n) := fun s =>
  match q with
  | .getParams => pure (.params s.ck s.issuerPK, s)
  | .setCorruptPK pk =>
    pure (.ack,
      if (0 : Fin (n + 1)) ∈ s.corrupt ∧ s.issuerPK.isNone then
        { s with issuerPK := some pk }
      else s)
  | .clientSendIssue reqId =>
    match s.clientIssues[reqId]? with
    | some { client, phase := .awaitProof hProve ctx amt nf opening com } => do
      let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (client, .pollProof hProve)
      return match out with
        | some (.proof π) =>
          let e' : ClientIssueEntry n :=
            { client, phase := .sentWire ctx amt nf opening com π }
          (.issueWire (some ⟨client, ctx, amt, com, π⟩),
            { s with clientIssues := s.clientIssues.set reqId e' })
        | _ => (.issueWire none, s)
    | _ => pure (.issueWire none, s)
  | .deliverIssueReq reqId =>
    if (0 : Fin (n + 1)) ∉ s.corrupt then
      match s.clientIssues[reqId]? with
      | some { client, phase := .sentWire ctx amt nf opening com π } => do
        let stmtW := encActNIZKStmt (s.ck, .issue ⟨ctx, com, amt⟩)
        let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
          (0, .verify stmtW π)
        return match out with
          | some (.verifyHandle hVer) =>
            let ce' : ClientIssueEntry n :=
              { client, phase := .deliveredWire ctx amt nf opening com }
            let ie : IssuerIssueEntry n :=
              { clientReqId := some reqId, client, ctx, amt, com, phase := .verifying hVer }
            (.ack, { s with
              clientIssues := s.clientIssues.set reqId ce'
              issuerIssues := s.issuerIssues ++ [ie] })
          | _ => (.ack, s)
      | _ => pure (.ack, s)
    else pure (.ack, s)
  | .corruptIssueReq client ctx amt com π =>
    if (0 : Fin (n + 1)) ∉ s.corrupt ∧ client ∈ s.corrupt ∧ client ≠ 0 ∧
        ctx.length ≤ cfg.ctxBound s.secParam ∧ 1 ≤ amt ∧ amt < cfg.maxCredit s.secParam then do
      let stmtW := encActNIZKStmt (s.ck, .issue ⟨ctx, com, amt⟩)
      let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (0, .verify stmtW π)
      return match out with
        | some (.verifyHandle hVer) =>
          let ie : IssuerIssueEntry n :=
            { clientReqId := none, client, ctx, amt, com, phase := .verifying hVer }
          (.ack, { s with issuerIssues := s.issuerIssues ++ [ie] })
        | _ => (.ack, s)
    else pure (.ack, s)
  | .issuerFinishVerifyIssue idx =>
    match s.issuerIssues[idx]? with
    | some e =>
      match e.phase with
      | .verifying hVer => do
        let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
          (0, .pollVerify hVer)
        return match out with
          | some (.verified true) =>
            (.ack, { s with issuerIssues := s.issuerIssues.set idx { e with phase := .pending } })
          | some (.verified false) =>
            (.ack,
              { s with issuerIssues := s.issuerIssues.set idx { e with phase := .decided none } })
          | _ => (.ack, s)
      | _ => pure (.ack, s)
    | none => pure (.ack, s)
  | .readIssueReply issuerIdx =>
    pure (match s.issuerIssues[issuerIdx]? with
      | some { phase := .decided sig?, .. } => .issueReply (some sig?)
      | _ => .issueReply none, s)
  | .deliverIssueReply reqId issuerIdx corruptSig? =>
    pure (.ack, match s.clientIssues[reqId]? with
      | some { client, phase := .sentWire ctx amt nf opening com _ } =>
        if (0 : Fin (n + 1)) ∈ s.corrupt then
          settleClientIssue cfg s reqId client ctx amt nf opening com corruptSig?
        else s
      | some { client, phase := .deliveredWire ctx amt nf opening com } =>
        if (0 : Fin (n + 1)) ∈ s.corrupt then
          settleClientIssue cfg s reqId client ctx amt nf opening com corruptSig?
        else
          match s.issuerIssues[issuerIdx]? with
          | some { clientReqId := some rid, phase := .decided sig?, .. } =>
            if rid = reqId then
              settleClientIssue cfg s reqId client ctx amt nf opening com sig?
            else s
          | _ => s
      | _ => s)
  | .clientSendSpend sid =>
    match s.clientSpends[sid]? with
    | some { client, phase := .awaitProof hProve noteId ctx debit oldNf newNf newC newO newCom } =>
      do
        let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
          (client, .pollProof hProve)
        return match out with
          | some (.proof π) =>
            let payload := encSpendReqWire ⟨ctx, oldNf, debit, newCom, π⟩
            let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) client
              (.sendReq payload) s.anon
            match res.1 with
            | some (.handle hAnon) =>
              let e' : ClientSpendEntry n :=
                { client, phase := .awaitReply hAnon noteId ctx debit newNf newC newO newCom }
              (.ack, { s with anon := res.2, clientSpends := s.clientSpends.set sid e' })
            | _ => (.ack, { s with anon := res.2 })
          | _ => (.ack, s)
    | _ => pure (.ack, s)
  | .anon qAnon =>
    let res := routedPure s.corrupt (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg))
      fanonOnBackdoor qAnon s.anon
    pure (.anonReply res.1, { s with anon := res.2 })
  | .issuerPollSpend =>
    if (0 : Fin (n + 1)) ∉ s.corrupt then
      match s.issuerPK with
      | some pk =>
        let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0 .pollReq s.anon
        match res.1 with
        | some (.req hAnon payload) =>
          if s.seenAnonHandles.contains hAnon then
            pure (.ack, { s with anon := res.2 })
          else
            let w := spendReqWireDecoder.decode payload
            if decide (encSpendReqWire w = payload ∧ w.ctx.length ≤ cfg.ctxBound s.secParam ∧
                w.debit < cfg.maxCredit s.secParam) then
              match s.findSpentRecord w.ctx w.nf with
              | some record =>
                let repWord := encSpendRepWire (spentReplyFor record w.debit w.changeCom)
                let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                  (.sendReply hAnon repWord) res.2).2
                pure (.ack, { s with anon := anon', seenAnonHandles := hAnon :: s.seenAnonHandles })
              | none =>
                if s.isRejectedSpend w.ctx w.nf w.debit w.changeCom then
                  let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                    (.sendReply hAnon (encSpendRepWire none)) res.2).2
                  pure (.ack, { s with
                    anon := anon', seenAnonHandles := hAnon :: s.seenAnonHandles })
                else do
                  let stmtW := encActNIZKStmt (s.ck, .spend ⟨pk, w.ctx, w.nf, w.debit, w.changeCom⟩)
                  let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
                    (0, .verify stmtW w.proof)
                  return match out with
                    | some (.verifyHandle hVer) =>
                      let sp := IssuerSpendPhase.verifying hVer
                        ⟨hAnon, w.ctx, w.nf, w.debit, w.changeCom⟩
                      (.ack, { s with
                        anon := res.2
                        seenAnonHandles := hAnon :: s.seenAnonHandles
                        issuerSpends := s.issuerSpends ++ [sp] })
                    | _ =>
                      let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                        (.sendReply hAnon (encSpendRepWire none)) res.2).2
                      (.ack, { s with
                        anon := anon', seenAnonHandles := hAnon :: s.seenAnonHandles })
            else
              let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                (.sendReply hAnon (encSpendRepWire none)) res.2).2
              pure (.ack, { s with anon := anon', seenAnonHandles := hAnon :: s.seenAnonHandles })
        | _ => pure (.ack, { s with anon := res.2 })
      | none => pure (.ack, s)
    else pure (.ack, s)
  | .issuerFinishVerifySpend sid =>
    match s.issuerSpends[sid]? with
    | some (.verifying hVer d) => do
      let out ← ProbOracleComp.query (spec := partySpec (n + 1) NIZKInput NIZKOutput)
        (0, .pollVerify hVer)
      return match out with
        | some (.verified true) =>
          match s.findSpentRecord d.ctx d.nf with
          | none =>
            if s.isRejectedSpend d.ctx d.nf d.debit d.changeCom then
              let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
                (.sendReply d.hAnon (encSpendRepWire none)) s.anon).2
              (.ack, { s with
                anon := anon', issuerSpends := s.issuerSpends.set sid (.decided none) })
            else
              let nextPh :=
                if s.hasPendingNullifier d.ctx d.nf then
                  IssuerSpendPhase.queued d
                else
                  IssuerSpendPhase.pending d
              (.ack, { s with issuerSpends := s.issuerSpends.set sid nextPh })
          | some record =>
            let rep? := spentReplyFor record d.debit d.changeCom
            let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
              (.sendReply d.hAnon (encSpendRepWire rep?)) s.anon).2
            (.ack, { s with
              anon := anon'
              issuerSpends := s.issuerSpends.set sid (.decided (rep?.map Prod.fst)) })
        | some (.verified false) =>
          let anon' := (fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) 0
            (.sendReply d.hAnon (encSpendRepWire none)) s.anon).2
          (.ack, { s with
            anon := anon', issuerSpends := s.issuerSpends.set sid (.decided none) })
        | _ => (.ack, s)
    | _ => pure (.ack, s)
  | .clientFinishSpend sid =>
    pure (.ack, match s.clientSpends[sid]? with
      | some { client, phase := .awaitReply hAnon noteId ctx _ newNf newC newO newCom } =>
        let res := fanonOnInput (actAnonReqDom cfg) (actAnonRepDom cfg) client
          (.pollReply hAnon) s.anon
        match res.1 with
        | some (.reply repWord) =>
          let rep? := spendRepWireDecoder.decode repWord
          let repValid? := if encSpendRepWire rep? = repWord then rep? else none
          settleClientSpend cfg { s with anon := res.2 } sid client noteId ctx newNf newC
            newO newCom repValid?
        | _ => { s with anon := res.2 }
      | _ => s)

/-- The VOLE-ACT hybrid protocol over embedded `fanon` and replaceable `fnizk`. -/
@[expose] def voleACTHybrid (cfg : VOLEACTConfig) (n : ℕ) :
    HybridProtocol (n + 1) ACTInput (ACTOutput n) (ACTNetQ n) (ACTNetR n) NIZKInput NIZKOutput :=
  fun κ C => {
    State := VOLEACTState n
    init := voleACTInit cfg n κ C
    handle
      | .inl (i, x) => fun s =>
        if s.secParam = κ then (voleACTOnInput cfg i x).run s else pure (none, s)
      | .inr q => fun s =>
        if s.secParam = κ then (voleACTOnNet cfg q).run s else pure (.ack, s) }

/-- Composed `(n + 1)`-party VOLE-ACT protocol wired to `fnizk` via `UC.compose`. -/
@[expose] def voleACTProtocol (cfg : VOLEACTConfig) (n : ℕ) :
    Protocol (n + 1) ACTInput (ACTOutput n) (ACTFullNetQ n) (ACTFullNetR n) :=
  compose (voleACTHybrid cfg n)
    (fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol

/-! ### Pointwise and polynomial call budgets -/

private theorem isQB_sample_bind {Query α β : Type} {spec : Query → Type} {m k : ℕ}
    {p : ProbComp α} (hp : p.IsQueryBounded m) {f : α → ProbOracleComp spec β}
    (hf : ∀ a, OracleComp.IsQueryBounded (f a) k) :
    OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) p >>= f) (m + k) :=
  (Machine.isQueryBounded_sample hp).bind hf

private theorem isQB_query_pure {Query β : Type} {spec : Query → Type}
    (q : Query) (f : spec q → β) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := spec) q >>= fun a => pure (f a)) 1 :=
  (OracleComp.IsCostBounded.query (Sum.inr q)).bind_pure

private theorem voleACTOnInput_isQB (cfg : VOLEACTConfig) {n κ tOpen tSign tNf : ℕ}
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf)
    (i : Fin (n + 1)) (x : ACTInput) (s : VOLEACTState n) (hsec : s.secParam = κ) :
    OracleComp.IsQueryBounded ((voleACTOnInput cfg i x).run s) (tNf + tOpen + tSign + 1) := by
  have hsign1 : ∀ sk msg (g : List Bool → Option (ACTOutput n) × VOLEACTState n),
      OracleComp.IsQueryBounded
        ((ProbOracleComp.sample (cfg.sig.sign sk msg) >>= fun σ => pure (g σ)) :
          ProbOracleComp (partySpec (n + 1) NIZKInput NIZKOutput)
            (Option (ACTOutput n) × VOLEACTState n))
        (tNf + tOpen + tSign + 1) :=
    fun sk msg g =>
      (isQB_sample_bind (hsign sk msg) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  have hclient : ∀ (f : List Bool → List Bool → ProbOracleComp
      (partySpec (n + 1) NIZKInput NIZKOutput) (Option (ACTOutput n) × VOLEACTState n)),
      (∀ nf r, OracleComp.IsQueryBounded (f nf r) 1) →
      OracleComp.IsQueryBounded
        (ProbOracleComp.sample (cfg.nullifierSample s.secParam) >>= fun nf =>
          ProbOracleComp.sample (cfg.com.openSample s.secParam) >>= f nf)
        (tNf + tOpen + tSign + 1) := fun f hf => by
    rw [hsec]
    exact (isQB_sample_bind hnull fun nf =>
      isQB_sample_bind hopen fun r => hf nf r).mono (by omega)
  dsimp only [voleACTOnInput, StateT.run]
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> cases x
  all_goals repeat' (first
    | exact .pure _ _
    | exact hsign1 _ _ _
    | exact hclient _ fun _ _ => isQB_query_pure _ _
    | split)

private theorem voleACTOnNet_isQB (cfg : VOLEACTConfig) {n : ℕ} (q : ACTNetQ n)
    (s : VOLEACTState n) : OracleComp.IsQueryBounded ((voleACTOnNet cfg q).run s) 1 := by
  dsimp only [voleACTOnNet, StateT.run]
  cases q
  all_goals repeat' (first | exact .pure _ 1 | exact isQB_query_pure _ _ | split)

/-- Pointwise-at-`(κ, C)` call budget for `voleACTHybrid cfg n κ C`: init makes at most
`tCk + tKg` private coin samples, and every activation makes at most `tNf + tOpen + tSign + 1`
calls (`≤ max (tCk + tKg) (tNf + tOpen + tSign + 1)`), without requiring polynomial schedules
across all `κ`. -/
theorem voleACTHybrid_isBounded_at (cfg : VOLEACTConfig) (n κ tCk tKg tOpen tSign tNf : ℕ)
    (C : Finset (Fin (n + 1)))
    (hck : (cfg.com.keyGen κ).IsQueryBounded tCk)
    (hkg : (cfg.sig.keyGen κ).IsQueryBounded tKg)
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf) :
    (voleACTHybrid cfg n κ C).IsBounded (max (tCk + tKg) (tNf + tOpen + tSign + 1)) := by
  have hinit : (voleACTInit cfg n κ C).IsQueryBounded (tCk + tKg) := by
    dsimp only [voleACTInit]
    refine hck.bind fun _ => ?_
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ tKg
    · exact hkg.bind_pure
  refine ⟨hinit.mono (le_max_left _ _), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | qNet <;> dsimp only [voleACTHybrid, StateT.run] <;> split_ifs with hsec
  · exact (voleACTOnInput_isQB cfg hopen hsign hnull i x s hsec).mono (le_max_right _ _)
  · exact OracleComp.IsCostBounded.pure _ _
  · exact (voleACTOnNet_isQB cfg qNet s).mono (by omega)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Pointwise-at-`(κ, C)` call budget for `voleACTProtocol cfg n κ C`: composing `voleACTHybrid`
with `0`-call `fnizk` adds `1` forwarded subroutine-network step. -/
theorem voleACTProtocol_isBounded_at (cfg : VOLEACTConfig) (n κ tCk tKg tOpen tSign tNf : ℕ)
    (C : Finset (Fin (n + 1)))
    (hck : (cfg.com.keyGen κ).IsQueryBounded tCk)
    (hkg : (cfg.sig.keyGen κ).IsQueryBounded tKg)
    (hopen : (cfg.com.openSample κ).IsQueryBounded tOpen)
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded tSign)
    (hnull : (cfg.nullifierSample κ).IsQueryBounded tNf) :
    (voleACTProtocol cfg n κ C).IsBounded
      (max (tCk + tKg) (tNf + tOpen + tSign + 1) + 1) := by
  have hfn : ((fnizk n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
      cfg.proofBound).toProtocol κ C).IsBounded 0 := by
    simpa only [Polynomial.eval_zero] using
      fnizk_polyBounded n (actNIZKRel cfg.toVOLEACTRelConfig) cfg.stmtBound cfg.witBound
        cfg.proofBound κ C
  have hc := (isBounded_hybridWrap (NQ := RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
    (NR := RoutedNetR NIZKOutput NIZKBackR)
    (voleACTHybrid_isBounded_at cfg n κ tCk tKg tOpen tSign tNf C hck hkg hopen hsign hnull)).comp
    (isBounded_routeCorrupt C hfn)
  exact hc.mono (by omega)

/-- `voleACTHybrid cfg n` has polynomial total call budget
`pCom + pOpen + pSigKey + Polynomial.C cSign + pNf + 1` whenever the commitment and signature key
generators, commitment opening sampler, and nullifier sampler have polynomial sample budgets
`pCom`, `pOpen`, `pSigKey`, and `pNf`, and `cfg.sig.sign` has a constant coin bound `cSign`
uniform over all `(sk, msg)` and `κ` (private coin draws and `fnizk` calls both count; every
party and network activation makes at most `1` call to `fnizk`). -/
theorem voleACTHybrid_polyBounded (cfg : VOLEACTConfig) (n : ℕ)
    {pCom pOpen pSigKey pNf : Polynomial ℕ} {cSign : ℕ}
    (hcomKey : ∀ κ, (cfg.com.keyGen κ).IsQueryBounded (pCom.eval κ))
    (hopen : ∀ κ, (cfg.com.openSample κ).IsQueryBounded (pOpen.eval κ))
    (hsigKey : ∀ κ, (cfg.sig.keyGen κ).IsQueryBounded (pSigKey.eval κ))
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded cSign)
    (hnull : ∀ κ, (cfg.nullifierSample κ).IsQueryBounded (pNf.eval κ)) :
    (voleACTHybrid cfg n).PolyBounded
      (pCom + pOpen + pSigKey + Polynomial.C cSign + pNf + 1) := fun κ C =>
  (voleACTHybrid_isBounded_at cfg n κ (pCom.eval κ) (pSigKey.eval κ) (pOpen.eval κ) cSign
    (pNf.eval κ) C (hcomKey κ) (hsigKey κ) (hopen κ) hsign (hnull κ)).mono (by
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one]
      omega)

/-- `voleACTProtocol cfg n` has polynomial total call budget
`pCom + pOpen + pSigKey + Polynomial.C cSign + pNf + 2`, assuming a constant coin bound `cSign` on
`cfg.sig.sign` uniform over all `(sk, msg)` and `κ`. -/
theorem voleACTProtocol_polyBounded (cfg : VOLEACTConfig) (n : ℕ)
    {pCom pOpen pSigKey pNf : Polynomial ℕ} {cSign : ℕ}
    (hcomKey : ∀ κ, (cfg.com.keyGen κ).IsQueryBounded (pCom.eval κ))
    (hopen : ∀ κ, (cfg.com.openSample κ).IsQueryBounded (pOpen.eval κ))
    (hsigKey : ∀ κ, (cfg.sig.keyGen κ).IsQueryBounded (pSigKey.eval κ))
    (hsign : ∀ sk msg, (cfg.sig.sign sk msg).IsQueryBounded cSign)
    (hnull : ∀ κ, (cfg.nullifierSample κ).IsQueryBounded (pNf.eval κ)) :
    (voleACTProtocol cfg n).PolyBounded
      (pCom + pOpen + pSigKey + Polynomial.C cSign + pNf + 2) := fun κ C =>
  (voleACTProtocol_isBounded_at cfg n κ (pCom.eval κ) (pSigKey.eval κ) (pOpen.eval κ) cSign
    (pNf.eval κ) C (hcomKey κ) (hsigKey κ) (hopen κ) hsign (hnull κ)).mono (by
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_ofNat]
      omega)

end Cslib.Crypto.Protocols.UC.VOLEACT
