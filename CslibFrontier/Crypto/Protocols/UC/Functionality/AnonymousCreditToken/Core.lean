/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
import CslibFrontier.Foundations.Data.List.ZipIdxFind

/-!
# Core Ideal UC Anonymous Credit Token Functionality (`fact`)

This module defines the typed interface, note-faithful `(V4)` state machine, conservation
invariants, and immediate spend-view invariance theorems for an `(n + 1)`-party ideal anonymous
credit token functionality `fact` in the pull-based, static-corruption UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. Binary `WordPort` presentations and the
uniform strict-PPT certificate live in
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/PPT.lean`.

Party `0 : Fin (n + 1)` is the **Issuer** and parties `1..n` (`i ≠ 0`) are **Clients**. The
functionality is parameterized by a strict credit range bound `maxCredit : ℕ → ℕ` (modeling the
`(V4)` bound `< maxCredit κ` of [VOLEACT2026], formalized in `ACTMQ.NoteInRange` /
`ACTMQ.requestInRange` in `CslibFrontier/Crypto/Protocols/AnonymousToken/ACTMQ.lean`) and a
context-length bound `ctxBound : ℕ → ℕ`.

On accepted operations with fresh note identifiers, the ideal functionality models the reference's
positive issuance, separate credit/refund bounds, and conservation arithmetic
(`CslibFrontier/Crypto/Protocols/AnonymousToken/Credit.lean`,
`CslibFrontier/Crypto/Protocols/AnonymousToken/ACTMQ.lean`, and
`CslibFrontier/Crypto/Protocols/AnonymousToken/IssuerBridge.lean`). It abstracts away public
nullifiers, change commitments, and the issuer policy's internal state, and splits decision from
delivery:

* **Per-credential live notes & pooled corrupt ownership:** `ACTState.notes` stores live (unspent)
  `ACTNote n` records `(id, owner, credit, refund, ctx)` with effective balance `credit + refund`
  (cf. `Credit.Note` in `CslibFrontier/Crypto/Protocols/AnonymousToken/Credit.lean`). `actOwnerOf`
  maps honest client `i ∉ C` to `some i` and pools all corrupted clients (`i ∈ C`) under `none`, so
  out-of-band credential sharing among corrupt clients is modeled directly while `ACTState.noteOf`
  distinguishes absence of a credential (`none`) from a live note with zero balance.
* **Named positive `Issue`:** client `i ≠ 0` submits `issueReq ctx amt` with
  `ctx.length ≤ ctxBound κ` and strictly positive grant `1 ≤ amt ∧ amt < maxCredit κ` (cf.
  `IssuerBridge.acceptDraftIssue` in
  `CslibFrontier/Crypto/Protocols/AnonymousToken/IssuerBridge.lean`). Issuer `0` observes
  `(reqId, i, ctx, amt)` and responds with `issueDecide reqId accept`; the adversary finalizes via
  `deliverIssue reqId` (`ACTState.settleIssue`), minting a fresh note
  `{ id := 2 * reqId, owner, credit := amt, refund := 0, ctx }` and returning `some (2 * reqId)` to
  the requesting client on `pollIssue`.
* **Anonymous single-use `Spend` with immediate issuer-acceptance burn and separate `(V4)` bounds:**
  client `i ≠ 0` submits `spendReq noteId ctx debit` referencing a live, delivered note owned in
  `ctx`. Admissibility checks `ACTNote.canSpend` (`debit < maxCredit κ`, `old.credit < maxCredit κ`,
  `old.refund < maxCredit κ`, `debit ≤ old.balance`, and `old.balance - debit < maxCredit κ`),
  enforcing `(V4)` on `newCredit` and `refund` **separately** (so at `maxCredit κ = 16`,
  `newCredit = 15` and `refund = 1` both fit even though `newCredit + refund = 16`). Admissible
  requests open an anonymous handle `sid` revealing only `(sid, ctx, debit)` -- never `i`, `noteId`,
  or underlying `(credit, refund)`. Issuer `0` answers `spendRefund sid refund?` (`some r` with
  `r < maxCredit κ`, or `none` to reject); an out-of-range refund leaves the request pending. On
  issuer acceptance `spendRefund sid (some r)`, `ACTState.acceptSpend` atomically verifies the note
  is still live, checks `canSpend` and `r < maxCredit κ`, replaces the old note in place with an
  undelivered change note `{ id := 2 * sid + 1, owner, credit := old.balance - debit, refund := r,
  ctx, delivered := false }`, updates `totalGranted`/`totalSpent`, moves `sid` to
  `.decided (some r) ctx debit`, and immediately resolves all other `.pending` spends targeting the
  consumed `noteId` to `.finalized none` via `resolveConflictingSpends`. Thus issuer `0` can never
  approve two spends of the same note, observe stale pending spends after a burn, or be
  refund-shopped across withheld deliveries. Backdoor `deliverSpend sid` (`ACTState.settleSpend`)
  only delivers client-side visibility of the pre-minted change note (setting `delivered := true`)
  and records `some ⟨2 * sid + 1, r⟩` for client-only `pollSpend` (or finalizes `none` on
  rejected spends).

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fact (n : N) (maxCredit ctxBound : N -> N)                 |
| Parties: 0 (Issuer), i != 0 : Fin (n + 1) (Clients). Static C captured at init |
|          to pool corrupt client notes under owner := none (honest -> some i).  |
| State:   secParam := kappa, corrupt := C, totalGranted := 0, totalSpent := 0,  |
|          issueReqs := [], spendReqs := [], notes := [].                        |
+--------------------------------------------------------------------------------+
| Issuer 0 -- ACTInput.pollPendingIssue / issueDecide / pollPendingSpend /       |
|             spendRefund:                                                       |
|   pollPendingIssue:       return some (.pendingIssue reqId client ctx amt) for |
|     first .pending entry; none if none.  (Non-consuming until decided.)        |
|   issueDecide reqId acc:  if issueReqs[reqId]? is .pending, move to .decided.  |
|   pollPendingSpend:       return some (.pendingSpend sid ctx debit) for first  |
|     .pending spend (client/noteId/balance stripped); none if none.             |
|   spendRefund sid r?:     if r? is none or some r < maxCredit k and            |
|     spendReqs[sid]? is .pending noteId ctx debit: call acceptSpend             |
|     (if some r, old live/delivered at (owner, ctx), canSpend: replace note     |
|      with undelivered id := 2 * sid + 1, credit := old.balance - debit,        |
|      refund := r, totalGranted += r, totalSpent += debit, set .decided, and    |
|      reject all other .pending spends on noteId to .finalized none;            |
|      if none: set .decided none without burning; else finalize sid to none).   |
|     (issueDecide and spendRefund return none.)                                 |
+--------------------------------------------------------------------------------+
| Client i != 0 -- ACTInput.issueReq / pollIssue / spendReq / pollSpend:         |
|   issueReq ctx amt:       if |ctx| <= ctxBound k && 1 <= amt < maxCredit k,    |
|     append .pending at reqId, return some (.issueId reqId); else none.         |
|   pollIssue reqId:        if issueReqs[reqId]? = .finalized nid? with          |
|     client == i, return some (.issueResult nid?); else none.  (Non-consuming.) |
|   spendReq nid ctx debit: if |ctx| <= ctxBound k, noteOf i nid ctx = some note |
|     and note.canSpend (maxCredit k) debit, append .pending at sid, return      |
|     some (.spendId sid); else none.                                            |
|   pollSpend sid:          if spendReqs[sid]? = .finalized res? with            |
|     client == i, return some (.spendResult res?); else none.  (Non-consuming.) |
+--------------------------------------------------------------------------------+
| Backdoor -- ACTBackQ.poll / deliverIssue reqId / deliverSpend sid:             |
|   poll:               return .snapshot openIssueViews openSpendViews           |
|     (openSpendViews exposes only sid, ctx, debit, decision).                   |
|   deliverIssue reqId: if issueReqs[reqId]? is .decided, call settleIssue       |
|     (if accept && 1 <= amt < maxCredit k: mint id := 2 * reqId,                |
|      credit := amt, refund := 0, totalGranted += amt; else finalize to none).  |
|   deliverSpend sid:   if spendReqs[sid]? is .decided r? ctx debit, call        |
|     settleSpend (if some r and undelivered change note 2 * sid + 1 exists:     |
|      mark delivered := true and finalize to some (2 * sid + 1, r);             |
|      else finalize to none).                                                   |
|     Both deliver commands return .ack.                                         |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* *Pull handles, immediate burn with deferred change delivery, and non-consuming polling.* Clients
  synchronously receive handles (`issueId reqId`, `spendId sid`) and poll `pollIssue` / `pollSpend`
  (client-gated and non-consuming, comparing the requesting client `i` against the entry's `client`
  even when corrupted clients share `owner := none`). Issuer `0` pulls one undecided request at a
  time (`pollPendingIssue`, `pollPendingSpend`) and decides (`issueDecide`, `spendRefund`). Note
  consumption, `totalSpent`/`totalGranted` accounting, and conflicting-spend rejection happen
  atomically at issuer acceptance (`spendRefund sid (some r)` via `ACTState.acceptSpend`), matching
  nullifier-burn semantics; backdoor `deliverSpend` defers only client-side delivery/spendability
  of the replacement change note (`delivered := true`).
* *Immediate spend anonymity vs. named issuance.* `ACTIssueView` and `.pendingIssue` reveal
  `(reqId, client, ctx, amt)`, whereas `ACTSpendView` and `.pendingSpend` strip `client`, `noteId`,
  and `(credit, refund)` (`factOnBackdoor_poll_mapSpendPrivate`,
  `factOnInput_zero_pollPendingSpend_mapSpendPrivate`,
  `factOnInput_zero_spendRefund_none_mapSpendPrivate`,
  `factOnInput_spendReq_swap_views`). Handle counts/ordering remain backdoor-visible.
* *Static corruption pooling (`actOwnerOf`).* `fact` captures `corrupt := C` at `init` so honest
  client `i ∉ C` has `owner := some i` while all corrupt clients share `owner := none`, directly
  modeling credential pooling among corrupted clients.
* *Out-of-range issuer refund & conservation.* On `ACTInput.spendRefund sid (some r)` with
  `r ≥ maxCredit s.secParam`, `factOnInput` is a no-op (leaving the request `.pending`). Accepted
  `settleIssue` and `acceptSpend` updates preserve `totalSpent + totalOutstanding = totalGranted`
  and all `(V4)` bounds (`ACTState.Inv`) at every step, including before `deliverSpend`.
* *Call-bounded & no built-in liveness.* `fact` uses zero oracle calls (`fact_polyBounded`; local
  runtime and `WordPort` strict-PPT bounds live in `PPT.lean`), and delivery is adversary-scheduled.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem mentioning `fact` depends on `ACTSpendResult`, `ACTInput`, `ACTOutput`, `ACTIssueView`,
`ACTSpendView`, `ACTBackQ`, `ACTBackR`, `ACTNote`, `ACTState`, `actOwnerOf`, `ACTNote.canSpend`,
`findACTNoteIdx`, `findUndeliveredACTNoteIdx`, `ACTState.noteOf`, `resolveConflictingSpends`,
`ACTState.settleIssue`, `ACTState.acceptSpend`, `ACTState.settleSpend`, `factOnInput`,
`factOnBackdoor`, and `fact` below (plus
`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/PPT.lean` for word ports and
strict-PPT bounds), together with any realizing theorem's `Profile` and companion completeness
guarantee.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ACTSpendResult`, `Cslib.Crypto.Protocols.UC.ACTInput`,
  `Cslib.Crypto.Protocols.UC.ACTOutput`, `Cslib.Crypto.Protocols.UC.ACTIssueView`,
  `Cslib.Crypto.Protocols.UC.ACTSpendView`, `Cslib.Crypto.Protocols.UC.ACTBackQ`,
  `Cslib.Crypto.Protocols.UC.ACTBackR`: typed party and backdoor ports.
* `Cslib.Crypto.Protocols.UC.ACTIssuePhase`, `Cslib.Crypto.Protocols.UC.ACTIssueEntry`,
  `Cslib.Crypto.Protocols.UC.ACTSpendPhase`, `Cslib.Crypto.Protocols.UC.ACTSpendEntry`,
  `Cslib.Crypto.Protocols.UC.ACTNote`, `Cslib.Crypto.Protocols.UC.ACTState`: state types,
  per-credential note helpers (`actOwnerOf`, `ACTNote.balance`, `ACTNote.InRange`,
  `ACTNote.canSpend`, `findACTNoteIdx`, `findUndeliveredACTNoteIdx`, `ACTState.noteOf`,
  `ACTState.totalOutstanding`), and `ACTState.Inv`.
* `Cslib.Crypto.Protocols.UC.resolveConflictingSpends`,
  `Cslib.Crypto.Protocols.UC.ACTState.settleIssue`,
  `Cslib.Crypto.Protocols.UC.ACTState.acceptSpend`,
  `Cslib.Crypto.Protocols.UC.ACTState.settleSpend`,
  `Cslib.Crypto.Protocols.UC.factOnInput`, `Cslib.Crypto.Protocols.UC.factOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.fact`: deterministic transitions and ideal functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.fact_polyBounded`: zero oracle call budget per activation (counting
  oracle calls only, not local runtime; see `PPT.lean` for strict-PPT certificates).
* `Cslib.Crypto.Protocols.UC.ACTState.inv_init`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.onInput`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.spent_le_granted`,
  `Cslib.Crypto.Protocols.UC.ACTState.Inv.spendRefund_consumes_note`: exact credit conservation
  (`totalSpent + totalOutstanding = totalGranted`), separate `(V4)` range preservation on every
  live note, unique note handles, and immediate single-use consumption + conflicting-spend
  resolution at issuer acceptance across all transitions and static corruption sets `C`.
* `Cslib.Crypto.Protocols.UC.factOnBackdoor_poll_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_zero_pollPendingSpend_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_zero_spendRefund_none_mapSpendPrivate`,
  `Cslib.Crypto.Protocols.UC.factOnInput_spendReq_swap_views`: equality of the immediate backdoor
  and issuer spend views under private client/note relabelings (which relabel spend entries only,
  not the ledger) and matched admissible spend submissions; handle ordering, counts, request IDs,
  `ctx`, `debit`, decisions, and named issuances in backdoor snapshots remain fixed or visible.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and delayed
  output conventions.
* [*VOLE-ACT*][VOLEACT2026]: anonymous credit token issuance (`T_init ≥ 1`), single-use spending,
  separate `(V4)` credit/refund range bounds, and credit conservation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Interface and state types -/

/-- Receipt returned to the spending client when a spend settles: the freshly minted change note
handle `noteId` and the issuer-granted `refund`. -/
structure ACTSpendResult : Type where
  /-- Unique handle of the replacement change note created by this spend. -/
  noteId : ℕ
  /-- Refund granted by issuer `0` and bound into the replacement note. -/
  refund : ℕ
  deriving DecidableEq, Repr

/-- Party inputs to `fact`. Clients (`i ≠ 0`) submit `issueReq`, `pollIssue`, `spendReq`, and
`pollSpend`; issuer `0` submits `pollPendingIssue`, `issueDecide`, `pollPendingSpend`, and
`spendRefund`. -/
inductive ACTInput : Type
  | issueReq (ctx : List Bool) (amt : ℕ)
  | pollIssue (reqId : ℕ)
  | spendReq (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
  | pollSpend (sid : ℕ)
  | pollPendingIssue
  | issueDecide (reqId : ℕ) (accept : Bool)
  | pollPendingSpend
  | spendRefund (sid : ℕ) (refund? : Option ℕ)
  deriving DecidableEq, Repr

/-- Party outputs of `fact`. `pendingSpend` reveals only `(sid, ctx, debit)` -- never client
identity `i`, note handle `noteId`, or note credit/refund fields. -/
inductive ACTOutput (n : ℕ) : Type
  | issueId (reqId : ℕ)
  | issueResult (noteId? : Option ℕ)
  | spendId (sid : ℕ)
  | spendResult (result? : Option ACTSpendResult)
  | pendingIssue (reqId : ℕ) (client : Fin (n + 1)) (ctx : List Bool) (amt : ℕ)
  | pendingSpend (sid : ℕ) (ctx : List Bool) (debit : ℕ)
  deriving DecidableEq, Repr

/-- Backdoor view of an unfinalized named issuance request. -/
structure ACTIssueView (n : ℕ) : Type where
  /-- Sequential request handle. -/
  reqId : ℕ
  /-- Requesting client index (issuance is non-anonymous). -/
  client : Fin (n + 1)
  /-- Application context bits. -/
  ctx : List Bool
  /-- Requested positive credit amount. -/
  amt : ℕ
  /-- Issuer `0`'s decision (`none` if still pending). -/
  decision : Option Bool
  deriving DecidableEq, Repr

/-- Backdoor view of an unfinalized anonymous spend request (strips client index, note handle, and
underlying note credit/refund amounts). -/
structure ACTSpendView : Type where
  /-- Sequential anonymous spend handle. -/
  sid : ℕ
  /-- Application context bits. -/
  ctx : List Bool
  /-- Requested debit amount. -/
  debit : ℕ
  /-- Issuer `0`'s refund decision (`none` if pending, `some refund?` once decided). -/
  decision : Option (Option ℕ)
  deriving DecidableEq, Repr

/-- Backdoor queries to `fact`. -/
inductive ACTBackQ : Type
  | poll
  | deliverIssue (reqId : ℕ)
  | deliverSpend (sid : ℕ)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fact`. -/
inductive ACTBackR (n : ℕ) : Type
  | snapshot (issues : List (ACTIssueView n)) (spends : List ACTSpendView)
  | ack
  deriving DecidableEq, Repr

/-- Lifecycle phase of an issuance request. Dropping `ctx` and `amt` upon finalization releases
their encoded bits inside `ACTState.issueReqs`. -/
inductive ACTIssuePhase : Type
  | pending (ctx : List Bool) (amt : ℕ)
  | decided (accept : Bool) (ctx : List Bool) (amt : ℕ)
  | finalized (noteId? : Option ℕ)
  deriving DecidableEq, Repr

/-- Issuance entry stored at index `reqId` of `ACTState.issueReqs`. `phase` comes first so it is
framed inside `ACTIssueEntry`. -/
structure ACTIssueEntry (n : ℕ) : Type where
  /-- Current phase of the issuance request. -/
  phase : ACTIssuePhase
  /-- Originating client index. -/
  client : Fin (n + 1)
  deriving DecidableEq, Repr

/-- Lifecycle phase of an anonymous spend request. Dropping `noteId` at issuer decision and
dropping `ctx` and `debit` upon finalization releases their encoded bits inside
`ACTState.spendReqs`. -/
inductive ACTSpendPhase : Type
  | pending (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
  | decided (refund? : Option ℕ) (ctx : List Bool) (debit : ℕ)
  | finalized (result? : Option ACTSpendResult)
  deriving DecidableEq, Repr

/-- Spend entry stored at index `sid` of `ACTState.spendReqs`. `phase` comes first so it is framed
inside `ACTSpendEntry`. -/
structure ACTSpendEntry (n : ℕ) : Type where
  /-- Current phase of the spend request. -/
  phase : ACTSpendPhase
  /-- Originating client index (never leaked on `pollPendingSpend` or backdoor `poll`). -/
  client : Fin (n + 1)
  deriving DecidableEq, Repr

/-- Per-credential note matching `Credit.Note` in
`CslibFrontier/Crypto/Protocols/AnonymousToken/Credit.lean`. `owner = some i` identifies honest
client `i ∉ C`; `owner = none` is the shared corrupt-client pool (`i ∈ C`). Its effective balance
is `credit + refund`, while `(V4)` bounds `credit` and `refund` separately. `delivered = true`
marks a live, client-spendable note; `delivered = false` marks a spend-replacement change note
minted at issuer acceptance whose delivery to the client is still pending `deliverSpend`.
`delivered` is placed last (unframed, constant width `1`) and `id`, `owner`, `credit`, `refund`,
and `ctx` carry equal framing weight. -/
structure ACTNote (n : ℕ) : Type where
  /-- Unique opaque credential handle (`2 * reqId` for issued notes, `2 * sid + 1` for
  spend-replacement notes). -/
  id : ℕ
  /-- Credential owner (`some i` for honest client `i`, `none` for pooled corrupt clients). -/
  owner : Option (Fin (n + 1))
  /-- Committed credit `t` carried by the note. -/
  credit : ℕ
  /-- Separately granted issuer refund `x` certified with the note. -/
  refund : ℕ
  /-- Application context bound into the note. -/
  ctx : List Bool
  /-- Whether the note has been delivered to the client and is spendable. -/
  delivered : Bool := true
  deriving DecidableEq, Repr

/-- Private state of `fact`. `notes` is placed last so its framing weight is strictly smaller than
`phase` inside `issueReqs` and `spendReqs`. -/
structure ACTState (n : ℕ) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Static corruption set `C ⊆ Fin (n + 1)`. -/
  corrupt : Finset (Fin (n + 1))
  /-- Cumulative granted credit (accepted issuances plus accepted spend refunds). -/
  totalGranted : ℕ := 0
  /-- Cumulative debited credit across accepted spends. -/
  totalSpent : ℕ := 0
  /-- Issuance entries indexed by `reqId : ℕ`. -/
  issueReqs : List (ACTIssueEntry n) := []
  /-- Spend entries indexed by `sid : ℕ`. -/
  spendReqs : List (ACTSpendEntry n) := []
  /-- Live (unspent) credentials (`delivered = true`) and pre-minted undelivered spend-change notes
  (`delivered = false`, awaiting `deliverSpend`) per honest client (`some i`) and pooled corrupt
  bucket (`none`). -/
  notes : List (ACTNote n) := []
  deriving DecidableEq

/-! ### Note ledger and view helpers -/

/-- Map party `i` to its credential-ownership bucket: `none` for corrupted clients (pooled so
corrupt clients can share credentials out of band), and `some i` for honest clients. -/
@[expose] def actOwnerOf {n : ℕ} (corrupt : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    Option (Fin (n + 1)) :=
  if i ∈ corrupt then none else some i

/-- Effective credit authorized by a note: `credit + refund`, matching `Credit.Note.balance`. -/
@[expose] def ACTNote.balance {n : ℕ} (note : ACTNote n) : ℕ :=
  note.credit + note.refund

/-- Separate `(V4)` credit and refund range predicate on a live note (`credit < bound` and
`refund < bound`), matching `ACTMQ.NoteInRange`. -/
@[expose] def ACTNote.InRange {n : ℕ} (bound : ℕ) (note : ACTNote n) : Prop :=
  note.credit < bound ∧ note.refund < bound

/-- `(V4)` pre-refund spend admissibility check on a live note: `debit < bound`, `credit < bound`,
`refund < bound`, `debit ≤ credit + refund`, and `credit + refund - debit < bound`, matching
`ACTMQ.requestInRange` and `IssuerBridge.DraftSpendRequest.withinRange`. -/
@[expose] def ACTNote.canSpend {n : ℕ} (bound debit : ℕ) (note : ACTNote n) : Bool :=
  decide (debit < bound ∧ note.credit < bound ∧ note.refund < bound ∧
    debit ≤ note.balance ∧ note.balance - debit < bound)

/-- Look up a live (delivered) note matching `(noteId, owner, ctx)` together with its index in
`notes`. -/
@[expose] def findACTNoteIdx {n : ℕ} (notes : List (ACTNote n)) (noteId : ℕ)
    (owner : Option (Fin (n + 1))) (ctx : List Bool) : Option (ACTNote n × ℕ) :=
  notes.zipIdx.find? fun ⟨note, _⟩ =>
    note.delivered && note.id == noteId && note.owner == owner && note.ctx == ctx

/-- A successful `findACTNoteIdx` lookup points to a matching delivered note at index `idx` of
`notes`. -/
theorem findACTNoteIdx_eq_some_spec {n : ℕ} {notes : List (ACTNote n)} {noteId : ℕ}
    {owner : Option (Fin (n + 1))} {ctx : List Bool} {old : ACTNote n} {idx : ℕ}
    (h : findACTNoteIdx notes noteId owner ctx = some (old, idx)) :
    notes[idx]? = some old ∧ old.delivered = true ∧ old.id = noteId ∧
      old.owner = owner ∧ old.ctx = ctx := by
  obtain ⟨hlt, hget, hpred⟩ := Cslib.List.spec_of_find?_zipIdx_eq_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact ⟨List.getElem?_eq_some_iff.2 ⟨hlt, hget⟩,
    hpred.1.1.1, hpred.1.1.2, hpred.1.2, hpred.2⟩

/-- Look up an undelivered spend-replacement change note with handle `noteId` together with its
index in `notes`. -/
@[expose] def findUndeliveredACTNoteIdx {n : ℕ} (notes : List (ACTNote n)) (noteId : ℕ) :
    Option (ACTNote n × ℕ) :=
  notes.zipIdx.find? fun ⟨note, _⟩ => !note.delivered && note.id == noteId

/-- A successful `findUndeliveredACTNoteIdx` lookup points to an undelivered note with handle
`noteId` at index `idx` of `notes`. -/
theorem findUndeliveredACTNoteIdx_eq_some_spec {n : ℕ} {notes : List (ACTNote n)} {noteId : ℕ}
    {chg : ACTNote n} {idx : ℕ}
    (h : findUndeliveredACTNoteIdx notes noteId = some (chg, idx)) :
    notes[idx]? = some chg ∧ chg.delivered = false ∧ chg.id = noteId := by
  obtain ⟨hlt, hget, hpred⟩ := Cslib.List.spec_of_find?_zipIdx_eq_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpred
  exact ⟨List.getElem?_eq_some_iff.2 ⟨hlt, hget⟩, hpred.1, hpred.2⟩

/-- Immediately reject every remaining `.pending` spend entry targeting a consumed `noteId` to
`.finalized none`, leaving all other entries untouched. -/
@[expose] def resolveConflictingSpends {n : ℕ} (spendReqs : List (ACTSpendEntry n))
    (noteId : ℕ) : List (ACTSpendEntry n) :=
  spendReqs.map fun e =>
    match e.phase with
    | .pending nid _ _ => if nid == noteId then ⟨.finalized none, e.client⟩ else e
    | _ => e

/-- Look up the live note with handle `noteId` owned by client `i` in context `ctx`. Returns `none`
when no matching live credential exists, distinguishing absence from a zero-balance note. -/
@[expose] def ACTState.noteOf {n : ℕ} (s : ACTState n) (i : Fin (n + 1)) (noteId : ℕ)
    (ctx : List Bool) : Option (ACTNote n) :=
  (findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt i) ctx).map Prod.fst

/-- Total outstanding credit (`credit + refund`) across all notes (including undelivered change
notes awaiting `deliverSpend`), matching `Credit.Ledger.outstanding`. -/
@[expose] def ACTState.totalOutstanding {n : ℕ} (s : ACTState n) : ℕ :=
  (s.notes.map ACTNote.balance).sum

/-- Relabel the private note handle stored in a pending spend phase. -/
@[expose] def ACTSpendPhase.mapNoteId (fNote : ℕ → ℕ) : ACTSpendPhase → ACTSpendPhase
  | .pending nid ctx debit => .pending (fNote nid) ctx debit
  | .decided r? ctx debit => .decided r? ctx debit
  | .finalized res? => .finalized res?

/-- Relabel private client indices and note handles on `spendReqs` only (neither field is exposed
by backdoor `poll` or issuer `pollPendingSpend`). -/
@[expose] def ACTState.mapSpendPrivate {n : ℕ} (fClient : Fin (n + 1) → Fin (n + 1))
    (fNote : ℕ → ℕ) (s : ACTState n) : ACTState n :=
  { s with spendReqs := s.spendReqs.map fun e =>
      { phase := e.phase.mapNoteId fNote, client := fClient e.client } }

/-- Unfinalized issuance views visible on the backdoor. -/
@[expose] def ACTState.openIssueViews {n : ℕ} (s : ACTState n) : List (ACTIssueView n) :=
  s.issueReqs.zipIdx.filterMap fun ⟨e, reqId⟩ =>
    match e.phase with
    | .pending ctx amt => some { reqId, client := e.client, ctx, amt, decision := none }
    | .decided acc ctx amt => some { reqId, client := e.client, ctx, amt, decision := some acc }
    | .finalized _ => none

/-- Unfinalized anonymous spend views visible on the backdoor (no client IDs, note IDs, or note
credit/refund fields). -/
@[expose] def ACTState.openSpendViews {n : ℕ} (s : ACTState n) : List ACTSpendView :=
  s.spendReqs.zipIdx.filterMap fun ⟨e, sid⟩ =>
    match e.phase with
    | .pending _ ctx debit => some { sid, ctx, debit, decision := none }
    | .decided r? ctx debit => some { sid, ctx, debit, decision := some r? }
    | .finalized _ => none

/-- Next undecided issuance request visible to issuer `0`. -/
@[expose] def ACTState.nextPendingIssue {n : ℕ} (s : ACTState n) : Option (ACTOutput n) :=
  s.issueReqs.zipIdx.findSome? fun ⟨e, reqId⟩ =>
    match e.phase with
    | .pending ctx amt => some (.pendingIssue reqId e.client ctx amt)
    | _ => none

/-- Next undecided anonymous spend request visible to issuer `0` (no client ID, note ID, or note
credit/refund fields). -/
@[expose] def ACTState.nextPendingSpend {n : ℕ} (s : ACTState n) : Option (ACTOutput n) :=
  s.spendReqs.zipIdx.findSome? fun ⟨e, sid⟩ =>
    match e.phase with
    | .pending _ ctx debit => some (.pendingSpend sid ctx debit)
    | _ => none

/-! ### Transitions and ideal functionality -/

/-- Issuer `0` acceptance/rejection step for pending spend `sid` of `client` targeting
`(noteId, ctx, debit)` with decision `refund?`:
- `refund? = none`: move `sid` to `.decided none ctx debit` without burning `noteId`;
- `refund? = some r`: atomically verify `noteId` is still live (`delivered = true`) for
  `(owner, ctx)` and satisfies `(V4)` range checks (`ACTNote.canSpend` and
  `r < maxCredit s.secParam`); if so, replace `noteId` in `notes` with an undelivered change note
  `{ id := 2 * sid + 1, owner, credit := old.balance - debit, refund := r, ctx,
  delivered := false }`, increment `totalGranted`/`totalSpent`, move `sid` to
  `.decided (some r) ctx debit`, and reject all remaining `.pending` spends on `noteId` to
  `.finalized none` via `resolveConflictingSpends`; otherwise finalize `sid` directly to `none`.
Shared directly by `factOnInput` and `PPT.lean`. -/
@[expose] def ACTState.acceptSpend {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) (sid : ℕ)
    (client : Fin (n + 1)) (refund? : Option ℕ) (noteId : ℕ) (ctx : List Bool) (debit : ℕ) :
    ACTState n :=
  match refund? with
  | none => { s with spendReqs := s.spendReqs.set sid ⟨.decided none ctx debit, client⟩ }
  | some r =>
    match findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt client) ctx with
    | some (old, idx) =>
      if old.canSpend (maxCredit s.secParam) debit && decide (r < maxCredit s.secParam) then
        let nid := 2 * sid + 1
        let newNote : ACTNote n :=
          { id := nid, owner := actOwnerOf s.corrupt client,
            credit := old.balance - debit, refund := r, ctx, delivered := false }
        let reqs' := s.spendReqs.set sid ⟨.decided (some r) ctx debit, client⟩
        { s with
          totalGranted := s.totalGranted + r
          totalSpent := s.totalSpent + debit
          spendReqs := resolveConflictingSpends reqs' noteId
          notes := s.notes.set idx newNote }
      else { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, client⟩ }
    | none => { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, client⟩ }

/-- Deterministic party-port step of `fact`. Issuance requires positive grants
`1 ≤ amt ∧ amt < maxCredit κ`, spending requires a live delivered note matching `(noteId, owner,
ctx)` satisfying `ACTNote.canSpend`, and issuer acceptance (`spendRefund sid (some r)`) atomically
consumes `noteId` and resolves conflicting pending spends via `ACTState.acceptSpend`. -/
@[expose] def factOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (i : Fin (n + 1)) (x : ACTInput)
    (s : ACTState n) : Option (ACTOutput n) × ACTState n :=
  if i = 0 then
    match x with
    | .pollPendingIssue => (s.nextPendingIssue, s)
    | .issueDecide reqId accept =>
      match s.issueReqs[reqId]? with
      | some { phase := .pending ctx amt, client } =>
        let e' : ACTIssueEntry n := { phase := .decided accept ctx amt, client }
        (none, { s with issueReqs := s.issueReqs.set reqId e' })
      | _ => (none, s)
    | .pollPendingSpend => (s.nextPendingSpend, s)
    | .spendRefund sid refund? =>
      let ok := match refund? with
        | none => true
        | some r => decide (r < maxCredit s.secParam)
      if ok then
        match s.spendReqs[sid]? with
        | some { phase := .pending noteId ctx debit, client } =>
          (none, s.acceptSpend maxCredit sid client refund? noteId ctx debit)
        | _ => (none, s)
      else (none, s)
    | _ => (none, s)
  else
    match x with
    | .issueReq ctx amt =>
      if decide (ctx.length ≤ ctxBound s.secParam) &&
          decide (1 ≤ amt ∧ amt < maxCredit s.secParam) then
        (some (.issueId s.issueReqs.length),
          { s with issueReqs := s.issueReqs ++ [{ phase := .pending ctx amt, client := i }] })
      else (none, s)
    | .pollIssue reqId =>
      match s.issueReqs[reqId]? with
      | some { phase := .finalized nid?, client } =>
        if client == i then (some (.issueResult nid?), s) else (none, s)
      | _ => (none, s)
    | .spendReq noteId ctx debit =>
      if decide (ctx.length ≤ ctxBound s.secParam) then
        match s.noteOf i noteId ctx with
        | some note =>
          if note.canSpend (maxCredit s.secParam) debit then
            (some (.spendId s.spendReqs.length),
              { s with spendReqs := s.spendReqs ++
                [{ phase := .pending noteId ctx debit, client := i }] })
          else (none, s)
        | none => (none, s)
      else (none, s)
    | .pollSpend sid =>
      match s.spendReqs[sid]? with
      | some { phase := .finalized res?, client } =>
        if client == i then (some (.spendResult res?), s) else (none, s)
      | _ => (none, s)
    | _ => (none, s)

/-- Settle a decided issuance entry `reqId` of `client` for `(accept, ctx, amt)`: mint a fresh live
note `{ id := 2 * reqId, owner, credit := amt, refund := 0, ctx, delivered := true }`, add `amt`
to `totalGranted`, and finalize `reqId` to `some (2 * reqId)` when `accept` and
`1 ≤ amt ∧ amt < maxCredit s.secParam` hold; otherwise finalize `reqId` to `none`. Shared directly
by `factOnBackdoor` and `PPT.lean`. -/
@[expose] def ACTState.settleIssue {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) (reqId : ℕ)
    (client : Fin (n + 1)) (accept : Bool) (ctx : List Bool) (amt : ℕ) : ACTState n :=
  if accept && decide (1 ≤ amt ∧ amt < maxCredit s.secParam) then
    let nid := 2 * reqId
    let note : ACTNote n :=
      { id := nid, owner := actOwnerOf s.corrupt client, credit := amt, refund := 0, ctx,
        delivered := true }
    { s with
      totalGranted := s.totalGranted + amt
      issueReqs := s.issueReqs.set reqId ⟨.finalized (some nid), client⟩
      notes := note :: s.notes }
  else { s with issueReqs := s.issueReqs.set reqId ⟨.finalized none, client⟩ }

/-- Deliver a decided spend entry `sid` of `client` with decision `refund?`: when `refund? = none`,
finalize `sid` to `none`; when `refund? = some r`, locate the undelivered change note
`2 * sid + 1` minted at issuer acceptance, mark it `delivered := true` (making it client-spendable),
and finalize `sid` to `some ⟨2 * sid + 1, r⟩` (or finalize to `none` if absent). Shared directly by
`factOnBackdoor` and `PPT.lean`. -/
@[expose] def ACTState.settleSpend {n : ℕ} (s : ACTState n) (sid : ℕ)
    (client : Fin (n + 1)) (refund? : Option ℕ) : ACTState n :=
  match refund? with
  | none => { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, client⟩ }
  | some r =>
    let nid := 2 * sid + 1
    match findUndeliveredACTNoteIdx s.notes nid with
    | some (chg, idx) =>
      { s with
        spendReqs := s.spendReqs.set sid ⟨.finalized (some ⟨nid, r⟩), client⟩
        notes := s.notes.set idx { chg with delivered := true } }
    | none => { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, client⟩ }

/-- Deterministic backdoor step of `fact`. `deliverIssue` delegates decided entries to
`ACTState.settleIssue`, and `deliverSpend` delegates decided entries to `ACTState.settleSpend`. -/
@[expose] def factOnBackdoor {n : ℕ} (maxCredit : ℕ → ℕ) (q : ACTBackQ) (s : ACTState n) :
    ACTBackR n × ACTState n :=
  match q with
  | .poll => (.snapshot s.openIssueViews s.openSpendViews, s)
  | .deliverIssue reqId =>
    match s.issueReqs[reqId]? with
    | some { phase := .decided accept ctx amt, client } =>
      (.ack, s.settleIssue maxCredit reqId client accept ctx amt)
    | _ => (.ack, s)
  | .deliverSpend sid =>
    match s.spendReqs[sid]? with
    | some { phase := .decided refund? _ _, client } =>
      (.ack, s.settleSpend sid client refund?)
    | _ => (.ack, s)

/-- Ideal `(n + 1)`-party Anonymous Credit Token functionality `fact`. Party `0` is the Issuer and
parties `1..n` are Clients. -/
@[expose] def fact (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTState n
  init κ C := pure { secParam := κ, corrupt := C }
  onInput i x s := pure (factOnInput maxCredit ctxBound i x s)
  onBackdoor q s := pure (factOnBackdoor maxCredit q s)

/-- `fact` is deterministic and makes `0` imported oracle calls per activation. -/
theorem fact_polyBounded (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    (fact n maxCredit ctxBound).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Credit conservation, `(V4)` range, and single-use consumption invariant -/

private theorem sum_map_set {α : Type} (f : α → ℕ) (l : List α) {idx : ℕ} {old new : α}
    (h : l[idx]? = some old) :
    ((l.set idx new).map f).sum + f old = (l.map f).sum + f new := by
  induction l generalizing idx with
  | nil => simp at h
  | cons a rest ih =>
    cases idx with
    | zero =>
      obtain rfl : a = old := Option.some.inj h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ idx =>
      have := ih h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

private theorem not_mem_set_of_nodup {α : Type} {l : List α} {idx : ℕ} {old new : α}
    (hnd : l.Nodup) (hget : l[idx]? = some old) (hne : new ≠ old) :
    old ∉ l.set idx new := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  rw [List.mem_iff_getElem]
  rintro ⟨j, hj, hjeq⟩
  rw [List.length_set] at hj
  rcases eq_or_ne j idx with rfl | hji
  · exact hne (by simpa [hlt] using hjeq)
  · rw [List.getElem_set_ne (Ne.symm hji)] at hjeq
    exact hji ((List.Nodup.getElem_inj_iff hnd).mp hjeq)

private theorem getElem?_append_of_eq_some {α : Type} {l xs : List α} {idx : ℕ} {e : α}
    (h : l[idx]? = some e) : (l ++ xs)[idx]? = some e := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

private theorem entry_prop_preserved_of_set {α : Type*} {P : α → Prop} {l : List α} {idx k : ℕ}
    {e₀ e₁ : α} (hget : l[idx]? = some e₀) (hnot : ¬ P e₀)
    (hfin : ∃ e, l[k]? = some e ∧ P e) :
    ∃ e, (l.set idx e₁)[k]? = some e ∧ P e := by
  obtain ⟨e, he, hP⟩ := hfin
  have hne : idx ≠ k := fun h => hnot ((Option.some.inj (hget.symm.trans (h ▸ he))) ▸ hP)
  exact ⟨e, by rwa [List.getElem?_set_ne hne], hP⟩

private theorem not_mem_of_entry_not {α : Type*} {P : α → Prop} {l : List α} {idx : ℕ}
    {e₀ : α} {m : ℕ} {ids : List ℕ} (hget : l[idx]? = some e₀) (hnot : ¬ P e₀)
    (hinv : m ∈ ids → ∃ e, l[idx]? = some e ∧ P e) : m ∉ ids := fun hm => by
  obtain ⟨e', he', hP⟩ := hinv hm
  exact hnot ((Option.some.inj (hget.symm.trans he')) ▸ hP)

/-- `resolveConflictingSpends` leaves every non-pending spend entry at index `k` unchanged. -/
theorem notPending_resolveConflictingSpends {n : ℕ} (reqs : List (ACTSpendEntry n))
    (noteId k : ℕ) {e : ACTSpendEntry n} (hk : reqs[k]? = some e)
    (hnp : ∀ nid c d, e.phase ≠ .pending nid c d) :
    (resolveConflictingSpends reqs noteId)[k]? = some e := by
  rcases e with ⟨⟨nid, c, d⟩ | ⟨_, _, _⟩ | ⟨_⟩, cl⟩
  · exact (hnp nid c d rfl).elim
  · simp [resolveConflictingSpends, hk]
  · simp [resolveConflictingSpends, hk]

/-- Case characterization of the successor state produced by `factOnInput`: either the state is
unchanged, or one of the targeted transitions occurs (issuer `issueDecide`, issuer `spendRefund`
accepting with atomic note burn and conflict resolution, issuer `spendRefund` rejecting to
`.decided none` or `.finalized none`, or client `issueReq` / `spendReq` appending a pending
entry). -/
theorem factOnInput_snd_cases {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n) :
    let s' := (factOnInput maxCredit ctxBound i x s).2
    s' = s ∨
      (i = 0 ∧ ∃ reqId accept ctx amt cl, x = .issueDecide reqId accept ∧
        s.issueReqs[reqId]? = some ⟨.pending ctx amt, cl⟩ ∧
        s' = { s with issueReqs := s.issueReqs.set reqId ⟨.decided accept ctx amt, cl⟩ }) ∨
      (i = 0 ∧ ∃ sid r nid ctx d cl old idx, x = .spendRefund sid (some r) ∧
        s.spendReqs[sid]? = some ⟨.pending nid ctx d, cl⟩ ∧
        findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) ctx = some (old, idx) ∧
        old.canSpend (maxCredit s.secParam) d = true ∧ r < maxCredit s.secParam ∧
        s' = { s with
          totalGranted := s.totalGranted + r
          totalSpent := s.totalSpent + d
          spendReqs := resolveConflictingSpends
            (s.spendReqs.set sid ⟨.decided (some r) ctx d, cl⟩) nid
          notes := s.notes.set idx
            ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - d, r, ctx, false⟩ }) ∨
      (i = 0 ∧ ∃ sid nid ctx d cl, x = .spendRefund sid none ∧
        s.spendReqs[sid]? = some ⟨.pending nid ctx d, cl⟩ ∧
        s' = { s with spendReqs := s.spendReqs.set sid ⟨.decided none ctx d, cl⟩ }) ∨
      (i = 0 ∧ ∃ sid r nid ctx d cl, x = .spendRefund sid (some r) ∧
        s.spendReqs[sid]? = some ⟨.pending nid ctx d, cl⟩ ∧
        s' = { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, cl⟩ }) ∨
      (i ≠ 0 ∧ ∃ ctx amt, x = .issueReq ctx amt ∧
        s' = { s with issueReqs := s.issueReqs ++ [⟨.pending ctx amt, i⟩] }) ∨
      (i ≠ 0 ∧ ∃ nid ctx d, x = .spendReq nid ctx d ∧
        s' = { s with spendReqs := s.spendReqs ++ [⟨.pending nid ctx d, i⟩] }) := by
  dsimp only [factOnInput]
  by_cases hi : i = 0
  · subst hi
    cases x with
    | issueDecide reqId acc =>
      simp only [↓reduceIte]
      rcases h : s.issueReqs[reqId]? with _ | ⟨⟨ctx, amt⟩ | ⟨_, _, _⟩ | ⟨_⟩, cl⟩ <;>
        first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl ⟨trivial, reqId, acc, ctx, amt, cl, rfl, h, rfl⟩)
    | spendRefund sid r? =>
      simp only [↓reduceIte]
      split_ifs <;> try exact Or.inl rfl
      rcases h : s.spendReqs[sid]? with _ | ⟨⟨nid, ctx, d⟩ | ⟨_, _, _⟩ | ⟨_⟩, cl⟩ <;>
        try exact Or.inl rfl
      dsimp only [ACTState.acceptSpend]
      rcases r? with _ | r
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, sid, nid, ctx, d, cl, rfl, h, rfl⟩)))
      · rcases hf : findACTNoteIdx s.notes nid (actOwnerOf s.corrupt cl) ctx with _ | ⟨old, idx⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨trivial, sid, r, nid, ctx, d, cl, rfl, h, rfl⟩))))
        · dsimp only
          split_ifs with hc
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact Or.inr (Or.inr (Or.inl
              ⟨trivial, sid, r, nid, ctx, d, cl, old, idx, rfl, h, hf, hc.1, hc.2, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨trivial, sid, r, nid, ctx, d, cl, rfl, h, rfl⟩))))
    | _ => exact Or.inl (by simp)
  · simp only [hi, ↓reduceIte]
    cases x with
    | issueReq ctx amt =>
      dsimp only
      split_ifs <;> first
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, ctx, amt, rfl, rfl⟩)))))
        | exact Or.inl rfl
    | pollIssue rid =>
      dsimp only
      rcases s.issueReqs[rid]? with _ | ⟨_ | _ | _, _⟩ <;> dsimp only <;>
        (try split_ifs) <;> exact Or.inl rfl
    | spendReq nid ctx d =>
      dsimp only
      split_ifs <;> try exact Or.inl rfl
      cases s.noteOf i nid ctx <;> try exact Or.inl rfl
      dsimp only
      split_ifs <;> first
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hi, nid, ctx, d, rfl, rfl⟩)))))
        | exact Or.inl rfl
    | pollSpend sid =>
      dsimp only
      rcases s.spendReqs[sid]? with _ | ⟨_ | _ | _, _⟩ <;> dsimp only <;>
        (try split_ifs) <;> exact Or.inl rfl
    | _ => exact Or.inl rfl

/-- Case characterization of the successor state produced by `factOnBackdoor`: either the state
is unchanged, or a decided issue/spend entry is finalized (accepted issuance minting a live note,
accepted spend delivering its pre-minted change note `2 * sid + 1`, or rejection to `none`). -/
theorem factOnBackdoor_snd_cases {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) :
    let s' := (factOnBackdoor maxCredit q s).2
    s' = s ∨
      (∃ reqId ctx amt cl, q = .deliverIssue reqId ∧
        s.issueReqs[reqId]? = some ⟨.decided true ctx amt, cl⟩ ∧
        1 ≤ amt ∧ amt < maxCredit s.secParam ∧
        s' = { s with
          totalGranted := s.totalGranted + amt
          issueReqs := s.issueReqs.set reqId ⟨.finalized (some (2 * reqId)), cl⟩
          notes := ⟨2 * reqId, actOwnerOf s.corrupt cl, amt, 0, ctx, true⟩ :: s.notes }) ∨
      (∃ reqId acc ctx amt cl, q = .deliverIssue reqId ∧
        s.issueReqs[reqId]? = some ⟨.decided acc ctx amt, cl⟩ ∧
        s' = { s with issueReqs := s.issueReqs.set reqId ⟨.finalized none, cl⟩ }) ∨
      (∃ sid r ctx d cl chg idx, q = .deliverSpend sid ∧
        s.spendReqs[sid]? = some ⟨.decided (some r) ctx d, cl⟩ ∧
        findUndeliveredACTNoteIdx s.notes (2 * sid + 1) = some (chg, idx) ∧
        s' = { s with
          spendReqs := s.spendReqs.set sid ⟨.finalized (some ⟨2 * sid + 1, r⟩), cl⟩
          notes := s.notes.set idx { chg with delivered := true } }) ∨
      (∃ sid r? ctx d cl, q = .deliverSpend sid ∧
        s.spendReqs[sid]? = some ⟨.decided r? ctx d, cl⟩ ∧
        s' = { s with spendReqs := s.spendReqs.set sid ⟨.finalized none, cl⟩ }) := by
  cases q with
  | poll => exact Or.inl rfl
  | deliverIssue reqId =>
    dsimp only [factOnBackdoor]
    rcases h : s.issueReqs[reqId]? with _ | ⟨⟨_, _⟩ | ⟨acc, ctx, amt⟩ | ⟨_⟩, cl⟩ <;>
      try exact Or.inl rfl
    dsimp only [ACTState.settleIssue]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, hpos, hlt⟩ := hc
      exact Or.inr (Or.inl ⟨reqId, ctx, amt, cl, rfl, h, hpos, hlt, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨reqId, acc, ctx, amt, cl, rfl, h, rfl⟩))
  | deliverSpend sid =>
    dsimp only [factOnBackdoor]
    rcases h : s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨r?, ctx, d⟩ | ⟨_⟩, cl⟩ <;>
      try exact Or.inl rfl
    dsimp only [ACTState.settleSpend]
    rcases r? with _ | r
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sid, none, ctx, d, cl, rfl, h, rfl⟩)))
    · rcases hf : findUndeliveredACTNoteIdx s.notes (2 * sid + 1) with _ | ⟨chg, idx⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sid, some r, ctx, d, cl, rfl, h, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sid, r, ctx, d, cl, chg, idx, rfl, h, hf, rfl⟩)))

/-- Conservation, separate `(V4)` credit/refund range, and note-handle uniqueness invariant of
`ACTState`, matching `Credit.Ledger.Conserves` and `ACTMQ.NoteInRange`. -/
structure ACTState.Inv {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) : Prop where
  /-- All granted credit is either spent or still held in notes. -/
  conserves : s.totalSpent + s.totalOutstanding = s.totalGranted
  /-- Every note satisfies `(V4)` separately: `credit < maxCredit κ ∧ refund < maxCredit κ`. -/
  bounded : ∀ note ∈ s.notes, note.InRange (maxCredit s.secParam)
  /-- Note handles are pairwise distinct. -/
  nodupIds : (s.notes.map ACTNote.id).Nodup
  /-- Every issued note `2 * r` corresponds to a finalized issuance entry `r`. -/
  issuedFinalized : ∀ r, 2 * r ∈ s.notes.map ACTNote.id →
    ∃ e nid?, s.issueReqs[r]? = some e ∧ e.phase = .finalized nid?
  /-- Every spend-change note `2 * sid + 1` corresponds to a non-pending spend entry `sid`. -/
  changeNotPending : ∀ sid, 2 * sid + 1 ∈ s.notes.map ACTNote.id →
    ∃ e, s.spendReqs[sid]? = some e ∧ ∀ nid c d, e.phase ≠ .pending nid c d

/-- Ideal credit conservation: cumulative debits never exceed cumulative grants (issuances plus
refunds), for any static corruption set `C`. Holds immediately after issuer acceptance
(`spendRefund`) as well as after delivery. -/
theorem ACTState.Inv.spent_le_granted {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) : s.totalSpent ≤ s.totalGranted := by
  have hc := h.conserves
  omega

/-- The initial state of `fact` satisfies `ACTState.Inv` for every `(κ, C)`. -/
theorem ACTState.inv_init {n : ℕ} (maxCredit : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin (n + 1))) :
    ({ secParam := κ, corrupt := C } : ACTState n).Inv maxCredit :=
  ⟨rfl, (fun _ h => nomatch h), List.nodup_nil,
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem inv_set_openIssue {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) {rid : ℕ} {e₀ e₁ : ACTIssueEntry n}
    (hreq : s.issueReqs[rid]? = some e₀) (hopen : ∀ nid?, e₀.phase ≠ .finalized nid?) :
    ({ s with issueReqs := s.issueReqs.set rid e₁ } : ACTState n).Inv maxCredit :=
  ⟨h.conserves, h.bounded, h.nodupIds,
    fun r hr =>
      let ⟨e, nid?, he, hph⟩ := h.issuedFinalized r hr
      let ⟨e', he', nid'?, hph'⟩ := entry_prop_preserved_of_set
        (P := fun e : ACTIssueEntry n => ∃ nid?, e.phase = .finalized nid?)
        hreq (fun ⟨nid?, hc⟩ => hopen nid? hc) ⟨e, he, nid?, hph⟩
      ⟨e', nid'?, he', hph'⟩,
    h.changeNotPending⟩

private theorem inv_set_pendingSpend {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) {sid : ℕ} {e₀ e₁ : ACTSpendEntry n}
    (hreq : s.spendReqs[sid]? = some e₀) (hpend : ∃ nid c d, e₀.phase = .pending nid c d) :
    ({ s with spendReqs := s.spendReqs.set sid e₁ } : ACTState n).Inv maxCredit :=
  ⟨h.conserves, h.bounded, h.nodupIds, h.issuedFinalized,
    fun sid' hsid' =>
      let ⟨nid, c, d, hp⟩ := hpend
      entry_prop_preserved_of_set hreq (fun hnp => hnp nid c d hp)
        (h.changeNotPending sid' hsid')⟩

/-- Every party-port activation preserves `ACTState.Inv`, including atomic note replacement and
conflicting-spend resolution on issuer `spendRefund`. -/
theorem ACTState.Inv.onInput {n : ℕ} {maxCredit ctxBound : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (i : Fin (n + 1)) (x : ACTInput) :
    (factOnInput maxCredit ctxBound i x s).2.Inv maxCredit := by
  rcases factOnInput_snd_cases maxCredit ctxBound i x s with
    hs | ⟨_, rid, acc, ctx, amt, cl, _, he, hs⟩ |
    ⟨_, sid, r, nid, ctx, d, cl, old, idx, _, he, hf, hcan, hr, hs⟩ |
    ⟨_, sid, nid, ctx, d, cl, _, he, hs⟩ | ⟨_, sid, r, nid, ctx, d, cl, _, he, hs⟩ |
    ⟨_, ctx, amt, _, hs⟩ | ⟨_, nid, ctx, d, _, hs⟩
  · exact hs.symm ▸ h
  · exact hs.symm ▸ inv_set_openIssue h he (fun _ hc => by cases hc)
  · rw [hs]
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    simp only [ACTNote.canSpend, decide_eq_true_eq] at hcan
    refine ⟨?_, ?_, List.map_set ▸ h.nodupIds.set
        (not_mem_of_entry_not he (fun hnp => hnp nid ctx d rfl) (h.changeNotPending sid)),
      fun r' hr' => (List.mem_or_eq_of_mem_set (List.map_set ▸ hr')).elim
        (h.issuedFinalized r')
        (fun heq => absurd (show 2 * r' = 2 * sid + 1 from heq) (by omega)), ?_⟩
    · have hsum := sum_map_set ACTNote.balance s.notes (new :=
        { id := 2 * sid + 1, owner := actOwnerOf s.corrupt cl,
          credit := old.balance - d, refund := r, ctx, delivered := false })
        (findACTNoteIdx_eq_some_spec hf).1
      have hcon := h.conserves
      have hdeb := hcan.2.2.2.1
      dsimp only [ACTState.totalOutstanding, ACTNote.balance] at hcon hsum hdeb ⊢
      omega
    · intro note hm
      rcases List.mem_or_eq_of_mem_set hm with hold | rfl
      · exact h.bounded note hold
      · exact ⟨hcan.2.2.2.2, hr⟩
    · intro sid' hsid'
      rcases List.mem_or_eq_of_mem_set (List.map_set ▸ hsid') with hold | heq
      · obtain ⟨e', he', hnp'⟩ := entry_prop_preserved_of_set he
          (fun hnp => hnp nid ctx d rfl) (h.changeNotPending sid' hold)
        exact ⟨e', notPending_resolveConflictingSpends _ nid sid' he' hnp', hnp'⟩
      · obtain rfl : sid' = sid := Nat.mul_left_cancel two_pos (Nat.add_right_cancel heq)
        have hself : (s.spendReqs.set sid' ⟨.decided (some r) ctx d, cl⟩)[sid']? =
            some ⟨.decided (some r) ctx d, cl⟩ := List.getElem?_set_self hlt
        exact ⟨_, notPending_resolveConflictingSpends _ nid sid' hself (fun _ _ _ hc => nomatch hc),
          fun _ _ _ hc => nomatch hc⟩
  · exact hs.symm ▸ inv_set_pendingSpend h he ⟨nid, ctx, d, rfl⟩
  · exact hs.symm ▸ inv_set_pendingSpend h he ⟨nid, ctx, d, rfl⟩
  · exact hs.symm ▸ ⟨h.conserves, h.bounded, h.nodupIds,
      fun r hr => let ⟨e, nid?, he, hph⟩ := h.issuedFinalized r hr
        ⟨e, nid?, getElem?_append_of_eq_some he, hph⟩, h.changeNotPending⟩
  · exact hs.symm ▸ ⟨h.conserves, h.bounded, h.nodupIds, h.issuedFinalized,
      fun sid hsid => let ⟨e, he, hnp⟩ := h.changeNotPending sid hsid
        ⟨e, getElem?_append_of_eq_some he, hnp⟩⟩

/-- Marking a note at index `idx` delivered preserves `notes.map ACTNote.id`. -/
theorem ACTNote.map_id_set_delivered {n : ℕ} {notes : List (ACTNote n)} {idx : ℕ} {chg : ACTNote n}
    (hget : notes[idx]? = some chg) :
    (notes.set idx { chg with delivered := true }).map ACTNote.id = notes.map ACTNote.id := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hget
  have hlen : idx < (notes.map ACTNote.id).length := by simpa only [List.length_map] using hlt
  have hself := List.set_getElem_self hlen
  rw [List.getElem_map] at hself
  simpa only [List.map_set] using hself

/-- Every backdoor activation preserves `ACTState.Inv` (exact conservation, separate `(V4)` note
range bounds, handle uniqueness, and non-pending change-note tracking). -/
theorem ACTState.Inv.onBackdoor {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (q : ACTBackQ) :
    (factOnBackdoor maxCredit q s).2.Inv maxCredit := by
  rcases factOnBackdoor_snd_cases maxCredit q s with
    hs | ⟨reqId, ctx, amt, cl, _, he, hpos, hltMax, hs⟩ |
    ⟨reqId, _, _, _, _, _, he, hs⟩ |
    ⟨sid, r, ctx, d, cl, chg, idx, _, he, hf, hs⟩ |
    ⟨sid, _, _, _, _, _, he, hs⟩
  · exact hs.symm ▸ h
  · rw [hs]
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    refine ⟨?_, ?_, List.nodup_cons.2 ⟨not_mem_of_entry_not
        (P := fun e : ACTIssueEntry n => ∃ nid?, e.phase = .finalized nid?) he
        (fun ⟨_, hc⟩ => nomatch hc) (fun hm =>
          let ⟨e, nid?, h1, h2⟩ := h.issuedFinalized reqId hm
          ⟨e, h1, nid?, h2⟩),
        h.nodupIds⟩, ?_, fun sid hsid =>
        (List.mem_cons.1 (by simpa only [List.map_cons] using hsid)).elim
          (fun heq => absurd heq (by omega)) (h.changeNotPending sid)⟩
    · have hcon := h.conserves
      simp only [ACTState.totalOutstanding, List.map_cons, List.sum_cons,
        ACTNote.balance] at hcon ⊢
      omega
    · intro note hm
      rcases List.mem_cons.1 hm with rfl | hold
      · exact ⟨hltMax, Nat.lt_of_le_of_lt (Nat.zero_le _) hltMax⟩
      · exact h.bounded note hold
    · intro r hr
      rcases List.mem_cons.1 (List.map_cons ▸ hr) with heq | hold
      · obtain rfl : r = reqId := Nat.mul_left_cancel two_pos heq
        exact ⟨_, some (2 * r), by rw [List.getElem?_set_self hlt], rfl⟩
      · obtain ⟨e, nid?, h1, h2⟩ := h.issuedFinalized r hold
        obtain ⟨e', h1', nid'?, h2'⟩ := entry_prop_preserved_of_set
          (P := fun e : ACTIssueEntry n => ∃ nid?, e.phase = .finalized nid?) he
          (fun ⟨_, hc⟩ => nomatch hc) ⟨e, h1, nid?, h2⟩
        exact ⟨e', nid'?, h1', h2'⟩
  · exact hs.symm ▸ inv_set_openIssue h he (fun _ hc => nomatch hc)
  · rw [hs]
    obtain ⟨hget, _, _⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
    have hmapId := ACTNote.map_id_set_delivered hget
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    refine ⟨?_, ?_, hmapId ▸ h.nodupIds, hmapId ▸ h.issuedFinalized, fun sid' hsid' => ?_⟩
    · have hsum := sum_map_set ACTNote.balance s.notes (new := { chg with delivered := true }) hget
      have hcon := h.conserves
      dsimp only [ACTState.totalOutstanding, ACTNote.balance] at hcon hsum ⊢
      omega
    · intro note hm
      rcases List.mem_or_eq_of_mem_set hm with hold | rfl
      · exact h.bounded note hold
      · exact h.bounded chg (List.mem_of_getElem? hget)
    · rcases eq_or_ne sid' sid with rfl | hne
      · exact ⟨_, List.getElem?_set_self hlt, fun _ _ _ hc => nomatch hc⟩
      · obtain ⟨e', he', hnp'⟩ := h.changeNotPending sid' (hmapId ▸ hsid')
        exact ⟨e', by rwa [List.getElem?_set_ne (Ne.symm hne)], hnp'⟩
  · rw [hs]
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    refine ⟨h.conserves, h.bounded, h.nodupIds, h.issuedFinalized, fun sid' hsid' => ?_⟩
    rcases eq_or_ne sid' sid with rfl | hne
    · exact ⟨_, List.getElem?_set_self hlt, fun _ _ _ hc => nomatch hc⟩
    · obtain ⟨e', he', hnp'⟩ := h.changeNotPending sid' hsid'
      exact ⟨e', by rwa [List.getElem?_set_ne (Ne.symm hne)], hnp'⟩

/-- An accepted issuer `spendRefund sid (some r)` atomically consumes the referenced live note:
its handle no longer appears in `notes`, no client (honest or corrupt) can look up `noteId` again,
no remaining `.pending` spend in `spendReqs` targets `noteId`, and `totalSpent` immediately
increases by `debit`. -/
theorem ACTState.Inv.spendRefund_consumes_note {n : ℕ} {maxCredit ctxBound : ℕ → ℕ}
    {s : ACTState n} (h : s.Inv maxCredit) {sid noteId debit r idx : ℕ} {ctx : List Bool}
    {client : Fin (n + 1)} {old : ACTNote n}
    (hreq : s.spendReqs[sid]? = some { phase := .pending noteId ctx debit, client })
    (hfind : findACTNoteIdx s.notes noteId (actOwnerOf s.corrupt client) ctx = some (old, idx))
    (hcan : old.canSpend (maxCredit s.secParam) debit = true)
    (hr : r < maxCredit s.secParam) :
    let s' := (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2
    noteId ∉ s'.notes.map ACTNote.id ∧
      (∀ i c, s'.noteOf i noteId c = none) ∧
      (∀ e ∈ s'.spendReqs, ∀ c d, e.phase ≠ .pending noteId c d) ∧
      s'.totalSpent = s.totalSpent + debit := by
  obtain ⟨hget, -, hid, -, -⟩ := findACTNoteIdx_eq_some_spec hfind
  have hgetMap : (s.notes.map ACTNote.id)[idx]? = some noteId := by
    rw [List.getElem?_map, hget, Option.map_some, hid]
  have hsEq : (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2 =
      { s with
        totalGranted := s.totalGranted + r
        totalSpent := s.totalSpent + debit
        spendReqs := resolveConflictingSpends
          (s.spendReqs.set sid ⟨.decided (some r) ctx debit, client⟩) noteId
        notes := s.notes.set idx
          ⟨2 * sid + 1, actOwnerOf s.corrupt client, old.balance - debit, r, ctx, false⟩ } := by
    simp [factOnInput, ACTState.acceptSpend, hreq, hfind, hcan, hr]
  have hnotMem :
      noteId ∉ (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2.notes.map
        ACTNote.id := by
    rw [hsEq, List.map_set]
    exact not_mem_set_of_nodup h.nodupIds hgetMap fun heq =>
      not_mem_of_entry_not hreq (fun hnp => hnp noteId ctx debit rfl) (h.changeNotPending sid)
        ((show 2 * sid + 1 = noteId from heq) ▸ List.mem_of_getElem? hgetMap)
  refine ⟨hnotMem, fun i c => ?_, fun e he c d hph => ?_, by rw [hsEq]⟩
  · cases hf : findACTNoteIdx
        (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2.notes noteId
        (actOwnerOf (factOnInput maxCredit ctxBound 0 (.spendRefund sid (some r)) s).2.corrupt i) c
      with
    | none => simp only [ACTState.noteOf, hf, Option.map_none]
    | some p =>
      obtain ⟨hget', -, hid', -, -⟩ := findACTNoteIdx_eq_some_spec hf
      exact False.elim (hnotMem (hid' ▸ List.mem_map_of_mem (List.mem_of_getElem? hget')))
  · rw [hsEq] at he
    obtain ⟨⟨⟨nid, ctx', debit'⟩ | ⟨_, _, _⟩ | ⟨_⟩, cl'⟩, _, rfl⟩ := List.mem_map.mp he
    · by_cases hEq : (nid == noteId) = true
      · simp [hEq] at hph
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte, ACTSpendPhase.pending.injEq] at hph
        exact hEq (beq_iff_eq.mpr hph.1)
    · cases hph
    · cases hph

/-! ### Immediate spend-view invariance under matched admissible submissions -/

/-- Backdoor `poll` snapshots are invariant under arbitrary relabelings of private client indices
and note handles on `spendReqs`. -/
theorem factOnBackdoor_poll_mapSpendPrivate {n : ℕ} (maxCredit : ℕ → ℕ)
    (fClient : Fin (n + 1) → Fin (n + 1)) (fNote : ℕ → ℕ) (s : ACTState n) :
    (factOnBackdoor maxCredit .poll (s.mapSpendPrivate fClient fNote)).1 =
      (factOnBackdoor maxCredit .poll s).1 := by
  simp only [factOnBackdoor, ACTState.openSpendViews, ACTState.openIssueViews,
    ACTState.mapSpendPrivate, List.zipIdx_map, List.filterMap_map]
  congr 1
  refine List.filterMap_congr rfl fun p _ => ?_
  rcases p with ⟨⟨ph, cl⟩, sid⟩
  cases ph <;> rfl

/-- Issuer `0`'s `pollPendingSpend` output is invariant under arbitrary relabelings of private
client indices and note handles on `spendReqs`. -/
theorem factOnInput_zero_pollPendingSpend_mapSpendPrivate {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (fClient : Fin (n + 1) → Fin (n + 1)) (fNote : ℕ → ℕ) (s : ACTState n) :
    (factOnInput maxCredit ctxBound 0 .pollPendingSpend (s.mapSpendPrivate fClient fNote)).1 =
      (factOnInput maxCredit ctxBound 0 .pollPendingSpend s).1 := by
  simp only [factOnInput, ↓reduceIte, ACTState.nextPendingSpend, ACTState.mapSpendPrivate,
    List.zipIdx_map, List.findSome?_map]
  exact congrArg (List.findSome? · s.spendReqs.zipIdx) (funext fun ⟨⟨ph, _⟩, _⟩ => by
    cases ph <;> rfl)

/-- Issuer `0`'s rejecting `spendRefund sid none` decision commutes with arbitrary relabelings of
private client indices and note handles on `spendReqs`, relating both the output and the relabeled
successor state without touching `notes`. -/
theorem factOnInput_zero_spendRefund_none_mapSpendPrivate {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (fClient : Fin (n + 1) → Fin (n + 1)) (fNote : ℕ → ℕ) (sid : ℕ) (s : ACTState n) :
    factOnInput maxCredit ctxBound 0 (.spendRefund sid none) (s.mapSpendPrivate fClient fNote) =
      ((factOnInput maxCredit ctxBound 0 (.spendRefund sid none) s).1,
        (factOnInput maxCredit ctxBound 0 (.spendRefund sid none) s).2.mapSpendPrivate
          fClient fNote) := by
  dsimp only [factOnInput]
  simp only [↓reduceIte, ACTState.mapSpendPrivate, List.getElem?_map]
  rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_⟩, _⟩ <;>
    simp [ACTState.acceptSpend, ACTSpendPhase.mapNoteId, List.map_set]

/-- Equality of immediate spend views under matched admissible submissions: two clients `i ≠ 0`
and `j ≠ 0` holding admissible live notes `(nid₁, note₁)` and `(nid₂, note₂)` for the same
`(ctx, debit)` who submit `spendReq` in order `(i, j)` versus `(j, i)` yield identical immediate
backdoor `poll` snapshots and identical immediate issuer `0` `pollPendingSpend` outputs.
Spend-handle ordering, open-request counts, request IDs, `ctx`, `debit`, decisions, named
issuances in the backdoor snapshot, and subsequent note-consumption effects remain fixed or still
visible rather than hidden by this immediate-view equality. -/
theorem factOnInput_spendReq_swap_views {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) (s : ACTState n)
    {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0) {nid₁ nid₂ : ℕ} {ctx : List Bool} {debit : ℕ}
    {note₁ note₂ : ACTNote n}
    (hctx : ctx.length ≤ ctxBound s.secParam)
    (hn₁ : s.noteOf i nid₁ ctx = some note₁)
    (hn₂ : s.noteOf j nid₂ ctx = some note₂)
    (hc₁ : note₁.canSpend (maxCredit s.secParam) debit = true)
    (hc₂ : note₂.canSpend (maxCredit s.secParam) debit = true) :
    let s₁ := (factOnInput maxCredit ctxBound j (.spendReq nid₂ ctx debit)
      (factOnInput maxCredit ctxBound i (.spendReq nid₁ ctx debit) s).2).2
    let s₂ := (factOnInput maxCredit ctxBound i (.spendReq nid₁ ctx debit)
      (factOnInput maxCredit ctxBound j (.spendReq nid₂ ctx debit) s).2).2
    (factOnBackdoor maxCredit .poll s₁).1 = (factOnBackdoor maxCredit .poll s₂).1 ∧
    (factOnInput maxCredit ctxBound 0 .pollPendingSpend s₁).1 =
      (factOnInput maxCredit ctxBound 0 .pollPendingSpend s₂).1 := by
  have htwo (a b : Fin (n + 1)) (ha : a ≠ 0) (hb : b ≠ 0) {u v : ℕ} {na nb : ACTNote n}
      (hna : s.noteOf a u ctx = some na) (hnb : s.noteOf b v ctx = some nb)
      (hca : na.canSpend (maxCredit s.secParam) debit = true)
      (hcb : nb.canSpend (maxCredit s.secParam) debit = true) :
      ((factOnInput maxCredit ctxBound b (.spendReq v ctx debit)
          (factOnInput maxCredit ctxBound a (.spendReq u ctx debit) s).2).2).mapSpendPrivate
        (fun _ => 0) (fun _ => 0) =
      { s with spendReqs := s.spendReqs.map (fun e =>
          { phase := e.phase.mapNoteId (fun _ => 0), client := 0 }) ++
        [{ phase := .pending 0 ctx debit, client := 0 },
         { phase := .pending 0 ctx debit, client := 0 }] } := by
    have hnb' : ({ s with spendReqs := s.spendReqs ++ [⟨.pending u ctx debit, a⟩] } :
        ACTState n).noteOf b v ctx = some nb := hnb
    simp only [factOnInput, ha, hb, hctx, decide_true, ↓reduceIte, hna, hca, hnb', hcb,
      ACTState.mapSpendPrivate, ACTSpendPhase.mapNoteId, List.append_assoc, List.cons_append,
      List.nil_append, List.map_append, List.map_cons, List.map_nil]
  have hEq := (htwo i j hi hj hn₁ hn₂ hc₁ hc₂).trans (htwo j i hj hi hn₂ hn₁ hc₂ hc₁).symm
  exact ⟨by rw [← factOnBackdoor_poll_mapSpendPrivate maxCredit (fun _ => 0) (fun _ => 0), hEq,
      factOnBackdoor_poll_mapSpendPrivate],
    by rw [← factOnInput_zero_pollPendingSpend_mapSpendPrivate maxCredit ctxBound
        (fun _ => 0) (fun _ => 0), hEq, factOnInput_zero_pollPendingSpend_mapSpendPrivate]⟩

end Cslib.Crypto.Protocols.UC
