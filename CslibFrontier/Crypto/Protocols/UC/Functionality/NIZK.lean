/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.FilterPos
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Ideal UC Concurrent Prover-Anonymous NIZK Functionality (`fnizk`)

This module defines an `(n + 1)`-party concurrent, handle-indexed, prover-anonymous ideal
non-interactive zero-knowledge functionality `fnizk` for the pull-based, static-corruption UC
execution model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`, inspired by multi-instance
simulation-extractable $\mathcal{F}_{\mathrm{NIZK}}$ (Groth–Ostrovsky–Sahai) in pull-port form,
together with ledger invariants, completed-but-unread persistence, party-identity equivariance,
total binary `WordPort` codecs, and a uniform strict-PPT certificate (`fnizk_isPPT`).

Any party `i : Fin (n + 1)` may concurrently submit `prove stmt wit` (checking `R κ stmt wit = true`
and polynomial length bounds while hiding `wit` from the adversary, receiving a party-local
sequential handle `proveHandle h`) and `verify stmt proof` (receiving a party-local sequential
handle `verifyHandle h`). Each request is appended to a queue tagged with its submitting
`owner : Fin (n + 1)`, while party `i`'s party-port handles index only `s.partyProveEntries i` /
`s.partyVerifyEntries i` (never leaking other parties' request counts across honest parties).
Concurrent submissions never block one another and unread completed results persist across
arbitrary interleaved party inputs and backdoor queries (`NIZKState.delivered_prove_onInput`,
`NIZKState.delivered_prove_onBackdoor`, `NIZKState.settled_verify_onInput`,
`NIZKState.settled_verify_onBackdoor`, plus the party-local handle counterparts
`NIZKState.delivered_partyProve_onInput`, `NIZKState.delivered_partyProve_onBackdoor`,
`NIZKState.settled_partyVerify_onInput`, `NIZKState.settled_partyVerify_onBackdoor`).

Party indices are stripped from the backdoor interface (`NIZKBackR` does not even mention `n`):
`NIZKBackQ.poll` exposes only anonymous global backdoor indices `(h, stmt)` and `(h, stmt, proof)`,
while `pollProof h` and `pollVerify h` index strictly within caller `i`'s own entries. Consequently,
backdoor observations are invariant under arbitrary party relabelings (`fnizkOnBackdoor_mapClients`)
and all party ports are equivariant under party permutations (`fnizkOnInput_client_mapClients`). The
NIZK backdoor adds no submitting-party index. A spend construction must separately account for its
public statement, routing, and schedule.

Verification verdicts follow the three-rule $\mathcal{F}_{\mathrm{NIZK}}$ law
(`NIZKState.verdict`) over a shared `(stmt, proof)` verdict ledger (protocols requiring separate
instances or contexts domain-separate statements):

1. *completeness*: if `(proof, stmt)` was delivered via `deliverProof`, accept;
2. *consistency*: if `(stmt, proof)` was already verified, repeat the recorded verdict;
3. *extractability (soundness)*: otherwise accept iff the simulator supplies `some w` with
   `w.length ≤ witBound κ` and `R κ stmt w = true`.

Mirroring `SigState.acceptsSig` in `CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`,
`NIZKState.acceptsProof` refuses to deliver a proof `(stmt, proof)` previously rejected in
`verifyTable`. `NIZKState.Inv.extractable_of_verdict_true` is an ideal witness-existence guarantee
under `NIZKState.Inv` (not an executable extractor construction).

`fnizk_polyBounded` certifies zero outgoing oracle calls per activation. `fnizk_isPPT` certifies
fixed-party-count, per-activation strict-PPT word execution and additive canonical-state growth
(`12 * req.length + 8 * n + 16`), not a state-independent `Machine.IsReplyBounded` or unrestricted
ideal-side `ReplyCap`: `NIZKBackQ.poll` returns all pending prove and verify entries, whose lengths
grow with the number of admitted requests, so a consuming construction must separately prove an
execution-level `ReplyCap` from its activation-count and message-length bounds.

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fnizk (n : N) R (stmtBound witBound proofBound : N -> N)   |
| Parties: i : Fin (n + 1) (all symmetric). Static C via corruptRouter C.        |
| State:   secParam := kappa, proveEntries := [], verifyEntries := [],           |
|          accepted := [] (proof, stmt), verifyTable := [] (ok, stmt, proof).    |
+--------------------------------------------------------------------------------+
| Party i -- NIZKInput.prove / pollProof / verify / pollVerify:                  |
|   prove stmt wit:    if |stmt| <= stmtBound kappa && |wit| <= witBound kappa   |
|     && R kappa stmt wit, append { owner := i, phase := .pending stmt } and     |
|     return some (.proveHandle h_i) synchronously where h_i is i's local        |
|     prove count (wit not stored); else none.                                   |
|   pollProof h_i:     if (partyProveEntries i)[h_i]? = some e with              |
|     e.phase = .delivered pi, return some (.proof pi); else none. (Non-consum.) |
|   verify stmt proof: if |stmt| <= stmtBound kappa && |proof| <= proofBound k,  |
|     append { owner := i, phase := .pending stmt proof } and return             |
|     some (.verifyHandle h_i) synchronously (i's local verify count); else none.|
|   pollVerify h_i:    if (partyVerifyEntries i)[h_i]? = some e with             |
|     e.phase = .settled ok, return some (.verified ok); else none.              |
+--------------------------------------------------------------------------------+
| Backdoor -- NIZKBackQ.poll / deliverProof h pf / deliverVerify h wit?:         |
|   poll:               return .pending pendingProves pendingVerifies            |
|     (global queue indices, no party IDs/witnesses: (h,stmt) & (h,stmt,proof)). |
|   deliverProof h pf:  if proveEntries[h]? has .pending stmt and                |
|     acceptsProof (|pf| <= proofBound k && lookupVerify != some false),         |
|     set .delivered pf and prepend (pf, stmt) to accepted; return .ack.         |
|   deliverVerify h w?: if verifyEntries[h]? has .pending stmt proof, compute    |
|     (ok, tbl') := verdict (1: in accepted -> true; 2: in verifyTable ->        |
|     recorded; 3: match w? with some w => |w|<=witBound k && R k stmt w |       |
|     none => false, prepending to verifyTable); set .settled ok; return .ack.   |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* *Pull concurrency and per-party handle isolation.* Valid `prove` and `verify` calls synchronously
  return fresh party-local sequential handles (`proveHandle h`, `verifyHandle h`, counting only
  entries owned by caller `i`) without blocking other parties or exposing other parties' activity,
  so honest-party handle counters cannot act as a zero-round cross-party covert channel. Backdoor
  queries (`poll`, `deliverProof`, `deliverVerify`) continue to address the global queue indices
  without exposing party identities. `pollProof h` / `pollVerify h` are non-consuming reads on
  caller `i`'s local slice whose completed entries persist across concurrent inputs and backdoor
  queries.
* *Prover anonymity & static corruption.* Backdoor replies strip all party indices `owner` (even
  `NIZKBackR` does not mention `n`), giving backdoor invariance (`fnizkOnBackdoor_mapClients`) and
  party equivariance (`fnizkOnInput_client_mapClients`). `fnizk` ignores `C` at `init`; corrupted
  parties' inputs are routed via `corruptRouter C`.
* *Shared three-rule verdict ledger.* Consistency (`verifyTable`) and completeness (`accepted`)
  key on `(stmt, proof)` across the instance, so multi-context callers must domain-separate `stmt`.
  `acceptsProof` bars `deliverProof` from certifying any `(stmt, proof)` already rejected in
  `verifyTable`. `NIZKState.Inv.extractable_of_verdict_true` guarantees witness existence under
  `NIZKState.Inv` rather than constructing an executable extractor.
* *Length bounds, PPT conditions, and poll size.* `fnizk_polyBounded` proves zero oracle calls for
  any bounds. `fnizk_isPPT` proves strict-PPT execution with additive state growth
  `12 * req.length + 8 * n + 16`, assuming `R` is polynomial-time and `stmtBound`, `witBound`, and
  `proofBound` are unary polynomial-time computable. `fnizk_isPPT` does not give a
  state-independent `Machine.IsReplyBounded` (because `NIZKBackQ.poll` returns all pending prove
  and verify entries); a consumer must prove an execution-level `ReplyCap` separately. Delivery is
  adversary-scheduled (no built-in liveness).

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem mentioning `fnizk` depends on `NIZKInput`, `NIZKOutput`, `NIZKBackQ`, `NIZKBackR`,
`NIZKProvePhase`, `NIZKProveEntry`, `NIZKVerifyPhase`, `NIZKVerifyEntry`, `NIZKState`,
`NIZKState.partyProveEntries`, `NIZKState.partyVerifyEntries`, `NIZKState.acceptsProof`,
`NIZKState.verdict`, `fnizkOnInput`, `fnizkOnBackdoor`, and `fnizk` below (plus `nizkInputPort`,
`nizkPartyPort`, `nizkBackPort`, `fnizk_isPPT` for word-level PPT theorems), together with any
realizing theorem's `Profile` and companion completeness guarantee.

## Encoding layout

* `nizkInputPort`: right-nested sum `(List Bool × List Bool) ⊕ ℕ ⊕ (List Bool × List Bool) ⊕ ℕ`
  for `NIZKInput` and `ℕ ⊕ List Bool ⊕ ℕ ⊕ Bool` for `NIZKOutput`, with binary `encNat` handles.
* `nizkBackPort`: right-nested sum `Unit ⊕ (ℕ × List Bool) ⊕ (ℕ × Option (List Bool))` for
  `NIZKBackQ` and `(List (ℕ × List Bool) × List (ℕ × List Bool × List Bool)) ⊕ Unit` for
  `NIZKBackR`, with binary `encNat` handles.
* Private state codec: `NIZKProveEntry n` stores `(owner : encFinEnum, phase : encSum encBits
  encBits)` and `NIZKVerifyEntry n` stores `(owner : encFinEnum, phase : encSum (encProd encBits
  encBits) encBool)`. In `NIZKState n`, `proveEntries`, `verifyEntries`, and `accepted` are framed
  and `verifyTable` is last (unframed). Moving `stmt` out of `pending` into `accepted` on
  `deliverProof` cancels `4 * stmt.length` exactly, and dropping `(stmt, proof)` on `deliverVerify`
  releases `8 * stmt.length + 4 * proof.length` against at most `4 * stmt.length + 2 * proof.length
  + 9` added to `verifyTable`, giving zero state-dependent bit growth on every transition.

## Main definitions

* `Cslib.Crypto.Protocols.UC.NIZKInput`, `Cslib.Crypto.Protocols.UC.NIZKOutput`,
  `Cslib.Crypto.Protocols.UC.NIZKBackQ`, `Cslib.Crypto.Protocols.UC.NIZKBackR`: typed ports.
* `Cslib.Crypto.Protocols.UC.NIZKProvePhase`, `Cslib.Crypto.Protocols.UC.NIZKProveEntry`,
  `Cslib.Crypto.Protocols.UC.NIZKVerifyPhase`, `Cslib.Crypto.Protocols.UC.NIZKVerifyEntry`,
  `Cslib.Crypto.Protocols.UC.NIZKState`: handle-indexed queue records and state.
* `Cslib.Crypto.Protocols.UC.NIZKState.mapClients`,
  `Cslib.Crypto.Protocols.UC.NIZKState.partyProveEntries`,
  `Cslib.Crypto.Protocols.UC.NIZKState.partyVerifyEntries`,
  `Cslib.Crypto.Protocols.UC.NIZKState.pendingProves`,
  `Cslib.Crypto.Protocols.UC.NIZKState.pendingVerifies`,
  `Cslib.Crypto.Protocols.UC.NIZKState.lookupVerify`,
  `Cslib.Crypto.Protocols.UC.NIZKState.acceptsProof`,
  `Cslib.Crypto.Protocols.UC.NIZKState.verdict`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Settled`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv`,
  `Cslib.Crypto.Protocols.UC.NIZKState.VerifyEntryOK`: views, verification rules, invariant,
  and handle-indexed verification soundness tracking.
* `Cslib.Crypto.Protocols.UC.fnizkOnInput`, `Cslib.Crypto.Protocols.UC.fnizkOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.fnizk`: deterministic transitions and ideal functionality.
* `Cslib.Crypto.Protocols.UC.nizkInputPort`, `Cslib.Crypto.Protocols.UC.nizkPartyPort`,
  `Cslib.Crypto.Protocols.UC.nizkBackPort`: total binary word ports.

## Main results

* `Cslib.Crypto.Protocols.UC.fnizk_polyBounded`: zero oracle call budget per activation.
* `Cslib.Crypto.Protocols.UC.NIZKState.inv_init`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv.onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv.onBackdoor`: invariant preservation.
* `Cslib.Crypto.Protocols.UC.fnizkOnInput_secParam`,
  `Cslib.Crypto.Protocols.UC.fnizkOnBackdoor_secParam`,
  `Cslib.Crypto.Protocols.UC.NIZKState.VerifyEntryOK.onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.VerifyEntryOK.onBackdoor`: security-parameter capture
  and verify-entry soundness preservation across party inputs and backdoor queries.
* `Cslib.Crypto.Protocols.UC.NIZKState.verdict_of_accepted`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv.verdict_of_settled`,
  `Cslib.Crypto.Protocols.UC.NIZKState.settled_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv.extractable_of_verdict_true`: completeness,
  consistency, and ideal witness existence.
* `Cslib.Crypto.Protocols.UC.NIZKState.delivered_prove_onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.delivered_prove_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.NIZKState.settled_verify_onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.settled_verify_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.NIZKState.delivered_partyProve_onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.delivered_partyProve_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.NIZKState.settled_partyVerify_onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.settled_partyVerify_onBackdoor`: completed-but-unread
  persistence at global queue indices and party-local handles across concurrent inputs and backdoor
  queries.
* `Cslib.Crypto.Protocols.UC.fnizkOnBackdoor_mapClients`,
  `Cslib.Crypto.Protocols.UC.fnizkOnInput_client_mapClients`: backdoor party-identity independence
  and permutation equivariance.
* `Cslib.Crypto.Protocols.UC.fnizk_isPPT`: uniform strict-PPT certificate for `fnizk`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and delayed
  output conventions.
* J. Groth, R. Ostrovsky, and A. Sahai, *Perfect Non-interactive Zero Knowledge for NP*,
  EUROCRYPT 2006 / J. ACM 59(3), 2012: multi-instance $\mathcal{F}_{\mathrm{NIZK}}$ (the
  handle-indexed, prover-anonymous pull-port variant here is a library construction).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Interface and state types -/

/-- Party inputs to `fnizk`: any party may submit `prove stmt wit` (receiving a prove handle),
poll a delivered proof by handle (`pollProof h`), submit `verify stmt proof` (receiving a verify
handle), or poll a settled verification verdict by handle (`pollVerify h`). -/
inductive NIZKInput : Type
  | prove (stmt wit : List Bool)
  | pollProof (h : ℕ)
  | verify (stmt proof : List Bool)
  | pollVerify (h : ℕ)
  deriving DecidableEq, Repr

/-- Party outputs of `fnizk`: a freshly assigned prove handle (`proveHandle h`), a delivered proof
(`proof π`), a freshly assigned verify handle (`verifyHandle h`), or a verification verdict
(`verified ok`). -/
inductive NIZKOutput : Type
  | proveHandle (h : ℕ)
  | proof (π : List Bool)
  | verifyHandle (h : ℕ)
  | verified (ok : Bool)
  deriving DecidableEq, Repr

/-- Backdoor queries to `fnizk`: poll all pending anonymous prove and verify requests (`poll`),
deliver a proof for pending global prove queue index `h` (`deliverProof h proof`), or settle
pending global verify queue index `h` with an optional extracted witness
(`deliverVerify h wit?`). -/
inductive NIZKBackQ : Type
  | poll
  | deliverProof (h : ℕ) (proof : List Bool)
  | deliverVerify (h : ℕ) (wit? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor replies of `fnizk`: pending anonymous prove requests `(h, stmt)` (stripping both
witnesses and prover party indices) and pending anonymous verify requests `(h, stmt, proof)`
(stripping verifier party indices), or an acknowledgement. -/
inductive NIZKBackR : Type
  | pending (proveReqs : List (ℕ × List Bool))
      (verifyReqs : List (ℕ × List Bool × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Lifecycle phase of a handle-indexed proving request. Dropping `stmt` upon delivery releases its
encoded bits inside `NIZKState.proveEntries` as `(proof, stmt)` enters `NIZKState.accepted`. -/
inductive NIZKProvePhase : Type
  | pending (stmt : List Bool)
  | delivered (proof : List Bool)
  deriving DecidableEq, Repr

/-- Proving request record stored at global backdoor queue index `h` of `NIZKState.proveEntries`
(party `owner`'s local prove handle indexes `NIZKState.partyProveEntries`). -/
structure NIZKProveEntry (n : ℕ) : Type where
  /-- Submitting prover index (hidden from the backdoor, used to form `partyProveEntries`). -/
  owner : Fin (n + 1)
  /-- Lifecycle phase (`pending stmt` until delivery, then `delivered proof`). -/
  phase : NIZKProvePhase
  deriving DecidableEq, Repr

/-- Lifecycle phase of a handle-indexed verification request. Dropping `(stmt, proof)` upon
settlement releases their encoded bits inside `NIZKState.verifyEntries` to pay for insertion into
`NIZKState.verifyTable`. -/
inductive NIZKVerifyPhase : Type
  | pending (stmt proof : List Bool)
  | settled (ok : Bool)
  deriving DecidableEq, Repr

/-- Verification request record stored at global backdoor queue index `h` of
`NIZKState.verifyEntries` (party `owner`'s local verify handle indexes
`NIZKState.partyVerifyEntries`). -/
structure NIZKVerifyEntry (n : ℕ) : Type where
  /-- Submitting verifier index (hidden from the backdoor, used to form `partyVerifyEntries`). -/
  owner : Fin (n + 1)
  /-- Lifecycle phase (`pending stmt proof` until settlement, then `settled ok`). -/
  phase : NIZKVerifyPhase
  deriving DecidableEq, Repr

/-- Private state of `fnizk`. Prove and verify entries are stored oldest-first in global queues
indexed by backdoor queue index `h : ℕ`, while party-port handles for party `i` index the per-party
filtered sublists `NIZKState.partyProveEntries` / `NIZKState.partyVerifyEntries`. Field ordering
aligns framing weights so settling entries into `accepted` or `verifyTable` adds no state-dependent
length. -/
structure NIZKState (n : ℕ) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Global proving request queue indexed by backdoor queue index `h : ℕ` (party-local prove
  handles index `NIZKState.partyProveEntries`). -/
  proveEntries : List (NIZKProveEntry n) := []
  /-- Global verification request queue indexed by backdoor queue index `h : ℕ` (party-local
  verify handles index `NIZKState.partyVerifyEntries`). -/
  verifyEntries : List (NIZKVerifyEntry n) := []
  /-- Delivered proofs stored as `(proof, stmt)`, newest first. -/
  accepted : List (List Bool × List Bool) := []
  /-- Recorded verification verdicts `(ok, stmt, proof)`, newest first. Last field (unframed). -/
  verifyTable : List (Bool × List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-! ### Views, ledger lookups, and three-rule verification -/

/-- Relabel party indices across all prove and verify entries of a `NIZKState`. -/
@[expose] def NIZKState.mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (s : NIZKState n) :
    NIZKState n :=
  { s with
    proveEntries := s.proveEntries.map fun e => { e with owner := f e.owner }
    verifyEntries := s.verifyEntries.map fun e => { e with owner := f e.owner } }

/-- Proving request entries owned by party `i`, in submission order. Party `i`'s local prove
handle `h` indexes this sublist (`(s.partyProveEntries i)[h]?`). -/
@[expose] def NIZKState.partyProveEntries {n : ℕ} (s : NIZKState n) (i : Fin (n + 1)) :
    List (NIZKProveEntry n) :=
  s.proveEntries.filter fun e => e.owner == i

/-- Verification request entries owned by party `i`, in submission order. Party `i`'s local verify
handle `h` indexes this sublist (`(s.partyVerifyEntries i)[h]?`). -/
@[expose] def NIZKState.partyVerifyEntries {n : ℕ} (s : NIZKState n) (i : Fin (n + 1)) :
    List (NIZKVerifyEntry n) :=
  s.verifyEntries.filter fun e => e.owner == i

/-- Pending anonymous proving requests `(h, stmt)` visible on the backdoor (no prover IDs). -/
@[expose] def NIZKState.pendingProves {n : ℕ} (s : NIZKState n) : List (ℕ × List Bool) :=
  s.proveEntries.zipIdx.filterMap fun p =>
    match p.1.phase with
    | .pending stmt => some (p.2, stmt)
    | .delivered _ => none

/-- Pending anonymous verification requests `(h, stmt, proof)` visible on the backdoor
(no verifier IDs). -/
@[expose] def NIZKState.pendingVerifies {n : ℕ} (s : NIZKState n) :
    List (ℕ × List Bool × List Bool) :=
  s.verifyEntries.zipIdx.filterMap fun p =>
    match p.1.phase with
    | .pending stmt proof => some (p.2, stmt, proof)
    | .settled _ => none

/-- The newest recorded verdict for `(stmt, proof)` in a verification table `tbl`, if any. -/
@[expose] def NIZKState.lookupVerify :
    List (Bool × List Bool × List Bool) → List Bool → List Bool → Option Bool
  | [], _, _ => none
  | (ok, stmt₀, proof₀) :: tbl, stmt, proof =>
    if stmt₀ == stmt && proof₀ == proof then some ok else NIZKState.lookupVerify tbl stmt proof

/-- Guard on `deliverProof`: `proof` fits within `proofBound` and `(stmt, proof)` was not
previously rejected in `verifyTable`. -/
@[expose] def NIZKState.acceptsProof {n : ℕ} (proofBound : ℕ → ℕ) (s : NIZKState n)
    (stmt proof : List Bool) : Bool :=
  decide (proof.length ≤ proofBound s.secParam) &&
    (NIZKState.lookupVerify s.verifyTable stmt proof != some false)

/-- Three-rule $\mathcal{F}_{\mathrm{NIZK}}$ verdict on `(stmt, proof)` with optional extracted
witness `wit?`: completeness (`accepted`), consistency (`verifyTable`), then extractability
(`R s.secParam stmt w = true` with `w.length ≤ witBound s.secParam`). -/
@[expose] def NIZKState.verdict {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) (s : NIZKState n) (stmt proof : List Bool) (wit? : Option (List Bool)) :
    Bool × List (Bool × List Bool × List Bool) :=
  if s.accepted.any fun p => p.1 == proof && p.2 == stmt then (true, s.verifyTable)
  else match NIZKState.lookupVerify s.verifyTable stmt proof with
    | some recorded => (recorded, s.verifyTable)
    | none =>
      let ok := match wit? with
        | some w => decide (w.length ≤ witBound s.secParam) && R s.secParam stmt w
        | none => false
      (ok, (ok, stmt, proof) :: s.verifyTable)

/-! ### Transitions and functionality -/

/-- Deterministic party-port step of `fnizk`. Any party `i` may submit `prove stmt wit`
(receiving its party-local `proveHandle h`) or `verify stmt proof` (receiving its party-local
`verifyHandle h`), and read its own settled results via `pollProof h` or `pollVerify h`. -/
@[expose] def fnizkOnInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (i : Fin (n + 1)) (x : NIZKInput) (s : NIZKState n) :
    Option NIZKOutput × NIZKState n :=
  match x with
  | .prove stmt wit =>
    if decide (stmt.length ≤ stmtBound s.secParam) &&
        decide (wit.length ≤ witBound s.secParam) && R s.secParam stmt wit then
      (some (.proveHandle (s.partyProveEntries i).length),
        { s with proveEntries := s.proveEntries ++ [{ owner := i, phase := .pending stmt }] })
    else (none, s)
  | .pollProof h =>
    match (s.partyProveEntries i)[h]? with
    | some e =>
      match e.phase with
      | .delivered π => (some (.proof π), s)
      | .pending _ => (none, s)
    | none => (none, s)
  | .verify stmt proof =>
    if decide (stmt.length ≤ stmtBound s.secParam) &&
        decide (proof.length ≤ proofBound s.secParam) then
      (some (.verifyHandle (s.partyVerifyEntries i).length),
        { s with verifyEntries :=
            s.verifyEntries ++ [{ owner := i, phase := .pending stmt proof }] })
    else (none, s)
  | .pollVerify h =>
    match (s.partyVerifyEntries i)[h]? with
    | some e =>
      match e.phase with
      | .settled ok => (some (.verified ok), s)
      | .pending _ _ => (none, s)
    | none => (none, s)

/-- Deterministic backdoor step of `fnizk`. `poll` exposes only anonymous global queue indices and
public statements/proofs (never witnesses or party indices). `deliverProof h pf` settles pending
global prove queue index `h` if `s.acceptsProof proofBound stmt pf`, and `deliverVerify h wit?`
settles pending global verify queue index `h` via `NIZKState.verdict`. -/
@[expose] def fnizkOnBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (q : NIZKBackQ) (s : NIZKState n) :
    NIZKBackR × NIZKState n :=
  match q with
  | .poll => (.pending s.pendingProves s.pendingVerifies, s)
  | .deliverProof h pf =>
    match s.proveEntries[h]? with
    | some e =>
      match e.phase with
      | .pending stmt =>
        if s.acceptsProof proofBound stmt pf then
          (.ack, { s with
            proveEntries := s.proveEntries.set h { e with phase := .delivered pf }
            accepted := (pf, stmt) :: s.accepted })
        else (.ack, s)
      | .delivered _ => (.ack, s)
    | none => (.ack, s)
  | .deliverVerify h wit? =>
    match s.verifyEntries[h]? with
    | some e =>
      match e.phase with
      | .pending stmt proof =>
        let res := s.verdict R witBound stmt proof wit?
        (.ack, { s with
          verifyEntries := s.verifyEntries.set h { e with phase := .settled res.1 }
          verifyTable := res.2 })
      | .settled _ => (.ack, s)
    | none => (.ack, s)

/-- Ideal `(n + 1)`-party concurrent, prover-anonymous NIZK functionality `fnizk` for a binary-word
NP relation `R` with length bounds `stmtBound`, `witBound`, and `proofBound`. -/
@[expose] def fnizk (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR where
  State := NIZKState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fnizkOnInput R stmtBound witBound proofBound i x s)
  onBackdoor q s := pure (fnizkOnBackdoor R witBound proofBound q s)

/-- `fnizk` is deterministic and has polynomial oracle call budget `0`. -/
theorem fnizk_polyBounded (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) :
    (fnizk n R stmtBound witBound proofBound).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  exact ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => by
    rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0⟩

/-! ### Ledger invariant, completeness, consistency, and extractability -/

private theorem lookupVerify_cons {tbl : List (Bool × List Bool × List Bool)}
    {b₀ : Bool} {stmt₀ proof₀ stmt proof : List Bool} :
    NIZKState.lookupVerify ((b₀, stmt₀, proof₀) :: tbl) stmt proof =
      if stmt₀ = stmt ∧ proof₀ = proof then some b₀
      else NIZKState.lookupVerify tbl stmt proof := by
  simp [NIZKState.lookupVerify]

private theorem NIZKState.verdict_cases {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) (s : NIZKState n) (stmt proof : List Bool) (wit? : Option (List Bool)) :
    ((proof, stmt) ∈ s.accepted ∧ s.verdict R witBound stmt proof wit? = (true, s.verifyTable)) ∨
    ((proof, stmt) ∉ s.accepted ∧ ∃ b,
      NIZKState.lookupVerify s.verifyTable stmt proof = some b ∧
      s.verdict R witBound stmt proof wit? = (b, s.verifyTable)) ∨
    ((proof, stmt) ∉ s.accepted ∧
      NIZKState.lookupVerify s.verifyTable stmt proof = none ∧
      ∃ ok, (ok = true → ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true) ∧
        s.verdict R witBound stmt proof wit? = (ok, (ok, stmt, proof) :: s.verifyTable)) := by
  unfold NIZKState.verdict
  have hiff : (s.accepted.any fun p => p.1 == proof && p.2 == stmt) = true ↔
      (proof, stmt) ∈ s.accepted := by
    simp [List.any_eq_true, Prod.exists]
  by_cases ha : (proof, stmt) ∈ s.accepted
  · exact Or.inl ⟨ha, by simp [hiff.2 ha]⟩
  · have hna : (s.accepted.any fun p => p.1 == proof && p.2 == stmt) = false :=
      Bool.eq_false_iff.2 fun h => ha (hiff.1 h)
    cases hl : NIZKState.lookupVerify s.verifyTable stmt proof with
    | some b => exact Or.inr (Or.inl ⟨ha, b, rfl, by simp [hna]⟩)
    | none =>
      refine Or.inr (Or.inr ⟨ha, rfl,
        match wit? with
        | some w => decide (w.length ≤ witBound s.secParam) && R s.secParam stmt w
        | none => false, fun h => ?_, by simp [hna]⟩)
      cases wit? with
      | none => cases h
      | some w =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨w, h.1, h.2⟩

private theorem fnizkOnInput_snd_cases {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (i : Fin (n + 1)) (x : NIZKInput) (s : NIZKState n) :
    (fnizkOnInput R stmtBound witBound proofBound i x s).2 = s ∨
    (∃ stmt wit, x = .prove stmt wit ∧
      stmt.length ≤ stmtBound s.secParam ∧ wit.length ≤ witBound s.secParam ∧
      R s.secParam stmt wit = true ∧
      (fnizkOnInput R stmtBound witBound proofBound i x s).2 =
        { s with proveEntries := s.proveEntries ++ [{ owner := i, phase := .pending stmt }] }) ∨
    (∃ stmt proof, x = .verify stmt proof ∧
      stmt.length ≤ stmtBound s.secParam ∧ proof.length ≤ proofBound s.secParam ∧
      (fnizkOnInput R stmtBound witBound proofBound i x s).2 =
        { s with
          verifyEntries :=
            s.verifyEntries ++ [{ owner := i, phase := .pending stmt proof }] }) := by
  cases x with
  | prove _ _ =>
    dsimp only [fnizkOnInput]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Or.inr (Or.inl ⟨_, _, rfl, hc.1.1, hc.1.2, hc.2, rfl⟩)
    · exact Or.inl rfl
  | pollProof h =>
    dsimp only [fnizkOnInput]
    rcases (s.partyProveEntries i)[h]? with _ | ⟨_, _ | _⟩ <;> exact Or.inl rfl
  | verify _ _ =>
    dsimp only [fnizkOnInput]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Or.inr (Or.inr ⟨_, _, rfl, hc.1, hc.2, rfl⟩)
    · exact Or.inl rfl
  | pollVerify h =>
    dsimp only [fnizkOnInput]
    rcases (s.partyVerifyEntries i)[h]? with _ | ⟨_, ⟨_, _⟩ | _⟩ <;> exact Or.inl rfl

private theorem fnizkOnBackdoor_snd_cases {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (q : NIZKBackQ) (s : NIZKState n) :
    (fnizkOnBackdoor R witBound proofBound q s).2 = s ∨
    (∃ h pf e stmt, q = .deliverProof h pf ∧
      s.proveEntries[h]? = some e ∧ e.phase = .pending stmt ∧
      pf.length ≤ proofBound s.secParam ∧
      NIZKState.lookupVerify s.verifyTable stmt pf ≠ some false ∧
      (fnizkOnBackdoor R witBound proofBound q s).2 =
        { s with
          proveEntries := s.proveEntries.set h { e with phase := .delivered pf }
          accepted := (pf, stmt) :: s.accepted }) ∨
    (∃ h wit? e stmt proof, q = .deliverVerify h wit? ∧
      s.verifyEntries[h]? = some e ∧ e.phase = .pending stmt proof ∧
      (fnizkOnBackdoor R witBound proofBound q s).2 =
        { s with
          verifyEntries := s.verifyEntries.set h
            { e with phase := .settled (s.verdict R witBound stmt proof wit?).1 }
          verifyTable := (s.verdict R witBound stmt proof wit?).2 }) := by
  cases q with
  | poll => exact Or.inl rfl
  | deliverProof h pf =>
    dsimp only [fnizkOnBackdoor]
    rcases he : s.proveEntries[h]? with _ | ⟨o, stmt | _⟩ <;> try exact Or.inl rfl
    dsimp only
    split_ifs with hacc
    · simp only [NIZKState.acceptsProof, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hacc
      exact Or.inr (Or.inl ⟨h, pf, ⟨o, .pending stmt⟩, stmt, rfl, he, rfl, hacc.1, hacc.2, rfl⟩)
    · exact Or.inl rfl
  | deliverVerify h wit? =>
    dsimp only [fnizkOnBackdoor]
    rcases he : s.verifyEntries[h]? with _ | ⟨o, ⟨stmt, proof⟩ | _⟩ <;> try exact Or.inl rfl
    exact Or.inr (Or.inr ⟨h, wit?, ⟨o, .pending stmt proof⟩, stmt, proof, rfl, he, rfl, rfl⟩)

/-- The verdict on `(stmt, proof)` is settled as `b`: either `b = true` and `(proof, stmt)` was
delivered, or `b` is recorded in `verifyTable`. -/
@[expose] def NIZKState.Settled {n : ℕ} (s : NIZKState n) (stmt proof : List Bool) (b : Bool) :
    Prop :=
  (b = true ∧ (proof, stmt) ∈ s.accepted) ∨ NIZKState.lookupVerify s.verifyTable stmt proof = some b

/-- Soundness and consistency invariant of `NIZKState`: every pending prove entry, delivered proof,
and accepted verification entry admits a bounded witness for `R`, and no rejected pair is in
`accepted`. -/
structure NIZKState.Inv {n : ℕ} (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (s : NIZKState n) : Prop where
  /-- Every pending proving entry admits a valid bounded witness. -/
  pendingProveValid : ∀ e ∈ s.proveEntries, ∀ stmt, e.phase = .pending stmt →
    ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true
  /-- Every delivered proof pair admits a valid bounded witness. -/
  acceptedValid : ∀ proof stmt, (proof, stmt) ∈ s.accepted →
    ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true
  /-- No pair rejected in `verifyTable` appears in `accepted`. -/
  rejectedNotAccepted : ∀ stmt proof,
    NIZKState.lookupVerify s.verifyTable stmt proof = some false → (proof, stmt) ∉ s.accepted
  /-- Every pair accepted in `verifyTable` admits a valid bounded witness. -/
  acceptedTableValid : ∀ stmt proof,
    NIZKState.lookupVerify s.verifyTable stmt proof = some true →
      ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true

/-- The initial state of `fnizk` satisfies `NIZKState.Inv`. -/
theorem NIZKState.inv_init {n : ℕ} (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (κ : ℕ) : ({ secParam := κ } : NIZKState n).Inv R witBound :=
  ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h),
    fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- Every party-port transition preserves `NIZKState.Inv`. -/
theorem NIZKState.Inv.onInput {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound)
    (i : Fin (n + 1)) (x : NIZKInput) :
    (fnizkOnInput R stmtBound witBound proofBound i x s).2.Inv R witBound := by
  rcases fnizkOnInput_snd_cases R stmtBound witBound proofBound i x s with
    hEq | ⟨stmt, wit, _, _, hw, hR, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ <;> rw [hEq]
  · exact h
  · refine ⟨fun e he stmt' hph => ?_, h.acceptedValid, h.rejectedNotAccepted, h.acceptedTableValid⟩
    rcases List.mem_append.1 he with hold | hnew
    · exact h.pendingProveValid e hold stmt' hph
    · obtain rfl := List.mem_singleton.1 hnew
      cases hph
      exact ⟨wit, hw, hR⟩
  · exact ⟨h.pendingProveValid, h.acceptedValid, h.rejectedNotAccepted, h.acceptedTableValid⟩

/-- Every backdoor transition preserves `NIZKState.Inv`. -/
theorem NIZKState.Inv.onBackdoor {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound) (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.Inv R witBound := by
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound q s with
    hEq | ⟨_, _, e, _, _, he, hph, _, hnotrej, hEq⟩ |
    ⟨_, wit?, _, stmt, proof, _, _, _, hEq⟩ <;> rw [hEq]
  · exact h
  · refine ⟨fun e' hm stmt' hph' => (List.mem_or_eq_of_mem_set hm).elim
        (fun hold => h.pendingProveValid e' hold stmt' hph') (fun heq => by cases heq ▸ hph'),
      fun proof' stmt' hm => (List.mem_cons.1 hm).elim
        (fun heq =>
          (Prod.mk.inj heq).2.symm ▸ h.pendingProveValid e (List.mem_of_getElem? he) _ hph)
        (h.acceptedValid proof' stmt'),
      fun stmt' proof' hrej hm => (List.mem_cons.1 hm).elim
        (fun heq => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact hnotrej hrej)
        (h.rejectedNotAccepted stmt' proof' hrej), h.acceptedTableValid⟩
  · rcases s.verdict_cases R witBound stmt proof wit? with
      ⟨_, hv⟩ | ⟨_, _, _, hv⟩ | ⟨hna, _, ok, hok, hv⟩ <;> rw [hv] <;>
      try exact ⟨h.pendingProveValid, h.acceptedValid, h.rejectedNotAccepted, h.acceptedTableValid⟩
    refine ⟨h.pendingProveValid, h.acceptedValid, fun stmt' proof' hrej => ?_,
      fun stmt' proof' hacc => ?_⟩
    · rw [lookupVerify_cons] at hrej
      split_ifs at hrej with heq
      · exact heq.1 ▸ heq.2 ▸ hna
      · exact h.rejectedNotAccepted stmt' proof' hrej
    · rw [lookupVerify_cons] at hacc
      split_ifs at hacc with heq
      · exact heq.1 ▸ hok (Option.some.inj hacc)
      · exact h.acceptedTableValid stmt' proof' hacc

/-- Completeness: any previously delivered pair `(proof, stmt) ∈ s.accepted` always verifies to
`true` without re-extracting a witness. -/
theorem NIZKState.verdict_of_accepted {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) {s : NIZKState n} {stmt proof : List Bool}
    (hmem : (proof, stmt) ∈ s.accepted) (wit? : Option (List Bool)) :
    s.verdict R witBound stmt proof wit? = (true, s.verifyTable) := by
  rcases s.verdict_cases R witBound stmt proof wit? with ⟨_, hv⟩ | ⟨hna, _⟩ | ⟨hna, _⟩
  · exact hv
  all_goals exact absurd hmem hna

/-- Consistency: any settled verdict is repeated by `NIZKState.verdict` regardless of `wit?`. -/
theorem NIZKState.Inv.verdict_of_settled {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound) {stmt proof : List Bool}
    {b : Bool} (hs : s.Settled stmt proof b) (wit? : Option (List Bool)) :
    (s.verdict R witBound stmt proof wit?).1 = b := by
  rcases hs with ⟨rfl, hmem⟩ | hl
  · rw [s.verdict_of_accepted R witBound hmem wit?]
  · rcases s.verdict_cases R witBound stmt proof wit? with
      ⟨hm, hv⟩ | ⟨_, b', hb, hv⟩ | ⟨_, hnone, _⟩
    · rw [hv]
      cases b <;> first | exact absurd hm (h.rejectedNotAccepted stmt proof hl) | rfl
    · rw [hv]
      exact Option.some.inj (hb.symm.trans hl)
    · cases hnone.symm.trans hl

/-- Once a verdict is settled, every backdoor query preserves it (without requiring `Inv`). -/
theorem NIZKState.settled_onBackdoor {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ} {s : NIZKState n} {stmt proof : List Bool} {b : Bool}
    (hs : s.Settled stmt proof b) (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.Settled stmt proof b := by
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound q s with
    hEq | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, wit?, _, stmt', proof', _, _, _, hEq⟩ <;> rw [hEq]
  · exact hs
  · exact hs.elim (fun ⟨hb, hm⟩ => Or.inl ⟨hb, List.mem_cons_of_mem _ hm⟩) Or.inr
  · refine hs.elim Or.inl fun hl => Or.inr ?_
    rcases s.verdict_cases R witBound stmt' proof' wit? with
      ⟨_, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, hnone, _, _, hv⟩ <;> rw [hv]
    · exact hl
    · exact hl
    · rw [lookupVerify_cons]
      split_ifs with heq
      · rcases heq with ⟨rfl, rfl⟩
        cases hnone.symm.trans hl
      · exact hl

/-- Ideal witness existence (soundness): under `NIZKState.Inv`, every accepted verification
guarantees the existence of a bounded valid witness for `R`. -/
theorem NIZKState.Inv.extractable_of_verdict_true {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound) {stmt proof : List Bool}
    {wit? : Option (List Bool)} (hok : (s.verdict R witBound stmt proof wit?).1 = true) :
    ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true := by
  rcases s.verdict_cases R witBound stmt proof wit? with
    ⟨hm, _⟩ | ⟨_, _, hb, hv⟩ | ⟨_, _, _, hw, hv⟩
  · exact h.acceptedValid proof stmt hm
  · exact h.acceptedTableValid stmt proof (((congrArg Prod.fst hv).symm.trans hok) ▸ hb)
  · exact hw ((congrArg Prod.fst hv).symm.trans hok)

/-! ### Completed-but-unread persistence -/

/-- Completed-but-unread proof persistence across party inputs: once the entry at global backdoor
queue index `h` of `proveEntries` is delivered to `owner`, no subsequent party input (including
concurrent submissions by any party) alters global queue entry `h`. (See
`NIZKState.delivered_partyProve_onInput` for party-local handles.) -/
theorem NIZKState.delivered_prove_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {π : List Bool} (he : s.proveEntries[h]? = some { owner := owner, phase := .delivered π })
    (j : Fin (n + 1)) (x : NIZKInput) :
    (fnizkOnInput R stmtBound witBound proofBound j x s).2.proveEntries[h]? =
      some { owner := owner, phase := .delivered π } := by
  rcases fnizkOnInput_snd_cases R stmtBound witBound proofBound j x s with
    hEq | ⟨_, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ <;>
    simp [hEq, he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]

/-- Completed-but-unread proof persistence across backdoor queries: once the entry at global
backdoor queue index `h` of `proveEntries` is delivered to `owner`, no subsequent backdoor query
alters global queue entry `h`. (See `NIZKState.delivered_partyProve_onBackdoor` for party-local
handles.) -/
theorem NIZKState.delivered_prove_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {π : List Bool} (he : s.proveEntries[h]? = some { owner := owner, phase := .delivered π })
    (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.proveEntries[h]? =
      some { owner := owner, phase := .delivered π } := by
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound q s with
    hEq | ⟨h', _, _, _, _, he', hph, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hEq⟩ <;> rw [hEq]
  · exact he
  · rcases eq_or_ne h' h with rfl | hne
    · cases (Option.some.inj (he.symm.trans he')) ▸ hph
    · rw [List.getElem?_set_ne hne, he]
  · exact he

/-- Completed-but-unread verification persistence across party inputs: once the entry at global
backdoor queue index `h` of `verifyEntries` is settled for `owner`, no subsequent party input
alters global queue entry `h`. (See `NIZKState.settled_partyVerify_onInput` for party-local
handles.) -/
theorem NIZKState.settled_verify_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {ok : Bool} (he : s.verifyEntries[h]? = some { owner := owner, phase := .settled ok })
    (j : Fin (n + 1)) (x : NIZKInput) :
    (fnizkOnInput R stmtBound witBound proofBound j x s).2.verifyEntries[h]? =
      some { owner := owner, phase := .settled ok } := by
  rcases fnizkOnInput_snd_cases R stmtBound witBound proofBound j x s with
    hEq | ⟨_, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ <;>
    simp [hEq, he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]

/-- Completed-but-unread verification persistence across backdoor queries: once the entry at global
backdoor queue index `h` of `verifyEntries` is settled for `owner`, no subsequent backdoor query
alters global queue entry `h`. (See `NIZKState.settled_partyVerify_onBackdoor` for party-local
handles.) -/
theorem NIZKState.settled_verify_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {ok : Bool} (he : s.verifyEntries[h]? = some { owner := owner, phase := .settled ok })
    (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.verifyEntries[h]? =
      some { owner := owner, phase := .settled ok } := by
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound q s with
    hEq | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨h', _, _, _, _, _, he', hph, hEq⟩ <;> rw [hEq]
  · exact he
  · exact he
  · rcases eq_or_ne h' h with rfl | hne
    · cases (Option.some.inj (he.symm.trans he')) ▸ hph
    · rw [List.getElem?_set_ne hne, he]

private theorem filter_set_eq {α : Type*} (l : List α) (p : α → Bool) {k : ℕ} {a a' : α}
    (hk : l[k]? = some a) (hp : p a' = p a) :
    (l.set k a').filter p =
      if p a then (l.filter p).set ((l.take k).filter p).length a' else l.filter p := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases hpx : p x <;> simp [List.set, hp, hpx]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      specialize ih hk
      simp only [List.set, List.filter_cons, List.take_succ_cons]
      cases hpx : p x <;> cases hpa : p a <;> simp_all

/-- Appending a verify entry owned by `i` places it at party `i`'s fresh local verify handle
`(s.partyVerifyEntries i).length`. -/
theorem NIZKState.partyVerifyEntries_append_self {n : ℕ} (s : NIZKState n) (i : Fin (n + 1))
    (ph : NIZKVerifyPhase) :
    (({ s with verifyEntries := s.verifyEntries ++ [{ owner := i, phase := ph }] } :
      NIZKState n).partyVerifyEntries i)[(s.partyVerifyEntries i).length]? =
      some { owner := i, phase := ph } := by
  simp [NIZKState.partyVerifyEntries, List.filter_append]

/-- Completed-but-unread proof persistence at party `owner`'s local prove handle `h` across
arbitrary party inputs. -/
theorem NIZKState.delivered_partyProve_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {π : List Bool}
    (he : (s.partyProveEntries owner)[h]? = some { owner := owner, phase := .delivered π })
    (j : Fin (n + 1)) (x : NIZKInput) :
    ((fnizkOnInput R stmtBound witBound proofBound j x s).2.partyProveEntries owner)[h]? =
      some { owner := owner, phase := .delivered π } := by
  rcases fnizkOnInput_snd_cases R stmtBound witBound proofBound j x s with
    hEq | ⟨_, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ <;> rw [hEq]
  · exact he
  · dsimp only [NIZKState.partyProveEntries] at he ⊢
    rw [List.filter_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]
    exact he
  · exact he

private theorem getElem?_filter_set_of_ne {α : Type*} (l : List α) (p : α → Bool)
    {k h : ℕ} {e e' a : α} (he' : l[k]? = some e') (hp : p e' = p a)
    (he : (l.filter p)[h]? = some e) (hne : e ≠ e') :
    ((l.set k a).filter p)[h]? = some e := by
  rw [filter_set_eq l p he' (a' := a) hp.symm]
  split_ifs with ho
  · obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.1 he'
    obtain ⟨hlt, hget⟩ :=
      Cslib.ForMathlib.List.filter_getElem_count_take p l k hk (by rwa [heq])
    rcases eq_or_ne ((l.take k).filter p).length h with heqk | hneIdx
    · exact absurd (Option.some.inj (he.symm.trans (by
        rw [← heqk, List.getElem?_eq_getElem hlt, hget, heq]))) hne
    · rw [List.getElem?_set_ne hneIdx]; exact he
  · exact he

/-- Completed-but-unread proof persistence at party `owner`'s local prove handle `h` across
arbitrary backdoor queries. -/
theorem NIZKState.delivered_partyProve_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {π : List Bool}
    (he : (s.partyProveEntries owner)[h]? = some { owner := owner, phase := .delivered π })
    (q : NIZKBackQ) :
    ((fnizkOnBackdoor R witBound proofBound q s).2.partyProveEntries owner)[h]? =
      some { owner := owner, phase := .delivered π } := by
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound q s with
    hEq | ⟨_, pf, e', _, _, he', hph, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hEq⟩ <;> rw [hEq]
  · exact he
  · exact getElem?_filter_set_of_ne s.proveEntries (fun e => e.owner == owner) he' rfl he
      fun heq => by cases heq ▸ hph
  · exact he

/-- Completed-but-unread verification persistence at party `owner`'s local verify handle `h` across
arbitrary party inputs. -/
theorem NIZKState.settled_partyVerify_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {ok : Bool}
    (he : (s.partyVerifyEntries owner)[h]? = some { owner := owner, phase := .settled ok })
    (j : Fin (n + 1)) (x : NIZKInput) :
    ((fnizkOnInput R stmtBound witBound proofBound j x s).2.partyVerifyEntries owner)[h]? =
      some { owner := owner, phase := .settled ok } := by
  rcases fnizkOnInput_snd_cases R stmtBound witBound proofBound j x s with
    hEq | ⟨_, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ <;> rw [hEq]
  · exact he
  · exact he
  · dsimp only [NIZKState.partyVerifyEntries] at he ⊢
    rw [List.filter_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]
    exact he

/-- Completed-but-unread verification persistence at party `owner`'s local verify handle `h` across
arbitrary backdoor queries. -/
theorem NIZKState.settled_partyVerify_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {ok : Bool}
    (he : (s.partyVerifyEntries owner)[h]? = some { owner := owner, phase := .settled ok })
    (q : NIZKBackQ) :
    ((fnizkOnBackdoor R witBound proofBound q s).2.partyVerifyEntries owner)[h]? =
      some { owner := owner, phase := .settled ok } := by
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound q s with
    hEq | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, e', _, _, _, he', hph, hEq⟩ <;> rw [hEq]
  · exact he
  · exact he
  · exact getElem?_filter_set_of_ne s.verifyEntries (fun e => e.owner == owner) he' rfl he
      fun heq => by cases heq ▸ hph

/-! ### Security-parameter capture and verify-entry soundness tracking -/

/-- `fnizkOnInput` never changes the captured security parameter. -/
theorem fnizkOnInput_secParam {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (j : Fin (n + 1)) (x : NIZKInput)
    (s : NIZKState n) :
    (fnizkOnInput R stmtBound witBound proofBound j x s).2.secParam = s.secParam := by
  rcases fnizkOnInput_snd_cases R stmtBound witBound proofBound j x s with
    hEq | ⟨_, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ <;> rw [hEq]

/-- `fnizkOnBackdoor` never changes the captured security parameter. -/
theorem fnizkOnBackdoor_secParam {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (q : NIZKBackQ) (s : NIZKState n) :
    (fnizkOnBackdoor R witBound proofBound q s).2.secParam = s.secParam := by
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound q s with
    hEq | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hEq⟩ <;> rw [hEq]

/-- Soundness tracking for party `i₀`'s local verification handle `h`: the entry at
`(s.partyVerifyEntries i₀)[h]?` is either still pending on statement `stmt`, settled as rejected,
or settled as accepted together with a `witBound`-bounded `R`-witness for `stmt` at security
parameter `κ`. -/
@[expose] def NIZKState.VerifyEntryOK {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) (κ : ℕ) (i₀ : Fin (n + 1)) (h : ℕ) (stmt : List Bool)
    (s : NIZKState n) : Prop :=
  ∃ e, (s.partyVerifyEntries i₀)[h]? = some e ∧
    match e.phase with
    | .pending stmt' _ => stmt' = stmt
    | .settled true => ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true
    | .settled false => True

/-- `NIZKState.VerifyEntryOK` is preserved by every party input. -/
theorem NIZKState.VerifyEntryOK.onInput {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {κ : ℕ} {i₀ : Fin (n + 1)} {h : ℕ}
    {stmt : List Bool} {s : NIZKState n} (hs : s.VerifyEntryOK R witBound κ i₀ h stmt)
    (j : Fin (n + 1)) (x : NIZKInput) :
    (fnizkOnInput R stmtBound witBound proofBound j x s).2.VerifyEntryOK
      R witBound κ i₀ h stmt := by
  rcases hs with ⟨e, he, hph⟩
  rcases fnizkOnInput_snd_cases R stmtBound witBound proofBound j x s with
    hEq | ⟨_, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ <;> rw [hEq]
  · exact ⟨e, he, hph⟩
  · exact ⟨e, he, hph⟩
  · refine ⟨e, ?_, hph⟩
    dsimp only [NIZKState.partyVerifyEntries] at he ⊢
    rw [List.filter_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]
    exact he

/-- `NIZKState.VerifyEntryOK` is preserved by every backdoor query from an invariant state at
security parameter `κ`; settling the tracked entry as accepted extracts the witness. -/
theorem NIZKState.VerifyEntryOK.onBackdoor {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ} {κ : ℕ} {i₀ : Fin (n + 1)} {h : ℕ} {stmt : List Bool}
    {s : NIZKState n} (hInv : s.Inv R witBound) (hsec : s.secParam = κ)
    (hs : s.VerifyEntryOK R witBound κ i₀ h stmt) (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.VerifyEntryOK R witBound κ i₀ h stmt := by
  rcases hs with ⟨e, he, hph⟩
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound q s with
    hEq | ⟨_, _, _, _, _, _, _, _, _, hEq⟩ | ⟨k, wit?, e', stmt', pf', _, he', hph', hEq⟩ <;>
    rw [hEq]
  · exact ⟨e, he, hph⟩
  · exact ⟨e, he, hph⟩
  · by_cases ho : (e'.owner == i₀) = true
    · have hf := filter_set_eq s.verifyEntries (fun x => x.owner == i₀) he'
        (a' := { e' with phase := .settled (s.verdict R witBound stmt' pf' wit?).1 }) rfl
      rw [ite_eq_left ho] at hf
      obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.1 he'
      obtain ⟨hlt, hget⟩ := Cslib.ForMathlib.List.filter_getElem_count_take
        (fun x => x.owner == i₀) s.verifyEntries k hk (by rwa [heq])
      have hloc : (s.verifyEntries.filter fun x => x.owner == i₀)[
          ((s.verifyEntries.take k).filter fun x => x.owner == i₀).length]? = some e' :=
        List.getElem?_eq_some_iff.2 ⟨hlt, hget.trans heq⟩
      rcases eq_or_ne ((s.verifyEntries.take k).filter fun x => x.owner == i₀).length h with
        heqk | hne
      · rw [heqk] at hloc
        obtain rfl := Option.some.inj (he.symm.trans hloc)
        refine ⟨{ e with phase := .settled (s.verdict R witBound stmt' pf' wit?).1 }, ?_, ?_⟩
        · dsimp only [NIZKState.partyVerifyEntries]
          rw [hf, heqk]
          exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1
        · cases hv : (s.verdict R witBound stmt' pf' wit?).1
          · trivial
          · rw [← (by simpa [hph'] using hph : stmt' = stmt), ← hsec]
            exact hInv.extractable_of_verdict_true hv
      · refine ⟨e, ?_, hph⟩
        dsimp only [NIZKState.partyVerifyEntries]
        rw [hf, List.getElem?_set_ne hne]
        exact he
    · have hf := filter_set_eq s.verifyEntries (fun x => x.owner == i₀) he'
        (a' := { e' with phase := .settled (s.verdict R witBound stmt' pf' wit?).1 }) rfl
      rw [ite_eq_right ho] at hf
      refine ⟨e, ?_, hph⟩
      dsimp only [NIZKState.partyVerifyEntries]
      rw [hf]
      exact he

/-! ### Prover-identity independence and equivariance -/

/-- Backdoor observations and transitions of `fnizk` are completely independent of party indices:
relabeling all prove and verify owners by any `f` yields the identical backdoor reply and commutes
with the state update. -/
theorem fnizkOnBackdoor_mapClients {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (f : Fin (n + 1) → Fin (n + 1)) (q : NIZKBackQ)
    (s : NIZKState n) :
    fnizkOnBackdoor R witBound proofBound q (s.mapClients f) =
      ((fnizkOnBackdoor R witBound proofBound q s).1,
        (fnizkOnBackdoor R witBound proofBound q s).2.mapClients f) := by
  cases q with
  | poll =>
    simp only [fnizkOnBackdoor, NIZKState.pendingProves, NIZKState.pendingVerifies,
      NIZKState.mapClients, List.zipIdx_map, List.filterMap_map]
    rfl
  | deliverProof h pf =>
    simp only [fnizkOnBackdoor, NIZKState.mapClients, List.getElem?_map]
    rcases s.proveEntries[h]? with _ | ⟨_, stmt | _⟩
    · rfl
    · change (if s.acceptsProof proofBound stmt pf then _ else _) = _
      by_cases hacc : s.acceptsProof proofBound stmt pf = true <;>
        simp [hacc, List.map_set]
    · rfl
  | deliverVerify h wit? =>
    simp only [fnizkOnBackdoor, NIZKState.mapClients, List.getElem?_map]
    rcases s.verifyEntries[h]? with _ | ⟨_, ⟨_, _⟩ | _⟩ <;>
      simp [NIZKState.verdict, List.map_set]

private theorem partyProveEntries_mapClients {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (s : NIZKState n) :
    (s.mapClients σ).partyProveEntries (σ i) =
      (s.partyProveEntries i).map fun e => { e with owner := σ e.owner } := by
  simp only [NIZKState.partyProveEntries, NIZKState.mapClients, List.filter_map]
  refine congrArg (List.map _) (congrArg (List.filter · s.proveEntries) (funext fun e => ?_))
  by_cases h : e.owner = i <;> simp [h]

private theorem partyVerifyEntries_mapClients {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (s : NIZKState n) :
    (s.mapClients σ).partyVerifyEntries (σ i) =
      (s.partyVerifyEntries i).map fun e => { e with owner := σ e.owner } := by
  simp only [NIZKState.partyVerifyEntries, NIZKState.mapClients, List.filter_map]
  refine congrArg (List.map _) (congrArg (List.filter · s.verifyEntries) (funext fun e => ?_))
  by_cases h : e.owner = i <;> simp [h]

/-- Any permutation `σ` of parties is an exact equivariance of `fnizkOnInput`: every party receives
the identical output (party-local handles, proofs, and verification verdicts) and the next state is
relabeled by `σ`. -/
theorem fnizkOnInput_client_mapClients {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (x : NIZKInput) (s : NIZKState n) :
    fnizkOnInput R stmtBound witBound proofBound (σ i) x (s.mapClients σ) =
      ((fnizkOnInput R stmtBound witBound proofBound i x s).1,
        (fnizkOnInput R stmtBound witBound proofBound i x s).2.mapClients σ) := by
  cases x with
  | prove _ _ =>
    simp only [fnizkOnInput, partyProveEntries_mapClients, List.length_map]
    split_ifs <;> first | contradiction | simp [NIZKState.mapClients]
  | pollProof h =>
    simp only [fnizkOnInput, partyProveEntries_mapClients, List.getElem?_map]
    rcases (s.partyProveEntries i)[h]? with _ | ⟨_, _ | _⟩ <;> rfl
  | verify _ _ =>
    simp only [fnizkOnInput, partyVerifyEntries_mapClients, List.length_map]
    split_ifs <;> first | contradiction | simp [NIZKState.mapClients]
  | pollVerify h =>
    simp only [fnizkOnInput, partyVerifyEntries_mapClients, List.getElem?_map]
    rcases (s.partyVerifyEntries i)[h]? with _ | ⟨_, ⟨_, _⟩ | _⟩ <;> rfl

/-! ### Total `WordPort` codecs -/

private port_equiv nizkInputEquiv :
    NIZKInput ≃ (List Bool × List Bool) ⊕ ℕ ⊕ (List Bool × List Bool) ⊕ ℕ where
  | .prove s w <=> .inl (s, w)
  | .pollProof h <=> .inr (.inl h)
  | .verify s p <=> .inr (.inr (.inl (s, p)))
  | .pollVerify h <=> .inr (.inr (.inr h))

private port_equiv nizkOutputEquiv : NIZKOutput ≃ ℕ ⊕ List Bool ⊕ ℕ ⊕ Bool where
  | .proveHandle h <=> .inl h
  | .proof π <=> .inr (.inl π)
  | .verifyHandle h <=> .inr (.inr (.inl h))
  | .verified ok <=> .inr (.inr (.inr ok))

private port_equiv nizkBackQEquiv :
    NIZKBackQ ≃ Unit ⊕ (ℕ × List Bool) ⊕ (ℕ × Option (List Bool)) where
  | .poll <=> .inl ()
  | .deliverProof h p <=> .inr (.inl (h, p))
  | .deliverVerify h w? <=> .inr (.inr (h, w?))

private port_equiv nizkBackREquiv :
    NIZKBackR ≃ (List (ℕ × List Bool) × List (ℕ × List Bool × List Bool)) ⊕ Unit where
  | .pending pr vr <=> .inl (pr, vr)
  | .ack <=> .inr ()

/-- Total binary word port for `NIZKInput` / `NIZKOutput`, using binary `encNat` for handles. -/
def nizkInputPort : WordPort NIZKInput NIZKOutput :=
  let decBP := Decoder.pair Decoder.bits Decoder.bits
  WordPort.ofEquiv nizkInputEquiv
    (Decoder.sum decBP (Decoder.sum Decoder.nat (Decoder.sum decBP Decoder.nat)))
    nizkOutputEquiv
    (Decoder.sum Decoder.nat (Decoder.sum Decoder.bits (Decoder.sum Decoder.nat Decoder.bool)))

/-- Total binary party word port for `(n + 1)`-party `fnizk`. -/
abbrev nizkPartyPort (n : ℕ) : WordPort (Fin (n + 1) × NIZKInput) (Option NIZKOutput) :=
  WordPort.party nizkInputPort

/-- Total binary backdoor word port for `fnizk` (independent of `n`, using binary `encNat`
handles). -/
def nizkBackPort : WordPort NIZKBackQ NIZKBackR :=
  let decPr := Decoder.list (Decoder.pair Decoder.nat Decoder.bits)
  let decVr := Decoder.list (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.bits))
  WordPort.ofEquiv nizkBackQEquiv
    (Decoder.sum Decoder.unit
      (Decoder.sum (Decoder.pair Decoder.nat Decoder.bits)
        (Decoder.pair Decoder.nat (Decoder.option Decoder.bits))))
    nizkBackREquiv
    (Decoder.sum (Decoder.pair decPr decVr) Decoder.unit)

/-! ### Private state encoding and additive state-growth bounds -/

private port_equiv provePhaseEquiv : NIZKProvePhase ≃ List Bool ⊕ List Bool where
  | .pending s <=> .inl s
  | .delivered p <=> .inr p

private port_equiv verifyPhaseEquiv : NIZKVerifyPhase ≃ (List Bool × List Bool) ⊕ Bool where
  | .pending s p <=> .inl (s, p)
  | .settled ok <=> .inr ok

private def provePhaseDecoder :=
  (Decoder.sum Decoder.bits Decoder.bits).mapEquiv provePhaseEquiv

private def verifyPhaseDecoder :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits) Decoder.bool).mapEquiv verifyPhaseEquiv

private dec_structure encNIZKProveEntry proveEntryDecoder (n : ℕ) : NIZKProveEntry n where
  owner : (WordPort.finDecoder (n + 1)), phase : provePhaseDecoder

private dec_structure encNIZKVerifyEntry verifyEntryDecoder (n : ℕ) : NIZKVerifyEntry n where
  owner : (WordPort.finDecoder (n + 1)), phase : verifyPhaseDecoder

private dec_structure encNIZKState nizkStateDecoder (n : ℕ) : NIZKState n where
  secParam : Decoder.unary,
  proveEntries : (Decoder.list (proveEntryDecoder n)),
  verifyEntries : (Decoder.list (verifyEntryDecoder n)),
  accepted : (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)),
  verifyTable : (Decoder.list (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits Decoder.bits)))

private theorem length_encNIZKState {n : ℕ} (s : NIZKState n) :
    (encNIZKState n s).length =
      2 * s.secParam +
      2 * (encList (encNIZKProveEntry n) s.proveEntries).length +
      2 * (encList (encNIZKVerifyEntry n) s.verifyEntries).length +
      2 * (encList (encProd encBits encBits) s.accepted).length +
      (encList (encProd encBool (encProd encBits encBits)) s.verifyTable).length + 4 := by
  enc_len [encNIZKState_apply]

private theorem fnizk_preserve_onInput (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (req : List Bool) (s : NIZKState n)
    (result : Option NIZKOutput × NIZKState n)
    (hr : result ∈ (ProbComp.eval
      (((fnizk n R stmtBound witBound proofBound).onInput
        ((nizkPartyPort n).queryDecoder.decode req).1
        ((nizkPartyPort n).queryDecoder.decode req).2).run s)).support) :
    (encNIZKState n result.2).length ≤
      (encNIZKState n s).length + (12 * req.length + 8 * n + 16) := by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  rcases hdecP : (nizkPartyPort n).queryDecoder.decode req with ⟨i, x⟩
  have hxEq : nizkInputPort.queryDecoder.decode (dropDelimited req) = x := by
    simpa [nizkPartyPort, WordPort.party, WordPort.ofDecoder, Decoder.pair] using
      congrArg Prod.snd hdecP
  have hdrop := length_dropDelimited_le req
  have hfin : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
    simpa [Nat.card_eq_fintype_card] using length_encFinEnum_lt i
  rcases fnizkOnInput_snd_cases R stmtBound witBound proofBound i x s with
    hEq | ⟨stmt, wit, rfl, _, _, _, hEq⟩ | ⟨stmt, proof, rfl, _, _, hEq⟩
  · rw [hEq]
    exact Nat.le_add_right _ _
  · have hpair := Decoder.decode_sum_eq_inl
      ((nizkInputEquiv.apply_symm_apply _).symm.trans (congrArg nizkInputEquiv hxEq))
    set u := (dropDelimited req).tail
    have hu : u.length ≤ (dropDelimited req).length := by simp [u]
    obtain ⟨rfl, -⟩ := Prod.mk.inj (show (undelimit u, dropDelimited u) = _ from hpair)
    have := length_undelimit_add_dropDelimited_le u
    rw [hEq]
    enc_len [length_encNIZKState, encList_append, encNIZKProveEntry_apply, provePhaseEquiv,
      Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Equiv.coe_fn_mk]
  · obtain ⟨u₁, hu₁, h1⟩ := Decoder.decode_sum_eq_inr
      ((nizkInputEquiv.apply_symm_apply _).symm.trans (congrArg nizkInputEquiv hxEq))
    obtain ⟨u₂, rfl, h2⟩ := Decoder.decode_sum_eq_inr h1
    have hpair := Decoder.decode_sum_eq_inl h2
    set u₃ := u₂.tail
    have hu₁_len : u₂.length ≤ (dropDelimited req).length := by simp [hu₁]; omega
    have hu₃ : u₃.length ≤ u₂.length := by simp [u₃]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (undelimit u₃, dropDelimited u₃) = _ from hpair)
    have := length_undelimit_add_dropDelimited_le u₃
    rw [hEq]
    enc_len [length_encNIZKState, encList_append, encNIZKVerifyEntry_apply, verifyPhaseEquiv,
      Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Equiv.coe_fn_mk]

private theorem fnizk_preserve_onBackdoor (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (req : List Bool) (s : NIZKState n)
    (result : NIZKBackR × NIZKState n)
    (hr : result ∈ (ProbComp.eval
      (((fnizk n R stmtBound witBound proofBound).onBackdoor
        (nizkBackPort.queryDecoder.decode req)).run s)).support) :
    (encNIZKState n result.2).length ≤
      (encNIZKState n s).length + (12 * req.length + 8 * n + 16) := by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  rcases fnizkOnBackdoor_snd_cases R witBound proofBound
      (nizkBackPort.queryDecoder.decode req) s with
    hEq | ⟨h, pf, e, stmt, hqEq, he, hph, _, _, hEq⟩ |
    ⟨h, wit?, e, stmt, proof, _, he, hph, hEq⟩
  · rw [hEq]
    exact Nat.le_add_right _ _
  · obtain ⟨u₁, hu₁, h1⟩ := Decoder.decode_sum_eq_inr
      ((nizkBackQEquiv.apply_symm_apply _).symm.trans (congrArg nizkBackQEquiv hqEq))
    have hpair := Decoder.decode_sum_eq_inl h1
    set u₂ := u₁.tail
    have hu₁_len : u₁.length ≤ req.length := by simp [hu₁]
    have hu₂ : u₂.length ≤ u₁.length := by simp [u₂]
    obtain ⟨-, rfl⟩ := Prod.mk.inj (show (_, dropDelimited u₂) = _ from hpair)
    have := length_dropDelimited_le u₂
    have hset := length_encList_set_eq (encNIZKProveEntry n) s.proveEntries h e
      { e with phase := .delivered (dropDelimited u₂) } he
    rw [hEq]
    enc_len [length_encNIZKState, encNIZKProveEntry_apply, hph, provePhaseEquiv,
      Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Equiv.coe_fn_mk] at hset ⊢
  · rw [hEq]
    have hset := length_encList_set_eq (encNIZKVerifyEntry n) s.verifyEntries h e
      { e with phase := .settled (s.verdict R witBound stmt proof wit?).1 } he
    rcases s.verdict_cases R witBound stmt proof wit? with
      ⟨_, hv⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, _, _, hv⟩ <;>
    · rw [hv] at hset ⊢
      enc_len [length_encNIZKState, encNIZKVerifyEntry_apply, hph, verifyPhaseEquiv,
        Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Equiv.coe_fn_mk] at hset ⊢

/-! ### Polynomial-time compilation and strict-PPT certificate -/

@[local fun_prop]
private theorem computable_nizkProveHandle :
    ComputableInPolyTime NIZKOutput.proveHandle encNat nizkInputPort.reply :=
  (ComputableInPolyTime.sumInl encNat (encSum encBits (encSum encNat encBool))).of_enc_eq
    fun _ => rfl

@[local fun_prop]
private theorem computable_nizkProofOut :
    ComputableInPolyTime NIZKOutput.proof encBits nizkInputPort.reply :=
  ((ComputableInPolyTime.sumInr encNat (encSum encBits (encSum encNat encBool))).comp
    (ComputableInPolyTime.sumInl encBits (encSum encNat encBool))).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_nizkVerifyHandle :
    ComputableInPolyTime NIZKOutput.verifyHandle encNat nizkInputPort.reply :=
  ((ComputableInPolyTime.sumInr encNat (encSum encBits (encSum encNat encBool))).comp
    ((ComputableInPolyTime.sumInr encBits (encSum encNat encBool)).comp
      (ComputableInPolyTime.sumInl encNat encBool))).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_nizkPendingBackR :
    ComputableInPolyTime
      (fun p : List (ℕ × List Bool) × List (ℕ × List Bool × List Bool) =>
        NIZKBackR.pending p.1 p.2)
      (encProd (encList (encProd encNat encBits))
        (encList (encProd encNat (encProd encBits encBits))))
      nizkBackPort.reply :=
  (ComputableInPolyTime.sumInl _ encUnit).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_provePhasePending :
    ComputableInPolyTime NIZKProvePhase.pending encBits (dec_enc% provePhaseDecoder) :=
  (ComputableInPolyTime.sumInl encBits encBits).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_provePhaseDelivered :
    ComputableInPolyTime NIZKProvePhase.delivered encBits (dec_enc% provePhaseDecoder) :=
  (ComputableInPolyTime.sumInr encBits encBits).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_verifyPhasePending :
    ComputableInPolyTime (fun p : List Bool × List Bool => NIZKVerifyPhase.pending p.1 p.2)
      (encProd encBits encBits) (dec_enc% verifyPhaseDecoder) :=
  (ComputableInPolyTime.sumInl (encProd encBits encBits) encBool).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_provePhaseEquiv :
    ComputableInPolyTime provePhaseEquiv (dec_enc% provePhaseDecoder) (encSum encBits encBits) :=
  .of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_verifyPhaseEquiv :
    ComputableInPolyTime verifyPhaseEquiv (dec_enc% verifyPhaseDecoder)
      (encSum (encProd encBits encBits) encBool) :=
  .of_eq fun _ => rfl

@[local fun_prop]
private theorem computable_lookupVerify :
    ComputableInPolyTime
      (fun p : List (Bool × List Bool × List Bool) × (List Bool × List Bool) =>
        NIZKState.lookupVerify p.1 p.2.1 p.2.2)
      (encProd (encList (encProd encBool (encProd encBits encBits))) (encProd encBits encBits))
      (encSilentOption encBool) := by
  have heq : (fun p : List (Bool × List Bool × List Bool) × (List Bool × List Bool) =>
        NIZKState.lookupVerify p.1 p.2.1 p.2.2) =
      fun p => (p.1.find? fun e => e.2.1 == p.2.1 && e.2.2 == p.2.2).map Prod.fst := by
    funext ⟨tbl, stmt, proof⟩
    induction tbl with
    | nil => rfl
    | cons entry _ ih =>
      rcases entry with ⟨ok, s₀, p₀⟩
      simp only [NIZKState.lookupVerify, List.find?]
      split_ifs with h <;> simp [h, ih]
  rw [heq]
  realize_ppt

private theorem computable_handleLookup {Ctx E A B Out : Type}
    {encCtx : Ctx ↪ List Bool} {encE : E ↪ List Bool}
    {encA : A ↪ List Bool} {encB : B ↪ List Bool} {encOut : Out ↪ List Bool}
    {entries : Ctx → List E} {handle : Ctx → ℕ} {toSum : E → A ⊕ B}
    {onNone : Ctx → Out} {onLeft : Ctx → E → A → Out} {onRight : Ctx → E → B → Out}
    (hentries : ComputableInPolyTime entries encCtx (encList encE))
    (hhandle : ComputableInPolyTime handle encCtx encNat)
    (htoSum : ComputableInPolyTime toSum encE (encSum encA encB))
    (hnone : ComputableInPolyTime onNone encCtx encOut)
    (hleft : ComputableInPolyTime (fun p : (Ctx × E) × A => onLeft p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx encE) encA) encOut)
    (hright : ComputableInPolyTime (fun p : (Ctx × E) × B => onRight p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx encE) encB) encOut) :
    ComputableInPolyTime
      (fun c : Ctx =>
        match (entries c)[handle c]? with
        | none => onNone c
        | some e => match toSum e with
          | .inl a => onLeft c e a
          | .inr b => onRight c e b)
      encCtx encOut := by
  have _ := (ComputableInPolyTime.listGetElem?_binary encE).comp (hentries.prod hhandle)
  refine (by realize_ppt : ComputableInPolyTime
    (fun c : Ctx =>
      ((entries c)[handle c]?).elim (onNone c) fun e =>
        (toSum e).elim (fun a => onLeft c e a) (fun b => onRight c e b))
    encCtx encOut).of_enc_eq fun c => congrArg encOut ?_
  cases (entries c)[handle c]? with
  | none => rfl
  | some e =>
    dsimp only [Option.elim]
    cases toSum e <;> rfl

private theorem computable_onProveHandle {n : ℕ} {Ctx Out : Type}
    {encCtx : Ctx ↪ List Bool} {encOut : Out ↪ List Bool}
    {st : Ctx → NIZKState n} {h : Ctx → ℕ}
    {onNone : Ctx → Out} {onPending onDelivered : Ctx → NIZKProveEntry n → List Bool → Out}
    (hst : ComputableInPolyTime st encCtx (encNIZKState n))
    (hh : ComputableInPolyTime h encCtx encNat)
    (hnone : ComputableInPolyTime onNone encCtx encOut)
    (hp : ComputableInPolyTime
      (fun p : (Ctx × NIZKProveEntry n) × List Bool => onPending p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx (encNIZKProveEntry n)) encBits) encOut)
    (hd : ComputableInPolyTime
      (fun p : (Ctx × NIZKProveEntry n) × List Bool => onDelivered p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx (encNIZKProveEntry n)) encBits) encOut) :
    ComputableInPolyTime
      (fun c : Ctx =>
        match (st c).proveEntries[h c]? with
        | some e => match e.phase with
          | .pending stmt => onPending c e stmt
          | .delivered pf => onDelivered c e pf
        | none => onNone c)
      encCtx encOut :=
  (computable_handleLookup (entries := fun c => (st c).proveEntries) (handle := h)
    (toSum := fun e => provePhaseEquiv e.phase) (by realize_ppt) hh (by realize_ppt)
    hnone hp hd).of_enc_eq fun c => congrArg encOut <| by
      rcases (st c).proveEntries[h c]? with _ | ⟨_, _ | _⟩ <;> rfl

private theorem computable_onVerifyHandle {n : ℕ} {Ctx Out : Type}
    {encCtx : Ctx ↪ List Bool} {encOut : Out ↪ List Bool}
    {st : Ctx → NIZKState n} {h : Ctx → ℕ}
    {onNone : Ctx → Out}
    {onPending : Ctx → NIZKVerifyEntry n → List Bool × List Bool → Out}
    {onSettled : Ctx → NIZKVerifyEntry n → Bool → Out}
    (hst : ComputableInPolyTime st encCtx (encNIZKState n))
    (hh : ComputableInPolyTime h encCtx encNat)
    (hnone : ComputableInPolyTime onNone encCtx encOut)
    (hp : ComputableInPolyTime
      (fun p : (Ctx × NIZKVerifyEntry n) × (List Bool × List Bool) => onPending p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx (encNIZKVerifyEntry n)) (encProd encBits encBits)) encOut)
    (hs : ComputableInPolyTime
      (fun p : (Ctx × NIZKVerifyEntry n) × Bool => onSettled p.1.1 p.1.2 p.2)
      (encProd (encProd encCtx (encNIZKVerifyEntry n)) encBool) encOut) :
    ComputableInPolyTime
      (fun c : Ctx =>
        match (st c).verifyEntries[h c]? with
        | some e => match e.phase with
          | .pending stmt pf => onPending c e (stmt, pf)
          | .settled ok => onSettled c e ok
        | none => onNone c)
      encCtx encOut :=
  (computable_handleLookup (entries := fun c => (st c).verifyEntries) (handle := h)
    (toSum := fun e => verifyPhaseEquiv e.phase) (by realize_ppt) hh (by realize_ppt)
    hnone hp hs).of_enc_eq fun c => congrArg encOut <| by
      rcases (st c).verifyEntries[h c]? with _ | ⟨_, ⟨_, _⟩ | _⟩ <;> rfl

private theorem computable_partyProveEntries (n : ℕ) :
    ComputableInPolyTime (fun p : NIZKState n × Fin (n + 1) => p.1.partyProveEntries p.2)
      (encProd (encNIZKState n) (encFinEnum (Fin (n + 1))))
      (encList (encNIZKProveEntry n)) := by
  realize_ppt [NIZKState.partyProveEntries]

private theorem computable_partyVerifyEntries (n : ℕ) :
    ComputableInPolyTime (fun p : NIZKState n × Fin (n + 1) => p.1.partyVerifyEntries p.2)
      (encProd (encNIZKState n) (encFinEnum (Fin (n + 1))))
      (encList (encNIZKVerifyEntry n)) := by
  realize_ppt [NIZKState.partyVerifyEntries]

private theorem computable_fnizkOnInput (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hstmt : ComputableInPolyTime stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime witBound encUnary encUnary)
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × NIZKInput) × NIZKState n =>
        fnizkOnInput R stmtBound witBound proofBound p.1.1 p.1.2 p.2)
      (encProd (nizkPartyPort n).query (encNIZKState n))
      (encProd (nizkPartyPort n).reply (encNIZKState n)) := by
  have _ := computable_partyProveEntries n
  have _ := computable_partyVerifyEntries n
  have _ : ComputableInPolyTime nizkInputEquiv nizkInputPort.query
      (encSum (encProd encBits encBits)
        (encSum encNat (encSum (encProd encBits encBits) encNat))) := .of_eq fun _ => rfl
  let fn := fnizkOnInput (n := n) R stmtBound witBound proofBound
  let encP := encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) encNat
  let encOut := encProd (nizkPartyPort n).reply (encNIZKState n)
  let pollP (p : (Fin (n + 1) × NIZKState n) × ℕ) := fn p.1.1 (.pollProof p.2) p.1.2
  let pollV (p : (Fin (n + 1) × NIZKState n) × ℕ) := fn p.1.1 (.pollVerify p.2) p.1.2
  have _ : ComputableInPolyTime pollP encP encOut :=
    (computable_handleLookup (entries := fun p : (Fin (n + 1) × NIZKState n) × ℕ =>
        p.1.2.partyProveEntries p.1.1) (handle := Prod.snd)
      (toSum := fun e => provePhaseEquiv e.phase) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (onNone := fun p => (none, p.1.2))
      (onLeft := fun p _ _ => (none, p.1.2)) (onRight := fun p _ π => (some (.proof π), p.1.2))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨⟨i, s⟩, h⟩ =>
        congrArg _ <| by
          dsimp only [pollP, fn, fnizkOnInput]
          rcases (s.partyProveEntries i)[h]? with _ | ⟨_, _ | _⟩ <;> rfl
  have _ : ComputableInPolyTime pollV encP encOut :=
    (computable_handleLookup (entries := fun p : (Fin (n + 1) × NIZKState n) × ℕ =>
        p.1.2.partyVerifyEntries p.1.1) (handle := Prod.snd)
      (toSum := fun e => verifyPhaseEquiv e.phase) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (onNone := fun p => (none, p.1.2))
      (onLeft := fun p _ _ => (none, p.1.2)) (onRight := fun p _ ok => (some (.verified ok), p.1.2))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨⟨i, s⟩, h⟩ =>
        congrArg _ <| by
          dsimp only [pollV, fn, fnizkOnInput]
          rcases (s.partyVerifyEntries i)[h]? with _ | ⟨_, ⟨_, _⟩ | _⟩ <;> rfl
  refine (by realize_ppt [fn, fnizkOnInput] : ComputableInPolyTime
    (fun p : (Fin (n + 1) × NIZKInput) × NIZKState n => (nizkInputEquiv p.1.2).elim
      (fun sw => fn p.1.1 (.prove sw.1 sw.2) p.2) (Sum.elim (fun h => pollP ((p.1.1, p.2), h))
        (Sum.elim (fun sp => fn p.1.1 (.verify sp.1 sp.2) p.2) (fun h => pollV ((p.1.1, p.2), h)))))
    (encProd (nizkPartyPort n).query (encNIZKState n)) encOut).of_enc_eq
    fun ⟨⟨_, x⟩, _⟩ => by cases x <;> rfl

private theorem computable_pendingEntries {n : ℕ} {E A B : Type}
    {encE : E ↪ List Bool} {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {entries : NIZKState n → List E} {toSum : E → A ⊕ B} (dA : A)
    (hentries : ComputableInPolyTime entries (encNIZKState n) (encList encE))
    (htoSum : ComputableInPolyTime toSum encE (encSum encA encB)) :
    ComputableInPolyTime
      (fun s : NIZKState n => (entries s).zipIdx.filterMap fun p =>
        match toSum p.1 with | .inl a => some (p.2, a) | .inr _ => none)
      (encNIZKState n) (encList (encProd encNat encA)) := by
  have heq : (fun s : NIZKState n => (entries s).zipIdx.filterMap fun p =>
        match toSum p.1 with | .inl a => some (p.2, a) | .inr _ => none) = fun s =>
      ((entries s).zipIdx.filter fun p => Sum.elim (fun _ => true) (fun _ => false) (toSum p.1)).map
        fun p => (p.2, Sum.elim id (fun _ => dA) (toSum p.1)) := by
    funext s
    generalize (entries s).zipIdx = l
    induction l with
    | nil => rfl
    | cons p _ ih => cases h : toSum p.1 <;> simp [h, ih]
  rw [heq]
  realize_ppt

@[local fun_prop]
private theorem computable_pendingProves (n : ℕ) :
    ComputableInPolyTime (NIZKState.pendingProves (n := n))
      (encNIZKState n) (encList (encProd encNat encBits)) :=
  (computable_pendingEntries (entries := fun s : NIZKState n => s.proveEntries)
    (toSum := fun e : NIZKProveEntry n => provePhaseEquiv e.phase) [] (by realize_ppt)
    (by realize_ppt)).of_enc_eq fun s => congrArg _ <|
      congrArg (List.filterMap · s.proveEntries.zipIdx) (funext fun ⟨⟨_, ph⟩, _⟩ => by
        cases ph <;> rfl)

@[local fun_prop]
private theorem computable_pendingVerifies (n : ℕ) :
    ComputableInPolyTime (NIZKState.pendingVerifies (n := n))
      (encNIZKState n) (encList (encProd encNat (encProd encBits encBits))) :=
  (computable_pendingEntries (entries := fun s : NIZKState n => s.verifyEntries)
    (toSum := fun e : NIZKVerifyEntry n => verifyPhaseEquiv e.phase) ([], []) (by realize_ppt)
    (by realize_ppt)).of_enc_eq fun s => congrArg _ <|
      congrArg (List.filterMap · s.verifyEntries.zipIdx) (funext fun ⟨⟨_, ph⟩, _⟩ => by
        cases ph <;> rfl)

private theorem computable_fnizkOnBackdoor (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hwit : ComputableInPolyTime witBound encUnary encUnary)
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : NIZKBackQ × NIZKState n => fnizkOnBackdoor R witBound proofBound p.1 p.2)
      (encProd nizkBackPort.query (encNIZKState n))
      (encProd nizkBackPort.reply (encNIZKState n)) := by
  have _ : ComputableInPolyTime nizkBackQEquiv nizkBackPort.query
      (encSum encUnit
        (encSum (encProd encNat encBits) (encProd encNat (encSilentOption encBits)))) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun o : Option Bool => o != some false)
      (encSilentOption encBool) encBool := .of_finite _
  let fn := fnizkOnBackdoor (n := n) R witBound proofBound
  let encOut := encProd nizkBackPort.reply (encNIZKState n)
  let delP (p : (ℕ × List Bool) × NIZKState n) := fn (.deliverProof p.1.1 p.1.2) p.2
  let delV (p : (ℕ × Option (List Bool)) × NIZKState n) := fn (.deliverVerify p.1.1 p.1.2) p.2
  have _ : ComputableInPolyTime delP (encProd (encProd encNat encBits) (encNIZKState n)) encOut :=
    computable_onProveHandle (st := fun p : (ℕ × List Bool) × NIZKState n => p.2)
      (h := fun p => p.1.1) (onNone := fun p => (NIZKBackR.ack, p.2))
      (onDelivered := fun p _ _ => (.ack, p.2))
      (onPending := fun p e stmt => if p.2.acceptsProof proofBound stmt p.1.2 then
        (.ack, { p.2 with
          proveEntries := p.2.proveEntries.set p.1.1 { e with phase := .delivered p.1.2 }
          accepted := (p.1.2, stmt) :: p.2.accepted }) else (.ack, p.2))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt [NIZKState.acceptsProof]) (by realize_ppt)
  have _ : ComputableInPolyTime delV
      (encProd (encProd encNat (encSilentOption encBits)) (encNIZKState n)) encOut :=
    (computable_onVerifyHandle (st := Prod.snd) (h := fun p => p.1.1)
      (onNone := fun p => (.ack, p.2)) (onSettled := fun p _ _ => (.ack, p.2))
      (onPending := fun p e sp =>
        let r := if p.2.accepted.any (fun a => a.1 == sp.2 && a.2 == sp.1) then
            (true, p.2.verifyTable)
          else (NIZKState.lookupVerify p.2.verifyTable sp.1 sp.2).elim
            (let ok := p.1.2.elim false fun w =>
               decide (w.length ≤ witBound p.2.secParam) && R p.2.secParam sp.1 w
             (ok, (ok, sp.1, sp.2) :: p.2.verifyTable)) fun b => (b, p.2.verifyTable)
        (.ack, { p.2 with
          verifyEntries := p.2.verifyEntries.set p.1.1 { e with phase := .settled r.1 }
          verifyTable := r.2 }))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)).of_enc_eq fun ⟨⟨h, wit?⟩, s⟩ => congrArg _ <| by
        dsimp only [delV, fn, fnizkOnBackdoor]
        rcases s.verifyEntries[h]? with _ | ⟨_, ⟨stmt, proof⟩ | _⟩ <;> try rfl
        dsimp only [NIZKState.verdict]
        split_ifs <;> try rfl
        cases NIZKState.lookupVerify s.verifyTable stmt proof <;> cases wit? <;> rfl
  refine (by realize_ppt : ComputableInPolyTime
    (fun p : NIZKBackQ × NIZKState n => (nizkBackQEquiv p.1).elim
      (fun _ => (NIZKBackR.pending p.2.pendingProves p.2.pendingVerifies, p.2))
      (Sum.elim (fun hp => delP (hp, p.2)) (fun hw => delV (hw, p.2))))
    (encProd nizkBackPort.query (encNIZKState n)) encOut).of_enc_eq fun ⟨q, _⟩ => by cases q <;> rfl

/-- Uniform strict-PPT certificate for `fnizk` given polynomial-time relation `R` and polynomial
length bounds `stmtBound`, `witBound`, `proofBound`. -/
theorem fnizk_isPPT (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hstmt : ComputableInPolyTime stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime witBound encUnary encUnary)
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    (fnizk n R stmtBound witBound proofBound).IsPPT (nizkPartyPort n) nizkBackPort := by
  refine ⟨{
    stateCodec := WordCodec.ofDecoder (nizkStateDecoder n)
    init := by realize_ppt [fnizk, WordCodec.ofDecoder]
    onInput := by
      have _ := computable_fnizkOnInput n hR hstmt hwit hproof
      realize_ppt [IdealFunctionality.wordStep, fnizk, WordCodec.ofDecoder, StateT.run]
    onBackdoor := by
      have _ := computable_fnizkOnBackdoor n hR hwit hproof
      realize_ppt [IdealFunctionality.wordStep, fnizk, WordCodec.ofDecoder, StateT.run]
    normalize := (nizkStateDecoder n).computableInPolyTime.encoding_comp
    growth := fun req => 12 * req.length + 8 * n + 16
    growth_poly := PolyBounded.of_forall_le (8 * n + 28) 1 fun w => by
      simp only [pow_one, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
    preserve_onInput := fnizk_preserve_onInput n R stmtBound witBound proofBound
    preserve_onBackdoor := fnizk_preserve_onBackdoor n R stmtBound witBound proofBound }⟩

end Cslib.Crypto.Protocols.UC
