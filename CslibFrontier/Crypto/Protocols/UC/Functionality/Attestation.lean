/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Ideal UC Hardware Attestation Functionality (`fatt` and `fattNoCounter`)

Ideal definitions, transitions, four-tier `simp`/`scoped grind` API, reachable state invariant
`AttestState.Inv`, unconditional stale-blob rejection, zero oracle call budget, and universal-
simulator UC rollback separation for the hardware-rooted trusted execution and remote-attestation
ideal functionality `fatt := fattWith true` and its rollback-vulnerable non-monotonic variant
`fattNoCounter := fattWith false`.

This is an original library construction in `cslib-frontier`'s pull-based, static-corruption UC
execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`), adapting the attested
execution abstraction of Rafael Pass, Elaine Shi, and Florian Tramèr (*Formal Abstractions for
Attested Execution Secure Processors*, EUROCRYPT 2017) with monotonic-counter sealed storage. It
is not a literal transcription of a published push-model ITM box. The real protocol `piAttest`,
simulator `attestSim`, quote-unforgeability reductions, concrete honest-host (`0 ∉ C`) and
corrupted-host (`0 ∈ C`) UC comparison theorems, and oracle rollback game live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation.lean` and
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/QuoteGame.lean`, with word ports,
strict oracle-PPT cut forger (`attestCutForger`), and computational UC closeness (`attest_close`)
in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/Ports.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/ForgerCertificate.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/Realize.lean`; profile-restricted
`UC.Computational.EmulatesOn` (requiring a `PPTCertificate` for `attestSim`) and Byzantine
secret-key exposure remain tracked in #5293 and #8377.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------------------+
| Ideal Functionality fatt := fattWith true (fattNoCounter := fattWith false)                 |
| Parties: 0 (attested hardware platform / enclave host), 1 (remote verifier).                |
| Init(kappa, C): hostCorrupt := (0 in C); empty enclaves, slots, logs, and sealedBlobs.      |
+---------------------------------------------------------------------------------------------+
| Party 0 (platform) -- AttestSlots.onHost checkEpoch:                                        |
|   install eid prog: write-once (eid -> { prog, epoch := 0, sealed := none }); returns bool. |
|   attest eid inp out: if eid installed with prog and pendingAttest = none, queue statement. |
|   pollQuote: non-consuming read quoteOut.map .quote.                                        |
|   sealState eid payload: increment epoch' := rec.epoch + 1, set rec.sealed := some payload, |
|     log blob := { eid, prog, epoch', payload }, return some blob.                           |
|   unsealState eid blob: accept iff eid installed with rec, blob in sealedBlobs,             |
|     blob.eid = eid, blob.prog = rec.prog, and (!checkEpoch || blob.epoch = rec.epoch).      |
| Party 1 (verifier) -- AttestSlots.onVerifier:                                               |
|   verify stmt quote: if pendingVerify = none, queue (stmt, quote) and clear verifyOut.      |
|   pollVerify: non-consuming read verifyOut.map .verified.                                   |
+---------------------------------------------------------------------------------------------+
| Backdoor -- fattOnBackdoor:                                                                 |
|   listEnclaves / pollAttest / pollVerify: read EnclaveView metadata or pending slots.       |
|   deliverQuote sig: if pendingAttest = some stmt and acceptsQuote stmt sig, deliver sig and |
|     prepend (stmt, sig) to quoteLog.                                                        |
|   deliverVerify ok: answer pending (stmt, quote) via 4-rule AttestState.verdict:            |
|     (1) completeness; (2) unforgeability (!hostCorrupt and unquoted => false);              |
|     (3) verifyTable consistency; (4) simulator choice ok.                                   |
+---------------------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Main definitions

* `EnclaveRecord`, `EnclaveView`, `QuoteStatement`, `SealedBlob`: ideal enclave, quote-statement,
  and sealed-storage domain records.
* `AttestInput`, `AttestOutput`, `AttestBackQ`, `AttestBackR`, `AttestSlots`, `AttestState`:
  party/backdoor ports and shared enclave/slot state.
* `AttestSlots.getEnclave`, `AttestSlots.setEnclave`, `AttestSlots.enclaveViews`,
  `AttestSlots.enclaveEpoch`, `lookupAttestVerify`, `hasQuotedStmt`, `hasQuotedPair`,
  `AttestState.acceptsQuote`, `AttestState.verdict`: ledger lookups and four-rule verification.
* `AttestSlots.onHost`, `AttestSlots.onVerifier`, `AttestSlots.onInput`, `fattOnInputWith`,
  `fattOnInput`, `fattOnBackdoor`, `fattWith`, `fatt`, `fattNoCounter`: parametric ideal hardware
  attestation functionality and rollback-vulnerable variant.
* `AttestState.Inv`: reachable state invariant (measured-boot integrity, epoch-bound sealed-blob
  consistency, and verification ledger consistency).
* `rollbackEnv`: UC environment separating `fattNoCounter` from `fatt` whenever `0 ∉ C`.

## Main results

* `AttestState.verdict_spec`, `AttestState.verdict_of_unquoted`: four-rule verification
  specification and unconditional honest-host ideal quote unforgeability.
* `AttestState.prog_eq_of_onInputWith`: write-once measured-boot immutability.
* `AttestState.epoch_le_of_onInputWith`, `AttestState.epoch_lt_after_seal`,
  `AttestState.epoch_le_of_onBackdoor`: monotonic epoch evolution (registered as
  `scoped grind_pattern` rules).
* `AttestState.inv_init`, `AttestState.Inv.onInputWith`, `AttestState.Inv.onBackdoor`: invariant
  preservation across all party inputs and backdoor queries.
* `unseal_stale_eq_none`, `unseal_fatt_eq_current`: unconditional stale-epoch rejection and
  exact-epoch payload uniqueness on `fatt`.
* `fattWith_isBounded`, `fattWith_polyBounded`: zero oracle call budget per activation.
* `eval_exec_fattWith_rollbackEnv`, `advantage_fattNoCounter_fatt_rollbackEnv`: exact universal-
  simulator UC advantage `1` separating `fattNoCounter` from `fatt` for every adversary `A`,
  simulator `S`, and corruption set `C` with `0 ∉ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities.
* Background context: R. Pass, E. Shi, and F. Tramèr, *Formal Abstractions for Attested Execution
  Secure Processors*, EUROCRYPT 2017.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc map_upsertAssoc)

/-! ### Domain records -/

/-- Per-enclave state: write-once `prog`, strictly increasing `epoch`, and latest `sealed`. -/
structure EnclaveRecord : Type where
  /-- Installed enclave binary code (immutable once registered). -/
  prog : List Bool
  /-- Monotonic storage epoch counter, starting at `0` and incremented by `1` on every seal. -/
  epoch : ℕ := 0
  /-- Latest sealed payload bound to `epoch`, if any. -/
  sealed : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- Backdoor-visible enclave metadata (`prog` and `epoch`, erasing sealed payload contents). -/
structure EnclaveView : Type where
  /-- Installed enclave code bitstring. -/
  prog : List Bool
  /-- Current monotonic storage epoch counter. -/
  epoch : ℕ
  deriving DecidableEq, Repr

/-- Project an enclave record onto its metadata view, erasing `sealed`. -/
def EnclaveRecord.toView (r : EnclaveRecord) : EnclaveView :=
  { prog := r.prog, epoch := r.epoch }

/-- Unfolding equation for `EnclaveRecord.toView`. -/
@[simp, scoped grind =] theorem EnclaveRecord.toView_mk
    (prog : List Bool) (epoch : ℕ) (sealed : Option (List Bool)) :
    (EnclaveRecord.mk prog epoch sealed).toView = { prog := prog, epoch := epoch } := rfl

/-- Attestation statement claiming enclave `eid` running `prog` produced `out` on `inp`. -/
structure QuoteStatement : Type where
  /-- Enclave identifier. -/
  eid : List Bool
  /-- Installed enclave program code. -/
  prog : List Bool
  /-- Execution input bound by the quote. -/
  inp : List Bool
  /-- Execution output bound by the quote. -/
  out : List Bool
  deriving DecidableEq, Repr

/-- Sealed storage blob binding `(eid, prog, epoch, payload)`. -/
structure SealedBlob : Type where
  /-- Enclave identifier that created the blob. -/
  eid : List Bool
  /-- Enclave program code bound to the blob. -/
  prog : List Bool
  /-- Monotonic epoch counter at sealing time. -/
  epoch : ℕ
  /-- Sealed payload bytes. -/
  payload : List Bool
  deriving DecidableEq, Repr

/-! ### Ideal UC hardware attestation functionality `fatt` and variant `fattNoCounter` -/

/-- Party inputs: party `0` (platform) calls `install`/`attest`/`pollQuote`/`sealState`/
`unsealState`; party `1` (verifier) calls `verify`/`pollVerify`. -/
inductive AttestInput : Type
  | install (eid prog : List Bool)
  | attest (eid inp out : List Bool)
  | pollQuote
  | sealState (eid payload : List Bool)
  | unsealState (eid : List Bool) (blob : SealedBlob)
  | verify (stmt : QuoteStatement) (quote : List Bool)
  | pollVerify
  deriving DecidableEq, Repr

/-- Party outputs of `fatt`, `fattNoCounter`, and `piAttest`. -/
inductive AttestOutput : Type
  | installed (ok : Bool)
  | quote (sig : List Bool)
  | sealed (blob : Option SealedBlob)
  | unsealed (payload : Option (List Bool))
  | verified (ok : Bool)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fatt` and `fattNoCounter`. -/
inductive AttestBackQ : Type
  | listEnclaves
  | pollAttest
  | deliverQuote (sig : List Bool)
  | pollVerify
  | deliverVerify (ok : Bool)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fatt` and `fattNoCounter`. -/
inductive AttestBackR : Type
  | enclaveList (views : List (List Bool × EnclaveView))
  | attestPending (stmt : Option QuoteStatement)
  | verifyPending (req : Option (QuoteStatement × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Shared enclave registry, sealed-blob store, and pull-exchange slots reused by both `fatt` and
`piAttest`. -/
structure AttestSlots : Type where
  /-- Installed enclaves, keyed by `eid`. -/
  enclaves : List (List Bool × EnclaveRecord) := []
  /-- Pending attestation request waiting for delivery. -/
  pendingAttest : Option QuoteStatement := none
  /-- Last delivered attestation quote bytes. -/
  quoteOut : Option (List Bool) := none
  /-- Pending verification request waiting for delivery. -/
  pendingVerify : Option (QuoteStatement × List Bool) := none
  /-- Last verification verdict. -/
  verifyOut : Option Bool := none
  /-- Log of legitimately sealed blobs. -/
  sealedBlobs : List SealedBlob := []
  deriving DecidableEq, Repr

/-- Private state of `fatt` and `fattNoCounter`, extending `AttestSlots` with `hostCorrupt` and the
ideal attestation ledgers `quoteLog` and `verifyTable`. -/
structure AttestState extends AttestSlots where
  /-- Whether party `0` (hardware platform) is statically corrupted (`0 ∈ C`). -/
  hostCorrupt : Bool
  /-- Ideal log of honestly delivered `(stmt, quote)` pairs, newest first. -/
  quoteLog : List (QuoteStatement × List Bool) := []
  /-- Recorded verdicts `(ok, stmt, quote)`, newest first. -/
  verifyTable : List (Bool × QuoteStatement × List Bool) := []
  deriving DecidableEq, Repr

/-- Look up the installed record of enclave `eid` in `p`. -/
def AttestSlots.getEnclave (p : AttestSlots) (eid : List Bool) : Option EnclaveRecord :=
  p.enclaves.lookup eid

/-- Update enclave `eid` in place via `upsertAssoc`. -/
def AttestSlots.setEnclave (p : AttestSlots) (eid : List Bool) (r : EnclaveRecord) :
    AttestSlots :=
  { p with enclaves := upsertAssoc eid r p.enclaves }

/-- Backdoor-visible metadata views of all installed enclaves (never sealed payloads). -/
def AttestSlots.enclaveViews (p : AttestSlots) : List (List Bool × EnclaveView) :=
  p.enclaves.map fun e => (e.1, e.2.toView)

/-- Current monotonic epoch counter of enclave `eid` (`0` if not installed). -/
def AttestSlots.enclaveEpoch (p : AttestSlots) (eid : List Bool) : ℕ :=
  match p.getEnclave eid with
  | some r => r.epoch
  | none => 0

/-- Fresh initial slots have no installed enclaves. -/
@[simp, scoped grind =] theorem AttestSlots.getEnclave_default (eid : List Bool) :
    ({} : AttestSlots).getEnclave eid = none := rfl

/-- Lookup law for `getEnclave` after `setEnclave`. -/
@[simp, scoped grind =] theorem AttestSlots.getEnclave_setEnclave (p : AttestSlots)
    (eid eid' : List Bool) (r : EnclaveRecord) :
    (p.setEnclave eid r).getEnclave eid' = if eid' = eid then some r else p.getEnclave eid' := by
  simp only [AttestSlots.getEnclave, AttestSlots.setEnclave, lookup_upsertAssoc]

/-- `setEnclave` preserves `sealedBlobs`. -/
@[simp, scoped grind =] theorem AttestSlots.setEnclave_sealedBlobs (p : AttestSlots)
    (eid : List Bool) (r : EnclaveRecord) : (p.setEnclave eid r).sealedBlobs = p.sealedBlobs := rfl

/-- `setEnclave` updates `enclaveViews` in place via `upsertAssoc`. -/
@[simp, scoped grind =] theorem AttestSlots.enclaveViews_setEnclave (p : AttestSlots)
    (eid : List Bool) (r : EnclaveRecord) :
    (p.setEnclave eid r).enclaveViews = upsertAssoc eid r.toView p.enclaveViews :=
  map_upsertAssoc EnclaveRecord.toView eid r p.enclaves

/-- `enclaveEpoch` after `setEnclave`. -/
@[scoped grind =] theorem AttestSlots.enclaveEpoch_setEnclave (p : AttestSlots)
    (eid eid' : List Bool) (r : EnclaveRecord) :
    (p.setEnclave eid r).enclaveEpoch eid' =
      if eid' = eid then r.epoch else p.enclaveEpoch eid' := by
  simp only [AttestSlots.enclaveEpoch, AttestSlots.getEnclave_setEnclave]
  split_ifs <;> rfl

/-! ### Ledger lookups and four-rule verification semantics -/

/-- Look up the newest recorded verification verdict for `(stmt, quote)`. -/
def lookupAttestVerify : List (Bool × QuoteStatement × List Bool) →
    QuoteStatement → List Bool → Option Bool
  | [], _, _ => none
  | (ok, stmt₀, quote₀) :: tbl, stmt, quote =>
    if stmt₀ = stmt ∧ quote₀ = quote then some ok else lookupAttestVerify tbl stmt quote

/-- Empty verification table yields `none`. -/
@[simp, scoped grind =] theorem lookupAttestVerify_nil (stmt : QuoteStatement) (quote : List Bool) :
    lookupAttestVerify [] stmt quote = none := rfl

/-- Unfolding equation for `lookupAttestVerify` on `cons`. -/
@[simp, scoped grind =] theorem lookupAttestVerify_cons (ok : Bool) (stmt₀ : QuoteStatement)
    (quote₀ : List Bool) (tbl : List (Bool × QuoteStatement × List Bool))
    (stmt : QuoteStatement) (quote : List Bool) :
    lookupAttestVerify ((ok, stmt₀, quote₀) :: tbl) stmt quote =
      if stmt₀ = stmt ∧ quote₀ = quote then some ok else lookupAttestVerify tbl stmt quote := rfl

/-- Whether some honest quote for `stmt` was delivered. -/
def hasQuotedStmt (log : List (QuoteStatement × List Bool)) (stmt : QuoteStatement) : Bool :=
  log.any fun (stmt₀, _) => stmt₀ == stmt

/-- Whether the exact pair `(stmt, quote)` was honestly delivered. -/
def hasQuotedPair (log : List (QuoteStatement × List Bool))
    (stmt : QuoteStatement) (quote : List Bool) : Bool :=
  log.any fun (stmt₀, quote₀) => stmt₀ == stmt && quote₀ == quote

/-- `hasQuotedPair` decides membership in `quoteLog`. -/
@[scoped grind =] theorem hasQuotedPair_iff {log : List (QuoteStatement × List Bool)}
    {stmt : QuoteStatement} {quote : List Bool} :
    hasQuotedPair log stmt quote = true ↔ (stmt, quote) ∈ log := by
  unfold hasQuotedPair
  rw [List.any_eq_true]
  exact ⟨fun ⟨⟨_, _⟩, hm, hp⟩ => by simp_all, fun h => ⟨(stmt, quote), h, by simp⟩⟩

/-- `hasQuotedStmt` decides whether some quote on `stmt` was delivered. -/
@[scoped grind =] theorem hasQuotedStmt_iff {log : List (QuoteStatement × List Bool)}
    {stmt : QuoteStatement} :
    hasQuotedStmt log stmt = true ↔ ∃ quote, (stmt, quote) ∈ log := by
  unfold hasQuotedStmt
  rw [List.any_eq_true]
  exact ⟨fun ⟨⟨_, q⟩, hm, hp⟩ => ⟨q, by simp_all⟩, fun ⟨q, h⟩ => ⟨(stmt, q), h, by simp⟩⟩

/-- A recorded verification verdict is an entry of `verifyTable`. -/
theorem mem_of_lookupAttestVerify {tbl : List (Bool × QuoteStatement × List Bool)}
    {stmt : QuoteStatement} {quote : List Bool} {ok : Bool}
    (h : lookupAttestVerify tbl stmt quote = some ok) :
    (ok, stmt, quote) ∈ tbl := by
  induction tbl with
  | nil => simp at h
  | cons entry tbl ih =>
    obtain ⟨ok₀, stmt₀, quote₀⟩ := entry
    simp only [lookupAttestVerify_cons] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr (ih h))

/-- Pull-model consistency guard for `deliverQuote`. -/
def AttestState.acceptsQuote (s : AttestState) (stmt : QuoteStatement) (sig : List Bool) : Bool :=
  lookupAttestVerify s.verifyTable stmt sig != some false

/-- `acceptsQuote` holds iff `(stmt, sig)` has no recorded `false` verdict. -/
@[simp, scoped grind =] theorem AttestState.acceptsQuote_iff {s : AttestState}
    {stmt : QuoteStatement} {sig : List Bool} :
    s.acceptsQuote stmt sig = true ↔ lookupAttestVerify s.verifyTable stmt sig ≠ some false := by
  simp [AttestState.acceptsQuote]

/-- Four-rule ideal verification verdict on `(stmt, quote)` given simulator proposal `ok`. -/
def AttestState.verdict (s : AttestState) (stmt : QuoteStatement)
    (quote : List Bool) (ok : Bool) : Bool × List (Bool × QuoteStatement × List Bool) :=
  if hasQuotedPair s.quoteLog stmt quote = true then (true, s.verifyTable)
  else if s.hostCorrupt = false ∧ hasQuotedStmt s.quoteLog stmt = false then
    (false, (false, stmt, quote) :: s.verifyTable)
  else match lookupAttestVerify s.verifyTable stmt quote with
    | some recorded => (recorded, s.verifyTable)
    | none => (ok, (ok, stmt, quote) :: s.verifyTable)

/-- Exhaustive four-rule specification of `AttestState.verdict`. -/
theorem AttestState.verdict_spec (s : AttestState) (stmt : QuoteStatement) (quote : List Bool)
    (ok : Bool) :
    ((stmt, quote) ∈ s.quoteLog ∧ s.verdict stmt quote ok = (true, s.verifyTable)) ∨
      (s.hostCorrupt = false ∧ (∀ q', (stmt, q') ∉ s.quoteLog) ∧
        s.verdict stmt quote ok = (false, (false, stmt, quote) :: s.verifyTable)) ∨
      ((stmt, quote) ∉ s.quoteLog ∧
        (s.hostCorrupt = false → ∃ q', (stmt, q') ∈ s.quoteLog) ∧
        ((∃ b, lookupAttestVerify s.verifyTable stmt quote = some b ∧
            s.verdict stmt quote ok = (b, s.verifyTable)) ∨
          (lookupAttestVerify s.verifyTable stmt quote = none ∧
            s.verdict stmt quote ok = (ok, (ok, stmt, quote) :: s.verifyTable)))) := by
  by_cases h1 : hasQuotedPair s.quoteLog stmt quote = true
  · exact Or.inl ⟨hasQuotedPair_iff.1 h1, by simp [AttestState.verdict, h1]⟩
  · by_cases h2 : s.hostCorrupt = false ∧ hasQuotedStmt s.quoteLog stmt = false
    · refine Or.inr (Or.inl ⟨h2.1, fun q' hm => ?_, by simp [AttestState.verdict, h1, h2]⟩)
      have hs := hasQuotedStmt_iff.2 ⟨q', hm⟩
      rw [h2.2] at hs
      cases hs
    · refine Or.inr (Or.inr ⟨fun hm => h1 (hasQuotedPair_iff.2 hm), fun hc => ?_, ?_⟩)
      · cases hm : hasQuotedStmt s.quoteLog stmt
        · exact absurd ⟨hc, hm⟩ h2
        · exact hasQuotedStmt_iff.1 hm
      · cases hl : lookupAttestVerify s.verifyTable stmt quote with
        | none => exact Or.inr ⟨rfl, by simp [AttestState.verdict, h1, h2, hl]⟩
        | some b => exact Or.inl ⟨b, rfl, by simp [AttestState.verdict, h1, h2, hl]⟩

/-- **Ideal quote unforgeability:** with an honest hardware platform (`hostCorrupt = false`) and no
honest quote for `stmt`, `AttestState.verdict` unconditionally returns `false`. -/
theorem AttestState.verdict_of_unquoted {s : AttestState} {stmt : QuoteStatement}
    {quote : List Bool} (hc : s.hostCorrupt = false) (hno : ∀ q', (stmt, q') ∉ s.quoteLog)
    (ok : Bool) : (s.verdict stmt quote ok).1 = false := by
  rcases s.verdict_spec stmt quote ok with ⟨hm, -⟩ | ⟨-, -, he⟩ | ⟨-, hn2, -⟩
  · exact (hno quote hm).elim
  · rw [he]
  · obtain ⟨q', hm⟩ := hn2 hc
    exact (hno q' hm).elim

/-! ### Transitions of `AttestSlots`, `fattWith`, `fatt`, and `fattNoCounter` -/

/-- Party `0` (enclave platform) slot transition parameterized by `checkEpoch : Bool`. -/
def AttestSlots.onHost (checkEpoch : Bool) (p : AttestSlots) :
    AttestInput → Option AttestOutput × AttestSlots
  | .install eid prog =>
    match p.getEnclave eid with
    | none => (some (.installed true), p.setEnclave eid { prog := prog })
    | some _ => (some (.installed false), p)
  | .attest eid inp out =>
    match p.getEnclave eid with
    | some r =>
      if p.pendingAttest.isNone then
        let stmt : QuoteStatement := { eid := eid, prog := r.prog, inp := inp, out := out }
        (none, { p with pendingAttest := some stmt, quoteOut := none })
      else (none, p)
    | none => (none, p)
  | .pollQuote => (p.quoteOut.map .quote, p)
  | .sealState eid payload =>
    match p.getEnclave eid with
    | some r =>
      let epoch' := r.epoch + 1
      let blob : SealedBlob := { eid := eid, prog := r.prog, epoch := epoch', payload := payload }
      let p' := p.setEnclave eid { r with epoch := epoch', sealed := some payload }
      (some (.sealed (some blob)), { p' with sealedBlobs := blob :: p'.sealedBlobs })
    | none => (some (.sealed none), p)
  | .unsealState eid blob =>
    match p.getEnclave eid with
    | some r =>
      let epochOk := !checkEpoch || (blob.epoch == r.epoch)
      if p.sealedBlobs.contains blob && blob.eid == eid && blob.prog == r.prog && epochOk then
        (some (.unsealed (some blob.payload)), p)
      else (some (.unsealed none), p)
    | none => (some (.unsealed none), p)
  | _ => (none, p)

/-- Party `1` (remote verifier) slot transition. -/
def AttestSlots.onVerifier (p : AttestSlots) :
    AttestInput → Option AttestOutput × AttestSlots
  | .verify stmt quote =>
    if p.pendingVerify.isNone then
      (none, { p with pendingVerify := some (stmt, quote), verifyOut := none })
    else (none, p)
  | .pollVerify => (p.verifyOut.map .verified, p)
  | _ => (none, p)

/-- Two-party slot transition parameterized by `checkEpoch`. -/
def AttestSlots.onInput (checkEpoch : Bool) (p : AttestSlots) (i : Fin 2)
    (x : AttestInput) : Option AttestOutput × AttestSlots :=
  if i = 0 then p.onHost checkEpoch x else p.onVerifier x

/-- Party-port transition of `fattWith checkEpoch`. -/
def fattOnInputWith (checkEpoch : Bool) (i : Fin 2) (x : AttestInput) (s : AttestState) :
    Option AttestOutput × AttestState :=
  let res := s.toAttestSlots.onInput checkEpoch i x
  (res.1, { s with toAttestSlots := res.2 })

/-- Party-port transition of monotonic-counter-bound `fatt` (`checkEpoch = true`). -/
abbrev fattOnInput : Fin 2 → AttestInput → AttestState → Option AttestOutput × AttestState :=
  fattOnInputWith true

/-- Deterministic backdoor transition shared by `fatt` and `fattNoCounter`. -/
def fattOnBackdoor (q : AttestBackQ) (s : AttestState) : AttestBackR × AttestState :=
  match q with
  | .listEnclaves => (.enclaveList s.enclaveViews, s)
  | .pollAttest => (.attestPending s.pendingAttest, s)
  | .deliverQuote sig =>
    (.ack, match s.pendingAttest with
      | some stmt =>
        if s.acceptsQuote stmt sig then
          { s with pendingAttest := none, quoteOut := some sig,
                   quoteLog := (stmt, sig) :: s.quoteLog }
        else s
      | none => s)
  | .pollVerify => (.verifyPending s.pendingVerify, s)
  | .deliverVerify ok =>
    (.ack, match s.pendingVerify with
      | some (stmt, quote) =>
        let res := s.verdict stmt quote ok
        { s with pendingVerify := none, verifyOut := some res.1, verifyTable := res.2 }
      | none => s)

/-- Parametric ideal hardware attestation functionality (`checkEpoch = true` enforces monotonic
epoch binding on `unsealState`; `false` omits it). -/
def fattWith (checkEpoch : Bool) :
    IdealFunctionality 2 AttestInput AttestOutput AttestBackQ AttestBackR where
  State := AttestState
  init _ C := pure { hostCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s := pure (fattOnInputWith checkEpoch i x s)
  onBackdoor q s := pure (fattOnBackdoor q s)

/-- Ideal hardware-rooted attestation and monotonic-counter sealed-storage functionality `fatt`. -/
abbrev fatt : IdealFunctionality 2 AttestInput AttestOutput AttestBackQ AttestBackR :=
  fattWith true

/-- Rollback-vulnerable variant `fattNoCounter` omitting the monotonic epoch check on unseal. -/
abbrev fattNoCounter : IdealFunctionality 2 AttestInput AttestOutput AttestBackQ AttestBackR :=
  fattWith false

/-! ### Four-tier `simp` and `scoped grind` API for state transitions -/

/-- Party `0` slot input unfolds to `AttestSlots.onHost`. -/
@[simp, scoped grind =] theorem AttestSlots.onInput_zero (checkEpoch : Bool) (p : AttestSlots)
    (x : AttestInput) : p.onInput checkEpoch 0 x = p.onHost checkEpoch x := rfl

/-- Party `1` slot input unfolds to `AttestSlots.onVerifier`. -/
@[simp, scoped grind =] theorem AttestSlots.onInput_one (checkEpoch : Bool) (p : AttestSlots)
    (x : AttestInput) : p.onInput checkEpoch 1 x = p.onVerifier x := rfl

/-- Fresh write-once `install` registers `(eid, { prog })` and returns `some (.installed true)`. -/
@[simp, scoped grind =] theorem AttestSlots.onHost_install_none (checkEpoch : Bool)
    (p : AttestSlots) (eid prog : List Bool) (h : p.getEnclave eid = none) :
    p.onHost checkEpoch (.install eid prog) =
      (some (.installed true), p.setEnclave eid { prog := prog }) := by
  simp [AttestSlots.onHost, h]

/-- Duplicate `install` is a no-op returning `some (.installed false)`. -/
@[simp] theorem AttestSlots.onHost_install_some (checkEpoch : Bool) (p : AttestSlots)
    (eid prog : List Bool) (r : EnclaveRecord) (h : p.getEnclave eid = some r) :
    p.onHost checkEpoch (.install eid prog) = (some (.installed false), p) := by
  simp [AttestSlots.onHost, h]

/-- `pollQuote` reads `quoteOut` without changing slots. -/
@[simp, scoped grind =] theorem AttestSlots.onHost_pollQuote (checkEpoch : Bool)
    (p : AttestSlots) : p.onHost checkEpoch .pollQuote = (p.quoteOut.map .quote, p) := rfl

/-- `sealState` on an installed enclave increments `epoch` by `1` and prepends the new blob. -/
@[simp] theorem AttestSlots.onHost_sealState_some (checkEpoch : Bool) (p : AttestSlots)
    (eid payload : List Bool) (r : EnclaveRecord) (h : p.getEnclave eid = some r) :
    p.onHost checkEpoch (.sealState eid payload) =
      (some (.sealed (some
        { eid := eid, prog := r.prog, epoch := r.epoch + 1, payload := payload })),
        { p.setEnclave eid { r with epoch := r.epoch + 1, sealed := some payload } with
          sealedBlobs := { eid := eid, prog := r.prog, epoch := r.epoch + 1, payload := payload } ::
            p.sealedBlobs }) := by
  simp [AttestSlots.onHost, h]

/-- `sealState` on an uninstalled enclave returns `some (.sealed none)`. -/
@[simp, scoped grind =] theorem AttestSlots.onHost_sealState_none (checkEpoch : Bool)
    (p : AttestSlots) (eid payload : List Bool) (h : p.getEnclave eid = none) :
    p.onHost checkEpoch (.sealState eid payload) = (some (.sealed none), p) := by
  simp [AttestSlots.onHost, h]

/-- `unsealState` on an uninstalled enclave returns `some (.unsealed none)`. -/
@[simp, scoped grind =] theorem AttestSlots.onHost_unsealState_none (checkEpoch : Bool)
    (p : AttestSlots) (eid : List Bool) (blob : SealedBlob) (h : p.getEnclave eid = none) :
    p.onHost checkEpoch (.unsealState eid blob) = (some (.unsealed none), p) := by
  simp [AttestSlots.onHost, h]

/-- `unsealState` never modifies slots. -/
@[simp, scoped grind =] theorem AttestSlots.onHost_unsealState_snd (checkEpoch : Bool)
    (p : AttestSlots) (eid : List Bool) (blob : SealedBlob) :
    (p.onHost checkEpoch (.unsealState eid blob)).2 = p := by
  dsimp only [AttestSlots.onHost]
  cases p.getEnclave eid with
  | none => rfl
  | some _ =>
    dsimp only
    split_ifs <;> rfl

/-- `pollVerify` reads `verifyOut` without changing slots. -/
@[simp, scoped grind =] theorem AttestSlots.onVerifier_pollVerify (p : AttestSlots) :
    p.onVerifier .pollVerify = (p.verifyOut.map .verified, p) := rfl

/-- `AttestSlots.onVerifier` never modifies `enclaves`. -/
@[simp, scoped grind =] theorem AttestSlots.onVerifier_enclaves (p : AttestSlots)
    (x : AttestInput) : (p.onVerifier x).2.enclaves = p.enclaves := by
  cases x with
  | verify _ _ =>
    dsimp only [AttestSlots.onVerifier]
    split_ifs <;> rfl
  | _ => rfl

/-- Party inputs preserve `hostCorrupt` definitionally. -/
@[simp, scoped grind =] theorem fattOnInputWith_hostCorrupt (checkEpoch : Bool) (i : Fin 2)
    (x : AttestInput) (s : AttestState) :
    (fattOnInputWith checkEpoch i x s).2.hostCorrupt = s.hostCorrupt := rfl

/-- Party inputs preserve `quoteLog` definitionally. -/
@[simp, scoped grind =] theorem fattOnInputWith_quoteLog (checkEpoch : Bool) (i : Fin 2)
    (x : AttestInput) (s : AttestState) :
    (fattOnInputWith checkEpoch i x s).2.quoteLog = s.quoteLog := rfl

/-- Party inputs preserve `verifyTable` definitionally. -/
@[simp, scoped grind =] theorem fattOnInputWith_verifyTable (checkEpoch : Bool) (i : Fin 2)
    (x : AttestInput) (s : AttestState) :
    (fattOnInputWith checkEpoch i x s).2.verifyTable = s.verifyTable := rfl

/-- `listEnclaves` backdoor returns `enclaveViews` without changing state. -/
@[simp, scoped grind =] theorem fattOnBackdoor_listEnclaves (s : AttestState) :
    fattOnBackdoor .listEnclaves s = (.enclaveList s.enclaveViews, s) := rfl

/-- `pollAttest` backdoor returns `pendingAttest` without changing state. -/
@[simp, scoped grind =] theorem fattOnBackdoor_pollAttest (s : AttestState) :
    fattOnBackdoor .pollAttest s = (.attestPending s.pendingAttest, s) := rfl

/-- `pollVerify` backdoor returns `pendingVerify` without changing state. -/
@[simp, scoped grind =] theorem fattOnBackdoor_pollVerify (s : AttestState) :
    fattOnBackdoor .pollVerify s = (.verifyPending s.pendingVerify, s) := rfl

/-- Backdoor queries never modify `enclaves`. -/
@[simp, scoped grind =] theorem fattOnBackdoor_enclaves (q : AttestBackQ) (s : AttestState) :
    (fattOnBackdoor q s).2.enclaves = s.enclaves := by
  cases q with
  | deliverQuote _ =>
    dsimp only [fattOnBackdoor]
    split <;> [split_ifs <;> rfl; rfl]
  | deliverVerify _ =>
    dsimp only [fattOnBackdoor]
    split <;> rfl
  | _ => rfl

/-- Backdoor queries preserve `hostCorrupt`. -/
@[simp, scoped grind =] theorem fattOnBackdoor_hostCorrupt (q : AttestBackQ) (s : AttestState) :
    (fattOnBackdoor q s).2.hostCorrupt = s.hostCorrupt := by
  cases q with
  | deliverQuote _ =>
    dsimp only [fattOnBackdoor]
    split <;> [split_ifs <;> rfl; rfl]
  | deliverVerify _ =>
    dsimp only [fattOnBackdoor]
    split <;> rfl
  | _ => rfl

/-- **Write-once measured boot (party inputs):** once `eid` is installed with `r.prog`, no
subsequent party input can unregister it or overwrite `prog`. -/
theorem AttestState.prog_eq_of_onInputWith (checkEpoch : Bool) (i : Fin 2) (x : AttestInput)
    {s : AttestState} {eid : List Bool} {r : EnclaveRecord} (h : s.getEnclave eid = some r) :
    ∃ r', (fattOnInputWith checkEpoch i x s).2.getEnclave eid = some r' ∧ r'.prog = r.prog := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change ∃ r', (s.toAttestSlots.onHost checkEpoch x).2.getEnclave eid = some r' ∧
      r'.prog = r.prog
    cases x with
    | install eid' prog =>
      cases h' : s.toAttestSlots.getEnclave eid' with
      | none =>
        have hne : eid ≠ eid' := fun heq => by
          rw [heq] at h
          exact absurd (h.symm.trans h') (Option.some_ne_none _)
        exact ⟨r, by simp [AttestSlots.onHost_install_none _ _ _ _ h', hne, h], rfl⟩
      | some r₀ =>
        exact ⟨r, by simp [AttestSlots.onHost_install_some _ _ _ _ r₀ h', h], rfl⟩
    | attest eid' _ _ =>
      dsimp only [AttestSlots.onHost]
      cases s.toAttestSlots.getEnclave eid' with
      | none => exact ⟨r, h, rfl⟩
      | some _ =>
        dsimp only
        split_ifs <;> exact ⟨r, h, rfl⟩
    | sealState eid' payload =>
      cases h' : s.toAttestSlots.getEnclave eid' with
      | none => exact ⟨r, by simp [AttestSlots.onHost_sealState_none _ _ _ _ h', h], rfl⟩
      | some r₀ =>
        rw [AttestSlots.onHost_sealState_some _ _ _ _ r₀ h']
        by_cases heq : eid = eid'
        · subst heq
          obtain rfl := Option.some.inj (h.symm.trans h')
          exact ⟨{ r with epoch := r.epoch + 1, sealed := some payload },
            by simp [AttestSlots.getEnclave, AttestSlots.setEnclave], rfl⟩
        · exact ⟨r, by
            change (s.toAttestSlots.setEnclave eid' _).getEnclave eid = some r
            simp [heq, h], rfl⟩
    | unsealState eid' blob =>
      rw [AttestSlots.onHost_unsealState_snd]
      exact ⟨r, h, rfl⟩
    | _ => exact ⟨r, h, rfl⟩
  · refine ⟨r, ?_, rfl⟩
    change (s.toAttestSlots.onVerifier x).2.getEnclave eid = some r
    simpa [AttestSlots.getEnclave] using h

/-- **Monotonic epoch counter (party inputs):** every party input leaves `enclaveEpoch eid`
nondecreasing. -/
theorem AttestState.epoch_le_of_onInputWith (checkEpoch : Bool) (i : Fin 2) (x : AttestInput)
    (s : AttestState) (eid : List Bool) :
    s.enclaveEpoch eid ≤ (fattOnInputWith checkEpoch i x s).2.enclaveEpoch eid := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change s.enclaveEpoch eid ≤ (s.toAttestSlots.onHost checkEpoch x).2.enclaveEpoch eid
    cases x with
    | install eid' prog =>
      cases h' : s.toAttestSlots.getEnclave eid' with
      | none =>
        rw [AttestSlots.onHost_install_none _ _ _ _ h', AttestSlots.enclaveEpoch_setEnclave]
        by_cases heq : eid = eid'
        · subst heq
          simp [AttestSlots.enclaveEpoch, h']
        · simp [heq]
      | some r₀ => rw [AttestSlots.onHost_install_some _ _ _ _ r₀ h']
    | attest eid' _ _ =>
      dsimp only [AttestSlots.onHost]
      cases s.toAttestSlots.getEnclave eid' with
      | none => exact le_rfl
      | some _ =>
        dsimp only
        split_ifs <;> exact le_rfl
    | sealState eid' payload =>
      cases h' : s.toAttestSlots.getEnclave eid' with
      | none => rw [AttestSlots.onHost_sealState_none _ _ _ _ h']
      | some r₀ =>
        rw [AttestSlots.onHost_sealState_some _ _ _ _ r₀ h']
        change s.toAttestSlots.enclaveEpoch eid ≤
          (s.toAttestSlots.setEnclave eid' _).enclaveEpoch eid
        rw [AttestSlots.enclaveEpoch_setEnclave]
        by_cases heq : eid = eid'
        · subst heq
          simp [AttestSlots.enclaveEpoch, h']
        · simp [heq]
    | unsealState eid' blob => rw [AttestSlots.onHost_unsealState_snd]
    | _ => exact le_rfl
  · simp [fattOnInputWith, AttestSlots.enclaveEpoch, AttestSlots.getEnclave]

/-- **Strict epoch advance on `sealState`:** sealing on an installed enclave strictly increases its
monotonic epoch counter. -/
theorem AttestState.epoch_lt_after_seal (checkEpoch : Bool) (eid payload : List Bool)
    (s : AttestState) :
    s.getEnclave eid ≠ none →
      s.enclaveEpoch eid <
        (fattOnInputWith checkEpoch 0 (.sealState eid payload) s).2.enclaveEpoch eid := by
  intro hne
  cases h : s.toAttestSlots.getEnclave eid with
  | none => exact (hne h).elim
  | some r =>
    change s.toAttestSlots.enclaveEpoch eid <
      (s.toAttestSlots.onHost checkEpoch (.sealState eid payload)).2.enclaveEpoch eid
    rw [AttestSlots.onHost_sealState_some _ _ _ _ r h]
    change s.toAttestSlots.enclaveEpoch eid < (s.toAttestSlots.setEnclave eid _).enclaveEpoch eid
    rw [AttestSlots.enclaveEpoch_setEnclave]
    simp [AttestSlots.enclaveEpoch, h]

/-- **Monotonic epoch counter (backdoor):** backdoor queries preserve every enclave's epoch. -/
theorem AttestState.epoch_le_of_onBackdoor (q : AttestBackQ) (s : AttestState) (eid : List Bool) :
    s.enclaveEpoch eid ≤ (fattOnBackdoor q s).2.enclaveEpoch eid := by
  simp [AttestSlots.enclaveEpoch, AttestSlots.getEnclave]

scoped grind_pattern AttestState.epoch_le_of_onInputWith =>
  (fattOnInputWith checkEpoch i x s).2.enclaveEpoch eid
scoped grind_pattern AttestState.epoch_le_of_onBackdoor =>
  (fattOnBackdoor q s).2.enclaveEpoch eid
scoped grind_pattern AttestState.epoch_lt_after_seal =>
  (fattOnInputWith checkEpoch 0 (.sealState eid payload) s).2.enclaveEpoch eid

/-! ### Reachable state invariant and unconditional stale-blob rejection -/

/-- Reachable state invariant of `fattWith`: measured-boot integrity for pending and logged quotes,
monotonic epoch consistency for sealed blobs (`b.epoch = r.epoch → r.sealed = some b.payload`), and
verification ledger consistency. -/
structure AttestState.Inv (s : AttestState) : Prop where
  /-- Pending attestation statement belongs to an installed enclave with matching code. -/
  pendingInstalled : ∀ stmt, s.pendingAttest = some stmt →
    ∃ r, s.getEnclave stmt.eid = some r ∧ r.prog = stmt.prog
  /-- Every honestly logged quote belongs to an installed enclave with matching code. -/
  quotedInstalled : ∀ stmt sig, (stmt, sig) ∈ s.quoteLog →
    ∃ r, s.getEnclave stmt.eid = some r ∧ r.prog = stmt.prog
  /-- Every legitimately sealed blob belongs to an installed enclave with matching code, has
  `1 ≤ b.epoch ≤ r.epoch`, and matches `r.sealed` whenever `b.epoch = r.epoch`. -/
  sealedConsistent : ∀ b ∈ s.sealedBlobs,
    ∃ r, s.getEnclave b.eid = some r ∧ r.prog = b.prog ∧
      1 ≤ b.epoch ∧ b.epoch ≤ r.epoch ∧ (b.epoch = r.epoch → r.sealed = some b.payload)
  /-- A previously rejected `(stmt, sig)` is not in `quoteLog`. -/
  rejected : ∀ stmt sig, lookupAttestVerify s.verifyTable stmt sig = some false →
    (stmt, sig) ∉ s.quoteLog
  /-- With an honest platform, any accepted `(stmt, sig)` in `verifyTable` has an honest quote
  for `stmt` in `quoteLog`. -/
  accepted : ∀ stmt sig, s.hostCorrupt = false →
    lookupAttestVerify s.verifyTable stmt sig = some true →
    ∃ sig', (stmt, sig') ∈ s.quoteLog

/-- Initial state satisfies `AttestState.Inv`. -/
theorem AttestState.inv_init (c : Bool) : ({ hostCorrupt := c } : AttestState).Inv :=
  ⟨(fun _ h => by cases h),
   (fun _ _ h => (List.not_mem_nil h).elim),
   (fun _ h => (List.not_mem_nil h).elim),
   (fun _ _ h => by cases h),
   (fun _ _ _ h => by cases h)⟩

private theorem AttestState.Inv.of_enclaves_update {s : AttestState} (h : s.Inv)
    {p' : AttestSlots} (hp : p'.pendingAttest = s.pendingAttest)
    (hmono : ∀ e r₀, s.getEnclave e = some r₀ →
      ∃ r₁, p'.getEnclave e = some r₁ ∧ r₁.prog = r₀.prog ∧
        r₀.epoch ≤ r₁.epoch ∧ (r₁.epoch = r₀.epoch → r₁.sealed = r₀.sealed))
    (hblobs : ∀ b ∈ p'.sealedBlobs, b ∈ s.sealedBlobs ∨
      ∃ r₁, p'.getEnclave b.eid = some r₁ ∧ r₁.prog = b.prog ∧
        1 ≤ b.epoch ∧ b.epoch ≤ r₁.epoch ∧ (b.epoch = r₁.epoch → r₁.sealed = some b.payload)) :
    ({ s with toAttestSlots := p' } : AttestState).Inv := by
  refine ⟨fun stmt hpa => ?_, fun stmt sig hm => ?_, fun b hb => ?_, h.rejected, h.accepted⟩
  · obtain ⟨r₀, h0, hp0⟩ := h.pendingInstalled stmt (hp ▸ hpa)
    obtain ⟨r₁, h1, hp1, -, -⟩ := hmono stmt.eid r₀ h0
    exact ⟨r₁, h1, hp1.trans hp0⟩
  · obtain ⟨r₀, h0, hp0⟩ := h.quotedInstalled stmt sig hm
    obtain ⟨r₁, h1, hp1, -, -⟩ := hmono stmt.eid r₀ h0
    exact ⟨r₁, h1, hp1.trans hp0⟩
  · rcases hblobs b hb with hold | hnew
    · obtain ⟨r₀, h0, hp0, h1, hle, hcur⟩ := h.sealedConsistent b hold
      obtain ⟨r₁, h1', hp1, hepo, hseal⟩ := hmono b.eid r₀ h0
      exact ⟨r₁, h1', hp1.trans hp0, h1, hle.trans hepo, fun heq => by
        rw [hseal (by omega)]
        exact hcur (by omega)⟩
    · exact hnew

/-- Every party input preserves `AttestState.Inv`. -/
theorem AttestState.Inv.onInputWith {s : AttestState} (h : s.Inv) (checkEpoch : Bool)
    (i : Fin 2) (x : AttestInput) : (fattOnInputWith checkEpoch i x s).2.Inv := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change ({ s with toAttestSlots := (s.toAttestSlots.onHost checkEpoch x).2 } : AttestState).Inv
    cases x with
    | install eid prog =>
      cases hget : s.toAttestSlots.getEnclave eid with
      | some r₀ =>
        rw [AttestSlots.onHost_install_some _ _ _ _ r₀ hget]
        exact h
      | none =>
        rw [AttestSlots.onHost_install_none _ _ _ _ hget]
        refine h.of_enclaves_update rfl (fun e r₀ hr => ?_) (fun _ hb => Or.inl hb)
        have hne : e ≠ eid := fun heq => Option.some_ne_none _ (hr.symm.trans (heq ▸ hget))
        exact ⟨r₀, by simp [hne, hr], rfl, le_rfl, fun _ => rfl⟩
    | attest eid inp out =>
      dsimp only [AttestSlots.onHost]
      cases hget : s.toAttestSlots.getEnclave eid with
      | none => exact h
      | some r =>
        dsimp only
        split_ifs
        · exact ⟨fun _ hp => ⟨r, Option.some.inj hp ▸ hget, Option.some.inj hp ▸ rfl⟩,
            h.quotedInstalled, h.sealedConsistent, h.rejected, h.accepted⟩
        · exact h
    | sealState eid payload =>
      cases hget : s.toAttestSlots.getEnclave eid with
      | none =>
        rw [AttestSlots.onHost_sealState_none _ _ _ _ hget]
        exact h
      | some r =>
        rw [AttestSlots.onHost_sealState_some _ _ _ _ r hget]
        refine h.of_enclaves_update rfl (fun e r₀ hr => ?_) (fun b hb => ?_)
        · by_cases he : e = eid
          · subst he
            obtain rfl := Option.some.inj (hget.symm.trans hr)
            exact ⟨{ r with epoch := r.epoch + 1, sealed := some payload },
              by simp [AttestSlots.getEnclave, AttestSlots.setEnclave], rfl,
              Nat.le_succ _, fun heq => by simp at heq⟩
          · exact ⟨r₀, by simpa [AttestSlots.getEnclave, AttestSlots.setEnclave, he] using hr, rfl,
              le_rfl, fun _ => rfl⟩
        · rcases List.mem_cons.1 hb with rfl | hold
          · exact Or.inr ⟨{ r with epoch := r.epoch + 1, sealed := some payload },
              by simp [AttestSlots.getEnclave, AttestSlots.setEnclave], rfl,
              Nat.succ_pos _, le_rfl, fun _ => rfl⟩
          · exact Or.inl hold
    | unsealState eid blob =>
      rw [AttestSlots.onHost_unsealState_snd]
      exact h
    | _ => exact h
  · change ({ s with toAttestSlots := (s.toAttestSlots.onVerifier x).2 } : AttestState).Inv
    cases x with
    | verify _ _ =>
      dsimp only [AttestSlots.onVerifier]
      split_ifs
      · exact ⟨h.pendingInstalled, h.quotedInstalled, h.sealedConsistent, h.rejected, h.accepted⟩
      · exact h
    | _ => exact h

/-- Every backdoor query preserves `AttestState.Inv`. -/
theorem AttestState.Inv.onBackdoor {s : AttestState} (h : s.Inv) (q : AttestBackQ) :
    (fattOnBackdoor q s).2.Inv := by
  cases q with
  | listEnclaves | pollAttest | pollVerify => exact h
  | deliverQuote sig =>
    dsimp only [fattOnBackdoor]
    cases hp : s.pendingAttest with
    | none => exact h
    | some stmt =>
      dsimp only
      split_ifs with hacc
      · have hne := AttestState.acceptsQuote_iff.1 hacc
        refine ⟨(fun _ h0 => by cases h0), fun st sg hm => ?_, h.sealedConsistent,
          fun st sg hl hm => ?_, fun st sg hc hl => ?_⟩
        · rcases List.mem_cons.1 hm with heq | hold
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact h.pendingInstalled st hp
          · exact h.quotedInstalled st sg hold
        · rcases List.mem_cons.1 hm with heq | hold
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact hne hl
          · exact h.rejected st sg hl hold
        · obtain ⟨sg', hm⟩ := h.accepted st sg hc hl
          exact ⟨sg', List.mem_cons.2 (Or.inr hm)⟩
      · exact h
  | deliverVerify ok =>
    dsimp only [fattOnBackdoor]
    cases s.pendingVerify with
    | none => exact h
    | some req =>
      obtain ⟨stmt, quote⟩ := req
      dsimp only
      refine ⟨h.pendingInstalled, h.quotedInstalled, h.sealedConsistent,
        fun st sg hl => ?_, fun st sg hc hl => ?_⟩
      · rcases s.verdict_spec stmt quote ok with
          ⟨-, he⟩ | ⟨-, hm, he⟩ | ⟨hn1, -, ⟨_, -, he⟩ | ⟨-, he⟩⟩ <;>
          simp only [he, lookupAttestVerify_cons] at hl
        · exact h.rejected st sg hl
        · split at hl
          · rename_i heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hm quote
          · exact h.rejected st sg hl
        · exact h.rejected st sg hl
        · split at hl
          · rename_i heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hn1
          · exact h.rejected st sg hl
      · rcases s.verdict_spec stmt quote ok with
          ⟨-, he⟩ | ⟨-, -, he⟩ | ⟨-, hn2, ⟨_, -, he⟩ | ⟨-, he⟩⟩ <;>
          simp only [he, lookupAttestVerify_cons] at hl
        · exact h.accepted st sg hc hl
        · split at hl
          · cases hl
          · exact h.accepted st sg hc hl
        · exact h.accepted st sg hc hl
        · split at hl
          · rename_i heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hn2 hc
          · exact h.accepted st sg hc hl

/-- **Unconditional stale-blob rejection on `fatt`:** whenever `blob.epoch ≠ r.epoch`,
`unsealState` rejects and returns `some (.unsealed none)`. -/
theorem unseal_stale_eq_none {s : AttestState} {eid : List Bool} {r : EnclaveRecord}
    {blob : SealedBlob} (hr : s.getEnclave eid = some r) (hne : blob.epoch ≠ r.epoch) :
    (fattOnInput 0 (.unsealState eid blob) s).1 = some (.unsealed none) := by
  simp [fattOnInput, fattOnInputWith, AttestSlots.onHost, hr, beq_false_of_ne hne]

/-- **Exact-epoch payload uniqueness on `fatt`:** in any reachable state (`s.Inv`), if
`fattOnInput 0 (.unsealState eid blob) s` accepts with payload `p`, then `eid` is installed with
`r.sealed = some p`. -/
theorem unseal_fatt_eq_current {s : AttestState} (hinv : s.Inv) {eid p : List Bool}
    {blob : SealedBlob}
    (hacc : (fattOnInput 0 (.unsealState eid blob) s).1 = some (.unsealed (some p))) :
    ∃ r, s.getEnclave eid = some r ∧ r.sealed = some p := by
  change (s.toAttestSlots.onHost true (.unsealState eid blob)).1 = some (.unsealed (some p)) at hacc
  unfold AttestSlots.onHost at hacc
  cases hget : s.getEnclave eid with
  | none => simp [hget] at hacc
  | some r =>
    simp only [hget, Bool.not_true, Bool.false_or] at hacc
    split_ifs at hacc with hcond
    · simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
      obtain ⟨⟨⟨hmem, heid⟩, _⟩, hepoch⟩ := hcond
      obtain ⟨r₀, h0, _, _, _, hcur⟩ := hinv.sealedConsistent blob hmem
      rw [heid, hget] at h0
      obtain rfl := Option.some.inj h0
      simp only [Option.some.injEq, AttestOutput.unsealed.injEq] at hacc
      exact ⟨r, rfl, hacc ▸ hcur hepoch⟩
    · simp at hacc

/-- `fattWith checkEpoch` (`fatt` and `fattNoCounter`) makes zero oracle calls per activation. -/
theorem fattWith_isBounded (checkEpoch : Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fattWith checkEpoch).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fattWith checkEpoch` (both `fatt` and `fattNoCounter`) has polynomial call budget `0`. -/
theorem fattWith_polyBounded (checkEpoch : Bool) :
    (fattWith checkEpoch).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fattWith_isBounded checkEpoch κ C

/-! ### Universal-simulator UC rollback separation (`fattNoCounter` vs `fatt`) -/

/-- Explicit UC environment executing the 4-step rollback attack directly on party `0` of
`fattWith checkEpoch` without invoking the adversary port. -/
def rollbackEnv {AdvQ AdvR : Type} :
    Environment 2 AttestInput AttestOutput AdvQ AdvR := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) (.install [] [])
  let r0 ← queryParty (0 : Fin 2) (.sealState [] [false])
  match r0 with
  | some (.sealed (some b0)) =>
    let _ ← queryParty (0 : Fin 2) (.sealState [] [true])
    let rUnseal ← queryParty (0 : Fin 2) (.unsealState [] b0)
    return rUnseal == some (.unsealed (some [false]))
  | _ => return false

/-- For every adversary `A` and every corruption set `C` with `0 ∉ C`, `rollbackEnv` evaluates to
`PMF.pure (!checkEpoch)` against `fattWith checkEpoch` (`PMF.pure true` on `fattNoCounter`,
`PMF.pure false` on `fatt`, independent of `A`). -/
theorem eval_exec_fattWith_rollbackEnv (checkEpoch : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    (exec (fattWith checkEpoch).toProtocol A C rollbackEnv κ z).eval = PMF.pure (!checkEpoch) := by
  rw [exec, SSP.eval_run_eq_runWith]
  have hinit : (execMachine (fattWith checkEpoch).toProtocol A κ C).init.eval =
      (A κ C).init.eval.bind fun a =>
        PMF.pure ((a, { hostCorrupt := decide ((0 : Fin 2) ∈ C) }) :
          (execMachine (fattWith checkEpoch).toProtocol A κ C).State) := by
    uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      routeCorrupt, routeNet, IdealFunctionality.toProtocol, fattWith]
  let step : (q : (Fin 2 × AttestInput) ⊕ AdvQ) → (A κ C).State × AttestState →
      PMF (execSpec 2 AttestInput AttestOutput AdvQ AdvR q × ((A κ C).State × AttestState)) :=
    fun q st =>
      Machine.closeEval (((execMachine (fattWith checkEpoch).toProtocol A κ C).handle q).run st)
  have hstep : ∀ (x : AttestInput) (a : (A κ C).State) (s : AttestState),
      step (.inl (0, x)) (a, s) =
        PMF.pure ((fattOnInputWith checkEpoch 0 x s).1,
          (a, (fattOnInputWith checkEpoch 0 x s).2)) := fun x a s => by
    uc_norm [step, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      routeCorrupt, routeNet, IdealFunctionality.toProtocol, fattWith, h0, ↓reduceIte]
  rw [hinit]
  uc_norm
  refine (PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  change (ProbOracleComp.runWith step (rollbackEnv κ z)
    (a, { hostCorrupt := decide ((0 : Fin 2) ∈ C) })).map Prod.fst = PMF.pure (!checkEpoch)
  simp only [rollbackEnv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, hstep, fattOnInputWith, AttestSlots.onInput_zero,
    AttestSlots.onHost, AttestSlots.getEnclave, AttestSlots.setEnclave, upsertAssoc, List.lookup,
    BEq.rfl, PMF.pure_bind, PMF.pure_map, ↓reduceIte]
  cases checkEpoch
  · simp only [List.contains_cons, BEq.rfl, Bool.not_false, Bool.true_or, Bool.or_true,
      Bool.and_self, ↓reduceIte]
  · have hne : (some (.unsealed none) : Option AttestOutput) ≠ some (.unsealed (some [false])) :=
      fun h => by cases h
    simp only [Bool.not_true, Bool.false_or, Nat.reduceAdd, Nat.reduceBEq, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne]

/-- **Universal-simulator UC execution rollback separation:** for every adversary `A`, every
simulator `S`, and every corruption set `C` with `0 ∉ C`, `rollbackEnv` distinguishes
`fattNoCounter` from `fatt` with exact advantage `1`. -/
theorem advantage_fattNoCounter_fatt_rollbackEnv {AdvQ AdvR : Type}
    (A S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (κ : ℕ) (z : List Bool) :
    UC.advantage fattNoCounter.toProtocol fatt.toProtocol A S C rollbackEnv κ z = 1 := by
  rw [UC.advantage, eval_exec_fattWith_rollbackEnv false A h0 κ z,
    eval_exec_fattWith_rollbackEnv true S h0 κ z]
  simp [Game.advantage, Game.succProbability]

/-! ### Executable boundary and `scoped grind` witnesses -/

/-- Write-once measured boot: duplicate `install` returns `false` and preserves `prog`. -/
private example :
    let s1 := (fattOnInput 0 (.install [true] [false, true]) { hostCorrupt := false }).2
    let res2 := fattOnInput 0 (.install [true] [true, true]) s1
    res2.1 = some (.installed false) ∧
      (res2.2.getEnclave [true]).map EnclaveRecord.prog = some [false, true] := by
  decide

/-- Backdoor `listEnclaves` exposes `(prog, epoch)` while erasing sealed payload bytes. -/
private example :
    let s1 := (fattOnInput 0 (.install [true] [false]) { hostCorrupt := false }).2
    let s2 := (fattOnInput 0 (.sealState [true] [true, true, false]) s1).2
    (fattOnBackdoor .listEnclaves s2).1 =
      .enclaveList [([true], { prog := [false], epoch := 1 })] := by
  decide

/-- Four-rule ideal `verdict`: logged quotes accept; unquoted statements reject when honest. -/
private example :
    let stmt : QuoteStatement := { eid := [true], prog := [false], inp := [], out := [true] }
    let s0 : AttestState := { hostCorrupt := false, quoteLog := [(stmt, [false, true])] }
    (s0.verdict stmt [false, true] false).1 = true ∧
      (s0.verdict { stmt with out := [false] } [false, true] true).1 = false := by
  decide

/-- Monotonic `fatt` rejects stale epoch blobs whereas `fattNoCounter` accepts them. -/
private example :
    let s1 := (fattOnInput 0 (.install [] []) { hostCorrupt := false }).2
    let (out0, s2) := fattOnInput 0 (.sealState [] [false]) s1
    let s3 := (fattOnInput 0 (.sealState [] [true]) s2).2
    match out0 with
    | some (.sealed (some b0)) =>
      (fattOnInput 0 (.unsealState [] b0) s3).1 = some (.unsealed none) ∧
        (fattOnInputWith false 0 (.unsealState [] b0) s3).1 = some (.unsealed (some [false]))
    | _ => False :=
  ⟨rfl, rfl⟩

/-- Cross-enclave blobs are rejected on both `fatt` and `fattNoCounter`. -/
private example :
    let s1 := (fattOnInput 0 (.install [false] [false]) { hostCorrupt := false }).2
    let s2 := (fattOnInput 0 (.install [true] [true]) s1).2
    let (out0, s3) := fattOnInput 0 (.sealState [false] [true]) s2
    match out0 with
    | some (.sealed (some b0)) =>
      (fattOnInput 0 (.unsealState [true] b0) s3).1 = some (.unsealed none) ∧
        (fattOnInputWith false 0 (.unsealState [true] b0) s3).1 = some (.unsealed none)
    | _ => False :=
  ⟨rfl, rfl⟩

/-- `scoped grind_pattern` discharges multi-step epoch monotonicity and strict `sealState`
advance automatically. -/
private example (checkEpoch : Bool) (s : AttestState) (eid payload : List Bool) (i : Fin 2)
    (x : AttestInput) (q : AttestBackQ) (h : s.getEnclave eid ≠ none) :
    let s1 := (fattOnInputWith checkEpoch 0 (.sealState eid payload) s).2
    let s2 := (fattOnInputWith checkEpoch i x s1).2
    let s3 := (fattOnBackdoor q s2).2
    s.enclaveEpoch eid < s3.enclaveEpoch eid := by
  grind

end Cslib.Crypto.Protocols.UC.Attestation
