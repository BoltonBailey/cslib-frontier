/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle

/-!
# Ports and State Records for `PAKE-to-aPAKE`

This module defines the shared domain types, prefix-free hash-query encoding, key-confirmation
bundle sampler, protocol local state records, and network interface for the `(fpake, RO)`-hybrid
`PAKE-to-aPAKE` compiler formalized in
`CslibFrontier/Crypto/Protocols/UC/Constructions/PAKEtoAPAKE/`.

## Design overview

* **Key-confirmation bundle (`PAKEKeyBundle`):** Because `fpake` outputs independent uniform keys
  (rather than `.abort`) on password mismatch or interruption, the compiler instantiates `fpake`
  with `sampleKeyBundle keyLen kcLen`, delivering a triple `(key, kcS, kcC)` consisting of the
  session key `key` and two independent confirmation tags (`kcS` sent by server `0` and verified
  by client `1`; `kcC` sent by client `1` and verified by server `0`).
* **Prefix-free query encoding (`PAKEtoAPAKEHashQuery.encode`):** Maps `(uid, salt, pw)`
  injectively to `List Bool` via bit-doubling (`PAKEtoAPAKEHashQuery.frameBits`) with
  `[false, true]` field delimiters so the compiler interfaces directly with bitstring `UC.gRO`
  while preserving domain separation across `(uid, salt, pw)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEHashQuery`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEHashQuery.frameBits`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEHashQuery.encode`: structured
  password-hardening random-oracle query and its injective bitstring encoding.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEKeyBundle`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.sampleKeyBundle`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fpakeBundle`: key-plus-confirmation-tag bundle and `fpake`
  instantiation.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.froBits`: local random oracle returning uniform
  `outLen κ`-bit strings over `PAKEtoAPAKEHashQuery`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PwdFileEntry`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ServerSessionRec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ClientSessionRec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEState`: local state records of the compiler.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKENetQ`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKENetR`: network messages for stolen-file
  inspection, salt transport, and simultaneous key-confirmation tag exchange.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKEHashQuery.encode_injective`: injectivity of
  the prefix-free bitstring hash-query encoding.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.sampleKeyBundle_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.fpakeBundle_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.froBits_polyBounded`: constant polynomial call budgets.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)

/-! ### Structured random-oracle queries and injective bitstring framing -/

/-- Domain-separated password-hardening query `(uid, salt, pw)` submitted to the random oracle
during `PAKE-to-aPAKE` registration and client login. -/
structure PAKEtoAPAKEHashQuery : Type where
  /-- User identifier being registered or authenticated. -/
  uid : APAKEUserId
  /-- Per-user salt sampled at registration and sent by the server on login. -/
  salt : List Bool
  /-- Raw password candidate. -/
  pw : List Bool
  deriving DecidableEq, Repr

/-- Escape a bitstring by mapping `false ↦ [false, false]` and `true ↦ [true, true]`, followed by
the unique delimiter `[false, true]` that never occurs at even bit positions inside the body. -/
@[expose] def PAKEtoAPAKEHashQuery.frameBits : List Bool → List Bool
  | [] => [false, true]
  | b :: bs => b :: b :: PAKEtoAPAKEHashQuery.frameBits bs

private theorem frameBits_append_injective {a₁ a₂ r₁ r₂ : List Bool}
    (h : PAKEtoAPAKEHashQuery.frameBits a₁ ++ r₁ = PAKEtoAPAKEHashQuery.frameBits a₂ ++ r₂) :
    a₁ = a₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil =>
      simp only [PAKEtoAPAKEHashQuery.frameBits, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | cons b bs =>
      simp only [PAKEtoAPAKEHashQuery.frameBits, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      rcases h with ⟨h1, h2, _⟩
      exact absurd (h1.trans h2.symm) (by decide)
  | cons b₁ bs₁ ih =>
    cases a₂ with
    | nil =>
      simp only [PAKEtoAPAKEHashQuery.frameBits, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      rcases h with ⟨h1, h2, _⟩
      exact absurd (h1.symm.trans h2) (by decide)
    | cons b₂ bs₂ =>
      simp only [PAKEtoAPAKEHashQuery.frameBits, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, _, hrest⟩
      obtain ⟨rfl, rfl⟩ := ih hrest
      exact ⟨rfl, rfl⟩

/-- Prefix-free bitstring encoding of `PAKEtoAPAKEHashQuery` for bitstring `UC.gRO`. -/
@[expose] def PAKEtoAPAKEHashQuery.encode (q : PAKEtoAPAKEHashQuery) : List Bool :=
  PAKEtoAPAKEHashQuery.frameBits q.uid.raw ++ PAKEtoAPAKEHashQuery.frameBits q.salt ++ q.pw

/-- `PAKEtoAPAKEHashQuery.encode` is injective on all `(uid, salt, pw)` triples. -/
theorem PAKEtoAPAKEHashQuery.encode_injective : Function.Injective PAKEtoAPAKEHashQuery.encode := by
  rintro ⟨⟨u₁⟩, s₁, p₁⟩ ⟨⟨u₂⟩, s₂, p₂⟩ h
  simp only [PAKEtoAPAKEHashQuery.encode, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := frameBits_append_injective h
  obtain ⟨rfl, rfl⟩ := frameBits_append_injective h1
  rfl

/-! ### Key-confirmation bundle and `fpake` / `fro` instantiations -/

/-- Session key plus two independent directional key-confirmation tags delivered by `fpake`. -/
structure PAKEKeyBundle : Type where
  /-- Final aPAKE session key returned to parties on confirmation success. -/
  key : List Bool
  /-- Server-to-client confirmation tag sent by server `0` and verified by client `1`. -/
  kcS : List Bool
  /-- Client-to-server confirmation tag sent by client `1` and verified by server `0`. -/
  kcC : List Bool
  deriving DecidableEq, Repr

/-- Sample a uniform `PAKEKeyBundle` in 3 `ProbComp.unifFin` draws: one `keyLen κ`-bit session
key and two independent `kcLen κ`-bit confirmation tags. -/
@[expose] def sampleKeyBundle (keyLen kcLen : ℕ → ℕ) (κ : ℕ) : ProbComp PAKEKeyBundle := do
  let key ← BitString.uniformBits (keyLen κ)
  let kcS ← BitString.uniformBits (kcLen κ)
  let kcC ← BitString.uniformBits (kcLen κ)
  return { key, kcS, kcC }

/-- `sampleKeyBundle keyLen kcLen κ` makes at most `3` random draws for every `κ`. -/
theorem sampleKeyBundle_isQueryBounded (keyLen kcLen : ℕ → ℕ) (κ : ℕ) :
    (sampleKeyBundle keyLen kcLen κ).IsQueryBounded 3 := by
  unfold sampleKeyBundle
  exact ((BitString.uniformBits_isQueryBounded (keyLen κ)).bind (m := 2) fun _ =>
    ((BitString.uniformBits_isQueryBounded (kcLen κ)).bind (m := 1) fun _ =>
      ((BitString.uniformBits_isQueryBounded (kcLen κ)).bind (m := 0) fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)).mono (by omega)

/-- Symmetric PAKE ideal functionality `fpake` delivering `PAKEKeyBundle` triples. -/
abbrev fpakeBundle (keyLen kcLen : ℕ → ℕ) :
    IdealFunctionality 2 PAKEInput (PAKEOutput PAKEKeyBundle) (PAKEBackQ PAKEKeyBundle) PAKEBackR :=
  fpake (sampleKeyBundle keyLen kcLen)

/-- `fpakeBundle keyLen kcLen` has constant polynomial call budget `Polynomial.C 3`. -/
theorem fpakeBundle_polyBounded (keyLen kcLen : ℕ → ℕ) :
    (fpakeBundle keyLen kcLen).toProtocol.PolyBounded (Polynomial.C 3) :=
  fpake_polyBounded (sampleKeyBundle_isQueryBounded keyLen kcLen)

/-- Local two-party random oracle returning uniform `outLen κ`-bit digests on
`PAKEtoAPAKEHashQuery`. -/
abbrev froBits (outLen : ℕ → ℕ) :
    IdealFunctionality 2 PAKEtoAPAKEHashQuery (List Bool) PAKEtoAPAKEHashQuery (List Bool) :=
  fro 2 (fun κ _ => BitString.uniformBits (outLen κ))

/-- `froBits outLen` has constant polynomial call budget `1`. -/
theorem froBits_polyBounded (outLen : ℕ → ℕ) :
    (froBits outLen).toProtocol.PolyBounded 1 := by
  have h := fro_polyBounded 2 (sample := fun κ (_ : PAKEtoAPAKEHashQuery) =>
    BitString.uniformBits (outLen κ)) (fun κ _ => BitString.uniformBits_isQueryBounded (outLen κ))
  simpa only [Polynomial.C_1] using h

/-! ### Local state records and network interface of `PAKE-to-aPAKE` -/

/-- Server-stored password file record `(salt, rw, compromised)` for a registered user `uid`. -/
structure PwdFileEntry : Type where
  /-- Fresh salt drawn at registration. -/
  salt : List Bool
  /-- Hardened password verifier `rw := RO(uid, salt, pw)`. -/
  rw : List Bool
  /-- Whether this password file is exposed to the adversary (`0 ∈ C` or `compromiseFile`). -/
  compromised : Bool := false
  deriving DecidableEq, Repr

/-- Honest server `0`'s local login state for session `sid`. -/
structure ServerSessionRec : Type where
  /-- Target user identifier for this server session. -/
  uid : APAKEUserId
  /-- Salt copied from `uid`'s stored password file at session start. -/
  salt : List Bool
  /-- Final delivered outcome (`key` or `abort`) once `deliverClientConfirm` completes. -/
  outcome : Option (APAKEOutput (List Bool)) := none
  deriving DecidableEq, Repr

/-- Honest client `1`'s local login state for session `sid`. -/
structure ClientSessionRec : Type where
  /-- Target user identifier for this client session. -/
  uid : APAKEUserId
  /-- Client's raw input password for this session. -/
  pw : List Bool
  /-- Salt delivered by the network (once `deliverSalt` has activated `fpake` for `(1, sid)`). -/
  salt : Option (List Bool) := none
  /-- Final delivered outcome (`key` or `abort`) once `deliverServerConfirm` completes. -/
  outcome : Option (APAKEOutput (List Bool)) := none
  deriving DecidableEq, Repr

/-- Local state of the `PAKE-to-aPAKE` hybrid protocol machine. -/
structure PAKEtoAPAKEState : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Static server corruption flag (`0 ∈ C`). -/
  serverCorrupt : Bool
  /-- Static client corruption flag (`1 ∈ C`). -/
  clientCorrupt : Bool
  /-- Server-side password files indexed by `APAKEUserId`. -/
  files : List (APAKEUserId × PwdFileEntry) := []
  /-- Honest server `0` login sessions indexed by `PAKESessionId`. -/
  serverSessions : List (PAKESessionId × ServerSessionRec) := []
  /-- Honest client `1` login sessions indexed by `PAKESessionId`. -/
  clientSessions : List (PAKESessionId × ClientSessionRec) := []
  deriving DecidableEq, Repr

/-- Look up the stored password file for `uid`. -/
@[expose] def PAKEtoAPAKEState.getFile (s : PAKEtoAPAKEState) (uid : APAKEUserId) :
    Option PwdFileEntry :=
  s.files.lookup uid

/-- Upsert the stored password file for `uid` in place. -/
@[expose] def PAKEtoAPAKEState.setFile (s : PAKEtoAPAKEState) (uid : APAKEUserId)
    (e : PwdFileEntry) : PAKEtoAPAKEState :=
  { s with files := upsertAssoc uid e s.files }

/-- Look up honest server `0`'s record for `sid`. -/
@[expose] def PAKEtoAPAKEState.getServer (s : PAKEtoAPAKEState) (sid : PAKESessionId) :
    Option ServerSessionRec :=
  s.serverSessions.lookup sid

/-- Upsert honest server `0`'s record for `sid` in place. -/
@[expose] def PAKEtoAPAKEState.setServer (s : PAKEtoAPAKEState) (sid : PAKESessionId)
    (r : ServerSessionRec) : PAKEtoAPAKEState :=
  { s with serverSessions := upsertAssoc sid r s.serverSessions }

/-- Look up honest client `1`'s record for `sid`. -/
@[expose] def PAKEtoAPAKEState.getClient (s : PAKEtoAPAKEState) (sid : PAKESessionId) :
    Option ClientSessionRec :=
  s.clientSessions.lookup sid

/-- Upsert honest client `1`'s record for `sid` in place. -/
@[expose] def PAKEtoAPAKEState.setClient (s : PAKEtoAPAKEState) (sid : PAKESessionId)
    (r : ClientSessionRec) : PAKEtoAPAKEState :=
  { s with clientSessions := upsertAssoc sid r s.clientSessions }

/-- Lookup law for `PAKEtoAPAKEState.getFile` after `setFile`. -/
@[simp, scoped grind =] theorem PAKEtoAPAKEState.getFile_setFile (s : PAKEtoAPAKEState)
    (uid uid' : APAKEUserId) (e : PwdFileEntry) :
    (s.setFile uid e).getFile uid' = if uid' = uid then some e else s.getFile uid' :=
  lookup_upsertAssoc uid uid' e s.files

/-- Lookup law for `PAKEtoAPAKEState.getServer` after `setServer`. -/
@[simp, scoped grind =] theorem PAKEtoAPAKEState.getServer_setServer (s : PAKEtoAPAKEState)
    (sid sid' : PAKESessionId) (r : ServerSessionRec) :
    (s.setServer sid r).getServer sid' = if sid' = sid then some r else s.getServer sid' :=
  lookup_upsertAssoc sid sid' r s.serverSessions

/-- Lookup law for `PAKEtoAPAKEState.getClient` after `setClient`. -/
@[simp, scoped grind =] theorem PAKEtoAPAKEState.getClient_setClient (s : PAKEtoAPAKEState)
    (sid sid' : PAKESessionId) (r : ClientSessionRec) :
    (s.setClient sid r).getClient sid' = if sid' = sid then some r else s.getClient sid' :=
  lookup_upsertAssoc sid sid' r s.clientSessions

/-- Outer network queries of the `PAKE-to-aPAKE` compiler (in addition to routed `fpake` and RO
ports). -/
inductive PAKEtoAPAKENetQ : Type
  /-- Read `(salt, rw)` of `uid`'s stored password file if registered and compromised. -/
  | readPwdFile (uid : APAKEUserId)
  /-- Read `(uid, salt)` sent by honest server `0` on session `sid`. -/
  | readServerSalt (sid : PAKESessionId)
  /-- Deliver `salt` to honest client `1` on session `sid`, starting `fpake` for `(1, sid)`. -/
  | deliverSalt (sid : PAKESessionId) (salt : List Bool)
  /-- Read honest server `0`'s confirmation tag `kcS` once `fpake` delivered a bundle to `0`. -/
  | readServerConfirm (sid : PAKESessionId)
  /-- Read honest client `1`'s confirmation tag `kcC` once `fpake` delivered a bundle to `1`. -/
  | readClientConfirm (sid : PAKESessionId)
  /-- Deliver server confirmation tag `tagS` to honest client `1`, finalizing client outcome. -/
  | deliverServerConfirm (sid : PAKESessionId) (tagS : List Bool)
  /-- Deliver client confirmation tag `tagC` to honest server `0`, finalizing server outcome. -/
  | deliverClientConfirm (sid : PAKESessionId) (tagC : List Bool)
  deriving DecidableEq, Repr

/-- Outer network replies of the `PAKE-to-aPAKE` compiler. -/
inductive PAKEtoAPAKENetR : Type
  /-- Stolen password file `(salt, rw)`, or `none` if unregistered / uncompromised. -/
  | pwdFile (file : Option (List Bool × List Bool))
  /-- Server's login salt message `(uid, salt)`, or `none` if no honest server session exists. -/
  | serverSalt (msg : Option (APAKEUserId × List Bool))
  /-- Key-confirmation tag `kcS` or `kcC`, or `none` if `fpake` has not delivered a bundle yet. -/
  | confirmTag (tag : Option (List Bool))
  /-- Delivery acknowledgment (`true` iff the action took effect). -/
  | ack (ok : Bool)
  deriving DecidableEq, Repr

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
