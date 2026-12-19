/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Protocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Authenticated key exchange: sessions, partnering, wire records, and BR93 freshness

Shared session-layer abstractions and common wire/parameter records for authenticated key exchange
(AKE) security models (mathematical background context: M. Bellare and P. Rogaway, *Entity
Authentication and Key Distribution*, CRYPTO 1993; [BonehShoup2023], §21.9, pp. 885–888).

Reuses `Cslib.Crypto.AKE.Role` (initiator `.left` / responder `.right`) and `Cslib.Crypto.AKE.Phase`
(`.running`, `.aborted`, `.finished`) from
`CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Protocol`. All domain records are
documented `structure`s with explicit framing encodings via `enc_structure` / `dec_structure`.

## Main definitions

* `Cslib.Crypto.Protocols.AKE.flipRole`, `Cslib.Crypto.Protocols.AKE.roleEquivBool`,
  `Cslib.Crypto.Protocols.AKE.encRole`, `Cslib.Crypto.Protocols.AKE.decRole`: role involution and
  single-bit role codec.
* `Cslib.Crypto.Protocols.AKE.AKEPublic`, `Cslib.Crypto.Protocols.AKE.RespondReply`,
  `Cslib.Crypto.Protocols.AKE.SignedShareMsg`: shared AKE public-parameter, responder-reply, and
  signed-share wire records with explicit framing encodings.
* `Cslib.Crypto.Protocols.AKE.SessionHandle`, `Cslib.Crypto.Protocols.AKE.SessionState`:
  session handle and per-session execution state.
* `Cslib.Crypto.Protocols.AKE.MatchingConversations`, `Cslib.Crypto.Protocols.AKE.ArePartners`:
  matching conversations and symmetric session partnering.
* `Cslib.Crypto.Protocols.AKE.Corrupt`, `Cslib.Crypto.Protocols.AKE.Reveal`,
  `Cslib.Crypto.Protocols.AKE.CompromiseRecord`, `Cslib.Crypto.Protocols.AKE.BR93Fresh`:
  adversary compromise log and timeless BR93 freshness predicate.

## Main results

* `Cslib.Crypto.Protocols.AKE.MatchingConversations.symm`,
  `Cslib.Crypto.Protocols.AKE.ArePartners.symm`: symmetry of matching conversations and partnering.
* `Cslib.Crypto.Protocols.AKE.length_encRole`, `Cslib.Crypto.Protocols.AKE.length_encPhase_le`:
  fixed encoding-length bounds for `Role` and `Phase`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 21.9, pp. 885–888.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib.Crypto.AKE Turing.MultiTapeTM

/-! ### Role involution and codec -/

/-- Swap an AKE session role between initiator (`.left`) and responder (`.right`). -/
@[expose] def flipRole : Role → Role
  | .left => .right
  | .right => .left

/-- Flipping `.left` yields `.right`. -/
@[simp, scoped grind =] theorem flipRole_left : flipRole .left = .right := rfl

/-- Flipping `.right` yields `.left`. -/
@[simp, scoped grind =] theorem flipRole_right : flipRole .right = .left := rfl

/-- `flipRole` is an involution. -/
@[simp, scoped grind =] theorem flipRole_flipRole (r : Role) : flipRole (flipRole r) = r := by
  cases r <;> rfl

/-- Equivalence between `Role` and `Bool` mapping `.left` to `false` and `.right` to `true`. -/
@[expose] def roleEquivBool : Role ≃ Bool where
  toFun
    | .left => false
    | .right => true
  invFun
    | false => .left
    | true => .right
  left_inv r := by cases r <;> rfl
  right_inv b := by cases b <;> rfl

/-- Single-bit encoding of `Role` (`.left ↦ [false]`, `.right ↦ [true]`). -/
@[expose] def encRole : Role ↪ List Bool :=
  roleEquivBool.toEmbedding.trans encBool

/-- Total polynomial-time decoder for `encRole`. -/
@[expose] def decRole : Decoder encRole :=
  Decoder.bool.mapEquiv roleEquivBool

/-- `decRole` inverts `encRole`. -/
@[simp, scoped grind =] theorem decRole_encRole (r : Role) : decRole.decode (encRole r) = r :=
  decRole.decode_enc r

/-- `encRole` encodes every party role in exactly 1 bit. -/
@[simp, scoped grind =] theorem length_encRole (r : Role) : (encRole r).length = 1 := by
  cases r <;> rfl

/-- `encFinEnum Phase` encodes every session phase in at most 4 bits. -/
theorem length_encPhase_le (p : Phase) : (encFinEnum Phase p).length ≤ 4 := by
  cases p <;> decide

/-! ### Shared AKE parameter and wire records -/

/-- Public system parameters handed to an AKE adversary: group description and both parties'
long-term public keys. -/
@[ext]
structure AKEPublic (Desc : Type) where
  /-- Public prime-order group parameters. -/
  groupParameters : Desc
  /-- Initiator (Alice) long-term public key. -/
  pkAlice : List Bool
  /-- Responder (Bob) long-term public key. -/
  pkBob : List Bool

/-- Framing encoding of `AKEPublic` via `enc_structure`. -/
enc_structure encAKEPublic (Desc : Type) (eDesc : Desc ↪ List Bool) : AKEPublic Desc where
  groupParameters : eDesc, pkAlice : encBits, pkBob : encBits

/-- Reply payload returned by a responder flow oracle: responder wire message and acceptance
flag. -/
@[ext]
structure RespondReply where
  /-- Outgoing responder wire message (`[]` on rejection). -/
  message : List Bool
  /-- Whether the responder accepted and derived a session key. -/
  accepted : Bool
  deriving DecidableEq, Repr

/-- Framing encoding of `RespondReply` via `enc_structure`. -/
enc_structure encRespondReply : RespondReply where
  message : encBits, accepted : encBool

/-- Signed-share wire message pairing an encoded group share with an authentication signature. -/
@[ext]
structure SignedShareMsg where
  /-- Encoded ephemeral Diffie–Hellman public share. -/
  share : List Bool
  /-- Signature authenticating the share and session context. -/
  sig : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `SignedShareMsg`. -/
dec_structure encSignedShareMsg decSignedShareMsg : SignedShareMsg where
  share : Decoder.bits, sig : Decoder.bits

/-! ### Session handles, states, matching conversations, and partnering -/

/-- Unique local handle identifying a session owned by `owner` at local counter `index`. -/
@[ext]
structure SessionHandle (Party : Type) where
  /-- Identity of the party owning this session. -/
  owner : Party
  /-- Local session index at `owner`. -/
  index : ℕ
  deriving DecidableEq, Repr

/-- Execution state of a single authenticated key exchange session instance. -/
@[ext]
structure SessionState (Party Msg Key : Type) where
  /-- Unique local handle `(owner, index)` of this session. -/
  handle : SessionHandle Party
  /-- Intended communication partner identity. -/
  peer : Party
  /-- Role played by this session (`.left` initiator or `.right` responder). -/
  role : Role
  /-- Current execution status (`.running`, `.aborted`, or `.finished`). -/
  phase : Phase
  /-- Ordered list of outgoing protocol messages sent by this session. -/
  sent : List Msg
  /-- Ordered list of incoming protocol messages received by this session. -/
  received : List Msg
  /-- Derived session key once the session finishes (`none` while running or aborted). -/
  sessionKey : Option Key
  deriving DecidableEq, Repr

/-- Two sessions have matching conversations when they hold opposite roles and every message sent
by one equals the corresponding message received by the other. -/
structure MatchingConversations {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) : Prop where
  /-- The two sessions play opposite roles. -/
  role_eq : s₁.role = flipRole s₂.role
  /-- Messages sent by `s₁` match messages received by `s₂`. -/
  sent_eq_received : s₁.sent = s₂.received
  /-- Messages received by `s₁` match messages sent by `s₂`. -/
  received_eq_sent : s₁.received = s₂.sent

/-- Unfold `MatchingConversations` into its three conjuncts. -/
theorem matchingConversations_iff {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) :
    MatchingConversations s₁ s₂ ↔
      s₁.role = flipRole s₂.role ∧ s₁.sent = s₂.received ∧ s₁.received = s₂.sent :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- `MatchingConversations` is symmetric. -/
theorem MatchingConversations.symm {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : MatchingConversations s₁ s₂) :
    MatchingConversations s₂ s₁ where
  role_eq := by rw [h.role_eq, flipRole_flipRole]
  sent_eq_received := h.received_eq_sent.symm
  received_eq_sent := h.sent_eq_received.symm

/-- Two sessions are partners when both have finished, each names the other's owning party as its
intended peer, and their conversations match. -/
structure ArePartners {Party Msg Key : Type}
    (s₁ s₂ : SessionState Party Msg Key) : Prop where
  /-- The first session has finished. -/
  left_finished : s₁.phase = .finished
  /-- The second session has finished. -/
  right_finished : s₂.phase = .finished
  /-- The first session's owner is the second session's intended peer. -/
  owner_left_eq_peer_right : s₁.handle.owner = s₂.peer
  /-- The second session's owner is the first session's intended peer. -/
  owner_right_eq_peer_left : s₂.handle.owner = s₁.peer
  /-- The two sessions have matching conversations. -/
  matching : MatchingConversations s₁ s₂

/-- Unfold `ArePartners` into its field equalities. -/
theorem arePartners_iff {Party Msg Key : Type} (s₁ s₂ : SessionState Party Msg Key) :
    ArePartners s₁ s₂ ↔
      s₁.phase = .finished ∧ s₂.phase = .finished ∧
        s₁.handle.owner = s₂.peer ∧ s₂.handle.owner = s₁.peer ∧
        MatchingConversations s₁ s₂ :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-- `ArePartners` is symmetric. -/
theorem ArePartners.symm {Party Msg Key : Type}
    {s₁ s₂ : SessionState Party Msg Key} (h : ArePartners s₁ s₂) :
    ArePartners s₂ s₁ where
  left_finished := h.right_finished
  right_finished := h.left_finished
  owner_left_eq_peer_right := h.owner_right_eq_peer_left
  owner_right_eq_peer_left := h.owner_left_eq_peer_right
  matching := h.matching.symm

/-! ### Compromise log and timeless BR93 freshness -/

/-- Record of a long-term key corruption query against `party`. -/
@[ext]
structure Corrupt (Party : Type) where
  /-- Party whose long-term secret key was corrupted. -/
  party : Party
  deriving DecidableEq, Repr

/-- Record of a session-key reveal query against session `target`. -/
@[ext]
structure Reveal (Party : Type) where
  /-- Handle of the session whose session key was revealed. -/
  target : SessionHandle Party
  deriving DecidableEq, Repr

/-- Aggregate compromise log tracking long-term corruptions and session-key reveals across an AKE
execution. -/
@[ext]
structure CompromiseRecord (Party : Type) where
  /-- Long-term corruption queries performed so far. -/
  corrupted : List (Corrupt Party) := []
  /-- Session-key reveal queries performed so far. -/
  revealed : List (Reveal Party) := []
  deriving DecidableEq, Repr

namespace CompromiseRecord

variable {Party : Type}

/-- Whether `party` was corrupted. -/
@[expose] def isCorrupted (rec : CompromiseRecord Party) (party : Party) : Prop :=
  ∃ c ∈ rec.corrupted, c.party = party

/-- Whether session `target` had its session key revealed. -/
@[expose] def isRevealed (rec : CompromiseRecord Party) (target : SessionHandle Party) : Prop :=
  ∃ r ∈ rec.revealed, r.target = target

end CompromiseRecord

/-- Timeless BR93 freshness of session `s` with respect to compromise log `rec` and session table
`sessions`: `s` has finished, neither `s` nor any matching partner had its session key revealed,
and neither the owner nor the intended peer was corrupted. -/
structure BR93Fresh {Party Msg Key : Type}
    (rec : CompromiseRecord Party) (sessions : List (SessionState Party Msg Key))
    (s : SessionState Party Msg Key) : Prop where
  /-- The session has finished. -/
  finished : s.phase = .finished
  /-- The session's own key has not been revealed. -/
  not_revealed_self : ¬ rec.isRevealed s.handle
  /-- No matching partner's session key has been revealed. -/
  not_revealed_partner : ∀ p ∈ sessions, ArePartners s p → ¬ rec.isRevealed p.handle
  /-- The owning party has not been corrupted. -/
  not_corrupted_owner : ¬ rec.isCorrupted s.handle.owner
  /-- The intended peer has not been corrupted. -/
  not_corrupted_peer : ¬ rec.isCorrupted s.peer

end Cslib.Crypto.Protocols.AKE
