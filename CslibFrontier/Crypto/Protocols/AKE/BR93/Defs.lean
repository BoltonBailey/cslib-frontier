/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AKE.Session
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Bellare–Rogaway 1993 (BR93) authenticated key exchange definitions and attacks

Defines the active multi-session Bellare–Rogaway 1993 (BR93) authenticated key exchange security
experiment, the unauthenticated ephemeral Diffie–Hellman protocol (`unauthDH`) together with an
explicit 3-query `IsOraclePPT` active MITM adversary achieving exact advantage `1`, and the
two-message signed ephemeral Diffie–Hellman protocol (`signedDH`) with its honest correctness and
session-partnering theorem. Re-exported by `CslibFrontier.Crypto.Protocols.AKE.BR93`, which
establishes the concrete and asymptotic BR93 security theorems for `signedDH`.

Mathematical background context: M. Bellare and P. Rogaway, *Entity Authentication and Key
Distribution*, CRYPTO 1993; compare the two-world real-vs-ideal AKE framework of
[BonehShoup2023], §21.9, pp. 885–888.

## Main definitions

* `Cslib.Crypto.Protocols.AKE.TwoPartyAKE`: two-message two-party AKE protocol syntax over a
  `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.AKE.BR93Op`, `Cslib.Crypto.Protocols.AKE.BR93Adversary`,
  `Cslib.Crypto.Protocols.AKE.BR93Slot`, `Cslib.Crypto.Protocols.AKE.BR93State`,
  `Cslib.Crypto.Protocols.AKE.br93Challenger`: active multi-session BR93 oracle challenger.
* `Cslib.Crypto.Protocols.AKE.br93RealGame`, `Cslib.Crypto.Protocols.AKE.br93IdealGame`,
  `Cslib.Crypto.Protocols.AKE.br93Advantage`, `Cslib.Crypto.Protocols.AKE.BR93Secure`: real and
  ideal BR93 games, `ℝ≥0` distinguishing advantage, and asymptotic BR93 security.
* `Cslib.Crypto.Protocols.AKE.unauthDH`, `Cslib.Crypto.Protocols.AKE.unauthDHMitmAdv`:
  unauthenticated ephemeral DH and active MITM distinguisher.
* `Cslib.Crypto.Protocols.AKE.SignedDHAuthPayload`, `Cslib.Crypto.Protocols.AKE.signedDH`:
  two-message signed ephemeral Diffie–Hellman protocol.

## Main results

* `Cslib.Crypto.Protocols.AKE.BR93Slot.matchesPartner_iff_arePartners`: connects challenger
  partner matching to `Session.ArePartners`.
* `Cslib.Crypto.Protocols.AKE.BR93State.testFresh_iff_br93Fresh`: bridges the challenger's
  `.test` freshness check directly to `Session.BR93Fresh`.
* `Cslib.Crypto.Protocols.AKE.br93Advantage_unauthDHMitmAdv`,
  `Cslib.Crypto.Protocols.AKE.isOraclePPT_unauthDHMitmAdv`,
  `Cslib.Crypto.Protocols.AKE.not_br93Secure_unauthDH`: exact advantage-`1` active MITM break of
  unauthenticated ephemeral DH.
* `Cslib.Crypto.Protocols.AKE.signedDH_correct`: honest correctness, shared-key equality, and
  `ArePartners` agreement of `signedDH`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Protocol syntax and framed request records -/

/-- A two-message two-party authenticated key exchange protocol over a `PrimeOrderGroupFamily`. -/
structure TwoPartyAKE (F : PrimeOrderGroupFamily) where
  /-- Long-term key pair generation `(pk, sk)` at security parameter `n`. -/
  longTermKeyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Initiator (`.left`) first flow: outputs `(ephemeralState, msg1)`. -/
  initFlow : ℕ → (d : F.Desc) → (skA pkA pkB : List Bool) → ProbComp (List Bool × List Bool)
  /-- Responder (`.right`) flow on incoming `msg1`: outputs `(msg2, some key)` when accepting, or
  `(msg2, none)` when rejecting. -/
  respondFlow : ℕ → (d : F.Desc) → (skB pkA pkB msg1 : List Bool) →
    ProbComp (List Bool × Option (List Bool))
  /-- Initiator (`.left`) finish step on incoming `msg2`: returns `some key` when accepting, or
  `none` when rejecting. -/
  finishFlow : ℕ → (d : F.Desc) → (skA pkA pkB ephState msg1 msg2 : List Bool) →
    Option (List Bool)
  /-- Extracts the canonical transcript share from a wire message for partner matching. -/
  flowShare : List Bool → List Bool
  /-- Ideal session key distribution at public group parameters `d`. -/
  idealKey : (d : F.Desc) → PMF (List Bool)

/-- Request payload for `BR93Op.sendFinish`: target initiator session index and incoming second
flow message. -/
@[ext]
structure BR93FinishReq where
  /-- Local index of the initiator session. -/
  sessionIdx : ℕ
  /-- Incoming responder wire message `msg2`. -/
  message : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `BR93FinishReq` (binary `sessionIdx`). -/
dec_structure encBR93FinishReq decBR93FinishReq : BR93FinishReq where
  sessionIdx : Decoder.nat, message : Decoder.bits

/-- Request payload targeting a specific `(role, sessionIdx)` session for `reveal` or `test`. -/
@[ext]
structure BR93SessionRef where
  /-- Role of the targeted session (`.left` initiator or `.right` responder). -/
  role : Role
  /-- Local index of the targeted session. -/
  sessionIdx : ℕ
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `BR93SessionRef` (`encRole` + binary `sessionIdx`). -/
dec_structure encBR93SessionRef decBR93SessionRef : BR93SessionRef where
  role : decRole, sessionIdx : Decoder.nat

/-- Oracle operations exposed to an active BR93 adversary. -/
inductive BR93Op where
  /-- Retrieve the encoded public parameters `(d, pkA, pkB)`. -/
  | getParams
  /-- Start a new initiator (Alice) session and obtain its first flow `msg1`. -/
  | sendInit
  /-- Deliver `msg1` to a new responder (Bob) session and obtain `(msg2, accepted)`. -/
  | sendRespond
  /-- Deliver `(sessionIdx, msg2)` to an initiator (Alice) session and obtain `accepted`. -/
  | sendFinish
  /-- Reveal the session key of a finished non-tested, non-partner-of-tested session. -/
  | reveal
  /-- Corrupt a party's long-term secret key (refused once `test` has succeeded). -/
  | corrupt
  /-- Challenge a fresh finished session (once per execution). -/
  | test
  deriving DecidableEq, Repr

instance : FinEnum BR93Op :=
  FinEnum.ofList [.getParams, .sendInit, .sendRespond, .sendFinish, .reveal, .corrupt, .test]
    (by rintro (_ | _ | _ | _ | _ | _ | _) <;> decide)

/-- Active multi-session BR93 adversary taking unary security parameter `n` and empty auxiliary
input `[]`, with oracle access to `BR93Op`. -/
abbrev BR93Adversary : Type := ℕ → List Bool → FunctionOracleComp BR93Op Bool

/-! ### Challenger session slots, state, and partner/freshness bridges to `Session.lean` -/

/-- State of one initiator or responder session stored by the BR93 challenger. -/
@[ext]
structure BR93Slot where
  /-- Ephemeral secret state word (e.g., binary exponent `encNat a`). -/
  ephState : List Bool
  /-- First flow wire message (`msg1`). -/
  msg1 : List Bool
  /-- Second flow wire message (`msg2`, `[]` while unfinished). -/
  msg2 : List Bool
  /-- Canonical share extracted from `msg1`. -/
  share1 : List Bool
  /-- Canonical share extracted from `msg2`. -/
  share2 : List Bool
  /-- Execution phase (`.running`, `.aborted`, or `.finished`). -/
  phase : Phase
  /-- Derived session key word (`[]` while unfinished). -/
  sessionKey : List Bool
  /-- Whether this session's key has been revealed. -/
  revealed : Bool
  deriving DecidableEq, Repr

/-- Framing encoding of `BR93Slot` via `enc_structure`. -/
enc_structure encBR93Slot : BR93Slot where
  ephState : encBits, msg1 : encBits, msg2 : encBits,
  share1 : encBits, share2 : encBits, phase : (encFinEnum Phase),
  sessionKey : encBits, revealed : encBool

namespace BR93Slot

/-- Project a challenger slot at index `idx` to a `SessionState` from `Session.lean`. -/
@[expose] def toSessionState (pkA pkB : List Bool) (role : Role) (idx : ℕ) (slot : BR93Slot) :
    SessionState (List Bool) (List Bool) (List Bool) :=
  match role with
  | .left =>
    { handle := ⟨pkA, idx⟩
      peer := pkB
      role := .left
      phase := slot.phase
      sent := [slot.share1]
      received := if slot.phase = .finished then [slot.share2] else []
      sessionKey := if slot.phase = .finished then some slot.sessionKey else none }
  | .right =>
    { handle := ⟨pkB, idx⟩
      peer := pkA
      role := .right
      phase := slot.phase
      sent := if slot.phase = .finished then [slot.share2] else []
      received := [slot.share1]
      sessionKey := if slot.phase = .finished then some slot.sessionKey else none }

/-- Boolean partner check between an initiator slot `a` and responder slot `b`: both finished
with identical canonical shares `(share1, share2)`. -/
@[expose] def matchesPartner (a b : BR93Slot) : Bool :=
  a.phase == .finished && b.phase == .finished && a.share1 == b.share1 && a.share2 == b.share2

/-- `BR93Slot.matchesPartner` characterizes `ArePartners` on the projected `SessionState`s. -/
theorem matchesPartner_iff_arePartners (pkA pkB : List Bool) (i j : ℕ) (a b : BR93Slot) :
    a.matchesPartner b = true ↔
      ArePartners (a.toSessionState pkA pkB .left i) (b.toSessionState pkA pkB .right j) := by
  simp only [matchesPartner, Bool.and_eq_true, beq_iff_eq, arePartners_iff, toSessionState,
    matchingConversations_iff, flipRole_right, true_and]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩
    simp [ha, hb, h1, h2]
  · rintro ⟨ha, hb, h1, h2⟩
    simp only [ha, hb, ↓reduceIte, List.cons.injEq, and_true] at h1 h2
    exact ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩

end BR93Slot

/-- Mutable challenger state of the multi-session BR93 experiment. -/
@[ext]
structure BR93State where
  /-- Initiator (Alice) sessions in creation order. -/
  alice : List BR93Slot := []
  /-- Responder (Bob) sessions in creation order. -/
  bob : List BR93Slot := []
  /-- Whether Alice's long-term key was corrupted. -/
  corruptedAlice : Bool := false
  /-- Whether Bob's long-term key was corrupted. -/
  corruptedBob : Bool := false
  /-- Whether a fresh `Test` query has succeeded. -/
  tested : Bool := false
  /-- Role of the tested session (meaningful when `tested = true`). -/
  testRole : Role := .left
  /-- Index of the tested session (meaningful when `tested = true`). -/
  testIdx : ℕ := 0
  deriving DecidableEq, Repr

/-- Framing encoding of `BR93State` via `enc_structure`. -/
enc_structure encBR93State : BR93State where
  alice : (encList encBR93Slot), bob : (encList encBR93Slot),
  corruptedAlice : encBool, corruptedBob : encBool,
  tested : encBool, testRole : encRole, testIdx : encNat

namespace BR93State

/-- Session list for `role` (`s.alice` for `.left`, `s.bob` for `.right`). -/
@[expose] def slots (s : BR93State) (role : Role) : List BR93Slot :=
  if role == .left then s.alice else s.bob

/-- Look up the session slot at `(role, idx)`. -/
@[expose] def getSlot (s : BR93State) (role : Role) (idx : ℕ) : Option BR93Slot :=
  (s.slots role)[idx]?

/-- Update the session slot at `(role, idx)`. -/
@[expose] def setSlot (s : BR93State) (role : Role) (idx : ℕ) (slot : BR93Slot) : BR93State :=
  if role == .left then { s with alice := s.alice.set idx slot }
  else { s with bob := s.bob.set idx slot }

/-- Whether any matching partner of `(role, slot)` has already been revealed. -/
@[expose] def hasPartnerRevealed (s : BR93State) (role : Role) (slot : BR93Slot) : Bool :=
  if role == .left then s.bob.any fun b => slot.matchesPartner b && b.revealed
  else s.alice.any fun a => a.matchesPartner slot && a.revealed

/-- Whether `(role, idx, slot)` is either the tested session itself or a matching partner of it. -/
@[expose] def isTestedOrPartner (s : BR93State) (role : Role) (idx : ℕ) (slot : BR93Slot) : Bool :=
  if !s.tested then false
  else if role == s.testRole then idx == s.testIdx
  else if s.testRole == .left then
    match s.alice[s.testIdx]? with
    | some a => a.matchesPartner slot
    | none => false
  else
    match s.bob[s.testIdx]? with
    | some b => slot.matchesPartner b
    | none => false

/-- Entity authentication check for a finished session `(role, slot)`: initiator sessions require a
matching finished responder; 2-message responder sessions require an originating honest initiator
flow sending `slot.share1`. -/
@[expose] def isAuthenticated (s : BR93State) (role : Role) (slot : BR93Slot) : Bool :=
  if role == .left then s.bob.any fun b => slot.matchesPartner b
  else s.alice.any fun a => a.share1 == slot.share1

/-- Update initiator slot `idx` upon finishing with `(msg2, share2, key)`. -/
@[expose] def finishSlot (s : BR93State) (idx : ℕ) (slot : BR93Slot)
    (msg2 share2 key : List Bool) : BR93State :=
  { s with
    alice := s.alice.set idx
      { slot with msg2 := msg2, share2 := share2, phase := .finished, sessionKey := key } }

/-- Pure deterministic handler for `BR93Op.reveal`. -/
@[expose] def revealStep (s : BR93State) (req : List Bool) : List Bool × BR93State :=
  let r := decBR93SessionRef.decode req
  match s.getSlot r.role r.sessionIdx with
  | none => ([], s)
  | some slot =>
    if slot.phase == .finished && !s.isTestedOrPartner r.role r.sessionIdx slot then
      (slot.sessionKey, s.setSlot r.role r.sessionIdx { slot with revealed := true })
    else
      ([], s)

/-- Pure deterministic handler for `BR93Op.corrupt`, returning secret keys iff `leakSK = true`. -/
@[expose] def corruptStep (s : BR93State) (leakSK : Bool) (skA skB req : List Bool) :
    List Bool × BR93State :=
  let role := decRole.decode req
  if s.tested then
    ([], s)
  else if role == .left then
    (if leakSK then skA else [], { s with corruptedAlice := true })
  else
    (if leakSK then skB else [], { s with corruptedBob := true })

/-- Pure freshness check and state update for `BR93Op.test`: returns `some (slot, s')` when the
queried session is eligible for a fresh `Test` query, and `none` otherwise. -/
@[expose] def testCheck (s : BR93State) (req : List Bool) : Option (BR93Slot × BR93State) :=
  let r := decBR93SessionRef.decode req
  if s.tested || s.corruptedAlice || s.corruptedBob then
    none
  else
    match s.getSlot r.role r.sessionIdx with
    | none => none
    | some slot =>
      if slot.phase == .finished && !slot.revealed && !s.hasPartnerRevealed r.role slot then
        some (slot, { s with tested := true, testRole := r.role, testIdx := r.sessionIdx })
      else
        none

/-- Unpack a successful `BR93State.testCheck` into its freshness invariants and updated state. -/
theorem spec_of_testCheck_eq_some {s : BR93State} {req : List Bool} {slot : BR93Slot}
    {s' : BR93State} (htc : s.testCheck req = some (slot, s')) :
    let r := decBR93SessionRef.decode req
    s.tested = false ∧ s.corruptedAlice = false ∧ s.corruptedBob = false ∧
    s.getSlot r.role r.sessionIdx = some slot ∧ slot.phase = .finished ∧ slot.revealed = false ∧
    s.hasPartnerRevealed r.role slot = false ∧
    s' = { s with tested := true, testRole := r.role, testIdx := r.sessionIdx } := by
  simp only [testCheck] at htc
  by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
  · simp [hguard] at htc
  · rw [ite_eq_right hguard] at htc
    cases hget : s.getSlot (decBR93SessionRef.decode req).role
        (decBR93SessionRef.decode req).sessionIdx with
    | none => simp [hget] at htc
    | some sl =>
      simp only [hget] at htc
      by_cases hfr : (sl.phase == .finished && !sl.revealed &&
          !s.hasPartnerRevealed (decBR93SessionRef.decode req).role sl) = true
      · rw [ite_eq_left hfr] at htc
        cases htc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfr
        exact ⟨by grind, by grind, by grind, hget, hfr.1.1, hfr.1.2, hfr.2, rfl⟩
      · simp [hfr] at htc

/-- Project all initiator and responder slots of `s` into a flat `SessionState` list. -/
@[expose] def toSessionTable (pkA pkB : List Bool) (s : BR93State) :
    List (SessionState (List Bool) (List Bool) (List Bool)) :=
  (s.alice.zipIdx.map fun p => p.1.toSessionState pkA pkB .left p.2) ++
  (s.bob.zipIdx.map fun p => p.1.toSessionState pkA pkB .right p.2)

/-- Project the corruption and per-slot reveal flags of `s` into a `CompromiseRecord`. -/
@[expose] def toCompromiseRecord (pkA pkB : List Bool) (s : BR93State) :
    CompromiseRecord (List Bool) where
  corrupted := (if s.corruptedAlice then [⟨pkA⟩] else []) ++
    (if s.corruptedBob then [⟨pkB⟩] else [])
  revealed :=
    ((s.alice.zipIdx.filter fun p => p.1.revealed).map fun p => ⟨⟨pkA, p.2⟩⟩) ++
    ((s.bob.zipIdx.filter fun p => p.1.revealed).map fun p => ⟨⟨pkB, p.2⟩⟩)

/-- Helper connecting `toCompromiseRecord.isRevealed` to the slot's `revealed` bit when
`pkA ≠ pkB`. -/
private theorem isRevealed_toCompromiseRecord_iff {pkA pkB : List Bool} (hne : pkA ≠ pkB)
    (s : BR93State) (role : Role) (idx : ℕ) (slot : BR93Slot)
    (hget : s.getSlot role idx = some slot) :
    (s.toCompromiseRecord pkA pkB).isRevealed
      (slot.toSessionState pkA pkB role idx).handle ↔ slot.revealed = true := by
  have hmemZip (l : List BR93Slot) (h : l[idx]? = some slot) :
      (∃ p ∈ l.zipIdx, p.1.revealed = true ∧ p.2 = idx) ↔ slot.revealed = true := by
    constructor
    · rintro ⟨⟨sl, j⟩, hmem, hrev, rfl⟩
      have hget' : l[j]? = some sl := List.mk_mem_zipIdx_iff_getElem?.mp hmem
      exact Option.some.inj (hget'.symm.trans h) ▸ hrev
    · intro hrev
      exact ⟨(slot, idx), List.mk_mem_zipIdx_iff_getElem?.mpr h, hrev, rfl⟩
  cases role with
  | left =>
    simp only [getSlot, slots, beq_self_eq_true, ↓reduceIte] at hget
    simp only [CompromiseRecord.isRevealed, toCompromiseRecord, BR93Slot.toSessionState,
      List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨_, (⟨p, ⟨hp, hrev⟩, rfl⟩ | ⟨p, ⟨_, _⟩, rfl⟩), heq⟩
      · simp only [SessionHandle.mk.injEq] at heq
        exact (hmemZip s.alice hget).mp ⟨p, hp, hrev, heq.2⟩
      · simp only [SessionHandle.mk.injEq] at heq
        exact (hne heq.1.symm).elim
    · intro hrev
      obtain ⟨p, hp, hpr, hp2⟩ := (hmemZip s.alice hget).mpr hrev
      exact ⟨⟨⟨pkA, p.2⟩⟩, Or.inl ⟨p, ⟨hp, hpr⟩, rfl⟩, by simp [hp2]⟩
  | right =>
    simp only [getSlot, slots, show (Role.right == .left) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hget
    simp only [CompromiseRecord.isRevealed, toCompromiseRecord, BR93Slot.toSessionState,
      List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨_, (⟨p, ⟨_, _⟩, rfl⟩ | ⟨p, ⟨hp, hrev⟩, rfl⟩), heq⟩
      · simp only [SessionHandle.mk.injEq] at heq
        exact (hne heq.1).elim
      · simp only [SessionHandle.mk.injEq] at heq
        exact (hmemZip s.bob hget).mp ⟨p, hp, hrev, heq.2⟩
    · intro hrev
      obtain ⟨p, hp, hpr, hp2⟩ := (hmemZip s.bob hget).mpr hrev
      exact ⟨⟨⟨pkB, p.2⟩⟩, Or.inr ⟨p, ⟨hp, hpr⟩, rfl⟩, by simp [hp2]⟩

/-- **Freshness bridge**: for distinct long-term public keys `pkA ≠ pkB` and any stored slot
`s.getSlot role idx = some slot`, the BR93 challenger's Boolean freshness guard in `testCheck`
holds if and only if the projected session satisfies `Session.BR93Fresh`. -/
theorem testFresh_iff_br93Fresh {pkA pkB : List Bool} (hne : pkA ≠ pkB)
    (s : BR93State) (role : Role) (idx : ℕ) (slot : BR93Slot)
    (hget : s.getSlot role idx = some slot) :
    (!(s.corruptedAlice || s.corruptedBob) &&
      slot.phase == .finished && !slot.revealed && !s.hasPartnerRevealed role slot) = true ↔
      BR93Fresh (s.toCompromiseRecord pkA pkB) (s.toSessionTable pkA pkB)
        (slot.toSessionState pkA pkB role idx) := by
  have hCorrA : (s.toCompromiseRecord pkA pkB).isCorrupted pkA ↔ s.corruptedAlice = true := by
    simp only [CompromiseRecord.isCorrupted, toCompromiseRecord, List.mem_append]
    cases s.corruptedAlice <;> cases s.corruptedBob <;> simp [hne.symm]
  have hCorrB : (s.toCompromiseRecord pkA pkB).isCorrupted pkB ↔ s.corruptedBob = true := by
    simp only [CompromiseRecord.isCorrupted, toCompromiseRecord, List.mem_append]
    cases s.corruptedAlice <;> cases s.corruptedBob <;> simp [hne]
  have hRevSelf := isRevealed_toCompromiseRecord_iff hne s role idx slot hget
  have hZipGet (l : List BR93Slot) (p : BR93Slot × ℕ) (hp : p ∈ l.zipIdx) :
      l[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.mp hp
  have hPartIff : (!s.hasPartnerRevealed role slot) = true ↔
      ∀ p ∈ s.toSessionTable pkA pkB,
        ArePartners (slot.toSessionState pkA pkB role idx) p →
          ¬ (s.toCompromiseRecord pkA pkB).isRevealed p.handle := by
    cases role with
    | left =>
      simp only [hasPartnerRevealed, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true',
        List.any_eq_false, Bool.and_eq_true, not_and, toSessionTable, List.mem_append,
        List.mem_map]
      constructor
      · rintro h p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) hpart
        · exact absurd hpart.matching.role_eq (by simp [BR93Slot.toSessionState])
        · have hgetB : s.getSlot .right q.2 = some q.1 := hZipGet s.bob q hq
          rw [isRevealed_toCompromiseRecord_iff hne s .right q.2 q.1 hgetB]
          exact h q.1 (List.mem_of_getElem? hgetB)
            ((BR93Slot.matchesPartner_iff_arePartners pkA pkB idx q.2 slot q.1).mpr hpart)
      · intro h b hb hm hrev
        rw [List.mem_iff_getElem] at hb
        rcases hb with ⟨j, hj, rfl⟩
        have hgetB : s.getSlot .right j = some s.bob[j] := List.getElem?_eq_getElem hj
        have hmemZ : (s.bob[j], j) ∈ s.bob.zipIdx :=
          List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
        exact h _ (Or.inr ⟨(s.bob[j], j), hmemZ, rfl⟩)
          ((BR93Slot.matchesPartner_iff_arePartners pkA pkB idx j slot s.bob[j]).mp hm)
          ((isRevealed_toCompromiseRecord_iff hne s .right j s.bob[j] hgetB).mpr hrev)
    | right =>
      simp only [hasPartnerRevealed, show (Role.right == .left) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true,
        not_and, toSessionTable, List.mem_append, List.mem_map]
      constructor
      · rintro h p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) hpart
        · have hgetA : s.getSlot .left q.2 = some q.1 := hZipGet s.alice q hq
          rw [isRevealed_toCompromiseRecord_iff hne s .left q.2 q.1 hgetA]
          exact h q.1 (List.mem_of_getElem? hgetA)
            ((BR93Slot.matchesPartner_iff_arePartners pkA pkB q.2 idx q.1 slot).mpr hpart.symm)
        · exact absurd hpart.matching.role_eq (by simp [BR93Slot.toSessionState])
      · intro h a ha hm hrev
        rw [List.mem_iff_getElem] at ha
        rcases ha with ⟨i, hi, rfl⟩
        have hgetA : s.getSlot .left i = some s.alice[i] := List.getElem?_eq_getElem hi
        have hmemZ : (s.alice[i], i) ∈ s.alice.zipIdx :=
          List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
        exact h _ (Or.inl ⟨(s.alice[i], i), hmemZ, rfl⟩)
          (((BR93Slot.matchesPartner_iff_arePartners pkA pkB i idx s.alice[i] slot).mp hm).symm)
          ((isRevealed_toCompromiseRecord_iff hne s .left i s.alice[i] hgetA).mpr hrev)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hca, hcb⟩, hfin⟩, hrev⟩, hpr⟩
    refine ⟨by cases role <;> exact hfin,
      fun hr => by simp [hRevSelf.mp hr] at hrev,
      hPartIff.mp (by simp [hpr]), ?_, ?_⟩
    · cases role <;> simp [BR93Slot.toSessionState, hCorrA, hCorrB, hca, hcb]
    · cases role <;> simp [BR93Slot.toSessionState, hCorrA, hCorrB, hca, hcb]
  · intro h
    have hca : s.corruptedAlice = false := by
      cases role with
      | left => exact Bool.eq_false_iff.mpr fun hc => h.not_corrupted_owner (hCorrA.mpr hc)
      | right => exact Bool.eq_false_iff.mpr fun hc => h.not_corrupted_peer (hCorrA.mpr hc)
    have hcb : s.corruptedBob = false := by
      cases role with
      | left => exact Bool.eq_false_iff.mpr fun hc => h.not_corrupted_peer (hCorrB.mpr hc)
      | right => exact Bool.eq_false_iff.mpr fun hc => h.not_corrupted_owner (hCorrB.mpr hc)
    have hfin : slot.phase = .finished := by cases role <;> exact h.finished
    have hrev : slot.revealed = false :=
      Bool.eq_false_iff.mpr fun hr => h.not_revealed_self (hRevSelf.mpr hr)
    have hpr : s.hasPartnerRevealed role slot = false := by
      simpa using hPartIff.mpr h.not_revealed_partner
    exact ⟨⟨⟨⟨hca, hcb⟩, hfin⟩, hrev⟩, hpr⟩

end BR93State

/-! ### BR93 challenger, games, advantage, and security predicate -/

/-- Stateful PMF query handler for the BR93 real (`ideal = false`) and ideal (`ideal = true`)
experiments at fixed parameters `(d, pkA, skA, pkB, skB)`. -/
@[expose] noncomputable def br93Challenger {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F) (n : ℕ)
    (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool) :
    BR93Op × List Bool → StateT BR93State PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩, s)
    | .sendInit =>
      (ProbComp.eval (P.initFlow n d skA pkA pkB)).map fun res =>
        let slot : BR93Slot :=
          ⟨res.1, res.2, [], P.flowShare res.2, [], .running, [], false⟩
        (res.2, { s with alice := s.alice ++ [slot] })
    | .sendRespond =>
      (ProbComp.eval (P.respondFlow n d skB pkA pkB req)).map fun res =>
        match res.2 with
        | none => (encRespondReply ⟨res.1, false⟩, s)
        | some key =>
          let slot : BR93Slot :=
            ⟨[], req, res.1, P.flowShare req, P.flowShare res.1, .finished, key, false⟩
          (encRespondReply ⟨res.1, true⟩, { s with bob := s.bob ++ [slot] })
    | .sendFinish =>
      let f := decBR93FinishReq.decode req
      match s.alice[f.sessionIdx]? with
      | none => PMF.pure (encBool false, s)
      | some slot =>
        if slot.phase == .running then
          match P.finishFlow n d skA pkA pkB slot.ephState slot.msg1 f.message with
          | none => PMF.pure (encBool false, s)
          | some key =>
            PMF.pure (encBool true,
              s.finishSlot f.sessionIdx slot f.message (P.flowShare f.message) key)
        else
          PMF.pure (encBool false, s)
    | .reveal => PMF.pure (s.revealStep req)
    | .corrupt => PMF.pure (s.corruptStep true skA skB req)
    | .test =>
      match s.testCheck req with
      | none => PMF.pure ([], s)
      | some (slot, s') =>
        if !ideal then
          PMF.pure (encSilentOption encBits (some slot.sessionKey), s')
        else if s.isAuthenticated s'.testRole slot then
          (P.idealKey d).map fun k => (encSilentOption encBits (some k), s')
        else
          PMF.pure (encSilentOption encBits none, s')

/-- Execute `adversary` at security parameter `n` in the BR93 game (`ideal = false` for real,
`ideal = true` for ideal). -/
@[expose] noncomputable def br93Game {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (adversary : BR93Adversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (P.longTermKeyGen n)).bind fun keysA =>
      (ProbComp.eval (P.longTermKeyGen n)).bind fun keysB =>
        (ProbOracleComp.runWith
          (br93Challenger P n d keysA.1 keysA.2 keysB.1 keysB.2 ideal)
          (adversary n []) {}).map Prod.fst

/-- Real-world BR93 AKE security game: a fresh `Test` query receives the real session key. -/
@[expose] noncomputable def br93RealGame {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) (adversary : BR93Adversary) (n : ℕ) : Game :=
  br93Game P setup false adversary n

/-- Ideal-world BR93 AKE security game: an authenticated fresh `Test` query receives an independent
key from `P.idealKey d`, while an unauthenticated acceptance receives `none` (`[]`). -/
@[expose] noncomputable def br93IdealGame {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) (adversary : BR93Adversary) (n : ℕ) : Game :=
  br93Game P setup true adversary n

/-- Distinguishing advantage of `adversary` in the BR93 experiment at parameter `n`, in `ℝ≥0`. -/
@[expose] noncomputable def br93Advantage {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) (adversary : BR93Adversary) (n : ℕ) : ℝ≥0 :=
  Game.advantage (br93RealGame P setup adversary n) (br93IdealGame P setup adversary n)

/-- BR93 security of `P` under group setup `setup`: every uniform strict oracle-PPT adversary has
negligible distinguishing advantage between `br93RealGame` and `br93IdealGame`. -/
@[expose] def BR93Secure {F : PrimeOrderGroupFamily} (P : TwoPartyAKE F)
    (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (br93RealGame P setup) (br93IdealGame P setup) (IsOraclePPT encBool)

/-! ### Unauthenticated ephemeral Diffie–Hellman and active MITM break (`br93Advantage = 1`) -/

/-- Unauthenticated ephemeral Diffie–Hellman key exchange over a `PrimeOrderGroupFamily`: Alice
sends `a • g`, Bob sends `b • g`, and each derives `(a * b) • g` with no authentication. -/
@[expose] noncomputable def unauthDH (F : PrimeOrderGroupFamily) : TwoPartyAKE F where
  longTermKeyGen _ := pure ([], [])
  initFlow n d _ _ _ := do
    let a ← F.sampleExp n d
    return (encNat a, F.smul (d, a, F.encode d (F.generator d)))
  respondFlow n d _ _ _ msg1 := do
    let b ← F.sampleExp n d
    return (F.smul (d, b, F.encode d (F.generator d)), some (F.smul (d, b, msg1)))
  finishFlow _ d _ _ _ ephState _ msg2 :=
    some (F.smul (d, ofBits ephState, msg2))
  flowShare := id
  idealKey d :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => F.encode d (c • F.generator d)

/-- Explicit 3-query active MITM adversary against `unauthDH`: starts initiator session `0`,
injects an unauthenticated forged reply directly into `sendFinish` (with no responder session
present), calls `test` on session `0`, and accepts iff a key is returned (`!reply.isEmpty`). -/
@[expose] def unauthDHMitmAdv : BR93Adversary := fun _ _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query (.sendInit, [])
  let _ ← List.take 0 <$> ProbOracleComp.query (.sendFinish, encBR93FinishReq ⟨0, []⟩)
  let reply ← List.take 1 <$> ProbOracleComp.query (.test, encBR93SessionRef ⟨.left, 0⟩)
  return !reply.isEmpty

/-- `unauthDHMitmAdv` is uniform strict oracle-PPT. -/
theorem isOraclePPT_unauthDHMitmAdv : IsOraclePPT encBool unauthDHMitmAdv := by
  realize_ppt [unauthDHMitmAdv]

/-- Evaluating `unauthDHMitmAdv` against `unauthDH` yields `PMF.pure true` in `br93RealGame` and
`PMF.pure false` in `br93IdealGame`. -/
private theorem eval_br93Game_unauthDHMitmAdv (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (n : ℕ) :
    br93Game (unauthDH F) setup ideal unauthDHMitmAdv n = PMF.pure (!ideal) := by
  simp only [br93Game, unauthDH, unauthDHMitmAdv, ProbComp.eval_pure, PMF.pure_bind]
  rw [← PMF.bind_const (setup n) (PMF.pure (!ideal))]
  refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, pmf_norm, br93Challenger, BR93State.finishSlot,
    BR93State.testCheck, decBR93FinishReq.decode_enc, decBR93SessionRef.decode_enc,
    BR93State.getSlot, BR93State.slots, BR93State.hasPartnerRevealed, BR93State.isAuthenticated,
    List.nil_append, Prod.map]
  cases ideal with
  | false => simp [encSilentOption_some, PMF.bind_const]
  | true => simp [encSilentOption_none, PMF.bind_const]

/-- **Exact advantage-`1` active MITM attack on `unauthDH`**: `unauthDHMitmAdv` distinguishes real
and ideal BR93 games of `unauthDH` with advantage `1` at every security parameter `n`. -/
theorem br93Advantage_unauthDHMitmAdv (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n : ℕ) :
    br93Advantage (unauthDH F) setup unauthDHMitmAdv n = 1 := by
  simp [br93Advantage, br93RealGame, br93IdealGame, eval_br93Game_unauthDHMitmAdv,
    Game.advantage_pure_false, Game.succProbability]

/-- Unauthenticated ephemeral Diffie–Hellman is not BR93-secure for any prime-order group family
and any setup distribution. -/
theorem not_br93Secure_unauthDH (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) :
    ¬ BR93Secure (unauthDH F) setup := by
  intro h
  have hneg := h unauthDHMitmAdv isOraclePPT_unauthDHMitmAdv
  have h1 : ∀ n, Game.advantage (br93RealGame (unauthDH F) setup unauthDHMitmAdv n)
      (br93IdealGame (unauthDH F) setup unauthDHMitmAdv n) = 1 :=
    br93Advantage_unauthDHMitmAdv F setup
  exact not_negligible_const (c := (1 : ℝ≥0)) one_ne_zero (hneg.congr h1)

/-! ### Signed ephemeral Diffie–Hellman (`signedDH`) -/

/-- Domain-separated signed authentication payloads for 2-message signed ephemeral Diffie–Hellman.
Using `enc_inductive` guarantees initiator and responder signed messages are disjoint bit strings
even when `pkA = pkB`. -/
inductive SignedDHAuthPayload where
  /-- Flow 1 payload signed by Alice: `(pkA, pkB, X)`. -/
  | init (pkA pkB shareX : List Bool)
  /-- Flow 2 payload signed by Bob: `(pkA, pkB, X, Y)`. -/
  | respond (pkA pkB shareX shareY : List Bool)
  deriving DecidableEq, Repr

/-- Framing encoding of `SignedDHAuthPayload` via `enc_inductive`. -/
enc_inductive encSignedDHAuthPayload : SignedDHAuthPayload where
  | init : encBits, encBits, encBits
  | respond : encBits, encBits, encBits, encBits

attribute [nolint defsWithUnderscore] encSignedDHAuthPayload_toSum encSignedDHAuthPayload_elim

/-- Two-message signed ephemeral Diffie–Hellman protocol over `F` and `S`: Alice signs
`(.init pkA pkB X)`, Bob verifies and signs `(.respond pkA pkB X Y)`, and both derive
`F.encode d ((a * b) • g)`. -/
@[expose] noncomputable def signedDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) :
    TwoPartyAKE F where
  longTermKeyGen := S.keyGen
  initFlow n d skA pkA pkB := do
    let a ← F.sampleExp n d
    let shareX := F.smul (d, a, F.encode d (F.generator d))
    let sigA ← S.sign skA (encSignedDHAuthPayload (.init pkA pkB shareX))
    return (encNat a, encSignedShareMsg ⟨shareX, sigA⟩)
  respondFlow n d skB pkA pkB msg1 :=
    let w := decSignedShareMsg.decode msg1
    if encSignedShareMsg w == msg1 &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig then do
      let b ← F.sampleExp n d
      let shareY := F.smul (d, b, F.encode d (F.generator d))
      let sigB ← S.sign skB (encSignedDHAuthPayload (.respond pkA pkB w.share shareY))
      return (encSignedShareMsg ⟨shareY, sigB⟩, some (F.smul (d, b, w.share)))
    else
      pure ([], none)
  finishFlow _ d _ pkA pkB ephState msg1 msg2 :=
    let w1 := decSignedShareMsg.decode msg1
    let w2 := decSignedShareMsg.decode msg2
    if encSignedShareMsg w2 == msg2 &&
        S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig then
      some (F.smul (d, ofBits ephState, w2.share))
    else
      none
  flowShare m := (decSignedShareMsg.decode m).share
  idealKey d :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun c => F.encode d (c • F.generator d)

/-- Honest execution of `signedDH F S` accepts on both sides, derives equal keys
`F.encode d ((a * b) • g)`, and produces partnered `SessionState`s (`ArePartners`). -/
theorem signedDH_correct (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) (n : ℕ)
    (d : F.Desc) {pkA skA pkB skB eph msg1 msg2 : List Bool} {optKeyB : Option (List Bool)}
    (hkA : (pkA, skA) ∈ (ProbComp.eval (S.keyGen n)).support)
    (hkB : (pkB, skB) ∈ (ProbComp.eval (S.keyGen n)).support)
    (h1 : (eph, msg1) ∈ (ProbComp.eval ((signedDH F S).initFlow n d skA pkA pkB)).support)
    (h2 : (msg2, optKeyB) ∈
      (ProbComp.eval ((signedDH F S).respondFlow n d skB pkA pkB msg1)).support) :
    ∃ a b : ℕ,
      (signedDH F S).flowShare msg1 = F.encode d ((a : ZMod (F.order d)) • F.generator d) ∧
      (signedDH F S).flowShare msg2 = F.encode d ((b : ZMod (F.order d)) • F.generator d) ∧
      optKeyB = some (F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) •
        F.generator d)) ∧
      (signedDH F S).finishFlow n d skA pkA pkB eph msg1 msg2 = optKeyB ∧
      ArePartners
        (BR93Slot.toSessionState pkA pkB .left 0
          ⟨eph, msg1, msg2, (signedDH F S).flowShare msg1, (signedDH F S).flowShare msg2,
            .finished,
            F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d), false⟩)
        (BR93Slot.toSessionState pkA pkB .right 0
          ⟨[], msg1, msg2, (signedDH F S).flowShare msg1, (signedDH F S).flowShare msg2,
            .finished,
            F.encode d (((a : ZMod (F.order d)) * (b : ZMod (F.order d))) • F.generator d),
            false⟩) := by
  supp_cases h1 [signedDH] with ⟨a, _, sigA, hsigA, rfl, rfl⟩
  have hverA : S.verify pkA
      (encSignedDHAuthPayload (.init pkA pkB (F.smul (d, a, F.encode d (F.generator d)))))
      sigA = true :=
    S.verify_sign n pkA skA hkA _ sigA hsigA
  simp only [signedDH, decSignedShareMsg.decode_enc, beq_self_eq_true, hverA, Bool.and_self,
    ↓reduceIte] at h2
  supp_cases h2 with ⟨b, _, sigB, hsigB, rfl, rfl⟩
  have hverB : S.verify pkB
      (encSignedDHAuthPayload (.respond pkA pkB
        (F.smul (d, a, F.encode d (F.generator d)))
        (F.smul (d, b, F.encode d (F.generator d))))) sigB = true :=
    S.verify_sign n pkB skB hkB _ sigB hsigB
  have hof : ofBits (encNat a) = a := Decoder.nat.decode_enc a
  simp only [F.smul_encode] at hverB
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [signedDH, decSignedShareMsg.decode_enc, F.smul_encode]
  · simp only [signedDH, decSignedShareMsg.decode_enc, F.smul_encode]
  · simp only [F.smul_encode, smul_smul, mul_comm]
  · simp only [signedDH, decSignedShareMsg.decode_enc, beq_self_eq_true, hof,
      F.smul_encode, hverB, Bool.and_self, ↓reduceIte, smul_smul, mul_comm]
  · exact (BR93Slot.matchesPartner_iff_arePartners pkA pkB 0 0 _ _).mp
      (by simp [BR93Slot.matchesPartner])

end Cslib.Crypto.Protocols.AKE
