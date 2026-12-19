/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Basic
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Init
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for UC Random-Oracle Commitment

Definitions and word-length interface bounds for total, polynomial-time-decodable `WordPort`
presentations of `froDyadic` and `roCommitProtocol` (`roCommitHybrid` over `froDyadic`) in the
static-corruption, two-party, single-session, pull-based word model (#8377, #5293; not ITM UC
[Canetti2020]).

The `fcom` party, backdoor, and routed ideal-network ports (`fcomPartyPort`, `fcomBackPort`,
`fcomIdealNetPort`, and `length_fcomPartyPort_reply_le`) come from
`CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`, matching `coinTossRealNetPort`.
Digests and salts use binary `encNat` / `Decoder.nat`. The module also provides word-length
interface lemmas for `encROCommitQuery` and incoming `roCommitRealNetPort` requests used to charge
cache and state growth in `ROCommitment.SimStep`, `ROCommitment.Certificates`, and
`ROCommitment.Realize`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encROCommitQuery`: binary encoding of `(b, r) : ROCommitQuery` as a
  framed bit followed by `encNat r`.
* `Cslib.Crypto.Protocols.UC.ROCommitNetQ.equivSum`: bijective payload representation for the
  unrouted commitment channel queries.
* `Cslib.Crypto.Protocols.UC.roQueryPort`, `Cslib.Crypto.Protocols.UC.roPartyPort`,
  `Cslib.Crypto.Protocols.UC.roIdealNetPort`: certified word ports for `froDyadic`.
* `Cslib.Crypto.Protocols.UC.roCommitRawNetPort`, `Cslib.Crypto.Protocols.UC.roCommitFullNetPort`,
  `Cslib.Crypto.Protocols.UC.roCommitRealNetPort`: certified network word ports for
  `roCommitProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-- Corruption-routed ideal network query type for `fcom`. -/
abbrev ComIdealNetQ : Type := RoutedNetQ 2 CommitmentInput CommitmentBackdoor

/-- Corruption-routed ideal network reply type for `fcom`. -/
abbrev ComIdealNetR : Type := RoutedNetR CommitmentOutput (Option CommitmentOutput)

/-- Corruption-routed real network query type for `roCommitProtocol`. -/
abbrev ROCommitRoutedQ : Type := RoutedNetQ 2 CommitmentInput ROCommitFullNetQ

/-- Corruption-routed real network reply type for `roCommitProtocol`. -/
abbrev ROCommitRoutedR : Type := RoutedNetR CommitmentOutput ROCommitFullNetR

/-- Binary encoding of a random-oracle commitment query `(b, r) : Bool × ℕ`.

Wire layout: the framed bit `delimit [b] = [true, b, false]` followed immediately by the binary
natural number `encNat r`, i.e. `(b, r) ↦ true :: b :: false :: encNat r`. -/
abbrev encROCommitQuery : ROCommitQuery ↪ List Bool := encProd encBool encNat

/-- Bijective payload representation of `ROCommitNetQ` as `Bool ⊕ (ℕ ⊕ ROCommitQuery)`. -/
@[expose] port_equiv ROCommitNetQ.equivSum : ROCommitNetQ ≃ Bool ⊕ (ℕ ⊕ ROCommitQuery) where
  | .readCommit <=> .inl false
  | .readOpen <=> .inl true
  | .deliverCommit c <=> .inr (.inl c)
  | .deliverOpen o <=> .inr (.inr o)

/-- Primitive random-oracle word port for `ROCommitQuery → ℕ` using binary natural numbers.

Wire layout:
* queries: `(b, r) ↦ encROCommitQuery (b, r) = true :: b :: false :: encNat r`;
* replies: `v ↦ encNat v`. -/
@[expose] def roQueryPort : WordPort ROCommitQuery ℕ :=
  .ofDecoder (.pair .bool .nat) .nat

/-- Two-party word port for `froDyadic 2 ROCommitQuery outBits`. -/
abbrev roPartyPort : WordPort (Fin 2 × ROCommitQuery) (Option ℕ) := WordPort.party roQueryPort

/-- Statically routed ideal network word port for `froDyadic 2 ROCommitQuery outBits`. -/
abbrev roIdealNetPort : WordPort (RoutedNetQ 2 ROCommitQuery ROCommitQuery) (RoutedNetR ℕ ℕ) :=
  WordPort.sum roPartyPort roQueryPort

/-- Unrouted raw network word port for `roCommitHybrid` (`ROCommitNetQ → ROCommitNetR`).

Wire layout:
* queries: `.readCommit ↦ [false, false]`, `.readOpen ↦ [false, true]`,
  `.deliverCommit c ↦ true :: false :: encNat c`,
  `.deliverOpen o ↦ true :: true :: encROCommitQuery o`;
* replies: `.ack ↦ []`, `.commitMsg none ↦ [true, false]`,
  `.commitMsg (some h) ↦ true :: false :: true :: encNat h`,
  `.openMsg none ↦ [true, true]`,
  `.openMsg (some o) ↦ true :: true :: true :: encROCommitQuery o`. -/
@[expose] def roCommitRawNetPort : WordPort ROCommitNetQ ROCommitNetR :=
  .ofEquiv ROCommitNetQ.equivSum (.sum .bool (.sum .nat (.pair .bool .nat)))
    (port_equiv% (ROCommitNetR ≃ Option (Option ℕ ⊕ Option ROCommitQuery))
      | .ack <=> none
      | .commitMsg c <=> some (.inl c)
      | .openMsg o <=> some (.inr o))
    (.option (.sum (.option .nat) (.option (.pair .bool .nat))))

/-- Unrouted full network word port for `roCommitProtocol`. -/
abbrev roCommitFullNetPort : WordPort ROCommitFullNetQ ROCommitFullNetR :=
  WordPort.sum roCommitRawNetPort roIdealNetPort

/-- Statically routed real network word port for `roCommitProtocol`. -/
abbrev roCommitRealNetPort : WordPort ROCommitRoutedQ ROCommitRoutedR :=
  WordPort.sum fcomPartyPort roCommitFullNetPort

/-- An encoded random-oracle query `(b, r)` has length `(encNat r).length + 3`. -/
@[simp, ro_commit_simps]
theorem length_encROCommitQuery (q : ROCommitQuery) :
    (encROCommitQuery q).length = (encNat q.2).length + 3 := by
  enc_len [encROCommitQuery]

/-- Encoded length of the routed no-op party reply `.inl none` on `roCommitRealNetPort`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_inl_none :
    (roCommitRealNetPort.reply (.inl none)).length = 1 := rfl

/-- Encoded length of the commitment-channel acknowledgement `.inr (.inl .ack)`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_ack :
    (roCommitRealNetPort.reply (.inr (.inl .ack))).length = 2 := rfl

/-- Encoded length of the empty commitment-message reply `.inr (.inl (.commitMsg none))`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_commitMsg_none :
    (roCommitRealNetPort.reply (.inr (.inl (.commitMsg none)))).length = 4 := rfl

/-- Encoded length of a commitment-digest reply `.inr (.inl (.commitMsg (some h)))`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_commitMsg_some (h : ℕ) :
    (roCommitRealNetPort.reply (.inr (.inl (.commitMsg (some h))))).length =
      (encNat h).length + 5 := by
  change (true :: false :: true :: false :: true :: encNat h).length = _
  simp only [List.length_cons]

scoped grind_pattern length_roCommitRealNetPort_reply_commitMsg_some =>
  PlainNetR.commitMsg (some h)

/-- Encoded length of the empty opening-message reply `.inr (.inl (.openMsg none))`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_openMsg_none :
    (roCommitRealNetPort.reply (.inr (.inl (.openMsg none)))).length = 4 := rfl

/-- Encoded length of a commitment-opening reply `.inr (.inl (.openMsg (some o)))`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_openMsg_some (o : ROCommitQuery) :
    (roCommitRealNetPort.reply (.inr (.inl (.openMsg (some o))))).length =
      (encNat o.2).length + 8 := by
  change (true :: false :: true :: true :: true :: encROCommitQuery o).length = _
  simp only [List.length_cons, length_encROCommitQuery]

scoped grind_pattern length_roCommitRealNetPort_reply_openMsg_some =>
  PlainNetR.openMsg (some o)

/-- Encoded length of a rejected random-oracle party reply `.inr (.inr (.inl none))`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_roParty_none :
    (roCommitRealNetPort.reply (.inr (.inr (.inl none)))).length = 3 := rfl

/-- Encoded length of an answered random-oracle party reply `.inr (.inr (.inl (some v)))`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_roParty_some (v : ℕ) :
    (roCommitRealNetPort.reply (.inr (.inr (.inl (some v))))).length = (encNat v).length + 4 := by
  change (true :: true :: false :: true :: encNat v).length = _
  simp only [List.length_cons]

/-- Encoded length of a random-oracle backdoor reply `.inr (.inr (.inr v))`. -/
@[simp, ro_commit_simps]
theorem length_roCommitRealNetPort_reply_roBack (v : ℕ) :
    (roCommitRealNetPort.reply (.inr (.inr (.inr v)))).length = (encNat v).length + 3 := by
  change (true :: true :: true :: encNat v).length = _
  simp only [List.length_cons]

/-- A `deliverCommit c` payload fits inside its encoded `roCommitRealNetPort` request. -/
theorem length_encNat_le_roCommitRealNetPort_deliverCommit (c : ℕ) :
    (encNat c).length ≤ (roCommitRealNetPort.query (.inr (.inl (.deliverCommit c)))).length := by
  change (encNat c).length ≤ (true :: false :: true :: false :: encNat c).length
  simp only [List.length_cons]
  omega

scoped grind_pattern length_encNat_le_roCommitRealNetPort_deliverCommit =>
  PlainNetQ.deliverCommit c

/-- A `deliverOpen (b, r)` salt fits inside its encoded `roCommitRealNetPort` request. -/
theorem length_encNat_le_roCommitRealNetPort_deliverOpen (o : ROCommitQuery) :
    (encNat o.2).length ≤ (roCommitRealNetPort.query (.inr (.inl (.deliverOpen o)))).length := by
  change (encNat o.2).length ≤ (true :: false :: true :: true :: encROCommitQuery o).length
  enc_len [encROCommitQuery]

/-- A routed random-oracle party query salt fits inside its encoded `roCommitRealNetPort` query. -/
theorem length_encNat_le_roCommitRealNetPort_roParty (i : Fin 2) (q : ROCommitQuery) :
    (encNat q.2).length ≤ (roCommitRealNetPort.query (.inr (.inr (.inl (i, q))))).length := by
  enc_len [WordPort.sum, WordPort.party, roQueryPort, encROCommitQuery]

/-- A random-oracle backdoor query salt fits inside its encoded `roCommitRealNetPort` request. -/
theorem length_encNat_le_roCommitRealNetPort_roBack (q : ROCommitQuery) :
    (encNat q.2).length ≤ (roCommitRealNetPort.query (.inr (.inr (.inr q)))).length := by
  enc_len [WordPort.sum, roQueryPort, encROCommitQuery]

end Cslib.Crypto.Protocols.UC

end
