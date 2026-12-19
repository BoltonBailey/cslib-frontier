/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
public import CslibFrontier.Computability.Distributed.Paxos.Quorums
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max

/-!
# Unified Quorum Certificates, Equivocation Accountability, and Lock-Transfer Algebra

Foundational quorum-certificate abstraction shared across Byzantine and crash-tolerant consensus
protocols (such as Multi-Paxos, PBFT, Tendermint, and HotStuff). Rather than duplicating quorum
intersection arithmetic, this module builds directly on
`Cslib.Distributed.ByzantineQuorum.QuorumSystem` ([MalkhiReiter1998], §5.1) and
`Cslib.Distributed.Paxos.QuorumSystem` ([HowardMalkhiSpiegelman2017], §5).

This module contains original unifying infrastructure and quorum-algebra lemmas parameterized over
abstract voting relations and lock maps; concrete protocol safety proofs live in protocol modules
importing this spine.

## Main definitions

* `Cslib.Distributed.Consensus.QuorumCert`: quorum certificate `(tag, val, voters)` attesting a
  quorum of votes for `val` at protocol tag `tag`.
* `Cslib.Distributed.Consensus.QuorumCert.ValidFor`,
  `Cslib.Distributed.Consensus.QuorumCert.ValidPrepareFor`,
  `Cslib.Distributed.Consensus.QuorumCert.ValidAcceptFor`: validity against
  `ByzantineQuorum.QuorumSystem` and phase-specific `Paxos.QuorumSystem`.
* `Cslib.Distributed.Consensus.QuorumCert.IsByzQuorum`,
  `Cslib.Distributed.Consensus.QuorumCert.IsCrashQuorum`: threshold specializations bundling the
  resilience preconditions `3 * f < |P|` and `2 * f < |P|` alongside `|P| - f ≤ |voters|` (ruling
  out truncated-subtraction degeneracies when `|P| ≤ 3 * f` or `|P| ≤ 2 * f`).
* `Cslib.Distributed.Consensus.HonestNonEquivocating`,
  `Cslib.Distributed.Consensus.QuorumCert.BackedBy`,
  `Cslib.Distributed.Consensus.EquivocatedAt`: abstract voting-soundness and equivocation
  predicates.
* `Cslib.Distributed.Consensus.LockedAtLeast`,
  `Cslib.Distributed.Consensus.HighestLocked`,
  `Cslib.Distributed.Consensus.QuorumExtends`: generic lock-transfer algebra over ordered views.

## Main results

* `Cslib.Distributed.Consensus.quorumCert_inter_honest_of_dissemination`,
  `Cslib.Distributed.Consensus.quorumCert_inter_honest`,
  `Cslib.Distributed.Consensus.quorumCert_inter_crash`: honest-overlap and crash-overlap lemmas.
* `Cslib.Distributed.Consensus.quorumCert_val_eq_of_dissemination`,
  `Cslib.Distributed.Consensus.quorumCert_val_eq_of_honest_unique`,
  `Cslib.Distributed.Consensus.quorumCert_val_eq_of_crash_unique`: non-equivocation uniqueness for
  same-tag quorum certificates.
* `Cslib.Distributed.Consensus.quorumCert_fork_equivocators_card_ge`,
  `Cslib.Distributed.Consensus.quorumCert_fork_byzantine_card_gt`: unconditional Byzantine
  equivocation accountability without assuming `|F| ≤ f`—any same-tag fork witnesses at least
  `f + 1` provably equivocating validators.
* `Cslib.Distributed.Consensus.exists_highestLocked_of_nonempty`,
  `Cslib.Distributed.Consensus.quorumExtends_of_byzQuorum_lock`,
  `Cslib.Distributed.Consensus.quorumExtends_of_paxosQuorum_lock`: lock-transfer lemmas across
  Byzantine threshold quorums and flexible Paxos quorums.
* `Cslib.Distributed.Consensus.exists_splitBrain_quorumCerts_fin3`: sharpness counterexample on
  `Fin 3` (`f = 1`, `|P| = 3 * f`) constructing conflicting `2`-voter QCs whose intersection lies
  inside a single Byzantine validator `F = {2}`.

## References

* [D. Malkhi, M. Reiter, *Byzantine quorum systems*][MalkhiReiter1998]
* [H. Howard, D. Malkhi, and A. Spiegelman, *Flexible Paxos*][HowardMalkhiSpiegelman2017]
* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance*][CastroLiskov1999]
-/

public section

namespace Cslib.Distributed.Consensus

open Finset

/-! ### Quorum certificates and quorum-system validity -/

/-- A quorum certificate attesting that every validator in `voters` endorsed `val` at protocol tag
`tag` (for example, a view, round, slot, or phase identifier). -/
@[ext]
structure QuorumCert (P Tag Val : Type*) where
  /-- Protocol tag identifying the round, view, slot, or voting phase. -/
  tag : Tag
  /-- Value certified by `voters`. -/
  val : Val
  /-- Set of distinct validators contributing matching votes. -/
  voters : Finset P
  deriving @[expose] DecidableEq

/-- `qc` is valid for a `ByzantineQuorum.QuorumSystem` when its voter set belongs to `qs.quorums`.
-/
@[expose] def QuorumCert.ValidFor {P Tag Val : Type*}
    (qs : ByzantineQuorum.QuorumSystem P) (qc : QuorumCert P Tag Val) : Prop :=
  qc.voters ∈ qs.quorums

/-- Validity against a `ByzantineQuorum.QuorumSystem` is decidable. -/
instance QuorumCert.instDecidableValidFor {P Tag Val : Type*} [DecidableEq P]
    (qs : ByzantineQuorum.QuorumSystem P) (qc : QuorumCert P Tag Val) :
    Decidable (qc.ValidFor qs) :=
  inferInstanceAs (Decidable (qc.voters ∈ qs.quorums))

/-- `qc` is a valid prepare certificate for a phase-specific `Paxos.QuorumSystem`. -/
@[expose] def QuorumCert.ValidPrepareFor {P Tag Val : Type*} [DecidableEq P]
    (qs : Paxos.QuorumSystem P) (qc : QuorumCert P Tag Val) : Prop :=
  qc.voters ∈ qs.prepareQuorums

/-- Prepare-quorum validity is decidable. -/
instance QuorumCert.instDecidableValidPrepareFor {P Tag Val : Type*} [DecidableEq P]
    (qs : Paxos.QuorumSystem P) (qc : QuorumCert P Tag Val) :
    Decidable (qc.ValidPrepareFor qs) :=
  inferInstanceAs (Decidable (qc.voters ∈ qs.prepareQuorums))

/-- `qc` is a valid accept certificate for a phase-specific `Paxos.QuorumSystem`. -/
@[expose] def QuorumCert.ValidAcceptFor {P Tag Val : Type*} [DecidableEq P]
    (qs : Paxos.QuorumSystem P) (qc : QuorumCert P Tag Val) : Prop :=
  qc.voters ∈ qs.acceptQuorums

/-- Accept-quorum validity is decidable. -/
instance QuorumCert.instDecidableValidAcceptFor {P Tag Val : Type*} [DecidableEq P]
    (qs : Paxos.QuorumSystem P) (qc : QuorumCert P Tag Val) :
    Decidable (qc.ValidAcceptFor qs) :=
  inferInstanceAs (Decidable (qc.voters ∈ qs.acceptQuorums))

/-- Threshold Byzantine quorum certificate predicate: `3 * f < Fintype.card P` and `qc.voters`
contains at least `Fintype.card P - f` validators (which equals `2 * f + 1` when
`Fintype.card P = 3 * f + 1`, and yields a `f`-threshold dissemination quorum system for every
`3 * f < Fintype.card P`). Bundling `3 * f < Fintype.card P` rules out truncated-subtraction
degeneracies when `Fintype.card P ≤ 3 * f`. -/
@[expose] def QuorumCert.IsByzQuorum {P Tag Val : Type*} [Fintype P]
    (f : ℕ) (qc : QuorumCert P Tag Val) : Prop :=
  3 * f < Fintype.card P ∧ Fintype.card P - f ≤ qc.voters.card

/-- Threshold Byzantine quorum membership is decidable. -/
instance QuorumCert.instDecidableIsByzQuorum {P Tag Val : Type*} [Fintype P]
    (f : ℕ) (qc : QuorumCert P Tag Val) : Decidable (qc.IsByzQuorum f) :=
  inferInstanceAs (Decidable (3 * f < Fintype.card P ∧ Fintype.card P - f ≤ qc.voters.card))

/-- Threshold crash quorum certificate predicate: `2 * f < Fintype.card P` and `qc.voters` contains
at least `Fintype.card P - f` validators (matching `Paxos.majorityQuorums`). Bundling
`2 * f < Fintype.card P` rules out truncated-subtraction degeneracies when
`Fintype.card P ≤ 2 * f`. -/
@[expose] def QuorumCert.IsCrashQuorum {P Tag Val : Type*} [Fintype P]
    (f : ℕ) (qc : QuorumCert P Tag Val) : Prop :=
  2 * f < Fintype.card P ∧ Fintype.card P - f ≤ qc.voters.card

/-- Threshold crash quorum membership is decidable. -/
instance QuorumCert.instDecidableIsCrashQuorum {P Tag Val : Type*} [Fintype P]
    (f : ℕ) (qc : QuorumCert P Tag Val) : Decidable (qc.IsCrashQuorum f) :=
  inferInstanceAs (Decidable (2 * f < Fintype.card P ∧ Fintype.card P - f ≤ qc.voters.card))

/-! ### Bridges to `ByzantineQuorum` and `Paxos` quorum systems -/

/-- Validity for `ByzantineQuorum.thresholdQuorums P k` reduces to `k ≤ qc.voters.card`. -/
@[simp, scoped grind =]
theorem QuorumCert.validFor_thresholdQuorums_iff {P Tag Val : Type*} [Fintype P]
    {k : ℕ} {qc : QuorumCert P Tag Val} :
    qc.ValidFor (ByzantineQuorum.thresholdQuorums P k) ↔ k ≤ qc.voters.card :=
  ByzantineQuorum.mem_thresholdQuorums_iff

/-- Validity for `ByzantineQuorum.disseminationThresholdQuorums P f` reduces to the minimal
dissemination threshold `(Fintype.card P + f + 2) / 2 ≤ qc.voters.card`. -/
@[simp, scoped grind =]
theorem QuorumCert.validFor_disseminationThresholdQuorums_iff {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val} :
    qc.ValidFor (ByzantineQuorum.disseminationThresholdQuorums P f) ↔
      (Fintype.card P + f + 2) / 2 ≤ qc.voters.card :=
  ByzantineQuorum.mem_thresholdQuorums_iff

/-- Prepare validity for `Paxos.majorityQuorums ht` reduces to
`Fintype.card P - t ≤ qc.voters.card`. -/
@[simp, scoped grind =]
theorem QuorumCert.validPrepareFor_majorityQuorums_iff {P Tag Val : Type*} [Fintype P]
    [DecidableEq P] {t : ℕ} (ht : 2 * t < Fintype.card P) {qc : QuorumCert P Tag Val} :
    qc.ValidPrepareFor (Paxos.majorityQuorums ht) ↔
      Fintype.card P - t ≤ qc.voters.card :=
  Paxos.mem_majorityQuorums_prepare_iff ht qc.voters

/-- Accept validity for `Paxos.majorityQuorums ht` reduces to
`Fintype.card P - t ≤ qc.voters.card`. -/
@[simp, scoped grind =]
theorem QuorumCert.validAcceptFor_majorityQuorums_iff {P Tag Val : Type*} [Fintype P]
    [DecidableEq P] {t : ℕ} (ht : 2 * t < Fintype.card P) {qc : QuorumCert P Tag Val} :
    qc.ValidAcceptFor (Paxos.majorityQuorums ht) ↔
      Fintype.card P - t ≤ qc.voters.card :=
  Paxos.mem_majorityQuorums_accept_iff ht qc.voters

/-- A threshold Byzantine QC satisfies `3 * f < Fintype.card P`. -/
theorem QuorumCert.IsByzQuorum.three_mul_lt_card {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsByzQuorum f) :
    3 * f < Fintype.card P :=
  h.1

scoped grind_pattern QuorumCert.IsByzQuorum.three_mul_lt_card => qc.IsByzQuorum f

/-- A threshold Byzantine QC has at least `Fintype.card P - f` voters. -/
theorem QuorumCert.IsByzQuorum.sub_le_card {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsByzQuorum f) :
    Fintype.card P - f ≤ qc.voters.card :=
  h.2

scoped grind_pattern QuorumCert.IsByzQuorum.sub_le_card => qc.IsByzQuorum f

/-- A threshold Byzantine QC has at least `2 * f + 1` voters. -/
theorem QuorumCert.IsByzQuorum.two_mul_add_one_le_card {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsByzQuorum f) :
    2 * f + 1 ≤ qc.voters.card := by
  have := h.1
  have := h.2
  omega

scoped grind_pattern QuorumCert.IsByzQuorum.two_mul_add_one_le_card => qc.IsByzQuorum f

/-- Every threshold Byzantine QC is valid for `ByzantineQuorum.thresholdQuorums P (|P| - f)`. -/
theorem QuorumCert.IsByzQuorum.validFor_thresholdQuorums {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsByzQuorum f) :
    qc.ValidFor (ByzantineQuorum.thresholdQuorums P (Fintype.card P - f)) :=
  QuorumCert.validFor_thresholdQuorums_iff.mpr h.2

/-- When `Fintype.card P = 3 * f + 1`, `2 * f + 1 ≤ qc.voters.card` suffices for `IsByzQuorum f`.
-/
theorem QuorumCert.IsByzQuorum.of_three_mul_add_one {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val}
    (hn : Fintype.card P = 3 * f + 1) (hcard : 2 * f + 1 ≤ qc.voters.card) :
    qc.IsByzQuorum f :=
  ⟨by omega, by omega⟩

/-- A threshold crash QC satisfies `2 * f < Fintype.card P`. -/
theorem QuorumCert.IsCrashQuorum.two_mul_lt_card {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsCrashQuorum f) :
    2 * f < Fintype.card P :=
  h.1

scoped grind_pattern QuorumCert.IsCrashQuorum.two_mul_lt_card => qc.IsCrashQuorum f

/-- A threshold crash QC has at least `Fintype.card P - f` voters. -/
theorem QuorumCert.IsCrashQuorum.sub_le_card {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsCrashQuorum f) :
    Fintype.card P - f ≤ qc.voters.card :=
  h.2

scoped grind_pattern QuorumCert.IsCrashQuorum.sub_le_card => qc.IsCrashQuorum f

/-- A threshold crash QC has at least `f + 1` voters. -/
theorem QuorumCert.IsCrashQuorum.add_one_le_card {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsCrashQuorum f) :
    f + 1 ≤ qc.voters.card := by
  have := h.1
  have := h.2
  omega

scoped grind_pattern QuorumCert.IsCrashQuorum.add_one_le_card => qc.IsCrashQuorum f

/-- Every threshold crash QC is prepare-valid for `Paxos.majorityQuorums`. -/
theorem QuorumCert.IsCrashQuorum.validPrepareFor_majorityQuorums {P Tag Val : Type*} [Fintype P]
    [DecidableEq P] {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsCrashQuorum f) :
    qc.ValidPrepareFor (Paxos.majorityQuorums h.1) :=
  (QuorumCert.validPrepareFor_majorityQuorums_iff h.1).mpr h.2

/-- Every threshold crash QC is accept-valid for `Paxos.majorityQuorums`. -/
theorem QuorumCert.IsCrashQuorum.validAcceptFor_majorityQuorums {P Tag Val : Type*} [Fintype P]
    [DecidableEq P] {f : ℕ} {qc : QuorumCert P Tag Val} (h : qc.IsCrashQuorum f) :
    qc.ValidAcceptFor (Paxos.majorityQuorums h.1) :=
  (QuorumCert.validAcceptFor_majorityQuorums_iff h.1).mpr h.2

/-! ### Quorum intersection and honest-overlap lemmas -/

/-- **Generic dissemination honest-overlap:** in any `f`-threshold dissemination quorum system, two
valid certificates share at least one honest validator `p ∉ F` whenever `F.card ≤ f`. -/
theorem quorumCert_inter_honest_of_dissemination {P Tag Val : Type*} [DecidableEq P]
    {qs : ByzantineQuorum.QuorumSystem P} {f : ℕ}
    (hqs : qs.IsThresholdDisseminationQuorumSystem f)
    {F : Finset P} (hF : F.card ≤ f)
    {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.ValidFor qs) (h₂ : qc₂.ValidFor qs) :
    ∃ p ∈ qc₁.voters ∩ qc₂.voters, p ∉ F := by
  obtain ⟨p, hp⟩ := hqs.2 qc₁.voters h₁ qc₂.voters h₂ F hF
  exact ⟨p, (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩

/-- **Threshold Byzantine honest-overlap (`quorumCert_inter_honest`):** given `F.card ≤ f` and two
threshold Byzantine QCs (`3 * f < |P|`, `|voters| ≥ |P| - f`), there exists an honest validator
`p ∉ F` in `qc₁.voters ∩ qc₂.voters`. -/
theorem quorumCert_inter_honest {P Tag Val : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} (hF : F.card ≤ f)
    {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.IsByzQuorum f) (h₂ : qc₂.IsByzQuorum f) :
    ∃ p ∈ qc₁.voters ∩ qc₂.voters, p ∉ F :=
  quorumCert_inter_honest_of_dissemination
    (ByzantineQuorum.isThresholdDisseminationQuorumSystem_thresholdQuorums_sub h₁.1)
    hF h₁.validFor_thresholdQuorums h₂.validFor_thresholdQuorums

/-- **Flexible Paxos cross-phase overlap:** any prepare-valid QC and accept-valid QC for the same
`Paxos.QuorumSystem` share at least one validator. -/
theorem quorumCert_inter_paxos {P Tag Val : Type*} [DecidableEq P]
    {qs : Paxos.QuorumSystem P} {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.ValidPrepareFor qs) (h₂ : qc₂.ValidAcceptFor qs) :
    (qc₁.voters ∩ qc₂.voters).Nonempty :=
  qs.inter_nonempty qc₁.voters h₁ qc₂.voters h₂

/-- **Crash-majority overlap (`quorumCert_inter_crash`):** two threshold crash QCs (`2 * f < |P|`,
`|voters| ≥ |P| - f`) share at least one validator (via `Paxos.majorityQuorums`). Under crash
faults, even a validator that later crashes does not equivocate, so non-empty intersection suffices
for safety. -/
theorem quorumCert_inter_crash {P Tag Val : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.IsCrashQuorum f) (h₂ : qc₂.IsCrashQuorum f) :
    (qc₁.voters ∩ qc₂.voters).Nonempty :=
  quorumCert_inter_paxos h₁.validPrepareFor_majorityQuorums h₂.validAcceptFor_majorityQuorums

/-! ### Non-equivocation uniqueness and Byzantine equivocation accountability -/

/-- Honest non-equivocation for a voting relation `Voted`: no validator outside `F` votes for two
distinct values at the same `tag`. -/
@[expose] def HonestNonEquivocating {P Tag Val : Type*}
    (F : Finset P) (Voted : P → Tag → Val → Prop) : Prop :=
  ∀ p ∉ F, ∀ t v₁ v₂, Voted p t v₁ → Voted p t v₂ → v₁ = v₂

/-- Every honest validator (`p ∉ F`) listed in `qc.voters` actually cast a matching vote under
`Voted`. Setting `F = ∅` expresses authenticated backing for every validator in `qc.voters`. -/
@[expose] def QuorumCert.BackedBy {P Tag Val : Type*}
    (F : Finset P) (Voted : P → Tag → Val → Prop) (qc : QuorumCert P Tag Val) : Prop :=
  ∀ p ∈ qc.voters, p ∉ F → Voted p qc.tag qc.val

/-- Validator `p` provably equivocated at `tag` under `Voted` by voting for two distinct values. -/
@[expose] def EquivocatedAt {P Tag Val : Type*}
    (Voted : P → Tag → Val → Prop) (p : P) (tag : Tag) : Prop :=
  ∃ v₁ v₂, v₁ ≠ v₂ ∧ Voted p tag v₁ ∧ Voted p tag v₂

/-- **Non-equivocation uniqueness (generic dissemination quorum system):** if honest validators
(`p ∉ F`, `|F| ≤ f`) never equivocate at the same `tag`, then any two valid backed certificates for
a `f`-threshold dissemination quorum system with the same `tag` carry the same `val`. -/
theorem quorumCert_val_eq_of_dissemination {P Tag Val : Type*} [DecidableEq P]
    {qs : ByzantineQuorum.QuorumSystem P} {f : ℕ}
    (hqs : qs.IsThresholdDisseminationQuorumSystem f)
    {F : Finset P} (hF : F.card ≤ f)
    {Voted : P → Tag → Val → Prop} (huniq : HonestNonEquivocating F Voted)
    {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.ValidFor qs) (h₂ : qc₂.ValidFor qs)
    (hb₁ : qc₁.BackedBy F Voted) (hb₂ : qc₂.BackedBy F Voted)
    (htag : qc₁.tag = qc₂.tag) :
    qc₁.val = qc₂.val := by
  obtain ⟨p, hp, hpF⟩ := quorumCert_inter_honest_of_dissemination hqs hF h₁ h₂
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_inter.mp hp
  exact huniq p hpF qc₁.tag qc₁.val qc₂.val (hb₁ p hp₁ hpF) (htag ▸ hb₂ p hp₂ hpF)

/-- **Non-equivocation uniqueness (`quorumCert_val_eq_of_honest_unique`):** under threshold
Byzantine quorums (`3 * f < |P|`, `|voters| ≥ |P| - f`) and `|F| ≤ f`, if honest validators never
cast conflicting votes at the same `tag`, any two backed QCs with the same `tag` carry the same
`val`. -/
theorem quorumCert_val_eq_of_honest_unique {P Tag Val : Type*} [Fintype P]
    {F : Finset P} {f : ℕ} (hF : F.card ≤ f)
    {Voted : P → Tag → Val → Prop} (huniq : HonestNonEquivocating F Voted)
    {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.IsByzQuorum f) (h₂ : qc₂.IsByzQuorum f)
    (hb₁ : qc₁.BackedBy F Voted) (hb₂ : qc₂.BackedBy F Voted)
    (htag : qc₁.tag = qc₂.tag) :
    qc₁.val = qc₂.val := by
  classical
  exact quorumCert_val_eq_of_dissemination
    (ByzantineQuorum.isThresholdDisseminationQuorumSystem_thresholdQuorums_sub h₁.1)
    hF huniq h₁.validFor_thresholdQuorums h₂.validFor_thresholdQuorums hb₁ hb₂ htag

/-- **Crash-quorum non-equivocation uniqueness:** if no validator equivocates (as in crash-stop
fault models, where `F = ∅`), any two backed threshold crash QCs with the same `tag` carry the
same `val`. -/
theorem quorumCert_val_eq_of_crash_unique {P Tag Val : Type*} [Fintype P]
    {f : ℕ} {Voted : P → Tag → Val → Prop} (huniq : HonestNonEquivocating ∅ Voted)
    {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.IsCrashQuorum f) (h₂ : qc₂.IsCrashQuorum f)
    (hb₁ : qc₁.BackedBy ∅ Voted) (hb₂ : qc₂.BackedBy ∅ Voted)
    (htag : qc₁.tag = qc₂.tag) :
    qc₁.val = qc₂.val := by
  classical
  obtain ⟨p, hp⟩ := quorumCert_inter_crash h₁ h₂
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_inter.mp hp
  have hp0 : p ∉ (∅ : Finset P) := Finset.notMem_empty p
  exact huniq p hp0 qc₁.tag qc₁.val qc₂.val (hb₁ p hp₁ hp0) (htag ▸ hb₂ p hp₂ hp0)

/-- Any two valid certificates for a `f`-threshold dissemination quorum system overlap in at least
`f + 1` validators (without assuming any fault bound `|F| ≤ f`). -/
theorem quorumCert_inter_card_ge_of_dissemination {P Tag Val : Type*} [DecidableEq P]
    {qs : ByzantineQuorum.QuorumSystem P} {f : ℕ}
    (hqs : qs.IsThresholdDisseminationQuorumSystem f)
    {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.ValidFor qs) (h₂ : qc₂.ValidFor qs) :
    f + 1 ≤ (qc₁.voters ∩ qc₂.voters).card :=
  (ByzantineQuorum.QuorumSystem.isThresholdDisseminationQuorumSystem_iff_card_inter.mp hqs).2
    qc₁.voters h₁ qc₂.voters h₂

/-- Any two threshold Byzantine QCs (`3 * f < |P|`, `|voters| ≥ |P| - f`) overlap in at least
`f + 1` validators. -/
theorem quorumCert_inter_card_ge {P Tag Val : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.IsByzQuorum f) (h₂ : qc₂.IsByzQuorum f) :
    f + 1 ≤ (qc₁.voters ∩ qc₂.voters).card :=
  quorumCert_inter_card_ge_of_dissemination
    (ByzantineQuorum.isThresholdDisseminationQuorumSystem_thresholdQuorums_sub h₁.1)
    h₁.validFor_thresholdQuorums h₂.validFor_thresholdQuorums

scoped grind_pattern quorumCert_inter_card_ge =>
  qc₁.IsByzQuorum f, qc₂.IsByzQuorum f

/-- **Byzantine equivocation accountability (`quorumCert_fork_equivocators_card_ge`):** *without*
assuming `F.card ≤ f`, if two authenticated threshold Byzantine QCs (`IsByzQuorum f`, backed for
every voter by `Voted`) have the same `tag` and conflicting values `qc₁.val ≠ qc₂.val`, then their
intersection `qc₁.voters ∩ qc₂.voters` has cardinality at least `f + 1` and every validator in it
provably equivocated at `qc₁.tag`. -/
theorem quorumCert_fork_equivocators_card_ge {P Tag Val : Type*} [Fintype P] [DecidableEq P]
    {f : ℕ} {Voted : P → Tag → Val → Prop}
    {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.IsByzQuorum f) (h₂ : qc₂.IsByzQuorum f)
    (hb₁ : qc₁.BackedBy ∅ Voted) (hb₂ : qc₂.BackedBy ∅ Voted)
    (htag : qc₁.tag = qc₂.tag) (hne : qc₁.val ≠ qc₂.val) :
    f + 1 ≤ (qc₁.voters ∩ qc₂.voters).card ∧
      ∀ p ∈ qc₁.voters ∩ qc₂.voters, EquivocatedAt Voted p qc₁.tag := by
  refine ⟨quorumCert_inter_card_ge h₁ h₂, fun p hp => ?_⟩
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_inter.mp hp
  have hp0 : p ∉ (∅ : Finset P) := Finset.notMem_empty p
  exact ⟨qc₁.val, qc₂.val, hne, hb₁ p hp₁ hp0, htag ▸ hb₂ p hp₂ hp0⟩

/-- **Accountability fault-budget violation:** if two threshold Byzantine QCs with the same `tag`
and distinct values `qc₁.val ≠ qc₂.val` are backed for honest validators (`BackedBy F Voted`) and
validators outside `F` do not equivocate, then `qc₁.voters ∩ qc₂.voters ⊆ F` and therefore
`f < F.card` (more than `f` validators are provably Byzantine, even without authentication of
faulty votes). -/
theorem quorumCert_fork_byzantine_card_gt {P Tag Val : Type*} [Fintype P] [DecidableEq P]
    {F : Finset P} {f : ℕ} {Voted : P → Tag → Val → Prop}
    (huniq : HonestNonEquivocating F Voted)
    {qc₁ qc₂ : QuorumCert P Tag Val}
    (h₁ : qc₁.IsByzQuorum f) (h₂ : qc₂.IsByzQuorum f)
    (hb₁ : qc₁.BackedBy F Voted) (hb₂ : qc₂.BackedBy F Voted)
    (htag : qc₁.tag = qc₂.tag) (hne : qc₁.val ≠ qc₂.val) :
    qc₁.voters ∩ qc₂.voters ⊆ F ∧ f < F.card := by
  have hsub : qc₁.voters ∩ qc₂.voters ⊆ F := fun p hp => by
    by_contra hpF
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_inter.mp hp
    exact hne (huniq p hpF qc₁.tag qc₁.val qc₂.val (hb₁ p hp₁ hpF) (htag ▸ hb₂ p hp₂ hpF))
  exact ⟨hsub,
    Nat.lt_of_succ_le ((quorumCert_inter_card_ge h₁ h₂).trans (Finset.card_le_card hsub))⟩

/-! ### Lock-transfer and quorum-extension algebra -/

/-- Every validator in `L` holds a lock certificate at view at least `v₀`. -/
@[expose] def LockedAtLeast {P View Val : Type*} [Preorder View]
    (locked : P → Option (QuorumCert P View Val)) (L : Finset P) (v₀ : View) : Prop :=
  ∀ p ∈ L, ∃ qc, locked p = some qc ∧ v₀ ≤ qc.tag

/-- `qc` is a highest-view certificate reported among voters in `Q` under `locked`. -/
@[expose] def HighestLocked {P View Val : Type*} [Preorder View]
    (Q : Finset P) (locked : P → Option (QuorumCert P View Val))
    (qc : QuorumCert P View Val) : Prop :=
  (∃ p ∈ Q, locked p = some qc) ∧ ∀ q ∈ Q, ∀ qc', locked q = some qc' → qc'.tag ≤ qc.tag

/-- `Q` safely extends `(v₀, val₀)` under lock map `locked`: some voter in `Q` reports a lock at
view `≥ v₀`, and every highest-locked certificate over `Q` has view `≥ v₀` and carries `val₀`. -/
@[expose] def QuorumExtends {P View Val : Type*} [Preorder View]
    (locked : P → Option (QuorumCert P View Val)) (Q : Finset P) (v₀ : View) (val₀ : Val) : Prop :=
  (∃ p ∈ Q, ∃ qc, locked p = some qc ∧ v₀ ≤ qc.tag) ∧
    ∀ qc, HighestLocked Q locked qc → v₀ ≤ qc.tag ∧ qc.val = val₀

/-- Over a linearly ordered view type, any quorum `Q` containing at least one locked validator
admits a `HighestLocked` certificate. -/
theorem exists_highestLocked_of_nonempty {P View Val : Type*} [LinearOrder View]
    {Q : Finset P} {locked : P → Option (QuorumCert P View Val)}
    {p₀ : P} (hp₀ : p₀ ∈ Q) {qc₀ : QuorumCert P View Val} (hlock₀ : locked p₀ = some qc₀) :
    ∃ qc, HighestLocked Q locked qc := by
  classical
  let lockedSet : Finset P := Q.filter fun p => (locked p).isSome
  have hne : lockedSet.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, by simp [hlock₀]⟩⟩
  let tagOf (p : P) : View :=
    match locked p with
    | some qc => qc.tag
    | none => qc₀.tag
  obtain ⟨pMax, hpMax, hmax⟩ := Finset.exists_max_image lockedSet tagOf hne
  obtain ⟨hpMaxQ, hpMaxSome⟩ := Finset.mem_filter.mp hpMax
  obtain ⟨qcMax, hqcMax⟩ := Option.isSome_iff_exists.mp hpMaxSome
  refine ⟨qcMax, ⟨pMax, hpMaxQ, hqcMax⟩, fun q hq qc' hqc' => ?_⟩
  have hqMem : q ∈ lockedSet := Finset.mem_filter.mpr ⟨hq, by simp [hqc']⟩
  simpa only [tagOf, hqc', hqcMax] using hmax q hqMem

/-- If some voter `p ∈ Q` holds a lock at view `≥ v₀`, then every `HighestLocked` certificate over
`Q` also has view `≥ v₀`. -/
theorem highestLocked_tag_ge_of_mem {P View Val : Type*} [Preorder View]
    {Q : Finset P} {locked : P → Option (QuorumCert P View Val)}
    {p : P} (hp : p ∈ Q) {qcₚ : QuorumCert P View Val} (hlp : locked p = some qcₚ)
    {v₀ : View} (hv₀ : v₀ ≤ qcₚ.tag) {hi : QuorumCert P View Val}
    (hhi : HighestLocked Q locked hi) :
    v₀ ≤ hi.tag :=
  hv₀.trans (hhi.2 p hp qcₚ hlp)

/-- **Generic lock-transfer step:** if some voter `p ∈ Q` holds a lock at view `≥ v₀`, and every
certificate reported by `Q` at view `≥ v₀` carries `val₀`, then `QuorumExtends locked Q v₀ val₀`.
-/
theorem quorumExtends_of_inter_locked {P View Val : Type*} [Preorder View]
    {locked : P → Option (QuorumCert P View Val)} {Q : Finset P} {v₀ : View} {val₀ : Val}
    {p : P} (hpQ : p ∈ Q) {qcₚ : QuorumCert P View Val}
    (hlp : locked p = some qcₚ) (hv₀ : v₀ ≤ qcₚ.tag)
    (hinv : ∀ q ∈ Q, ∀ qc, locked q = some qc → v₀ ≤ qc.tag → qc.val = val₀) :
    QuorumExtends locked Q v₀ val₀ := by
  refine ⟨⟨p, hpQ, qcₚ, hlp, hv₀⟩, fun hi hhi => ?_⟩
  have hge : v₀ ≤ hi.tag := highestLocked_tag_ge_of_mem hpQ hlp hv₀ hhi
  obtain ⟨q, hqQ, hlq⟩ := hhi.1
  exact ⟨hge, hinv q hqQ hi hlq hge⟩

/-- **Byzantine quorum lock-transfer (`quorumExtends_of_byzQuorum_lock`):** if `qc₀` is a threshold
Byzantine QC (`IsByzQuorum f`), `Q` is a threshold quorum (`|P| - f ≤ Q.card`), `F.card ≤ f`,
every honest voter in `qc₀.voters \ F` holds a lock at view `≥ qc₀.tag`, and every certificate
reported in `Q` at view `≥ qc₀.tag` carries `qc₀.val`, then
`QuorumExtends locked Q qc₀.tag qc₀.val`. -/
theorem quorumExtends_of_byzQuorum_lock {P View Val : Type*} [Fintype P] [DecidableEq P]
    [Preorder View] {F Q : Finset P} {f : ℕ} (hF : F.card ≤ f)
    {qc₀ : QuorumCert P View Val} (hqc₀ : qc₀.IsByzQuorum f)
    (hQ : Fintype.card P - f ≤ Q.card)
    {locked : P → Option (QuorumCert P View Val)}
    (hlocked : LockedAtLeast locked (qc₀.voters \ F) qc₀.tag)
    (hinv : ∀ q ∈ Q, ∀ qc, locked q = some qc → qc₀.tag ≤ qc.tag → qc.val = qc₀.val) :
    QuorumExtends locked Q qc₀.tag qc₀.val := by
  let qcQ : QuorumCert P View Val := ⟨qc₀.tag, qc₀.val, Q⟩
  have hqcQ : qcQ.IsByzQuorum f := ⟨hqc₀.1, hQ⟩
  obtain ⟨p, hp, hpF⟩ := quorumCert_inter_honest hF hqc₀ hqcQ
  obtain ⟨hp₁, hp₂⟩ := Finset.mem_inter.mp hp
  obtain ⟨qcₚ, hlp, hv₀⟩ := hlocked p (Finset.mem_sdiff.mpr ⟨hp₁, hpF⟩)
  exact quorumExtends_of_inter_locked hp₂ hlp hv₀ hinv

/-- **Flexible Paxos lock-transfer (`quorumExtends_of_paxosQuorum_lock`):** if `qc₀` is an accept
quorum certificate for `qs`, `Q ∈ qs.prepareQuorums`, every voter in `qc₀.voters` holds a lock at
view `≥ qc₀.tag`, and every certificate reported in `Q` at view `≥ qc₀.tag` carries `qc₀.val`, then
`QuorumExtends locked Q qc₀.tag qc₀.val`. -/
theorem quorumExtends_of_paxosQuorum_lock {P View Val : Type*} [DecidableEq P] [Preorder View]
    {qs : Paxos.QuorumSystem P} {Q : Finset P}
    {qc₀ : QuorumCert P View Val} (hqc₀ : qc₀.ValidAcceptFor qs) (hQ : Q ∈ qs.prepareQuorums)
    {locked : P → Option (QuorumCert P View Val)}
    (hlocked : LockedAtLeast locked qc₀.voters qc₀.tag)
    (hinv : ∀ q ∈ Q, ∀ qc, locked q = some qc → qc₀.tag ≤ qc.tag → qc.val = qc₀.val) :
    QuorumExtends locked Q qc₀.tag qc₀.val := by
  obtain ⟨p, hp⟩ := qs.inter_nonempty Q hQ qc₀.voters hqc₀
  obtain ⟨hpQ, hp₀⟩ := Finset.mem_inter.mp hp
  obtain ⟨qcₚ, hlp, hv₀⟩ := hlocked p hp₀
  exact quorumExtends_of_inter_locked hpQ hlp hv₀ hinv

/-! ### Sharpness counterexample at `|P| = 3 * f` (`Fin 3, f = 1`) -/

/-- **Concrete `< 3 * f + 1` split-brain counterexample (`exists_splitBrain_quorumCerts_fin3`):**
on `Fin 3` with `f = 1` (`|P| = 3 * f`), there exist a single-validator Byzantine set `F = {2}`
(`F.card ≤ 1`), a non-equivocating honest voting relation `Voted`, and two `2`-voter
(`= 2 * f = |P| - f`) quorum certificates at the same tag with distinct values `false ≠ true`
whose intersection `{2}` has cardinality `1 ≤ f` and lies entirely inside `F`. Thus a single
Byzantine validator can certify conflicting QCs without any honest validator equivocating. -/
theorem exists_splitBrain_quorumCerts_fin3 :
    ∃ (F : Finset (Fin 3)) (Voted : Fin 3 → Unit → Bool → Prop)
      (qc₁ qc₂ : QuorumCert (Fin 3) Unit Bool),
      F.card ≤ 1 ∧
      HonestNonEquivocating F Voted ∧
      qc₁.ValidFor (ByzantineQuorum.thresholdQuorums (Fin 3) 2) ∧
      qc₂.ValidFor (ByzantineQuorum.thresholdQuorums (Fin 3) 2) ∧
      qc₁.BackedBy ∅ Voted ∧
      qc₂.BackedBy ∅ Voted ∧
      qc₁.tag = qc₂.tag ∧
      qc₁.val ≠ qc₂.val ∧
      (qc₁.voters ∩ qc₂.voters).card ≤ 1 ∧
      qc₁.voters ∩ qc₂.voters ⊆ F := by
  let F : Finset (Fin 3) := {2}
  let Voted : Fin 3 → Unit → Bool → Prop :=
    fun p _ b => (p = 0 ∧ b = false) ∨ (p = 1 ∧ b = true) ∨ p = 2
  let qc₁ : QuorumCert (Fin 3) Unit Bool := ⟨(), false, {0, 2}⟩
  let qc₂ : QuorumCert (Fin 3) Unit Bool := ⟨(), true, {1, 2}⟩
  refine ⟨F, Voted, qc₁, qc₂, by decide, ?_, by decide, by decide, ?_, ?_, rfl, by decide,
    by decide, by decide⟩
  · intro p hpF _ v₁ v₂ hv₁ hv₂
    have hp2 : p ≠ 2 := Finset.notMem_singleton.mp hpF
    rcases hv₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · rcases hv₂ with ⟨_, rfl⟩ | ⟨h01, _⟩ | h02
      · rfl
      · exact absurd h01 (by decide)
      · exact absurd h02 hp2
    · rcases hv₂ with ⟨h10, _⟩ | ⟨_, rfl⟩ | h12
      · exact absurd h10 (by decide)
      · rfl
      · exact absurd h12 hp2
    · exact absurd rfl hp2
  · intro p hp _
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Finset.mem_singleton.mp hp'))
  · intro p hp _
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Finset.mem_singleton.mp hp'))

end Cslib.Distributed.Consensus
