/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Combinatorics.UniformCapacity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Conflicting certificate capacity under state-erasing recovery

Consider one fixed set of signer identities and one conflict domain in which distinct values
conflict. A correct identity signs at most one distinct value in each incarnation. A recovery
starts another incarnation while retaining the identity and signing key; previously released
signatures remain available. Byzantine identities have no voting or recovery restriction.

This module gives an exact certificate-formation criterion for this finite history model. With
`k` distinct values, threshold `q`, Byzantine set `B`, and at most `r p` recoveries at correct
identity `p`, histories forming all `k` certificates exist precisely when

`k * q ≤ k * B.card + ∑ p ∈ univ \ B, min k (r p + 1)`.

The necessity counts signer-value incidences. The converse uses the uniform-capacity allocation
theorem and realizes each correct signer's assigned values in successive incarnations. It does
not assume that suitable signer sets or histories already exist.

These are histories of votes, with ideal attribution to signers. They do not model message
delivery, certificate acceptance, leader eligibility, or phase/view/locking restrictions of a
multi-phase consensus protocol. Empty epochs, repeated votes across epochs, zero thresholds and
zero requested certificates are all admitted. The existence theorem supplies a vote-history
witness, not a certified running-time bound.

The multi-certificate recovery-budget characterization is an original formulation in this
development, using classical finite allocation mathematics. Related work
[MallickChebolu2026], §2 and §5, studies pairs of single-step certificates and counts identities
that recover; repeated recoveries of one identity count once there. No research-priority claim
is made for the formulation here.

## Main definitions

* `RecoveryHistory`: the votes released in an initial incarnation and each later incarnation.
* `RecoveryHistory.IncarnationClean`: at most one distinct value per incarnation.
* `RecoveryHistory.signedValues`: all values with a released signature from that identity.
* `certificateSigners`: the identities whose histories contain a signature for a value.

## Main results

* `RecoveryHistory.IncarnationClean.card_signedValues_le`: each recovery adds at most one
  distinct signed value.
* `RecoveryHistory.exists_clean_history`: any finite set of values is realized with exactly
  `card - 1` recoveries, taking zero recoveries for the empty set.
* `exists_certified_histories_iff`: the exact capacity criterion, including its constructive
  sufficiency direction.

## References

* [A. Mallick, I. Chebolu, *When Can Stateless Recovery Defeat Byzantine Quorum Safety?*
  *A Tight Normal Form for Single-Step BFT*][MallickChebolu2026]
-/

public section

namespace Cslib.Distributed.ByzantineQuorum

open Finset
open Cslib.ForMathlib.Finset (exists_card_eq_load_le_iff)
open scoped BigOperators

/-- The released votes of one identity, grouped by incarnations. Each entry of `recoveredVotes`
follows one state-erasing recovery; an empty entry represents an incarnation that never votes.
The record retains old signatures as an external history, not as recovery-persistent local state. -/
structure RecoveryHistory (V : Type*) where
  /-- Values signed before the first recovery. -/
  initialVotes : Finset V
  /-- Values signed in the successive incarnations after recovery. -/
  recoveredVotes : List (Finset V)

namespace RecoveryHistory

variable {V : Type*} [DecidableEq V]

/-- No incarnation signs two distinct values in the fixed conflict domain. -/
@[expose] def IncarnationClean (h : RecoveryHistory V) : Prop :=
  h.initialVotes.card ≤ 1 ∧ ∀ s ∈ h.recoveredVotes, s.card ≤ 1

/-- All values signed by this identity, including signatures released before recovery. -/
@[expose] def signedValues (h : RecoveryHistory V) : Finset V :=
  h.initialVotes ∪ h.recoveredVotes.toFinset.biUnion id

/-- An incarnation-clean identity with `r` recoveries signs at most `r + 1` distinct values. -/
theorem IncarnationClean.card_signedValues_le {h : RecoveryHistory V}
    (hc : h.IncarnationClean) : h.signedValues.card ≤ h.recoveredVotes.length + 1 := by
  calc
    h.signedValues.card ≤ h.initialVotes.card +
        (h.recoveredVotes.toFinset.biUnion id).card := card_union_le _ _
    _ ≤ 1 + ∑ s ∈ h.recoveredVotes.toFinset, s.card :=
      Nat.add_le_add hc.1 card_biUnion_le
    _ ≤ 1 + ∑ _s ∈ h.recoveredVotes.toFinset, 1 :=
      Nat.add_le_add_left (sum_le_sum fun s hs => hc.2 s (List.mem_toFinset.mp hs)) 1
    _ ≤ h.recoveredVotes.length + 1 := by
      simpa [Nat.add_comm] using Nat.add_le_add_left h.recoveredVotes.toFinset_card_le 1

private def historyOfList : List V → RecoveryHistory V
  | [] => ⟨∅, []⟩
  | v :: vs => ⟨{v}, vs.map fun w => {w}⟩

private theorem historyOfList_spec (vs : List V) :
    (historyOfList vs).IncarnationClean ∧
      (historyOfList vs).recoveredVotes.length = vs.length - 1 ∧
      (historyOfList vs).signedValues = vs.toFinset := by
  cases vs with
  | nil => simp [historyOfList, IncarnationClean, signedValues]
  | cons v vs =>
    refine ⟨by simp [historyOfList, IncarnationClean], by simp [historyOfList], ?_⟩
    ext w
    simp [historyOfList, signedValues, eq_comm]

/-- Realize any finite set of signed values in clean incarnations with the minimum number of
recoveries: one fewer than the number of values, or zero for an empty set. -/
theorem exists_clean_history (s : Finset V) :
    ∃ h : RecoveryHistory V, h.IncarnationClean ∧
      h.recoveredVotes.length = s.card - 1 ∧ h.signedValues = s := by
  refine ⟨historyOfList s.toList, ?_⟩
  simpa only [length_toList, toList_toFinset] using historyOfList_spec s.toList

end RecoveryHistory

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Identities that have released a signature for `v`, before or after any of their recoveries.
Membership records ideal signer attribution; repeated votes from an identity count only once. -/
@[expose] def certificateSigners (h : P → RecoveryHistory V) (v : V) : Finset P :=
  univ.filter fun p => v ∈ (h p).signedValues

/-- Exact feasibility of `k` conflicting threshold certificates in the incarnation-history model.
Correct identities are incarnation-clean and obey their individual recovery budgets. Byzantine
identities have no such restriction. The conclusion concerns formation, with ideal signer
attribution; it is not a theorem about acceptance or safety of a multi-phase consensus protocol. -/
theorem exists_certified_histories_iff (B : Finset P) (r : P → ℕ) (k q : ℕ) :
    (∃ h : P → RecoveryHistory (Fin k),
      (∀ p ∉ B, (h p).IncarnationClean ∧ (h p).recoveredVotes.length ≤ r p) ∧
      ∀ v, q ≤ (certificateSigners h v).card) ↔
      k * q ≤ k * B.card + ∑ p ∈ univ \ B, min k (r p + 1) := by
  classical
  let cap : P → ℕ := fun p => if p ∈ B then k else r p + 1
  have hsum : (∑ p, min k (cap p)) =
      k * B.card + ∑ p ∈ univ \ B, min k (r p + 1) := by
    simp [cap, apply_ite, sum_ite, filter_notMem_eq_sdiff, Nat.mul_comm]
  rw [← hsum, ← exists_card_eq_load_le_iff cap k q]
  constructor
  · rintro ⟨h, hclean, hcert⟩
    choose Q hsub hcard using fun v => exists_subset_card_eq (hcert v)
    refine ⟨Q, hcard, fun p => ?_⟩
    rw [← card_filter]
    by_cases hp : p ∈ B
    · simpa [cap, hp] using
        (card_le_univ (s := univ.filter fun v : Fin k => p ∈ Q v))
    · have hsubValues : (univ.filter fun v : Fin k => p ∈ Q v) ⊆
          (h p).signedValues := by
        intro v hv
        have := hsub v (mem_filter.mp hv).2
        exact (mem_filter.mp this).2
      have hbound := (card_le_card hsubValues).trans
        (hclean p hp).1.card_signedValues_le
      have hr := (hclean p hp).2
      simp only [cap, ite_eq_right hp]
      omega
  · rintro ⟨Q, hcard, hload⟩
    let values : P → Finset (Fin k) := fun p => univ.filter fun v => p ∈ Q v
    choose h hclean hresets hvalues using fun p =>
      RecoveryHistory.exists_clean_history (values p)
    refine ⟨h, fun p hp => ⟨hclean p, ?_⟩, fun v => ?_⟩
    · have hbound : (values p).card ≤ r p + 1 := by
        simpa only [values, card_filter, cap, ite_eq_right hp] using hload p
      rw [hresets p]
      omega
    · have hsigners : certificateSigners h v = Q v := by
        ext p
        simp [certificateSigners, hvalues, values]
      rw [hsigners, hcard v]

end Cslib.Distributed.ByzantineQuorum
