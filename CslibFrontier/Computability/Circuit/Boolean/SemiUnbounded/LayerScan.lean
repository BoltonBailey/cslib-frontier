/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerReplay
import Mathlib.Data.Finset.Card

/-!
# Running the proof-tree tally scan

Traverse a list of gates of one layer, carrying a count and total weight. Skip gates that
have no supplied certificate. Reject if a supplied certificate fails to replay. For a
duplicate-free enumeration, the two final counters match the transcript tally.

This is the executable tally loop in van Melkebeek and Prakriya [VanMelkebeekPrakriya2019],
preprint Appendix A, Algorithm 2, lines 1–12, with the target gate's output omitted.
-/

public section

open Finset

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

variable {G : Type*} {C : LayeredSemiUnboundedCircuit G} {k : ℕ}

/-- The two running counters in the layer scan. -/
structure LayerScanTally where
  /-- Number of selected gates checked so far. -/
  count : ℕ
  /-- Total weight of the checked replay trees. -/
  total : ℕ

/-- Check each selected replay and accumulate the count and weight sum. -/
@[expose] def LayerChoices.scan [DecidableRel C.orChild] (w : G → ℕ)
    (branch : LayerChoices C k) :
    List {g // C.layer g = k} → LayerScanTally → Option LayerScanTally
  | [], tally => some tally
  | g :: gates, tally =>
    match branch g with
    | none => branch.scan w gates tally
    | some choices => do
      let weight ← replayAtLayerGate w g choices
      branch.scan w gates ⟨tally.count + 1, tally.total + weight⟩

open Classical in
private theorem LayerChoices.scan_eq_some_iff [DecidableRel C.orChild] (w : G → ℕ)
    (branch : LayerChoices C k) (gates : List {g // C.layer g = k}) (hn : gates.Nodup)
    (start finish : LayerScanTally) :
    let selected := gates.toFinset.filter fun g => (branch g).isSome
    let value := fun g : {g // C.layer g = k} =>
      (branch g).bind (replayAtLayerGate w g)
    branch.scan w gates start = some finish ↔
      (∀ g ∈ selected, (value g).isSome) ∧
        finish.count = start.count + selected.card ∧
        finish.total = start.total + ∑ g ∈ selected, (value g).getD 0 := by
  induction gates generalizing start with
  | nil =>
      cases start
      cases finish
      simp only [LayerChoices.scan, Option.some.injEq, List.toFinset_nil, Finset.filter_empty,
        Finset.notMem_empty, false_implies, implies_true, Finset.card_empty, Nat.add_zero,
        Finset.sum_empty, true_and, LayerScanTally.mk.injEq]
      exact and_congr eq_comm eq_comm
  | cons g rest ih =>
    have hnrest := (List.nodup_cons.mp hn).2
    have hg : g ∉ rest.toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp hn).1
    simp only [List.toFinset_cons]
    cases hbranch : branch g with
    | none =>
      simp [LayerChoices.scan, Finset.filter_insert, hbranch, ih hnrest]
    | some choices =>
      let selected := rest.toFinset.filter fun i => (branch i).isSome
      have hnot : g ∉ selected := fun h => hg (mem_filter.mp h).1
      have hfilter :
          (insert g rest.toFinset).filter (fun i => (branch i).isSome) =
            insert g selected := by simp [selected, Finset.filter_insert, hbranch]
      rw [hfilter]
      simp only [LayerChoices.scan, hbranch, Option.bind_some, card_insert_of_notMem hnot,
        sum_insert hnot, forall_mem_insert]
      cases hr : replayAtLayerGate w g choices with
      | none => simp
      | some weight =>
        simp [ih hnrest, selected, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- A complete, duplicate-free scan returns the exact expected counters precisely
when the supplied transcript passes the layer replay checks. -/
theorem LayerChoices.scan_eq_iff_passes [Fintype G] [DecidableRel C.orChild]
    (w : G → ℕ) (branch : LayerChoices C k) (gates : List {g // C.layer g = k})
    (hn : gates.Nodup) (hall : ∀ g, g ∈ gates) (expected : LayerScanTally) :
    branch.scan w gates ⟨0, 0⟩ = some expected ↔
      branch.Passes w expected.count expected.total := by
  classical
  have hfull : gates.toFinset = univ := eq_univ_of_forall fun g => List.mem_toFinset.mpr (hall g)
  have h := scan_eq_some_iff w branch gates hn ⟨0, 0⟩ expected
  dsimp only at h
  simpa only [hfull, Nat.zero_add, LayerChoices.Passes, eq_comm] using h

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
