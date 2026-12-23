/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.MinimumScatter
public import Mathlib.Order.Monotone.Defs
import CslibFrontier.Foundations.Data.Fin.SortedRuns

/-!
# Exclusive scatter after sorting by target and candidate

## Main results

* `crew_spec` computes minima at the destinations that receive proposals.
  The other destinations keep their initial words. The stage takes at most
  14 steps and linear work on `k` lanes, as recorded in `crewLimit`.
* `Backend.crew` adds sorting and specializes to the case where every
  destination has a proposal.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.MinimumScatter

open WordRAM (Fits)

variable {n k M P w : ℕ}

open Cslib.ForMathlib.Fin

/-- The target order makes a strict decrease certify both a live proposal
and a run head. Among proposals for one target the least candidate comes first. -/
structure Sorted (proposals : Fin k → Option (Proposal n)) : Prop where
  /-- Target keys decrease weakly, with disabled proposals first. -/
  targets : Antitone (targetKey proposals)
  /-- Candidates increase weakly within a target run. -/
  candidates {i j : Fin k} {p q : Proposal n} :
    i ≤ j → proposals i = some p → proposals j = some q → p.target = q.target →
      p.candidate ≤ q.candidate

private def headProposal (proposals : Fin k → Option (Proposal n)) (i : Fin k) :
    Option (Proposal n) :=
  if SortedRuns.IsHead (targetKey proposals) i then proposals i else none

private def crewLane (columns : Columns k M) (output : Block n M) (i : Fin k) : Lane :=
  if i.val = 0 then scatterLane columns output i else
    scatterBelow columns output i (.readAt (columns.target.cell (Order.pred i)))

/-- The first slot of each target run publishes its candidate. -/
def crew (columns : Columns k M) (output : Block n M) : Program P :=
  .stage (Stage.prefix P (crewLane columns output))

/-- The bound for run-head detection followed by exclusive scatter. -/
@[expose] def crewLimit (k M : ℕ) : Usage := ⟨14, 1 + k * 13, M + k * 2⟩

private theorem crewLane_eval (columns : Columns k M) (output : Block n M)
    (memory : Memory M w) (width : M ≤ 2 ^ w) (sentinel : Fits w n)
    {proposals : Fin k → Option (Proposal n)} (reads : columns.Reads memory proposals)
    (sorted : Sorted proposals) (i : Fin k) :
    ∃ result, (crewLane columns output i).eval memory = some result ∧
    result.value = (headProposal proposals i).map (submission output sentinel) ∧
    result.steps ≤ 13 ∧ result.registers ≤ 2 := by
  unfold crewLane headProposal
  by_cases zero : i.val = 0
  · have head : SortedRuns.IsHead (targetKey proposals) i := .inl zero
    rw [ite_eq_left zero, ite_eq_left head]
    obtain ⟨out, run, wrote, time, space⟩ := lane_eval columns output memory width sentinel reads i
    exact ⟨_, run, wrote, time.trans (by decide), space⟩
  rw [ite_eq_right zero]
  have prev := Evaluates.readAt memory (columns.target.cell (Order.pred i))
    (Fin.val_lt_of_le _ width)
  rw [reads.target] at prev
  have bound : targetKey proposals (Order.pred i) ≤ n := by
    cases h : proposals (Order.pred i) <;> simp [targetKey, h, Nat.le_of_lt]
  have hit : SortedRuns.IsHead (targetKey proposals) i ↔
      targetKey proposals i < targetKey proposals (Order.pred i) := by
    rw [SortedRuns.IsHead, or_iff_right zero]
    exact ⟨fun h => lt_of_le_of_ne (sorted.targets (Order.pred_le i)) (Ne.symm h),
      fun h => h.ne'⟩
  simp only [hit]
  exact scatterBelow_eval columns output memory width sentinel reads i prev bound

/-- Unification can leave a class without a constructor, whereas every vertex
receives a proposal in the connectivity algorithm. -/
structure Scattered (output : Block n M) (proposals : Fin k → Option (Proposal n))
    (before after : Memory M w) : Prop where
  /-- No proposal for this destination, so the original word survives. -/
  untouched (v : Fin n) : ¬ (values proposals v).Nonempty →
    after (output.cell v) = before (output.cell v)
  /-- Otherwise the least proposed candidate wins, including ties. -/
  minimum (v : Fin n) : (values proposals v).Nonempty → ∃ c : Fin n,
    (after (output.cell v)).val = c.val ∧ IsLeast (values proposals v) c

/-- Sorted run heads implement sparse minimum scatter with exclusive writes. -/
theorem crew_spec (columns : Columns k M) (output : Block n M) (memory : Memory M w)
    (width : M ≤ 2 ^ w) (sentinel : Fits w n) (workers : k ≤ P)
    {proposals : Fin k → Option (Proposal n)} (reads : columns.Reads memory proposals)
    (sorted : Sorted proposals) :
    (crew columns output : Program P).FramedSpec .crew memory (Set.range output.cell)
      (crewLimit k M) (Scattered output proposals memory) := by
  classical
  choose row run writes time space using
    crewLane_eval columns output memory width sentinel reads sorted
  have key {i : Fin k} {p : Proposal n} (h : proposals i = some p) :
      targetKey proposals i = p.target.val := by simp [targetKey, h]
  have active {i : Fin k} {write : Write M w} (h : (row i).value = some write) :
      SortedRuns.IsHead (targetKey proposals) i ∧
        ∃ p, proposals i = some p ∧ submission output sentinel p = write := by
    rw [writes, headProposal] at h
    split at h
    next head => exact ⟨head, Option.mem_map.mp h⟩
    next => cases h
  have exclusive : Stage.Exclusive row := by
    intro i j a b hi hj eq
    obtain ⟨left, p, hp, rfl⟩ := active hi
    obtain ⟨right, q, hq, rfl⟩ := active hj
    exact SortedRuns.head_unique sorted.targets.dual_right left right
      ((key hp).trans ((congrArg Fin.val (output.cell_injective eq)).trans (key hq).symm))
  refine Stage.prefix_framedSpec workers row run (fun _ => exclusive) ?_ time space ?_
  · intro i write hw
    obtain ⟨_, p, _, rfl⟩ := active hw
    exact ⟨p.target, rfl⟩
  · intro after commits
    refine ⟨?_, ?_⟩
    · intro v absent
      apply commits.untouched
      intro i wr sent eq
      obtain ⟨_, p, hp, rfl⟩ := active sent
      have target : p.target = v := output.cell_injective eq
      subst v
      exact absent ⟨p.candidate, i, hp⟩
    rintro v ⟨_, i, hi⟩
    obtain ⟨j, _, head, same⟩ := SortedRuns.exists_head (targetKey proposals) i
    have dest : targetKey proposals j = v.val := same.trans (key hi)
    obtain ⟨c, hc⟩ : ∃ c, proposals j = some ⟨v, c⟩ := by
      cases h : proposals j with
      | none => exact (v.isLt.ne (by simpa [targetKey, h] using dest.symm)).elim
      | some q =>
        have hit : q.target = v := Fin.ext ((key h).symm.trans dest)
        exact ⟨q.candidate, by rw [← hit]⟩
    have submitted : (row j).value = some (submission output sentinel ⟨v, c⟩) := by
      rw [writes, headProposal, ite_eq_left head, hc, Option.map_some]
    refine ⟨c, congrArg Subtype.val (commits.written exclusive submitted), ⟨j, hc⟩, ?_⟩
    rintro other ⟨slot, hs⟩
    obtain ⟨h, le, first, eq⟩ := SortedRuns.exists_head (targetKey proposals) slot
    have unique := SortedRuns.head_unique sorted.targets.dual_right head first
      (dest.trans (eq.trans (key hs)).symm)
    exact sorted.candidates (unique.symm ▸ le) hc hs rfl

/-- Reordering the records preserves every destination's candidate set. -/
private theorem values_comp (proposals : Fin k → Option (Proposal n)) (p : Equiv.Perm (Fin k))
    (v : Fin n) : values (proposals ∘ p) v = values proposals v := by
  ext c
  exact p.exists_congr_right (q := fun i => proposals i = some ⟨v, c⟩)

/-- All cells occupied by the two proposal columns. -/
@[expose] def Columns.cells (columns : Columns k M) : Set (Fin M) :=
  Set.range columns.target.cell ∪ Set.range columns.candidate.cell

/-- A certified sorter for the two proposal columns, ordered by target then by
candidate. Disabled slots are sent to the front. -/
structure Sorter (columns : Columns k M) (scratch : Set (Fin M)) (n P w : ℕ) where
  /-- The program permutes both columns from the same input. -/
  code : Program P
  /-- Bounds for that code. -/
  limit : Usage
  /-- Sorting permutes the semantic proposals and yields the run-head ordering. -/
  correct {memory : Memory M w} {proposals : Fin k → Option (Proposal n)} :
    M ≤ 2 ^ w → columns.Reads memory proposals →
    code.FramedSpec .crew memory
      (columns.cells ∪ scratch) limit
      (fun after => ∃ p : Equiv.Perm (Fin k),
        columns.Reads after (proposals ∘ p) ∧ Sorted (proposals ∘ p))

/-- Sort the proposals, then let one processor per enabled run write. -/
def Sorter.scatter {columns : Columns k M} {scratch : Set (Fin M)}
    (sorter : Sorter columns scratch n P w) (output : Block n M) : Program P :=
  sorter.code.seq (MinimumScatter.crew columns output)

/-- The sort can overlap the output. An uncovered destination keeps its word
from the snapshot just after sorting. -/
theorem Sorter.scatter_spec {columns : Columns k M} {scratch : Set (Fin M)}
    (sorter : Sorter columns scratch n P w) (output : Block n M) (workers : k ≤ P)
    {memory : Memory M w} (width : M ≤ 2 ^ w) (sentinel : Fits w n)
    {proposals : Fin k → Option (Proposal n)} (reads : columns.Reads memory proposals) :
    let writes := columns.cells ∪ scratch
    (sorter.scatter output).FramedSpec .crew memory (writes ∪ Set.range output.cell)
      (sorter.limit.thenDo (crewLimit k M)) (fun after =>
        ∃ mid, sorter.code.run .crew memory = some mid ∧ Modifies writes memory mid.memory ∧
          Scattered output proposals mid.memory after) := by
  obtain ⟨mid, sort, frame, cost, p, sortedReads, order⟩ := sorter.correct width reads
  obtain ⟨out, run, kept, charged, result⟩ :=
    crew_spec columns output mid.memory width sentinel workers sortedReads order
  refine ⟨_, Program.run_seq sort run, frame.union kept, Usage.thenDo_mono cost charged,
    mid, sort, frame, ?_⟩
  refine ⟨fun v => ?_, fun v => ?_⟩
  · simpa only [values_comp] using result.untouched v
  · simpa only [values_comp] using result.minimum v

/-- A checked CREW sorter followed by exclusive run-head scatter. -/
def Backend.crew {columns : Columns k M} (output : Block n M)
    {scratch written : Set (Fin M)}
    (sorter : Sorter columns scratch n P w) (workers : k ≤ P)
    (included : columns.cells ∪ scratch ∪ Set.range output.cell ⊆ written) :
    Backend columns output written .crew P w where
  code := sorter.scatter output
  limit := sorter.limit.thenDo (crewLimit k M)
  correct width sentinel reads covered := by
    refine (sorter.scatter_spec output workers width sentinel reads).mono included le_rfl ?_
    rintro _ ⟨_, _, _, result⟩
    exact ⟨fun v => result.minimum v (covered v)⟩

/-- An exclusive scatter charges the sorting pass and the run heads. -/
theorem Backend.crew_limit {columns : Columns k M} (output : Block n M)
    {scratch written : Set (Fin M)}
    (sorter : Sorter columns scratch n P w) (workers : k ≤ P)
    (included : columns.cells ∪ scratch ∪ Set.range output.cell ⊆ written) :
    (Backend.crew output sorter workers included).limit = sorter.limit.thenDo (crewLimit k M) := by
  simp only [Backend.crew]

end Cslib.PRAM.ComponentLabeling.MinimumScatter
