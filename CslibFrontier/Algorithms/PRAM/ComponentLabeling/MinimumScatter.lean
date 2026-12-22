/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.MinimumScatter.Proposal
public import Mathlib.Order.Bounds.Defs
import CslibFrontier.Computability.PRAM.StageSpec

/-!
# Minimum scatter of indexed proposals

Every destination must have a proposal. In the hook step, a default proposal
per vertex supplies this coverage even for isolated vertices.

## Main results

`crcw_spec` gives the minimum at every destination in at most 13 steps.
For `k` proposals the stage uses `O(k + 1)` work and `O(k)` local words.
The exact bound is `limit`.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.MinimumScatter

open WordRAM (Fits)

variable {n k M P w : ℕ}

/-- The output stores the least candidate at each covered destination. -/
structure ReadsMinima (output : Block n M) (proposals : Fin k → Option (Proposal n))
    (memory : Memory M w) : Prop where
  /-- Each output word is a candidate and is least among the proposals to its cell. -/
  minimum (v : Fin n) : ∃ candidate : Fin n,
    (memory (output.cell v)).val = candidate.val ∧ IsLeast (values proposals v) candidate

/-- One processor per proposal submits to the computed target under minimum arbitration. -/
def crcw (columns : Columns k M) (output : Block n M) : Program P :=
  .stage (Stage.prefix P (scatterLane columns output))

/-- The bound for the scatter stage, including its barrier. -/
@[expose] def limit (k M : ℕ) : Usage := ⟨13, 1 + k * 12, M + k * 2⟩

/-- A minimum-combining scatter has one barrier and a constant instruction count
per active lane. The sentinel must fit even if every slot is enabled.
Every destination must have a proposal. -/
theorem crcw_spec (columns : Columns k M) (output : Block n M) (memory : Memory M w)
    (width : M ≤ 2 ^ w) (sentinel : Fits w n) (workers : k ≤ P)
    {proposals : Fin k → Option (Proposal n)} (reads : columns.Reads memory proposals)
    (covered : ∀ v, ∃ c, c ∈ values proposals v) :
    (crcw columns output : Program P).FramedSpec .minCrcw memory (Set.range output.cell)
      (limit k M) (ReadsMinima output proposals) := by
  classical
  choose row run writes time space using
    lane_eval columns output memory width sentinel reads
  have active {i : Fin k} {write : Write M w} (h : (row i).value = some write) :
      ∃ p, proposals i = some p ∧ submission output sentinel p = write := by
    rw [writes] at h
    exact Option.mem_map.mp h
  have submitted {i : Fin k} {p : Proposal n} (h : proposals i = some p) :
      (row i).value = some (submission output sentinel p) := by
    rw [writes, h, Option.map_some]
  refine Stage.prefix_framedSpec workers row run (by simp) ?_ time space ?_
  · intro i write hw
    obtain ⟨p, _, rfl⟩ := active hw
    exact ⟨p.target, rfl⟩
  · intro after commits
    constructor
    intro v
    obtain ⟨_, i, hi⟩ := covered v
    obtain ⟨⟨j, _, hj, same, installed⟩, _⟩ := commits.minimum (submitted hi)
    obtain ⟨⟨target, c⟩, hp, rfl⟩ := active hj
    have eq : target = v := output.cell_injective same
    subst target
    have wrote : (after (output.cell v)).val = c.val := congrArg Subtype.val installed
    refine ⟨c, wrote, ⟨j, hp⟩, ?_⟩
    rintro other ⟨slot, hs⟩
    exact Fin.le_def.mpr (wrote ▸ (commits.minimum (submitted hs)).2)

/-- A minimum-scatter implementation. Outside `written` the final memory
agrees with the initial snapshot. -/
structure Backend (columns : Columns k M) (output : Block n M) (written : Set (Fin M))
    (rule : WriteRule) (P w : ℕ) where
  /-- Scatter program. -/
  code : Program P
  /-- The cost bound includes any proposal reordering. -/
  limit : Usage
  /-- A covered proposal array gives the same minima under either rule. -/
  correct {memory : Memory M w} {proposals : Fin k → Option (Proposal n)} :
    M ≤ 2 ^ w → Fits w n → columns.Reads memory proposals →
    (∀ v, ∃ c, c ∈ values proposals v) →
    code.FramedSpec rule memory written limit (ReadsMinima output proposals)

/-- Direct use of minimum arbitration without rearranging the proposal array. -/
def Backend.crcw (columns : Columns k M) (output : Block n M) {written : Set (Fin M)}
    (workers : k ≤ P) (included : Set.range output.cell ⊆ written) :
    Backend columns output written .minCrcw P w where
  code := MinimumScatter.crcw columns output
  limit := MinimumScatter.limit k M
  correct width sentinel reads covered := by
    have spec := crcw_spec columns output _ width sentinel workers reads covered
    exact spec.mono included le_rfl (fun {_} h => h)

/-- The direct backend charges just the single scatter stage. -/
theorem Backend.crcw_limit (columns : Columns k M) (output : Block n M)
    {written : Set (Fin M)} (workers : k ≤ P) (included : Set.range output.cell ⊆ written) :
    (Backend.crcw (w := w) columns output workers included).limit = MinimumScatter.limit k M := by
  simp only [Backend.crcw]

end Cslib.PRAM.ComponentLabeling.MinimumScatter
