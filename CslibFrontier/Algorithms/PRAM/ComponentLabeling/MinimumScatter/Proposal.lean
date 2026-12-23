/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Block
public import CslibFrontier.Computability.PRAM.StageSpec

/-!
# A single proposal for minimum scatter

The two input columns store destinations and candidates. The number of
destinations serves as the sentinel for disabled records.

## Main results

`scatterBelow_eval` accounts for the bounds check and the base-relative store.
`lane_eval` specializes it to a constant bound. A disabled proposal takes
the idle branch and skips the store.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.MinimumScatter

open WordRAM (Fits)

variable {n k M P w : ℕ}

/-- A candidate vertex to be installed at a destination vertex. -/
structure Proposal (n : ℕ) where
  /-- Destination index in the output block. -/
  target : Fin n
  /-- Candidate at that destination. -/
  candidate : Fin n

/-- Address blocks for the proposal records. -/
structure Columns (k M : ℕ) where
  /-- One target index per slot. -/
  target : Block k M
  /-- One candidate index per slot. -/
  candidate : Block k M

/-- The sentinel for a disabled slot exceeds every live target index. -/
@[expose] def targetKey (proposals : Fin k → Option (Proposal n)) (i : Fin k) : ℕ :=
  ((proposals i).map (·.target.val)).getD n

/-- The target sentinel is n. A disabled slot's candidate word is unrestricted. -/
structure Columns.Reads (columns : Columns k M) (memory : Memory M w)
    (proposals : Fin k → Option (Proposal n)) : Prop where
  /-- Each slot holds its destination or the sentinel. -/
  target (i : Fin k) :
    (memory (columns.target.cell i)).val = targetKey proposals i
  /-- A live slot holds its proposed value. -/
  candidate {i : Fin k} {p : Proposal n} (enabled : proposals i = some p) :
    (memory (columns.candidate.cell i)).val = p.candidate.val

/-- The candidates that submitted a proposal to the specified vertex. -/
@[expose] def values (proposals : Fin k → Option (Proposal n)) (v : Fin n) : Set (Fin n) :=
  {c | ∃ i, proposals i = some ⟨v, c⟩}

/-- Submit when the target is below a supplied bound. A constant bound
excludes disabled proposals. The preceding target also excludes ties in
a decreasing sequence, allowing one writer per destination. -/
def scatterBelow (columns : Columns k M) (output : Block n M) (i : Fin k) (bound : Expr) : Lane :=
  let target := Expr.readAt (columns.target.cell i)
  .branch (.less target bound)
    (.store (.bin .add (.literal output.base) target) (.readAt (columns.candidate.cell i)))
    .idle

/-- Submit one enabled proposal at a base-relative address, or idle at the sentinel. -/
def scatterLane (columns : Columns k M) (output : Block n M) (i : Fin k) : Lane :=
  scatterBelow columns output i (.literal n)

/-- The address and word corresponding to one enabled proposal. -/
@[expose] def submission (output : Block n M) (sentinel : Fits w n) (p : Proposal n) : Write M w :=
  ⟨output.cell p.target, ⟨p.candidate.val, sentinel.of_le p.candidate.isLt.le⟩⟩

/-- The bound is evaluated once. Each accepted proposal reads its candidate
and computes the address relative to the output block. -/
theorem scatterBelow_eval (columns : Columns k M) (output : Block n M) (memory : Memory M w)
    (width : M ≤ 2 ^ w) (sentinel : Fits w n) {proposals : Fin k → Option (Proposal n)}
    (reads : columns.Reads memory proposals) (i : Fin k)
    {bound : Expr} {b t r : ℕ} (eval : Evaluates memory bound b t r) (valid : b ≤ n) :
    ∃ result, (scatterBelow columns output i bound).eval memory = some result ∧
      result.value = (if targetKey proposals i < b then proposals i else none).map
        (submission output sentinel) ∧
      result.steps ≤ 2 + t + 1 + 1 + 7 ∧ result.registers ≤ max (max 1 (r + 1)) 2 := by
  have target := Evaluates.readAt memory (columns.target.cell i) (Fin.val_lt_of_le _ width)
  rw [reads.target] at target
  unfold scatterBelow
  refine (target.less eval).branch (t₂ := 7) (r₂ := 2) ?_
  by_cases hit : targetKey proposals i < b
  · rw [ite_eq_left hit, ite_eq_left hit, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    cases h : proposals i with
    | none => exact (hit.not_ge (by simpa [targetKey, h] using valid)).elim
    | some p =>
      have key : targetKey proposals i = p.target.val := by simp [targetKey, h]
      rw [key] at target
      have fits : Fits w (output.cell p.target).val := Fin.val_lt_of_le _ width
      have address := Evaluates.bin (op := .add)
        (Evaluates.literal memory (fits.of_le (output.cell_bounds p.target).1))
        target fits
      have candidate := Evaluates.readAt memory (columns.candidate.cell i)
        (Fin.val_lt_of_le _ width)
      obtain ⟨out, run, ⟨⟨cell, word⟩, wrote, dest, val⟩, time, space⟩ :=
        Evaluates.store address candidate (output.cell p.target).isLt
      refine ⟨_, run, ?_, time, space⟩
      have hc : cell = output.cell p.target := Fin.ext dest
      have hw : word = (submission output sentinel p).word :=
        Subtype.ext (val.trans (reads.candidate h))
      rw [wrote, hc, hw]
      rfl
  · rw [ite_eq_right hit, ite_eq_right hit, ite_eq_left rfl]
    exact ⟨_, Lane.eval_idle memory, rfl, Nat.zero_le _, Nat.zero_le _⟩

/-- A lane computes exactly its optional submission, with uniform resource bounds. -/
theorem lane_eval (columns : Columns k M) (output : Block n M) (memory : Memory M w)
    (width : M ≤ 2 ^ w) (sentinel : Fits w n) {proposals : Fin k → Option (Proposal n)}
    (reads : columns.Reads memory proposals) (i : Fin k) :
    ∃ result, (scatterLane columns output i).eval memory = some result ∧
      result.value = (proposals i).map (submission output sentinel) ∧
      result.steps ≤ 12 ∧ result.registers ≤ 2 := by
  have run := scatterBelow_eval columns output memory width sentinel reads i
    (Evaluates.literal memory sentinel) le_rfl
  have hit : (if targetKey proposals i < n then proposals i else none) = proposals i := by
    cases h : proposals i <;> simp [targetKey, h]
  rw [hit] at run
  exact run

end Cslib.PRAM.ComponentLabeling.MinimumScatter
