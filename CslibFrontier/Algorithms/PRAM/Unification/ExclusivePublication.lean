/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Unification.Publication
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.SortedScatter
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Exclusive publication of constructor anchors

A constructor proposes its own vertex ID at its current class label. Variables
make no proposal. We can therefore reuse the two-column scatter of component
labeling, including its sort. A class with no constructor retains the sentinel.

## Main results

`Publisher.crew` publishes the least original constructor ID for each class.
The three preparation stages and the final scatter add at most 30 steps and
`4 + 26 * n` work to the cost of sorting `n` proposals.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel.Publisher

open PRAM PRAM.ComponentLabeling.MinimumScatter
open WordRAM (Fits)

variable {n s M P w : ℕ} {layout : ChildRequests.Layout n s M}
  {columns : Columns n M} {scratch written : Set (Fin M)}

private def constructors (label : Fin n → Fin n) (tag : Fin n → ℕ)
    (i : Fin n) : Option (Proposal n) :=
  if tag i = 0 then none else some ⟨label i, i⟩

private theorem constructor_values (label : Fin n → Fin n) (tag : Fin n → ℕ) (v : Fin n) :
    values (constructors label tag) v = {i | label i = v ∧ tag i ≠ 0} := by
  ext i
  simp [values, constructors, and_comm]

private def targets (layout : ChildRequests.Layout n s M) (i : Fin n) : Expr :=
  .select (.readAt (layout.tag i)) (.readAt (layout.components.labels.cell i)) (.literal n)

private def prepare (layout : ChildRequests.Layout n s M) (columns : Columns n M) : Program P :=
  (Program.stage (columns.target.write (targets layout))).seq
    ((Program.stage (columns.candidate.write fun i => .literal i.val)).seq
      (.stage (layout.anchors.write fun _ => .literal n)))

private theorem prepare_spec (workers : n ≤ P) (width : M ≤ 2 ^ w) (fits : Fits w n)
    (disjoint : Disjoint (Set.range columns.target.cell) (Set.range columns.candidate.cell))
    (safe : Disjoint columns.cells (Set.range layout.anchors.cell))
    {mem : Memory M w} {label : Fin n → Fin n} {tag : Fin n → ℕ}
    (labels : ∀ i, (mem (layout.components.labels.cell i)).val = (label i).val)
    (tags : ∀ i, (mem (layout.tag i)).val = tag i) :
    (prepare layout columns : Program P).FramedSpec .crew mem
      (columns.cells ∪ Set.range layout.anchors.cell) ⟨16, 3 + 13 * n, M + n * 2⟩
      (fun m => columns.Reads m (constructors label tag) ∧
        ∀ c, (m (layout.anchors.cell c)).val = n) := by
  have eval (i : Fin n) : Evaluates mem (targets layout i)
      (targetKey (constructors label tag) i) 5 1 := by
    have test := Evaluates.readAt mem (layout.tag i) (Fin.val_lt_of_le _ width)
    rw [tags] at test
    apply Evaluates.select (t₂ := 2) (r₂ := 1) test
    by_cases zero : tag i = 0
    · simpa [targetKey, constructors, zero] using
        (Evaluates.literal mem fits).mono (show 1 ≤ 2 by decide) le_rfl
    · simpa [targetKey, constructors, zero, labels] using
        Evaluates.readAt mem (layout.components.labels.cell i) (Fin.val_lt_of_le _ width)
  obtain ⟨t, rt, ft, ct, dest⟩ := columns.target.write_spec workers
    (fun _ => Fin.val_lt_of_le _ width) eval .crew
  obtain ⟨c, rc, fc, cc, ids⟩ := columns.candidate.write_spec workers
    (fun _ => Fin.val_lt_of_le _ width)
    (fun i => Evaluates.literal t.memory (fits.of_le i.isLt.le)) .crew
  obtain ⟨a, ra, fa, ca, empty⟩ := layout.anchors.write_spec workers
    (fun _ => Fin.val_lt_of_le _ width) (fun _ => Evaluates.literal c.memory fits) .crew
  refine ⟨_, Program.run_seq rt (Program.run_seq rc ra), (ft.union fc).union fa,
    (Usage.thenDo_mono ct (Usage.thenDo_mono cc ca)).trans ?_, ⟨?_, ?_⟩, empty⟩
  · simp only [Usage.le_iff, Usage.thenDo]
    omega
  · intro i
    rw [fa.eqOn safe.symm (.inl ⟨i, rfl⟩), fc.eqOn disjoint.symm ⟨i, rfl⟩, dest]
  · intro i p enabled
    rw [fa.eqOn safe.symm (.inr ⟨i, rfl⟩), ids]
    unfold constructors at enabled
    split at enabled
    · contradiction
    · cases enabled
      rfl

private theorem published_of_scattered {label : Fin n → Fin n} {tag : Fin n → ℕ}
    {before after : Memory M w} (init : ∀ v, (before (layout.anchors.cell v)).val = n)
    (result : Scattered layout.anchors (constructors label tag) before after) :
    ClashFlags.Inputs.Published ⟨label, tag, fun v => (after (layout.anchors.cell v)).val⟩ := by
  constructor
  · intro v absent
    have none : ¬ (values (constructors label tag) v).Nonempty := by
      rw [constructor_values]
      exact fun ⟨i, hit, nz⟩ => nz (absent i hit)
    change (after (layout.anchors.cell v)).val = n
    rw [result.untouched v none, init]
  · intro v present
    have least := result.minimum v
    rw [constructor_values] at least
    exact least present

/-- Construct a publisher from any verified proposal sorter. Only the proposal
columns and sorter scratch must avoid the anchors. The larger workspace shared
with labeling may overlap them. -/
def crew (workers : n ≤ P) (sorter : Sorter columns scratch n P w)
    (disjoint : Disjoint (Set.range columns.target.cell) (Set.range columns.candidate.cell))
    (inside : columns.cells ∪ scratch ⊆ written)
    (safe : Disjoint (columns.cells ∪ scratch) (Set.range layout.anchors.cell)) :
    Publisher layout written .crew P w where
  code := (prepare layout columns).seq (sorter.scatter layout.anchors)
  limit := ⟨30 + sorter.limit.time, 4 + 26 * n + sorter.limit.work,
    max (M + 2 * n) sorter.limit.liveWords⟩
  correct := by
    intro mem label tag width labels tags
    have fits : Fits w n := by
      have space := layout.capacity
      have pos := Nat.two_pow_pos w
      unfold Fits
      omega
    have subset := Set.Subset.trans Set.subset_union_left inside
    have prep := prepare_spec workers width fits disjoint
      (safe.mono_left Set.subset_union_left) labels tags
    have run := prep.seq (post := fun m => ClashFlags.Inputs.Published
      ⟨label, tag, fun v => (m (layout.anchors.cell v)).val⟩) fun {_} h => by
      refine (sorter.scatter_spec layout.anchors workers width fits h.1).map ?_
      rintro after ⟨mid, _, frame, result⟩
      refine published_of_scattered ?_ result
      intro v
      rw [frame.eqOn safe ⟨v, rfl⟩, h.2]
    refine run.mono ?_ ?_ (fun {_} h => h)
    · exact Set.union_subset (Set.union_subset (subset.trans Set.subset_union_right)
        Set.subset_union_left) (Set.union_subset (inside.trans Set.subset_union_right)
        Set.subset_union_left)
    · simp only [Usage.le_iff, Usage.thenDo, crewLimit, max_le_iff]
      omega

/-- Constructor publication adds three initialization barriers and one scatter. -/
theorem crew_limit (workers : n ≤ P) (sorter : Sorter columns scratch n P w)
    (disjoint : Disjoint (Set.range columns.target.cell) (Set.range columns.candidate.cell))
    (inside : columns.cells ∪ scratch ⊆ written)
    (safe : Disjoint (columns.cells ∪ scratch) (Set.range layout.anchors.cell)) :
    (crew workers sorter disjoint inside safe).limit =
      ⟨30 + sorter.limit.time, 4 + 26 * n + sorter.limit.work,
        max (M + 2 * n) sorter.limit.liveWords⟩ := by
  simp only [crew]

end Cslib.TermRewriting.RankedTermGraph.Parallel.Publisher
