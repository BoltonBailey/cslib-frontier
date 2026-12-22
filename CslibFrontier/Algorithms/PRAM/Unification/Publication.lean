/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.ClashFlags
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# Publishing constructor anchors

For each current class we need the ID of one of its constructors, if any.
Minimum arbitration makes the choice deterministic. The first stage writes
the sentinel to every anchor. In the second stage each constructor reads
its current label and submits its own vertex ID at that label. A class of
variables receives no writes in the second stage and retains the sentinel.

## Main results

`Publisher.minCrcw` certifies both stages on the original vertex columns.
For `n` vertices the bound is 14 steps, `2 + 12 * n` work and `M + 2 * n` live
words including the shared memory.
-/

public section

namespace Cslib.PRAM.ClashFlags.Inputs

/-- The anchor word is the least original constructor ID of the class, or
the sentinel `n` if the class contains no constructor. -/
structure Published {n : ℕ} (input : Inputs n) : Prop where
  /-- This includes labels with no vertices at all. -/
  empty (c : Fin n) : (∀ i, input.label i = c → input.tag i = 0) → input.anchor c = n
  /-- The selected vertex belongs to the class and has the least constructor ID. -/
  minimum {c : Fin n} : (∃ i, input.label i = c ∧ input.tag i ≠ 0) →
    ∃ i : Fin n, input.anchor c = i.val ∧ IsLeast {j | input.label j = c ∧ input.tag j ≠ 0} i

end Cslib.PRAM.ClashFlags.Inputs

namespace Cslib.TermRewriting.RankedTermGraph.Parallel

open PRAM
open WordRAM (Fits)

variable {n s P M w : ℕ}

/-- A publication program on the packed graph. The program accounts for
initialization and for any reordering in the supplied scratch space. -/
structure Publisher (layout : ChildRequests.Layout n s M) (scratch : Set (Fin M))
    (rule : WriteRule) (P w : ℕ) where
  /-- Compute the anchors from the original labels and tags. -/
  code : Program P
  /-- Execution cost of the complete program. -/
  limit : Usage
  /-- Only the anchor block and scratch space may change. -/
  correct {mem : Memory M w} {label : Fin n → Fin n} {tag : Fin n → ℕ} :
    M ≤ 2 ^ w → (∀ i, (mem (layout.components.labels.cell i)).val = (label i).val) →
    (∀ i, (mem (layout.tag i)).val = tag i) →
    code.FramedSpec rule mem (Set.range layout.anchors.cell ∪ scratch) limit
      (fun m => ClashFlags.Inputs.Published
        ⟨label, tag, fun c => (m (layout.anchors.cell c)).val⟩)

namespace Publisher

variable {layout : ChildRequests.Layout n s M} {scratch : Set (Fin M)}
  {label : Fin n → Fin n} {tag : Fin n → ℕ} {mem : Memory M w}

private def submit (layout : ChildRequests.Layout n s M) (i : Fin n) : Lane :=
  let label := Expr.readAt (layout.components.labels.cell i)
  .branch (.readAt (layout.tag i))
    (.store (.bin .add (.literal layout.base) label) (.literal i.val)) .idle

private def payload (layout : ChildRequests.Layout n s M) (label : Fin n → Fin n)
    (fits : Fits w n) (i : Fin n) : Write M w :=
  ⟨layout.anchors.cell (label i), ⟨i.val, fits.of_le i.isLt.le⟩⟩

private theorem submit_eval (width : M ≤ 2 ^ w) (fits : Fits w n)
    (labels : ∀ i, (mem (layout.components.labels.cell i)).val = (label i).val)
    (tags : ∀ i, (mem (layout.tag i)).val = tag i) (i : Fin n) :
    ∃ out, (submit layout i).eval mem = some out ∧
      out.value = (if tag i = 0 then none else some (payload layout label fits i)) ∧
      out.steps ≤ 9 ∧ out.registers ≤ 2 := by
  have head := Evaluates.readAt mem (layout.tag i) (Fin.val_lt_of_le _ width)
  rw [tags] at head
  unfold submit
  refine head.branch (t₂ := 6) (r₂ := 2) ?_
  by_cases zero : tag i = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
    exact ⟨_, Lane.eval_idle mem, rfl, Nat.zero_le _, Nat.zero_le _⟩
  rw [ite_eq_right zero, ite_eq_right zero]
  have target := Evaluates.readAt mem (layout.components.labels.cell i) (Fin.val_lt_of_le _ width)
  rw [labels] at target
  have addr : Fits w (layout.anchors.cell (label i)).val := Fin.val_lt_of_le _ width
  have address := Evaluates.bin (op := .add)
    (Evaluates.literal mem (addr.of_le (layout.anchors.cell_bounds (label i)).1)) target addr
  obtain ⟨out, run, ⟨⟨cell, word⟩, wrote, dest, val⟩, time, space⟩ :=
    address.store (.literal mem (fits.of_le i.isLt.le)) (layout.anchors.cell (label i)).isLt
  have hc : cell = (payload layout label fits i).address := Fin.ext dest
  have hw : word = (payload layout label fits i).word := Subtype.ext val
  exact ⟨out, run, by rw [wrote, hc, hw], time, space⟩

private theorem submit_spec (workers : n ≤ P) (width : M ≤ 2 ^ w) (fits : Fits w n)
    (labels : ∀ i, (mem (layout.components.labels.cell i)).val = (label i).val)
    (tags : ∀ i, (mem (layout.tag i)).val = tag i)
    (init : ∀ c, (mem (layout.anchors.cell c)).val = n) :
    (Program.stage (Stage.prefix P (submit layout))).FramedSpec .minCrcw mem
      (Set.range layout.anchors.cell) ⟨10, 1 + n * 9, M + n * 2⟩
      (fun m => ClashFlags.Inputs.Published
        ⟨label, tag, fun c => (m (layout.anchors.cell c)).val⟩) := by
  classical
  choose out run value time space using submit_eval width fits labels tags
  have sent {i : Fin n} {wr : Write M w} :
      (out i).value = some wr ↔ tag i ≠ 0 ∧ wr = payload layout label fits i := by
    rw [value]
    by_cases h : tag i = 0 <;> simp [h, eq_comm]
  refine Stage.prefix_framedSpec workers out run (by simp) ?_ time space ?_
  · intro i wr hw
    obtain ⟨_, rfl⟩ := sent.mp hw
    exact ⟨label i, rfl⟩
  · intro after commit
    have least {i : Fin n} (hi : tag i ≠ 0) := commit.minimum (sent.mpr ⟨hi, rfl⟩)
    constructor
    · intro c empty
      change (after (layout.anchors.cell c)).val = n
      rw [commit.untouched, init]
      intro i wr hw he
      obtain ⟨hi, rfl⟩ := sent.mp hw
      exact hi (empty i (layout.anchors.cell_injective he))
    · rintro c ⟨i, rfl, hi⟩
      obtain ⟨⟨j, _, hw, same, installed⟩, _⟩ := least hi
      obtain ⟨hj, rfl⟩ := sent.mp hw
      have wrote : (after (layout.anchors.cell (label i))).val = j.val :=
        congrArg Subtype.val installed
      refine ⟨j, wrote, ⟨layout.anchors.cell_injective same, hj⟩, ?_⟩
      rintro k ⟨hk, ht⟩
      change label k = label i at hk
      change j.val ≤ k.val
      rw [← wrote, ← hk]
      exact (least ht).2

/-- Direct publication uses one lane per vertex, with all extra processors idle. -/
def minCrcw (workers : n ≤ P) : Publisher layout scratch .minCrcw P w where
  code := (Program.stage (layout.anchors.write fun _ => .literal n)).seq
    (.stage (Stage.prefix P (submit layout)))
  limit := ⟨14, 2 + 12 * n, M + 2 * n⟩
  correct := by
    intro mem label tag width labels tags
    have fit : Fits w n := by
      have := layout.capacity
      have := Nat.two_pow_pos w
      unfold Fits
      omega
    have init := layout.anchors.write_spec workers (fun _ => Fin.val_lt_of_le _ width)
      (fun _ => Evaluates.literal mem fit) .minCrcw
    refine (init.withFrame.seqWithin (right := Set.range layout.anchors.cell)
      (lq := ⟨10, 1 + n * 9, M + n * 2⟩) Set.Subset.rfl ?_).mono
      Set.subset_union_left ?_ (fun {_} h => h)
    · rintro m ⟨frame, sentinels⟩
      refine submit_spec workers width fit ?_ ?_ sentinels
      · intro i
        rw [frame (x := layout.components.labels.cell i), labels]
        simp only [Set.mem_compl_iff, Block.mem_range_cell, ChildRequests.Layout.anchors,
          ChildRequests.Layout.components, Block.cell]
        omega
      · intro i
        rw [frame (x := layout.tag i), tags]
        simp only [Set.mem_compl_iff, Block.mem_range_cell, ChildRequests.Layout.anchors,
          ChildRequests.Layout.tag]
        omega
    · simp only [Usage.le_iff, Usage.thenDo]
      omega

/-- Initialization and simultaneous publication together take at most 14 steps. -/
theorem minCrcw_limit (workers : n ≤ P) :
    (minCrcw (layout := layout) (scratch := scratch) (w := w) workers).limit =
      ⟨14, 2 + 12 * n, M + 2 * n⟩ := by
  simp only [minCrcw]

end Publisher

end Cslib.TermRewriting.RankedTermGraph.Parallel
