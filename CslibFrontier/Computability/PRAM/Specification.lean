/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.SharedMemory
public import Mathlib.Data.Set.Function

/-!
# Framed specifications of synchronous programs

## Main results

* `Program.FramedSpec.seq` adds time and work, reuses live storage and combines write sets.
* `Program.FramedSpec.seqWithin` keeps a single frame when the first write set
  lies inside the second.
* `Program.FramedSpec.mono` weakens the final assertion, write set or resource bound.

The frame compares the initial and final snapshots. A program may temporarily
overwrite a cell outside the frame provided it restores the original value.
-/

public section

namespace Cslib.PRAM

/-- Outside the given set, the final and initial snapshots agree. -/
@[expose] def Modifies {M w : ℕ} (written : Set (Fin M)) (before after : Memory M w) : Prop :=
  Set.EqOn after before writtenᶜ

namespace Modifies

variable {M w : ℕ} {left right : Set (Fin M)} {before mid after : Memory M w}

/-- A snapshot agrees with itself outside every write set. -/
theorem refl (mem : Memory M w) (written : Set (Fin M)) : Modifies written mem mem :=
  Set.eqOn_refl _ _

/-- A larger write set weakens the frame. -/
theorem mono (h : Modifies left before after) (included : left ⊆ right) :
    Modifies right before after :=
  Set.EqOn.mono (Set.compl_subset_compl.mpr included) h

/-- A frame with an unchanged write set composes across successive snapshots. -/
theorem trans (h : Modifies left before mid) (h' : Modifies left mid after) :
    Modifies left before after :=
  Set.EqOn.trans h' h

/-- Frames with distinct write sets compose by union. -/
theorem union (h : Modifies left before mid) (h' : Modifies right mid after) :
    Modifies (left ∪ right) before after :=
  (h.mono Set.subset_union_left).trans (h'.mono Set.subset_union_right)

/-- Agreement on every block disjoint from the permitted writes. -/
theorem eqOn (h : Modifies left before after) (safe : Disjoint left right) :
    Set.EqOn after before right :=
  fun _ ha => h (fun hl => Set.disjoint_left.mp safe hl ha)

end Modifies

/-- Executing a program meets a resource bound and a postcondition and
leaves the final values outside the given set equal to their initial values. -/
@[expose] def Program.FramedSpec {P M w : ℕ} (rule : WriteRule) (program : Program P)
    (before : Memory M w) (written : Set (Fin M)) (limit : Usage)
    (post : Memory M w → Prop) : Prop :=
  ∃ out, program.run rule before = some out ∧ Modifies written before out.memory ∧
    out.usage ≤ limit ∧ post out.memory

namespace Program.FramedSpec

variable {P M w : ℕ} {rule : WriteRule} {p q : Program P} {before : Memory M w}
  {left right : Set (Fin M)} {lp lq : Usage} {mid post : Memory M w → Prop}

/-- A larger write set or cost bound and any implied assertion are valid. -/
theorem mono (h : p.FramedSpec rule before left lp mid) (frame : left ⊆ right)
    (cost : lp ≤ lq) (hp : ∀ ⦃mem⦄, mid mem → post mem) :
    p.FramedSpec rule before right lq post := by
  obtain ⟨out, run, modifies, bounded, hmid⟩ := h
  exact ⟨out, run, modifies.mono frame, le_trans bounded cost, hp hmid⟩

/-- An implied assertion holds with the original frame and cost bound. -/
theorem map (h : p.FramedSpec rule before left lp mid)
    (hp : ∀ ⦃mem⦄, mid mem → post mem) : p.FramedSpec rule before left lp post :=
  h.mono Set.Subset.rfl le_rfl hp

/-- The frame also holds as part of the postcondition, for use in later stages. -/
theorem withFrame (h : p.FramedSpec rule before left lp mid) :
    p.FramedSpec rule before left lp (fun mem => Modifies left before mem ∧ mid mem) := by
  obtain ⟨out, run, frame, cost, done⟩ := h
  exact ⟨out, run, frame, cost, frame, done⟩

/-- The second program starts in the final snapshot of the first. Their write sets
combine by union, their times and work add, and their live storage is reused. -/
theorem seq (h : p.FramedSpec rule before left lp mid)
    (h' : ∀ ⦃memory⦄, mid memory → q.FramedSpec rule memory right lq post) :
    (p.seq q).FramedSpec rule before (left ∪ right) (lp.thenDo lq) post := by
  obtain ⟨m, hm, fm, cm, middle⟩ := h
  obtain ⟨out, ho, fo, co, done⟩ := h' middle
  exact ⟨_, Program.run_seq hm ho, fm.union fo, Usage.thenDo_mono cm co, done⟩

/-- A first stage confined to the second program’s frame preserves the combined frame. -/
theorem seqWithin (h : p.FramedSpec rule before left lp mid) (sub : left ⊆ right)
    (step : ∀ ⦃memory⦄, mid memory → q.FramedSpec rule memory right lq post) :
    (p.seq q).FramedSpec rule before right (lp.thenDo lq) post :=
  (h.seq step).mono (Set.union_subset sub Set.Subset.rfl)
    le_rfl (fun {_} done => done)

end Program.FramedSpec

end Cslib.PRAM
