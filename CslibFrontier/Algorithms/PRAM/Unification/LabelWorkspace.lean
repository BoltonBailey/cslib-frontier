/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Unification.RoundMachine
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.LiuTarjanProgram

/-!
# A labeling workspace for Huet rounds

The labeler takes a snapshot of the current partition, emits proposals, and
may use extra space to combine them. Its temporary storage follows the control
words. The same placement works with either direct minimum or exclusive writes.

## Main results

`RoundLayout.labelWorkspace` constructs the workspace. `RoundLayout.labelWorkspace_safe`
separates its scratch space from all persistent round data.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel.RoundLayout

open PRAM PRAM.ComponentLabeling.LiuTarjan

variable {n s M extra : ℕ}

/-- Parent labels precede every edge column in a packed round. -/
theorem parentSeparate (layout : RoundLayout n s M) : ParentSeparate layout.graph.components := by
  apply ParentSeparate.ofBefore <;> dsimp only [ChildRequests.Layout.components] <;> omega

/-- Place the snapshot, both proposal columns and optional scatter storage
after the control words. -/
@[expose] def labelWorkspace (layout : RoundLayout n s M) (base : ℕ)
    (fresh : layout.clash.val < base) (room : base + workspaceSize n s + extra ≤ M) :
    Workspace layout.graph.components extra :=
  have graphEnd := layout.flagsAfter.trans
    ((Nat.le_add_right _ _).trans (layout.runningAfter.trans
      (layout.clashAfter.le.trans fresh.le)))
  ⟨base, room, show layout.graph.base + n + n ≤ base by omega,
    show layout.graph.base + 4 * n + 3 * s + s ≤ base by omega,
    show layout.graph.base + 4 * n + 4 * s + s ≤ base by omega,
    show layout.graph.base + 4 * n + 5 * s + s ≤ base by omega⟩

/-- The shared workspace is disjoint from the live round inputs. -/
theorem labelWorkspace_safe (layout : RoundLayout n s M) (base : ℕ)
    (fresh : layout.clash.val < base) (room : base + workspaceSize n s + extra ≤ M) :
    Disjoint (layout.labelWorkspace base fresh room).scratch layout.live :=
  Set.disjoint_left.mpr fun _ h l => ((live_bounds l).2.trans_lt fresh).not_ge h.1

end Cslib.TermRewriting.RankedTermGraph.Parallel.RoundLayout
