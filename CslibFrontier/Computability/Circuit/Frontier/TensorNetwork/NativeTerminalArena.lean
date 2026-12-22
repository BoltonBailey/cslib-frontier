/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockRouting
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory

/-!
# The last shrinking workspace of a block

The moving cursor needs only its starting address to determine the next
arena. `finalArena_eq` replaces the recursion over the interior degrees
by one affine expression in the starting address, base count and volume.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open Geometry ShrinkVertexStep ForbiddenRows

namespace NativeBlock.TerminalArena

/-- Allocate the two tapes, the three base graph arrays and the next labeling workspace. -/
@[expose] def advanceBase (n j next tail base : ℕ) : ℕ :=
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let d := 2 ^ next
  let a := arena n j (shrinkBits next tail) d base
  let darts := nodes * d
  let graph := NativeChildGraph.rawGraph (a.routes + a.count) darts
  NativeNextLabels.frontier nodes next (graph.inverse + darts)

/-- Follow the actual sequence of allocations through the last shrinking level. -/
@[expose] def finalArena (port suffix : ℕ) : List ℕ → ℕ → ℕ → ℕ → Arena
  | [], n, j, base => arena n j (port + suffix) (2 ^ port) base
  | next :: js, n, j, base => finalArena port suffix js (n * 2 ^ tagBits (2 ^ j)) next
      (advanceBase n j next (laneBits port suffix js) base)

/-- Dimensions and address coefficients fixed by the list of degrees and port width. -/
structure Plan where
  /-- Last shrinking exponent. -/
  degree : ℕ
  /-- Multiplier of the base count. -/
  nodes : ℕ
  /-- Words per initial base and suffix pair. -/
  volume : ℕ
  /-- Words per initial base independent of the suffix. -/
  perNode : ℕ
  /-- Fixed overhead of the interior workspaces. -/
  fixed : ℕ

/-- Evaluate the address part of a plan on the initial dimensions. -/
@[expose] def Plan.base (p : Plan) (n suffix start : ℕ) :=
  start + n * 2 ^ suffix * p.volume + n * p.perNode + p.fixed

private def step (j next port : ℕ) (js : List ℕ) : Plan :=
  let d := 2 ^ next
  let nodes := 2 ^ tagBits (2 ^ j)
  let a := ArenaSetup.scales j d
  ⟨next, nodes, 2 ^ shrinkBits next (laneBits port 0 js) * (a.widths + 2 * a.count),
    nodes * (5 * d + 2), 18 + length d⟩

private theorem step_base (n j next port suffix base : ℕ) (js : List ℕ) :
    advanceBase n j next (laneBits port suffix js) base =
      (step j next port js).base n suffix base := by
  have bits : shrinkBits next (laneBits port suffix js) =
      shrinkBits next (laneBits port 0 js) + suffix := by
    rw [laneBits_eq port suffix js]
    simp only [shrinkBits, Nat.add_assoc]
  dsimp only [advanceBase, NativeChildGraph.rawGraph]
  rw [← ArenaSetup.layout_eq]
  simp only [NativeNextLabels.frontier, NativeNextLabels.scratchBase, NativeNextLabels.labelBase,
    ArenaSetup.layout, Plan.base, step, bits, pow_add]
  ring

/-- Accumulate all offsets in units of the initial dimensions. -/
def plan (port : ℕ) : List ℕ → ℕ → Plan
  | [], j => ⟨j, 1, 0, 0, 0⟩
  | next :: js, j =>
    let a := step j next port js
    let b := plan port js next
    ⟨b.degree, a.nodes * b.nodes, a.volume + a.nodes * b.volume,
      a.perNode + a.nodes * b.perNode, a.fixed + b.fixed⟩

/-- The fixed coefficients recover all seven fields of the terminal arena. -/
theorem finalArena_eq (port suffix : ℕ) (js : List ℕ) (n j base : ℕ) :
    let p := plan port js j
    finalArena port suffix js n j base =
      arena (n * p.nodes) p.degree (port + suffix) (2 ^ port) (p.base n suffix base) := by
  induction js generalizing n j base with
  | nil => simp [plan, finalArena, Plan.base]
  | cons next js ih =>
    simp only [finalArena, ih, step_base, plan]
    congr 1
    · exact Nat.mul_assoc ..
    · simp only [Plan.base, step]
      ring

/-- The plan's node multiplier accounts for all but the last tag expansion. -/
theorem plan_nodes (port : ℕ) (js : List ℕ) (n j : ℕ) :
    let p := plan port js j
    n * p.nodes * 2 ^ tagBits (2 ^ p.degree) = beforeRefresh (j :: js) n := by
  induction js generalizing n j with
  | nil => simp [plan, beforeRefresh]
  | cons next js ih =>
    simpa only [plan, step, beforeRefresh, Nat.mul_assoc] using
      ih (n * 2 ^ tagBits (2 ^ j)) next

/-- The last two tapes start above the initial base and meet without a gap.
Their length is the number of arcs entering the port refresh. -/
theorem final_layout (port suffix : ℕ) (js : List ℕ) (n j base : ℕ) :
    let a := finalArena port suffix js n j base
    a.count = beforeRefresh (j :: js) n * 2 ^ port * 2 ^ (port + suffix) ∧
      a.widths + a.count = a.routes ∧ base ≤ a.widths := by
  rw [finalArena_eq]
  let p := plan port js j
  have start : base ≤ p.base n suffix base := by unfold Plan.base; omega
  have ranked := base_before_rankBase (n * p.nodes) p.degree (port + suffix) (2 ^ port)
    (p.base n suffix base)
  refine ⟨?_, rfl, start.trans (ranked.trans (rankBase_before_widths ..))⟩
  dsimp only [arena]
  rw [plan_nodes]

/-- The three graph arrays and the following labels never move the free
address backwards, even for an empty graph. -/
theorem graphBase_le_frontier (n j base : ℕ) :
    let darts := n * 2 ^ j
    let graph := NativeChildGraph.rawGraph base darts
    base ≤ NativeNextLabels.frontier n j (graph.inverse + darts) := by
  dsimp only [NativeChildGraph.rawGraph, NativeNextLabels.frontier,
    NativeNextLabels.scratchBase, NativeNextLabels.labelBase]
  omega

/-- Both numbered tapes end before the next workspace begins. -/
theorem tapes_before_advance (n j next tail base : ℕ) :
    let a := arena n j (shrinkBits next tail) (2 ^ next) base
    a.routes + a.count ≤ advanceBase n j next tail base := by
  exact graphBase_le_frontier (n * 2 ^ tagBits (2 ^ j)) next _

/-- A frame reaching the terminal widths covers both tapes of the current interior step. -/
theorem tapes_before_final (port suffix next : ℕ) (js : List ℕ) (n j base : ℕ) :
    let a := arena n j (shrinkBits next (laneBits port suffix js)) (2 ^ next) base
    a.routes + a.count ≤ (finalArena port suffix (next :: js) n j base).widths := by
  rw [finalArena]
  exact (tapes_before_advance ..).trans (final_layout ..).2.2

end NativeBlock.TerminalArena

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
