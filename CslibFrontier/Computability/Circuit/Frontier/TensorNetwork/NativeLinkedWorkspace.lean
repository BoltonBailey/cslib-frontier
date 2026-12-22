/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshWorkspace

/-!
# Space for a block followed by its graph link

The refresh writer follows the final shrinking arena. Its route tape is followed
by the three graph arrays and the label workspace for the next shrinking level.
The first free address is affine in the number of bases and their suffix volume.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open TerminalArena ForbiddenRows Geometry

/-- First free address after installing the next graph and its labels. The location
of the raw input does not enter the allocation. -/
@[expose] def linkedBase (p r : ℕ) (js : List ℕ) (n j next edges base : ℕ) :=
  let a := finalArena p r js n j base
  let nodes := beforeRefresh (j :: js) n
  let work := workspace a.widths a.routes nodes p r (2 ^ next) edges 0
  let count := nodes * 2 ^ p
  let darts := count * 2 ^ next
  let graph := NativeChildGraph.rawGraph (work.arrays.routes.route + darts * 2 ^ r) darts
  NativeNextLabels.frontier count next (graph.inverse + darts)

/-- The terminal arena and both refreshed tapes fit below the graph.
The graph and labels in turn fit below the next free address. -/
theorem linkedBase_layout (p r : ℕ) (js : List ℕ) (n j next edges base raw : ℕ) :
    let a := finalArena p r js n j base
    let nodes := beforeRefresh (j :: js) n
    let work := workspace a.widths a.routes nodes p r (2 ^ next) edges raw
    let arcs := nodes * 2 ^ p * 2 ^ next * 2 ^ r
    let frontier := work.arrays.routes.route + arcs
    base ≤ a.routes + a.count ∧
      a.routes + a.count ≤ work.arrays.widths.width ∧
      work.arrays.widths.width + arcs = work.arrays.routes.route ∧
      frontier ≤ linkedBase p r js n j next edges base := by
  intro a nodes work arcs frontier
  obtain ⟨count, adjacent, low⟩ := final_layout p r js n j base
  refine ⟨?_, ?_, rfl, ?_⟩
  · dsimp only [a]
    omega
  · change a.count = nodes * 2 ^ p * 2 ^ (p + r) at count
    rw [count]
    dsimp only [work, workspace]
    omega
  · exact graphBase_le_frontier (nodes * 2 ^ p) next frontier

/-- Split the allocation into volume, base-count and fixed parts.
The two restored tapes and the per-region scratch use the suffix volume.
The next graph arrays use only the number of bases. -/
theorem linkedBase_eq (p r : ℕ) (js : List ℕ) (n j next edges base : ℕ) :
    let q := TerminalArena.plan p js j
    let d := 2 ^ p
    let a := ArenaSetup.scales q.degree d
    let u := beforeRefresh (j :: js) 1
    let perVolume := q.volume + q.nodes * d * (a.widths + a.count) +
      u * (d * d + 4 + d * edges + 2 * d * 2 ^ next)
    let perNode := q.perNode + u * d * (5 * 2 ^ next + 2)
    let fixed := q.fixed + 18 + 2 * d * 2 ^ next + length (2 ^ next)
    linkedBase p r js n j next edges base =
      base + n * 2 ^ r * perVolume + n * perNode + fixed := by
  have nodes := beforeRefresh_scale (j :: js) n 1
  rw [Nat.mul_one] at nodes
  simp only [linkedBase, finalArena_eq, ← ArenaSetup.layout_eq, ArenaSetup.layout, Plan.base,
    workspace, NativeChildGraph.rawGraph, NativeNextLabels.frontier, NativeNextLabels.scratchBase,
    NativeNextLabels.labelBase, nodes, pow_add]
  ring

/-- One copy of the single-position cost per input position covers all fixed overheads
whenever there is at least one input base. -/
theorem linkedBase_le (p r : ℕ) (js : List ℕ) (n j next edges base : ℕ) (pos : 0 < n) :
    linkedBase p r js n j next edges base ≤
      base + n * 2 ^ r * linkedBase p 0 js 1 j next edges 0 := by
  have le : n ≤ n * 2 ^ r := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have bound (a b c : ℕ) : base + n * 2 ^ r * a + n * b + c ≤
      base + n * 2 ^ r * (a + b + c) := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
      (Nat.le_mul_of_pos_left _ (pos.trans_le le))
  rw [linkedBase_eq, linkedBase_eq]
  simp only [pow_zero, Nat.mul_one, Nat.one_mul, Nat.zero_add]
  exact bound _ _ _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
