/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable

/-!
# Workspace of a shrinking step

`arena` places the admission records, child ranks and output tapes.
`ArenaSetup.layout_eq` computes the same addresses from fixed coefficients
and the runtime volume of base and suffix pairs.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep

/-- Public addresses and dimensions of one shrinking run. -/
structure Arena where
  /-- Number of motif rows. -/
  motifs : ℕ
  /-- First descriptor word. -/
  desc : ℕ
  /-- First six-word slot record. -/
  slots : ℕ
  /-- Number of physical child arcs. -/
  count : ℕ
  /-- First word of the paired ranking workspace. -/
  rankBase : ℕ
  /-- First numbered width word. -/
  widths : ℕ
  /-- First numbered route word. -/
  routes : ℕ

/-- Lay out admission, cuts, ranking, and the consecutive output tapes. -/
@[expose] def arena (n j r out base : ℕ) : Arena :=
  let src := arcCount n j r
  let bundles := bundleCount n j r
  let motifs := bundles * (3 * quarter (2 ^ j))
  let desc := base + 2 * src + bundles + 2 * src + src + src
  let slots := desc + motifs * 4 + motifs * 8 + 16
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let v := nodes * 2 ^ r
  let count := nodes * out * 2 ^ r
  let rankBase := slots + count * 6
  let first := NativeChildDartTable.dartBase rankBase v count
  let second := NativeChildDartTable.dartBase (first + count) v count
  let widths := second + count
  ⟨motifs, desc, slots, count, rankBase, widths, widths + count⟩

/-- The four-word motif descriptors end before the child ranking workspace. -/
theorem descriptors_before_rankBase (n j r out base : ℕ) :
    let a := arena n j r out base
    a.desc + a.motifs * 4 ≤ a.rankBase := by
  dsimp only [arena]
  omega

/-- Ranking takes place above the previously allocated graph. -/
theorem base_before_rankBase (n j r out base : ℕ) :
    base ≤ (arena n j r out base).rankBase := by
  dsimp only [arena]
  omega

/-- Both dart tables lie between the start of ranking and the output routes. -/
theorem rankBase_before_routes (n j r out base : ℕ) :
    (arena n j r out base).rankBase ≤ (arena n j r out base).routes := by
  exact (NativeChildDartTable.base_le_dart_end _ _ _).trans
    ((NativeChildDartTable.base_le_dart_end _ _ _).trans (Nat.le_add_right _ _))

namespace ArenaSetup

/-- Coefficients per suffix position, before adding the alignment and sentinel words. -/
@[expose] def scales (j out : ℕ) : Arena :=
  let d := 2 ^ j
  let nodes := 2 ^ tagBits d
  let src := d * 2 ^ shrinkBits j 0
  let bundles := d * nodes
  let motifs := bundles * (3 * quarter d)
  let desc := 6 * src + bundles
  let slots := desc + 12 * motifs
  let count := nodes * out
  let rankBase := slots + 6 * count
  let widths := rankBase + 16 * count + 2 * nodes
  ⟨motifs, desc, slots, count, rankBase, widths, widths + count⟩

/-- Scale the variable portions and add the fixed workspace offsets. -/
@[expose] def layout (a : Arena) (volume base : ℕ) : Arena :=
  ⟨volume * a.motifs, base + volume * a.desc, base + volume * a.slots + 16,
    volume * a.count, base + volume * a.rankBase + 16, base + volume * a.widths + 18,
    (base + volume * a.widths + 18) + volume * a.count⟩

/-- Scaling by the base and suffix volume reproduces every address and count. -/
theorem layout_eq (n j r out base : ℕ) :
    layout (scales j out) (n * 2 ^ r) base = arena n j r out base := by
  have bits : shrinkBits j r = shrinkBits j 0 + r := by simp [shrinkBits, Nat.add_assoc]
  have src : arcCount n j r = (n * 2 ^ r) * (2 ^ j * 2 ^ shrinkBits j 0) := by
    change n * 2 ^ j * 2 ^ shrinkBits j r = _
    rw [bits, pow_add]
    ring
  simp only [layout, scales, arena, src, bundleCount, NativeChildDartTable.dartBase,
    NativeChildRankProducer.rankBase]
  congr 1 <;> ring

end ArenaSetup

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
