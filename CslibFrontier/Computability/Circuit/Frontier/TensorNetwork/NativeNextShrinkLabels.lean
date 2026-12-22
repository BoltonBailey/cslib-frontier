/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoutedIncidences
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseOffsets
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeStepLabels

/-!
# Initialize the actual next shrinking graph's colors and tag offsets

The previously extracted directed graph remains in place. A fresh incidence
array serves the greedy color sweep. The color and offset sweeps reuse one
scratch row and leave the four owner lookup arrays for the next shrinking step.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

open ForbiddenRows

/-- Allocate the three graph arrays before the native label pass supplies both label arrays. -/
@[expose] def NativeChildGraph.rawGraph (base len : ℕ) : Arrays where
  colors := 0
  offsets := 0
  targets := base
  shifts := base + len
  inverse := base + len + len

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels

open WordRAM PlacementTable

/-- The base of the dense color table, immediately after all incidence words. -/
@[expose] def labelBase (n j base : ℕ) : ℕ := base + 2 * (n * 2 ^ j)

/-- The input graph is unchanged and the two label arrays have fresh dense storage. -/
@[expose] def output (T : Arrays) (n j base : ℕ) : Arrays :=
  { T with colors := labelBase n j base, offsets := labelBase n j base + n }

/-- The greedy passes share scratch after both persistent arrays. -/
@[expose] def scratchBase (n j base : ℕ) : ℕ := labelBase n j base + n + n

/-- First unused address after the complete initialization workspace. -/
@[expose] def frontier (n j base : ℕ) : ℕ := scratchBase n j base + length (2 ^ j)

/-- The three arrays of the greedy incidence-color pass. -/
@[expose] def coloring (n j base : ℕ) : NativeBaseColors.Arrays :=
  ⟨base, labelBase n j base, scratchBase n j base⟩

private theorem colorsSpace {n j base w : ℕ} (room : Fits w (frontier n j base)) :
    NativeBaseColors.Space (coloring n j base) n
      (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))) w := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  constructor
  · change base + n * (2 ^ j + 2 ^ j) ≤ base + 2 * (n * 2 ^ j)
    rw [Nat.mul_add, Nat.two_mul]
  · change labelBase n j base + n ≤ labelBase n j base + n + n
    exact Nat.le_add_right ..
  · have pos : 0 < 2 ^ j + 1 + (2 ^ j + 1) * (2 ^ j + 1) :=
      Nat.add_pos_left (Nat.succ_pos _) _
    exact room.of_le (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _)

/-- The three passes use disjoint register banks and share graph memory. -/
def code (j : ℕ) : Code .exact 50 :=
  NativeIncidences.code.followedBy ((NativeBaseColors.code
    (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j)))).followedBy (NativeOffsets.code j))

/-- All three banks are initialized from array addresses and public dimensions. -/
@[expose] def initial (T : Arrays) (n j base : ℕ) (mem : ℕ → ℕ) : Data 50 :=
  let i := NativeIncidences.initial T.targets T.inverse n (2 ^ j) base mem
  let c := NativeBaseColors.initial (coloring n j base) n
    (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))) mem
  let o := NativeOffsets.initial (output T n j base) n j (scratchBase n j base) mem
  i.banks (c.banks o.regs).regs

/-- The exact pass budgets give a linear-in-vertices bound at each fixed degree. -/
@[expose] def time (n j : ℕ) : ℕ :=
  let d := Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))
  13 * (n * 2 ^ j) + 2 + (n * (8 * d + (6 * d + 4) * (d + 1) + 12) + 2) +
    (n * (NativeOffsets.visitTime j + 2) + 2)

/-- Run the initializer on the actual routed graph and produce the owner tables
for the given next shrinking step. All earlier graph, route and tensor cells are framed. -/
theorem exec {n j r out w base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (T : Arrays) (mem : ℕ → ℕ) (graph : Graph A T mem)
    (targets : T.targets + n * 2 ^ j ≤ base) (inverse : T.inverse + n * 2 ^ j ≤ base)
    (shifts : T.shifts + n * 2 ^ j ≤ base)
    (room : Fits w (frontier n j base)) (lanes : 0 < n → Fits w (2 ^ shrinkBits j r)) :
    let tables := output T n j base
    ∃ y, ExecWithin w (code j) (initial T n j base mem) y (time n j) ∧
      tables.toTables.Allocated n (2 ^ j) (frontier n j base) ∧
      tables.toTables.Holds step y.mem ∧ Graph A tables y.mem ∧
      ∀ a < base, y.mem a = mem a := by
  intro tables
  have base_le_labels : base ≤ labelBase n j base := Nat.le_add_right ..
  have base_le_offsets := base_le_labels.trans (Nat.le_add_right _ n)
  have labels_le_scratch : labelBase n j base + n ≤ scratchBase n j base := Nat.le_add_right ..
  have base_le_scratch := base_le_offsets.trans labels_le_scratch
  have scratch_le_front : scratchBase n j base ≤ frontier n j base := Nat.le_add_right ..
  have earlier := base_le_scratch.trans scratch_le_front
  have incidenceRoom : Fits w (base + 2 * (n * 2 ^ j)) :=
    room.of_le (((Nat.le_add_right _ n).trans labels_le_scratch).trans scratch_le_front)
  have flat (p : Fin n × Fin (2 ^ j)) :
      (finProdFinEquiv p).val = p.1.val * 2 ^ j + p.2.val := by
    change p.2.val + 2 ^ j * p.1.val = _
    ac_rfl
  obtain ⟨a, scan, incident, frameA⟩ :=
    NativeIncidences.exec A.base T.targets T.inverse (coloring n j base) mem
      (fun p => by rw [flat]; exact graph.target p.1 p.2)
      (fun p => by rw [flat, flat]; exact graph.inverse p.1 p.2)
      targets inverse incidenceRoom
  obtain ⟨b, color, colors, frameB⟩ := step.nativeColors_exec
    (NativeIncidences.slotNumber (2 ^ j)).symm _ (colorsSpace room) a.mem incident
  have saved (l : ℕ) (hl : l < base) : b.mem l = mem l :=
    (frameB l (.inl (hl.trans_le base_le_labels)) (.inl (hl.trans_le base_le_scratch))).trans
      (frameA l (.inl hl))
  have g : Graph A tables mem := ⟨graph.target, graph.shift, graph.inverse⟩
  have layout : NativeOffsets.Layout tables n j (scratchBase n j base) :=
    ⟨targets.trans base_le_offsets, inverse.trans base_le_offsets,
      shifts.trans base_le_offsets, le_rfl⟩
  obtain ⟨c, offset, offsets, frameC⟩ := NativeOffsets.exec step lanes layout room b.mem
    (Graph.of_agree saved targets inverse shifts g)
  obtain ⟨bc, last, eqC⟩ := color.followedBy offset rfl
  obtain ⟨y, run, eqBC⟩ := scan.followedBy last rfl
  have final : y.mem = c.mem := (congrArg Data.mem eqBC).trans (congrArg Data.mem eqC)
  have early (l : ℕ) (hl : l < base) : y.mem l = mem l :=
    (congrFun final l).trans ((frameC l (.inl (hl.trans_le base_le_offsets))
      (.inl (hl.trans_le base_le_scratch))).trans (saved l hl))
  have finalGraph : Graph A tables y.mem := Graph.of_agree early targets inverse shifts g
  have alloc : tables.toTables.Allocated n (2 ^ j) (frontier n j base) :=
    ⟨labels_le_scratch.trans scratch_le_front, scratch_le_front,
      targets.trans earlier, shifts.trans earlier⟩
  refine ⟨y, run.mono (le_of_eq (Nat.add_assoc ..).symm), alloc,
    ⟨?_, fun v => (congrFun final _).trans (offsets v), finalGraph.target, finalGraph.shift⟩,
    finalGraph, early⟩
  intro v
  have atColor : labelBase n j base + v.val < tables.offsets := Nat.add_lt_add_left v.isLt _
  exact (congrFun final _).trans ((frameC _ (.inl atColor)
    (.inl (atColor.trans_le (Nat.le_add_right ..)))).trans (colors v))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels
