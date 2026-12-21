/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRecord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeySort
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRows

/-!
# Native construction of fixed-stride bundle lists from actual arcs

The source records, counting buckets and output all use fresh space in the
original memory. Every old dart is present in the list of its assigned bundle,
including every thick–thick wire and every CD occurrence.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeArcSort

open WordRAM ShrinkVertexStep

private theorem bounded {n j r w base : ℕ} (T : Tables) (mem : ℕ → ℕ)
    (hm : ∀ z, Fits w (mem z)) (alloc : T.Allocated n (2 ^ j) base)
    (src : Fits w (base + 2 * arcCount n j r)) (span : Fits w (2 ^ shrinkBits j r)) :
    (NativeArc.initial T j r 0 (arcCount n j r) base mem).Bounded w := by
  have b := src.of_le (Nat.le_add_right _ _)
  have a := src.of_le (show arcCount n j r ≤ base + 2 * arcCount n j r by omega)
  have addr {i len : ℕ} (h : i + len ≤ base) := b.of_le ((Nat.le_add_right i len).trans h)
  have col := addr alloc.colors
  have off := addr alloc.offsets
  have target := addr alloc.targets
  have shift := addr alloc.shifts
  have bits := span.of_le Nat.lt_two_pow_self.le
  have pow {i : ℕ} (le : i ≤ shrinkBits j r) := span.of_le (Nat.pow_le_pow_right (by decide) le)
  have degree := pow (i := j) (by unfold shrinkBits; omega)
  have tags := pow (i := tagBits (2 ^ j)) (by unfold shrinkBits; omega)
  have lanes := pow (i := r) (by unfold shrinkBits; omega)
  have mask := bits.of_le (show 2 * 2 ^ j + 1 ≤ shrinkBits j r by unfold shrinkBits; omega)
  have low := bits.of_le (show 2 * 2 ^ j + 1 + j ≤ shrinkBits j r by unfold shrinkBits; omega)
  have high := bits.of_le (show 2 * 2 ^ j + 1 + j + tagBits (2 ^ j) ≤ shrinkBits j r by
    unfold shrinkBits; omega)
  have degreePos := Nat.one_le_two_pow (n := j)
  have two := bits.of_le (show 2 ≤ shrinkBits j r by unfold shrinkBits; omega)
  have one := two.of_le (by decide : 1 ≤ 2)
  refine ⟨fun i => ?_, hm⟩
  dsimp only [NativeArc.initial]
  split
  · exact fits_zero _
  · split
    next hi =>
      generalize ht : (⟨i.val, hi⟩ : Fin 15) = h
      fin_cases h <;> first | assumption | exact fits_zero _
    next =>
      split <;> first | exact a | split <;> first | exact b | exact fits_zero _

/-- One program and one linear clock constant work for all sizes, levels and summands.
It computes the physical bundle key of every actual arc and returns the complete lists. -/
theorem exists_builder : ∃ (k C : ℕ) (code : Code .exact (NativeKeySort.Registers 34 k)),
    ∀ {n j r out w base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)
      (mem : ℕ → ℕ),
      let src := arcCount n j r
      let dst := bundleCount n j r
      let q := 4 * Geometry.quarter (2 ^ j)
      let x := NativeKeySort.initial k src dst base (NativeArc.initial T j r 0 src base mem)
      (∀ z, Fits w (mem z)) → T.Allocated n (2 ^ j) base → T.Holds step mem →
      Fits w (2 ^ shrinkBits j r) → Fits w (base + 2 * src + dst + 2 * src) →
      ∃ y, ExecWithin w code x y (C * (src + dst + 1)) ∧
        y.regs NativeKeySort.output = base + 2 * src + dst ∧
        y.regs NativeKeySort.frontier = base + 2 * src + dst + 2 * src ∧
        (∀ z, z < base ∨ base + 2 * src + dst + 2 * src ≤ z → y.mem z = mem z) ∧
        (∀ i : Fin src, y.mem (base + 2 * i.val) = (step.arcGroup i).val) ∧
        ∀ (v : Fin dst) (h : Fin q),
          y.mem (y.regs NativeKeySort.output + 2 * (v.val * q + h.val) + 1) =
            (sourceAt step.arcGroup step.card_arcGroup v h).val.val := by
  obtain ⟨k, C, run, build⟩ := NativeKeySort.exists_builder NativeArcRows.scan 50
  refine ⟨k, C, run, ?_⟩
  intro n j r out w base A B T step mem src dst q x hm alloc graph span fits
  let start := NativeArc.initial T j r 0 src base mem
  have space : Fits w (base + 2 * src) := fits.of_le (by omega)
  have init := bounded T mem hm alloc space span
  have two : Fits w 2 := init.1 12
  apply build step.arcGroup step.card_arcGroup start init two fits
  obtain ⟨z, go, _, rows, saved⟩ := NativeArcRows.scan_exec step start rfl
    (NativeArcRows.initial_layout T j r src base mem) alloc graph space
  exact ⟨z, go, rows, saved⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeArcSort
