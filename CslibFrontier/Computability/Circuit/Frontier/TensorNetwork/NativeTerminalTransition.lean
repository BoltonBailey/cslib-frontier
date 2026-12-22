/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalChild
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeAdmittedChildSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartSize
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartBounds

/-!
# Terminal numbering from admitted shrinking rows

The two layouts use register banks computed before the decision. Each
accepted bank consumes its own physical slot records and writes widths
and routes at the addresses of the arena. The departure ordinals and
all words below the ranking workspace remain available to later reads.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalChild

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable NativeBlock

/-- Register values for either layout, independent of the memory left by the decision. -/
@[expose] def arenaRegs (k₁ k₂ n j r out base : ℕ) (T : Tables) (flag : Bool) :
    Fin (Registers k₁ k₂) → ℕ :=
  let a := arena n j r out base
  let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
  let src := dartBase a.rankBase v a.count
  let second := src + a.count
  let dst := dartBase second v a.count
  let firstBank := initial k₁ n j r out v a.count a.slots a.desc a.rankBase T flag 0
  let secondBank := initial k₂ n j r out v a.count a.slots a.desc second T flag 0
  let widths := StridedScatter.initial a.count src (a.slots + 5) 6 a.widths 0
  let routes := StridedScatter.initial a.count src dst 1 a.routes 0
  ((firstBank.banks secondBank.regs).banks (widths.banks routes.regs).regs).regs

/-- First counter of the width scatter, used as the zero for dispatch. -/
abbrev zeroReg (k₁ k₂ : ℕ) : Fin (Registers k₁ k₂) :=
  Fin.natAdd ((NativeChildRankProducer.Registers k₁ + 14) +
    (NativeChildRankProducer.Registers k₂ + 14)) (Fin.castAdd 10 (0 : Fin 10))

/-- Both banks provide the same initial zero counter. -/
theorem arenaRegs_zero (k₁ k₂ n j r out base : ℕ) (T : Tables) (flag : Bool) :
    arenaRegs k₁ k₂ n j r out base T flag (zeroReg k₁ k₂) = 0 := by
  simp only [arenaRegs, zeroReg, Data.banks, Fin.addCases_right, Fin.addCases_left]
  rfl

/-- The paired envelope bounds both ranking banks and their keys. The two input
arrays fit below the ranking workspace for either kind of child. -/
theorem arena_bounds {n j r out w base : ℕ} (k₁ k₂ : ℕ) (T : Tables) (flag : Bool)
    (mem : ℕ → ℕ) (small : ∀ b, Fits w (mem b))
    (alloc : T.Allocated n (2 ^ j) (arena n j r out base).rankBase)
    (bound : Fits w (NativePairedDarts.wordEnvelope n j r out (arena n j r out base).rankBase)) :
    let a := arena n j r out base
    let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
    let second := dartBase a.rankBase v a.count + a.count
    let x := initial k₁ n j r out v a.count a.slots a.desc a.rankBase T flag mem
    let y := initial k₂ n j r out v a.count a.slots a.desc second T flag mem
    (x.banks y.regs).Bounded w ∧ Fits w (9 * arcCount n j r * out) ∧
      a.slots + a.count * 6 ≤ a.rankBase ∧ a.desc + a.motifs * 4 ≤ a.rankBase := by
  intro a v second x y
  have rank : Fits w a.rankBase :=
    bound.of_le (by
      simp only [NativePairedDarts.wordEnvelope, NativePairedDarts.endAddress_eq,
        Nat.add_assoc]
      exact Nat.le_add_right ..)
  have desc : a.desc + a.motifs * 4 ≤ a.rankBase := descriptors_before_rankBase ..
  have slots : a.slots + a.count * 6 = a.rankBase := rfl
  obtain ⟨bounded, _, keys⟩ := NativePairedDarts.initial_bounded k₁ k₂ T flag mem
    small alloc (slotBase := a.slots) (descBase := a.desc) (rank.of_le (by omega))
    (rank.of_le (by omega)) bound
  exact ⟨bounded, keys, slots.le, desc⟩

/-- Under the paired ranking envelope alone, the stored rows
suffice to build the terminal child in the public arena. -/
theorem exists_arena_builder : ∃ (k₁ k₂ C : ℕ) (program : Code .exact (Registers k₁ k₂)),
    ∀ {n j r out w base : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (step : ShrinkVertexStep A B) {K : Type} [CommSemiring K] (N : A.Network K)
      (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
      (T : Tables) (mem : ℕ → ℕ),
      let a := arena n j r out base
      let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
      let src := dartBase a.rankBase v a.count
      (∀ b, Fits w (mem b)) → Rows step a term.width N mem →
      T.Allocated n (2 ^ j) a.rankBase → T.Holds step mem →
      Fits w (NativePairedDarts.wordEnvelope n j r out a.rankBase) →
      ∃ y, ExecWithin w program ⟨arenaRegs k₁ k₂ n j r out base T step.layout, mem⟩ y
          (C * (a.count + v + 1) + 2 * ((7 * out + 78) * a.count) + 20 * a.count + 16) ∧
        (∀ e, y.mem (a.widths + (arcNumber _ _ _ e).val) =
          (step.outputNumbering.network term.network).width e) ∧
        (∀ e, y.mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (B.route e)).val) ∧
        (∀ i, y.mem (src + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val) ∧
        ∀ b < a.rankBase, y.mem b = mem b := by
  obtain ⟨k₁, k₂, C, program, build⟩ := exists_builder
  refine ⟨k₁, k₂, C, program, ?_⟩
  intro n j r out w base A B step K inst N term T mem a v src small rows alloc held bound
  have room : Fits w (a.routes + a.count) := by
    have positions : v ≤ arcCount n j r := (shrink_positions_le n j r).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right n (Nat.two_pow_pos j)))
    have count : a.count ≤ arcCount n j r * out :=
      (Nat.mul_right_comm _ out (2 ^ r)).le.trans (Nat.mul_le_mul_right out positions)
    apply bound.of_le
    change a.widths + a.count + a.count ≤ a.widths + out + arcCount n j r +
      2 ^ shrinkBits j r + 9 * arcCount n j r * out
    rw [Nat.add_assoc a.widths a.count, Nat.mul_assoc 9]
    exact Nat.add_le_add (by simp only [Nat.add_assoc]; exact Nat.le_add_right ..) (by omega)
  obtain ⟨bounded, keys, slots, desc⟩ :=
    arena_bounds k₁ k₂ T step.layout mem small alloc bound
  exact build (slotBase := a.slots) (descBase := a.desc) (base := a.rankBase)
    step N term T mem bounded (fun i c => rows.slot i (Fin.castAdd 2 c))
    (fun i => rows.slot i 5) rows.motif alloc held slots desc keys room

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalChild
