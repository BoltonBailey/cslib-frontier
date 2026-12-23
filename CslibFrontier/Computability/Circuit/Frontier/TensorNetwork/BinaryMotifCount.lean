/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
import CslibFrontier.Foundations.Data.Set.Card

/-!
# How many selected motif rows are read by one shrinking step?

A selected position reads all three roles at that position.
A selected dart can require one further motif if it is a real slot.
The bound counts their union, so shared rows need only be read once.
The counts are stated with `fiberCount j`, the number of old positions owned by a position.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry

/-- Old positions owned by a position after a shrinking level of degree `2 ^ j`. -/
abbrev fiberCount (j : ℕ) := 2 ^ (2 * 2 ^ j + 1) * 2 ^ j

/-- Motifs with a given site at a given position of a shrinking level of degree `2 ^ j`. -/
abbrev roleCount (j : ℕ) := 2 ^ j * (3 * (fiberCount j / 4))

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The motifs of a step whose selected payload is read: those with a site at a position of
`X`, and those owning the slot of an output arc in `W`. -/
def NeedMotif (W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r))
    (X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)) (m : step.geometry.Motif) : Prop :=
  (∃ y ∈ X, ∃ s, step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm y) ∨
    ∃ b ∈ W, ∃ s i, step.outputNumbering.edges.symm b = .inl ⟨s, m, i⟩

/-- The motif owning an output slot, if any. -/
private def slotMotif (b : Arc (n * 2 ^ tagBits (2 ^ j)) out r) : Option step.geometry.Motif :=
  match step.outputNumbering.edges.symm b with
  | .inl ⟨_, m, _⟩ => some m
  | .inr _ => none

/-- **Rows read by one step.** At most `3 * roleCount j` motifs per position of `X`, and one
motif per output arc of `W`. -/
theorem ncard_needMotif (W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r))
    (X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)) :
    {m | step.NeedMotif W X m}.ncard ≤ 3 * roleCount j * X.ncard + W.ncard := by
  let atSite (s : SixPartyLayout.Site) :=
    (fun m => step.outputNumbering.nodes (step.geometry.roleSite step.layout m s)) ⁻¹' X
  have hsite (s) : (atSite s).ncard ≤ roleCount j * X.ncard :=
    Cslib.ForMathlib.Set.ncard_preimage_le_of_card_fiber_le (fun _ =>
      ((Nat.card_congr (Equiv.subtypeEquivRight fun _ => (Equiv.eq_symm_apply _).symm)).trans
        (step.geometry.card_roleSite step.layout s _)).le) X
  have hslot : (some ⁻¹' (step.slotMotif '' W)).ncard ≤ W.ncard :=
    (Set.ncard_le_ncard_of_injOn some (fun _ h => h) (Option.some_injective _).injOn).trans
      Set.ncard_image_le
  have hsub : {m | step.NeedMotif W X m} ⊆
      atSite .merged ∪ atSite .opposite ∪ atSite .remote ∪ some ⁻¹' (step.slotMotif '' W) := by
    rintro m (⟨y, hy, s, hs⟩ | ⟨b, hb, s, i, hs⟩)
    · have hm : m ∈ atSite s := by
        simpa only [atSite, Set.mem_preimage, hs, Equiv.apply_symm_apply] using hy
      cases s <;> simp [hm]
    · exact Or.inr ⟨b, hb, by simp only [slotMotif, hs]⟩
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [Nat.mul_assoc 3, Nat.succ_mul 2, two_mul]
  exact Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (hsite .merged) (hsite .opposite)))
    (hsite .remote))) hslot

end ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
