/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLayoutHistory

/-!
# Output widths under translation of shrinking rows

`layout_eq_of_rows` compares layout decisions after a row permutation.
`outputWidth_shift` transports the numbered output of a single step.
For two steps with matching layouts, `outputWidth_shift_of_rows` also
identifies their output levels.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout Cslib.ForMathlib.Fin

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}

/-- A permutation of the rows preserves the choice of the cheaper layout,
even if the output degrees of the steps differ. -/
theorem layout_eq_of_rows {out₁ out₂ : ℕ} {B₁ : Level (n * 2 ^ tagBits (2 ^ j)) out₁ r}
    {B₂ : Level (n * 2 ^ tagBits (2 ^ j)) out₂ r} (s₁ : ShrinkVertexStep A B₁)
    (s₂ : ShrinkVertexStep A B₂) {w₁ : s₁.geometry.Motif → Supply → ℕ}
    {w₂ : s₂.geometry.Motif → Supply → ℕ}
    (h₁ : s₁.layout = cheaperLayout w₁) (h₂ : s₂.layout = cheaperLayout w₂)
    (R : Equiv.Perm (Fin (bundleCount n j r * (3 * quarter (2 ^ j)))))
    (h : ∀ i, w₂ (s₂.motifAt i) = w₁ (s₁.motifAt (R i))) :
    s₂.layout = s₁.layout := by
  rw [h₂, h₁, ← cheaperLayout_comp_equiv s₂.motifAt,
    ← cheaperLayout_comp_equiv (R.trans s₁.motifAt)]
  exact congrArg cheaperLayout (funext h)

variable {K : Type} [CommSemiring K]

/-- The output widths of a translated level, from the payload widths of translated motifs. -/
theorem outputWidth_shift (step : ShrinkVertexStep A B) (t : BitString r) {N N' : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
    (h : ∀ m, term'.width (step.geometry.shiftMotif t m) = term.width m)
    (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) :
    WidthNetwork.width (step.outputNumbering.network term'.network) (shiftNum t a) =
      WidthNetwork.width (step.outputNumbering.network term.network) a := by
  let num := step.outputNumbering (out := out)
  have hsym : num.edges.symm (shiftNum t a) = step.geometry.shiftSlot t (num.edges.symm a) := by
    apply num.edges.injective
    rw [Equiv.apply_symm_apply, outputEdges_shiftSlot, Equiv.apply_symm_apply]
  change step.geometry.paddedWidth term'.width (num.edges.symm (shiftNum t a)) =
    step.geometry.paddedWidth term.width (num.edges.symm a)
  rw [hsym]
  generalize num.edges.symm a = c
  rcases c with ⟨e, mo, i⟩ | ⟨p, i⟩
  · change balancedBlockSize (term'.width (step.geometry.shiftMotif t mo) e) _ i =
      balancedBlockSize (term.width mo e) _ i
    rw [h]
  · rfl

/-- The output widths of two steps from one level, with the same layout bit and payload
widths agreeing row by row under translation. The steps reach one level, and its widths agree
under translation. -/
theorem outputWidth_shift_of_rows {B₁ B₂ : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (s₁ : ShrinkVertexStep A B₁) (s₂ : ShrinkVertexStep A B₂) (hl : s₁.layout = s₂.layout)
    (t : BitString r) {N₁ N₂ : A.Network K}
    (term₁ : s₁.geometry.PackedTerm (s₁.inputNetwork N₁) s₁.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (term₂ : s₂.geometry.PackedTerm (s₂.inputNetwork N₂) s₂.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (h : ∀ i, term₂.width (s₂.motifAt i) =
      term₁.width (s₁.motifAt (rowShift n j r (3 * quarter (2 ^ j)) t i))) :
    B₁ = B₂ ∧ ∀ a, WidthNetwork.width (s₂.outputNumbering.network term₂.network) (shiftNum t a) =
      WidthNetwork.width (s₁.outputNumbering.network term₁.network) a := by
  obtain ⟨rfl, same⟩ := s₁.eq_of_layout s₂ hl
  cases eq_of_heq same
  refine ⟨rfl, s₁.outputWidth_shift t fun m => ?_⟩
  obtain ⟨i, rfl⟩ := s₁.motifAt.surjective m
  rw [← motifAt_rowShift, h, rowShift_involutive]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
