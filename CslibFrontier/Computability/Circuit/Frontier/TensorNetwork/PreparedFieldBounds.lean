/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorFieldBounds

/-!
# Width bounds for composed prepared records

A prepared word's width is bounded using the same input envelope as the
selected wire history. Composition uses the actual record decoder to read
either the preceding field or the later field. `BoundsFieldWidths.append` multiplies
the two growth factors. `BoundsFieldWidths.rekey` preserves the bound even when
the new key has no preimage.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open Compressor

variable {V W U E F H K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {midSrc midDst : F → W} {endSrc endDst : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork midSrc midDst K}
  {T : WidthNetwork endSrc endDst K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type}

/-- Read a prepared field, using the empty word when the key has no field. -/
@[expose] def sourceWord (eval : PreparedContraction N M first A) (v : W) (h : eval.Hidden v)
    (bits : (e : F) → BitString (M.width e)) (key : A v) : PreparedWord :=
  (eval.prepare v h bits key).getD ⟨0, Fin.elim0⟩

/-- Every actual source word of the prepared contraction fits in the stated
multiple of an input wire bound that includes one extra bit per wire. -/
@[expose] def BoundsFieldWidths (eval : PreparedContraction N M first A) (growth : ℕ) : Prop :=
  ∀ W, 0 < W → (∀ e, N.width e + 1 ≤ W) → ∀ v h bits key,
    (eval.sourceWord v h bits key).1 ≤ growth * W

/-- The identity prepares only empty source words. -/
theorem boundsFieldWidths_identity (N : WidthNetwork src dst K) (A : V → Type) :
    (identity N A).BoundsFieldWidths 1 := by
  intro width _ _ v hidden bits key
  exact Nat.zero_le (1 * width)

namespace BoundsFieldWidths

/-- Renaming a prepared key may discard its word, which has width zero. -/
theorem rekey {eval : PreparedContraction N M first A} {growth : ℕ}
    (bounds : eval.BoundsFieldWidths growth) {A' : W → Type}
    (keys : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) :
    (eval.rekey keys decode).BoundsFieldWidths growth := by
  intro width hWidth hInput v hidden bits key
  unfold sourceWord
  simp only [PreparedContraction.rekey]
  cases decode v key with
  | none => exact Nat.zero_le _
  | some k => exact bounds width hWidth hInput v hidden bits k

/-- The bound is invariant under equality of the actual numbered output network. -/
theorem castOutput {eval : PreparedContraction N M first A} {growth : ℕ}
    (bounds : eval.BoundsFieldWidths growth) {M' : WidthNetwork midSrc midDst K} (eq : M = M') :
    (eq ▸ eval : PreparedContraction N M' first A).BoundsFieldWidths growth := by
  cases eq
  exact bounds

variable [Finite W]

/-- The decoder chooses which stage supplies the word. The kernel history bounds the
middle wires needed to apply the later bound. -/
theorem append {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
    {firstGrowth lastGrowth : ℕ} (firstWidths : a.BoundsFieldWidths firstGrowth)
    (lastWidths : b.BoundsFieldWidths lastGrowth)
    (kernel : KernelWidthHistory N.width M.width firstGrowth) (positive : 0 < lastGrowth)
    (keys : ∀ v (u : {u // last u = v}), A u.val → B v)
    (decode : ∀ v, B v → Option ((u : {u // last u = v}) × A u.val)) :
    (a.append b keys decode).BoundsFieldWidths (lastGrowth * firstGrowth) := by
  intro width hWidth hInput v hidden bits key
  have middle : ∀ e, M.width e + 1 ≤ firstGrowth * width := (kernel.bounds width hWidth hInput).1
  unfold sourceWord
  simp only [PreparedContraction.append]
  rw [Nat.mul_assoc]
  cases decode v key with
  | none =>
    exact lastWidths (firstGrowth * width) (Nat.mul_pos kernel.growth_pos hWidth) middle
      v hidden.1 bits key
  | some record =>
    obtain ⟨u, earlier⟩ := record
    exact (firstWidths width hWidth hInput u.val (hidden.2 u)
      (b.oldAssignment v hidden.1 bits u) earlier).trans (Nat.le_mul_of_pos_left _ positive)

end BoundsFieldWidths

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
