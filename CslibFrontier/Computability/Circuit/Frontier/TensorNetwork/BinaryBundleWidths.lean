/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOrderedBundleTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking

/-!
# Reading the physical widths in a weighted shrinking bundle

The first quarter of the ordered arc list supplies the concatenated AB wires.
The remaining three quarters give the CD wires in their paired piece order.
The addressed widths come from the actual input network at numbered arcs.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout Cslib.ForMathlib.Fin

variable {K : Type*} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Q" => quarter (2 ^ j)
local notation "Bundles" => Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)

private theorem orderedAt_val (b : Bundles) (i : Fin (Q + 3 * Q)) :
    ((step.orderedAt (bundleNumber n j r b))
      (i.cast (by unfold bundleStride; omega))).val =
      (step.orderedBundle b i).val :=
  congrArg (fun b' => (step.orderedBundle b' i).val) ((bundleNumber n j r).symm_apply_apply b)

/-- Reading either part of the physical bundle gives the original arc ordinal. -/
theorem orderedAt_ordinal (b : Bundles) (x : Fin Q ⊕ Fin (3 * Q)) :
    let O := relativeBundleOrder step.geometry
    (step.orderedAt (bundleNumber n j r b)
      ((finSumFinEquiv x).cast (by unfold bundleStride; omega))).val =
      arcNumber n _ _ (step.inputNumbering.edges.symm (Sum.elim (O.abArc b) (O.cdArc b) x)) := by
  dsimp only
  rw [step.orderedAt_val b (finSumFinEquiv x), step.orderedBundle_val]
  generalize relativeBundleOrder step.geometry = O
  cases x <;> rfl

/-- A two-read width lookup follows the original ordinal stored in the bundle list. -/
def widthAt (mem : ℕ → ℕ) (widths list i : ℕ) := mem (widths + mem (list + i))

/-- The two parts of the physical list give exactly the input widths in the selected
bundle order, including arbitrary lane-dependent widths. -/
private theorem widthAt_spec (N : A.Network K) (b : Bundles) (mem : ℕ → ℕ) (table widths : ℕ)
    (stored : ∀ i : Fin (bundleStride j),
      mem (table + ((bundleNumber n j r b).val * bundleStride j + i.val)) =
        (step.orderedAt (bundleNumber n j r b) i).val.val)
    (inputs : ∀ u : Fin (arcCount n j r),
      mem (widths + u.val) = N.width ((arcNumber n _ _).symm u)) :
    let start := table + (bundleNumber n j r b).val * bundleStride j
    let O := relativeBundleOrder step.geometry
    (∀ i : Fin Q, widthAt mem widths start i.val = (step.inputNetwork N).width (O.abArc b i)) ∧
      ∀ i : Fin (3 * Q), widthAt mem widths start (Q + i.val) =
        (step.inputNetwork N).width (O.cdArc b i) := by
  intro start O
  have read (x : Fin Q ⊕ Fin (3 * Q)) :
      widthAt mem widths start (finSumFinEquiv x).val =
        (step.inputNetwork N).width (Sum.elim (O.abArc b) (O.cdArc b) x) := by
    let a : Fin (bundleStride j) := (finSumFinEquiv x).cast
      (by unfold bundleStride; omega)
    rw [widthAt, show start + (finSumFinEquiv x).val =
      table + ((bundleNumber n j r b).val * bundleStride j + a.val) from Nat.add_assoc ..,
      stored a, inputs, step.orderedAt_ordinal b x, Equiv.symm_apply_apply]
    rfl
  exact ⟨fun i => read (.inl i), fun i => read (.inr i)⟩

/-- Total heavy width as read from the physical list. -/
def heavyWidth (mem : ℕ → ℕ) (widths list q : ℕ) :=
  ∑ i : Fin q, widthAt mem widths list i.val

/-- Both physical demand widths of the actual paired motif, computed from the ordered tape. -/
theorem demandWidths_read (N : A.Network K) (b : Bundles) (mem : ℕ → ℕ) (table widths : ℕ)
    (stored : ∀ i : Fin (bundleStride j),
      mem (table + ((bundleNumber n j r b).val * bundleStride j + i.val)) =
        (step.orderedAt (bundleNumber n j r b) i).val.val)
    (inputs : ∀ u : Fin (arcCount n j r),
      mem (widths + u.val) = N.width ((arcNumber n _ _).symm u))
    (i : Fin (3 * Q)) :
    let start := table + (bundleNumber n j r b).val * bundleStride j
    let mass := heavyWidth mem widths start Q
    let O := relativeBundleOrder step.geometry
    let m := O.motifOrder (b, i)
    O.demandAt (step.inputNetwork N).width m .ab = balancedBlockSize mass (3 * Q) i ∧
      O.demandAt (step.inputNetwork N).width m .cd = widthAt mem widths start (Q + i.val) := by
  intro start mass O m
  obtain ⟨thick, cd⟩ := step.widthAt_spec N b mem table widths stored inputs
  have sum : mass = ∑ k : Fin Q, (step.inputNetwork N).width (O.abArc b k) :=
    Finset.sum_congr rfl (fun k _ => thick k)
  simp only [m, BundleOrder.demandAt, Equiv.symm_apply_apply]
  exact ⟨congrArg (fun a => balancedBlockSize a (3 * Q) i) sum.symm, (cd i).symm⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
