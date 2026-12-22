/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
public import CslibFrontier.Foundations.Data.BitString.FieldTape

/-!
# Clean directory tapes for numbered arcs

A directory supplies one width per departing arc. Once the source checks
fix those widths, the public size and zero-tail test gives exactly one
representation of each assignment on the packed payload.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape

open BitString

variable {n d r q size : ℕ}

/-- Directory words indexed by arcs, followed by a packed payload of public capacity. -/
abbrev Rec (n d r q size : ℕ) := (Arc n d r → BitString q) × BitString size

/-- The width announced by the little-endian directory entry. -/
@[expose] def width (rec : Rec n d r q size) (e : Arc n d r) : ℕ :=
  (equivFin q (rec.1 e)).val

/-- Pack the words in the level's global arc order. -/
@[expose] def layout (w : Arc n d r → ℕ) : FieldTape (Arc n d r) (n * d * 2 ^ r) :=
  ⟨ShrinkVertexStep.arcNumber n d r, w⟩

/-- The public capacity test also excludes nonzero padding. -/
@[expose] def PubOK (rec : Rec n d r q size) : Prop :=
  let total := (layout (width rec)).extent
  total ≤ size ∧ ∀ i : Fin size, total ≤ i.val → rec.2 i = false

instance (rec : Rec n d r q size) : Decidable (PubOK rec) := by
  unfold PubOK
  infer_instance

/-- The directory announces the required widths and the public test succeeds. -/
@[expose] def Clean (w : Arc n d r → ℕ) (rec : Rec n d r q size) : Prop :=
  width rec = w ∧ PubOK rec

/-- Checking only departures suffices since each arc has exactly one source. -/
theorem clean_of_sources {w : Arc n d r → ℕ} {rec : Rec n d r q size} (pub : PubOK rec)
    (sources : ∀ (x : Fin n × BitString r) (k : Fin d),
      width rec ((x.1, k), x.2) = w ((x.1, k), x.2)) :
    Clean w rec :=
  ⟨funext fun ⟨⟨x, k⟩, g⟩ => sources (x, g) k, pub⟩

/-- Removing the unique directory and zero tail counts each arc assignment exactly once. -/
theorem clean_bijective {w : Arc n d r → ℕ} (hq : ∀ e, w e < 2 ^ q)
    (fits : (layout w).extent ≤ size) :
    Function.Bijective fun rec : {rec : Rec n d r q size // Clean w rec} =>
      (layout w).unpackPrefix fits rec.val.2 := by
  have tail (rec : Rec n d r q size) (clean : Clean w rec) (i : Fin size)
      (hi : (layout w).extent ≤ i.val) : rec.2 i = false :=
    clean.2.2 i (by rwa [clean.1])
  have onto := (layout w).unpackPrefix_bijective fits
  refine ⟨fun a b same => ?_, fun bits => ?_⟩
  · have h2 : a.val.2 = b.val.2 := congrArg Subtype.val
      (onto.1 (a₁ := ⟨a.val.2, tail a.val a.property⟩) (a₂ := ⟨b.val.2, tail b.val b.property⟩)
        same)
    have h1 : a.val.1 = b.val.1 := funext fun e =>
      (equivFin q).injective (Fin.ext (congrFun (a.property.1.trans b.property.1.symm) e))
    exact Subtype.ext (Prod.ext h1 h2)
  · obtain ⟨⟨word, hword⟩, hbits⟩ := onto.2 bits
    let dir := fun e => (equivFin q).symm ⟨w e, hq e⟩
    have hw : width (dir, word) = w := by
      funext e
      simp only [width, dir, Equiv.apply_symm_apply]
    refine ⟨⟨(dir, word), hw, ?_⟩, hbits⟩
    unfold PubOK
    rw [hw]
    exact ⟨fits, hword⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.DirectoryTape
