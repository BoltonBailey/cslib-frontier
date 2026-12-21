/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnerQuery
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOldWireKernel
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ZModTwo.Binary

/-!
# Classifying and indexing actual arcs in a shrinking pass

The two endpoint color bits decide whether a directed arc is a thick–thick wire
or a CD motif. In the latter case the first thin endpoint chooses the bundle
using its consumed slot, its adjusted tag and its surviving lane.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open BitString Geometry

/-- Index a bundle by its original arc, source tag and surviving source lane. -/
def bundleNumber (n j r : ℕ) :
    Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j) ≃
      Fin ((n * 2 ^ j * 2 ^ tagBits (2 ^ j)) * 2 ^ r) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((finProdFinEquiv.prodCongr (zmodEquivFin _)).trans finProdFinEquiv).prodCongr
      (equivFin r) |>.trans finProdFinEquiv)

/-- The tag and residual lane occupy the low digits of the bundle number. -/
def packBundle (j r v slot tag rest : ℕ) : ℕ :=
  rest + 2 ^ r * (tag + 2 ^ tagBits (2 ^ j) * (slot + 2 ^ j * v))

/-- Bundle chosen by a thin endpoint, with all arguments in physical word order. -/
def thinBundleWord (j r v lane offset : ℕ) : ℕ :=
  let d := 2 ^ j
  let k := tagBits d
  let low := 2 * d + 1 + j
  packBundle j r v (slotKey j lane) (window lane low k ^^^ offset) (window lane (low + k) r)

/-- The Boolean is true exactly for a thick–thick arc. A thin source takes precedence
when both endpoints are thin. -/
def arcBundleWord (j r v i lane dest shift srcColor dstColor srcOffset dstOffset : ℕ) : Bool × ℕ :=
  let d := 2 ^ j
  let k := tagBits d
  let low := 2 * d + 1 + j
  let remote := lane ^^^ shift
  if lane.testBit srcColor then
    if remote.testBit dstColor then
      (true, packBundle j r v i (window lane low k) (window lane (low + k) r))
    else (false, thinBundleWord j r dest remote dstOffset)
  else (false, thinBundleWord j r v lane srcOffset)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Split the original numbered arc into the coordinates of the shrinking geometry. -/
abbrev splitDart (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r)) :=
  (a, readShrinkLane j r b)

/-- Read the numeric record for an actual directed arc. -/
def arcRecord (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r)) : Bool × ℕ :=
  let v := a.1
  let dest := (A.base a).1
  arcBundleWord j r v.val a.2.val (equivFin _ b).val dest.val (equivFin _ (A.shift a)).val
    (step.geometry.color v).val (step.geometry.color dest).val
    (zmodEquivFin _ (step.geometry.offset v)).val (zmodEquivFin _ (step.geometry.offset dest)).val

private theorem thin_word (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r)) :
    (bundleNumber n j r (step.geometry.key (splitDart a b))).val =
      thinBundleWord j r a.1.val (equivFin _ b).val
        (zmodEquivFin _ (step.geometry.offset a.1)).val := by
  obtain ⟨_, slot, tag, rest⟩ := bundle_coordinates b (step.geometry.color a.1)
  change (readShrinkLane j r b).2.1.val = _ at slot
  change (zmodEquivFin _ (readShrinkLane j r b).2.2.1).val = _ at tag
  change (equivFin _ (readShrinkLane j r b).2.2.2).val = _ at rest
  change packBundle _ _ _ (readShrinkLane j r b).2.1.val
    (zmodEquivFin _ ((readShrinkLane j r b).2.2.1 + step.geometry.offset a.1)).val
    (equivFin _ (readShrinkLane j r b).2.2.2).val = _
  rw [val_zmodEquivFin_add, slot, tag, rest]
  rfl

private theorem heavy_word (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r)) :
    (bundleNumber n j r (atThickBundle (splitDart a b)).1).val =
      packBundle j r a.1.val a.2.val
        (window (equivFin _ b).val (2 * 2 ^ j + 1 + j) (tagBits (2 ^ j)))
        (window (equivFin _ b).val (2 * 2 ^ j + 1 + j + tagBits (2 ^ j)) r) := by
  obtain ⟨_, _, tag, rest⟩ := bundle_coordinates b 0
  change (zmodEquivFin _ (readShrinkLane j r b).2.2.1).val = _ at tag
  change (equivFin _ (readShrinkLane j r b).2.2.2).val = _ at rest
  change packBundle _ _ _ _ (zmodEquivFin _ (readShrinkLane j r b).2.2.1).val
    (equivFin _ (readShrinkLane j r b).2.2.2).val = _
  rw [tag, rest]
  rfl

private theorem thick_word (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r)) :
    step.geometry.thick (splitDart a b) =
      (equivFin _ b).val.testBit (step.geometry.color a.1).val :=
  (bundle_coordinates b (step.geometry.color a.1)).1

/-- The computed record agrees with the two physical fibers used by the contraction. -/
theorem arcRecord_spec (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r)) :
    let e := splitDart a b
    let G := step.geometry
    (∀ h : G.thick e = true ∧ G.thick (G.move e) = true,
      step.arcRecord a b = (true, (bundleNumber _ _ _ (G.heavyBundle ⟨e, h⟩)).val)) ∧
    ∀ h : G.thick e = false ∨ G.thick (G.move e) = false,
      step.arcRecord a b = (false, (bundleNumber _ _ _ (G.assignedBundle ⟨e, h⟩)).val) := by
  intro e G
  have moved : G.move e = splitDart (A.base a) (b + A.shift a) := step.inputRoute a b
  have src := step.thick_word a b
  have dst := step.thick_word (A.base a) (b + A.shift a)
  rw [val_equivFin_add] at dst
  have eq := step.thin_word (A.base a) (b + A.shift a)
  rw [val_equivFin_add] at eq
  constructor
  · rintro ⟨hs, hd⟩
    rw [moved] at hd
    have hs' := src.symm.trans hs
    have hd' := dst.symm.trans hd
    simp only [arcRecord, arcBundleWord, hs', hd', ↓reduceIte, heavyBundle]
    exact congrArg (Prod.mk true) (heavy_word a b).symm
  · intro hm
    unfold arcRecord arcBundleWord assignedBundle thinEnd
    cases hs : G.thick e with
    | false =>
      have hs' := src.symm.trans hs
      simp only [hs', Bool.false_eq_true, ↓reduceIte]
      exact congrArg (Prod.mk false) (step.thin_word a b).symm
    | true =>
      have hd := hm.resolve_left (by simp [hs])
      rw [moved] at hd
      have hd' := dst.symm.trans hd
      have hs' := src.symm.trans hs
      simp only [hs', hd', Bool.false_eq_true, ↓reduceIte, moved]
      exact congrArg (Prod.mk false) eq.symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
