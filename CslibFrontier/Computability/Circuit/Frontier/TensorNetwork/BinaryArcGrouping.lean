/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcBundles
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Fixed-stride lists of directed arcs per physical shrinking bundle

The geometric classification partitions all actual arcs into thick–thick and
motif fibers. Each key gets one quarter-bundle of the first kind and three
of the second. The sorting input consists only of an arc ordinal and a key.

## Main results

* `arcRecord_group` identifies the physical record with its geometric key.
* `card_arcGroup` gives the exact stride between keys.
* `relativeTicket_eq` recovers the comparison index from the two stored words.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Total number of old numbered darts. -/
abbrev arcCount (n j r : ℕ) := n * 2 ^ j * 2 ^ shrinkBits j r
/-- Total number of physical bundle keys. -/
abbrev bundleCount (n j r : ℕ) := n * 2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ r

/-- Source-relative comparison key from the two integers stored by the native bundle sorter. -/
def relativeTicket (j r arc bundle : ℕ) : ℕ :=
  let c := 2 * 2 ^ j + 1
  let k := tagBits (2 ^ j)
  let width := 2 ^ shrinkBits j r
  let word := arc % width
  relativeWord j r (arc / width) (window word 0 c) (window word c j)
    (window word (c + j) k) (window word (c + j + k) r) (bundle % 2 ^ r)

/-- The stored bundle key and original arc ordinal suffice to compare physical wires. -/
theorem relativeTicket_eq (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j)) (a : Fin n × Fin (2 ^ j)) (x : BitString (shrinkBits j r)) :
    relativeTicket j r (arcNumber _ _ _ (a, x)) (bundleNumber n j r b) =
      relativeArcNumber n j r (bundleLane b) (a, readShrinkLane j r x) := by
  obtain ⟨edge, tag, lane⟩ := b
  have arc : (arcNumber _ _ _ (a, x)).val / 2 ^ shrinkBits j r = (finProdFinEquiv a).val :=
    finProdFinEquiv_val_div (finProdFinEquiv a, BitString.equivFin _ x)
  have word : (arcNumber _ _ _ (a, x)).val % 2 ^ shrinkBits j r = (BitString.equivFin _ x).val :=
    finProdFinEquiv_val_mod (finProdFinEquiv a, BitString.equivFin _ x)
  have bundle : (bundleNumber n j r (edge, tag, lane)).val % 2 ^ r =
      (BitString.equivFin _ lane).val := by
    apply finProdFinEquiv_val_mod
  obtain ⟨_, slot, t, rest⟩ := bundle_coordinates x 0
  have h := relativeArcNumber_word lane a (readShrinkLane j r x).1
    (readShrinkLane j r x).2.1 (readShrinkLane j r x).2.2.1 (readShrinkLane j r x).2.2.2
  simp only [bundleLane]
  rw [h, relativeTicket, bundle]
  dsimp only
  rw [arc, word, ← slot, ← t, ← rest, ← mask_window]
  rfl

/-- Each old arc occurs in exactly one class. -/
def splitClass :
    step.geometry.Heavy ⊕ step.geometry.Motif ≃ Fin (arcCount n j r) :=
  let G := step.geometry
  let part (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :=
    G.thick e = true ∧ G.thick (G.move e) = true
  let rest := Equiv.subtypeEquivRight (p := fun e => G.thick e = false ∨ G.thick (G.move e) = false)
    (q := fun e => ¬part e) (fun e => by
      unfold part
      cases G.thick e <;> cases G.thick (G.move e) <;> decide)
  let unsplit := (Equiv.refl _).prodCongr (readShrinkLane j r).symm
  (((Equiv.refl _).sumCongr rest).trans (Equiv.sumCompl part)).trans
    (unsplit.trans (arcNumber _ _ _))

/-- The common bundle key of the two classes. -/
def arcGroup (i : Fin (arcCount n j r)) :
    Fin (bundleCount n j r) :=
  bundleNumber _ _ _ (Sum.elim step.geometry.heavyBundle step.geometry.assignedBundle
    (step.splitClass.symm i))

/-- The physical word query gives the actual sorting key for every input arc. -/
theorem arcRecord_group (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r)) :
    (step.arcRecord a b).2 = (step.arcGroup (arcNumber n _ _ (a, b))).val := by
  let G := step.geometry
  let e := splitDart a b
  obtain ⟨heavy, motif⟩ := step.arcRecord_spec a b
  have back : arcNumber n _ _ (a, (readShrinkLane j r).symm (readShrinkLane j r b)) =
      arcNumber n _ _ (a, b) := by rw [Equiv.symm_apply_apply]
  by_cases h : G.thick e = true ∧ G.thick (G.move e) = true
  · have raw : step.splitClass (.inl ⟨e, h⟩) = arcNumber n _ _ (a, b) := back
    rw [← raw, arcGroup, Equiv.symm_apply_apply, Sum.elim_inl]
    exact congrArg Prod.snd (heavy h)
  · have hm : G.thick e = false ∨ G.thick (G.move e) = false :=
      (not_and_or.mp h).imp Bool.eq_false_iff.mpr Bool.eq_false_iff.mpr
    have raw : step.splitClass (.inr ⟨e, hm⟩) = arcNumber n _ _ (a, b) := back
    rw [← raw, arcGroup, Equiv.symm_apply_apply, Sum.elim_inr]
    exact congrArg Prod.snd (motif hm)

/-- The fiber at a numbered key splits into the heavy and motif fibers of that bundle. -/
def arcGroupFiber (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j)) :
    {i // step.arcGroup i = bundleNumber n j r b} ≃
      {a // step.geometry.heavyBundle a = b} ⊕ {a // step.geometry.assignedBundle a = b} :=
  let group := Sum.elim step.geometry.heavyBundle step.geometry.assignedBundle
  let fiber : {u // step.arcGroup u = bundleNumber n j r b} ≃ {e // group e = b} :=
    Equiv.subtypeEquiv step.splitClass.symm (fun _ => (bundleNumber n j r).injective.eq_iff)
  fiber.trans Equiv.subtypeSum

/-- Exactly one thick–thick quarter and three CD quarters are emitted at each key. -/
theorem card_arcGroup (v : Fin (bundleCount n j r)) :
    Nat.card {i // step.arcGroup i = v} = 4 * quarter (2 ^ j) := by
  obtain ⟨b, rfl⟩ := (bundleNumber n j r).surjective v
  rw [Nat.card_congr (step.arcGroupFiber b), Nat.card_sum]
  rw [step.geometry.card_heavyBundle, step.geometry.card_assignedBundle]
  change quarter (2 ^ j) + 3 * quarter (2 ^ j) = 4 * quarter (2 ^ j)
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
