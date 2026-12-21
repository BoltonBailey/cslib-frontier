/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkFields

/-!
# Numbering the physical degree refresh

The block index contains the old base vertex and the suffix lane. An old dart
also records its outgoing slot and source port. The restored darts number the
three kinds of physical slots directly on the new level.

## Main definitions

* `RefreshNumbering.bundleCoordinates` groups the old base and suffix into one block.
* `RefreshNumbering.base` and `RefreshNumbering.arrival` route the block and port.
* `RefreshNumbering.input` splits the old lane into a port and suffix.
* `RefreshNumbering.output` sends physical slots to numbered darts of the refreshed level.
* `RefreshNumbering.nodes_trans` identifies the numbering transition with `vertices`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap BitString

variable {n p r d₀ pad : ℕ} {D : Type}

/-- Designate external bundles by the old base, suffix, and outgoing slot. -/
def bundleCoordinates : (Fin n × Fin (2 ^ p)) × BitString r ≃
    (Fin n × BitString r) × Fin (2 ^ p) where
  toFun := fun ((x, k), g) => ((x, g), k)
  invFun := fun ((x, g), k) => ((x, k), g)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable (L : Level n (2 ^ p) (p + r))

/-- A bundle follows the old base dart and the translation on its suffix. -/
def base : Equiv.Perm ((Fin n × BitString r) × Fin (2 ^ p)) :=
  bundleCoordinates.permCongr
    (Equiv.prodShear L.base fun a => Equiv.addRight (sndBits (L.shift a)))

/-- Each old port arrives by the translation on the consumed prefix. -/
def arrival : (Fin n × BitString r) × Fin (2 ^ p) → Equiv.Perm (Fin (2 ^ p))
  | ((x, _), k) => numberedTranslation (fstBits (L.shift (x, k)))

/-- Read the split old graph on which old individual wires are bundled. -/
def input : Numbering site (site ∘ L.route) oldSite (oldTarget (base L) (arrival L)) where
  nodes := ((Equiv.refl (Fin n)).prodCongr (portSplit p r)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans bundleCoordinates)
  edges := ((Equiv.refl _).prodCongr (portSplit p r)).trans {
    toFun := fun ((x, k), j, g) => (((x, g), k), j)
    invFun := fun (((x, g), k), j) => ((x, k), j, g)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  source_eq := fun _ => rfl
  target_eq := by
    rintro ⟨a, g⟩
    exact congrArg (fun x => (((L.base a).1, x.2), x.1)) (portSplit_add g (L.shift a)).symm

/-- Number the physically restored graph, including every cyclic padding dart. -/
def output (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
    Numbering Prod.fst (Prod.fst ∘ PortRefresh.route (base L) ports (finRotate _) pad)
      site (site ∘ (L.refresh ports hn nl slots).route) where
  nodes := bundleCoordinates.symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _))
  edges := (bundleCoordinates.symm.prodCongr (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
    ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans <|
    (Equiv.prodAssoc _ _ _).symm.trans <|
      (finProdFinEquiv.prodCongr slots).prodCongr (Equiv.refl _)
  source_eq := fun _ => rfl
  target_eq := by
    rintro ⟨⟨⟨x, g⟩, j⟩, a⟩
    change site ((L.refresh ports hn nl slots).route
      (((finProdFinEquiv.prodCongr slots).prodCongr (Equiv.refl _)) (((x, j), a), g))) = _
    rw [L.refresh_route]
    rcases a with _ | i | t
    · rfl
    · change (finProdFinEquiv (x, (ports.rot (j, i)).1), g + 0) =
        (finProdFinEquiv (x, (ports.rot (j, i)).1), g)
      rw [add_zero]
    · change (finProdFinEquiv (x, finRotate _ j), g + 0) =
        (finProdFinEquiv (x, finRotate _ j), g)
      rw [add_zero]

/-- Move the reserved port into the base index without changing the suffix. -/
def vertices (n p r : ℕ) :
    Fin n × BitString (p + r) ≃ Fin (n * 2 ^ p) × BitString r :=
  ((Equiv.refl (Fin n)).prodCongr (portSplit p r)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _)))

/-- The physical input and output numberings induce exactly this position map. -/
theorem nodes_trans {n p r d₀ pad : ℕ} {D : Type}
    (A : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀) :
    (input A).nodes.trans (output A ports hn nl slots).nodes = vertices n p r := by
  ext x <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
