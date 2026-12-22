/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering

/-!
# Lane translations across refresh

The port bits belong to the restored vertex number. Translating only
the remaining bits commutes with this reindexing and with the bundle
permutation, leaving the arrival port permutation unchanged.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open BitString

/-- A remaining lane above the port bits, with zero port bits. -/
@[expose] def refreshLaneEmbed (p r : ℕ) (t : BitString r) : BitString (p + r) :=
  Fin.append 0 t

private theorem numberedTranslation_zero {p : ℕ} (k : Fin (2 ^ p)) :
    numberedTranslation 0 k = k := by
  simp [numberedTranslation]

/-- Adding an embedded remaining lane translates the remaining lane of the port split. -/
theorem portSplit_symm_add_embed {p r : ℕ} (k : Fin (2 ^ p)) (g t : BitString r) :
    (portSplit p r).symm (k, g + t) = (portSplit p r).symm (k, g) + refreshLaneEmbed p r t := by
  apply (portSplit p r).injective
  rw [Equiv.apply_symm_apply, portSplit_add, Equiv.apply_symm_apply]
  simp [refreshLaneEmbed, numberedTranslation_zero]

variable {n p r : ℕ} (L : Level n (2 ^ p) (p + r)) (t : BitString r)

/-- **The original position of a translate** is the translate of the original position, by the
lane placed above the port bits. -/
theorem vertices_symm_shiftNum (v : Fin (n * 2 ^ p) × BitString r) :
    (vertices n p r).symm (shiftNum t v) =
      shiftNum (refreshLaneEmbed p r t) ((vertices n p r).symm v) :=
  Prod.ext rfl (portSplit_symm_add_embed _ _ _)

/-- The refresh placement commutes with translation. -/
theorem vertices_shiftNum (u : Fin n × BitString (p + r)) :
    vertices n p r (shiftNum (refreshLaneEmbed p r t) u) =
      shiftNum t (vertices n p r u) :=
  (vertices n p r).symm.injective (by
    rw [Equiv.symm_apply_apply, vertices_symm_shiftNum, Equiv.symm_apply_apply])

/-- The bundle base of a translated region. -/
theorem base_shiftNum (z : (Fin n × BitString r) × Fin (2 ^ p)) :
    base L (shiftNum t z.1, z.2) = (shiftNum t (base L z).1, (base L z).2) :=
  Prod.ext (Prod.ext rfl (add_right_comm ..)) rfl

theorem base_symm_shiftNum (z : (Fin n × BitString r) × Fin (2 ^ p)) :
    (base L).symm (shiftNum t z.1, z.2) =
      (shiftNum t ((base L).symm z).1, ((base L).symm z).2) :=
  (base L).injective (by rw [Equiv.apply_symm_apply, base_shiftNum, Equiv.apply_symm_apply])

theorem arrival_shiftNum (z : (Fin n × BitString r) × Fin (2 ^ p)) :
    arrival L (shiftNum t z.1, z.2) = arrival L z := rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
