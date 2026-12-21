/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryForbiddenRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Recovering the child base graph from a full routing table

The lane-zero slice of the routed dart array determines the target, displacement and
inverse base tables needed by the next shrinking step. The source and destination base
numbers are permutations of the same finite interval.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open ShrinkVertexStep

namespace Level

variable {n d r : ℕ} (B : Level n d r)

/-- Base permutation in the ordinal order used by graph memory. -/
def baseOrd : Equiv.Perm (Fin (n * d)) :=
  (finProdFinEquiv.symm.trans B.base).trans finProdFinEquiv

/-- Numerical value of the routed lane-zero dart. -/
def routedZero (i : Fin (n * d)) : ℕ :=
  (arcNumber _ _ _ (B.route (finProdFinEquiv.symm i, 0))).val

/-- The lane-zero dart of a base row lies at exactly the base ordinal times the lane count. -/
theorem arcNumber_zero (i : Fin (n * d)) :
    (arcNumber n d r (finProdFinEquiv.symm i, 0)).val = i.val * 2 ^ r := by
  change (BitString.equivFin r (fun _ => false)).val + 2 ^ r *
    (finProdFinEquiv (finProdFinEquiv.symm i)).val = _
  rw [BitString.val_equivFin_false, Equiv.apply_symm_apply, Nat.zero_add, Nat.mul_comm]

/-- Decoding the routed lane-zero dart gives the complete destination base and the shift. -/
theorem routedZero_decode (i : Fin (n * d)) :
    B.routedZero i / 2 ^ r = (B.baseOrd i).val ∧
    B.routedZero i % 2 ^ r = (BitString.equivFin r (B.shift (finProdFinEquiv.symm i))).val := by
  let u := finProdFinEquiv.symm i
  let pair := (finProdFinEquiv (B.base u), BitString.equivFin r (0 + B.shift u))
  refine ⟨finProdFinEquiv_val_div pair, (finProdFinEquiv_val_mod pair).trans ?_⟩
  simp only [pair, u, zero_add]

end Level

namespace ForbiddenRows

/-- Given the three extracted lanes, the next shrinking step receives its own required graph. -/
theorem graph_of_routedZero {n j r : ℕ} (B : Level n (2 ^ j) (shrinkBits j r)) (T : Arrays)
    (mem : ℕ → ℕ)
    (targets : ∀ i, mem (T.targets + i.val) = B.routedZero i / 2 ^ shrinkBits j r / 2 ^ j)
    (shifts : ∀ i, mem (T.shifts + i.val) = B.routedZero i % 2 ^ shrinkBits j r)
    (back : ∀ i, mem (T.inverse + (B.baseOrd i).val) = i.val) : Graph B T mem := by
  let ordinal (a : Fin n × Fin (2 ^ j)) := finProdFinEquiv a
  have index (v : Fin n) (h : Fin (2 ^ j)) : (ordinal (v, h)).val = v.val * 2 ^ j + h.val := by
    change h.val + 2 ^ j * v.val = _
    ac_rfl
  constructor
  · intro v h
    rw [← index, targets, (B.routedZero_decode _).1]
    change (finProdFinEquiv (B.base (finProdFinEquiv.symm (finProdFinEquiv (v, h))))).val /
      2 ^ j = _
    rw [Equiv.symm_apply_apply]
    exact finProdFinEquiv_val_div (B.base (v, h))
  · intro v h
    rw [← index, shifts, (B.routedZero_decode _).2]
    simp only [ordinal, Equiv.symm_apply_apply]
  · intro v h
    let a := B.base.symm (v, h)
    have arrive : B.baseOrd (ordinal a) = ordinal (v, h) := by
      simp [Level.baseOrd, ordinal, a]
    have stored := back (ordinal a)
    rw [arrive, index] at stored
    exact stored.trans (index a.1 a.2)

end ForbiddenRows

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
