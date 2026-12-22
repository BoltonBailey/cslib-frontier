/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims

/-!
# Counting tapes for a width network

`value_eq_pubCleanTally` replaces a sum over edge assignments by a sum over
publicly admitted tapes. Extra tapes are harmless when some vertex gives
every claim count zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.WidthNetwork

open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

/-- Suppose clean tapes represent edge assignments uniquely and the tensor
entries there expand over claims. It suffices to check cleanliness on the
joint support of the vertex counts among publicly admitted tapes. -/
theorem value_eq_pubCleanTally {R V E Rec : Type} [CommSemiring R] [Fintype V] [DecidableEq V]
    [Finite E] [Fintype Rec] {src dst : E → V} (M : WidthNetwork src dst R)
    {scalars digits : ℕ} (scalar : Fin scalars → R)
    (outside : Rec → (e : E) → BitString (M.width e)) (clean : Rec → Prop)
    (onto : Function.Bijective fun rec : {rec // clean rec} => outside rec.val)
    (pub : Rec → Prop) [DecidablePred pub] (pub_of_clean : ∀ rec, clean rec → pub rec)
    (count : V → Rec → Claim scalars digits → ℕ)
    (expand : ∀ u rec, clean rec → M.tensor u (outside rec) =
      ∑ claim, (count u rec claim : R) * ∏ i, scalar i ^ (claim i).val)
    (support : ∀ rec, pub rec → (∀ u, ∃ claim, count u rec claim ≠ 0) → clean rec) :
    M.value = ∑ rec, if pub rec then ∑ claims : V → Claim scalars digits,
      (∏ u, (count u rec (claims u) : R)) * ∏ i, scalar i ^ ∑ u, (claims u i).val
    else 0 := by
  classical
  let : Fintype E := Fintype.ofFinite E
  rw [value_eq_evaluate, evaluate]
  rw [← Equiv.sum_comp (Equiv.ofBijective _ onto)]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · -- Outside the clean tapes, a failed local check kills the whole product.
    intro rec hbad
    split_ifs with passed
    · have dirty : ¬ clean rec := fun h => hbad ⟨⟨rec, h⟩, rfl⟩
      obtain ⟨u, hu⟩ := not_forall.mp (mt (support rec passed) dirty)
      refine Finset.sum_eq_zero fun claims _ => ?_
      have zero : count u rec (claims u) = 0 := not_ne_iff.mp fun hn => hu ⟨claims u, hn⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (by rw [zero, Nat.cast_zero]), zero_mul]
    · rfl
  · intro rec
    rw [ite_eq_left (pub_of_clean _ rec.property),
      ← prod_sum_claim_eq_sum_prod scalar fun u claim => (count u rec.val claim : R)]
    exact Finset.prod_congr rfl fun u _ => expand u rec.val rec.property

end Cslib.Circuits.Frontier.ShrinkPacking.WidthNetwork
