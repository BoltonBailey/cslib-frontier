/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork

/-!
# The contraction before a port refresh

Each tensor reads its outgoing and incoming fields independently. Multiplication by the
equality indicators of the old wires forces a unique incoming assignment for every outgoing
one. The resulting sum gives the value of the original network, with no uniform-width
assumption on the old wires.

## Main results

* `BundlePlan.value_eq_sum_ties` rewrites the network contraction as a sum over half-wires.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset ShrinkPacking

variable {X K : Type*} [Fintype X] [DecidableEq X]
  {n : ℕ} (P : BundlePlan X n)

variable (tensor : (X × Fin n) →
  ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K)

/-- Product of the original local tensors on a family of independent half-wires. -/
@[expose] def oldProduct [CommMonoid K] (h : P.OutFields × P.InFields) : K :=
  ∏ v, P.oldCoefficient tensor v (P.halfAssignments h v)

omit [DecidableEq X] in
private theorem ties_diag [CommMonoidWithZero K] (out : P.OutFields) (inc : P.InFields) :
    (∏ e, ∏ j, tie (R := K) (P.arriving out e j) (inc e j)) =
      if P.arriving out = inc then 1 else 0 := by
  simp_rw [prod_tie (fun j => P.width _ ((P.arrival _).symm j))]
  exact (Fintype.prod_boole (p := fun e => P.arriving out e = inc e)).trans
    (if_congr funext_iff.symm rfl rfl)

/-- Replacing the old wires by independent fields joined by equality indicators preserves
the value of the network. The arrival permutation orders the incident bits at each port. -/
theorem value_eq_sum_ties [CommSemiring K]
    (locality : ∀ v a b,
      (∀ e, oldSite e = v ∨ oldTarget P.base P.arrival e = v → a e = b e) →
        tensor v a = tensor v b) :
    (WidthNetwork.mk (src := oldSite) (dst := oldTarget P.base P.arrival)
      (fun e => P.width e.1 e.2) tensor locality).value =
      ∑ h : P.OutFields × P.InFields, P.oldProduct tensor h *
        ∏ e, ∏ j, tie (R := K) (P.arriving h.1 e j) (h.2 e j) := by
  classical
  rw [WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate, Fintype.sum_prod_type]
  let e : ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) ≃ P.OutFields := {
    toFun := fun b e j => b (e, j)
    invFun := fun b e => b e.1 e.2
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun b => ?_
  simp_rw [P.ties_diag, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
  exact prod_congr rfl fun v _ => (P.oldCoefficient_shared tensor locality v (e b)).symm

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
