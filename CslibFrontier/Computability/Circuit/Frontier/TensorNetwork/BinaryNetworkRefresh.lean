/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkContraction

/-!
# Exact variable-width refresh on a numbered binary level

The restored vertex owns a single vertex of the incoming binary level. Evaluate a
selected refresh term by assembling the incident wires and passing the resulting
assignment back to that vertex.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open PortRefresh RotationMap Finset

namespace RefreshNumbering

variable {K D : Type} {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r)) (N : L.Network K)

/-- The bundle widths read from exactly the numbered incoming network. -/
def plan : BundlePlan (Fin n × BitString r) (2 ^ p) :=
  ⟨base L, arrival L, fun e j => ((input L).network N).width (e, j)⟩

variable [CommSemiring K]
  {ports : RotationMap (Fin (2 ^ p)) D} (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (t : (plan L N).PortTerm (G := ports) (K := K))

/-- A physical selected refresh term, installed on the actual numbered output. -/
noncomputable def termNetwork : (L.refresh ports hn nl slots).Network K :=
  (output L ports hn nl slots).network (t.networkFrom ((input L).network N) rfl)

/-- The sole original vertex owned by a restored port, using both numberings. -/
def original (v : Fin (n * 2 ^ p) × BitString r) :
    {u // vertices n p r u = v} :=
  ⟨(vertices n p r).symm v, (vertices n p r).apply_symm_apply v⟩

/-- Read the bundles and internal arcs of the selected term from a numbered assignment. -/
def incidentArguments (v : Fin (n * 2 ^ p) × BitString r)
    (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots t).width e)) :
    BundlePlan.PortArguments t ((output L ports hn nl slots).nodes.symm v) :=
  t.arguments _ ((Equiv.piCongrLeft' _ (output L ports hn nl slots).edges).symm bits)

/-- Join the selected physical half-wires into the original numbered assignment. -/
noncomputable def originalArguments (v : Fin (n * 2 ^ p) × BitString r)
    (h : (plan L N).Half ((output L ports hn nl slots).nodes.symm v)) :
    (e : Arc n (2 ^ p) (p + r)) → BitString (N.width e) :=
  letI := Classical.decEq (Fin n × BitString r)
  (Equiv.piCongrLeft' _ (input L).edges).symm ((plan L N).oldAssignment _ h)

variable (v : Fin (n * 2 ^ p) × BitString r)

/-- Evaluate the selected refresh term with a callback to its unique original vertex. -/
noncomputable def termEvaluation
    (old : {u // vertices n p r u = v} →
      ((e : Arc n (2 ^ p) (p + r)) → BitString (N.width e)) → K)
    (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots t).width e)) : K :=
  t.evaluateWith _ (incidentArguments L N hn nl slots t v bits)
    (fun h => old (original v) (originalArguments L N hn nl slots v h))

/-- Reading the actual old tensor gives the tensor of the numbered output network. -/
theorem termEvaluation_eq
    (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots t).width e)) :
    termEvaluation L N hn nl slots t v (fun u => N.tensor u.val) bits =
      (termNetwork L N hn nl slots t).tensor v bits := rfl

/-- Expand a restored tensor in the form used by a prepared contraction. Each hidden
assignment contributes one old tensor factor and one local map factor. -/
theorem tensor_eq_sum
    (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots t).width e)) :
    letI := Fintype.ofFinite ((plan L N).Half ((output L ports hn nl slots).nodes.symm v))
    letI := Fintype.ofFinite Unit
    letI := Fintype.ofFinite {u // vertices n p r u = v}
    (termNetwork L N hn nl slots t).tensor v bits =
      ∑ h : (plan L N).Half ((output L ports hn nl slots).nodes.symm v),
        (∏ u : {u // vertices n p r u = v},
          N.tensor u.val (originalArguments L N hn nl slots v h)) *
          ∏ _ : Unit, t.mapFactor _ h (incidentArguments L N hn nl slots t v bits) := by
  let : Unique {u // vertices n p r u = v} :=
    ⟨⟨original v⟩, fun u => Subtype.ext ((vertices n p r).eq_symm_apply.mpr u.property)⟩
  rw [← termEvaluation_eq]
  unfold termEvaluation BundlePlan.PortTerm.evaluateWith
  refine sum_congr (by ext h; simp only [mem_univ]) fun h _ => ?_
  simp only [Fintype.prod_unique]
  rfl

end RefreshNumbering

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
