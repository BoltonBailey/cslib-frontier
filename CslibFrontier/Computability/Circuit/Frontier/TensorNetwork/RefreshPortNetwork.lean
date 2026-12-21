/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshBundleValue
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPortTemplate

/-!
# Contracting a single refresh term

Each block has a template and an assignment of widths to its internal arcs.
Each port multiplies its selected table entries by the old tensor and sums
over the independent old half-wires at that port.

`PortTerm.value_network` regroups the contraction by old half-wires and
external bundles. Only the internal arc words are summed separately per block.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset PartyTensor RotationMap ShrinkPacking

variable {X D K : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  [CommSemiring K] {n pad : ℕ} (P : BundlePlan X n) {G : RotationMap (Fin n) D}

/-- The shared expander field belongs to its source block and labeled port arc. -/
def internalArc (x : X) (a : Fin n × D) : (X × Fin n) × Slot D pad :=
  ((x, a.1), .inr (.inl a.2))

omit [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [CommSemiring K] in
private theorem internal_incident (v : X × Fin n) (a : G.PortArcs v.2) :
    (internalArc (pad := pad) v.1 a.val).1 = v ∨
      (PortRefresh.route P.base G (finRotate n) pad (internalArc v.1 a.val)).1 = v := by
  exact a.property.imp (congrArg (v.1, ·)) (congrArg (v.1, ·))

/-- The local tables and their exact expander widths in one selected refresh term. -/
structure PortTerm where
  /-- Width of every expander arc at each block. -/
  width : X → Fin n × D → ℕ
  /-- The actual fixed job template of each region. -/
  template : ∀ x, G.PortTemplate (P.blockWidth x) (width x) K

variable {P} in
/-- Reads from the restored graph, restricted to the bundles and expander arcs of this port. -/
structure PortArguments (t : P.PortTerm (G := G) (K := K)) (v : X × Fin n) where
  /-- Bundle leaving this position. -/
  out : BitString (∑ j, P.width v j)
  /-- Bundle arriving at this position. -/
  inc : BitString (∑ j, P.width (P.base.symm v) j)
  /-- Incident expander fields of the grouped map. -/
  internal : (a : G.PortArcs v.2) → BitString (t.width v.1 a.val)

namespace PortTerm

variable {P} (t : P.PortTerm (G := G) (K := K))

/-- The grouped entry at one port uses the template selected for its block. -/
def entry (v : X × Fin n) (ext : WireEnds tieSrc tieDst (P.blockWidth v.1) v.2)
    (bits : (a : G.PortArcs v.2) → BitString (t.width v.1 a.val)) : K :=
  let T := t.template v.1
  T.parameters.value (T.select v.2 ext bits)

/-- Read the exact physical slots of the restored port. -/
def arguments (v : X × Fin n)
    (b : (e : (X × Fin n) × Slot D pad) → BitString (P.slotWidth t.width e)) :
    PortArguments t v :=
  ⟨b (v, .inl ()), b (P.base.symm v, .inl ()), fun a => b (internalArc v.1 a.val)⟩

/-- The actual grouped map value for one choice of the independent old half-wires. -/
def mapFactor (v : X × Fin n) (h : P.Half v) (a : PortArguments t v) : K :=
  t.entry v (P.localEnds v h a.out a.inc) a.internal

/-- Evaluate one port using a callback for its single original tensor. -/
def evaluateWith (v : X × Fin n) (a : PortArguments t v) (old : P.Half v → K) : K :=
  ∑ h, old h * t.mapFactor v h a

/-- Install this selected term, multiplying its grouped map with the entire old tensor. -/
def network (tensor : (X × Fin n) →
    ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K) :
    WidthNetwork Prod.fst (Prod.fst ∘ PortRefresh.route P.base G (finRotate n) pad) K where
  width := P.slotWidth t.width
  tensor v b := t.evaluateWith v (t.arguments v b) (P.oldCoefficient tensor v)
  local_eq := by
    intro v b b' h
    have hout := h (v, .inl ()) (Or.inl rfl)
    have hin := h (P.base.symm v, .inl ()) (Or.inr (P.base.apply_symm_apply v))
    have hi : (fun a : G.PortArcs v.2 => b (internalArc v.1 a.val)) =
        (fun a : G.PortArcs v.2 => b' (internalArc v.1 a.val)) :=
      funext fun a => h _ (P.internal_incident v a)
    unfold arguments
    rw [hout, hin, hi]

private theorem sum_ports {H U : Type} [Fintype H] [Fintype U]
    {J : X → Type} [∀ x, Fintype (J x)]
    (f : H → K) (g : H → U → (x : X) → Fin n → J x → K) :
    (∑ a : U × ((x : X) → J x), ∑ h, f h * ∏ v : X × Fin n, g h a.1 v.1 v.2 (a.2 v.1)) =
      ∑ h, f h * ∑ b, ∏ x, ∑ y, ∏ j, g h b x j y := by
  classical
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← mul_sum, Fintype.sum_prod_type]
  refine congrArg (f h * ·) (sum_congr rfl fun b _ => ?_)
  simp only [Fintype.prod_prod_type]
  exact (Fintype.prod_sum (fun x y => ∏ j, g h b x j y)).symm

/-- The installed term contracts as a sum over the old half-wires and bundles,
with one independent internal assignment per block. -/
theorem value_network (tensor : (X × Fin n) →
    ((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2)) → K) (pad : ℕ) :
    (t.network (pad := pad) tensor).value =
      ∑ h : P.OutFields × P.InFields, P.oldProduct tensor h *
        ∑ b : P.Bundles, ∏ x, ∑ z : (e : Fin n × D) → BitString (t.width x e),
          ∏ i, t.entry (x, i) (P.blockEnds h.1 h.2 b x i) (fun a => z a.val) := by
  classical
  let internal := (x : X) → (e : Fin n × D) → BitString (t.width x e)
  let term (h : P.OutFields × P.InFields) (b : P.Bundles) (v : X × Fin n)
      (y : (e : Fin n × D) → BitString (t.width v.1 e)) :=
    t.entry v (P.blockEnds h.1 h.2 b v.1 v.2) (fun a => y a.val)
  let w := t.width
  let assignment := (e : (X × Fin n) × Slot D pad) → BitString (P.slotWidth w e)
  let split : assignment ≃ P.Bundles × internal := P.physicalAssignments w
  let entry (bits : assignment) (v : X × Fin n) (h : P.Half v) :=
    t.mapFactor v h (t.arguments v bits)
  let f (bits : assignment) := ∏ v, ∑ h : P.Half v, P.oldCoefficient tensor v h * entry bits v h
  let g (a : P.Bundles × internal) := ∑ h : P.OutFields × P.InFields,
    P.oldProduct tensor h * ∏ v, term h a.1 v (a.2 v.1)
  have same (bits : assignment) : f bits = g (split bits) := by
    refine (Fintype.prod_sum (fun v h => P.oldCoefficient tensor v h * entry bits v h)).trans ?_
    refine Fintype.sum_equiv P.halfAssignments.symm _ _ fun h => ?_
    let out := P.halfAssignments.symm h
    have hal : P.halfAssignments out = h := P.halfAssignments.apply_symm_apply h
    change (∏ v, P.oldCoefficient tensor v (h v) * entry bits v (h v)) =
      (∏ v, P.oldCoefficient tensor v (P.halfAssignments out v)) * ∏ v, _
    rw [hal, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    refine congrArg (P.oldCoefficient tensor v (h v) * ·) ?_
    have ends := P.localEnds_eq out.1 out.2 (split bits).1 v
    rw [hal] at ends
    exact congrArg (fun y => t.entry v y (fun a => bits (internalArc v.1 a.val))) ends
  have pointSum : (∑ bits : assignment, f bits) = ∑ bits : assignment, g (split bits) :=
    sum_congr rfl fun bits _ => same bits
  have changeOrder : (∑ bits : assignment, g (split bits)) = ∑ a : P.Bundles × internal, g a :=
    split.sum_comp g
  have groupPorts := sum_ports (J := fun x => (e : Fin n × D) → BitString (t.width x e))
    (P.oldProduct tensor) (fun h (b : P.Bundles) x j y => term h b (x, j) y)
  exact (WidthNetwork.value_eq_evaluate _).trans (pointSum.trans (changeOrder.trans groupPorts))

end PortTerm

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
