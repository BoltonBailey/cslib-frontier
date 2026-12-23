/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDag
public import CslibFrontier.Computability.Circuit.Boolean.Propagation
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Recognizing typed circuits in a Boolean circuit DAG

A present node realizes a circuit if its declared input count agrees and its expanded
gates and outputs are exactly the circuit code. The raw code alone cannot distinguish
the number of unused inputs, and missing nodes default to the empty code.

These original rules establish realization locally. For composition, append, replication,
parallel and balanced assembly the referenced children must precede the node. No ordering
condition on unrelated nodes is needed. Realization describes the expanded circuit and
does not certify all nodes of the DAG.

## Main results

* `Dag.realizes_wiring`, `Dag.realizes_pi` and `Dag.realizes_balanced` use pointwise
  agreement of wire maps or family members.
* `Dag.realizes_subst` uses pointwise agreement of a substitution with the inputs and constants
  of `substituteCircuit`.
* `Dag.realizes_comp`, `Dag.realizes_append`, `Dag.realizes_replicate` and
  `Dag.realizes_parallel` compose the certificates of earlier nodes.
* `Dag.realizes_propagate` identifies both the propagation gates and their output indices.
-/

public section

namespace Cslib.Circuits.Boolean

variable {W S F : Type*}

/-- The number of inputs of a node's circuit. -/
@[expose] def DagNode.inputs : DagNode W S F → ℕ
  | .leaf n _ | .gen n _ _ | .comp n _ _ | .append n _ _ | .wire n _ _ | .subst n _ _
  | .pi n _ _ | .balanced n _ _ _ _ => n
  | .replicate n k _ => k * n
  | .parallel n p _ _ => n + p
  | .propagate count => count + count

namespace Dag

variable [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]

/-- A present node with the input count and the exact code of a typed circuit. -/
structure Realizes (D : Dag W S F) (i : ℕ) {n m : ℕ} (c : Circuit signature n m) : Prop where
  /-- The node exists and its declared input count agrees. -/
  inputs : D.nodes[i]?.map DagNode.inputs = some n
  /-- Expanding the node gives the gates and outputs of the circuit. -/
  code : D.code i = c.code

variable {D : Dag W S F} {i : ℕ}

private theorem realizes_of_getElem? {n m : ℕ} {c : Circuit signature n m}
    {x : DagNode W S F} (h : D.nodes[i]? = some x) (hn : x.inputs = n)
    (hc : ∀ j ∈ x.children, j < i) (he : x.eval D.code = c.code) : D.Realizes i c :=
  ⟨by rw [h, Option.map_some, hn], (D.code_of_getElem? h hc).trans he⟩

/-- An explicit leaf storing the code of `c` realizes `c`. -/
theorem realizes_leaf {n m : ℕ} {c : Circuit signature n m}
    (h : D.nodes[i]? = some (.leaf n c.code)) : D.Realizes i c :=
  realizes_of_getElem? h rfl (by simp [DagNode.children]) rfl

-- A leaf with no outputs still fixes its input count. The next node is absent,
-- although its default raw code is the same as the leaf's.
private example :
    let D : Dag (List ℕ) (List (ℕ ⊕ Bool)) (List (List (Op × List ℕ) × List ℕ)) :=
      ⟨[.leaf 1 ([], [])], 0⟩
    D.Realizes 0 (Circuit.wiring signature (Fin.elim0 : Fin 0 → Fin 1)) ∧
      ¬ D.Realizes 0 (Circuit.id signature 0) ∧ ¬ D.Realizes 1 (Circuit.id signature 0) := by
  intro D
  refine ⟨realizes_leaf rfl, fun h => ?_, fun h => ?_⟩
  · exact Nat.one_ne_zero (Option.some.inj (show some 1 = some 0 from h.inputs))
  · cases (show none = some 0 from h.inputs)

/-- A composition node realizes the composition of its children's circuits. -/
theorem realizes_comp {n m p d c : ℕ} {C₂ : Circuit signature m p} {C₁ : Circuit signature n m}
    (h : D.nodes[i]? = some (.comp n d c)) (hd : d < i) (hc : c < i)
    (H₂ : D.Realizes d C₂) (H₁ : D.Realizes c C₁) : D.Realizes i (C₂.comp C₁) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children, hd, hc]) ?_
  rw [DagNode.eval, H₂.code, H₁.code, Circuit.code_comp]

/-- An append node realizes the append of its children's circuits. -/
theorem realizes_append {n m p c d : ℕ} {C₁ : Circuit signature n m}
    {C₂ : Circuit signature n p} (h : D.nodes[i]? = some (.append n c d)) (hc : c < i)
    (hd : d < i) (H₁ : D.Realizes c C₁) (H₂ : D.Realizes d C₂) :
    D.Realizes i (C₁.append C₂) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children, hc, hd]) ?_
  rw [DagNode.eval, H₁.code, H₂.code, Circuit.code_append]

/-- A replication node realizes `k` disjoint copies of its child's circuit. -/
theorem realizes_replicate {n m k c : ℕ} {C : Circuit signature n m}
    (h : D.nodes[i]? = some (.replicate n k c)) (hc : c < i) (H : D.Realizes c C) :
    D.Realizes i (C.replicate k) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children, hc]) ?_
  rw [DagNode.eval, H.code, Circuit.code_replicate]

/-- A parallel node realizes the parallel composition of its children's circuits. -/
theorem realizes_parallel {n m p q a b : ℕ} {A : Circuit signature n m}
    {B : Circuit signature p q} (h : D.nodes[i]? = some (.parallel n p a b)) (ha : a < i)
    (hb : b < i) (HA : D.Realizes a A) (HB : D.Realizes b B) : D.Realizes i (A.parallel B) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children, ha, hb]) ?_
  rw [DagNode.eval, HA.code, HB.code, parallelCode_code]

/-- A wiring node whose map selects the wires of `g` realizes `Circuit.wiring signature g`. -/
theorem realizes_wiring {n m : ℕ} {f : W} (g : Fin m → Fin n)
    (h : D.nodes[i]? = some (.wire n m f)) (hf : ∀ j : Fin m, DagWireMap.wire f j = (g j).val) :
    D.Realizes i (Circuit.wiring signature g) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children]) ?_
  rw [DagNode.eval, Circuit.code_wiring_eq_map (fun j => (hf j).symm)]

/-- A substitution node whose map agrees with `ρ` realizes `substituteCircuit ρ`. The node's two
shared constant gates are those of the typed circuit. -/
theorem realizes_subst {n m : ℕ} {σ : S} (ρ : Fin m → Fin n ⊕ Bool)
    (h : D.nodes[i]? = some (.subst n m σ))
    (hρ : ∀ j : Fin m, DagSubstMap.subst σ j = (ρ j).map Fin.val id) :
    D.Realizes i (substituteCircuit ρ) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children]) ?_
  rw [DagNode.eval]
  refine Prod.ext rfl (List.ext_getElem (by simp [Circuit.code]) fun j h₁ _ => ?_)
  simp only [List.getElem_map, List.getElem_range, Circuit.code, List.getElem_ofFn]
  rw [toNat_outputs_substituteCircuit, hρ ⟨j, by simpa using h₁⟩]
  rcases ρ ⟨j, _⟩ with x | b <;> rfl

/-- A family node whose members have the codes of `cs` realizes `Circuit.pi cs`. -/
theorem realizes_pi {n k : ℕ} {fam : F} (cs : Fin k → Circuit signature n 1)
    (h : D.nodes[i]? = some (.pi n k fam))
    (hc : ∀ t : Fin k, DagCodeFamily.member fam t = (cs t).code) :
    D.Realizes i (Circuit.pi cs) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children]) ?_
  rw [DagNode.eval, Circuit.code_pi, List.map_range_eq_ofFn]
  simp only [hc]

/-- A balanced node combines the listed members with the operator child and falls back
to the unit child for an empty family. -/
theorem realizes_balanced {n r k op unit : ℕ} {fam : F} {opC : Circuit signature (r + r) r}
    {unitC : Circuit signature n r} (leaves : Fin k → Circuit signature n r)
    (h : D.nodes[i]? = some (.balanced n op unit k fam)) (hop : op < i) (hunit : unit < i)
    (Hop : D.Realizes op opC) (Hunit : D.Realizes unit unitC)
    (hc : ∀ t : Fin k, DagCodeFamily.member fam t = (leaves t).code) :
    D.Realizes i (Circuit.balanced opC unitC (List.ofFn leaves)) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children, hop, hunit]) ?_
  rw [DagNode.eval, Hop.code, Hunit.code, Circuit.code_balanced,
    List.map_range_eq_ofFn, List.map_ofFn]
  simp only [hc, Function.comp_def]

private theorem gates_propagateCircuit_program (count processed : ℕ) (fits : processed ≤ count) :
    Program.code (propagateCircuit.program count processed fits) =
      dagPropagateGates count processed := by
  induction processed with
  | zero =>
    simp [propagateCircuit.program, dagPropagateGates, Program.code, Line.code]
  | succ j ih =>
    simp only [propagateCircuit.program, Program.code, Line.code, dagPropagateGates,
      ih (by omega), List.append_assoc, List.cons_append, List.nil_append]
    congr 1
    simp [Wire.toNat, List.ofFn_succ, Fin.val_last]
    omega

/-- The propagation node stores one false gate followed by an AND and an OR per record.
Output `j` reads the OR gate of the corresponding record. -/
theorem realizes_propagate {count : ℕ} (h : D.nodes[i]? = some (.propagate count)) :
    D.Realizes i (propagateCircuit count) := by
  refine realizes_of_getElem? h rfl (by simp [DagNode.children]) ?_
  change dagPropagateCode count = _
  symm
  refine Prod.ext (gates_propagateCircuit_program count count le_rfl) ?_
  refine List.ext_getElem (by simp [Circuit.code, dagPropagateCode]) fun j h₁ h₂ => ?_
  simp only [Circuit.code, propagateCircuit, dagPropagateCode, List.getElem_ofFn,
    List.getElem_map, List.getElem_range, Wire.toNat_gate]
  omega

end Dag

end Cslib.Circuits.Boolean
