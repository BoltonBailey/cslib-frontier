/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagCachePolyTime
import CslibFrontier.Computability.Circuit.Boolean.SubstExprConstPolyTime
import CslibFrontier.Computability.Circuit.Boolean.SubstExprRangePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Output support intervals on a circuit DAG in polynomial time

`Dag.outSupportDesc` (in `CircuitDagPrevConsumer`) bounds by an interval the outputs of a node of
a circuit DAG `Dag WireExpr SubstExpr AugFamily` that carry a given wire. It descends through
compositions whose second child is a substitution node, and maps the interval found below back
through each of these substitutions. Here the descent is a loop that stacks the substitution nodes
it passes, and the stack is then folded with `SubstExpr.inputImage`. Each step of the loop and of
the fold grows the state by an amount polynomial in the encodings of the DAG and the size cache,
so both run in polynomial time for every DAG encoded by `eAugDag` and cache encoded by `eDagCache`.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.outSupportDesc_polyTime`:
  `Dag.outSupportDesc` is polynomial-time in a unary fuel and node index and a binary wire.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] binary_add' binary_lt' dagCache_size_polyTime
  dagCache_outputCount_polyTime substExpr_constSupport_polyTime substExpr_inputImage_polyTime

/-- State of the support descent: the current node, the substitution nodes passed on the way down
(the last one first), and the interval found, if any. -/
private structure OutSupState where
  node : ℕ
  subs : List ℕ
  found : Option (ℕ × ℕ)

private enc_structure eOutSupState : OutSupState where
  node : encUnary, subs : (encList encUnary), found : (encOption (encProd encNat encNat))

/-- The input count, output count and substitution of a substitution node. -/
private def substOf (nd : DagNode WireExpr SubstExpr AugFamily) : Option (ℕ × ℕ × SubstExpr) :=
  eAugNodeData_subst_payload? (augNodeToData nd)

/-- One step of the support descent for wire `w` at node `i`, whose node is `nd`. A substitution
node gives the support of the constant wire `n` or `n + 1`, or all its outputs. A composition whose
second child `d` is a substitution node moves to its first child `c` if `w` is a wire of `c`, and
records `d`. Every other node gives all outputs of `i`. -/
private def outSupNodeStep (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache) (w i : ℕ)
    (subs : List ℕ) (nd : DagNode WireExpr SubstExpr AugFamily) : OutSupState :=
  (substOf nd).elim ((eAugNodeData_comp_payload? (augNodeToData nd)).elim
      ⟨i, subs, some (0, K.outputCount i)⟩ fun p =>
      if ((D.nodes[p.2.1]?).bind substOf).isSome ∧ w < p.1 + K.size p.2.2 then
        ⟨p.2.2, p.2.1 :: subs, none⟩
      else ⟨i, subs, some (0, K.outputCount i)⟩)
    fun p => ⟨i, subs, some (if w = p.1 then p.2.2.constSupport p.2.1 false
      else if w = p.1 + 1 then p.2.2.constSupport p.2.1 true else (0, p.2.1))⟩

/-- One step of the support descent for wire `w`; a found interval stays unchanged. -/
private def outSupDescStep (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache) (w : ℕ)
    (st : OutSupState) : OutSupState :=
  st.found.elim ((D.nodes[st.node]?).elim ⟨st.node, st.subs, some (0, K.outputCount st.node)⟩
    (outSupNodeStep D K w st.node st.subs)) fun _ => st

/-- Map an interval of outputs of the first child of a composition back through its second child
`d`, if `d` is a substitution node. -/
private def outSupUnwindStep (D : Dag WireExpr SubstExpr AugFamily) (r : ℕ × ℕ) (d : ℕ) : ℕ × ℕ :=
  ((D.nodes[d]?).bind substOf).elim r fun p => p.2.2.inputImage p.2.1 r.1 r.2

/-- The interval of a descent state: the interval found, or else all outputs of the current node,
mapped back through the recorded substitutions. -/
private def outSupResult (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (st : OutSupState) : ℕ × ℕ :=
  st.subs.foldl (outSupUnwindStep D) (st.found.getD (0, K.outputCount st.node))

private theorem outSupportDesc_eq_iterate (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (w : ℕ) : ∀ fuel i subs, subs.foldl (outSupUnwindStep D) (D.outSupportDesc K fuel i w) =
      outSupResult D K ((outSupDescStep D K w)^[fuel] ⟨i, subs, none⟩)
  | 0, _, _ => rfl
  | fuel + 1, i, subs => by
    have hfix (j : ℕ) (s : List ℕ) (r : ℕ × ℕ) :
        (outSupDescStep D K w)^[fuel] ⟨j, s, some r⟩ = ⟨j, s, some r⟩ :=
      Function.iterate_fixed rfl fuel
    rw [Dag.outSupportDesc, Function.iterate_succ_apply]
    simp only [outSupDescStep, Option.elim]
    cases hx : D.nodes[i]? with
    | none => rw [hfix]; rfl
    | some nd =>
      cases nd with
      | comp n d c =>
        dsimp only [outSupNodeStep, substOf, augNodeToData, eAugNodeData_subst_payload?,
          eAugNodeData_comp_payload?, Option.elim]
        cases hd : D.nodes[d]? with
        | none => simp [hfix, outSupResult]
        | some xd =>
          cases xd with
          | subst n' m' ρ' =>
            simp only [Option.bind_some, substOf, augNodeToData, eAugNodeData_subst_payload?,
              Option.isSome_some, true_and]
            split_ifs
            · rw [← outSupportDesc_eq_iterate D K w fuel c (d :: subs)]
              simp [outSupUnwindStep, hd, substOf, augNodeToData, eAugNodeData_subst_payload?]
            · rw [hfix]; rfl
          | _ => simp [substOf, augNodeToData, eAugNodeData_subst_payload?, hfix, outSupResult]
      | _ => simp [outSupNodeStep, substOf, augNodeToData, eAugNodeData_subst_payload?,
          eAugNodeData_comp_payload?, hfix, outSupResult]

@[local fun_prop]
private theorem augNodeToData_polyTime {nd : γ → DagNode WireExpr SubstExpr AugFamily}
    (hnd : ComputableInPolyTime nd encIn eAugNode) :
    ComputableInPolyTime (fun x => augNodeToData (nd x)) encIn eAugNodeData :=
  hnd.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem substOf_polyTime {nd : γ → DagNode WireExpr SubstExpr AugFamily}
    (hnd : ComputableInPolyTime nd encIn eAugNode) :
    ComputableInPolyTime (fun x => substOf (nd x)) encIn
      (encOption (encProd encNat (encProd encNat eSubstExpr))) :=
  eAugNodeData_subst_payload?_polyTime.comp (augNodeToData_polyTime hnd)

private theorem outSupDescStep_polyTime :
    ComputableInPolyTime
      (fun q : ((Dag WireExpr SubstExpr AugFamily × DagCache) × ℕ) × OutSupState =>
        outSupDescStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd eAugDag eDagCache) encNat) eOutSupState) eOutSupState := by
  unfold outSupDescStep outSupNodeStep
  polytime

private theorem outSupUnwindStep_polyTime :
    ComputableInPolyTime
      (fun q : (Dag WireExpr SubstExpr AugFamily × (ℕ × ℕ)) × ℕ => outSupUnwindStep q.1.1 q.1.2 q.2)
      (encProd (encProd eAugDag (encProd encNat encNat)) encUnary) (encProd encNat encNat) := by
  unfold outSupUnwindStep
  polytime

-- A step moves to a child stored in the node and records a node index stored there, or finds an
-- interval whose endpoints are at most a cached output count or an input count stored in the node.
private theorem outSupDescStep_growth (D : Dag WireExpr SubstExpr AugFamily) (K : DagCache)
    (w : ℕ) (st : OutSupState) :
    (eOutSupState (outSupDescStep D K w st)).length ≤ (eOutSupState st).length +
      6 * ((encList eAugNode D.nodes).length + (eDagCache K).length + 1) := by
  rcases st with ⟨i, subs, _ | r⟩
  · have hfall : (eOutSupState ⟨i, subs, some (0, K.outputCount i)⟩).length ≤
        (eOutSupState ⟨i, subs, none⟩).length +
          6 * ((encList eAugNode D.nodes).length + (eDagCache K).length + 1) := by
      have := size_dagCache_outputCount_le K i
      enc_len [eOutSupState_apply, length_encNat_eq_size, Nat.size_zero]
    simp only [outSupDescStep, Option.elim]
    cases hnd : D.nodes[i]? with
    | none => exact hfall
    | some nd =>
      have hfields := (payload_le_length_eAugNode nd).trans
        (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hnd))
      cases nd with dsimp only [outSupNodeStep, substOf, augNodeToData,
        eAugNodeData_subst_payload?, eAugNodeData_comp_payload?, Option.elim] at hfields ⊢
      | subst n m ρ =>
        have hconst (b : Bool) :
            (ρ.constSupport m b).1.size ≤ m.size ∧ (ρ.constSupport m b).2.size ≤ m.size :=
          (ρ.constSupport_le m b).imp Nat.size_le_size Nat.size_le_size
        have hfalse := hconst false
        have htrue := hconst true
        split_ifs <;> enc_len [eOutSupState_apply, length_encNat_eq_size, Nat.size_zero]
      | comp n d c =>
        split_ifs
        · enc_len [eOutSupState_apply]
        · exact hfall
      | _ => exact hfall
  · exact Nat.le_add_right _ _

-- The lower endpoint grows by at most the encoding of a substitution, and the upper endpoint is at
-- most an input count stored in the node.
private theorem outSupUnwindStep_growth (D : Dag WireExpr SubstExpr AugFamily) (r : ℕ × ℕ)
    (d : ℕ) :
    (encProd encNat encNat (outSupUnwindStep D r d)).length ≤
      (encProd encNat encNat r).length + 3 * (encList eAugNode D.nodes).length := by
  unfold outSupUnwindStep
  cases hd : D.nodes[d]? with
  | none => exact Nat.le_add_right _ _
  | some nd =>
    cases nd with
    | subst n m ρ =>
      have hfields := (payload_le_length_eAugNode _).trans
        (length_le_encList_of_mem eAugNode (List.mem_of_getElem? hd))
      have him := substInputImage_endpoints_le ρ m r.1 r.2
      have him₂ := Nat.size_le_size him.2
      dsimp only [Option.bind, substOf, augNodeToData, eAugNodeData_subst_payload?, Option.elim]
        at hfields ⊢
      enc_len [length_encNat_eq_size]
    | _ => exact Nat.le_add_right _ _

/-- `Dag.outSupportDesc` is polynomial-time for every encoded DAG and cache, in a unary fuel and
node index and a binary wire. -/
theorem outSupportDesc_polyTime
    {D : γ → Dag WireExpr SubstExpr AugFamily} {K : γ → DagCache} {fuel i w : γ → ℕ}
    (hD : ComputableInPolyTime D encIn eAugDag) (hK : ComputableInPolyTime K encIn eDagCache)
    (hfuel : ComputableInPolyTime fuel encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => (D x).outSupportDesc (K x) (fuel x) (i x) (w x))
      encIn (encProd encNat encNat) := by
  have hiter := iterateWith_of_bounded_growth
    (step := fun p => outSupDescStep p.1.1 p.1.2 p.2)
    (init := fun x => (⟨i x, [], none⟩ : OutSupState))
    ((hD.prod hK).prod hw) hfuel (by polytime) outSupDescStep_polyTime
    (growth := fun x => 6 * ((encList eAugNode (D x).nodes).length + (eDagCache (K x)).length + 1))
    (by growth_poly [eAugDag_nodes_polyTime hD])
    (fun x st => outSupDescStep_growth (D x) (K x) (w x) st)
  have hfold := foldlWith_of_bounded_growth (step := outSupUnwindStep) hD
    (eOutSupState_subs_polyTime hiter)
    (optionGetD _ |>.comp ((eOutSupState_found_polyTime hiter).prod
      ((const 0).prod (dagCache_outputCount_polyTime hK (eOutSupState_node_polyTime hiter)))))
    outSupUnwindStep_polyTime
    (growth := fun x => 3 * (encList eAugNode (D x).nodes).length)
    (by growth_poly [eAugDag_nodes_polyTime hD])
    (fun x r d _ => outSupUnwindStep_growth (D x) r d)
  refine hfold.of_enc_eq fun x => congrArg (encProd encNat encNat) ?_
  have heq := outSupportDesc_eq_iterate (D x) (K x) (w x) (fuel x) (i x) []
  rw [List.foldl_nil] at heq
  exact heq ▸ rfl

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
