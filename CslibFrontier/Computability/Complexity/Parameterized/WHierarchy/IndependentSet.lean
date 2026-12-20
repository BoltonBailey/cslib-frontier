/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.Parameterized.Clique
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Independent Set and Clique are in `W[1]`

The circuit of a graph (`IndependentSet.toCircuit`) has one input for each distinct declared vertex,
read as membership in a set of vertices. It negates every input, takes for every edge the
disjunction of the negations of its two ends, and outputs the conjunction of these disjunctions.
So it outputs `true` exactly when no edge has both ends in the set, and it has a satisfying input
with `k` ones exactly when the graph has an independent set of `k` vertices
(`IndependentSet.toCircuit_satisfiableWithWeight_iff`). Its only large gate is the final
conjunction, so it has weft at most `1`, and it has depth at most `3`. Building it is
polynomial-time, so `IndependentSet` fpt-reduces to `WCS 1 3` and is in `W[1]`
[Cygan et al., Section 13.3][CyganEtAl2015]. `Clique` fpt-reduces to `IndependentSet` by
complementing the graph, so it is in `W[1]` too.

## Main definitions

* `Cslib.Complexity.IndependentSet.edgeIndices`: the edges of a graph as pairs of positions of
  distinct vertices.
* `Cslib.Complexity.IndependentSet.circuitGates`, `Cslib.Complexity.IndependentSet.toCircuit`: the
  circuit of a graph.
* `Cslib.Complexity.IndependentSet.toWCS`: the instance of `WCS 1 3` of a graph and a target.

## Main results

* `Cslib.Complexity.IndependentSet.toCircuit_satisfiableWithWeight_iff`: the circuit has a
  satisfying input with `k` ones exactly when the graph has an independent set of `k` vertices.
* `Cslib.Complexity.IndependentSet.weft_toCircuit_le`,
  `Cslib.Complexity.IndependentSet.depth_toCircuit_le`: weft at most `1` and depth at most `3`.
* `Cslib.Complexity.IndependentSet.fptReducible_WCS`: `IndependentSet` fpt-reduces to `WCS 1 3`.
* `Cslib.Complexity.IndependentSet_mem_W`, `Cslib.Complexity.Clique_mem_W`: both problems are in
  `W[1]`.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Section 13.3][CyganEtAl2015]
-/

@[expose] public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

namespace IndependentSet

/-- The edges of `G` between distinct declared vertices, as pairs of positions in
`G.distinctVertices`. -/
def edgeIndices (G : Graph) : List (ℕ × ℕ) :=
  (G.edges.filter fun e => decide (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2)).map fun e =>
    (G.distinctVertices.idxOf e.1, G.distinctVertices.idxOf e.2)

/-- The gates of the circuit on `n` inputs for the edges `E`: the negation of every input, the
disjunction of the negations of the two ends of every edge, and the conjunction of these
disjunctions. -/
def circuitGates (n : ℕ) (E : List (ℕ × ℕ)) : List (Unbounded.Op × List ℕ) :=
  (List.range n).map (fun i => (.not, [i])) ++
    E.map (fun e => (.or 2, [n + e.1, n + e.2])) ++
    [(.and E.length, (List.range E.length).map (n + n + ·))]

/-- The code of the circuit of `G`: its gates, and as output the final conjunction. -/
def circuitCode (G : Graph) : List (Unbounded.Op × List ℕ) × List ℕ :=
  (circuitGates G.distinctVertices.length (edgeIndices G),
    [G.distinctVertices.length + G.distinctVertices.length + (edgeIndices G).length])

/-- The positions in `edgeIndices G` are positions of distinct declared vertices. -/
theorem lt_of_mem_edgeIndices {G : Graph} {e : ℕ × ℕ} (he : e ∈ edgeIndices G) :
    e.1 < G.distinctVertices.length ∧ e.2 < G.distinctVertices.length := by
  simp only [edgeIndices, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
  grind [List.idxOf_lt_length_iff, Graph.mem_distinctVertices]

/-- The gates of the circuit read only inputs and earlier gates, with as many arguments as their
arities. -/
theorem isCodeFrom_circuitGates {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    Program.IsCodeFrom Unbounded.signature n 0 (circuitGates n E) := by
  rw [circuitGates, Program.isCodeFrom_append, Program.isCodeFrom_append]
  refine ⟨⟨Program.isCodeFrom_of_forall fun _ hg => ?_,
    Program.isCodeFrom_of_forall fun _ hg => ?_⟩,
    Program.isCodeFrom_of_forall fun _ hg => ?_⟩ <;>
  · simp only [List.mem_map, List.mem_range, List.mem_singleton] at hg
    grind

/-- The code of the circuit of a graph decodes to a circuit. -/
theorem isSome_ofCode_circuitCode (G : Graph) :
    (Circuit.ofCode G.distinctVertices.length 1 (circuitCode G) :
      Option (Circuit Unbounded.signature _ 1)).isSome :=
  (Circuit.isSome_ofCode_iff ..).2
    ⟨isCodeFrom_circuitGates fun _ => lt_of_mem_edgeIndices, rfl, by
      simp only [circuitCode, circuitGates, List.mem_singleton, forall_eq, List.length_append,
        List.length_map, List.length_range, List.length_singleton]
      omega⟩

/-- **The circuit of a graph**: one input for each distinct declared vertex, and the gates of
`circuitCode`. -/
def toCircuit (G : Graph) : Σ n, Circuit Unbounded.signature n 1 :=
  ⟨G.distinctVertices.length,
    (Circuit.ofCode _ 1 (circuitCode G)).get (isSome_ofCode_circuitCode G)⟩

/-- The code of the circuit of `G` is `circuitCode G`. -/
theorem code_toCircuit (G : Graph) : (toCircuit G).2.code = circuitCode G :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- **Evaluating the gates.** On inputs `x`, the final conjunction is `true` exactly when no edge
of `E` has both ends `true`. -/
theorem evalCode_circuitGates {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (x : List Bool) (hx : x.length = n) :
    (evalCode Unbounded.interpretation false x (circuitGates n E)).getD (n + n + E.length) false =
      decide (∀ e ∈ E, ¬(x.getD e.1 false = true ∧ x.getD e.2 false = true)) := by
  subst hx
  rw [circuitGates, evalCode_append, evalCode_append]
  have h1 : evalCode Unbounded.interpretation false x
      ((List.range x.length).map fun i => (Unbounded.Op.not, [i])) = x ++ x.map (!·) := by
    rw [evalCode_layer _ _ _ _ (by grind)]
    exact congrArg (x ++ ·) (List.ext_getElem (by simp) fun i h₁ _ => by
      simp [List.getElem?_eq_getElem (by simpa using h₁)])
  have h2 : evalCode Unbounded.interpretation false (x ++ x.map (!·))
      (E.map fun e => (Unbounded.Op.or 2, [x.length + e.1, x.length + e.2])) =
      (x ++ x.map (!·)) ++ E.map fun e => (!x.getD e.1 false || !x.getD e.2 false) := by
    rw [evalCode_layer _ _ _ _ (by grind)]
    simp only [List.map_map]
    exact congrArg ((x ++ x.map (!·)) ++ ·) (List.map_congr_left fun e he => by
      simp [List.getElem?_append_right, List.getElem?_eq_getElem (hE e he).1,
        List.getElem?_eq_getElem (hE e he).2, Fin.exists_fin_two])
  rw [h1, h2, evalCode_layer _ _ _ _ (by grind)]
  have hlen1 : (x ++ x.map (!·)).length = x.length + x.length := by simp
  rw [List.getD_append_right _ _ _ _ (by simp [Nat.add_assoc])]
  simp only [List.length_append, List.length_map, Nat.sub_self,
    List.map_singleton, List.getD_cons_zero, Unbounded.interpretation_and, decide_eq_decide,
    List.forall_mem_iff_getElem, Fin.forall_iff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [List.getElem?_eq_getElem (by simpa using hj), Option.elim_some, List.getElem_map,
    List.getElem_range, ← hlen1, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  grind

/-- The circuit of `G` has one input for each distinct declared vertex. -/
theorem toCircuit_fst (G : Graph) : (toCircuit G).1 = G.distinctVertices.length := rfl

/-- The circuit of `G` outputs `true` exactly when no edge has both ends `true`. -/
theorem eval_toCircuit (G : Graph) (x : BitString (toCircuit G).1) :
    (toCircuit G).2.eval Unbounded.interpretation x 0 =
      decide (∀ e ∈ edgeIndices G, ¬((List.ofFn x).getD e.1 false = true ∧
        (List.ofFn x).getD e.2 false = true)) := by
  rw [Circuit.eval_eq_getD _ _ false,
    show ((toCircuit G).2.outputs 0).toNat = (circuitCode G).2.headD 0 from
      congrArg (fun c => c.2.headD 0) (code_toCircuit G),
    code_toCircuit]
  exact evalCode_circuitGates (fun _ => lt_of_mem_edgeIndices) _ List.length_ofFn

/-- The declared vertices at the positions where `x` is `true`. -/
private def vertexSet (G : Graph) (x : BitString (toCircuit G).1) : Finset ℕ :=
  (Finset.univ.filter fun i => x i = true).map
    ⟨fun i => G.distinctVertices[i.val]'(i.isLt.trans_eq (toCircuit_fst G)), fun _ _ h =>
      Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 h)⟩

private theorem mem_vertexSet {G : Graph} {x : BitString (toCircuit G).1} {v : ℕ} :
    v ∈ vertexSet G x ↔ ∃ h : v ∈ G.vertices,
      x ⟨G.distinctVertices.idxOf v,
        List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 h)⟩ = true := by
  simp only [vertexSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi, h⟩ => ⟨Graph.mem_distinctVertices.1 (h ▸ List.getElem_mem _), ?_⟩,
    fun ⟨_, hx⟩ => ⟨_, hx, List.getElem_idxOf _⟩⟩
  convert hi using 2
  exact Fin.ext (h ▸ G.nodup_distinctVertices.idxOf_getElem _ _)

private theorem edgeIndices_iff (G : Graph) (x : BitString (toCircuit G).1) :
    (∀ e ∈ edgeIndices G, ¬((List.ofFn x).getD e.1 false = true ∧
      (List.ofFn x).getD e.2 false = true)) ↔
      G.toSimpleGraph.IsIndepSet (vertexSet G x : Set ℕ) := by
  have hmem {a} (ha : a ∈ vertexSet G x) : a ∈ G.vertices := (mem_vertexSet.1 ha).1
  have hget (a : ℕ) (ha : a ∈ G.vertices) :
      (List.ofFn x).getD (G.distinctVertices.idxOf a) false = true ↔ a ∈ vertexSet G x := by
    have hi : G.distinctVertices.idxOf a < (toCircuit G).1 :=
      List.idxOf_lt_length_iff.2 (Graph.mem_distinctVertices.2 ha)
    simp [mem_vertexSet, ha, hi]
  simp only [edgeIndices, List.mem_map, List.mem_filter, decide_eq_true_eq, forall_exists_index,
    and_imp, Prod.forall, SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe,
    Graph.toSimpleGraph_adj]
  grind

/-- **Correctness of the circuit.** The circuit of `G` has a satisfying input with `k` ones exactly
when `G` has an independent set of `k` declared vertices. -/
theorem toCircuit_satisfiableWithWeight_iff (G : Graph) (k : ℕ) :
    (toCircuit G).2.SatisfiableWithWeight Unbounded.interpretation k ↔
      (⟨G, k⟩ : IndependentSetInstance) ∈ IndependentSet := by
  simp only [Circuit.SatisfiableWithWeight, eval_toCircuit, decide_eq_true_eq, edgeIndices_iff,
    mem_IndependentSet_iff_mk]
  refine ⟨fun ⟨x, hk, hx⟩ =>
    ⟨vertexSet G x, fun _ hv => (mem_vertexSet.1 hv).1, hx, (Finset.card_map _).trans hk⟩,
    fun ⟨S, hS, hind, hk⟩ => ?_⟩
  let x : BitString (toCircuit G).1 := fun i =>
    decide (G.distinctVertices[i.val]'(i.isLt.trans_eq (toCircuit_fst G)) ∈ S)
  have hvS : vertexSet G x = S := Finset.ext fun v => by
    simp only [mem_vertexSet, x, decide_eq_true_eq, List.getElem_idxOf, exists_prop]
    exact ⟨And.right, fun hv => ⟨hS v hv, hv⟩⟩
  exact ⟨x, (Finset.card_map _).symm.trans ((congrArg Finset.card hvS).trans hk), hvS.symm ▸ hind⟩

/-- The values that the circuit computes in the depth interpretation, from zero inputs, are at most
the sum of bounds on the costs of its three layers. -/
private theorem le_of_mem_evalCode_circuitGates (cost : Unbounded.Op → ℕ) {n : ℕ}
    {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {c₁ c₂ c₃ : ℕ}
    (h₁ : cost Unbounded.Op.not ≤ c₁) (h₂ : cost (Unbounded.Op.or 2) ≤ c₂)
    (h₃ : cost (Unbounded.Op.and E.length) ≤ c₃) :
    ∀ v ∈ evalCode (depthInterpretation (σ := Unbounded.signature) cost) 0 (List.replicate n 0)
      (circuitGates n E),
      v ≤ 0 + c₁ + c₂ + c₃ := by
  rw [circuitGates, evalCode_append, evalCode_append]
  exact le_of_mem_evalCode_depth_layer _ _ _ (by grind [length_evalCode])
    (le_of_mem_evalCode_depth_layer _ _ _ (by grind [length_evalCode])
      (le_of_mem_evalCode_depth_layer _ _ _ (by grind)
        (fun _ hv => (List.eq_of_mem_replicate hv).le) (by simp [h₁]))
      (by simp [h₂]))
    (by simp [h₃])

/-- The circuit of a graph has weft at most `1`: its only large gate is the final conjunction. -/
theorem weft_toCircuit_le (G : Graph) : (toCircuit G).2.weft ≤ 1 :=
  Circuit.depthWith_le_of_evalCode _ _ fun v hv => by
    simpa using le_of_mem_evalCode_circuitGates (largeGateCost Unbounded.signature)
      (fun _ => lt_of_mem_edgeIndices) (c₁ := 0) (c₂ := 0) (by decide) (by decide)
      (largeGateCost_le_one _) v (code_toCircuit G ▸ hv)

/-- The circuit of a graph has depth at most `3`. -/
theorem depth_toCircuit_le (G : Graph) : (toCircuit G).2.depth ≤ 3 :=
  Circuit.depthWith_one _ ▸ Circuit.depthWith_le_of_evalCode _ _ fun v hv => by
    simpa using le_of_mem_evalCode_circuitGates 1 (fun _ => lt_of_mem_edgeIndices) le_rfl
      le_rfl le_rfl v (code_toCircuit G ▸ hv)

/-- Listing the positions of the ends of the edges is polynomial-time. -/
theorem computableInPolyTime_edgeIndices :
    ComputableInPolyTime edgeIndices encGraph (encList (encProd encUnary encUnary)) := by
  fun_prop [edgeIndices]

/-- Writing the code of the circuit of a graph is polynomial-time. -/
theorem computableInPolyTime_circuitCode :
    ComputableInPolyTime circuitCode encGraph (Circuit.encCode Unbounded.encOp) := by
  have _ := computableInPolyTime_edgeIndices
  have _ := Unbounded.computableInPolyTime_and
  polytime [circuitCode, circuitGates]

/-- **The instance of `WCS 1 3` of a graph and a target**: the circuit of the graph, of weft at most
`1` and depth at most `3`, with the target as weight. -/
def toWCS (x : IndependentSetInstance) : WCSInstance 1 3 :=
  ⟨⟨toCircuit x.graph, weft_toCircuit_le x.graph, depth_toCircuit_le x.graph⟩, x.m⟩

/-- The instance of `WCS 1 3` of `x` is a yes-instance exactly when `x.graph` has an independent
set of `x.m` declared vertices. -/
theorem toWCS_mem_WCS_iff (x : IndependentSetInstance) :
    toWCS x ∈ WCS 1 3 ↔ x ∈ IndependentSet :=
  toCircuit_satisfiableWithWeight_iff x.graph x.m

/-- Building the instance of `WCS 1 3` is polynomial-time. -/
theorem computableInPolyTime_toWCS :
    ComputableInPolyTime toWCS encIndependentSetInstance (encWCS 1 3) := by
  have _ := computableInPolyTime_circuitCode
  have _ := Graph.computableInPolyTime_distinctVertices
  exact (by fun_prop : ComputableInPolyTime
      (fun x : IndependentSetInstance =>
        ((x.graph.distinctVertices.length, circuitCode x.graph), x.m))
      encIndependentSetInstance
      (encProd (encProd encUnary (Circuit.encCode Unbounded.encOp)) encNat)).of_enc_eq
    fun ⟨G, k⟩ => by
      simp only [toWCS, encWCS_apply, encProd_apply, encWeftCircuit_apply, Circuit.encCircuit_apply,
        code_toCircuit]
      rfl

/-- **`IndependentSet` fpt-reduces to `WCS 1 3`**, by a polynomial-time reduction that keeps the
parameter. -/
theorem fptReducible_WCS :
    FPTReducible encIndependentSetInstance (encWCS 1 3) (·.m) WCSInstance.weight IndependentSet
      (WCS 1 3) :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_toWCS (h := id)
    (fun _ => le_rfl) fun x => (toWCS_mem_WCS_iff x).symm

end IndependentSet

/-- **Independent Set is in `W[1]`** [Cygan et al., Section 13.3][CyganEtAl2015]. -/
theorem IndependentSet_mem_W : IndependentSet ∈ W 1 encIndependentSetInstance (·.m) :=
  ⟨3, IndependentSet.fptReducible_WCS⟩

/-- **Clique is in `W[1]`** [Cygan et al., Section 13.3][CyganEtAl2015]. -/
theorem Clique_mem_W : Clique ∈ W 1 encCliqueInstance (·.m) :=
  fptReducible_Clique_IndependentSet.mem_W IndependentSet_mem_W

end Cslib.Complexity
