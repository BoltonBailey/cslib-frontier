/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.DominatingSet
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.Problems.Graph.SelectedVertices
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Dominating Set is in `W[2]`

The circuit of a graph (`DominatingSet.toCircuit`) has one input for each distinct declared vertex,
read as membership in a set of vertices. It takes for every vertex the disjunction of the inputs in
its closed neighborhood, the vertex itself and its neighbors, and outputs the conjunction of these
disjunctions. So it outputs `true` exactly when the set is dominating, and it has a satisfying
input with `k` ones exactly when the graph has a dominating set of `k` vertices
(`DominatingSet.toCircuit_satisfiableWithWeight_iff`). It has depth at most `2`, hence weft at most
`2`. Building it is polynomial-time, so exact-`k` `DominatingSet` fpt-reduces to `WCS 2 2` and
belongs to the library's encoded class `W 2 encDominatingSet (·.bound)` (`DominatingSet_mem_W`).

Isolated vertices, the empty graph and targets above the number of vertices need no special case: a
closed neighborhood contains its vertex, the empty conjunction is `true` on the empty input, and no
input has more ones than its length.

### Scope and classical background

* `DominatingSet` requires a dominating set of *exactly* `k` distinct declared vertices and rejects
  `k > |V(G)|`, whereas Cygan et al., *Parameterized Algorithms*, Section 13.3 (Definition 13.16,
  p. 437; Proposition 13.20, p. 438, authors' May 30, 2016 PDF) [CyganEtAl2015] state membership for
  at-most-`k` domination and effective parameter bounds.
* `W 2` is the library's `FPTReducible`-closure of `WCS 2 d` (arbitrary parameter functions `h` and
  straight-line `WCS 2 2` circuits); the witness `DominatingSet.fptReducible_WCS` keeps the
  parameter unchanged (`h := id`).

## Main definitions

* `Cslib.Complexity.DominatingSet.closedNeighborhoods`: the closed neighborhoods of a graph as
  lists of positions of distinct vertices.
* `Cslib.Complexity.DominatingSet.toCircuit`, `Cslib.Complexity.DominatingSet.toWCS`: the circuit
  of a graph, and the instance of `WCS 2 2` of a graph and a target.

## Main results

* `Cslib.Complexity.DominatingSet.toWCS_mem_WCS_iff`: correctness of the reduction.
* `Cslib.Complexity.DominatingSet.fptReducible_WCS`: `DominatingSet` fpt-reduces to `WCS 2 2`.
* `Cslib.Complexity.DominatingSet_mem_W`: `DominatingSet` is in the library's encoded class `W[2]`.

## References

* [M. Cygan et al., *Parameterized Algorithms*, Section 13.3, pp. 437–438][CyganEtAl2015]
  (classical at-most-`k` background; authors' May 30, 2016 PDF)
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

namespace DominatingSet

/-- The closed neighborhoods of the distinct declared vertices of `G`, as lists of positions in
`G.distinctVertices`. -/
@[expose]
def closedNeighborhoods (G : Graph) : List (List ℕ) :=
  G.distinctVertices.map fun v =>
    (G.distinctVertices.filter fun w => decide (w = v) || G.adjBool v w).map fun w =>
      G.distinctVertices.idxOf w

/-- The gates of the circuit on `n` inputs for the lists `N` of inputs: the disjunction of every
list, and the conjunction of these disjunctions. -/
private def circuitGates (n : ℕ) (N : List (List ℕ)) : List (Unbounded.Op × List ℕ) :=
  N.map (fun l => (.or l.length, l)) ++ [(.and N.length, (List.range N.length).map (n + ·))]

/-- The code of the circuit of `G`: its gates, and as output the final conjunction. -/
def circuitCode (G : Graph) : List (Unbounded.Op × List ℕ) × List ℕ :=
  (circuitGates G.distinctVertices.length (closedNeighborhoods G),
    [G.distinctVertices.length + (closedNeighborhoods G).length])

/-- Unfolding of `circuitCode G` in terms of `closedNeighborhoods G`. -/
theorem circuitCode_eq (G : Graph) :
    circuitCode G =
      ((closedNeighborhoods G).map (fun l => (.or l.length, l)) ++
        [(.and (closedNeighborhoods G).length,
          (List.range (closedNeighborhoods G).length).map (G.distinctVertices.length + ·))],
        [G.distinctVertices.length + (closedNeighborhoods G).length]) := by
  rfl

private theorem lt_of_mem_closedNeighborhoods {G : Graph} {l : List ℕ}
    (hl : l ∈ closedNeighborhoods G) : ∀ i ∈ l, i < G.distinctVertices.length := by
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hl
  intro i hi
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
  exact List.idxOf_lt_length_iff.2 (List.mem_filter.1 hw).1

private theorem isCodeFrom_circuitGates {n : ℕ} {N : List (List ℕ)}
    (hN : ∀ l ∈ N, ∀ i ∈ l, i < n) :
    Program.IsCodeFrom Unbounded.signature n 0 (circuitGates n N) := by
  rw [circuitGates, Program.isCodeFrom_append]
  refine ⟨Program.isCodeFrom_of_forall fun _ hg => ?_,
    Program.isCodeFrom_of_forall fun _ hg => ?_⟩ <;>
  · simp only [List.mem_map, List.mem_singleton] at hg
    grind

private theorem isSome_ofCode_circuitCode (G : Graph) :
    (Circuit.ofCode G.distinctVertices.length 1 (circuitCode G) :
      Option (Circuit Unbounded.signature _ 1)).isSome :=
  (Circuit.isSome_ofCode_iff ..).2
    ⟨isCodeFrom_circuitGates fun _ => lt_of_mem_closedNeighborhoods, rfl, by
      simp [circuitCode, circuitGates]⟩

/-- **The circuit of a graph**: one input for each distinct declared vertex, and the gates of
`circuitCode`. -/
def toCircuit (G : Graph) : Σ n, Circuit Unbounded.signature n 1 :=
  ⟨G.distinctVertices.length,
    (Circuit.ofCode _ 1 (circuitCode G)).get (isSome_ofCode_circuitCode G)⟩

/-- The code of the circuit of `G` is `circuitCode G`. -/
theorem code_toCircuit (G : Graph) : (toCircuit G).2.code = circuitCode G :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- On inputs `x`, the final conjunction is `true` exactly when every list of `N` has a `true`
input. -/
private theorem evalCode_circuitGates {n : ℕ} {N : List (List ℕ)} (hN : ∀ l ∈ N, ∀ i ∈ l, i < n)
    (x : List Bool) (hx : x.length = n) :
    (evalCode Unbounded.interpretation false x (circuitGates n N)).getD (n + N.length) false =
      decide (∀ l ∈ N, ∃ i ∈ l, x.getD i false = true) := by
  subst hx
  have h1 : evalCode Unbounded.interpretation false x
      (N.map fun l => (Unbounded.Op.or l.length, l)) =
        x ++ N.map fun l => decide (∃ i ∈ l, x.getD i false = true) := by
    rw [evalCode_layer _ _ _ _ (by simpa using hN), List.map_map]
    refine congrArg (x ++ ·) (List.map_congr_left fun l _ => ?_)
    simp [List.exists_mem_iff_getElem, Fin.exists_iff]
  rw [circuitGates, evalCode_append, h1, evalCode_layer _ _ _ _ (by grind),
    List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_append, List.length_map, Nat.sub_self, List.map_singleton,
    List.getD_cons_zero, Unbounded.interpretation_and, decide_eq_decide,
    List.forall_mem_iff_getElem, Fin.forall_iff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [List.getElem?_eq_getElem (by simpa using hj), Option.elim_some, List.getElem_map,
    List.getElem_range, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    decide_eq_true_eq]

private theorem eval_toCircuit (G : Graph) (x : BitString (toCircuit G).1) :
    (toCircuit G).2.eval Unbounded.interpretation x 0 =
      decide (∀ l ∈ closedNeighborhoods G, ∃ i ∈ l, (List.ofFn x).getD i false = true) := by
  rw [Circuit.eval_eq_getD _ _ false,
    show ((toCircuit G).2.outputs 0).toNat = (circuitCode G).2.headD 0 from
      congrArg (fun c => c.2.headD 0) (code_toCircuit G),
    code_toCircuit]
  exact evalCode_circuitGates (fun _ => lt_of_mem_closedNeighborhoods) _ List.length_ofFn

private theorem closedNeighborhoods_iff (G : Graph) (x : BitString G.distinctVertices.length) :
    (∀ l ∈ closedNeighborhoods G, ∃ i ∈ l, (List.ofFn x).getD i false = true) ↔
      ∀ v ∈ G.vertices, v ∈ G.selectedVertices x ∨
        ∃ s ∈ G.selectedVertices x, G.toSimpleGraph.Adj v s := by
  simp only [closedNeighborhoods, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, exists_exists_and_eq_and, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, Graph.adjBool_eq_true_iff, Graph.mem_selectedVertices,
    Graph.mem_distinctVertices]
  grind

/-- **Correctness of the circuit.** The circuit of `G` has a satisfying input with `k` ones exactly
when `G` has a dominating set of `k` declared vertices. -/
theorem toCircuit_satisfiableWithWeight_iff (G : Graph) (k : ℕ) :
    (toCircuit G).2.SatisfiableWithWeight Unbounded.interpretation k ↔
      (⟨G, k⟩ : DominatingSetInstance) ∈ DominatingSet := by
  simp only [Circuit.SatisfiableWithWeight, eval_toCircuit, decide_eq_true_eq,
    mem_DominatingSet_iff]
  exact (exists_congr fun x => and_congr_right' (closedNeighborhoods_iff G x)).trans
    (Graph.exists_selectedVertices_iff (p := fun S => ∀ v ∈ G.vertices, v ∈ S ∨
      ∃ s ∈ S, G.toSimpleGraph.Adj v s))

private theorem le_two_of_mem_evalCode_circuitGates {n : ℕ} {N : List (List ℕ)}
    (hN : ∀ l ∈ N, ∀ i ∈ l, i < n) :
    ∀ v ∈ evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0 (List.replicate n 0)
      (circuitGates n N), v ≤ 2 := by
  rw [circuitGates, evalCode_append]
  exact le_of_mem_evalCode_depth_layer (D := 1) (c := 1) _ _ _ (by simp [length_evalCode])
    (le_of_mem_evalCode_depth_layer (D := 0) (c := 1) _ _ _ (by simpa using hN)
      (fun _ hv => (List.eq_of_mem_replicate hv).le) (by simp)) (by simp)

/-- The circuit of a graph has depth at most `2`. -/
theorem depth_toCircuit_le (G : Graph) : (toCircuit G).2.depth ≤ 2 :=
  Circuit.depthWith_one _ ▸ Circuit.depthWith_le_of_evalCode _ _ fun v hv =>
    le_two_of_mem_evalCode_circuitGates (fun _ => lt_of_mem_closedNeighborhoods) v
      (code_toCircuit G ▸ hv)

/-- The circuit of a graph has weft at most `2`. -/
theorem weft_toCircuit_le (G : Graph) : (toCircuit G).2.weft ≤ 2 :=
  (Circuit.weft_le_depth _).trans (depth_toCircuit_le G)

/-- **The instance of `WCS 2 2` of a graph and a target**: the circuit of the graph, with the target
as weight. -/
def toWCS (x : DominatingSetInstance) : WCSInstance 2 2 :=
  ⟨⟨toCircuit x.graph, weft_toCircuit_le x.graph, depth_toCircuit_le x.graph⟩, x.bound⟩

/-- The instance of `WCS 2 2` of `x` is a yes-instance exactly when `x.graph` has a dominating set
of `x.bound` declared vertices. -/
theorem toWCS_mem_WCS_iff (x : DominatingSetInstance) :
    toWCS x ∈ WCS 2 2 ↔ x ∈ DominatingSet :=
  toCircuit_satisfiableWithWeight_iff x.graph x.bound

private theorem computableInPolyTime_circuitCode :
    ComputableInPolyTime circuitCode encGraph (Circuit.encCode Unbounded.encOp) := by
  have _ : ComputableInPolyTime closedNeighborhoods encGraph (encList (encList encUnary)) := by
    fun_prop [closedNeighborhoods]
  have _ := Unbounded.computableInPolyTime_and
  have _ := Unbounded.computableInPolyTime_or
  have _ := ComputableInPolyTime.unary_to_binary
  have _ : ComputableInPolyTime (fun G => (closedNeighborhoods G).map fun l =>
      (Unbounded.Op.or l.length, l.map id)) encGraph
      (encList (Circuit.encGate Unbounded.encOp)) := by fun_prop
  simp only [List.map_id] at *
  polytime [circuitCode, circuitGates]

/-- Building the instance of `WCS 2 2` is polynomial-time. -/
theorem computableInPolyTime_toWCS :
    ComputableInPolyTime toWCS encDominatingSet (encWCS 2 2) := by
  have _ := computableInPolyTime_circuitCode
  have _ := Graph.computableInPolyTime_distinctVertices
  exact (by fun_prop : ComputableInPolyTime
      (fun x : DominatingSetInstance =>
        ((x.graph.distinctVertices.length, circuitCode x.graph), x.bound))
      encDominatingSet
      (encProd (encProd encUnary (Circuit.encCode Unbounded.encOp)) encNat)).of_enc_eq
    fun ⟨G, k⟩ => by
      simp only [toWCS, encWCS_apply, encProd_apply, encWeftCircuit_apply, Circuit.encCircuit_apply,
        code_toCircuit]
      rfl

/-- **Exact-`k` `DominatingSet` fpt-reduces to `WCS 2 2`**, keeping the parameter (`h := id`). -/
theorem fptReducible_WCS :
    FPTReducible encDominatingSet (encWCS 2 2) (·.bound) WCSInstance.weight DominatingSet
      (WCS 2 2) :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_toWCS (h := id)
    (fun _ => le_rfl) fun x => (toWCS_mem_WCS_iff x).symm

end DominatingSet

/-- **Exact-`k` `DominatingSet` belongs to the library's encoded class `W[2]`**
(`W 2 encDominatingSet (·.bound)`). Background: Cygan et al., *Parameterized Algorithms*,
Section 13.3 (Definition 13.16, p. 437; Proposition 13.20, p. 438, authors' May 30, 2016 PDF)
[CyganEtAl2015] for at-most-`k` domination and effective parameter bounds. -/
theorem DominatingSet_mem_W : DominatingSet ∈ W 2 encDominatingSet (·.bound) :=
  ⟨2, DominatingSet.fptReducible_WCS⟩

end Cslib.Complexity
