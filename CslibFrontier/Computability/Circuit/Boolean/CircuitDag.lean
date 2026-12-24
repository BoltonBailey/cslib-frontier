/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ParallelCode

/-!
# Gate and output counts for shared Boolean circuit descriptions

A `Dag` stores a list of raw circuit constructions. Multiple parents may refer to
the same earlier node. The fold expands each reference when it assembles the gate list.
`Dag.ChildrenEarlier` requires exactly that each child precede its parent. The raw
data may still have an out-of-range root, incorrect arities or invalid wire numbers.

`Dag.code` builds lists of gates and outputs with the raw code combinators.
`Dag.size` and `Dag.outputs` compute the lengths directly, even when a referenced
construction is used more than once. Missing nodes are assigned empty code.
These results concern lengths. Evaluation of well-typed circuits needs separate
hypotheses on the nodes and their wire maps.

## Main definitions

* `DagWireMap`, `DagSubstMap`, `DagCodeFamily`: evaluation of wire maps, substitutions and code
  families.
* `DagNode`: one construction step; `DagNode.children` lists the nodes it refers to.
* `Dag`, `Dag.ChildrenEarlier` give a rooted list and the child ordering predicate.
* `Dag.fold`: well-founded recursion over a `Dag`; `Dag.code`, `Dag.size` and `Dag.outputs` are
  folds.
* `Dag.table` tabulates a fold by extending an array of completed node values.

## Main results

* `Dag.table_eq_map`, `Dag.getD_table`: the table tabulates precisely the recursive fold.
* `Dag.table_eq_foldl`: the table is a left fold over the node list.
* `Dag.code_of_getElem?`: the code of a node is its construction applied to its children's codes.
* `Dag.size_eq_length`, `Dag.outputs_eq_length`: the arithmetic bookkeeping agrees with the code.
-/

public section

namespace Cslib.Circuits.Boolean

open Circuit

/-! ### Abstract maps -/

/-- Wire maps: output `j` of a wiring node described by `f` is wire `wire f j` of its input. -/
class DagWireMap (W : Type*) where
  /-- The input wire read by output `j`. -/
  wire : W → ℕ → ℕ

/-- Substitutions: output `j` of a substitution node described by `ρ` reads input `i` when
`subst ρ j = .inl i`, and the constant `b` when `subst ρ j = .inr b`. -/
class DagSubstMap (S : Type*) where
  /-- The input or constant read by output `j`. -/
  subst : S → ℕ → ℕ ⊕ Bool

/-- Families of raw codes: `member fam t` is the code of member `t`. -/
class DagCodeFamily (F : Type*) where
  /-- The raw code of member `t`. -/
  member : F → ℕ → List (Op × List ℕ) × List ℕ

/-- A list of wire numbers is the wire map reading entry `j` (zero past its end). -/
instance : DagWireMap (List ℕ) := ⟨fun l j => l.getD j 0⟩

/-- A list of inputs and constants is a substitution (constant `false` past its end). -/
instance : DagSubstMap (List (ℕ ⊕ Bool)) := ⟨fun l j => l.getD j (.inr false)⟩

/-- A list of raw codes is a code family (empty codes past its end). -/
instance : DagCodeFamily (List (List (Op × List ℕ) × List ℕ)) := ⟨fun l t => l.getD t ([], [])⟩

/-! ### Raw codes of the remaining combinators -/

/-- The wire of a substitution output on `n` inputs: an input keeps its number, and the constants
`false` and `true` are the two gates `n` and `n + 1` in this raw convention. Agreement with
`substituteCircuit` requires a separate proof. -/
@[expose] def dagSubstWire (n : ℕ) (x : ℕ ⊕ Bool) : ℕ :=
  x.elim id fun b => n + if b then 1 else 0

/-- Raw propagation gates after `processed` records, without a typed circuit comparison. -/
@[expose] def dagPropagateGates (count : ℕ) : ℕ → List (Op × List ℕ)
  | 0 => [(.const false, [])]
  | j + 1 => dagPropagateGates count j ++
      [(.and, [count + j, 2 * count + 2 * j]), (.or, [j, 2 * count + 2 * j + 1])]

/-- Raw propagation code. Agreement with `propagateCircuit` is a separate question. -/
@[expose] def dagPropagateCode (count : ℕ) : List (Op × List ℕ) × List ℕ :=
  (dagPropagateGates count count, (List.range count).map fun j => 2 * count + 2 * (j + 1))

/-- Processing each record adds two gates after the initial constant. -/
@[simp] theorem length_dagPropagateGates (count processed : ℕ) :
    (dagPropagateGates count processed).length = 1 + 2 * processed := by
  induction processed with
  | zero => rfl
  | succ j ih => simp [dagPropagateGates, ih]; omega

/-- The full propagation code has two gates per record and one constant. -/
@[simp] theorem length_dagPropagateCode (count : ℕ) :
    (dagPropagateCode count).1.length = 1 + 2 * count :=
  length_dagPropagateGates count count

/-- The propagation code has one output per record. -/
@[simp] theorem length_dagPropagateCode_outputs (count : ℕ) :
    (dagPropagateCode count).2.length = count := by
  simp [dagPropagateCode]

/-! ### Nodes -/

/-- One construction step of a `Dag`. Natural-number fields `d`, `c`, `a`, `b`, `op`, `unit`
are node indices; `n` (and `p`) are input counts. -/
inductive DagNode (W S F : Type*) where
  /-- An explicit code on `n` inputs. -/
  | leaf (n : ℕ) (code : List (Op × List ℕ) × List ℕ)
  /-- Member `t` of a code family, on `n` inputs. -/
  | gen (n : ℕ) (fam : F) (t : ℕ)
  /-- `Circuit.comp`: node `d` after node `c`, where `c` has `n` inputs. -/
  | comp (n d c : ℕ)
  /-- `Circuit.append`: nodes `c` and `d` on the same `n` inputs. -/
  | append (n c d : ℕ)
  /-- `Circuit.replicate`: `k` copies of node `c` on `n` inputs each. -/
  | replicate (n k c : ℕ)
  /-- `Circuit.parallel`: node `a` on `n` inputs beside node `b` on `p` inputs. -/
  | parallel (n p a b : ℕ)
  /-- `Circuit.wiring`: `m` outputs selected from `n` inputs by `f`. -/
  | wire (n m : ℕ) (f : W)
  /-- `substituteCircuit`: `m` outputs, each an input among `n` or a shared constant. -/
  | subst (n m : ℕ) (ρ : S)
  /-- `Circuit.pi`: members `0, …, k - 1` of a family on the same `n` inputs. -/
  | pi (n k : ℕ) (fam : F)
  /-- `Circuit.balanced`: members `0, …, k - 1` of a family on `n` inputs, combined by node `op`
  along a balanced tree, or node `unit` if `k = 0`. -/
  | balanced (n op unit k : ℕ) (fam : F)
  /-- `propagateCircuit count`: linear-size segmented OR-propagation chain on `count + count`
  inputs. -/
  | propagate (count : ℕ)

namespace DagNode

variable {W S F : Type*}

/-- The nodes referred to by a node. -/
@[expose] def children : DagNode W S F → List ℕ
  | .leaf .. | .gen .. | .wire .. | .subst .. | .pi .. | .propagate .. => []
  | .comp _ d c => [d, c]
  | .append _ c d => [c, d]
  | .replicate _ _ c => [c]
  | .parallel _ _ a b => [a, b]
  | .balanced _ op unit _ _ => [op, unit]

variable [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]

/-- The code of a node, given the codes `get j` of the nodes it refers to. -/
@[expose] def eval (get : ℕ → List (Op × List ℕ) × List ℕ) :
    DagNode W S F → List (Op × List ℕ) × List ℕ
  | .leaf _ cd => cd
  | .gen _ fam t => DagCodeFamily.member fam t
  | .comp n d c => compCode n (get d) (get c)
  | .append n c d => appendCode n (get c) (get d)
  | .replicate n k c => replicateCode n k (get c)
  | .parallel n p a b => parallelCode n p (get a) (get b)
  | .wire _ m f => ([], (List.range m).map (DagWireMap.wire f))
  | .subst n m ρ => ([(.const false, []), (.const true, [])],
      (List.range m).map fun j => dagSubstWire n (DagSubstMap.subst ρ j))
  | .pi n k fam => appendCodes n ((List.range k).map (DagCodeFamily.member fam))
  | .balanced n op unit k fam =>
      balancedCode n (get op) (get unit) ((List.range k).map (DagCodeFamily.member fam))
  | .propagate count => dagPropagateCode count

/-- The gate count of a node, given the gate counts `get j` of the nodes it refers to. -/
@[expose] def sizeStep (x : DagNode W S F) (get : ℕ → ℕ) : ℕ :=
  match x with
  | .leaf _ cd => cd.1.length
  | .gen _ fam t => (DagCodeFamily.member fam t).1.length
  | .comp _ d c => get c + get d
  | .append _ c d => get c + get d
  | .replicate _ k c => k * get c
  | .parallel _ _ a b => get a + get b
  | .wire .. => 0
  | .subst .. => 2
  | .pi _ k fam => ((List.range k).map fun t => (DagCodeFamily.member fam t).1.length).sum
  | .balanced _ op unit k fam =>
      if k = 0 then get unit else
        ((List.range k).map fun t => (DagCodeFamily.member fam t).1.length).sum +
          (k - 1) * get op
  | .propagate count => 1 + 2 * count

/-- The output count of a node, given the output counts `get j` of the nodes it refers to. -/
@[expose] def outputsStep (x : DagNode W S F) (get : ℕ → ℕ) : ℕ :=
  match x with
  | .leaf _ cd => cd.2.length
  | .gen _ fam t => (DagCodeFamily.member fam t).2.length
  | .comp _ d _ => get d
  | .append _ c d => get c + get d
  | .replicate _ k c => k * get c
  | .parallel _ _ a b => get a + get b
  | .wire _ m _ | .subst _ m _ => m
  | .pi _ k fam => ((List.range k).map fun t => (DagCodeFamily.member fam t).2.length).sum
  | .balanced _ op unit k fam =>
      if k = 0 then get unit else if k = 1 then (DagCodeFamily.member fam 0).2.length
      else get op
  | .propagate count => count

/-- A node's code depends only on its children's codes. -/
theorem eval_congr (x : DagNode W S F) {g g' : ℕ → List (Op × List ℕ) × List ℕ}
    (h : ∀ j ∈ x.children, g j = g' j) : x.eval g = x.eval g' := by
  cases x <;> simp_all [eval, children]

omit [DagWireMap W] [DagSubstMap S] in
/-- A node's gate count depends only on its children's gate counts. -/
theorem sizeStep_congr (x : DagNode W S F) {g g' : ℕ → ℕ}
    (h : ∀ j ∈ x.children, g j = g' j) : x.sizeStep g = x.sizeStep g' := by
  cases x <;> simp_all [sizeStep, children]

omit [DagWireMap W] [DagSubstMap S] in
/-- A node's output count depends only on its children's output counts. -/
theorem outputsStep_congr (x : DagNode W S F) {g g' : ℕ → ℕ}
    (h : ∀ j ∈ x.children, g j = g' j) : x.outputsStep g = x.outputsStep g' := by
  cases x <;> simp_all [outputsStep, children]

/-- The gate count step computes the length of the code step. -/
theorem sizeStep_eq (x : DagNode W S F) (get : ℕ → List (Op × List ℕ) × List ℕ) :
    x.sizeStep (fun j => (get j).1.length) = (x.eval get).1.length := by
  cases x with
  | balanced n op unit k fam =>
    simp only [sizeStep, eval]
    split_ifs with hk
    · subst hk
      simp [balancedCode_eq_balancedFold]
    · rw [length_balancedCode _ _ _ (by simpa [List.eq_nil_iff_length_eq_zero] using hk)]
      simp [Function.comp_def]
  | _ => simp [sizeStep, eval, Nat.add_comm, List.length_flatMap, Function.comp_def]

/-- The output count step computes the output count of the code step. -/
theorem outputsStep_eq (x : DagNode W S F) (get : ℕ → List (Op × List ℕ) × List ℕ) :
    x.outputsStep (fun j => (get j).2.length) = (x.eval get).2.length := by
  cases x with
  | balanced n op unit k fam =>
    simp only [outputsStep, eval]
    split_ifs with h0 h1
    · subst h0
      simp [balancedCode_eq_balancedFold]
    · subst h1
      simp [balancedCode_eq_balancedFold]
    · rw [length_balancedCode_outputs _ _ _ (by simp; omega)]
  | _ => simp [outputsStep, eval, List.length_flatMap, Function.comp_def]

end DagNode

/-! ### Dags -/

/-- Raw circuit constructions with sharing. `Dag.ChildrenEarlier` checks the order of children.
The circuit described is that of node `root`. -/
structure Dag (W S F : Type*) where
  /-- The construction steps, in an order in which children precede parents. -/
  nodes : List (DagNode W S F)
  /-- The node whose circuit is described. -/
  root : ℕ

namespace Dag

variable {W S F : Type*}

/-- Children precede parents: every node refers only to nodes with smaller indices. -/
@[expose] def ChildrenEarlier (D : Dag W S F) : Prop :=
  ∀ i (hi : i < D.nodes.length), ∀ j ∈ D.nodes[i].children, j < i

/-- Recursion over a `Dag`: the value at node `i` is `step` of node `i`, given the values at
earlier nodes. Missing nodes, and references to nodes that are not earlier, give `junk`. -/
def fold {α : Sort*} (D : Dag W S F) (step : DagNode W S F → (ℕ → α) → α) (junk : α) (i : ℕ) :
    α :=
  match D.nodes[i]? with
  | none => junk
  | some x => step x fun j => if _h : j < i then D.fold step junk j else junk
termination_by i

section Table

variable {α : Type*} (D : Dag W S F) (step : DagNode W S F → (ℕ → α) → α) (junk : α)

private def tableStep (acc : Array α) (x : DagNode W S F) : Array α :=
  acc.push (step x fun j => acc[j]?.getD junk)

/-- Tabulate the fold in one left-to-right pass. The step at each node reads earlier values
from the array accumulated so far. A self-reference or a forward reference yields `junk`. -/
def table : List α :=
  (D.nodes.foldl (tableStep step junk) #[]).toList

/-- The entire table lists the fold values in node order. -/
theorem table_eq_map : D.table step junk = (List.range D.nodes.length).map (D.fold step junk) := by
  have hprefix (m : ℕ) (hm : m ≤ D.nodes.length) :
      ((D.nodes.take m).foldl (tableStep step junk) #[]).toList =
        (List.range m).map (D.fold step junk) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hlt : m < D.nodes.length := hm
      have hx : D.nodes[m]? = some D.nodes[m] := List.getElem?_eq_getElem hm
      rw [List.take_add_one, hx, Option.toList_some, List.foldl_append, List.foldl_cons,
        List.foldl_nil, tableStep, Array.toList_push, ih hlt.le, List.range_succ,
        List.map_append, List.map_singleton]
      congr 2
      rw [fold, hx]
      congr 1
      funext j
      rw [← Array.getElem?_toList, ih hlt.le]
      split_ifs with hj
      · simp [hj]
      · simp [Nat.le_of_not_lt hj]
  simpa only [table, List.take_length] using hprefix _ le_rfl

/-- Tabulation agrees with the recursive fold, including at indices past the last node. -/
theorem getD_table (i : ℕ) : (D.table step junk).getD i junk = D.fold step junk i := by
  rw [table_eq_map, List.getD_eq_getElem?_getD]
  by_cases hi : i < D.nodes.length
  · simp [hi]
  · rw [fold, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    simp [Nat.le_of_not_lt hi]

/-- The table is a left fold over the node steps. Each step reads the values listed so far,
and `junk` past their end. -/
theorem table_eq_foldl :
    D.table step junk = (D.nodes.map step).foldl
      (fun acc run => acc ++ [run fun j => acc.getD j junk]) [] := by
  rw [table, List.foldl_map]
  symm
  apply List.foldl_hom Array.toList (g₁ := tableStep step junk) (init := #[])
  intro acc x
  simp [tableStep, List.getD_eq_getElem?_getD]

end Table

variable [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]

/-- The raw code of node `i`, in the format of `Circuit.code`. -/
def code (D : Dag W S F) : ℕ → List (Op × List ℕ) × List ℕ :=
  D.fold (fun x get => x.eval get) ([], [])

/-- The gate count of node `i`, computed without the code. -/
@[expose] def size (D : Dag W S F) : ℕ → ℕ :=
  D.fold DagNode.sizeStep 0

/-- The output count of node `i`, computed without the code. -/
@[expose] def outputs (D : Dag W S F) : ℕ → ℕ :=
  D.fold DagNode.outputsStep 0

/-! #### Unfolding -/

section Fold

variable {α : Sort*} (D : Dag W S F) (step : DagNode W S F → (ℕ → α) → α) (junk : α)

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- A missing node folds to `junk`. -/
theorem fold_of_getElem?_eq_none {i : ℕ} (h : D.nodes[i]? = none) : D.fold step junk i = junk := by
  rw [fold, h]

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- The fold at a node whose children are earlier nodes is `step` of the fold at its children. -/
theorem fold_of_getElem? {i : ℕ} {x : DagNode W S F} (h : D.nodes[i]? = some x)
    (hc : ∀ j ∈ x.children, j < i)
    (hstep : ∀ g g' : ℕ → α, (∀ j ∈ x.children, g j = g' j) → step x g = step x g') :
    D.fold step junk i = step x (D.fold step junk) := by
  rw [fold, h]
  exact hstep _ _ fun j hj => by simp [hc j hj]

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- The fold at a present node is `step` of the fold at the earlier nodes, with `junk` for the
other references. -/
theorem fold_eq_of_getElem? {i : ℕ} {x : DagNode W S F} (h : D.nodes[i]? = some x) :
    D.fold step junk i = step x fun j => if j < i then D.fold step junk j else junk := by
  rw [fold, h]
  simp only [dite_eq_ite]

end Fold

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- In a well-formed `Dag`, the children of a present node are earlier nodes. -/
theorem ChildrenEarlier.lt {D : Dag W S F} (hD : D.ChildrenEarlier) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) {j : ℕ} (hj : j ∈ x.children) : j < i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hD i hi j hj

/-- The code of a node whose children are earlier nodes is its construction applied to their
codes. -/
theorem code_of_getElem? (D : Dag W S F) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) (hc : ∀ j ∈ x.children, j < i) :
    D.code i = x.eval D.code :=
  D.fold_of_getElem? _ _ h hc fun _ _ => x.eval_congr

/-- In a well-formed `Dag`, the code of a node is its construction applied to its children's
codes. -/
theorem ChildrenEarlier.code_eq {D : Dag W S F} (hD : D.ChildrenEarlier) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) : D.code i = x.eval D.code :=
  D.code_of_getElem? h fun _ => hD.lt h

/-- A missing node has the empty code. -/
theorem code_of_getElem?_eq_none (D : Dag W S F) {i : ℕ} (h : D.nodes[i]? = none) :
    D.code i = ([], []) :=
  D.fold_of_getElem?_eq_none _ _ h

/-- The code of a node depends only on the nodes up to it, so appending nodes does not change
it. -/
theorem code_eq_of_isPrefix {D D' : Dag W S F} (h : D.nodes <+: D'.nodes) {i : ℕ}
    (hi : i < D.nodes.length) : D'.code i = D.code i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hx : D'.nodes[i]? = D.nodes[i]? :=
      (List.prefix_iff_getElem?.1 h i hi).trans (List.getElem?_eq_getElem hi).symm
    rw [code, code, fold, fold, hx]
    split
    · rfl
    · congr 1
      funext j
      split_ifs with hj
      · exact ih j hj (hj.trans hi)
      · rfl

/-! #### Arithmetic bookkeeping -/

/-- A count that vanishes on empty code and commutes with the code step can be
computed by a fold, even for raw descriptions with missing or forward references. -/
theorem fold_count (D : Dag W S F)
    (count : List (Op × List ℕ) × List ℕ → ℕ) (step : DagNode W S F → (ℕ → ℕ) → ℕ)
    (empty : count ([], []) = 0)
    (comm : ∀ x (get : ℕ → List (Op × List ℕ) × List ℕ),
      step x (fun j => count (get j)) = count (x.eval get)) (i : ℕ) :
    D.fold step 0 i = count (D.code i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    conv_lhs => rw [fold]
    conv_rhs => rw [code, fold]
    cases D.nodes[i]? with
    | none => exact empty.symm
    | some x =>
      simp only [← comm]
      apply congrArg (step x)
      funext j
      by_cases hj : j < i
      · simpa only [hj, ↓reduceDIte, code] using ih j hj
      · simp only [hj, ↓reduceDIte, empty]

/-- The arithmetic gate count agrees with the gate list for every raw description. -/
theorem size_eq_length (D : Dag W S F) (i : ℕ) : D.size i = (D.code i).1.length :=
  fold_count D (fun c => c.1.length) DagNode.sizeStep rfl DagNode.sizeStep_eq i

/-- The arithmetic output count agrees with the output list for every raw description. -/
theorem outputs_eq_length (D : Dag W S F) (i : ℕ) : D.outputs i = (D.code i).2.length :=
  fold_count D (fun c => c.2.length) DagNode.outputsStep rfl DagNode.outputsStep_eq i

omit [DagWireMap W] [DagSubstMap S] in
/-- The arithmetic gate count of a node in terms of its children's. -/
theorem size_of_getElem? (D : Dag W S F) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) (hc : ∀ j ∈ x.children, j < i) :
    D.size i = x.sizeStep D.size :=
  D.fold_of_getElem? _ _ h hc fun _ _ => x.sizeStep_congr

omit [DagWireMap W] [DagSubstMap S] in
/-- The arithmetic output count of a node in terms of its children's. -/
theorem outputs_of_getElem? (D : Dag W S F) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) (hc : ∀ j ∈ x.children, j < i) :
    D.outputs i = x.outputsStep D.outputs :=
  D.fold_of_getElem? _ _ h hc fun _ _ => x.outputsStep_congr

end Dag

end Cslib.Circuits.Boolean
