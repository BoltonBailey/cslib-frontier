/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDag
public import CslibFrontier.Computability.Circuit.Encoding.ArgumentSlots

/-!
# Cached counts for shared circuit descriptions

A query for an individual gate, output or argument needs the sizes of earlier blocks.
Each of the three tables in `Dag.cache` is computed by one left-to-right pass over
the nodes. For a family of codes the step can use supplied prefix sums instead of
visiting every member. The results below specify the values, with no assumption on
how the family computes these sums.

## Main definitions

* `Dag.aritySum` counts argument occurrences, including repeated uses of a wire.
* `DagCodeFamilySums` supplies prefix sums of the three counts over a family.
* `DagCache.Valid` states that the cached counts agree with the expanded codes.

## Main results

* `Dag.aritySum_eq_length` identifies the arithmetic count with the number of slots.
* `Dag.cache_valid` applies to every raw description. The arithmetic and code folds
  both use empty data for missing nodes and forward references.
-/

public section

namespace Cslib.Circuits.Boolean

open Circuit

variable {W S F : Type*}

/-- Sum a code statistic over the first `k` members of a family. -/
@[expose] def dagPrefix (q : List (Op × List ℕ) × List ℕ → ℕ)
    (B : ℕ → List (Op × List ℕ) × List ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun t => q (B t)).sum

/-- One more member adds its statistic to the prefix sum. -/
theorem dagPrefix_succ (q : List (Op × List ℕ) × List ℕ → ℕ)
    (B : ℕ → List (Op × List ℕ) × List ℕ) (t : ℕ) :
    dagPrefix q B (t + 1) = dagPrefix q B t + q (B t) := by
  simp [dagPrefix, List.range_succ]

/-- Prefix sums grow with the number of members. -/
theorem dagPrefix_mono {q : List (Op × List ℕ) × List ℕ → ℕ}
    {B : ℕ → List (Op × List ℕ) × List ℕ} : Monotone (dagPrefix q B) :=
  monotone_nat_of_le_succ fun t =>
    (Nat.le_add_right _ (q (B t))).trans_eq (dagPrefix_succ q B t).symm

/-- Count the arguments of a gate list without constructing the list of positions. -/
@[expose] def dagArity (l : List (Op × List ℕ)) : ℕ := (l.map fun x => x.2.length).sum

/-- The first `processed` propagation steps contribute four input wires each. -/
theorem dagArity_dagPropagateGates (count processed : ℕ) :
    dagArity (dagPropagateGates count processed) = 4 * processed := by
  induction processed with
  | zero => rfl
  | succ j ih =>
    simp [dagArity, dagPropagateGates] at ih ⊢
    omega

/-- Prefix sums of member gate, output and argument counts of a code family, with their
specifications. They locate an entry of a family node among its members. -/
class DagCodeFamilySums (F : Type*) [DagCodeFamily F] where
  /-- The total gate count of members `0, …, t - 1`. -/
  memberSizeSum : F → ℕ → ℕ
  /-- The total output count of members `0, …, t - 1`. -/
  memberOutputSum : F → ℕ → ℕ
  /-- The total argument count of members `0, …, t - 1`. -/
  memberAritySum : F → ℕ → ℕ
  memberSizeSum_eq : ∀ fam t,
    memberSizeSum fam t = dagPrefix (·.1.length) (DagCodeFamily.member fam) t
  memberOutputSum_eq : ∀ fam t,
    memberOutputSum fam t = dagPrefix (·.2.length) (DagCodeFamily.member fam) t
  memberAritySum_eq : ∀ fam t,
    memberAritySum fam t = dagPrefix (dagArity ·.1) (DagCodeFamily.member fam) t

export DagCodeFamilySums (memberSizeSum memberOutputSum memberAritySum)

/-- A table of codes has the prefix sums computed from the table. -/
instance : DagCodeFamilySums (List (List (Op × List ℕ) × List ℕ)) where
  memberSizeSum l := dagPrefix (·.1.length) (DagCodeFamily.member l)
  memberOutputSum l := dagPrefix (·.2.length) (DagCodeFamily.member l)
  memberAritySum l := dagPrefix (dagArity ·.1) (DagCodeFamily.member l)
  memberSizeSum_eq _ _ := rfl
  memberOutputSum_eq _ _ := rfl
  memberAritySum_eq _ _ := rfl

namespace DagNode

variable [DagCodeFamily F]

/-- The argument count of a node, given the argument counts `get j` of the nodes it refers to. -/
@[expose] def aritySumStep (x : DagNode W S F) (get : ℕ → ℕ) : ℕ :=
  match x with
  | .leaf _ cd => dagArity cd.1
  | .gen _ fam t => dagArity (DagCodeFamily.member fam t).1
  | .comp _ d c => get c + get d
  | .append _ c d => get c + get d
  | .replicate _ k c => k * get c
  | .parallel _ _ a b => get a + get b
  | .wire .. | .subst .. => 0
  | .pi _ k fam => dagPrefix (dagArity ·.1) (DagCodeFamily.member fam) k
  | .balanced _ op unit k fam =>
      if k = 0 then get unit else
        dagPrefix (dagArity ·.1) (DagCodeFamily.member fam) k + (k - 1) * get op
  | .propagate count => 4 * count

/-- A node's argument count depends only on its children's argument counts. -/
theorem aritySumStep_congr (x : DagNode W S F) {g g' : ℕ → ℕ}
    (h : ∀ j ∈ x.children, g j = g' j) : x.aritySumStep g = x.aritySumStep g' := by
  cases x <;> simp_all [aritySumStep, children]

/-- The arithmetic step agrees with counting argument positions in the expanded code. -/
theorem aritySumStep_eq [DagWireMap W] [DagSubstMap S] (x : DagNode W S F)
    (get : ℕ → List (Op × List ℕ) × List ℕ) :
    x.aritySumStep (fun j => (argSlots (get j).1).length) = (argSlots (x.eval get).1).length := by
  cases x with
  | balanced n op unit k fam =>
    simp only [aritySumStep, eval]
    split_ifs with hk
    · subst hk
      simp [balancedCode_eq_balancedFold]
    · rw [length_argSlots_balancedCode _ _ _ (by simpa [List.eq_nil_iff_length_eq_zero] using hk)]
      simp [dagPrefix, dagArity, length_argSlots, Function.comp_def]
  | pi n k fam =>
    rw [aritySumStep, eval, argSlots_appendCodes, List.flatMap_map]
    simp [argSlots_flatMap_range, List.length_flatMap, dagPrefix, dagArity, length_argSlots]
  | propagate count =>
    rw [aritySumStep, eval, dagPropagateCode, length_argSlots]
    exact (dagArity_dagPropagateGates count count).symm
  | leaf | gen => simp [aritySumStep, eval, length_argSlots, dagArity]
  | wire | subst => rfl
  | _ =>
    simp [aritySumStep, eval, parallelCode, argSlots_appendCode, argSlots_compCode,
      argSlots_replicateCode, List.length_flatMap, argSlots]

variable [DagCodeFamilySums F]

/-- `sizeStep`, with family sums read from `DagCodeFamilySums`. -/
@[expose] def sizeStepFast (x : DagNode W S F) (get : ℕ → ℕ) : ℕ :=
  match x with
  | .pi _ k fam => memberSizeSum fam k
  | .balanced _ op unit k fam => if k = 0 then get unit else memberSizeSum fam k + (k - 1) * get op
  | x => x.sizeStep get

/-- `outputsStep`, with family sums read from `DagCodeFamilySums`. -/
@[expose] def outputsStepFast (x : DagNode W S F) (get : ℕ → ℕ) : ℕ :=
  match x with
  | .pi _ k fam => memberOutputSum fam k
  | .balanced _ op unit k fam =>
      if k = 0 then get unit else if k = 1 then memberOutputSum fam 1 else get op
  | x => x.outputsStep get

/-- `aritySumStep`, with family sums read from `DagCodeFamilySums`. -/
@[expose] def aritySumStepFast (x : DagNode W S F) (get : ℕ → ℕ) : ℕ :=
  match x with
  | .pi _ k fam => memberAritySum fam k
  | .balanced _ op unit k fam =>
      if k = 0 then get unit else memberAritySum fam k + (k - 1) * get op
  | x => x.aritySumStep get

private theorem sizeStepFast_eq :
    (sizeStepFast : DagNode W S F → (ℕ → ℕ) → ℕ) = sizeStep := by
  funext x get
  cases x <;> simp [sizeStepFast, sizeStep, DagCodeFamilySums.memberSizeSum_eq, dagPrefix]

private theorem outputsStepFast_eq :
    (outputsStepFast : DagNode W S F → (ℕ → ℕ) → ℕ) = outputsStep := by
  funext x get
  cases x <;> simp [outputsStepFast, outputsStep, DagCodeFamilySums.memberOutputSum_eq, dagPrefix]

private theorem aritySumStepFast_eq :
    (aritySumStepFast : DagNode W S F → (ℕ → ℕ) → ℕ) = aritySumStep := by
  funext x get
  cases x <;> simp [aritySumStepFast, aritySumStep, DagCodeFamilySums.memberAritySum_eq]

end DagNode

namespace Dag

variable [DagCodeFamily F]

/-- Compute the argument count by a fold on the description. -/
@[expose] def aritySum (D : Dag W S F) : ℕ → ℕ := D.fold DagNode.aritySumStep 0

/-- The argument count agrees with the position list of the raw code. -/
theorem aritySum_eq_length [DagWireMap W] [DagSubstMap S] (D : Dag W S F) (i : ℕ) :
    D.aritySum i = (argSlots (D.code i).1).length :=
  D.fold_count (fun c => (argSlots c.1).length) DagNode.aritySumStep rfl DagNode.aritySumStep_eq i

/-- The argument count at a node whose children all precede it. -/
theorem aritySum_of_getElem? (D : Dag W S F) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) (hc : ∀ j ∈ x.children, j < i) :
    D.aritySum i = x.aritySumStep D.aritySum :=
  D.fold_of_getElem? _ _ h hc fun _ _ => x.aritySumStep_congr

end Dag

/-- Per-node gate, output and argument counts, as tables indexed by node. -/
structure DagCache where
  /-- Gate counts. -/
  sizes : List ℕ
  /-- Output counts. -/
  outputs : List ℕ
  /-- Argument counts. -/
  arities : List ℕ

namespace DagCache

/-- The cached gate count of node `j` (zero past the table). -/
@[expose] def size (K : DagCache) (j : ℕ) : ℕ := K.sizes.getD j 0

/-- The cached output count of node `j` (zero past the table). -/
@[expose] def outputCount (K : DagCache) (j : ℕ) : ℕ := K.outputs.getD j 0

/-- The cached argument count of node `j` (zero past the table). -/
@[expose] def arity (K : DagCache) (j : ℕ) : ℕ := K.arities.getD j 0

variable [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]

/-- The cache holds the counts of the codes of `D`. -/
@[expose] def Valid (K : DagCache) (D : Dag W S F) : Prop :=
  ∀ j, K.size j = (D.code j).1.length ∧ K.outputCount j = (D.code j).2.length ∧
    K.arity j = (argSlots (D.code j).1).length

/-- In a `Dag` whose children precede their parents, a valid cache counts the argument slots of a
node from those of its children. -/
theorem Valid.arity_of_getElem? {K : DagCache} {D : Dag W S F} (hK : K.Valid D)
    (hD : D.ChildrenEarlier) {i : ℕ} {x : DagNode W S F} (h : D.nodes[i]? = some x) :
    K.arity i = x.aritySumStep K.arity := by
  rw [(hK i).2.2, ← D.aritySum_eq_length, D.aritySum_of_getElem? h fun _ => hD.lt h]
  exact x.aritySumStep_congr fun j _ => ((hK j).2.2.trans (D.aritySum_eq_length j).symm).symm

end DagCache

namespace Dag

variable [DagCodeFamily F] [DagCodeFamilySums F]

/-- The counts of all nodes of `D`, each table computed in one pass over the nodes. -/
@[expose] def cache (D : Dag W S F) : DagCache :=
  ⟨D.table DagNode.sizeStepFast 0, D.table DagNode.outputsStepFast 0,
    D.table DagNode.aritySumStepFast 0⟩

/-- The cached gate count equals its recursive fold. -/
@[simp] theorem cache_size (D : Dag W S F) (j : ℕ) : D.cache.size j = D.size j := by
  rw [DagCache.size, cache, getD_table, DagNode.sizeStepFast_eq, size]

/-- The cached output count equals its recursive fold. -/
@[simp] theorem cache_outputCount (D : Dag W S F) (j : ℕ) :
    D.cache.outputCount j = D.outputs j := by
  rw [DagCache.outputCount, cache, getD_table, DagNode.outputsStepFast_eq, outputs]

/-- The cached argument count equals its recursive fold. -/
@[simp] theorem cache_arity (D : Dag W S F) (j : ℕ) : D.cache.arity j = D.aritySum j := by
  rw [DagCache.arity, cache, getD_table, DagNode.aritySumStepFast_eq, aritySum]

/-- All three cached counts agree with the expanded code of every node. -/
theorem cache_valid [DagWireMap W] [DagSubstMap S] (D : Dag W S F) : D.cache.Valid D := fun j =>
  ⟨(D.cache_size j).trans (D.size_eq_length j),
    (D.cache_outputCount j).trans (D.outputs_eq_length j),
    (D.cache_arity j).trans (D.aritySum_eq_length j)⟩

end Dag

end Cslib.Circuits.Boolean
