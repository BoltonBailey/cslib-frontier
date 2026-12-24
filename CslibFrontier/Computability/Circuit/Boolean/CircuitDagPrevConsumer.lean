/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagConsumer
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagGateOutputs
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagWireSort
public import CslibFrontier.Computability.Circuit.Boolean.WireExprSupport
import CslibFrontier.Computability.Circuit.Encoding.EntryLookup
import CslibFrontier.Computability.Circuit.Encoding.FamilyLookup

/-!
# Argument wires and output preimages of a circuit DAG node

A wire of a circuit code is read by the gate arguments and by the outputs. A search for the
previous reader of a wire, before a given position in this order, has to locate those readers
in a shared `Dag` without building its code. This file supplies the pieces that do not involve
the search itself.

Argument wires form the flat list `argWires cd`, and position `k` among the readers of node `i`
holds `(argWires (D.code i) ++ (D.code i).2)[k]?`. The wire-range invariant `Dag.WiresBounded`
extends the arity agreements `Dag.GateOutputArities`: every code in a `Dag` numbers its wires
below its input and gate count, and so does every member of a family node.

At a composition `comp n d c`, a wire `w` of the earlier part `c` reaches an output only through
outputs of `c` that carry `w`. With `Dag.ChildrenEarlier`, `Dag.WiresBounded`, a valid cache
and the `Dag.allGates` table, every successful `Dag.outPreimagesDesc` answer is exact when
`i < fuel`. A shared constant of a substitution can give `none`. With less fuel the search
can also return an incomplete list inside `some` because a balanced node filters out failed
forward lookups.

Families of codes supply the members that can read an input wire through
`DagCodeFamilyPrev`. `Dag.outSupportDesc` returns an interval that contains every output carrying
`w`, without that restriction.

## Main definitions

* `argWires`: the argument wires of a raw code in reading order.
* `CodeBounded`, `Dag.WiresBounded`: the wire-range invariant of codes and `Dag`s.
* `DagCodeFamilyPrev`: the members of a code family that may read an input wire.
* `Dag.outSupportDesc`: an interval of outputs containing every output carrying a wire.
* `Dag.outPreimagesDesc`: the outputs carrying a wire, by descent.

## Main results

* `Dag.consumerWire_eq_allWires`: `Dag.consumerWire` reads argument wires, then outputs.
* `codeBounded_circuit`: the code of a typed circuit satisfies the wire-range invariant.
* `CodeBounded.appendCode`, `CodeBounded.compCode`: append and composition preserve it.
* `Dag.WiresBounded.balanced_pos`: the operator arity and member bounds at a nonempty balanced
  node.
* `Dag.WiresBounded.dagBalOutputs_eq_outputCount`: every interval of a balanced family has the
  operator's output count.
* `Dag.outSupportDesc_spec`: every output carrying the wire lies in the interval.
* `Dag.outPreimagesDesc_spec`: under the validity and fuel conditions above, `some os` lists
  exactly the outputs carrying the wire.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit Cslib.Algorithms.Lean

/-! ### Flat argument wires -/

/-- All gate argument wires of a raw code, in gate-by-gate operand order. -/
def argWires (cd : List (Op × List ℕ) × List ℕ) : List ℕ :=
  cd.1.flatMap Prod.snd

/-- There is one argument wire for each argument slot. -/
@[simp] theorem length_argWires (cd : List (Op × List ℕ) × List ℕ) :
    (argWires cd).length = dagArity cd.1 := by
  simp [argWires, dagArity, List.length_flatMap]

/-- A valid cache counts the argument wires of each node. -/
theorem DagCache.Valid.arity_eq {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    {D : Dag W S F} {K : DagCache} (hK : K.Valid D) (i : ℕ) :
    K.arity i = (argWires (D.code i)).length := by
  rw [(hK i).2.2, length_argSlots, length_argWires, dagArity]

/-- A code without gates has no argument wires. -/
@[simp] theorem argWires_nil_fst (outs : List ℕ) : argWires ([], outs) = [] := rfl

/-- A gate contributes its arguments before the argument wires of the later gates. -/
@[simp] theorem argWires_cons_fst (x : Op × List ℕ) (xs : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (x :: xs, outs) = x.2 ++ argWires (xs, outs) := rfl

/-- Concatenating gate lists concatenates their argument wires. -/
theorem argWires_append_fst (l₁ l₂ : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (l₁ ++ l₂, outs) = argWires (l₁, []) ++ argWires (l₂, []) := by
  simp [argWires, List.flatMap_append]

/-- Relabeling the gates relabels each argument wire. -/
theorem argWires_map_dagRelabel (f : ℕ → ℕ) (l : List (Op × List ℕ)) (outs : List ℕ) :
    argWires (l.map (dagRelabel f), outs) = (argWires (l, [])).map f := by
  simp [argWires, dagRelabel, List.flatMap_map, List.map_flatMap]

/-- A composition reads the earlier part's wires, then the later part's wires renamed. -/
theorem argWires_compCode (n : ℕ) (d c : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.compCode n d c) = argWires c ++ (argWires d).map (compCodeWire n c) := by
  simp only [Circuit.compCode, argWires, List.flatMap_append, List.flatMap_map, List.map_flatMap]

/-- An appended code reads the first part's wires, then the second part's wires shifted. -/
theorem argWires_appendCode (n : ℕ) (c d : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.appendCode n c d) =
      argWires c ++ (argWires d).map (shiftCodeWire n c.1.length) := by
  simp only [Circuit.appendCode, argWires, List.flatMap_append, List.flatMap_map, List.map_flatMap]

/-- A parallel code reads both parts' wires, each moved to its own input block. -/
theorem argWires_parallelCode (n p : ℕ) (a b : List (Op × List ℕ) × List ℕ) :
    argWires (parallelCode n p a b) =
      (argWires a).map (shiftCodeWire n p) ++
        (argWires b).map (shiftCodeWire (n + p) a.1.length ∘ shiftCodeWire 0 n) := by
  rw [parallelCode_eq_shift, argWires_appendCode]
  simp only [shiftCode, argWires, List.length_map, List.flatMap_map, List.map_flatMap, List.map_map]

/-- Copy `q` of a replicated code reads the copied wires renamed into copy `q`. -/
theorem argWires_replicateCode (n k : ℕ) (c : List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.replicateCode n k c) =
      (List.range k).flatMap fun q => (argWires c).map (replicateWire n c.1.length k q) := by
  simp only [Circuit.replicateCode, argWires, List.flatMap_assoc, List.flatMap_map,
    List.map_flatMap]

private theorem argWires_dagPropagateGates (count processed : ℕ) :
    argWires (dagPropagateGates count processed, []) =
      (List.range processed).flatMap fun j =>
        [count + j, 2 * count + 2 * j, j, 2 * count + 2 * j + 1] := by
  induction processed with
  | zero => rfl
  | succ m ih =>
    rw [dagPropagateGates, argWires_append_fst, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    rfl

/-- Step `j` of the propagation circuit reads four wires. -/
theorem argWires_dagPropagateCode (count : ℕ) :
    argWires (dagPropagateCode count) =
      (List.range count).flatMap fun j =>
        [count + j, 2 * count + 2 * j, j, 2 * count + 2 * j + 1] :=
  argWires_dagPropagateGates count count

/-- Member `t` of an appended family contributes its wires, shifted by its gate prefix. -/
theorem argWires_appendCodes (n : ℕ) (k : ℕ) (B : ℕ → List (Op × List ℕ) × List ℕ) :
    argWires (Circuit.appendCodes n ((List.range k).map B)) =
      (List.range k).flatMap fun t =>
        (argWires (B t)).map (shiftCodeWire n (dagPrefix (·.1.length) B t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton,
      Circuit.appendCodes_append_singleton,
      argWires_appendCode, ih, List.flatMap_append, List.flatMap_singleton]
    simp [List.length_flatMap, dagPrefix, Function.comp_def]

/-- The wire read by consumer `k` of node `i` is entry `k` of
`argWires (D.code i) ++ (D.code i).2`. -/
theorem Dag.consumerWire_eq_allWires {W S F : Type*} [DagWireMap W] [DagSubstMap S]
    [DagCodeFamily F] [DagCodeFamilySums F] {D : Dag W S F} (hD : D.ChildrenEarlier) (i k : ℕ) :
    D.consumerWire i k = (argWires (D.code i) ++ (D.code i).2)[k]? := by
  rw [Dag.consumerWire_eq_slots hD, Dag.consumerAt_eq_slots hD, List.getElem?_append,
    List.getElem?_append, List.length_map, length_argSlots, ← dagArity, length_argWires]
  split_ifs with hk
  · change _ = (argWires ((D.code i).1, []))[k]?
    rw [argWires, getElem?_flatMap_args, List.getElem?_map]
    cases (argSlots (D.code i).1)[k]? <;> rfl
  · by_cases ho : k - dagArity (D.code i).1 < (D.code i).2.length
    · rw [List.getElem?_map, List.getElem?_range ho]
      rfl
    · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega), Option.map_none,
        Option.bind_none, List.getElem?_eq_none (by omega)]

/-! ### Wire-range invariant -/

/-- Every argument wire and every output wire of `cd` lies below `n + cd.1.length`. -/
def CodeBounded (n : ℕ) (cd : List (Op × List ℕ) × List ℕ) : Prop :=
  (∀ w ∈ argWires cd, w < n + cd.1.length) ∧ (∀ w ∈ cd.2, w < n + cd.1.length)

/-- Every typed `Circuit.code` has bounded wires. -/
theorem codeBounded_circuit {n m : ℕ} (C : Circuit signature n m) : CodeBounded n C.code := by
  obtain ⟨gates, -, outs⟩ := Circuit.isSome_ofCode_iff.1
    (Option.isSome_iff_exists.2 ⟨C, Circuit.ofCode_code C⟩)
  refine ⟨fun w hw => ?_, outs⟩
  obtain ⟨g, hg, hwg⟩ := List.mem_flatMap.1 hw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ((gates.getElem j hj).2 w hwg).trans_le (by omega)

/-- Appending two bounded codes on the same inputs gives a bounded code. -/
theorem CodeBounded.appendCode {n : ℕ} {c d : List (Op × List ℕ) × List ℕ}
    (hc : CodeBounded n c) (hd : CodeBounded n d) : CodeBounded n (Circuit.appendCode n c d) := by
  have both {xs ys : List ℕ} (left : ∀ w ∈ xs, w < n + c.1.length)
      (right : ∀ w ∈ ys, w < n + d.1.length) :
      ∀ w ∈ xs ++ ys.map (shiftCodeWire n c.1.length), w < n + (c.1.length + d.1.length) := by
    intro w hw
    rw [List.mem_append, List.mem_map] at hw
    rcases hw with hw | ⟨u, hu, rfl⟩
    · have := left w hw
      omega
    · have := right u hu
      unfold shiftCodeWire
      split <;> omega
  rw [CodeBounded, length_appendCode, argWires_appendCode]
  exact ⟨both hc.1 hd.1, both hc.2 hd.2⟩

/-- Composing a bounded code with a code bounded on its outputs gives a bounded code. -/
theorem CodeBounded.compCode {n : ℕ} {d c : List (Op × List ℕ) × List ℕ}
    (hc : CodeBounded n c) (hd : CodeBounded c.2.length d) :
    CodeBounded n (Circuit.compCode n d c) := by
  have translate (u) (hu : u < c.2.length + d.1.length) :
      compCodeWire n c u < n + (c.1.length + d.1.length) := by
    unfold compCodeWire
    split
    · next hi =>
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have := hc.2 _ (List.getElem_mem hi)
      omega
    · omega
  constructor
  · intro w hw
    rw [argWires_compCode, List.mem_append, List.mem_map] at hw
    rw [length_compCode]
    rcases hw with hw | ⟨u, hu, rfl⟩
    · exact (hc.1 _ hw).trans_le (by omega)
    · exact translate _ (hd.1 _ hu)
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    rw [length_compCode]
    exact translate _ (hd.2 _ hu)

/-- Wire ranges across a `Dag`, on top of the arity agreements of its combining nodes. -/
structure Dag.WiresBounded {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    (D : Dag W S F) : Prop extends Dag.GateOutputArities D where
  /-- Every node reads and outputs wires below its input and gate count. -/
  code : ∀ i : ℕ, CodeBounded (D.inputs i) (D.code i)
  /-- Every member of a balanced family reads the node's inputs. -/
  balanced : ∀ (i : ℕ) n op unit k fam, D.nodes[i]? = some (DagNode.balanced n op unit k fam) →
    ∀ t < k, CodeBounded n (DagCodeFamily.member fam t)
  /-- A one-member family also has the operator arities of `join`, so that arguments over
  subintervals of a family need not treat it apart. -/
  single : ∀ (i : ℕ) n op unit fam, D.nodes[i]? = some (DagNode.balanced n op unit 1 fam) →
    D.inputs op = (D.code op).2.length + (D.code op).2.length ∧
      (DagCodeFamily.member fam 0).2.length = (D.code op).2.length
  /-- Every member of a family node reads the node's inputs. -/
  pi : ∀ (i : ℕ) n k fam, D.nodes[i]? = some (DagNode.pi n k fam) →
    ∀ t < k, CodeBounded n (DagCodeFamily.member fam t)
  /-- A substitution selects inputs below its input count. -/
  subst : ∀ (i : ℕ) n m ρ, D.nodes[i]? = some (DagNode.subst n m ρ) →
    ∀ o < m, ∀ p, DagSubstMap.subst ρ o = .inl p → p < n

/-- At a balanced node with a nonempty family, the operator reads two outputs' worth of wires,
and every member is bounded with the operator's output width. -/
theorem Dag.WiresBounded.balanced_pos {W S F : Type*} [DagWireMap W] [DagSubstMap S]
    [DagCodeFamily F] {D : Dag W S F} (h : D.WiresBounded) {i n op unit k : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (DagNode.balanced n op unit k fam)) (hk : 0 < k) :
    D.inputs op = (D.code op).2.length + (D.code op).2.length ∧
      ∀ t < k, CodeBounded n (DagCodeFamily.member fam t) ∧
        (DagCodeFamily.member fam t).2.length = (D.code op).2.length := by
  have widths : D.inputs op = (D.code op).2.length + (D.code op).2.length ∧
      ∀ t < k, (DagCodeFamily.member fam t).2.length = (D.code op).2.length := by
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · obtain rfl : k = 1 := by omega
      obtain ⟨hop, hlen⟩ := h.single i n op unit fam hx
      exact ⟨hop, fun t ht => (show t = 0 by omega) ▸ hlen⟩
    · exact h.join i n op unit k fam hx hk2
  exact ⟨widths.1, fun t ht => ⟨h.balanced i n op unit k fam hx t ht, widths.2 t ht⟩⟩

/-- At a balanced node, every interval of members within the family has the operator's output
count, as recorded by a valid cache. -/
theorem Dag.WiresBounded.dagBalOutputs_eq_outputCount {W S F : Type*} [DagWireMap W]
    [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilySums F] {D : Dag W S F} (h : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n op unit k lo len : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (DagNode.balanced n op unit k fam)) (hlo : lo + len ≤ k) :
    dagBalOutputs (K.outputCount op) fam lo len = K.outputCount op := by
  unfold dagBalOutputs
  split_ifs with h1
  · rw [DagCodeFamilySums.memberOutputSum_eq, DagCodeFamilySums.memberOutputSum_eq,
      dagPrefix_succ, Nat.add_sub_cancel_left, ((h.balanced_pos hx (by omega)).2 lo (by omega)).2,
      (hK op).2.1]
  · rfl

/-! ### Family members reading an input wire -/

/-- Members of a `DagCodeFamily` that may read an input wire, used by `pi` nodes. -/
class DagCodeFamilyPrev (F : Type*) [DagCodeFamily F] extends DagCodeFamilyGates F where
  /-- Members `t < k` whose code may read input wire `w < n`, in gates or outputs. -/
  inputMembers : F → ℕ → ℕ → ℕ → List ℕ
  /-- Every member `t < k` reading input wire `w < n` in its outputs or gate arguments is
  listed. -/
  mem_inputMembers : ∀ (fam : F) (n k w t : ℕ), w < n → t < k →
    (w ∈ (DagCodeFamily.member fam t).2 ∨ w ∈ argWires (DagCodeFamily.member fam t)) →
    t ∈ inputMembers fam n k w

/-! ### Output preimages through lists and appended families -/

/-- Collect optional output-preimage lists across a list of intermediate outputs. -/
def outPreimagesCollect (f : ℕ → Option (List ℕ)) : List ℕ → Option (List ℕ)
  | [] => some []
  | o :: rest =>
    match f o, outPreimagesCollect f rest with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

private theorem outPreimagesCollect_spec {P : ℕ → ℕ → Prop}
    {f : ℕ → Option (List ℕ)} (hf : ∀ o os, f o = some os → ∀ x, x ∈ os ↔ P o x) :
    ∀ (l : List ℕ) (res : List ℕ),
      outPreimagesCollect f l = some res →
      ∀ x, x ∈ res ↔ ∃ o ∈ l, P o x
  | [], res, h, x => by
    simp only [outPreimagesCollect, Option.some.injEq] at h
    subst h; simp
  | o :: rest, res, h, x => by
    simp only [outPreimagesCollect] at h
    split at h
    · rename_i xs ys hx hy
      obtain rfl := Option.some.inj h
      rw [List.mem_append, hf o xs hx, outPreimagesCollect_spec hf rest ys hy]
      simp
    · contradiction

/-- A gate wire of an appended family belongs to the block found by prefix search.
Inputs may be shared, which is why the lower bound `n ≤ w` matters here. -/
theorem locateBlock_of_shiftCodeWire {B : ℕ → List (Op × List ℕ) × List ℕ}
    {n k t w u : ℕ} (ht : t < k) (hw : n ≤ w) (hu : u < n + (B t).1.length)
    (he : shiftCodeWire n (dagPrefix (·.1.length) B t) u = w) :
    w - n < dagPrefix (·.1.length) B k ∧
      locateBlock (dagPrefix (·.1.length) B) k (w - n) = t := by
  let S := dagPrefix (fun c => c.1.length) B
  rw [shiftCodeWire_eq_iff] at he
  have hlo : S t ≤ w - n := by unfold S; omega
  have hhi : w - n < S (t + 1) := by unfold S; rw [dagPrefix_succ]; omega
  have htot := hhi.trans_le (dagPrefix_mono ht)
  refine ⟨htot, ?_⟩
  obtain ⟨_, hl, hr⟩ := locateBlock_spec htot (Nat.zero_le _)
  apply le_antisymm
  · exact le_of_not_gt fun h => hhi.not_ge ((dagPrefix_mono h).trans hl)
  · exact le_of_not_gt fun h => hr.not_ge ((dagPrefix_mono h).trans hlo)

/-! ### Output support intervals -/

namespace Dag

section Support

variable {F : Type*} [DagCodeFamily F]

/-- Conservative interval `[lo, hi)` containing every output `o` of node `i` carrying wire `w`. -/
def outSupportDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, i, _ => (0, K.outputCount i)
  | fuel + 1, i, w =>
    match D.nodes[i]? with
    | some (.subst n m ρ) =>
      if w = n then ρ.constSupport m false
      else if w = n + 1 then ρ.constSupport m true
      else (0, m)
    | some (.comp n d c) =>
      match D.nodes[d]? with
      | some (.subst _ m' ρ') =>
        if w < n + K.size c then
          let r := D.outSupportDesc K fuel c w
          ρ'.inputImage m' r.1 r.2
        else (0, K.outputCount i)
      | _ => (0, K.outputCount i)
    | _ => (0, K.outputCount i)

/-- Every output of node `i` carrying wire `w` lies in `D.outSupportDesc K fuel i w`, for any
fuel. Only the arities at compositions and the range of substitutions matter. -/
theorem outSupportDesc_spec {D : Dag WireExpr SubstExpr F}
    (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    (hS : ∀ (i : ℕ) n m ρ, D.nodes[i]? = some (DagNode.subst n m ρ) →
      ∀ o < m, ∀ p, DagSubstMap.subst ρ o = .inl p → p < n)
    {K : DagCache} (hK : K.Valid D) :
    ∀ fuel i w o, (D.code i).2[o]? = some w →
      (D.outSupportDesc K fuel i w).1 ≤ o ∧ o < (D.outSupportDesc K fuel i w).2
  | 0, i, _, o, hwo => ⟨Nat.zero_le _, by
    simp only [outSupportDesc, (hK i).2.1]; exact (List.getElem?_eq_some_iff.1 hwo).1⟩
  | fuel + 1, i, w, o, hwo => by
    have ho := (List.getElem?_eq_some_iff.1 hwo).1
    have dflt : 0 ≤ o ∧ o < K.outputCount i := ⟨Nat.zero_le _, by rw [(hK i).2.1]; exact ho⟩
    rcases hx : D.nodes[i]? with _ | x
    · simp only [outSupportDesc, hx]; exact dflt
    · cases x with
      | subst n m ρ =>
        simp only [outSupportDesc, hx]
        rw [hD.code_eq hx] at ho hwo
        simp only [DagNode.eval, List.length_map, List.length_range] at ho
        simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, Option.some.injEq] at hwo
        have hinl := hS i n m ρ hx o ho
        rw [← hwo, SubstExpr.subst_eq_eval]
        rcases hr : ρ.eval o with p | b
        · have hp := hinl p hr
          simp [dagSubstWire, hp.ne, (hp.trans (Nat.lt_succ_self _)).ne, ho]
        · cases b <;> simpa [dagSubstWire] using ρ.constSupport_spec ho hr
      | comp n d c =>
        simp only [outSupportDesc, hx]
        rcases hxd : D.nodes[d]? with _ | xd
        · exact dflt
        · cases xd with
          | subst n' m' ρ' =>
            split_ifs with hlt
            · rw [hD.code_eq hx] at ho hwo
              simp only [DagNode.eval, length_compCode_outputs, getElem?_compCode_snd] at ho hwo
              rw [hD.code_eq hxd] at ho hwo
              simp only [DagNode.eval, List.length_map, List.length_range] at ho
              simp only [DagNode.eval, getElem?_map_range, ho, ↓reduceIte, Option.map_some,
                Option.some.injEq] at hwo
              have hdIn : n' = (D.code c).2.length := by
                have := (hA.comp i n d c hx).2
                rwa [D.inputs_of_getElem? hxd, DagNode.inputs] at this
              have hinl := hS d n' m' ρ' hxd o ho
              rcases hr : ρ'.eval o with p | b
              · have hpn : p < (D.code c).2.length := hdIn ▸ hinl p hr
                simp only [SubstExpr.subst_eq_eval, dagSubstWire, hr, Sum.elim_inl, id_eq,
                  compCodeWire, hpn, ↓reduceIte, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hpn, Option.getD_some] at hwo
                have hrec := outSupportDesc_spec hD hA hS hK fuel c w p
                  (by rw [List.getElem?_eq_getElem hpn, hwo])
                exact ρ'.inputImage_spec ho hr hrec.1 hrec.2
              · simp only [SubstExpr.subst_eq_eval, dagSubstWire, hr, Sum.elim_inr,
                  compCodeWire] at hwo
                have hge : ¬ n' + (if b then 1 else 0) < (D.code c).2.length := by omega
                rw [ite_eq_right hge, ← (hK c).1] at hwo
                omega
            · exact dflt
          | _ => exact dflt
      | _ => simp only [outSupportDesc, hx]; exact dflt

end Support

/-! ### Output preimages -/

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]

/-- Search node `i` for outputs carrying `w`. For `Dag.ChildrenEarlier`, `Dag.WiresBounded`,
a valid cache, the `Dag.allGates` table and `i < fuel`, `some os` lists exactly those outputs.
The search can return `none` at a shared substitution constant. Insufficient fuel can give
`none` or an incomplete `some os` because balanced nodes discard failed forward lookups. -/
def outPreimagesDesc (D : Dag WireExpr SubstExpr F) (K : DagCache) (AG : List Bool) :
    ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, i, w =>
    match D.nodes[i]? with
    | none => some []
    | some (.leaf _ cd) =>
      some ((List.range cd.2.length).filter fun o => cd.2[o]? == some w)
    | some (.gen _ fam t) =>
      let outs := (DagCodeFamily.member fam t).2
      some ((List.range outs.length).filter fun o => outs[o]? == some w)
    | some (.wire _ m f) => some (f.preimages w m)
    | some (.subst n m ρ) =>
      if w < n then some (ρ.preimages w m) else if w < n + 2 then none else some []
    | some (.propagate count) =>
      if 2 * count + 2 ≤ w ∧ (w - 2 * count) % 2 = 0 ∧ (w - 2 * count) / 2 - 1 < count then
        some [(w - 2 * count) / 2 - 1]
      else some []
    | some (.append n c d) =>
      let sc := K.size c
      let oc := K.outputCount c
      let L := if w < n + sc then D.outPreimagesDesc K AG fuel c w else some []
      let R :=
        if w < n then D.outPreimagesDesc K AG fuel d w
        else if w < n + sc then some []
        else D.outPreimagesDesc K AG fuel d (w - sc)
      match L, R with
      | some osL, some osR => some (osL ++ osR.map (oc + ·))
      | _, _ => none
    | some (.parallel n p a b) =>
      let sa := K.size a
      let oa := K.outputCount a
      if w < n then D.outPreimagesDesc K AG fuel a w
      else if w < n + p then (D.outPreimagesDesc K AG fuel b (w - n)).map (·.map (oa + ·))
      else if w < n + p + sa then D.outPreimagesDesc K AG fuel a (w - p)
      else (D.outPreimagesDesc K AG fuel b (w - (n + sa))).map (·.map (oa + ·))
    | some (.replicate n k c) =>
      let sc := K.size c
      let oc := K.outputCount c
      if w < k * n then
        (D.outPreimagesDesc K AG fuel c (w % n)).map (·.map (w / n * oc + ·))
      else if 0 < sc ∧ (w - k * n) / sc < k then
        let q := (w - k * n) / sc
        let u := n + (w - k * n) % sc
        (D.outPreimagesDesc K AG fuel c u).map (·.map (q * oc + ·))
      else some []
    | some (.comp n d c) =>
      let sc := K.size c
      let mc := K.outputCount c
      if n + sc ≤ w then
        D.outPreimagesDesc K AG fuel d (mc + (w - (n + sc)))
      else if AG.getD d false then
        some []
      else
        match D.outPreimagesDesc K AG fuel c w with
        | none => none
        | some os => (outPreimagesCollect (D.outPreimagesDesc K AG fuel d) os).map List.dedup
    | some (.pi n k fam) =>
      if n ≤ w then
        let g := w - n
        if g < memberSizeSum fam k then
          let t := locateBlock (memberSizeSum fam) k g
          let off := memberSizeSum fam t
          let outOff := memberOutputSum fam t
          let outs := (DagCodeFamily.member fam t).2
          some (((List.range outs.length).filter fun r =>
              outs[r]?.map (shiftCodeWire n off) == some w).map (outOff + ·))
        else some []
      else
        let ts := (DagCodeFamilyPrev.inputMembers fam n k w).filter (· < k)
        some ((ts.flatMap fun t =>
          let outOff := memberOutputSum fam t
          let outs := (DagCodeFamily.member fam t).2
          ((List.range outs.length).filter fun r => outs[r]? == some w).map (outOff + ·)).dedup)
    | some (.balanced _ _ unit k _) =>
      if k = 0 then D.outPreimagesDesc K AG fuel unit w
      else
        some ((List.range (K.outputCount i)).filter fun o =>
          D.outDesc K (fuel + 1) i o == some w)

-- A right-hand gate must skip the substitution on the left. Only its two constant
-- gates lack exact lists. The first wire beyond those gates has an empty preimage.
private example :
    let D : Dag WireExpr SubstExpr F :=
      ⟨[.subst 1 1 (.inp .idE), .leaf 1 ([(.not, [0])], [1]), .append 1 0 1], 2⟩
    let find := D.outPreimagesDesc ⟨[2, 1, 3], [1, 1, 2], [0, 1, 1]⟩ D.allGates 3
    D.WiresBounded ∧ find 2 3 = some [1] ∧ find 0 1 = none ∧ find 0 2 = none ∧
      find 0 3 = some [] := by
  intro D find
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  constructor
  case toGateOutputArities =>
    constructor <;> rintro (_ | _ | _ | i) <;> simp [D, inputs, DagNode.inputs]
  case code =>
    have left : D.code 0 = ([(.const false, []), (.const true, [])], [0]) := by
      rw [D.code_of_getElem? (i := 0) (x := .subst 1 1 (.inp .idE)) rfl
        (by simp [DagNode.children])]
      rfl
    have right : D.code 1 = ([(.not, [0])], [1]) := by
      rw [D.code_of_getElem? (i := 1) (x := .leaf 1 ([(.not, [0])], [1])) rfl
        (by simp [DagNode.children])]
      rfl
    have root : D.code 2 = ([(.const false, []), (.const true, []), (.not, [0])], [0, 3]) := by
      rw [D.code_of_getElem? (i := 2) (x := .append 1 0 1) rfl (by simp [DagNode.children]),
        DagNode.eval, left, right]
      rfl
    rintro (_ | _ | _ | i)
    · rw [left]
      simp [CodeBounded, argWires]
    · rw [right]
      simp [CodeBounded, argWires, D, inputs, DagNode.inputs]
    · rw [root]
      simp [CodeBounded, argWires, D, inputs, DagNode.inputs]
    · rw [D.code_of_getElem?_eq_none (i := i + 3) (by simp [D])]
      simp [CodeBounded]
  all_goals
    rintro (_ | _ | _ | i) <;> simp [D]

variable {D : Dag WireExpr SubstExpr F} {K : DagCache}

/-- Under the stated DAG and cache invariants, if `i < fuel` and the search with `Dag.allGates`
returns `some os`, then `os` contains precisely the output indices of node `i` carrying `w`. -/
theorem outPreimagesDesc_spec (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D) :
    ∀ fuel i, i < fuel → ∀ w os,
      D.outPreimagesDesc K D.allGates fuel i w = some os →
      ∀ o, o ∈ os ↔ o < (D.code i).2.length ∧ (D.code i).2[o]? = some w := by
  refine desc_of_step (desc := fun fuel i w => D.outPreimagesDesc K D.allGates fuel i w)
    (P := fun c w r => ∀ os, r = some os → ∀ o, o ∈ os ↔ o < c.2.length ∧ c.2[o]? = some w)
    hD (fun fuel i hx w os hres o => ?_) (fun fuel i x hx hi ih w os hres o => ?_)
  · simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
    subst hres
    simp
  cases x with
  | leaf | gen =>
    simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
    simp [← hres, DagNode.eval]
  | wire n m f =>
    simp only [outPreimagesDesc, hx, Option.some.injEq] at hres
    subst os
    simp only [DagNode.eval, WireExpr.mem_preimages, List.length_map, List.length_range,
      getElem?_map_range, WireExpr.wire_eq_eval]
    exact and_congr_right fun ho => by simp [ho]
  | subst n m ρ =>
    simp only [outPreimagesDesc, hx] at hres
    split at hres
    · rename_i hw
      obtain rfl := Option.some.inj hres
      simp only [DagNode.eval, SubstExpr.mem_preimages, List.length_map, List.length_range,
        getElem?_map_range, SubstExpr.subst_eq_eval]
      refine and_congr_right fun ho => ?_
      have far (j : ℕ) : n + j ≠ w := (hw.trans_le (Nat.le_add_right _ j)).ne'
      cases ρ.eval o <;> simp [ho, dagSubstWire, far]
    · split at hres
      · contradiction
      · rename_i hw
        obtain rfl := Option.some.inj hres
        have hb := (hB.code i).2
        rw [D.inputs_of_getElem? hx, hD.code_eq hx] at hb
        simp only [List.not_mem_nil, false_iff, not_and]
        exact fun _ he => hw (hb w (List.mem_of_getElem? he))
  | propagate count =>
    simp only [outPreimagesDesc, hx] at hres
    simp only [DagNode.eval, dagPropagateCode, List.length_map, List.length_range,
      getElem?_map_range]
    split at hres <;> obtain rfl := Option.some.inj hres <;>
      by_cases ho : o < count <;> simp [ho] <;> omega
  | append n c d =>
    simp only [outPreimagesDesc, hx, (hK c).1, (hK c).2.1] at hres
    split at hres
    · rename_i osL osR hL hR
      obtain rfl := Option.some.inj hres
      simp only [DagNode.eval, appendCode_output_iff, map_shiftCodeWire_eq_some,
        List.mem_append, List.mem_map]
      have ihc := ih c (by simp [DagNode.children])
      have ihd := ih d (by simp [DagNode.children])
      split at hL
      · rename_i hlt
        simp only [ihc _ _ hL, not_le.mpr hlt, false_and, or_false]
        rw [ite_eq_left hlt] at hR
        split at hR
        · next hw => simp [ihd _ _ hR, hw]
        · next hw => simp [← Option.some.inj hR, hw]
      · rename_i hge
        have hb : CodeBounded n (D.code c) := (hB.append i n c d hx).1 ▸ hB.code c
        have hl : (D.code c).2[o]? ≠ some w := fun he => hge (hb.2 _ (List.mem_of_getElem? he))
        have hw : ¬ w < n := by omega
        rw [ite_eq_right hw, ite_eq_right hge] at hR
        simp [← Option.some.inj hL, hl, hw, le_of_not_gt hge, ihd _ _ hR]
    · contradiction
  | parallel n p a b =>
    have hBa : CodeBounded n (D.code a) := (hB.parallel i n p a b hx).1 ▸ hB.code a
    have iha := ih a (by simp [DagNode.children])
    have ihb := ih b (by simp [DagNode.children])
    rw [DagNode.eval]
    simp only [outPreimagesDesc, hx, (hK a).1, (hK a).2.1] at hres
    simp only [parallelCode_eq_shift, shiftCode, appendCode_output_iff,
      List.length_map, List.getElem?_map, Option.map_map]
    simp only [map_shiftCodeWire_parallelRight_eq_some, map_shiftCodeWire_eq_some]
    split_ifs at hres with h1 h2 h3
    · have h2 : ¬ n + p ≤ w := by omega
      have h3 : ¬ n + p + (D.code a).1.length ≤ w := by omega
      simp [iha _ os hres, h1, not_le.mpr h1, h2, h3]
    · obtain ⟨osB, hBres, rfl⟩ := Option.map_eq_some_iff.mp hres
      have h3 : ¬ n + p + (D.code a).1.length ≤ w := by omega
      simp [ihb _ osB hBres, h1, le_of_not_gt h1, h2, not_le.mpr h2, h3]
    · simp [iha _ os hres, h1, h2, le_of_not_gt h2, not_le.mpr h3]
    · obtain ⟨osB, hBres, rfl⟩ := Option.map_eq_some_iff.mp hres
      have hleft : (D.code a).2[o]? ≠ some (w - p) := fun he =>
        (show n + (D.code a).1.length ≤ w - p by omega).not_gt
          (hBa.2 _ (List.mem_of_getElem? he))
      simp [ihb _ osB hBres, hleft, h1, h2, le_of_not_gt h3]
  | replicate n k c =>
    have hb : CodeBounded n (D.code c) := hB.replicate i n k c hx ▸ hB.code c
    have ihc := ih c (by simp [DagNode.children])
    simp only [outPreimagesDesc, hx, (hK c).1, (hK c).2.1] at hres
    rw [DagNode.eval, replicateCode_output_iff]
    have copy {q u : ℕ} (hq : q < k) (run : (D.outPreimagesDesc K D.allGates fuel c u).map
        (·.map (q * (D.code c).2.length + ·)) = some os)
        (unique : ∀ t < k, ∀ v < n + (D.code c).1.length,
          replicateWire n (D.code c).1.length k t v = w ↔ t = q ∧ v = u) :
        o ∈ os ↔ ∃ t < k, ∃ r, (r < (D.code c).2.length ∧
          (D.code c).2[r]?.map (replicateWire n (D.code c).1.length k t) = some w) ∧
          t * (D.code c).2.length + r = o := by
      obtain ⟨xs, he, rfl⟩ := Option.map_eq_some_iff.mp run
      simp only [List.mem_map, ihc _ _ he, Option.map_eq_some_iff]
      constructor
      · rintro ⟨r, ⟨hr, hu⟩, ho⟩
        exact ⟨q, hq, r, ⟨hr, u, hu,
          (unique q hq u (hb.2 _ (List.mem_of_getElem? hu))).mpr ⟨rfl, rfl⟩⟩, ho⟩
      · rintro ⟨t, ht, r, ⟨hr, v, hv, hw⟩, ho⟩
        obtain ⟨rfl, rfl⟩ := (unique t ht v (hb.2 _ (List.mem_of_getElem? hv))).mp hw
        exact ⟨r, ⟨hr, hv⟩, ho⟩
    split_ifs at hres with h1 h2
    · have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      refine copy ((Nat.div_lt_iff_lt_mul hn).2 h1) hres fun t ht v hv => ?_
      simp [replicateWire_eq_iff ht hv, h1, hn, not_le.mpr h1]
    · refine copy h2.2 hres fun t ht v hv => ?_
      simp [replicateWire_eq_iff ht hv, h1, le_of_not_gt h1, h2.1]
    · obtain rfl := Option.some.inj hres
      simp only [List.not_mem_nil, false_iff, Option.map_eq_some_iff]
      rintro ⟨t, ht, r, ⟨_, v, hv, hw⟩, _⟩
      rcases (replicateWire_eq_iff ht (hb.2 _ (List.mem_of_getElem? hv))).mp hw with
        ⟨h, _⟩ | ⟨_, hs, rfl, _⟩
      · exact h1 h
      · exact h2 ⟨hs, ht⟩
  | comp n d c =>
    have ihc := ih c (by simp [DagNode.children])
    have ihd := ih d (by simp [DagNode.children])
    rw [DagNode.eval]
    have hComp := hB.comp i n d c hx
    have hBc : CodeBounded n (D.code c) := hComp.1 ▸ hB.code c
    simp only [outPreimagesDesc, hx, (hK c).1, (hK c).2.1] at hres
    simp only [length_compCode_outputs, getElem?_compCode_snd]
    split_ifs at hres with hge hag
    · simp only [ihd _ os hres, Option.map_eq_some_iff,
        compCodeWire_eq_iff_of_le hBc.2 hge, exists_eq_right]
    · simp only [Option.some.injEq] at hres
      subst os
      simp only [List.not_mem_nil, false_iff, not_and, Option.map_eq_some_iff]
      rintro _ ⟨u, hu, hcw⟩
      have hgeu := allGates_spec hD hB.toGateOutputArities d hag u (List.mem_of_getElem? hu)
      rw [hComp.2] at hgeu
      exact hgeu.not_gt ((compCodeWire_eq_iff_of_lt (lt_of_not_ge hge)).mp hcw).1
    · cases hC : D.outPreimagesDesc K D.allGates fuel c w with
      | none => simp [hC] at hres
      | some osC =>
        rw [hC, Option.map_eq_some_iff] at hres
        obtain ⟨raw, hraw, rfl⟩ := hres
        have hcol := outPreimagesCollect_spec
          (f := D.outPreimagesDesc K D.allGates fuel d)
          (P := fun p x => x < (D.code d).2.length ∧ (D.code d).2[x]? = some p)
          (fun p xs hxs => ihd p xs hxs) osC raw hraw o
        rw [List.mem_dedup, hcol]
        simp only [ihc w osC hC, Option.map_eq_some_iff,
          compCodeWire_eq_iff_of_lt (lt_of_not_ge hge)]
        simp only [and_left_comm, and_comm, and_assoc, exists_and_left]
  | pi n k fam =>
    have hfam := hB.pi i n k fam hx
    rw [DagNode.eval]
    simp only [outPreimagesDesc, hx] at hres
    simp only [funext (DagCodeFamilySums.memberSizeSum_eq fam),
      funext (DagCodeFamilySums.memberOutputSum_eq fam)] at hres
    rw [appendCodes_output_iff (isCodePrefix_range (DagCodeFamily.member fam) k Prod.fst)
      (isCodePrefix_range (DagCodeFamily.member fam) k Prod.snd)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have locate {s r : ℕ} (hs : s < k) (hwn : n ≤ w)
        (he : (DagCodeFamily.member fam s).2[r]?.map
          (shiftCodeWire n (dagPrefix (·.1.length) (DagCodeFamily.member fam) s)) = some w) :
        w - n < dagPrefix (·.1.length) (DagCodeFamily.member fam) k ∧
          locateBlock (dagPrefix (·.1.length) (DagCodeFamily.member fam)) k (w - n) = s := by
      obtain ⟨u, hu, hw⟩ := Option.map_eq_some_iff.mp he
      exact locateBlock_of_shiftCodeWire hs hwn ((hfam s hs).2 u (List.mem_of_getElem? hu)) hw
    split_ifs at hres with hwn hg
    · obtain ⟨ht, _, _⟩ := locateBlock_spec hg (Nat.zero_le _)
      obtain rfl := Option.some.inj hres
      simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · exact fun h => ⟨_, ht, h⟩
      · rintro ⟨s, hs, r, ⟨hr, he⟩, ho⟩
        rw [(locate hs hwn he).2]
        exact ⟨r, ⟨hr, he⟩, ho⟩
    · obtain rfl := Option.some.inj hres
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨s, hs, r, ⟨_, he⟩, _⟩
      exact hg (locate hs hwn he).1
    · obtain rfl := Option.some.inj hres
      have hlt : w < n := lt_of_not_ge hwn
      simp only [List.mem_dedup, List.mem_flatMap, List.mem_filter, List.mem_map,
        List.mem_range, beq_iff_eq, decide_eq_true_eq, map_shiftCodeWire_eq_some,
        hlt, true_and, show ∀ a, ¬ n + a ≤ w from fun a => by omega, false_and, or_false]
      constructor
      · exact fun ⟨t, ⟨_, ht⟩, h⟩ => ⟨t, ht, h⟩
      · rintro ⟨t, ht, r, ⟨hr, he⟩, ho⟩
        exact ⟨t, ⟨DagCodeFamilyPrev.mem_inputMembers fam n k w t hlt ht
          (Or.inl (List.mem_of_getElem? he)), ht⟩, r, ⟨hr, he⟩, ho⟩
  | balanced n op unit k fam =>
    simp only [outPreimagesDesc, hx] at hres
    split at hres
    · next hk =>
      subst k
      simpa [DagNode.eval, balancedCode_eq_balancedFold] using
        ih unit (by simp [DagNode.children]) w os hres o
    · obtain rfl := Option.some.inj hres
      rw [← hD.code_eq hx]
      simp only [(hK i).2.1, List.mem_filter, List.mem_range, beq_iff_eq,
        outDesc_eq hD hK (fuel + 1) i (Nat.lt_succ_of_le hi)]

end Dag

end Cslib.Circuits.Boolean
