/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagCache
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagRealizes
import CslibFrontier.Computability.Circuit.Boolean.BalancedLookup

/-!
# Certify that a circuit DAG node has no input wires among its outputs

A positive cache entry rules out every input number at a node's outputs. At a composition this
lets an input search skip the outputs of the certified subcircuit. A false entry makes no claim.

`Dag.allGates_spec` uses topological order and the arity agreements of the combining nodes.
For raw codes it proves only the lower bound on output indices. A separate upper bound is
needed to conclude that each output names an existing gate. The lemmas `Dag.allGates_leaf`,
`Dag.allGates_comp_left`, `Dag.allGates_balanced` and their siblings give a `true` entry at a node
from entries at its children. `Dag.le_compCodeWire_of_allGates` reads `Dag.allGates_spec` as a
lower bound on the wires that a composition with a marked node passes on.

Neither `Dag.allGates` nor the counts of `Dag.cache` read the map or the input count of a
substitution node: `Dag.cache_allGates_eq_of_subst_diff` compares two DAGs whose nodes agree except
at one index, where both hold substitutions with the same number of outputs.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit

/-- The number of inputs of a DAG node, with zero for missing nodes. -/
def Dag.inputs {W S F : Type*} (D : Dag W S F) (i : ℕ) : ℕ :=
  (D.nodes[i]?.map DagNode.inputs).getD 0

/-- A present node determines the input count at its index. -/
theorem Dag.inputs_of_getElem? {W S F : Type*} (D : Dag W S F) {i : ℕ} {x : DagNode W S F}
    (h : D.nodes[i]? = some x) : D.inputs i = x.inputs := by
  rw [inputs, h]
  rfl

/-- Agreements used to propagate the input threshold through the DAG.
A balanced node uses the unit for an empty family and the operator for two or more members. -/
structure Dag.GateOutputArities {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    (D : Dag W S F) : Prop where
  /-- The outer circuit reads the outputs of the inner one. -/
  comp : ∀ (i : ℕ) n d c, D.nodes[i]? = some (DagNode.comp n d c) →
    D.inputs c = n ∧ D.inputs d = (D.code c).2.length
  /-- Both children read the same input block. -/
  append : ∀ (i : ℕ) n c d, D.nodes[i]? = some (DagNode.append n c d) →
    D.inputs c = n ∧ D.inputs d = n
  /-- Each copy reads one block of the specified size. -/
  replicate : ∀ (i : ℕ) n k c, D.nodes[i]? = some (DagNode.replicate n k c) → D.inputs c = n
  /-- The two children read consecutive blocks of the given sizes. -/
  parallel : ∀ (i : ℕ) n p a b, D.nodes[i]? = some (DagNode.parallel n p a b) →
    D.inputs a = n ∧ D.inputs b = p
  /-- For an empty family the unit reads the node's inputs. -/
  empty : ∀ (i : ℕ) n op unit fam, D.nodes[i]? = some (DagNode.balanced n op unit 0 fam) →
    D.inputs unit = n
  /-- Each join reads two blocks of the common output width. -/
  join : ∀ (i : ℕ) n op unit k fam, D.nodes[i]? = some (DagNode.balanced n op unit k fam) →
    2 ≤ k → D.inputs op = (D.code op).2.length + (D.code op).2.length ∧
      ∀ t < k, (DagCodeFamily.member fam t).2.length = (D.code op).2.length

/-- A sufficient test that the outputs of a family avoid its input block. -/
class DagCodeFamilyGates (F : Type*) [DagCodeFamily F] where
  /-- Test the first `k` members of a family on `n` inputs. -/
  outputsAllGates : F → ℕ → ℕ → Bool
  /-- Soundness of `outputsAllGates`. -/
  outputsAllGates_spec : ∀ (fam : F) (n k : ℕ), outputsAllGates fam n k = true →
    ∀ t < k, ∀ w ∈ (DagCodeFamily.member fam t).2, n ≤ w

/-! ### Cached all-gates table -/

namespace DagNode

variable {W S F : Type*} [DagCodeFamily F] [DagCodeFamilyGates F]

/-- A sufficient test that every output index is at least the input count. -/
def allGatesStep (x : DagNode W S F) (get : ℕ → Bool) : Bool :=
  match x with
  | .leaf n cd => cd.2.all fun w => decide (n ≤ w)
  | .gen n fam t => (DagCodeFamily.member fam t).2.all fun w => decide (n ≤ w)
  | .comp _ d c => get d || get c
  | .append _ c d => get c && get d
  | .replicate _ _ c => get c
  | .parallel _ _ a b => get a && get b
  | .wire _ m _ => m == 0
  | .subst _ m _ => m == 0
  | .pi n k fam => DagCodeFamilyGates.outputsAllGates fam n k
  | .balanced n op unit k fam =>
    if k = 0 then get unit
    else if k = 1 then (DagCodeFamily.member fam 0).2.all fun w => decide (n ≤ w)
    else get op
  | .propagate _ => true

private theorem allGatesStep_congr (x : DagNode W S F) {g g' : ℕ → Bool}
    (h : ∀ j ∈ x.children, g j = g' j) : x.allGatesStep g = x.allGatesStep g' := by
  cases x <;> simp_all [allGatesStep, children]

end DagNode

namespace Dag

variable {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilyGates F]

/-- Per-node Boolean table: `true` guarantees every output wire of node `i` is `≥ D.inputs i`. -/
def allGates (D : Dag W S F) : List Bool :=
  D.table DagNode.allGatesStep false

omit [DagWireMap W] [DagSubstMap S] in
/-- At a present node the cache step reads the children's entries in the same table. -/
theorem ChildrenEarlier.allGates_eq {D : Dag W S F} (hD : D.ChildrenEarlier) {i : ℕ}
    {x : DagNode W S F} (hx : D.nodes[i]? = some x) :
    D.allGates.getD i false = x.allGatesStep (fun j => D.allGates.getD j false) := by
  simp only [allGates, getD_table]
  exact D.fold_of_getElem? _ _ hx (fun _ => hD.lt hx) fun _ _ => x.allGatesStep_congr

/-! ### Entries at nodes from entries at children -/

section Constructors

omit [DagWireMap W] [DagSubstMap S]

variable {D : Dag W S F} (hD : D.ChildrenEarlier)
include hD

/-- A leaf whose outputs avoid its input block is marked in `Dag.allGates`. -/
theorem allGates_leaf {i n : ℕ} {cd : List (Op × List ℕ) × List ℕ}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hall : ∀ w ∈ cd.2, n ≤ w) :
    D.allGates.getD i false = true := by
  rw [hD.allGates_eq hx]
  simpa only [DagNode.allGatesStep, List.all_eq_true, decide_eq_true_eq] using hall

/-- A composition is marked in `Dag.allGates` when its later code is. -/
theorem allGates_comp_left {i n d c : ℕ} (hx : D.nodes[i]? = some (.comp n d c))
    (hd : D.allGates.getD d false = true) : D.allGates.getD i false = true :=
  (hD.allGates_eq hx).trans (by simp only [DagNode.allGatesStep, hd, Bool.true_or])

/-- A composition is marked in `Dag.allGates` when its earlier code is. -/
theorem allGates_comp_right {i n d c : ℕ} (hx : D.nodes[i]? = some (.comp n d c))
    (hc : D.allGates.getD c false = true) : D.allGates.getD i false = true :=
  (hD.allGates_eq hx).trans (by simp only [DagNode.allGatesStep, hc, Bool.or_true])

/-- Two codes side by side are marked in `Dag.allGates` when both are. -/
theorem allGates_parallel {i n p a b : ℕ} (hx : D.nodes[i]? = some (.parallel n p a b))
    (ha : D.allGates.getD a false = true) (hb : D.allGates.getD b false = true) :
    D.allGates.getD i false = true :=
  (hD.allGates_eq hx).trans (by simp only [DagNode.allGatesStep, ha, hb, Bool.and_self])

/-- Copies of a code are marked in `Dag.allGates` when the code is. -/
theorem allGates_replicate {i n k c : ℕ} (hx : D.nodes[i]? = some (.replicate n k c))
    (hc : D.allGates.getD c false = true) : D.allGates.getD i false = true :=
  (hD.allGates_eq hx).trans hc

/-- A propagation layer is marked in `Dag.allGates`. -/
theorem allGates_propagate {i count : ℕ} (hx : D.nodes[i]? = some (.propagate count)) :
    D.allGates.getD i false = true :=
  hD.allGates_eq hx

/-- An appended family is marked in `Dag.allGates` when `DagCodeFamilyGates.outputsAllGates`
accepts it. -/
theorem allGates_pi {i n k : ℕ} {fam : F} (hx : D.nodes[i]? = some (.pi n k fam))
    (h : DagCodeFamilyGates.outputsAllGates fam n k = true) : D.allGates.getD i false = true :=
  (hD.allGates_eq hx).trans h

/-- A balanced node is marked in `Dag.allGates` when its unit is (no member), the outputs of its
only member avoid the input block (one member), or its operator is (two or more members). -/
theorem allGates_balanced {i n op unit k : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (.balanced n op unit k fam))
    (h0 : k = 0 → D.allGates.getD unit false = true)
    (h1 : k = 1 → ∀ w ∈ (DagCodeFamily.member fam 0).2, n ≤ w)
    (h2 : 2 ≤ k → D.allGates.getD op false = true) : D.allGates.getD i false = true := by
  rw [hD.allGates_eq hx]
  simp only [DagNode.allGatesStep]
  split_ifs with hk0 hk1
  · exact h0 hk0
  · simpa only [List.all_eq_true, decide_eq_true_eq] using h1 hk1
  · exact h2 (by omega)

end Constructors

local notation "Code" => List (Op × List ℕ) × List ℕ

private theorem outputs_comp {n : ℕ} {d c : Code}
    (h : (∀ u ∈ d.2, c.2.length ≤ u) ∨ (∀ u ∈ c.2, n ≤ u)) :
    ∀ w ∈ (Circuit.compCode n d c).2, n ≤ w := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  rw [compCodeWire]
  split
  next hlt =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact h.resolve_left (fun hd => hlt.not_ge (hd u hu)) _ (List.getElem_mem hlt)
  · omega

private theorem outputs_shift {n m : ℕ} {c : Code} (offset : ℕ)
    (hn : n ≤ m) (h : ∀ u ∈ c.2, m ≤ u) :
    ∀ w ∈ (Circuit.shiftCode n offset c).2, m + offset ≤ w := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  rw [shiftCodeWire, ite_eq_right (hn.trans (h u hu)).not_gt]
  exact Nat.add_le_add_right (h u hu) offset

private theorem outputs_append {n : ℕ} {a b : Code}
    (ha : ∀ w ∈ a.2, n ≤ w) (hb : ∀ w ∈ b.2, n ≤ w) :
    ∀ w ∈ (Circuit.appendCode n a b).2, n ≤ w := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact ha w h
  · exact (Nat.le_add_right _ _).trans (outputs_shift (c := b) a.1.length le_rfl hb w h)

private theorem outputs_appendCodes {n k : ℕ} {B : ℕ → Code}
    (h : ∀ t < k, ∀ w ∈ (B t).2, n ≤ w) :
    ∀ w ∈ (Circuit.appendCodes n ((List.range k).map B)).2, n ≤ w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, Circuit.appendCodes_append_singleton]
    exact outputs_append (ih fun t ht => h t (by omega)) (h k (by omega))

/-- A true cache entry excludes all input indices from the outputs of that node. -/
theorem allGates_spec {D : Dag W S F}
    (hD : D.ChildrenEarlier) (hA : D.GateOutputArities) (i : ℕ)
    (h : D.allGates.getD i false = true) :
    ∀ w ∈ (D.code i).2, D.inputs i ≤ w := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases hx : D.nodes[i]? with _ | x
    · simp [D.code_of_getElem?_eq_none hx]
    · rw [hD.allGates_eq hx] at h
      rw [hD.code_eq hx, D.inputs_of_getElem? hx]
      have ih' (j) (hj : j ∈ x.children) := ih j (hD.lt hx hj)
      cases x with
      | leaf | gen => simpa [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] using h
      | comp n d c =>
        obtain ⟨hcn, hdIn⟩ := hA.comp i n d c hx
        apply outputs_comp (n := n) (d := D.code d) (c := D.code c)
        exact (Bool.or_eq_true_iff.mp h).imp
          (fun hd => hdIn ▸ ih' d (by simp [DagNode.children]) hd)
          (fun hc => hcn ▸ ih' c (by simp [DagNode.children]) hc)
      | append n c d =>
        simp only [DagNode.allGatesStep, Bool.and_eq_true] at h
        obtain ⟨hcn, hdn⟩ := hA.append i n c d hx
        exact outputs_append (n := n) (a := D.code c) (b := D.code d)
          (hcn ▸ ih' c (by simp [DagNode.children]) h.1)
          (hdn ▸ ih' d (by simp [DagNode.children]) h.2)
      | replicate n k c =>
        intro w hw
        have hcn := hA.replicate i n k c hx
        obtain ⟨q, _, hv⟩ := List.mem_flatMap.mp hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        have hu' : n ≤ u := hcn ▸ ih' c (by simp [DagNode.children]) h u hu
        simp [DagNode.inputs, replicateWire, hu'.not_gt, Nat.add_assoc]
      | parallel n p a b =>
        simp only [DagNode.allGatesStep, Bool.and_eq_true] at h
        obtain ⟨han, hbp⟩ := hA.parallel i n p a b hx
        rw [DagNode.eval, parallelCode_eq_shift, DagNode.inputs]
        apply outputs_append
        · exact outputs_shift p le_rfl (han ▸ ih' a (by simp [DagNode.children]) h.1)
        · rw [Nat.add_comm n p]
          exact outputs_shift n (Nat.zero_le p) (hbp ▸ ih' b (by simp [DagNode.children]) h.2)
      | wire | subst =>
        simp only [DagNode.allGatesStep, beq_iff_eq] at h
        subst h
        simp [DagNode.eval]
      | pi n k fam =>
        exact outputs_appendCodes (B := DagCodeFamily.member fam)
          (DagCodeFamilyGates.outputsAllGates_spec fam n k h)
      | balanced n op unit k fam =>
        simp only [DagNode.allGatesStep, DagNode.eval, DagNode.inputs] at h ⊢
        split_ifs at h with hk0 hk1
        · subst hk0
          simpa [balancedCode_eq_balancedFold, hA.empty i n op unit fam hx] using
            ih' unit (by simp [DagNode.children]) h
        · subst hk1
          simpa [balancedCode_eq_balancedFold, List.all_eq_true] using h
        · rw [List.range_eq_range', ← dagBalancedRange, dagBalancedRange_split _ _ _ _ (by omega)]
          refine outputs_comp (.inl ?_)
          obtain ⟨hopIn, hfam⟩ := hA.join i n op unit k fam hx (by omega)
          have subLen (lo len : ℕ) (hlen : 0 < len) (hlo : lo < k) :
              (dagBalancedRange n (D.code op) (D.code unit)
                (DagCodeFamily.member fam) lo len).2.length = (D.code op).2.length := by
            by_cases h1 : len = 1
            · simpa [h1, dagBalancedRange_one] using hfam lo hlo
            · rw [dagBalancedRange, length_balancedCode_outputs _ _ _ (by simp; omega)]
          rw [length_appendCode_outputs, subLen 0 (k / 2) (by omega) (by omega),
            Nat.zero_add, subLen (k / 2) (k - k / 2) (by omega) (by omega), ← hopIn]
          exact ih' op (by simp [DagNode.children]) h
      | propagate count =>
        simp [DagNode.eval, dagPropagateCode, DagNode.inputs, two_mul]

omit [DagCodeFamilyGates F] in
/-- A composition whose later part is a wiring has the gates of its earlier part. -/
theorem code_comp_wire_fst {D : Dag W S F} (hD : D.ChildrenEarlier) {i n w inner a b : ℕ}
    {e : W} (hi : D.nodes[i]? = some (.comp n w inner))
    (hw : D.nodes[w]? = some (.wire a b e)) : (D.code i).1 = (D.code inner).1 := by
  rw [hD.code_eq hi, DagNode.eval, hD.code_eq hw]
  simp [DagNode.eval, Circuit.compCode]

/-- At a node marked in `Dag.allGates`, composing with the code of the node sends every wire to a
wire at or above the input count. -/
theorem le_compCodeWire_of_allGates {D : Dag W S F} (hD : D.ChildrenEarlier)
    (hA : D.GateOutputArities) {i : ℕ} (hAG : D.allGates.getD i false = true) (w : ℕ) :
    D.inputs i ≤ Circuit.compCodeWire (D.inputs i) (D.code i) w := by
  simp only [Circuit.compCodeWire]
  split_ifs with hlt
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact allGates_spec hD hA i hAG _ (List.getElem_mem hlt)
  · omega

/-! ### Tables that ignore substitution maps -/

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilyGates F] in
private theorem table_eq_of_subst_diff {α : Type*} {D₁ D₂ : Dag W S F}
    (step : DagNode W S F → (ℕ → α) → α) (junk : α) {i n₁ n₂ m : ℕ} {ρ₁ ρ₂ : S}
    (hne : ∀ j, j ≠ i → D₁.nodes[j]? = D₂.nodes[j]?)
    (h₁ : D₁.nodes[i]? = some (.subst n₁ m ρ₁)) (h₂ : D₂.nodes[i]? = some (.subst n₂ m ρ₂))
    (hstep : step (.subst n₁ m ρ₁) = step (.subst n₂ m ρ₂)) :
    D₁.table step junk = D₂.table step junk := by
  have same : D₁.nodes.map step = D₂.nodes.map step := by
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hj : j = i
    · rw [hj, h₁, h₂, Option.map_some, Option.map_some, hstep]
    · rw [hne j hj]
  rw [table_eq_foldl, table_eq_foldl, same]

omit [DagWireMap W] [DagSubstMap S] in
/-- Two DAGs whose nodes agree except at node `i`, where both hold substitutions with the same
number of outputs, have the same cached counts and the same all-gates table. The substitution maps
and input counts at `i` may differ. -/
theorem cache_allGates_eq_of_subst_diff [DagCodeFamilySums F] {D₁ D₂ : Dag W S F}
    {i n₁ n₂ m : ℕ} {ρ₁ ρ₂ : S} (hne : ∀ j, j ≠ i → D₁.nodes[j]? = D₂.nodes[j]?)
    (h₁ : D₁.nodes[i]? = some (.subst n₁ m ρ₁)) (h₂ : D₂.nodes[i]? = some (.subst n₂ m ρ₂)) :
    D₁.cache = D₂.cache ∧ D₁.allGates = D₂.allGates := by
  refine ⟨?_, table_eq_of_subst_diff _ false hne h₁ h₂ rfl⟩
  rw [cache, cache, table_eq_of_subst_diff DagNode.sizeStepFast 0 hne h₁ h₂ rfl,
    table_eq_of_subst_diff DagNode.outputsStepFast 0 hne h₁ h₂ rfl,
    table_eq_of_subst_diff DagNode.aritySumStepFast 0 hne h₁ h₂ rfl]

end Dag

end Cslib.Circuits.Boolean
