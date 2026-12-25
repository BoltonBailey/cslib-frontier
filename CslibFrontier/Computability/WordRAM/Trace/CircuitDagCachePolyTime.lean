/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagGateOutputs
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPolyTime
import CslibFrontier.Computability.Circuit.Encoding.CodeLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time caches of a circuit DAG over `AugFamily`

The register-trace compiler queries its circuit `Dag WireExpr SubstExpr AugFamily` through two
per-node tables: `Dag.cache`, the gate, output and argument counts of every node, and
`Dag.allGates`, one Boolean per node. By `Dag.allGates_spec`, when the DAG satisfies
`Dag.ChildrenEarlier` and `Dag.GateOutputArities`, a true entry means that no output wire of the
node is an input index. This file shows that both tables are polynomial-time in the encoding
`eAugDag`, for every encoded DAG, without those hypotheses.

Each table is one left-to-right pass over the nodes. For `Dag.allGates` each node appends one
Boolean, exactly three bits of `encList encBool`, so the pass is a fold of bounded growth. A
count of `Dag.cache` can be exponential in the encoding, since input, output and member counts
are written in binary, but its binary width is not: the width of a node's count exceeds the
widths of its children's counts by at most the length of the node's own encoding and a constant.
So the width of every entry is at most `15` times the encoded length of the nodes read so far, and
the table stays polynomial.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.dag_cache_polyTime`: `Dag.cache` is
  polynomial-time from `eAugDag` to `eDagCache`.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.dag_allGates_polyTime`: `Dag.allGates` is
  polynomial-time from `eAugDag` to `encList encBool`.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.dagTable_bool_polyTime`: `Dag.table` of a
  polynomial-time Boolean node step is polynomial-time.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.payload_le_length_eAugNode`,
  `Cslib.WordRAM.RegisterTrace.Compiler.AugFamily.size_memberCode_le`,
  `Cslib.WordRAM.RegisterTrace.Compiler.AugFamily.size_sizeSum_le` and
  `Cslib.WordRAM.RegisterTrace.Compiler.AugFamily.size_aritySum_le`: bounds on the fields of a
  node, and the binary widths of the counts of a family member and of the prefix sums of a
  family, by encoding lengths (for the prefix sums, plus the width of the member count). The
  counts of a raw code are bounded by `Cslib.Circuits.Circuit.length_add_sum_le_length_encCode`.

The file also gives the polynomial-time certificates that the query machines use to read the
cache (`dagCache_size_polyTime`, `dagCache_outputCount_polyTime`, `dagCache_arity_polyTime`) and
the fuel and counts of an interval of members of a balanced node (`dagBalFuel_polyTime`,
`dagBalSize_polyTime`, `dagBalOutputs_polyTime`, `dagBalArity_polyTime`), with the width bounds
`size_dagCache_size_le`, `size_dagCache_outputCount_le`, `size_dagCache_arity_le`,
`size_dagBalSize_le`, `size_dagBalArity_le` and `dagBalFuel_le_size_add_two`.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean DagPolyTime
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace AugFamily

private theorem size_broadcastLinks_le (count k width : ℕ) :
    let B := (eAugFamily (.broadcastLinks count k width)).length + 8
    (6 * k + 1).size ≤ B ∧ (10 * k).size ≤ B := by
  intro B
  have := Nat.size_le_self k
  have := Nat.size_add_le_max (6 * k) 1
  have := Nat.size_mul_le 6 k
  have := Nat.size_mul_le 10 k
  have : (1 : ℕ).size = 1 := by decide
  have : (6 : ℕ).size = 3 := by decide
  have : (10 : ℕ).size = 4 := by decide
  enc_len [B, eAugFamily_apply, eAugFamily_toSum]

private theorem size_adjacentRow_le (n a w : ℕ) :
    let B := (eAugFamily (.adjacentRow n a w)).length + 8
    (6 * w + 2).size ≤ B ∧ (10 * w + 2).size ≤ B ∧
      (12 * a + 12 * w + 9).size ≤ B ∧ (20 * a + 20 * w + 9).size ≤ B := by
  intro B
  have := Nat.size_le_self a
  have := Nat.size_le_self w
  have small (r : ℕ) (hr : r.size ≤ 4) : (r * w + 2).size ≤ w + 5 := by
    have := Nat.size_mul_le r w
    have : (2 : ℕ).size = 2 := by decide
    exact (Nat.size_add_le_max _ _).trans (by omega)
  have large (r : ℕ) (hr : r.size ≤ 5) : (r * a + r * w + 9).size ≤ a + w + 7 := by
    have := Nat.size_mul_le r a
    have := Nat.size_mul_le r w
    have := Nat.size_add_le_max (r * a) (r * w)
    have : (9 : ℕ).size = 4 := by decide
    exact (Nat.size_add_le_max _ _).trans (by omega)
  have := small 6 (by decide)
  have := small 10 (by decide)
  have := large 12 (by decide)
  have := large 20 (by decide)
  enc_len [B, eAugFamily_apply, eAugFamily_toSum]

/-- The closed form `c₀ + (m - 1) * c₁` of a prefix sum is at most one bit wider than its
parts together. -/
private theorem size_prefix_le {m c₀ c₁ B : ℕ} (h₀ : c₀.size ≤ B) (h₁ : c₁.size ≤ B) :
    (if m = 0 then 0 else c₀ + (m - 1) * c₁).size ≤ m.size + B + 1 := by
  have := Nat.size_le_size (Nat.sub_le m 1)
  have := Nat.size_mul_le (m - 1) c₁
  have := Nat.size_add_le_max c₀ ((m - 1) * c₁)
  split_ifs
  · simp
  · omega

/-- The prefix sum of member gate counts of a family is at most `|eAugFamily fam| + 10` bits
wider than the number of members. -/
theorem size_sizeSum_le (fam : AugFamily) (m : ℕ) :
    (fam.sizeSum m).size ≤ m.size + (eAugFamily fam).length + 10 := by
  cases fam with
  | broadcastSources count k width =>
    have := Nat.size_mul_le 2 m
    have : (2 : ℕ).size = 2 := by decide
    simp only [sizeSum]
    omega
  | broadcastLinks count k width =>
    have := size_prefix_le (m := m) (Nat.size_one.trans_le (by omega : 1 ≤ _))
      (size_broadcastLinks_le count k width).1
    simp only [sizeSum]
    omega
  | adjacentRow n a w =>
    have h := size_adjacentRow_le n a w
    have := size_prefix_le (m := m) h.1 h.2.2.1
    simp only [sizeSum]
    omega

/-- The prefix sum of member argument counts of a family is at most `|eAugFamily fam| + 10` bits
wider than the number of members. -/
theorem size_aritySum_le (fam : AugFamily) (m : ℕ) :
    (fam.aritySum m).size ≤ m.size + (eAugFamily fam).length + 10 := by
  cases fam with
  | broadcastSources count k width =>
    have := Nat.size_mul_le 3 m
    have : (3 : ℕ).size = 2 := by decide
    simp only [aritySum]
    omega
  | broadcastLinks count k width =>
    have := size_prefix_le (m := m) (c₀ := 0) (by simp) (size_broadcastLinks_le count k width).2
    simp only [aritySum, Nat.zero_add] at this ⊢
    omega
  | adjacentRow n a w =>
    have h := size_adjacentRow_le n a w
    have := size_prefix_le (m := m) h.2.1 h.2.2.2
    simp only [aritySum]
    omega

/-- The gate count and argument count of a family member are at most `|eAugFamily fam| + 10` bits
wide, and its output count at most `2` bits. -/
theorem size_memberCode_le (fam : AugFamily) (t : ℕ) :
    (fam.memberCode t).1.length.size ≤ (eAugFamily fam).length + 10 ∧
    (fam.memberCode t).2.length.size ≤ 2 ∧
    (dagArity (fam.memberCode t).1).size ≤ (eAugFamily fam).length + 10 := by
  have h1s : (1 : ℕ).size = 1 := by decide
  have h2s : (2 : ℕ).size = 2 := by decide
  have h3s : (3 : ℕ).size = 2 := by decide
  cases fam with
  | broadcastSources count kf width =>
    simp only [memberCode, dagArity, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd]
    omega
  | broadcastLinks count kf width =>
    have := size_broadcastLinks_le count kf width
    simp only [memberCode]
    split_ifs
    · simp only [List.length_singleton, dagArity, List.map_singleton, List.length_nil,
        List.sum_singleton, Nat.size_zero]
      omega
    · simp only [EqualBitsCode.length_gates, List.length_singleton,
        dagArity_equalBitsCode_gates]
      omega
  | adjacentRow n a w =>
    have := size_adjacentRow_le n a w
    simp only [memberCode, length_row_gates, List.length_singleton, dagArity_row_gates]
    split_ifs <;> omega

end AugFamily

namespace DagPolyTime

/-! ### Widths of counts -/

/-- The encoding of a node stores child indices in unary and counts in binary. So the sum of its
fields, with counts measured by binary width, child indices by value, and codes, families and
expressions by encoding length, is at most the length of the node's encoding. -/
theorem payload_le_length_eAugNode (node : DagNode WireExpr SubstExpr AugFamily) :
    (match node with
    | .leaf n cd => n.size + (encCode cd).length
    | .gen n fam t => n.size + (eAugFamily fam).length + t.size
    | .comp n d c => n.size + d + c
    | .append n c d => n.size + c + d
    | .replicate n k c => n.size + k.size + c
    | .parallel n p a b => n.size + p.size + a + b
    | .wire n m f => n.size + m.size + (eWireExpr f).length
    | .subst n m ρ => n.size + m.size + (eSubstExpr ρ).length
    | .pi n k fam => n.size + k.size + (eAugFamily fam).length
    | .balanced n op unit k fam => n.size + op + unit + k.size + (eAugFamily fam).length
    | .propagate count => count.size) ≤ (eAugNode node).length := by
  cases node <;> enc_len [eAugNode, Function.Embedding.coeFn_mk, augNodeToData,
    eAugNodeData_apply, eAugNodeData_toSum, length_encNat_eq_size]

private theorem stepFast_size_le (x : DagNode WireExpr SubstExpr AugFamily) (acc : List ℕ)
    (B : ℕ) (hacc : ∀ v ∈ acc, v.size ≤ B) :
    (x.sizeStepFast (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15 ∧
    (x.outputsStepFast (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15 ∧
    (x.aritySumStepFast (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15 := by
  have hget : ∀ j, (acc.getD j 0).size ≤ B := fun j => by
    rw [List.getD_eq_getElem?_getD]
    cases h : acc[j]? with
    | none => simp
    | some v => exact hacc v (List.mem_of_getElem? h)
  have hfields := payload_le_length_eAugNode x
  have h1s : (1 : ℕ).size = 1 := by decide
  have h2s : (2 : ℕ).size = 2 := by decide
  cases x <;> dsimp only at hfields <;>
    simp only [DagNode.sizeStepFast, DagNode.outputsStepFast, DagNode.aritySumStepFast,
      DagNode.sizeStep, DagNode.outputsStep, DagNode.aritySumStep, DagCodeFamily.member,
      DagCodeFamilySums.memberSizeSum, DagCodeFamilySums.memberOutputSum,
      DagCodeFamilySums.memberAritySum, AugFamily.outputSum, Nat.size_zero]
  case' leaf n cd =>
    have hc : cd.1.length + cd.2.length + dagArity cd.1 ≤ (encCode cd).length :=
      Circuit.length_add_sum_le_length_encCode encOp cd
    have hs1 := Nat.size_le_self cd.1.length
    have hs2 := Nat.size_le_self cd.2.length
    have hs3 := Nat.size_le_self (dagArity cd.1)
  case' gen n fam t => have hm := AugFamily.size_memberCode_le fam t
  case' comp n d c | append n c d | parallel n p c d =>
    have hc := hget c
    have hd := hget d
    have ha := Nat.size_add_le_max (acc.getD c 0) (acc.getD d 0)
  case' replicate n k c =>
    have hc := hget c
    have hm := Nat.size_mul_le k (acc.getD c 0)
  case' pi n k fam =>
    have hs := AugFamily.size_sizeSum_le fam k
    have ha := AugFamily.size_aritySum_le fam k
  case balanced n op unit k fam =>
    have hs := AugFamily.size_sizeSum_le fam k
    have ha := AugFamily.size_aritySum_le fam k
    have hop := hget op
    have hunit := hget unit
    have hk1 := Nat.size_le_size (Nat.sub_le k 1)
    have hm1 := Nat.size_mul_le (k - 1) (acc.getD op 0)
    have hsize := Nat.size_add_le_max (fam.sizeSum k) ((k - 1) * acc.getD op 0)
    have harity := Nat.size_add_le_max (fam.aritySum k) ((k - 1) * acc.getD op 0)
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  case' propagate count =>
    have h2 := Nat.size_mul_le 2 count
    have h4 := Nat.size_mul_le 4 count
    have hadd := Nat.size_add_le_max 1 (2 * count)
    have h4s : (4 : ℕ).size = 3 := by decide
  all_goals omega

/-! ### Tables -/

section Tables

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- A node step is polynomial-time on (table so far, node) pairs once its case split on the node
is. -/
private theorem nodeStep_polyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (junk : α) (step : DagNode WireExpr SubstExpr AugFamily → (ℕ → α) → β)
    (h : ComputableInPolyTime
      (fun p : List α × DagNode WireExpr SubstExpr AugFamily => DagNode.casesOn p.2
        (fun n cd => step (.leaf n cd) (fun j => p.1.getD j junk))
        (fun n f t => step (.gen n f t) (fun j => p.1.getD j junk))
        (fun n d c => step (.comp n d c) (fun j => p.1.getD j junk))
        (fun n c d => step (.append n c d) (fun j => p.1.getD j junk))
        (fun n k c => step (.replicate n k c) (fun j => p.1.getD j junk))
        (fun n q a b => step (.parallel n q a b) (fun j => p.1.getD j junk))
        (fun n m f => step (.wire n m f) (fun j => p.1.getD j junk))
        (fun n m ρ => step (.subst n m ρ) (fun j => p.1.getD j junk))
        (fun n k f => step (.pi n k f) (fun j => p.1.getD j junk))
        (fun n op u k f => step (.balanced n op u k f) (fun j => p.1.getD j junk))
        (fun cnt => step (.propagate cnt) (fun j => p.1.getD j junk)))
      (encProd (encList encA) eAugNode) encB) :
    ComputableInPolyTime (fun p : List α × DagNode WireExpr SubstExpr AugFamily =>
      step p.2 (fun j => p.1.getD j junk)) (encProd (encList encA) eAugNode) encB :=
  h.of_enc_eq fun p => by cases p.2 <;> rfl

/-- A polynomial-time step whose binary value is at most `|eAugNode x| + 15` bits wider than the
entries it reads gives a polynomial-time table of binary counts. -/
private theorem dagTable_nat_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (step : DagNode WireExpr SubstExpr AugFamily → (ℕ → ℕ) → ℕ)
    (hstep : ComputableInPolyTime
      (fun p : List ℕ × DagNode WireExpr SubstExpr AugFamily => step p.2 (fun j => p.1.getD j 0))
      (encProd (encList encNat) eAugNode) encNat)
    (hsize : ∀ x (acc : List ℕ) (B : ℕ), (∀ v ∈ acc, v.size ≤ B) →
      (step x (fun j => acc.getD j 0)).size ≤ B + (eAugNode x).length + 15) :
    ComputableInPolyTime (fun z => (D z).table step 0) encIn (encList encNat) := by
  simp only [Dag.table_eq_foldl, List.foldl_map]
  have hfoldStep : ComputableInPolyTime
      (fun p : List ℕ × DagNode WireExpr SubstExpr AugFamily =>
        p.1 ++ [step p.2 (fun j => p.1.getD j 0)])
      (encProd (encList encNat) eAugNode) (encList encNat) :=
    listAppend' (fst (encList encNat) eAugNode) (cons' hstep (const []))
  -- Each node contributes enough encoding length to pay for one step's additive growth.
  exact (foldl_spec (step := fun acc x => acc ++ [step x fun j => acc.getD j 0])
    (eAugDag_nodes_polyTime hD) (const []) hfoldStep
    (fun _ consumed acc => acc.length = consumed.length ∧
      ∀ v ∈ acc, v.size ≤ 15 * (encList eAugNode consumed).length)
    (fun _ => ⟨rfl, by simp⟩)
    (fun _ consumed acc x _ ⟨hlen, hacc⟩ => by
      refine ⟨by simp [hlen], fun v hv => ?_⟩
      rw [encList_append, List.length_append]
      rcases List.mem_append.mp hv with hv | hv
      · exact (hacc v hv).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      · obtain rfl := List.mem_singleton.mp hv
        have := hsize x acc _ hacc
        enc_len)
    (size := fun z =>
      let L := (encList eAugNode (D z).nodes).length
      L * (2 * (15 * L) + 1))
    (by growth_poly)
    (fun z consumed acc hpref ⟨hlen, hacc⟩ => by
      have hpre : (encList eAugNode consumed).length ≤ (encList eAugNode (D z).nodes).length := by
        obtain ⟨tail, ht⟩ := hpref
        rw [← ht, encList_append, List.length_append]
        exact Nat.le_add_right _ _
      have hcount := hlen.le.trans ((length_le_length_encList eAugNode consumed).trans hpre)
      refine (length_encList_le encNat acc fun v hv => ?_).trans (Nat.mul_le_mul_right _ hcount)
      rw [length_encNat_eq_size]
      exact (hacc v hv).trans (Nat.mul_le_mul_left 15 hpre))).1

-- `binary_mul'` is kept out of the global `fun_prop` tables (see `Tactic/PolyTime.lean`); the
-- balanced case multiplies two computed counts under `+` and `ite`, where `polytime` needs it.
attribute [local fun_prop]
  augFamily_memberCode_polyTime augFamily_sizeSum_polyTime augFamily_outputSum_polyTime
  augFamily_aritySum_polyTime augFamily_outputsAllGates_polyTime binary_mul'

@[local fun_prop]
private theorem code_arity_polyTime {cd : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hcd : ComputableInPolyTime cd encIn encCode) :
    ComputableInPolyTime (fun x => dagArity (cd x).1) encIn encNat :=
  unary_to_binary.comp (dagArity_unary_polyTime (fst' hcd))

@[local fun_prop]
private theorem all_ge_polyTime {n : γ → ℕ} {os : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hos : ComputableInPolyTime os encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (os x).all fun w => decide (n x ≤ w)) encIn encBool := by
  polytime

/-- The gate, output and argument counts of all nodes of a DAG are polynomial-time. -/
theorem dag_cache_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun z => (D z).cache) encIn eDagCache := by
  refine eDagCache_mk_polyTime
    (dagTable_nat_polyTime hD DagNode.sizeStepFast (nodeStep_polyTime 0 _ ?_)
      fun x acc B h => (stepFast_size_le x acc B h).1)
    (dagTable_nat_polyTime hD DagNode.outputsStepFast (nodeStep_polyTime 0 _ ?_)
      fun x acc B h => (stepFast_size_le x acc B h).2.1)
    (dagTable_nat_polyTime hD DagNode.aritySumStepFast (nodeStep_polyTime 0 _ ?_)
      fun x acc B h => (stepFast_size_le x acc B h).2.2)
  all_goals
    apply augNode_cases_polyTime (snd _ _)
    all_goals dsimp only [DagNode.sizeStepFast, DagNode.outputsStepFast,
      DagNode.aritySumStepFast, DagNode.sizeStep, DagNode.outputsStep, DagNode.aritySumStep,
      DagCodeFamily.member, DagCodeFamilySums.memberSizeSum, DagCodeFamilySums.memberOutputSum,
      DagCodeFamilySums.memberAritySum]
    all_goals polytime

/-- A polynomial-time Boolean node step gives a polynomial-time table, for any encoded DAG. Each
node appends one Boolean, exactly three bits of `encList encBool`, so no growth estimate for the
step is needed. -/
theorem dagTable_bool_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    (hD : ComputableInPolyTime D encIn eAugDag)
    (step : DagNode WireExpr SubstExpr AugFamily → (ℕ → Bool) → Bool)
    (hstep : ComputableInPolyTime
      (fun p : List Bool × DagNode WireExpr SubstExpr AugFamily =>
        step p.2 (fun j => p.1.getD j false))
      (encProd (encList encBool) eAugNode) encBool) :
    ComputableInPolyTime (fun z => (D z).table step false) encIn (encList encBool) := by
  simp only [Dag.table_eq_foldl, List.foldl_map]
  exact foldl_of_bounded_growth (growth := 3)
    (step := fun acc x => acc ++ [step x fun j => acc.getD j false])
    (eAugDag_nodes_polyTime hD) (const [])
    (listAppend' (fst (encList encBool) eAugNode) (cons' hstep (const [])))
    (fun acc x => by enc_len [encList_append])

/-- The all-gates table of a DAG is polynomial-time. -/
theorem dag_allGates_polyTime {D : γ → Dag WireExpr SubstExpr AugFamily}
    (hD : ComputableInPolyTime D encIn eAugDag) :
    ComputableInPolyTime (fun z => (D z).allGates) encIn (encList encBool) := by
  refine dagTable_bool_polyTime hD DagNode.allGatesStep (nodeStep_polyTime false _ ?_)
  apply augNode_cases_polyTime (snd _ _)
  all_goals dsimp only [DagNode.allGatesStep, DagCodeFamily.member]
  all_goals polytime

end Tables

/-! ### Cache lookups and balanced intervals -/

section Lookups

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] augFamily_sizeSum_polyTime augFamily_aritySum_polyTime binary_mul'

/-- The cached gate count of a node, at a unary index, is polynomial-time. -/
theorem dagCache_size_polyTime {K : γ → DagCache} {i : γ → ℕ}
    (hK : ComputableInPolyTime K encIn eDagCache) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (K x).size (i x)) encIn encNat :=
  listGetDWithInput (eDagCache_sizes_polyTime hK) hi 0

/-- The cached output count of a node, at a unary index, is polynomial-time. -/
theorem dagCache_outputCount_polyTime {K : γ → DagCache} {i : γ → ℕ}
    (hK : ComputableInPolyTime K encIn eDagCache) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (K x).outputCount (i x)) encIn encNat :=
  listGetDWithInput (eDagCache_outputs_polyTime hK) hi 0

/-- The cached argument count of a node, at a unary index, is polynomial-time. -/
theorem dagCache_arity_polyTime {K : γ → DagCache} {i : γ → ℕ}
    (hK : ComputableInPolyTime K encIn eDagCache) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => (K x).arity (i x)) encIn encNat :=
  listGetDWithInput (eDagCache_arities_polyTime hK) hi 0

/-- The interval fuel of a balanced node with a binary member count is polynomial-time, in
unary. -/
theorem dagBalFuel_polyTime {k : γ → ℕ} (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => dagBalFuel (k x)) encIn encUnary :=
  unary_add' (binary_log_two.comp hk) (const 2)

/-- The gate count of an interval of members of a family is polynomial-time. -/
theorem dagBalSize_polyTime {sop : γ → ℕ} {fam : γ → AugFamily} {lo len : γ → ℕ}
    (hsop : ComputableInPolyTime sop encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hlo : ComputableInPolyTime lo encIn encNat) (hlen : ComputableInPolyTime len encIn encNat) :
    ComputableInPolyTime (fun x => dagBalSize (sop x) (fam x) (lo x) (len x)) encIn encNat := by
  simp only [dagBalSize, DagCodeFamilySums.memberSizeSum]
  polytime

/-- The argument count of an interval of members of a family, with `aop` arguments for each join
node, is polynomial-time. -/
theorem dagBalArity_polyTime {aop : γ → ℕ} {fam : γ → AugFamily} {lo len : γ → ℕ}
    (haop : ComputableInPolyTime aop encIn encNat)
    (hfam : ComputableInPolyTime fam encIn eAugFamily)
    (hlo : ComputableInPolyTime lo encIn encNat) (hlen : ComputableInPolyTime len encIn encNat) :
    ComputableInPolyTime (fun x => dagBalArity (aop x) (fam x) (lo x) (len x)) encIn encNat := by
  simp only [dagBalArity, DagCodeFamilySums.memberAritySum]
  polytime

/-- The output count of an interval of members of a family is polynomial-time. It needs no
hypothesis on the family or on the interval's start: every member of an `AugFamily` has one output,
so `AugFamily.outputSum` is the identity and a single member has one output. -/
theorem dagBalOutputs_polyTime {oop : γ → ℕ} {fam : γ → AugFamily} {lo len : γ → ℕ}
    (hoop : ComputableInPolyTime oop encIn encNat) (hlen : ComputableInPolyTime len encIn encNat) :
    ComputableInPolyTime (fun x => dagBalOutputs (oop x) (fam x) (lo x) (len x)) encIn encNat :=
  (ite_decide (decide_eq' hlen (const 1)) (const 1) hoop).of_enc_eq fun x => by
    simp only [dagBalOutputs, DagCodeFamilySums.memberOutputSum, AugFamily.outputSum,
      Nat.add_sub_cancel_left]

end Lookups

/-! ### Widths of cached counts -/

private theorem size_getD_le_length_encList (l : List ℕ) (j : ℕ) :
    (l.getD j 0).size ≤ (encList encNat l).length := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[j]? with
  | none => simp
  | some v => simpa only [Option.getD_some, length_encNat_eq_size] using
      length_le_encList_of_mem encNat (List.mem_of_getElem? h)

/-- A cached gate count is at most as wide as the encoding of the cache, even past its end. -/
theorem size_dagCache_size_le (K : DagCache) (j : ℕ) : (K.size j).size ≤ (eDagCache K).length :=
  (size_getD_le_length_encList K.sizes j).trans (by enc_len [eDagCache_apply])

/-- A cached output count is at most as wide as the encoding of the cache, even past its end. -/
theorem size_dagCache_outputCount_le (K : DagCache) (j : ℕ) :
    (K.outputCount j).size ≤ (eDagCache K).length :=
  (size_getD_le_length_encList K.outputs j).trans (by enc_len [eDagCache_apply])

/-- A cached argument count is at most as wide as the encoding of the cache, even past its end. -/
theorem size_dagCache_arity_le (K : DagCache) (j : ℕ) :
    (K.arity j).size ≤ (eDagCache K).length :=
  (size_getD_le_length_encList K.arities j).trans (by enc_len [eDagCache_apply])

-- A difference of prefix sums over an interval, plus `len - 1` join counts `op`, is at most one
-- bit wider than the end of the interval, `op` and the width slack `C + 10` of the prefix sums.
private theorem size_sub_add_mul_le {g : ℕ → ℕ} {C : ℕ} (hg : ∀ m, (g m).size ≤ m.size + C + 10)
    (op lo len : ℕ) :
    (g (lo + len) - g lo + (len - 1) * op).size ≤ (lo + len).size + op.size + C + 11 := by
  have := hg (lo + len)
  have := Nat.size_le_size (Nat.sub_le (g (lo + len)) (g lo))
  have := Nat.size_le_size ((Nat.sub_le len 1).trans (Nat.le_add_left len lo))
  have := Nat.size_mul_le (len - 1) op
  have := Nat.size_add_le_max (g (lo + len) - g lo) ((len - 1) * op)
  omega

/-- The gate count of an interval of members of a family, with `sop` gates for each join node, is
at most `|eAugFamily fam| + 11` bits wider than the end of the interval and `sop` together. -/
theorem size_dagBalSize_le (sop : ℕ) (fam : AugFamily) (lo len : ℕ) :
    (dagBalSize sop fam lo len).size ≤
      (lo + len).size + sop.size + (eAugFamily fam).length + 11 :=
  size_sub_add_mul_le (AugFamily.size_sizeSum_le fam) sop lo len

/-- The argument count of an interval of members of a family, with `aop` arguments for each join
node, is at most `|eAugFamily fam| + 11` bits wider than the end of the interval and `aop`
together. -/
theorem size_dagBalArity_le (aop : ℕ) (fam : AugFamily) (lo len : ℕ) :
    (dagBalArity aop fam lo len).size ≤
      (lo + len).size + aop.size + (eAugFamily fam).length + 11 :=
  size_sub_add_mul_le (AugFamily.size_aritySum_le fam) aop lo len

/-- The interval fuel of a balanced node exceeds the binary width of its member count by at most
two. -/
theorem dagBalFuel_le_size_add_two (k : ℕ) : dagBalFuel k ≤ k.size + 2 :=
  Nat.add_le_add_right ((Nat.log_le_clog 2 k).trans
    ((Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_size_self k).le)) 2

end DagPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler
